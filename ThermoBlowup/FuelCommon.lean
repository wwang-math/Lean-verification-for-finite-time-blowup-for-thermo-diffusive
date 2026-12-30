/-
# Theorem `fuelcommonv4:resolvent`: the scalar fuel operator in the common weight

In the common space `X = L²((0, ∞), e^{-ax²/2})` = `Lp ℂ 2 (ouMeasure a)` with its Hermite basis,
the scalar fuel operator `T = ν∂² - ax∂ + μ - E = ν𝒜₁ - (1 - ν)a·x∂ + (μ - E)` is
`T = Λ𝒜₁ + M`, where `Λ = I + (1 - ν)ΘS` (`(Λy)ₙ = yₙ + (1 - ν)θₙyₙ₊₁`,
`θₙ = √((2n+2)(2n+1))/(2n+2) ≤ 1`) is invertible (`‖(1 - ν)ΘS‖ ≤ 1/2`). Its Hermite coefficients
are `(Tu)ₙ = -2ancₙ - (1 - ν)a√((2n+2)(2n+1))cₙ₊₁ + (Mu)ₙ` on the Hermite domain of `𝒜₁`.
This file proves: the a priori domain bound and closedness; invertibility of `s - T` for large
`s`; the exact numerical-range identities in Hermite coordinates (`Re⟨u, x∂u⟩ = ½‖xu‖² - ½‖u‖²`
as the sum of squares `∑|√(2k+1)cₖ + √(2k+2)cₖ₊₁|²`, and `|⟨u, x∂u⟩| ≤ ‖xu‖‖u'‖`); the
constrained Poincaré inequality on `h^⊥`; the a priori bound `‖(z - T_Y)u‖ ≥ (a + |z|)/12‖u‖`;
existence of `(z - T_Y)⁻¹` on the whole half-plane `Re z ≥ -a/16` (method of continuity); the
pole decomposition `(z - T)⁻¹ = P_f/z + R_m(z)`.
-/
import ThermoBlowup.FuelNatural
import ThermoBlowup.FuelResolvent
import ThermoBlowup.DriftKernel

open Polynomial Real MeasureTheory Set Filter Topology Asymptotics
open scoped ComplexConjugate

namespace ThermoBlowup

variable {a : ℝ}

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-! ### The operator `Λ = I + (1 - ν)ΘS` -/

/-- `θₙ = √((2n+2)(2n+1))/(2n+2)`. -/
noncomputable def thetaC (n : ℕ) : ℂ := ((√((2 * n + 2) * (2 * n + 1)) / (2 * n + 2) : ℝ) : ℂ)

lemma thetaC_le (n : ℕ) : ‖thetaC n‖ ≤ 1 := by
  rw [thetaC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_one (by positivity)]
  exact sqrt_shift_le n

/-- `ΘS`: `(ΘSy)ₙ = θₙyₙ₊₁`, of norm `≤ 1`. -/
noncomputable def thetaShift : ℓ² →L[ℂ] ℓ² :=
  (lpDiag thetaC 1 zero_le_one thetaC_le).comp lpShift

lemma thetaShift_apply (y : ℓ²) (n : ℕ) :
    (thetaShift y : ℕ → ℂ) n = thetaC n * (y : ℕ → ℂ) (n + 1) := by
  rw [thetaShift, ContinuousLinearMap.comp_apply, lpDiag_apply, lpShift_apply]

lemma norm_thetaShift_le : ‖thetaShift‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ 1 * 1 := mul_le_mul (lpDiag_norm_le _ _ _ _) lpShift_norm_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma norm_drift_lt {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ‖-(((1 - ν : ℝ) : ℂ) • thetaShift)‖ < 1 := by
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc (1 - ν) * ‖thetaShift‖ ≤ (1 - ν) * 1 :=
        mul_le_mul_of_nonneg_left norm_thetaShift_le (by linarith)
    _ < 1 := by linarith

/-- **`Λ = I + (1 - ν)ΘS` as a unit**. -/
noncomputable def lamUnit {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) : (ℓ² →L[ℂ] ℓ²)ˣ :=
  Units.oneSub _ (norm_drift_lt hν1 hν2)

lemma lamUnit_val {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) = 1 + (((1 - ν : ℝ) : ℂ) • thetaShift) := by
  rw [lamUnit, Units.val_oneSub, sub_neg_eq_add]

lemma lamUnit_apply {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (y : ℓ²) (n : ℕ) :
    (((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) y : ℕ → ℂ) n =
      (y : ℕ → ℂ) n + ((1 - ν : ℝ) : ℂ) * (thetaC n * (y : ℕ → ℂ) (n + 1)) := by
  rw [lamUnit_val, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    thetaShift_apply, smul_eq_mul]

/-! ### The common-weight fuel operator -/

section Common

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- **The common-weight scalar fuel operator** `T = Λ𝒜₁ + M_V` on the Hermite domain of `𝒜₁`
(`T = ν∂² - ax∂ + V`). -/
noncomputable def commonOp (u : ouDomain ha) : Lp ℂ 2 (ouMeasure a) :=
  hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha u) +
    mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))

lemma commonOp_add (u v : ouDomain ha) :
    commonOp ha hν1 hν2 V hV hK0 hK (u + v) =
      commonOp ha hν1 hν2 V hV hK0 hK u + commonOp ha hν1 hν2 V hV hK0 hK v := by
  simp only [commonOp, ouGen_add, map_add, Submodule.coe_add]; abel

lemma commonOp_smul (c : ℂ) (u : ouDomain ha) :
    commonOp ha hν1 hν2 V hV hK0 hK (c • u) = c • commonOp ha hν1 hν2 V hV hK0 hK u := by
  simp only [commonOp, ouGen_smul, map_smul, Submodule.coe_smul, smul_add]

/-- The Hermite coefficients of `Tu`:
`(Tu)ₙ = -2ancₙ - (1 - ν)a√((2n+2)(2n+1))cₙ₊₁ + (M_Vu)ₙ`. -/
lemma repr_commonOp (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (commonOp ha hν1 hν2 V hV hK0 hK u) : ℕ → ℂ) n =
      -(2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n -
        ((1 - ν : ℝ) : ℂ) * a * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) *
          ((hermiteBasis ha).repr u : ℕ → ℂ) (n + 1) +
        ((hermiteBasis ha).repr (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))) : ℕ → ℂ) n := by
  rw [commonOp, map_add, lp.coeFn_add, Pi.add_apply, repr_hermOp, lamUnit_apply, repr_ouGen,
    repr_ouGen]
  have hn : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  simp only [thetaC]
  push_cast
  field_simp
  ring

end Common


/-! ### Closedness and invertibility for large `s` -/

lemma hermOp_hermOp (ha : 0 < a) (A B : ℓ² →L[ℂ] ℓ²) (u : Lp ℂ 2 (ouMeasure a)) :
    hermOp ha A (hermOp ha B u) = hermOp ha (A * B) u := by
  rw [hermOp_apply, repr_hermOp, hermOp_apply, ContinuousLinearMap.mul_apply]

lemma hermOp_one (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) : hermOp ha 1 u = u := by
  rw [hermOp_apply, ContinuousLinearMap.one_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **`𝒜₁` is closed** (coordinatewise limits). -/
lemma ouGen_closed (ha : 0 < a) {u : ℕ → ouDomain ha} {x w : Lp ℂ 2 (ouMeasure a)}
    (hu : Tendsto (fun k => (u k : Lp ℂ 2 (ouMeasure a))) atTop (𝓝 x))
    (hG : Tendsto (fun k => ouGen ha (u k)) atTop (𝓝 w)) :
    ∃ hx : x ∈ ouDomain ha, ouGen ha ⟨x, hx⟩ = w := by
  have hcoef : ∀ n : ℕ, ((hermiteBasis ha).repr w : ℕ → ℂ) n =
      -((2 * a * n : ℂ) * ((hermiteBasis ha).repr x : ℕ → ℂ) n) := by
    intro n
    have c1 : Tendsto (fun k => ((hermiteBasis ha).repr (ouGen ha (u k)) : ℕ → ℂ) n) atTop
        (𝓝 (((hermiteBasis ha).repr w : ℕ → ℂ) n)) := by
      simp only [HilbertBasis.repr_apply_apply]
      exact ((innerSL ℂ (hermiteBasis ha n)).continuous.tendsto w).comp hG
    have c2 : Tendsto (fun k => ((hermiteBasis ha).repr (ouGen ha (u k)) : ℕ → ℂ) n) atTop
        (𝓝 (-((2 * a * n : ℂ) * ((hermiteBasis ha).repr x : ℕ → ℂ) n))) := by
      simp only [repr_ouGen]
      refine ((continuous_const.mul continuous_id).neg.tendsto _).comp ?_
      simp only [HilbertBasis.repr_apply_apply]
      exact ((innerSL ℂ (hermiteBasis ha n)).continuous.tendsto x).comp hu
    exact tendsto_nhds_unique c1 c2
  have hx : x ∈ ouDomain ha := by
    show Memℓp _ 2
    have := (((hermiteBasis ha).repr w).2 : Memℓp _ 2).neg
    convert this using 1
    funext n
    show _ = -(((hermiteBasis ha).repr w : ℕ → ℂ) n)
    rw [hcoef]; ring
  refine ⟨hx, ?_⟩
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_ouGen, hcoef]

section Common2

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The common-weight operator is closed**. -/
lemma commonOp_closed {u : ℕ → ouDomain ha} {x y : 𝓗}
    (hu : Tendsto (fun k => (u k : 𝓗)) atTop (𝓝 x)) (hT : Tendsto (fun k => 𝐓 (u k)) atTop (𝓝 y)) :
    ∃ hx : x ∈ ouDomain ha, 𝐓 ⟨x, hx⟩ = y := by
  set L : ℓ² →L[ℂ] ℓ² := ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hL
  set Li : ℓ² →L[ℂ] ℓ² := (((lamUnit hν1 hν2)⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hLi
  have hLiL : Li * L = 1 := Units.inv_mul _
  have hLLi : L * Li = 1 := Units.mul_inv _
  set M := mulOp V hV hK0 hK (μ := ouMeasure a) with hM
  have hMu : Tendsto (fun k => M (u k : 𝓗)) atTop (𝓝 (M x)) := (M.continuous.tendsto x).comp hu
  have hG : Tendsto (fun k => ouGen ha (u k)) atTop (𝓝 (hermOp ha Li (y - M x))) := by
    have h1 := ((hermOp ha Li).continuous.tendsto (y - M x)).comp (hT.sub hMu)
    refine h1.congr (fun k => ?_)
    simp only [Function.comp_apply, commonOp, add_sub_cancel_right, ← hL, hermOp_hermOp, hLiL,
      hermOp_one, hM]
  obtain ⟨hx, hgen⟩ := ouGen_closed ha hu hG
  refine ⟨hx, ?_⟩
  simp only [commonOp, hgen, ← hL, hermOp_hermOp, hLLi, hermOp_one, hM]
  abel

/-- The coefficient `κₙ(s) = (1 - ν)a√((2n+2)(2n+1))/(s + 2a(n+1))` of the large-`s` inverse. -/
noncomputable def kappaC (a ν s : ℝ) (n : ℕ) : ℂ :=
  (((1 - ν) * a * √((2 * n + 2) * (2 * n + 1)) / (s + 2 * a * (n + 1)) : ℝ) : ℂ)

lemma kappaC_le (ha : 0 < a) (hν2 : ν ≤ 1) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ‖kappaC a ν s n‖ ≤ 1 - ν := by
  have hsq := sqrt_shift_le n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [kappaC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    have : 0 ≤ 1 - ν := by linarith
    positivity), div_le_iff₀ (by positivity)]
  have h1 : (1 - ν) * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) ≤ (1 - ν) * a * (2 * n + 2) :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith) ha.le)
  have h2 : (1 - ν) * a * (2 * n + 2) ≤ (1 - ν) * (s + 2 * a * (n + 1)) := by
    have : 0 ≤ 1 - ν := by linarith
    nlinarith
  linarith

end Common2


lemma norm_mulOp_le {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) : ‖mulOp V hV hK0 hK (μ := μ)‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK0 _

/-- A bound for the inverse of `1 + t`, `‖t‖ ≤ 1/2`: `‖(1 + t)⁻¹y‖ ≤ 2‖y‖`. -/
lemma norm_unit_inv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (t : E →L[ℂ] E) (ht : ‖t‖ ≤ 1 / 2) (h1 : ‖-t‖ < 1) (y : E) :
    ‖(((Units.oneSub (-t) h1)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y‖ ≤ 2 * ‖y‖ := by
  set w := (((Units.oneSub (-t) h1)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y with hw
  have hy : w + t w = y := by
    have h := congrArg (fun A : E →L[ℂ] E => A y) (Units.mul_inv (Units.oneSub (-t) h1))
    simp only [Units.val_oneSub, sub_neg_eq_add, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at h
    exact h
  have h2 : ‖t w‖ ≤ 1 / 2 * ‖w‖ :=
    (t.le_opNorm w).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h3 : ‖w‖ ≤ ‖y‖ + ‖t w‖ := by
    rw [← hy]
    calc ‖w‖ = ‖(w + t w) - t w‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖w + t w‖ + ‖t w‖ := norm_sub_le _ _
  linarith

/-- `Kₛ = diag(κ)S`, `‖Kₛ‖ ≤ 1 - ν`. -/
noncomputable def kShift {ν : ℝ} (ha : 0 < a) (hν2 : ν ≤ 1) {s : ℝ} (hs : 0 ≤ s) : ℓ² →L[ℂ] ℓ² :=
  (lpDiag (kappaC a ν s) (1 - ν) (by linarith) (kappaC_le ha hν2 hs)).comp lpShift

lemma norm_kShift_le {ν : ℝ} (ha : 0 < a) (hν2 : ν ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖kShift ha hν2 hs‖ ≤ 1 - ν := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ (1 - ν) * 1 :=
        mul_le_mul (lpDiag_norm_le _ _ _ _) lpShift_norm_le (norm_nonneg _) (by linarith)
    _ = 1 - ν := mul_one _

section Common3

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The key identity** `(s - Λ𝒜₁)Γₛv = (I + Kₛ)v`. -/
lemma shift_free_identity {s : ℝ} (hs : 0 < s) (hre : -(a / 8) ≤ ((s : ℂ)).re)
    (hs0 : (s : ℂ) ≠ 0) (v : 𝓗) :
    (s : ℂ) • freeResolvent ha hre hs0 v -
        hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
          (ouGen ha ⟨_, freeResolvent_mem_ouDomain ha hre hs0 v⟩) =
      hermOp ha (1 + kShift ha hν2 hs.le) v := by
  have hgen := resolvent_right_inverse ha hre hs0 v
  set G := ouGen ha ⟨_, freeResolvent_mem_ouDomain ha hre hs0 v⟩ with hGdef
  have hG : G = (s : ℂ) • freeResolvent ha hre hs0 v - v := by
    calc G = (s : ℂ) • freeResolvent ha hre hs0 v - ((s : ℂ) • freeResolvent ha hre hs0 v - G) := by
          abel
      _ = (s : ℂ) • freeResolvent ha hre hs0 v - v := by rw [hgen]
  rw [hG]
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have e1 : ∀ m, ((hermiteBasis ha).repr (freeResolvent ha hre hs0 v) : ℕ → ℂ) m =
      resCoeff a s m * ((hermiteBasis ha).repr v : ℕ → ℂ) m := repr_freeResolvent ha hre hs0 v
  have hk : kappaC a ν s n = (((1 - ν) * a * √((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) *
      resCoeff a s (n + 1) := by
    have h1 := resCoeff_mul ha hre hs0 (n + 1)
    rw [kappaC, resCoeff]
    have hden : (s + 2 * a * ((n : ℝ) + 1)) ≠ 0 := by positivity
    push_cast
    field_simp
  have hθ : thetaC n * (2 * (n : ℂ) + 2) = ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) := by
    rw [thetaC]
    have hn2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
  have h1 := resCoeff_mul ha hre hs0 (n + 1)
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, repr_hermOp, lamUnit_apply, e1, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, lp.coeFn_add, Pi.add_apply, kShift,
    ContinuousLinearMap.comp_apply, lpDiag_apply, lpShift_apply, hk]
  push_cast at h1 hθ ⊢
  linear_combination (-(1 - (ν : ℂ)) * ((hermiteBasis ha).repr v : ℕ → ℂ) (n + 1) * thetaC n) * h1 +
    ((1 - (ν : ℂ)) * ((hermiteBasis ha).repr v : ℕ → ℂ) (n + 1) * a * resCoeff a s (n + 1)) * hθ

/-- **Invertibility for large `s`**: for real `s > 0` with `4K < s`, `s - T` is surjective. -/
theorem commonOp_large_surj {s : ℝ} (hs : 0 < s) (hsK : 4 * K < s) (g : 𝓗) :
    ∃ u : ouDomain ha, (s : ℂ) • (u : 𝓗) - 𝐓 u = g := by
  have hre : -(a / 8) ≤ ((s : ℂ)).re := by simp; linarith [ha]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set Ks := kShift ha hν2 hs.le with hKs
  have hKn : ‖Ks‖ ≤ 1 / 2 := (norm_kShift_le ha hν2 hs.le).trans (by linarith)
  have hK1 : ‖-Ks‖ < 1 := by rw [norm_neg]; linarith
  set U := Units.oneSub (-Ks) hK1 with hU
  set Ui : ℓ² →L[ℂ] ℓ² := ((U⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hUi
  have hUUi : (1 + Ks) * Ui = 1 := by
    have := Units.mul_inv U
    rw [hU, Units.val_oneSub, sub_neg_eq_add] at this
    exact this
  set R0 : 𝓗 →L[ℂ] 𝓗 := (freeResolvent ha hre hs0).comp (hermOp ha Ui) with hR0
  have hR0n : ‖R0‖ ≤ 4 / s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h1 := norm_freeResolvent_le ha hre hs0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h1
    have h2 : ‖hermOp ha Ui y‖ ≤ 2 * ‖y‖ := by
      rw [hermOp_apply, LinearIsometryEquiv.norm_map]
      have := norm_unit_inv_apply_le Ks hKn hK1 ((hermiteBasis ha).repr y)
      rwa [LinearIsometryEquiv.norm_map] at this
    calc ‖R0 y‖ ≤ ‖freeResolvent ha hre hs0‖ * ‖hermOp ha Ui y‖ := by
          rw [hR0, ContinuousLinearMap.comp_apply]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 / s) * (2 * ‖y‖) := by
          apply mul_le_mul _ h2 (norm_nonneg _) (by positivity)
          rw [le_div_iff₀ hs]; linarith
      _ = 4 / s * ‖y‖ := by ring
  set M := mulOp V hV hK0 hK (μ := ouMeasure a) with hM
  have hMR : ‖M.comp R0‖ < 1 := by
    calc ‖M.comp R0‖ ≤ ‖M‖ * ‖R0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (4 / s) := mul_le_mul (norm_mulOp_le V hV hK0 hK) hR0n (norm_nonneg _) hK0
      _ < 1 := by rw [mul_div_assoc', div_lt_one hs]; linarith
  set W := Units.oneSub (M.comp R0) hMR with hW
  set w : 𝓗 := (((W⁻¹ : (𝓗 →L[ℂ] 𝓗)ˣ) : 𝓗 →L[ℂ] 𝓗)) g with hw
  have hWw : w - M (R0 w) = g := by
    have h := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 => A g) (Units.mul_inv W)
    simp only [hW, Units.val_oneSub, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply] at h
    exact h
  refine ⟨⟨_, freeResolvent_mem_ouDomain ha hre hs0 (hermOp ha Ui w)⟩, ?_⟩
  have hid := shift_free_identity (ha := ha) (hν1 := hν1) (hν2 := hν2) hs hre hs0 (hermOp ha Ui w)
  have hcomp : hermOp ha (1 + Ks) (hermOp ha Ui w) = w := by
    rw [hermOp_hermOp, hUUi, hermOp_one]
  rw [commonOp]
  simp only []
  rw [show ∀ A B C : 𝓗, A - (B + C) = (A - B) - C from fun A B C => by abel, hid, hcomp]
  rw [← hWw, hR0, ContinuousLinearMap.comp_apply]

end Common3


/-! ### The numerical range in Hermite coordinates -/

section NumRange

variable {ha : 0 < a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)


lemma summable_g (u : ouDomain ha) :
    Summable fun n : ℕ => (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 := by
  have h := (summable_form ha u).mul_left a⁻¹
  refine h.congr (fun n => ?_)
  field_simp

lemma memℓp_seqA (u : ouDomain ha) :
    Memℓp (fun k : ℕ => ((√(2 * k + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)) 2 := by
  apply memℓp_gen
  rw [two_toReal]
  have h := (summable_nat_add_iff 1).mpr (summable_g u)
  refine h.congr (fun k => ?_)
  rw [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; ring

lemma memℓp_seqB (u : ouDomain ha) :
    Memℓp (fun k : ℕ => ((√(2 * k + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) k +
      ((√(2 * k + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)) 2 := by
  apply memℓp_gen
  rw [two_toReal]
  have h0 := summable_repr_sq ha (u : 𝓗)
  have h1 := summable_g u
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (((h1.add h0).mul_left 2).add (h2.mul_left 2))
  rw [Real.rpow_two]
  set x := ((√(2 * k + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) k
  set y := ((√(2 * k + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)
  have hx : ‖x‖ ^ 2 = (2 * k + 1) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) k‖ ^ 2 := by
    simp only [x]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hy : ‖y‖ ^ 2 = (2 * k + 2) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)‖ ^ 2 := by
    simp only [y]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have h3 : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have := norm_add_le x y
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]
  simp only [Pi.add_apply]
  rw [hx, hy] at h3
  push_cast
  nlinarith [norm_nonneg (((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) k)]

/-- `A = (√(2k+2)cₖ₊₁)ₖ`: the odd Hermite coefficients of `u'/√a`. -/
noncomputable def seqA (u : ouDomain ha) : ℓ² := ⟨_, memℓp_seqA u⟩

/-- `B = (√(2k+1)cₖ + √(2k+2)cₖ₊₁)ₖ`: the odd Hermite coefficients of `√a·xu`. -/
noncomputable def seqB (u : ouDomain ha) : ℓ² := ⟨_, memℓp_seqB u⟩

/-- The squared derivative norm `D2 = ∑ 2an|cₙ|² = ‖u'‖²`. -/
noncomputable def formD2 (u : ouDomain ha) : ℝ := ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2

lemma hasSum_formD2 (u : ouDomain ha) :
    HasSum (fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2) (formD2 u) :=
  (summable_form ha u).hasSum

lemma formD2_nonneg (u : ouDomain ha) : 0 ≤ formD2 u :=
  tsum_nonneg fun n => by positivity

/-- **`‖A‖² = D2/a`**. -/
lemma norm_seqA_sq (u : ouDomain ha) : ‖seqA u‖ ^ 2 = formD2 u / a := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (seqA u)
  rw [two_toReal] at h
  simp only [Real.rpow_two] at h
  have hg := (summable_g u).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hg
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero] at hshift
  have e : (fun k : ℕ => ‖(seqA u : ℕ → ℂ) k‖ ^ 2) =
      fun k : ℕ => (2 * ((k + 1 : ℕ) : ℝ)) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)‖ ^ 2 := by
    funext k
    show ‖((√(2 * k + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (k + 1)‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [e] at h
  have h1 := h.unique hshift
  rw [h1, formD2]
  have h2 := (hasSum_formD2 u).div_const a
  have e2 : (fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 / a) =
      fun n : ℕ => (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 := by
    funext n; field_simp
  rw [e2] at h2
  exact ((summable_g u).hasSum.unique h2)

/-- The telescoping sum `∑(g(n+1) - g(n)) = 0` for `g(n) = 2n|cₙ|²`. -/
lemma hasSum_telescope (u : ouDomain ha) :
    HasSum (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ)) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 -
      (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2) 0 := by
  have hg := (summable_g u).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hg
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero] at hshift
  have := hshift.sub hg
  rw [sub_self] at this
  exact this

/-- **`2Re⟨B, A⟩ = ‖B‖² - ‖u‖²`**, i.e. `Re⟨u, x∂u⟩ = ½‖xu‖² - ½‖u‖²` (with `‖xu‖² = ‖B‖²/a`). -/
lemma re_inner_seqB_seqA (u : ouDomain ha) :
    2 * (inner ℂ (seqB u) (seqA u)).re = ‖seqB u‖ ^ 2 - ‖(u : 𝓗)‖ ^ 2 := by
  have hI := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (seqB u) (seqA u))
  have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (seqB u)
  rw [two_toReal] at hB
  simp only [Real.rpow_two] at hB
  have hu : HasSum (fun n => ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2) (‖(u : 𝓗)‖ ^ 2) := by
    rw [norm_sq_eq_tsum_repr ha]; exact (summable_repr_sq ha (u : 𝓗)).hasSum
  have hT := hasSum_telescope u
  have hcomb := ((hI.mul_left 2).sub hB).add hu
  have e : (fun n : ℕ => 2 * (inner ℂ ((seqB u : ℕ → ℂ) n) ((seqA u : ℕ → ℂ) n)).re -
      ‖(seqB u : ℕ → ℂ) n‖ ^ 2 + ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2) =
      fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ)) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 -
        (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 := by
    funext n
    show 2 * (inner ℂ (((√(2 * n + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n + ((√(2 * n + 2) : ℝ) : ℂ) *
        ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)) (((√(2 * n + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1))).re -
      ‖((√(2 * n + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n + ((√(2 * n + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 +
        ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 = _
    set x := ((√(2 * n + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n
    set y := ((√(2 * n + 2) : ℝ) : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)
    have key : 2 * (inner ℂ (x + y) y).re - ‖x + y‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [RCLike.inner_apply, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
      ring
    have hx : ‖x‖ ^ 2 = (2 * n + 1) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 := by
      simp only [x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by positivity)]
    have hy : ‖y‖ ^ 2 = (2 * n + 2) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 := by
      simp only [y]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by positivity)]
    rw [key, hx, hy]; push_cast; ring
  rw [e] at hcomb
  have := hcomb.unique hT
  linarith

/-- **`|⟨B, A⟩| ≤ ‖B‖‖A‖`**, i.e. `|⟨u, x∂u⟩| ≤ ‖xu‖‖u'‖`. -/
lemma norm_inner_seqB_seqA_sq (u : ouDomain ha) :
    ‖inner ℂ (seqB u) (seqA u)‖ ^ 2 ≤ (‖seqB u‖ ^ 2 / a) * formD2 u := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (seqB u) (seqA u)
  have h2 : ‖inner ℂ (seqB u) (seqA u)‖ ^ 2 ≤ (‖seqB u‖ * ‖seqA u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_seqA_sq] at h2
  calc _ ≤ ‖seqB u‖ ^ 2 * (formD2 u / a) := h2
    _ = (‖seqB u‖ ^ 2 / a) * formD2 u := by ring

end NumRange


section NumRange2

variable {ha : 0 < a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma hasSum_inner_repr (u v : 𝓗) :
    HasSum (fun n => inner ℂ (((hermiteBasis ha).repr u : ℕ → ℂ) n)
      (((hermiteBasis ha).repr v : ℕ → ℂ) n)) (inner ℂ u v) := by
  rw [← LinearIsometryEquiv.inner_map_map (hermiteBasis ha).repr]
  exact lp.hasSum_inner _ _

/-- **The drift identity** `⟨u, Λ𝒜₁u⟩ = -νD2 - (1 - ν)a⟨B, A⟩`. -/
lemma inner_lam_ouGen {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) :
    inner ℂ (u : 𝓗) (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha u)) =
      -((ν * formD2 u : ℝ) : ℂ) - (((1 - ν) * a : ℝ) : ℂ) * inner ℂ (seqB u) (seqA u) := by
  have H1 := hasSum_inner_repr (ha := ha) (u : 𝓗)
    (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha u))
  have H2 : HasSum (fun n : ℕ => ((2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ))
      ((formD2 u : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr (hasSum_formD2 u)
  have H3 := lp.hasSum_inner (𝕜 := ℂ) (seqB u) (seqA u)
  have HT : HasSum (fun n : ℕ => (((2 * ((n + 1 : ℕ) : ℝ)) *
      ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 -
      (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have := Complex.hasSum_ofReal.mpr (hasSum_telescope u)
    simpa using this
  have hcomb := (H1.add (H2.mul_left (ν : ℂ))).add (H3.mul_left (((1 - ν) * a : ℝ) : ℂ))
  have hT2 := HT.mul_left (((1 - ν) * a : ℝ) : ℂ)
  rw [mul_zero] at hT2
  have e : (fun n : ℕ => inner ℂ (((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n)
      (((hermiteBasis ha).repr (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
        (ouGen ha u)) : ℕ → ℂ) n) +
      (ν : ℂ) * ((2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ ((seqB u : ℕ → ℂ) n) ((seqA u : ℕ → ℂ) n)) =
      fun n : ℕ => (((1 - ν) * a : ℝ) : ℂ) * (((2 * ((n + 1 : ℕ) : ℝ)) *
        ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1)‖ ^ 2 -
        (2 * n : ℝ) * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) := by
    funext n
    set c0 := ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n with hc0
    set c1 := ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1) with hc1
    have hA : (seqA u : ℕ → ℂ) n = ((√(2 * n + 2) : ℝ) : ℂ) * c1 := rfl
    have hB : (seqB u : ℕ → ℂ) n = ((√(2 * n + 1) : ℝ) : ℂ) * c0 + ((√(2 * n + 2) : ℝ) : ℂ) * c1 :=
      rfl
    rw [hA, hB, repr_hermOp, lamUnit_apply, repr_ouGen, repr_ouGen, RCLike.inner_apply,
      RCLike.inner_apply, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have m0 := Complex.mul_conj' c0
    have m1 := Complex.mul_conj' c1
    have s2 : √(2 * (n : ℝ) + 2) * √(2 * n + 2) = 2 * n + 2 :=
      Real.mul_self_sqrt (by positivity)
    have hθ : (√((2 * (n : ℝ) + 2) * (2 * n + 1)) / (2 * n + 2)) * (2 * n + 2) =
        √(2 * (n : ℝ) + 2) * √(2 * n + 1) := by
      rw [Real.sqrt_mul (by positivity)]; field_simp
    simp only [thetaC]
    rw [← hc0, ← hc1]
    have m0' : c0 * (starRingEnd ℂ) c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by rw [m0]; push_cast; ring
    have m1' : c1 * (starRingEnd ℂ) c1 = ((‖c1‖ ^ 2 : ℝ) : ℂ) := by rw [m1]; push_cast; ring
    have s2' : ((√(2 * (n : ℝ) + 2) : ℝ) : ℂ) * ((√(2 * (n : ℝ) + 2) : ℝ) : ℂ) = 2 * n + 2 := by
      rw [← Complex.ofReal_mul, s2]; push_cast; ring
    have hθ' : ((√((2 * (n : ℝ) + 2) * (2 * n + 1)) / (2 * n + 2) : ℝ) : ℂ) * (2 * n + 2) =
        ((√(2 * (n : ℝ) + 2) : ℝ) : ℂ) * ((√(2 * (n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← hθ]; push_cast; ring
    push_cast at m0' m1' s2' hθ' ⊢
    linear_combination (-(2 * (a : ℂ) * n)) * m0' + ((1 - (ν : ℂ)) * a * (2 * n + 2)) * m1' +
      (-(1 - (ν : ℂ)) * a * c1 * (starRingEnd ℂ) c0) * hθ' +
      ((1 - (ν : ℂ)) * a * c1 * (starRingEnd ℂ) c1) * s2'
  rw [e] at hcomb
  have := hcomb.unique hT2
  push_cast at this ⊢
  linear_combination this

/-- **The constrained Poincaré inequality on `h^⊥`** (Lemma `fuelcommonv4:poincare` in Hermite
coordinates): if `‖h‖² ≤ 2|⟨h₀, h⟩|²` (i.e. `C_h ≤ 2`) and `⟨h, u⟩ = 0`, then `a‖u‖² ≤ ‖u'‖²`. -/
lemma poincare_perp (u : ouDomain ha) (h : 𝓗)
    (hCh : ‖h‖ ^ 2 ≤ 2 * ‖inner ℂ (hermiteBasis ha 0 : 𝓗) h‖ ^ 2)
    (he : inner ℂ (hermiteBasis ha 0 : 𝓗) h ≠ 0) (hu : inner ℂ h (u : 𝓗) = 0) :
    a * ‖(u : 𝓗)‖ ^ 2 ≤ formD2 u := by
  set e : 𝓗 := hermiteBasis ha 0 with hedef
  have he1 : ‖e‖ = 1 := (hermiteBasis ha).orthonormal.1 0
  set c0 : ℂ := ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) 0 with hc0
  have hc0' : c0 = inner ℂ e (u : 𝓗) := by rw [hc0, HilbertBasis.repr_apply_apply]
  set w : 𝓗 := (u : 𝓗) - c0 • e with hw
  have hee : inner ℂ e e = 1 := by rw [inner_self_complex, he1]; norm_num
  have hew : inner ℂ e w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, hee, mul_one, ← hc0', sub_self]
  have hpyth : ‖(u : 𝓗)‖ ^ 2 = ‖c0‖ ^ 2 + ‖w‖ ^ 2 := by
    have horth : inner ℂ (c0 • e) w = 0 := by rw [inner_smul_left, hew, mul_zero]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [show c0 • e + w = (u : 𝓗) by rw [hw]; abel, norm_smul, he1, mul_one] at this
    nlinarith [this]
  set k : ℂ := inner ℂ e h with hk
  set h' : 𝓗 := h - k • e with hh'
  have heh' : inner ℂ e h' = 0 := by
    rw [hh', inner_sub_right, inner_smul_right, hee, mul_one, hk, sub_self]
  have hnh' : ‖h'‖ ^ 2 = ‖h‖ ^ 2 - ‖k‖ ^ 2 := by
    have horth : inner ℂ (k • e) h' = 0 := by rw [inner_smul_left, heh', mul_zero]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [show k • e + h' = h by rw [hh']; abel, norm_smul, he1, mul_one] at this
    nlinarith [this]
  have hhw : inner ℂ h' w = -(c0 * inner ℂ h e) := by
    have h1 : inner ℂ h (u : 𝓗) = c0 * inner ℂ h e + inner ℂ h w := by
      rw [show (u : 𝓗) = c0 • e + w by rw [hw]; abel, inner_add_right, inner_smul_right]
    rw [hu] at h1
    rw [hh', inner_sub_left, inner_smul_left, hew, mul_zero, sub_zero]
    linear_combination -h1
  have hke : ‖inner ℂ h e‖ = ‖k‖ := by rw [hk, ← inner_conj_symm, Complex.norm_conj]
  have hCS : ‖c0‖ * ‖k‖ ≤ ‖h'‖ * ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) h' w
    rw [hhw, norm_neg, norm_mul, hke] at this
    exact this
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr he
  have hh'k : ‖h'‖ ≤ ‖k‖ := by
    have : ‖h'‖ ^ 2 ≤ ‖k‖ ^ 2 := by rw [hnh']; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hcw : ‖c0‖ ≤ ‖w‖ := by
    have : ‖c0‖ * ‖k‖ ≤ ‖w‖ * ‖k‖ := by
      calc ‖c0‖ * ‖k‖ ≤ ‖h'‖ * ‖w‖ := hCS
        _ ≤ ‖k‖ * ‖w‖ := mul_le_mul_of_nonneg_right hh'k (norm_nonneg _)
        _ = ‖w‖ * ‖k‖ := mul_comm _ _
    exact le_of_mul_le_mul_right this hk0
  have hform := form_ge ha u
  rw [← hc0] at hform
  have hc2 : ‖c0‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcw 2
  have : 2 * a * (‖(u : 𝓗)‖ ^ 2 - ‖c0‖ ^ 2) ≤ formD2 u := hform
  nlinarith

end NumRange2


/-! ### The a priori bound on `Y_f = h^⊥` -/

section Apriori

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

lemma mulOp_inner_self_im (u : 𝓗) : (inner ℂ u (mulOp V hV hK0 hK u)).im = 0 := by
  have h := inner_mulOp V hV hK0 hK u u
  rw [← inner_conj_symm (mulOp V hV hK0 hK u) u] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- **The form identity** in Hermite coordinates: `⟨u, -Tu⟩ = νD2 + (1 - ν)a⟨B, A⟩ - ⟨u, M_Vu⟩`. -/
lemma commonOp_inner (u : ouDomain ha) :
    inner ℂ (u : 𝓗) (-(𝐓 u)) = ((ν * formD2 u : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ (seqB u) (seqA u) -
        inner ℂ (u : 𝓗) (mulOp V hV hK0 hK (u : 𝓗)) := by
  rw [inner_neg_right, commonOp, inner_add_right, inner_lam_ouGen]; ring

/-- **The real-form identity** (`fuelcommonv4:realform`):
`Re⟨u, -Tu⟩ = ν‖u'‖² + (1 - ν)a²/2·‖xu‖² + E2 - ((1 - ν)a/2 + μ)‖u‖²` with `‖xu‖² = ‖B‖²/a`
and `E2 = μ‖u‖² - Re⟨u, M_Vu⟩ = ∫(μ - V)|u|²m ≥ 0`. -/
lemma commonOp_realform (ha : 0 < a) {μ : ℝ} (u : ouDomain ha) :
    (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).re =
      ν * formD2 u + (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) +
        (μ * ‖(u : 𝓗)‖ ^ 2 - (inner ℂ (u : 𝓗) (mulOp V hV hK0 hK (u : 𝓗))).re) -
          ((1 - ν) * a / 2 + μ) * ‖(u : 𝓗)‖ ^ 2 := by
  rw [commonOp_inner, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have h := re_inner_seqB_seqA u
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  linear_combination ((1 - ν) * a) * h

/-- **The imaginary part** (`|Im⟨-Tu, u⟩| ≤ (1 - ν)a‖xu‖‖u'‖`). -/
lemma commonOp_imag (u : ouDomain ha) :
    (inner ℂ (u : 𝓗) (-(𝐓 u))).im ^ 2 ≤ ((1 - ν) * a) ^ 2 * (‖seqB u‖ ^ 2 / a) * formD2 u := by
  rw [commonOp_inner, Complex.sub_im, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.im_ofReal_mul, mulOp_inner_self_im, sub_zero, mul_pow]
  have h1 : (inner ℂ (seqB u) (seqA u)).im ^ 2 ≤ ‖inner ℂ (seqB u) (seqA u)‖ ^ 2 := by
    have := Complex.abs_im_le_norm (inner ℂ (seqB u) (seqA u))
    nlinarith [abs_nonneg (inner ℂ (seqB u) (seqA u)).im, sq_abs (inner ℂ (seqB u) (seqA u)).im]
  have h2 := norm_inner_seqB_seqA_sq u
  calc ((1 - ν) * a) ^ 2 * (inner ℂ (seqB u) (seqA u)).im ^ 2 ≤
        ((1 - ν) * a) ^ 2 * ((‖seqB u‖ ^ 2 / a) * formD2 u) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ((1 - ν) * a) ^ 2 * (‖seqB u‖ ^ 2 / a) * formD2 u := by ring

/-- **Theorem `fuelcommonv4:resolvent`, the a priori estimate**: for `ν ∈ [1/2, 1]`, `μ ≤ a/20`,
`V ≤ μ`, and `h` with `C_h ≤ 2`, every `u` in the domain with `⟨h, u⟩ = 0` satisfies
`Re⟨-Tu, u⟩ ≥ (a/5)‖u‖²` (equation `fuelcommonv4:coercive`) and
`‖(z - T)u‖ ≥ (a + |z|)/12·‖u‖` for `Re z ≥ -a/16`. -/
theorem commonOp_apriori (ha : 0 < a) {μ : ℝ} (hμ : μ ≤ a / 20) (hVμ : ∀ x, V x ≤ μ) (h : 𝓗)
    (hCh : ‖h‖ ^ 2 ≤ 2 * ‖inner ℂ (hermiteBasis ha 0 : 𝓗) h‖ ^ 2)
    (he : inner ℂ (hermiteBasis ha 0 : 𝓗) h ≠ 0) (u : ouDomain ha) (hu : inner ℂ h (u : 𝓗) = 0) :
    a / 5 * ‖(u : 𝓗)‖ ^ 2 ≤ (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).re ∧
      ∀ z : ℂ, -(a / 16) ≤ z.re →
        (a + ‖z‖) / 12 * ‖(u : 𝓗)‖ ≤ ‖z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u‖ := by
  have hE := re_inner_mulOp_le V hV hK0 hK hVμ (u : 𝓗)
  exact fuel_resolvent_abstract ha ⟨hν1, hν2⟩ hμ (formD2_nonneg u) (by positivity)
    (by linarith) (commonOp_realform ha u) (commonOp_imag u) (poincare_perp u h hCh he hu)

end Apriori


/-! ### The resolvent on `Y_f` by the method of continuity -/

section Existence

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The standing hypotheses of Theorem `fuelcommonv4:resolvent`: `μ ≤ a/20`, `V ≤ μ`, `TF = 0`,
`hvec` is a left null vector of `T` (`⟨hvec, Tu⟩ = 0`), `⟨hvec, F⟩ ≠ 0`, and `C_h ≤ 2`. -/
structure CommonHyp (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (μ : ℝ) (F : ouDomain ha)
    (hvec : Lp ℂ 2 (ouMeasure a)) : Prop where
  hμ : μ ≤ a / 20
  hVμ : ∀ x, V x ≤ μ
  hF : commonOp ha hν1 hν2 V hV hK0 hK F = 0
  hleft : ∀ u : ouDomain ha, inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK u) = 0
  hhF : inner ℂ hvec (F : Lp ℂ 2 (ouMeasure a)) ≠ 0
  hCh : ‖hvec‖ ^ 2 ≤ 2 * ‖inner ℂ (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) hvec‖ ^ 2

/-- The spectral projection `P_fg = (⟨hvec, g⟩/⟨hvec, F⟩)F` (equation `fuelv4:residue` in the common
space). -/
noncomputable def commonProj (hvec F : 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  ((inner ℂ hvec F)⁻¹ • innerSL ℂ hvec).smulRight F

lemma commonProj_apply (hvec F g : 𝓗) :
    commonProj hvec F g = (inner ℂ hvec g / inner ℂ hvec F) • F := by
  rw [commonProj, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

lemma inner_sub_commonProj (hvec F g : 𝓗) (hhF : inner ℂ hvec F ≠ 0) :
    inner ℂ hvec (g - commonProj hvec F g) = 0 := by
  rw [commonProj_apply, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hhF, sub_self]

lemma commonProj_of_perp (hvec F g : 𝓗) (hg : inner ℂ hvec g = 0) : commonProj hvec F g = 0 := by
  rw [commonProj_apply, hg, zero_div, zero_smul]

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

namespace CommonHyp

lemma he (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    inner ℂ (hermiteBasis ha 0 : 𝓗) hvec ≠ 0 := by
  intro h0
  have := H.hCh
  rw [h0, norm_zero] at this
  have hh : hvec = 0 := by
    have : ‖hvec‖ ^ 2 ≤ 0 := by simpa using this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg hvec])
  exact H.hhF (by rw [hh, inner_zero_left])

lemma apriori (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (u : ouDomain ha)
    (hu : inner ℂ hvec (u : 𝓗) = 0) (z : ℂ) (hz : -(a / 16) ≤ z.re) :
    (a + ‖z‖) / 12 * ‖(u : 𝓗)‖ ≤ ‖z • (u : 𝓗) - 𝐓 u‖ :=
  (commonOp_apriori ha H.hμ H.hVμ hvec H.hCh H.he u hu).2 z hz

/-- Solvability of `(z - T)v = g` in `D ∩ Y_f` for every `g ∈ Y_f`. -/
def Surj (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) : Prop :=
  ∀ g : 𝓗, inner ℂ hvec g = 0 → ∃ v : ouDomain ha, inner ℂ hvec (v : 𝓗) = 0 ∧ z • (v : 𝓗) - 𝐓 v = g

lemma unique (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) (hz : -(a / 16) ≤ z.re)
    (v w : ouDomain ha) (hvv : inner ℂ hvec (v : 𝓗) = 0) (hww : inner ℂ hvec (w : 𝓗) = 0)
    (heq : z • (v : 𝓗) - 𝐓 v = z • (w : 𝓗) - 𝐓 w) : v = w := by
  have hvw : inner ℂ hvec ((v - w : ouDomain ha) : 𝓗) = 0 := by
    rw [Submodule.coe_sub, inner_sub_right, hvv, hww, sub_self]
  have hb := H.apriori (v - w) hvw z hz
  have e : z • ((v - w : ouDomain ha) : 𝓗) - 𝐓 (v - w) = 0 := by
    have : 𝐓 (v - w) = 𝐓 v - 𝐓 w := by
      have h1 : 𝐓 (v - w) + 𝐓 w = 𝐓 v := by rw [← commonOp_add, sub_add_cancel]
      exact eq_sub_of_add_eq h1
    rw [this, Submodule.coe_sub, smul_sub]
    rw [← sub_eq_zero] at heq
    rw [← heq]; abel
  rw [e, norm_zero] at hb
  have hpos : 0 < (a + ‖z‖) / 12 := by positivity
  have : ‖((v - w : ouDomain ha) : 𝓗)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg ((v - w : ouDomain ha) : 𝓗)]) (norm_nonneg _)
  have h0 : ((v - w : ouDomain ha) : 𝓗) = 0 := norm_eq_zero.mp this
  rw [Submodule.coe_sub, sub_eq_zero] at h0
  exact Subtype.ext h0

/-- The solution operator `S(z) = (z - T_Y)⁻¹(I - P_f)` at a point where `z - T_Y` is solvable,
as a bounded operator with `‖S(z)g‖ ≤ 12‖(I - P_f)g‖/(a + |z|)`. -/
theorem solution_operator (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (hS : H.Surj z) :
    ∃ S : 𝓗 →L[ℂ] 𝓗, ∀ g : 𝓗, ∃ hmem : S g ∈ ouDomain ha, inner ℂ hvec (S g) = 0 ∧
      z • S g - 𝐓 ⟨S g, hmem⟩ = g - commonProj hvec (F : 𝓗) g ∧
      (a + ‖z‖) / 12 * ‖S g‖ ≤ ‖g - commonProj hvec (F : 𝓗) g‖ := by
  have hP : ∀ g : 𝓗, inner ℂ hvec (g - commonProj hvec (F : 𝓗) g) = 0 :=
    fun g => inner_sub_commonProj hvec (F : 𝓗) g H.hhF
  choose sol hsol using fun g : 𝓗 => hS (g - commonProj hvec (F : 𝓗) g) (hP g)
  have hlin_add : ∀ g₁ g₂, sol (g₁ + g₂) = sol g₁ + sol g₂ := by
    intro g₁ g₂
    apply H.unique z hz
    · exact (hsol (g₁ + g₂)).1
    · rw [Submodule.coe_add, inner_add_right, (hsol g₁).1, (hsol g₂).1, add_zero]
    · rw [(hsol (g₁ + g₂)).2, commonOp_add, Submodule.coe_add, smul_add, map_add]
      rw [show z • ((sol g₁ : ouDomain ha) : 𝓗) + z • ((sol g₂ : ouDomain ha) : 𝓗) -
          (𝐓 (sol g₁) + 𝐓 (sol g₂)) = (z • ((sol g₁ : ouDomain ha) : 𝓗) - 𝐓 (sol g₁)) +
            (z • ((sol g₂ : ouDomain ha) : 𝓗) - 𝐓 (sol g₂)) by abel, (hsol g₁).2, (hsol g₂).2]
      abel
  have hlin_smul : ∀ (c : ℂ) g, sol (c • g) = c • sol g := by
    intro c g
    apply H.unique z hz
    · exact (hsol (c • g)).1
    · rw [Submodule.coe_smul, inner_smul_right, (hsol g).1, mul_zero]
    · rw [(hsol (c • g)).2, commonOp_smul, Submodule.coe_smul, smul_comm z c, ← smul_sub,
        (hsol g).2, map_smul, smul_sub]
  set C : ℝ := 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) with hC
  have hpos : 0 < a + ‖z‖ := by positivity
  let L : 𝓗 →ₗ[ℂ] 𝓗 :=
    { toFun := fun g => (sol g : 𝓗)
      map_add' := fun g₁ g₂ => by rw [hlin_add, Submodule.coe_add]
      map_smul' := fun c g => by rw [hlin_smul, Submodule.coe_smul, RingHom.id_apply] }
  have hbound : ∀ g, (a + ‖z‖) / 12 * ‖(sol g : 𝓗)‖ ≤ ‖g - commonProj hvec (F : 𝓗) g‖ := by
    intro g
    have := H.apriori (sol g) (hsol g).1 z hz
    rwa [(hsol g).2] at this
  refine ⟨L.mkContinuous C (fun g => ?_), fun g => ⟨(sol g).2, (hsol g).1, (hsol g).2, hbound g⟩⟩
  have h1 := hbound g
  have h2 : ‖g - commonProj hvec (F : 𝓗) g‖ ≤
      ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ * ‖g‖ := by
    have := (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)).le_opNorm g
    simpa using this
  show ‖(sol g : 𝓗)‖ ≤ C * ‖g‖
  rw [hC, div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [norm_nonneg ((sol g : ouDomain ha) : 𝓗)]

end CommonHyp


namespace CommonHyp

lemma norm_solution_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (S : 𝓗 →L[ℂ] 𝓗)
    (hS : ∀ g : 𝓗, (a + ‖z‖) / 12 * ‖S g‖ ≤ ‖g - commonProj hvec (F : 𝓗) g‖) :
    ‖S‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) := by
  have hpos : 0 < a + ‖z‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have h1 := hS g
  have h2 : ‖g - commonProj hvec (F : 𝓗) g‖ ≤
      ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ * ‖g‖ := by
    have := (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)).le_opNorm g
    simpa using this
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [norm_nonneg (S g)]

/-- **The continuation step**: solvability at `z₀` (`Re z₀ ≥ -a/16`) propagates to every `z` with
`|z - z₀|·12‖I - P_f‖/a < 1`. -/
lemma step (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z₀ : ℂ) (hz₀ : -(a / 16) ≤ z₀.re)
    (hS : H.Surj z₀) (z : ℂ)
    (hzz : ‖z - z₀‖ * (12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a) < 1) :
    H.Surj z := by
  obtain ⟨S, hS'⟩ := H.solution_operator z₀ hz₀ hS
  have hSb : ∀ g : 𝓗, (a + ‖z₀‖) / 12 * ‖S g‖ ≤ ‖g - commonProj hvec (F : 𝓗) g‖ :=
    fun g => (hS' g).2.2.2
  have hSn := H.norm_solution_le z₀ hz₀ S hSb
  have hSn' : ‖S‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a :=
    hSn.trans (div_le_div_of_nonneg_left (by positivity) ha (by linarith [norm_nonneg z₀]))
  set t : 𝓗 →L[ℂ] 𝓗 := (z - z₀) • S with ht
  have htn : ‖-t‖ < 1 := by
    rw [norm_neg, ht]
    calc ‖(z - z₀) • S‖ ≤ ‖z - z₀‖ * ‖S‖ := (norm_smul _ _).le
      _ ≤ ‖z - z₀‖ * (12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a) :=
          mul_le_mul_of_nonneg_left hSn' (norm_nonneg _)
      _ < 1 := hzz
  set U := Units.oneSub (-t) htn with hU
  intro g hg
  set v : 𝓗 := (((U⁻¹ : (𝓗 →L[ℂ] 𝓗)ˣ) : 𝓗 →L[ℂ] 𝓗)) g with hv
  have hvt : v + t v = g := by
    have h := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 => A g) (Units.mul_inv U)
    simp only [hU, Units.val_oneSub, sub_neg_eq_add, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at h
    exact h
  obtain ⟨hmem, hperp, heq, -⟩ := hS' v
  have hvY : inner ℂ hvec v = 0 := by
    have : v = g - t v := by rw [← hvt]; abel
    rw [this, inner_sub_right, hg, ht, ContinuousLinearMap.smul_apply, inner_smul_right, hperp,
      mul_zero, sub_zero]
  refine ⟨⟨S v, hmem⟩, hperp, ?_⟩
  have hPv : commonProj hvec (F : 𝓗) v = 0 := commonProj_of_perp hvec (F : 𝓗) v hvY
  rw [hPv, sub_zero] at heq
  calc z • S v - 𝐓 ⟨S v, hmem⟩ = (z₀ • S v - 𝐓 ⟨S v, hmem⟩) + (z - z₀) • S v := by
        rw [sub_smul]; abel
    _ = v + t v := by rw [heq, ht, ContinuousLinearMap.smul_apply]
    _ = g := hvt

/-- **Solvability on the whole half-plane** `Re z ≥ -a/16` (method of continuity from a large real
`s`, using the uniform a priori bound). -/
theorem surj_all (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) : H.Surj z := by
  set C := 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a with hC
  have hC0 : 0 ≤ C := by positivity
  set ρ := 1 / (C + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρC : ∀ r : ℝ, 0 ≤ r → r < ρ → r * C < 1 := by
    intro r hr0 hr
    have : r * C < ρ * (C + 1) := by nlinarith
    rw [hρ, one_div, inv_mul_cancel₀ (by positivity)] at this
    exact this
  set HP : Set ℂ := {w | -(a / 16) < w.re} with hHP
  set G : Set ℂ := {w | -(a / 16) < w.re ∧ H.Surj w} with hG
  have hGopen : IsOpen G := by
    rw [Metric.isOpen_iff]
    intro z₀ hz₀
    refine ⟨min ρ (z₀.re + a / 16), lt_min hρ0 (by linarith [hz₀.1]), fun w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : ‖w - z₀‖ < ρ := lt_of_lt_of_le hw (min_le_left _ _)
    have h2 : ‖w - z₀‖ < z₀.re + a / 16 := lt_of_lt_of_le hw (min_le_right _ _)
    have hre : |(w - z₀).re| ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at hre
    refine ⟨by linarith [neg_abs_le (w.re - z₀.re)], ?_⟩
    exact H.step z₀ hz₀.1.le hz₀.2 w (hρC _ (norm_nonneg _) h1)
  have hclosure : closure G ∩ HP ⊆ G := by
    rintro w ⟨hwc, hwH⟩
    obtain ⟨z₀, hz₀G, hd⟩ := Metric.mem_closure_iff.mp hwc ρ hρ0
    rw [dist_eq_norm] at hd
    exact ⟨hwH, H.step z₀ hz₀G.1.le hz₀G.2 w (hρC _ (norm_nonneg _) hd)⟩
  have hne : (HP ∩ G).Nonempty := by
    set s : ℝ := 4 * K + 1 with hs
    have hs0 : 0 < s := by linarith
    refine ⟨(s : ℂ), ?_, ?_, ?_⟩
    · show -(a / 16) < ((s : ℂ)).re; simp; linarith [ha]
    · show -(a / 16) < ((s : ℂ)).re; simp; linarith [ha]
    · intro g hg
      obtain ⟨u, hu⟩ := commonOp_large_surj (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := V) (hV := hV)
        (hK0 := hK0) (hK := hK) hs0 (by linarith) g
      refine ⟨u, ?_, hu⟩
      have h1 : inner ℂ hvec ((s : ℂ) • (u : 𝓗) - 𝐓 u) = 0 := by rw [hu, hg]
      rw [inner_sub_right, inner_smul_right, H.hleft u, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hs0.ne')
  have hconn : IsPreconnected HP := (convex_halfSpace_re_gt (-(a / 16))).isPreconnected
  have hsub := hconn.subset_of_closure_inter_subset hGopen hne hclosure
  -- the closed half-plane
  set z₀ : ℂ := z + ((ρ / 2 : ℝ) : ℂ) with hz₀
  have hz₀G : z₀ ∈ G := hsub (show -(a / 16) < z₀.re by simp [hz₀]; linarith)
  refine H.step z₀ hz₀G.1.le hz₀G.2 z (hρC _ (norm_nonneg _) ?_)
  rw [hz₀, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

end CommonHyp

end Existence


/-! ### The regular resolvent, the pole decomposition and the derivative bounds -/

section Resolvent

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

namespace CommonHyp

/-- **The regular resolvent** `R_m(z) = (z - T_Y)⁻¹(I - P_f)` on `Re z ≥ -a/16`. -/
noncomputable def regRes (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) : 𝓗 →L[ℂ] 𝓗 :=
  Classical.choose (H.solution_operator z hz (H.surj_all z hz))

lemma regRes_spec (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) :
    ∃ hmem : H.regRes z hz g ∈ ouDomain ha, inner ℂ hvec (H.regRes z hz g) = 0 ∧
      z • H.regRes z hz g - 𝐓 ⟨H.regRes z hz g, hmem⟩ = g - commonProj hvec (F : 𝓗) g ∧
      (a + ‖z‖) / 12 * ‖H.regRes z hz g‖ ≤ ‖g - commonProj hvec (F : 𝓗) g‖ :=
  Classical.choose_spec (H.solution_operator z hz (H.surj_all z hz)) g

lemma regRes_unique (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) (v : ouDomain ha) (hv : inner ℂ hvec (v : 𝓗) = 0)
    (heq : z • (v : 𝓗) - 𝐓 v = g - commonProj hvec (F : 𝓗) g) : H.regRes z hz g = v := by
  obtain ⟨hmem, hperp, hsol, -⟩ := H.regRes_spec z hz g
  have := H.unique z hz ⟨_, hmem⟩ v hperp hv (by rw [hsol, heq])
  exact congrArg Subtype.val this

/-- `‖R_m(z)‖ ≤ 12‖I - P_f‖/(a + |z|)` (equation `fuelcommonv4:Yresolvent` with the
projection). -/
lemma norm_regRes_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) :
    ‖H.regRes z hz‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) :=
  H.norm_solution_le z hz _ fun g => (H.regRes_spec z hz g).2.2.2

lemma regRes_of_perp (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) (hg : inner ℂ hvec g = 0) :
    (a + ‖z‖) / 12 * ‖H.regRes z hz g‖ ≤ ‖g‖ := by
  have := (H.regRes_spec z hz g).2.2.2
  rwa [commonProj_of_perp hvec (F : 𝓗) g hg, sub_zero] at this

/-- **The common-weight pole decomposition** (equation `fuelcommonv4:decomp`): for `z ≠ 0`,
`Re z ≥ -a/16`, `u = z⁻¹P_fg + R_m(z)g` lies in the domain, solves `(z - T)u = g`, and is the only
solution. -/
theorem pole_decomposition (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) (hz0 : z ≠ 0)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) :
    ∃ hmem : z⁻¹ • commonProj hvec (F : 𝓗) g + H.regRes z hz g ∈ ouDomain ha,
      z • (z⁻¹ • commonProj hvec (F : 𝓗) g + H.regRes z hz g) -
          𝐓 ⟨_, hmem⟩ = g ∧
      ∀ u : ouDomain ha, z • (u : 𝓗) - 𝐓 u = g →
        (u : 𝓗) = z⁻¹ • commonProj hvec (F : 𝓗) g + H.regRes z hz g := by
  obtain ⟨hmem, hperp, hsol, -⟩ := H.regRes_spec z hz g
  set c : ℂ := z⁻¹ * (inner ℂ hvec g / inner ℂ hvec (F : 𝓗)) with hc
  have hPg : z⁻¹ • commonProj hvec (F : 𝓗) g = c • (F : 𝓗) := by
    rw [commonProj_apply, smul_smul]
  have hmem' : z⁻¹ • commonProj hvec (F : 𝓗) g + H.regRes z hz g ∈ ouDomain ha := by
    rw [hPg]; exact (ouDomain ha).add_mem ((ouDomain ha).smul_mem c F.2) hmem
  have hsplit : (⟨_, hmem'⟩ : ouDomain ha) = c • F + ⟨_, hmem⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, hPg]
  refine ⟨hmem', ?_, ?_⟩
  · rw [hsplit, commonOp_add, commonOp_smul, H.hF, smul_zero, zero_add, smul_add]
    rw [show z • (z⁻¹ • commonProj hvec (F : 𝓗) g) + z • H.regRes z hz g -
        𝐓 ⟨H.regRes z hz g, hmem⟩ = z • (z⁻¹ • commonProj hvec (F : 𝓗) g) +
          (z • H.regRes z hz g - 𝐓 ⟨H.regRes z hz g, hmem⟩) by abel, hsol, smul_smul,
      mul_inv_cancel₀ hz0, one_smul]
    abel
  · intro u hu
    -- `P_fu = z⁻¹P_fg`
    have hPu : inner ℂ hvec (u : 𝓗) = z⁻¹ * inner ℂ hvec g := by
      have h1 : inner ℂ hvec (z • (u : 𝓗) - 𝐓 u) = inner ℂ hvec g := by rw [hu]
      rw [inner_sub_right, inner_smul_right, H.hleft u, sub_zero] at h1
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
    set u' : ouDomain ha := u - c • F with hu'
    have hu'perp : inner ℂ hvec (u' : 𝓗) = 0 := by
      rw [hu', Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right, hPu, hc]
      field_simp [H.hhF]
      ring
    have hu'eq : z • (u' : 𝓗) - 𝐓 u' = g - commonProj hvec (F : 𝓗) g := by
      have hT : 𝐓 u' = 𝐓 u := by
        have h1 : 𝐓 u' + 𝐓 (c • F) = 𝐓 u := by rw [← commonOp_add, hu', sub_add_cancel]
        rw [commonOp_smul, H.hF, smul_zero, add_zero] at h1
        exact h1
      rw [hT, hu', Submodule.coe_sub, Submodule.coe_smul, smul_sub, smul_smul,
        show z • (u : 𝓗) - (z * c) • (F : 𝓗) - 𝐓 u = (z • (u : 𝓗) - 𝐓 u) - (z * c) • (F : 𝓗) by
          abel, hu, commonProj_apply, hc, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    have := H.regRes_unique z hz g u' hu'perp hu'eq
    rw [hPg, this, hu', Submodule.coe_sub, Submodule.coe_smul]
    abel

/-- **The resolvent identity** `R_m(w) - R_m(z) = (z - w)R_m(z)R_m(w)`. -/
lemma regRes_identity (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z w : ℂ)
    (hz : -(a / 16) ≤ z.re) (hw : -(a / 16) ≤ w.re) :
    H.regRes w hw - H.regRes z hz = (z - w) • (H.regRes z hz * H.regRes w hw) := by
  ext g : 1
  obtain ⟨hmv, hpv, hsv, -⟩ := H.regRes_spec w hw g
  set v := H.regRes w hw g with hvdef
  obtain ⟨hm1, hp1, hs1, -⟩ := H.regRes_spec z hz g
  obtain ⟨hm2, hp2, hs2, -⟩ := H.regRes_spec z hz v
  have hPv : commonProj hvec (F : 𝓗) v = 0 := commonProj_of_perp hvec (F : 𝓗) v hpv
  rw [hPv, sub_zero] at hs2
  -- `x = R_m(z)g + (z - w)R_m(z)v` solves the same equation as `v`
  set x : ouDomain ha := ⟨_, hm1⟩ + (z - w) • ⟨_, hm2⟩ with hx
  have hxperp : inner ℂ hvec (x : 𝓗) = 0 := by
    rw [hx, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right, hp1, hp2,
      mul_zero, add_zero]
  have hxeq : z • (x : 𝓗) - 𝐓 x = z • ((⟨v, hmv⟩ : ouDomain ha) : 𝓗) - 𝐓 ⟨v, hmv⟩ := by
    have e1 : z • ((⟨v, hmv⟩ : ouDomain ha) : 𝓗) - 𝐓 ⟨v, hmv⟩ =
        (w • v - 𝐓 ⟨v, hmv⟩) + (z - w) • v := by
      show z • v - _ = _; rw [sub_smul]; abel
    rw [e1, hsv, hx, commonOp_add, commonOp_smul, Submodule.coe_add, Submodule.coe_smul, smul_add,
      smul_comm z (z - w)]
    rw [show z • H.regRes z hz g + (z - w) • z • H.regRes z hz v -
        (𝐓 ⟨_, hm1⟩ + (z - w) • 𝐓 ⟨_, hm2⟩) = (z • H.regRes z hz g - 𝐓 ⟨_, hm1⟩) +
          (z - w) • (z • H.regRes z hz v - 𝐓 ⟨_, hm2⟩) by rw [smul_sub]; abel, hs1, hs2]
  have := H.unique z hz x ⟨v, hmv⟩ hxperp hpv hxeq
  have hxv : (x : 𝓗) = v := congrArg Subtype.val this
  rw [hx, Submodule.coe_add, Submodule.coe_smul] at hxv
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]
  rw [← hvdef]
  nth_rewrite 1 [← hxv]
  abel

end CommonHyp

end Resolvent


/-! ### Holomorphy and the derivative bounds -/

section Deriv

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

namespace CommonHyp

/-- `R_m` as a total function of `z` (zero off the half-plane `Re z ≥ -a/16`). -/
noncomputable def Rm (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  if hz : -(a / 16) ≤ z.re then H.regRes z hz else 0

lemma Rm_eq (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) (hz : -(a / 16) ≤ z.re) :
    H.Rm z = H.regRes z hz := dif_pos hz

lemma norm_Rm_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) :
    ‖H.Rm z‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a := by
  rw [H.Rm_eq z hz]
  exact (H.norm_regRes_le z hz).trans
    (div_le_div_of_nonneg_left (by positivity) ha (by linarith [norm_nonneg z]))

/-- **`R_m` is holomorphic** on `Re z > -a/16`, with `∂_zR_m = -R_m²`. -/
theorem hasDerivAt_Rm (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) < z.re) : HasDerivAt H.Rm (-(H.Rm z * H.Rm z)) z := by
  rw [hasDerivAt_iff_isLittleO]
  set C := 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a with hC
  have hmem : {w : ℂ | -(a / 16) < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hO : (fun w => H.Rm w - H.Rm z - (w - z) • (-(H.Rm z * H.Rm z))) =O[𝓝 z]
      (fun w => ‖w - z‖ ^ 2) := by
    refine IsBigO.of_bound (C ^ 3) ?_
    filter_upwards [hmem] with w hw
    have hid := H.regRes_identity z w hz.le hw.le
    rw [H.Rm_eq w hw.le, H.Rm_eq z hz.le]
    set Rw := H.regRes w hw.le
    set Rz := H.regRes z hz.le
    have hid2 : Rw = Rz + (z - w) • (Rz * Rw) := by rw [← hid]; abel
    have hcomm : ∀ (c : ℂ) (A B : 𝓗 →L[ℂ] 𝓗), A * (c • B) = c • (A * B) := by
      intro c A B; ext g : 1
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]
    have h2 : Rz * Rw = Rz * Rz + (z - w) • (Rz * Rz * Rw) := by
      conv_lhs => rw [hid2]
      rw [mul_add, hcomm, ← mul_assoc]
    have e : Rw - Rz - (w - z) • (-(Rz * Rz)) = ((w - z) ^ 2) • (Rz * Rz * Rw) := by
      rw [hid, h2]; module
    have hnn : ‖‖w - z‖ ^ 2‖ = ‖w - z‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e, norm_smul, norm_pow, hnn]
    have hb1 : ‖Rz‖ ≤ C := by
      have := H.norm_Rm_le z hz.le; rwa [H.Rm_eq z hz.le] at this
    have hb2 : ‖Rw‖ ≤ C := by
      have := H.norm_Rm_le w hw.le; rwa [H.Rm_eq w hw.le] at this
    have hC0 : 0 ≤ C := by positivity
    have h3 : ‖Rz * Rz * Rw‖ ≤ C ^ 3 := by
      calc ‖Rz * Rz * Rw‖ ≤ ‖Rz * Rz‖ * ‖Rw‖ := norm_mul_le _ _
        _ ≤ (‖Rz‖ * ‖Rz‖) * ‖Rw‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (C * C) * C := mul_le_mul (mul_le_mul hb1 hb1 (norm_nonneg _) hC0) hb2
            (norm_nonneg _) (by positivity)
        _ = C ^ 3 := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  exact hO.trans_isLittleO (isLittleO_pow_sub_sub z one_lt_two)

/-- The iterated derivatives `∂_z^jR_m = (-1)^jj!R_m^{j+1}`. -/
theorem iteratedDeriv_Rm (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    ∀ j : ℕ, ∀ z : ℂ, -(a / 16) < z.re →
      iteratedDeriv j H.Rm z = (((-1 : ℂ) ^ j * j.factorial)) • H.Rm z ^ (j + 1) := by
  intro j
  induction j with
  | zero => intro z _; simp
  | succ j ih =>
    intro z hz
    have hopen : IsOpen {w : ℂ | -(a / 16) < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv j H.Rm =ᶠ[𝓝 z]
        fun w => (((-1 : ℂ) ^ j * j.factorial)) • H.Rm w ^ (j + 1) := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : HasDerivAt (fun w => (((-1 : ℂ) ^ j * j.factorial)) • H.Rm w ^ (j + 1))
        ((((-1 : ℂ) ^ j * j.factorial)) • (-((((j + 1 : ℕ) : ℂ)) • H.Rm z ^ (j + 1 + 1)))) z := by
      have := (resolvent_pow_hasDerivAt (H.hasDerivAt_Rm z hz) (j + 1)).const_smul
        (((-1 : ℂ) ^ j * j.factorial))
      convert this using 1
    rw [hd.deriv, Nat.factorial_succ]
    push_cast
    module

/-- The refined power bound: `R_m(z)^{j+1}g ∈ Y_f` and
`‖R_m(z)^{j+1}g‖ ≤ (12/(a + |z|))^{j+1}‖(I - P_f)g‖`. -/
lemma regRes_pow_bound (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) :
    ∀ j : ℕ, ∀ g : 𝓗, inner ℂ hvec ((H.regRes z hz ^ (j + 1)) g) = 0 ∧
      ‖(H.regRes z hz ^ (j + 1)) g‖ ≤ (12 / (a + ‖z‖)) ^ (j + 1) *
        ‖g - commonProj hvec (F : 𝓗) g‖ := by
  have hpos : 0 < a + ‖z‖ := by positivity
  intro j
  induction j with
  | zero =>
    intro g
    obtain ⟨-, hperp, -, hb⟩ := H.regRes_spec z hz g
    rw [zero_add, pow_one]
    refine ⟨hperp, ?_⟩
    rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [norm_nonneg ((H.regRes z hz) g)]
  | succ j ih =>
    intro g
    obtain ⟨hperp, hb⟩ := ih g
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    set y := (H.regRes z hz ^ (j + 1)) g
    obtain ⟨-, hperp2, -, -⟩ := H.regRes_spec z hz y
    refine ⟨hperp2, ?_⟩
    have h1 := H.regRes_of_perp z hz y hperp
    have h2 : ‖(H.regRes z hz) y‖ ≤ (12 / (a + ‖z‖)) * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; nlinarith [norm_nonneg ((H.regRes z hz) y)]
    calc ‖(H.regRes z hz) y‖ ≤ (12 / (a + ‖z‖)) * ‖y‖ := h2
      _ ≤ (12 / (a + ‖z‖)) * ((12 / (a + ‖z‖)) ^ (j + 1) * ‖g - commonProj hvec (F : 𝓗) g‖) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (12 / (a + ‖z‖)) ^ (j + 1 + 1) * ‖g - commonProj hvec (F : 𝓗) g‖ := by ring

/-- **The derivative bounds** (equation `fuelcommonv4:derivatives`):
`‖∂_z^jR_m(z)‖ ≤ j!·12^{j+1}‖I - P_f‖/(a + |z|)^{j+1}` on `Re z > -a/16`. -/
theorem norm_iteratedDeriv_Rm_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (j : ℕ) (z : ℂ)
    (hz : -(a / 16) < z.re) :
    ‖iteratedDeriv j H.Rm z‖ ≤ j.factorial * 12 ^ (j + 1) *
      ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) ^ (j + 1) := by
  have hpos : 0 < a + ‖z‖ := by positivity
  rw [H.iteratedDeriv_Rm j z hz, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Complex.norm_natCast, H.Rm_eq z hz.le]
  have hpow : ‖H.regRes z hz.le ^ (j + 1)‖ ≤ (12 / (a + ‖z‖)) ^ (j + 1) *
      ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have := (H.regRes_pow_bound z hz.le j g).2
    have h2 : ‖g - commonProj hvec (F : 𝓗) g‖ ≤
        ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ * ‖g‖ := by
      have := (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)).le_opNorm g
      simpa using this
    calc _ ≤ (12 / (a + ‖z‖)) ^ (j + 1) * ‖g - commonProj hvec (F : 𝓗) g‖ := this
      _ ≤ (12 / (a + ‖z‖)) ^ (j + 1) *
          (‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  calc (j.factorial : ℝ) * ‖H.regRes z hz.le ^ (j + 1)‖ ≤
        j.factorial * ((12 / (a + ‖z‖)) ^ (j + 1) *
          ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [div_pow]; field_simp

end CommonHyp

end Deriv


/-! ### Theorem `fuelcommonv4:resolvent` (packaged) -/

section Packaged

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

namespace CommonHyp

/-- **`‖(z - T_m)⁻¹‖ ≤ C/|z|`** away from zero in the half-plane, with `C = ‖P_f‖ + 12‖I - P_f‖`. -/
lemma resolvent_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) (hz0 : z ≠ 0)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) (u : ouDomain ha) (hu : z • (u : 𝓗) - 𝐓 u = g) :
    ‖(u : 𝓗)‖ ≤ (‖commonProj hvec (F : 𝓗)‖ +
      12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖) / ‖z‖ * ‖g‖ := by
  obtain ⟨-, -, huniq⟩ := H.pole_decomposition z hz0 hz g
  rw [huniq u hu]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖z⁻¹ • commonProj hvec (F : 𝓗) g‖ ≤ ‖commonProj hvec (F : 𝓗)‖ / ‖z‖ * ‖g‖ := by
    rw [norm_smul, norm_inv, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
  have h2 : ‖H.regRes z hz g‖ ≤
      12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / ‖z‖ * ‖g‖ := by
    refine ((H.regRes z hz).le_opNorm g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (H.norm_regRes_le z hz).trans
      (div_le_div_of_nonneg_left (by positivity) hzn (by linarith))
  calc _ ≤ ‖z⁻¹ • commonProj hvec (F : 𝓗) g‖ + ‖H.regRes z hz g‖ := norm_add_le _ _
    _ ≤ _ := by
      have := add_le_add h1 h2
      rw [← add_mul, ← add_div] at this
      exact this

end CommonHyp

/-- **Theorem `fuelcommonv4:resolvent`** (common-weight scalar resolvent, Hermite realization):
under `CommonHyp` (`ν ∈ [1/2, 1]`, `μ ≤ a/20`, `V ≤ μ`, `TF = 0`, `h` a left null vector with
`⟨h, F⟩ ≠ 0` and `C_h ≤ 2`):
* `Re⟨-T_Yu, u⟩ ≥ (a/5)‖u‖²` on `D ∩ Y_f` (equation `fuelcommonv4:coercive`);
* for `Re z ≥ -a/16`: `(z - T_Y)` is invertible on `Y_f` with `‖R_m(z)‖ ≤ 12‖I - P_f‖/(a + |z|)`
  (equation `fuelcommonv4:Yresolvent`);
* for `z ≠ 0` in the half-plane, `(z - T_m)⁻¹ = P_f/z + R_m(z)` (equation `fuelcommonv4:decomp`),
  `‖(z - T_m)⁻¹‖ ≤ C/|z|`;
* `R_m` is holomorphic on `Re z > -a/16` with
  `‖∂_z^jR_m(z)‖ ≤ j!12^{j+1}‖I - P_f‖/(a + |z|)^{j+1}` (equation `fuelcommonv4:derivatives`). -/
theorem fuelcommonv4_resolvent (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    (∀ u : ouDomain ha, inner ℂ hvec (u : 𝓗) = 0 →
      a / 5 * ‖(u : 𝓗)‖ ^ 2 ≤ (inner ℂ (u : 𝓗) (-(𝐓 u))).re) ∧
    (∀ z : ℂ, -(a / 16) ≤ z.re →
      ‖H.Rm z‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) ∧
      ∀ g : 𝓗, inner ℂ hvec g = 0 → (a + ‖z‖) / 12 * ‖H.Rm z g‖ ≤ ‖g‖) ∧
    (∀ z : ℂ, z ≠ 0 → -(a / 16) ≤ z.re → ∀ g : 𝓗,
      ∃ hmem : z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g ∈ ouDomain ha,
        z • (z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g) - 𝐓 ⟨_, hmem⟩ = g ∧
        ∀ u : ouDomain ha, z • (u : 𝓗) - 𝐓 u = g →
          (u : 𝓗) = z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g) ∧
    (∀ z : ℂ, -(a / 16) < z.re → HasDerivAt H.Rm (-(H.Rm z * H.Rm z)) z) ∧
    (∀ (j : ℕ) (z : ℂ), -(a / 16) < z.re →
      ‖iteratedDeriv j H.Rm z‖ ≤ j.factorial * 12 ^ (j + 1) *
        ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) ^ (j + 1)) := by
  refine ⟨fun u hu => (commonOp_apriori ha H.hμ H.hVμ hvec H.hCh H.he u hu).1, fun z hz => ?_,
    fun z hz0 hz g => ?_, fun z hz => H.hasDerivAt_Rm z hz,
    fun j z hz => H.norm_iteratedDeriv_Rm_le j z hz⟩
  · rw [H.Rm_eq z hz]
    exact ⟨H.norm_regRes_le z hz, fun g hg => H.regRes_of_perp z hz g hg⟩
  · rw [H.Rm_eq z hz]
    exact H.pole_decomposition z hz0 hz g

end Packaged

end ThermoBlowup
