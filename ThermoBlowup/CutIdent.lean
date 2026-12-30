/-
# Task I, part 1: the change of variables `x = x(η)` and the gauge (milestone M1)

With `x(η) = 1 + (η - c₀)/P` (`xOf`), its inverse `η(x) = c₀ + P(x - 1)` (`ηOf`) and the
flat gauge `β = a/(4ν)` (`gβ`):

* `gauge_operator` (**the exact transformation**): if `w` has derivatives `w', w''` at `η`, then
  `û(x) = e^{βx²}w(η(x))` has derivatives `û'`, `û''` at `x = x(η)` (explicit formulas), and
  `-νû'' + axû' + (z - μ + E)û = νP² e^{βx²}(-w'' + W w)`, where
  `W = q + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)` and `q = E/(νP²)`: the scalar operator
  `-ν∂ₓ² + ax∂ₓ + (z - μ + E)` (the project's `z - T`, `T = ν∂² - ax∂ + V`, `V = μ - E`) becomes
  `νP²` times the Robin operator `𝓕_z` of `(nativesectorv4:operator)`.
* `common_gauge`: the common-weight representative `√m û = e^{-ax²/4}û` equals `e^{b₀x²}w`,
  `b₀ = a(1 - ν)/(4ν)`: this is the gauge `e^{b₀x²}` of `𝔑_z`.
* `integral_Ioi_affine`, `integrableOn_Ioi_affine_iff`, `integral_xOf_Ioi`,
  `integrableOn_xOf_Ioi_iff`, `intervalIntegral_xOf`: the pairing identity `dη = P dx`, i.e.
  `∫_{η > η₀} F(x(η)) dη = P ∫_{x > x(η₀)} F(x) dx` (and on bounded intervals), with
  integrability transferred both ways.
-/
import ThermoBlowup.SectorGreen9

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.CutIdent

/-! ### The parameters -/

/-- The flat gauge exponent `β = a/(4ν)`. -/
noncomputable def gβ (a ν : ℝ) : ℝ := a / (4 * ν)

/-- The common-weight exponent `b₀ = a(1 - ν)/(4ν)`. -/
noncomputable def gb₀ (a ν : ℝ) : ℝ := a * (1 - ν) / (4 * ν)

lemma gβ_sub (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) : gβ a ν - a / 4 = gb₀ a ν := by
  unfold gβ gb₀; field_simp

lemma two_gβ (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) : 2 * gβ a ν = a / (2 * ν) := by
  unfold gβ; field_simp; ring

lemma four_ν_gβ (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) : 4 * ν * gβ a ν = a := by
  unfold gβ; field_simp

/-- `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def xOf (P c₀ η : ℝ) : ℝ := 1 + (η - c₀) / P

/-- `η(x) = c₀ + P(x - 1)`. -/
noncomputable def ηOf (P c₀ x : ℝ) : ℝ := c₀ + P * (x - 1)

lemma xOf_ηOf {P : ℝ} (hP : P ≠ 0) (c₀ x : ℝ) : xOf P c₀ (ηOf P c₀ x) = x := by
  unfold xOf ηOf; field_simp; ring

lemma ηOf_xOf {P : ℝ} (hP : P ≠ 0) (c₀ η : ℝ) : ηOf P c₀ (xOf P c₀ η) = η := by
  unfold xOf ηOf; field_simp; ring

lemma xOf_eq (P c₀ η : ℝ) : xOf P c₀ η = P⁻¹ * η + (1 - c₀ / P) := by
  unfold xOf; ring

lemma ηOf_eq (P c₀ x : ℝ) : ηOf P c₀ x = P * x + (c₀ - P) := by
  unfold ηOf; ring

/-! ### The exact transformation of the operator -/

/-- The first derivative of `û(x) = e^{βx²}w(η(x))`. -/
noncomputable def gU1 (β P c₀ : ℝ) (w w1 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp (β * x ^ 2) : ℂ) * ((P : ℂ) * w1 (ηOf P c₀ x) + ((2 * β * x : ℝ) : ℂ) * w (ηOf P c₀ x))

/-- The second derivative of `û`. -/
noncomputable def gU2 (β P c₀ : ℝ) (w w1 w2 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp (β * x ^ 2) : ℂ) * ((P : ℂ) ^ 2 * w2 (ηOf P c₀ x) +
    ((4 * β * x * P : ℝ) : ℂ) * w1 (ηOf P c₀ x) +
      ((2 * β + 4 * β ^ 2 * x ^ 2 : ℝ) : ℂ) * w (ηOf P c₀ x))

lemma hasDerivAt_ηOf (P c₀ x : ℝ) : HasDerivAt (ηOf P c₀) P x := by
  have h := (((hasDerivAt_id x).sub_const 1).const_mul P).const_add c₀
  have e : ηOf P c₀ = fun x => c₀ + P * (id x - 1) := by funext t; simp [ηOf]
  rw [e]
  convert h using 1
  ring

lemma hasDerivAt_expsq (β x : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.exp (β * x ^ 2) : ℂ))
      ((Real.exp (β * x ^ 2) : ℂ) * ((2 * β * x : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun x : ℝ => β * x ^ 2) (β * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul β)
  have h2 := (h1.exp).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_gU {β P c₀ x : ℝ} {w w1 : ℝ → ℂ}
    (hw : HasDerivAt w (w1 (ηOf P c₀ x)) (ηOf P c₀ x)) :
    HasDerivAt (fun x => (Real.exp (β * x ^ 2) : ℂ) * w (ηOf P c₀ x)) (gU1 β P c₀ w w1 x) x := by
  have h1 := hasDerivAt_expsq β x
  have h2 : HasDerivAt (fun x => w (ηOf P c₀ x)) (w1 (ηOf P c₀ x) * P) x := by
    have := hw.scomp x (hasDerivAt_ηOf P c₀ x)
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
  refine (h1.mul h2).congr_deriv ?_
  unfold gU1; push_cast; ring

lemma hasDerivAt_gU1 {β P c₀ x : ℝ} {w w1 w2 : ℝ → ℂ}
    (hw : HasDerivAt w (w1 (ηOf P c₀ x)) (ηOf P c₀ x))
    (hw1 : HasDerivAt w1 (w2 (ηOf P c₀ x)) (ηOf P c₀ x)) :
    HasDerivAt (gU1 β P c₀ w w1) (gU2 β P c₀ w w1 w2 x) x := by
  have h1 := hasDerivAt_expsq β x
  have hη := hasDerivAt_ηOf P c₀ x
  have hw' : HasDerivAt (fun x => w (ηOf P c₀ x)) (w1 (ηOf P c₀ x) * P) x := by
    have := hw.scomp x hη
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
  have hw1' : HasDerivAt (fun x => w1 (ηOf P c₀ x)) (w2 (ηOf P c₀ x) * P) x := by
    have := hw1.scomp x hη
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
  have hlin : HasDerivAt (fun x : ℝ => ((2 * β * x : ℝ) : ℂ)) ((2 * β : ℝ) : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul (2 * β)).ofReal_comp
    simpa using this
  have hin : HasDerivAt (fun x => (P : ℂ) * w1 (ηOf P c₀ x) + ((2 * β * x : ℝ) : ℂ) * w (ηOf P c₀ x))
      ((P : ℂ) * (w2 (ηOf P c₀ x) * P) + (((2 * β : ℝ) : ℂ) * w (ηOf P c₀ x) +
        ((2 * β * x : ℝ) : ℂ) * (w1 (ηOf P c₀ x) * P))) x :=
    (hw1'.const_mul (P : ℂ)).add (hlin.mul hw')
  refine (h1.mul hin).congr_deriv ?_
  unfold gU2; push_cast; ring

/-- **The exact transformation (M1)**: for `û(x) = e^{βx²}w(η(x))` with `β = a/(4ν)`,
`-νû'' + axû' + (z - μ + E)û = νP² e^{βx²}(-w'' + W w)` at `η = η(x)`, where
`W = E/(νP²) + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)`. -/
theorem gauge_operator {a ν P c₀ μ E x : ℝ} {z : ℂ} (hν : ν ≠ 0) (hP : P ≠ 0)
    (w w1 w2 : ℝ → ℂ) :
    -(ν : ℂ) * gU2 (gβ a ν) P c₀ w w1 w2 x + ((a * x : ℝ) : ℂ) * gU1 (gβ a ν) P c₀ w w1 x +
        (z - μ + E) * ((Real.exp (gβ a ν * x ^ 2) : ℂ) * w (ηOf P c₀ x)) =
      ((ν * P ^ 2 : ℝ) : ℂ) * (Real.exp (gβ a ν * x ^ 2) : ℂ) *
        (-w2 (ηOf P c₀ x) + ((E / (ν * P ^ 2) : ℝ) + (z - μ - a / 2) / ((ν * P ^ 2 : ℝ) : ℂ) +
          ((a ^ 2 * x ^ 2 / (4 * ν ^ 2 * P ^ 2) : ℝ) : ℂ)) * w (ηOf P c₀ x)) := by
  have h4 : (4 * ν * gβ a ν : ℂ) = a := by exact_mod_cast four_ν_gβ a hν
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have hb : (gβ a ν : ℂ) = a / (4 * ν) := by unfold gβ; push_cast; ring
  unfold gU2 gU1
  push_cast
  rw [hb]
  field_simp
  ring

/-- **The gauge of the common weight**: `e^{-ax²/4} e^{βx²} = e^{b₀x²}`, so the common-weight
representative `√m û` of `û = e^{βx²}w` is `e^{b₀x²}w`. -/
theorem common_gauge (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) (x : ℝ) :
    Real.exp (-(a * x ^ 2) / 4) * Real.exp (gβ a ν * x ^ 2) = Real.exp (gb₀ a ν * x ^ 2) := by
  rw [← Real.exp_add, ← gβ_sub a hν]; ring_nf

/-! ### The change of variables `dη = P dx` -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_Ioi_add_right (F : ℝ → E) (s d : ℝ) :
    ∫ t in Ioi s, F (t + d) = ∫ x in Ioi (s + d), F x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h := integral_add_right_eq_self (μ := volume) ((Ioi (s + d)).indicator F) d
  rw [← h]
  congr 1
  funext t
  by_cases ht : t ∈ Ioi s
  · rw [indicator_of_mem ht, indicator_of_mem (show t + d ∈ Ioi (s + d) by
      simp only [mem_Ioi] at ht ⊢; linarith)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (show t + d ∉ Ioi (s + d) by
      simp only [mem_Ioi, not_lt] at ht ⊢; linarith)]

omit [NormedSpace ℝ E] in
lemma integrableOn_Ioi_add_right_iff (F : ℝ → E) (s d : ℝ) :
    IntegrableOn (fun t => F (t + d)) (Ioi s) ↔ IntegrableOn F (Ioi (s + d)) := by
  have e : (Ioi s).indicator (fun t => F (t + d)) = fun t => (Ioi (s + d)).indicator F (t + d) := by
    funext t
    by_cases ht : t ∈ Ioi s
    · rw [indicator_of_mem ht, indicator_of_mem (show t + d ∈ Ioi (s + d) by
        simp only [mem_Ioi] at ht ⊢; linarith)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t + d ∉ Ioi (s + d) by
        simp only [mem_Ioi, not_lt] at ht ⊢; linarith)]
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi, e]
  constructor
  · intro h
    have := h.comp_add_right (-d)
    simpa using this
  · intro h
    exact h.comp_add_right d

/-- `∫_{η > c} F(kη + d) dη = k⁻¹ ∫_{x > kc + d} F(x) dx`. -/
lemma integral_Ioi_affine (F : ℝ → E) {k : ℝ} (hk : 0 < k) (c d : ℝ) :
    ∫ η in Ioi c, F (k * η + d) = k⁻¹ • ∫ x in Ioi (k * c + d), F x := by
  rw [integral_comp_mul_left_Ioi (fun t => F (t + d)) c hk, integral_Ioi_add_right]

omit [NormedSpace ℝ E] in
lemma integrableOn_Ioi_affine_iff (F : ℝ → E) {k : ℝ} (hk : 0 < k) (c d : ℝ) :
    IntegrableOn (fun η => F (k * η + d)) (Ioi c) ↔ IntegrableOn F (Ioi (k * c + d)) := by
  rw [integrableOn_Ioi_comp_mul_left_iff (fun t => F (t + d)) c hk,
    integrableOn_Ioi_add_right_iff]

/-- **`dη = P dx` on half-lines**: `∫_{η > η₀} F(x(η)) dη = P ∫_{x > x(η₀)} F(x) dx`. -/
theorem integral_xOf_Ioi (F : ℝ → E) {P : ℝ} (hP : 0 < P) (c₀ η₀ : ℝ) :
    ∫ η in Ioi η₀, F (xOf P c₀ η) = P • ∫ x in Ioi (xOf P c₀ η₀), F x := by
  have e : (fun η => F (xOf P c₀ η)) = fun η => F (P⁻¹ * η + (1 - c₀ / P)) := by
    funext η; rw [xOf_eq]
  rw [e, integral_Ioi_affine F (inv_pos.mpr hP), inv_inv, xOf_eq]

omit [NormedSpace ℝ E] in
theorem integrableOn_xOf_Ioi_iff (F : ℝ → E) {P : ℝ} (hP : 0 < P) (c₀ η₀ : ℝ) :
    IntegrableOn (fun η => F (xOf P c₀ η)) (Ioi η₀) ↔ IntegrableOn F (Ioi (xOf P c₀ η₀)) := by
  have e : (fun η => F (xOf P c₀ η)) = fun η => F (P⁻¹ * η + (1 - c₀ / P)) := by
    funext η; rw [xOf_eq]
  rw [e, integrableOn_Ioi_affine_iff F (inv_pos.mpr hP), xOf_eq]

/-- **`dη = P dx` on intervals**: `∫_{η₀}^{η₁} F(x(η)) dη = P ∫_{x(η₀)}^{x(η₁)} F(x) dx`. -/
theorem intervalIntegral_xOf (F : ℝ → E) {P : ℝ} (hP : 0 < P) (c₀ η₀ η₁ : ℝ) :
    ∫ η in η₀..η₁, F (xOf P c₀ η) = P • ∫ x in xOf P c₀ η₀..xOf P c₀ η₁, F x := by
  have e : (fun η => F (xOf P c₀ η)) = fun η => F (P⁻¹ * η + (1 - c₀ / P)) := by
    funext η; rw [xOf_eq]
  rw [e, intervalIntegral.integral_comp_mul_add F (inv_ne_zero hP.ne'), inv_inv, xOf_eq, xOf_eq]

end Affine

end ThermoBlowup.CutIdent
