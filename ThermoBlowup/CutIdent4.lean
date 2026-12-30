/-
# Task I, part 4: the cold side (`M2`, first half)

The cold solution is given in the convention of `ColdRiccati`: on `[0, b]`,
`ν g'' + ax g' - E g = (z - a - μ) g` with `E = μ - V`, `g'(0) = 0` (the scalar cold solution is
`H_E = e^{ax²/(2ν)} g`). In the flat gauge `ŵ = e^{-βx²}û`, `β = a/(4ν)`, the cold solution is
`h = e^{βx²} g` (`coldH`), with `h' = e^{βx²}(g' + 2βxg)` (`coldH1`), and `ν h'' = c h` on
`[0, b]` (`cold_ode`), where `c = a²x²/(4ν) - a/2 + z - V` is the flat potential of `flat_flux`.

* `cold_wronskian`: if `zu - Tu = g` with a source `G₀` vanishing on `(-∞, b]`, then the Wronskian
  of `ŵ` and `h` vanishes at `b`: `ŵ'(b)h(b) = h'(b)ŵ(b)` (it is constant on `[0, b]` and both
  functions satisfy the Neumann condition at `0`);
* `cold_robin`: hence, if `g(b) ≠ 0` and `θ = (g'(b)/g(b) + ab/(2ν))/P`, then
  `ŵ'(b)/P = θ ŵ(b)`: in the variable `η` (`dη = P dx`) this is the Robin condition
  `w'(-Z) = θ_c w(-Z)` of `(nativesectorv4:operator)`.

We also record the `L²` bounds of the flat functions through the conjugated representative
(`flatW = e^{-b₀x²} conjRep`, `flatD = e^{-b₀x²}(conjRepD - 2b₀x conjRep)`), used in part 5.
-/
import ThermoBlowup.CutIdent3

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The flat cold solution -/

/-- The flat cold solution `h = e^{βx²}g`. -/
noncomputable def coldH (β : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := (Real.exp (β * x ^ 2) : ℂ) * g x

/-- Its derivative `h' = e^{βx²}(g' + 2βxg)`. -/
noncomputable def coldH1 (β : ℝ) (g g1 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp (β * x ^ 2) : ℂ) * (g1 x + ((2 * β * x : ℝ) : ℂ) * g x)

/-- Its second derivative `h'' = e^{βx²}(g'' + 4βxg' + (2β + 4β²x²)g)`. -/
noncomputable def coldH2 (β : ℝ) (g g1 g2 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp (β * x ^ 2) : ℂ) * (g2 x + ((4 * β * x : ℝ) : ℂ) * g1 x +
    ((2 * β + 4 * β ^ 2 * x ^ 2 : ℝ) : ℂ) * g x)

lemma hasDerivAt_coldH {β : ℝ} {g g1 : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g1 x) x) (x : ℝ) :
    HasDerivAt (coldH β g) (coldH1 β g g1 x) x := by
  refine ((hasDerivAt_expsq β x).mul (hg x)).congr_deriv ?_
  unfold coldH1; ring

lemma hasDerivAt_coldH1 {β : ℝ} {g g1 g2 : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (x : ℝ) :
    HasDerivAt (coldH1 β g g1) (coldH2 β g g1 g2 x) x := by
  have h2 : HasDerivAt (fun x : ℝ => ((2 * β * x : ℝ) : ℂ)) ((2 * β : ℝ) : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul (2 * β)).ofReal_comp
    refine this.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun y => g1 y + ((2 * β * y : ℝ) : ℂ) * g y)
      (g2 x + (((2 * β : ℝ) : ℂ) * g x + ((2 * β * x : ℝ) : ℂ) * g1 x)) x :=
    (hg1 x).add (h2.mul (hg x))
  refine ((hasDerivAt_expsq β x).mul h3).congr_deriv ?_
  simp only [coldH2]
  generalize ((Real.exp (β * x ^ 2) : ℝ) : ℂ) = E
  push_cast; ring

lemma continuous_of_hasDerivAt {g g1 : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g1 x) x) : Continuous g :=
  continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt

/-- **The cold equation in the flat gauge**: `ν h'' = c h` where the cold equation holds. -/
lemma cold_ode {ν μ : ℝ} (hν : ν ≠ 0) {V : ℝ → ℝ} {z : ℂ} {g g1 g2 : ℝ → ℂ} {x : ℝ}
    (h : (ν : ℂ) * g2 x + ((a * x : ℝ) : ℂ) * g1 x - ((μ - V x : ℝ) : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x) :
    (ν : ℂ) * coldH2 (gβ a ν) g g1 g2 x = cpot a ν V z x * coldH (gβ a ν) g x := by
  have e1 : (a ^ 2 * x ^ 2 / (4 * ν) - a / 2 : ℝ) =
      ν * (2 * gβ a ν + 4 * gβ a ν ^ 2 * x ^ 2) - a := by
    unfold gβ; field_simp; ring
  have e2 : (a * x : ℝ) = ν * (4 * gβ a ν * x) := by unfold gβ; field_simp
  unfold coldH2 coldH cpot
  rw [e1]
  rw [e2] at h
  generalize ((Real.exp (gβ a ν * x ^ 2) : ℝ) : ℂ) = E
  push_cast at h ⊢
  linear_combination E * h

/-! ### Local integrability of the flat potential -/

lemma intervalIntegrable_ofReal_bdd {V : ℝ → ℝ} (hV : Measurable V) {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (x₀ x : ℝ) :
    IntervalIntegrable (fun t => (V t : ℂ)) volume x₀ x := by
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := K))
    (Complex.measurable_ofReal.comp hV).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact (hK t).trans (le_abs_self K)

lemma intervalIntegrable_cpot_mul {ν : ℝ} {V : ℝ → ℝ} (hV : Measurable V) {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (z : ℂ) {F : ℝ → ℂ} {x₀ x : ℝ} (hF : ContinuousOn F (uIcc x₀ x)) :
    IntervalIntegrable (fun t => cpot a ν V z t * F t) volume x₀ x := by
  have h1 : IntervalIntegrable (fun t => cpot a ν V z t) volume x₀ x := by
    unfold cpot
    exact ((by fun_prop : Continuous fun t : ℝ =>
      ((a ^ 2 * t ^ 2 / (4 * ν) - a / 2 : ℝ) : ℂ) + z).intervalIntegrable _ _).sub
      (intervalIntegrable_ofReal_bdd hV hK x₀ x)
  exact h1.mul_continuousOn hF

/-! ### The cold Wronskian -/

section Cold

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

include hν1 hK in
/-- **The cold Wronskian** (`M2`): for `zu - Tu = g` with a source vanishing on `(-∞, b]` and a
cold solution `g_c` on `[0, b]` with `g_c'(0) = 0`, `ŵ'(b)h(b) = h'(b)ŵ(b)`. -/
theorem cold_wronskian (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ t, t ≤ b → G₀ t = 0) {μ : ℝ} {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) :
    flatD ha ν (u : 𝓗) b * coldH (gβ a ν) gc b =
      coldH1 (gβ a ν) gc gc1 b * flatW ha ν (u : 𝓗) b := by
  have hν : ν ≠ 0 := by linarith
  set β := gβ a ν with hβ
  have hgcc := continuous_of_hasDerivAt hgc
  have hgc1c := continuous_of_hasDerivAt hgc1
  have hHc : Continuous (coldH β gc) := by unfold coldH; fun_prop
  have hH1c : Continuous (coldH1 β gc gc1) := by unfold coldH1; fun_prop
  have hsub : Icc 0 b ⊆ Ici 0 := fun t ht => ht.1
  -- the source term on `[0, b]`
  obtain ⟨hint, -⟩ := flat_flux ha hν1 hν2 V hV hK0 hK u heq hG le_rfl hb
  -- first product rule: `m = νŵ'`, `G = h`
  have hm1 : ∀ r ∈ Icc 0 b, (fun x => (ν : ℂ) * flatD ha ν (u : 𝓗) x) r =
      (fun x => (ν : ℂ) * flatD ha ν (u : 𝓗) x) 0 + ∫ t in (0 : ℝ)..r,
        (cpot a ν V z t * flatW ha ν (u : 𝓗) t - (Real.exp (-(β * t ^ 2)) : ℂ) * G₀ t) := by
    intro r hr
    rw [← (flat_flux ha hν1 hν2 V hV hK0 hK u heq hG le_rfl hr.1).2]; ring
  have hG1 : ∀ r ∈ Icc 0 b, coldH β gc r = coldH β gc 0 + ∫ t in (0 : ℝ)..r, coldH1 β gc gc1 t := by
    intro r _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_coldH hgc t)
      (hH1c.intervalIntegrable _ _)]
    ring
  have P1 := prod_rule (m := fun x => (ν : ℂ) * flatD ha ν (u : 𝓗) x)
    (m' := fun t => cpot a ν V z t * flatW ha ν (u : 𝓗) t - (Real.exp (-(β * t ^ 2)) : ℂ) * G₀ t)
    (G := coldH β gc) (w := coldH1 β gc gc1) hb hm1 hG1
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hint)
    (hH1c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (continuousOn_const.mul ((continuousOn_flatD ha u).mono hsub)) hHc.continuousOn
  -- second product rule: `m = νh'`, `G = ŵ`
  have hm2 : ∀ r ∈ Icc 0 b, (fun x => (ν : ℂ) * coldH1 β gc gc1 x) r =
      (fun x => (ν : ℂ) * coldH1 β gc gc1 x) 0 +
        ∫ t in (0 : ℝ)..r, cpot a ν V z t * coldH β gc t := by
    intro r hr
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => (ν : ℂ) * coldH1 β gc gc1 x) hr.1
      ((continuous_const.mul hH1c).continuousOn)
      (fun t ht => ((hasDerivAt_coldH1 hgc hgc1 t).const_mul (ν : ℂ)).congr_deriv
        (cold_ode hν (hode t ⟨ht.1.le, ht.2.le.trans hr.2⟩)))
      (intervalIntegrable_cpot_mul hV hK z hHc.continuousOn)]
    ring
  have hG2 : ∀ r ∈ Icc 0 b, flatW ha ν (u : 𝓗) r =
      flatW ha ν (u : 𝓗) 0 + ∫ t in (0 : ℝ)..r, flatD ha ν (u : 𝓗) t :=
    fun r hr => flatW_ftc ha u le_rfl hr.1
  have P2 := prod_rule (m := fun x => (ν : ℂ) * coldH1 β gc gc1 x)
    (m' := fun t => cpot a ν V z t * coldH β gc t)
    (G := flatW ha ν (u : 𝓗)) (w := flatD ha ν (u : 𝓗)) hb hm2 hG2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegrable_cpot_mul hV hK z hHc.continuousOn))
    (((continuousOn_flatD ha u).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((continuous_const.mul hH1c).continuousOn) ((continuousOn_flatW ha u).mono hsub)
  -- the two integrands agree on `[0, b]`
  have hcongr : ∫ r in (0 : ℝ)..b,
      ((cpot a ν V z r * flatW ha ν (u : 𝓗) r - (Real.exp (-(β * r ^ 2)) : ℂ) * G₀ r) *
        coldH β gc r + (ν : ℂ) * flatD ha ν (u : 𝓗) r * coldH1 β gc gc1 r) =
      ∫ r in (0 : ℝ)..b, (cpot a ν V z r * coldH β gc r * flatW ha ν (u : 𝓗) r +
        (ν : ℂ) * coldH1 β gc gc1 r * flatD ha ν (u : 𝓗) r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hb] at hr
    rw [hsupp r hr.2]
    ring
  rw [hcongr, P2, flatD_zero ha u] at P1
  have h0 : coldH1 β gc gc1 0 = 0 := by simp [coldH1, hneu]
  rw [h0] at P1
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  apply mul_left_cancel₀ hνc
  linear_combination -P1

include hν1 hK in
/-- **The Robin condition at the cut** (`M2`): with `θ = (g_c'(b)/g_c(b) + ab/(2ν))/P` and
`g_c(b) ≠ 0`, `ŵ'(b)/P = θ ŵ(b)`. -/
theorem cold_robin (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ t, t ≤ b → G₀ t = 0) {μ : ℝ} {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc b ≠ 0) {P : ℝ} (hP : P ≠ 0) {θ : ℂ}
    (hθ : θ = (gc1 b / gc b + ((a * b / (2 * ν) : ℝ) : ℂ)) / P) :
    flatD ha ν (u : 𝓗) b / P = θ * flatW ha ν (u : 𝓗) b := by
  have hν : ν ≠ 0 := by linarith
  have hw := cold_wronskian ha hν1 hν2 V hV hK0 hK u heq hG hb hsupp hgc hgc1 hode hneu
  unfold coldH coldH1 at hw
  have hE : ((Real.exp (gβ a ν * b ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h2 : (2 * gβ a ν * b : ℝ) = a * b / (2 * ν) := by unfold gβ; field_simp; ring
  rw [h2] at hw
  have hw' : flatD ha ν (u : 𝓗) b * gc b =
      (gc1 b + ((a * b / (2 * ν) : ℝ) : ℂ) * gc b) * flatW ha ν (u : 𝓗) b := by
    apply mul_left_cancel₀ hE
    linear_combination hw
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have hD : flatD ha ν (u : 𝓗) b =
      (gc1 b / gc b + ((a * b / (2 * ν) : ℝ) : ℂ)) * flatW ha ν (u : 𝓗) b := by
    field_simp
    linear_combination hw'
  rw [hθ, hD]
  field_simp

end Cold

/-! ### The flat functions through the conjugated representative -/

lemma gb₀_nonneg (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) : 0 ≤ gb₀ a ν := by
  unfold gb₀; have : 0 ≤ 1 - ν := by linarith
  positivity

lemma exp_gβ_split (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) (x : ℝ) :
    Real.exp (-(gβ a ν * x ^ 2)) = Real.exp (-(gb₀ a ν * x ^ 2)) * Real.exp (-(a * x ^ 2) / 4) := by
  rw [← Real.exp_add]
  have := gβ_sub a hν
  congr 1
  rw [← this]; ring

lemma flatW_eq_conj (ha : 0 < a) {ν : ℝ} (hν : ν ≠ 0) (u : 𝓗) (x : ℝ) :
    flatW ha ν u x = (Real.exp (-(gb₀ a ν * x ^ 2)) : ℂ) * conjRep ha u x := by
  unfold flatW conjRep
  rw [exp_gβ_split a hν]
  push_cast; ring

lemma flatD_eq_conj (ha : 0 < a) {ν : ℝ} (hν : ν ≠ 0) (u : 𝓗) (x : ℝ) :
    flatD ha ν u x = (Real.exp (-(gb₀ a ν * x ^ 2)) : ℂ) *
      (conjRepD ha u x - ((2 * gb₀ a ν * x : ℝ) : ℂ) * conjRep ha u x) := by
  have h : (2 * gβ a ν * x : ℝ) = a * x / 2 + 2 * gb₀ a ν * x := by
    have := gβ_sub a hν; rw [← this]; ring
  unfold flatD conjRepD conjRep
  rw [exp_gβ_split a hν, h]
  push_cast; ring

lemma norm_exp_neg_le {c x : ℝ} (hc : 0 ≤ c) : ‖((Real.exp (-(c * x ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by have := sq_nonneg x; nlinarith)

lemma norm_flatW_sq_le (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) (u : 𝓗) (x : ℝ) :
    ‖flatW ha ν u x‖ ^ 2 ≤ ‖conjRep ha u x‖ ^ 2 := by
  rw [flatW_eq_conj ha hν0.ne', norm_mul]
  have h1 := norm_exp_neg_le (x := x) (gb₀_nonneg ha hν0 hν2)
  have h2 : ‖((Real.exp (-(gb₀ a ν * x ^ 2)) : ℝ) : ℂ)‖ * ‖conjRep ha u x‖ ≤ ‖conjRep ha u x‖ := by
    have := norm_nonneg (conjRep ha u x)
    nlinarith [norm_nonneg ((Real.exp (-(gb₀ a ν * x ^ 2)) : ℝ) : ℂ)]
  exact pow_le_pow_left₀ (by positivity) h2 2

lemma norm_flatD_sq_le (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) (u : 𝓗) (x : ℝ) :
    ‖flatD ha ν u x‖ ^ 2 ≤
      2 * ‖conjRepD ha u x‖ ^ 2 + 8 * gb₀ a ν ^ 2 * (x ^ 2 * ‖conjRep ha u x‖ ^ 2) := by
  rw [flatD_eq_conj ha hν0.ne', norm_mul]
  have h1 := norm_exp_neg_le (x := x) (gb₀_nonneg ha hν0 hν2)
  set A := ‖conjRepD ha u x‖
  set B := ‖conjRep ha u x‖
  have hA := norm_nonneg (conjRepD ha u x)
  have hB := norm_nonneg (conjRep ha u x)
  have h2 : ‖conjRepD ha u x - ((2 * gb₀ a ν * x : ℝ) : ℂ) * conjRep ha u x‖ ≤
      A + |2 * gb₀ a ν * x| * B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set E := ‖((Real.exp (-(gb₀ a ν * x ^ 2)) : ℝ) : ℂ)‖
  have hE0 : 0 ≤ E := norm_nonneg _
  have h3 : E * ‖conjRepD ha u x - ((2 * gb₀ a ν * x : ℝ) : ℂ) * conjRep ha u x‖ ≤
      A + |2 * gb₀ a ν * x| * B := by
    have := norm_nonneg (conjRepD ha u x - ((2 * gb₀ a ν * x : ℝ) : ℂ) * conjRep ha u x)
    nlinarith
  have h4 : (A + |2 * gb₀ a ν * x| * B) ^ 2 ≤
      2 * A ^ 2 + 8 * gb₀ a ν ^ 2 * (x ^ 2 * B ^ 2) := by
    have e : |2 * gb₀ a ν * x| ^ 2 = 4 * gb₀ a ν ^ 2 * x ^ 2 := by rw [sq_abs]; ring
    nlinarith [sq_nonneg (A - |2 * gb₀ a ν * x| * B)]
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans h4

/-- `∫_0^∞ x²|conjRep u|² < ∞` on the Hermite domain. -/
lemma integrableOn_sq_mul_conjRep_sq (ha : 0 < a) (u : ouDomain ha) :
    IntegrableOn (fun x => x ^ 2 * ‖conjRep ha u x‖ ^ 2) (Ioi 0) := by
  have hm := (ouRep_moment_L2 ha u).1
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine (integrableOn_ouW_mul ha h).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [conjRep]
  rw [norm_sqrtm_mul_sq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end ThermoBlowup.CutIdent
