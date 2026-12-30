/-
# The maximum principle on the line and the fuel bound

The paper uses the parabolic maximum principle in two places of its statement:
the fuel satisfies `0 ≤ F ≤ ‖F₀‖∞` ("the two reaction terms have opposite signs and the maximum
principle bounds the fuel by its initial maximum", Introduction and Lemma `rc9:physical`), and
the temperature stays nonnegative (`T_τ - T_XX ≥ 0`, Lemma `rc9:physical`).

We prove a weak minimum principle on `[0, τ₁] × ℝ` for bounded-below classical supersolutions of
`u_t - d u_xx + c u ≥ 0` with `c ≥ 0` (a Phragmén–Lindelöf type argument with the barrier
`x² + (2d+1) t + 1`), and derive

* `IsClassicalSolution.fuel_nonneg` : `F ≥ 0`;
* `IsClassicalSolution.fuel_le`     : `F ≤ M` whenever `F₀ ≤ M`;
* `IsClassicalSolution.temp_nonneg` : `T ≥ 0`;

for every bounded classical solution with nonnegative data and nonnegative rate `g`.
No growth or boundedness assumption on `g` is needed.
-/
import ThermoBlowup.Defs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact

open Set Filter Topology

namespace ThermoBlowup

/-! ### One-variable facts at a minimum -/

/-- At a local minimum (of a function continuous there) the second derivative, in the sense of
Mathlib's `deriv`, is nonnegative. No differentiability hypothesis is needed. -/
lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg
  push Not at hneg
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmin, hmax] with x h1 h2
    exact le_antisymm h2 h1
  have hd : deriv f =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  have h0 : deriv (deriv f) x₀ = 0 := by
    rw [hd.deriv_eq]
    simp
  linarith

/-- If `g` attains at `t₀` its minimum over `(a, t₀]`, then `deriv g t₀ ≤ 0`. -/
lemma deriv_nonpos_of_left_min {g : ℝ → ℝ} {a t₀ : ℝ} (ha : a < t₀)
    (hmin : ∀ t ∈ Ioc a t₀, g t₀ ≤ g t) : deriv g t₀ ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ g t₀
  · have h1 : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 (deriv g t₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [hmin t ⟨ht.1, ht.2.le⟩])
      (by linarith [ht.2])
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- `C²` functions are differentiable with differentiable derivative. -/
lemma differentiable_and_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  exact ⟨hf.differentiable two_ne_zero, hf.differentiable_deriv_two⟩

/-! ### The weak minimum principle on a strip -/

/-- **Weak minimum principle** on `[0, τ₁] × ℝ`. Let `u` be continuous on `[0,τ₁] × ℝ`,
bounded below, differentiable in `t` and twice differentiable in `x` for `t ∈ (0, τ₁]`, with
`u_t - d u_xx + c u ≥ 0` there, where `d ≥ 0` and `c ≥ 0`. If `u(0, ·) ≥ 0`, then `u ≥ 0`. -/
theorem min_principle {d τ₁ : ℝ} (hd : 0 ≤ d) {u c : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 τ₁ ×ˢ univ))
    (hbdd : ∃ m, ∀ t ∈ Icc 0 τ₁, ∀ x, m ≤ u t x)
    (ht : ∀ t ∈ Ioc 0 τ₁, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hx1 : ∀ t ∈ Ioc 0 τ₁, Differentiable ℝ (u t))
    (hx2 : ∀ t ∈ Ioc 0 τ₁, Differentiable ℝ (deriv (u t)))
    (hc : ∀ t ∈ Ioc 0 τ₁, ∀ x, 0 ≤ c t x)
    (hpde : ∀ t ∈ Ioc 0 τ₁, ∀ x,
      0 ≤ deriv (fun s => u s x) t - d * deriv (deriv (u t)) x + c t x * u t x)
    (h0 : ∀ x, 0 ≤ u 0 x) :
    ∀ t ∈ Icc 0 τ₁, ∀ x, 0 ≤ u t x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, x₁, hux₁⟩ := hcon
  obtain ⟨m, hm⟩ := hbdd
  -- the barrier `ψ t x = x² + (2d+1) t + 1`, with `ψ_t - d ψ_xx = 1`
  set ψ : ℝ → ℝ → ℝ := fun t x => x ^ 2 + (2 * d + 1) * t + 1 with hψ
  have hψge : ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ x, 1 + x ^ 2 ≤ ψ t x := by
    intro t ht x
    have : 0 ≤ (2 * d + 1) * t := mul_nonneg (by linarith) ht.1
    simp only [hψ]
    linarith
  have hψ₁ : 1 ≤ ψ t₁ x₁ := le_trans (by nlinarith [sq_nonneg x₁]) (hψge t₁ ht₁ x₁)
  set ε : ℝ := -u t₁ x₁ / (2 * ψ t₁ x₁) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
  have hεψ : ε * ψ t₁ x₁ = -u t₁ x₁ / 2 := by
    rw [hε]; field_simp
  set G : ℝ → ℝ → ℝ := fun t x => u t x + ε * ψ t x with hG
  have hG₁ : G t₁ x₁ < 0 := by
    simp only [hG]; linarith
  -- a radius beyond which `G ≥ 0`
  set R : ℝ := |x₁| + Real.sqrt (|m| / ε) + 1 with hR
  have hfar : ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ x, R ≤ |x| → 0 ≤ G t x := by
    intro t ht x hx
    have hs : Real.sqrt (|m| / ε) ≤ |x| := by
      have := Real.sqrt_nonneg (|m| / ε)
      have := abs_nonneg x₁
      linarith
    have hx2 : |m| / ε ≤ x ^ 2 := by
      have h1 : Real.sqrt (|m| / ε) ^ 2 = |m| / ε :=
        Real.sq_sqrt (div_nonneg (abs_nonneg m) hεpos.le)
      have h2 : Real.sqrt (|m| / ε) ^ 2 ≤ |x| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [sq_abs] at h2
      linarith
    have hεx : |m| ≤ ε * x ^ 2 := by
      rw [div_le_iff₀ hεpos] at hx2
      linarith
    have hψt := hψge t ht x
    have hum := hm t ht x
    have : ε * (1 + x ^ 2) ≤ ε * ψ t x := mul_le_mul_of_nonneg_left hψt hεpos.le
    simp only [hG]
    nlinarith [neg_abs_le m]
  -- minimize `G` over the compact set `[0,τ₁] × [-R,R]`
  set K : Set (ℝ × ℝ) := Icc 0 τ₁ ×ˢ Icc (-R) R with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hR₁ : |x₁| ≤ R := by
    have := Real.sqrt_nonneg (|m| / ε); linarith
  have hmemK : (t₁, x₁) ∈ K := ⟨ht₁, abs_le.mp hR₁⟩
  have hψcont : Continuous (fun p : ℝ × ℝ => ψ p.1 p.2) := by
    simp only [hψ]; fun_prop
  have hGcont : ContinuousOn (Function.uncurry G) K := by
    have h1 : ContinuousOn (Function.uncurry u) K :=
      hcont.mono (prod_mono subset_rfl (subset_univ _))
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ε * ψ p.1 p.2) K :=
      (continuous_const.mul hψcont).continuousOn
    exact h1.add h2
  obtain ⟨⟨t₀, x₀⟩, hp₀, hmin⟩ := hKc.exists_isMinOn ⟨_, hmemK⟩ hGcont
  rw [isMinOn_iff] at hmin
  have hGle : G t₀ x₀ ≤ G t₁ x₁ := hmin (t₁, x₁) hmemK
  have hG₀ : G t₀ x₀ < 0 := lt_of_le_of_lt hGle hG₁
  -- the minimum is global on `[0,τ₁] × ℝ`
  have hglob : ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ x, G t₀ x₀ ≤ G t x := by
    intro t ht x
    by_cases hx : |x| ≤ R
    · exact hmin (t, x) ⟨ht, abs_le.mp hx⟩
    · exact le_trans hG₀.le (hfar t ht x (le_of_not_ge hx))
  have ht₀I : t₀ ∈ Icc (0 : ℝ) τ₁ := hp₀.1
  -- `t₀ > 0`, since `G(0, ·) > 0`
  have ht₀pos : 0 < t₀ := by
    rcases ht₀I.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : (0 : ℝ) ∈ Icc (0 : ℝ) τ₁ := ⟨le_rfl, le_trans ht₀I.1 ht₀I.2⟩
      have h1 : 0 < G 0 x₀ := by
        have := hψge 0 hz x₀
        have := h0 x₀
        have : 0 < ε * ψ 0 x₀ := mul_pos hεpos (by nlinarith [sq_nonneg x₀])
        simp only [hG]; linarith
      rw [← h] at hG₀
      linarith
  have ht₀ : t₀ ∈ Ioc (0 : ℝ) τ₁ := ⟨ht₀pos, ht₀I.2⟩
  -- the spatial second derivative of `G` is nonnegative at the minimum
  have hderiv1 : deriv (G t₀) = fun y => deriv (u t₀) y + ε * (2 * y) := by
    funext y
    have h1 : HasDerivAt (u t₀) (deriv (u t₀) y) y := (hx1 t₀ ht₀ y).hasDerivAt
    have h2 : HasDerivAt (fun x => ε * (x ^ 2 + (2 * d + 1) * t₀ + 1)) (ε * (2 * y)) y := by
      have h := (((hasDerivAt_pow 2 y).add_const ((2 * d + 1) * t₀)).add_const 1).const_mul ε
      convert h using 1
      norm_num
    exact (h1.add h2).deriv
  have hxx' : deriv (deriv (G t₀)) x₀ = deriv (deriv (u t₀)) x₀ + 2 * ε := by
    rw [hderiv1]
    have h1 : HasDerivAt (deriv (u t₀)) (deriv (deriv (u t₀)) x₀) x₀ :=
      (hx2 t₀ ht₀ x₀).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => ε * (2 * y)) (2 * ε) x₀ := by
      have h := ((hasDerivAt_id' x₀).const_mul 2).const_mul ε
      convert h using 1
      ring
    exact (h1.add h2).deriv
  have hGx_cont : ContinuousAt (G t₀) x₀ := by
    have : Continuous (fun x => ε * (x ^ 2 + (2 * d + 1) * t₀ + 1)) := by fun_prop
    exact ((hx1 t₀ ht₀).continuous.add this).continuousAt
  have hxx : 0 ≤ deriv (deriv (G t₀)) x₀ :=
    deriv_deriv_nonneg_of_isLocalMin
      (Filter.Eventually.of_forall fun x => hglob t₀ ht₀I x) hGx_cont
  -- the time derivative of `G` is nonpositive at the minimum
  have htt : deriv (fun s => G s x₀) t₀ ≤ 0 := by
    refine deriv_nonpos_of_left_min ht₀pos fun t ht => ?_
    exact hglob t ⟨ht.1.le, le_trans ht.2 ht₀I.2⟩ x₀
  have htt' : deriv (fun s => G s x₀) t₀ = deriv (fun s => u s x₀) t₀ + ε * (2 * d + 1) := by
    have h1 : HasDerivAt (fun s => u s x₀) (deriv (fun s => u s x₀) t₀) t₀ :=
      (ht t₀ ht₀ x₀).hasDerivAt
    have h2 : HasDerivAt (fun s => ε * (x₀ ^ 2 + (2 * d + 1) * s + 1)) (ε * (2 * d + 1)) t₀ := by
      have h := ((((hasDerivAt_id' t₀).const_mul (2 * d + 1)).const_add (x₀ ^ 2)).add_const
        1).const_mul ε
      convert h using 1
      ring
    exact (h1.add h2).deriv
  -- conclusion
  have hpde₀ := hpde t₀ ht₀ x₀
  have hu₀ : u t₀ x₀ < 0 := by
    have : 0 < ε * ψ t₀ x₀ := mul_pos hεpos (by linarith [hψge t₀ ht₀I x₀, sq_nonneg x₀])
    have hGdef : G t₀ x₀ = u t₀ x₀ + ε * ψ t₀ x₀ := rfl
    linarith
  have hcu : c t₀ x₀ * u t₀ x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hc t₀ ht₀ x₀) hu₀.le
  have hdx : d * (-2 * ε) ≤ d * deriv (deriv (u t₀)) x₀ :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  nlinarith

/-! ### Consequences for classical solutions of the thermo-diffusive system -/

section Solutions

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

lemma IsClassicalSolution.Icc_subset {τ : ℝ} (hτ : τ ∈ Ico 0 τmax) : Icc 0 τ ⊆ Ico 0 τmax :=
  fun _ ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩

lemma IsClassicalSolution.Ioc_subset {τ : ℝ} (hτ : τ ∈ Ico 0 τmax) : Ioc 0 τ ⊆ Ioo 0 τmax :=
  fun _ ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩

/-- **Nonnegativity of the fuel**: `F ≥ 0` on `[0, τmax) × ℝ`, for `F₀ ≥ 0` and `g ≥ 0`. -/
theorem IsClassicalSolution.fuel_nonneg (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 ≤ ν) (hg : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) :
    ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X := by
  intro τ hτ X
  have hI := IsClassicalSolution.Icc_subset hτ
  have hJ := IsClassicalSolution.Ioc_subset hτ
  refine min_principle (d := ν) (τ₁ := τ) (c := fun t x => g (T t x)) hν
    (hsol.cont_F.mono (prod_mono hI subset_rfl)) ?_ (fun t ht x => hsol.diffTime_F t (hJ ht) x)
    (fun t ht => (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_F t (hJ ht))).1)
    (fun t ht => (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_F t (hJ ht))).2)
    (fun t _ x => hg _) ?_ (fun x => by rw [hsol.initial_F]; exact hF₀ x) τ ⟨hτ.1, le_rfl⟩ X
  · obtain ⟨M, hM⟩ := hsol.bounded τ hτ
    exact ⟨-M, fun t ht x => by linarith [abs_le.mp (hM t ht x).1]⟩
  · intro t ht x
    have h := hsol.pde_F t (hJ ht) x
    simp only [dTime, dSpace2] at h
    rw [h]
    ring_nf
    exact le_refl _

/-- **The fuel is bounded by its initial maximum**: `F ≤ M` whenever `F₀ ≤ M`. -/
theorem IsClassicalSolution.fuel_le (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 ≤ ν) (hg : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) {M : ℝ} (hM : ∀ x, F₀ x ≤ M) :
    ∀ τ ∈ Ico 0 τmax, ∀ X, F τ X ≤ M := by
  intro τ hτ X
  have hI := IsClassicalSolution.Icc_subset hτ
  have hJ := IsClassicalSolution.Ioc_subset hτ
  have hpos := hsol.fuel_nonneg hν hg hF₀
  have hdiff := fun t (ht : t ∈ Ioc 0 τ) =>
    differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_F t (hJ ht))
  have hd1 : ∀ t ∈ Ioc 0 τ, deriv (fun x => M - F t x) = fun x => -deriv (F t) x :=
    fun t _ => deriv_const_sub' M
  have key := min_principle (d := ν) (τ₁ := τ) (c := fun _ _ => 0) (u := fun t x => M - F t x) hν
    ((continuousOn_const.sub (hsol.cont_F.mono (prod_mono hI subset_rfl))))
    ?_ ?_ ?_ ?_ (fun _ _ _ => le_rfl) ?_ (fun x => by rw [hsol.initial_F]; linarith [hM x])
    τ ⟨hτ.1, le_rfl⟩ X
  · simpa using key
  · obtain ⟨M', hM'⟩ := hsol.bounded τ hτ
    exact ⟨M - M', fun t ht x => by linarith [abs_le.mp (hM' t ht x).1]⟩
  · intro t ht x
    exact (differentiableAt_const M).sub (hsol.diffTime_F t (hJ ht) x)
  · intro t ht
    exact (differentiable_const M).sub (hdiff t ht).1
  · intro t ht
    rw [hd1 t ht]
    exact (hdiff t ht).2.neg
  · intro t ht x
    have h := hsol.pde_F t (hJ ht) x
    simp only [dTime, dSpace2] at h
    have e1 : deriv (fun s => M - F s x) t = -deriv (fun s => F s x) t := deriv_const_sub M
    have e2 : deriv (deriv (fun x => M - F t x)) x = -deriv (deriv (F t)) x := by
      rw [hd1 t ht]
      exact deriv.neg
    rw [e1, e2, h]
    have := mul_nonneg (hpos t (hI ⟨ht.1.le, ht.2⟩) x) (hg (T t x))
    nlinarith

/-- **Nonnegativity of the temperature**: `T ≥ 0`, for `F₀, T₀ ≥ 0` and `g ≥ 0`. -/
theorem IsClassicalSolution.temp_nonneg (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 ≤ ν) (hg : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) (hT₀ : ∀ x, 0 ≤ T₀ x) :
    ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ T τ X := by
  intro τ hτ X
  have hI := IsClassicalSolution.Icc_subset hτ
  have hJ := IsClassicalSolution.Ioc_subset hτ
  have hpos := hsol.fuel_nonneg hν hg hF₀
  refine min_principle (d := 1) (τ₁ := τ) (c := fun _ _ => 0) zero_le_one
    (hsol.cont_T.mono (prod_mono hI subset_rfl)) ?_ (fun t ht x => hsol.diffTime_T t (hJ ht) x)
    (fun t ht => (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T t (hJ ht))).1)
    (fun t ht => (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T t (hJ ht))).2)
    (fun _ _ _ => le_rfl) ?_ (fun x => by rw [hsol.initial_T]; exact hT₀ x) τ ⟨hτ.1, le_rfl⟩ X
  · obtain ⟨M, hM⟩ := hsol.bounded τ hτ
    exact ⟨-M, fun t ht x => by linarith [abs_le.mp (hM t ht x).2]⟩
  · intro t ht x
    have h := hsol.pde_T t (hJ ht) x
    simp only [dTime, dSpace2] at h
    rw [h]
    have := mul_nonneg (hpos t (hI ⟨ht.1.le, ht.2⟩) x) (hg (T t x))
    nlinarith

/-- The fuel bound of Theorem A: `0 ≤ F ≤ ‖F₀‖∞ = ⨆ x, F₀ x` for continuous compactly
supported nonnegative `F₀`. -/
theorem IsClassicalSolution.fuel_bound (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 ≤ ν) (hg : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) (hcont : Continuous F₀)
    (hsupp : HasCompactSupport F₀) :
    ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x := by
  have hbdd : BddAbove (range F₀) := hcont.bddAbove_range_of_hasCompactSupport hsupp
  intro τ hτ X
  exact ⟨hsol.fuel_nonneg hν hg hF₀ τ hτ X,
    hsol.fuel_le hν hg hF₀ (fun x => le_ciSup hbdd x) τ hτ X⟩

end Solutions

end ThermoBlowup
