import ThermoBlowup.ThermoDuhamel
import ThermoBlowup.FinalMain
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Facts stated in the introduction of the paper and after Proposition `ct20:intervals`

* `temperature_bound_of_one_le`: if `ν ≥ 1`, comparison of the two heat kernels in Duhamel's formula bounds the temperature
  by `‖T₀‖_∞ + √ν ‖F₀‖_∞` for every nonnegative reaction rate.
* `blowup_in_dimension`: extending the solution constantly in the transverse variables gives bounded-data examples of
  blowup on `ℝⁿ`.
* `neumann_scaling`, `no_uniform_bound_on_unit_interval`: on scaling `X = RX'`, `τ = R²τ'`, the observation after
  Proposition `ct20:intervals` applies on `(−1, 1)` to a bound uniform in the coefficient `R²` multiplying `g`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Intro

/-! ### The temperature bound for `ν ≥ 1` -/

/-- Comparison of the two heat kernels: `G(r, z) ≤ √ν G(νr, z)` for `ν ≥ 1`. -/
theorem heatKernel_le_sqrt_mul {ν r : ℝ} (hν : 1 ≤ ν) (hr : 0 < r) (z : ℝ) :
    heatKernel r z ≤ √ν * heatKernel (ν * r) z := by
  have hν0 : 0 < ν := by linarith only [hν]
  unfold heatKernel
  have h1 : √(4 * π * (ν * r)) = √ν * √(4 * π * r) := by
    rw [← Real.sqrt_mul hν0.le]; congr 1; ring
  have h2 : 0 < √ν := Real.sqrt_pos.mpr hν0
  have h3 : 0 < √(4 * π * r) := sqrt_four_pi_pos hr
  have h4 : Real.exp (-z ^ 2 / (4 * r)) ≤ Real.exp (-z ^ 2 / (4 * (ν * r))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) ?_
    nlinarith only [hν, hr]
  rw [h1, mul_inv]
  calc (√(4 * π * r))⁻¹ * Real.exp (-z ^ 2 / (4 * r))
      ≤ (√(4 * π * r))⁻¹ * Real.exp (-z ^ 2 / (4 * (ν * r))) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr h3.le)
    _ = √ν * ((√ν)⁻¹ * (√(4 * π * r))⁻¹ * Real.exp (-z ^ 2 / (4 * (ν * r)))) := by
        field_simp

/-- **Introduction of the paper**: if `ν ≥ 1`, comparison of the two heat kernels in Duhamel's formula bounds the
temperature by `‖T₀‖_∞ + √ν ‖F₀‖_∞`, for every nonnegative continuous reaction rate. -/
theorem temperature_bound_of_one_le {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 1 ≤ ν) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    {KF KT : ℝ} (hF₀ : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ KF) (hT₀ : ∀ X, T₀ X ≤ KT) :
    ∀ t ∈ Ico 0 τmax, ∀ X, T t X ≤ KT + √ν * KF := by
  intro t ht X
  have hν0 : 0 < ν := by linarith only [hν]
  have hsν : 0 ≤ √ν := Real.sqrt_nonneg ν
  have hKF : 0 ≤ KF := (hF₀ X).1.trans (hF₀ X).2
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, hsol.initial_T]
    have := mul_nonneg hsν hKF
    linarith only [hT₀ X, this]
  have htm := ht.2
  have hF := hsol.fuel_nonneg hν0.le hg0 (fun X => (hF₀ X).1)
  obtain ⟨M₁, Mf₁, H₁⟩ := hsol.duhamelHyp_T hg le_rfl h0 htm
  obtain ⟨M₂, Mf₂, H₂⟩ := hsol.duhamelHyp_F hν0 hg le_rfl h0 htm
  set f : ℝ → ℝ → ℝ := fun s y => F s y * g (T s y) with hf_def
  set A₁ : ℝ → ℝ := fun s => ∫ Y, heatKernel (t - s) (X - Y) * f s Y with hA₁
  set A₂ : ℝ → ℝ := fun s => ∫ Y, heatKernel (ν * (t - s)) (X - Y) * f s Y with hA₂
  have hts : t ≤ t - 0 := by rw [sub_zero]
  -- time integrability of the two source terms
  have i₁ : IntervalIntegrable A₁ volume 0 t := by
    have h1 := source_continuousOn (x := X) H₁ hts
    have h2 := fun s (hs : s ∈ Ioo 0 t) => source_bound (x := X) H₁ hts hs
    simp only [one_mul, zero_add] at h1 h2
    exact intervalIntegrable_of_continuousOn_Ioo h0.le h1 h2
  have i₂ : IntervalIntegrable A₂ volume 0 t := by
    have h1 := source_continuousOn (x := X) H₂ hts
    have h2 := fun s (hs : s ∈ Ioo 0 t) => source_bound (x := X) H₂ hts hs
    have h3 : (fun s => ∫ Y, heatKernel (ν * (t - s)) (X - Y) * -(F (0 + s) Y * g (T (0 + s) Y))) = fun s => -A₂ s := by
      funext s
      simp only [hA₂, hf_def, zero_add, mul_neg]
      exact integral_neg _
    have h4 : IntervalIntegrable (fun s => -A₂ s) volume 0 t := by
      rw [← h3]
      exact intervalIntegrable_of_continuousOn_Ioo h0.le h1 h2
    have h5 := h4.neg
    rwa [show (-fun s => -A₂ s) = A₂ from by funext s; exact neg_neg _] at h5
  -- comparison of the two source terms
  have hcmp : ∀ s ∈ Ioo 0 t, A₁ s ≤ √ν * A₂ s := by
    intro s hs
    have hr : 0 < t - s := by linarith only [hs.2]
    have hsm : s ∈ Ico 0 τmax := ⟨hs.1.le, hs.2.trans htm⟩
    have hcf : Continuous (f s) := by
      have h1 := DuhamelHyp.slice H₁.fcont (s := s) ⟨hs.1, by rw [sub_zero]; exact hs.2⟩
      simpa only [zero_add] using h1
    have hbf : ∀ y, |f s y| ≤ Mf₁ := fun y => by
      have h1 := H₁.fbdd s ⟨hs.1, by rw [sub_zero]; exact hs.2⟩ y
      simpa only [zero_add] using h1
    have hf0 : ∀ y, 0 ≤ f s y := fun y => mul_nonneg (hF s hsm y) (hg0 _)
    have j₁ := integrable_heatConv hr hcf.aestronglyMeasurable hbf X
    have j₂ := integrable_heatConv (mul_pos hν0 hr) hcf.aestronglyMeasurable hbf X
    calc A₁ s ≤ ∫ Y, √ν * (heatKernel (ν * (t - s)) (X - Y) * f s Y) := by
          refine integral_mono j₁ (j₂.const_mul _) fun Y => ?_
          show heatKernel (t - s) (X - Y) * f s Y ≤ √ν * (heatKernel (ν * (t - s)) (X - Y) * f s Y)
          calc heatKernel (t - s) (X - Y) * f s Y ≤ (√ν * heatKernel (ν * (t - s)) (X - Y)) * f s Y :=
                mul_le_mul_of_nonneg_right (heatKernel_le_sqrt_mul hν hr _) (hf0 Y)
            _ = _ := mul_assoc _ _ _
      _ = √ν * A₂ s := integral_const_mul _ _
  have hint : ∫ s in (0 : ℝ)..t, A₁ s ≤ √ν * ∫ s in (0 : ℝ)..t, A₂ s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo h0.le i₁ (i₂.const_mul _) hcmp
  -- the free evolutions
  obtain ⟨M₀, hM₀⟩ := hsol.bounded 0 ⟨le_rfl, h0.trans htm⟩
  have hslice : ∀ (u : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry u) (Ico 0 τmax ×ˢ univ) → Continuous (u 0) :=
    fun u hu => DuhamelHyp.slice hu ⟨le_rfl, h0.trans htm⟩
  have hF₀c : Continuous F₀ := by
    have h1 := hslice F hsol.cont_F
    rwa [show F 0 = F₀ from funext hsol.initial_F] at h1
  have hT₀c : Continuous T₀ := by
    have h1 := hslice T hsol.cont_T
    rwa [show T 0 = T₀ from funext hsol.initial_T] at h1
  have hF₀b : ∀ y, |F₀ y| ≤ M₀ := fun y => by
    rw [← hsol.initial_F]; exact (hM₀ 0 ⟨le_rfl, le_rfl⟩ y).1
  have hT₀b : ∀ y, |T₀ y| ≤ M₀ := fun y => by
    rw [← hsol.initial_T]; exact (hM₀ 0 ⟨le_rfl, le_rfl⟩ y).2
  have hfree : ∀ {r K : ℝ} {u : ℝ → ℝ}, 0 < r → Continuous u → (∀ y, |u y| ≤ M₀) → (∀ y, u y ≤ K) →
      ∫ Y, heatKernel r (X - Y) * u Y ≤ K := by
    intro r K u hr hu hub huK
    calc ∫ Y, heatKernel r (X - Y) * u Y ≤ ∫ Y, heatKernel r (X - Y) * K :=
          integral_mono (integrable_heatConv hr hu.aestronglyMeasurable hub X)
            ((integrable_heatKernel_sub hr X).mul_const K)
            fun Y => mul_le_mul_of_nonneg_left (huK Y) (heatKernel_nonneg _ _)
      _ = K := by rw [integral_mul_const, integral_heatKernel_sub hr X, one_mul]
  have e₁ := hsol.temperature_duhamel hg h0 htm X
  have e₂ := hsol.fuel_duhamel hν0 hg h0 htm X
  have b₁ := hfree h0 hT₀c hT₀b hT₀
  have b₂ := hfree (mul_pos hν0 h0) hF₀c hF₀b (fun y => (hF₀ y).2)
  have b₃ := hF t ht X
  have b₄ : ∫ s in (0 : ℝ)..t, A₂ s ≤ KF := by
    have e₃ : F t X = (∫ Y, heatKernel (ν * t) (X - Y) * F₀ Y) - ∫ s in (0 : ℝ)..t, A₂ s := e₂
    linarith only [e₃, b₂, b₃]
  have b₅ := mul_le_mul_of_nonneg_left b₄ hsν
  have e₄ : T t X = (∫ Y, heatKernel t (X - Y) * T₀ Y) + ∫ s in (0 : ℝ)..t, A₁ s := e₁
  linarith only [e₄, b₁, hint, b₅]

/-! ### Higher dimensions -/

open Laplacian InnerProductSpace in
/-- The Laplacian of a function of one coordinate. -/
theorem laplacian_coord {n : ℕ} (i₀ : Fin n) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    (Δ fun y : EuclideanSpace ℝ (Fin n) => u (y i₀)) x = deriv (deriv u) (x i₀) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) => u (y i₀)) = u ∘ L := rfl
  rw [hcomp, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  have h1 : ∀ i : Fin n, iteratedFDeriv ℝ 2 (u ∘ L) x
      ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] =
      if i = i₀ then deriv (deriv u) (x i₀) else 0 := by
    intro i
    rw [L.iteratedFDeriv_comp_right hu x le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, iteratedDeriv_one]
    have h2 : L (EuclideanSpace.basisFun (Fin n) ℝ i) = if i = i₀ then 1 else 0 := by
      show (EuclideanSpace.basisFun (Fin n) ℝ i) i₀ = _
      rw [EuclideanSpace.basisFun_apply]
      simp [Pi.single_apply, eq_comm]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    split_ifs with h
    · simp only [mul_one, one_smul]; rfl
    · simp only [mul_zero, zero_smul]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

open Laplacian InnerProductSpace in
/-- **Introduction of the paper**: extending the solution of Theorem A constantly in the transverse variables gives examples of
blowup on `ℝⁿ` with smooth bounded nonnegative data. For the functions `u(τ, x) = F(τ, x_{i₀})`, `v(τ, x) = T(τ, x_{i₀})`:
`u_τ = νΔu − u g(v)`, `v_τ = Δv + u g(v)`, `0 ≤ u ≤ ‖u₀‖_∞`, the solution is bounded on `[0, τ'] × ℝⁿ` for `τ' < τ_*`, and
`v(τ, x) → ∞` as `τ ↑ τ_*` at every point of the hyperplane `x_{i₀} = 0`. -/
theorem blowup_in_dimension {n : ℕ} (i₀ : Fin n) :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
        ∃ (u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ) (Mb : ℝ), ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ v₀ ∧
          (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ Mb ∧ 0 ≤ v₀ x ∧ v₀ x ≤ Mb) ∧
          ∃ (τstar : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), 0 < τstar ∧
            (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
            ContinuousOn (Function.uncurry u) (Ico 0 τstar ×ˢ univ) ∧
            ContinuousOn (Function.uncurry v) (Ico 0 τstar ×ˢ univ) ∧
            (∀ τ ∈ Ioo 0 τstar, ContDiff ℝ 2 (u τ) ∧ ContDiff ℝ 2 (v τ) ∧ ∀ x,
              DifferentiableAt ℝ (fun t => u t x) τ ∧ DifferentiableAt ℝ (fun t => v t x) τ ∧
              deriv (fun t => u t x) τ = ν * (Δ (u τ)) x - u τ x * expPow ρ (v τ x) ∧
              deriv (fun t => v t x) τ = (Δ (v τ)) x + u τ x * expPow ρ (v τ x)) ∧
            (∀ τ ∈ Ico 0 τstar, ∀ x, 0 ≤ u τ x ∧ u τ x ≤ ⨆ y, u₀ y) ∧
            (∀ τ' ∈ Ico 0 τstar, ∃ M : ℝ, ∀ τ ∈ Icc 0 τ', ∀ x, |u τ x| ≤ M ∧ |v τ x| ≤ M) ∧
            ∀ x : EuclideanSpace ℝ (Fin n), x i₀ = 0 → Tendsto (fun τ => v τ x) (𝓝[<] τstar) atTop := by
  obtain ⟨εstar, hε, hA⟩ := Dyn.Final.theoremA_unconditional
  refine ⟨εstar, hε, fun ν ρ h1 h2 h3 => ?_⟩
  obtain ⟨F₀, T₀, hF₀, hT₀, τstar, F, T, ⟨hsol, _⟩, hfuel, hlim, _⟩ := hA ν ρ h1 h2 h3
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hLsurj : Function.Surjective fun y : EuclideanSpace ℝ (Fin n) => y i₀ := fun t =>
    ⟨EuclideanSpace.single i₀ t, by simp⟩
  have hbd : ∀ w : ℝ → ℝ, IsAdmissibleDatum w → ∃ M, ∀ x, w x ≤ M := fun w hw => by
    have hb := hw.smooth.continuous.bddAbove_range_of_hasCompactSupport hw.compactSupport
    exact ⟨⨆ x, w x, fun x => le_ciSup hb x⟩
  obtain ⟨M₁, hM₁⟩ := hbd F₀ hF₀
  obtain ⟨M₂, hM₂⟩ := hbd T₀ hT₀
  refine ⟨fun x => F₀ (x i₀), fun x => T₀ (x i₀), max M₁ M₂, hF₀.smooth.comp L.contDiff, hT₀.smooth.comp L.contDiff,
    fun x => ⟨hF₀.nonneg _, (hM₁ _).trans (le_max_left _ _), hT₀.nonneg _, (hM₂ _).trans (le_max_right _ _)⟩,
    τstar, fun τ x => F τ (x i₀), fun τ x => T τ (x i₀), hsol.pos_time,
    fun x => ⟨hsol.initial_F _, hsol.initial_T _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsol.cont_F.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  · exact hsol.cont_T.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  · intro τ hτ
    have hF2 := hsol.contDiffSpace_F τ hτ
    have hT2 := hsol.contDiffSpace_T τ hτ
    refine ⟨hF2.comp L.contDiff, hT2.comp L.contDiff, fun x => ⟨hsol.diffTime_F τ hτ _, hsol.diffTime_T τ hτ _, ?_, ?_⟩⟩
    · rw [laplacian_coord i₀ hF2 x]; exact hsol.pde_F τ hτ (x i₀)
    · rw [laplacian_coord i₀ hT2 x]; exact hsol.pde_T τ hτ (x i₀)
  · intro τ hτ x
    refine ⟨(hfuel τ hτ _).1, (hfuel τ hτ (x i₀)).2.trans (le_of_eq ?_)⟩
    exact (hLsurj.iSup_comp F₀).symm
  · intro τ' hτ'
    obtain ⟨M, hM⟩ := hsol.bounded τ' hτ'
    exact ⟨M, fun τ hτ x => hM τ hτ _⟩
  · intro x hx
    show Tendsto (fun τ => T τ (x i₀)) (𝓝[<] τstar) atTop
    rw [hx]; exact hlim

/-! ### Scaling of the Neumann problem -/

open scoped Pointwise in
private lemma derivWithin_scale {c R : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x : ℝ) :
    derivWithin (fun X => f (c * X)) (Icc (-(R / c)) (R / c)) x = c * derivWithin f (Icc (-R) R) (c * x) := by
  have h1 : c • Icc (-(R / c)) (R / c) = Icc (-R) R := by
    have h3 : c • Icc (-(R / c)) (R / c) = (fun X => c * X) '' Icc (-(R / c)) (R / c) := rfl
    rw [h3, image_mul_left_Icc' hc, mul_neg, mul_div_cancel₀ _ hc.ne']
  have h2 := derivWithin_comp_mul_left c f (Icc (-(R / c)) (R / c)) x
  rw [h1, smul_eq_mul] at h2
  exact h2

private lemma derivWithin_scale2 {c R : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x : ℝ) :
    derivWithin (derivWithin (fun X => f (c * X)) (Icc (-(R / c)) (R / c))) (Icc (-(R / c)) (R / c)) x =
      c ^ 2 * derivWithin (derivWithin f (Icc (-R) R)) (Icc (-R) R) (c * x) := by
  have h1 : derivWithin (fun X => f (c * X)) (Icc (-(R / c)) (R / c)) =
      fun X => c * derivWithin f (Icc (-R) R) (c * X) := funext fun X => derivWithin_scale hc f X
  rw [h1, derivWithin_const_mul_field, derivWithin_scale hc]
  ring

/-- **Scaling of the Neumann problem** (after Proposition `ct20:intervals`): if `(F, T)` solves the Neumann problem on `(−R, R)`
with the rate `g`, then `(F, T)(c²τ, cX)` solves the Neumann problem on `(−R/c, R/c)` with the rate `c²g`. -/
theorem neumann_scaling {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {R τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    (h : IsNeumannSolution ν g F₀ T₀ R τmax F T) {c : ℝ} (hc : 0 < c) :
    IsNeumannSolution ν (fun y => c ^ 2 * g y) (fun X => F₀ (c * X)) (fun X => T₀ (c * X)) (R / c) (τmax / c ^ 2)
      (fun τ X => F (c ^ 2 * τ) (c * X)) (fun τ X => T (c ^ 2 * τ) (c * X)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hX : ∀ {X : ℝ}, X ∈ Icc (-(R / c)) (R / c) → c * X ∈ Icc (-R) R := fun {X} hX => by
    have h1 := mul_le_mul_of_nonneg_left hX.1 hc.le
    have h2 := mul_le_mul_of_nonneg_left hX.2 hc.le
    rw [mul_neg, mul_div_cancel₀ _ hc.ne'] at h1
    rw [mul_div_cancel₀ _ hc.ne'] at h2
    exact ⟨h1, h2⟩
  have hXo : ∀ {X : ℝ}, X ∈ Ioo (-(R / c)) (R / c) → c * X ∈ Ioo (-R) R := fun {X} hX => by
    have h1 := mul_lt_mul_of_pos_left hX.1 hc
    have h2 := mul_lt_mul_of_pos_left hX.2 hc
    rw [mul_neg, mul_div_cancel₀ _ hc.ne'] at h1
    rw [mul_div_cancel₀ _ hc.ne'] at h2
    exact ⟨h1, h2⟩
  have hτ : ∀ {τ : ℝ}, τ ∈ Ioo 0 (τmax / c ^ 2) → c ^ 2 * τ ∈ Ioo 0 τmax := fun {τ} hτ =>
    ⟨mul_pos hc2 hτ.1, by have := (lt_div_iff₀' hc2).mp hτ.2; exact this⟩
  have hτc : ∀ {τ : ℝ}, τ ∈ Ico 0 (τmax / c ^ 2) → c ^ 2 * τ ∈ Ico 0 τmax := fun {τ} hτ =>
    ⟨mul_nonneg hc2.le hτ.1, by have := (lt_div_iff₀' hc2).mp hτ.2; exact this⟩
  have hmap : Continuous fun p : ℝ × ℝ => (c ^ 2 * p.1, c * p.2) := by fun_prop
  have hm1 : MapsTo (fun p : ℝ × ℝ => (c ^ 2 * p.1, c * p.2)) (Ico 0 (τmax / c ^ 2) ×ˢ Icc (-(R / c)) (R / c))
      (Ico 0 τmax ×ˢ Icc (-R) R) := fun p hp => ⟨hτc hp.1, hX hp.2⟩
  have hm2 : MapsTo (fun p : ℝ × ℝ => (c ^ 2 * p.1, c * p.2)) (Ioo 0 (τmax / c ^ 2) ×ˢ Icc (-(R / c)) (R / c))
      (Ioo 0 τmax ×ˢ Icc (-R) R) := fun p hp => ⟨hτ hp.1, hX hp.2⟩
  have hdt : ∀ (u : ℝ → ℝ → ℝ) (τ X : ℝ),
      dTime (fun τ X => u (c ^ 2 * τ) (c * X)) τ X = c ^ 2 * dTime u (c ^ 2 * τ) (c * X) := fun u τ X => by
    have := deriv_comp_mul_left (c ^ 2) (fun t => u t (c * X)) τ
    rw [smul_eq_mul] at this
    exact this
  have hdx : ∀ (u : ℝ → ℝ → ℝ) (τ X : ℝ),
      dSpace2 (fun τ X => u (c ^ 2 * τ) (c * X)) τ X = c ^ 2 * dSpace2 u (c ^ 2 * τ) (c * X) := fun u τ X => by
    have h1 : deriv (fun X => u (c ^ 2 * τ) (c * X)) = fun X => c * deriv (u (c ^ 2 * τ)) (c * X) := by
      funext x
      have := deriv_comp_mul_left c (u (c ^ 2 * τ)) x
      rw [smul_eq_mul] at this
      exact this
    show deriv (deriv fun X => u (c ^ 2 * τ) (c * X)) X = c ^ 2 * deriv (deriv (u (c ^ 2 * τ))) (c * X)
    rw [h1, deriv_const_mul_field]
    have h2 := deriv_comp_mul_left c (deriv (u (c ^ 2 * τ))) X
    rw [smul_eq_mul] at h2
    rw [show (fun X => deriv (u (c ^ 2 * τ)) (c * X)) = (deriv (u (c ^ 2 * τ)) <| c * ·) from rfl, h2]
    ring
  have hreg : ∀ {u : ℝ → ℝ → ℝ}, (∀ τ ∈ Ioo 0 τmax, ContDiffOn ℝ 2 (u τ) (Icc (-R) R)) →
      ∀ τ ∈ Ioo 0 (τmax / c ^ 2), ContDiffOn ℝ 2 (fun X => u (c ^ 2 * τ) (c * X)) (Icc (-(R / c)) (R / c)) :=
    fun hu τ hτ' => (hu _ (hτ hτ')).comp (contDiff_const.mul contDiff_id).contDiffOn fun X hX' => hX hX'
  have hcd : ∀ {u : ℝ → ℝ → ℝ}, (ContinuousOn (Function.uncurry (dTime u)) (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (u p.1) (Icc (-R) R) p.2) (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (derivWithin (u p.1) (Icc (-R) R)) (Icc (-R) R) p.2)
        (Ioo 0 τmax ×ˢ Icc (-R) R)) →
      ContinuousOn (Function.uncurry (dTime fun τ X => u (c ^ 2 * τ) (c * X)))
        (Ioo 0 (τmax / c ^ 2) ×ˢ Icc (-(R / c)) (R / c)) ∧
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (fun X => u (c ^ 2 * p.1) (c * X)) (Icc (-(R / c)) (R / c)) p.2)
        (Ioo 0 (τmax / c ^ 2) ×ˢ Icc (-(R / c)) (R / c)) ∧
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (derivWithin (fun X => u (c ^ 2 * p.1) (c * X))
        (Icc (-(R / c)) (R / c))) (Icc (-(R / c)) (R / c)) p.2) (Ioo 0 (τmax / c ^ 2) ×ˢ Icc (-(R / c)) (R / c)) := by
    intro u hu
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hu.1.comp hmap.continuousOn hm2).const_mul (c ^ 2)
      refine h1.congr fun p _ => ?_
      exact hdt u p.1 p.2
    · have h1 := (hu.2.1.comp hmap.continuousOn hm2).const_mul c
      refine h1.congr fun p _ => ?_
      exact derivWithin_scale hc (u (c ^ 2 * p.1)) p.2
    · have h1 := (hu.2.2.comp hmap.continuousOn hm2).const_mul (c ^ 2)
      refine h1.congr fun p _ => ?_
      exact derivWithin_scale2 hc (u (c ^ 2 * p.1)) p.2
  have hneu : ∀ {u : ℝ → ℝ → ℝ}, (∀ τ ∈ Ioo 0 τmax, derivWithin (u τ) (Icc (-R) R) (-R) = 0 ∧
      derivWithin (u τ) (Icc (-R) R) R = 0) → ∀ τ ∈ Ioo 0 (τmax / c ^ 2),
      derivWithin (fun X => u (c ^ 2 * τ) (c * X)) (Icc (-(R / c)) (R / c)) (-(R / c)) = 0 ∧
      derivWithin (fun X => u (c ^ 2 * τ) (c * X)) (Icc (-(R / c)) (R / c)) (R / c) = 0 := by
    intro u hu τ hτ'
    obtain ⟨h1, h2⟩ := hu _ (hτ hτ')
    rw [derivWithin_scale hc, derivWithin_scale hc, mul_neg, mul_div_cancel₀ _ hc.ne', h1, h2, mul_zero]
    exact ⟨rfl, rfl⟩
  exact
    { pos_R := div_pos h.pos_R hc
      pos_time := div_pos h.pos_time hc2
      initial_F := fun X hX' => by rw [mul_zero]; exact h.initial_F _ (hX hX')
      initial_T := fun X hX' => by rw [mul_zero]; exact h.initial_T _ (hX hX')
      cont_F := h.cont_F.comp hmap.continuousOn hm1
      cont_T := h.cont_T.comp hmap.continuousOn hm1
      diffTime_F := fun τ hτ' X hX' =>
        (h.diffTime_F _ (hτ hτ') _ (hX hX')).comp τ (differentiableAt_id.const_mul (c ^ 2))
      diffTime_T := fun τ hτ' X hX' =>
        (h.diffTime_T _ (hτ hτ') _ (hX hX')).comp τ (differentiableAt_id.const_mul (c ^ 2))
      contDiffSpace_F := hreg h.contDiffSpace_F
      contDiffSpace_T := hreg h.contDiffSpace_T
      contDeriv_F := hcd h.contDeriv_F
      contDeriv_T := hcd h.contDeriv_T
      pde_F := fun τ hτ' X hX' => by
        rw [hdt, hdx, h.pde_F _ (hτ hτ') _ (hXo hX')]; ring
      pde_T := fun τ hτ' X hX' => by
        rw [hdt, hdx, h.pde_T _ (hτ hτ') _ (hXo hX')]; ring
      neumann_F := hneu h.neumann_F
      neumann_T := hneu h.neumann_T }

/-- **The observation after Proposition `ct20:intervals`** on the fixed interval `(−1, 1)`. Let the data `(F₀, T₀)` satisfy the
conclusion of the proposition. For `R > r` let `(F^R, T^R)` be the maximal classical solution of the Neumann problem on
`(−1, 1)` with the rate `R²g`, `g(T) = e^{T^ρ}`, and the data `F₀(RX)`, `T₀(RX)`, whose supremum norms do not depend on `R`.
Then `sup_{τ < τ_R}‖T^R(τ)‖_∞ → ∞` as `R → ∞`: a temperature bound that depends only on the diffusivities, the rate `g` and
the supremum norms of the data cannot be uniform in the coefficient `R²` multiplying `g`. -/
theorem no_uniform_bound_on_unit_interval {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Dyn.Final.NeumannIntervalsBlowup ν ρ F₀ T₀ r) (τ₁ : ℝ → EReal) (F₁ T₁ : ℝ → ℝ → ℝ → ℝ)
    (hsol : ∀ R > r, ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τ₁ R →
      IsNeumannSolution ν (fun y => R ^ 2 * expPow ρ y) (fun X => F₀ (R * X)) (fun X => T₀ (R * X)) 1 τ' (F₁ R) (T₁ R))
    (halt : ∀ R > r, τ₁ R ≠ ⊤ → ∀ M : ℝ,
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τ₁ R ∧ ∃ X ∈ Icc (-1 : ℝ) 1, M < T₁ R τ X) :
    ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀, ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τ₁ R ∧ ∃ X ∈ Icc (-1 : ℝ) 1, N ≤ T₁ R τ X := by
  classical
  -- the scaled existence time `R²τ_R`
  let τR : ℝ → EReal := fun R => if τ₁ R = ⊤ then ⊤ else ((R ^ 2 * (τ₁ R).toReal : ℝ) : EReal)
  have hpos : ∀ R > r, 0 < R := fun R hR => lt_of_le_of_lt hr hR
  -- a finite existence time is a real number
  have hreal : ∀ R > r, τ₁ R ≠ ⊤ → ((τ₁ R).toReal : EReal) = τ₁ R := fun R hR htop => by
    obtain ⟨τ, _, hτ, _⟩ := halt R hR htop 0
    exact EReal.coe_toReal htop (ne_bot_of_gt hτ)
  have hlt : ∀ R > r, ∀ t : ℝ, (t : EReal) < τR R ↔ ((t / R ^ 2 : ℝ) : EReal) < τ₁ R := fun R hR t => by
    have hR2 : 0 < R ^ 2 := pow_pos (hpos R hR) 2
    by_cases htop : τ₁ R = ⊤
    · simp only [τR, htop, if_true]
      exact ⟨fun _ => EReal.coe_lt_top _, fun _ => EReal.coe_lt_top _⟩
    · simp only [τR, htop, if_false]
      rw [← hreal R hR htop, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀' hR2]
      simp only [EReal.toReal_coe]
  have hle : ∀ R > r, ∀ t : ℝ, (t : EReal) ≤ τR R → ((t / R ^ 2 : ℝ) : EReal) ≤ τ₁ R := fun R hR t => by
    have hR2 : 0 < R ^ 2 := pow_pos (hpos R hR) 2
    by_cases htop : τ₁ R = ⊤
    · intro _; rw [htop]; exact le_top
    · simp only [τR, htop, if_false]
      intro h1
      rw [← hreal R hR htop, EReal.coe_le_coe_iff, div_le_iff₀' hR2]
      exact EReal.coe_le_coe_iff.mp h1
  -- the solutions scaled back to `(−R, R)`
  have key := h τR (fun R τ X => F₁ R (R⁻¹ ^ 2 * τ) (R⁻¹ * X)) (fun R τ X => T₁ R (R⁻¹ ^ 2 * τ) (R⁻¹ * X)) ?_ ?_
  · intro N
    obtain ⟨R₀, hR₀⟩ := key N
    refine ⟨max R₀ (r + 1), fun R hR => ?_⟩
    have hRr : R > r := lt_of_lt_of_le (by linarith only) ((le_max_right R₀ (r + 1)).trans hR)
    have hR0 := hpos R hRr
    obtain ⟨τ, h1, h2, X, hX, h3⟩ := hR₀ R ((le_max_left _ _).trans hR)
    have e1 : R⁻¹ ^ 2 * τ = τ / R ^ 2 := by rw [inv_pow]; ring
    rw [e1] at h3
    refine ⟨τ / R ^ 2, div_nonneg h1 (by positivity), (hlt R hRr τ).mp h2, R⁻¹ * X, ?_, h3⟩
    have h4 := mul_le_mul_of_nonneg_left hX.1 (inv_nonneg.mpr hR0.le)
    have h5 := mul_le_mul_of_nonneg_left hX.2 (inv_nonneg.mpr hR0.le)
    rw [mul_neg, inv_mul_cancel₀ hR0.ne'] at h4
    rw [inv_mul_cancel₀ hR0.ne'] at h5
    exact ⟨h4, h5⟩
  · intro R hR τ' hτ' hτle
    have hR0 := hpos R hR
    have h1 := neumann_scaling (hsol R hR (τ' / R ^ 2) (by positivity) (hle R hR τ' hτle)) (c := R⁻¹) (inv_pos.mpr hR0)
    have e1 : (fun y => R⁻¹ ^ 2 * (R ^ 2 * expPow ρ y)) = expPow ρ := by
      funext y; rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    have e2 : ∀ u : ℝ → ℝ, (fun X => (fun X => u (R * X)) (R⁻¹ * X)) = u := fun u => by
      funext X
      show u (R * (R⁻¹ * X)) = u X
      rw [mul_inv_cancel_left₀ hR0.ne']
    have e3 : (1 : ℝ) / R⁻¹ = R := by rw [one_div, inv_inv]
    have e4 : τ' / R ^ 2 / R⁻¹ ^ 2 = τ' := by rw [inv_pow]; field_simp
    rw [e1, e2, e2, e3, e4] at h1
    exact h1
  · intro R hR htop M
    have hR0 := hpos R hR
    have hR2 : 0 < R ^ 2 := by positivity
    have htop' : τ₁ R ≠ ⊤ := fun h0 => htop (by simp only [τR, h0, if_true])
    obtain ⟨τ, h1, h2, X, hX, h3⟩ := halt R hR htop' M
    refine ⟨R ^ 2 * τ, mul_nonneg hR2.le h1, (hlt R hR _).mpr ?_, R * X, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ hR2.ne']; exact h2
    · have h4 := mul_le_mul_of_nonneg_left hX.1 hR0.le
      have h5 := mul_le_mul_of_nonneg_left hX.2 hR0.le
      rw [mul_neg, mul_one] at h4
      rw [mul_one] at h5
      exact ⟨h4, h5⟩
    · show M < T₁ R (R⁻¹ ^ 2 * (R ^ 2 * τ)) (R⁻¹ * (R * X))
      rw [inv_mul_cancel_left₀ hR0.ne', ← mul_assoc, inv_pow, inv_mul_cancel₀ hR2.ne', one_mul]
      exact h3

end ThermoBlowup.Intro
