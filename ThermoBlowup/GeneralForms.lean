/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.StripGrowth
import Mathlib.Analysis.ODE.Gronwall

/-!
# Two auxiliary lemmas of Part VII without regularity assumptions on the coefficients

* `uc8_strip_a_stated` — Lemma `uc8:strip` (a) for arbitrary bounded coefficients: the earlier forms (`strip_deriv_bound_cG`,
  `strip_deriv_bound_vec`) assume that the diagonal drift is continuous.
* `rc9_apriori_stated` — Lemma `rc9:apriori` for absolutely continuous `y` with `y, y′ ∈ L²(m dx)`: the earlier form
  (`apriori_growth`) assumes `y ∈ C¹`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Lemma `uc8:strip` (a).** Let `Y : [η₀ − 1, η₀ + 1] → ℝⁿ` be twice differentiable with `Y″ = 𝖻Y′ + 𝖼Y + 𝖦`, `𝖻 = diag(b_i)`,
`|b_i| ≤ b₀`, and `𝖼` of `ℓ^∞` operator norm `max_i ∑_j |c_ij| ≤ c₀`. Then, in the maximum norm,
`|Y′(η₀)| ≤ e^{2b₀}[(2 + c₀) sup|Y| + sup|𝖦|]`. The coefficients are arbitrary bounded functions. -/
theorem uc8_strip_a_stated {n : ℕ} {η₀ b₀ c₀ M Gs : ℝ} {Y Y' Y'' G : ℝ → Fin n → ℝ}
    {b : Fin n → ℝ → ℝ} {c : ℝ → Fin n → Fin n → ℝ}
    (hb0 : ∀ i, ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), |b i η| ≤ b₀)
    (hc0 : ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), ∀ i, ∑ j, |c η i j| ≤ c₀)
    (hY : ∀ i, ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), HasDerivWithinAt (fun η => Y η i) (Y' η i) (Icc (η₀ - 1) (η₀ + 1)) η)
    (hY' : ∀ i, ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), HasDerivWithinAt (fun η => Y' η i) (Y'' η i) (Icc (η₀ - 1) (η₀ + 1)) η)
    (hode : ∀ i, ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), Y'' η i = b i η * Y' η i + ∑ j, c η i j * Y η j + G η i)
    (hM : ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), ∀ i, |Y η i| ≤ M) (hG : ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), ∀ i, |G η i| ≤ Gs) :
    ∀ i, |Y' η₀ i| ≤ Real.exp (2 * b₀) * ((2 + c₀) * M + Gs) := by
  intro i
  have h0I : η₀ ∈ Icc (η₀ - 1) (η₀ + 1) := ⟨by linarith, by linarith⟩
  have hb₀ : 0 ≤ b₀ := (abs_nonneg _).trans (hb0 i η₀ h0I)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM η₀ h0I i)
  have hG0 : 0 ≤ Gs := (abs_nonneg _).trans (hG η₀ h0I i)
  have hc₀ : 0 ≤ c₀ := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hc0 η₀ h0I i)
  -- the coupling and the source are a forcing of size `c₀M + G_*`
  have hF : ∀ η ∈ Icc (η₀ - 1) (η₀ + 1), |∑ j, c η i j * Y η j + G η i| ≤ c₀ * M + Gs := by
    intro η hη
    have h1 : |∑ j, c η i j * Y η j| ≤ c₀ * M := by
      calc |∑ j, c η i j * Y η j| ≤ ∑ j, |c η i j * Y η j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c η i j| * M := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM η hη j) (abs_nonneg _)
        _ = (∑ j, |c η i j|) * M := by rw [Finset.sum_mul]
        _ ≤ c₀ * M := mul_le_mul_of_nonneg_right (hc0 η hη i) hM0
    exact (abs_add_le _ _).trans (add_le_add h1 (hG η hη i))
  have hint : ∀ η ∈ Ioo (η₀ - 1) (η₀ + 1), HasDerivAt (fun η => Y η i) (Y' η i) η := fun η hη =>
    (hY i η (Ioo_subset_Icc_self hη)).hasDerivAt (Icc_mem_nhds hη.1 hη.2)
  -- a point where `|Y_i′| ≤ 2M`
  obtain ⟨η₁, hη₁, hmv⟩ := exists_hasDerivAt_eq_slope (fun η => Y η i) (fun η => Y' η i) (by linarith : η₀ - 1 < η₀)
    (fun η hη => ((hY i η ⟨hη.1, by linarith [hη.2]⟩).continuousWithinAt).mono (Icc_subset_Icc_right (by linarith)))
    (fun η hη => hint η ⟨hη.1, by linarith [hη.2]⟩)
  have h2M : |Y' η₁ i| ≤ 2 * M := by
    have e : Y' η₁ i = Y η₀ i - Y (η₀ - 1) i := by rw [hmv]; simp
    rw [e]
    have := abs_sub (Y η₀ i) (Y (η₀ - 1) i)
    linarith [hM η₀ h0I i, hM (η₀ - 1) ⟨le_rfl, by linarith⟩ i]
  -- Gronwall on `[η₁, η₀]`
  have hsub : Icc η₁ η₀ ⊆ Icc (η₀ - 1) (η₀ + 1) := Icc_subset_Icc hη₁.1.le (by linarith)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun η => Y' η i) (f' := fun η => Y'' η i) (δ := 2 * M)
    (K := b₀) (ε := c₀ * M + Gs) (a := η₁) (b := η₀)
    (fun η hη => ((hY' i η (hsub hη)).continuousWithinAt).mono hsub)
    (fun η hη => ((hY' i η (hsub ⟨hη.1, hη.2.le⟩)).hasDerivAt
      (Icc_mem_nhds (lt_of_lt_of_le hη₁.1 hη.1) (by linarith [hη.2]))).hasDerivWithinAt)
    (by rw [Real.norm_eq_abs]; exact h2M)
    (fun η hη => by
      have hηI := hsub ⟨hη.1, hη.2.le⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hode i η hηI, add_assoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hF η hηI))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb0 i η hηI) (abs_nonneg _)) η₀ ⟨hη₁.2.le, le_rfl⟩
  rw [Real.norm_eq_abs] at hgr
  refine hgr.trans ?_
  have hx0 : 0 ≤ η₀ - η₁ := by linarith [hη₁.2]
  have hx1 : η₀ - η₁ ≤ 1 := by linarith [hη₁.1]
  have hε : 0 ≤ c₀ * M + Gs := by positivity
  have hexp1 : 1 ≤ Real.exp (2 * b₀) := Real.one_le_exp (by linarith)
  have hle : gronwallBound (2 * M) b₀ (c₀ * M + Gs) (η₀ - η₁) ≤ Real.exp (2 * b₀) * (2 * M + (c₀ * M + Gs)) := by
    rcases hb₀.eq_or_lt with hb | hb
    · rw [← hb, gronwallBound_K0]
      have h1 : (c₀ * M + Gs) * (η₀ - η₁) ≤ c₀ * M + Gs := mul_le_of_le_one_right hε hx1
      simp only [mul_zero, Real.exp_zero, one_mul]
      linarith
    · rw [gronwallBound_of_K_ne_0 hb.ne']
      show 2 * M * Real.exp (b₀ * (η₀ - η₁)) + (c₀ * M + Gs) / b₀ * (Real.exp (b₀ * (η₀ - η₁)) - 1) ≤ _
      have h1 : Real.exp (b₀ * (η₀ - η₁)) ≤ Real.exp (2 * b₀) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (Real.exp (b₀ * (η₀ - η₁)) - 1) / b₀ ≤ Real.exp (2 * b₀) := by
        rw [div_le_iff₀ hb]
        -- `e^z − 1 ≤ ze^z`
        have h3 := Real.add_one_le_exp (-(b₀ * (η₀ - η₁)))
        have h4 : Real.exp (b₀ * (η₀ - η₁)) * Real.exp (-(b₀ * (η₀ - η₁))) = 1 := by rw [← Real.exp_add]; simp
        have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (b₀ * (η₀ - η₁))).le
        rw [h4] at h5
        have h6 : b₀ * (η₀ - η₁) * Real.exp (b₀ * (η₀ - η₁)) ≤ b₀ * Real.exp (2 * b₀) :=
          mul_le_mul (mul_le_of_le_one_right hb.le hx1) h1 (Real.exp_pos _).le hb.le
        linarith
      have h7 : (c₀ * M + Gs) / b₀ * (Real.exp (b₀ * (η₀ - η₁)) - 1) =
          (c₀ * M + Gs) * ((Real.exp (b₀ * (η₀ - η₁)) - 1) / b₀) := by ring
      rw [h7]
      have h8 := mul_le_mul_of_nonneg_left h2 hε
      have h9 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * M)
      linarith
  refine hle.trans (le_of_eq (by ring))

/-- **Lemma `rc9:apriori`.** Let `m(x) = e^{−ax²/2}`, `a ≥ 0`, let `y` be absolutely continuous on compact subintervals of `[0, ∞)` with
derivative `y′` (that is, `y(x) = y(0) + ∫₀ˣy′` with `y′` integrable on `[0, x]`), and let `y, y′ ∈ L²((0, ∞), m dx)`. Then
`|y(x)| ≤ √2(‖y‖_X + ‖y′‖_X)e^{a(x+1)²/4}` for `x ≥ 0`. -/
theorem rc9_apriori_stated {a : ℝ} (ha : 0 ≤ a) {y y' : ℝ → ℝ}
    (hy'i : ∀ x, 0 ≤ x → IntervalIntegrable y' volume 0 x) (hy : ∀ x, 0 ≤ x → y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hiy : IntegrableOn (fun t => y t ^ 2 * Real.exp (-(a * t ^ 2) / 2)) (Ioi 0))
    (hiy' : IntegrableOn (fun t => y' t ^ 2 * Real.exp (-(a * t ^ 2) / 2)) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    |y x| ≤ √2 * (√(∫ t in Ioi 0, y t ^ 2 * Real.exp (-(a * t ^ 2) / 2)) +
      √(∫ t in Ioi 0, y' t ^ 2 * Real.exp (-(a * t ^ 2) / 2))) * Real.exp (a * (x + 1) ^ 2 / 4) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => Real.exp (-(a * t ^ 2) / 2) := ⟨_, rfl⟩
  have hmdef : ∀ t, Real.exp (-(a * t ^ 2) / 2) = m t := fun t => by rw [hm]
  simp only [hmdef] at hiy hiy' ⊢
  have hm0 : ∀ t, 0 < m t := fun t => by rw [hm]; exact Real.exp_pos _
  have hmc : Continuous m := by rw [hm]; fun_prop
  obtain ⟨N1, hN1⟩ : ∃ N, N = ∫ t in Ioi 0, y t ^ 2 * m t := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N, N = ∫ t in Ioi 0, y' t ^ 2 * m t := ⟨_, rfl⟩
  rw [← hN1, ← hN2]
  have hN10 : 0 ≤ N1 := by
    rw [hN1]; exact setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (hm0 t).le
  have hN20 : 0 ≤ N2 := by
    rw [hN2]; exact setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (hm0 t).le
  have hx1 : x ≤ x + 1 := by linarith
  have hy'I : ∀ u v, 0 ≤ u → u ≤ v → IntervalIntegrable y' volume u v := fun u v hu huv =>
    (hy'i v (hu.trans huv)).mono_set (by rw [uIcc_of_le huv, uIcc_of_le (hu.trans huv)]; exact Icc_subset_Icc_left hu)
  have hdiff : ∀ u v, 0 ≤ u → u ≤ v → y v - y u = ∫ t in u..v, y' t := by
    intro u v hu huv
    rw [hy v (hu.trans huv), hy u hu, ← intervalIntegral.integral_add_adjacent_intervals (hy'i u hu) (hy'I u v hu huv)]
    ring
  have hyc : ContinuousOn y (Icc x (x + 1)) := by
    have h1 : ContinuousOn (fun z => ∫ t in (0 : ℝ)..z, y' t) (Icc 0 (x + 1)) := by
      have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := x + 1) (f := y')
        (by rw [uIcc_of_le (by linarith)]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
              (hy'i (x + 1) (by linarith)))
      rwa [uIcc_of_le (by linarith)] at h2
    exact ((continuousOn_const.add h1).congr fun z hz => hy z hz.1).mono (Icc_subset_Icc_left hx)
  have hII : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc x (x + 1)) → IntervalIntegrable g volume x (x + 1) := fun hg =>
    (hg.mono (by rw [uIcc_of_le hx1])).intervalIntegrable
  have hIy : IntervalIntegrable (fun t => |y t|) volume x (x + 1) := hII (continuous_abs.comp_continuousOn hyc)
  have hIy' : IntervalIntegrable (fun t => |y' t|) volume x (x + 1) := (hy'I x (x + 1) hx hx1).abs
  -- Step 1: `|y(x)| ≤ ∫ₓ^{x+1}(|y| + |y′|)`
  have hpt : ∀ t ∈ Icc x (x + 1), |y x| ≤ |y t| + ∫ t in x..(x + 1), |y' t| := by
    intro t ht
    have h1 : |∫ s in x..t, y' s| ≤ ∫ s in x..t, |y' s| := intervalIntegral.abs_integral_le_integral_abs ht.1
    have h2 : ∫ s in x..t, |y' s| ≤ ∫ t in x..(x + 1), |y' t| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun s => abs_nonneg _) hIy'
    have h3 : |y x| ≤ |y t| + |y t - y x| := by
      have := abs_sub_abs_le_abs_sub (y x) (y t)
      rw [abs_sub_comm (y x) (y t)] at this
      linarith
    rw [hdiff x t hx ht.1] at h3
    linarith
  have hstep1 : |y x| ≤ ∫ t in x..(x + 1), (|y t| + |y' t|) := by
    have h1 : ∫ t in x..(x + 1), |y x| ≤ ∫ t in x..(x + 1), (|y t| + ∫ t in x..(x + 1), |y' t|) :=
      intervalIntegral.integral_mono_on hx1 intervalIntegrable_const (hIy.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hIy intervalIntegrable_const,
      intervalIntegral.integral_const] at h1
    rw [intervalIntegral.integral_add hIy hIy']
    simp only [show x + 1 - x = 1 by ring, one_smul] at h1
    linarith
  -- Step 2: the weighted bounds on `[x, x + 1]`
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (a * (x + 1) ^ 2 / 2) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hminvc : Continuous fun t => (m t)⁻¹ := hmc.inv₀ fun t => (hm0 t).ne'
  have hminv : ∫ t in x..(x + 1), (m t)⁻¹ ≤ E := by
    have h1 : ∫ t in x..(x + 1), (m t)⁻¹ ≤ ∫ t in x..(x + 1), E :=
      intervalIntegral.integral_mono_on hx1 (hII hminvc.continuousOn) intervalIntegrable_const (fun t ht => by
        rw [hm, hE]
        simp only
        rw [← Real.exp_neg, Real.exp_le_exp]
        have h0 : 0 ≤ t := le_trans hx ht.1
        have : t ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ h0 ht.2 2
        nlinarith)
    rw [intervalIntegral.integral_const] at h1
    simpa [show x + 1 - x = 1 by ring] using h1
  have hsub : Ioc x (x + 1) ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)
  have hJ1 : IntervalIntegrable (fun t => y t ^ 2 * m t) volume x (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mpr (hiy.mono_set hsub)
  have hJ2 : IntervalIntegrable (fun t => y' t ^ 2 * m t) volume x (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mpr (hiy'.mono_set hsub)
  have hptφ : ∀ t, (|y t| + |y' t|) ^ 2 * m t ≤ 2 * (y t ^ 2 * m t + y' t ^ 2 * m t) := fun t => by
    have : (|y t| + |y' t|) ^ 2 ≤ 2 * (y t ^ 2 + y' t ^ 2) := by
      nlinarith [sq_abs (y t), sq_abs (y' t), sq_nonneg (|y t| - |y' t|)]
    nlinarith [hm0 t]
  have hJ3 : IntervalIntegrable (fun t => (|y t| + |y' t|) ^ 2 * m t) volume x (x + 1) := by
    refine ((hJ1.add hJ2).const_mul 2).mono_fun ?_ (Eventually.of_forall fun t => ?_)
    · exact (((intervalIntegrable_iff.mp (hIy.add hIy')).aestronglyMeasurable.pow 2).mul hmc.aestronglyMeasurable)
    · show ‖(|y t| + |y' t|) ^ 2 * m t‖ ≤ ‖2 * (y t ^ 2 * m t + y' t ^ 2 * m t)‖
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hm0 t).le),
        Real.norm_of_nonneg (mul_nonneg two_pos.le (add_nonneg (mul_nonneg (sq_nonneg _) (hm0 t).le)
          (mul_nonneg (sq_nonneg _) (hm0 t).le)))]
      exact hptφ t
  have hφ2 : ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤ 2 * (N1 + N2) := by
    have h1 : ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤
        ∫ t in x..(x + 1), 2 * (y t ^ 2 * m t + y' t ^ 2 * m t) :=
      intervalIntegral.integral_mono_on hx1 hJ3 ((hJ1.add hJ2).const_mul 2) (fun t _ => hptφ t)
    have h2 : ∫ t in x..(x + 1), y t ^ 2 * m t ≤ N1 := by
      rw [intervalIntegral.integral_of_le hx1, hN1]
      exact setIntegral_mono_set hiy (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => mul_nonneg (sq_nonneg _) (hm0 t).le) (Eventually.of_forall fun t ht => hsub ht)
    have h3 : ∫ t in x..(x + 1), y' t ^ 2 * m t ≤ N2 := by
      rw [intervalIntegral.integral_of_le hx1, hN2]
      exact setIntegral_mono_set hiy' (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => mul_nonneg (sq_nonneg _) (hm0 t).le) (Eventually.of_forall fun t ht => hsub ht)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hJ1 hJ2] at h1
    linarith
  -- Step 3: the inequality of the means with a free parameter, then the best parameter
  have hlam : ∀ lam : ℝ, 0 < lam → |y x| ≤ lam * (N1 + N2) + E / (2 * lam) := by
    intro lam hlam
    have hIA : IntervalIntegrable (fun t => lam / 2 * ((|y t| + |y' t|) ^ 2 * m t)) volume x (x + 1) := hJ3.const_mul _
    have hIB : IntervalIntegrable (fun t => 1 / (2 * lam) * (m t)⁻¹) volume x (x + 1) :=
      hII (continuousOn_const.mul hminvc.continuousOn)
    have h1 : ∫ t in x..(x + 1), (|y t| + |y' t|) ≤
        ∫ t in x..(x + 1), (lam / 2 * ((|y t| + |y' t|) ^ 2 * m t) + 1 / (2 * lam) * (m t)⁻¹) :=
      intervalIntegral.integral_mono_on hx1 (hIy.add hIy') (hIA.add hIB) (fun t _ => by
        have hmt := hm0 t
        obtain ⟨φ, hφ⟩ : ∃ φ, φ = |y t| + |y' t| := ⟨_, rfl⟩
        rw [← hφ]
        have key : 0 ≤ (lam * φ * m t - 1) ^ 2 / (2 * lam * m t) := by positivity
        have e : (lam * φ * m t - 1) ^ 2 / (2 * lam * m t) =
            lam / 2 * (φ ^ 2 * m t) + 1 / (2 * lam) * (m t)⁻¹ - φ := by
          field_simp; ring
        linarith)
    rw [intervalIntegral.integral_add hIA hIB, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have h2 : lam / 2 * ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤ lam / 2 * (2 * (N1 + N2)) :=
      mul_le_mul_of_nonneg_left hφ2 (by positivity)
    have h3 : 1 / (2 * lam) * ∫ t in x..(x + 1), (m t)⁻¹ ≤ 1 / (2 * lam) * E :=
      mul_le_mul_of_nonneg_left hminv (by positivity)
    have h4 : 1 / (2 * lam) * E = E / (2 * lam) := by ring
    linarith
  have hT : N1 + N2 ≤ (√N1 + √N2) ^ 2 := by
    have := Real.sq_sqrt hN10
    have := Real.sq_sqrt hN20
    nlinarith [mul_nonneg (Real.sqrt_nonneg N1) (Real.sqrt_nonneg N2)]
  have hfinal := le_of_forall_lambda (add_nonneg (Real.sqrt_nonneg N1) (Real.sqrt_nonneg N2)) hT hEpos hlam
  have hsqrtE : √E = Real.exp (a * (x + 1) ^ 2 / 4) := by
    rw [hE, sqrt_exp_eq]; congr 1; ring
  rw [hsqrtE] at hfinal
  exact hfinal

end ThermoBlowup
