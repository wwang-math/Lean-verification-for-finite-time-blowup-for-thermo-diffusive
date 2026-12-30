import ThermoBlowup.ThermoDuhamel
import ThermoBlowup.HeatSemigroup

/-!
# Corollary `evo:terminal`: the heat-kernel part

The parts of the proof of Corollary `evo:terminal` which only use the physical system
`F_τ = νF_XX - Fg(T)`, `T_τ = T_XX + Fg(T)`:

* `ker_far_le`: `G_t(z) ≤ η⁻¹e^{-η²/(8h)}` for `0 < t ≤ h`, `|z| ≥ η`;
* `fuel_cut_budget`: testing the fuel equation with a cutoff which is `1` on `|Y| ≤ R₁` and `0`
  beyond `2R₁`: `∫_a^t∫χ Fg(T) ≤ F_*(4R₁ + C₂(t - a)/R₁)`;
* `source_near_far`: at `|X| ≥ r` the heat convolution of the source is at most the supremum of the
  source over `|Y| ≥ r/2` plus `(2/r)e^{-r²/(32h)}` times the tested source;
* `source_chart_bound`: the time integral of this inequality along a clock `τ(s)`;
* `heat_avg_freeze`: the heat average at a short lag of a function close to `V` near `X`;
* `exists_limit_of_duhamel`: existence of the terminal limit.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.Terminal

/-! ### The kernel away from the origin -/

lemma le_pi_mul_exp (v : ℝ) : v ≤ π * Real.exp v := by
  have h1 : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have h2 : Real.exp v ≤ π * Real.exp v :=
    le_mul_of_one_le_left (Real.exp_pos v).le (by linarith [Real.two_le_pi])
  linarith

/-- For `0 < t ≤ h` and `|z| ≥ η > 0`: `G_t(z) ≤ η⁻¹e^{-η²/(8h)}`. -/
lemma ker_far_le {t h η z : ℝ} (ht : 0 < t) (hth : t ≤ h) (hη : 0 < η) (hz : η ≤ |z|) :
    heatKernel t z ≤ 1 / η * Real.exp (-(η ^ 2 / (8 * h))) := by
  have hh : 0 < h := lt_of_lt_of_le ht hth
  have hs := sqrt_four_pi_pos ht
  -- `η ≤ √(4πt) e^{η²/(8t)}`
  have h1 : η ≤ √(4 * π * t) * Real.exp (η ^ 2 / (8 * t)) := by
    have h2 : η ^ 2 ≤ (√(4 * π * t) * Real.exp (η ^ 2 / (8 * t))) ^ 2 := by
      rw [mul_pow, sq_sqrt_four_pi ht, ← Real.exp_nat_mul]
      have h3 := le_pi_mul_exp (η ^ 2 / (4 * t))
      have h4 : ((2 : ℕ) : ℝ) * (η ^ 2 / (8 * t)) = η ^ 2 / (4 * t) := by
        push_cast; field_simp; ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * t)
      have h6 : 4 * t * (η ^ 2 / (4 * t)) = η ^ 2 := by field_simp
      rw [h6] at h5
      calc η ^ 2 ≤ 4 * t * (π * Real.exp (η ^ 2 / (4 * t))) := h5
        _ = 4 * π * t * Real.exp (η ^ 2 / (4 * t)) := by ring
    exact le_of_sq_le_sq h2 (by positivity)
  have h2 : (√(4 * π * t))⁻¹ ≤ 1 / η * Real.exp (η ^ 2 / (8 * t)) := by
    rw [inv_eq_one_div, div_le_iff₀ hs]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / η)
    have h3 : 1 / η * η = 1 := by field_simp
    rw [h3] at this
    linarith
  have h3 : Real.exp (-z ^ 2 / (4 * t)) ≤ Real.exp (-(η ^ 2 / (8 * t))) *
      Real.exp (-(η ^ 2 / (8 * h))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hz2 : η ^ 2 ≤ z ^ 2 := by
      have := pow_le_pow_left₀ hη.le hz 2
      rwa [sq_abs] at this
    have h4 : η ^ 2 / (4 * t) ≤ z ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_right hz2 (by positivity)
    have h5 : η ^ 2 / (8 * h) ≤ η ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) (by linarith)
    have h6 : η ^ 2 / (4 * t) = η ^ 2 / (8 * t) + η ^ 2 / (8 * t) := by field_simp; ring
    have h7 : -z ^ 2 / (4 * t) = -(z ^ 2 / (4 * t)) := by ring
    linarith
  calc heatKernel t z = (√(4 * π * t))⁻¹ * Real.exp (-z ^ 2 / (4 * t)) := rfl
    _ ≤ (1 / η * Real.exp (η ^ 2 / (8 * t))) * (Real.exp (-(η ^ 2 / (8 * t))) *
        Real.exp (-(η ^ 2 / (8 * h)))) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
    _ = 1 / η * (Real.exp (η ^ 2 / (8 * t)) * Real.exp (-(η ^ 2 / (8 * t)))) *
        Real.exp (-(η ^ 2 / (8 * h))) := by ring
    _ = 1 / η * Real.exp (-(η ^ 2 / (8 * h))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-! ### Testing the fuel equation with a cutoff -/

section Cut

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- `∫χ_R(y)u(s, y)dy`. -/
noncomputable def cutInt (R : ℝ) (u : ℝ → ℝ → ℝ) (s : ℝ) : ℝ := ∫ y, cutoffR R y * u s y

lemma cutoffR_cont (R : ℝ) : Continuous (cutoffR R) := (cutoffR_contDiff R 0).continuous

lemma integrable_cutoffR {R : ℝ} (hR : 0 < R) : Integrable (cutoffR R) :=
  (cutoffR_cont R).integrable_of_hasCompactSupport (cutoffR_hasCompactSupport hR)

lemma integral_cutoffR_le {R : ℝ} (hR : 0 < R) : ∫ y, cutoffR R y ≤ 4 * R := by
  have h1 : ∫ y, cutoffR R y = ∫ y in Icc (-(2 * R)) (2 * R), cutoffR R y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply cutoffR_eq_zero hR
    by_contra h
    push Not at h
    exact hy (abs_le.mp h.le)
  rw [h1]
  have h2 : ∫ y in Icc (-(2 * R)) (2 * R), cutoffR R y ≤ ∫ _ in Icc (-(2 * R)) (2 * R), (1 : ℝ) :=
    setIntegral_mono_on (integrable_cutoffR hR).integrableOn
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
      fun y _ => cutoffR_le_one R y
  refine h2.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Continuity in time of the tested function. -/
lemma cutInt_continuousOn {R M : ℝ} {u : ℝ → ℝ → ℝ} {S : Set ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψz : ∀ y, 2 * R < |y| → ψ y = 0)
    (hu : ContinuousOn (Function.uncurry u) (S ×ˢ univ)) (hM : ∀ s ∈ S, ∀ y, |u s y| ≤ M) :
    ContinuousOn (fun s => ∫ y, ψ y * u s y) S := by
  have hψi : Integrable ψ := integrable_of_continuous_of_vanish hψ hψz
  refine continuousOn_of_dominated (bound := fun y => M * |ψ y|) ?_ ?_ ?_ ?_
  · intro s hs
    exact (hψ.mul (DuhamelHyp.slice hu hs)).aestronglyMeasurable
  · intro s hs
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM s hs y) (abs_nonneg _)
  · exact hψi.abs.const_mul M
  · refine Eventually.of_forall fun y => ?_
    exact continuousOn_const.mul (DuhamelHyp.timeSlice hu y)

set_option maxHeartbeats 1000000 in
/-- Differentiation under the integral sign for the tested fuel. -/
lemma cutInt_hasDerivAt (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) {R s : ℝ} (hR : 0 < R)
    (hs : s ∈ Ioo 0 τmax) :
    HasDerivAt (fun r => ∫ y, cutoffR R y * F r y) (∫ y, cutoffR R y * dTime F s y) s := by
  set a := s / 2 with ha
  set b := (s + τmax) / 2 with hb
  have has : a < s := by rw [ha]; linarith [hs.1]
  have hsb : s < b := by rw [hb]; linarith [hs.2]
  have ha0 : 0 < a := by rw [ha]; linarith [hs.1]
  have hbt : b < τmax := by rw [hb]; linarith [hs.2]
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc a b ×ˢ Icc (-(2 * R)) (2 * R) := ⟨_, rfl⟩
  have hKc : IsCompact K := by rw [hK]; exact isCompact_Icc.prod isCompact_Icc
  have hKsub : ∀ p ∈ K, p.1 ∈ Ioo 0 τmax := fun p hp => by
    rw [hK] at hp
    exact ⟨lt_of_lt_of_le ha0 hp.1.1, lt_of_le_of_lt hp.1.2 hbt⟩
  have hF'c : ContinuousOn (fun p : ℝ × ℝ => cutoffR R p.2 * dTime F p.1 p.2) K := by
    have hχ : Continuous (fun p : ℝ × ℝ => cutoffR R p.2) := (cutoffR_cont R).comp continuous_snd
    have hut : ContinuousOn (fun p : ℝ × ℝ => dTime F p.1 p.2) K :=
      hsol.contDeriv_F.1.mono fun p hp => ⟨hKsub p hp, mem_univ _⟩
    exact hχ.continuousOn.mul hut
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF'c
  set C' := max C 0 with hC'
  have hR2 : 0 < 2 * R := by positivity
  have hbound_int : Integrable (fun y => C' * cutoffR (2 * R) y) :=
    (integrable_cutoffR hR2).const_mul C'
  have hbnd : ∀ y, ∀ r ∈ Ioo a b, ‖cutoffR R y * dTime F r y‖ ≤ C' * cutoffR (2 * R) y := by
    intro y r hr
    by_cases hy : |y| ≤ 2 * R
    · have h1 := hC (r, y) (by rw [hK]; exact ⟨Ioo_subset_Icc_self hr, abs_le.mp hy⟩)
      rw [cutoffR_eq_one hR2 hy, mul_one]
      exact le_trans h1 (le_max_left _ _)
    · have : cutoffR R y = 0 := cutoffR_eq_zero hR (lt_of_not_ge hy).le
      rw [this, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right _ _) (cutoffR_nonneg _ _)
  have hdiff : ∀ y, ∀ r ∈ Ioo a b,
      HasDerivAt (fun r => cutoffR R y * F r y) (cutoffR R y * dTime F r y) r := by
    intro y r hr
    have hr1 : r ∈ Ioo 0 τmax := ⟨lt_trans ha0 hr.1, lt_trans hr.2 hbt⟩
    exact ((hsol.diffTime_F r hr1 y).hasDerivAt).const_mul (cutoffR R y)
  have hcontF : ∀ r ∈ Ico 0 τmax, Continuous fun y => cutoffR R y * F r y := fun r hr =>
    (cutoffR_cont R).mul (DuhamelHyp.slice hsol.cont_F hr)
  have hmeas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (fun y => cutoffR R y * F r y) volume := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hcontF r (Ioo_subset_Ico_self hr)).aestronglyMeasurable
  have hint : Integrable fun y => cutoffR R y * F s y := by
    refine integrable_of_continuous_of_vanish (L := 2 * R)
      (hcontF s (Ioo_subset_Ico_self hs)) fun y hy => ?_
    rw [cutoffR_eq_zero hR hy.le, zero_mul]
  have hF'meas : AEStronglyMeasurable (fun y => cutoffR R y * dTime F s y) volume :=
    ((cutoffR_cont R).mul (DuhamelHyp.slice hsol.contDeriv_F.1 hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r y => cutoffR R y * F r y) (F' := fun r y => cutoffR R y * dTime F r y)
    (x₀ := s) (bound := fun y => C' * cutoffR (2 * R) y) (Ioo_mem_nhds has hsb) hmeas hint hF'meas
    (Eventually.of_forall fun y r hr => hbnd y r hr) hbound_int
    (Eventually.of_forall fun y r hr => hdiff y r hr)).2

/-- The tested fuel equation: `d/ds∫χF = ν∫χ''F - ∫χFg(T)`. -/
lemma cutInt_deriv_eq (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hg : Continuous g)
    {R s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo 0 τmax) :
    ∫ y, cutoffR R y * dTime F s y = ν * (∫ y, deriv (deriv (cutoffR R)) y * F s y) -
      ∫ y, cutoffR R y * (F s y * g (T s y)) := by
  have hu2 := hsol.contDiffSpace_F s hs
  have hw''c : Continuous (deriv (deriv (F s))) := by
    have h : ContDiff ℝ 1 (deriv (F s)) := hu2.deriv'
    exact h.continuous_deriv le_rfl
  have hs' := Ioo_subset_Ico_self hs
  have hFc : Continuous (F s) := DuhamelHyp.slice hsol.cont_F hs'
  have hTc : Continuous (T s) := DuhamelHyp.slice hsol.cont_T hs'
  have hibp := integral_mul_deriv2_eq (φ := cutoffR R) (φ' := deriv (cutoffR R))
    (φ'' := deriv (deriv (cutoffR R))) (w := F s) (w' := deriv (F s)) (w'' := deriv (deriv (F s)))
    (L := 3 * R) (cutoffR_hasDerivAt' R) (cutoffR_hasDerivAt'' R) (cutoffR_continuous_deriv2 R)
    (fun y => ((hu2.differentiable two_ne_zero) y).hasDerivAt)
    (fun y => (hu2.differentiable_deriv_two y).hasDerivAt) hw''c
    (fun y hy => cutoffR_all_zero hR (by linarith : 2 * R < |y|))
  have I1 : Integrable fun y => ν * (cutoffR R y * deriv (deriv (F s)) y) := by
    refine (integrable_of_continuous_of_vanish (L := 2 * R)
      ((cutoffR_cont R).mul hw''c) fun y hy => ?_).const_mul ν
    show cutoffR R y * _ = 0
    rw [cutoffR_eq_zero hR hy.le, zero_mul]
  have I2 : Integrable fun y => cutoffR R y * (F s y * g (T s y)) := by
    refine integrable_of_continuous_of_vanish (L := 2 * R)
      ((cutoffR_cont R).mul (hFc.mul (hg.comp hTc))) fun y hy => ?_
    show cutoffR R y * _ = 0
    rw [cutoffR_eq_zero hR hy.le, zero_mul]
  have e : (fun y => cutoffR R y * dTime F s y) = fun y =>
      ν * (cutoffR R y * deriv (deriv (F s)) y) - cutoffR R y * (F s y * g (T s y)) := by
    funext y
    rw [hsol.pde_F s hs y]
    unfold dSpace2
    ring
  rw [e, integral_sub I1 I2, integral_const_mul, hibp]

/-- **Corollary `evo:terminal`, the localized source budget.** Testing the fuel equation against
the cutoff `χ_R` (`1` on `|Y| ≤ R`, `0` beyond `2R`, `|χ_R''| ≤ C/R²`) and using `0 ≤ F ≤ F_*`:
`∫_a^t∫χ_R F g(T) dY dτ ≤ F_*(4R + C(t - a)/R)`. -/
theorem fuel_cut_budget : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
    ∀ {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν g F₀ T₀ τmax F T → 0 ≤ ν → ν ≤ 1 → Continuous g →
      ∀ {Fs : ℝ}, (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Fs) →
      ∀ {R a t : ℝ}, 0 < R → 0 ≤ a → a ≤ t → t < τmax →
        ∫ s in a..t, (∫ y, cutoffR R y * (F s y * g (T s y))) ≤
          Fs * (4 * R + C₂ * (t - a) / R) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := cutoffR_deriv_bounds
  refine ⟨4 * C₂, by positivity, ?_⟩
  intro ν g F₀ T₀ τmax F T hsol hν0 hν1 hg Fs hF R a t hR ha hat htm
  have hsub : ∀ s ∈ Icc a t, s ∈ Ico 0 τmax := fun s hs =>
    ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 htm⟩
  have hprod : Icc a t ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono (fun s hs => hsub s hs) subset_rfl
  have hFs0 : 0 ≤ Fs := (hF a (hsub a ⟨le_rfl, hat⟩) 0).1.trans (hF a (hsub a ⟨le_rfl, hat⟩) 0).2
  have hFabs : ∀ s ∈ Icc a t, ∀ y, |F s y| ≤ Fs := fun s hs y => by
    rw [abs_of_nonneg (hF s (hsub s hs) y).1]; exact (hF s (hsub s hs) y).2
  obtain ⟨M, hM⟩ := hsol.bounded t ⟨ha.trans hat, htm⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg M
  have hSabs : ∀ s ∈ Icc a t, ∀ y, |F s y * g (T s y)| ≤ Fs * G := fun s hs y => by
    rw [abs_mul]
    exact mul_le_mul (hFabs s hs y) (hG _ (hM s ⟨ha.trans hs.1, hs.2⟩ y).2) (abs_nonneg _) hFs0
  have hSc : ContinuousOn (Function.uncurry fun s y => F s y * g (T s y)) (Icc a t ×ˢ univ) :=
    ((hsol.cont_F.mono hprod).mul (hg.comp_continuousOn (hsol.cont_T.mono hprod)))
  -- the three tested quantities are continuous on `[a, t]`
  have hm : ContinuousOn (fun s => ∫ y, cutoffR R y * F s y) (Icc a t) :=
    cutInt_continuousOn (u := F) (R := R) (cutoffR_cont R)
      (fun y hy => cutoffR_eq_zero hR hy.le) (hsol.cont_F.mono hprod) hFabs
  have hw : ContinuousOn (fun s => ∫ y, deriv (deriv (cutoffR R)) y * F s y) (Icc a t) :=
    cutInt_continuousOn (u := F) (R := R) (cutoffR_continuous_deriv2 R)
      (fun y hy => (cutoffR_all_zero hR hy).2.2) (hsol.cont_F.mono hprod) hFabs
  have hμ : ContinuousOn (fun s => ∫ y, cutoffR R y * (F s y * g (T s y))) (Icc a t) :=
    cutInt_continuousOn (u := fun s y => F s y * g (T s y)) (R := R) (cutoffR_cont R)
      (fun y hy => cutoffR_eq_zero hR hy.le) hSc hSabs
  have hwb : ∀ s ∈ Icc a t, ∫ y, deriv (deriv (cutoffR R)) y * F s y ≤ Fs * (4 * C₂ / R) := by
    intro s hs
    have h0 : ∀ y, deriv (deriv (cutoffR R)) y * F s y ≤ (Fs * (C₂ / R ^ 2)) * cutoffR (2 * R) y := by
      intro y
      by_cases hy : |y| ≤ 2 * R
      · rw [cutoffR_eq_one (by positivity) hy, mul_one]
        have h1 := (hC R hR y).2
        have h2 := hF s (hsub s hs) y
        calc _ ≤ |deriv (deriv (cutoffR R)) y| * F s y :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h2.1
          _ ≤ C₂ / R ^ 2 * Fs := mul_le_mul h1 h2.2 h2.1 (by positivity)
          _ = _ := by ring
      · rw [(cutoffR_all_zero hR (lt_of_not_ge hy)).2.2, zero_mul]
        exact mul_nonneg (by positivity) (cutoffR_nonneg _ _)
    have hi1 : Integrable fun y => deriv (deriv (cutoffR R)) y * F s y := by
      refine integrable_of_continuous_of_vanish (L := 2 * R)
        ((cutoffR_continuous_deriv2 R).mul (DuhamelHyp.slice hsol.cont_F (hsub s hs)))
        fun y hy => ?_
      show deriv (deriv (cutoffR R)) y * F s y = 0
      rw [(cutoffR_all_zero hR hy).2.2, zero_mul]
    have h5 : ∫ y, deriv (deriv (cutoffR R)) y * F s y =
        ∫ y in Icc (-(2 * R)) (2 * R), deriv (deriv (cutoffR R)) y * F s y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hy' : 2 * R < |y| := by
        by_contra h
        push Not at h
        exact hy (abs_le.mp h)
      rw [(cutoffR_all_zero hR hy').2.2, zero_mul]
    rw [h5]
    have h6 : ∫ y in Icc (-(2 * R)) (2 * R), deriv (deriv (cutoffR R)) y * F s y ≤
        ∫ _ in Icc (-(2 * R)) (2 * R), Fs * (C₂ / R ^ 2) := by
      refine setIntegral_mono_on hi1.integrableOn
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc fun y hy => ?_
      have h7 := h0 y
      rwa [cutoffR_eq_one (by positivity) (abs_le.mpr hy), mul_one] at h7
    refine h6.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hm
    (f' := fun s => ν * (∫ y, deriv (deriv (cutoffR R)) y * F s y) -
      ∫ y, cutoffR R y * (F s y * g (T s y)))
    (fun s hs => by
      have hs' : s ∈ Ioo 0 τmax := ⟨lt_of_le_of_lt ha hs.1, lt_trans hs.2 htm⟩
      rw [← cutInt_deriv_eq hsol hg hR hs']
      exact cutInt_hasDerivAt hsol hR hs')
    (((continuousOn_const.mul hw).sub hμ).intervalIntegrable_of_Icc hat)
  have hνw : IntervalIntegrable (fun s => ν * ∫ y, deriv (deriv (cutoffR R)) y * F s y) volume a t :=
    (continuousOn_const.mul hw).intervalIntegrable_of_Icc hat
  rw [intervalIntegral.integral_sub hνw (hμ.intervalIntegrable_of_Icc hat)] at hftc
  have h1 : ∫ s in a..t, ν * (∫ y, deriv (deriv (cutoffR R)) y * F s y) ≤
      ∫ _ in a..t, Fs * (4 * C₂ / R) := by
    refine intervalIntegral.integral_mono_on hat hνw intervalIntegrable_const
      fun s hs => ?_
    have h2 := mul_le_mul_of_nonneg_left (hwb s hs) hν0
    have h3 : ν * (Fs * (4 * C₂ / R)) ≤ 1 * (Fs * (4 * C₂ / R)) :=
      mul_le_mul_of_nonneg_right hν1 (by positivity)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hma : ∫ y, cutoffR R y * F a y ≤ Fs * (4 * R) := by
    have ha' := hsub a ⟨le_rfl, hat⟩
    have h2 : ∫ y, cutoffR R y * F a y ≤ ∫ y, Fs * cutoffR R y := by
      refine integral_mono ?_ ((integrable_cutoffR hR).const_mul Fs) fun y => ?_
      · refine integrable_of_continuous_of_vanish (L := 2 * R)
          ((cutoffR_cont R).mul (DuhamelHyp.slice hsol.cont_F ha')) fun y hy => ?_
        show cutoffR R y * _ = 0
        rw [cutoffR_eq_zero hR hy.le, zero_mul]
      · show cutoffR R y * F a y ≤ Fs * cutoffR R y
        rw [mul_comm Fs]
        exact mul_le_mul_of_nonneg_left (hF a ha' y).2 (cutoffR_nonneg _ _)
    rw [integral_const_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (integral_cutoffR_le hR) hFs0)
  have hmt : 0 ≤ ∫ y, cutoffR R y * F t y :=
    integral_nonneg fun y => mul_nonneg (cutoffR_nonneg _ _) (hF t (hsub t ⟨hat, le_rfl⟩) y).1
  have h4 : (t - a) * (Fs * (4 * C₂ / R)) = Fs * (4 * C₂ * (t - a) / R) := by ring
  rw [h4] at h1
  rw [mul_add]
  linarith

end Cut

/-! ### Near and far source -/

/-- The factor `(2/r)e^{-r²/(32h)}` of the far source. -/
noncomputable def farK (r h : ℝ) : ℝ := 1 / (r / 2) * Real.exp (-((r / 2) ^ 2 / (8 * h)))

lemma farK_nonneg {r : ℝ} (hr : 0 < r) (h : ℝ) : 0 ≤ farK r h := by unfold farK; positivity

/-- **Near and far source.** Let `S ≥ 0` be a bounded continuous source with `S(Y) ≤ n` for
`|Y| ≥ r/2`, and `|X| ≥ r`, `0 < t ≤ h`. Then
`∫G_t(X - Y)S(Y)dY ≤ n + (2/r)e^{-r²/(32h)}∫χ_{r/2}S`. -/
lemma source_near_far {S : ℝ → ℝ} (hSc : Continuous S) (hS0 : ∀ Y, 0 ≤ S Y) {M : ℝ}
    (hSM : ∀ Y, S Y ≤ M) {r X t h n : ℝ} (hr : 0 < r) (hX : r ≤ |X|) (ht : 0 < t) (hth : t ≤ h)
    (hn : ∀ Y, r / 2 ≤ |Y| → S Y ≤ n) :
    ∫ Y, heatKernel t (X - Y) * S Y ≤ n + farK r h * ∫ Y, cutoffR (r / 2) Y * S Y := by
  have hr2 : 0 < r / 2 := by positivity
  have hn0 : 0 ≤ n := (hS0 |X|).trans (hn |X| (by rw [abs_abs]; linarith))
  have hi1 : Integrable fun Y => heatKernel t (X - Y) * S Y :=
    integrable_heatConv ht hSc.aestronglyMeasurable
      (fun Y => by rw [abs_of_nonneg (hS0 Y)]; exact hSM Y) X
  have hi2 : Integrable fun Y => heatKernel t (X - Y) * n :=
    (integrable_heatKernel_sub ht X).mul_const n
  have hi3 : Integrable fun Y => farK r h * (cutoffR (r / 2) Y * S Y) := by
    refine (integrable_of_continuous_of_vanish (L := 2 * (r / 2))
      ((cutoffR_cont (r / 2)).mul hSc) fun y hy => ?_).const_mul _
    show cutoffR (r / 2) y * _ = 0
    rw [cutoffR_eq_zero hr2 hy.le, zero_mul]
  have hpt : ∀ Y, heatKernel t (X - Y) * S Y ≤
      heatKernel t (X - Y) * n + farK r h * (cutoffR (r / 2) Y * S Y) := by
    intro Y
    have hK := heatKernel_nonneg t (X - Y)
    have hfar : 0 ≤ farK r h * (cutoffR (r / 2) Y * S Y) :=
      mul_nonneg (farK_nonneg hr h) (mul_nonneg (cutoffR_nonneg _ _) (hS0 Y))
    rcases le_or_gt (r / 2) |Y| with hY | hY
    · have := mul_le_mul_of_nonneg_left (hn Y hY) hK
      linarith
    · have h1 : r / 2 ≤ |X - Y| := by
        have := abs_sub_abs_le_abs_sub X Y
        linarith
      have h2 := ker_far_le ht hth hr2 h1
      rw [cutoffR_eq_one hr2 hY.le, one_mul]
      have h3 := mul_le_mul_of_nonneg_right h2 (hS0 Y)
      have h4 := mul_nonneg hK hn0
      unfold farK
      linarith
  have hle := integral_mono hi1 (hi2.add hi3) hpt
  have e : ∫ Y, ((fun Y => heatKernel t (X - Y) * n) +
      fun Y => farK r h * (cutoffR (r / 2) Y * S Y)) Y =
      n + farK r h * ∫ Y, cutoffR (r / 2) Y * S Y := by
    rw [integral_add' hi2 hi3, integral_mul_const, integral_const_mul, integral_heatKernel_sub ht X,
      one_mul]
  rw [e] at hle
  exact hle

/-! ### The heat average at a short lag -/

/-- **The heat average at a short lag.** If `|u(Y) - V| ≤ ω + L|Y - X|` for `|Y - X| < η` and
`|u - V| ≤ M` everywhere, then
`|G_h * u(X) - V| ≤ ω + 2L√h + 2Me^{-η²/(8h)}`. -/
lemma heat_avg_freeze {h η ω L M V X : ℝ} (hh : 0 < h) (hη : 0 < η) (hω : 0 ≤ ω) (hL : 0 ≤ L)
    (hM : 0 ≤ M) {u : ℝ → ℝ} (hu : Continuous u)
    (h1 : ∀ Y, |Y - X| < η → |u Y - V| ≤ ω + L * |Y - X|) (h2 : ∀ Y, |u Y - V| ≤ M) :
    |(∫ Y, heatKernel h (X - Y) * u Y) - V| ≤
      ω + 2 * L * √h + 2 * M * Real.exp (-(η ^ 2 / (8 * h))) := by
  have hub : ∀ Y, |u Y| ≤ M + |V| := fun Y => by
    have := h2 Y
    have h3 := abs_sub_abs_le_abs_sub (u Y) V
    linarith
  have hi1 : Integrable fun Y => heatKernel h (X - Y) * u Y :=
    integrable_heatConv hh hu.aestronglyMeasurable hub X
  have hi2 : Integrable fun Y => heatKernel h (X - Y) * V :=
    (integrable_heatKernel_sub hh X).mul_const V
  have e1 : (∫ Y, heatKernel h (X - Y) * u Y) - V = ∫ Y, heatKernel h (X - Y) * (u Y - V) := by
    have : (fun Y => heatKernel h (X - Y) * (u Y - V)) = fun Y =>
        heatKernel h (X - Y) * u Y - heatKernel h (X - Y) * V := by funext Y; ring
    rw [this, integral_sub hi1 hi2, integral_mul_const, integral_heatKernel_sub hh X, one_mul]
  rw [e1]
  -- the three majorants
  have hj1 : Integrable fun Y => heatKernel h (X - Y) * ω :=
    (integrable_heatKernel_sub hh X).mul_const ω
  have hj2 : Integrable fun Y => (L * (2 * h)) * (|X - Y| / (2 * h) * heatKernel h (X - Y)) :=
    ((integrable_abs_heatKernel_x hh).comp_sub_left X).const_mul _
  have hj3 : Integrable fun Y => M * gaussBound h η (X - Y) :=
    ((integrable_gaussBound hh η).comp_sub_left X).const_mul M
  have hpt : ∀ Y, ‖heatKernel h (X - Y) * (u Y - V)‖ ≤ heatKernel h (X - Y) * ω +
      (L * (2 * h)) * (|X - Y| / (2 * h) * heatKernel h (X - Y)) + M * gaussBound h η (X - Y) := by
    intro Y
    have hK := heatKernel_nonneg h (X - Y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    have h4 : (L * (2 * h)) * (|X - Y| / (2 * h) * heatKernel h (X - Y)) =
        heatKernel h (X - Y) * (L * |X - Y|) := by field_simp
    rw [h4]
    rcases lt_or_ge |Y - X| η with hY | hY
    · have h5 := mul_le_mul_of_nonneg_left (h1 Y hY) hK
      rw [abs_sub_comm Y X] at h5
      have h6 : 0 ≤ M * gaussBound h η (X - Y) := mul_nonneg hM (gaussBound_nonneg _ _ _)
      linarith
    · rw [abs_sub_comm] at hY
      have h5 := heatKernel_le_gaussBound hh hη.le hY
      have h6 := mul_le_mul h5 (h2 Y) (abs_nonneg _) (gaussBound_nonneg _ _ _)
      have h7 : 0 ≤ heatKernel h (X - Y) * ω := mul_nonneg hK hω
      have h8 : 0 ≤ heatKernel h (X - Y) * (L * |X - Y|) := by positivity
      linarith
  have h3 := norm_integral_le_of_norm_le ((hj1.add hj2).add hj3) (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at h3
  refine h3.trans ?_
  have hj12 : Integrable ((fun Y => heatKernel h (X - Y) * ω) + fun Y =>
      (L * (2 * h)) * (|X - Y| / (2 * h) * heatKernel h (X - Y))) := hj1.add hj2
  rw [integral_add' hj12 hj3, integral_add' hj1 hj2, integral_mul_const, integral_const_mul,
    integral_const_mul, integral_heatKernel_sub hh X, one_mul]
  have e2 : ∫ Y, |X - Y| / (2 * h) * heatKernel h (X - Y) = 1 / √(π * h) := by
    have h5 := integral_sub_left_eq_self (fun z => |z| / (2 * h) * heatKernel h z) volume X
    rw [h5]; exact integral_abs_heatKernel_x hh
  have e3 : ∫ Y, gaussBound h η (X - Y) = √2 * Real.exp (-η ^ 2 / (8 * h)) := by
    have h5 := integral_sub_left_eq_self (fun z => gaussBound h η z) volume X
    rw [h5]; exact integral_gaussBound hh η
  rw [e2, e3]
  have h5 : L * (2 * h) * (1 / √(π * h)) ≤ 2 * L * √h := by
    have h6 : √h ≤ √(π * h) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have h7 : 0 < √h := Real.sqrt_pos.mpr hh
    have h8 : h / √(π * h) ≤ √h := by
      rw [div_le_iff₀ (lt_of_lt_of_le h7 h6)]
      calc h = √h * √h := (Real.mul_self_sqrt hh.le).symm
        _ ≤ √h * √(π * h) := mul_le_mul_of_nonneg_left h6 h7.le
    calc L * (2 * h) * (1 / √(π * h)) = 2 * L * (h / √(π * h)) := by ring
      _ ≤ 2 * L * √h := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h6 : M * (√2 * Real.exp (-η ^ 2 / (8 * h))) ≤ 2 * M * Real.exp (-(η ^ 2 / (8 * h))) := by
    have h7 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h8 : -η ^ 2 / (8 * h) = -(η ^ 2 / (8 * h)) := by ring
    rw [h8]
    have h9 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(η ^ 2 / (8 * h)))).le
    calc M * (√2 * Real.exp (-(η ^ 2 / (8 * h)))) ≤ M * (2 * Real.exp (-(η ^ 2 / (8 * h)))) :=
          mul_le_mul_of_nonneg_left h9 hM
      _ = _ := by ring
  linarith

/-! ### The Duhamel source along a clock -/

section Clock

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- The heat convolution of the source `Fg(T)`: continuity and boundedness on `(a, t)`. -/
lemma srcConv_cont (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hg : Continuous g) {a t X : ℝ}
    (ha : 0 ≤ a) (hat : a < t) (htm : t < τmax) :
    ContinuousOn (fun s => ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y))) (Ioo a t) ∧
    ∃ C, ∀ s ∈ Ioo a t, |∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y))| ≤ C := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_T hg ha hat htm
  have h1 := source_continuousOn H (t := t - a) (x := X) le_rfl
  constructor
  · have h2 : ContinuousOn (fun s : ℝ => s - a) (Ioo a t) := by fun_prop
    have h3 := h1.comp h2 fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine h3.congr fun s _ => ?_
    simp only [Function.comp_apply, one_mul, add_sub_cancel]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only
    rw [show t - a - (s - a) = t - s by ring]
  · refine ⟨Mf, fun s hs => ?_⟩
    have h2 := source_bound H (t := t - a) (x := X) (s := s - a) le_rfl
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [one_mul, add_sub_cancel] at h2
    rw [show t - a - (s - a) = t - s by ring] at h2
    exact h2

set_option maxHeartbeats 1000000 in
/-- **The Duhamel source along the clock.** Let `τ` be a clock on `[s₁, s₂]` (`τ_s = Λ(s)`), let
the source satisfy `Λ(s)·S(τ(s), Y) ≤ -E'(s)` for `|Y| ≥ r/2`, and let `|X| ≥ r`,
`τ(s₂) - τ(s₁) ≤ h`. Then the source part of the Duhamel formula on `[τ(s₁), τ(s₂)]` at `X` is at
most `E(s₁) - E(s₂) + (2/r)e^{-r²/(32h)}·m`, where `m` bounds the localized source budget. -/
theorem source_chart_bound (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hg : Continuous g)
    (hS0 : ∀ τ ∈ Ico 0 τmax, ∀ Y, 0 ≤ F τ Y * g (T τ Y)) {τc Λ E E' N : ℝ → ℝ} {s₁ s₂ X r h m : ℝ}
    (h12 : s₁ < s₂) (hτc : ContinuousOn τc (Icc s₁ s₂))
    (hτd : ∀ s ∈ Ioo s₁ s₂, HasDerivAt τc (Λ s) s) (hΛ : ∀ s ∈ Ioo s₁ s₂, 0 < Λ s)
    (hEc : ContinuousOn E (Icc s₁ s₂)) (hEd : ∀ s ∈ Ioo s₁ s₂, HasDerivAt E (E' s) s)
    (hN : ∀ s ∈ Ioo s₁ s₂, ∀ Y, r / 2 ≤ |Y| → F (τc s) Y * g (T (τc s) Y) ≤ N s)
    (hNE : ∀ s ∈ Ioo s₁ s₂, N s * Λ s ≤ -E' s)
    (hτ0 : 0 ≤ τc s₁) (hτm : τc s₂ < τmax) (hr : 0 < r) (hX : r ≤ |X|)
    (hh : τc s₂ - τc s₁ ≤ h)
    (hm : ∫ s in (τc s₁)..(τc s₂), (∫ Y, cutoffR (r / 2) Y * (F s Y * g (T s Y))) ≤ m) :
    ∫ s in (τc s₁)..(τc s₂), (∫ Y, heatKernel (τc s₂ - s) (X - Y) * (F s Y * g (T s Y))) ≤
      E s₁ - E s₂ + farK r h * m := by
  -- the clock is strictly increasing
  have hmono : StrictMonoOn τc (Icc s₁ s₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hτc fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hτd s hs).deriv]; exact hΛ s hs
  have hl : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h12.le⟩
  have hrr : s₂ ∈ Icc s₁ s₂ := ⟨h12.le, le_rfl⟩
  set a := τc s₁ with hadef
  set t := τc s₂ with htdef
  have hat : a < t := hmono hl hrr h12
  have hin : ∀ s ∈ Ioo s₁ s₂, τc s ∈ Ioo a t := fun s hs =>
    ⟨hmono hl (Ioo_subset_Icc_self hs) hs.1, hmono (Ioo_subset_Icc_self hs) hrr hs.2⟩
  have hin' : ∀ s ∈ Icc s₁ s₂, τc s ∈ Icc a t := fun s hs =>
    ⟨hmono.monotoneOn hl hs hs.1, hmono.monotoneOn hs hrr hs.2⟩
  have hsub : ∀ s ∈ Icc a t, s ∈ Ico 0 τmax := fun s hs =>
    ⟨hτ0.trans hs.1, lt_of_le_of_lt hs.2 hτm⟩
  -- the source and its bounds
  have hprod : Icc a t ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono (fun s hs => hsub s hs) subset_rfl
  obtain ⟨M, hM⟩ := hsol.bounded t ⟨hτ0.trans hat.le, hτm⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg M
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ⟨hτ0.trans hat.le, le_rfl⟩ 0).1
  have hSabs : ∀ s ∈ Icc a t, ∀ y, |F s y * g (T s y)| ≤ M * G := fun s hs y => by
    have hb := hM s ⟨hτ0.trans hs.1, hs.2⟩ y
    rw [abs_mul]
    exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  have hSc : ContinuousOn (Function.uncurry fun s y => F s y * g (T s y)) (Icc a t ×ˢ univ) :=
    ((hsol.cont_F.mono hprod).mul (hg.comp_continuousOn (hsol.cont_T.mono hprod)))
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ, μ = fun s => ∫ Y, cutoffR (r / 2) Y * (F s Y * g (T s Y)) :=
    ⟨_, rfl⟩
  have hμc : ContinuousOn μ (Icc a t) := by
    rw [hμ]
    exact cutInt_continuousOn (u := fun s y => F s y * g (T s y)) (R := r / 2) (cutoffR_cont _)
      (fun y hy => cutoffR_eq_zero hr2 hy.le) hSc hSabs
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s =>
      ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y)) := ⟨_, rfl⟩
  obtain ⟨hφc, Cφ, hCφ⟩ := srcConv_cont (X := X) hsol hg hτ0 hat hτm
  rw [← hφ] at hφc
  have hφb : ∀ s ∈ Ioo a t, |φ s| ≤ Cφ := by rw [hφ]; exact hCφ
  obtain ⟨Cμ, hCμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμc
  have hφi : IntervalIntegrable φ volume a t :=
    intervalIntegrable_of_continuousOn_Ioo hat.le hφc hφb
  have hμi : IntervalIntegrable μ volume a t := hμc.intervalIntegrable_of_Icc hat.le
  -- the difference and its primitive
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => φ s - farK r h * μ s := ⟨_, rfl⟩
  have hψi : IntervalIntegrable ψ volume a t := by
    rw [hψ]; exact hφi.sub (hμi.const_mul _)
  have hψc : ContinuousOn ψ (Ioo a t) := by
    rw [hψ]
    exact hφc.sub (continuousOn_const.mul (hμc.mono Ioo_subset_Icc_self))
  have hψle : ∀ s ∈ Ioo s₁ s₂, ψ (τc s) ≤ N s := by
    intro s hs
    have hs' := hin s hs
    have hs'' := Ioo_subset_Icc_self hs'
    have h1 := source_near_far (S := fun Y => F (τc s) Y * g (T (τc s) Y)) (M := M * G)
      (DuhamelHyp.slice hSc hs'') (hS0 _ (hsub _ hs''))
      (fun Y => (le_abs_self _).trans (hSabs _ hs'' Y)) (X := X) (t := t - τc s) (h := h) hr hX
      (by linarith [hs'.2]) (by linarith [hs'.1]) (hN s hs)
    rw [hψ, hφ, hμ]
    show (∫ Y, heatKernel (t - τc s) (X - Y) * (F (τc s) Y * g (T (τc s) Y))) -
      farK r h * (∫ Y, cutoffR (r / 2) Y * (F (τc s) Y * g (T (τc s) Y))) ≤ N s
    linarith
  have hanti : AntitoneOn (fun s => (∫ x in a..(τc s), ψ x) + E s) (Icc s₁ s₂) := by
    have hprim : ContinuousOn (fun x => ∫ u in a..x, ψ u) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := ψ) (a := a)
        (b := t) (by rw [uIcc_of_le hat.le]
                     exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mp hψi)
      rwa [uIcc_of_le hat.le] at this
    have hd : ∀ s ∈ Ioo s₁ s₂, HasDerivAt (fun s => (∫ x in a..(τc s), ψ x) + E s)
        (ψ (τc s) * Λ s + E' s) s := by
      intro s hs
      have hs' := hin s hs
      have h1 : HasDerivAt (fun x => ∫ u in a..x, ψ u) (ψ (τc s)) (τc s) := by
        refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
          (hψc.continuousAt (Ioo_mem_nhds hs'.1 hs'.2))
        · exact hψi.mono_set (by
            rw [uIcc_of_le hs'.1.le, uIcc_of_le hat.le]
            exact Icc_subset_Icc le_rfl hs'.2.le)
        · exact hψc.stronglyMeasurableAtFilter isOpen_Ioo _ hs'
      exact (h1.comp s (hτd s hs)).add (hEd s hs)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((hprim.comp hτc fun s hs => hin' s hs).add hEc) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have h1 := mul_le_mul_of_nonneg_right (hψle s hs) (hΛ s hs).le
      linarith [hNE s hs]
  have h1 := hanti hl hrr h12.le
  simp only at h1
  rw [← hadef, ← htdef, intervalIntegral.integral_same, zero_add] at h1
  have h2 : ∫ x in a..t, ψ x = (∫ x in a..t, φ x) - farK r h * ∫ x in a..t, μ x := by
    rw [hψ, intervalIntegral.integral_sub hφi (hμi.const_mul _), intervalIntegral.integral_const_mul]
  rw [h2] at h1
  have h3 : farK r h * ∫ x in a..t, μ x ≤ farK r h * m := by
    apply mul_le_mul_of_nonneg_left _ (farK_nonneg hr h)
    rw [hμ]; exact hm
  have h4 : ∫ x in a..t, φ x =
      ∫ s in a..t, (∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y))) := by rw [hφ]
  rw [← h4]
  linarith

/-- **Existence of the terminal limit.** If for every `ε > 0` there is a time `a < τ_∞` after
which the source part of the Duhamel formula at `X` is at most `ε`, then `T(τ, X)` converges as
`τ ↑ τ_∞`. -/
theorem exists_limit_of_duhamel {τinf : ℝ} {T : ℝ → ℝ → ℝ} {X : ℝ}
    (hT : ∀ a ∈ Ico 0 τinf, Continuous (T a) ∧ ∃ M, ∀ Y, |T a Y| ≤ M)
    (h : ∀ ε > 0, ∃ a ∈ Ico 0 τinf, ∀ t ∈ Ioo a τinf,
      |T t X - ∫ Y, heatKernel (t - a) (X - Y) * T a Y| ≤ ε) :
    ∃ L, Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨a, ha, hat⟩ := h (ε / 6) (by positivity)
  obtain ⟨hTc, M, hTM⟩ := hT a ha
  have hd := hasDerivAt_heatSG_time (T := τinf - a) (by linarith [ha.2]) hTc.aestronglyMeasurable
    hTM X
  have hc : ContinuousAt (fun t => heatSG (t - a) (T a) X) τinf :=
    ContinuousAt.comp (g := fun σ => heatSG σ (T a) X) (f := fun t : ℝ => t - a) hd.continuousAt
      (by fun_prop)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc (ε / 6) (by positivity)
  have hmem : Ioo (max a (τinf - δ)) τinf ∈ 𝓝[<] τinf :=
    Ioo_mem_nhdsLT (max_lt ha.2 (by linarith))
  refine ⟨(fun τ => T τ X) '' Ioo (max a (τinf - δ)) τinf, image_mem_map hmem, ?_⟩
  have key : ∀ t ∈ Ioo (max a (τinf - δ)) τinf,
      |T t X - heatSG (τinf - a) (T a) X| < ε / 2 := by
    intro t ht
    have h1 := hat t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
    have h2 : dist t τinf < δ := by
      rw [Real.dist_eq, abs_lt]
      have := (le_max_right a (τinf - δ)).trans_lt ht.1
      constructor <;> linarith [ht.2]
    have h3 := hδc h2
    rw [Real.dist_eq] at h3
    have h4 : |T t X - heatSG (t - a) (T a) X| ≤ ε / 6 := h1
    have h5 := abs_sub_le (T t X) (heatSG (t - a) (T a) X) (heatSG (τinf - a) (T a) X)
    linarith
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  rw [Real.dist_eq]
  have h1 := key t ht
  have h2 := key t' ht'
  rw [abs_sub_comm] at h2
  have h3 := abs_sub_le (T t X) (heatSG (τinf - a) (T a) X) (T t' X)
  linarith

end Clock

end ThermoBlowup.Terminal
