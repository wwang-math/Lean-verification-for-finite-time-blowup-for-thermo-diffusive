/-
Copyright (c) 2026. All rights reserved.

# Joint continuity of the conjugated kernels (`greenV4:scalar`)

**The Hölder bound of the conjugated representative** (`conjRep_holder`, `conjRep_holder_form`): for
`u` in the form domain and `0 ≤ s ≤ t`, `|√m ŷ(t) - √m ŷ(s)|² ≤ (t - s)(D(u) + (a/2)‖u‖²)` (the
fundamental theorem of calculus for `w = √m ŷ` on the Hermite domain, Cauchy–Schwarz,
`∫|w'|² ≤ D(u) + (a/2)‖u‖²`, and Hermite truncation).

**The dual argument for differences** (`dual_energy_of_bound`): if `|⟨j, v⟩|² ≤ κ(D(Sv) + (a/2)‖Sv‖²)`
for all `v`, under the dual coercive bounds `D(Sv) ≤ α|⟨v, Sv⟩|`, `‖Sv‖² ≤ β|⟨v, Sv⟩|`, then `j` is in
the form domain with `D(j) ≤ κ(α² + (a/2)αβ)`.

**Joint Hölder continuity** (`kernel_joint_holder`, `kernel_continuousOn`): for column representers
`j_y` of `S` (`√m(y)(Sg)^(y) = ⟨j_y, g⟩`), applied with the Hölder bound to the difference functional,
`‖j_y - j_{y'}‖² ≤ |y - y'|C₀`, `D(j_y - j_{y'}) ≤ |y - y'|C₁` (`C₀ = αβ + (a/2)β²`,
`C₁ = α² + (a/2)αβ`), hence
`|K(x', y') - K(x, y)| ≤ (|y' - y|²M₁)^{1/4} + (|x' - x|(D(j_y) + (a/2)‖j_y‖²))^{1/2}`,
`M₁ = 4C₀(C₁ + (a/2)C₀)`, for `K(x, y) = √m(x)ĵ_y(x)`: the kernel is jointly continuous on
`[0, ∞)²`. On `greenV4:region` this applies to the fuel and thermal inverses
(`green_fuel_kernel_continuous`, `green_thermal_kernel_continuous`).
-/
import ThermoBlowup.HighDeriv

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section Holder

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma conjRepD_continuousOn (ha : 0 < a) (u : ouDomain ha) :
    ContinuousOn (conjRepD ha u) (Ici 0) := by
  have hf := mem_formDomain_of_ouDomain ha u
  have hrc : ContinuousOn (ouRep ha u) (Ici 0) := (ouRep_spec ha hf).1
  have hdc : ContinuousOn (ouRepD ha u) (Ici 0) := (ouRep_domain ha u).1
  have hec : Continuous (fun t : ℝ => ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ)) := by fun_prop
  have hlin : Continuous (fun t : ℝ => ((a * t / 2 : ℝ) : ℂ)) := by fun_prop
  exact hec.continuousOn.mul (hdc.sub (hlin.continuousOn.mul hrc))

/-- **The Hölder bound on the Hermite domain.** -/
theorem conjRep_holder (ha : 0 < a) (u : ouDomain ha) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖conjRep ha u t - conjRep ha u s‖ ^ 2 ≤
      (t - s) * (formNormSq ha (u : 𝓗) + a / 2 * ‖(u : 𝓗)‖ ^ 2) := by
  have hf := mem_formDomain_of_ouDomain ha u
  have hsub : Icc s t ⊆ Ici 0 := fun x hx => le_trans hs hx.1
  have hcont : ContinuousOn (conjRep ha u) (Icc s t) := (conjRep_continuousOn ha hf).mono hsub
  have hdc : ContinuousOn (conjRepD ha u) (Icc s t) := (conjRepD_continuousOn ha u).mono hsub
  have hFTC : conjRep ha u t - conjRep ha u s = ∫ x in s..t, conjRepD ha u x :=
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont
      (fun x hx => (hasDerivAt_conjRep ha u (lt_of_le_of_lt hs hx.1)).hasDerivWithinAt)
      (hdc.intervalIntegrable_of_Icc hst)).symm
  set I := ∫ x in Ioi 0, ‖conjRepD ha u x‖ ^ 2 with hI
  have hIb : I ≤ formNormSq ha (u : 𝓗) + a / 2 * ‖(u : 𝓗)‖ ^ 2 := integral_conjRepD_sq_le ha u
  have hint2 : IntegrableOn (fun x => ‖conjRepD ha u x‖ ^ 2) (Ioi 0) :=
    integrableOn_conjRepD_sq ha u
  -- Cauchy–Schwarz on `(s, t]`
  set μ := volume.restrict (Ioc s t) with hμ
  have hfin : IsFiniteMeasure μ := by
    rw [hμ]; exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hgm : AEStronglyMeasurable (fun x => ‖conjRepD ha u x‖) μ := by
    have : ContinuousOn (fun x => ‖conjRepD ha u x‖) (Ioc s t) :=
      (hdc.mono Ioc_subset_Icc_self).norm
    exact this.aestronglyMeasurable measurableSet_Ioc
  have hIoc : Ioc s t ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt hs hx.1
  have hg2 : MemLp (fun x => ‖conjRepD ha u x‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq hgm]
    exact hint2.mono_set hIoc
  have hf2 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun x => norm_nonneg _) hf2 hg2
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at hH
  have hvol : μ.real univ = t - s := by
    rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hst]
  rw [hvol] at hH
  have hsq : ∫ x, ‖conjRepD ha u x‖ ^ (2 : ℝ) ∂μ ≤ I := by
    simp only [Real.rpow_two]
    exact setIntegral_mono_set hint2 (ae_of_all _ fun x => by positivity)
      (Eventually.of_forall hIoc)
  have hnorm : ‖conjRep ha u t - conjRep ha u s‖ ≤ ∫ x, ‖conjRepD ha u x‖ ∂μ := by
    rw [hFTC, intervalIntegral.integral_of_le hst]
    exact norm_integral_le_integral_norm _
  have hts : 0 ≤ t - s := by linarith
  have hI0 : 0 ≤ ∫ x, ‖conjRepD ha u x‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun x => by positivity
  have hb : ‖conjRep ha u t - conjRep ha u s‖ ≤ √(t - s) * √I := by
    refine hnorm.trans (hH.trans ?_)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
  have hI00 : 0 ≤ I := integral_nonneg fun x => by positivity
  calc ‖conjRep ha u t - conjRep ha u s‖ ^ 2 ≤ (√(t - s) * √I) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (t - s) * I := by rw [mul_pow, Real.sq_sqrt hts, Real.sq_sqrt hI00]
    _ ≤ (t - s) * (formNormSq ha (u : 𝓗) + a / 2 * ‖(u : 𝓗)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hIb hts

/-- **The Hölder bound on the form domain** (by Hermite truncation). -/
theorem conjRep_holder_form (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖conjRep ha u t - conjRep ha u s‖ ^ 2 ≤ (t - s) * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := by
  have ht : 0 ≤ t := le_trans hs hst
  have hlim : ∀ r, 0 ≤ r → Tendsto (fun N => (Real.exp (-(a * r ^ 2) / 4) : ℂ) *
      ouRep ha (hTrunc ha u N) r) atTop (𝓝 (conjRep ha u r)) := by
    intro r hr
    simp_rw [ouRep_hTrunc ha u _ hr]
    exact (tendsto_partial_sum ha hu hr).const_mul _
  have hb : ∀ N, ‖(Real.exp (-(a * t ^ 2) / 4) : ℂ) * ouRep ha (hTrunc ha u N) t -
      (Real.exp (-(a * s ^ 2) / 4) : ℂ) * ouRep ha (hTrunc ha u N) s‖ ^ 2 ≤
      (t - s) * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := by
    intro N
    have h := conjRep_holder ha ⟨_, hTrunc_mem ha u N⟩ hs hst
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact add_le_add (formNormSq_hTrunc_le ha hu N)
      (mul_le_mul_of_nonneg_left (norm_hTrunc_le ha u N) (by linarith))
  have hc : Continuous fun w : ℂ => ‖w‖ ^ 2 := continuous_norm.pow 2
  exact le_of_tendsto' ((hc.tendsto _).comp ((hlim t ht).sub (hlim s hs))) hb

/-- The symmetric form of the Hölder bound. -/
lemma conjRep_holder_abs (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖conjRep ha u t - conjRep ha u s‖ ^ 2 ≤ |t - s| * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (by linarith)]; exact conjRep_holder_form ha hu hs h
  · rw [abs_of_nonpos (by linarith), norm_sub_rev, neg_sub]
    exact conjRep_holder_form ha hu ht h

end Holder

/-! ### The dual argument for differences and the joint continuity -/

section Joint

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The dual argument with a general bound**: if `|⟨j, v⟩|² ≤ κ(D(Sv) + (a/2)‖Sv‖²)` for all `v`,
then `j` is in the form domain with `D(j) ≤ κ(α² + (a/2)αβ)`. -/
theorem dual_energy_of_bound (ha : 0 < a) (S : 𝓗 →L[ℂ] 𝓗) (hS : ∀ v, S v ∈ ouDomain ha)
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ v, formNormSq ha (S v) ≤ α * ‖inner ℂ v (S v)‖)
    (hβ : ∀ v, ‖S v‖ ^ 2 ≤ β * ‖inner ℂ v (S v)‖) {j : 𝓗} {κ : ℝ} (hκ : 0 ≤ κ)
    (hj : ∀ v, ‖inner ℂ j v‖ ^ 2 ≤ κ * (formNormSq ha (S v) + a / 2 * ‖S v‖ ^ 2)) :
    j ∈ formDomain ha ∧ formNormSq ha j ≤ κ * (α ^ 2 + a / 2 * (α * β)) := by
  set c := ((hermiteBasis ha).repr j : ℕ → ℂ) with hc
  set K := κ * (α ^ 2 + a / 2 * (α * β)) with hK
  have hK0 : 0 ≤ K := by have := ha.le; positivity
  set p : ℕ → ℝ := fun n => √(2 * a * n) with hp
  have hp2 : ∀ n : ℕ, p n ^ 2 = 2 * a * n := fun n => by
    rw [hp, Real.sq_sqrt (by have := ha.le; positivity)]
  have hpart : ∀ N, ∑ n ∈ Finset.range N, 2 * a * n * ‖c n‖ ^ 2 ≤ K := by
    intro N
    set SN := ∑ n ∈ Finset.range N, 2 * a * n * ‖c n‖ ^ 2 with hSN
    have hSN0 : 0 ≤ SN := Finset.sum_nonneg fun n _ => by have := ha.le; positivity
    set v : 𝓗 := ∑ n ∈ Finset.range N, ((2 * a * n : ℂ) * c n) • hermiteBasis ha n with hv
    set w := S v with hw
    have hcn : ∀ n, inner ℂ j (hermiteBasis ha n) = conj (c n) := fun n => by
      rw [hc, HilbertBasis.repr_apply_apply, inner_conj_symm]
    have hjv : inner ℂ j v = (SN : ℂ) := by
      rw [hv, inner_sum, hSN]
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_right, hcn, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hinner : inner ℂ v w = ∑ n ∈ Finset.range N,
        conj ((2 * a * n : ℂ) * c n) * ((hermiteBasis ha).repr w : ℕ → ℂ) n := by
      rw [hv, sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_left, HilbertBasis.repr_apply_apply]
    have hle : ‖inner ℂ v w‖ ≤ ∑ n ∈ Finset.range N,
        (p n * ‖c n‖) * (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) := by
      rw [hinner]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      rw [norm_mul, Complex.norm_conj, norm_mul]
      have e : ‖(2 * a * n : ℂ)‖ = p n * p n := by
        rw [← sq, hp2, show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ha.le; positivity)]
      rw [e]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n => p n * ‖c n‖)
      (fun n => p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖)
    have hf2 : ∑ n ∈ Finset.range N, (p n * ‖c n‖) ^ 2 = SN := by
      rw [hSN]; refine Finset.sum_congr rfl fun n _ => ?_; rw [mul_pow, hp2]
    have hg2 : ∑ n ∈ Finset.range N, (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) ^ 2 ≤
        formNormSq ha w := by
      have e : ∀ n, (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) ^ 2 =
          2 * a * n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 := fun n => by rw [mul_pow, hp2]
      simp_rw [e]
      exact Summable.sum_le_tsum _ (fun n _ => by have := ha.le; positivity)
        (mem_formDomain_of_ouDomain ha ⟨w, hS v⟩)
    set X := ‖inner ℂ v w‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have hX2 : X ^ 2 ≤ SN * formNormSq ha w := by
      have h1 : X ^ 2 ≤ (∑ n ∈ Finset.range N,
          (p n * ‖c n‖) * (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖)) ^ 2 :=
        pow_le_pow_left₀ hX0 hle 2
      rw [hf2] at hcs
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hg2 hSN0))
    have hDv := hα v
    have hNv := hβ v
    rw [← hw, ← hX] at hDv hNv
    have hXb : X ≤ α * SN := by
      rcases hX0.eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have h1 : X * X ≤ (α * SN) * X := by
          have := hX2.trans (mul_le_mul_of_nonneg_left hDv hSN0)
          nlinarith only [this]
        exact le_of_mul_le_mul_right h1 hpos
    have hDw : formNormSq ha w ≤ α ^ 2 * SN := by
      have := mul_le_mul_of_nonneg_left hXb hα0
      nlinarith only [hDv, this]
    have hNw : ‖w‖ ^ 2 ≤ α * β * SN := by
      have := mul_le_mul_of_nonneg_left hXb hβ0
      nlinarith only [hNv, this]
    have h2 : SN ^ 2 ≤ K * SN := by
      have hj' := hj v
      rw [hjv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hj'
      calc SN ^ 2 ≤ κ * (formNormSq ha w + a / 2 * ‖w‖ ^ 2) := hj'
        _ ≤ κ * (α ^ 2 * SN + a / 2 * (α * β * SN)) :=
            mul_le_mul_of_nonneg_left (add_le_add hDw (mul_le_mul_of_nonneg_left hNw
              (by linarith))) hκ
        _ = K * SN := by rw [hK]; ring
    rcases hSN0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hK0
    · have h3 : SN * SN ≤ K * SN := by nlinarith only [h2]
      exact le_of_mul_le_mul_right h3 hpos
  have hnn : ∀ n : ℕ, 0 ≤ 2 * a * n * ‖c n‖ ^ 2 := fun n => by have := ha.le; positivity
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

variable (ha : 0 < a) (S : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) (hS : ∀ v, S v ∈ ouDomain ha) {α β : ℝ}
  (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα : ∀ v, formNormSq ha (S v) ≤ α * ‖inner ℂ v (S v)‖)
  (hβ : ∀ v, ‖S v‖ ^ 2 ≤ β * ‖inner ℂ v (S v)‖) (j : ℝ → (Lp ℂ 2 (ouMeasure a)))
  (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (S g) y = inner ℂ (j y) g)

include hS hα hβ hα0 hβ0 in
lemma dual_norm_bounds (g : 𝓗) :
    ‖S g‖ ≤ β * ‖g‖ ∧ formNormSq ha (S g) ≤ α * β * ‖g‖ ^ 2 := by
  have hX : ‖inner ℂ g (S g)‖ ≤ ‖g‖ * ‖S g‖ := norm_inner_le_norm _ _
  have hN : ‖S g‖ ≤ β * ‖g‖ := by
    rcases (norm_nonneg (S g)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖S g‖ * ‖S g‖ ≤ (β * ‖g‖) * ‖S g‖ := by
        have := hβ g
        nlinarith only [this, hX, hβ0]
      exact le_of_mul_le_mul_right h1 hpos
  refine ⟨hN, ?_⟩
  calc formNormSq ha (S g) ≤ α * ‖inner ℂ g (S g)‖ := hα g
    _ ≤ α * (‖g‖ * (β * ‖g‖)) :=
        mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))) hα0
    _ = α * β * ‖g‖ ^ 2 := by ring

include hS hα hβ hα0 hβ0 hj in
/-- **The differences of the column representers**: `‖j_y - j_{y'}‖² ≤ |y - y'|C₀` and
`D(j_y - j_{y'}) ≤ |y - y'|C₁`. -/
theorem column_difference {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    ‖j y - j y'‖ ^ 2 ≤ |y - y'| * (α * β + a / 2 * β ^ 2) ∧ j y - j y' ∈ formDomain ha ∧
      formNormSq ha (j y - j y') ≤ |y - y'| * (α ^ 2 + a / 2 * (α * β)) := by
  have hdiff : ∀ v, ‖inner ℂ (j y - j y') v‖ ^ 2 ≤
      |y - y'| * (formNormSq ha (S v) + a / 2 * ‖S v‖ ^ 2) := by
    intro v
    rw [inner_sub_left, ← hj y hy, ← hj y' hy']
    exact conjRep_holder_abs ha (mem_formDomain_of_ouDomain ha ⟨_, hS v⟩) hy' hy
  have hC0 : ∀ v, |y - y'| * (formNormSq ha (S v) + a / 2 * ‖S v‖ ^ 2) ≤
      |y - y'| * (α * β + a / 2 * β ^ 2) * ‖v‖ ^ 2 := by
    intro v
    obtain ⟨hN, hD⟩ := dual_norm_bounds ha S hS hα0 hβ0 hα hβ v
    have hN2 : ‖S v‖ ^ 2 ≤ β ^ 2 * ‖v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hN 2; rwa [mul_pow] at this
    have : formNormSq ha (S v) + a / 2 * ‖S v‖ ^ 2 ≤ (α * β + a / 2 * β ^ 2) * ‖v‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hN2 (by linarith : (0 : ℝ) ≤ a / 2)]
    calc |y - y'| * (formNormSq ha (S v) + a / 2 * ‖S v‖ ^ 2)
        ≤ |y - y'| * ((α * β + a / 2 * β ^ 2) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · set Δ := j y - j y' with hΔ
    have h1 := (hdiff Δ).trans (hC0 Δ)
    rw [inner_self_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    rcases (sq_nonneg ‖Δ‖).eq_or_lt with h0 | hpos
    · rw [← h0]; have := ha.le; positivity
    · have h2 : ‖Δ‖ ^ 2 * ‖Δ‖ ^ 2 ≤ (|y - y'| * (α * β + a / 2 * β ^ 2)) * ‖Δ‖ ^ 2 := by
        nlinarith only [h1]
      exact le_of_mul_le_mul_right h2 hpos
  · exact dual_energy_of_bound ha S hS hα0 hβ0 hα hβ (abs_nonneg _) hdiff

include hS hα hβ hα0 hβ0 hj in
/-- **Joint Hölder continuity of the conjugated kernel** `K(x, y) = √m(x)ĵ_y(x)`. -/
theorem kernel_joint_holder {x x' y y' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 ≤ y)
    (hy' : 0 ≤ y') :
    ‖conjRep ha (j y') x' - conjRep ha (j y) x‖ ≤
      √(√(|y' - y| ^ 2 * (4 * (α * β + a / 2 * β ^ 2) *
        ((α ^ 2 + a / 2 * (α * β)) + a / 2 * (α * β + a / 2 * β ^ 2))))) +
      √(|x' - x| * (formNormSq ha (j y) + a / 2 * ‖j y‖ ^ 2)) := by
  have hjf : ∀ y, 0 ≤ y → j y ∈ formDomain ha := fun y hy =>
    (dual_column_energy ha S hS hα0 hβ0 hα hβ hy (hj y hy)).1
  obtain ⟨hn, hΔf, hΔD⟩ := column_difference ha S hS hα0 hβ0 hα hβ j hj hy' hy
  set C₀ := α * β + a / 2 * β ^ 2 with hC₀
  set C₁ := α ^ 2 + a / 2 * (α * β) with hC₁
  have hC₀0 : 0 ≤ C₀ := by have := ha.le; positivity
  have hC₁0 : 0 ≤ C₁ := by have := ha.le; positivity
  have e1 : conjRep ha (j y') x' - conjRep ha (j y) x =
      conjRep ha (j y' - j y) x' + (conjRep ha (j y) x' - conjRep ha (j y) x) := by
    rw [conjRep_sub_of_mem ha (hjf y' hy') (hjf y hy) hΔf hx']; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the `y`-difference through the Sobolev bound
    have hP := conjRep_pow_four_le_form ha hΔf hx'
    have hb : 4 * ‖j y' - j y‖ ^ 2 * (formNormSq ha (j y' - j y) + a / 2 * ‖j y' - j y‖ ^ 2) ≤
        |y' - y| ^ 2 * (4 * C₀ * (C₁ + a / 2 * C₀)) := by
      have h1 : formNormSq ha (j y' - j y) + a / 2 * ‖j y' - j y‖ ^ 2 ≤
          |y' - y| * (C₁ + a / 2 * C₀) := by
        nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ a / 2)]
      have h0 : 0 ≤ formNormSq ha (j y' - j y) + a / 2 * ‖j y' - j y‖ ^ 2 := by
        have := formNormSq_nonneg' ha (j y' - j y); have := ha.le; positivity
      calc 4 * ‖j y' - j y‖ ^ 2 * (formNormSq ha (j y' - j y) + a / 2 * ‖j y' - j y‖ ^ 2)
          ≤ 4 * (|y' - y| * C₀) * (|y' - y| * (C₁ + a / 2 * C₀)) :=
            mul_le_mul (by linarith) h1 h0 (by positivity)
        _ = |y' - y| ^ 2 * (4 * C₀ * (C₁ + a / 2 * C₀)) := by ring
    exact le_root4 (norm_nonneg _) (by positivity) (hP.trans hb)
  · -- the `x`-difference through the Hölder bound
    have h := conjRep_holder_abs ha (hjf y hy) hx hx'
    have h0 : 0 ≤ |x' - x| * (formNormSq ha (j y) + a / 2 * ‖j y‖ ^ 2) := by
      have := formNormSq_nonneg' ha (j y); have := ha.le; positivity
    calc ‖conjRep ha (j y) x' - conjRep ha (j y) x‖ = √(‖conjRep ha (j y) x' - conjRep ha (j y) x‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(|x' - x| * (formNormSq ha (j y) + a / 2 * ‖j y‖ ^ 2)) := Real.sqrt_le_sqrt h

include hS hα hβ hα0 hβ0 hj in
/-- **The conjugated kernel is jointly continuous on `[0, ∞)²`.** -/
theorem kernel_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => conjRep ha (j p.2) p.1) (Ici 0 ×ˢ Ici 0) := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set M₁ := 4 * (α * β + a / 2 * β ^ 2) * ((α ^ 2 + a / 2 * (α * β)) +
    a / 2 * (α * β + a / 2 * β ^ 2)) with hM₁
  set M₂ := formNormSq ha (j p.2) + a / 2 * ‖j p.2‖ ^ 2 with hM₂
  have hbound : ∀ q ∈ Ici 0 ×ˢ Ici 0, ‖conjRep ha (j q.2) q.1 - conjRep ha (j p.2) p.1‖ ≤
      √(√(|q.2 - p.2| ^ 2 * M₁)) + √(|q.1 - p.1| * M₂) := fun q hq =>
    kernel_joint_holder ha S hS hα0 hβ0 hα hβ j hj hp1 hq.1 hp2 hq.2
  have hcont : Continuous fun q : ℝ × ℝ => √(√(|q.2 - p.2| ^ 2 * M₁)) + √(|q.1 - p.1| * M₂) := by
    fun_prop
  have hlim : Tendsto (fun q : ℝ × ℝ => √(√(|q.2 - p.2| ^ 2 * M₁)) + √(|q.1 - p.1| * M₂))
      (𝓝[Ici 0 ×ˢ Ici 0] p) (𝓝 0) := by
    have h := hcont.continuousAt (x := p)
    have e : √(√(|p.2 - p.2| ^ 2 * M₁)) + √(|p.1 - p.1| * M₂) = 0 := by simp
    rw [ContinuousAt, e] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ hlim
  exact eventually_nhdsWithin_of_forall hbound

end Joint

end ThermoBlowup

/-! ### Joint continuity on `greenV4:region` -/

namespace ThermoBlowup

section GreenThermalJoint

variable {a : ℝ}

/-- **The thermal kernel on `greenV4:region` is jointly continuous on `[0, ∞)²`.** -/
theorem green_thermal_kernel_continuous (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzR : 4 * a ≤ ‖z‖) :
    ∃ j : ℝ → Lp ℂ 2 (ouMeasure a), (∀ y, 0 ≤ y → ∀ g,
        conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
          inner ℂ (j y) g) ∧
      ContinuousOn (fun p : ℝ × ℝ => conjRep ha (j p.2) p.1) (Ici 0 ×ˢ Ici 0) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hmem : ∀ v, ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v ∈ ouDomain ha := by
    intro v; rw [adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ v
  have hα : ∀ v, formNormSq ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v) ≤
      2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)‖ := by
    intro v
    have := green_thermal_dual ha hz hz0 hzR v
    have h0 : 0 ≤ ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v‖ ^ 2 := by
      positivity
    linarith
  have hβ : ∀ v, ‖ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v‖ ^ 2 ≤
      4 / ‖z‖ * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)‖ := by
    intro v
    have := green_thermal_dual ha hz hz0 hzR v
    have h0 := formNormSq_nonneg' ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
    nlinarith
  have hcol := fun (y : ℝ) (hy : 0 ≤ y) => freeResolvent_kernel_col ha hz hz0 hy
  choose! j _ hjg using hcol
  exact ⟨j, hjg, kernel_continuousOn ha _ hmem (by norm_num) (by positivity) hα hβ j hjg⟩

end GreenThermalJoint

section GreenFuelJoint

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The fuel kernel on `greenV4:region` is jointly continuous on `[0, ∞)²`** (no bound on
`sup E`). -/
theorem green_fuel_kernel_continuous (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖)
    (Φ : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a)))
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    ∃ j : ℝ → Lp ℂ 2 (ouMeasure a), (∀ y, 0 ≤ y → ∀ g,
        conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (j y) g) ∧
      ContinuousOn (fun p : ℝ × ℝ => conjRep ha (j p.2) p.1) (Ici 0 ×ˢ Ici 0) := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  obtain ⟨hmem, hα, hβ⟩ := green_adjoint_dual hVμ hμa hc hzre hzR Φ hm hΦ
  have hcol := fun (y : ℝ) (hy : 0 ≤ y) => green_fuel_kernel_col hVμ hμa hc hzre hzR Φ hm hΦ hy
  choose! j _ hjg using hcol
  exact ⟨j, hjg, kernel_continuousOn ha _ hmem (by norm_num) (by positivity) hα hβ j hjg⟩

end GreenFuelJoint

end ThermoBlowup
