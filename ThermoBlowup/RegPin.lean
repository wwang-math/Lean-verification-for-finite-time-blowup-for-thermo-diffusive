/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`(d): the pin as a `C¹` function of the parameter

* `resK_C1`: jointly `C¹` functions define `C¹` maps into `C([c, d])`;
* `pinJ`, `dens`: the pin as a bilinear functional of its density and of the field;
* **`pin_family_C1`**: `β ↦ ℓ_β ∈ C([1/2, 2])^*` is `C¹`; hence `(β, Y) ↦ ℓ_βY` is `C¹` on
  `(β₁, ∞) × C([1/2, 2])²`.
-/
import ThermoBlowup.RegScaling

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-! ### `C¹` families in `C([c, d])` -/

section Compact

variable {c d : ℝ}

open Classical in
/-- The restriction of a function to `[c, d]` as an element of `C([c, d])` (zero if it is not
continuous there). -/
noncomputable def resK (c d : ℝ) (f : ℝ → ℝ) : C(Icc c d, ℝ) :=
  if h : ContinuousOn f (Icc c d) then ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

lemma resK_apply {f : ℝ → ℝ} (h : ContinuousOn f (Icc c d)) (x : Icc c d) : resK c d f x = f x := by
  unfold resK; rw [dite_eq_left h]; rfl

/-- A jointly continuous function is a continuous family in `C([c, d])`. -/
lemma resK_continuousAt {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (U ×ˢ Icc c d)) {β : ℝ} (hβ : β ∈ U) :
    ContinuousAt (fun t => resK c d (g t)) β := by
  have hsec : ∀ t ∈ U, ContinuousOn (g t) (Icc c d) := fun t ht =>
    hg.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  have hF : Continuous (fun p : U × Icc c d => g p.1 p.2) := by
    refine hg.comp_continuous (f := fun p : U × Icc c d => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)
      fun p => ⟨p.1.2, p.2.2⟩
  have h1 : Continuous (fun t : U => resK c d (g t)) := by
    have h2 := (ContinuousMap.curry ⟨_, hF⟩).continuous
    refine h2.congr fun t => ?_
    ext x
    rw [resK_apply (hsec t t.2)]; rfl
  have h3 : ContinuousOn (fun t => resK c d (g t)) U := continuousOn_iff_continuous_domRestrict.mpr h1
  exact h3.continuousAt (hU.mem_nhds hβ)

/-- **Jointly `C¹` functions define `C¹` families in `C([c, d])`.** -/
theorem resK_C1 {U : Set ℝ} (hU : IsOpen U) {g gd : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (U ×ˢ Icc c d))
    (hd : ∀ β ∈ U, ∀ x ∈ Icc c d, HasDerivAt (fun t => g t x) (gd β x) β)
    (hgd : ContinuousOn (fun p : ℝ × ℝ => gd p.1 p.2) (U ×ˢ Icc c d)) {β : ℝ} (hβ : β ∈ U) :
    HasDerivAt (fun t => resK c d (g t)) (resK c d (gd β)) β ∧
      ContinuousAt (fun t => resK c d (gd t)) β := by
  have hcA : ∀ t ∈ U, ContinuousAt (fun t => resK c d (gd t)) t := fun t ht =>
    resK_continuousAt hU hgd ht
  refine ⟨?_, hcA β hβ⟩
  have hsec : ∀ t ∈ U, ContinuousOn (g t) (Icc c d) := fun t ht =>
    hg.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  have hsec' : ∀ t ∈ U, ContinuousOn (gd t) (Icc c d) := fun t ht =>
    hgd.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU β hβ
  have hsub : ∀ t ∈ ball β δ, uIcc β t ⊆ U := by
    intro t ht s hs
    refine hball ?_
    rw [mem_ball, Real.dist_eq] at ht ⊢
    have h1 := abs_sub_left_of_mem_uIcc hs
    rw [abs_sub_comm s β, abs_sub_comm β s]
    calc |s - β| = |s - β| := rfl
      _ ≤ |t - β| := h1
      _ < δ := ht
  -- the integral representation
  have hrep : ∀ t ∈ ball β δ, resK c d (g t) = resK c d (g β) + ∫ s in β..t, resK c d (gd s) := by
    intro t ht
    have htU := hball ht
    have hint : IntervalIntegrable (fun s => resK c d (gd s)) volume β t :=
      ContinuousOn.intervalIntegrable fun s hs => (hcA s (hsub t ht hs)).continuousWithinAt
    ext x
    rw [ContinuousMap.add_apply, resK_apply (hsec t htU), resK_apply (hsec β hβ)]
    have e1 : (∫ s in β..t, resK c d (gd s)) x = ∫ s in β..t, gd s x := by
      have h2 := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hint
      have h3 : (ContinuousMap.evalCLM ℝ x) (∫ s in β..t, resK c d (gd s)) =
          (∫ s in β..t, resK c d (gd s)) x := rfl
      rw [← h3, ← h2]
      refine intervalIntegral.integral_congr fun s hs => ?_
      exact resK_apply (hsec' s (hsub t ht hs)) x
    have e2 : ∫ s in β..t, gd s x = g t x - g β x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hsub t ht hs) x x.2) ?_
      refine ContinuousOn.intervalIntegrable ?_
      exact hgd.comp (f := fun s : ℝ => (s, (x : ℝ))) (by fun_prop) fun s hs => ⟨hsub t ht hs, x.2⟩
    rw [e1, e2]; ring
  have hder : HasDerivAt (fun t => ∫ s in β..t, resK c d (gd s)) (resK c d (gd β)) β := by
    have hcont : ContinuousOn (fun s => resK c d (gd s)) (ball β δ) := fun s hs =>
      (hcA s (hball hs)).continuousWithinAt
    refine intervalIntegral.integral_hasDerivAt_right (by simp) ?_ (hcA β hβ)
    exact hcont.stronglyMeasurableAtFilter isOpen_ball β (mem_ball_self hδ)
  refine (hder.const_add (resK c d (g β))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
  exact hrep t ht

/-- The integral pairing on `C([c, d])`. -/
noncomputable def pinJ (c d : ℝ) (h : c ≤ d) : C(Icc c d, ℝ) →L[ℝ] C(Icc c d, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : C(Icc c d, ℝ) =>
        ∫ x in c..d, u (projIcc c d h x) * v (projIcc c d h x))
      (fun u u' v => by
        have i1 : ∀ w w' : C(Icc c d, ℝ), IntervalIntegrable
            (fun x => w (projIcc c d h x) * w' (projIcc c d h x)) volume c d := fun w w' =>
          (((w.continuous.comp continuous_projIcc).mul
            (w'.continuous.comp continuous_projIcc))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (i1 u v) (i1 u' v)]
        congr 1; funext x; rw [ContinuousMap.add_apply]; ring)
      (fun r u v => by
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        congr 1; funext x; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring)
      (fun u v v' => by
        have i1 : ∀ w w' : C(Icc c d, ℝ), IntervalIntegrable
            (fun x => w (projIcc c d h x) * w' (projIcc c d h x)) volume c d := fun w w' =>
          (((w.continuous.comp continuous_projIcc).mul
            (w'.continuous.comp continuous_projIcc))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (i1 u v) (i1 u v')]
        congr 1; funext x; rw [ContinuousMap.add_apply]; ring)
      (fun r u v => by
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        congr 1; funext x; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring)) (d - c) fun u v => by
    show ‖∫ x in c..d, u (projIcc c d h x) * v (projIcc c d h x)‖ ≤ (d - c) * ‖u‖ * ‖v‖
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (f := fun x => u (projIcc c d h x) * v (projIcc c d h x)) (C := ‖u‖ * ‖v‖) fun x _ => by
        rw [norm_mul]
        exact mul_le_mul (u.norm_coe_le_norm _) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    exact this.trans (le_of_eq (by ring))

lemma pinJ_apply (h : c ≤ d) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc c d))
    (hg : ContinuousOn g (Icc c d)) :
    pinJ c d h (resK c d f) (resK c d g) = ∫ x in Ioc c d, f x * g x := by
  show ∫ x in c..d, resK c d f (projIcc c d h x) * resK c d g (projIcc c d h x) = _
  rw [intervalIntegral.integral_of_le h]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Icc c d := ⟨hx.1.le, hx.2⟩
  show resK c d f (projIcc c d h x) * resK c d g (projIcc c d h x) = f x * g x
  rw [projIcc_of_mem h hx', resK_apply hf, resK_apply hg]

end Compact

/-! ### The pin -/

/-- The density `ω(c₀ + p(x − 1))` of the pin on `[1/2, 2]`. -/
noncomputable def dens (ω : ℝ → ℝ) (p : ℝ) : C(Icc (1 / 2 : ℝ) 2, ℝ) :=
  resK (1 / 2) 2 fun x => ω (innerC0 + p * (x - 1))

lemma dens_C1 {ω : ℝ → ℝ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω) (p : ℝ) :
    HasDerivAt (dens ω) (resK (1 / 2) 2 fun x => deriv ω (innerC0 + p * (x - 1)) * (x - 1)) p ∧
      ContinuousAt (fun p => resK (1 / 2) 2 fun x => deriv ω (innerC0 + p * (x - 1)) * (x - 1)) p := by
  have c0 := hω.continuous
  have c1 : Continuous (deriv ω) := hω.continuous_deriv (by simp)
  refine resK_C1 (c := 1 / 2) (d := 2) isOpen_univ
    (g := fun p x => ω (innerC0 + p * (x - 1)))
    (gd := fun p x => deriv ω (innerC0 + p * (x - 1)) * (x - 1)) (by fun_prop) (fun q _ x _ => ?_)
    (by fun_prop) (mem_univ p)
  have h1 : HasDerivAt ω (deriv ω (innerC0 + q * (x - 1))) (innerC0 + q * (x - 1)) :=
    (hω.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun q : ℝ => innerC0 + q * (x - 1)) (x - 1) q := by
    simpa using ((hasDerivAt_id q).mul_const (x - 1)).const_add innerC0
  exact h1.comp q h2

/-- For `P ≥ 5` the raw pin is the pairing with the density on `[1/2, 2]`. -/
lemma pinRaw_eq_pinJ {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {P : ℝ}
    (hP : 5 ≤ P) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (1 / 2) 2)) :
    pinRaw ω P v = (∫ η, ω η * deriv innerTheta η)⁻¹ *
      pinJ (1 / 2) 2 (by norm_num) (dens ω P) (resK (1 / 2) 2 v) := by
  unfold pinRaw dens
  rw [pinJ_apply (by norm_num) (by fun_prop) hv]
  congr 1
  have hsub : Ioc (1 / 2 : ℝ) 2 ⊆ Ioi 0 := fun x hx =>
    lt_trans (show (0 : ℝ) < 1 / 2 by norm_num) hx.1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (E := ℝ) measurableSet_Ioi hsub
    fun x hx => ?_
  have hC0 := innerC0_bounds
  have hx0 : (0 : ℝ) < x := hx.1
  have hz : ω (innerC0 + P * (x - 1)) = 0 := by
    refine hωs _ ?_
    rcases le_or_gt x (1 / 2) with h1 | h1
    · have : P * (x - 1) ≤ P * (-(1 / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [le_abs]; right; linarith [hC0.1, hC0.2]
    · have h2 : 2 < x := by
        by_contra h3; exact hx.2 ⟨h1, not_lt.mp h3⟩
      have : P * 1 ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [le_abs]; left; linarith [hC0.1, hC0.2]
  rw [hz, zero_mul]

/-- **Lemma `rc9:reg`(d)**: there is a `C¹` family `L_β ∈ C([1/2, 2])^*` with `ℓ_βY = L_β(Y_v)` for every
`Y` with `Y_v` continuous on `[1/2, 2]`. -/
theorem pin_family_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ (β₁ : ℝ) (L : ℝ → C(Icc (1 / 2 : ℝ) 2, ℝ) →L[ℝ] ℝ), ContDiffOn ℝ 1 L (Ioi β₁) ∧
      (∀ β, β₁ < β → Dyn.refP ν β ≠ 0 ∧ R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β) ≠ 0 ∧
        5 ≤ Dyn.refP ν β ∧ L β = pinJ (1 / 2) 2 (by norm_num)
          (((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
            (∫ η, ω η * deriv innerTheta η)⁻¹) • dens ω (Dyn.refP ν β))) ∧
      ContDiffOn ℝ 1 (fun β => R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β)) (Ioi β₁) ∧
      ∀ β, β₁ < β → ∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
        pinFnAt ω ν β Yu Yv = L β (resK (1 / 2) 2 Yv) := by
  obtain ⟨-, β₁, -, -, -, h1, -⟩ := scaling_column_C1 hν
  obtain ⟨β₂, ⟨-, -, hP⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h4⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨B, hB⟩ : ∃ B, B = max (max β₁ β₂) (max β₃ β₄) := ⟨_, rfl⟩
  have hBs : ∀ β, B < β → (β₁ < β ∧ β₂ < β) ∧ β₃ < β ∧ β₄ < β := by
    intro β hβ
    rw [hB] at hβ
    simp only [max_lt_iff] at hβ
    exact hβ
  have hc12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  -- the scale
  have hP5 : ∀ β, B < β → 5 ≤ Dyn.refP ν β := fun β hβ =>
    le_trans (by norm_num) (h3 β (hBs β hβ).2.1.le ν hν).hPb
  have hPd : ∀ β, B < β → HasDerivAt (Dyn.refP ν) (deriv (Dyn.refP ν) β) β ∧
      ContinuousAt (deriv (Dyn.refP ν)) β := by
    intro β hβ
    have h5 := hP.contDiffAt (Ici_mem_nhds (hBs β hβ).1.2)
    exact (eventually_of_contDiffAt_one h5).self_of_nhds
  -- the density along the family
  have hD : ContDiffOn ℝ 1 (fun β => dens ω (Dyn.refP ν β)) (Ioi B) := by
    refine contDiffOn_one_of_hasDerivAt isOpen_Ioi (f' := fun β => deriv (Dyn.refP ν) β •
      resK (1 / 2) 2 fun x => deriv ω (innerC0 + Dyn.refP ν β * (x - 1)) * (x - 1)) (fun β hβ => ?_)
      fun β hβ => ?_
    · exact (dens_C1 hω.1 (Dyn.refP ν β)).1.scomp β (hPd β hβ).1
    · refine ContinuousAt.continuousWithinAt ((hPd β hβ).2.smul ?_)
      exact ContinuousAt.comp (f := Dyn.refP ν) (x := β)
        (g := fun p => resK (1 / 2) 2 fun x => deriv ω (innerC0 + p * (x - 1)) * (x - 1))
        (dens_C1 hω.1 (Dyn.refP ν β)).2 (hPd β hβ).1.continuousAt
  -- the scaling column on the pin
  have hsubK : Ioi B ×ˢ Icc (1 / 2 : ℝ) 2 ⊆ Ioi β₁ ×ˢ Ici 0 := by
    rintro ⟨β, x⟩ ⟨h5, h6⟩
    exact ⟨(hBs β h5).1.1, le_trans (by norm_num) h6.1⟩
  have hF : ContDiffOn ℝ 1 (fun β => resK (1 / 2) 2 (refFaV ν β)) (Ioi B) := by
    have key : ∀ β ∈ Ioi B, _ := fun β hβ => resK_C1 (c := 1 / 2) (d := 2) isOpen_Ioi
      (g := refFaV ν) (gd := fun β x => deriv (fun t => refFaV ν t x) β) (h1.1.mono hsubK)
      (fun s hs x hx => h1.2.1 s (hBs s hs).1.1 x (le_trans (by norm_num) hx.1)) (h1.2.2.mono hsubK) hβ
    exact contDiffOn_one_of_hasDerivAt isOpen_Ioi (fun β hβ => (key β hβ).1) fun β hβ =>
      (key β hβ).2.continuousWithinAt
  have hFc : ∀ β, B < β → ContinuousOn (refFaV ν β) (Icc (1 / 2) 2) := fun β hβ =>
    (h1.1.mono hsubK).comp (f := fun x : ℝ => (β, x)) (by fun_prop) fun x hx => ⟨hβ, hx⟩
  -- the denominator
  have hden : ∀ β, B < β → R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β) =
      (∫ η, ω η * deriv innerTheta η)⁻¹ *
        pinJ (1 / 2) 2 hc12 (dens ω (Dyn.refP ν β)) (resK (1 / 2) 2 (refFaV ν β)) := by
    intro β hβ
    exact pinRaw_eq_pinJ hω.1.continuous hω.2.1 (hP5 β hβ) (hFc β hβ)
  have hden0 : ∀ β, B < β → R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β) ≠ 0 := by
    intro β hβ h0
    have F := h3 β (hBs β hβ).2.1.le ν hν
    have ha : 0 < refA ν β := lt_of_lt_of_le (by norm_num) F.ha
    have hP0 : 0 < Dyn.refP ν β := by linarith [hP5 β hβ]
    have h5 := (h4 β (hBs β hβ).2.2.le ν hν ha).2.2 hP0
    have h6 : R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (Dyn.profW' ν β) hP0 hω.1.continuous hω.2.1
        (refColAt ν β (refA ν β)) =
        (((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ : ℝ) : ℂ) *
          R10.pinRawCLM (refA ν β) ω (Dyn.refP ν β) hP0 hω.1.continuous hω.2.1
            (refColAt ν β (refA ν β)) := rfl
    rw [h0, inv_zero, Complex.ofReal_zero, zero_mul] at h6
    exact zero_ne_one (h6.symm.trans h5)
  have hJ0 : ContDiff ℝ 1 (fun u : C(Icc (1 / 2 : ℝ) 2, ℝ) => pinJ (1 / 2) 2 hc12 u) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Icc (1 / 2 : ℝ) 2, ℝ))
      (F := C(Icc (1 / 2 : ℝ) 2, ℝ) →L[ℝ] ℝ) (pinJ (1 / 2) 2 hc12)
  have hJ : ContDiffOn ℝ 1 (fun β => pinJ (1 / 2) 2 hc12 (dens ω (Dyn.refP ν β))) (Ioi B) :=
    hJ0.comp_contDiffOn hD
  have hdenC : ContDiffOn ℝ 1 (fun β => R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))
      (Ioi B) := by
    have h5 : ContDiffOn ℝ 1 (fun β => (∫ η, ω η * deriv innerTheta η)⁻¹ *
        pinJ (1 / 2) 2 hc12 (dens ω (Dyn.refP ν β)) (resK (1 / 2) 2 (refFaV ν β))) (Ioi B) :=
      contDiffOn_const.mul (hJ.clm_apply hF)
    exact h5.congr fun β hβ => hden β hβ
  refine ⟨B, fun β => pinJ (1 / 2) 2 hc12
    (((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
      (∫ η, ω η * deriv innerTheta η)⁻¹) • dens ω (Dyn.refP ν β)), ?_,
    fun β hβ => ⟨by linarith [hP5 β hβ], hden0 β hβ, hP5 β hβ, rfl⟩, hdenC, fun β hβ Yu Yv hY => ?_⟩
  · have h5 : ContDiffOn ℝ 1 (fun β => ((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
        (∫ η, ω η * deriv innerTheta η)⁻¹) • dens ω (Dyn.refP ν β)) (Ioi B) :=
      ((hdenC.inv hden0).mul contDiffOn_const).smul hD
    exact hJ0.comp_contDiffOn h5
  · unfold pinFnAt
    rw [pinRaw_eq_pinJ hω.1.continuous hω.2.1 (hP5 β hβ) hY]
    beta_reduce
    rw [map_smul]
    show _ = ((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
      (∫ η, ω η * deriv innerTheta η)⁻¹) * _
    rw [div_eq_inv_mul, mul_assoc]
    rfl

end ThermoBlowup.Reg
