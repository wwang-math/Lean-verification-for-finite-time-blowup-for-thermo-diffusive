/-
Copyright (c) 2026. All rights reserved.

# The fuel solution in the inner variable (low-annulus reduction `lowv4:reduction`, Step 2)

With `x(η) = 1 + (η - c₀)/P`, a constant `K > 0` and the native factor `e^{-ax²/(4ν)}`,
`W(η) = K e^{-ax(η)²/(4ν)}u(x(η))` solves `W'' = QW - σ` with
`Q = Q̃(x(η))/P²`, `σ = K e^{-ax²/(4ν)}g(x(η))/(νP²)` (`fuel_eta_ode`). Its square integrability on
`(-Z, ∞)` follows from that of `u, u', xu` against `m` (`fuel_eta_L2`), via the affine change of
variables for integrability on half-lines (`integrableOn_Ioi_affine_iff`). The limiting solution
`W₀ = R₀σ` is weighted-square integrable on `(-Z, ∞)` with an explicit tail beyond `Z`
(`idealSol_tail`).
-/
import ThermoBlowup.RedFuelCompare
import ThermoBlowup.RedFuelEnergy
import ThermoBlowup.HotRegime

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace ThermoBlowup

/-- **Integrability under translations** of half-lines. -/
lemma integrableOn_Ioi_comp_add_iff {E : Type*} [NormedAddCommGroup E] (F : ℝ → E) (k s₀ : ℝ) :
    IntegrableOn (fun s => F (s + k)) (Ioi s₀) ↔ IntegrableOn F (Ioi (s₀ + k)) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) k).integrableOn_comp_preimage
    (measurableEmbedding_addRight k) (f := F) (s := Ioi (s₀ + k))
  have hpre : (fun s : ℝ => s + k) ⁻¹' Ioi (s₀ + k) = Ioi s₀ := by
    ext s; simp
  rw [hpre] at h
  exact h

/-- **Integrability under the affine map** `η ↦ x(η) = 1 + (η - c₀)/P`. -/
lemma integrableOn_Ioi_affine_iff {E : Type*} [NormedAddCommGroup E] (F : ℝ → E) {P : ℝ}
    (hP : 0 < P) (c₀ s₀ : ℝ) :
    IntegrableOn (fun η => F (1 + (η - c₀) / P)) (Ioi s₀) ↔
      IntegrableOn F (Ioi (1 + (s₀ - c₀) / P)) := by
  have e : (fun η => F (1 + (η - c₀) / P)) = fun η => (fun s => F (s + (1 - c₀ / P))) (P⁻¹ * η) := by
    funext η; congr 1; field_simp; ring
  rw [e, integrableOn_Ioi_comp_mul_left_iff (fun s => F (s + (1 - c₀ / P))) s₀ (inv_pos.mpr hP),
    integrableOn_Ioi_comp_add_iff]
  have e2 : P⁻¹ * s₀ + (1 - c₀ / P) = 1 + (s₀ - c₀) / P := by field_simp; ring
  rw [e2]

section Eta

variable {a ν μ P c₀ K : ℝ} {z : ℂ} {E : ℝ → ℝ} {u u₁ g : ℝ → ℂ}

/-- The inner-to-outer map `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def xof (P c₀ η : ℝ) : ℝ := 1 + (η - c₀) / P

lemma hasDerivAt_xof (hP : 0 < P) (η : ℝ) : HasDerivAt (xof P c₀) (1 / P) η := by
  unfold xof
  have := ((hasDerivAt_id η).sub_const c₀).div_const P |>.const_add 1
  simpa using this

/-- The fuel solution in the inner variable. -/
noncomputable def fW (a ν P c₀ K : ℝ) (u : ℝ → ℂ) (η : ℝ) : ℂ :=
  ((K * natW a ν (xof P c₀ η) : ℝ) : ℂ) * u (xof P c₀ η)

/-- Its derivative. -/
noncomputable def fW₁ (a ν P c₀ K : ℝ) (u u₁ : ℝ → ℂ) (η : ℝ) : ℂ :=
  ((K / P * natW a ν (xof P c₀ η) : ℝ) : ℂ) *
    (u₁ (xof P c₀ η) - ((a * xof P c₀ η / (2 * ν) : ℝ) : ℂ) * u (xof P c₀ η))

/-- The inner potential `Q = Q̃(x(η))/P²`. -/
noncomputable def fQ (a ν μ P c₀ : ℝ) (z : ℂ) (E : ℝ → ℝ) (η : ℝ) : ℂ :=
  natQ a ν μ z E (xof P c₀ η) / ((P ^ 2 : ℝ) : ℂ)

/-- The inner source `σ = K e^{-ax²/(4ν)}g(x(η))/(νP²)`. -/
noncomputable def fσ (a ν P c₀ K : ℝ) (g : ℝ → ℂ) (η : ℝ) : ℂ :=
  ((K / (ν * P ^ 2) * natW a ν (xof P c₀ η) : ℝ) : ℂ) * g (xof P c₀ η)

/-- **The inner fuel equation** `W' = W₁`, `W₁' = QW - σ`. -/
theorem fuel_eta_ode (hν : 0 < ν) (hP : 0 < P) {η : ℝ}
    (hu : HasDerivAt u (u₁ (xof P c₀ η)) (xof P c₀ η))
    (hu₁ : HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * xof P c₀ η : ℝ) : ℂ) * u₁ (xof P c₀ η) +
      (z - μ + E (xof P c₀ η)) * u (xof P c₀ η) - g (xof P c₀ η))) (xof P c₀ η)) :
    HasDerivAt (fW a ν P c₀ K u) (fW₁ a ν P c₀ K u u₁ η) η ∧
      HasDerivAt (fW₁ a ν P c₀ K u u₁)
        (fQ a ν μ P c₀ z E η * fW a ν P c₀ K u η - fσ a ν P c₀ K g η) η := by
  obtain ⟨h1, h2⟩ := gauss_transform (a := a) hν hu hu₁
  have hx := hasDerivAt_xof (c₀ := c₀) hP η
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  constructor
  · have hc := HasDerivAt.scomp η h1 hx
    have := hc.const_mul (K : ℂ)
    refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [fW₁, Function.comp_def, Complex.real_smul]
      push_cast; field_simp
    · exact Eventually.of_forall fun t => by simp only [fW, Function.comp_def]; push_cast; ring
  · have hc := HasDerivAt.scomp η h2 hx
    have := hc.const_mul ((K / P : ℝ) : ℂ)
    refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [fQ, fW, fσ, Function.comp_def, Complex.real_smul]
      push_cast; field_simp
    · exact Eventually.of_forall fun t => by simp only [fW₁, Function.comp_def]; push_cast; ring

/-- `e^{-ax²/(2ν)} ≤ m(x)` for `ν ≤ 1`, `a ≥ 0`: `natW² ≤ ouW`. -/
lemma natW_sq_le (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) (x : ℝ) : natW a ν x ^ 2 ≤ ouW a x := by
  unfold natW ouW
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have h1 : a * x ^ 2 / 2 ≤ a * x ^ 2 / (2 * ν) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have e : (2 : ℝ) * -(a * x ^ 2 / (4 * ν)) = -(a * x ^ 2 / (2 * ν)) := by field_simp; ring
  linarith

/-- **The square integrability of the inner fuel solution** on `(-Z, ∞)`. -/
theorem fuel_eta_L2 (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) (hP : 0 < P) {s₀ : ℝ}
    (huc : ContinuousOn u (Ioi (xof P c₀ s₀))) (hu₁c : ContinuousOn u₁ (Ioi (xof P c₀ s₀)))
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (xof P c₀ s₀)))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi (xof P c₀ s₀)))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi (xof P c₀ s₀))) :
    IntegrableOn (fun η => ‖fW a ν P c₀ K u η‖ ^ 2) (Ioi s₀) ∧
      IntegrableOn (fun η => ‖fW₁ a ν P c₀ K u u₁ η‖ ^ 2) (Ioi s₀) ∧
      IntegrableOn (fun η => (1 + xof P c₀ η ^ 2) * ‖fW a ν P c₀ K u η‖ ^ 2) (Ioi s₀) := by
  set X := xof P c₀ s₀ with hX
  have hX' : X = 1 + (s₀ - c₀) / P := rfl
  -- the three functions of `x`
  set f1 : ℝ → ℝ := fun x => (K * natW a ν x) ^ 2 * ‖u x‖ ^ 2 with hf1
  set f2 : ℝ → ℝ := fun x => (K / P * natW a ν x) ^ 2 *
    ‖u₁ x - ((a * x / (2 * ν) : ℝ) : ℂ) * u x‖ ^ 2 with hf2
  set f3 : ℝ → ℝ := fun x => (1 + x ^ 2) * f1 x with hf3
  have hnat : ∀ x, natW a ν x ^ 2 ≤ ouW a x := natW_sq_le ha hν hν1
  have hnc : Continuous (natW a ν) := by unfold natW; fun_prop
  have h1 : IntegrableOn f1 (Ioi X) := by
    refine Integrable.mono' (hu2.const_mul (K ^ 2)) ?_ ?_
    · exact (((continuous_const.mul hnc).pow 2).continuousOn.mul
        ((continuous_norm.comp_continuousOn huc).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hf1, mul_pow]
      have := mul_le_mul_of_nonneg_left (hnat x) (sq_nonneg K)
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖u x‖)
      linarith
  have h2 : IntegrableOn f2 (Ioi X) := by
    have hdom : IntegrableOn (fun x => (K / P) ^ 2 * (2 * (ouW a x * ‖u₁ x‖ ^ 2) +
        2 * (a / (2 * ν)) ^ 2 * (ouW a x * ‖(x : ℂ) * u x‖ ^ 2))) (Ioi X) :=
      ((hu12.const_mul 2).add ((hxu2.const_mul _))).const_mul _
    refine Integrable.mono' hdom ?_ ?_
    · refine (((continuous_const.mul hnc).pow 2).continuousOn.mul
        ((continuous_norm.comp_continuousOn (hu₁c.sub (Continuous.continuousOn (by fun_prop) |>.mul
          huc))).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hf2, mul_pow]
      have hk := norm_sub_le (u₁ x) (((a * x / (2 * ν) : ℝ) : ℂ) * u x)
      have hxn : ‖((a * x / (2 * ν) : ℝ) : ℂ) * u x‖ = a / (2 * ν) * ‖(x : ℂ) * u x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * ν)]
        ring
      rw [hxn] at hk
      have hsq : ‖u₁ x - ((a * x / (2 * ν) : ℝ) : ℂ) * u x‖ ^ 2 ≤
          2 * ‖u₁ x‖ ^ 2 + 2 * (a / (2 * ν)) ^ 2 * ‖(x : ℂ) * u x‖ ^ 2 := by
        have h0 := norm_nonneg (u₁ x - ((a * x / (2 * ν) : ℝ) : ℂ) * u x)
        have h0' : 0 ≤ a / (2 * ν) * ‖(x : ℂ) * u x‖ := by positivity
        nlinarith [sq_nonneg (‖u₁ x‖ - a / (2 * ν) * ‖(x : ℂ) * u x‖)]
      have hw := hnat x
      have hm0 := ouW_pos a x
      have hK2 : 0 ≤ (K / P) ^ 2 := sq_nonneg _
      calc (K / P) ^ 2 * natW a ν x ^ 2 * ‖u₁ x - ((a * x / (2 * ν) : ℝ) : ℂ) * u x‖ ^ 2
          ≤ (K / P) ^ 2 * ouW a x * (2 * ‖u₁ x‖ ^ 2 + 2 * (a / (2 * ν)) ^ 2 * ‖(x : ℂ) * u x‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw hK2) hsq (sq_nonneg _) (by positivity)
        _ = _ := by ring
  have h3 : IntegrableOn f3 (Ioi X) := by
    have hdom : IntegrableOn (fun x => K ^ 2 * (ouW a x * ‖u x‖ ^ 2) +
        K ^ 2 * (ouW a x * ‖(x : ℂ) * u x‖ ^ 2)) (Ioi X) :=
      (hu2.const_mul _).add (hxu2.const_mul _)
    refine Integrable.mono' hdom ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul (((continuous_const.mul hnc).pow 2).continuousOn.mul
        ((continuous_norm.comp_continuousOn huc).pow 2))).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hf3, hf1, mul_pow]
      have hxn : ‖(x : ℂ) * u x‖ ^ 2 = x ^ 2 * ‖u x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hxn]
      have hw := hnat x
      have := mul_le_mul_of_nonneg_left hw (sq_nonneg K)
      have h0 : 0 ≤ (1 + x ^ 2) * ‖u x‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h0]
  have e1 : (fun η => ‖fW a ν P c₀ K u η‖ ^ 2) = fun η => f1 (1 + (η - c₀) / P) := by
    funext η
    simp only [fW, hf1, xof, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have e2 : (fun η => ‖fW₁ a ν P c₀ K u u₁ η‖ ^ 2) = fun η => f2 (1 + (η - c₀) / P) := by
    funext η
    simp only [fW₁, hf2, xof, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have e3 : (fun η => (1 + xof P c₀ η ^ 2) * ‖fW a ν P c₀ K u η‖ ^ 2) =
      fun η => f3 (1 + (η - c₀) / P) := by
    funext η
    simp only [fW, hf3, hf1, xof, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [e1, e2, e3, integrableOn_Ioi_affine_iff _ hP, integrableOn_Ioi_affine_iff _ hP,
    integrableOn_Ioi_affine_iff _ hP, ← hX']
  exact ⟨h1, h2, h3⟩

end Eta

section IdealTail

variable {Z : ℝ} {σ : ℝ → ℂ}

/-- **The limiting solution beyond the support**: weighted square integrability on `(-Z, ∞)` with
the tail `∫_{(Z,∞)} ω|W₀|² ≤ K₀e^{-Z}|L|²` whenever `ωϑ² ≤ K₀e^{-η}` there
(`L = ∫_{-Z}^Z u₋σ`). The same holds for `|W₀'|² = |ϑ'|²|L|²`, `|ϑ'| ≤ ϑ`. -/
theorem idealSol_tail (hZ : 0 ≤ Z) (hσ : Continuous σ) (hsupp : ∀ t, t ∉ Icc (-Z) Z → σ t = 0)
    {ω : ℝ → ℝ} (hωc : Continuous ω) (hω0 : ∀ η, 0 ≤ ω η) {K₀ : ℝ}
    (hωt : ∀ η, Z ≤ η → ω η * innerTheta η ^ 2 ≤ K₀ * Real.exp (-η)) :
    IntegrableOn (fun η => ω η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)) ∧
      IntegrableOn (fun η => ω η * ‖idealSolD σ (-Z) Z η‖ ^ 2) (Ioi (-Z)) ∧
      ∫ η in Ioi (-Z), ω η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
        (∫ η in (-Z)..Z, ω η * ‖idealSol σ (-Z) Z η‖ ^ 2) +
          K₀ * Real.exp (-Z) * ‖zeroGreenL σ (-Z) Z‖ ^ 2 := by
  set L := zeroGreenL σ (-Z) Z with hL
  have hW₀c : Continuous (idealSol σ (-Z) Z) := continuous_idealSol hσ
  have hW₀₁c : Continuous (idealSolD σ (-Z) Z) := continuous_idealSolD hσ
  have hright : ∀ η, Z ≤ η → idealSol σ (-Z) Z η = (innerTheta η : ℂ) * L ∧
      idealSolD σ (-Z) Z η = ((-absD η : ℝ) : ℂ) * L := fun η hη =>
    idealSol_right hsupp hη hσ
  have hexp : IntegrableOn (fun η => K₀ * Real.exp (-η) * ‖L‖ ^ 2) (Ioi Z) :=
    ((integrableOn_exp_neg_Ioi Z).const_mul K₀).mul_const _
  have hdom : ∀ η, Z ≤ η → ω η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ K₀ * Real.exp (-η) * ‖L‖ ^ 2 := by
    intro η hη
    rw [(hright η hη).1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (innerTheta_pos η), mul_pow]
    have := hωt η hη
    nlinarith [sq_nonneg ‖L‖, mul_le_mul_of_nonneg_right this (sq_nonneg ‖L‖)]
  have hdomD : ∀ η, Z ≤ η → ω η * ‖idealSolD σ (-Z) Z η‖ ^ 2 ≤ K₀ * Real.exp (-η) * ‖L‖ ^ 2 := by
    intro η hη
    rw [(hright η hη).2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (absD_pos η), mul_pow]
    have h1 : absD η ≤ innerTheta η := by
      have := sqrt_innerF_le (innerTheta_pos η).le
      have h2 : innerTheta η / √2 ≤ innerTheta η :=
        div_le_self (innerTheta_pos η).le (by rw [Real.one_le_sqrt]; norm_num)
      unfold absD; linarith
    have h2 : absD η ^ 2 ≤ innerTheta η ^ 2 := pow_le_pow_left₀ (absD_pos η).le h1 2
    have := hωt η hη
    have h3 : ω η * absD η ^ 2 ≤ K₀ * Real.exp (-η) :=
      (mul_le_mul_of_nonneg_left h2 (hω0 η)).trans this
    nlinarith [sq_nonneg ‖L‖, mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖L‖)]
  -- split `(-Z, ∞) = (-Z, Z] ∪ (Z, ∞)`
  have hsplit : Ioi (-Z) = Ioc (-Z) Z ∪ Ioi Z := by
    ext η; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h; by_cases hz : η ≤ Z
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr (not_le.mp hz)
    · rintro (h | h)
      · exact h.1
      · linarith
  have hint : ∀ {F : ℝ → ℂ}, Continuous F → (∀ η, Z ≤ η → ω η * ‖F η‖ ^ 2 ≤
      K₀ * Real.exp (-η) * ‖L‖ ^ 2) → IntegrableOn (fun η => ω η * ‖F η‖ ^ 2) (Ioi (-Z)) := by
    intro F hF hFd
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact ((hωc.mul ((continuous_norm.comp hF).pow 2)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    · refine Integrable.mono' hexp
        ((hωc.mul ((continuous_norm.comp hF).pow 2)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η hη => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hω0 η) (sq_nonneg _))]
      exact hFd η (le_of_lt hη)
  have hI := hint hW₀c hdom
  refine ⟨hI, hint hW₀₁c hdomD, ?_⟩
  rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun η h1 h2 => by
      simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]) measurableSet_Ioi
    (hI.mono_set (hsplit ▸ subset_union_left)) (hI.mono_set (hsplit ▸ subset_union_right)),
    ← intervalIntegral.integral_of_le (by linarith)]
  gcongr
  calc ∫ η in Ioi Z, ω η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ ∫ η in Ioi Z, K₀ * Real.exp (-η) * ‖L‖ ^ 2 :=
        setIntegral_mono_on (hI.mono_set (hsplit ▸ subset_union_right)) hexp measurableSet_Ioi
          fun η hη => hdom η (le_of_lt hη)
    _ = K₀ * Real.exp (-Z) * ‖L‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul, integral_exp_neg_Ioi]

end IdealTail

end ThermoBlowup
