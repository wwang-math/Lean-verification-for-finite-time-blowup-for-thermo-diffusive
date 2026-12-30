/-
Copyright (c) 2026. All rights reserved.

# The native transform on the low contour

The η-side functions of `CutIdent5.lean` for the low native problem (`LowNative`): with
`x = x(η) = 1 + (η - c₀)/P` and the gauge `w(η) = e^{-βx²}û(x)`, `β = a/(4ν)`,
`lowWEta`, `lowDEta`, `lowFEta` (`w`, `w' = ŵ'(x)/P`, `f = e^{-βx²}G₀(x)/(νP²)`), their
integrability (`low_memLp_dEta`, `low_memLp_wEta`, `low_memLp_fEta`), the potential
`W(η) = c(x(η))/(νP²)` (`low_W_eq_cpot`) and the flux identity
`w'(η) - w'(-Z) = ∫_{-Z}^η (Ww - f)` on `[-Z, ∞)` (`low_dEta_flux`) for `zu - Tu = g`.
-/
import ThermoBlowup.LowGreen7
import ThermoBlowup.CutIdent5

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen SectorGreen.Robin

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The η-side functions -/

/-- `w(η) = ŵ(x(η))`. -/
noncomputable def lowWEta (ha : 0 < a) (ν : ℝ) (N : LowNative) (u : 𝓗) (η : ℝ) : ℂ :=
  flatW ha ν u (N.xx η)

/-- `w'(η) = ŵ'(x(η))/P`. -/
noncomputable def lowDEta (ha : 0 < a) (ν : ℝ) (N : LowNative) (u : 𝓗) (η : ℝ) : ℂ :=
  flatD ha ν u (N.xx η) / N.P

/-- The source `f(η) = e^{-βx²}G₀(x)/(νP²)`, `x = x(η)`. -/
noncomputable def lowFEta (a ν : ℝ) (N : LowNative) (G₀ : ℝ → ℂ) (η : ℝ) : ℂ :=
  (Real.exp (-(gβ a ν * N.xx η ^ 2)) : ℂ) * G₀ (N.xx η) / ((ν * N.P ^ 2 : ℝ) : ℂ)

section LowEtaSide

variable (N : LowNative) {Z : ℝ}

lemma low_continuous_xx : Continuous N.xx := by unfold LowNative.xx; fun_prop

lemma low_xx_mono {η₀ η₁ : ℝ} (h : η₀ ≤ η₁) : N.xx η₀ ≤ N.xx η₁ := by
  unfold LowNative.xx
  have := div_le_div_of_nonneg_right (show η₀ - N.c₀ ≤ η₁ - N.c₀ by linarith) N.hP.le
  linarith

lemma low_xx_eq_xOf : N.xx = xOf N.P N.c₀ := rfl

variable {N}

lemma low_mapsTo_xx (hb : 0 ≤ N.xx (-Z)) : MapsTo N.xx (Ici (-Z)) (Ici 0) :=
  fun _ hη => hb.trans (low_xx_mono N hη)

lemma low_continuousOn_wEta (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    ContinuousOn (lowWEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
  (continuousOn_flatW ha u).comp (low_continuous_xx N).continuousOn (low_mapsTo_xx hb)

lemma low_continuousOn_dEta (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    ContinuousOn (lowDEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
  ((continuousOn_flatD ha u).comp (low_continuous_xx N).continuousOn (low_mapsTo_xx hb)).div_const _

/-- `w' ∈ L²(dη)` on `(-Z, ∞)`. -/
lemma low_memLp_dEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) (u : ouDomain ha)
    (hb : 0 ≤ N.xx (-Z)) : MemLp (lowDEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hmeas : AEStronglyMeasurable (lowDEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    ((low_continuousOn_dEta ha u hb).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  set Hx : ℝ → ℝ := fun x => (2 * ‖conjRepD ha u x‖ ^ 2 +
    8 * gb₀ a ν ^ 2 * (x ^ 2 * ‖conjRep ha u x‖ ^ 2)) / N.P ^ 2 with hHx
  have h1 : IntegrableOn Hx (Ioi (N.xx (-Z))) :=
    IntegrableOn.mono_set ((((integrableOn_conjRepD_sq ha u).const_mul 2).add
      ((integrableOn_sq_mul_conjRep_sq ha u).const_mul (8 * gb₀ a ν ^ 2))).div_const _)
      (Ioi_subset_Ioi hb)
  have h2 : IntegrableOn (fun η => Hx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Hx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 (hmeas.norm.pow 2) (ae_of_all _ fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [lowDEta, hHx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos N.hP, div_pow]
  exact div_le_div_of_nonneg_right (norm_flatD_sq_le ha hν0 hν2 _ _) (by positivity)

/-- `w ∈ L²(W₀dη)` on `(-Z, ∞)`, `W₀ = q + κ² + a²x²/P²`. -/
lemma low_memLp_wEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ} {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) : MemLp (lowWEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₂ := by
  have hmeas₁ : AEStronglyMeasurable (lowWEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    ((low_continuousOn_wEta ha u hb).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (lowWEta ha ν N (u : 𝓗)) (N.robin Z).μ₂ :=
    hmeas₁.mono_ac μ₂_ac
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  rw [integrable_μ₂_iff]
  change Integrable _ (volume.restrict (Ioi (-Z)))
  set C₀ : ℝ := (|N.μ| + K) / (ν * N.P ^ 2) + N.κ ^ 2 with hC₀
  set C₁ : ℝ := N.a ^ 2 / N.P ^ 2 with hC₁
  set Gx : ℝ → ℝ := fun x => (C₀ + C₁ * x ^ 2) * ‖conjRep ha u x‖ ^ 2 with hGx
  have h1 : IntegrableOn Gx (Ioi (N.xx (-Z))) := by
    have := ((integrableOn_conjRep_sq ha u).const_mul C₀).add
      ((integrableOn_sq_mul_conjRep_sq ha u).const_mul C₁)
    refine IntegrableOn.mono_set (IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi)
      (Ioi_subset_Ioi hb)
    simp only [hGx, Pi.add_apply]; ring
  have h2 : IntegrableOn (fun η => Gx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Gx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 ((N.measurable_W₀.aestronglyMeasurable).smul (hmeas₁.norm.pow 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun η hη => ?_)
  have hW0 : 0 < N.W₀ η := (N.robin Z).W₀_pos η
  change ‖N.W₀ η • ‖lowWEta ha ν N (u : 𝓗) η‖ ^ 2‖ ≤ Gx (N.xx η)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hqle : N.q η ≤ (|N.μ| + K) / (ν * N.P ^ 2) := by
    rw [hq η (le_of_lt hη)]
    have hP2 : 0 < ν * N.P ^ 2 := by have := N.hP; positivity
    refine div_le_div_of_nonneg_right ?_ hP2.le
    have := hK (N.xx η); have := le_abs_self N.μ; have := neg_abs_le (V (N.xx η))
    have := le_abs_self (V (N.xx η)); linarith
  have hW : N.W₀ η ≤ C₀ + C₁ * N.xx η ^ 2 := by
    simp only [LowNative.W₀, hC₀, hC₁]
    have : N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 = N.a ^ 2 / N.P ^ 2 * N.xx η ^ 2 := by ring
    linarith
  have hw := norm_flatW_sq_le ha hν0 hν2 (u : 𝓗) (N.xx η)
  simp only [hGx]
  exact mul_le_mul hW hw (sq_nonneg _) (by linarith)

/-- `f ∈ L²(dη)` on `(-Z, ∞)`, from `g ∈ L²(m)`: `e^{-2βx²} ≤ e^{-ax²/2}` since `ν ≤ 1`. -/
lemma low_memLp_fEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) {G₀ : ℝ → ℂ}
    (hG₀ : Measurable G₀) (hG2 : MemLp G₀ 2 (ouMeasure a)) (hb : 0 ≤ N.xx (-Z)) :
    MemLp (lowFEta a ν N G₀) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hmeas : AEStronglyMeasurable (lowFEta a ν N G₀) (volume.restrict (Ioi (-Z))) := by
    unfold lowFEta
    exact ((((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
      (low_continuous_xx N)).measurable.mul (hG₀.comp (low_continuous_xx N).measurable)).div_const
      _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hG2' := (memLp_two_iff_integrable_sq_norm hG2.aestronglyMeasurable).mp hG2
  set Jx : ℝ → ℝ := fun x => ouW a x * ‖G₀ x‖ ^ 2 / (ν * N.P ^ 2) ^ 2 with hJx
  have h1 : IntegrableOn Jx (Ioi (N.xx (-Z))) :=
    IntegrableOn.mono_set ((integrableOn_ouW_mul ha hG2').div_const _) (Ioi_subset_Ioi hb)
  have h2 : IntegrableOn (fun η => Jx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Jx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 (hmeas.norm.pow 2) (ae_of_all _ fun η => ?_)
  have hνP : 0 < ν * N.P ^ 2 := by have := N.hP; positivity
  have hn : ‖lowFEta a ν N G₀ η‖ =
      Real.exp (-(gβ a ν * N.xx η ^ 2)) * ‖G₀ (N.xx η)‖ / (ν * N.P ^ 2) := by
    rw [lowFEta, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hνP]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hn]
  have hexp : Real.exp (-(gβ a ν * N.xx η ^ 2)) ^ 2 ≤ ouW a (N.xx η) := by
    rw [sq, ← Real.exp_add, ouW]
    refine Real.exp_le_exp.mpr ?_
    have := gβ_ge ha hν0 hν2
    have := sq_nonneg (N.xx η)
    nlinarith
  simp only [hJx]
  rw [div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
    (by positivity)

/-- **The potential**: with `q = (μ - V∘x)/(νP²)`, `W(η) = c(x(η))/(νP²)`. -/
lemma low_W_eq_cpot {ν : ℝ} (hNa : N.a = a) (hNν : N.ν = ν) {V : ℝ → ℝ} {η : ℝ}
    (hqη : N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2)) :
    N.W η = cpot a ν V N.z (N.xx η) / ((ν * N.P ^ 2 : ℝ) : ℂ) := by
  subst hNa hNν
  have hν : (N.ν : ℂ) ≠ 0 := by exact_mod_cast N.ν_pos.ne'
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [LowNative.W, LowNative.Wr, cpot, hqη]
  push_cast
  field_simp
  ring

/-- `w(η) = w(-Z) + ∫_{-Z}^η w'`. -/
lemma low_wEta_ftc (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) {η : ℝ}
    (hη : -Z ≤ η) :
    lowWEta ha ν N (u : 𝓗) η = lowWEta ha ν N (u : 𝓗) (-Z) + ∫ t in (-Z)..η, lowDEta ha ν N (u : 𝓗) t := by
  have h1 := intervalIntegral_xOf (fun x => flatD ha ν (u : 𝓗) x / N.P) N.hP N.c₀ (-Z) η
  have h2 : ∫ t in (-Z)..η, lowDEta ha ν N (u : 𝓗) t =
      ∫ t in (-Z)..η, flatD ha ν (u : 𝓗) (xOf N.P N.c₀ t) / N.P := rfl
  rw [h2, h1, intervalIntegral.integral_div, real_smul_div_cancel N.hP.ne']
  exact flatW_ftc ha u hb (low_xx_mono N hη)

end LowEtaSide

/-! ### `M2`: the restriction is a solution of the Robin problem -/

section LowM2

variable (N : LowNative) {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
  (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

include hK in
/-- The flux identity in `η`: `w'(η) - w'(-Z) = ∫_{-Z}^η (Ww - f)` on `[-Z, ∞)`. -/
theorem low_dEta_flux (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {η : ℝ} (hη : -Z ≤ η) :
    IntervalIntegrable (fun r => N.W r * lowWEta ha ν N (u : 𝓗) r - lowFEta a ν N G₀ r) volume (-Z) η ∧
      lowDEta ha ν N (u : 𝓗) η = lowDEta ha ν N (u : 𝓗) (-Z) +
        ∫ r in (-Z)..η, (N.W r * lowWEta ha ν N (u : 𝓗) r - lowFEta a ν N G₀ r) := by
  obtain ⟨hint, hflux⟩ := flat_flux ha hν1 hν2 V hV hK0 hK u heq hG hb (low_xx_mono N hη)
  have hpt : ∀ r, -Z ≤ r → N.W r * lowWEta ha ν N (u : 𝓗) r - lowFEta a ν N G₀ r =
      (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
        ((ν * N.P ^ 2 : ℝ) : ℂ) := by
    intro r hr
    rw [low_W_eq_cpot hNa hNν (hq r hr)]
    simp only [lowWEta, lowFEta]
    rw [← low_xx_eq_xOf N]
    ring
  have hint' := (intervalIntegrable_xOf (F := fun x => cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
    (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) N.hP N.c₀ (-Z) η hint).div_const
    (((ν * N.P ^ 2 : ℝ) : ℂ))
  refine ⟨hint'.congr (fun r hr => ?_), ?_⟩
  · rw [uIoc_of_le hη] at hr
    exact (hpt r hr.1.le).symm
  have hcv : ∫ r in (-Z)..η, (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗)
        (xOf N.P N.c₀ r) - (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) *
          G₀ (xOf N.P N.c₀ r)) =
      N.P • ∫ x in xOf N.P N.c₀ (-Z)..xOf N.P N.c₀ η, (cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
        (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) :=
    intervalIntegral_xOf (fun x => cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
      (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) N.hP N.c₀ (-Z) η
  have hfl : ∫ x in xOf N.P N.c₀ (-Z)..xOf N.P N.c₀ η, (cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
        (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) =
      (ν : ℂ) * flatD ha ν (u : 𝓗) (N.xx η) - (ν : ℂ) * flatD ha ν (u : 𝓗) (N.xx (-Z)) :=
    hflux.symm
  have hcongr : ∫ r in (-Z)..η, (N.W r * lowWEta ha ν N (u : 𝓗) r - lowFEta a ν N G₀ r) =
      ∫ r in (-Z)..η, (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
          ((ν * N.P ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hη] at hr
    exact hpt r hr.1
  rw [hcongr, intervalIntegral.integral_div, hcv, hfl]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by linarith)
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [lowDEta, Complex.real_smul]
  push_cast
  field_simp
  ring

end LowM2

end ThermoBlowup.CutIdent
