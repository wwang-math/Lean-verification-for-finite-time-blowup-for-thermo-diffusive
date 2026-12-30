/-
# Task I, part 5: the η side (`M2`, second half)

Let `zu - Tu = g` on `[0, ∞)` (`T = ν∂² - ax∂ + V`, the project's `commonOp`), with a source
`G₀` (a measurable representative of `g`) vanishing on `(-∞, b]`, `b = x(-Z)`. In the variable
`η` (`x = x(η) = 1 + (η - c₀)/P`, `dη = P dx`) and the gauge `w(η) = e^{-βx²}û(x)`, `β = a/(4ν)`:

* `wEta`, `dEta`, `fEta`: `w(η) = ŵ(x(η))`, `w'(η) = ŵ'(x(η))/P`, and the source
  `f(η) = e^{-βx²}G₀(x)/(νP²)`;
* `memLp_dEta`, `memLp_wEta`, `memLp_fEta`: `w' ∈ L²(dη)`, `w ∈ L²(W₀dη)` and `f ∈ L²(dη)` on
  `(-Z, ∞)`;
* `W_eq_cpot`: with `q(η) = (μ - V(x(η)))/(νP²)` (`q_β = E/(νP²)`, `E = μ - V`, paper line 2872)
  the native potential is `W(η) = c(x(η))/(νP²)`, `c` the flat potential of `flat_flux`;
* `scalar_robin_strong` (**`M2`, classical form**): on `[-Z, ∞)`, `w = w(-Z) + ∫w'`,
  `w'(η) - w'(-Z) = ∫_{-Z}^η (Ww - f)` (i.e. `𝓕_z w = -w'' + Ww = f`), and the Robin condition
  `w'(-Z) = θ_c w(-Z)`, given the cold solution with `θ_c = (g_c'(b)/g_c(b) + ab/(2ν))/P`;
* `scalar_robin` (**`M2`, weak form**): the triple `(w', w, w(-Z))` lies in the form domain `V` of
  `N.prob Z`, its continuous representative is `w`, and it solves the weak Robin problem
  `𝔞(w, v) = ∫ f v` for every `v ∈ V`.
-/
import ThermoBlowup.CutIdent4

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen SectorGreen.Robin

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Interval integrability under the change of variable -/

theorem intervalIntegrable_xOf {F : ℝ → ℂ} {P : ℝ} (hP : 0 < P) (c₀ η₀ η₁ : ℝ)
    (hF : IntervalIntegrable F volume (xOf P c₀ η₀) (xOf P c₀ η₁)) :
    IntervalIntegrable (fun η => F (xOf P c₀ η)) volume η₀ η₁ := by
  have h1 := (hF.comp_add_right (1 - c₀ / P)).comp_mul_left (c := P⁻¹)
  have e : ∀ η, (xOf P c₀ η - (1 - c₀ / P)) / P⁻¹ = η := by
    intro η; rw [xOf_eq]; field_simp; ring
  rw [e, e] at h1
  refine h1.congr (fun η _ => ?_)
  simp only [xOf_eq]

lemma real_smul_div_cancel {P : ℝ} (hP : P ≠ 0) (I : ℂ) : P • (I / (P : ℂ)) = I := by
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  rw [Complex.real_smul]; field_simp

lemma gβ_ge (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) : a / 4 ≤ gβ a ν := by
  have h1 := gβ_sub a hν0.ne'
  have h2 := gb₀_nonneg ha hν0 hν2
  linarith

/-! ### The η-side functions -/

/-- `w(η) = ŵ(x(η))`. -/
noncomputable def wEta (ha : 0 < a) (ν : ℝ) (N : Native) (u : 𝓗) (η : ℝ) : ℂ :=
  flatW ha ν u (N.xx η)

/-- `w'(η) = ŵ'(x(η))/P`. -/
noncomputable def dEta (ha : 0 < a) (ν : ℝ) (N : Native) (u : 𝓗) (η : ℝ) : ℂ :=
  flatD ha ν u (N.xx η) / N.P

/-- The source `f(η) = e^{-βx²}G₀(x)/(νP²)`, `x = x(η)`. -/
noncomputable def fEta (a ν : ℝ) (N : Native) (G₀ : ℝ → ℂ) (η : ℝ) : ℂ :=
  (Real.exp (-(gβ a ν * N.xx η ^ 2)) : ℂ) * G₀ (N.xx η) / ((ν * N.P ^ 2 : ℝ) : ℂ)

section EtaSide

variable (N : Native) {Z : ℝ}

lemma continuous_xx : Continuous N.xx := by unfold Native.xx; fun_prop

lemma xx_mono {η₀ η₁ : ℝ} (h : η₀ ≤ η₁) : N.xx η₀ ≤ N.xx η₁ := by
  unfold Native.xx
  have := div_le_div_of_nonneg_right (show η₀ - N.c₀ ≤ η₁ - N.c₀ by linarith) N.hP.le
  linarith

lemma xx_eq_xOf : N.xx = xOf N.P N.c₀ := rfl

variable {N}

lemma mapsTo_xx (hb : 0 ≤ N.xx (-Z)) : MapsTo N.xx (Ici (-Z)) (Ici 0) :=
  fun _ hη => hb.trans (xx_mono N hη)

lemma continuousOn_wEta (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    ContinuousOn (wEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
  (continuousOn_flatW ha u).comp (continuous_xx N).continuousOn (mapsTo_xx hb)

lemma continuousOn_dEta (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    ContinuousOn (dEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
  ((continuousOn_flatD ha u).comp (continuous_xx N).continuousOn (mapsTo_xx hb)).div_const _

/-- `w' ∈ L²(dη)` on `(-Z, ∞)`. -/
lemma memLp_dEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) (u : ouDomain ha)
    (hb : 0 ≤ N.xx (-Z)) : MemLp (dEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hmeas : AEStronglyMeasurable (dEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    ((continuousOn_dEta ha u hb).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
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
  simp only [dEta, hHx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos N.hP, div_pow]
  exact div_le_div_of_nonneg_right (norm_flatD_sq_le ha hν0 hν2 _ _) (by positivity)

/-- `w ∈ L²(W₀dη)` on `(-Z, ∞)`, `W₀ = q + κ² + a²x²/P²`. -/
lemma memLp_wEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ} {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) : MemLp (wEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₂ := by
  have hmeas₁ : AEStronglyMeasurable (wEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    ((continuousOn_wEta ha u hb).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (wEta ha ν N (u : 𝓗)) (N.robin Z).μ₂ :=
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
  change ‖N.W₀ η • ‖wEta ha ν N (u : 𝓗) η‖ ^ 2‖ ≤ Gx (N.xx η)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hqle : N.q η ≤ (|N.μ| + K) / (ν * N.P ^ 2) := by
    rw [hq η (le_of_lt hη)]
    have hP2 : 0 < ν * N.P ^ 2 := by have := N.hP; positivity
    refine div_le_div_of_nonneg_right ?_ hP2.le
    have := hK (N.xx η); have := le_abs_self N.μ; have := neg_abs_le (V (N.xx η))
    have := le_abs_self (V (N.xx η)); linarith
  have hW : N.W₀ η ≤ C₀ + C₁ * N.xx η ^ 2 := by
    simp only [Native.W₀, hC₀, hC₁]
    have : N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 = N.a ^ 2 / N.P ^ 2 * N.xx η ^ 2 := by ring
    linarith
  have hw := norm_flatW_sq_le ha hν0 hν2 (u : 𝓗) (N.xx η)
  simp only [hGx]
  exact mul_le_mul hW hw (sq_nonneg _) (by linarith)

/-- `f ∈ L²(dη)` on `(-Z, ∞)`, from `g ∈ L²(m)`: `e^{-2βx²} ≤ e^{-ax²/2}` since `ν ≤ 1`. -/
lemma memLp_fEta (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) {G₀ : ℝ → ℂ}
    (hG₀ : Measurable G₀) (hG2 : MemLp G₀ 2 (ouMeasure a)) (hb : 0 ≤ N.xx (-Z)) :
    MemLp (fEta a ν N G₀) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hmeas : AEStronglyMeasurable (fEta a ν N G₀) (volume.restrict (Ioi (-Z))) := by
    unfold fEta
    exact ((((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
      (continuous_xx N)).measurable.mul (hG₀.comp (continuous_xx N).measurable)).div_const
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
  have hn : ‖fEta a ν N G₀ η‖ =
      Real.exp (-(gβ a ν * N.xx η ^ 2)) * ‖G₀ (N.xx η)‖ / (ν * N.P ^ 2) := by
    rw [fEta, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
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
lemma W_eq_cpot {ν : ℝ} (hNa : N.a = a) (hNν : N.ν = ν) {V : ℝ → ℝ} {η : ℝ}
    (hqη : N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2)) :
    N.W η = cpot a ν V N.z (N.xx η) / ((ν * N.P ^ 2 : ℝ) : ℂ) := by
  subst hNa hNν
  have hν : (N.ν : ℂ) ≠ 0 := by exact_mod_cast N.ν_pos.ne'
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [Native.W, Native.Wr, cpot, hqη]
  push_cast
  field_simp
  ring

/-- `w(η) = w(-Z) + ∫_{-Z}^η w'`. -/
lemma wEta_ftc (ha : 0 < a) {ν : ℝ} (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) {η : ℝ}
    (hη : -Z ≤ η) :
    wEta ha ν N (u : 𝓗) η = wEta ha ν N (u : 𝓗) (-Z) + ∫ t in (-Z)..η, dEta ha ν N (u : 𝓗) t := by
  have h1 := intervalIntegral_xOf (fun x => flatD ha ν (u : 𝓗) x / N.P) N.hP N.c₀ (-Z) η
  have h2 : ∫ t in (-Z)..η, dEta ha ν N (u : 𝓗) t =
      ∫ t in (-Z)..η, flatD ha ν (u : 𝓗) (xOf N.P N.c₀ t) / N.P := rfl
  rw [h2, h1, intervalIntegral.integral_div, real_smul_div_cancel N.hP.ne']
  exact flatW_ftc ha u hb (xx_mono N hη)

end EtaSide

/-! ### `M2`: the restriction is a solution of the Robin problem -/

section M2

variable (N : Native) {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
  (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

include hK in
/-- The flux identity in `η`: `w'(η) - w'(-Z) = ∫_{-Z}^η (Ww - f)` on `[-Z, ∞)`. -/
theorem dEta_flux (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {η : ℝ} (hη : -Z ≤ η) :
    IntervalIntegrable (fun r => N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r) volume (-Z) η ∧
      dEta ha ν N (u : 𝓗) η = dEta ha ν N (u : 𝓗) (-Z) +
        ∫ r in (-Z)..η, (N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r) := by
  obtain ⟨hint, hflux⟩ := flat_flux ha hν1 hν2 V hV hK0 hK u heq hG hb (xx_mono N hη)
  have hpt : ∀ r, -Z ≤ r → N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r =
      (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
        ((ν * N.P ^ 2 : ℝ) : ℂ) := by
    intro r hr
    rw [W_eq_cpot hNa hNν (hq r hr)]
    simp only [wEta, fEta]
    rw [← xx_eq_xOf N]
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
  have hcongr : ∫ r in (-Z)..η, (N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r) =
      ∫ r in (-Z)..η, (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
          ((ν * N.P ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hη] at hr
    exact hpt r hr.1
  rw [hcongr, intervalIntegral.integral_div, hcv, hfl]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by linarith)
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [dEta, Complex.real_smul]
  push_cast
  field_simp
  ring

include hK in
/-- The Robin condition in `η`: `w'(-Z) = θ_c w(-Z)`. -/
theorem dEta_robin (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha)
    {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / N.P) :
    dEta ha ν N (u : 𝓗) (-Z) = N.θc * wEta ha ν N (u : 𝓗) (-Z) :=
  cold_robin ha hν1 hν2 V hV hK0 hK u heq hG hb hsupp hgc hgc1 hode hneu hgb N.hP.ne' hθ

include hK in
/-- **`M2`, classical form**: the restriction of `w = e^{-βx²}û` to `[-Z, ∞)` (in `η`) solves
the Robin problem `𝓕_z w = -w'' + Ww = f`, `w'(-Z) = θ_c w(-Z)`, with `w' ∈ L²(dη)`,
`w ∈ L²(W₀dη)`, `f ∈ L²(dη)`. -/
theorem scalar_robin_strong (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀ : Measurable G₀)
    (hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / N.P) :
    MemLp (dEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₁ ∧
      MemLp (wEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₂ ∧
      MemLp (fEta a ν N G₀) 2 (N.robin Z).μ₁ ∧
      (∀ η, -Z ≤ η → wEta ha ν N (u : 𝓗) η =
        wEta ha ν N (u : 𝓗) (-Z) + ∫ t in (-Z)..η, dEta ha ν N (u : 𝓗) t) ∧
      (∀ η, -Z ≤ η → dEta ha ν N (u : 𝓗) η = dEta ha ν N (u : 𝓗) (-Z) +
        ∫ r in (-Z)..η, (N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r)) ∧
      dEta ha ν N (u : 𝓗) (-Z) = N.θc * wEta ha ν N (u : 𝓗) (-Z) := by
  have hν0 : 0 < ν := by linarith
  have hG2 : MemLp G₀ 2 (ouMeasure a) := (Lp.memLp g).ae_eq hG
  exact ⟨memLp_dEta ha hν0 hν2 u hb, memLp_wEta ha hν0 hν2 hK hq u hb,
    memLp_fEta ha hν0 hν2 hG₀ hG2 hb, fun η hη => wEta_ftc ha u hb hη,
    fun η hη => (dEta_flux N ha hν1 hν2 V hV hK0 hK hNa hNν hq hb u heq hG hη).2,
    dEta_robin N ha hν1 hν2 V hV hK0 hK hb u heq hG hsupp hgc hgc1 hode hneu hgb hθ⟩

include hK in
/-- **`M2`, weak form**: the triple `(w', w, w(-Z))` is an element `p` of the form domain of the
native Robin problem `N.prob Z`, with continuous representative `w` on `[-Z, ∞)`, and
`𝔞_z(p, v) = ∫ f v` for every `v` in the form domain. -/
theorem scalar_robin (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀ : Measurable G₀)
    (hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / N.P) :
    ∃ p ∈ (N.prob Z).S.V, (∀ η, -Z ≤ η → rep p η = wEta ha ν N (u : 𝓗) η) ∧
      ∀ v ∈ (N.prob Z).S.V, bform (N.prob Z) p v =
        ∫ t, fEta a ν N G₀ t * (fn v : ℝ → ℂ) t ∂(N.prob Z).S.μ₁ := by
  obtain ⟨hd, hw, hf, hftc, hflux, hrob⟩ := scalar_robin_strong N ha hν1 hν2 V hV hK0 hK hNa hNν
    hq hb u heq hG hG₀ hsupp hgc hgc1 hode hneu hgb hθ
  set p : (N.robin Z).H := trip (hd.toLp _) (hw.toLp _) (wEta ha ν N (u : 𝓗) (-Z)) with hp
  have hrep : ∀ η, -Z ≤ η → rep p η = wEta ha ν N (u : 𝓗) η := by
    intro η hη
    rw [rep, hp, dw_mk, bv_mk, intervalIntegral_congr_μ₁ hd.coeFn_toLp le_rfl hη]
    exact (hftc η hη).symm
  have hmem : p ∈ (N.robin Z).V := by
    refine mem_V_of_ae ?_
    have h1 : ((fn p : Lp ℂ 2 (N.robin Z).μ₂) : ℝ → ℂ) =ᵐ[(N.robin Z).μ₁]
        wEta ha ν N (u : 𝓗) := by
      rw [hp, fn_mk]; exact μ₁_ac.ae_le hw.coeFn_toLp
    filter_upwards [h1, ae_gt_L (S := N.robin Z)] with t ht1 ht3
    rw [ht1, hrep t ht3.le]
  refine ⟨p, hmem, hrep, ?_⟩
  refine weak_of_strong (P := N.prob Z) hmem (Dp := dEta ha ν N (u : 𝓗)) (f := fEta a ν N G₀)
    hd.coeFn_toLp (fun t ht => ?_) (fun t ht => ?_) hrob hf
  · have ht' : -Z ≤ t := ht
    have e : ∫ r in (-Z)..t, (N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r) =
        ∫ r in (-Z)..t, (N.W r * rep p r - fEta a ν N G₀ r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht'] at hr
      show _ = N.W r * rep p r - fEta a ν N G₀ r
      rw [hrep r hr.1]
    have := hflux t ht'
    rw [e] at this
    exact this
  · refine (dEta_flux N ha hν1 hν2 V hV hK0 hK hNa hNν hq hb u heq hG ht).1.congr
      (fun r hr => ?_)
    rw [uIoc_of_le ht] at hr
    show N.W r * wEta ha ν N (u : 𝓗) r - fEta a ν N G₀ r =
      (N.prob Z).W r * rep p r - fEta a ν N G₀ r
    rw [hrep r hr.1.le]
    rfl

end M2

end ThermoBlowup.CutIdent
