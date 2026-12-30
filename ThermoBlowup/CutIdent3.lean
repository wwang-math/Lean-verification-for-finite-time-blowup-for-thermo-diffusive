/-
# Task I, part 3: the scalar resolvent equation in flux form, and the flat gauge

For `u` in the Hermite domain with `zu - Tu = g` (`T = ν∂² - ax∂ + V`, the project's `commonOp`;
for `u = Φ_z g` this is `ScalarData.inv_eq`), and an explicit representative `G₀` of `g`:

* `gen_ae`: `𝒜₁u = ν⁻¹(zû - G₀ + (1 - ν)axû' - Vû)` a.e. (`A_src`);
* `scalar_flux`: `m(x)û'(x) = ∫_0^x m A_src` (the project's flux formula `ouRep_domain`), with the
  integrand interval-integrable;
* `flat_flux` (**the flat flux identity**): with `β = a/(4ν)`, `ŵ = e^{-βx²}û`,
  `ŵ' = e^{-βx²}(û' - 2βxû)` (`flatW`, `flatD`) and `c = a²x²/(4ν) - a/2 + z - V`,
  `νŵ'(x) - νŵ'(x₀) = ∫_{x₀}^x (cŵ - e^{-βt²}G₀)` for `0 ≤ x₀ ≤ x`. This is the integrated form of
  `-νŵ'' + cŵ = e^{-βx²}G₀`, i.e. of the operator identity of `gauge_operator`.
* `flatW_ftc`: `ŵ(x) - ŵ(x₀) = ∫_{x₀}^x ŵ'`.
-/
import ThermoBlowup.CutIdent2
import ThermoBlowup.FuelClassical

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Elementary facts -/

lemma ae_Ioi_of_ouMeasure {p : ℝ → Prop} (h : ∀ᵐ t ∂(ouMeasure a), p t) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), p t := (ouMeasure_ac a).ae_le h

/-- Integrability against `m dx` on `(0, x]` as integrability of `m·F`. -/
lemma integrableOn_ouW_mul_of {Fn : ℝ → ℂ} {x : ℝ}
    (hF : Integrable Fn ((ouMeasure a).restrict (Ioc 0 x))) :
    IntegrableOn (fun t => (ouW a t : ℂ) * Fn t) (Ioc 0 x) := by
  unfold ouMeasure at hF
  rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x ⊆ Ioi 0),
    integrable_withDensity_iff_integrable_smul' (measurable_ouDensity a)
      (ae_of_all _ fun t => ENNReal.ofReal_lt_top)] at hF
  refine hF.congr (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos a t).le, Complex.real_smul]

/-- `L²(m)` functions are integrable on `(0, x]` against `m dx`. -/
lemma integrableOn_ouW_mul_Lp (ha : 0 < a) (F : 𝓗) (x : ℝ) :
    IntegrableOn (fun t => (ouW a t : ℂ) * (F : ℝ → ℂ) t) (Ioc 0 x) := by
  have hfin : ouMeasure a (Ioc 0 x) < ∞ := lt_top_iff_ne_top.mpr (ouMeasure_Ioc_ne_top ha.le x)
  have : IsFiniteMeasure ((ouMeasure a).restrict (Ioc 0 x)) := isFiniteMeasure_restrict.mpr hfin.ne
  exact integrableOn_ouW_mul_of (((Lp.memLp F).restrict (Ioc 0 x)).integrable one_le_two)

section Flux

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- The source of the flux: `A_src = ν⁻¹(zû - G₀ + (1 - ν)axû' - Vû)`. -/
noncomputable def Asrc (ν : ℝ) (V : ℝ → ℝ) (u : 𝓗) (z : ℂ) (G₀ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (ν : ℂ)⁻¹ * (z * ouRep ha u t - G₀ t + (((1 - ν) * a * t : ℝ) : ℂ) * ouRepD ha u t -
    (V t : ℂ) * ouRep ha u t)

include hν1 in
/-- **The equation pointwise**: `𝒜₁u = A_src` a.e. -/
theorem gen_ae (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) :
    (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] Asrc ha ν V (u : 𝓗) z G₀ := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hform := mem_formDomain_of_ouDomain ha u
  have hgen : ouGen ha u = (ν : ℂ)⁻¹ • (z • (u : 𝓗) - g +
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : 𝓗)) := by
    have e1 := commonOp_eq_dil ha hν1 hν2 hV hK0 hK u
    have e2 : (ν : ℂ) • ouGen ha u = z • (u : 𝓗) - g + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u -
        mulOp V hV hK0 hK (u : 𝓗) := by
      rw [← heq, e1]; abel
    rw [← e2, smul_smul, inv_mul_cancel₀ hν, one_smul]
  rw [hgen]
  filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (z • (u : 𝓗) - g +
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : 𝓗)),
    Lp.coeFn_sub (z • (u : 𝓗) - g + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u)
      (mulOp V hV hK0 hK (u : 𝓗)),
    Lp.coeFn_add (z • (u : 𝓗) - g) ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u),
    Lp.coeFn_sub (z • (u : 𝓗)) g, Lp.coeFn_smul z (u : 𝓗),
    Lp.coeFn_smul ((((1 - ν) * a : ℝ) : ℂ)) (dilOp ha u), dilOp_ae ha u,
    mulOp_ae V hV hK0 hK (u : 𝓗), (ouRep_spec ha hform).2.1, hG]
    with t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.sub_apply, h5,
    Pi.smul_apply, h6, Pi.smul_apply, h7, h8, h9, h10]
  simp only [smul_eq_mul, Asrc]
  push_cast
  ring

include hν1 in
/-- **The scalar flux**: `m(x)û'(x) = ∫_0^x m A_src` for `x ≥ 0`, and the integrand is
interval-integrable. -/
theorem scalar_flux (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t => (ouW a t : ℂ) * Asrc ha ν V (u : 𝓗) z G₀ t) volume 0 x ∧
      (ouW a x : ℂ) * ouRepD ha u x =
        ∫ t in (0 : ℝ)..x, (ouW a t : ℂ) * Asrc ha ν V (u : 𝓗) z G₀ t := by
  have hae := gen_ae ha hν1 hν2 V hV hK0 hK u heq hG
  have hae' : ∀ᵐ t ∂volume, t ∈ Ι 0 x → (ouW a t : ℂ) * (ouGen ha u : ℝ → ℂ) t =
      (ouW a t : ℂ) * Asrc ha ν V (u : 𝓗) z G₀ t := by
    have h1 := (ae_restrict_iff' measurableSet_Ioi).mp (ae_Ioi_of_ouMeasure hae)
    filter_upwards [h1] with t ht htI
    rw [uIoc_of_le hx] at htI
    rw [ht htI.1]
  have hint : IntervalIntegrable (fun t => (ouW a t : ℂ) * (ouGen ha u : ℝ → ℂ) t) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (integrableOn_ouW_mul_Lp ha _ x)
  refine ⟨hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae'), ?_⟩
  rw [(ouRep_domain ha u).2.2.2 x hx, setIntegral_ouMeasure_Ioc hx]
  exact intervalIntegral.integral_congr_ae hae'

/-! ### The flat gauge -/

/-- `ŵ = e^{-βx²}û`. -/
noncomputable def flatW (ν : ℝ) (u : 𝓗) (t : ℝ) : ℂ :=
  (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * ouRep ha u t

/-- `ŵ' = e^{-βx²}(û' - 2βxû)`. -/
noncomputable def flatD (ν : ℝ) (u : 𝓗) (t : ℝ) : ℂ :=
  (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * (ouRepD ha u t - ((2 * gβ a ν * t : ℝ) : ℂ) * ouRep ha u t)

/-- The flat potential `c = a²x²/(4ν) - a/2 + z - V`. -/
noncomputable def cpot (a ν : ℝ) (V : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((a ^ 2 * t ^ 2 / (4 * ν) - a / 2 : ℝ) : ℂ) + z - (V t : ℂ)

lemma hasDerivAt_expneg (β t : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (-(β * t ^ 2)) : ℂ))
      ((Real.exp (-(β * t ^ 2)) : ℂ) * ((-(2 * β * t) : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(β * t ^ 2)) (-(β * (2 * t))) t := by
    have h0 := ((hasDerivAt_pow 2 t).const_mul β).neg
    convert h0 using 1
    norm_num
  refine (h1.exp.ofReal_comp).congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_flatW (u : ouDomain ha) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (flatW ha ν (u : 𝓗)) (flatD ha ν (u : 𝓗) t) t := by
  have h1 := hasDerivAt_expneg (gβ a ν) t
  have h2 := (ouRep_domain ha u).2.2.1 t ht
  refine (h1.mul h2).congr_deriv ?_
  unfold flatD; push_cast; ring

lemma continuousOn_flatW (u : ouDomain ha) : ContinuousOn (flatW ha ν (u : 𝓗)) (Ici 0) :=
  (by fun_prop : Continuous fun t : ℝ => (Real.exp (-(gβ a ν * t ^ 2)) : ℂ)).continuousOn.mul
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1

lemma continuousOn_flatD (u : ouDomain ha) : ContinuousOn (flatD ha ν (u : 𝓗)) (Ici 0) := by
  have c1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  have c2 := (ouRep_domain ha u).1
  exact (by fun_prop : Continuous fun t : ℝ => (Real.exp (-(gβ a ν * t ^ 2)) : ℂ)).continuousOn.mul
    (c2.sub ((by fun_prop : Continuous fun t : ℝ => ((2 * gβ a ν * t : ℝ) : ℂ)).continuousOn.mul c1))

lemma flatD_zero (u : ouDomain ha) : flatD ha ν (u : 𝓗) 0 = 0 := by
  simp [flatD, (ouRep_domain ha u).2.1]

/-- `ŵ(x) - ŵ(x₀) = ∫_{x₀}^x ŵ'` for `0 ≤ x₀ ≤ x`. -/
theorem flatW_ftc (u : ouDomain ha) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) :
    flatW ha ν (u : 𝓗) x = flatW ha ν (u : 𝓗) x₀ + ∫ t in x₀..x, flatD ha ν (u : 𝓗) t := by
  have hsub : Icc x₀ x ⊆ Ici 0 := fun t ht => hx₀.trans ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    ((continuousOn_flatW ha u).mono hsub)
    (fun t ht => hasDerivAt_flatW ha u (lt_of_le_of_lt hx₀ ht.1))
    (ContinuousOn.intervalIntegrable_of_Icc hx ((continuousOn_flatD ha u).mono hsub))]
  ring

/-! ### The flat flux identity -/

lemma exp_mul_ouW (β t : ℝ) : Real.exp ((a / 2 - β) * t ^ 2) * ouW a t = Real.exp (-(β * t ^ 2)) := by
  rw [ouW, ← Real.exp_add]; ring_nf

/-- The algebra behind the flat flux identity. -/
lemma flat_integrand_alg {ν t E m e Vt : ℝ} (hν : ν ≠ 0) (hEm : E * m = e) (z G U U' : ℂ) :
    ((ν * (a - 2 * (a / (4 * ν))) * t * E : ℝ) : ℂ) * ((m : ℂ) * U') +
      ((ν * E : ℝ) : ℂ) * ((m : ℂ) * ((ν : ℂ)⁻¹ * (z * U - G + (((1 - ν) * a * t : ℝ) : ℂ) * U' -
        (Vt : ℂ) * U))) -
      (((a / 2 : ℝ) : ℂ) * ((e : ℂ) * U) +
        ((a / 2 * t : ℝ) : ℂ) * ((e : ℂ) * (U' - ((2 * (a / (4 * ν)) * t : ℝ) : ℂ) * U))) =
    ((((a ^ 2 * t ^ 2 / (4 * ν) - a / 2 : ℝ) : ℂ) + z - (Vt : ℂ)) * ((e : ℂ) * U) - (e : ℂ) * G) := by
  rw [← hEm]
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  push_cast
  field_simp
  ring

lemma flatD_eq (ν t : ℝ) (hν : ν ≠ 0) (u : 𝓗) :
    (ν : ℂ) * flatD ha ν u t = ((ν * Real.exp ((a / 2 - gβ a ν) * t ^ 2) : ℝ) : ℂ) *
      ((ouW a t : ℂ) * ouRepD ha u t) - ((a / 2 * t : ℝ) : ℂ) * flatW ha ν u t := by
  have h1 : Real.exp ((a / 2 - gβ a ν) * t ^ 2) * ouW a t = Real.exp (-(gβ a ν * t ^ 2)) :=
    exp_mul_ouW _ t
  have h2 : (2 * gβ a ν * ν : ℝ) = a / 2 := by unfold gβ; field_simp; ring
  have h3 : ((ν * Real.exp ((a / 2 - gβ a ν) * t ^ 2) : ℝ) : ℂ) * ((ouW a t : ℂ) * ouRepD ha u t)
      = (ν : ℂ) * ((Real.exp (-(gβ a ν * t ^ 2)) : ℝ) : ℂ) * ouRepD ha u t := by
    rw [← h1]; push_cast; ring
  have h4 : ((a / 2 * t : ℝ) : ℂ) = (ν : ℂ) * ((2 * gβ a ν * t : ℝ) : ℂ) := by
    rw [show (a / 2 * t : ℝ) = ν * (2 * gβ a ν * t) by rw [← h2]; ring, Complex.ofReal_mul]
  unfold flatD flatW
  rw [h3, h4]
  ring

include hν1 in
/-- **The flat flux identity**: `νŵ'(x) - νŵ'(x₀) = ∫_{x₀}^x (cŵ - e^{-βt²}G₀)` for
`0 ≤ x₀ ≤ x`, with the integrand interval-integrable. -/
theorem flat_flux (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t => cpot a ν V z t * flatW ha ν (u : 𝓗) t -
        (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * G₀ t) volume x₀ x ∧
      (ν : ℂ) * flatD ha ν (u : 𝓗) x - (ν : ℂ) * flatD ha ν (u : 𝓗) x₀ =
        ∫ t in x₀..x, (cpot a ν V z t * flatW ha ν (u : 𝓗) t -
          (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * G₀ t) := by
  have hν : ν ≠ 0 := by linarith
  set β := gβ a ν with hβ
  set Fsrc := fun t => (ouW a t : ℂ) * Asrc ha ν V (u : 𝓗) z G₀ t with hFsrc
  set F := fun t => (ouW a t : ℂ) * ouRepD ha u t with hF
  set s := fun t : ℝ => ((ν * Real.exp ((a / 2 - β) * t ^ 2) : ℝ) : ℂ) with hs
  set s' := fun t : ℝ => ((ν * (a - 2 * β) * t * Real.exp ((a / 2 - β) * t ^ 2) : ℝ) : ℂ) with hs'
  -- the flux on `[x₀, x]`
  obtain ⟨hi0, hf0⟩ := scalar_flux ha hν1 hν2 V hV hK0 hK u heq hG hx₀
  obtain ⟨hix, hfx⟩ := scalar_flux ha hν1 hν2 V hV hK0 hK u heq hG (hx₀.trans hx)
  have hFr : ∀ r ∈ Icc x₀ x, F r = F x₀ + ∫ t in x₀..r, Fsrc t := by
    intro r hr
    obtain ⟨hir, hfr⟩ := scalar_flux ha hν1 hν2 V hV hK0 hK u heq hG (hx₀.trans hr.1)
    simp only [hF, hFsrc]
    rw [hfr, hf0, ← intervalIntegral.integral_interval_sub_left hir hi0]
    ring
  have hFsrcI : IntegrableOn Fsrc (Ioc x₀ x) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx₀.trans hx)).mp hix
    exact this.mono_set (Ioc_subset_Ioc_left hx₀)
  -- `s` and its derivative
  have hsd : ∀ t, HasDerivAt s (s' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (a / 2 - β) * t ^ 2) ((a / 2 - β) * (2 * t)) t := by
      have h0 := (hasDerivAt_pow 2 t).const_mul (a / 2 - β)
      convert h0 using 1; norm_num
    have h2 := ((h1.exp).const_mul ν).ofReal_comp
    refine h2.congr_deriv ?_
    simp only [hs']; push_cast; ring
  have hs'c : Continuous s' := by simp only [hs']; fun_prop
  have hsr : ∀ r ∈ Icc x₀ x, s r = s x₀ + ∫ t in x₀..r, s' t := by
    intro r _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsd t)
      (hs'c.intervalIntegrable _ _)]
    ring
  have hsc : Continuous s := by simp only [hs]; fun_prop
  have hFc : ContinuousOn F (Icc x₀ x) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul
      (ouRep_domain ha u).1).mono fun t ht => hx₀.trans ht.1
  have hpr := prod_rule hx hsr hFr (hs'c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hFsrcI
    hsc.continuousOn hFc
  -- the FTC for `(a/2)tŵ`
  set Q := fun t : ℝ => ((a / 2 * t : ℝ) : ℂ) * flatW ha ν (u : 𝓗) t with hQ
  set Q' := fun t : ℝ => ((a / 2 : ℝ) : ℂ) * flatW ha ν (u : 𝓗) t +
    ((a / 2 * t : ℝ) : ℂ) * flatD ha ν (u : 𝓗) t with hQ'
  have hQc : ContinuousOn Q' (Icc x₀ x) := by
    have c1 := (continuousOn_flatW (ν := ν) ha u).mono fun t (ht : t ∈ Icc x₀ x) => hx₀.trans ht.1
    have c2 := (continuousOn_flatD (ν := ν) ha u).mono fun t (ht : t ∈ Icc x₀ x) => hx₀.trans ht.1
    exact (continuousOn_const.mul c1).add
      ((by fun_prop : Continuous fun t : ℝ => ((a / 2 * t : ℝ) : ℂ)).continuousOn.mul c2)
  have hQftc : ∫ t in x₀..x, Q' t = Q x - Q x₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx ?_ (fun t ht => ?_)
      (ContinuousOn.intervalIntegrable_of_Icc hx hQc)
    · exact ((by fun_prop : Continuous fun t : ℝ => ((a / 2 * t : ℝ) : ℂ)).continuousOn.mul
        ((continuousOn_flatW (ν := ν) ha u).mono fun t (ht : t ∈ Icc x₀ x) => hx₀.trans ht.1))
    · have h1 : HasDerivAt (fun t : ℝ => ((a / 2 * t : ℝ) : ℂ)) ((a / 2 : ℝ) : ℂ) t := by
        have := ((hasDerivAt_id t).const_mul (a / 2)).ofReal_comp
        simpa using this
      have h2 := hasDerivAt_flatW (ν := ν) ha u (lt_of_le_of_lt hx₀ ht.1)
      refine (h1.mul h2).congr_deriv ?_
      simp only [hQ']
  -- the pointwise identity of the integrands
  have hpt : ∀ t, s' t * F t + s t * Fsrc t - Q' t =
      cpot a ν V z t * flatW ha ν (u : 𝓗) t - (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * G₀ t := by
    intro t
    have hEm := exp_mul_ouW (a := a) β t
    have := flat_integrand_alg (a := a) (t := t) (Vt := V t) hν hEm z (G₀ t) (ouRep ha u t)
      (ouRepD ha u t)
    simp only [hs', hs, hF, hFsrc, hQ', Asrc, flatW, flatD, cpot, hβ, gβ] at this ⊢
    exact this
  -- integrability and the final computation
  have hI1 : IntervalIntegrable (fun t => s' t * F t + s t * Fsrc t) volume x₀ x := by
    have h1 : IntervalIntegrable (fun t => s' t * F t) volume x₀ x :=
      ContinuousOn.intervalIntegrable_of_Icc hx (hs'c.continuousOn.mul hFc)
    have h2 : IntervalIntegrable (fun t => s t * Fsrc t) volume x₀ x :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hFsrcI).continuousOn_mul
        (by rw [uIcc_of_le hx]; exact hsc.continuousOn)
    exact h1.add h2
  have hI2 : IntervalIntegrable Q' volume x₀ x := ContinuousOn.intervalIntegrable_of_Icc hx hQc
  have hint : IntervalIntegrable (fun t => cpot a ν V z t * flatW ha ν (u : 𝓗) t -
      (Real.exp (-(gβ a ν * t ^ 2)) : ℂ) * G₀ t) volume x₀ x :=
    (hI1.sub hI2).congr (fun t _ => hpt t)
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_sub hI1 hI2,
    hpr, hQftc, flatD_eq ha ν x hν, flatD_eq ha ν x₀ hν]
  simp only [hs, hF, hQ, hβ]
  ring

end Flux

end ThermoBlowup.CutIdent
