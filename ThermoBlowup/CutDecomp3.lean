/-
# Task K (self-assigned), part 1: the bilinear symmetry of the scalar operator for the native weight

The scalar operator `T = ν∂² − ax∂ + V` (`commonOp`) is symmetric for the native weight
`m_ν = e^{−ax²/(2ν)} = s·m`, `s = e^{−2b₀x²}` (`sW`), not for the common weight `m = e^{−ax²/2}`.
For solutions `zu − Tu = f`, `zv − Tv = g` in the Hermite domain (sources `f = G_u`, `g = G_v`
a.e.):

* `bilin_flux` (the Wronskian flux): for `X ≥ 0`,
  `∫_0^X m_ν(v̂G_u − ûG_v) = ν m_ν(X)(û(X)v̂'(X) − v̂(X)û'(X))`;
* `bilinear_symm`: `∫_0^∞ m_ν v̂ G_u = ∫_0^∞ m_ν û G_v`, i.e. `∫m_ν(Φ_zf)g = ∫m_ν f(Φ_zg)`.

The proof uses the project's flux formula `mû' = ∫m𝒜u` (`scalar_flux`) twice with the product
rule, and the decay of `m(|û||v̂'| + |v̂||û'|)` along a sequence.
-/
import ThermoBlowup.CutDecomp2

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutDecomp

open SectorGreen AgmonScalar CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The weight ratio `s = m_ν/m = e^{−2b₀x²}`. -/
noncomputable def sW (a ν x : ℝ) : ℂ := (Real.exp (-(2 * gb₀ a ν * x ^ 2)) : ℂ)

lemma continuous_sW (a ν : ℝ) : Continuous (fun x => sW a ν x) := by unfold sW; fun_prop

lemma norm_sW_le (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) (x : ℝ) : ‖sW a ν x‖ ≤ 1 := by
  unfold sW
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have := gb₀_nonneg ha hν0 hν2
  have := sq_nonneg x
  nlinarith

lemma sW_ne_zero (a ν x : ℝ) : sW a ν x ≠ 0 := by
  unfold sW; exact_mod_cast (Real.exp_pos _).ne'

/-- `‖s m φψ‖ ≤ m|φ||ψ|`: the products of `L²(m)` functions against `m_ν` are integrable. -/
lemma integrableOn_sW_mul (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1) {φ ψ : ℝ → ℂ}
    (hφ : MemLp φ 2 (ouMeasure a)) (hψ : MemLp ψ 2 (ouMeasure a)) :
    IntegrableOn (fun x => sW a ν x * (ouW a x : ℂ) * (φ x * ψ x)) (Ioi 0) := by
  have hdom := integrableOn_ouW_mul ha (hφ.norm.integrable_mul hψ.norm)
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun x => ?_)
  · exact (((continuous_sW a ν).mul (Complex.continuous_ofReal.comp
      (continuous_ouW a))).aestronglyMeasurable).mul
      ((hφ.aestronglyMeasurable.mono_ac (ouMeasure_ac a)).mul
        (hψ.aestronglyMeasurable.mono_ac (ouMeasure_ac a)))
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ouW_pos a x)]
    have h1 := norm_sW_le ha hν0 hν2 x
    show ‖sW a ν x‖ * ouW a x * (‖φ x‖ * ‖ψ x‖) ≤ ouW a x * (‖φ x‖ * ‖ψ x‖)
    have := ouW_pos a x
    have h2 : 0 ≤ ‖φ x‖ * ‖ψ x‖ := by positivity
    have h3 : 0 ≤ ouW a x * (‖φ x‖ * ‖ψ x‖) := by positivity
    nlinarith

/-- The algebra of the Wronskian flux. -/
lemma bilin_alg {ν x s m Vx : ℝ} (hν : ν ≠ 0) (z Gu Gv U U' W W' : ℂ) :
    (s : ℂ) * (U' + ((-(2 * (2 * gb₀ a ν) * x)) : ℝ) * U) * ((m : ℂ) * W') +
        (s : ℂ) * U * ((m : ℂ) * ((ν : ℂ)⁻¹ * (z * W - Gv + (((1 - ν) * a * x : ℝ) : ℂ) * W' -
          (Vx : ℂ) * W))) -
      ((s : ℂ) * (W' + ((-(2 * (2 * gb₀ a ν) * x)) : ℝ) * W) * ((m : ℂ) * U') +
        (s : ℂ) * W * ((m : ℂ) * ((ν : ℂ)⁻¹ * (z * U - Gu + (((1 - ν) * a * x : ℝ) : ℂ) * U' -
          (Vx : ℂ) * U)))) =
      (s : ℂ) * (m : ℂ) * (W * Gu - U * Gv) / (ν : ℂ) := by
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  unfold gb₀
  push_cast
  field_simp
  ring

section Bilinear

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- `P_u = s û`. -/
noncomputable def sP (ν : ℝ) (u : 𝓗) (x : ℝ) : ℂ := sW a ν x * ouRep ha u x

/-- `P_u' = s(û' − 4b₀xû)`. -/
noncomputable def sPd (ν : ℝ) (u : 𝓗) (x : ℝ) : ℂ :=
  sW a ν x * (ouRepD ha u x + ((-(2 * (2 * gb₀ a ν) * x)) : ℝ) * ouRep ha u x)

lemma hasDerivAt_sP (u : ouDomain ha) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sP ha ν (u : 𝓗)) (sPd ha ν (u : 𝓗) t) t := by
  have h1 := hasDerivAt_expneg (2 * gb₀ a ν) t
  have h2 := (ouRep_domain ha u).2.2.1 t ht
  refine (h1.mul h2).congr_deriv ?_
  unfold sPd sW; push_cast; ring

lemma continuousOn_sP (u : ouDomain ha) : ContinuousOn (sP ha ν (u : 𝓗)) (Ici 0) :=
  (continuous_sW a ν).continuousOn.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1

lemma continuousOn_sPd (u : ouDomain ha) : ContinuousOn (sPd ha ν (u : 𝓗)) (Ici 0) := by
  have c1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  have c2 := (ouRep_domain ha u).1
  exact (continuous_sW a ν).continuousOn.mul (c2.add ((by fun_prop : Continuous fun x : ℝ =>
    (((-(2 * (2 * gb₀ a ν) * x)) : ℝ) : ℂ)).continuousOn.mul c1))

lemma sP_ftc (u : ouDomain ha) {r : ℝ} (hr : 0 ≤ r) :
    sP ha ν (u : 𝓗) r = sP ha ν (u : 𝓗) 0 + ∫ t in (0 : ℝ)..r, sPd ha ν (u : 𝓗) t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    ((continuousOn_sP ha u).mono Icc_subset_Ici_self) (fun t ht => hasDerivAt_sP ha u ht.1)
    (ContinuousOn.intervalIntegrable_of_Icc hr ((continuousOn_sPd ha u).mono Icc_subset_Ici_self))]
  ring

include hν1 hK in
/-- **The Wronskian flux** `∫_0^X m_ν(v̂G_u − ûG_v) = ν m_ν(X)(ûv̂' − v̂û')(X)`. -/
theorem bilin_flux (u v : ouDomain ha) {z : ℂ} {f g : 𝓗} {Gu Gv : ℝ → ℂ}
    (hequ : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = f)
    (heqv : z • (v : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK v = g)
    (hGu : (f : ℝ → ℂ) =ᵐ[ouMeasure a] Gu) (hGv : (g : ℝ → ℂ) =ᵐ[ouMeasure a] Gv)
    {X : ℝ} (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, sW a ν x * (ouW a x : ℂ) * (ouRep ha v x * Gu x - ouRep ha u x * Gv x) =
      (ν : ℂ) * (sW a ν X * (ouW a X : ℂ) *
        (ouRep ha u X * ouRepD ha v X - ouRep ha v X * ouRepD ha u X)) := by
  have hν : ν ≠ 0 := by linarith
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hsub : Icc 0 X ⊆ Ici 0 := Icc_subset_Ici_self
  have hF : ∀ (w : ouDomain ha) (h : 𝓗) (G : ℝ → ℂ),
      z • (w : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK w = h → (h : ℝ → ℂ) =ᵐ[ouMeasure a] G →
      (∀ r ∈ Icc 0 X, (fun x => (ouW a x : ℂ) * ouRepD ha w x) r =
        (fun x => (ouW a x : ℂ) * ouRepD ha w x) 0 +
          ∫ t in (0 : ℝ)..r, (ouW a t : ℂ) * Asrc ha ν V w z G t) ∧
      IntervalIntegrable (fun t => (ouW a t : ℂ) * Asrc ha ν V w z G t) volume 0 X ∧
      ContinuousOn (fun x => (ouW a x : ℂ) * ouRepD ha w x) (Icc 0 X) := by
    intro w h G hw hG
    refine ⟨fun r hr => ?_, (scalar_flux ha hν1 hν2 V hV hK0 hK w hw hG hX).1, ?_⟩
    · simp only [(ouRep_domain ha w).2.1, mul_zero, zero_add]
      exact (scalar_flux ha hν1 hν2 V hV hK0 hK w hw hG hr.1).2
    · exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul
        (ouRep_domain ha w).1).mono hsub
  obtain ⟨hFu1, hFu2, hFu3⟩ := hF u f Gu hequ hGu
  obtain ⟨hFv1, hFv2, hFv3⟩ := hF v g Gv heqv hGv
  have hPdu : IntegrableOn (sPd ha ν (u : 𝓗)) (Ioc 0 X) :=
    (((continuousOn_sPd ha u).mono hsub).integrableOn_Icc (μ := volume)).mono_set
      Ioc_subset_Icc_self
  have hPdv : IntegrableOn (sPd ha ν (v : 𝓗)) (Ioc 0 X) :=
    (((continuousOn_sPd ha v).mono hsub).integrableOn_Icc (μ := volume)).mono_set
      Ioc_subset_Icc_self
  have P1 := prod_rule (m := sP ha ν (u : 𝓗)) (m' := sPd ha ν (u : 𝓗))
    (G := fun x => (ouW a x : ℂ) * ouRepD ha v x)
    (w := fun t => (ouW a t : ℂ) * Asrc ha ν V v z Gv t) hX (fun r hr => sP_ftc ha u hr.1) hFv1
    hPdu ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp hFv2)
    ((continuousOn_sP ha u).mono hsub) hFv3
  have P2 := prod_rule (m := sP ha ν (v : 𝓗)) (m' := sPd ha ν (v : 𝓗))
    (G := fun x => (ouW a x : ℂ) * ouRepD ha u x)
    (w := fun t => (ouW a t : ℂ) * Asrc ha ν V u z Gu t) hX (fun r hr => sP_ftc ha v hr.1) hFu1
    hPdv ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp hFu2)
    ((continuousOn_sP ha v).mono hsub) hFu3
  have hI1 : IntervalIntegrable (fun r => sPd ha ν (u : 𝓗) r * ((ouW a r : ℂ) * ouRepD ha v r) +
      sP ha ν (u : 𝓗) r * ((ouW a r : ℂ) * Asrc ha ν V v z Gv r)) volume 0 X :=
    (ContinuousOn.intervalIntegrable_of_Icc hX (((continuousOn_sPd ha u).mono hsub).mul hFv3)).add
      (hFv2.continuousOn_mul (by rw [uIcc_of_le hX]; exact (continuousOn_sP ha u).mono hsub))
  have hI2 : IntervalIntegrable (fun r => sPd ha ν (v : 𝓗) r * ((ouW a r : ℂ) * ouRepD ha u r) +
      sP ha ν (v : 𝓗) r * ((ouW a r : ℂ) * Asrc ha ν V u z Gu r)) volume 0 X :=
    (ContinuousOn.intervalIntegrable_of_Icc hX (((continuousOn_sPd ha v).mono hsub).mul hFu3)).add
      (hFu2.continuousOn_mul (by rw [uIcc_of_le hX]; exact (continuousOn_sP ha v).mono hsub))
  have hpt : ∀ x, sW a ν x * (ouW a x : ℂ) * (ouRep ha v x * Gu x - ouRep ha u x * Gv x) =
      (ν : ℂ) * ((sPd ha ν (u : 𝓗) x * ((ouW a x : ℂ) * ouRepD ha v x) +
        sP ha ν (u : 𝓗) x * ((ouW a x : ℂ) * Asrc ha ν V v z Gv x)) -
      (sPd ha ν (v : 𝓗) x * ((ouW a x : ℂ) * ouRepD ha u x) +
        sP ha ν (v : 𝓗) x * ((ouW a x : ℂ) * Asrc ha ν V u z Gu x))) := by
    intro x
    have h := bilin_alg (a := a) (ν := ν) (x := x) (s := Real.exp (-(2 * gb₀ a ν * x ^ 2)))
      (m := ouW a x) (Vx := V x) hν z (Gu x) (Gv x) (ouRep ha u x) (ouRepD ha u x)
      (ouRep ha v x) (ouRepD ha v x)
    rw [eq_div_iff hνc] at h
    simp only [sPd, sP, sW, Asrc]
    linear_combination -h
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hI1 hI2, P1, P2]
  simp only [sP, (ouRep_domain ha u).2.1, (ouRep_domain ha v).2.1, mul_zero, sub_zero]
  ring

include hν1 hK in
/-- **The bilinear symmetry** `∫_0^∞ m_ν v̂ G_u = ∫_0^∞ m_ν û G_v`. -/
theorem bilinear_symm (u v : ouDomain ha) {z : ℂ} {f g : 𝓗} {Gu Gv : ℝ → ℂ}
    (hequ : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = f)
    (heqv : z • (v : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK v = g)
    (hGu : (f : ℝ → ℂ) =ᵐ[ouMeasure a] Gu) (hGv : (g : ℝ → ℂ) =ᵐ[ouMeasure a] Gv) :
    ∫ x in Ioi 0, sW a ν x * (ouW a x : ℂ) * (ouRep ha v x * Gu x) =
      ∫ x in Ioi 0, sW a ν x * (ouW a x : ℂ) * (ouRep ha u x * Gv x) := by
  have hν0 : 0 < ν := by linarith
  have hGu2 : MemLp Gu 2 (ouMeasure a) := (Lp.memLp f).ae_eq hGu
  have hGv2 : MemLp Gv 2 (ouMeasure a) := (Lp.memLp g).ae_eq hGv
  have hA := integrableOn_sW_mul ha hν0 hν2 (memLp_ouRep ha v) hGu2
  have hB := integrableOn_sW_mul ha hν0 hν2 (memLp_ouRep ha u) hGv2
  have hD : IntegrableOn (fun x => sW a ν x * (ouW a x : ℂ) *
      (ouRep ha v x * Gu x - ouRep ha u x * Gv x)) (Ioi 0) :=
    IntegrableOn.congr_fun (hA.sub hB) (fun x _ => by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hQ : IntegrableOn (fun X => (ν : ℂ) * (sW a ν X * (ouW a X : ℂ) *
      (ouRep ha u X * ouRepD ha v X - ouRep ha v X * ouRepD ha u X))) (Ioi 0) := by
    have h1 := integrableOn_sW_mul ha hν0 hν2 (memLp_ouRep ha u) (ouRepD_L2 ha v).1
    have h2 := integrableOn_sW_mul ha hν0 hν2 (memLp_ouRep ha v) (ouRepD_L2 ha u).1
    exact IntegrableOn.congr_fun ((h1.sub h2).const_mul (ν : ℂ))
      (fun x _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  set Λ := ∫ x in Ioi 0, sW a ν x * (ouW a x : ℂ) *
    (ouRep ha v x * Gu x - ouRep ha u x * Gv x) with hΛ
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hD tendsto_id
  have hΛ0 : Λ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ‖ / 2 := by positivity
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) (‖Λ‖ / 2) hpos
    obtain ⟨X, hX1, hX2, hX3⟩ := exists_small_of_integrableOn hQ (ε := ‖Λ‖ / 4)
      (by positivity) (max X₁ 0)
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm, id, bilin_flux ha hν1 hν2 V hV hK0 hK u v hequ heqv hGu hGv hX2.le] at h1
    set q := (ν : ℂ) * (sW a ν X * (ouW a X : ℂ) *
      (ouRep ha u X * ouRepD ha v X - ouRep ha v X * ouRepD ha u X))
    have h2 : ‖Λ‖ ≤ ‖q - Λ‖ + ‖q‖ := by
      calc ‖Λ‖ = ‖-(q - Λ) + q‖ := by ring_nf
        _ ≤ ‖-(q - Λ)‖ + ‖q‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  have e : Λ = (∫ x in Ioi 0, sW a ν x * (ouW a x : ℂ) * (ouRep ha v x * Gu x)) -
      ∫ x in Ioi 0, sW a ν x * (ouW a x : ℂ) * (ouRep ha u x * Gv x) := by
    rw [hΛ, ← integral_sub hA hB]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
  rw [hΛ0] at e
  linear_combination -e

end Bilinear

end ThermoBlowup.CutDecomp
