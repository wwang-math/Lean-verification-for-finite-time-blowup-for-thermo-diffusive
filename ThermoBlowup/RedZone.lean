/-
Copyright (c) 2026. All rights reserved.

# The exact zone identity of the low-annulus reduction (`lowv4:reduction`)

For sources `G = g`, `F = f` (continuous, vanishing on the cold interval `[0, x_c]`), with
`u = Φ_zG` and `φ = Γ_{z̄}F`,

`⟨F, Γ_z(G - Eu)⟩ = ν⟨F, u⟩ + νm(x_c)(φ̄u' - uφ̄')(x_c) - (1 - ν)ax_c m(x_c)φ̄(x_c)u(x_c)`
`  - ∫_0^{x_c} mφ̄Eu + ∫_{x_c}^∞ m u k(φ)`

(`zone_identity`): the bracket identity, the symmetry of the thermal resolvent, and the cold and
hot parts of `RedIdentity.lean`, with the classical representatives of the Hermite realization.
-/
import ThermoBlowup.RedFuelEnergy

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Zone

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `L²(m)` functions give integrable `m|f|²` on `(0, ∞)`. -/
lemma memLp_ouW_sq {f : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure a)) :
    IntegrableOn (fun x => ouW a x * ‖f x‖ ^ 2) (Ioi 0) := by
  have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  unfold ouMeasure at h
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]
  ring

/-- The `L²` facts of a domain element on `(x_c, ∞)`. -/
lemma domain_sq_facts (ha : 0 < a) (u : ouDomain ha) {xc : ℝ} (hxc : 0 ≤ xc) :
    IntegrableOn (fun x => ouW a x * ‖ouRep ha (u : 𝓗) x‖ ^ 2) (Ioi xc) ∧
      IntegrableOn (fun x => ouW a x * ‖ouRepD ha u x‖ ^ 2) (Ioi xc) ∧
      IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ouRep ha (u : 𝓗) x‖ ^ 2) (Ioi xc) := by
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hsub : Ioi xc ⊆ Ioi 0 := Ioi_subset_Ioi hxc
  have h1 : MemLp (ouRep ha (u : 𝓗)) 2 (ouMeasure a) :=
    (Lp.memLp (u : 𝓗)).ae_eq hrep.2.1
  refine ⟨(memLp_ouW_sq h1).mono_set hsub, (memLp_ouW_sq (ouRepD_L2 ha u).1).mono_set hsub,
    (memLp_ouW_sq (ouRep_moment_L2 ha u).1).mono_set hsub⟩

/-- **The exact zone identity.** -/
theorem zone_identity (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm ME : Mult} {μ : ℝ}
    (hVE : ∀ x, Vm.f x = μ - ME.f x) (hVc : Continuous Vm.f) (hEc : Continuous ME.f)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    {G F : 𝓗} {g f : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    (hf : ContinuousOn f (Ici 0)) (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f)
    {xc : ℝ} (hxc : 0 < xc) (hg0 : ∀ x ∈ Icc 0 xc, g x = 0) (hf0 : ∀ x ∈ Icc 0 xc, f x = 0) :
    ⟪F, Γ z (G - ME.op (Φ z G))⟫_ℂ =
      (ν : ℂ) * ⟪F, Φ z G⟫_ℂ +
      (ν : ℂ) * ((ouW a xc : ℂ) * (conj (ouRep ha (Γ (conj z) F) xc) * ouRepD ha (Φ z G) xc -
        ouRep ha (Φ z G) xc * conj (ouRepD ha (Γ (conj z) F) xc))) -
      (((1 - ν) * a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (ouRep ha (Γ (conj z) F) xc) *
        ouRep ha (Φ z G) xc -
      (∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (ouRep ha (Γ (conj z) F) x) *
        ((ME.f x : ℂ) * ouRep ha (Φ z G) x))) +
      ∫ x in Ioi xc, (ouW a x : ℂ) * (ouRep ha (Φ z G) x *
        (((((1 - ν : ℝ) : ℂ)) * (z - a) - μ) * conj (ouRep ha (Γ (conj z) F) x) -
          (((1 - ν : ℝ) : ℂ)) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha (Γ (conj z) F) x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha (Γ (conj z) F) x)))) := by
  have hν : 0 < ν := by linarith
  set u : ouDomain ha := ⟨Φ z G, HΦ.mem z hzΦ G⟩ with hu
  set φ : ouDomain ha := ⟨Γ (conj z) F, HΓ.mem _ hzΓ' F⟩ with hφ
  have huG : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G := HΦ.right z hzΦ G
  have hφF : conj z • (φ : 𝓗) - ouGenLin ha φ = F := HΓ.right _ hzΓ' F
  -- bracket and adjoint
  have hbr := bracket_identity ha hν1 hν2 hVE HΓ HΦ hzΓ hzΦ G
  rw [hbr, inner_add_right, inner_smul_right, ← therm_resolvent_adjoint ha HΓ hzΓ hzΓ']
  -- representatives
  have hformu := mem_formDomain_of_ouDomain ha u
  have hformφ := mem_formDomain_of_ouDomain ha φ
  have hrepu := ouRep_spec ha hformu
  have hrepφ := ouRep_spec ha hformφ
  set χr : ℝ → ℂ := fun x => (((1 - ν : ℝ) : ℂ)) * (z * ouRep ha (u : 𝓗) x +
    (a : ℂ) * ((x : ℂ) * ouRepD ha u x)) - (μ : ℂ) * ouRep ha (u : 𝓗) x with hχr
  have hχae : ((((((1 - ν : ℝ) : ℂ)) • (z • Φ z G + (a : ℂ) • dilOp ha u) - (μ : ℂ) • Φ z G) : 𝓗) :
      ℝ → ℂ) =ᵐ[ouMeasure a] χr := by
    filter_upwards [Lp.coeFn_sub ((((1 - ν : ℝ) : ℂ)) • (z • Φ z G + (a : ℂ) • dilOp ha u))
        ((μ : ℂ) • Φ z G),
      Lp.coeFn_smul (((1 - ν : ℝ) : ℂ)) (z • Φ z G + (a : ℂ) • dilOp ha u),
      Lp.coeFn_add (z • Φ z G) ((a : ℂ) • dilOp ha u), Lp.coeFn_smul z (Φ z G),
      Lp.coeFn_smul (a : ℂ) (dilOp ha u), Lp.coeFn_smul (μ : ℂ) (Φ z G), hrepu.2.1,
      dilOp_ae ha u] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5,
      Pi.smul_apply, h6, Pi.smul_apply, h8]
    have h7' : (Φ z G : ℝ → ℂ) x = ouRep ha (u : 𝓗) x := h7
    rw [h7']
    simp only [smul_eq_mul, hχr]
  rw [inner_eq_setIntegral (φ : 𝓗) _ hrepφ.2.1 hχae]
  -- split `(0, ∞) = (0, x_c] ∪ (x_c, ∞)`
  have hdomu := ouRep_domain ha u
  have hdomφ := ouRep_domain ha φ
  obtain ⟨hu2, hu12, hxu2⟩ := domain_sq_facts ha u hxc.le
  obtain ⟨hφ2, hφ12, hxφ2⟩ := domain_sq_facts ha φ hxc.le
  obtain ⟨hu2', hu12', hxu2'⟩ := domain_sq_facts ha u le_rfl
  obtain ⟨hφ2', hφ12', hxφ2'⟩ := domain_sq_facts ha φ le_rfl
  have hint0 : IntegrableOn (fun x => (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) * χr x))
      (Ioi 0) := by
    have hcj : ContinuousOn (fun x => conj (ouRep ha (φ : 𝓗) x)) (Ioi 0) :=
      (Complex.continuous_conj.comp_continuousOn hrepφ.1).mono Ioi_subset_Ici_self
    have hφc2 : IntegrableOn (fun x => ouW a x * ‖conj (ouRep ha (φ : 𝓗) x)‖ ^ 2) (Ioi 0) := by
      simpa only [Complex.norm_conj] using hφ2'
    have hcu : ContinuousOn (ouRep ha (u : 𝓗)) (Ioi 0) := hrepu.1.mono Ioi_subset_Ici_self
    have hcu1 : ContinuousOn (fun x : ℝ => (x : ℂ) * ouRepD ha u x) (Ioi 0) :=
      (Complex.continuous_ofReal.continuousOn.mul (hdomu.1.mono Ioi_subset_Ici_self))
    have hxu1 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2) (Ioi 0) := by
      -- `x u'` is in `L²(m)` through the dilation operator
      have hm := (Lp.memLp (dilOp ha u)).ae_eq (dilOp_ae ha u)
      exact memLp_ouW_sq hm
    have i1 := integrableOn_ouW_mul_mul measurableSet_Ioi hcj hcu hφc2 hu2'
    have i2 := integrableOn_ouW_mul_mul measurableSet_Ioi hcj hcu1 hφc2 hxu1
    refine IntegrableOn.congr_fun ((Integrable.const_mul i1 ((((1 - ν : ℝ) : ℂ)) * z - μ)).add
      (Integrable.const_mul i2 ((((1 - ν : ℝ) : ℂ)) * a))) (fun x _ => ?_) measurableSet_Ioi
    simp only [hχr, Pi.add_apply]
    ring
  have hU : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi hxc.le).symm
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint0.mono_set (by rw [hU]; exact subset_union_left))
    (hint0.mono_set (by rw [hU]; exact subset_union_right)),
    ← intervalIntegral.integral_of_le hxc.le]
  -- the cold part
  have hcold := cold_part (a := a) (ν := ν) (u := ouRep ha (u : 𝓗)) (u₁ := ouRepD ha u)
    (φ := ouRep ha (φ : 𝓗)) (φ₁ := ouRepD ha φ) (E := ME.f) (z := z) (μ := μ) hν hxc.le
    (fun x hx => hdomu.2.2.1 x hx.1)
    (fun x hx => by
      have h := fuel_sol_classical ha hν1 hν2 (E := ME.f) (μ := μ) hVE hVc u huG hg hGg hx.1
      rw [hg0 x (Ioo_subset_Icc_self hx), sub_zero] at h
      exact h)
    (fun x hx => hdomφ.2.2.1 x hx.1)
    (fun x hx => by
      have h := therm_sol_classical ha φ hφF hf hFf hx.1
      rw [hf0 x (Ioo_subset_Icc_self hx), sub_zero] at h
      exact h)
    (hrepu.1.mono Icc_subset_Ici_self) (hdomu.1.mono Icc_subset_Ici_self)
    (hrepφ.1.mono Icc_subset_Ici_self) (hdomφ.1.mono Icc_subset_Ici_self)
    hEc.continuousOn hdomu.2.1 hdomφ.2.1
  -- the hot part
  have hhot := hot_part (a := a) (ν := ν) (u := ouRep ha (u : 𝓗)) (u₁ := ouRepD ha u)
    (φ := ouRep ha (φ : 𝓗)) (φ₁ := ouRepD ha φ) (z := z) (μ := μ) hxc.le
    (fun x hx => hdomu.2.2.1 x (hxc.trans_le hx)) (fun x hx => hdomφ.2.2.1 x (hxc.trans_le hx))
    (hdomu.1.mono (Ici_subset_Ici.mpr hxc.le)) (hdomφ.1.mono (Ici_subset_Ici.mpr hxc.le))
    hu2 hu12 hxu2 hφ2 hφ12 hxφ2
  have hEint : IntervalIntegrable (fun x => (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) *
      ((ME.f x : ℂ) * ouRep ha (u : 𝓗) x))) volume 0 xc := by
    refine ContinuousOn.intervalIntegrable_of_Icc hxc.le ?_
    exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (((Complex.continuous_conj.comp_continuousOn hrepφ.1).mono Icc_subset_Ici_self).mul
        ((Complex.continuous_ofReal.comp hEc).continuousOn.mul (hrepu.1.mono Icc_subset_Ici_self)))
  have hχint : IntervalIntegrable (fun x => (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) * χr x))
      volume 0 xc := by
    refine ContinuousOn.intervalIntegrable_of_Icc hxc.le ?_
    refine ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (((Complex.continuous_conj.comp_continuousOn hrepφ.1).mono Icc_subset_Ici_self).mul ?_)
    simp only [hχr]
    exact (continuousOn_const.mul ((continuousOn_const.mul (hrepu.1.mono Icc_subset_Ici_self)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
        (hdomu.1.mono Icc_subset_Ici_self))))).sub
      (continuousOn_const.mul (hrepu.1.mono Icc_subset_Ici_self))
  have hcold' : ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) * χr x) =
      -(ν : ℂ) * ((ouW a xc : ℂ) * (ouRep ha (u : 𝓗) xc * conj (ouRepD ha φ xc) -
        conj (ouRep ha (φ : 𝓗) xc) * ouRepD ha u xc)) -
      ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) *
        ((ME.f x : ℂ) * ouRep ha (u : 𝓗) x)) := by
    have hsum := intervalIntegral.integral_add hχint hEint
    have hC : ∫ x in (0 : ℝ)..xc, ((ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) * χr x) +
        (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) * ((ME.f x : ℂ) * ouRep ha (u : 𝓗) x))) =
        ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) *
          ((((1 - ν : ℝ) : ℂ)) * (z * ouRep ha (u : 𝓗) x + (a : ℂ) * ((x : ℂ) * ouRepD ha u x)) -
            (μ : ℂ) * ouRep ha (u : 𝓗) x + (ME.f x : ℂ) * ouRep ha (u : 𝓗) x)) := by
      congr 1; funext x; simp only [hχr]; ring
    rw [hC, hcold] at hsum
    linear_combination -hsum
  rw [hcold', hhot]
  simp only [hu, hφ]
  ring

end Zone

end ThermoBlowup
