/-
Copyright (c) 2026. All rights reserved.

# Inclusions between the Gaussian spaces and intertwined Riesz projections

* `inclCLM`: the inclusion `L²(e^{−ax²/2}) ⊂ L²(e^{−bx²/2})`, `a ≤ b`, as a bounded linear map;
* **`incl_ouDomain`**: it maps the domain of the Neumann Ornstein–Uhlenbeck operator with parameter `a`
  into the one with parameter `b`, with `(∂² − bx∂)u = (∂² − ax∂)u − (b − a)x∂u` and the same `x∂u`;
* **`rieszP_intertwine`**: a bounded map that intertwines two operators intertwines their resolvents and
  the Riesz projections of a common circle.
-/
import ThermoBlowup.ModesColumns
import ThermoBlowup.Wave2_W15

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup

/-! ### The inclusion of the Gaussian spaces -/

section Inclusion

variable {a b : ℝ}

/-- The inclusion `X_a ⊂ X_b`, `a ≤ b`, as a bounded linear map. -/
noncomputable def inclCLM (hab : a ≤ b) : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure b) :=
  LinearMap.mkContinuous
    { toFun := incl hab
      map_add' := incl_add hab
      map_smul' := incl_smul hab } 1 fun w => by
      rw [one_mul]
      show ‖incl hab w‖ ≤ ‖w‖
      unfold incl
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w)
        (eLpNorm_mono_measure _ (ouMeasure_anti hab))

lemma inclCLM_apply (hab : a ≤ b) (w : Lp ℂ 2 (ouMeasure a)) : inclCLM hab w = incl hab w := rfl

/-- The inclusion of a class of a function in both spaces. -/
lemma incl_toLp (hab : a ≤ b) {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure a))
    (h' : MemLp f 2 (ouMeasure b)) : incl hab (h.toLp f) = h'.toLp f := by
  apply Lp.ext
  filter_upwards [incl_ae hab (h.toLp f), (ac_of_le hab).ae_le h.coeFn_toLp, h'.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2, h3]

lemma ouGen_sub'' (ha : 0 < a) (v w : ouDomain ha) : ouGen ha (v - w) = ouGen ha v - ouGen ha w := by
  have e : v - w = v + (-1 : ℂ) • w := Subtype.ext (by
    show (v : Lp ℂ 2 (ouMeasure a)) - w = v + (-1 : ℂ) • (w : Lp ℂ 2 (ouMeasure a))
    rw [neg_one_smul, sub_eq_add_neg])
  rw [e, ouGen_add, ouGen_smul, neg_one_smul, sub_eq_add_neg]

lemma dilOp_sub'' (ha : 0 < a) (v w : ouDomain ha) : dilOp ha (v - w) = dilOp ha v - dilOp ha w := by
  have e : v - w = v + (-1 : ℂ) • w := Subtype.ext (by
    show (v : Lp ℂ 2 (ouMeasure a)) - w = v + (-1 : ℂ) • (w : Lp ℂ 2 (ouMeasure a))
    rw [neg_one_smul, sub_eq_add_neg])
  rw [e, dilOp_add, dilOp_smul, neg_one_smul, sub_eq_add_neg]

/-- `u` is carried into the domain with parameter `b`, with the expected action of the generator and of the
dilation. -/
def InclOK (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (u : ouDomain ha) : Prop :=
  ∃ h : inclCLM hab (u : Lp ℂ 2 (ouMeasure a)) ∈ ouDomain hb,
    ouGen hb ⟨inclCLM hab (u : Lp ℂ 2 (ouMeasure a)), h⟩ =
        inclCLM hab (ouGen ha u) - ((b - a : ℝ) : ℂ) • inclCLM hab (dilOp ha u) ∧
      dilOp hb ⟨inclCLM hab (u : Lp ℂ 2 (ouMeasure a)), h⟩ = inclCLM hab (dilOp ha u)

/-- Classical Neumann functions are carried over. -/
lemma inclOK_classical (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) {φ φ₁ φ₂ : ℝ → ℝ}
    (h : ClassicalNeumann φ φ₁ φ₂) : InclOK ha hb hab ⟨h.toH ha, h.mem_ouDomain ha⟩ := by
  have e0 : inclCLM hab (h.toH ha) = h.toH hb :=
    incl_toLp hab (memLp_complex (h.memLp0 ha)) (memLp_complex (h.memLp0 hb))
  have e1 : inclCLM hab (h.dilH ha) = h.dilH hb :=
    incl_toLp hab (memLp_complex (h.memLpX1 ha)) (memLp_complex (h.memLpX1 hb))
  have hm : inclCLM hab (h.toH ha) ∈ ouDomain hb := by rw [e0]; exact h.mem_ouDomain hb
  have e2 : (⟨inclCLM hab (h.toH ha), hm⟩ : ouDomain hb) = ⟨h.toH hb, h.mem_ouDomain hb⟩ :=
    Subtype.ext e0
  refine ⟨hm, ?_, ?_⟩
  · rw [e2, h.ouGen_eq hb, h.ouGen_eq ha, Wave2.dilOp_toH_eq_dilH ha h, e1]
    apply Lp.ext
    filter_upwards [(memLp_complex (h.memLpOU hb)).coeFn_toLp,
      Lp.coeFn_sub (inclCLM hab (h.ouH ha)) (((b - a : ℝ) : ℂ) • h.dilH hb),
      incl_ae hab (h.ouH ha), (ac_of_le hab).ae_le (memLp_complex (h.memLpOU ha)).coeFn_toLp,
      Lp.coeFn_smul ((b - a : ℝ) : ℂ) (h.dilH hb), (memLp_complex (h.memLpX1 hb)).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    have h1' : ((h.ouH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = ((φ₂ x - b * x * φ₁ x : ℝ) : ℂ) := h1
    have h3' : ((inclCLM hab (h.ouH ha) : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x =
        ((h.ouH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x := h3
    have h4' : ((h.ouH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((φ₂ x - a * x * φ₁ x : ℝ) : ℂ) := h4
    have h6' : ((h.dilH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = ((x * φ₁ x : ℝ) : ℂ) := h6
    rw [h1', h2, Pi.sub_apply, h3', h4', h5, Pi.smul_apply, h6', smul_eq_mul]
    push_cast; ring
  · rw [e2, Wave2.dilOp_toH_eq_dilH hb h, Wave2.dilOp_toH_eq_dilH ha h, e1]

lemma InclOK.add {ha : 0 < a} {hb : 0 < b} {hab : a ≤ b} {u v : ouDomain ha}
    (hu : InclOK ha hb hab u) (hv : InclOK ha hb hab v) : InclOK ha hb hab (u + v) := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨k1, k2, k3⟩ := hv
  have e0 : inclCLM hab ((u + v : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) =
      inclCLM hab (u : Lp ℂ 2 (ouMeasure a)) + inclCLM hab (v : Lp ℂ 2 (ouMeasure a)) := by
    rw [Submodule.coe_add, map_add]
  have hm : inclCLM hab ((u + v : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) ∈ ouDomain hb := by
    rw [e0]; exact (ouDomain hb).add_mem h1 k1
  have e2 : (⟨_, hm⟩ : ouDomain hb) = ⟨_, h1⟩ + ⟨_, k1⟩ := Subtype.ext e0
  refine ⟨hm, ?_, ?_⟩
  · rw [e2, ouGen_add, h2, k2, ouGen_add, dilOp_add, map_add, map_add, smul_add]
    abel
  · rw [e2, dilOp_add, h3, k3, dilOp_add, map_add]

lemma InclOK.smul {ha : 0 < a} {hb : 0 < b} {hab : a ≤ b} {u : ouDomain ha}
    (hu : InclOK ha hb hab u) (c : ℂ) : InclOK ha hb hab (c • u) := by
  obtain ⟨h1, h2, h3⟩ := hu
  have e0 : inclCLM hab ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) =
      c • inclCLM hab (u : Lp ℂ 2 (ouMeasure a)) := by
    rw [Submodule.coe_smul, map_smul]
  have hm : inclCLM hab ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) ∈ ouDomain hb := by
    rw [e0]; exact (ouDomain hb).smul_mem c h1
  have e2 : (⟨_, hm⟩ : ouDomain hb) = c • ⟨_, h1⟩ := Subtype.ext e0
  refine ⟨hm, ?_, ?_⟩
  · rw [e2, ouGen_smul, h2, ouGen_smul, dilOp_smul, map_smul, map_smul, smul_sub, smul_comm c]
  · rw [e2, dilOp_smul, h3, dilOp_smul, map_smul]

lemma inclOK_zero (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) : InclOK ha hb hab 0 := by
  have h := (inclOK_classical ha hb hab (hermClassical ha 0)).smul 0
  rwa [zero_smul] at h

/-- **The inclusion of the Gaussian spaces maps `D(𝒜_a)` into `D(𝒜_b)`**, `a ≤ b`, with
`𝒜_bu = 𝒜_au − (b − a)x∂u` and the same dilation `x∂u`. -/
theorem incl_ouDomain (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (u : ouDomain ha) :
    InclOK ha hb hab u := by
  -- the Hermite partial sums
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ouDomain ha, S = fun N => ∑ n ∈ Finset.range N,
      ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n •
        ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ := ⟨_, rfl⟩
  have hOK : ∀ N, InclOK ha hb hab (S N) := by
    intro N
    induction N with
    | zero =>
      have : S 0 = 0 := by rw [hSdef]; simp
      rw [this]; exact inclOK_zero ha hb hab
    | succ N ih =>
      have e : S (N + 1) = S N + ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) N •
          ⟨hermiteBasis ha N, hermiteBasis_mem_ouDomain ha N⟩ := by
        rw [hSdef]; exact Finset.sum_range_succ _ N
      rw [e]
      refine ih.add (InclOK.smul ?_ _)
      have h1 := inclOK_classical ha hb hab (hermClassical ha N)
      have e1 : (⟨(hermClassical ha N).toH ha, (hermClassical ha N).mem_ouDomain ha⟩ : ouDomain ha) =
          ⟨hermiteBasis ha N, hermiteBasis_mem_ouDomain ha N⟩ :=
        Subtype.ext (hermClassical_toH ha N)
      rwa [e1] at h1
  have hS : ∀ N, (S N : Lp ℂ 2 (ouMeasure a)) = ∑ n ∈ Finset.range N,
      ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n • hermiteBasis ha n := by
    intro N
    rw [hSdef]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  have t1 : Tendsto (fun N => (S N : Lp ℂ 2 (ouMeasure a))) atTop (𝓝 (u : Lp ℂ 2 (ouMeasure a))) := by
    simp only [hS]
    exact ((hermiteBasis ha).hasSum_repr (u : Lp ℂ 2 (ouMeasure a))).tendsto_sum_nat
  -- the generator along the partial sums
  have hG : ∀ N, ouGen ha (S N) = ∑ n ∈ Finset.range N,
      ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n • hermiteBasis ha n := by
    intro N
    apply (hermiteBasis ha).repr.injective
    apply lp.ext
    funext k
    rw [repr_ouGen, hS, repr_sum_hermite, repr_sum_hermite]
    split_ifs with hk
    · rw [repr_ouGen]
    · rw [mul_zero, neg_zero]
  have t2 : Tendsto (fun N => ouGen ha (S N)) atTop (𝓝 (ouGen ha u)) := by
    simp only [hG]
    exact ((hermiteBasis ha).hasSum_repr (ouGen ha u)).tendsto_sum_nat
  -- the dilation along the partial sums
  have t3 : Tendsto (fun N => dilOp ha (S N)) atTop (𝓝 (dilOp ha u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp t2).const_mul (2 / a)
    rw [mul_zero] at h1
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h1
    rw [← dilOp_sub'', ← ouGen_sub'']
    exact norm_dilOp_le ha _
  -- passing to the limit in the space with parameter `b`
  choose k1 k2 k3 using hOK
  have T1 : Tendsto (fun N => inclCLM hab (S N : Lp ℂ 2 (ouMeasure a))) atTop
      (𝓝 (inclCLM hab (u : Lp ℂ 2 (ouMeasure a)))) := ((inclCLM hab).continuous.tendsto _).comp t1
  have T2 : Tendsto (fun N => ouGen hb ⟨inclCLM hab (S N : Lp ℂ 2 (ouMeasure a)), k1 N⟩) atTop
      (𝓝 (inclCLM hab (ouGen ha u) - ((b - a : ℝ) : ℂ) • inclCLM hab (dilOp ha u))) := by
    simp only [k2]
    exact (((inclCLM hab).continuous.tendsto _).comp t2).sub
      ((((inclCLM hab).continuous.tendsto _).comp t3).const_smul _)
  obtain ⟨hm, hgen⟩ := ouGen_closed hb (u := fun N => ⟨inclCLM hab (S N : Lp ℂ 2 (ouMeasure a)), k1 N⟩)
    T1 T2
  refine ⟨hm, hgen, ?_⟩
  have T3 : Tendsto (fun N => dilOp hb ⟨inclCLM hab (S N : Lp ℂ 2 (ouMeasure a)), k1 N⟩) atTop
      (𝓝 (dilOp hb ⟨inclCLM hab (u : Lp ℂ 2 (ouMeasure a)), hm⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp T2).const_mul (2 / b)
    rw [mul_zero] at h1
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h1
    rw [← dilOp_sub'', ← hgen, ← ouGen_sub'']
    exact norm_dilOp_le hb _
  refine tendsto_nhds_unique T3 ?_
  simp only [k3]
  exact ((inclCLM hab).continuous.tendsto _).comp t3

end Inclusion

/-! ### Intertwined resolvents and Riesz projections -/

section Intertwine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {D : Submodule ℂ E} {D' : Submodule ℂ F} {T : D →ₗ[ℂ] E} {S : D' →ₗ[ℂ] F}
  {U V : Set ℂ} {R : ℂ → E →L[ℂ] E} {R' : ℂ → F →L[ℂ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- `J(z − T)^{-1} = (z − S)^{-1}J` if `JT = SJ`. -/
lemma resolvent_intertwine (H : IsResolventOn T U R) (H' : IsResolventOn S V R') (J : E →L[ℂ] F)
    (hJ : ∀ u : D, ∃ h : J (u : E) ∈ D', S ⟨J (u : E), h⟩ = J (T u)) {z : ℂ} (hz : z ∈ U)
    (hz' : z ∈ V) (g : E) : J (R z g) = R' z (J g) := by
  obtain ⟨h1, h2⟩ := hJ ⟨R z g, H.mem z hz g⟩
  have h3 := H.right z hz g
  have h4 := H'.left z hz' ⟨J (R z g), h1⟩
  have h5 : z • J (R z g) - S ⟨J (R z g), h1⟩ = J g := by
    rw [h2, ← map_smul, ← map_sub, h3]
  have h6 : R' z (z • J (R z g) - S ⟨J (R z g), h1⟩) = J (R z g) := h4
  rw [h5] at h6
  exact h6.symm

/-- **Intertwined Riesz projections**: if `JT = SJ` on the domain, then `JΠ_T = Π_SJ` for the Riesz
projections of a circle that lies in both resolvent sets. -/
theorem rieszP_intertwine (H : IsResolventOn T U R) (H' : IsResolventOn S V R') (J : E →L[ℂ] F)
    (hJ : ∀ u : D, ∃ h : J (u : E) ∈ D', S ⟨J (u : E), h⟩ = J (T u)) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h1 : sphere c r ⊆ U) (h2 : sphere c r ⊆ V) (hc1 : ContinuousOn R (sphere c r))
    (hc2 : ContinuousOn R' (sphere c r)) (g : E) :
    J (rieszP R c r g) = rieszP R' c r (J g) := by
  have i1 : CircleIntegrable (fun z => (1 : ℂ) • R z g) c r := by
    have : ContinuousOn (fun z => (1 : ℂ) • R z g) (sphere c r) :=
      continuousOn_const.smul (hc1.clm_apply continuousOn_const)
    exact this.circleIntegrable hr
  have hi := cInt_integrable (R := R) (φ := fun _ => (1 : ℂ)) hr hc1 continuousOn_const
  have hi' := cInt_integrable (R := R') (φ := fun _ => (1 : ℂ)) hr hc2 continuousOn_const
  unfold rieszP
  rw [smul_apply, smul_apply, map_smul, cInt_apply hi g, cInt_apply hi' (J g),
    ← clm_circleIntegral J i1]
  congr 1
  refine circleIntegral.integral_congr hr fun z hz => ?_
  show J ((1 : ℂ) • R z g) = (1 : ℂ) • R' z (J g)
  rw [map_smul, resolvent_intertwine H H' J hJ (h1 hz) (h2 hz) g]

end Intertwine

end ThermoBlowup
