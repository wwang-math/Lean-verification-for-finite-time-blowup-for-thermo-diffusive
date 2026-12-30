/-
# Theorem `coldregv3:theorem`: Cold-region construction with full `C¹` parameter regularity

Proves the complete statement of Theorem `coldregv3:theorem` (and equation `coldregv3:inputs`):
1. A general Banach-valued `C¹` ODE flow theorem `ode_flow_contDiffOn` (reused in `ProfileC1_8`
   for `zonev3:C1`): for any `C¹` finite-dimensional vector field `G(x, y)` on `[a, b]` and any
   `ContDiffAt ℝ 1` initial-value map `y0 : V → E`, the flow `r ↦ (x ↦ y(x, r))` is `ContDiffOn ℝ 1`
   on an open ball into the Banach space `Icc a b →ᵇ E` (and pointwise `ContDiffOn ℝ 1`).
2. `C^∞` smoothness in `ξ` (`ContDiffOn ℝ (⊤ : ℕ∞)`) of every cold BVP solution `(U, U', w, w')`
   on `[0, ℓ]` (`coldODE_contDiffOn`), plus `C^∞` smoothness of `P_*`, `W'`, `ℓ_Z`, `μ_K`, `U_K`,
   `U_K'`, `pbD`, and the scalar input estimates `coldregv3:inputs` (`coldregv3_inputs`).
3. Global canonical cold solution maps (`coldCanPB`, `coldCanChi`, `coldCanPhi`, `coldCanPsiEdge`,
   `coldCanIEdge`, `coldCanE1`, `coldCanE2`, `coldCanE3`, `coldCanGCold`) proved jointly
   `ContDiffOn ℝ 1` on an open set `ColdShootOpen ν c₀ Z` containing the entire cold regime box
   `|a - a_c(β)| ≤ 1`, `|z - c₀| ≤ 1`, `q ≤ C₀ β⁻⁶` (with cut `Z` held fixed locally), via
   `ode_flow_contDiffOn` + `omega_deriv_pos` (`∂_ω w(1) ≥ 4/7`) + Mathlib's
   `ContDiffAt.contDiffAt_implicitFunction` + `ident_of_aug`.
4. Full headline theorem `coldregv3_theorem` uniting existence, uniqueness, `C^∞` in `ξ`,
   all pointwise/integral bounds (`coldregv3:fuel`, `coldregv3:temperature`, `coldregv3:I`),
   joint `ContDiffOn ℝ 1` in `(a, z, θ, β)` (into `C([0, 1])` for pulled-back profiles and
   corrections, and into `ℝ` for edge/centroid outputs), exact Banach-norm and scalar Fréchet
   derivative bounds (`coldregv3:correction-derivatives`, `coldregv3:edge-errors`,
   `coldregv3:edge-az`, `coldregv3:edge-other`, `coldregv3:centroid`), and `coldregv3:inputs`.
-/
import ThermoBlowup.ProfileC1_1
import ThermoBlowup.ProfileC1_6
import ThermoBlowup.ColdRegionC1

open Real Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped ContDiff BoundedContinuousFunction

namespace ThermoBlowup.ProfileC1

/-! ### Section 1: Banach-space `C¹` helpers and universal `C¹` ODE flow theorem -/

section ODEFlow

/-- On an open set `s`, `∀ x ∈ s, HasFDerivAt f (f' x) x` with `ContinuousOn f' s`
implies `ContDiffOn ℝ 1 f s`. -/
lemma contDiffOn_one_of_hasFDerivAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {f' : X → (X →L[ℝ] Y)} {s : Set X}
    (hs : IsOpen s) (hfd : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
    Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun x hx => by rw [fderivWithin_of_isOpen hs hx, (hfd x hx).fderiv]

/-- Continuous linear map lifting a continuous family `J : Icc a b → (V →L[ℝ] E)` to a bounded
linear operator `V →L[ℝ] (Icc a b →ᵇ E)`. -/
noncomputable def bcfOfFamilyCLM {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ} (J : ℝ → (V →L[ℝ] E))
    (hJc : ContinuousOn J (Icc a b)) : V →L[ℝ] (Icc a b →ᵇ E) :=
  let M : ℝ := |Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hJc)|
  LinearMap.mkContinuous
    { toFun := fun v =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x : Icc a b => J x v,
            (hJc.clm_apply continuousOn_const).comp_continuous continuous_subtype_val fun x => x.2⟩
      map_add' := fun v w => by ext x; simp
      map_smul' := fun c v => by ext x; simp }
    M
    (fun v => by
      have hMspec := Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hJc)
      have hMnn : 0 ≤ M := abs_nonneg _
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hMnn (norm_nonneg v))).mpr fun x => ?_
      exact ((J x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hMspec x x.2).trans (le_abs_self _)) (norm_nonneg v)))

lemma bcfOfFamilyCLM_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ} (J : ℝ → (V →L[ℝ] E))
    (hJc : ContinuousOn J (Icc a b)) (v : V) (x : Icc a b) :
    bcfOfFamilyCLM J hJc v x = J (x : ℝ) v := rfl

/-- Restriction continuous linear map `(Icc a c →ᵇ F) →L[ℝ] (Icc a b →ᵇ F)` for `b ≤ c`. -/
noncomputable def bcfRestrictIccCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b c : ℝ} (hbc : b ≤ c) : (Icc a c →ᵇ F) →L[ℝ] (Icc a b →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x : Icc a b => f ⟨(x : ℝ), ⟨x.2.1, x.2.2.trans hbc⟩⟩,
            f.continuous.comp (continuous_subtype_val.subtype_mk fun x => ⟨x.2.1, x.2.2.trans hbc⟩)⟩
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun r f => by ext x; rfl }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => ?_
      exact f.norm_coe_le_norm _)

lemma bcfRestrictIccCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b c : ℝ} (hbc : b ≤ c) (f : Icc a c →ᵇ F) (x : Icc a b) :
    bcfRestrictIccCLM hbc f x = f ⟨(x : ℝ), ⟨x.2.1, x.2.2.trans hbc⟩⟩ := rfl

/-- Post-composition continuous linear map `(K →ᵇ F) →L[ℝ] (K →ᵇ G)` by a CLM `L : F →L[ℝ] G`. -/
noncomputable def bcfCompCLM {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) : (K →ᵇ F) →L[ℝ] (K →ᵇ G) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact ⟨fun x => L (f x), L.continuous.comp f.continuous⟩
      map_add' := fun f g => by ext x; exact map_add L (f x) (g x)
      map_smul' := fun r f => by ext x; exact map_smul L r (f x) }
    ‖L‖
    (fun f => by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
        fun x => ?_
      exact (L.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg L)))

lemma bcfCompCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : K →ᵇ F) (x : K) :
    bcfCompCLM L f x = L (f x) := rfl

/-- Integration on `[0, 1]` as a continuous linear map `(Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ`. -/
noncomputable def bcfIntegral01CLM : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one x)
      map_add' := fun f g => by
        have hf : IntervalIntegrable (fun x => f (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
          (f.continuous.comp continuous_projIcc).intervalIntegrable 0 1
        have hg : IntervalIntegrable (fun x => g (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
          (g.continuous.comp continuous_projIcc).intervalIntegrable 0 1
        exact intervalIntegral.integral_add hf hg
      map_smul' := fun c f => by
        simp [smul_eq_mul, intervalIntegral.integral_const_mul] }
    1
    (fun f => by
      rw [one_mul]
      have hb : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f (Set.projIcc 0 1 zero_le_one x)‖ ≤ ‖f‖ :=
        fun x _ => f.norm_coe_le_norm _
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
      simpa using h)

lemma bcfIntegral01CLM_apply (f : Icc (0 : ℝ) 1 →ᵇ ℝ) :
    bcfIntegral01CLM f = ∫ x in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one x) := rfl

lemma bcfIntegral01CLM_eq_integral (f : Icc (0 : ℝ) 1 →ᵇ ℝ) (g : ℝ → ℝ)
    (hg : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), f ⟨x, hx⟩ = g x) :
    bcfIntegral01CLM f = ∫ x in (0 : ℝ)..1, g x := by
  rw [bcfIntegral01CLM_apply]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [Set.projIcc_of_mem zero_le_one hx]
  exact hg x hx

/-- Pointwise multiplication `(K →ᵇ ℝ) → (K →ᵇ ℝ) → (K →ᵇ ℝ)` as a continuous bilinear map. -/
noncomputable def bcfMulCLM {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    (K →ᵇ ℝ) →L[ℝ] ((K →ᵇ ℝ) →L[ℝ] (K →ᵇ ℝ)) :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun g => f * g
          map_add' := fun g₁ g₂ => mul_add f g₁ g₂
          map_smul' := fun c g => by ext x; simp [mul_left_comm] }
      map_add' := fun f₁ f₂ => by ext g x; simp [add_mul]
      map_smul' := fun c f => by ext g x; simp [mul_assoc] }
    1
    (fun f g => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr
        fun x => ?_
      change ‖f x * g x‖ ≤ ‖f‖ * ‖g‖
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

lemma bcfMulCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : K →ᵇ ℝ) (x : K) : bcfMulCLM f g x = f x * g x := rfl

/-- Constant function lifting `ℝ →L[ℝ] (K →ᵇ ℝ)`. -/
noncomputable def bcfConstCLM {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    ℝ →L[ℝ] (K →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun c => BoundedContinuousFunction.const K c
      map_add' := fun c₁ c₂ => by ext x; rfl
      map_smul' := fun r c => by ext x; rfl }
    1
    (fun c => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun x => le_rfl)

lemma bcfConstCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K] (c : ℝ) (x : K) :
    bcfConstCLM c x = c := rfl

/-- Pointwise `C¹` composition on `K →ᵇ ℝ` (`K` compact): if `F : X → (K →ᵇ ℝ)` is `ContDiffAt ℝ 1`
at `p₀`, `g : ℝ → ℝ` is `ContDiffOn ℝ 2` on `Ioo L₀ U₀`, `F p₀ x ∈ Ioo L₀ U₀` for all `x : K`,
and `G p x = g (F p x)` for `p` near `p₀`, then `G` is `ContDiffAt ℝ 1` at `p₀`. -/
lemma contDiffAt_bcf_comp {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] [CompactSpace K] {F G : X → (K →ᵇ ℝ)} {p₀ : X}
    {g : ℝ → ℝ} {L₀ U₀ : ℝ}
    (hF : ContDiffAt ℝ 1 F p₀) (hg : ContDiffOn ℝ 2 g (Ioo L₀ U₀))
    (hmem : ∀ x : K, F p₀ x ∈ Ioo L₀ U₀)
    (hG : ∀ᶠ p in 𝓝 p₀, ∀ x : K, G p x = g (F p x)) :
    ContDiffAt ℝ 1 G p₀ := by
  classical
  by_cases hK : Nonempty K
  · obtain ⟨x_min, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (F p₀).continuous.continuousOn
    obtain ⟨x_max, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (F p₀).continuous.continuousOn
    set A : ℝ := F p₀ x_min
    set B : ℝ := F p₀ x_max
    have hLA : L₀ < A := (hmem x_min).1
    have hBU : B < U₀ := (hmem x_max).2
    set δ : ℝ := min ((A - L₀) / 2) ((U₀ - B) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    set A' : ℝ := A - δ
    set B' : ℝ := B + δ
    have hAB_sub : Icc A' B' ⊆ Ioo L₀ U₀ := fun t ht => by
      have h1 : δ ≤ (A - L₀) / 2 := min_le_left _ _
      have h2 : δ ≤ (U₀ - B) / 2 := min_le_right _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    -- Bounds on `g'` and `g''` on `Icc A' B'`.
    have hg_d1 : ∀ t ∈ Ioo L₀ U₀, HasDerivAt g (deriv g t) t := fun t ht =>
      ((hg.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hg1_cd : ContDiffOn ℝ 1 (deriv g) (Ioo L₀ U₀) := by
      have h1 : ContDiffOn ℝ 1 (derivWithin g (Ioo L₀ U₀)) (Ioo L₀ U₀) := by
        have hg' : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) g (Ioo L₀ U₀) := by simpa using hg
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at hg'
        exact hg'.2.2
      exact h1.congr fun t ht => (derivWithin_of_isOpen isOpen_Ioo ht).symm
    have hg_d2 : ∀ t ∈ Ioo L₀ U₀, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t ht =>
      ((hg1_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hg2_cont : ContinuousOn (deriv (deriv g)) (Ioo L₀ U₀) := by
      have h1 : ContDiffOn ℝ 0 (derivWithin (deriv g) (Ioo L₀ U₀)) (Ioo L₀ U₀) := by
        have hg1' : ContDiffOn ℝ ((0 : ℕ) + 1 : ℕ) (deriv g) (Ioo L₀ U₀) := by simpa using hg1_cd
        rw [Nat.cast_add, Nat.cast_zero, Nat.cast_one,
          contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at hg1'
        exact hg1'.2.2
      exact (contDiffOn_zero.mp h1).congr fun t ht => (derivWithin_of_isOpen isOpen_Ioo ht).symm
    obtain ⟨M₁₀, hM₁₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg1_cd.continuousOn.mono hAB_sub)
    obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg2_cont.mono hAB_sub)
    set M₁ : ℝ := |M₁₀|
    set M₂ : ℝ := |M₂₀|
    have hM₁0 : 0 ≤ M₁ := abs_nonneg _
    have hM₂0 : 0 ≤ M₂ := abs_nonneg _
    have hM₁ : ∀ t ∈ Icc A' B', |deriv g t| ≤ M₁ := fun t ht => by
      simpa [Real.norm_eq_abs] using (hM₁₀ t ht).trans (le_abs_self M₁₀)
    have hM₂ : ∀ t ∈ Icc A' B', |deriv (deriv g) t| ≤ M₂ := fun t ht => by
      simpa [Real.norm_eq_abs] using (hM₂₀ t ht).trans (le_abs_self M₂₀)
    have hg'_lip : ∀ u ∈ Icc A' B', ∀ v ∈ Icc A' B', |deriv g v - deriv g u| ≤ M₂ * |v - u| := by
      intro u hu v hv
      have h := (convex_Icc A' B').norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv g) (f' := deriv (deriv g))
        (fun t ht => (hg_d2 t (hAB_sub ht)).hasDerivWithinAt)
        (fun t ht => by simpa [Real.norm_eq_abs] using hM₂ t ht) hu hv
      simpa [Real.norm_eq_abs] using h
    have hg_taylor : ∀ u ∈ Icc A' B', ∀ v ∈ Icc A' B',
        |g v - g u - deriv g u * (v - u)| ≤ M₂ * |v - u| ^ 2 := by
      intro u hu v hv
      have hseg_sub : segment ℝ u v ⊆ Icc A' B' := (convex_Icc A' B').segment_subset hu hv
      have h := (convex_segment u v).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => g t - deriv g u * t) (f' := fun t => deriv g t - deriv g u)
        (C := M₂ * |v - u|)
        (fun t ht => (((hg_d1 t (hAB_sub (hseg_sub ht))).sub
          ((hasDerivAt_id' t).const_mul (deriv g u))).congr_deriv (by ring)).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          refine (hg'_lip u hu t (hseg_sub ht)).trans ?_
          apply mul_le_mul_of_nonneg_left _ hM₂0
          rw [segment_eq_image] at ht
          obtain ⟨s, hs, rfl⟩ := ht
          rw [show (1 - s) • u + s • v - u = s * (v - u) by simp [smul_eq_mul]; ring,
            abs_mul, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hs.2)
        (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      have heq : g v - deriv g u * v - (g u - deriv g u * u) =
          g v - g u - deriv g u * (v - u) := by ring
      rw [heq] at h
      calc |g v - g u - deriv g u * (v - u)| ≤ M₂ * |v - u| * |v - u| := h
        _ = M₂ * |v - u| ^ 2 := by ring
    -- Open ball `U = ball p₀ r` where `F` is `C¹`, `F p x ∈ Icc A' B'`, and `G p = g ∘ F p`.
    obtain ⟨U₀', hU₀'_mem, hF_on⟩ := hF.contDiffOn (m := 1) le_rfl (by simp)
    have hF_fd_ev : ∀ᶠ p in 𝓝 p₀, HasFDerivAt F (fderiv ℝ F p) p := by
      obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hU₀'_mem
      filter_upwards [ball_mem_nhds p₀ hr₁] with p hp
      exact ((hF_on.differentiableOn one_ne_zero).differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hp) hr₁sub)).hasFDerivAt
    have hF_near : ∀ᶠ p in 𝓝 p₀, ‖F p - F p₀‖ < δ := by
      have h := hF.continuousAt.tendsto
      rw [Metric.tendsto_nhds] at h
      filter_upwards [h δ hδ] with p hp
      rwa [dist_eq_norm] at hp
    obtain ⟨r, hr0, hrsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU₀'_mem ((hF_fd_ev.and hF_near).and hG))
    have hF_mem : ∀ p ∈ ball p₀ r, ∀ x : K, F p x ∈ Icc A' B' := by
      intro p hp x
      have hdist : |F p x - F p₀ x| < δ := by
        have h1 := (F p - F p₀).norm_coe_le_norm x
        have h2 : ‖F p - F p₀‖ < δ := (hrsub hp).2.1.2
        rw [Real.norm_eq_abs] at h1
        exact h1.trans_lt h2
      have hlo : A ≤ F p₀ x := hmin (mem_univ x)
      have hhi : F p₀ x ≤ B := hmax (mem_univ x)
      have habs := abs_lt.mp hdist
      exact ⟨by linarith, by linarith⟩
    -- Define `gF' p : K →ᵇ ℝ` (`x ↦ deriv g (F p x)`) and `DG p = bcfMulCLM (gF' p) ∘ fderiv ℝ F p`.
    let gF' : X → (K →ᵇ ℝ) := fun p =>
      if hp : p ∈ ball p₀ r then
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x => deriv g (F p x),
            hg1_cd.continuousOn.comp_continuous (F p).continuous fun x => hAB_sub (hF_mem p hp x)⟩
      else 0
    let DG : X → (X →L[ℝ] (K →ᵇ ℝ)) := fun p => (bcfMulCLM (gF' p)).comp (fderiv ℝ F p)
    have hG_fd : ∀ p ∈ ball p₀ r, HasFDerivAt G (DG p) p := by
      intro p hp
      have hFp : HasFDerivAt F (fderiv ℝ F p) p := (hrsub hp).2.1.1
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      set L := ‖fderiv ℝ F p‖ + 1
      have hL0 : 0 < L := by positivity
      have hF_lo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hFp))
        (show 0 < min 1 (c / (2 * (M₁ + 1))) by positivity)
      have hsmall : ∀ᶠ p' in 𝓝 p, M₂ * L ^ 2 * ‖p' - p‖ ≤ c / 2 := by
        have hcont : ContinuousAt (fun p' : X => M₂ * L ^ 2 * ‖p' - p‖) p := by fun_prop
        have ht := hcont.tendsto
        simp only [sub_self, norm_zero, mul_zero] at ht
        exact ht.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < c / 2))
      filter_upwards [isOpen_ball.mem_nhds hp, hF_lo, hsmall] with p' hp' hlo hsm
      have hF_lip : ‖F p' - F p‖ ≤ L * ‖p' - p‖ := by
        have h1 : ‖F p' - F p - fderiv ℝ F p (p' - p)‖ ≤ 1 * ‖p' - p‖ :=
          hlo.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        have h2 : ‖F p' - F p‖ ≤
            ‖F p' - F p - fderiv ℝ F p (p' - p)‖ + ‖fderiv ℝ F p (p' - p)‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (F p' - F p - fderiv ℝ F p (p' - p)) (fderiv ℝ F p (p' - p))
        have h3 := (fderiv ℝ F p).le_opNorm (p' - p)
        nlinarith [norm_nonneg (p' - p)]
      have hF_err : ‖F p' - F p - fderiv ℝ F p (p' - p)‖ ≤ c / (2 * (M₁ + 1)) * ‖p' - p‖ :=
        hlo.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg _))).mpr fun x => ?_
      change |G p' x - G p x - (DG p (p' - p)) x| ≤ c * ‖p' - p‖
      have hGp' : G p' x = g (F p' x) := (hrsub hp').2.2 x
      have hGp : G p x = g (F p x) := (hrsub hp).2.2 x
      have hDGx : (DG p (p' - p)) x = deriv g (F p x) * (fderiv ℝ F p (p' - p) x) := by
        simp only [DG, ContinuousLinearMap.comp_apply, bcfMulCLM_apply, gF', hp, ↓reduceDIte,
          BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      rw [hGp', hGp, hDGx]
      have hsplit : g (F p' x) - g (F p x) - deriv g (F p x) * fderiv ℝ F p (p' - p) x =
          (g (F p' x) - g (F p x) - deriv g (F p x) * (F p' x - F p x)) +
          deriv g (F p x) * (F p' x - F p x - fderiv ℝ F p (p' - p) x) := by ring
      rw [hsplit]
      have ht1 : |g (F p' x) - g (F p x) - deriv g (F p x) * (F p' x - F p x)| ≤
          c / 2 * ‖p' - p‖ := by
        have h1 := hg_taylor (F p x) (hF_mem p hp x) (F p' x) (hF_mem p' hp' x)
        have h2 : |F p' x - F p x| ≤ L * ‖p' - p‖ := by
          have := (F p' - F p).norm_coe_le_norm x
          rw [Real.norm_eq_abs] at this
          exact this.trans hF_lip
        have h3 : M₂ * |F p' x - F p x| ^ 2 ≤ M₂ * (L * ‖p' - p‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 2) hM₂0
        calc |g (F p' x) - g (F p x) - deriv g (F p x) * (F p' x - F p x)|
            ≤ M₂ * (L * ‖p' - p‖) ^ 2 := h1.trans h3
          _ = (M₂ * L ^ 2 * ‖p' - p‖) * ‖p' - p‖ := by ring
          _ ≤ (c / 2) * ‖p' - p‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
      have ht2 : |deriv g (F p x) * (F p' x - F p x - fderiv ℝ F p (p' - p) x)| ≤
          c / 2 * ‖p' - p‖ := by
        rw [abs_mul]
        have h1 : |deriv g (F p x)| ≤ M₁ := hM₁ (F p x) (hF_mem p hp x)
        have h2 : |F p' x - F p x - fderiv ℝ F p (p' - p) x| ≤ c / (2 * (M₁ + 1)) * ‖p' - p‖ := by
          have := (F p' - F p - fderiv ℝ F p (p' - p)).norm_coe_le_norm x
          rw [Real.norm_eq_abs] at this
          exact this.trans hF_err
        have h3 : M₁ * (c / (2 * (M₁ + 1))) ≤ c / 2 := by
          rw [show M₁ * (c / (2 * (M₁ + 1))) = (c / 2) * (M₁ / (M₁ + 1)) by field_simp]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
        calc |deriv g (F p x)| * |F p' x - F p x - fderiv ℝ F p (p' - p) x|
            ≤ M₁ * (c / (2 * (M₁ + 1)) * ‖p' - p‖) := mul_le_mul h1 h2 (abs_nonneg _) hM₁0
          _ = (M₁ * (c / (2 * (M₁ + 1)))) * ‖p' - p‖ := by ring
          _ ≤ (c / 2) * ‖p' - p‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      calc _ ≤ |g (F p' x) - g (F p x) - deriv g (F p x) * (F p' x - F p x)| +
              |deriv g (F p x) * (F p' x - F p x - fderiv ℝ F p (p' - p) x)| := abs_add_le _ _
        _ ≤ c / 2 * ‖p' - p‖ + c / 2 * ‖p' - p‖ := add_le_add ht1 ht2
        _ = c * ‖p' - p‖ := by ring
    have hgF'_cont : ContinuousOn gF' (ball p₀ r) := by
      intro p hp
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hFc : ContinuousAt F p := (hrsub hp).2.1.1.continuousAt
      obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp hFc (ε / (M₂ + 1)) (by positivity)
      refine ⟨η, hη0, fun p' hp' hdist => ?_⟩
      rw [dist_eq_norm]
      have hnorm : ‖gF' p' - gF' p‖ ≤ M₂ * ‖F p' - F p‖ := by
        refine (BoundedContinuousFunction.norm_le (mul_nonneg hM₂0 (norm_nonneg _))).mpr fun x => ?_
        change |gF' p' x - gF' p x| ≤ M₂ * ‖F p' - F p‖
        simp only [gF', hp', hp, ↓reduceDIte, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk]
        refine (hg'_lip (F p x) (hF_mem p hp x) (F p' x) (hF_mem p' hp' x)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hM₂0
        have := (F p' - F p).norm_coe_le_norm x
        rwa [Real.norm_eq_abs] at this
      have hFp' : ‖F p' - F p‖ < ε / (M₂ + 1) := by simpa [dist_eq_norm] using hη hdist
      calc ‖gF' p' - gF' p‖ ≤ M₂ * ‖F p' - F p‖ := hnorm
        _ ≤ (M₂ + 1) * ‖F p' - F p‖ := by nlinarith [norm_nonneg (F p' - F p)]
        _ < (M₂ + 1) * (ε / (M₂ + 1)) := mul_lt_mul_of_pos_left hFp' (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hF_fd_cont : ContinuousOn (fderiv ℝ F) (ball p₀ r) := by
      have h1 := (hF_on.mono fun p hp => (hrsub hp).1).continuousOn_fderivWithin
        isOpen_ball.uniqueDiffOn le_rfl
      exact h1.congr fun p hp => (fderivWithin_of_isOpen isOpen_ball hp).symm
    have hDG_cont : ContinuousOn DG (ball p₀ r) :=
      ((bcfMulCLM.continuous.comp_continuousOn hgF'_cont).clm_comp hF_fd_cont)
    exact (contDiffOn_one_of_hasFDerivAt isOpen_ball hG_fd hDG_cont).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hr0))
  · have : IsEmpty K := not_nonempty_iff.mp hK
    have hG0 : G = fun _ => 0 := by ext p x; exact isEmptyElim x
    rw [hG0]
    exact contDiffAt_const

set_option maxHeartbeats 1000000 in
/-- **Universal Banach-valued `C¹` ODE flow theorem.**
For any `C¹` vector field `G : ℝ → E → E` on `[a, b]`, any solution `y₀` on `[a, b]`, and any
`ContDiffAt ℝ 1` initial-value map `y0 : V → E` with `y0 r₀ = y₀ a`, there exists an open ball
`ball r₀ ρ` on which the ODE flow `Φ : V → (Icc a b →ᵇ E)` exists, is Lipschitz in `y0 r`,
agrees with `y₀` at `r₀`, and is **`ContDiffOn ℝ 1`** into `Icc a b →ᵇ E` (and hence pointwise
`ContDiffOn ℝ 1` at every `x ∈ Icc a b`). -/
theorem ode_flow_contDiffOn {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hGc : Continuous fun p : ℝ × E => G p.1 p.2)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    {y₀ : ℝ → E} (hy₀c : ContinuousOn y₀ (Icc a b))
    (hy₀ : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (G x (y₀ x)) (Ici x) x)
    {y0 : V → E} {r₀ : V} (hy0cd : ContDiffAt ℝ 1 y0 r₀) (hy0r : y0 r₀ = y₀ a) :
    ∃ ρ > 0, ∃ Kc ≥ 0, ∃ y : ℝ → V → E, ∃ Φ : V → (Icc a b →ᵇ E),
      (∀ r ∈ ball r₀ ρ, y a r = y0 r ∧ ContinuousOn (fun x => y x r) (Icc a b) ∧
        (∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)) ∧
      (∀ x ∈ Icc a b, y x r₀ = y₀ x) ∧
      (∀ r ∈ ball r₀ ρ, ∀ x : Icc a b, Φ r x = y (x : ℝ) r) ∧
      (∀ r ∈ ball r₀ ρ, ∀ r' ∈ ball r₀ ρ, ∀ x ∈ Icc a b,
        ‖y x r - y x r'‖ ≤ Kc * ‖y0 r - y0 r'‖) ∧
      ContDiffOn ℝ 1 Φ (ball r₀ ρ) ∧
      (∀ x ∈ Icc a b, ContDiffOn ℝ 1 (fun r => y x r) (ball r₀ ρ)) := by
  -- 1. Local `C¹` ball for `y0` and local ODE family from `ode_family_near`.
  classical
  obtain ⟨U₀, hU₀_mem, hy0_on⟩ := hy0cd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.mp hU₀_mem
  have hy0_fd : ∀ r ∈ ball r₀ ρ₀, HasFDerivAt y0 (fderiv ℝ y0 r) r := fun r hr =>
    ((hy0_on.differentiableOn one_ne_zero).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hr) hρ₀sub)).hasFDerivAt
  have hy0_fcont : ContinuousOn (fderiv ℝ y0) (ball r₀ ρ₀) :=
    ((hy0_on.mono hρ₀sub).continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      fun r hr => (fderivWithin_of_isOpen isOpen_ball hr).symm
  obtain ⟨ρ₁, hρ₁, K, hK, y, hy⟩ := ode_family_near hab hGc hDG hDGc hy₀c hy₀
    hy0cd.continuousAt hy0r
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₀c
  set R : ℝ := |M₀| + 1
  have hy₀R : ∀ x ∈ Icc a b, ‖y₀ x‖ + 1 ≤ R := fun x hx => by
    have := hM₀ x hx; have := le_abs_self M₀; linarith
  obtain ⟨ρ₂, hρ₂, hρ₂y⟩ := Metric.continuousAt_iff.mp hy0cd.continuousAt (1 / (K + 1)) (by positivity)
  set ρ : ℝ := min (min ρ₀ ρ₁) ρ₂
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₀ hρ₁) hρ₂
  have hb0 : ∀ r ∈ ball r₀ ρ, r ∈ ball r₀ ρ₀ := fun r hr =>
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hr
  have hb1 : ∀ r ∈ ball r₀ ρ, r ∈ ball r₀ ρ₁ := fun r hr =>
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hr
  -- 2. Solutions stay in compact convex ball `S = closedBall 0 R`, and are Lipschitz in `y0 r`.
  set S : Set E := closedBall (0 : E) R
  have hyS : ∀ r ∈ ball r₀ ρ, ∀ x ∈ Icc a b, y x r ∈ S := by
    intro r hr x hx
    have h1 := (hy r (hb1 r hr)).2.2.2 x hx
    have h2 : dist r r₀ < ρ₂ := lt_of_lt_of_le hr (min_le_right _ _)
    have h3 := hρ₂y h2
    rw [dist_eq_norm, hy0r] at h3
    have h4 : K * ‖y0 r - y₀ a‖ ≤ 1 := by
      have : K * ‖y0 r - y₀ a‖ ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left h3.le hK
      have : K * (1 / (K + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
      linarith
    rw [mem_closedBall, dist_zero_right]
    have := norm_sub_norm_le (y x r) (y₀ x)
    linarith [hy₀R x hx]
  have hcpt : IsCompact (Icc a b ×ˢ S) := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hDGc.continuousOn
  set L : ℝ := |L₀|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hDGb : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L :=
    fun x hx z hz => (hL₀ (x, z) ⟨hx, hz⟩).trans (le_abs_self _)
  set T : ℝ := b - a
  have hT0 : 0 ≤ T := sub_nonneg.mpr hab
  set Kc : ℝ := exp (L * T)
  have hKc0 : 0 < Kc := exp_pos _
  have hr₀ : r₀ ∈ ball r₀ ρ := mem_ball_self hρ0
  have hbase : ∀ x ∈ Icc a b, y x r₀ = y₀ x := by
    intro x hx
    have := (hy r₀ (hb1 r₀ hr₀)).2.2.2 x hx
    rw [hy0r, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hlipr : ∀ r ∈ ball r₀ ρ, ∀ r' ∈ ball r₀ ρ, ∀ x ∈ Icc a b,
      ‖y x r - y x r'‖ ≤ Kc * ‖y0 r - y0 r'‖ := by
    intro r hr r' hr' x hx
    obtain ⟨h0, hc, hd, -⟩ := hy r (hb1 r hr)
    obtain ⟨h0', hc', hd', -⟩ := hy r' (hb1 r' hr')
    have := ode_dist_le (convex_closedBall (0 : E) R) hL0 hDG hDGb hc hd (hyS r hr) hc' hd'
      (hyS r' hr') x hx
    rw [h0, h0'] at this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hx.2]) hL0)) (norm_nonneg (y0 r - y0 r'))
  -- 3. Package `Φ : V → (Icc a b →ᵇ E)` and variational derivative `J_r` at every `r ∈ ball r₀ ρ`.
  let Φ : V → (Icc a b →ᵇ E) := fun r =>
    if hr : r ∈ ball r₀ ρ then
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : Icc a b => y (x : ℝ) r,
          (hy r (hb1 r hr)).2.1.comp_continuous continuous_subtype_val fun x => x.2⟩
    else 0
  have hΦ_eq : ∀ r ∈ ball r₀ ρ, ∀ x : Icc a b, Φ r x = y (x : ℝ) r := by
    intro r hr x; simp only [Φ, hr, ↓reduceDIte]; rfl
  have hexJ : ∀ r, ∃ J : ℝ → (V →L[ℝ] E),
      r ∈ ball r₀ ρ →
        J a = fderiv ℝ y0 r ∧
        (∀ x ∈ Icc a b, HasDerivAt J ((DG x (y x r)).comp (J x)) x) ∧
        (∀ c > 0, ∀ᶠ r' in 𝓝 r, ∀ x ∈ Icc a b, ‖y x r' - y x r - J x (r' - r)‖ ≤ c * ‖r' - r‖) := by
    intro r
    by_cases hr : r ∈ ball r₀ ρ
    · obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp isOpen_ball r hr
      obtain ⟨J, hJa, hJd, -, hJunif⟩ := ode_initial_fderiv hab hδ0 (convex_closedBall 0 R)
        (isCompact_closedBall 0 R) hDG hDGc
        (fun r' hr' => ⟨(hy r' (hb1 r' (hδsub hr'))).2.1, (hy r' (hb1 r' (hδsub hr'))).2.2.1⟩)
        (fun r' hr' => hyS r' (hδsub hr'))
        (fun r' hr' => (hy r' (hb1 r' (hδsub hr'))).1)
        (hy0_fd r (hb0 r hr))
      exact ⟨J, fun _ => ⟨hJa, hJd, hJunif⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hr⟩
  choose J hJ using hexJ
  have hJc : ∀ r ∈ ball r₀ ρ, ContinuousOn (J r) (Icc a b) := fun r hr x hx =>
    ((hJ r hr).2.1 x hx).continuousAt.continuousWithinAt
  let DΦ : V → (V →L[ℝ] (Icc a b →ᵇ E)) := fun r =>
    if hr : r ∈ ball r₀ ρ then bcfOfFamilyCLM (J r) (hJc r hr) else 0
  have hDΦ_apply : ∀ r ∈ ball r₀ ρ, ∀ v : V, ∀ x : Icc a b, DΦ r v x = J r (x : ℝ) v := by
    intro r hr v x; simp only [DΦ, hr, ↓reduceDIte, bcfOfFamilyCLM_apply]
  -- 4. `HasFDerivAt Φ (DΦ r) r` for every `r ∈ ball r₀ ρ`.
  have hΦ_fd : ∀ r ∈ ball r₀ ρ, HasFDerivAt Φ (DΦ r) r := by
    intro r hr
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [isOpen_ball.mem_nhds hr, (hJ r hr).2.2 c hc] with r' hr' hunif
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg _))).mpr fun x => ?_
    change ‖Φ r' x - Φ r x - DΦ r (r' - r) x‖ ≤ c * ‖r' - r‖
    rw [hΦ_eq r' hr' x, hΦ_eq r hr x, hDΦ_apply r hr (r' - r) x]
    exact hunif x x.2
  -- 5. Continuity of `r ↦ DΦ r` on `ball r₀ ρ` via Grönwall stability of the variational ODE.
  have hDG_unif : UniformContinuousOn (fun p : ℝ × E => DG p.1 p.2) (Icc a b ×ˢ S) :=
    hcpt.uniformContinuousOn_of_continuous hDGc.continuousOn
  have hDΦ_cont : ContinuousOn DΦ (ball r₀ ρ) := by
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Bound `‖J r x‖ ≤ ‖fderiv ℝ y0 r‖ * Kc` on `Icc a b` by Grönwall.
    set M_r : ℝ := ‖fderiv ℝ y0 r‖ * Kc
    have hMr0 : 0 ≤ M_r := mul_nonneg (norm_nonneg _) hKc0.le
    have hJr_bd : ∀ x ∈ Icc a b, ‖J r x‖ ≤ M_r := by
      have hG := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := J r) (f' := fun x => (DG x (y x r)).comp (J r x))
        (δ := ‖fderiv ℝ y0 r‖) (K := L) (ε := 0)
        (hJc r hr)
        (fun x hx => ((hJ r hr).2.1 x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
        (by rw [(hJ r hr).1])
        (fun x hx => by
          have hxI := Ico_subset_Icc_self hx
          have h1 := ContinuousLinearMap.opNorm_comp_le (DG x (y x r)) (J r x)
          have h2 := hDGb x hxI (y x r) (hyS r hr x hxI)
          have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (J r x))
          linarith)
      intro x hx
      have h1 := (hG x hx).trans (gronwallBound_le (norm_nonneg _) hL0 le_rfl (sub_nonneg.mpr hx.1))
      rw [zero_mul, add_zero] at h1
      have h2 : exp (L * (x - a)) ≤ Kc :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL0)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    -- Tolerances for `fderiv ℝ y0` and `DG`.
    set η₁ : ℝ := ε / (2 * Kc)
    set η₂ : ℝ := ε / (2 * Kc * (M_r + 1) * (T + 1))
    have hη₁ : 0 < η₁ := by positivity
    have hη₂ : 0 < η₂ := by positivity
    obtain ⟨δ_DG, hδDG0, hδDG⟩ := Metric.uniformContinuousOn_iff.mp hDG_unif η₂ hη₂
    -- Continuity of `fderiv ℝ y0` and `y0` at `r`.
    have hfd_c : ContinuousAt (fderiv ℝ y0) r :=
      (hy0_fcont r (hb0 r hr)).continuousAt (isOpen_ball.mem_nhds (hb0 r hr))
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp hfd_c η₁ hη₁
    have hy0_c : ContinuousAt y0 r := (hy0_fd r (hb0 r hr)).continuousAt
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousAt_iff.mp hy0_c (δ_DG / (Kc + 1)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun r' hr' hdist => ?_⟩
    have hdist1 : dist r' r < δ₁ := hdist.trans_le (min_le_left _ _)
    have hdist2 : dist r' r < δ₂ := hdist.trans_le (min_le_right _ _)
    have hZ0 : ‖fderiv ℝ y0 r' - fderiv ℝ y0 r‖ ≤ η₁ := by
      have := hδ₁ hdist1; rw [dist_eq_norm] at this; exact this.le
    have hDG_diff : ∀ x ∈ Icc a b, ‖DG x (y x r') - DG x (y x r)‖ ≤ η₂ := by
      intro x hx
      have hy_dist : dist (y x r') (y x r) < δ_DG := by
        rw [dist_eq_norm]
        have h1 := hlipr r' hr' r hr x hx
        have h2 : ‖y0 r' - y0 r‖ < δ_DG / (Kc + 1) := by simpa [dist_eq_norm] using hδ₂ hdist2
        calc ‖y x r' - y x r‖ ≤ Kc * ‖y0 r' - y0 r‖ := h1
          _ ≤ (Kc + 1) * ‖y0 r' - y0 r‖ := by nlinarith [norm_nonneg (y0 r' - y0 r)]
          _ < (Kc + 1) * (δ_DG / (Kc + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = δ_DG := mul_div_cancel₀ δ_DG (by positivity)
      have hp_dist : dist ((x, y x r') : ℝ × E) (x, y x r) < δ_DG := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδDG0 hy_dist
      have h := hδDG (x, y x r') ⟨hx, hyS r' hr' x hx⟩ (x, y x r) ⟨hx, hyS r hr x hx⟩ hp_dist
      rw [dist_eq_norm] at h
      exact h.le
    -- Apply Grönwall to `Z x = J r' x - J r x`.
    set Z : ℝ → (V →L[ℝ] E) := fun x => J r' x - J r x
    have hZ_gron : ∀ x ∈ Icc a b, ‖Z x‖ ≤ (η₁ + η₂ * M_r * T) * Kc := by
      have hG := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := Z) (f' := fun x => (DG x (y x r')).comp (J r' x) - (DG x (y x r)).comp (J r x))
        (δ := η₁) (K := L) (ε := η₂ * M_r)
        ((hJc r' hr').sub (hJc r hr))
        (fun x hx => (((hJ r' hr').2.1 x (Ico_subset_Icc_self hx)).sub
          ((hJ r hr).2.1 x (Ico_subset_Icc_self hx))).hasDerivWithinAt)
        (by simp only [Z, (hJ r' hr').1, (hJ r hr).1]; exact hZ0)
        (fun x hx => by
          have hxI := Ico_subset_Icc_self hx
          have hsplit : (DG x (y x r')).comp (J r' x) - (DG x (y x r)).comp (J r x) =
              (DG x (y x r')).comp (Z x) + (DG x (y x r') - DG x (y x r)).comp (J r x) := by
            ext v; simp [Z]
          rw [hsplit]
          have h1 : ‖(DG x (y x r')).comp (Z x)‖ ≤ L * ‖Z x‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hDGb x hxI _ (hyS r' hr' x hxI)) (norm_nonneg _))
          have h2 : ‖(DG x (y x r') - DG x (y x r)).comp (J r x)‖ ≤ η₂ * M_r :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hDG_diff x hxI) (hJr_bd x hxI) (norm_nonneg _) hη₂.le)
          exact (norm_add_le _ _).trans (add_le_add h1 h2))
      intro x hx
      have h1 := (hG x hx).trans (gronwallBound_le hη₁.le hL0 (mul_nonneg hη₂.le hMr0) (sub_nonneg.mpr hx.1))
      have h2 : x - a ≤ T := by linarith [hx.2]
      have h3 : η₁ + η₂ * M_r * (x - a) ≤ η₁ + η₂ * M_r * T :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (mul_nonneg hη₂.le hMr0))
      have h4 : exp (L * (x - a)) ≤ Kc :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hL0)
      exact h1.trans (mul_le_mul h3 h4 (exp_pos _).le (by positivity))
    -- Convert `‖Z x‖` bound into `dist (DΦ r') (DΦ r) < ε`.
    have hη_bound : (η₁ + η₂ * M_r * T) * Kc < ε := by
      have h1 : η₁ * Kc = ε / 2 := by
        simp only [η₁]; field_simp
      have h2 : η₂ * M_r * T * Kc < ε / 2 := by
        have hMT : M_r * T < (M_r + 1) * (T + 1) := by nlinarith
        have hpos : 0 < 2 * Kc * (M_r + 1) * (T + 1) := by positivity
        have e : η₂ * M_r * T * Kc = (ε / 2) * ((M_r * T) / ((M_r + 1) * (T + 1))) := by
          simp only [η₂]; field_simp
        rw [e]
        have hfrac : (M_r * T) / ((M_r + 1) * (T + 1)) < 1 :=
          (div_lt_one (by positivity)).mpr hMT
        nlinarith
      linarith
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hη_bound
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    change ‖DΦ r' v x - DΦ r v x‖ ≤ (η₁ + η₂ * M_r * T) * Kc * ‖v‖
    rw [hDΦ_apply r' hr' v x, hDΦ_apply r hr v x]
    have hsub : J r' (x : ℝ) v - J r (x : ℝ) v = Z (x : ℝ) v := rfl
    rw [hsub]
    exact (Z (x : ℝ)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hZ_gron x x.2) (norm_nonneg v))
  -- 6. Assemble `ContDiffOn ℝ 1 Φ` and pointwise `ContDiffOn ℝ 1`.
  have hΦ_cd : ContDiffOn ℝ 1 Φ (ball r₀ ρ) :=
    contDiffOn_one_of_hasFDerivAt isOpen_ball hΦ_fd hDΦ_cont
  refine ⟨ρ, hρ0, Kc, hKc0.le, y, Φ,
    fun r hr => ⟨(hy r (hb1 r hr)).1, (hy r (hb1 r hr)).2.1, (hy r (hb1 r hr)).2.2.1⟩,
    hbase, hΦ_eq, hlipr, hΦ_cd, ?_⟩
  intro x hx
  let ev : (Icc a b →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : Icc a b)
  exact (ev.contDiff.comp_contDiffOn hΦ_cd).congr fun r hr => (hΦ_eq r hr ⟨x, hx⟩).symm

end ODEFlow

/-! ### Section 2: `C^∞` smoothness in `ξ`, smooth coefficient maps, and `coldregv3:inputs` -/

/-- **Smoothness in `ξ` for the cold BVP**: any solution `(U, U', w, w')` of the cold system
`ν U'' - a ξ U' + (μ - e^w) U = 0`, `w'' - a ξ w' + β e^w U - 2 a = 0` on a set `s` with unique
derivatives is `C^∞` (`ContDiffOn ℝ (⊤ : ℕ∞)`) on `s`. -/
theorem coldODE_contDiffOn {ν a μ β : ℝ} {U U' w w' : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hode : ∀ ξ ∈ s, HasDerivAt U (U' ξ) ξ ∧
      HasDerivAt U' ((a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) ξ ∧
      HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ) :
    ContDiffOn ℝ (⊤ : ℕ∞) U s ∧ ContDiffOn ℝ (⊤ : ℕ∞) U' s ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w s ∧ ContDiffOn ℝ (⊤ : ℕ∞) w' s := by
  have h1 : ∀ ξ ∈ s, HasDerivAt U (U' ξ) ξ := fun ξ hξ => (hode ξ hξ).1
  have h2 : ∀ ξ ∈ s, HasDerivAt U' ((a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) ξ :=
    fun ξ hξ => (hode ξ hξ).2.1
  have h3 : ∀ ξ ∈ s, HasDerivAt w (w' ξ) ξ := fun ξ hξ => (hode ξ hξ).2.2.1
  have h4 : ∀ ξ ∈ s, HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ :=
    fun ξ hξ => (hode ξ hξ).2.2.2
  have dOn : ∀ {g g' : ℝ → ℝ}, (∀ ξ ∈ s, HasDerivAt g (g' ξ) ξ) → DifferentiableOn ℝ g s :=
    fun hg ξ hξ => (hg ξ hξ).differentiableAt.differentiableWithinAt
  have h_nat : ∀ n : ℕ, ContDiffOn ℝ n U s ∧ ContDiffOn ℝ n U' s ∧
      ContDiffOn ℝ n w s ∧ ContDiffOn ℝ n w' s := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, contDiffOn_zero]
      exact ⟨fun ξ hξ => (h1 ξ hξ).continuousAt.continuousWithinAt,
        fun ξ hξ => (h2 ξ hξ).continuousAt.continuousWithinAt,
        fun ξ hξ => (h3 ξ hξ).continuousAt.continuousWithinAt,
        fun ξ hξ => (h4 ξ hξ).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      obtain ⟨c1, c2, c3, c4⟩ := ih
      have cid : ContDiffOn ℝ n (fun ξ : ℝ => ξ) s := contDiffOn_id
      have r2 : ContDiffOn ℝ n (fun ξ => (a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) s :=
        ((((contDiffOn_const.mul cid).mul c2).sub
          ((contDiffOn_const.sub c3.exp).mul c1))).div_const ν
      have r4 : ContDiffOn ℝ n (fun ξ => a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) s :=
        (((contDiffOn_const.mul cid).mul c4).sub ((contDiffOn_const.mul c3.exp).mul c1)).add
          contDiffOn_const
      have key : ∀ {g g' : ℝ → ℝ}, (∀ ξ ∈ s, HasDerivAt g (g' ξ) ξ) → ContDiffOn ℝ n g' s →
          ContDiffOn ℝ ((n : ℕ) + 1 : ℕ) g s := by
        intro g g' hg hg'
        rw [show (((n : ℕ) + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin hs]
        refine ⟨dOn hg, fun h => absurd h (by simp), ?_⟩
        exact hg'.congr fun ξ hξ => (hg ξ hξ).hasDerivWithinAt.derivWithin (hs ξ hξ)
      exact ⟨key h1 c2, key h2 r2, key h3 c4, key h4 r4⟩
  exact ⟨contDiffOn_infty.mpr fun n => (h_nat n).1,
    contDiffOn_infty.mpr fun n => (h_nat n).2.1,
    contDiffOn_infty.mpr fun n => (h_nat n).2.2.1,
    contDiffOn_infty.mpr fun n => (h_nat n).2.2.2⟩

/-- `jPow k` is `C^∞` on `ℝ` for every `k : ℕ`. -/
lemma contDiff_jPow (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (jPow k) := by
  have h : ∀ n : ℕ, ∀ k : ℕ, ContDiff ℝ n (jPow k) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun c => (hasDerivAt_jPow k c).continuousAt
    | succ n ih =>
      intro k
      rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun c => (hasDerivAt_jPow k c).differentiableAt, fun h => absurd h (by simp), ?_⟩
      have hderiv : deriv (jPow k) = jPow (k + 1) := by
        ext c; exact (hasDerivAt_jPow k c).deriv
      rw [hderiv]
      exact ih (k + 1)
  exact contDiff_infty.mpr fun n => h n k

/-- `P_*` is globally `C^∞` on `ℝ`. -/
lemma contDiff_Pstar : ContDiff ℝ (⊤ : ℕ∞) Pstar := by
  have heq : Pstar = fun a => 2 * a * jPow 0 a := by ext a; exact Pstar_eq_jPow a
  rw [heq]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_jPow 0)

/-- `W'(ξ; a) = Wd a ξ` is globally `C^∞` on `ℝ × ℝ`. -/
lemma contDiff_Wd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Wd p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => Wd p.1 p.2) = fun p => 2 * p.1 * p.2 * jPow 0 (p.1 * p.2 ^ 2) := by
    ext p; exact Wd_eq_jPow p.1 p.2
  rw [heq]
  exact ((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul
    ((contDiff_jPow 0).comp (contDiff_fst.mul (contDiff_snd.pow 2)))

/-- For fixed `c₀, Z`, `a ↦ ℓ_Z(a) = 1 - (Z + c₀)/P_*(a)` is `C^∞` on `Ioi 0`. -/
lemma contDiffOn_ellZ (c₀ Z : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (ellZ c₀ Z) (Ioi 0) := by
  refine contDiffOn_const.sub (contDiffOn_const.div contDiff_Pstar.contDiffOn ?_)
  intro a ha
  exact (Pstar_pos ha).ne'

/-- `bM ν c₀ a z = (1 + (z - c₀)/P_*(a)) √(a/ν)` is jointly `C^∞` at `(a, z)` for `ν > 0, a > 0`. -/
lemma contDiffAt_bM {ν c₀ a z : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => bM ν c₀ p.1 p.2) (a, z) := by
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Pstar p.1) (a, z) :=
    contDiff_Pstar.contDiffAt.comp (a, z) contDiffAt_fst
  have hxi : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => xiM c₀ p.1 p.2) (a, z) :=
    contDiffAt_const.add ((contDiffAt_snd.sub contDiffAt_const).div hP (Pstar_pos ha).ne')
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => √(p.1 / ν)) (a, z) :=
    (contDiffAt_sqrt (div_pos ha hν).ne').comp (a, z) (contDiffAt_fst.div_const ν)
  exact hxi.mul hsq

/-- `μ_K(a, z) = a σ(bM ν c₀ a z)` is jointly `C^∞` at `(a, z)` whenever `ν > 0`, `a > 0`,
and `1 < bM ν c₀ a z`. -/
lemma contDiffAt_muK {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ a z : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (hb : 1 < bM ν c₀ a z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) := by
  have hσ : ContDiffAt ℝ (⊤ : ℕ∞) (ColdFamily.sigmaOf K) (bM ν c₀ a z) :=
    (contDiffOn_sigmaOf hF).contDiffAt (Ici_mem_nhds hb)
  exact contDiffAt_fst.mul (hσ.comp (a, z) (contDiffAt_bM hν ha))

/-- The pulled-back depth `c ↦ (x ↦ pbD c x)` is `ContDiffOn ℝ 1` on `Ioi 0` into
`Icc (0 : ℝ) 1 →ᵇ ℝ`. -/
noncomputable def pbDBcf (c : ℝ) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => pbD c (x : ℝ), by
      have hc : Continuous (fun x : ℝ => depth c 1 x) := continuous_depth c 1
      refine (hc.comp continuous_subtype_val).congr fun x => ?_
      exact (pbD_eq_depth c x).symm⟩

lemma pbDBcf_apply (c : ℝ) (x : Icc (0 : ℝ) 1) : pbDBcf c x = pbD c (x : ℝ) := rfl

lemma contDiffOn_pbDBcf : ContDiffOn ℝ 1 pbDBcf (Ioi 0) := by
  -- Derivative `c ↦ (x ↦ ∫ σ in x..1, WdC c σ)` where `WdC c σ` is smooth on `ℝ × ℝ`.
  have hWdC_eq : ∀ c σ : ℝ,
      WdC c σ = 2 * σ * jPow 0 (c * σ ^ 2) + 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2) := by
    intro c σ
    have h1 : HasDerivAt (fun r => Wd r σ) (WdC c σ) c := hasDerivAt_Wd_param c σ
    have h2 : HasDerivAt (fun r => 2 * r * σ * jPow 0 (r * σ ^ 2))
        (2 * σ * jPow 0 (c * σ ^ 2) + 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2)) c := by
      have ha : HasDerivAt (fun r => 2 * r * σ) (2 * σ) c := by
        simpa using ((hasDerivAt_id' c).const_mul 2).mul_const σ
      have hlin : HasDerivAt (fun r : ℝ => r * σ ^ 2) (σ ^ 2) c := by
        simpa using (hasDerivAt_id' c).mul_const (σ ^ 2)
      have hb : HasDerivAt (fun r => jPow 0 (r * σ ^ 2)) (jPow 1 (c * σ ^ 2) * σ ^ 2) c :=
        HasDerivAt.comp (h₂ := jPow 0) (h := fun r => r * σ ^ 2) c (hasDerivAt_jPow 0 (c * σ ^ 2)) hlin
      set j0 : ℝ := jPow 0 (c * σ ^ 2)
      set j1 : ℝ := jPow 1 (c * σ ^ 2)
      exact (ha.mul hb).congr_deriv (by ring)
    have heq : (fun r => Wd r σ) = (fun r => 2 * r * σ * jPow 0 (r * σ ^ 2)) := by
      ext r; exact Wd_eq_jPow r σ
    rw [heq] at h1
    exact h1.unique h2
  have hWdC_cont : Continuous (fun p : ℝ × ℝ => WdC p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => WdC p.1 p.2) =
        fun p => 2 * p.2 * jPow 0 (p.1 * p.2 ^ 2) + 2 * p.1 * p.2 ^ 3 * jPow 1 (p.1 * p.2 ^ 2) := by
      ext p; exact hWdC_eq p.1 p.2
    rw [heq]
    have c0 := (contDiff_jPow 0).continuous
    have c1 := (contDiff_jPow 1).continuous
    fun_prop
  let DpbD : ℝ → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun c =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => ∫ σ in (x : ℝ)..1, WdC c σ, by
        have hprim : Continuous (fun t : ℝ => ∫ σ in (0 : ℝ)..t, WdC c σ) :=
          intervalIntegral.continuous_primitive (fun _ _ =>
            (hWdC_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) 0
        have heq : (fun x : Icc (0 : ℝ) 1 => ∫ σ in (x : ℝ)..1, WdC c σ) =
            fun (x : Icc (0 : ℝ) 1) => (∫ σ in (0 : ℝ)..1, WdC c σ) - (∫ σ in (0 : ℝ)..(x : ℝ), WdC c σ) := by
          ext x
          exact (intervalIntegral.integral_interval_sub_left
            ((hWdC_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
            ((hWdC_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 x)).symm
        rw [heq]
        exact continuous_const.sub (hprim.comp continuous_subtype_val)⟩
  let f' : ℝ → (ℝ →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ)) := fun c =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (DpbD c)
  have hDpbD_cont : Continuous DpbD := by
    rw [continuous_iff_continuousAt]
    intro c
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcpt : IsCompact (Icc (c - 1) (c + 1) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous hWdC_cont.continuousOn) (ε / 2) (by positivity)
    refine ⟨min δ 1, lt_min hδ0 one_pos, fun c' hc' => ?_⟩
    rw [dist_eq_norm]
    have hc'1 : c' ∈ Icc (c - 1) (c + 1) := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using hc'.trans_le (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hc1 : c ∈ Icc (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
    have hle : ‖DpbD c' - DpbD c‖ ≤ ε / 2 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      change |(∫ σ in (x : ℝ)..1, WdC c' σ) - (∫ σ in (x : ℝ)..1, WdC c σ)| ≤ ε / 2
      have hcont_c' : Continuous (WdC c') := by
        have h : WdC c' = fun σ => 2 * σ * jPow 0 (c' * σ ^ 2) + 2 * c' * σ ^ 3 * jPow 1 (c' * σ ^ 2) :=
          funext (hWdC_eq c')
        rw [h]
        have c0 := (contDiff_jPow 0).continuous
        have c1 := (contDiff_jPow 1).continuous
        fun_prop
      have hcont_c : Continuous (WdC c) := by
        have h : WdC c = fun σ => 2 * σ * jPow 0 (c * σ ^ 2) + 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2) :=
          funext (hWdC_eq c)
        rw [h]
        have c0 := (contDiff_jPow 0).continuous
        have c1 := (contDiff_jPow 1).continuous
        fun_prop
      rw [← intervalIntegral.integral_sub (hcont_c'.intervalIntegrable _ _)
        (hcont_c.intervalIntegrable _ _)]
      have hb : ∀ σ ∈ Set.uIoc (x : ℝ) 1, ‖WdC c' σ - WdC c σ‖ ≤ ε / 2 := by
        intro σ hσ
        rw [uIoc_of_le x.2.2] at hσ
        have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨x.2.1.trans hσ.1.le, hσ.2⟩
        have hpd : dist ((c', σ) : ℝ × ℝ) (c, σ) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt (hc'.trans_le (min_le_left _ _)) hδ0
        have h := hδ (c', σ) ⟨hc'1, hσI⟩ (c, σ) ⟨hc1, hσI⟩ hpd
        rw [dist_eq_norm] at h
        exact h.le
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs] at hint
      have hlen : |1 - (x : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr x.2.2)]; linarith [x.2.1]
      exact hint.trans (mul_le_of_le_one_right (by positivity) hlen)
    linarith
  refine contDiffOn_one_of_hasFDerivAt (f' := f') isOpen_Ioi (fun c _ => ?_) ?_
  · -- `HasFDerivAt pbDBcf (f' c) c` by MVT + continuity of `DpbD`.
    have hd : HasDerivAt pbDBcf (DpbD c) c := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hDpbD_cont.continuousAt (x := c)) ε hε
      filter_upwards [ball_mem_nhds c hδ0] with c' hc'
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr fun x => ?_
      change |pbD c' x - pbD c x - (c' - c) * DpbD c x| ≤ ε * |c' - c|
      rw [pbD_eq_depth, pbD_eq_depth]
      have h := (convex_segment c c').norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => depth r 1 x - DpbD c x * r)
        (f' := fun r => DpbD r x - DpbD c x)
        (fun r _ => (((hasDerivAt_depth_param r x.2).sub
          ((hasDerivAt_id' r).const_mul (DpbD c x))).congr_deriv (by simp [DpbD])).hasDerivWithinAt)
        (fun r hr => by
          have hr_ball : dist r c < δ := by
            have := (convex_ball c δ).segment_subset (mem_ball_self hδ0) hc' hr
            rwa [mem_ball] at this
          have h1 := (DpbD r - DpbD c).norm_coe_le_norm x
          have h2 : ‖DpbD r - DpbD c‖ < ε := by simpa [dist_eq_norm] using hδ hr_ball
          exact h1.trans h2.le)
        (left_mem_segment ℝ c c') (right_mem_segment ℝ c c')
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      have heq : depth c' 1 x - DpbD c x * c' - (depth c 1 x - DpbD c x * c) =
          depth c' 1 x - depth c 1 x - (c' - c) * DpbD c x := by ring
      rwa [heq] at h
    exact hd.hasFDerivAt
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ (Icc (0 : ℝ) 1 →ᵇ ℝ) (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      hDpbD_cont).continuousOn

set_option maxHeartbeats 600000 in
/-- **Equation `coldregv3:inputs` (complete theorem)**:
For bounded `c₀`, every sufficiently large `β`, `ν ∈ [1/2, 1]`, `|a - a_c(β)| ≤ 1`, `|z - c₀| ≤ 1`:
1. `a ≍ log β` (`log β ≤ a ≤ 3 log β`);
2. `P_*(a) ≍ β a` (`(1/32) β a ≤ P_*(a) ≤ 32 β a`);
3. `μ_K(a, z) ≤ 410 a / β`;
4. `δ_μ = μ_K(a, z) / (ν P_*(a)²) ≤ 400000 / (β³ a)`;
5. `(a, z) ↦ μ_K(a, z)` is `C^∞` at `(a, z)` and
   `|∂_a μ_K| + |∂_z μ_K| ≤ 4 μ_K(a, z)`. -/
theorem coldregv3_inputs {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (c₀ : ℝ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      (log β ≤ a ∧ a ≤ 3 * log β) ∧
      (1 / 32 * (β * a) ≤ Pstar a ∧ Pstar a ≤ 32 * (β * a)) ∧
      (0 < muK K ν c₀ a z ∧ muK K ν c₀ a z ≤ 410 * a / β) ∧
      muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ 400000 / (β ^ 3 * a) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) ∧
      |fderiv ℝ (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) (1, 0)| +
        |fderiv ℝ (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) (0, 1)| ≤
          4 * muK K ν c₀ a z := by
  obtain ⟨β₁, hA1, -, hroot⟩ := hF.coldA_spec
  obtain ⟨A₂, hA₂, hmu_curve⟩ := hF.mu_curve
  refine ⟨max (max (β₁ + 1) (exp (max A₂ 400 + 20))) 2, le_max_of_le_right (by norm_num),
    fun β hβ ν hν a z ha hz => ?_⟩
  have hβ₁ : β₁ < β := by
    have := le_max_left (β₁ + 1) (exp (max A₂ 400 + 20))
    have := le_max_left (max (β₁ + 1) (exp (max A₂ 400 + 20))) 2
    linarith
  have hβe : exp (max A₂ 400 + 20) ≤ β :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hlogβ : max A₂ 400 + 20 ≤ log β := by
    rw [← log_exp (max A₂ 400 + 20)]
    exact log_le_log (exp_pos _) hβe
  have hA₂0 : 400 ≤ max A₂ 400 := le_max_right _ _
  obtain ⟨-, hAc1, -, hac, hPac, -, hmu_bd⟩ := hroot ν hν c₀ β hβ₁
  have hll : log (log β) ≤ log β / 2 := log_le_half (by linarith)
  have hlo_a : log β ≤ a := by
    have h1 := (abs_le.mp hac).1; have h2 := (abs_le.mp ha).1; linarith
  have hhi_a : a ≤ 3 * log β := by
    have h1 := (abs_le.mp hac).2; have h2 := (abs_le.mp ha).2; linarith
  have haA₂ : A₂ ≤ a := (le_max_left _ _).trans (by linarith)
  have ha400 : 400 ≤ a := (le_max_right _ _).trans (by linarith)
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP_hi : Pstar a ≤ 32 * (β * a) := by
    have := Pstar_le_of_near (by linarith) ha hβ0 hPac
    linarith
  -- Lower bound `Pstar a ≥ (1/32) β a` via `Pstar_bounds` + `Pstar (acRoot) ≥ β acRoot - 2 β`.
  have hP_lo : 1 / 32 * (β * a) ≤ Pstar a := by
    set ac := acRoot K K' ν c₀ (coldA K K') β
    have hac100 : 100 ≤ ac := by linarith [hAc1]
    have hPa_ge : √a * exp (a / 2) ≤ Pstar a := (Pstar_bounds (by linarith)).1
    have hPac_le : Pstar ac ≤ 4 * √ac * exp (ac / 2) := (Pstar_bounds (by linarith)).2
    have hPac_ge : β * (ac - 2) ≤ Pstar ac := by linarith [(abs_le.mp hPac).1]
    have hexp_ratio : exp (ac / 2) ≤ exp (1 / 2) * exp (a / 2) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [(abs_le.mp ha).1])
    have hsqrt_ratio : √ac ≤ 2 * √a := by
      have : ac ≤ 4 * a := by linarith [(abs_le.mp ha).1]
      calc √ac ≤ √(4 * a) := sqrt_le_sqrt this
        _ = √(2 ^ 2) * √a := by rw [show (4 : ℝ) * a = 2 ^ 2 * a by ring, sqrt_mul (by positivity)]
        _ = 2 * √a := by rw [sqrt_sq (by norm_num)]
    have he12 : exp (1 / 2 : ℝ) ≤ 2 := exp_half_lt_two.le
    have h1 : Pstar ac ≤ 16 * Pstar a := by
      calc Pstar ac ≤ 4 * √ac * exp (ac / 2) := hPac_le
        _ ≤ 4 * (2 * √a) * (2 * exp (a / 2)) := by
            have h1 := mul_le_mul_of_nonneg_left hsqrt_ratio (by norm_num : (0 : ℝ) ≤ 4)
            have h2 := hexp_ratio.trans (mul_le_mul_of_nonneg_right he12 (exp_pos _).le)
            exact mul_le_mul h1 h2 (exp_pos _).le (by positivity)
        _ = 16 * (√a * exp (a / 2)) := by ring
        _ ≤ 16 * Pstar a := mul_le_mul_of_nonneg_left hPa_ge (by norm_num)
    have h2 : a / 2 ≤ ac - 2 := by linarith [(abs_le.mp ha).2]
    have h3 : β * (a / 2) ≤ 16 * Pstar a :=
      (mul_le_mul_of_nonneg_left h2 hβ0.le).trans (hPac_ge.trans h1)
    linarith
  obtain ⟨hmu_hi, hdelta_hi⟩ := hmu_bd a z ha hz
  have hmu_pos : 0 < muK K ν c₀ a z := hF.muK_pos hν ha400 hz
  -- `bM > 1` so `muK` is `C^∞` at `(a, z)`.
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400
  have hP0 : 0 < Pstar a := by nlinarith
  have hb1 : 1 < bM ν c₀ a z := by
    have hζ2 : 1 / 2 ≤ xiM c₀ a z := by
      show 1 / 2 ≤ 1 + (z - c₀) / Pstar a
      have h1 : -1 ≤ z - c₀ := (abs_le.mp hz).1
      have h2 : -1 / Pstar a ≤ (z - c₀) / Pstar a := div_le_div_of_nonneg_right h1 hP0.le
      have h3 : 1 / Pstar a ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
      linarith [show -1 / Pstar a = -(1 / Pstar a) by ring]
    have hr20 : 20 ≤ √(a / ν) := by
      rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt
      rw [le_div_iff₀ hν0]; nlinarith [hν.2]
    show 1 < xiM c₀ a z * √(a / ν); nlinarith
  have hmu_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) :=
    contDiffAt_muK hF hν0 ha0 hb1
  -- Directional derivative bounds from `hmu_curve` (keep `Mfn` opaque to prevent `whnf` unfolding `muK`).
  obtain ⟨Mfn, hMfn⟩ : ∃ M : ℝ × ℝ → ℝ, M = fun p => muK K ν c₀ p.1 p.2 := ⟨_, rfl⟩
  have hmu_cd' : ContDiffAt ℝ (⊤ : ℕ∞) Mfn (a, z) := hMfn ▸ hmu_cd
  have hmu_fd : HasFDerivAt Mfn (fderiv ℝ Mfn (a, z)) (a, z) :=
    (hmu_cd'.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Ma, hMa_d, hMa_b⟩ := hmu_curve ν hν c₀ (a := fun t => a + t) (z := fun _ => z)
    (t₀ := 0) (a' := 1) (z' := 0)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).const_add a) (hasDerivAt_const 0 z)
    (by simpa using haA₂) (by simpa using hz)
  obtain ⟨Mz, hMz_d, hMz_b⟩ := hmu_curve ν hν c₀ (a := fun _ => a) (z := fun t => z + t)
    (t₀ := 0) (a' := 0) (z' := 1)
    (hasDerivAt_const 0 a) (by simpa using (hasDerivAt_id' (0 : ℝ)).const_add z)
    (by simpa using haA₂) (by simpa using hz)
  have hpa : HasDerivAt (Mfn ∘ fun t : ℝ => (a + t, z)) (fderiv ℝ Mfn (a, z) (1, 0)) 0 := by
    have hta : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add a
    have hc : HasDerivAt (fun t : ℝ => ((a + t, z) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      hta.prodMk (hasDerivAt_const 0 z)
    have hfd' : HasFDerivAt Mfn (fderiv ℝ Mfn (a, z)) (a + 0, z) := by
      rwa [add_zero]
    exact hfd'.comp_hasDerivAt 0 hc
  have hpz : HasDerivAt (Mfn ∘ fun t : ℝ => (a, z + t)) (fderiv ℝ Mfn (a, z) (0, 1)) 0 := by
    have htz : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add z
    have hc : HasDerivAt (fun t : ℝ => ((a, z + t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 a).prodMk htz
    have hfd' : HasFDerivAt Mfn (fderiv ℝ Mfn (a, z)) (a, z + 0) := by
      rwa [add_zero]
    exact hfd'.comp_hasDerivAt 0 hc
  have hMa_d' : HasDerivAt (Mfn ∘ fun t : ℝ => (a + t, z)) Ma 0 := by
    have e : (Mfn ∘ fun t : ℝ => (a + t, z)) = fun t => muK K ν c₀ (a + t) z := by rw [hMfn]; rfl
    rw [e]; exact hMa_d
  have hMz_d' : HasDerivAt (Mfn ∘ fun t : ℝ => (a, z + t)) Mz 0 := by
    have e : (Mfn ∘ fun t : ℝ => (a, z + t)) = fun t => muK K ν c₀ a (z + t) := by rw [hMfn]; rfl
    rw [e]; exact hMz_d
  have eMa : fderiv ℝ Mfn (a, z) (1, 0) = Ma := hpa.unique hMa_d'
  have eMz : fderiv ℝ Mfn (a, z) (0, 1) = Mz := hpz.unique hMz_d'
  simp only [add_zero, abs_one, abs_zero, zero_add, mul_one] at hMa_b hMz_b
  have hsum : |fderiv ℝ (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) (1, 0)| +
      |fderiv ℝ (fun p : ℝ × ℝ => muK K ν c₀ p.1 p.2) (a, z) (0, 1)| ≤ 4 * muK K ν c₀ a z := by
    rw [← hMfn, eMa, eMz]; linarith only [hMa_b, hMz_b]
  exact ⟨⟨hlo_a, hhi_a⟩, ⟨hP_lo, hP_hi⟩, ⟨hmu_pos, hmu_hi⟩, hdelta_hi, hmu_cd, hsum⟩

/-! ### Section 3: Open cold shooting domain, canonical maps, and joint `ContDiffOn ℝ 1` -/

/-- The cold parameter space `ColdParam = ℝ × ℝ × ℝ × ℝ`, representing `(a, z, θ, β)`
(with the cut `Z` held fixed locally for parameter derivatives). -/
abbrev ColdParam := ℝ × ℝ × ℝ × ℝ

/-- Wide version of `ColdFamily.coldDataH_regimeZ` allowing `|z - c₀| ≤ 2`, so that the closed
cold regime box `|z - c₀| ≤ 1` sits strictly inside an open shooting domain. -/
lemma coldDataH_regimeZ_wide {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {c₀ Z ν a z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha4 : 400 ≤ a) (hh : 64 ≤ z + Z) (hZ0 : 0 ≤ Z + c₀)
    (hZ1 : Z + c₀ ≤ 7 * a) (hz : |z - c₀| ≤ 2) :
    ColdData ν a (muK K ν c₀ a z) (ellZ c₀ Z a) (Pstar a) 16 (UKc K ν c₀ a z)
      (UKc' K K' ν c₀ a z) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z a), ∫ t in (0 : ℝ)..ξ,
      (UKc K ν c₀ a z t / UKc K ν c₀ a z ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
        exp (-depth a (ellZ c₀ Z a) t / 2) ≤ 16 * kernelB (Pstar a) (ellZ c₀ Z a) ξ) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z a), ∫ t in (0 : ℝ)..ξ, exp (a * (ξ ^ 2 - t ^ 2) / 2) *
      exp (-depth a (ellZ c₀ Z a) t / 2) ≤ 16 * kernelB (Pstar a) (ellZ c₀ Z a) ξ) := by
  obtain ⟨hP270, hlogP, heaP⟩ := Pstar_large ha4
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hW1 : Wd a 1 = Pstar a := Wd_one ha0
  set P := Pstar a with hPdef
  set ℓ := ellZ c₀ Z a with hℓdef
  set h := z + Z with hhdef
  have ha2 : 400 * a ≤ a ^ 2 := by nlinarith
  have hP64 : 64 * a ≤ P := by nlinarith
  have hP0 : 0 < P := by nlinarith
  have hP1 : 1 ≤ P := by nlinarith
  have hh0 : h ≠ 0 := by linarith
  have hℓe : ℓ = 1 - (Z + c₀) / P := rfl
  have hZP : (Z + c₀) / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; nlinarith
  have hℓ1 : ℓ ≤ 1 := by rw [hℓe]; linarith [div_nonneg hZ0 hP0.le]
  have hℓ2 : 1 / 2 ≤ ℓ := by rw [hℓe]; linarith
  set ζ := xiM c₀ a z with hζdef
  have hζe : ζ = 1 + (z - c₀) / P := rfl
  have hζℓ : ζ - ℓ = h / P := by rw [hζe, hℓe, hhdef]; field_simp; ring
  have hhP : 0 < h / P := div_pos (by linarith) hP0
  have hζ2 : 1 / 2 ≤ ζ := by
    rw [hζe]
    have h1 : -2 ≤ z - c₀ := (abs_le.mp hz).1
    have h2 : -2 / P ≤ (z - c₀) / P := div_le_div_of_nonneg_right h1 hP0.le
    have h3 : 2 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    have e : -2 / P = -(2 / P) := by ring
    linarith
  set r := √(a / ν) with hrdef
  have hr20 : 20 ≤ r := by
    rw [hrdef, show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hr0 : 0 < r := by linarith
  set b := bM ν c₀ a z with hbdef
  have hbe : b = ζ * r := rfl
  have hb1 : 1 ≤ b := by rw [hbe]; nlinarith
  obtain ⟨hσmem, hσb⟩ := hF.sigmaOf_spec hb1
  set σ := ColdFamily.sigmaOf K b with hσdef
  have hσ0 : 0 < σ := hσmem.1
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by
    have := hF.isFirstZero hσ0
    rwa [hσb] at this
  refine ColdData.of_inputsH (R := P / h) (L₀ := 128 * log P) hν ha0 (by linarith) hℓ1 hP1
    (div_nonneg hP0.le (by linarith)) ?_ heaP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : P / h ≤ P / 64 := div_le_div_of_nonneg_left hP0.le (by norm_num) hh
    linarith
  · have e : exp (128 * log P / 8) = P ^ 16 := by
      rw [show 128 * log P / 8 = ((16 : ℕ) : ℝ) * log P by push_cast; ring, exp_nat_mul,
        exp_log hP0]
    rw [e]; exact pow_le_pow_right₀ hP1 (by norm_num)
  · intro s hs
    have hlogP0 : 0 ≤ log P := log_nonneg hP1
    have h1s : 1 - s ≤ (Z + c₀ + 128 * log P) / P := by
      have h1 : 1 - s ≤ 1 - (ℓ - 128 * log P / P) := by linarith [hs.1]
      rw [hℓe] at h1
      calc 1 - s ≤ 1 - (1 - (Z + c₀) / P - 128 * log P / P) := h1
        _ = (Z + c₀ + 128 * log P) / P := by ring
    have has : a * (1 - s) ≤ 1 / 2 := by
      have h2 : (Z + c₀ + 128 * log P) / P ≤ 135 * a / P :=
        div_le_div_of_nonneg_right (by linarith) hP0.le
      have h3 : a * (135 * a / P) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hP0]
        have e : a * (135 * a) = 135 * a ^ 2 := by ring
        rw [e]; linarith
      calc a * (1 - s) ≤ a * (135 * a / P) := mul_le_mul_of_nonneg_left (h1s.trans h2) ha0.le
        _ ≤ 1 / 2 := h3
    have hs0 : 0 ≤ s := by
      by_contra hneg
      push Not at hneg
      have : a * 1 ≤ a * (1 - s) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
      linarith
    have := Wd_ge_quarter ha0.le ⟨hs0, hs.2.trans hℓ1⟩ (by rw [hW1]; linarith) has
    rwa [hW1] at this
  · intro ξ hξ; exact (kummer_physical ha0 hν0 hsol hξ.1).1
  · intro ξ hξ; exact (kummer_physical ha0 hν0 hsol hξ.1).2
  · show K σ (0 * r) = 1; rw [zero_mul]; exact hsol.init
  · show r * K' σ (0 * r) = 0; rw [zero_mul, hsol.init', mul_zero]
  · intro ξ hξ
    have hξr : ξ * r ≤ b := by rw [hbe]; exact mul_le_mul_of_nonneg_right (by linarith [hξ.2]) hr0.le
    exact (hsol.K_mem hσ0 hbz ⟨mul_nonneg hξ.1 hr0.le, hξr⟩).2
  · intro t ξ ht htξ hξℓ
    have hξζ : ξ < ζ := by linarith
    have hyB : ξ * r < b := by rw [hbe]; exact mul_lt_mul_of_pos_right hξζ hr0
    have hx0 : 0 ≤ t * r := mul_nonneg ht hr0.le
    have hxy : t * r ≤ ξ * r := mul_le_mul_of_nonneg_right htξ hr0.le
    have hpos : 0 < K σ (ξ * r) := hbz.2.2 _ ⟨hx0.trans hxy, hyB⟩
    obtain ⟨c1, c2⟩ := concave_ratio hx0 hxy hyB (fun s hs => hsol.hK s hs.1)
      (hsol.antitoneOn_deriv hσ0 hbz) hbz.2.1 (fun s hs => hsol.deriv_nonpos hσ0 hbz hs)
    refine ⟨hpos, c1, c2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hpos.le
    have e : (ξ * r - t * r) / (b - ξ * r) = (ξ - t) / (ζ - ξ) := by
      rw [hbe, ← sub_mul, ← sub_mul, mul_div_mul_right _ _ hr0.ne']
    rw [e]
    have h1 : h / P ≤ ζ - ξ := by linarith
    have h2 : (ξ - t) / (ζ - ξ) ≤ (ξ - t) / (h / P) :=
      div_le_div_of_nonneg_left (by linarith) hhP h1
    have h3 : (ξ - t) / (h / P) = P / h * (ξ - t) := by field_simp
    linarith

/-- Open cold shooting domain in `ColdParam = (a, z, θ, β)` (at fixed `ν, c₀, Z`). -/
def ColdShootOpen (ν c₀ Z : ℝ) : Set ColdParam :=
  {p | 400 < p.1 ∧ |p.2.1 - c₀| < 2 ∧ 64 < p.2.1 + Z ∧ 0 ≤ Z + c₀ ∧ Z + c₀ < 7 * p.1 ∧
       0 < p.2.2.2 ∧ 20000 * (1 + p.2.2.2) * (exp p.2.2.1 / (ν * Pstar p.1 ^ 2)) < 1}

lemma isOpen_coldShootOpen {ν : ℝ} (hν : 0 < ν) (c₀ Z : ℝ) : IsOpen (ColdShootOpen ν c₀ Z) := by
  rw [Metric.isOpen_iff]
  intro p hp
  obtain ⟨ha400, hz2, hh64, hZ0, hZ1, hβ0, hq⟩ := hp
  have ha0 : 0 < p.1 := by linarith
  have hP0 : 0 < Pstar p.1 := Pstar_pos ha0
  have hPc : Continuous Pstar := contDiff_Pstar.continuous
  have hc1 : ContinuousAt (fun q : ColdParam => q.1) p := continuousAt_fst
  have hc2 : ContinuousAt (fun q : ColdParam => |q.2.1 - c₀|) p := by fun_prop
  have hc3 : ContinuousAt (fun q : ColdParam => q.2.1 + Z) p := by fun_prop
  have hc5 : ContinuousAt (fun q : ColdParam => 7 * q.1) p := by fun_prop
  have hc6 : ContinuousAt (fun q : ColdParam => q.2.2.2) p := by fun_prop
  have hc7 : ContinuousAt (fun q : ColdParam =>
      20000 * (1 + q.2.2.2) * (exp q.2.2.1 / (ν * Pstar q.1 ^ 2))) p := by
    have hden : ν * Pstar p.1 ^ 2 ≠ 0 := (mul_pos hν (pow_pos hP0 2)).ne'
    have hnum : ContinuousAt (fun q : ColdParam => exp q.2.2.1) p := by fun_prop
    have hbot : ContinuousAt (fun q : ColdParam => ν * Pstar q.1 ^ 2) p :=
      continuousAt_const.mul ((hPc.continuousAt.comp continuousAt_fst).pow 2)
    have hpre : ContinuousAt (fun q : ColdParam => 20000 * (1 + q.2.2.2)) p := by fun_prop
    exact hpre.mul (hnum.div hbot hden)
  have hev : ∀ᶠ q in 𝓝 p, q ∈ ColdShootOpen ν c₀ Z := by
    filter_upwards [hc1.tendsto.eventually (lt_mem_nhds ha400),
      hc2.tendsto.eventually (gt_mem_nhds hz2),
      hc3.tendsto.eventually (lt_mem_nhds hh64),
      hc5.tendsto.eventually (lt_mem_nhds hZ1),
      hc6.tendsto.eventually (lt_mem_nhds hβ0),
      hc7.tendsto.eventually (gt_mem_nhds hq)] with q h1 h2 h3 h5 h6 h7
    exact ⟨h1, h2, h3, hZ0, h5, h6, h7⟩
  exact Metric.mem_nhds_iff.mp hev

/-- Smallness and `ColdData` package on `ColdShootOpen ν c₀ Z`. -/
lemma coldShootOpen_data {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z) :
    ColdData ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) (Pstar p.1) 16
      (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1), ∫ t in (0 : ℝ)..ξ,
      (UKc K ν c₀ p.1 p.2.1 t / UKc K ν c₀ p.1 p.2.1 ξ) ^ 2 *
        exp (p.1 * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
        exp (-depth p.1 (ellZ c₀ Z p.1) t / 2) ≤ 16 * kernelB (Pstar p.1) (ellZ c₀ Z p.1) ξ) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1), ∫ t in (0 : ℝ)..ξ,
      exp (p.1 * (ξ ^ 2 - t ^ 2) / 2) *
        exp (-depth p.1 (ellZ c₀ Z p.1) t / 2) ≤ 16 * kernelB (Pstar p.1) (ellZ c₀ Z p.1) ξ) ∧
    9 * exp (p.2.2.1 + 1) * 16 / (ν * Pstar p.1 ^ 2) ≤ 1 / 2 ∧
    27 * p.2.2.2 * exp (p.2.2.1 + 1) * 16 / Pstar p.1 ^ 2 ≤ 1 / 2 ∧
    18 * p.2.2.2 * exp (p.2.2.1 + 1) * 16 / Pstar p.1 ^ 2 ≤ 1 / 2 ∧
    exp (p.2.2.1 + 1) * (144 / (ν * Pstar p.1 ^ 2)) ≤ 1 / 16 ∧
    2 * exp (p.2.2.1 + 1) * (ellZ c₀ Z p.1 ^ 2 * p.2.2.2) *
      (144 / (ellZ c₀ Z p.1 ^ 2 * Pstar p.1 ^ 2)) ≤ 1 / 16 := by
  obtain ⟨ha400, hz2, hh64, hZ0, hZ1, hβ0, hq⟩ := hp
  obtain ⟨hD, hK2, hK0⟩ := coldDataH_regimeZ_wide hF hν ha400.le hh64.le hZ0 hZ1.le hz2.le
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < p.1 := by linarith
  have hP0 : 0 < Pstar p.1 := Pstar_pos ha0
  have hℓ0 : 0 < ellZ c₀ Z p.1 := hD.hℓ
  set q : ℝ := exp p.2.2.1 / (ν * Pstar p.1 ^ 2) with hqdef
  have hq0 : 0 < q := by positivity
  have hβq0 : 0 < p.2.2.2 * q := mul_pos hβ0 hq0
  have hq1 : 20000 * q < 1 := by nlinarith
  have hβq1 : 20000 * (p.2.2.2 * q) < 1 := by nlinarith
  have he1 : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos 1
  have hν_le : exp 1 * ν ≤ exp 1 := by nlinarith [hν.2]
  have e1 : 9 * exp (p.2.2.1 + 1) * 16 / (ν * Pstar p.1 ^ 2) = 144 * exp 1 * q := by
    rw [hqdef, exp_add]; ring
  have e2 : 27 * p.2.2.2 * exp (p.2.2.1 + 1) * 16 / Pstar p.1 ^ 2 =
      432 * (exp 1 * ν) * (p.2.2.2 * q) := by
    rw [hqdef, exp_add]; field_simp; ring
  have e3 : 18 * p.2.2.2 * exp (p.2.2.1 + 1) * 16 / Pstar p.1 ^ 2 =
      288 * (exp 1 * ν) * (p.2.2.2 * q) := by
    rw [hqdef, exp_add]; field_simp; ring
  have e4 : exp (p.2.2.1 + 1) * (144 / (ν * Pstar p.1 ^ 2)) = 144 * exp 1 * q := by
    rw [hqdef, exp_add]; ring
  have e5 : 2 * exp (p.2.2.1 + 1) * (ellZ c₀ Z p.1 ^ 2 * p.2.2.2) *
      (144 / (ellZ c₀ Z p.1 ^ 2 * Pstar p.1 ^ 2)) =
      288 * (exp 1 * ν) * (p.2.2.2 * q) := by
    rw [hqdef, exp_add]; field_simp; ring
  refine ⟨hD, hK2, hK0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [e3]; nlinarith
  · rw [e4]; nlinarith
  · rw [e5]; nlinarith

/-- Existence of the unique `ColdClass` solution (with `w' = W' - I`) at every
`p ∈ ColdShootOpen ν c₀ Z`. -/
lemma coldShootOpen_exists_sol {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z) :
    ∃ Q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
      ColdClass ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) p.2.2.2 p.2.2.1
        Q.1 Q.2.1 Q.2.2.1 Q.2.2.2 ∧
      (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
        Q.2.2.2 ξ = Wd p.1 ξ - p.2.2.2 * innerI p.1 (fun t => exp (Q.2.2.1 t) * Q.1 t) ξ) ∧
      (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
        Q.2.2.1 ξ - (p.2.2.1 - depth p.1 (ellZ c₀ Z p.1) ξ) ≤ 1 / 2) ∧
      (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1), 0 < Q.1 ξ ∧ UKc K ν c₀ p.1 p.2.1 ξ ≤ Q.1 ξ ∧ Q.1 ξ ≤ 2) := by
  obtain ⟨hD, -, -, hS1, hS2, hφh, -, -⟩ := coldShootOpen_data hF hν hp
  obtain ⟨U, U', w, w', hode, hU0, hU'0, hw'0, hwℓ, hφ, hfuel, hI, -⟩ :=
    hD.cold_bvp hp.2.2.2.2.2.1 hS1 hS2
  have hcl : ColdClass ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) p.2.2.2 p.2.2.1 U U' w w' :=
    ⟨hode, hU0, hU'0, hw'0, hwℓ, fun ξ hξ => ⟨(hφ ξ hξ).1, (hφ ξ hξ).2.trans (hφh.trans (by norm_num))⟩⟩
  refine ⟨(U, U', w, w'), hcl, fun ξ hξ => (hI ξ hξ).1, fun ξ hξ => (hφ ξ hξ).2.trans hφh, ?_⟩
  intro ξ hξ
  obtain ⟨hUp, hUK, -, hχ, -, -⟩ := hfuel ξ hξ
  have hK1 : UKc K ν c₀ p.1 p.2.1 ξ ≤ 1 := hD.le_one ξ hξ
  have hKp : 0 < UKc K ν c₀ p.1 p.2.1 ξ := hD.pos ξ hξ
  have hU_le : U ξ ≤ 2 := by
    have h1 : U ξ / UKc K ν c₀ p.1 p.2.1 ξ ≤ exp (1 / 2) := by
      rw [← exp_log (div_pos hUp hKp)]
      exact exp_le_exp.mpr (hχ.trans hS1)
    rw [div_le_iff₀ hKp] at h1
    have h2 : exp (1 / 2 : ℝ) * UKc K ν c₀ p.1 p.2.1 ξ ≤ 2 * 1 :=
      mul_le_mul exp_half_lt_two.le hK1 hKp.le (by norm_num)
    linarith
  exact ⟨hUp, hUK, hU_le⟩

open Classical in
/-- Canonical global cold quadruple `(U, U', w, w')` on `ColdShootOpen ν c₀ Z`. -/
noncomputable def coldCanQuad {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z then
    Classical.choose (coldShootOpen_exists_sol hF h.1 h.2)
  else (0, 0, 0, 0)

noncomputable def coldCanU {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ → ℝ := (coldCanQuad hF ν c₀ Z p).1

noncomputable def coldCanU' {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ → ℝ := (coldCanQuad hF ν c₀ Z p).2.1

noncomputable def coldCanW {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ → ℝ := (coldCanQuad hF ν c₀ Z p).2.2.1

noncomputable def coldCanW' {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ → ℝ := (coldCanQuad hF ν c₀ Z p).2.2.2

lemma coldCan_spec {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z) :
    ColdClass ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) p.2.2.2 p.2.2.1
      (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
      (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
      coldCanW' hF ν c₀ Z p ξ = Wd p.1 ξ -
        p.2.2.2 * innerI p.1 (fun t => exp (coldCanW hF ν c₀ Z p t) * coldCanU hF ν c₀ Z p t) ξ) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
      coldCanW hF ν c₀ Z p ξ - (p.2.2.1 - depth p.1 (ellZ c₀ Z p.1) ξ) ≤ 1 / 2) ∧
    (∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
      0 < coldCanU hF ν c₀ Z p ξ ∧ UKc K ν c₀ p.1 p.2.1 ξ ≤ coldCanU hF ν c₀ Z p ξ ∧
        coldCanU hF ν c₀ Z p ξ ≤ 2) := by
  have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
  have hspec := Classical.choose_spec (coldShootOpen_exists_sol hF hν hp)
  have hq : coldCanQuad hF ν c₀ Z p = Classical.choose (coldShootOpen_exists_sol hF hν hp) := by
    unfold coldCanQuad
    split_ifs with hc
    · rfl
    · exact absurd h hc
  simpa [coldCanU, coldCanU', coldCanW, coldCanW', hq] using hspec

lemma coldCan_unique {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z)
    {U U' w w' : ℝ → ℝ}
    (hcl : ColdClass ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) p.2.2.2 p.2.2.1 U U' w w') :
    ∀ ξ ∈ Icc 0 (ellZ c₀ Z p.1),
      U ξ = coldCanU hF ν c₀ Z p ξ ∧ U' ξ = coldCanU' hF ν c₀ Z p ξ ∧
      w ξ = coldCanW hF ν c₀ Z p ξ ∧ w' ξ = coldCanW' hF ν c₀ Z p ξ := by
  obtain ⟨hD, -, -, hS1, hS2, -, -, -⟩ := coldShootOpen_data hF hν hp
  exact ColdClass.unique hD hp.2.2.2.2.2.1 hS1 hS2 hcl (coldCan_spec hF hν hp).1

open Classical in
/-- Canonical pulled-back state map `ColdParam → (Icc (0 : ℝ) 1 →ᵇ CS)`. -/
noncomputable def coldCanPB {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ CS :=
  if h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 =>
          pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
            (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
            (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
            (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) x, by
        have hD := (coldShootOpen_data hF h.1 h.2).1
        have hcl := (coldCan_spec hF h.1 h.2).1
        have hν0 : ν ≠ 0 := (by linarith [h.1.1] : 0 < ν).ne'
        have hc : ContinuousOn (pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
            (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
            (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
            (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p)) (Icc 0 1) :=
          fun x hx => (aug_of_phys hν0 hD.hℓ hD.hUK hD.hUK' hcl.ode hx).continuousAt.continuousWithinAt
        exact hc.comp_continuous continuous_subtype_val fun x => x.2⟩
  else 0

lemma coldCanPB_apply {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z)
    (x : Icc (0 : ℝ) 1) :
    coldCanPB hF ν c₀ Z p x =
      pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
        (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
        (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
        (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) x := by
  have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
  simp only [coldCanPB, h]
  rfl

-- Projection CLMs from `CS` to `ℝ` for `u_K', u', w'` (complementing `prK, prU, prW` from `ColdFamilyC1`).
private noncomputable def prU' : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ)))))

private noncomputable def prW' : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))))))

private noncomputable def prK' : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ)))

/-- Canonical pulled-back profiles and corrections in `Icc (0 : ℝ) 1 →ᵇ ℝ`. -/
noncomputable def coldCanUBcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  bcfCompCLM prU (coldCanPB hF ν c₀ Z p)

noncomputable def coldCanU'Bcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  (ellZ c₀ Z p.1)⁻¹ • bcfCompCLM prU' (coldCanPB hF ν c₀ Z p)

noncomputable def coldCanWBcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  bcfCompCLM prW (coldCanPB hF ν c₀ Z p)

noncomputable def coldCanW'Bcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  (ellZ c₀ Z p.1)⁻¹ • bcfCompCLM prW' (coldCanPB hF ν c₀ Z p)

noncomputable def coldCanUKBcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  bcfCompCLM prK (coldCanPB hF ν c₀ Z p)

open Classical in
noncomputable def coldCanChiBcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  if h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 =>
          log (coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1 * x) /
            UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1 * x)), by
        have hD := (coldShootOpen_data hF h.1 h.2).1
        have hsp := coldCan_spec hF h.1 h.2
        have h1 : Continuous (fun x : Icc (0 : ℝ) 1 => coldCanUBcf hF ν c₀ Z p x) :=
          (coldCanUBcf hF ν c₀ Z p).continuous
        have h2 : Continuous (fun x : Icc (0 : ℝ) 1 => coldCanUKBcf hF ν c₀ Z p x) :=
          (coldCanUKBcf hF ν c₀ Z p).continuous
        have hne : ∀ x : Icc (0 : ℝ) 1,
            coldCanUBcf hF ν c₀ Z p x / coldCanUKBcf hF ν c₀ Z p x ≠ 0 := by
          intro x
          have hxℓ : ellZ c₀ Z p.1 * x ∈ Icc 0 (ellZ c₀ Z p.1) :=
            ⟨mul_nonneg hD.hℓ.le x.2.1, by nlinarith [hD.hℓ, x.2.2]⟩
          have heq1 : coldCanUBcf hF ν c₀ Z p x = coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1 * x) := by
            simp [coldCanUBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2, prU_apply, pbState]
          have heq2 : coldCanUKBcf hF ν c₀ Z p x = UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1 * x) := by
            simp [coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2, prK_apply, pbState]
          rw [heq1, heq2]
          exact (div_pos (hsp.2.2.2 _ hxℓ).1 (hD.pos _ hxℓ)).ne'
        refine (Continuous.log (h1.div h2 fun x => ?_) hne).congr fun x => ?_
        · have hxℓ : ellZ c₀ Z p.1 * x ∈ Icc 0 (ellZ c₀ Z p.1) :=
            ⟨mul_nonneg hD.hℓ.le x.2.1, by nlinarith [hD.hℓ, x.2.2]⟩
          have heq2 : coldCanUKBcf hF ν c₀ Z p x = UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1 * x) := by
            simp [coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2, prK_apply, pbState]
          rw [heq2]; exact (hD.pos _ hxℓ).ne'
        · simp [coldCanUBcf, coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2,
            prU_apply, prK_apply, pbState]⟩
  else 0

noncomputable def coldCanPhiBcf {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  coldCanWBcf hF ν c₀ Z p - bcfConstCLM p.2.2.1 + pbDBcf (ellZ c₀ Z p.1 ^ 2 * p.1)

/-- Canonical scalar edge and centroid maps on `ColdParam`. -/
noncomputable def coldCanPsiEdge {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  coldCanU' hF ν c₀ Z p (ellZ c₀ Z p.1) / coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1) -
    UKc' K K' ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1) / UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1)

noncomputable def coldCanIEdge {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  p.2.2.2 * innerI p.1 (fun s => exp (coldCanW hF ν c₀ Z p s) * coldCanU hF ν c₀ Z p s)
    (ellZ c₀ Z p.1) / Pstar p.1

noncomputable def coldCanE1 {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  log (coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1) /
    (-UKc' K K' ν c₀ p.1 p.2.1 (xiM c₀ p.1 p.2.1) * (p.2.1 + Z) / Pstar p.1))

noncomputable def coldCanE2 {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  (p.2.1 + Z) * (-coldCanU' hF ν c₀ Z p (ellZ c₀ Z p.1) /
    coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1)) / Pstar p.1 - 1

noncomputable def coldCanE3 {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  coldCanW' hF ν c₀ Z p (ellZ c₀ Z p.1) / Pstar p.1 - 1

noncomputable def coldCanGCold {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (ν c₀ Z : ℝ)
    (p : ColdParam) : ℝ :=
  p.2.2.2 * ∫ ξ in (0 : ℝ)..ellZ c₀ Z p.1,
    (ξ - 1) * exp (coldCanW hF ν c₀ Z p ξ) * coldCanU hF ν c₀ Z p ξ

lemma coldCanChiBcf_apply {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z)
    (x : Icc (0 : ℝ) 1) :
    coldCanChiBcf hF ν c₀ Z p x =
      log (coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1 * x) /
        UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1 * x)) := by
  have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
  simp only [coldCanChiBcf, h]
  rfl

lemma coldCanPhiBcf_apply {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {p : ColdParam} (hp : p ∈ ColdShootOpen ν c₀ Z)
    (x : Icc (0 : ℝ) 1) :
    coldCanPhiBcf hF ν c₀ Z p x =
      coldCanW hF ν c₀ Z p (ellZ c₀ Z p.1 * x) -
        (p.2.2.1 - depth p.1 (ellZ c₀ Z p.1) (ellZ c₀ Z p.1 * x)) := by
  have hD := (coldShootOpen_data hF hν hp).1
  simp only [coldCanPhiBcf, FunLike.coe_add, FunLike.coe_sub,
    Pi.add_apply, Pi.sub_apply, coldCanWBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hp,
    prW_apply, pbState, bcfConstCLM_apply, pbDBcf_apply]
  rw [pbD_eq_depth, depth_scale hD.hℓ, mul_comm (ellZ c₀ Z p.1 ^ 2)]
  ring

set_option maxHeartbeats 800000 in
/-- **Joint `ContDiffOn ℝ 1` of `coldCanPB` on `ColdShootOpen ν c₀ Z`** via `ode_flow_contDiffOn`,
`omega_deriv_pos`, `ContDiffAt.contDiffAt_implicitFunction`, and `ident_of_aug`. -/
theorem coldCanPB_contDiffOn {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ContDiffOn ℝ 1 (coldCanPB hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hopen := isOpen_coldShootOpen hν0 c₀ Z
  intro p₀ hp₀
  refine ContDiffAt.contDiffWithinAt ?_
  -- 1. Base solution data at `p₀ = (a₀, z₀, θ₀, β₀)`.
  obtain ⟨hD₀, hK2₀, hK0₀, hS1₀, hS2₀, -, hε₁₀, hε₂₀⟩ := coldShootOpen_data hF hν hp₀
  obtain ⟨hcl₀, -, hφ₀_half, hU₀_b⟩ := coldCan_spec hF hν hp₀
  set a₀ := p₀.1
  set z₀ := p₀.2.1
  set θ₀ := p₀.2.2.1
  set β₀ := p₀.2.2.2
  set ℓ₀ := ellZ c₀ Z a₀
  set μ₀ := muK K ν c₀ a₀ z₀
  set ω₀ := coldCanW hF ν c₀ Z p₀ 0
  have ha₀ : 0 < a₀ := by linarith [hp₀.1]
  have hβ₀ : 0 < β₀ := hp₀.2.2.2.2.2.1
  have hℓ₀ : 0 < ℓ₀ := hD₀.hℓ
  have hℓ₀1 : ℓ₀ ≤ 1 := hD₀.hℓ1
  have hP₀ : 0 < Pstar a₀ := Pstar_pos ha₀
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- Pullback `Y₀` on `[0, 1]` and extend right to `[0, 1 + δ]`.
  let Y₀ : ℝ → CS := pbState ℓ₀ a₀ μ₀ β₀ (UKc K ν c₀ a₀ z₀) (UKc' K K' ν c₀ a₀ z₀)
    (coldCanU hF ν c₀ Z p₀) (coldCanU' hF ν c₀ Z p₀)
    (coldCanW hF ν c₀ Z p₀) (coldCanW' hF ν c₀ Z p₀)
  have hbase : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Y₀ (coldAug ν x (Y₀ x)) x :=
    fun x hx => aug_of_phys hν0.ne' hℓ₀ hD₀.hUK hD₀.hUK' hcl₀.ode hx
  obtain ⟨δ, hδ0, Y₁, hY₁e, hY₁c, hY₁d⟩ := ode_extend_right zero_le_one (continuous_coldAug ν)
    (hasFDerivAt_coldAug ν) (continuous_coldD ν)
    (fun x hx => (hbase x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hbase x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
  set X : ℝ := 1 + δ
  have hX : (1 : ℝ) < X := by linarith
  have hIX : Icc (0 : ℝ) 1 ⊆ Icc 0 X := Icc_subset_Icc le_rfl hX.le
  -- 2. Initial data map `y0 : ℝ × ColdParam → CS` is `C^1` at `(ω₀, p₀)`.
  have hb₀1 : 1 < bM ν c₀ a₀ z₀ := by
    obtain ⟨hP270, -, -⟩ := Pstar_large hp₀.1.le
    have hζ2 : 1 / 2 ≤ xiM c₀ a₀ z₀ := by
      show 1 / 2 ≤ 1 + (z₀ - c₀) / Pstar a₀
      have h1 : -2 ≤ z₀ - c₀ := (abs_le.mp hp₀.2.1.le).1
      have h2 : -2 / Pstar a₀ ≤ (z₀ - c₀) / Pstar a₀ := div_le_div_of_nonneg_right h1 hP₀.le
      have h3 : 2 / Pstar a₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hP₀ (by norm_num)]; nlinarith [hp₀.1]
      linarith [show -2 / Pstar a₀ = -(2 / Pstar a₀) by ring]
    have hr20 : 20 ≤ √(a₀ / ν) := by
      rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt
      rw [le_div_iff₀ hν0]; nlinarith [hν.2, hp₀.1]
    show 1 < xiM c₀ a₀ z₀ * √(a₀ / ν); nlinarith
  let y0 : ℝ × ColdParam → CS := fun r =>
    ((1, 0, 1, 0, r.1, 0),
      (ellZ c₀ Z r.2.1 ^ 2, ellZ c₀ Z r.2.1 ^ 2 * r.2.1,
       ellZ c₀ Z r.2.1 ^ 2 * muK K ν c₀ r.2.1 r.2.2.1, ellZ c₀ Z r.2.1 ^ 2 * r.2.2.2.2))
  have hy0_cd : ContDiffAt ℝ 1 y0 (ω₀, p₀) := by
    have hℓ0_cd : ContDiffAt ℝ 1 (ellZ c₀ Z) a₀ :=
      ((contDiffOn_ellZ c₀ Z).contDiffAt (Ioi_mem_nhds ha₀)).of_le (by simp)
    have hℓ_cd : ContDiffAt ℝ 1 (fun r : ℝ × ColdParam => ellZ c₀ Z r.2.1) (ω₀, p₀) :=
      ContDiffAt.comp (g := ellZ c₀ Z) (f := fun r : ℝ × ColdParam => r.2.1) (ω₀, p₀)
        hℓ0_cd (contDiffAt_fst.comp (ω₀, p₀) contDiffAt_snd)
    have hμ0_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => muK K ν c₀ q.1 q.2) (a₀, z₀) :=
      (contDiffAt_muK hF hν0 ha₀ hb₀1).of_le (WithTop.coe_le_coe.mpr le_top)
    have hμ_cd : ContDiffAt ℝ 1 (fun r : ℝ × ColdParam => muK K ν c₀ r.2.1 r.2.2.1) (ω₀, p₀) :=
      ContDiffAt.comp (g := fun q : ℝ × ℝ => muK K ν c₀ q.1 q.2)
        (f := fun r : ℝ × ColdParam => (r.2.1, r.2.2.1)) (ω₀, p₀) hμ0_cd
        ((contDiffAt_fst.comp (ω₀, p₀) contDiffAt_snd).prodMk
          (contDiffAt_fst.comp (ω₀, p₀) (contDiffAt_snd.comp (ω₀, p₀) contDiffAt_snd)))
    have ha_cd : ContDiffAt ℝ 1 (fun r : ℝ × ColdParam => r.2.1) (ω₀, p₀) :=
      contDiffAt_fst.comp (ω₀, p₀) contDiffAt_snd
    have hβ_cd : ContDiffAt ℝ 1 (fun r : ℝ × ColdParam => r.2.2.2.2) (ω₀, p₀) :=
      contDiffAt_snd.comp (ω₀, p₀)
        (contDiffAt_snd.comp (ω₀, p₀) (contDiffAt_snd.comp (ω₀, p₀) contDiffAt_snd))
    have hℓ2_cd := hℓ_cd.pow 2
    exact (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_const))))).prodMk
      (hℓ2_cd.prodMk ((hℓ2_cd.mul ha_cd).prodMk ((hℓ2_cd.mul hμ_cd).prodMk (hℓ2_cd.mul hβ_cd))))
  have hy0r : y0 (ω₀, p₀) = Y₁ 0 := by
    rw [hY₁e 0 hI0]
    simp only [y0, Y₀, pbState, mul_zero]
    rw [hD₀.init, hD₀.init', hcl₀.U0, hcl₀.U'0, hcl₀.w'0, mul_zero]
  -- 3. Universal `C¹` ODE flow on `[0, X]`.
  obtain ⟨ρ, hρ0, Kc, hKc, y, Φ, hy, hyb, hΦ_eq, hylip, hΦ_cd, hy_cd⟩ := ode_flow_contDiffOn
    (by linarith : (0 : ℝ) ≤ X) (continuous_coldAug ν) (hasFDerivAt_coldAug ν)
    (continuous_coldD ν) hY₁c hY₁d hy0_cd hy0r
  have hyb' : ∀ x ∈ Icc (0 : ℝ) 1, y x (ω₀, p₀) = Y₀ x := fun x hx => by
    rw [hyb x (hIX hx), hY₁e x hx]
  -- 4. Shooting derivative `∂_ω w(1) ≥ 4/7 > 0` via `omega_deriv_pos`.
  have hℓx : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₀ * x ∈ Icc 0 ℓ₀ := fun x hx =>
    ⟨mul_nonneg hℓ₀.le hx.1, by nlinarith [hx.2]⟩
  obtain ⟨m₀, hm₀, hm₀b⟩ : ∃ m₀ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      m₀ ≤ UKc K ν c₀ a₀ z₀ (ℓ₀ * x) ∧ m₀ ≤ coldCanU hF ν c₀ Z p₀ (ℓ₀ * x) := by
    have hcK : ContinuousOn (fun x => UKc K ν c₀ a₀ z₀ (ℓ₀ * x)) (Icc 0 1) :=
      hD₀.continuousOn_UK.comp (continuousOn_const.mul continuousOn_id) hℓx
    have hcU0 : ContinuousOn (coldCanU hF ν c₀ Z p₀) (Icc 0 ℓ₀) :=
      fun ξ hξ => ((hcl₀.ode ξ hξ).1).continuousAt.continuousWithinAt
    have hcU : ContinuousOn (fun x => coldCanU hF ν c₀ Z p₀ (ℓ₀ * x)) (Icc 0 1) :=
      hcU0.comp (continuousOn_const.mul continuousOn_id) hℓx
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hI0⟩ (hcK.inf hcU)
    refine ⟨min (UKc K ν c₀ a₀ z₀ (ℓ₀ * xm)) (coldCanU hF ν c₀ Z p₀ (ℓ₀ * xm)),
      lt_min (hD₀.pos _ (hℓx xm hxm)) (hU₀_b _ (hℓx xm hxm)).1, fun x hx => ?_⟩
    have := hmin hx
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  -- Build `UDeriv` along `s ↦ (ω₀ + s, p₀)` directly from `HasFDerivAt Φ` at `(ω₀, p₀)`.
  have hΦ_fd0 : HasFDerivAt Φ (fderiv ℝ Φ (ω₀, p₀)) (ω₀, p₀) :=
    ((hΦ_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ0))).hasFDerivAt
  set DωΦ : Icc 0 X →ᵇ CS := fderiv ℝ Φ (ω₀, p₀) ((1 : ℝ), (0 : ColdParam))
  have hγ_ω : HasDerivAt (fun s : ℝ => ((ω₀ + s, p₀) : ℝ × ColdParam))
      ((1 : ℝ), (0 : ColdParam)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ω₀ + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add ω₀
    exact h1.prodMk (hasDerivAt_const 0 p₀)
  have hΦ_dω : HasDerivAt (fun s : ℝ => Φ (ω₀ + s, p₀)) DωΦ 0 := by
    have hfd' : HasFDerivAt Φ (fderiv ℝ Φ (ω₀, p₀)) (ω₀ + 0, p₀) := by rwa [add_zero]
    exact hfd'.comp_hasDerivAt 0 hγ_ω
  have hballω : ∀ᶠ s in 𝓝 (0 : ℝ), ((ω₀ + s, p₀) : ℝ × ColdParam) ∈ ball (ω₀, p₀) ρ := by
    have hcont : ContinuousAt (fun s : ℝ => ((ω₀ + s, p₀) : ℝ × ColdParam)) 0 := hγ_ω.continuousAt
    have ht := hcont.tendsto
    rw [add_zero] at ht
    exact ht.eventually (ball_mem_nhds _ hρ0)
  have hUD_of_clm : ∀ (L : CS →L[ℝ] ℝ),
      UDeriv (Icc 0 1) (fun x s => L (y x (ω₀ + s, p₀)))
        (fun x => L (DωΦ (Set.projIcc 0 X (by linarith) x))) 0 := by
    intro L ε hε
    have hlo := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hΦ_dω))
      (show 0 < ε / (‖L‖ + 1) by positivity)
    filter_upwards [hballω, hlo] with s hs hlo_s x hx
    have hxX : x ∈ Icc 0 X := hIX hx
    have hproj : Set.projIcc 0 X (by linarith) x = ⟨x, hxX⟩ := Set.projIcc_of_mem (by linarith) hxX
    rw [hproj, add_zero, sub_zero]
    have hdiff : L (y x (ω₀ + s, p₀)) - L (y x (ω₀, p₀)) - s * L (DωΦ ⟨x, hxX⟩) =
        L ((Φ (ω₀ + s, p₀) - Φ (ω₀, p₀) - s • DωΦ) ⟨x, hxX⟩) := by
      rw [← hΦ_eq _ hs ⟨x, hxX⟩, ← hΦ_eq _ (mem_ball_self hρ0) ⟨x, hxX⟩]
      simp [map_sub, map_smul, smul_eq_mul]
    rw [hdiff, ← Real.norm_eq_abs]
    have h1 := L.le_opNorm ((Φ (ω₀ + s, p₀) - Φ (ω₀, p₀) - s • DωΦ) ⟨x, hxX⟩)
    have h2 := (Φ (ω₀ + s, p₀) - Φ (ω₀, p₀) - s • DωΦ).norm_coe_le_norm ⟨x, hxX⟩
    have h3 : ‖Φ (ω₀ + s, p₀) - Φ (ω₀, p₀) - s • DωΦ‖ ≤ ε / (‖L‖ + 1) * |s| := by
      simpa [sub_zero, Real.norm_eq_abs] using hlo_s
    have h4 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
      rw [show ‖L‖ * (ε / (‖L‖ + 1)) = ε * (‖L‖ / (‖L‖ + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
    calc ‖L ((Φ (ω₀ + s, p₀) - Φ (ω₀, p₀) - s • DωΦ) ⟨x, hxX⟩)‖
        ≤ ‖L‖ * (ε / (‖L‖ + 1) * |s|) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg L))
      _ = (‖L‖ * (ε / (‖L‖ + 1))) * |s| := by ring
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_right h4 (abs_nonneg s)
  have hUω := (hUD_of_clm prU).congr (Eventually.of_forall fun _ _ _ => prU_apply _)
  have hWω := (hUD_of_clm prW).congr (Eventually.of_forall fun _ _ _ => prW_apply _)
  obtain ⟨hpbK2, hpbK0, cBk, cBk₀, hBk, hBk₀, hβ₁, hβ₀'⟩ :=
    pb_kernels hν0 hℓ₀ hℓ₀1 hP₀ hK2₀ hK0₀
  have hmono₀ : MonotoneOn (fun ξ => coldCanU hF ν c₀ Z p₀ ξ / UKc K ν c₀ a₀ z₀ ξ) (Icc 0 ℓ₀) :=
    (hcl₀.regime_bounds hD₀ hβ₀ hS1₀ hS2₀).2.2
  have hDw1 : 4 / 7 ≤ prW (DωΦ ⟨1, hIX hI1⟩) := by
    have hproj1 : Set.projIcc 0 X (by linarith) 1 = ⟨1, hIX hI1⟩ := Set.projIcc_of_mem (by linarith) (hIX hI1)
    rw [← hproj1]
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), Kc * |s| ≤ m₀ / 2 := by
      have ht : Tendsto (fun s : ℝ => Kc * |s|) (𝓝 0) (𝓝 (Kc * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at ht
      exact ht.eventually (ge_mem_nhds (by linarith))
    refine omega_deriv_pos (X₀ := X) (Ys := fun x s => y x (ω₀ + s, p₀))
      (ω₀ := ω₀) (c₀ := ℓ₀ ^ 2) (c₁ := ℓ₀ ^ 2 * a₀) (c₂ := ℓ₀ ^ 2 * μ₀) (c₃ := ℓ₀ ^ 2 * β₀)
      hν0 hX.le (pow_pos hℓ₀ 2) (mul_pos (pow_pos hℓ₀ 2) ha₀) (mul_pos (pow_pos hℓ₀ 2) hβ₀)
      ?_ (m := m₀ / 2) (by positivity) ?_ hUω hWω
      (A := max (‖DωΦ‖) (m₀ / 2)⁻¹) (le_max_of_le_right (by positivity))
      ?_ (le_max_right _ _) ?_ ?_ ?_ ?_ cBk hBk hβ₁ ?_ cBk₀ hBk₀ hβ₀' ?_ ?_
    · filter_upwards [hballω] with s hs
      obtain ⟨h1, h2, h3⟩ := hy _ hs
      exact ⟨h2, h3, h1⟩
    · filter_upwards [hballω, hsmall] with s hs hsm x hx
      have h1 : ‖y x (ω₀ + s, p₀) - y x (ω₀, p₀)‖ ≤ Kc * |s| := by
        refine (hylip _ hs _ (mem_ball_self hρ0) x (hIX hx)).trans (mul_le_mul_of_nonneg_left ?_ hKc)
        have hny := norm_y0_sub (ω₀ + s) ω₀ (ℓ₀ ^ 2, ℓ₀ ^ 2 * a₀, ℓ₀ ^ 2 * μ₀, ℓ₀ ^ 2 * β₀)
          (ℓ₀ ^ 2, ℓ₀ ^ 2 * a₀, ℓ₀ ^ 2 * μ₀, ℓ₀ ^ 2 * β₀)
        simp [y0] at hny ⊢
      obtain ⟨c1, c2, -, -⟩ := abs_comp_le (y x (ω₀ + s, p₀) - y x (ω₀, p₀))
      rw [hyb' x hx] at c1 c2 h1
      simp only [Prod.fst_sub, Prod.snd_sub, Y₀, pbState] at c1 c2
      have e1 := (abs_le.mp (c1.trans (h1.trans hsm))).1
      have e2 := (abs_le.mp (c2.trans (h1.trans hsm))).1
      constructor <;> linarith [(hm₀b x hx).1, (hm₀b x hx).2]
    · intro x hx
      refine ((abs_comp_le _).2.1.trans (DωΦ.norm_coe_le_norm _)).trans (le_max_left _ _)
    · intro s hs
      simp only [add_zero]
      rw [hyb' s hs, hyb' 1 hI1]
      simp only [Y₀, pbState, mul_one, hcl₀.wℓ]
      have h1 := hφ₀_half (ℓ₀ * s) (hℓx s hs)
      rw [depth_scale hℓ₀, ← pbD_eq_depth, mul_comm a₀] at h1
      linarith
    · intro s hs
      simp only [add_zero]
      rw [hyb' s hs]
      exact (hU₀_b _ (hℓx s hs)).2.2
    · intro s hs r hr hsr
      simp only [add_zero]
      rw [hyb' s hs, hyb' r hr]
      simp only [Y₀, pbState]
      exact hmono₀ (hℓx s hs) (hℓx r hr) (mul_le_mul_of_nonneg_left hsr hℓ₀.le)
    · intro x hx
      simp only [add_zero]
      refine le_of_eq_of_le ?_ (hpbK2 x hx)
      rw [hyb' x hx]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hx.1] at hs
      simp only [Y₀, pbState, hyb' s ⟨hs.1, hs.2.trans hx.2⟩]
    · exact hpbK0
    · simp only [add_zero]
      rw [hyb' 1 hI1]
      simp only [Y₀, pbState, mul_one, hcl₀.wℓ]
      exact hε₁₀
    · simp only [add_zero]
      rw [hyb' 1 hI1]
      simp only [Y₀, pbState, mul_one, hcl₀.wℓ]
      exact hε₂₀
  -- 5. Apply Mathlib's `ContDiffAt.contDiffAt_implicitFunction` to `F(p, ω) = w(1; ω, p) - θ`.
  let F : ColdParam × ℝ → ℝ := fun q => (y 1 (q.2, q.1)).1.2.2.2.2.1 - q.1.2.2.1
  have hF_cd : ContDiffAt ℝ 1 F (p₀, ω₀) := by
    have hy1_cd : ContDiffAt ℝ 1 (fun r : ℝ × ColdParam => y 1 r) (ω₀, p₀) :=
      (hy_cd 1 (hIX hI1)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))
    have hswap : ContDiffAt ℝ 1 (fun q : ColdParam × ℝ => (q.2, q.1)) (p₀, ω₀) :=
      contDiffAt_snd.prodMk contDiffAt_fst
    have hθ_cd : ContDiffAt ℝ 1 (fun q : ColdParam × ℝ => q.1.2.2.1) (p₀, ω₀) :=
      contDiffAt_fst.comp (p₀, ω₀)
        (contDiffAt_snd.comp (p₀, ω₀) (contDiffAt_snd.comp (p₀, ω₀) contDiffAt_fst))
    exact (prW.contDiff.contDiffAt.comp (p₀, ω₀) (hy1_cd.comp (p₀, ω₀) hswap)).sub hθ_cd
  have hF0 : F (p₀, ω₀) = 0 := by
    show (y 1 (ω₀, p₀)).1.2.2.2.2.1 - θ₀ = 0
    rw [hyb' 1 hI1]
    simp only [Y₀, pbState, mul_one, hcl₀.wℓ, sub_self]
  have hF_inr : fderiv ℝ F (p₀, ω₀) ∘L ContinuousLinearMap.inr ℝ ColdParam ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (prW (DωΦ ⟨1, hIX hI1⟩)) := by
    have h1 : HasDerivAt (F ∘ fun s : ℝ => ((p₀, ω₀ + s) : ColdParam × ℝ))
        (fderiv ℝ F (p₀, ω₀) ((0 : ColdParam), (1 : ℝ))) 0 := by
      have hωs : HasDerivAt (fun s : ℝ => ω₀ + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add ω₀
      have hc : HasDerivAt (fun s : ℝ => ((p₀, ω₀ + s) : ColdParam × ℝ)) ((0 : ColdParam), (1 : ℝ)) 0 :=
        (hasDerivAt_const 0 p₀).prodMk hωs
      have hfd' : HasFDerivAt F (fderiv ℝ F (p₀, ω₀)) (p₀, ω₀ + 0) := by
        rw [add_zero]; exact (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
      exact hfd'.comp_hasDerivAt 0 hc
    have h2 : HasDerivAt (F ∘ fun s : ℝ => ((p₀, ω₀ + s) : ColdParam × ℝ))
        (prW (DωΦ ⟨1, hIX hI1⟩)) 0 := by
      let ev1 : (Icc 0 X →ᵇ CS) →L[ℝ] CS := BoundedContinuousFunction.evalCLM ℝ ⟨1, hIX hI1⟩
      have hd1 : HasDerivAt (fun s : ℝ => prW (ev1 (Φ (ω₀ + s, p₀))) - θ₀)
          (prW (ev1 DωΦ)) 0 :=
        ((prW.comp ev1).hasFDerivAt.comp_hasDerivAt 0 hΦ_dω).sub_const θ₀
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [hballω] with s hs
      show (y 1 (ω₀ + s, p₀)).1.2.2.2.2.1 - θ₀ = prW (Φ (ω₀ + s, p₀) ⟨1, hIX hI1⟩) - θ₀
      rw [hΦ_eq _ hs ⟨1, hIX hI1⟩]; rfl
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    exact h1.unique h2
  have hinv : (fderiv ℝ F (p₀, ω₀) ∘L ContinuousLinearMap.inr ℝ ColdParam ℝ).IsInvertible := by
    rw [hF_inr]
    have hne : prW (DωΦ ⟨1, hIX hI1⟩) ≠ 0 := by linarith
    exact ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (prW (DωΦ ⟨1, hIX hI1⟩)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (prW (DωΦ ⟨1, hIX hI1⟩))⁻¹)
      (fun x => by simp [hne]) (fun x => by simp [hne]), rfl⟩
  set ωstar := hF_cd.implicitFunction one_ne_zero hinv
  have hω_cd : ContDiffAt ℝ 1 ωstar p₀ := hF_cd.contDiffAt_implicitFunction one_ne_zero hinv
  have hiff := hF_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hω_0 : ωstar p₀ = ω₀ := hiff.self_of_nhds.mp rfl
  have hω_eq : ∀ᶠ p in 𝓝 p₀, F (p, ωstar p) = 0 := by
    have hpair_t : Tendsto (fun p : ColdParam => (p, ωstar p)) (𝓝 p₀) (𝓝 (p₀, ω₀)) :=
      tendsto_id.prodMk_nhds (by simpa [hω_0] using hω_cd.continuousAt.tendsto)
    filter_upwards [hpair_t.eventually hiff] with p hp
    rw [← hF0]
    exact hp.mpr rfl
  -- 6. Identify `Φ (ωstar p, p)` with `coldCanPB hF ν c₀ Z p` near `p₀` via `ident_of_aug`.
  have hpair_cd : ContDiffAt ℝ 1 (fun p : ColdParam => (ωstar p, p)) p₀ := hω_cd.prodMk contDiffAt_id
  have hpair_tend : Tendsto (fun p : ColdParam => (ωstar p, p)) (𝓝 p₀) (𝓝 (ω₀, p₀)) := by
    simpa [hω_0] using hpair_cd.continuousAt.tendsto
  have hΦ_tend : Tendsto (fun p : ColdParam => Φ (ωstar p, p)) (𝓝 p₀) (𝓝 (Φ (ω₀, p₀))) :=
    ((hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))).continuousAt.tendsto).comp hpair_tend
  have hpbD_tend : Tendsto (fun p : ColdParam => pbDBcf (ellZ c₀ Z p.1 ^ 2 * p.1))
      (𝓝 p₀) (𝓝 (pbDBcf (ℓ₀ ^ 2 * a₀))) := by
    have hℓ_ca : ContinuousAt (ellZ c₀ Z) a₀ :=
      (contDiffOn_ellZ c₀ Z).continuousOn.continuousAt (Ioi_mem_nhds ha₀)
    have hc : ContinuousAt (fun p : ColdParam => ellZ c₀ Z p.1 ^ 2 * p.1) p₀ :=
      ((ContinuousAt.comp (g := ellZ c₀ Z) (f := Prod.fst) hℓ_ca continuousAt_fst).pow 2).mul
        continuousAt_fst
    exact (contDiffOn_pbDBcf.continuousOn.continuousAt
      (Ioi_mem_nhds (mul_pos (pow_pos hℓ₀ 2) ha₀))).tendsto.comp hc.tendsto
  have hev_ident : ∀ᶠ p in 𝓝 p₀,
      coldCanPB hF ν c₀ Z p = bcfRestrictIccCLM hX.le (Φ (ωstar p, p)) := by
    have hball_p : ∀ᶠ p in 𝓝 p₀, (ωstar p, p) ∈ ball (ω₀, p₀) ρ :=
      hpair_tend.eventually (ball_mem_nhds _ hρ0)
    have hΦ_near : ∀ᶠ p in 𝓝 p₀, ‖Φ (ωstar p, p) - Φ (ω₀, p₀)‖ < min (m₀ / 2) (1 / 8) := by
      rw [Metric.tendsto_nhds] at hΦ_tend
      filter_upwards [hΦ_tend (min (m₀ / 2) (1 / 8)) (lt_min (by positivity) (by norm_num))] with p hp
      rwa [dist_eq_norm] at hp
    have hpbD_near : ∀ᶠ p in 𝓝 p₀, ‖pbDBcf (ellZ c₀ Z p.1 ^ 2 * p.1) - pbDBcf (ℓ₀ ^ 2 * a₀)‖ < 1 / 4 := by
      rw [Metric.tendsto_nhds] at hpbD_tend
      filter_upwards [hpbD_tend (1 / 4) (by norm_num)] with p hp
      rwa [dist_eq_norm] at hp
    filter_upwards [hopen.mem_nhds hp₀, hω_eq, hball_p, hΦ_near, hpbD_near] with p hp hFp hbp hΦn hDn
    obtain ⟨hDp, -, -, hS1p, hS2p, -, -, -⟩ := coldShootOpen_data hF hν hp
    obtain ⟨hclp, -, -, -⟩ := coldCan_spec hF hν hp
    obtain ⟨hy0p, hYcp, hYdp⟩ := hy (ωstar p, p) hbp
    have hθ_eq : (y 1 (ωstar p, p)).1.2.2.2.2.1 = p.2.2.1 := sub_eq_zero.mp hFp
    have h0p : (y 0 (ωstar p, p)).1.1 = 1 ∧ (y 0 (ωstar p, p)).1.2.1 = 0 ∧
        (y 0 (ωstar p, p)).1.2.2.1 = 1 ∧ (y 0 (ωstar p, p)).1.2.2.2.1 = 0 ∧
        (y 0 (ωstar p, p)).1.2.2.2.2.2 = 0 := by
      rw [hy0p]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hdiff_x : ∀ x ∈ Icc (0 : ℝ) 1, ‖y x (ωstar p, p) - Y₀ x‖ < min (m₀ / 2) (1 / 8) := by
      intro x hx
      have h1 := (Φ (ωstar p, p) - Φ (ω₀, p₀)).norm_coe_le_norm ⟨x, hIX hx⟩
      change ‖Φ (ωstar p, p) ⟨x, hIX hx⟩ - Φ (ω₀, p₀) ⟨x, hIX hx⟩‖ ≤ _ at h1
      rw [hΦ_eq _ hbp ⟨x, hIX hx⟩, hΦ_eq _ (mem_ball_self hρ0) ⟨x, hIX hx⟩, hyb' x hx] at h1
      exact h1.trans_lt hΦn
    have hupos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (y x (ωstar p, p)).1.2.2.1 := by
      intro x hx
      have h1 := (abs_comp_le (y x (ωstar p, p) - Y₀ x)).2.1.trans_lt
        ((hdiff_x x hx).trans_le (min_le_left _ _))
      simp only [Prod.fst_sub, Prod.snd_sub, Y₀, pbState] at h1
      have := (abs_lt.mp h1).1
      linarith [(hm₀b x hx).2]
    have hφ_le : ∀ x ∈ Icc (0 : ℝ) 1,
        (y x (ωstar p, p)).1.2.2.2.2.1 - (y 1 (ωstar p, p)).1.2.2.2.2.1 +
          pbD (ellZ c₀ Z p.1 ^ 2 * p.1) x ≤ 1 := by
      intro x hx
      have hw_x := (abs_comp_le (y x (ωstar p, p) - Y₀ x)).2.2.1.trans_lt
        ((hdiff_x x hx).trans_le (min_le_right _ _))
      have hw_1 := (abs_comp_le (y 1 (ωstar p, p) - Y₀ 1)).2.2.1.trans_lt
        ((hdiff_x 1 hI1).trans_le (min_le_right _ _))
      simp only [Prod.fst_sub, Prod.snd_sub, Y₀, pbState, mul_one, hcl₀.wℓ] at hw_x hw_1
      have hD_x : |pbD (ellZ c₀ Z p.1 ^ 2 * p.1) x - pbD (ℓ₀ ^ 2 * a₀) x| < 1 / 4 := by
        have := (pbDBcf (ellZ c₀ Z p.1 ^ 2 * p.1) - pbDBcf (ℓ₀ ^ 2 * a₀)).norm_coe_le_norm ⟨x, hx⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans_lt hDn
      have hbase_φ : coldCanW hF ν c₀ Z p₀ (ℓ₀ * x) - θ₀ + pbD (ℓ₀ ^ 2 * a₀) x ≤ 1 / 2 := by
        have h1 := hφ₀_half (ℓ₀ * x) (hℓx x hx)
        rw [depth_scale hℓ₀, ← pbD_eq_depth, mul_comm a₀] at h1
        linarith
      linarith [(abs_lt.mp hw_x).2, (abs_lt.mp hw_1).1, (abs_lt.mp hD_x).2]
    have hclp' : ColdClass ν p.1 (muK K ν c₀ p.1 p.2.1) (ellZ c₀ Z p.1) p.2.2.2
        ((y 1 (ωstar p, p)).1.2.2.2.2.1)
        (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
        (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) := by
      rwa [hθ_eq]
    have hid := ident_of_aug (Y := fun x => y x (ωstar p, p)) hDp hp.2.2.2.2.2.1 hX hYcp hYdp h0p
      (by rw [hy0p]) hupos hφ_le (by rw [hθ_eq]; exact hS1p) (by rw [hθ_eq]; exact hS2p) hclp'
    have hpbt : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
          (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
          (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
          (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p))
          (coldAug ν x (pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
            (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
            (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
            (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) x)) x :=
      fun x hx => aug_of_phys hν0.ne' hDp.hℓ hDp.hUK hDp.hUK' hclp.ode hx
    have hZc : ContinuousOn (pbState (ellZ c₀ Z p.1) p.1 (muK K ν c₀ p.1 p.2.1) p.2.2.2
        (UKc K ν c₀ p.1 p.2.1) (UKc' K K' ν c₀ p.1 p.2.1)
        (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
        (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p)) (Icc 0 1) :=
      fun x hx => (hpbt x hx).continuousAt.continuousWithinAt
    have hk := kummer_block_eq hν0 zero_le_one (hYcp.mono hIX)
      (fun x hx => hYdp x ⟨hx.1, hx.2.trans hX⟩) hZc
      (fun x hx => (hpbt x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by rw [hy0p]; rfl) (by rw [hy0p]; simp only [pbState, mul_zero]; rw [hDp.init])
      (by rw [hy0p]; simp only [pbState, mul_zero]; rw [hDp.init', mul_zero])
    have hconst := (pbSol_of_aug hX.le hYcp hYdp h0p).1
    refine BoundedContinuousFunction.ext fun x => ?_
    rw [coldCanPB_apply hF hν hp x, bcfRestrictIccCLM_apply, hΦ_eq _ hbp ⟨(x : ℝ), hIX x.2⟩]
    obtain ⟨e1, e2, e3, e4⟩ := hid x x.2
    obtain ⟨k1, k2⟩ := hk x x.2
    have e5 := hconst x (hIX x.2)
    rw [hy0p] at e5
    exact (Prod.ext (Prod.ext k1 (Prod.ext k2 (Prod.ext e1.symm (Prod.ext e2.symm
      (Prod.ext e3.symm e4.symm))))) e5).symm
  -- 7. Conclude `ContDiffAt ℝ 1 (coldCanPB hF ν c₀ Z) p₀`!
  have hΦ_at : ContDiffAt ℝ 1 Φ (ωstar p₀, p₀) := by
    rw [hω_0]; exact hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))
  have hcomp1 : ContDiffAt ℝ 1 (fun p : ColdParam => Φ (ωstar p, p)) p₀ :=
    ContDiffAt.comp (g := Φ) (f := fun p : ColdParam => (ωstar p, p)) p₀ hΦ_at hpair_cd
  let restL : (Icc (0 : ℝ) X →ᵇ CS) →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ CS) :=
    bcfRestrictIccCLM hX.le
  have hcomp : ContDiffAt ℝ 1 (fun p : ColdParam => restL (Φ (ωstar p, p))) p₀ :=
    ContDiffAt.comp (g := restL) (f := fun p : ColdParam => Φ (ωstar p, p)) p₀
      (ContinuousLinearMap.contDiff restL).contDiffAt hcomp1
  exact hcomp.congr_of_eventuallyEq hev_ident

/-- **All canonical pulled-back profiles, corrections, edge errors, and centroid are jointly
`ContDiffOn ℝ 1` on `ColdShootOpen ν c₀ Z`.** -/
theorem coldCan_all_contDiffOn {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c₀ Z : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ContDiffOn ℝ 1 (coldCanUBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanU'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanWBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanW'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanChiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanPhiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanPsiEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanIEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanE1 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanE2 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanE3 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
    ContDiffOn ℝ 1 (coldCanGCold hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hopen := isOpen_coldShootOpen hν0 c₀ Z
  have hPB := coldCanPB_contDiffOn hF hν (c₀ := c₀) (Z := Z)
  have hℓ_cd : ContDiffOn ℝ 1 (fun p : ColdParam => ellZ c₀ Z p.1) (ColdShootOpen ν c₀ Z) :=
    ((contDiffOn_ellZ c₀ Z).of_le (by simp)).comp contDiffOn_fst fun p hp =>
      show 0 < p.1 by linarith [hp.1]
  have hℓ_ne : ∀ p ∈ ColdShootOpen ν c₀ Z, ellZ c₀ Z p.1 ≠ 0 :=
    fun p hp => (coldShootOpen_data hF hν hp).1.hℓ.ne'
  have hP_cd : ContDiffOn ℝ 1 (fun p : ColdParam => Pstar p.1) (ColdShootOpen ν c₀ Z) :=
    (contDiff_Pstar.of_le (by simp)).contDiffOn.comp contDiffOn_fst (mapsTo_univ _ _)
  have hP_ne : ∀ p ∈ ColdShootOpen ν c₀ Z, Pstar p.1 ≠ 0 :=
    fun p hp => (Pstar_pos (by linarith [hp.1])).ne'
  have hU_cd : ContDiffOn ℝ 1 (coldCanUBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (bcfCompCLM prU).contDiff.comp_contDiffOn hPB
  have hUK_cd : ContDiffOn ℝ 1 (coldCanUKBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (bcfCompCLM prK).contDiff.comp_contDiffOn hPB
  have hU'_cd : ContDiffOn ℝ 1 (coldCanU'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (hℓ_cd.inv hℓ_ne).smul ((bcfCompCLM prU').contDiff.comp_contDiffOn hPB)
  have hW_cd : ContDiffOn ℝ 1 (coldCanWBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (bcfCompCLM prW).contDiff.comp_contDiffOn hPB
  have hW'_cd : ContDiffOn ℝ 1 (coldCanW'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (hℓ_cd.inv hℓ_ne).smul ((bcfCompCLM prW').contDiff.comp_contDiffOn hPB)
  -- `χ = log(U / U_K) = log U - log U_K` via `contDiffAt_bcf_comp`.
  have hChi_cd : ContDiffOn ℝ 1 (coldCanChiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
    classical
    intro p₀ hp₀
    refine ContDiffAt.contDiffWithinAt ?_
    have hD₀ := (coldShootOpen_data hF hν hp₀).1
    have hsp₀ := coldCan_spec hF hν hp₀
    let logU : ColdParam → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun p =>
      if h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z then
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x => log (coldCanUBcf hF ν c₀ Z p x),
            (coldCanUBcf hF ν c₀ Z p).continuous.log fun x => by
              have hxℓ : ellZ c₀ Z p.1 * x ∈ Icc 0 (ellZ c₀ Z p.1) :=
                ⟨mul_nonneg (coldShootOpen_data hF h.1 h.2).1.hℓ.le x.2.1,
                 by nlinarith [(coldShootOpen_data hF h.1 h.2).1.hℓ, x.2.2]⟩
              have heq : coldCanUBcf hF ν c₀ Z p x = coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1 * x) := by
                simp [coldCanUBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2, prU_apply, pbState]
              rw [heq]; exact ((coldCan_spec hF h.1 h.2).2.2.2 _ hxℓ).1.ne'⟩
      else 0
    let logUK : ColdParam → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun p =>
      if h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z then
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x => log (coldCanUKBcf hF ν c₀ Z p x),
            (coldCanUKBcf hF ν c₀ Z p).continuous.log fun x => by
              have hxℓ : ellZ c₀ Z p.1 * x ∈ Icc 0 (ellZ c₀ Z p.1) :=
                ⟨mul_nonneg (coldShootOpen_data hF h.1 h.2).1.hℓ.le x.2.1,
                 by nlinarith [(coldShootOpen_data hF h.1 h.2).1.hℓ, x.2.2]⟩
              have heq : coldCanUKBcf hF ν c₀ Z p x = UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1 * x) := by
                simp [coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF h.1 h.2, prK_apply, pbState]
              rw [heq]; exact ((coldShootOpen_data hF h.1 h.2).1.pos _ hxℓ).ne'⟩
      else 0
    have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioo 0 3) :=
      (contDiffOn_log.mono (fun x (hx : x ∈ Ioo (0 : ℝ) 3) => ne_of_gt hx.1)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hlogU_cd : ContDiffAt ℝ 1 logU p₀ := by
      refine contDiffAt_bcf_comp (hU_cd.contDiffAt (hopen.mem_nhds hp₀)) hlog_cd (fun x => ?_) ?_
      · have hxℓ : ellZ c₀ Z p₀.1 * x ∈ Icc 0 (ellZ c₀ Z p₀.1) :=
          ⟨mul_nonneg hD₀.hℓ.le x.2.1, by nlinarith [hD₀.hℓ, x.2.2]⟩
        have heq : coldCanUBcf hF ν c₀ Z p₀ x = coldCanU hF ν c₀ Z p₀ (ellZ c₀ Z p₀.1 * x) := by
          simp [coldCanUBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hp₀, prU_apply, pbState]
        rw [heq]
        exact ⟨(hsp₀.2.2.2 _ hxℓ).1, lt_of_le_of_lt (hsp₀.2.2.2 _ hxℓ).2.2 (by norm_num)⟩
      · filter_upwards [hopen.mem_nhds hp₀] with p hp x
        have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
        simp only [logU, h]; rfl
    have hlogUK_cd : ContDiffAt ℝ 1 logUK p₀ := by
      refine contDiffAt_bcf_comp (hUK_cd.contDiffAt (hopen.mem_nhds hp₀)) hlog_cd (fun x => ?_) ?_
      · have hxℓ : ellZ c₀ Z p₀.1 * x ∈ Icc 0 (ellZ c₀ Z p₀.1) :=
          ⟨mul_nonneg hD₀.hℓ.le x.2.1, by nlinarith [hD₀.hℓ, x.2.2]⟩
        have heq : coldCanUKBcf hF ν c₀ Z p₀ x = UKc K ν c₀ p₀.1 p₀.2.1 (ellZ c₀ Z p₀.1 * x) := by
          simp [coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hp₀, prK_apply, pbState]
        rw [heq]
        exact ⟨hD₀.pos _ hxℓ, lt_of_le_of_lt (hD₀.le_one _ hxℓ) (by norm_num)⟩
      · filter_upwards [hopen.mem_nhds hp₀] with p hp x
        have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
        simp only [logUK, h]; rfl
    refine (hlogU_cd.sub hlogUK_cd).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp₀] with p hp
    ext x
    have hD := (coldShootOpen_data hF hν hp).1
    have hsp := coldCan_spec hF hν hp
    have hxℓ : ellZ c₀ Z p.1 * x ∈ Icc 0 (ellZ c₀ Z p.1) :=
      ⟨mul_nonneg hD.hℓ.le x.2.1, by nlinarith [hD.hℓ, x.2.2]⟩
    have h : ν ∈ Icc (1 / 2 : ℝ) 1 ∧ p ∈ ColdShootOpen ν c₀ Z := ⟨hν, hp⟩
    rw [coldCanChiBcf_apply hF hν hp x]
    change _ = logU p x - logUK p x
    simp only [logU, logUK, h, coldCanUBcf, coldCanUKBcf, bcfCompCLM_apply,
      coldCanPB_apply hF hν hp, prU_apply, prK_apply, pbState]
    exact log_div (hsp.2.2.2 _ hxℓ).1.ne' (hD.pos _ hxℓ).ne'
  -- `φ = w - θ + pbD(ℓ² a)`.
  have hPhi_cd : ContDiffOn ℝ 1 (coldCanPhiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
    have hθ_cd : ContDiffOn ℝ 1 (fun p : ColdParam => bcfConstCLM (K := Icc (0 : ℝ) 1) p.2.2.1)
        (ColdShootOpen ν c₀ Z) :=
      bcfConstCLM.contDiff.comp_contDiffOn
        (contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _))
    have hc_cd : ContDiffOn ℝ 1 (fun p : ColdParam => ellZ c₀ Z p.1 ^ 2 * p.1)
        (ColdShootOpen ν c₀ Z) := (hℓ_cd.pow 2).mul contDiffOn_fst
    have hD_cd : ContDiffOn ℝ 1 (fun p : ColdParam => pbDBcf (ellZ c₀ Z p.1 ^ 2 * p.1))
        (ColdShootOpen ν c₀ Z) :=
      contDiffOn_pbDBcf.comp hc_cd fun p hp =>
        mul_pos (pow_pos (coldShootOpen_data hF hν hp).1.hℓ 2) (by linarith [hp.1])
    exact (hW_cd.sub hθ_cd).add hD_cd
  -- Point evaluations at `x = 1`.
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let ev1 : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ⟨1, hI1⟩
  have hU1_cd : ContDiffOn ℝ 1 (fun p => coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1)) (ColdShootOpen ν c₀ Z) :=
    (ev1.contDiff.comp_contDiffOn hU_cd).congr fun p hp => by
      show coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1) = coldCanUBcf hF ν c₀ Z p ⟨1, hI1⟩
      simp [coldCanUBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hp, prU_apply, pbState]
  have hU'1_cd : ContDiffOn ℝ 1 (fun p => coldCanU' hF ν c₀ Z p (ellZ c₀ Z p.1)) (ColdShootOpen ν c₀ Z) :=
    (ev1.contDiff.comp_contDiffOn hU'_cd).congr fun p hp => by
      show coldCanU' hF ν c₀ Z p (ellZ c₀ Z p.1) = coldCanU'Bcf hF ν c₀ Z p ⟨1, hI1⟩
      simp only [coldCanU'Bcf, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        bcfCompCLM_apply, coldCanPB_apply hF hν hp, prU', pbState, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one]
      exact (inv_mul_cancel_left₀ (hℓ_ne p hp) _).symm
  have hW'1_cd : ContDiffOn ℝ 1 (fun p => coldCanW' hF ν c₀ Z p (ellZ c₀ Z p.1)) (ColdShootOpen ν c₀ Z) :=
    (ev1.contDiff.comp_contDiffOn hW'_cd).congr fun p hp => by
      show coldCanW' hF ν c₀ Z p (ellZ c₀ Z p.1) = coldCanW'Bcf hF ν c₀ Z p ⟨1, hI1⟩
      simp only [coldCanW'Bcf, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        bcfCompCLM_apply, coldCanPB_apply hF hν hp, prW', pbState, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one]
      exact (inv_mul_cancel_left₀ (hℓ_ne p hp) _).symm
  have hUK1_cd : ContDiffOn ℝ 1 (fun p => UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1)) (ColdShootOpen ν c₀ Z) :=
    (ev1.contDiff.comp_contDiffOn hUK_cd).congr fun p hp => by
      show UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1) = coldCanUKBcf hF ν c₀ Z p ⟨1, hI1⟩
      simp [coldCanUKBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hp, prK_apply, pbState]
  have hUK'1_cd : ContDiffOn ℝ 1 (fun p => UKc' K K' ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1))
      (ColdShootOpen ν c₀ Z) := by
    have h1 : ContDiffOn ℝ 1 (fun p => (ellZ c₀ Z p.1)⁻¹ * (bcfCompCLM prK' (coldCanPB hF ν c₀ Z p) ⟨1, hI1⟩))
        (ColdShootOpen ν c₀ Z) :=
      (hℓ_cd.inv hℓ_ne).mul (ev1.contDiff.comp_contDiffOn ((bcfCompCLM prK').contDiff.comp_contDiffOn hPB))
    exact h1.congr fun p hp => by
      simp only [bcfCompCLM_apply, coldCanPB_apply hF hν hp, prK', pbState,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        mul_one]
      exact (inv_mul_cancel_left₀ (hℓ_ne p hp) _).symm
  have hU1_ne : ∀ p ∈ ColdShootOpen ν c₀ Z, coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1) ≠ 0 := by
    intro p hp
    have hD := (coldShootOpen_data hF hν hp).1
    exact ((coldCan_spec hF hν hp).2.2.2 _ ⟨hD.hℓ.le, le_rfl⟩).1.ne'
  have hUK1_ne : ∀ p ∈ ColdShootOpen ν c₀ Z, UKc K ν c₀ p.1 p.2.1 (ellZ c₀ Z p.1) ≠ 0 := by
    intro p hp
    have hD := (coldShootOpen_data hF hν hp).1
    exact (hD.pos _ ⟨hD.hℓ.le, le_rfl⟩).ne'
  -- `ψ(ℓ)`.
  have hPsi_cd : ContDiffOn ℝ 1 (coldCanPsiEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (hU'1_cd.div hU1_cd hU1_ne).sub (hUK'1_cd.div hUK1_cd hUK1_ne)
  -- `I(ℓ)/P = (Wd a ℓ - w'(ℓ)) / P`.
  have hI_cd : ContDiffOn ℝ 1 (coldCanIEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
    have hWd_cd : ContDiffOn ℝ 1 (fun p : ColdParam => Wd p.1 (ellZ c₀ Z p.1)) (ColdShootOpen ν c₀ Z) :=
      ContDiff.comp_contDiffOn (g := fun q : ℝ × ℝ => Wd q.1 q.2)
        (f := fun p : ColdParam => (p.1, ellZ c₀ Z p.1))
        (contDiff_Wd.of_le (WithTop.coe_le_coe.mpr le_top)) (contDiffOn_fst.prodMk hℓ_cd)
    refine ((hWd_cd.sub hW'1_cd).div hP_cd hP_ne).congr fun p hp => ?_
    have hD := (coldShootOpen_data hF hν hp).1
    have hIeq := (coldCan_spec hF hν hp).2.1 (ellZ c₀ Z p.1) ⟨hD.hℓ.le, le_rfl⟩
    show coldCanIEdge hF ν c₀ Z p = (Wd p.1 (ellZ c₀ Z p.1) - coldCanW' hF ν c₀ Z p (ellZ c₀ Z p.1)) / Pstar p.1
    rw [coldCanIEdge, hIeq]
    ring
  -- `e₁`, `e₂`, `e₃`.
  have hE1_cd : ContDiffOn ℝ 1 (coldCanE1 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
    have hk_cd : ContDiffOn ℝ 1
        (fun p : ColdParam => -UKc' K K' ν c₀ p.1 p.2.1 (xiM c₀ p.1 p.2.1))
        (ColdShootOpen ν c₀ Z) := by
      intro p hp
      refine ContDiffAt.contDiffWithinAt ?_
      have ha0 : 0 < p.1 := by linarith [hp.1]
      have hP0 : 0 < Pstar p.1 := Pstar_pos ha0
      obtain ⟨hP270, -, -⟩ := Pstar_large hp.1.le
      have hb1 : 1 < bM ν c₀ p.1 p.2.1 := by
        have hζ2 : 1 / 2 ≤ xiM c₀ p.1 p.2.1 := by
          show 1 / 2 ≤ 1 + (p.2.1 - c₀) / Pstar p.1
          have h1 : -2 ≤ p.2.1 - c₀ := (abs_le.mp hp.2.1.le).1
          have h2 : -2 / Pstar p.1 ≤ (p.2.1 - c₀) / Pstar p.1 := div_le_div_of_nonneg_right h1 hP0.le
          have h3 : 2 / Pstar p.1 ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith [hp.1]
          linarith [show -2 / Pstar p.1 = -(2 / Pstar p.1) by ring]
        have hr20 : 20 ≤ √(p.1 / ν) := by
          rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
          apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2, hp.1]
        show 1 < xiM c₀ p.1 p.2.1 * √(p.1 / ν); nlinarith
      have hσ0 : 0 < ColdFamily.sigmaOf K (bM ν c₀ p.1 p.2.1) := (hF.sigmaOf_spec hb1.le).1.1
      have hK'_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => K' q.1 q.2)
          (ColdFamily.sigmaOf K (bM ν c₀ p.1 p.2.1), bM ν c₀ p.1 p.2.1) :=
        (contDiffAt_K'_joint hF hσ0 (by linarith)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hb0_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => bM ν c₀ q.1 q.2) (p.1, p.2.1) :=
        (contDiffAt_bM hν0 ha0).of_le (WithTop.coe_le_coe.mpr le_top)
      have hb_cd : ContDiffAt ℝ 1 (fun q : ColdParam => bM ν c₀ q.1 q.2.1) p :=
        ContDiffAt.comp (g := fun q : ℝ × ℝ => bM ν c₀ q.1 q.2)
          (f := fun q : ColdParam => (q.1, q.2.1)) p hb0_cd
          (contDiffAt_fst.prodMk (contDiffAt_fst.comp p contDiffAt_snd))
      have hσ0_cd : ContDiffAt ℝ 1 (ColdFamily.sigmaOf K) (bM ν c₀ p.1 p.2.1) :=
        ((contDiffOn_sigmaOf hF).contDiffAt (Ici_mem_nhds hb1)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hσ_cd : ContDiffAt ℝ 1 (fun q : ColdParam => ColdFamily.sigmaOf K (bM ν c₀ q.1 q.2.1)) p :=
        ContDiffAt.comp (g := ColdFamily.sigmaOf K) (f := fun q : ColdParam => bM ν c₀ q.1 q.2.1)
          p hσ0_cd hb_cd
      have hsq0_cd : ContDiffAt ℝ 1 Real.sqrt (p.1 / ν) :=
        (contDiffAt_sqrt (div_pos ha0 hν0).ne').of_le (WithTop.coe_le_coe.mpr le_top)
      have hsq_cd : ContDiffAt ℝ 1 (fun q : ColdParam => √(q.1 / ν)) p :=
        ContDiffAt.comp (g := Real.sqrt) (f := fun q : ColdParam => q.1 / ν) p hsq0_cd
          (contDiffAt_fst.div_const ν)
      have hK'_comp : ContDiffAt ℝ 1 (fun q : ColdParam =>
          K' (ColdFamily.sigmaOf K (bM ν c₀ q.1 q.2.1)) (bM ν c₀ q.1 q.2.1)) p :=
        ContDiffAt.comp (g := fun q : ℝ × ℝ => K' q.1 q.2)
          (f := fun q : ColdParam => (ColdFamily.sigmaOf K (bM ν c₀ q.1 q.2.1), bM ν c₀ q.1 q.2.1))
          p hK'_cd (hσ_cd.prodMk hb_cd)
      exact (hsq_cd.mul hK'_comp).neg
    have hz_cd : ContDiffOn ℝ 1 (fun p : ColdParam => p.2.1) (ColdShootOpen ν c₀ Z) :=
      contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)
    have hden_cd : ContDiffOn ℝ 1
        (fun p : ColdParam => -UKc' K K' ν c₀ p.1 p.2.1 (xiM c₀ p.1 p.2.1) * (p.2.1 + Z) / Pstar p.1)
        (ColdShootOpen ν c₀ Z) :=
      (hk_cd.mul (hz_cd.add contDiffOn_const)).div hP_cd hP_ne
    have hden_pos : ∀ p ∈ ColdShootOpen ν c₀ Z,
        0 < -UKc' K K' ν c₀ p.1 p.2.1 (xiM c₀ p.1 p.2.1) * (p.2.1 + Z) / Pstar p.1 := by
      intro p hp
      have ha0 : 0 < p.1 := by linarith [hp.1]
      have hP0 : 0 < Pstar p.1 := Pstar_pos ha0
      obtain ⟨hP270, -, -⟩ := Pstar_large hp.1.le
      have hb1 : 1 ≤ bM ν c₀ p.1 p.2.1 := by
        have hζ2 : 1 / 2 ≤ xiM c₀ p.1 p.2.1 := by
          show 1 / 2 ≤ 1 + (p.2.1 - c₀) / Pstar p.1
          have h1 : -2 ≤ p.2.1 - c₀ := (abs_le.mp hp.2.1.le).1
          have h2 : -2 / Pstar p.1 ≤ (p.2.1 - c₀) / Pstar p.1 := div_le_div_of_nonneg_right h1 hP0.le
          have h3 : 2 / Pstar p.1 ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith [hp.1]
          linarith [show -2 / Pstar p.1 = -(2 / Pstar p.1) by ring]
        have hr20 : 20 ≤ √(p.1 / ν) := by
          rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
          apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2, hp.1]
        show 1 ≤ xiM c₀ p.1 p.2.1 * √(p.1 / ν); nlinarith
      obtain ⟨⟨hσ0, _⟩, hσb⟩ := hF.sigmaOf_spec hb1
      have hbz : IsFirstZero (K (ColdFamily.sigmaOf K (bM ν c₀ p.1 p.2.1))) (bM ν c₀ p.1 p.2.1) := by
        convert hF.isFirstZero hσ0; exact hσb.symm
      have hkpos : 0 < -K' (ColdFamily.sigmaOf K (bM ν c₀ p.1 p.2.1)) (bM ν c₀ p.1 p.2.1) := by
        linarith [((hF _ hσ0).cold_signs hσ0 hbz).2]
      have hkξ : 0 < -UKc' K K' ν c₀ p.1 p.2.1 (xiM c₀ p.1 p.2.1) := by
        show 0 < -(√(p.1 / ν) * K' (ColdFamily.sigmaOf K (bM ν c₀ p.1 p.2.1)) (bM ν c₀ p.1 p.2.1))
        rw [← mul_neg]
        exact mul_pos (sqrt_pos.mpr (div_pos ha0 hν0)) hkpos
      exact div_pos (mul_pos hkξ (by linarith [hp.2.2.1])) hP0
    exact (hU1_cd.div hden_cd fun p hp => (hden_pos p hp).ne').log fun p hp =>
      div_ne_zero (hU1_ne p hp) (hden_pos p hp).ne'
  have hE2_cd : ContDiffOn ℝ 1 (coldCanE2 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    ((((contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).add contDiffOn_const).mul
      (hU'1_cd.neg.div hU1_cd hU1_ne)).div hP_cd hP_ne).sub contDiffOn_const
  have hE3_cd : ContDiffOn ℝ 1 (coldCanE3 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) :=
    (hW'1_cd.div hP_cd hP_ne).sub contDiffOn_const
  -- `G_cold = β * ℓ * ∫₀¹ (ℓ x - 1) e^{w(ℓ x)} U(ℓ x) dx` via `bcfIntegral01CLM`.
  have hG_cd : ContDiffOn ℝ 1 (coldCanGCold hF ν c₀ Z) (ColdShootOpen ν c₀ Z) := by
    let expWBcf : ColdParam → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun p =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x => exp (coldCanWBcf hF ν c₀ Z p x),
          Real.continuous_exp.comp (coldCanWBcf hF ν c₀ Z p).continuous⟩
    have hexpW_cd : ContDiffOn ℝ 1 expWBcf (ColdShootOpen ν c₀ Z) := by
      intro p₀ hp₀
      refine ContDiffAt.contDiffWithinAt ?_
      set M := ‖coldCanWBcf hF ν c₀ Z p₀‖ + 1
      refine contDiffAt_bcf_comp (hW_cd.contDiffAt (hopen.mem_nhds hp₀))
        (contDiff_exp.contDiffOn (s := Ioo (-M) M)) (fun x => ?_)
        (Eventually.of_forall fun p x => rfl)
      have h1 : |coldCanWBcf hF ν c₀ Z p₀ x| ≤ ‖coldCanWBcf hF ν c₀ Z p₀‖ := by
        simpa [Real.norm_eq_abs] using (coldCanWBcf hF ν c₀ Z p₀).norm_coe_le_norm x
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    let idBcf : Icc (0 : ℝ) 1 →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => (x : ℝ), continuous_subtype_val⟩
    let linBcf : ColdParam → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun p =>
      ellZ c₀ Z p.1 • idBcf - bcfConstCLM 1
    have hlin_cd : ContDiffOn ℝ 1 linBcf (ColdShootOpen ν c₀ Z) :=
      (hℓ_cd.smul contDiffOn_const).sub contDiffOn_const
    let intBcf : ColdParam → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun p =>
      linBcf p * expWBcf p * coldCanUBcf hF ν c₀ Z p
    have hint_cd : ContDiffOn ℝ 1 intBcf (ColdShootOpen ν c₀ Z) :=
      (hlin_cd.mul hexpW_cd).mul hU_cd
    have hβ_cd : ContDiffOn ℝ 1 (fun p : ColdParam => p.2.2.2) (ColdShootOpen ν c₀ Z) :=
      contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
    refine ((hβ_cd.mul hℓ_cd).mul (bcfIntegral01CLM.contDiff.comp_contDiffOn hint_cd)).congr
      fun p hp => ?_
    have hD := (coldShootOpen_data hF hν hp).1
    have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun ξ => (ξ - 1) * exp (coldCanW hF ν c₀ Z p ξ) * coldCanU hF ν c₀ Z p ξ) hD.hℓ.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have heq_int : bcfIntegral01CLM (intBcf p) =
        ∫ x in (0 : ℝ)..1,
          (ellZ c₀ Z p.1 * x - 1) * exp (coldCanW hF ν c₀ Z p (ellZ c₀ Z p.1 * x)) *
            coldCanU hF ν c₀ Z p (ellZ c₀ Z p.1 * x) := by
      refine bcfIntegral01CLM_eq_integral _ _ fun x hx => ?_
      simp [intBcf, linBcf, expWBcf, idBcf, bcfConstCLM_apply,
        coldCanWBcf, coldCanUBcf, bcfCompCLM_apply,
        coldCanPB_apply hF hν hp, prW_apply, prU_apply, pbState]
    show coldCanGCold hF ν c₀ Z p = p.2.2.2 * ellZ c₀ Z p.1 * bcfIntegral01CLM (intBcf p)
    rw [coldCanGCold, heq_int, hsub]
    field_simp [hD.hℓ.ne']
  exact ⟨hU_cd, hU'_cd, hW_cd, hW'_cd, hChi_cd, hPhi_cd, hPsi_cd, hI_cd, hE1_cd, hE2_cd, hE3_cd, hG_cd⟩

/-! ### Section 4: Complete headline theorem `coldregv3_theorem` -/

/-- The four parameter derivative directions of Theorem `coldregv3:theorem`:
`p = a`, `p = z`, `p = θ`, and `D_β = β ∂_β`. -/
def coldDirA : ColdParam := (1, 0, 0, 0)
def coldDirZ : ColdParam := (0, 1, 0, 0)
def coldDirTheta : ColdParam := (0, 0, 1, 0)
def coldDirDBeta (β : ℝ) : ColdParam := (0, 0, 0, β)

/-- Helper: extract directional derivative along `t ↦ p₀ + t • v` from `HasFDerivAt`. -/
private lemma hasDerivAt_cold_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ColdParam → Y} {p₀ v : ColdParam} (hF : HasFDerivAt F (fderiv ℝ F p₀) p₀) :
    HasDerivAt (fun t : ℝ => F (p₀ + t • v)) (fderiv ℝ F p₀ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p₀
  have hF' : HasFDerivAt F (fderiv ℝ F p₀) (p₀ + (0 : ℝ) • v) := by simpa using hF
  exact hF'.comp_hasDerivAt 0 hline

set_option maxHeartbeats 800000 in
/-- **Theorem `coldregv3:theorem` (complete statement, `paper.txt` lines 642–714)**:
For fixed `c₀` and `C₀`, for every sufficiently large `β₀`, every `ν ∈ [1/2, 1]`, and every
parameter point `p = (a, z, θ, β)` in the cold regime
`|a - a_c(β)| ≤ 1`, `|z - c₀| ≤ 1`, `q = e^θ / (ν P_*(a)²) ≤ C₀ / β⁶`
(with `Z = cutZ β = 6 log β` held fixed locally for parameter derivatives):
1. **Scalar inputs `coldregv3:inputs`**: `a ≍ log β`, `P ≍ β a`, `μ ≤ 410 a / β`,
   `δ_μ ≤ 400000 / (β³ a)`, and `μ_K` is `C^∞` with `|∂_a μ| + |∂_z μ| ≤ 4 μ`.
2. **Existence, uniqueness, `C^∞` in `ξ`, and bounds (`coldregv3:bvp`, `coldregv3:fuel`,
   `coldregv3:temperature`, `coldregv3:I`)**: the canonical solution `(U, U', w, w')` satisfies
   `ColdRegionSol`, is `ContDiffOn ℝ (⊤ : ℕ∞)` on `[0, ℓ]`, and obeys `ColdRegionEdge`
   (`|e_i| ≤ 100 a Z / P`, `|G_cold| ≤ 200 β P q`), including the physical-fuel form
   `f = β ν U`, `λ_K = β ν k_ξ / P` of `coldregv3:edge-errors`.
3. **Joint `C¹` dependence on `(a, z, θ, β)` (with `Z` fixed)**: `p` lies in the open set
   `ColdShootOpen ν c₀ Z`, on which all pulled-back profiles `(U(ℓ·), U'(ℓ·), w(ℓ·), w'(ℓ·))`,
   the pulled-back corrections `χ(ℓ·), φ(ℓ·)` (into `Icc (0 : ℝ) 1 →ᵇ ℝ`), and the scalar outputs
   `ψ(ℓ), I(ℓ)/P, e₁, e₂, e₃, G_cold` (into `ℝ`) are jointly **`ContDiffOn ℝ 1`**.
4. **Sharp Fréchet / partial derivative bounds (`coldregv3:correction-derivatives`,
   `coldregv3:edge-az`, `coldregv3:edge-other`, `coldregv3:centroid`)** with `C = 10⁸`,
   `H_a = H_z = a Z`, `H_θ = H_{D_β} = 1`:
   for every `v ∈ {coldDirA, coldDirZ, coldDirTheta, coldDirDBeta β}` with corresponding `H_p`:
   - `‖fderiv ℝ (coldCanChiBcf ...) p v‖ ≤ 10⁸ H_p q`
   - `‖fderiv ℝ (coldCanPhiBcf ...) p v‖ ≤ 10⁸ H_p β q`
   - `|fderiv ℝ (coldCanPsiEdge ...) p v| ≤ 10⁸ H_p P q`
   - `|fderiv ℝ (coldCanIEdge ...) p v| ≤ 10⁸ H_p β q`
   - `|e_i| + |∂_a e_i| + |∂_z e_i| ≤ 3 · 10⁸ a Z / P`
   - `|∂_θ e_i| + |D_β e_i| ≤ 2 · 10⁸ β q`
   - `|G_cold| ≤ 200 β P q` and `|fderiv ℝ (coldCanGCold ...) p v| ≤ 10⁸ H_p β P q ≤ 10⁸ / β³`. -/
theorem coldregv3_theorem {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ p : ColdParam,
      let a := p.1; let z := p.2.1; let θ := p.2.2.1; let β := p.2.2.2
      let Z := cutZ β; let P := Pstar a; let ℓ := ellZ c₀ Z a
      let q := exp θ / (ν * P ^ 2); let h := z + Z
      β₀ ≤ β → |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 → q ≤ C₀ / β ^ 6 →
      -- (1) Scalar inputs `coldregv3:inputs`
      ((log β ≤ a ∧ a ≤ 3 * log β) ∧
       (1 / 32 * (β * a) ≤ P ∧ P ≤ 32 * (β * a)) ∧
       (0 < muK K ν c₀ a z ∧ muK K ν c₀ a z ≤ 410 * a / β) ∧
       muK K ν c₀ a z / (ν * P ^ 2) ≤ 400000 / (β ^ 3 * a) ∧
       ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × ℝ => muK K ν c₀ r.1 r.2) (a, z) ∧
       |fderiv ℝ (fun r : ℝ × ℝ => muK K ν c₀ r.1 r.2) (a, z) (1, 0)| +
         |fderiv ℝ (fun r : ℝ × ℝ => muK K ν c₀ r.1 r.2) (a, z) (0, 1)| ≤ 4 * muK K ν c₀ a z) ∧
      -- (2) Existence, uniqueness, `C^∞` in `ξ`, BVP/fuel/temperature/I/edge/centroid bounds
      (ColdRegionSol K K' ν c₀ β a z θ
          (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
          (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) ∧
       ColdRegionEdge K K' ν c₀ β a z θ
          (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
          (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) (coldCanU hF ν c₀ Z p) (Icc 0 ℓ) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) (coldCanU' hF ν c₀ Z p) (Icc 0 ℓ) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) (coldCanW hF ν c₀ Z p) (Icc 0 ℓ) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) (coldCanW' hF ν c₀ Z p) (Icc 0 ℓ) ∧
       -- Exact physical-fuel identities `coldregv3:edge-errors` with `f = β ν U`, `λ_K = β ν k_ξ / P`
       (let f := fun ξ => β * ν * coldCanU hF ν c₀ Z p ξ
        let f' := fun ξ => β * ν * coldCanU' hF ν c₀ Z p ξ
        let lamK := β * ν * (-UKc' K K' ν c₀ a z (xiM c₀ a z)) / P
        f ℓ = lamK * h * exp (coldCanE1 hF ν c₀ Z p) ∧
        -f' ℓ / (P * f ℓ) = (1 + coldCanE2 hF ν c₀ Z p) / h ∧
        coldCanW' hF ν c₀ Z p ℓ / P = 1 + coldCanE3 hF ν c₀ Z p)) ∧
      -- (3) Joint `ContDiffOn ℝ 1` on the open neighborhood `ColdShootOpen ν c₀ Z` containing `p`
      (p ∈ ColdShootOpen ν c₀ Z ∧
       IsOpen (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanUBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanU'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanWBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanW'Bcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanChiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanPhiBcf hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanPsiEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanIEdge hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanE1 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanE2 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanE3 hF ν c₀ Z) (ColdShootOpen ν c₀ Z) ∧
       ContDiffOn ℝ 1 (coldCanGCold hF ν c₀ Z) (ColdShootOpen ν c₀ Z)) ∧
      -- (4) Sharp Fréchet derivative bounds (`coldregv3:correction-derivatives`, `edge-az`, `edge-other`, `centroid`)
      ((∀ (v : ColdParam) (Hp : ℝ),
          (v = coldDirA ∧ Hp = a * Z) ∨ (v = coldDirZ ∧ Hp = a * Z) ∨
          (v = coldDirTheta ∧ Hp = 1) ∨ (v = coldDirDBeta β ∧ Hp = 1) →
          ‖fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p v‖ ≤ 10 ^ 8 * Hp * q ∧
          ‖fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p v‖ ≤ 10 ^ 8 * Hp * (β * q) ∧
          |fderiv ℝ (coldCanPsiEdge hF ν c₀ Z) p v| ≤ 10 ^ 8 * Hp * (P * q) ∧
          |fderiv ℝ (coldCanIEdge hF ν c₀ Z) p v| ≤ 10 ^ 8 * Hp * (β * q) ∧
          |fderiv ℝ (coldCanGCold hF ν c₀ Z) p v| ≤ 10 ^ 8 * Hp * (β * P * q) ∧
          10 ^ 8 * Hp * (β * P * q) ≤ 10 ^ 8 / β ^ 3) ∧
       (|coldCanE1 hF ν c₀ Z p| +
          |fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirA| +
          |fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirZ| ≤ 3 * 10 ^ 8 * (a * Z / P)) ∧
       (|coldCanE2 hF ν c₀ Z p| +
          |fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirA| +
          |fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirZ| ≤ 3 * 10 ^ 8 * (a * Z / P)) ∧
       (|coldCanE3 hF ν c₀ Z p| +
          |fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirA| +
          |fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirZ| ≤ 3 * 10 ^ 8 * (a * Z / P)) ∧
       (|fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirTheta| +
          |fderiv ℝ (coldCanE1 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 2 * 10 ^ 8 * (β * q)) ∧
       (|fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirTheta| +
          |fderiv ℝ (coldCanE2 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 2 * 10 ^ 8 * (β * q)) ∧
       (|fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirTheta| +
          |fderiv ℝ (coldCanE3 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 2 * 10 ^ 8 * (β * q))) := by
  obtain ⟨β₁, hβ₁_1, hinp⟩ := coldregv3_inputs hF c₀
  obtain ⟨β₂, hedge⟩ := hF.cold_region_edge c₀ C₀
  obtain ⟨β₃, hC1⟩ := hF.cold_region_C1 c₀ C₀
  set β_lo : ℝ := max (max β₁ (max β₂ β₃))
    (max (exp (|c₀| + 500)) (40000 * |C₀| + 2))
  refine ⟨β_lo, le_max_of_le_left (le_max_left _ _ |>.trans' hβ₁_1), ?_⟩
  intro ν hν p a z θ β Z P ℓ q h hβ ha hz hq
  have hβ1 : β₁ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ2 : β₂ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ))
  have hβ3 : β₃ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ))
  have hβe : exp (|c₀| + 500) ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβC : 40000 * |C₀| + 2 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hβ_ge2 : 2 ≤ β := by linarith [abs_nonneg C₀]
  have hlogβ : |c₀| + 500 ≤ log β := by
    rw [← log_exp (|c₀| + 500)]; exact log_le_log (exp_pos _) hβe
  -- (1) Inputs
  have h_inputs := hinp β hβ1 ν hν a z ha hz
  have ha_lo : log β ≤ a := h_inputs.1.1
  have ha400 : 400 < a := by linarith [abs_nonneg c₀]
  have hP0 : 0 < P := Pstar_pos (by linarith)
  have hq0 : 0 < q := div_pos (exp_pos θ) (mul_pos hν0 (pow_pos hP0 2))
  -- Membership of ANY `(a, z', θ, β)` with `|z' - c₀| ≤ 1` in `ColdShootOpen ν c₀ Z`.
  have hmem_open : ∀ z' : ℝ, |z' - c₀| ≤ 1 → (a, z', θ, β) ∈ ColdShootOpen ν c₀ Z := by
    intro z' hz'
    have hZ_eq : Z = 6 * log β := rfl
    have hz'_lo : c₀ - 1 ≤ z' := by linarith [(abs_le.mp hz').1]
    have h1 : |z' - c₀| < 2 := by linarith
    have h2 : 64 < z' + Z := by linarith [neg_abs_le c₀]
    have h3 : 0 ≤ Z + c₀ := by linarith [neg_abs_le c₀]
    have h4 : Z + c₀ < 7 * a := by linarith [le_abs_self c₀]
    have h5 : 20000 * (1 + β) * q < 1 := by
      have hβ2_le : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1β : 1 + β ≤ 2 * β := by linarith
      have hq_le : q ≤ |C₀| / β ^ 6 := hq.trans (div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity))
      have hprod : 20000 * (1 + β) * q ≤ 40000 * |C₀| / β ^ 5 := by
        calc 20000 * (1 + β) * q
            ≤ 20000 * (2 * β) * (|C₀| / β ^ 6) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1β (by norm_num)) hq_le hq0.le (by positivity)
          _ = 40000 * |C₀| / β ^ 5 := by field_simp; ring
      have hβ5 : β ≤ β ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      have h40 : 40000 * |C₀| / β ^ 5 < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact lt_of_le_of_lt hprod h40
    exact ⟨ha400, h1, h2, h3, h4, hβ0, h5⟩
  have hp_open : p ∈ ColdShootOpen ν c₀ Z := hmem_open z hz
  -- (2) BVP solution, edge bounds, `C^∞` in `ξ`, and physical-fuel edge identities.
  obtain ⟨U₀, U₀', w₀, w₀', hsol₀, hedge₀⟩ := hedge β hβ2 ν hν a z θ ha hz hq
  have hcl₀ : ColdClass ν a (muK K ν c₀ a z) ℓ β θ U₀ U₀' w₀ w₀' :=
    ⟨hsol₀.1, hsol₀.2.1, hsol₀.2.2.1, hsol₀.2.2.2.1, hsol₀.2.2.2.2.1, fun ξ hξ => by
      have h1 := hsol₀.2.2.2.2.2.1 ξ hξ
      have h2 : 800 * β * q ≤ 1 := by
        have := hp_open.2.2.2.2.2.2
        have hq' : 0 < q := hq0
        nlinarith
      exact ⟨h1.1, h1.2.trans h2⟩⟩
  have huniq_eq := coldCan_unique hF hν hp_open hcl₀
  have hD_p := (coldShootOpen_data hF hν hp_open).1
  have hℓ0 : 0 < ℓ := hD_p.hℓ
  have hcan_sol : ColdRegionSol K K' ν c₀ β a z θ
      (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
      (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) := by
    have hcl := (coldCan_spec hF hν hp_open).1
    refine ⟨hcl.ode, hcl.U0, hcl.U'0, hcl.w'0, hcl.wℓ,
      fun ξ hξ => by rw [← (huniq_eq ξ hξ).2.2.1]; exact hsol₀.2.2.2.2.2.1 ξ hξ,
      fun ξ hξ => by rw [← (huniq_eq ξ hξ).1, ← (huniq_eq ξ hξ).2.1]; exact hsol₀.2.2.2.2.2.2.1 ξ hξ,
      fun ξ hξ => ?_,
      fun V V' v v' hode hV0 hV'0 hv'0 hvℓ hcls ξ hξ => by
        have h := hsol₀.2.2.2.2.2.2.2.2 V V' v v' hode hV0 hV'0 hv'0 hvℓ hcls ξ hξ
        exact ⟨h.1.trans (huniq_eq ξ hξ).1, h.2.trans (huniq_eq ξ hξ).2.2.1⟩⟩
    have hIeq : innerI a (fun t => exp (coldCanW hF ν c₀ Z p t) * coldCanU hF ν c₀ Z p t) ξ =
        innerI a (fun t => exp (w₀ t) * U₀ t) ξ := by
      unfold innerI
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hξ.1] at ht
      have htℓ : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
      dsimp only
      rw [← (huniq_eq t htℓ).1, ← (huniq_eq t htℓ).2.2.1]
    rw [← (huniq_eq ξ hξ).2.2.2, hIeq]
    exact hsol₀.2.2.2.2.2.2.2.1 ξ hξ
  have hcan_edge : ColdRegionEdge K K' ν c₀ β a z θ
      (coldCanU hF ν c₀ Z p) (coldCanU' hF ν c₀ Z p)
      (coldCanW hF ν c₀ Z p) (coldCanW' hF ν c₀ Z p) := by
    have hℓm : ℓ ∈ Icc 0 ℓ := ⟨hℓ0.le, le_rfl⟩
    have hGeq : ∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * exp (coldCanW hF ν c₀ Z p ξ) * coldCanU hF ν c₀ Z p ξ =
        ∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * exp (w₀ ξ) * U₀ ξ := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hℓ0.le] at hξ
      rw [← (huniq_eq ξ hξ).1, ← (huniq_eq ξ hξ).2.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show |coldCanE1 hF ν c₀ Z p| ≤ _
      unfold coldCanE1
      rw [← (huniq_eq ℓ hℓm).1]; exact hedge₀.1
    · show |coldCanE2 hF ν c₀ Z p| ≤ _
      unfold coldCanE2
      rw [← (huniq_eq ℓ hℓm).1, ← (huniq_eq ℓ hℓm).2.1]; exact hedge₀.2.1
    · show |coldCanE3 hF ν c₀ Z p| ≤ _
      unfold coldCanE3
      rw [← (huniq_eq ℓ hℓm).2.2.2]; exact hedge₀.2.2.1
    · show |β * ∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * exp (coldCanW hF ν c₀ Z p ξ) * coldCanU hF ν c₀ Z p ξ| ≤ _
      rw [hGeq]; exact hedge₀.2.2.2
  have hsmooth := coldODE_contDiffOn (uniqueDiffOn_Icc hℓ0) hcan_sol.1
  -- Exact algebraic identities `coldregv3:edge-errors` in physical variables `f = β ν U`.
  have hedge_ids :
      (let f := fun ξ => β * ν * coldCanU hF ν c₀ Z p ξ
       let f' := fun ξ => β * ν * coldCanU' hF ν c₀ Z p ξ
       let lamK := β * ν * (-UKc' K K' ν c₀ a z (xiM c₀ a z)) / P
       f ℓ = lamK * h * exp (coldCanE1 hF ν c₀ Z p) ∧
       -f' ℓ / (P * f ℓ) = (1 + coldCanE2 hF ν c₀ Z p) / h ∧
       coldCanW' hF ν c₀ Z p ℓ / P = 1 + coldCanE3 hF ν c₀ Z p) := by
    have hUℓ_pos : 0 < coldCanU hF ν c₀ Z p ℓ := (hcan_sol.2.2.2.2.2.2.1 ℓ ⟨hℓ0.le, le_rfl⟩).1
    have hh_pos : 0 < h := by linarith [hp_open.2.2.1]
    have hkξ_pos : 0 < -UKc' K K' ν c₀ a z (xiM c₀ a z) := by
      have hb1 : 1 ≤ bM ν c₀ a z := by
        obtain ⟨hP270, -, -⟩ := Pstar_large hp_open.1.le
        have hζ2 : 1 / 2 ≤ xiM c₀ a z := by
          show 1 / 2 ≤ 1 + (z - c₀) / Pstar a
          have h1 : -1 ≤ z - c₀ := (abs_le.mp hz).1
          have h2 : -1 / Pstar a ≤ (z - c₀) / Pstar a := div_le_div_of_nonneg_right h1 hP0.le
          have h3 : 1 / Pstar a ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith [hp_open.1]
          linarith [show -1 / Pstar a = -(1 / Pstar a) by ring]
        have hr20 : 20 ≤ √(a / ν) := by
          rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
          apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2, hp_open.1]
        show 1 ≤ xiM c₀ a z * √(a / ν); nlinarith
      obtain ⟨⟨hσ0, _⟩, hσb⟩ := hF.sigmaOf_spec hb1
      have hbz : IsFirstZero (K (ColdFamily.sigmaOf K (bM ν c₀ a z))) (bM ν c₀ a z) := by
        convert hF.isFirstZero hσ0; exact hσb.symm
      have hkpos : 0 < -K' (ColdFamily.sigmaOf K (bM ν c₀ a z)) (bM ν c₀ a z) := by
        linarith [((hF _ hσ0).cold_signs hσ0 hbz).2]
      show 0 < -(√(a / ν) * K' (ColdFamily.sigmaOf K (bM ν c₀ a z)) (bM ν c₀ a z))
      rw [← mul_neg]; exact mul_pos (sqrt_pos.mpr (div_pos (by linarith) hν0)) hkpos
    have hkξ_ne : UKc' K K' ν c₀ a z (xiM c₀ a z) ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      change β * ν * coldCanU hF ν c₀ Z p ℓ =
        β * ν * (-UKc' K K' ν c₀ a z (xiM c₀ a z)) / P * h *
          exp (log (coldCanU hF ν c₀ Z p ℓ / (-UKc' K K' ν c₀ a z (xiM c₀ a z) * h / P)))
      rw [exp_log (div_pos hUℓ_pos (div_pos (mul_pos hkξ_pos hh_pos) hP0))]
      field_simp [hP0.ne', hh_pos.ne', hkξ_ne]
    · dsimp only
      change -(β * ν * coldCanU' hF ν c₀ Z p ℓ) / (P * (β * ν * coldCanU hF ν c₀ Z p ℓ)) =
        (1 + (h * (-coldCanU' hF ν c₀ Z p ℓ / coldCanU hF ν c₀ Z p ℓ) / P - 1)) / h
      field_simp [hP0.ne', hh_pos.ne', hUℓ_pos.ne', hβ0.ne', hν0.ne']; ring
    · change coldCanW' hF ν c₀ Z p ℓ / P = 1 + (coldCanW' hF ν c₀ Z p ℓ / P - 1)
      ring
  -- (3) Joint `ContDiffOn ℝ 1` of all 12 canonical maps on `ColdShootOpen ν c₀ Z`.
  have hC1_all := coldCan_all_contDiffOn hF hν (c₀ := c₀) (Z := Z)
  obtain ⟨hU_cd, hU'_cd, hW_cd, hW'_cd, hChi_cd, hPhi_cd, hPsi_cd, hI_cd, hE1_cd, hE2_cd,
    hE3_cd, hG_cd⟩ := hC1_all
  have hopen := isOpen_coldShootOpen hν0 c₀ Z
  -- (4) Sharp derivative bounds at every interior point `(a, z', θ, β)` with `|z' - c₀| < 1`,
  -- then transferred to `z` (including boundary `|z - c₀| = 1`) by continuity of `fderiv`.
  have hbounds_int : ∀ z' : ℝ, |z' - c₀| < 1 →
      let p' : ColdParam := (a, z', θ, β)
      (∀ (v : ColdParam) (Hp : ℝ),
        (v = coldDirA ∧ Hp = a * Z) ∨ (v = coldDirZ ∧ Hp = a * Z) ∨
        (v = coldDirTheta ∧ Hp = 1) ∨ (v = coldDirDBeta β ∧ Hp = 1) →
        ‖fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * Hp * q ∧
        ‖fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * Hp * (β * q) ∧
        |fderiv ℝ (coldCanPsiEdge hF ν c₀ Z) p' v| ≤ 10 ^ 8 * Hp * (P * q) ∧
        |fderiv ℝ (coldCanIEdge hF ν c₀ Z) p' v| ≤ 10 ^ 8 * Hp * (β * q) ∧
        |fderiv ℝ (coldCanGCold hF ν c₀ Z) p' v| ≤ 10 ^ 8 * Hp * (β * P * q) ∧
        10 ^ 8 * Hp * (β * P * q) ≤ 10 ^ 8 / β ^ 3) ∧
      (|fderiv ℝ (coldCanE1 hF ν c₀ Z) p' coldDirA| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE1 hF ν c₀ Z) p' coldDirZ| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE2 hF ν c₀ Z) p' coldDirA| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE2 hF ν c₀ Z) p' coldDirZ| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE3 hF ν c₀ Z) p' coldDirA| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE3 hF ν c₀ Z) p' coldDirZ| ≤ 10 ^ 8 * (a * Z / P) ∧
       |fderiv ℝ (coldCanE1 hF ν c₀ Z) p' coldDirTheta| ≤ 10 ^ 8 * (β * q) ∧
       |fderiv ℝ (coldCanE1 hF ν c₀ Z) p' (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q) ∧
       |fderiv ℝ (coldCanE2 hF ν c₀ Z) p' coldDirTheta| ≤ 10 ^ 8 * (β * q) ∧
       |fderiv ℝ (coldCanE2 hF ν c₀ Z) p' (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q) ∧
       |fderiv ℝ (coldCanE3 hF ν c₀ Z) p' coldDirTheta| ≤ 10 ^ 8 * (β * q) ∧
       |fderiv ℝ (coldCanE3 hF ν c₀ Z) p' (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q)) := by
    intro z' hz' p'
    have hp'_open : p' ∈ ColdShootOpen ν c₀ Z := hmem_open z' hz'.le
    -- Along any direction `v : ColdParam`, `cold_region_C1` bounds the line derivative at `t = 0`.
    have hdir : ∀ v : ColdParam,
        let H := a * Z * (|v.1| + |v.2.1|) + |v.2.2.1| + |v.2.2.2| / β
        ‖fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * H * q ∧
        ‖fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * H * (β * q) ∧
        |fderiv ℝ (coldCanPsiEdge hF ν c₀ Z) p' v| ≤ 10 ^ 8 * H * (P * q) ∧
        |fderiv ℝ (coldCanIEdge hF ν c₀ Z) p' v| ≤ 10 ^ 8 * H * (β * q) ∧
        |fderiv ℝ (coldCanE1 hF ν c₀ Z) p' v| ≤
          10 ^ 8 * (a * Z / P * (|v.1| + |v.2.1|) + β * q * (|v.2.2.1| + |v.2.2.2| / β)) ∧
        |fderiv ℝ (coldCanE2 hF ν c₀ Z) p' v| ≤
          10 ^ 8 * (a * Z / P * (|v.1| + |v.2.1|) + β * q * (|v.2.2.1| + |v.2.2.2| / β)) ∧
        |fderiv ℝ (coldCanE3 hF ν c₀ Z) p' v| ≤
          10 ^ 8 * (a * Z / P * (|v.1| + |v.2.1|) + β * q * (|v.2.2.1| + |v.2.2.2| / β)) ∧
        |fderiv ℝ (coldCanGCold hF ν c₀ Z) p' v| ≤ 10 ^ 8 * H * (β * P * q) ∧
        a * Z * (β * P * q) ≤ 1 / β ^ 3 := by
      intro v H
      let line : ℝ → ColdParam := fun t => p' + t • v
      have hline0 : line 0 = p' := by simp [line]
      have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
      have hev_open : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ ColdShootOpen ν c₀ Z := by
        have ht := hline_cont.continuousAt (x := (0 : ℝ)).tendsto
        rw [hline0] at ht
        exact ht.eventually (hopen.mem_nhds hp'_open)
      have hev_z : ∀ᶠ t in 𝓝 (0 : ℝ), |z' + t * v.2.1 - c₀| ≤ 1 := by
        have hc : ContinuousAt (fun t : ℝ => |z' + t * v.2.1 - c₀|) 0 := by fun_prop
        have ht := hc.tendsto
        simp only [zero_mul, add_zero] at ht
        exact (ht.eventually (gt_mem_nhds hz')).mono fun _ h => h.le
      have hev_cl : ∀ᶠ t in 𝓝 (0 : ℝ),
          ColdClass ν (a + t * v.1) (muK K ν c₀ (a + t * v.1) (z' + t * v.2.1))
            (ellZ c₀ Z (a + t * v.1)) (β + t * v.2.2.2) (θ + t * v.2.2.1)
            (coldCanU hF ν c₀ Z (line t)) (coldCanU' hF ν c₀ Z (line t))
            (coldCanW hF ν c₀ Z (line t)) (coldCanW' hF ν c₀ Z (line t)) := by
        filter_upwards [hev_open] with t ht
        simpa [line, p'] using (coldCan_spec hF hν ht).1
      have hda : HasDerivAt (fun t : ℝ => a + t * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add a
      have hdz : HasDerivAt (fun t : ℝ => z' + t * v.2.1) v.2.1 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add z'
      have hdθ : HasDerivAt (fun t : ℝ => θ + t * v.2.2.1) v.2.2.1 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add θ
      have hdβ : HasDerivAt (fun t : ℝ => β + t * v.2.2.2) v.2.2.2 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add β
      have hc1 := (hC1 ν hν (a := fun t => a + t * v.1) (z := fun t => z' + t * v.2.1)
        (θ := fun t => θ + t * v.2.2.1) (β := fun t => β + t * v.2.2.2)
        (t₀ := 0) (by simpa using hβ3) (by simpa using ha) hev_z (by simpa using hq)
        hda hdz hdθ hdβ).2 _ _ _ _ (by simpa using hev_cl)
      obtain ⟨hχφ_c, ⟨Dψ, hDψ, bDψ⟩, ⟨DI, hDI, bDI⟩, ⟨D1, hD1, bD1⟩, ⟨D2, hD2, bD2⟩,
        ⟨D3, hD3, bD3⟩, ⟨DG, hDG, bDG⟩, hlast⟩ := hc1
      simp only [zero_mul, add_zero] at bDψ bDI bD1 bD2 bD3 bDG hlast
      have hZ_nn : 0 ≤ Z := by show 0 ≤ 6 * log β; linarith [abs_nonneg c₀]
      have hH_nn : 0 ≤ H := by positivity
      -- Transfer Banach norms of `fderiv coldCanChiBcf` and `fderiv coldCanPhiBcf` via `evalCLM`.
      have hχ_norm : ‖fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * H * q := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
        rw [Real.norm_eq_abs]
        obtain ⟨Dχ, _, hDχ, _, bDχ, _⟩ := hχφ_c x x.2
        simp only [zero_mul, add_zero] at bDχ
        let evx : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
        have hfd : HasFDerivAt (coldCanChiBcf hF ν c₀ Z)
            (fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p') p' :=
          ((hChi_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hp'_open)).hasFDerivAt
        have hd_line : HasDerivAt (fun t : ℝ => coldCanChiBcf hF ν c₀ Z (line t) x)
            ((fderiv ℝ (coldCanChiBcf hF ν c₀ Z) p' v) x) 0 :=
          evx.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_cold_line hfd)
        have hd_eq : HasDerivAt (fun t : ℝ => coldCanChiBcf hF ν c₀ Z (line t) x) Dχ 0 := by
          refine hDχ.congr_of_eventuallyEq ?_
          filter_upwards [hev_open] with t ht
          simpa [line, p'] using coldCanChiBcf_apply hF hν ht x
        rw [hd_line.unique hd_eq]; exact bDχ
      have hφ_norm : ‖fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p' v‖ ≤ 10 ^ 8 * H * (β * q) := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
        rw [Real.norm_eq_abs]
        obtain ⟨_, Dφ, _, hDφ, _, bDφ⟩ := hχφ_c x x.2
        simp only [zero_mul, add_zero] at bDφ
        let evx : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
        have hfd : HasFDerivAt (coldCanPhiBcf hF ν c₀ Z)
            (fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p') p' :=
          ((hPhi_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hp'_open)).hasFDerivAt
        have hd_line : HasDerivAt (fun t : ℝ => coldCanPhiBcf hF ν c₀ Z (line t) x)
            ((fderiv ℝ (coldCanPhiBcf hF ν c₀ Z) p' v) x) 0 :=
          evx.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_cold_line hfd)
        have hd_eq : HasDerivAt (fun t : ℝ => coldCanPhiBcf hF ν c₀ Z (line t) x) Dφ 0 := by
          refine hDφ.congr_of_eventuallyEq ?_
          filter_upwards [hev_open] with t ht
          simpa [line, p'] using coldCanPhiBcf_apply hF hν ht x
        rw [hd_line.unique hd_eq]; exact bDφ
      -- Transfer scalar Fréchet directional derivatives by `HasDerivAt.unique`.
      have hfd_eq : ∀ {G : ColdParam → ℝ} {D : ℝ},
          ContDiffOn ℝ 1 G (ColdShootOpen ν c₀ Z) →
          HasDerivAt (fun t => G (line t)) D 0 →
          fderiv ℝ G p' v = D := fun hG_cd hDG' =>
        (hasDerivAt_cold_line
          ((hG_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hp'_open)).hasFDerivAt).unique hDG'
      have eψ : fderiv ℝ (coldCanPsiEdge hF ν c₀ Z) p' v = Dψ :=
        hfd_eq hPsi_cd (by simpa [coldCanPsiEdge, line, p'] using hDψ)
      have eI : fderiv ℝ (coldCanIEdge hF ν c₀ Z) p' v = DI :=
        hfd_eq hI_cd (by simpa [coldCanIEdge, line, p'] using hDI)
      have e1 : fderiv ℝ (coldCanE1 hF ν c₀ Z) p' v = D1 :=
        hfd_eq hE1_cd (by simpa [coldCanE1, line, p'] using hD1)
      have e2 : fderiv ℝ (coldCanE2 hF ν c₀ Z) p' v = D2 :=
        hfd_eq hE2_cd (by simpa [coldCanE2, line, p'] using hD2)
      have e3 : fderiv ℝ (coldCanE3 hF ν c₀ Z) p' v = D3 :=
        hfd_eq hE3_cd (by simpa [coldCanE3, line, p'] using hD3)
      have eG : fderiv ℝ (coldCanGCold hF ν c₀ Z) p' v = DG :=
        hfd_eq hG_cd (by simpa [coldCanGCold, line, p'] using hDG)
      rw [eψ, eI, e1, e2, e3, eG]
      exact ⟨hχ_norm, hφ_norm, bDψ, bDI, bD1, bD2, bD3, bDG, hlast⟩
    have hA := hdir coldDirA
    have hZ := hdir coldDirZ
    have hT := hdir coldDirTheta
    have hB := hdir (coldDirDBeta β)
    have hH_A : a * Z * (|(1 : ℝ)| + |0|) + |0| + |0| / β = a * Z := by simp
    have hH_Z : a * Z * (|(0 : ℝ)| + |1|) + |0| + |0| / β = a * Z := by simp
    have hH_T : a * Z * (|(0 : ℝ)| + |0|) + |1| + |0| / β = 1 := by simp
    have hH_B : a * Z * (|(0 : ℝ)| + |0|) + |0| + |β| / β = 1 := by
      simp [abs_of_pos hβ0, div_self hβ0.ne']
    have haZ_ge1 : 1 ≤ a * Z := by
      have hZ_eq : Z = 6 * log β := rfl
      have : 1 ≤ Z := by linarith [abs_nonneg c₀]
      nlinarith
    have hlast_1 : 1 * (β * P * q) ≤ 1 / β ^ 3 := by
      have h0 : 0 ≤ β * P * q := by positivity
      calc 1 * (β * P * q) ≤ (a * Z) * (β * P * q) := mul_le_mul_of_nonneg_right haZ_ge1 h0
        _ ≤ 1 / β ^ 3 := hA.2.2.2.2.2.2.2.2
    have h108_div : (10 : ℝ) ^ 8 * (1 / β ^ 3) = 10 ^ 8 / β ^ 3 := by ring
    refine ⟨fun v Hp hv => ?_, ?_⟩
    · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [coldDirA, hH_A] at hA
        have hmul := mul_le_mul_of_nonneg_left hA.2.2.2.2.2.2.2.2 (by positivity : (0 : ℝ) ≤ 10 ^ 8)
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.2.2.2.1,
          by linarith only [hmul, h108_div, show 10 ^ 8 * (a * Z) * (β * P * q) = 10 ^ 8 * (a * Z * (β * P * q)) by ring]⟩
      · simp only [coldDirZ, hH_Z] at hZ
        have hmul := mul_le_mul_of_nonneg_left hZ.2.2.2.2.2.2.2.2 (by positivity : (0 : ℝ) ≤ 10 ^ 8)
        exact ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.2.2.2.1,
          by linarith only [hmul, h108_div, show 10 ^ 8 * (a * Z) * (β * P * q) = 10 ^ 8 * (a * Z * (β * P * q)) by ring]⟩
      · simp only [coldDirTheta, hH_T] at hT
        have hmul := mul_le_mul_of_nonneg_left hlast_1 (by positivity : (0 : ℝ) ≤ 10 ^ 8)
        exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.2.2.2.1,
          by linarith only [hmul, h108_div, show 10 ^ 8 * 1 * (β * P * q) = 10 ^ 8 * (1 * (β * P * q)) by ring]⟩
      · simp only [coldDirDBeta, hH_B] at hB
        have hmul := mul_le_mul_of_nonneg_left hlast_1 (by positivity : (0 : ℝ) ≤ 10 ^ 8)
        exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2.2.2.1,
          by linarith only [hmul, h108_div, show 10 ^ 8 * 1 * (β * P * q) = 10 ^ 8 * (1 * (β * P * q)) by ring]⟩
    · simp only [coldDirA, coldDirZ, coldDirTheta, coldDirDBeta, abs_one, abs_zero, zero_add,
        add_zero, mul_one, mul_zero, zero_div, abs_of_pos hβ0, div_self hβ0.ne'] at hA hZ hT hB
      exact ⟨hA.2.2.2.2.1, hZ.2.2.2.2.1, hA.2.2.2.2.2.1, hZ.2.2.2.2.2.1,
        hA.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, hT.2.2.2.2.1, hB.2.2.2.2.1,
        hT.2.2.2.2.2.1, hB.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.1⟩
  -- Transfer every `≤` bound from the sequence `z_n = c₀ + (1 - 1/(n+2)) * (z - c₀)` to `z`!
  let zn : ℕ → ℝ := fun n => c₀ + (1 - 1 / ((n : ℝ) + 2)) * (z - c₀)
  let pn : ℕ → ColdParam := fun n => (a, zn n, θ, β)
  have hzn_lt : ∀ n : ℕ, |zn n - c₀| < 1 := by
    intro n
    have hn : 0 < (n : ℝ) + 2 := by positivity
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hn]; linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      rw [sub_lt_self_iff]; positivity
    simp only [zn, add_sub_cancel_left, abs_mul, abs_of_pos h1]
    calc (1 - 1 / ((n : ℝ) + 2)) * |z - c₀| ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
          mul_le_mul_of_nonneg_left hz h1.le
      _ < 1 := by linarith
  have hpn_tend : Tendsto pn atTop (𝓝 p) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzn_tend : Tendsto zn atTop (𝓝 z) := by
      have h1 : Tendsto (fun n : ℕ => c₀ + (1 - 1 / ((n : ℝ) + 2)) * (z - c₀))
          atTop (𝓝 (c₀ + (1 - 0) * (z - c₀))) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds)
      have hz_eq : c₀ + (1 - (0 : ℝ)) * (z - c₀) = z := by ring
      rwa [hz_eq] at h1
    exact tendsto_const_nhds.prodMk_nhds (hzn_tend.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  have htransfer : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {G : ColdParam → Y} {v : ColdParam} {B : ℝ},
      ContDiffOn ℝ 1 G (ColdShootOpen ν c₀ Z) →
      (∀ n : ℕ, ‖fderiv ℝ G (pn n) v‖ ≤ B) →
      ‖fderiv ℝ G p v‖ ≤ B := by
    intro Y _ _ G v B hG_cd hBn
    have hcont_fd : ContinuousAt (fderiv ℝ G) p :=
      ((hG_cd.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr
        fun q hq => (fderivWithin_of_isOpen hopen hq).symm).continuousAt (hopen.mem_nhds hp_open)
    have hcont_n : ContinuousAt (fun q => ‖fderiv ℝ G q v‖) p :=
      continuous_norm.continuousAt.comp
        (((ContinuousLinearMap.apply ℝ Y v).continuous.continuousAt).comp hcont_fd)
    exact le_of_tendsto (hcont_n.tendsto.comp hpn_tend) (Eventually.of_forall hBn)
  have h100_le : 100 * (a * Z / P) ≤ 10 ^ 8 * (a * Z / P) := by
    have : 0 ≤ a * Z / P := by
      have hZ_eq : Z = 6 * log β := rfl
      have : 0 ≤ Z := by linarith [abs_nonneg c₀]
      positivity
    linarith
  have h100_eq : 100 * a * Z / P = 100 * (a * Z / P) := by ring
  have hE1_b : |coldCanE1 hF ν c₀ Z p| ≤ 100 * (a * Z / P) := by
    rw [← h100_eq]; exact hcan_edge.1
  have hE2_b : |coldCanE2 hF ν c₀ Z p| ≤ 100 * (a * Z / P) := by
    rw [← h100_eq]; exact hcan_edge.2.1
  have hE3_b : |coldCanE3 hF ν c₀ Z p| ≤ 100 * (a * Z / P) := by
    rw [← h100_eq]; exact hcan_edge.2.2.1
  refine ⟨h_inputs, ⟨hcan_sol, hcan_edge, hsmooth.1, hsmooth.2.1, hsmooth.2.2.1, hsmooth.2.2.2,
      hedge_ids⟩,
    ⟨hp_open, hopen, hU_cd, hU'_cd, hW_cd, hW'_cd, hChi_cd, hPhi_cd, hPsi_cd, hI_cd, hE1_cd,
      hE2_cd, hE3_cd, hG_cd⟩,
    ⟨fun v Hp hv => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨htransfer hChi_cd fun n => ((hbounds_int (zn n) (hzn_lt n)).1 v Hp hv).1,
      htransfer hPhi_cd fun n => ((hbounds_int (zn n) (hzn_lt n)).1 v Hp hv).2.1,
      by simpa [Real.norm_eq_abs] using
        htransfer hPsi_cd (v := v) fun n => by
          simpa [Real.norm_eq_abs] using ((hbounds_int (zn n) (hzn_lt n)).1 v Hp hv).2.2.1,
      by simpa [Real.norm_eq_abs] using
        htransfer hI_cd (v := v) fun n => by
          simpa [Real.norm_eq_abs] using ((hbounds_int (zn n) (hzn_lt n)).1 v Hp hv).2.2.2.1,
      by simpa [Real.norm_eq_abs] using
        htransfer hG_cd (v := v) fun n => by
          simpa [Real.norm_eq_abs] using ((hbounds_int (zn n) (hzn_lt n)).1 v Hp hv).2.2.2.2.1,
      ((hbounds_int (zn 0) (hzn_lt 0)).1 v Hp hv).2.2.2.2.2⟩
  · have hda : |fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirA| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE1_cd (v := coldDirA) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.1
    have hdz : |fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirZ| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE1_cd (v := coldDirZ) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.1
    linarith only [hE1_b, h100_le, hda, hdz]
  · have hda : |fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirA| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE2_cd (v := coldDirA) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.1
    have hdz : |fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirZ| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE2_cd (v := coldDirZ) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.1
    linarith only [hE2_b, h100_le, hda, hdz]
  · have hda : |fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirA| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE3_cd (v := coldDirA) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.1
    have hdz : |fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirZ| ≤ 10 ^ 8 * (a * Z / P) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE3_cd (v := coldDirZ) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.1
    linarith only [hE3_b, h100_le, hda, hdz]
  · have hdθ : |fderiv ℝ (coldCanE1 hF ν c₀ Z) p coldDirTheta| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE1_cd (v := coldDirTheta) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.1
    have hdβ : |fderiv ℝ (coldCanE1 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE1_cd (v := coldDirDBeta β) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.2.1
    linarith only [hdθ, hdβ]
  · have hdθ : |fderiv ℝ (coldCanE2 hF ν c₀ Z) p coldDirTheta| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE2_cd (v := coldDirTheta) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.2.2.1
    have hdβ : |fderiv ℝ (coldCanE2 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE2_cd (v := coldDirDBeta β) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.2.2.2.1
    linarith only [hdθ, hdβ]
  · have hdθ : |fderiv ℝ (coldCanE3 hF ν c₀ Z) p coldDirTheta| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE3_cd (v := coldDirTheta) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.2.2.2.2.1
    have hdβ : |fderiv ℝ (coldCanE3 hF ν c₀ Z) p (coldDirDBeta β)| ≤ 10 ^ 8 * (β * q) := by
      simpa [Real.norm_eq_abs] using
        htransfer hE3_cd (v := coldDirDBeta β) fun n => by
          simpa [Real.norm_eq_abs] using (hbounds_int (zn n) (hzn_lt n)).2.2.2.2.2.2.2.2.2.2.2.2
    linarith only [hdθ, hdβ]

end ThermoBlowup.ProfileC1

