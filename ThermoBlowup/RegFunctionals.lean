/-
Copyright (c) 2026. All rights reserved.

# Functionals on the fixed space for the normalizations of the columns

* `psi_star`: the rows of the five modes are real;
* `dom0EvU`, `dom0EvV`: point evaluations are bounded on the fixed domain `𝒟₀`;
* **`pinH_C1`**: the pin `ℓ_β`, as a functional on the fixed space `𝓗₀`, is `C¹` in `β`.
-/
import ThermoBlowup.RegWeight

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- **The rows are real**: `ψ_i(Ū) = conj ψ_i(U)`. -/
theorem psi_star {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (i : ModeIdx) (U : H2Space a) : S.psi i (star U) = conj (S.psi i U) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) D.hν1
  have r0 : ∀ x : ℝ, 0 ≤ x → _ := fun x hx => ouRep_phi S i (x := x) hx
  exact coupled_row_real D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0)
    (R := D.res) D.hres (S.hrad_pos i).le (S.hcirc i) (D.hres_diff.continuousOn.mono (S.hcirc i))
    (S.phi i) (S.psi i) (lam := S.eig i) (S.hphi_eig i) (phi_ne_zero S i)
    (star_of_real D.ha (S.phi i) (fun x hx => (r0 x hx).1) fun x hx => (r0 x hx).2)
    (by rw [dist_self]; exact S.hrad_pos i) (S.hpsi_riesz i) (by rw [S.hbiorth, ite_eq_left rfl]) U

/-- The class of a pair of real functions is fixed by the conjugation. -/
lemma star_toX2 {a : ℝ} {u v : ℝ → ℝ} : star (toX2 a u v) = toX2 a u v := by
  classical
  have key : ∀ g : ℝ → ℝ, star (R10.toLpOU a (fun x => (g x : ℂ))) = R10.toLpOU a (fun x => (g x : ℂ)) := by
    intro g
    by_cases h : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)
    · apply Lp.ext
      filter_upwards [R10.toLpOU_coeFn_of_memLp h,
        Lp.coeFn_star (R10.toLpOU a (fun x => (g x : ℂ)))] with x h1 h2
      rw [h2, Pi.star_apply, h1]; exact Complex.conj_ofReal _
    · have e : R10.toLpOU a (fun x => (g x : ℂ)) = 0 := by
        unfold R10.toLpOU; exact dite_eq_right h
      rw [e]
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (0 : Lp ℂ 2 (ouMeasure a)), Lp.coeFn_zero ℂ 2 (ouMeasure a)]
        with x h1 h2
      rw [h1, Pi.star_apply, h2]; exact star_zero ℂ
  exact Prod.ext (key u) (key v)

/-- The rows take real values on real functions. -/
lemma psi_toX2_real {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (i : ModeIdx) (u v : ℝ → ℝ) : S.psi i (toX2 a u v) = ((S.psi i (toX2 a u v)).re : ℂ) := by
  have h := psi_star S i (toX2 a u v)
  rw [star_toX2] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

/-! ### Point evaluations on the fixed domain -/

section Eval

variable {a₀ : ℝ}

/-- A point evaluation is bounded by the graph norm. -/
lemma norm_ouRep_le_graph (ha₀ : 0 < a₀) (u : ouDomain ha₀) {x : ℝ} (hx : 0 ≤ x) {N : ℝ}
    (h1 : ‖(u : Lp ℂ 2 (ouMeasure a₀))‖ ≤ N) (h2 : ‖ouGen ha₀ u‖ ≤ N) :
    ‖ouRep ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) x‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * N := by
  have hN : 0 ≤ N := (norm_nonneg _).trans h1
  have h3 := norm_ouRep_le ha₀ (mem_formDomain_of_ouDomain ha₀ u) hx
  have h4 := formNormSq_le_graph_sq ha₀ u
  have h5 : √(formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀))) ≤ 2 * N := by
    rw [Real.sqrt_le_left (by linarith)]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have he := (Real.exp_pos (a₀ * (x + 1) ^ 2 / 4)).le
  refine h3.trans ?_
  have h8 : 2 * √2 * (‖(u : Lp ℂ 2 (ouMeasure a₀))‖ + √(formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)))) ≤
      3 * (N + 2 * N) := by
    refine mul_le_mul (by linarith) (add_le_add h1 h5) (by positivity) (by norm_num)
  calc _ ≤ 3 * (N + 2 * N) * Real.exp (a₀ * (x + 1) ^ 2 / 4) := mul_le_mul_of_nonneg_right h8 he
    _ = 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * N := by ring

/-- Evaluation of the first component at `x ≥ 0` on `𝒟₀`. -/
noncomputable def dom0EvU (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) : dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRep ha₀ (dom0Incl ha₀ w).1 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.fst_add]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₁).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).1⟩
        have h2 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₂).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).1⟩
        exact ouRep_add_of_mem ha₀ h1 h2 (add_mem_formDomain ha₀ h1 h2) hx
      map_smul' := fun c w => by
        rw [RingHom.id_apply, map_smul, Prod.smul_fst]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
        exact ouRep_smul_of_mem ha₀ c h1 (smul_mem_formDomain ha₀ c h1) hx }
    (9 * Real.exp (a₀ * (x + 1) ^ 2 / 4)) fun w => by
      refine norm_ouRep_le_graph ha₀ ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩ hx
        ((norm_fst_le (dom0Incl ha₀ w)).trans (norm_dom0Incl_le ha₀ w)) ?_
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩ =
          (dom0Gen ha₀ w).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ w)).symm
      rw [hg]
      exact (norm_fst_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)

/-- Evaluation of the second component at `x ≥ 0` on `𝒟₀`. -/
noncomputable def dom0EvV (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) : dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRep ha₀ (dom0Incl ha₀ w).2 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.snd_add]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₁).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).2⟩
        have h2 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₂).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).2⟩
        exact ouRep_add_of_mem ha₀ h1 h2 (add_mem_formDomain ha₀ h1 h2) hx
      map_smul' := fun c w => by
        rw [RingHom.id_apply, map_smul, Prod.smul_snd]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
        exact ouRep_smul_of_mem ha₀ c h1 (smul_mem_formDomain ha₀ c h1) hx }
    (9 * Real.exp (a₀ * (x + 1) ^ 2 / 4)) fun w => by
      refine norm_ouRep_le_graph ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩ hx
        ((norm_snd_le (dom0Incl ha₀ w)).trans (norm_dom0Incl_le ha₀ w)) ?_
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩ =
          (dom0Gen ha₀ w).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ w)).symm
      rw [hg]
      exact (norm_snd_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)

lemma dom0EvU_apply (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    dom0EvU ha₀ hx w = ouRep ha₀ (dom0Incl ha₀ w).1 x := rfl

lemma dom0EvV_apply (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    dom0EvV ha₀ hx w = ouRep ha₀ (dom0Incl ha₀ w).2 x := rfl

end Eval

/-! ### The pin on the fixed space -/

section PinH

open Classical in
/-- The pin `ℓ_β` as a functional on the Gaussian space with parameter `a`. -/
noncomputable def pinH (ω : ℝ → ℝ) (ν β a : ℝ) : H2Space a →L[ℂ] ℂ :=
  if h : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 then
    R10.pinCLM a ω (Dyn.refP ν β) (Dyn.profW' ν β) h.1 h.2.1 h.2.2
  else 0

/-- Real scalars act on the Gaussian spaces as complex ones. -/
lemma real_smul_hspace {a : ℝ} (r : ℝ) (w : HSpace a) : r • w = (r : ℂ) • w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r w, Lp.coeFn_smul (r : ℂ) w] with x h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- `w ↦ ⟨w, ·_v⟩` as a bounded real-linear map into the dual of `X²`. -/
noncomputable def sndDual (a : ℝ) : HSpace a →L[ℝ] (H2Space a →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => (innerSL ℂ w).comp (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a))
      map_add' := fun w w' => by
        apply ContinuousLinearMap.ext
        intro U
        show inner ℂ (w + w') U.2 = inner ℂ w U.2 + inner ℂ w' U.2
        exact inner_add_left _ _ _
      map_smul' := fun r w => by
        apply ContinuousLinearMap.ext
        intro U
        show inner ℂ (r • w) U.2 = (r : ℝ) • inner ℂ w U.2
        rw [real_smul_hspace, inner_smul_left, Complex.conj_ofReal, Complex.real_smul] } 1 fun w => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun U => ?_
      show ‖inner ℂ w U.2‖ ≤ ‖w‖ * ‖U‖
      exact (norm_inner_le_norm w U.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le U) (norm_nonneg w))

set_option maxHeartbeats 800000 in
/-- The density `ω(c₀ + p(x − 1))/m(x)` of the pin is `C¹` in `L²(m)`. -/
lemma pinDensity_C1 {ω : ℝ → ℝ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {a : ℝ} (ha : 0 < a) {p₀ : ℝ} (hp₀ : 10 ≤ p₀) :
    ContDiffAt ℝ 1 (fun p => R10.toLpOU a (R10.pinWeight a ω p)) p₀ := by
  have c0 := hω.continuous
  have c1 : Continuous (deriv ω) := hω.continuous_deriv (by simp)
  have hω's : ∀ η, 1 < |η| → deriv ω η = 0 := by
    intro η hη
    have h1 : ω =ᶠ[𝓝 η] fun _ => 0 := by
      have h2 : ContinuousAt (fun t : ℝ => |t|) η := continuous_abs.continuousAt
      filter_upwards [h2.eventually (lt_mem_nhds hη)] with t ht
      exact hωs t (le_of_lt ht)
    rw [h1.deriv_eq, deriv_const]
  have hω's' : ∀ η, 1 ≤ |η| → deriv ω η = 0 := by
    intro η hη
    rcases hη.eq_or_lt with h1 | h1
    · -- a boundary point is a limit of exterior points
      have hη0 : η ≠ 0 := by rintro rfl; rw [abs_zero] at h1; exact one_ne_zero h1
      have h2 : Tendsto (fun t : ℝ => deriv ω ((1 + t) * η)) (𝓝[>] 0) (𝓝 (deriv ω ((1 + 0) * η))) :=
        ((c1.comp (by fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun t : ℝ => deriv ω ((1 + t) * η)) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : (0 : ℝ) < t := ht
        refine (hω's _ ?_).symm
        rw [abs_mul, abs_of_pos (by linarith), ← h1]; linarith
      have := tendsto_nhds_unique h2 h3
      rwa [add_zero, one_mul] at this
    · exact hω's η h1
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn c0.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn c1.continuousOn
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0 ⟨by norm_num, by norm_num⟩)
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 ⟨by norm_num, by norm_num⟩)
  -- the density vanishes outside `[1/2, 2]`
  have hloc : ∀ p ∈ ball p₀ 1, ∀ x, 0 < x → |innerC0 + p * (x - 1)| < 1 → |x - 1| ≤ 1 ∧ x ≤ 2 := by
    intro p hp x _ hx
    rw [mem_ball, Real.dist_eq] at hp
    have hp5 : 5 ≤ p := by have := (abs_lt.mp hp).1; linarith
    have hC0 := innerC0_bounds
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have h3 : x - 1 ≤ 1 := by
      by_contra h4
      push Not at h4
      have := mul_lt_mul_of_pos_left h4 (by linarith : 0 < p)
      linarith [hC0.1, hC0.2]
    have h5 : -1 ≤ x - 1 := by
      by_contra h4
      push Not at h4
      have := mul_lt_mul_of_pos_left h4 (by linarith : 0 < p)
      linarith [hC0.1, hC0.2]
    exact ⟨abs_le.mpr ⟨h5, h3⟩, by linarith⟩
  have hexp : ∀ x : ℝ, 0 < x → x ≤ 2 → (ouW a x)⁻¹ ≤ Real.exp (2 * a) := by
    intro x hx hx2
    unfold ouW
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have : x ^ 2 ≤ 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  have hE : 0 ≤ (B₀ + B₁) * Real.exp (2 * a) := by positivity
  have cd0 : ∀ p : ℝ, Continuous (fun x => ω (innerC0 + p * (x - 1)) / ouW a x) := fun p =>
    (c0.comp (by fun_prop)).div (continuous_ouW a) fun x => (ouW_pos a x).ne'
  have cd1 : ∀ p : ℝ, Continuous (fun x => deriv ω (innerC0 + p * (x - 1)) * (x - 1) / ouW a x) :=
    fun p => ((c1.comp (by fun_prop)).mul (by fun_prop)).div (continuous_ouW a) fun x =>
      (ouW_pos a x).ne'
  have key := toLpOU_C1 ha (k := 0) (f := fun p x => ω (innerC0 + p * (x - 1)) / ouW a x)
    (fd := fun p x => deriv ω (innerC0 + p * (x - 1)) * (x - 1) / ouW a x) (β₀ := p₀) (δ := 1)
    (A := (B₀ + B₁) * Real.exp (2 * a)) (fun p _ => ?_) (fun p _ => ?_) (fun p hp x hx => ?_)
    (fun p hp x hx => ?_) (fun p _ x _ => ?_) (fun p _ x _ => ?_)
  · have hnb : ball p₀ 1 ∈ 𝓝 p₀ := ball_mem_nhds _ one_pos
    exact contDiffAt_one_of_eventually (eventually_of_mem hnb fun p hp => (key p hp).1)
      (eventually_of_mem hnb fun p hp => (key p hp).2)
  · exact (cd0 p).continuousOn
  · exact (cd1 p).continuousOn
  · rw [pow_zero, mul_one]
    by_cases h1 : |innerC0 + p * (x - 1)| < 1
    · obtain ⟨-, h2⟩ := hloc p hp x hx h1
      have h3 := hB₀ _ ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
      rw [Real.norm_eq_abs] at h3
      rw [abs_div, abs_of_pos (ouW_pos a x), div_eq_mul_inv]
      exact mul_le_mul (by linarith) (hexp x hx h2) (inv_nonneg.mpr (ouW_pos a x).le) (by linarith)
    · rw [hωs _ (not_lt.mp h1), zero_div, abs_zero]; exact hE
  · rw [pow_zero, mul_one]
    by_cases h1 : |innerC0 + p * (x - 1)| < 1
    · obtain ⟨h4, h2⟩ := hloc p hp x hx h1
      have h3 := hB₁ _ ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
      rw [Real.norm_eq_abs] at h3
      rw [abs_div, abs_of_pos (ouW_pos a x), div_eq_mul_inv, abs_mul]
      refine mul_le_mul ?_ (hexp x hx h2) (inv_nonneg.mpr (ouW_pos a x).le) (by linarith)
      calc _ ≤ B₁ * 1 := mul_le_mul h3 h4 (abs_nonneg _) hB₁0
        _ ≤ B₀ + B₁ := by linarith
    · rw [hω's' _ (not_lt.mp h1), zero_mul, zero_div, abs_zero]; exact hE
  · have h1 : HasDerivAt ω (deriv ω (innerC0 + p * (x - 1))) (innerC0 + p * (x - 1)) :=
      (hω.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun q : ℝ => innerC0 + q * (x - 1)) (x - 1) p := by
      simpa using ((hasDerivAt_id p).mul_const (x - 1)).const_add innerC0
    exact (h1.comp p h2).div_const _
  · have h1 : Continuous (fun t : ℝ => deriv ω (innerC0 + t * (x - 1))) := c1.comp (by fun_prop)
    exact ((h1.mul continuous_const).div_const _).continuousAt

/-- **The pin is `C¹` as a functional on the fixed space**, for every Gaussian weight. -/
theorem pinH_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ β₁ : ℝ, ∀ β₀, β₁ < β₀ → 0 < Dyn.refP ν β₀ ∧
      ∀ a : ℝ, 0 < a → ContDiffAt ℝ 1 (fun β => pinH ω ν β a) β₀ := by
  obtain ⟨β₁, L, -, h1, h2, -⟩ := pin_family_C1 hν hω
  obtain ⟨β₂, ⟨-, -, hP⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max β₁ (max β₂ β₃), fun β₀ hβ₀ => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨b1, b2, b3⟩ := hβ₀
  have hP10 : 10 ≤ Dyn.refP ν β₀ := le_trans (by norm_num) (h3 β₀ b3.le ν hν).hPb
  refine ⟨by linarith, fun a ha => ?_⟩
  have hPc : ContDiffAt ℝ 1 (Dyn.refP ν) β₀ := hP.contDiffAt (Ici_mem_nhds b2)
  have hden : ContDiffAt ℝ 1 (fun β => R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β)) β₀ :=
    h2.contDiffAt (Ioi_mem_nhds b1)
  have hdens : ContDiffAt ℝ 1 (fun β => R10.toLpOU a (R10.pinWeight a ω (Dyn.refP ν β))) β₀ :=
    (pinDensity_C1 hω.1 hω.2.1 ha hP10).comp β₀ hPc
  have h4 : ContDiffAt ℝ 1 (fun β => sndDual a (R10.toLpOU a (R10.pinWeight a ω (Dyn.refP ν β)))) β₀ :=
    (sndDual a).contDiff.contDiffAt.comp β₀ hdens
  have h5 : ContDiffAt ℝ 1 (fun β => ((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
      (∫ η, ω η * deriv innerTheta η)⁻¹) •
      sndDual a (R10.toLpOU a (R10.pinWeight a ω (Dyn.refP ν β)))) β₀ :=
    ((hden.inv (h1 β₀ b1).2.1).mul contDiffAt_const).smul h4
  refine h5.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ β in 𝓝 β₀, 0 < Dyn.refP ν β := hPc.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev] with β hβ
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 :=
    ⟨hβ, hω.1.continuous, hω.2.1⟩
  unfold pinH
  rw [dite_eq_left hcond]
  apply ContinuousLinearMap.ext
  intro U
  have e1 : R10.toLpOU a (R10.pinWeight a ω (Dyn.refP ν β)) =
      (R10.memLp_pinWeight a hcond.1 hcond.2.1 hcond.2.2).toLp (R10.pinWeight a ω (Dyn.refP ν β)) :=
    R10.toLpOU_eq_of_memLp _
  rw [e1]
  show (((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ : ℝ) : ℂ) *
    ((((∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) * inner ℂ _ U.2) =
    ((R10.pinNormDenom ω (Dyn.refP ν β) (Dyn.profW' ν β))⁻¹ *
      (∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) • inner ℂ _ U.2
  rw [Complex.real_smul]; push_cast; ring

end PinH

end ThermoBlowup.Reg
