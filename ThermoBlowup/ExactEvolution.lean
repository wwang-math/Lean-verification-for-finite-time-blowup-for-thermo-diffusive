/-
Copyright (c) 2026. All rights reserved.

# The localized equation in the Gaussian space

* `linOp_classical`: on pairs of classical Neumann functions the realized operator `𝓛_β` is the pointwise
  expression `linOpPtU`, `linOpPtV`;
* `prof_contDiff`, `cut_classical`, `aug_classical`: the fields `V = χ(λx)Z` and `U = V + bF_a` of the chart
  are classical Neumann functions, hence lie in the operator domain;
* **`aug_field_evolution`**: equation `(fimiv7:Uequation)`, `U_s = (𝓛_β + ε)U + 𝒢_U`, as an equation for
  curves in `X²_{β(s)}`.
-/
import ThermoBlowup.ExactField

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### The operator on classical functions -/

/-- The multipliers of a realization at positive points. -/
lemma prof_eval {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) {x : ℝ} (hx : 0 < x) :
    D.prof.E x = profEvalE ν β x ∧ D.prof.F x = profEvalE ν β x * Dyn.profF ν β x ∧
      D.prof.μ = refMu ν β := by
  have e1 : profE canonK canonK' β ν (mZero canonK canonK' β ν) x = profEvalE ν β x := by
    unfold profE profEvalE Dyn.profW
    rw [max_eq_left hx.le, abs_of_pos hx]
  refine ⟨by rw [D.hE_eq, e1], ?_, D.hμ_eq⟩
  rw [D.hF_eq]
  beta_reduce
  rw [e1, max_eq_left hx.le]
  unfold Dyn.profF
  rw [abs_of_pos hx]

lemma ClassicalNeumann.deriv_eq {u u₁ u₂ : ℝ → ℝ} (hu : ClassicalNeumann u u₁ u₂) {x : ℝ} (hx : 0 < x) :
    deriv u x = u₁ x ∧ deriv (deriv u) x = u₂ x := by
  refine ⟨(hu.deriv1 x hx).deriv, ?_⟩
  have h : deriv u =ᶠ[𝓝 x] u₁ := by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact (hu.deriv1 z hz).deriv
  rw [h.deriv_eq, (hu.deriv2 x hx).deriv]

/-- **The realized operator on classical Neumann functions** is the pointwise expression. -/
theorem linOp_classical {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂) :
    MemLp (fun x => ((linOpPtU ν β u v x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
    MemLp (fun x => ((linOpPtV ν β u v x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
    ∃ hm : toX2 (refA ν β) u v ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp ⟨toX2 (refA ν β) u v, hm⟩ = toX2 (refA ν β) (linOpPtU ν β u v) (linOpPtV ν β u v) := by
  have ha := D.ha
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) D.hν1
  have hU : MemLp (fun x => ((ν * u₂ x - refA ν β * x * u₁ x + D.prof.Vm.f x * u x +
      D.prof.Bm.f x * v x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_complex ((hu.memLpT ha D.prof.Vm.meas D.prof.Vm.bound ν).add
      (hv.memLpV ha D.prof.Bm.meas D.prof.Bm.bound))
  have hV : MemLp (fun x => ((v₂ x - refA ν β * x * v₁ x + (D.prof.Cm hν0).f x * u x +
      (D.prof.Rm hν0).f x * v x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
    have h1 := ((hv.memLpOU ha).add (hu.memLpV ha (D.prof.Cm hν0).meas (D.prof.Cm hν0).bound)).add
      (hv.memLpV ha (D.prof.Rm hν0).meas (D.prof.Rm hν0).bound)
    exact memLp_complex h1
  have key := coupledOp_classical ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0)
    hu hv hU hV
  have eU : ∀ᵐ x ∂(ouMeasure (refA ν β)), ((ν * u₂ x - refA ν β * x * u₁ x + D.prof.Vm.f x * u x +
      D.prof.Bm.f x * v x : ℝ) : ℂ) = ((linOpPtU ν β u v x : ℝ) : ℂ) :=
    (ae_pos_ouMeasure (refA ν β)).mono fun x hx => by
      obtain ⟨p1, p2, p3⟩ := prof_eval D hx
      obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq hu hx
      congr 1
      unfold linOpPtU
      rw [d1, d2]
      show ν * u₂ x - refA ν β * x * u₁ x + (D.prof.μ - D.prof.E x) * u x + -D.prof.F x * v x = _
      rw [p1, p2, p3]; ring
  have eV : ∀ᵐ x ∂(ouMeasure (refA ν β)), ((v₂ x - refA ν β * x * v₁ x + (D.prof.Cm hν0).f x * u x +
      (D.prof.Rm hν0).f x * v x : ℝ) : ℂ) = ((linOpPtV ν β u v x : ℝ) : ℂ) :=
    (ae_pos_ouMeasure (refA ν β)).mono fun x hx => by
      obtain ⟨p1, p2, p3⟩ := prof_eval D hx
      obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq hv hx
      congr 1
      unfold linOpPtV
      rw [d1, d2]
      show v₂ x - refA ν β * x * v₁ x + ν⁻¹ * D.prof.E x * u x + ν⁻¹ * D.prof.F x * v x = _
      rw [p1, p2]; ring
  have mU := (memLp_congr_ae eU).mp hU
  have mV := (memLp_congr_ae eV).mp hV
  have e1 : toX2 (refA ν β) u v = (hu.toH ha, hv.toH ha) :=
    Prod.ext (toLpOU_eq_toH ha hu fun x hx => rfl) (toLpOU_eq_toH ha hv fun x hx => rfl)
  have hm : toX2 (refA ν β) u v ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    rw [e1]; exact Submodule.mem_prod.mpr ⟨hu.mem_ouDomain ha, hv.mem_ouDomain ha⟩
  refine ⟨mU, mV, hm, ?_⟩
  have e2 : (⟨toX2 (refA ν β) u v, hm⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨(hu.toH ha, hv.toH ha), Submodule.mem_prod.mpr ⟨hu.mem_ouDomain ha, hv.mem_ouDomain ha⟩⟩ :=
    Subtype.ext e1
  rw [e2]
  refine (show D.linOp _ = _ from key).trans (Prod.ext ?_ ?_)
  · show hU.toLp _ = R10.toLpOU _ _
    rw [R10.toLpOU_eq_of_memLp mU]
    exact MemLp.toLp_congr hU mU eU
  · show hV.toLp _ = R10.toLpOU _ _
    rw [R10.toLpOU_eq_of_memLp mV]
    exact MemLp.toLp_congr hV mV eV

/-! ### Classical regularity of the fields of the chart -/

/-- Replacing a function by one with the same values on `[0, ∞)`. -/
lemma ClassicalNeumann.congr {φ ψ φ₁ φ₂ : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂)
    (he : ∀ x, 0 ≤ x → ψ x = φ x) : ClassicalNeumann ψ φ₁ φ₂ where
  deriv1 x hx := (h.deriv1 x hx).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact he z (le_of_lt hz))
  deriv2 := h.deriv2
  cont0 := h.cont0.congr fun x hx => he x hx
  cont1 := h.cont1
  cont2 := h.cont2
  neumann := h.neumann
  growth := by
    obtain ⟨C, k, hC⟩ := h.growth
    exact ⟨C, k, fun x hx => by rw [he x hx.le]; exact hC x hx⟩

/-- Linear combinations of classical Neumann functions. -/
lemma ClassicalNeumann.add_mul {φ φ₁ φ₂ ψ ψ₁ ψ₂ : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂)
    (h' : ClassicalNeumann ψ ψ₁ ψ₂) (c : ℝ) :
    ClassicalNeumann (fun x => φ x + c * ψ x) (fun x => φ₁ x + c * ψ₁ x) (fun x => φ₂ x + c * ψ₂ x) where
  deriv1 x hx := (h.deriv1 x hx).add ((h'.deriv1 x hx).const_mul c)
  deriv2 x hx := (h.deriv2 x hx).add ((h'.deriv2 x hx).const_mul c)
  cont0 := h.cont0.add (continuousOn_const.mul h'.cont0)
  cont1 := h.cont1.add (continuousOn_const.mul h'.cont1)
  cont2 := h.cont2.add (continuousOn_const.mul h'.cont2)
  neumann := by rw [h.neumann, h'.neumann, mul_zero, add_zero]
  growth := by
    obtain ⟨C, k, hC⟩ := h.growth
    obtain ⟨C', k', hC'⟩ := h'.growth
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 1 one_pos).1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hC0' : 0 ≤ C' := by
      have := (abs_nonneg _).trans (hC' 1 one_pos).1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    refine ⟨C + |c| * C', max k k', fun x hx => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + x := by linarith
    have p1 : C * (1 + x) ^ k ≤ C * (1 + x) ^ max k k' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC0
    have p2 : C' * (1 + x) ^ k' ≤ C' * (1 + x) ^ max k k' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC0'
    have key : ∀ {s t : ℝ}, |s| ≤ C * (1 + x) ^ k → |t| ≤ C' * (1 + x) ^ k' →
        |s + c * t| ≤ (C + |c| * C') * (1 + x) ^ max k k' := by
      intro s t hs ht
      calc |s + c * t| ≤ |s| + |c| * |t| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ C * (1 + x) ^ max k k' + |c| * (C' * (1 + x) ^ max k k') :=
            add_le_add (hs.trans p1) (mul_le_mul_of_nonneg_left (ht.trans p2) (abs_nonneg c))
        _ = _ := by ring
    obtain ⟨q1, q2, q3⟩ := hC x hx
    obtain ⟨r1, r2, r3⟩ := hC' x hx
    exact ⟨key q1 r1, key q2 r2, key q3 r3⟩

/-- An even `C²` function with bounded support is a classical Neumann function. -/
lemma classicalNeumann_of_even {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (heven : ∀ x, g (-x) = g x) {X₀ : ℝ}
    (h0 : ∀ x, X₀ < x → g x = 0) : ClassicalNeumann g (deriv g) (deriv (deriv g)) := by
  have hg1 : ContDiff ℝ 1 (deriv g) := by
    have h2 : ContDiff ℝ (1 + 1) g := by exact_mod_cast hg
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have c0 := hg.continuous
  have c1 := hg1.continuous
  have c2 := hg1.continuous_deriv le_rfl
  have z1 : ∀ x, X₀ < x → deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
    intro x hx
    have e1 : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hx] with z hz using h0 z hz
    have e2 : deriv g =ᶠ[𝓝 x] fun _ => 0 := by
      have := e1.deriv
      refine this.trans (Eventually.of_forall fun z => ?_)
      exact deriv_const z 0
    exact ⟨e2.self_of_nhds, by rw [e2.deriv_eq, deriv_const]⟩
  refine ⟨fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt,
    fun x _ => (hg1.differentiable one_ne_zero x).hasDerivAt, c0.continuousOn, c1.continuousOn,
    c2.continuousOn, ?_, ?_⟩
  · have h1 : HasDerivAt g (deriv g 0) 0 := (hg.differentiable (by norm_num) 0).hasDerivAt
    have h2 : HasDerivAt (fun x => g (-x)) (-deriv g 0) 0 := by
      have h3 : HasDerivAt g (deriv g 0) (-0) := by rw [neg_zero]; exact h1
      have := h3.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      exact this.congr_deriv (by ring)
    have h4 : (fun x => g (-x)) = g := funext heven
    rw [h4] at h2
    have := h1.unique h2
    linarith
  · have hK := isCompact_Icc (a := (0 : ℝ)) (b := max X₀ 0)
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn c0.continuousOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn c1.continuousOn
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn c2.continuousOn
    refine ⟨|A| + |B| + |C|, 0, fun x hx => ?_⟩
    rw [pow_zero, mul_one]
    rcases le_or_gt x X₀ with h | h
    · have hx' : x ∈ Icc 0 (max X₀ 0) := ⟨hx.le, h.trans (le_max_left _ _)⟩
      have q1 := (hA x hx').trans (le_abs_self A)
      have q2 := (hB x hx').trans (le_abs_self B)
      have q3 := (hC x hx').trans (le_abs_self C)
      rw [Real.norm_eq_abs] at q1 q2 q3
      exact ⟨by linarith [abs_nonneg B, abs_nonneg C], by linarith [abs_nonneg A, abs_nonneg C],
        by linarith [abs_nonneg A, abs_nonneg B]⟩
    · rw [h0 x h, (z1 x h).1, (z1 x h).2, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩

/-- The extended reference profile is `C²` on the line. -/
theorem prof_contDiff : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ContDiff ℝ 2 (Dyn.profF ν β) ∧ ContDiff ℝ 2 (Dyn.profW ν β) := by
  obtain ⟨β₁, h1⟩ := profile_derivs
  refine ⟨β₁, fun β hβ ν hν => ?_⟩
  have h := h1 β hβ ν hν
  have key : ∀ {g g' g'' : ℝ → ℝ}, (∀ z, HasDerivAt g (g' z) z) → (∀ z, HasDerivAt g' (g'' z) z) →
      Continuous g'' → ContDiff ℝ 2 g := by
    intro g g' g'' d1 d2 hc
    have e1 : deriv g = g' := funext fun z => (d1 z).deriv
    have e2 : deriv g' = g'' := funext fun z => (d2 z).deriv
    have k1 : ContDiff ℝ 1 g' := contDiff_one_iff_deriv.mpr
      ⟨fun z => (d2 z).differentiableAt, by rw [e2]; exact hc⟩
    have k2 : ContDiff ℝ (1 + 1) g := contDiff_succ_iff_deriv.mpr
      ⟨fun z => (d1 z).differentiableAt, by simp, by rw [e1]; exact k1⟩
    exact_mod_cast k2
  have cf : Continuous (Dyn.profF ν β) := continuous_iff_continuousAt.mpr fun z => (h z).1.continuousAt
  have cf' : Continuous (Dyn.profF' ν β) := continuous_iff_continuousAt.mpr fun z => (h z).2.1.continuousAt
  have cw : Continuous (Dyn.profW ν β) := continuous_iff_continuousAt.mpr fun z => (h z).2.2.1.continuousAt
  have cw' : Continuous (Dyn.profW' ν β) := continuous_iff_continuousAt.mpr fun z =>
    (h z).2.2.2.continuousAt
  refine ⟨key (fun z => (h z).1) (fun z => (h z).2.1) ?_, key (fun z => (h z).2.2.1)
    (fun z => (h z).2.2.2) ?_⟩
  · unfold SteadyProfile.f2
    exact (((continuous_const.mul continuous_id).mul cf').sub
      ((continuous_const.sub (Real.continuous_exp.comp cw)).mul cf)).div_const _
  · unfold SteadyProfile.w2
    exact (((continuous_const.mul continuous_id).mul cw').sub
      ((continuous_const.mul (Real.continuous_exp.comp cw)).mul cf)).add continuous_const

/-- The scaling column consists of classical Neumann functions. -/
theorem refFa_classical : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    (∃ u₁ u₂, ClassicalNeumann (refFaU ν β) u₁ u₂) ∧ ∃ v₁ v₂, ClassicalNeumann (refFaV ν β) v₁ v₂ := by
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨βS, fun β hβ ν hν => ?_⟩
  have hSt := hS β hβ ν hν
  refine ⟨⟨_, _, ClassicalNeumann.congr hSt.cnFaU fun x hx => ?_⟩, _, _,
    ClassicalNeumann.congr hSt.cnFaV fun x hx => ?_⟩
  · unfold refFaU Dyn.profF'; simp only [hx, ↓reduceIte]
  · unfold refFaV Dyn.profW'; simp only [hx, ↓reduceIte]

/-- **The cut field `V = χ(λx)Z` consists of classical Neumann functions** at every interior time. -/
theorem cut_classical : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
    ∀ {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s →
      ClassicalNeumann ((y.state s).cutVu ν ρ χ F) (deriv ((y.state s).cutVu ν ρ χ F))
        (deriv (deriv ((y.state s).cutVu ν ρ χ F))) ∧
      ClassicalNeumann ((y.state s).cutVv ν ρ χ T) (deriv ((y.state s).cutVv ν ρ χ T))
        (deriv (deriv ((y.state s).cutVv ν ρ χ T))) := by
  obtain ⟨β₁, h1⟩ := prof_contDiff
  refine ⟨β₁, fun ν hν R χ hχ ρ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ => ?_⟩
  obtain ⟨cf, cw⟩ := h1 (y.β s) hβ ν hν
  have hτ : y.τ s ∈ Ioo 0 τmax :=
    ⟨tau_pos hctx s ⟨hs.1, hs.2.le⟩, (hctx.τ_mem s (Ioo_subset_Icc_self hs)).2⟩
  have hτ' := Ioo_subset_Ico_self hτ
  have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have cl : ContDiff ℝ 2 (fun x : ℝ => (y.state s).lam ρ * x) := contDiff_const.mul contDiff_id
  have cF := (hctx.sol.contDiffSpace_F (y.τ s) hτ).comp cl
  have cT := (hctx.sol.contDiffSpace_T (y.τ s) hτ).comp cl
  have ef : ∀ x, Dyn.profF ν (y.β s) (-x) = Dyn.profF ν (y.β s) x := fun x => by
    unfold Dyn.profF; rw [abs_neg]
  have ew : ∀ x, Dyn.profW ν (y.β s) (-x) = Dyn.profW ν (y.β s) x := fun x => by
    unfold Dyn.profW; rw [abs_neg]
  have hfar : ∀ x, 2 * |R| / (y.state s).lam ρ < x → χ ((y.state s).lam ρ * x) = 0 := by
    intro x hx
    rw [div_lt_iff₀ hl0] at hx
    exact (cutoff_far hχ (by linarith)).1
  constructor
  · refine classicalNeumann_of_even (X₀ := 2 * |R| / (y.state s).lam ρ) ?_ (fun x => ?_) fun x hx => ?_
    · exact (cχ.comp cl).mul ((contDiff_const.mul cF).sub cf)
    · show χ ((y.state s).lam ρ * -x) * ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * -x) -
        Dyn.profF ν (y.β s) (-x)) = χ ((y.state s).lam ρ * x) * ((y.state s).q * ν *
          F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x)
      rw [mul_neg, hχ.2.1, hctx.even_F _ hτ', ef]
    · show χ ((y.state s).lam ρ * x) * _ = 0
      rw [hfar x hx, zero_mul]
  · refine classicalNeumann_of_even (X₀ := 2 * |R| / (y.state s).lam ρ) ?_ (fun x => ?_) fun x hx => ?_
    · exact (cχ.comp cl).mul (((contDiff_const.mul (cT.sub contDiff_const)).sub cw).add contDiff_const)
    · show χ ((y.state s).lam ρ * -x) * ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * -x) -
        (y.state s).Theta ρ) - Dyn.profW ν (y.β s) (-x) + (y.state s).Wh) =
          χ ((y.state s).lam ρ * x) * ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) -
            (y.state s).Theta ρ) - Dyn.profW ν (y.β s) x + (y.state s).Wh)
      rw [mul_neg, hχ.2.1, hctx.even_T _ hτ', ew]
    · show χ ((y.state s).lam ρ * x) * _ = 0
      rw [hfar x hx, zero_mul]

/-- **The augmented field `U = V + bF_a` consists of classical Neumann functions.** -/
theorem aug_classical : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
    ∀ {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s →
      (∃ u₁ u₂, ClassicalNeumann ((y.state s).augUu ν ρ χ F) u₁ u₂) ∧
        ∃ v₁ v₂, ClassicalNeumann ((y.state s).augUv ν ρ χ T) v₁ v₂ := by
  obtain ⟨β₁, h1⟩ := cut_classical
  obtain ⟨β₂, h2⟩ := refFa_classical
  refine ⟨max β₁ β₂, fun ν hν R χ hχ ρ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ => ?_⟩
  obtain ⟨c1, c2⟩ := h1 ν hν hχ hctx s hs ((le_max_left _ _).trans hβ)
  obtain ⟨⟨u₁, u₂, d1⟩, v₁, v₂, d2⟩ := h2 (y.β s) ((le_max_right _ _).trans hβ) ν hν
  exact ⟨⟨_, _, ClassicalNeumann.add_mul c1 d1 (y.state s).b⟩, _, _,
    ClassicalNeumann.add_mul c2 d2 (y.state s).b⟩

/-! ### The localized equation -/

/-- **Equation `(fimiv7:Uequation)` in the Gaussian space**: along the chart of the physical solution the
field `U = χ(λx)Z + bF_a`, read in `X²_{β(s)}`, lies in the domain of `𝓛_{β(s)}` and
`U_s = (𝓛_β + ε)U + 𝒢_U` with the pointwise source `𝒢_U = (sourceGUc_u, sourceGUc_v)`. -/
theorem aug_field_evolution {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ContinuousOn (deriv y.h) (Ioo s₀ s₁) →
      (∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)) →
      ∀ s ∈ Ioo s₀ s₁, ∀ D : ProfileCoupledData ν (y.β s) (refA ν (y.β s)),
        MemLp (fun x => ((sourceGUc_u ν ρ χ F T y s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
        MemLp (fun x => ((sourceGUc_v ν ρ χ F T y s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
        ∃ hm : toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) ∈
            (ouDomain D.ha).prod (ouDomain D.ha),
          HasDerivAt (fun t => toX2 (refA ν (y.β s)) ((y.state t).augUu ν ρ χ F)
              ((y.state t).augUv ν ρ χ T))
            (D.linOp ⟨_, hm⟩ + (((y.state s).eps ν ρ : ℝ) : ℂ) •
                toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) +
              toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s)) s := by
  obtain ⟨β₁, hβ₁, h1⟩ := aug_field_curve hν hρ
  obtain ⟨β₂, -, h2⟩ := cutresv6_identity_chart hρ
  obtain ⟨β₃, h3⟩ := aug_classical
  refine ⟨max β₁ (max β₂ β₃), lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx hdh H s hs D
  have B : ∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ β₂ < y.β t ∧ β₃ < y.β t := fun t ht => by
    have := (H t ht).1
    simp only [max_lt_iff] at this
    exact this
  have ha := D.ha
  obtain ⟨dU, -, mU, mV⟩ := h1 hχ hctx hdh (fun t ht => ⟨(B t ht).1, (H t ht).2⟩) s hs _ ha
  obtain ⟨⟨u₁, u₂, c1⟩, v₁, v₂, c2⟩ := h3 ν hν hχ hctx s hs (B s hs).2.2.le
  obtain ⟨m1, m2, hm, hL⟩ := linOp_classical D c1 c2
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have hpt := fun x => h2 ν hν cχ hctx s hs (B s hs).2.1.le (H s hs).2.1 (H s hs).2.2 x
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (y.state s).eps ν ρ := ⟨_, rfl⟩
  have n1 : MemLp (fun x => (((y.state s).augUu ν ρ χ F x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) :=
    memLp_complex (c1.memLp0 ha)
  have n2 : MemLp (fun x => (((y.state s).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) :=
    memLp_complex (c2.memLp0 ha)
  have k1 := memLp_add_mul ε m1 n1
  have k2 := memLp_add_mul ε m2 n2
  -- the source is the difference
  have g1 : MemLp (fun x => ((sourceGUc_u ν ρ χ F T y s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    refine (memLp_add_mul (-1) mU k1).ae_eq (ae_of_all _ fun x => ?_)
    congr 1
    rw [(hpt x).1.deriv, ← hε]; ring
  have g2 : MemLp (fun x => ((sourceGUc_v ν ρ χ F T y s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    refine (memLp_add_mul (-1) mV k2).ae_eq (ae_of_all _ fun x => ?_)
    congr 1
    rw [(hpt x).2.deriv, ← hε]; ring
  refine ⟨g1, g2, hm, dU.congr_deriv ?_⟩
  rw [hL, ← hε, ← toX2_add_smul ε m1 m2 n1 n2]
  have key := toX2_add_smul 1 k1 k2 g1 g2
  rw [Complex.ofReal_one, one_smul] at key
  rw [← key]
  congr 1
  · funext x; rw [(hpt x).1.deriv, ← hε]; ring
  · funext x; rw [(hpt x).2.deriv, ← hε]; ring

end ThermoBlowup.Exact
