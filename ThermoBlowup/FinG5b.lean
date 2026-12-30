/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 5b): G3 Auxiliary Bounds for `rc9:initialstate`

Proves three self-contained auxiliary estimates needed to discharge `Need.InitialStateInputs` (2)
for `Φ : FinalData ν wPin` (`PF := Φ.PF`), with zero Track S imports and zero `KernelWindow`
restrictions:

1. **`sigmaDotFn_bound_final`**: unconditional operator bound
   `|sigmaDotFn Φ.PF β u v| ≤ (N(a) / P) * x2Norm a u v` for all `MemLp ... 2 (ouMeasure a)`,
   proved directly from `Canon5.pinmodesv4_sigma_canon` + `Canon5.canon_pinmodes_bundle` +
   `RegProjections.local_projections` + right-derivative comparison on `Ici β`.
2. **`y0FnNorm_of_IsNegligible'_final`**: elementary energy/Sobolev bound
   `y0FnNorm a P C.M (profEvalE ν β) ρu ρv ≤ N(a) * P ^ (-6)` for any `IsNegligible' Φ.PF C β ρu ρv`,
   using `rieszP_mem_T`, `re_inner_ouGen`, and `conjRep_pow_four_le_form`.
3. **`sigmaFn_faDot_bound_final`**: `|S.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤ N(a)`,
   combining `ExactFrameDrift.FaDot_norm_family` with `FinG1.central_bounds_final`.
-/
import ThermoBlowup.FinG1
import ThermoBlowup.FinG5a
import ThermoBlowup.FinStmt2
import ThermoBlowup.Canon5
import ThermoBlowup.ExactFrameDrift
import ThermoBlowup.DynV2

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff Classical InnerProductSpace

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.Final.K ThermoBlowup.Dyn.Final.M
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal ThermoBlowup.HalfDisc ThermoBlowup.Wave2

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-! ### Shared Small Helpers -/

/-- If `U.2 ∈ formDomain ha` has real-valued `ouRep` on `[0, ∞)`, then `(R10.pinX ... U).im = 0`. -/
private lemma pinX_im_zero_of_real {a P : ℝ} (ha : 0 < a) (hP : 0 < P)
    {w w' : ℝ → ℝ} (hw : Continuous w) (hws : ∀ η, 1 ≤ |η| → w η = 0)
    {U : H2Space a} (hU2 : U.2 ∈ formDomain ha)
    (hreal : ∀ x ≥ 0, (ouRep ha U.2 x).im = 0) :
    (R10.pinX ha w P w' U).im = 0 := by
  rw [R10.pinX_eq_pinCLM hP hw hws hU2]
  unfold R10.pinCLM R10.pinRawCLM
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  change ((((R10.pinNormDenom w P w')⁻¹ : ℝ) : ℂ) *
    ((((∫ η, w η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) *
      inner ℂ ((R10.memLp_pinWeight a hP hw hws).toLp (R10.pinWeight a w P)) U.2)).im = 0
  have him_inner : (inner ℂ ((R10.memLp_pinWeight a hP hw hws).toLp (R10.pinWeight a w P)) U.2).im = 0 := by
    rw [L2.inner_def, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (L2.integrable_inner (𝕜 := ℂ) _ _)]
    have hae : (fun x => Complex.imCLM (inner ℂ
        (((R10.memLp_pinWeight a hP hw hws).toLp (R10.pinWeight a w P) : Lp ℂ 2 (ouMeasure a)) x)
        ((U.2 : Lp ℂ 2 (ouMeasure a)) x))) =ᵐ[ouMeasure a] fun _ => (0 : ℝ) := by
      have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
        rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _; exact hx
      filter_upwards [(R10.memLp_pinWeight a hP hw hws).coeFn_toLp, (ouRep_spec ha hU2).2.1, hae_pos]
        with x h1 h2 hx
      rw [Complex.imCLM_apply, h1, h2, RCLike.inner_apply']
      unfold R10.pinWeight
      simp only [Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hreal x hx.le, mul_zero, zero_mul, add_zero]
    rw [integral_congr_ae hae, integral_zero]
  simp [Complex.mul_im, him_inner]

/-- `R10.pinX ... (S.phi i) = (S.pinCoeff i : ℂ)` for every `i : ModeIdx`. -/
lemma pinX_phi_eq_ofReal {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a) = (S.pinCoeff i : ℂ) := by
  have hU2 : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  have him := pinX_im_zero_of_real D.ha S.hP_pos (w' := profW' ν β) S.hwPin.1.continuous S.hwPin.2.1 hU2
    (fun x hx => (S.hphi_real i x hx).2)
  exact Complex.ext rfl (by simp [him])

/-- `‖R10.toLpOU a (fun x => (u x : ℂ))‖ ≤ xNorm a u` whenever `u` is `MemLp`. -/
lemma norm_toLpOU_le_xNorm {a : ℝ} {u : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ≤ xNorm a u := by
  have hsq : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, u x ^ 2 * gw a x := by
    have hre : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 =
        (inner ℂ (R10.toLpOU a (fun x => (u x : ℂ))) (R10.toLpOU a (fun x => (u x : ℂ)))).re := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hre, L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner (𝕜 := ℂ) _ _),
      integral_ouMeasure]
    refine integral_congr_ae ?_
    filter_upwards [ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hu)] with x hx
    rw [Complex.reCLM_apply, hx, RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, smul_eq_mul, sq, mul_comm]
    unfold ouW gw; ring_nf
  unfold xNorm
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Monotonicity of `MemLp ... 2 (ouMeasure a)` in `a`: if `a ≤ b`, then `ouMeasure b ≤ ouMeasure a`. -/
private lemma memLp_ouMeasure_of_le {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a)) : MemLp f 2 (ouMeasure b) := by
  have hle_m : ouMeasure b ≤ ouMeasure a := by
    unfold ouMeasure
    refine MeasureTheory.withDensity_mono ?_
    filter_upwards with x
    apply ENNReal.ofReal_le_ofReal
    unfold ouW
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  exact hf.mono_measure hle_m

/-! ### Section 1: Unconditional `sigmaDotFn` Operator Bound via `Canon.sigmaDom` -/

section SigmaDotBound

/-- Helper: if `Ψ` is an eigenrow of `L_t` with eigenvalue `lam`, `R_t z` is the right inverse of
`z - L_t` on `sphere c r`, `col` is a `lam`-eigenvector fixed by `rieszDom c r t` with `Ψ col = 1`,
and `finrank (range (dom0Incl ∘ rieszDom c r t)) = 1`, then `dom0Incl (rieszDom c r t g) = Ψ g • dom0Incl col`. -/
private lemma rieszDom_eq_smul_col {ν β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha₀ : 0 < Canon.a canonK canonK' ν β₀}
    {c : ℂ} {r : ℝ} (hr : 0 < r) {lam : ℂ}
    (hint : CircleIntegrable (fun z => Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z) c r)
    (hR : ∀ z ∈ sphere c r,
      ∀ g : H2Space (Canon.a canonK canonK' ν β₀),
        z • dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) -
          Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t
            (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) = g)
    (hfr : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t)) :
        H2Space (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2Space (Canon.a canonK canonK' ν β₀))) = 1)
    (hfix : ∀ w : dom0Submodule ha₀,
      Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w = lam • dom0Incl ha₀ w →
      Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t (dom0Incl ha₀ w) = w)
    (Ψ : H2Space (Canon.a canonK canonK' ν β₀) →L[ℂ] ℂ)
    (hΨ_eig : ∀ W : dom0Submodule ha₀,
      Ψ (Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t W) = lam * Ψ (dom0Incl ha₀ W))
    (col : dom0Submodule ha₀)
    (hcol_eig : Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t col = lam • dom0Incl ha₀ col)
    (hΨ_col : Ψ (dom0Incl ha₀ col) = 1)
    (g : H2Space (Canon.a canonK canonK' ν β₀)) :
    dom0Incl ha₀ (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t g) =
      Ψ g • dom0Incl ha₀ col := by
  have hΨ_formula : ∀ u : H2Space (Canon.a canonK canonK' ν β₀),
      Ψ (dom0Incl ha₀ (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t u)) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(c, r), (z - lam)⁻¹) * Ψ u := by
    intro u
    let L0 : (H2Space (Canon.a canonK canonK' ν β₀) →L[ℂ] dom0Submodule ha₀) →L[ℂ] ℂ :=
      (Ψ.comp (dom0Incl ha₀)).comp (ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) u)
    have hval : Ψ (dom0Incl ha₀ (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t u)) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(c, r), Ψ (dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z u)) := by
      change L0 ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z) = _
      rw [map_smul, smul_eq_mul, ← clm_circleIntegral L0 hint]
      rfl
    have hpt : ∀ z ∈ sphere c r,
        Ψ (dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z u)) =
          (z - lam)⁻¹ * Ψ u := by
      intro z hz
      have hne : z - lam ≠ 0 := by
        intro h0
        have hcol1 := congrArg Ψ (hR z hz (dom0Incl ha₀ col))
        rw [map_sub, map_smul, smul_eq_mul, hΨ_eig, hΨ_col] at hcol1
        have hcol2 : (z - lam) * Ψ (dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z (dom0Incl ha₀ col))) = 1 := by
          linear_combination hcol1
        rw [h0, zero_mul] at hcol2
        exact zero_ne_one hcol2
      have h1 := congrArg Ψ (hR z hz u)
      rw [map_sub, map_smul, smul_eq_mul, hΨ_eig] at h1
      have h2 : (z - lam) * Ψ (dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z u)) = Ψ u := by
        linear_combination h1
      have h3 := congr_arg ((z - lam)⁻¹ * ·) h2
      simpa [← mul_assoc, inv_mul_cancel₀ hne] using h3
    rw [hval, circleIntegral.integral_congr hr.le hpt]
    have hpull : ∮ z in C(c, r), (z - lam)⁻¹ * Ψ u = (∮ z in C(c, r), (z - lam)⁻¹) * Ψ u := by
      simpa [smul_eq_mul, mul_comm] using
        circleIntegral.integral_smul_const (a := Ψ u) (f := fun z => (z - lam)⁻¹) (c := c) (R := r)
    rw [hpull]; ring
  have hlam_ball : lam ∈ ball c r := by
    by_contra hnot
    have hdist_ge : r ≤ dist lam c := not_lt.mp (by simpa [Metric.mem_ball] using hnot)
    have hne_sph : dist lam c ≠ r := by
      intro heq
      have hz : lam ∈ sphere c r := mem_sphere.mpr heq
      have hcol1 := congrArg Ψ (hR lam hz (dom0Incl ha₀ col))
      rw [map_sub, map_smul, smul_eq_mul, hΨ_eig, hΨ_col, sub_self] at hcol1
      exact zero_ne_one hcol1
    have hgt : r < dist lam c := lt_of_le_of_ne hdist_ge hne_sph.symm
    have hf := hΨ_formula (dom0Incl ha₀ col)
    rw [hfix col hcol_eig, hΨ_col, circleIntegral_sub_inv_out hr.le hgt,
      mul_zero, zero_mul] at hf
    exact one_ne_zero hf
  have hΨ_g : Ψ (dom0Incl ha₀ (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t g)) = Ψ g := by
    rw [hΨ_formula g, circleIntegral_sub_inv_in (mem_ball.mp hlam_ball),
      inv_mul_cancel₀ two_pi_I_ne, one_mul]
  let Q : H2Space (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2Space (Canon.a canonK canonK' ν β₀) :=
    ((dom0Incl ha₀).comp (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t) :
      H2Space (Canon.a canonK canonK' ν β₀) →L[ℂ] H2Space (Canon.a canonK canonK' ν β₀))
  have hcol_ne : dom0Incl ha₀ col ≠ 0 := by
    intro h0; rw [h0, map_zero] at hΨ_col; exact zero_ne_one hΨ_col
  have hcol_mem : dom0Incl ha₀ col ∈ LinearMap.range Q := by
    refine ⟨dom0Incl ha₀ col, ?_⟩
    change dom0Incl ha₀ (Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t (dom0Incl ha₀ col)) = _
    rw [hfix col hcol_eig]
  have hspan_le : Submodule.span ℂ {dom0Incl ha₀ col} ≤ LinearMap.range Q :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr hcol_mem
  have hfr_span : Module.finrank ℂ (Submodule.span ℂ {dom0Incl ha₀ col}) = 1 :=
    finrank_span_singleton hcol_ne
  have hfrQ : Module.finrank ℂ (LinearMap.range Q) = 1 := hfr
  have hfd : FiniteDimensional ℂ (LinearMap.range Q) :=
    FiniteDimensional.of_finrank_pos (by rw [hfrQ]; exact one_pos)
  have hspan_eq : Submodule.span ℂ {dom0Incl ha₀ col} = LinearMap.range Q :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfr_span, hfrQ])
  have hg_mem : Q g ∈ Submodule.span ℂ {dom0Incl ha₀ col} := by
    rw [hspan_eq]; exact LinearMap.mem_range_self Q g
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hg_mem
  have hα_eq : α = Ψ g := by
    have h1 := hΨ_g
    change Ψ (Q g) = Ψ g at h1
    rw [← hα, map_smul, hΨ_col, smul_eq_mul, mul_one] at h1
    exact h1
  rw [← hα_eq]
  exact hα.symm

/-- `Canon.pinDom ... t U₀ = R10.pinX hat wPin P_t (profW' ν t) Ut` whenever `SameFn U₀ Ut`,
`U₀.2 ∈ formDomain ha₀`, `Ut.2 ∈ formDomain hat`, and `1 + |innerC0| < refP ν t`. -/
private lemma pinDom_eq_pinX_of_sameFn {ν β₀ t : ℝ} {wPin : ℝ → ℝ}
    (hwPin : IsPinWeight wPin)
    {ha₀ : 0 < refA ν β₀} {hat : 0 < refA ν t}
    (hPt_big : 1 + |innerC0| < refP ν t)
    {U₀ : H2Space (refA ν β₀)} {Ut : H2Space (refA ν t)}
    (hU₀2 : U₀.2 ∈ formDomain ha₀) (hUt2 : Ut.2 ∈ formDomain hat)
    (hsame : SameFn U₀ Ut) :
    Canon.pinDom canonK canonK' wPin ν β₀ t U₀ =
      R10.pinX hat wPin (refP ν t) (profW' ν t) Ut := by
  have hPt : 0 < refP ν t := by linarith [abs_nonneg innerC0]
  have hden_eq : R10.pinNormDenom wPin (refP ν t) (asmW' canonK canonK' t ν (mZero canonK canonK' t ν)) =
      R10.pinNormDenom wPin (refP ν t) (profW' ν t) := by
    unfold R10.pinNormDenom pinRaw
    apply congr_arg ((∫ η, wPin η * deriv innerTheta η)⁻¹ * ·)
    refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    unfold profW'; simp only [hx0, ↓reduceIte]
  have hraw_eq : R10.pinRawCLM (refA ν β₀) wPin (refP ν t) hPt hwPin.1.continuous hwPin.2.1 U₀ =
      R10.pinRawCLM (refA ν t) wPin (refP ν t) hPt hwPin.1.continuous hwPin.2.1 Ut := by
    rw [← R10.pinRawX_eq_pinRawCLM hPt hwPin.1.continuous hwPin.2.1 hU₀2,
      ← R10.pinRawX_eq_pinRawCLM hPt hwPin.1.continuous hwPin.2.1 hUt2]
    unfold R10.pinRawX R10.pinRawC
    apply congr_arg ((((∫ η, wPin η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) * ·)
    have hae_rep : (ouRep ha₀ U₀.2) =ᵐ[volume.restrict (Ioi 0)] (ouRep hat Ut.2) := by
      have h1 := ouMeasure_ac (refA ν β₀) (ouRep_spec ha₀ hU₀2).2.1
      have h2 := ouMeasure_ac (refA ν t) (ouRep_spec hat hUt2).2.1
      filter_upwards [h1, h2, hsame.2] with x hx1 hx2 hxs
      rw [← hx1, hxs, hx2]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_rep] with x hx hx0
    rw [hx hx0]
  unfold Canon.pinDom
  rw [Canon.pinRawDom_eq_pinRawCLM (hP := hPt) (hω := hwPin.1.continuous) (hωs := hwPin.2.1)]
  rw [R10.pinX_eq_pinCLM hPt hwPin.1.continuous hwPin.2.1 hUt2]
  unfold R10.pinCLM
  simp only [smul_apply]
  change (((R10.pinNormDenom wPin (refP ν t) (asmW' canonK canonK' t ν (mZero canonK canonK' t ν)))⁻¹ : ℝ) : ℂ) •
      R10.pinRawCLM (refA ν β₀) wPin (refP ν t) hPt hwPin.1.continuous hwPin.2.1 U₀ = _
  rw [hden_eq, hraw_eq]

set_option maxHeartbeats 1600000 in
/-- **Unconditional `sigmaDotFn` operator bound for `Φ : FinalData ν wPin`**:
`|sigmaDotFn Φ.PF β u v| ≤ (N(a) / P) * x2Norm a u v` for all `MemLp ... 2 (ouMeasure a)`,
proved directly from `Canon5.pinmodesv4_sigma_canon` with zero Track S imports. -/
theorem sigmaDotFn_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β, Φ.β₁ ≤ β → β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        ∀ u v : ℝ → ℝ,
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |sigmaDotFn Φ.PF β u v| ≤ (N.eval a / P) * x2Norm a u v := by
  have hν1 := Φ.hν1
  have hν2 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hw_c : Continuous wPin := Φ.hwPin.1.continuous
  have hw'_c : Continuous (deriv wPin) := Φ.hwPin.1.continuous_deriv (by simp)
  have hwd : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η =>
    (Φ.hwPin.1.differentiable (by simp) η).hasDerivAt
  obtain ⟨C_σ, D_σ, hCσ, β_sig, hsig⟩ :=
    Canon.pinmodesv4_sigma_canon canonColdFamily hν1 hν2 (le_refl pocketN0)
      hw_c hw'_c hwd Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_pm, hpm⟩ :=
    Canon.canon_pinmodes_bundle canonColdFamily hν1 hν2 (le_refl pocketN0) (K_strip := 0) le_rfl
      hw_c hw'_c hwd Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨β_lp, _, hlp⟩ := Φ.isNamed.local_projections
  obtain ⟨β_cfx, hcfx⟩ := Φ.isNamed.columns_fixed
  obtain ⟨β_ctr, hctr⟩ := Φ.isNamed.columns_transfer
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let N : PosPoly := PosPoly.oneAddPow C_σ hCσ D_σ
  let β_thr : ℝ := max (max (max Φ.β₁ β_sig) (max β_pm (β_lp + 1)))
    (max (max β_cfx β_ctr) (β_cf + 1))
  refine ⟨N, β_thr, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β₀ hβ₀ hge u v hmu hmv => ?_⟩
  have hL := (le_max_left _ _).trans hge
  have hR := (le_max_right _ _).trans hge
  have hβ_sig : β_sig ≤ β₀ := le_trans (le_max_right _ _) ((le_max_left _ _).trans hL)
  have hβ_pm : β_pm ≤ β₀ := le_trans (le_max_left _ _) ((le_max_right _ _).trans hL)
  have hβ_lp : β_lp < β₀ := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hL))
  have hβ_cfx : β_cfx ≤ β₀ := le_trans (le_max_left _ _) ((le_max_left _ _).trans hR)
  have hβ_ctr : β_ctr ≤ β₀ := le_trans (le_max_right _ _) ((le_max_left _ _).trans hR)
  have hβ_cf : β_cf < β₀ := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hR)
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let D₀ := Φ.PF.coupled β₀ hβ₀
  have ha₀ : 0 < a₀ := D₀.ha
  have hP₀ : 0 < P₀ := (Φ.PF.five β₀ hβ₀).hP_pos
  obtain ⟨ha₀_s, δ_s, _, _, _, _, hσ_diff, _, _, _, hσ_bd, _⟩ := hsig β₀ hβ_sig
  obtain ⟨ha₀_p, δ_p, M⟩ := hpm β₀ hβ_pm
  let P_dom := M.hwg.hproj.hdom
  have ha₀_eq : ha₀_s = ha₀ := Subsingleton.elim _ _
  have ha₀_eq2 : ha₀_p = ha₀ := Subsingleton.elim _ _
  obtain ⟨_, _, _, _, hev_w⟩ := hlp β₀ hβ₀ hβ_lp .weak
  obtain ⟨_, _, _, _, hev_a⟩ := hlp β₀ hβ₀ hβ_lp .amp
  -- `Canon.Ldom ... t = fixedOp D₀ t` on `dom0Submodule`
  have hLdom_eq_fixed : ∀ (t : ℝ) (w : dom0Submodule ha₀),
      Canon.Ldom canonK canonK' ν β₀ hν1 hν2.le ha₀ t w =
        fixedOp D₀ t (dom0ToDom ha₀ w) := by
    intro t w
    have h1 := Canon.Ldom_eq_physOpDom (K := canonK) (K' := canonK') hν1 hν2.le ha₀
      (Pr₀ := D₀.prof) D₀.hE_eq D₀.hμ_eq (fun x => by rw [D₀.hF_eq]) t
    rw [h1]
    exact physOpDom_apply_eq_driftFamily canonK canonK' β₀ ha₀ hν1 hν2.le
      D₀.prof.Vm D₀.prof.Bm (D₀.prof.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (D₀.prof.Rm (lt_of_lt_of_le (by norm_num) hν1)) t w
  -- Monotonicity of `refA ν` on `Ici β₀`
  have ha_mono : ∀ t, β₀ ≤ t → a₀ ≤ refA ν t := by
    intro t ht
    have hdiff : ∀ s ∈ Icc β₀ t, HasDerivAt (refA ν) (deriv (refA ν) s) s ∧ 0 ≤ deriv (refA ν) s := by
      intro s hs
      have CF := hcf s (hβ_cf.le.trans hs.1) ν hνI
      obtain ⟨a', ha', hlo, _⟩ := CF.hda
      have hs0 : 0 < s := lt_trans zero_lt_one CF.hβ
      have ha'_eq : deriv (refA ν) s = a' := ha'.deriv
      refine ⟨ha'_eq ▸ ha', ?_⟩
      rw [ha'_eq]; nlinarith
    exact monotoneOn_of_deriv_nonneg (convex_Icc β₀ t)
      (fun s hs => (hdiff s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hdiff s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
      (fun s hs => (hdiff s (interior_subset hs)).2) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  -- On `𝓝[≥] β₀`, `sig t = (σ t (toX2 a₀ u v)).re`
  let σ := Canon.sigmaDom canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀
  let sig : ℝ → ℝ := fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).sigmaFn u v else 0
  have hev_eq : ∀ᶠ t in 𝓝[≥] β₀, sig t = (σ t (toX2 a₀ u v)).re := by
    have hball_p : ball β₀ δ_p ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self P_dom.hδ)
    have hcf_nhds : Ioi β_cf ∈ 𝓝 β₀ := isOpen_Ioi.mem_nhds hβ_cf
    have hcomb := nhdsWithin_le_nhds (s := Ici β₀) (Filter.inter_mem (Filter.inter_mem hball_p hcf_nhds)
      (Filter.inter_mem hev_w hev_a))
    filter_upwards [self_mem_nhdsWithin, hcomb] with t (ht_ge : β₀ ≤ t) ⟨⟨ht_ball, ht_cf⟩, htw, hta⟩
    have ht_min : Φ.β₁ ≤ t := hβ₀.trans ht_ge
    dsimp only [sig]; rw [dite_eq_left ht_min]
    have CF_t := hcf t ht_cf.le ν hνI
    have hPt_big : 1 + |innerC0| < refP ν t := by
      have hP8 : (10 : ℝ) ^ 8 ≤ refP ν t := CF_t.hPb
      have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
      linarith
    have hat_pos : 0 < refA ν t := (Φ.PF.coupled t ht_min).ha
    have hale : a₀ ≤ refA ν t := ha_mono t ht_ge
    have hmut : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν t)) := memLp_ouMeasure_of_le hale hmu
    have hmvt : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν t)) := memLp_ouMeasure_of_le hale hmv
    have hsame_uv : SameFn (toX2 a₀ u v) (toX2 (refA ν t) u v) := sameFn_toX2 hmu hmv hmut hmvt
    obtain ⟨Ψw, _, hΨw_1, hΨw_psi, _, hΨw_eig⟩ := htw ht_min
    obtain ⟨Ψa, _, hΨa_1, hΨa_psi, _, hΨa_eig⟩ := hta ht_min
    obtain ⟨Ww, hWw_eq, _, hWw_eig⟩ := hcfx β₀ hβ_cfx t ht_min (hβ_cfx.trans ht_ge) D₀ .weak
    obtain ⟨Wa, hWa_eq, _, hWa_eig⟩ := hcfx β₀ hβ_cfx t ht_min (hβ_cfx.trans ht_ge) D₀ .amp
    have htr := (hctr t ht_min (hβ_ctr.trans ht_ge) a₀ ha₀).1
    let col_w : dom0Submodule ha₀ := dom0OfDom ha₀ Ww
    let col_a : dom0Submodule ha₀ := dom0OfDom ha₀ Wa
    have hcolw_val : dom0Incl ha₀ col_w = colIn (Φ.PF.five t ht_min) .weak a₀ := hWw_eq
    have hcola_val : dom0Incl ha₀ col_a = colIn (Φ.PF.five t ht_min) .amp a₀ := hWa_eq
    have hlamw_eq : Φ.lam .weak t = Canon.lamS canonK canonK' ν t := Φ.lam_eq t ht_min .weak
    have hlama_eq : Φ.lam .amp t = Canon.lamA canonK canonK' ν t := Φ.lam_eq t ht_min .amp
    have hsp := P_dom.hball_spec t ht_ball
    rw [ha₀_eq2] at hsp
    have hRdom_t := P_dom.hRdom
    rw [ha₀_eq2] at hRdom_t
    have hrs_pos : 0 < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
      have hz_ne : pocketZ0 a₀ ν ≠ 0 := by
        unfold pocketZ0
        rw [Complex.ofReal_ne_zero]
        have h1mν : 0 < 1 - ν := by linarith
        have hpos : 0 < kumG (a₀ / 2) := kumG_pos (half_pos ha₀)
        have hfac1 : -(2 * a₀ / kumG (a₀ / 2)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by positivity) hpos.ne')
        have hfac2 : (1 : ℝ) + a₀ ^ 2 / (2 * (1 - ν)) ≠ 0 := by positivity
        exact mul_ne_zero hfac1 hfac2
      exact mul_pos (by norm_num) (norm_pos_iff.mpr hz_ne)
    have hra_pos : 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
      have hN0 : 0 < pocketN0 := by unfold pocketN0; norm_num
      exact div_pos (mul_pos (mul_pos two_pos ha₀) hN0) (kumG_pos (half_pos ha₀))
    have hPiS_eq : dom0Incl ha₀ (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v)) =
        Ψw (toX2 a₀ u v) • dom0Incl ha₀ col_w :=
      rieszDom_eq_smul_col (c := pocketZ0 a₀ ν) (r := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖)
        hν1 hν2.le hrs_pos hsp.2.1
        (fun z hz g => (hRdom_t z (Or.inl (Or.inr hz))).2 t ht_ball |>.1 g)
        hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 Ψw
        (fun W => by
          have h1 : Canon.Ldom canonK canonK' ν β₀ hν1 hν2.le ha₀ t W = fixedOp D₀ t (dom0ToDom ha₀ W) :=
            hLdom_eq_fixed t W
          have h2 : Ψw (fixedOp D₀ t (dom0ToDom ha₀ W)) = (Φ.lam .weak t : ℂ) * Ψw (dom0Incl ha₀ W) :=
            hΨw_eig (dom0ToDom ha₀ W)
          exact (congr_arg Ψw h1).trans (h2.trans (by rw [hlamw_eq]; rfl)))
        col_w
        ((hLdom_eq_fixed t col_w).trans (by
          change fixedOp D₀ t Ww = (Canon.lamS canonK canonK' ν t : ℂ) • dom0Incl ha₀ col_w
          rw [hWw_eig, hlamw_eq]; rfl))
        (by
          have : dom0Incl ha₀ col_w = colIn (Φ.PF.five t ht_min) .weak a₀ := hcolw_val
          exact (congr_arg Ψw this).trans hΨw_1) (toX2 a₀ u v)
    have hPiA_eq : dom0Incl ha₀ (Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v)) =
        Ψa (toX2 a₀ u v) • dom0Incl ha₀ col_a :=
      rieszDom_eq_smul_col (c := 0) (r := 2 * a₀ * pocketN0 / kumG (a₀ / 2))
        hν1 hν2.le hra_pos hsp.2.2.1
        (fun z hz g => (hRdom_t z (Or.inr hz)).2 t ht_ball |>.1 g)
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.2.2.1 Ψa
        (fun W => by
          have h1 : Canon.Ldom canonK canonK' ν β₀ hν1 hν2.le ha₀ t W = fixedOp D₀ t (dom0ToDom ha₀ W) :=
            hLdom_eq_fixed t W
          have h2 : Ψa (fixedOp D₀ t (dom0ToDom ha₀ W)) = (Φ.lam .amp t : ℂ) * Ψa (dom0Incl ha₀ W) :=
            hΨa_eig (dom0ToDom ha₀ W)
          exact (congr_arg Ψa h1).trans (h2.trans (by rw [hlama_eq]; rfl)))
        col_a
        ((hLdom_eq_fixed t col_a).trans (by
          change fixedOp D₀ t Wa = (Canon.lamA canonK canonK' ν t : ℂ) • dom0Incl ha₀ col_a
          rw [hWa_eig, hlama_eq]; rfl))
        (by
          have : dom0Incl ha₀ col_a = colIn (Φ.PF.five t ht_min) .amp a₀ := hcola_val
          exact (congr_arg Ψa this).trans hΨa_1) (toX2 a₀ u v)
    have hsame_col : ∀ i : ModeIdx,
        SameFn (colIn (Φ.PF.five t ht_min) i a₀) ((Φ.PF.five t ht_min).phi i : H2Space (refA ν t)) := by
      intro i
      obtain ⟨hmu_i, hmv_i, _, _⟩ := htr i
      set hp := (Φ.PF.five t ht_min).phi i
      have hreal := (Φ.PF.five t ht_min).hphi_real i
      obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp hp.2
      have hf1 := mem_formDomain_of_ouDomain hat_pos ⟨_, p1⟩
      have hf2 := mem_formDomain_of_ouDomain hat_pos ⟨_, p2⟩
      constructor
      · filter_upwards [ouMeasure_ac a₀ (R10.toLpOU_coeFn_of_memLp hmu_i),
          ouMeasure_ac (refA ν t) (ouRep_spec hat_pos hf1).2.1, ae_restrict_mem measurableSet_Ioi]
          with x h1 h2 hpos
        change ((R10.toLpOU a₀ (fun x => ((Φ.PF.five t ht_min).phiU i x : ℂ)) : Lp ℂ 2 (ouMeasure a₀)) x) =
          (((Φ.PF.five t ht_min).phi i : H2Space (refA ν t)).1 : Lp ℂ 2 (ouMeasure (refA ν t))) x
        rw [h1, h2]; unfold FiveModeData.phiU; rw [abs_of_pos hpos]
        exact Complex.ext rfl ((hreal x hpos.le).1).symm
      · filter_upwards [ouMeasure_ac a₀ (R10.toLpOU_coeFn_of_memLp hmv_i),
          ouMeasure_ac (refA ν t) (ouRep_spec hat_pos hf2).2.1, ae_restrict_mem measurableSet_Ioi]
          with x h1 h2 hpos
        change ((R10.toLpOU a₀ (fun x => ((Φ.PF.five t ht_min).phiV i x : ℂ)) : Lp ℂ 2 (ouMeasure a₀)) x) =
          (((Φ.PF.five t ht_min).phi i : H2Space (refA ν t)).2 : Lp ℂ 2 (ouMeasure (refA ν t))) x
        rw [h1, h2]; unfold FiveModeData.phiV; rw [abs_of_pos hpos]
        exact Complex.ext rfl ((hreal x hpos.le).2).symm
    have hpin_w : Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ col_w) =
        ((Φ.PF.five t ht_min).pinCoeff .weak : ℂ) := by
      have hsame_w : SameFn (dom0Incl ha₀ col_w) ((Φ.PF.five t ht_min).phi .weak : H2Space (refA ν t)) :=
        hcolw_val.symm ▸ hsame_col .weak
      have h1 := pinDom_eq_pinX_of_sameFn Φ.hwPin (ha₀ := ha₀) (hat := hat_pos) hPt_big
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ col_w).2).2⟩)
        (mem_formDomain_of_ouDomain hat_pos ⟨_, (Submodule.mem_prod.mp ((Φ.PF.five t ht_min).phi .weak).2).2⟩)
        hsame_w
      exact h1.trans (pinX_phi_eq_ofReal (Φ.PF.five t ht_min) .weak)
    have hpin_a : Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ col_a) =
        ((Φ.PF.five t ht_min).pinCoeff .amp : ℂ) := by
      have hsame_a : SameFn (dom0Incl ha₀ col_a) ((Φ.PF.five t ht_min).phi .amp : H2Space (refA ν t)) :=
        hcola_val.symm ▸ hsame_col .amp
      have h1 := pinDom_eq_pinX_of_sameFn Φ.hwPin (ha₀ := ha₀) (hat := hat_pos) hPt_big
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ col_a).2).2⟩)
        (mem_formDomain_of_ouDomain hat_pos ⟨_, (Submodule.mem_prod.mp ((Φ.PF.five t ht_min).phi .amp).2).2⟩)
        hsame_a
      exact h1.trans (pinX_phi_eq_ofReal (Φ.PF.five t ht_min) .amp)
    have hσ_eval : σ t (toX2 a₀ u v) =
        ((Φ.PF.five t ht_min).pinCoeff .weak : ℂ) * (Φ.PF.five t ht_min).psi .weak (toX2 (refA ν t) u v) +
        ((Φ.PF.five t ht_min).pinCoeff .amp : ℂ) * (Φ.PF.five t ht_min).psi .amp (toX2 (refA ν t) u v) := by
      have hstep1 : σ t (toX2 a₀ u v) =
          Canon.pinDom canonK canonK' wPin ν β₀ t
            (dom0Incl ha₀ (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v)) +
              dom0Incl ha₀ (Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v))) :=
        congr_arg (Canon.pinDom canonK canonK' wPin ν β₀ t)
          ((dom0Incl ha₀).map_add
            (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v))
            (Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v)))
      have hstep2 : Canon.pinDom canonK canonK' wPin ν β₀ t
            (dom0Incl ha₀ (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v)) +
              dom0Incl ha₀ (Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v))) =
          Canon.pinDom canonK canonK' wPin ν β₀ t
              (dom0Incl ha₀ (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v))) +
            Canon.pinDom canonK canonK' wPin ν β₀ t
              (dom0Incl ha₀ (Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t (toX2 a₀ u v))) :=
        (Canon.pinDom canonK canonK' wPin ν β₀ t).map_add _ _
      refine hstep1.trans (hstep2.trans ?_)
      have hms_w : Canon.pinDom canonK canonK' wPin ν β₀ t (Ψw (toX2 a₀ u v) • dom0Incl ha₀ col_w) =
          Ψw (toX2 a₀ u v) • Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ col_w) :=
        (Canon.pinDom canonK canonK' wPin ν β₀ t).map_smul _ _
      have hms_a : Canon.pinDom canonK canonK' wPin ν β₀ t (Ψa (toX2 a₀ u v) • dom0Incl ha₀ col_a) =
          Ψa (toX2 a₀ u v) • Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ col_a) :=
        (Canon.pinDom canonK canonK' wPin ν β₀ t).map_smul _ _
      rw [hPiS_eq, hPiA_eq, hms_w, hms_a, hpin_w, hpin_a,
        hΨw_psi _ _ hsame_uv, hΨa_psi _ _ hsame_uv, smul_eq_mul, smul_eq_mul]
      ring
    rw [hσ_eval, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rfl
  -- Right-derivative comparison at `β₀`
  have hσ_diff' : DifferentiableAt ℝ σ β₀ := by simpa only [ha₀_eq] using hσ_diff
  have hd_rhs : HasDerivAt (fun t => (σ t (toX2 a₀ u v)).re)
      ((deriv σ β₀ (toX2 a₀ u v)).re) β₀ := by
    have h1 : HasDerivAt (fun t => σ t (toX2 a₀ u v)) (deriv σ β₀ (toX2 a₀ u v)) β₀ :=
      ((ContinuousLinearMap.apply ℂ ℂ (toX2 a₀ u v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        β₀ hσ_diff'.hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ h1
  have hd_sig_Ici : HasDerivWithinAt sig ((deriv σ β₀ (toX2 a₀ u v)).re) (Ici β₀) β₀ :=
    hd_rhs.hasDerivWithinAt.congr_of_eventuallyEq hev_eq
      (hev_eq.self_of_nhdsWithin (mem_Ici.mpr le_rfl))
  have hN_eq : N.eval a₀ = C_σ * (1 + a₀) ^ D_σ := PosPoly.eval_oneAddPow C_σ hCσ D_σ a₀
  have hX2_le : ‖toX2 a₀ u v‖ ≤ x2Norm a₀ u v := norm_toX2_le_x2Norm ha₀ hmu hmv
  by_cases hdiff : DifferentiableAt ℝ sig β₀
  · have hdeq : deriv sig β₀ = (deriv σ β₀ (toX2 a₀ u v)).re := by
      have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici β₀)
      exact (h1.derivWithin (uniqueDiffWithinAt_Ici β₀)).symm.trans
        (hd_sig_Ici.derivWithin (uniqueDiffWithinAt_Ici β₀))
    have hsd : sigmaDotFn Φ.PF β₀ u v = ((β₀ • deriv σ β₀) (toX2 a₀ u v)).re := by
      unfold sigmaDotFn refDot
      show β₀ * deriv sig β₀ = _
      rw [hdeq]
      change β₀ * (deriv σ β₀ (toX2 a₀ u v)).re = (β₀ • (deriv σ β₀ (toX2 a₀ u v))).re
      rw [Complex.real_smul, Complex.re_ofReal_mul]
    have hbd_deriv : ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P₀ := by
      have hbd' : ‖σ β₀‖ + ‖Canon.sigmaD canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀‖ +
          ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P₀ := hσ_bd
      linarith [norm_nonneg (σ β₀),
        norm_nonneg (Canon.sigmaD canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀)]
    rw [hsd, hN_eq, add_comm (1 : ℝ) a₀]
    calc |((β₀ • deriv σ β₀) (toX2 a₀ u v)).re|
        ≤ ‖(β₀ • deriv σ β₀) (toX2 a₀ u v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖β₀ • deriv σ β₀‖ * ‖toX2 a₀ u v‖ := (β₀ • deriv σ β₀).le_opNorm _
      _ ≤ (C_σ * (a₀ + 1) ^ D_σ / P₀) * x2Norm a₀ u v :=
          mul_le_mul hbd_deriv hX2_le (norm_nonneg _) (by positivity)
  · have hzero : sigmaDotFn Φ.PF β₀ u v = 0 := by
      unfold sigmaDotFn refDot
      show β₀ * deriv sig β₀ = 0
      rw [deriv_zero_of_not_differentiableAt hdiff, mul_zero]
    rw [hzero, abs_zero]
    have hxnn : 0 ≤ x2Norm a₀ u v := x2Norm_nonneg _ _ _
    have hNnn : 0 ≤ N.eval a₀ := N.eval_nonneg ha₀.le
    positivity

end SigmaDotBound

/-! ### Section 2: Elementary Energy/Sobolev `y0FnNorm` Bound for `IsNegligible'` -/

section NegligibleY0Bound

/-- Pointwise multiplication operator norm bound when `|M.f x| ≤ K` for all `x > 0`. -/
private lemma norm_mult_op_le_of_Ioi {a K : ℝ} (hK : 0 ≤ K) (M : Mult)
    (hbd : ∀ x > 0, |M.f x| ≤ K) (u : Lp ℂ 2 (ouMeasure a)) :
    ‖(M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u‖ ≤ K * ‖u‖ := by
  have hsq : ‖(M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
    have hre1 : ‖(M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u‖ ^ 2 =
        ∫ x, ‖((M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂ouMeasure a := by
      have h1 : ‖(M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u‖ ^ 2 =
          (inner ℂ ((M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u)
            ((M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u)).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre2 : ‖u‖ ^ 2 = ∫ x, ‖(u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂ouMeasure a := by
      have h1 : ‖u‖ ^ 2 = (inner ℂ u u).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
      rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _; exact hx
    have hint1 : Integrable (fun x => ‖((M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (ouMeasure a) :=
      ((Lp.memLp ((M.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun x => by simp)
    have hint2 : Integrable (fun x => ‖(u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (ouMeasure a) :=
      ((Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun x => by simp)
    rw [hre1, mul_pow, hre2, ← integral_const_mul]
    refine integral_mono_ae hint1 (hint2.const_mul (K ^ 2)) ?_
    filter_upwards [M.op_ae u, hae_pos] with x h1 hx
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hK (norm_nonneg _))

/-- `ouRep` of `R10.toLpOU a f` agrees with `(f x : ℂ)` on `[0, ∞)` when `f` is continuous on `ℝ`
and `MemLp` in `ouMeasure a` with `toLpOU a f ∈ formDomain ha`. -/
private lemma ouRep_toLpOU_eq_of_continuous {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_c : Continuous f) (hf_m : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hf_d : R10.toLpOU a (fun x => (f x : ℂ)) ∈ formDomain ha) :
    ∀ x ≥ 0, ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x = (f x : ℂ) := by
  have hae : ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun x => (f x : ℂ) := by
    filter_upwards [ouMeasure_ac a (ouRep_spec ha hf_d).2.1,
      ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hf_m)] with x h1 h2
    rw [← h1, h2]
  have heq_Ioi : EqOn (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) (fun x => (f x : ℂ)) (Ioi 0) := by
    intro x0 hx0
    by_contra hne
    have hcont1 : ContinuousAt (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) x0 :=
      ((ouRep_spec ha hf_d).1.mono fun x hx => le_of_lt (mem_Ioi.mp hx)).continuousAt (isOpen_Ioi.mem_nhds hx0)
    have hcont2 : ContinuousAt (fun x => (f x : ℂ)) x0 := (Complex.continuous_ofReal.comp hf_c).continuousAt
    have hopen : IsOpen {x ∈ Ioi (0 : ℝ) | ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x ≠ (f x : ℂ)} := by
      have hne_open : IsOpen (Set.diagonal ℂ)ᶜ := isClosed_diagonal.isOpen_compl
      rw [Metric.isOpen_iff]
      intro y hy
      have hc1 : ContinuousAt (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) y :=
        ((ouRep_spec ha hf_d).1.mono fun x hx => le_of_lt (mem_Ioi.mp hx)).continuousAt (isOpen_Ioi.mem_nhds hy.1)
      have hc2 : ContinuousAt (fun x => (f x : ℂ)) y := (Complex.continuous_ofReal.comp hf_c).continuousAt
      have hmem : {x | ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x ≠ (f x : ℂ)} ∈ 𝓝 y :=
        (hc1.prodMk hc2).preimage_mem_nhds (hne_open.mem_nhds hy.2)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioi.mem_nhds hy.1) hmem)
      exact ⟨r, hr, fun z hz => hball hz⟩
    have hpos : 0 < volume {x ∈ Ioi (0 : ℝ) | ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x ≠ (f x : ℂ)} :=
      hopen.measure_pos volume ⟨x0, hx0, hne⟩
    have hzero : volume {x ∈ Ioi (0 : ℝ) | ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x ≠ (f x : ℂ)} = 0 := by
      have h1 : (volume.restrict (Ioi (0 : ℝ))) {x | ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x ≠ (f x : ℂ)} = 0 :=
        ae_iff.mp hae
      rw [Measure.restrict_apply' measurableSet_Ioi] at h1
      simpa only [Set.inter_comm, Set.inter_def, Set.mem_ofPred_eq] using h1
    exact hpos.ne' hzero
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have h1 : Tendsto (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) (𝓝[>] 0)
        (𝓝 (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) 0)) :=
      ((ouRep_spec ha hf_d).1 0 (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 fun t ht => le_of_lt (mem_Ioi.mp ht))
    have h2 : Tendsto (fun t => (f t : ℂ)) (𝓝[>] 0) (𝓝 (f 0 : ℂ)) :=
      (Complex.continuous_ofReal.comp hf_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t ht => (heq_Ioi ht).symm))
  · exact heq_Ioi hpos

/-- Sobolev `L∞` bound on `conjRep` from `‖w‖` and `‖ouGen ha w‖` via `re_inner_ouGen` and
`conjRep_pow_four_le_form`. -/
private lemma conjRep_bound_of_ouGen {a P B0 Mou Msob : ℝ} (ha : 0 < a) (hP1 : 1 ≤ P)
    (hB0 : 0 < B0) (hMou : 0 ≤ Mou) (hMsob : Msob = 4 * (Mou + (1 + a)))
    (w : ouDomain ha) (hw : ‖(w : Lp ℂ 2 (ouMeasure a))‖ ≤ B0)
    (hou : ‖ouGen ha w‖ ≤ Mou * P ^ 3 * B0) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ≤ Msob * P ^ (3 / 4 : ℝ) * B0 := by
  have hP0 : 0 < P := by linarith
  have h1_le_P3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hform : formNormSq ha (w : Lp ℂ 2 (ouMeasure a)) ≤ Mou * P ^ 3 * B0 ^ 2 := by
    have hre : -(⟪(w : Lp ℂ 2 (ouMeasure a)), ouGen ha w⟫_ℂ).re = formNormSq ha (w : Lp ℂ 2 (ouMeasure a)) :=
      re_inner_ouGen ha w
    have hcs : -(⟪(w : Lp ℂ 2 (ouMeasure a)), ouGen ha w⟫_ℂ).re ≤
        ‖(w : Lp ℂ 2 (ouMeasure a))‖ * ‖ouGen ha w‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hmul := mul_le_mul hw hou (norm_nonneg _) hB0.le
    nlinarith [hre, hcs, hmul]
  have h4 := conjRep_pow_four_le_form ha (mem_formDomain_of_ouDomain ha w) hx
  have hMsob_ge4 : 4 ≤ Msob := by linarith
  have hP34 : (P ^ (3 / 4 : ℝ)) ^ 4 = P ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
  have hpow4 : ‖conjRep ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4 ≤ (Msob * P ^ (3 / 4 : ℝ) * B0) ^ 4 := by
    have hsum : formNormSq ha (w : Lp ℂ 2 (ouMeasure a)) + a / 2 * ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤
        (Mou + (1 + a)) * P ^ 3 * B0 ^ 2 := by
      have h1 : ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      have h2 : a / 2 * ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ (1 + a) * P ^ 3 * B0 ^ 2 := by
        have h3 : a / 2 * ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ (1 + a) * B0 ^ 2 := by nlinarith [h1, ha]
        have h4 : (1 + a) * B0 ^ 2 ≤ (1 + a) * P ^ 3 * B0 ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1_le_P3 (show 0 ≤ 1 + a by linarith)
          nlinarith [sq_nonneg B0]
        linarith
      linarith [hform, h2]
    have hprod : 4 * ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 *
        (formNormSq ha (w : Lp ℂ 2 (ouMeasure a)) + a / 2 * ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2) ≤
        4 * B0 ^ 2 * ((Mou + (1 + a)) * P ^ 3 * B0 ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by norm_num))
        hsum (add_nonneg (formNormSq_nonneg' ha _) (by positivity)) (by positivity)
    have hN1 : 4 * (Mou + (1 + a)) ≤ Msob ^ 4 := by
      rw [← hMsob]
      calc Msob = Msob * 1 := (mul_one _).symm
        _ ≤ Msob * Msob ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith)
        _ = Msob ^ 4 := by ring
    have hfin : 4 * B0 ^ 2 * ((Mou + (1 + a)) * P ^ 3 * B0 ^ 2) ≤ (Msob * P ^ (3 / 4 : ℝ) * B0) ^ 4 := by
      rw [mul_pow, mul_pow, hP34]
      have : 4 * B0 ^ 2 * ((Mou + (1 + a)) * P ^ 3 * B0 ^ 2) =
          (4 * (Mou + (1 + a))) * P ^ 3 * B0 ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1 (by positivity)) (by positivity)
    exact h4.trans (hprod.trans hfin)
  have hrhs_nn : 0 ≤ Msob * P ^ (3 / 4 : ℝ) * B0 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hP0.le _)) hB0.le
  by_contra hlt; push Not at hlt
  have hgt4 : (Msob * P ^ (3 / 4 : ℝ) * B0) ^ 4 < ‖conjRep ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4 :=
    pow_lt_pow_left₀ hlt hrhs_nn (by norm_num)
  linarith

/-- First and second components of `D.linOp` in terms of `ouGen` and the multiplication operators. -/
private lemma profileCoupled_linOp_fst {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    (w : (ouDomain D.ha).prod (ouDomain D.ha)) :
    (D.linOp w).1 =
      hermOp D.ha ((lamUnit D.hν1 D.hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
        (ouGen D.ha ⟨(w : H2Space a).1, (Submodule.mem_prod.mp w.2).1⟩) +
      D.prof.Vm.op (w : H2Space a).1 + D.prof.Bm.op (w : H2Space a).2 := rfl

private lemma profileCoupled_linOp_snd {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    (hν0 : 0 < ν) (w : (ouDomain D.ha).prod (ouDomain D.ha)) :
    (D.linOp w).2 =
      ouGen D.ha ⟨(w : H2Space a).2, (Submodule.mem_prod.mp w.2).2⟩ +
      ((D.prof.Cm hν0).op (w : H2Space a).1 + (D.prof.Rm hν0).op (w : H2Space a).2) := rfl

/-- Bound `‖D.linOp ⟨ρX, hdom⟩‖` from `‖ρX‖ ≤ B0`, `‖(a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩‖ ≤ B0`,
and central mode bounds. -/
private lemma dlin_norm_of_artOp {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {ρX : H2Space a} (hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    {B0 Mψ Mlin : ℝ} (hB0 : 0 < B0) (hMψ : 0 ≤ Mψ)
    (hMlin : Mlin = 2 + 2 * a + Mψ ^ 2 * (4 + 4 * a))
    (hcr : S.centralRad = a / 32)
    (hC_modes : ∀ i ∈ centralModes, ‖S.psi i‖ ≤ Mψ ∧ ‖(S.phi i : H2Space a)‖ ≤ Mψ)
    (hρX : ‖ρX‖ ≤ B0) (hres : ‖(a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩‖ ≤ B0) :
    ‖D.linOp ⟨ρX, hdom⟩‖ ≤ Mlin * B0 := by
  have ha0 : 0 < a := D.ha
  have hart_norm : ‖S.artOp ⟨ρX, hdom⟩‖ ≤ (a + 1) * B0 := by
    have heq : S.artOp ⟨ρX, hdom⟩ = (a : ℂ) • ρX - ((a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩) := by abel
    rw [heq]
    calc ‖(a : ℂ) • ρX - ((a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩)‖
        ≤ ‖(a : ℂ) • ρX‖ + ‖(a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩‖ := norm_sub_le _ _
      _ = a * ‖ρX‖ + ‖(a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      _ ≤ a * B0 + B0 := add_le_add (mul_le_mul_of_nonneg_left hρX ha0.le) hres
      _ = (a + 1) * B0 := by ring
  obtain ⟨hPD, hPT⟩ := rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc
    (D.hres_diff.continuousOn.mono S.hcentralCirc) ρX
  have hdiff_eq : D.linOp ⟨ρX, hdom⟩ = S.artOp ⟨ρX, hdom⟩ +
      D.linOp ⟨S.projCentral ρX, hPD⟩ + (a : ℂ) • S.projCentral ρX := by
    have h1 : S.artOp ⟨ρX, hdom⟩ = D.linOp ⟨ρX, hdom⟩ -
        (D.linOp ⟨S.projCentral ρX, hPD⟩ + (a : ℂ) • S.projCentral ρX) := by
      change D.linOp ⟨ρX, hdom⟩ +
        (-((2 * Real.pi * Complex.I : ℂ)⁻¹ • cInt D.res (fun z => z) 0 S.centralRad +
          (a : ℂ) • rieszP D.res 0 S.centralRad)) ρX = _
      simp only [neg_apply, add_apply, smul_apply]
      rw [← hPT]; abel
    rw [h1]; abel
  have hP_exp : S.projCentral ρX =
      S.psi .weak ρX • (S.phi .weak : H2Space a) + S.psi .amp ρX • (S.phi .amp : H2Space a) := by
    change rieszP D.res 0 S.centralRad ρX = _
    rw [S.hcentral_split, add_apply, S.hpsi_riesz, S.hpsi_riesz]
  have hLP_exp : D.linOp ⟨S.projCentral ρX, hPD⟩ =
      (S.eig .weak : ℂ) • (S.psi .weak ρX • (S.phi .weak : H2Space a)) +
      (S.eig .amp : ℂ) • (S.psi .amp ρX • (S.phi .amp : H2Space a)) := by
    have hsub : (⟨S.projCentral ρX, hPD⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        S.psi .weak ρX • S.phi .weak + S.psi .amp ρX • S.phi .amp := by
      ext1; exact hP_exp
    rw [hsub, map_add, map_smul, map_smul, S.hphi_eig, S.hphi_eig,
      smul_comm (S.psi .weak ρX), smul_comm (S.psi .amp ρX)]
  have heig_le : ∀ i ∈ centralModes, |S.eig i| ≤ a := fun i hi => by
    have h1 := S.hcentral_in i hi
    rw [hcr] at h1; linarith
  have hterm_bd : ∀ i ∈ centralModes, ‖S.psi i ρX • (S.phi i : H2Space a)‖ ≤ Mψ ^ 2 * B0 := fun i hi => by
    rw [norm_smul]
    have h1 := ((S.psi i).le_opNorm ρX).trans (mul_le_mul (hC_modes i hi).1 hρX (norm_nonneg _) hMψ)
    have h2 := (hC_modes i hi).2
    calc ‖S.psi i ρX‖ * ‖(S.phi i : H2Space a)‖
        ≤ (Mψ * B0) * Mψ := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hMψ hB0.le)
      _ = Mψ ^ 2 * B0 := by ring
  have hP_norm : ‖S.projCentral ρX‖ ≤ 2 * Mψ ^ 2 * B0 := by
    rw [hP_exp]
    linarith [norm_add_le (S.psi .weak ρX • (S.phi .weak : H2Space a)) (S.psi .amp ρX • (S.phi .amp : H2Space a)),
      hterm_bd .weak (by simp [centralModes]), hterm_bd .amp (by simp [centralModes])]
  have hLP_norm : ‖D.linOp ⟨S.projCentral ρX, hPD⟩‖ ≤ 2 * a * Mψ ^ 2 * B0 := by
    rw [hLP_exp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (S.eig .weak : ℂ), norm_smul (S.eig .amp : ℂ),
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul (heig_le .weak (by simp [centralModes]))
      (hterm_bd .weak (by simp [centralModes])) (norm_nonneg _) ha0.le
    have h2 := mul_le_mul (heig_le .amp (by simp [centralModes]))
      (hterm_bd .amp (by simp [centralModes])) (norm_nonneg _) ha0.le
    linarith
  rw [hdiff_eq, hMlin]
  have htot : ‖S.artOp ⟨ρX, hdom⟩ + D.linOp ⟨S.projCentral ρX, hPD⟩ + (a : ℂ) • S.projCentral ρX‖ ≤
      ‖S.artOp ⟨ρX, hdom⟩‖ + ‖D.linOp ⟨S.projCentral ρX, hPD⟩‖ + a * ‖S.projCentral ρX‖ := by
    have h1 := norm_add_le (S.artOp ⟨ρX, hdom⟩ + D.linOp ⟨S.projCentral ρX, hPD⟩) ((a : ℂ) • S.projCentral ρX)
    have h2 := norm_add_le (S.artOp ⟨ρX, hdom⟩) (D.linOp ⟨S.projCentral ρX, hPD⟩)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h1
    linarith
  have h3 : a * ‖S.projCentral ρX‖ ≤ 2 * a * Mψ ^ 2 * B0 := by
    have := mul_le_mul_of_nonneg_left hP_norm ha0.le; linarith
  have hMψ2_nn : 0 ≤ Mψ ^ 2 * B0 := mul_nonneg (sq_nonneg _) hB0.le
  nlinarith [htot, hart_norm, hLP_norm, h3, hB0, hMψ2_nn]

/-- Extract `IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) volume` from
`MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)`. -/
private lemma integrableOn_sq_gw_of_memLp {a : ℝ} {u : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) volume := by
  have hint_ou : Integrable (fun x => u x ^ 2) (ouMeasure a) := by
    have h1 := hu.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_smul : Integrable (fun x => Real.toNNReal (ouW a x) • u x ^ 2) (volume.restrict (Ioi 0)) :=
    (integrable_withDensity_iff_integrable_smul₀
      (f := fun x => Real.toNNReal (ouW a x))
      (continuous_ouW a).measurable.real_toNNReal.aemeasurable).mp (by
        unfold ouMeasure at hint_ou
        exact hint_ou)
  refine hint_smul.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by unfold ouW; exact (Real.exp_pos _).le), mul_comm]
  unfold ouW gw; ring_nf

/-- `xNorm a (√E * ρu) ≤ 2 * P * x2Norm a ρu ρv` when `0 ≤ E x ≤ 2 P^2` on `(0, ∞)`. -/
private lemma xNorm_sqrtE_mul_le {a P : ℝ} (hP : 0 < P)
    {E ρu ρv : ℝ → ℝ} (hE_m : AEStronglyMeasurable E (volume.restrict (Ioi 0)))
    (hE0 : ∀ x > 0, 0 ≤ E x) (hE_bd : ∀ x > 0, E x ≤ 2 * P ^ 2)
    (hρu_c : Continuous ρu)
    (hm_ρu : MemLp (fun x => (ρu x : ℂ)) 2 (ouMeasure a))
    (hm_ρv : MemLp (fun x => (ρv x : ℂ)) 2 (ouMeasure a)) :
    xNorm a (fun x => √(E x) * ρu x) ≤ 2 * P * x2Norm a ρu ρv := by
  unfold xNorm x2Norm
  have h1 : (2 * P) ^ 2 * ∫ x in Ioi (0 : ℝ), (ρu x ^ 2 + ρv x ^ 2) * gw a x =
      ∫ x in Ioi (0 : ℝ), (2 * P) ^ 2 * ((ρu x ^ 2 + ρv x ^ 2) * gw a x) :=
    (integral_const_mul _ _).symm
  have hint_uv : IntegrableOn (fun x => (ρu x ^ 2 + ρv x ^ 2) * gw a x) (Ioi 0) volume := by
    have hu_int := integrableOn_sq_gw_of_memLp hm_ρu
    have hv_int := integrableOn_sq_gw_of_memLp hm_ρv
    refine (hu_int.add hv_int).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hint_E : IntegrableOn (fun x => (√(E x) * ρu x) ^ 2 * gw a x) (Ioi 0) volume := by
    have hgw_c : Continuous (gw a) := by
      have : gw a = ouW a := funext fun x => by unfold gw ouW; ring_nf
      rw [this]; exact continuous_ouW a
    have hmeas_sq : AEStronglyMeasurable (fun x => (√(E x) * ρu x) ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hE_m).mul
        hρu_c.aestronglyMeasurable).pow 2).mul hgw_c.aestronglyMeasurable
    refine (hint_uv.const_mul ((2 * P) ^ 2)).mono' hmeas_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn : 0 ≤ (√(E x) * ρu x) ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (gw_pos a x).le
    rw [Real.norm_of_nonneg hnn, mul_pow, Real.sq_sqrt (hE0 x hx)]
    have hle1 : E x * ρu x ^ 2 ≤ (2 * P) ^ 2 * (ρu x ^ 2 + ρv x ^ 2) := by
      nlinarith [sq_nonneg (ρu x), sq_nonneg (ρv x), hE_bd x hx]
    have hle2 := mul_le_mul_of_nonneg_right hle1 (gw_pos a x).le
    linarith [show (2 * P) ^ 2 * ((ρu x ^ 2 + ρv x ^ 2) * gw a x) =
      (2 * P) ^ 2 * (ρu x ^ 2 + ρv x ^ 2) * gw a x by ring]
  have hint_le : ∫ x in Ioi (0 : ℝ), (√(E x) * ρu x) ^ 2 * gw a x ≤
      (2 * P) ^ 2 * ∫ x in Ioi (0 : ℝ), (ρu x ^ 2 + ρv x ^ 2) * gw a x := by
    rw [h1]
    refine setIntegral_mono_on hint_E (hint_uv.const_mul ((2 * P) ^ 2)) measurableSet_Ioi fun x hx => ?_
    rw [mul_pow, Real.sq_sqrt (hE0 x hx)]
    have hle1 : E x * ρu x ^ 2 ≤ (2 * P) ^ 2 * (ρu x ^ 2 + ρv x ^ 2) := by
      nlinarith [sq_nonneg (ρu x), sq_nonneg (ρv x), hE_bd x hx]
    have hle2 := mul_le_mul_of_nonneg_right hle1 (gw_pos a x).le
    linarith [show (2 * P) ^ 2 * ((ρu x ^ 2 + ρv x ^ 2) * gw a x) =
      (2 * P) ^ 2 * (ρu x ^ 2 + ρv x ^ 2) * gw a x by ring]
  calc √(∫ x in Ioi (0 : ℝ), (√(E x) * ρu x) ^ 2 * gw a x)
      ≤ √((2 * P) ^ 2 * ∫ x in Ioi (0 : ℝ), (ρu x ^ 2 + ρv x ^ 2) * gw a x) := Real.sqrt_le_sqrt hint_le
    _ = 2 * P * √(∫ x in Ioi (0 : ℝ), (ρu x ^ 2 + ρv x ^ 2) * gw a x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Elementary coercivity of `hermOp ha (lamUnit hν1 hν2)`: since `‖(1 - ν) • thetaShift‖ ≤ 1/2`,
`‖w‖ ≤ 2 * ‖hermOp ha (lamUnit hν1 hν2) w‖`. -/
private lemma norm_le_two_mul_hermOp_lamUnit {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w : Lp ℂ 2 (ouMeasure a)) :
    ‖w‖ ≤ 2 * ‖hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) w‖ := by
  set x : ℓ² := (hermiteBasis ha).repr w
  have hx_norm : ‖x‖ = ‖w‖ := (hermiteBasis ha).repr.norm_map w
  have hL_norm : ‖((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) x‖ =
      ‖hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) w‖ := by
    rw [hermOp_apply, LinearIsometryEquiv.norm_map]
  have hLx : ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) x =
      x + (((1 - ν : ℝ) : ℂ) • thetaShift) x := by
    rw [lamUnit_val, add_apply, one_apply_eq_self]
  have hshift : ‖(((1 - ν : ℝ) : ℂ) • thetaShift) x‖ ≤ (1 / 2) * ‖x‖ := by
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h1 := (thetaShift.le_opNorm x).trans (mul_le_mul_of_nonneg_right norm_thetaShift_le (norm_nonneg x))
    rw [one_mul] at h1
    nlinarith only [h1, hν1, hν2, norm_nonneg x]
  have hsub : x = ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) x -
      (((1 - ν : ℝ) : ℂ) • thetaShift) x := by rw [hLx]; abel
  have htri : ‖x‖ ≤ ‖((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) x‖ +
      ‖(((1 - ν : ℝ) : ℂ) • thetaShift) x‖ := by
    calc ‖x‖ = ‖((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) x -
          (((1 - ν : ℝ) : ℂ) • thetaShift) x‖ := by rw [← hsub]
      _ ≤ _ := norm_sub_le _ _
  linarith only [hx_norm, hL_norm, hshift, htri]

/-- Bound `‖ouGen D.ha uDom‖` from `‖ρX‖ ≤ B0`, `‖D.linOp ⟨ρX, hdom⟩‖ ≤ Mlin * B0`,
and pointwise bounds on `D.prof.E`, `D.prof.F`, `D.prof.μ`. -/
private lemma ouGen_u_bound_of_linOp {ν β a P B0 Mlin : ℝ}
    (D : ProfileCoupledData ν β a) (hP1 : 1 ≤ P) (hB0 : 0 < B0) (hMlin : 0 ≤ Mlin)
    {ρX : H2Space a} (hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hρX : ‖ρX‖ ≤ B0) (hDlin : ‖D.linOp ⟨ρX, hdom⟩‖ ≤ Mlin * B0)
    (hE_le : ∀ x > 0, |D.prof.E x| ≤ 2 * P ^ 2)
    (hF_le : ∀ x > 0, |D.prof.F x| ≤ 12 * P ^ 3)
    (hμ_le : |D.prof.μ| ≤ P ^ 2) :
    ‖ouGen D.ha ⟨ρX.1, (Submodule.mem_prod.mp hdom).1⟩‖ ≤ 2 * (Mlin + 40) * P ^ 3 * B0 := by
  have hP0 : 0 < P := by linarith
  have hP2_le_P3 : P ^ 2 ≤ P ^ 3 := by nlinarith only [hP1]
  have h1_le_P3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hu_norm : ‖ρX.1‖ ≤ B0 := (norm_fst_le ρX).trans hρX
  have hv_norm : ‖ρX.2‖ ≤ B0 := (norm_snd_le ρX).trans hρX
  have hVm_op : ‖(D.prof.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1‖ ≤ 3 * P ^ 2 * B0 :=
    (norm_mult_op_le_of_Ioi (by positivity) D.prof.Vm (fun x hx => by
      change |D.prof.μ - D.prof.E x| ≤ 3 * P ^ 2
      linarith only [abs_sub D.prof.μ (D.prof.E x), hμ_le, hE_le x hx]) ρX.1).trans
      (mul_le_mul_of_nonneg_left hu_norm (by positivity))
  have hBm_op : ‖(D.prof.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ ≤ 12 * P ^ 3 * B0 :=
    (norm_mult_op_le_of_Ioi (by positivity) D.prof.Bm (fun x hx => by
      change |-D.prof.F x| ≤ 12 * P ^ 3; rw [abs_neg]; exact hF_le x hx) ρX.2).trans
      (mul_le_mul_of_nonneg_left hv_norm (by positivity))
  have hlin1 : ‖(D.linOp ⟨ρX, hdom⟩).1‖ ≤ Mlin * B0 := (norm_fst_le _).trans hDlin
  have hdef := profileCoupled_linOp_fst D ⟨ρX, hdom⟩
  have heq1 : hermOp D.ha ((lamUnit D.hν1 D.hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
        (ouGen D.ha ⟨ρX.1, (Submodule.mem_prod.mp hdom).1⟩) =
      (D.linOp ⟨ρX, hdom⟩).1 -
        (D.prof.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1 -
        (D.prof.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2 := by
    rw [hdef, sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  have htri : ‖(D.linOp ⟨ρX, hdom⟩).1 -
        (D.prof.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1 -
        (D.prof.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ ≤
      (Mlin + 40) * P ^ 3 * B0 := by
    have t1 : ‖(D.linOp ⟨ρX, hdom⟩).1 -
          (D.prof.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1 -
          (D.prof.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ ≤
        ‖(D.linOp ⟨ρX, hdom⟩).1‖ +
          ‖(D.prof.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1‖ +
          ‖(D.prof.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hB0_nn : 0 ≤ B0 := hB0.le
    have h1a : Mlin ≤ Mlin * P ^ 3 := le_mul_of_one_le_right hMlin h1_le_P3
    have h1 : Mlin * B0 ≤ Mlin * P ^ 3 * B0 := mul_le_mul_of_nonneg_right h1a hB0_nn
    have h2 : 3 * P ^ 2 * B0 ≤ 3 * P ^ 3 * B0 := by nlinarith only [hP2_le_P3, hB0_nn]
    have h3 : (0 : ℝ) ≤ P ^ 3 * B0 := by positivity
    linarith only [t1, hlin1, hVm_op, hBm_op, h1, h2, h3]
  have hcoer := norm_le_two_mul_hermOp_lamUnit D.ha D.hν1 D.hν2 (ouGen D.ha ⟨ρX.1, (Submodule.mem_prod.mp hdom).1⟩)
  rw [heq1] at hcoer
  linarith only [hcoer, htri]

/-- Bound `‖ouGen D.ha vDom‖` from `‖ρX‖ ≤ B0`, `‖D.linOp ⟨ρX, hdom⟩‖ ≤ Mlin * B0`,
and pointwise bounds on `D.prof.E`, `D.prof.F`. -/
private lemma ouGen_v_bound_of_linOp {ν β a P B0 Mlin : ℝ}
    (D : ProfileCoupledData ν β a) (hP1 : 1 ≤ P) (hB0 : 0 < B0) (hMlin : 0 ≤ Mlin)
    {ρX : H2Space a} (hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hρX : ‖ρX‖ ≤ B0) (hDlin : ‖D.linOp ⟨ρX, hdom⟩‖ ≤ Mlin * B0)
    (hE_le : ∀ x > 0, |D.prof.E x| ≤ 2 * P ^ 2)
    (hF_le : ∀ x > 0, |D.prof.F x| ≤ 12 * P ^ 3) :
    ‖ouGen D.ha ⟨ρX.2, (Submodule.mem_prod.mp hdom).2⟩‖ ≤ 2 * (Mlin + 40) * P ^ 3 * B0 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) D.hν1
  have hP0 : 0 < P := by linarith
  have hP2_le_P3 : P ^ 2 ≤ P ^ 3 := by nlinarith only [hP1]
  have h1_le_P3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hu_norm : ‖ρX.1‖ ≤ B0 := (norm_fst_le ρX).trans hρX
  have hv_norm : ‖ρX.2‖ ≤ B0 := (norm_snd_le ρX).trans hρX
  have hCm_op : ‖((D.prof.Cm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1‖ ≤ 4 * P ^ 2 * B0 :=
    (norm_mult_op_le_of_Ioi (by positivity) (D.prof.Cm hν0) (fun x hx => by
      change |ν⁻¹ * D.prof.E x| ≤ 4 * P ^ 2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [D.hν1]
      nlinarith only [hνinv, hE_le x hx, abs_nonneg (D.prof.E x)]) ρX.1).trans
      (mul_le_mul_of_nonneg_left hu_norm (by positivity))
  have hRm_op : ‖((D.prof.Rm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ ≤ 24 * P ^ 3 * B0 :=
    (norm_mult_op_le_of_Ioi (by positivity) (D.prof.Rm hν0) (fun x hx => by
      change |ν⁻¹ * D.prof.F x| ≤ 24 * P ^ 3
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [D.hν1]
      nlinarith only [hνinv, hF_le x hx, abs_nonneg (D.prof.F x)]) ρX.2).trans
      (mul_le_mul_of_nonneg_left hv_norm (by positivity))
  have hlin2 : ‖(D.linOp ⟨ρX, hdom⟩).2‖ ≤ Mlin * B0 := (norm_snd_le _).trans hDlin
  have hdef := profileCoupled_linOp_snd D hν0 ⟨ρX, hdom⟩
  have heq2 : ouGen D.ha ⟨ρX.2, (Submodule.mem_prod.mp hdom).2⟩ =
      (D.linOp ⟨ρX, hdom⟩).2 -
        ((D.prof.Cm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1 -
        ((D.prof.Rm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2 := by
    rw [hdef, ← add_assoc, sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  rw [heq2]
  have t1 : ‖(D.linOp ⟨ρX, hdom⟩).2 -
        ((D.prof.Cm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1 -
        ((D.prof.Rm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ ≤
      ‖(D.linOp ⟨ρX, hdom⟩).2‖ +
        ‖((D.prof.Cm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.1‖ +
        ‖((D.prof.Rm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) ρX.2‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hB0_nn : 0 ≤ B0 := hB0.le
  have h1a : Mlin ≤ Mlin * P ^ 3 := le_mul_of_one_le_right hMlin h1_le_P3
  have h1 : Mlin * B0 ≤ Mlin * P ^ 3 * B0 := mul_le_mul_of_nonneg_right h1a hB0_nn
  have h2 : 4 * P ^ 2 * B0 ≤ 4 * P ^ 3 * B0 := by nlinarith only [hP2_le_P3, hB0_nn]
  have h3 : (0 : ℝ) ≤ P ^ 3 * B0 := by positivity
  have h4 : (0 : ℝ) ≤ (Mlin + 40) * P ^ 3 * B0 := by positivity
  linarith only [t1, hlin2, hCm_op, hRm_op, h1, h2, h3, h4]

/-- Norm of `res : H2Space a` from a.e. real representatives `resU, resV` and their `x2Norm`. -/
private lemma norm_le_x2Norm_of_ae {a : ℝ} (ha : 0 < a) {res : H2Space a} {resU resV : ℝ → ℝ}
    (h1 : (res.1 : Lp ℂ 2 (ouMeasure a)) =ᵐ[ouMeasure a] fun x => (resU x : ℂ))
    (h2 : (res.2 : Lp ℂ 2 (ouMeasure a)) =ᵐ[ouMeasure a] fun x => (resV x : ℂ)) :
    ‖res‖ ≤ x2Norm a resU resV := by
  have hm1 : MemLp (fun x => (resU x : ℂ)) 2 (ouMeasure a) := (Lp.memLp res.1).ae_eq h1
  have hm2 : MemLp (fun x => (resV x : ℂ)) 2 (ouMeasure a) := (Lp.memLp res.2).ae_eq h2
  have heq : res = toX2 a resU resV := Prod.ext
    (by rw [toX2, R10.toLpOU_eq_of_memLp hm1]; apply Lp.ext; filter_upwards [h1, hm1.coeFn_toLp] with x a1 a2; rw [a1, a2])
    (by rw [toX2, R10.toLpOU_eq_of_memLp hm2]; apply Lp.ext; filter_upwards [h2, hm2.coeFn_toLp] with x a1 a2; rw [a1, a2])
  rw [heq]
  exact norm_toX2_le_x2Norm ha hm1 hm2

set_option maxHeartbeats 1600000 in
/-- **Elementary energy/Sobolev `y0FnNorm` bound for any `IsNegligible' Φ.PF C β ρu ρv`**:
works for ALL `ν ∈ (2/3, 1)` and ALL `C : CutsData` (no `KernelWindow` or `C.Kin` assumption!). -/
theorem y0FnNorm_of_IsNegligible'_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β, Φ.β₁ ≤ β → β₀ ≤ β →
        ∀ (ρu ρv : ℝ → ℝ), IsNegligible' Φ.PF C β ρu ρv →
          y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β) ρu ρv ≤
            N.eval (refA ν β) * (refP ν β) ^ (-(6 : ℝ)) := by
  have hν12 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν12, hν2.le⟩
  obtain ⟨_, Nψ, _, βc, _, hcen⟩ := central_bounds_final Φ hν1 hν2 C
  obtain ⟨_, _, _, cf, _, βph, _, _, hcf_pos, _, hph⟩ := profileHypH1_H9_final Φ C
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_fup, _, hfup⟩ := Dyn.V.profF_global_upper
  let Nlin : PosPoly := (PosPoly.linear 2 2 two_pos two_pos.le).add
    ((Nψ.pow 2).mul (PosPoly.linear 4 4 (by norm_num) (by norm_num)))
  let Nou : PosPoly := (Nlin.add (PosPoly.const 40 (by norm_num))).smulPos 2 two_pos
  let Nsob : PosPoly := (Nou.add (PosPoly.linear 1 1 one_pos zero_le_one)).smulPos 4 (by norm_num)
  let Nout : PosPoly := Nsob.add (PosPoly.const 4 (by norm_num))
  -- Asymptotic threshold so `C.M log P + |c₀| ≤ 0.2 * P` (hence `x ≤ 1.2 ≤ √2` on `stripSet P C.M`)
  let Nstrip : PosPoly := PosPoly.linear (|innerC0| + 1) (C.M + 1) (by positivity) (by linarith [C.hM_pos])
  obtain ⟨β_st0, hβ_st0⟩ := eventually_atTop.mp
    ((Nstrip.tendsto_eval_three_log_mul_rpow_neg one_pos).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)))
  let β_st : ℝ := max β_st0 (max β_cf 2)
  have hβ_st : ∀ β ≥ β_st, Nstrip.eval (refA ν β) * β ^ (-(1 : ℝ)) ≤ 1 / 5 := by
    intro β hβ
    have h1 := hβ_st0 β (le_trans (le_max_left _ _) hβ)
    have hCF' := hcf β (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ)) ν hνI
    have ha_le : refA ν β ≤ 3 * Real.log β := hCF'.halog
    have ha_nn : 0 ≤ refA ν β := by
      have : 50000 ≤ refA ν β := hCF'.ha; linarith
    have hpos_β : 0 < β := by linarith [le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ)]
    exact (mul_le_mul_of_nonneg_right (Nstrip.eval_mono ha_nn ha_le)
      (Real.rpow_nonneg hpos_β.le _)).trans h1
  let β_thr : ℝ := max (max (max Φ.β₁ βc) (max βph β_cf)) (max β_fup (max β_st 4))
  refine ⟨Nout, β_thr, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hge ρu ρv hNeg => ?_⟩
  have hL := (le_max_left _ _).trans hge
  have hR := (le_max_right _ _).trans hge
  have hβc : βc ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hL)
  have hβph : βph ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hL)
  have hβcf : β_cf ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hL)
  have hβfup : β_fup ≤ β := (le_max_left _ _).trans hR
  have hβst : β_st ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hR)
  have hβ4 : 4 ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hR)
  set a := refA ν β
  set P := refP ν β
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  have CF := hcf β hβcf ν hνI
  have hPH := hph β hβph
  have hC := hcen β hβ hβc
  have hFup := hfup ν hνI β hβfup
  have ha5 : 50000 ≤ a := CF.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ P := CF.hPb
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hsqP1 : 1 ≤ √P := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  have hH0 : 8 ≤ C.H0 := C.hH0
  -- Unpack `IsNegligible'` at `β` and `lamStar = a`
  obtain ⟨hρu_c2, hρv_c2, hNeg_all⟩ := hNeg
  obtain ⟨hm_ρu, hm_ρv, hdom, hlam_all⟩ := hNeg_all β hβ le_rfl
  obtain ⟨_, _, _, hres1_ae, hres2_ae, hNeg_bd⟩ := hlam_all a ⟨by linarith, by linarith⟩
  rw [div_self hP0.ne', Real.one_rpow, mul_one] at hNeg_bd
  set ρX : H2Space a := (R10.toLpOU a (fun x => (ρu x : ℂ)), R10.toLpOU a (fun x => (ρv x : ℂ)))
  set res : H2Space a := (a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩
  set resU : ℝ → ℝ := fun x => (ouRep D.ha res.1 |x|).re
  set resV : ℝ → ℝ := fun x => (ouRep D.ha res.2 |x|).re
  set B0 : ℝ := P ^ (-C.H0)
  have hB0_pos : 0 < B0 := Real.rpow_pos_of_pos hP0 _
  -- Extract `‖ρX‖ ≤ B0` and `‖res‖ ≤ B0`
  have hprep_ge : √P * x2Norm a resU resV ≤ prepFnNorm a P C.H C.Jsp C.Kout resU resV := by
    unfold prepFnNorm prepNorm x2Norm
    have h1 : 0 ≤ sSup ((fun x => |resU x| + |resV x|) '' Icc 0 3) :=
      Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : 0 ≤ P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |resU x|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P)) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _)
        (Real.sSup_nonneg fun _ ⟨x, hx, hy⟩ => hy ▸ mul_nonneg (by
          have hcut : -1 < 1 + (C.Kout * Real.log P - innerC0) / P := by
            have hKout0 : 0 ≤ C.Kout := by
              rw [C.hKout_eq]; have : 0 < C.Kin := by linarith [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
              linarith [abs_nonneg innerC0]
            have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
            have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
            have : -1 ≤ (C.Kout * Real.log P - innerC0) / P := by
              rw [le_div_iff₀ hP0]; nlinarith [le_abs_self innerC0]
            linarith
          exact Real.rpow_nonneg (by linarith [mem_Ici.mp hx]) _) (abs_nonneg _))
    have hsq_nn : 0 ≤ √P * x2Norm a resU resV := mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)
    linarith
  have hprep_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout resU resV :=
    le_trans (mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)) hprep_ge
  have hpin_nn : 0 ≤ P * |pinFnAt wPin ν β ρu ρv| := mul_nonneg hP0.le (abs_nonneg _)
  have hx2_ρ_le : √P * x2Norm a ρu ρv ≤ B0 := by linarith [hNeg_bd, hprep_nn, hpin_nn]
  have hρX_norm : ‖ρX‖ ≤ B0 := by
    have h1 : ‖ρX‖ ≤ x2Norm a ρu ρv := norm_toX2_le_x2Norm D.ha hm_ρu hm_ρv
    have h2 : x2Norm a ρu ρv ≤ √P * x2Norm a ρu ρv := le_mul_of_one_le_left (x2Norm_nonneg _ _ _) hsqP1
    linarith
  have hres_norm : ‖res‖ ≤ B0 := by
    have h1 : √P * x2Norm a resU resV ≤ B0 := by
      linarith [hNeg_bd, hprep_ge, hpin_nn, mul_nonneg (Real.sqrt_nonneg P) (x2Norm_nonneg a ρu ρv)]
    have h2 : x2Norm a resU resV ≤ B0 :=
      (le_mul_of_one_le_left (x2Norm_nonneg _ _ _) hsqP1).trans h1
    exact (norm_le_x2Norm_of_ae D.ha hres1_ae hres2_ae).trans h2
  -- Bound `‖D.linOp ⟨ρX, hdom⟩‖ ≤ Nlin.eval a * B0`
  have hNlin_eq : Nlin.eval a = 2 + 2 * a + Nψ.eval a ^ 2 * (4 + 4 * a) := by
    dsimp only [Nlin]; rw [PosPoly.eval_add, PosPoly.eval_linear, PosPoly.eval_mul,
      PosPoly.eval_pow, PosPoly.eval_linear]
  have hDlin_norm : ‖D.linOp ⟨ρX, hdom⟩‖ ≤ Nlin.eval a * B0 :=
    dlin_norm_of_artOp S hdom hB0_pos (Nψ.eval_nonneg ha0.le) hNlin_eq
      (by rw [Φ.centralRad_eq β hβ]; ring)
      (fun i hi => ⟨(hC.1 i hi).2.1, (hC.1 i hi).2.2⟩) hρX_norm hres_norm
  -- Pointwise bounds `|D.prof.E x| ≤ 2 P^2` and `|D.prof.F x| ≤ 12 P^3` on `x > 0`
  have hE_le : ∀ x > 0, |D.prof.E x| ≤ 2 * P ^ 2 := fun x hx => by
    rw [abs_of_nonneg (D.prof.hE0 x), D.hE_eq, ← profEvalE_eq_profE hx.le]
    unfold profEvalE
    have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β - profW ν β x at hd
    have hEm : Real.exp (refWmax canonK canonK' ν β) ≤ 2 * P ^ 2 := CF.hEmax
    exact (Real.exp_le_exp.mpr (by linarith)).trans hEm
  have hF_le : ∀ x > 0, |D.prof.F x| ≤ 12 * P ^ 3 := fun x hx => by
    rw [abs_of_nonneg (D.prof.hF0 x), congrFun D.hF_eq x, ← profEvalE_eq_profE hx.le,
      show asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) = profF ν β x by
        unfold profF; rw [max_eq_left hx.le, abs_of_pos hx]]
    by_cases hx2 : x ≤ 2
    · have hE2 : profEvalE ν β x ≤ 2 * P ^ 2 := by
        have := hE_le x hx
        rwa [abs_of_nonneg (D.prof.hE0 x), D.hE_eq, ← profEvalE_eq_profE hx.le] at this
      have hf2 := hFup.1 x hx.le
      have hf_le : profF ν β x ≤ 6 * P := by
        have hPβ : β ≤ P := CF.hPβ
        have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        have : 2 * β * (1 + x) ^ (1 / 4 : ℝ) ≤ 6 * P := by nlinarith
        exact hf2.2.trans this
      nlinarith [hE2, hf_le, hf2.1, Real.exp_pos (profW ν β x)]
    · have hgt : 2 ≤ x := le_of_not_ge hx2
      have h3 := (hPH.2.2.1.2 x hgt).2.2
      have h1 : Real.exp (-(cf * P)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hcf_pos, hP0])
      have h2 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h3' : profEvalE ν β x * profF ν β x ≤ 1 :=
        h3.trans (by nlinarith [h1, h2, Real.exp_pos (-(cf * P))])
      linarith [h3', one_le_pow₀ (n := 3) hP1]
  -- Extract `‖ouGen D.ha u‖` and `‖ouGen D.ha v‖` bounded by `Nou.eval a * P^3 * B0`
  have hμ_le : |D.prof.μ| ≤ P ^ 2 := by
    have hμ0 : 0 < refMu ν β := CF.hmu
    have hμP : refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := CF.hmuP
    have hβ_rpow : β ^ (1 - 1 / ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
        have : 1 ≤ 1 / ν := one_le_div hν0 |>.mpr hν2.le; linarith)
    have ha3_le : 16 * Real.exp 7 * a ^ 3 ≤ P ^ 3 := by
      have hexp3 : (a / 2) ^ 3 / 6 ≤ Real.exp (a / 2) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity) 4
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith [sq_nonneg (a / 2)]
      have hexpP : Real.exp (a / 2) ≤ P := CF.hexpP
      have ha3P : a ^ 3 ≤ 48 * P := by linarith
      have he7' : Real.exp 7 ≤ 2200 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h7]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 7).trans (by norm_num)
      have h1 : 16 * Real.exp 7 * a ^ 3 ≤ 16 * 2200 * (48 * P) := by nlinarith [ha3P, he7', Real.exp_pos 7]
      have hP_sq : (16 * 2200 * 48 : ℝ) ≤ P ^ 2 := by nlinarith [hP8]
      nlinarith [h1, hP_sq, hP0]
    have hμ_le_P2 : refMu ν β ≤ P ^ 2 := by
      have h1 : refMu ν β * P ≤ P ^ 3 := by
        have := mul_le_mul_of_nonneg_left hβ_rpow (by positivity : 0 ≤ 16 * Real.exp 7 * a ^ 3)
        linarith
      nlinarith [hP0]
    rw [D.hμ_eq]
    change |refMu ν β| ≤ P ^ 2
    rw [abs_of_pos hμ0]; exact hμ_le_P2
  let uDom : ouDomain D.ha := ⟨ρX.1, (Submodule.mem_prod.mp hdom).1⟩
  let vDom : ouDomain D.ha := ⟨ρX.2, (Submodule.mem_prod.mp hdom).2⟩
  have hu_norm : ‖(uDom : Lp ℂ 2 (ouMeasure a))‖ ≤ B0 := (le_max_left _ _).trans hρX_norm
  have hv_norm : ‖(vDom : Lp ℂ 2 (ouMeasure a))‖ ≤ B0 := (le_max_right _ _).trans hρX_norm
  have hNou_eval : Nou.eval a = 2 * (Nlin.eval a + 40) := by
    dsimp only [Nou]; rw [PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_const]
  have hou_u0 := ouGen_u_bound_of_linOp D hP1 hB0_pos (Nlin.eval_nonneg ha0.le)
    hdom hρX_norm hDlin_norm hE_le hF_le hμ_le
  have hou_v0 := ouGen_v_bound_of_linOp D hP1 hB0_pos (Nlin.eval_nonneg ha0.le)
    hdom hρX_norm hDlin_norm hE_le hF_le
  have hou_u : ‖ouGen D.ha uDom‖ ≤ Nou.eval a * P ^ 3 * B0 := by rw [hNou_eval]; exact hou_u0
  have hou_v : ‖ouGen D.ha vDom‖ ≤ Nou.eval a * P ^ 3 * B0 := by rw [hNou_eval]; exact hou_v0
  -- Sobolev bound via `conjRep_bound_of_ouGen`
  have hNsob_eval : Nsob.eval a = 4 * (Nou.eval a + (1 + a)) := by
    dsimp only [Nsob]; rw [PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_linear, one_mul]
  have hconj_bd : ∀ (w : ouDomain D.ha), ‖(w : Lp ℂ 2 (ouMeasure a))‖ ≤ B0 →
      ‖ouGen D.ha w‖ ≤ Nou.eval a * P ^ 3 * B0 →
      ∀ x ≥ 0, ‖conjRep D.ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ≤ Nsob.eval a * P ^ (3 / 4 : ℝ) * B0 :=
    fun w hw hou _ hx =>
      conjRep_bound_of_ouGen D.ha hP1 hB0_pos (Nou.eval_nonneg ha0.le) hNsob_eval w hw hou hx
  -- Bound `stripSupFn P C.M ρu ρv ≤ Nsob.eval a * P ^ (-6)`
  have hstrip_bd : stripSupFn P C.M ρu ρv ≤ Nsob.eval a * P ^ (-(6 : ℝ)) := by
    unfold stripSupFn
    refine Real.sSup_le ?_ (mul_nonneg (Nsob.eval_nonneg ha0.le) (Real.rpow_nonneg hP0.le _))
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hx.1
    -- On `stripSet P C.M`, `x ≤ 1 + (C.M log P + |c₀|) / P ≤ 1.2`, so `x^2 / 4 ≤ 1 / 2` and `exp(a x^2 / 4) ≤ P`
    have hx_le : x ≤ 6 / 5 := by
      have h1 := (abs_le.mp hx.2).2
      unfold etaCoord at h1
      have hst := hβ_st β hβst
      have hNst_ge : (|innerC0| + 1) + (C.M + 1) * a ≤ Nstrip.eval a := by
        dsimp only [Nstrip]; rw [PosPoly.eval_linear]
      have hnum : C.M * Real.log P - innerC0 ≤ Nstrip.eval a := by
        have hlogP : Real.log P ≤ a := CF.hlogP
        nlinarith only [neg_abs_le innerC0, C.hM_pos, hNst_ge, hlogP, ha0]
      have hdiv : (C.M * Real.log P - innerC0) / P ≤ 1 / 5 := by
        have h2 : Nstrip.eval a / P ≤ Nstrip.eval a * β ^ (-(1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith only [hβ4]) CF.hPβ) (Nstrip.eval_nonneg ha0.le)
        exact (div_le_div_of_nonneg_right hnum hP0.le).trans (h2.trans hst)
      have h3 : x - 1 ≤ (C.M * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith only [h1]
      linarith only [hdiv, h3]
    have hexp_le_P : Real.exp (a * x ^ 2 / 4) ≤ P := by
      have hx2 : x ^ 2 ≤ 2 := by nlinarith only [hx0, hx_le]
      have h1 : a * x ^ 2 / 4 ≤ a / 2 := by nlinarith only [hx2, ha0]
      exact (Real.exp_le_exp.mpr h1).trans CF.hexpP
    have hP_exp : P * P ^ (3 / 4 : ℝ) * B0 ≤ P ^ (-(6 : ℝ)) := by
      dsimp only [B0]
      have h1 : P * P ^ (3 / 4 : ℝ) * P ^ (-C.H0) = P ^ (1 + 3 / 4 + -C.H0) := by
        calc P * P ^ (3 / 4 : ℝ) * P ^ (-C.H0)
            = P ^ (1 : ℝ) * P ^ (3 / 4 : ℝ) * P ^ (-C.H0) := by rw [Real.rpow_one]
          _ = P ^ (1 + 3 / 4 : ℝ) * P ^ (-C.H0) := by rw [← Real.rpow_add hP0]
          _ = P ^ (1 + 3 / 4 + -C.H0) := by rw [← Real.rpow_add hP0]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH0])
    have hrep_u := ouRep_toLpOU_eq_of_continuous D.ha (hρu_c2.continuous) hm_ρu
      (mem_formDomain_of_ouDomain D.ha uDom) x hx0
    have hrep_v := ouRep_toLpOU_eq_of_continuous D.ha (hρv_c2.continuous) hm_ρv
      (mem_formDomain_of_ouDomain D.ha vDom) x hx0
    have hpt_u : |ρu x| ≤ Nsob.eval a * P ^ (-(6 : ℝ)) := by
      have hcu := hconj_bd uDom hu_norm hou_u x hx0
      have heq : ‖conjRep D.ha (uDom : Lp ℂ 2 (ouMeasure a)) x‖ =
          Real.exp (-(a * x ^ 2) / 4) * |ρu x| := by
        unfold conjRep
        rw [hrep_u, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [heq] at hcu
      have hmul := mul_le_mul_of_nonneg_left hcu (Real.exp_pos (a * x ^ 2 / 4)).le
      have hcan : Real.exp (a * x ^ 2 / 4) * (Real.exp (-(a * x ^ 2) / 4) * |ρu x|) = |ρu x| := by
        rw [← mul_assoc, ← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcan] at hmul
      calc |ρu x| ≤ Real.exp (a * x ^ 2 / 4) * (Nsob.eval a * P ^ (3 / 4 : ℝ) * B0) := hmul
        _ ≤ P * (Nsob.eval a * P ^ (3 / 4 : ℝ) * B0) :=
            mul_le_mul_of_nonneg_right hexp_le_P (by positivity [Nsob.eval_nonneg ha0.le])
        _ = Nsob.eval a * (P * P ^ (3 / 4 : ℝ) * B0) := by ring
        _ ≤ Nsob.eval a * P ^ (-(6 : ℝ)) := mul_le_mul_of_nonneg_left hP_exp (Nsob.eval_nonneg ha0.le)
    have hpt_v : |ρv x| ≤ Nsob.eval a * P ^ (-(6 : ℝ)) := by
      have hcv := hconj_bd vDom hv_norm hou_v x hx0
      have heq : ‖conjRep D.ha (vDom : Lp ℂ 2 (ouMeasure a)) x‖ =
          Real.exp (-(a * x ^ 2) / 4) * |ρv x| := by
        unfold conjRep
        rw [hrep_v, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [heq] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv (Real.exp_pos (a * x ^ 2 / 4)).le
      have hcan : Real.exp (a * x ^ 2 / 4) * (Real.exp (-(a * x ^ 2) / 4) * |ρv x|) = |ρv x| := by
        rw [← mul_assoc, ← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcan] at hmul
      calc |ρv x| ≤ Real.exp (a * x ^ 2 / 4) * (Nsob.eval a * P ^ (3 / 4 : ℝ) * B0) := hmul
        _ ≤ P * (Nsob.eval a * P ^ (3 / 4 : ℝ) * B0) :=
            mul_le_mul_of_nonneg_right hexp_le_P (by positivity [Nsob.eval_nonneg ha0.le])
        _ = Nsob.eval a * (P * P ^ (3 / 4 : ℝ) * B0) := by ring
        _ ≤ Nsob.eval a * P ^ (-(6 : ℝ)) := mul_le_mul_of_nonneg_left hP_exp (Nsob.eval_nonneg ha0.le)
    exact max_le hpt_u hpt_v
  -- Bound `a^(-1/4) * xNorm a (√E * ρu) ≤ 4 * P ^ (-6)`
  have hE_part : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(profEvalE ν β x) * ρu x) ≤
      4 * P ^ (-(6 : ℝ)) := by
    have ha_rpow : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have hmeas_E : AEStronglyMeasurable (fun x => profEvalE ν β x) (volume.restrict (Ioi 0)) := by
      have hae_E : (fun x => profEvalE ν β x) =ᵐ[volume.restrict (Ioi 0)] D.prof.E := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [profEvalE_eq_profE hx.le, ← D.hE_eq]
      exact D.prof.hE.aestronglyMeasurable.congr hae_E.symm
    have hxn_le : xNorm a (fun x => √(profEvalE ν β x) * ρu x) ≤ 2 * P * x2Norm a ρu ρv :=
      xNorm_sqrtE_mul_le hP0 hmeas_E (fun x _ => (Real.exp_pos _).le)
        (fun x hx => by
          have := hE_le x hx
          rwa [abs_of_nonneg (D.prof.hE0 x), D.hE_eq, ← profEvalE_eq_profE hx.le] at this)
        hρu_c2.continuous hm_ρu hm_ρv
    have hP_exp2 : 2 * P * B0 ≤ 4 * P ^ (-(6 : ℝ)) := by
      dsimp only [B0]
      have h1 : P * P ^ (-C.H0) = P ^ (1 + -C.H0) := by
        calc P * P ^ (-C.H0) = P ^ (1 : ℝ) * P ^ (-C.H0) := by rw [Real.rpow_one]
          _ = P ^ (1 + -C.H0) := by rw [← Real.rpow_add hP0]
      have h2 : P ^ (1 + -C.H0) ≤ P ^ (-(6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH0])
      linarith only [h1, h2, Real.rpow_pos_of_pos hP0 (-(6 : ℝ))]
    have hx2_le_B0 : x2Norm a ρu ρv ≤ B0 :=
      (le_mul_of_one_le_left (x2Norm_nonneg _ _ _) hsqP1).trans hx2_ρ_le
    calc a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(profEvalE ν β x) * ρu x)
        ≤ 1 * (2 * P * x2Norm a ρu ρv) :=
          mul_le_mul ha_rpow hxn_le (xNorm_nonneg _ _) zero_le_one
      _ = 2 * P * x2Norm a ρu ρv := one_mul _
      _ ≤ 2 * P * B0 := mul_le_mul_of_nonneg_left hx2_le_B0 (by positivity)
      _ ≤ 4 * P ^ (-(6 : ℝ)) := hP_exp2
  -- Combine strip and `√E` terms
  unfold y0FnNorm
  have hNout_eval : Nout.eval a = Nsob.eval a + 4 := by
    dsimp only [Nout]; rw [PosPoly.eval_add, PosPoly.eval_const]
  rw [hNout_eval, add_mul]
  exact add_le_add hstrip_bd hE_part

end NegligibleY0Bound

/-! ### Section 3: `|σ(Ḟ_a)| ≤ N(a)` Bound -/

section FaDotSigmaBound

/-- **Central pin-row bound on `Ḟ_a`**: `|S.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤ N(a)`,
combining `ExactFrameDrift.FaDot_norm_family` (`‖Ḟ_a‖ ≤ C a⁷ P`) with `central_bounds_final`
(`‖S.sigmaRow‖ ≤ Nσ(a) / P`). -/
theorem sigmaFn_faDot_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        |S.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤ N.eval a := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, hν2.le⟩
  obtain ⟨_, _, Nσ, βc, hβc_min, hcen⟩ := central_bounds_final Φ hν1 hν2 C
  obtain ⟨Cfa, βfa, hCfa, hFaDot⟩ := Exact.FaDot_norm_family
  let N : PosPoly := Nσ.mul (PosPoly.oneAddPow (Cfa + 1) (by linarith) 7)
  refine ⟨N, max βc βfa, hβc_min.trans (le_max_left _ _), fun β hβ hge => ?_⟩
  have hC := hcen β hβ ((le_max_left _ _).trans hge)
  have hF := hFaDot β ((le_max_right _ _).trans hge) ν hνI
  let a := refA ν β
  let P := refP ν β
  let S := Φ.PF.five β hβ
  have ha0 : 0 < a := (Φ.PF.coupled β hβ).ha
  have hP0 : 0 < P := S.hP_pos
  have hsig_eq : S.sigmaFn (refFaDotU ν β) (refFaDotV ν β) =
      (S.sigmaRow (Exact.refFaDotAt ν β a)).re := by
    unfold FiveModeData.sigmaFn FiveModeData.sigmaRow FiveModeData.psiFn Exact.refFaDotAt toX2
    simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    rfl
  dsimp only
  rw [hsig_eq]
  have hN_eval : N.eval a = Nσ.eval a * ((Cfa + 1) * (1 + a) ^ 7) := by
    dsimp only [N]; rw [PosPoly.eval_mul, PosPoly.eval_oneAddPow]
  rw [hN_eval]
  have ha7 : Cfa * a ^ 7 ≤ (Cfa + 1) * (1 + a) ^ 7 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ ha0.le (by linarith) 7) (by positivity) (by linarith)
  calc |(S.sigmaRow (Exact.refFaDotAt ν β a)).re|
      ≤ ‖S.sigmaRow (Exact.refFaDotAt ν β a)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖S.sigmaRow‖ * ‖Exact.refFaDotAt ν β a‖ := S.sigmaRow.le_opNorm _
    _ ≤ (Nσ.eval a / P) * (Cfa * a ^ 7 * P) :=
        mul_le_mul hC.2.1 hF (norm_nonneg _) (div_nonneg (Nσ.eval_nonneg ha0.le) hP0.le)
    _ = Nσ.eval a * (Cfa * a ^ 7) := by field_simp [hP0.ne']
    _ ≤ Nσ.eval a * ((Cfa + 1) * (1 + a) ^ 7) :=
        mul_le_mul_of_nonneg_left ha7 (Nσ.eval_nonneg ha0.le)

end FaDotSigmaBound


end ThermoBlowup.Dyn.Final.G
