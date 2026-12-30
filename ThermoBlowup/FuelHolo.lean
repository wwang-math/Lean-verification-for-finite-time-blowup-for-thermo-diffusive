/-
# Theorem `fuelv4:theorem`: the common pole decomposition with a holomorphic regular part on
`|z| < 2a - μ`

On the common space `X`, `(z - T_m)⁻¹ = z⁻¹P_f + R_m(z)` with `R_m` holomorphic on the whole disk
`|z| < 2a - μ` (the paper: "The same pole decomposition holds on `X`, with a holomorphic regular
part on `|z| < 2a - μ`"). Through a compact right inverse `R` of `s - T_m` (`s > 4K`),
`(z - T_m)⁻¹ = R(1 + (z - s)R)⁻¹` wherever `1 + (z - s)R` is invertible, which (Fredholm) is
exactly off the eigenvalues; inversion is holomorphic on the units of the Banach algebra of
operators. Near `Re z > -a/16` the regular part is the operator `R_m` of Theorem
`fuelcommonv4:resolvent`.
-/
import ThermoBlowup.FuelEquality

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### The resolvent through a right inverse -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ E}

/-- If `(s - T)R = I` on `D` and `1 + (z - s)R` is invertible, `u = R(1 + (z - s)R)⁻¹g` solves
`(z - T)u = g`. -/
lemma solve_of_unit (T : D → E) (R : E →L[ℂ] E) (s : ℂ) (hRmem : ∀ g, R g ∈ D)
    (hRinv : ∀ g, s • R g - T ⟨R g, hRmem g⟩ = g) (z : ℂ) (hU : IsUnit (1 + (z - s) • R))
    (g : E) :
    z • R (Ring.inverse (1 + (z - s) • R) g) -
      T ⟨R (Ring.inverse (1 + (z - s) • R) g), hRmem _⟩ = g := by
  set k := Ring.inverse (1 + (z - s) • R) g with hk
  have hAk : k + (z - s) • R k = g := by
    have := congrArg (fun A : E →L[ℂ] E => A g) (Ring.mul_inverse_cancel _ hU)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] at this
    exact this
  have h1 := hRinv k
  calc z • R k - T ⟨R k, hRmem k⟩ = (z - s) • R k + (s • R k - T ⟨R k, hRmem k⟩) := by
        rw [sub_smul]; abel
    _ = (z - s) • R k + k := by rw [h1]
    _ = g := by rw [← hAk]; abel

/-- A compact right inverse has no eigenvalue `(s - z)⁻¹` when `z` is not an eigenvalue of `T`. -/
lemma not_hasEigenvalue_of (T : D → E) (R : E →L[ℂ] E) (s : ℂ) (hRmem : ∀ g, R g ∈ D)
    (hRinv : ∀ g, s • R g - T ⟨R g, hRmem g⟩ = g) (z : ℂ) (hz' : s - z ≠ 0)
    (hnot : ∀ u : D, T u = z • (u : E) → (u : E) = 0) :
    ¬ Module.End.HasEigenvalue (R : Module.End ℂ E) (s - z)⁻¹ := by
  intro hev
  obtain ⟨g, hg⟩ := hev.exists_hasEigenvector
  have hRg : R g = (s - z)⁻¹ • g := hg.apply_eq_smul
  have hg' : g = (s - z) • R g := by
    rw [hRg, smul_smul, mul_inv_cancel₀ hz', one_smul]
  have hT : T ⟨R g, hRmem g⟩ = z • R g := by
    have h1 := hRinv g
    calc T ⟨R g, hRmem g⟩ = s • R g - g := by linear_combination (norm := module) (-1 : ℂ) • h1
      _ = s • R g - (s - z) • R g := by rw [← hg']
      _ = z • R g := by rw [sub_smul]; abel
  have h0 := hnot ⟨R g, hRmem g⟩ hT
  rw [show ((⟨R g, hRmem g⟩ : D) : E) = R g from rfl, hRg] at h0
  exact hg.2 ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hz'))

/-- **`1 + (z - s)R` is invertible off the eigenvalues** (Fredholm alternative). -/
lemma isUnit_of_not_eigen [CompleteSpace E] (T : D → E) (R : E →L[ℂ] E) (hR : IsCompactOperator R) (s : ℂ)
    (hRmem : ∀ g, R g ∈ D) (hRinv : ∀ g, s • R g - T ⟨R g, hRmem g⟩ = g) (z : ℂ)
    (hnot : ∀ u : D, T u = z • (u : E) → (u : E) = 0) : IsUnit (1 + (z - s) • R) := by
  by_cases hz : z = s
  · rw [hz, sub_self, zero_smul, add_zero]; exact isUnit_one
  · have hz' : s - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hμ'0 : (s - z)⁻¹ ≠ 0 := inv_ne_zero hz'
    have hres := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet hR hμ'0).resolve_left
      (not_hasEigenvalue_of T R s hRmem hRinv z hz' hnot)
    rw [spectrum.mem_resolventSet_iff] at hres
    have hc : -(z - s) * (s - z)⁻¹ = 1 := by
      rw [show -(z - s) = s - z by ring]; exact mul_inv_cancel₀ hz'
    have e : (1 : E →L[ℂ] E) + (z - s) • R =
        (-(z - s)) • (algebraMap ℂ (E →L[ℂ] E) (s - z)⁻¹ - R) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hc, one_smul, neg_smul,
        sub_neg_eq_add]
    rw [e, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (sub_ne_zero.mpr hz))).map
      (algebraMap ℂ (E →L[ℂ] E))).mul hres

/-- **The resolvent through a right inverse is holomorphic** where `1 + (z - s)R` is invertible. -/
lemma differentiableAt_res [CompleteSpace E] (R : E →L[ℂ] E) (s z : ℂ) (hU : IsUnit (1 + (z - s) • R)) :
    DifferentiableAt ℂ (fun w : ℂ => R * Ring.inverse (1 + (w - s) • R)) z := by
  have hA : DifferentiableAt ℂ (fun w : ℂ => (1 : E →L[ℂ] E) + (w - s) • R) z :=
    (differentiableAt_const _).add ((differentiableAt_id.sub_const s).smul_const R)
  have h1 : DifferentiableAt ℂ (@Ring.inverse (E →L[ℂ] E) _) (1 + (z - s) • R) :=
    differentiableAt_inverse hU
  have hI : DifferentiableAt ℂ (fun w : ℂ => Ring.inverse (1 + (w - s) • R)) z :=
    DifferentiableAt.comp (g := @Ring.inverse (E →L[ℂ] E) _) z h1 hA
  exact (differentiableAt_const R).mul hI

end Abstract

/-! ### The common realization -/

section Common

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K}

/-- **A holomorphic regular part on the disk `|z| < r`**: there is `f`, holomorphic on the disk and
equal to `R_m` on `Re z > -a/16`, such that for `0 < |z| < r` the unique solution of
`(z - T_m)u = g` is `u = z⁻¹P_fg + f(z)g`. -/
def CommonHyp.HoloRegular {μc : ℝ} {F : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (H : CommonHyp ha hν1 hν2 V hV hK0 hK μc F hvec) (r : ℝ) : Prop :=
  ∃ f : ℂ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
    DifferentiableOn ℂ f (Metric.ball 0 r) ∧
    (∀ z : ℂ, -(a / 16) < z.re → f z = H.Rm z) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → ∀ g : Lp ℂ 2 (ouMeasure a),
      ∃ hmem : z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) g + f z g ∈ ouDomain ha,
        z • (z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) g + f z g) -
            commonOp ha hν1 hν2 V hV hK0 hK ⟨_, hmem⟩ = g ∧
        ∀ u : ouDomain ha, z • (u : Lp ℂ 2 (ouMeasure a)) -
            commonOp ha hν1 hν2 V hV hK0 hK u = g →
          (u : Lp ℂ 2 (ouMeasure a)) =
            z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) g + f z g

/-- **The pole decomposition on `X` with a holomorphic regular part on `|z| < 2a - μ`**
(Theorem `fuelv4:theorem`). -/
theorem common_holomorphic_regular {μ μc : ℝ} {hb : 0 < a / ν} {Fn : ouDomain hb}
    {F : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (hVc : Continuous V)
    (H : CommonHyp ha hν1 hν2 V hV hK0 hK μc F hvec) : H.HoloRegular (2 * a - μ) := by
  obtain ⟨R, hRmem, hRc, -, hRinv⟩ := commonOp_compact_rightInv ha hν1 hν2 hV hK0 hK
    (s := 8 * K + 1) (by linarith) (by linarith)
  set s : ℂ := ((8 * K + 1 : ℝ) : ℂ) with hs
  set Res : ℂ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    fun w => R * Ring.inverse (1 + (w - s) • R) with hRes
  -- off the eigenvalues, `Res` is the resolvent
  have hnot : ∀ z ∈ Metric.ball (0 : ℂ) (2 * a - μ), z ≠ 0 →
      ∀ u : ouDomain ha, commonOp ha hν1 hν2 V hV hK0 hK u = z • (u : Lp ℂ 2 (ouMeasure a)) →
        (u : Lp ℂ 2 (ouMeasure a)) = 0 := by
    intro z hz hz0
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (commonOp_bijective_iff ha hν1 hν2 hV hK0 hK z).mp (common_no_pole Hn hVc z hz0 hz)
  have hunit : ∀ z ∈ Metric.ball (0 : ℂ) (2 * a - μ), z ≠ 0 → IsUnit (1 + (z - s) • R) :=
    fun z hz hz0 => isUnit_of_not_eigen (commonOp ha hν1 hν2 V hV hK0 hK) R hRc s hRmem hRinv z
      (hnot z hz hz0)
  have hsol : ∀ z, IsUnit (1 + (z - s) • R) → ∀ g, ∃ hm : Res z g ∈ ouDomain ha,
      z • Res z g - commonOp ha hν1 hν2 V hV hK0 hK ⟨Res z g, hm⟩ = g := fun z hU g =>
    ⟨hRmem _, solve_of_unit (commonOp ha hν1 hν2 V hV hK0 hK) R s hRmem hRinv z hU g⟩
  -- on the half-plane, `R_m = Res - z⁻¹P` (uniqueness in Theorem `fuelcommonv4:resolvent`)
  have hagree : ∀ w : ℂ, w ≠ 0 → -(a / 16) ≤ w.re → IsUnit (1 + (w - s) • R) →
      H.Rm w = Res w - w⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) := by
    intro w hw0 hw hU
    refine ContinuousLinearMap.ext fun g => ?_
    obtain ⟨hm, hs'⟩ := hsol w hU g
    obtain ⟨-, -, huniq⟩ := H.pole_decomposition w hw0 hw g
    have := huniq ⟨Res w g, hm⟩ hs'
    rw [H.Rm_eq w hw]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [show (((⟨Res w g, hm⟩ : ouDomain ha) : Lp ℂ 2 (ouMeasure a))) = Res w g from rfl] at this
    rw [this]; abel
  set f : ℂ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    fun z => if -(a / 16) < z.re then H.Rm z else Res z - z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) with hf
  have hf1 : ∀ z, -(a / 16) < z.re → f z = H.Rm z := fun z hz => by simp only [hf, if_pos hz]
  -- the value of `f` off the half-plane, and on the punctured disk
  have hf2 : ∀ z ∈ Metric.ball (0 : ℂ) (2 * a - μ), z ≠ 0 → f z = Res z - z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) := by
    intro z hz hz0
    by_cases hre : -(a / 16) < z.re
    · rw [hf1 z hre, hagree z hz0 hre.le (hunit z hz hz0)]
    · simp only [hf, if_neg hre]
  refine ⟨f, ?_, hf1, ?_⟩
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hre : -(a / 16) < z.re
    · have hev : f =ᶠ[𝓝 z] H.Rm := by
        have : {w : ℂ | -(a / 16) < w.re} ∈ 𝓝 z :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
        filter_upwards [this] with w hw
        exact hf1 w hw
      exact ((H.hasDerivAt_Rm z hre).differentiableAt).congr_of_eventuallyEq hev
    · have hz0 : z ≠ 0 := by
        intro h; rw [h, Complex.zero_re] at hre; exact hre (by linarith)
      have hev : f =ᶠ[𝓝 z] fun w => Res w - w⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) := by
        have h1 : Metric.ball (0 : ℂ) (2 * a - μ) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
        have h2 : {w : ℂ | w ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz0
        filter_upwards [h1, h2] with w hw hw0
        exact hf2 w hw hw0
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (differentiableAt_res R s z (hunit z hz hz0)).sub
        ((differentiableAt_inv hz0).smul_const (commonProj hvec (F : Lp ℂ 2 (ouMeasure a))))
  · intro z hz hz0 g
    have hfz := hf2 z hz hz0
    have hrep : z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) g + f z g = Res z g := by
      rw [hfz, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; abel
    obtain ⟨hm, hs'⟩ := hsol z (hunit z hz hz0) g
    refine ⟨by rw [hrep]; exact hm, ?_, ?_⟩
    · have e : (⟨z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) g + f z g, by rw [hrep]; exact hm⟩ : ouDomain ha) = ⟨Res z g, hm⟩ :=
        Subtype.ext hrep
      rw [e, hrep]; exact hs'
    · intro u hu
      have hinj := ((commonOp_bijective_iff ha hν1 hν2 hV hK0 hK z).mpr (hnot z hz hz0)).1
      have := @hinj u ⟨Res z g, hm⟩ (by simp only; rw [hu, hs'])
      rw [hrep, this]

end Common

/-! ### The constructed family -/

section Family

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `fuelv4:theorem` on the common space for the constructed family**: for every
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, the common-weight realization at the matching
zero has the pole decomposition `(z - T_m)⁻¹ = z⁻¹P_f + R_m(z)` with `R_m` holomorphic on the whole
disk `|z| < 2a - μ` (and equal there, on `Re z > -a/16`, to the regular resolvent of Theorem
`fuelcommonv4:resolvent`). -/
theorem fuelv4_common_holo_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (hEc : Continuous (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEc.measurable) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        H.HoloRegular (2 * (mZero K K' β ν).2.2.2.1 -
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨Cf, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βe, -, henv⟩ := core_envelope_family hF
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  obtain ⟨-, -, βc, hc⟩ := core_family hF
  refine ⟨max (max (max βZ βA) (max βF βe)) (max (max βr βI) (max βN (max βc 16400))), ?_⟩
  intro β hβ ν hν
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβZ, hβA⟩, hβF, hβe⟩, ⟨hβr, hβI⟩, hβN, hβc, hβ16⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ha, hEc, KE, hEK, hcn, hode, hpos, hμ0, hμ20⟩ :=
    profile_data_at hν (hA β hβA ν hν _ hy hy0) (hI β hβI ν hν) hy hβ16
      (fun x hx => ((henv β hβe ν hν).2 x hx).2) (fun x hx => ((hFa β hβF ν hν).1 x hx).1)
      (hr β hβr ν hν) (hN β hβN ν hν).1
  have hν0 : 0 < ν := by linarith [hν.1]
  have Hn := fuelHyp_of_profile ha hν0 hμ0.le (by linarith) hEc.measurable
    (profE_nonneg K K' β ν _) hEK hcn hode (fun x hx => hpos x hx.le)
  have H := commonHyp_of_profile ha hν.1 hν.2 hEc.measurable (profE_nonneg K K' β ν _) hEK hcn
    hode hμ20 (fun x hx => hpos x hx.le) (hc β hβc ν hν)
  exact ⟨ha, hEc, KE, hEK, hcn, H, common_holomorphic_regular Hn (continuous_const.sub hEc) H⟩

end Family

end ThermoBlowup
