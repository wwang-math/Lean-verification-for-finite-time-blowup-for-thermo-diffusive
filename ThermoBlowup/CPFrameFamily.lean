/-
Copyright (c) 2026. All rights reserved.

**Lemma `centralprojv4:frame` (the frame multiplier with its residue separated) for the
constructed family.**

* `frameD_commonProj_eq`: the double pole `DP_f = -P_tEP_f` (equation `centralprojv4:doublepole`),
  from the null vector `TF = 0` with `V = μ - E`.
* `norm_op_frameD_le`: `‖√rDu‖ ≤ ‖√rh₀‖‖Du‖`.
* `centralprojv4_frame_family`: the exact decomposition `B_z = B_z^{reg} + D/z` on
  `0 < |z| ≤ a/32` with the regular bounds, together with `DP_f = -P_tEP_f`,
  `‖DP_f‖ ≤ 4C₁a(a + 4)/P_*` and `‖√rDP_f‖ ≤ √(2a)·4C₁a(a + 4)/P_*`, from the exact reaction
  mass `∫mEf = 2aνC₀²`, the Gaussian closeness `‖F - βνC₀h₀‖ ≤ βνC₀/2` (so `‖F‖ ≥ βνC₀/2`) and
  `P_* ≤ (a + 4)β`.
-/
import ThermoBlowup.CPCentralProj
import ThermoBlowup.AmpGamma
import ThermoBlowup.ActualB13

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FrameAbstract

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

/-- **The double pole** `DP_f = -P_tEP_f` (equation `centralprojv4:doublepole`) for `V = μ - E`. -/
theorem frameD_commonProj_eq (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    {E : ℝ → ℝ} (hEm : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE)
    (hVE : ∀ x, V x = μ - E x) {φ : ℝ → ℝ}
    (hφ : ((F : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ)) :
    (frameD ha ν μ).comp (commonProj hvec (F : 𝓗)) =
      -((thermProj ha).comp ((mulOp E hEm hKE0 hKE).comp (commonProj hvec (F : 𝓗)))) := by
  have hnull := frameD_null ha hν1 hν2 V hV hK0 hK μ F H.hF
  have hcoef : ⟪(hermiteBasis ha 0 : 𝓗), mulOp V hV hK0 hK (F : 𝓗)⟫_ℂ -
      (μ : ℂ) * ⟪(hermiteBasis ha 0 : 𝓗), (F : 𝓗)⟫_ℂ =
      (((∫ x in Ioi 0, ouW a x * (-(E x * φ x))) / hermC a 0 : ℝ) : ℂ) := by
    rw [← inner_smul_right, ← inner_sub_right]
    apply inner_h0_of_ae ha
    filter_upwards [Lp.coeFn_sub (mulOp V hV hK0 hK (F : 𝓗)) ((μ : ℂ) • (F : 𝓗)),
      mulOp_ae V hV hK0 hK (F : 𝓗), Lp.coeFn_smul (μ : ℂ) (F : 𝓗), hφ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, hVE x, smul_eq_mul]
    push_cast; ring
  have hE : ⟪(hermiteBasis ha 0 : 𝓗), mulOp E hEm hKE0 hKE (F : 𝓗)⟫_ℂ =
      (((∫ x in Ioi 0, ouW a x * (E x * φ x)) / hermC a 0 : ℝ) : ℂ) := by
    apply inner_h0_of_ae ha
    filter_upwards [mulOp_ae E hEm hKE0 hKE (F : 𝓗), hφ] with x h1 h2
    rw [h1, h2]; push_cast; ring
  have hneg : ∫ x in Ioi 0, ouW a x * (-(E x * φ x)) = -∫ x in Ioi 0, ouW a x * (E x * φ x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [hcoef, hneg] at hnull
  ext1 g
  simp only [ContinuousLinearMap.comp_apply, neg_apply]
  rw [commonProj_apply, map_smul, map_smul, map_smul, hnull, thermProj_apply,
    HilbertBasis.repr_apply_apply, hE, smul_smul, smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring

/-- `‖√rDu‖ ≤ ‖√rh₀‖‖Du‖`: the range of `D` is spanned by `h₀`. -/
lemma norm_op_frameD_le (Sr : Mult) (u : 𝓗) :
    ‖(Sr.op (frameD ha ν μ u) : 𝓗)‖ ≤ ‖(Sr.op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖ * ‖frameD ha ν μ u‖ := by
  rw [frameD_apply, map_smul, norm_smul, norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one,
    mul_comm]

end FrameAbstract

section FrameFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- The arithmetic of the double pole: `(C₁/‖F‖)(2aνC₀) ≤ 4aC₁/β ≤ 4a(a + 4)C₁/P_*` from
`‖F‖ ≥ βνC₀/2` and `P_* ≤ (a + 4)β`. -/
lemma frame_pole_arith {a ν β C₀ C₁ nF Ps : ℝ} (ha : 0 < a) (hν : 0 < ν) (hβ : 0 < β) (hC₀ : 0 < C₀)
    (hC₁ : 0 ≤ C₁) (hnF : β * ν * C₀ / 2 ≤ nF) (hPs : 0 < Ps) (hPβ : Ps ≤ (a + 4) * β) :
    C₁ / nF * (ν * (2 * a * C₀ ^ 2) / C₀) ≤ 4 * C₁ * a * (a + 4) / Ps := by
  have hnF0 : 0 < nF := lt_of_lt_of_le (by positivity) hnF
  have e : ν * (2 * a * C₀ ^ 2) / C₀ = 2 * a * ν * C₀ := by field_simp
  rw [e]
  have h1 : C₁ / nF ≤ C₁ / (β * ν * C₀ / 2) := div_le_div_of_nonneg_left hC₁ (by positivity) hnF
  have h2 : C₁ / (β * ν * C₀ / 2) * (2 * a * ν * C₀) = 4 * a * C₁ / β := by
    field_simp; ring
  have h3 : 4 * a * C₁ / β ≤ 4 * C₁ * a * (a + 4) / Ps := by
    rw [div_le_div_iff₀ hβ hPs]
    have : 4 * a * C₁ * Ps ≤ 4 * a * C₁ * ((a + 4) * β) :=
      mul_le_mul_of_nonneg_left hPβ (by positivity)
    nlinarith
  calc C₁ / nF * (2 * a * ν * C₀) ≤ C₁ / (β * ν * C₀ / 2) * (2 * a * ν * C₀) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 4 * a * C₁ / β := h2
    _ ≤ 4 * C₁ * a * (a + 4) / Ps := h3

set_option maxHeartbeats 4000000 in
/-- **Lemma `centralprojv4:frame` for the constructed family**: for fixed `ν ∈ [1/2, 1]` and all
large `β`, with the profile at the matching zero (`F = f`, `E = e^w`, `μ`, the left null vector
`h = fm_ν/m` and `P_f = h⟨·⟩F/⟨h, F⟩`): on `0 < |z| ≤ a/32` the frame multiplier
`B_z = Γ_z(z - 𝒜_ν - μ)` has the exact decomposition `B_z = B_z^{reg} + D/z` with
`‖B_z^{reg}‖ ≤ 4`, `B_z^{reg}h₀ = h₀` (`B_z^{reg}1 = 1`), `‖(B_z^{reg}u)'‖ ≤ 4‖u'‖` and
`z ↦ B_z^{reg}` analytic at `0`; moreover `DP_f = -P_tEP_f` and
`‖DP_f‖ ≤ N(a)/P`, `‖√rDP_f‖ ≤ N(a)/P` (`r = Ef/ν`, `P = P_*(a)`, `N(a) = 4C₁√(2a)a(a + 4)`). -/
theorem centralprojv4_frame_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (_ : CommonHyp ha hν1 hν2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν1 hν2 hcn))
        (Sr : Mult),
        (∀ x, Sr.f x = √(ν⁻¹ * (profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)))) ∧
        (∀ z : ℂ, ∀ hz0 : z ≠ 0, ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 →
          ∃ hre : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re,
            frameB ha hre hz0 ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) =
              frameBreg ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) z +
                z⁻¹ • frameD ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) ∧
            ‖frameBreg ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) z‖ ≤ 4 ∧
            frameBreg ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) z
              (hermiteBasis ha 0) = hermiteBasis ha 0 ∧
            (∀ u ∈ formDomain ha,
              frameBreg ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) z u ∈
                formDomain ha ∧
              formNormSq ha (frameBreg ha ν
                (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) z u) ≤
                16 * formNormSq ha u) ∧
            AnalyticAt ℂ (frameBreg ha ν
              (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)) 0) ∧
        (frameD ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)).comp
            (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)) =
          -((thermProj ha).comp ((mulOp (profE K K' β ν (mZero K K' β ν)) hEm
            ((profE_nonneg K K' β ν _ 0).trans (hEK 0))
            (fun x => by rw [abs_of_nonneg (profE_nonneg K K' β ν _ x)]; exact hEK x)).comp
            (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)))) ∧
        ‖(frameD ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)).comp
            (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha))‖ ≤
          4 * C₁ * (mZero K K' β ν).2.2.2.1 * ((mZero K K' β ν).2.2.2.1 + 4) /
            Pstar (mZero K K' β ν).2.2.2.1 ∧
        ‖(Sr.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
            ((frameD ha ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)).comp
              (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)))‖ ≤
          √(2 * (mZero K K' β ν).2.2.2.1) *
            (4 * C₁ * (mZero K K' β ν).2.2.2.1 * ((mZero K K' β ν).2.2.2.1 + 4) /
              Pstar (mZero K K' β ν).2.2.2.1) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨Cg, hCg0, β₅, -, hclose⟩ := gauss_close_family hF
  obtain ⟨β₆, hmassF⟩ := reaction_mass_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨L₆, hL₆⟩ := eventually_pow_le_exp_half 16 (c := 4 * Cg ^ 2 + 1) (by positivity)
  obtain ⟨β₇, hβ₇⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2⟩).eventually_ge_atTop (max L₆ 1))
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = √(12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁def]; exact Real.sqrt_nonneg _
  refine ⟨C₁, hC₁0, max (max (max β₃ β₅) (max β₆ βZ)) (max (max βA βr) β₇), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₃, hβ₅⟩, hβ₆, hβZ⟩, ⟨hβA, hβr⟩, hβ₇'⟩ := hβ
  obtain ⟨ha, hEm, KE, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have Fa := hA β hβA ν hνI _ hy hy0
  have haL : max L₆ 1 ≤ (mZero K K' β ν).2.2.2.1 := hβ₇ β hβ₇'
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) haL
  have hL₆a : L₆ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) haL
  have hβ0 : 0 < β := Fa.hβ
  -- the coupled profile `(E, Ef, μ)` and its multiplier `√r`
  have hFm : Measurable fun x => profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0) :=
    hEm.mul (continuous_ext0 hcn.cont0).measurable
  have hF0 : ∀ x, 0 ≤ profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0) := fun x =>
    mul_nonneg (profE_nonneg K K' β ν _ x) (Fa.fpos _ (le_max_right x 0)).le
  have hFb : ∀ x, profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0) ≤
      100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := fun x => by
    have h := hr β hβr ν hνI (max x 0) (le_max_right x 0)
    have e : profE K K' β ν (mZero K K' β ν) x =
        Real.exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) := rfl
    rw [e]; exact h
  set Pr : CoupledProfile := ⟨profE K K' β ν (mZero K K' β ν),
    fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0),
    mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1, hEm, hFm, KE,
    100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2, profE_nonneg K K' β ν _, hEK, hF0, hFb⟩ with hPrdef
  have hPE : Pr.E = profE K K' β ν (mZero K K' β ν) := rfl
  have hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0) := fun x => rfl
  obtain ⟨hmi, hm⟩ := family_mass_Sr Pr hν0 ha hPF (hmassF β hβ₆ ν hνI).1 (hmassF β hβ₆ ν hνI).2.1
  have hEφ := family_mass_E Pr hν0 hPE hPF hm
  refine ⟨ha, hEm, KE, hEK, hcn, H, Pr.Sr hν0, fun x => rfl, ?_, ?_, ?_⟩
  · -- the frame split
    intro z hz0 hz
    have hμ0 : 0 ≤ mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 := Fa.hμ.1.le
    have hμa : mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤
        (mZero K K' β ν).2.2.2.1 := by
      have := H.hμ; linarith
    exact centralprojv4_frame ha hν1 hν2 hμ0 hμa hz0 hz
  · -- the identity `DP_f = -P_tEP_f`
    exact frameD_commonProj_eq H hEm _ _ (fun x => rfl)
      (memLp_complex (hcn.memLp0 ha)).coeFn_toLp
  · -- the bounds
    set a := (mZero K K' β ν).2.2.2.1 with hadef
    have hC₀ := hermC_pos ha 0
    have hPf' : ‖commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)‖ ≤ C₁ := by
      rw [hC₁def]; exact hPf
    -- `‖F‖ ≥ βνC₀/2`
    have hk0 : 0 < β * ν := by positivity
    obtain ⟨-, -, hcl⟩ := hclose β hβ₅ ν hνI
    have hcl1 := close_scaled hk0 (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hcl)
    have hFd : ((hcn.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => (asmF K K' β ν (mZero K K' β ν) x : ℂ) := (memLp_complex (hcn.memLp0 ha)).coeFn_toLp
    obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
    have hPst0 : 0 < Pstar a := lt_of_lt_of_le (by positivity) hPlo
    have hη0 : 0 ≤ Cg * a ^ 8 / Real.sqrt (Pstar a) := by positivity
    have hη := eta_small ha1 hCg0 hPlo (hL₆ _ hL₆a)
    have hn₀ := norm_sub_const_le ha _ hFd hk0.le hη0 hcl1
    have hnF := norm_F_lower ha _ hk0.le hn₀ hη
    have hPβ : Pstar a ≤ (a + 4) * β := by
      have h := (abs_le.mp Fa.hPβ).2
      linarith
    have harith := frame_pole_arith ha hν0 hβ0 hC₀ hC₁0 hnF hPst0 hPβ
    -- the double pole
    have hDP : ∀ g, ‖frameD ha ν (mMu K ν a (mZero K K' β ν).2.2.1)
        (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha) g)‖ ≤
        4 * C₁ * a * (a + 4) / Pstar a * ‖g‖ := by
      intro g
      have h := frameD_commonProj_le H (E := profE K K' β ν (mZero K K' β ν))
        (fun x => rfl) hFd g
      rw [hPE] at hEφ
      rw [hEφ, abs_of_nonneg (by positivity)] at h
      refine h.trans ?_
      have h3 : ‖commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)‖ /
          ‖(hcn.toH ha : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁ / ‖(hcn.toH ha : Lp ℂ 2 (ouMeasure a))‖ :=
        div_le_div_of_nonneg_right hPf' (norm_nonneg _)
      have hX : 0 ≤ ν * (2 * a * hermC a 0 ^ 2) / hermC a 0 := by positivity
      calc ‖commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha)‖ /
            ‖(hcn.toH ha : Lp ℂ 2 (ouMeasure a))‖ * (ν * (2 * a * hermC a 0 ^ 2) / hermC a 0) *
            ‖g‖ ≤ C₁ / ‖(hcn.toH ha : Lp ℂ 2 (ouMeasure a))‖ *
              (ν * (2 * a * hermC a 0 ^ 2) / hermC a 0) * ‖g‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hX) (norm_nonneg g)
        _ ≤ 4 * C₁ * a * (a + 4) / Pstar a * ‖g‖ :=
            mul_le_mul_of_nonneg_right harith (norm_nonneg g)
    have hN0 : 0 ≤ 4 * C₁ * a * (a + 4) / Pstar a := by
      have : (0 : ℝ) ≤ a := by linarith
      positivity
    have hop : ‖(frameD ha ν (mMu K ν a (mZero K K' β ν).2.2.1)).comp
        (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha))‖ ≤ 4 * C₁ * a * (a + 4) / Pstar a :=
      ContinuousLinearMap.opNorm_le_bound _ hN0 fun g => hDP g
    refine ⟨hop, ?_⟩
    -- `‖√rh₀‖ ≤ √(2a)`
    have hsr := sr_hermite_zero_le ha (Pr.Sr hν0) hmi (le_of_eq hm)
    have hsr' : ‖((Pr.Sr hν0).op (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) :
        Lp ℂ 2 (ouMeasure a))‖ ≤ √(2 * a) := by
      refine hsr.trans (le_of_eq ?_)
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hC₀.le]
      field_simp
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    refine (norm_op_frameD_le (Pr.Sr hν0) _).trans ?_
    calc ‖((Pr.Sr hν0).op (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) : Lp ℂ 2 (ouMeasure a))‖ *
          ‖frameD ha ν (mMu K ν a (mZero K K' β ν).2.2.1)
            (commonProj (nullH ha hν1 hν2 hcn) (hcn.toH ha) g)‖ ≤
          √(2 * a) * (4 * C₁ * a * (a + 4) / Pstar a * ‖g‖) :=
          mul_le_mul hsr' (hDP g) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = √(2 * a) * (4 * C₁ * a * (a + 4) / Pstar a) * ‖g‖ := by ring

end FrameFamily

end ThermoBlowup
