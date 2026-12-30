/-
# Theorem `fuelcommonv4:resolvent` for the constructed family

For every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, the reference profile at the
matching zero (`f = asmF`, `E = e^w`, `μ = μ_K(a, z)`) satisfies the hypotheses `CommonHyp` of the
common-weight scalar resolvent theorem: `f` is a positive classical Neumann function of
polynomial growth (from `|xf'| ≤ 30P(1 + x)`, the envelope `f ≤ βν(1 + x)^{1/4}` and
`e^wf ≤ 100νP²`), `0 ≤ E` is continuous and bounded (`e^w ≤ 6P²/ξ²` on the hot half-line),
`μ ≤ 410(a_c + 1)/β ≤ a/20`, and `C_h ≤ 2` (Lemma `fuelcommonv4:core`, `core_family`).
Hence all conclusions of Theorem `fuelcommonv4:resolvent` hold for the constructed family.
-/
import ThermoBlowup.FuelCommonProfile
import ThermoBlowup.CoreFamily
import ThermoBlowup.FaFamily
import ThermoBlowup.GeomPrepFamily
import ThermoBlowup.FluxFamily

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The reaction coefficient `E = e^w` of the profile at the parameter `y` (continued by `E(0)`
to `x < 0`). -/
noncomputable def profE (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (x : ℝ) : ℝ :=
  exp (asmW K K' β ν y (max x 0))

/-- `f'' = (axf' - (μ - e^w)f)/ν` for the profile at the parameter `y`. -/
noncomputable def profF2 (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (x : ℝ) : ℝ :=
  (y.2.2.2.1 * x * asmF' K K' β ν y x -
    (mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν

lemma profE_nonneg (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (x : ℝ) : 0 ≤ profE K K' β ν y x :=
  (exp_pos _).le

set_option maxHeartbeats 4000000 in
/-- **The profile at a matching zero**, from the regional facts (`AsmFacts`, `InputFacts`) and the
family bounds (the envelope `f ≤ βν(1 + x)^{1/4}`, `|xf'| ≤ 30P(1 + x)`, `e^wf ≤ 100νP²`,
`f'(0) = 0`): `f` is a positive classical Neumann function of polynomial growth solving
`νf'' - axf' + (μ - E)f = 0`, `E = e^w` is continuous and bounded, and `0 < μ ≤ a/20`. -/
theorem profile_data_at {β ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {y : V5} (F : AsmFacts K K' β ν y)
    (I : InputFacts K K' β ν) (hy : y ∈ (matchData K K' β ν).box) (hβ16 : 16400 ≤ β)
    (henv : ∀ x, 0 ≤ x → asmF K K' β ν y x / (β * ν) ≤ (1 + x) ^ (1 / 4 : ℝ))
    (hxf' : ∀ x, 0 ≤ x → |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x))
    (hreact : ∀ x, 0 ≤ x →
      exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2)
    (hneu : asmF' K K' β ν y 0 = 0) :
    ∃ (_ : 0 < y.2.2.2.1) (_ : Continuous (profE K K' β ν y)) (KE : ℝ)
      (_ : ∀ x, profE K K' β ν y x ≤ KE)
      (_ : ClassicalNeumann (asmF K K' β ν y) (asmF' K K' β ν y) (profF2 K K' β ν y)),
      (∀ x, 0 < x → ν * profF2 K K' β ν y x - y.2.2.2.1 * x * asmF' K K' β ν y x +
        (mMu K ν y.2.2.2.1 y.2.2.1 - profE K K' β ν y x) * asmF K K' β ν y x = 0) ∧
      (∀ x, 0 ≤ x → 0 < asmF K K' β ν y x) ∧
      0 < mMu K ν y.2.2.2.1 y.2.2.1 ∧ mMu K ν y.2.2.2.1 y.2.2.1 ≤ y.2.2.2.1 / 20 := by
  have hβ0 : 0 < β := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨-, -, hz, ha', -, -⟩ := I.box_mem hy
  have ha50 : 50000 ≤ y.2.2.2.1 := F.ha
  have ha : 0 < y.2.2.2.1 := by linarith
  have hP : 10 ^ 8 ≤ Pstar y.2.2.2.1 := F.hPb
  -- continuity
  have hfc : ∀ ξ, 0 ≤ ξ → ContinuousAt (asmF K K' β ν y) ξ := fun ξ hξ =>
    (F.ode ξ hξ).1.continuousAt
  have hf'c : ∀ ξ, 0 ≤ ξ → ContinuousAt (asmF' K K' β ν y) ξ := fun ξ hξ =>
    (F.ode ξ hξ).2.1.continuousAt
  have hwc : ∀ ξ, 0 ≤ ξ → ContinuousAt (asmW K K' β ν y) ξ := fun ξ hξ =>
    (F.ode ξ hξ).2.2.1.continuousAt
  -- the reaction coefficient
  have hEc : Continuous (profE K K' β ν y) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 : ContinuousAt (fun x : ℝ => max x 0) x :=
      (continuous_id'.max continuous_const).continuousAt
    have h2 : ContinuousAt (asmW K K' β ν y) (max x 0) := hwc _ (le_max_right _ _)
    have h3 := h2.comp (f := fun t : ℝ => max t 0) h1
    simp only [Function.comp_def] at h3
    unfold profE
    exact h3.rexp
  have hEm : Measurable (profE K K' β ν y) := hEc.measurable
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := aR β y)).exists_bound_of_continuousOn
    (f := fun x => exp (asmW K K' β ν y x)) (fun x hx => (hwc x hx.1).rexp.continuousWithinAt)
  have hB0 : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ 0 ⟨le_rfl, by linarith [F.hR1]⟩)
  have hEK : ∀ x, profE K K' β ν y x ≤ B₂ + 6 * Pstar y.2.2.2.1 ^ 2 := by
    intro x
    unfold profE
    have ht0 : 0 ≤ max x 0 := le_max_right _ _
    rcases le_or_gt (max x 0) (aR β y) with htR | htR
    · have := hB₂ (max x 0) ⟨ht0, htR⟩
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
      have : 0 ≤ 6 * Pstar y.2.2.2.1 ^ 2 := by positivity
      linarith
    · have h1 := (F.hotE (max x 0) htR.le).2
      have hR1 := F.hR1
      have ht1 : 1 ≤ (max x 0) ^ 2 := by nlinarith
      have h2 : 6 * Pstar y.2.2.2.1 ^ 2 / (max x 0) ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 :=
        div_le_self (by positivity) ht1
      linarith
  -- the derivative on `[0, 1]`
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := asmF' K K' β ν y) (fun x hx => (hf'c x hx.1).continuousWithinAt)
  -- the pointwise bounds
  have hμ0 := F.hμ
  have hfle : ∀ x, 0 < x → |asmF K K' β ν y x| ≤ β * (1 + x) := by
    intro x hx
    have h2 := henv x hx.le
    have hβν : 0 < β * ν := by positivity
    have hf0 : 0 < asmF K K' β ν y x := F.fpos x hx.le
    rw [abs_of_pos hf0]
    rw [div_le_iff₀ hβν] at h2
    have h3 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + x := Real.rpow_one _
    have hν1 := hν.2
    calc asmF K K' β ν y x ≤ (1 + x) ^ (1 / 4 : ℝ) * (β * ν) := h2
      _ ≤ (1 + x) * (β * 1) := by
          apply mul_le_mul h3 (mul_le_mul_of_nonneg_left hν1 hβ0.le) (by positivity) (by linarith)
      _ = β * (1 + x) := by ring
  have hf'le : ∀ x, 0 < x → |asmF' K K' β ν y x| ≤ (|B₁| + 30 * Pstar y.2.2.2.1) * (1 + x) := by
    intro x hx
    have hP0 : 0 ≤ 30 * Pstar y.2.2.2.1 := by positivity
    rcases le_or_gt x 1 with hx1 | hx1
    · have := hB₁ x ⟨hx.le, hx1⟩
      rw [Real.norm_eq_abs] at this
      have h1 : |asmF' K K' β ν y x| ≤ |B₁| := this.trans (le_abs_self _)
      nlinarith [abs_nonneg B₁]
    · have h1 := hxf' x hx.le
      rw [abs_mul, abs_of_pos hx] at h1
      have h2 : |asmF' K K' β ν y x| ≤ x * |asmF' K K' β ν y x| := by
        nlinarith [abs_nonneg (asmF' K K' β ν y x)]
      nlinarith [abs_nonneg B₁]
  have hf2le : ∀ x, 0 < x → |profF2 K K' β ν y x| ≤
      (60 * y.2.2.2.1 * Pstar y.2.2.2.1 + 2 * mMu K ν y.2.2.2.1 y.2.2.1 * β +
        200 * Pstar y.2.2.2.1 ^ 2) * (1 + x) := by
    intro x hx
    unfold profF2
    have hμp : 0 < mMu K ν y.2.2.2.1 y.2.2.1 := hμ0.1
    have hf0 : 0 < asmF K K' β ν y x := F.fpos x hx.le
    have he0 : 0 < exp (asmW K K' β ν y x) := exp_pos _
    have h1 := hxf' x hx.le
    have h2 := hfle x hx
    rw [abs_of_pos hf0] at h2
    have h3 := hreact x hx.le
    have hν1 := hν.1
    have hν2 := hν.2
    rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0]
    have hA1 : |y.2.2.2.1 * x * asmF' K K' β ν y x| ≤
        y.2.2.2.1 * (30 * Pstar y.2.2.2.1 * (1 + x)) := by
      rw [mul_assoc, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left h1 ha.le
    have hA2 : |(mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)) * asmF K K' β ν y x| ≤
        mMu K ν y.2.2.2.1 y.2.2.1 * (β * (1 + x)) + 100 * ν * Pstar y.2.2.2.1 ^ 2 := by
      rw [abs_mul, abs_of_pos hf0]
      have : |mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)| ≤
          mMu K ν y.2.2.2.1 y.2.2.1 + exp (asmW K K' β ν y x) := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have hP2 : 0 ≤ Pstar y.2.2.2.1 ^ 2 := by positivity
    have hx0 : 0 ≤ x := hx.le
    calc |y.2.2.2.1 * x * asmF' K K' β ν y x -
          (mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)) * asmF K K' β ν y x| ≤
        |y.2.2.2.1 * x * asmF' K K' β ν y x| +
          |(mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)) * asmF K K' β ν y x| :=
          abs_sub _ _
      _ ≤ y.2.2.2.1 * (30 * Pstar y.2.2.2.1 * (1 + x)) +
          (mMu K ν y.2.2.2.1 y.2.2.1 * (β * (1 + x)) + 100 * ν * Pstar y.2.2.2.1 ^ 2) :=
          add_le_add hA1 hA2
      _ ≤ (60 * y.2.2.2.1 * Pstar y.2.2.2.1 + 2 * mMu K ν y.2.2.2.1 y.2.2.1 * β +
          200 * Pstar y.2.2.2.1 ^ 2) * (1 + x) * ν := by
          have hPa : 0 ≤ y.2.2.2.1 * Pstar y.2.2.2.1 := by positivity
          have hμβ : 0 ≤ mMu K ν y.2.2.2.1 y.2.2.1 * β := by positivity
          have hS : 0 ≤ (60 * y.2.2.2.1 * Pstar y.2.2.2.1 + 2 * mMu K ν y.2.2.2.1 y.2.2.1 * β +
              200 * Pstar y.2.2.2.1 ^ 2) * (1 + x) := by positivity
          have h4 := mul_le_mul_of_nonneg_left hν1 hS
          have h5 : 100 * ν * Pstar y.2.2.2.1 ^ 2 ≤ 100 * Pstar y.2.2.2.1 ^ 2 * (1 + x) := by
            nlinarith
          nlinarith
  -- the classical Neumann structure
  have hcn : ClassicalNeumann (asmF K K' β ν y) (asmF' K K' β ν y) (profF2 K K' β ν y) := by
    refine ⟨fun x hx => (F.ode x hx.le).1, fun x hx => (F.ode x hx.le).2.1,
      fun x hx => (hfc x hx).continuousWithinAt, fun x hx => (hf'c x hx).continuousWithinAt,
      fun x hx => ?_, hneu, ?_⟩
    · unfold profF2
      have c1 : ContinuousAt (fun x => y.2.2.2.1 * x * asmF' K K' β ν y x) x :=
        (continuousAt_const.mul (continuousAt_id' x)).mul (hf'c x hx)
      have c2 : ContinuousAt (fun x => exp (asmW K K' β ν y x)) x := (hwc x hx).rexp
      have c3 : ContinuousAt (fun x => (mMu K ν y.2.2.2.1 y.2.2.1 - exp (asmW K K' β ν y x)) *
          asmF K K' β ν y x) x := (continuousAt_const.sub c2).mul (hfc x hx)
      exact ((c1.sub c3).div_const ν).continuousWithinAt
    · refine ⟨β + (|B₁| + 30 * Pstar y.2.2.2.1) + (60 * y.2.2.2.1 * Pstar y.2.2.2.1 +
        2 * mMu K ν y.2.2.2.1 y.2.2.1 * β + 200 * Pstar y.2.2.2.1 ^ 2), 1, fun x hx => ?_⟩
      have hx1 : 0 < 1 + x := by linarith
      have hP0 : 0 ≤ Pstar y.2.2.2.1 := by positivity
      have hμp : 0 < mMu K ν y.2.2.2.1 y.2.2.1 := hμ0.1
      have c1 : 0 ≤ (|B₁| + 30 * Pstar y.2.2.2.1) * (1 + x) := by positivity
      have c2 : 0 ≤ (60 * y.2.2.2.1 * Pstar y.2.2.2.1 + 2 * mMu K ν y.2.2.2.1 y.2.2.1 * β +
          200 * Pstar y.2.2.2.1 ^ 2) * (1 + x) := by positivity
      have c3 : 0 ≤ β * (1 + x) := by positivity
      simp only [pow_one]
      refine ⟨?_, ?_, ?_⟩
      · have := hfle x hx; nlinarith
      · have := hf'le x hx; nlinarith
      · have := hf2le x hx; nlinarith
  -- the equation
  have hodeC : ∀ x, 0 < x → ν * profF2 K K' β ν y x - y.2.2.2.1 * x * asmF' K K' β ν y x +
      (mMu K ν y.2.2.2.1 y.2.2.1 - profE K K' β ν y x) * asmF K K' β ν y x = 0 := by
    intro x hx
    unfold profF2 profE
    rw [max_eq_left hx.le]
    field_simp
    ring
  -- `μ ≤ a/20`
  have hμ20 : mMu K ν y.2.2.2.1 y.2.2.1 ≤ y.2.2.2.1 / 20 := by
    obtain ⟨-, hμle⟩ := I.hμ _ ha' _ hz
    have hac : mAc K K' β ν + 1 ≤ 2 * y.2.2.2.1 := by linarith [ha'.1]
    calc mMu K ν y.2.2.2.1 y.2.2.1 ≤ 410 * (mAc K K' β ν + 1) / β := hμle
      _ ≤ 410 * (2 * y.2.2.2.1) / β := by gcongr
      _ ≤ y.2.2.2.1 / 20 := by
          rw [div_le_div_iff₀ hβ0 (by norm_num)]; nlinarith
  exact ⟨ha, hEc, _, hEK, hcn, hodeC, fun x hx => F.fpos x hx, hμ0.1, hμ20⟩

/-- **The hypotheses of Theorem `fuelcommonv4:resolvent` at a matching zero**, from the regional
facts (`AsmFacts`, `InputFacts`) and the family bounds: the envelope `f ≤ βν(1 + x)^{1/4}`,
`|xf'| ≤ 30P(1 + x)`, `e^wf ≤ 100νP²`, `f'(0) = 0`, and `C_h ≤ 2`. -/
theorem commonHyp_at {β ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {y : V5} (F : AsmFacts K K' β ν y)
    (I : InputFacts K K' β ν) (hy : y ∈ (matchData K K' β ν).box) (hβ16 : 16400 ≤ β)
    (henv : ∀ x, 0 ≤ x → asmF K K' β ν y x / (β * ν) ≤ (1 + x) ^ (1 / 4 : ℝ))
    (hxf' : ∀ x, 0 ≤ x → |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x))
    (hreact : ∀ x, 0 ≤ x →
      exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2)
    (hneu : asmF' K K' β ν y 0 = 0)
    (hC : constraintConst y.2.2.2.1 (nullFun y.2.2.2.1 ν (asmF K K' β ν y)) ≤ 2) :
    ∃ (ha : 0 < y.2.2.2.1) (hEm : Measurable (profE K K' β ν y)) (KE : ℝ)
      (hEK : ∀ x, profE K K' β ν y x ≤ KE)
      (hcn : ClassicalNeumann (asmF K K' β ν y) (asmF' K K' β ν y) (profF2 K K' β ν y)),
      CommonHyp ha hν.1 hν.2 (fun x => mMu K ν y.2.2.2.1 y.2.2.1 - profE K K' β ν y x)
        (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν y) hEK)
        (fuel_V_bound (profE_nonneg K K' β ν y) hEK) (mMu K ν y.2.2.2.1 y.2.2.1)
        ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn) := by
  obtain ⟨ha, hEc, KE, hEK, hcn, hodeC, hpos, -, hμ20⟩ :=
    profile_data_at hν F I hy hβ16 henv hxf' hreact hneu
  exact ⟨ha, hEc.measurable, KE, hEK, hcn, commonHyp_of_profile ha hν.1 hν.2 hEc.measurable
    (profE_nonneg K K' β ν y) hEK hcn hodeC hμ20 (fun x hx => hpos x hx.le) hC⟩

/-- **The hypotheses of Theorem `fuelcommonv4:resolvent` hold for the constructed family**: for
every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, the fuel profile `f` at the matching
zero is a classical Neumann function, `E = e^w` is continuous and bounded, and the Hermite
realization of `T_m = ν∂² - ax∂ + μ - E` on `X = L²(e^{-ax²/2})` satisfies `CommonHyp` with
`F = f` and the left null vector `h = fm_ν/m`. -/
theorem commonHyp_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν))),
        CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn) := by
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
  exact commonHyp_at hν (hA β hβA ν hν _ hy hy0) (hI β hβI ν hν) hy hβ16
    (fun x hx => ((henv β hβe ν hν).2 x hx).2) (fun x hx => ((hFa β hβF ν hν).1 x hx).1)
    (hr β hβr ν hν) (hN β hβN ν hν).1 (hc β hβc ν hν)

/-- **Theorem `fuelcommonv4:resolvent` for the constructed profiles**: for every sufficiently large
`β`, uniformly in `ν ∈ [1/2, 1]`, the common-weight realization `T_m` of `ν∂² - ax∂ + μ - e^w`
satisfies all conclusions of the theorem (`CommonHyp.Conclusions`): coercivity on `Y_f`, the
regular resolvent bound `‖R_m(z)‖ ≤ 12‖I - P_f‖/(a + |z|)` for `Re z ≥ -a/16`, the pole
decomposition `(z - T_m)⁻¹ = P_f/z + R_m(z)`, holomorphy and the derivative bounds. -/
theorem fuelcommonv4_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)), H.Conclusions := by
  obtain ⟨β₀, h⟩ := commonHyp_family hF
  refine ⟨β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H⟩ := h β hβ ν hν
  exact ⟨ha, hEm, KE, hEK, hcn, H, H.conclusions⟩

end ThermoBlowup
