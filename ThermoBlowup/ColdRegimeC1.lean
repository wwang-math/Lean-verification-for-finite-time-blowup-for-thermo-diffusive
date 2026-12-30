/-
# The differentiated cold estimates in the paper's regime (Theorem `coldregv3:theorem`, Step 4)

`cold_family_PBHyp` (`ColdFamilyC1.lean`) shows that the class solutions are uniformly
differentiable along curves of parameters, and `PBHyp.step4` (`ColdC1Bounds.lean`) bounds the
derivatives of `χ` and `φ` in terms of half-depth kernel integrals and the explicit parameter
derivatives. This file supplies these inputs in the paper's regime:
* the cut `Z` is a free parameter, held fixed for the derivatives (`ellZ`), and
  `coldDataH_regimeZ` gives `ColdData` together with the half-depth kernel bounds of
  `kernel_local`;
* `pb_kernels` pulls the kernels back to `[0, 1]` and integrates them:
  `ε₁ = e^{θ+1}∫B ≤ 144e q`, `ε₂ = 2e^{θ+1}c₃∫B₀ ≤ 288e βq`;
* `cold_corrections_curve` is `coldregv3:correction-derivatives` for `χ` and `φ` along an
  arbitrary curve of `(a, z, θ, β)`.
-/
import ThermoBlowup.ColdFamilyC1
import ThermoBlowup.ColdKParam
import ThermoBlowup.ColdRegionEdge

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- The left end of the cold region with a fixed cut `Z`: `ℓ = 1 - (Z + c₀)/P_*(a)`. -/
noncomputable def ellZ (c₀ Z a : ℝ) : ℝ := 1 - (Z + c₀) / Pstar a

lemma ellC_eq_ellZ (c₀ β a : ℝ) : ellC c₀ β a = ellZ c₀ (cutZ β) a := rfl

/-- **`ColdData` together with the half-depth kernel bounds** from the elementary inputs of
`ColdData.of_inputs`. -/
theorem ColdData.of_inputsH {ν a μ ℓ P R L₀ : ℝ} {UK UK' : ℝ → ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hP : 1 ≤ P) (hR : 0 ≤ R)
    (hRa : 2 * R + 2 * a ≤ P / 16) (hea : exp a ≤ P ^ 2)
    (hL : P ^ 6 ≤ exp (L₀ / 8)) (hW : ∀ s ∈ Icc (ℓ - L₀ / P) ℓ, P / 4 ≤ Wd a s)
    (hUK : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK (UK' ξ) ξ)
    (hUK' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (init : UK 0 = 1) (init' : UK' 0 = 0) (le_one : ∀ ξ ∈ Icc 0 ℓ, UK ξ ≤ 1)
    (hratio : ∀ t ξ, 0 ≤ t → t ≤ ξ → ξ ≤ ℓ →
      0 < UK ξ ∧ UK ξ ≤ UK t ∧ UK t ≤ UK ξ * (1 + R * (ξ - t))) :
    ColdData ν a μ ℓ P 16 UK UK' ∧
    (∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ, (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
      exp (-depth a ℓ t / 2) ≤ 16 * kernelB P ℓ ξ) ∧
    (∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ, exp (a * (ξ ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t / 2) ≤
      16 * kernelB P ℓ ξ) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hUKc : ContinuousOn UK (Icc 0 ℓ) := fun ξ hξ => (hUK ξ hξ).continuousAt.continuousWithinAt
  have hK := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) ℓ) =>
    kernel_local hν ha.le hℓ1 hP hR hRa hea hL hW hUKc hratio hξ
  refine ⟨ColdData.of_inputs hν ha hℓ hℓ1 hP hR hRa hea hL hW hUK hUK' init init' le_one hratio,
    hK, ?_⟩
  have hdc := continuous_depth a ℓ
  intro ξ hξ
  refine le_trans (intervalIntegral.integral_mono_on hξ.1 ?_ ?_ fun t ht => ?_) (hK ξ hξ)
  · exact (by fun_prop : Continuous fun t => exp (a * (ξ ^ 2 - t ^ 2) / 2) *
      exp (-depth a ℓ t / 2)).intervalIntegrable _ _
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hξ.1]
    have h1 : ContinuousOn (fun t => (UK t / UK ξ) ^ 2) (Icc 0 ξ) :=
      ((hUKc.mono (Icc_subset_Icc le_rfl hξ.2)).div_const _).pow 2
    have h2 : Continuous fun t => exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) := by fun_prop
    have h3 : Continuous fun t => exp (-depth a ℓ t / 2) := by fun_prop
    exact (h1.mul h2.continuousOn).mul h3.continuousOn
  · obtain ⟨hUKξ, h1, -⟩ := hratio t ξ ht.1 ht.2 hξ.2
    have hr1 : 1 ≤ (UK t / UK ξ) ^ 2 := by
      have : 1 ≤ UK t / UK ξ := by rw [le_div_iff₀ hUKξ]; linarith
      nlinarith
    have hg : a * (ξ ^ 2 - t ^ 2) / 2 ≤ a * (ξ ^ 2 - t ^ 2) / (2 * ν) := by
      have h2 : 0 ≤ a * (ξ ^ 2 - t ^ 2) := mul_nonneg ha.le (by nlinarith [ht.1, ht.2])
      exact div_le_div_of_nonneg_left h2 (by linarith) (by linarith [hν.2])
    calc exp (a * (ξ ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t / 2) ≤
        1 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hg) (exp_pos _).le
      _ ≤ (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr1 (exp_pos _).le)
            (exp_pos _).le

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- **The regime inputs with a fixed cut `Z`** (the parameter derivatives of
Theorem `coldregv3:theorem` are taken at fixed `Z`): for `a ≥ 400`, `|z - c₀| ≤ 1`,
`z + Z ≥ 64`, `0 ≤ Z + c₀ ≤ 7a` and `ν ∈ [1/2, 1]`, the Kummer profile satisfies `ColdData`
on `[0, ℓ]`, `ℓ = 1 - (Z + c₀)/P_*(a)`, together with the half-depth kernel bounds. -/
theorem coldDataH_regimeZ (hF : ColdFamily K K') {c₀ Z ν a z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha4 : 400 ≤ a) (hh : 64 ≤ z + Z) (hZ0 : 0 ≤ Z + c₀) (hZ1 : Z + c₀ ≤ 7 * a)
    (hz : |z - c₀| ≤ 1) :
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
  -- `ℓ ∈ [1/2, 1]`
  have hℓe : ℓ = 1 - (Z + c₀) / P := rfl
  have hZP : (Z + c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ hP0]; nlinarith
  have hℓ1 : ℓ ≤ 1 := by rw [hℓe]; linarith [div_nonneg hZ0 hP0.le]
  have hℓ2 : 1 / 2 ≤ ℓ := by rw [hℓe]; linarith
  -- the zero `ζ` and `b`
  set ζ := xiM c₀ a z with hζdef
  have hζe : ζ = 1 + (z - c₀) / P := rfl
  have hζℓ : ζ - ℓ = h / P := by rw [hζe, hℓe, hhdef]; field_simp; ring
  have hhP : 0 < h / P := div_pos (by linarith) hP0
  have hζ2 : 1 / 2 ≤ ζ := by
    rw [hζe]
    have h1 : -1 ≤ z - c₀ := (abs_le.mp hz).1
    have h2 : -1 / P ≤ (z - c₀) / P := div_le_div_of_nonneg_right h1 hP0.le
    have h3 : 1 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
    have e : -1 / P = -(1 / P) := by ring
    linarith
  set r := √(a / ν) with hrdef
  have hr20 : 20 ≤ r := by
    rw [hrdef, show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hr0 : 0 < r := by linarith
  set b := bM ν c₀ a z with hbdef
  have hbe : b = ζ * r := rfl
  have hb1 : 1 ≤ b := by rw [hbe]; nlinarith
  obtain ⟨hσmem, hσb⟩ := hF.sigmaOf_spec hb1
  set σ := sigmaOf K b with hσdef
  have hσ0 : 0 < σ := hσmem.1
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by
    have := hF.isFirstZero hσ0
    rwa [hσb] at this
  refine ColdData.of_inputsH (R := P / h) (L₀ := 128 * log P) hν ha0 (by linarith) hℓ1 hP1
    (div_nonneg hP0.le (by linarith)) ?_ heaP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `2R + 2a ≤ P/16`
    have h1 : P / h ≤ P / 64 := div_le_div_of_nonneg_left hP0.le (by norm_num) hh
    linarith
  · -- `P⁶ ≤ e^{L₀/8}`
    have e : exp (128 * log P / 8) = P ^ 16 := by
      rw [show 128 * log P / 8 = ((16 : ℕ) : ℝ) * log P by push_cast; ring, exp_nat_mul,
        exp_log hP0]
    rw [e]
    exact pow_le_pow_right₀ hP1 (by norm_num)
  · -- `W' ≥ P/4` near the edge
    intro s hs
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
  · -- the Kummer equation, first order
    intro ξ hξ
    exact (kummer_physical ha0 hν0 hsol hξ.1).1
  · -- the Kummer equation, second order
    intro ξ hξ
    exact (kummer_physical ha0 hν0 hsol hξ.1).2
  · show K σ (0 * r) = 1
    rw [zero_mul]; exact hsol.init
  · show r * K' σ (0 * r) = 0
    rw [zero_mul, hsol.init', mul_zero]
  · intro ξ hξ
    have hξr : ξ * r ≤ b := by
      rw [hbe]; exact mul_le_mul_of_nonneg_right (by linarith [hξ.2]) hr0.le
    exact (hsol.K_mem hσ0 hbz ⟨mul_nonneg hξ.1 hr0.le, hξr⟩).2
  · -- the concavity ratio bound with `R = P/h`
    intro t ξ ht htξ hξℓ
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

end ColdFamily

/-- `∫₀^ℓ B ≤ 9/P²` for the kernel `B = e^{-P(ℓ-ξ)/8}/P + 1/P²`. -/
lemma integral_kernelB_le {P ℓ : ℝ} (hP : 0 < P) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∫ ξ in (0 : ℝ)..ℓ, kernelB P ℓ ξ ≤ 9 / P ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hasDerivAt_kernelBint hP ξ)
    ((continuous_kernelB P ℓ).intervalIntegrable _ _)]
  unfold kernelBint
  simp only [sub_self, sub_zero, mul_zero, neg_zero, zero_div, exp_zero, mul_one, add_zero]
  have h1 : 0 ≤ 8 / P ^ 2 * exp (-(P * ℓ) / 8) := by positivity
  have h2 : ℓ / P ^ 2 ≤ 1 / P ^ 2 := div_le_div_of_nonneg_right hℓ1 (by positivity)
  have e : (9 : ℝ) / P ^ 2 = 8 / P ^ 2 + 1 / P ^ 2 := by ring
  rw [e]
  linarith

/-- **The pulled-back half-depth kernels** (`ξ = ℓx`, `c = (ℓ², ℓ²a)`): the kernel inputs of
`PBHyp.step4` with `B(x) = 16(ℓ/ν)B(ℓx)`, `B₀(σ) = (16/ℓ)B(ℓσ)`, and
`∫₀^1 B ≤ 144/(νP²)`, `∫₀^1 B₀ ≤ 144/(ℓ²P²)`. -/
lemma pb_kernels {ν a ℓ P : ℝ} {UK : ℝ → ℝ} (hν : 0 < ν) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hP : 0 < P)
    (hK2 : ∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ, (UK t / UK ξ) ^ 2 *
      exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) ≤ 16 * kernelB P ℓ ξ)
    (hK0 : ∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ, exp (a * (ξ ^ 2 - t ^ 2) / 2) *
      exp (-depth a ℓ t / 2) ≤ 16 * kernelB P ℓ ξ) :
    (∀ x ∈ Icc (0 : ℝ) 1, ℓ ^ 2 / ν * ∫ s in (0 : ℝ)..x, (UK (ℓ * s) / UK (ℓ * x)) ^ 2 *
        exp (ℓ ^ 2 * a * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-pbD (ℓ ^ 2 * a) s / 2) ≤
        16 * ℓ / ν * kernelB P ℓ (ℓ * x)) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ, exp (ℓ ^ 2 * a * (σ ^ 2 - s ^ 2) / 2) *
        exp (-pbD (ℓ ^ 2 * a) s / 2) ≤ 16 / ℓ * kernelB P ℓ (ℓ * σ)) ∧
    ContinuousOn (fun x => 16 * ℓ / ν * kernelB P ℓ (ℓ * x)) (Icc 0 1) ∧
    ContinuousOn (fun x => 16 / ℓ * kernelB P ℓ (ℓ * x)) (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 16 * ℓ / ν * kernelB P ℓ (ℓ * x)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 16 / ℓ * kernelB P ℓ (ℓ * x)) ∧
    (∫ x in (0 : ℝ)..1, 16 * ℓ / ν * kernelB P ℓ (ℓ * x)) ≤ 144 / (ν * P ^ 2) ∧
    (∫ x in (0 : ℝ)..1, 16 / ℓ * kernelB P ℓ (ℓ * x)) ≤ 144 / (ℓ ^ 2 * P ^ 2) := by
  have hpb : ∀ s, pbD (ℓ ^ 2 * a) s = depth a ℓ (ℓ * s) := fun s => by
    rw [pbD_eq_depth, depth_scale hℓ, mul_comm (ℓ ^ 2)]
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ℓ * x ∈ Icc 0 ℓ := fun x hx =>
    ⟨mul_nonneg hℓ.le hx.1, by nlinarith [hx.2]⟩
  -- the integral of the pulled-back kernel
  have hint : ∫ x in (0 : ℝ)..1, kernelB P ℓ (ℓ * x) ≤ ℓ⁻¹ * (9 / P ^ 2) := by
    rw [intervalIntegral.integral_comp_mul_left (fun ξ => kernelB P ℓ ξ) hℓ.ne', mul_zero,
      mul_one, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_kernelB_le hP hℓ.le hℓ1) (inv_nonneg.mpr hℓ.le)
  have hBc : Continuous fun x => kernelB P ℓ (ℓ * x) :=
    (continuous_kernelB P ℓ).comp (continuous_const.mul continuous_id)
  refine ⟨?_, ?_, (continuous_const.mul hBc).continuousOn, (continuous_const.mul hBc).continuousOn,
    fun x _ => mul_nonneg (by positivity) (kernelB_pos hP).le,
    fun x _ => mul_nonneg (by positivity) (kernelB_pos hP).le, ?_, ?_⟩
  · intro x hx
    have e : ∫ s in (0 : ℝ)..x, (UK (ℓ * s) / UK (ℓ * x)) ^ 2 *
        exp (ℓ ^ 2 * a * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-pbD (ℓ ^ 2 * a) s / 2) =
        ℓ⁻¹ * ∫ t in (0 : ℝ)..ℓ * x, (UK t / UK (ℓ * x)) ^ 2 *
          exp (a * ((ℓ * x) ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) := by
      have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
        (fun t => (UK t / UK (ℓ * x)) ^ 2 * exp (a * ((ℓ * x) ^ 2 - t ^ 2) / (2 * ν)) *
          exp (-depth a ℓ t / 2)) hℓ.ne'
      simp only [mul_zero, smul_eq_mul] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [hpb s, show ℓ ^ 2 * a * (x ^ 2 - s ^ 2) = a * ((ℓ * x) ^ 2 - (ℓ * s) ^ 2) by ring]
    rw [e]
    have h1 := hK2 (ℓ * x) (hmem x hx)
    calc ℓ ^ 2 / ν * (ℓ⁻¹ * ∫ t in (0 : ℝ)..ℓ * x, (UK t / UK (ℓ * x)) ^ 2 *
          exp (a * ((ℓ * x) ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2))
        ≤ ℓ ^ 2 / ν * (ℓ⁻¹ * (16 * kernelB P ℓ (ℓ * x))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * ℓ / ν * kernelB P ℓ (ℓ * x) := by field_simp
  · intro σ hσ
    have e : ∫ s in (0 : ℝ)..σ, exp (ℓ ^ 2 * a * (σ ^ 2 - s ^ 2) / 2) *
        exp (-pbD (ℓ ^ 2 * a) s / 2) =
        ℓ⁻¹ * ∫ t in (0 : ℝ)..ℓ * σ, exp (a * ((ℓ * σ) ^ 2 - t ^ 2) / 2) *
          exp (-depth a ℓ t / 2) := by
      have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := σ)
        (fun t => exp (a * ((ℓ * σ) ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t / 2)) hℓ.ne'
      simp only [mul_zero, smul_eq_mul] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [hpb s, show ℓ ^ 2 * a * (σ ^ 2 - s ^ 2) = a * ((ℓ * σ) ^ 2 - (ℓ * s) ^ 2) by ring]
    rw [e]
    have h1 := hK0 (ℓ * σ) (hmem σ hσ)
    calc ℓ⁻¹ * ∫ t in (0 : ℝ)..ℓ * σ, exp (a * ((ℓ * σ) ^ 2 - t ^ 2) / 2) *
          exp (-depth a ℓ t / 2) ≤ ℓ⁻¹ * (16 * kernelB P ℓ (ℓ * σ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 / ℓ * kernelB P ℓ (ℓ * σ) := by field_simp
  · rw [intervalIntegral.integral_const_mul]
    calc 16 * ℓ / ν * ∫ x in (0 : ℝ)..1, kernelB P ℓ (ℓ * x)
        ≤ 16 * ℓ / ν * (ℓ⁻¹ * (9 / P ^ 2)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 144 / (ν * P ^ 2) := by field_simp; ring
  · rw [intervalIntegral.integral_const_mul]
    calc 16 / ℓ * ∫ x in (0 : ℝ)..1, kernelB P ℓ (ℓ * x)
        ≤ 16 / ℓ * (ℓ⁻¹ * (9 / P ^ 2)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 144 / (ℓ ^ 2 * P ^ 2) := by field_simp; ring

/-! ### Bounds for class solutions and the explicit parameter derivatives -/

/-- **A class solution is the fixed point**, hence satisfies the bounds of `cold_bvp`: the margin
of `φ`, `0 < U_K ≤ U`, the bound on `χ`, and `U/U_K` is nondecreasing (`ψ ≥ 0`). -/
lemma ColdClass.regime_bounds {ν a μ ℓ P CB β θ : ℝ} {UK UK' U U' w w' : ℝ → ℝ}
    (hD : ColdData ν a μ ℓ P CB UK UK') (hβ : 0 < β)
    (hS1 : 9 * exp (θ + 1) * CB / (ν * P ^ 2) ≤ 1 / 2)
    (hS2 : 27 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 / 2)
    (hcl : ColdClass ν a μ ℓ β θ U U' w w') :
    (∀ ξ ∈ Icc 0 ℓ, w ξ - (θ - depth a ℓ ξ) ≤ 18 * β * exp (θ + 1) * CB / P ^ 2) ∧
    (∀ ξ ∈ Icc 0 ℓ, 0 < U ξ ∧ UK ξ ≤ U ξ ∧ log (U ξ / UK ξ) ≤ 9 * exp (θ + 1) * CB / (ν * P ^ 2) ∧
      U' ξ / U ξ - UK' ξ / UK ξ ≤ exp (θ + 1) * CB / ν * kernelB P ℓ ξ ∧
      0 ≤ U' ξ / U ξ - UK' ξ / UK ξ) ∧
    MonotoneOn (fun ξ => U ξ / UK ξ) (Icc 0 ℓ) := by
  obtain ⟨U₀, U₀', w₀, w₀', hode, hU0, hU'0, hw'0, hwℓ, hφb, hUb, -, -⟩ := hD.cold_bvp hβ hS1 hS2
  have hφ1 : 18 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 := by
    have e : 18 * β * exp (θ + 1) * CB / P ^ 2 = 2 / 3 * (27 * β * exp (θ + 1) * CB / P ^ 2) := by
      ring
    rw [e]; linarith
  have h₀ : ColdClass ν a μ ℓ β θ U₀ U₀' w₀ w₀' :=
    ⟨hode, hU0, hU'0, hw'0, hwℓ, fun ξ hξ => ⟨(hφb ξ hξ).1, (hφb ξ hξ).2.trans hφ1⟩⟩
  have e := ColdClass.unique hD hβ hS1 hS2 hcl h₀
  refine ⟨fun ξ hξ => by rw [(e ξ hξ).2.2.1]; exact (hφb ξ hξ).2, fun ξ hξ => ?_, ?_⟩
  · rw [(e ξ hξ).1, (e ξ hξ).2.1]
    exact ⟨(hUb ξ hξ).1, (hUb ξ hξ).2.1, (hUb ξ hξ).2.2.2.1, (hUb ξ hξ).2.2.2.2.2,
      (hUb ξ hξ).2.2.2.2.1⟩
  · -- `(U/U_K)' = (U/U_K)(U'/U - U_K'/U_K) ≥ 0`
    have hd : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt (fun ξ => U ξ / UK ξ)
        ((U' ξ * UK ξ - U ξ * UK' ξ) / UK ξ ^ 2) ξ := fun ξ hξ =>
      ((hcl.ode ξ hξ).1).div (hD.hUK ξ hξ) (hD.pos ξ hξ).ne'
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ℓ)
      (fun ξ hξ => (hd ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ => (hd ξ (interior_subset hξ)).hasDerivWithinAt) (fun ξ hξ => ?_)
    have hξ' := interior_subset hξ
    obtain ⟨e1, e2, -, -⟩ := e ξ hξ'
    have hK := hD.pos ξ hξ'
    have hU := (hUb ξ hξ').1
    have hψ := (hUb ξ hξ').2.2.2.2.1
    rw [← e1, ← e2] at hψ
    have hU' : 0 < U ξ := by rw [e1]; exact hU
    have : 0 ≤ U' ξ * UK ξ - U ξ * UK' ξ := by
      have h1 : U' ξ * UK ξ - U ξ * UK' ξ = U ξ * UK ξ * (U' ξ / U ξ - UK' ξ / UK ξ) := by
        field_simp
      rw [h1]; positivity
    positivity

/-- The derivative of the cut point `ℓ = 1 - (Z + c₀)/P_*(a)` along a curve:
`|ℓ'| P ≤ (Z + c₀)|a'|`. -/
lemma hasDerivAt_ellZ {c₀ Z t₀ a' : ℝ} {a : ℝ → ℝ} (ha : HasDerivAt a a' t₀) (ha4 : 4 ≤ a t₀)
    (hZ0 : 0 ≤ Z + c₀) :
    ∃ ℓ', HasDerivAt (fun t => ellZ c₀ Z (a t)) ℓ' t₀ ∧ |ℓ'| * Pstar (a t₀) ≤ (Z + c₀) * |a'| := by
  have ha0 : 0 < a t₀ := by linarith
  have ha1 : 1 ≤ a t₀ := by linarith
  have hPd := (hasDerivAt_Pstar ha0).comp t₀ ha
  obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
  have hs1 : 2 ≤ √(a t₀) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt ha4
  have he2 : 3 ≤ exp (a t₀ / 2) := by have := add_one_le_exp (a t₀ / 2); linarith
  have hP4 : 6 ≤ Pstar (a t₀) := by
    have : 2 * 3 ≤ √(a t₀) * exp (a t₀ / 2) := mul_le_mul hs1 he2 (by norm_num) (sqrt_nonneg _)
    linarith
  have hP0 : 0 < Pstar (a t₀) := by linarith
  have hd := ((hasDerivAt_const t₀ (Z + c₀)).div hPd hP0.ne').const_sub 1
  have hd' : HasDerivAt (fun t => ellZ c₀ Z (a t)) ((Z + c₀) *
      ((Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a') / Pstar (a t₀) ^ 2) t₀ := by
    refine hd.congr_deriv ?_
    simp only [Function.comp]
    ring
  refine ⟨_, hd', ?_⟩
  set P := Pstar (a t₀)
  have hP' : |P * (1 / 2 + 1 / (2 * a t₀)) + 1| ≤ P := by
    have h1 : 1 / (2 * a t₀) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 0 ≤ P * (1 / 2 + 1 / (2 * a t₀)) + 1 := by positivity
    rw [abs_of_nonneg h2]
    nlinarith
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hZ0, abs_of_pos (by positivity : (0 : ℝ) < P ^ 2)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : (Z + c₀) * (|P * (1 / 2 + 1 / (2 * a t₀)) + 1| * |a'|) ≤ (Z + c₀) * (P * |a'|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP' (abs_nonneg _)) hZ0
  have h4 : (Z + c₀) * (P * |a'|) * P = (Z + c₀) * |a'| * P ^ 2 := by ring
  nlinarith [abs_nonneg a']

/-- `|Dc₁| ≤ 2|a'|` and `H = |Dc₁|(1/c₁ + 1/2) ≤ 2|a'|` for `c₁ = ℓ²a` (cut fixed). -/
lemma Dc1_bound {a P ℓ ℓ' a' : ℝ} (ha : 400 ≤ a) (hP : 270 * a ^ 2 ≤ P) (hℓ : 1 / 2 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓ' : |ℓ'| * P ≤ 7 * a * |a'|) :
    |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| ≤ 2 * |a'| ∧
      |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| * (1 / (ℓ ^ 2 * a) + 1 / 2) ≤ 2 * |a'| := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 ≤ |a'| := abs_nonneg _
  have hs0 : 0 ≤ |ℓ'| := abs_nonneg _
  have hsa : 14 * (|ℓ'| * a) ≤ |a'| := by
    have h1 : |ℓ'| * (270 * a ^ 2) ≤ |ℓ'| * P := mul_le_mul_of_nonneg_left hP hs0
    have h2 : a * (270 * (|ℓ'| * a)) ≤ a * (7 * |a'|) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 ha0
    linarith
  have hD1 : |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| ≤ 2 * |a'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hℓ0,
      abs_of_pos ha0, abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ 2)]
    have h1 : ℓ * (|ℓ'| * a) ≤ 1 * (|ℓ'| * a) := mul_le_mul_of_nonneg_right hℓ1 (by positivity)
    have hℓ2 : ℓ ^ 2 ≤ 1 := by nlinarith
    have h2 : ℓ ^ 2 * |a'| ≤ 1 * |a'| := mul_le_mul_of_nonneg_right hℓ2 hu0
    nlinarith
  have hc1 : 1 / (ℓ ^ 2 * a) + 1 / 2 ≤ 1 := by
    have : 1 / (ℓ ^ 2 * a) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  exact ⟨hD1, (mul_le_mul hD1 hc1 (by positivity) (by positivity)).trans (by linarith)⟩

/-- The arithmetic of the parameter derivatives in Step 4: with `|ℓ'|P ≤ 7a|a'|`,
`P ≥ 270a²`, `ℓ ∈ [1/2, 1]` and `K_L = 1300a|a'| + 8a|z'|`, the quantity `T` of
`PBHyp.step4` is at most `13100a|a'| + 80a|z'| + 4|θ'| + |β'|/β`. -/
lemma step4_T_le {ν a P ℓ ℓ' a' z' θ' β β' KL : ℝ} (hν : 1 / 2 ≤ ν) (ha : 400 ≤ a)
    (hP : 270 * a ^ 2 ≤ P) (hℓ : 1 / 2 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hβ : 0 < β)
    (hℓ' : |ℓ'| * P ≤ 7 * a * |a'|) (hKL : KL = 1300 * a * |a'| + 8 * a * |z'|) :
    |2 * ℓ * ℓ'| / ℓ ^ 2 + 2 * (|2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| / (2 * ν) + |θ'| + 4 * KL +
      |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| * (1 / (ℓ ^ 2 * a) + 1 / 2)) +
      (|2 * ℓ * ℓ' * β + ℓ ^ 2 * β'| / (ℓ ^ 2 * β) + 2 * (|2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| / 2 +
        |θ'| + KL + |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| * (1 / (ℓ ^ 2 * a) + 1 / 2))) ≤
    13100 * a * |a'| + 80 * a * |z'| + 4 * |θ'| + |β'| / β := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 ≤ |a'| := abs_nonneg _
  have hs0 : 0 ≤ |ℓ'| := abs_nonneg _
  -- `|ℓ'| ≤ |a'|/4` and `14|ℓ'|a ≤ |a'|`
  have hs4 : |ℓ'| ≤ |a'| / 4 := by
    have h1 : 28 * a ≤ P := by nlinarith
    have h2 : |a'| * (28 * a) ≤ |a'| * P := mul_le_mul_of_nonneg_left h1 hu0
    by_contra h
    push Not at h
    have : |a'| / 4 * P < |ℓ'| * P := mul_lt_mul_of_pos_right h hP0
    nlinarith
  have hsa : 14 * (|ℓ'| * a) ≤ |a'| := by
    have h1 : |ℓ'| * (270 * a ^ 2) ≤ |ℓ'| * P := mul_le_mul_of_nonneg_left hP hs0
    have h2 : a * (270 * (|ℓ'| * a)) ≤ a * (7 * |a'|) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 ha0
    linarith
  -- the pieces
  have p1 : |2 * ℓ * ℓ'| / ℓ ^ 2 ≤ |a'| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hℓ0, div_le_iff₀
      (by positivity)]
    have h1 : 2 * ℓ * |ℓ'| ≤ 2 * ℓ * (|a'| / 4) := mul_le_mul_of_nonneg_left hs4 (by positivity)
    have h2 : 0 ≤ ℓ * |a'| * (ℓ - 1 / 2) := mul_nonneg (mul_nonneg hℓ0.le hu0) (by linarith)
    nlinarith
  have hD1 : |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| ≤ 2 * |a'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hℓ0,
      abs_of_pos ha0, abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ 2)]
    have h1 : ℓ * (|ℓ'| * a) ≤ 1 * (|ℓ'| * a) := mul_le_mul_of_nonneg_right hℓ1 (by positivity)
    have hℓ2 : ℓ ^ 2 ≤ 1 := by nlinarith
    have h2 : ℓ ^ 2 * |a'| ≤ 1 * |a'| := mul_le_mul_of_nonneg_right hℓ2 hu0
    nlinarith
  have hc1 : 1 / (ℓ ^ 2 * a) + 1 / 2 ≤ 1 := by
    have : 1 / (ℓ ^ 2 * a) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hHd : |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| * (1 / (ℓ ^ 2 * a) + 1 / 2) ≤ 2 * |a'| :=
    (mul_le_mul hD1 hc1 (by positivity) (by positivity)).trans (by linarith)
  have hDν : |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| / (2 * ν) ≤ 2 * |a'| := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * ν by linarith)
      (show 0 ≤ 2 * |a'| by positivity)
    linarith
  have p3 : |2 * ℓ * ℓ' * β + ℓ ^ 2 * β'| / (ℓ ^ 2 * β) ≤ |a'| + |β'| / β := by
    have h1 : |2 * ℓ * ℓ' * β + ℓ ^ 2 * β'| / (ℓ ^ 2 * β) ≤
        (2 * ℓ * |ℓ'| * β + ℓ ^ 2 * |β'|) / (ℓ ^ 2 * β) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hℓ0, abs_of_pos hβ, abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ 2)]
    have h2 : (2 * ℓ * |ℓ'| * β + ℓ ^ 2 * |β'|) / (ℓ ^ 2 * β) = 2 * |ℓ'| / ℓ + |β'| / β := by
      field_simp
    have h3 : 2 * |ℓ'| / ℓ ≤ |a'| := by
      rw [div_le_iff₀ hℓ0]
      have h4 : 0 ≤ |a'| * (ℓ - 1 / 2) := mul_nonneg hu0 (by linarith)
      nlinarith
    linarith
  have hD2 : |2 * ℓ * ℓ' * a + ℓ ^ 2 * a'| / 2 ≤ |a'| := by linarith
  have hau : |a'| ≤ a * |a'| := by nlinarith
  rw [hKL]
  nlinarith [abs_nonneg θ', abs_nonneg z', div_nonneg (abs_nonneg β') hβ.le]

/-- The bound on the Kummer derivative `K_L` along the pulled-back curve. -/
lemma kparam_pb_le {a P ζξ z' u s x : ℝ} (ha : 0 ≤ a) (hP : 0 < P) (hu : 0 ≤ u) (hs0 : 0 ≤ s)
    (hζξ : 64 / P ≤ ζξ) (hs : s * P ≤ 7 * a * u) (hx : x ∈ Icc (0 : ℝ) 1) {ξ' : ℝ}
    (hξ' : |ξ'| ≤ s) :
    1280 * a * u + (512 * a * ((|z'| + 2 * u) / P) + |ξ'|) / ζξ ≤ 1300 * a * u + 8 * a * |z'| := by
  have hζ0 : 0 < ζξ := lt_of_lt_of_le (by positivity) hζξ
  have h1 : (512 * a * ((|z'| + 2 * u) / P) + |ξ'|) / ζξ ≤
      (512 * a * ((|z'| + 2 * u) / P) + s) / (64 / P) := by
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) hζξ
  have h2 : (512 * a * ((|z'| + 2 * u) / P) + s) / (64 / P) =
      8 * a * |z'| + 16 * a * u + s * P / 64 := by
    field_simp; ring
  have h3 : s * P / 64 ≤ 7 * a * u / 64 := by linarith
  have h4 : 0 ≤ a * u := mul_nonneg ha hu
  linarith

/-! ### The edge values `Ψ(1)` and `∫₀^1 e^E` along the curve -/

/-- The inner bounds of `dphi_bound` at a fixed `σ`: `|∫₀^σ e^E| ≤ 2e^{θ+1}B₀` and
`|∫₀^σ e^E DE| ≤ 2e^{θ+1}·2G'·B₀`, `G' = |Dc₁|/2 + G_w + K_L + M_χ + H`. -/
lemma inner_E_bounds {c₁ θ Dc₁ KL Mχ Gw H σ B₀ : ℝ} {u w d DL Dl Dw : ℝ → ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 < u s) (hu2 : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ 2)
    (cd : ContinuousOn d (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ d s) (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ θ + 1 - d s)
    (hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ KL) (hMχ : ∀ s ∈ Icc (0 : ℝ) 1, |Dl s - DL s| ≤ Mχ)
    (hDw : ∀ s ∈ Icc (0 : ℝ) 1, |Dw s| ≤ Gw + H * d s) (hH : 0 ≤ H) (hGw : 0 ≤ Gw)
    (cE : ContinuousOn (fun s => pbE c₁ u w (s, σ)) (Icc 0 σ))
    (cDE : ContinuousOn (fun s => Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s) (Icc 0 σ))
    (hK0 : ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) ≤ B₀) :
    |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))| ≤ 2 * exp (θ + 1) * B₀ ∧
    |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) * (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)| ≤
      2 * exp (θ + 1) * (2 * (|Dc₁| / 2 + Gw + KL + Mχ + H)) * B₀ := by
  set G' := |Dc₁| / 2 + Gw + KL + Mχ + H with hG'
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans (hKL 0 ⟨le_rfl, zero_le_one⟩)
  have hMχ0 : 0 ≤ Mχ := (abs_nonneg _).trans (hMχ 0 ⟨le_rfl, zero_le_one⟩)
  have hG'0 : 0 ≤ G' := by rw [hG']; positivity
  have hHG : H ≤ G' := by
    rw [hG']; have : 0 ≤ |Dc₁| / 2 := by positivity
    linarith
  have hsub : Icc 0 σ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
  set k := fun s => exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) with hk
  have hq : Continuous fun s : ℝ => exp (c₁ * (σ ^ 2 - s ^ 2) / 2) := by fun_prop
  have hkc : ContinuousOn k (Icc 0 σ) :=
    hq.continuousOn.mul ((cd.mono hsub).neg.div_const 2).rexp
  have hk0 : ∀ s ∈ Icc 0 σ, 0 ≤ k s := fun s _ => by simp only [hk]; positivity
  have heE : ∀ s ∈ Icc 0 σ, exp (pbE c₁ u w (s, σ)) ≤
      2 * exp (θ + 1) * (k s * exp (-d s / 2)) := by
    intro s hs
    have hs' := hsub hs
    have e : exp (pbE c₁ u w (s, σ)) = exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (w s) * u s := by
      simp only [pbE]; rw [exp_add, exp_add, exp_log (hu s hs')]
    rw [e]
    have hws : exp (w s) ≤ exp (θ + 1) * exp (-d s) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hw s hs'])
    have hdd : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by rw [← exp_add]; ring_nf
    simp only [hk]
    calc exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (w s) * u s ≤
        exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * (exp (θ + 1) * exp (-d s)) * 2 := by
          gcongr
          · exact (hu s hs').le
          · exact hu2 s hs'
      _ = 2 * exp (θ + 1) * (exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) *
          exp (-d s / 2)) := by rw [hdd]; ring
  have hDE : ∀ s ∈ Icc 0 σ, |Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s| ≤ G' * (1 + d s) := by
    intro s hs
    have hs' := hsub hs
    have h1 : |Dc₁ * (σ ^ 2 - s ^ 2) / 2| ≤ |Dc₁| / 2 := by
      rw [abs_div, abs_mul, abs_two]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have : |σ ^ 2 - s ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hσ.1, hσ.2]
      nlinarith [abs_nonneg Dc₁]
    have e : Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s =
        Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + DL s + (Dl s - DL s) := by ring
    rw [e]
    have t1 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2) (Dw s)
    have t2 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s) (DL s)
    have t3 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + DL s) (Dl s - DL s)
    have h9 : H * d s ≤ G' * d s := mul_le_mul_of_nonneg_right hHG (hd s hs')
    have h10 : |Dc₁| / 2 + Gw + KL + Mχ + H = G' := hG'.symm
    nlinarith [hDw s hs', hKL s hs', hMχ s hs']
  constructor
  · calc |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))| ≤
        ∫ s in (0 : ℝ)..σ, 2 * exp (θ + 1) * k s := by
          apply abs_integral_le_of_abs_le hσ.1 cE.rexp (continuousOn_const.mul hkc)
          intro s hs
          rw [abs_of_pos (exp_pos _)]
          refine (heE s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := hk0 s hs
          have h1 : exp (-d s / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith [hd s (hsub hs)])
          nlinarith
      _ = 2 * exp (θ + 1) * ∫ s in (0 : ℝ)..σ, k s := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * exp (θ + 1) * B₀ := mul_le_mul_of_nonneg_left hK0 (by positivity)
  · calc |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) *
          (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)| ≤
        ∫ s in (0 : ℝ)..σ, 2 * exp (θ + 1) * (2 * G') * k s := by
          apply abs_integral_le_of_abs_le hσ.1 (cE.rexp.mul cDE) (continuousOn_const.mul hkc)
          intro s hs
          have hs' := hsub hs
          simp only [Pi.mul_apply]
          rw [abs_mul, abs_of_pos (exp_pos _)]
          have h3 := one_add_mul_exp_neg_le_half (hd s hs')
          have h5 : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by rw [← exp_add]; ring_nf
          have h6 := exp_pos (-d s / 2)
          have h4 : (1 + d s) * exp (-d s / 2) ≤ 2 := by
            rw [h5] at h3
            have : (1 + d s) * exp (-d s / 2) * exp (-d s / 2) ≤ 2 * exp (-d s / 2) := by
              linarith
            nlinarith
          have hks := hk0 s hs
          calc exp (pbE c₁ u w (s, σ)) * |Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s| ≤
              2 * exp (θ + 1) * (k s * exp (-d s / 2)) * (G' * (1 + d s)) :=
                mul_le_mul (heE s hs) (hDE s hs) (abs_nonneg _) (by positivity)
            _ = 2 * exp (θ + 1) * G' * k s * ((1 + d s) * exp (-d s / 2)) := by ring
            _ ≤ 2 * exp (θ + 1) * G' * k s * 2 :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 2 * exp (θ + 1) * (2 * G') * k s := by ring
      _ = 2 * exp (θ + 1) * (2 * G') * ∫ s in (0 : ℝ)..σ, k s :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * exp (θ + 1) * (2 * G') * B₀ := mul_le_mul_of_nonneg_left hK0 (by positivity)

namespace PBHyp

variable {ν t₀ : ℝ} {c₀ c₁ c₂ c₃ : ℝ → ℝ} {uK uK1 u u1 w w1 : ℝ → ℝ → ℝ} {Dc₀ Dc₁ Dc₃ : ℝ}
  {DL Dl Dw : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The edge values in Step 4.** Under the hypotheses of `PBHyp.step4`, with
`Θ = e^{w(1)+1}`, `ε₁ = Θβ₁`, `ε₂ = 2Θc₃β₀`:
`|DΨ(x)| ≤ ΘB(x)(|Dc₀|/c₀ + 2(|Dc₁|/(2ν) + |Dw(1)| + 3ε₂T + 4K_L + 6ε₁T + H))` for the
logarithmic-derivative difference `Ψ = u₁/u - u_{K1}/u_K`, and the edge integral
`G = ∫₀^1 e^{E(s,1)}` satisfies `|G| ≤ 2ΘB₀(1)` and
`|DG| ≤ 2Θ·2(|Dc₁|/2 + |Dw(1)| + 3ε₂T + K_L + 3ε₁T + H)B₀(1)`. -/
theorem step4_edge (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw)
    {KL β₀ β₁ Hd T : ℝ} {Bk Bk₀ : ℝ → ℝ}
    (hc₀ : 0 < c₀ t₀) (hc₁ : 0 < c₁ t₀) (hc₃ : 0 < c₃ t₀)
    (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, w s t₀ ≤ w 1 t₀ + 1 - pbD (c₁ t₀) s)
    (hu2 : ∀ s ∈ Icc (0 : ℝ) 1, u s t₀ ≤ 2)
    (hmono : MonotoneOn (fun s => u s t₀ / uK s t₀) (Icc 0 1))
    (hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ KL)
    (hK2 : ∀ x ∈ Icc (0 : ℝ) 1, c₀ t₀ / ν * ∫ s in (0 : ℝ)..x, (uK s t₀ / uK x t₀) ^ 2 *
      exp (c₁ t₀ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-pbD (c₁ t₀) s / 2) ≤ Bk x)
    (cBk : ContinuousOn Bk (Icc 0 1)) (hBk : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Bk x)
    (hβ₁ : ∫ x in (0 : ℝ)..1, Bk x ≤ β₁)
    (hK0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ, exp (c₁ t₀ * (σ ^ 2 - s ^ 2) / 2) *
      exp (-pbD (c₁ t₀) s / 2) ≤ Bk₀ σ)
    (cBk₀ : ContinuousOn Bk₀ (Icc 0 1)) (hBk₀ : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ Bk₀ σ)
    (hβ₀ : ∫ σ in (0 : ℝ)..1, Bk₀ σ ≤ β₀)
    (hε₁ : exp (w 1 t₀ + 1) * β₁ ≤ 1 / 16) (hε₂ : 2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀ ≤ 1 / 16)
    (hHd : Hd = |Dc₁| * (1 / c₁ t₀ + 1 / 2))
    (hT : T = |Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + |Dw 1| + 4 * KL + Hd) +
      (|Dc₃| / c₃ t₀ + 2 * (|Dc₁| / 2 + |Dw 1| + KL + Hd))) :
    (∃ DΨ : ℝ → ℝ, UDeriv (Icc (0 : ℝ) 1) (fun x t => u1 x t / u x t - uK1 x t / uK x t) DΨ t₀ ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |DΨ x| ≤ exp (w 1 t₀ + 1) * Bk x * (|Dc₀| / c₀ t₀ +
        2 * (|Dc₁| / (2 * ν) + (|Dw 1| + 3 * (2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀) * T) +
          4 * KL + 2 * (3 * (exp (w 1 t₀ + 1) * β₁) * T) + Hd))) ∧
    (∃ DG : ℝ, HasDerivAt (fun t => ∫ s in (0 : ℝ)..1,
        exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t) (s, 1))) DG t₀ ∧
      |DG| ≤ 2 * exp (w 1 t₀ + 1) * (2 * (|Dc₁| / 2 +
        (|Dw 1| + 3 * (2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀) * T) + KL +
        3 * (exp (w 1 t₀ + 1) * β₁) * T + Hd)) * Bk₀ 1) ∧
    |∫ s in (0 : ℝ)..1, exp (pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, 1))| ≤
      2 * exp (w 1 t₀ + 1) * Bk₀ 1 := by
  have hst := H.step4 hc₀ hc₁ hc₃ hw0 hu2 hmono hKL hK2 cBk hBk hβ₁ hK0 cBk₀ hBk₀ hβ₀ hε₁ hε₂
    hHd hT
  have hν := H.hν
  have hsol := H.sol.self_of_nhds
  have hpos := H.pos.self_of_nhds
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans (hKL 0 hI0)
  have hHd0 : 0 ≤ Hd := by
    rw [hHd]; exact mul_nonneg (abs_nonneg _) (add_nonneg (one_div_nonneg.mpr hc₁.le) (by norm_num))
  have hT0 : 0 ≤ T := by
    have h1 := div_nonneg (abs_nonneg Dc₀) hc₀.le
    have h2 := div_nonneg (abs_nonneg Dc₁) (by linarith : (0 : ℝ) ≤ 2 * ν)
    have h3 := div_nonneg (abs_nonneg Dc₃) hc₃.le
    have h4 := abs_nonneg (Dw 1)
    have h5 := abs_nonneg Dc₁
    rw [hT]; linarith
  have hβ₁0 : 0 ≤ β₁ := (intervalIntegral.integral_nonneg zero_le_one hBk).trans hβ₁
  have hβ₀0 : 0 ≤ β₀ := (intervalIntegral.integral_nonneg zero_le_one hBk₀).trans hβ₀
  have hΘ := exp_pos (w 1 t₀ + 1)
  have hε₁0 : 0 ≤ exp (w 1 t₀ + 1) * β₁ := by positivity
  have hε₂0 : 0 ≤ 2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀ := by
    have := hc₃.le; positivity
  -- the depth
  have cd : ContinuousOn (fun s => pbD (c₁ t₀) s) (Icc 0 1) := by
    have : (fun s => pbD (c₁ t₀) s) = depth (c₁ t₀) 1 := funext (pbD_eq_depth (c₁ t₀))
    rw [this]; exact (continuous_depth _ _).continuousOn
  have hd0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ pbD (c₁ t₀) s := fun s hs => by
    rw [pbD_eq_depth]; exact depth_nonneg hc₁.le hs
  have hWdC : ∀ s ∈ Icc (0 : ℝ) 1, |Dc₁ * ∫ σ in s..1, WdC (c₁ t₀) σ| ≤ Hd * pbD (c₁ t₀) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := depthC_bounds hc₁ hs
    rw [abs_mul, abs_of_nonneg h1, hHd, pbD_eq_depth, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hMχ : ∀ s ∈ Icc (0 : ℝ) 1, |Dl s - DL s| ≤ 3 * (exp (w 1 t₀ + 1) * β₁) * T :=
    fun s hs => (hst s hs).1
  have hDw : ∀ s ∈ Icc (0 : ℝ) 1, |Dw s| ≤
      (|Dw 1| + 3 * (2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀) * T) + Hd * pbD (c₁ t₀) s := by
    intro s hs
    have h1 := (hst s hs).2
    have h2 := hWdC s hs
    set X := Dc₁ * ∫ σ in s..1, WdC (c₁ t₀) σ
    have e : Dw s = (Dw s - Dw 1 + X) + Dw 1 - X := by ring
    rw [e]
    have t1 := abs_sub ((Dw s - Dw 1 + X) + Dw 1) X
    have t2 := abs_add_le (Dw s - Dw 1 + X) (Dw 1)
    linarith
  have hGw : 0 ≤ |Dw 1| + 3 * (2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀) * T := by positivity
  have cE1 : ContinuousOn (fun s => pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, 1))
      (Icc 0 1) :=
    (H.contE.self_of_nhds).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, hI1⟩
  have cDE1 : ContinuousOn (fun s => Dc₁ * (1 ^ 2 - s ^ 2) / 2 + Dw s + Dl s) (Icc 0 1) := by
    have hq : Continuous fun s : ℝ => Dc₁ * (1 ^ 2 - s ^ 2) / 2 := by fun_prop
    exact (hq.continuousOn.add H.cDw).add H.cDl
  have hin := inner_E_bounds hI1 (fun s hs => (hpos s hs).2) hu2 cd hd0 hw0 hKL hMχ hDw hHd0 hGw
    cE1 cDE1 (hK0 1 hI1)
  refine ⟨⟨_, H.psi, fun x hx => ?_⟩, ⟨_, (UDeriv.integral_exp₂ H.udE H.contE).hasDerivAt hI1,
    ?_⟩, hin.1⟩
  · exact dpsi_bound hν hc₀ hx (fun s hs => (hpos s hs).1) (fun s hs => (hpos s hs).2) hsol.cuK
      hsol.cu hsol.cw cd H.cDL H.cDl H.cDw hd0 hw0 hmono hKL hMχ hDw hHd0 hGw (hK2 x hx)
  · exact hin.2

end PBHyp

/-- The arithmetic of the edge value of `ψ`: from `|DΨ(1)| ≤ AℓS`, `0 ≤ ψ(ℓ) ≤ A`, `S ≤ 3T`,
`T ≤ T₀` and `|ℓ'| ≤ T₀/4`, the derivative `(DΨ(1)ℓ - ℓψ(ℓ)ℓ')/ℓ²` of `Ψ(1)/ℓ` is at most
`(7/2)AT₀`. -/
lemma psi_edge_alg {ℓ DΨ ψ₀ ℓ' S T T₀ A : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hA : 0 ≤ A)
    (hDΨ : |DΨ| ≤ A * ℓ * S) (hψ0 : 0 ≤ ψ₀) (hψ : ψ₀ ≤ A) (hS : S ≤ 3 * T) (hT : T ≤ T₀)
    (hℓ' : |ℓ'| ≤ T₀ / 4) :
    |(DΨ * ℓ - ℓ * ψ₀ * ℓ') / ℓ ^ 2| ≤ 7 / 2 * A * T₀ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hT₀ : 0 ≤ T₀ := by linarith [abs_nonneg ℓ']
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ 2), div_le_iff₀ (by positivity)]
  have t1 := abs_sub (DΨ * ℓ) (ℓ * ψ₀ * ℓ')
  rw [abs_mul, abs_of_pos hℓ0, abs_mul, abs_mul, abs_of_pos hℓ0, abs_of_nonneg hψ0] at t1
  have h1 : |DΨ| * ℓ ≤ A * ℓ * (3 * T₀) * ℓ := by
    have : A * ℓ * S ≤ A * ℓ * (3 * T₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h2 : ℓ * ψ₀ * |ℓ'| ≤ ℓ * A * (T₀ / 4) := by
    have := mul_le_mul hψ hℓ' (abs_nonneg _) hA
    nlinarith
  have h3 : ℓ * A * (T₀ / 4) ≤ A * T₀ / 2 * ℓ ^ 2 := by
    have h4 : 0 ≤ A * T₀ * ℓ * (ℓ / 2 - 1 / 4) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA hT₀) hℓ0.le) (by linarith)
    nlinarith
  have h5 : A * ℓ * (3 * T₀) * ℓ = 3 * A * T₀ * ℓ ^ 2 := by ring
  have h6 : 7 / 2 * A * T₀ * ℓ ^ 2 = 3 * A * T₀ * ℓ ^ 2 + A * T₀ / 2 * ℓ ^ 2 := by ring
  linarith

/-- The arithmetic of the edge value of `I/P`: for `X = βℓG/P ≤ Y`, `βℓ|DG|/P ≤ 2YT₀` and
`|β'|/β + 2|ℓ'| + |P_a|/P ≤ (5/2)T₀`, the derivative of `βℓG/P` is at most `(9/2)YT₀`. -/
lemma I_edge_alg {β ℓ G P β' ℓ' DG Pa Y T₀ : ℝ} (hβ : 0 < β) (hℓ : 1 / 2 ≤ ℓ) (hP : 0 < P)
    (hG : 0 ≤ G) (hY : β * ℓ * G / P ≤ Y) (hDG : β * ℓ * |DG| / P ≤ 2 * Y * T₀)
    (hrat : |β'| / β + 2 * |ℓ'| + |Pa| / P ≤ 5 / 2 * T₀) (hT₀ : 0 ≤ T₀) :
    |(((β' * ℓ + β * ℓ') * G + β * ℓ * DG) * P - β * ℓ * G * Pa) / P ^ 2| ≤ 9 / 2 * Y * T₀ := by
  have hℓ0 : 0 < ℓ := by linarith
  set X := β * ℓ * G / P with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < P ^ 2), div_le_iff₀ (by positivity)]
  have e : ((β' * ℓ + β * ℓ') * G + β * ℓ * DG) * P - β * ℓ * G * Pa =
      β' * ℓ * G * P + β * ℓ' * G * P + β * ℓ * DG * P - β * ℓ * G * Pa := by ring
  rw [e]
  have t1 := abs_sub (β' * ℓ * G * P + β * ℓ' * G * P + β * ℓ * DG * P) (β * ℓ * G * Pa)
  have t2 := abs_add_le (β' * ℓ * G * P + β * ℓ' * G * P) (β * ℓ * DG * P)
  have t3 := abs_add_le (β' * ℓ * G * P) (β * ℓ' * G * P)
  have a1 : |β' * ℓ * G * P| = |β'| / β * X * P ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hℓ0, abs_of_nonneg hG, abs_of_pos hP, hX]
    field_simp
  have a2 : |β * ℓ' * G * P| = |ℓ'| / ℓ * X * P ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hG, abs_of_pos hP, hX]
    field_simp
  have a3 : |β * ℓ * DG * P| = β * ℓ * |DG| / P * P ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hℓ0, abs_of_pos hP]
    field_simp
  have a4 : |β * ℓ * G * Pa| = |Pa| / P * X * P ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hℓ0, abs_of_nonneg hG, hX]
    field_simp
  have hℓ' : |ℓ'| / ℓ ≤ 2 * |ℓ'| := by
    rw [div_le_iff₀ hℓ0]; nlinarith [abs_nonneg ℓ']
  have hsum : |β'| / β * X + |ℓ'| / ℓ * X + |Pa| / P * X ≤ 5 / 2 * T₀ * Y := by
    have h1 : |β'| / β + |ℓ'| / ℓ + |Pa| / P ≤ 5 / 2 * T₀ := by linarith
    have h2 : 0 ≤ |β'| / β + |ℓ'| / ℓ + |Pa| / P := by positivity
    calc |β'| / β * X + |ℓ'| / ℓ * X + |Pa| / P * X = (|β'| / β + |ℓ'| / ℓ + |Pa| / P) * X := by
          ring
      _ ≤ 5 / 2 * T₀ * Y := mul_le_mul h1 hY hX0 (by positivity)
  have hP2 : 0 < P ^ 2 := by positivity
  have k1 : (|β'| / β * X + |ℓ'| / ℓ * X + |Pa| / P * X) * P ^ 2 ≤ 5 / 2 * T₀ * Y * P ^ 2 :=
    mul_le_mul_of_nonneg_right hsum hP2.le
  have k2 : β * ℓ * |DG| / P * P ^ 2 ≤ 2 * Y * T₀ * P ^ 2 := mul_le_mul_of_nonneg_right hDG hP2.le
  nlinarith

/-- **The temperature flux at the edge, pulled back**: `I(ℓ)/β = ℓ∫₀^1 e^{E(s,1)}`, where
`E(s, 1) = c₁(1 - s²)/2 + w(ℓs) + log U(ℓs)` and `c₁ = ℓ²a`. -/
lemma innerI_pb {a ℓ : ℝ} (hℓ : 0 < ℓ) {U w : ℝ → ℝ} (hU : ∀ s ∈ Icc (0 : ℝ) 1, 0 < U (ℓ * s)) :
    innerI a (fun s => exp (w s) * U s) ℓ =
      ℓ * ∫ s in (0 : ℝ)..1, exp (pbE (ℓ ^ 2 * a) (fun x => U (ℓ * x)) (fun x => w (ℓ * x)) (s, 1)) := by
  unfold innerI
  rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun τ => exp (a * ℓ ^ 2 / 2) * (exp (-(a * τ ^ 2) / 2) * (exp (w τ) * U τ))) hℓ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h' : (∫ τ in (0 : ℝ)..ℓ, exp (a * ℓ ^ 2 / 2) * (exp (-(a * τ ^ 2) / 2) * (exp (w τ) * U τ)))
      = ℓ * ∫ s in (0 : ℝ)..1, exp (a * ℓ ^ 2 / 2) *
        (exp (-(a * (ℓ * s) ^ 2) / 2) * (exp (w (ℓ * s)) * U (ℓ * s))) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
  rw [h']
  refine congrArg (fun I => ℓ * I) (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  simp only [pbE]
  have e : a * ℓ ^ 2 / 2 + -(a * (ℓ * s) ^ 2) / 2 = ℓ ^ 2 * a * (1 ^ 2 - s ^ 2) / 2 := by ring
  rw [exp_add, exp_add, exp_log (hU s hs), ← e, exp_add]
  ring

/-! ### The differentiated estimates in the regime -/

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **`coldregv3:correction-derivatives` for `χ` and `φ`, along an arbitrary curve** (Theorem
`coldregv3:theorem`, Step 4, in the paper's regime with the cut `Z` held fixed). Let
`t ↦ (a, z, θ, β)` be differentiable at `t₀` (and `μ = aσ(b)` along it), with `a(t₀)` large,
`|z - c₀| < 1`, `z + Z > 64`, `0 ≤ Z + c₀ < 7a`, and `q = e^θ/(νP²)` with
`20000(1 + β)q < 1`. Then for any class solutions `(U_t, w_t)` near `t₀` and every `x ∈ [0, 1]`,
the pulled-back corrections `χ(ℓx) = log(U/U_K)(ℓx)` and `φ(ℓx) = w(ℓx) - w_θ(ℓx)` are
differentiable at `t₀`, with
`|∂χ| ≤ 1200 q T`, `|∂φ| ≤ 2400 βq T`, `T = 13100a|a'| + 80a|z'| + 4|θ'| + |β'|/β`.
For `p = a, z` this is `≤ Ca q` resp. `≤ Caβq` (the paper's `H_p = aZ`), for `p = θ` and
`p = D_β` (`β' = β`) it is `≤ Cq` resp. `≤ Cβq`. -/
theorem cold_corrections_curve (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ Z : ℝ, ∀ {a z θ β : ℝ → ℝ}
      {t₀ a' z' θ' β' μ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ → HasDerivAt β β' t₀ →
      HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀ →
      A < a t₀ → (∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) → 64 < z t₀ + Z → 0 ≤ Z + c₀ → Z + c₀ < 7 * a t₀ →
      0 < β t₀ → 20000 * (1 + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) < 1 →
      ∀ U U' w w' : ℝ → ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ Z (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ Dχ Dφ : ℝ,
        HasDerivAt (fun t => log (U t (ellZ c₀ Z (a t) * x) /
          UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t) * x))) Dχ t₀ ∧
        HasDerivAt (fun t => w t (ellZ c₀ Z (a t) * x) -
          (θ t - depth (a t) (ellZ c₀ Z (a t)) (ellZ c₀ Z (a t) * x))) Dφ t₀ ∧
        |Dχ| ≤ 1200 * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
          (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) ∧
        |Dφ| ≤ 2400 * β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
          (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) ∧
      (∃ Dψ : ℝ, HasDerivAt (fun t => U' t (ellZ c₀ Z (a t)) / U t (ellZ c₀ Z (a t)) -
          UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) / UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t)))
          Dψ t₀ ∧
        |Dψ| ≤ 320 * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
          (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) ∧
      (∃ DI : ℝ, HasDerivAt (fun t => β t * innerI (a t) (fun s => exp (w t s) * U t s)
          (ellZ c₀ Z (a t)) / Pstar (a t)) DI t₀ ∧
        |DI| ≤ 800 * β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
          (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) ∧
      (∃ Dwf Dlf : ℝ → ℝ,
        UDeriv (Icc (0 : ℝ) 1) (fun x t => w t (ellZ c₀ Z (a t) * x)) Dwf t₀ ∧
        UDeriv (Icc (0 : ℝ) 1) (fun x t => log (U t (ellZ c₀ Z (a t) * x))) Dlf t₀ ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          |Dwf x| ≤ |θ'| + 2400 * β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) +
            2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x ∧
          |Dlf x| ≤ 1300 * a t₀ * |a'| + 8 * a t₀ * |z'| +
            1200 * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) := by
  obtain ⟨A', hA'4, hkp⟩ := kparam_curve hF hY
  refine ⟨max 400 A', le_max_left _ _, ?_⟩
  intro ν hν c₀ Z a z θ β t₀ a' z' θ' β' μ' ha hz hθ hβd hμ hA hz0 hh0 hZ0 hZ1 hβ0 hq U U' w w'
    hcl
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha400 : 400 < a t₀ := lt_of_le_of_lt (le_max_left _ _) hA
  have hA'a : A' ≤ a t₀ := (le_max_right _ _).trans hA.le
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400.le
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) := ⟨_, rfl⟩
  rw [← hq₀] at hq ⊢
  have hq0 : 0 < q₀ := by rw [hq₀]; positivity
  have he1 : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos 1
  have hβq : 0 < β t₀ * q₀ := mul_pos hβ0 hq0
  have hq1 : 20000 * q₀ < 1 := by nlinarith
  have hq2 : 20000 * (β t₀ * q₀) < 1 := by nlinarith
  ------------------------------------------------------------------
  -- the regime near `t₀`
  have hac : ContinuousAt a t₀ := ha.continuousAt
  have hzc : ContinuousAt z t₀ := hz.continuousAt
  have hθc : ContinuousAt θ t₀ := hθ.continuousAt
  have hβc : ContinuousAt β t₀ := hβd.continuousAt
  have hPc0 : ContinuousAt Pstar (a t₀) := (hasDerivAt_Pstar ha0).continuousAt
  have ev_a : ∀ᶠ t in 𝓝 t₀, 400 ≤ a t :=
    (hac.tendsto.eventually (lt_mem_nhds ha400)).mono fun t h => h.le
  have ev_z : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := by
    exact hz0
  have ev_h : ∀ᶠ t in 𝓝 t₀, 64 ≤ z t + Z := by
    have : ContinuousAt (fun t => z t + Z) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hh0)).mono fun t h => h.le
  have ev_Z : ∀ᶠ t in 𝓝 t₀, Z + c₀ ≤ 7 * a t := by
    have : ContinuousAt (fun t => 7 * a t) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hZ1)).mono fun t h => h.le
  have ev_β : ∀ᶠ t in 𝓝 t₀, 0 < β t := hβc.tendsto.eventually (lt_mem_nhds hβ0)
  have hS1v : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) < 1 / 2 := by
    have e : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) = 144 * exp 1 * q₀ := by
      rw [hq₀, exp_add]; ring
    rw [e]; nlinarith
  have hS2v : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 < 1 / 2 := by
    have e : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 =
        432 * exp 1 * ν * (β t₀ * q₀) := by
      rw [hq₀, exp_add]; field_simp; norm_num
    rw [e]
    have : exp 1 * ν ≤ exp 1 := by nlinarith [hν.2]
    nlinarith
  have ev_S : ∀ᶠ t in 𝓝 t₀, 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
      27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2 := by
    have hden1 : ν * Pstar (a t₀) ^ 2 ≠ 0 := (mul_pos hν0 (pow_pos hP0 2)).ne'
    have hden2 : Pstar (a t₀) ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
    have c1 : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2)) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => ν * Pstar (a t) ^ 2) t₀) hden1
    have c2 : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => Pstar (a t) ^ 2) t₀) hden2
    filter_upwards [c1.tendsto.eventually (gt_mem_nhds hS1v),
      c2.tendsto.eventually (gt_mem_nhds hS2v)] with t h1 h2
    exact ⟨h1.le, h2.le⟩
  have ev_DH : ∀ᶠ t in 𝓝 t₀, ColdData ν (a t) (muK K ν c₀ (a t) (z t)) (ellZ c₀ Z (a t))
      (Pstar (a t)) 16 (UKc K ν c₀ (a t) (z t)) (UKc' K K' ν c₀ (a t) (z t)) := by
    filter_upwards [ev_a, ev_h, ev_Z, ev_z] with t h1 h2 h3 h4
    exact (hF.coldDataH_regimeZ hν h1 h2 hZ0 h3 h4).1
  ------------------------------------------------------------------
  -- the data at `t₀`
  have hDH₀ := hF.coldDataH_regimeZ hν ha400.le hh0.le hZ0 hZ1.le hz0.self_of_nhds
  have hD₀ := hDH₀.1
  have hℓ0 : 0 < ellZ c₀ Z (a t₀) := hD₀.hℓ
  have hℓ1 : ellZ c₀ Z (a t₀) ≤ 1 := hD₀.hℓ1
  have hℓ12 : 1 / 2 ≤ ellZ c₀ Z (a t₀) := by
    have h1 : (Z + c₀) / Pstar (a t₀) ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; nlinarith
    show 1 / 2 ≤ 1 - (Z + c₀) / Pstar (a t₀)
    linarith
  have hcl₀ := hcl.self_of_nhds
  obtain ⟨hφb, hUb, hmono⟩ := ColdClass.regime_bounds hD₀ hβ0 hS1v.le hS2v.le hcl₀
  have hφ₀ : ∀ ξ ∈ Icc 0 (ellZ c₀ Z (a t₀)),
      w t₀ ξ - (θ t₀ - depth (a t₀) (ellZ c₀ Z (a t₀)) ξ) ≤ 1 / 2 := by
    intro ξ hξ
    refine (hφb ξ hξ).trans ?_
    have e : 18 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 =
        2 / 3 * (27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2) := by ring
    rw [e]; linarith
  have hU₀ : ∀ ξ ∈ Icc 0 (ellZ c₀ Z (a t₀)), 0 < U t₀ ξ ∧ U t₀ ξ ≤ 2 := by
    intro ξ hξ
    obtain ⟨h1, -, h3, -, -⟩ := hUb ξ hξ
    refine ⟨h1, ?_⟩
    have hK := hD₀.pos ξ hξ
    have hK1 := hD₀.le_one ξ hξ
    have h4 : log (U t₀ ξ / UKc K ν c₀ (a t₀) (z t₀) ξ) ≤ log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [Real.log_le_log_iff (div_pos h1 hK) two_pos, div_le_iff₀ hK] at h4
    nlinarith
  obtain ⟨hK2', hK0', cBk, cBk₀, hBk, hBk₀, hβ₁, hβ₀'⟩ :=
    pb_kernels hν0 hℓ0 hℓ1 hP0 hDH₀.2.1 hDH₀.2.2
  have hε₁ : exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := by
    have e : exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2)) = 144 * exp 1 * q₀ := by
      rw [hq₀, exp_add]; ring
    rw [e]; nlinarith
  have hε₂ : 2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
      (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := by
    have e : 2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
        (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2)) = 288 * exp 1 * ν * (β t₀ * q₀) := by
      rw [hq₀, exp_add]; field_simp; norm_num
    rw [e]
    have : exp 1 * ν ≤ exp 1 := by nlinarith [hν.2]
    nlinarith
  ------------------------------------------------------------------
  -- the family is uniformly differentiable (`PBHyp`)
  obtain ⟨ℓ', hℓd, hℓ'b⟩ := hasDerivAt_ellZ (c₀ := c₀) (Z := Z) ha (by linarith) hZ0
  have hℓ'7 : |ℓ'| * Pstar (a t₀) ≤ 7 * a t₀ * |a'| :=
    hℓ'b.trans (mul_le_mul_of_nonneg_right hZ1.le (abs_nonneg _))
  obtain ⟨DL, Dl, Dw, H, hDw1⟩ := cold_family_PBHyp (CB := 16) (P := fun t => Pstar (a t))
    (μ := fun t => muK K ν c₀ (a t) (z t)) (ℓ := fun t => ellZ c₀ Z (a t))
    (UK := fun t => UKc K ν c₀ (a t) (z t)) (UK' := fun t => UKc' K K' ν c₀ (a t) (z t))
    hν0 ha hμ hℓd hβd hθ ev_DH ev_β ev_S hcl hφ₀ hU₀ hmono hK2' cBk hBk hβ₁ hK0' cBk₀ hBk₀
    hβ₀' hε₁ hε₂
  ------------------------------------------------------------------
  -- the Kummer derivative `K_L` (`coldregv3:Kparameter` along the pulled-back curve)
  have hζℓ : xiM c₀ (a t₀) (z t₀) - ellZ c₀ Z (a t₀) = (z t₀ + Z) / Pstar (a t₀) := by
    show 1 + (z t₀ - c₀) / Pstar (a t₀) - (1 - (Z + c₀) / Pstar (a t₀)) = _
    field_simp; ring
  have hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ 1300 * a t₀ * |a'| + 8 * a t₀ * |z'| := by
    intro s hs
    have hξd : HasDerivAt (fun t => ellZ c₀ Z (a t) * s) (ℓ' * s) t₀ := hℓd.mul_const s
    have ev0 : ∀ᶠ t in 𝓝 t₀, 0 ≤ ellZ c₀ Z (a t) * s := by
      filter_upwards [ev_DH] with t ht; exact mul_nonneg ht.hℓ.le hs.1
    have hζξ : 64 / Pstar (a t₀) ≤ xiM c₀ (a t₀) (z t₀) - ellZ c₀ Z (a t₀) * s := by
      have h1 : ellZ c₀ Z (a t₀) * s ≤ ellZ c₀ Z (a t₀) := by nlinarith [hs.2]
      have h2 : 64 / Pstar (a t₀) ≤ (z t₀ + Z) / Pstar (a t₀) :=
        div_le_div_of_nonneg_right hh0.le hP0.le
      linarith
    have hξζ : ellZ c₀ Z (a t₀) * s < xiM c₀ (a t₀) (z t₀) := by
      have : 0 < 64 / Pstar (a t₀) := by positivity
      linarith
    obtain ⟨D, hDd, hDb⟩ := hkp ν hν c₀ ha hz hξd hA'a hz0.self_of_nhds ev0 hξζ
    have e : DL s = D := (H.hL.hasDerivAt hs).unique hDd
    rw [e]
    refine hDb.trans (kparam_pb_le ha0.le hP0 (abs_nonneg _) (abs_nonneg _) hζξ hℓ'7 hs ?_)
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hs.2
  ------------------------------------------------------------------
  -- Step 4
  have hw0 : ∀ s ∈ Icc (0 : ℝ) 1, w t₀ (ellZ c₀ Z (a t₀) * s) ≤
      w t₀ (ellZ c₀ Z (a t₀) * 1) + 1 - pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) s := by
    intro s hs
    rw [mul_one, hcl₀.wℓ]
    have h1 := hφ₀ (ellZ c₀ Z (a t₀) * s) ⟨mul_nonneg hℓ0.le hs.1, by nlinarith [hs.2]⟩
    rw [depth_scale hℓ0, ← pbD_eq_depth, mul_comm (a t₀)] at h1
    linarith
  have hu2 : ∀ s ∈ Icc (0 : ℝ) 1, U t₀ (ellZ c₀ Z (a t₀) * s) ≤ 2 := fun s hs =>
    (hU₀ _ ⟨mul_nonneg hℓ0.le hs.1, by nlinarith [hs.2]⟩).2
  have hmono' : MonotoneOn (fun s => U t₀ (ellZ c₀ Z (a t₀) * s) /
      UKc K ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀) * s)) (Icc 0 1) := by
    intro s hs r hr hsr
    exact hmono ⟨mul_nonneg hℓ0.le hs.1, by nlinarith [hs.2]⟩
      ⟨mul_nonneg hℓ0.le hr.1, by nlinarith [hr.2]⟩ (mul_le_mul_of_nonneg_left hsr hℓ0.le)
  have hε₁' : exp (w t₀ (ellZ c₀ Z (a t₀) * 1) + 1) * (144 / (ν * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := by
    rw [mul_one, hcl₀.wℓ]; exact hε₁
  have hε₂' : 2 * exp (w t₀ (ellZ c₀ Z (a t₀) * 1) + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
      (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := by
    rw [mul_one, hcl₀.wℓ]; exact hε₂
  obtain ⟨Tv, hTv⟩ : ∃ Tv : ℝ, Tv = |2 * ellZ c₀ Z (a t₀) * ℓ'| / ellZ c₀ Z (a t₀) ^ 2 + 2 * (|2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| / (2 * ν) + |Dw 1| + 4 * (1300 * a t₀ * |a'| + 8 * a t₀ * |z'|) + |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| * (1 / (ellZ c₀ Z (a t₀) ^ 2 * a t₀) + 1 / 2)) + (|2 * ellZ c₀ Z (a t₀) * ℓ' * β t₀ + ellZ c₀ Z (a t₀) ^ 2 * β'| / (ellZ c₀ Z (a t₀) ^ 2 * β t₀) + 2 * (|2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| / 2 + |Dw 1| + (1300 * a t₀ * |a'| + 8 * a t₀ * |z'|) + |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| * (1 / (ellZ c₀ Z (a t₀) ^ 2 * a t₀) + 1 / 2))) := ⟨_, rfl⟩
  have hstep := H.step4 (KL := 1300 * a t₀ * |a'| + 8 * a t₀ * |z'|) (Hd := _) (T := Tv)
    (pow_pos hℓ0 2) (mul_pos (pow_pos hℓ0 2) ha0) (mul_pos (pow_pos hℓ0 2) hβ0) hw0 hu2 hmono'
    hKL hK2' cBk hBk hβ₁ hK0' cBk₀ hBk₀ hβ₀' hε₁' hε₂' rfl hTv
  have hedge := H.step4_edge (KL := 1300 * a t₀ * |a'| + 8 * a t₀ * |z'|) (Hd := _) (T := Tv)
    (pow_pos hℓ0 2) (mul_pos (pow_pos hℓ0 2) ha0) (mul_pos (pow_pos hℓ0 2) hβ0) hw0 hu2 hmono'
    hKL hK2' cBk hBk hβ₁ hK0' cBk₀ hBk₀ hβ₀' hε₁' hε₂' rfl hTv
  rw [hDw1] at hTv
  have hT : Tv ≤ 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ := by
    rw [hTv]
    exact step4_T_le (ν := ν) (θ' := θ') (β' := β') hν.1 ha400.le hP270 hℓ12 hℓ1 hβ0 hℓ'7
      (rfl : 1300 * a t₀ * |a'| + 8 * a t₀ * |z'| = _)
  have haz := mul_nonneg ha0.le (abs_nonneg z')
  have haa := mul_nonneg ha0.le (abs_nonneg a')
  have hbb := div_nonneg (abs_nonneg β') hβ0.le
  have hθ0 := abs_nonneg θ'
  have hT₀ : 0 ≤ 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ := by
    linarith only [haz, haa, hbb, hθ0]
  have hℓ2 : HasDerivAt (fun t => ellZ c₀ Z (a t) ^ 2) (2 * ellZ c₀ Z (a t₀) * ℓ') t₀ := by
    have := hℓd.pow 2; refine this.congr_deriv ?_; simp
  have hc1 := hℓ2.mul ha
  -- `|ℓ'| ≤ |a'|/4 ≤ T₀/4`, `|a'| ≤ T₀`
  have hP8 : 8 ≤ Pstar (a t₀) := by nlinarith only [hP270, ha400]
  have hs4 : |ℓ'| ≤ |a'| / 4 := by
    have h1 : 28 * a t₀ ≤ Pstar (a t₀) := by nlinarith only [hP270, ha400]
    have h2 : |a'| * (28 * a t₀) ≤ |a'| * Pstar (a t₀) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    by_contra h
    push Not at h
    have h3 : |a'| / 4 * Pstar (a t₀) < |ℓ'| * Pstar (a t₀) := mul_lt_mul_of_pos_right h hP0
    linarith only [h2, h3, hℓ'7]
  have haT : |a'| ≤ 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ := by
    have : |a'| ≤ a t₀ * |a'| := by nlinarith only [ha400, abs_nonneg a']
    linarith only [this, haz, haa, hbb, hθ0]
  have hβT : |β'| / β t₀ ≤ 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ := by
    linarith only [haz, haa, hθ0]
  -- the smallness `ε₁, ε₂ ≤ 1/16`
  have hε₁v : exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := hε₁
  have hε₂v : 2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
      (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2)) ≤ 1 / 16 := hε₂
  have hDc0 : 0 ≤ |2 * ellZ c₀ Z (a t₀) * ℓ'| / ellZ c₀ Z (a t₀) ^ 2 := by positivity
  have hDc1 : 0 ≤ |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| /
      (2 * ν) := by positivity
  have hDc3 : 0 ≤ |2 * ellZ c₀ Z (a t₀) * ℓ' * β t₀ + ellZ c₀ Z (a t₀) ^ 2 * β'| /
      (ellZ c₀ Z (a t₀) ^ 2 * β t₀) := by have := hβ0.le; positivity
  have hHdn : 0 ≤ |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| *
      (1 / (ellZ c₀ Z (a t₀) ^ 2 * a t₀) + 1 / 2) := by have := ha0.le; positivity
  have hKLn : 0 ≤ 1300 * a t₀ * |a'| + 8 * a t₀ * |z'| := by linarith only [haz, haa]
  have hD12 : 0 ≤ |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| / 2 :=
    div_nonneg (abs_nonneg _) zero_le_two
  have hTv0 : 0 ≤ Tv := by
    rw [hTv]
    linarith only [hDc0, hDc1, hDc3, hHdn, hKLn, hD12, hθ0]
  have hε₁T := mul_le_mul_of_nonneg_right hε₁v hTv0
  have hε₂T := mul_le_mul_of_nonneg_right hε₂v hTv0
  have hν1 : exp 1 * ν ≤ exp 1 := by nlinarith only [hν.2, he0]
  have heq : exp 1 * q₀ ≤ 2.72 * q₀ := mul_le_mul_of_nonneg_right he1.le hq0.le
  have heβq : exp 1 * (β t₀ * q₀) ≤ 2.72 * (β t₀ * q₀) :=
    mul_le_mul_of_nonneg_right he1.le hβq.le
  have hνβq : exp 1 * ν * (β t₀ * q₀) ≤ exp 1 * (β t₀ * q₀) :=
    mul_le_mul_of_nonneg_right hν1 hβq.le
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  ------------------------------------------------------------------
  -- the derivatives of `χ` and `φ`
  · obtain ⟨b1, b2⟩ := hstep x hx
    rw [mul_one, hcl₀.wℓ] at b1
    rw [mul_one, hcl₀.wℓ, hDw1] at b2
    have hχd : HasDerivAt (fun t => log (U t (ellZ c₀ Z (a t) * x) /
        UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t) * x))) (Dl x - DL x) t₀ := by
      have h1 := (H.hl.hasDerivAt hx).sub (H.hL.hasDerivAt hx)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [H.pos] with t ht
      exact log_div (ht x hx).2.ne' (ht x hx).1.ne'
    have hpbd : HasDerivAt (fun t => pbD (ellZ c₀ Z (a t) ^ 2 * a t) x)
        ((∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ) *
          (2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a')) t₀ := by
      have h := (hasDerivAt_depth_param (ellZ c₀ Z (a t₀) ^ 2 * a t₀) hx).comp t₀ hc1
      have e : (fun t => pbD (ellZ c₀ Z (a t) ^ 2 * a t) x) =
          (fun c => depth c 1 x) ∘ (fun t => ellZ c₀ Z (a t) ^ 2 * a t) :=
        funext fun t => pbD_eq_depth _ _
      rw [e]; exact h
    have hφd : HasDerivAt (fun t => w t (ellZ c₀ Z (a t) * x) -
        (θ t - depth (a t) (ellZ c₀ Z (a t)) (ellZ c₀ Z (a t) * x)))
        (Dw x - θ' + (∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ) *
          (2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a')) t₀ := by
      have h1 := ((H.hw.hasDerivAt hx).sub hθ).add hpbd
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ev_DH] with t ht
      show _ = w t (ellZ c₀ Z (a t) * x) - θ t + pbD (ellZ c₀ Z (a t) ^ 2 * a t) x
      rw [pbD_eq_depth, mul_comm (ellZ c₀ Z (a t) ^ 2) (a t), ← depth_scale ht.hℓ]
      ring
    refine ⟨_, _, hχd, hφd, ?_, ?_⟩
    · refine b1.trans ?_
      have e : 3 * (exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2))) = 432 * exp 1 * q₀ := by
        rw [hq₀, exp_add]; ring
      rw [e]
      calc 432 * exp 1 * q₀ * Tv ≤ 432 * exp 1 * q₀ *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ ≤ 1200 * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [heq, hq0]) hT₀
    · have e2 : Dw x - θ' + (∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ) *
          (2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a') =
          Dw x - θ' + (2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a') *
            ∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ := by ring
      rw [e2]
      refine b2.trans ?_
      have e : 3 * (2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
          (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2))) =
          864 * (exp 1 * ν * (β t₀ * q₀)) := by
        rw [hq₀, exp_add]; field_simp; try norm_num
      rw [e]
      calc 864 * (exp 1 * ν * (β t₀ * q₀)) * Tv ≤ 864 * (exp 1 * ν * (β t₀ * q₀)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ ≤ 2400 * β t₀ * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| +
            |β'| / β t₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [hνβq, heβq, hβq]) hT₀
  ------------------------------------------------------------------
  -- the edge value `ψ(ℓ)`
  · obtain ⟨⟨DΨ, hΨud, hΨb⟩, -, -⟩ := hedge
    have hb := hΨb 1 hI1
    rw [mul_one, hcl₀.wℓ, hDw1, kernelB_self] at hb
    obtain ⟨-, -, -, hψle, hψge⟩ := hUb (ellZ c₀ Z (a t₀)) ⟨hℓ0.le, le_rfl⟩
    rw [kernelB_self] at hψle
    have hΨd := (hΨud.hasDerivAt hI1).div hℓd hℓ0.ne'
    refine ⟨_, hΨd.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [ev_DH] with t ht
      simp only [mul_one, Pi.div_apply]
      rw [mul_div_assoc, mul_div_assoc, ← mul_sub, mul_div_cancel_left₀ _ ht.hℓ.ne']
    · simp only [mul_one]
      set ψ₀ := U' t₀ (ellZ c₀ Z (a t₀)) / U t₀ (ellZ c₀ Z (a t₀)) -
        UKc' K K' ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) /
          UKc K ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) with hψ₀
      have eΨ : ellZ c₀ Z (a t₀) * U' t₀ (ellZ c₀ Z (a t₀)) / U t₀ (ellZ c₀ Z (a t₀)) -
          ellZ c₀ Z (a t₀) * UKc' K K' ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) /
            UKc K ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) = ellZ c₀ Z (a t₀) * ψ₀ := by
        rw [hψ₀]; ring
      rw [eΨ]
      set A := exp (θ t₀ + 1) * 16 / ν * (1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2) with hA
      have hA0 : 0 ≤ A := by rw [hA]; have := hν0.le; positivity
      have hDΨ : |DΨ 1| ≤ A * ellZ c₀ Z (a t₀) * (3 * Tv) := by
        refine hb.trans ?_
        have e : A * ellZ c₀ Z (a t₀) * (3 * Tv) = exp (θ t₀ + 1) * (16 * ellZ c₀ Z (a t₀) / ν *
            (1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2)) * (3 * Tv) := by rw [hA]; ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (by have := hν0.le; positivity)
        linarith only [hTv, hε₁T, hε₂T, hDc0, hDc1, hDc3, hHdn, hKLn, hD12, hθ0]
      have hψA : ψ₀ ≤ A := hψle.trans (le_of_eq (by rw [hA]))
      have key := psi_edge_alg hℓ12 hA0 hDΨ hψge hψA le_rfl hT
        (hs4.trans (by linarith only [haT]))
      refine key.trans ?_
      have hAle : 7 / 2 * A ≤ 320 * Pstar (a t₀) * q₀ := by
        have h0 : 1 / Pstar (a t₀) ^ 2 ≤ 1 / Pstar (a t₀) := by
          rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith only [hP8]
        have e2 : 2 / Pstar (a t₀) = 1 / Pstar (a t₀) + 1 / Pstar (a t₀) := by ring
        have h1 : 1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2 ≤ 2 / Pstar (a t₀) := by
          linarith only [h0, e2]
        have e : exp (θ t₀ + 1) * 16 / ν * (2 / Pstar (a t₀)) =
            32 * (exp 1 * (Pstar (a t₀) * q₀)) := by
          rw [hq₀, exp_add]; field_simp; try norm_num
        have h2 : A ≤ 32 * (exp 1 * (Pstar (a t₀) * q₀)) := by
          rw [hA, ← e]
          exact mul_le_mul_of_nonneg_left h1 (by have := hν0.le; positivity)
        have h3 : 0 ≤ Pstar (a t₀) * q₀ := by positivity
        have h4 : exp 1 * (Pstar (a t₀) * q₀) ≤ 2.72 * (Pstar (a t₀) * q₀) :=
          mul_le_mul_of_nonneg_right he1.le h3
        linarith only [h2, h4, h3]
      exact mul_le_mul_of_nonneg_right hAle hT₀
  ------------------------------------------------------------------
  -- the edge value `I(ℓ)/P`
  · obtain ⟨-, ⟨DG, hGd, hGb⟩, hG0b⟩ := hedge
    rw [mul_one, hcl₀.wℓ, hDw1, kernelB_self] at hGb
    rw [mul_one, hcl₀.wℓ, kernelB_self] at hG0b
    have hPd : HasDerivAt (fun t => Pstar (a t))
        ((Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a') t₀ :=
      (hasDerivAt_Pstar ha0).comp t₀ ha
    have hId := ((hβd.mul hℓd).mul hGd).div hPd hP0.ne'
    refine ⟨_, hId.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [ev_DH, H.pos] with t ht hpos
      show β t * innerI (a t) (fun s => exp (w t s) * U t s) (ellZ c₀ Z (a t)) / Pstar (a t) =
        β t * ellZ c₀ Z (a t) * _ / Pstar (a t)
      rw [innerI_pb ht.hℓ fun s hs => (hpos s hs).2, mul_assoc]
    · set G₀ := ∫ s in (0 : ℝ)..1, exp (pbE (ellZ c₀ Z (a t₀) ^ 2 * a t₀)
        (fun x => U t₀ (ellZ c₀ Z (a t₀) * x)) (fun x => w t₀ (ellZ c₀ Z (a t₀) * x)) (s, 1))
        with hG₀
      have hG0 : 0 ≤ G₀ := intervalIntegral.integral_nonneg zero_le_one fun s _ => (exp_pos _).le
      rw [abs_of_nonneg hG0] at hG0b
      set Y := 64 * exp 1 * (β t₀ * q₀) with hY
      have hkB : 16 / ellZ c₀ Z (a t₀) * (1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2) ≤
          32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)) := by
        have h0 : 1 / Pstar (a t₀) ^ 2 ≤ 1 / Pstar (a t₀) := by
          rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith only [hP8]
        have e2 : 2 / Pstar (a t₀) = 1 / Pstar (a t₀) + 1 / Pstar (a t₀) := by ring
        have e : 32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)) =
            16 / ellZ c₀ Z (a t₀) * (2 / Pstar (a t₀)) := by field_simp; try ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith only [h0, e2]) (by positivity)
      have hbase : β t₀ * ellZ c₀ Z (a t₀) * (2 * exp (θ t₀ + 1) *
          (32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)))) / Pstar (a t₀) ≤ Y := by
        have e : β t₀ * ellZ c₀ Z (a t₀) * (2 * exp (θ t₀ + 1) *
            (32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)))) / Pstar (a t₀) =
            64 * (exp 1 * ν * (β t₀ * q₀)) := by
          rw [hq₀, exp_add]; field_simp; try norm_num
        rw [e, hY]
        linarith only [hνβq]
      have hYX : β t₀ * ellZ c₀ Z (a t₀) * G₀ / Pstar (a t₀) ≤ Y := by
        refine le_trans ?_ hbase
        apply div_le_div_of_nonneg_right _ hP0.le
        apply mul_le_mul_of_nonneg_left _ (by have := hβ0.le; positivity)
        exact hG0b.trans (mul_le_mul_of_nonneg_left hkB (by positivity))
      have hDG : β t₀ * ellZ c₀ Z (a t₀) * |DG| / Pstar (a t₀) ≤
          2 * Y * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
        have h1 : |DG| ≤ 2 * exp (θ t₀ + 1) * (2 * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| +
            4 * |θ'| + |β'| / β t₀)) * (32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀))) := by
          refine hGb.trans ?_
          apply mul_le_mul _ hkB (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith only [hT, hTv, hε₁T, hε₂T, hDc0, hDc1, hDc3, hHdn, hKLn, hD12, hθ0]
        have e : β t₀ * ellZ c₀ Z (a t₀) * (2 * exp (θ t₀ + 1) * (2 * (13100 * a t₀ * |a'| +
            80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) *
            (32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)))) / Pstar (a t₀) =
            2 * (64 * (exp 1 * ν * (β t₀ * q₀))) * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| +
              4 * |θ'| + |β'| / β t₀) := by
          rw [hq₀, exp_add]; field_simp; try ring
        calc β t₀ * ellZ c₀ Z (a t₀) * |DG| / Pstar (a t₀) ≤
            β t₀ * ellZ c₀ Z (a t₀) * (2 * exp (θ t₀ + 1) * (2 * (13100 * a t₀ * |a'| +
              80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) *
              (32 / (ellZ c₀ Z (a t₀) * Pstar (a t₀)))) / Pstar (a t₀) := by
              apply div_le_div_of_nonneg_right _ hP0.le
              exact mul_le_mul_of_nonneg_left h1 (by have := hβ0.le; positivity)
          _ = _ := e
          _ ≤ 2 * Y * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
              rw [hY]
              exact mul_le_mul_of_nonneg_right (by linarith only [hνβq]) hT₀
      have hrat : |β'| / β t₀ + 2 * |ℓ'| +
          |(Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a'| / Pstar (a t₀) ≤
          5 / 2 * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
        have hP' : |Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1| ≤ Pstar (a t₀) := by
          have h1 : 1 / (2 * a t₀) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha400]
          have h2 : 0 ≤ Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1 := by positivity
          rw [abs_of_nonneg h2]
          have h5 := mul_le_mul_of_nonneg_left h1 hP0.le
          linarith only [h5, hP8]
        have h3 : |(Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a'| / Pstar (a t₀) ≤ |a'| := by
          rw [abs_mul, div_le_iff₀ hP0]
          have := mul_le_mul_of_nonneg_right hP' (abs_nonneg a')
          linarith only [this]
        linarith only [hβT, hs4, h3, haT]
      have key := I_edge_alg hβ0 hℓ12 hP0 hG0 hYX hDG hrat hT₀
      refine key.trans ?_
      rw [hY]
      exact mul_le_mul_of_nonneg_right (by linarith only [heβq, hβq]) hT₀

  ------------------------------------------------------------------
  -- the uniform derivatives of `w` and `log U` along the curve
  · have hDc := Dc1_bound ha400.le hP270 hℓ12 hℓ1 hℓ'7
    refine ⟨Dw, Dl, H.hw, H.hl, fun x hx => ?_⟩
    obtain ⟨b1, b2⟩ := hstep x hx
    rw [mul_one, hcl₀.wℓ] at b1
    rw [mul_one, hcl₀.wℓ, hDw1] at b2
    have hε2 : 3 * (2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
        (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2))) * Tv ≤
        2400 * β t₀ * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
      have e : 3 * (2 * exp (θ t₀ + 1) * (ellZ c₀ Z (a t₀) ^ 2 * β t₀) *
          (144 / (ellZ c₀ Z (a t₀) ^ 2 * Pstar (a t₀) ^ 2))) =
          864 * (exp 1 * ν * (β t₀ * q₀)) := by
        rw [hq₀, exp_add]; field_simp; try norm_num
      rw [e]
      calc 864 * (exp 1 * ν * (β t₀ * q₀)) * Tv ≤ 864 * (exp 1 * ν * (β t₀ * q₀)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ ≤ 2400 * β t₀ * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| +
            |β'| / β t₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [hνβq, heβq, hβq]) hT₀
    have hε1 : 3 * (exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2))) * Tv ≤
        1200 * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
      have e : 3 * (exp (θ t₀ + 1) * (144 / (ν * Pstar (a t₀) ^ 2))) = 432 * exp 1 * q₀ := by
        rw [hq₀, exp_add]; ring
      rw [e]
      calc 432 * exp 1 * q₀ * Tv ≤ 432 * exp 1 * q₀ *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ ≤ 1200 * q₀ * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [heq, hq0]) hT₀
    -- `|Dc₁ ∫_x^1 W_c| ≤ H d(x) ≤ 2|a'| d(x)`
    have hc10 : 0 < ellZ c₀ Z (a t₀) ^ 2 * a t₀ := mul_pos (pow_pos hℓ0 2) ha0
    obtain ⟨hW1, hW2⟩ := depthC_bounds hc10 hx
    have hd0 : 0 ≤ pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x := by
      rw [pbD_eq_depth]; exact depth_nonneg hc10.le hx
    have hWX : |(2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a') *
        ∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ| ≤
        2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x := by
      rw [abs_mul, abs_of_nonneg hW1, ← pbD_eq_depth] at *
      calc _ ≤ |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| *
            ((1 / (ellZ c₀ Z (a t₀) ^ 2 * a t₀) + 1 / 2) * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) :=
            mul_le_mul_of_nonneg_left hW2 (abs_nonneg _)
        _ = |2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a'| *
            (1 / (ellZ c₀ Z (a t₀) ^ 2 * a t₀) + 1 / 2) * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x := by
            ring
        _ ≤ 2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x :=
            mul_le_mul_of_nonneg_right hDc.2 hd0
    constructor
    · set X := (2 * ellZ c₀ Z (a t₀) * ℓ' * a t₀ + ellZ c₀ Z (a t₀) ^ 2 * a') *
        ∫ σ in x..1, WdC (ellZ c₀ Z (a t₀) ^ 2 * a t₀) σ with hX
      have e : Dw x = (Dw x - θ' + X) + θ' - X := by ring
      rw [e]
      have t1 := abs_sub ((Dw x - θ' + X) + θ') X
      have t2 := abs_add_le (Dw x - θ' + X) θ'
      linarith
    · have e : Dl x = (Dl x - DL x) + DL x := by ring
      rw [e]
      have t1 := abs_add_le (Dl x - DL x) (DL x)
      have := hKL x hx
      linarith

end ColdFamily

end ThermoBlowup
