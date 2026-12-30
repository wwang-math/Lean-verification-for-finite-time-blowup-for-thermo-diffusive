/-
Copyright (c) 2026. All rights reserved.

# Spectral derivatives of the high-sector point values (`highv4:filtered`)

For the resolvent `R` of the realized coupled operator, on an open set `U` of non-eigenvalues on which
the point values obey `|√m(x)(R(w)h)ᵢ^(x)| ≤ C_m‖h‖`, the function `f(w) = √m(x)(R(w)g)ᵢ^(x)` is
holomorphic with `f'(w) = -√m(x)(R(w)²g)ᵢ^(x)` (`point_hasDerivAt`): by the resolvent identity
`f(w') - f(w) = (w - w')φ(w')` with `φ(w') = √m(x)(R(w')R(w)g)ᵢ^(x)`, and
`φ(w') - φ(w) = O(|w' - w|)` by the same identity and the uniform point bound. The Cauchy estimates
then give `|∂_w^j f(z)| ≤ j!C_m‖g‖/r^j` whenever `\bar B(z, r) ⊆ U` (`point_iteratedDeriv_le`).

In the high sector `U = {R₁ < |Im w|, |Re w| < |Im w|/4}` (`R₁ ≥ 4(K_V + a/4 + 2(K_β + K_γ + K_ρ))`)
the mixed bound gives `C_m = (73728/R₁³)^{1/4}` (`high_point_iteratedDeriv_le`), and on the axes
`w = c + iω`, `|c| ≤ |ω|/16`, `R₁ ≤ |ω|/2`, the ball of radius `|ω|/8` lies in `U`
(`axis_ball_subset`): the `j`th spectral derivative of the point values is
`≤ j!(73728/R₁³)^{1/4}‖g‖(8/|ω|)^j` (`∂_ω = i∂_w`), the `R^{-j}` factor of `highv4:filtered`.
-/
import ThermoBlowup.SchurNorm

open Complex Metric Set MeasureTheory Filter Topology Asymptotics
open scoped Real ComplexConjugate

namespace ThermoBlowup

section HighDeriv

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma smul_mem_formDomain (ha : 0 < a) (c : ℂ) {u : 𝓗} (hu : u ∈ formDomain ha) :
    c • u ∈ formDomain ha := by
  show Summable _
  have e : (fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr (c • u) : ℕ → ℂ) n‖ ^ 2) =
      fun n => ‖c‖ ^ 2 * (2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) := by
    funext n
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
  rw [e]
  exact (show Summable _ from hu).mul_left _

/-- **The derivative of a point value of the resolvent.** -/
theorem point_hasDerivAt (ha : 0 < a) {D : Submodule ℂ (𝓗 × 𝓗)} {T : D →ₗ[ℂ] 𝓗 × 𝓗}
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)} (H : IsResolventOn T (nonEig T) R) {U : Set ℂ}
    (hU : IsOpen U) (hUn : U ⊆ nonEig T) (Pr : 𝓗 × 𝓗 →L[ℂ] 𝓗)
    (hπ : ∀ w ∈ U, ∀ h, Pr (R w h) ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) {Cm : ℝ}
    (hCm : ∀ w ∈ U, ∀ h, ‖conjRep ha (Pr (R w h)) x‖ ≤ Cm * ‖h‖) (g : 𝓗 × 𝓗) {w : ℂ}
    (hw : w ∈ U) :
    HasDerivAt (fun w' => conjRep ha (Pr (R w' g)) x) (-conjRep ha (Pr (R w (R w g))) x) w := by
  -- the difference formula `f(w') - f(w) = (w - w')·conjRep(π(R w' k))`
  have hdiff : ∀ k, ∀ w' ∈ U, conjRep ha (Pr (R w' k)) x - conjRep ha (Pr (R w k)) x =
      (w - w') * conjRep ha (Pr (R w' (R w k))) x := by
    intro k w' hw'
    have hid := H.identity (hUn hw') (hUn hw)
    have e : Pr (R w' k) - Pr (R w k) = (w - w') • Pr (R w' (R w k)) := by
      have := congrArg (fun S : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => Pr (S k)) hid
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply, map_sub, map_smul] at this
      exact this
    have hm1 := hπ w' hw' k
    have hm2 := hπ w hw k
    have hm3 := hπ w' hw' (R w k)
    rw [← conjRep_sub_of_mem ha hm1 hm2 (by rw [e]; exact smul_mem_formDomain ha _ hm3) hx, e,
      conjRep_smul_of_mem ha _ hm3 (smul_mem_formDomain ha _ hm3) hx]
  set k := R w g with hk
  set φ : ℂ → ℂ := fun w' => conjRep ha (Pr (R w' k)) x with hφ
  set B := Cm * ‖R w k‖ with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h0 := hCm w hw (R w k)
    exact (norm_nonneg _).trans h0
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun w' => conjRep ha (Pr (R w' g)) x - conjRep ha (Pr (R w g)) x -
      (w' - w) • (-conjRep ha (Pr (R w k)) x)) =O[𝓝 w] fun w' => ‖w' - w‖ ^ 2 := by
    refine IsBigO.of_bound B ?_
    filter_upwards [hU.mem_nhds hw] with w' hw'
    have h1 := hdiff g w' hw'
    have h2 := hdiff k w' hw'
    have e : conjRep ha (Pr (R w' g)) x - conjRep ha (Pr (R w g)) x -
        (w' - w) • (-conjRep ha (Pr (R w k)) x) =
        (w' - w) ^ 2 * conjRep ha (Pr (R w' (R w k))) x := by
      rw [h1, smul_eq_mul]
      linear_combination (w - w') * h2
    rw [e, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w' - w‖ ^ 2),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hCm w' hw' (R w k)) (by positivity)
  exact hO.trans_isLittleO (isLittleO_pow_sub_sub w one_lt_two)

/-- **The Cauchy estimates for the point values**: `|∂_w^j f(z)| ≤ j!C_m‖g‖/r^j` when
`\bar B(z, r) ⊆ U`. -/
theorem point_iteratedDeriv_le (ha : 0 < a) {D : Submodule ℂ (𝓗 × 𝓗)} {T : D →ₗ[ℂ] 𝓗 × 𝓗}
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)} (H : IsResolventOn T (nonEig T) R) {U : Set ℂ}
    (hU : IsOpen U) (hUn : U ⊆ nonEig T) (Pr : 𝓗 × 𝓗 →L[ℂ] 𝓗)
    (hπ : ∀ w ∈ U, ∀ h, Pr (R w h) ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) {Cm : ℝ}
    (hCm : ∀ w ∈ U, ∀ h, ‖conjRep ha (Pr (R w h)) x‖ ≤ Cm * ‖h‖) (g : 𝓗 × 𝓗) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : closedBall z r ⊆ U) (j : ℕ) :
    ‖iteratedDeriv j (fun w => conjRep ha (Pr (R w g)) x) z‖ ≤ j.factorial * (Cm * ‖g‖) / r ^ j := by
  have hd : DifferentiableOn ℂ (fun w => conjRep ha (Pr (R w g)) x) U := fun w hw =>
    (point_hasDerivAt ha H hU hUn Pr hπ hx hCm g hw).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun w => conjRep ha (Pr (R w g)) x) (ball z r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hr.ne']
    exact hd.mono hball
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdc fun w hw => ?_
  exact hCm w (hball (sphere_subset_closedBall hw)) g

/-- The open high sector `{R₁ < |Im w|, |Re w| < |Im w|/4}`. -/
def highSector (R₁ : ℝ) : Set ℂ := {w | R₁ < |w.im| ∧ |w.re| < |w.im| / 4}

lemma isOpen_highSector (R₁ : ℝ) : IsOpen (highSector R₁) := by
  have h1 : Continuous fun w : ℂ => |w.im| := continuous_abs.comp continuous_im
  have h2 : Continuous fun w : ℂ => |w.re| := continuous_abs.comp continuous_re
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 (h1.div_const 4))

/-- **The axes lie in the high sector with a ball of radius `|ω|/8`**: for `w = c + iω` with
`|c| ≤ |ω|/16`, `R₁ ≤ |ω|/2`, `ω ≠ 0`. -/
lemma axis_ball_subset {R₁ c ω : ℝ} (hω : ω ≠ 0) (hc : |c| ≤ |ω| / 16) (hR : R₁ ≤ |ω| / 2) :
    closedBall (⟨c, ω⟩ : ℂ) (|ω| / 8) ⊆ highSector R₁ := by
  intro w hw
  rw [mem_closedBall, Complex.dist_eq] at hw
  have hωp : 0 < |ω| := abs_pos.mpr hω
  have h1 : |w.im - ω| ≤ |ω| / 8 := by
    have := Complex.abs_im_le_norm (w - ⟨c, ω⟩)
    simp only [Complex.sub_im] at this
    linarith
  have h2 : |w.re - c| ≤ |ω| / 8 := by
    have := Complex.abs_re_le_norm (w - ⟨c, ω⟩)
    simp only [Complex.sub_re] at this
    linarith
  have h3 : |ω| - |ω| / 8 ≤ |w.im| := by
    have := abs_sub_abs_le_abs_sub ω w.im
    rw [abs_sub_comm] at this
    linarith
  have h4 : |w.re| ≤ |c| + |ω| / 8 := by
    have := abs_sub_abs_le_abs_sub w.re c
    linarith
  refine ⟨by linarith, by linarith⟩

/-- **The spectral derivatives of the high-sector point values** (Proposition `highv4:filtered`):
on the open high sector with `R₁ ≥ 4(K_V + a/4 + 2(K_β + K_γ + K_ρ))`, for both components,
`|∂_w^j √m(x)(R(w)g)ᵢ^(x)| ≤ j!(73728/R₁³)^{1/4}‖g‖/r^j` whenever `\bar B(z, r)` lies in the
sector; on the axes `w = c + iω` (`|c| ≤ |ω|/16`, `R₁ ≤ |ω|/2`) take `r = |ω|/8`. -/
theorem high_point_iteratedDeriv_le (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {R₁ : ℝ} (hR₁ : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ R₁) {x : ℝ} (hx : 0 ≤ x)
    (g : 𝓗 × 𝓗) {z : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ highSector R₁) (j : ℕ) :
    ‖iteratedDeriv j (fun w => conjRep ha (R w g).1 x) z‖ ≤
        j.factorial * (√(√(73728 / R₁ ^ 3)) * ‖g‖) / r ^ j ∧
      ‖iteratedDeriv j (fun w => conjRep ha (R w g).2 x) z‖ ≤
        j.factorial * (√(√(73728 / R₁ ^ 3)) * ‖g‖) / r ^ j := by
  have hK : 0 < Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K) := by
    have := Vm.K0; have := β.K0; have := γ.K0; have := ρ.K0; linarith
  have hR₁0 : 0 < R₁ := by linarith
  have hsec : ∀ w ∈ highSector R₁, 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |w.im| ∧
      |w.re| ≤ |w.im| / 4 := fun w hw => ⟨by linarith [hw.1], hw.2.le⟩
  have hUn : highSector R₁ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) := fun w hw =>
    (coupled_high_bounds ha hν1 hν2 Vm β γ ρ H (hsec w hw).1 (hsec w hw).2).1
  have hmem : ∀ w ∈ highSector R₁, ∀ h, (R w h).1 ∈ formDomain ha ∧ (R w h).2 ∈ formDomain ha :=
    fun w hw h => ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem w (hUn hw) h)).1⟩,
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem w (hUn hw) h)).2⟩⟩
  have hroot : ∀ y : ℝ, 0 ≤ y → ∀ w ∈ highSector R₁, ∀ h : 𝓗 × 𝓗,
      y ^ 4 ≤ 73728 * ‖h‖ ^ 4 / |w.im| ^ 3 → y ≤ √(√(73728 / R₁ ^ 3)) * ‖h‖ := by
    intro y hy w hw h hb
    have him : R₁ ≤ |w.im| := hw.1.le
    have h1 : 73728 * ‖h‖ ^ 4 / |w.im| ^ 3 ≤ 73728 / R₁ ^ 3 * ‖h‖ ^ 4 := by
      have hpos : 0 < |w.im| ^ 3 := pow_pos (lt_of_lt_of_le hR₁0 him) 3
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by positivity)]
      have := pow_le_pow_left₀ hR₁0.le him 3
      have h0 : 0 ≤ 73728 * ‖h‖ ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have e : (√(√(73728 / R₁ ^ 3)) * ‖h‖) ^ 4 = 73728 / R₁ ^ 3 * ‖h‖ ^ 4 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have h4 : y ^ 4 ≤ (√(√(73728 / R₁ ^ 3)) * ‖h‖) ^ 4 := by rw [e]; linarith
    exact (pow_le_pow_iff_left₀ hy (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp h4
  have hC1 : ∀ w ∈ highSector R₁, ∀ h, ‖conjRep ha ((ContinuousLinearMap.fst ℂ 𝓗 𝓗) (R w h)) x‖ ≤
      √(√(73728 / R₁ ^ 3)) * ‖h‖ := fun w hw h =>
    hroot _ (norm_nonneg _) w hw h
      (coupled_high_mixed ha hν1 hν2 Vm β γ ρ H (hsec w hw).1 (hsec w hw).2 h hx).1
  have hC2 : ∀ w ∈ highSector R₁, ∀ h, ‖conjRep ha ((ContinuousLinearMap.snd ℂ 𝓗 𝓗) (R w h)) x‖ ≤
      √(√(73728 / R₁ ^ 3)) * ‖h‖ := fun w hw h =>
    hroot _ (norm_nonneg _) w hw h
      (coupled_high_mixed ha hν1 hν2 Vm β γ ρ H (hsec w hw).1 (hsec w hw).2 h hx).2
  exact ⟨point_iteratedDeriv_le ha H (isOpen_highSector R₁) hUn (ContinuousLinearMap.fst ℂ 𝓗 𝓗)
      (fun w hw h => (hmem w hw h).1) hx hC1 g hr hball j,
    point_iteratedDeriv_le ha H (isOpen_highSector R₁) hUn (ContinuousLinearMap.snd ℂ 𝓗 𝓗)
      (fun w hw h => (hmem w hw h).2) hx hC2 g hr hball j⟩

end HighDeriv

end ThermoBlowup
