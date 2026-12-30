/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem` on every strip width `c_strip ∈ (0, 1/4]`, part 1

Extends the transition-strip building blocks of `TransRed1.lean`, `RedFarGauge.lean`, and
`RedHotGen.lean` from `Re z ≥ -(a/16)` to the full paper range `Re z ≥ -(a/4)`:

* `trans_region_facts_wide`: basic norm and sector inequalities for `0 ≤ cstrip ≤ 1/4`.
* `mem_nonEig_ouGenLin_wide`, `therm_norm_wide`, `therm_sup_rep_wide`, `trans_thermal_global_wide`,
  `therm_point_L1_wide`: thermal non-eigenvalue, operator norm, pointwise, and `L¹` bounds on any
  `WideZ a z` region via `ThermalWide.lean` (`freeResolventW`, `green_thermal_point_kernelW`).
* `trans_outer_package_wide`, `trans_riccati_diff_wide`, `fuel_cold_robin_wide`: outer package
  and cold Robin estimate on `Re z ≥ -(a/4)` (using `TransitionRiccati.lean` with `c = 1/4`).
* `far_norm_gauge_wide`, `block_hot_gen_wide`: far-field Gaussian gauge `e^{-x²/4}|y(x)|`
  handling `Re c ≥ -γ` up to `γ ≤ a/2 - 3/4` (in particular `γ = a/4 + 1` for `a ≥ 7`).
-/
import ThermoBlowup.TransRed1
import ThermoBlowup.ThermalWide
import ThermoBlowup.RedFarGauge
import ThermoBlowup.RedHotGen

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.TransRedW

open ThermoBlowup.TransRed

/-! ### Wide transition region geometry (`c_strip ≤ 1/4`) -/

section RegionWide

variable {a ν cstrip C₀ : ℝ} {z : ℂ}

/-- Basic norm and sector inequalities on the transition region
`Re z ≥ -c_strip a`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`
for every strip width `0 ≤ c_strip ≤ 1/4` (`a ≥ 200`, `1/2 ≤ ν < 1`, `0 ≤ C₀`). -/
lemma trans_region_facts_wide (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (_hcs0 : 0 ≤ cstrip) (hcs : cstrip ≤ 1 / 4) (_hC₀ : 0 ≤ C₀)
    (hre : -(cstrip * a) ≤ z.re)
    (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    497664 * a ≤ ‖z - (a : ℂ)‖ ∧
    497663 * a ≤ ‖z‖ ∧
    ‖z‖ ≤ (C₀ + 1) * a ^ 2 ∧
    -(1 / 96 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re ∧
    -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re ∧
    z ≠ 0 ∧ z - (a : ℂ) ≠ 0 ∧
    (4 * cstrip + 3) * a ≤ ‖z‖ ∧
    4 * a ≤ ‖z‖ ∧
    576 * a ≤ ‖z‖ := by
  have ha0 : 0 < a := by linarith
  have h1ν : 1 - ν ≤ 1 / 2 := by linarith
  have hlam : 497664 * a ≤ ‖z - (a : ℂ)‖ := by
    have h1 : (1 - ν) * ‖z - (a : ℂ)‖ ≤ 1 / 2 * ‖z - (a : ℂ)‖ :=
      mul_le_mul_of_nonneg_right h1ν (norm_nonneg _)
    linarith
  have hna : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hzlo : 497663 * a ≤ ‖z‖ := by
    have h1 : ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le z (a : ℂ)
    rw [hna] at h1
    linarith
  have hzhi : ‖z‖ ≤ (C₀ + 1) * a ^ 2 := by
    have h1 : ‖z‖ ≤ ‖z - (a : ℂ)‖ + ‖(a : ℂ)‖ := by
      calc ‖z‖ = ‖(z - (a : ℂ)) + (a : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [hna] at h1
    nlinarith
  have hsec96 : -(1 / 96 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    have hcsa : cstrip * a ≤ 1 / 4 * a := mul_le_mul_of_nonneg_right hcs ha0.le
    linarith
  have hsec48 : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzlo; linarith
  have hlam0 : z - (a : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam; linarith
  have h4c : (4 * cstrip + 3) * a ≤ ‖z‖ := by
    have : 4 * cstrip + 3 ≤ 4 := by linarith
    nlinarith
  exact ⟨hlam, hzlo, hzhi, hsec96, hsec48, hz0, hlam0, h4c, by linarith, by linarith⟩

end RegionWide

/-! ### Wide thermal resolvent bounds via `ThermalWide` -/

section ThermalWideBounds

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Any `z` satisfying `WideZ a z` (`Re z ≥ -c a`, `|z| ≥ (4c + 3)a` for some `c ≥ 0`) is not an
eigenvalue of `ouGenLin ha`. -/
theorem mem_nonEig_ouGenLin_wide (ha : 0 < a) {z : ℂ} (hw : WideZ a z) :
    z ∈ nonEig (ouGenLin ha) := by
  intro u hu
  have h0 : z • (u : 𝓗) - ouGen ha u = 0 := by
    have h1 : ouGen ha u = z • (u : 𝓗) := hu
    rw [h1, sub_self]
  have hinv := resolventW_left_inverse ha hw u
  rw [h0, map_zero] at hinv
  exact hinv.symm

/-- Any solution of `wφ - 𝒜₁φ = F` for `WideZ a w` equals `freeResolventW ha hw F`. -/
lemma eq_freeResolventW_of_eq (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : WideZ a w) :
    (φ : 𝓗) = freeResolventW ha hw F := by
  rw [← hφ]
  exact (resolventW_left_inverse ha hw φ).symm

/-- Operator norm bound for `wφ - 𝒜₁φ = F` on `WideZ a w`: `‖φ‖ ≤ 2 / ‖w‖ * ‖F‖`. -/
theorem therm_norm_wide (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : WideZ a w) :
    ‖(φ : 𝓗)‖ ≤ 2 / ‖w‖ * ‖F‖ := by
  rw [eq_freeResolventW_of_eq ha φ hφ hw]
  exact ((freeResolventW ha hw).le_opNorm F).trans
    (mul_le_mul_of_nonneg_right (norm_freeResolventW_le ha hw) (norm_nonneg F))

/-- Pointwise sup bound for `wφ - 𝒜₁φ = F` on `WideZ a w` (`a ≥ 1`, `‖w‖ ≥ 4a`):
`‖conjRep ha φ x‖ ≤ 3 * ‖F‖`. -/
theorem therm_sup_rep_wide (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : WideZ a w) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤ 3 * ‖F‖ := by
  have hwpos : 0 < ‖w‖ := hw.norm_pos ha
  have haR : a ≤ ‖w‖ := by linarith [hw.ge_three ha]
  have hw1 : 1 ≤ ‖w‖ := by linarith
  rw [eq_freeResolventW_of_eq ha φ hφ hw]
  obtain ⟨k, hk4, hkg⟩ := freeResolventW_kernel_row ha hw hx
  rw [hkg F]
  have hk4' : ‖k‖ ^ 4 ≤ 48 / ‖w‖ ^ 3 := by
    refine hk4.trans ?_
    have h2 : 32 * a / ‖w‖ ^ 4 ≤ 32 / ‖w‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖w‖ ^ 3)
      nlinarith only [this]
    have e : (48 : ℝ) / ‖w‖ ^ 3 = 16 / ‖w‖ ^ 3 + 32 / ‖w‖ ^ 3 := by ring
    rw [e]; linarith
  have hkn : ‖k‖ ≤ 3 / √‖w‖ :=
    pow_four_to_inv_sqrt (norm_nonneg k) hw1 (by norm_num) (by norm_num) hk4'
  have hk3 : ‖k‖ ≤ 3 := hkn.trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hw1))
  exact (norm_inner_le_norm k F).trans (mul_le_mul_of_nonneg_right hk3 (norm_nonneg F))

/-- Global thermal kernel bound on any `WideZ a z` region: `‖Γ_z‖ ≤ 2 / ‖z‖`, column representer
`j ∈ formDomain ha` with `‖j‖⁴ ≤ 48 / ‖z‖³` and `|Γ̂_z(x, y)| ≤ 6 / √‖z‖`. -/
theorem trans_thermal_global_wide (ha : 0 < a) {z : ℂ} (hw : WideZ a z) {y : ℝ} (hy : 0 ≤ y) :
    ‖freeResolventW ha hw‖ ≤ 2 / ‖z‖ ∧
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y =
        inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 48 / ‖z‖ ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ 6 / √‖z‖ := by
  have hzpos : 0 < ‖z‖ := hw.norm_pos ha
  have haR : a ≤ ‖z‖ := by linarith [hw.ge_three ha]
  obtain ⟨j, hjf, hjg, hj4, -, hpt⟩ := green_thermal_point_kernelW ha hw hy
  have hj4' : ‖j‖ ^ 4 ≤ 48 / ‖z‖ ^ 3 := by
    refine hj4.trans ?_
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e]; linarith
  refine ⟨norm_freeResolventW_le ha hw, j, hjf, hjg, hj4', fun x hx => ?_⟩
  exact pow_eight_to_sqrt (norm_nonneg _) hzpos (by norm_num) (by norm_num) (hpt x hx)

/-- **Wide thermal `L¹` point bound**: for `wφ - 𝒜₁φ = F` with `WideZ a w`, every `x ≥ 0` satisfies
`‖conjRep ha φ x‖ ≤ (6 / √‖w‖) ∫_0^∞ √m(t)‖Fr t‖ dt`. -/
theorem therm_point_L1_wide (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hw : WideZ a w)
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤
      6 / √‖w‖ * ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = conj z := ⟨conj w, (Complex.conj_conj w).symm⟩
  have hz : WideZ a z := by simpa only [Complex.conj_conj] using hw.conj
  have hzn : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rw [hzn]
  have hφeq : (φ : 𝓗) = ContinuousLinearMap.adjoint (freeResolventW ha hz) F := by
    rw [adjoint_freeResolventW ha hz, ← hφ]
    exact (resolventW_left_inverse ha hz.conj φ).symm
  obtain ⟨-, j, hjf, hjg, -, hjb⟩ := trans_thermal_global_wide ha hz hx
  rw [hφeq, hjg F, inner_eq_integral_conjRep ha hjf F]
  set K := 6 / √‖z‖ with hK
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (F : ℝ → ℂ) t = Fr t := by
    have h' : ∀ᵐ t ∂((volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (ouW a t))),
        (F : ℝ → ℂ) t = Fr t := hFF
    rw [ae_withDensity_iff (measurable_ouDensity a)] at h'
    filter_upwards [h'] with t ht
    exact ht (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ouW_pos a t)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul K) ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htpos
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ht]
  exact mul_le_mul_of_nonneg_right (hjb t (le_of_lt htpos)) (by positivity)

end ThermalWideBounds

/-! ### Wide transition outer package and cold Robin (`Re z ≥ -(a/4)`) -/

section TransOuterWide

/-- **Full outer package on the wide transition region (`Re z ≥ -(a/4)`)**: for `a ≥ 9216`,
`1/2 ≤ ν < 1`, `0 ≤ μ ≤ 1`, `Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`
(`K_z = C₀ + 1`, `B_M = 4 K_z + 36 √K_z + 13`), identical bounds to `trans_outer_package`. -/
theorem trans_outer_package_wide {a ν μ C₀ : ℝ} {z : ℂ} (ha : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hre : -(a / 4) ≤ z.re)
    (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    let Kz := C₀ + 1
    let BM := 4 * Kz + 36 * √Kz + 13
    (∀ x ∈ Icc (0 : ℝ) 1,
      serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
      ‖evenV ν a (z - a - μ) x‖ ≤ BM * a ∧ ‖evenV 1 a (z - a) x‖ ≤ BM * a) ∧
    (∀ x ∈ Icc (3 / 4 : ℝ) 1,
      3 * a / 16 ≤ (evenV ν a (z - a - μ) x + ((a * x / (2 * ν) : ℝ) : ℂ)).re ∧
      ‖evenV ν a (z - a - μ) x + ((a * x / (2 * ν) : ℝ) : ℂ)‖ ≤ BM * a) ∧
    (∃ gm gm1 gm2 : ℝ → ℂ,
      (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x) ∧
      (∀ x, gm x ≠ 0) ∧ recU1 a (z - a) = gm1 1 / gm 1 ∧
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ (4 * Kz + 1) * a) ∧
      (∀ x ∈ Icc (3 / 4 : ℝ) 1, a / 8 ≤ ‖evenV 1 a (z - a) x - gm1 x / gm x‖) ∧
      (∀ x ∈ Icc (3 / 4 : ℝ) 1,
        ‖chatC a ν μ z gm gm1 x - cOut a ν μ z‖ ≤ 840 * BM ^ 3 * a * (1 - x))) ∧
    (1 - ν) * ‖z - (a : ℂ)‖ ^ 2 / (108 * (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2) ≤ ‖cOut a ν μ z‖ ∧
    ‖cOut a ν μ z‖ ≤ 1536 := by
  intro Kz BM
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hKz1 : 1 ≤ Kz := by simp only [Kz]; linarith
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨hlamlo, hzlo, hzhi, hsec96, hsec48, hz0, hlam0, -, -, hR576⟩ :=
    trans_region_facts_wide (by linarith) hν1 hν2 (by norm_num) (by norm_num) hC₀ hre' hM hC
  have hsz : √‖z‖ ≤ √Kz * a := by
    have h1 : √‖z‖ ≤ √(Kz * a ^ 2) := Real.sqrt_le_sqrt hzhi
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le] at h1
    exact h1
  have hshift1 : z - ((a + (0 : ℝ) : ℝ) : ℂ) = z - a := by push_cast; ring
  have hshiftν : z - ((a + μ : ℝ) : ℂ) = z - a - μ := by push_cast; ring
  have hS1 := serSol_evenSol (z := z) (a := a) (μ := 0) (d := 1) one_pos
  have hSν := serSol_evenSol (z := z) (a := a) (μ := μ) (d := ν) hν0
  have hB1 := transition_logDeriv_bounds (μ := 0) (c := 1 / 4) (d := 1) (ε := 0)
    (by linarith) (by norm_num) le_rfl zero_le_one (by norm_num) le_rfl zero_le_one
    hre' hR576 hS1 (fun _ => le_rfl)
  have hBν := transition_logDeriv_bounds (μ := μ) (c := 1 / 4) (d := ν) (ε := 0)
    (by linarith) (by norm_num) hμ0 hμ1 hν1 hν2.le zero_le_one
    hre' hR576 hSν (fun _ => le_rfl)
  have hEv : ∀ x ∈ Icc (0 : ℝ) 1,
      serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
      ‖evenV ν a (z - a - μ) x‖ ≤ BM * a ∧ ‖evenV 1 a (z - a) x‖ ≤ BM * a := by
    intro x hx
    obtain ⟨h1ne, h1v, -⟩ := hB1 x hx
    obtain ⟨hνne, hνv, -⟩ := hBν x hx
    rw [hshift1] at h1ne h1v
    rw [hshiftν] at hνne hνv
    have h12 : 12 * (a * x) + 36 * √‖z‖ ≤ BM * a := by
      have hax : a * x ≤ a := mul_le_of_le_one_right ha0.le hx.2
      simp only [BM]
      nlinarith
    exact ⟨hνne, h1ne, hνv.trans h12, h1v.trans h12⟩
  have hRob : ∀ x ∈ Icc (3 / 4 : ℝ) 1,
      3 * a / 16 ≤ (evenV ν a (z - a - μ) x + ((a * x / (2 * ν) : ℝ) : ℂ)).re ∧
      ‖evenV ν a (z - a - μ) x + ((a * x / (2 * ν) : ℝ) : ℂ)‖ ≤ BM * a := by
    intro x hx
    have htr := transition_robin (μ := μ) (c := 1 / 4) (d := ν) (ε := 0) ha (by norm_num)
      hμ0 hμ1 hν1 hν2.le zero_le_one hre' hR576 hSν (fun _ => le_rfl) hx.1 hx.2
    rw [hshiftν] at htr
    refine ⟨htr.1, htr.2.trans ?_⟩
    simp only [BM]
    nlinarith
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, hmb⟩ :=
    recessive_exists (a := a) (lam := z - a) (X₁ := 1 / 2) ha0 (by norm_num) (by linarith)
      hsec48 hlam0
  have hrec : recU1 a (z - a) = gm1 1 / gm 1 :=
    recU1_eq (by linarith) hsec48 hm hm1 (fun x hx => hodem x (by linarith))
      (fun x _ => hmnz x) (fun x hx => hmb x (by linarith))
  have hUbd : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ (4 * Kz + 1) * a := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have he1 : gm1 x / gm x + ((a * x : ℝ) : ℂ) =
        (gm1 x / gm x - rootVm a (z - a) x) + (rootVm a (z - a) x + ((a * x : ℝ) : ℂ)) := by ring
    rw [he1]
    have h1 := hmb x hx
    have h2 := norm_rootVm_add_ax_le ha0 hsec48 hx0
    have h12 : 12 / x ≤ a := by rw [div_le_iff₀ hx0]; nlinarith
    have hlamK : ‖z - (a : ℂ)‖ ≤ Kz * a ^ 2 := by simp only [Kz]; nlinarith
    have hax : 2 * ‖z - (a : ℂ)‖ / (a * x) ≤ 4 * Kz * a := by
      rw [div_le_iff₀ (mul_pos ha0 hx0)]
      nlinarith
    refine (norm_add_le _ _).trans ?_
    linarith
  have hden : ∀ x ∈ Icc (3 / 4 : ℝ) 1, a / 8 ≤ ‖evenV 1 a (z - a) x - gm1 x / gm x‖ := by
    intro x hx
    have htr1 := (transition_robin (μ := 0) (c := 1 / 4) (d := 1) (ε := 0) ha (by norm_num)
      le_rfl zero_le_one (by norm_num) le_rfl zero_le_one hre' hR576 hS1 (fun _ => le_rfl)
      hx.1 hx.2).1
    rw [hshift1, mul_one] at htr1
    obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) (lam := z - a) one_pos (by norm_num) (by norm_num)
      hsec48 x
    have hQre0 : 0 ≤ (rootQ a 1 (z - a) x).re := by linarith [norm_nonneg (rootQ a 1 (z - a) x)]
    have he := hmb x (by linarith [hx.1])
    have he16 : ‖gm1 x / gm x - rootVm a (z - a) x‖ ≤ 16 := by
      refine he.trans ?_
      rw [div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1]
    have hsplit : evenV 1 a (z - a) x - gm1 x / gm x =
        (evenV 1 a (z - a) x + ((a * x / 2 : ℝ) : ℂ)) + rootQ a 1 (z - a) x / 2 -
          (gm1 x / gm x - rootVm a (z - a) x) := by
      unfold rootVm; push_cast; ring
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hsplit, Complex.sub_re, Complex.add_re,
      show rootQ a 1 (z - a) x / 2 = rootQ a 1 (z - a) x / ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    have hre_e := Complex.re_le_norm (gm1 x / gm x - rootVm a (z - a) x)
    have htr1' : 3 * a / 16 ≤ (evenV 1 a (z - a) x + ((a * x / 2 : ℝ) : ℂ)).re := htr1
    linarith
  have hlip : ∀ x ∈ Icc (3 / 4 : ℝ) 1,
      ‖chatC a ν μ z gm gm1 x - cOut a ν μ z‖ ≤ 840 * BM ^ 3 * a * (1 - x) := by
    intro x hx
    rw [cOut_eq_chatC hrec]
    exact chatC_lipschitz_trans (Kz := Kz) (BM := BM) (by linarith) hν1 hν2.le hμ0 hμ1 hKz1
      (by simp only [BM]; linarith [Real.sqrt_nonneg Kz]) (by simp only [Kz]; nlinarith)
      (fun t ht => hEv t ⟨by linarith [ht.1], ht.2⟩) hm hm1 hodem hmnz
      (fun t ht => (hUbd t (by linarith [ht.1])).trans (by
        simp only [BM]; nlinarith [Real.sqrt_nonneg Kz]))
      hden hx
  have hlo := cOut_lower_outv4 (μ := μ) (by linarith) hν1 hν2 hμ0 hμ1 hsec96 hM
  have hup := (cOut_upper_outv4 (μ := μ) (by linarith) hν1 hν2 hμ0 hμ1 hsec96 hM).2
  exact ⟨hEv, hRob, ⟨gm, gm1, gm2, hm, hm1, hodem, hmnz, hrec, hUbd, hden, hlip⟩, hlo, hup⟩

/-- **Even Riccati perturbation on the wide transition strip (`Re z ≥ -(a/4)`)**:
`‖gE'(X)/gE(X) - evenV ν a (z - a - μ) X‖ ≤ 2 e^a εE`. -/
theorem trans_riccati_diff_wide {a ν μ : ℝ} {z : ℂ} (ha : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(a / 4) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    {E : ℝ → ℝ} (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {X εE : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hε0 : 0 ≤ εE) (hε1 : εE ≤ 1)
    (hEε : ∀ x ∈ Icc 0 X, E x ≤ εE) :
    ∃ gE gE1 gE2 : ℝ → ℂ,
      (∀ x, HasDerivAt gE (gE1 x) x) ∧ (∀ x, HasDerivAt gE1 (gE2 x) x) ∧
      (∀ x ∈ Icc 0 X, (ν : ℂ) * gE2 x + ((a * x : ℝ) : ℂ) * gE1 x - (E x : ℂ) * gE x =
        (z - ((a + μ : ℝ) : ℂ)) * gE x) ∧
      gE1 0 = 0 ∧ gE 0 = 1 ∧ (∀ x ∈ Icc 0 X, gE x ≠ 0) ∧
      ‖gE1 X / gE X - evenV ν a (z - a - μ) X‖ ≤ 2 * Real.exp a * εE := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  set Ec : ℝ → ℝ := fun x => min (E x) εE with hEcd
  have hEcc : Continuous Ec := hEc.min continuous_const
  have hEc0 : ∀ x, 0 ≤ Ec x := fun x => le_min (hE0 x) hε0
  have hEcε : ∀ x, Ec x ≤ εE := fun x => min_le_right _ _
  have hEceq : ∀ x ∈ Icc 0 X, Ec x = E x := fun x hx => min_eq_left (hEε x hx)
  obtain ⟨gE, gE1, gE2, hSE⟩ := EvenSol.exists (z := z) (a := a) (μ := μ) (d := ν) hν0 hEcc hEc0
  have hSν := serSol_evenSol (z := z) (a := a) (μ := μ) (d := ν) hν0
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  have hBE := transition_logDeriv_bounds (c := 1 / 4) (by linarith) (by norm_num) hμ0 hμ1 hν1 hν2
    hε1 hre' hR hSE hEcε
  have hBν := transition_logDeriv_bounds (c := 1 / 4) (ε := 0) (by linarith) (by norm_num) hμ0 hμ1
    hν1 hν2 zero_le_one hre' hR hSν (fun _ => le_rfl)
  set gν := serSol ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgνd
  set gν1 := serSol1 ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgν1d
  set gν2 := serSol2 ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgν2d
  set VE : ℝ → ℂ := fun y => gE1 y / gE y
  set Vν : ℝ → ℂ := fun y => gν1 y / gν y
  set ω : ℝ → ℂ := fun y => ((a * y / ν : ℝ) : ℂ) + VE y + Vν y
  set I : ℝ → ℂ := fun y => (Real.exp (a * y ^ 2 / (2 * ν)) : ℂ) * gE y * gν y
  have hsub : ∀ y ∈ Icc 0 X, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hX1⟩
  have hωre : ∀ y ∈ Icc 0 X, -a ≤ (ω y).re := by
    intro y hy
    have hy1 := hsub y hy
    have kE := (hBE y hy1).2.2
    have kν := (hBν y hy1).2.2
    have hρ2 : √‖z‖ ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
    have hρbig : 2304 ≤ √‖z‖ := by
      have : (2304 : ℝ) ^ 2 ≤ √‖z‖ ^ 2 := by rw [hρ2]; nlinarith
      exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp this
    have hzpos : 0 < ‖z‖ := by linarith
    have hay : 0 ≤ a * y := mul_nonneg ha0.le hy1.1
    have hay1 : a * y ≤ a := mul_le_of_le_one_right ha0.le hy1.2
    have e1 : 6 * a / ‖z‖ * (12 * (a * y) + 36 * √‖z‖) =
        72 * a * (a * y) / ‖z‖ + 216 * a / √‖z‖ := by
      have hs0 : √‖z‖ ≠ 0 := (Real.sqrt_pos.mpr hzpos).ne'
      field_simp [hzpos.ne', hs0]
      nlinarith [hρ2]
    have e2 : 72 * a * (a * y) / ‖z‖ ≤ a / 8 := by
      rw [div_le_div_iff₀ hzpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 72 * (a * y))
      nlinarith
    have e3 : 216 * a / √‖z‖ ≤ 3 * a / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hre_eq : (ω y).re = a * y / ν + (gE1 y / gE y).re + (gν1 y / gν y).re := by
      simp only [ω, VE, Vν, Complex.add_re, Complex.ofReal_re]
    rw [hre_eq]
    rw [e1] at kE kν
    have h0 : 0 ≤ a * y / ν := by positivity
    linarith
  have hD : ∀ y ∈ Icc 0 X, HasDerivAt (fun t => VE t - Vν t)
      (-(ω y) * (VE y - Vν y) + (Ec y : ℂ) / ν) y := by
    intro y hy
    have hy1 := hsub y hy
    have hEnz := (hBE y hy1).1
    have hνnz := (hBν y hy1).1
    have hdE := (hSE.hg1 y).div (hSE.hg y) hEnz
    have hdν := (hSν.hg1 y).div (hSν.hg y) hνnz
    refine (hdE.sub hdν).congr_deriv ?_
    have hoE := hSE.hode y hy1
    have hoν := hSν.hode y hy1
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hoν
    have hgE2 : gE2 y = ((z - ((a + μ : ℝ) : ℂ) + (Ec y : ℂ)) * gE y -
        ((a * y : ℝ) : ℂ) * gE1 y) / ν := by
      field_simp; linear_combination hoE
    have hgν2 : gν2 y = ((z - ((a + μ : ℝ) : ℂ)) * gν y - ((a * y : ℝ) : ℂ) * gν1 y) / ν := by
      field_simp; linear_combination hoν
    show (gE2 y * gE y - gE1 y * gE1 y) / gE y ^ 2 - (gν2 y * gν y - gν1 y * gν1 y) / gν y ^ 2 = _
    rw [hgE2, hgν2]
    simp only [ω, VE, Vν]
    push_cast
    field_simp
    ring
  have hId : ∀ y ∈ Icc 0 X, HasDerivAt I (ω y * I y) y := by
    intro y hy
    have h := ((hasDerivAt_gaussExp ν a y hν0).mul (hSE.hg y)).mul (hSν.hg y)
    refine h.congr_deriv ?_
    have hEnz := (hBE y (hsub y hy)).1
    have hνnz := (hBν y (hsub y hy)).1
    simp only [I, ω, VE, Vν, Pi.mul_apply]
    push_cast
    field_simp
  have hI0 : ∀ y ∈ Icc 0 X, I y ≠ 0 := fun y hy =>
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (hBE y (hsub y hy)).1) (hBν y (hsub y hy)).1
  have hfc : ContinuousOn (fun y => (Ec y : ℂ) / (ν : ℂ)) (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp hEcc).div_const _).continuousOn
  have hfb : ∀ y ∈ Icc 0 X, ‖(Ec y : ℂ) / (ν : ℂ)‖ ≤ 2 * εE := by
    intro y _
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hEc0 y), abs_of_pos hν0, div_le_iff₀ hν0]
    nlinarith [hEcε y]
  have hvc := vc_bound_neg (e := fun t => VE t - Vν t) (ω := ω) (f := fun y => (Ec y : ℂ) / ν)
    (I := I) (x₀ := 0) (x := X) (K := a) (F := 2 * εE) hX0 ha0.le hD hId hI0 hfc hωre hfb
  have hD0 : VE 0 - Vν 0 = 0 := by
    simp [VE, Vν, hSE.hneu, hSν.hneu]
  rw [hD0, norm_zero, zero_add, sub_zero] at hvc
  have hshift : z - ((a + μ : ℝ) : ℂ) = z - a - μ := by push_cast; ring
  refine ⟨gE, gE1, gE2, hSE.hg, hSE.hg1, fun x hx => ?_, hSE.hneu, hSE.hg0,
    fun x hx => (hBE x (hsub x hx)).1, ?_⟩
  · have := hSE.hode x (hsub x hx)
    rwa [hEceq x hx] at this
  · have hVeq : Vν X = evenV ν a (z - a - μ) X := by
      simp only [Vν, hgνd, hgν1d, hshift, evenV]
    rw [← hVeq]
    refine hvc.trans ?_
    have heX : Real.exp (a * X) ≤ Real.exp a := Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0.le hX1)
    have h2X : 2 * εE * X ≤ 2 * εE := mul_le_of_le_one_right (by positivity) hX1
    calc Real.exp (a * X) * (2 * εE * X) ≤ Real.exp a * (2 * εE) :=
          mul_le_mul heX h2X (by positivity) (Real.exp_pos _).le
      _ = 2 * Real.exp a * εE := by ring

/-- **Cold Robin condition for the fuel resolvent solution on the wide transition strip
(`Re z ≥ -(a/4)`)**. -/
theorem fuel_cold_robin_wide {a ν μ : ℝ} {z : ℂ} (ha : 0 < a) (ha9 : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(a / 4) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (u : ouDomain ha) {G : Lp ℂ 2 (ouMeasure a)} {g : ℝ → ℂ}
    (hu : z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Vm u = G)
    (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    {X εE : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) (hε0 : 0 ≤ εE) (hε1 : εE ≤ 1)
    (hg0 : ∀ x ∈ Icc 0 X, g x = 0) (hEε : ∀ x ∈ Icc 0 X, E x ≤ εE) :
    ‖ouRepD ha u X - (evenV ν a (z - a - μ) X + ((a * X / ν : ℝ) : ℂ)) *
        ouRep ha (u : Lp ℂ 2 (ouMeasure a)) X‖ ≤
      2 * Real.exp a * εE * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) X‖ := by
  have hν0 : 0 < ν := by linarith
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  obtain ⟨gE, gE1, gE2, hgE, hgE1, hodeE, hneuE, -, hEnz, hdiff⟩ :=
    trans_riccati_diff_wide ha9 hν1 hν2 hμ0 hμ1 hre hR hEc hE0 hX0.le hX1 hε0 hε1 hEε
  set HE : ℝ → ℂ := fun x => (Real.exp (a * x ^ 2 / (2 * ν)) : ℂ) * gE x
  set HE1 : ℝ → ℂ := fun x =>
    (Real.exp (a * x ^ 2 / (2 * ν)) : ℂ) * (gE1 x + ((a * x / ν : ℝ) : ℂ) * gE x)
  have hHE : ∀ x, HasDerivAt HE (HE1 x) x := fun x => by
    refine ((hasDerivAt_gaussExp ν a x hν0).mul (hgE x)).congr_deriv ?_
    simp only [HE1]; push_cast; ring
  have hHE1 : ∀ x ∈ Ioo 0 X, HasDerivAt HE1
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * HE1 x + ((z - μ) + E x) * HE x)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t => ((a * t / ν : ℝ) : ℂ)) ((a / ν : ℝ) : ℂ) x := by
      have : HasDerivAt (fun t : ℝ => a * t / ν) (a / ν) x := by
        simpa using ((hasDerivAt_id x).const_mul a).div_const ν
      exact this.ofReal_comp
    have h := (hasDerivAt_gaussExp ν a x hν0).mul ((hgE1 x).add (hlin.mul (hgE x)))
    refine h.congr_deriv ?_
    have ho := hodeE x ⟨hx.1.le, hx.2.le⟩
    have hg2 : gE2 x = ((z - ((a + μ : ℝ) : ℂ) + (E x : ℂ)) * gE x -
        ((a * x : ℝ) : ℂ) * gE1 x) / ν := by
      field_simp; linear_combination ho
    simp only [HE, HE1, Pi.mul_apply, Pi.add_apply]
    rw [hg2]; push_cast; field_simp; ring
  have hHEc : ContinuousOn HE (Icc 0 X) :=
    (continuous_iff_continuousAt.mpr fun x => (hHE x).continuousAt).continuousOn
  have hHE1c : ContinuousOn HE1 (Icc 0 X) := by
    have h1 : Continuous gE := continuous_iff_continuousAt.mpr fun x => (hgE x).continuousAt
    have h2 : Continuous gE1 := continuous_iff_continuousAt.mpr fun x => (hgE1 x).continuousAt
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).mul
      (h2.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul h1))).continuousOn
  have hHEneu : HE1 0 = 0 := by simp [HE1, hneuE]
  have hHEX : HE X ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hEnz X ⟨hX0.le, le_rfl⟩)
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdom := ouRep_domain ha u
  have hy : ∀ x ∈ Ioo 0 X, HasDerivAt (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) (ouRepD ha u x) x :=
    fun x hx => hdom.2.2.1 x hx.1
  have hy₁ : ∀ x ∈ Ioo 0 X, HasDerivAt (ouRepD ha u)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
        ((z - μ) + E x) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) x := by
    intro x hx
    have hc := fuel_sol_classical ha hν1 hν2 hVm hVc u hu hg hGg hx.1
    rw [hg0 x ⟨hx.1.le, hx.2.le⟩, sub_zero] at hc
    exact hc
  have hsub : Icc 0 X ⊆ Ici 0 := fun x hx => hx.1
  have hrob := cold_exact_robin_ode (a := a) hν0 hX0.le hy hy₁ (hrep.1.mono hsub)
    (hdom.1.mono hsub) hdom.2.1 (fun x _ => hHE x) hHE1 hHEc hHE1c hHEneu hHEX
  have hratio : HE1 X / HE X = gE1 X / gE X + ((a * X / ν : ℝ) : ℂ) := by
    have hexp : (Real.exp (a * X ^ 2 / (2 * ν)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hgnz := hEnz X ⟨hX0.le, le_rfl⟩
    simp only [HE, HE1]
    field_simp
  rw [hrob, hratio, ← sub_mul, add_sub_add_right_eq_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)

end TransOuterWide

/-! ### Wide far-field Gaussian gauge `e^{-x²/4}` (`Re c ≥ -(a/2 - 3/4)`) -/

section FarGaugeWide

variable {a : ℝ}

/-- The Gaussian gauge `e^{-x²/4}` and its derivative. -/
lemma hasDerivAt_gauge4 (x : ℝ) :
    HasDerivAt (fun t => (Real.exp (-(t ^ 2 / 4)) : ℂ))
      ((Real.exp (-(x ^ 2 / 4)) * (-(x / 2)) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 4)) (-(x / 2)) x := by
    have := ((hasDerivAt_pow 2 x).div_const 4).neg
    convert this using 1
    push_cast; ring
  exact h1.exp.ofReal_comp

/-- The wide-strip gauged function `v = e^{-x²/4}y`. -/
noncomputable def gaugeVW (y : ℝ → ℂ) (t : ℝ) : ℂ := (Real.exp (-(t ^ 2 / 4)) : ℂ) * y t

/-- Its derivative `v₁ = e^{-x²/4}(y₁ - (x/2)y)`. -/
noncomputable def gaugeV1W (y y₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-(t ^ 2 / 4)) : ℂ) * (y₁ t - ((t / 2 : ℝ) : ℂ) * y t)

/-- The gauged potential `c' = c - ν/2 + (a/2 - ν/4)x²`. -/
noncomputable def gaugeCW (ν a : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  c t - ((ν / 2 : ℝ) : ℂ) + (((a / 2 - ν / 4) * t ^ 2 : ℝ) : ℂ)

/-- **The wide gauged equation**: `v' = v₁`, `νv₁' = (a - ν)xv₁ + c'v`. -/
lemma gauge_far_eq_wide {ν : ℝ} (hν : 0 < ν) {y y₁ : ℝ → ℂ} {c : ℝ → ℂ} {x : ℝ}
    (hy : HasDerivAt y (y₁ x) x)
    (hy₁ : HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + c x * y x)) x) :
    HasDerivAt (gaugeVW y) (gaugeV1W y y₁ x) x ∧
      HasDerivAt (gaugeV1W y y₁)
        ((ν : ℂ)⁻¹ * ((((a - ν) * x : ℝ) : ℂ) * gaugeV1W y y₁ x +
          gaugeCW ν a c x * gaugeVW y x)) x := by
  have hg := hasDerivAt_gauge4 x
  constructor
  · refine (hg.mul hy).congr_deriv ?_
    simp only [gaugeV1W]
    push_cast; ring
  · have hq : HasDerivAt (fun t => ((t / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) x := by
      have := ((hasDerivAt_id x).div_const 2).ofReal_comp
      simpa using this
    have h := hg.mul (hy₁.sub (hq.mul hy))
    have e : gaugeV1W y y₁ = (fun t => (Real.exp (-(t ^ 2 / 4)) : ℂ)) *
        (y₁ - (fun t => ((t / 2 : ℝ) : ℂ)) * y) := by
      funext t; simp [gaugeV1W]
    rw [e]
    refine h.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [gaugeCW, gaugeVW, Pi.mul_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 2000000 in
/-- **The far field in the wide Gaussian gauge**: for `νy'' = axy' + cy` on `[X, ∞)`, `X ≥ 1`,
`1/2 ≤ ν < 1`, `a ≥ 2`, with `Re c ≥ -γ`, `γ ≤ a/2 - 3/4`, `|c| ≤ C_c`, and `y, y', xy ∈ L²(m)` on
`(X, ∞)`: `e^{-x²/4}|y(x)| ≤ e^{-X²/4}|y(X)|` for `x ≥ X`. -/
theorem far_norm_gauge_wide {ν X γ Cc : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha2 : 2 ≤ a)
    (hX : 1 ≤ X) {y y₁ : ℝ → ℂ} {c : ℝ → ℂ}
    (hy : ∀ x ∈ Ici X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ici X, HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + c x * y x)) x)
    (hcre : ∀ x ∈ Ici X, -γ ≤ (c x).re) (hγ : γ ≤ a / 2 - 3 / 4)
    (hcb : ∀ x ∈ Ici X, ‖c x‖ ≤ Cc) (hcc : ContinuousOn c (Ici X))
    (hy2 : IntegrableOn (fun x => ouW a x * ‖y x‖ ^ 2) (Ioi X))
    (hy12 : IntegrableOn (fun x => ouW a x * ‖y₁ x‖ ^ 2) (Ioi X))
    (hxy2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * y x‖ ^ 2) (Ioi X)) :
    ∀ x ∈ Ici X, Real.exp (-(x ^ 2 / 4)) * ‖y x‖ ≤ Real.exp (-(X ^ 2 / 4)) * ‖y X‖ := by
  have hν : 0 < ν := by linarith
  have ha : 0 < a := by linarith
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = a - ν := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ → ℂ, v = gaugeVW y := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁d⟩ : ∃ v₁ : ℝ → ℂ, v₁ = gaugeV1W y y₁ := ⟨_, rfl⟩
  obtain ⟨c', hc'd⟩ : ∃ c' : ℝ → ℂ, c' = gaugeCW ν a c := ⟨_, rfl⟩
  have hsub : Ioi X ⊆ Ici X := Ioi_subset_Ici_self
  have hyc : ContinuousOn y (Ici X) := fun x hx => (hy x hx).continuousAt.continuousWithinAt
  have hy₁c : ContinuousOn y₁ (Ici X) := fun x hx => (hy₁ x hx).continuousAt.continuousWithinAt
  have hwt : ∀ x, Real.exp (-(a' * x ^ 2 / (2 * ν))) * Real.exp (-(x ^ 2 / 4)) ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) := by
    intro x
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [ha']; push_cast; field_simp; ring
  have hwm : ∀ x, Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ ouW a x := by
    intro x; unfold ouW
    apply Real.exp_le_exp.mpr
    have : a * x ^ 2 / 2 ≤ a * x ^ 2 / (2 * ν) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  set κ := a * (1 / ν - 1) / 2 with hκ
  have hκ0 : 0 < κ := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν]; linarith
    rw [hκ]; have : 0 < 1 / ν - 1 := by linarith
    positivity
  have hx2w : ∀ x, x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ 1 / κ * ouW a x := by
    intro x
    have e : Real.exp (-(a * x ^ 2 / (2 * ν))) = Real.exp (-(κ * x ^ 2)) * ouW a x := by
      unfold ouW; rw [← Real.exp_add]; congr 1; rw [hκ]; field_simp; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sq_mul_exp_neg_mul_le hκ0) (ouW_pos a x).le
  have hvd' : ∀ x ∈ Ici X, HasDerivAt v (v₁ x) x := fun x hx => by
    rw [hvd, hv₁d]; exact (gauge_far_eq_wide hν (hy x hx) (hy₁ x hx)).1
  have hv₁d' : ∀ x ∈ Ici X, HasDerivAt v₁ ((ν : ℂ)⁻¹ * (((a' * x : ℝ) : ℂ) * v₁ x + c' x * v x)) x :=
    fun x hx => by
      rw [hvd, hv₁d, hc'd, ha']; exact (gauge_far_eq_wide hν (hy x hx) (hy₁ x hx)).2
  have hc're : ∀ x ∈ Ici X, 0 ≤ (c' x).re := by
    intro x hx
    simp only [hc'd, gaugeCW, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    have h1 := hcre x hx
    have hx1 : 1 ≤ x ^ 2 := by have : 1 ≤ x := le_trans hX hx; nlinarith
    have h2 : (a / 2 - ν / 4) * 1 ≤ (a / 2 - ν / 4) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx1 (by linarith)
    nlinarith
  have hc'c : ContinuousOn c' (Ici X) := by
    rw [hc'd]
    show ContinuousOn (fun t => c t - ((ν / 2 : ℝ) : ℂ) + (((a / 2 - ν / 4) * t ^ 2 : ℝ) : ℂ)) (Ici X)
    refine (hcc.sub continuousOn_const).add ?_
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hexpc : Continuous fun x : ℝ => Real.exp (-(a' * x ^ 2 / (2 * ν))) := by fun_prop
  have hgc : Continuous fun x : ℝ => (Real.exp (-(x ^ 2 / 4)) : ℂ) := by fun_prop
  have hvc : ContinuousOn v (Ioi X) := by
    rw [hvd]; exact (hgc.continuousOn.mul hyc).mono hsub
  have hv₁c : ContinuousOn v₁ (Ioi X) := by
    rw [hv₁d]
    show ContinuousOn (fun t => (Real.exp (-(t ^ 2 / 4)) : ℂ) * (y₁ t - ((t / 2 : ℝ) : ℂ) * y t)) (Ioi X)
    refine (hgc.continuousOn.mul (hy₁c.sub ?_)).mono hsub
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul hyc
  have hnv : ∀ x, Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v x‖ ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2 := by
    intro x
    simp only [hvd, gaugeVW, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    rw [← hwt x]; ring
  have hv2 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v x‖ ^ 2) (Ioi X) := by
    simp only [hnv]
    refine hy2.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x ^ 2 / (2 * ν)))).continuousOn.mul
        ((continuous_norm.comp_continuousOn (hyc.mono hsub)).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hwm x) (sq_nonneg _)
  have hv12 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v₁ x‖ ^ 2) (Ioi X) := by
    refine ((hy12.const_mul 2).add (hxy2.const_mul 2)).mono' ?_ ?_
    · exact (hexpc.continuousOn.mul ((continuous_norm.comp_continuousOn hv₁c).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn : ‖v₁ x‖ ^ 2 = Real.exp (-(x ^ 2 / 4)) ^ 2 * ‖y₁ x - ((x / 2 : ℝ) : ℂ) * y x‖ ^ 2 := by
        simp only [hv₁d, gaugeV1W, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), mul_pow]
      have hb : ‖y₁ x - ((x / 2 : ℝ) : ℂ) * y x‖ ^ 2 ≤ 2 * ‖y₁ x‖ ^ 2 + 2 * ‖(x : ℂ) * y x‖ ^ 2 := by
        have k := norm_sub_le (y₁ x) (((x / 2 : ℝ) : ℂ) * y x)
        have k2 : ‖((x / 2 : ℝ) : ℂ) * y x‖ ≤ ‖(x : ℂ) * y x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_div]
          have : |x| / |(2 : ℝ)| ≤ |x| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_nonneg x]
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have k3 : ‖y₁ x - ((x / 2 : ℝ) : ℂ) * y x‖ ≤ ‖y₁ x‖ + ‖(x : ℂ) * y x‖ := by linarith
        have k4 := mul_le_mul k3 k3 (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖y₁ x‖ - ‖(x : ℂ) * y x‖)]
      rw [hn, ← mul_assoc, hwt x]
      simp only [Pi.add_apply]
      have hw := hwm x
      calc Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y₁ x - ((x / 2 : ℝ) : ℂ) * y x‖ ^ 2
          ≤ ouW a x * (2 * ‖y₁ x‖ ^ 2 + 2 * ‖(x : ℂ) * y x‖ ^ 2) :=
            mul_le_mul hw hb (sq_nonneg _) (ouW_pos a x).le
        _ = 2 * (ouW a x * ‖y₁ x‖ ^ 2) + 2 * (ouW a x * ‖(x : ℂ) * y x‖ ^ 2) := by ring
  have hcv2 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖c' x * v x‖ ^ 2)
      (Ioi X) := by
    set C1 := 2 * (Cc + 1) ^ 2 with hC1
    set C2 := 2 * (a / 2 + 1) ^ 2 / κ with hC2
    refine ((hy2.const_mul C1).add (hxy2.const_mul C2)).mono' ?_ ?_
    · exact (hexpc.continuousOn.mul ((continuous_norm.comp_continuousOn
        ((hc'c.mono hsub).mul hvc)).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hxX : x ∈ Ici X := hsub hx
      have hc'b : ‖c' x‖ ≤ (Cc + 1) + (a / 2 + 1) * x ^ 2 := by
        simp only [hc'd, gaugeCW]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith [hcb x hxX]
        · rw [Complex.norm_real, Real.norm_eq_abs]
          rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
          rw [abs_le]; constructor <;> linarith
      have hc'2 : ‖c' x‖ ^ 2 ≤ C1 + 2 * (a / 2 + 1) ^ 2 * x ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hc'b 2
        rw [hC1]
        nlinarith [sq_nonneg ((Cc + 1) - (a / 2 + 1) * x ^ 2), sq_nonneg x]
      have hnvx : Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖c' x * v x‖ ^ 2 =
          ‖c' x‖ ^ 2 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) := by
        rw [norm_mul, mul_pow, ← hnv x]; ring
      rw [hnvx]
      have hxy : ‖(x : ℂ) * y x‖ ^ 2 = x ^ 2 * ‖y x‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [Pi.add_apply]
      rw [hxy]
      have hy0 := sq_nonneg ‖y x‖
      have hk1 := hx2w x
      have hk2 := hwm x
      calc ‖c' x‖ ^ 2 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2)
          ≤ (C1 + 2 * (a / 2 + 1) ^ 2 * x ^ 4) *
              (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hc'2 (by positivity)
        _ = C1 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) +
            2 * (a / 2 + 1) ^ 2 * x ^ 2 * (x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν)))) *
              ‖y x‖ ^ 2 := by ring
        _ ≤ C1 * (ouW a x * ‖y x‖ ^ 2) +
            2 * (a / 2 + 1) ^ 2 * x ^ 2 * (1 / κ * ouW a x) * ‖y x‖ ^ 2 := by
            have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
            have t1 : C1 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) ≤
                C1 * (ouW a x * ‖y x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2 hy0) hC10
            have t2 : 2 * (a / 2 + 1) ^ 2 * x ^ 2 * (x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν)))) *
                ‖y x‖ ^ 2 ≤ 2 * (a / 2 + 1) ^ 2 * x ^ 2 * (1 / κ * ouW a x) * ‖y x‖ ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ hy0
              exact mul_le_mul_of_nonneg_left hk1 (by positivity)
            linarith
        _ = C1 * (ouW a x * ‖y x‖ ^ 2) + C2 * (ouW a x * (x ^ 2 * ‖y x‖ ^ 2)) := by
            rw [hC2]; ring
  have hmono := far_norm_antitone (a := a') (y := v) (y₁ := v₁) (c := c') (d := ν) (X := X) hν
    hvd' hv₁d' hc're hc'c hv2 hv12 hcv2
  intro x hx
  have h := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [hvd, gaugeVW, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  exact h

/-- **Hot remainder with the wide gauged far field `e^{-x²/4}|u(x)|`**. -/
lemma block_hot_gen_wide (ha3 : 3 ≤ a) {xc xZ Kk : ℝ} (hxc : 0 < xc) (hxcZ : xc ≤ xZ)
    (_hxZ1 : 1 ≤ xZ) {u kt : ℝ → ℂ} (huc : ContinuousOn u (Ici xc)) (hktc : ContinuousOn kt (Ici xc))
    (hk : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖ ≤ Kk * (1 + x ^ 2))
    (hmono : ∀ x, xZ ≤ x → Real.exp (-(x ^ 2 / 4)) * ‖u x‖ ≤ Real.exp (-(xZ ^ 2 / 4)) * ‖u xZ‖) :
    ‖∫ x in Ioi xc, (ouW a x : ℂ) * (u x * kt x)‖ ≤
      Kk * (1 + xZ ^ 2) * (∫ x in xc..xZ, Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) +
        Kk * ‖u xZ‖ * (4 / ((a - 2) * xZ) *
          Real.exp (-((a - 2) / 4) * xZ ^ 2)) := by
  have hK : 0 ≤ Kk := by
    have := hk xc le_rfl
    have h1 : 0 ≤ Real.exp (-(a * xc ^ 2) / 4) * ‖kt xc‖ := by positivity
    have h2 : 0 < 1 + xc ^ 2 := by positivity
    nlinarith
  have hsq : ∀ x, Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) = ouW a x := by
    intro x; unfold ouW; rw [← Real.exp_add]; ring_nf
  have hn : ∀ x, ‖(ouW a x : ℂ) * (u x * kt x)‖ =
      (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖) := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), ← hsq]
    ring
  set N : ℝ → ℝ := fun x => ‖(ouW a x : ℂ) * (u x * kt x)‖ with hN
  have hsplit : Ioi xc = Ioc xc xZ ∪ Ioi xZ := (Ioc_union_Ioi_eq_Ioi hxcZ).symm
  have hdisj : Disjoint (Ioc xc xZ) (Ioi xZ) := Set.disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]
  have hNcont : ContinuousOn N (Ici xc) := continuous_norm.comp_continuousOn
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul (huc.mul hktc))
  have hxZ0 : 0 < xZ := by linarith
  obtain ⟨hgi, hgb⟩ := far_gauss_integral (a := a - 1) (X := xZ) (by linarith) hxZ0
  rw [show a - 1 - 1 = a - 2 by ring] at hgb
  have hbfar : ∀ x ∈ Ioi xZ, N x ≤
      Kk * ‖u xZ‖ * ((1 + x ^ 2) * Real.exp (-((a - 1) * x ^ 2) / 4)) := by
    intro x hx
    change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
    rw [hn]
    have h1 := hk x (by linarith [mem_Ioi.mp hx])
    have h2 := hmono x (le_of_lt hx)
    have hux : ‖u x‖ ≤ Real.exp (x ^ 2 / 4) * ‖u xZ‖ := by
      have e1 : ‖u x‖ = Real.exp (x ^ 2 / 4) * (Real.exp (-(x ^ 2 / 4)) * ‖u x‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      have e2 : Real.exp (-(xZ ^ 2 / 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := sq_nonneg xZ; linarith
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc Real.exp (-(x ^ 2 / 4)) * ‖u x‖ ≤ Real.exp (-(xZ ^ 2 / 4)) * ‖u xZ‖ := h2
        _ ≤ 1 * ‖u xZ‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
        _ = ‖u xZ‖ := one_mul _
    have h3 : Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ ≤
        Real.exp (-((a - 1) * x ^ 2) / 4) * ‖u xZ‖ := by
      calc Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ ≤
            Real.exp (-(a * x ^ 2) / 4) * (Real.exp (x ^ 2 / 4) * ‖u xZ‖) :=
            mul_le_mul_of_nonneg_left hux (Real.exp_pos _).le
        _ = Real.exp (-((a - 1) * x ^ 2) / 4) * ‖u xZ‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
        ≤ (Real.exp (-((a - 1) * x ^ 2) / 4) * ‖u xZ‖) * (Kk * (1 + x ^ 2)) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hNi1 : IntegrableOn N (Ioc xc xZ) :=
    ((hNcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hNi2 : IntegrableOn N (Ioi xZ) := by
    refine Integrable.mono' (hgi.const_mul (Kk * ‖u xZ‖)) ?_ ?_
    · exact (hNcont.mono (Ioi_subset_Ici hxcZ)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hbfar x hx
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hNi1 hNi2]
  apply add_le_add
  · have hb : ∀ x ∈ Icc xc xZ, N x ≤ Kk * (1 + xZ ^ 2) * (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) := by
      intro x hx
      change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
      rw [hn]
      have h1 := hk x hx.1
      have h2 : Kk * (1 + x ^ 2) ≤ Kk * (1 + xZ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have : x ^ 2 ≤ xZ ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
        linarith
      have h3 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ := by positivity
      calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
          ≤ (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Kk * (1 + xZ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) h3
        _ = _ := by ring
    rw [← intervalIntegral.integral_of_le hxcZ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxcZ ?_ ?_ hb
    · exact (hNcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hxcZ
    · exact (continuousOn_const.mul (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc hxcZ
  · calc ∫ x in Ioi xZ, N x ≤ ∫ x in Ioi xZ, Kk * ‖u xZ‖ *
            ((1 + x ^ 2) * Real.exp (-((a - 1) * x ^ 2) / 4)) :=
          setIntegral_mono_on hNi2 (hgi.const_mul _) measurableSet_Ioi hbfar
      _ = Kk * ‖u xZ‖ * ∫ x in Ioi xZ, (1 + x ^ 2) * Real.exp (-((a - 1) * x ^ 2) / 4) :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgb (by positivity)

end FarGaugeWide

end ThermoBlowup.TransRedW
