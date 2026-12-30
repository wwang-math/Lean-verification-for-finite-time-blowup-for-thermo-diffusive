/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem`, part 1: global kernel bounds, transition outer data, and cold Robin

On the drift transition strip (`transv4:region`)
`Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²` (`ν ∈ [1/2, 1)`, `0 ≤ μ ≤ 1`,
`a ≥ 9216`):

* **Q3.1 (`transv4:global`)**: the region lies inside `greenV4:region` (`|z| ≥ 497663 a`), so
  `green_thermal_point_kernel`, `green_fuel_point_kernel` and `green_bracket_kernel` give the
  explicit conjugated kernel bounds `|Γ̂_z(x, y)| ≤ 6 / √|z|`, `|Φ̂_z(x, y)| ≤ 20 / √|z|`,
  `|K̂_z(x, y)| ≤ 6 / √|z| + 22 K_E / (|z|√|z|)`, together with `‖Φ_z‖ ≤ 4 / |z|`,
  `‖Γ_z‖ ≤ 2 / |z|`, the adjoint point bound `|√m(y)(Φ_z* g)^(y)| ≤ 9 / √|z| · ‖g‖`, and the `L¹`
  thermal point estimate `|√m(x)(Γ_w F)^(x)| ≤ (6 / √|w|) ∫ √m|F|`.
* **Transition outer data**: `transition_logDeriv_bounds`, `transition_robin` (applied directly to
  the even series solutions `serSol`) and `recessive_exists` give on `[3/4, 1]` (and `[1/2, ∞)`
  for `g₋`): `|V_ν|, |V₁|, |U + ax| ≤ B_M a`, `Re(V_ν + ax/(2ν)) ≥ 3a/16`, `|V₁ - U| ≥ a/8`,
  `|ĉ(x) - c_out(z)| ≤ 840 B_M³ a(1 - x)`, and
  `(1 - ν)|z - a|² / (108(a² + |z - a|)²) ≤ |c_out(z)| ≤ 1536`.
* **Cold Robin on the transition strip** (via the even Riccati difference, Step 1 of `transv4:theorem`,
  avoiding the `e^{O(|z|)}` Gronwall loss): for `0 ≤ E ≤ ε_E ≤ 1` on `[0, x_c]`, the exact cold
  solution `g_E` satisfies `|V_E(x_c) - V_ν(x_c)| ≤ 2 e^a ε_E` (`vc_bound_neg`), and Abel's
  identity gives `|u'(x_c) - H_ν u(x_c)| ≤ 2 e^a ε_E |u(x_c)|`.
-/
import ThermoBlowup.KernelBracket
import ThermoBlowup.TransitionRiccati
import ThermoBlowup.RedColdGen
import ThermoBlowup.RedOuterLocal
import ThermoBlowup.RankOneParticular

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.TransRed

/-! ### Geometry of the transition region (`transv4:region`) -/

section Region

variable {a ν μ cstrip C₀ : ℝ} {z : ℂ}

/-- Basic norm and sector inequalities on the transition region
`Re z ≥ -c_strip a`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`
(`a ≥ 200`, `1/2 ≤ ν < 1`, `0 ≤ c_strip ≤ 1/8`, `0 ≤ C₀`). -/
lemma trans_region_facts (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (_hcs0 : 0 ≤ cstrip) (hcs : cstrip ≤ 1 / 8) (_hC₀ : 0 ≤ C₀)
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
    have hcsa : cstrip * a ≤ 1 / 8 * a := mul_le_mul_of_nonneg_right hcs ha0.le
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

end Region

/-! ### Q3.1 — Global kernel bounds on the transition region (`transv4:global`) -/

section GlobalKernels

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Arithmetic helper: `A⁸ ≤ K / R⁴` with `K ≤ C⁸` gives `A ≤ C / √R`. -/
lemma pow_eight_to_sqrt {A R K C : ℝ} (hA0 : 0 ≤ A) (hR : 0 < R) (hC0 : 0 ≤ C)
    (hKC : K ≤ C ^ 8) (hA : A ^ 8 ≤ K / R ^ 4) : A ≤ C / √R := by
  have hsR : 0 < √R := Real.sqrt_pos.mpr hR
  have h8 : A ^ 8 ≤ (C / √R) ^ 8 := by
    refine hA.trans ?_
    rw [div_pow, show √R ^ 8 = (√R ^ 2) ^ 4 by ring, Real.sq_sqrt hR.le]
    exact div_le_div_of_nonneg_right hKC (by positivity)
  exact (pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).mp h8

/-- Arithmetic helper: `B⁴ ≤ K / R³` with `K ≤ C⁴` and `1 ≤ R` gives `B ≤ C / √R` and
`B⁴ ≤ C⁴ / R³`. -/
lemma pow_four_to_inv_sqrt {B R K C : ℝ} (hB0 : 0 ≤ B) (hR1 : 1 ≤ R) (hC0 : 0 ≤ C)
    (hKC : K ≤ C ^ 4) (hB : B ^ 4 ≤ K / R ^ 3) : B ≤ C / √R := by
  have hR : 0 < R := by linarith
  have h4 : B ^ 4 ≤ (C / √R) ^ 4 := by
    refine hB.trans ?_
    rw [div_pow, show √R ^ 4 = (√R ^ 2) ^ 2 by ring, Real.sq_sqrt hR.le]
    have hK0 : 0 ≤ C ^ 4 := by positivity
    calc K / R ^ 3 ≤ C ^ 4 / R ^ 3 := div_le_div_of_nonneg_right hKC (by positivity)
      _ ≤ C ^ 4 / R ^ 2 := div_le_div_of_nonneg_left hK0 (by positivity) (by nlinarith)
  exact (pow_le_pow_iff_left₀ hB0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp h4

/-- Arithmetic helper: `B⁴ ≤ KB / R³`, `C⁴ ≤ KC / R³`, `KB * KC ≤ D⁴` gives
`B * C ≤ D / (R * √R)`. -/
lemma prod_pow_four_to_three_halves {B C R KB KC D : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hR : 0 < R) (hD0 : 0 ≤ D) (hK : KB * KC ≤ D ^ 4)
    (hB : B ^ 4 ≤ KB / R ^ 3) (hC : C ^ 4 ≤ KC / R ^ 3) :
    B * C ≤ D / (R * √R) := by
  have h4 : (B * C) ^ 4 ≤ (D / (R * √R)) ^ 4 := by
    rw [mul_pow, div_pow, mul_pow, show √R ^ 4 = (√R ^ 2) ^ 2 by ring, Real.sq_sqrt hR.le,
      show R ^ 4 * R ^ 2 = R ^ 6 by ring]
    have hKB0 : 0 ≤ KB / R ^ 3 := (pow_nonneg hB0 4).trans hB
    have h1 : B ^ 4 * C ^ 4 ≤ (KB / R ^ 3) * (KC / R ^ 3) :=
      mul_le_mul hB hC (by positivity) hKB0
    calc B ^ 4 * C ^ 4 ≤ (KB / R ^ 3) * (KC / R ^ 3) := h1
      _ = (KB * KC) / R ^ 6 := by ring
      _ ≤ D ^ 4 / R ^ 6 := div_le_div_of_nonneg_right hK (by positivity)
  exact (pow_le_pow_iff_left₀ (mul_nonneg hB0 hC0) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp h4

/-- **Global thermal kernel bound (`transv4:global`, thermal part)**: for `Re z ≥ -a/8`, `|z| ≥ 4a`,
the thermal resolvent has `‖Γ_z‖ ≤ 2 / |z|`, column representer `j_y ∈ formDomain ha` with
`‖j_y‖⁴ ≤ 48 / |z|³` and `|Γ̂_z(x, y)| ≤ 6 / √|z|`. -/
theorem trans_thermal_global (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzR : 4 * a ≤ ‖z‖) {y : ℝ} (hy : 0 ≤ y) :
    ‖freeResolvent ha hz hz0‖ ≤ 2 / ‖z‖ ∧
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
        inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 48 / ‖z‖ ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ 6 / √‖z‖ := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have haR : a ≤ ‖z‖ := by linarith
  have hnorm : ‖freeResolvent ha hz hz0‖ ≤ 2 / ‖z‖ := by
    rw [le_div_iff₀ hzpos, mul_comm]
    exact norm_freeResolvent_le ha hz hz0
  obtain ⟨j, hjf, hjg, hj4, -, hpt⟩ := green_thermal_point_kernel ha hz hz0 hzR hy
  have hj4' : ‖j‖ ^ 4 ≤ 48 / ‖z‖ ^ 3 := by
    refine hj4.trans ?_
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e]; linarith
  refine ⟨hnorm, j, hjf, hjg, hj4', fun x hx => ?_⟩
  exact pow_eight_to_sqrt (norm_nonneg _) hzpos (by norm_num) (by norm_num) (hpt x hx)

/-- **Thermal `L¹` point bound on the transition region**: for `wφ - 𝒜₁φ = F` with
`Re w ≥ -a/8` and `4a ≤ |w|`, every `x ≥ 0` satisfies
`|√m(x)φ(x)| ≤ (6 / √|w|) ∫_0^∞ √m(t)|F(t)| dt`. -/
theorem therm_point_L1_trans (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0) (hwR : 4 * a ≤ ‖w‖)
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤
      6 / √‖w‖ * ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = conj z := ⟨conj w, (Complex.conj_conj w).symm⟩
  have hz : -(a / 8) ≤ z.re := by rwa [Complex.conj_re] at hw
  have hz0 : z ≠ 0 := fun h => hw0 (by rw [h, map_zero])
  have hzn : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rw [hzn] at hwR ⊢
  have hφeq : (φ : 𝓗) = ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) F := by
    rw [adjoint_freeResolvent ha hz hz0, ← hφ]
    exact (resolvent_left_inverse ha _ _ φ).symm
  obtain ⟨-, j, hjf, hjg, -, hjb⟩ := trans_thermal_global ha hz hz0 hwR hx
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

/-- **Global fuel kernel bound (`transv4:global`, fuel part)**: on `greenV4:region`
(`Re z ≥ -c a`, `|z| ≥ (4c + 3)a`), the fuel inverse satisfies `‖Φ‖ ≤ 4 / |z|`,
`∀ g, Φ* g ∈ formDomain ha`, and at every `y ≥ 0` has column representer `j_y ∈ formDomain ha`
with `‖j_y‖⁴ ≤ 4608 / |z|³` and `|Φ̂_z(x, y)| ≤ 20 / √|z|`. When `|z| ≥ 1`, this also gives
`|√m(y)(Φ* g)^(y)| ≤ (9 / √|z|)‖g‖`. -/
theorem trans_fuel_global {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}
    (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖)
    (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 V hV hK0 hK ⟨Φ g, hm g⟩ = g) :
    ‖Φ‖ ≤ 4 / ‖z‖ ∧
    (∀ g, ContinuousLinearMap.adjoint Φ g ∈ formDomain ha) ∧
    (∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 4608 / ‖z‖ ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ 20 / √‖z‖) ∧
    (1 ≤ ‖z‖ → ∀ g, ∀ y, 0 ≤ y →
      ‖conjRep ha (ContinuousLinearMap.adjoint Φ g) y‖ ≤ 9 / √‖z‖ * ‖g‖) := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have haR : a ≤ ‖z‖ := by nlinarith
  obtain ⟨hΦnorm, -⟩ := commonOp_green_inv_bounds (hν1 := hν1) (hν2 := hν2) (hV := hV)
    (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  obtain ⟨hmem, -, -⟩ := green_adjoint_dual (hν1 := hν1) (hν2 := hν2) (hV := hV)
    (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 4608 / ‖z‖ ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ 20 / √‖z‖ := by
    intro y hy
    obtain ⟨j, hjf, hjg, hj4, -, hpt⟩ := green_fuel_point_kernel (hν1 := hν1) (hν2 := hν2)
      (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ hy
    have hj4' : ‖j‖ ^ 4 ≤ 4608 / ‖z‖ ^ 3 := by
      refine hj4.trans ?_
      have h2 : 512 * a / ‖z‖ ^ 4 ≤ 512 / ‖z‖ ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 512 * ‖z‖ ^ 3)
        nlinarith only [this]
      have e : (4608 : ℝ) / ‖z‖ ^ 3 = 4096 / ‖z‖ ^ 3 + 512 / ‖z‖ ^ 3 := by ring
      rw [e]; linarith
    refine ⟨j, hjf, hjg, hj4', fun x hx => ?_⟩
    exact pow_eight_to_sqrt (norm_nonneg _) hzpos (by norm_num) (by norm_num) (hpt x hx)
  refine ⟨hΦnorm, fun g => mem_formDomain_of_ouDomain ha ⟨_, hmem g⟩, hcol, fun hz1 g y hy => ?_⟩
  obtain ⟨j, -, hjg, hj4', -⟩ := hcol y hy
  rw [hjg g]
  have hjn : ‖j‖ ≤ 9 / √‖z‖ :=
    pow_four_to_inv_sqrt (norm_nonneg _) hz1 (by norm_num) (by norm_num) hj4'
  exact (norm_inner_le_norm j g).trans (mul_le_mul_of_nonneg_right hjn (norm_nonneg _))

/-- **Global bracket kernel bound (`transv4:global`, full statement)**: on `greenV4:region` with
`Re z ≥ -a/8`, `|z| ≥ 4a`, the bracket operator `𝒦_z = Γ_z(I - EΦ_z)` has column representers
`J_y ∈ formDomain ha` satisfying `|K̂_z(x, y)| ≤ 6 / √|z| + 22 K_E / (|z|√|z|)`. -/
theorem trans_bracket_global {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}
    (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖)
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (h4a : 4 * a ≤ ‖z‖)
    (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 V hV hK0 hK ⟨Φ g, hm g⟩ = g)
    (E : ℝ → ℝ) (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE)
    {y : ℝ} (hy : 0 ≤ y) :
    ∃ J : 𝓗, J ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0 -
        (freeResolvent ha hz8 hz0).comp ((mulOp E hE hKE0 hKE).comp Φ)) g) y = inner ℂ J g) ∧
      ∀ x, 0 ≤ x → ‖conjRep ha J x‖ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have haR : a ≤ ‖z‖ := by linarith
  obtain ⟨J, hJf, hJg, hJb⟩ := green_bracket_kernel (hν1 := hν1) (hν2 := hν2) (hV := hV)
    (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR hz8 hz0 h4a Φ hm hΦ E hE hKE0 hKE hy
  refine ⟨J, hJf, hJg, fun x hx => ?_⟩
  obtain ⟨A, B, C, hA0, hB0, hC0, hA, hB, hC, hle⟩ := hJb x hx
  have hA' : A ≤ 6 / √‖z‖ :=
    pow_eight_to_sqrt hA0 hzpos (by norm_num) (by norm_num) hA
  have hB' : B ^ 4 ≤ 48 / ‖z‖ ^ 3 := by
    refine hB.trans ?_
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e]; linarith
  have hC' : C ^ 4 ≤ 4608 / ‖z‖ ^ 3 := by
    refine hC.trans ?_
    have h2 : 512 * a / ‖z‖ ^ 4 ≤ 512 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 512 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e : (4608 : ℝ) / ‖z‖ ^ 3 = 4096 / ‖z‖ ^ 3 + 512 / ‖z‖ ^ 3 := by ring
    rw [e]; linarith
  have hBC : B * C ≤ 22 / (‖z‖ * √‖z‖) :=
    prod_pow_four_to_three_halves hB0 hC0 hzpos (by norm_num) (by norm_num) hB' hC'
  calc ‖conjRep ha J x‖ ≤ A + KE * B * C := hle
    _ = A + KE * (B * C) := by ring
    _ ≤ 6 / √‖z‖ + KE * (22 / (‖z‖ * √‖z‖)) :=
        add_le_add hA' (mul_le_mul_of_nonneg_left hBC hKE0)
    _ = 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := by ring

end GlobalKernels

/-! ### Transition outer bounds on `[3/4, 1]` and `[1/2, ∞)` -/

section TransOuter

/-- The even series solution `serSol d a 0 (z - a - μ)` is an `EvenSol` with `E = 0`. -/
lemma serSol_evenSol {z : ℂ} {a μ d : ℝ} (hd : 0 < d) :
    EvenSol z a μ d (fun _ => 0)
      (serSol d a 0 (z - ((a + μ : ℝ) : ℂ)))
      (serSol1 d a 0 (z - ((a + μ : ℝ) : ℂ)))
      (serSol2 d a 0 (z - ((a + μ : ℝ) : ℂ))) where
  hg := serSol_hasDerivAt hd a (p := 0) (by norm_num) _
  hg1 := serSol1_hasDerivAt hd a (p := 0) (by norm_num) _
  hgc := continuous_iff_continuousAt.mpr fun x =>
    (serSol_hasDerivAt hd a (p := 0) (by norm_num) _ x).continuousAt
  hg1c := continuous_iff_continuousAt.mpr fun x =>
    (serSol1_hasDerivAt hd a (p := 0) (by norm_num) _ x).continuousAt
  hEc := continuous_const
  hE0 := fun _ => le_rfl
  hode := fun x _ => by
    have h := serSol_ode hd a (p := 0) (by norm_num) (z - ((a + μ : ℝ) : ℂ)) x
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact h
  hneu := serSol1_even_zero d a _
  hg0 := serSol_even_zero d a _

/-- Upper bound for `|c_out(z)|` on the `outv4:theorem` region (`RankOneParticular` proves the
matching lower bound `cOut_lower_outv4`). -/
theorem cOut_upper_outv4 {a ν μ : ℝ} {z : ℂ} (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re)
    (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖) :
    ‖cOut a ν μ z‖ ≤ 1536 * (1 - ν) * ‖z - (a : ℂ)‖ ^ 2 / (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 ∧
    ‖cOut a ν μ z‖ ≤ 1536 := by
  obtain ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg, hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, -, -, hup⟩ :=
    outer_cout_exists (lam := z - (a : ℂ)) ha hν0 hν1 hμ0 hμ1 hsec96 hM
  have hl0 : z - (a : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero, mul_zero] at hM; linarith
  have hsec : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  have hc1 : (z - (a : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ)).re :=
    sector_not_nonpos (s := 1 / 96) (by norm_num) hl0 hsec96
  have hlam : 248832 * a ≤ ‖z - (a : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hcν : (z - (a : ℂ) - (μ : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ) - (μ : ℂ)).re := by
    by_cases him : (z - (a : ℂ)).im = 0
    · right
      have hre0 : 0 ≤ (z - (a : ℂ)).re := by
        rcases hc1 with h | h
        · exact absurd him h
        · exact h.le
      have hle : ‖z - (a : ℂ)‖ ≤ |(z - (a : ℂ)).re| + |(z - (a : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [him, abs_zero, add_zero, abs_of_nonneg hre0] at hle
      rw [Complex.sub_re, Complex.ofReal_re]
      linarith
    · left
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact him
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have hh1c : Continuous h1 := continuous_iff_continuousAt.2 fun x => (hh1 x).continuousAt
  have hmc : Continuous gm := continuous_iff_continuousAt.2 fun x => (hm x).continuousAt
  have hm1c : Continuous gm1 := continuous_iff_continuousAt.2 fun x => (hm1 x).continuousAt
  have hg' := even_logDeriv_series (d := 1) one_pos hc1 hg hg1 hgc hg1c
    (fun x hx => by have := hodeg x hx; push_cast at this ⊢; linear_combination this) hneug hg0
  have hh' := even_logDeriv_series (d := ν) (by linarith) hcν hh hh1 hhc hh1c hodeh hneuh hh0
  have hmb := recessive_error_bound (x₁ := 1) one_pos le_rfl (by linarith) hsec hl0 hm hm1 hmc
    hm1c hodem (fun x _ => hmnz x) hmlim
  have hU := recU1_eq ha hsec hm hm1 hodem (fun x _ => hmnz x) hmb
  have heq : (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1) = cOut a ν μ z := by
    unfold cOut
    rw [hg', hh', hU]
  rw [heq] at hup
  refine ⟨hup, hup.trans ?_⟩
  have hden : 0 < (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h1 : ‖z - (a : ℂ)‖ ^ 2 ≤ (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by nlinarith) 2
  have h2 : 1 - ν ≤ 1 := by linarith
  have h3 : (1 - ν) * ‖z - (a : ℂ)‖ ^ 2 ≤ 1 * (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 :=
    mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
  nlinarith

/-- Rationalized bound on `rootVm + ax`: `|v₋(x) + ax| ≤ 2|λ| / (ax)` for `x > 0`, `a > 0`. -/
lemma norm_rootVm_add_ax_le {a : ℝ} {lam : ℂ} (ha : 0 < a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) {x : ℝ} (hx : 0 < x) :
    ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ ≤ 2 * ‖lam‖ / (a * x) := by
  obtain ⟨hsq, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec x
  have hax : 0 < a * x := mul_pos ha hx
  have hden : a * x ≤ ‖((a * x : ℝ) : ℂ) + rootQ a 1 lam x‖ := by
    have hre := Complex.re_le_norm (((a * x : ℝ) : ℂ) + rootQ a 1 lam x)
    rw [Complex.add_re, Complex.ofReal_re] at hre
    linarith [norm_nonneg (rootQ a 1 lam x)]
  have hden0 : ((a * x : ℝ) : ℂ) + rootQ a 1 lam x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden; linarith
  have hprod : (rootVm a lam x + ((a * x : ℝ) : ℂ)) * (((a * x : ℝ) : ℂ) + rootQ a 1 lam x) =
      -2 * lam := by
    unfold rootVm
    unfold rootW at hsq
    push_cast at hsq ⊢
    linear_combination -hsq / 2
  have hn : ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * ‖((a * x : ℝ) : ℂ) + rootQ a 1 lam x‖ =
      2 * ‖lam‖ := by
    rw [← norm_mul, hprod, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [le_div_iff₀ hax]
  calc ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * (a * x)
      ≤ ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * ‖((a * x : ℝ) : ℂ) + rootQ a 1 lam x‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = 2 * ‖lam‖ := hn

/-- **Lipschitz bound of `chatC` on `[3/4, 1]` on the transition region**: with
`|V_ν|, |V₁|, |U + ax| ≤ B_M a`, `|z - a| ≤ K_z a²`, `|V₁ - U| ≥ a/8`,
`|ĉ(x) - c_out(z)| ≤ 840 B_M³ a(1 - x)` for all `x ∈ [3/4, 1]`. -/
theorem chatC_lipschitz_trans {a ν μ Kz BM : ℝ} {z : ℂ} {gm gm1 gm2 : ℝ → ℂ}
    (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hKz : 1 ≤ Kz) (hBM : Kz + 1 ≤ BM) (hlam : ‖z - (a : ℂ)‖ ≤ Kz * a ^ 2)
    (hV : ∀ x ∈ Icc (3 / 4 : ℝ) 1,
      serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
      ‖evenV ν a (z - a - μ) x‖ ≤ BM * a ∧ ‖evenV 1 a (z - a) x‖ ≤ BM * a)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hnz : ∀ x, gm x ≠ 0)
    (hU : ∀ x ∈ Icc (3 / 4 : ℝ) 1, ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ BM * a)
    (hden : ∀ x ∈ Icc (3 / 4 : ℝ) 1, a / 8 ≤ ‖evenV 1 a (z - a) x - gm1 x / gm x‖)
    {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) 1) :
    ‖chatC a ν μ z gm gm1 x - chatC a ν μ z gm gm1 1‖ ≤ 840 * BM ^ 3 * a * (1 - x) := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hBM1 : 2 ≤ BM := by linarith
  have hBM0 : 0 ≤ BM := by linarith
  set lν : ℂ := z - a - μ with hlν
  set l1 : ℂ := z - a with hl1
  set Vν := evenV ν a lν
  set V1 := evenV 1 a l1
  set U : ℝ → ℂ := fun t => gm1 t / gm t
  have hlνb : ‖lν‖ ≤ (Kz + 1) * a ^ 2 := by
    rw [hlν]
    refine (norm_sub_le (z - (a : ℂ)) (μ : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    nlinarith
  set c' : ℝ → ℂ := fun t =>
    (((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) * (V1 t - U t) -
      (Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2))) / (V1 t - U t) ^ 2 with hc'
  have hderiv : ∀ t ∈ Icc (3 / 4 : ℝ) 1, HasDerivAt (chatC a ν μ z gm gm1) (c' t) t := by
    intro t ht
    obtain ⟨hn1, hn2, -, -⟩ := hV t ht
    have dν := hasDerivAt_evenV (a := a) hν0 lν hn1
    have d1 := hasDerivAt_evenV (a := a) one_pos l1 hn2
    have dU := hasDerivAt_recU (a := a) (hm t) (hm1 t) (hode t (by linarith [ht.1])) (hnz t)
    have hne : V1 t - U t ≠ 0 := by
      intro h0; have := hden t ht; rw [h0, norm_zero] at this; linarith
    exact ((dν.sub d1).div (d1.sub dU) hne).congr_deriv rfl
  have hbound : ∀ t ∈ Icc (3 / 4 : ℝ) 1, ‖c' t‖ ≤ 840 * BM ^ 3 * a := by
    intro t ht
    obtain ⟨-, -, hνM, h1M⟩ := hV t ht
    have hUM := hU t ht
    have hD := hden t ht
    have hDpos : 0 < ‖V1 t - U t‖ := by linarith
    have hat : ‖((a * t : ℝ) : ℂ)‖ ≤ a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha0.le (by linarith [ht.1]))]
      nlinarith [ht.2]
    have hUb : ‖U t‖ ≤ (BM + 1) * a := by
      have e : U t = (U t + ((a * t : ℝ) : ℂ)) - ((a * t : ℝ) : ℂ) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have hatVν : ‖((a * t : ℝ) : ℂ) * Vν t‖ ≤ BM * a ^ 2 := by
      rw [norm_mul]
      calc ‖((a * t : ℝ) : ℂ)‖ * ‖Vν t‖ ≤ a * (BM * a) :=
            mul_le_mul hat hνM (norm_nonneg _) ha0.le
        _ = BM * a ^ 2 := by ring
    have hatV1 : ‖((a * t : ℝ) : ℂ) * V1 t‖ ≤ BM * a ^ 2 := by
      rw [norm_mul]
      calc ‖((a * t : ℝ) : ℂ)‖ * ‖V1 t‖ ≤ a * (BM * a) :=
            mul_le_mul hat h1M (norm_nonneg _) ha0.le
        _ = BM * a ^ 2 := by ring
    have hνC : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    have dVν : ‖(lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2‖ ≤ 5 * BM ^ 2 * a ^ 2 := by
      have k1 := norm_sub_le ((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν) (Vν t ^ 2)
      have k2 := norm_sub_le lν (((a * t : ℝ) : ℂ) * Vν t)
      have k3 : ‖Vν t ^ 2‖ ≤ BM ^ 2 * a ^ 2 := by
        rw [norm_pow]
        calc ‖Vν t‖ ^ 2 ≤ (BM * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hνM 2
          _ = BM ^ 2 * a ^ 2 := by ring
      rw [norm_div, hνC] at k1
      have k4 : ‖lν - ((a * t : ℝ) : ℂ) * Vν t‖ / ν ≤ 4 * BM * a ^ 2 := by
        rw [div_le_iff₀ hν0]
        have h1 : (Kz + 1) * a ^ 2 ≤ BM * a ^ 2 := mul_le_mul_of_nonneg_right hBM (sq_nonneg a)
        have h2 : 4 * BM * a ^ 2 * (1 / 2) ≤ 4 * BM * a ^ 2 * ν :=
          mul_le_mul_of_nonneg_left hν1 (by positivity)
        linarith
      have k5 : BM * a ^ 2 ≤ BM ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
      linarith
    have dV1 : ‖(l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2‖ ≤
        3 * BM ^ 2 * a ^ 2 := by
      rw [Complex.ofReal_one, div_one]
      have k1 := norm_sub_le (l1 - ((a * t : ℝ) : ℂ) * V1 t) (V1 t ^ 2)
      have k2 := norm_sub_le l1 (((a * t : ℝ) : ℂ) * V1 t)
      have k3 : ‖V1 t ^ 2‖ ≤ BM ^ 2 * a ^ 2 := by
        rw [norm_pow]
        calc ‖V1 t‖ ^ 2 ≤ (BM * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1M 2
          _ = BM ^ 2 * a ^ 2 := by ring
      have h1 : Kz * a ^ 2 ≤ BM ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
      have h2 : BM * a ^ 2 ≤ BM ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
      linarith
    have dU : ‖l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2‖ ≤ 3 * BM ^ 2 * a ^ 2 := by
      have e : l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2 = l1 - U t * (U t + ((a * t : ℝ) : ℂ)) := by
        ring
      rw [e]
      have k1 := norm_sub_le l1 (U t * (U t + ((a * t : ℝ) : ℂ)))
      have k2 : ‖U t * (U t + ((a * t : ℝ) : ℂ))‖ ≤ (BM + 1) * BM * a ^ 2 := by
        rw [norm_mul]
        calc ‖U t‖ * ‖U t + ((a * t : ℝ) : ℂ)‖ ≤ ((BM + 1) * a) * (BM * a) :=
              mul_le_mul hUb hUM (norm_nonneg _) (by positivity)
          _ = (BM + 1) * BM * a ^ 2 := by ring
      have h1 : Kz * a ^ 2 ≤ BM ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
      have h2 : (BM + 1) * BM * a ^ 2 ≤ 2 * BM ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
      linarith
    have hdiff : ‖Vν t - V1 t‖ ≤ 2 * BM * a := (norm_sub_le _ _).trans (by linarith)
    have hc'e : c' t = ((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) / (V1 t - U t) -
      (Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2)) / (V1 t - U t) ^ 2 := by
      have hne : V1 t - U t ≠ 0 := norm_pos_iff.mp hDpos
      rw [hc']; field_simp
    rw [hc'e]
    have T1 : ‖((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) / (V1 t - U t)‖ ≤
        64 * BM ^ 2 * a := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add dVν dV1))
        (by positivity) hD).trans (le_of_eq ?_)
      field_simp; ring
    have T2 : ‖(Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2)) / (V1 t - U t) ^ 2‖ ≤
        768 * BM ^ 3 * a := by
      rw [norm_div, norm_mul, norm_pow]
      refine (div_le_div₀ (by positivity)
        (mul_le_mul hdiff ((norm_sub_le _ _).trans (add_le_add dV1 dU)) (norm_nonneg _) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hD 2)).trans (le_of_eq ?_)
      field_simp; ring
    have hBM23 : BM ^ 2 ≤ BM ^ 3 := by nlinarith
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := chatC a ν μ z gm gm1) (a := x)
    (b := 1) (C := 840 * BM ^ 3 * a)
    (fun t ht => (hderiv t ⟨hx.1.trans ht.1, ht.2⟩).hasDerivWithinAt)
    (fun t ht => hbound t ⟨hx.1.trans ht.1, ht.2.le⟩) 1 ⟨hx.2, le_rfl⟩
  rw [norm_sub_rev]
  exact hmv

/-- **Full outer package on the transition region**: for `a ≥ 9216`, `1/2 ≤ ν < 1`, `0 ≤ μ ≤ 1`,
`Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²` (`K_z = C₀ + 1`,
`B_M = 4 K_z + 36 √K_z + 13`):
* the even series solutions do not vanish on `[0, 1]`, with `|V_ν|, |V₁| ≤ B_M a` and
  `Re(V_ν + ax/(2ν)) ≥ 3a/16` on `[3/4, 1]`;
* there is a recessive solution `g₋` on `[1/2, ∞)` with `recU1 = g₋'(1)/g₋(1)` and
  `|g₋'/g₋ + ax| ≤ (4 K_z + 1) a ≤ B_M a`;
* on `[3/4, 1]`, `|V₁ - U| ≥ a/8` and `|ĉ(x) - c_out(z)| ≤ 840 B_M³ a(1 - x)`;
* `(1 - ν)|z - a|² / (108(a² + |z - a|)²) ≤ |c_out(z)| ≤ 1536`. -/
theorem trans_outer_package {a ν μ C₀ : ℝ} {z : ℂ} (ha : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hre : -(a / 16) ≤ z.re)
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
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨hlamlo, hzlo, hzhi, hsec96, hsec48, hz0, hlam0, -, -, hR576⟩ :=
    trans_region_facts (by linarith) hν1 hν2 (by norm_num) (by norm_num) hC₀ hre' hM hC
  have hsz : √‖z‖ ≤ √Kz * a := by
    have h1 : √‖z‖ ≤ √(Kz * a ^ 2) := Real.sqrt_le_sqrt hzhi
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le] at h1
    exact h1
  have hshift1 : z - ((a + (0 : ℝ) : ℝ) : ℂ) = z - a := by push_cast; ring
  have hshiftν : z - ((a + μ : ℝ) : ℂ) = z - a - μ := by push_cast; ring
  have hS1 := serSol_evenSol (z := z) (a := a) (μ := 0) (d := 1) one_pos
  have hSν := serSol_evenSol (z := z) (a := a) (μ := μ) (d := ν) hν0
  have hB1 := transition_logDeriv_bounds (μ := 0) (c := 1 / 16) (d := 1) (ε := 0)
    (by linarith) (by norm_num) le_rfl zero_le_one (by norm_num) le_rfl zero_le_one
    hre' hR576 hS1 (fun _ => le_rfl)
  have hBν := transition_logDeriv_bounds (μ := μ) (c := 1 / 16) (d := ν) (ε := 0)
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
    have htr := transition_robin (μ := μ) (c := 1 / 16) (d := ν) (ε := 0) ha (by norm_num)
      hμ0 hμ1 hν1 hν2.le zero_le_one hre' hR576 hSν (fun _ => le_rfl) hx.1 hx.2
    rw [hshiftν] at htr
    refine ⟨htr.1, htr.2.trans ?_⟩
    simp only [BM]
    nlinarith
  -- the recessive solution on `[1/2, ∞)`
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
    have htr1 := (transition_robin (μ := 0) (c := 1 / 16) (d := 1) (ε := 0) ha (by norm_num)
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

end TransOuter

/-! ### Cold Robin condition on the transition region via the even Riccati difference -/

section TransColdRobin

variable {a ν μ : ℝ} {z : ℂ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Exact zero-Wronskian identity for two solutions of `ν y'' - ax y' = (lam + E) y` on `[0, X]`
with `y'(0) = H'(0) = 0`: `y'(X) H(X) = H'(X) y(X)`. -/
lemma cold_exact_robin_ode (hν : 0 < ν) {X : ℝ} (hX : 0 ≤ X)
    {y y₁ H H₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X)) (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioo 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + E x) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0)
    (hHX : H X ≠ 0) :
    y₁ X = (H₁ X / H X) * y X := by
  set Ω : ℝ → ℂ := fun x => (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) * (y x * H₁ x - y₁ x * H x)
  have hΩd : ∀ x ∈ Ioo 0 X, HasDerivAt Ω 0 x := by
    intro x hx
    have he : HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ))
        ((Real.exp (-(a * x ^ 2 / (2 * ν))) * (-(a * x / ν)) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * x / ν)) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν) |>.neg
        convert this using 1; field_simp; ring
      exact h1.exp.ofReal_comp
    have h := he.mul (((hy x hx).mul (hH₁ x hx)).sub ((hy₁ x hx).mul (hH x hx)))
    refine h.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast; field_simp; ring
  have hΩc : ContinuousOn Ω (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
      ((hyc.mul hH₁c).sub (hy₁c.mul hHc))
  have hconst : Ω X = Ω 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hX hΩc
      (fun x hx => (hΩd x hx).hasDerivWithinAt) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hΩ0 : Ω 0 = 0 := by simp [Ω, hneu, hneuH]
  rw [hΩ0] at hconst
  have hexp : (Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hW : y X * H₁ X - y₁ X * H X = 0 := (mul_eq_zero.mp hconst).resolve_left hexp
  field_simp
  linear_combination -hW

/-- **Even Riccati perturbation on the transition strip** (Step 1 of `transv4:theorem`):
for `a ≥ 9216`, `1/2 ≤ ν ≤ 1`, `0 ≤ μ ≤ 1`, `Re z ≥ -(a/16)`, `|z| ≥ 576a`, `0 ≤ X ≤ 1`,
and a continuous `E` with `0 ≤ E ≤ εE ≤ 1` on `[0, X]`, there is an even solution `gE` of
`ν gE'' + ax gE' - E gE = (z - a - μ) gE` on `[0, X]` (`gE(0) = 1`, `gE'(0) = 0`, `gE ≠ 0` on
`[0, X]`) such that `|gE'(X)/gE(X) - evenV ν a (z - a - μ) X| ≤ 2 e^a εE`. -/
theorem trans_riccati_diff (ha : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(a / 16) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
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
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith
  have hBE := transition_logDeriv_bounds (by linarith) (by norm_num) hμ0 hμ1 hν1 hν2 hε1 hre' hR
    hSE hEcε
  have hBν := transition_logDeriv_bounds (ε := 0) (by linarith) (by norm_num) hμ0 hμ1 hν1 hν2
    zero_le_one hre' hR hSν (fun _ => le_rfl)
  set gν := serSol ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgνd
  set gν1 := serSol1 ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgν1d
  set gν2 := serSol2 ν a 0 (z - ((a + μ : ℝ) : ℂ)) with hgν2d
  set VE : ℝ → ℂ := fun y => gE1 y / gE y
  set Vν : ℝ → ℂ := fun y => gν1 y / gν y
  set ω : ℝ → ℂ := fun y => ((a * y / ν : ℝ) : ℂ) + VE y + Vν y
  set I : ℝ → ℂ := fun y => (Real.exp (a * y ^ 2 / (2 * ν)) : ℂ) * gE y * gν y
  have hsub : ∀ y ∈ Icc 0 X, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hX1⟩
  -- `Re ω ≥ -a` on `[0, X]`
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
  -- derivative of `VE - Vν` and of `I`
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
    have hy1 := hsub y hy
    have hEnz := (hBE y hy1).1
    have hνnz := (hBν y hy1).1
    have h := ((hasDerivAt_gaussExp ν a y hν0).mul (hSE.hg y)).mul (hSν.hg y)
    refine h.congr_deriv ?_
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

/-- **Cold Robin condition for the fuel resolvent solution on the transition strip**:
if `zu - Tu = G` with `G = 0` on `[0, X]` (`0 < X ≤ 1`) and `0 ≤ E ≤ εE ≤ 1` on `[0, X]`, then
with `H_ν = evenV ν a (z - a - μ) X + aX/ν`,
`‖u'(X) - H_ν u(X)‖ ≤ 2 e^a εE ‖u(X)‖`. -/
theorem fuel_cold_robin_trans (ha : 0 < a) (ha9 : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(a / 16) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (u : ouDomain ha) {G : 𝓗} {g : ℝ → ℂ}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    {X εE : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) (hε0 : 0 ≤ εE) (hε1 : εE ≤ 1)
    (hg0 : ∀ x ∈ Icc 0 X, g x = 0) (hEε : ∀ x ∈ Icc 0 X, E x ≤ εE) :
    ‖ouRepD ha u X - (evenV ν a (z - a - μ) X + ((a * X / ν : ℝ) : ℂ)) * ouRep ha (u : 𝓗) X‖ ≤
      2 * Real.exp a * εE * ‖ouRep ha (u : 𝓗) X‖ := by
  have hν0 : 0 < ν := by linarith
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  obtain ⟨gE, gE1, gE2, hgE, hgE1, hodeE, hneuE, -, hEnz, hdiff⟩ :=
    trans_riccati_diff ha9 hν1 hν2 hμ0 hμ1 hre hR hEc hE0 hX0.le hX1 hε0 hε1 hEε
  -- transform `gE` to `HE = e^{ax²/(2ν)} gE`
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
  -- `u` solves the exact same homogeneous ODE on `(0, X)` with `u'(0) = 0`
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdom := ouRep_domain ha u
  have hy : ∀ x ∈ Ioo 0 X, HasDerivAt (ouRep ha (u : 𝓗)) (ouRepD ha u x) x :=
    fun x hx => hdom.2.2.1 x hx.1
  have hy₁ : ∀ x ∈ Ioo 0 X, HasDerivAt (ouRepD ha u)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x + ((z - μ) + E x) * ouRep ha (u : 𝓗) x)) x := by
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

end TransColdRobin

end ThermoBlowup.TransRed
