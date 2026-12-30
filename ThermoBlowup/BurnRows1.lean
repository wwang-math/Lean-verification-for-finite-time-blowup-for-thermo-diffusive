/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 1: Lemma `burnlowv4:frame` (Frame rows and reaction sampling on `Γ_ρ`)

For fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, and `M ≥ 0`, uniformly on the fixed low circle
`Γ_ρ = {|z| = ρa}`:

1. **Free-frame form-domain bound & kernel identity** (`frameB_form_bound`, `frameB_identity`):
   for `Y ∈ formDomain ha`, `B_z Y ∈ formDomain ha` with `D(B_z Y) ≤ 16 D(Y)` and
   `‖B_z Y‖ ≤ (4 + 2/ρ) ‖Y‖`; moreover, for every `x ∈ [3/4, 5/4]` and large `a`,
   `(B_z Y)(x) = ν Y(x) + ∫_0^∞ 𝓕_z(x, y) Y(y) dy`
   where `𝓕_z = KummerFrame.frameKernel a ν μ z` satisfies the three-region bound
   `KummerFrame.m3_frameKernel_bounds`.
2. **Hot frame row** (`burnlow_hotrow`, `hot_integral_bound`):
   for `x ∈ [3/4, 5/4]` and `x_h = xof Ps innerC0 0`,
   `∫_{x_h}^∞ (1 + y)² |𝓕_z(x, y)|² / m(y) dy ≤ C_hot a² e^{ax²/2}`,
   paired with the hot lower bound `E(y) ≥ P² / (200(1 + y)²)` to give
   `|∫_{x_h}^∞ 𝓕_z(x, y) Y(y) dy| ≤ C a P^{-1/2} ‖√E Y‖_X`.
3. **Cold input split & local frame row** (`burnlow_frame_local_at`):
   splitting `s = 1_{[X₁,∞)} s + 1_{[0,X₁)} s` (`X₁ = xof P c₀ (-Z)`), using the discarded
   Sobolev bound via `OUFunctions.norm_ouRep_le`, the cold Kummer comparison
   (`FLKummer.freeH_ratio_annulus` + `CPColumn.cold_difference_bound` +
   `LowLocal1.fuel_cold_robin_loc`), the strip local bound, and the hot row bound.
4. **Reaction sampling** (`burnlowv4:sample`) and the constructed-family theorems.
-/
import ThermoBlowup.KummerFrame
import ThermoBlowup.FrameSplit
import ThermoBlowup.FastOrdinary
import ThermoBlowup.BurnLowEnergy
import ThermoBlowup.BurnLowLocalFam
import ThermoBlowup.BurnLowLocalRFam
import ThermoBlowup.BurnLowREnergy3
import ThermoBlowup.FLKummer
import ThermoBlowup.FLColumn
import ThermoBlowup.CPCentralProj
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.R10Defs

open MeasureTheory Set Filter Topology Complex Metric Real Polynomial
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Form-domain preservation and operator bound for `frameB` on `Γ_ρ` -/

section FrameBFormDomain

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `frameD u` lies in `formDomain ha` and has zero Dirichlet energy (since it is supported on
the `n = 0` Hermite mode). -/
lemma frameD_mem_formDomain (ha : 0 < a) (ν μ : ℝ) (u : 𝓗) :
    frameD ha ν μ u ∈ formDomain ha ∧ formNormSq ha (frameD ha ν μ u) = 0 := by
  have hterm : ∀ n : ℕ, 2 * a * (n : ℝ) *
      ‖((hermiteBasis ha).repr (frameD ha ν μ u) : ℕ → ℂ) n‖ ^ 2 = 0 := by
    intro n
    rw [repr_frameD]
    rcases n with _ | n <;> simp
  refine ⟨?_, ?_⟩
  · show Summable _
    simp_rw [hterm]
    exact summable_zero
  · unfold formNormSq
    simp_rw [hterm]
    exact tsum_zero

/-- On `0 < ‖z‖ ≤ a / 2` with `Re z ≥ -a / 8`, `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`, the frame operator
`frameB` preserves `formDomain ha` with `formNormSq ha (frameB ... u) ≤ 16 * formNormSq ha u`. -/
theorem frameB_form_bound {ν μ : ℝ} {z : ℂ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    {u : 𝓗} (hu : u ∈ formDomain ha) :
    frameB ha hz hz0 ν μ u ∈ formDomain ha ∧
      formNormSq ha (frameB ha hz hz0 ν μ u) ≤ 16 * formNormSq ha u := by
  obtain ⟨hregM, hregB⟩ := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hu
  have hsplit := frameB_split ha hz hz0 hzs ν μ
  have heq : ∀ n : ℕ, 2 * a * (n : ℝ) *
      ‖((hermiteBasis ha).repr (frameB ha hz hz0 ν μ u) : ℕ → ℂ) n‖ ^ 2 =
      2 * a * (n : ℝ) *
      ‖((hermiteBasis ha).repr (frameBreg ha ν μ z u) : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    rcases n with _ | n
    · simp
    · rw [hsplit, add_apply, smul_apply, map_add,
        map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, repr_frameD]
      simp
  refine ⟨?_, ?_⟩
  · show Summable _
    simp_rw [heq]
    exact hregM
  · unfold formNormSq
    simp_rw [heq]
    exact hregB

/-- Operator norm bound for `frameD`: `‖frameD ha ν μ u‖ ≤ ((1 - ν) * a * √2 + μ) * ‖u‖`. -/
lemma norm_frameD_le {ν μ : ℝ} (ha : 0 < a) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (u : 𝓗) :
    ‖frameD ha ν μ u‖ ≤ ((1 - ν) * a * Real.sqrt 2 + μ) * ‖u‖ := by
  rw [frameD_apply, norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one]
  have hc0 : ‖((hermiteBasis ha).repr u : ℕ → ℂ) 0‖ ≤ ‖u‖ := by
    rw [HilbertBasis.repr_apply_apply]
    calc ‖inner ℂ (hermiteBasis ha 0) u‖ ≤ ‖hermiteBasis ha 0‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [(hermiteBasis ha).orthonormal.1 0, one_mul]
  have hc1 : ‖((hermiteBasis ha).repr u : ℕ → ℂ) 1‖ ≤ ‖u‖ := by
    rw [HilbertBasis.repr_apply_apply]
    calc ‖inner ℂ (hermiteBasis ha 1) u‖ ≤ ‖hermiteBasis ha 1‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [(hermiteBasis ha).orthonormal.1 1, one_mul]
  have h1 : 0 ≤ (1 - ν) * a * Real.sqrt 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  calc ‖(((1 - ν) * a * Real.sqrt 2 : ℝ) : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 1 -
        (μ : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 0‖
      ≤ ‖(((1 - ν) * a * Real.sqrt 2 : ℝ) : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 1‖ +
        ‖(μ : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 0‖ := norm_sub_le _ _
    _ = (1 - ν) * a * Real.sqrt 2 * ‖((hermiteBasis ha).repr u : ℕ → ℂ) 1‖ +
        μ * ‖((hermiteBasis ha).repr u : ℕ → ℂ) 0‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg hμ0]
    _ ≤ (1 - ν) * a * Real.sqrt 2 * ‖u‖ + μ * ‖u‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hc1 h1) (mul_le_mul_of_nonneg_left hc0 hμ0)
    _ = ((1 - ν) * a * Real.sqrt 2 + μ) * ‖u‖ := by ring

/-- Operator norm bound for `frameB` on `Γ_ρ`: `‖frameB ... u‖ ≤ (4 + 2 / ρ) * ‖u‖`. -/
theorem norm_frameB_le {ν μ ρ : ℝ} {z : ℂ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzr : ‖z‖ = ρ * a) (u : 𝓗) :
    ‖frameB (by linarith : 0 < a) hz hz0 ν μ u‖ ≤ (4 + 2 / ρ) * ‖u‖ := by
  have ha : 0 < a := by linarith
  have hzs : ‖z‖ ≤ a / 2 := by rw [hzr]; nlinarith
  have hμa : μ ≤ a := by linarith
  rw [frameB_split ha hz hz0 hzs ν μ, add_apply, smul_apply]
  have hreg : ‖frameBreg ha ν μ z u‖ ≤ 4 * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z) (norm_nonneg u))
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hcoef : (1 - ν) * a * Real.sqrt 2 + μ ≤ 2 * a := by
    have h1 : (1 - ν) * Real.sqrt 2 ≤ 1 := by
      have : 1 - ν ≤ 1 / 2 := by linarith
      nlinarith [Real.sqrt_nonneg 2]
    have h2 : (1 - ν) * a * Real.sqrt 2 = ((1 - ν) * Real.sqrt 2) * a := by ring
    nlinarith
  have hD : ‖z⁻¹ • frameD ha ν μ u‖ ≤ (2 / ρ) * ‖u‖ := by
    rw [norm_smul, norm_inv, hzr]
    calc (ρ * a)⁻¹ * ‖frameD ha ν μ u‖
        ≤ (ρ * a)⁻¹ * (((1 - ν) * a * Real.sqrt 2 + μ) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_frameD_le ha hν2 hμ0 u) (by positivity)
      _ ≤ (ρ * a)⁻¹ * ((2 * a) * ‖u‖) := by gcongr
      _ = (2 / ρ) * ‖u‖ := by field_simp
  calc ‖frameBreg ha ν μ z u + z⁻¹ • frameD ha ν μ u‖
      ≤ ‖frameBreg ha ν μ z u‖ + ‖z⁻¹ • frameD ha ν μ u‖ := norm_add_le _ _
    _ ≤ 4 * ‖u‖ + (2 / ρ) * ‖u‖ := add_le_add hreg hD
    _ = (4 + 2 / ρ) * ‖u‖ := by ring

end FrameBFormDomain

/-! ### Section 2: Free-frame kernel identity on `Γ_ρ` (`frameB_identity`) -/

section FrameBIdentity

open KummerFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Elementary bound: `(1 + t)^k * exp(-c * t)` is bounded on `[0, ∞)` for `c > 0`. -/
lemma poly_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k * Real.exp (-(c * t)) ≤ C := by
  refine ⟨(2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k), by positivity, fun t ht => ?_⟩
  have hct : 0 ≤ c * t := mul_nonneg hc.le ht
  have hpow : (c * t) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) hct k
  have ht_exp : t ^ k * Real.exp (-(c * t)) ≤ (k.factorial : ℝ) / c ^ k := by
    have hmul : (c * t) ^ k ≤ Real.exp (c * t) * (k.factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hpow
    rw [mul_pow] at hmul
    have h1 : t ^ k ≤ (k.factorial : ℝ) / c ^ k * Real.exp (c * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c * t))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact h2
  have hsum : (1 + t) ^ k ≤ (2 : ℝ) ^ k * (1 + t ^ k) := by
    rcases le_total t 1 with ht1 | h1t
    · calc (1 + t) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (1 + t ^ k) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k])
    · calc (1 + t) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = (2 : ℝ) ^ k * t ^ k := mul_pow 2 t k
        _ ≤ (2 : ℝ) ^ k * (1 + t ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he1 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc (1 + t) ^ k * Real.exp (-(c * t))
      ≤ (2 : ℝ) ^ k * (1 + t ^ k) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = (2 : ℝ) ^ k * (Real.exp (-(c * t)) + t ^ k * Real.exp (-(c * t))) := by ring
    _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) := by gcongr

/-- Polynomial times Gaussian decay is integrable on `Ioi 0`. -/
lemma integrableOn_poly_mul_gaussWeight (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun y : ℝ => (1 + y) ^ k * gaussWeight a y) (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := poly_mul_exp_neg_le (c := a / 2) (by positivity) k
  have hint : IntegrableOn (fun y : ℝ => C * Real.exp (a / 2) * Real.exp (-(a / 2) * y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
  refine hint.mono' ?_ ?_
  · exact (((continuous_const.add continuous_id).pow k).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (gaussWeight_pos a y).le)]
    have hsq : -(a * y ^ 2 / 2) ≤ a / 2 - a * y := by
      have : 0 ≤ a * (y - 1) ^ 2 / 2 := by positivity
      linarith
    have hgw : gaussWeight a y ≤
        Real.exp (a / 2) * Real.exp (-(a / 2 * y)) * Real.exp (-(a / 2) * y) := by
      unfold gaussWeight
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (1 + y) ^ k * gaussWeight a y
        ≤ (1 + y) ^ k * (Real.exp (a / 2) * Real.exp (-(a / 2 * y)) * Real.exp (-(a / 2) * y)) :=
          mul_le_mul_of_nonneg_left hgw (pow_nonneg (by linarith) k)
      _ = ((1 + y) ^ k * Real.exp (-(a / 2 * y))) * (Real.exp (a / 2) * Real.exp (-(a / 2) * y)) := by
          ring
      _ ≤ C * (Real.exp (a / 2) * Real.exp (-(a / 2) * y)) :=
          mul_le_mul_of_nonneg_right (hbd y hy0) (by positivity)
      _ = C * Real.exp (a / 2) * Real.exp (-(a / 2) * y) := by ring

/-- Every integer polynomial evaluated in `ℝ` has a polynomial bound on `[0, ∞)`. -/
lemma poly_aeval_bound (p : Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |aeval t p| ≤ C * (1 + t) ^ p.natDegree := by
  set C : ℝ := 1 + ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| with hCdef
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨C, hCpos, fun t ht => ?_⟩
  rw [Polynomial.aeval_eq_sum_range]
  have h1 : |∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * t ^ k| ≤
      ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ) * t ^ k| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ) * t ^ k| ≤
      (∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|) * (1 + t) ^ p.natDegree := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul, abs_pow, abs_of_nonneg ht]
    have hkd : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htk : t ^ k ≤ (1 + t) ^ p.natDegree :=
      (pow_le_pow_left₀ ht (by linarith : t ≤ 1 + t) k).trans
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + t) hkd)
    exact mul_le_mul_of_nonneg_left htk (abs_nonneg _)
  have h3 : (∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|) * (1 + t) ^ p.natDegree ≤
      C * (1 + t) ^ p.natDegree := by
    gcongr; linarith
  have hsmul : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • t ^ k) =
      ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * t ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul]
  rw [hsmul]
  exact h1.trans (h2.trans h3)

/-- Polynomial growth of `hermFun a n` on `[0, ∞)`. -/
lemma hermFun_poly_bound (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℝ, 0 ≤ y → |hermFun a n y| ≤ C * (1 + y) ^ k := by
  obtain ⟨Cp, hCp, hp⟩ := poly_aeval_bound (hermite (2 * n))
  set k := (hermite (2 * n)).natDegree
  set s := max (Real.sqrt a) 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hcpos : 0 < hermC a n := hermC_pos ha n
  refine ⟨Cp * s ^ k / hermC a n, by positivity, k, fun y hy => ?_⟩
  unfold hermFun
  rw [abs_div, abs_of_pos hcpos]
  have hsy : 0 ≤ Real.sqrt a * y := mul_nonneg (Real.sqrt_nonneg a) hy
  have h1 := hp (Real.sqrt a * y) hsy
  have h2 : 1 + Real.sqrt a * y ≤ s * (1 + y) := by
    have : Real.sqrt a ≤ s := le_max_left _ _
    nlinarith
  have h3 : (1 + Real.sqrt a * y) ^ k ≤ s ^ k * (1 + y) ^ k := by
    calc (1 + Real.sqrt a * y) ^ k ≤ (s * (1 + y)) ^ k :=
          pow_le_pow_left₀ (by linarith) h2 k
      _ = s ^ k * (1 + y) ^ k := mul_pow s (1 + y) k
  calc |aeval (Real.sqrt a * y) (hermite (2 * n))| / hermC a n
      ≤ Cp * (1 + Real.sqrt a * y) ^ k / hermC a n :=
        div_le_div_of_nonneg_right h1 hcpos.le
    _ ≤ Cp * (s ^ k * (1 + y) ^ k) / hermC a n := by gcongr
    _ = Cp * s ^ k / hermC a n * (1 + y) ^ k := by ring

/-- Polynomial growth of `hermDeriv a n` on `[0, ∞)`. -/
lemma hermDeriv_poly_bound (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℝ, 0 ≤ y → |hermDeriv a n y| ≤ C * (1 + y) ^ k := by
  obtain ⟨Cp, hCp, hp⟩ := poly_aeval_bound (derivative (hermite (2 * n)))
  set k := (derivative (hermite (2 * n))).natDegree
  set s := max (Real.sqrt a) 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hcpos : 0 < hermC a n := hermC_pos ha n
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine ⟨Real.sqrt a * Cp * s ^ k / hermC a n, by positivity, k, fun y hy => ?_⟩
  unfold hermDeriv
  rw [abs_div, abs_mul, abs_of_pos hsa, abs_of_pos hcpos]
  have hsy : 0 ≤ Real.sqrt a * y := mul_nonneg hsa.le hy
  have h1 := hp (Real.sqrt a * y) hsy
  have h2 : 1 + Real.sqrt a * y ≤ s * (1 + y) := by
    have : Real.sqrt a ≤ s := le_max_left _ _
    nlinarith
  have h3 : (1 + Real.sqrt a * y) ^ k ≤ s ^ k * (1 + y) ^ k := by
    calc (1 + Real.sqrt a * y) ^ k ≤ (s * (1 + y)) ^ k :=
          pow_le_pow_left₀ (by linarith) h2 k
      _ = s ^ k * (1 + y) ^ k := mul_pow s (1 + y) k
  calc Real.sqrt a * |aeval (Real.sqrt a * y) (derivative (hermite (2 * n)))| / hermC a n
      ≤ Real.sqrt a * (Cp * (1 + Real.sqrt a * y) ^ k) / hermC a n := by gcongr
    _ ≤ Real.sqrt a * (Cp * (s ^ k * (1 + y) ^ k)) / hermC a n := by gcongr
    _ = Real.sqrt a * Cp * s ^ k / hermC a n * (1 + y) ^ k := by ring

/-- Pointwise evaluation of `ouRep` on a Hermite basis function. -/
lemma ouRep_hermiteBasis (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hermiteBasis ha n) x = (hermFun a n x : ℂ) := by
  have htr : hTrunc ha (hermiteBasis ha n) (n + 1) = hermiteBasis ha n := by
    unfold hTrunc
    rw [Finset.sum_eq_single n]
    · simp [(hermiteBasis ha).repr_self]
    · intro k _ hkn
      have : ((hermiteBasis ha).repr (hermiteBasis ha n) : ℕ → ℂ) k = 0 := by
        rw [(hermiteBasis ha).repr_self, lp.single_apply, Pi.single_apply]
        exact ite_eq_right_iff.mpr fun h => (hkn h).elim
      rw [this, zero_smul]
    · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  rw [← htr, ouRep_hTrunc ha (hermiteBasis ha n) (n + 1) hx, Finset.sum_eq_single n]
  · simp [(hermiteBasis ha).repr_self]
  · intro k _ hkn
    have : ((hermiteBasis ha).repr (hermiteBasis ha n) : ℕ → ℂ) k = 0 := by
      rw [(hermiteBasis ha).repr_self, lp.single_apply, Pi.single_apply]
      exact ite_eq_right_iff.mpr fun h => (hkn h).elim
    rw [this, zero_mul]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- On `y ≥ 1/2`, `recY` and `recY1` obey simple polynomial bounds when `|b| ≤ 1/64` and
`a ≥ 1200`. -/
lemma recY_recY1_poly_bound {b : ℂ} (ha12 : 1200 ≤ a) (hb : ‖b‖ ≤ 1 / 64) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recY a b y‖ ≤ C * (1 + y) ∧ ‖recY1 a b y‖ ≤ C * (1 + y) := by
  have ha0 : 0 < a := by linarith
  have ha8 : 800 ≤ a := by linarith
  have hB : ‖b‖ ≤ 1 / 64 := hb
  have haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a := by linarith
  have haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a := by
    norm_num; linarith
  have hlog := recY_logDeriv_asymp hB ha8 haB
  have hmag := recY_magnitude hB ha8 haB haC
  set CU : ℝ := 528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)
  have hCU0 : 0 ≤ CU := by positivity
  have hbre : |b.re| ≤ 1 / 64 := (Complex.abs_re_le_norm b).trans hb
  have hbre1 : -b.re ≤ 1 / 2 := by linarith [(abs_le.mp hbre).1]
  set C1 : ℝ := Real.exp 1 * max a 1
  set C2 : ℝ := 2 * (1 / 64) * 2 + 8 * CU / a
  refine ⟨max C1 (C1 * C2), by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hay : 1 ≤ a * y ^ 2 / 2 := by
    have : 1 / 4 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hpow : (a * y ^ 2 / 2) ^ (-b.re) ≤ (a * y ^ 2 / 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hay hbre1
  have hsq : (a * y ^ 2 / 2) ^ (1 / 2 : ℝ) ≤ max a 1 * (1 + y) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : a * y ^ 2 / 2 ≤ (max a 1 * (1 + y)) ^ 2 := by
      have ha_le : a ≤ max a 1 := le_max_left a 1
      have h1m : 1 ≤ max a 1 := le_max_right a 1
      have ha_le2 : a ≤ max a 1 ^ 2 := by nlinarith
      have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
      have hay2 : a * y ^ 2 / 2 ≤ a * y ^ 2 := by nlinarith [sq_nonneg y]
      calc a * y ^ 2 / 2 ≤ a * y ^ 2 := hay2
        _ ≤ max a 1 ^ 2 * (1 + y) ^ 2 := mul_le_mul ha_le2 hy2 (sq_nonneg y) (by positivity)
        _ = (max a 1 * (1 + y)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
  have hY : ‖recY a b y‖ ≤ C1 * (1 + y) := by
    calc ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) := (hmag y hy).2
      _ ≤ Real.exp 1 * (max a 1 * (1 + y)) :=
          mul_le_mul_of_nonneg_left (hpow.trans hsq) (Real.exp_pos 1).le
      _ = C1 * (1 + y) := by ring
  have hratio : ‖recY1 a b y / recY a b y‖ ≤ C2 := by
    have hl := (hlog y hy).2
    have hsplit : recY1 a b y / recY a b y =
        (recY1 a b y / recY a b y + 2 * b / (y : ℂ)) - 2 * b / (y : ℂ) := by ring
    rw [hsplit]
    have h2b : ‖2 * b / (y : ℂ)‖ ≤ 2 * (1 / 64) * 2 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0,
        Complex.norm_ofNat]
      have : 2 * ‖b‖ ≤ 2 * (1 / 64) := by linarith
      rw [div_le_iff₀ hy0]; nlinarith
    have hcu : CU / (a * y ^ 3) ≤ 8 * CU / a := by
      have hy3 : 1 / 8 ≤ y ^ 3 := by
        have hy2 : 1 / 4 ≤ y ^ 2 := by nlinarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) ha0]
      calc CU * a = 8 * CU * (a * (1 / 8)) := by ring
        _ ≤ 8 * CU * (a * y ^ 3) := by gcongr
    calc ‖(recY1 a b y / recY a b y + 2 * b / (y : ℂ)) - 2 * b / (y : ℂ)‖
        ≤ ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ + ‖2 * b / (y : ℂ)‖ := norm_sub_le _ _
      _ ≤ CU / (a * y ^ 3) + 2 * (1 / 64) * 2 := add_le_add hl h2b
      _ ≤ 8 * CU / a + 2 * (1 / 64) * 2 := by linarith
      _ = C2 := by ring
  have hY1 : ‖recY1 a b y‖ ≤ C1 * C2 * (1 + y) := by
    have hnz : recY a b y ≠ 0 := (hlog y hy).1
    have hmul : recY1 a b y = (recY1 a b y / recY a b y) * recY a b y := by field_simp
    rw [hmul, norm_mul]
    calc ‖recY1 a b y / recY a b y‖ * ‖recY a b y‖
        ≤ C2 * (C1 * (1 + y)) := mul_le_mul hratio hY (norm_nonneg _) (by positivity)
      _ = C1 * C2 * (1 + y) := by ring
  exact ⟨hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)),
    hY1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩

/-- Integrability of `physGamma a z x y * P(y)` on `Ioi 0` for any continuous `P` of polynomial
growth on `[0, ∞)`. -/
lemma integrableOn_physGamma_mul_poly {z : ℂ} (ha12 : 1200 ≤ a) (hzs : ‖z‖ ≤ a / 32)
    {x : ℝ} (hx : 1 / 2 ≤ x) {P : ℝ → ℂ} (hPc : Continuous P) {CP : ℝ} {kP : ℕ}
    (hPbd : ∀ y : ℝ, 0 ≤ y → ‖P y‖ ≤ CP * (1 + y) ^ kP) :
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioc 0 x) ∧
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioi x) := by
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hb_le : ‖b‖ ≤ 1 / 64 := by
    rw [hbdef, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound ha12 hb_le
  constructor
  · have hc : Continuous (fun y : ℝ => -(recY a b x / wronskian a b 1) *
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y * P y) := by
      have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
        continuous_iff_continuousAt.mpr fun y =>
          (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
      exact (continuous_const.mul hS).mul hPc
    have h1 : IntegrableOn (fun y : ℝ => -(recY a b x / wronskian a b 1) *
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y * P y) (Ioc 0 x) :=
      hc.integrableOn_Ioc (μ := volume)
    exact h1.congr_fun (fun y hy => by rw [physGamma_of_le a z hy.2, ← hbdef]) measurableSet_Ioc
  · have hc : Continuous (fun y : ℝ => -(evenH a b x / wronskian a b 1) *
        recG a b y * P y) := by
      have hR : Continuous (recG a b) :=
        continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
      exact (continuous_const.mul hR).mul hPc
    set pR : ℝ := ‖evenH a b x / wronskian a b 1‖
    have hdom : IntegrableOn (fun y : ℝ =>
        pR * CY * CP * ((1 + y) ^ (1 + kP) * gaussWeight a y)) (Ioi x) :=
      ((integrableOn_poly_mul_gaussWeight ha (1 + kP)).mono_set
        (Ioi_subset_Ioi hx0.le)).const_mul (pR * CY * CP)
    have h1 : IntegrableOn (fun y : ℝ => -(evenH a b x / wronskian a b 1) *
        recG a b y * P y) (Ioi x) := by
      refine hdom.mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
      have hy0 : 0 ≤ y := by linarith
      have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
      have hG : ‖recG a b y‖ ≤ CY * (1 + y) * gaussWeight a y := by
        rw [← recY_mul_gaussWeight a b y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (gaussWeight_pos a y)]
        exact mul_le_mul_of_nonneg_right (hYbd y hyh).1 hgw0
      rw [norm_mul, norm_mul, norm_neg]
      have hPb := hPbd y hy0
      calc pR * ‖recG a b y‖ * ‖P y‖
          ≤ pR * (CY * (1 + y) * gaussWeight a y) * (CP * (1 + y) ^ kP) := by gcongr
        _ = pR * CY * CP * ((1 + y) ^ (1 + kP) * gaussWeight a y) := by
            rw [pow_add, pow_one]; ring
    exact h1.congr_fun (fun y hy => by rw [physGamma_of_ge a z (le_of_lt hy), ← hbdef])
      measurableSet_Ioi

set_option maxHeartbeats 2000000 in
/-- **Action of `physGamma` on Hermite functions**: for `x ≥ 1/2`, `a ≥ 1200`, `‖z‖ ≤ a / 32`,
`W ≠ 0`, `z + 2an ≠ 0`,
`∫_0^∞ physGamma a z x y * h_n(y) dy = (z + 2an)⁻¹ h_n(x)`. -/
theorem physGamma_hermite {z : ℂ} (ha12 : 1200 ≤ a) (hzs : ‖z‖ ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x)
    (n : ℕ) (hzn : z + 2 * (a : ℂ) * (n : ℂ) ≠ 0) :
    ∫ y in Ioi (0 : ℝ), physGamma a z x y * (hermFun a n y : ℂ) =
      (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ) := by
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have h2ab : 2 * (a : ℂ) * b = z := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [hbdef]; field_simp
  have hb_le : ‖b‖ ≤ 1 / 64 := by
    rw [hbdef, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound ha12 hb_le
  obtain ⟨Ch, hCh, kh, hhbd⟩ := hermFun_poly_bound ha n
  obtain ⟨Cd, hCd, kd, hdbd⟩ := hermDeriv_poly_bound ha n
  have hC0 : ∀ y, HasDerivAt (fun t => (hermFun a n t : ℂ)) (hermDeriv a n y : ℂ) y := fun y =>
    (hasDerivAt_hermFun ha.le n y).ofReal_comp
  have hC1 : ∀ y, HasDerivAt (fun t => (hermDeriv a n t : ℂ)) (hermDeriv2 a n y : ℂ) y := fun y =>
    (hasDerivAt_hermDeriv ha.le n y).ofReal_comp
  have hOU : ∀ y : ℝ, (hermDeriv2 a n y : ℂ) - ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) =
      -(2 * (a : ℂ) * (n : ℂ)) * (hermFun a n y : ℂ) := fun y => by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hermFun_ou ha.le n y)
    push_cast at h ⊢; exact h
  have hch_cont : Continuous (fun y : ℝ => (hermFun a n y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermFun a n)
  obtain ⟨hIL_int, hIR_int⟩ := integrableOn_physGamma_mul_poly ha12 hzs hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  -- Part 1: integral on `Ioc 0 x` via FTC
  set fL : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (evenH1 a b y * (hermFun a n y : ℂ) - evenH a b y * (hermDeriv a n y : ℂ)) with hfLdef
  have hfLd : ∀ y : ℝ, HasDerivAt fL
      ((z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) y := by
    intro y
    have h1 := ((evenH1_hasDerivAt a b y).mul (hC0 y)).sub ((evenH_hasDerivAt a b y).mul (hC1 y))
    have h := (hasDerivAt_gaussWeight a y).mul h1
    refine h.congr_deriv ?_
    have hoH := evenH_ode a b y
    have hH2 : evenH2 a b y = ((a * y : ℝ) : ℂ) * evenH1 a b y + z * evenH a b y := by
      rw [h2ab] at hoH; linear_combination hoH
    have hh2 : (hermDeriv2 a n y : ℂ) = ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by
      linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hH2, hh2]; push_cast; ring
  have hfL0 : fL 0 = 0 := by simp [hfLdef, evenH1_zero, hermDeriv_at_zero]
  have hintL_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have he1 : Continuous (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) := by
      have : (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) =
          serSol 1 a 0 (2 * (a : ℂ) * b - a) := funext (evenH_mul_gaussWeight a b)
      rw [this]
      exact continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    exact (continuous_const.mul he1).mul (Complex.continuous_ofReal.comp (continuous_hermFun a n))
  have hFTCL : ∫ y in Ioc (0 : ℝ) x,
      (z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ) =
      fL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hfLd y)
      (hintL_cont.intervalIntegrable 0 x)
    rw [hfL0, sub_zero] at h; exact h
  have hIL_eq : ∫ y in Ioc (0 : ℝ) x, physGamma a z x y * (hermFun a n y : ℂ) =
      -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * fL x := by
    have hcongr : ∀ y ∈ Ioc (0 : ℝ) x, physGamma a z x y * (hermFun a n y : ℂ) =
        -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
          ((z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) *
            (hermFun a n y : ℂ)) := by
      intro y hy
      rw [physGamma_of_le a z hy.2, ← hbdef, ← evenH_mul_gaussWeight a b y]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, hFTCL]
  -- Part 2: integral on `Ioi x` via half-line FTC
  set fR : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (recY1 a b y * (hermFun a n y : ℂ) - recY a b y * (hermDeriv a n y : ℂ)) with hfRdef
  have hfRd : ∀ y : ℝ, HasDerivAt fR
      ((z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) y := by
    intro y
    have h1 := ((recY1_hasDerivAt a b y).mul (hC0 y)).sub ((recY_hasDerivAt a b y).mul (hC1 y))
    have h := (hasDerivAt_gaussWeight a y).mul h1
    refine h.congr_deriv ?_
    have hoY := recY_ode a b y
    have hY2 : recY2 a b y = ((a * y : ℝ) : ℂ) * recY1 a b y + z * recY a b y := by
      rw [h2ab] at hoY; linear_combination hoY
    have hh2 : (hermDeriv2 a n y : ℂ) = ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by
      linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hY2, hh2]; push_cast; ring
  have hfR_cont : Continuous fR :=
    continuous_iff_continuousAt.mpr fun y => (hfRd y).continuousAt
  have hfR'_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have hr : Continuous (recY a b) :=
      continuous_iff_continuousAt.mpr fun y => (recY_hasDerivAt a b y).continuousAt
    exact (continuous_const.mul (hr.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (by fun_prop))))).mul
      (Complex.continuous_ofReal.comp (continuous_hermFun a n))
  have hfR'_int : IntegrableOn (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ))
      (Ioi x) := by
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (1 + kh)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (‖z + 2 * (a : ℂ) * (n : ℂ)‖ * CY * Ch)
    refine hdom.mono' hfR'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
    have hY := (hYbd y hyh).1
    have hh := hhbd y hy0
    calc ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * (‖recY a b y‖ * gaussWeight a y) * |hermFun a n y|
        ≤ ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * ((CY * (1 + y)) * gaussWeight a y) *
            (Ch * (1 + y) ^ kh) := by gcongr
      _ = ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * CY * Ch * ((1 + y) ^ (1 + kh) * gaussWeight a y) := by
          rw [pow_add, pow_one]; ring
  have hfR_int : IntegrableOn fR (Ioi x) := by
    set km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (1 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (CY * (Ch + Cd))
    refine hdom.mono' hfR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    simp only [hfRdef]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
    have h1 := (hYbd y hyh).1
    have h2 := (hYbd y hyh).2
    have h3 : |hermFun a n y| ≤ Ch * (1 + y) ^ km :=
      (hhbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_left _ _)) hCh.le)
    have h4 : |hermDeriv a n y| ≤ Cd * (1 + y) ^ km :=
      (hdbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_right _ _)) hCd.le)
    have hsub : ‖recY1 a b y * (hermFun a n y : ℂ) - recY a b y * (hermDeriv a n y : ℂ)‖ ≤
        CY * (Ch + Cd) * (1 + y) ^ (1 + km) := by
      calc _ ≤ ‖recY1 a b y * (hermFun a n y : ℂ)‖ + ‖recY a b y * (hermDeriv a n y : ℂ)‖ :=
            norm_sub_le _ _
        _ = ‖recY1 a b y‖ * |hermFun a n y| + ‖recY a b y‖ * |hermDeriv a n y| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (CY * (1 + y)) * (Ch * (1 + y) ^ km) + (CY * (1 + y)) * (Cd * (1 + y) ^ km) := by
            gcongr
        _ = CY * (Ch + Cd) * (1 + y) ^ (1 + km) := by rw [pow_add, pow_one]; ring
    calc gaussWeight a y * ‖recY1 a b y * (hermFun a n y : ℂ) -
            recY a b y * (hermDeriv a n y : ℂ)‖
        ≤ gaussWeight a y * (CY * (Ch + Cd) * (1 + y) ^ (1 + km)) :=
          mul_le_mul_of_nonneg_left hsub (gaussWeight_pos a y).le
      _ = CY * (Ch + Cd) * ((1 + y) ^ (1 + km) * gaussWeight a y) := by ring
  have hfR_lim : Tendsto fR atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ => hfRd y) hfR'_int hfR_int
  have hFTCR : ∫ y in Ioi x,
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ) =
      -fR x := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hfR_cont.continuousWithinAt
      (fun y _ => hfRd y) hfR'_int hfR_lim
    simpa using h
  have hIR_eq : ∫ y in Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
      (evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * fR x := by
    have hcongr : ∀ y ∈ Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
        -(evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
          ((z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) *
            (hermFun a n y : ℂ)) := by
      intro y hy
      rw [physGamma_of_ge a z (le_of_lt hy), ← hbdef, ← recY_mul_gaussWeight a b y]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hFTCR]
    ring
  -- Part 3: combine `Ioc 0 x` and `Ioi x`
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIL_int hIR_int,
    hIL_eq, hIR_eq]
  have hW_x : (gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x) =
      wronskian a b 1 := by
    rw [← wronskian_const a b x]; rfl
  simp only [hfLdef, hfRdef]
  have e : -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (evenH1 a b x * (hermFun a n x : ℂ) -
          evenH a b x * (hermDeriv a n x : ℂ))) +
      evenH a b x / wronskian a b 1 * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (recY1 a b x * (hermFun a n x : ℂ) -
          recY a b x * (hermDeriv a n x : ℂ))) =
      ((gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x)) /
        wronskian a b 1 * ((z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ)) := by ring
  rw [e, hW_x, div_self hW, one_mul]

set_option maxHeartbeats 2000000 in
/-- **Action of `frameKernel` on Hermite functions**:
`ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha n)) x = ν h_n(x) + ∫_0^∞ 𝓕_z(x, y) h_n(y) dy`. -/
theorem frameKernel_hermite {ν μ : ℝ} {z : ℂ} (ha12 : 1200 ≤ a)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x) (n : ℕ) :
    ouRep (by linarith : 0 < a) (frameB (by linarith : 0 < a) hz hz0 ν μ
        (hermiteBasis (by linarith : 0 < a) n)) x =
      (ν : ℂ) * (hermFun a n x : ℂ) +
        ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a n y : ℂ) := by
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hb_le : ‖b‖ ≤ 1 / 64 := by
    rw [hbdef, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound ha12 hb_le
  obtain ⟨Ch, hCh, kh, hhbd⟩ := hermFun_poly_bound ha n
  obtain ⟨Cd, hCd, kd, hdbd⟩ := hermDeriv_poly_bound ha n
  have hzn : ∀ m : ℕ, z + 2 * (a : ℂ) * (m : ℂ) ≠ 0 := by
    intro m hm
    rcases m with _ | m
    · simp only [Nat.cast_zero, mul_zero, add_zero] at hm; exact hz0 hm
    · have h1 := den_ge_small ha hzs2 (Nat.succ_le_succ (Nat.zero_le m))
      rw [hm, norm_zero] at h1
      have : 0 < a * ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
  have hch_cont : Continuous (fun y : ℝ => (hermFun a n y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermFun a n)
  have hcd_cont : Continuous (fun y : ℝ => (((y * hermDeriv a n y : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp (continuous_id.mul (continuous_hermDeriv a n))
  obtain ⟨hPG_L, hPG_R⟩ := integrableOn_physGamma_mul_poly ha12 hzs hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  obtain ⟨hPGy_L, hPGy_R⟩ := integrableOn_physGamma_mul_poly ha12 hzs hx hcd_cont
    (CP := Cd) (kP := 1 + kd) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, pow_add, pow_one]
      have h1 := hdbd y hy
      have hy1 : y ≤ 1 + y := by linarith
      calc y * |hermDeriv a n y| ≤ (1 + y) * (Cd * (1 + y) ^ kd) := by gcongr
        _ = Cd * ((1 + y) * (1 + y) ^ kd) := by ring
  -- Left piece on `[0, x]`
  set gL : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermFun a n y : ℂ)) with hgLdef
  set gL' : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
          (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) * (hermFun a n y : ℂ) +
        (y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermDeriv a n y : ℂ)) with hgL'def
  have hgLd : ∀ y : ℝ, HasDerivAt gL (gL' y) y := by
    intro y
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hS := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hS).mul hh).const_mul _).congr_deriv ?_
    simp only [hgL'def, Pi.mul_apply]; ring
  have hgL'_cont : Continuous gL' := by
    have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hS1 : Continuous (serSol1 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    have h1 : Continuous (fun y : ℝ => (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) :=
      Complex.continuous_ofReal.mul hS1
    have h2 : Continuous (fun y : ℝ => serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
        (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) := hS.add h1
    have h3 : Continuous (fun y : ℝ => (y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y) :=
      Complex.continuous_ofReal.mul hS
    rw [hgL'def]
    exact ((h2.mul hch_cont).add (h3.mul hd_c)).const_mul _
  have hFTCL : ∫ y in Ioc (0 : ℝ) x, gL' y = gL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgLd y)
      (hgL'_cont.intervalIntegrable 0 x)
    have h0 : gL 0 = 0 := by simp [hgLdef]
    rw [h0, sub_zero] at h; exact h
  -- Right piece on `Ioi x`
  set gR : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((y : ℂ) * recG a b y * (hermFun a n y : ℂ)) with hgRdef
  set gR' : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
        (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)) with hgR'def
  have hgRd : ∀ y : ℝ, HasDerivAt gR (gR' y) y := by
    intro y
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hR := recG_hasDerivAt a b y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hR).mul hh).const_mul _).congr_deriv ?_
    simp only [hgR'def, Pi.mul_apply]; ring
  have hgR_cont : Continuous gR :=
    continuous_iff_continuousAt.mpr fun y => (hgRd y).continuousAt
  have hgR'_cont : Continuous gR' := by
    have hR : Continuous (recG a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
    have hR1 : Continuous (recG1 a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG1_hasDerivAt a b y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    have h1 : Continuous (fun y : ℝ => (y : ℂ) * recG1 a b y) :=
      Complex.continuous_ofReal.mul hR1
    have h2 : Continuous (fun y : ℝ => recG a b y + (y : ℂ) * recG1 a b y) := hR.add h1
    have h3 : Continuous (fun y : ℝ => (y : ℂ) * recG a b y) :=
      Complex.continuous_ofReal.mul hR
    rw [hgR'def]
    exact ((h2.mul hch_cont).add (h3.mul hd_c)).const_mul _
  have hrecG_bd : ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recG a b y‖ ≤ CY * (1 + y) * gaussWeight a y ∧
      ‖recG1 a b y‖ ≤ (1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y := by
    intro y hy
    have h0 : 0 ≤ y := by linarith
    have hG : recG a b y = recY a b y * (gaussWeight a y : ℂ) := (recY_mul_gaussWeight a b y).symm
    have hG1 : recG1 a b y = (recY1 a b y - ((a * y : ℝ) : ℂ) * recY a b y) * (gaussWeight a y : ℂ) := by
      have hd1 := recG_hasDerivAt a b y
      have hd2 := (recY_hasDerivAt a b y).mul (hasDerivAt_gaussWeight a y)
      have heq : recG a b = fun t => recY a b t * (gaussWeight a t : ℂ) :=
        funext fun t => (recY_mul_gaussWeight a b t).symm
      rw [heq] at hd1
      rw [hd1.unique hd2]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
      exact mul_le_mul_of_nonneg_right (hYbd y hy).1 (gaussWeight_pos a y).le
    · rw [hG1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
      have hsub : ‖recY1 a b y - ((a * y : ℝ) : ℂ) * recY a b y‖ ≤ (1 + a) * CY * (1 + y) ^ 2 := by
        calc _ ≤ ‖recY1 a b y‖ + ‖((a * y : ℝ) : ℂ) * recY a b y‖ := norm_sub_le _ _
          _ = ‖recY1 a b y‖ + a * y * ‖recY a b y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ CY * (1 + y) + a * y * (CY * (1 + y)) := by
              have := (hYbd y hy).1; have := (hYbd y hy).2; gcongr
          _ ≤ CY * (1 + y) ^ 2 + a * (1 + y) * (CY * (1 + y)) := by
              have h1y : 1 + y ≤ (1 + y) ^ 2 := by nlinarith
              have hy1 : y ≤ 1 + y := by linarith
              have : 0 ≤ CY * (1 + y) := by positivity
              nlinarith
          _ = (1 + a) * CY * (1 + y) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hsub (gaussWeight_pos a y).le
  set pR : ℝ := ‖evenH a b x / wronskian a b 1‖
  have hgR_int : IntegrableOn gR (Ioi x) := by
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (2 + kh)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * CY * Ch)
    refine hdom.mono' hgR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    simp only [hgRdef]
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy0]
    have h1 := (hrecG_bd y hyh).1
    have h2 := hhbd y hy0
    have hy1 : y ≤ 1 + y := by linarith
    calc pR * (y * ‖recG a b y‖ * |hermFun a n y|)
        ≤ pR * ((1 + y) * (CY * (1 + y) * gaussWeight a y) * (Ch * (1 + y) ^ kh)) := by gcongr
      _ = pR * CY * Ch * ((1 + y) ^ (2 + kh) * gaussWeight a y) := by rw [pow_add, sq]; ring
  have hgR'_int : IntegrableOn gR' (Ioi x) := by
    set km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (3 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * ((2 + a) * CY * Ch + CY * Cd))
    refine hdom.mono' hgR'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    simp only [hgR'def]
    rw [norm_mul, norm_neg]
    have hG := (hrecG_bd y hyh).1
    have hG1 := (hrecG_bd y hyh).2
    have hh : |hermFun a n y| ≤ Ch * (1 + y) ^ km :=
      (hhbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_left _ _)) hCh.le)
    have hd : |hermDeriv a n y| ≤ Cd * (1 + y) ^ km :=
      (hdbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_right _ _)) hCd.le)
    have hbr : ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
        (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖ ≤
        ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by
      have hy1 : y ≤ 1 + y := by linarith
      have ht1 : ‖recG a b y + (y : ℂ) * recG1 a b y‖ ≤
          (2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by
        calc _ ≤ ‖recG a b y‖ + ‖(y : ℂ) * recG1 a b y‖ := norm_add_le _ _
          _ = ‖recG a b y‖ + y * ‖recG1 a b y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
          _ ≤ CY * (1 + y) * gaussWeight a y +
              (1 + y) * ((1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y) := by gcongr
          _ ≤ CY * (1 + y) ^ 3 * gaussWeight a y +
              (1 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by
              have h13 : 1 + y ≤ (1 + y) ^ 3 := by nlinarith
              have hpos : 0 ≤ CY * gaussWeight a y := by positivity
              have : CY * (1 + y) * gaussWeight a y ≤ CY * (1 + y) ^ 3 * gaussWeight a y := by
                nlinarith
              linarith [show (1 + y) * ((1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y) =
                (1 + a) * CY * (1 + y) ^ 3 * gaussWeight a y by ring]
          _ = (2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by ring
      have ht2 : ‖(y : ℂ) * recG a b y‖ ≤ CY * (1 + y) ^ 3 * gaussWeight a y := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
        have h12 : (1 + y) ^ 2 ≤ (1 + y) ^ 3 := by nlinarith
        calc y * ‖recG a b y‖ ≤ (1 + y) * (CY * (1 + y) * gaussWeight a y) := by gcongr
          _ = CY * (1 + y) ^ 2 * gaussWeight a y := by ring
          _ ≤ CY * (1 + y) ^ 3 * gaussWeight a y := by gcongr
      calc _ ≤ ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ)‖ +
            ‖(y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖ := norm_add_le _ _
        _ = ‖recG a b y + (y : ℂ) * recG1 a b y‖ * |hermFun a n y| +
            ‖(y : ℂ) * recG a b y‖ * |hermDeriv a n y| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ((2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y) * (Ch * (1 + y) ^ km) +
            (CY * (1 + y) ^ 3 * gaussWeight a y) * (Cd * (1 + y) ^ km) := by gcongr
        _ = ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by
            rw [pow_add]; ring
    calc pR * ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
          (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖
        ≤ pR * (((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y)) :=
          mul_le_mul_of_nonneg_left hbr (norm_nonneg _)
      _ = pR * ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by ring
  have hgR_lim : Tendsto gR atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ => hgRd y) hgR'_int hgR_int
  have hFTCR : ∫ y in Ioi x, gR' y = -gR x := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hgR_cont.continuousWithinAt
      (fun y _ => hgRd y) hgR'_int hgR_lim
    simpa using h
  have hgL_eq_gR : gL x = gR x := by
    simp only [hgLdef, hgRdef]
    rw [← evenH_mul_gaussWeight a b x, ← recY_mul_gaussWeight a b x]; ring
  have hae_L : (fun y => deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ))
      =ᵐ[volume.restrict (Ioc 0 x)]
      (fun y => gL' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy => ?_)
    dsimp only
    rw [(hasDerivAt_mul_physGamma_of_lt a z hy.2).deriv, physGamma_of_le a z hy.2.le]
    simp only [hgL'def, hbdef]; push_cast; ring
  have hIBP_L : ∫ y in Ioc (0 : ℝ) x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      gL x - ∫ y in Ioc (0 : ℝ) x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    rw [integral_congr_ae hae_L, integral_sub (hgL'_cont.integrableOn_Ioc (μ := volume)) hPGy_L,
      hFTCL]
  have hIBP_R : ∫ y in Ioi x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      -gR x - ∫ y in Ioi x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    have hcongr : ∀ y ∈ Ioi x, deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y *
        (hermFun a n y : ℂ) =
        gR' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
      intro y hy
      rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
      simp only [hgR'def, hbdef]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hgR'_int hPGy_R, hFTCR]
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  have hPG_int : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a n y : ℂ)) (Ioi 0) := by
    rw [hunion]; exact hPG_L.union hPG_R
  have hD_int_L : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioc 0 x) :=
    ((hgL'_cont.integrableOn_Ioc (μ := volume)).sub hPGy_L).congr hae_L.symm
  have hD_int_R : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioi x) := by
    have h1 : IntegrableOn (fun y => gR' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)))
        (Ioi x) := hgR'_int.sub hPGy_R
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
    simp only [hgR'def, hbdef]; push_cast; ring
  have hD_int : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioi 0) := by
    rw [hunion]; exact hD_int_L.union hD_int_R
  have hIBP : ∫ y in Ioi (0 : ℝ),
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      -(∫ y in Ioi (0 : ℝ), physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hD_int_L hD_int_R,
      hIBP_L, hIBP_R, hgL_eq_gR,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hPGy_L hPGy_R]
    ring
  have hFK : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a n y : ℂ) =
      ((1 - (ν : ℂ)) * z - (μ : ℂ)) *
          (∫ y in Ioi (0 : ℝ), physGamma a z x y * (hermFun a n y : ℂ)) +
        (1 - (ν : ℂ)) * (a : ℂ) *
          (∫ y in Ioi (0 : ℝ), physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    have hsplit : (fun y : ℝ => frameKernel a ν μ z x y * (hermFun a n y : ℂ)) =
        fun y => (((1 - (ν : ℂ)) * z - (μ : ℂ)) * (physGamma a z x y * (hermFun a n y : ℂ))) -
          ((1 - (ν : ℂ)) * (a : ℂ) *
            (deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ))) := by
      funext y; unfold frameKernel; ring
    rw [hsplit, integral_sub (hPG_int.const_mul _) (hD_int.const_mul _),
      integral_const_mul, integral_const_mul, hIBP]
    ring
  have hB_eval : ∀ m : ℕ, frameB ha hz hz0 ν μ (hermiteBasis ha m) =
      (1 - (μ : ℂ) * resCoeff a z m) • hermiteBasis ha m +
        (match m with
        | 0 => 0
        | k + 1 => ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z k) • hermiteBasis ha k) := by
    intro m
    apply (hermiteBasis ha).repr.injective; apply lp.ext; funext j
    rw [repr_frameB, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rcases m with _ | k
    · simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, add_zero, (hermiteBasis ha).repr_self,
        lp.single_apply, Pi.single_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    · simp only [map_smul, (hermiteBasis ha).repr_self, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.single_apply, Pi.single_apply]
      by_cases h1 : j = k + 1
      · subst h1
        simp
      · by_cases h2 : j = k
        · subst h2; simp
        · simp [h1, h2]
  change ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha n)) x = _
  rw [hFK, physGamma_hermite ha12 hzs hW hx n (hzn n)]
  rcases n with _ | k
  · have hzero : (fun y : ℝ => physGamma a z x y * (((y * hermDeriv a 0 y : ℝ) : ℂ))) =
        fun _ => 0 := by funext y; simp [hermDeriv_zero]
    rw [hzero, integral_zero, mul_zero, add_zero, hB_eval 0, add_zero,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
        (mem_formDomain_of_ouDomain ha
          ⟨_, (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha 0)⟩) hx0.le,
      ouRep_hermiteBasis ha 0 hx0.le]
    have hr0 : resCoeff a z 0 = z⁻¹ := by simp [resCoeff]
    rw [hr0]; simp only [Nat.cast_zero, mul_zero, add_zero]
    field_simp; ring
  · have hdil : (fun y : ℝ => physGamma a z x y * (((y * hermDeriv a (k + 1) y : ℝ) : ℂ))) =
        fun y => ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) * (physGamma a z x y * (hermFun a (k + 1) y : ℂ)) +
          ((Real.sqrt ((2 * (k : ℝ) + 2) * (2 * k + 1)) : ℝ) : ℂ) *
            (physGamma a z x y * (hermFun a k y : ℂ)) := by
      funext y; rw [hermFun_dilation ha k y]; push_cast; ring
    obtain ⟨Ck, hCk, kk, hkbd⟩ := hermFun_poly_bound ha k
    have hchk_cont : Continuous (fun y : ℝ => (hermFun a k y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermFun a k)
    obtain ⟨hPGk_L, hPGk_R⟩ := integrableOn_physGamma_mul_poly ha12 hzs hx hchk_cont
      (CP := Ck) (kP := kk) fun y hy => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hkbd y hy
    have hPG_k : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a k y : ℂ)) (Ioi 0) := by
      rw [hunion]; exact hPGk_L.union hPGk_R
    rw [hdil, integral_add (hPG_int.const_mul _) (hPG_k.const_mul _), integral_const_mul,
      integral_const_mul, physGamma_hermite ha12 hzs hW hx (k + 1) (hzn (k + 1)),
      physGamma_hermite ha12 hzs hW hx k (hzn k)]
    have hm1 := mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem
      (1 - (μ : ℂ) * resCoeff a z (k + 1)) (hermiteBasis_mem_ouDomain ha (k + 1))⟩
    have hm2 := mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem
      ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z k) (hermiteBasis_mem_ouDomain ha k)⟩
    have hm12 := add_mem_formDomain ha hm1 hm2
    rw [hB_eval (k + 1), ouRep_add_of_mem ha hm1 hm2 hm12 hx0.le,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha (k + 1)⟩)
        hm1 hx0.le,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha k⟩)
        hm2 hx0.le,
      ouRep_hermiteBasis ha (k + 1) hx0.le, ouRep_hermiteBasis ha k hx0.le]
    have hr1 : resCoeff a z (k + 1) = (z + 2 * (a : ℂ) * ((k + 1 : ℕ) : ℂ))⁻¹ := by
      simp [resCoeff]
    have hds : dilShift a z k = ((Real.sqrt ((2 * (k : ℝ) + 2) * (2 * k + 1)) : ℝ) : ℂ) *
        (z + 2 * (a : ℂ) * (k : ℂ))⁻¹ := by
      simp [dilShift, resCoeff]
    rw [hr1, hds]
    have hnz1 := hzn (k + 1)
    have hnz0 := hzn k
    push_cast at hnz1 hnz0 ⊢
    field_simp; ring

/-- The frame kernel divided by `ouW` lies in `L²(ouMeasure a)` under the three-region bound,
so `Y ↦ ∫_0^∞ 𝓕_z(x, y) Y(y) dy` is represented by an inner product in `𝓗`. -/
lemma frameKernel_inner_rep {ν μ C x : ℝ} {z : ℂ} (ha : 0 < a)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ 4)
    (h2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C)
    (h3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) :
    ∃ k : 𝓗, ∀ u : 𝓗, u ∈ formDomain ha →
      ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * ouRep ha u y = inner ℂ k u := by
  have hKmeas : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y)
      (volume.restrict (Ioi 0)) := by
    have hpg : Continuous (fun y : ℝ => physGamma a z x y) := by
      unfold physGamma; dsimp only
      have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
      have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
      exact (((hH.comp (continuous_const.min continuous_id)).mul
        (hY.comp (continuous_const.max continuous_id))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
    exact ((continuous_const.mul hpg).measurable.sub
      (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable
  set kf : ℝ → ℂ := fun y => conj (frameKernel a ν μ z x y) * (((ouW a y)⁻¹ : ℝ) : ℂ) with hkfdef
  have hinv_cont : Continuous (fun y : ℝ => (((ouW a y)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne')
  have hkf_vol_meas : AEStronglyMeasurable kf (volume.restrict (Ioi 0)) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hKmeas).mul hinv_cont.aestronglyMeasurable
  have hkf_meas : AEStronglyMeasurable kf (ouMeasure a) :=
    hkf_vol_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hkf_norm_sq : IntegrableOn (fun y : ℝ => ouW a y * ‖kf y‖ ^ 2) (Ioi 0) := by
    have hx0 : (0 : ℝ) ≤ x := by linarith [hx.1]
    have hmeas_sq : AEStronglyMeasurable (fun y : ℝ => ouW a y * ‖kf y‖ ^ 2)
        (volume.restrict (Ioi 0)) :=
      (continuous_ouW a).aestronglyMeasurable.mul (hkf_vol_meas.norm.pow 2)
    have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · set B : ℝ := (max (C * a ^ 4) C) ^ 2 * Real.exp (a * x ^ 2 / 2)
      have hconst : IntegrableOn (fun _ : ℝ => B) (Ioc 0 x) :=
        (continuousOn_const (c := B)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine hconst.mono' (hmeas_sq.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hwpos : 0 < ouW a y := ouW_pos a y
      rw [Real.norm_of_nonneg (mul_nonneg hwpos.le (sq_nonneg _))]
      have hkeq : ouW a y * ‖kf y‖ ^ 2 = ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
        simp only [hkfdef, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hwpos]
        field_simp
      rw [hkeq]
      have hKbd : ‖frameKernel a ν μ z x y‖ ≤ max (C * a ^ 4) C := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact (h1 y hy.1.le hy1).trans (le_max_left _ _)
        · exact (h2 y hy1.le hy.2).trans (le_max_right _ _)
      have hinv : (ouW a y)⁻¹ ≤ Real.exp (a * x ^ 2 / 2) := by
        unfold ouW; rw [← Real.exp_neg, neg_neg]
        apply Real.exp_le_exp.mpr
        have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
        nlinarith
      rw [div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKbd 2) hinv (inv_nonneg.mpr hwpos.le)
        (sq_nonneg _)
    · have hdom := ((integrableOn_poly_mul_gaussWeight ha 6).mono_set
        (Ioi_subset_Ioi hx0)).const_mul ((C * a) ^ 2 * Real.exp (a * x ^ 2))
      refine hdom.mono' (hmeas_sq.mono_set (Ioi_subset_Ioi hx0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hwpos : 0 < ouW a y := ouW_pos a y
      rw [Real.norm_of_nonneg (mul_nonneg hwpos.le (sq_nonneg _))]
      have hkeq : ouW a y * ‖kf y‖ ^ 2 = ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
        simp only [hkfdef, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hwpos]
        field_simp
      rw [hkeq]
      have hK3 := h3 y (le_of_lt hy)
      have hsq : ‖frameKernel a ν μ z x y‖ ^ 2 ≤
          (C * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
        calc ‖frameKernel a ν μ z x y‖ ^ 2
            ≤ (C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hK3 2
          _ = (C * a) ^ 2 * (1 + y) ^ 6 * (Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2) := by ring
          _ = (C * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
              rw [show Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2 =
                Real.exp (-(a * (y ^ 2 - x ^ 2))) by rw [sq, ← Real.exp_add]; congr 1; ring]
      have hexp : Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y =
          Real.exp (a * x ^ 2) * gaussWeight a y := by
        unfold ouW gaussWeight
        rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y
          ≤ (C * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y :=
            div_le_div_of_nonneg_right hsq hwpos.le
        _ = (C * a) ^ 2 * (1 + y) ^ 6 * (Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y) := by ring
        _ = (C * a) ^ 2 * Real.exp (a * x ^ 2) * ((1 + y) ^ 6 * gaussWeight a y) := by
            rw [hexp]; ring
  have hmem : MemLp kf 2 (ouMeasure a) := by
    rw [memLp_two_iff_integrable_sq_norm hkf_meas]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    refine hkf_norm_sq.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm]
  refine ⟨hmem.toLp kf, fun u hu => ?_⟩
  rw [MeasureTheory.L2.inner_def, integral_ouMeasure]
  have hae_ou : ∀ᵐ y ∂(ouMeasure a),
      (hmem.toLp kf : ℝ → ℂ) y = kf y ∧ (u : ℝ → ℂ) y = ouRep ha u y :=
    hmem.coeFn_toLp.and (ouRep_spec ha hu).2.1
  have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hae_ou
  have hae_vol : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (ouW a y : ℝ) • (inner ℂ ((hmem.toLp kf : ℝ → ℂ) y) ((u : ℝ → ℂ) y)) =
        frameKernel a ν μ z x y * ouRep ha u y := by
    filter_upwards [hwd] with y hy
    obtain ⟨hk1, hu1⟩ := hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne'
    rw [hk1, hu1, RCLike.inner_apply', Complex.real_smul]
    simp only [hkfdef, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hwC : (ouW a y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a y).ne'
    push_cast
    field_simp
  exact (integral_congr_ae hae_vol).symm

/-- Tail of Hermite truncations tends to `0` in `𝓗` and in `formNormSq`. -/
lemma hTrunc_sub_tendsto (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    Tendsto (fun N => ‖u - hTrunc ha u N‖) atTop (𝓝 0) ∧
    Tendsto (fun N => formNormSq ha (u - hTrunc ha u N)) atTop (𝓝 0) := by
  have hrepr_sub : ∀ N n, ((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n =
      if n < N then 0 else ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
    intro N n
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_hTrunc]
    simp only [Finset.mem_range]
    split_ifs <;> simp
  have htail_norm_sq : ∀ N, ‖u - hTrunc ha u N‖ ^ 2 =
      (∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) -
        ∑ n ∈ Finset.range N, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
    intro N
    rw [norm_sq_eq_tsum_repr ha]
    have hsplit := (summable_repr_sq ha u).sum_add_tsum_nat_add N
    have hEq : (∑' n : ℕ, ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2) =
        ∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) (n + N)‖ ^ 2 := by
      have hN := (summable_repr_sq ha (u - hTrunc ha u N)).sum_add_tsum_nat_add N
      have h0 : ∑ n ∈ Finset.range N,
          ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hrepr_sub N n, ite_eq_left_iff.mpr fun h => (h (Finset.mem_range.mp hn)).elim,
          norm_zero, zero_pow two_ne_zero]
      rw [h0, zero_add] at hN
      rw [← hN]; congr 1; funext n
      rw [hrepr_sub N (n + N), ite_eq_right_iff.mpr (by omega)]
    rw [hEq]; linarith
  have h1_sq : Tendsto (fun N => ‖u - hTrunc ha u N‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [htail_norm_sq]
    have hlim : Tendsto (fun N =>
        (∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) -
          ∑ n ∈ Finset.range N, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)
        atTop (𝓝 ((∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) -
          ∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)) :=
      tendsto_const_nhds.sub (summable_repr_sq ha u).hasSum.tendsto_sum_nat
    rwa [sub_self] at hlim
  have h1 : Tendsto (fun N => ‖u - hTrunc ha u N‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1_sq
    rw [Real.sqrt_zero] at this
    exact this.congr fun N => Real.sqrt_sq (norm_nonneg _)
  have htail_form : ∀ N, formNormSq ha (u - hTrunc ha u N) =
      formNormSq ha u -
        ∑ n ∈ Finset.range N, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
    intro N
    unfold formNormSq
    have hsplit := hu.sum_add_tsum_nat_add N
    have hsub_mem : u - hTrunc ha u N ∈ formDomain ha := by
      show Summable _
      refine hu.of_nonneg_of_le (fun n => by have := ha.le; positivity) (fun n => ?_)
      rw [hrepr_sub N n]
      split_ifs
      · simp; positivity
      · exact le_rfl
    have hEq : (∑' n : ℕ, 2 * a * (n : ℝ) *
          ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2) =
        ∑' n : ℕ, 2 * a * ((n + N : ℕ) : ℝ) *
          ‖((hermiteBasis ha).repr u : ℕ → ℂ) (n + N)‖ ^ 2 := by
      have hN := hsub_mem.sum_add_tsum_nat_add N
      have h0 : ∑ n ∈ Finset.range N, 2 * a * (n : ℝ) *
          ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hrepr_sub N n, ite_eq_left_iff.mpr fun h => (h (Finset.mem_range.mp hn)).elim,
          norm_zero, zero_pow two_ne_zero, mul_zero]
      rw [h0, zero_add] at hN
      rw [← hN]; congr 1; funext n
      rw [hrepr_sub N (n + N), ite_eq_right_iff.mpr (by omega)]
    rw [hEq]; linarith
  have h2 : Tendsto (fun N => formNormSq ha (u - hTrunc ha u N)) atTop (𝓝 0) := by
    simp_rw [htail_form]
    have hlim : Tendsto (fun N =>
        formNormSq ha u -
          ∑ n ∈ Finset.range N, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)
        atTop (𝓝 (formNormSq ha u - formNormSq ha u)) :=
      tendsto_const_nhds.sub hu.hasSum.tendsto_sum_nat
    rwa [sub_self] at hlim
  exact ⟨h1, h2⟩

set_option maxHeartbeats 2000000 in
/-- **Free-frame kernel identity on `Γ_ρ`** (`burnlowv4:frame`):
for `a ≥ 1200`, `‖z‖ = ρa` (`0 < ρ ≤ 1/32`), `ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `x ∈ [3/4, 5/4]`,
and ANY `Y ∈ formDomain ha`,
`(B_z Y)(x) = ν Y(x) + ∫_0^∞ 𝓕_z(x, y) Y(y) dy`. -/
theorem frameB_identity {ν μ ρ C x : ℝ} {z : ℂ} (ha12 : 1200 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzr : ‖z‖ = ρ * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ 4)
    (h2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C)
    (h3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Y : 𝓗} (hY : Y ∈ formDomain (by linarith : 0 < a)) :
    ouRep (by linarith : 0 < a) (frameB (by linarith : 0 < a) hz hz0 ν μ Y) x =
      (ν : ℂ) * ouRep (by linarith : 0 < a) Y x +
        ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * ouRep (by linarith : 0 < a) Y y := by
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hμa : μ ≤ a := by linarith
  have hzs : ‖z‖ ≤ a / 32 := by rw [hzr]; nlinarith
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith
  have hxh : 1 / 2 ≤ x := by linarith [hx.1]
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨k, hk⟩ := frameKernel_inner_rep ha hx h1 h2 h3
  rw [hk Y hY]
  have htrunc_id : ∀ N : ℕ,
      ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x =
        (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N) := by
    intro N
    induction N with
    | zero =>
      have h0 : hTrunc ha Y 0 = 0 := by simp [hTrunc]
      rw [h0, map_zero, inner_zero_right, add_zero]
      have hrep0 : ouRep ha (0 : 𝓗) x = 0 := by
        have h := ouRep_smul_of_mem ha (0 : ℂ)
          (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
          (by rw [zero_smul]; exact mem_formDomain_of_ouDomain ha ⟨0, (ouDomain ha).zero_mem⟩) hx0
        rw [zero_smul, zero_mul] at h; exact h
      rw [hrep0, mul_zero]
    | succ N ih =>
      set c := ((hermiteBasis ha).repr Y : ℕ → ℂ) N
      have hstep : hTrunc ha Y (N + 1) = hTrunc ha Y N + c • hermiteBasis ha N := by
        unfold hTrunc; rw [Finset.sum_range_succ]
      have hmN := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩
      have hmc := mem_formDomain_of_ouDomain ha
        ⟨_, (ouDomain ha).smul_mem c (hermiteBasis_mem_ouDomain ha N)⟩
      have hm1 := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y (N + 1)⟩
      have hBmN := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hmN).1
      have hBmc := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hmc).1
      have hBm1 := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hm1).1
      have hBn := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)).1
      have hB_step : frameB ha hz hz0 ν μ (hTrunc ha Y (N + 1)) =
          frameB ha hz hz0 ν μ (hTrunc ha Y N) + c • frameB ha hz hz0 ν μ (hermiteBasis ha N) := by
        rw [hstep, map_add, map_smul]
      rw [hB_step, ouRep_add_of_mem ha hBmN (by rw [← map_smul]; exact hBmc)
        (by rw [← hB_step]; exact hBm1) hx0,
        ouRep_smul_of_mem ha c hBn (by rw [← map_smul]; exact hBmc) hx0,
        hstep, ouRep_add_of_mem ha hmN hmc (by rw [← hstep]; exact hm1) hx0,
        ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)
          hmc hx0,
        inner_add_right, inner_smul_right, ih,
        frameKernel_hermite ha12 hz hz0 hzs hW hxh N,
        ouRep_hermiteBasis ha N hx0]
      have hkN := hk (hermiteBasis ha N)
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)
      have hcongr : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a N y : ℂ) =
          inner ℂ k (hermiteBasis ha N) := by
        rw [← hkN]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [ouRep_hermiteBasis ha N hy.le]
      rw [hcongr]; ring
  obtain ⟨ht_norm, ht_form⟩ := hTrunc_sub_tendsto ha hY
  have hlim_H : Tendsto (fun N => hTrunc ha Y N) atTop (𝓝 Y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht_norm.congr fun N => norm_sub_rev _ _
  have hlim_rhs : Tendsto (fun N => (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N))
      atTop (𝓝 ((ν : ℂ) * ouRep ha Y x + inner ℂ k Y)) := by
    have h1_rep : Tendsto (fun N => ouRep ha (hTrunc ha Y N) x) atTop (𝓝 (ouRep ha Y x)) := by
      simp_rw [ouRep_hTrunc ha Y _ hx0]
      exact tendsto_partial_sum ha hY hx0
    have h2_in : Tendsto (fun N => inner ℂ k (hTrunc ha Y N)) atTop (𝓝 (inner ℂ k Y)) :=
      ((innerSL ℂ k).continuous.tendsto Y).comp hlim_H
    exact (h1_rep.const_mul (ν : ℂ)).add h2_in
  have hlim_lhs : Tendsto (fun N => ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x)
      atTop (𝓝 (ouRep ha (frameB ha hz hz0 ν μ Y) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hB_mem := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hY).1
    have hsub_bd : ∀ N : ℕ, ‖ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x -
        ouRep ha (frameB ha hz hz0 ν μ Y) x‖ ≤
        2 * Real.sqrt 2 * ((4 + 2 / ρ) * ‖Y - hTrunc ha Y N‖ +
          4 * Real.sqrt (formNormSq ha (Y - hTrunc ha Y N))) * Real.exp (a * (x + 1) ^ 2 / 4) := by
      intro N
      set rN := Y - hTrunc ha Y N
      have hrN_mem : rN ∈ formDomain ha := by
        show Summable _
        refine hY.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_hTrunc]
        split_ifs
        · simp; positivity
        · simp
      obtain ⟨hBr_mem, hBr_form⟩ := frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hrN_mem
      have hBmN := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2
        (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)).1
      have hadd : frameB ha hz hz0 ν μ Y = frameB ha hz hz0 ν μ (hTrunc ha Y N) +
          frameB ha hz hz0 ν μ rN := by
        rw [← map_add]; congr 1; simp [rN]
      have hdiff : ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x -
          ouRep ha (frameB ha hz hz0 ν μ Y) x = -ouRep ha (frameB ha hz hz0 ν μ rN) x := by
        rw [hadd, ouRep_add_of_mem ha hBmN hBr_mem (by rw [← hadd]; exact hB_mem) hx0]
        ring
      rw [hdiff, norm_neg]
      have hn1 := norm_ouRep_le ha hBr_mem hx0
      have hn2 := norm_frameB_le ha1 hν1 hν2 hμ0 hμ1 hρ0 (by linarith) hz hz0 hzr rN
      have hn3 : Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ rN)) ≤
          4 * Real.sqrt (formNormSq ha rN) := by
        calc Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ rN))
            ≤ Real.sqrt (16 * formNormSq ha rN) := Real.sqrt_le_sqrt hBr_form
          _ = Real.sqrt 16 * Real.sqrt (formNormSq ha rN) := Real.sqrt_mul (by norm_num) _
          _ = 4 * Real.sqrt (formNormSq ha rN) := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc ‖ouRep ha (frameB ha hz hz0 ν μ rN) x‖
          ≤ 2 * Real.sqrt 2 * (‖frameB ha hz hz0 ν μ rN‖ +
              Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ rN))) *
              Real.exp (a * (x + 1) ^ 2 / 4) := hn1
        _ ≤ 2 * Real.sqrt 2 * ((4 + 2 / ρ) * ‖rN‖ + 4 * Real.sqrt (formNormSq ha rN)) *
              Real.exp (a * (x + 1) ^ 2 / 4) := by gcongr
    have hzero : Tendsto (fun N => 2 * Real.sqrt 2 * ((4 + 2 / ρ) * ‖Y - hTrunc ha Y N‖ +
        4 * Real.sqrt (formNormSq ha (Y - hTrunc ha Y N))) * Real.exp (a * (x + 1) ^ 2 / 4))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun N => Real.sqrt (formNormSq ha (Y - hTrunc ha Y N))) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp ht_form
        rw [Real.sqrt_zero] at h
        exact h
      have hcomb := (((ht_norm.const_mul (4 + 2 / ρ)).add (hsq.const_mul 4)).const_mul
        (2 * Real.sqrt 2)).mul_const (Real.exp (a * (x + 1) ^ 2 / 4))
      simpa using hcomb
    exact squeeze_zero (fun _ => norm_nonneg _) hsub_bd hzero
  have hlim_lhs' : Tendsto (fun N => (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N))
      atTop (𝓝 (ouRep ha (frameB ha hz hz0 ν μ Y) x)) :=
    hlim_lhs.congr htrunc_id
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

end FrameBIdentity

/-! ### Section 3: Hot frame row (`burnlowv4:hotrow`) -/

section HotFrameRow

open KummerFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Explicit universal constant for `burnlow_hotrow` (coming from `(1+t)^8 e^{-t/2} ≤ C8 e^{-t/4}`). -/
noncomputable def hotRowConst : ℝ :=
  9 + 3 ^ 8 * (4 * ((2 : ℝ) ^ 8 * (1 + ((8 : ℕ).factorial : ℝ) / (1 / 4 : ℝ) ^ 8)))

lemma hotRowConst_pos : 0 < hotRowConst := by
  unfold hotRowConst; positivity

set_option maxHeartbeats 2000000 in
/-- **Hot frame row L² bound (`burnlowv4:hotrow`)**:
for `a ≥ 1`, `x ∈ [3/4, 5/4]`, `x_h ∈ [1/2, 5/4]`, and `exp(a x² / 2) ≤ B_x`:
`∫_{x_h}^∞ (1 + y)² |𝓕_z(x, y)|² / m(y) dy ≤ hotRowConst * C² * a² * B_x`. -/
theorem burnlow_hotrow {ν μ C x xh Bx : ℝ} {z : ℂ} (ha1 : 1 ≤ a) (hC : 0 < C)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hxh : xh ∈ Icc (1 / 2 : ℝ) (5 / 4))
    (hBx : Real.exp (a * x ^ 2 / 2) ≤ Bx)
    (h2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C)
    (h3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) :
    IntegrableOn (fun y : ℝ => (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioi xh) ∧
    ∫ y in Ioi xh, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤
      hotRowConst * C ^ 2 * a ^ 2 * Bx := by
  set C8 : ℝ := (2 : ℝ) ^ 8 * (1 + ((8 : ℕ).factorial : ℝ) / (1 / 4 : ℝ) ^ 8) with hC8def
  have hC8pos : 0 < C8 := by rw [hC8def]; positivity
  have hbd8 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 8 * Real.exp (-(1 / 4 * t)) ≤ C8 := by
    intro t ht
    have hct : 0 ≤ 1 / 4 * t := by positivity
    have hpow := Real.pow_div_factorial_le_exp (1 / 4 * t) hct 8
    have ht_exp : t ^ 8 * Real.exp (-(1 / 4 * t)) ≤ ((8 : ℕ).factorial : ℝ) / (1 / 4 : ℝ) ^ 8 := by
      have hmul : (1 / 4 * t) ^ 8 ≤ Real.exp (1 / 4 * t) * ((8 : ℕ).factorial : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hpow
      rw [mul_pow] at hmul
      have h1 : t ^ 8 ≤ ((8 : ℕ).factorial : ℝ) / (1 / 4 : ℝ) ^ 8 * Real.exp (1 / 4 * t) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 4 * t))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
      exact h2
    have hsum : (1 + t) ^ 8 ≤ (2 : ℝ) ^ 8 * (1 + t ^ 8) := by
      rcases le_total t 1 with ht1 | h1t
      · calc (1 + t) ^ 8 ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
          _ ≤ (2 : ℝ) ^ 8 * (1 + t ^ 8) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht 8])
      · calc (1 + t) ^ 8 ≤ (2 * t) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
          _ = (2 : ℝ) ^ 8 * t ^ 8 := mul_pow 2 t 8
          _ ≤ (2 : ℝ) ^ 8 * (1 + t ^ 8) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have he1 : Real.exp (-(1 / 4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc (1 + t) ^ 8 * Real.exp (-(1 / 4 * t))
        ≤ (2 : ℝ) ^ 8 * (1 + t ^ 8) * Real.exp (-(1 / 4 * t)) :=
          mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
      _ = (2 : ℝ) ^ 8 * (Real.exp (-(1 / 4 * t)) + t ^ 8 * Real.exp (-(1 / 4 * t))) := by ring
      _ ≤ C8 := by rw [hC8def]; gcongr
  have ha : 0 < a := by linarith
  have hBx0 : 0 < Bx := lt_of_lt_of_le (Real.exp_pos _) hBx
  set mx := max x xh with hmxdef
  have hxh_mx : xh ≤ mx := le_max_right x xh
  have hx_mx : x ≤ mx := le_max_left x xh
  have hKmeas : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y)
      (volume.restrict (Ioi xh)) := by
    have hpg : Continuous (fun y : ℝ => physGamma a z x y) := by
      unfold physGamma; dsimp only
      have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
      have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
      exact (((hH.comp (continuous_const.min continuous_id)).mul
        (hY.comp (continuous_const.max continuous_id))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
    exact ((continuous_const.mul hpg).measurable.sub
      (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable
      (fun y : ℝ => (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y)
      (volume.restrict (Ioi xh)) := by
    have hinv_c : Continuous (fun y : ℝ => (ouW a y)⁻¹) :=
      (continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne'
    have hpoly_c : Continuous (fun y : ℝ => (1 + y) ^ 2) := by fun_prop
    have hm := (hpoly_c.aestronglyMeasurable.mul (hKmeas.norm.pow 2)).mul hinv_c.aestronglyMeasurable
    exact hm.congr (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
  -- Region A: `Ioc xh mx`
  have hA_pt : ∀ y ∈ Ioc xh mx,
      (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤ 9 * C ^ 2 * Bx := by
    intro y hy
    have hy_le : y ≤ x := by
      rcases lt_or_ge xh x with h | h
      · rw [hmxdef, max_eq_left h.le] at hy; exact hy.2
      · rw [hmxdef, max_eq_right h] at hy; linarith [hy.1, hy.2]
    have hwpos : 0 < ouW a y := ouW_pos a y
    have hK2 := h2 y (by linarith [hxh.1, hy.1]) hy_le
    have h1y : (1 + y) ^ 2 ≤ 9 := by nlinarith [hx.2, hxh.1, hy.1]
    have hinv : (ouW a y)⁻¹ ≤ Bx := by
      unfold ouW; rw [← Real.exp_neg, neg_neg]
      refine (Real.exp_le_exp.mpr ?_).trans hBx
      have : y ^ 2 ≤ x ^ 2 := by nlinarith [hxh.1, hy.1]
      nlinarith
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul h1y (pow_le_pow_left₀ (norm_nonneg _) hK2 2)
      (sq_nonneg _) (by norm_num)) hinv (inv_nonneg.mpr hwpos.le) (by positivity)
  have hconstA : IntegrableOn (fun _ : ℝ => 9 * C ^ 2 * Bx) (Ioc xh mx) :=
    (continuousOn_const (c := 9 * C ^ 2 * Bx)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hA_int : IntegrableOn
      (fun y : ℝ => (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioc xh mx) := by
    refine hconstA.mono' (hf_meas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ouW_pos a y).le)]
    exact hA_pt y hy
  have hA_bd : ∫ y in Ioc xh mx, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤
      9 * C ^ 2 * a ^ 2 * Bx := by
    have hmono := setIntegral_mono_on hA_int hconstA measurableSet_Ioc hA_pt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxh_mx] at hmono
    have hlen : mx - xh ≤ 1 := by
      have : mx ≤ 5 / 4 := max_le hx.2 hxh.2
      linarith [hxh.1]
    have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    calc ∫ y in Ioc xh mx, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y
        ≤ (mx - xh) * (9 * C ^ 2 * Bx) := hmono
      _ ≤ 1 * (9 * C ^ 2 * Bx) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 9 * C ^ 2 * Bx * 1 := by ring
      _ ≤ 9 * C ^ 2 * Bx * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
      _ = 9 * C ^ 2 * a ^ 2 * Bx := by ring
  -- Region B: `Ioi mx` dominated directly by `(3^8 C^2 a^2 Bx C8 exp(x/4)) * exp(-(1/4) y)`
  set KB : ℝ := 3 ^ 8 * C ^ 2 * a ^ 2 * Bx * C8 * Real.exp (x / 4) with hKBdef
  have hdomB_x : IntegrableOn (fun y : ℝ => KB * Real.exp (-(1 / 4 : ℝ) * y)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) x).const_mul KB
  have hB_pt : ∀ y ∈ Ioi mx, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤
      KB * Real.exp (-(1 / 4 : ℝ) * y) := by
    intro y hy
    have hxy : x ≤ y := hx_mx.trans (le_of_lt hy)
    have ht0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hwpos : 0 < ouW a y := ouW_pos a y
    have hK3 := h3 y hxy
    have h1y : 1 + y ≤ 3 * (1 + (y - x)) := by linarith [hx.2]
    have hpow8 : (1 + y) ^ 8 ≤ 3 ^ 8 * (1 + (y - x)) ^ 8 := by
      calc (1 + y) ^ 8 ≤ (3 * (1 + (y - x))) ^ 8 := pow_le_pow_left₀ (by linarith [hx.1]) h1y 8
        _ = 3 ^ 8 * (1 + (y - x)) ^ 8 := mul_pow 3 _ 8
    have hexp_eq : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2 / ouW a y =
        Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
      unfold ouW
      rw [sq, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hdiff : y - x ≤ a * (y ^ 2 - x ^ 2) := by
      have h1 : 1 ≤ y + x := by linarith [hx.1]
      have h2 : y - x ≤ (y - x) * (y + x) := le_mul_of_one_le_right ht0 h1
      have h3 : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
      have h4 : 0 ≤ y ^ 2 - x ^ 2 := by linarith
      nlinarith
    have hexp_le : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ Real.exp (-((y - x) / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit8 : (1 + (y - x)) ^ 8 * Real.exp (-((y - x) / 2)) ≤
        C8 * Real.exp (x / 4) * Real.exp (-(1 / 4 : ℝ) * y) := by
      have he : Real.exp (-((y - x) / 2)) =
          Real.exp (-(1 / 4 * (y - x))) * (Real.exp (x / 4) * Real.exp (-(1 / 4 : ℝ) * y)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he, ← mul_assoc, mul_assoc C8]
      exact mul_le_mul_of_nonneg_right (hbd8 (y - x) ht0)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    calc (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y
        ≤ (1 + y) ^ 2 * (C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) ^ 2 /
            ouW a y := by gcongr
      _ = C ^ 2 * a ^ 2 * (1 + y) ^ 8 * (Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2 / ouW a y) := by
          ring
      _ = C ^ 2 * a ^ 2 * (1 + y) ^ 8 *
            (Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) := by
          rw [hexp_eq]
      _ ≤ C ^ 2 * a ^ 2 * (3 ^ 8 * (1 + (y - x)) ^ 8) * (Bx * Real.exp (-((y - x) / 2))) := by
          gcongr
      _ = 3 ^ 8 * C ^ 2 * a ^ 2 * Bx * ((1 + (y - x)) ^ 8 * Real.exp (-((y - x) / 2))) := by ring
      _ ≤ 3 ^ 8 * C ^ 2 * a ^ 2 * Bx * (C8 * Real.exp (x / 4) * Real.exp (-(1 / 4 : ℝ) * y)) :=
          mul_le_mul_of_nonneg_left hsplit8 (by positivity)
      _ = KB * Real.exp (-(1 / 4 : ℝ) * y) := by rw [hKBdef]; ring
  have hB_int : IntegrableOn
      (fun y : ℝ => (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioi mx) := by
    refine (hdomB_x.mono_set (Ioi_subset_Ioi hx_mx)).mono'
      (hf_meas.mono_set (Ioi_subset_Ioi hxh_mx)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ouW_pos a y).le)]
    exact hB_pt y hy
  have hB_bd : ∫ y in Ioi mx, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤
      3 ^ 8 * (4 * C8) * C ^ 2 * a ^ 2 * Bx := by
    have h1 := setIntegral_mono_on hB_int (hdomB_x.mono_set (Ioi_subset_Ioi hx_mx))
      measurableSet_Ioi hB_pt
    have h2 : ∫ y in Ioi mx, KB * Real.exp (-(1 / 4 : ℝ) * y) ≤
        ∫ y in Ioi x, KB * Real.exp (-(1 / 4 : ℝ) * y) :=
      setIntegral_mono_set hdomB_x (Eventually.of_forall fun y => by positivity)
        (Eventually.of_forall (Ioi_subset_Ioi hx_mx))
    have h3 : ∫ y in Ioi x, KB * Real.exp (-(1 / 4 : ℝ) * y) =
        3 ^ 8 * (4 * C8) * C ^ 2 * a ^ 2 * Bx := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) x, hKBdef]
      have he : Real.exp (x / 4) * Real.exp (-(1 / 4 : ℝ) * x) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hcalc : 3 ^ 8 * C ^ 2 * a ^ 2 * Bx * C8 * Real.exp (x / 4) *
          (-Real.exp (-(1 / 4 : ℝ) * x) / -(1 / 4 : ℝ)) =
          3 ^ 8 * (4 * C8) * C ^ 2 * a ^ 2 * Bx *
            (Real.exp (x / 4) * Real.exp (-(1 / 4 : ℝ) * x)) := by ring
      rw [hcalc, he, mul_one]
    linarith
  have hunion : Ioi xh = Ioc xh mx ∪ Ioi mx := (Ioc_union_Ioi_eq_Ioi hxh_mx).symm
  refine ⟨?_, ?_⟩
  · rw [hunion]; exact hA_int.union hB_int
  · rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hA_int hB_int]
    have htot : hotRowConst * C ^ 2 * a ^ 2 * Bx =
        9 * C ^ 2 * a ^ 2 * Bx + 3 ^ 8 * (4 * C8) * C ^ 2 * a ^ 2 * Bx := by
      unfold hotRowConst; rw [hC8def]; ring
    rw [htot]
    exact add_le_add hA_bd hB_bd

/-- **Hot integral Cauchy–Schwarz bound**: pairing `burnlow_hotrow` with the hot lower bound
`E(y) ≥ P² / (200(1 + y)²)` on `[x_h, ∞)`. -/
theorem hot_integral_bound (Pr : CoupledProfile) {ν μ C Ps x xh Bx Khot : ℝ} {z : ℂ}
    (ha : 0 < a) (hPs : 0 < Ps) (hxh0 : 0 ≤ xh)
    (hrow_int : IntegrableOn
      (fun y : ℝ => (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioi xh))
    (hrow_le : ∫ y in Ioi xh, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y ≤
      Khot * C ^ 2 * a ^ 2 * Bx)
    (hE_lo : ∀ y : ℝ, xh ≤ y → Ps ^ 2 / (200 * (1 + y) ^ 2) ≤ Pr.E y)
    {Y : 𝓗} (hY : Y ∈ formDomain ha) :
    ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y y‖ ≤
      Real.sqrt (200 * Khot * C ^ 2 * a ^ 2 * Bx) / Ps * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ := by
  have hSE_int : IntegrableOn (fun y : ℝ => ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2)) (Ioi 0) := by
    have hmem := Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y)
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    unfold ouMeasure at hint
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
    have hint_on : IntegrableOn
        (fun y : ℝ => ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y : ℝ → ℂ) y‖ ^ 2 *
          (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
    have hint' : IntegrableOn
        (fun y : ℝ => ouW a y * ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
      hint_on.congr_fun
        (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
        measurableSet_Ioi
    have hae_ou : ∀ᵐ y ∂(ouMeasure a),
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y : ℝ → ℂ) y = (Pr.SE.f y : ℂ) * ouRep ha Y y := by
      filter_upwards [Pr.SE.op_ae Y, (ouRep_spec ha hY).2.1] with y h1 h2
      rw [h1, h2]
    have hae_vol : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ouW a y * ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y : ℝ → ℂ) y‖ ^ 2 =
          ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2) := by
      have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hae_ou
      filter_upwards [hwd] with y hy
      have h := hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne'
      rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      show ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha Y y‖ ^ 2) = _
      rw [Real.sq_sqrt (Pr.hE0 y)]
    exact hint'.congr hae_vol
  have hSE_eq : ∫ y in Ioi (0 : ℝ), ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2) =
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ^ 2 := by
    have h := norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hY
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound Y from rfl,
      h, integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [smul_eq_mul]
    show ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2) =
      ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha Y y‖ ^ 2)
    rw [Real.sq_sqrt (Pr.hE0 y)]
  have hY2_int : IntegrableOn (fun y : ℝ => ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2) (Ioi xh) := by
    have hcontY : ContinuousOn (fun y => ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2) (Ioi xh) := by
      refine (((continuous_ouW a).continuousOn.mul
        ((continuous_norm.comp_continuousOn
          ((continuousOn_ouRep ha hY).mono (Ioi_subset_Ici hxh0))).pow 2)).div
        (((continuous_const.add continuous_id).pow 2).continuousOn) ?_)
      intro y hy
      have : 0 ≤ y := hxh0.trans (le_of_lt hy)
      positivity
    refine ((hSE_int.mono_set (Ioi_subset_Ioi hxh0)).const_mul (200 / Ps ^ 2)).mono'
      (hcontY.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := hxh0.trans (le_of_lt hy)
    have h1y : 0 < (1 + y) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (ouW_pos a y).le (sq_nonneg _)) h1y.le)]
    have hlo := hE_lo y (le_of_lt hy)
    have h1 : 1 / (1 + y) ^ 2 ≤ 200 / Ps ^ 2 * Pr.E y := by
      rw [div_le_iff₀ (by positivity)] at hlo
      rw [div_le_iff₀ h1y]
      have hPs2 : 0 < Ps ^ 2 := by positivity
      calc (1 : ℝ) = Ps ^ 2 / Ps ^ 2 := (div_self hPs2.ne').symm
        _ ≤ (Pr.E y * (200 * (1 + y) ^ 2)) / Ps ^ 2 := div_le_div_of_nonneg_right hlo hPs2.le
        _ = 200 / Ps ^ 2 * Pr.E y * (1 + y) ^ 2 := by ring
    calc ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2
        = ouW a y * ‖ouRep ha Y y‖ ^ 2 * (1 / (1 + y) ^ 2) := by ring
      _ ≤ ouW a y * ‖ouRep ha Y y‖ ^ 2 * (200 / Ps ^ 2 * Pr.E y) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
      _ = 200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2)) := by ring
  have hY2_le : ∫ y in Ioi xh, ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2 ≤
      200 / Ps ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ^ 2 := by
    have h1 : ∫ y in Ioi xh, ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2 ≤
        ∫ y in Ioi xh, 200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2)) := by
      refine setIntegral_mono_on hY2_int ((hSE_int.mono_set (Ioi_subset_Ioi hxh0)).const_mul _)
        measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 ≤ y := hxh0.trans (le_of_lt hy)
      have h1y : 0 < (1 + y) ^ 2 := by positivity
      have hlo := hE_lo y (le_of_lt hy)
      rw [div_le_iff₀ (by positivity)] at hlo
      have h1 : 1 / (1 + y) ^ 2 ≤ 200 / Ps ^ 2 * Pr.E y := by
        rw [div_le_iff₀ h1y]
        have hPs2 : 0 < Ps ^ 2 := by positivity
        calc (1 : ℝ) = Ps ^ 2 / Ps ^ 2 := (div_self hPs2.ne').symm
          _ ≤ (Pr.E y * (200 * (1 + y) ^ 2)) / Ps ^ 2 := div_le_div_of_nonneg_right hlo hPs2.le
          _ = 200 / Ps ^ 2 * Pr.E y * (1 + y) ^ 2 := by ring
      calc ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2
          = ouW a y * ‖ouRep ha Y y‖ ^ 2 * (1 / (1 + y) ^ 2) := by ring
        _ ≤ ouW a y * ‖ouRep ha Y y‖ ^ 2 * (200 / Ps ^ 2 * Pr.E y) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
        _ = 200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2)) := by ring
    have h2 : ∫ y in Ioi xh, ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2) ≤
        ∫ y in Ioi (0 : ℝ), ouW a y * (Pr.E y * ‖ouRep ha Y y‖ ^ 2) :=
      setIntegral_mono_set hSE_int
        (Eventually.of_forall fun y => mul_nonneg (ouW_pos a y).le
          (mul_nonneg (Pr.hE0 y) (sq_nonneg _)))
        (Eventually.of_forall (Ioi_subset_Ioi hxh0))
    rw [integral_const_mul] at h1
    rw [← hSE_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  set f : ℝ → ℝ := fun y => (1 + y) * ‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)
  set g : ℝ → ℝ := fun y => Real.sqrt (ouW a y) * ‖ouRep ha Y y‖ / (1 + y)
  have hf_sq : ∀ y ∈ Ioi xh, f y ^ 2 = (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
    intro y _; simp only [f, div_pow, mul_pow, Real.sq_sqrt (ouW_pos a y).le]
  have hg_sq : ∀ y ∈ Ioi xh, g y ^ 2 = ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2 := by
    intro y _; simp only [g, div_pow, mul_pow, Real.sq_sqrt (ouW_pos a y).le]
  have hfg : ∀ y ∈ Ioi xh, ‖frameKernel a ν μ z x y * ouRep ha Y y‖ = f y * g y := by
    intro y hy
    have h1y : 0 < 1 + y := by linarith [hxh0.trans (le_of_lt hy)]
    have hsw : 0 < Real.sqrt (ouW a y) := Real.sqrt_pos.mpr (ouW_pos a y)
    rw [norm_mul]; simp only [f, g]; field_simp
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi xh)) := by
    have hpg : Continuous (fun y : ℝ => physGamma a z x y) := by
      unfold physGamma; dsimp only
      have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
      have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
        continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
      exact (((hH.comp (continuous_const.min continuous_id)).mul
        (hY.comp (continuous_const.max continuous_id))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
    have hKm : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y)
        (volume.restrict (Ioi xh)) :=
      ((continuous_const.mul hpg).measurable.sub
        (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable
    have hinv : Continuous (fun y : ℝ => (Real.sqrt (ouW a y))⁻¹) :=
      (Real.continuous_sqrt.comp (continuous_ouW a)).inv₀ fun y =>
        (Real.sqrt_pos.mpr (ouW_pos a y)).ne'
    have h1y_c : Continuous (fun y : ℝ => 1 + y) := by fun_prop
    have hm := (h1y_c.aestronglyMeasurable.mul hKm.norm).mul hinv.aestronglyMeasurable
    exact hm.congr (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi xh)) := by
    have hYc : ContinuousOn (fun y => ‖ouRep ha Y y‖) (Ioi xh) :=
      continuous_norm.comp_continuousOn ((continuousOn_ouRep ha hY).mono (Ioi_subset_Ici hxh0))
    have hinv : ContinuousOn (fun y : ℝ => (1 + y)⁻¹) (Ioi xh) :=
      ((continuous_const (y := (1 : ℝ))).add continuous_id).continuousOn.inv₀ fun y hy => by
        change 1 + y ≠ 0; linarith [hxh0.trans (le_of_lt hy)]
    have hm : AEStronglyMeasurable
        (fun y : ℝ => Real.sqrt (ouW a y) * ‖ouRep ha Y y‖ * (1 + y)⁻¹)
        (volume.restrict (Ioi xh)) :=
      (((Real.continuous_sqrt.comp (continuous_ouW a)).continuousOn.mul hYc).mul
        hinv).aestronglyMeasurable measurableSet_Ioi
    exact hm.congr (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
  have hf_mem : MemLp f 2 (volume.restrict (Ioi xh)) := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas]
    refine hrow_int.congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [Real.norm_eq_abs, sq_abs, hf_sq y hy]
  have hg_mem : MemLp g 2 (volume.restrict (Ioi xh)) := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    refine hY2_int.congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [Real.norm_eq_abs, sq_abs, hg_sq y hy]
  have hcs : ∫ y in Ioi xh, f y * g y ≤
      Real.sqrt (∫ y in Ioi xh, f y ^ 2) * Real.sqrt (∫ y in Ioi xh, g y ^ 2) := by
    have hinner := real_inner_le_norm (hf_mem.toLp f) (hg_mem.toLp g)
    have hL : inner ℝ (hf_mem.toLp f) (hg_mem.toLp g) = ∫ y in Ioi xh, f y * g y := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with y h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    have hnf : ‖hf_mem.toLp f‖ = Real.sqrt (∫ y in Ioi xh, f y ^ 2) := by
      have hsq : ‖hf_mem.toLp f‖ ^ 2 = ∫ y in Ioi xh, f y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf_mem.coeFn_toLp] with y h1
        rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hng : ‖hg_mem.toLp g‖ = Real.sqrt (∫ y in Ioi xh, g y ^ 2) := by
      have hsq : ‖hg_mem.toLp g‖ ^ 2 = ∫ y in Ioi xh, g y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with y h1
        rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hL, hnf, hng] at hinner
    exact hinner
  have hnorm_le : ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y y‖ ≤
      ∫ y in Ioi xh, f y * g y := by
    calc ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y y‖
        ≤ ∫ y in Ioi xh, ‖frameKernel a ν μ z x y * ouRep ha Y y‖ := norm_integral_le_integral_norm _
      _ = ∫ y in Ioi xh, f y * g y := setIntegral_congr_fun measurableSet_Ioi hfg
  have hf_int_eq : ∫ y in Ioi xh, f y ^ 2 =
      ∫ y in Ioi xh, (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y :=
    setIntegral_congr_fun measurableSet_Ioi hf_sq
  have hg_int_eq : ∫ y in Ioi xh, g y ^ 2 =
      ∫ y in Ioi xh, ouW a y * ‖ouRep ha Y y‖ ^ 2 / (1 + y) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi hg_sq
  have hsqrt_rhs : Real.sqrt (200 / Ps ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ^ 2) =
      Real.sqrt 200 / Ps * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 200 / Ps ^ 2), Real.sqrt_div (by norm_num),
      Real.sqrt_sq hPs.le, Real.sqrt_sq (norm_nonneg _)]
  calc ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y y‖
      ≤ Real.sqrt (∫ y in Ioi xh, f y ^ 2) * Real.sqrt (∫ y in Ioi xh, g y ^ 2) :=
        hnorm_le.trans hcs
    _ ≤ Real.sqrt (Khot * C ^ 2 * a ^ 2 * Bx) *
          Real.sqrt (200 / Ps ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ^ 2) := by
        rw [hf_int_eq, hg_int_eq]
        exact mul_le_mul (Real.sqrt_le_sqrt hrow_le) (Real.sqrt_le_sqrt hY2_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Khot * C ^ 2 * a ^ 2 * Bx) *
          (Real.sqrt 200 / Ps * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖) := by rw [hsqrt_rhs]
    _ = Real.sqrt (200 * Khot * C ^ 2 * a ^ 2 * Bx) / Ps * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ := by
        have h200 : Real.sqrt (200 * Khot * C ^ 2 * a ^ 2 * Bx) =
            Real.sqrt 200 * Real.sqrt (Khot * C ^ 2 * a ^ 2 * Bx) := by
          rw [show 200 * Khot * C ^ 2 * a ^ 2 * Bx = 200 * (Khot * C ^ 2 * a ^ 2 * Bx) by ring,
            Real.sqrt_mul (by norm_num)]
        rw [h200]; ring

end HotFrameRow

/-! ### Section 4: Profile/resolvent transfer helpers and point-level `burnlow_frame_local_at` -/

section BurnLowFrameAt

open KummerFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Two bounded multipliers with the same pointwise function define the same operator on `𝓗`. -/
lemma mult_op_eq_of_eq (M₁ M₂ : Mult) (h : ∀ x, M₁.f x = M₂.f x) :
    (M₁.op : 𝓗 →L[ℂ] 𝓗) = (M₂.op : 𝓗 →L[ℂ] 𝓗) := by
  ext1 g
  apply Lp.ext
  filter_upwards [M₁.op_ae g, M₂.op_ae g] with x h1 h2
  rw [h1, h2, h x]

/-- Two fuel resolvents for coupled profiles with the same `E` and `μ` agree on `nonEig`. -/
lemma fuel_resolvent_eq_of_eq_profile (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ)
    {Φ₁ Φ₂ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (H₁ : IsResolventOn (commonLin ha hν1 hν2 P₁.Vm) (nonEig (commonLin ha hν1 hν2 P₁.Vm)) Φ₁)
    (H₂ : IsResolventOn (commonLin ha hν1 hν2 P₂.Vm) (nonEig (commonLin ha hν1 hν2 P₂.Vm)) Φ₂) :
    commonLin ha hν1 hν2 P₁.Vm = commonLin ha hν1 hν2 P₂.Vm ∧
    ∀ z ∈ nonEig (commonLin ha hν1 hν2 P₁.Vm), Φ₁ z = Φ₂ z := by
  have hVm_op : (P₁.Vm.op : 𝓗 →L[ℂ] 𝓗) = (P₂.Vm.op : 𝓗 →L[ℂ] 𝓗) :=
    mult_op_eq_of_eq P₁.Vm P₂.Vm fun x => by
      show P₁.μ - P₁.E x = P₂.μ - P₂.E x; rw [hE, hμ]
  have hL : commonLin ha hν1 hν2 P₁.Vm = commonLin ha hν1 hν2 P₂.Vm := by
    ext1 u
    show commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound u =
      commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound u
    unfold commonOp
    have h1 : mulOp P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound (u : 𝓗) = (P₁.Vm.op : 𝓗 →L[ℂ] 𝓗) u := rfl
    have h2 : mulOp P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound (u : 𝓗) = (P₂.Vm.op : 𝓗 →L[ℂ] 𝓗) u := rfl
    rw [h1, h2, hVm_op]
  refine ⟨hL, fun z hz => ?_⟩
  have hz2 : z ∈ nonEig (commonLin ha hν1 hν2 P₂.Vm) := by rwa [← hL]
  ext1 g
  have hright := H₂.right z hz2 g
  have hmem := H₂.mem z hz2 g
  have hleft := H₁.left z hz ⟨Φ₂ z g, hmem⟩
  rw [hL] at hleft
  rw [hright] at hleft
  exact hleft

/-- Any resolvent `Γ` of `ouGenLin ha` agrees with `freeResolvent` on `Re z ≥ -a/8`, `z ≠ 0`. -/
lemma freeResolvent_eq_of_isResolventOn (ha : 0 < a) {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    z ∈ nonEig (ouGenLin ha) ∧ Γ z = freeResolvent ha hz hz0 := by
  have hzmem : z ∈ nonEig (ouGenLin ha) := by
    intro u hu
    have h := resolvent_left_inverse ha hz hz0 u
    have h0 : z • (u : 𝓗) - ouGen ha u = 0 := by
      have : ouGen ha u = z • (u : 𝓗) := hu
      rw [this, sub_self]
    rw [h0, map_zero] at h
    exact h.symm
  refine ⟨hzmem, ?_⟩
  ext1 g
  have hleft := HΓ.left z hzmem ⟨freeResolvent ha hz hz0 g, freeResolvent_mem_ouDomain ha hz hz0 g⟩
  have hright := resolvent_right_inverse ha hz hz0 g
  change Γ z (z • freeResolvent ha hz hz0 g - ouGen ha ⟨_, _⟩) = freeResolvent ha hz hz0 g at hleft
  rw [hright] at hleft
  exact hleft

/-- Form-domain energy bound for `Φ z g` on any `g ∈ 𝓗` (from `fuel_energy_le`). -/
lemma fuel_formNormSq_le_of_resolvent (Pr : CoupledProfile) {ν CPhi : ℝ} {z : ℂ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzs : ‖z‖ ≤ a / 32)
    (hΦn : ‖Φ z‖ ≤ CPhi / a) (g : 𝓗) :
    formNormSq ha (Φ z g) ≤ 2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
  set u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩ with hud
  have hres : z • (u : 𝓗) -
      commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g := HΦ.right z hzΦ g
  have hre : (inner ℂ (u : 𝓗)
      (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤
      ‖(u : 𝓗)‖ * ‖g‖ + |z.re| * ‖(u : 𝓗)‖ ^ 2 :=
    re_inner_neg_le_of_resolvent hres
  have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
  have hEint : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) := by
    refine integral_nonneg fun x => ?_
    show 0 ≤ (Pr.μ - (Pr.μ - Pr.E x)) * ‖ouRep ha (u : 𝓗) x‖ ^ 2
    have := Pr.hE0 x
    have : 0 ≤ Pr.μ - (Pr.μ - Pr.E x) := by linarith
    positivity
  have hD0 : 0 ≤ formNormSq ha (u : 𝓗) := by
    unfold formNormSq; exact tsum_nonneg fun n => by have := ha.le; positivity
  have hu_le : ‖(u : 𝓗)‖ ≤ CPhi / a * ‖g‖ :=
    ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
  have hzre : |z.re| ≤ a / 32 := (Complex.abs_re_le_norm z).trans hzs
  have h1ν : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
  have hc : |z.re| + ((1 - ν) * a / 2 + Pr.μ) ≤ a / 32 + a / 4 + 1 := by linarith
  have hstep1 : ν * formNormSq ha (u : 𝓗) ≤
      ‖(u : 𝓗)‖ * ‖g‖ + (a / 32 + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 := by
    have hsq0 : 0 ≤ ‖(u : 𝓗)‖ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right hc hsq0
    linarith
  have hstep2 : ‖(u : 𝓗)‖ * ‖g‖ + (a / 32 + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 ≤
      (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
    have h1 : ‖(u : 𝓗)‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hu_le (norm_nonneg g)
        _ = CPhi / a * ‖g‖ ^ 2 := by ring
    have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a) ^ 2 * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        _ = (CPhi / a) ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
    have hpos : 0 ≤ a / 32 + a / 4 + 1 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hpos
    linarith
  have hhalf : (1 / 2 : ℝ) * formNormSq ha (u : 𝓗) ≤ ν * formNormSq ha (u : 𝓗) :=
    mul_le_mul_of_nonneg_right hν1 hD0
  linarith

/-- Cold/hot split of a multiplier `S` at `X₁`: `S₁` vanishes on `[0, X₁)` and `S₂` is supported
on `[0, X₁)` with norm bound `√ε_S`. -/
noncomputable def multRetained (S : Mult) (X₁ : ℝ) : Mult where
  f := fun y => if 0 ≤ y ∧ y < X₁ then 0 else S.f y
  meas := Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const S.meas
  K := S.K
  K0 := S.K0
  bound := fun y => by
    split_ifs
    · simpa using S.K0
    · exact S.bound y

noncomputable def multDiscarded (S : Mult) (X₁ εS : ℝ)
    (hS : ∀ y ∈ Icc 0 X₁, S.f y ^ 2 ≤ εS) : Mult where
  f := fun y => if 0 ≤ y ∧ y < X₁ then S.f y else 0
  meas := Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) S.meas measurable_const
  K := Real.sqrt εS
  K0 := Real.sqrt_nonneg εS
  bound := fun y => by
    split_ifs with hy
    · have h1 := hS y ⟨hy.1, hy.2.le⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    · simp

lemma mult_split_op (S : Mult) {X₁ εS : ℝ}
    (hS : ∀ y ∈ Icc 0 X₁, S.f y ^ 2 ≤ εS) (h : 𝓗) :
    (S.op : 𝓗 →L[ℂ] 𝓗) h =
      ((multRetained S X₁).op : 𝓗 →L[ℂ] 𝓗) h +
        ((multDiscarded S X₁ εS hS).op : 𝓗 →L[ℂ] 𝓗) h := by
  apply Lp.ext
  filter_upwards [S.op_ae h, (multRetained S X₁).op_ae h,
    (multDiscarded S X₁ εS hS).op_ae h,
    Lp.coeFn_add (((multRetained S X₁).op : 𝓗 →L[ℂ] 𝓗) h)
      (((multDiscarded S X₁ εS hS).op : 𝓗 →L[ℂ] 𝓗) h)] with x h0 h1 h2 ha
  rw [ha, Pi.add_apply, h0, h1, h2]
  simp only [multRetained, multDiscarded]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
/-- **Point-level local frame row bound (`burnlowv4:framelocal`)**: for ANY bounded multiplier
`S : Mult` (instantiated to both `Pr.SE` and `Pr.Sr`), under the cold/strip/hot bounds on `Γ_ρ`,
bounds `‖ouRep ha (frameB ha hz hz0 ν Pr.μ (Φ z (S.op h))) x‖` explicitly in terms of `‖h‖`. -/
theorem burnlow_frame_local_at (Pr : CoupledProfile) (S : Mult)
    {ν μ ρ CK Cker CPhi CEY CEPhi Cloc Ps xc X₁ xh Bx εE εS M₀ x : ℝ} {z : ℂ}
    (ha12 : 1200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ : Pr.μ = μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hPEc : Continuous Pr.E)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzr : ‖z‖ = ρ * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hCker : 0 < Cker)
    (hK1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ 4)
    (hK2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ Cker)
    (hK3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm))
    (hPs : 0 < Ps)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hxc_lo : 1 / 2 ≤ xc) (hxc_lt : xc < X₁) (hX₁_le : X₁ ≤ xh) (hxh : xh ∈ Icc (1 / 2 : ℝ) (5 / 4))
    (hxc1 : xc ≤ 1)
    (hBx : Real.exp (a * x ^ 2 / 2) ≤ Bx)
    (hE_lo : ∀ y : ℝ, xh ≤ y → Ps ^ 2 / (200 * (1 + y) ^ 2) ≤ Pr.E y)
    (hεE0 : 0 ≤ εE) (hεE1 : εE ≤ 1) (hcoldE : ∀ y ∈ Icc 0 X₁, Pr.E y ≤ εE)
    (hcoldS : ∀ y ∈ Icc 0 X₁, S.f y ^ 2 ≤ εS)
    (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a)
    (hCEPhi0 : 0 ≤ CEPhi) (hEΦ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ CEPhi)
    (hEY : ∀ h : 𝓗, ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h))‖ ≤ CEY * ‖h‖)
    (hCloc0 : 0 ≤ Cloc)
    (hloc : ∀ h : 𝓗, (∀ y ∈ Icc xc xh, ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) y‖ ≤ Cloc * ‖h‖) ∧
      ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Cloc * ‖h‖)
    (hM₀0 : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - μ - a) xc ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - μ - a) xc / serSol ν a 0 (z - μ - a) xc‖ ≤ M₀)
    (hCK0 : 0 < CK)
    (hHnz : freeH ν a (z - μ - a) xc ≠ 0)
    (hHrat : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤
      CK * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖)
    (hε_rob : 2 * εE * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2)
    (hε_diff : (2 * (2 * εE * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
        2 * εE * (CK * a ^ 3)) * Real.exp (1 + 2 * (a + (a / 32 + 1) + 1)) ≤ 1)
    (hεS_exp : Real.sqrt εS * Real.exp (2 * a) ≤ 1)
    (h : 𝓗) :
    ‖ouRep (by linarith : 0 < a)
        (frameB (by linarith : 0 < a) hz hz0 ν μ (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤
      (2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) *
          (Cloc + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
          (CEY + CEPhi * Real.sqrt εS)) * ‖h‖ := by
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hμa : μ ≤ a := by linarith
  have hzs : ‖z‖ ≤ a / 32 := by rw [hzr]; nlinarith
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxc0 : 0 ≤ xc := by linarith
  have hxh0 : 0 ≤ xh := by linarith [hxh.1]
  have hBx0 : 0 ≤ Bx := (Real.exp_pos _).le.trans hBx
  -- Split `S = S₁ + S₂`, `Y = Y₁ + Y₂`
  set S₁ := multRetained S X₁ with hS₁def
  set S₂ := multDiscarded S X₁ εS hcoldS with hS₂def
  set Y : 𝓗 := Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h) with hYdef
  set Y₁ : 𝓗 := Φ z ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) with hY₁def
  set Y₂ : 𝓗 := Φ z ((S₂.op : 𝓗 →L[ℂ] 𝓗) h) with hY₂def
  have hY_add : Y = Y₁ + Y₂ := by
    simp only [hYdef, hY₁def, hY₂def, ← map_add]
    congr 1; exact mult_split_op S hcoldS h
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hY₁_mem : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₁, HΦ.mem z hzΦ _⟩
  have hY₂_mem : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₂, HΦ.mem z hzΦ _⟩
  have hBY_mem := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hY_mem).1
  have hBY₁_mem := (frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hY₁_mem).1
  obtain ⟨hBY₂_mem, hBY₂_form⟩ := frameB_form_bound ha hν1 hν2 hμ0 hμa hz hz0 hzs2 hY₂_mem
  have hBY_add : frameB ha hz hz0 ν μ Y = frameB ha hz hz0 ν μ Y₁ + frameB ha hz hz0 ν μ Y₂ := by
    rw [hY_add, map_add]
  -- Bounds on discarded part `Y₂` and `frameB Y₂`
  have hS₂h : ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εS * ‖h‖ :=
    ((S₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right S₂.norm_op_le (norm_nonneg h))
  have hY₂_norm : ‖Y₂‖ ≤ CPhi / a * (Real.sqrt εS * ‖h‖) := by
    calc ‖Y₂‖ ≤ ‖Φ z‖ * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := (Φ z).le_opNorm _
      _ ≤ (CPhi / a) * (Real.sqrt εS * ‖h‖) :=
          mul_le_mul hΦn hS₂h (norm_nonneg _) (by positivity)
  set CD : ℝ := Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)) with hCDdef
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  have hY₂_form : Real.sqrt (formNormSq ha Y₂) ≤ CD * (Real.sqrt εS * ‖h‖) := by
    have hf := fuel_formNormSq_le_of_resolvent Pr ha hν1 hν2
      (by rw [hμ]; exact hμ1) HΦ hzΦ hzs hΦn ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
    calc Real.sqrt (formNormSq ha Y₂)
        ≤ Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) *
            ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2) := Real.sqrt_le_sqrt hf
      _ = CD * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), ← hCDdef]
      _ ≤ CD * (Real.sqrt εS * ‖h‖) := mul_le_mul_of_nonneg_left hS₂h hCD0
  have hexp_le_2a : ∀ y ∈ Icc (0 : ℝ) (5 / 4), Real.exp (a * (y + 1) ^ 2 / 4) ≤ Real.exp (2 * a) := by
    intro y hy
    apply Real.exp_le_exp.mpr
    have : (y + 1) ^ 2 ≤ 8 := by nlinarith [hy.1, hy.2]
    nlinarith
  set CdiscY : ℝ := 2 * Real.sqrt 2 * (CPhi / a + CD) with hCdiscYdef
  have hCdiscY0 : 0 ≤ CdiscY := by rw [hCdiscYdef]; positivity
  have hY₂_pt : ∀ y ∈ Icc (0 : ℝ) (5 / 4), ‖ouRep ha Y₂ y‖ ≤ CdiscY * ‖h‖ := by
    intro y hy
    have h1 := norm_ouRep_le ha hY₂_mem hy.1
    have h2 := hexp_le_2a y hy
    calc ‖ouRep ha Y₂ y‖
        ≤ 2 * Real.sqrt 2 * (‖Y₂‖ + Real.sqrt (formNormSq ha Y₂)) * Real.exp (a * (y + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * (CPhi / a * (Real.sqrt εS * ‖h‖) + CD * (Real.sqrt εS * ‖h‖)) *
            Real.exp (2 * a) := by gcongr
      _ = CdiscY * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by rw [hCdiscYdef]; ring
      _ ≤ CdiscY * 1 * ‖h‖ := by gcongr
      _ = CdiscY * ‖h‖ := by ring
  set CdiscB : ℝ := 2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) + 4 * CD) with hCdiscBdef
  have hBY₂_pt : ‖ouRep ha (frameB ha hz hz0 ν μ Y₂) x‖ ≤ CdiscB * ‖h‖ := by
    have h1 := norm_ouRep_le ha hBY₂_mem hx0
    have h2 := hexp_le_2a x ⟨hx0, hx.2⟩
    have hnB : ‖frameB ha hz hz0 ν μ Y₂‖ ≤ (4 + 2 / ρ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) :=
      (norm_frameB_le ha1 hν1 hν2 hμ0 hμ1 hρ0 (by linarith) hz hz0 hzr Y₂).trans
        (mul_le_mul_of_nonneg_left hY₂_norm (by positivity))
    have hfB : Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂)) ≤ 4 * (CD * (Real.sqrt εS * ‖h‖)) := by
      calc Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂))
          ≤ Real.sqrt (16 * formNormSq ha Y₂) := Real.sqrt_le_sqrt hBY₂_form
        _ = 4 * Real.sqrt (formNormSq ha Y₂) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ 4 * (CD * (Real.sqrt εS * ‖h‖)) := mul_le_mul_of_nonneg_left hY₂_form (by norm_num)
    calc ‖ouRep ha (frameB ha hz hz0 ν μ Y₂) x‖
        ≤ 2 * Real.sqrt 2 * (‖frameB ha hz hz0 ν μ Y₂‖ +
            Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂))) *
            Real.exp (a * (x + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) +
            4 * (CD * (Real.sqrt εS * ‖h‖))) * Real.exp (2 * a) := by gcongr
      _ = CdiscB * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by rw [hCdiscBdef]; ring
      _ ≤ CdiscB * 1 * ‖h‖ := by gcongr
      _ = CdiscB * ‖h‖ := by ring
  -- Local bound on `Y₁ = Y - Y₂` on `[xc, xh]` and at `x`
  have hY₁_eq_sub : ∀ y : ℝ, 0 ≤ y → ouRep ha Y₁ y = ouRep ha Y y - ouRep ha Y₂ y := by
    intro y hy
    have := ouRep_add_of_mem ha hY₁_mem hY₂_mem (by rw [← hY_add]; exact hY_mem) hy
    rw [← hY_add] at this
    linear_combination -this
  have hY₁_strip : ∀ y ∈ Icc xc xh, ‖ouRep ha Y₁ y‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    intro y hy
    have hy0 : 0 ≤ y := hxc0.trans hy.1
    rw [hY₁_eq_sub y hy0]
    calc ‖ouRep ha Y y - ouRep ha Y₂ y‖
        ≤ ‖ouRep ha Y y‖ + ‖ouRep ha Y₂ y‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ :=
          add_le_add ((hloc h).1 y hy) (hY₂_pt y ⟨hy0, hy.2.trans hxh.2⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  have hY₁_at_x : ‖ouRep ha Y₁ x‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [hY₁_eq_sub x hx0]
    calc ‖ouRep ha Y x - ouRep ha Y₂ x‖
        ≤ ‖ouRep ha Y x‖ + ‖ouRep ha Y₂ x‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ := add_le_add (hloc h).2 (hY₂_pt x ⟨hx0, hx.2⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  -- Cold Kummer comparison for `Y₁` on `[0, xc]`
  have hY₁_cold : ∀ y ∈ Icc 0 xc, ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    set u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ _⟩ with hu₁def
    have hu₁_eq : z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u₁ = ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) :=
      HΦ.right z hzΦ _
    have hVm_eq : ∀ y, Pr.Vm.f y = μ - Pr.E y := fun y => by
      show Pr.μ - Pr.E y = μ - Pr.E y; rw [hμ]
    have hVc : Continuous Pr.Vm.f := by
      have : Pr.Vm.f = fun y => μ - Pr.E y := funext hVm_eq
      rw [this]; exact continuous_const.sub hPEc
    set g₁ : ℝ → ℂ := fun y => (S₁.f y : ℂ) * (h : ℝ → ℂ) y with hg₁def
    have hGg₁ : (((S₁.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] g₁ := S₁.op_ae h
    have hg₁0 : ∀ y ∈ Ico 0 X₁, g₁ y = 0 := by
      intro y hy; simp [hg₁def, hS₁def, multRetained, hy.1, hy.2]
    have hL : ‖z - (μ : ℂ)‖ ≤ a / 32 + 1 := by
      calc ‖z - (μ : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
        _ ≤ a / 32 + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
    have hE0_xc : ∀ y ∈ Icc 0 xc, 0 ≤ Pr.E y := fun y _ => Pr.hE0 y
    have hEε_xc : ∀ y ∈ Icc 0 xc, Pr.E y ≤ εE := fun y hy => hcoldE y ⟨hy.1, hy.2.trans hxc_lt.le⟩
    have hlogH : ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖ ≤ M₀ + 2 * a := by
      rw [freeH1_div_freeH hν0 hser]
      have hax : ‖((a * xc / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_le_iff₀ hν0]
        nlinarith
      exact (norm_add_le _ _).trans (add_le_add hev hax)
    set L := a / 32 + 1 with hLdef
    set K := 1 + 2 * (a + L + εE) with hKdef
    set K1 := 1 + 2 * (a + L + 1) with hK1def
    have hKK1 : K ≤ K1 := by rw [hKdef, hK1def]; linarith
    have hA_le : ν⁻¹ * εE * xc * Real.exp (2 * K) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        Real.exp (a * xc ^ 2 / (2 * ν)) ≤
        2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a := by
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      have hexp1 : Real.exp (2 * K) ≤ Real.exp (2 * K1) := Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ (by positivity)]
        have hxc2 : xc ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hνxc : ν⁻¹ * εE * xc ≤ 2 * εE := by
        calc ν⁻¹ * εE * xc ≤ 2 * εE * 1 := by gcongr
          _ = 2 * εE := mul_one _
      gcongr
    have hrob := fuel_cold_robin_loc ha hν1 hν2 hVm_eq hVc hPEc u₁ hu₁_eq hGg₁ hxc0 hxc1 hxc_lt
      hg₁0 hE0_xc hEε_xc hL hHnz (hA_le.trans hε_rob)
    set δD : ℝ := 2 * (2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a) *
        (1 + (M₀ + 2 * a)) with hδDdef
    have hD_le : ‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH1 ν a (z - μ - a) xc‖ ≤ δD * ‖ouRep ha Y₁ xc‖ := by
      have heq : ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc =
          freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc * ouRep ha Y₁ xc := by ring
      rw [heq]
      refine hrob.trans ?_
      rw [hδDdef]
      gcongr
    have hdom := ouRep_domain ha u₁
    have hy₁_ode : ∀ y ∈ Ioc 0 xc, HasDerivAt (ouRepD ha u₁)
        ((ν : ℂ)⁻¹ * (((a * y : ℝ) : ℂ) * ouRepD ha u₁ y + (z - μ + Pr.E y) * ouRep ha Y₁ y)) y := by
      intro y hy
      have hgc : ContinuousOn g₁ (Ico 0 X₁) :=
        (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg₁0 t ht
      have h := fuel_sol_classical_loc ha hν1 hν2 hVm_eq hVc u₁ hu₁_eq hgc hGg₁ hy.1
        (lt_of_le_of_lt hy.2 hxc_lt)
      rw [hg₁0 y ⟨hy.1.le, lt_of_le_of_lt hy.2 hxc_lt⟩, sub_zero] at h
      exact h
    have hS_H : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤ CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖ := by
      intro y hy
      refine (hHrat y hy).trans ?_
      have hexp1 : Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ xc ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have : 0 ≤ a * (xc ^ 2 - y ^ 2) / (2 * ν) := by positivity
        linarith
      calc CK * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖
          ≤ CK * a ^ 3 * 1 * ‖freeH ν a (z - μ - a) xc‖ := by gcongr
        _ = CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖ := by ring
    have hdiff := cold_difference_bound hν1 hν2 ha.le hxc0 hxc1 hL
      (fun y hy => hdom.2.2.1 y hy.1) hy₁_ode
      ((ouRep_spec ha hY₁_mem).1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self)
      hE0_xc hEε_xc
      (fun y _ => freeH_hasDerivAt hν0 a (z - μ - a) y)
      (fun y _ => freeH_cold_form (a := a) hν0 (z - μ) y)
      (continuous_freeH hν0 a (z - μ - a)).continuousOn
      (continuous_freeH1 hν0 a (z - μ - a)).continuousOn hS_H hHnz
    have hHxc_pos : 0 < ‖freeH ν a (z - μ - a) xc‖ := norm_pos_iff.mpr hHnz
    have hY₁_xc : ‖ouRep ha Y₁ xc‖ ≤ (Cloc + CdiscY) * ‖h‖ :=
      hY₁_strip xc ⟨le_rfl, hxc_lt.le.trans hX₁_le⟩
    intro y hy
    have hmain_term : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ ≤
        CK * a ^ 3 * ‖ouRep ha Y₁ xc‖ := by
      rw [norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hHxc_pos]
      have h1 := mul_le_mul_of_nonneg_left (hS_H y hy) (norm_nonneg (ouRep ha Y₁ xc))
      linarith [show ‖ouRep ha Y₁ xc‖ * (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) =
        CK * a ^ 3 * ‖ouRep ha Y₁ xc‖ * ‖freeH ν a (z - μ - a) xc‖ by ring]
    have herr_term : ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH ν a (z - μ - a) y‖ ≤ ‖ouRep ha Y₁ xc‖ := by
      have hd := hdiff y hy
      have hK_ge1 : 1 ≤ K := by
        rw [hKdef]
        have : 0 ≤ 2 * (a + ‖z - (μ : ℂ)‖ + 1) := by positivity
        linarith
      have hcoef : (‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
            freeH1 ν a (z - μ - a) xc‖ +
          2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
            (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) / K) * Real.exp K ≤
          (δD + 2 * εE * (CK * a ^ 3)) * Real.exp K1 * ‖ouRep ha Y₁ xc‖ := by
        have h2nd : 2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
            (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) / K ≤
            2 * εE * (CK * a ^ 3) * ‖ouRep ha Y₁ xc‖ := by
          have hcancel : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
              (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) =
              CK * a ^ 3 * ‖ouRep ha Y₁ xc‖ := by
            rw [norm_div]; field_simp
          rw [mul_assoc (2 * εE), hcancel, ← mul_assoc (2 * εE)]
          exact div_le_self (by positivity) hK_ge1
        have hexpK : Real.exp K ≤ Real.exp K1 := Real.exp_le_exp.mpr hKK1
        calc _ ≤ (δD * ‖ouRep ha Y₁ xc‖ + 2 * εE * (CK * a ^ 3) * ‖ouRep ha Y₁ xc‖) *
              Real.exp K1 := by gcongr
          _ = (δD + 2 * εE * (CK * a ^ 3)) * Real.exp K1 * ‖ouRep ha Y₁ xc‖ := by ring
      have h1 : (δD + 2 * εE * (CK * a ^ 3)) * Real.exp K1 * ‖ouRep ha Y₁ xc‖ ≤
          1 * ‖ouRep ha Y₁ xc‖ :=
        mul_le_mul_of_nonneg_right hε_diff (norm_nonneg _)
      linarith
    have htri : ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ 3 + 1) * ‖ouRep ha Y₁ xc‖ := by
      have h1 := norm_sub_norm_le (ouRep ha Y₁ y)
        (ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
      linarith
    exact htri.trans (mul_le_mul_of_nonneg_left hY₁_xc (by positivity))
  -- Split `frameB_identity` for `Y₁` into `[0, xc]`, `[xc, xh]`, `[xh, ∞)`
  have hId := frameB_identity ha12 hν1 hν2 hμ0 hμ1 hρ0 hρ1 hz hz0 hzr hW hx hK1 hK2 hK3 hY₁_mem
  have hint_all : IntegrableOn (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioi 0) := by
    have hKmeas : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y)
        (volume.restrict (Ioi 0)) := by
      have hpg : Continuous (fun y : ℝ => physGamma a z x y) := by
        unfold physGamma; dsimp only
        have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
          continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
        have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
          continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
        exact (((hH.comp (continuous_const.min continuous_id)).mul
          (hY.comp (continuous_const.max continuous_id))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
      exact ((continuous_const.mul hpg).measurable.sub
        (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable
    have hprod_meas : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha Y₁ y)
        (volume.restrict (Ioi 0)) :=
      hKmeas.mul (((continuousOn_ouRep ha hY₁_mem).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi)
    have hunion1 : Ioi (0 : ℝ) = Ioc 0 xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxh0).symm
    rw [hunion1]
    refine IntegrableOn.union ?_ ?_
    · -- Bounded on `Ioc 0 xh`
      obtain ⟨MY, hMY⟩ := (isCompact_Icc (a := 0) (b := xh)).exists_bound_of_continuousOn
        ((continuousOn_ouRep ha hY₁_mem).mono Icc_subset_Ici_self)
      set B : ℝ := max (Cker * a ^ 4) (12 * Cker * a) * max MY 0
      refine ((continuousOn_const (c := B)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
        (hprod_meas.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul]
      have hKb : ‖frameKernel a ν μ z x y‖ ≤ max (Cker * a ^ 4) (12 * Cker * a) := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact (hK1 y hy.1.le hy1).trans (le_max_left _ _)
        · rcases le_or_gt y x with hyx | hxy
          · exact (hK2 y hy1.le hyx).trans
              ((by nlinarith : Cker ≤ 12 * Cker * a).trans (le_max_right _ _))
          · refine (hK3 y hxy.le).trans ?_
            have h1y : (1 + y) ^ 3 ≤ 12 := by
              have hle : 1 + y ≤ 9 / 4 := by linarith [hy.2, hxh.2]
              have h3 : (1 + y) ^ 3 ≤ (9 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
              linarith [show (9 / 4 : ℝ) ^ 3 = 729 / 64 by norm_num]
            have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
              have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
              linarith
            calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
                ≤ Cker * a * 12 * 1 := by gcongr
              _ = 12 * Cker * a := by ring
              _ ≤ max (Cker * a ^ 4) (12 * Cker * a) := le_max_right _ _
      exact mul_le_mul hKb ((hMY y ⟨hy.1.le, hy.2⟩).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    · -- On `Ioi xh` via Cauchy-Schwarz (`f * g ≤ (f² + g²)/2`)
      obtain ⟨hrow_int, _⟩ := burnlow_hotrow ha1 hCker hx hxh hBx hK2 hK3
      have hSE_int : IntegrableOn (fun y : ℝ => ouW a y * (Pr.E y * ‖ouRep ha Y₁ y‖ ^ 2)) (Ioi 0) := by
        have hmem := Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁)
        have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
        unfold ouMeasure at hint
        rw [integrable_withDensity_iff (measurable_ouDensity a)
          (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
        have hint_on : IntegrableOn
            (fun y : ℝ => ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁ : ℝ → ℂ) y‖ ^ 2 *
              (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
        have hint' : IntegrableOn
            (fun y : ℝ => ouW a y * ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁ : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
          hint_on.congr_fun
            (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
            measurableSet_Ioi
        have hae_ou : ∀ᵐ y ∂(ouMeasure a),
            ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁ : ℝ → ℂ) y = (Pr.SE.f y : ℂ) * ouRep ha Y₁ y := by
          filter_upwards [Pr.SE.op_ae Y₁, (ouRep_spec ha hY₁_mem).2.1] with y h1 h2
          rw [h1, h2]
        have hae_vol : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
            ouW a y * ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁ : ℝ → ℂ) y‖ ^ 2 =
              ouW a y * (Pr.E y * ‖ouRep ha Y₁ y‖ ^ 2) := by
          have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hae_ou
          filter_upwards [hwd] with y hy
          have h := hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne'
          rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          show ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha Y₁ y‖ ^ 2) = _
          rw [Real.sq_sqrt (Pr.hE0 y)]
        exact hint'.congr hae_vol
      have hdom : IntegrableOn (fun y : ℝ =>
          (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y +
            200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y₁ y‖ ^ 2))) (Ioi xh) :=
        hrow_int.add ((hSE_int.mono_set (Ioi_subset_Ioi hxh0)).const_mul (200 / Ps ^ 2))
      refine hdom.mono' (hprod_meas.mono_set (Ioi_subset_Ioi hxh0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := hxh0.trans (le_of_lt hy)
      have h1y : 0 < 1 + y := by linarith
      have hwpos : 0 < ouW a y := ouW_pos a y
      have hsw : 0 < Real.sqrt (ouW a y) := Real.sqrt_pos.mpr hwpos
      set A := (1 + y) * ‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)
      set B := Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖ / (1 + y)
      have hAB : ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ = A * B := by
        rw [norm_mul]; simp only [A, B]; field_simp
      have hAMGM : A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have hA2 : A ^ 2 = (1 + y) ^ 2 * ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
        simp only [A, div_pow, mul_pow, Real.sq_sqrt hwpos.le]
      have hB2 : B ^ 2 ≤ 200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y₁ y‖ ^ 2)) := by
        simp only [B, div_pow, mul_pow, Real.sq_sqrt hwpos.le]
        have hlo := hE_lo y (le_of_lt hy)
        rw [div_le_iff₀ (by positivity)] at hlo
        have h1 : 1 / (1 + y) ^ 2 ≤ 200 / Ps ^ 2 * Pr.E y := by
          rw [div_le_iff₀ (by positivity)]
          have hPs2 : 0 < Ps ^ 2 := by positivity
          calc (1 : ℝ) = Ps ^ 2 / Ps ^ 2 := (div_self hPs2.ne').symm
            _ ≤ (Pr.E y * (200 * (1 + y) ^ 2)) / Ps ^ 2 := div_le_div_of_nonneg_right hlo hPs2.le
            _ = 200 / Ps ^ 2 * Pr.E y * (1 + y) ^ 2 := by ring
        calc ouW a y * ‖ouRep ha Y₁ y‖ ^ 2 / (1 + y) ^ 2
            = ouW a y * ‖ouRep ha Y₁ y‖ ^ 2 * (1 / (1 + y) ^ 2) := by ring
          _ ≤ ouW a y * ‖ouRep ha Y₁ y‖ ^ 2 * (200 / Ps ^ 2 * Pr.E y) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hwpos.le (sq_nonneg _))
          _ = 200 / Ps ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha Y₁ y‖ ^ 2)) := by ring
      linarith
  have hI_split : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * ouRep ha Y₁ y =
      (∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
      (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
      (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y) := by
    have hu1 : Ioi (0 : ℝ) = Ioc 0 xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxh0).symm
    have hu2 : Ioc (0 : ℝ) xh = Ioc 0 xc ∪ Ioc xc xh :=
      (Ioc_union_Ioc_eq_Ioc hxc0 (hxc_lt.le.trans hX₁_le)).symm
    have hi_xh : IntegrableOn (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioc 0 xh) :=
      hint_all.mono_set Ioc_subset_Ioi_self
    have hi_hot : IntegrableOn (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioi xh) :=
      hint_all.mono_set (Ioi_subset_Ioi hxh0)
    have hi_c : IntegrableOn (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioc 0 xc) :=
      hi_xh.mono_set (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hi_m : IntegrableOn (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioc xc xh) :=
      hi_xh.mono_set (Ioc_subset_Ioc_left hxc0)
    have hdisj : Disjoint (Ioc (0 : ℝ) xc) (Ioc xc xh) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_xh hi_hot,
      hu2, setIntegral_union hdisj measurableSet_Ioc hi_c hi_m]
  -- Bound the three integral pieces
  have hI_cold : ‖∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      Cker * a ^ 4 * (CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc 0 xc, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        Cker * a ^ 4 * ((CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖)) := by
      intro y hy
      rw [norm_mul]
      have hK : ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ 4 := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact hK1 y hy.1.le hy1
        · rcases le_or_gt y x with hyx | hxy
          · exact (hK2 y hy1.le hyx).trans
              (le_mul_of_one_le_right hCker.le (one_le_pow₀ ha1))
          · refine (hK3 y hxy.le).trans ?_
            have h1y : (1 + y) ^ 3 ≤ 8 := by
              have hle : 1 + y ≤ 2 := by linarith [hy.2, hxc1]
              have h3 : (1 + y) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hy.1]) hle 3
              linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
            have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
              have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
              linarith
            have ha3 : 8 * a ≤ a ^ 4 := by
              have h8 : (8 : ℝ) ≤ a ^ 3 := by
                calc (8 : ℝ) ≤ a := by linarith
                  _ = a ^ 1 := (pow_one a).symm
                  _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
              calc 8 * a ≤ a ^ 3 * a := mul_le_mul_of_nonneg_right h8 ha.le
                _ = a ^ 4 := by ring
            calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
                ≤ Cker * a * 8 * 1 := by gcongr
              _ = Cker * (8 * a) := by ring
              _ ≤ Cker * a ^ 4 := mul_le_mul_of_nonneg_left ha3 hCker.le
      exact mul_le_mul hK (hY₁_cold y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hi_c := (hint_all.mono_set (Ioc_subset_Ioi_self)).mono_set
      (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hconst : IntegrableOn
        (fun _ : ℝ => Cker * a ^ 4 * ((CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖))) (Ioc 0 xc) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_c.norm hconst measurableSet_Ioc hpt)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0, sub_zero] at h1
    calc _ ≤ xc * (Cker * a ^ 4 * ((CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖))) := h1
      _ ≤ 1 * (Cker * a ^ 4 * ((CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖))) :=
          mul_le_mul_of_nonneg_right hxc1 (by positivity)
      _ = Cker * a ^ 4 * (CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖) := by ring
  have hI_mid : ‖∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc xc xh, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := by
      intro y hy
      rw [norm_mul]
      have hK : ‖frameKernel a ν μ z x y‖ ≤ 12 * Cker * a := by
        rcases le_or_gt y x with hyx | hxy
        · exact (hK2 y (hxc_lo.trans hy.1.le) hyx).trans (by nlinarith)
        · refine (hK3 y hxy.le).trans ?_
          have h1y : (1 + y) ^ 3 ≤ 12 := by
            have hle : 1 + y ≤ 9 / 4 := by linarith [hy.2, hxh.2]
            have h3 : (1 + y) ^ 3 ≤ (9 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hy.1]) hle 3
            linarith [show (9 / 4 : ℝ) ^ 3 = 729 / 64 by norm_num]
          have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
            have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
            linarith
          calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
              ≤ Cker * a * 12 * 1 := by gcongr
            _ = 12 * Cker * a := by ring
      exact mul_le_mul hK (hY₁_strip y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hi_m : IntegrableOn (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioc xc xh) :=
      (hint_all.mono_set Ioc_subset_Ioi_self).mono_set (Ioc_subset_Ioc_left hxc0)
    have hconst : IntegrableOn
        (fun _ : ℝ => 12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) (Ioc xc xh) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_m.norm hconst measurableSet_Ioc hpt)
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (hxc_lt.le.trans hX₁_le)] at h1
    have hlen : xh - xc ≤ 1 := by linarith [hxh.2, hxc_lo]
    calc _ ≤ (xh - xc) * (12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) := h1
      _ ≤ 1 * (12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := one_mul _
  have hI_hot : ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
        ((CEY + CEPhi * Real.sqrt εS) * ‖h‖) := by
    obtain ⟨hrow_int, hrow_le⟩ := burnlow_hotrow ha1 hCker hx hxh hBx hK2 hK3
    have hb := hot_integral_bound Pr ha hPs hxh0 hrow_int hrow_le hE_lo hY₁_mem
    have hSEY₁ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁‖ ≤ (CEY + CEPhi * Real.sqrt εS) * ‖h‖ := by
      have hsub : Y₁ = Y - Y₂ := by rw [hY_add]; abel
      rw [hsub, map_sub]
      have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖ ≤ CEPhi * Real.sqrt εS * ‖h‖ := by
        have hcomp : (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂ =
            ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) ((S₂.op : 𝓗 →L[ℂ] 𝓗) h) := rfl
        rw [hcomp]
        calc ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)‖
            ≤ ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ CEPhi * (Real.sqrt εS * ‖h‖) := mul_le_mul hEΦ hS₂h (norm_nonneg _) hCEPhi0
          _ = CEPhi * Real.sqrt εS * ‖h‖ := by ring
      calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y - (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖
          ≤ ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖ := norm_sub_le _ _
        _ ≤ CEY * ‖h‖ + CEPhi * Real.sqrt εS * ‖h‖ := add_le_add (hEY h) h2
        _ = (CEY + CEPhi * Real.sqrt εS) * ‖h‖ := by ring
    exact hb.trans (mul_le_mul_of_nonneg_left hSEY₁ (by positivity))
  -- Assemble `frameB Y = frameB Y₁ + frameB Y₂`
  have hBY_rep : ouRep ha (frameB ha hz hz0 ν μ Y) x =
      ouRep ha (frameB ha hz hz0 ν μ Y₁) x + ouRep ha (frameB ha hz hz0 ν μ Y₂) x := by
    rw [hBY_add, ouRep_add_of_mem ha hBY₁_mem hBY₂_mem (by rw [← hBY_add]; exact hBY_mem) hx0]
  have hdiag : ‖(ν : ℂ) * ouRep ha Y₁ x‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    calc ν * ‖ouRep ha Y₁ x‖ ≤ 1 * ((Cloc + CdiscY) * ‖h‖) :=
          mul_le_mul hν2 hY₁_at_x (norm_nonneg _) zero_le_one
      _ = (Cloc + CdiscY) * ‖h‖ := one_mul _
  have hBY₁_bd : ‖ouRep ha (frameB ha hz hz0 ν μ Y₁) x‖ ≤
      (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) * ((Cloc + CdiscY) * ‖h‖) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
        ((CEY + CEPhi * Real.sqrt εS) * ‖h‖) := by
    rw [hId, hI_split]
    have h1 := norm_add_le ((ν : ℂ) * ouRep ha Y₁ x)
      (((∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
        (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)) +
        (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y))
    have h2 := norm_add_le
      ((∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
        (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y))
      (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)
    have h3 := norm_add_le
      (∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y)
      (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)
    linarith
  change ‖ouRep ha (frameB ha hz hz0 ν μ Y) x‖ ≤ _
  rw [hBY_rep]
  have htot := (norm_add_le _ _).trans (add_le_add hBY₁_bd hBY₂_pt)
  refine htot.trans (le_of_eq ?_)
  rw [hCdiscBdef, hCdiscYdef, hCDdef]
  ring

end BurnLowFrameAt

/-! ### Section 5: Reaction sampling (`burnlowv4:sample`) and constructed-family Lemma `burnlowv4:frame` -/

section BurnLowFrameFamily

open KummerFrame

variable {K K' : ℝ → ℝ → ℝ}

/-- Reaction sampling (`burnlowv4:sample`) at a point: if `|ouRep (B_z Φ_z √E h)(x)| ≤ C_loc ‖h‖`
on `[x_lo, x_hi]`, `r ≤ 1` outside `[x_lo, x_hi]`, `∫_0^∞ r m = 2 a C₀²`, and
`‖B_z Φ_z √E‖ ≤ C_glob`, then `‖√r B_z Φ_z √E h‖ ≤ √(C_loc² · 2 a C₀² + C_glob²) ‖h‖`. -/
lemma burnlow_sample_at {a ν : ℝ} (Pr : CoupledProfile) (ha : 0 < a) (hν0 : 0 < ν)
    {V : Lp ℂ 2 (ouMeasure a)} (hV : V ∈ formDomain ha) {xlo xhi Cloc Cglob nh : ℝ}
    (hnh : 0 ≤ nh)
    (hV_in : ∀ x ∈ Icc xlo xhi, ‖ouRep ha V x‖ ≤ Cloc * nh)
    (hV_norm : ‖V‖ ≤ Cglob * nh)
    (hr_out : ∀ x : ℝ, 0 < x → x ∉ Icc xlo xhi → (Pr.Sr hν0).f x ^ 2 ≤ 1)
    (hmass_int : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2 * ouW a x) (Ioi 0))
    (hmass_eq : ∫ x in Ioi (0 : ℝ), (Pr.Sr hν0).f x ^ 2 * ouW a x = 2 * a * hermC a 0 ^ 2) :
    ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V‖ ≤
      Real.sqrt (Cloc ^ 2 * (2 * a * hermC a 0 ^ 2) + Cglob ^ 2) * nh := by
  have hSr_sq : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2) := by
    have h := norm_sq_mulOp_ouRep ha (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound hV
    rw [show ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V =
      mulOp (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound V from rfl,
      h, integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [smul_eq_mul]
  have hV_sq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha V x‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha hV, integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [smul_eq_mul]
  have hV_int : IntegrableOn (fun x => ouW a x * ‖ouRep ha V x‖ ^ 2) (Ioi 0) := by
    have hmem := Lp.memLp V
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    unfold ouMeasure at hint
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
    have hint_on : IntegrableOn
        (fun y : ℝ => ‖(V : ℝ → ℂ) y‖ ^ 2 * (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
    have hint' : IntegrableOn (fun y : ℝ => ouW a y * ‖(V : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
      hint_on.congr_fun
        (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
        measurableSet_Ioi
    have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp (ouRep_spec ha hV).2.1
    refine hint'.congr ?_
    filter_upwards [hwd] with y hy
    rw [hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne']
  have hSr_int : IntegrableOn
      (fun x => ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2)) (Ioi 0) := by
    have hmem := Lp.memLp (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V)
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    unfold ouMeasure at hint
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
    have hint_on : IntegrableOn
        (fun y : ℝ => ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V : ℝ → ℂ) y‖ ^ 2 *
          (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
    have hint' : IntegrableOn
        (fun y : ℝ => ouW a y * ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
      hint_on.congr_fun
        (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
        measurableSet_Ioi
    have hae_ou : ∀ᵐ y ∂(ouMeasure a),
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V : ℝ → ℂ) y = ((Pr.Sr hν0).f y : ℂ) * ouRep ha V y := by
      filter_upwards [(Pr.Sr hν0).op_ae V, (ouRep_spec ha hV).2.1] with y h1 h2; rw [h1, h2]
    have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hae_ou
    refine hint'.congr ?_
    filter_upwards [hwd] with y hy
    rw [hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne', norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  -- Pointwise domination on `Ioi 0`: `m r |V|² ≤ (Cloc * nh)² · (r m) + m |V|²`
  have hdom : IntegrableOn
      (fun x => (Cloc * nh) ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) +
        ouW a x * ‖ouRep ha V x‖ ^ 2) (Ioi 0) :=
    (hmass_int.const_mul _).add hV_int
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2) ≤
        (Cloc * nh) ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) + ouW a x * ‖ouRep ha V x‖ ^ 2 := by
    intro x hx
    have hw := (ouW_pos a x).le
    by_cases hin : x ∈ Icc xlo xhi
    · have h1 : ‖ouRep ha V x‖ ^ 2 ≤ (Cloc * nh) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hV_in x hin) 2
      have h2 : ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2) ≤
          (Cloc * nh) ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) := by
        have : 0 ≤ (Pr.Sr hν0).f x ^ 2 * ouW a x := mul_nonneg (sq_nonneg _) hw
        calc ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2)
            = ‖ouRep ha V x‖ ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) := by ring
          _ ≤ (Cloc * nh) ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) :=
              mul_le_mul_of_nonneg_right h1 this
      linarith [mul_nonneg hw (sq_nonneg ‖ouRep ha V x‖)]
    · have h1 : (Pr.Sr hν0).f x ^ 2 ≤ 1 := hr_out x hx hin
      have h2 : ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2) ≤
          ouW a x * ‖ouRep ha V x‖ ^ 2 := by
        calc ouW a x * ((Pr.Sr hν0).f x ^ 2 * ‖ouRep ha V x‖ ^ 2)
            ≤ ouW a x * (1 * ‖ouRep ha V x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hw
          _ = ouW a x * ‖ouRep ha V x‖ ^ 2 := by rw [one_mul]
      have h3 : 0 ≤ (Cloc * nh) ^ 2 * ((Pr.Sr hν0).f x ^ 2 * ouW a x) := by positivity
      linarith
  have hsq_le : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) V‖ ^ 2 ≤
      (Cloc ^ 2 * (2 * a * hermC a 0 ^ 2) + Cglob ^ 2) * nh ^ 2 := by
    rw [hSr_sq]
    have h1 := setIntegral_mono_on hSr_int hdom measurableSet_Ioi hpt
    rw [integral_add (hmass_int.const_mul _) hV_int, integral_const_mul, hmass_eq, hV_sq] at h1
    have hVn : ‖V‖ ^ 2 ≤ (Cglob * nh) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV_norm 2
    calc _ ≤ (Cloc * nh) ^ 2 * (2 * a * hermC a 0 ^ 2) + (Cglob * nh) ^ 2 := by linarith
      _ = (Cloc ^ 2 * (2 * a * hermC a 0 ^ 2) + Cglob ^ 2) * nh ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hnh] at hsqrt
  exact hsqrt

/-- Elementary bound `2 * a * hermC a 0 ^ 2 ≤ 4 * √a` for `a > 0`. -/
lemma two_mul_a_hermC_zero_sq_le {a : ℝ} (ha : 0 < a) :
    2 * a * hermC a 0 ^ 2 ≤ 4 * Real.sqrt a := by
  rw [hermC_zero_sq ha]
  have hval : ∫ x in Ioi (0 : ℝ), ouW a x = Real.sqrt (Real.pi / (2 * a)) := by
    have hg : ∫ x in Ioi (0 : ℝ), Real.exp (-(a / 2) * x ^ 2) =
        Real.sqrt (Real.pi / (a / 2)) / 2 :=
      integral_gaussian_Ioi (a / 2)
    have heq : (fun x : ℝ => ouW a x) = fun x => Real.exp (-(a / 2) * x ^ 2) := by
      funext x; unfold ouW; congr 1; ring
    rw [heq, hg]
    have h1 : Real.sqrt (Real.pi / (a / 2)) / 2 = Real.sqrt (Real.pi / (2 * a)) := by
      rw [show Real.pi / (a / 2) = 4 * (Real.pi / (2 * a)) by field_simp; ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    exact h1
  rw [hval]
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  have hsq : Real.sqrt (Real.pi / (2 * a)) ≤ 2 / Real.sqrt a := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num)]
    have h1 : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> linarith
    have h2 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    calc Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt a)
        ≤ 2 / (1 * Real.sqrt a) := by gcongr
      _ = 2 / Real.sqrt a := by rw [one_mul]
  calc 2 * a * Real.sqrt (Real.pi / (2 * a))
      ≤ 2 * a * (2 / Real.sqrt a) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (a / Real.sqrt a) := by ring
    _ = 4 * Real.sqrt a := by rw [Real.div_sqrt]

/-- Helper arithmetic lemma for `burnlowv4_frame_family`:
`Ps ^ (-40 : ℝ)` suppresses `exp (15 + 10 * a) * poly(a)` when `a ≤ 3 * log Ps` and `log Ps` is
large enough. -/
lemma cold_exp_kill_40 {a Ps A : ℝ} (hPs1 : 1 ≤ Ps)
    (ha3 : a ≤ 3 * Real.log Ps) (hbig : A * Real.exp 15 ≤ Ps ^ (10 : ℝ)) :
    Ps ^ (-(40 : ℝ)) * (A * Real.exp (15 + 10 * a)) ≤ 1 := by
  have hPs0 : 0 < Ps := by linarith
  have hexp : Real.exp (10 * a) ≤ Ps ^ (30 : ℝ) := by
    calc Real.exp (10 * a) ≤ Real.exp (30 * Real.log Ps) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log Ps * 30) := by ring_nf
      _ = Ps ^ (30 : ℝ) := (Real.rpow_def_of_pos hPs0 30).symm
  have hmul : Ps ^ (-(40 : ℝ)) * Ps ^ (30 : ℝ) = (Ps ^ (10 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hPs0, show -(40 : ℝ) + 30 = -(10 : ℝ) by norm_num, Real.rpow_neg hPs0.le]
  calc Ps ^ (-(40 : ℝ)) * (A * Real.exp (15 + 10 * a))
      = Ps ^ (-(40 : ℝ)) * (A * Real.exp 15 * Real.exp (10 * a)) := by rw [Real.exp_add]; ring
    _ ≤ Ps ^ (-(40 : ℝ)) * (Ps ^ (10 : ℝ) * Ps ^ (30 : ℝ)) := by gcongr
    _ = (Ps ^ (-(40 : ℝ)) * Ps ^ (30 : ℝ)) * Ps ^ (10 : ℝ) := by ring
    _ = (Ps ^ (10 : ℝ))⁻¹ * Ps ^ (10 : ℝ) := by rw [hmul]
    _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hPs0 10).ne'

/-- Helper: `x ^ k ≤ C * exp x` for `x ≥ 0` applied to show polynomial growth in `log Ps` is beaten
by `Ps ^ c`. -/
lemma log_pow_le_rpow {P : ℝ} (hP1 : 1 ≤ P) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.log P ^ k ≤ ((k.factorial : ℝ) / c ^ k) * P ^ c := by
  have hP0 : 0 < P := by linarith
  have hL0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have h1 := Real.pow_div_factorial_le_exp (c * Real.log P) (mul_nonneg hc.le hL0) k
  have h2 : Real.exp (c * Real.log P) = P ^ c := by
    rw [Real.rpow_def_of_pos hP0, mul_comm]
  rw [h2, mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Isolated pure-real parameter arithmetic for `burnlowv4_frame_family`:
from `a ≥ 1200`, `a ≤ 3 log Ps`, `log Ps ≥ 32(MW + 5)`, `Ps ≥ 27 A_rob exp 15 + 100`, `Ps ≥ 10¹²`,
derives `hwin_gauss`, `hstrip_in_Icc`, `hε_rob`, `hε_diff`, `hεE_exp`, `hεr_exp`. -/
lemma burnlow_frame_arith {a Ps MW M₀ CK A_rob : ℝ}
    (ha12 : 1200 ≤ a) (hPs_1e12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hMW0 : 0 ≤ MW) (hM₀0 : 0 ≤ M₀) (hCK0 : 0 < CK)
    (hArob : A_rob = 8 * (M₀ + 3) ^ 2 + 4 * CK + 8)
    (hPs_rob : 27 * A_rob * Real.exp 15 + 100 ≤ Ps)
    (hL_ge : 32 * (MW + 5) ≤ Real.log Ps) (ha3 : a ≤ 3 * Real.log Ps) :
    3 * a * ((MW + 1) * Real.log Ps + 2) ≤ Ps ∧
    (∀ η : ℝ, |η| ≤ (MW + 1) * Real.log Ps → xof Ps innerC0 η ∈ Icc (3 / 4 : ℝ) (5 / 4)) ∧
    2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2 ∧
    (2 * (2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
      2 * Ps ^ (-(40 : ℝ)) * (CK * a ^ 3)) * Real.exp (1 + 2 * (a + (a / 32 + 1) + 1)) ≤ 1 ∧
    Real.sqrt (Ps ^ (-(40 : ℝ))) * Real.exp (2 * a) ≤ 1 ∧
    Real.sqrt (Ps ^ (-(38 : ℝ))) * Real.exp (2 * a) ≤ 1 := by
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hPs1 : 1 ≤ Ps := by linarith
  have hArob0 : 0 ≤ A_rob := by rw [hArob]; positivity
  set L : ℝ := Real.log Ps with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hc0_abs : |innerC0| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hL3_le : L ^ 3 ≤ Ps / 4000 := by
    have h1 := log_pow_le_rpow hPs1 1 (c := 1 / 6) (by norm_num)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_div_one_div] at h1
    have hL3 : L ^ 3 ≤ 216 * Ps ^ (1 / 2 : ℝ) := by
      calc L ^ 3 ≤ (6 * Ps ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
        _ = 216 * (Ps ^ (1 / 6 : ℝ)) ^ (3 : ℝ) := by rw [mul_pow]; norm_num
        _ = 216 * Ps ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hPs0.le]; congr 2; norm_num
    have hsqrt_Ps : (10 : ℝ) ^ 6 ≤ Ps ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hPs0.le]
      linarith [show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
    have hhalf_sq : Ps ^ (1 / 2 : ℝ) * Ps ^ (1 / 2 : ℝ) = Ps := by
      rw [← Real.rpow_add hPs0]; norm_num
    have h2 : 216 * 4000 * Ps ^ (1 / 2 : ℝ) ≤ Ps := by
      have : (216 : ℝ) * 4000 ≤ Ps ^ (1 / 2 : ℝ) := by linarith
      calc 216 * 4000 * Ps ^ (1 / 2 : ℝ) ≤ Ps ^ (1 / 2 : ℝ) * Ps ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hPs0.le _)
        _ = Ps := hhalf_sq
    linarith
  have hwin_gauss : 3 * a * ((MW + 1) * L + 2) ≤ Ps := by
    have hMWL : (MW + 1) * L + 2 ≤ L ^ 2 := by nlinarith
    have h3a : 3 * a ≤ 9 * L := by linarith
    have h9 : 9 * L * L ^ 2 ≤ Ps := by
      have : 9 * L * L ^ 2 = 9 * L ^ 3 := by ring
      linarith
    calc 3 * a * ((MW + 1) * L + 2) ≤ (9 * L) * L ^ 2 := by gcongr
      _ ≤ Ps := h9
  have hstrip_in_Icc : ∀ η : ℝ, |η| ≤ (MW + 1) * L →
      xof Ps innerC0 η ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    intro η hη
    have hnum : |η - innerC0| ≤ L ^ 2 := by
      have h1 : |η - innerC0| ≤ |η| + |innerC0| := abs_sub η innerC0
      nlinarith
    have hfrac : |η - innerC0| / Ps ≤ 1 / 4 := by
      rw [div_le_iff₀ hPs0]
      have hL2 : L ^ 2 ≤ L ^ 3 := by nlinarith
      linarith
    have habs : |xof Ps innerC0 η - 1| ≤ 1 / 4 := by
      unfold xof
      rw [add_sub_cancel_left, abs_div, abs_of_pos hPs0]
      exact hfrac
    constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  have hkill_main : Ps ^ (-(40 : ℝ)) * (A_rob * a ^ 3 * Real.exp (15 + 10 * a)) ≤ 1 := by
    refine cold_exp_kill_40 hPs1 ha3 ?_
    have ha3_le : a ^ 3 ≤ 27 * L ^ 3 := by
      calc a ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ ha.le ha3 3
        _ = 27 * L ^ 3 := by ring
    have hPs2 : Ps ^ 2 ≤ Ps ^ (10 : ℝ) := by
      rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    calc A_rob * a ^ 3 * Real.exp 15
        ≤ A_rob * (27 * Ps) * Real.exp 15 := by
          have : a ^ 3 ≤ 27 * Ps := ha3_le.trans (by linarith)
          gcongr
      _ = (27 * A_rob * Real.exp 15) * Ps := by ring
      _ ≤ Ps * Ps := mul_le_mul_of_nonneg_right (by linarith) hPs0.le
      _ = Ps ^ 2 := (sq Ps).symm
      _ ≤ Ps ^ (10 : ℝ) := hPs2
  have hε_rob : 2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2 := by
    have hexp_le : Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) * Real.exp a ≤
        Real.exp (15 + 10 * a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hpoly : 4 * (1 + (M₀ + 2 * a)) ≤ A_rob * a ^ 3 := by
      have ha3' : a ≤ a ^ 3 := by
        calc a = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
      have h1 : 1 + (M₀ + 2 * a) ≤ (M₀ + 3) * a := by nlinarith
      have h2 : 4 * (M₀ + 3) ≤ A_rob := by
        rw [hArob]; nlinarith [sq_nonneg (M₀ + 3 - 1)]
      calc 4 * (1 + (M₀ + 2 * a)) ≤ 4 * ((M₀ + 3) * a) := by linarith
        _ = (4 * (M₀ + 3)) * a := by ring
        _ ≤ A_rob * a ^ 3 := mul_le_mul h2 ha3' ha.le hArob0
    have h2x : 2 * (2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) ≤ 1 := by
      calc _ = Ps ^ (-(40 : ℝ)) * ((4 * (1 + (M₀ + 2 * a))) *
            (Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) * Real.exp a)) := by ring
        _ ≤ Ps ^ (-(40 : ℝ)) * (A_rob * a ^ 3 * Real.exp (15 + 10 * a)) := by gcongr
        _ ≤ 1 := hkill_main
    linarith
  have hε_diff : (2 * (2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
        2 * Ps ^ (-(40 : ℝ)) * (CK * a ^ 3)) * Real.exp (1 + 2 * (a + (a / 32 + 1) + 1)) ≤ 1 := by
    set K1 := 1 + 2 * (a + (a / 32 + 1) + 1) with hK1d
    have hexp1 : Real.exp (2 * K1) * Real.exp a * Real.exp K1 ≤ Real.exp (15 + 10 * a) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [hK1d]; linarith)
    have hexp2 : Real.exp K1 ≤ Real.exp (15 + 10 * a) :=
      Real.exp_le_exp.mpr (by rw [hK1d]; linarith)
    have hpoly : 4 * (1 + (M₀ + 2 * a)) ^ 2 + 2 * CK * a ^ 3 ≤ A_rob * a ^ 3 := by
      have ha2 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
      have h1 : 1 + (M₀ + 2 * a) ≤ (M₀ + 3) * a := by nlinarith
      have hsq : (1 + (M₀ + 2 * a)) ^ 2 ≤ (M₀ + 3) ^ 2 * a ^ 2 := by
        calc (1 + (M₀ + 2 * a)) ^ 2 ≤ ((M₀ + 3) * a) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          _ = (M₀ + 3) ^ 2 * a ^ 2 := mul_pow _ _ 2
      have h2 : 4 * (M₀ + 3) ^ 2 + 2 * CK ≤ A_rob := by rw [hArob]; linarith
      calc 4 * (1 + (M₀ + 2 * a)) ^ 2 + 2 * CK * a ^ 3
          ≤ 4 * ((M₀ + 3) ^ 2 * a ^ 3) + 2 * CK * a ^ 3 := by
            have : (M₀ + 3) ^ 2 * a ^ 2 ≤ (M₀ + 3) ^ 2 * a ^ 3 :=
              mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)
            linarith
        _ = (4 * (M₀ + 3) ^ 2 + 2 * CK) * a ^ 3 := by ring
        _ ≤ A_rob * a ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
    calc (2 * (2 * Ps ^ (-(40 : ℝ)) * Real.exp (2 * K1) *
            (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
            2 * Ps ^ (-(40 : ℝ)) * (CK * a ^ 3)) * Real.exp K1
        = Ps ^ (-(40 : ℝ)) * (4 * (1 + (M₀ + 2 * a)) ^ 2 *
            (Real.exp (2 * K1) * Real.exp a * Real.exp K1) +
            2 * CK * a ^ 3 * Real.exp K1) := by ring
      _ ≤ Ps ^ (-(40 : ℝ)) * (4 * (1 + (M₀ + 2 * a)) ^ 2 * Real.exp (15 + 10 * a) +
            2 * CK * a ^ 3 * Real.exp (15 + 10 * a)) := by gcongr
      _ = Ps ^ (-(40 : ℝ)) * ((4 * (1 + (M₀ + 2 * a)) ^ 2 + 2 * CK * a ^ 3) *
            Real.exp (15 + 10 * a)) := by ring
      _ ≤ Ps ^ (-(40 : ℝ)) * (A_rob * a ^ 3 * Real.exp (15 + 10 * a)) := by gcongr
      _ ≤ 1 := hkill_main
  have hεE_exp : Real.sqrt (Ps ^ (-(40 : ℝ))) * Real.exp (2 * a) ≤ 1 := by
    have hsq : Real.sqrt (Ps ^ (-(40 : ℝ))) = Ps ^ (-(20 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; norm_num
    have hexp : Real.exp (2 * a) ≤ Ps ^ (6 : ℝ) := by
      calc Real.exp (2 * a) ≤ Real.exp (6 * L) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log Ps * 6) := by rw [hLdef]; ring_nf
        _ = Ps ^ (6 : ℝ) := (Real.rpow_def_of_pos hPs0 6).symm
    rw [hsq]
    calc Ps ^ (-(20 : ℝ)) * Real.exp (2 * a) ≤ Ps ^ (-(20 : ℝ)) * Ps ^ (6 : ℝ) := by gcongr
      _ = Ps ^ (-(14 : ℝ)) := by rw [← Real.rpow_add hPs0]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  have hεr_exp : Real.sqrt (Ps ^ (-(38 : ℝ))) * Real.exp (2 * a) ≤ 1 := by
    have hsq : Real.sqrt (Ps ^ (-(38 : ℝ))) = Ps ^ (-(19 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; norm_num
    have hexp : Real.exp (2 * a) ≤ Ps ^ (6 : ℝ) := by
      calc Real.exp (2 * a) ≤ Real.exp (6 * L) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log Ps * 6) := by rw [hLdef]; ring_nf
        _ = Ps ^ (6 : ℝ) := (Real.rpow_def_of_pos hPs0 6).symm
    rw [hsq]
    calc Ps ^ (-(19 : ℝ)) * Real.exp (2 * a) ≤ Ps ^ (-(19 : ℝ)) * Ps ^ (6 : ℝ) := by gcongr
      _ = Ps ^ (-(13 : ℝ)) := by rw [← Real.rpow_add hPs0]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  exact ⟨hwin_gauss, hstrip_in_Icc, hε_rob, hε_diff, hεE_exp, hεr_exp⟩

/-- Isolated algebraic simplification of the `burnlow_frame_local_at` prefactor to
`C_frame * a ^ (D - 1)`. -/
lemma burnlow_frame_pref_le {a Ps ρ CPhi Cker CK CL CE CrHS DrHS D CEY εS : ℝ}
    (ha1 : 1 ≤ a) (hPs1 : 1 ≤ Ps) (hρ0 : 0 < ρ)
    (hCPhi0 : 0 ≤ CPhi) (hCker0 : 0 < Cker) (hCK0 : 0 < CK) (hCL0 : 0 ≤ CL)
    (hCE0 : 0 ≤ CE) (_ : 0 ≤ CrHS) (hDdef : D = max DrHS 0 + 10)
    (hCEY0 : 0 ≤ CEY) (hCEY_le : CEY ≤ max CE CrHS * a ^ max DrHS 0)
    (_ : 0 ≤ εS) (hεS1 : εS ≤ 1) :
    2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) +
        4 * Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) +
      (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) *
        (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
          Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
        (CEY + CE * Real.sqrt εS) ≤
    (2 * Real.sqrt 2 * ((4 + 2 / ρ) * CPhi + 4 * Real.sqrt (2 * (CPhi + 2 * CPhi ^ 2))) +
      (1 + Cker * (CK + 1) + 12 * Cker) *
        (CL + 2 * Real.sqrt 2 * (CPhi + Real.sqrt (2 * (CPhi + 2 * CPhi ^ 2)))) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (max CE CrHS + CE)) *
      a ^ (D - 1) := by
  have ha : 0 < a := by linarith
  have hPs0 : 0 < Ps := by linarith
  set CD_max : ℝ := Real.sqrt (2 * (CPhi + 2 * CPhi ^ 2)) with hCDmaxdef
  set CdiscY_max : ℝ := 2 * Real.sqrt 2 * (CPhi + CD_max) with hCdiscYmax
  set CdiscB_max : ℝ := 2 * Real.sqrt 2 * ((4 + 2 / ρ) * CPhi + 4 * CD_max) with hCdiscBmax
  set Chot_fac : ℝ := Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) with hChotdef
  have hCPhi_a : CPhi / a ≤ CPhi := div_le_self hCPhi0 ha1
  have hCD_le : Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)) ≤ CD_max := by
    rw [hCDmaxdef]
    apply Real.sqrt_le_sqrt
    have hterm2 : (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2 ≤ 2 * CPhi ^ 2 := by
      have h1 : a / 32 + a / 4 + 1 ≤ 2 * a := by linarith
      have h2 : (CPhi / a) ^ 2 = CPhi ^ 2 / a ^ 2 := div_pow _ _ 2
      rw [h2]
      have h3 : (2 * a) * (CPhi ^ 2 / a ^ 2) = 2 * CPhi ^ 2 / a := by field_simp
      calc (a / 32 + a / 4 + 1) * (CPhi ^ 2 / a ^ 2)
          ≤ (2 * a) * (CPhi ^ 2 / a ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * CPhi ^ 2 / a := h3
        _ ≤ 2 * CPhi ^ 2 := div_le_self (by positivity) ha1
    linarith
  have haD1_ge1 : 1 ≤ a ^ (D - 1) :=
    Real.one_le_rpow ha1 (by rw [hDdef]; linarith [le_max_right DrHS 0])
  have ha8_le : a ^ (8 : ℝ) ≤ a ^ (D - 1) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDdef]; linarith [le_max_right DrHS 0])
  have ha_hot_le : a * a ^ max DrHS 0 ≤ a ^ (D - 1) := by
    have h1 : a * a ^ max DrHS 0 = a ^ (1 + max DrHS 0) := by
      rw [Real.rpow_add ha, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDdef]; linarith)
  have hterm1 : 2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) +
      4 * Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
      CdiscB_max * a ^ (D - 1) := by
    have h1 : 2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) +
        4 * Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤ CdiscB_max := by
      rw [hCdiscBmax]; gcongr
    exact h1.trans (le_mul_of_one_le_right (by rw [hCdiscBmax]; positivity) haD1_ge1)
  have hterm2 : (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) *
      (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
        Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)))) ≤
      (1 + Cker * (CK + 1) + 12 * Cker) * (CL + CdiscY_max) * a ^ (D - 1) := by
    have hfa : 1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a ≤
        (1 + Cker * (CK + 1) + 12 * Cker) * a ^ 7 := by
      have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      have ha6 : a ≤ a ^ 7 := by
        calc a = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha7 : 1 ≤ a ^ 7 := one_le_pow₀ ha1
      have hck : CK * a ^ 3 + 1 ≤ (CK + 1) * a ^ 3 := by nlinarith
      have h1 : Cker * a ^ 4 * (CK * a ^ 3 + 1) ≤ Cker * (CK + 1) * a ^ 7 := by
        calc Cker * a ^ 4 * (CK * a ^ 3 + 1)
            ≤ Cker * a ^ 4 * ((CK + 1) * a ^ 3) := by gcongr
          _ = Cker * (CK + 1) * a ^ 7 := by ring
      nlinarith [mul_le_mul_of_nonneg_left ha6 (by positivity : 0 ≤ 12 * Cker)]
    have hfb : CL * a + 2 * Real.sqrt 2 * (CPhi / a +
        Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
        (CL + CdiscY_max) * a := by
      have h1 : 2 * Real.sqrt 2 * (CPhi / a +
          Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤ CdiscY_max := by
        rw [hCdiscYmax]; gcongr
      have h2 : CdiscY_max ≤ CdiscY_max * a :=
        le_mul_of_one_le_right (by rw [hCdiscYmax]; positivity) ha1
      linarith
    calc _ ≤ ((1 + Cker * (CK + 1) + 12 * Cker) * a ^ 7) * ((CL + CdiscY_max) * a) := by gcongr
      _ = (1 + Cker * (CK + 1) + 12 * Cker) * (CL + CdiscY_max) * (a ^ (8 : ℝ)) := by
          rw [show a ^ (8 : ℝ) = a ^ 8 by norm_cast]; ring
      _ ≤ (1 + Cker * (CK + 1) + 12 * Cker) * (CL + CdiscY_max) * a ^ (D - 1) := by gcongr
  have hterm3 : Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
      (CEY + CE * Real.sqrt εS) ≤ Chot_fac * (max CE CrHS + CE) * a ^ (D - 1) := by
    have hhotpos : 0 < hotRowConst := hotRowConst_pos
    have hsq : Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps ≤
        Chot_fac * a := by
      have hre : 200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps) =
          (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (a ^ 2 * Ps) := by ring
      rw [hre, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
        ← hChotdef]
      have hsp : Real.sqrt Ps / Ps ≤ 1 := by
        rw [div_le_one hPs0, Real.sqrt_le_left hPs0.le]; nlinarith
      calc Chot_fac * (a * Real.sqrt Ps) / Ps
          = Chot_fac * a * (Real.sqrt Ps / Ps) := by ring
        _ ≤ Chot_fac * a * 1 := mul_le_mul_of_nonneg_left hsp (by rw [hChotdef]; positivity)
        _ = Chot_fac * a := mul_one _
    have hCE_part : CEY + CE * Real.sqrt εS ≤ (max CE CrHS + CE) * a ^ max DrHS 0 := by
      have h1 : Real.sqrt εS ≤ 1 := by rw [Real.sqrt_le_one]; exact hεS1
      have h2 : 1 ≤ a ^ max DrHS 0 := Real.one_le_rpow ha1 (le_max_right _ _)
      have h3 : CE * Real.sqrt εS ≤ CE * a ^ max DrHS 0 := by
        calc CE * Real.sqrt εS ≤ CE * 1 := mul_le_mul_of_nonneg_left h1 hCE0
          _ ≤ CE * a ^ max DrHS 0 := mul_le_mul_of_nonneg_left h2 hCE0
      linarith
    calc _ ≤ (Chot_fac * a) * ((max CE CrHS + CE) * a ^ max DrHS 0) :=
          mul_le_mul hsq hCE_part (by positivity) (by rw [hChotdef]; positivity)
      _ = Chot_fac * (max CE CrHS + CE) * (a * a ^ max DrHS 0) := by ring
      _ ≤ Chot_fac * (max CE CrHS + CE) * a ^ (D - 1) := by gcongr
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `burnlowv4:frame` (Local frame response and reaction sampling on `Γ_ρ`),
for the constructed family**:
for every fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, and `M ≥ 0`, there are `C, D ≥ 0` and `β₀` such
that for all `β ≥ β₀`, at the matching zero of the constructed family (with coupled profile `P`,
free thermal resolvent `Γ`, scalar fuel resolvent `Φ`, and maximum-defined scale `Ps`), uniformly on
`Γ_ρ = {|z| = ρa}`:
* `Γ_z(g - E Φ_z g) = B_z Φ_z g` (frame factorization);
* `B_z Φ_z √E h ∈ formDomain` and `sup_{I_M} |B_z Φ_z √E h| ≤ C a^D ‖h‖_X` (`burnlowv4:framelocal`, `√E`);
* `B_z Φ_z √r h ∈ formDomain` and `sup_{I_M} |B_z Φ_z √r h| ≤ C a^D ‖h‖_X` (`burnlowv4:framelocal`, `√r`);
* `‖√r B_z Φ_z √E‖_{X → X} ≤ C a^D` (`burnlowv4:sample`). -/
theorem burnlowv4_frame_family (hF : ColdFamily K K') {ν ρ M : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hM : 0 ≤ M) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ),
        0 < Ps ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          ∃ (hz : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re) (hz0 : z ≠ 0),
            z ∈ nonEig (ouGenLin ha) ∧
            z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
            (∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
              Γ z (g - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Φ z g)) =
                frameB ha hz hz0 ν P.μ (Φ z g)) ∧
            (∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
              frameB ha hz hz0 ν P.μ (Φ z ((P.SE.op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) ∈ formDomain ha ∧
              ∀ x ∈ R10.obsStrip Ps M,
                ‖ouRep ha (frameB ha hz hz0 ν P.μ (Φ z ((P.SE.op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h))) x‖ ≤
                  C * (mZero K K' β ν).2.2.2.1 ^ D * ‖h‖) ∧
            (∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
              frameB ha hz hz0 ν P.μ (Φ z (((P.Sr (ν := ν) (by linarith)).op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) ∈ formDomain ha ∧
              ∀ x ∈ R10.obsStrip Ps M,
                ‖ouRep ha (frameB ha hz hz0 ν P.μ (Φ z (((P.Sr (ν := ν) (by linarith)).op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h))) x‖ ≤
                  C * (mZero K K' β ν).2.2.2.1 ^ D * ‖h‖) ∧
            ‖(((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
              ((frameB ha hz hz0 ν P.μ).comp
                ((Φ z).comp (P.SE.op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))))‖ ≤
              C * (mZero K K' β ν).2.2.2.1 ^ D := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- Assemble all existing family prerequisites
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, _, _, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨β_fuel, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  -- Strip width `M_W` wide enough for `I_M`, cold suppression `K_40`, AND `burnlowv4:sample` (`400`)
  set MW : ℝ := max (max M KN) 400 + 2 with hMWdef
  have hMW0 : 0 ≤ MW := by rw [hMWdef]; linarith [hM, (le_max_left M KN).trans (le_max_left (max M KN) 400)]
  have hKN_MW : KN ≤ MW := by
    rw [hMWdef]; linarith [(le_max_right M KN).trans (le_max_left (max M KN) 400)]
  obtain ⟨_, _, β_dat, hdat⟩ := hdata MW hKN_MW
  -- Local scalar bounds on `I_{MW + 1}` (both `√E` and `√r`)
  obtain ⟨CL_E, hCL_E0, β_LE, hLE⟩ :=
    burnlowv4_local_SE_family hF hν1 hν2 hρ0 hρ1 (M := MW + 1) (by linarith)
  obtain ⟨CL_r, hCL_r0, β_Lr, hLr⟩ :=
    burnlowv4_local_Sr_family hF hν1 hν2 hρ0 hρ1 (M := MW + 1) (by linarith)
  -- Energy bounds (`√E` and `√r`)
  obtain ⟨CE, hCE0, β_E, hEn⟩ := burnlowv4_energy_family hF hν1 hν2 hρ0 hρ1
  obtain ⟨CrHS, DrHS, hCrHS0, hDrHS0, β_rE, hrEn⟩ :=
    BurnLowREnergy.burnlowv4_renergy_family hF hν1 hν2 hρ0 hρ1
  -- Reaction mass & cold/hot reaction bounds for `burnlowv4:sample` and `√r` cold suppression
  obtain ⟨β_mass, hmassF⟩ := reaction_mass_family hF
  obtain ⟨β_HF, hHF⟩ := hot_fuel_profile_family hF (Astar := 1) le_rfl
  obtain ⟨_, _, β_H1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  -- Kummer frame kernel (`m3`), Wronskian (`m2`), fuel cold ratio (`freeH_ratio_annulus`), `local_outer`
  obtain ⟨a_m3, Cker, ha_m3, hCker, hm3⟩ := m3_frameKernel_bounds hρ0 hρ1
  obtain ⟨a_m2, cW, _, ha_m2, hcW, _, hm2⟩ := m2_wronskian_bounds hρ0 hρ1
  obtain ⟨a_K, CK, ha_K, hCK, hKratio⟩ :=
    freeH_ratio_annulus hν0 (ρ₁ := ρ / 4) (ρ₂ := ρ) (by positivity) (by linarith)
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  have hM₀0 : 0 ≤ M₀ := by linarith
  -- Global fuel resolvent norm constant `CPhi`
  set C₁ : ℝ := Real.sqrt (12 * resN) with hC₁def
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  set CPhi : ℝ := (C₁ + 12 * (1 + C₁)) / ρ with hCPhidef
  have hCPhi0 : 0 ≤ CPhi := by rw [hCPhidef]; positivity
  -- Uniform polynomial bound constants `C_loc_frame` and `D`
  set D : ℝ := max DrHS 0 + 10 with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  set CL : ℝ := max CL_E CL_r + 1 with hCLdef
  have hCL0 : 0 ≤ CL := by rw [hCLdef]; positivity
  set CD_max : ℝ := Real.sqrt (2 * (CPhi + 2 * CPhi ^ 2)) with hCDmaxdef
  have hCDmax0 : 0 ≤ CD_max := Real.sqrt_nonneg _
  set CdiscY_max : ℝ := 2 * Real.sqrt 2 * (CPhi + CD_max) with hCdiscYmax
  set CdiscB_max : ℝ := 2 * Real.sqrt 2 * ((4 + 2 / ρ) * CPhi + 4 * CD_max) with hCdiscBmax
  set Chot_fac : ℝ := Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) with hChotdef
  set C_frame : ℝ := CdiscB_max + (1 + Cker * (CK + 1) + 12 * Cker) * (CL + CdiscY_max) +
      Chot_fac * (max CE CrHS + CE) with hCframedef
  have hCframe0 : 0 ≤ C_frame := by rw [hCframedef, hCdiscBmax, hCdiscYmax, hChotdef]; positivity
  set C_sample : ℝ := Real.sqrt (4 * C_frame ^ 2 + ((4 + 2 / ρ) * CE) ^ 2) with hCsampledef
  set C_tot : ℝ := max C_frame C_sample + 1 with hCtotdef
  have hCtot0 : 0 ≤ C_tot := by rw [hCtotdef]; positivity
  -- Threshold `β₀` ensuring `a ≥ max(...)` and `Ps` beats all log-polynomial factors
  set a_req : ℝ := max (max (max a_m3 a_m2) (max a_K A₀)) (max 1200 (4 / ρ))
  -- Need `log β ≥ a_req` and `β` large enough so `Ps ≥ β` satisfies all strip & cold inequalities
  set A_rob : ℝ := 8 * (M₀ + 3) ^ 2 + 4 * CK + 8 with hArobdef
  have hArob0 : 0 ≤ A_rob := by rw [hArobdef]; positivity
  set β_alg : ℝ := max (Real.exp a_req)
      (max (Real.exp (32 * (MW + 5)))
        (max (27 * A_rob * Real.exp 15 + 100) (10 ^ 12)))
  set β₀ : ℝ := max (max (max (max β₁ β_fuel) (max β_scale β_dat))
      (max (max β_LE β_Lr) (max β_E β_rE)))
    (max (max β_mass β_HF) (max β_H1 β_alg))
  refine ⟨C_tot, D, hCtot0, hD0, β₀, fun β hβ => ?_⟩
  -- Unpack thresholds
  have hβ₁ : β₁ ≤ β :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_fuel : β_fuel ≤ β :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_scale : β_scale ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_dat : β_dat ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_LE : β_LE ≤ β :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_Lr : β_Lr ≤ β :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_E : β_E ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_rE : β_rE ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))).trans hβ
  have hβ_mass : β_mass ≤ β :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβ_HF : β_HF ≤ β :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβ_H1 : β_H1 ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have hβ_alg : β_alg ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  -- Unpack constructed profile, resolvents, and scale data
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  obtain ⟨ha, Pr, Γ, Φ, _, hPE, hPμ, hPμ0, hPF, hPEc, _, _, HΓ, HΦ, _, _⟩ := hmain β hβ₁
  obtain ⟨ha', _, _, _, hcn, Hfuel, _, hPf, _⟩ := hfuel β hβ_fuel ν hνI
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, _, hhot, _, _, hcold⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨_, PrE, ΦE, hPEE, hPμE, _, HΦE, hEnB⟩ := hEn β hβ_E
  obtain ⟨_, PrRE, ΦRE, PsRE, _, hPERE, hPμRE, hPFRE, HΦRE, ⟨ξmRE, hξmRE, hmaxRE, hPsRE⟩, hrEnB⟩ :=
    hrEn β hβ_rE
  obtain ⟨_, PrLE, ΦLE, PsLE, _, hPELE, hPμLE, _, HΦLE, ⟨ξmLE, hξmLE, hmaxLE, hPsLE⟩, hLEB⟩ :=
    hLE β hβ_LE
  obtain ⟨_, PrLr, ΦLr, PsLr, _, hPELr, hPμLr, hPFLr, HΦLr, ⟨ξmLr, hξmLr, hmaxLr, hPsLr⟩, hLrB⟩ :=
    hLr β hβ_Lr
  obtain ⟨hmassI, hmassV, _⟩ := hmassF β hβ_mass ν hνI
  obtain ⟨hμa0, hμa1, hhotR⟩ := hHF β hβ_HF ν hνI
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1 β hβ_H1 ν hνI y hbox hGt
  -- Scale identifications
  set Ps := asmP K K' β ν y ξm with hPsdef
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]
    rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_LE : PsLE = Ps := hPsLE.trans (hPs_eq ξmLE hξmLE hmaxLE)
  have hPs_Lr : PsLr = Ps := hPsLr.trans (hPs_eq ξmLr hξmLr hmaxLr)
  have hPs_RE : PsRE = Ps := hPsRE.trans (hPs_eq ξmRE hξmRE hmaxRE)
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_eq ξ1 hξ1 hmax1
  rw [hPs_ξ1] at hβν hcoldf
  -- `Ps ≤ 2 * Pstar a`
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs_sc] at hratio
    have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
    have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
      have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
      have hε0 := Fa.hε0
      have : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith only [this, Fa.hsmall]
    have hPb := Fa.Pb_pos
    have h2 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h2
    linarith only [h2]
  -- Basic parameter inequalities for `a`, `β`, `Ps`, `L = log Ps`
  have hβ_exp_areq : Real.exp a_req ≤ β := (le_max_left _ _).trans hβ_alg
  have hβ_exp_MW : Real.exp (32 * (MW + 5)) ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβ_rob : 27 * A_rob * Real.exp 15 + 100 ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_alg
  have hβ_1e12 : (10 : ℝ) ^ 12 ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_alg
  have hβ0 : 0 < β := by linarith only [hβ_1e12]
  have hPs1 : 1 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hPs_1e12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hlogβ_areq : a_req ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp_areq
  have ha_areq : a_req ≤ a := hlogβ_areq.trans hla
  have ha_m3' : a_m3 ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_m2' : a_m2 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_K' : a_K ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_A0 : A₀ ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha_areq
  have ha12 : 1200 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_areq
  have ha4ρ : 4 / ρ ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha_areq
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have ha400 : 400 ≤ a := by linarith only [ha12]
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
  have hc0_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨hc0_lo, by linarith only [hc0_hi]⟩
  set L : ℝ := Real.log Ps with hLdef
  have hL_ge : 32 * (MW + 5) ≤ L :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_MW).trans (Real.log_le_log hβ0 hβP)
  have hL1 : 1 ≤ L := by linarith only [hL_ge, hMW0]
  obtain ⟨hwin_gauss, hstrip_in_Icc, hε_rob, hε_diff, hεE_exp, hεr_exp⟩ :=
    burnlow_frame_arith ha12 hPs_1e12 hMW0 hM₀0 hCK hArobdef (by linarith only [hβ_rob, hβP]) hL_ge ha3
  -- Cold/hot split coordinates `xc < X₁ ≤ xh`
  set Z : ℝ := MW * L with hZdef
  set xc : ℝ := xof Ps innerC0 (-(Z + 1)) with hxcdef
  set X₁ : ℝ := xof Ps innerC0 (-Z) with hX₁def
  set xh : ℝ := xof Ps innerC0 0 with hxhdef
  have hxc_Icc : xc ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    refine hstrip_in_Icc (-(Z + 1)) ?_
    rw [abs_neg, abs_of_nonneg (by positivity), hZdef]; linarith only [hL1]
  have hxh_Icc : xh ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
    hstrip_in_Icc 0 (by rw [abs_zero]; positivity)
  have hxc_lo : 1 / 2 ≤ xc := by linarith only [hxc_Icc.1]
  have hZ400 : 400 ≤ Z := by
    have hMW400 : 400 ≤ MW := by rw [hMWdef]; linarith only [le_max_right (max M KN) 400]
    rw [hZdef]; nlinarith only [hMW400, hL1]
  have hxc1 : xc ≤ 1 := by
    unfold xof at hxcdef; rw [hxcdef]
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by
      linarith only [hZ400, hc0_lo]) hPs0.le
    linarith only [this]
  have hxc_lt : xc < X₁ := by
    rw [hxcdef, hX₁def]; unfold xof
    have : (-(Z + 1) - innerC0) / Ps < (-Z - innerC0) / Ps :=
      div_lt_div_of_pos_right (by linarith only []) hPs0
    linarith only [this]
  have hX₁_le : X₁ ≤ xh := by
    rw [hX₁def, hxhdef]; unfold xof
    have : (-Z - innerC0) / Ps ≤ (0 - innerC0) / Ps :=
      div_le_div_of_nonneg_right (by
        have : 0 ≤ Z := by positivity
        linarith only [this]) hPs0.le
    linarith only [this]
  have hxh_half : xh ∈ Icc (1 / 2 : ℝ) (5 / 4) := ⟨by linarith only [hxh_Icc.1], hxh_Icc.2⟩
  -- Hot lower bound `Pr.E y ≥ Ps^2 / (200 * (1 + y)^2)` for ALL `y ≥ xh`
  have hE_lo : ∀ t : ℝ, xh ≤ t → Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pr.E t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith only [hxh_Icc.1, ht]
    rcases le_or_gt t (xof Ps innerC0 Ps) with htle | htgt
    · -- On `[xh, xof Ps innerC0 Ps]` via `hhot`
      set η := innerC0 + Ps * (t - 1) with hηd
      have htx : t = xof Ps innerC0 η := by unfold xof; rw [hηd]; field_simp; ring
      have hη_mem : η ∈ Icc 0 Ps := by
        rw [hxhdef] at ht; unfold xof at ht htle
        constructor
        · have h1 : (0 - innerC0) / Ps ≤ t - 1 := by linarith only [ht]
          rw [div_le_iff₀ hPs0] at h1; rw [hηd]; linarith only [h1]
        · have h1 : t - 1 ≤ (Ps - innerC0) / Ps := by linarith only [htle]
          rw [le_div_iff₀ hPs0] at h1; rw [hηd]; linarith only [h1]
      have hh := hhot η hη_mem
      rw [← profE_xof (by rw [← htx]; exact ht0), ← htx, ← hPE] at hh
      have h1 : 1 / 9 * (ν * Ps ^ 2) ≤ Pr.E t := by
        rwa [le_div_iff₀ (by positivity)] at hh
      have h2 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ 1 / 9 * (ν * Ps ^ 2) := by
        have h1t : 1 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
        have h18 : (18 : ℝ) ≤ 200 * (1 + t) ^ 2 := by linarith only [h1t]
        have h19 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Ps ^ 2 / 18 :=
          div_le_div_of_nonneg_left (sq_nonneg Ps) (by norm_num) h18
        nlinarith only [h19, hν1, sq_nonneg Ps]
      exact h2.trans h1
    · -- On `[xof Ps innerC0 Ps, ∞)` via `Fa.hotE`
      have haR_le : aR β y ≤ 3 / 2 := by
        have hηR := Fa.hηR
        have hPZ := Fa.hPZ
        have hPb := Fa.Pb_pos
        have h1 : Pstar a * (aR β y - 1) = cutZ β - innerC0 := by linarith only [hηR]
        have h2 : aR β y - 1 ≤ 1 / 2 := by
          have : Pstar a * (aR β y - 1) ≤ Pstar a * (1 / 2) := by
            linarith only [h1, hPZ, hc0_lo, hPup, hPs_1e12]
          exact le_of_mul_le_mul_left this hPb
        linarith only [h2]
      have h32 : 3 / 2 ≤ xof Ps innerC0 Ps := by
        unfold xof
        have h1 : (1 / 2 : ℝ) ≤ (Ps - innerC0) / Ps := by
          rw [le_div_iff₀ hPs0]; linarith only [hPs_1e12, hc0_hi]
        linarith only [h1]
      have htR : aR β y ≤ t := by linarith only [haR_le, h32, htgt]
      have hEt := (Fa.hotE t htR).1
      rw [hPE]; unfold profE; rw [max_eq_left ht0]
      refine le_trans ?_ hEt
      have ht_pos : 0 < t := by linarith only [h32, htgt]
      have h1 : Ps ^ 2 ≤ 4 * Pstar a ^ 2 := by nlinarith only [hPup, hPs0, Fa.Pb_pos]
      have h2 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Ps ^ 2 * (50 * t ^ 2) ≤ (4 * Pstar a ^ 2) * (50 * (1 + t) ^ 2) := by gcongr
        _ = Pstar a ^ 2 * (200 * (1 + t) ^ 2) := by ring
  -- Cold bounds on `[0, X₁]`: `E ≤ Ps^(-40)` and `r ≤ Ps^(-38)`
  have hcoldE : ∀ t ∈ Icc 0 X₁, Pr.E t ≤ Ps ^ (-(40 : ℝ)) := by
    intro t ht
    rw [hPE]; unfold profE; rw [max_eq_left ht.1]
    refine hcold t ⟨ht.1, ht.2.trans ?_⟩
    rw [hX₁def, hZdef]; unfold xof
    have h1 : KN * L ≤ MW * L := mul_le_mul_of_nonneg_right hKN_MW (by linarith only [hL1])
    have h2 := div_le_div_of_nonneg_right
      (show -(MW * L) - innerC0 ≤ -(KN * L) - innerC0 by linarith only [h1]) hPs0.le
    linarith only [h2]
  have hcoldr : ∀ t ∈ Icc 0 X₁, (Pr.Sr hν0).f t ^ 2 ≤ Ps ^ (-(38 : ℝ)) := by
    intro t ht
    have hSf : (Pr.Sr hν0).f t ^ 2 = ν⁻¹ * Pr.F t :=
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))
    rw [hSf, hPF t, max_eq_left ht.1, ← hPE]
    have htr : t ∈ Icc 0 (1 + (-(10 * L) - innerC0) / Ps) := by
      refine ⟨ht.1, ht.2.trans ?_⟩
      rw [hX₁def, hZdef]; unfold xof
      have h10 : 10 ≤ MW := by rw [hMWdef]; linarith only [le_max_right (max M KN) 400]
      have h1 := div_le_div_of_nonneg_right
        (show -(MW * L) - innerC0 ≤ -(10 * L) - innerC0 by nlinarith only [h10, hL1]) hPs0.le
      linarith only [h1]
    obtain ⟨_, _, _, hfx⟩ := hcoldf t htr
    rw [hf0] at hfx
    have hEx := hcoldE t ht
    have hf0_nn : 0 ≤ asmF K K' β ν y t := (Fa.fpos t ht.1).le
    have hP40 : Ps ^ (-(40 : ℝ)) = Ps ^ (-(38 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    calc ν⁻¹ * (Pr.E t * asmF K K' β ν y t)
        ≤ ν⁻¹ * (Ps ^ (-(40 : ℝ)) * (β * ν)) := by gcongr
      _ = Ps ^ (-(38 : ℝ)) * (β / Ps ^ 2) := by rw [hP40, hP2]; field_simp
      _ ≤ Ps ^ (-(38 : ℝ)) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; nlinarith only [hβP, hPs1]
      _ = Ps ^ (-(38 : ℝ)) := mul_one _
  -- Profile / resolvent equality transfers to our single `(Pr, Φ)`
  have hVm_Pr : Pr.Vm.f = fun t => mMu K ν a y.2.2.1 - profE K K' β ν y t := by
    funext t; show Pr.μ - Pr.E t = _; rw [hPE, hPμ]
  have hSE_E : (PrE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
    mult_op_eq_of_eq PrE.SE Pr.SE fun t => by
      show Real.sqrt (PrE.E t) = Real.sqrt (Pr.E t); rw [hPEE, hPE]
  have hSE_RE : (PrRE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
    mult_op_eq_of_eq PrRE.SE Pr.SE fun t => by
      show Real.sqrt (PrRE.E t) = Real.sqrt (Pr.E t); rw [hPERE, hPE]
  have hSr_RE : ((PrRE.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (Pr.Sr hν0).op :=
    mult_op_eq_of_eq (PrRE.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * PrRE.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [hPFRE t, hPF t]
  have hSE_LE : (PrLE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
    mult_op_eq_of_eq PrLE.SE Pr.SE fun t => by
      show Real.sqrt (PrLE.E t) = Real.sqrt (Pr.E t); rw [hPELE, hPE]
  have hSr_Lr : ((PrLr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (Pr.Sr hν0).op :=
    mult_op_eq_of_eq (PrLr.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * PrLr.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [hPFLr t, hPF t]
  obtain ⟨_, hΦ_E⟩ := fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans hPEE.symm)
    (hPμ.trans hPμE.symm) HΦ HΦE
  obtain ⟨_, hΦ_RE⟩ := fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans hPERE.symm)
    (hPμ.trans hPμRE.symm) HΦ HΦRE
  obtain ⟨_, hΦ_LE⟩ := fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans hPELE.symm)
    (hPμ.trans hPμLE.symm) HΦ HΦLE
  obtain ⟨_, hΦ_Lr⟩ := fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans hPELr.symm)
    (hPμ.trans hPμLr.symm) HΦ HΦLr
  -- Reaction mass `∫ r m = 2 a C₀²` and outside `r ≤ 1` for `burnlowv4:sample`
  obtain ⟨hmass_int, hmass_eq⟩ := family_mass_Sr Pr hν0 ha hPF hmassI hmassV
  set xlo_S : ℝ := xof Ps innerC0 (-Z) with hxloSdef
  set xhi_S : ℝ := xof Ps innerC0 Z with hxhiSdef
  have hxlo_S_nonneg : 0 ≤ xlo_S := by
    have hZ0 : 0 ≤ Z := by positivity
    have h1 := (hstrip_in_Icc (-Z) (by rw [abs_neg, abs_of_nonneg hZ0, hZdef]; nlinarith only [hL1])).1
    linarith only [h1]
  have hxlo_le_xhi : xlo_S ≤ xhi_S := by
    rw [hxloSdef, hxhiSdef]; unfold xof
    have hZ0 : 0 ≤ Z := by positivity
    have h1 := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ0]) hPs0.le
    linarith only [h1]
  have hr_out : ∀ t : ℝ, 0 < t → t ∉ Icc xlo_S xhi_S → (Pr.Sr hν0).f t ^ 2 ≤ 1 := by
    intro t ht0 hnot
    have hor : t < xlo_S ∨ xhi_S < t := by
      by_contra h
      push Not at h
      exact hnot ⟨h.1, h.2⟩
    rcases hor with hlt | hgt
    · exact (hcoldr t ⟨ht0.le, hlt.le⟩).trans (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
    · -- Hot reaction tail `t > xhi_S ≥ aR + 80 log(Pstar) / Pstar`
      have hPstar1 : 1 ≤ Pstar a := by linarith only [Fa.hPb]
      have hlogPstar : Real.log (Pstar a) ≤ L + 1 := by
        rw [hLdef, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
        refine Real.log_le_log (by linarith only [hPstar1]) ?_
        have he1 := Real.exp_one_gt_d9
        nlinarith only [hPstar, hPs0, he1]
      have hthr : aR β y + 20 * (1 + 3) * Real.log (Pstar (famA K K' ν β)) /
          Pstar (famA K K' ν β) ≤ xhi_S := by
        show 1 + (cutZ β - innerC0) / Pstar a + 20 * (1 + 3) * Real.log (Pstar a) / Pstar a ≤ xhi_S
        rw [hxhiSdef]; unfold xof
        have hcz6 : cutZ β ≤ 6 * L := by
          unfold cutZ; have h1 := Real.log_le_log hβ0 hβP; rw [← hLdef] at h1; linarith only [h1]
        have hN0 : 0 ≤ cutZ β - innerC0 + 80 * Real.log (Pstar a) := by
          have h1 : 0 ≤ Real.log (Pstar a) := Real.log_nonneg hPstar1
          have h2 : 6 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
          linarith only [h1, h2, hc0_hi]
        have h1 : (cutZ β - innerC0 + 80 * Real.log (Pstar a)) / Pstar a ≤
            2 * (cutZ β - innerC0 + 80 * Real.log (Pstar a)) / Ps := by
          rw [div_le_div_iff₀ (by linarith only [hPstar1]) hPs0]
          nlinarith only [hPup, hN0]
        have h2 : 2 * (cutZ β - innerC0 + 80 * Real.log (Pstar a)) ≤ Z - innerC0 := by
          have hMW400 : 400 ≤ MW := by rw [hMWdef]; linarith only [le_max_right (max M KN) 400]
          rw [hZdef]; nlinarith only [hMW400, hcz6, hlogPstar, hL1, hc0_lo]
        have h3 := div_le_div_of_nonneg_right h2 hPs0.le
        have he : (cutZ β - innerC0) / Pstar a + 20 * (1 + 3) * Real.log (Pstar a) / Pstar a =
            (cutZ β - innerC0 + 80 * Real.log (Pstar a)) / Pstar a := by ring
        linarith only [h1, h3, he]
      have hxhi_ge1 : 1 ≤ xhi_S := by
        rw [hxhiSdef]; unfold xof
        have hMW400 : 400 ≤ MW := by rw [hMWdef]; linarith only [le_max_right (max M KN) 400]
        have h1 : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by rw [hZdef]; nlinarith only [hMW400, hL1, hc0_hi]) hPs0.le
        linarith only [h1]
      have ht1 : 1 ≤ t := hxhi_ge1.trans hgt.le
      obtain ⟨_, _, _, _, _, hRt, _⟩ := hhotR t (hthr.trans hgt.le)
      have hSf : (Pr.Sr hν0).f t ^ 2 = profR K K' ν β t := by
        show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 = profR K K' ν β t
        rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t)), hPF t, max_eq_left ht0.le]
        unfold profR profE; rw [max_eq_left ht0.le]; ring
      rw [hSf]
      refine hRt.trans ?_
      have hp1 : Pstar (famA K K' ν β) ^ (-(1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hPstar1 (by norm_num)
      have hp2 : t ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith only [hμa1])
      calc _ ≤ 1 * 1 := mul_le_mul hp1 hp2 (Real.rpow_nonneg ht0.le _) zero_le_one
        _ = 1 := one_mul 1
  -- Ready to return the family witness!
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, rfl⟩, fun z hzr => ?_⟩
  have hzpos : 0 < ‖z‖ := by rw [hzr]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzs : ‖z‖ ≤ a / 32 := by rw [hzr]; nlinarith only [hρ1, ha]
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith only [hzs, ha]
  have hzre_abs : |z.re| ≤ a / 32 := (Complex.abs_re_le_norm z).trans hzs
  have hz8 : -(a / 8) ≤ z.re := by linarith only [(abs_le.mp hzre_abs).1, ha]
  have hz16 : -(a / 16) ≤ z.re := by linarith only [(abs_le.mp hzre_abs).1, ha]
  obtain ⟨hzΓ, hΓ_eq⟩ := freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le Hfuel Pr.Vm hVm_Pr hz16 hz0
  -- Frame factorization `Γ z (g - ME (Φ z g)) = frameB (Φ z g)`
  have hbr : ∀ g : Lp ℂ 2 (ouMeasure a),
      Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
        frameB ha hz8 hz0 ν Pr.μ (Φ z g) := fun g => by
    rw [hΓ_eq]
    exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g
  -- Global fuel resolvent norm `‖Φ z‖ ≤ CPhi / a`
  have hΦn : ‖Φ z‖ ≤ CPhi / a := by
    have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
      rw [hC₁def]; exact hPf
    have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
        commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
    refine (fuel_opNorm_le Hfuel Pr.Vm hVm_Pr HΦ hzΦ hz0 hz16).trans ?_
    rw [hzr, hCPhidef, div_div, mul_comm ρ a]
    exact div_le_div_of_nonneg_right (add_le_add hPf' (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (by positivity)
  -- Energy bounds transferred to `(Pr, Φ)`
  obtain ⟨hEΦ_raw, hΦE_raw, hEΦE_raw, _⟩ := hEnB z hzr
  have hEΦ : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)‖ ≤ CE := by
    rw [← hSE_E, hΦ_E z hzΦ]
    exact hEΦ_raw.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))
  have hΦE_norm : ‖(Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ CE := by
    rw [← hSE_E, hΦ_E z hzΦ]
    exact hΦE_raw.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))
  have hEΦE_op : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h))‖ ≤ CE * ‖h‖ := by
    intro h
    have h1 : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h)) =
        ((PrE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((ΦE z).comp (PrE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))) h := by
      simp only [ContinuousLinearMap.comp_apply, hSE_E, ← hΦ_E z hzΦ]
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right hEΦE_raw (norm_nonneg h))
  obtain ⟨_, ⟨hRE_hs, hRE_bd⟩, _⟩ := hrEnB z hzr
  have hEΦr_op : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z ((Pr.Sr hν0).op h))‖ ≤
        CrHS * a ^ DrHS * ‖h‖ := by
    intro h
    have h1 : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z ((Pr.Sr hν0).op h)) =
        (((PrRE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (ΦRE z)).comp
          ((PrRE.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) h := by
      simp only [ContinuousLinearMap.comp_apply, hSE_RE, hSr_RE, ← hΦ_RE z hzΦ]
    rw [h1]
    have hop := BasisTrace.IsHS.norm_le (hermiteBasis ha) hRE_hs
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (hop.trans hRE_bd) (norm_nonneg h))
  -- Wronskian nonvanishing, `local_outer`, and `freeH_ratio_annulus` at `z`
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbn : ‖b‖ = ρ / 2 := by
    have ha_pos : 0 < a := ha
    rw [hbdef, norm_div, hzr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos,
      Complex.norm_ofNat]
    change ρ * a / (2 * a) = ρ / 2
    field_simp
  have hW : wronskian a b 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hm2 a ha_m2' b hbn 1).2.1)
  have hb_cl : b ∈ lowAnnulusCl ρ (3 / 2) := by
    refine ⟨?_, by rw [hbn]; linarith only [hρ0], by rw [hbn]; linarith only [hρ1]⟩
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm b).trans hbn.le)).1
    linarith only [h1, hρ1]
  obtain ⟨hV_out, _⟩ := hout a ha_A0 b hb_cl Pr.μ ⟨hμ0, hPμ0.2⟩
  obtain ⟨hser0, _, hev0, _⟩ := hV_out xc hxc_lo
  have hzb : 2 * (a : ℂ) * b - (a : ℂ) - (Pr.μ : ℂ) = z - (Pr.μ : ℂ) - (a : ℂ) := by
    rw [hbdef]; field_simp; ring
  rw [hzb] at hser0 hev0
  have hlam_lo : ρ / 4 ≤ ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_ofNat,
      le_div_iff₀ (by positivity)]
    have h1 : ‖z‖ - ‖(Pr.μ : ℂ)‖ ≤ ‖z - (Pr.μ : ℂ)‖ := norm_sub_norm_le z (Pr.μ : ℂ)
    rw [hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at h1
    have h4 : 4 ≤ ρ * a := by rw [div_le_iff₀ hρ0] at ha4ρ; linarith only [ha4ρ]
    linarith only [h1, h4, hμ1]
  have hlam_hi : ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ≤ ρ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    have h1 : ‖z - (Pr.μ : ℂ)‖ ≤ ‖z‖ + ‖(Pr.μ : ℂ)‖ := norm_sub_le z (Pr.μ : ℂ)
    rw [hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at h1
    have h4 : 4 ≤ ρ * a := by rw [div_le_iff₀ hρ0] at ha4ρ; linarith only [ha4ρ]
    linarith only [h1, h4, hμ1]
  obtain ⟨hHnz, hHrat⟩ := hKratio a ha_K' (z - (Pr.μ : ℂ)) hlam_lo hlam_hi xc ⟨hxc_lo, hxc1⟩
  -- Local frame bound for any `x ∈ obsStrip Ps MW` (covers BOTH `I_M` AND `[xlo_S, xhi_S]`)
  have hBx_strip : ∀ x ∈ R10.obsStrip Ps MW,
      x ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧ Real.exp (a * x ^ 2 / 2) ≤ 2 * Real.exp 2 * Ps := by
    intro x hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have hη1 : |η| ≤ (MW + 1) * L := hη.trans (by rw [hLdef]; nlinarith only [hL1])
    refine ⟨hstrip_in_Icc η hη1, ?_⟩
    have hg := gauss_window_le ha400 hPs0 hPstar hc0_abs hη1 hwin_gauss
    have hsq : Real.exp (a * xof Ps innerC0 η ^ 2 / 2) = Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ^ 2 := by
      rw [show Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ^ 2 =
          Real.exp (a * xof Ps innerC0 η ^ 2 / 4) * Real.exp (a * xof Ps innerC0 η ^ 2 / 4) from sq _,
        ← Real.exp_add]
      congr 1; ring
    rw [hsq]
    have hssa : 1 ≤ Real.sqrt (Real.sqrt a) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ha1)
    have hdiv : Real.exp 1 * Real.sqrt (2 * Ps) / Real.sqrt (Real.sqrt a) ≤
        Real.exp 1 * Real.sqrt (2 * Ps) := div_le_self (by positivity) hssa
    calc Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ^ 2
        ≤ (Real.exp 1 * Real.sqrt (2 * Ps)) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (hg.trans hdiv) 2
      _ = Real.exp 1 ^ 2 * Real.sqrt (2 * Ps) ^ 2 := mul_pow _ _ 2
      _ = 2 * Real.exp 2 * Ps := by
          rw [Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; norm_num; ring
  -- Local scalar bounds transferred to `(Pr, Φ)` on `[xc, xh]` and `obsStrip Ps MW`
  have hloc_E : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps MW,
      (∀ t ∈ Icc xc xh, ‖ouRep ha (Φ z (Pr.SE.op h)) t‖ ≤ CL * a * ‖h‖) ∧
      ‖ouRep ha (Φ z (Pr.SE.op h)) x‖ ≤ CL * a * ‖h‖ := by
    intro h x hx
    have hpt : ∀ η : ℝ, |η| ≤ (MW + 1) * L →
        ‖ouRep ha (Φ z (Pr.SE.op h)) (xof Ps innerC0 η)‖ ≤ CL * a * ‖h‖ := by
      intro η hη
      have hb := hLEB z hzr h η (by rw [hPs_LE]; exact hη)
      rw [hPs_LE, hSE_LE, ← hΦ_LE z hzΦ] at hb
      exact hb.trans (by
        have : CL_E ≤ CL := by rw [hCLdef]; linarith only [le_max_left CL_E CL_r]
        gcongr)
    constructor
    · intro t ht
      set η := innerC0 + Ps * (t - 1) with hηd
      have htx : t = xof Ps innerC0 η := by unfold xof; rw [hηd]; field_simp; ring
      have hη : |η| ≤ (MW + 1) * L := by
        rw [hxcdef, hxhdef] at ht; unfold xof at ht
        rw [abs_le]; constructor
        · have h1 : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by linarith only [ht.1]
          rw [div_le_iff₀ hPs0, hZdef] at h1; rw [hηd]; linarith only [h1, hL1]
        · have h1 : t - 1 ≤ (0 - innerC0) / Ps := by linarith only [ht.2]
          rw [le_div_iff₀ hPs0] at h1; rw [hηd]; nlinarith only [h1, hMW0, hL1]
      rw [htx]; exact hpt η hη
    · obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
      exact hpt η (hη.trans (by rw [hLdef]; nlinarith only [hL1]))
  have hloc_r : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps MW,
      (∀ t ∈ Icc xc xh, ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) t‖ ≤ CL * a * ‖h‖) ∧
      ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖ ≤ CL * a * ‖h‖ := by
    intro h x hx
    have hpt : ∀ η : ℝ, |η| ≤ (MW + 1) * L →
        ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) (xof Ps innerC0 η)‖ ≤ CL * a * ‖h‖ := by
      intro η hη
      have hb := hLrB z hzr h η (by rw [hPs_Lr]; exact hη)
      rw [hPs_Lr, hSr_Lr, ← hΦ_Lr z hzΦ] at hb
      exact hb.trans (by
        have : CL_r ≤ CL := by rw [hCLdef]; linarith only [le_max_right CL_E CL_r]
        gcongr)
    constructor
    · intro t ht
      set η := innerC0 + Ps * (t - 1) with hηd
      have htx : t = xof Ps innerC0 η := by unfold xof; rw [hηd]; field_simp; ring
      have hη : |η| ≤ (MW + 1) * L := by
        rw [hxcdef, hxhdef] at ht; unfold xof at ht
        rw [abs_le]; constructor
        · have h1 : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by linarith only [ht.1]
          rw [div_le_iff₀ hPs0, hZdef] at h1; rw [hηd]; linarith only [h1, hL1]
        · have h1 : t - 1 ≤ (0 - innerC0) / Ps := by linarith only [ht.2]
          rw [le_div_iff₀ hPs0] at h1; rw [hηd]; nlinarith only [h1, hMW0, hL1]
      rw [htx]; exact hpt η hη
    · obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
      exact hpt η (hη.trans (by rw [hLdef]; nlinarith only [hL1]))
  -- Common algebraic simplification of the `burnlow_frame_local_at` prefactor to `C_frame * a ^ (D - 1)`
  have hpref_le : ∀ (CEY εS : ℝ), 0 ≤ CEY → CEY ≤ max CE CrHS * a ^ max DrHS 0 →
      0 ≤ εS → εS ≤ 1 →
      2 * Real.sqrt 2 * ((4 + 2 / ρ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) *
          (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
          (CEY + CE * Real.sqrt εS) ≤
      C_frame * a ^ (D - 1) := fun CEY εS hCEY0 hCEY_le hεS0 hεS1 => by
    rw [hCframedef, hCdiscBmax, hCdiscYmax, hCDmaxdef, hChotdef]
    exact burnlow_frame_pref_le ha1 hPs1 hρ0 hCPhi0 hCker hCK hCL0 hCE0 hCrHS0 hDdef
      hCEY0 hCEY_le hεS0 hεS1
  -- Local frame bound for `√E` on `obsStrip Ps MW`
  have hframe_E_MW : ∀ h : Lp ℂ 2 (ouMeasure a),
      frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip Ps MW,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ≤ C_frame * a ^ (D - 1) * ‖h‖ := by
    intro h
    refine ⟨(frameB_form_bound ha hν1 hν2.le hμ0 (by linarith only [hμ1, ha1]) hz8 hz0 hzs2
      (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1, fun x hx => ?_⟩
    obtain ⟨hx_Icc, hBx⟩ := hBx_strip x hx
    have hK := fun t ht => hm3 a ha_m3' z hzr ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_Icc t ht
    have hat := burnlow_frame_local_at Pr Pr.SE ha12 hν1 hν2.le rfl hμ0 hμ1 hPEc hρ0 hρ1
      hz8 hz0 hzr hW hCker (fun t ht0 ht1 => (hK t ht0).1 ht1)
      (fun t ht1 htx => (hK t (by linarith only [ht1])).2.1 ht1 htx)
      (fun t hxt => (hK t (by linarith only [hx_Icc.1, hxt])).2.2 hxt)
      HΦ hzΦ hPs0 hx_Icc hxc_lo hxc_lt hX₁_le hxh_half hxc1 hBx hE_lo
      (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
      hcoldE
      (fun t ht => by
        show Real.sqrt (Pr.E t) ^ 2 ≤ Ps ^ (-(40 : ℝ))
        rw [Real.sq_sqrt (Pr.hE0 t)]; exact hcoldE t ht)
      hCPhi0 hΦn hCE0 hEΦ hEΦE_op (by positivity) (fun h' => hloc_E h' x hx) hM₀0 hser0 hev0 hCK hHnz
      hHrat hε_rob hε_diff hεE_exp h
    have hCE_le : CE ≤ max CE CrHS * a ^ max DrHS 0 :=
      (le_max_left CE CrHS).trans
        (le_mul_of_one_le_right (le_trans hCE0 (le_max_left _ _))
          (Real.one_le_rpow ha1 (le_max_right _ _)))
    exact hat.trans (mul_le_mul_of_nonneg_right
      (hpref_le CE (Ps ^ (-(40 : ℝ))) hCE0 hCE_le (Real.rpow_nonneg hPs0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)))
      (norm_nonneg h))
  -- Local frame bound for `√r` on `obsStrip Ps MW`
  have hframe_r_MW : ∀ h : Lp ℂ 2 (ouMeasure a),
      frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.Sr hν0).op h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip Ps MW,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.Sr hν0).op h))) x‖ ≤ C_frame * a ^ (D - 1) * ‖h‖ := by
    intro h
    refine ⟨(frameB_form_bound ha hν1 hν2.le hμ0 (by linarith only [hμ1, ha1]) hz8 hz0 hzs2
      (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1, fun x hx => ?_⟩
    obtain ⟨hx_Icc, hBx⟩ := hBx_strip x hx
    have hK := fun t ht => hm3 a ha_m3' z hzr ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_Icc t ht
    have hat := burnlow_frame_local_at Pr (Pr.Sr hν0) ha12 hν1 hν2.le rfl hμ0 hμ1 hPEc hρ0 hρ1
      hz8 hz0 hzr hW hCker (fun t ht0 ht1 => (hK t ht0).1 ht1)
      (fun t ht1 htx => (hK t (by linarith only [ht1])).2.1 ht1 htx)
      (fun t hxt => (hK t (by linarith only [hx_Icc.1, hxt])).2.2 hxt)
      HΦ hzΦ hPs0 hx_Icc hxc_lo hxc_lt hX₁_le hxh_half hxc1 hBx hE_lo
      (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
      hcoldE hcoldr
      hCPhi0 hΦn hCE0 hEΦ hEΦr_op (by positivity) (fun h' => hloc_r h' x hx) hM₀0 hser0 hev0
      hCK hHnz hHrat hε_rob hε_diff hεr_exp h
    have hCr_le : CrHS * a ^ DrHS ≤ max CE CrHS * a ^ max DrHS 0 :=
      mul_le_mul (le_max_right CE CrHS)
        (Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _))
        (Real.rpow_nonneg ha.le _) (le_trans hCE0 (le_max_left _ _))
    exact hat.trans (mul_le_mul_of_nonneg_right
      (hpref_le (CrHS * a ^ DrHS) (Ps ^ (-(38 : ℝ))) (by positivity) hCr_le
        (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)))
      (norm_nonneg h))
  -- Reaction sampling `burnlowv4:sample`
  have hsample : ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((frameB ha hz8 hz0 ν Pr.μ).comp
        ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))))‖ ≤
      C_tot * a ^ D := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply]
    set V := frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h)) with hVdef
    have hV_mem : V ∈ formDomain ha := (hframe_E_MW h).1
    have hV_in : ∀ x ∈ Icc xlo_S xhi_S, ‖ouRep ha V x‖ ≤ (C_frame * a ^ (D - 1)) * ‖h‖ := by
      intro x hx
      have hx_strip : x ∈ R10.obsStrip Ps MW := by
        rw [R10.obsStrip_eq_Icc hPs0]
        refine ⟨max_le (hxlo_S_nonneg.trans hx.1) hx.1, hx.2⟩
      exact (hframe_E_MW h).2 x hx_strip
    have hV_norm : ‖V‖ ≤ ((4 + 2 / ρ) * CE) * ‖h‖ := by
      have h1 := norm_frameB_le ha1 hν1 hν2.le hμ0 hμ1 hρ0 (by linarith only [hρ1]) hz8 hz0 hzr
        (Φ z (Pr.SE.op h))
      have h2 : ‖Φ z (Pr.SE.op h)‖ ≤ CE * ‖h‖ :=
        (((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hΦE_norm (norm_nonneg h))
      exact h1.trans (by
        calc (4 + 2 / ρ) * ‖Φ z (Pr.SE.op h)‖ ≤ (4 + 2 / ρ) * (CE * ‖h‖) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 + 2 / ρ) * CE * ‖h‖ := by ring)
    have hsat := burnlow_sample_at Pr ha hν0 hV_mem (norm_nonneg h) hV_in hV_norm hr_out hmass_int hmass_eq
    refine hsat.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    have hmass_le : 2 * a * hermC a 0 ^ 2 ≤ 4 * a ^ 2 := by
      have h1 := two_mul_a_hermC_zero_sq_le ha
      have h2 : Real.sqrt a ≤ a ^ 2 := by
        have hs : Real.sqrt a ≤ a := (Real.sqrt_le_left ha.le).mpr (by nlinarith only [ha1])
        nlinarith only [hs, ha1]
      linarith only [h1, h2]
    have haD_sq : (a ^ (D - 1)) ^ 2 * a ^ 2 = (a ^ D) ^ 2 := by
      have ha_pos : 0 < a := ha
      rw [mul_comm, ← mul_pow, show a * a ^ (D - 1) = a ^ D from by
        rw [show a * a ^ (D - 1) = a ^ (1 : ℝ) * a ^ (D - 1) by rw [Real.rpow_one],
          ← Real.rpow_add ha_pos]; ring_nf]
    have haD_ge1 : 1 ≤ (a ^ D) ^ 2 := one_le_pow₀ (Real.one_le_rpow ha1 hD0)
    have hrad : (C_frame * a ^ (D - 1)) ^ 2 * (2 * a * hermC a 0 ^ 2) + ((4 + 2 / ρ) * CE) ^ 2 ≤
        (4 * C_frame ^ 2 + ((4 + 2 / ρ) * CE) ^ 2) * (a ^ D) ^ 2 := by
      have h1 : (C_frame * a ^ (D - 1)) ^ 2 * (2 * a * hermC a 0 ^ 2) ≤
          4 * C_frame ^ 2 * (a ^ D) ^ 2 := by
        calc (C_frame * a ^ (D - 1)) ^ 2 * (2 * a * hermC a 0 ^ 2)
            ≤ (C_frame * a ^ (D - 1)) ^ 2 * (4 * a ^ 2) := by gcongr
          _ = 4 * C_frame ^ 2 * ((a ^ (D - 1)) ^ 2 * a ^ 2) := by ring
          _ = 4 * C_frame ^ 2 * (a ^ D) ^ 2 := by rw [haD_sq]
      have h2 : ((4 + 2 / ρ) * CE) ^ 2 ≤ ((4 + 2 / ρ) * CE) ^ 2 * (a ^ D) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) haD_ge1
      linarith only [h1, h2]
    have hCsample_le : C_sample ≤ C_tot := by rw [hCtotdef]; linarith only [le_max_right C_frame C_sample]
    calc Real.sqrt ((C_frame * a ^ (D - 1)) ^ 2 * (2 * a * hermC a 0 ^ 2) + ((4 + 2 / ρ) * CE) ^ 2)
        ≤ Real.sqrt ((4 * C_frame ^ 2 + ((4 + 2 / ρ) * CE) ^ 2) * (a ^ D) ^ 2) :=
          Real.sqrt_le_sqrt hrad
      _ = C_sample * a ^ D := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg ha.le D), ← hCsampledef]
      _ ≤ C_tot * a ^ D := mul_le_mul_of_nonneg_right hCsample_le (Real.rpow_nonneg ha.le D)
  have hM_sub : R10.obsStrip Ps M ⊆ R10.obsStrip Ps MW :=
    R10.obsStrip_mono hPs1 (by rw [hMWdef]; linarith only [(le_max_left M KN).trans (le_max_left (max M KN) 400)])
  have hCframe_le : C_frame ≤ C_tot := by rw [hCtotdef]; linarith only [le_max_left C_frame C_sample]
  have haD1_le : a ^ (D - 1) ≤ a ^ D := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [])
  exact ⟨hz8, hz0, hzΓ, hzΦ, hbr,
    fun h => ⟨(hframe_E_MW h).1, fun x hx =>
      ((hframe_E_MW h).2 x (hM_sub hx)).trans (by gcongr)⟩,
    fun h => ⟨(hframe_r_MW h).1, fun x hx =>
      ((hframe_r_MW h).2 x (hM_sub hx)).trans (by gcongr)⟩,
    hsample⟩

end BurnLowFrameFamily

end ThermoBlowup.BurnRows
