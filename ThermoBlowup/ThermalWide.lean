/-
Copyright (c) 2026. All rights reserved.

**The thermal resolvent on the full region `greenV4:region` and Corollary `greenV4:bracket`.**

* `WideZ a z`: `Re z ≥ -ca`, `|z| ≥ (4c + 3)a` for some strip width `c ≥ 0`. On it
  `|z + 2an| ≥ (|z| + 2an)/2` and `Re z + |Im z| ≥ |z|/2`, which is all the thermal estimates use;
  `freeResolventW` is the Hermite-diagonal thermal inverse there (equal to `freeResolvent` on
  `Re z ≥ -a/8`), with rows, columns, point values and joint continuity of its conjugated kernel
  (`greenV4_scalar_thermal_wide`: the thermal half of Lemma `greenV4:scalar` for every strip width).
* The thermal kernel series `Γ̂_z(x, y) = ∑ₙ φₙ(x)φₙ(y)/(z + 2an)` and the symmetry
  `Γ̂_z(x, y) = \overline{Γ̂_{z̄}(y, x)}` (row = column for the thermal kernel).
* `greenV4_bracket_wide`: Corollary `greenV4:bracket` — the exact kernel
  `K̂(x, y) = G(x, y) - ∫_0^∞G(x, t)E(t)F(t, y)dt` (absolutely convergent), the global bound
  `|K̂| ≤ 6R^{-1/2} + 22‖E‖_∞R^{-3/2}` and the physical kernel `√(m(y)/m(x))K̂(x, y)`.
-/
import ThermoBlowup.KernelBracket
import ThermoBlowup.KernelJoint
import ThermoBlowup.SchurNorm
import ThermoBlowup.AgmonFrameK

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section WideThermal

variable {a : ℝ} {z : ℂ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The region `greenV4:region`** for a fixed strip width `c ≥ 0`: `Re z ≥ -ca`,
`|z| ≥ (4c + 3)a`. -/
def WideZ (a : ℝ) (z : ℂ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ -(c * a) ≤ z.re ∧ (4 * c + 3) * a ≤ ‖z‖

lemma WideZ.norm_pos (ha : 0 < a) (hw : WideZ a z) : 0 < ‖z‖ := by
  obtain ⟨c, hc, -, hR⟩ := hw
  have : 0 < (4 * c + 3) * a := by positivity
  linarith

lemma WideZ.ne_zero (ha : 0 < a) (hw : WideZ a z) : z ≠ 0 :=
  norm_pos_iff.mp (hw.norm_pos ha)

lemma WideZ.ge_three (ha : 0 < a) (hw : WideZ a z) : 3 * a ≤ ‖z‖ := by
  obtain ⟨c, hc, -, hR⟩ := hw
  have : 0 ≤ 4 * c * a := by positivity
  linarith

lemma WideZ.conj (hw : WideZ a z) : WideZ a (conj z) := by
  obtain ⟨c, hc, hre, hR⟩ := hw
  exact ⟨c, hc, by rwa [Complex.conj_re], by rwa [Complex.norm_conj]⟩

lemma WideZ.of_re (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hzR : 4 * a ≤ ‖z‖) : WideZ a z :=
  ⟨1 / 8, by norm_num, by linarith, by linarith⟩

/-- `Re z + |Im z| ≥ |z|/2` on the region. -/
lemma WideZ.strip (ha : 0 < a) (hw : WideZ a z) : ‖z‖ / 2 ≤ z.re + |z.im| := by
  obtain ⟨c, hc, hre, hR⟩ := hw
  have h := strip_ineq (by positivity : 0 ≤ c * a) hre
  have : 0 ≤ 3 * a := by positivity
  nlinarith

/-- **Sector geometry on the region**: `|z + 2an| ≥ (|z| + 2an)/2`. -/
lemma WideZ.den_lower (ha : 0 < a) (hw : WideZ a z) (n : ℕ) :
    (‖z‖ + 2 * a * n) / 2 ≤ ‖z + 2 * a * n‖ := by
  obtain ⟨c, hc, hre, hR⟩ := hw
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ‖z + 2 * a * (n : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 4 * a * n * z.re + 4 * a ^ 2 * n ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have h2 : 4 * a * n * (-(c * a)) ≤ 4 * a * n * z.re :=
    mul_le_mul_of_nonneg_left hre (by positivity)
  have h4c : 4 * c * a ≤ ‖z‖ := by nlinarith
  have h3 : 4 * a * n * (c * a) ≤ a * n * ‖z‖ := by
    have := mul_le_mul_of_nonneg_left h4c (by positivity : (0 : ℝ) ≤ a * n)
    nlinarith
  have h5 : ((‖z‖ + 2 * a * n) / 2) ^ 2 ≤ ‖z + 2 * a * (n : ℂ)‖ ^ 2 := by
    rw [h1]; nlinarith [sq_nonneg (a * n - ‖z‖ / 3), sq_nonneg ‖z‖, norm_nonneg z]
  have hpos : 0 ≤ (‖z‖ + 2 * a * n) / 2 := by positivity
  exact (pow_le_pow_iff_left₀ hpos (norm_nonneg _) two_ne_zero).mp h5

lemma WideZ.den_ge (ha : 0 < a) (hw : WideZ a z) (n : ℕ) :
    ‖z‖ / 2 + a * n ≤ ‖z + 2 * a * n‖ := by
  have := hw.den_lower ha n; linarith

lemma WideZ.den_pos (ha : 0 < a) (hw : WideZ a z) (n : ℕ) : 0 < ‖z + 2 * a * n‖ := by
  have h1 := hw.den_ge ha n
  have h2 := hw.norm_pos ha
  have h3 : (0 : ℝ) ≤ a * n := by positivity
  linarith

lemma WideZ.resCoeff_mul (ha : 0 < a) (hw : WideZ a z) (n : ℕ) :
    (z + 2 * a * n) * resCoeff a z n = 1 := by
  have h := hw.den_pos ha n
  have hne : z + 2 * a * (n : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact lt_irrefl _ h
  exact mul_inv_cancel₀ hne

lemma WideZ.resCoeff_le (ha : 0 < a) (hw : WideZ a z) (n : ℕ) :
    ‖resCoeff a z n‖ ≤ 2 / ‖z‖ := by
  rw [norm_resCoeff]
  have h1 := hw.den_ge ha n
  have h2 := hw.norm_pos ha
  have h3 : (0 : ℝ) ≤ a * n := by positivity
  rw [inv_le_comm₀ (hw.den_pos ha n) (by positivity), inv_div]
  linarith

lemma WideZ.dilDiag_le (ha : 0 < a) (hw : WideZ a z) (n : ℕ) : ‖dilDiag a z n‖ ≤ 2 / a := by
  have hw' := hw.den_pos ha n
  have h1 := hw.den_ge ha n
  have h2 := hw.norm_pos ha
  rw [dilDiag, norm_mul, norm_resCoeff, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
    ← div_eq_mul_inv, div_le_div_iff₀ hw' ha]
  nlinarith

/-- **The free thermal resolvent on the region `greenV4:region`**: `Γ_zhₙ = hₙ/(z + 2an)`. -/
noncomputable def freeResolventW (ha : 0 < a) (hw : WideZ a z) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  hermOp ha (lpDiag (resCoeff a z) (2 / ‖z‖) (by positivity) (hw.resCoeff_le ha))


/-- On the old region the wide resolvent is the free resolvent. -/
lemma freeResolventW_eq (ha : 0 < a) (hw : WideZ a z) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    freeResolventW ha hw = freeResolvent ha hz hz0 := rfl

theorem freeResolventW_hermite (ha : 0 < a) (hw : WideZ a z) (n : ℕ) :
    freeResolventW ha hw (hermiteBasis ha n) = resCoeff a z n • hermiteBasis ha n := by
  rw [freeResolventW, hermOp_basis, lpDiag_single, map_smul, HilbertBasis.repr_symm_single]

lemma repr_freeResolventW (ha : 0 < a) (hw : WideZ a z) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (freeResolventW ha hw u) : ℕ → ℂ) n =
      resCoeff a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [freeResolventW, repr_hermOp, lpDiag_apply]

theorem norm_freeResolventW_le (ha : 0 < a) (hw : WideZ a z) :
    ‖freeResolventW ha hw‖ ≤ 2 / ‖z‖ :=
  (norm_hermOp_le ha _).trans (lpDiag_norm_le (resCoeff a z) (2 / ‖z‖) (by positivity)
    (hw.resCoeff_le ha))

theorem freeResolventW_mem_ouDomain (ha : 0 < a) (hw : WideZ a z) (u : 𝓗) :
    freeResolventW ha hw u ∈ ouDomain ha := by
  show Memℓp _ 2
  have hb : ∀ n : ℕ, ‖(2 * a * n : ℂ) * resCoeff a z n‖ ≤ 2 := by
    intro n
    have h := hw.dilDiag_le ha n
    have e : (2 * a * n : ℂ) * resCoeff a z n = (a : ℂ) * dilDiag a z n := by
      rw [dilDiag]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    calc a * ‖dilDiag a z n‖ ≤ a * (2 / a) := mul_le_mul_of_nonneg_left h ha.le
      _ = 2 := by field_simp
  have := memℓp_weight hb ((hermiteBasis ha).repr u)
  convert this using 1
  funext n
  rw [repr_freeResolventW]; ring

/-- `(z - 𝒜₁)Γ_z = I` on the region. -/
theorem resolventW_right_inverse (ha : 0 < a) (hw : WideZ a z) (u : 𝓗) :
    z • freeResolventW ha hw u - ouGen ha ⟨_, freeResolventW_mem_ouDomain ha hw u⟩ = u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have h1 := hw.resCoeff_mul ha n
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_ouGen, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  simp only [repr_freeResolventW]
  linear_combination ((hermiteBasis ha).repr u : ℕ → ℂ) n * h1

/-- `Γ_z(z - 𝒜₁) = I` on the domain. -/
theorem resolventW_left_inverse (ha : 0 < a) (hw : WideZ a z) (u : ouDomain ha) :
    freeResolventW ha hw (z • (u : 𝓗) - ouGen ha u) = u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have h1 := hw.resCoeff_mul ha n
  rw [repr_freeResolventW, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_ouGen, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination ((hermiteBasis ha).repr u : ℕ → ℂ) n * h1

/-- **The adjoint of the thermal resolvent on the region**: `Γ_z* = Γ_{z̄}`. -/
theorem adjoint_freeResolventW (ha : 0 < a) (hw : WideZ a z) :
    ContinuousLinearMap.adjoint (freeResolventW ha hw) = freeResolventW ha hw.conj := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [inner_eq_tsum_repr ha, inner_eq_tsum_repr ha]
  congr 1; funext n
  rw [repr_freeResolventW, repr_freeResolventW, map_mul]
  have e : conj (resCoeff a (conj z) n) = resCoeff a z n := by
    simp only [resCoeff, map_inv₀, map_add, map_mul, Complex.conj_conj, map_ofNat,
      map_natCast, Complex.conj_ofReal]
  rw [e]; ring

/-- `D(Γ_zg) ≤ ‖g‖²/|z|` on the region. -/
theorem formNormSq_freeResolventW_le (ha : 0 < a) (hw : WideZ a z) (g : 𝓗) :
    formNormSq ha (freeResolventW ha hw g) ≤ 1 / ‖z‖ * ‖g‖ ^ 2 := by
  have hzn : 0 < ‖z‖ := hw.norm_pos ha
  rw [norm_sq_eq_tsum_repr ha, ← tsum_mul_left, formNormSq]
  have hterm : ∀ n : ℕ,
      2 * a * n * ‖((hermiteBasis ha).repr (freeResolventW ha hw g) : ℕ → ℂ) n‖ ^ 2 ≤
        1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    rw [repr_freeResolventW, norm_mul, mul_pow]
    have hX : 0 ≤ ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by positivity
    have hden := hw.den_ge ha n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos' : 0 < ‖z‖ / 2 + a * n := by positivity
    have h1 : ‖resCoeff a z n‖ ≤ (‖z‖ / 2 + a * n)⁻¹ := by
      rw [norm_resCoeff]; exact inv_anti₀ hpos' hden
    have h2 : ‖resCoeff a z n‖ ^ 2 ≤ ((‖z‖ / 2 + a * n)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 2 * a * n * ((‖z‖ / 2 + a * n)⁻¹) ^ 2 ≤ 1 / ‖z‖ := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hzn]
      nlinarith [sq_nonneg (‖z‖ / 2 - a * n)]
    calc 2 * a * n * (‖resCoeff a z n‖ ^ 2 * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2)
        = (2 * a * n * ‖resCoeff a z n‖ ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
          ring
      _ ≤ (2 * a * n * ((‖z‖ / 2 + a * n)⁻¹) ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
          gcongr
      _ ≤ 1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 hX
  have hs : Summable fun n => 1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
    (summable_repr_sq ha g).mul_left _
  exact (Summable.of_nonneg_of_le (fun n => by positivity) hterm hs).tsum_le_tsum hterm hs

/-- **The rows of the conjugated thermal kernel on the region**:
`‖Γ̂_z(x, ·)‖⁴ ≤ 16/|z|³ + 32a/|z|⁴`. -/
theorem freeResolventW_kernel_row (ha : 0 < a) (hw : WideZ a z) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (freeResolventW ha hw g) x = inner ℂ k g := by
  have hzn : 0 < ‖z‖ := hw.norm_pos ha
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (freeResolventW ha hw)
    (freeResolventW_mem_ouDomain ha hw) (norm_freeResolventW_le ha hw)
    (by positivity : (0 : ℝ) ≤ 1 / ‖z‖) (formNormSq_freeResolventW_le ha hw) hx
  refine ⟨k, hk.trans (le_of_eq ?_), hkg⟩
  field_simp
  ring

/-- **The columns of the conjugated thermal kernel on the region**. -/
theorem freeResolventW_kernel_col (ha : 0 < a) (hw : WideZ a z) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y =
        inner ℂ k g := by
  rw [adjoint_freeResolventW]
  obtain ⟨k, hk, hkg⟩ := freeResolventW_kernel_row ha hw.conj hy
  refine ⟨k, ?_, hkg⟩
  simpa using hk

/-- **The dual estimate of the thermal adjoint on the region**. -/
theorem green_thermal_dualW (ha : 0 < a) (hw : WideZ a z) (v : 𝓗) :
    ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolventW ha hw) v‖ ^ 2 +
      formNormSq ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) v) ≤
        2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)‖ := by
  rw [adjoint_freeResolventW]
  set w := freeResolventW ha hw.conj v with hwdef
  have hwm : w ∈ ouDomain ha := freeResolventW_mem_ouDomain ha _ v
  have hrinv : conj z • w - ouGen ha ⟨w, hwm⟩ = v := resolventW_right_inverse ha hw.conj v
  have hD := inner_neg_ouGen_self ha ⟨w, hwm⟩
  have hD' : inner ℂ (ouGen ha ⟨w, hwm⟩) w = -((formNormSq ha w : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← neg_neg (ouGen ha ⟨w, hwm⟩), inner_neg_right, map_neg]
    have e : inner ℂ w (-ouGen ha ⟨w, hwm⟩) = ((formNormSq ha w : ℝ) : ℂ) := hD
    rw [e, Complex.conj_ofReal]
  set S : ℝ := ‖w‖ ^ 2 with hS
  set D := formNormSq ha w with hDdef
  have hS0 : 0 ≤ S := by positivity
  have hD0 : 0 ≤ D := formNormSq_nonneg' ha w
  have hZ : inner ℂ v w = z * (S : ℂ) + (D : ℂ) := by
    rw [← hrinv, inner_sub_left, inner_smul_left, Complex.conj_conj, inner_self_ofReal, hD']
    ring
  have hZr : (inner ℂ v w).re = z.re * S + D := by rw [hZ]; simp [Complex.mul_re]
  have hZi : (inner ℂ v w).im = z.im * S := by rw [hZ]; simp [Complex.mul_im]
  have hstrip := hw.strip ha
  have h1 : ‖z‖ / 2 * S ≤ (z.re + |z.im|) * S := mul_le_mul_of_nonneg_right hstrip hS0
  have h3 : |z.im| * S = |z.im * S| := by rw [abs_mul, abs_of_nonneg hS0]
  have hri : |(inner ℂ v w).re| + |(inner ℂ v w).im| ≤ 2 * ‖inner ℂ v w‖ := by
    linarith only [Complex.abs_re_le_norm (inner ℂ v w), Complex.abs_im_le_norm (inner ℂ v w)]
  have h4 : z.re * S + D ≤ |(inner ℂ v w).re| := by rw [← hZr]; exact le_abs_self _
  have h5 : |z.im * S| = |(inner ℂ v w).im| := by rw [hZi]
  linarith

/-- **The point values of the conjugated thermal kernel on the region**: the column representer
lies in the form domain and `|G(x, y)|⁸ ≤ 2¹⁹/R⁴`. -/
theorem green_thermal_point_kernelW (ha : 0 < a) (hw : WideZ a z) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y =
        inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      formNormSq ha j ^ 2 ≤ 256 / ‖z‖ ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ^ 8 ≤ 2 ^ 19 / ‖z‖ ^ 4 := by
  have hzpos : 0 < ‖z‖ := hw.norm_pos ha
  have haR : a ≤ ‖z‖ := by linarith [hw.ge_three ha]
  have hmem : ∀ v, ContinuousLinearMap.adjoint (freeResolventW ha hw) v ∈ ouDomain ha := by
    intro v; rw [adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ v
  have hα : ∀ v, formNormSq ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) v) ≤
      2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)‖ := by
    intro v
    have := green_thermal_dualW ha hw v
    have h0 : 0 ≤ ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolventW ha hw) v‖ ^ 2 := by
      positivity
    linarith
  have hβ : ∀ v, ‖ContinuousLinearMap.adjoint (freeResolventW ha hw) v‖ ^ 2 ≤
      4 / ‖z‖ * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)‖ := by
    intro v
    have := green_thermal_dualW ha hw v
    have h0 := formNormSq_nonneg' ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
    nlinarith
  obtain ⟨j, hj4, hjg⟩ := freeResolventW_kernel_col ha hw hy
  obtain ⟨hjf, hjD⟩ := dual_column_energy ha _ hmem (by norm_num) (by positivity) hα hβ hy hjg
  have hD2 : formNormSq ha j ^ 2 ≤ 256 / ‖z‖ := by
    refine hjD.trans ?_
    calc 4 * 2 ^ 2 * (4 / ‖z‖) * (2 + a / 2 * (4 / ‖z‖)) ≤ 4 * 2 ^ 2 * (4 / ‖z‖) * 4 := by
          gcongr
          rw [show a / 2 * (4 / ‖z‖) = 2 * (a / ‖z‖) by ring]
          have := div_le_one_of_le₀ haR hzpos.le
          linarith
      _ = 256 / ‖z‖ := by ring
  have hJ : (‖j‖ ^ 2) ^ 2 ≤ 48 / ‖z‖ ^ 3 := by
    have e : (‖j‖ ^ 2) ^ 2 = ‖j‖ ^ 4 := by ring
    rw [e]
    refine hj4.trans ?_
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e2 : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e2]; linarith
  refine ⟨j, hjf, hjg, hj4, hD2, fun x hx => ?_⟩
  have hP := conjRep_pow_four_le_form ha hjf hx
  have := point_arith hzpos haR ha.le (by positivity) (formNormSq_nonneg' ha j) (by positivity)
    (by norm_num) (by norm_num) hJ hD2 hP
  calc ‖conjRep ha j x‖ ^ 8 = (‖conjRep ha j x‖ ^ 4) ^ 2 := by ring
    _ ≤ _ := this
    _ ≤ 2 ^ 19 / ‖z‖ ^ 4 := by gcongr; norm_num

/-- **The thermal kernel on the region is jointly continuous on `[0, ∞)²`**. -/
theorem green_thermal_kernel_continuousW (ha : 0 < a) (hw : WideZ a z) :
    ∃ j : ℝ → Lp ℂ 2 (ouMeasure a), (∀ y, 0 ≤ y → ∀ g,
        conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y =
          inner ℂ (j y) g) ∧
      ContinuousOn (fun p : ℝ × ℝ => conjRep ha (j p.2) p.1) (Ici 0 ×ˢ Ici 0) := by
  have hzpos : 0 < ‖z‖ := hw.norm_pos ha
  have hmem : ∀ v, ContinuousLinearMap.adjoint (freeResolventW ha hw) v ∈ ouDomain ha := by
    intro v; rw [adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ v
  have hα : ∀ v, formNormSq ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) v) ≤
      2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)‖ := by
    intro v
    have := green_thermal_dualW ha hw v
    have h0 : 0 ≤ ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolventW ha hw) v‖ ^ 2 := by
      positivity
    linarith
  have hβ : ∀ v, ‖ContinuousLinearMap.adjoint (freeResolventW ha hw) v‖ ^ 2 ≤
      4 / ‖z‖ * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)‖ := by
    intro v
    have := green_thermal_dualW ha hw v
    have h0 := formNormSq_nonneg' ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) v)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
    nlinarith
  have hcol := fun (y : ℝ) (hy : 0 ≤ y) => freeResolventW_kernel_col ha hw hy
  choose! j _ hjg using hcol
  exact ⟨j, hjg, kernel_continuousOn ha _ hmem (by norm_num) (by positivity) hα hβ j hjg⟩

end WideThermal


/-! ### The Hermite series of the thermal kernel and its symmetry -/

section ThermalSeries

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `φₙ = √m hₙ`, the conjugated Hermite functions. -/
noncomputable def hermPhi (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.exp (-(a * x ^ 2) / 4) * hermFun a n x

lemma hermiteBasis_mem_formDomain (ha : 0 < a) (n : ℕ) : (hermiteBasis ha n : 𝓗) ∈ formDomain ha :=
  mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha n⟩

lemma conjRep_hermiteBasis (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    conjRep ha (hermiteBasis ha n) x = (hermPhi a n x : ℂ) := by
  have h := AgmonScalar.ouRep_sum_hermite ha {n} (fun _ => (1 : ℂ)) hx
  simp only [Finset.sum_singleton, one_smul, one_mul] at h
  unfold conjRep hermPhi; rw [h]; push_cast; ring

/-- **The Hermite coefficients of a thermal column**: `⟨hₙ, j_y⟩ = φₙ(y)/(z + 2an)`. -/
lemma thermal_col_repr (ha : 0 < a) {z : ℂ} (hw : WideZ a z) {y : ℝ} (hy : 0 ≤ y) {j : 𝓗}
    (hj : ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y = inner ℂ j g)
    (n : ℕ) : ((hermiteBasis ha).repr j : ℕ → ℂ) n = resCoeff a z n * (hermPhi a n y : ℂ) := by
  rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, ← hj, adjoint_freeResolventW,
    freeResolventW_hermite, conjRep_smul_of_mem ha _ (hermiteBasis_mem_formDomain ha n)
      (mem_formDomain_of_ouDomain ha
        ⟨_, (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha n)⟩) hy,
    conjRep_hermiteBasis ha n hy, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [resCoeff, map_inv₀, map_add, map_mul, Complex.conj_conj, map_ofNat,
    map_natCast, Complex.conj_ofReal]

/-- **The thermal kernel series**: `Γ̂_z(x, y) = ∑ₙ φₙ(x)φₙ(y)/(z + 2an)` (limit of the partial
sums), for the column representer `j_y` of `Γ_z`. -/
lemma thermal_kernel_series (ha : 0 < a) {z : ℂ} (hw : WideZ a z) {y : ℝ} (hy : 0 ≤ y) {j : 𝓗}
    (hj : ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y = inner ℂ j g)
    (hjf : j ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      resCoeff a z k * ((hermPhi a k x * hermPhi a k y : ℝ) : ℂ)) atTop (𝓝 (conjRep ha j x)) := by
  have h := (tendsto_partial_sum ha hjf hx).const_mul ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ)
  unfold conjRep
  refine Filter.Tendsto.congr (fun N => ?_) h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [thermal_col_repr ha hw hy hj k]
  unfold hermPhi; push_cast; ring

/-- **The symmetry of the conjugated thermal kernel**: `Γ̂_z(x, y) = \overline{Γ̂_{z̄}(y, x)}`; i.e.
the column of `Γ_z` at `y`, evaluated at `x`, is the conjugate of the row of `Γ_z` at `x` (the
column of `Γ_{z̄}` at `x`), evaluated at `y`. -/
theorem thermal_kernel_symm (ha : 0 < a) {z : ℂ} (hw : WideZ a z) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) {j j' : 𝓗}
    (hj : ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw) g) y = inner ℂ j g)
    (hjf : j ∈ formDomain ha)
    (hj' : ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha hw.conj) g) x =
      inner ℂ j' g) (hj'f : j' ∈ formDomain ha) :
    conjRep ha j x = conj (conjRep ha j' y) := by
  have h1 := thermal_kernel_series ha hw hy hj hjf hx
  have h2 := thermal_kernel_series ha hw.conj hx hj' hj'f hy
  have h3 := (Complex.continuous_conj.tendsto _).comp h2
  refine tendsto_nhds_unique h1 (Filter.Tendsto.congr (fun N => ?_) h3)
  simp only [Function.comp, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e : conj (resCoeff a (conj z) k) = resCoeff a z k := by
    simp only [resCoeff, map_inv₀, map_add, map_mul, Complex.conj_conj, map_ofNat,
      map_natCast, Complex.conj_ofReal]
  rw [e]; ring

lemma freeResolventW_congr (ha : 0 < a) {z z' : ℂ} (h : z = z') (hw : WideZ a z)
    (hw' : WideZ a z') : freeResolventW ha hw = freeResolventW ha hw' := by
  subst h; rfl

/-- `(Γ_{z̄})* = Γ_z`. -/
lemma adjoint_conj_freeResolventW (ha : 0 < a) {z : ℂ} (hw : WideZ a z) :
    ContinuousLinearMap.adjoint (freeResolventW ha hw.conj) = freeResolventW ha hw := by
  rw [adjoint_freeResolventW]; exact freeResolventW_congr ha (Complex.conj_conj z) _ _

/-- The integrand of the kernel identity `⟨j, g⟩ = ∫_0^∞ \overline{√m ĵ}√m g` is integrable. -/
lemma inner_integrand_integrableOn (ha : 0 < a) {j : 𝓗} (hj : j ∈ formDomain ha) (g : 𝓗) :
    IntegrableOn (fun x => conj (conjRep ha j x) * ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * g x))
      (Ioi 0) := by
  have h0 := L2.integrable_inner (𝕜 := ℂ) j g
  have h : Integrable (fun x => (ENNReal.ofReal (ouW a x)).toReal •
      inner ℂ ((j : ℝ → ℂ) x) ((g : ℝ → ℂ) x)) (volume.restrict (Ioi 0)) :=
    (integrable_withDensity_iff_integrable_smul' (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp h0
  obtain ⟨-, hae, -⟩ := ouRep_spec ha hj
  have hae' := ae_restrict_of_ae_ouMeasure hae
  refine h.congr ?_
  filter_upwards [hae'] with x hx
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, hx, RCLike.inner_apply, conjRep, map_mul,
    Complex.conj_ofReal, Complex.real_smul, ← exp_quarter_sq]
  push_cast; ring

end ThermalSeries


/-! ### The scalar bracket kernel on the full region -/

section WideBracket

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- Representers are unique. -/
lemma rep_unique {j j' : 𝓗} (h : ∀ g, inner ℂ j g = inner ℂ j' g) : j = j' :=
  ext_inner_right ℂ h

set_option maxHeartbeats 4000000 in
/-- **Corollary `greenV4:bracket`, the exact kernel** on the region `greenV4:region`
(`Re z ≥ -ca`, `R = |z| ≥ (4c + 3)a`, no bound on `sup E`): for the columns `J^K_y`, `J^Γ_t`,
`J^Φ_y` of `𝒦_z = Γ_z(I - EΦ_z)`, `Γ_z`, `Φ_z` (`√m(y)(A*g)^(y) = ⟨J_y, g⟩`), the conjugated
kernels `K̂(x, y) = √m(x)Ĵ^K_y(x)`, `G(x, t) = √m(x)Ĵ^Γ_t(x)`, `F(t, y) = √m(t)Ĵ^Φ_y(t)` satisfy
`K̂(x, y) = G(x, y) - ∫_0^∞ G(x, t)E(t)F(t, y)dt` with an absolutely convergent integral. -/
theorem green_bracket_formula (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ)
    (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE) {JK JΓ JΦ : ℝ → 𝓗}
    (hJK : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint
      (freeResolventW ha ⟨c, hc, hzre, hzR⟩ - (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp
        ((mulOp E hE hKE0 hKE).comp Φ)) g) y = inner ℂ (JK y) g)
    (hJΓ : ∀ t, 0 ≤ t → ∀ g, conjRep ha (ContinuousLinearMap.adjoint
      (freeResolventW ha ⟨c, hc, hzre, hzR⟩) g) t = inner ℂ (JΓ t) g)
    (hJΦ : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (JΦ y) g)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t => conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t) (Ioi 0) ∧
    conjRep ha (JK y) x = conjRep ha (JΓ y) x -
      ∫ t in Ioi 0, conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t := by
  set hw : WideZ a z := ⟨c, hc, hzre, hzR⟩ with hwdef
  set Γ := freeResolventW ha hw with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  -- the column representers lie in the form domain
  have hΓf : ∀ t, 0 ≤ t → JΓ t ∈ formDomain ha := by
    intro t ht
    obtain ⟨j, hjf, hjg, -⟩ := green_thermal_point_kernelW ha hw ht
    have : JΓ t = j := rep_unique fun g => by rw [← hJΓ t ht g, hjg g]
    rw [this]; exact hjf
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hΦf : JΦ y ∈ formDomain ha := by
    obtain ⟨j, hjf, hjg, -⟩ := green_fuel_point_kernel (hν1 := hν1) (hν2 := hν2) (hV := hV)
      (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ hy
    have : JΦ y = j := rep_unique fun g => by rw [← hJΦ y hy g, hjg g]
    rw [this]; exact hjf
  -- the row of `Γ_z` at `x`: the column of `Γ_{z̄}` at `x`
  obtain ⟨j', hj'f, hj'g, -⟩ := green_thermal_point_kernelW ha hw.conj hx
  have hrow : ∀ g, conjRep ha (Γ g) x = inner ℂ j' g := by
    intro g; rw [← hj'g, adjoint_conj_freeResolventW]
  -- the column of the bracket
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ g
  have hΓm : ∀ g, Γ g ∈ ouDomain ha := freeResolventW_mem_ouDomain ha hw
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  have hJKeq : JK y = JΓ y - Γ (M (JΦ y)) := by
    refine rep_unique fun g => ?_
    have h1 := hΓadj g
    have h2 := hΦadj (M (ContinuousLinearMap.adjoint Γ g))
    rw [← hJK y hy g, hadj, conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, h1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).sub_mem h1 h2⟩) hy, hJΓ y hy, hJΦ y hy,
      inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, inner_mulOp]
  have hΓuf : Γ (M (JΦ y)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓm _⟩
  have hKval : conjRep ha (JK y) x = conjRep ha (JΓ y) x - conjRep ha (Γ (M (JΦ y))) x := by
    rw [hJKeq]
    exact conjRep_sub_of_mem ha (hΓf y hy) hΓuf (by rw [← hJKeq]; exact
      (by
        obtain ⟨j, hjf, hjg, -⟩ := green_thermal_point_kernelW ha hw hy
        have : JΓ y - Γ (M (JΦ y)) ∈ formDomain ha := by
          rw [sub_eq_add_neg, ← neg_one_smul ℂ (Γ (M (JΦ y)))]
          exact add_mem_formDomain ha (hΓf y hy)
            (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hΓm _)⟩)
        rw [hJKeq]; exact this)) hx
  -- the integral form of the composition
  have hint := inner_integrand_integrableOn ha hj'f (M (JΦ y))
  have hrepr := inner_eq_integral_conjRep ha hj'f (M (JΦ y))
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      conj (conjRep ha j' t) * ((Real.exp (-(a * t ^ 2) / 4) : ℂ) * (M (JΦ y) : ℝ → ℂ) t) =
        conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t := by
    have h1 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) E hE hKE0 hKE (JΦ y))
    obtain ⟨-, h2, -⟩ := ouRep_spec ha hΦf
    have h2' := ae_restrict_of_ae_ouMeasure h2
    filter_upwards [h1, h2', ae_restrict_mem measurableSet_Ioi] with t ht1 ht2 ht3
    have hsym := thermal_kernel_symm ha hw hx (le_of_lt ht3) (hJΓ t (le_of_lt ht3))
      (hΓf t (le_of_lt ht3)) hj'g hj'f
    have e1 : (M (JΦ y) : ℝ → ℂ) t = (E t : ℂ) * ouRep ha (JΦ y) t := by
      rw [hMdef]; rw [ht1, ht2]
    rw [e1, hsym]
    unfold conjRep; ring
  refine ⟨hint.congr hae, ?_⟩
  rw [hKval, hrow, hrepr, integral_congr_ae hae]


/-- The arithmetic of the bracket bound: `A + K_EBC ≤ 6R^{-1/2} + 22K_ER^{-3/2}`. -/
lemma bracket_arith {A B C R KE : ℝ} (hR : 0 < R) (haR : a ≤ R) (ha : 0 < a) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA8 : A ^ 8 ≤ 2 ^ 19 / R ^ 4)
    (hB4 : B ^ 4 ≤ 16 / R ^ 3 + 32 * a / R ^ 4) (hC4 : C ^ 4 ≤ 4096 / R ^ 3 + 512 * a / R ^ 4)
    (hKE : 0 ≤ KE) : A + KE * B * C ≤ 6 / √R + 22 * KE / (R * √R) := by
  set s := √R with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hR
  have hss : s ^ 2 = R := Real.sq_sqrt hR.le
  have hR4 : R ^ 4 = s ^ 8 := by rw [← hss]; ring
  have hR3 : R ^ 3 = s ^ 6 := by rw [← hss]; ring
  -- `A ≤ 6/s`
  have hA' : A * s ≤ 6 := by
    have h1 : (A * s) ^ 8 ≤ 6 ^ 8 := by
      have e : (A * s) ^ 8 = A ^ 8 * s ^ 8 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hA8 (by positivity : (0 : ℝ) ≤ s ^ 8)
      rw [hR4, div_mul_cancel₀ _ (by positivity)] at this
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h1
  -- `B⁴ ≤ 48/s⁶`, `C⁴ ≤ 4608/s⁶`
  have haR' : a / R ^ 4 ≤ 1 / R ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : a * R ^ 3 ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right haR (by positivity)
    nlinarith
  have hB' : B ^ 4 ≤ 48 / s ^ 6 := by
    have : B ^ 4 ≤ 48 / R ^ 3 := by
      have e : (48 : ℝ) / R ^ 3 = 16 / R ^ 3 + 32 * (1 / R ^ 3) := by ring
      have e2 : 32 * a / R ^ 4 = 32 * (a / R ^ 4) := by ring
      rw [e]; rw [e2] at hB4; linarith
    rwa [hR3] at this
  have hC' : C ^ 4 ≤ 4608 / s ^ 6 := by
    have : C ^ 4 ≤ 4608 / R ^ 3 := by
      have e : (4608 : ℝ) / R ^ 3 = 4096 / R ^ 3 + 512 * (1 / R ^ 3) := by ring
      have e2 : 512 * a / R ^ 4 = 512 * (a / R ^ 4) := by ring
      rw [e]; rw [e2] at hC4; linarith
    rwa [hR3] at this
  have hBC : B * C * s ^ 3 ≤ 22 := by
    have h1 : (B * C * s ^ 3) ^ 4 ≤ 22 ^ 4 := by
      have e : (B * C * s ^ 3) ^ 4 = (B ^ 4 * s ^ 6) * (C ^ 4 * s ^ 6) := by ring
      rw [e]
      have h2 : B ^ 4 * s ^ 6 ≤ 48 := by
        have := mul_le_mul_of_nonneg_right hB' (by positivity : (0 : ℝ) ≤ s ^ 6)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      have h3 : C ^ 4 * s ^ 6 ≤ 4608 := by
        have := mul_le_mul_of_nonneg_right hC' (by positivity : (0 : ℝ) ≤ s ^ 6)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      calc (B ^ 4 * s ^ 6) * (C ^ 4 * s ^ 6) ≤ 48 * 4608 :=
            mul_le_mul h2 h3 (by positivity) (by norm_num)
        _ ≤ 22 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h1
  have hRs : R * √R = s ^ 3 := by rw [← hs, ← hss]; ring
  rw [hRs]
  have e1 : A ≤ 6 / s := by rw [le_div_iff₀ hs0]; exact hA'
  have e2 : KE * B * C ≤ 22 * KE / s ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hBC hKE
    nlinarith
  linarith

/-- `e^{a(x² - y²)/4} = √(m(y)/m(x))`. -/
lemma exp_eq_sqrt_ouW_ratio (a x y : ℝ) :
    Real.exp (a * (x ^ 2 - y ^ 2) / 4) = √(ouW a y / ouW a x) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by unfold ouW; positivity) (Real.exp_pos _).le,
    ← Real.exp_add, ouW, ouW, ← Real.exp_sub]
  congr 1; ring

set_option maxHeartbeats 8000000 in
/-- **Corollary `greenV4:bracket`** on the region `greenV4:region` (`Re z ≥ -ca`,
`R = |z| ≥ (4c + 3)a`, `V ≤ μ ≤ a`, any measurable `E` with `|E| ≤ K_E`): the bounded operator
`𝒦_z = Γ_z(I - EΦ_z)` has column representers `J^K_y` in the form domain, its conjugated kernel
`K̂(x, y) = √m(x)Ĵ^K_y(x)` is exactly `G(x, y) - ∫_0^∞ G(x, t)E(t)F(t, y)dt` (absolutely
convergent; `G`, `F` the conjugated thermal and fuel kernels), it satisfies globally
`|K̂(x, y)| ≤ 6R^{-1/2} + 22K_ER^{-3/2}` (so `≤ max(6, 22C_E)(R^{-1/2} + P²R^{-3/2})` when
`K_E ≤ C_EP²`), and the physical kernel against `dy` is
`K^{phys}(x, y) = √(m(y)/m(x))K̂(x, y)`: `(𝒦_z*g)(y) = m(y)⁻¹∫_0^∞\overline{K^{phys}(t, y)}g(t)m(t)dt`. -/
theorem greenV4_bracket_wide (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ)
    (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE) :
    ∃ JK JΓ JΦ : ℝ → 𝓗,
      (∀ y, 0 ≤ y → JK y ∈ formDomain ha ∧ ∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (freeResolventW ha ⟨c, hc, hzre, hzR⟩ - (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp
          ((mulOp E hE hKE0 hKE).comp Φ)) g) y = inner ℂ (JK y) g) ∧
      (∀ t, 0 ≤ t → ∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (freeResolventW ha ⟨c, hc, hzre, hzR⟩) g) t = inner ℂ (JΓ t) g) ∧
      (∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (JΦ y) g) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y →
        IntegrableOn (fun t => conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t) (Ioi 0) ∧
        conjRep ha (JK y) x = conjRep ha (JΓ y) x -
          ∫ t in Ioi 0, conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t ∧
        ‖conjRep ha (JK y) x‖ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) ∧
        (∀ CE P : ℝ, 0 ≤ CE → KE ≤ CE * P ^ 2 →
          ‖conjRep ha (JK y) x‖ ≤ max 6 (22 * CE) * (1 / √‖z‖ + P ^ 2 / (‖z‖ * √‖z‖))) ∧
        ∀ g : 𝓗, ouRep ha (ContinuousLinearMap.adjoint
          (freeResolventW ha ⟨c, hc, hzre, hzR⟩ - (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp
            ((mulOp E hE hKE0 hKE).comp Φ)) g) y =
          ∫ t in Ioi 0, conj ((Real.exp (a * (t ^ 2 - y ^ 2) / 4) : ℂ) * conjRep ha (JK y) t) *
            (g : ℝ → ℂ) t * ((ouW a t / ouW a y : ℝ) : ℂ) := by
  set hw : WideZ a z := ⟨c, hc, hzre, hzR⟩ with hwdef
  set Γ := freeResolventW ha hw with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  have hzpos : 0 < ‖z‖ := hw.norm_pos ha
  have haR : a ≤ ‖z‖ := by linarith [hw.ge_three ha]
  -- choose the columns
  have hcolΓ := fun (t : ℝ) (ht : 0 ≤ t) => green_thermal_point_kernelW ha hw ht
  choose! JΓ hJΓf hJΓg hJΓ4 _ hJΓpt using hcolΓ
  have hcolΦ := fun (y : ℝ) (hy : 0 ≤ y) => green_fuel_point_kernel (hν1 := hν1) (hν2 := hν2)
    (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ hy
  choose! JΦ hJΦf hJΦg hJΦ4 _ _ using hcolΦ
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ g
  have hΓm : ∀ g, Γ g ∈ ouDomain ha := freeResolventW_mem_ouDomain ha hw
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  set JK : ℝ → 𝓗 := fun y => JΓ y - Γ (M (JΦ y)) with hJKdef
  have hJKf : ∀ y, 0 ≤ y → JK y ∈ formDomain ha := by
    intro y hy
    show JΓ y - Γ (M (JΦ y)) ∈ formDomain ha
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Γ (M (JΦ y)))]
    exact add_mem_formDomain ha (hJΓf y hy)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hΓm _)⟩)
  have hJKg : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint
      (Γ - Γ.comp (M.comp Φ)) g) y = inner ℂ (JK y) g := by
    intro y hy g
    have h1 := hΓadj g
    have h2 := hΦadj (M (ContinuousLinearMap.adjoint Γ g))
    rw [hadj, conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, h1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).sub_mem h1 h2⟩) hy, hJΓg y hy, hJΦg y hy]
    show _ = inner ℂ (JΓ y - Γ (M (JΦ y))) g
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, inner_mulOp]
  refine ⟨JK, JΓ, JΦ, fun y hy => ⟨hJKf y hy, hJKg y hy⟩, hJΓg, hJΦg,
    fun x y hx hy => ?_⟩
  obtain ⟨hI, hF⟩ := green_bracket_formula (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ E hE hKE0 hKE hJKg hJΓg hJΦg hx hy
  -- the bound through the row of `Γ_z` at `x`
  obtain ⟨j', hj'f, hj'g, hj'4, -⟩ := green_thermal_point_kernelW ha hw.conj hx
  have hrow : ∀ g, conjRep ha (Γ g) x = inner ℂ j' g := by
    intro g; rw [← hj'g, adjoint_conj_freeResolventW]
  have hΓuf : Γ (M (JΦ y)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓm _⟩
  have hKval : conjRep ha (JK y) x = conjRep ha (JΓ y) x - inner ℂ j' (M (JΦ y)) := by
    show conjRep ha (JΓ y - Γ (M (JΦ y))) x = _
    rw [conjRep_sub_of_mem ha (hJΓf y hy) hΓuf (hJKf y hy) hx, hrow]
  have hbound : ‖conjRep ha (JK y) x‖ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := by
    rw [hKval]
    have hnc : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
    have hj'4' : ‖j'‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 := by rw [← hnc]; exact hj'4
    calc ‖conjRep ha (JΓ y) x - inner ℂ j' (M (JΦ y))‖
        ≤ ‖conjRep ha (JΓ y) x‖ + KE * ‖j'‖ * ‖JΦ y‖ := by
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          refine (norm_inner_le_norm _ _).trans ?_
          have := norm_mulOp_apply_le hE hKE0 hKE (JΦ y)
          calc ‖j'‖ * ‖M (JΦ y)‖ ≤ ‖j'‖ * (KE * ‖JΦ y‖) :=
                mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = KE * ‖j'‖ * ‖JΦ y‖ := by ring
      _ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) :=
          bracket_arith hzpos haR ha (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
            (hJΓpt y hy x hx) hj'4' (hJΦ4 y hy) hKE0
  refine ⟨hI, hF, hbound, fun CE P hCE hKEP => ?_, fun g => ?_⟩
  · -- `≤ max(6, 22C_E)(R^{-1/2} + P²R^{-3/2})`
    have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzpos
    have h1 : 22 * KE / (‖z‖ * √‖z‖) ≤ 22 * CE * (P ^ 2 / (‖z‖ * √‖z‖)) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hm6 : (6 : ℝ) ≤ max 6 (22 * CE) := le_max_left _ _
    have hm22 : 22 * CE ≤ max 6 (22 * CE) := le_max_right _ _
    have hp1 : 0 ≤ 1 / √‖z‖ := by positivity
    have hp2 : 0 ≤ P ^ 2 / (‖z‖ * √‖z‖) := by positivity
    calc ‖conjRep ha (JK y) x‖ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := hbound
      _ ≤ 6 * (1 / √‖z‖) + 22 * CE * (P ^ 2 / (‖z‖ * √‖z‖)) := by
          rw [show 6 * (1 / √‖z‖) = 6 / √‖z‖ by ring]; linarith
      _ ≤ max 6 (22 * CE) * (1 / √‖z‖) + max 6 (22 * CE) * (P ^ 2 / (‖z‖ * √‖z‖)) :=
          add_le_add (mul_le_mul_of_nonneg_right hm6 hp1) (mul_le_mul_of_nonneg_right hm22 hp2)
      _ = max 6 (22 * CE) * (1 / √‖z‖ + P ^ 2 / (‖z‖ * √‖z‖)) := by ring
  · -- the physical kernel, in the column form
    have hmem := (ouDomain ha).sub_mem (hΓadj g) (hΦadj (M (ContinuousLinearMap.adjoint Γ g)))
    rw [← hadj] at hmem
    have hc1 := hJKg y hy g
    have hrep := inner_eq_integral_conjRep ha (hJKf y hy) g
    have e0 : ouRep ha (ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g) y =
        (Real.exp (a * y ^ 2 / 4) : ℂ) *
          conjRep ha (ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g) y := by
      simp only [conjRep]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have : a * y ^ 2 / 4 + -(a * y ^ 2) / 4 = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [e0, hc1, hrep, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    have e1 : Real.exp (a * y ^ 2 / 4) * Real.exp (-(a * t ^ 2) / 4) =
        Real.exp (a * (t ^ 2 - y ^ 2) / 4) * (ouW a t / ouW a y) := by
      unfold ouW
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      congr 1; ring
    have e2 : ((Real.exp (a * y ^ 2 / 4) : ℝ) : ℂ) * ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ) =
        ((Real.exp (a * (t ^ 2 - y ^ 2) / 4) : ℝ) : ℂ) * ((ouW a t / ouW a y : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, e1]
    linear_combination (conj (conjRep ha (JK y) t) * (g : ℝ → ℂ) t) * e2

end WideBracket


/-! ### Lemma `greenV4:scalar`, the thermal half on the full region -/

section ScalarThermalWide

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **Lemma `greenV4:scalar`, the thermal half on the full region `greenV4:region`** (any strip
width `c ≥ 0`: `Re z ≥ -ca`, `R = |z| ≥ (4c + 3)a`): the thermal inverse `Γ_z = (z - 𝒜₁)⁻¹`
exists (two-sided on the Hermite domain) with `‖Γ_z‖ ≤ 2/R`; its conjugated kernel has rows
`‖G(x, ·)‖⁴ ≤ 16/R³ + 32a/R⁴`, columns `j_y` in the form domain with the same bound, point values
`|G(x, y)|⁸ ≤ 2¹⁹/R⁴`, and `G(x, y) = √m(x)ĵ_y(x)` is jointly continuous on `[0, ∞)²`. On
`Re z ≥ -a/8` this resolvent is `freeResolvent` (`freeResolventW_eq`). -/
theorem greenV4_scalar_thermal_wide (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) :
    (∀ u, z • freeResolventW ha ⟨c, hc, hzre, hzR⟩ u -
        ouGen ha ⟨_, freeResolventW_mem_ouDomain ha ⟨c, hc, hzre, hzR⟩ u⟩ = u) ∧
    (∀ u : ouDomain ha, freeResolventW ha ⟨c, hc, hzre, hzR⟩ (z • (u : 𝓗) - ouGen ha u) = u) ∧
    ‖freeResolventW ha ⟨c, hc, hzre, hzR⟩‖ ≤ 2 / ‖z‖ ∧
    (∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (freeResolventW ha ⟨c, hc, hzre, hzR⟩ g) x = inner ℂ k g) ∧
    ∃ j : ℝ → 𝓗, (∀ y, 0 ≤ y → j y ∈ formDomain ha ∧
        (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolventW ha ⟨c, hc, hzre, hzR⟩) g) y =
          inner ℂ (j y) g) ∧
        ‖j y‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
        ∀ x, 0 ≤ x → ‖conjRep ha (j y) x‖ ^ 8 ≤ 2 ^ 19 / ‖z‖ ^ 4) ∧
      ContinuousOn (fun p : ℝ × ℝ => conjRep ha (j p.2) p.1) (Ici 0 ×ˢ Ici 0) := by
  set hw : WideZ a z := ⟨c, hc, hzre, hzR⟩ with hwdef
  refine ⟨resolventW_right_inverse ha hw, resolventW_left_inverse ha hw,
    norm_freeResolventW_le ha hw, fun x hx => freeResolventW_kernel_row ha hw hx, ?_⟩
  have hcol := fun (y : ℝ) (hy : 0 ≤ y) => green_thermal_point_kernelW ha hw hy
  choose! j hjf hjg hj4 _ hjpt using hcol
  obtain ⟨j₂, hj₂g, hcont⟩ := green_thermal_kernel_continuousW ha hw
  refine ⟨j, fun y hy => ⟨hjf y hy, hjg y hy, hj4 y hy, hjpt y hy⟩, hcont.congr ?_⟩
  intro p hp
  have : j p.2 = j₂ p.2 :=
    rep_unique fun g => by rw [← hjg p.2 hp.2 g, hj₂g p.2 hp.2 g]
  simp only [this]

end ScalarThermalWide

end ThermoBlowup
