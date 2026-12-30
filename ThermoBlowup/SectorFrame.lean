/-
# Task O (self-assigned), part 1: the free frame is bounded on the whole sector

Lemma `burninterv4:scalar` asserts that the free frame `B_z = Γ_z(z − 𝒜_ν − μ)` is bounded on `X`
for `z` in the wider sector. The project's Hermite form `frameB` of Lemma `framev4:lemma` needs
`Re z ≥ −a/8`, which fails in the sector above the squared drift scale. Here the bound is proved for
the sector's `B_z = frameOp` (`νI + ((1 − ν)z − μ)Γ_z + (1 − ν)aK_z`) on the whole region
`(thermalData ha).Good z` (`Re z ≥ −(11/20)|z|`, `|z| ≥ 10a`):

* `sector_den_ge`: `|z + 2an| ≥ (|z| + 2an)/3`;
* `thermal_inv_hermite`: `Γ_zhₙ = hₙ/(z + 2an)`;
* `dilOp_hermite_zero`, `dilOp_hermite_succ`: `x∂ₓh₀ = 0`,
  `x∂ₓhₙ₊₁ = 2(n + 1)hₙ₊₁ + √((2n + 2)(2n + 1))hₙ`;
* `frameOp_hermite_zero`, `frameOp_hermite_succ`: `B_zhₙ₊₁ = (1 − μ/(z + 2a(n + 1)))hₙ₊₁ +
  (1 − ν)a√((2n + 2)(2n + 1))/(z + 2an)·hₙ` (`framev4:Hermite-action` on the sector);
* `norm_frameOp_le`: **`‖B_z‖ ≤ 7/2`** for `½ ≤ ν ≤ 1`, `0 ≤ μ ≤ |z|/3`.
-/
import ThermoBlowup.GreenIdent9

open Complex Set MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup.SectorFrame

open AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The Hermite denominators on the sector -/

/-- `|z + 2an| ≥ (|z| + 2an)/3` for `Re z ≥ −(11/20)|z|`. -/
lemma sector_den_ge (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (n : ℕ) :
    (‖z‖ + 2 * a * n) / 3 ≤ ‖z + 2 * a * n‖ := by
  set t : ℝ := 2 * a * n with htd
  have ht : 0 ≤ t := by positivity
  have hcast : z + 2 * (a : ℂ) * (n : ℂ) = z + (t : ℂ) := by rw [htd]; push_cast; ring
  rw [hcast]
  have hsq : ‖z + (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * z.re + t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have hz0 := norm_nonneg z
  have h2 : ((‖z‖ + t) / 3) ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (‖z‖ - t), mul_nonneg hz0 ht]
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h2

lemma sector_den_pos (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    0 < ‖z + 2 * a * n‖ := by
  have h := sector_den_ge ha hz n
  have h1 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h2 : (0 : ℝ) ≤ 2 * a * n := by positivity
  linarith [show 0 < (‖z‖ + 2 * a * n) / 3 by positivity]

lemma sector_resCoeff_mul (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hz0 : z ≠ 0)
    (n : ℕ) : (z + 2 * a * n) * resCoeff a z n = 1 := by
  have h := sector_den_pos ha hz hz0 n
  have hne : z + 2 * a * (n : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact lt_irrefl _ h
  exact mul_inv_cancel₀ hne

lemma sector_resCoeff_le (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hz0 : z ≠ 0)
    (n : ℕ) : ‖resCoeff a z n‖ ≤ 3 / (‖z‖ + 2 * a * n) := by
  rw [norm_resCoeff]
  have h1 := sector_den_ge ha hz n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h3 : (0 : ℝ) ≤ 2 * a * n := by positivity
  rw [inv_le_comm₀ (sector_den_pos ha hz hz0 n) (by positivity), inv_div]
  linarith

/-! ### The Hermite action of `Γ_z`, `x∂ₓ` and `B_z` -/

/-- **`Γ_zhₙ = hₙ/(z + 2an)`** on the whole sector. -/
theorem thermal_inv_hermite (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (n : ℕ) :
    (thermalData ha).inv z (hermiteBasis ha n) = resCoeff a z n • hermiteBasis ha n := by
  have hmul := sector_resCoeff_mul ha.le h.1 h.ne_zero n
  set e : ouDomain ha := ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ with hed
  set A : ouDomain ha := ⟨(thermalData ha).inv z (hermiteBasis ha n), ScalarData.inv_mem h _⟩
    with hAdef
  set F : ouDomain ha := resCoeff a z n • e with hFdef
  have h1 : z • (A : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
      (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK A =
        hermiteBasis ha n :=
    ScalarData.inv_eq h _
  have h2 : z • (F : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
      (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK F =
        hermiteBasis ha n := by
    rw [thermal_op ha F, hFdef, ouGen_smul, ouGen_hermite ha n, Submodule.coe_smul, smul_smul,
      smul_smul, ← sub_smul]
    have : z * resCoeff a z n - resCoeff a z n * -(2 * (a : ℂ) * n) = 1 := by
      linear_combination hmul
    rw [this, one_smul]
  have hu : z • ((A - F : ouDomain ha) : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1
      (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
      (thermalData ha).hK (A - F) = 0 := by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    calc _ = (z • (A : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1
          (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
          (thermalData ha).hK A) - (z • (F : 𝓗) - commonOp (thermalData ha).ha
          (thermalData ha).hν1 (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV
          (thermalData ha).hK0 (thermalData ha).hK F) := by abel
      _ = 0 := by rw [h1, h2, sub_self]
  have h3 := ScalarData.inj h (A - F) hu
  rw [Submodule.coe_sub, sub_eq_zero] at h3
  exact h3

/-- `x∂ₓh₀ = 0`. -/
lemma dilOp_hermite_zero (ha : 0 < a) :
    dilOp ha ⟨hermiteBasis ha 0, hermiteBasis_mem_ouDomain ha 0⟩ = 0 := by
  apply (hermiteBasis ha).repr.injective
  rw [LinearIsometryEquiv.map_zero]
  refine lp.ext (funext fun m => ?_)
  rw [repr_dilOp]
  show dilCoeff (((hermiteBasis ha).repr (hermiteBasis ha 0)) : ℕ → ℂ) m = _
  rw [HilbertBasis.repr_self]
  simp only [dilCoeff, lp.single_apply, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply]
  split_ifs with h1 h2 h2 <;> first | omega | simp_all

/-- `x∂ₓhₙ₊₁ = 2(n + 1)hₙ₊₁ + √((2n + 2)(2n + 1))hₙ`. -/
lemma dilOp_hermite_succ (ha : 0 < a) (n : ℕ) :
    dilOp ha ⟨hermiteBasis ha (n + 1), hermiteBasis_mem_ouDomain ha (n + 1)⟩ =
      (2 * ((n : ℂ) + 1)) • hermiteBasis ha (n + 1) +
        ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) • hermiteBasis ha n := by
  apply (hermiteBasis ha).repr.injective
  refine lp.ext (funext fun m => ?_)
  rw [repr_dilOp]
  show dilCoeff (((hermiteBasis ha).repr (hermiteBasis ha (n + 1))) : ℕ → ℂ) m = _
  rw [LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
    HilbertBasis.repr_self, HilbertBasis.repr_self]
  simp only [dilCoeff, lp.single_apply, Pi.single_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m = n
  · subst hm
    simp
  · by_cases hm1 : m = n + 1
    · subst hm1
      simp
    · simp [hm, hm1]

/-- **Hermite action of `B_z`** at `n = 0`: `B_zh₀ = (1 − μ/z)h₀`. -/
theorem frameOp_hermite_zero (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (ν μ : ℝ) :
    frameOp ha z h.ne_zero ν μ (hermiteBasis ha 0) =
      (1 - μ * resCoeff a z 0) • hermiteBasis ha 0 := by
  have h1 := sector_resCoeff_mul ha.le h.1 h.ne_zero 0
  have hK : dilK ha z h.ne_zero (hermiteBasis ha 0) = 0 := by
    have e := dilK_ouDomain ha h ⟨hermiteBasis ha 0, hermiteBasis_mem_ouDomain ha 0⟩
    rw [dilOp_hermite_zero, ContinuousLinearMap.map_zero] at e
    exact e
  rw [frameOp, add_apply, add_apply,
    smul_apply, smul_apply,
    smul_apply, ContinuousLinearMap.id_apply, thermal_inv_hermite ha h]
  rw [hK, smul_zero, add_zero, smul_smul, ← add_smul]
  congr 1
  simp only [Nat.cast_zero, mul_zero, add_zero] at h1
  linear_combination (1 - (ν : ℂ)) * h1

/-- **Hermite action of `B_z`** on the sector:
`B_zhₙ₊₁ = (1 − μ/(z + 2a(n + 1)))hₙ₊₁ + (1 − ν)a·√((2n + 2)(2n + 1))/(z + 2an)·hₙ`. -/
theorem frameOp_hermite_succ (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (ν μ : ℝ)
    (n : ℕ) :
    frameOp ha z h.ne_zero ν μ (hermiteBasis ha (n + 1)) =
      (1 - μ * resCoeff a z (n + 1)) • hermiteBasis ha (n + 1) +
        ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) • hermiteBasis ha n := by
  have h1 := sector_resCoeff_mul ha.le h.1 h.ne_zero (n + 1)
  have hK : dilK ha z h.ne_zero (hermiteBasis ha (n + 1)) =
      (thermalData ha).inv z ((2 * ((n : ℂ) + 1)) • hermiteBasis ha (n + 1) +
        ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) • hermiteBasis ha n) := by
    rw [← dilOp_hermite_succ]
    exact dilK_ouDomain ha h ⟨hermiteBasis ha (n + 1), hermiteBasis_mem_ouDomain ha (n + 1)⟩
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    thermal_inv_hermite ha h, thermal_inv_hermite ha h] at hK
  rw [frameOp, add_apply, add_apply,
    smul_apply, smul_apply,
    smul_apply, ContinuousLinearMap.id_apply, thermal_inv_hermite ha h]
  rw [hK]
  set e1 := hermiteBasis ha (n + 1)
  set e0 := hermiteBasis ha n
  set c : ℂ := (((1 - ν) * a : ℝ) : ℂ) with hc
  set sq : ℂ := ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) with hsq
  have e : (ν : ℂ) • e1 + ((1 - ν) * z - μ) • (resCoeff a z (n + 1) • e1) +
      c • ((2 * ((n : ℂ) + 1)) • resCoeff a z (n + 1) • e1 + sq • resCoeff a z n • e0) =
      ((ν : ℂ) + ((1 - ν) * z - μ) * resCoeff a z (n + 1) +
        c * (2 * ((n : ℂ) + 1) * resCoeff a z (n + 1))) • e1 + (c * (sq * resCoeff a z n)) • e0 := by
    module
  rw [e]
  congr 2
  rw [hc]; push_cast at h1 ⊢
  linear_combination (1 - (ν : ℂ)) * h1

/-! ### The bound `‖B_z‖ ≤ 7/2` -/

lemma diag_le (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hz0 : z ≠ 0) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμz : 3 * μ ≤ ‖z‖) (n : ℕ) : ‖1 - μ * resCoeff a z n‖ ≤ 2 := by
  have h1 := sector_resCoeff_le ha hz hz0 n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h3 : (0 : ℝ) ≤ 2 * a * n := by positivity
  have h4 : μ * ‖resCoeff a z n‖ ≤ 1 := by
    calc μ * ‖resCoeff a z n‖ ≤ μ * (3 / (‖z‖ + 2 * a * n)) := mul_le_mul_of_nonneg_left h1 hμ0
      _ ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  calc ‖1 - μ * resCoeff a z n‖ ≤ ‖(1 : ℂ)‖ + ‖(μ : ℂ) * resCoeff a z n‖ := norm_sub_le _ _
    _ = 1 + μ * ‖resCoeff a z n‖ := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    _ ≤ 2 := by linarith

lemma shift_le (ha : 0 ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hz0 : z ≠ 0)
    (h2a : 2 * a ≤ ‖z‖) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (n : ℕ) :
    ‖(((1 - ν) * a : ℝ) : ℂ) * dilShift a z n‖ ≤ 3 / 2 := by
  have h1 := sector_resCoeff_le ha hz hz0 n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : √((2 * n + 2) * (2 * n + 1)) ≤ 2 * n + 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hD : 0 < ‖z‖ + 2 * a * n := by positivity
  rw [dilShift, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by nlinarith), abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : √((2 * n + 2) * (2 * n + 1)) * ‖resCoeff a z n‖ ≤
      (2 * n + 2) * (3 / (‖z‖ + 2 * a * n)) :=
    mul_le_mul hs h1 (norm_nonneg _) (by positivity)
  have h4 : a * ((2 * n + 2) * (3 / (‖z‖ + 2 * a * n))) ≤ 3 := by
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hD]; nlinarith
  calc (1 - ν) * a * (√((2 * n + 2) * (2 * n + 1)) * ‖resCoeff a z n‖)
      ≤ (1 - ν) * (a * ((2 * n + 2) * (3 / (‖z‖ + 2 * a * n)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 ha) (by linarith)
    _ ≤ (1 - ν) * 3 := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ ≤ 3 / 2 := by linarith

/-- **The free frame is bounded on the sector**: `‖B_z‖ ≤ 7/2` for `(thermalData ha).Good z`,
`½ ≤ ν ≤ 1`, `0 ≤ μ ≤ |z|/3` (Lemma `burninterv4:scalar`, "`B_z` is bounded on `X`"). -/
theorem norm_frameOp_le (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμz : 3 * μ ≤ ‖z‖) :
    ‖frameOp ha z h.ne_zero ν μ‖ ≤ 7 / 2 := by
  have hz := h.1
  have hz0 := h.ne_zero
  have h2a : 2 * a ≤ ‖z‖ := by have := h.2; linarith
  set T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    lpDiag (fun n => 1 - μ * resCoeff a z n) 2 (by norm_num) (diag_le ha.le hz hz0 hμ0 hμz) +
      (lpDiag (fun n => (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) (3 / 2) (by norm_num)
        (shift_le ha.le hz hz0 h2a hν1 hν2)).comp lpShift with hTd
  have hT : ‖T‖ ≤ 7 / 2 := by
    refine (norm_add_le _ _).trans ?_
    have e1 := lpDiag_norm_le (fun n => 1 - μ * resCoeff a z n) 2 (by norm_num)
      (diag_le ha.le hz hz0 hμ0 hμz)
    have e2 := lpDiag_norm_le (fun n => (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) (3 / 2)
      (by norm_num) (shift_le ha.le hz hz0 h2a hν1 hν2)
    have e3 := ContinuousLinearMap.opNorm_comp_le
      (lpDiag (fun n => (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) (3 / 2) (by norm_num)
        (shift_le ha.le hz hz0 h2a hν1 hν2)) lpShift
    have e4 := lpShift_norm_le
    have e5 : ‖lpDiag (fun n => (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) (3 / 2) (by norm_num)
        (shift_le ha.le hz hz0 h2a hν1 hν2)‖ * ‖lpShift‖ ≤ 3 / 2 * 1 :=
      mul_le_mul e2 e4 (norm_nonneg _) (by norm_num)
    linarith
  -- `B_z = hermOp T`, by the Hermite action and density of the Hermite span
  have heq : frameOp ha z hz0 ν μ = hermOp ha T := by
    have hdense : Dense ((Submodule.span ℂ (Set.range (hermiteBasis ha)) : Submodule ℂ 𝓗) :
        Set 𝓗) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (hermiteBasis ha).dense_span
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨n, rfl⟩
    rw [hermOp_basis]
    rcases n with _ | n
    · rw [frameOp_hermite_zero ha h, hTd, add_apply,
        ContinuousLinearMap.comp_apply, lpShift_single_zero, ContinuousLinearMap.map_zero,
        add_zero, lpDiag_single, LinearIsometryEquiv.map_smul, HilbertBasis.repr_symm_single]
    · rw [frameOp_hermite_succ ha h, hTd, add_apply,
        ContinuousLinearMap.comp_apply, lpShift_single_succ, lpDiag_single, lpDiag_single,
        LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
        HilbertBasis.repr_symm_single, HilbertBasis.repr_symm_single]
  rw [heq]
  exact (norm_hermOp_le ha T).trans hT

/-- `‖B_zu‖ ≤ (7/2)‖u‖`. -/
theorem norm_frameOp_apply_le (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμz : 3 * μ ≤ ‖z‖) (u : 𝓗) :
    ‖frameOp ha z h.ne_zero ν μ u‖ ≤ 7 / 2 * ‖u‖ :=
  ((frameOp ha z h.ne_zero ν μ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_frameOp_le ha h hν1 hν2 hμ0 hμz) (norm_nonneg _))

end ThermoBlowup.SectorFrame
