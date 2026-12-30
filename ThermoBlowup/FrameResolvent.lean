/-
# Lemma `framev4:lemma` in the Hermite basis: the free thermal resolvent

In `𝓗 = L²((0, ∞), e^{-ax²/2}dx)` with its Hermite Hilbert basis `(hₙ)` (`hermiteBasis`), the
Neumann Ornstein–Uhlenbeck operator `𝒜₁ = ∂² - ax∂` acts by `𝒜₁hₙ = -2anhₙ` and the dilation by
`x∂ₓhₙ = 2nhₙ + √(2n(2n-1))hₙ₋₁` (`hermFun_ou`, `hermFun_dilation`). Accordingly:
* the free thermal resolvent `Γ_z = (z - 𝒜₁)⁻¹` is the bounded diagonal operator
  `Γ_zhₙ = hₙ/(z + 2an)` (`freeResolvent`), with `|z|‖Γ_z‖ ≤ 2` on `Re z ≥ -a/8`, `z ≠ 0`;
* `Γ_z x∂ₓ` extends from the Hermite functions to the bounded operator `K_z`
  (`K_zhₙ = 2nhₙ/(z + 2an) + √(2n(2n-1))hₙ₋₁/(z + 2a(n-1))`), with `a‖K_z‖ ≤ 6 + 2/δ` for
  `|z| ≥ δa` (`framev4:bounds`);
* `B_z = νI + ((1 - ν)z - μ)Γ_z + (1 - ν)aK_z` has `‖B_z‖ ≤ 9 + 4/δ` for `0 ≤ μ ≤ a`.
Bounded operators on `ℓ²` are transported to `𝓗` by the isometry `hermiteBasis.repr`.
-/
import ThermoBlowup.HermiteBasis

open Polynomial Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### Diagonal and shift operators on `ℓ²(ℕ)` -/

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

/-- `ℓ²` membership of a bounded weighted sequence. -/
lemma memℓp_weight {d : ℕ → ℂ} {D : ℝ} (hD : ∀ n, ‖d n‖ ≤ D) (c : lp (fun _ : ℕ => ℂ) 2) :
    Memℓp (fun n => d n * c n) 2 := by
  apply memℓp_gen
  have hs := (lp.memℓp c).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [two_toReal] at hs ⊢
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left (D ^ 2))
  rw [Real.rpow_two, Real.rpow_two, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD n) 2) (by positivity)

/-- The bounded diagonal operator `c ↦ (dₙcₙ)` on `ℓ²`, `‖·‖ ≤ D`. -/
noncomputable def lpDiag (d : ℕ → ℂ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n, ‖d n‖ ≤ D) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨fun n => d n * c n, memℓp_weight hD c⟩
      map_add' := fun c c' => by
        apply Subtype.ext; funext n; simp [mul_add]; rfl
      map_smul' := fun r c => by
        apply Subtype.ext; funext n; simp; ring }
    D (fun c => by
      have h := lp.norm_mono (p := 2) (by norm_num)
        (x := (⟨fun n => d n * c n, memℓp_weight hD c⟩ : lp (fun _ : ℕ => ℂ) 2))
        (y := ((D : ℂ) • c)) (fun n => by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hD0]
          exact mul_le_mul_of_nonneg_right (hD n) (norm_nonneg _))
      rw [lp.norm_const_smul (by norm_num), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hD0] at h
      exact h)

lemma lpDiag_apply (d : ℕ → ℂ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n, ‖d n‖ ≤ D)
    (c : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) : (lpDiag d D hD0 hD c : ℕ → ℂ) n = d n * c n := rfl

lemma lpDiag_norm_le (d : ℕ → ℂ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n, ‖d n‖ ≤ D) :
    ‖lpDiag d D hD0 hD‖ ≤ D :=
  LinearMap.mkContinuous_norm_le _ hD0 _

/-- The left shift `c ↦ (cₙ₊₁)` on `ℓ²`, of norm `≤ 1`. -/
noncomputable def lpShift : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨fun n => c (n + 1), by
        apply memℓp_gen
        have hs := (lp.memℓp c).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        exact (summable_nat_add_iff 1).mpr hs⟩
      map_add' := fun c c' => by apply Subtype.ext; funext n; simp; rfl
      map_smul' := fun r c => by apply Subtype.ext; funext n; simp }
    1 (fun c => by
      rw [one_mul]
      apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg _)
      have hs := (lp.memℓp c).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      show ∑' n, ‖(c : ℕ → ℂ) (n + 1)‖ ^ (2 : ENNReal).toReal ≤ ‖c‖ ^ (2 : ENNReal).toReal
      rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) c, hs.tsum_eq_zero_add]
      have h0 : 0 ≤ ‖(c : ℕ → ℂ) 0‖ ^ (2 : ENNReal).toReal := by positivity
      linarith)

lemma lpShift_apply (c : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    (lpShift c : ℕ → ℂ) n = (c : ℕ → ℂ) (n + 1) := rfl

lemma lpShift_norm_le : ‖lpShift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Sector geometry of the resolvent denominators -/

lemma natCast_le_sq (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- **Sector geometry.** For `Re z ≥ -a/8` and every `n`: `|z + 2an| ≥ (|z| + 2an)/2`
(with `ζ = z/a`: `|ζ + 2n| ≥ (|ζ| + 2n)/2`). -/
lemma frame_den_lower {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (n : ℕ) :
    (‖z‖ + 2 * a * n) / 2 ≤ ‖z + 2 * a * n‖ := by
  have hn := natCast_le_sq n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ‖z + 2 * a * (n : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 4 * a * n * z.re + 4 * a ^ 2 * n ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have h2 : 4 * a * n * (-(a / 8)) ≤ 4 * a * n * z.re :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have h3 : a ^ 2 * n ≤ a ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_left hn (by positivity)
  have h4 : 0 ≤ (‖z‖ - 2 * a * n) ^ 2 := sq_nonneg _
  have h5 : ((‖z‖ + 2 * a * n) / 2) ^ 2 ≤ ‖z + 2 * a * (n : ℂ)‖ ^ 2 := by
    rw [h1]; nlinarith [sq_nonneg ‖z‖, sq_nonneg (a * n)]
  have hpos : 0 ≤ (‖z‖ + 2 * a * n) / 2 := by positivity
  exact (pow_le_pow_iff_left₀ hpos (norm_nonneg _) two_ne_zero).mp h5

lemma frame_den_ge {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (n : ℕ) :
    ‖z‖ / 2 + a * n ≤ ‖z + 2 * a * n‖ := by
  have := frame_den_lower ha hz n; linarith

lemma frame_den_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (n : ℕ) : 0 < ‖z + 2 * a * n‖ := by
  have h1 := frame_den_ge ha hz n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h3 : (0 : ℝ) ≤ a * n := by positivity
  linarith

/-- The free resolvent multiplier `1/(z + 2an)`. -/
noncomputable def resCoeff (a : ℝ) (z : ℂ) (n : ℕ) : ℂ := (z + 2 * a * n)⁻¹

/-- The diagonal coefficient `2n/(z + 2an)` of `Γ_z x∂ₓ`. -/
noncomputable def dilDiag (a : ℝ) (z : ℂ) (n : ℕ) : ℂ := 2 * n * resCoeff a z n

/-- The shift coefficient `√((2n+2)(2n+1))/(z + 2an)` of `Γ_z x∂ₓ`. -/
noncomputable def dilShift (a : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) * resCoeff a z n

lemma resCoeff_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    (z + 2 * a * n) * resCoeff a z n = 1 := by
  have h := frame_den_pos ha hz hz0 n
  have hne : z + 2 * a * (n : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact lt_irrefl _ h
  exact mul_inv_cancel₀ hne

lemma norm_resCoeff {a : ℝ} (z : ℂ) (n : ℕ) : ‖resCoeff a z n‖ = ‖z + 2 * a * n‖⁻¹ := by
  rw [resCoeff, norm_inv]

lemma resCoeff_le {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    ‖resCoeff a z n‖ ≤ 2 / ‖z‖ := by
  rw [norm_resCoeff]
  have h1 := frame_den_ge ha hz n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h3 : (0 : ℝ) ≤ a * n := by positivity
  rw [inv_le_comm₀ (frame_den_pos ha hz hz0 n) (by positivity), inv_div]
  linarith

lemma dilDiag_le {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    ‖dilDiag a z n‖ ≤ 2 / a := by
  have hw := frame_den_pos ha hz hz0 n
  have h1 := frame_den_ge ha hz n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [dilDiag, norm_mul, norm_resCoeff, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
    ← div_eq_mul_inv, div_le_div_iff₀ hw ha]
  nlinarith

lemma dilShift_le {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    ‖dilShift a z n‖ ≤ 4 / a + 4 / ‖z‖ := by
  have hw := frame_den_pos ha hz hz0 n
  have h1 := frame_den_ge ha hz n
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : √((2 * n + 2) * (2 * n + 1)) ≤ 2 * n + 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  rw [dilShift, norm_mul, norm_resCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv, div_le_iff₀ hw]
  have e1 : (4 / a) * (a * n) = 4 * n := by field_simp
  have e2 : (4 / ‖z‖) * (‖z‖ / 2) = 2 := by field_simp; ring
  have m1 : (4 / a) * (a * n) ≤ (4 / a) * ‖z + 2 * a * n‖ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have m2 : (4 / ‖z‖) * (‖z‖ / 2) ≤ (4 / ‖z‖) * ‖z + 2 * a * n‖ :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

/-! ### Operators in Hermite coordinates -/

/-- Transport of a bounded operator on `ℓ²` to `𝓗` through the Hermite coordinates. -/
noncomputable def hermOp {a : ℝ} (ha : 0 < a)
    (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  ((hermiteBasis ha).repr.symm.toContinuousLinearEquiv : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] _).comp
    (T.comp ((hermiteBasis ha).repr.toContinuousLinearEquiv :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] lp (fun _ : ℕ => ℂ) 2))

lemma hermOp_apply {a : ℝ} (ha : 0 < a) (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (u : Lp ℂ 2 (ouMeasure a)) :
    hermOp ha T u = (hermiteBasis ha).repr.symm (T ((hermiteBasis ha).repr u)) := rfl

lemma norm_hermOp_le {a : ℝ} (ha : 0 < a)
    (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) : ‖hermOp ha T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [hermOp_apply, LinearIsometryEquiv.norm_map]
  calc ‖T ((hermiteBasis ha).repr u)‖ ≤ ‖T‖ * ‖(hermiteBasis ha).repr u‖ := T.le_opNorm _
    _ = ‖T‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]

lemma hermOp_basis {a : ℝ} (ha : 0 < a)
    (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    hermOp ha T (hermiteBasis ha n) = (hermiteBasis ha).repr.symm (T (lp.single 2 n 1)) := by
  rw [hermOp_apply, HilbertBasis.repr_self]

lemma lpDiag_single (d : ℕ → ℂ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n, ‖d n‖ ≤ D) (n : ℕ) :
    lpDiag d D hD0 hD (lp.single 2 n 1) = d n • lp.single 2 n 1 := by
  apply lp.ext; funext m
  rw [lpDiag_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
    smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma lpShift_single_succ (n : ℕ) :
    lpShift (lp.single 2 (n + 1) (1 : ℂ)) = lp.single 2 n 1 := by
  apply lp.ext; funext m
  rw [lpShift_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp

lemma lpShift_single_zero : lpShift (lp.single 2 0 (1 : ℂ)) = 0 := by
  apply lp.ext; funext m
  rw [lpShift_apply, lp.single_apply, Pi.single_apply]
  simp

/-! ### The free resolvent `Γ_z`, the derivative composition `K_z = Γ_z x∂ₓ` and `B_z` -/

variable {a : ℝ} {z : ℂ}

/-- **The free thermal resolvent** `Γ_z = (z - 𝒜₁)⁻¹`: `Γ_zhₙ = hₙ/(z + 2an)`. -/
noncomputable def freeResolvent (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  hermOp ha (lpDiag (resCoeff a z) (2 / ‖z‖) (by positivity) (resCoeff_le ha hz hz0))

/-- **The bounded extension `K_z` of `Γ_z x∂ₓ`**:
`K_zhₙ = 2nhₙ/(z + 2an) + √(2n(2n-1))hₙ₋₁/(z + 2a(n-1))`. -/
noncomputable def dilResolvent (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  hermOp ha (lpDiag (dilDiag a z) (2 / a) (by positivity) (dilDiag_le ha hz hz0) +
    (lpDiag (dilShift a z) (4 / a + 4 / ‖z‖) (by positivity) (dilShift_le ha hz hz0)).comp
      lpShift)

/-- **The frame multiplier** `B_z = νI + ((1-ν)z - μ)Γ_z + (1-ν)aK_z`. -/
noncomputable def frameB (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (ν μ : ℝ) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  (ν : ℂ) • ContinuousLinearMap.id ℂ _ + ((1 - ν) * z - μ) • freeResolvent ha hz hz0 +
    (((1 - ν) * a : ℝ) : ℂ) • dilResolvent ha hz hz0

theorem freeResolvent_hermite (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    freeResolvent ha hz hz0 (hermiteBasis ha n) = resCoeff a z n • hermiteBasis ha n := by
  rw [freeResolvent, hermOp_basis, lpDiag_single, map_smul, HilbertBasis.repr_symm_single]

theorem dilResolvent_hermite_zero (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    dilResolvent ha hz hz0 (hermiteBasis ha 0) = 0 := by
  rw [dilResolvent, hermOp_basis, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    lpShift_single_zero, map_zero, add_zero, lpDiag_single, map_smul,
    HilbertBasis.repr_symm_single]
  simp [dilDiag]

theorem dilResolvent_hermite_succ (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    dilResolvent ha hz hz0 (hermiteBasis ha (n + 1)) =
      dilDiag a z (n + 1) • hermiteBasis ha (n + 1) + dilShift a z n • hermiteBasis ha n := by
  rw [dilResolvent, hermOp_basis, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    lpShift_single_succ, lpDiag_single, lpDiag_single, map_add, map_smul, map_smul,
    HilbertBasis.repr_symm_single, HilbertBasis.repr_symm_single]

/-- **Hermite action of `B_z`** (`framev4:Hermite-action`), diagonal part at `n = 0`. -/
theorem frameB_hermite_zero (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (ν μ : ℝ) :
    frameB ha hz hz0 ν μ (hermiteBasis ha 0) = (1 - μ * resCoeff a z 0) • hermiteBasis ha 0 := by
  have h1 := resCoeff_mul ha hz hz0 0
  rw [frameB, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, freeResolvent_hermite,
    dilResolvent_hermite_zero, smul_zero, add_zero, smul_smul, ← add_smul]
  congr 1
  simp only [Nat.cast_zero, mul_zero, add_zero] at h1
  linear_combination (1 - (ν : ℂ)) * h1

/-- **Hermite action of `B_z`** (`framev4:Hermite-action`):
`B_zhₙ₊₁ = (1 - μ/(z + 2a(n+1)))hₙ₊₁ + (1-ν)a·√((2n+2)(2n+1))/(z + 2an)·hₙ`. -/
theorem frameB_hermite_succ (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (ν μ : ℝ)
    (n : ℕ) :
    frameB ha hz hz0 ν μ (hermiteBasis ha (n + 1)) =
      (1 - μ * resCoeff a z (n + 1)) • hermiteBasis ha (n + 1) +
        ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) • hermiteBasis ha n := by
  have h1 := resCoeff_mul ha hz hz0 (n + 1)
  rw [frameB, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, freeResolvent_hermite,
    dilResolvent_hermite_succ, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc,
    ← add_smul, ← add_smul]
  congr 2
  rw [dilDiag]; push_cast at h1 ⊢
  linear_combination (1 - (ν : ℂ)) * h1

/-! ### The bounds of Lemma `framev4:lemma` -/

theorem norm_freeResolvent_le (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    ‖z‖ * ‖freeResolvent ha hz hz0‖ ≤ 2 := by
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h := (norm_hermOp_le ha _).trans (lpDiag_norm_le (resCoeff a z) (2 / ‖z‖) (by positivity)
    (resCoeff_le ha hz hz0))
  calc ‖z‖ * ‖freeResolvent ha hz hz0‖ ≤ ‖z‖ * (2 / ‖z‖) := mul_le_mul_of_nonneg_left h h2.le
    _ = 2 := by field_simp

theorem norm_dilResolvent_le (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    a * ‖dilResolvent ha hz hz0‖ ≤ 6 + 4 * a / ‖z‖ := by
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hD := lpDiag_norm_le (dilDiag a z) (2 / a) (by positivity) (dilDiag_le ha hz hz0)
  have hS := lpDiag_norm_le (dilShift a z) (4 / a + 4 / ‖z‖) (by positivity)
    (dilShift_le ha hz hz0)
  have hT : ‖lpDiag (dilDiag a z) (2 / a) (by positivity) (dilDiag_le ha hz hz0) +
      (lpDiag (dilShift a z) (4 / a + 4 / ‖z‖) (by positivity) (dilShift_le ha hz hz0)).comp
        lpShift‖ ≤ 2 / a + (4 / a + 4 / ‖z‖) := by
    refine (norm_add_le _ _).trans (add_le_add hD ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (4 / a + 4 / ‖z‖) * 1 :=
          mul_le_mul hS lpShift_norm_le (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h := (norm_hermOp_le ha _).trans hT
  calc a * ‖dilResolvent ha hz hz0‖ ≤ a * (2 / a + (4 / a + 4 / ‖z‖)) :=
        mul_le_mul_of_nonneg_left h ha.le
    _ = 6 + 4 * a / ‖z‖ := by field_simp; ring

/-- **Lemma `framev4:lemma`, bounds `framev4:bounds`.** On `Re z ≥ -a/8`, `|z| ≥ δa`:
`|z|‖Γ_z‖ + a‖Γ_z x∂ₓ‖ ≤ 8 + 4/δ`. -/
theorem framev4_bounds {δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hz : -(a / 8) ≤ z.re)
    (hzδ : δ * a ≤ ‖z‖) :
    ∃ hz0 : z ≠ 0, ‖z‖ * ‖freeResolvent ha hz hz0‖ + a * ‖dilResolvent ha hz hz0‖ ≤ 8 + 4 / δ := by
  have h2 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzδ
  have hz0 : z ≠ 0 := norm_pos_iff.mp h2
  refine ⟨hz0, ?_⟩
  have h1 := norm_freeResolvent_le ha hz hz0
  have h3 := norm_dilResolvent_le ha hz hz0
  have h4 : 4 * a / ‖z‖ ≤ 4 / δ := by
    rw [div_le_div_iff₀ h2 hδ]; nlinarith
  linarith

/-- **Lemma `framev4:lemma`, the frame multiplier.** For `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`, on
`Re z ≥ -a/8`, `|z| ≥ δa`: `‖B_z‖ ≤ 9 + 6/δ`. -/
theorem norm_frameB_le {δ ν μ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hz : -(a / 8) ≤ z.re)
    (hzδ : δ * a ≤ ‖z‖) (hz0 : z ≠ 0) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ)
    (hμa : μ ≤ a) :
    ‖frameB ha hz hz0 ν μ‖ ≤ 9 + 6 / δ := by
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hG := norm_freeResolvent_le ha hz hz0
  have hK := norm_dilResolvent_le ha hz hz0
  have hGn : 0 ≤ ‖freeResolvent ha hz hz0‖ := norm_nonneg _
  have hKn : 0 ≤ ‖dilResolvent ha hz hz0‖ := norm_nonneg _
  have h4 : 4 * a / ‖z‖ ≤ 4 / δ := by
    rw [div_le_div_iff₀ h2 hδ]; nlinarith
  have hG' : ‖freeResolvent ha hz hz0‖ ≤ 2 / ‖z‖ := by
    rw [le_div_iff₀ h2]; linarith
  have hμG : μ * ‖freeResolvent ha hz hz0‖ ≤ 2 / δ := by
    have e : μ * ‖freeResolvent ha hz hz0‖ ≤ a * (2 / ‖z‖) :=
      mul_le_mul hμa hG' hGn ha.le
    have e2 : a * (2 / ‖z‖) ≤ 2 / δ := by
      rw [mul_div_assoc', div_le_div_iff₀ h2 hδ]; nlinarith
    linarith
  have hI : ‖(ν : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a))‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ν * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a))‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hc : ‖(1 - (ν : ℂ)) * z - μ‖ ≤ (1 - ν) * ‖z‖ + μ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have : ‖(1 : ℂ) - ν‖ = 1 - ν := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    rw [this]
  have hII : ‖((1 - ν : ℂ) * z - μ) • freeResolvent ha hz hz0‖ ≤ 2 + 2 / δ := by
    rw [norm_smul]
    calc ‖(1 - (ν : ℂ)) * z - μ‖ * ‖freeResolvent ha hz hz0‖ ≤
          ((1 - ν) * ‖z‖ + μ) * ‖freeResolvent ha hz hz0‖ := mul_le_mul_of_nonneg_right hc hGn
      _ = (1 - ν) * (‖z‖ * ‖freeResolvent ha hz hz0‖) + μ * ‖freeResolvent ha hz hz0‖ := by ring
      _ ≤ 1 * 2 + 2 / δ := by
          gcongr
          · linarith
      _ = 2 + 2 / δ := by ring
  have hIII : ‖(((1 - ν) * a : ℝ) : ℂ) • dilResolvent ha hz hz0‖ ≤ 6 + 4 / δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    calc (1 - ν) * a * ‖dilResolvent ha hz hz0‖ = (1 - ν) * (a * ‖dilResolvent ha hz hz0‖) := by
          ring
      _ ≤ 1 * (6 + 4 * a / ‖z‖) := by
          gcongr
          · linarith
      _ ≤ 6 + 4 / δ := by linarith
  calc ‖frameB ha hz hz0 ν μ‖ ≤ 1 + (2 + 2 / δ) + (6 + 4 / δ) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hI ?_))
          hIII)
        exact_mod_cast hII
    _ = 9 + 6 / δ := by ring

/-! ### The Neumann Ornstein–Uhlenbeck operator `𝒜₁` and the resolvent identity -/

lemma repr_hermOp (ha : 0 < a) (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (u : Lp ℂ 2 (ouMeasure a)) :
    (hermiteBasis ha).repr (hermOp ha T u) = T ((hermiteBasis ha).repr u) := by
  rw [hermOp_apply, LinearIsometryEquiv.apply_symm_apply]

lemma repr_freeResolvent (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (u : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (freeResolvent ha hz hz0 u) : ℕ → ℂ) n =
      resCoeff a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [freeResolvent, repr_hermOp, lpDiag_apply]

/-- The domain of the Neumann Ornstein–Uhlenbeck operator `𝒜₁` (self-adjoint realization):
`{u ∈ 𝓗 : ∑ (2an)²|⟨hₙ, u⟩|² < ∞}`. -/
def ouDomain (ha : 0 < a) : Submodule ℂ (Lp ℂ 2 (ouMeasure a)) where
  carrier := {u | Memℓp (fun n : ℕ => (2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n) 2}
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_setOf_eq, map_add, lp.coeFn_add, Pi.add_apply, mul_add] at hu hv ⊢
    exact hu.add hv
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_mem_ℓp'
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_setOf_eq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hu ⊢
    have := hu.const_smul c
    convert this using 1
    funext n; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **The Neumann Ornstein–Uhlenbeck operator** `𝒜₁ = ∂² - ax∂` in the Hermite basis:
`𝒜₁u = -∑ 2an⟨hₙ, u⟩hₙ` on `ouDomain`. -/
noncomputable def ouGen (ha : 0 < a) (u : ouDomain ha) : Lp ℂ 2 (ouMeasure a) :=
  (hermiteBasis ha).repr.symm
    ⟨fun n : ℕ => -((2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n),
      Memℓp.neg (show Memℓp _ 2 from u.2)⟩

lemma repr_ouGen (ha : 0 < a) (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n =
      -((2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n) := by
  rw [ouGen, LinearIsometryEquiv.apply_symm_apply]

lemma ouGen_add (ha : 0 < a) (u v : ouDomain ha) : ouGen ha (u + v) = ouGen ha u + ouGen ha v := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [map_add, lp.coeFn_add, Pi.add_apply, repr_ouGen, repr_ouGen, repr_ouGen,
    Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]
  ring

lemma ouGen_smul (ha : 0 < a) (c : ℂ) (u : ouDomain ha) : ouGen ha (c • u) = c • ouGen ha u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, repr_ouGen, repr_ouGen, Submodule.coe_smul,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `𝒜₁` as a densely defined linear operator (`LinearPMap`). -/
noncomputable def ouOperator (ha : 0 < a) : Lp ℂ 2 (ouMeasure a) →ₗ.[ℂ] Lp ℂ 2 (ouMeasure a) :=
  ⟨ouDomain ha, { toFun := ouGen ha, map_add' := ouGen_add ha, map_smul' := ouGen_smul ha }⟩

lemma hermiteBasis_mem_ouDomain (ha : 0 < a) (n : ℕ) : hermiteBasis ha n ∈ ouDomain ha := by
  show Memℓp _ 2
  rw [HilbertBasis.repr_self]
  have := (lp.single (E := fun _ : ℕ => ℂ) 2 n 1).2.const_smul (2 * a * n : ℂ)
  convert this using 1
  funext m
  change (2 * a * m : ℂ) * ((lp.single (E := fun _ : ℕ => ℂ) 2 n 1 : ℕ → ℂ) m) =
    (2 * a * n : ℂ) * ((lp.single (E := fun _ : ℕ => ℂ) 2 n 1 : ℕ → ℂ) m)
  rw [lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- `𝒜₁hₙ = -2anhₙ`. -/
theorem ouGen_hermite (ha : 0 < a) (n : ℕ) :
    ouGen ha ⟨_, hermiteBasis_mem_ouDomain ha n⟩ = (-(2 * a * n : ℂ)) • hermiteBasis ha n := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext m
  rw [repr_ouGen, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp only [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

theorem freeResolvent_mem_ouDomain (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (u : Lp ℂ 2 (ouMeasure a)) : freeResolvent ha hz hz0 u ∈ ouDomain ha := by
  show Memℓp _ 2
  have hb : ∀ n : ℕ, ‖(2 * a * n : ℂ) * resCoeff a z n‖ ≤ 2 := by
    intro n
    have h := dilDiag_le ha hz hz0 n
    have e : (2 * a * n : ℂ) * resCoeff a z n = (a : ℂ) * dilDiag a z n := by
      rw [dilDiag]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    calc a * ‖dilDiag a z n‖ ≤ a * (2 / a) := mul_le_mul_of_nonneg_left h ha.le
      _ = 2 := by field_simp
  have := memℓp_weight hb ((hermiteBasis ha).repr u)
  convert this using 1
  funext n
  rw [repr_freeResolvent]; ring

/-- **Lemma `framev4:lemma`, existence of the free resolvent**: `(z - 𝒜₁)Γ_z = I`. -/
theorem resolvent_right_inverse (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (u : Lp ℂ 2 (ouMeasure a)) :
    z • freeResolvent ha hz hz0 u - ouGen ha ⟨_, freeResolvent_mem_ouDomain ha hz hz0 u⟩ = u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have h1 := resCoeff_mul ha hz hz0 n
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_ouGen, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  simp only [repr_freeResolvent]
  linear_combination ((hermiteBasis ha).repr u : ℕ → ℂ) n * h1

/-- **Lemma `framev4:lemma`, existence of the free resolvent**: `Γ_z(z - 𝒜₁) = I` on the
domain of `𝒜₁`. -/
theorem resolvent_left_inverse (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (u : ouDomain ha) :
    freeResolvent ha hz hz0 (z • (u : Lp ℂ 2 (ouMeasure a)) - ouGen ha u) = u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have h1 := resCoeff_mul ha hz hz0 n
  rw [repr_freeResolvent, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_ouGen, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination ((hermiteBasis ha).repr u : ℕ → ℂ) n * h1

/-! ### The Hermite action of the differential operators -/

/-- `hₙ'(x) = √a·He₂ₙ'(√ax)/cₙ`. -/
noncomputable def hermDeriv (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √a * aeval (√a * x) (derivative (hermite (2 * n))) / hermC a n

/-- `hₙ''(x) = a·He₂ₙ''(√ax)/cₙ`. -/
noncomputable def hermDeriv2 (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a * aeval (√a * x) (derivative (derivative (hermite (2 * n)))) / hermC a n

lemma hasDerivAt_hermFun (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    HasDerivAt (hermFun a n) (hermDeriv a n x) x :=
  (hermite_scaled_ou ha (2 * n) x).1.div_const _

lemma hasDerivAt_hermDeriv (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    HasDerivAt (hermDeriv a n) (hermDeriv2 a n x) x :=
  (hermite_scaled_ou ha (2 * n) x).2.1.div_const _

lemma hermDeriv_zero (x : ℝ) : hermDeriv a 0 x = 0 := by
  simp [hermDeriv]

lemma continuous_hermDeriv (a : ℝ) (n : ℕ) : Continuous (hermDeriv a n) := by
  unfold hermDeriv
  exact (continuous_const.mul ((Polynomial.continuous_aeval _).comp (by fun_prop))).div_const _

/-- **`𝒜₁hₙ = -2anhₙ` pointwise**: `hₙ'' - axhₙ' = -2anhₙ`. -/
theorem hermFun_ou (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    hermDeriv2 a n x - a * x * hermDeriv a n x = -(2 * a * n) * hermFun a n x := by
  have h := (hermite_scaled_ou ha (2 * n) x).2.2
  unfold hermDeriv2 hermDeriv hermFun
  have e : a * aeval (√a * x) (derivative (derivative (hermite (2 * n)))) / hermC a n -
      a * x * (√a * aeval (√a * x) (derivative (hermite (2 * n))) / hermC a n) =
      (a * aeval (√a * x) (derivative (derivative (hermite (2 * n)))) -
        a * x * (√a * aeval (√a * x) (derivative (hermite (2 * n))))) / hermC a n := by ring
  rw [e, h]; push_cast; ring

/-- The normalized shift coefficient `(2n+2)(2n+1)cₙ/cₙ₊₁ = √((2n+2)(2n+1))`. -/
lemma hermC_shift (ha : 0 < a) (n : ℕ) :
    (2 * (n : ℝ) + 2) * (2 * n + 1) * hermC a n / hermC a (n + 1) =
      √((2 * (n : ℝ) + 2) * (2 * n + 1)) := by
  have h := hermite_shift_coeff ha n
  have e : (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) - 1) = (2 * n + 2) * (2 * n + 1) := by ring
  rw [e] at h
  unfold hermC
  convert h using 3

/-- **The dilation action** (Lemma `framev4:lemma`): `x hₙ₊₁' = 2(n+1)hₙ₊₁ + √((2n+2)(2n+1))hₙ`. -/
theorem hermFun_dilation (ha : 0 < a) (n : ℕ) (x : ℝ) :
    x * hermDeriv a (n + 1) x = 2 * ((n : ℝ) + 1) * hermFun a (n + 1) x +
      √((2 * (n : ℝ) + 2) * (2 * n + 1)) * hermFun a n x := by
  have h := hermite_scaled_dilation (a := a) (2 * n) x
  have hc := hermC_shift ha n
  have hc0 := (hermC_pos ha n).ne'
  have hc1 := (hermC_pos ha (n + 1)).ne'
  rw [← hc]
  unfold hermDeriv hermFun
  rw [show 2 * (n + 1) = 2 * n + 2 by ring]
  push_cast at h
  have e : (2 * (n : ℝ) + 2) * (2 * n + 1) * hermC a n / hermC a (n + 1) *
      (aeval (√a * x) (hermite (2 * n)) / hermC a n) =
      (2 * (n : ℝ) + 2) * (2 * n + 1) * aeval (√a * x) (hermite (2 * n)) / hermC a (n + 1) := by
    field_simp
  rw [e]
  calc x * (√a * aeval (√a * x) (derivative (hermite (2 * n + 2))) / hermC a (n + 1)) =
      (x * (√a * aeval (√a * x) (derivative (hermite (2 * n + 2))))) / hermC a (n + 1) := by ring
    _ = _ := by rw [h]; ring

/-- **The second-derivative action**: `hₙ₊₁'' = a√((2n+2)(2n+1))hₙ`. -/
theorem hermFun_second (ha : 0 < a) (n : ℕ) (x : ℝ) :
    hermDeriv2 a (n + 1) x = a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) * hermFun a n x := by
  have h1 := hermFun_ou ha.le (n + 1) x
  have h2 := hermFun_dilation ha n x
  push_cast at h1
  linear_combination h1 + a * h2

/-- `x∂ₓhₙ ∈ 𝓗`, and **`K_z hₙ = Γ_z(x∂ₓhₙ)`**: `K_z` is the extension of `Γ_z x∂ₓ` from the
Hermite functions. -/
theorem dilResolvent_extends (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (n : ℕ) :
    ∃ g : Lp ℂ 2 (ouMeasure a),
      (g : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((x * hermDeriv a n x : ℝ) : ℂ)) ∧
      dilResolvent ha hz hz0 (hermiteBasis ha n) = freeResolvent ha hz hz0 g := by
  rcases n with _ | n
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x hx
      rw [hx, hermDeriv_zero x]; simp
    · rw [dilResolvent_hermite_zero, map_zero]
  · refine ⟨((2 * ((n : ℝ) + 1) : ℝ) : ℂ) • hermiteBasis ha (n + 1) +
      ((√((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ) • hermiteBasis ha n, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (((2 * ((n : ℝ) + 1) : ℝ) : ℂ) • hermiteBasis ha (n + 1))
          (((√((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ) • hermiteBasis ha n),
        Lp.coeFn_smul (((2 * ((n : ℝ) + 1) : ℝ) : ℂ)) (hermiteBasis ha (n + 1) :
          Lp ℂ 2 (ouMeasure a)),
        Lp.coeFn_smul (((√((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ))
          (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)),
        hermiteBasis_apply ha (n + 1), hermiteBasis_apply ha n] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, hermFun_dilation ha n x]
      simp only [smul_eq_mul]
      push_cast; ring
    · rw [dilResolvent_hermite_succ, map_add (freeResolvent ha hz hz0),
        map_smul (freeResolvent ha hz hz0), map_smul (freeResolvent ha hz hz0),
        freeResolvent_hermite, freeResolvent_hermite, smul_smul, smul_smul, dilDiag, dilShift]
      congr 2
      push_cast; ring

/-- **`B_z = Γ_z(z - 𝒜_ν - μ)` on the Hermite functions**, with `𝒜_ν = ν∂² - ax∂`:
`(z - 𝒜_ν - μ)hₙ ∈ 𝓗` and `B_zhₙ = Γ_z((z - 𝒜_ν - μ)hₙ)`. -/
theorem frameB_extends (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (ν μ : ℝ) (n : ℕ) :
    ∃ g : Lp ℂ 2 (ouMeasure a),
      (g : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (z - μ) * (hermFun a n x : ℂ) -
        ((ν * hermDeriv2 a n x - a * x * hermDeriv a n x : ℝ) : ℂ)) ∧
      frameB ha hz hz0 ν μ (hermiteBasis ha n) = freeResolvent ha hz hz0 g := by
  obtain ⟨g₁, hg₁, hK⟩ := dilResolvent_extends ha hz hz0 n
  refine ⟨(z - μ + 2 * a * n * ν) • hermiteBasis ha n + (((1 - ν) * a : ℝ) : ℂ) • g₁, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add ((z - μ + 2 * a * n * ν) • hermiteBasis ha n)
        ((((1 - ν) * a : ℝ) : ℂ) • g₁),
      Lp.coeFn_smul (z - μ + 2 * a * n * ν) (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)),
      Lp.coeFn_smul ((((1 - ν) * a : ℝ) : ℂ)) g₁, hermiteBasis_apply ha n, hg₁]
      with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]
    have hou := hermFun_ou ha.le n x
    have e : ν * hermDeriv2 a n x - a * x * hermDeriv a n x =
        ν * (-(2 * a * n) * hermFun a n x) - (1 - ν) * a * (x * hermDeriv a n x) := by
      linear_combination ν * hou
    rw [e]; push_cast; ring
  · have h1 := resCoeff_mul ha hz hz0 n
    rw [map_add (freeResolvent ha hz hz0), map_smul (freeResolvent ha hz hz0),
      map_smul (freeResolvent ha hz hz0), ← hK, freeResolvent_hermite, smul_smul, frameB,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      freeResolvent_hermite, smul_smul, ← add_smul]
    congr 2
    linear_combination (-(ν : ℂ)) * h1

/-! ### The derivative seminorm on the Gaussian form domain -/

/-- Derivatives of even Hermite polynomials are odd. -/
lemma hermite_deriv_odd_neg (n : ℕ) (t : ℝ) :
    aeval (-t) (derivative (hermite (2 * n))) = -aeval t (derivative (hermite (2 * n))) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with hi | hi
  · rw [coeff_derivative, coeff_hermite_of_odd_add (by
      rcases hi with ⟨k, hk⟩; exact ⟨n + k, by omega⟩)]
    simp
  · rw [hi.neg_pow, smul_neg]

lemma hermDeriv_mul_eq {a : ℝ} (ha : 0 < a) (m n : ℕ) (x : ℝ) :
    ouW a x * (hermDeriv a m x * hermDeriv a n x) = (a / (hermC a m * hermC a n)) *
      (aeval (√a * x) (derivative (hermite (2 * m))) *
        aeval (√a * x) (derivative (hermite (2 * n))) * Real.exp (-((√a * x) ^ 2 / 2))) := by
  have hs : √a * √a = a := Real.mul_self_sqrt ha.le
  unfold ouW hermDeriv
  rw [gauss_scale ha.le]
  calc Real.exp (-((√a * x) ^ 2 / 2)) * (√a * aeval (√a * x) (derivative (hermite (2 * m))) /
        hermC a m * (√a * aeval (√a * x) (derivative (hermite (2 * n))) / hermC a n)) =
      (√a * √a) / (hermC a m * hermC a n) * (aeval (√a * x) (derivative (hermite (2 * m))) *
        aeval (√a * x) (derivative (hermite (2 * n))) * Real.exp (-((√a * x) ^ 2 / 2))) := by ring
    _ = _ := by rw [hs]

lemma integrableOn_hermDeriv_mul {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    IntegrableOn (fun x => ouW a x * (hermDeriv a m x * hermDeriv a n x)) (Ioi 0) := by
  have hG : Integrable (fun t : ℝ => aeval t (derivative (hermite (2 * m))) *
      aeval t (derivative (hermite (2 * n))) * Real.exp (-(t ^ 2 / 2))) := by
    have := integrable_aeval_gamma (derivative (hermite (2 * m)) * derivative (hermite (2 * n)))
    refine this.congr (ae_of_all _ fun t => ?_)
    simp [map_mul]
  have hG' := (hG.comp_mul_left' (R := √a) (Real.sqrt_pos.mpr ha).ne').const_mul
    (a / (hermC a m * hermC a n))
  refine hG'.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
  rw [hermDeriv_mul_eq ha]

/-- **The derivative Gram matrix of the Hermite functions**:
`∫_0^∞ hₘ'hₙ' e^{-ax²/2} = 2an·δₘₙ`. -/
theorem integral_hermDeriv_mul {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ∫ x in Ioi 0, ouW a x * (hermDeriv a m x * hermDeriv a n x) =
      if m = n then 2 * a * n else 0 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => aeval t (derivative (hermite (2 * m))) *
      aeval t (derivative (hermite (2 * n))) * Real.exp (-(t ^ 2 / 2)) := ⟨_, rfl⟩
  have hGeven : ∀ t, G |t| = G t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, hG]
      simp only [hermite_deriv_odd_neg, neg_sq]; ring
  have hR : ∫ t, G t = (2 * m : ℝ) * ∫ t, aeval t (hermite (2 * m)) *
      aeval t (hermite (2 * n)) * Real.exp (-(t ^ 2 / 2)) := by
    have h := ou_symm (hermite (2 * m)) (hermite (2 * n))
    simp_rw [hermite_ode_eval] at h
    have e : (fun x : ℝ => -(((2 * m : ℕ) : ℝ) * aeval x (hermite (2 * m))) *
        aeval x (hermite (2 * n)) * Real.exp (-(x ^ 2 / 2))) = fun x => (-(2 * m : ℝ)) *
          (aeval x (hermite (2 * m)) * aeval x (hermite (2 * n)) * Real.exp (-(x ^ 2 / 2))) := by
      funext x; push_cast; ring
    rw [e, integral_const_mul] at h
    rw [hG]; linarith
  have hval : ∫ t, G t = if m = n then (2 * m : ℝ) * ((2 * m).factorial * √(2 * π)) else 0 := by
    rw [hR]; split_ifs with hmn
    · subst hmn; congr 1; rw [← hermite_norm (2 * m)]; congr 1; funext t; ring
    · rw [hermite_orthogonal (by omega), mul_zero]
  have hI : ∫ t in Ioi 0, G t = (∫ t, G t) / 2 := by
    have h := integral_comp_abs (f := G)
    simp_rw [hGeven] at h
    linarith
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have e : ∀ x, ouW a x * (hermDeriv a m x * hermDeriv a n x) =
      (a / (hermC a m * hermC a n)) * G (√a * x) := by
    intro x; rw [hermDeriv_mul_eq ha, hG]
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi G 0 hsa, mul_zero, hI, hval, smul_eq_mul]
  split_ifs with hmn
  · subst hmn
    have hc := hermC_sq ha m
    have hf : (0 : ℝ) < (2 * m).factorial := by exact_mod_cast Nat.factorial_pos _
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    rw [show hermC a m * hermC a m = hermC a m ^ 2 by ring, hc]
    field_simp
  · simp

/-- **`‖u'‖² = ∑ 2an|cₙ|²` on finite Hermite sums** `u = ∑ cₖhₖ`:
`∫_0^∞ |∑ cₖhₖ'|² e^{-ax²/2} = ∑ 2ak|cₖ|²`. -/
theorem integral_norm_sq_hermDeriv_sum {a : ℝ} (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ x in Ioi 0, ouW a x * ‖∑ k ∈ s, c k * (hermDeriv a k x : ℂ)‖ ^ 2 =
      ∑ k ∈ s, 2 * a * k * ‖c k‖ ^ 2 := by
  have hsq : ∀ x, ouW a x * ‖∑ k ∈ s, c k * (hermDeriv a k x : ℂ)‖ ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, ((c j).re * (c k).re + (c j).im * (c k).im) *
        (ouW a x * (hermDeriv a j x * hermDeriv a k x)) := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    (integrableOn_hermDeriv_mul ha j k).const_mul _))]
  have e : ∀ j ∈ s, ∫ x in Ioi 0, ∑ k ∈ s, ((c j).re * (c k).re + (c j).im * (c k).im) *
      (ouW a x * (hermDeriv a j x * hermDeriv a k x)) =
      ∑ k ∈ s, ((c j).re * (c k).re + (c j).im * (c k).im) *
        (if j = k then 2 * a * k else 0) := by
    intro j _
    rw [integral_finsetSum _ (fun k _ => (integrableOn_hermDeriv_mul ha j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_hermDeriv_mul ha]
  rw [Finset.sum_congr rfl e]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq s j, if_pos hj, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The Gaussian form domain in Hermite coordinates, `∑ 2an|⟨hₙ, u⟩|² < ∞`. -/
def formDomain (ha : 0 < a) : Set (Lp ℂ 2 (ouMeasure a)) :=
  {u | Summable fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2}

/-- The squared derivative seminorm `‖u'‖² = ∑ 2an|⟨hₙ, u⟩|²` on the form domain. -/
noncomputable def formNormSq (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) : ℝ :=
  ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2

lemma repr_sum_hermite (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    ((hermiteBasis ha).repr (∑ k ∈ s, c k • hermiteBasis ha k) : ℕ → ℂ) n =
      if n ∈ s then c n else 0 := by
  rw [map_sum]
  simp only [map_smul, HilbertBasis.repr_self]
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- **The derivative seminorm on finite Hermite sums**: for `u = ∑ cₖhₖ`,
`u ∈ formDomain` and `formNormSq u = ∫_0^∞ |u'|² e^{-ax²/2}`. -/
theorem formNormSq_sum (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) :
    (∑ k ∈ s, c k • hermiteBasis ha k) ∈ formDomain ha ∧
      formNormSq ha (∑ k ∈ s, c k • hermiteBasis ha k) =
        ∫ x in Ioi 0, ouW a x * ‖∑ k ∈ s, c k * (hermDeriv a k x : ℂ)‖ ^ 2 := by
  have hz : ∀ n ∉ s, 2 * a * n * ‖((hermiteBasis ha).repr (∑ k ∈ s, c k • hermiteBasis ha k) :
      ℕ → ℂ) n‖ ^ 2 = 0 := by
    intro n hn; rw [repr_sum_hermite, if_neg hn]; simp
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [formNormSq, tsum_eq_sum hz, integral_norm_sq_hermDeriv_sum ha]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [repr_sum_hermite, if_pos hn]

/-! ### The derivative bound for `B_z` -/

lemma repr_dilResolvent (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (u : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (dilResolvent ha hz hz0 u) : ℕ → ℂ) n =
      dilDiag a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n +
        dilShift a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) (n + 1) := by
  rw [dilResolvent, repr_hermOp, ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, lpDiag_apply, lpDiag_apply, lpShift_apply]

/-- The Hermite coefficients of `B_zu`:
`⟨hₙ, B_zu⟩ = (1 - μ/(z + 2an))cₙ + (1-ν)a·√((2n+2)(2n+1))/(z + 2an)·cₙ₊₁`. -/
lemma repr_frameB (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (ν μ : ℝ)
    (u : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (frameB ha hz hz0 ν μ u) : ℕ → ℂ) n =
      (1 - μ * resCoeff a z n) * ((hermiteBasis ha).repr u : ℕ → ℂ) n +
        ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z n) *
          ((hermiteBasis ha).repr u : ℕ → ℂ) (n + 1) := by
  have h1 := resCoeff_mul ha hz hz0 n
  rw [frameB, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_add, map_add, map_smul,
    map_smul, map_smul, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, repr_freeResolvent, repr_dilResolvent, dilDiag]
  push_cast
  linear_combination (1 - (ν : ℂ)) * ((hermiteBasis ha).repr u : ℕ → ℂ) n * h1

lemma frameB_coeff_bound (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (c : ℕ → ℂ) (m : ℕ) :
    2 * a * m * ‖(1 - μ * resCoeff a z m) * c m +
        ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z m) * c (m + 1)‖ ^ 2 ≤
      8 * (2 * a * m * ‖c m‖ ^ 2) + 8 * (2 * a * ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]; positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw := frame_den_pos ha hz hz0 m
  have hge := frame_den_ge ha hz m
  have hzn : 0 ≤ ‖z‖ := norm_nonneg _
  have hamw : a * m ≤ ‖z + 2 * a * m‖ := by linarith
  have ham : 0 < a * m := by positivity
  have hr : ‖resCoeff a z m‖ ≤ (a * m)⁻¹ := by
    rw [norm_resCoeff]; exact inv_anti₀ ham hamw
  have hA : ‖1 - μ * resCoeff a z m‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have : μ * ‖resCoeff a z m‖ ≤ a * (a * m)⁻¹ :=
      mul_le_mul hμa hr (norm_nonneg _) ha.le
    have e : a * (a * m)⁻¹ = (m : ℝ)⁻¹ := by field_simp
    have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    linarith
  have hs : √((2 * (m : ℝ) + 2) * (2 * m + 1)) ≤ 2 * m + 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hB : ‖(((1 - ν) * a : ℝ) : ℂ) * dilShift a z m‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith), dilShift,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (1 - ν) * a ≤ a / 2 := by nlinarith
    have h2 : √((2 * (m : ℝ) + 2) * (2 * m + 1)) * ‖resCoeff a z m‖ ≤
        (2 * m + 2) * (a * m)⁻¹ := mul_le_mul hs hr (norm_nonneg _) (by positivity)
    have h3 : a / 2 * ((2 * m + 2) * (a * m)⁻¹) ≤ 2 := by
      rw [show a / 2 * ((2 * m + 2) * (a * m)⁻¹) = (m + 1) / m by field_simp]
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (1 - ν) * a * (√((2 * (m : ℝ) + 2) * (2 * m + 1)) * ‖resCoeff a z m‖) ≤
        a / 2 * ((2 * m + 2) * (a * m)⁻¹) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 2 := h3
  set X := (1 - μ * resCoeff a z m) * c m
  set Y := ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z m) * c (m + 1)
  have hX : ‖X‖ ≤ 2 * ‖c m‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hY : ‖Y‖ ≤ 2 * ‖c (m + 1)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hXY : ‖X + Y‖ ^ 2 ≤ 8 * ‖c m‖ ^ 2 + 8 * ‖c (m + 1)‖ ^ 2 := by
    have h1 := norm_add_le X Y
    have h2 : ‖X + Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖X‖ + ‖Y‖) ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
    have h4 : ‖X‖ ^ 2 ≤ (2 * ‖c m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    have h5 : ‖Y‖ ^ 2 ≤ (2 * ‖c (m + 1)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
    nlinarith
  have h2am : 0 ≤ 2 * a * m := by positivity
  have hmm : 2 * a * (m : ℝ) ≤ 2 * a * ((m + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  calc 2 * a * m * ‖X + Y‖ ^ 2 ≤ 2 * a * m * (8 * ‖c m‖ ^ 2 + 8 * ‖c (m + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hXY h2am
    _ = 8 * (2 * a * m * ‖c m‖ ^ 2) + 8 * (2 * a * m * ‖c (m + 1)‖ ^ 2) := by ring
    _ ≤ 8 * (2 * a * m * ‖c m‖ ^ 2) + 8 * (2 * a * ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ ^ 2) := by
        gcongr

/-- **Lemma `framev4:lemma`, the derivative bound** `‖(B_zu)'‖ ≤ C‖u'‖` on the Gaussian form
domain (with `C = 4`): for `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`, `Re z ≥ -a/8`, `z ≠ 0`,
`B_z` maps the form domain into itself and `‖(B_zu)'‖² ≤ 16‖u'‖²`. -/
theorem frameB_form_bound (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) {u : Lp ℂ 2 (ouMeasure a)}
    (hu : u ∈ formDomain ha) :
    frameB ha hz hz0 ν μ u ∈ formDomain ha ∧
      formNormSq ha (frameB ha hz hz0 ν μ u) ≤ 16 * formNormSq ha u := by
  set c : ℕ → ℂ := ((hermiteBasis ha).repr u : ℕ → ℂ) with hc
  set f : ℕ → ℝ := fun n => 2 * a * n * ‖c n‖ ^ 2 with hf
  have hfs : Summable f := hu
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfs1 : Summable fun n => f (n + 1) := (summable_nat_add_iff 1).mpr hfs
  have hle : ∀ n, 2 * a * n * ‖((hermiteBasis ha).repr (frameB ha hz hz0 ν μ u) : ℕ → ℂ) n‖ ^ 2 ≤
      8 * f n + 8 * f (n + 1) := by
    intro n
    rw [repr_frameB]
    exact frameB_coeff_bound ha hz hz0 hν1 hν2 hμ0 hμa c n
  have hsum : Summable fun n => 8 * f n + 8 * f (n + 1) :=
    (hfs.mul_left 8).add (hfs1.mul_left 8)
  have hBs : Summable fun n : ℕ =>
      2 * a * n * ‖((hermiteBasis ha).repr (frameB ha hz hz0 ν μ u) : ℕ → ℂ) n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
  refine ⟨hBs, ?_⟩
  have h1 : formNormSq ha (frameB ha hz hz0 ν μ u) ≤ ∑' n, (8 * f n + 8 * f (n + 1)) :=
    hBs.tsum_le_tsum hle hsum
  have h2 : ∑' n, (8 * f n + 8 * f (n + 1)) = 8 * ∑' n, f n + 8 * ∑' n, f (n + 1) := by
    rw [(hfs.mul_left 8).tsum_add (hfs1.mul_left 8), tsum_mul_left, tsum_mul_left]
  have h3 : ∑' n, f n = f 0 + ∑' n, f (n + 1) := hfs.tsum_eq_zero_add
  have h4 : formNormSq ha u = ∑' n, f n := rfl
  have h5 := hf0 0
  rw [h4]
  linarith

/-- **Lemma `framev4:lemma`** (packaged): for `0 < δ`, `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`, on
`Re z ≥ -a/8`, `|z| ≥ δa`, the free resolvent `Γ_z` inverts `z - 𝒜₁`,
`|z|‖Γ_z‖ + a‖Γ_z x∂ₓ‖ ≤ 8 + 4/δ`, `‖B_z‖ ≤ 9 + 6/δ`, and `‖(B_zu)'‖² ≤ 16‖u'‖²` on the form
domain. -/
theorem framev4_lemma {δ ν μ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (hz : -(a / 8) ≤ z.re) (hzδ : δ * a ≤ ‖z‖) :
    ∃ hz0 : z ≠ 0,
      (∀ u, z • freeResolvent ha hz hz0 u -
        ouGen ha ⟨_, freeResolvent_mem_ouDomain ha hz hz0 u⟩ = u) ∧
      (∀ u : ouDomain ha,
        freeResolvent ha hz hz0 (z • (u : Lp ℂ 2 (ouMeasure a)) - ouGen ha u) = u) ∧
      ‖z‖ * ‖freeResolvent ha hz hz0‖ + a * ‖dilResolvent ha hz hz0‖ ≤ 8 + 4 / δ ∧
      ‖frameB ha hz hz0 ν μ‖ ≤ 9 + 6 / δ ∧
      (∀ u ∈ formDomain ha, frameB ha hz hz0 ν μ u ∈ formDomain ha ∧
        formNormSq ha (frameB ha hz hz0 ν μ u) ≤ 16 * formNormSq ha u) := by
  obtain ⟨hz0, hb⟩ := framev4_bounds ha hδ hz hzδ
  exact ⟨hz0, resolvent_right_inverse ha hz hz0, resolvent_left_inverse ha hz hz0, hb,
    norm_frameB_le ha hδ hz hzδ hz0 hν1 hν2 hμ0 hμa,
    fun u hu => frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hu⟩

end ThermoBlowup
