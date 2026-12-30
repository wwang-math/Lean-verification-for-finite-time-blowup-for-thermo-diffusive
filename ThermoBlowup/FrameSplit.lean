/-
# Lemma `centralprojv4:frame`: the frame multiplier with its residue separated

Near `z = 0` the frame multiplier `B_z = Γ_z(z - 𝒜_ν - μ)` of Lemma `framev4:lemma` has a simple
pole coming from the `n = 0` Hermite mode. In Hermite coordinates (`FrameResolvent.lean`):
* `B_z = B_z^{reg} + D/z` (`frameB_split`, equation `centralprojv4:Bsplit`), with
  `D = h₀[(1-ν)a√2⟨h₁,·⟩ - μ⟨h₀,·⟩]` (`frameD`);
* `B_z^{reg}` (`frameBreg`) is a bounded operator for `|z| ≤ a/2`, `‖B_z^{reg}‖ ≤ 4`, it fixes
  `h₀` and hence the constant function `1` (`frameBreg_one`), it satisfies the derivative bound
  `‖(B_z^{reg}u)'‖² ≤ 16‖u'‖²` on the form domain, and `z ↦ B_z^{reg}` is holomorphic on
  `|z| < a/2`, in particular analytic at `0` (`analyticAt_frameBreg`);
* `D = P_t((1 - ν)∂² - μ)` on the Hermite functions and `P_t𝒜₁ = 0` (the inputs of
  `frame_double_pole`).
-/
import ThermoBlowup.FrameResolvent
import Mathlib.Analysis.Complex.CauchyIntegral

open Polynomial Real MeasureTheory Set Filter Topology Asymptotics
open scoped ComplexConjugate

namespace ThermoBlowup

variable {a : ℝ} {z : ℂ}

/-! ### Denominators near zero -/

/-- For `|z| ≤ a/2` and `n ≥ 1`: `|z + 2an| ≥ an`. -/
lemma den_ge_small (ha : 0 < a) (hz : ‖z‖ ≤ a / 2) {n : ℕ} (hn : 1 ≤ n) :
    a * n ≤ ‖z + 2 * a * n‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
    rw [show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖(2 * a * n : ℂ)‖ ≤ ‖z + 2 * a * n‖ + ‖z‖ := by
    calc ‖(2 * a * n : ℂ)‖ = ‖(z + 2 * a * n) - z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖z + 2 * a * n‖ + ‖z‖ := norm_sub_le _ _
  have h3 : a ≤ a * n := by nlinarith
  linarith

lemma resCoeff_le_small (ha : 0 < a) (hz : ‖z‖ ≤ a / 2) {n : ℕ} (hn : 1 ≤ n) :
    ‖resCoeff a z n‖ ≤ (a * n)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [norm_resCoeff]
  exact inv_anti₀ (by positivity) (den_ge_small ha hz hn)

lemma resCoeff_mul_small (ha : 0 < a) (hz : ‖z‖ ≤ a / 2) {n : ℕ} (hn : 1 ≤ n) :
    (z + 2 * a * n) * resCoeff a z n = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := den_ge_small ha hz hn
  have hne : z + 2 * a * (n : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h
    have : 0 < a * n := by positivity
    linarith
  exact mul_inv_cancel₀ hne

/-! ### The regular multiplier `B_z^{reg}` -/

/-- The diagonal coefficients of `B_z^{reg}`: `1` at `n = 0`, `1 - μ/(z + 2an)` for `n ≥ 1`
(set to `1` off `|z| ≤ a/2`). -/
noncomputable def bregDiag (a μ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 ∨ a / 2 < ‖z‖ then 1 else 1 - μ * resCoeff a z n

/-- The shift coefficients of `B_z^{reg}`: `0` at `n = 0`,
`(1-ν)a√((2n+2)(2n+1))/(z + 2an)` for `n ≥ 1` (set to `0` off `|z| ≤ a/2`). -/
noncomputable def bregShift (a ν : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 ∨ a / 2 < ‖z‖ then 0 else (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n

lemma bregDiag_le (ha : 0 < a) (μ : ℝ) (z : ℂ) (n : ℕ) : ‖bregDiag a μ z n‖ ≤ 1 + |μ| / a := by
  unfold bregDiag
  split_ifs with h
  · rw [norm_one]; have : 0 ≤ |μ| / a := by positivity
    linarith
  · push_neg at h
    obtain ⟨hn, hz⟩ := h
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hr := resCoeff_le_small ha hz hn1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |μ| * ‖resCoeff a z n‖ ≤ |μ| * (a * n)⁻¹ :=
      mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    have h2 : |μ| * (a * n)⁻¹ ≤ |μ| / a := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by nlinarith)) (abs_nonneg _)
    linarith

lemma bregShift_le (ha : 0 < a) (ν : ℝ) (z : ℂ) (n : ℕ) : ‖bregShift a ν z n‖ ≤ 4 * |1 - ν| := by
  unfold bregShift
  split_ifs with h
  · rw [norm_zero]; positivity
  · push_neg at h
    obtain ⟨hn, hz⟩ := h
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hr := resCoeff_le_small ha hz hn1
    have hs : √((2 * (n : ℝ) + 2) * (2 * n + 1)) ≤ 2 * n + 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha, dilShift, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : √((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a z n‖ ≤
        (2 * n + 2) * (a * n)⁻¹ := mul_le_mul hs hr (norm_nonneg _) (by positivity)
    have h3 : a * ((2 * n + 2) * (a * n)⁻¹) ≤ 4 := by
      rw [show a * ((2 * n + 2) * (a * n)⁻¹) = (2 * n + 2) / n by field_simp]
      rw [div_le_iff₀ (by positivity)]; linarith
    calc |1 - ν| * a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a z n‖) =
        |1 - ν| * (a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a z n‖)) := by ring
      _ ≤ |1 - ν| * (a * ((2 * n + 2) * (a * n)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ha.le) (abs_nonneg _)
      _ ≤ |1 - ν| * 4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 4 * |1 - ν| := by ring

/-- `B_z^{reg}` in Hermite coordinates. -/
noncomputable def bregL (ha : 0 < a) (ν μ : ℝ) (z : ℂ) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  lpDiag (bregDiag a μ z) (1 + |μ| / a) (by positivity) (bregDiag_le ha μ z) +
    (lpDiag (bregShift a ν z) (4 * |1 - ν|) (by positivity) (bregShift_le ha ν z)).comp lpShift

/-- **The regular frame multiplier** `B_z^{reg}` on `𝓗`. -/
noncomputable def frameBreg (ha : 0 < a) (ν μ : ℝ) (z : ℂ) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  hermOp ha (bregL ha ν μ z)

/-- **The residue** `D = h₀[(1-ν)a√2⟨h₁,·⟩ - μ⟨h₀,·⟩]`. -/
noncomputable def frameD (ha : 0 < a) (ν μ : ℝ) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  ((((1 - ν) * a * √2 : ℝ) : ℂ) • innerSL ℂ (hermiteBasis ha 1) -
    (μ : ℂ) • innerSL ℂ (hermiteBasis ha 0)).smulRight (hermiteBasis ha 0)

lemma repr_frameBreg (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (u : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (frameBreg ha ν μ z u) : ℕ → ℂ) n =
      bregDiag a μ z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n +
        bregShift a ν z n * ((hermiteBasis ha).repr u : ℕ → ℂ) (n + 1) := by
  rw [frameBreg, repr_hermOp, bregL, ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, lpDiag_apply, lpDiag_apply, lpShift_apply]

lemma frameD_apply (ha : 0 < a) (ν μ : ℝ) (u : Lp ℂ 2 (ouMeasure a)) :
    frameD ha ν μ u = ((((1 - ν) * a * √2 : ℝ) : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 1 -
      μ * ((hermiteBasis ha).repr u : ℕ → ℂ) 0) • hermiteBasis ha 0 := by
  rw [frameD, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    innerSL_apply_apply, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    smul_eq_mul, smul_eq_mul]

lemma repr_frameD (ha : 0 < a) (ν μ : ℝ) (u : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (frameD ha ν μ u) : ℕ → ℂ) n =
      if n = 0 then (((1 - ν) * a * √2 : ℝ) : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) 1 -
        μ * ((hermiteBasis ha).repr u : ℕ → ℂ) 0 else 0 := by
  rw [frameD_apply, map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **Lemma `centralprojv4:frame`, equation `centralprojv4:Bsplit`**: on `0 < |z| ≤ a/2`,
`Re z ≥ -a/8` (in particular on `0 < |z| ≤ a/32`), `B_z = B_z^{reg} + D/z`. -/
theorem frameB_split (ha : 0 < a) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    (ν μ : ℝ) : frameB ha hz hz0 ν μ = frameBreg ha ν μ z + z⁻¹ • frameD ha ν μ := by
  ext u : 1
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_frameB, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add,
    map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    repr_frameBreg, repr_frameD]
  have hnot : ¬ (a / 2 < ‖z‖) := not_lt.mpr hzs
  unfold bregDiag bregShift
  rcases n with _ | n
  · simp only [true_or, if_true]
    have e1 : resCoeff a z 0 = z⁻¹ := by simp [resCoeff]
    have e2 : dilShift a z 0 = ((√2 : ℝ) : ℂ) * z⁻¹ := by
      rw [dilShift, e1]; norm_num
    rw [e1, e2]; push_cast; ring
  · simp only [Nat.succ_ne_zero, false_or, hnot, if_false]
    ring

/-- **`B_z^{reg}` fixes `h₀`.** -/
theorem frameBreg_hermite_zero (ha : 0 < a) (ν μ : ℝ) (z : ℂ) :
    frameBreg ha ν μ z (hermiteBasis ha 0) = hermiteBasis ha 0 := by
  rw [frameBreg, hermOp_basis, bregL, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, lpShift_single_zero, map_zero, add_zero, lpDiag_single,
    map_smul, HilbertBasis.repr_symm_single]
  simp [bregDiag]

lemma hermFun_zero (x : ℝ) : hermFun a 0 x = (hermC a 0)⁻¹ := by
  simp [hermFun]

/-- **`B_z^{reg}1 = 1`**: the constant function `1` lies in `𝓗` and is fixed by `B_z^{reg}`. -/
theorem frameBreg_one (ha : 0 < a) (ν μ : ℝ) (z : ℂ) :
    ∃ one : Lp ℂ 2 (ouMeasure a), (one : ℝ → ℂ) =ᵐ[ouMeasure a] (fun _ => (1 : ℂ)) ∧
      frameBreg ha ν μ z one = one := by
  refine ⟨((hermC a 0 : ℝ) : ℂ) • hermiteBasis ha 0, ?_, ?_⟩
  · have hc := (hermC_pos ha 0).ne'
    filter_upwards [Lp.coeFn_smul (((hermC a 0 : ℝ) : ℂ)) (hermiteBasis ha 0 :
        Lp ℂ 2 (ouMeasure a)), hermiteBasis_apply ha 0] with x h1 h2
    rw [h1, Pi.smul_apply, h2, hermFun_zero, smul_eq_mul]
    have hc' : ((hermC a 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    push_cast
    field_simp
  · rw [map_smul, frameBreg_hermite_zero]

/-- `‖B_z^{reg}‖ ≤ 1 + |μ|/a + 4|1 - ν|`. -/
theorem norm_frameBreg_le (ha : 0 < a) (ν μ : ℝ) (z : ℂ) :
    ‖frameBreg ha ν μ z‖ ≤ 1 + |μ| / a + 4 * |1 - ν| := by
  refine (norm_hermOp_le ha _).trans ?_
  refine (norm_add_le _ _).trans (add_le_add (lpDiag_norm_le _ _ _ _) ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ 4 * |1 - ν| * 1 :=
        mul_le_mul (lpDiag_norm_le _ _ _ _) lpShift_norm_le (norm_nonneg _) (by positivity)
    _ = 4 * |1 - ν| := mul_one _

/-- **`‖B_z^{reg}‖ ≤ 4`** for `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`. -/
theorem norm_frameBreg_le_four {ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (z : ℂ) : ‖frameBreg ha ν μ z‖ ≤ 4 := by
  have h := norm_frameBreg_le ha ν μ z
  have h1 : |μ| / a ≤ 1 := by
    rw [abs_of_nonneg hμ0, div_le_one ha]; exact hμa
  have h2 : |1 - ν| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-! ### The derivative bound on the form domain -/

/-- **A form-domain bound for shift-diagonal operators**: if `|αₘ| ≤ A`, `|βₘ| ≤ B` for `m ≥ 1`,
then `∑ 2am|αₘcₘ + βₘcₘ₊₁|² ≤ 2(A² + B²)∑ 2an|cₙ|²`. -/
lemma form_coeff_bound {c α β : ℕ → ℂ} {A B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hα : ∀ m, 1 ≤ m → ‖α m‖ ≤ A) (hβ : ∀ m, 1 ≤ m → ‖β m‖ ≤ B)
    (hc : Summable fun n : ℕ => 2 * a * n * ‖c n‖ ^ 2) :
    Summable (fun m : ℕ => 2 * a * m * ‖α m * c m + β m * c (m + 1)‖ ^ 2) ∧
      ∑' m : ℕ, 2 * a * m * ‖α m * c m + β m * c (m + 1)‖ ^ 2 ≤
        2 * (A ^ 2 + B ^ 2) * ∑' n : ℕ, 2 * a * n * ‖c n‖ ^ 2 := by
  set f : ℕ → ℝ := fun n => 2 * a * n * ‖c n‖ ^ 2 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfs1 : Summable fun n => f (n + 1) := (summable_nat_add_iff 1).mpr hc
  have hle : ∀ m : ℕ, 2 * a * m * ‖α m * c m + β m * c (m + 1)‖ ^ 2 ≤
      2 * A ^ 2 * f m + 2 * B ^ 2 * f (m + 1) := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := hf0 1
      simp only [Nat.cast_zero, mul_zero, zero_mul, hf]
      positivity
    have hX : ‖α m * c m‖ ≤ A * ‖c m‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hα m hm) (norm_nonneg _)
    have hY : ‖β m * c (m + 1)‖ ≤ B * ‖c (m + 1)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hβ m hm) (norm_nonneg _)
    have h1 := norm_add_le (α m * c m) (β m * c (m + 1))
    have h2 : ‖α m * c m + β m * c (m + 1)‖ ^ 2 ≤ (‖α m * c m‖ + ‖β m * c (m + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖α m * c m‖ + ‖β m * c (m + 1)‖) ^ 2 ≤
        2 * ‖α m * c m‖ ^ 2 + 2 * ‖β m * c (m + 1)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α m * c m‖ - ‖β m * c (m + 1)‖)]
    have h4 : ‖α m * c m‖ ^ 2 ≤ (A * ‖c m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    have h5 : ‖β m * c (m + 1)‖ ^ 2 ≤ (B * ‖c (m + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hY 2
    have h6 : ‖α m * c m + β m * c (m + 1)‖ ^ 2 ≤
        2 * A ^ 2 * ‖c m‖ ^ 2 + 2 * B ^ 2 * ‖c (m + 1)‖ ^ 2 := by nlinarith
    have h2am : 0 ≤ 2 * a * m := by positivity
    have hmm : 2 * a * (m : ℝ) ≤ 2 * a * ((m + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hB2 : 0 ≤ 2 * B ^ 2 * ‖c (m + 1)‖ ^ 2 := by positivity
    calc 2 * a * m * ‖α m * c m + β m * c (m + 1)‖ ^ 2 ≤
          2 * a * m * (2 * A ^ 2 * ‖c m‖ ^ 2 + 2 * B ^ 2 * ‖c (m + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h6 h2am
      _ = 2 * A ^ 2 * f m + 2 * a * m * (2 * B ^ 2 * ‖c (m + 1)‖ ^ 2) := by
          simp only [hf]; ring
      _ ≤ 2 * A ^ 2 * f m + 2 * a * ((m + 1 : ℕ) : ℝ) * (2 * B ^ 2 * ‖c (m + 1)‖ ^ 2) := by
          gcongr
      _ = 2 * A ^ 2 * f m + 2 * B ^ 2 * f (m + 1) := by simp only [hf]; ring
  have hsum : Summable fun m => 2 * A ^ 2 * f m + 2 * B ^ 2 * f (m + 1) :=
    (hc.mul_left _).add (hfs1.mul_left _)
  have hS : Summable (fun m : ℕ => 2 * a * m * ‖α m * c m + β m * c (m + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hle hsum
  refine ⟨hS, ?_⟩
  have h1 := hS.tsum_le_tsum hle hsum
  have h2 : ∑' m, (2 * A ^ 2 * f m + 2 * B ^ 2 * f (m + 1)) =
      2 * A ^ 2 * ∑' m, f m + 2 * B ^ 2 * ∑' m, f (m + 1) := by
    rw [(hc.mul_left _).tsum_add (hfs1.mul_left _), tsum_mul_left, tsum_mul_left]
  have h3 : ∑' n, f n = f 0 + ∑' n, f (n + 1) := hc.tsum_eq_zero_add
  have h4 := hf0 0
  have h5 : 0 ≤ 2 * B ^ 2 * f 0 := by positivity
  show _ ≤ 2 * (A ^ 2 + B ^ 2) * ∑' n, f n
  nlinarith

/-- **The derivative bound for `B_z^{reg}`** (Lemma `centralprojv4:frame`):
`‖(B_z^{reg}u)'‖² ≤ 16‖u'‖²` on the form domain, for `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a`. -/
theorem frameBreg_form_bound {ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (z : ℂ) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    frameBreg ha ν μ z u ∈ formDomain ha ∧
      formNormSq ha (frameBreg ha ν μ z u) ≤ 16 * formNormSq ha u := by
  have h1 : 1 + |μ| / a ≤ 2 := by
    have : |μ| / a ≤ 1 := by rw [abs_of_nonneg hμ0, div_le_one ha]; exact hμa
    linarith
  have h2 : 4 * |1 - ν| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hb := form_coeff_bound (c := ((hermiteBasis ha).repr u : ℕ → ℂ))
    (α := bregDiag a μ z) (β := bregShift a ν z) ha.le zero_le_two
    (fun m _ => (bregDiag_le ha μ z m).trans h1) (fun m _ => (bregShift_le ha ν z m).trans h2) hu
  have e : (fun m : ℕ => 2 * a * m *
      ‖((hermiteBasis ha).repr (frameBreg ha ν μ z u) : ℕ → ℂ) m‖ ^ 2) =
      fun m : ℕ => 2 * a * m * ‖bregDiag a μ z m * ((hermiteBasis ha).repr u : ℕ → ℂ) m +
        bregShift a ν z m * ((hermiteBasis ha).repr u : ℕ → ℂ) (m + 1)‖ ^ 2 := by
    funext m; rw [repr_frameBreg]
  refine ⟨?_, ?_⟩
  · show Summable _
    rw [e]; exact hb.1
  · unfold formNormSq
    rw [e]
    calc _ ≤ 2 * (2 ^ 2 + 2 ^ 2) * ∑' n : ℕ, 2 * a * n *
          ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := hb.2
      _ = 16 * ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by ring

/-! ### Holomorphy of `z ↦ B_z^{reg}` -/

/-- The derivative of the diagonal coefficients: `μ/(w + 2an)²` for `n ≥ 1`. -/
noncomputable def bregDiagD (a μ : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  if n = 0 ∨ a / 2 < ‖w‖ then 0 else μ * resCoeff a w n ^ 2

/-- The derivative of the shift coefficients: `-(1-ν)a√((2n+2)(2n+1))/(w + 2an)²` for `n ≥ 1`. -/
noncomputable def bregShiftD (a ν : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  if n = 0 ∨ a / 2 < ‖w‖ then 0 else
    -((((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) * resCoeff a w n ^ 2)

lemma sqrt_shift_le (n : ℕ) : √((2 * (n : ℝ) + 2) * (2 * n + 1)) ≤ 2 * n + 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.sqrt_le_iff]; constructor <;> nlinarith

lemma bregDiagD_le (ha : 0 < a) (μ : ℝ) (w : ℂ) (n : ℕ) : ‖bregDiagD a μ w n‖ ≤ |μ| / a ^ 2 := by
  unfold bregDiagD
  split_ifs with h
  · rw [norm_zero]; positivity
  · push_neg at h
    obtain ⟨hn, hw⟩ := h
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hr := resCoeff_le_small ha hw hn1
    have hr2 : ‖resCoeff a w n‖ ^ 2 ≤ (a ^ 2)⁻¹ := by
      calc ‖resCoeff a w n‖ ^ 2 ≤ ((a * n)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
        _ ≤ (a ^ 2)⁻¹ := by
          rw [inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (by nlinarith) 2)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)

lemma bregShiftD_le (ha : 0 < a) (ν : ℝ) (w : ℂ) (n : ℕ) :
    ‖bregShiftD a ν w n‖ ≤ 4 * |1 - ν| / a := by
  unfold bregShiftD
  split_ifs with h
  · rw [norm_zero]; positivity
  · push_neg at h
    obtain ⟨hn, hw⟩ := h
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hr := resCoeff_le_small ha hw hn1
    have hs := sqrt_shift_le n
    rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ha,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : √((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a w n‖ ^ 2 ≤
        (2 * n + 2) * ((a * n)⁻¹) ^ 2 :=
      mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity) (by positivity)
    have h3 : a * ((2 * n + 2) * ((a * n)⁻¹) ^ 2) ≤ 4 / a := by
      rw [show a * ((2 * n + 2) * ((a * n)⁻¹) ^ 2) = (2 * n + 2) / (a * n ^ 2) by
        field_simp]
      rw [div_le_div_iff₀ (by positivity) ha]
      have h4 : 2 * (n : ℝ) + 2 ≤ 4 * n ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 ha.le]
    calc |1 - ν| * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a w n‖ ^ 2 =
        |1 - ν| * (a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖resCoeff a w n‖ ^ 2)) := by ring
      _ ≤ |1 - ν| * (a * ((2 * n + 2) * ((a * n)⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ha.le) (abs_nonneg _)
      _ ≤ |1 - ν| * (4 / a) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 4 * |1 - ν| / a := by ring

/-- The derivative of `z ↦ B_z^{reg}` in Hermite coordinates. -/
noncomputable def bregLD (ha : 0 < a) (ν μ : ℝ) (w : ℂ) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  lpDiag (bregDiagD a μ w) (|μ| / a ^ 2) (by positivity) (bregDiagD_le ha μ w) +
    (lpDiag (bregShiftD a ν w) (4 * |1 - ν| / a) (by positivity) (bregShiftD_le ha ν w)).comp
      lpShift

/-- Diagonal multipliers combine linearly. -/
lemma lpDiag_sub_sub_smul (d₁ d₂ d₃ e : ℕ → ℂ) {D₁ D₂ D₃ E : ℝ} (h₁0 : 0 ≤ D₁) (h₂0 : 0 ≤ D₂)
    (h₃0 : 0 ≤ D₃) (hE0 : 0 ≤ E) (h₁ : ∀ n, ‖d₁ n‖ ≤ D₁) (h₂ : ∀ n, ‖d₂ n‖ ≤ D₂)
    (h₃ : ∀ n, ‖d₃ n‖ ≤ D₃) (hE : ∀ n, ‖e n‖ ≤ E) (c : ℂ)
    (he : ∀ n, e n = d₁ n - d₂ n - c * d₃ n) :
    lpDiag d₁ D₁ h₁0 h₁ - lpDiag d₂ D₂ h₂0 h₂ - c • lpDiag d₃ D₃ h₃0 h₃ = lpDiag e E hE0 hE := by
  ext x : 1
  apply lp.ext; funext n
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, lpDiag_apply, smul_eq_mul, he]
  ring

/-- The second-order remainder of `z ↦ B_z^{reg}` in Hermite coordinates:
`‖L_z - L_w - (z - w)L_w'‖ ≤ (|μ|/a³ + 4|1 - ν|/a²)|z - w|²` for `|z|, |w| ≤ a/2`. -/
theorem bregL_remainder (ha : 0 < a) (ν μ : ℝ) {z w : ℂ} (hz : ‖z‖ ≤ a / 2)
    (hw : ‖w‖ ≤ a / 2) :
    ‖bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w‖ ≤
      (|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) * ‖z - w‖ ^ 2 := by
  have hz' : ¬ (a / 2 < ‖z‖) := not_lt.mpr hz
  have hw' : ¬ (a / 2 < ‖w‖) := not_lt.mpr hw
  -- the coefficient remainders
  set eD : ℕ → ℂ := fun n => if n = 0 then 0 else
    -(μ * (z - w) ^ 2 * resCoeff a w n ^ 2 * resCoeff a z n) with heD
  set eS : ℕ → ℂ := fun n => if n = 0 then 0 else
    (((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) * (z - w) ^ 2 *
      resCoeff a w n ^ 2 * resCoeff a z n with heS
  have hr3 : ∀ n : ℕ, 1 ≤ n → ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ ≤ ((a * n)⁻¹) ^ 3 := by
    intro n hn
    have h1 := resCoeff_le_small ha hw hn
    have h2 := resCoeff_le_small ha hz hn
    calc ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ ≤ ((a * n)⁻¹) ^ 2 * (a * n)⁻¹ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (by positivity)
      _ = ((a * n)⁻¹) ^ 3 := by ring
  have heD_le : ∀ n, ‖eD n‖ ≤ |μ| / a ^ 3 * ‖z - w‖ ^ 2 := by
    intro n
    simp only [heD]
    split_ifs with hn
    · rw [norm_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h3 := hr3 n hn1
      have h4 : ((a * n)⁻¹) ^ 3 ≤ (a ^ 3)⁻¹ := by
        rw [inv_pow]; exact inv_anti₀ (by positivity) (by
          have : a ^ 3 ≤ (a * n) ^ 3 := pow_le_pow_left₀ ha.le (by nlinarith) 3
          exact this)
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      calc |μ| * ‖z - w‖ ^ 2 * ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ =
          |μ| * ‖z - w‖ ^ 2 * (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖) := by ring
        _ ≤ |μ| * ‖z - w‖ ^ 2 * (a ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        _ = |μ| / a ^ 3 * ‖z - w‖ ^ 2 := by ring
  have heS_le : ∀ n, ‖eS n‖ ≤ 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := by
    intro n
    simp only [heS]
    split_ifs with hn
    · rw [norm_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h3 := hr3 n hn1
      have hs := sqrt_shift_le n
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ha,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h5 : a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
          (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖)) ≤ 4 / a ^ 2 := by
        calc a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
              (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖)) ≤
            a * ((2 * n + 2) * ((a * n)⁻¹) ^ 3) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hs h3 (by positivity) (by positivity)) ha.le
          _ = (2 * n + 2) / (a ^ 2 * n ^ 3) := by field_simp
          _ ≤ 4 / a ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : (n : ℝ) ≤ n ^ 3 := by
                have h1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
                nlinarith
              nlinarith
      calc |1 - ν| * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖z - w‖ ^ 2 *
            ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ =
          |1 - ν| * ‖z - w‖ ^ 2 * (a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
            (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖))) := by ring
        _ ≤ |1 - ν| * ‖z - w‖ ^ 2 * (4 / a ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := by ring
  -- the remainder operator is diagonal plus diagonal-after-shift
  have hdiff : ∀ n : ℕ, 1 ≤ n → resCoeff a z n - resCoeff a w n =
      -((z - w) * resCoeff a z n * resCoeff a w n) := by
    intro n hn
    have h1 := resCoeff_mul_small ha hz hn
    have h2 := resCoeff_mul_small ha hw hn
    linear_combination resCoeff a w n * h1 - resCoeff a z n * h2
  have hD := lpDiag_sub_sub_smul (bregDiag a μ z) (bregDiag a μ w) (bregDiagD a μ w) eD
    (by positivity) (by positivity) (by positivity) (by positivity) (bregDiag_le ha μ z)
    (bregDiag_le ha μ w) (bregDiagD_le ha μ w) heD_le (z - w) (fun n => by
      simp only [heD, bregDiag, bregDiagD, hz', hw', or_false]
      split_ifs with hn
      · ring
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have h3 := hdiff n hn1
        linear_combination (μ : ℂ) * h3 - (μ : ℂ) * (z - w) * resCoeff a w n * h3)
  have hS := lpDiag_sub_sub_smul (bregShift a ν z) (bregShift a ν w) (bregShiftD a ν w) eS
    (by positivity) (by positivity) (by positivity) (by positivity) (bregShift_le ha ν z)
    (bregShift_le ha ν w) (bregShiftD_le ha ν w) heS_le (z - w) (fun n => by
      simp only [heS, bregShift, bregShiftD, hz', hw', or_false, dilShift]
      split_ifs with hn
      · ring
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have h3 := hdiff n hn1
        linear_combination (-((((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ))) *
          h3 + ((((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ)) * (z - w) *
            resCoeff a w n * h3)
  have hsplit : bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w =
      lpDiag eD (|μ| / a ^ 3 * ‖z - w‖ ^ 2) (by positivity) heD_le +
        (lpDiag eS (4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2) (by positivity) heS_le).comp lpShift := by
    rw [← hD, ← hS]
    simp only [bregL, bregLD, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      smul_add]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have n1 := lpDiag_norm_le eD (|μ| / a ^ 3 * ‖z - w‖ ^ 2) (by positivity) heD_le
  have n2 : ‖(lpDiag eS (4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2) (by positivity) heS_le).comp
      lpShift‖ ≤ 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 * 1 :=
          mul_le_mul (lpDiag_norm_le _ _ _ _) lpShift_norm_le (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  calc _ ≤ |μ| / a ^ 3 * ‖z - w‖ ^ 2 + 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := add_le_add n1 n2
    _ = (|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) * ‖z - w‖ ^ 2 := by ring

theorem hasDerivAt_bregL (ha : 0 < a) (ν μ : ℝ) {w : ℂ} (hw : ‖w‖ < a / 2) :
    HasDerivAt (bregL ha ν μ) (bregLD ha ν μ w) w := by
  rw [hasDerivAt_iff_isLittleO]
  have hmem : Metric.ball (0 : ℂ) (a / 2) ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
  have hO : (fun z => bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w) =O[𝓝 w]
      (fun z => ‖z - w‖ ^ 2) := by
    refine IsBigO.of_bound (|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) ?_
    filter_upwards [hmem] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_pow, norm_norm]
    exact bregL_remainder ha ν μ hz.le hw.le
  exact hO.trans_isLittleO (isLittleO_pow_sub_sub w one_lt_two)

/-- `T ↦ hermOp T` as a bounded linear map. -/
noncomputable def hermOpL (ha : 0 < a) :
    (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
  LinearMap.mkContinuous
    { toFun := hermOp ha
      map_add' := fun S T => by
        ext u : 1
        simp only [hermOp_apply, ContinuousLinearMap.add_apply, map_add]
      map_smul' := fun c T => by
        ext u : 1
        simp only [hermOp_apply, ContinuousLinearMap.smul_apply, map_smul, RingHom.id_apply] }
    1 (fun T => by rw [one_mul]; exact norm_hermOp_le ha T)

/-- **`z ↦ B_z^{reg}` is complex differentiable** on `|z| < a/2`. -/
theorem hasDerivAt_frameBreg (ha : 0 < a) (ν μ : ℝ) {w : ℂ} (hw : ‖w‖ < a / 2) :
    HasDerivAt (frameBreg ha ν μ) (hermOp ha (bregLD ha ν μ w)) w :=
  (hermOpL ha).hasFDerivAt.comp_hasDerivAt w (hasDerivAt_bregL ha ν μ hw)

theorem differentiableOn_frameBreg (ha : 0 < a) (ν μ : ℝ) :
    DifferentiableOn ℂ (frameBreg ha ν μ) (Metric.ball 0 (a / 2)) := fun w hw => by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact (hasDerivAt_frameBreg ha ν μ hw).differentiableAt.differentiableWithinAt

/-- **`B_z^{reg}` is holomorphic at zero** (Lemma `centralprojv4:frame`): analytic on `|z| < a/2`. -/
theorem analyticAt_frameBreg (ha : 0 < a) (ν μ : ℝ) : AnalyticAt ℂ (frameBreg ha ν μ) 0 :=
  (differentiableOn_frameBreg ha ν μ).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))

/-! ### The residue `D = P_t((1 - ν)∂² - μ)` -/

/-- `P_t𝒜₁ = 0`: the constant mode of `𝒜₁u` vanishes. -/
theorem ouGen_coeff_zero (ha : 0 < a) (u : ouDomain ha) :
    ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) 0 = 0 := by
  rw [repr_ouGen]; simp

/-- **`D = P_t((1 - ν)∂² - μ)` on the Hermite functions**: `((1 - ν)∂² - μ)hₙ ∈ 𝓗` and `Dhₙ` is its
`h₀`-component times `h₀`. -/
theorem frameD_hermite (ha : 0 < a) (ν μ : ℝ) (n : ℕ) :
    ∃ g : Lp ℂ 2 (ouMeasure a),
      (g : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => (((1 - ν) * hermDeriv2 a n x - μ * hermFun a n x : ℝ) : ℂ)) ∧
      frameD ha ν μ (hermiteBasis ha n) =
        ((hermiteBasis ha).repr g : ℕ → ℂ) 0 • hermiteBasis ha 0 := by
  rcases n with _ | n
  · refine ⟨(-(μ : ℂ)) • hermiteBasis ha 0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul (-(μ : ℂ)) (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)),
        hermiteBasis_apply ha 0] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      have : hermDeriv2 a 0 x = 0 := by simp [hermDeriv2]
      rw [this]; push_cast; ring
    · rw [frameD_apply]
      congr 1
      simp only [map_sub, map_smul, HilbertBasis.repr_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
      simp
  · refine ⟨((((1 - ν) * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ)) • hermiteBasis ha n -
      (μ : ℂ) • hermiteBasis ha (n + 1), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_sub ((((1 - ν) * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) :
          ℂ) • hermiteBasis ha n) ((μ : ℂ) • hermiteBasis ha (n + 1)),
        Lp.coeFn_smul ((((1 - ν) * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ))
          (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)),
        Lp.coeFn_smul (μ : ℂ) (hermiteBasis ha (n + 1) : Lp ℂ 2 (ouMeasure a)),
        hermiteBasis_apply ha n, hermiteBasis_apply ha (n + 1)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul,
        smul_eq_mul, hermFun_second ha n x]
      push_cast; ring
    · rw [frameD_apply]
      congr 1
      simp only [map_sub, map_smul, HilbertBasis.repr_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
      rcases n with _ | n
      · norm_num
      · simp

/-- **Lemma `centralprojv4:frame`** (packaged): for `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a` and
`0 < |z| ≤ a/32`: `B_z = B_z^{reg} + D/z` (equation `centralprojv4:Bsplit`), `‖B_z^{reg}‖ ≤ 4`,
`B_z^{reg}h₀ = h₀`, `‖(B_z^{reg}u)'‖² ≤ 16‖u'‖²` on the form domain, and `z ↦ B_z^{reg}` is
analytic at `0`. -/
theorem centralprojv4_frame {ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ a / 32) :
    ∃ hre : -(a / 8) ≤ z.re,
      frameB ha hre hz0 ν μ = frameBreg ha ν μ z + z⁻¹ • frameD ha ν μ ∧
      ‖frameBreg ha ν μ z‖ ≤ 4 ∧
      frameBreg ha ν μ z (hermiteBasis ha 0) = hermiteBasis ha 0 ∧
      (∀ u ∈ formDomain ha, frameBreg ha ν μ z u ∈ formDomain ha ∧
        formNormSq ha (frameBreg ha ν μ z u) ≤ 16 * formNormSq ha u) ∧
      AnalyticAt ℂ (frameBreg ha ν μ) 0 := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := neg_abs_le z.re
  have hre : -(a / 8) ≤ z.re := by linarith
  exact ⟨hre, frameB_split ha hre hz0 (by linarith) ν μ,
    norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z, frameBreg_hermite_zero ha ν μ z,
    fun u hu => frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hu, analyticAt_frameBreg ha ν μ⟩

end ThermoBlowup
