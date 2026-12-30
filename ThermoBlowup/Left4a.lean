/-
# Regularized Carleman–Fredholm determinant `det₂` for Hilbert–Schmidt operators

Self-contained functional analysis for `det₂(I - A)` on a separable complex Hilbert space `H`
with a countable orthonormal basis `b : HilbertBasis ℕ ℂ H` (instantiated with `hermiteBasis ha`
in `Left4.lean` for Lemma `centralv4:pole-count`):

1. **Finite-dimensional `det₂`** for `M : Matrix (Fin n) (Fin n) ℂ`:
   - Householder reflections and **Hadamard's inequality** `‖det B‖² ≤ ∏_j ∑_i ‖B i j‖²`;
   - Carleman growth bound `‖matDet2 M‖ ≤ exp((1/2) * ‖M‖_F²)`;
   - Cauchy derivative estimate + MVT → global Frobenius-Lipschitz bound
     `‖matDet2 X - matDet2 Y‖ ≤ ‖X - Y‖_F * exp((1/2) * (‖X‖_F + ‖Y‖_F + 1)²)`;
   - Multiplicative identity `matDet2 (X + Y - X * Y) = matDet2 X * matDet2 Y * exp(-tr(X * Y))`,
     Sylvester commutativity `matDet2 (X * Y) = matDet2 (Y * X)`, zero-padding invariance,
     and Jacobi's formula for `deriv (matDet2 ∘ M)`.
2. **Infinite-dimensional `det₂ b A`** for Hilbert–Schmidt `A : H →L[ℂ] H`:
   - Defined as `limUnder atTop (fun n => matDet2 (matComp b n A))`;
   - Convergence of finite compressions, global growth & HS-Lipschitz bounds, multiplicative
     identity `det2_mul`, non-vanishing on invertible `I - A` (`det2_ne_zero_of_isUnit`), and
     commutativity `det2 b (A * B) = det2 b (B * A)` for HS `A` and bounded `B`.
3. **Analytic family & winding number = trace index**:
   - Holomorphy `det2_differentiableOn` via `TendstoLocallyUniformlyOn.differentiableOn`;
   - Logarithmic derivative `det2_logDeriv`:
     `deriv (det2 b ∘ S) z / det2 b (S z) = -btr b ((Ring.inverse (1 - S z) * S z) * S' z)`;
   - Winding-number identity `det2_winding_eq_trace_index`:
     `(2πi)⁻¹ ∮ (det2 b ∘ S)' / (det2 b ∘ S) = (2πi)⁻¹ ∮ -btr((I - S)⁻¹ S')`.
-/
import ThermoBlowup.BasisTrace
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real Matrix

namespace ThermoBlowup.Left

open ThermoBlowup.BasisTrace

/-! ### Small self-contained helpers -/

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hsp : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga hs hsp (hfa.trans hfga)

private lemma tendsto_finset_sum_real {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hsNorm_sq' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    hsNorm b A ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  unfold hsNorm
  exact Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

private lemma parseval_hasSum' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have htgt : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    change (((‖x‖ : ℂ) ^ 2).re) = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htgt] at h
  refine h.congr_fun fun i => ?_
  rw [Complex.reCLM_apply, ← inner_conj_symm x (b i), RCLike.conj_mul]
  change ‖⟪b i, x⟫_ℂ‖ ^ 2 = (((‖⟪b i, x⟫_ℂ‖ : ℂ) ^ 2).re)
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma parseval_summable' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    Summable fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
  (parseval_hasSum' b x).summable

private lemma parseval_tsum' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ‖⟪b i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 :=
  (parseval_hasSum' b x).tsum_eq

private lemma adjoint_mul' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X Y : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (X * Y) =
      ContinuousLinearMap.adjoint Y * ContinuousLinearMap.adjoint X :=
  ContinuousLinearMap.adjoint_comp X Y

/-- Trace continuity of products under HS convergence. -/
private lemma tendsto_btr_mul_of_hsNorm {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {An Bn : ℕ → H →L[ℂ] H} {A B : H →L[ℂ] H}
    (hAn : ∀ n, IsHS b (An n)) (hBn : ∀ n, IsHS b (Bn n))
    (hA : IsHS b A) (hB : IsHS b B)
    (hAn_lim : Tendsto (fun n => hsNorm b (An n - A)) atTop (𝓝 0))
    (hBn_lim : Tendsto (fun n => hsNorm b (Bn n - B)) atTop (𝓝 0))
    (hBn_le : ∀ n, hsNorm b (Bn n) ≤ hsNorm b B) :
    Tendsto (fun n => btr b (An n * Bn n)) atTop (𝓝 (btr b (A * B))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun n => hsNorm b (An n - A) * hsNorm b B +
      hsNorm b A * hsNorm b (Bn n - B)) atTop
      (𝓝 (0 * hsNorm b B + hsNorm b A * 0)) :=
    (hAn_lim.mul (tendsto_const_nhds (x := hsNorm b B))).add
      ((tendsto_const_nhds (x := hsNorm b A)).mul hBn_lim)
  simp only [zero_mul, mul_zero, add_zero] at hdom
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdom
  have hsplit : btr b (An n * Bn n) - btr b (A * B) =
      btr b ((An n - A) * Bn n) + btr b (A * (Bn n - B)) := by
    have hs : An n * Bn n - A * B = (An n - A) * Bn n + A * (Bn n - B) := by
      rw [sub_mul, mul_sub]; abel
    rw [← btr_sub b (isTC_mul b (hAn n) (hBn n)) (isTC_mul b hA hB), hs,
      btr_add b (isTC_mul b (IsHS.sub b (hAn n) hA) (hBn n))
        (isTC_mul b hA (IsHS.sub b (hBn n) hB))]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_btr_mul_le b (IsHS.sub b (hAn n) hA) (hBn n)).trans
      (mul_le_mul_of_nonneg_left (hBn_le n) (hsNorm_nonneg _ _)))
    (norm_btr_mul_le b hA (IsHS.sub b (hBn n) hB)))

/-! ## 1. Finite-dimensional `det₂`, Hadamard's inequality, and Jacobi's formula -/

section FiniteDim

/-- The Frobenius (Hilbert–Schmidt) norm of a complex `n × n` matrix. -/
noncomputable def matFrob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2)

/-- The finite-dimensional regularized determinant `det₂(I - M) = det(I - M) · exp(tr M)`. -/
noncomputable def matDet2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 - M).det * Complex.exp M.trace

lemma matFrob_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matFrob M :=
  Real.sqrt_nonneg _

lemma matFrob_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matFrob M ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  unfold matFrob
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma matFrob_zero (n : ℕ) : matFrob (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [matFrob]

lemma matFrob_eq_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} :
    matFrob M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 = 0 := by
      rw [← matFrob_sq, h]; ring
    ext i j
    have hi : ∑ j : Fin n, ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsq i (Finset.mem_univ i)
    have hij : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; exact matFrob_zero n

lemma matFrob_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    matFrob (c • M) = ‖c‖ * matFrob M := by
  unfold matFrob
  have h : ∑ i : Fin n, ∑ j : Fin n, ‖(c • M) i j‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma matFrob_add_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    matFrob (X + Y) ≤ matFrob X + matFrob Y := by
  have hcs : (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2) * (∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
    simpa only [Fintype.sum_prod_type] using h1
  have hcs' : ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖ ≤ matFrob X * matFrob Y := by
    have hsq : (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤ (matFrob X * matFrob Y) ^ 2 := by
      rw [mul_pow, matFrob_sq, matFrob_sq]; exact hcs
    have hnn1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (sq_le_sq₀ hnn1 (mul_nonneg (matFrob_nonneg _) (matFrob_nonneg _))).mp hsq
  have hsq : matFrob (X + Y) ^ 2 ≤ (matFrob X + matFrob Y) ^ 2 := by
    rw [matFrob_sq]
    have hpt : ∑ i : Fin n, ∑ j : Fin n, ‖(X + Y) i j‖ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.add_apply]
      have h1 : ‖X i j + Y i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_add_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [show (‖X i j‖ + ‖Y i j‖) ^ 2 =
        ‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2 by ring]
    have hsp : ∑ i : Fin n, ∑ j : Fin n, (‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2) =
        matFrob X ^ 2 + 2 * (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖) + matFrob Y ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, matFrob_sq]
    linarith [show (matFrob X + matFrob Y) ^ 2 =
      matFrob X ^ 2 + 2 * (matFrob X * matFrob Y) + matFrob Y ^ 2 by ring]
  exact (sq_le_sq₀ (matFrob_nonneg _) (add_nonneg (matFrob_nonneg _) (matFrob_nonneg _))).mp hsq

/-- Column-squared Euclidean norm helper. -/
private noncomputable def colNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2

private lemma colNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ colNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

/-- Householder reflection on `ℂ^{n+1}` mapping a unit vector `u` to `α • e₀` with `|α| = 1`. -/
private lemma exists_householder {n : ℕ} (u : Fin (n + 1) → ℂ) (hu : colNormSq u = 1) :
    ∃ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α : ℂ),
      ‖α‖ = 1 ∧
      H * H = 1 ∧
      H.conjTranspose = H ∧
      (∀ v : Fin (n + 1) → ℂ, colNormSq (H.mulVec v) = colNormSq v) ∧
      H.mulVec u = fun i => if i = 0 then α else 0 := by
  let γ : ℂ := if u 0 = 0 then 1 else -(star (u 0) / (‖u 0‖ : ℂ))
  have hγ_norm : ‖γ‖ = 1 := by
    dsimp only [γ]
    split_ifs with h0
    · simp
    · rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h0), div_self (norm_ne_zero_iff.mpr h0)]
  have hγu0 : γ * u 0 = ((-(‖u 0‖ : ℝ) : ℝ) : ℂ) := by
    dsimp only [γ]
    split_ifs with h0
    · simp [h0]
    · have hne : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [neg_mul, div_mul_eq_mul_div, complex_star_mul_self]
      push_cast
      field_simp
  let w : Fin (n + 1) → ℂ := fun i => γ * u i - if i = 0 then 1 else 0
  have hw_sq : colNormSq w = 2 * (1 + ‖u 0‖) := by
    unfold colNormSq
    have hsum : ∑ i : Fin (n + 1), ‖w i‖ ^ 2 =
        ‖w 0‖ ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖w i‖ ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have husum : ∑ i : Fin (n + 1), ‖u i‖ ^ 2 =
        ‖u 0‖ ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖u i‖ ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖w i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖u i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp only [w, hi0, ite_false, sub_zero, norm_mul, hγ_norm, one_mul]
    have hw0 : ‖w 0‖ ^ 2 = (1 + ‖u 0‖) ^ 2 := by
      have h0 : w 0 = ((-(1 + ‖u 0‖) : ℝ) : ℂ) := by
        dsimp only [w]; simp only [ite_true, hγu0]; push_cast; ring
      rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [hsum, herase, hw0]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖u i‖ ^ 2 = 1 - ‖u 0‖ ^ 2 := by
      unfold colNormSq at hu; linarith
    rw [hrest]; ring
  have hw_pos : 0 < colNormSq w := by rw [hw_sq]; positivity
  let c : ℂ := ((2 / colNormSq w : ℝ) : ℂ)
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := c • Matrix.of fun i j => w i * star (w j)
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 - R
  have hww_sum : ∑ k : Fin (n + 1), star (w k) * w k = ((colNormSq w : ℝ) : ℂ) := by
    simp only [complex_star_mul_self, colNormSq]; push_cast; rfl
  have hRR : R * R = (2 : ℂ) • R := by
    ext i j
    simp only [R, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hfac : ∀ k : Fin (n + 1),
        (c * (w i * star (w k))) * (c * (w k * star (w j))) =
          (c * c * (w i * star (w j))) * (star (w k) * w k) := fun k => by ring
    simp_rw [hfac, ← Finset.mul_sum, hww_sum]
    have hc2 : c * c * ((colNormSq w : ℝ) : ℂ) = 2 * c := by
      dsimp only [c]
      have hne : (colNormSq w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      push_cast; field_simp
    calc (c * c * (w i * star (w j))) * ((colNormSq w : ℝ) : ℂ)
        = (c * c * ((colNormSq w : ℝ) : ℂ)) * (w i * star (w j)) := by ring
      _ = 2 * (c * (w i * star (w j))) := by rw [hc2]; ring
  have hHH : H * H = 1 := by
    dsimp only [H]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hRR]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hHstar : H.conjTranspose = H := by
    ext i j
    simp only [H, R, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_sub, star_mul', star_star]
    have hc_star : star c = c := by simp [c]
    rw [hc_star]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, star_one]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ite_false, star_zero]; ring
  have hHnorm : ∀ v : Fin (n + 1) → ℂ, colNormSq (H.mulVec v) = colNormSq v := by
    intro v
    have hcast : ((colNormSq (H.mulVec v) : ℝ) : ℂ) = ((colNormSq v : ℝ) : ℂ) := by
      have hL : ((colNormSq (H.mulVec v) : ℝ) : ℂ) =
          ∑ i : Fin (n + 1), star (H.mulVec v i) * H.mulVec v i := by
        simp only [complex_star_mul_self, colNormSq]; push_cast; rfl
      have hR : ((colNormSq v : ℝ) : ℂ) = ∑ i : Fin (n + 1), star (v i) * v i := by
        simp only [complex_star_mul_self, colNormSq]; push_cast; rfl
      rw [hL, hR]
      calc ∑ i : Fin (n + 1), star (H.mulVec v i) * H.mulVec v i
          = ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), star (v j) * H.conjTranspose j i) *
              (∑ k : Fin (n + 1), H i k * v k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Matrix.mulVec, dotProduct, star_sum, star_mul',
                  Matrix.conjTranspose_apply]
                congr 1
                refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              star (v j) * ((H.conjTranspose * H) j k) * v k := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), star (v j) * ((1 : Matrix _ _ ℂ) j k) * v k := by
                rw [hHstar, hHH]
        _ = ∑ j : Fin (n + 1), star (v j) * v j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [Matrix.one_apply]
    exact Complex.ofReal_injective hcast
  have hHu : H.mulVec u = fun i => if i = 0 then star γ else 0 := by
    have hwu : ∑ k : Fin (n + 1), star (w k) * (γ * u k) = ((1 + ‖u 0‖ : ℝ) : ℂ) := by
      have hsplit : ∀ k : Fin (n + 1), star (w k) * (γ * u k) =
          ((‖u k‖ ^ 2 : ℝ) : ℂ) - (if k = 0 then γ * u 0 else 0) := by
        intro k
        have h1 : (star γ * star (u k)) * (γ * u k) = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
          calc (star γ * star (u k)) * (γ * u k)
              = (star γ * γ) * (star (u k) * u k) := by ring
            _ = ((‖γ‖ ^ 2 : ℝ) : ℂ) * ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
                  rw [complex_star_mul_self, complex_star_mul_self]
            _ = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by rw [hγ_norm]; simp
        dsimp only [w]
        rw [star_sub, star_mul]
        by_cases hk : k = 0
        · subst hk; simp only [ite_true, star_one, sub_mul, one_mul, mul_comm (star (u 0)) (star γ), h1]
        · simp only [hk, ite_false, star_zero, sub_zero, mul_comm (star (u k)) (star γ), h1]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hγu0]
      have hu' : ∑ k : Fin (n + 1), ((‖u k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have : ∑ k : Fin (n + 1), ((‖u k‖ ^ 2 : ℝ) : ℂ) = ((colNormSq u : ℝ) : ℂ) := by
          unfold colNormSq; push_cast; rfl
        rw [this, hu, Complex.ofReal_one]
      rw [hu']; push_cast; ring
    have hγstar : star γ * γ = 1 := by rw [complex_star_mul_self, hγ_norm]; simp
    have hHγu : H.mulVec (fun k => γ * u k) = fun i => if i = 0 then 1 else 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, H, R, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin (n + 1), (if i = j then (1 : ℂ) else 0) * (γ * u j) = γ * u i := by
        simp
      have h2 : ∑ j : Fin (n + 1), c * (w i * star (w j)) * (γ * u j) =
          (c * ((1 + ‖u 0‖ : ℝ) : ℂ)) * w i := by
        have hfac : ∀ j, c * (w i * star (w j)) * (γ * u j) =
            (c * w i) * (star (w j) * (γ * u j)) := fun j => by ring
        simp_rw [hfac, ← Finset.mul_sum, hwu]; ring
      have hc1 : c * ((1 + ‖u 0‖ : ℝ) : ℂ) = 1 := by
        dsimp only [c]; rw [hw_sq]
        have hne : ((1 + ‖u 0‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [norm_nonneg (u 0)])
        push_cast at hne ⊢; field_simp
      rw [h1, h2, hc1, one_mul]
      dsimp only [w]; ring
    ext i
    have hlin : H.mulVec u i = star γ * H.mulVec (fun k => γ * u k) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc H i k * u k = (star γ * γ) * (H i k * u k) := by rw [hγstar, one_mul]
        _ = star γ * (H i k * (γ * u k)) := by ring
    rw [hlin, hHγu]
    by_cases hi : i = 0 <;> simp [hi]
  exact ⟨H, star γ, by rw [norm_star, hγ_norm], hHH, hHstar, hHnorm, hHu⟩

/-- **Hadamard's inequality** for complex square matrices:
`‖det B‖² ≤ ∏_j ∑_i ‖B i j‖²`. -/
theorem hadamard_det_sq : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ),
    ‖B.det‖ ^ 2 ≤ ∏ j : Fin n, ∑ i : Fin n, ‖B i j‖ ^ 2
  | 0, B => by simp
  | n + 1, B => by
    let col0 : Fin (n + 1) → ℂ := fun i => B i 0
    by_cases h0 : colNormSq col0 = 0
    · have hcol0 : ∀ i : Fin (n + 1), B i 0 = 0 := by
        intro i
        have hi : ‖B i 0‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have hdet0 : B.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
      rw [hdet0, norm_zero, zero_pow two_ne_zero]
      exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hpos : 0 < colNormSq col0 := lt_of_le_of_ne (colNormSq_nonneg col0) (Ne.symm h0)
      let r : ℝ := Real.sqrt (colNormSq col0)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = colNormSq col0 := Real.sq_sqrt hpos.le
      let u : Fin (n + 1) → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * col0 i
      have hu : colNormSq u = 1 := by
        unfold colNormSq
        have h : ∑ i : Fin (n + 1), ‖u i‖ ^ 2 = r⁻¹ ^ 2 * colNormSq col0 := by
          unfold colNormSq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr), mul_pow]
        rw [h, ← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
      obtain ⟨H, α, hα, hHH, -, hHnorm, hHu⟩ := exists_householder u hu
      have hHdet : ‖H.det‖ = 1 := by
        have h1 : ‖H.det‖ ^ 2 = 1 := by
          have := congrArg Matrix.det hHH
          rw [Matrix.det_mul, Matrix.det_one] at this
          have hn := congrArg norm this
          rw [norm_mul, norm_one] at hn
          nlinarith
        rcases sq_eq_one_iff.mp h1 with h | h
        · exact h
        · linarith [norm_nonneg H.det]
      let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := H * B
      have hCdet : ‖C.det‖ = ‖B.det‖ := by
        rw [Matrix.det_mul, norm_mul, hHdet, one_mul]
      have hCcol : ∀ j : Fin (n + 1), (fun i => C i j) = H.mulVec (fun i => B i j) := by
        intro j; ext i; rfl
      have hCcol0 : ∀ i : Fin (n + 1), C i 0 = if i = 0 then (r : ℂ) * α else 0 := by
        intro i
        have h1 : C i 0 = (r : ℂ) * H.mulVec u i := by
          simp only [C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, u, col0]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          push_cast; field_simp
        rw [h1, hHu]
        by_cases hi : i = 0 <;> simp [hi]
      have hlap : C.det = ((r : ℂ) * α) * (C.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, (-1) ^ (i.succ : ℕ) * C i.succ 0 *
            (C.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
          rw [hCcol0 i.succ]
          simp [hne]
        rw [hrest, add_zero, hCcol0 0]
        simp [Fin.succAbove_zero]
      have hsub := hadamard_det_sq (C.submatrix Fin.succ Fin.succ)
      have hsub_le : ∏ j : Fin n, ∑ i : Fin n, ‖(C.submatrix Fin.succ Fin.succ) i j‖ ^ 2 ≤
          ∏ j : Fin n, ∑ i : Fin (n + 1), ‖B i j.succ‖ ^ 2 := by
        refine finset_prod_le_prod_real Finset.univ _ _
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun j _ => ?_
        have hcol_eq : ∑ i : Fin (n + 1), ‖B i j.succ‖ ^ 2 = ∑ i : Fin (n + 1), ‖C i j.succ‖ ^ 2 := by
          have := hHnorm (fun i => B i j.succ)
          rw [← hCcol j.succ] at this
          exact this.symm
        rw [hcol_eq, Fin.sum_univ_succ]
        simp only [Matrix.submatrix_apply]
        linarith [sq_nonneg ‖C 0 j.succ‖]
      rw [← hCdet, hlap, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        hα, mul_one, mul_pow, hr2, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (hsub.trans hsub_le) (colNormSq_nonneg col0)

/-- **Carleman bound** for finite-dimensional `det₂`:
`‖det(I - M) · exp(tr M)‖ ≤ exp((1/2) · ‖M‖_F²)`. -/
theorem norm_matDet2_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖matDet2 M‖ ≤ Real.exp ((1 / 2 : ℝ) * matFrob M ^ 2) := by
  have hsq : ‖matDet2 M‖ ^ 2 ≤ Real.exp (matFrob M ^ 2) := by
    unfold matDet2
    rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    have htr : (2 : ℕ) * M.trace.re = ∑ j : Fin n, 2 * (M j j).re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Nat.cast_ofNat, Finset.mul_sum]
    rw [htr, Real.exp_sum]
    have hhad := hadamard_det_sq (1 - M)
    have hprod_le : (∏ j : Fin n, ∑ i : Fin n, ‖(1 - M) i j‖ ^ 2) *
        ∏ j : Fin n, Real.exp (2 * (M j j).re) ≤
        ∏ j : Fin n, Real.exp (∑ i : Fin n, ‖M i j‖ ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      refine finset_prod_le_prod_real Finset.univ _ _
        (fun j _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
        fun j _ => ?_
      have hcol : ∑ i : Fin n, ‖(1 - M) i j‖ ^ 2 =
          1 - 2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2 := by
        have hsplit1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun i => ‖(1 - M) i j‖ ^ 2) (Finset.mem_univ j)).symm
        have hsplit2 := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun i => ‖M i j‖ ^ 2) (Finset.mem_univ j)).symm
        have herase : ∑ i ∈ Finset.univ.erase j, ‖(1 - M) i j‖ ^ 2 =
            ∑ i ∈ Finset.univ.erase j, ‖M i j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Matrix.sub_apply, hij]
        have hdiag : ‖(1 - M) j j‖ ^ 2 = 1 - 2 * (M j j).re + ‖M j j‖ ^ 2 := by
          simp only [Matrix.sub_apply, Matrix.one_apply_eq]
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
            Complex.one_im]
          ring
        rw [hsplit1, herase, hdiag, hsplit2]; ring
      rw [hcol]
      have h1 : 1 - 2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2 ≤
          Real.exp (-2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2) := by
        linarith [Real.add_one_le_exp (-2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2)]
      calc (1 - 2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2) * Real.exp (2 * (M j j).re)
          ≤ Real.exp (-2 * (M j j).re + ∑ i : Fin n, ‖M i j‖ ^ 2) * Real.exp (2 * (M j j).re) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (∑ i : Fin n, ‖M i j‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
    calc ‖(1 - M).det‖ ^ 2 * ∏ j : Fin n, Real.exp (2 * (M j j).re)
        ≤ (∏ j : Fin n, ∑ i : Fin n, ‖(1 - M) i j‖ ^ 2) *
            ∏ j : Fin n, Real.exp (2 * (M j j).re) :=
          mul_le_mul_of_nonneg_right hhad (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∏ j : Fin n, Real.exp (∑ i : Fin n, ‖M i j‖ ^ 2) := hprod_le
      _ = Real.exp (∑ j : Fin n, ∑ i : Fin n, ‖M i j‖ ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (matFrob M ^ 2) := by rw [matFrob_sq, Finset.sum_comm]
  have hsq2 : ‖matDet2 M‖ ^ 2 ≤ (Real.exp ((1 / 2 : ℝ) * matFrob M ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * matFrob M ^ 2) = matFrob M ^ 2 := by push_cast; ring
    rw [this]; exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq2

/-- Cauchy's derivative bound on a circle: if `f` is entire and `‖f z‖ ≤ M` on `sphere c R` (`R > 0`),
then `‖deriv f c‖ ≤ M / R`. -/
lemma norm_deriv_le_of_sphere {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hd : DiffContOnCl ℂ f (ball c R) := hf.differentiableOn.diffContOnCl
  have hci := hd.deriv_eq_smul_circleIntegral hR
  have hnorm_eq : ‖(2 * ↑Real.pi * Complex.I) • deriv f c‖ = 2 * Real.pi * ‖deriv f c‖ := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hbound : ∀ z ∈ sphere c R, ‖(1 / (z - c) ^ 2) • f z‖ ≤ M / R ^ 2 := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hz, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb z (mem_sphere.mpr (by rw [dist_eq_norm]; exact hz)))
      (sq_nonneg R)
  have hle := circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound
  rw [hci, hnorm_eq] at hle
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle' : 2 * Real.pi * ‖deriv f c‖ ≤ 2 * Real.pi * (M / R) := by
    calc 2 * Real.pi * ‖deriv f c‖ ≤ 2 * Real.pi * R * (M / R ^ 2) := hle
      _ = 2 * Real.pi * (M / R) := by field_simp
  exact le_of_mul_le_mul_left hle' h2pi

/-- Derivative of a finite product of differentiable complex functions. -/
private lemma hasDerivAt_finset_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (f f' : α → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i z) z) :
    HasDerivAt (fun w => ∏ i ∈ s, f i w)
      (∑ i ∈ s, f' i z * ∏ j ∈ s.erase i, f j z) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have heq : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [heq]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : a ≠ i := fun h => ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hia, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
    rw [her, Finset.prod_insert (by simp [ha])]
    ring

/-- **Jacobi's formula** for the derivative of `Matrix.det`. -/
theorem hasDerivAt_matDet {n : ℕ} {M M' : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hM : ∀ i j, HasDerivAt (fun w => M w i j) (M' z i j) z) :
    HasDerivAt (fun w => (M w).det) (((M z).adjugate * M' z).trace) z := by
  have heq : (fun w => (M w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, M w (σ j) j := by
    ext w
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hsum : HasDerivAt
      (fun w => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, M w (σ j) j)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ k : Fin n, M' z (σ k) k * ∏ j ∈ Finset.univ.erase k, M z (σ j) j) z := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    exact (hasDerivAt_finset_prod Finset.univ (fun j w => M w (σ j) j)
      (fun j w => M' w (σ j) j) fun j _ => hM (σ j) j).const_mul _
  refine hsum.congr_deriv ?_
  have hswap : (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ k : Fin n, M' z (σ k) k * ∏ j ∈ Finset.univ.erase k, M z (σ j) j) =
      ∑ k : Fin n, ((M z).updateCol k (fun i => M' z i k)).det := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.mem_erase.mp hj).1]
  rw [hswap]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- Differentiability of `z ↦ matDet2 (M z)` for any differentiable matrix family. -/
theorem hasDerivAt_matDet2_adj {n : ℕ} {M M' : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hM : ∀ i j, HasDerivAt (fun w => M w i j) (M' z i j) z) :
    HasDerivAt (fun w => matDet2 (M w))
      (-(((1 - M z).adjugate * M' z).trace) * Complex.exp (M z).trace +
        (1 - M z).det * (Complex.exp (M z).trace * (M' z).trace)) z := by
  have h1 : HasDerivAt (fun w => (1 - M w).det) (-(((1 - M z).adjugate * M' z).trace)) z := by
    have hsub : ∀ i j, HasDerivAt (fun w => (1 - M w) i j) ((-M' z) i j) z := fun i j => by
      have hd := ((hasDerivAt_const z ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).sub
        (hM i j)).congr_deriv (zero_sub (M' z i j))
      exact hd
    have hd := hasDerivAt_matDet (M := fun w => 1 - M w) (M' := fun w => -M' w) hsub
    refine hd.congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.trace_neg]
  have htr : HasDerivAt (fun w => (M w).trace) (M' z).trace z := by
    unfold Matrix.trace Matrix.diag
    exact HasDerivAt.fun_sum fun i _ => hM i i
  have hexp : HasDerivAt (fun w => Complex.exp (M w).trace)
      (Complex.exp (M z).trace * (M' z).trace) z := htr.cexp
  exact h1.mul hexp

/-- **Jacobi's logarithmic derivative formula for `matDet2`**: when `1 - M z` is invertible,
`(matDet2 ∘ M)'(z) = matDet2 (M z) * (-(((Ring.inverse (1 - M z) - 1) * M' z).trace))`. -/
theorem hasDerivAt_matDet2 {n : ℕ} {M M' : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hM : ∀ i j, HasDerivAt (fun w => M w i j) (M' z i j) z)
    (hu : IsUnit (1 - M z)) :
    HasDerivAt (fun w => matDet2 (M w))
      (matDet2 (M z) * (-(((Ring.inverse (1 - M z) - 1) * M' z).trace))) z := by
  have hd := hasDerivAt_matDet2_adj hM
  refine hd.congr_deriv ?_
  have hadj : (1 - M z).adjugate = (1 - M z).det • Ring.inverse (1 - M z) := by
    have hmul := Matrix.mul_adjugate (1 - M z)
    have hinv := Ring.inverse_mul_cancel (1 - M z) hu
    calc (1 - M z).adjugate = 1 * (1 - M z).adjugate := (one_mul _).symm
      _ = Ring.inverse (1 - M z) * (1 - M z) * (1 - M z).adjugate := by rw [hinv]
      _ = Ring.inverse (1 - M z) * ((1 - M z) * (1 - M z).adjugate) := by rw [mul_assoc]
      _ = Ring.inverse (1 - M z) * ((1 - M z).det • 1) := by rw [hmul]
      _ = (1 - M z).det • Ring.inverse (1 - M z) := by rw [Matrix.mul_smul, mul_one]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    sub_mul, one_mul, Matrix.trace_sub]
  unfold matDet2
  ring

/-- **Global Frobenius-Lipschitz bound for finite-dimensional `det₂`**:
`‖matDet2 X - matDet2 Y‖ ≤ ‖X - Y‖_F · exp((1/2) · (‖X‖_F + ‖Y‖_F + 1)²)`. -/
theorem matDet2_lipschitz {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖matDet2 X - matDet2 Y‖ ≤
      matFrob (X - Y) * Real.exp ((1 / 2 : ℝ) * (matFrob X + matFrob Y + 1) ^ 2) := by
  by_cases h0 : matFrob (X - Y) = 0
  · have hXY : X = Y := sub_eq_zero.mp (matFrob_eq_zero_iff.mp h0)
    simp [hXY, matFrob_zero]
  · have hr : 0 < matFrob (X - Y) := lt_of_le_of_ne (matFrob_nonneg _) (Ne.symm h0)
    let D : Matrix (Fin n) (Fin n) ℂ := X - Y
    let f : ℂ → ℂ := fun w => matDet2 (Y + w • D)
    have hf : Differentiable ℂ f := fun w => by
      have hM : ∀ i j, HasDerivAt (fun z => (Y + z • D) i j) (D i j) w := fun i j => by
        have h1 : HasDerivAt (fun z : ℂ => Y i j + z * D i j) (D i j) w := by
          simpa only [one_mul] using ((hasDerivAt_id' w).mul_const (D i j)).const_add (Y i j)
        exact h1
      exact (hasDerivAt_matDet2_adj (M := fun z => Y + z • D) (M' := fun _ => D)
        hM).differentiableAt
    let B : ℝ := Real.exp ((1 / 2 : ℝ) * (matFrob X + matFrob Y + 1) ^ 2)
    have hderiv_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f (t : ℂ)‖ ≤ matFrob D * B := by
      intro t ht
      have hR : 0 < (matFrob D)⁻¹ := inv_pos.mpr hr
      have hbound : ∀ w ∈ sphere (t : ℂ) (matFrob D)⁻¹, ‖f w‖ ≤ B := by
        intro w hw
        rw [mem_sphere, dist_eq_norm] at hw
        have hdecomp : Y + w • D =
            (((1 - t : ℝ) : ℂ) • Y + ((t : ℝ) : ℂ) • X) + (w - (t : ℂ)) • D := by
          ext i j
          simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        have hfrob : matFrob (Y + w • D) ≤ matFrob X + matFrob Y + 1 := by
          rw [hdecomp]
          have h1 := matFrob_add_le (((1 - t : ℝ) : ℂ) • Y + ((t : ℝ) : ℂ) • X) ((w - (t : ℂ)) • D)
          have h2 := matFrob_add_le (((1 - t : ℝ) : ℂ) • Y) (((t : ℝ) : ℂ) • X)
          rw [matFrob_smul, hw, inv_mul_cancel₀ hr.ne'] at h1
          rw [matFrob_smul, matFrob_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
            abs_of_nonneg ht.1] at h2
          have h3 : (1 - t) * matFrob Y ≤ 1 * matFrob Y :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) (matFrob_nonneg Y)
          have h4 : t * matFrob X ≤ 1 * matFrob X :=
            mul_le_mul_of_nonneg_right ht.2 (matFrob_nonneg X)
          linarith
        have hsq : matFrob (Y + w • D) ^ 2 ≤ (matFrob X + matFrob Y + 1) ^ 2 :=
          pow_le_pow_left₀ (matFrob_nonneg _) hfrob 2
        exact (norm_matDet2_le _).trans (Real.exp_le_exp.mpr (by linarith))
      have hcd := norm_deriv_le_of_sphere hR hf hbound
      rwa [div_inv_eq_mul, mul_comm] at hcd
    have hg : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => f (s : ℂ)) (deriv f (t : ℂ)) (Icc 0 1) t :=
      fun t _ => ((hf (t : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hderiv_bound
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hf1 : f (1 : ℝ) = matDet2 X := by
      dsimp only [f, D]; simp [add_sub_cancel]
    have hf0 : f (0 : ℝ) = matDet2 Y := by
      dsimp only [f, D]; simp
    rw [hf1, hf0, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    exact hmvt

lemma matDet2_zero (n : ℕ) : matDet2 (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [matDet2]

/-- Multiplicative identity for finite-dimensional `det₂`:
`det₂(I - (X + Y - XY)) = det₂(I - X) · det₂(I - Y) · exp(-tr(XY))`. -/
theorem matDet2_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    matDet2 (X + Y - X * Y) = matDet2 X * matDet2 Y * Complex.exp (-(X * Y).trace) := by
  unfold matDet2
  have h1 : 1 - (X + Y - X * Y) = (1 - X) * (1 - Y) := by noncomm_ring
  rw [h1, Matrix.det_mul, Matrix.trace_sub, Matrix.trace_add,
    show X.trace + Y.trace - (X * Y).trace = X.trace + (Y.trace + -(X * Y).trace) by ring,
    Complex.exp_add, Complex.exp_add]
  ring

/-- **Sylvester's commutativity identity for finite-dimensional `det₂`**:
`det₂(I - XY) = det₂(I - YX)`. -/
theorem matDet2_comm {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    matDet2 (X * Y) = matDet2 (Y * X) := by
  unfold matDet2
  rw [Matrix.trace_mul_comm]
  congr 1
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 X Y 1
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 (-Y) 1
  have hPQ : P * Q = Matrix.fromBlocks (1 - X * Y) X 0 1 := by
    dsimp only [P, Q]
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg]
  have hQP : Q * P = Matrix.fromBlocks 1 X 0 (1 - Y * X) := by
    dsimp only [P, Q]
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  have hdet : (P * Q).det = (Q * P).det := by rw [Matrix.det_mul, Matrix.det_mul, mul_comm]
  rw [hPQ, hQP, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, one_mul] at hdet
  exact hdet

/-- Zero-padding a matrix from `Fin m` to `Fin n`. -/
def padMat {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if hi : (i : ℕ) < m then if hj : (j : ℕ) < m then M ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Zero-padding preserves `matDet2` whenever `m ≤ n`. -/
theorem matDet2_pad {m n : ℕ} (hmn : m ≤ n) (M : Matrix (Fin m) (Fin m) ℂ) :
    matDet2 (padMat (n := n) M) = matDet2 M := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  have he_inl : ∀ i : Fin m, ((e (Sum.inl i) : Fin n) : ℕ) = i := fun i => by simp [e]
  have he_inr : ∀ i : Fin (n - m), ((e (Sum.inr i) : Fin n) : ℕ) = m + i := fun i => by simp [e]
  have hblock : Matrix.reindex e.symm e.symm (1 - padMat (n := n) M) =
      Matrix.fromBlocks (1 - M) 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.one_apply, padMat, he_inl,
          i.isLt, j.isLt, dite_true, Fin.eta]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e (Sum.inl i) ≠ e (Sum.inl j) := by simp [hij]
          simp [hij, hne]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.one_apply, padMat, he_inl, he_inr,
          Matrix.zero_apply, i.isLt, dite_true]
        have hne : e (Sum.inl i) ≠ e (Sum.inr j) := by simp
        have hnot : ¬ (m + (j : ℕ) < m) := by omega
        simp [hne, hnot]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.one_apply, padMat, he_inl, he_inr,
          Matrix.zero_apply]
        have hne : e (Sum.inr i) ≠ e (Sum.inl j) := by simp
        have hnot : ¬ (m + (i : ℕ) < m) := by omega
        simp [hne, hnot]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, padMat, he_inr]
        have hnot : ¬ (m + (i : ℕ) < m) := by omega
        by_cases hij : i = j
        · subst hij; simp [hnot]
        · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := by simp [hij]
          simp [hnot, hij, hne]
  have hdet : (1 - padMat (n := n) M).det = (1 - M).det := by
    have h1 := Matrix.det_reindex_self e.symm (1 - padMat (n := n) M)
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h1
    exact h1.symm
  have htr : (padMat (n := n) M).trace = M.trace := by
    unfold Matrix.trace Matrix.diag
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin m, padMat (n := n) M (e (Sum.inl i)) (e (Sum.inl i)) =
        ∑ i : Fin m, M i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [padMat, he_inl, i.isLt]
    have h2 : ∑ i : Fin (n - m), padMat (n := n) M (e (Sum.inr i)) (e (Sum.inr i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (m + (i : ℕ) < m) := by omega
      simp [padMat, he_inr, hnot]
    rw [h1, h2, add_zero]
  unfold matDet2
  rw [hdet, htr]

end FiniteDim

/-! ## 2. Hilbert–Schmidt compressions and infinite-dimensional `det₂` -/

section HilbertSchmidtDet2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal projection onto `span {b 0, ..., b (n - 1)}`. -/
noncomputable def projFin (b : HilbertBasis ℕ ℂ H) (n : ℕ) : H →L[ℂ] H :=
  ∑ i : Fin n, InnerProductSpace.rankOne ℂ (b i) (b i)

/-- Matrix of the finite-rank compression `projFin b n * A * projFin b n` in `b 0, …, b (n-1)`. -/
noncomputable def matComp (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A : H →L[ℂ] H) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟪b i, A (b j)⟫_ℂ

/-- Finite-dimensional approximant `det₂(I - P_n A P_n)`. -/
noncomputable def det2Fin (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A : H →L[ℂ] H) : ℂ :=
  matDet2 (matComp b n A)

/-- **The regularized Carleman–Fredholm determinant `det₂(I - A)`** of a Hilbert–Schmidt operator
on a separable complex Hilbert space, defined as the limit of `det((I - P_n A P_n) e^{P_n A P_n})`
along the Hilbert basis `b`. -/
noncomputable def det2 (b : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) : ℂ :=
  limUnder atTop (fun n => det2Fin b n A)

omit [CompleteSpace H] in
lemma projFin_apply (b : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H) :
    projFin b n x = ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i := by
  unfold projFin
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.rankOne_apply]

omit [CompleteSpace H] in
lemma projFin_basis (b : HilbertBasis ℕ ℂ H) (n k : ℕ) :
    projFin b n (b k) = if k < n then b k else 0 := by
  rw [projFin_apply]
  by_cases hk : k < n
  · simp only [hk, ite_true]
    let k' : Fin n := ⟨k, hk⟩
    rw [Finset.sum_eq_single k']
    · simp [k', b.orthonormal.1]
    · intro i _ hik
      have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
      rw [b.orthonormal.2 hne, zero_smul]
    · intro h; exact absurd (Finset.mem_univ k') h
  · simp only [hk, ite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (i : ℕ) ≠ k := by omega
    rw [b.orthonormal.2 hne, zero_smul]

omit [CompleteSpace H] in
lemma projFin_mul_self (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    projFin b n * projFin b n = projFin b n := by
  refine ContinuousLinearMap.ext fun x => ?_
  calc (projFin b n * projFin b n) x
      = projFin b n (∑ i : Fin n, ⟪b i, x⟫_ℂ • b i) := by
          change projFin b n (projFin b n x) = _
          congr 1
          exact projFin_apply b n x
    _ = ∑ i : Fin n, ⟪b i, x⟫_ℂ • projFin b n (b i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    _ = ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i := by
          refine Finset.sum_congr rfl fun i _ => by rw [projFin_basis]; simp [i.isLt]
    _ = projFin b n x := (projFin_apply b n x).symm

lemma projFin_adjoint (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    ContinuousLinearMap.adjoint (projFin b n) = projFin b n := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (projFin b n) (projFin b n)).mpr
    fun x y => ?_).symm
  rw [projFin_apply, projFin_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

omit [CompleteSpace H] in
lemma projFin_norm_apply_sq (b : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H) :
    ‖projFin b n x‖ ^ 2 = ∑ i : Fin n, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  rw [projFin_apply]
  have hcast : ((‖∑ i : Fin n, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin n, ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hL : ((‖∑ i : Fin n, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i : Fin n, ⟪b i, x⟫_ℂ • b i, ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hL, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      change (starRingEnd ℂ) ⟪b i, x⟫_ℂ * (⟪b i, x⟫_ℂ * ((1 : ℝ) : ℂ) ^ 2) = _
      rw [Complex.ofReal_one, one_pow, mul_one, RCLike.conj_mul]
      rfl
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hne, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact Complex.ofReal_injective hcast

lemma projFin_norm_le (b : HilbertBasis ℕ ℂ H) (n : ℕ) : ‖projFin b n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hsq : ‖projFin b n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [projFin_norm_apply_sq, ← parseval_tsum' b x]
    have hsum := parseval_summable' b x
    have h1 : ∑ i : Fin n, ‖⟪b i, x⟫_ℂ‖ ^ 2 = ∑ i ∈ Finset.range n, ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) n
    rw [h1]
    exact hsum.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma projFin_sub_norm_sq (b : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H) :
    ‖x - projFin b n x‖ ^ 2 = ‖x‖ ^ 2 - ∑ i : Fin n, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  have horth : ⟪projFin b n x, x - projFin b n x⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪projFin b n x, projFin b n x⟫_ℂ = ⟪projFin b n x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, projFin_adjoint]
      have h2 : projFin b n (projFin b n x) = projFin b n x :=
        congrArg (fun T : H →L[ℂ] H => T x) (projFin_mul_self b n)
      rw [h2, ← ContinuousLinearMap.adjoint_inner_right, projFin_adjoint]
    rw [h1, sub_self]
  have hpyth := norm_add_sq (𝕜 := ℂ) (projFin b n x) (x - projFin b n x)
  rw [add_sub_cancel, horth, map_zero, mul_zero, add_zero, projFin_norm_apply_sq] at hpyth
  linarith

lemma tendsto_projFin_apply (b : HilbertBasis ℕ ℂ H) (x : H) :
    Tendsto (fun n => projFin b n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hparseval := (parseval_summable' b x).hasSum
  have hrange : Tendsto (fun n => ∑ i ∈ Finset.range n, ‖⟪b i, x⟫_ℂ‖ ^ 2) atTop
      (𝓝 (∑' i : ℕ, ‖⟪b i, x⟫_ℂ‖ ^ 2)) := hparseval.tendsto_sum_nat
  rw [parseval_tsum' b x] at hrange
  have hsq : Tendsto (fun n => ‖projFin b n x - x‖ ^ 2) atTop (𝓝 0) := by
    have h1 : (fun n => ‖projFin b n x - x‖ ^ 2) =
        fun n => ‖x‖ ^ 2 - ∑ i ∈ Finset.range n, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      ext n
      rw [norm_sub_rev, projFin_sub_norm_sq,
        Fin.sum_univ_eq_sum_range (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) n]
    rw [h1]
    have hsub := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub hrange
    rwa [sub_self] at hsub
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)

omit [CompleteSpace H] in
/-- The squared HS norm of `projFin b n * A * projFin b n` equals `matFrob (matComp b n A) ^ 2`. -/
lemma hsNorm_projFin_sq (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A : H →L[ℂ] H) :
    IsHS b (projFin b n * A * projFin b n) ∧
      hsNorm b (projFin b n * A * projFin b n) = matFrob (matComp b n A) := by
  have hterm : ∀ k : ℕ, ‖(projFin b n * A * projFin b n) (b k)‖ ^ 2 =
      if hk : k < n then ∑ i : Fin n, ‖matComp b n A i ⟨k, hk⟩‖ ^ 2 else 0 := by
    intro k
    change ‖projFin b n (A (projFin b n (b k)))‖ ^ 2 = _
    rw [projFin_basis]
    split_ifs with hk
    · rw [projFin_norm_apply_sq]; rfl
    · simp
  have hfin : Summable fun k : ℕ => ‖(projFin b n * A * projFin b n) (b k)‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
    rw [hterm]
    split_ifs with h
    · exact absurd (Finset.mem_range.mpr h) hk
    · rfl
  refine ⟨hfin, ?_⟩
  unfold hsNorm matFrob
  congr 1
  rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
    rw [hterm]; simp [Finset.mem_range.not.mp hk]]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hterm j]; simp [j.isLt]

/-- The Frobenius norm of `matComp b n A` is bounded by `hsNorm b A`. -/
lemma matFrob_matComp_le (b : HilbertBasis ℕ ℂ H) (n : ℕ) {A : H →L[ℂ] H} (hA : IsHS b A) :
    matFrob (matComp b n A) ≤ hsNorm b A := by
  have h1 := (hsNorm_projFin_sq b n A).2
  rw [← h1]
  have h2 := (IsHS.mul_right b (IsHS.mul_left b (projFin b n) hA).1 (projFin b n)).2
  have h3 := (IsHS.mul_left b (projFin b n) hA).2
  have hp := projFin_norm_le b n
  have hnn : 0 ≤ 1 * hsNorm b A := mul_nonneg zero_le_one (hsNorm_nonneg b A)
  calc hsNorm b (projFin b n * A * projFin b n)
      ≤ hsNorm b (projFin b n * A) * ‖projFin b n‖ := h2
    _ ≤ (‖projFin b n‖ * hsNorm b A) * ‖projFin b n‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ ≤ (1 * hsNorm b A) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp (hsNorm_nonneg b A)) hp
          (norm_nonneg _) hnn
    _ = hsNorm b A := by ring

/-- Exact identity for the HS distance between `A` and its compression `P_n A P_n`:
`hsNorm b (A - P_n A P_n) ^ 2 = hsNorm b A ^ 2 - matFrob (matComp b n A) ^ 2`. -/
lemma hsNorm_sub_projFin_sq (b : HilbertBasis ℕ ℂ H) (n : ℕ) {A : H →L[ℂ] H} (hA : IsHS b A) :
    hsNorm b (A - projFin b n * A * projFin b n) ^ 2 =
      hsNorm b A ^ 2 - matFrob (matComp b n A) ^ 2 := by
  rw [hsNorm_sq', hsNorm_sq']
  have hterm : ∀ k : ℕ, ‖(A - projFin b n * A * projFin b n) (b k)‖ ^ 2 =
      ‖A (b k)‖ ^ 2 - (if hk : k < n then ∑ i : Fin n, ‖matComp b n A i ⟨k, hk⟩‖ ^ 2 else 0) := by
    intro k
    change ‖A (b k) - projFin b n (A (projFin b n (b k)))‖ ^ 2 = _
    rw [projFin_basis]
    split_ifs with hk
    · rw [projFin_sub_norm_sq]; rfl
    · simp
  have hcomp : Summable (fun k : ℕ =>
      if hk : k < n then ∑ i : Fin n, ‖matComp b n A i ⟨k, hk⟩‖ ^ 2 else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
    split_ifs with h
    · exact absurd (Finset.mem_range.mpr h) hk
    · rfl
  simp_rw [hterm]
  rw [hA.tsum_sub hcomp]
  congr 1
  rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
    simp [Finset.mem_range.not.mp hk]]
  rw [← Fin.sum_univ_eq_sum_range, matFrob_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

omit [CompleteSpace H] in
private lemma matFrob_matComp_sq_range (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A : H →L[ℂ] H) :
    matFrob (matComp b n A) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := by
  rw [matFrob_sq]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ‖matComp b n A i j‖ ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ =>
      Fin.sum_univ_eq_sum_range (fun j => ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) n
  rw [h1]
  exact Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) n

omit [CompleteSpace H] in
/-- Monotonicity of the Frobenius norm of `matComp b n A` in `n`. -/
lemma matFrob_matComp_mono (b : HilbertBasis ℕ ℂ H) {m n : ℕ} (hmn : m ≤ n) (A : H →L[ℂ] H) :
    matFrob (matComp b m A) ≤ matFrob (matComp b n A) := by
  have hsq : matFrob (matComp b m A) ^ 2 ≤ matFrob (matComp b n A) ^ 2 := by
    rw [matFrob_matComp_sq_range, matFrob_matComp_sq_range]
    have hinner : ∀ i : ℕ, ∑ j ∈ Finset.range m, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 ≤
        ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := fun i =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => sq_nonneg _
    calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2
        ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hinner i
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (sq_le_sq₀ (matFrob_nonneg _) (matFrob_nonneg _)).mp hsq

/-- `hsNorm b (A - projFin b n * A * projFin b n) ≤ hsNorm b A`. -/
lemma hsNorm_sub_projFin_le (b : HilbertBasis ℕ ℂ H) (n : ℕ) {A : H →L[ℂ] H} (hA : IsHS b A) :
    hsNorm b (A - projFin b n * A * projFin b n) ≤ hsNorm b A := by
  have hsq : hsNorm b (A - projFin b n * A * projFin b n) ^ 2 ≤ hsNorm b A ^ 2 := by
    rw [hsNorm_sub_projFin_sq b n hA]
    linarith [sq_nonneg (matFrob (matComp b n A))]
  exact (sq_le_sq₀ (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)).mp hsq

lemma hsNorm_sub_projFin_antitone (b : HilbertBasis ℕ ℂ H) {m n : ℕ} (hmn : m ≤ n)
    {A : H →L[ℂ] H} (hA : IsHS b A) :
    hsNorm b (A - projFin b n * A * projFin b n) ≤
      hsNorm b (A - projFin b m * A * projFin b m) := by
  have hsq : hsNorm b (A - projFin b n * A * projFin b n) ^ 2 ≤
      hsNorm b (A - projFin b m * A * projFin b m) ^ 2 := by
    rw [hsNorm_sub_projFin_sq b n hA, hsNorm_sub_projFin_sq b m hA]
    have hm := pow_le_pow_left₀ (matFrob_nonneg _) (matFrob_matComp_mono b hmn A) 2
    linarith
  exact (sq_le_sq₀ (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)).mp hsq

/-- `P_n A P_n → A` in Hilbert–Schmidt norm as `n → ∞` for every Hilbert–Schmidt `A`. -/
theorem tendsto_hsNorm_sub_projFin (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) :
    Tendsto (fun n => hsNorm b (A - projFin b n * A * projFin b n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => hsNorm b (A - projFin b n * A * projFin b n) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_col : Tendsto (fun N => ∑ j ∈ Finset.range N, ‖A (b j)‖ ^ 2) atTop
        (𝓝 (∑' j : ℕ, ‖A (b j)‖ ^ 2)) := hA.hasSum.tendsto_sum_nat
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail_col (ε / 2) (half_pos hε)
    have hrow_lim : Tendsto (fun N => ∑ j ∈ Finset.range N₁,
        (‖A (b j)‖ ^ 2 - ∑ i ∈ Finset.range N, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range N₁, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum_real (Finset.range N₁) _ _ fun j _ => ?_
      have hp := (parseval_summable' b (A (b j))).hasSum.tendsto_sum_nat
      rw [parseval_tsum' b (A (b j))] at hp
      have hsub := (tendsto_const_nhds (x := ‖A (b j)‖ ^ 2)).sub hp
      rwa [sub_self] at hsub
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hrow_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hsNorm_sub_projFin_sq b n hA]
    set S₁ : ℝ := ∑ j ∈ Finset.range N₁, ‖A (b j)‖ ^ 2
    set S₂ : ℝ := ∑ j ∈ Finset.range N₁, ∑ i ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2
    have h1 : hsNorm b A ^ 2 - S₁ < ε / 2 := by
      have hd := hN₁ N₁ le_rfl
      rw [Real.dist_eq, ← hsNorm_sq' b A] at hd
      linarith [(abs_lt.mp hd).1]
    have h2 : S₁ - S₂ < ε / 2 := by
      have hd := hN₂ n hn2
      rw [Real.dist_eq, sub_zero] at hd
      have hsub : S₁ - S₂ = ∑ j ∈ Finset.range N₁,
          (‖A (b j)‖ ^ 2 - ∑ i ∈ Finset.range n, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) :=
        (Finset.sum_sub_distrib _ _).symm
      rw [hsub]
      exact (abs_lt.mp hd).2
    have h3 : S₂ ≤ matFrob (matComp b n A) ^ 2 := by
      rw [matFrob_matComp_sq_range, Finset.sum_comm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn1)
        fun j _ _ => Finset.sum_nonneg fun i _ => sq_nonneg ‖⟪b i, A (b j)⟫_ℂ‖
    linarith
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (hsNorm_nonneg _ _)

/-- Explicit Frobenius norm of the difference between `matComp b n A` and padded `matComp b m A`. -/
lemma matFrob_sub_pad_le (b : HilbertBasis ℕ ℂ H) {m n : ℕ} (hmn : m ≤ n) {A : H →L[ℂ] H}
    (hA : IsHS b A) :
    matFrob (matComp b n A - padMat (n := n) (matComp b m A)) ≤
      hsNorm b (A - projFin b m * A * projFin b m) := by
  have hsq : matFrob (matComp b n A - padMat (n := n) (matComp b m A)) ^ 2 ≤
      hsNorm b (A - projFin b m * A * projFin b m) ^ 2 := by
    rw [hsNorm_sub_projFin_sq b m hA, matFrob_sq]
    have hdiff : ∑ i : Fin n, ∑ j : Fin n,
        ‖(matComp b n A - padMat (n := n) (matComp b m A)) i j‖ ^ 2 =
        matFrob (matComp b n A) ^ 2 - matFrob (matComp b m A) ^ 2 := by
      have hpad_sum : ∑ i : Fin n, ∑ j : Fin n,
          (if (i : ℕ) < m ∧ (j : ℕ) < m then ‖matComp b n A i j‖ ^ 2 else 0) =
          matFrob (matComp b m A) ^ 2 := by
        rw [matFrob_matComp_sq_range]
        have h1 : ∑ i : Fin n, ∑ j : Fin n,
            (if (i : ℕ) < m ∧ (j : ℕ) < m then ‖matComp b n A i j‖ ^ 2 else 0) =
            ∑ i : Fin n, ∑ j ∈ Finset.range n,
              (if (i : ℕ) < m ∧ j < m then ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ =>
            Fin.sum_univ_eq_sum_range
              (fun j => if (i : ℕ) < m ∧ j < m then ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 else 0) n
        rw [h1, Fin.sum_univ_eq_sum_range
          (fun i => ∑ j ∈ Finset.range n,
            if i < m ∧ j < m then ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 else 0) n]
        have hstep : ∀ i ∈ Finset.range n,
            ∑ j ∈ Finset.range n, (if i < m ∧ j < m then ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 else 0) =
            if i < m then ∑ j ∈ Finset.range m, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 else 0 := by
          intro i _
          by_cases hi : i < m
          · simp only [hi, true_and, ite_true]
            rw [← Finset.sum_filter]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          · simp [hi]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← hpad_sum, matFrob_sq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, padMat, matComp]
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]
    rw [hdiff]
    have hle := pow_le_pow_left₀ (matFrob_nonneg _) (matFrob_matComp_le b n hA) 2
    linarith
  exact (sq_le_sq₀ (matFrob_nonneg _) (hsNorm_nonneg _ _)).mp hsq

/-- Frobenius norm of a zero-padded matrix equals the original Frobenius norm. -/
private lemma matFrob_pad {m n : ℕ} (hmn : m ≤ n) (M : Matrix (Fin m) (Fin m) ℂ) :
    matFrob (padMat (n := n) M) = matFrob M := by
  unfold matFrob; congr 1
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  have he_inl : ∀ i : Fin m, ((e (Sum.inl i) : Fin n) : ℕ) = i := fun i => by simp [e]
  have he_inr : ∀ i : Fin (n - m), ((e (Sum.inr i) : Fin n) : ℕ) = m + i := fun i => by simp [e]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m, ∑ j : Fin n, ‖padMat (n := n) M (e (Sum.inl i)) j‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have ha : ∑ j : Fin m, ‖padMat (n := n) M (e (Sum.inl i)) (e (Sum.inl j))‖ ^ 2 =
        ∑ j : Fin m, ‖M i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [padMat, he_inl, i.isLt, j.isLt]
    have hb : ∑ j : Fin (n - m), ‖padMat (n := n) M (e (Sum.inl i)) (e (Sum.inr j))‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (m + (j : ℕ) < m) := by omega
      simp [padMat, he_inl, he_inr, i.isLt, hnot]
    rw [ha, hb, add_zero]
  have h2 : ∑ i : Fin (n - m), ∑ j : Fin n, ‖padMat (n := n) M (e (Sum.inr i)) j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (m + (i : ℕ) < m) := by omega
    simp [padMat, he_inr, hnot]
  rw [h1, h2, add_zero]

/-- **Quantitative Cauchy tail estimate** for `det2Fin b n A`: for `m ≤ n`,
`‖det2Fin b n A - det2Fin b m A‖ ≤ hsNorm b (A - P_m A P_m) · exp((1/2) · (2 ‖A‖_HS + 1)²)`. -/
lemma norm_det2Fin_sub_le (b : HilbertBasis ℕ ℂ H) {m n : ℕ} (hmn : m ≤ n) {A : H →L[ℂ] H}
    (hA : IsHS b A) :
    ‖det2Fin b n A - det2Fin b m A‖ ≤
      hsNorm b (A - projFin b m * A * projFin b m) *
        Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b A + 1) ^ 2) := by
  unfold det2Fin
  rw [← matDet2_pad hmn (matComp b m A)]
  have hlip := matDet2_lipschitz (matComp b n A) (padMat (n := n) (matComp b m A))
  have h1 := matFrob_sub_pad_le b hmn hA
  have h2 : matFrob (matComp b n A) + matFrob (padMat (n := n) (matComp b m A)) + 1 ≤
      2 * hsNorm b A + 1 := by
    rw [matFrob_pad hmn]
    linarith [matFrob_matComp_le b n hA, matFrob_matComp_le b m hA]
  have h3 : Real.exp ((1 / 2 : ℝ) * (matFrob (matComp b n A) +
      matFrob (padMat (n := n) (matComp b m A)) + 1) ^ 2) ≤
      Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b A + 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ matFrob (matComp b n A) + matFrob (padMat (n := n) (matComp b m A)) + 1 :=
      add_nonneg (add_nonneg (matFrob_nonneg _) (matFrob_nonneg _)) zero_le_one
    have hsq := pow_le_pow_left₀ hnn h2 2
    linarith
  exact hlip.trans (mul_le_mul h1 h3 (Real.exp_pos _).le (hsNorm_nonneg _ _))

/-- **Convergence of `det2Fin b n A → det2 b A`** for every Hilbert–Schmidt operator `A`. -/
theorem tendsto_det2Fin (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) :
    Tendsto (fun n => det2Fin b n A) atTop (𝓝 (det2 b A)) := by
  have hcauchy : CauchySeq (fun n => det2Fin b n A) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b A + 1) ^ 2)
    have hC : 0 < C := Real.exp_pos _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_hsNorm_sub_projFin b hA)
      (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_comm, dist_eq_norm]
    have h1 := norm_det2Fin_sub_le b hmn hA
    have h2 : hsNorm b (A - projFin b m * A * projFin b m) < ε / C := by
      have hd := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsNorm_nonneg _ _)] at hd
      exact hd
    calc ‖det2Fin b n A - det2Fin b m A‖
        ≤ hsNorm b (A - projFin b m * A * projFin b m) * C := h1
      _ < (ε / C) * C := mul_lt_mul_of_pos_right h2 hC
      _ = ε := div_mul_cancel₀ ε hC.ne'
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : det2 b A = L := hL.limUnder_eq
  rwa [hlim]

/-- Tail bound directly against the limit `det2 b A`. -/
lemma norm_det2_sub_det2Fin_le (b : HilbertBasis ℕ ℂ H) (m : ℕ) {A : H →L[ℂ] H} (hA : IsHS b A) :
    ‖det2 b A - det2Fin b m A‖ ≤
      hsNorm b (A - projFin b m * A * projFin b m) *
        Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b A + 1) ^ 2) := by
  have hlim : Tendsto (fun n => ‖det2Fin b n A - det2Fin b m A‖) atTop
      (𝓝 ‖det2 b A - det2Fin b m A‖) :=
    ((tendsto_det2Fin b hA).sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim (Eventually.mono (eventually_ge_atTop m) fun n hn =>
    norm_det2Fin_sub_le b hn hA)

/-- **Carleman bound** for infinite-dimensional `det₂`:
`‖det2 b A‖ ≤ exp((1/2) · hsNorm b A ^ 2)`. -/
theorem norm_det2_le (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) :
    ‖det2 b A‖ ≤ Real.exp ((1 / 2 : ℝ) * hsNorm b A ^ 2) := by
  refine le_of_tendsto (tendsto_det2Fin b hA).norm (Eventually.of_forall fun n => ?_)
  refine (norm_matDet2_le _).trans (Real.exp_le_exp.mpr ?_)
  have hsq := pow_le_pow_left₀ (matFrob_nonneg _) (matFrob_matComp_le b n hA) 2
  linarith

/-- **Global HS-Lipschitz bound** for `det2`:
`‖det2 b A - det2 b B‖ ≤ hsNorm b (A - B) · exp((1/2) · (hsNorm b A + hsNorm b B + 1)²)`. -/
theorem det2_lipschitz (b : HilbertBasis ℕ ℂ H) {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    ‖det2 b A - det2 b B‖ ≤
      hsNorm b (A - B) * Real.exp ((1 / 2 : ℝ) * (hsNorm b A + hsNorm b B + 1) ^ 2) := by
  have hlim : Tendsto (fun n => ‖det2Fin b n A - det2Fin b n B‖) atTop
      (𝓝 ‖det2 b A - det2 b B‖) :=
    ((tendsto_det2Fin b hA).sub (tendsto_det2Fin b hB)).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hlip := matDet2_lipschitz (matComp b n A) (matComp b n B)
  have hsub : matComp b n A - matComp b n B = matComp b n (A - B) := by
    ext i j; simp [matComp, inner_sub_right]
  rw [hsub] at hlip
  have h1 := matFrob_matComp_le b n (IsHS.sub b hA hB)
  have h2 : matFrob (matComp b n A) + matFrob (matComp b n B) + 1 ≤
      hsNorm b A + hsNorm b B + 1 := by
    linarith [matFrob_matComp_le b n hA, matFrob_matComp_le b n hB]
  have h3 : Real.exp ((1 / 2 : ℝ) * (matFrob (matComp b n A) + matFrob (matComp b n B) + 1) ^ 2) ≤
      Real.exp ((1 / 2 : ℝ) * (hsNorm b A + hsNorm b B + 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ matFrob (matComp b n A) + matFrob (matComp b n B) + 1 :=
      add_nonneg (add_nonneg (matFrob_nonneg _) (matFrob_nonneg _)) zero_le_one
    have := pow_le_pow_left₀ hnn h2 2; linarith
  exact hlip.trans (mul_le_mul h1 h3 (Real.exp_pos _).le (hsNorm_nonneg _ _))

omit [CompleteSpace H] in
lemma det2_zero (b : HilbertBasis ℕ ℂ H) : det2 b (0 : H →L[ℂ] H) = 1 := by
  have h : (fun n => det2Fin b n (0 : H →L[ℂ] H)) = fun _ => (1 : ℂ) := by
    ext n; unfold det2Fin
    have : matComp b n (0 : H →L[ℂ] H) = 0 := by ext i j; simp [matComp]
    rw [this, matDet2_zero]
  unfold det2; rw [h]; exact tendsto_const_nhds.limUnder_eq

/-- `det2 b (P_n A P_n) = det2Fin b n A`. -/
lemma det2_projFin (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A : H →L[ℂ] H) :
    det2 b (projFin b n * A * projFin b n) = det2Fin b n A := by
  have hconst : ∀ m ≥ n, det2Fin b m (projFin b n * A * projFin b n) = det2Fin b n A := by
    intro m hmn
    unfold det2Fin
    rw [← matDet2_pad hmn (matComp b n A)]
    congr 1
    ext i j
    simp only [matComp, padMat]
    change ⟪b i, projFin b n (A (projFin b n (b j)))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, projFin_adjoint, projFin_basis, projFin_basis]
    by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj]
  have ht : Tendsto (fun m => det2Fin b m (projFin b n * A * projFin b n)) atTop
      (𝓝 (det2Fin b n A)) :=
    tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop n) fun m hm => (hconst m hm).symm)
  exact ht.limUnder_eq

omit [CompleteSpace H] in
/-- Matrix product of compressions is the compression of the product `A * P_n * B`. -/
lemma matComp_mul_projFin (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A B : H →L[ℂ] H) :
    matComp b n A * matComp b n B = matComp b n (A * projFin b n * B) := by
  ext i j
  simp only [Matrix.mul_apply, matComp]
  change ∑ k : Fin n, ⟪b i, A (b k)⟫_ℂ * ⟪b k, B (b j)⟫_ℂ = ⟪b i, A (projFin b n (B (b j)))⟫_ℂ
  rw [projFin_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

omit [CompleteSpace H] in
lemma matComp_add (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A B : H →L[ℂ] H) :
    matComp b n (A + B) = matComp b n A + matComp b n B := by
  ext i j; simp [matComp, inner_add_right]

omit [CompleteSpace H] in
lemma matComp_sub (b : HilbertBasis ℕ ℂ H) (n : ℕ) (A B : H →L[ℂ] H) :
    matComp b n (A - B) = matComp b n A - matComp b n B := by
  ext i j; simp [matComp, inner_sub_right]

private lemma tendsto_hsNorm_projFin_sub (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) :
    Tendsto (fun n => hsNorm b (projFin b n * A * projFin b n - A)) atTop (𝓝 0) :=
  (tendsto_hsNorm_sub_projFin b hA).congr fun n => by
    unfold hsNorm; congr 1; refine tsum_congr fun i => ?_
    simp only [_root_.sub_apply, norm_sub_rev]

private lemma opNorm_projFin_mul_le (b : HilbertBasis ℕ ℂ H) (n : ℕ) (B : H →L[ℂ] H) :
    ‖projFin b n * B * projFin b n‖ ≤ ‖B‖ := by
  calc ‖projFin b n * B * projFin b n‖
      ≤ ‖projFin b n‖ * ‖B‖ * ‖projFin b n‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (projFin_norm_le b n) (norm_nonneg _))
          (projFin_norm_le b n) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖B‖ := by ring

/-- `tr((P_n A P_n)(P_n B P_n)) → btr b (A * B)` for Hilbert–Schmidt `A, B`. -/
lemma tendsto_trace_matComp_mul (b : HilbertBasis ℕ ℂ H) {A B : H →L[ℂ] H}
    (hA : IsHS b A) (hB : IsHS b B) :
    Tendsto (fun n => (matComp b n A * matComp b n B).trace) atTop (𝓝 (btr b (A * B))) := by
  have heq : ∀ n, (matComp b n A * matComp b n B).trace =
      btr b ((projFin b n * A * projFin b n) * (projFin b n * B * projFin b n)) := by
    intro n
    rw [matComp_mul_projFin]
    unfold Matrix.trace Matrix.diag btr
    have hterm : ∀ k : ℕ, ⟪b k, ((projFin b n * A * projFin b n) *
        (projFin b n * B * projFin b n)) (b k)⟫_ℂ =
        if hk : k < n then ⟪b k, (A * projFin b n * B) (b k)⟫_ℂ else 0 := by
      intro k
      have hpp : projFin b n (projFin b n (B (projFin b n (b k)))) =
          projFin b n (B (projFin b n (b k))) :=
        congrArg (fun T : H →L[ℂ] H => T (B (projFin b n (b k)))) (projFin_mul_self b n)
      change ⟪b k, projFin b n (A (projFin b n (projFin b n (B (projFin b n (b k))))))⟫_ℂ = _
      rw [hpp, ← ContinuousLinearMap.adjoint_inner_left, projFin_adjoint, projFin_basis]
      by_cases hk : k < n
      · simp only [hk, ite_true, dite_true]; rfl
      · simp [hk]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
      simp [Finset.mem_range.not.mp hk]]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, dite_true]; rfl
  simp_rw [heq]
  exact tendsto_btr_mul_of_hsNorm b (fun n => (hsNorm_projFin_sq b n A).1)
    (fun n => (hsNorm_projFin_sq b n B).1) hA hB
    (tendsto_hsNorm_projFin_sub b hA) (tendsto_hsNorm_projFin_sub b hB)
    (fun n => by rw [(hsNorm_projFin_sq b n B).2]; exact matFrob_matComp_le b n hB)

/-- **HS-continuity of `det2`**: if `A_n → A` in HS norm, then `det2 b (A_n) → det2 b A`. -/
theorem tendsto_det2_of_hsNorm (b : HilbertBasis ℕ ℂ H) {F : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hF : ∀ n, IsHS b (F n)) (hA : IsHS b A)
    (hlim : Tendsto (fun n => hsNorm b (F n - A)) atTop (𝓝 0)) :
    Tendsto (fun n => det2 b (F n)) atTop (𝓝 (det2 b A)) := by
  have hbd : ∀ᶠ n in atTop, hsNorm b (F n) ≤ hsNorm b A + 1 := by
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h1 := (IsHS.add b (IsHS.sub b (hF n) hA) hA).2
    rw [sub_add_cancel] at h1
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b A + 2) ^ 2)
  have h0 : Tendsto (fun n => hsNorm b (F n - A) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul (tendsto_const_nhds (x := C))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hbd] with n hn
  refine (det2_lipschitz b (hF n) hA).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hsNorm_nonneg _ _)
  have hnn : 0 ≤ hsNorm b (F n) + hsNorm b A + 1 :=
    add_nonneg (add_nonneg (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)) zero_le_one
  have h1 : hsNorm b (F n) + hsNorm b A + 1 ≤ 2 * hsNorm b A + 2 := by linarith
  have hsq := pow_le_pow_left₀ hnn h1 2
  linarith

/-- **Multiplicative identity for `det₂`**:
`det₂(I - (A + B - AB)) = det₂(I - A) · det₂(I - B) · exp(-btr(AB))`
for all Hilbert–Schmidt `A, B`. -/
theorem det2_mul (b : HilbertBasis ℕ ℂ H) {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    det2 b (A + B - A * B) = det2 b A * det2 b B * Complex.exp (-btr b (A * B)) := by
  let An : ℕ → H →L[ℂ] H := fun n => projFin b n * A * projFin b n
  let Bn : ℕ → H →L[ℂ] H := fun n => projFin b n * B * projFin b n
  have hAn_hs : ∀ n, IsHS b (An n) := fun n => (hsNorm_projFin_sq b n A).1
  have hBn_hs : ∀ n, IsHS b (Bn n) := fun n => (hsNorm_projFin_sq b n B).1
  have hAn_lim : Tendsto (fun n => hsNorm b (An n - A)) atTop (𝓝 0) :=
    tendsto_hsNorm_projFin_sub b hA
  have hBn_lim : Tendsto (fun n => hsNorm b (Bn n - B)) atTop (𝓝 0) :=
    tendsto_hsNorm_projFin_sub b hB
  have hC_lim : Tendsto (fun n => hsNorm b ((An n + Bn n - An n * Bn n) - (A + B - A * B)))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => hsNorm b (An n - A) + hsNorm b (Bn n - B) +
        hsNorm b (An n - A) * ‖B‖ + hsNorm b A * hsNorm b (Bn n - B)) atTop
        (𝓝 (0 + 0 + 0 * ‖B‖ + hsNorm b A * 0)) :=
      ((hAn_lim.add hBn_lim).add (hAn_lim.mul (tendsto_const_nhds (x := ‖B‖)))).add
        ((tendsto_const_nhds (x := hsNorm b A)).mul hBn_lim)
    simp only [add_zero, zero_mul, mul_zero] at hdom
    refine squeeze_zero (fun _ => hsNorm_nonneg _ _) (fun n => ?_) hdom
    have hsp : (An n + Bn n - An n * Bn n) - (A + B - A * B) =
        (An n - A) + (Bn n - B) + (-((An n - A) * Bn n) + -(A * (Bn n - B))) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsp]
    have h1 := IsHS.sub b (hAn_hs n) hA
    have h2 := IsHS.sub b (hBn_hs n) hB
    have h3 : IsHS b (-((An n - A) * Bn n)) := by
      rw [← neg_one_smul ℂ]; exact (IsHS.smul b (-1) (IsHS.mul_right b h1 (Bn n)).1).1
    have h4 : IsHS b (-(A * (Bn n - B))) := by
      rw [← neg_one_smul ℂ]; exact (IsHS.smul b (-1) (IsHS.mul_right b hA (Bn n - B)).1).1
    have hnorm_neg : ∀ X : H →L[ℂ] H, hsNorm b (-X) = hsNorm b X := fun X => by simp [hsNorm]
    have hA_le : hsNorm b ((An n - A) * Bn n) ≤ hsNorm b (An n - A) * ‖B‖ :=
      (IsHS.mul_right b h1 (Bn n)).2.trans
        (mul_le_mul_of_nonneg_left (opNorm_projFin_mul_le b n B) (hsNorm_nonneg _ _))
    have hB_le : hsNorm b (A * (Bn n - B)) ≤ hsNorm b A * hsNorm b (Bn n - B) :=
      (IsHS.mul_right b hA (Bn n - B)).2.trans
        (mul_le_mul_of_nonneg_left (IsHS.norm_le b h2) (hsNorm_nonneg _ _))
    have ha1 := (IsHS.add b (IsHS.add b h1 h2).1 (IsHS.add b h3 h4).1).2
    have ha2 := (IsHS.add b h1 h2).2
    have ha3 := (IsHS.add b h3 h4).2
    rw [hnorm_neg, hnorm_neg] at ha3
    linarith
  have hAB_hs : IsHS b (A + B - A * B) :=
    IsHS.sub b (IsHS.add b hA hB).1 (IsHS.mul_right b hA B).1
  have hCn_hs : ∀ n, IsHS b (An n + Bn n - An n * Bn n) := fun n =>
    IsHS.sub b (IsHS.add b (hAn_hs n) (hBn_hs n)).1 (IsHS.mul_right b (hAn_hs n) (Bn n)).1
  have hLHS := tendsto_det2_of_hsNorm b hCn_hs hAB_hs hC_lim
  have hRHS : Tendsto (fun n => det2Fin b n A * det2Fin b n B *
      Complex.exp (-(matComp b n A * matComp b n B).trace)) atTop
      (𝓝 (det2 b A * det2 b B * Complex.exp (-btr b (A * B)))) :=
    ((tendsto_det2Fin b hA).mul (tendsto_det2Fin b hB)).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_trace_matComp_mul b hA hB).neg)
  have hpt : ∀ n, det2 b (An n + Bn n - An n * Bn n) =
      det2Fin b n A * det2Fin b n B * Complex.exp (-(matComp b n A * matComp b n B).trace) := by
    intro n
    have heq : An n + Bn n - An n * Bn n =
        projFin b n * (A + B - A * projFin b n * B) * projFin b n := by
      dsimp only [An, Bn]
      have hp := projFin_mul_self b n
      calc projFin b n * A * projFin b n + projFin b n * B * projFin b n -
            projFin b n * A * projFin b n * (projFin b n * B * projFin b n)
          = projFin b n * A * projFin b n + projFin b n * B * projFin b n -
            projFin b n * A * (projFin b n * projFin b n) * B * projFin b n := by
              simp only [mul_assoc]
        _ = projFin b n * A * projFin b n + projFin b n * B * projFin b n -
            projFin b n * A * projFin b n * B * projFin b n := by rw [hp]
        _ = projFin b n * (A + B - A * projFin b n * B) * projFin b n := by
              simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    rw [heq, det2_projFin]
    unfold det2Fin
    rw [matComp_sub, matComp_add, ← matComp_mul_projFin]
    exact matDet2_mul (matComp b n A) (matComp b n B)
  exact tendsto_nhds_unique (hLHS.congr hpt) hRHS

/-- **Non-vanishing on invertible `I - A`**: if `A` is Hilbert–Schmidt and `I - A` is invertible,
then `det₂(I - A) ≠ 0`. -/
theorem det2_ne_zero_of_isUnit (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H}
    (hA : IsHS b A) (hu : IsUnit (1 - A)) : det2 b A ≠ 0 := by
  let J : H →L[ℂ] H := Ring.inverse (1 - A)
  let B : H →L[ℂ] H := -(A * J)
  have hB : IsHS b B := by
    dsimp only [B]; rw [← neg_one_smul ℂ]; exact (IsHS.smul b (-1) (IsHS.mul_right b hA J).1).1
  have hzero : A + B - A * B = 0 := by
    have h1 : (1 - A) * J = 1 := Ring.mul_inverse_cancel _ hu
    have h2 : 1 - B = J := by
      dsimp only [B]; rw [sub_neg_eq_add]
      rw [sub_mul, one_mul] at h1
      exact eq_of_sub_eq_zero (by rw [← h1]; abel)
    have h3 : 1 - (A + B - A * B) = 1 := by
      calc 1 - (A + B - A * B) = (1 - A) * (1 - B) := by noncomm_ring
        _ = (1 - A) * J := by rw [h2]
        _ = 1 := h1
    exact sub_eq_self.mp h3
  have hmul := det2_mul b hA hB
  rw [hzero, det2_zero] at hmul
  intro h0
  rw [h0, zero_mul, zero_mul] at hmul
  exact one_ne_zero hmul

/-- Helper: strong convergence `(P_n B P_n - B) * A → 0` in HS norm for HS `A` and bounded `B`. -/
private lemma tendsto_hsNorm_projFin_mul_left (b : HilbertBasis ℕ ℂ H)
    {A : H →L[ℂ] H} (hA : IsHS b A) (B : H →L[ℂ] H) :
    Tendsto (fun n => hsNorm b ((projFin b n * B * projFin b n - B) * A)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => hsNorm b ((projFin b n * B * projFin b n - B) * A) ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hAs : Summable fun k : ℕ => ‖A (b k)‖ ^ 2 := hA
    have hdom_sum : Summable fun k : ℕ => (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2 := hAs.mul_left _
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdom_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
    have hpt : ∀ k : ℕ, Tendsto (fun n => ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2)
        atTop (𝓝 0) := by
      intro k
      have h1 : Tendsto (fun n => projFin b n (B (projFin b n (A (b k)))) - B (A (b k)))
          atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hd : Tendsto (fun n => ‖B‖ * ‖projFin b n (A (b k)) - A (b k)‖ +
            ‖projFin b n (B (A (b k))) - B (A (b k))‖) atTop (𝓝 (‖B‖ * 0 + 0)) :=
          ((tendsto_const_nhds (x := ‖B‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp
            (tendsto_projFin_apply b (A (b k))))).add
            (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_projFin_apply b (B (A (b k)))))
        simp only [mul_zero, add_zero] at hd
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
        rw [sub_zero]
        have hsp : projFin b n (B (projFin b n (A (b k)))) - B (A (b k)) =
            projFin b n (B (projFin b n (A (b k)) - A (b k))) +
              (projFin b n (B (A (b k))) - B (A (b k))) := by
          rw [map_sub, map_sub]; abel
        rw [hsp]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        calc ‖projFin b n (B (projFin b n (A (b k)) - A (b k)))‖
            ≤ ‖projFin b n‖ * ‖B (projFin b n (A (b k)) - A (b k))‖ :=
              (projFin b n).le_opNorm _
          _ ≤ 1 * (‖B‖ * ‖projFin b n (A (b k)) - A (b k)‖) :=
              mul_le_mul (projFin_norm_le b n) (B.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖B‖ * ‖projFin b n (A (b k)) - A (b k)‖ := one_mul _
      have h2 := (h1.norm).pow 2
      simpa using h2
    have hfin : Tendsto (fun n => ∑ k ∈ Finset.range M,
        ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range M, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finset_sum_real (Finset.range M) _ _ fun k _ => hpt k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hsNorm_sq']
    have hle_pt : ∀ k : ℕ, ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2 ≤
        (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2 := by
      intro k
      have hBn : ‖projFin b n * B * projFin b n - B‖ ≤ 2 * ‖B‖ :=
        (norm_sub_le _ _).trans (by linarith [opNorm_projFin_mul_le b n B])
      have h2 := ((projFin b n * B * projFin b n - B).le_opNorm (A (b k))).trans
        (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rwa [mul_pow] at h3
    have hsum_n : Summable fun k : ℕ => ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2 :=
      (IsHS.mul_left b _ hA).1
    have hsplit : ∑' k : ℕ, ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2 =
        (∑ k ∈ Finset.range M, ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2) +
          ∑' k : ℕ, ‖((projFin b n * B * projFin b n - B) * A) (b (k + M))‖ ^ 2 :=
      (hsum_n.sum_add_tsum_nat_add M).symm
    have htail_bound : ∑' k : ℕ, ‖((projFin b n * B * projFin b n - B) * A) (b (k + M))‖ ^ 2 ≤
        ∑' k : ℕ, (2 * ‖B‖) ^ 2 * ‖A (b (k + M))‖ ^ 2 :=
      ((hsum_n.comp_injective (add_left_injective M)).tsum_le_tsum
        (fun k => hle_pt (k + M)) (hdom_sum.comp_injective (add_left_injective M)))
    have htail_eq : ∑' k : ℕ, (2 * ‖B‖) ^ 2 * ‖A (b (k + M))‖ ^ 2 =
        (∑' k : ℕ, (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2) -
          ∑ k ∈ Finset.range M, (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2 := by
      linarith [hdom_sum.sum_add_tsum_nat_add M]
    have hM' : (∑' k : ℕ, (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2) -
        ∑ k ∈ Finset.range M, (2 * ‖B‖) ^ 2 * ‖A (b k)‖ ^ 2 < ε / 2 := by
      have hd := hM M le_rfl
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have hN' : ∑ k ∈ Finset.range M, ‖((projFin b n * B * projFin b n - B) * A) (b k)‖ ^ 2 <
        ε / 2 := by
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2
    linarith
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (hsNorm_nonneg _ _)

private lemma hsNorm_BA_projFin_le (b : HilbertBasis ℕ ℂ H) (n : ℕ)
    {A : H →L[ℂ] H} (hA : IsHS b A) (B : H →L[ℂ] H) :
    hsNorm b ((projFin b n * B * projFin b n) * (projFin b n * A * projFin b n) - B * A) ≤
      ‖B‖ * hsNorm b (projFin b n * A * projFin b n - A) +
        hsNorm b ((projFin b n * B * projFin b n - B) * A) := by
  have hsp : (projFin b n * B * projFin b n) * (projFin b n * A * projFin b n) - B * A =
      (projFin b n * B * projFin b n) * (projFin b n * A * projFin b n - A) +
        (projFin b n * B * projFin b n - B) * A := by
    rw [mul_sub, sub_mul]; abel
  rw [hsp]
  have h1 := IsHS.mul_left b (projFin b n * B * projFin b n)
    (IsHS.sub b (hsNorm_projFin_sq b n A).1 hA)
  have h2 := (IsHS.mul_left b (projFin b n * B * projFin b n - B) hA).1
  exact (IsHS.add b h1.1 h2).2.trans (add_le_add
    (h1.2.trans (mul_le_mul_of_nonneg_right (opNorm_projFin_mul_le b n B) (hsNorm_nonneg _ _)))
    le_rfl)

private lemma tendsto_hsNorm_BA_projFin (b : HilbertBasis ℕ ℂ H)
    {A : H →L[ℂ] H} (hA : IsHS b A) (B : H →L[ℂ] H) :
    Tendsto (fun n => hsNorm b ((projFin b n * B * projFin b n) *
      (projFin b n * A * projFin b n) - B * A)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n => ‖B‖ * hsNorm b (projFin b n * A * projFin b n - A) +
      hsNorm b ((projFin b n * B * projFin b n - B) * A)) atTop (𝓝 (‖B‖ * 0 + 0)) :=
    ((tendsto_const_nhds (x := ‖B‖)).mul (tendsto_hsNorm_projFin_sub b hA)).add
      (tendsto_hsNorm_projFin_mul_left b hA B)
  simp only [mul_zero, add_zero] at hdom
  exact squeeze_zero (fun _ => hsNorm_nonneg _ _) (fun n => hsNorm_BA_projFin_le b n hA B) hdom

private lemma tendsto_hsNorm_AB_projFin (b : HilbertBasis ℕ ℂ H)
    {A : H →L[ℂ] H} (hA : IsHS b A) (B : H →L[ℂ] H) :
    Tendsto (fun n => hsNorm b ((projFin b n * A * projFin b n) *
      (projFin b n * B * projFin b n) - A * B)) atTop (𝓝 0) := by
  have hAadj := (IsHS.adjoint b hA).1
  have hBA := tendsto_hsNorm_BA_projFin b hAadj (ContinuousLinearMap.adjoint B)
  refine hBA.congr fun n => ?_
  have hhs : IsHS b ((projFin b n * A * projFin b n) * (projFin b n * B * projFin b n) - A * B) :=
    IsHS.sub b (IsHS.mul_right b (hsNorm_projFin_sq b n A).1 _).1 (IsHS.mul_right b hA B).1
  rw [← (IsHS.adjoint b hhs).2]
  congr 1
  rw [map_sub, adjoint_mul', adjoint_mul', adjoint_mul', adjoint_mul', adjoint_mul', adjoint_mul',
    projFin_adjoint, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

/-- **Sylvester commutativity for Hilbert–Schmidt `det₂`**:
if `A` is Hilbert–Schmidt and `B` is bounded, then `det₂(I - A * B) = det₂(I - B * A)`. -/
theorem det2_comm (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) (B : H →L[ℂ] H) :
    det2 b (A * B) = det2 b (B * A) := by
  let An : ℕ → H →L[ℂ] H := fun n => projFin b n * A * projFin b n
  let Bn : ℕ → H →L[ℂ] H := fun n => projFin b n * B * projFin b n
  have hL := tendsto_det2_of_hsNorm b (fun n => (IsHS.mul_right b (hsNorm_projFin_sq b n A).1 (Bn n)).1)
    (IsHS.mul_right b hA B).1 (tendsto_hsNorm_AB_projFin b hA B)
  have hR := tendsto_det2_of_hsNorm b (fun n => (IsHS.mul_left b (Bn n) (hsNorm_projFin_sq b n A).1).1)
    (IsHS.mul_left b B hA).1 (tendsto_hsNorm_BA_projFin b hA B)
  have hpt : ∀ n, det2 b (An n * Bn n) = det2 b (Bn n * An n) := by
    intro n
    have hp := projFin_mul_self b n
    have h1 : An n * Bn n = projFin b n * (A * projFin b n * B) * projFin b n := by
      dsimp only [An, Bn]
      calc projFin b n * A * projFin b n * (projFin b n * B * projFin b n)
          = projFin b n * A * (projFin b n * projFin b n) * B * projFin b n := by
              simp only [mul_assoc]
        _ = projFin b n * (A * projFin b n * B) * projFin b n := by rw [hp]; simp only [mul_assoc]
    have h2 : Bn n * An n = projFin b n * (B * projFin b n * A) * projFin b n := by
      dsimp only [An, Bn]
      calc projFin b n * B * projFin b n * (projFin b n * A * projFin b n)
          = projFin b n * B * (projFin b n * projFin b n) * A * projFin b n := by
              simp only [mul_assoc]
        _ = projFin b n * (B * projFin b n * A) * projFin b n := by rw [hp]; simp only [mul_assoc]
    rw [h1, h2, det2_projFin, det2_projFin]
    unfold det2Fin
    rw [← matComp_mul_projFin, ← matComp_mul_projFin]
    exact matDet2_comm (matComp b n A) (matComp b n B)
  exact tendsto_nhds_unique (hL.congr hpt) hR

/-- Every trace-class operator (`IsTC`) is Hilbert–Schmidt (`IsHS`). -/
lemma isHS_of_isTC (b : HilbertBasis ℕ ℂ H) {T : H →L[ℂ] H} (hT : IsTC b T) : IsHS b T := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  have haux : ∀ s : Finset (Fin n), IsHS b (∑ k ∈ s, A k * B k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold IsHS; simp [summable_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsHS.add b (IsHS.mul_right b (hA a) (B a)).1 ih).1
  exact haux Finset.univ

/-- Every Hilbert–Schmidt operator is compact (`IsCompactOperator`), being the operator-norm limit
of the finite-rank compressions `P_n A P_n`. -/
theorem isCompactOperator_of_isHS (b : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} (hA : IsHS b A) :
    IsCompactOperator (A : H → H) := by
  have hrank1 : ∀ x y : H, IsCompactOperator (InnerProductSpace.rankOne ℂ x y : H → H) := by
    intro x y
    have hid : IsCompactOperator (id : ℂ → ℂ) :=
      isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
    have hsmul : IsCompactOperator (fun z : ℂ => z • x) :=
      hid.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight x)
    exact hsmul.comp_clm (innerSL ℂ y)
  have hPcomp : ∀ n : ℕ, IsCompactOperator (projFin b n : H → H) := by
    intro n
    have haux : ∀ s : Finset (Fin n),
        IsCompactOperator ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i) : H →L[ℂ] H) : H → H) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact isCompactOperator_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hrank1 (b a) (b a)).add ih
    exact haux Finset.univ
  have hlim : Tendsto (fun n => projFin b n * A * projFin b n) atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_hsNorm_sub_projFin b hA)
    rw [norm_sub_rev]
    exact IsHS.norm_le b (IsHS.sub b hA (hsNorm_projFin_sq b n A).1)
  refine isCompactOperator_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have h1 : IsCompactOperator ((projFin b n * A : H →L[ℂ] H) : H → H) :=
    (hPcomp n).comp_clm A
  exact h1.comp_clm (projFin b n)

end HilbertSchmidtDet2

/-! ## 3. Analyticity, logarithmic derivative, and winding-number = trace-index -/

section AnalyticDet2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform convergence of `det2Fin b n (S z) → det2 b (S z)` on every compact subset `K ⊆ V`
when `S` is Hilbert–Schmidt-continuous on `V`. -/
theorem tendstoUniformlyOn_det2Fin (b : HilbertBasis ℕ ℂ H) {S : ℂ → H →L[ℂ] H} {V K : Set ℂ}
    (hS : HSContinuousOn b S V) (hK : IsCompact K) (hKV : K ⊆ V) :
    TendstoUniformlyOn (fun n z => det2Fin b n (S z)) (fun z => det2 b (S z)) atTop K := by
  classical
  have hnorm_c : ContinuousOn (fun z => hsNorm b (S z)) K := by
    intro z hz
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((hS.2 z (hKV hz)).mono_left (nhdsWithin_mono z hKV))
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Real.norm_eq_abs, abs_le]
    have h1 : hsNorm b (S w) ≤ hsNorm b (S w - S z) + hsNorm b (S z) := by
      have := (IsHS.add b (IsHS.sub b (hS.1 w (hKV hw)) (hS.1 z (hKV hz))) (hS.1 z (hKV hz))).2
      rwa [sub_add_cancel] at this
    have h2 : hsNorm b (S z) ≤ hsNorm b (S w - S z) + hsNorm b (S w) := by
      have := (IsHS.add b (IsHS.sub b (hS.1 z (hKV hz)) (hS.1 w (hKV hw))) (hS.1 w (hKV hw))).2
      rw [sub_add_cancel] at this
      have hsym : hsNorm b (S z - S w) = hsNorm b (S w - S z) := by
        simp [hsNorm, norm_sub_rev]
      linarith
    constructor <;> linarith
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hnorm_c
  let M : ℝ := max M₀ 0
  have hM : ∀ z ∈ K, hsNorm b (S z) ≤ M := fun z hz => by
    have h := hM₀ z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hsNorm_nonneg _ _)] at h
    exact h.trans (le_max_left _ _)
  let C : ℝ := Real.exp ((1 / 2 : ℝ) * (2 * M + 1) ^ 2)
  have hC : 0 < C := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hη : 0 < ε / (2 * C) := div_pos hε (by positivity)
  have hcover : ∀ z ∈ K, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ w ∈ K, w ∈ ball z δ → hsNorm b (S w - projFin b N * S w * projFin b N) < ε / C := by
    intro z hz
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_hsNorm_sub_projFin b (hS.1 z (hKV hz)))
      (ε / (2 * C)) hη
    have hN0 : hsNorm b (S z - projFin b N * S z * projFin b N) < ε / (2 * C) := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsNorm_nonneg _ _)] at hd
      exact hd
    obtain ⟨δ, hδ, hδw⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hS.2 z (hKV hz)) (ε / (2 * C)) hη
    refine ⟨N, δ, hδ, fun w hw hwd => ?_⟩
    have hSw : hsNorm b (S w - S z) < ε / (2 * C) := by
      have hd := hδw (hKV hw) (by simpa [mem_ball] using hwd)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsNorm_nonneg _ _)] at hd
      exact hd
    have hsp : S w - projFin b N * S w * projFin b N =
        ((S w - S z) - projFin b N * (S w - S z) * projFin b N) +
          (S z - projFin b N * S z * projFin b N) := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsp]
    have h1 := IsHS.sub b (IsHS.sub b (hS.1 w (hKV hw)) (hS.1 z (hKV hz)))
      (hsNorm_projFin_sq b N (S w - S z)).1
    have h2 := IsHS.sub b (hS.1 z (hKV hz)) (hsNorm_projFin_sq b N (S z)).1
    have htri := (IsHS.add b h1 h2).2
    have hle1 := hsNorm_sub_projFin_le b N (IsHS.sub b (hS.1 w (hKV hw)) (hS.1 z (hKV hz)))
    have hhalf : ε / (2 * C) + ε / (2 * C) = ε / C := by ring
    linarith
  choose Nf δf hδf hball using hcover
  let δfn : ℂ → ℝ := fun z => if hz : z ∈ K then δf z hz else 1
  let Nfn : ℂ → ℕ := fun z => if hz : z ∈ K then Nf z hz else 0
  have hopen : ∀ z ∈ K, IsOpen (ball z (δfn z)) := fun _ _ => isOpen_ball
  have hsub : K ⊆ ⋃ z ∈ K, ball z (δfn z) := by
    intro z hz
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    have hδz : δfn z = δf z hz := by dsimp only [δfn]; split_ifs; rfl
    rw [hδz]
    exact mem_ball_self (hδf z hz)
  obtain ⟨t, htK, htfin, htcover⟩ := hK.elim_finite_subcover_image hopen hsub
  let Nmax : ℕ := htfin.toFinset.sup Nfn
  refine Eventually.mono (eventually_ge_atTop Nmax) fun n hn z hz => ?_
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (htcover hz)
  have hwK : w ∈ K := htK hwt
  have hNw : Nf w hwK ≤ n := by
    have h1 : Nfn w ≤ Nmax := Finset.le_sup (f := Nfn) (htfin.mem_toFinset.mpr hwt)
    have h2 : Nfn w = Nf w hwK := by dsimp only [Nfn]; split_ifs; rfl
    omega
  have hδw : δfn w = δf w hwK := by dsimp only [δfn]; split_ifs; rfl
  have hzw' : z ∈ ball w (δf w hwK) := by rwa [← hδw]
  have htail : hsNorm b (S z - projFin b n * S z * projFin b n) < ε / C :=
    (hsNorm_sub_projFin_antitone b hNw (hS.1 z (hKV hz))).trans_lt (hball w hwK z hz hzw')
  have hMz : Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b (S z) + 1) ^ 2) ≤ C := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ 2 * hsNorm b (S z) + 1 := by linarith [hsNorm_nonneg b (S z)]
    have h1 : 2 * hsNorm b (S z) + 1 ≤ 2 * M + 1 := by linarith [hM z hz]
    have hsq := pow_le_pow_left₀ hnn h1 2
    linarith
  rw [dist_eq_norm]
  calc ‖det2 b (S z) - det2Fin b n (S z)‖
      ≤ hsNorm b (S z - projFin b n * S z * projFin b n) *
          Real.exp ((1 / 2 : ℝ) * (2 * hsNorm b (S z) + 1) ^ 2) :=
        norm_det2_sub_det2Fin_le b n (hS.1 z (hKV hz))
    _ ≤ hsNorm b (S z - projFin b n * S z * projFin b n) * C :=
        mul_le_mul_of_nonneg_left hMz (hsNorm_nonneg _ _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right htail hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Holomorphy of `z ↦ det₂(I - S(z))`** and locally uniform convergence of its finite
compressions and their derivatives on an open set `V`. -/
theorem det2_differentiableOn (b : HilbertBasis ℕ ℂ H) {S S' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hV : IsOpen V) (hSd : ∀ z ∈ V, HasDerivAt S (S' z) z) (hShs : HSContinuousOn b S V) :
    DifferentiableOn ℂ (fun z => det2 b (S z)) V ∧
      TendstoLocallyUniformlyOn (fun n => deriv (fun z => det2Fin b n (S z)))
        (deriv (fun z => det2 b (S z))) atTop V := by
  have hloc : TendstoLocallyUniformlyOn (fun n z => det2Fin b n (S z))
      (fun z => det2 b (S z)) atTop V := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV]
    intro K hKV hK
    exact tendstoUniformlyOn_det2Fin b hShs hK hKV
  have hdiff_n : ∀ n : ℕ, DifferentiableOn ℂ (fun z => det2Fin b n (S z)) V := by
    intro n z hz
    have hM : ∀ i j : Fin n, HasDerivAt (fun w => matComp b n (S w) i j)
        (matComp b n (S' z) i j) z := by
      intro i j
      let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
        (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b j))
      exact L.hasFDerivAt.comp_hasDerivAt z (hSd z hz)
    exact (hasDerivAt_matDet2_adj (M := fun w => matComp b n (S w))
      (M' := fun w => matComp b n (S' w)) hM).differentiableAt.differentiableWithinAt
  have hdiff := hloc.differentiableOn (Eventually.of_forall hdiff_n) hV
  have hderiv := hloc.deriv (Eventually.of_forall hdiff_n) hV
  exact ⟨hdiff, hderiv⟩

/-- Identification of the matrix inverse of `1 - matComp b n A` with the compression of
`Ring.inverse (1 - P_n A P_n)`. -/
private lemma matComp_inverse_projFin (b : HilbertBasis ℕ ℂ H) (n : ℕ) {A : H →L[ℂ] H}
    (hu : IsUnit (1 - projFin b n * A * projFin b n)) :
    IsUnit (1 - matComp b n A) ∧
      Ring.inverse (1 - matComp b n A) =
        matComp b n (Ring.inverse (1 - projFin b n * A * projFin b n)) := by
  let P : H →L[ℂ] H := projFin b n
  let An : H →L[ℂ] H := P * A * P
  let Jn : H →L[ℂ] H := Ring.inverse (1 - An)
  have hP2 : P * P = P := projFin_mul_self b n
  have hJ1 : (1 - An) * Jn = 1 := Ring.mul_inverse_cancel _ hu
  have hJ2 : Jn * (1 - An) = 1 := Ring.inverse_mul_cancel _ hu
  have hAnP : An * P = An := by dsimp only [An]; rw [mul_assoc, hP2]
  have hPAn : P * An = An := by dsimp only [An]; rw [← mul_assoc, ← mul_assoc, hP2]
  have hQ_An : (1 - P) * An = 0 := by rw [sub_mul, one_mul, hPAn, sub_self]
  have hAn_Q : An * (1 - P) = 0 := by rw [mul_sub, mul_one, hAnP, sub_self]
  have hJ_sub : Jn - 1 = Jn * An := by
    rw [mul_sub, mul_one] at hJ2
    exact eq_of_sub_eq_zero (by rw [← hJ2]; abel)
  have hJ_sub' : Jn - 1 = An * Jn := by
    rw [sub_mul, one_mul] at hJ1
    exact eq_of_sub_eq_zero (by rw [← hJ1]; abel)
  have hPJP : P * Jn * P = Jn * P := by
    have h1 : (1 - P) * Jn * P = 0 := by
      have : (1 - P) * Jn = 1 - P := by
        calc (1 - P) * Jn = (1 - P) * (1 + An * Jn) := by rw [← hJ_sub']; congr 1; abel
          _ = (1 - P) + ((1 - P) * An) * Jn := by rw [mul_add, mul_one, ← mul_assoc]
          _ = 1 - P := by rw [hQ_An, zero_mul, add_zero]
      rw [this, sub_mul, one_mul, hP2, sub_self]
    rw [sub_mul, one_mul] at h1
    exact (sub_eq_zero.mp h1).symm
  have hPJP' : P * Jn * P = P * Jn := by
    have h1 : P * Jn * (1 - P) = 0 := by
      have : Jn * (1 - P) = 1 - P := by
        calc Jn * (1 - P) = (1 + Jn * An) * (1 - P) := by rw [← hJ_sub]; congr 1; abel
          _ = (1 - P) + Jn * (An * (1 - P)) := by rw [add_mul, one_mul, mul_assoc]
          _ = 1 - P := by rw [hAn_Q, mul_zero, add_zero]
      rw [mul_assoc, this, mul_sub, mul_one, hP2, sub_self]
    rw [mul_sub, mul_one] at h1
    exact (sub_eq_zero.mp h1).symm
  have hM1 : (1 - matComp b n A) = matComp b n (1 - An) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, matComp]
    have h1 : ⟪b i, (1 : H →L[ℂ] H) (b j)⟫_ℂ = if i = j then 1 else 0 := by
      change ⟪b i, b j⟫_ℂ = _
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1]
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        simp [hij, b.orthonormal.2 hne]
    have h2 : ⟪b i, An (b j)⟫_ℂ = ⟪b i, A (b j)⟫_ℂ := by
      change ⟪b i, P (A (P (b j)))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, projFin_adjoint, projFin_basis, projFin_basis]
      simp [i.isLt, j.isLt]
    rw [_root_.sub_apply, inner_sub_right, h1, h2]
  have hmul1 : (1 - matComp b n A) * matComp b n Jn = 1 := by
    rw [hM1, matComp_mul_projFin]
    have hprod : (1 - An) * P * Jn = P := by
      calc (1 - An) * P * Jn = (1 - An) * (P * Jn) := mul_assoc _ _ _
        _ = (1 - An) * (Jn * P) := by rw [← hPJP', hPJP]
        _ = ((1 - An) * Jn) * P := (mul_assoc _ _ _).symm
        _ = P := by rw [hJ1, one_mul]
    rw [hprod]
    ext i j
    simp only [matComp, Matrix.one_apply]
    rw [projFin_basis]; simp only [j.isLt, ite_true]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, b.orthonormal.2 hne]
  have hmul2 : matComp b n Jn * (1 - matComp b n A) = 1 := by
    rw [hM1, matComp_mul_projFin]
    have hprod : Jn * P * (1 - An) = P := by
      calc Jn * P * (1 - An) = P * Jn * (1 - An) := by rw [← hPJP, hPJP']
        _ = P * (Jn * (1 - An)) := mul_assoc _ _ _
        _ = P := by rw [hJ2, mul_one]
    rw [hprod]
    ext i j
    simp only [matComp, Matrix.one_apply]
    rw [projFin_basis]; simp only [j.isLt, ite_true]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, b.orthonormal.2 hne]
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨1 - matComp b n A, matComp b n Jn, hmul1, hmul2⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change Ring.inverse (u : Matrix (Fin n) (Fin n) ℂ) = matComp b n Jn
  rw [Ring.inverse_unit]; rfl

/-- Exact trace equality between the finite-dimensional logarithmic derivative and `btr`. -/
private lemma trace_matComp_logDeriv (b : HilbertBasis ℕ ℂ H) (n : ℕ) {A A' : H →L[ℂ] H}
    (hu : IsUnit (1 - projFin b n * A * projFin b n)) :
    ((Ring.inverse (1 - matComp b n A) - 1) * matComp b n A').trace =
      btr b ((Ring.inverse (1 - projFin b n * A * projFin b n) *
        (projFin b n * A * projFin b n)) * (projFin b n * A' * projFin b n)) := by
  let P : H →L[ℂ] H := projFin b n
  let An : H →L[ℂ] H := P * A * P
  let Jn : H →L[ℂ] H := Ring.inverse (1 - An)
  have hinv := (matComp_inverse_projFin b n hu).2
  have hJ2 : Jn * (1 - An) = 1 := Ring.inverse_mul_cancel _ hu
  have hJ_sub : Jn - 1 = Jn * An := by
    rw [mul_sub, mul_one] at hJ2
    exact eq_of_sub_eq_zero (by rw [← hJ2]; abel)
  have hmat_sub : Ring.inverse (1 - matComp b n A) - 1 = matComp b n (Jn * An) := by
    rw [hinv, ← hJ_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, matComp, _root_.sub_apply,
      inner_sub_right]
    congr 1
    change (if i = j then (1 : ℂ) else 0) = ⟪b i, b j⟫_ℂ
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, b.orthonormal.2 hne]
  rw [hmat_sub, matComp_mul_projFin]
  unfold Matrix.trace Matrix.diag btr
  have hterm : ∀ k : ℕ, ⟪b k, ((Jn * An) * (P * A' * P)) (b k)⟫_ℂ =
      if hk : k < n then ⟪b k, ((Jn * An) * P * A') (b k)⟫_ℂ else 0 := by
    intro k
    change ⟪b k, (Jn * An) (P (A' (P (b k))))⟫_ℂ = _
    rw [projFin_basis]
    split_ifs with hk
    · rfl
    · simp
  change ∑ i : Fin n, matComp b n ((Jn * An) * P * A') i i =
    ∑' k : ℕ, ⟪b k, ((Jn * An) * (P * A' * P)) (b k)⟫_ℂ
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
    simp [Finset.mem_range.not.mp hk]]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [matComp]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- **Logarithmic derivative formula for `det₂(I - S(z))`**:
if `S` is holomorphic and HS-continuous on open `V`, `1 - S z` is invertible, and `S' z` is
Hilbert–Schmidt, then `det2 b (S z) ≠ 0` and
`deriv (fun w => det2 b (S w)) z / det2 b (S z) = -btr b ((Ring.inverse (1 - S z) * S z) * S' z)`. -/
theorem det2_logDeriv (b : HilbertBasis ℕ ℂ H) {S S' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hV : IsOpen V) (hSd : ∀ w ∈ V, HasDerivAt S (S' w) w) (hShs : HSContinuousOn b S V)
    {z : ℂ} (hz : z ∈ V) (hu : IsUnit (1 - S z)) (hS'z : IsHS b (S' z)) :
    det2 b (S z) ≠ 0 ∧
      deriv (fun w => det2 b (S w)) z / det2 b (S z) =
        -btr b ((Ring.inverse (1 - S z) * S z) * S' z) := by
  have hne : det2 b (S z) ≠ 0 := det2_ne_zero_of_isUnit b (hShs.1 z hz) hu
  refine ⟨hne, ?_⟩
  obtain ⟨-, hderiv_loc⟩ := det2_differentiableOn b hV hSd hShs
  have hderiv_pt : Tendsto (fun n => deriv (fun w => det2Fin b n (S w)) z) atTop
      (𝓝 (deriv (fun w => det2 b (S w)) z)) := hderiv_loc.tendsto_at hz
  have hval_pt : Tendsto (fun n => det2Fin b n (S z)) atTop (𝓝 (det2 b (S z))) :=
    tendsto_det2Fin b (hShs.1 z hz)
  have hLHS : Tendsto (fun n => deriv (fun w => det2Fin b n (S w)) z / det2Fin b n (S z)) atTop
      (𝓝 (deriv (fun w => det2 b (S w)) z / det2 b (S z))) := hderiv_pt.div hval_pt hne
  let An : ℕ → H →L[ℂ] H := fun n => projFin b n * S z * projFin b n
  let Bn : ℕ → H →L[ℂ] H := fun n => projFin b n * S' z * projFin b n
  have hAn_hs : ∀ n, IsHS b (An n) := fun n => (hsNorm_projFin_sq b n (S z)).1
  have hBn_hs : ∀ n, IsHS b (Bn n) := fun n => (hsNorm_projFin_sq b n (S' z)).1
  have hAn_lim : Tendsto (fun n => hsNorm b (An n - S z)) atTop (𝓝 0) :=
    tendsto_hsNorm_projFin_sub b (hShs.1 z hz)
  have hBn_lim : Tendsto (fun n => hsNorm b (Bn n - S' z)) atTop (𝓝 0) :=
    tendsto_hsNorm_projFin_sub b hS'z
  have hAn_op : Tendsto An atTop (𝓝 (S z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => IsHS.norm_le b (IsHS.sub b (hAn_hs n) (hShs.1 z hz))) hAn_lim
  have h1An_lim : Tendsto (fun n => 1 - An n) atTop (𝓝 (1 - S z)) :=
    tendsto_const_nhds.sub hAn_op
  have hu_ev : ∀ᶠ n in atTop, IsUnit (1 - An n) :=
    h1An_lim.eventually (Units.isOpen.mem_nhds hu)
  have hJn_lim : Tendsto (fun n => Ring.inverse (1 - An n)) atTop (𝓝 (Ring.inverse (1 - S z))) := by
    have hc := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at hc
    exact hc.tendsto.comp h1An_lim
  have hJnAn_lim : Tendsto (fun n => hsNorm b (Ring.inverse (1 - An n) * An n -
      Ring.inverse (1 - S z) * S z)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => ‖Ring.inverse (1 - An n)‖ * hsNorm b (An n - S z) +
        ‖Ring.inverse (1 - An n) - Ring.inverse (1 - S z)‖ * hsNorm b (S z)) atTop
        (𝓝 (‖Ring.inverse (1 - S z)‖ * 0 + 0 * hsNorm b (S z))) :=
      (hJn_lim.norm.mul hAn_lim).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hJn_lim).mul (tendsto_const_nhds (x := hsNorm b (S z))))
    simp only [mul_zero, zero_mul, add_zero] at hdom
    refine squeeze_zero (fun _ => hsNorm_nonneg _ _) (fun n => ?_) hdom
    have hsp : Ring.inverse (1 - An n) * An n - Ring.inverse (1 - S z) * S z =
        Ring.inverse (1 - An n) * (An n - S z) +
          (Ring.inverse (1 - An n) - Ring.inverse (1 - S z)) * S z := by
      rw [mul_sub, sub_mul]; abel
    rw [hsp]
    have h1 := IsHS.mul_left b (Ring.inverse (1 - An n)) (IsHS.sub b (hAn_hs n) (hShs.1 z hz))
    have h2 := IsHS.mul_left b (Ring.inverse (1 - An n) - Ring.inverse (1 - S z)) (hShs.1 z hz)
    exact (IsHS.add b h1.1 h2.1).2.trans (add_le_add h1.2 h2.2)
  have hbtr_lim : Tendsto (fun n => -btr b ((Ring.inverse (1 - An n) * An n) * Bn n)) atTop
      (𝓝 (-btr b ((Ring.inverse (1 - S z) * S z) * S' z))) :=
    (tendsto_btr_mul_of_hsNorm b (fun n => (IsHS.mul_left b _ (hAn_hs n)).1) hBn_hs
      (IsHS.mul_left b _ (hShs.1 z hz)).1 hS'z hJnAn_lim hBn_lim
      (fun n => by rw [(hsNorm_projFin_sq b n (S' z)).2]; exact matFrob_matComp_le b n hS'z)).neg
  have hval_ne : ∀ᶠ n in atTop, det2Fin b n (S z) ≠ 0 := hval_pt.eventually_ne hne
  have heq_ev : ∀ᶠ n in atTop,
      deriv (fun w => det2Fin b n (S w)) z / det2Fin b n (S z) =
        -btr b ((Ring.inverse (1 - An n) * An n) * Bn n) := by
    filter_upwards [hu_ev, hval_ne] with n hun hdn
    have hM : ∀ i j : Fin n, HasDerivAt (fun w => matComp b n (S w) i j)
        (matComp b n (S' z) i j) z := by
      intro i j
      let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
        (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b j))
      exact L.hasFDerivAt.comp_hasDerivAt z (hSd z hz)
    have hmu := (matComp_inverse_projFin b n hun).1
    have hd := (hasDerivAt_matDet2 (M := fun w => matComp b n (S w))
      (M' := fun w => matComp b n (S' w)) hM hmu).deriv
    unfold det2Fin at hdn
    change deriv (fun w => matDet2 (matComp b n (S w))) z / matDet2 (matComp b n (S z)) = _
    rw [hd, mul_div_cancel_left₀ _ hdn, trace_matComp_logDeriv b n hun]
  exact tendsto_nhds_unique (hLHS.congr' heq_ev) hbtr_lim

/-- Circle winding number `(2πi)⁻¹ ∮_{C(c, r)} (f' / f) dz`. -/
noncomputable def circleWind (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), deriv f z / f z

/-- **Winding number of `det₂(I - S(z))` equals the trace index**:
if `S` is holomorphic and HS-continuous on an open set `V` containing `sphere c r` (`r > 0`),
`I - S(z)` is invertible on `sphere c r`, and `S'` is trace-class-continuous on `sphere c r`,
then `det₂(I - S(z))` is holomorphic on `V`, zero-free on `sphere c r`, and
`circleWind (fun z => det2 b (S z)) c r = (2πi)⁻¹ ∮_{C(c, r)} -btr((I - S(z))⁻¹ S'(z)) dz`. -/
theorem det2_winding_eq_trace_index (b : HilbertBasis ℕ ℂ H) {S S' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hV : IsOpen V) (hSV : sphere c r ⊆ V)
    (hSd : ∀ z ∈ V, HasDerivAt S (S' z) z) (hShs : HSContinuousOn b S V)
    (hunit : ∀ z ∈ sphere c r, IsUnit (1 - S z))
    (hS'tc : TCContinuousOn b S' (sphere c r)) :
    DifferentiableOn ℂ (fun z => det2 b (S z)) V ∧
      (∀ z ∈ sphere c r, det2 b (S z) ≠ 0) ∧
      circleWind (fun z => det2 b (S z)) c r =
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), -btr b (Ring.inverse (1 - S z) * S' z) := by
  have hdiff := (det2_differentiableOn b hV hSd hShs).1
  have hne : ∀ z ∈ sphere c r, det2 b (S z) ≠ 0 := fun z hz =>
    det2_ne_zero_of_isUnit b (hShs.1 z (hSV hz)) (hunit z hz)
  refine ⟨hdiff, hne, ?_⟩
  have hpt : ∀ z ∈ sphere c r,
      deriv (fun w => det2 b (S w)) z / det2 b (S z) =
        -btr b (Ring.inverse (1 - S z) * S' z) + btr b (S' z) := by
    intro z hz
    have hS'z_tc : IsTC b (S' z) := hS'tc.isTC b hz
    have hS'z_hs : IsHS b (S' z) := isHS_of_isTC b hS'z_tc
    have hlog := (det2_logDeriv b hV hSd hShs (hSV hz) (hunit z hz) hS'z_hs).2
    rw [hlog]
    have hJ : Ring.inverse (1 - S z) * (1 - S z) = 1 := Ring.inverse_mul_cancel _ (hunit z hz)
    have hsub : Ring.inverse (1 - S z) * S z = Ring.inverse (1 - S z) - 1 := by
      calc Ring.inverse (1 - S z) * S z
          = Ring.inverse (1 - S z) - (Ring.inverse (1 - S z) - Ring.inverse (1 - S z) * S z) := by
              abel
        _ = Ring.inverse (1 - S z) - Ring.inverse (1 - S z) * (1 - S z) := by
              rw [mul_sub, mul_one]
        _ = Ring.inverse (1 - S z) - 1 := by rw [hJ]
    rw [hsub, sub_mul, one_mul,
      btr_sub b (IsTC.mul_left b (Ring.inverse (1 - S z)) hS'z_tc) hS'z_tc]
    ring
  have hS'_zero : (∮ z in C(c, r), btr b (S' z)) = 0 := by
    rw [← (btr_circleIntegral b hr.le hS'tc).2]
    suffices h0 : (∮ z in C(c, r), S' z) = 0 by rw [h0]; simp [btr]
    have hθ_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun θ => S (circleMap c r θ))
          (deriv (circleMap c r) θ • S' (circleMap c r θ)) θ := by
      intro θ _
      have hzV : circleMap c r θ ∈ V := hSV (circleMap_mem_sphere c hr.le θ)
      exact ((hSd _ hzV).scomp θ (hasDerivAt_circleMap c r θ)).congr_deriv (by rw [deriv_circleMap])
    have hS'c : ContinuousOn S' (sphere c r) := by
      obtain ⟨n, A, B, hA, hB, hEq⟩ := hS'tc
      have hc : ContinuousOn (fun z => ∑ k : Fin n, A k z * B k z) (sphere c r) :=
        continuousOn_finsetSum Finset.univ fun k _ =>
          (HSContinuousOn.continuousOn b (hA k)).mul (HSContinuousOn.continuousOn b (hB k))
      exact hc.congr fun z hz => hEq z hz
    have hint : IntervalIntegrable
        (fun θ => deriv (circleMap c r) θ • S' (circleMap c r θ)) volume 0 (2 * π) :=
      (ContinuousOn.circleIntegrable (E := H →L[ℂ] H) hr.le hS'c).out
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv hint
    have hper : circleMap c r (2 * π) = circleMap c r 0 := by simp [circleMap]
    rw [hper, sub_self] at hftc
    exact hftc
  have hSc : ContinuousOn S (sphere c r) := (hShs.continuousOn b).mono hSV
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - S z)) (sphere c r) := by
    intro z hz
    have hu := hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - S w) (sphere c r) z :=
      continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => 1 - S w) (x := z) h2 h1
  have hi1 : CircleIntegrable (fun z => -btr b (Ring.inverse (1 - S z) * S' z)) c r :=
    ((hS'tc.mul_left b hJc).continuousOn_btr b).neg.circleIntegrable hr.le
  have hi2 : CircleIntegrable (fun z => btr b (S' z)) c r :=
    (hS'tc.continuousOn_btr b).circleIntegrable hr.le
  unfold circleWind
  congr 1
  rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_add hi1 hi2, hS'_zero,
    add_zero]

end AnalyticDet2

end ThermoBlowup.Left
