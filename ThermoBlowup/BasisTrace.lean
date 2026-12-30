/-
# Basis traces, Hilbert–Schmidt operators and contour integrals

Formalization of the Hilbert–Schmidt ideal, factorized trace class, cyclicity, finite-rank
idempotent traces, contour-integral trace interchange, block traces on `H × H`, and the
vanishing index of `I - W` for `‖W‖ < 1`, relative to a fixed Hilbert basis `b`.
-/
import ThermoBlowup.BasisTraceDefs

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real ENNReal

set_option linter.unusedSectionVars false

namespace ThermoBlowup.BasisTrace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ι ℂ H)

/-! ### Auxiliary Hilbert-space and infinite-sum lemmas -/

private lemma parseval_hasSum (x : H) : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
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

private lemma parseval_summable (x : H) : Summable fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
  (parseval_hasSum b x).summable

private lemma parseval_tsum (x : H) : ∑' i, ‖⟪b i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 :=
  (parseval_hasSum b x).tsum_eq

private lemma hsNorm_sq (A : H →L[ℂ] H) : hsNorm b A ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  unfold hsNorm
  exact Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)

/-- Cauchy–Schwarz for square-summable nonnegative families on an arbitrary index type `ι`. -/
private lemma tsum_mul_le_sqrt_mul_sqrt {u v : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i)
    (hu : Summable fun i => u i ^ 2) (hv : Summable fun i => v i ^ 2) :
    Summable (fun i => u i * v i) ∧
      ∑' i, u i * v i ≤ Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' i, v i ^ 2) := by
  have hsum : Summable fun i => u i * v i := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hu0 i) (hv0 i)) (fun i => ?_)
      ((hu.add hv).div_const 2)
    have : 0 ≤ (u i - v i) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨hsum, ?_⟩
  set U := ∑' i, u i ^ 2 with hUdef
  set V := ∑' i, v i ^ 2 with hVdef
  have hU0 : 0 ≤ U := tsum_nonneg fun i => sq_nonneg _
  have hV0 : 0 ≤ V := tsum_nonneg fun i => sq_nonneg _
  rcases eq_or_lt_of_le hU0 with hUeq | hUpos
  · have hu_zero : ∀ i, u i = 0 := by
      intro i
      have hle : u i ^ 2 ≤ U := hu.le_tsum i fun j _ => sq_nonneg _
      have hsq : u i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have : (∑' i, u i * v i) = 0 := by simp [hu_zero]
    rw [this]; positivity
  · set t := Real.sqrt V / Real.sqrt U with htdef
    have hsqU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUpos
    have hquad : ∀ i, 0 ≤ t ^ 2 * u i ^ 2 - 2 * t * (u i * v i) + v i ^ 2 := fun i => by
      have : (t * u i - v i) ^ 2 = t ^ 2 * u i ^ 2 - 2 * t * (u i * v i) + v i ^ 2 := by ring
      rw [← this]; exact sq_nonneg _
    have hsum1 : Summable fun i => t ^ 2 * u i ^ 2 := hu.mul_left _
    have hsum2 : Summable fun i => 2 * t * (u i * v i) := hsum.mul_left _
    have h0 : 0 ≤ ∑' i, (t ^ 2 * u i ^ 2 - 2 * t * (u i * v i) + v i ^ 2) := tsum_nonneg hquad
    rw [(hsum1.sub hsum2).tsum_add hv, hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left] at h0
    have hUt : t ^ 2 * U = V := by
      rw [htdef, div_pow, Real.sq_sqrt hV0, Real.sq_sqrt hU0]
      field_simp
    have h2t : 2 * t * ∑' i, u i * v i ≤ 2 * V := by linarith
    rcases eq_or_lt_of_le hV0 with hVeq | hVpos
    · have hv_zero : ∀ i, v i = 0 := by
        intro i
        have hle : v i ^ 2 ≤ V := hv.le_tsum i fun j _ => sq_nonneg _
        have hsq : v i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq
      have : (∑' i, u i * v i) = 0 := by simp [hv_zero]
      rw [this]; positivity
    · have htpos : 0 < t := div_pos (Real.sqrt_pos.mpr hVpos) hsqU
      have hle : ∑' i, u i * v i ≤ V / t := by
        rw [le_div_iff₀ htpos]; linarith
      have hVt : V / t = Real.sqrt U * Real.sqrt V := by
        have hsqV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
        rw [htdef, div_div_eq_mul_div, div_eq_iff hsqV]
        calc V * Real.sqrt U = Real.sqrt V * Real.sqrt V * Real.sqrt U := by
              rw [Real.mul_self_sqrt hV0]
          _ = Real.sqrt U * Real.sqrt V * Real.sqrt V := by ring
      rwa [hVt] at hle

/-! ## M1. The Hilbert–Schmidt ideal -/

theorem isHS_zero : IsHS b (0 : H →L[ℂ] H) := by
  simp [IsHS]

theorem hsNorm_nonneg (A : H →L[ℂ] H) : 0 ≤ hsNorm b A :=
  Real.sqrt_nonneg _

theorem IsHS.adjoint {A : H →L[ℂ] H} (h : IsHS b A) :
    IsHS b (ContinuousLinearMap.adjoint A) ∧
      hsNorm b (ContinuousLinearMap.adjoint A) = hsNorm b A := by
  have heq : (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) =
      ∑' j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint A (b j)‖ ^ 2) := by
    have hL : ∀ i, ENNReal.ofReal (‖A (b i)‖ ^ 2) =
        ∑' j, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
      intro i
      rw [← parseval_tsum b (A (b i)),
        ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) (parseval_summable b (A (b i)))]
    have hR : ∀ j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint A (b j)‖ ^ 2) =
        ∑' i, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
      intro j
      rw [← parseval_tsum b (ContinuousLinearMap.adjoint A (b j)),
        ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _)
          (parseval_summable b (ContinuousLinearMap.adjoint A (b j)))]
      congr 1; ext i
      rw [norm_inner_symm, ContinuousLinearMap.adjoint_inner_left]
    simp_rw [hL, hR]
    exact tsum_comm
  have hfin : (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) = ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h).symm
  have hne_top : (∑' j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint A (b j)‖ ^ 2)) ≠ ⊤ := by
    rw [← heq, hfin]
    exact ENNReal.ofReal_ne_top
  have hHS_adj : IsHS b (ContinuousLinearMap.adjoint A) := by
    have hs := ENNReal.summable_toReal hne_top
    refine hs.congr fun j => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hHS_adj, ?_⟩
  have htsum : ∑' j, ‖ContinuousLinearMap.adjoint A (b j)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hHS_adj
    rw [← heq, hfin] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at h2
  unfold hsNorm
  rw [htsum]

theorem IsHS.mul_left (B : H →L[ℂ] H) {A : H →L[ℂ] H} (h : IsHS b A) :
    IsHS b (B * A) ∧ hsNorm b (B * A) ≤ ‖B‖ * hsNorm b A := by
  have hS : Summable fun i => ‖A (b i)‖ ^ 2 := h
  have hpt : ∀ i, ‖(B * A) (b i)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖A (b i)‖ ^ 2 := by
    intro i
    change ‖B (A (b i))‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖A (b i)‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  have hHS : IsHS b (B * A) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt (hS.mul_left _)
  refine ⟨hHS, ?_⟩
  unfold hsNorm
  calc Real.sqrt (∑' i, ‖(B * A) (b i)‖ ^ 2) ≤ Real.sqrt (∑' i, ‖B‖ ^ 2 * ‖A (b i)‖ ^ 2) :=
        Real.sqrt_le_sqrt (Summable.tsum_le_tsum hpt hHS (hS.mul_left _))
    _ = Real.sqrt (‖B‖ ^ 2 * ∑' i, ‖A (b i)‖ ^ 2) := by rw [tsum_mul_left]
    _ = ‖B‖ * Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem IsHS.mul_right {A : H →L[ℂ] H} (h : IsHS b A) (B : H →L[ℂ] H) :
    IsHS b (A * B) ∧ hsNorm b (A * B) ≤ hsNorm b A * ‖B‖ := by
  have hAadj := IsHS.adjoint b h
  have hprod := IsHS.mul_left b (ContinuousLinearMap.adjoint B) hAadj.1
  have hcomp : ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
    ContinuousLinearMap.adjoint_comp A B
  have hAB_adj : IsHS b (ContinuousLinearMap.adjoint (A * B)) := hcomp ▸ hprod.1
  have hback := IsHS.adjoint b hAB_adj
  rw [ContinuousLinearMap.adjoint_adjoint] at hback
  refine ⟨hback.1, ?_⟩
  rw [hback.2, hcomp]
  calc hsNorm b (ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A) ≤
      ‖ContinuousLinearMap.adjoint B‖ * hsNorm b (ContinuousLinearMap.adjoint A) := hprod.2
    _ = ‖B‖ * hsNorm b A := by rw [LinearIsometryEquiv.norm_map, hAadj.2]
    _ = hsNorm b A * ‖B‖ := mul_comm _ _

theorem IsHS.add {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    IsHS b (A + B) ∧ hsNorm b (A + B) ≤ hsNorm b A + hsNorm b B := by
  have hAs : Summable fun i => ‖A (b i)‖ ^ 2 := hA
  have hBs : Summable fun i => ‖B (b i)‖ ^ 2 := hB
  obtain ⟨hcs_sum, hcs_le⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun i => norm_nonneg (A (b i))) (fun i => norm_nonneg (B (b i))) hAs hBs
  have hpt : ∀ i, ‖(A + B) (b i)‖ ^ 2 ≤
      ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 := by
    intro i
    have h1 : ‖(A + B) (b i)‖ ≤ ‖A (b i)‖ + ‖B (b i)‖ := norm_add_le _ _
    have h2 : ‖(A + B) (b i)‖ ^ 2 ≤ (‖A (b i)‖ + ‖B (b i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖A (b i)‖ + ‖B (b i)‖) ^ 2 =
      ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 by ring]
  have hdom : Summable fun i => ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 :=
    (hAs.add (hcs_sum.mul_left 2)).add hBs
  have hHS : IsHS b (A + B) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hdom
  refine ⟨hHS, ?_⟩
  have hsq : ∑' i, ‖(A + B) (b i)‖ ^ 2 ≤ (hsNorm b A + hsNorm b B) ^ 2 := by
    calc ∑' i, ‖(A + B) (b i)‖ ^ 2 ≤
        ∑' i, (‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hHS hdom
      _ = (∑' i, ‖A (b i)‖ ^ 2) + 2 * (∑' i, ‖A (b i)‖ * ‖B (b i)‖) + ∑' i, ‖B (b i)‖ ^ 2 := by
          rw [(hAs.add (hcs_sum.mul_left 2)).tsum_add hBs, hAs.tsum_add (hcs_sum.mul_left 2),
            tsum_mul_left]
      _ ≤ hsNorm b A ^ 2 + 2 * (hsNorm b A * hsNorm b B) + hsNorm b B ^ 2 := by
          rw [← hsNorm_sq b A, ← hsNorm_sq b B]
          unfold hsNorm at *
          linarith
      _ = (hsNorm b A + hsNorm b B) ^ 2 := by ring
  unfold hsNorm
  calc Real.sqrt (∑' i, ‖(A + B) (b i)‖ ^ 2) ≤ Real.sqrt ((hsNorm b A + hsNorm b B) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = hsNorm b A + hsNorm b B :=
        Real.sqrt_sq (add_nonneg (hsNorm_nonneg b A) (hsNorm_nonneg b B))

theorem IsHS.smul (k : ℂ) {A : H →L[ℂ] H} (h : IsHS b A) :
    IsHS b (k • A) ∧ hsNorm b (k • A) = ‖k‖ * hsNorm b A := by
  have hS : Summable fun i => ‖A (b i)‖ ^ 2 := h
  have heq : (fun i => ‖(k • A) (b i)‖ ^ 2) = fun i => ‖k‖ ^ 2 * ‖A (b i)‖ ^ 2 := by
    ext i
    rw [_root_.smul_apply, norm_smul, mul_pow]
  have hHS : IsHS b (k • A) := by
    unfold IsHS; rw [heq]; exact hS.mul_left _
  refine ⟨hHS, ?_⟩
  unfold hsNorm
  rw [heq, tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem IsHS.sub {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) : IsHS b (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact (IsHS.add b hA (IsHS.smul b (-1) hB).1).1

private lemma hsNorm_neg (A : H →L[ℂ] H) : hsNorm b (-A) = hsNorm b A := by
  simp only [hsNorm, _root_.neg_apply, norm_neg]

private lemma hsNorm_sub_comm (A B : H →L[ℂ] H) : hsNorm b (A - B) = hsNorm b (B - A) := by
  rw [← neg_sub, hsNorm_neg]

theorem IsHS.norm_le {A : H →L[ℂ] H} (h : IsHS b A) : ‖A‖ ≤ hsNorm b A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg b A)
  intro x
  have hAadj := IsHS.adjoint b h
  have hAadjS : Summable fun i => ‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2 := hAadj.1
  have hpt : ∀ i, ‖⟪b i, A x⟫_ℂ‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2 * ‖x‖ ^ 2 := by
    intro i
    rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hsq : ‖A x‖ ^ 2 ≤ (hsNorm b A * ‖x‖) ^ 2 := by
    rw [← parseval_tsum b (A x)]
    calc ∑' i, ‖⟪b i, A x⟫_ℂ‖ ^ 2 ≤
        ∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2 * ‖x‖ ^ 2 :=
          (parseval_summable b (A x)).tsum_le_tsum hpt (hAadjS.mul_right _)
      _ = (∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2) * ‖x‖ ^ 2 := tsum_mul_right
      _ = hsNorm b (ContinuousLinearMap.adjoint A) ^ 2 * ‖x‖ ^ 2 := by rw [← hsNorm_sq]
      _ = (hsNorm b A * ‖x‖) ^ 2 := by rw [hAadj.2, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hsNorm_nonneg b A) (norm_nonneg x))).mp hsq

theorem isHS_rankOne (x y : H) :
    IsHS b (InnerProductSpace.rankOne ℂ x y) ∧
      hsNorm b (InnerProductSpace.rankOne ℂ x y) = ‖x‖ * ‖y‖ := by
  have heq : (fun i => ‖InnerProductSpace.rankOne ℂ x y (b i)‖ ^ 2) =
      fun i => ‖⟪b i, y⟫_ℂ‖ ^ 2 * ‖x‖ ^ 2 := by
    ext i
    rw [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, norm_inner_symm]
  have hHS : IsHS b (InnerProductSpace.rankOne ℂ x y) := by
    unfold IsHS; rw [heq]; exact (parseval_summable b y).mul_right _
  refine ⟨hHS, ?_⟩
  unfold hsNorm
  rw [heq, tsum_mul_right, parseval_tsum b y, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x), mul_comm]

/-- A diagonal operator with square-summable eigenvalues is Hilbert–Schmidt. -/
theorem isHS_of_diag {A : H →L[ℂ] H} (μ : ι → ℂ) (hA : ∀ i, A (b i) = μ i • b i)
    (hμ : Summable fun i => ‖μ i‖ ^ 2) : IsHS b A := by
  unfold IsHS
  refine hμ.congr fun i => ?_
  rw [hA i, norm_smul, b.orthonormal.1 i, mul_one]

/-! ## M2. The trace of products, cyclicity, finite rank -/

private lemma summable_norm_btr_mul {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    Summable (fun i => ‖⟪b i, (A * B) (b i)⟫_ℂ‖) ∧
      ∑' i, ‖⟪b i, (A * B) (b i)⟫_ℂ‖ ≤ hsNorm b A * hsNorm b B := by
  have hAadj := IsHS.adjoint b hA
  obtain ⟨hcs_sum, hcs_le⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun i => norm_nonneg (ContinuousLinearMap.adjoint A (b i)))
    (fun i => norm_nonneg (B (b i))) hAadj.1 hB
  have hpt : ∀ i, ‖⟪b i, (A * B) (b i)⟫_ℂ‖ ≤
      ‖ContinuousLinearMap.adjoint A (b i)‖ * ‖B (b i)‖ := by
    intro i
    change ‖⟪b i, A (B (b i))⟫_ℂ‖ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact norm_inner_le_norm _ _
  have hsum : Summable fun i => ‖⟪b i, (A * B) (b i)⟫_ℂ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hcs_sum
  refine ⟨hsum, ?_⟩
  calc ∑' i, ‖⟪b i, (A * B) (b i)⟫_ℂ‖ ≤
      ∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ * ‖B (b i)‖ := hsum.tsum_le_tsum hpt hcs_sum
    _ ≤ hsNorm b (ContinuousLinearMap.adjoint A) * hsNorm b B := hcs_le
    _ = hsNorm b A * hsNorm b B := by rw [hAadj.2]

theorem summable_btr_mul {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    Summable fun i => ⟪b i, (A * B) (b i)⟫_ℂ :=
  (summable_norm_btr_mul b hA hB).1.of_norm

theorem norm_btr_mul_le {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    ‖btr b (A * B)‖ ≤ hsNorm b A * hsNorm b B := by
  obtain ⟨hsum, hle⟩ := summable_norm_btr_mul b hA hB
  exact (norm_tsum_le_tsum_norm hsum).trans hle

/-- **Cyclicity** for two Hilbert–Schmidt factors. -/
theorem btr_mul_comm {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    btr b (A * B) = btr b (B * A) := by
  have hAs : Summable fun i => ‖A (b i)‖ ^ 2 := hA
  have hBs : Summable fun i => ‖B (b i)‖ ^ 2 := hB
  set F : ι → ι → ℂ := fun i j => ⟪b i, A (b j)⟫_ℂ * ⟪b j, B (b i)⟫_ℂ with hFdef
  have hAprod : Summable fun p : ι × ι => ‖⟪b p.1, A (b p.2)⟫_ℂ‖ ^ 2 := by
    have hsw : Summable fun p : ι × ι => ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2 := by
      rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
      refine ⟨fun i => parseval_summable b (A (b i)), ?_⟩
      simpa [parseval_tsum] using hAs
    exact (Equiv.prodComm ι ι).summable_iff.mp hsw
  have hBprod : Summable fun p : ι × ι => ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2 := by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
    refine ⟨fun i => parseval_summable b (B (b i)), ?_⟩
    simpa [parseval_tsum] using hBs
  have hFsum : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hAprod.add hBprod).div_const 2)
    change ‖⟪b p.1, A (b p.2)⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ‖ ≤ _
    rw [norm_mul]
    set u := ‖⟪b p.1, A (b p.2)⟫_ℂ‖
    set v := ‖⟪b p.2, B (b p.1)⟫_ℂ‖
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    linarith [show (u - v) ^ 2 = u ^ 2 - 2 * (u * v) + v ^ 2 by ring]
  have hL : btr b (A * B) = ∑' i, ∑' j, F i j := by
    unfold btr
    refine tsum_congr fun i => ?_
    change ⟪b i, A (B (b i))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← b.tsum_inner_mul_inner (ContinuousLinearMap.adjoint A (b i)) (B (b i))]
    refine tsum_congr fun j => ?_
    rw [hFdef, ContinuousLinearMap.adjoint_inner_left]
  have hR : btr b (B * A) = ∑' j, ∑' i, F i j := by
    unfold btr
    refine tsum_congr fun j => ?_
    change ⟪b j, B (A (b j))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← b.tsum_inner_mul_inner (ContinuousLinearMap.adjoint B (b j)) (A (b j))]
    refine tsum_congr fun i => ?_
    rw [hFdef, ContinuousLinearMap.adjoint_inner_left, mul_comm]
  rw [hL, hR]
  exact hFsum.tsum_comm.symm

theorem isTC_mul {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) : IsTC b (A * B) :=
  ⟨1, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, by simp⟩

theorem isTC_zero : IsTC b (0 : H →L[ℂ] H) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp⟩

theorem IsTC.add {S T : H →L[ℂ] H} (hS : IsTC b S) (hT : IsTC b T) : IsTC b (S + T) := by
  obtain ⟨m, A₁, B₁, hA₁, hB₁, rfl⟩ := hS
  obtain ⟨n, A₂, B₂, hA₂, hB₂, rfl⟩ := hT
  refine ⟨m + n, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_, ?_⟩
  · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hA₁ i
    · simpa using hA₂ j
  · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hB₁ i
    · simpa using hB₂ j
  · rw [Fin.sum_univ_add]
    simp

theorem IsTC.smul (k : ℂ) {T : H →L[ℂ] H} (hT : IsTC b T) : IsTC b (k • T) := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  refine ⟨n, fun j => k • A j, B, fun j => (IsHS.smul b k (hA j)).1, hB, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => smul_mul_assoc k (A j) (B j)

theorem IsTC.sub {S T : H →L[ℂ] H} (hS : IsTC b S) (hT : IsTC b T) : IsTC b (S - T) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ T]
  exact IsTC.add b hS (IsTC.smul b (-1) hT)

theorem IsTC.mul_left (X : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTC b T) : IsTC b (X * T) := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  refine ⟨n, fun j => X * A j, B, fun j => (IsHS.mul_left b X (hA j)).1, hB, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => (mul_assoc X (A j) (B j)).symm

theorem IsTC.mul_right {T : H →L[ℂ] H} (hT : IsTC b T) (X : H →L[ℂ] H) : IsTC b (T * X) := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  refine ⟨n, A, fun j => B j * X, hA, fun j => (IsHS.mul_right b (hB j) X).1, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mul_assoc (A j) (B j) X

theorem isTC_rankOne (x y : H) : IsTC b (InnerProductSpace.rankOne ℂ x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [InnerProductSpace.rankOne_eq_zero.mpr (Or.inl rfl)]
    exact isTC_zero b
  · set e : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hedef
    have hee : ⟪e, e⟫_ℂ = 1 := by
      rw [hedef, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hx0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      simp only [conj_ofReal, Complex.coe_algebraMap]
      push_cast
      field_simp
    have hfac : InnerProductSpace.rankOne ℂ x y =
        InnerProductSpace.rankOne ℂ x e * InnerProductSpace.rankOne ℂ e y := by
      change _ = InnerProductSpace.rankOne ℂ x e ∘L InnerProductSpace.rankOne ℂ e y
      rw [InnerProductSpace.rankOne_comp_rankOne, hee, one_smul]
    rw [hfac]
    exact isTC_mul b (isHS_rankOne b x e).1 (isHS_rankOne b e y).1

theorem IsTC.summable {T : H →L[ℂ] H} (hT : IsTC b T) :
    Summable fun i => ⟪b i, T (b i)⟫_ℂ := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  have heq : (fun i => ⟪b i, (∑ k : Fin n, A k * B k) (b i)⟫_ℂ) =
      fun i => ∑ k : Fin n, ⟪b i, (A k * B k) (b i)⟫_ℂ := by
    ext i
    rw [_root_.sum_apply, inner_sum]
  rw [heq]
  exact summable_sum fun k _ => summable_btr_mul b (hA k) (hB k)

theorem btr_add {S T : H →L[ℂ] H} (hS : IsTC b S) (hT : IsTC b T) :
    btr b (S + T) = btr b S + btr b T := by
  unfold btr
  have heq : (fun i => ⟪b i, (S + T) (b i)⟫_ℂ) = fun i => ⟪b i, S (b i)⟫_ℂ + ⟪b i, T (b i)⟫_ℂ := by
    ext i; rw [_root_.add_apply, inner_add_right]
  rw [heq]
  exact (IsTC.summable b hS).tsum_add (IsTC.summable b hT)

theorem btr_sub {S T : H →L[ℂ] H} (hS : IsTC b S) (hT : IsTC b T) :
    btr b (S - T) = btr b S - btr b T := by
  unfold btr
  have heq : (fun i => ⟪b i, (S - T) (b i)⟫_ℂ) = fun i => ⟪b i, S (b i)⟫_ℂ - ⟪b i, T (b i)⟫_ℂ := by
    ext i; rw [_root_.sub_apply, inner_sub_right]
  rw [heq]
  exact (IsTC.summable b hS).tsum_sub (IsTC.summable b hT)

theorem btr_smul (k : ℂ) (T : H →L[ℂ] H) : btr b (k • T) = k * btr b T := by
  unfold btr
  have heq : (fun i => ⟪b i, (k • T) (b i)⟫_ℂ) = fun i => k * ⟪b i, T (b i)⟫_ℂ := by
    ext i; rw [_root_.smul_apply, inner_smul_right]
  rw [heq, tsum_mul_left]

private lemma btr_zero : btr b (0 : H →L[ℂ] H) = 0 := by
  simp [btr]

private lemma isTC_finset_sum {α : Type*} (s : Finset α) (f : α → H →L[ℂ] H)
    (hf : ∀ a ∈ s, IsTC b (f a)) : IsTC b (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTC_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsTC.add b (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma btr_finset_sum {α : Type*} (s : Finset α) (f : α → H →L[ℂ] H)
    (hf : ∀ a ∈ s, IsTC b (f a)) : btr b (∑ a ∈ s, f a) = ∑ a ∈ s, btr b (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [btr_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      btr_add b (hf a (Finset.mem_insert_self a s))
        (isTC_finset_sum b s f fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

/-- **Cyclicity** with a bounded factor. -/
theorem btr_mul_comm_of_isTC {T : H →L[ℂ] H} (hT : IsTC b T) (X : H →L[ℂ] H) :
    btr b (X * T) = btr b (T * X) := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hT
  rw [Finset.mul_sum, Finset.sum_mul,
    btr_finset_sum b Finset.univ (fun k => X * (A k * B k)) (fun k _ => by
      rw [← mul_assoc]; exact isTC_mul b (IsHS.mul_left b X (hA k)).1 (hB k)),
    btr_finset_sum b Finset.univ (fun k => A k * B k * X) (fun k _ => by
      rw [mul_assoc]; exact isTC_mul b (hA k) (IsHS.mul_right b (hB k) X).1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, btr_mul_comm b (IsHS.mul_left b X (hA k)).1 (hB k), ← mul_assoc,
    btr_mul_comm b (IsHS.mul_right b (hB k) X).1 (hA k), mul_assoc]

theorem btr_rankOne (x y : H) : btr b (InnerProductSpace.rankOne ℂ x y) = ⟪y, x⟫_ℂ := by
  unfold btr
  have heq : (fun i => ⟪b i, InnerProductSpace.rankOne ℂ x y (b i)⟫_ℂ) =
      fun i => ⟪y, b i⟫_ℂ * ⟪b i, x⟫_ℂ := by
    ext i
    rw [InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [heq]
  exact b.tsum_inner_mul_inner y x

/-- **A finite-rank idempotent is trace class with trace equal to its rank.** -/
theorem btr_idem {P : H →L[ℂ] H} (hPP : P * P = P)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : H →ₗ[ℂ] H))) :
    IsTC b P ∧ btr b P = (Module.finrank ℂ (LinearMap.range (P : H →ₗ[ℂ] H)) : ℂ) := by
  set R : Submodule ℂ H := LinearMap.range (P : H →ₗ[ℂ] H) with hRdef
  have : FiniteDimensional ℂ R := hfin
  set k : ℕ := Module.finrank ℂ R
  set v : Module.Basis (Fin k) ℂ R := Module.finBasis ℂ R
  set PR : H →L[ℂ] R := P.codRestrict R fun x => ⟨x, rfl⟩
  set φ : Fin k → H →L[ℂ] ℂ := fun j => (v.coord j).toContinuousLinearMap.comp PR
  set f : Fin k → H := fun j => (InnerProductSpace.toDual ℂ H).symm (φ j)
  set w : Fin k → H := fun j => (v j : H)
  have hf_apply : ∀ j x, ⟪f j, x⟫_ℂ = v.repr ⟨P x, ⟨x, rfl⟩⟩ j := fun j x => by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hP_eq : P = ∑ j : Fin k, InnerProductSpace.rankOne ℂ (w j) (f j) := by
    ext x
    rw [_root_.sum_apply]
    have hsum := congrArg Subtype.val (v.sum_repr ⟨P x, ⟨x, rfl⟩⟩)
    rw [Submodule.coe_sum] at hsum
    dsimp only at hsum
    change P x = _
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [InnerProductSpace.rankOne_apply, hf_apply]
    rfl
  have hTC : IsTC b P := by
    rw [hP_eq]
    exact isTC_finset_sum b Finset.univ _ fun j _ => isTC_rankOne b (w j) (f j)
  refine ⟨hTC, ?_⟩
  rw [hP_eq, btr_finset_sum b Finset.univ _ fun j _ => isTC_rankOne b (w j) (f j)]
  have hterm : ∀ j : Fin k, btr b (InnerProductSpace.rankOne ℂ (w j) (f j)) = 1 := by
    intro j
    rw [btr_rankOne, hf_apply]
    have hfix : (⟨P (w j), ⟨w j, rfl⟩⟩ : R) = v j := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (v j).2
      change P (v j : H) = (v j : H)
      rw [← hy]
      exact congrArg (fun T : H →L[ℂ] H => T y) hPP
    rw [hfix, v.repr_self, Finsupp.single_eq_same]
  simp [hterm]

/-! ## M3. Continuity classes and contour integrals -/

theorem HSContinuousOn.continuousOn {A : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (h : HSContinuousOn b A s) : ContinuousOn A s := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.2 z hz)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact IsHS.norm_le b (IsHS.sub b (h.1 w hw) (h.1 z hz))

private lemma abs_hsNorm_sub_le {A B : H →L[ℂ] H} (hA : IsHS b A) (hB : IsHS b B) :
    |hsNorm b A - hsNorm b B| ≤ hsNorm b (A - B) := by
  rw [abs_le]
  have h1 : hsNorm b A ≤ hsNorm b (A - B) + hsNorm b B := by
    have := (IsHS.add b (IsHS.sub b hA hB) hB).2
    rwa [sub_add_cancel] at this
  have h2 : hsNorm b B ≤ hsNorm b (B - A) + hsNorm b A := by
    have := (IsHS.add b (IsHS.sub b hB hA) hA).2
    rwa [sub_add_cancel] at this
  rw [hsNorm_sub_comm] at h2
  constructor <;> linarith

private lemma HSContinuousOn.continuousOn_hsNorm {A : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (h : HSContinuousOn b A s) : ContinuousOn (fun z => hsNorm b (A z)) s := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.2 z hz)
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.norm_eq_abs]
  exact abs_hsNorm_sub_le b (h.1 w hw) (h.1 z hz)

theorem HSContinuousOn.mul_left {X A : ℂ → H →L[ℂ] H} {s : Set ℂ} (hX : ContinuousOn X s)
    (hA : HSContinuousOn b A s) : HSContinuousOn b (fun z => X z * A z) s := by
  refine ⟨fun z hz => (IsHS.mul_left b (X z) (hA.1 z hz)).1, fun z hz => ?_⟩
  have h1 : Tendsto (fun w => ‖X w‖ * hsNorm b (A w - A z) + ‖X w - X z‖ * hsNorm b (A z))
      (𝓝[s] z) (𝓝 (‖X z‖ * 0 + 0 * hsNorm b (A z))) := by
    refine (Tendsto.mul (hX z hz).norm (hA.2 z hz)).add ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hX z hz)).mul tendsto_const_nhds
  simp only [mul_zero, zero_mul, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsplit : X w * A w - X z * A z = X w * (A w - A z) + (X w - X z) * A z := by
    rw [mul_sub, sub_mul]; abel
  rw [hsplit]
  have hL := IsHS.mul_left b (X w) (IsHS.sub b (hA.1 w hw) (hA.1 z hz))
  have hR := IsHS.mul_left b (X w - X z) (hA.1 z hz)
  exact (IsHS.add b hL.1 hR.1).2.trans (add_le_add hL.2 hR.2)

theorem HSContinuousOn.mul_right {A X : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hA : HSContinuousOn b A s) (hX : ContinuousOn X s) :
    HSContinuousOn b (fun z => A z * X z) s := by
  refine ⟨fun z hz => (IsHS.mul_right b (hA.1 z hz) (X z)).1, fun z hz => ?_⟩
  have h1 : Tendsto (fun w => hsNorm b (A w - A z) * ‖X w‖ + hsNorm b (A z) * ‖X w - X z‖)
      (𝓝[s] z) (𝓝 (0 * ‖X z‖ + hsNorm b (A z) * 0)) := by
    refine ((hA.2 z hz).mul (hX z hz).norm).add ?_
    exact tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp (hX z hz))
  simp only [mul_zero, zero_mul, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsplit : A w * X w - A z * X z = (A w - A z) * X w + A z * (X w - X z) := by
    rw [sub_mul, mul_sub]; abel
  rw [hsplit]
  have hL := IsHS.mul_right b (IsHS.sub b (hA.1 w hw) (hA.1 z hz)) (X w)
  have hR := IsHS.mul_right b (hA.1 z hz) (X w - X z)
  exact (IsHS.add b hL.1 hR.1).2.trans (add_le_add hL.2 hR.2)

theorem HSContinuousOn.add {A B : ℂ → H →L[ℂ] H} {s : Set ℂ} (hA : HSContinuousOn b A s)
    (hB : HSContinuousOn b B s) : HSContinuousOn b (fun z => A z + B z) s := by
  refine ⟨fun z hz => (IsHS.add b (hA.1 z hz) (hB.1 z hz)).1, fun z hz => ?_⟩
  have h1 : Tendsto (fun w => hsNorm b (A w - A z) + hsNorm b (B w - B z))
      (𝓝[s] z) (𝓝 (0 + 0)) := (hA.2 z hz).add (hB.2 z hz)
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsplit : A w + B w - (A z + B z) = (A w - A z) + (B w - B z) := by abel
  rw [hsplit]
  exact (IsHS.add b (IsHS.sub b (hA.1 w hw) (hA.1 z hz)) (IsHS.sub b (hB.1 w hw) (hB.1 z hz))).2

theorem HSContinuousOn.smul {k : ℂ → ℂ} {A : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hk : ContinuousOn k s) (hA : HSContinuousOn b A s) :
    HSContinuousOn b (fun z => k z • A z) s := by
  refine ⟨fun z hz => (IsHS.smul b (k z) (hA.1 z hz)).1, fun z hz => ?_⟩
  have h1 : Tendsto (fun w => ‖k w‖ * hsNorm b (A w - A z) + ‖k w - k z‖ * hsNorm b (A z))
      (𝓝[s] z) (𝓝 (‖k z‖ * 0 + 0 * hsNorm b (A z))) := by
    refine (Tendsto.mul (hk z hz).norm (hA.2 z hz)).add ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hk z hz)).mul tendsto_const_nhds
  simp only [mul_zero, zero_mul, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsplit : k w • A w - k z • A z = k w • (A w - A z) + (k w - k z) • A z := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hL := IsHS.smul b (k w) (IsHS.sub b (hA.1 w hw) (hA.1 z hz))
  have hR := IsHS.smul b (k w - k z) (hA.1 z hz)
  calc hsNorm b (k w • (A w - A z) + (k w - k z) • A z) ≤
      hsNorm b (k w • (A w - A z)) + hsNorm b ((k w - k z) • A z) := (IsHS.add b hL.1 hR.1).2
    _ = ‖k w‖ * hsNorm b (A w - A z) + ‖k w - k z‖ * hsNorm b (A z) := by rw [hL.2, hR.2]

theorem HSContinuousOn.mono {A : ℂ → H →L[ℂ] H} {s t : Set ℂ} (hA : HSContinuousOn b A s)
    (hts : t ⊆ s) : HSContinuousOn b A t :=
  ⟨fun z hz => hA.1 z (hts hz),
    fun z hz => (hA.2 z (hts hz)).mono_left (nhdsWithin_mono z hts)⟩

private lemma HSContinuousOn.congr {A B : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hA : HSContinuousOn b A s) (heq : ∀ z ∈ s, A z = B z) : HSContinuousOn b B s := by
  refine ⟨fun z hz => heq z hz ▸ hA.1 z hz, fun z hz => ?_⟩
  refine (hA.2 z hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [heq w hw, heq z hz]

private lemma hsContinuousOn_const {A₀ : H →L[ℂ] H} (h₀ : IsHS b A₀) (s : Set ℂ) :
    HSContinuousOn b (fun _ => A₀) s := by
  refine ⟨fun _ _ => h₀, fun _ _ => ?_⟩
  have : (fun _ : ℂ => hsNorm b (A₀ - A₀)) = fun _ => 0 := by
    ext _; simp [hsNorm]
  rw [this]
  exact tendsto_const_nhds

/-- A fixed Hilbert–Schmidt operator times a norm-continuous family. -/
theorem hsContinuousOn_const_mul {A₀ : H →L[ℂ] H} (h₀ : IsHS b A₀) {X : ℂ → H →L[ℂ] H}
    {s : Set ℂ} (hX : ContinuousOn X s) : HSContinuousOn b (fun z => A₀ * X z) s :=
  HSContinuousOn.mul_right b (hsContinuousOn_const b h₀ s) hX

/-- **A resolvent family that is Hilbert–Schmidt at one point is Hilbert–Schmidt-continuous**
wherever it is norm-continuous. -/
theorem hsContinuousOn_resolvent {E : Submodule ℂ H} {T : E →ₗ[ℂ] H} {U : Set ℂ}
    {R : ℂ → H →L[ℂ] H} (hR : IsResolventOn T U R) {z₀ : ℂ} (h0 : z₀ ∈ U) (hHS : IsHS b (R z₀))
    {s : Set ℂ} (hsU : s ⊆ U) (hRc : ContinuousOn R s) : HSContinuousOn b R s := by
  have h1 := HSContinuousOn.add b (hsContinuousOn_const b hHS s)
    (HSContinuousOn.smul b ((continuousOn_const (c := z₀)).sub continuousOn_id)
      (hsContinuousOn_const_mul b hHS hRc))
  exact HSContinuousOn.congr b h1 fun z hz => (hR.factor h0 (hsU hz)).symm

theorem TCContinuousOn.of_mul {A B : ℂ → H →L[ℂ] H} {s : Set ℂ} (hA : HSContinuousOn b A s)
    (hB : HSContinuousOn b B s) : TCContinuousOn b (fun z => A z * B z) s :=
  ⟨1, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, fun _ _ => by simp⟩

theorem TCContinuousOn.add {S T : ℂ → H →L[ℂ] H} {s : Set ℂ} (hS : TCContinuousOn b S s)
    (hT : TCContinuousOn b T s) : TCContinuousOn b (fun z => S z + T z) s := by
  obtain ⟨m, A₁, B₁, hA₁, hB₁, hS_eq⟩ := hS
  obtain ⟨n, A₂, B₂, hA₂, hB₂, hT_eq⟩ := hT
  refine ⟨m + n, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_, ?_⟩
  · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hA₁ i
    · simpa using hA₂ j
  · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hB₁ i
    · simpa using hB₂ j
  · intro z hz
    dsimp only
    rw [hS_eq z hz, hT_eq z hz, Fin.sum_univ_add]
    simp

theorem TCContinuousOn.smul {k : ℂ → ℂ} {T : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hk : ContinuousOn k s) (hT : TCContinuousOn b T s) :
    TCContinuousOn b (fun z => k z • T z) s := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  refine ⟨n, fun j z => k z • A j z, B, fun j => HSContinuousOn.smul b hk (hA j), hB, fun z hz => ?_⟩
  dsimp only
  rw [hT_eq z hz, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc]

theorem TCContinuousOn.mul_left {X T : ℂ → H →L[ℂ] H} {s : Set ℂ} (hX : ContinuousOn X s)
    (hT : TCContinuousOn b T s) : TCContinuousOn b (fun z => X z * T z) s := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  refine ⟨n, fun j z => X z * A j z, B, fun j => HSContinuousOn.mul_left b hX (hA j), hB,
    fun z hz => ?_⟩
  dsimp only
  rw [hT_eq z hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

theorem TCContinuousOn.mul_right {T X : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hT : TCContinuousOn b T s) (hX : ContinuousOn X s) :
    TCContinuousOn b (fun z => T z * X z) s := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  refine ⟨n, A, fun j z => B j z * X z, hA, fun j => HSContinuousOn.mul_right b (hB j) hX,
    fun z hz => ?_⟩
  dsimp only
  rw [hT_eq z hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

theorem TCContinuousOn.mono {T : ℂ → H →L[ℂ] H} {s t : Set ℂ} (hT : TCContinuousOn b T s)
    (hts : t ⊆ s) : TCContinuousOn b T t := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  exact ⟨n, A, B, fun k => HSContinuousOn.mono b (hA k) hts,
    fun k => HSContinuousOn.mono b (hB k) hts, fun z hz => hT_eq z (hts hz)⟩

theorem tcContinuousOn_rankOne {x y : ℂ → H} {s : Set ℂ} (hx : ContinuousOn x s)
    (hy : ContinuousOn y s) :
    TCContinuousOn b (fun z => InnerProductSpace.rankOne ℂ (x z) (y z)) s := by
  by_cases htriv : ∀ u : H, u = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun z _ => ?_⟩
    simp [htriv (x z)]
  · push Not at htriv
    obtain ⟨u, hu⟩ := htriv
    set e : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hedef
    have he_norm : ‖e‖ = 1 := by
      rw [hedef, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have hee : ⟪e, e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he_norm]; simp
    have hA : HSContinuousOn b (fun z => InnerProductSpace.rankOne ℂ (x z) e) s := by
      refine ⟨fun z _ => (isHS_rankOne b (x z) e).1, fun z hz => ?_⟩
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hx z hz)
      refine h0.congr fun w => ?_
      have hsub : InnerProductSpace.rankOne ℂ (x w) e - InnerProductSpace.rankOne ℂ (x z) e =
          InnerProductSpace.rankOne ℂ (x w - x z) e := by
        ext v; simp
      rw [hsub, (isHS_rankOne b _ e).2, he_norm, mul_one]
    have hB : HSContinuousOn b (fun z => InnerProductSpace.rankOne ℂ e (y z)) s := by
      refine ⟨fun z _ => (isHS_rankOne b e (y z)).1, fun z hz => ?_⟩
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hy z hz)
      refine h0.congr fun w => ?_
      have hsub : InnerProductSpace.rankOne ℂ e (y w) - InnerProductSpace.rankOne ℂ e (y z) =
          InnerProductSpace.rankOne ℂ e (y w - y z) := by
        ext v; simp
      rw [hsub, (isHS_rankOne b e _).2, he_norm, one_mul]
    refine ⟨1, fun _ z => InnerProductSpace.rankOne ℂ (x z) e,
      fun _ z => InnerProductSpace.rankOne ℂ e (y z), fun _ => hA, fun _ => hB, fun z _ => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change _ = InnerProductSpace.rankOne ℂ (x z) e ∘L InnerProductSpace.rankOne ℂ e (y z)
    rw [InnerProductSpace.rankOne_comp_rankOne, hee, one_smul]

theorem TCContinuousOn.isTC {T : ℂ → H →L[ℂ] H} {s : Set ℂ} (hT : TCContinuousOn b T s)
    {z : ℂ} (hz : z ∈ s) : IsTC b (T z) := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  exact ⟨n, fun k => A k z, fun k => B k z, fun k => (hA k).1 z hz, fun k => (hB k).1 z hz,
    hT_eq z hz⟩

private lemma continuousOn_btr_mul {A B : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hA : HSContinuousOn b A s) (hB : HSContinuousOn b B s) :
    ContinuousOn (fun z => btr b (A z * B z)) s := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun w => hsNorm b (A w - A z) * hsNorm b (B w) +
      hsNorm b (A z) * hsNorm b (B w - B z)) (𝓝[s] z)
      (𝓝 (0 * hsNorm b (B z) + hsNorm b (A z) * 0)) :=
    ((hA.2 z hz).mul (HSContinuousOn.continuousOn_hsNorm b hB z hz)).add
      (tendsto_const_nhds.mul (hB.2 z hz))
  simp only [zero_mul, mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsub : btr b (A w * B w) - btr b (A z * B z) =
      btr b ((A w - A z) * B w) + btr b (A z * (B w - B z)) := by
    have hsplit : A w * B w - A z * B z = (A w - A z) * B w + A z * (B w - B z) := by
      rw [sub_mul, mul_sub]; abel
    rw [← btr_sub b (isTC_mul b (hA.1 w hw) (hB.1 w hw)) (isTC_mul b (hA.1 z hz) (hB.1 z hz)),
      hsplit, btr_add b (isTC_mul b (IsHS.sub b (hA.1 w hw) (hA.1 z hz)) (hB.1 w hw))
        (isTC_mul b (hA.1 z hz) (IsHS.sub b (hB.1 w hw) (hB.1 z hz)))]
  rw [hsub]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_btr_mul_le b (IsHS.sub b (hA.1 w hw) (hA.1 z hz)) (hB.1 w hw))
    (norm_btr_mul_le b (hA.1 z hz) (IsHS.sub b (hB.1 w hw) (hB.1 z hz))))

theorem TCContinuousOn.continuousOn_btr {T : ℂ → H →L[ℂ] H} {s : Set ℂ}
    (hT : TCContinuousOn b T s) : ContinuousOn (fun z => btr b (T z)) s := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  have hc : ContinuousOn (fun z => ∑ k : Fin n, btr b (A k z * B k z)) s :=
    continuousOn_finsetSum Finset.univ fun k _ => continuousOn_btr_mul b (hA k) (hB k)
  refine hc.congr fun z hz => ?_
  rw [hT_eq z hz, btr_finset_sum b Finset.univ _ fun k _ =>
    isTC_mul b ((hA k).1 z hz) ((hB k).1 z hz)]

/-- Helper: trace commutes with interval integrals `∫ t in a..b₀, φ t • (A t * B t)` when
`A, B : ℝ → H →L[ℂ] H` are HS-continuous and `φ : ℝ → ℂ` is continuous on `[a, b₀]`.
Works for arbitrary (not necessarily countable) Hilbert basis index `ι`. -/
private lemma btr_intervalIntegral_mul {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Icc a₀ b₀))
    {A B : ℝ → H →L[ℂ] H}
    (hA_hs : ∀ t ∈ Icc a₀ b₀, IsHS b (A t))
    (hB_hs : ∀ t ∈ Icc a₀ b₀, IsHS b (B t))
    (hA_cont : ContinuousOn A (Icc a₀ b₀))
    (hB_cont : ContinuousOn B (Icc a₀ b₀))
    (hAn_cont : ContinuousOn (fun t => hsNorm b (A t)) (Icc a₀ b₀))
    (hBn_cont : ContinuousOn (fun t => hsNorm b (B t)) (Icc a₀ b₀)) :
    Summable (fun i => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ) ∧
      btr b (∫ t in a₀..b₀, φ t • (A t * B t)) =
        ∫ t in a₀..b₀, φ t * btr b (A t * B t) := by
  have hint : IntervalIntegrable (fun t => φ t • (A t * B t)) volume a₀ b₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hφ.smul (hA_cont.mul hB_cont)
  -- Continuous linear evaluation commutes with the interval integral
  have heval : ∀ i, ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ =
      ∫ t in a₀..b₀, ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ := by
    intro i
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b i))
    exact (L.intervalIntegral_comp_comm hint).symm
  -- Find a countable subset `S ⊆ ι` outside which `B t (b i) = 0` for all `t ∈ Icc a₀ b₀`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc a₀ b₀)
  set S : Set ι := ⋃ x ∈ D, Function.support (fun i => ‖B x.1 (b i)‖ ^ 2) with hSdef
  have hSc : S.Countable := hDc.biUnion fun x _ => (hB_hs x.1 x.2).countable_support
  have : Countable S := hSc.to_subtype
  have hzero_out : ∀ i ∉ S, ∀ t ∈ Icc a₀ b₀, B t (b i) = 0 := by
    intro i hi t ht
    have hcont : Continuous (fun x : Icc a₀ b₀ => B x.1 (b i)) :=
      ((ContinuousLinearMap.apply ℂ H (b i)).continuous.comp_continuousOn hB_cont).domRestrict
    have hvan : ∀ x ∈ D, B x.1 (b i) = 0 := by
      intro x hx
      by_contra hne
      apply hi
      rw [hSdef, mem_iUnion₂]
      refine ⟨x, hx, ?_⟩
      simp [Function.mem_support, hne]
    have heq : (fun x : Icc a₀ b₀ => B x.1 (b i)) = fun _ => (0 : H) :=
      Continuous.ext_on hDd hcont continuous_const (fun x hx => hvan x hx)
    exact congrFun heq ⟨t, ht⟩
  have hFzero_out : ∀ i ∉ S, ∀ t ∈ Icc a₀ b₀, ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ = 0 := by
    intro i hi t ht
    change ⟪b i, φ t • A t (B t (b i))⟫_ℂ = 0
    rw [hzero_out i hi t ht, map_zero, smul_zero, inner_zero_right]
  -- Bound the continuous function `t ↦ ‖φ t‖ * hsNorm b (A t) * hsNorm b (B t)` on compact `Icc a₀ b₀`
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hφ.norm.mul hAn_cont).mul hBn_cont)
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ t ∈ Icc a₀ b₀, ‖φ t‖ * hsNorm b (A t) * hsNorm b (B t) ≤ M := by
    intro t ht
    have h1 := hM₀ t ht
    dsimp only [Pi.mul_apply] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (hsNorm_nonneg b _))
      (hsNorm_nonneg b _))] at h1
    exact h1.trans (le_max_left _ _)
  -- Define the restricted family on `S`
  set F : S → ℝ → ℂ := fun i t => ⟪b i.1, (φ t • (A t * B t)) (b i.1)⟫_ℂ with hFdef
  set μ : Measure ℝ := volume.restrict (Ioc a₀ b₀) with hμdef
  have hFaem : ∀ i : S, AEStronglyMeasurable (F i) μ := by
    intro i
    have hc : ContinuousOn (F i) (Icc a₀ b₀) := by
      let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (b i.1)).comp (ContinuousLinearMap.apply ℂ H (b i.1))
      exact L.continuous.comp_continuousOn (hφ.smul (hA_cont.mul hB_cont))
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  -- Tonelli bound: `∑' i : S, ∫⁻ t, ‖F i t‖ₑ ∂μ < ⊤`
  have htonelli : (∑' i : S, ∫⁻ t, ‖F i t‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun i => (hFaem i).eNorm]
    have hpt : ∀ t ∈ Ioc a₀ b₀, (∑' i : S, ‖F i t‖ₑ) ≤ ENNReal.ofReal M := by
      intro t ht
      have ht' : t ∈ Icc a₀ b₀ := Ioc_subset_Icc_self ht
      obtain ⟨hns, hnle⟩ := summable_norm_btr_mul b (hA_hs t ht') (hB_hs t ht')
      have hterm : ∀ i : S, ‖F i t‖ₑ = ENNReal.ofReal (‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖) := by
        intro i
        dsimp only [F]
        rw [_root_.smul_apply, inner_smul_right, eNorm_mul,
          ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      have hsumS : Summable fun i : S => ‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖ :=
        (hns.mul_left ‖φ t‖).subtype (· ∈ S)
      calc ∑' i : S, ‖F i t‖ₑ = ∑' i : S, ENNReal.ofReal (‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖) := by
            congr 1; ext i; exact hterm i
        _ = ENNReal.ofReal (∑' i : S, ‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumS).symm
        _ ≤ ENNReal.ofReal M := by
            apply ENNReal.ofReal_le_ofReal
            have hle_all : ∑' i : S, ‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖ ≤
                ∑' i : ι, ‖φ t‖ * ‖⟪b i, (A t * B t) (b i)⟫_ℂ‖ := by
              have hsub_eq : (∑' i : S, ‖φ t‖ * ‖⟪b i.1, (A t * B t) (b i.1)⟫_ℂ‖) =
                  ∑' i : ι, S.indicator (fun i => ‖φ t‖ * ‖⟪b i, (A t * B t) (b i)⟫_ℂ‖) i :=
                _root_.tsum_subtype S (fun i => ‖φ t‖ * ‖⟪b i, (A t * B t) (b i)⟫_ℂ‖)
              rw [hsub_eq]
              refine ((hns.mul_left ‖φ t‖).indicator S).tsum_le_tsum (fun i => ?_)
                (hns.mul_left ‖φ t‖)
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi]; positivity
            calc _ ≤ ∑' i : ι, ‖φ t‖ * ‖⟪b i, (A t * B t) (b i)⟫_ℂ‖ := hle_all
              _ = ‖φ t‖ * ∑' i : ι, ‖⟪b i, (A t * B t) (b i)⟫_ℂ‖ := tsum_mul_left
              _ ≤ ‖φ t‖ * (hsNorm b (A t) * hsNorm b (B t)) :=
                  mul_le_mul_of_nonneg_left hnle (norm_nonneg _)
              _ = ‖φ t‖ * hsNorm b (A t) * hsNorm b (B t) := by ring
              _ ≤ M := hMbound t ht'
    have hlt : (∫⁻ t, ∑' i : S, ‖F i t‖ₑ ∂μ) ≤ ENNReal.ofReal M * μ univ := by
      calc ∫⁻ t, ∑' i : S, ‖F i t‖ₑ ∂μ ≤ ∫⁻ _t, ENNReal.ofReal M ∂μ := by
            refine lintegral_mono_ae ?_
            rw [hμdef, ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall hpt
        _ = ENNReal.ofReal M * μ univ := by rw [lintegral_const]
    refine ne_top_of_le_ne_top ?_ hlt
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [hμdef, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  -- Summability of `i ↦ ∫ t in a₀..b₀, ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ`
  have hsum_int_S : Summable fun i : S => ∫ t, F i t ∂μ := by
    apply Summable.of_norm
    have hle_enorm : (∑' i : S, ‖∫ t, F i t ∂μ‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top htonelli ?_
      exact tsum_le_tsum fun i => eNorm_integral_le_lintegral_eNorm (F i)
    have hs := ENNReal.summable_toReal hle_enorm
    exact hs.congr fun i => toReal_eNorm _
  have hsum_all : Summable fun i : ι => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ := by
    have hzero_int : ∀ i ∉ S, ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ = 0 := by
      intro i hi
      rw [heval i, intervalIntegral.integral_of_le hab]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        hFzero_out i hi t (Ioc_subset_Icc_self ht)
    let g : ι → ℂ := fun i => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ
    have hsub : Summable (fun i : S => g i.1) := by
      refine hsum_int_S.congr fun i => ?_
      dsimp only [g, F, μ]
      rw [heval i.1, intervalIntegral.integral_of_le hab]
    have heq_ind : S.indicator g = g := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, g, hzero_int i hi]
    have hind : Summable (S.indicator g) := (summable_subtype_iff_indicator (s := S) (f := g)).mp hsub
    rwa [heq_ind] at hind
  refine ⟨hsum_all, ?_⟩
  -- Swap `∑' i` and `∫` via `MeasureTheory.integral_tsum`
  have hswap := MeasureTheory.integral_tsum hFaem htonelli
  have hLHS : btr b (∫ t in a₀..b₀, φ t • (A t * B t)) = ∑' i : S, ∫ t, F i t ∂μ := by
    unfold btr
    have heq_ind : S.indicator (fun i : ι => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ) =
        fun i : ι => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [Set.indicator_of_notMem hi]
        rw [heval i, intervalIntegral.integral_of_le hab]
        exact (setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
          hFzero_out i hi t (Ioc_subset_Icc_self ht)).symm
    have hsub_eq : (∑' i : S, ⟪b i.1, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i.1)⟫_ℂ) =
        ∑' i : ι, S.indicator (fun i => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ) i :=
      _root_.tsum_subtype S (fun i => ⟪b i, (∫ t in a₀..b₀, φ t • (A t * B t)) (b i)⟫_ℂ)
    rw [← heq_ind, ← hsub_eq]
    congr 1; ext i
    rw [heval i.1, intervalIntegral.integral_of_le hab]
  have hRHS : ∫ t in a₀..b₀, φ t * btr b (A t * B t) = ∫ t, (∑' i : S, F i t) ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : t ∈ Icc a₀ b₀ := Ioc_subset_Icc_self ht
    have heq_ind : S.indicator (fun i : ι => ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ) =
        fun i : ι => ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [Set.indicator_of_notMem hi]
        exact (hFzero_out i hi t ht').symm
    have h1 : φ t * btr b (A t * B t) = ∑' i : ι, ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ := by
      rw [← btr_smul]; rfl
    have hsub_eq : (∑' i : S, ⟪b i.1, (φ t • (A t * B t)) (b i.1)⟫_ℂ) =
        ∑' i : ι, S.indicator (fun i => ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ) i :=
      _root_.tsum_subtype S (fun i => ⟪b i, (φ t • (A t * B t)) (b i)⟫_ℂ)
    rw [h1, ← heq_ind, ← hsub_eq]
  rw [hLHS, hRHS, hswap]

/-- **The trace commutes with circle integrals** of trace-class-continuous families. -/
theorem btr_circleIntegral {T : ℂ → H →L[ℂ] H} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hT : TCContinuousOn b T (sphere c r)) :
    Summable (fun i => ⟪b i, (∮ z in C(c, r), T z) (b i)⟫_ℂ) ∧
      btr b (∮ z in C(c, r), T z) = ∮ z in C(c, r), btr b (T z) := by
  obtain ⟨n, A, B, hA, hB, hT_eq⟩ := hT
  have hmap : ∀ θ : ℝ, circleMap c r θ ∈ sphere c r := fun θ => circleMap_mem_sphere c hr θ
  have hφ : ContinuousOn (fun θ : ℝ => deriv (circleMap c r) θ) (Icc 0 (2 * π)) := by
    have : (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * I := by
      ext θ; exact deriv_circleMap c r θ
    rw [this]
    exact ((continuous_circleMap 0 r).mul continuous_const).continuousOn
  have hpiece : ∀ k : Fin n,
      Summable (fun i => ⟪b i, (∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) (b i)⟫_ℂ) ∧
      btr b (∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) =
        ∫ θ in (0 : ℝ)..2 * π,
          deriv (circleMap c r) θ * btr b (A k (circleMap c r θ) * B k (circleMap c r θ)) := by
    intro k
    exact btr_intervalIntegral_mul b Real.two_pi_pos.le hφ
      (fun θ _ => (hA k).1 _ (hmap θ)) (fun θ _ => (hB k).1 _ (hmap θ))
      ((HSContinuousOn.continuousOn b (hA k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn
      ((HSContinuousOn.continuousOn b (hB k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn
      ((HSContinuousOn.continuousOn_hsNorm b (hA k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn
      ((HSContinuousOn.continuousOn_hsNorm b (hB k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn
  have hInt_eq : (∮ z in C(c, r), T z) = ∑ k : Fin n,
      ∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ)) := by
    unfold circleIntegral
    have hcongr : (fun θ : ℝ => deriv (circleMap c r) θ • T (circleMap c r θ)) =
        fun θ => ∑ k : Fin n,
          deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ)) := by
      ext θ
      rw [hT_eq _ (hmap θ), Finset.smul_sum]
    rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun k _ => ?_
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact hφ.smul
      (((HSContinuousOn.continuousOn b (hA k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn.mul
        ((HSContinuousOn.continuousOn b (hB k)).comp_continuous (continuous_circleMap c r) hmap).continuousOn)
  have hSum_all : Summable fun i => ⟪b i, (∮ z in C(c, r), T z) (b i)⟫_ℂ := by
    rw [hInt_eq]
    have heq : (fun i => ⟪b i, (∑ k : Fin n, ∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) (b i)⟫_ℂ) =
        fun i => ∑ k : Fin n, ⟪b i, (∫ θ in (0 : ℝ)..2 * π,
          deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) (b i)⟫_ℂ := by
      ext i; rw [_root_.sum_apply, inner_sum]
    rw [heq]
    exact summable_sum fun k _ => (hpiece k).1
  refine ⟨hSum_all, ?_⟩
  have hLHS : btr b (∮ z in C(c, r), T z) = ∑ k : Fin n,
      btr b (∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) := by
    rw [hInt_eq]
    unfold btr
    have heq : (fun i => ⟪b i, (∑ k : Fin n, ∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) (b i)⟫_ℂ) =
        fun i => ∑ k : Fin n, ⟪b i, (∫ θ in (0 : ℝ)..2 * π,
          deriv (circleMap c r) θ • (A k (circleMap c r θ) * B k (circleMap c r θ))) (b i)⟫_ℂ := by
      ext i; rw [_root_.sum_apply, inner_sum]
    rw [heq, Summable.tsum_finsetSum fun k _ => (hpiece k).1]
  have hRHS : (∮ z in C(c, r), btr b (T z)) = ∑ k : Fin n,
      ∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap c r) θ * btr b (A k (circleMap c r θ) * B k (circleMap c r θ)) := by
    unfold circleIntegral
    have hcongr : (fun θ : ℝ => deriv (circleMap c r) θ • btr b (T (circleMap c r θ))) =
        fun θ => ∑ k : Fin n,
          deriv (circleMap c r) θ * btr b (A k (circleMap c r θ) * B k (circleMap c r θ)) := by
      ext θ
      rw [smul_eq_mul, hT_eq _ (hmap θ),
        btr_finset_sum b Finset.univ _ fun k _ =>
          isTC_mul b ((hA k).1 _ (hmap θ)) ((hB k).1 _ (hmap θ)),
        Finset.mul_sum]
    rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun k _ => ?_
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact hφ.mul ((continuousOn_btr_mul b (hA k) (hB k)).comp_continuous
      (continuous_circleMap c r) hmap).continuousOn
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun k _ => (hpiece k).2

/-! ## M4. Block traces on `H × H` -/

/-- **A finite-rank idempotent on `H × H` has block trace equal to its rank**, with both
diagonal blocks trace class. -/
theorem btr₂_idem {P : H × H →L[ℂ] H × H} (hPP : P * P = P)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H)))) :
    IsTC b (blk₁₁ P) ∧ IsTC b (blk₂₂ P) ∧
      btr₂ b P = (Module.finrank ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H))) : ℂ) := by
  set R : Submodule ℂ (H × H) := LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H)) with hRdef
  have : FiniteDimensional ℂ R := hfin
  set k : ℕ := Module.finrank ℂ R
  set v : Module.Basis (Fin k) ℂ R := Module.finBasis ℂ R
  set PR : H × H →L[ℂ] R := P.codRestrict R fun x => ⟨x, rfl⟩
  set φ : Fin k → H × H →L[ℂ] ℂ := fun j => (v.coord j).toContinuousLinearMap.comp PR
  set f₁ : Fin k → H := fun j =>
    (InnerProductSpace.toDual ℂ H).symm ((φ j).comp (ContinuousLinearMap.inl ℂ H H))
  set f₂ : Fin k → H := fun j =>
    (InnerProductSpace.toDual ℂ H).symm ((φ j).comp (ContinuousLinearMap.inr ℂ H H))
  set w : Fin k → H × H := fun j => (v j : H × H)
  have hf₁ : ∀ j x, ⟪f₁ j, x⟫_ℂ = φ j (x, 0) := fun j x => by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hf₂ : ∀ j x, ⟪f₂ j, x⟫_ℂ = φ j (0, x) := fun j x => by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hP_sum : ∀ z : H × H, P z = ∑ j : Fin k, φ j z • w j := by
    intro z
    have hsum := congrArg Subtype.val (v.sum_repr ⟨P z, ⟨z, rfl⟩⟩)
    rw [Submodule.coe_sum] at hsum
    dsimp only at hsum
    change P z = _
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => rfl
  have h11 : blk₁₁ P = ∑ j : Fin k, InnerProductSpace.rankOne ℂ (w j).1 (f₁ j) := by
    ext x
    rw [_root_.sum_apply]
    change (P (x, 0)).1 = _
    rw [hP_sum (x, 0), Prod.fst_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [InnerProductSpace.rankOne_apply, hf₁, Prod.smul_fst]
  have h22 : blk₂₂ P = ∑ j : Fin k, InnerProductSpace.rankOne ℂ (w j).2 (f₂ j) := by
    ext x
    rw [_root_.sum_apply]
    change (P (0, x)).2 = _
    rw [hP_sum (0, x), Prod.snd_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [InnerProductSpace.rankOne_apply, hf₂, Prod.smul_snd]
  have hTC11 : IsTC b (blk₁₁ P) := by
    rw [h11]; exact isTC_finset_sum b Finset.univ _ fun j _ => isTC_rankOne b (w j).1 (f₁ j)
  have hTC22 : IsTC b (blk₂₂ P) := by
    rw [h22]; exact isTC_finset_sum b Finset.univ _ fun j _ => isTC_rankOne b (w j).2 (f₂ j)
  refine ⟨hTC11, hTC22, ?_⟩
  unfold btr₂
  rw [h11, h22,
    btr_finset_sum b Finset.univ _ (fun j _ => isTC_rankOne b (w j).1 (f₁ j)),
    btr_finset_sum b Finset.univ _ (fun j _ => isTC_rankOne b (w j).2 (f₂ j)),
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin k,
      btr b (InnerProductSpace.rankOne ℂ (w j).1 (f₁ j)) +
        btr b (InnerProductSpace.rankOne ℂ (w j).2 (f₂ j)) = 1 := by
    intro j
    rw [btr_rankOne, btr_rankOne, hf₁, hf₂, ← map_add]
    have hpair : ((w j).1, (0 : H)) + ((0 : H), (w j).2) = w j := by
      ext <;> simp
    rw [hpair]
    change v.repr ⟨P (w j), ⟨w j, rfl⟩⟩ j = 1
    have hfix : (⟨P (w j), ⟨w j, rfl⟩⟩ : R) = v j := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (v j).2
      change P (v j : H × H) = (v j : H × H)
      rw [← hy]
      exact congrArg (fun T : H × H →L[ℂ] H × H => T y) hPP
    rw [hfix, v.repr_self, Finsupp.single_eq_same]
  simp [hterm]

private noncomputable def blk₁₁L : (H × H →L[ℂ] H × H) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H (H × H) H (ContinuousLinearMap.fst ℂ H H)).comp
    ((ContinuousLinearMap.compL ℂ H (H × H) (H × H)).flip (ContinuousLinearMap.inl ℂ H H))

private noncomputable def blk₂₂L : (H × H →L[ℂ] H × H) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H (H × H) H (ContinuousLinearMap.snd ℂ H H)).comp
    ((ContinuousLinearMap.compL ℂ H (H × H) (H × H)).flip (ContinuousLinearMap.inr ℂ H H))

private lemma blk₁₁L_apply (T : H × H →L[ℂ] H × H) : blk₁₁L T = blk₁₁ T := by
  ext x; rfl

private lemma blk₂₂L_apply (T : H × H →L[ℂ] H × H) : blk₂₂L T = blk₂₂ T := by
  ext x; rfl

/-- The diagonal blocks of a circle integral are the circle integrals of the blocks. -/
theorem blk₁₁_circleIntegral {T : ℂ → H × H →L[ℂ] H × H} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hT : ContinuousOn T (sphere c r)) :
    blk₁₁ (∮ z in C(c, r), T z) = ∮ z in C(c, r), blk₁₁ (T z) := by
  have hi : CircleIntegrable T c r :=
    ContinuousOn.circleIntegrable (E := H × H →L[ℂ] H × H) hr hT
  have h := (clm_circleIntegral (blk₁₁L (H := H)) hi).symm
  simpa only [blk₁₁L_apply] using h

theorem blk₂₂_circleIntegral {T : ℂ → H × H →L[ℂ] H × H} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hT : ContinuousOn T (sphere c r)) :
    blk₂₂ (∮ z in C(c, r), T z) = ∮ z in C(c, r), blk₂₂ (T z) := by
  have hi : CircleIntegrable T c r :=
    ContinuousOn.circleIntegrable (E := H × H →L[ℂ] H × H) hr hT
  have h := (clm_circleIntegral (blk₂₂L (H := H)) hi).symm
  simpa only [blk₂₂L_apply] using h

/-- **Rank difference of two Riesz-type projections on `H × H` as a contour integral of block
traces.** If `P = (2πi)⁻¹∮T` and `P₀ = (2πi)⁻¹∮T₀` are finite-rank idempotents and the diagonal
blocks of `T - T₀` are trace-class-continuous on the circle, then
`rank P - rank P₀ = (2πi)⁻¹∮ btr₂(T - T₀)`. -/
theorem rank_sub_rank_eq_circleIntegral {T T₀ : ℂ → H × H →L[ℂ] H × H} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hTc : ContinuousOn T (sphere c r)) (hT₀c : ContinuousOn T₀ (sphere c r))
    {P P₀ : H × H →L[ℂ] H × H}
    (hP : P = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), T z)
    (hP₀ : P₀ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), T₀ z)
    (hPP : P * P = P) (hP₀P₀ : P₀ * P₀ = P₀)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H))))
    (hfin₀ : FiniteDimensional ℂ (LinearMap.range (P₀ : (H × H) →ₗ[ℂ] (H × H))))
    (h11 : TCContinuousOn b (fun z => blk₁₁ (T z - T₀ z)) (sphere c r))
    (h22 : TCContinuousOn b (fun z => blk₂₂ (T z - T₀ z)) (sphere c r)) :
    (Module.finrank ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H))) : ℂ) -
        Module.finrank ℂ (LinearMap.range (P₀ : (H × H) →ₗ[ℂ] (H × H))) =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), btr₂ b (T z - T₀ z) := by
  obtain ⟨hP11, hP22, hPrk⟩ := btr₂_idem b hPP hfin
  obtain ⟨hP₀11, hP₀22, hP₀rk⟩ := btr₂_idem b hP₀P₀ hfin₀
  rw [← hPrk, ← hP₀rk]
  have hsub : P - P₀ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (T z - T₀ z) := by
    have hiT : CircleIntegrable T c r :=
      ContinuousOn.circleIntegrable (E := H × H →L[ℂ] H × H) hr hTc
    have hiT₀ : CircleIntegrable T₀ c r :=
      ContinuousOn.circleIntegrable (E := H × H →L[ℂ] H × H) hr hT₀c
    rw [hP, hP₀, circleIntegral.integral_sub hiT hiT₀]
    module
  have hsubc : ContinuousOn (fun z => T z - T₀ z) (sphere c r) := hTc.sub hT₀c
  have h11_eq : blk₁₁ P - blk₁₁ P₀ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), blk₁₁ (T z - T₀ z) := by
    rw [← blk₁₁L_apply, ← blk₁₁L_apply, ← map_sub, hsub, map_smul, blk₁₁L_apply,
      blk₁₁_circleIntegral hr hsubc]
  have h22_eq : blk₂₂ P - blk₂₂ P₀ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), blk₂₂ (T z - T₀ z) := by
    rw [← blk₂₂L_apply, ← blk₂₂L_apply, ← map_sub, hsub, map_smul, blk₂₂L_apply,
      blk₂₂_circleIntegral hr hsubc]
  have hI1 := (btr_circleIntegral b hr h11).2
  have hI2 := (btr_circleIntegral b hr h22).2
  have hci1 : CircleIntegrable (fun z => btr b (blk₁₁ (T z - T₀ z))) c r :=
    (TCContinuousOn.continuousOn_btr b h11).circleIntegrable hr
  have hci2 : CircleIntegrable (fun z => btr b (blk₂₂ (T z - T₀ z))) c r :=
    (TCContinuousOn.continuousOn_btr b h22).circleIntegrable hr
  unfold btr₂
  calc (btr b (blk₁₁ P) + btr b (blk₂₂ P)) - (btr b (blk₁₁ P₀) + btr b (blk₂₂ P₀)) =
      (btr b (blk₁₁ P) - btr b (blk₁₁ P₀)) + (btr b (blk₂₂ P) - btr b (blk₂₂ P₀)) := by ring
    _ = btr b (blk₁₁ P - blk₁₁ P₀) + btr b (blk₂₂ P - blk₂₂ P₀) := by
        rw [btr_sub b hP11 hP₀11, btr_sub b hP22 hP₀22]
    _ = (2 * π * I : ℂ)⁻¹ * (∮ z in C(c, r), btr b (blk₁₁ (T z - T₀ z))) +
        (2 * π * I : ℂ)⁻¹ * (∮ z in C(c, r), btr b (blk₂₂ (T z - T₀ z))) := by
        rw [h11_eq, h22_eq, btr_smul, btr_smul, hI1, hI2]
    _ = (2 * π * I : ℂ)⁻¹ * ((∮ z in C(c, r), btr b (blk₁₁ (T z - T₀ z))) +
        (∮ z in C(c, r), btr b (blk₂₂ (T z - T₀ z)))) := by ring
    _ = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r),
        (btr b (blk₁₁ (T z - T₀ z)) + btr b (blk₂₂ (T z - T₀ z))) := by
        rw [circleIntegral.integral_add hci1 hci2]

/-! ## M5. The index of a small perturbation of the identity vanishes -/

private noncomputable def smallInv (W : ℂ → H →L[ℂ] H) (t : ℝ) (z : ℂ) : H →L[ℂ] H :=
  Ring.inverse (1 - (t : ℂ) • W z)

private lemma smallInv_isUnit {W : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hsmall : ∀ z ∈ V, ‖W z‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ V) :
    IsUnit (1 - (t : ℂ) • W z) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖W z‖ ≤ 1 * ‖W z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = ‖W z‖ := one_mul _
    _ < 1 := hsmall z hz

private lemma smallInv_continuousOn_joint {W : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hWcont : ContinuousOn W V) (hsmall : ∀ z ∈ V, ‖W z‖ < 1) :
    ContinuousOn (fun p : ℝ × ℂ => smallInv W p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V) := by
  intro p hp
  obtain ⟨u, hu⟩ := smallInv_isUnit hsmall hp.1 hp.2
  have hinv_cont : ContinuousAt (@Ring.inverse (H →L[ℂ] H) _) (1 - (p.1 : ℂ) • W p.2) := by
    rw [← hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  have hinner : ContinuousWithinAt (fun q : ℝ × ℂ => 1 - (q.1 : ℂ) • W q.2)
      (Icc (0 : ℝ) 1 ×ˢ V) p := by
    have h1 : ContinuousWithinAt (fun q : ℝ × ℂ => (q.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ V) p :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousWithinAt
    have h2 : ContinuousWithinAt (fun q : ℝ × ℂ => W q.2) (Icc (0 : ℝ) 1 ×ˢ V) p :=
      (hWcont p.2 hp.2).comp continuous_snd.continuousWithinAt (fun _ hq => hq.2)
    exact continuousWithinAt_const.sub (h1.smul h2)
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun q : ℝ × ℂ => 1 - (q.1 : ℂ) • W q.2) hinv_cont hinner

private lemma continuousOn_comp_prod {α : Type*} [TopologicalSpace α]
    {F : ℝ → ℂ → H →L[ℂ] H} {s : Set α} {t : Set (ℝ × ℂ)}
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) t)
    {a : α → ℝ} {c : α → ℂ} (ha : ContinuousOn a s) (hc : ContinuousOn c s)
    (hmap : ∀ x ∈ s, (a x, c x) ∈ t) :
    ContinuousOn (fun x => F (a x) (c x)) s :=
  hF.comp (ha.prodMk hc) hmap

private lemma smallInv_hasDerivAt_z {W W' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hW : ∀ z ∈ V, HasDerivAt W (W' z) z) (hsmall : ∀ z ∈ V, ‖W z‖ < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ V) :
    HasDerivAt (smallInv W t) ((t : ℂ) • (smallInv W t z * W' z * smallInv W t z)) z := by
  obtain ⟨u, hu⟩ := smallInv_isUnit hsmall ht hz
  have hinv : HasFDerivAt (@Ring.inverse (H →L[ℂ] H) _)
      (-ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) ↑u⁻¹ ↑u⁻¹) (u : H →L[ℂ] H) :=
    hasFDerivAt_ringInverse u
  have hu_inv : (↑u⁻¹ : H →L[ℂ] H) = smallInv W t z := by
    unfold smallInv; rw [← hu, Ring.inverse_unit]
  have hinner : HasDerivAt (fun w => 1 - (t : ℂ) • W w) (-((t : ℂ) • W' z)) z := by
    simpa using ((hW z hz).const_smul (t : ℂ)).const_sub 1
  rw [hu] at hinv
  have hcomp := hinv.comp_hasDerivAt z hinner
  refine hcomp.congr_deriv ?_
  simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    map_neg, neg_neg, hu_inv, mul_smul_comm, smul_mul_assoc]

private lemma smallInv_circle_zero {W W' : ℂ → H →L[ℂ] H} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {V : Set ℂ} (hSV : sphere c r ⊆ V) (hW : ∀ z ∈ V, HasDerivAt W (W' z) z)
    (hsmall : ∀ z ∈ V, ‖W z‖ < 1) (hW' : TCContinuousOn b W' (sphere c r))
    (hG_joint : ContinuousOn (fun p : ℝ × ℂ => smallInv W p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∮ z in C(c, r), btr b (smallInv W t z * W' z * smallInv W t z)) = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hG_cont_z : ContinuousOn (smallInv W t) (sphere c r) :=
    continuousOn_comp_prod hG_joint continuousOn_const continuousOn_id fun z hz => ⟨ht', hSV hz⟩
  have htc : TCContinuousOn b (fun z => smallInv W t z * W' z * smallInv W t z) (sphere c r) :=
    TCContinuousOn.mul_right b (TCContinuousOn.mul_left b hG_cont_z hW') hG_cont_z
  have hswap := (btr_circleIntegral b hr.le htc).2
  rw [← hswap]
  suffices h0 : (∮ z in C(c, r), smallInv W t z * W' z * smallInv W t z) = 0 by rw [h0, btr_zero]
  have hθ_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun θ => smallInv W t (circleMap c r θ))
        (deriv (circleMap c r) θ • ((t : ℂ) •
          (smallInv W t (circleMap c r θ) * W' (circleMap c r θ) *
            smallInv W t (circleMap c r θ)))) θ := by
    intro θ _
    have hzV : circleMap c r θ ∈ V := hSV (circleMap_mem_sphere c hr.le θ)
    have h1 := (smallInv_hasDerivAt_z hW hsmall ht' hzV).scomp θ (hasDerivAt_circleMap c r θ)
    refine h1.congr_deriv ?_
    rw [deriv_circleMap]
  have htc_cont : ContinuousOn (fun z => smallInv W t z * W' z * smallInv W t z) (sphere c r) := by
    obtain ⟨n, A, B, hA, hB, hEq⟩ := htc
    have hc : ContinuousOn (fun z => ∑ k : Fin n, A k z * B k z) (sphere c r) :=
      continuousOn_finsetSum Finset.univ fun k _ =>
        (HSContinuousOn.continuousOn b (hA k)).mul (HSContinuousOn.continuousOn b (hB k))
    exact hc.congr fun z hz => hEq z hz
  have hint : IntervalIntegrable (fun θ => deriv (circleMap c r) θ • ((t : ℂ) •
      (smallInv W t (circleMap c r θ) * W' (circleMap c r θ) *
        smallInv W t (circleMap c r θ)))) volume 0 (2 * π) := by
    have h1 : CircleIntegrable (fun z => (t : ℂ) • (smallInv W t z * W' z * smallInv W t z)) c r :=
      ContinuousOn.circleIntegrable (E := H →L[ℂ] H) hr.le (htc_cont.const_smul (t : ℂ))
    exact h1.out
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv hint
  have hper : circleMap c r (2 * π) = circleMap c r 0 := by simp [circleMap]
  rw [hper, sub_self] at hftc
  have hmul : (t : ℂ) • (∮ z in C(c, r), smallInv W t z * W' z * smallInv W t z) = 0 := by
    unfold circleIntegral
    rw [← intervalIntegral.integral_smul, ← hftc]
    refine intervalIntegral.integral_congr fun θ _ => smul_comm _ _ _
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht.1.ne') (by simpa using hmul)

private lemma smallInv_hasDerivAt_t {W W' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hsmall : ∀ z ∈ V, ‖W z‖ < 1) {z : ℂ} (hzV : z ∈ V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => (s : ℂ) • (smallInv W s z * W' z))
      (smallInv W t z * smallInv W t z * W' z) t := by
  obtain ⟨u, hu⟩ := smallInv_isUnit hsmall ht hzV
  have hinv : HasFDerivAt (@Ring.inverse (H →L[ℂ] H) _)
      (-ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) ↑u⁻¹ ↑u⁻¹) (u : H →L[ℂ] H) :=
    hasFDerivAt_ringInverse u
  have hu_inv : (↑u⁻¹ : H →L[ℂ] H) = smallInv W t z := by
    unfold smallInv; rw [← hu, Ring.inverse_unit]
  have hinner : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) • W z) (-W z) t := by
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id' t).ofReal_comp
    have hsm : HasDerivAt (fun s : ℝ => (s : ℂ) • W z) ((1 : ℂ) • W z) t :=
      hs.smul_const (W z)
    simpa using hsm.const_sub 1
  rw [hu] at hinv
  have hG_d : HasDerivAt (fun s : ℝ => smallInv W s z) (smallInv W t z * W z * smallInv W t z) t := by
    have hcomp := hinv.comp_hasDerivAt t hinner
    refine hcomp.congr_deriv ?_
    simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      map_neg, neg_neg, hu_inv]
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id' t).ofReal_comp
  have hprod : HasDerivAt (fun s : ℝ => (s : ℂ) • (smallInv W s z * W' z))
      ((t : ℂ) • (smallInv W t z * W z * smallInv W t z * W' z) +
        (1 : ℂ) • (smallInv W t z * W' z)) t :=
    hs.smul (hG_d.mul_const (W' z))
  refine hprod.congr_deriv ?_
  have hrel : (1 - (t : ℂ) • W z) * smallInv W t z = 1 := by
    rw [← hu, ← hu_inv]
    exact u.mul_inv
  have hident : 1 + (t : ℂ) • (W z * smallInv W t z) = smallInv W t z := by
    rw [sub_mul, one_mul, smul_mul_assoc] at hrel
    exact (eq_add_of_sub_eq hrel).symm
  have key : (t : ℂ) • (smallInv W t z * W z * smallInv W t z) + smallInv W t z =
      smallInv W t z * smallInv W t z := by
    rw [add_comm]
    calc smallInv W t z + (t : ℂ) • (smallInv W t z * W z * smallInv W t z) =
        smallInv W t z * (1 + (t : ℂ) • (W z * smallInv W t z)) := by
          rw [mul_add, mul_one, mul_smul_comm, mul_assoc]
      _ = smallInv W t z * smallInv W t z := by rw [hident]
  rw [one_smul, ← smul_mul_assoc, ← add_mul, key]

private lemma smallInv_point_eq {W W' : ℂ → H →L[ℂ] H} {V : Set ℂ}
    (hsmall : ∀ z ∈ V, ‖W z‖ < 1)
    (hG_joint : ContinuousOn (fun p : ℝ × ℂ => smallInv W p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V))
    {z : ℂ} (hzV : z ∈ V) (hW'z_tc : IsTC b (W' z)) :
    btr b (Ring.inverse (1 - W z) * W' z) =
      ∫ t in (0 : ℝ)..1, btr b (smallInv W t z * W' z * smallInv W t z) := by
  have hG_cont_t : ContinuousOn (fun t => smallInv W t z) (Icc (0 : ℝ) 1) :=
    continuousOn_comp_prod hG_joint continuousOn_id continuousOn_const fun t ht => ⟨ht, hzV⟩
  have hG2_cont : ContinuousOn (fun t => smallInv W t z * smallInv W t z * W' z) (Icc (0 : ℝ) 1) :=
    ((hG_cont_t.mul hG_cont_t).mul continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => smallInv_hasDerivAt_t hsmall hzV (by rwa [uIcc_of_le zero_le_one] at ht))
    (hG2_cont.intervalIntegrable_of_Icc zero_le_one)
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero] at hftc
  have hG1 : smallInv W 1 z = Ring.inverse (1 - W z) := by simp [smallInv]
  rw [hG1] at hftc
  obtain ⟨n, A, B, hA, hB, hW'z⟩ := hW'z_tc
  have hG2c : ContinuousOn (fun t => smallInv W t z * smallInv W t z) (Icc (0 : ℝ) 1) :=
    hG_cont_t.mul hG_cont_t
  have hpiece : ∀ k : Fin n,
      Summable (fun i => ⟪b i, (∫ t in (0 : ℝ)..1,
        (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k)) (b i)⟫_ℂ) ∧
      btr b (∫ t in (0 : ℝ)..1, (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k)) =
        ∫ t in (0 : ℝ)..1, (1 : ℂ) * btr b ((smallInv W t z * smallInv W t z * A k) * B k) := by
    intro k
    have hAn_cont : ContinuousOn (fun t => hsNorm b (smallInv W t z * smallInv W t z * A k))
        (Icc (0 : ℝ) 1) := by
      intro t ht
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun s => ‖smallInv W s z * smallInv W s z -
          smallInv W t z * smallInv W t z‖ * hsNorm b (A k))
          (𝓝[Icc (0 : ℝ) 1] t) (𝓝 (0 * hsNorm b (A k))) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp (hG2c t ht)).mul tendsto_const_nhds
      rw [zero_mul] at hlim
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [Real.norm_eq_abs]
      have h1 := abs_hsNorm_sub_le b (IsHS.mul_left b (smallInv W s z * smallInv W s z) (hA k)).1
        (IsHS.mul_left b (smallInv W t z * smallInv W t z) (hA k)).1
      have h2 : smallInv W s z * smallInv W s z * A k - smallInv W t z * smallInv W t z * A k =
          (smallInv W s z * smallInv W s z - smallInv W t z * smallInv W t z) * A k := by
        rw [sub_mul]
      rw [h2] at h1
      exact h1.trans (IsHS.mul_left b _ (hA k)).2
    exact btr_intervalIntegral_mul b zero_le_one continuousOn_const
      (fun t _ => (IsHS.mul_left b (smallInv W t z * smallInv W t z) (hA k)).1) (fun _ _ => hB k)
      (hG2c.mul continuousOn_const) continuousOn_const hAn_cont continuousOn_const
  have hsplit_int : Ring.inverse (1 - W z) * W' z =
      ∑ k : Fin n, ∫ t in (0 : ℝ)..1,
        (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k) := by
    rw [← hftc]
    have hcongr : (fun t => smallInv W t z * smallInv W t z * W' z) =
        fun t => ∑ k : Fin n, (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k) := by
      funext t
      rw [hW'z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_assoc]
    rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun k _ => ?_
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact ((hG2c.mul continuousOn_const).mul continuousOn_const).const_smul (1 : ℂ)
  have hbtr_swap : btr b (Ring.inverse (1 - W z) * W' z) =
      ∫ t in (0 : ℝ)..1, btr b (smallInv W t z * smallInv W t z * W' z) := by
    have hLHS : btr b (Ring.inverse (1 - W z) * W' z) =
        ∑ k : Fin n, btr b (∫ t in (0 : ℝ)..1,
          (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k)) := by
      rw [hsplit_int]
      unfold btr
      have heq : (fun i => ⟪b i, (∑ k : Fin n, ∫ t in (0 : ℝ)..1,
          (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k)) (b i)⟫_ℂ) =
          fun i => ∑ k : Fin n, ⟪b i, (∫ t in (0 : ℝ)..1,
            (1 : ℂ) • ((smallInv W t z * smallInv W t z * A k) * B k)) (b i)⟫_ℂ := by
        ext i; rw [_root_.sum_apply, inner_sum]
      rw [heq, Summable.tsum_finsetSum fun k _ => (hpiece k).1]
    have hRHS : ∫ t in (0 : ℝ)..1, btr b (smallInv W t z * smallInv W t z * W' z) =
        ∑ k : Fin n, ∫ t in (0 : ℝ)..1,
          (1 : ℂ) * btr b ((smallInv W t z * smallInv W t z * A k) * B k) := by
      have hcongr : (fun t => btr b (smallInv W t z * smallInv W t z * W' z)) =
          fun t => ∑ k : Fin n,
            (1 : ℂ) * btr b ((smallInv W t z * smallInv W t z * A k) * B k) := by
        funext t
        rw [hW'z, Finset.mul_sum,
          btr_finset_sum b Finset.univ _ fun k _ => by
            rw [← mul_assoc]; exact isTC_mul b (IsHS.mul_left b _ (hA k)).1 (hB k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_assoc]
      rw [hcongr]
      refine intervalIntegral.integral_finsetSum fun k _ => ?_
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      have hc : ContinuousOn (fun t => btr b ((smallInv W t z * smallInv W t z * A k) * B k))
          (Icc (0 : ℝ) 1) := by
        intro t ht
        rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
        have hlim : Tendsto (fun s => ‖smallInv W s z * smallInv W s z -
            smallInv W t z * smallInv W t z‖ * hsNorm b (A k) * hsNorm b (B k))
            (𝓝[Icc (0 : ℝ) 1] t) (𝓝 (0 * hsNorm b (A k) * hsNorm b (B k))) :=
          ((tendsto_iff_norm_sub_tendsto_zero.mp (hG2c t ht)).mul tendsto_const_nhds).mul
            tendsto_const_nhds
        simp only [zero_mul] at hlim
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [← btr_sub b (isTC_mul b (IsHS.mul_left b _ (hA k)).1 (hB k))
          (isTC_mul b (IsHS.mul_left b _ (hA k)).1 (hB k))]
        have hsub : smallInv W s z * smallInv W s z * A k * B k -
            smallInv W t z * smallInv W t z * A k * B k =
            ((smallInv W s z * smallInv W s z - smallInv W t z * smallInv W t z) * A k) * B k := by
          rw [sub_mul, sub_mul]
        rw [hsub]
        exact (norm_btr_mul_le b (IsHS.mul_left b _ (hA k)).1 (hB k)).trans
          (mul_le_mul_of_nonneg_right (IsHS.mul_left b _ (hA k)).2 (hsNorm_nonneg b _))
      exact continuousOn_const.mul hc
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun k _ => (hpiece k).2
  rw [hbtr_swap]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hW'z_tc' : IsTC b (W' z) := ⟨n, A, B, hA, hB, hW'z⟩
  have hcyc := btr_mul_comm_of_isTC b (IsTC.mul_left b (smallInv W t z) hW'z_tc') (smallInv W t z)
  simpa [mul_assoc] using hcyc

private lemma smallInv_kernel_continuousOn {W W' : ℂ → H →L[ℂ] H} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {V : Set ℂ} (hSV : sphere c r ⊆ V) (hW' : TCContinuousOn b W' (sphere c r))
    (hG_joint : ContinuousOn (fun p : ℝ × ℂ => smallInv W p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      deriv (circleMap c r) p.1 * btr b (smallInv W p.2 (circleMap c r p.1) *
        W' (circleMap c r p.1) * smallInv W p.2 (circleMap c r p.1)))
      (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨n, A, B, hA, hB, hW'_eq⟩ := hW'
  have hmap : ∀ θ : ℝ, circleMap c r θ ∈ sphere c r := fun θ => circleMap_mem_sphere c hr.le θ
  have hG_torus : ContinuousOn (fun p : ℝ × ℝ => smallInv W p.2 (circleMap c r p.1))
      (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_comp_prod hG_joint continuousOn_snd
      ((continuous_circleMap c r).comp continuous_fst).continuousOn
      fun p hp => ⟨hp.2, hSV (hmap p.1)⟩
  have hbtr_joint : ContinuousOn
      (fun p : ℝ × ℝ => btr b (smallInv W p.2 (circleMap c r p.1) * W' (circleMap c r p.1) *
        smallInv W p.2 (circleMap c r p.1))) (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
    have hterm : ∀ k : Fin n, ContinuousOn
        (fun p : ℝ × ℝ => btr b ((smallInv W p.2 (circleMap c r p.1) * A k (circleMap c r p.1)) *
          (B k (circleMap c r p.1) * smallInv W p.2 (circleMap c r p.1))))
        (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
      intro k p hp
      set P : ℝ × ℝ → H →L[ℂ] H :=
        fun q => smallInv W q.2 (circleMap c r q.1) * A k (circleMap c r q.1)
      set Q : ℝ × ℝ → H →L[ℂ] H :=
        fun q => B k (circleMap c r q.1) * smallInv W q.2 (circleMap c r q.1)
      have hA_p : Tendsto (fun q : ℝ × ℝ => hsNorm b (A k (circleMap c r q.1) -
          A k (circleMap c r p.1))) (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p) (𝓝 0) :=
        ((hA k).2 (circleMap c r p.1) (hmap p.1)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_circleMap c r).comp continuous_fst).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            (Eventually.of_forall fun q => hmap q.1))
      have hB_p : Tendsto (fun q : ℝ × ℝ => hsNorm b (B k (circleMap c r q.1) -
          B k (circleMap c r p.1))) (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p) (𝓝 0) :=
        ((hB k).2 (circleMap c r p.1) (hmap p.1)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_circleMap c r).comp continuous_fst).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            (Eventually.of_forall fun q => hmap q.1))
      have hP_lim : Tendsto (fun q => hsNorm b (P q - P p))
          (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p) (𝓝 0) := by
        have h1 : Tendsto (fun q : ℝ × ℝ => ‖smallInv W q.2 (circleMap c r q.1)‖ *
            hsNorm b (A k (circleMap c r q.1) - A k (circleMap c r p.1)) +
            ‖smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1)‖ *
              hsNorm b (A k (circleMap c r p.1)))
            (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p)
            (𝓝 (‖smallInv W p.2 (circleMap c r p.1)‖ * 0 + 0 * hsNorm b (A k (circleMap c r p.1)))) :=
          (Tendsto.mul (hG_torus p hp).norm hA_p).add
            ((tendsto_iff_norm_sub_tendsto_zero.mp (hG_torus p hp)).mul tendsto_const_nhds)
        simp only [mul_zero, zero_mul, add_zero] at h1
        refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
        filter_upwards [self_mem_nhdsWithin] with q _
        have hsp : P q - P p = smallInv W q.2 (circleMap c r q.1) *
            (A k (circleMap c r q.1) - A k (circleMap c r p.1)) +
            (smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1)) *
              A k (circleMap c r p.1) := by dsimp only [P]; rw [mul_sub, sub_mul]; abel
        rw [hsp]
        have hL := IsHS.mul_left b (smallInv W q.2 (circleMap c r q.1))
          (IsHS.sub b ((hA k).1 _ (hmap q.1)) ((hA k).1 _ (hmap p.1)))
        have hR := IsHS.mul_left b
          (smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1))
          ((hA k).1 _ (hmap p.1))
        exact (IsHS.add b hL.1 hR.1).2.trans (add_le_add hL.2 hR.2)
      have hQ_lim : Tendsto (fun q => hsNorm b (Q q - Q p))
          (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p) (𝓝 0) := by
        have h1 : Tendsto (fun q : ℝ × ℝ =>
            hsNorm b (B k (circleMap c r q.1) - B k (circleMap c r p.1)) *
              ‖smallInv W q.2 (circleMap c r q.1)‖ +
            hsNorm b (B k (circleMap c r p.1)) *
              ‖smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1)‖)
            (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p)
            (𝓝 (0 * ‖smallInv W p.2 (circleMap c r p.1)‖ + hsNorm b (B k (circleMap c r p.1)) * 0)) :=
          (hB_p.mul (hG_torus p hp).norm).add
            (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp (hG_torus p hp)))
        simp only [mul_zero, zero_mul, add_zero] at h1
        refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg b _) ?_ h1
        filter_upwards [self_mem_nhdsWithin] with q _
        have hsp : Q q - Q p = (B k (circleMap c r q.1) - B k (circleMap c r p.1)) *
            smallInv W q.2 (circleMap c r q.1) +
            B k (circleMap c r p.1) *
              (smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1)) := by
          dsimp only [Q]; rw [sub_mul, mul_sub]; abel
        rw [hsp]
        have hL := IsHS.mul_right b (IsHS.sub b ((hB k).1 _ (hmap q.1)) ((hB k).1 _ (hmap p.1)))
          (smallInv W q.2 (circleMap c r q.1))
        have hR := IsHS.mul_right b ((hB k).1 _ (hmap p.1))
          (smallInv W q.2 (circleMap c r q.1) - smallInv W p.2 (circleMap c r p.1))
        exact (IsHS.add b hL.1 hR.1).2.trans (add_le_add hL.2 hR.2)
      have hQn_lim : Tendsto (fun q => hsNorm b (Q q))
          (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p) (𝓝 (hsNorm b (Q p))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hQ_lim
        filter_upwards [self_mem_nhdsWithin] with q _
        rw [Real.norm_eq_abs]
        exact abs_hsNorm_sub_le b (IsHS.mul_right b ((hB k).1 _ (hmap q.1)) _).1
          (IsHS.mul_right b ((hB k).1 _ (hmap p.1)) _).1
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun q => hsNorm b (P q - P p) * hsNorm b (Q q) +
          hsNorm b (P p) * hsNorm b (Q q - Q p))
          (𝓝[Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1] p)
          (𝓝 (0 * hsNorm b (Q p) + hsNorm b (P p) * 0)) :=
        (hP_lim.mul hQn_lim).add (tendsto_const_nhds.mul hQ_lim)
      simp only [zero_mul, mul_zero, add_zero] at h2
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [self_mem_nhdsWithin] with q _
      have hPhs : ∀ r', IsHS b (P r') := fun r' =>
        (IsHS.mul_left b _ ((hA k).1 _ (hmap r'.1))).1
      have hQhs : ∀ r', IsHS b (Q r') := fun r' =>
        (IsHS.mul_right b ((hB k).1 _ (hmap r'.1)) _).1
      have hsub : btr b (P q * Q q) - btr b (P p * Q p) =
          btr b ((P q - P p) * Q q) + btr b (P p * (Q q - Q p)) := by
        have hsp : P q * Q q - P p * Q p = (P q - P p) * Q q + P p * (Q q - Q p) := by
          rw [sub_mul, mul_sub]; abel
        rw [← btr_sub b (isTC_mul b (hPhs q) (hQhs q)) (isTC_mul b (hPhs p) (hQhs p)), hsp,
          btr_add b (isTC_mul b (IsHS.sub b (hPhs q) (hPhs p)) (hQhs q))
            (isTC_mul b (hPhs p) (IsHS.sub b (hQhs q) (hQhs p)))]
      rw [hsub]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_btr_mul_le b (IsHS.sub b (hPhs q) (hPhs p)) (hQhs q))
        (norm_btr_mul_le b (hPhs p) (IsHS.sub b (hQhs q) (hQhs p))))
    have hsum_c : ContinuousOn (fun p : ℝ × ℝ => ∑ k : Fin n,
        btr b ((smallInv W p.2 (circleMap c r p.1) * A k (circleMap c r p.1)) *
          (B k (circleMap c r p.1) * smallInv W p.2 (circleMap c r p.1))))
        (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun k _ => hterm k
    refine hsum_c.congr fun p _ => ?_
    rw [hW'_eq _ (hmap p.1), Finset.mul_sum, Finset.sum_mul,
      btr_finset_sum b Finset.univ _ fun k _ => by
        have e : smallInv W p.2 (circleMap c r p.1) * (A k (circleMap c r p.1) *
            B k (circleMap c r p.1)) * smallInv W p.2 (circleMap c r p.1) =
            (smallInv W p.2 (circleMap c r p.1) * A k (circleMap c r p.1)) *
              (B k (circleMap c r p.1) * smallInv W p.2 (circleMap c r p.1)) := by simp [mul_assoc]
        rw [e]
        exact isTC_mul b (IsHS.mul_left b _ ((hA k).1 _ (hmap p.1))).1
          (IsHS.mul_right b ((hB k).1 _ (hmap p.1)) _).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hderiv_c : ContinuousOn (fun p : ℝ × ℝ => deriv (circleMap c r) p.1)
      (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
    have : (fun p : ℝ × ℝ => deriv (circleMap c r) p.1) =
        fun p => circleMap 0 r p.1 * I := by ext p; exact deriv_circleMap c r p.1
    rw [this]
    exact (((continuous_circleMap 0 r).comp continuous_fst).mul continuous_const).continuousOn
  exact hderiv_c.mul hbtr_joint

/-- **Vanishing index of `I - W` for `‖W‖ < 1`** (replacing the winding of `det₂(I - W)`): if
`W` is holomorphic on an open set containing the circle, `‖W‖ < 1` there, and its derivative is
trace-class-continuous on the circle, then `∮ btr((I - W)⁻¹W') = 0`. -/
theorem index_small_vanish {W W' : ℂ → H →L[ℂ] H} {c : ℂ} {r : ℝ} (hr : 0 < r) {V : Set ℂ}
    (hV : IsOpen V) (hSV : sphere c r ⊆ V) (hW : ∀ z ∈ V, HasDerivAt W (W' z) z)
    (hsmall : ∀ z ∈ V, ‖W z‖ < 1) (hW' : TCContinuousOn b W' (sphere c r)) :
    (∮ z in C(c, r), btr b (Ring.inverse (1 - W z) * W' z)) = 0 := by
  have _ := hV
  have hWcont : ContinuousOn W V := fun z hz => (hW z hz).continuousAt.continuousWithinAt
  have hG_joint := smallInv_continuousOn_joint hWcont hsmall
  let K : ℝ → ℝ → ℂ := fun θ t =>
    deriv (circleMap c r) θ * btr b (smallInv W t (circleMap c r θ) * W' (circleMap c r θ) *
      smallInv W t (circleMap c r θ))
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) :=
    smallInv_kernel_continuousOn b hr hSV hW' hG_joint
  have eL : (∮ z in C(c, r), btr b (Ring.inverse (1 - W z) * W' z)) =
      ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..1, K θ t := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hzS : circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
    dsimp only
    rw [smul_eq_mul, smallInv_point_eq b hsmall hG_joint (hSV hzS) (TCContinuousOn.isTC b hW' hzS),
      ← intervalIntegral.integral_const_mul]
  rw [eL]
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le zero_le_one]
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    refine (hK_cont.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set ?_
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [MeasureTheory.integral_integral_swap hK_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have hcz := smallInv_circle_zero b hr hSV hW hsmall hW' hG_joint ht
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa only [K, circleIntegral, smul_eq_mul] using hcz

end ThermoBlowup.BasisTrace
