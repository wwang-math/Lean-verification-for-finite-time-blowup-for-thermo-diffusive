/-
Copyright (c) 2026. All rights reserved.

**Lemma `centralgraphv4:free` on the full adjoint domain**, through Hermite coordinates.
With `sₙ = √((2n + 2)(2n + 1))` and the even Hermite basis `hₙ` of `L²((0, ∞), e^{-ax²/2})`:
`ax²hₙ = sₙhₙ₊₁ + (4n + 1)hₙ + sₙ₋₁hₙ₋₁`, so `x²` acts by a symmetric tridiagonal matrix
(`x2Op`, identified with the function `x²ŵ`), and `D* = 1 + x∂ - ax²` (the adjoint of `D = -x∂`)
has coefficients `(D*w)ₙ = -2nwₙ - sₙ₋₁wₙ₋₁`. For `𝒜_d = d∂² - ax∂` (`d ∈ [1/2, 1]`), every `w`
in the adjoint domain (`⟨𝒜_du, w⟩ = ⟨u, f⟩` for all `u` in the Hermite domain) satisfies
`w` lies in the Hermite domain, `‖D*w‖ ≤ 8‖w‖ + (7/a)‖f‖` and `a‖x²w‖ ≤ 30‖w‖ + (24/a)‖f‖`
(`free_adjoint_graph`): testing with `hₙ` gives `fₙ₊₁ = -2a(n + 1)wₙ₊₁ - (1 - ν)asₙwₙ`, and since
`(1 - ν)sₙ ≤ n + 1` this recursion bounds `Σ n²|wₙ|² ≤ 2‖f‖²/a² + 2‖w‖²`.
-/
import ThermoBlowup.FixedDomain
import ThermoBlowup.FuelAdjoint

open MeasureTheory Set Filter Topology Polynomial
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### The Hermite identity for `x²` -/

/-- `X²He₀ = He₂ + He₀`. -/
lemma hermite_X2_zero : (X : ℤ[X]) ^ 2 * hermite 0 = hermite 2 + hermite 0 := by
  have h := hermite_rec 0
  rw [hermite_one, hermite_zero] at h
  rw [h, hermite_zero]
  simp only [Nat.cast_zero, zero_add, map_one, mul_one]
  ring

/-- `X²He₂ₙ₊₂ = He₂ₙ₊₄ + (4n + 5)He₂ₙ₊₂ + (2n + 2)(2n + 1)He₂ₙ`. -/
lemma hermite_X2_succ (n : ℕ) :
    (X : ℤ[X]) ^ 2 * hermite (2 * n + 2) =
      hermite (2 * n + 4) + ((4 * n + 5 : ℕ) : ℤ[X]) * hermite (2 * n + 2) +
        (((2 * n + 2) * (2 * n + 1) : ℕ) : ℤ[X]) * hermite (2 * n) := by
  have h1 := hermite_rec (2 * n + 2)
  have h2 := hermite_rec (2 * n + 1)
  have h3 := hermite_rec (2 * n)
  have e1 : 2 * n + 2 + 2 = 2 * n + 4 := by ring
  have e2 : 2 * n + 1 + 2 = 2 * n + 3 := by ring
  have e3 : 2 * n + 2 + 1 = 2 * n + 3 := by ring
  have e4 : 2 * n + 1 + 1 = 2 * n + 2 := by ring
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  rw [show 2 * n + 2 = 2 * n + 2 from rfl] at h3
  -- `X He₂ₙ₊₂ = He₂ₙ₊₃ + (2n + 2)He₂ₙ₊₁`, `X He₂ₙ₊₁ = He₂ₙ₊₂ + (2n + 1)He₂ₙ`
  have hX2 : (X : ℤ[X]) * hermite (2 * n + 2) =
      hermite (2 * n + 3) + (((2 * n + 1 : ℕ) : ℤ[X]) + 1) * hermite (2 * n + 1) := by
    rw [h2]; ring
  have hX1 : (X : ℤ[X]) * hermite (2 * n + 1) =
      hermite (2 * n + 2) + (((2 * n : ℕ) : ℤ[X]) + 1) * hermite (2 * n) := by
    rw [h3]; ring
  have hX3 : (X : ℤ[X]) * hermite (2 * n + 3) =
      hermite (2 * n + 4) + (((2 * n + 2 : ℕ) : ℤ[X]) + 1) * hermite (2 * n + 2) := by
    rw [h1]; ring
  calc (X : ℤ[X]) ^ 2 * hermite (2 * n + 2) = X * (X * hermite (2 * n + 2)) := by ring
    _ = X * hermite (2 * n + 3) + (((2 * n + 1 : ℕ) : ℤ[X]) + 1) * (X * hermite (2 * n + 1)) := by
        rw [hX2]; ring
    _ = _ := by rw [hX3, hX1]; push_cast; ring

variable {a : ℝ}

/-- `sₙ = √((2n + 2)(2n + 1))`. -/
noncomputable def sH (n : ℕ) : ℝ := √((2 * (n : ℝ) + 2) * (2 * n + 1))

lemma sH_nonneg (n : ℕ) : 0 ≤ sH n := Real.sqrt_nonneg _

lemma sH_sq (n : ℕ) : sH n ^ 2 = (2 * (n : ℝ) + 2) * (2 * n + 1) :=
  Real.sq_sqrt (by positivity)

lemma sH_le (n : ℕ) : sH n ≤ 2 * ((n : ℝ) + 1) := by
  unfold sH
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

lemma hermC_succ' (ha : 0 < a) (n : ℕ) : hermC a (n + 1) = sH n * hermC a n := by
  rw [hermC_succ ha n, sH, Real.sqrt_mul (by positivity)]

/-- **`ax²h₀ = s₀h₁ + h₀`.** -/
lemma x2_hermFun_zero (ha : 0 < a) (x : ℝ) :
    a * x ^ 2 * hermFun a 0 x = sH 0 * hermFun a 1 x + hermFun a 0 x := by
  have hp := congrArg (aeval (√a * x)) hermite_X2_zero
  simp only [map_mul, map_pow, aeval_X, map_add] at hp
  have hsq : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hsq] at hp
  have hc0 := (hermC_pos ha 0).ne'
  have hcs := hermC_succ' ha 0
  have hs0 : sH 0 ≠ 0 := by
    unfold sH; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold hermFun
  rw [hcs]
  have e1 : 2 * 1 = 2 := rfl
  have e0 : 2 * 0 = 0 := rfl
  rw [e1, e0]
  set P0 := aeval (√a * x) (hermite 0) with hP0
  set P2 := aeval (√a * x) (hermite 2) with hP2
  calc a * x ^ 2 * (P0 / hermC a 0) = (a * x ^ 2 * P0) / hermC a 0 := by ring
    _ = (P2 + P0) / hermC a 0 := by rw [hp]
    _ = sH 0 * (P2 / (sH 0 * hermC a 0)) + P0 / hermC a 0 := by
        field_simp

/-- **`ax²hₙ₊₁ = sₙ₊₁hₙ₊₂ + (4n + 5)hₙ₊₁ + sₙhₙ`.** -/
lemma x2_hermFun_succ (ha : 0 < a) (n : ℕ) (x : ℝ) :
    a * x ^ 2 * hermFun a (n + 1) x = sH (n + 1) * hermFun a (n + 2) x +
      (4 * (n : ℝ) + 5) * hermFun a (n + 1) x + sH n * hermFun a n x := by
  have hp := congrArg (aeval (√a * x)) (hermite_X2_succ n)
  simp only [map_mul, map_pow, aeval_X, map_add, map_natCast] at hp
  have hsq : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hsq] at hp
  push_cast at hp
  have hc0 := (hermC_pos ha n).ne'
  have hc1 := hermC_succ' ha n
  have hc2 := hermC_succ' ha (n + 1)
  have hs0 : 0 < sH n := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 0 < sH (n + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq0 := sH_sq n
  unfold hermFun
  rw [hc2, hc1]
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * (n + 2) = 2 * n + 4 by ring]
  set P0 := aeval (√a * x) (hermite (2 * n)) with hP0
  set P1 := aeval (√a * x) (hermite (2 * n + 2)) with hP1
  set P2 := aeval (√a * x) (hermite (2 * n + 4)) with hP2
  set C := hermC a n with hC
  have hCs : sH n * C ≠ 0 := mul_ne_zero hs0.ne' hc0
  calc a * x ^ 2 * (P1 / (sH n * C)) = (a * x ^ 2 * P1) / (sH n * C) := by ring
    _ = (P2 + (4 * (n : ℝ) + 5) * P1 + (2 * n + 2) * (2 * n + 1) * P0) / (sH n * C) := by
        rw [hp]
    _ = sH (n + 1) * (P2 / (sH (n + 1) * (sH n * C))) + (4 * (n : ℝ) + 5) * (P1 / (sH n * C)) +
          sH n * (P0 / C) := by
        rw [← hsq0]
        field_simp

/-! ### The coefficients of `x²` -/

/-- The coefficients of `ax²w`: `(ax²c)ₙ = sₙ₋₁cₙ₋₁ + (4n + 1)cₙ + sₙcₙ₊₁`. -/
noncomputable def x2Coeff (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c 0 + (sH 0 : ℂ) * c 1
  | n + 1 => (sH n : ℂ) * c n + ((4 * (n + 1) + 1 : ℕ) : ℂ) * c (n + 1) +
      (sH (n + 1) : ℂ) * c (n + 2)


lemma trunc_apply (c : ℕ → ℂ) (N k : ℕ) : trunc c N k = if k < N then c k else 0 := rfl

/-- The change of the truncated coefficients from `N` to `N + 1`, below `N + 1`. -/
lemma x2Coeff_trunc_succ (c : ℕ → ℂ) (N k : ℕ) (hk : k < N + 1) :
    x2Coeff (trunc c (N + 1)) k = x2Coeff (trunc c N) k +
      c N * ((if k = N then ((4 * N + 1 : ℕ) : ℂ) else 0) + (if k + 1 = N then (sH k : ℂ) else 0)) := by
  rcases k with _ | k
  · simp only [x2Coeff, trunc_apply]
    rcases N with _ | N
    · simp
    · rcases N with _ | N
      · simp <;> ring
      · simp only [show (0 : ℕ) < N + 1 + 1 by omega, show (0 : ℕ) < N + 1 + 1 + 1 by omega,
          show (1 : ℕ) < N + 1 + 1 + 1 by omega, if_true]
        by_cases h1 : 1 < N + 1 + 1
        · simp only [h1, if_true, show ¬ (0 = N + 1 + 1) by omega, if_false,
            show ¬ (0 + 1 = N + 1 + 1) by omega]
          ring
        · omega
  · simp only [x2Coeff, trunc_apply]
    by_cases hkN : k + 1 = N
    · subst hkN
      simp only [show k < k + 1 + 1 by omega, show k < k + 1 by omega,
        show k + 1 < k + 1 + 1 by omega, show ¬ (k + 1 < k + 1) by omega,
        show ¬ (k + 2 < k + 1 + 1) by omega, show ¬ (k + 2 < k + 1) by omega, if_true, if_false,
        show ¬ (k + 1 + 1 = k + 1) by omega]
      push_cast; ring
    · by_cases hkN2 : k + 1 + 1 = N
      · subst hkN2
        simp only [show k < k + 1 + 1 + 1 by omega, show k < k + 1 + 1 by omega,
          show k + 1 < k + 1 + 1 + 1 by omega, show k + 1 < k + 1 + 1 by omega,
          show k + 2 < k + 1 + 1 + 1 by omega, show ¬ (k + 2 < k + 1 + 1) by omega, if_true,
          if_false, show ¬ (k + 1 = k + 1 + 1) by omega]
        push_cast; ring
      · have hk' : k + 1 < N := by omega
        simp only [show k < N + 1 by omega, show k < N by omega, show k + 1 < N + 1 by omega,
          hk', if_true, hkN, show ¬ (k + 1 + 1 = N) by omega, if_false]
        by_cases h2 : k + 2 < N
        · simp only [h2, show k + 2 < N + 1 by omega, if_true]; ring
        · have h3 : k + 2 = N := by omega
          omega

/-- `x2Coeff (trunc c (N + 1)) (N + 1) = s_N c_N`. -/
lemma x2Coeff_trunc_top (c : ℕ → ℂ) (N : ℕ) :
    x2Coeff (trunc c (N + 1)) (N + 1) = (sH N : ℂ) * c N := by
  simp only [x2Coeff, trunc_apply, show N < N + 1 by omega, if_true,
    show ¬ (N + 1 < N + 1) by omega, show ¬ (N + 2 < N + 1) by omega, if_false]
  ring

/-- `x2Coeff (trunc c 0) = 0`. -/
lemma x2Coeff_trunc_zero (c : ℕ → ℂ) (k : ℕ) : x2Coeff (trunc c 0) k = 0 := by
  rcases k with _ | k <;> simp [x2Coeff, trunc_apply]

/-- **`ax²∑_{k<N}cₖhₖ = ∑_{k<N+1}(ax²(c·1_{[0,N)}))ₖhₖ`.** -/
lemma x2_sum (ha : 0 < a) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    ((a * x ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, c k * (hermFun a k x : ℂ) =
      ∑ k ∈ Finset.range (N + 1), x2Coeff (trunc c N) k * (hermFun a k x : ℂ) := by
  induction N with
  | zero => simp [x2Coeff_trunc_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (N + 1), x2Coeff_trunc_top]
    have hstep : ∑ k ∈ Finset.range (N + 1), x2Coeff (trunc c (N + 1)) k * (hermFun a k x : ℂ) =
        ∑ k ∈ Finset.range (N + 1), x2Coeff (trunc c N) k * (hermFun a k x : ℂ) +
          c N * (((4 * N + 1 : ℕ) : ℂ) * (hermFun a N x : ℂ) +
            ∑ k ∈ Finset.range (N + 1), (if k + 1 = N then (sH k : ℂ) else 0) * (hermFun a k x : ℂ)) := by
      have e : ∀ k ∈ Finset.range (N + 1), x2Coeff (trunc c (N + 1)) k * (hermFun a k x : ℂ) =
          x2Coeff (trunc c N) k * (hermFun a k x : ℂ) +
            c N * ((if k = N then ((4 * N + 1 : ℕ) : ℂ) else 0) * (hermFun a k x : ℂ)) +
              c N * ((if k + 1 = N then (sH k : ℂ) else 0) * (hermFun a k x : ℂ)) := by
        intro k hk
        rw [x2Coeff_trunc_succ c N k (Finset.mem_range.mp hk)]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hB : ∑ k ∈ Finset.range (N + 1),
          c N * ((if k = N then ((4 * N + 1 : ℕ) : ℂ) else 0) * (hermFun a k x : ℂ)) =
          c N * (((4 * N + 1 : ℕ) : ℂ) * (hermFun a N x : ℂ)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' (Finset.range (N + 1)) N]
        simp
      have hC : ∑ k ∈ Finset.range (N + 1),
          c N * ((if k + 1 = N then (sH k : ℂ) else 0) * (hermFun a k x : ℂ)) =
          c N * ∑ k ∈ Finset.range (N + 1), (if k + 1 = N then (sH k : ℂ) else 0) *
            (hermFun a k x : ℂ) := by
        rw [← Finset.mul_sum]
      rw [hB, hC]
      ring
    rw [hstep]
    -- the identity for `ax²h_N`
    rcases N with _ | M
    · have hz : ∑ k ∈ Finset.range (0 + 1), (if k + 1 = 0 then (sH k : ℂ) else 0) *
          (hermFun a k x : ℂ) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [hz, add_zero]
      have h := x2_hermFun_zero ha x
      have h' : ((a * x ^ 2 : ℝ) : ℂ) * (hermFun a 0 x : ℂ) =
          (sH 0 : ℂ) * (hermFun a 1 x : ℂ) + (hermFun a 0 x : ℂ) := by
        exact_mod_cast h
      push_cast at h' ⊢
      linear_combination c 0 * h'
    · have hsum : ∑ k ∈ Finset.range (M + 1 + 1), (if k + 1 = M + 1 then (sH k : ℂ) else 0) *
          (hermFun a k x : ℂ) = (sH M : ℂ) * (hermFun a M x : ℂ) := by
        simp only [ite_mul, zero_mul, show ∀ k : ℕ, (k + 1 = M + 1) = (k = M) from
          fun k => propext ⟨fun h => by omega, fun h => by omega⟩]
        rw [Finset.sum_ite_eq' (Finset.range (M + 1 + 1)) M,
          if_pos (Finset.mem_range.mpr (by omega))]
      rw [hsum]
      have h := x2_hermFun_succ ha M x
      have h' : ((a * x ^ 2 : ℝ) : ℂ) * (hermFun a (M + 1) x : ℂ) =
          (sH (M + 1) : ℂ) * (hermFun a (M + 2) x : ℂ) +
            ((4 * (M : ℝ) + 5 : ℝ) : ℂ) * (hermFun a (M + 1) x : ℂ) +
            (sH M : ℂ) * (hermFun a M x : ℂ) := by
        exact_mod_cast h
      push_cast at h' ⊢
      linear_combination c (M + 1) * h'

/-! ### The operator `ax²` on the Hermite domain -/

/-- The weight `wₖ = (k + 1)²|cₖ|²`. -/
noncomputable def wSq (c : ℕ → ℂ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 * ‖c k‖ ^ 2

lemma wSq_nonneg (c : ℕ → ℂ) (k : ℕ) : 0 ≤ wSq c k := by unfold wSq; positivity

lemma norm_sq_add3_le (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := norm_add₃_le (a := x) (b := y) (c := z)
  have h0 := norm_nonneg (x + y + z)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖),
    norm_nonneg x, norm_nonneg y, norm_nonneg z]

/-- `|(ax²c)ₖ|² ≤ 48(w_{k-1} + wₖ + w_{k+1})` (with `w_{-1} := w₀`). -/
lemma norm_x2Coeff_sq_le (c : ℕ → ℂ) (k : ℕ) :
    ‖x2Coeff c k‖ ^ 2 ≤ 48 * (wSq c (k - 1) + wSq c k + wSq c (k + 1)) := by
  have hw := wSq_nonneg c
  rcases k with _ | n
  · simp only [x2Coeff, Nat.zero_sub, zero_add]
    have h1 : ‖c 0 + (sH 0 : ℂ) * c 1‖ ^ 2 ≤ 2 * (‖c 0‖ ^ 2 + ‖(sH 0 : ℂ) * c 1‖ ^ 2) := by
      have h := norm_add_le (c 0) ((sH 0 : ℂ) * c 1)
      nlinarith [norm_nonneg (c 0 + (sH 0 : ℂ) * c 1), norm_nonneg (c 0),
        norm_nonneg ((sH 0 : ℂ) * c 1), sq_nonneg (‖c 0‖ - ‖(sH 0 : ℂ) * c 1‖)]
    have h2 : ‖(sH 0 : ℂ) * c 1‖ ^ 2 = sH 0 ^ 2 * ‖c 1‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sH_nonneg 0), mul_pow]
    rw [h2, sH_sq] at h1
    have e0 : wSq c 0 = ‖c 0‖ ^ 2 := by unfold wSq; norm_num
    have e1 : wSq c (0 + 1) = 4 * ‖c 1‖ ^ 2 := by unfold wSq; norm_num
    have := hw (0 + 1)
    simp only [Nat.cast_zero] at h1
    nlinarith [norm_nonneg (c 1), hw 0]
  · simp only [x2Coeff, Nat.add_sub_cancel]
    refine (norm_sq_add3_le _ _ _).trans ?_
    have h1 : ‖(sH n : ℂ) * c n‖ ^ 2 ≤ 4 * wSq c n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sH_nonneg n), mul_pow,
        sH_sq]
      unfold wSq
      have := norm_nonneg (c n)
      nlinarith [sq_nonneg (‖c n‖), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : ‖(((4 * (n + 1) + 1 : ℕ) : ℂ)) * c (n + 1)‖ ^ 2 ≤ 16 * wSq c (n + 1) := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
      unfold wSq
      push_cast
      have := sq_nonneg ‖c (n + 1)‖
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h4 : (4 * ((n : ℝ) + 1) + 1) ^ 2 ≤ 16 * ((n : ℝ) + 1 + 1) ^ 2 := by nlinarith
      nlinarith
    have h3 : ‖(sH (n + 1) : ℂ) * c (n + 2)‖ ^ 2 ≤ 4 * wSq c (n + 1 + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sH_nonneg _), mul_pow,
        sH_sq]
      unfold wSq
      have := sq_nonneg ‖c (n + 2)‖
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      have h4 : (2 * ((n : ℝ) + 1) + 2) * (2 * ((n : ℝ) + 1) + 1) ≤ 4 * ((n : ℝ) + 1 + 1 + 1) ^ 2 := by
        nlinarith
      nlinarith
    nlinarith [hw n, hw (n + 1), hw (n + 1 + 1)]

/-- `∑(k + 1)²|cₖ|² < ∞` on the Hermite domain. -/
lemma summable_wSq (ha : 0 < a) (u : ouDomain ha) :
    Summable (wSq ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ)) := by
  have h1 := summable_nsq ha u
  have h2 := summable_repr_sq ha (u : Lp ℂ 2 (ouMeasure a))
  refine Summable.of_nonneg_of_le (wSq_nonneg _) (fun k => ?_) ((h1.mul_left 2).add (h2.mul_left 2))
  unfold wSq
  have := sq_nonneg ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k‖
  have hk : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  nlinarith

lemma summable_shift_le {w : ℕ → ℝ} (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k) :
    Summable fun k => w (k - 1) + w k + w (k + 1) := by
  have h1 : Summable fun k => w (k - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa using hw
  exact (h1.add hw).add ((summable_nat_add_iff 1).mpr hw)

lemma memℓp_x2Coeff (ha : 0 < a) (u : ouDomain ha) :
    Memℓp (x2Coeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ)) 2 := by
  apply memℓp_gen
  rw [ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  have hs := summable_shift_le (summable_wSq ha u) (wSq_nonneg _)
  exact Summable.of_nonneg_of_le (fun n => by positivity) (fun n => norm_x2Coeff_sq_le _ n)
    (hs.mul_left 48)

/-- **`ax²u` as an element of `𝓗`** (Hermite coefficients `sₙ₋₁cₙ₋₁ + (4n + 1)cₙ + sₙcₙ₊₁`). -/
noncomputable def ax2Op (ha : 0 < a) (u : ouDomain ha) : Lp ℂ 2 (ouMeasure a) :=
  (hermiteBasis ha).repr.symm ⟨_, memℓp_x2Coeff ha u⟩

lemma repr_ax2Op (ha : 0 < a) (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (ax2Op ha u) : ℕ → ℂ) n =
      x2Coeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n := by
  rw [ax2Op, LinearIsometryEquiv.apply_symm_apply]

lemma x2Coeff_sub (c d : ℕ → ℂ) (n : ℕ) : x2Coeff c n - x2Coeff d n = x2Coeff (c - d) n := by
  rcases n with _ | n <;> simp only [x2Coeff, Pi.sub_apply] <;> ring

lemma x2Coeff_trunc_of_le (c : ℕ → ℂ) {N k : ℕ} (hk : N + 1 ≤ k) : x2Coeff (trunc c N) k = 0 := by
  rcases k with _ | k
  · omega
  · simp only [x2Coeff, trunc_apply, show ¬ (k < N) by omega, show ¬ (k + 1 < N) by omega,
      show ¬ (k + 2 < N) by omega, if_false, mul_zero, add_zero]

/-- **`ax²u` is the actual function `ax²ŷ`.** -/
theorem ax2Op_ae (ha : 0 < a) (u : ouDomain ha) :
    (ax2Op ha u : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha u x := by
  set c := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hc
  set E : ℕ → Lp ℂ 2 (ouMeasure a) := fun N =>
    ∑ n ∈ Finset.range (N + 1), x2Coeff (trunc c N) n • hermiteBasis ha n with hE
  have hrE : ∀ N n, ((hermiteBasis ha).repr (E N) : ℕ → ℂ) n = x2Coeff (trunc c N) n := by
    intro N n
    rw [hE, repr_sum_hermite]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      exact (x2Coeff_trunc_of_le c (by omega)).symm
  set w : ℕ → ℝ := wSq c with hw
  have hws : Summable w := summable_wSq ha u
  have hw0 : ∀ n, 0 ≤ w n := wSq_nonneg c
  have hconv : Tendsto E atTop (𝓝 (ax2Op ha u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- the tail weights
    have hbound : ∀ N, ‖E N - ax2Op ha u‖ ^ 2 ≤ 192 * ∑' k, w (k + N) := by
      intro N
      rw [norm_sq_eq_tsum_repr]
      set wN : ℕ → ℝ := fun n => if N ≤ n then w n else 0 with hwN
      have hwN0 : ∀ n, 0 ≤ wN n := fun n => by simp only [hwN]; split_ifs <;> simp [hw0]
      have hwNs : Summable wN :=
        Summable.of_nonneg_of_le hwN0 (fun n => by simp only [hwN]; split_ifs <;> simp [hw0]) hws
      have hwd : ∀ n, wSq (trunc c N - c) n = wN n := by
        intro n
        simp only [wSq, hwN, hw, trunc_apply, Pi.sub_apply]
        split_ifs with h1 h2 h2 <;> first | omega | simp
      have hpt : ∀ n, ‖((hermiteBasis ha).repr (E N - ax2Op ha u) : ℕ → ℂ) n‖ ^ 2 ≤
          48 * (wN (n - 1) + wN n + wN (n + 1)) := by
        intro n
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hrE, repr_ax2Op, x2Coeff_sub]
        refine (norm_x2Coeff_sq_le _ n).trans ?_
        rw [hwd, hwd, hwd]
      have hsum := (summable_shift_le hwNs hwN0).mul_left 48
      have hs2 : Summable fun n => ‖((hermiteBasis ha).repr (E N - ax2Op ha u) : ℕ → ℂ) n‖ ^ 2 :=
        summable_repr_sq ha _
      refine (hs2.tsum_le_tsum hpt hsum).trans ?_
      have hT : ∑' n, wN n = ∑' k, w (k + N) := by
        rw [← hwNs.sum_add_tsum_nat_add N]
        have h0 : ∑ i ∈ Finset.range N, wN i = 0 := Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; simp only [hwN, if_neg (show ¬ N ≤ i by omega)]
        rw [h0, zero_add]
        exact tsum_congr fun k => by simp only [hwN, if_pos (show N ≤ k + N by omega)]
      have hs1 : Summable fun n => wN (n - 1) := by
        rw [← summable_nat_add_iff 1]; simpa using hwNs
      have hs3 : Summable fun n => wN (n + 1) := (summable_nat_add_iff 1).mpr hwNs
      have hshift1 : ∑' n, wN (n - 1) ≤ 2 * ∑' n, wN n := by
        rw [hs1.tsum_eq_zero_add]
        simp only [Nat.zero_sub, Nat.add_sub_cancel]
        have h0 : wN 0 ≤ ∑' n, wN n := hwNs.le_tsum 0 (fun j _ => hwN0 j)
        linarith
      have hshift3 : ∑' n, wN (n + 1) ≤ ∑' n, wN n := by
        rw [hwNs.tsum_eq_zero_add]; linarith [hwN0 0]
      rw [tsum_mul_left, Summable.tsum_add (hs1.add hwNs) hs3, Summable.tsum_add hs1 hwNs, ← hT]
      have : (0 : ℝ) ≤ ∑' n, wN n := tsum_nonneg (fun n => hwN0 n)
      linarith
    have hT0 : Tendsto (fun N => 192 * ∑' k, w (k + N)) atTop (𝓝 0) := by
      have := (tendsto_sum_nat_add w).const_mul 192; rwa [mul_zero] at this
    have hsq : Tendsto (fun N => √(192 * ∑' k, w (k + N))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hT0; rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hsq
    rw [← Real.sqrt_sq (norm_nonneg (E N - ax2Op ha u))]
    exact Real.sqrt_le_sqrt (hbound N)
  refine ae_eq_of_tendsto_Lp hconv
    (F := fun N x => ((a * x ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, c k * (hermFun a k x : ℂ))
    (fun N => ?_) ?_
  · filter_upwards [coeFn_hermite_sum ha (x2Coeff (trunc c N)) (N + 1)] with x hx
    rw [hx]; exact (x2_sum ha c N x).symm
  · exact ae_ouMeasure_of_pos fun x hx =>
      (tendsto_partial_sum ha (mem_formDomain_of_ouDomain ha u) hx.le).const_mul _

/-! ### The adjoint dilation `D* = 1 + x∂ - ax²` -/

/-- The coefficients of `D*w`: `(D*c)₀ = 0`, `(D*c)ₙ₊₁ = -(2n + 2)cₙ₊₁ - sₙcₙ`. -/
noncomputable def DCoeff (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => -((2 * (n + 1) : ℕ) : ℂ) * c (n + 1) - (sH n : ℂ) * c n

/-- **`D*w = w + xŵ' - ax²ŵ`** on the Hermite domain (`D = -x∂`). -/
noncomputable def DstarOp (ha : 0 < a) (u : ouDomain ha) : Lp ℂ 2 (ouMeasure a) :=
  (u : Lp ℂ 2 (ouMeasure a)) + dilOp ha u - ax2Op ha u

lemma repr_DstarOp (ha : 0 < a) (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (DstarOp ha u) : ℕ → ℂ) n =
      DCoeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n := by
  rw [DstarOp, map_sub, map_add, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
    repr_dilOp, repr_ax2Op]
  rcases n with _ | n
  · simp only [dilCoeff, x2Coeff, DCoeff, sH]
    push_cast; ring
  · simp only [dilCoeff, x2Coeff, DCoeff, sH]
    push_cast; ring

/-- **`D*w` is the actual function `ŵ + xŵ' - ax²ŵ`.** -/
theorem DstarOp_ae (ha : 0 < a) (u : ouDomain ha) :
    (DstarOp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ouRep ha u x + (x : ℂ) * ouRepD ha u x -
      ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha u x := by
  have hf := mem_formDomain_of_ouDomain ha u
  filter_upwards [Lp.coeFn_sub ((u : Lp ℂ 2 (ouMeasure a)) + dilOp ha u) (ax2Op ha u),
    Lp.coeFn_add (u : Lp ℂ 2 (ouMeasure a)) (dilOp ha u), dilOp_ae ha u, ax2Op_ae ha u,
    (ouRep_spec ha hf).2.1] with x h1 h2 h3 h4 h5
  rw [DstarOp, h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]

lemma summable_n_mul (c d : ℕ → ℂ) (hc : Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2)
    (hd : Summable fun n => ‖d n‖ ^ 2) :
    Summable fun n : ℕ => (n : ℂ) * (conj (c n) * d n) := by
  refine Summable.of_norm_bounded ((hc.add hd).div_const 2) fun n => ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_conj]
  have h0 := norm_nonneg (c n)
  have h1 := norm_nonneg (d n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg ((n : ℝ) * ‖c n‖ - ‖d n‖)]

lemma summable_s_mul (c d : ℕ → ℂ) (hc : Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2)
    (hd : Summable fun n => ‖d n‖ ^ 2) :
    Summable fun n : ℕ => (sH n : ℂ) * (conj (c (n + 1)) * d n) := by
  have hc1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hc
  refine Summable.of_norm_bounded ((hc1.mul_left 4).add hd) fun n => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sH_nonneg n),
    Complex.norm_conj]
  have hs := sH_le n
  have hs0 := sH_nonneg n
  have h0 := norm_nonneg (c (n + 1))
  have h1 := norm_nonneg (d n)
  push_cast
  have h2 : sH n * (‖c (n + 1)‖ * ‖d n‖) ≤ 2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ * ‖d n‖ := by
    have := mul_le_mul_of_nonneg_right hs (mul_nonneg h0 h1)
    linarith
  nlinarith [sq_nonneg (2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ - ‖d n‖)]

/-- **`D*` is the adjoint of `D = -x∂`**: `⟨-x∂u, w⟩ = ⟨u, D*w⟩` on the Hermite domain. -/
theorem DstarOp_adjoint (ha : 0 < a) (u w : ouDomain ha) :
    inner ℂ (-dilOp ha u) (w : Lp ℂ 2 (ouMeasure a)) = inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (DstarOp ha w) := by
  rw [inner_neg_left, inner_eq_tsum_repr ha, inner_eq_tsum_repr ha]
  set cu := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hcu
  set cw := ((hermiteBasis ha).repr (w : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hcw
  simp only [repr_dilOp, repr_DstarOp]
  rw [← hcu, ← hcw]
  have hu2 := summable_nsq ha u
  have hw2 := summable_repr_sq ha (w : Lp ℂ 2 (ouMeasure a))
  have hS1 := summable_n_mul cu cw hu2 hw2
  have hS2 := summable_s_mul cu cw hu2 hw2
  -- `∑ conj((x∂u)ₙ)wₙ = 2S₁ + S₂`
  have hA : ∀ n, conj (dilCoeff cu n) * cw n =
      2 * ((n : ℂ) * (conj (cu n) * cw n)) + (sH n : ℂ) * (conj (cu (n + 1)) * cw n) := by
    intro n
    simp only [dilCoeff, sH, map_add, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal]
    ring
  rw [tsum_congr hA, Summable.tsum_add (hS1.mul_left 2) hS2, tsum_mul_left]
  -- `∑ conj(uₙ)(D*w)ₙ = -2S₁ - S₂`
  have hB0 : Summable fun n => conj (cu n) * DCoeff cw n := by
    rw [← summable_nat_add_iff 1]
    have hS1' := (summable_nat_add_iff 1).mpr hS1
    refine ((hS1'.mul_left (-2)).add (hS2.mul_left (-1))).congr fun n => ?_
    simp only [DCoeff]
    push_cast
    ring
  rw [hB0.tsum_eq_zero_add]
  have hB : ∀ n, conj (cu (n + 1)) * DCoeff cw (n + 1) =
      -2 * (((n + 1 : ℕ) : ℂ) * (conj (cu (n + 1)) * cw (n + 1))) +
        -1 * ((sH n : ℂ) * (conj (cu (n + 1)) * cw n)) := by
    intro n
    simp only [DCoeff]
    push_cast
    ring
  have hS1' := (summable_nat_add_iff 1).mpr hS1
  rw [tsum_congr hB, Summable.tsum_add (hS1'.mul_left (-2)) (hS2.mul_left (-1)), tsum_mul_left,
    tsum_mul_left]
  have hshift : ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * (conj (cu (n + 1)) * cw (n + 1))) =
      ∑' n : ℕ, ((n : ℂ) * (conj (cu n) * cw n)) := by
    rw [hS1.tsum_eq_zero_add]
    simp
  rw [hshift]
  simp only [DCoeff, mul_zero, zero_add]
  ring

/-! ### The free adjoint graph (`centralgraphv4:free`) -/

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

section FreeAdj

variable {ν : ℝ}

/-- **The free operator `𝒜_ν = ν∂² - ax∂`** (Neumann at `0`) on the Hermite domain, `𝒜_ν = Λ𝒜₁`. -/
noncomputable def freeOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) :
    Lp ℂ 2 (ouMeasure a) :=
  hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha u)

lemma repr_freeOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (freeOp ha hν1 hν2 u) : ℕ → ℂ) n =
      -(2 * a * n : ℂ) * ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n -
        ((1 - ν : ℝ) : ℂ) * a * (sH n : ℂ) *
          ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) (n + 1) := by
  rw [freeOp, repr_hermOp, lamUnit_apply, repr_ouGen, repr_ouGen]
  have hn : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  simp only [thetaC, sH]
  push_cast
  field_simp
  ring

/-- `𝒜_ν = ν𝒜₁ - (1 - ν)a·x∂`, i.e. `ν∂² - ax∂`. -/
lemma freeOp_eq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) :
    freeOp ha hν1 hν2 u = (ν : ℂ) • ouGen ha u - (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u := by
  apply (hermiteBasis ha).repr.injective
  apply lp.ext
  funext n
  rw [repr_freeOp, map_sub, map_smul, map_smul, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, repr_ouGen, repr_dilOp]
  simp only [dilCoeff, sH]
  push_cast
  ring

/-- **Adjoint coefficients**: if `⟨𝒜_νu, w⟩ = ⟨u, f⟩` on the Hermite domain, then
`fₙ = -2an(wₙ + (1 - ν)θₙ₋₁wₙ₋₁)`. -/
lemma free_adjoint_coeff (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) (n : ℕ) :
    ((hermiteBasis ha).repr f : ℕ → ℂ) n = -(2 * a * n : ℂ) *
      (((hermiteBasis ha).repr w : ℕ → ℂ) n + ((1 - ν : ℝ) : ℂ) *
        (if n = 0 then 0 else thetaC (n - 1) * ((hermiteBasis ha).repr w : ℕ → ℂ) (n - 1))) := by
  have hn := h ⟨_, hermiteBasis_mem_ouDomain ha n⟩
  have hT : freeOp ha hν1 hν2 ⟨_, hermiteBasis_mem_ouDomain ha n⟩ =
      (-(2 * a * n : ℂ)) • hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
        (hermiteBasis ha n) := by
    rw [freeOp, ouGen_hermite, map_smul]
  have hΛ : inner ℂ (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
      (hermiteBasis ha n)) w = ((ContinuousLinearMap.adjoint
        ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) ((hermiteBasis ha).repr w) : ℓ²) :
          ℕ → ℂ) n := by
    rw [← LinearIsometryEquiv.inner_map_map (hermiteBasis ha).repr, repr_hermOp,
      HilbertBasis.repr_self, ← ContinuousLinearMap.adjoint_inner_right, lp_apply_eq_inner]
  have hf : inner ℂ ((⟨_, hermiteBasis_mem_ouDomain ha n⟩ : ouDomain ha) : Lp ℂ 2 (ouMeasure a))
      f = ((hermiteBasis ha).repr f : ℕ → ℂ) n := by
    rw [HilbertBasis.repr_apply_apply]
  rw [hT, inner_smul_left, hΛ, hf, lamAdj_apply] at hn
  have hconj : conj (-(2 * a * n : ℂ)) = -(2 * a * n : ℂ) := by
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, map_natCast]
  rw [hconj] at hn
  exact hn.symm

lemma free_adjoint_coeff_zero (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) :
    ((hermiteBasis ha).repr f : ℕ → ℂ) 0 = 0 := by
  rw [free_adjoint_coeff ha hν1 hν2 w f h 0]
  simp

/-- `fₙ₊₁ = -2a(n + 1)wₙ₊₁ - (1 - ν)a sₙ wₙ`. -/
lemma free_adjoint_coeff_succ (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) (n : ℕ) :
    ((hermiteBasis ha).repr f : ℕ → ℂ) (n + 1) =
      -((2 * a * ((n : ℝ) + 1) : ℝ) : ℂ) * ((hermiteBasis ha).repr w : ℕ → ℂ) (n + 1) -
        (((1 - ν) * a * sH n : ℝ) : ℂ) * ((hermiteBasis ha).repr w : ℕ → ℂ) n := by
  rw [free_adjoint_coeff ha hν1 hν2 w f h (n + 1), if_neg (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]
  have hn : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  simp only [thetaC, sH]
  push_cast
  field_simp
  ring

lemma mem_ouDomain_of_summable (ha : 0 < a) (w : Lp ℂ 2 (ouMeasure a))
    (hs : Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2) :
    w ∈ ouDomain ha := by
  show Memℓp _ 2
  apply memℓp_gen
  rw [ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  refine (hs.mul_left (4 * a ^ 2)).congr fun n => ?_
  rw [norm_mul]
  have e : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
    rw [show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e]
  ring

/-- The one-step recursion bound behind the free graph estimate. -/
lemma free_adjoint_step (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * ‖((hermiteBasis ha).repr w : ℕ → ℂ) (n + 1)‖ ^ 2 ≤
      ‖((hermiteBasis ha).repr f : ℕ → ℂ) (n + 1)‖ ^ 2 / a ^ 2 +
        ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 +
          (n : ℝ) ^ 2 * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 / 2 := by
  set c := ((hermiteBasis ha).repr w : ℕ → ℂ) with hc
  set d := ((hermiteBasis ha).repr f : ℕ → ℂ) with hd
  have e := free_adjoint_coeff_succ ha hν1 hν2 w f h n
  rw [← hc, ← hd] at e
  have e2 : ((2 * a * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1) =
      -(d (n + 1)) - (((1 - ν) * a * sH n : ℝ) : ℂ) * c n := by
    rw [e]; ring
  have hs0 := sH_nonneg n
  have hν0 : 0 ≤ 1 - ν := by linarith
  have h1 : ‖((2 * a * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1)‖ =
      2 * a * ((n : ℝ) + 1) * ‖c (n + 1)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖(((1 - ν) * a * sH n : ℝ) : ℂ) * c n‖ = (1 - ν) * a * sH n * ‖c n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 := norm_sub_le (-(d (n + 1))) ((((1 - ν) * a * sH n : ℝ) : ℂ) * c n)
  rw [← e2, h1, norm_neg, h2] at h3
  have h4 : (1 - ν) * sH n ≤ (n : ℝ) + 1 := by
    nlinarith [sH_le n, mul_nonneg (sub_nonneg.mpr hν1) hs0]
  have hc0 := norm_nonneg (c n)
  have hc1 := norm_nonneg (c (n + 1))
  have hd0 := norm_nonneg (d (n + 1))
  have h5 : (1 - ν) * a * sH n * ‖c n‖ ≤ a * ((n : ℝ) + 1) * ‖c n‖ := by
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha.le hc0)
    nlinarith
  -- `(n + 1)|cₙ₊₁| ≤ |dₙ₊₁|/(2a) + (n + 1)|cₙ|/2`
  have h6 : ((n : ℝ) + 1) * ‖c (n + 1)‖ ≤ ‖d (n + 1)‖ / a / 2 + ((n : ℝ) + 1) * ‖c n‖ / 2 := by
    have h7 : 2 * a * (((n : ℝ) + 1) * ‖c (n + 1)‖) ≤ 2 * a * (‖d (n + 1)‖ / a / 2 +
        ((n : ℝ) + 1) * ‖c n‖ / 2) := by
      have e3 : 2 * a * (‖d (n + 1)‖ / a / 2 + ((n : ℝ) + 1) * ‖c n‖ / 2) =
          ‖d (n + 1)‖ + a * ((n : ℝ) + 1) * ‖c n‖ := by
        field_simp
      rw [e3]
      linarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have hq : 0 ≤ ‖d (n + 1)‖ / a := div_nonneg hd0 ha.le
  have hX : 0 ≤ ((n : ℝ) + 1) * ‖c (n + 1)‖ := by positivity
  have h8 : (((n : ℝ) + 1) * ‖c (n + 1)‖) ^ 2 ≤
      (‖d (n + 1)‖ / a / 2 + ((n : ℝ) + 1) * ‖c n‖ / 2) ^ 2 := pow_le_pow_left₀ hX h6 2
  have e4 : ‖d (n + 1)‖ ^ 2 / a ^ 2 = (‖d (n + 1)‖ / a) ^ 2 := by rw [div_pow]
  rw [e4]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [h8, sq_nonneg (‖d (n + 1)‖ / a + ‖c n‖ - (n : ℝ) * ‖c n‖),
    sq_nonneg (‖d (n + 1)‖ / a - ‖c n‖)]

/-- **Lemma `centralgraphv4:free`.** For `ν ∈ [1/2, 1]` and `w` in the adjoint domain of
`𝒜_ν = ν∂² - ax∂` (`⟨𝒜_νu, w⟩ = ⟨u, f⟩` for all `u` in the Hermite domain, so `f = 𝒜_ν*w`), `w` lies in
the Hermite domain, `∑ n²|wₙ|² ≤ 2‖f‖²/a² + 2‖w‖²`, and
`‖D*w‖ ≤ 8‖w‖ + (7/a)‖f‖`, `a‖x²w‖ ≤ 30‖w‖ + (24/a)‖f‖`, where `D*w = ŵ + xŵ' - ax²ŵ`
(`DstarOp_ae`) and `a x²w = ax²ŵ` (`ax2Op_ae`). -/
theorem free_adjoint_graph (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) :
    ∃ hw : w ∈ ouDomain ha,
      ∑' n : ℕ, (n : ℝ) ^ 2 * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 ≤
        2 * (‖f‖ ^ 2 / a ^ 2) + 2 * ‖w‖ ^ 2 ∧
      ‖DstarOp ha ⟨w, hw⟩‖ ≤ 8 * ‖w‖ + 7 / a * ‖f‖ ∧
      ‖ax2Op ha ⟨w, hw⟩‖ ≤ 30 * ‖w‖ + 24 / a * ‖f‖ := by
  set c := ((hermiteBasis ha).repr w : ℕ → ℂ) with hc
  set d := ((hermiteBasis ha).repr f : ℕ → ℂ) with hd
  have hW : ‖w‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := norm_sq_eq_tsum_repr ha w
  have hF : ‖f‖ ^ 2 = ∑' n, ‖d n‖ ^ 2 := norm_sq_eq_tsum_repr ha f
  have hcs : Summable fun n => ‖c n‖ ^ 2 := summable_repr_sq ha w
  have hds : Summable fun n => ‖d n‖ ^ 2 := summable_repr_sq ha f
  have key := free_adjoint_step ha hν1 hν2 w f h
  have ha2 : 0 < a ^ 2 := by positivity
  -- partial sums
  have hT : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 ≤
      2 * (‖f‖ ^ 2 / a ^ 2) + 2 * ‖w‖ ^ 2 := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, (‖d (n + 1)‖ ^ 2 / a ^ 2 + ‖c n‖ ^ 2 +
          (n : ℝ) ^ 2 * ‖c n‖ ^ 2 / 2) :=
      Finset.sum_le_sum fun n _ => key n
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div] at h1
    have h2 : ∑ n ∈ Finset.range N, ‖d (n + 1)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [hF]
      calc ∑ n ∈ Finset.range N, ‖d (n + 1)‖ ^ 2 ≤
            ∑ n ∈ Finset.range (N + 1), ‖d n‖ ^ 2 := by
            rw [Finset.sum_range_succ']
            have := sq_nonneg ‖d 0‖
            linarith
        _ ≤ ∑' n, ‖d n‖ ^ 2 := hds.sum_le_tsum _ (fun n _ => by positivity)
    have h3 : ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hW]; exact hcs.sum_le_tsum _ (fun n _ => by positivity)
    have h4 : ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
      calc ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤
            ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * ‖c n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
              (fun n _ _ => by positivity)
        _ = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
            rw [Finset.sum_range_succ']
            simp
    have h5 : (∑ n ∈ Finset.range N, ‖d (n + 1)‖ ^ 2) / a ^ 2 ≤ ‖f‖ ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_right h2 ha2.le
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤
      2 * (‖f‖ ^ 2 / a ^ 2) + 2 * ‖w‖ ^ 2 := by
    intro N
    refine le_trans ?_ (hT N)
    calc ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤
          ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * ‖c n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
            (fun n _ _ => by positivity)
      _ = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
          rw [Finset.sum_range_succ']
          simp
  have hS : Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2 :=
    summable_of_sum_range_le (fun n => by positivity) hpart
  have hSle : ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤ 2 * (‖f‖ ^ 2 / a ^ 2) + 2 * ‖w‖ ^ 2 :=
    Real.tsum_le_of_sum_range_le (fun n => by positivity) hpart
  have hw : w ∈ ouDomain ha := mem_ouDomain_of_summable ha w hS
  refine ⟨hw, hSle, ?_, ?_⟩
  · -- the `D*` bound
    have hrepr : ∀ k, ((hermiteBasis ha).repr (DstarOp ha ⟨w, hw⟩) : ℕ → ℂ) k = DCoeff c k :=
      fun k => repr_DstarOp ha ⟨w, hw⟩ k
    have hDs : Summable fun k => ‖DCoeff c k‖ ^ 2 := by
      have := summable_repr_sq ha (DstarOp ha ⟨w, hw⟩)
      simp only [hrepr] at this
      exact this
    have hDnorm : ‖DstarOp ha ⟨w, hw⟩‖ ^ 2 = ∑' k, ‖DCoeff c k‖ ^ 2 := by
      rw [norm_sq_eq_tsum_repr ha]
      simp only [hrepr]
    have hDpt : ∀ n : ℕ, ‖DCoeff c (n + 1)‖ ^ 2 ≤
        8 * (((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2) + 16 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
          16 * ‖c n‖ ^ 2 := by
      intro n
      have e : DCoeff c (n + 1) = -(((2 * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1)) -
          ((sH n : ℝ) : ℂ) * c n := by
        simp only [DCoeff]; push_cast; ring
      have h1 : ‖DCoeff c (n + 1)‖ ≤ 2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ + sH n * ‖c n‖ := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (sH_nonneg n)]
      have h2 : sH n * ‖c n‖ ≤ 2 * ((n : ℝ) + 1) * ‖c n‖ :=
        mul_le_mul_of_nonneg_right (sH_le n) (norm_nonneg _)
      have h0 := norm_nonneg (DCoeff c (n + 1))
      have hc0 := norm_nonneg (c n)
      have hc1 := norm_nonneg (c (n + 1))
      have h3 : ‖DCoeff c (n + 1)‖ ≤
          2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ + 2 * ((n : ℝ) + 1) * ‖c n‖ := by linarith
      have h4 : ‖DCoeff c (n + 1)‖ ^ 2 ≤
          (2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ + 2 * ((n : ℝ) + 1) * ‖c n‖) ^ 2 :=
        pow_le_pow_left₀ h0 h3 2
      nlinarith [sq_nonneg (2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ - 2 * ((n : ℝ) + 1) * ‖c n‖),
        mul_nonneg (sq_nonneg ((n : ℝ) - 1)) (sq_nonneg ‖c n‖)]
    have hS1 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
      have := (summable_nat_add_iff 1).mpr hS
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hS1eq : ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 =
        ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
      rw [hS.tsum_eq_zero_add]
      simp
    have hDtsum : ∑' k, ‖DCoeff c k‖ ^ 2 ≤
        24 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 + 16 * ‖w‖ ^ 2 := by
      rw [hDs.tsum_eq_zero_add]
      have h0 : ‖DCoeff c 0‖ ^ 2 = 0 := by simp [DCoeff]
      rw [h0, zero_add]
      have hsum : Summable fun n : ℕ => 8 * (((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2) +
          16 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) + 16 * ‖c n‖ ^ 2 :=
        ((hS1.mul_left 8).add (hS.mul_left 16)).add (hcs.mul_left 16)
      calc ∑' n, ‖DCoeff c (n + 1)‖ ^ 2 ≤ ∑' n : ℕ, (8 * (((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2) +
            16 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) + 16 * ‖c n‖ ^ 2) :=
            Summable.tsum_le_tsum hDpt ((summable_nat_add_iff 1).mpr hDs) hsum
        _ = 8 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 +
            16 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 + 16 * ∑' n, ‖c n‖ ^ 2 := by
            rw [Summable.tsum_add ((hS1.mul_left 8).add (hS.mul_left 16)) (hcs.mul_left 16),
              Summable.tsum_add (hS1.mul_left 8) (hS.mul_left 16), tsum_mul_left, tsum_mul_left,
              tsum_mul_left]
        _ = _ := by rw [hS1eq, ← hW]; ring
    have hsq : ‖DstarOp ha ⟨w, hw⟩‖ ^ 2 ≤ (8 * ‖w‖ + 7 * (‖f‖ / a)) ^ 2 := by
      have e : ‖f‖ ^ 2 / a ^ 2 = (‖f‖ / a) ^ 2 := by rw [div_pow]
      have hf0 : 0 ≤ ‖f‖ / a := div_nonneg (norm_nonneg f) ha.le
      have hw0 := norm_nonneg w
      rw [hDnorm]
      nlinarith [mul_nonneg hw0 hf0]
    have hY : 0 ≤ 8 * ‖w‖ + 7 * (‖f‖ / a) := by positivity
    have hX := norm_nonneg (DstarOp ha ⟨w, hw⟩)
    rw [show (7 : ℝ) / a * ‖f‖ = 7 * (‖f‖ / a) by ring]
    nlinarith
  · -- the `ax²` bound
    have hrepr : ∀ k, ((hermiteBasis ha).repr (ax2Op ha ⟨w, hw⟩) : ℕ → ℂ) k = x2Coeff c k :=
      fun k => repr_ax2Op ha ⟨w, hw⟩ k
    have hXs : Summable fun k => ‖x2Coeff c k‖ ^ 2 := by
      have := summable_repr_sq ha (ax2Op ha ⟨w, hw⟩)
      simp only [hrepr] at this
      exact this
    have hXnorm : ‖ax2Op ha ⟨w, hw⟩‖ ^ 2 = ∑' k, ‖x2Coeff c k‖ ^ 2 := by
      rw [norm_sq_eq_tsum_repr ha]
      simp only [hrepr]
    have hWs : Summable (wSq c) := summable_wSq ha ⟨w, hw⟩
    have hsh1 : Summable fun k => wSq c (k - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using hWs
    have hsh2 : Summable fun k => wSq c (k + 1) := (summable_nat_add_iff 1).mpr hWs
    have e1 : ∑' k, wSq c (k - 1) = wSq c 0 + ∑' k, wSq c k := by
      rw [hsh1.tsum_eq_zero_add]
      simp
    have e2 : ∑' k, wSq c k = wSq c 0 + ∑' k, wSq c (k + 1) := hWs.tsum_eq_zero_add
    have hSig : ∑' k, wSq c k ≤ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have hsum2 : Summable fun k : ℕ => 2 * ((k : ℝ) ^ 2 * ‖c k‖ ^ 2) + 2 * ‖c k‖ ^ 2 :=
        (hS.mul_left 2).add (hcs.mul_left 2)
      calc ∑' k, wSq c k ≤ ∑' k : ℕ, (2 * ((k : ℝ) ^ 2 * ‖c k‖ ^ 2) + 2 * ‖c k‖ ^ 2) := by
            refine Summable.tsum_le_tsum (fun k => ?_) hWs hsum2
            unfold wSq
            nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (sq_nonneg ‖c k‖)]
        _ = 2 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 + 2 * ∑' k, ‖c k‖ ^ 2 := by
            rw [Summable.tsum_add (hS.mul_left 2) (hcs.mul_left 2), tsum_mul_left, tsum_mul_left]
        _ = _ := by rw [hW]
    have hXtsum : ∑' k, ‖x2Coeff c k‖ ^ 2 ≤ 144 * ∑' k, wSq c k := by
      have hsh := summable_shift_le hWs (wSq_nonneg c)
      calc ∑' k, ‖x2Coeff c k‖ ^ 2 ≤ ∑' k, 48 * (wSq c (k - 1) + wSq c k + wSq c (k + 1)) :=
            Summable.tsum_le_tsum (norm_x2Coeff_sq_le c) hXs (hsh.mul_left 48)
        _ = 48 * (∑' k, wSq c (k - 1) + ∑' k, wSq c k + ∑' k, wSq c (k + 1)) := by
            rw [tsum_mul_left, Summable.tsum_add (hsh1.add hWs) hsh2,
              Summable.tsum_add hsh1 hWs]
        _ = 144 * ∑' k, wSq c k := by rw [e1]; linarith [e2]
    have hsq : ‖ax2Op ha ⟨w, hw⟩‖ ^ 2 ≤ (30 * ‖w‖ + 24 * (‖f‖ / a)) ^ 2 := by
      have e : ‖f‖ ^ 2 / a ^ 2 = (‖f‖ / a) ^ 2 := by rw [div_pow]
      have hf0 : 0 ≤ ‖f‖ / a := div_nonneg (norm_nonneg f) ha.le
      have hw0 := norm_nonneg w
      rw [hXnorm]
      nlinarith [mul_nonneg hw0 hf0]
    have hY : 0 ≤ 30 * ‖w‖ + 24 * (‖f‖ / a) := by positivity
    have hX := norm_nonneg (ax2Op ha ⟨w, hw⟩)
    rw [show (24 : ℝ) / a * ‖f‖ = 24 * (‖f‖ / a) by ring]
    nlinarith

end FreeAdj

end ThermoBlowup
