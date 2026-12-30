/-
# Lemma `coldv3:firstzero`: First zero and its derivative (complete statement)

Completes Lemma `coldv3:firstzero` from the paper:
* `b : (0, 2] → [1, ∞)` is a `C^∞` (`ContDiffOn ℝ (⊤ : ℕ∞)`) strictly decreasing bijection
  (in fact `C^∞` on all of `(0, ∞)`), with `C^∞` inverse `σ = sigmaOf K : [1, ∞) → (0, 2]`;
* For every `b ∈ [1, ∞)` (including the endpoint `b = 1`):
  `0 < K < 1`, `K' < 0`, `K'' < 0` on `(0, b)`, the integral identities `coldv3:integrals`,
  and the derivative identities `coldv3:shape`:
  `σ'(b) = -m(b) k(b)² / I₂(b)` and `σ'(b)/σ(b) = -k(b) J_b(b) / I₂(b)`
  (as `HasDerivWithinAt ... (Ici 1) b` for all `b ≥ 1`, and `HasDerivAt` for `b > 1`).

Also exports the joint `C^∞` regularity of `(σ, x) ↦ K_σ(x)` and `(σ, x) ↦ K'_σ(x)` via the
explicit entire Kummer power series `kummerK`, used later for `coldregv3:theorem`.
-/
import ThermoBlowup.ColdFamily
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace ThermoBlowup.ProfileC1

/-! ### Smoothness of the explicit Kummer power series `K_σ(x)` -/

/-- The `n`-th coefficient of the power series `K_σ(x) = ∑ c_n(σ) x^{2n}`. -/
noncomputable def kummerCoeff (σ : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (2 * (j : ℝ) - σ)) / ((2 * n).factorial : ℝ)

lemma kummerCoeff_zero (σ : ℝ) : kummerCoeff σ 0 = 1 := by
  simp [kummerCoeff]

lemma kummerCoeff_succ (σ : ℝ) (n : ℕ) :
    kummerCoeff σ (n + 1) =
      (2 * (n : ℝ) - σ) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * kummerCoeff σ n := by
  unfold kummerCoeff
  rw [Finset.prod_range_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (2 * (n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2, h3]
  ring

/-- The factorial/product bound `(∏_{j<n} (2j + R)) / (2n)! ≤ (R + 1)^n / n!` for `R ≥ 0`. -/
lemma prod_div_double_factorial_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) / ((2 * n).factorial : ℝ) ≤
      (R + 1) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have hfac2 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep : (2 * (n : ℝ) + R) / ((2 * (n : ℝ) + 1 + 1) * (2 * (n : ℝ) + 1)) ≤
        (R + 1) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 0 ≤ (R + 1) * ((2 * (n : ℝ) + 1 + 1) * (2 * (n : ℝ) + 1)) -
          (2 * (n : ℝ) + R) * ((n : ℝ) + 1) := by
        have : (R + 1) * ((2 * (n : ℝ) + 1 + 1) * (2 * (n : ℝ) + 1)) -
            (2 * (n : ℝ) + R) * ((n : ℝ) + 1) =
            4 * R * (n : ℝ) ^ 2 + 5 * R * (n : ℝ) + R + 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2 := by
          ring
        rw [this]
        positivity
      linarith
    have hprod_nn : 0 ≤ (∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) / ((2 * n).factorial : ℝ) :=
      div_nonneg (Finset.prod_nonneg fun j _ => by positivity) hfac2.le
    calc
      ((∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) * (2 * (n : ℝ) + R)) /
          ((2 * (n : ℝ) + 1 + 1) * ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ)))
        = ((∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) / ((2 * n).factorial : ℝ)) *
            ((2 * (n : ℝ) + R) / ((2 * (n : ℝ) + 1 + 1) * (2 * (n : ℝ) + 1))) := by
            field_simp [hfac2.ne']
      _ ≤ ((R + 1) ^ n / (n.factorial : ℝ)) * ((R + 1) / ((n : ℝ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
      _ = (R + 1) ^ n * (R + 1) / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
            field_simp [hfac.ne']

lemma abs_kummerCoeff_le {σ R : ℝ} (hσ : |σ| ≤ R) (n : ℕ) :
    |kummerCoeff σ n| ≤ (R + 1) ^ n / (n.factorial : ℝ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg σ) hσ
  unfold kummerCoeff
  rw [abs_div, Finset.abs_prod,
    abs_of_pos (a := ((2 * n).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hprod : ∏ j ∈ Finset.range n, |2 * (j : ℝ) - σ| ≤
      ∏ j ∈ Finset.range n, (2 * (j : ℝ) + R) := by
    gcongr with j _
    calc |2 * (j : ℝ) - σ| ≤ |2 * (j : ℝ)| + |σ| := abs_sub _ _
      _ = 2 * (j : ℝ) + |σ| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 2 * (j : ℝ) + R := by linarith
  exact le_trans (div_le_div_of_nonneg_right hprod (Nat.cast_pos.mpr (Nat.factorial_pos _)).le)
    (prod_div_double_factorial_le hR n)

/-- Every iterated derivative of `Real.sin` is `±sin` or `±cos`. -/
lemma iteratedDeriv_sin_cases (k : ℕ) :
    iteratedDeriv k Real.sin = Real.sin ∨
    iteratedDeriv k Real.sin = Real.cos ∨
    iteratedDeriv k Real.sin = (fun t => -Real.sin t) ∨
    iteratedDeriv k Real.sin = (fun t => -Real.cos t) := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    rcases ih with h | h | h | h
    · right; left; rw [h]; ext t; exact (Real.hasDerivAt_sin t).deriv
    · right; right; left; rw [h]; ext t; exact (Real.hasDerivAt_cos t).deriv
    · right; right; right; rw [h]; ext t; exact (Real.hasDerivAt_sin t).neg.deriv
    · left; rw [h]; ext t; simp

lemma norm_iteratedDeriv_sin_le (k : ℕ) (t : ℝ) : ‖iteratedDeriv k Real.sin t‖ ≤ 1 := by
  rcases iteratedDeriv_sin_cases k with h | h | h | h <;> rw [h]
  · simp [Real.norm_eq_abs, Real.abs_sin_le_one]
  · simp [Real.norm_eq_abs, Real.abs_cos_le_one]
  · simp [Real.norm_eq_abs, Real.abs_sin_le_one]
  · simp [Real.norm_eq_abs, Real.abs_cos_le_one]

lemma norm_iteratedFDeriv_sin_comp_clm_le (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (k : ℕ)
    (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ k (fun q => Real.sin (L q)) p‖ ≤ 1 := by
  have h1 : iteratedFDeriv ℝ k (Real.sin ∘ L) p =
      (iteratedFDeriv ℝ k Real.sin (L p)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (Real.contDiff_sin (n := k)) p le_rfl
  change ‖iteratedFDeriv ℝ k (Real.sin ∘ L) p‖ ≤ 1
  rw [h1]
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hpow : ∏ _ : Fin k, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  have hsin := norm_iteratedDeriv_sin_le k (L p)
  have hprod_nn : 0 ≤ ∏ _ : Fin k, ‖L‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith [norm_nonneg (iteratedDeriv k Real.sin (L p))]

lemma norm_iteratedFDeriv_const_sub_mul_sin_le (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) (k : ℕ)
    (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => c - R * Real.sin q.1) p‖ ≤ c + R := by
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [Prod.norm_def]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hs : |Real.sin p.1| ≤ 1 := Real.abs_sin_le_one p.1
    calc |c - R * Real.sin p.1| ≤ |c| + |R * Real.sin p.1| := abs_sub _ _
      _ = c + R * |Real.sin p.1| := by rw [abs_of_nonneg hc, abs_mul, abs_of_nonneg hR]
      _ ≤ c + R := by nlinarith
  | succ k =>
    have heq : (fun q : ℝ × ℝ => c - R * Real.sin q.1) =
        (fun _ => c) + ((-R) • (Real.sin ∘ ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
      ext q; simp [sub_eq_add_neg]
    rw [heq]
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (Real.sin ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      Real.contDiff_sin.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => c) := contDiff_const
    have hcd2 : ContDiff ℝ (⊤ : ℕ∞) ((-R) • (Real.sin ∘ ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
      hsin.const_smul (-R)
    rw [iteratedFDeriv_add_apply (hcd1.contDiffAt.of_le (by simp)) (hcd2.contDiffAt.of_le (by simp))]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_add]
    rw [iteratedFDeriv_const_smul_apply (hsin.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR]
    have hs := norm_iteratedFDeriv_sin_comp_clm_le (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst (k + 1) p
    change R * ‖iteratedFDeriv ℝ (k + 1) (fun q => Real.sin (ContinuousLinearMap.fst ℝ ℝ ℝ q)) p‖ ≤ c + R
    nlinarith

lemma norm_iteratedFDeriv_mul_sin_snd_le (R : ℝ) (hR : 0 ≤ R) (k : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => R * Real.sin q.2) p‖ ≤ R := by
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [Prod.norm_def]
  have heq : (fun q : ℝ × ℝ => R * Real.sin q.2) =
      (R • (Real.sin ∘ ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    ext q; simp
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (Real.sin ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    Real.contDiff_sin.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  rw [heq, iteratedFDeriv_const_smul_apply (hsin.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  have hs := norm_iteratedFDeriv_sin_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ ℝ) hsnd k p
  change R * ‖iteratedFDeriv ℝ k (fun q => Real.sin (ContinuousLinearMap.snd ℝ ℝ ℝ q)) p‖ ≤ R
  nlinarith

/-- Product Leibniz bound when each factor has all iterated derivatives bounded by a constant. -/
lemma norm_iteratedFDeriv_prod_le_pow {n : ℕ} {g : ℕ → ℝ × ℝ → ℝ} {M : ℕ → ℝ}
    (hg : ∀ j < n, ContDiff ℝ (⊤ : ℕ∞) (g j))
    (hM : ∀ j < n, 0 ≤ M j)
    (hbd : ∀ j < n, ∀ k p, ‖iteratedFDeriv ℝ k (g j) p‖ ≤ M j) :
    ∀ k p, ‖iteratedFDeriv ℝ k (fun q => ∏ j ∈ Finset.range n, g j q) p‖ ≤
      (n : ℝ) ^ k * ∏ j ∈ Finset.range n, M j := by
  induction n with
  | zero =>
    intro k p
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, mul_one]
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => rw [iteratedFDeriv_succ_const]; simp
  | succ n ih =>
    intro k p
    have hg' : ∀ j < n, ContDiff ℝ (⊤ : ℕ∞) (g j) := fun j hj => hg j (Nat.lt_succ_of_lt hj)
    have hM' : ∀ j < n, 0 ≤ M j := fun j hj => hM j (Nat.lt_succ_of_lt hj)
    have hbd' : ∀ j < n, ∀ k p, ‖iteratedFDeriv ℝ k (g j) p‖ ≤ M j :=
      fun j hj => hbd j (Nat.lt_succ_of_lt hj)
    have hcdP : ContDiff ℝ (⊤ : ℕ∞) (fun q => ∏ j ∈ Finset.range n, g j q) :=
      contDiff_prod fun j hj => hg' j (Finset.mem_range.mp hj)
    have heq : (fun q => ∏ j ∈ Finset.range (n + 1), g j q) =
        (fun q => (∏ j ∈ Finset.range n, g j q) * g n q) := by
      ext q; exact Finset.prod_range_succ _ n
    rw [heq]
    refine le_trans (norm_iteratedFDeriv_mul_le hcdP (hg n (Nat.lt_succ_self n)) p
      (WithTop.coe_le_coe.mpr le_top)) ?_
    have hMn : 0 ≤ M n := hM n (Nat.lt_succ_self n)
    have hPnn : 0 ≤ ∏ j ∈ Finset.range n, M j :=
      Finset.prod_nonneg fun j hj => hM' j (Finset.mem_range.mp hj)
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q => ∏ j ∈ Finset.range n, g j q) p‖ *
        ‖iteratedFDeriv ℝ (k - i) (g n) p‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((n : ℝ) ^ i * ∏ j ∈ Finset.range n, M j) * M n := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := ih hg' hM' hbd' i p
      have h2 := hbd n (Nat.lt_succ_self n) (k - i) p
      have hch : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
      have h1' : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => ∏ j ∈ Finset.range n, g j q) p‖ ≤
          (k.choose i : ℝ) * ((n : ℝ) ^ i * ∏ j ∈ Finset.range n, M j) :=
        mul_le_mul_of_nonneg_left h1 hch
      exact mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    refine le_trans hsum ?_
    rw [Finset.prod_range_succ]
    have hbin : ((n : ℝ) + 1) ^ k =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (n : ℝ) ^ i := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Nat.cast_succ, hbin, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

lemma norm_iteratedFDeriv_kummerTerm_sin_le {R : ℝ} (hR : 0 ≤ R) (n k : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ =>
      kummerCoeff (R * Real.sin q.1) n * (R * Real.sin q.2) ^ (2 * n)) p‖ ≤
      3 ^ k * (2 ^ k * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
  let P : ℝ × ℝ → ℝ := fun q => ∏ j ∈ Finset.range n, (2 * (j : ℝ) - R * Real.sin q.1)
  let Q : ℝ × ℝ → ℝ := fun q => ∏ _j ∈ Finset.range (2 * n), (R * Real.sin q.2)
  have hPcd : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_prod fun j _ =>
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_prod fun _ _ => contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  have hPbd : ∀ i q, ‖iteratedFDeriv ℝ i P q‖ ≤
      (n : ℝ) ^ i * ∏ j ∈ Finset.range n, (2 * (j : ℝ) + R) :=
    norm_iteratedFDeriv_prod_le_pow
      (fun j _ => contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)))
      (fun j _ => by positivity)
      (fun j _ i q => norm_iteratedFDeriv_const_sub_mul_sin_le (2 * j) R (by positivity) hR i q)
  have hQbd : ∀ i q, ‖iteratedFDeriv ℝ i Q q‖ ≤ (2 * (n : ℝ)) ^ i * R ^ (2 * n) := by
    intro i q
    have h := norm_iteratedFDeriv_prod_le_pow (n := 2 * n)
      (g := fun _ q => R * Real.sin q.2) (M := fun _ => R)
      (fun _ _ => contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))
      (fun _ _ => hR)
      (fun _ _ i q => norm_iteratedFDeriv_mul_sin_snd_le R hR i q) i q
    simpa [Q, Finset.prod_const, Finset.card_range] using h
  have heq : (fun q : ℝ × ℝ =>
      kummerCoeff (R * Real.sin q.1) n * (R * Real.sin q.2) ^ (2 * n)) =
      (((2 * n).factorial : ℝ)⁻¹) • (fun q => P q * Q q) := by
    ext q
    simp only [kummerCoeff, P, Q, Finset.prod_const, Finset.card_range, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, iteratedFDeriv_const_smul_apply ((hPcd.mul hQcd).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hPQ : ‖iteratedFDeriv ℝ k (fun q => P q * Q q) p‖ ≤
      (3 * (n : ℝ)) ^ k * (∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) * R ^ (2 * n) := by
    refine le_trans (norm_iteratedFDeriv_mul_le hPcd hQcd p (WithTop.coe_le_coe.mpr le_top)) ?_
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, (2 * (j : ℝ) + R) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i P p‖ * ‖iteratedFDeriv ℝ (k - i) Q p‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((n : ℝ) ^ i * ∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) *
          ((2 * (n : ℝ)) ^ (k - i) * R ^ (2 * n)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i P p‖ ≤
          (k.choose i : ℝ) * ((n : ℝ) ^ i * ∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) :=
        mul_le_mul_of_nonneg_left (hPbd i p) (Nat.cast_nonneg _)
      exact mul_le_mul h1 (hQbd (k - i) p) (norm_nonneg _) (by positivity)
    refine le_trans hsum ?_
    have hbin : (3 * (n : ℝ)) ^ k =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (n : ℝ) ^ i * (2 * (n : ℝ)) ^ (k - i) := by
      rw [show (3 * (n : ℝ)) = (n : ℝ) + 2 * (n : ℝ) by ring, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hbin, Finset.sum_mul, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  have hinv_nn : 0 ≤ (((2 * n).factorial : ℝ)⁻¹) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hPQ hinv_nn
  have h2 := prod_div_double_factorial_le hR n
  have hn2 : (n : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h3nk : (3 * (n : ℝ)) ^ k ≤ 3 ^ k * (2 ^ k) ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn2 k) (by positivity)
  calc (((2 * n).factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ k (fun q => P q * Q q) p‖
      ≤ (((2 * n).factorial : ℝ)⁻¹) *
          ((3 * (n : ℝ)) ^ k * (∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) * R ^ (2 * n)) := h1
    _ = (3 * (n : ℝ)) ^ k * ((∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) / ((2 * n).factorial : ℝ)) *
          R ^ (2 * n) := by ring
    _ ≤ (3 ^ k * (2 ^ k) ^ n) * ((R + 1) ^ n / (n.factorial : ℝ)) * R ^ (2 * n) := by
        have h2' : (3 * (n : ℝ)) ^ k *
            ((∏ j ∈ Finset.range n, (2 * (j : ℝ) + R)) / ((2 * n).factorial : ℝ)) ≤
            (3 ^ k * (2 ^ k) ^ n) * ((R + 1) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul h3nk h2 (div_nonneg (Finset.prod_nonneg fun j _ => by positivity)
            (Nat.cast_nonneg _)) (by positivity)
        exact mul_le_mul_of_nonneg_right h2' (by positivity)
    _ = 3 ^ k * (2 ^ k * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]; ring

/-- The explicit Kummer function `K_σ(x) = ∑_{n=0}^∞ c_n(σ) x^{2n}`. -/
noncomputable def kummerK (σ x : ℝ) : ℝ :=
  ∑' n : ℕ, kummerCoeff σ n * x ^ (2 * n)

/-- Its spatial derivative `K'_σ(x) = ∑_{n=0}^∞ c_{n+1}(σ) (2n+2) x^{2n+1}`. -/
noncomputable def kummerK' (σ x : ℝ) : ℝ :=
  ∑' n : ℕ, kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) * x ^ (2 * n + 1)

/-- `kummerK` composed with `(R sin u, R sin v)` is globally `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_kummerK_sin {R : ℝ} (hR : 0 ≤ R) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kummerK (R * Real.sin p.1) (R * Real.sin p.2)) := by
  refine contDiff_tsum (v := fun k n => 3 ^ k * (2 ^ k * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ))
    ?_ ?_ ?_
  · intro n
    have hP : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => kummerCoeff (R * Real.sin q.1) n) := by
      unfold kummerCoeff
      exact (contDiff_prod fun j _ =>
        contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).div_const _
    exact hP.mul ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).pow (2 * n))
  · intro k _
    have hs := (Real.summable_pow_div_factorial (2 ^ k * (R + 1) * R ^ 2)).mul_left ((3 : ℝ) ^ k)
    refine hs.congr fun n => ?_
    ring
  · intro k n p _
    exact norm_iteratedFDeriv_kummerTerm_sin_le hR n k p

/-- **Joint `C^∞` smoothness of `kummerK`** on all of `ℝ × ℝ`. -/
theorem contDiff_kummerK : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kummerK p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨R, hRpos, hR1, hR2⟩ : ∃ R : ℝ, 0 < R ∧ |p₀.1| < R ∧ |p₀.2| < R :=
    ⟨max |p₀.1| |p₀.2| + 1, by positivity, by linarith [le_max_left |p₀.1| |p₀.2|],
      by linarith [le_max_right |p₀.1| |p₀.2|]⟩
  have h1 : |p₀.1 / R| < 1 := by
    rw [abs_div, abs_of_pos hRpos, div_lt_one hRpos]; exact hR1
  have h2 : |p₀.2 / R| < 1 := by
    rw [abs_div, abs_of_pos hRpos, div_lt_one hRpos]; exact hR2
  have harc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.arcsin (p.1 / R)) p₀ := by
    have ha : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin (p₀.1 / R) :=
      Real.contDiffAt_arcsin (by linarith [(abs_lt.mp h1).1]) (by linarith [(abs_lt.mp h1).2])
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 / R) p₀ := contDiffAt_fst.div_const R
    exact (ha.comp p₀ hg : ContDiffAt ℝ (⊤ : ℕ∞) (Real.arcsin ∘ fun p : ℝ × ℝ => p.1 / R) p₀)
  have harc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.arcsin (p.2 / R)) p₀ := by
    have ha : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin (p₀.2 / R) :=
      Real.contDiffAt_arcsin (by linarith [(abs_lt.mp h2).1]) (by linarith [(abs_lt.mp h2).2])
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 / R) p₀ := contDiffAt_snd.div_const R
    exact (ha.comp p₀ hg : ContDiffAt ℝ (⊤ : ℕ∞) (Real.arcsin ∘ fun p : ℝ × ℝ => p.2 / R) p₀)
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => kummerK (R * Real.sin (Real.arcsin (p.1 / R)))
        (R * Real.sin (Real.arcsin (p.2 / R)))) p₀ :=
    ((contDiff_kummerK_sin hRpos.le).contDiffAt.comp p₀ (harc1.prodMk harc2) :
      ContDiffAt ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × ℝ => kummerK (R * Real.sin q.1) (R * Real.sin q.2)) ∘
          fun p : ℝ × ℝ => (Real.arcsin (p.1 / R), Real.arcsin (p.2 / R))) p₀)
  refine hcomp.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p.1 / R ∈ Icc (-1 : ℝ) 1 := by
    have hopen : IsOpen {p : ℝ × ℝ | |p.1 / R| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.div_const R)) continuous_const
    filter_upwards [hopen.mem_nhds h1] with p hp
    exact ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
  have hev2 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p.2 / R ∈ Icc (-1 : ℝ) 1 := by
    have hopen : IsOpen {p : ℝ × ℝ | |p.2 / R| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.div_const R)) continuous_const
    filter_upwards [hopen.mem_nhds h2] with p hp
    exact ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
  filter_upwards [hev1, hev2] with p hp1 hp2
  rw [Real.sin_arcsin hp1.1 hp1.2, Real.sin_arcsin hp2.1 hp2.2,
    mul_div_cancel₀ _ hRpos.ne', mul_div_cancel₀ _ hRpos.ne']

/-! ### `kummerK` solves the cold scalar IVP for every `σ` -/

lemma summable_kummerK_term (σ x : ℝ) : Summable (fun n : ℕ => kummerCoeff σ n * x ^ (2 * n)) := by
  set R := max |σ| |x| + 1
  have hR : 0 ≤ R := by positivity
  refine Summable.of_norm_bounded (g := fun n => ((R + 1) * R ^ 2) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 := abs_kummerCoeff_le (σ := σ) (R := R) (by linarith [le_max_left |σ| |x|]) n
  have h2 : |x| ^ (2 * n) ≤ R ^ (2 * n) :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [le_max_right |σ| |x|]) _
  calc |kummerCoeff σ n| * |x| ^ (2 * n)
      ≤ ((R + 1) ^ n / (n.factorial : ℝ)) * R ^ (2 * n) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 n]; ring

lemma summable_kummerK'_term (σ x : ℝ) :
    Summable (fun n : ℕ => kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) * x ^ (2 * n + 1)) := by
  set R := max |σ| |x| + 1
  have hR : 0 ≤ R := by positivity
  refine Summable.of_norm_bounded
    (g := fun n => (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ))
    ((Real.summable_pow_div_factorial (2 * (R + 1) * R ^ 2)).mul_left (2 * R * (R + 1)) |>.congr
      fun n => by ring)
    fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n + 1 : ℝ)),
    abs_pow]
  have h1 := abs_kummerCoeff_le (σ := σ) (R := R) (by linarith [le_max_left |σ| |x|]) (n + 1)
  have h2 : |x| ^ (2 * n + 1) ≤ R ^ (2 * n + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [le_max_right |σ| |x|]) _
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1' : |kummerCoeff σ (n + 1)| * (2 * (n + 1 : ℝ)) ≤
      2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ) := by
    calc |kummerCoeff σ (n + 1)| * (2 * (n + 1 : ℝ))
        ≤ ((R + 1) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (2 * (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ) := by
          rw [hfac]
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc |kummerCoeff σ (n + 1)| * (2 * (n + 1 : ℝ)) * |x| ^ (2 * n + 1)
      ≤ (2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ)) * R ^ (2 * n + 1) :=
        mul_le_mul h1' h2 (by positivity) (by positivity)
    _ ≤ (2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ)) * R ^ (2 * n + 1) * 2 ^ n :=
        le_mul_of_one_le_right (by positivity) h2n
    _ = (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [pow_succ, pow_succ, mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]; ring

lemma kummerK_deriv_term_bound {σ x R : ℝ} (hR1 : 1 ≤ R) (hRσ : |σ| ≤ R) (hxR : |x| ≤ R)
    (n : ℕ) :
    ‖kummerCoeff σ n * (2 * (n : ℝ)) * x ^ (2 * n - 1)‖ ≤
      (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
  have hRpos : 0 < R := by linarith
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, norm_zero]
    positivity
  | succ n =>
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ)), abs_pow]
    push_cast
    have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [hsub]
    have h1 := abs_kummerCoeff_le hRσ (n + 1)
    have h2 : |x| ^ (2 * n + 1) ≤ R ^ (2 * n + 1) := pow_le_pow_left₀ (abs_nonneg _) hxR _
    have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1' : |kummerCoeff σ (n + 1)| * (2 * (n + 1 : ℝ)) ≤
        2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ) := by
      calc |kummerCoeff σ (n + 1)| * (2 * (n + 1 : ℝ))
          ≤ ((R + 1) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (2 * (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ) := by
            rw [hfac]
            have hne : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    have hstep : (2 * (R + 1) ^ (n + 1) / (n.factorial : ℝ)) * R ^ (2 * n + 1) ≤
        (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hn1 : (n + 1 : ℝ) ≤ 2 ^ (n + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      have hRp1 : 1 ≤ R + 1 := by linarith
      have hR2 : 1 ≤ R ^ 2 := by nlinarith
      rw [hfac]
      have hdenom : 0 < (n + 1 : ℝ) * (n.factorial : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) hdenom]
      have heq1 : 2 * (R + 1) ^ (n + 1) * R ^ (2 * n + 1) * ((n + 1 : ℝ) * (n.factorial : ℝ)) =
          (2 * R * (R + 1)) * ((R + 1) ^ n * R ^ (2 * n)) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
        rw [pow_succ (R + 1) n, pow_succ R (2 * n)]; ring
      have heq2 : 2 * R * (R + 1) * (2 * (R + 1) * R ^ 2) ^ (n + 1) * (n.factorial : ℝ) =
          (2 * R * (R + 1)) * ((R + 1) ^ n * R ^ (2 * n)) *
            (2 ^ (n + 1) * (R + 1) * R ^ 2) * (n.factorial : ℝ) := by
        rw [mul_pow, mul_pow, pow_succ (R + 1) n, pow_succ (R ^ 2) n, ← pow_mul, mul_comm 2 n]
        ring
      rw [heq1, heq2]
      have hcmp : (n + 1 : ℝ) ≤ 2 ^ (n + 1) * (R + 1) * R ^ 2 := by
        have : (1 : ℝ) ≤ (R + 1) * R ^ 2 := by nlinarith
        nlinarith
      have hfacnn : 0 ≤ (2 * R * (R + 1)) * ((R + 1) ^ n * R ^ (2 * n)) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp hfacnn)
        (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul h1' h2 (by positivity) (by positivity)) hstep

lemma hasDerivAt_kummerK (σ x₀ : ℝ) : HasDerivAt (kummerK σ) (kummerK' σ x₀) x₀ := by
  obtain ⟨R, hR1, hRσ, hRx₀⟩ : ∃ R : ℝ, 1 ≤ R ∧ |σ| ≤ R ∧ |x₀| + 1 ≤ R :=
    ⟨max |σ| |x₀| + 1, by linarith [le_max_left |σ| |x₀|, abs_nonneg σ],
      by linarith [le_max_left |σ| |x₀|], by linarith [le_max_right |σ| |x₀|]⟩
  have hhas : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x => kummerCoeff σ n * x ^ (2 * n))
      (kummerCoeff σ n * (2 * (n : ℝ)) * x ^ (2 * n - 1)) x := by
    intro n x
    cases n with
    | zero =>
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const x _
    | succ n =>
      have hp := (hasDerivAt_pow (2 * (n + 1)) x).const_mul (kummerCoeff σ (n + 1))
      refine hp.congr_deriv ?_
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      push_cast; rw [hsub]; ring
  have hbound : ∀ n, ∀ x ∈ Metric.ball x₀ 1,
      ‖kummerCoeff σ n * (2 * (n : ℝ)) * x ^ (2 * n - 1)‖ ≤
        (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
    intro n x hx
    have hxR : |x| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    exact kummerK_deriv_term_bound hR1 hRσ hxR n
  have hsum : Summable (fun n => (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ)) :=
    ((Real.summable_pow_div_factorial (2 * (R + 1) * R ^ 2)).mul_left (2 * R * (R + 1))).congr
      fun n => by ring
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => kummerCoeff σ n * x ^ (2 * n))
    (g' := fun n x => kummerCoeff σ n * (2 * (n : ℝ)) * x ^ (2 * n - 1))
    (u := fun n => (2 * R * (R + 1)) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ))
    hsum Metric.isOpen_ball (convex_ball x₀ 1).isPreconnected
    (fun n x _ => hhas n x) hbound (Metric.mem_ball_self zero_lt_one)
    (summable_kummerK_term σ x₀) (Metric.mem_ball_self zero_lt_one)
  change HasDerivAt (fun x => ∑' n, kummerCoeff σ n * x ^ (2 * n)) (kummerK' σ x₀) x₀
  refine hd.congr_deriv ?_
  have hs' : Summable (fun n => kummerCoeff σ n * (2 * (n : ℝ)) * x₀ ^ (2 * n - 1)) :=
    Summable.of_norm_bounded hsum fun n => hbound n x₀ (Metric.mem_ball_self zero_lt_one)
  rw [hs'.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  unfold kummerK'
  congr 1; ext n
  have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  push_cast; rw [hsub]

lemma kummerK'_deriv_term_bound {σ x R : ℝ} (hR0 : 0 ≤ R) (hRσ : |σ| ≤ R) (hxR : |x| ≤ R)
    (n : ℕ) :
    ‖(2 * (n : ℝ) - σ) * kummerCoeff σ n * x ^ (2 * n)‖ ≤
      (2 + R) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  have h1 := abs_kummerCoeff_le hRσ n
  have h2 : |x| ^ (2 * n) ≤ R ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg _) hxR _
  have h3 : |2 * (n : ℝ) - σ| ≤ (2 + R) * 2 ^ n := by
    have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc |2 * (n : ℝ) - σ| ≤ |2 * (n : ℝ)| + |σ| := abs_sub _ _
      _ = 2 * (n : ℝ) + |σ| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 2 * 2 ^ n + R * 2 ^ n := by nlinarith
      _ = (2 + R) * 2 ^ n := by ring
  calc |2 * (n : ℝ) - σ| * |kummerCoeff σ n| * |x| ^ (2 * n)
      ≤ ((2 + R) * 2 ^ n) * ((R + 1) ^ n / (n.factorial : ℝ)) * R ^ (2 * n) := by
        have h12 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
        exact mul_le_mul h12 h2 (by positivity) (by positivity)
    _ = (2 + R) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]; ring

lemma hasDerivAt_kummerK' (σ x₀ : ℝ) :
    HasDerivAt (kummerK' σ) (x₀ * kummerK' σ x₀ - σ * kummerK σ x₀) x₀ := by
  obtain ⟨R, hR0, hRσ, hRx₀⟩ : ∃ R : ℝ, 0 ≤ R ∧ |σ| ≤ R ∧ |x₀| + 1 ≤ R :=
    ⟨max |σ| |x₀| + 1, by positivity, by linarith [le_max_left |σ| |x₀|],
      by linarith [le_max_right |σ| |x₀|]⟩
  have hhas : ∀ (n : ℕ) (x : ℝ),
      HasDerivAt (fun x => kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) * x ^ (2 * n + 1))
        ((2 * (n : ℝ) - σ) * kummerCoeff σ n * x ^ (2 * n)) x := by
    intro n x
    have hp := (hasDerivAt_pow (2 * n + 1) x).const_mul (kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)))
    refine hp.congr_deriv ?_
    rw [kummerCoeff_succ]
    have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
  have hbound : ∀ (n : ℕ), ∀ x ∈ Metric.ball x₀ 1,
      ‖(2 * (n : ℝ) - σ) * kummerCoeff σ n * x ^ (2 * n)‖ ≤
        (2 + R) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
    intro n x hx
    have hxR : |x| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    exact kummerK'_deriv_term_bound hR0 hRσ hxR n
  have hsum : Summable (fun n : ℕ => (2 + R) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ)) :=
    ((Real.summable_pow_div_factorial (2 * (R + 1) * R ^ 2)).mul_left (2 + R)).congr fun n => by ring
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) x => kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) * x ^ (2 * n + 1))
    (g' := fun (n : ℕ) x => (2 * (n : ℝ) - σ) * kummerCoeff σ n * x ^ (2 * n))
    (u := fun n : ℕ => (2 + R) * (2 * (R + 1) * R ^ 2) ^ n / (n.factorial : ℝ))
    hsum Metric.isOpen_ball (convex_ball x₀ 1).isPreconnected
    (fun n x _ => hhas n x) hbound (Metric.mem_ball_self zero_lt_one)
    (summable_kummerK'_term σ x₀) (Metric.mem_ball_self zero_lt_one)
  change HasDerivAt (fun x => ∑' n, kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) * x ^ (2 * n + 1))
    (x₀ * kummerK' σ x₀ - σ * kummerK σ x₀) x₀
  refine hd.congr_deriv ?_
  have hsA : Summable (fun n : ℕ => 2 * (n : ℝ) * kummerCoeff σ n * x₀ ^ (2 * n)) := by
    have hsh : Summable (fun n : ℕ => x₀ * (kummerCoeff σ (n + 1) * (2 * (n + 1 : ℝ)) *
        x₀ ^ (2 * n + 1))) := (summable_kummerK'_term σ x₀).mul_left x₀
    rw [← summable_nat_add_iff 1]
    refine hsh.congr fun n => ?_
    push_cast
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    ring
  have hsB : Summable (fun n : ℕ => σ * (kummerCoeff σ n * x₀ ^ (2 * n))) :=
    (summable_kummerK_term σ x₀).mul_left σ
  have heq_f' : (fun n : ℕ => (2 * (n : ℝ) - σ) * kummerCoeff σ n * x₀ ^ (2 * n)) =
      fun n : ℕ => 2 * (n : ℝ) * kummerCoeff σ n * x₀ ^ (2 * n) -
        σ * (kummerCoeff σ n * x₀ ^ (2 * n)) := by
    ext n; ring
  rw [heq_f', hsA.tsum_sub hsB, tsum_mul_left, hsA.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  have htsumA : (∑' n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) * kummerCoeff σ (n + 1) * x₀ ^ (2 * (n + 1))) =
      x₀ * kummerK' σ x₀ := by
    unfold kummerK'
    rw [← tsum_mul_left]
    congr 1; ext n
    push_cast
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    ring
  rw [htsumA]
  simp only [kummerK]

/-- `kummerK σ` solves the cold scalar IVP `ColdSol σ` for every `σ ∈ ℝ`. -/
theorem coldSol_kummerK (σ : ℝ) : ColdSol σ (kummerK σ) (kummerK' σ) where
  hK := fun x _ => hasDerivAt_kummerK σ x
  hK' := fun x _ => hasDerivAt_kummerK' σ x
  init := by
    unfold kummerK
    rw [(summable_kummerK_term σ 0).tsum_eq_zero_add]
    simp [kummerCoeff_zero]
  init' := by
    unfold kummerK'
    simp

/-- Joint `C^∞` smoothness of `kummerK'` on all of `ℝ × ℝ`. -/
theorem contDiff_kummerK' : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kummerK' p.1 p.2) := by
  let F : ℝ × ℝ → ℝ := fun q => kummerK q.1 q.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_kummerK
  have heq : (fun p : ℝ × ℝ => kummerK' p.1 p.2) = fun p => fderiv ℝ F p (0, 1) := by
    ext p
    have hdF : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) :=
      (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hinr : HasFDerivAt (fun x : ℝ => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h1 : HasFDerivAt (F ∘ fun x : ℝ => (p.1, x))
        (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 := hdF.comp p.2 hinr
    have h2 : HasFDerivAt (F ∘ fun x : ℝ => (p.1, x))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (kummerK' p.1 p.2)) p.2 :=
      (hasDerivAt_kummerK p.1 p.2).hasFDerivAt
    have h := congrArg (fun L => L 1) (h1.unique h2)
    simpa using h.symm
  rw [heq]
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact hfd.clm_apply contDiff_const

/-! ### Identification with any `ColdFamily`, smoothness of `b(σ)` and `σ(b)` -/

section ColdFamilySmooth

variable {K K' : ℝ → ℝ → ℝ}

/-- Every `ColdFamily` agrees with the explicit Kummer series `kummerK` on `(0, ∞) × [0, ∞)`. -/
theorem coldFamily_eq_kummerK (hF : ColdFamily K K') {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    K σ x = kummerK σ x :=
  ColdSol.cold_unique (hF σ hσ) (coldSol_kummerK σ) x hx

/-- Every `ColdFamily`'s derivative `K'` agrees with `kummerK'` on `(0, ∞) × [0, ∞)`. -/
theorem coldFamily_eq_kummerK' (hF : ColdFamily K K') {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    K' σ x = kummerK' σ x := by
  have h1 : HasDerivWithinAt (K σ) (K' σ x) (Ici 0) x := ((hF σ hσ).hK x hx).hasDerivWithinAt
  have h2 : HasDerivWithinAt (kummerK σ) (kummerK' σ x) (Ici 0) x :=
    ((coldSol_kummerK σ).hK x hx).hasDerivWithinAt
  have heq : EqOn (K σ) (kummerK σ) (Ici 0) := fun t ht => coldFamily_eq_kummerK hF hσ ht
  have h1' : HasDerivWithinAt (K σ) (kummerK' σ x) (Ici 0) x := h2.congr heq (heq hx)
  rw [← h1.derivWithin (uniqueDiffOn_Ici 0 x hx), h1'.derivWithin (uniqueDiffOn_Ici 0 x hx)]

/-- Joint `C^∞` smoothness of `(σ, x) ↦ K σ x` at every `(σ, x)` with `σ > 0` and `x > 0`. -/
theorem contDiffAt_K_joint (hF : ColdFamily K K') {σ₀ x₀ : ℝ} (hσ₀ : 0 < σ₀) (hx₀ : 0 < x₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K p.1 p.2) (σ₀, x₀) := by
  refine contDiff_kummerK.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2}) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  filter_upwards [hopen.mem_nhds ⟨hσ₀, hx₀⟩] with p hp
  exact coldFamily_eq_kummerK hF hp.1 hp.2.le

/-- Joint `C^∞` smoothness of `(σ, x) ↦ K' σ x` at every `(σ, x)` with `σ > 0` and `x > 0`. -/
theorem contDiffAt_K'_joint (hF : ColdFamily K K') {σ₀ x₀ : ℝ} (hσ₀ : 0 < σ₀) (hx₀ : 0 < x₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K' p.1 p.2) (σ₀, x₀) := by
  refine contDiff_kummerK'.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2}) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  filter_upwards [hopen.mem_nhds ⟨hσ₀, hx₀⟩] with p hp
  exact coldFamily_eq_kummerK' hF hp.1 hp.2.le

/-- **Smoothness of `σ ↦ b(σ)`** at every `σ₀ > 0` via the implicit function theorem. -/
theorem contDiffAt_firstZero (hF : ColdFamily K K') {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun σ => firstZero (K σ)) σ₀ := by
  set b₀ := firstZero (K σ₀) with hb₀def
  have hb₀ : IsFirstZero (K σ₀) b₀ := hF.isFirstZero hσ₀
  have hFcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K p.1 p.2) (σ₀, b₀) :=
    contDiffAt_K_joint hF hσ₀ hb₀.1
  have hk₀ : K' σ₀ b₀ < 0 := ((hF σ₀ hσ₀).cold_signs hσ₀ hb₀).2
  -- Compute the partial derivative in the second variable: `v ↦ K' σ₀ b₀ * v`.
  have hpart : HasFDerivAt (fun x => K σ₀ x) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (K' σ₀ b₀)) b₀ :=
    ((hF σ₀ hσ₀).hK b₀ hb₀.1.le).hasFDerivAt
  have hcomp : HasFDerivAt (fun x => K σ₀ x)
      (fderiv ℝ (fun p : ℝ × ℝ => K p.1 p.2) (σ₀, b₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) b₀ := by
    have hinr : HasFDerivAt (fun x : ℝ => (σ₀, x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) b₀ :=
      (hasFDerivAt_const σ₀ b₀).prodMk (hasFDerivAt_id b₀)
    exact (hFcd.differentiableAt (by simp)).hasFDerivAt.comp b₀ hinr
  have hderiv_eq : fderiv ℝ (fun p : ℝ × ℝ => K p.1 p.2) (σ₀, b₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (K' σ₀ b₀) := hcomp.unique hpart
  have hinv : (fderiv ℝ (fun p : ℝ × ℝ => K p.1 p.2) (σ₀, b₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hderiv_eq]
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (K' σ₀ b₀))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (K' σ₀ b₀)⁻¹)
      (fun x => by simp [hk₀.ne]) (fun x => by simp [hk₀.ne]), rfl⟩
  -- Apply `ContDiffAt.implicitFunction` at `(σ₀, b₀)`.
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hFcd.implicitFunction htop hinv with hψdef
  have hψcd : ContDiffAt ℝ (⊤ : ℕ∞) ψ σ₀ := hFcd.contDiffAt_implicitFunction htop hinv
  have hiff := hFcd.eventually_apply_eq_iff_implicitFunction htop hinv
  have hcont_b : Tendsto (fun σ => (σ, firstZero (K σ))) (𝓝 σ₀) (𝓝 (σ₀, b₀)) :=
    tendsto_id.prodMk_nhds (hF.continuousAt_firstZero hσ₀)
  refine hψcd.congr_of_eventuallyEq ?_
  filter_upwards [hcont_b.eventually hiff, lt_mem_nhds hσ₀] with σ hσiff hσpos
  have hKσ : K σ (firstZero (K σ)) = 0 := (hF.isFirstZero hσpos).2.1
  exact (hσiff.mp (by rw [hKσ, hb₀.2.1])).symm

/-- **`b : (0, ∞) → (0, ∞)` is `C^∞`.** -/
theorem contDiffOn_firstZero_Ioi (hF : ColdFamily K K') :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun σ => firstZero (K σ)) (Ioi 0) :=
  fun _ hσ => (contDiffAt_firstZero hF hσ).contDiffWithinAt

/-- **`b : (0, 2] → [1, ∞)` is `C^∞`** (Lemma `coldv3:firstzero`). -/
theorem contDiffOn_firstZero (hF : ColdFamily K K') :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun σ => firstZero (K σ)) (Ioc 0 2) :=
  (contDiffOn_firstZero_Ioi hF).mono Ioc_subset_Ioi_self

/-- Continuity of `σ(b) = sigmaOf K b` within `[1, ∞)` at every `b ≥ 1` (including `b = 1`). -/
theorem continuousWithinAt_sigmaOf (hF : ColdFamily K K') {b₀ : ℝ} (hb₀ : 1 ≤ b₀) :
    ContinuousWithinAt (ColdFamily.sigmaOf K) (Ici 1) b₀ := by
  obtain ⟨hbij, hanti⟩ := hF.firstZero_bijOn
  have hspec : ∀ y, 1 ≤ y → ColdFamily.sigmaOf K y ∈ Ioc 0 2 ∧
      firstZero (K (ColdFamily.sigmaOf K y)) = y := fun y hy => hF.sigmaOf_spec hy
  obtain ⟨⟨hσ0, hσ2⟩, hby⟩ := hspec b₀ hb₀
  set σ₀ := ColdFamily.sigmaOf K b₀ with hσ₀def
  have hσanti : ∀ z₁ z₂, 1 ≤ z₁ → z₁ < z₂ →
      ColdFamily.sigmaOf K z₂ < ColdFamily.sigmaOf K z₁ := by
    intro z₁ z₂ hz₁ h12
    obtain ⟨hm₁, hb₁⟩ := hspec z₁ hz₁
    obtain ⟨hm₂, hb₂⟩ := hspec z₂ (by linarith)
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have : firstZero (K (ColdFamily.sigmaOf K z₁)) = firstZero (K (ColdFamily.sigmaOf K z₂)) := by
        rw [heq]
      rw [hb₁, hb₂] at this; linarith
    · have := hanti hm₁ hm₂ hlt
      simp only at this; rw [hb₁, hb₂] at this; linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set ε' := min ε (σ₀ / 2) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hm1 : σ₀ - ε' ∈ Ioc (0 : ℝ) 2 := ⟨by linarith [min_le_right ε (σ₀ / 2)], by linarith⟩
  have hyP : b₀ < firstZero (K (σ₀ - ε')) := by
    have := hanti hm1 ⟨hσ0, hσ2⟩ (by linarith : σ₀ - ε' < σ₀)
    simp only at this; rw [hby] at this; exact this
  have hinv1 : ColdFamily.sigmaOf K (firstZero (K (σ₀ - ε'))) = σ₀ - ε' :=
    hbij.injOn (hspec _ (hbij.mapsTo hm1)).1 hm1 (hspec _ (hbij.mapsTo hm1)).2
  rcases hb₀.eq_or_lt with rfl | hb0gt
  · -- Endpoint `b₀ = 1` (`σ₀ = 2`): only values `y ≥ 1` occur in `Ici 1`.
    have hσ0_eq : σ₀ = 2 := by
      have hb2 : firstZero (K 2) = 1 :=
        ColdSol.cold_b_two (hF 2 two_pos) (hF.isFirstZero two_pos)
      exact hbij.injOn ⟨hσ0, hσ2⟩ ⟨two_pos, le_rfl⟩ (by rw [hby, hb2])
    refine ⟨firstZero (K (σ₀ - ε')) - 1, by linarith, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hyhi : y < firstZero (K (σ₀ - ε')) := by linarith [(abs_lt.mp hdist).2]
    have hlo : σ₀ - ε' < ColdFamily.sigmaOf K y := by
      have := hσanti y _ hy hyhi; rwa [hinv1] at this
    have hhi : ColdFamily.sigmaOf K y ≤ σ₀ := by
      rw [hσ0_eq]; exact (hspec y hy).1.2
    rw [abs_lt]
    constructor <;> linarith [min_le_left ε (σ₀ / 2)]
  · -- Interior `b₀ > 1` (`σ₀ < 2`).
    have hσ2lt : σ₀ < 2 := by
      have hb2 : firstZero (K 2) = 1 :=
        ColdSol.cold_b_two (hF 2 two_pos) (hF.isFirstZero two_pos)
      rcases hσ2.eq_or_lt with heq | hlt
      · rw [heq, hb2] at hby; linarith
      · exact hlt
    set ε'' := min ε' ((2 - σ₀) / 2) with hε''def
    have hε''0 : 0 < ε'' := lt_min hε'0 (by linarith)
    have hm1' : σ₀ - ε'' ∈ Ioc (0 : ℝ) 2 :=
      ⟨by linarith [min_le_left ε' ((2 - σ₀) / 2), min_le_right ε (σ₀ / 2)], by linarith⟩
    have hm2' : σ₀ + ε'' ∈ Ioc (0 : ℝ) 2 :=
      ⟨by linarith, by linarith [min_le_right ε' ((2 - σ₀) / 2)]⟩
    have hyP' : b₀ < firstZero (K (σ₀ - ε'')) := by
      have := hanti hm1' ⟨hσ0, hσ2⟩ (by linarith : σ₀ - ε'' < σ₀)
      simp only at this; rw [hby] at this; exact this
    have hyM' : firstZero (K (σ₀ + ε'')) < b₀ := by
      have := hanti ⟨hσ0, hσ2⟩ hm2' (by linarith : σ₀ < σ₀ + ε'')
      simp only at this; rw [hby] at this; exact this
    have hinv1' : ColdFamily.sigmaOf K (firstZero (K (σ₀ - ε''))) = σ₀ - ε'' :=
      hbij.injOn (hspec _ (hbij.mapsTo hm1')).1 hm1' (hspec _ (hbij.mapsTo hm1')).2
    have hinv2' : ColdFamily.sigmaOf K (firstZero (K (σ₀ + ε''))) = σ₀ + ε'' :=
      hbij.injOn (hspec _ (hbij.mapsTo hm2')).1 hm2' (hspec _ (hbij.mapsTo hm2')).2
    refine ⟨min (firstZero (K (σ₀ - ε'')) - b₀) (b₀ - firstZero (K (σ₀ + ε''))),
      lt_min (by linarith) (by linarith), fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hlo : σ₀ - ε'' < ColdFamily.sigmaOf K y := by
      have := hσanti y (firstZero (K (σ₀ - ε''))) hy (by linarith [(abs_lt.mp h1).2])
      rwa [hinv1'] at this
    have hhi : ColdFamily.sigmaOf K y < σ₀ + ε'' := by
      have := hσanti (firstZero (K (σ₀ + ε''))) y (hbij.mapsTo hm2') (by linarith [(abs_lt.mp h2).1])
      rwa [hinv2'] at this
    rw [abs_lt]
    constructor <;> linarith [min_le_left ε' ((2 - σ₀) / 2), min_le_left ε (σ₀ / 2)]

/-- Near every `b₀ ≥ 1`, `sigmaOf K` agrees on `Ici 1` with a `C^∞` function having the paper's
derivative `-m(b₀) k(b₀)² / I₂(b₀)` at `b₀`. -/
lemma exists_smooth_local_sigmaOf (hF : ColdFamily K K') {b₀ : ℝ} (hb₀ : 1 ≤ b₀) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) g b₀ ∧
      HasDerivAt g (-(exp (-b₀ ^ 2 / 2) * (-K' (ColdFamily.sigmaOf K b₀) b₀) ^ 2) /
        ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K (ColdFamily.sigmaOf K b₀) x ^ 2) b₀ ∧
      ColdFamily.sigmaOf K =ᶠ[𝓝[Ici 1] b₀] g := by
  obtain ⟨⟨hσ0, _⟩, hby⟩ := hF.sigmaOf_spec hb₀
  set σ₀ := ColdFamily.sigmaOf K b₀ with hσ₀def
  have hbcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun σ => firstZero (K σ)) σ₀ := contDiffAt_firstZero hF hσ0
  have hbd : HasDerivAt (fun σ => firstZero (K σ))
      (-(∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x ^ 2) /
        (exp (-b₀ ^ 2 / 2) * K' σ₀ b₀ ^ 2)) σ₀ := by
    have := hF.hasDerivAt_firstZero hσ0
    rwa [hby] at this
  set d₀ : ℝ := -(∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x ^ 2) /
      (exp (-b₀ ^ 2 / 2) * K' σ₀ b₀ ^ 2) with hd₀def
  have hsol := hF σ₀ hσ0
  have hbz : IsFirstZero (K σ₀) b₀ := by
    convert hF.isFirstZero hσ0
    exact hby.symm
  have hk : K' σ₀ b₀ < 0 := (hsol.cold_signs hσ0 hbz).2
  have hI₂ : 0 < ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x ^ 2 := by
    obtain ⟨hy0, -, hpos⟩ := hbz
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hy0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy0.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn b₀).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)
  have hd₀_ne : d₀ ≠ 0 :=
    div_ne_zero (by linarith) (mul_ne_zero (exp_pos _).ne' (pow_ne_zero 2 hk.ne))
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀⁻¹)
    (fun x => by simp [hd₀_ne]) (fun x => by simp [hd₀_ne])
  have hfd : HasFDerivAt (fun σ => firstZero (K σ)) (L : ℝ →L[ℝ] ℝ) σ₀ := hbd.hasFDerivAt
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  set g := hbcd.localInverse hfd htop with hgdef
  have hgcd : ContDiffAt ℝ (⊤ : ℕ∞) g b₀ := by
    simpa only [hby] using hbcd.to_localInverse hfd htop
  have hgd : HasDerivAt g d₀⁻¹ b₀ := by
    have hs := (hbcd.hasStrictFDerivAt hfd htop).to_localInverse
    rw [hby] at hs
    exact hs.hasFDerivAt.hasDerivAt.congr_deriv (by simp [L])
  have heq : ColdFamily.sigmaOf K =ᶠ[𝓝[Ici 1] b₀] g := by
    have hleft := (hbcd.hasStrictFDerivAt hfd htop).eventually_left_inverse
    have hcont := continuousWithinAt_sigmaOf hF hb₀
    filter_upwards [hcont.eventually hleft, self_mem_nhdsWithin] with y hy hy1
    have hby' : firstZero (K (ColdFamily.sigmaOf K y)) = y := (hF.sigmaOf_spec hy1).2
    simpa only [hgdef, ContDiffAt.localInverse, hby'] using hy.symm
  refine ⟨g, hgcd, ?_, heq⟩
  refine hgd.congr_deriv ?_
  rw [hd₀def, inv_div, neg_div, div_neg, neg_sq, neg_div]

/-- **`σ = sigmaOf K : [1, ∞) → (0, 2]` is `C^∞`** (Lemma `coldv3:firstzero`). -/
theorem contDiffOn_sigmaOf (hF : ColdFamily K K') :
    ContDiffOn ℝ (⊤ : ℕ∞) (ColdFamily.sigmaOf K) (Ici 1) := by
  intro b hb
  obtain ⟨g, hgcd, _, heq⟩ := exists_smooth_local_sigmaOf hF hb
  exact hgcd.contDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hb)

/-- **Formula `coldv3:shape` for every `b ≥ 1`** (including `b = 1`):
`σ'(b) = -m(b) k(b)² / I₂(b)`. -/
theorem hasDerivWithinAt_sigmaOf (hF : ColdFamily K K') {b : ℝ} (hb : 1 ≤ b) :
    HasDerivWithinAt (ColdFamily.sigmaOf K)
      (-(exp (-b ^ 2 / 2) * (-K' (ColdFamily.sigmaOf K b) b) ^ 2) /
        ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K (ColdFamily.sigmaOf K b) x ^ 2)
      (Ici 1) b := by
  obtain ⟨g, _, hgd, heq⟩ := exists_smooth_local_sigmaOf hF hb
  exact hgd.hasDerivWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hb)

/-- **Second formula of `coldv3:shape` for every `b ≥ 1`** (including `b = 1`):
`σ'(b) / σ(b) = -k(b) J_b(b) / I₂(b)`. -/
theorem shape_log_ge_one (hF : ColdFamily K K') {b : ℝ} (hb : 1 ≤ b) :
    derivWithin (ColdFamily.sigmaOf K) (Ici 1) b / ColdFamily.sigmaOf K b =
      -(-K' (ColdFamily.sigmaOf K b) b) *
          (∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K (ColdFamily.sigmaOf K b) x) /
        ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K (ColdFamily.sigmaOf K b) x ^ 2 := by
  rw [(hasDerivWithinAt_sigmaOf hF hb).derivWithin (uniqueDiffOn_Ici 1 b hb)]
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec hb
  set σb := ColdFamily.sigmaOf K b
  have hsol := hF σb hσ0
  have hbz : IsFirstZero (K σb) b := by
    convert hF.isFirstZero hσ0
    exact hby.symm
  have hk := (ColdSol.cold_integrals hsol hbz).2
  set J := ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σb x
  set I₂ := ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σb x ^ 2
  have hI₂pos : 0 < I₂ := by
    obtain ⟨hb0, -, hpos⟩ := hbz
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hb0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb0.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn b).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)
  have hm : exp (-b ^ 2 / 2) * exp (b ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [div_div, div_eq_div_iff (mul_ne_zero hI₂pos.ne' hσ0.ne') hI₂pos.ne']
  linear_combination (-(exp (-b ^ 2 / 2)) * (-K' σb b) * I₂) * hk -
    ((-K' σb b) * J * I₂ * σb) * hm

/-! ### Complete headline theorem for Lemma `coldv3:firstzero` -/

/-- **Lemma `coldv3:firstzero` (complete statement)**:
For any family `K_σ` (`hF : ColdFamily K K'`) solving `K_σ'' - x K_σ' + σ K_σ = 0`,
`K_σ(0) = 1`, `K_σ'(0) = 0`:
1. For every `0 < σ ≤ 2`, the first positive zero `b(σ) = firstZero (K σ)` exists.
2. `b : (0, 2] → [1, ∞)` is a `C^∞` strictly decreasing bijection, with `C^∞` inverse
   `σ = sigmaOf K : [1, ∞) → (0, 2]`.
3. For every `b ∈ [1, ∞)` (including `b = 1`), writing `σ = sigmaOf K b`, `K = K_σ`,
   `k(b) = -K'(b)`, `m(x) = e^{-x²/2}`, `J_b(t) = ∫_0^t m K`, `I₂(b) = ∫_0^b m K²`:
   - `0 < K < 1`, `K' < 0`, and `K'' < 0` on `(0, b)`;
   - `coldv3:integrals`: `σ⁻¹ = ∫_0^b e^{t²/2} J_b(t) dt` and `k(b) = σ e^{b²/2} J_b(b)`;
   - `coldv3:shape`: `σ'(b) = -m(b) k(b)² / I₂(b)` (as `HasDerivWithinAt` on `[1, ∞)` for every
     `b ≥ 1`, and two-sided `HasDerivAt` for `b > 1`) and `σ'(b)/σ(b) = -k(b) J_b(b) / I₂(b)`. -/
theorem coldv3_firstzero (hF : ColdFamily K K') :
    (∀ σ ∈ Ioc (0 : ℝ) 2, IsFirstZero (K σ) (firstZero (K σ))) ∧
    BijOn (fun σ => firstZero (K σ)) (Ioc 0 2) (Ici 1) ∧
    StrictAntiOn (fun σ => firstZero (K σ)) (Ioc 0 2) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun σ => firstZero (K σ)) (Ioc 0 2) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (ColdFamily.sigmaOf K) (Ici 1) ∧
    (∀ b ∈ Ici (1 : ℝ),
      let σ := ColdFamily.sigmaOf K b
      let k := -K' σ b
      let J := fun t => ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K σ x
      let I₂ := ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σ x ^ 2
      (∀ x ∈ Ioo 0 b, 0 < K σ x ∧ K σ x < 1 ∧ K' σ x < 0 ∧ x * K' σ x - σ * K σ x < 0) ∧
      (σ⁻¹ = ∫ t in (0 : ℝ)..b, exp (t ^ 2 / 2) * J t) ∧
      (k = σ * exp (b ^ 2 / 2) * J b) ∧
      HasDerivWithinAt (ColdFamily.sigmaOf K) (-(exp (-b ^ 2 / 2) * k ^ 2) / I₂) (Ici 1) b ∧
      (1 < b → HasDerivAt (ColdFamily.sigmaOf K) (-(exp (-b ^ 2 / 2) * k ^ 2) / I₂) b) ∧
      derivWithin (ColdFamily.sigmaOf K) (Ici 1) b / σ = -k * J b / I₂) := by
  refine ⟨fun σ hσ => hF.isFirstZero hσ.1, hF.firstZero_bijOn.1, hF.firstZero_bijOn.2,
    contDiffOn_firstZero hF, contDiffOn_sigmaOf hF, fun b hb => ?_⟩
  obtain ⟨⟨hσ0, _⟩, hby⟩ := hF.sigmaOf_spec hb
  have hsol := hF (ColdFamily.sigmaOf K b) hσ0
  have hbz : IsFirstZero (K (ColdFamily.sigmaOf K b)) b := by
    convert hF.isFirstZero hσ0
    exact hby.symm
  refine ⟨(hsol.cold_signs hσ0 hbz).1, (hsol.cold_integrals hbz).1, (hsol.cold_integrals hbz).2,
    hasDerivWithinAt_sigmaOf hF hb, ?_, shape_log_ge_one hF hb⟩
  intro hb1
  exact (hasDerivWithinAt_sigmaOf hF hb).hasDerivAt (Ici_mem_nhds hb1)

end ColdFamilySmooth

end ThermoBlowup.ProfileC1
