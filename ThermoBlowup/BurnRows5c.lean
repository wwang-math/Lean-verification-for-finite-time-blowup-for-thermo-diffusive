/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 5c: Compact-Annulus Kummer, Frame, Scalar, and Interior Cauchy Machinery

Reusable lemmas for Corollary `burncompactv4:rows` (`BurnRows5.lean`, paper lines 13439–13528):

1. **Compact-parameter Kummer majorants & frame kernel bounds** (`CompactKummer`):
   - `prodB_norm_le_pow` (`‖prodB b n‖ ≤ (n + 1)^N` for `‖b‖ ≤ N`, via Bernoulli's inequality);
   - `tsum_pow_div_factorial_le`, `exp_neg_mul_kumM_compact`, `exp_neg_mul_kumM1_compact`,
     `serSol_cold_poly_bound_compact`, `serSol1_cold_poly_bound_compact`;
   - `m3_frameKernel_bounds_compact`: three-region frame kernel bound uniformly on any compact
     set `Kb = {|Re b| ≤ 1/64, ρ₁ ≤ |b| ≤ B₀}`.
2. **Free-frame kernel identity & local frame row on the compact annulus** (`CompactFrame`):
   - `recY_recY1_poly_bound_compact`, `integrableOn_physGamma_mul_poly_compact`,
     `physGamma_hermite_compact`, `frameKernel_hermite_compact`, `frameB_identity_compact`;
   - `fuel_formNormSq_le_of_resolvent_strip` & `burncompact_frame_local_at`.
3. **Compact-annulus scalar energy, local rows, `√r` weighted HS, and burning elimination**
   (`CompactScalarAndElim`):
   - `compact_fuel_energy_at`, `burncompact_window_diag_at`, `burncompact_renergy_at`,
     `burncompact_local_at`, `burncompact_elim_at`.
4. **Riesz projection annulus invariance & interior Cauchy spectral derivatives** (`CompactCauchy`):
   - `rieszP_eq_of_no_eigenvalues_annulus`;
   - `iteratedDeriv_cauchyRes_props`, `cauchyRes_cauchy_deriv_bounds`,
     `cauchyRes_filtered_cauchy_deriv_bounds`.
-/
import ThermoBlowup.BurnRows5a
import ThermoBlowup.BurnRows4
import ThermoBlowup.SpecChain10

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open KummerFrame SectorGreen SectorGreen.Robin CutIdent GreenIdent BurnLowREnergy

/-! ### Section 1: Compact-parameter Kummer majorants & frame kernel bounds -/

section CompactKummer

/-- Recursive constant `2^(k(k-1)/2)` for `∑ (n + 1)^k s^n / n! ≤ C_k (1 + s)^k e^s`. -/
def tsumPolyConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ) ^ k * tsumPolyConst k

lemma tsumPolyConst_pos (k : ℕ) : 0 < tsumPolyConst k := by
  induction k with
  | zero => simp [tsumPolyConst]
  | succ k ih => simp only [tsumPolyConst]; positivity

/-- For `‖b‖ ≤ N` (`N : ℕ`), `‖prodB b n‖ ≤ (n + 1)^N` for all `n : ℕ` (via Bernoulli's inequality). -/
lemma prodB_norm_le_pow {b : ℂ} {N : ℕ} (hb : ‖b‖ ≤ (N : ℝ)) (n : ℕ) :
    ‖prodB b n‖ ≤ ((n : ℝ) + 1) ^ N := by
  induction n with
  | zero => simp [prodB]
  | succ n ih =>
    rw [prodB_succ, norm_mul]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : ‖(1 : ℂ) + b / ((n : ℂ) + 1)‖ ≤ 1 + (N : ℝ) / ((n : ℝ) + 1) := by
      have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hn1]
      calc ‖(1 : ℂ) + b / ((n : ℂ) + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖b / ((n : ℂ) + 1)‖ := norm_add_le _ _
        _ = 1 + ‖b‖ / ((n : ℝ) + 1) := by rw [norm_one, norm_div, hn]
        _ ≤ 1 + (N : ℝ) / ((n : ℝ) + 1) := by gcongr
    have hbern : 1 + (N : ℝ) / ((n : ℝ) + 1) ≤ (1 + 1 / ((n : ℝ) + 1)) ^ N := by
      have h1 := one_add_mul_le_pow (a := 1 / ((n : ℝ) + 1))
        (by have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := div_nonneg zero_le_one hn1.le; linarith) N
      have h2 : (N : ℝ) * (1 / ((n : ℝ) + 1)) = (N : ℝ) / ((n : ℝ) + 1) := by ring
      linarith
    have hrat : ((n : ℝ) + 1) ^ N * (1 + 1 / ((n : ℝ) + 1)) ^ N = (((n + 1 : ℕ) : ℝ) + 1) ^ N := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp [hn1.ne']
    calc ‖prodB b n‖ * ‖(1 : ℂ) + b / ((n : ℂ) + 1)‖
        ≤ ((n : ℝ) + 1) ^ N * (1 + (N : ℝ) / ((n : ℝ) + 1)) :=
          mul_le_mul ih hstep (norm_nonneg _) (by positivity)
      _ ≤ ((n : ℝ) + 1) ^ N * (1 + 1 / ((n : ℝ) + 1)) ^ N :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) + 1) ^ N := hrat

/-- Weighted exponential series bound: `∑' n, (n + 1)^k s^n / n! ≤ tsumPolyConst k * (1 + s)^k * e^s`
for all `k : ℕ` and `s ≥ 0`. -/
lemma tsum_pow_div_factorial_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * (s ^ n / (n ! : ℝ))) ∧
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * (s ^ n / (n ! : ℝ)) ≤
      tsumPolyConst k * (1 + s) ^ k * Real.exp s := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, tsumPolyConst]
    exact ⟨Real.summable_pow_div_factorial s, by rw [← real_exp_eq_tsum]⟩
  | succ k ih =>
    obtain ⟨hf_sum, hf_le⟩ := ih
    let f : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ k * (s ^ n / (n ! : ℝ))
    let g : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) + 1) ^ k * (s ^ n / (n ! : ℝ))
    have hg_shift_le : ∀ m : ℕ, g (m + 1) ≤ ((2 : ℝ) ^ k * s) * f m := by
      intro m
      dsimp only [g, f]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfac : (((m + 1) ! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h2m : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
      have hpow : (((m + 1 : ℕ) : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) + 1) ^ k := by
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ k ≤ (2 * ((m : ℝ) + 1)) ^ k :=
              pow_le_pow_left₀ (by positivity) h2m k
          _ = (2 : ℝ) ^ k * ((m : ℝ) + 1) ^ k := mul_pow _ _ _
      have hsimp : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ k *
            (s ^ (m + 1) / (((m + 1) ! : ℕ) : ℝ)) =
          s * ((((m + 1 : ℕ) : ℝ) + 1) ^ k * (s ^ m / (m ! : ℝ))) := by
        rw [hfac, pow_succ]
        have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        push_cast; field_simp [hm1.ne', hm0]
      rw [hsimp]
      calc s * ((((m + 1 : ℕ) : ℝ) + 1) ^ k * (s ^ m / (m ! : ℝ)))
          ≤ s * (((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ k) * (s ^ m / (m ! : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ k * s * (((m : ℝ) + 1) ^ k * (s ^ m / (m ! : ℝ))) := by ring
    have hg_shift_sum : Summable (fun m : ℕ => g (m + 1)) :=
      Summable.of_nonneg_of_le (fun m => by dsimp only [g]; positivity) hg_shift_le
        (hf_sum.mul_left ((2 : ℝ) ^ k * s))
    have hg_sum : Summable g := (summable_nat_add_iff 1).mp hg_shift_sum
    have hsplit : (fun n : ℕ => ((n : ℝ) + 1) ^ (k + 1) * (s ^ n / (n ! : ℝ))) =
        fun n => g n + f n := funext fun n => by dsimp only [g, f]; rw [pow_succ]; ring
    rw [hsplit]
    refine ⟨hg_sum.add hf_sum, ?_⟩
    rw [hg_sum.tsum_add hf_sum, hg_sum.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    have hgt : ∑' m : ℕ, g (m + 1) ≤ ((2 : ℝ) ^ k * s) * ∑' m : ℕ, f m := by
      rw [← tsum_mul_left]
      exact hg_shift_sum.tsum_le_tsum hg_shift_le (hf_sum.mul_left _)
    have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hsum_nn : 0 ≤ ∑' m : ℕ, f m := tsum_nonneg fun m => by dsimp only [f]; positivity
    calc (∑' m : ℕ, g (m + 1)) + ∑' n : ℕ, f n
        ≤ ((2 : ℝ) ^ k * s) * (∑' m : ℕ, f m) + ∑' n : ℕ, f n := by linarith
      _ = ((2 : ℝ) ^ k * s + 1) * (∑' n : ℕ, f n) := by ring
      _ ≤ ((2 : ℝ) ^ k * (1 + s)) * (tsumPolyConst k * (1 + s) ^ k * Real.exp s) := by
          have hcoef : (2 : ℝ) ^ k * s + 1 ≤ (2 : ℝ) ^ k * (1 + s) := by nlinarith
          exact mul_le_mul hcoef hf_le hsum_nn (by positivity)
      _ = tsumPolyConst (k + 1) * (1 + s) ^ (k + 1) * Real.exp s := by
          simp only [tsumPolyConst, pow_succ]; ring

/-- Compact-parameter polynomial bound for `e^{-s} ‖M(b, 1/2, s)‖` (`‖b‖ ≤ N`, `s ≥ 0`). -/
lemma exp_neg_mul_kumM_compact {b : ℂ} {N : ℕ} {s : ℝ} (hb : ‖b‖ ≤ (N : ℝ)) (hs : 0 ≤ s) :
    Real.exp (-s) * ‖kumM b s‖ ≤ (1 + 2 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := by
  have h1 : kumM b s - 1 = ∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1) := by
    unfold kumM
    rw [(kumM_summable b s).tsum_eq_zero_add]
    simp only [kumCoef, pow_zero, mul_one, add_sub_cancel_left]
  obtain ⟨hpoly_sum, hpoly_le⟩ := tsum_pow_div_factorial_le N hs
  have hdom : ∀ n : ℕ, ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖ ≤
      (2 * (N : ℝ) * s) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) := by
    intro n
    rw [kumCoef_succ_eq]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gCoef_pos n),
      abs_of_nonneg hs]
    have hp := prodB_norm_le_pow hb n
    have hg : gCoef n ≤ 2 / (n ! : ℝ) := gCoef_le n
    have hg0 : 0 ≤ gCoef n := (gCoef_pos n).le
    rw [pow_succ]
    calc ‖b‖ * ‖prodB b n‖ * gCoef n * (s ^ n * s)
        ≤ (N : ℝ) * ((n : ℝ) + 1) ^ N * (2 / (n ! : ℝ)) * (s ^ n * s) := by gcongr
      _ = (2 * (N : ℝ) * s) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) := by ring
  have hdom_sum := hpoly_sum.mul_left (2 * (N : ℝ) * s)
  have hnorm_sum : Summable (fun n : ℕ => ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hdom_sum
  have hsub : ‖kumM b s - 1‖ ≤ 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * Real.exp s := by
    rw [h1]
    calc ‖∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (2 * (N : ℝ) * s) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) :=
          hnorm_sum.tsum_le_tsum hdom hdom_sum
      _ = (2 * (N : ℝ) * s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ)) := tsum_mul_left
      _ ≤ (2 * (N : ℝ) * s) * (tsumPolyConst N * (1 + s) ^ N * Real.exp s) :=
          mul_le_mul_of_nonneg_left hpoly_le (by positivity)
      _ ≤ (2 * (N : ℝ) * (1 + s)) * (tsumPolyConst N * (1 + s) ^ N * Real.exp s) := by
          have : 0 ≤ tsumPolyConst N * (1 + s) ^ N * Real.exp s := by
            have := tsumPolyConst_pos N; positivity
          gcongr; linarith
      _ = 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * Real.exp s := by rw [pow_succ]; ring
  have hM : ‖kumM b s‖ ≤ 1 + 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * Real.exp s := by
    calc ‖kumM b s‖ = ‖(kumM b s - 1) + 1‖ := by ring_nf
      _ ≤ ‖kumM b s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * Real.exp s := by
          rw [norm_one]; linarith
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1s : (1 : ℝ) ≤ (1 + s) ^ (N + 1) := one_le_pow₀ (by linarith)
  have he_inv : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-s) * ‖kumM b s‖
      ≤ Real.exp (-s) * (1 + 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * Real.exp s) :=
        mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ = Real.exp (-s) +
          2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) * (Real.exp (-s) * Real.exp s) := by
        ring
    _ = Real.exp (-s) + 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) := by
        rw [he_inv, mul_one]
    _ ≤ (1 + s) ^ (N + 1) + 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) := by linarith
    _ = (1 + 2 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := by ring

/-- Compact-parameter polynomial bound for `e^{-s} ‖M_s(b, 1/2, s)‖` (`‖b‖ ≤ N`, `s ≥ 0`). -/
lemma exp_neg_mul_kumM1_compact {b : ℂ} {N : ℕ} {s : ℝ} (hb : ‖b‖ ≤ (N : ℝ)) (hs : 0 ≤ s) :
    Real.exp (-s) * ‖kumM1 b s‖ ≤ 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N := by
  obtain ⟨hpoly_sum, hpoly_le⟩ := tsum_pow_div_factorial_le N hs
  have hdom : ∀ n : ℕ, ‖kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n‖ ≤
      (2 * (N : ℝ)) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) := by
    intro n
    rw [kumCoef_succ_eq]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gCoef_pos n),
      abs_of_nonneg hs, hn]
    have hp := prodB_norm_le_pow hb n
    have hg : gCoef n * ((n : ℝ) + 1) ≤ 2 / (n ! : ℝ) := by
      rw [gCoef_mul]; exact inv_pochHalf_le n
    calc ‖b‖ * ‖prodB b n‖ * gCoef n * ((n : ℝ) + 1) * s ^ n
        = ‖b‖ * ‖prodB b n‖ * (gCoef n * ((n : ℝ) + 1)) * s ^ n := by ring
      _ ≤ (N : ℝ) * ((n : ℝ) + 1) ^ N * (2 / (n ! : ℝ)) * s ^ n := by
          have : 0 ≤ gCoef n * ((n : ℝ) + 1) := by have := gCoef_pos n; positivity
          gcongr
      _ = (2 * (N : ℝ)) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) := by ring
  have hdom_sum := hpoly_sum.mul_left (2 * (N : ℝ))
  have hnorm_sum : Summable (fun n : ℕ => ‖kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hdom_sum
  have hM1 : ‖kumM1 b s‖ ≤ 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N * Real.exp s := by
    unfold kumM1
    calc ‖∑' n : ℕ, kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n‖
        ≤ ∑' n : ℕ, ‖kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (2 * (N : ℝ)) * (((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ))) :=
          hnorm_sum.tsum_le_tsum hdom hdom_sum
      _ = (2 * (N : ℝ)) * ∑' n : ℕ, ((n : ℝ) + 1) ^ N * (s ^ n / (n ! : ℝ)) := tsum_mul_left
      _ ≤ (2 * (N : ℝ)) * (tsumPolyConst N * (1 + s) ^ N * Real.exp s) :=
          mul_le_mul_of_nonneg_left hpoly_le (by positivity)
      _ = 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N * Real.exp s := by ring
  have he_inv : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-s) * ‖kumM1 b s‖
      ≤ Real.exp (-s) * (2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N * Real.exp s) :=
        mul_le_mul_of_nonneg_left hM1 (Real.exp_pos _).le
    _ = 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N * (Real.exp (-s) * Real.exp s) := by ring
    _ = 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N := by rw [he_inv, mul_one]

/-- Cold polynomial bound for `serSol 1 a 0 (2ab - a) y` on `[0, 1]` for arbitrary `‖b‖ ≤ N`. -/
lemma serSol_cold_poly_bound_compact {a : ℝ} {b : ℂ} {N : ℕ} (ha : 1 ≤ a) (hb : ‖b‖ ≤ (N : ℝ))
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
      (1 + 2 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by
  let s : ℝ := a * y ^ 2 / 2
  have hs0 : 0 ≤ s := by positivity
  have htr := (serSol_kummer_transform one_pos a b y).1
  rw [serSol_kummer one_pos a b y] at htr
  simp only [mul_one] at htr
  rw [htr, norm_mul, Complex.norm_exp_ofReal]
  have hsle : 1 + s ≤ (3 / 2 : ℝ) * a := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have : a * y ^ 2 ≤ a := by nlinarith
    dsimp only [s]; linarith
  have hpow : (1 + s) ^ (N + 1) ≤ (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by
    calc (1 + s) ^ (N + 1) ≤ ((3 / 2 : ℝ) * a) ^ (N + 1) := pow_le_pow_left₀ (by positivity) hsle _
      _ = (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := mul_pow _ _ _
  calc Real.exp (-s) * ‖kumM b s‖
      ≤ (1 + 2 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := exp_neg_mul_kumM_compact hb hs0
    _ ≤ (1 + 2 * (N : ℝ) * tsumPolyConst N) * ((3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1)) := by
        have := tsumPolyConst_pos N; gcongr
    _ = (1 + 2 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by ring

/-- Cold polynomial bound for `serSol1 1 a 0 (2ab - a) y` on `[0, 1]` for arbitrary `‖b‖ ≤ N`. -/
lemma serSol1_cold_poly_bound_compact {a : ℝ} {b : ℂ} {N : ℕ} (ha : 1 ≤ a) (hb : ‖b‖ ≤ (N : ℝ))
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
      (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 2) := by
  let s : ℝ := a * y ^ 2 / 2
  have hs0 : 0 ≤ s := by positivity
  have htr := (serSol_kummer_transform one_pos a b y).2
  rw [serSol_kummer one_pos a b y, serSol1_kummer one_pos a b y] at htr
  simp only [mul_one, div_one] at htr
  rw [htr, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsle : 1 + s ≤ (3 / 2 : ℝ) * a := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have : a * y ^ 2 ≤ a := by nlinarith
    dsimp only [s]; linarith
  have hpow : (1 + s) ^ (N + 1) ≤ (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by
    calc (1 + s) ^ (N + 1) ≤ ((3 / 2 : ℝ) * a) ^ (N + 1) := pow_le_pow_left₀ (by positivity) hsle _
      _ = (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := mul_pow _ _ _
  have hpowN : (1 + s) ^ N ≤ (1 + s) ^ (N + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ N)
  have hsub : Real.exp (-s) * ‖kumM1 b s - kumM b s‖ ≤
      (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by
    have h1 := exp_neg_mul_kumM1_compact hb hs0
    have h2 := exp_neg_mul_kumM_compact hb hs0
    have hCpos := tsumPolyConst_pos N
    calc Real.exp (-s) * ‖kumM1 b s - kumM b s‖
        ≤ Real.exp (-s) * (‖kumM1 b s‖ + ‖kumM b s‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = Real.exp (-s) * ‖kumM1 b s‖ + Real.exp (-s) * ‖kumM b s‖ := by ring
      _ ≤ 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ N +
            (1 + 2 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := add_le_add h1 h2
      _ ≤ 2 * (N : ℝ) * tsumPolyConst N * (1 + s) ^ (N + 1) +
            (1 + 2 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := by gcongr
      _ = (1 + 4 * (N : ℝ) * tsumPolyConst N) * (1 + s) ^ (N + 1) := by ring
      _ ≤ (1 + 4 * (N : ℝ) * tsumPolyConst N) * ((3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1)) := by gcongr
      _ = (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1) := by ring
  have hay : a * y ≤ a := by nlinarith
  calc Real.exp (-s) * (a * y * ‖kumM1 b s - kumM b s‖)
      = (a * y) * (Real.exp (-s) * ‖kumM1 b s - kumM b s‖) := by ring
    _ ≤ a * ((1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 1)) :=
        mul_le_mul hay hsub (by positivity) (by linarith)
    _ = (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1) * a ^ (N + 2) := by
        rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]; ring

/-- Compact parameter set `{b : |Re b| ≤ 1/64, ρ₁ ≤ |b| ≤ B₀}`. -/
def compactKb (ρ₁ B₀ : ℝ) : Set ℂ :=
  {b : ℂ | |b.re| ≤ 1 / 64 ∧ ρ₁ ≤ ‖b‖ ∧ ‖b‖ ≤ B₀}

lemma isCompact_compactKb (ρ₁ B₀ : ℝ) : IsCompact (compactKb ρ₁ B₀) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · show IsClosed ({b : ℂ | |b.re| ≤ 1 / 64} ∩ ({b : ℂ | ρ₁ ≤ ‖b‖} ∩ {b : ℂ | ‖b‖ ≤ B₀}))
    exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B₀)).subset fun b hb => by
      rw [mem_closedBall, dist_zero_right]; exact hb.2.2

set_option maxHeartbeats 2000000 in
/-- **Compact-annulus three-region frame kernel bound** (generalizing `m3_frameKernel_bounds` to
any compact set `compactKb ρ₁ B₀` with `0 < ρ₁ ≤ B₀`, `N = ⌈B₀⌉₊`). -/
theorem m3_frameKernel_bounds_compact {ρ₁ B₀ : ℝ} (hρ₁ : 0 < ρ₁) (hB₀ : ρ₁ ≤ B₀) :
    let N : ℕ := ⌈B₀⌉₊
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a →
      ∀ z : ℂ, z / (2 * (a : ℂ)) ∈ compactKb ρ₁ B₀ →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
        (y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ (N + 4)) ∧
        (1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C) ∧
        (x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
          C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) := by
  intro N
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hρ₁ hB₀
  have hB₀N : B₀ ≤ (N : ℝ) := Nat.le_ceil B₀
  have hK := isCompact_compactKb ρ₁ B₀
  have hK0 : ∀ b ∈ compactKb ρ₁ B₀, b ≠ 0 := fun b hb h0 => by
    have := hb.2.1; rw [h0, norm_zero] at this; linarith
  have hKre : ∀ b ∈ compactKb ρ₁ B₀, -1 < b.re := fun b hb => by
    linarith [(abs_le.mp hb.1).1]
  obtain ⟨a₁, CM, ha₁, hCM, hM1⟩ := m1_logDeriv_asymp_compact hK hK0 hKre
  obtain ⟨a₂, cW, _, ha₂, hcW, _, hM2⟩ := m2_wronskian_bounds_compact hK hK0 hKre
  obtain ⟨a₃, _, CH, ha₃, _, hCH, hMag⟩ := evenHm_magnitude_compact one_pos hK hK0 hKre
  let CU : ℝ := 528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)
  let a₀ : ℝ := max (max (max a₁ a₂) (max a₃ 1)) (max (max 800 (128 * (2 * B₀ + 1))) (2 * CU))
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le one_pos
    ((le_max_right a₃ 1).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let C_S : ℝ := (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1)
  have hCS0 : 0 < C_S := by have := tsumPolyConst_pos N; positivity
  let C₁ : ℝ := (4 * Real.exp 1 / cW) * ((B₀ + 4) * C_S)
  let C₂ : ℝ := ((B₀ + 3) + 2 * B₀ + 4 * CM) * (16 * CH * Real.exp 1 / cW)
  let C₃ : ℝ := (8 * CH * Real.exp 1 / cW) * (B₀ + 4 + 2 * B₀ + 4 * CM)
  let C : ℝ := max C₁ (max C₂ C₃) + 1
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith [le_max_left C₁ (max C₂ C₃)]
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ _)]
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ _)]
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C₁]; positivity) hC₁C
  refine ⟨a₀, C, ha₀_pos, hC_pos, fun a ha z hzb ν hν μ hμ x hx y hy0 => ?_⟩
  have ha1 : a₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha2 : a₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha3 : a₃ ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha_ge1 : (1 : ℝ) ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha800 : (800 : ℝ) ≤ a :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haB : 128 * (2 * B₀ + 1) ≤ a :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haCU : 2 * CU ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_mem : b ∈ compactKb ρ₁ B₀ := hzb
  have hbre_abs : |b.re| ≤ 1 / 64 := hb_mem.1
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  have hbn_le : ‖b‖ ≤ B₀ := hb_mem.2.2
  have hbn_N : ‖b‖ ≤ (N : ℝ) := hbn_le.trans hB₀N
  have hzn : ‖z‖ ≤ 2 * B₀ * a := by
    have h1 : ‖b‖ = ‖z‖ / (2 * a) := by
      dsimp only [b]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    rw [h1, div_le_iff₀ (by positivity)] at hbn_le
    linarith
  have h1ν_norm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hν.2])]
  have h1ν_le : 1 - ν ≤ 1 / 2 := by linarith [hν.1]
  have h1ν_nn : 0 ≤ 1 - ν := by linarith [hν.2]
  have hμ_norm : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
  have hlin_coef : ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ ≤ (B₀ + 1) * a := by
    calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖
        ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * ‖z‖ + μ := by rw [norm_mul, h1ν_norm, hμ_norm]
      _ ≤ (1 / 2) * (2 * B₀ * a) + 1 * a := by
          have : (1 - ν) * ‖z‖ ≤ (1 / 2) * (2 * B₀ * a) := mul_le_mul h1ν_le hzn (norm_nonneg _) (by norm_num)
          nlinarith [hμ.2, ha_ge1]
      _ = (B₀ + 1) * a := by ring
  have hW_lo : cW * Real.sqrt a ≤ ‖wronskian a b 1‖ := (hM2 a ha2 b hb_mem 1).2.1
  have hW_nz : wronskian a b 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW_lo)
  have hx_half : (1 / 2 : ℝ) ≤ x := by linarith [hx.1]
  have hYx_hi : ‖recY a b x‖ ≤ Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re) :=
    (recY_magnitude (B := B₀) hbn_le ha800 haB haCU x hx_half).2
  have h2b_le : (2 : ℝ) ^ b.re ≤ 2 := by
    calc (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbre_hi])
      _ = 2 := Real.rpow_one 2
  refine ⟨?_, ?_, ?_⟩
  · -- Region 1: `0 ≤ y ≤ 1/2`
    intro hyhalf
    have hyx : y < x := by linarith [hx.1]
    have hy1 : y ≤ 1 := by linarith
    have hpow_x : (a * x ^ 2 / 2) ^ (-b.re) ≤ 4 * Real.sqrt a := by
      have hsplit : (a * x ^ 2 / 2) ^ (-b.re) = a ^ (-b.re) * (x ^ 2 / 2) ^ (-b.re) := by
        rw [show a * x ^ 2 / 2 = a * (x ^ 2 / 2) by ring, Real.mul_rpow ha0.le (by positivity)]
      rw [hsplit]
      have ha_pow : a ^ (-b.re) ≤ Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith)
      have hx2_lo : (1 / 4 : ℝ) ≤ x ^ 2 / 2 := by nlinarith [hx.1]
      have hx2_hi : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.2]
      have hx_pow : (x ^ 2 / 2) ^ (-b.re) ≤ 4 := by
        rcases le_or_gt 0 (-b.re) with hnn | hneg
        · calc (x ^ 2 / 2) ^ (-b.re) ≤ (1 : ℝ) ^ (-b.re) :=
                Real.rpow_le_rpow (by positivity) hx2_hi hnn
            _ = 1 := Real.one_rpow _
            _ ≤ 4 := by norm_num
        · have hinv : (x ^ 2 / 2)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          calc (x ^ 2 / 2) ^ (-b.re) = ((x ^ 2 / 2)⁻¹) ^ b.re := by
                rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            _ ≤ (4 : ℝ) ^ b.re := Real.rpow_le_rpow (by positivity) hinv (by linarith)
            _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := Real.rpow_one 4
      have := mul_le_mul ha_pow hx_pow (Real.rpow_pos_of_pos (by positivity) _).le (Real.sqrt_nonneg a)
      linarith
    have hpref : ‖recY a b x‖ / ‖wronskian a b 1‖ ≤ 4 * Real.exp 1 / cW := by
      have hsqp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      calc ‖recY a b x‖ / ‖wronskian a b 1‖
          ≤ (Real.exp 1 * (4 * Real.sqrt a)) / (cW * Real.sqrt a) :=
            div_le_div₀ (by positivity)
              (hYx_hi.trans (mul_le_mul_of_nonneg_left hpow_x (Real.exp_pos _).le))
              (by positivity) hW_lo
        _ = 4 * Real.exp 1 / cW := by field_simp
    have hS0 : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ C_S * a ^ (N + 1) := by
      refine (serSol_cold_poly_bound_compact ha_ge1 hbn_N hy0 hy1).trans ?_
      have := tsumPolyConst_pos N; dsimp only [C_S]; gcongr; linarith
    have hS1 : ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ C_S * a ^ (N + 2) :=
      serSol1_cold_poly_bound_compact ha_ge1 hbn_N hy0 hy1
    have hcoef1 : ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)‖ ≤ (B₀ + 2) * a := by
      calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ + ‖(1 - (ν : ℂ)) * (a : ℂ)‖ := norm_sub_le _ _
        _ ≤ (B₀ + 1) * a + (1 - ν) * a := by
            rw [norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith
        _ ≤ (B₀ + 2) * a := by nlinarith
    have hcoef2 : ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ)‖ ≤ a := by
      rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_nonneg hy0]
      have h1 : (1 - ν) * a * y ≤ (1 / 2) * a * 1 := by gcongr
      linarith only [h1, ha0]
    have ha_pow1 : a ^ (N + 2) ≤ a ^ (N + 4) := pow_le_pow_right₀ ha_ge1 (by omega)
    have ha_pow2 : a ^ (N + 3) ≤ a ^ (N + 4) := pow_le_pow_right₀ ha_ge1 (by omega)
    rw [frameKernel_of_lt a ν μ z hyx, norm_mul, norm_neg, norm_div]
    change ‖recY a b x‖ / ‖wronskian a b 1‖ * _ ≤ _
    have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        (1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
        (B₀ + 4) * C_S * a ^ (N + 4) := by
      calc _ ≤ ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ :=
            norm_sub_le _ _
        _ ≤ ((B₀ + 2) * a) * (C_S * a ^ (N + 1)) + a * (C_S * a ^ (N + 2)) := by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul hcoef1 hS0 (norm_nonneg _) (by positivity))
              (mul_le_mul hcoef2 hS1 (norm_nonneg _) ha0.le)
        _ = (B₀ + 2) * C_S * a ^ (N + 2) + C_S * a ^ (N + 3) := by
            rw [show N + 2 = (N + 1) + 1 by omega, show N + 3 = (N + 1) + 2 by omega,
              pow_succ, pow_add]; ring
        _ ≤ (B₀ + 2) * C_S * a ^ (N + 4) + C_S * a ^ (N + 4) := by gcongr
        _ ≤ (B₀ + 4) * C_S * a ^ (N + 4) := by
            have : 0 ≤ C_S * a ^ (N + 4) := by positivity
            nlinarith
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ * _
        ≤ (4 * Real.exp 1 / cW) * ((B₀ + 4) * C_S * a ^ (N + 4)) :=
          mul_le_mul hpref hbr (norm_nonneg _) (by positivity)
      _ = C₁ * a ^ (N + 4) := by dsimp only [C₁]; ring
      _ ≤ C * a ^ (N + 4) := mul_le_mul_of_nonneg_right hC₁C (by positivity)
  · -- Region 2: `1/2 ≤ y ≤ x`
    intro hyhalf hyx
    have hy0' : 0 < y := by linarith
    obtain ⟨hSnz, -, hShi⟩ := hMag a ha3 b hb_mem y hyhalf
    obtain ⟨-, -, hHlog, -⟩ := hM1 a ha1 b hb_mem y hyhalf
    rw [(evenHm_hasDerivAt a b y).deriv, evenH_mul_gaussWeight] at hHlog
    let CΓ : ℝ := 16 * CH * Real.exp 1 / cW
    have hCΓ0 : 0 < CΓ := by positivity
    have hGam : ‖physGamma a z x y‖ ≤ CΓ / a := by
      rw [physGamma_of_le a z hyx, norm_mul, norm_neg, norm_div]
      change ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ _
      have hyx_pow : (y / x) ^ (2 * b.re) ≤ 4 := by
        have hle1 : y / x ≤ 1 := (div_le_one hx0).mpr hyx
        rcases le_or_gt 0 (2 * b.re) with hnn | hneg
        · exact (Real.rpow_le_rpow (by positivity) hle1 hnn).trans (by rw [Real.one_rpow]; norm_num)
        · have hxy4 : x / y ≤ 4 := by rw [div_le_iff₀ hy0']; linarith [hx.2]
          calc (y / x) ^ (2 * b.re) = (x / y) ^ (-(2 * b.re)) := by
                rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
            _ ≤ (4 : ℝ) ^ (-(2 * b.re)) := Real.rpow_le_rpow (by positivity) hxy4 (by linarith)
            _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := Real.rpow_one 4
      have hcancel := rpow_kernel_cancel (r := b.re) ha0 hy0' hx0
      have hnum : ‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
          (CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re)) := by
        calc _ ≤ (Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re)) *
              (CH * (Real.sqrt a * y) ^ (2 * b.re - 1)) :=
              mul_le_mul hYx_hi hShi (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖
          = (‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖) / ‖wronskian a b 1‖ := by ring
        _ ≤ ((CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re))) /
              (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
        _ = (CH * Real.exp 1 / cW) *
              ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by ring
        _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (y / x) ^ (2 * b.re) / (a * y)) := by rw [hcancel]
        _ ≤ (CH * Real.exp 1 / cW) * (2 * 4 / (a * (1 / 2))) := by gcongr
        _ = CΓ / a := by dsimp only [CΓ]; field_simp; ring
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · rw [frameKernel_diag a ν μ z hx0.ne' hW_nz, norm_mul]
      calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z y y‖
          ≤ ((B₀ + 1) * a) * (CΓ / a) := mul_le_mul hlin_coef hGam (norm_nonneg _) (by positivity)
        _ = (B₀ + 1) * CΓ := by field_simp
        _ ≤ C₂ := by dsimp only [C₂, CΓ]; nlinarith [hCΓ0, hB₀_pos, hCM]
        _ ≤ C := hC₂C
    · rw [frameKernel_of_lt_factored a ν μ z hlt hSnz, norm_mul]
      have h1y : ‖(1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y)‖ ≤ 2 * B₀ + 4 * CM := by
        have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0'.ne'
        have e : (1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y) =
            2 * b + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
              serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)) := by
          field_simp; ring
        rw [e]
        have h2b : ‖2 * b‖ ≤ 2 * B₀ := by rw [norm_mul, Complex.norm_ofNat]; linarith
        have hy_err : ‖(y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ))‖ ≤ 4 * CM := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0']
          calc y * ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)‖
              ≤ y * (CM / (a * y ^ 3)) := mul_le_mul_of_nonneg_left hHlog hy0'.le
            _ = CM / (a * y ^ 2) := by field_simp [hy0'.ne', ha0.ne']
            _ ≤ 4 * CM := by
                rw [div_le_iff₀ (by positivity)]
                have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hyhalf]
                have hay2 : (1 / 4 : ℝ) ≤ a * y ^ 2 := by nlinarith only [hy2, ha_ge1]
                nlinarith only [hay2, hCM]
        exact (norm_add_le _ _).trans (add_le_add h2b hy_err)
      have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
          (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ ≤ ((B₀ + 3) + 2 * B₀ + 4 * CM) * a := by
        calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) * (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ := norm_sub_le _ _
          _ ≤ (B₀ + 1) * a + (1 - ν) * a * (2 * B₀ + 4 * CM) := by
              rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
              exact add_le_add hlin_coef (mul_le_mul_of_nonneg_left h1y (mul_nonneg h1ν_nn ha0.le))
          _ ≤ (B₀ + 1) * a + 1 * a * (2 * B₀ + 4 * CM) := by
              have hnn : 0 ≤ a * (2 * B₀ + 4 * CM) := by positivity
              have hle : 1 - ν ≤ 1 := by linarith only [h1ν_le]
              nlinarith only [hle, hnn]
          _ ≤ ((B₀ + 3) + 2 * B₀ + 4 * CM) * a := by linarith only [ha0]
      calc ‖physGamma a z x y‖ * _
          ≤ (CΓ / a) * (((B₀ + 3) + 2 * B₀ + 4 * CM) * a) :=
            mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
        _ = C₂ := by dsimp only [C₂, CΓ]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C := hC₂C
  · -- Region 3: `x ≤ y`
    intro hxy
    have hy_half : (1 / 2 : ℝ) ≤ y := by linarith [hx.1]
    have hy0' : 0 < y := by linarith
    obtain ⟨-, -, hSxi⟩ := hMag a ha3 b hb_mem x hx_half
    obtain ⟨-, hYnz, -, hYlog⟩ := hM1 a ha1 b hb_mem y hy_half
    have hYy_hi : ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) :=
      (recY_magnitude (B := B₀) hbn_le ha800 haB haCU y hy_half).2
    have hGam : ‖physGamma a z x y‖ ≤
        (8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
      rw [physGamma_of_ge_exp a z hxy, norm_mul, norm_neg, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      change ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ * _ ≤ _
      have hxy_pow : (x / y) ^ (2 * b.re) ≤ 2 * (1 + y) := by
        have hle1 : x / y ≤ 1 := (div_le_one hy0').mpr hxy
        rcases le_or_gt 0 (2 * b.re) with hnn | hneg
        · exact (Real.rpow_le_rpow (by positivity) hle1 hnn).trans (by rw [Real.one_rpow]; linarith)
        · have hyx2 : y / x ≤ 2 * (1 + y) := by rw [div_le_iff₀ hx0]; nlinarith [hx.1]
          calc (x / y) ^ (2 * b.re) = (y / x) ^ (-(2 * b.re)) := by
                rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
            _ ≤ (2 * (1 + y)) ^ (-(2 * b.re)) :=
                Real.rpow_le_rpow (by positivity) hyx2 (by linarith)
            _ ≤ (2 * (1 + y)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = 2 * (1 + y) := Real.rpow_one _
      have hcancel := rpow_kernel_cancel (r := b.re) ha0 hx0 hy0'
      have hnum : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ ≤
          (CH * Real.exp 1) * ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re)) := by
        calc _ ≤ (CH * (Real.sqrt a * x) ^ (2 * b.re - 1)) *
              (Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re)) :=
              mul_le_mul hSxi hYy_hi (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hax : a * (1 / 2) ≤ a * x := mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha0.le
      have hfrac : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ ≤
          (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by
        calc _ ≤ ((CH * Real.exp 1) *
              ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re))) /
              (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
          _ = (CH * Real.exp 1 / cW) *
              ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by ring
          _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (x / y) ^ (2 * b.re) / (a * x)) := by
              rw [hcancel]
          _ ≤ (CH * Real.exp 1 / cW) * (2 * (2 * (1 + y)) / (a * (1 / 2))) := by gcongr
          _ = (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by field_simp; ring
      exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    have h1y2 : 1 ≤ (1 + y) ^ 2 := by nlinarith only [hy0']
    have ha_sq : a ≤ a ^ 2 := by nlinarith only [ha_ge1]
    have ha1y2 : a ≤ a ^ 2 * (1 + y) ^ 2 := ha_sq.trans (le_mul_of_one_le_right (sq_nonneg a) h1y2)
    rcases eq_or_lt_of_le hxy with rfl | hgt
    · rw [frameKernel_diag a ν μ z hx0.ne' hW_nz, norm_mul]
      have hcoef : (B₀ + 1) * a ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + x) ^ 2 := by
        calc (B₀ + 1) * a ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a := by
              nlinarith only [ha0, hB₀_pos, hCM]
          _ ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * (a ^ 2 * (1 + x) ^ 2) :=
              mul_le_mul_of_nonneg_left ha1y2 (by positivity)
          _ = _ := by ring
      calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z x x‖
          ≤ ((B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + x) ^ 2) *
              ((8 * CH * Real.exp 1 / cW) / a * (1 + x) * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2))) :=
            mul_le_mul (hlin_coef.trans hcoef) hGam (norm_nonneg _) (by positivity)
        _ = C₃ * a * (1 + x) ^ 3 * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2)) := by
            dsimp only [C₃]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C * a * (1 + x) ^ 3 * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2)) := by gcongr
    · rw [frameKernel_of_gt_factored a ν μ z hgt hYnz, norm_mul]
      have h1y : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ ≤ 1 + 2 * B₀ + 4 * CM := by
        have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0'.ne'
        have e : (1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) =
            (1 - 2 * b) + (y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ)) := by
          field_simp; ring
        rw [e]
        have h12b : ‖(1 : ℂ) - 2 * b‖ ≤ 1 + 2 * B₀ := by
          calc ‖(1 : ℂ) - 2 * b‖ ≤ ‖(1 : ℂ)‖ + ‖2 * b‖ := norm_sub_le _ _
            _ ≤ 1 + 2 * B₀ := by rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith only [hbn_le]
        have hy_err : ‖(y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ))‖ ≤ 4 * CM := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0']
          calc y * ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤ y * (CM / (a * y ^ 3)) :=
                mul_le_mul_of_nonneg_left hYlog hy0'.le
            _ = CM / (a * y ^ 2) := by field_simp [hy0'.ne', ha0.ne']
            _ ≤ 4 * CM := by
                rw [div_le_iff₀ (by positivity)]
                have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_half]
                have hay2 : (1 / 4 : ℝ) ≤ a * y ^ 2 := by nlinarith only [hy2, ha_ge1]
                nlinarith only [hay2, hCM]
        exact (norm_add_le _ _).trans (add_le_add h12b hy_err)
      have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
          (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ ≤
          (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by
        have hinner : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ)‖ ≤
            (1 + 2 * B₀ + 4 * CM) + a * y ^ 2 := by
          calc _ ≤ ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ + ‖((a * y ^ 2 : ℝ) : ℂ)‖ :=
                norm_sub_le _ _
            _ ≤ (1 + 2 * B₀ + 4 * CM) + a * y ^ 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                linarith only [h1y]
        have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ hy0'.le (by linarith only [hy0']) 2
        calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) *
                (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ ≤ (B₀ + 1) * a + (1 - ν) * a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by
              rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
              exact add_le_add hlin_coef (mul_le_mul_of_nonneg_left hinner (mul_nonneg h1ν_nn ha0.le))
          _ ≤ (B₀ + 1) * a + 1 * a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by
              have hnn : 0 ≤ a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by positivity
              have hle : 1 - ν ≤ 1 := by linarith only [h1ν_le]
              nlinarith only [hle, hnn]
          _ = (B₀ + 2 + 2 * B₀ + 4 * CM) * a + a ^ 2 * y ^ 2 := by ring
          _ ≤ (B₀ + 2 + 2 * B₀ + 4 * CM) * (a ^ 2 * (1 + y) ^ 2) + a ^ 2 * (1 + y) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left ha1y2 (by positivity))
                (mul_le_mul_of_nonneg_left hy2 (sq_nonneg a))
          _ ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by
              have hnn : 0 ≤ a ^ 2 * (1 + y) ^ 2 := by positivity
              nlinarith only [hnn]
      calc ‖physGamma a z x y‖ * _
          ≤ ((8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) *
              ((B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2) :=
            mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
        _ = C₃ * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
            dsimp only [C₃]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by gcongr

end CompactKummer

/-! ### Section 2: Free-frame identity and local frame row on the compact annulus -/

section CompactFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

private lemma neg_mem_formDomain (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    -u ∈ formDomain ha := by
  have h := smul_mem_formDomain ha (-1 : ℂ) hu; rwa [neg_one_smul] at h

private lemma sub_mem_formDomain (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) : u - v ∈ formDomain ha := by
  rw [sub_eq_add_neg]; exact add_mem_formDomain ha hu (neg_mem_formDomain ha hv)

private lemma ouRep_neg_of_mem (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha)
    (hnu : -u ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (-u) x = -ouRep ha u x := by
  have h := ouRep_smul_of_mem ha (-1 : ℂ) hu (by simpa only [neg_one_smul] using hnu) hx
  simpa only [neg_one_smul, neg_one_mul] using h

private lemma ouRep_sub_of_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) (huv : u - v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := by
  have hnv := neg_mem_formDomain ha hv
  have hadd : u + -v ∈ formDomain ha := by simpa only [← sub_eq_add_neg] using huv
  calc ouRep ha (u - v) x = ouRep ha (u + -v) x := by rw [sub_eq_add_neg]
    _ = ouRep ha u x + ouRep ha (-v) x := ouRep_add_of_mem ha hu hnv hadd hx
    _ = ouRep ha u x - ouRep ha v x := by rw [ouRep_neg_of_mem ha hv hnv hx, sub_eq_add_neg]

/-- Threshold `a ≥ aRecY B₀` for polynomial bounds on `recY` and `recY1`. -/
noncomputable def aRecY (B₀ : ℝ) : ℝ :=
  max (max 800 (128 * (2 * B₀ + 1))) (2 * (528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)))

lemma aRecY_ge_800 (B₀ : ℝ) : 800 ≤ aRecY B₀ :=
  (le_max_left 800 _).trans (le_max_left _ _)

/-- Polynomial bounds on `recY` and `recY1` for `y ≥ 1/2`, `‖b‖ ≤ B₀`, `|Re b| ≤ 1/64`, `a ≥ aRecY B₀`. -/
lemma recY_recY1_poly_bound_compact {B₀ : ℝ} {b : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hb : ‖b‖ ≤ B₀) (hbre : |b.re| ≤ 1 / 64) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recY a b y‖ ≤ C * (1 + y) ∧ ‖recY1 a b y‖ ≤ C * (1 + y) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha0 : 0 < a := by linarith
  have ha128 : 128 * (2 * B₀ + 1) ≤ a := ((le_max_right 800 _).trans (le_max_left _ _)).trans haB
  have haCU : 2 * (528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)) ≤ a :=
    (le_max_right _ _).trans haB
  have hlog := recY_logDeriv_asymp hb ha8 ha128
  have hmag := recY_magnitude hb ha8 ha128 haCU
  let CU : ℝ := 528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)
  have hCU0 : 0 ≤ CU := by positivity
  have hbre1 : -b.re ≤ 1 / 2 := by linarith [(abs_le.mp hbre).1]
  let C1 : ℝ := Real.exp 1 * max a 1
  let C2 : ℝ := 4 * B₀ + 8 * CU / a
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
    have h2b : ‖2 * b / (y : ℂ)‖ ≤ 4 * B₀ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0,
        Complex.norm_ofNat, div_le_iff₀ hy0]
      nlinarith
    have hcu : CU / (a * y ^ 3) ≤ 8 * CU / a := by
      have hy3 : (1 / 8 : ℝ) ≤ y ^ 3 := by
        have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hy]
        nlinarith only [hy, hy2]
      rw [div_le_div_iff₀ (by positivity) ha0]
      calc CU * a = 8 * CU * (a * (1 / 8)) := by ring
        _ ≤ 8 * CU * (a * y ^ 3) := by gcongr
    calc ‖(recY1 a b y / recY a b y + 2 * b / (y : ℂ)) - 2 * b / (y : ℂ)‖
        ≤ ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ + ‖2 * b / (y : ℂ)‖ := norm_sub_le _ _
      _ ≤ CU / (a * y ^ 3) + 4 * B₀ := add_le_add hl h2b
      _ ≤ 8 * CU / a + 4 * B₀ := by linarith
      _ = C2 := by dsimp only [C2]; ring
  have hY1 : ‖recY1 a b y‖ ≤ C1 * C2 * (1 + y) := by
    have hnz : recY a b y ≠ 0 := (hlog y hy).1
    have hmul : recY1 a b y = (recY1 a b y / recY a b y) * recY a b y := by field_simp
    rw [hmul, norm_mul]
    calc ‖recY1 a b y / recY a b y‖ * ‖recY a b y‖
        ≤ C2 * (C1 * (1 + y)) := mul_le_mul hratio hY (norm_nonneg _) (by positivity)
      _ = C1 * C2 * (1 + y) := by ring
  exact ⟨hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)),
    hY1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩

/-- Integrability of `physGamma a z x y * P(y)` on `Ioc 0 x` and `Ioi x` on `compactKb`. -/
lemma integrableOn_physGamma_mul_poly_compact {B₀ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hzn : ‖z‖ ≤ 2 * B₀ * a) (hzre : |z.re| ≤ a / 32)
    {x : ℝ} (hx : 1 / 2 ≤ x) {P : ℝ → ℂ} (hPc : Continuous P) {CP : ℝ} {kP : ℕ}
    (hPbd : ∀ y : ℝ, 0 ≤ y → ‖P y‖ ≤ CP * (1 + y) ^ kP) :
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioc 0 x) ∧
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioi x) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : |b.re| ≤ 1 / 64 := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, abs_div, abs_of_pos (mul_pos two_pos ha), div_le_iff₀ (mul_pos two_pos ha)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_compact hB₀ haB hb_le hbre
  constructor
  · have hc : Continuous (fun y : ℝ => -(recY a b x / wronskian a b 1) *
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y * P y) := by
      have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
        continuous_iff_continuousAt.mpr fun y =>
          (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
      exact (continuous_const.mul hS).mul hPc
    exact (hc.integrableOn_Ioc (μ := volume)).congr_fun
      (fun y hy => by rw [physGamma_of_le a z hy.2]) measurableSet_Ioc
  · have hc : Continuous (fun y : ℝ => -(evenH a b x / wronskian a b 1) *
        recG a b y * P y) := by
      have hR : Continuous (recG a b) :=
        continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
      exact (continuous_const.mul hR).mul hPc
    let pR : ℝ := ‖evenH a b x / wronskian a b 1‖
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
    exact h1.congr_fun (fun y hy => by rw [physGamma_of_ge a z (le_of_lt hy)]) measurableSet_Ioi

set_option maxHeartbeats 2000000 in
/-- Action of `physGamma` on Hermite functions for arbitrary `‖z‖ ≤ 2 B₀ a`, `|Re z| ≤ a / 32`. -/
theorem physGamma_hermite_compact {B₀ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hzn : ‖z‖ ≤ 2 * B₀ * a) (hzre : |z.re| ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x)
    (n : ℕ) (hzn0 : z + 2 * (a : ℂ) * (n : ℂ) ≠ 0) :
    ∫ y in Ioi (0 : ℝ), physGamma a z x y * (hermFun a n y : ℂ) =
      (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have h2ab : 2 * (a : ℂ) * b = z := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    dsimp only [b]; field_simp
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : |b.re| ≤ 1 / 64 := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, abs_div, abs_of_pos (mul_pos two_pos ha), div_le_iff₀ (mul_pos two_pos ha)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_compact hB₀ haB hb_le hbre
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
  obtain ⟨hIL_int, hIR_int⟩ := integrableOn_physGamma_mul_poly_compact hB₀ haB hzn hzre hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  let fL : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (evenH1 a b y * (hermFun a n y : ℂ) - evenH a b y * (hermDeriv a n y : ℂ))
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
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]; rw [hH2, hh2]; push_cast; ring
  have hfL0 : fL 0 = 0 := by simp [fL, evenH1_zero, hermDeriv_at_zero]
  have hintL_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have he1 : Continuous (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) := by
      have : (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) =
          serSol 1 a 0 (2 * (a : ℂ) * b - a) := funext (evenH_mul_gaussWeight a b)
      rw [this]
      exact continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    exact (continuous_const.mul he1).mul hch_cont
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
            (hermFun a n y : ℂ)) := fun y hy => by
      rw [physGamma_of_le a z hy.2, ← evenH_mul_gaussWeight a b y]
      dsimp only [b]; field_simp [hzn0, hW]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, hFTCL]
  let fR : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (recY1 a b y * (hermFun a n y : ℂ) - recY a b y * (hermDeriv a n y : ℂ))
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
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]; rw [hY2, hh2]; push_cast; ring
  have hfR_cont : Continuous fR :=
    continuous_iff_continuousAt.mpr fun y => (hfRd y).continuousAt
  have hfR'_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have hr : Continuous (recY a b) :=
      continuous_iff_continuousAt.mpr fun y => (recY_hasDerivAt a b y).continuousAt
    exact (continuous_const.mul (hr.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (by fun_prop))))).mul hch_cont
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
    let km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (1 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (CY * (Ch + Cd))
    refine hdom.mono' hfR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    dsimp only [fR]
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
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hfR_cont.continuousWithinAt
      (fun y _ => hfRd y) hfR'_int hfR_lim
  have hIR_eq : ∫ y in Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
      (evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * fR x := by
    have hcongr : ∀ y ∈ Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
        -(evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
          ((z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) *
            (hermFun a n y : ℂ)) := fun y hy => by
      rw [physGamma_of_ge a z (le_of_lt hy), ← recY_mul_gaussWeight a b y]
      dsimp only [b]; field_simp [hzn0, hW]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hFTCR]; ring
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIL_int hIR_int,
    hIL_eq, hIR_eq]
  have hW_x : (gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x) =
      wronskian a b 1 := by rw [← wronskian_const a b x]; rfl
  dsimp only [fL, fR]
  have e : -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (evenH1 a b x * (hermFun a n x : ℂ) -
          evenH a b x * (hermDeriv a n x : ℂ))) +
      evenH a b x / wronskian a b 1 * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (recY1 a b x * (hermFun a n x : ℂ) -
          recY a b x * (hermDeriv a n x : ℂ))) =
      ((gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x)) /
        wronskian a b 1 * ((z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ)) := by ring
  rw [e, hW_x, div_self hW, one_mul]

set_option maxHeartbeats 2500000 in
/-- Action of `frameKernel` on Hermite functions for arbitrary `‖z‖ ≤ 2 B₀ a`, `|Re z| ≤ a / 32`. -/
theorem frameKernel_hermite_compact {B₀ ν μ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzn : ‖z‖ ≤ 2 * B₀ * a) (hzre : |z.re| ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x) (n : ℕ) :
    ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 B₀] : 0 < a) hz hz0 ν μ
          (hermiteBasis (by linarith [aRecY_ge_800 B₀] : 0 < a) n)) x =
      (ν : ℂ) * (hermFun a n x : ℂ) +
        ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a n y : ℂ) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : |b.re| ≤ 1 / 64 := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, abs_div, abs_of_pos (mul_pos two_pos ha), div_le_iff₀ (mul_pos two_pos ha)]
    linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_compact hB₀ haB hb_le hbre
  obtain ⟨Ch, hCh, kh, hhbd⟩ := hermFun_poly_bound ha n
  obtain ⟨Cd, hCd, kd, hdbd⟩ := hermDeriv_poly_bound ha n
  have hzn_ne : ∀ m : ℕ, z + 2 * (a : ℂ) * (m : ℂ) ≠ 0 := fun m hm => by
    have hp := frame_den_pos ha hz hz0 m
    rw [hm, norm_zero] at hp; exact lt_irrefl 0 hp
  have hch_cont : Continuous (fun y : ℝ => (hermFun a n y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermFun a n)
  have hcd_cont : Continuous (fun y : ℝ => (((y * hermDeriv a n y : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp (continuous_id.mul (continuous_hermDeriv a n))
  obtain ⟨hPG_L, hPG_R⟩ := integrableOn_physGamma_mul_poly_compact hB₀ haB hzn hzre hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  obtain ⟨hPGy_L, hPGy_R⟩ := integrableOn_physGamma_mul_poly_compact hB₀ haB hzn hzre hx hcd_cont
    (CP := Cd) (kP := 1 + kd) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, pow_add, pow_one]
      have h1 := hdbd y hy
      have hy1 : y ≤ 1 + y := by linarith
      calc y * |hermDeriv a n y| ≤ (1 + y) * (Cd * (1 + y) ^ kd) := by gcongr
        _ = Cd * ((1 + y) * (1 + y) ^ kd) := by ring
  let gL : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermFun a n y : ℂ))
  let gL' : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
          (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) * (hermFun a n y : ℂ) +
        (y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermDeriv a n y : ℂ))
  have hgLd : ∀ y : ℝ, HasDerivAt gL (gL' y) y := fun y => by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hS := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hS).mul hh).const_mul _).congr_deriv ?_
    simp only [gL', Pi.mul_apply]; ring
  have hgL'_cont : Continuous gL' := by
    have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hS1 : Continuous (serSol1 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    exact ((((hS.add (Complex.continuous_ofReal.mul hS1)).mul hch_cont).add
      ((Complex.continuous_ofReal.mul hS).mul hd_c))).const_mul _
  have hFTCL : ∫ y in Ioc (0 : ℝ) x, gL' y = gL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgLd y)
      (hgL'_cont.intervalIntegrable 0 x)
    have h0 : gL 0 = 0 := by simp [gL]
    rw [h0, sub_zero] at h; exact h
  let gR : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((y : ℂ) * recG a b y * (hermFun a n y : ℂ))
  let gR' : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
        (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ))
  have hgRd : ∀ y : ℝ, HasDerivAt gR (gR' y) y := fun y => by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hR := recG_hasDerivAt a b y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hR).mul hh).const_mul _).congr_deriv ?_
    simp only [gR', Pi.mul_apply]; ring
  have hgR_cont : Continuous gR :=
    continuous_iff_continuousAt.mpr fun y => (hgRd y).continuousAt
  have hgR'_cont : Continuous gR' := by
    have hR : Continuous (recG a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
    have hR1 : Continuous (recG1 a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG1_hasDerivAt a b y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    exact ((((hR.add (Complex.continuous_ofReal.mul hR1)).mul hch_cont).add
      ((Complex.continuous_ofReal.mul hR).mul hd_c))).const_mul _
  have hrecG_bd : ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recG a b y‖ ≤ CY * (1 + y) * gaussWeight a y ∧
      ‖recG1 a b y‖ ≤ (1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y := fun y hy => by
    have h0 : 0 ≤ y := by linarith
    have hG : recG a b y = recY a b y * (gaussWeight a y : ℂ) := (recY_mul_gaussWeight a b y).symm
    have hG1 : recG1 a b y = (recY1 a b y - ((a * y : ℝ) : ℂ) * recY a b y) * (gaussWeight a y : ℂ) := by
      have hd1 := recG_hasDerivAt a b y
      have hd2 := (recY_hasDerivAt a b y).mul (hasDerivAt_gaussWeight a y)
      have heq : recG a b = fun t => recY a b t * (gaussWeight a t : ℂ) :=
        funext fun t => (recY_mul_gaussWeight a b t).symm
      rw [heq] at hd1; rw [hd1.unique hd2]; push_cast; ring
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
  let pR : ℝ := ‖evenH a b x / wronskian a b 1‖
  have hgR_int : IntegrableOn gR (Ioi x) := by
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (2 + kh)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * CY * Ch)
    refine hdom.mono' hgR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    dsimp only [gR]
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy0]
    have h1 := (hrecG_bd y hyh).1
    have h2 := hhbd y hy0
    have hy1 : y ≤ 1 + y := by linarith
    calc pR * (y * ‖recG a b y‖ * |hermFun a n y|)
        ≤ pR * ((1 + y) * (CY * (1 + y) * gaussWeight a y) * (Ch * (1 + y) ^ kh)) := by gcongr
      _ = pR * CY * Ch * ((1 + y) ^ (2 + kh) * gaussWeight a y) := by rw [pow_add, sq]; ring
  have hgR'_int : IntegrableOn gR' (Ioi x) := by
    let km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (3 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * ((2 + a) * CY * Ch + CY * Cd))
    refine hdom.mono' hgR'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    dsimp only [gR']; rw [norm_mul, norm_neg]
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
              nlinarith [show (1 + y) * ((1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y) =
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
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hgR_cont.continuousWithinAt
      (fun y _ => hgRd y) hgR'_int hgR_lim
  have hgL_eq_gR : gL x = gR x := by
    dsimp only [gL, gR]
    rw [← evenH_mul_gaussWeight a b x, ← recY_mul_gaussWeight a b x]; ring
  have hae_L : (fun y => deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ))
      =ᵐ[volume.restrict (Ioc 0 x)]
      (fun y => gL' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy => ?_)
    dsimp only
    rw [(hasDerivAt_mul_physGamma_of_lt a z hy.2).deriv, physGamma_of_le a z hy.2.le]
    dsimp only [gL', b]; push_cast; ring
  have hIBP_L : ∫ y in Ioc (0 : ℝ) x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      gL x - ∫ y in Ioc (0 : ℝ) x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    rw [integral_congr_ae hae_L, integral_sub (hgL'_cont.integrableOn_Ioc (μ := volume)) hPGy_L, hFTCL]
  have hIBP_R : ∫ y in Ioi x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      -gR x - ∫ y in Ioi x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    have hcongr : ∀ y ∈ Ioi x, deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y *
        (hermFun a n y : ℂ) =
        gR' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := fun y hy => by
      rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
      dsimp only [gR', b]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hgR'_int hPGy_R, hFTCR]
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  have hPG_int : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a n y : ℂ)) (Ioi 0) := by
    rw [hunion]; exact hPG_L.union hPG_R
  have hD_int_L : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioc 0 x) :=
    ((hgL'_cont.integrableOn_Ioc (μ := volume)).sub hPGy_L).congr hae_L.symm
  have hD_int_R : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioi x) := by
    refine (hgR'_int.sub hPGy_R).congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
    dsimp only [gR', b]; push_cast; ring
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
        | k + 1 => ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z k) • hermiteBasis ha k) := fun m => by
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
      · subst h1; simp
      · by_cases h2 : j = k
        · subst h2; simp
        · simp [h1, h2]
  change ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha n)) x = _
  rw [hFK, physGamma_hermite_compact hB₀ haB hzn hzre hW hx n (hzn_ne n)]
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
    obtain ⟨hPGk_L, hPGk_R⟩ := integrableOn_physGamma_mul_poly_compact hB₀ haB hzn hzre hx hchk_cont
      (CP := Ck) (kP := kk) fun y hy => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hkbd y hy
    have hPG_k : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a k y : ℂ)) (Ioi 0) := by
      rw [hunion]; exact hPGk_L.union hPGk_R
    rw [hdil, integral_add (hPG_int.const_mul _) (hPG_k.const_mul _), integral_const_mul,
      integral_const_mul, physGamma_hermite_compact hB₀ haB hzn hzre hW hx (k + 1) (hzn_ne (k + 1)),
      physGamma_hermite_compact hB₀ haB hzn hzre hW hx k (hzn_ne k)]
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
    have hnz1 := hzn_ne (k + 1)
    have hnz0 := hzn_ne k
    push_cast at hnz1 hnz0 ⊢
    field_simp; ring

set_option maxHeartbeats 2000000 in
/-- **Free-frame kernel identity on the compact annulus**: for `a ≥ aRecY B₀`, `|Re z| ≤ a / 32`,
`δ * a ≤ ‖z‖ ≤ 2 B₀ a`, `ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `x ∈ [3/4, 5/4]`, and any `Y ∈ formDomain ha`:
`(B_z Y)(x) = ν Y(x) + ∫_0^∞ 𝓕_z(x, y) Y(y) dy`. -/
theorem frameB_identity_compact {B₀ δ ν μ C x : ℝ} {N_k : ℕ} {z : ℂ}
    (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a) (hδ : 0 < δ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzδ : δ * a ≤ ‖z‖)
    (hzn : ‖z‖ ≤ 2 * B₀ * a) (hzre : |z.re| ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hC0 : 0 ≤ C)
    (h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ (N_k + 4))
    (h2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C)
    (h3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Y : 𝓗} (hY : Y ∈ formDomain (by linarith [aRecY_ge_800 B₀] : 0 < a)) :
    ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 B₀] : 0 < a) hz hz0 ν μ Y) x =
      (ν : ℂ) * ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) Y x +
        ∫ y in Ioi (0 : ℝ),
          frameKernel a ν μ z x y * ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) Y y := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hμa : μ ≤ a := by linarith
  have hxh : 1 / 2 ≤ x := by linarith [hx.1]
  have hx0 : 0 ≤ x := by linarith
  have haNk : 1 ≤ a ^ N_k := one_le_pow₀ ha1
  have h1' : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ (C * a ^ N_k) * a ^ 4 :=
    fun y hy0 hy1 => (h1 y hy0 hy1).trans (le_of_eq (by rw [pow_add]; ring))
  have h2' : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ N_k :=
    fun y hy1 hy2 => (h2 y hy1 hy2).trans (le_mul_of_one_le_right hC0 haNk)
  have h3' : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      (C * a ^ N_k) * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := fun y hxy =>
    (h3 y hxy).trans (by
      have : C ≤ C * a ^ N_k := le_mul_of_one_le_right hC0 haNk
      have hy0' : 0 ≤ 1 + y := by linarith
      gcongr)
  obtain ⟨k, hk⟩ := frameKernel_inner_rep ha hx h1' h2' h3'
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
      let c := ((hermiteBasis ha).repr Y : ℕ → ℂ) N
      have hsplit : hTrunc ha Y (N + 1) = hTrunc ha Y N + c • hermiteBasis ha N := by
        unfold hTrunc; rw [Finset.sum_range_succ]
      have hN_mem : hTrunc ha Y N ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩
      have hbas_mem : hermiteBasis ha N ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩
      have hc_mem : c • hermiteBasis ha N ∈ formDomain ha := smul_mem_formDomain ha c hbas_mem
      have hN1_mem : hTrunc ha Y (N + 1) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y (N + 1)⟩
      have hBN_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hN_mem).1
      have hBbas_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hbas_mem).1
      have hBc_mem : c • frameB ha hz hz0 ν μ (hermiteBasis ha N) ∈ formDomain ha :=
        smul_mem_formDomain ha c hBbas_mem
      have hBN1_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hN1_mem).1
      have hker_bas : ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha N)) x =
          (ν : ℂ) * ouRep ha (hermiteBasis ha N) x + inner ℂ k (hermiteBasis ha N) := by
        rw [← hk (hermiteBasis ha N) hbas_mem, ouRep_hermiteBasis ha N hx0]
        have hcongr_ioi : Set.EqOn
            (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha (hermiteBasis ha N) y)
            (fun y : ℝ => frameKernel a ν μ z x y * (hermFun a N y : ℂ)) (Ioi 0) :=
          fun y hy => by dsimp only; rw [ouRep_hermiteBasis ha N (le_of_lt hy)]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr_ioi]
        exact frameKernel_hermite_compact hB₀ haB hz hz0 hzn hzre hW hxh N
      have hB_add : frameB ha hz hz0 ν μ (hTrunc ha Y (N + 1)) =
          frameB ha hz hz0 ν μ (hTrunc ha Y N) + c • frameB ha hz hz0 ν μ (hermiteBasis ha N) := by
        rw [hsplit, map_add, map_smul]
      rw [hB_add, ouRep_add_of_mem ha hBN_mem hBc_mem (by rw [← hB_add]; exact hBN1_mem) hx0,
        ouRep_smul_of_mem ha c hBbas_mem hBc_mem hx0, ih, hker_bas,
        hsplit, ouRep_add_of_mem ha hN_mem hc_mem (by rw [← hsplit]; exact hN1_mem) hx0,
        ouRep_smul_of_mem ha c hbas_mem hc_mem hx0, inner_add_right, inner_smul_right]
      ring
  obtain ⟨hlim_n, hlim_f⟩ := hTrunc_sub_tendsto ha hY
  have hY_lim : Tendsto (fun N => ouRep ha (hTrunc ha Y N) x) atTop (𝓝 (ouRep ha Y x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let E := 2 * Real.sqrt 2 * Real.exp (a * (x + 1) ^ 2 / 4)
    have hEpos : 0 < E := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_n) (ε / (2 * E)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_f) ((ε / (2 * E)) ^ 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsub_mem : Y - hTrunc ha Y N ∈ formDomain ha :=
      sub_mem_formDomain ha hY (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
    have hsub_eq : ouRep ha Y x - ouRep ha (hTrunc ha Y N) x =
        ouRep ha (Y - hTrunc ha Y N) x := by
      have h := ouRep_add_of_mem ha hsub_mem (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
        (by simpa [sub_add_cancel] using hY) hx0
      rw [sub_add_cancel] at h; linear_combination h
    rw [hsub_eq]
    have h1 := norm_ouRep_le ha hsub_mem hx0
    have hn1 : ‖Y - hTrunc ha Y N‖ < ε / (2 * E) := by
      have := hN₁ N (le_trans (le_max_left _ _) hN)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have hf1 : Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) < ε / (2 * E) := by
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      have hnn : 0 ≤ formNormSq ha (Y - hTrunc ha Y N) :=
        tsum_nonneg fun n => by have := ha.le; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      have := Real.sqrt_lt_sqrt hnn h2
      rwa [Real.sqrt_sq (by positivity)] at this
    calc ‖ouRep ha (Y - hTrunc ha Y N) x‖
        ≤ E * (‖Y - hTrunc ha Y N‖ + Real.sqrt (formNormSq ha (Y - hTrunc ha Y N))) := by
          dsimp only [E]; linarith
      _ < E * (ε / (2 * E) + ε / (2 * E)) := mul_lt_mul_of_pos_left (add_lt_add hn1 hf1) hEpos
      _ = ε := by field_simp; ring
  have hBY_lim : Tendsto (fun N => ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x)
      atTop (𝓝 (ouRep ha (frameB ha hz hz0 ν μ Y) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let E := 2 * Real.sqrt 2 * Real.exp (a * (x + 1) ^ 2 / 4)
    let M := 9 + 6 / δ
    have hEpos : 0 < E := by positivity
    have hMpos : 0 < M := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_n) (ε / (2 * E * M)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_f) ((ε / (8 * E)) ^ 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsub_mem : Y - hTrunc ha Y N ∈ formDomain ha :=
      sub_mem_formDomain ha hY (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
    obtain ⟨hBsub_mem, hBsub_f⟩ :=
      ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hsub_mem
    have hBY_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY).1
    have hBN_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa
      (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)).1
    have hsub_eq : ouRep ha (frameB ha hz hz0 ν μ Y) x -
        ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x =
        ouRep ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)) x := by
      have hadd : frameB ha hz hz0 ν μ (Y - hTrunc ha Y N) +
          frameB ha hz hz0 ν μ (hTrunc ha Y N) = frameB ha hz hz0 ν μ Y := by
        rw [← map_add, sub_add_cancel]
      have h := ouRep_add_of_mem ha hBsub_mem hBN_mem (by rw [hadd]; exact hBY_mem) hx0
      rw [hadd] at h; linear_combination h
    rw [hsub_eq]
    have h1 := norm_ouRep_le ha hBsub_mem hx0
    have hBn_op : ‖frameB ha hz hz0 ν μ‖ ≤ M :=
      ThermoBlowup.norm_frameB_le ha hδ hz hzδ hz0 hν1 hν2 hμ0 hμa
    have hBn : ‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖ < ε / (2 * E) := by
      have hn1 : ‖Y - hTrunc ha Y N‖ < ε / (2 * E * M) := by
        have := hN₁ N (le_trans (le_max_left _ _) hN)
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
      calc ‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖
          ≤ ‖frameB ha hz hz0 ν μ‖ * ‖Y - hTrunc ha Y N‖ := (frameB ha hz hz0 ν μ).le_opNorm _
        _ ≤ M * ‖Y - hTrunc ha Y N‖ := mul_le_mul_of_nonneg_right hBn_op (norm_nonneg _)
        _ < M * (ε / (2 * E * M)) := mul_lt_mul_of_pos_left hn1 hMpos
        _ = ε / (2 * E) := by field_simp
    have hBf : Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N))) <
        ε / (2 * E) := by
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      have hnn : 0 ≤ formNormSq ha (Y - hTrunc ha Y N) :=
        tsum_nonneg fun n => by have := ha.le; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      have hsq : Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) < ε / (8 * E) := by
        have := Real.sqrt_lt_sqrt hnn h2
        rwa [Real.sqrt_sq (by positivity)] at this
      calc Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)))
          ≤ Real.sqrt (16 * formNormSq ha (Y - hTrunc ha Y N)) := Real.sqrt_le_sqrt hBsub_f
        _ = 4 * Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ < 4 * (ε / (8 * E)) := mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = ε / (2 * E) := by field_simp; ring
    calc ‖ouRep ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)) x‖
        ≤ E * (‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖ +
            Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)))) := by
          dsimp only [E]; linarith
      _ < E * (ε / (2 * E) + ε / (2 * E)) := mul_lt_mul_of_pos_left (add_lt_add hBn hBf) hEpos
      _ = ε := by field_simp; ring
  have hinner_lim : Tendsto (fun N => inner ℂ k (hTrunc ha Y N)) atTop (𝓝 (inner ℂ k Y)) := by
    have htr_lim : Tendsto (fun N => hTrunc ha Y N) atTop (𝓝 Y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hlim_n.congr fun N => norm_sub_rev _ _
    exact ((continuous_const.inner continuous_id).tendsto Y).comp htr_lim
  have hrhs_lim : Tendsto (fun N => (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N))
      atTop (𝓝 ((ν : ℂ) * ouRep ha Y x + inner ℂ k Y)) :=
    (tendsto_const_nhds.mul hY_lim).add hinner_lim
  exact tendsto_nhds_unique hBY_lim (hrhs_lim.congr fun N => (htrunc_id N).symm)

/-- Form-domain energy bound for `Φ z g` on `|Re z| ≤ a / 16` (generalizing
`fuel_formNormSq_le_of_resolvent` from `‖z‖ ≤ a / 32` to the strip `|Re z| ≤ a / 16`). -/
lemma fuel_formNormSq_le_of_resolvent_strip (Pr : CoupledProfile) {ν CPhi : ℝ} {z : ℂ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzre : |z.re| ≤ a / 16)
    (hΦn : ‖Φ z‖ ≤ CPhi / a) (g : 𝓗) :
    formNormSq ha (Φ z g) ≤ 2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
  let u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
  have hres : z • (u : 𝓗) -
      commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g := HΦ.right z hzΦ g
  have hre := re_inner_neg_le_of_resolvent hres
  have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
  have hEint : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
    integral_nonneg fun x => by
      show 0 ≤ (Pr.μ - (Pr.μ - Pr.E x)) * ‖ouRep ha (u : 𝓗) x‖ ^ 2
      have := Pr.hE0 x
      have : 0 ≤ Pr.μ - (Pr.μ - Pr.E x) := by linarith
      positivity
  have hD0 : 0 ≤ formNormSq ha (u : 𝓗) := by
    unfold formNormSq; exact tsum_nonneg fun n => by have := ha.le; positivity
  have hu_le : ‖(u : 𝓗)‖ ≤ CPhi / a * ‖g‖ :=
    ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
  have h1ν : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
  have hc : |z.re| + ((1 - ν) * a / 2 + Pr.μ) ≤ a / 16 + a / 4 + 1 := by linarith
  have hstep1 : ν * formNormSq ha (u : 𝓗) ≤
      ‖(u : 𝓗)‖ * ‖g‖ + (a / 16 + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖(u : 𝓗)‖)
    linarith
  have hstep2 : ‖(u : 𝓗)‖ * ‖g‖ + (a / 16 + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 ≤
      (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
    have h1 : ‖(u : 𝓗)‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hu_le (norm_nonneg g)
        _ = CPhi / a * ‖g‖ ^ 2 := by ring
    have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a) ^ 2 * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        _ = (CPhi / a) ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a / 16 + a / 4 + 1)
    linarith
  have hhalf : (1 / 2 : ℝ) * formNormSq ha (u : 𝓗) ≤ ν * formNormSq ha (u : 𝓗) :=
    mul_le_mul_of_nonneg_right hν1 hD0
  linarith

set_option maxHeartbeats 3000000 in
/-- **Point-level local frame row bound on the compact annulus**: generalizes
`burnlow_frame_local_at` to `δ * a ≤ ‖z‖ ≤ 2 * B₀ * a`, `|Re z| ≤ a / 32`, with cold Kummer
ratio `CK * a ^ DK` and region-1 kernel bound `Cker * a ^ (N_k + 4)`. -/
theorem burncompact_frame_local_at (Pr : CoupledProfile) (S : Mult)
    {B₀ δ ν μ CK DK Cker CPhi CEY CEPhi Cloc Ps xc X₁ xh Bx εE εS M₀ x : ℝ} {N_k : ℕ} {z : ℂ}
    (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a) (hδ : 0 < δ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ : Pr.μ = μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hPEc : Continuous Pr.E)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzδ : δ * a ≤ ‖z‖)
    (hzn : ‖z‖ ≤ 2 * B₀ * a) (hzre : |z.re| ≤ a / 32)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hCker : 0 < Cker)
    (hK1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ (N_k + 4))
    (hK2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ Cker)
    (hK3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith [aRecY_ge_800 B₀] : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith [aRecY_ge_800 B₀] : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith [aRecY_ge_800 B₀] : 0 < a) hν1 hν2 Pr.Vm))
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
    (hloc : ∀ h : 𝓗, (∀ y ∈ Icc xc xh,
        ‖ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) y‖ ≤ Cloc * ‖h‖) ∧
      ‖ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Cloc * ‖h‖)
    (hM₀0 : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - μ - a) xc ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - μ - a) xc / serSol ν a 0 (z - μ - a) xc‖ ≤ M₀)
    (hCK0 : 0 < CK) (_hDK0 : 0 ≤ DK)
    (hHnz : freeH ν a (z - μ - a) xc ≠ 0)
    (hHrat : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤
      CK * a ^ DK * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖)
    (hε_rob : 2 * εE * Real.exp (2 * (1 + 2 * (a + (2 * B₀ * a + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2)
    (hε_diff : (2 * (2 * εE * Real.exp (2 * (1 + 2 * (a + (2 * B₀ * a + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
        2 * εE * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + (2 * B₀ * a + 1) + 1)) ≤ 1)
    (hεS_exp : Real.sqrt εS * Real.exp (2 * a) ≤ 1)
    (h : 𝓗) :
    ‖ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 B₀] : 0 < a) hz hz0 ν μ (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤
      (2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) *
          (Cloc + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
          (CEY + CEPhi * Real.sqrt εS)) * ‖h‖ := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hμa : μ ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxc0 : 0 ≤ xc := by linarith
  have hxh0 : 0 ≤ xh := by linarith [hxh.1]
  have hBx0 : 0 ≤ Bx := (Real.exp_pos _).le.trans hBx
  let S₁ := multRetained S X₁
  let S₂ := multDiscarded S X₁ εS hcoldS
  let Y : 𝓗 := Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)
  let Y₁ : 𝓗 := Φ z ((S₁.op : 𝓗 →L[ℂ] 𝓗) h)
  let Y₂ : 𝓗 := Φ z ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
  have hY_add : Y = Y₁ + Y₂ := by
    dsimp only [Y, Y₁, Y₂]; rw [← map_add]; congr 1; exact mult_split_op S hcoldS h
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hY₁_mem : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₁, HΦ.mem z hzΦ _⟩
  have hY₂_mem : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₂, HΦ.mem z hzΦ _⟩
  have hBY_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY_mem).1
  have hBY₁_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY₁_mem).1
  obtain ⟨hBY₂_mem, hBY₂_form⟩ := ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY₂_mem
  have hBY_add : frameB ha hz hz0 ν μ Y = frameB ha hz hz0 ν μ Y₁ + frameB ha hz hz0 ν μ Y₂ := by
    rw [hY_add, map_add]
  have hS₂h : ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εS * ‖h‖ :=
    ((S₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right S₂.norm_op_le (norm_nonneg h))
  have hY₂_norm : ‖Y₂‖ ≤ CPhi / a * (Real.sqrt εS * ‖h‖) := by
    calc ‖Y₂‖ ≤ ‖Φ z‖ * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := (Φ z).le_opNorm _
      _ ≤ (CPhi / a) * (Real.sqrt εS * ‖h‖) :=
          mul_le_mul hΦn hS₂h (norm_nonneg _) (by positivity)
  let CD : ℝ := Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  have hY₂_form : Real.sqrt (formNormSq ha Y₂) ≤ CD * (Real.sqrt εS * ‖h‖) := by
    have hf := fuel_formNormSq_le_of_resolvent_strip Pr ha hν1 hν2
      (by rw [hμ]; exact hμ1) HΦ hzΦ (by linarith) hΦn ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
    calc Real.sqrt (formNormSq ha Y₂)
        ≤ Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2) *
            ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2) := Real.sqrt_le_sqrt hf
      _ = CD * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ CD * (Real.sqrt εS * ‖h‖) := mul_le_mul_of_nonneg_left hS₂h hCD0
  have hexp_le_2a : ∀ y ∈ Icc (0 : ℝ) (5 / 4), Real.exp (a * (y + 1) ^ 2 / 4) ≤ Real.exp (2 * a) := by
    intro y hy; apply Real.exp_le_exp.mpr
    have : (y + 1) ^ 2 ≤ 8 := by nlinarith [hy.1, hy.2]
    nlinarith
  let CdiscY : ℝ := 2 * Real.sqrt 2 * (CPhi / a + CD)
  have hCdiscY0 : 0 ≤ CdiscY := by positivity
  have hY₂_pt : ∀ y ∈ Icc (0 : ℝ) (5 / 4), ‖ouRep ha Y₂ y‖ ≤ CdiscY * ‖h‖ := fun y hy => by
    have h1 := norm_ouRep_le ha hY₂_mem hy.1
    have h2 := hexp_le_2a y hy
    calc ‖ouRep ha Y₂ y‖
        ≤ 2 * Real.sqrt 2 * (‖Y₂‖ + Real.sqrt (formNormSq ha Y₂)) * Real.exp (a * (y + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * (CPhi / a * (Real.sqrt εS * ‖h‖) + CD * (Real.sqrt εS * ‖h‖)) *
            Real.exp (2 * a) := by gcongr
      _ = CdiscY * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by dsimp only [CdiscY]; ring
      _ ≤ CdiscY * 1 * ‖h‖ := by gcongr
      _ = CdiscY * ‖h‖ := by ring
  let CdiscB : ℝ := 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) + 4 * CD)
  have hBY₂_pt : ‖ouRep ha (frameB ha hz hz0 ν μ Y₂) x‖ ≤ CdiscB * ‖h‖ := by
    have h1 := norm_ouRep_le ha hBY₂_mem hx0
    have h2 := hexp_le_2a x ⟨hx0, hx.2⟩
    have hnB_op := ThermoBlowup.norm_frameB_le ha hδ hz hzδ hz0 hν1 hν2 hμ0 hμa
    have hnB : ‖frameB ha hz hz0 ν μ Y₂‖ ≤ (9 + 6 / δ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) :=
      ((frameB ha hz hz0 ν μ).le_opNorm Y₂).trans
        (mul_le_mul hnB_op hY₂_norm (norm_nonneg _) (by positivity))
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
      _ ≤ 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) +
            4 * (CD * (Real.sqrt εS * ‖h‖))) * Real.exp (2 * a) := by gcongr
      _ = CdiscB * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by dsimp only [CdiscB]; ring
      _ ≤ CdiscB * 1 * ‖h‖ := by gcongr
      _ = CdiscB * ‖h‖ := by ring
  have hY₁_eq_sub : ∀ y : ℝ, 0 ≤ y → ouRep ha Y₁ y = ouRep ha Y y - ouRep ha Y₂ y := fun y hy => by
    have := ouRep_add_of_mem ha hY₁_mem hY₂_mem (by rw [← hY_add]; exact hY_mem) hy
    rw [← hY_add] at this; linear_combination -this
  have hY₁_strip : ∀ y ∈ Icc xc xh, ‖ouRep ha Y₁ y‖ ≤ (Cloc + CdiscY) * ‖h‖ := fun y hy => by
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
  have hY₁_cold : ∀ y ∈ Icc 0 xc, ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    let u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ _⟩
    have hu₁_eq : z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u₁ = ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) :=
      HΦ.right z hzΦ _
    have hVm_eq : ∀ y, Pr.Vm.f y = μ - Pr.E y := fun y => by
      show Pr.μ - Pr.E y = μ - Pr.E y; rw [hμ]
    have hVc : Continuous Pr.Vm.f := by
      have : Pr.Vm.f = fun y => μ - Pr.E y := funext hVm_eq
      rw [this]; exact continuous_const.sub hPEc
    let g₁ : ℝ → ℂ := fun y => (S₁.f y : ℂ) * (h : ℝ → ℂ) y
    have hGg₁ : (((S₁.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] g₁ := S₁.op_ae h
    have hg₁0 : ∀ y ∈ Ico 0 X₁, g₁ y = 0 := fun y hy => by
      simp [g₁, S₁, multRetained, hy.1, hy.2]
    have hL : ‖z - (μ : ℂ)‖ ≤ 2 * B₀ * a + 1 := by
      calc ‖z - (μ : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 * B₀ * a + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
    have hE0_xc : ∀ y ∈ Icc 0 xc, 0 ≤ Pr.E y := fun y _ => Pr.hE0 y
    have hEε_xc : ∀ y ∈ Icc 0 xc, Pr.E y ≤ εE := fun y hy => hcoldE y ⟨hy.1, hy.2.trans hxc_lt.le⟩
    have hlogH : ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖ ≤ M₀ + 2 * a := by
      rw [freeH1_div_freeH hν0 hser]
      have hax : ‖((a * xc / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
        nlinarith
      exact (norm_add_le _ _).trans (add_le_add hev hax)
    let L := 2 * B₀ * a + 1
    let K := 1 + 2 * (a + L + εE)
    let K1 := 1 + 2 * (a + L + 1)
    have hKK1 : K ≤ K1 := by dsimp only [K, K1]; linarith
    have hA_le : ν⁻¹ * εE * xc * Real.exp (2 * K) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        Real.exp (a * xc ^ 2 / (2 * ν)) ≤
        2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a := by
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      have hexp1 : Real.exp (2 * K) ≤ Real.exp (2 * K1) := Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
        apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
        have hxc2 : xc ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hνxc : ν⁻¹ * εE * xc ≤ 2 * εE := by
        calc ν⁻¹ * εE * xc ≤ 2 * εE * 1 := by gcongr
          _ = 2 * εE := mul_one _
      gcongr
    have hrob := fuel_cold_robin_loc ha hν1 hν2 hVm_eq hVc hPEc u₁ hu₁_eq hGg₁ hxc0 hxc1 hxc_lt
      hg₁0 hE0_xc hEε_xc hL hHnz (hA_le.trans hε_rob)
    let δD : ℝ := 2 * (2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a) *
        (1 + (M₀ + 2 * a))
    have hD_le : ‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH1 ν a (z - μ - a) xc‖ ≤ δD * ‖ouRep ha Y₁ xc‖ := by
      have heq : ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc =
          freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc * ouRep ha Y₁ xc := by ring
      rw [heq]; refine hrob.trans ?_; dsimp only [δD]; gcongr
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
    have hS_H : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤ CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖ := by
      intro y hy
      refine (hHrat y hy).trans ?_
      have hexp1 : Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ xc ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have : 0 ≤ a * (xc ^ 2 - y ^ 2) / (2 * ν) := by positivity
        linarith
      calc CK * a ^ DK * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖
          ≤ CK * a ^ DK * 1 * ‖freeH ν a (z - μ - a) xc‖ := by gcongr
        _ = CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖ := by ring
    have hdiff := cold_difference_bound hν1 hν2 ha.le hxc0 hxc1 hL
      (fun y hy => hdom.2.2.1 y hy.1) hy₁_ode
      ((ouRep_spec ha hY₁_mem).1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self)
      hE0_xc hEε_xc
      (fun y _ => freeH_hasDerivAt hν0 a (z - μ - a) y)
      (fun y _ => freeH_cold_form (a := a) hν0 (z - μ) y)
      (continuous_freeH hν0 a (z - μ - a)).continuousOn
      (continuous_freeH1 hν0 a (z - μ - a)).continuousOn hS_H hHnz
    have hHxc_pos : 0 < ‖freeH ν a (z - μ - a) xc‖ := norm_pos_iff.mpr hHnz
    intro y hy
    have hdy := hdiff y hy
    have hscale : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ ≤
        CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by
      rw [norm_mul, norm_div]
      calc ‖ouRep ha Y₁ xc‖ / ‖freeH ν a (z - μ - a) xc‖ * ‖freeH ν a (z - μ - a) y‖
          ≤ ‖ouRep ha Y₁ xc‖ / ‖freeH ν a (z - μ - a) xc‖ *
              (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) :=
            mul_le_mul_of_nonneg_left (hS_H y hy) (by positivity)
        _ = CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by field_simp [norm_ne_zero_iff.mpr hHnz]
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K, L]; have h0 : 0 ≤ 2 * (a + (2 * B₀ * a + 1) + εE) := by positivity
      linarith only [h0]
    have h2nd : 2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
        (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) / K ≤
        2 * εE * (CK * a ^ DK) * ‖ouRep ha Y₁ xc‖ := by
      have hcancel : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
          (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) = CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by
        rw [norm_div]; field_simp [hHxc_pos.ne']
      rw [mul_assoc (2 * εE), hcancel, ← mul_assoc (2 * εE)]
      exact div_le_self (by positivity) hK_ge1
    have hrest : ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH ν a (z - μ - a) y‖ ≤ ‖ouRep ha Y₁ xc‖ := by
      have hexp : Real.exp K ≤ Real.exp K1 := Real.exp_le_exp.mpr hKK1
      refine hdy.trans ?_
      calc _ ≤ (δD * ‖ouRep ha Y₁ xc‖ + 2 * εE * (CK * a ^ DK) * ‖ouRep ha Y₁ xc‖) * Real.exp K1 := by
              gcongr
        _ = ((δD + 2 * εE * (CK * a ^ DK)) * Real.exp K1) * ‖ouRep ha Y₁ xc‖ := by ring
        _ ≤ 1 * ‖ouRep ha Y₁ xc‖ := mul_le_mul_of_nonneg_right hε_diff (norm_nonneg _)
        _ = ‖ouRep ha Y₁ xc‖ := one_mul _
    have hY₁_y : ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ DK + 1) * ‖ouRep ha Y₁ xc‖ := by
      have htri : ‖ouRep ha Y₁ y‖ ≤
          ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ +
          ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
          (ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
      linarith
    have hY₁_xc := hY₁_strip xc ⟨le_rfl, hxc_lt.le.trans hX₁_le⟩
    exact hY₁_y.trans (mul_le_mul_of_nonneg_left hY₁_xc (by positivity))
  -- Apply `frameB_identity_compact` to `Y₁` and split `Ioi 0 = Ioc 0 xc ∪ Ioc xc xh ∪ Ioi xh`
  have hId := frameB_identity_compact hB₀ haB hδ hν1 hν2 hμ0 hμ1 hz hz0 hzδ hzn hzre hW hx
    hCker.le hK1 hK2 hK3 hY₁_mem
  have haNk : 1 ≤ a ^ N_k := one_le_pow₀ ha1
  have h1' : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ (Cker * a ^ N_k) * a ^ 4 :=
    fun y hy0 hy1 => (hK1 y hy0 hy1).trans (le_of_eq (by rw [pow_add]; ring))
  have h2' : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ N_k :=
    fun y hy1 hy2 => (hK2 y hy1 hy2).trans (le_mul_of_one_le_right hCker.le haNk)
  have h3' : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      (Cker * a ^ N_k) * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := fun y hxy =>
    (hK3 y hxy).trans (by
      have : Cker ≤ Cker * a ^ N_k := le_mul_of_one_le_right hCker.le haNk
      have hy0' : 0 ≤ 1 + y := by linarith
      gcongr)
  have hint_all : IntegrableOn (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioi 0) := by
    obtain ⟨k, hk⟩ := frameKernel_inner_rep ha hx h1' h2' h3'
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
    have hY_cont : ContinuousOn (ouRep ha Y₁) (Ioi 0) := (ouRep_spec ha hY₁_mem).1.mono Ioi_subset_Ici_self
    have hmeas : AEStronglyMeasurable (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y)
        (volume.restrict (Ioi 0)) :=
      hKmeas.mul (hY_cont.aestronglyMeasurable measurableSet_Ioi)
    have hY2_int : IntegrableOn (fun y => ouW a y * ‖ouRep ha Y₁ y‖ ^ 2) (Ioi 0) := by
      have hmem := Lp.memLp Y₁
      have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
      unfold ouMeasure at hint
      rw [integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
      have hint_on : IntegrableOn (fun y : ℝ => ‖(Y₁ : ℝ → ℂ) y‖ ^ 2 *
          (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
      have hint' : IntegrableOn (fun y : ℝ => ouW a y * ‖(Y₁ : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
        hint_on.congr_fun (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
          measurableSet_Ioi
      have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp (ouRep_spec ha hY₁_mem).2.1
      refine hint'.congr ?_
      filter_upwards [hwd] with y hy; rw [hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne']
    have hK2_int : IntegrableOn (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) := by
      have hK2m : AEStronglyMeasurable (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y)
          (volume.restrict (Ioi 0)) := by
        have h1 : (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) =
            fun y => ‖frameKernel a ν μ z x y‖ ^ 2 * (ouW a y)⁻¹ := funext fun y => div_eq_mul_inv _ _
        rw [h1]
        exact (hKmeas.norm.pow 2).mul
          ((continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne').aestronglyMeasurable
      have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0).symm
      rw [hunion]; refine IntegrableOn.union ?_ ?_
      · let B : ℝ := (max (Cker * a ^ (N_k + 4)) Cker) ^ 2 * Real.exp (a * x ^ 2 / 2)
        refine (continuousOn_const (c := B)).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.mono'
          (hK2m.mono_set Ioc_subset_Ioi_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
        have hKb : ‖frameKernel a ν μ z x y‖ ≤ max (Cker * a ^ (N_k + 4)) Cker := by
          rcases le_or_gt y (1 / 2) with h1y | h1y
          · exact (hK1 y hy.1.le h1y).trans (le_max_left _ _)
          · exact (hK2 y h1y.le hy.2).trans (le_max_right _ _)
        have hinv : (ouW a y)⁻¹ ≤ Real.exp (a * x ^ 2 / 2) := by
          unfold ouW; rw [← Real.exp_neg, neg_neg]
          apply Real.exp_le_exp.mpr
          have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
          nlinarith
        rw [div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKb 2) hinv
          (inv_nonneg.mpr (ouW_pos a y).le) (sq_nonneg _)
      · refine (((integrableOn_poly_mul_gaussWeight ha 6).mono_set (Ioi_subset_Ioi hx0)).const_mul
            ((Cker * a) ^ 2 * Real.exp (a * x ^ 2))).mono'
          (hK2m.mono_set (Ioi_subset_Ioi hx0)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
        have hK3y := hK3 y (le_of_lt hy)
        have hsq : ‖frameKernel a ν μ z x y‖ ^ 2 ≤
            (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
          calc ‖frameKernel a ν μ z x y‖ ^ 2
              ≤ (Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hK3y 2
            _ = (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
                rw [mul_pow, mul_pow, mul_pow, show Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2 =
                  Real.exp (-(a * (y ^ 2 - x ^ 2))) by rw [sq, ← Real.exp_add]; congr 1; ring]
                ring
        have hexp : Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y =
            Real.exp (a * x ^ 2) * gaussWeight a y := by
          unfold ouW gaussWeight
          rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y
            ≤ (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y :=
              div_le_div_of_nonneg_right hsq (ouW_pos a y).le
          _ = (Cker * a) ^ 2 * Real.exp (a * x ^ 2) * ((1 + y) ^ 6 * gaussWeight a y) := by
              rw [mul_div_assoc, hexp]; ring
    refine (hK2_int.add hY2_int).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hw := ouW_pos a y
    simp only [Pi.add_apply, norm_mul]
    have hsq := sq_nonneg (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y) -
      Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖)
    have hsub_sq : (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)) ^ 2 =
        ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
      rw [div_pow, Real.sq_sqrt hw.le]
    have hmul_sq : (Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖) ^ 2 = ouW a y * ‖ouRep ha Y₁ y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw.le]
    have hcross : (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)) *
        (Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖) = ‖frameKernel a ν μ z x y‖ * ‖ouRep ha Y₁ y‖ := by
      field_simp [(Real.sqrt_pos.mpr hw).ne']
    nlinarith
  have hI_split : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * ouRep ha Y₁ y =
      ((∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
       (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)) +
      (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y) := by
    have hu1 : Ioi (0 : ℝ) = Ioc 0 xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxh0).symm
    have hu2 : Ioc (0 : ℝ) xh = Ioc 0 xc ∪ Ioc xc xh :=
      (Ioc_union_Ioc_eq_Ioc hxc0 (hxc_lt.le.trans hX₁_le)).symm
    have hi_le := hint_all.mono_set (Ioc_subset_Ioi_self : Ioc 0 xh ⊆ Ioi 0)
    have hi_gt := hint_all.mono_set (Ioi_subset_Ioi hxh0)
    have hi_c := hi_le.mono_set (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hi_m := hi_le.mono_set (Ioc_subset_Ioc_left hxc0)
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_le hi_gt,
      hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_c hi_m]
  have hI_cold : ‖∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc 0 xc, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        Cker * a ^ (N_k + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖)) := fun y hy => by
      rw [norm_mul]
      have hK : ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ (N_k + 4) := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact hK1 y hy.1.le hy1
        · rcases le_or_gt y x with hyx | hxy
          · exact (hK2 y hy1.le hyx).trans (le_mul_of_one_le_right hCker.le (one_le_pow₀ ha1))
          · refine (hK3 y hxy.le).trans ?_
            have h1y : (1 + y) ^ 3 ≤ 8 := by
              have hle : 1 + y ≤ 2 := by linarith [hy.2]
              have h3 : (1 + y) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hy.1]) hle 3
              linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
            have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
              have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
              linarith
            have ha3 : 8 * a ≤ a ^ (N_k + 4) := by
              have h8 : (8 : ℝ) ≤ a ^ (N_k + 3) :=
                (by linarith : (8 : ℝ) ≤ a).trans (by
                  calc a = a ^ 1 := (pow_one a).symm
                    _ ≤ a ^ (N_k + 3) := pow_le_pow_right₀ ha1 (by omega))
              calc 8 * a ≤ a ^ (N_k + 3) * a := mul_le_mul_of_nonneg_right h8 ha.le
                _ = a ^ (N_k + 4) := by rw [← pow_succ]
            calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
                ≤ Cker * a * 8 * 1 := by gcongr
              _ = Cker * (8 * a) := by ring
              _ ≤ Cker * a ^ (N_k + 4) := mul_le_mul_of_nonneg_left ha3 hCker.le
      exact mul_le_mul hK (hY₁_cold y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hi_c := (hint_all.mono_set Ioc_subset_Ioi_self).mono_set
      (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hconst : IntegrableOn
        (fun _ : ℝ => Cker * a ^ (N_k + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) (Ioc 0 xc) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_c.norm hconst measurableSet_Ioc hpt)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0, sub_zero] at h1
    calc _ ≤ xc * (Cker * a ^ (N_k + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) := h1
      _ ≤ 1 * (Cker * a ^ (N_k + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) :=
          mul_le_mul_of_nonneg_right hxc1 (by positivity)
      _ = Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by ring
  have hI_mid : ‖∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc xc xh, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := fun y hy => by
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
    have hi_m := (hint_all.mono_set (Ioc_subset_Ioi_self : Ioc 0 xh ⊆ Ioi 0)).mono_set (Ioc_subset_Ioc_left hxc0)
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
  have hBY_rep : ouRep ha (frameB ha hz hz0 ν μ Y) x =
      ouRep ha (frameB ha hz hz0 ν μ Y₁) x + ouRep ha (frameB ha hz hz0 ν μ Y₂) x := by
    rw [hBY_add, ouRep_add_of_mem ha hBY₁_mem hBY₂_mem (by rw [← hBY_add]; exact hBY_mem) hx0]
  have hdiag : ‖(ν : ℂ) * ouRep ha Y₁ x‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    calc ν * ‖ouRep ha Y₁ x‖ ≤ 1 * ((Cloc + CdiscY) * ‖h‖) :=
          mul_le_mul hν2 hY₁_at_x (norm_nonneg _) zero_le_one
      _ = (Cloc + CdiscY) * ‖h‖ := one_mul _
  have hBY₁_bd : ‖ouRep ha (frameB ha hz hz0 ν μ Y₁) x‖ ≤
      (1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) * ((Cloc + CdiscY) * ‖h‖) +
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
  exact htot.trans (le_of_eq (by dsimp only [CdiscB, CdiscY, CD]; ring))

end CompactFrame

/-! ### Section 3: Compact-annulus scalar energy, local rows, `√r` HS, and burning elimination -/

section CompactScalarAndElim

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Weighted `√E` energy bounds on the strip `|Re z| ≤ a / 16` from `‖Φ z‖ ≤ CPhi / a`. -/
theorem compact_fuel_energy_at (Pr : CoupledProfile) {CPhi : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm))
    (hzre : |z.re| ≤ a / 16) (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a) :
    let K1 : ℝ := CPhi + 2 * CPhi ^ 2
    let K2 : ℝ := 2 * K1
    let CE : ℝ := Real.sqrt K1 + (1 + K2)
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ CE / Real.sqrt a ∧
    ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CE / Real.sqrt a ∧
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CE := by
  intro K1 K2 CE
  have ha : 0 < a := by linarith
  have hSE : ∀ v : 𝓗, v ∈ formDomain ha →
      ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha v x‖ ^ 2 ∂(ouMeasure a) =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v‖ ^ 2 := fun v hv => by
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    congr 1; funext x
    show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hSEadj : ContinuousLinearMap.adjoint (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) = (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) :=
    adjoint_mulOp' Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound
  have hD0 : ∀ v : 𝓗, 0 ≤ formNormSq ha v := fun v => by
    unfold formNormSq; exact tsum_nonneg fun n => by have := ha.le; positivity
  have hcz : |z.re| + ((1 - ν) * a / 2 + Pr.μ) ≤ 2 * a := by
    have : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
    linarith
  have hSEΦ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ Real.sqrt K1 / Real.sqrt a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    let u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
    have hre := re_inner_neg_le_of_resolvent (HΦ.right z hzΦ g)
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
    rw [hSE (u : 𝓗) (mem_formDomain_of_ouDomain ha u)] at hen
    have hu : ‖(u : 𝓗)‖ ≤ CPhi / a * ‖g‖ :=
      ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ K1 / a * ‖g‖ ^ 2 := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ ‖(u : 𝓗)‖ * ‖g‖ + (2 * a) * ‖(u : 𝓗)‖ ^ 2 := by
        have hD : 0 ≤ ν * formNormSq ha (u : 𝓗) := mul_nonneg (by linarith) (hD0 _)
        have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖(u : 𝓗)‖)
        linarith
      have h2 : ‖(u : 𝓗)‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
        calc ‖(u : 𝓗)‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg g)
          _ = CPhi / a * ‖g‖ ^ 2 := by ring
      have h3 : (2 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (2 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by
        have hu2 : ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        calc (2 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (2 * a) * (CPhi / a * ‖g‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hu2 (by positivity)
          _ = (2 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by field_simp
      dsimp only [K1]; linarith [show (CPhi + 2 * CPhi ^ 2) / a * ‖g‖ ^ 2 =
        CPhi / a * ‖g‖ ^ 2 + 2 * CPhi ^ 2 / a * ‖g‖ ^ 2 by ring]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      Real.sqrt_div' _ ha.le] at hrt
    exact hrt
  have hΦSE : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ Real.sqrt K1 / Real.sqrt a := by
    have hadj : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.adjoint (Φ z))‖ := by
      rw [← ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint_comp, hSEadj]
    rw [hadj]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    let w : 𝓗 := ContinuousLinearMap.adjoint (Φ z) g
    have hrel : ∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0
        Pr.Vm.bound u) w = inner ℂ (u : 𝓗) (conj z • w - g) := by
      intro u
      have hl := HΦ.left z hzΦ u
      have h1 : inner ℂ (u : 𝓗) g =
          inner ℂ (z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) w := by
        dsimp only [w]; rw [ContinuousLinearMap.adjoint_inner_right]
        exact congrArg (fun v => inner ℂ v g) hl.symm
      rw [inner_sub_left, inner_smul_left] at h1
      rw [inner_sub_right, inner_smul_right]
      linear_combination h1
    have hw_mem : w ∈ ouDomain ha :=
      adjoint_mem_ouDomain (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
        (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel
    let wu : ouDomain ha := ⟨w, hw_mem⟩
    have hform := adjoint_form (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
      (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel hw_mem
    have hre := re_inner_neg_le_of_adjoint hform
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ wu hre
    rw [hSE w (mem_formDomain_of_ouDomain ha wu)] at hen
    have hΦadj_n : ‖ContinuousLinearMap.adjoint (Φ z)‖ ≤ CPhi / a := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hΦn
    have hw_le : ‖w‖ ≤ CPhi / a * ‖g‖ :=
      ((ContinuousLinearMap.adjoint (Φ z)).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hΦadj_n (norm_nonneg g))
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) w‖ ^ 2 ≤ K1 / a * ‖g‖ ^ 2 := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) w‖ ^ 2 ≤ ‖w‖ * ‖g‖ + (2 * a) * ‖w‖ ^ 2 := by
        have hD : 0 ≤ ν * formNormSq ha w := mul_nonneg (by linarith) (hD0 _)
        have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖w‖)
        linarith
      have h2 : ‖w‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
        calc ‖w‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg g)
          _ = CPhi / a * ‖g‖ ^ 2 := by ring
      have h3 : (2 * a) * ‖w‖ ^ 2 ≤ (2 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by
        have hw2 : ‖w‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        calc (2 * a) * ‖w‖ ^ 2 ≤ (2 * a) * (CPhi / a * ‖g‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hw2 (by positivity)
          _ = (2 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by field_simp
      dsimp only [K1]; linarith [show (CPhi + 2 * CPhi ^ 2) / a * ‖g‖ ^ 2 =
        CPhi / a * ‖g‖ ^ 2 + 2 * CPhi ^ 2 / a * ‖g‖ ^ 2 by ring]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      Real.sqrt_div' _ ha.le] at hrt
    exact hrt
  have hSEΦSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ 1 + K2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    let u : ouDomain ha := ⟨Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h), HΦ.mem z hzΦ _⟩
    have hre' : (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤
        (inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)).re + |z.re| * ‖(u : 𝓗)‖ ^ 2 :=
      re_inner_neg_le_of_resolvent' (HΦ.right z hzΦ ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h))
    have hinner : (inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)).re ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ := by
      have h1 : inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h) =
          inner ℂ ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)) h := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hSEadj]
      rw [h1]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u
      (by linarith : (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ + |z.re| * ‖(u : 𝓗)‖ ^ 2)
    rw [hSE (u : 𝓗) (mem_formDomain_of_ouDomain ha u)] at hen
    have hu : ‖(u : 𝓗)‖ ≤ Real.sqrt K1 / Real.sqrt a * ‖h‖ :=
      (((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hΦSE (norm_nonneg h))
    have hu2 : (2 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ K2 * ‖h‖ ^ 2 := by
      have h1 : ‖(u : 𝓗)‖ ^ 2 ≤ (Real.sqrt K1 / Real.sqrt a * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu 2
      have h2 : (Real.sqrt K1 / Real.sqrt a * ‖h‖) ^ 2 = K1 / a * ‖h‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le]
      calc (2 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (2 * a) * (K1 / a * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) (by positivity)
        _ = K2 * ‖h‖ ^ 2 := by dsimp only [K2]; field_simp
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ + K2 * ‖h‖ ^ 2 := by
      have hD : 0 ≤ ν * formNormSq ha (u : 𝓗) := mul_nonneg (by linarith) (hD0 _)
      have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖(u : 𝓗)‖)
      linarith
    exact le_of_sq_le_mul_add (norm_nonneg _) (norm_nonneg h) (by positivity) hsq
  have h1 : Real.sqrt K1 ≤ CE := by dsimp only [CE]; linarith [show (0 : ℝ) ≤ 1 + K2 by positivity]
  have h2 : 1 + K2 ≤ CE := by dsimp only [CE]; linarith [Real.sqrt_nonneg K1]
  exact ⟨hSEΦ.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg a)),
    hΦSE.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg a)),
    hSEΦSE.trans h2⟩

set_option maxHeartbeats 1500000 in
/-- **Window diagonal bound on the compact annulus**: generalizes
`BurnLowREnergy.window_diag_bound` to `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz * a^2` via `stripBurnNative`
and `strip_delta_local_bound`! -/
theorem burncompact_window_diag_at (Pr : CoupledProfile) {ν Ps Z Kz Lb ε M₀ : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hKz : 1 ≤ Kz) (hre : -(a / 4) ≤ z.re) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hL_bound : ‖z - (Pr.μ : ℂ)‖ ≤ Lb * a + 1)
    (hεA : 2 * ε * Real.exp (2 * (1 + 2 * (a + (Lb * a + 1) + 1))) *
      (1 + M₀ + 2 * a) * Real.exp a ≤ 1 / 2)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) {j : 𝓗} (hjf : j ∈ formDomain ha)
    (hj : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) (xof Ps innerC0 η) =
      inner ℂ j g) :
    ‖conjRep ha j (xof Ps innerC0 η)‖ ≤ 2016 * Real.exp 1 * (Z + 1) / Ps := by
  have hν0 : 0 < ν := by linarith
  let N := stripBurnNative Pr z ha400 hν1 hν2 hμ0 hμ1 hKz hre hzhi hPs hZP hhot
  have hCtr : N.Ctr = 42 := by unfold StripNative.Ctr N stripBurnNative; norm_num
  have hZ1 : 0 < Z + 1 := by linarith
  have hc : N.Cut (Z + 1) :=
    { hZh := by show |(20 : ℝ)| + 2 < Z + 1; rw [abs_of_pos (by norm_num)]; linarith
      hZP := by show Z + 1 + |innerC0| ≤ Ps / 2; linarith }
  have hq : ∀ t, -(Z + 1) ≤ t → N.q t = Pr.E (N.xx t) / (ν * N.P ^ 2) := fun t ht => by
    show Pr.E (xof Ps innerC0 t) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) t = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  let xc := N.xx (-(Z + 1))
  have hxc_eq : xc = xof Ps innerC0 (-(Z + 1)) := rfl
  have hxc2 : 1 / 2 ≤ xc := strip_cut_xx_ge hc
  have hxc0 : 0 ≤ xc := by linarith
  have hxc1 : xc ≤ 1 := by
    have h1 : -(Z + 1) - innerC0 ≤ 0 := by linarith [innerC0_bounds.1]
    show 1 + (-(Z + 1) - innerC0) / Ps ≤ 1
    linarith [div_nonpos_of_nonpos_of_nonneg h1 hPs.le]
  have hxc_lt : xc < xof Ps innerC0 (-Z) := by
    show 1 + (-(Z + 1) - innerC0) / Ps < 1 + (-Z - innerC0) / Ps
    have := div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs
    linarith
  have hy0 : 0 ≤ N.xx η := by
    have : xc ≤ N.xx η := N.xx_mono (by linarith [hη.1])
    linarith
  let Hν := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc
  have hHnz : freeH ν a (z - Pr.μ - a) xc ≠ 0 := by
    unfold freeH; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hHν_le : ‖Hν‖ ≤ M₀ + 2 * a := by
    dsimp only [Hν, xc]; change ‖freeH1 ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀ + 2 * a
    rw [freeH1_div_freeH hν0 hser]
    have hax : ‖((a * xof Ps innerC0 (-(Z + 1)) / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
      have h0 : 0 ≤ xof Ps innerC0 (-(Z + 1)) := hxc0
      have h1 : xof Ps innerC0 (-(Z + 1)) ≤ 1 := hxc1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
      nlinarith
    exact (norm_add_le _ _).trans (add_le_add hev hax)
  let L := Lb * a + 1
  have hA_le : ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖Hν‖) * Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hexp1 : Real.exp (2 * (1 + 2 * (a + L + ε))) ≤ Real.exp (2 * (1 + 2 * (a + L + 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
      apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
      have hxc2' : xc ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hνxc : ν⁻¹ * ε * xc ≤ 2 * ε := by
      calc ν⁻¹ * ε * xc ≤ 2 * ε * 1 := by gcongr
        _ = 2 * ε := mul_one _
    calc ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
            Real.exp (a * xc ^ 2 / (2 * ν))
        ≤ 2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a := by
          have : 1 + ‖Hν‖ ≤ 1 + M₀ + 2 * a := by linarith
          gcongr
      _ ≤ 1 / 2 := hεA
  let δ : ℝ := 1 + M₀ + 2 * a
  have hδ0 : 0 ≤ δ := by positivity
  have hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) *
      (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) ≤ 1 / 2 := by
    rw [hCtr]
    have hθ : ‖N.θc‖ = a / (4 * Ps) := by
      show ‖((a / (4 * Ps) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hPeq : N.P = Ps := rfl
    rw [hθ, hPeq]
    have haν : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
    have hsum_le : a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 7 * a + 2) / Ps := by
      have h1 : a / (4 * Ps) ≤ a / Ps := by
        rw [div_le_div_iff₀ (by positivity) hPs]; nlinarith
      have h2 : (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 6 * a + 2) / Ps :=
        div_le_div_of_nonneg_right (by dsimp only [δ]; linarith) hPs.le
      have h3 : a / Ps + (2 * M₀ + 6 * a + 2) / Ps = (2 * M₀ + 7 * a + 2) / Ps := by ring
      linarith
    have he : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    calc 12 * Real.exp 1 * 42 * (Z + 1) * (a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps)
        ≤ 12 * 2.72 * 42 * (Z + 1) * ((2 * M₀ + 7 * a + 2) / Ps) := by gcongr
      _ = 12 * 2.72 * 42 / 3000 * (3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) / Ps) := by field_simp
      _ ≤ 12 * 2.72 * 42 / 3000 * 1 := by gcongr; rw [div_le_one hPs]; exact hPbig
      _ ≤ 1 / 2 := by norm_num
  have htend := (column_delta_tendsto ha hν1 hν2 Pr HΦ hzΦ hy0 hjf hj).2.1
  have hev_bd : ∀ᶠ k : ℕ in atTop,
      ‖conjRep ha (Φ z (deltaLp ha hy0 k)) (N.xx η)‖ ≤
        24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * Ps) := by
    obtain ⟨K, hK⟩ := exists_nat_ge Ps
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have hkP : N.P ≤ (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      show Ps ≤ (k : ℝ) + 1; linarith
    let dk := deltaLp ha hy0 k
    let uk : ouDomain ha := ⟨Φ z dk, HΦ.mem z hzΦ dk⟩
    have hrob_raw := fuel_cold_robin_loc ha hν1 hν2 (E := Pr.E) (fun _ => rfl)
      (continuous_const.sub hPEc) hPEc uk (HΦ.right z hzΦ dk) (deltaLp_ae ha hy0 k)
      hxc0 hxc1 hxc_lt
      (fun x hx => by
        unfold deltaFn
        have hx₁y : xof Ps innerC0 (-Z) ≤ N.xx η := N.xx_mono hη.1
        exact Set.indicator_of_notMem (fun h => by linarith [h.1, hx.2, hx₁y]) _)
      (fun x _ => Pr.hE0 x) (fun x hx => hcold x ⟨hx.1, hx.2.trans hxc_lt.le⟩)
      hL_bound hHnz hA_le
    have hrob_k : ‖ouRepD ha (Φ z dk) xc - Hν * ouRep ha (Φ z dk) xc‖ ≤
        δ * ‖ouRep ha (Φ z dk) xc‖ := by
      refine hrob_raw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h1 : 1 + ‖Hν‖ ≤ δ := by dsimp only [δ]; linarith
      calc 2 * (ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
              Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + ‖Hν‖)
          ≤ 2 * (1 / 2) * δ := by gcongr
        _ = δ := by ring
    exact strip_delta_local_bound N ha hν1 hν2 rfl rfl (E := Pr.E) (fun _ => rfl)
      HΦ hzΦ hc haZ hq hδ0 hB hη hy0 hkP hrob_k
  have hlim : ‖conjRep ha j (N.xx η)‖ ≤ 24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * Ps) :=
    le_of_tendsto htend.norm hev_bd
  refine hlim.trans ?_
  rw [hCtr]
  rw [div_le_div_iff₀ (by positivity) hPs]
  have : 0 ≤ Real.exp 1 * (Z + 1) * Ps := by positivity
  nlinarith

set_option maxHeartbeats 1500000 in
/-- **Weighted `√r` Hilbert–Schmidt bound on the compact annulus**: generalizes
`BurnLowREnergy.burnlow_renergy_at` to `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz * a^2` via
`burncompact_window_diag_at`. -/
theorem burncompact_renergy_at (Pr : CoupledProfile) {ν Ps Z Kz Lb ε M₀ Cglob N₀ Rtot Rtail : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hKz : 1 ≤ Kz) (hre : -(a / 4) ≤ z.re) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hL_bound : ‖z - (Pr.μ : ℂ)‖ ≤ Lb * a + 1)
    (hεA : 2 * ε * Real.exp (2 * (1 + 2 * (a + (Lb * a + 1) + 1))) *
      (1 + M₀ + 2 * a) * Real.exp a ≤ 1 / 2)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    (hCglob : 0 ≤ Cglob)
    (hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) ∧
      ‖conjRep ha j y‖ ≤ Cglob)
    (_hN₀ : 0 ≤ N₀)
    (hHS0 : BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤ N₀ / Real.sqrt Ps)
    (hRtot0 : 0 ≤ Rtot) (hRtail0 : 0 ≤ Rtail)
    (hRi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0))
    (hRtot : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ Rtot * Ps)
    (hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, (Pr.Sr hν0).f x ^ 2 ≤ Rtail) :
    let E_tot := 2016 * Real.exp 1 * (Z + 1) * Rtot + Cglob * Rtail +
      (|z.re| + (1 - ν) * a / 2 + Pr.μ) * (N₀ ^ 2 / Ps)
    BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
          Real.sqrt E_tot := by
  intro E_tot
  let Sr := Pr.Sr hν0
  let B := ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)
  let C0 := |z.re| + (1 - ν) * a / 2 + Pr.μ
  have hC0 : 0 ≤ C0 := by
    have h1 : 0 ≤ 1 - ν := by linarith
    dsimp only [C0]; positivity
  have hEtot0 : 0 ≤ E_tot := by
    have h1 : 0 ≤ Z + 1 := by linarith
    have h2 : 0 ≤ 1 - ν := by linarith
    dsimp only [E_tot]; positivity
  choose! j hjf hjg hjglob using hcol
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, (adjoint_resolvent_form_bound ha hν1 hν2 Pr HΦ hzΦ g).1⟩
  have hbase_id := hs_base_eq_lintegral_columns ha (Φ z) Sr hΦadj j hjg
  obtain ⟨hSE_meas, hSE_id⟩ := hs_mult_eq_lintegral_columns ha (Φ z) Pr.SE Sr hΦadj j hjg
  let p := xof Ps innerC0 (-Z)
  let q := xof Ps innerC0 Z
  let D_win := 2016 * Real.exp 1 * (Z + 1)
  have hDwin0 : 0 ≤ D_win := by
    have h1 : 0 ≤ Z + 1 := by linarith
    dsimp only [D_win]; positivity
  let D_bd : ℝ → ℝ := fun y => if y ∈ Ioo p q then D_win / Ps else Cglob
  have hDbd_nonneg : ∀ y, 0 ≤ D_bd y := fun y => by dsimp only [D_bd]; split_ifs <;> positivity
  have hDbd_meas : Measurable D_bd :=
    Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hdiag_le : ∀ y ∈ Ioi (0 : ℝ), ‖conjRep ha (j y) y‖ ≤ D_bd y := fun y hy => by
    dsimp only [D_bd]
    by_cases hyw : y ∈ Ioo p q
    · simp only [hyw, ↓reduceIte]
      let η := innerC0 + Ps * (y - 1)
      have hxy : xof Ps innerC0 η = y := by dsimp only [η]; unfold xof; field_simp; ring
      have hηI : η ∈ Icc (-Z) Z := by
        constructor
        · have : p ≤ xof Ps innerC0 η := by rw [hxy]; exact hyw.1.le
          dsimp only [p] at this; unfold xof at this
          have := (div_le_div_iff_of_pos_right hPs).mp (by linarith : (-Z - innerC0) / Ps ≤ (η - innerC0) / Ps)
          linarith
        · have : xof Ps innerC0 η ≤ q := by rw [hxy]; exact hyw.2.le
          dsimp only [q] at this; unfold xof at this
          have := (div_le_div_iff_of_pos_right hPs).mp (by linarith : (η - innerC0) / Ps ≤ (Z - innerC0) / Ps)
          linarith
      have hj' : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) (xof Ps innerC0 η) =
          inner ℂ (j y) g := by rw [hxy]; exact hjg y (le_of_lt hy)
      have hbd := burncompact_window_diag_at Pr ha ha400 hν1 hν2 hμ0 hμ1 hPEc HΦ hzΦ hKz hre hzhi
        hPs hZ hZP haZ hhot hε0 hε1 hcold hM₀ hser hev hL_bound hεA hPbig hηI
        (hjf y (le_of_lt hy)) hj'
      rwa [hxy] at hbd
    · simp only [hyw, ↓reduceIte]; exact hjglob y (le_of_lt hy)
  have hD_int_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
      ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) := by
    have hsplit : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet Ps innerC0 Z) ∪ Ioo p q := by
      ext x
      simp only [mem_Ioi, mem_union, mem_inter_iff, tailSet, mem_Iic, mem_Ici, mem_Ioo, p, q]
      constructor
      · intro hx
        by_cases h1 : x ≤ xof Ps innerC0 (-Z)
        · exact Or.inl ⟨hx, Or.inl h1⟩
        · by_cases h2 : xof Ps innerC0 Z ≤ x
          · exact Or.inl ⟨hx, Or.inr h2⟩
          · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
      · rintro (⟨hx, -⟩ | ⟨h1, -⟩)
        · exact hx
        · have hp0 : 0 < xof Ps innerC0 (-Z) := by
            unfold xof
            have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
              rw [le_div_iff₀ hPs]; linarith [le_abs_self innerC0]
            linarith
          linarith
    have hdisj : Disjoint (Ioi 0 ∩ tailSet Ps innerC0 Z) (Ioo p q) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hxt⟩ ⟨h1, h2⟩
      rcases hxt with h | h
      · exact absurd h (not_le.mpr h1)
      · exact absurd h (not_le.mpr h2)
    rw [hsplit, lintegral_union measurableSet_Ioo hdisj]
    have hT1 : ∫⁻ y in Ioi 0 ∩ tailSet Ps innerC0 Z, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
        ENNReal.ofReal (Cglob * Rtail) := by
      have hpt : ∀ y ∈ Ioi 0 ∩ tailSet Ps innerC0 Z,
          ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤ ENNReal.ofReal (Cglob * Sr.f y ^ 2) := fun y hy => by
        have hnot : y ∉ Ioo p q := fun h => Set.disjoint_left.mp hdisj hy h
        simp only [D_bd, hnot, ↓reduceIte, mul_comm]; exact le_rfl
      have htm : MeasurableSet (Ioi 0 ∩ tailSet Ps innerC0 Z) :=
        measurableSet_Ioi.inter (measurableSet_Iic.union measurableSet_Ici)
      refine (setLIntegral_mono' htm hpt).trans ?_
      have hint_t : IntegrableOn (fun y => Cglob * Sr.f y ^ 2) (Ioi 0 ∩ tailSet Ps innerC0 Z) :=
        (hRi.mono_set inter_subset_left).const_mul Cglob
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRtail hCglob)
    have hT2 : ∫⁻ y in Ioo p q, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
        ENNReal.ofReal (D_win * Rtot) := by
      have hpt : ∀ y ∈ Ioo p q,
          ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤ ENNReal.ofReal (D_win / Ps * Sr.f y ^ 2) := fun y hy => by
        simp only [D_bd, hy, ↓reduceIte, mul_comm]; exact le_rfl
      have hsub : Ioo p q ⊆ Ioi 0 := by rw [hsplit]; exact subset_union_right
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ((lintegral_mono_set hsub).trans ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul (D_win / Ps))
        (ae_of_all _ fun _ => by positivity), integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      calc D_win / Ps * ∫ x in Ioi 0, Sr.f x ^ 2
          ≤ D_win / Ps * (Rtot * Ps) := mul_le_mul_of_nonneg_left hRtot (by positivity)
        _ = D_win * Rtot := by field_simp
    calc _ ≤ ENNReal.ofReal (Cglob * Rtail) + ENNReal.ofReal (D_win * Rtot) := add_le_add hT1 hT2
      _ = ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  have hbase_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) ≤
      ENNReal.ofReal (N₀ ^ 2 / Ps) := by
    rw [← hbase_id, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hHS0.1]
    apply ENNReal.ofReal_le_ofReal
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHS0.2 2
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), div_pow, Real.sq_sqrt hPs.le] at h1
    exact h1
  have hB_sum : ∑' n, ENNReal.ofReal (‖B (hermiteBasis ha n)‖ ^ 2) ≤ ENNReal.ofReal E_tot := by
    rw [hSE_id]
    have hE1_pt : ∀ y ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Sr.f y ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2) ≤
        ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) +
          ENNReal.ofReal C0 * ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) := fun y hy => by
      have hE1 := point_source_energy ha hν1 hν2 Pr HΦ hzΦ (le_of_lt hy)
        (hjf y (le_of_lt hy)) (hjg y (le_of_lt hy))
      have hre_y : (conjRep ha (j y) y).re ≤ D_bd y := (Complex.re_le_norm _).trans (hdiag_le y hy)
      have hD0 : 0 ≤ ν * formNormSq ha (j y) :=
        mul_nonneg (by linarith) (tsum_nonneg fun n => by have := ha.le; positivity)
      rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by
        have := hDbd_nonneg y; positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2 ≤ D_bd y + C0 * ‖j y‖ ^ 2 := by dsimp only [C0]; linarith
      calc Sr.f y ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2
          ≤ Sr.f y ^ 2 * (D_bd y + C0 * ‖j y‖ ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = Sr.f y ^ 2 * D_bd y + C0 * (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by ring
    have hDbd_aem : AEMeasurable (fun y => ENNReal.ofReal (Sr.f y ^ 2 * D_bd y))
        (volume.restrict (Ioi 0)) :=
      ((Sr.meas.pow_const 2).mul hDbd_meas).ennreal_ofReal.aemeasurable
    calc _ ≤ ∫⁻ y in Ioi 0, (ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) +
              ENNReal.ofReal C0 * ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2)) :=
            setLIntegral_mono' measurableSet_Ioi hE1_pt
      _ = (∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y)) +
            ENNReal.ofReal C0 * ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by
            rw [lintegral_add_left' hDbd_aem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) +
            ENNReal.ofReal C0 * ENNReal.ofReal (N₀ ^ 2 / Ps) :=
            add_le_add hD_int_le (mul_le_mul_of_nonneg_left hbase_le zero_le)
      _ = ENNReal.ofReal E_tot := by
            rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact isHS_of_sum_le ha B hEtot0 hB_sum

set_option maxHeartbeats 2500000 in
/-- **Local scalar row bound on the compact annulus**: for ANY bounded multiplier `S : Mult`
satisfying `S.f x ^ 2 ≤ Λ * Pr.E x` on `[x(-Z), x(Z))` and `S.f x ^ 2 ≤ ε_S` outside `[x(-Z), x(Z))`
(or on `[0, x(-Z))` with `S.f x ^ 2 ≤ Λ * Pr.E x` on `[x(-Z), ∞)`), yields the `ouRep` bound on
`Icc (x(-(Z+1))) (x(Z+1))` via `stripBurnNative` + `strip_local_row` + `fuel_cold_robin_loc`! -/
theorem burncompact_local_at (Pr : CoupledProfile) (S : Mult)
    {ν Ps Z Kz Lb ε εS Λ Crow M₀ : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hKz : 1 ≤ Kz) (hre : -(a / 4) ≤ z.re) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hΛ0 : 0 ≤ Λ) (_hεS0 : 0 ≤ εS)
    {S_in S_out : Mult} (hS_add : ∀ h : 𝓗, (S.op : 𝓗 →L[ℂ] 𝓗) h = (S_in.op : 𝓗 →L[ℂ] 𝓗) h + (S_out.op : 𝓗 →L[ℂ] 𝓗) h)
    (hSin_cold : ∀ x ∈ Ico 0 (xof Ps innerC0 (-Z)), S_in.f x = 0)
    (hSin_le : ∀ x, xof Ps innerC0 (-(Z + 1)) ≤ x → S_in.f x ^ 2 ≤ Λ * Pr.E x)
    (hSout_le : ∀ x, |S_out.f x| ≤ Real.sqrt εS)
    (hCrow0 : 0 ≤ Crow)
    (hrow : ∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ Crow ∧ ∀ g : 𝓗, conjRep ha (Φ z g) x = inner ℂ k g)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hL_bound : ‖z - (Pr.μ : ℂ)‖ ≤ Lb * a + 1)
    (hεA : 2 * ε * Real.exp (2 * (1 + 2 * (a + (Lb * a + 1) + 1))) *
      (1 + M₀ + 2 * a) * Real.exp a ≤ 1 / 2)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    (hexpP : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ≤ 2 * Real.sqrt Ps)
    (h : 𝓗) {η : ℝ} (hη : η ∈ Icc (-(Z + 1)) (Z + 1)) :
    ‖ouRep ha (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) (xof Ps innerC0 η)‖ ≤
      (4 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) +
        2 * Real.sqrt Ps * Crow * Real.sqrt εS) * ‖h‖ := by
  have hν0 : 0 < ν := by linarith
  let N := stripBurnNative Pr z ha400 hν1 hν2 hμ0 hμ1 hKz hre hzhi hPs hZP hhot
  have hCtr : N.Ctr = 42 := by unfold StripNative.Ctr N stripBurnNative; norm_num
  have hZ1 : 0 < Z + 1 := by linarith
  have hc : N.Cut (Z + 1) :=
    { hZh := by show |(20 : ℝ)| + 2 < Z + 1; rw [abs_of_pos (by norm_num)]; linarith
      hZP := by show Z + 1 + |innerC0| ≤ Ps / 2; linarith }
  have hq : ∀ t, -(Z + 1) ≤ t → N.q t = Pr.E (N.xx t) / (ν * N.P ^ 2) := fun t ht => by
    show Pr.E (xof Ps innerC0 t) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) t = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  let xc := N.xx (-(Z + 1))
  have hxc2 : 1 / 2 ≤ xc := strip_cut_xx_ge hc
  have hxc0 : 0 ≤ xc := by linarith
  have hxc1 : xc ≤ 1 := by
    have h1 : -(Z + 1) - innerC0 ≤ 0 := by linarith [innerC0_bounds.1]
    show 1 + (-(Z + 1) - innerC0) / Ps ≤ 1
    linarith [div_nonpos_of_nonpos_of_nonneg h1 hPs.le]
  have hxc_lt : xc < xof Ps innerC0 (-Z) := by
    show 1 + (-(Z + 1) - innerC0) / Ps < 1 + (-Z - innerC0) / Ps
    have := div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs
    linarith
  let x := xof Ps innerC0 η
  have hx0 : 0 ≤ x := by
    have : xc ≤ x := N.xx_mono hη.1; linarith
  let u_in : ouDomain ha := ⟨Φ z ((S_in.op : 𝓗 →L[ℂ] 𝓗) h), HΦ.mem z hzΦ _⟩
  let u_out : ouDomain ha := ⟨Φ z ((S_out.op : 𝓗 →L[ℂ] 𝓗) h), HΦ.mem z hzΦ _⟩
  have hΦ_add : Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h) = (u_in : 𝓗) + (u_out : 𝓗) := by
    rw [hS_add h, map_add]
  have hu_in_f : (u_in : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha u_in
  have hu_out_f : (u_out : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha u_out
  have hconj_add : conjRep ha (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x =
      conjRep ha (u_in : 𝓗) x + conjRep ha (u_out : 𝓗) x := by
    rw [hΦ_add]; unfold conjRep
    rw [ouRep_add_of_mem ha hu_in_f hu_out_f (add_mem_formDomain ha hu_in_f hu_out_f) hx0]; ring
  -- Bound on `u_out` via global row norm
  have h_out_bd : ‖conjRep ha (u_out : 𝓗) x‖ ≤ Crow * Real.sqrt εS * ‖h‖ := by
    obtain ⟨kx, hkx, hkrep⟩ := hrow x hx0
    rw [hkrep ((S_out.op : 𝓗 →L[ℂ] 𝓗) h)]
    have hSout_norm : ‖(S_out.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εS * ‖h‖ := by
      have h1 : ‖(S_out.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2 ≤ (Real.sqrt εS * ‖h‖) ^ 2 := by
        rw [norm_sq_eq_integral, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
        refine integral_mono_ae ?_ ?_ ?_
        · have hm := Lp.memLp ((S_out.op : 𝓗 →L[ℂ] 𝓗) h)
          exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
        · have hm := Lp.memLp h
          exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).const_mul _
        · filter_upwards [S_out.op_ae h] with t ht
          rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hSout_le t) 2) (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    calc ‖inner ℂ kx ((S_out.op : 𝓗 →L[ℂ] 𝓗) h)‖
        ≤ ‖kx‖ * ‖(S_out.op : 𝓗 →L[ℂ] 𝓗) h‖ := norm_inner_le_norm _ _
      _ ≤ Crow * (Real.sqrt εS * ‖h‖) := mul_le_mul hkx hSout_norm (norm_nonneg _) hCrow0
      _ = Crow * Real.sqrt εS * ‖h‖ := by ring
  -- Bound on `u_in` via `fuel_cold_robin_loc` + `strip_local_row`
  let Hν := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc
  have hHnz : freeH ν a (z - Pr.μ - a) xc ≠ 0 := by
    unfold freeH; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hHν_le : ‖Hν‖ ≤ M₀ + 2 * a := by
    dsimp only [Hν, xc]; change ‖freeH1 ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀ + 2 * a
    rw [freeH1_div_freeH hν0 hser]
    have hax : ‖((a * xof Ps innerC0 (-(Z + 1)) / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
      have h0 : 0 ≤ xof Ps innerC0 (-(Z + 1)) := hxc0
      have h1 : xof Ps innerC0 (-(Z + 1)) ≤ 1 := hxc1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
      nlinarith
    exact (norm_add_le _ _).trans (add_le_add hev hax)
  let L := Lb * a + 1
  have hA_le : ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖Hν‖) * Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hexp1 : Real.exp (2 * (1 + 2 * (a + L + ε))) ≤ Real.exp (2 * (1 + 2 * (a + L + 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
      apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
      have hxc2' : xc ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hνxc : ν⁻¹ * ε * xc ≤ 2 * ε := by
      calc ν⁻¹ * ε * xc ≤ 2 * ε * 1 := by gcongr
        _ = 2 * ε := mul_one _
    calc ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
            Real.exp (a * xc ^ 2 / (2 * ν))
        ≤ 2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a := by
          have : 1 + ‖Hν‖ ≤ 1 + M₀ + 2 * a := by linarith
          gcongr
      _ ≤ 1 / 2 := hεA
  let δ : ℝ := 1 + M₀ + 2 * a
  have hδ0 : 0 ≤ δ := by positivity
  let H₀ : ℝ → ℂ := (Lp.memLp h).aestronglyMeasurable.mk (h : ℝ → ℂ)
  have hH₀_meas : Measurable H₀ := (Lp.memLp h).aestronglyMeasurable.measurable_mk
  have hH₀_ae : (h : ℝ → ℂ) =ᵐ[ouMeasure a] H₀ := (Lp.memLp h).aestronglyMeasurable.ae_eq_mk
  let G₀ : ℝ → ℂ := fun t => (S_in.f t : ℂ) * H₀ t
  have hG₀_meas : Measurable G₀ := (Complex.measurable_ofReal.comp S_in.meas).mul hH₀_meas
  have hG₀_ae : (((S_in.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := by
    filter_upwards [S_in.op_ae h, hH₀_ae] with t h1 h2; rw [h1, h2]
  have hrob_raw := fuel_cold_robin_loc ha hν1 hν2 (E := Pr.E) (fun _ => rfl)
    (continuous_const.sub hPEc) hPEc u_in (HΦ.right z hzΦ _) hG₀_ae hxc0 hxc1 hxc_lt
    (fun t ht => by dsimp only [G₀]; rw [hSin_cold t ht, Complex.ofReal_zero, zero_mul])
    (fun t _ => Pr.hE0 t) (fun t ht => hcold t ⟨ht.1, ht.2.trans hxc_lt.le⟩)
    hL_bound hHnz hA_le
  have hrob_in : ‖ouRepD ha (u_in : 𝓗) xc - Hν * ouRep ha (u_in : 𝓗) xc‖ ≤
      δ * ‖ouRep ha (u_in : 𝓗) xc‖ := by
    refine hrob_raw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : 1 + ‖Hν‖ ≤ δ := by dsimp only [δ]; linarith
    calc 2 * (ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
            Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + ‖Hν‖)
        ≤ 2 * (1 / 2) * δ := by gcongr
      _ = δ := by ring
  have hHi : IntegrableOn (fun t => ouW a t * ‖H₀ t‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi 0, ouW a t * ‖H₀ t‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    have hmem := (Lp.memLp h).ae_eq hH₀_ae
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    unfold ouMeasure at hint
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
    have hint_on : IntegrableOn (fun t : ℝ => ‖H₀ t‖ ^ 2 *
        (ENNReal.ofReal (ouW a t)).toReal) (Ioi 0) := hint
    have hint' : IntegrableOn (fun t : ℝ => ouW a t * ‖H₀ t‖ ^ 2) (Ioi 0) :=
      hint_on.congr_fun (fun t _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a t).le, mul_comm])
        measurableSet_Ioi
    refine ⟨hint', ?_⟩
    have hnsq : ‖h‖ ^ 2 = ∫ t, ‖H₀ t‖ ^ 2 ∂(ouMeasure a) := by
      rw [norm_sq_eq_integral]
      exact integral_congr_ae (hH₀_ae.mono fun t ht => by dsimp only; rw [ht])
    rw [hnsq, integral_ouMeasure]
    exact le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul])
  have hGH : ∀ t, N.xx (-(Z + 1)) ≤ t → ‖G₀ t‖ ^ 2 ≤ Λ * Pr.E t * ‖H₀ t‖ ^ 2 := fun t ht => by
    dsimp only [G₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (hSin_le t ht) (sq_nonneg _)
  have hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) ≤ 1 / 2 := by
    rw [hCtr]
    have hθ : ‖N.θc‖ = a / (4 * Ps) := by
      show ‖((a / (4 * Ps) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hPeq : N.P = Ps := rfl
    rw [hθ, hPeq]
    have haν : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
    have hsum_le : a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 7 * a + 2) / Ps := by
      have h1 : a / (4 * Ps) ≤ a / Ps := by rw [div_le_div_iff₀ (by positivity) hPs]; nlinarith
      have h2 : (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 6 * a + 2) / Ps :=
        div_le_div_of_nonneg_right (by dsimp only [δ]; linarith) hPs.le
      have h3 : a / Ps + (2 * M₀ + 6 * a + 2) / Ps = (2 * M₀ + 7 * a + 2) / Ps := by ring
      linarith
    have he : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    calc 12 * Real.exp 1 * 42 * (Z + 1) * (a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps)
        ≤ 12 * 2.72 * 42 * (Z + 1) * ((2 * M₀ + 7 * a + 2) / Ps) := by gcongr
      _ = 12 * 2.72 * 42 / 3000 * (3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) / Ps) := by field_simp
      _ ≤ 12 * 2.72 * 42 / 3000 * 1 := by gcongr; rw [div_le_one hPs]; exact hPbig
      _ ≤ 1 / 2 := by norm_num
  have hrow_in : ∀ η' ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (u_in : 𝓗) (N.xx η')‖ ≤
        Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)) +
          12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) *
            ‖conjRep ha (u_in : 𝓗) xc‖ := fun η' hη' => by
    have h1 := strip_local_row N ha hν1 hν2 rfl rfl (E := Pr.E) (fun _ => rfl) hc haZ hq u_in
      (HΦ.right z hzΦ _) hG₀_ae hG₀_meas hδ0 hrob_in hΛ0 hGH hHi.1 hHi.2 hη'
    refine h1.trans (le_of_eq ?_)
    have h42 : 72 * N.Ctr * (Z + 1) = 3024 * (Z + 1) := by rw [hCtr]; ring
    rw [h42]; rfl
  have hXc := le_two_of_le_add_mul (norm_nonneg _) hB (hrow_in (-(Z + 1)) ⟨le_rfl, by linarith only [hZ]⟩)
  have hη_in := hrow_in η hη
  have h_in_bd : ‖conjRep ha (u_in : 𝓗) x‖ ≤
      2 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) / Real.sqrt Ps * ‖h‖ := by
    have h2 : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) *
        ‖conjRep ha (u_in : 𝓗) xc‖ ≤
        Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)) := by
      calc _ ≤ (1 / 2) * (2 * (Real.exp 1 * Real.sqrt (3024 * (Z + 1)) *
                Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)))) :=
            mul_le_mul hB hXc (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have hsum : ‖conjRep ha (u_in : 𝓗) x‖ ≤
        2 * (Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps))) := by
      change ‖conjRep ha (u_in : 𝓗) (N.xx η)‖ ≤ _
      linarith only [hη_in, h2]
    refine hsum.trans (le_of_eq ?_)
    have hsq : Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)) = Real.sqrt (Λ / ν) / Real.sqrt Ps * ‖h‖ := by
      rw [show Λ * ‖h‖ ^ 2 / (ν * Ps) = (Λ / ν) / Ps * ‖h‖ ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq (norm_nonneg h)]
    rw [hsq]; ring
  have hou_eq : ouRep ha (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x =
      (Real.exp (a * x ^ 2 / 4) : ℂ) * conjRep ha (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x := by
    unfold conjRep
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  rw [hou_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hconj_add]
  have htri : ‖conjRep ha (u_in : 𝓗) x + conjRep ha (u_out : 𝓗) x‖ ≤
      (2 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) / Real.sqrt Ps +
        Crow * Real.sqrt εS) * ‖h‖ := by
    calc _ ≤ ‖conjRep ha (u_in : 𝓗) x‖ + ‖conjRep ha (u_out : 𝓗) x‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) / Real.sqrt Ps * ‖h‖ +
            Crow * Real.sqrt εS * ‖h‖ := add_le_add h_in_bd h_out_bd
      _ = _ := by ring
  have hexp := hexpP η hη
  calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (u_in : 𝓗) x + conjRep ha (u_out : 𝓗) x‖
      ≤ (2 * Real.sqrt Ps) *
          ((2 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) / Real.sqrt Ps +
            Crow * Real.sqrt εS) * ‖h‖) :=
        mul_le_mul hexp htri (norm_nonneg _) (by positivity)
    _ = (4 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λ / ν) +
          2 * Real.sqrt Ps * Crow * Real.sqrt εS) * ‖h‖ := by
        have hsp : Real.sqrt Ps ≠ 0 := (Real.sqrt_pos.mpr hPs).ne'
        field_simp [hsp]; ring

/-- **Point-level burning elimination bounds on the compact annulus**: generalizes
`BurnRows2.burnlow_contour_at` to `δ * a ≤ ‖z‖`, `-(a / 8) ≤ z.re` (using
`ThermoBlowup.norm_frameB_le`, i.e. `9 + 6 / δ` instead of `4 + 2 / ρ`). -/
theorem burncompact_elim_at (Pr : CoupledProfile) {ha : 0 < a} (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) {δ P M : ℝ}
    (hδ0 : 0 < δ) (_ : 0 < P)
    {z : ℂ} (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzδ : δ * a ≤ ‖z‖)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hbr : ∀ g : 𝓗, Γ z (g - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g)) = frameB ha hz8 hz0 ν Pr.μ (Φ z g))
    {CW Csamp CE CrCol CrE CLE CLr CfrE Cfrr : ℝ}
    (hCW0 : 0 ≤ CW) (hW : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ CW)
    (hCsamp0 : 0 ≤ Csamp)
    (hsamp : ‖(((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
      ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))))‖ ≤ Csamp)
    (_ : 0 ≤ CE)
    (hΦE : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CE / Real.sqrt a)
    (hEΦE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CE)
    (hCrCol0 : 0 ≤ CrCol)
    (hΦr : ‖(Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CrCol)
    (hCrE0 : 0 ≤ CrE)
    (hEΦr : ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CrE)
    (hCLE0 : 0 ≤ CLE)
    (hlocE : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ CLE * ‖h‖)
    (hCLr0 : 0 ≤ CLr)
    (hlocr : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ CLr * ‖h‖)
    (_ : 0 ≤ CfrE)
    (hfrE : ∀ h : 𝓗,
      frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip P M,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤ CfrE * ‖h‖)
    (hCfrr0 : 0 ≤ Cfrr)
    (hfrr : ∀ h : 𝓗,
      frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip P M,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤ Cfrr * ‖h‖)
    (h : 𝓗) :
    let U := R z (R10.burnSource ν Pr h)
    let Cp := 2 * CW * Csamp
    ‖U‖ ≤ (max (CE / Real.sqrt a + CrCol * Cp)
        ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) + CrCol * Cp))) * ‖h‖ ∧
    R10.pairFormDomain ha U ∧
    R10.stripSup ha P M U ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by
  intro U Cp
  have hU_mem : R10.pairFormDomain ha U := R10.pairFormDomain.of_ouDomain (HR.mem z hzR _)
  obtain ⟨hU1, hU2⟩ := burning_elim_eq Pr ha hν1 hν2 hν0 hz8 hz0 HΓ HΦ HR hzΓ hzΦ hzR hu hbr h
  let Y : 𝓗 := Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)
  let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  let p : 𝓗 := ((ν : ℂ)⁻¹) • W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))
  have hν_norm : ‖(ν : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2
  have hνi_norm : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]; linarith
  have hB_le : ∀ v : 𝓗, ‖frameB ha hz8 hz0 ν Pr.μ v‖ ≤ (9 + 6 / δ) * ‖v‖ := fun v =>
    ((frameB ha hz8 hz0 ν Pr.μ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (ThermoBlowup.norm_frameB_le ha hδ0 hz8 hzδ hz0 hν1 hν2 hμ0 (by linarith))
        (norm_nonneg v))
  have hp_norm : ‖p‖ ≤ Cp * ‖h‖ := by
    dsimp only [p]; rw [norm_smul]
    have h1 : ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))‖ ≤ CW * (Csamp * ‖h‖) := by
      have h2 := (W.le_opNorm (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))).trans
        (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
      have h3 : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y)‖ ≤ Csamp * ‖h‖ :=
        ((((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
          ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hsamp (norm_nonneg h))
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hCW0)
    calc ‖((ν : ℂ)⁻¹)‖ * ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))‖
        ≤ 2 * (CW * (Csamp * ‖h‖)) := mul_le_mul hνi_norm h1 (norm_nonneg _) zero_le_two
      _ = Cp * ‖h‖ := by ring
  have hY_norm : ‖Y‖ ≤ CE / Real.sqrt a * ‖h‖ :=
    (((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hΦE (norm_nonneg h))
  have hΦrp_norm : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤ CrCol * Cp * ‖h‖ := by
    have h1 : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤ CrCol * ‖p‖ :=
      (((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hΦr (norm_nonneg p))
    calc _ ≤ CrCol * (Cp * ‖h‖) := h1.trans (mul_le_mul_of_nonneg_left hp_norm hCrCol0)
      _ = CrCol * Cp * ‖h‖ := by ring
  have hamb : ‖U‖ ≤ (max (CE / Real.sqrt a + CrCol * Cp)
      ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) + CrCol * Cp))) * ‖h‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hu1 : ‖U.1‖ ≤ (CE / Real.sqrt a + CrCol * Cp) * ‖h‖ := by
        rw [hU1]
        calc ‖-Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖
            ≤ ‖-Y‖ + ‖(ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := norm_sub_le _ _
          _ = ‖Y‖ + ‖(ν : ℂ)‖ * ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := by rw [norm_neg, norm_smul]
          _ ≤ CE / Real.sqrt a * ‖h‖ + 1 * (CrCol * Cp * ‖h‖) :=
              add_le_add hY_norm (mul_le_mul hν_norm hΦrp_norm (norm_nonneg _) zero_le_one)
          _ = (CE / Real.sqrt a + CrCol * Cp) * ‖h‖ := by ring
      exact hu1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h))
    · have hu2 : ‖U.2‖ ≤ ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) + CrCol * Cp)) * ‖h‖ := by
        rw [hU2]
        have ht1 : ‖((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y‖ ≤
            2 * ((9 + 6 / δ) * (CE / Real.sqrt a * ‖h‖)) := by
          rw [norm_smul]
          exact mul_le_mul hνi_norm
            ((hB_le Y).trans (mul_le_mul_of_nonneg_left hY_norm (by positivity)))
            (norm_nonneg _) zero_le_two
        have ht2 : ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤
            (9 + 6 / δ) * (CrCol * Cp * ‖h‖) :=
          (hB_le _).trans (mul_le_mul_of_nonneg_left hΦrp_norm (by positivity))
        calc ‖((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y +
              frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
            ≤ ‖((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y‖ +
              ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := norm_add_le _ _
          _ ≤ 2 * ((9 + 6 / δ) * (CE / Real.sqrt a * ‖h‖)) + (9 + 6 / δ) * (CrCol * Cp * ‖h‖) :=
              add_le_add ht1 ht2
          _ = ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) + CrCol * Cp)) * ‖h‖ := by ring
      exact hu2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hΦrp_mem : Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
  have hstrip : R10.stripSup ha P M U ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · have hu1_rep : ouRep ha U.1 x =
          -ouRep ha Y x - (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x := by
        have h1m : -Y ∈ formDomain ha := neg_mem_formDomain ha hY_mem
        have h2m : (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
          smul_mem_formDomain ha (ν : ℂ) hΦrp_mem
        have hsub_m : -Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
          sub_mem_formDomain ha h1m h2m
        rw [hU1, ouRep_sub_of_mem ha h1m h2m hsub_m hx0,
          ouRep_neg_of_mem ha hY_mem h1m hx0, ouRep_smul_of_mem ha _ hΦrp_mem h2m hx0]
      rw [hu1_rep]
      have h1 : ‖ouRep ha Y x‖ ≤ CLE * ‖h‖ := hlocE h x hx
      have h2 : ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ ≤ CLr * Cp * ‖h‖ :=
        (hlocr p x hx).trans (by
          calc CLr * ‖p‖ ≤ CLr * (Cp * ‖h‖) := mul_le_mul_of_nonneg_left hp_norm hCLr0
            _ = CLr * Cp * ‖h‖ := by ring)
      calc ‖-ouRep ha Y x - (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖
          ≤ ‖-ouRep ha Y x‖ + ‖(ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ :=
            norm_sub_le _ _
        _ = ‖ouRep ha Y x‖ + ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ := by
            rw [norm_neg, norm_mul]
        _ ≤ CLE * ‖h‖ + 1 * (CLr * Cp * ‖h‖) :=
            add_le_add h1 (mul_le_mul hν_norm h2 (norm_nonneg _) zero_le_one)
        _ = (CLE + CLr * Cp) * ‖h‖ := by ring
        _ ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)
    · have hBY_mem := (hfrE h).1
      have hBΦrp_mem := (hfrr p).1
      have hu2_rep : ouRep ha U.2 x =
          ((ν : ℂ)⁻¹) * ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x +
          ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x := by
        have h1m : ((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y ∈ formDomain ha :=
          smul_mem_formDomain ha _ hBY_mem
        rw [hU2, ouRep_add_of_mem ha h1m hBΦrp_mem (add_mem_formDomain ha h1m hBΦrp_mem) hx0,
          ouRep_smul_of_mem ha _ hBY_mem h1m hx0]
      rw [hu2_rep]
      have h1 : ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x‖ ≤ CfrE * ‖h‖ := (hfrE h).2 x hx
      have h2 : ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ ≤
          Cfrr * Cp * ‖h‖ :=
        ((hfrr p).2 x hx).trans (by
          calc Cfrr * ‖p‖ ≤ Cfrr * (Cp * ‖h‖) := mul_le_mul_of_nonneg_left hp_norm hCfrr0
            _ = Cfrr * Cp * ‖h‖ := by ring)
      calc ‖((ν : ℂ)⁻¹) * ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x +
              ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖
          ≤ ‖((ν : ℂ)⁻¹) * ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x‖ +
            ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ :=
            norm_add_le _ _
        _ = ‖((ν : ℂ)⁻¹)‖ * ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x‖ +
            ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ := by
            rw [norm_mul]
        _ ≤ 2 * (CfrE * ‖h‖) + Cfrr * Cp * ‖h‖ :=
            add_le_add (mul_le_mul hνi_norm h1 (norm_nonneg _) zero_le_two) h2
        _ = (2 * CfrE + Cfrr * Cp) * ‖h‖ := by ring
        _ ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)
  have hE_bd : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by
    have hSEU : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (CE + CrE * Cp) * ‖h‖ := by
      rw [hU1, map_sub, map_neg, map_smul]
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ≤ CE * ‖h‖ :=
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hEΦE (norm_nonneg h))
      have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤ CrE * Cp * ‖h‖ :=
        ((((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm p).trans
          ((mul_le_mul_of_nonneg_right hEΦr (norm_nonneg p)).trans (by
            calc CrE * ‖p‖ ≤ CrE * (Cp * ‖h‖) := mul_le_mul_of_nonneg_left hp_norm hCrE0
              _ = CrE * Cp * ‖h‖ := by ring))
      calc ‖-(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y -
            (ν : ℂ) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
          ≤ ‖-(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ +
            ‖(ν : ℂ) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ :=
            norm_sub_le _ _
        _ = ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ +
            ‖(ν : ℂ)‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := by
            rw [norm_neg, norm_smul]
        _ ≤ CE * ‖h‖ + 1 * (CrE * Cp * ‖h‖) :=
            add_le_add h1 (mul_le_mul hν_norm h2 (norm_nonneg _) zero_le_one)
        _ = (CE + CrE * Cp) * ‖h‖ := by ring
    calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
        ≤ a ^ (-(1 / 4 : ℝ)) * ((CE + CrE * Cp) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hSEU (Real.rpow_nonneg ha.le _)
      _ = a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by ring
  exact ⟨hamb, hU_mem, hstrip, hE_bd⟩

end CompactScalarAndElim

/-! ### Section 4: Riesz projection annulus invariance & interior Cauchy spectral derivatives -/

section CompactCauchy

/-- **Annulus invariance of the Riesz projection**: if `0 < r₁ < r₂`, both circles lie in `U`,
and every eigenvalue inside `ball 0 r₂` actually lies inside `ball 0 r₁`, then
`rieszP R 0 r₂ = rieszP R 0 r₁`. -/
theorem rieszP_eq_of_no_eigenvalues_annulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ < r₂)
    (hS₁ : sphere (0 : ℂ) r₁ ⊆ U) (hS₂ : sphere (0 : ℂ) r₂ ⊆ U)
    (hloc : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → ‖lam‖ < r₂ → ‖lam‖ < r₁) :
    rieszP R 0 r₂ = rieszP R 0 r₁ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hrr
  have hRc₁ := hRd.continuousOn.mono hS₁
  have hRc₂ := hRd.continuousOn.mono hS₂
  obtain ⟨hid₁, -, -, hm₁, hcomm₁, hin₁, hout₁⟩ := riesz_package H hU hRd hcpt hr₁ hS₁
  obtain ⟨hid₂, -, -, hm₂, hcomm₂, hin₂, hout₂⟩ := riesz_package H hU hRd hcpt hr₂ hS₂
  have hcb : closedBall (0 : ℂ) r₁ ⊆ ball (0 : ℂ) r₂ := fun w hw => by
    rw [mem_closedBall, dist_zero_right] at hw; rw [mem_ball, dist_zero_right]; linarith
  let P₁ := rieszP R 0 r₁
  let P₂ := rieszP R 0 r₂
  have a1 : P₂ * P₁ = P₁ := rieszP_mul_of_outside H hr₂.le hr₁.le hS₂ hS₁ hRc₂ hRc₁ hcb
  have b1 : P₁ * P₂ = P₁ := rieszP_mul_of_inside H hr₁.le hr₂.le hS₁ hS₂ hRc₁ hRc₂ hcb
  let Q := P₂ - P₁
  have hQQ : Q * Q = Q := by
    have : Q * Q = P₂ * P₂ - P₂ * P₁ - (P₁ * P₂ - P₁ * P₁) := by dsimp only [Q]; noncomm_ring
    rw [this, hid₂, hid₁, a1, b1]; dsimp only [Q]; abel
  have hcQ : IsCompactOperator Q := by
    have h1 := rieszP_compact H hr₁.le hS₁ hRc₁ (hS₁ (circleMap_mem_sphere 0 hr₁.le 0)) (hcpt _)
    have h2 := rieszP_compact H hr₂.le hS₂ hRc₂ (hS₂ (circleMap_mem_sphere 0 hr₂.le 0)) (hcpt _)
    have : ⇑Q = ⇑P₂ - ⇑P₁ := rfl
    rw [this]; exact h2.sub h1
  have hmQ : ∀ g, Q g ∈ D := fun g => by
    dsimp only [Q]; rw [sub_apply]; exact D.sub_mem (hm₂ g) (hm₁ g)
  have hcommQ : ∀ u : D, T ⟨Q u, hmQ u⟩ = Q (T u) := fun u => by
    obtain ⟨h1, e1⟩ := hcomm₁ u
    obtain ⟨h2, e2⟩ := hcomm₂ u
    have e : (⟨Q u, hmQ u⟩ : D) = ⟨P₂ u, h2⟩ - ⟨P₁ u, h1⟩ := Subtype.ext (by simp [Q])
    rw [e, map_sub, e2, e1]; rfl
  have hnotU : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → lam ∉ U :=
    fun u lam hu0 hu hlam => by
      have := H.apply_eigen hlam u hu
      rw [sub_self, zero_smul] at this; exact hu0 this.symm
  by_contra hne
  have hQ0 : Q ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  obtain ⟨u, lam, hu0, hQu, hTu⟩ := exists_eigen_of_idem hQQ
    (finiteDimensional_range_of_compact_idem hcQ hQQ) hmQ hcommQ hQ0
  have hl := hnotU u lam hu0 hTu
  have hne₂ : dist lam 0 ≠ r₂ := fun h => hl (hS₂ (mem_sphere.mpr h))
  apply hu0
  rw [← hQu]
  change P₂ u - P₁ u = 0
  rcases lt_or_gt_of_ne hne₂ with hlt | hgt
  · have h1 : dist lam 0 < r₁ := by
      rw [dist_zero_right] at hlt ⊢; exact hloc u lam hu0 hTu hlt
    rw [hin₂ u lam hTu hlt, hin₁ u lam hTu h1, sub_self]
  · have h1 : r₁ < dist lam 0 := by linarith
    rw [hout₂ u lam hTu hgt, hout₁ u lam hTu h1, sub_self]

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Factor representation of `cauchyRes R 0 r w g` through `R w₀` on `ball 0 r` with a holomorphic
right factor `F_c`: shows that every iterated derivative `∂_z^j (cauchyRes R 0 r · g) z` stays in
`(ouDomain ha)²` and commutes with `ouRep`, `Pr.SE.op`, and `R10.pinX`. -/
lemma iteratedDeriv_cauchyRes_factor (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {r : ℝ} (hr : 0 < r)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (g : 𝓗 × 𝓗) (j : ℕ) :
    let w₀ : ℂ := circleMap (0 : ℂ) r 0
    let Rtilde : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := fun ζ => (w₀ - ζ) • R ζ
    let Fc : ℂ → 𝓗 × 𝓗 := fun w => g + cauchyRes Rtilde 0 r w g
    DifferentiableOn ℂ Fc (ball (0 : ℂ) r) ∧
    (∀ w ∈ ball (0 : ℂ) r, cauchyRes R 0 r w g = R w₀ (Fc w)) ∧
    iteratedDeriv j (fun w => cauchyRes R 0 r w g) z = R w₀ (iteratedDeriv j Fc z) := by
  let w₀ : ℂ := circleMap (0 : ℂ) r 0
  let Rtilde : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := fun ζ => (w₀ - ζ) • R ζ
  let Fc : ℂ → 𝓗 × 𝓗 := fun w => g + cauchyRes Rtilde 0 r w g
  have hw₀ : w₀ ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) := hS (circleMap_mem_sphere 0 hr.le 0)
  have hRt_cont : ContinuousOn Rtilde (sphere (0 : ℂ) r) :=
    (continuousOn_const.sub continuousOn_id).smul hRc
  have hFc_diff : DifferentiableOn ℂ Fc (ball (0 : ℂ) r) := by
    refine (differentiableOn_const g).add fun w hw => ?_
    have hns : w ∉ sphere (0 : ℂ) r := by
      intro h; rw [mem_sphere] at h; rw [mem_ball] at hw; linarith
    exact ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).differentiableAt.comp w
      (differentiableAt_cauchyRes hr.le hRt_cont hns)).differentiableWithinAt
  have hfac : ∀ w ∈ ball (0 : ℂ) r, cauchyRes R 0 r w g = R w₀ (Fc w) := fun w hw => by
    have hne : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w ≠ 0 := fun ζ hζ h => by
      rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; rw [mem_ball] at hw; linarith
    have hφ : ContinuousOn (fun ζ => (ζ - w)⁻¹) (sphere (0 : ℂ) r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hf := cInt_factor HR hr.le hw₀ hS hRc hφ
    have h2pi : (∮ ζ in C(0, r), (ζ - w)⁻¹) = 2 * π * I := circleIntegral_sub_inv_in hw
    have hcInt_eq : (2 * π * I : ℂ)⁻¹ • cInt R (fun ζ => (ζ - w)⁻¹ * (w₀ - ζ)) 0 r =
        cauchyRes Rtilde 0 r w := by
      unfold cauchyRes cInt Rtilde
      exact congrArg ((2 * π * I : ℂ)⁻¹ • ·)
        (circleIntegral.integral_congr hr.le fun ζ _ => (smul_smul _ _ _).symm)
    have h1 : cauchyRes R 0 r w = R w₀ * (1 + cauchyRes Rtilde 0 r w) := by
      rw [cauchyRes_eq, hf, mul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm, h2pi, smul_smul,
        inv_mul_cancel₀ two_pi_I_ne, one_smul, hcInt_eq, ← mul_add]
    have h2 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) h1
    simpa only [Fc, mul_apply_eq_comp, add_apply, one_apply_eq_self] using h2
  have hev : (fun w => cauchyRes R 0 r w g) =ᶠ[𝓝 z] fun w => R w₀ (Fc w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hfac w hw
  have hder : iteratedDeriv j (fun w => cauchyRes R 0 r w g) z = R w₀ (iteratedDeriv j Fc z) := by
    rw [hev.iteratedDeriv_eq j]
    exact clm_iteratedDeriv (R w₀) isOpen_ball hFc_diff j z hz
  exact ⟨hFc_diff, hfac, hder⟩

/-- **Cauchy spectral derivative transfer for the interior Cauchy chart `cauchyRes R 0 r₀`**:
for `closedBall z r ⊆ ball 0 r₀`, bounds `iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z` in
`X²`, `stripSup`, `a^{-1/4} ‖SE ·‖`, `y0Norm`, and `pinX` by `j! * B / r^j`. -/
theorem cauchyRes_cauchy_deriv_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r₀ r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hr₀ : 0 < r₀) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r₀))
    {z : ℂ} (hball : closedBall z r ⊆ ball (0 : ℂ) r₀)
    {g : 𝓗 × 𝓗} {B_amb B_sup B_E B_pin : ℝ}
    (_hBamb0 : 0 ≤ B_amb) (hBsup0 : 0 ≤ B_sup) (_hBE0 : 0 ≤ B_E) (_hBpin0 : 0 ≤ B_pin)
    (hamb : ∀ w ∈ sphere z r, ‖cauchyRes R 0 r₀ w g‖ ≤ B_amb)
    (hsup : ∀ w ∈ sphere z r, R10.stripSup ha P M (cauchyRes R 0 r₀ w g) ≤ B_sup)
    (hE : ∀ w ∈ sphere z r, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 r₀ w g).1‖ ≤ B_E)
    (hpin : ∀ w ∈ sphere z r, ‖R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g)‖ ≤ B_pin)
    (j : ℕ) :
    ‖iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z‖ ≤ (j.factorial : ℝ) * B_amb / r ^ j ∧
    R10.pairFormDomain ha (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) ∧
    R10.stripSup ha P M (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) ≤
      (j.factorial : ℝ) * B_sup / r ^ j ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).1‖ ≤
      (j.factorial : ℝ) * B_E / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) ≤
      (j.factorial : ℝ) * (B_sup + B_E) / r ^ j ∧
    ‖R10.pinX ha ω P w' (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z)‖ ≤
      (j.factorial : ℝ) * B_pin / r ^ j ∧
    R10.pinX ha ω P w' (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) =
      iteratedDeriv j (fun w => R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g)) z := by
  have hzU : z ∈ ball (0 : ℂ) r₀ := hball (mem_closedBall_self hr.le)
  have hw₀ : circleMap (0 : ℂ) r₀ 0 ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    hS (circleMap_mem_sphere 0 hr₀.le 0)
  obtain ⟨hFc_diff, hfac, hder⟩ :=
    iteratedDeriv_cauchyRes_factor ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      HR hr₀ hS hRc hzU g j
  let w₀ : ℂ := circleMap (0 : ℂ) r₀ 0
  let Rtilde : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := fun ζ => (w₀ - ζ) • R ζ
  let Fc : ℂ → 𝓗 × 𝓗 := fun w => g + cauchyRes Rtilde 0 r₀ w g
  have hdom : R10.pairFormDomain ha (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) := by
    rw [hder]; exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
  have hRg_diff : DifferentiableOn ℂ (fun w => cauchyRes R 0 r₀ w g) (ball (0 : ℂ) r₀) := by
    have h1 : DifferentiableOn ℂ (fun w => R w₀ (Fc w)) (ball (0 : ℂ) r₀) :=
      fun w hw => (R w₀).differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
    exact h1.congr hfac
  have hmk_dc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      DifferentiableOn ℂ f (ball (0 : ℂ) r₀) → DiffContOnCl ℂ f (ball z r) := fun hf =>
    DifferentiableOn.diffContOnCl (by rw [closure_ball z hr.ne']; exact hf.mono hball)
  have h1 : ‖iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z‖ ≤ (j.factorial : ℝ) * B_amb / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hRg_diff) hamb
  have h2 : R10.stripSup ha P M (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) ≤
      (j.factorial : ℝ) * B_sup / r ^ j := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · let ev := resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hcongr : ∀ w ∈ ball (0 : ℂ) r₀, ouRep ha (cauchyRes R 0 r₀ w g).1 x = ev (Fc w) :=
        fun w hw => by rw [hfac w hw]; rfl
      have hd1 : DifferentiableOn ℂ (fun w => ouRep ha (cauchyRes R 0 r₀ w g).1 x) (ball (0 : ℂ) r₀) := by
        have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
          fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
        exact h1'.congr hcongr
      have heq : (fun w => ouRep ha (cauchyRes R 0 r₀ w g).1 x) =ᶠ[𝓝 z] fun w => ev (Fc w) := by
        filter_upwards [isOpen_ball.mem_nhds hzU] with w hw; exact hcongr w hw
      have he1 : ouRep ha (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).1 x =
          iteratedDeriv j (fun w => ouRep ha (cauchyRes R 0 r₀ w g).1 x) z := by
        rw [heq.iteratedDeriv_eq j, clm_iteratedDeriv ev isOpen_ball hFc_diff j z hzU, hder]; rfl
      rw [he1]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd1)
        fun w hw => (R10.norm_ouRep_fst_le_stripSup hP0
          (by rw [hfac w (hball (sphere_subset_closedBall hw))]
              exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)) hx).trans (hsup w hw)
    · let ev := resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hcongr : ∀ w ∈ ball (0 : ℂ) r₀, ouRep ha (cauchyRes R 0 r₀ w g).2 x = ev (Fc w) :=
        fun w hw => by rw [hfac w hw]; rfl
      have hd2 : DifferentiableOn ℂ (fun w => ouRep ha (cauchyRes R 0 r₀ w g).2 x) (ball (0 : ℂ) r₀) := by
        have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
          fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
        exact h1'.congr hcongr
      have heq : (fun w => ouRep ha (cauchyRes R 0 r₀ w g).2 x) =ᶠ[𝓝 z] fun w => ev (Fc w) := by
        filter_upwards [isOpen_ball.mem_nhds hzU] with w hw; exact hcongr w hw
      have he2 : ouRep ha (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).2 x =
          iteratedDeriv j (fun w => ouRep ha (cauchyRes R 0 r₀ w g).2 x) z := by
        rw [heq.iteratedDeriv_eq j, clm_iteratedDeriv ev isOpen_ball hFc_diff j z hzU, hder]; rfl
      rw [he2]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd2)
        fun w hw => (R10.norm_ouRep_snd_le_stripSup hP0
          (by rw [hfac w (hball (sphere_subset_closedBall hw))]
              exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)) hx).trans (hsup w hw)
  have h3 : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).1‖ ≤
      (j.factorial : ℝ) * B_E / r ^ j := by
    let LSE : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))
    have hL_norm : ∀ V : 𝓗 × 𝓗, ‖LSE V‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := fun V => by
      dsimp only [LSE]
      rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    have hL_diff : DifferentiableOn ℂ (fun w => LSE (cauchyRes R 0 r₀ w g)) (ball (0 : ℂ) r₀) :=
      fun w hw => LSE.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    rw [← hL_norm, ← clm_iteratedDeriv LSE isOpen_ball hRg_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by rw [hL_norm]; exact hE w hw
  let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
  have hpin_eq_fn : ∀ w ∈ ball (0 : ℂ) r₀, R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g) =
      Lpin (cauchyRes R 0 r₀ w g) := fun w hw => by
    have hwm : (cauchyRes R 0 r₀ w g).2 ∈ formDomain ha := by
      rw [hfac w hw]; exact (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)).2
    exact R10.pinX_eq_pinCLM hP0 hω hωs hwm
  have hpin_eq : R10.pinX ha ω P w' (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) =
      iteratedDeriv j (fun w => R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g)) z := by
    have hcongr : (fun w => R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g)) =ᶠ[𝓝 z]
        fun w => Lpin (cauchyRes R 0 r₀ w g) := by
      filter_upwards [isOpen_ball.mem_nhds hzU] with w hw; exact hpin_eq_fn w hw
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hcongr.iteratedDeriv_eq j]
    exact (clm_iteratedDeriv Lpin isOpen_ball hRg_diff j z hzU).symm
  have h4 : ‖R10.pinX ha ω P w' (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z)‖ ≤
      (j.factorial : ℝ) * B_pin / r ^ j := by
    have hL_diff : DifferentiableOn ℂ (fun w => Lpin (cauchyRes R 0 r₀ w g)) (ball (0 : ℂ) r₀) :=
      fun w hw => Lpin.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, ← clm_iteratedDeriv Lpin isOpen_ball hRg_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by rw [← hpin_eq_fn w (hball (sphere_subset_closedBall hw))]; exact hpin w hw
  have hy0 : R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) ≤
      (j.factorial : ℝ) * (B_sup + B_E) / r ^ j := by
    unfold R10.y0Norm
    have : (j.factorial : ℝ) * B_sup / r ^ j + (j.factorial : ℝ) * B_E / r ^ j =
        (j.factorial : ℝ) * (B_sup + B_E) / r ^ j := by ring
    linarith
  exact ⟨h1, hdom, h2, h3, hy0, h4, hpin_eq⟩

set_option maxHeartbeats 1200000 in
/-- **Cauchy spectral derivative transfer for the filtered outputs `(W, k, v)` on the interior chart
`cauchyRes R 0 r₀`**. -/
theorem cauchyRes_filtered_cauchy_deriv_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r₀ r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hr₀ : 0 < r₀) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r₀))
    (hPne : ∀ w ∈ ball (0 : ℂ) r₀, w + (P : ℂ) ≠ 0)
    {Fa : 𝓗 × 𝓗} (hFa : R10.pairFormDomain ha Fa)
    {z : ℂ} (hball : closedBall z r ⊆ ball (0 : ℂ) r₀)
    {g : 𝓗 × 𝓗} {B_Wsup B_WE B_k B_v : ℝ}
    (hBWsup0 : 0 ≤ B_Wsup) (_hBWE0 : 0 ≤ B_WE) (_hBk0 : 0 ≤ B_k) (_hBv0 : 0 ≤ B_v)
    (hWsup : ∀ w ∈ sphere z r,
      R10.stripSup ha P M (R10.filterW ha ω P w' Fa w (cauchyRes R 0 r₀ w g)) ≤ B_Wsup)
    (hWE : ∀ w ∈ sphere z r,
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w (cauchyRes R 0 r₀ w g)).1‖ ≤ B_WE)
    (hk : ∀ w ∈ sphere z r, ‖R10.filterK ha ω P w' w (cauchyRes R 0 r₀ w g)‖ ≤ B_k)
    (hv : ∀ w ∈ sphere z r, ‖R10.filterV ha ω P w' w (cauchyRes R 0 r₀ w g)‖ ≤ B_v)
    (j : ℕ) :
    let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (cauchyRes R 0 r₀ w g)
    let Wf : ℂ → 𝓗 × 𝓗 := fun w => R10.filterW ha ω P w' Fa w (cauchyRes R 0 r₀ w g)
    let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (cauchyRes R 0 r₀ w g)
    R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
    R10.stripSup ha P M (iteratedDeriv j Wf z) ≤ (j.factorial : ℝ) * B_Wsup / r ^ j ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j Wf z).1‖ ≤
      (j.factorial : ℝ) * B_WE / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j ∧
    ‖iteratedDeriv j kf z‖ ≤ (j.factorial : ℝ) * B_k / r ^ j ∧
    ‖iteratedDeriv j vf z‖ ≤ (j.factorial : ℝ) * B_v / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by
  intro kf Wf vf
  have hzU : z ∈ ball (0 : ℂ) r₀ := hball (mem_closedBall_self hr.le)
  have hw₀ : circleMap (0 : ℂ) r₀ 0 ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    hS (circleMap_mem_sphere 0 hr₀.le 0)
  obtain ⟨hFc_diff, hfac, hder⟩ :=
    iteratedDeriv_cauchyRes_factor ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      HR hr₀ hS hRc hzU g j
  let w₀ : ℂ := circleMap (0 : ℂ) r₀ 0
  let Rtilde : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := fun ζ => (w₀ - ζ) • R ζ
  let Fc : ℂ → 𝓗 × 𝓗 := fun w => g + cauchyRes Rtilde 0 r₀ w g
  have hRg_diff : DifferentiableOn ℂ (fun w => cauchyRes R 0 r₀ w g) (ball (0 : ℂ) r₀) := by
    have h1' : DifferentiableOn ℂ (fun w => R w₀ (Fc w)) (ball (0 : ℂ) r₀) :=
      fun w hw => (R w₀).differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
    exact h1'.congr hfac
  let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
  have hpin_eq : ∀ w ∈ ball (0 : ℂ) r₀, R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g) =
      Lpin (cauchyRes R 0 r₀ w g) := fun w hw => by
    have hwm : (cauchyRes R 0 r₀ w g).2 ∈ formDomain ha := by
      rw [hfac w hw]; exact (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)).2
    exact R10.pinX_eq_pinCLM hP0 hω hωs hwm
  have hpin_diff : DifferentiableOn ℂ (fun w => R10.pinX ha ω P w' (cauchyRes R 0 r₀ w g)) (ball (0 : ℂ) r₀) := by
    have h1' : DifferentiableOn ℂ (fun w => Lpin (cauchyRes R 0 r₀ w g)) (ball (0 : ℂ) r₀) :=
      fun w hw => Lpin.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    exact h1'.congr hpin_eq
  have hk_diff : DifferentiableOn ℂ kf (ball (0 : ℂ) r₀) :=
    ((differentiableOn_const (P : ℂ)).div
      (differentiableOn_id.add (differentiableOn_const (P : ℂ))) hPne).mul hpin_diff
  have hv_diff : DifferentiableOn ℂ vf (ball (0 : ℂ) r₀) := differentiableOn_id.mul hk_diff
  have hWf_diff : DifferentiableOn ℂ Wf (ball (0 : ℂ) r₀) :=
    hRg_diff.sub (hk_diff.smul (differentiableOn_const Fa))
  let LW : (𝓗 × 𝓗) × ℂ →L[ℂ] 𝓗 × 𝓗 :=
    ContinuousLinearMap.fst ℂ (𝓗 × 𝓗) ℂ -
      (ContinuousLinearMap.toSpanSingleton ℂ Fa).comp (ContinuousLinearMap.snd ℂ (𝓗 × 𝓗) ℂ)
  have hpair_diff : DifferentiableOn ℂ (fun w => (cauchyRes R 0 r₀ w g, kf w)) (ball (0 : ℂ) r₀) :=
    hRg_diff.prodMk hk_diff
  have hWf_der : iteratedDeriv j Wf z =
      iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z - (iteratedDeriv j kf z) • Fa := by
    have h1 : Wf = fun w => LW (cauchyRes R 0 r₀ w g, kf w) := funext fun w => by
      dsimp only [Wf, LW, R10.filterW]; rfl
    rw [h1, clm_iteratedDeriv LW isOpen_ball hpair_diff j z hzU]
    have hpair_der : iteratedDeriv j (fun w => (cauchyRes R 0 r₀ w g, kf w)) z =
        (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z, iteratedDeriv j kf z) := by
      apply Prod.ext
      · exact (clm_iteratedDeriv (ContinuousLinearMap.fst ℂ (𝓗 × 𝓗) ℂ) isOpen_ball hpair_diff j z hzU).symm
      · exact (clm_iteratedDeriv (ContinuousLinearMap.snd ℂ (𝓗 × 𝓗) ℂ) isOpen_ball hpair_diff j z hzU).symm
    rw [hpair_der]; rfl
  have hdom_R : R10.pairFormDomain ha (iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z) := by
    rw [hder]; exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
  have hdom_W : R10.pairFormDomain ha (iteratedDeriv j Wf z) := by
    rw [hWf_der]; exact hdom_R.sub (hFa.smul _)
  have hmk_dc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      DifferentiableOn ℂ f (ball (0 : ℂ) r₀) → DiffContOnCl ℂ f (ball z r) := fun hf =>
    DifferentiableOn.diffContOnCl (by rw [closure_ball z hr.ne']; exact hf.mono hball)
  have h1 : R10.stripSup ha P M (iteratedDeriv j Wf z) ≤ (j.factorial : ℝ) * B_Wsup / r ^ j := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · let ev := resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hcongr : ∀ w ∈ ball (0 : ℂ) r₀, ouRep ha (Wf w).1 x =
          ev (Fc w) - kf w * ouRep ha Fa.1 x := fun w hw => by
        have hdom_w : R10.pairFormDomain ha (cauchyRes R 0 r₀ w g) := by
          rw [hfac w hw]; exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
        have hsm : kf w • Fa.1 ∈ formDomain ha := smul_mem_formDomain ha (kf w) hFa.1
        show ouRep ha ((cauchyRes R 0 r₀ w g).1 - kf w • Fa.1) x = _
        rw [ouRep_sub_of_mem ha hdom_w.1 hsm (sub_mem_formDomain ha hdom_w.1 hsm) hx0,
          ouRep_smul_of_mem ha (kf w) hFa.1 hsm hx0, hfac w hw]; rfl
      have hdiff_rhs : DifferentiableOn ℂ (fun w => ev (Fc w) - kf w * ouRep ha Fa.1 x) (ball (0 : ℂ) r₀) := by
        have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
          fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
        exact h1'.sub (hk_diff.mul (differentiableOn_const _))
      have hd1 : DifferentiableOn ℂ (fun w => ouRep ha (Wf w).1 x) (ball (0 : ℂ) r₀) :=
        hdiff_rhs.congr hcongr
      have he1 : ouRep ha (iteratedDeriv j Wf z).1 x = iteratedDeriv j (fun w => ouRep ha (Wf w).1 x) z := by
        have hsm : iteratedDeriv j kf z • Fa.1 ∈ formDomain ha := smul_mem_formDomain ha _ hFa.1
        rw [hWf_der]
        change ouRep ha ((iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).1 -
            iteratedDeriv j kf z • Fa.1) x = _
        rw [ouRep_sub_of_mem ha hdom_R.1 hsm (sub_mem_formDomain ha hdom_R.1 hsm) hx0,
          ouRep_smul_of_mem ha _ hFa.1 hsm hx0]
        let L1 : ℂ × ℂ →L[ℂ] ℂ :=
          ContinuousLinearMap.fst ℂ ℂ ℂ -
            (ouRep ha Fa.1 x) • ContinuousLinearMap.snd ℂ ℂ ℂ
        have hpd : DifferentiableOn ℂ (fun w => (ev (Fc w), kf w)) (ball (0 : ℂ) r₀) := by
          have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
            fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
          exact h1'.prodMk hk_diff
        have hev : (fun w => ouRep ha (Wf w).1 x) =ᶠ[𝓝 z] fun w => L1 (ev (Fc w), kf w) := by
          filter_upwards [isOpen_ball.mem_nhds hzU] with w hw
          rw [hcongr w hw]; dsimp only [L1]
          rw [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_comm]
        rw [hev.iteratedDeriv_eq j, clm_iteratedDeriv L1 isOpen_ball hpd j z hzU]
        have hp_der : iteratedDeriv j (fun w => (ev (Fc w), kf w)) z =
            (iteratedDeriv j (fun w => ev (Fc w)) z, iteratedDeriv j kf z) := by
          apply Prod.ext
          · exact (clm_iteratedDeriv (ContinuousLinearMap.fst ℂ ℂ ℂ) isOpen_ball hpd j z hzU).symm
          · exact (clm_iteratedDeriv (ContinuousLinearMap.snd ℂ ℂ ℂ) isOpen_ball hpd j z hzU).symm
        rw [hp_der, clm_iteratedDeriv ev isOpen_ball hFc_diff j z hzU, hder]
        dsimp only [L1, ev, resEvalFst]
        rw [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_comm]; rfl
      rw [he1]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd1)
        fun w hw => by
          have hw_dom : R10.pairFormDomain ha (cauchyRes R 0 r₀ w g) := by
            rw [hfac w (hball (sphere_subset_closedBall hw))]
            exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
          exact (R10.norm_ouRep_fst_le_stripSup hP0 (hw_dom.sub (hFa.smul _)) hx).trans (hWsup w hw)
    · let ev := resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hcongr : ∀ w ∈ ball (0 : ℂ) r₀, ouRep ha (Wf w).2 x =
          ev (Fc w) - kf w * ouRep ha Fa.2 x := fun w hw => by
        have hdom_w : R10.pairFormDomain ha (cauchyRes R 0 r₀ w g) := by
          rw [hfac w hw]; exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
        have hsm : kf w • Fa.2 ∈ formDomain ha := smul_mem_formDomain ha (kf w) hFa.2
        show ouRep ha ((cauchyRes R 0 r₀ w g).2 - kf w • Fa.2) x = _
        rw [ouRep_sub_of_mem ha hdom_w.2 hsm (sub_mem_formDomain ha hdom_w.2 hsm) hx0,
          ouRep_smul_of_mem ha (kf w) hFa.2 hsm hx0, hfac w hw]; rfl
      have hdiff_rhs : DifferentiableOn ℂ (fun w => ev (Fc w) - kf w * ouRep ha Fa.2 x) (ball (0 : ℂ) r₀) := by
        have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
          fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
        exact h1'.sub (hk_diff.mul (differentiableOn_const _))
      have hd2 : DifferentiableOn ℂ (fun w => ouRep ha (Wf w).2 x) (ball (0 : ℂ) r₀) :=
        hdiff_rhs.congr hcongr
      have he2 : ouRep ha (iteratedDeriv j Wf z).2 x = iteratedDeriv j (fun w => ouRep ha (Wf w).2 x) z := by
        have hsm : iteratedDeriv j kf z • Fa.2 ∈ formDomain ha := smul_mem_formDomain ha _ hFa.2
        rw [hWf_der]
        change ouRep ha ((iteratedDeriv j (fun w => cauchyRes R 0 r₀ w g) z).2 -
            iteratedDeriv j kf z • Fa.2) x = _
        rw [ouRep_sub_of_mem ha hdom_R.2 hsm (sub_mem_formDomain ha hdom_R.2 hsm) hx0,
          ouRep_smul_of_mem ha _ hFa.2 hsm hx0]
        let L2 : ℂ × ℂ →L[ℂ] ℂ :=
          ContinuousLinearMap.fst ℂ ℂ ℂ -
            (ouRep ha Fa.2 x) • ContinuousLinearMap.snd ℂ ℂ ℂ
        have hpd : DifferentiableOn ℂ (fun w => (ev (Fc w), kf w)) (ball (0 : ℂ) r₀) := by
          have h1' : DifferentiableOn ℂ (fun w => ev (Fc w)) (ball (0 : ℂ) r₀) :=
            fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hFc_diff w hw)
          exact h1'.prodMk hk_diff
        have hev : (fun w => ouRep ha (Wf w).2 x) =ᶠ[𝓝 z] fun w => L2 (ev (Fc w), kf w) := by
          filter_upwards [isOpen_ball.mem_nhds hzU] with w hw
          rw [hcongr w hw]; dsimp only [L2]
          rw [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_comm]
        rw [hev.iteratedDeriv_eq j, clm_iteratedDeriv L2 isOpen_ball hpd j z hzU]
        have hp_der : iteratedDeriv j (fun w => (ev (Fc w), kf w)) z =
            (iteratedDeriv j (fun w => ev (Fc w)) z, iteratedDeriv j kf z) := by
          apply Prod.ext
          · exact (clm_iteratedDeriv (ContinuousLinearMap.fst ℂ ℂ ℂ) isOpen_ball hpd j z hzU).symm
          · exact (clm_iteratedDeriv (ContinuousLinearMap.snd ℂ ℂ ℂ) isOpen_ball hpd j z hzU).symm
        rw [hp_der, clm_iteratedDeriv ev isOpen_ball hFc_diff j z hzU, hder]
        dsimp only [L2, ev, resEvalSnd]
        rw [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_comm]; rfl
      rw [he2]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd2)
        fun w hw => by
          have hw_dom : R10.pairFormDomain ha (cauchyRes R 0 r₀ w g) := by
            rw [hfac w (hball (sphere_subset_closedBall hw))]
            exact R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ _)
          exact (R10.norm_ouRep_snd_le_stripSup hP0 (hw_dom.sub (hFa.smul _)) hx).trans (hWsup w hw)
  have h2 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j Wf z).1‖ ≤
      (j.factorial : ℝ) * B_WE / r ^ j := by
    let LSE : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))
    have hL_norm : ∀ V : 𝓗 × 𝓗, ‖LSE V‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := fun V => by
      dsimp only [LSE]
      rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    have hL_diff : DifferentiableOn ℂ (fun w => LSE (Wf w)) (ball (0 : ℂ) r₀) :=
      fun w hw => LSE.differentiableAt.comp_differentiableWithinAt w (hWf_diff w hw)
    rw [← hL_norm, ← clm_iteratedDeriv LSE isOpen_ball hWf_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by rw [hL_norm]; exact hWE w hw
  have h3 : ‖iteratedDeriv j kf z‖ ≤ (j.factorial : ℝ) * B_k / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hk_diff) hk
  have h4 : ‖iteratedDeriv j vf z‖ ≤ (j.factorial : ℝ) * B_v / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hv_diff) hv
  have hy0 : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j := by
    unfold R10.y0Norm
    have : (j.factorial : ℝ) * B_Wsup / r ^ j + (j.factorial : ℝ) * B_WE / r ^ j =
        (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j := by ring
    linarith
  have htot : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by
    have : (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j +
        (j.factorial : ℝ) * B_k / r ^ j + (j.factorial : ℝ) * B_v / r ^ j =
        (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by ring
    linarith
  exact ⟨hdom_W, h1, h2, hy0, h3, h4, htot⟩

end CompactCauchy

end ThermoBlowup.BurnRows
