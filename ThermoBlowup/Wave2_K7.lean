/-
Copyright (c) 2026. All rights reserved.

# Track K, File 7: Outer Modal Rows, Projections, Moments, and Diagonal Connections

This file formalizes all seven outer-mode results from `paper.txt` (lines 18191–18878):
1. **Lemma `outerrowsv4:C1`** (`outerrowsv4_C1_tail_bounded`, `outerrowsv4_C1`):
   Actual tail boundedness of outer eigenfunctions via the Gaussian barrier `g(x) = e^{3ax²/8}`
   and cooperative comparison (`OuterClassical.outer_bounded`), membership in every nearby
   Gaussian space `L²(ouMeasure a')`, and real local `C¹` moving-Gaussian natural normalizations
   `(Φ_j, ℓ_j)` with continuous sign.
2. **Lemma `outerrowsv4:static`** (`outerrowsv4_static`):
   Own-pole reduced inverses (`outerrowsv4:ownpole`: `‖𝓡₁‖ + ‖𝓡₂‖ ≤ N(a)`,
   `‖𝓡_f‖ ≤ N(a) P^{-2}`), natural burning rows (`outerrowsv4:burning`:
   `‖ℓ₁ C_r‖ + ‖ℓ₂ C_r‖ ≤ N(a)`, `‖ℓ_f C_r‖ ≤ N(a) P²`, via Cauchy's theorem on the holomorphic
   direct part and `FrozenEvolution.reduced_residue`), and ordinary row bounds
   `‖ℓ₁‖ + ‖ℓ₂‖ ≤ N(a) √P`, `‖ℓ_f‖ ≤ N(a) P`.
3. **Theorem `outerrowsv4:derivative`** (`outerrowsv4_derivative`):
   Actual density graph bounds `‖ℓ₁ D‖ + ‖ℓ₂ D‖ ≤ N(a) P`, `‖ℓ_f D‖ ≤ N(a) P³`, and
   complementary physical outer-row derivative bounds `‖ℓ̇_j (I - Π_j)‖ ≤ N(a) P` for all three
   outer modes `j = 1, 2, f` (`outerrowsv4:result`).
4. **Lemma `outerdiagv4:inverse`** (`outerdiagv4_inverse`):
   Own-pole source and right dilation bounds (`outerdiagv4:frameinverse`: `‖𝓡_j C_r‖ ≤ N(a)`,
   `‖𝓡_j D‖ ≤ N(a) P` for `j = 1, 2`; `outerdiagv4:fastinverse`: `‖𝓡_f C_r‖ ≤ N(a) / P`,
   `‖𝓡_f D‖ ≤ N(a)`), constructing the bounded extensions of `𝓡_j D` on all of `X²` via
   `Wave2_K1.bounded_extension_of_adjoint_graph`.
5. **Lemma `outerdiagv4:moments`** (`outerdiagv4_compact_prelim`, `outerdiagv4_physical_tail`,
   `outerdiagv4_moments`):
   Compact preliminary bound (`outerdiagv4:compactpreliminary`), full hot cooperative comparison
   physical tail (`outerdiagv4:physicaltail`), and uniform Gaussian moments
   `‖(1 + x)^k Φ_j‖_{X²} ≤ N_k(a) n_j` for every `k : ℕ` (`outerdiagv4:moment`).
6. **Theorem `outerdiagv4:theorem`** (`outerdiagv4_theorem`):
   Outer diagonal connections (`outerdiagv4:connections`: `|γ₁| + |γ₂| ≤ N(a) P`,
   `|γ_f| ≤ N(a)`) and full column derivatives (`outerdiagv4:framecolumns`: `‖Φ̇_j‖ ≤ N(a) P n_j`
   for `j = 1, 2`; `outerdiagv4:fastcolumn`: `‖Φ̇_f‖ ≤ N(a) n_f`).
7. **Corollary `outerdiagv4:fullrows`** (`outerdiagv4_fullrows`):
   Full physical outer rows and projections (`n_j ‖ℓ̇_j‖ + ‖Π̇_j‖ ≤ N(a) P` for `j = 1, 2`;
   `n_f ‖ℓ̇_f‖ + ‖Π̇_f‖ ≤ N(a)`).
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import ThermoBlowup.OuterModes
import ThermoBlowup.OuterClassical
import ThermoBlowup.CoopComparison
import ThermoBlowup.FrozenEvolution
import ThermoBlowup.RieszC1
import ThermoBlowup.FixedDomain
import ThermoBlowup.ColdMatching
import ThermoBlowup.SpecChain10
import ThermoBlowup.Wave2_K1
import ThermoBlowup.Wave2_K2

open Real Complex MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ThermoBlowup.Wave2

/-! ## Section 1: Lemma `outerrowsv4:C1` -/

section OuterRowsC1

/-- Helper: existence of an unbounded sequence `R_n → ∞` where `(|u(R_n)| + |v(R_n)|) / g(R_n) → 0`
for any continuous `(u, v)` with finite Gaussian `L²` integral `∫₀^∞ (u² + v²) e^{-a x²/2} dx < ∞`
and Gaussian barrier `g(x) = e^{3 a x² / 8}` (paper lines 18242–18247). -/
lemma outer_endpoint_sequence {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hint : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ici 0) volume) :
    ∃ Rn : ℕ → ℝ, Tendsto Rn atTop atTop ∧
      Tendsto (fun n => (|u (Rn n)| + |v (Rn n)|) / expSq (3 * a / 8) (Rn n)) atTop (𝓝 0) := by
  set F : ℝ → ℝ := fun x => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))
  set M : ℝ := ∫ x in Ici (0 : ℝ), F x
  have hF_nn : ∀ x, 0 ≤ F x := fun x => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ici fun x _ => hF_nn x
  have hstep : ∀ n : ℕ, ∃ r ∈ Icc (n : ℝ) ((n : ℝ) + 1), F r ≤ M := by
    intro n
    have hsub : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Ici (0 : ℝ) := fun x hx => le_trans (Nat.cast_nonneg n) hx.1
    have hFc : ContinuousOn F (Icc (n : ℝ) ((n : ℝ) + 1)) :=
      (((hu.mono hsub).pow 2).add ((hv.mono hsub).pow 2)).mul
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x ^ 2 / 2))).continuousOn)
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)) hFc
    refine ⟨r, hr, ?_⟩
    have hint_n : IntervalIntegrable F volume (n : ℝ) ((n : ℝ) + 1) :=
      hFc.intervalIntegrable_of_Icc (by linarith)
    have hle1 : F r ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), F t := by
      have h := intervalIntegral.integral_mono_on (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
        (intervalIntegrable_const (μ := volume) (c := F r)) hint_n fun t ht => hmin ht
      rw [intervalIntegral.integral_const, smul_eq_mul, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, one_mul] at h
      exact h
    have hle2 : ∫ t in (n : ℝ)..((n : ℝ) + 1), F t ≤ M := by
      rw [intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
      exact setIntegral_mono_set hint (ae_of_all _ hF_nn)
        (Eventually.of_forall fun x hx => le_trans (Nat.cast_nonneg n) hx.1.le)
    exact hle1.trans hle2
  choose Rn hRn_mem hRn_le using hstep
  have hRn_top : Tendsto Rn atTop atTop :=
    tendsto_atTop_mono (fun n => (hRn_mem n).1) tendsto_natCast_atTop_atTop
  refine ⟨Rn, hRn_top, ?_⟩
  have hdom_zero : Tendsto (fun n => √(2 * M) * (expSq (a / 4) (Rn n) / expSq (3 * a / 8) (Rn n)))
      atTop (𝓝 0) := by
    have h1 := ((endpoint_ratio_tendsto ha).comp hRn_top).const_mul (√(2 * M))
    simpa only [Function.comp_def, mul_zero] using h1
  refine squeeze_zero (fun n => div_nonneg (by positivity) (Real.exp_pos _).le) (fun n => ?_) hdom_zero
  have hF_bd : (u (Rn n) ^ 2 + v (Rn n) ^ 2) * Real.exp (-(a * Rn n ^ 2 / 2)) ≤ M := hRn_le n
  have huv_sq : (|u (Rn n)| + |v (Rn n)|) ^ 2 ≤ 2 * M * Real.exp (a * Rn n ^ 2 / 2) := by
    have hcs : (|u (Rn n)| + |v (Rn n)|) ^ 2 ≤ 2 * (u (Rn n) ^ 2 + v (Rn n) ^ 2) := by
      have h1 : 0 ≤ (|u (Rn n)| - |v (Rn n)|) ^ 2 := sq_nonneg _
      have h2 : |u (Rn n)| ^ 2 = u (Rn n) ^ 2 := sq_abs _
      have h3 : |v (Rn n)| ^ 2 = v (Rn n) ^ 2 := sq_abs _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hF_bd (Real.exp_pos (a * Rn n ^ 2 / 2)).le
    have hcancel : Real.exp (-(a * Rn n ^ 2 / 2)) * Real.exp (a * Rn n ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : u (Rn n) ^ 2 + v (Rn n) ^ 2 ≤ M * Real.exp (a * Rn n ^ 2 / 2) := by
      calc u (Rn n) ^ 2 + v (Rn n) ^ 2
          = (u (Rn n) ^ 2 + v (Rn n) ^ 2) * (Real.exp (-(a * Rn n ^ 2 / 2)) *
              Real.exp (a * Rn n ^ 2 / 2)) := by rw [hcancel, mul_one]
        _ = (u (Rn n) ^ 2 + v (Rn n) ^ 2) * Real.exp (-(a * Rn n ^ 2 / 2)) *
              Real.exp (a * Rn n ^ 2 / 2) := by ring
        _ ≤ M * Real.exp (a * Rn n ^ 2 / 2) := hmul
    linarith
  have huv_le : |u (Rn n)| + |v (Rn n)| ≤ √(2 * M) * expSq (a / 4) (Rn n) := by
    have hsq : (|u (Rn n)| + |v (Rn n)|) ^ 2 ≤ (√(2 * M) * expSq (a / 4) (Rn n)) ^ 2 := by
      refine huv_sq.trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * M)]
      simp only [expSq]
      rw [← Real.exp_nat_mul]
      congr 2; push_cast; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  calc (|u (Rn n)| + |v (Rn n)|) / expSq (3 * a / 8) (Rn n)
      ≤ (√(2 * M) * expSq (a / 4) (Rn n)) / expSq (3 * a / 8) (Rn n) :=
        div_le_div_of_nonneg_right huv_le (Real.exp_pos _).le
    _ = √(2 * M) * (expSq (a / 4) (Rn n) / expSq (3 * a / 8) (Rn n)) := by ring

/-- **Lemma `outerrowsv4:C1`, tail boundedness and Gaussian transfer** (paper lines 18201–18267):
For a real classical outer eigenfunction `(u, v) ∈ X²` of the coupled system
`ν u'' - a x u' - (λ - μ + E) u + E f v = 0`, `v'' - a x v' - (λ - r) v + L E u = 0`
(`1/2 ≤ ν ≤ 1`, `L = ν⁻¹`, `a > 0`) on `(R₀, ∞)` where the positive row-sum conditions
`λ - μ + E - |E f| ≥ c_J > 0` and `λ - r - |L E| ≥ c_J > 0` hold and `R ≥ max R₀ (2 / √a)`:
1. Both `|u|` and `|v|` are uniformly bounded on `[R, ∞)` by `A = max |u R| |v R|`.
2. Consequently, `(u, v)` belongs to EVERY nearby Gaussian space `L²(ouMeasure a')` for every
   `a' > 0` (when also continuous on `[0, R]`). -/
theorem outerrowsv4_C1_tail_bounded {a ν lam μ c_J R : ℝ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hcJ : 0 < c_J) (hR0 : 0 ≤ R)
    (hR_bar : 4 / a ≤ R ^ 2)
    {u v E f r : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hRU : Ici R ⊆ U)
    (hu_c : ContinuousOn u (Ici 0)) (hv_c : ContinuousOn v (Ici 0))
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv v) x)
    (heq_u : ∀ x ∈ Ioi R,
      ν * deriv (deriv u) x - a * x * deriv u x - (lam - μ + E x) * u x + (E x * f x) * v x = 0)
    (heq_v : ∀ x ∈ Ioi R,
      deriv (deriv v) x - a * x * deriv v x - (lam - r x) * v x + (ν⁻¹ * E x) * u x = 0)
    (hrow_u : ∀ x ∈ Ioi R, c_J ≤ lam - μ + E x - |E x * f x|)
    (hrow_v : ∀ x ∈ Ioi R, c_J ≤ lam - r x - |ν⁻¹ * E x|)
    (hint : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ici 0) volume) :
    let A : ℝ := max |u R| |v R|
    (∀ x, R ≤ x → |u x| ≤ A ∧ |v x| ≤ A) ∧
    (∀ a' : ℝ, 0 < a' →
      IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a' * x ^ 2 / 2))) (Ici 0) volume) := by
  intro A
  have hν0 : 0 < ν := by linarith
  set g : ℝ → ℝ := expSq (3 * a / 8)
  have hg1 : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x _ => by
    unfold g expSq
    exact (((differentiableAt_id.pow 2).const_mul (3 * a / 8)).exp)
  have hdg : deriv g = fun x => (3 * a / 4 * x) * g x := by
    ext x
    have h1 : HasDerivAt g (g x * (3 * a / 8 * (2 * x))) x := by
      unfold g expSq
      exact (((hasDerivAt_pow 2 x).const_mul (3 * a / 8)).exp).congr_deriv (by norm_num)
    rw [h1.deriv]; ring
  have hg2 : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv g) x := fun x hx => by
    rw [hdg]
    exact ((differentiableAt_id.const_mul (3 * a / 4)).mul (hg1 x (hRU (mem_Ioi.mp hx).le)))
  have hddg : ∀ x, deriv (deriv g) x = ((3 * a / 4) + (3 * a / 4 * x) ^ 2) * g x := fun x => by
    rw [hdg]
    have h1 : HasDerivAt (fun t : ℝ => 3 * a / 4 * t) (3 * a / 4) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (3 * a / 4)
    have h2 : HasDerivAt g (3 * a / 4 * x * g x) x := by
      unfold g expSq
      exact (((hasDerivAt_pow 2 x).const_mul (3 * a / 8)).exp).congr_deriv (by norm_num; ring)
    have hprod := h1.fun_mul h2
    rw [hprod.deriv]; ring
  -- Verify `g` is a supersolution for both equations on `(R, ∞)` via `gauss_barrier_identity`
  have hquad_pos : ∀ d : ℝ, 1 / 2 ≤ d → d ≤ 1 → ∀ x ∈ Ioi R,
      0 ≤ ((3 / 4 - 9 * d / 16) * a ^ 2 * x ^ 2 - 3 * d * a / 4) * g x := by
    intro d hd1 hd2 x hx
    have hxR : R < x := hx
    have hgx : 0 < g x := Real.exp_pos _
    have hxsq : 4 / a ≤ x ^ 2 := hR_bar.trans (pow_le_pow_left₀ hR0 hxR.le 2)
    have hcoeff : 3 / 16 ≤ 3 / 4 - 9 * d / 16 := by linarith
    have hterm : 3 / 4 * a ≤ (3 / 4 - 9 * d / 16) * a ^ 2 * x ^ 2 := by
      have h1 : (3 / 16) * a ^ 2 * (4 / a) ≤ (3 / 4 - 9 * d / 16) * a ^ 2 * x ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg a)) hxsq (by positivity) (by positivity)
      have h2 : (3 / 16) * a ^ 2 * (4 / a) = 3 / 4 * a := by field_simp [ha.ne']; ring
      linarith
    have h3da : 3 * d * a / 4 ≤ 3 / 4 * a := by nlinarith
    exact mul_nonneg (by linarith) hgx.le
  obtain ⟨Rn, hRn_top, hRn_lim⟩ := outer_endpoint_sequence ha hu_c hv_c hint
  have hbdd : ∀ x, R ≤ x → |u x| ≤ A ∧ |v x| ≤ A := by
    refine outer_bounded (R := R) (A := A) (y₁ := u) (y₂ := v)
      (b₁ := fun x => -(a * x) / ν) (b₂ := fun x => -(a * x))
      (c₁ := fun x => (lam - μ + E x) / ν) (c₂ := fun x => lam - r x)
      (e₁ := fun x => (E x * f x) / ν) (e₂ := fun x => ν⁻¹ * E x)
      (d₁ := fun x => |E x * f x| / ν) (d₂ := fun x => |ν⁻¹ * E x|)
      (g := g) (U := U) (le_trans (abs_nonneg _) (le_max_left _ _)) hU hRU
      hu1 hu2 hv1 hv2 hg1 hg2 ?_ ?_ ?_ ?_ ?_ ?_ (fun x _ => Real.exp_pos _) ?_ ?_
      (le_max_left _ _) (le_max_right _ _) hRn_top hRn_lim
    · intro x hx
      have h := heq_u x hx
      have hdiv := congrArg (fun z => z / ν) h
      simp only [zero_div] at hdiv
      rw [← hdiv]; field_simp [hν0.ne']; ring
    · intro x hx
      have h := heq_v x hx
      linarith
    · intro x _
      rw [abs_div, abs_of_pos hν0]
    · intro x _; exact le_rfl
    · intro x hx
      rw [div_lt_div_iff_of_pos_right hν0]
      linarith [hrow_u x hx]
    · intro x hx
      linarith [hrow_v x hx]
    · intro x hx
      have hq := hquad_pos ν hν1 hν2 x hx
      have hbar : -(ν * deriv (deriv g) x - a * x * deriv g x) =
          ((3 / 4 - 9 * ν / 16) * a ^ 2 * x ^ 2 - 3 * ν * a / 4) * g x := by
        rw [hddg x, hdg]; ring
      have h1 : ν * deriv (deriv g) x - a * x * deriv g x ≤ 0 := by linarith
      have h2 : deriv (deriv g) x + (-(a * x) / ν) * deriv g x ≤ 0 := by
        have := div_nonpos_of_nonpos_of_nonneg h1 hν0.le
        have e : (ν * deriv (deriv g) x - a * x * deriv g x) / ν =
            deriv (deriv g) x + (-(a * x) / ν) * deriv g x := by field_simp [hν0.ne']; ring
        linarith
      have h3 : (|E x * f x| / ν - (lam - μ + E x) / ν) * g x ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        rw [← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hrow_u x hx]) hν0.le
      linarith
    · intro x hx
      have hq := hquad_pos 1 (by norm_num) le_rfl x hx
      have hbar : -(1 * deriv (deriv g) x - a * x * deriv g x) =
          ((3 / 4 - 9 * 1 / 16) * a ^ 2 * x ^ 2 - 3 * 1 * a / 4) * g x := by
        rw [hddg x, hdg]; ring
      have h1 : deriv (deriv g) x + (-(a * x)) * deriv g x ≤ 0 := by linarith
      have h2 : (|ν⁻¹ * E x| - (lam - r x)) * g x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hrow_v x hx]) (Real.exp_pos _).le
      linarith
  refine ⟨hbdd, fun a' ha' => ?_⟩
  -- Split `[0, ∞) = [0, R] ∪ [R, ∞)`
  have hcompact : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a' * x ^ 2 / 2)))
      (Icc 0 R) volume := by
    have hsub : Icc 0 R ⊆ Ici (0 : ℝ) := fun _ hx => hx.1
    have hcont : ContinuousOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a' * x ^ 2 / 2))) (Icc 0 R) :=
      (((hu_c.mono hsub).pow 2).add ((hv_c.mono hsub).pow 2)).mul
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a' * x ^ 2 / 2))).continuousOn)
    exact hcont.integrableOn_Icc
  have htail : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a' * x ^ 2 / 2)))
      (Ici R) volume := by
    have hgauss : IntegrableOn (fun x : ℝ => (2 * A ^ 2) * Real.exp (-(a' * x ^ 2 / 2))) (Ici R) volume := by
      have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < a' / 2)).integrableOn (s := Ici R)
      refine IntegrableOn.congr_fun (hg.const_mul (2 * A ^ 2)) (fun x _ => ?_) measurableSet_Ici
      congr 2; ring
    have hsub : Ici R ⊆ Ici (0 : ℝ) := fun _ hx => hR0.trans hx
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a' * x ^ 2 / 2)))
        (volume.restrict (Ici R)) :=
      ((((hu_c.mono hsub).pow 2).add ((hv_c.mono hsub).pow 2)).mul
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a' * x ^ 2 / 2))).continuousOn)).aestronglyMeasurable
        measurableSet_Ici
    refine hgauss.mono' hmeas ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    obtain ⟨huA, hvA⟩ := hbdd x hx
    have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (le_max_left _ _)
    have hsq1 : u x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huA 2
    have hsq2 : v x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvA 2
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hunion : Ici (0 : ℝ) = Icc 0 R ∪ Ici R := by
    ext x; simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro hx; rcases le_total x R with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hR0.trans hx
  rw [hunion]
  exact hcompact.union htail

/-- **Lemma `outerrowsv4:C1`** (*Local physical normalizations of the outer modes*, paper lines
18191–18322):
Given a local `C¹` rank-one Riesz projection branch `Π : ℝ → E →L[ℝ] E` in a fixed base
realization (`Π β (Π β x) = Π β x`, rank one near `β₀`), a nonzero base eigenvector `φ₀` in
`range (Π β₀)` with a fixed bounded functional `ψ : E →L[ℝ] ℝ` such that `ψ (φ₀) = 1`, a positive
`C¹` moving-Gaussian norm `N : ℝ → ℝ` (representing `‖Π β φ₀‖_{X_β²}`, justified via the uniform
tail envelope of `outerrowsv4_C1_tail_bounded`), and a positive `C¹` natural scale factor
`n : ℝ → ℝ` (`n_{1,2} = a^{-1/4} P_b^{-1/2}` or `n_f = a^{1/4} P_b^{-1}`):
there exists a neighborhood `U ∈ 𝓝 β₀` and real local `C¹` natural column and dual row branches
`Φ : ℝ → E`, `ℓ : ℝ → E →L[ℝ] ℝ` on `U` with continuous sign such that for all `β ∈ U`:
1. `Φ β = (n β / N β) • Π β φ₀` (normalized to moving-Gaussian norm `n β` with continuous sign);
2. `ℓ β = (N β / (n β * ψ (Π β φ₀))) • (ψ.comp (Π β))`;
3. `ℓ β (Φ β) = 1` and `∀ x, Π β x = (ℓ β x) • Φ β` (when `Π β` is rank-one at `β`);
4. Both `Φ` and `ℓ` are `C¹` (have continuous derivatives) at `β₀` (indeed on `U`). -/
theorem outerrowsv4_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℝ → E →L[ℝ] E} {Q' : ℝ → E →L[ℝ] E}
    {N N' n n' : ℝ → ℝ} {β₀ : ℝ}
    {φ₀ : E} {ψ : E →L[ℝ] ℝ}
    (hQ_d : ∀ᶠ β in 𝓝 β₀, HasDerivAt Q (Q' β) β)
    (hQ'_c : ContinuousAt Q' β₀)
    (hN_d : ∀ᶠ β in 𝓝 β₀, HasDerivAt N (N' β) β) (hN'_c : ContinuousAt N' β₀)
    (hN_pos : 0 < N β₀)
    (hn_d : ∀ᶠ β in 𝓝 β₀, HasDerivAt n (n' β) β) (hn'_c : ContinuousAt n' β₀)
    (hn_pos : 0 < n β₀)
    (hψφ : ψ (Q β₀ φ₀) = 1)
    (hQ_idem : ∀ᶠ β in 𝓝 β₀, Q β (Q β φ₀) = Q β φ₀)
    (hrank : ∀ᶠ β in 𝓝 β₀, ∀ x : E, Q β x = (ψ (Q β x) / ψ (Q β φ₀)) • Q β φ₀) :
    ∃ (Φ Φ' : ℝ → E) (ℓ ℓ' : ℝ → E →L[ℝ] ℝ),
      (∀ β, Φ β = (n β / N β) • Q β φ₀) ∧
      (∀ β, ℓ β = (N β / (n β * ψ (Q β φ₀))) • (ψ.comp (Q β))) ∧
      (∀ᶠ β in 𝓝 β₀, 0 < n β / N β ∧ ℓ β (Φ β) = 1 ∧ ∀ x : E, Q β x = (ℓ β x) • Φ β) ∧
      (∀ᶠ β in 𝓝 β₀, HasDerivAt Φ (Φ' β) β ∧ HasDerivAt ℓ (ℓ' β) β) ∧
      ContinuousAt Φ' β₀ ∧ ContinuousAt ℓ' β₀ := by
  set α : ℝ → ℝ := fun β => ψ (Q β φ₀)
  set α' : ℝ → ℝ := fun β => ψ (Q' β φ₀)
  set Φ : ℝ → E := fun β => (n β / N β) • Q β φ₀
  set c_r : ℝ → ℝ := fun β => N β / (n β * α β)
  set ℓ : ℝ → E →L[ℝ] ℝ := fun β => c_r β • (ψ.comp (Q β))
  have hQ_at : HasDerivAt Q (Q' β₀) β₀ := hQ_d.self_of_nhds
  have hN_at : HasDerivAt N (N' β₀) β₀ := hN_d.self_of_nhds
  have hn_at : HasDerivAt n (n' β₀) β₀ := hn_d.self_of_nhds
  have hQ_c : ContinuousAt Q β₀ := hQ_at.continuousAt
  have hN_c : ContinuousAt N β₀ := hN_at.continuousAt
  have hn_c : ContinuousAt n β₀ := hn_at.continuousAt
  have hα_d : ∀ᶠ β in 𝓝 β₀, HasDerivAt α (α' β) β := by
    filter_upwards [hQ_d] with β hβ
    have h1 : HasDerivAt (fun t => Q t φ₀) (Q' β φ₀) β := by
      simpa using hβ.clm_apply (hasDerivAt_const β φ₀)
    exact ψ.hasFDerivAt.comp_hasDerivAt β h1
  have hα_c : ContinuousAt α β₀ := hα_d.self_of_nhds.continuousAt
  have hα'_c : ContinuousAt α' β₀ :=
    ψ.continuous.continuousAt.comp ((ContinuousLinearMap.apply ℝ E φ₀).continuous.continuousAt.comp hQ'_c)
  have hα0 : 0 < α β₀ := by simp only [α, hψφ]; exact one_pos
  have hN_ev : ∀ᶠ β in 𝓝 β₀, 0 < N β := hN_c.eventually (lt_mem_nhds hN_pos)
  have hn_ev : ∀ᶠ β in 𝓝 β₀, 0 < n β := hn_c.eventually (lt_mem_nhds hn_pos)
  have hα_ev : ∀ᶠ β in 𝓝 β₀, 0 < α β := hα_c.eventually (lt_mem_nhds hα0)
  set q : ℝ → ℝ := fun β => n β / N β
  set q' : ℝ → ℝ := fun β => (n' β * N β - n β * N' β) / N β ^ 2
  set Φ' : ℝ → E := fun β => q' β • Q β φ₀ + q β • Q' β φ₀
  set c_r' : ℝ → ℝ := fun β =>
    (N' β * (n β * α β) - N β * (n' β * α β + n β * α' β)) / (n β * α β) ^ 2
  set ℓ' : ℝ → E →L[ℝ] ℝ := fun β =>
    c_r' β • (ψ.comp (Q β)) + c_r β • (ψ.comp (Q' β))
  refine ⟨Φ, Φ', ℓ, ℓ', fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hN_ev, hn_ev, hα_ev, hQ_idem, hrank] with β hNβ hnβ hαβ hidem hrk
    refine ⟨div_pos hnβ hNβ, ?_, ?_⟩
    · simp only [ℓ, Φ, c_r, α, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, smul_eq_mul, hidem]
      have hψ_ne : ψ (Q β φ₀) ≠ 0 := hαβ.ne'
      field_simp [hNβ.ne', hnβ.ne', hψ_ne]
    · intro x
      rw [hrk x]
      simp only [ℓ, Φ, c_r, α, smul_apply, ContinuousLinearMap.comp_apply,
        smul_smul, smul_eq_mul]
      congr 1
      field_simp [hNβ.ne', hnβ.ne', hαβ.ne']
  · filter_upwards [hQ_d, hN_d, hn_d, hα_d, hN_ev, hn_ev, hα_ev] with β hQβ hNβ hnβ hαβ hNp hnp hαp
    have hqβ : HasDerivAt q (q' β) β := hnβ.fun_div hNβ hNp.ne'
    have hQφ : HasDerivAt (fun t => Q t φ₀) (Q' β φ₀) β := by
      simpa using hQβ.clm_apply (hasDerivAt_const β φ₀)
    have hΦβ : HasDerivAt Φ (Φ' β) β := (hqβ.fun_smul hQφ).congr_deriv (add_comm _ _)
    have hna : HasDerivAt (fun t => n t * α t) (n' β * α β + n β * α' β) β := hnβ.fun_mul hαβ
    have hcrβ : HasDerivAt c_r (c_r' β) β := hNβ.fun_div hna (mul_pos hnp hαp).ne'
    have hψQ : HasDerivAt (fun t => ψ.comp (Q t)) (ψ.comp (Q' β)) β :=
      (ContinuousLinearMap.compL ℝ E E ℝ ψ).hasFDerivAt.comp_hasDerivAt β hQβ
    have hℓβ : HasDerivAt ℓ (ℓ' β) β := (hcrβ.fun_smul hψQ).congr_deriv (add_comm _ _)
    exact ⟨hΦβ, hℓβ⟩
  · have hq_c : ContinuousAt q β₀ := hn_c.div hN_c hN_pos.ne'
    have hq'_c : ContinuousAt q' β₀ :=
      ((hn'_c.mul hN_c).sub (hn_c.mul hN'_c)).div (hN_c.pow 2) (pow_pos hN_pos 2).ne'
    have hQφ_c : ContinuousAt (fun t => Q t φ₀) β₀ :=
      (ContinuousLinearMap.apply ℝ E φ₀).continuous.continuousAt.comp hQ_c
    have hQ'φ_c : ContinuousAt (fun t => Q' t φ₀) β₀ :=
      (ContinuousLinearMap.apply ℝ E φ₀).continuous.continuousAt.comp hQ'_c
    exact (hq'_c.smul hQφ_c).add (hq_c.smul hQ'φ_c)
  · have hna_c : ContinuousAt (fun t => n t * α t) β₀ := hn_c.mul hα_c
    have hna0 : n β₀ * α β₀ ≠ 0 := (mul_pos hn_pos hα0).ne'
    have hcr_c : ContinuousAt c_r β₀ := hN_c.div hna_c hna0
    have hcr'_c : ContinuousAt c_r' β₀ :=
      ((hN'_c.mul hna_c).sub (hN_c.mul ((hn'_c.mul hα_c).add (hn_c.mul hα'_c)))).div
        (hna_c.pow 2) (pow_ne_zero 2 hna0)
    have hψQ_c : ContinuousAt (fun t => ψ.comp (Q t)) β₀ :=
      (ContinuousLinearMap.compL ℝ E E ℝ ψ).continuous.continuousAt.comp hQ_c
    have hψQ'_c : ContinuousAt (fun t => ψ.comp (Q' t)) β₀ :=
      (ContinuousLinearMap.compL ℝ E E ℝ ψ).continuous.continuousAt.comp hQ'_c
    exact (hcr'_c.smul hψQ_c).add (hcr_c.smul hψQ'_c)

end OuterRowsC1

/-! ## Section 2: Lemma `outerrowsv4:static` -/

section OuterRowsStatic

/-- Helper: Cauchy own-pole reduced inverse bound (`FrozenEvolution.reduced_max`):
if `Res(z)` has norm `≤ M` on the circle `|z - λ| = r`, and `H(z) = Res(z) - (z - λ)⁻¹ • Π`
extends holomorphically on the open disc and continuously to its closure with `H(λ) = -𝓡`,
then `‖𝓡‖ ≤ M + ‖Π‖ / r`. -/
lemma ownpole_bound_of_circle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H Res : ℂ → F} {Pj Rj : F} {lam : ℂ} {r M : ℝ} (hr : 0 < r)
    (hH : DiffContOnCl ℂ H (ball lam r))
    (hdecomp : ∀ ζ ∈ sphere lam r, H ζ = Res ζ - (ζ - lam)⁻¹ • Pj)
    (hM : ∀ ζ ∈ sphere lam r, ‖Res ζ‖ ≤ M) (hval : H lam = -Rj) :
    ‖Rj‖ ≤ M + ‖Pj‖ / r := by
  have h1 := reduced_max hr hH hdecomp hM (mem_closedBall_self hr.le)
  rwa [hval, norm_neg] at h1

private lemma rank_one_div_norm {𝒳 U : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Q : 𝒳 →L[ℂ] 𝒳) (ℓ : 𝒳 →L[ℂ] ℂ) (Φ : 𝒳) (T : U →L[ℂ] 𝒳) (B : ℝ)
    (hr1 : ∀ x, Q x = (ℓ x) • Φ) (hΦ0 : 0 < ‖Φ‖) (hB : ‖Q.comp T‖ ≤ B) :
    ‖ℓ.comp T‖ ≤ B / ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) hB) hΦ0.le) fun u => ?_
  have h1 : ‖Q (T u)‖ ≤ B * ‖u‖ := ((Q.comp T).le_opNorm u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg u))
  rw [hr1 (T u), norm_smul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hΦ0]
  simpa only [ContinuousLinearMap.comp_apply] using h1

/-- **Lemma `outerrowsv4:static`** (*Own-pole inverses and natural burning rows*, paper lines
18324–18439):
At a fixed profile (`a ≥ 1`, `P ≥ 1`, `P_b ≍ P`) for the three outer modes (`j = 1, 2` frame modes
with `‖Φ_j‖ = n_j = a^{-1/4} P_b^{-1/2}`, and `j = f` fast mode with
`‖Φ_f‖ = n_f = a^{1/4} P_b^{-1}`), given:
- Frame circles `|z - λ_j| = δ a` (`j = 1, 2`) where `‖(z - 𝓛)^{-1}‖ ≤ N`, `‖Π_j‖ ≤ N`, and the
  exact burning reconstruction `(z - 𝓛)^{-1} C_r = H_hol,j(z) + B_sing,j(z)` has holomorphic
  direct part `H_hol,j` on the closed disc (so its contour integral vanishes by Cauchy's theorem)
  and singular remainder `‖B_sing,j(z)‖ ≤ N / √P` on the circle;
- Fast circle `|z - λ_f| = ρ_f P²` where `‖(z - 𝓛)^{-1}‖ ≤ C_f / P²`, `‖Π_f‖ ≤ C_f`, and
  `‖C_r‖ ≤ C_rB * P`,

proves ALL displayed assertions of Lemma `outerrowsv4:static`:
1. (`outerrowsv4:ownpole`): `‖𝓡₁‖ + ‖𝓡₂‖ ≤ N'(a)` and `‖𝓡_f‖ ≤ N'(a) / P²`.
2. (`outerrowsv4:burning`): `‖ℓ₁ C_r‖ + ‖ℓ₂ C_r‖ ≤ N'(a)` and `‖ℓ_f C_r‖ ≤ N'(a) * P²`.
3. Ordinary row bounds: `‖ℓ₁‖ + ‖ℓ₂‖ ≤ N'(a) * √P` and `‖ℓ_f‖ ≤ N'(a) * P`. -/
theorem outerrowsv4_static
    {𝒳 X : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a P P_b cP CP δ ρ_f N C_f C_rB : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hcP : 0 < cP) (hCP : 0 < CP)
    (hPb_lo : cP * P ≤ P_b) (hPb_hi : P_b ≤ CP * P)
    (hδ : 0 < δ) (hρf : 0 < ρ_f) (hN : 0 ≤ N) (hCf : 0 ≤ C_f) (hCrB : 0 ≤ C_rB)
    (Cr : X →L[ℂ] 𝒳) (hCr : ‖Cr‖ ≤ C_rB * P)
    -- Frame modes `j : Fin 2` and fast mode `f`
    (lam_fr : Fin 2 → ℂ) (lam_f : ℂ)
    (Res : ℂ → 𝒳 →L[ℂ] 𝒳)
    (Q_fr R_fr : Fin 2 → 𝒳 →L[ℂ] 𝒳) (Q_f R_f : 𝒳 →L[ℂ] 𝒳)
    (H_fr : Fin 2 → ℂ → 𝒳 →L[ℂ] 𝒳) (H_f : ℂ → 𝒳 →L[ℂ] 𝒳)
    -- Holomorphic own-pole subtractions on discs
    (hH_fr : ∀ j : Fin 2, DiffContOnCl ℂ (H_fr j) (ball (lam_fr j) (δ * a)))
    (hH_fr_eq : ∀ j : Fin 2, ∀ ζ ∈ sphere (lam_fr j) (δ * a),
      H_fr j ζ = Res ζ - (ζ - lam_fr j)⁻¹ • Q_fr j)
    (hH_fr_val : ∀ j : Fin 2, H_fr j (lam_fr j) = -R_fr j)
    (hRes_fr : ∀ j : Fin 2, ∀ ζ ∈ sphere (lam_fr j) (δ * a), ‖Res ζ‖ ≤ N)
    (hQ_fr_bd : ∀ j : Fin 2, ‖Q_fr j‖ ≤ N)
    (hH_f : DiffContOnCl ℂ H_f (ball lam_f (ρ_f * P ^ 2)))
    (hH_f_eq : ∀ ζ ∈ sphere lam_f (ρ_f * P ^ 2), H_f ζ = Res ζ - (ζ - lam_f)⁻¹ • Q_f)
    (hH_f_val : H_f lam_f = -R_f)
    (hRes_f : ∀ ζ ∈ sphere lam_f (ρ_f * P ^ 2), ‖Res ζ‖ ≤ C_f / P ^ 2)
    (hQ_f_bd : ‖Q_f‖ ≤ C_f)
    -- Burning reconstruction on frame circles: `Π_j C_r = (2πi)⁻¹ ∮ (H_hol + B_sing)` with `H_hol` holomorphic on closed disc
    (H_hol B_sing : Fin 2 → ℂ → X →L[ℂ] 𝒳)
    (hQCr_int : ∀ j : Fin 2,
      (Q_fr j).comp Cr = (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(lam_fr j, δ * a), (H_hol j ζ + B_sing j ζ))
    (hHhol_diff : ∀ j : Fin 2, DiffContOnCl ℂ (H_hol j) (ball (lam_fr j) (δ * a)))
    (hBsing_int : ∀ j : Fin 2, CircleIntegrable (B_sing j) (lam_fr j) (δ * a))
    (hBsing_bd : ∀ j : Fin 2, ∀ ζ ∈ sphere (lam_fr j) (δ * a), ‖B_sing j ζ‖ ≤ N / √P)
    -- Rank-one natural normalizations `Π_j = Φ_j ℓ_j`, `‖Φ_{1,2}‖ = a^{-1/4} P_b^{-1/2}`, `‖Φ_f‖ = a^{1/4} P_b^{-1}`
    (Φ_fr : Fin 2 → 𝒳) (ℓ_fr : Fin 2 → 𝒳 →L[ℂ] ℂ)
    (Φ_f : 𝒳) (ℓ_f : 𝒳 →L[ℂ] ℂ)
    (hQ_fr_r1 : ∀ j : Fin 2, ∀ x : 𝒳, Q_fr j x = (ℓ_fr j x) • Φ_fr j)
    (hQ_f_r1 : ∀ x : 𝒳, Q_f x = (ℓ_f x) • Φ_f)
    (hΦ_fr_norm : ∀ j : Fin 2, ‖Φ_fr j‖ = a ^ (-(1 : ℝ) / 4) * P_b ^ (-(1 : ℝ) / 2))
    (hΦ_f_norm : ‖Φ_f‖ = a ^ ((1 : ℝ) / 4) * P_b ^ (-(1 : ℝ))) :
    -- 1. (`outerrowsv4:ownpole`)
    ‖R_fr 0‖ + ‖R_fr 1‖ ≤ 2 * (1 + 1 / δ) * N ∧
    ‖R_f‖ ≤ (1 + 1 / ρ_f) * C_f / P ^ 2 ∧
    -- 2. (`outerrowsv4:burning`)
    ‖(ℓ_fr 0).comp Cr‖ + ‖(ℓ_fr 1).comp Cr‖ ≤ 2 * δ * √CP * a ^ ((5 : ℝ) / 4) * N ∧
    ‖ℓ_f.comp Cr‖ ≤ CP * C_f * C_rB * a ^ (-(1 : ℝ) / 4) * P ^ 2 ∧
    -- 3. Ordinary row bounds
    ‖ℓ_fr 0‖ + ‖ℓ_fr 1‖ ≤ 2 * √CP * a ^ ((1 : ℝ) / 4) * N * √P ∧
    ‖ℓ_f‖ ≤ CP * C_f * a ^ (-(1 : ℝ) / 4) * P := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hPb0 : 0 < P_b := lt_of_lt_of_le (mul_pos hcP hP0) hPb_lo
  have hδa0 : 0 < δ * a := mul_pos hδ ha0
  have hρP2 : 0 < ρ_f * P ^ 2 := by positivity
  -- 1. Own-pole bounds (`outerrowsv4:ownpole`)
  have hR_fr : ∀ j : Fin 2, ‖R_fr j‖ ≤ (1 + 1 / δ) * N := fun j => by
    have h1 := ownpole_bound_of_circle hδa0 (hH_fr j) (hH_fr_eq j) (hRes_fr j) (hH_fr_val j)
    have h2 : ‖Q_fr j‖ / (δ * a) ≤ N / δ := by
      calc ‖Q_fr j‖ / (δ * a) ≤ N / (δ * a) := div_le_div_of_nonneg_right (hQ_fr_bd j) hδa0.le
        _ ≤ N / δ := by
            apply div_le_div_of_nonneg_left hN hδ
            exact le_mul_of_one_le_right hδ.le ha
    linarith [show (1 + 1 / δ) * N = N + N / δ by ring]
  have hR_f_bd : ‖R_f‖ ≤ (1 + 1 / ρ_f) * C_f / P ^ 2 := by
    have h1 := ownpole_bound_of_circle hρP2 hH_f hH_f_eq hRes_f hH_f_val
    have h2 : ‖Q_f‖ / (ρ_f * P ^ 2) ≤ C_f / (ρ_f * P ^ 2) :=
      div_le_div_of_nonneg_right hQ_f_bd hρP2.le
    have heq : C_f / P ^ 2 + C_f / (ρ_f * P ^ 2) = (1 + 1 / ρ_f) * C_f / P ^ 2 := by
      field_simp [hρf.ne', (pow_pos hP0 2).ne']
    linarith
  -- 2. Frame burning projection bound via Cauchy's theorem on `H_hol` + `reduced_residue`
  have hQCr_fr : ∀ j : Fin 2, ‖(Q_fr j).comp Cr‖ ≤ δ * a * (N / √P) := fun j => by
    have hHhol_zero : ∮ ζ in C(lam_fr j, δ * a), H_hol j ζ = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hδa0.le countable_empty
        (by rw [← closure_ball (lam_fr j) hδa0.ne']; exact (hHhol_diff j).continuousOn)
        (fun z hz => ((hHhol_diff j).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz.1)))
    have hHhol_int : CircleIntegrable (H_hol j) (lam_fr j) (δ * a) :=
      ((hHhol_diff j).continuousOn.mono
        (by rw [closure_ball (lam_fr j) hδa0.ne']; exact sphere_subset_closedBall)).circleIntegrable hδa0.le
    have hEq_sing : (Q_fr j).comp Cr = (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(lam_fr j, δ * a), B_sing j ζ := by
      rw [hQCr_int j, circleIntegral.integral_add hHhol_int (hBsing_int j), hHhol_zero, zero_add]
    exact reduced_residue hδa0.le hEq_sing (hBsing_bd j)
  -- Natural column norm reciprocals
  have hΦ_fr_pos : ∀ j : Fin 2, 0 < ‖Φ_fr j‖ := fun j => by rw [hΦ_fr_norm j]; positivity
  have hΦ_f_pos : 0 < ‖Φ_f‖ := by rw [hΦ_f_norm]; positivity
  have hinv_fr : ∀ j : Fin 2, (‖Φ_fr j‖)⁻¹ ≤ √CP * a ^ ((1 : ℝ) / 4) * √P := fun j => by
    rw [hΦ_fr_norm j, mul_inv, ← Real.rpow_neg ha0.le, ← Real.rpow_neg hPb0.le]
    have hneg1 : -(-(1 : ℝ) / 4) = 1 / 4 := by norm_num
    have hneg2 : -(-(1 : ℝ) / 2) = 1 / 2 := by norm_num
    rw [hneg1, hneg2, ← Real.sqrt_eq_rpow]
    have hsqPb : √P_b ≤ √CP * √P := by
      rw [← Real.sqrt_mul hCP.le]; exact Real.sqrt_le_sqrt hPb_hi
    calc a ^ ((1 : ℝ) / 4) * √P_b ≤ a ^ ((1 : ℝ) / 4) * (√CP * √P) :=
          mul_le_mul_of_nonneg_left hsqPb (by positivity)
      _ = √CP * a ^ ((1 : ℝ) / 4) * √P := by ring
  have hinv_f : (‖Φ_f‖)⁻¹ ≤ CP * a ^ (-(1 : ℝ) / 4) * P := by
    rw [hΦ_f_norm, mul_inv, ← Real.rpow_neg ha0.le, ← Real.rpow_neg hPb0.le, neg_neg, Real.rpow_one]
    have hneg1 : -((1 : ℝ) / 4) = -(1 : ℝ) / 4 := by ring
    rw [hneg1]
    calc a ^ (-(1 : ℝ) / 4) * P_b ≤ a ^ (-(1 : ℝ) / 4) * (CP * P) :=
          mul_le_mul_of_nonneg_left hPb_hi (by positivity)
      _ = CP * a ^ (-(1 : ℝ) / 4) * P := by ring
  -- Frame burning row bounds
  have hℓCr_fr : ∀ j : Fin 2, ‖(ℓ_fr j).comp Cr‖ ≤ δ * √CP * a ^ ((5 : ℝ) / 4) * N := fun j => by
    have h1 := rank_one_div_norm (Q_fr j) (ℓ_fr j) (Φ_fr j) Cr (δ * a * (N / √P))
      (hQ_fr_r1 j) (hΦ_fr_pos j) (hQCr_fr j)
    have ha54 : a * a ^ ((1 : ℝ) / 4) = a ^ ((5 : ℝ) / 4) := by
      calc a * a ^ ((1 : ℝ) / 4) = a ^ (1 : ℝ) * a ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = a ^ ((1 : ℝ) + (1 : ℝ) / 4) := (Real.rpow_add ha0 _ _).symm
        _ = a ^ ((5 : ℝ) / 4) := by norm_num
    have hsP_ne : √P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
    calc ‖(ℓ_fr j).comp Cr‖ ≤ (δ * a * (N / √P)) * (‖Φ_fr j‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ (δ * a * (N / √P)) * (√CP * a ^ ((1 : ℝ) / 4) * √P) :=
          mul_le_mul_of_nonneg_left (hinv_fr j) (by positivity)
      _ = δ * √CP * (a * a ^ ((1 : ℝ) / 4)) * N * (√P / √P) := by ring
      _ = δ * √CP * a ^ ((5 : ℝ) / 4) * N := by rw [ha54, div_self hsP_ne, mul_one]
  -- Fast burning row bound
  have hℓCr_f : ‖ℓ_f.comp Cr‖ ≤ CP * C_f * C_rB * a ^ (-(1 : ℝ) / 4) * P ^ 2 := by
    have hQCr_f : ‖Q_f.comp Cr‖ ≤ C_f * (C_rB * P) :=
      (ContinuousLinearMap.opNorm_comp_le Q_f Cr).trans
        (mul_le_mul hQ_f_bd hCr (norm_nonneg _) hCf)
    have h1 := rank_one_div_norm Q_f ℓ_f Φ_f Cr (C_f * (C_rB * P)) hQ_f_r1 hΦ_f_pos hQCr_f
    calc ‖ℓ_f.comp Cr‖ ≤ (C_f * (C_rB * P)) * (‖Φ_f‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ (C_f * (C_rB * P)) * (CP * a ^ (-(1 : ℝ) / 4) * P) :=
          mul_le_mul_of_nonneg_left hinv_f (by positivity)
      _ = CP * C_f * C_rB * a ^ (-(1 : ℝ) / 4) * P ^ 2 := by ring
  -- Ordinary row bounds
  have hℓ_fr_ord : ∀ j : Fin 2, ‖ℓ_fr j‖ ≤ √CP * a ^ ((1 : ℝ) / 4) * N * √P := fun j => by
    have h1 := rank_one_div_norm (Q_fr j) (ℓ_fr j) (Φ_fr j) (ContinuousLinearMap.id ℂ 𝒳) N
      (hQ_fr_r1 j) (hΦ_fr_pos j) (by simpa using hQ_fr_bd j)
    simp only [ContinuousLinearMap.comp_id] at h1
    calc ‖ℓ_fr j‖ ≤ N * (‖Φ_fr j‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ N * (√CP * a ^ ((1 : ℝ) / 4) * √P) := mul_le_mul_of_nonneg_left (hinv_fr j) hN
      _ = √CP * a ^ ((1 : ℝ) / 4) * N * √P := by ring
  have hℓ_f_ord : ‖ℓ_f‖ ≤ CP * C_f * a ^ (-(1 : ℝ) / 4) * P := by
    have h1 := rank_one_div_norm Q_f ℓ_f Φ_f (ContinuousLinearMap.id ℂ 𝒳) C_f
      hQ_f_r1 hΦ_f_pos (by simpa using hQ_f_bd)
    simp only [ContinuousLinearMap.comp_id] at h1
    calc ‖ℓ_f‖ ≤ C_f * (‖Φ_f‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ C_f * (CP * a ^ (-(1 : ℝ) / 4) * P) := mul_le_mul_of_nonneg_left hinv_f hCf
      _ = CP * C_f * a ^ (-(1 : ℝ) / 4) * P := by ring
  exact ⟨by linarith [hR_fr 0, hR_fr 1], hR_f_bd,
    by linarith [hℓCr_fr 0, hℓCr_fr 1], hℓCr_f,
    by linarith [hℓ_fr_ord 0, hℓ_fr_ord 1], hℓ_f_ord⟩

end OuterRowsStatic

/-! ## Section 3: Theorem `outerrowsv4:derivative` -/

section OuterRowsDerivative

/-- **Theorem `outerrowsv4:derivative`** (*Complementary physical outer-row derivative*, paper lines
18441–18512):
For the three outer modes (`j = 1, 2` frame modes and `j = f` fast mode) in natural normalization,
combining the free adjoint graph bound (`centralgraphv4:free`), the static bounds of Lemma
`outerrowsv4:static`, the bounded-factor decomposition `𝓛̇ = ȧ D + μ̇ M + C_r 𝓑_loc + 𝓔_far`, and
the differentiated left eigen-equation `ℓ̇_j (I - Π_j) = -ℓ_j 𝓛̇ 𝓡_j` (`OuterModes.outer_row_complement`),
proves ALL assertions of Theorem `outerrowsv4:derivative`:
1. Actual density graph bounds: `‖ℓ₁ D‖ + ‖ℓ₂ D‖ ≤ N'(a) * P` and `‖ℓ_f D‖ ≤ N'(a) * P³`.
2. Differentiated-operator row bounds: `‖ℓ_j 𝓛̇‖ ≤ N'(a) * P` (`j = 1, 2`) and
   `‖ℓ_f 𝓛̇‖ ≤ N'(a) * P³`.
3. (`outerrowsv4:result`): `‖ℓ̇_j (I - Π_j)‖ ≤ N'(a) * P` for ALL THREE `j = 1, 2, f`. -/
theorem outerrowsv4_derivative
    {𝒳 X : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a P μ C_g C_lam K_E N_st C_dot N_B : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hμa : μ ≤ a)
    (hCg : 0 ≤ C_g) (hClam : 0 ≤ C_lam) (hKE : 0 ≤ K_E)
    (hNst : 0 ≤ N_st) (hCdot : 0 ≤ C_dot) (hNB : 0 ≤ N_B)
    -- Eigenvalues `λ_1, λ_2, λ_f` and derivatives `ȧ, μ̇`
    (lam_fr : Fin 2 → ℝ) (lam_f ad μd : ℝ)
    (hlam_fr : ∀ j : Fin 2, |lam_fr j| ≤ C_lam * a)
    (hlam_f : |lam_f| ≤ C_lam * P ^ 2)
    (had : |ad| ≤ C_dot) (hμd : |μd| ≤ C_dot * μ)
    -- Operators `Cr`, `M`, `B_loc`, `E_far`, own-pole inverses `R_fr, R_f`, projections `Π_fr, Π_f`
    (Cr : X →L[ℝ] 𝒳) (M_op E_far : 𝒳 →L[ℝ] 𝒳) (B_loc : 𝒳 →L[ℝ] X)
    (hM_bd : ‖M_op‖ ≤ 1) (hB_bd : ‖B_loc‖ ≤ N_B * P) (hE_bd : ‖E_far‖ ≤ 1)
    (Q_fr R_fr : Fin 2 → 𝒳 →L[ℝ] 𝒳) (Q_f R_f : 𝒳 →L[ℝ] 𝒳)
    (hR_fr : ∀ j : Fin 2, ‖R_fr j‖ ≤ N_st) (hR_f : ‖R_f‖ ≤ N_st / P ^ 2)
    -- Outer rows `ℓ_j`, their bounded dilation compositions `ℓD_j` (`ℓ_j ∘ D`), and derivatives `ℓ̇_j`
    (ℓ_fr ℓD_fr ℓd_fr : Fin 2 → 𝒳 →L[ℝ] ℝ)
    (ℓ_f ℓD_f ℓd_f : 𝒳 →L[ℝ] ℝ)
    -- Static bounds from `outerrowsv4:static`
    (hℓ_fr : ∀ j : Fin 2, ‖ℓ_fr j‖ ≤ N_st * √P)
    (hℓCr_fr : ∀ j : Fin 2, ‖(ℓ_fr j).comp Cr‖ ≤ N_st)
    (hℓ_f : ‖ℓ_f‖ ≤ N_st * P)
    (hℓCr_f : ‖ℓ_f.comp Cr‖ ≤ N_st * P ^ 2)
    -- Free adjoint graph estimate (`centralgraphv4:free` + global multiplier `K_E * P`)
    (hgraph_fr : ∀ j : Fin 2,
      ‖ℓD_fr j‖ ≤ C_g * ‖ℓ_fr j‖ + C_g / a * ((|lam_fr j| + μ) * ‖ℓ_fr j‖ + K_E * P * ‖(ℓ_fr j).comp Cr‖))
    (hgraph_f :
      ‖ℓD_f‖ ≤ C_g * ‖ℓ_f‖ + C_g / a * ((|lam_f| + μ) * ‖ℓ_f‖ + K_E * P * ‖ℓ_f.comp Cr‖))
    -- Differentiated left eigen-equation identity `ℓ̇_j (I - Π_j) = -(ℓ_j 𝓛̇) 𝓡_j` (from `outer_row_complement`)
    (hcomp_fr : ∀ j : Fin 2, ∀ x : 𝒳,
      ℓd_fr j (x - Q_fr j x) =
        -(ad * ℓD_fr j (R_fr j x) + μd * ℓ_fr j (M_op (R_fr j x)) +
          ℓ_fr j (Cr (B_loc (R_fr j x))) + ℓ_fr j (E_far (R_fr j x))))
    (hcomp_f : ∀ x : 𝒳,
      ℓd_f (x - Q_f x) =
        -(ad * ℓD_f (R_f x) + μd * ℓ_f (M_op (R_f x)) +
          ℓ_f (Cr (B_loc (R_f x))) + ℓ_f (E_far (R_f x)))) :
    let G_fr : ℝ := (C_g + C_g * (C_lam + 1) + C_g * K_E) * N_st
    let G_f : ℝ := (C_g + C_g * (C_lam + 1) + C_g * K_E) * N_st
    let L_bd : ℝ := C_dot * G_fr + C_dot * a * N_st + N_st * N_B + N_st
    -- 1. Graph bounds
    ‖ℓD_fr 0‖ + ‖ℓD_fr 1‖ ≤ 2 * G_fr * P ∧
    ‖ℓD_f‖ ≤ G_f * P ^ 3 ∧
    -- 2. (`outerrowsv4:result`) Complementary outer-row derivative bounds for all three modes
    (∀ j : Fin 2, ‖(ℓd_fr j).comp (ContinuousLinearMap.id ℝ 𝒳 - Q_fr j)‖ ≤ L_bd * N_st * P) ∧
    ‖ℓd_f.comp (ContinuousLinearMap.id ℝ 𝒳 - Q_f)‖ ≤ L_bd * N_st * P := by
  intro G_fr G_f L_bd
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hsP_le : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; nlinarith
  have hP_le_P2 : P ≤ P ^ 2 := by nlinarith
  have hP_le_P3 : P ≤ P ^ 3 := by nlinarith [sq_nonneg P]
  have h1_le_P2 : 1 ≤ P ^ 2 := by nlinarith
  -- 1. Frame graph bounds (using `outer_graph_chain` structure with `C_g`, `C_lam`)
  have hD_fr : ∀ j : Fin 2, ‖ℓD_fr j‖ ≤ G_fr * P := fun j => by
    have hℓP : ‖ℓ_fr j‖ ≤ N_st * P :=
      (hℓ_fr j).trans (mul_le_mul_of_nonneg_left hsP_le hNst)
    have h1 : (|lam_fr j| + μ) * ‖ℓ_fr j‖ ≤ (C_lam + 1) * a * (N_st * P) :=
      mul_le_mul (by linarith [hlam_fr j]) hℓP (norm_nonneg _) (by positivity)
    have h2 : K_E * P * ‖(ℓ_fr j).comp Cr‖ ≤ K_E * P * N_st :=
      mul_le_mul_of_nonneg_left (hℓCr_fr j) (by positivity)
    have h3 : C_g / a * ((|lam_fr j| + μ) * ‖ℓ_fr j‖ + K_E * P * ‖(ℓ_fr j).comp Cr‖) ≤
        C_g * (C_lam + 1) * N_st * P + C_g * K_E * N_st * P := by
      have ha1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg hCg ha0.le)
      have heq : C_g / a * ((C_lam + 1) * a * (N_st * P) + K_E * P * N_st) =
          C_g * (C_lam + 1) * N_st * P + C_g * K_E * N_st * P / a := by
        field_simp [ha0.ne']
      have hdiv : C_g * K_E * N_st * P / a ≤ C_g * K_E * N_st * P :=
        div_le_self (by positivity) ha
      linarith
    have h4 : C_g * ‖ℓ_fr j‖ ≤ C_g * N_st * P := by
      have := mul_le_mul_of_nonneg_left hℓP hCg; linarith
    have hG_eq : G_fr * P = C_g * N_st * P + (C_g * (C_lam + 1) * N_st * P + C_g * K_E * N_st * P) := by
      simp only [G_fr]; ring
    linarith [hgraph_fr j]
  -- Fast graph bound `‖ℓ_f D‖ ≤ G_f * P³`
  have hD_f : ‖ℓD_f‖ ≤ G_f * P ^ 3 := by
    have h1 : (|lam_f| + μ) * ‖ℓ_f‖ ≤ (C_lam + 1) * a * P ^ 2 * (N_st * P) := by
      have hlam_sum : |lam_f| + μ ≤ (C_lam + 1) * a * P ^ 2 := by
        have h1a : C_lam * P ^ 2 ≤ C_lam * a * P ^ 2 := by
          have := mul_le_mul_of_nonneg_left ha hClam
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg P)
        have h1b : μ ≤ a * P ^ 2 := hμa.trans (le_mul_of_one_le_right ha0.le h1_le_P2)
        linarith [hlam_f]
      exact mul_le_mul hlam_sum hℓ_f (norm_nonneg _) (by positivity)
    have h2 : K_E * P * ‖ℓ_f.comp Cr‖ ≤ K_E * N_st * P ^ 3 := by
      have := mul_le_mul_of_nonneg_left hℓCr_f (by positivity : 0 ≤ K_E * P)
      linarith [show K_E * P * (N_st * P ^ 2) = K_E * N_st * P ^ 3 by ring]
    have h3 : C_g / a * ((|lam_f| + μ) * ‖ℓ_f‖ + K_E * P * ‖ℓ_f.comp Cr‖) ≤
        C_g * (C_lam + 1) * N_st * P ^ 3 + C_g * K_E * N_st * P ^ 3 := by
      have ha1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg hCg ha0.le)
      have heq : C_g / a * ((C_lam + 1) * a * P ^ 2 * (N_st * P) + K_E * N_st * P ^ 3) =
          C_g * (C_lam + 1) * N_st * P ^ 3 + C_g * K_E * N_st * P ^ 3 / a := by
        field_simp [ha0.ne']
      have hdiv : C_g * K_E * N_st * P ^ 3 / a ≤ C_g * K_E * N_st * P ^ 3 :=
        div_le_self (by positivity) ha
      linarith
    have h4 : C_g * ‖ℓ_f‖ ≤ C_g * N_st * P ^ 3 := by
      calc C_g * ‖ℓ_f‖ ≤ C_g * (N_st * P) := mul_le_mul_of_nonneg_left hℓ_f hCg
        _ ≤ C_g * (N_st * P ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le_P3 hNst) hCg
        _ = C_g * N_st * P ^ 3 := by ring
    have hG_eq : G_f * P ^ 3 =
        C_g * N_st * P ^ 3 + (C_g * (C_lam + 1) * N_st * P ^ 3 + C_g * K_E * N_st * P ^ 3) := by
      simp only [G_f]; ring
    linarith [hgraph_f]
  -- 2. Complementary derivative bounds for frame modes and fast mode (`outerrowsv4:result`)
  have hcomp_fr_bd : ∀ j : Fin 2, ‖(ℓd_fr j).comp (ContinuousLinearMap.id ℝ 𝒳 - Q_fr j)‖ ≤
      L_bd * N_st * P := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, Real.norm_eq_abs]
    rw [hcomp_fr j x, abs_neg]
    have hRx : ‖R_fr j x‖ ≤ N_st * ‖x‖ :=
      (R_fr j).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hR_fr j) (norm_nonneg x))
    have hℓP : ‖ℓ_fr j‖ ≤ N_st * P := (hℓ_fr j).trans (mul_le_mul_of_nonneg_left hsP_le hNst)
    have ht1 : |ad * ℓD_fr j (R_fr j x)| ≤ C_dot * G_fr * P * (N_st * ‖x‖) := by
      rw [abs_mul, ← Real.norm_eq_abs (ℓD_fr j _)]
      have h1 := ((ℓD_fr j).le_opNorm (R_fr j x)).trans (mul_le_mul (hD_fr j) hRx (norm_nonneg _) (by positivity))
      exact (mul_le_mul had h1 (norm_nonneg _) hCdot).trans (le_of_eq (by ring))
    have ht2 : |μd * ℓ_fr j (M_op (R_fr j x))| ≤ C_dot * a * N_st * P * (N_st * ‖x‖) := by
      rw [abs_mul, ← Real.norm_eq_abs (ℓ_fr j _)]
      have hMR : ‖M_op (R_fr j x)‖ ≤ N_st * ‖x‖ :=
        (M_op.le_opNorm _).trans ((mul_le_mul hM_bd hRx (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      have h1 := ((ℓ_fr j).le_opNorm _).trans (mul_le_mul hℓP hMR (norm_nonneg _) (by positivity))
      have hμd' : |μd| ≤ C_dot * a := hμd.trans (mul_le_mul_of_nonneg_left hμa hCdot)
      exact (mul_le_mul hμd' h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have ht3 : |ℓ_fr j (Cr (B_loc (R_fr j x)))| ≤ N_st * N_B * P * (N_st * ‖x‖) := by
      rw [← Real.norm_eq_abs]
      have hBR : ‖B_loc (R_fr j x)‖ ≤ N_B * P * (N_st * ‖x‖) :=
        (B_loc.le_opNorm _).trans (mul_le_mul hB_bd hRx (norm_nonneg _) (by positivity))
      have h1 : ‖((ℓ_fr j).comp Cr) (B_loc (R_fr j x))‖ ≤ N_st * (N_B * P * (N_st * ‖x‖)) :=
        (((ℓ_fr j).comp Cr).le_opNorm _).trans (mul_le_mul (hℓCr_fr j) hBR (norm_nonneg _) hNst)
      simpa only [ContinuousLinearMap.comp_apply] using h1.trans (le_of_eq (by ring))
    have ht4 : |ℓ_fr j (E_far (R_fr j x))| ≤ N_st * P * (N_st * ‖x‖) := by
      rw [← Real.norm_eq_abs]
      have hER : ‖E_far (R_fr j x)‖ ≤ N_st * ‖x‖ :=
        (E_far.le_opNorm _).trans ((mul_le_mul hE_bd hRx (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      exact ((ℓ_fr j).le_opNorm _).trans (mul_le_mul hℓP hER (norm_nonneg _) (by positivity))
    have htri : |ad * ℓD_fr j (R_fr j x) + μd * ℓ_fr j (M_op (R_fr j x)) +
        ℓ_fr j (Cr (B_loc (R_fr j x))) + ℓ_fr j (E_far (R_fr j x))| ≤
        |ad * ℓD_fr j (R_fr j x)| + |μd * ℓ_fr j (M_op (R_fr j x))| +
        |ℓ_fr j (Cr (B_loc (R_fr j x)))| + |ℓ_fr j (E_far (R_fr j x))| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have hrhs : L_bd * N_st * P * ‖x‖ =
        C_dot * G_fr * P * (N_st * ‖x‖) + C_dot * a * N_st * P * (N_st * ‖x‖) +
        N_st * N_B * P * (N_st * ‖x‖) + N_st * P * (N_st * ‖x‖) := by simp only [L_bd]; ring
    linarith
  have hcomp_f_bd : ‖ℓd_f.comp (ContinuousLinearMap.id ℝ 𝒳 - Q_f)‖ ≤ L_bd * N_st * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, Real.norm_eq_abs]
    rw [hcomp_f x, abs_neg]
    have hRx : ‖R_f x‖ ≤ (N_st / P ^ 2) * ‖x‖ :=
      R_f.le_opNorm x |>.trans (mul_le_mul_of_nonneg_right hR_f (norm_nonneg x))
    have hP3_cancel : P ^ 3 * (N_st / P ^ 2) = P * N_st := by
      have hP2 : P ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
      field_simp [hP2]
    have hP1_le : P * (N_st / P ^ 2) ≤ P * N_st := by
      have h1 : N_st / P ^ 2 ≤ N_st := div_le_self hNst h1_le_P2
      exact mul_le_mul_of_nonneg_left h1 hP0.le
    have ht1 : |ad * ℓD_f (R_f x)| ≤ C_dot * G_f * P * N_st * ‖x‖ := by
      rw [abs_mul, ← Real.norm_eq_abs (ℓD_f _)]
      have h1 := (ℓD_f.le_opNorm (R_f x)).trans (mul_le_mul hD_f hRx (norm_nonneg _) (by positivity))
      have h2 := mul_le_mul had h1 (norm_nonneg _) hCdot
      have heq : C_dot * (G_f * P ^ 3 * (N_st / P ^ 2 * ‖x‖)) =
          C_dot * G_f * (P ^ 3 * (N_st / P ^ 2)) * ‖x‖ := by ring
      rw [heq, hP3_cancel] at h2
      linarith
    have ht2 : |μd * ℓ_f (M_op (R_f x))| ≤ C_dot * a * N_st * P * N_st * ‖x‖ := by
      rw [abs_mul, ← Real.norm_eq_abs (ℓ_f _)]
      have hMR : ‖M_op (R_f x)‖ ≤ (N_st / P ^ 2) * ‖x‖ :=
        (M_op.le_opNorm _).trans ((mul_le_mul hM_bd hRx (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      have h1 := (ℓ_f.le_opNorm _).trans (mul_le_mul hℓ_f hMR (norm_nonneg _) (by positivity))
      have hμd' : |μd| ≤ C_dot * a := hμd.trans (mul_le_mul_of_nonneg_left hμa hCdot)
      have h2 := mul_le_mul hμd' h1 (norm_nonneg _) (by positivity)
      calc |μd| * ‖ℓ_f (M_op (R_f x))‖
          ≤ C_dot * a * N_st * (P * (N_st / P ^ 2)) * ‖x‖ := by linarith
        _ ≤ C_dot * a * N_st * (P * N_st) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1_le (by positivity)) (norm_nonneg x)
        _ = C_dot * a * N_st * P * N_st * ‖x‖ := by ring
    have ht3 : |ℓ_f (Cr (B_loc (R_f x)))| ≤ N_st * N_B * P * N_st * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      have hBR : ‖B_loc (R_f x)‖ ≤ N_B * P * ((N_st / P ^ 2) * ‖x‖) :=
        (B_loc.le_opNorm _).trans (mul_le_mul hB_bd hRx (norm_nonneg _) (by positivity))
      have h1 : ‖(ℓ_f.comp Cr) (B_loc (R_f x))‖ ≤ (N_st * P ^ 2) * (N_B * P * ((N_st / P ^ 2) * ‖x‖)) :=
        ((ℓ_f.comp Cr).le_opNorm _).trans (mul_le_mul hℓCr_f hBR (norm_nonneg _) (by positivity))
      have heq : (N_st * P ^ 2) * (N_B * P * (N_st / P ^ 2 * ‖x‖)) =
          N_st * N_B * (P ^ 3 * (N_st / P ^ 2)) * ‖x‖ := by ring
      rw [heq, hP3_cancel] at h1
      simpa only [ContinuousLinearMap.comp_apply] using h1.trans (le_of_eq (by ring))
    have ht4 : |ℓ_f (E_far (R_f x))| ≤ N_st * P * N_st * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      have hER : ‖E_far (R_f x)‖ ≤ (N_st / P ^ 2) * ‖x‖ :=
        (E_far.le_opNorm _).trans ((mul_le_mul hE_bd hRx (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      have h1 := (ℓ_f.le_opNorm _).trans (mul_le_mul hℓ_f hER (norm_nonneg _) (by positivity))
      calc ‖ℓ_f (E_far (R_f x))‖ ≤ N_st * (P * (N_st / P ^ 2)) * ‖x‖ := by linarith
        _ ≤ N_st * (P * N_st) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1_le hNst) (norm_nonneg x)
        _ = N_st * P * N_st * ‖x‖ := by ring
    have htri : |ad * ℓD_f (R_f x) + μd * ℓ_f (M_op (R_f x)) +
        ℓ_f (Cr (B_loc (R_f x))) + ℓ_f (E_far (R_f x))| ≤
        |ad * ℓD_f (R_f x)| + |μd * ℓ_f (M_op (R_f x))| +
        |ℓ_f (Cr (B_loc (R_f x)))| + |ℓ_f (E_far (R_f x))| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have hrhs : L_bd * N_st * P * ‖x‖ =
        C_dot * G_f * P * N_st * ‖x‖ + C_dot * a * N_st * P * N_st * ‖x‖ +
        N_st * N_B * P * N_st * ‖x‖ + N_st * P * N_st * ‖x‖ := by simp only [L_bd, G_fr, G_f]; ring
    linarith
  exact ⟨by linarith [hD_fr 0, hD_fr 1], hD_f, hcomp_fr_bd, hcomp_f_bd⟩

end OuterRowsDerivative

/-! ## Section 4: Lemma `outerdiagv4:inverse` -/

section OuterDiagInverse

/-- **Lemma `outerdiagv4:inverse`** (*Own-pole source and right dilation bounds*, paper lines
18531–18611):
For the own-pole reduced inverses `𝓡_j = (𝓛 - λ_j)^{-1} (I - Π_j)` (`j = 1, 2, f`):
1. On the frame circles `|z - λ_j| = δ a`, `‖(z - 𝓛)^{-1} C_r‖ ≤ N` and `‖Π_j C_r‖ ≤ N / √P`
   yield via `ownpole_bound_of_circle` (`reduced_max`) the source bound `‖𝓡_j C_r‖ ≤ (1 + 1/δ) N`
   (`outerdiagv4:frameinverse`, part 1).
2. For the fast mode, `‖𝓡_f‖ ≤ N_f / P²` and `‖C_r‖ ≤ C_rB P` yield `‖𝓡_f C_r‖ ≤ N_f C_rB / P`
   (`outerdiagv4:fastinverse`, part 1).
3. Using the free adjoint graph bound (`centralgraphv4:free`) on `𝓡_j^*` + `OuterModes.outer_inverse_chain`
   (frame modes) + fast-mode chain (`|λ_f| ≤ C_lam P²`, `‖𝓡_f‖ ≤ N_f / P²`, `‖I - Π_f‖ ≤ 1 + C_f`,
   `‖𝓡_f C_r‖ ≤ N_f C_rB / P`) + `Wave2_K1.bounded_extension_of_adjoint_graph` on a dense core
   `D_core ⊆ 𝒳`, proves the existence of the bounded extensions `R_D_j : 𝒳 →L[ℂ] 𝒳` of `𝓡_j D`
   on all of `𝒳` satisfying:
   - (`outerdiagv4:frameinverse`): `‖R_D_j‖ ≤ N'(a) * P` (`j = 1, 2`),
   - (`outerdiagv4:fastinverse`): `‖R_D_f‖ ≤ N'(a)`. -/
theorem outerdiagv4_inverse
    {𝒳 X : Type*}
    [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a P μ δ N N_f C_f C_rB C_g C_lam K_E : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hμa : μ ≤ a)
    (hδ : 0 < δ) (hN : 1 ≤ N) (hNf : 0 ≤ N_f) (hCf : 0 ≤ C_f) (hCrB : 0 ≤ C_rB)
    (hCg : 0 ≤ C_g) (hClam : 0 ≤ C_lam) (hKE : 0 ≤ K_E)
    (Cr : X →L[ℂ] 𝒳) (hCr : ‖Cr‖ ≤ C_rB * P)
    (lam_fr : Fin 2 → ℂ) (lam_f : ℂ)
    (hlam_fr : ∀ j : Fin 2, ‖lam_fr j‖ ≤ C_lam * a)
    (hlam_f : ‖lam_f‖ ≤ C_lam * P ^ 2)
    (Res : ℂ → 𝒳 →L[ℂ] 𝒳)
    (Q_fr R_fr : Fin 2 → 𝒳 →L[ℂ] 𝒳) (Q_f R_f : 𝒳 →L[ℂ] 𝒳)
    (hR_fr_bd : ∀ j : Fin 2, ‖R_fr j‖ ≤ N) (hQ_fr_bd : ∀ j : Fin 2, ‖Q_fr j‖ ≤ N)
    (hR_f_bd : ‖R_f‖ ≤ N_f / P ^ 2) (hQ_f_bd : ‖Q_f‖ ≤ C_f)
    -- Frame-circle burning holomorphic subtraction
    (H_Cr : Fin 2 → ℂ → X →L[ℂ] 𝒳)
    (hHCr_diff : ∀ j : Fin 2, DiffContOnCl ℂ (H_Cr j) (ball (lam_fr j) (δ * a)))
    (hHCr_eq : ∀ j : Fin 2, ∀ ζ ∈ sphere (lam_fr j) (δ * a),
      H_Cr j ζ = (Res ζ).comp Cr - (ζ - lam_fr j)⁻¹ • ((Q_fr j).comp Cr))
    (hHCr_val : ∀ j : Fin 2, H_Cr j (lam_fr j) = -((R_fr j).comp Cr))
    (hResCr_fr : ∀ j : Fin 2, ∀ ζ ∈ sphere (lam_fr j) (δ * a), ‖(Res ζ).comp Cr‖ ≤ N)
    (hQCr_fr : ∀ j : Fin 2, ‖(Q_fr j).comp Cr‖ ≤ N / √P)
    -- Core `D_core` with dilation `D_op` and adjoint graph bounds for `𝓡_j^*`
    (D_core : Submodule ℂ 𝒳)
    (D_op : D_core →ₗ[ℂ] 𝒳)
    (DR_fr_adj : Fin 2 → 𝒳 →L[ℂ] 𝒳) (DR_f_adj : 𝒳 →L[ℂ] 𝒳)
    (hadj_fr : ∀ j : Fin 2, ∀ (u : D_core) (h : 𝒳),
      inner ℂ (R_fr j (D_op u)) h = inner ℂ (u : 𝒳) (DR_fr_adj j h))
    (hadj_f : ∀ (u : D_core) (h : 𝒳),
      inner ℂ (R_f (D_op u)) h = inner ℂ (u : 𝒳) (DR_f_adj h))
    -- Free adjoint graph bounds (`centralgraphv4:free`)
    (hgraph_fr : ∀ j : Fin 2,
      ‖DR_fr_adj j‖ ≤ C_g * ‖R_fr j‖ +
        C_g / a * ((‖lam_fr j‖ + μ) * ‖R_fr j‖ + ‖ContinuousLinearMap.id ℂ 𝒳 - Q_fr j‖ +
          K_E * P * ‖(R_fr j).comp Cr‖))
    (hgraph_f :
      ‖DR_f_adj‖ ≤ C_g * ‖R_f‖ +
        C_g / a * ((‖lam_f‖ + μ) * ‖R_f‖ + ‖ContinuousLinearMap.id ℂ 𝒳 - Q_f‖ +
          K_E * P * ‖R_f.comp Cr‖)) :
    let M_fr_Cr : ℝ := (1 + 1 / δ) * N
    let M_fr_D : ℝ := (C_g + C_g * (C_lam + 2) + C_g * (1 + N)) * N + C_g * K_E * M_fr_Cr
    let M_f_D : ℝ := C_g * N_f + C_g * (C_lam + 1) * N_f + C_g * (1 + C_f) + C_g * K_E * N_f * C_rB
    -- 1. Source bounds (`outerdiagv4:frameinverse`, `outerdiagv4:fastinverse`)
    (∀ j : Fin 2, ‖(R_fr j).comp Cr‖ ≤ M_fr_Cr) ∧
    ‖R_f.comp Cr‖ ≤ N_f * C_rB / P ∧
    -- 2. Bounded extensions of `𝓡_j D` on all of `𝒳`
    (∀ j : Fin 2, ∃ RD : 𝒳 →L[ℂ] 𝒳, (∀ u : D_core, RD u = R_fr j (D_op u)) ∧ ‖RD‖ ≤ M_fr_D * P) ∧
    (∃ RD_f : 𝒳 →L[ℂ] 𝒳, (∀ u : D_core, RD_f u = R_f (D_op u)) ∧ ‖RD_f‖ ≤ M_f_D) := by
  intro M_fr_Cr M_fr_D M_f_D
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hδa0 : 0 < δ * a := mul_pos hδ ha0
  have h1_le_P2 : 1 ≤ P ^ 2 := by nlinarith
  have hsP1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP
  -- 1. Frame source bounds via `ownpole_bound_of_circle`
  have hRCr_fr : ∀ j : Fin 2, ‖(R_fr j).comp Cr‖ ≤ M_fr_Cr := fun j => by
    have h1 := ownpole_bound_of_circle hδa0 (hHCr_diff j) (hHCr_eq j) (hResCr_fr j) (hHCr_val j)
    have h2 : ‖(Q_fr j).comp Cr‖ / (δ * a) ≤ N / δ := by
      have hnum : ‖(Q_fr j).comp Cr‖ ≤ N := (hQCr_fr j).trans (div_le_self (by linarith) hsP1)
      calc ‖(Q_fr j).comp Cr‖ / (δ * a) ≤ N / (δ * a) := div_le_div_of_nonneg_right hnum hδa0.le
        _ ≤ N / δ := div_le_div_of_nonneg_left (by linarith) hδ (le_mul_of_one_le_right hδ.le ha)
    have heq : M_fr_Cr = N + N / δ := by simp only [M_fr_Cr]; ring
    linarith
  -- Fast source bound
  have hRCr_f : ‖R_f.comp Cr‖ ≤ N_f * C_rB / P := by
    have h1 := (ContinuousLinearMap.opNorm_comp_le R_f Cr).trans
      (mul_le_mul hR_f_bd hCr (norm_nonneg _) (by positivity))
    have heq : N_f / P ^ 2 * (C_rB * P) = N_f * C_rB / P := by
      field_simp [hP0.ne']
    linarith
  -- 2. Adjoint graph bounds + bounded extensions via `Wave2_K1.bounded_extension_of_adjoint_graph`
  have hRD_fr : ∀ j : Fin 2, ∃ RD : 𝒳 →L[ℂ] 𝒳,
      (∀ u : D_core, RD u = R_fr j (D_op u)) ∧ ‖RD‖ ≤ M_fr_D * P := fun j => by
    have hIP : ‖ContinuousLinearMap.id ℂ 𝒳 - Q_fr j‖ ≤ 1 + N :=
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hQ_fr_bd j))
    have h1 : (‖lam_fr j‖ + μ) * ‖R_fr j‖ ≤ (C_lam + 1) * a * N :=
      mul_le_mul (by linarith [hlam_fr j]) (hR_fr_bd j) (norm_nonneg _) (by positivity)
    have h2 : ‖ContinuousLinearMap.id ℂ 𝒳 - Q_fr j‖ ≤ a * ((1 + N) * N) := by
      have h1N : 1 + N ≤ (1 + N) * N := le_mul_of_one_le_right (by linarith) hN
      exact hIP.trans (h1N.trans (le_mul_of_one_le_left (by positivity) ha))
    have h3 : K_E * P * ‖(R_fr j).comp Cr‖ ≤ K_E * P * M_fr_Cr :=
      mul_le_mul_of_nonneg_left (hRCr_fr j) (by positivity)
    have h4 : C_g / a * ((‖lam_fr j‖ + μ) * ‖R_fr j‖ + ‖ContinuousLinearMap.id ℂ 𝒳 - Q_fr j‖ +
        K_E * P * ‖(R_fr j).comp Cr‖) ≤
        C_g * (C_lam + 1) * N + C_g * (1 + N) * N + C_g * K_E * M_fr_Cr * P := by
      have ha1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (div_nonneg hCg ha0.le)
      have heq : C_g / a * ((C_lam + 1) * a * N + a * ((1 + N) * N) + K_E * P * M_fr_Cr) =
          C_g * (C_lam + 1) * N + C_g * (1 + N) * N + C_g * K_E * M_fr_Cr * P / a := by
        field_simp [ha0.ne']
      have hdiv : C_g * K_E * M_fr_Cr * P / a ≤ C_g * K_E * M_fr_Cr * P :=
        div_le_self (by positivity) ha
      linarith
    have hDR_bd : ‖DR_fr_adj j‖ ≤ M_fr_D * P := by
      have h5 : C_g * ‖R_fr j‖ ≤ C_g * N := mul_le_mul_of_nonneg_left (hR_fr_bd j) hCg
      have hM_ge : C_g * N + (C_g * (C_lam + 1) * N + C_g * (1 + N) * N) + C_g * K_E * M_fr_Cr * P ≤
          M_fr_D * P := by
        have hA : C_g * N + (C_g * (C_lam + 1) * N + C_g * (1 + N) * N) ≤
            (C_g + C_g * (C_lam + 2) + C_g * (1 + N)) * N * P := by
          have h1' : C_g * N + (C_g * (C_lam + 1) * N + C_g * (1 + N) * N) ≤
              (C_g + C_g * (C_lam + 2) + C_g * (1 + N)) * N := by
            have : 0 ≤ C_g * N := by positivity
            linarith
          exact h1'.trans (le_mul_of_one_le_right (by positivity) hP)
        have heq : M_fr_D * P =
            (C_g + C_g * (C_lam + 2) + C_g * (1 + N)) * N * P + C_g * K_E * M_fr_Cr * P := by
          simp only [M_fr_D]; ring
        linarith
      linarith [hgraph_fr j]
    obtain ⟨hRD_norm, hRD_eq⟩ :=
      bounded_extension_of_adjoint_graph
        ((R_fr j).toLinearMap.comp D_op) (DR_fr_adj j)
        (fun h u => by rw [← inner_conj_symm, ← hadj_fr j u h, inner_conj_symm]; rfl)
    exact ⟨ContinuousLinearMap.adjoint (DR_fr_adj j), hRD_eq, hRD_norm.le.trans hDR_bd⟩
  have hRD_f : ∃ RD_f : 𝒳 →L[ℂ] 𝒳, (∀ u : D_core, RD_f u = R_f (D_op u)) ∧ ‖RD_f‖ ≤ M_f_D := by
    have hIP : ‖ContinuousLinearMap.id ℂ 𝒳 - Q_f‖ ≤ 1 + C_f :=
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hQ_f_bd)
    have h1 : (‖lam_f‖ + μ) * ‖R_f‖ ≤ (C_lam + 1) * a * N_f := by
      have hlam_sum : ‖lam_f‖ + μ ≤ (C_lam + 1) * a * P ^ 2 := by
        have h1a : C_lam * P ^ 2 ≤ C_lam * a * P ^ 2 := by
          have := mul_le_mul_of_nonneg_left ha hClam
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg P)
        have h1b : μ ≤ a * P ^ 2 := hμa.trans (le_mul_of_one_le_right ha0.le h1_le_P2)
        linarith [hlam_f]
      have h2 := mul_le_mul hlam_sum hR_f_bd (norm_nonneg _) (by positivity)
      have heq : (C_lam + 1) * a * P ^ 2 * (N_f / P ^ 2) = (C_lam + 1) * a * N_f := by
        have hP2 : P ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
        field_simp [hP2]
      linarith
    have h2 : K_E * P * ‖R_f.comp Cr‖ ≤ K_E * N_f * C_rB := by
      have hmul := mul_le_mul_of_nonneg_left hRCr_f (by positivity : 0 ≤ K_E * P)
      have heq : K_E * P * (N_f * C_rB / P) = K_E * N_f * C_rB := by
        field_simp [hP0.ne']
      linarith
    have h3 : C_g / a * ((‖lam_f‖ + μ) * ‖R_f‖ + ‖ContinuousLinearMap.id ℂ 𝒳 - Q_f‖ +
        K_E * P * ‖R_f.comp Cr‖) ≤
        C_g * (C_lam + 1) * N_f + C_g * (1 + C_f) + C_g * K_E * N_f * C_rB := by
      have ha1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 hIP) h2) (div_nonneg hCg ha0.le)
      have heq : C_g / a * ((C_lam + 1) * a * N_f + (1 + C_f) + K_E * N_f * C_rB) =
          C_g * (C_lam + 1) * N_f + C_g * (1 + C_f) / a + C_g * K_E * N_f * C_rB / a := by
        field_simp [ha0.ne']
      have hd1 : C_g * (1 + C_f) / a ≤ C_g * (1 + C_f) := div_le_self (by positivity) ha
      have hd2 : C_g * K_E * N_f * C_rB / a ≤ C_g * K_E * N_f * C_rB := div_le_self (by positivity) ha
      linarith
    have h4 : C_g * ‖R_f‖ ≤ C_g * N_f :=
      mul_le_mul_of_nonneg_left (hR_f_bd.trans (div_le_self hNf h1_le_P2)) hCg
    have hDR_bd : ‖DR_f_adj‖ ≤ M_f_D := by
      have heq : M_f_D = C_g * N_f + (C_g * (C_lam + 1) * N_f + C_g * (1 + C_f) + C_g * K_E * N_f * C_rB) := by
        simp only [M_f_D]; ring
      linarith [hgraph_f]
    obtain ⟨hRD_norm, hRD_eq⟩ :=
      bounded_extension_of_adjoint_graph
        (R_f.toLinearMap.comp D_op) DR_f_adj
        (fun h u => by rw [← inner_conj_symm, ← hadj_f u h, inner_conj_symm]; rfl)
    exact ⟨ContinuousLinearMap.adjoint DR_f_adj, hRD_eq, hRD_norm.le.trans hDR_bd⟩
  exact ⟨hRCr_fr, hRCr_f, hRD_fr, hRD_f⟩

end OuterDiagInverse

/-! ## Section 5: Lemma `outerdiagv4:moments` -/

section OuterDiagMoments

/-- Step 1 of Lemma `outerdiagv4:moments` (`outerdiagv4:compactpreliminary`, paper lines
18631–18647): from the conjugated Sobolev bound `sup_{[0,3]} |√m Φ| ≤ C_s √P n` and
`cP √a e^{a/2} ≤ P`, proves `sup_{[0,3]} |Φ| ≤ C_s cP^{-9/2} P^5 n` (indeed `B = 5`, matching
paper line 18647). -/
lemma outerdiagv4_compact_prelim {a P cP C_s n : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hcP : 0 < cP)
    (hP_lo : cP * √a * Real.exp (a / 2) ≤ P)
    {u : ℝ → ℝ} (hsob : ∀ x ∈ Icc (0 : ℝ) 3, |Real.exp (-(a * x ^ 2 / 4)) * u x| ≤ C_s * √P * n) :
    ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ (C_s * cP ^ (-(9 : ℝ) / 2)) * P ^ 5 * n := by
  intro x hx
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hsqa : 1 ≤ √a := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt ha
  have hexp_P : Real.exp (a / 2) ≤ P / cP := by
    rw [le_div_iff₀ hcP]
    have h1 : cP * 1 * Real.exp (a / 2) ≤ cP * √a * Real.exp (a / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqa hcP.le) (Real.exp_pos _).le
    linarith
  have hm_inv : (Real.exp (-(a * x ^ 2 / 4)))⁻¹ ≤ (P / cP) ^ ((9 : ℝ) / 2) := by
    rw [← Real.exp_neg, neg_neg]
    have hxsq : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
    have h1 : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a / 2 * (9 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_mul] at h1
    exact h1.trans (Real.rpow_le_rpow (Real.exp_pos _).le hexp_P (by norm_num))
  have hsob_chain := sobolev_sup_chain (Real.exp_pos (-(a * x ^ 2 / 4))) (hsob x hx) hm_inv
  have hP5 : (P / cP) ^ ((9 : ℝ) / 2) * √P = cP ^ (-(9 : ℝ) / 2) * P ^ 5 := by
    rw [Real.div_rpow hP0.le hcP.le, Real.sqrt_eq_rpow]
    have h1 : P ^ ((9 : ℝ) / 2) * P ^ ((1 : ℝ) / 2) = P ^ 5 := by
      rw [← Real.rpow_add hP0]; norm_num
    rw [div_eq_mul_inv, ← Real.rpow_neg hcP.le]
    calc P ^ ((9 : ℝ) / 2) * cP ^ (-((9 : ℝ) / 2)) * P ^ ((1 : ℝ) / 2)
        = cP ^ (-(9 : ℝ) / 2) * (P ^ ((9 : ℝ) / 2) * P ^ ((1 : ℝ) / 2)) := by
          rw [show -((9 : ℝ) / 2) = -(9 : ℝ) / 2 by ring]; ring
      _ = cP ^ (-(9 : ℝ) / 2) * P ^ 5 := by rw [h1]
  refine hsob_chain.trans (le_of_eq ?_)
  calc C_s * (P / cP) ^ ((9 : ℝ) / 2) * √P * n
      = C_s * ((P / cP) ^ ((9 : ℝ) / 2) * √P) * n := by ring
    _ = (C_s * cP ^ (-(9 : ℝ) / 2)) * P ^ 5 * n := by rw [hP5]; ring

/-- Step 3 of Lemma `outerdiagv4:moments` (`outerdiagv4:physicaltail`, paper lines 18691–18751):
Using the cooperative supersolution pair `Q₀ = (A (1 + x)^{1/4}, C_v)` and
`Q_G = Q₀ * exp (3 a (x² - x_h²) / 8)` with `CoopComparison.coop_comparison` and the endpoint
sequence `outer_endpoint_sequence`, proves the polynomial physical tail envelope on `[x_h, ∞)`:
`|u x| ≤ A * (1 + x)^{1/4}` and `|v x| ≤ C_v`. -/
theorem outerdiagv4_physical_tail {a ν lam μ xh A Cv : ℝ}
    (ha : 5 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hxh1 : 1 ≤ xh) (hA : 0 < A) (hCv : 0 < Cv)
    (hlam_pos : 0 < lam) (hlam_μ : 0 < lam - μ)
    {u v E f r : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hRU : Ici xh ⊆ U)
    (hu_c : ContinuousOn u (Ici 0)) (hv_c : ContinuousOn v (Ici 0))
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ Ioi xh, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ Ioi xh, DifferentiableAt ℝ (deriv v) x)
    (heq_u : ∀ x ∈ Ioi xh,
      ν * deriv (deriv u) x - a * x * deriv u x - (lam - μ + E x) * u x + (E x * f x) * v x = 0)
    (heq_v : ∀ x ∈ Ioi xh,
      deriv (deriv v) x - a * x * deriv v x - (lam - r x) * v x + (ν⁻¹ * E x) * u x = 0)
    -- Hot-region reaction dominance (`E f C_v ≤ E A p₀ / 2` and `|r| C_v + |ν⁻¹ E| A p₀ ≤ λ C_v / 2`)
    (hE0 : ∀ x ∈ Ioi xh, 0 ≤ E x)
    (hdom_u : ∀ x ∈ Ioi xh, |E x * f x| * Cv ≤ (1 / 2) * E x * (A * (1 + x) ^ ((1 : ℝ) / 4)))
    (hdom_v : ∀ x ∈ Ioi xh,
      r x * Cv + |ν⁻¹ * E x| * (A * (1 + x) ^ ((1 : ℝ) / 4)) ≤ (1 / 2) * lam * Cv)
    (hbd_u : |u xh| ≤ A * (1 + xh) ^ ((1 : ℝ) / 4)) (hbd_v : |v xh| ≤ Cv)
    (hint : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ici 0) volume) :
    ∀ x, xh ≤ x → |u x| ≤ A * (1 + x) ^ ((1 : ℝ) / 4) ∧ |v x| ≤ Cv := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hxh0 : 0 ≤ xh := by linarith
  set p₀ : ℝ → ℝ := fun x => (1 + x) ^ ((1 : ℝ) / 4)
  set B₁ : ℝ → ℝ := fun x => A * p₀ x
  set B₂ : ℝ → ℝ := fun _ => Cv
  set E_g : ℝ → ℝ := fun x => expSq (3 * a / 8) x
  set G₁ : ℝ → ℝ := fun x => B₁ x * E_g x
  set G₂ : ℝ → ℝ := fun x => Cv * E_g x
  -- Smoothness and derivative formulas for `p₀` and `E_g` on `Ioi 0`
  have hp₀_pos : ∀ x, 0 ≤ x → 0 < p₀ x := fun x hx => Real.rpow_pos_of_pos (by linarith) _
  have hp₀_d1 : ∀ x, -1 < x → HasDerivAt p₀ ((1 / 4) * (1 + x) ^ (-(3 : ℝ) / 4)) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h2 := h1.rpow_const (p := (1 : ℝ) / 4) (Or.inl (by linarith : 1 + x ≠ 0))
    refine h2.congr_deriv ?_
    have : (1 : ℝ) / 4 - 1 = -(3 : ℝ) / 4 := by norm_num
    rw [this]; ring
  have hp₀_d2 : ∀ x : ℝ, -1 < x →
      HasDerivAt (fun t : ℝ => (1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))
        (-(3 / 16) * (1 + x) ^ (-(7 : ℝ) / 4)) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := -(3 : ℝ) / 4) (Or.inl (by linarith : 1 + x ≠ 0))).const_mul (1 / 4 : ℝ)
    refine h2.congr_deriv ?_
    have : -(3 : ℝ) / 4 - 1 = -(7 : ℝ) / 4 := by norm_num
    rw [this]; ring
  have hEg_d1 : ∀ x : ℝ, HasDerivAt E_g ((3 * a / 4 * x) * E_g x) x := fun x => by
    unfold E_g expSq
    exact (((hasDerivAt_pow 2 x).const_mul (3 * a / 8)).exp).congr_deriv (by norm_num; ring)
  have hEg_d2 : ∀ x : ℝ, HasDerivAt (fun t => (3 * a / 4 * t) * E_g t)
      (((3 * a / 4) + (3 * a / 4 * x) ^ 2) * E_g x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => 3 * a / 4 * t) (3 * a / 4) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (3 * a / 4)
    refine (h1.fun_mul (hEg_d1 x)).congr_deriv ?_
    ring
  -- Key scalar barrier check for `G₁ = A p₀ E_g` and `G₂ = Cv E_g` on `(xh, ∞)` (`xh ≥ 1`, `a ≥ 5`)
  have hB1_diff : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt B₁ (A * ((1 / 4) * (1 + x) ^ (-(3 : ℝ) / 4))) x ∧
      HasDerivAt (deriv B₁) (A * (-(3 / 16) * (1 + x) ^ (-(7 : ℝ) / 4))) x := fun x hx => by
    have hd1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt B₁ (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) t :=
      fun t ht => (hp₀_d1 t (by linarith [mem_Ioi.mp ht])).const_mul A
    refine ⟨hd1 x hx, ?_⟩
    have hev : deriv B₁ =ᶠ[𝓝 x] fun t => A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using (hd1 t ht).deriv
    exact ((hp₀_d2 x (by linarith [mem_Ioi.mp hx])).const_mul A).congr_of_eventuallyEq hev
  -- Endpoint sequence from `outer_endpoint_sequence`
  obtain ⟨Rn, hRn_top, hRn_lim⟩ := outer_endpoint_sequence ha0 hu_c hv_c hint
  -- Compare on `[xh, Rn n]` with `1 • (B₁, B₂) + ε • (G₁, G₂)` using `coop_comparison`
  intro x hx
  have key : ∀ ε : ℝ, 0 < ε → |u x| ≤ B₁ x + ε * G₁ x ∧ |v x| ≤ B₂ x + ε * G₂ x := by
    intro ε hε
    have hpos_c : 0 < min A Cv := lt_min hA hCv
    obtain ⟨n, hn1, hn2⟩ := ((hRn_top.eventually (eventually_ge_atTop (max (x + 1) xh))).and
      (hRn_lim.eventually (gt_mem_nhds (by positivity : 0 < ε * min A Cv)))).exists
    set T := Rn n
    have hxT : x ≤ T := by linarith only [hn1, le_max_left (x + 1) xh]
    have hxhT : xh ≤ T := hx.trans hxT
    have hEgT : 0 < E_g T := Real.exp_pos _
    have hp₀T : 1 ≤ p₀ T := by
      have : (1 : ℝ) ≤ 1 + T := by linarith only [hxh1, hxhT]
      exact Real.one_le_rpow this (by norm_num)
    have hsmall : |u T| + |v T| < ε * min A Cv * E_g T := (div_lt_iff₀ hEgT).mp hn2
    have hsmall1 : |u T| ≤ B₁ T + ε * G₁ T := by
      have h1 : ε * min A Cv * E_g T ≤ ε * G₁ T := by
        have hm : min A Cv ≤ B₁ T := (min_le_left A Cv).trans (le_mul_of_one_le_right hA.le hp₀T)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hε.le) hEgT.le
        have h3 : ε * B₁ T * E_g T = ε * G₁ T := by simp only [G₁]; ring
        linarith only [h2, h3]
      have hB1T : 0 ≤ B₁ T := mul_nonneg hA.le (hp₀_pos T (by linarith only [hxh0, hxhT])).le
      linarith only [hsmall, h1, hB1T, abs_nonneg (v T)]
    have hsmall2 : |v T| ≤ B₂ T + ε * G₂ T := by
      have h1 : ε * min A Cv * E_g T ≤ ε * G₂ T := by
        have hm : min A Cv ≤ Cv := min_le_right A Cv
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hε.le) hEgT.le
        have h3 : ε * Cv * E_g T = ε * G₂ T := by simp only [G₂]; ring
        linarith only [h2, h3]
      linarith only [hsmall, h1, hCv, abs_nonneg (u T)]
    -- Use `U' = U ∩ Ioi 0` so `B₁, G₁` are differentiable on all of `U'`
    set U' : Set ℝ := U ∩ Ioi 0
    have hU' : IsOpen U' := hU.inter isOpen_Ioi
    have hsub' : Icc xh T ⊆ U' := fun t ht => ⟨hRU ht.1, mem_Ioi.mpr (by linarith only [hxh1, ht.1])⟩
    have hB1_U' : ∀ t ∈ U', DifferentiableAt ℝ B₁ t := fun t ht => (hB1_diff t ht.2).1.differentiableAt
    have hB1'_I : ∀ t ∈ Ioo xh T, DifferentiableAt ℝ (deriv B₁) t :=
      fun t ht => (hB1_diff t (mem_Ioi.mpr (by linarith only [hxh1, ht.1]))).2.differentiableAt
    have hB2_U' : ∀ t ∈ U', DifferentiableAt ℝ B₂ t := fun _ _ => differentiableAt_const _
    have hB2'_I : ∀ t ∈ Ioo xh T, DifferentiableAt ℝ (deriv B₂) t := fun _ _ => by
      have : deriv B₂ = fun _ => 0 := by ext s; simp [B₂]
      rw [this]; exact differentiableAt_const _
    have hG1_d1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G₁
        (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4)) * E_g t + B₁ t * ((3 * a / 4 * t) * E_g t)) t :=
      fun t ht => (hB1_diff t ht).1.fun_mul (hEg_d1 t)
    have hG1_d2 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (deriv G₁)
        (A * (-(3 / 16) * (1 + t) ^ (-(7 : ℝ) / 4)) * E_g t +
          2 * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) * ((3 * a / 4 * t) * E_g t) +
          B₁ t * (((3 * a / 4) + (3 * a / 4 * t) ^ 2) * E_g t)) t := fun t ht => by
      have hev : deriv G₁ =ᶠ[𝓝 t] fun s =>
          A * ((1 / 4) * (1 + s) ^ (-(3 : ℝ) / 4)) * E_g s + B₁ s * ((3 * a / 4 * s) * E_g s) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using (hG1_d1 s hs).deriv
      have hd1 := ((hp₀_d2 t (by linarith only [mem_Ioi.mp ht])).const_mul A).fun_mul (hEg_d1 t)
      have hd2 := (hB1_diff t ht).1.fun_mul (hEg_d2 t)
      refine ((hd1.fun_add hd2).congr_of_eventuallyEq hev).congr_deriv ?_
      ring
    have hG2_d1 : ∀ t : ℝ, HasDerivAt G₂ (Cv * ((3 * a / 4 * t) * E_g t)) t :=
      fun t => (hEg_d1 t).const_mul Cv
    have hG2_d2 : ∀ t : ℝ, HasDerivAt (deriv G₂) (Cv * (((3 * a / 4) + (3 * a / 4 * t) ^ 2) * E_g t)) t :=
      fun t => by
        have hev : deriv G₂ = fun s => Cv * ((3 * a / 4 * s) * E_g s) := by ext s; exact (hG2_d1 s).deriv
        rw [hev]; exact (hEg_d2 t).const_mul Cv
    have hc := coop_comparison (R := xh) (T := T) (C := 1) (ε := ε) (U := U')
      (B₁ := B₁) (B₂ := B₂) (G₁ := G₁) (G₂ := G₂)
      (b₁ := fun t => -(a * t) / ν) (b₂ := fun t => -(a * t))
      (c₁ := fun t => (lam - μ + E t) / ν) (c₂ := fun t => lam - r t)
      (e₁ := fun t => (E t * f t) / ν) (e₂ := fun t => ν⁻¹ * E t)
      (d₁ := fun t => |E t * f t| / ν) (d₂ := fun t => |ν⁻¹ * E t|)
      zero_le_one hε.le hU' hsub'
      (fun t ht => hu1 t ht.1) (fun t ht => hu2 t ht.1)
      (fun t ht => hv1 t ht.1) (fun t ht => hv2 t ht.1)
      hB1_U' hB1'_I hB2_U' hB2'_I
      (fun t ht => (hG1_d1 t ht.2).differentiableAt)
      (fun t ht => (hG1_d2 t (mem_Ioi.mpr (by linarith only [hxh1, ht.1]))).differentiableAt)
      (fun t _ => (hG2_d1 t).differentiableAt) (fun t _ => (hG2_d2 t).differentiableAt)
      (fun t ht => by
        have h := heq_u t ht.1
        have hdiv := congrArg (fun z => z / ν) h
        simp only [zero_div] at hdiv; rw [← hdiv]; field_simp [hν0.ne']; ring)
      (fun t ht => by linarith [heq_v t ht.1])
      (fun t _ => by rw [abs_div, abs_of_pos hν0])
      (fun _ _ => le_rfl)
      (fun t ht => mul_pos hA (hp₀_pos t (by linarith [ht.1])))
      (fun _ _ => hCv)
      -- `𝓜 B₁ < 0` on `(xh, T)`
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hd1 := (hB1_diff t ht0).1.deriv
        have hd2 := (hB1_diff t ht0).2.deriv
        rw [hd1, hd2]
        have h1 : A * (-(3 / 16) * (1 + t) ^ (-(7 : ℝ) / 4)) ≤ 0 := by
          have : 0 ≤ (1 + t) ^ (-(7 : ℝ) / 4) := by positivity
          nlinarith
        have h2 : -(a * t) / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) ≤ 0 := by
          have : 0 ≤ a * t / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) := by positivity
          have e : -(a * t) / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) =
              -(a * t / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4)))) := by ring
          linarith
        have h3 : (|E t * f t| * Cv - (lam - μ + E t) * B₁ t) / ν < 0 := by
          apply div_neg_of_neg_of_pos _ hν0
          have hdu := hdom_u t ht.1
          have hB1p : 0 < B₁ t := mul_pos hA (hp₀_pos t ht0.le)
          have hE_nn : 0 ≤ E t * B₁ t := mul_nonneg (hE0 t ht.1) hB1p.le
          have hlm : 0 < (lam - μ) * B₁ t := mul_pos hlam_μ hB1p
          linarith
        have heq : -((lam - μ + E t) / ν) * B₁ t + |E t * f t| / ν * Cv =
            (|E t * f t| * Cv - (lam - μ + E t) * B₁ t) / ν := by ring
        show A * (-(3 / 16) * (1 + t) ^ (-(7 : ℝ) / 4)) +
            -(a * t) / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) -
            (lam - μ + E t) / ν * B₁ t + |E t * f t| / ν * Cv < 0
        linarith)
      -- `𝓜 B₂ < 0` on `(xh, T)`
      (fun t ht => by
        have h01 : deriv B₂ t = 0 := by simp [B₂]
        have h02 : deriv (deriv B₂) t = 0 := by
          have : deriv B₂ = fun _ => 0 := by ext s; simp [B₂]
          rw [this]; simp
        rw [h01, h02]
        have hdv := hdom_v t ht.1
        have hlamCv : 0 < (1 / 2) * lam * Cv := by positivity
        show 0 + -(a * t) * 0 - (lam - r t) * Cv + |ν⁻¹ * E t| * B₁ t < 0
        linarith)
      -- `𝓜 G₁ ≤ 0` on `(xh, T)`
      (fun t ht => by
        have ht1 : 1 < t := lt_of_le_of_lt hxh1 ht.1
        have ht0 : 0 < t := by linarith
        have hEgt : 0 < E_g t := Real.exp_pos _
        have h1t_pos : 0 < 1 + t := by linarith
        rw [(hG1_d1 t ht0).deriv, (hG1_d2 t ht0).deriv]
        have hreact : (-((lam - μ + E t) / ν) * G₁ t + |E t * f t| / ν * G₂ t) ≤ 0 := by
          have hdu := hdom_u t ht.1
          have hB1p : 0 < B₁ t := mul_pos hA (hp₀_pos t ht0.le)
          have hE_nn : 0 ≤ E t * B₁ t := mul_nonneg (hE0 t ht.1) hB1p.le
          have hnum : |E t * f t| * Cv - (lam - μ + E t) * B₁ t ≤ 0 := by
            nlinarith [mul_pos hlam_μ hB1p]
          have heq : -((lam - μ + E t) / ν) * G₁ t + |E t * f t| / ν * G₂ t =
              (|E t * f t| * Cv - (lam - μ + E t) * B₁ t) / ν * E_g t := by
            simp only [G₁, G₂]; ring
          rw [heq]
          exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hν0.le) hEgt.le
        -- Differential part: `G₁'' - (a t / ν) G₁' ≤ 0` since `p₀'' ≤ 0`, `p₀' = p₀ / (4(1+t))`, and `a ≥ 4`, `t ≥ 1`, `ν ∈ [1/2, 1]`
        have hp_ratio : (1 + t) ^ (-(3 : ℝ) / 4) = p₀ t / (1 + t) := by
          unfold p₀
          rw [eq_div_iff h1t_pos.ne']
          calc (1 + t) ^ (-(3 : ℝ) / 4) * (1 + t)
              = (1 + t) ^ (-(3 : ℝ) / 4) * (1 + t) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (1 + t) ^ (-(3 : ℝ) / 4 + 1) := (Real.rpow_add h1t_pos _ _).symm
            _ = (1 + t) ^ ((1 : ℝ) / 4) := by norm_num
        have hterm1 : A * (-(3 / 16) * (1 + t) ^ (-(7 : ℝ) / 4)) * E_g t ≤ 0 := by
          have : 0 ≤ A * (1 + t) ^ (-(7 : ℝ) / 4) * E_g t := by positivity
          linarith
        have hdiff_le :
            2 * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) * ((3 * a / 4 * t) * E_g t) +
            B₁ t * (((3 * a / 4) + (3 * a / 4 * t) ^ 2) * E_g t) +
            -(a * t) / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4)) * E_g t +
              B₁ t * ((3 * a / 4 * t) * E_g t)) ≤ 0 := by
          have hfactor :
              2 * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4))) * ((3 * a / 4 * t) * E_g t) +
              B₁ t * (((3 * a / 4) + (3 * a / 4 * t) ^ 2) * E_g t) +
              -(a * t) / ν * (A * ((1 / 4) * (1 + t) ^ (-(3 : ℝ) / 4)) * E_g t +
                B₁ t * ((3 * a / 4 * t) * E_g t)) =
              (B₁ t * E_g t / ν) *
                (ν * (3 * a / 4) + (3 * ν / 8 - 1 / 4) * (a * t / (1 + t)) -
                  (3 / 4 - 9 * ν / 16) * a ^ 2 * t ^ 2) := by
            simp only [B₁, hp_ratio]
            field_simp [hν0.ne', h1t_pos.ne']; ring
          rw [hfactor]
          refine mul_nonpos_of_nonneg_of_nonpos (by have := hp₀_pos t ht0.le; positivity) ?_
          have htsq : 1 ≤ t ^ 2 := by nlinarith only [ht1]
          have h1 : (3 / 16) * a ^ 2 * t ^ 2 ≤ (3 / 4 - 9 * ν / 16) * a ^ 2 * t ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hν2]) (sq_nonneg a)) (sq_nonneg t)
          have h2 : ν * (3 * a / 4) ≤ 3 / 4 * a := by
            have := mul_le_mul_of_nonneg_right hν2 (by positivity : (0 : ℝ) ≤ 3 * a / 4)
            linarith only [this]
          have h3 : (3 * ν / 8 - 1 / 4) * (a * t / (1 + t)) ≤ (1 / 8) * a := by
            have hfrac : t / (1 + t) ≤ 1 := (div_le_one h1t_pos).mpr (by linarith only [ht0])
            have hcoeff : 3 * ν / 8 - 1 / 4 ≤ 1 / 8 := by linarith only [hν2]
            have hat : 0 ≤ a * t / (1 + t) := by positivity
            have hat_le : a * t / (1 + t) ≤ a := by
              rw [mul_div_assoc]; exact mul_le_of_le_one_right ha0.le hfrac
            rcases le_total (3 * ν / 8 - 1 / 4) 0 with hn | hp'
            · exact (mul_nonpos_of_nonpos_of_nonneg hn hat).trans (by positivity)
            · exact (mul_le_mul hcoeff hat_le hat (by norm_num))
          have h4 : (7 / 8) * a ≤ (3 / 16) * a ^ 2 * t ^ 2 := by
            have h4a : (7 / 8) * a ≤ (3 / 16) * a ^ 2 := by nlinarith only [ha]
            exact h4a.trans (le_mul_of_one_le_right (by positivity) htsq)
          linarith only [h1, h2, h3, h4]
        linarith only [hterm1, hdiff_le, hreact])
      -- `𝓜 G₂ ≤ 0` on `(xh, T)`
      (fun t ht => by
        have ht1 : 1 < t := lt_of_le_of_lt hxh1 ht.1
        have hEgt : 0 < E_g t := Real.exp_pos _
        rw [(hG2_d1 t).deriv, (hG2_d2 t).deriv]
        have hreact : -(lam - r t) * G₂ t + |ν⁻¹ * E t| * G₁ t ≤ 0 := by
          have hdv := hdom_v t ht.1
          have hnum : r t * Cv + |ν⁻¹ * E t| * B₁ t - lam * Cv ≤ 0 := by
            have hlp := mul_pos hlam_pos hCv
            linarith only [hdv, hlp]
          have heq : -(lam - r t) * G₂ t + |ν⁻¹ * E t| * G₁ t =
              (r t * Cv + |ν⁻¹ * E t| * B₁ t - lam * Cv) * E_g t := by
            simp only [G₁, G₂]; ring
          rw [heq]
          exact mul_nonpos_of_nonpos_of_nonneg hnum hEgt.le
        have hdiff : Cv * ((3 * a / 4 + (3 * a / 4 * t) ^ 2) * E_g t) +
            -(a * t) * (Cv * (3 * a / 4 * t * E_g t)) ≤ 0 := by
          have heq : Cv * ((3 * a / 4 + (3 * a / 4 * t) ^ 2) * E_g t) +
              -(a * t) * (Cv * (3 * a / 4 * t * E_g t)) =
              (Cv * E_g t) * (3 * a / 4 - 3 / 16 * a ^ 2 * t ^ 2) := by ring
          rw [heq]
          refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
          have htsq : 1 ≤ t ^ 2 := by nlinarith only [ht1]
          have h1 : 3 * a / 4 ≤ 3 / 16 * a ^ 2 := by nlinarith only [ha]
          have h2 : 3 / 16 * a ^ 2 ≤ 3 / 16 * a ^ 2 * t ^ 2 := le_mul_of_one_le_right (by positivity) htsq
          linarith only [h1, h2]
        linarith only [hdiff, hreact])
      (by
        have hG1xh : 0 ≤ ε * G₁ xh :=
          mul_nonneg hε.le (mul_nonneg (mul_nonneg hA.le (hp₀_pos xh hxh0).le) (Real.exp_pos _).le)
        simp only [one_mul]; linarith only [hbd_u, hG1xh])
      (by
        have hG2xh : 0 ≤ ε * G₂ xh := mul_nonneg hε.le (mul_nonneg hCv.le (Real.exp_pos _).le)
        simp only [one_mul, B₂]; linarith only [hbd_v, hG2xh])
      (by simpa only [one_mul] using hsmall1)
      (by simpa only [one_mul] using hsmall2)
      x ⟨hx, hxT⟩
    simpa only [one_mul] using hc
  constructor
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hG1x : 0 < G₁ x := mul_pos (mul_pos hA (hp₀_pos x (hxh0.trans hx))) (Real.exp_pos _)
    obtain ⟨h1, -⟩ := key (δ / (2 * G₁ x)) (by positivity)
    have : δ / (2 * G₁ x) * G₁ x = δ / 2 := by field_simp [hG1x.ne']
    linarith
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hG2x : 0 < G₂ x := mul_pos hCv (Real.exp_pos _)
    obtain ⟨-, h2⟩ := key (δ / (2 * G₂ x)) (by positivity)
    have : δ / (2 * G₂ x) * G₂ x = δ / 2 := by field_simp [hG2x.ne']
    linarith

/-- **Lemma `outerdiagv4:moments`** (*Uniform Gaussian moments of the outer columns*, paper lines
18613–18765):
Given an outer column `Φ = (u, v) ∈ X²` of norm `‖Φ‖_{X²} = n` satisfying the polynomial physical
tail envelope (`outerdiagv4:physicaltail`) on `[R_0, ∞)` where `R_0 ≥ 3`, `B ≥ 0`,
`R_0² / 2 ≥ B + 1`, `cP √a e^{a/2} ≤ P`, and `|u x| ≤ N_tail P^B n (1 + x)^{1/4}`,
`|v x| ≤ N_tail P^B n` for `x ≥ R_0`:
for EVERY fixed integer `k : ℕ`, there is an explicit constant `C_k > 0` (independent of `a, P, n, Φ`)
such that
`∫ x in Ioi 0, (1 + x)^{2k} (|u x|² + |v x|²) e^{-a x² / 2} dx ≤ ((1 + R_0)^{2k} + C_k * N_tail² * cP^{-2 B}) * n²`,
so `‖(1 + x)^k Φ‖_{X²} ≤ N_k(a) n` with ZERO positive power of `P` (`outerdiagv4:moment`)! -/
theorem outerdiagv4_moments {cP B R_0 : ℝ}
    (hcP : 0 < cP) (hB : 0 ≤ B) (hR0 : 3 ≤ R_0) (hR0_B : B + 1 ≤ R_0 ^ 2 / 2) (k : ℕ) :
    ∃ C_k > 0, ∀ {a P N_tail n : ℝ},
      1 ≤ a → 1 ≤ P → 0 ≤ N_tail → 0 ≤ n →
      P ≤ (1 / cP) * a * Real.exp (a / 2) →
      ∀ {u v : ℝ → ℝ},
      (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) ≤ n ^ 2) →
      IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) volume →
      AEStronglyMeasurable u (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable v (volume.restrict (Ioi 0)) →
      (∀ x, R_0 ≤ x → |u x| ≤ N_tail * P ^ B * n * (1 + x) ^ ((1 : ℝ) / 4) ∧
        |v x| ≤ N_tail * P ^ B * n) →
      IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * k) * (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)))
        (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) ≤
        ((1 + R_0) ^ (2 * k) + C_k * N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B)) * n ^ 2 := by
  have hR0_pos : 0 < R_0 := by linarith
  -- Gaussian tail constant `∫₀^∞ (1 + x)^{2k + 1} e^{-x² / 4} dx`
  have hgauss_int : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4)))
      (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ =>
        (2 ^ (2 * k + 1) * (1 + (8 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ))) *
          Real.exp (-(x ^ 2 / 8))) (Ioi 0) volume := by
      have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn (s := Ioi 0)
      refine IntegrableOn.congr_fun
        (hg.const_mul (2 ^ (2 * k + 1) * (1 + (8 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ))))
        (fun x _ => by congr 2; ring) measurableSet_Ioi
    refine hdom.mono'
      ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (by positivity)]
    set m : ℕ := 2 * k + 1
    have hpow : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
      rcases le_total x 1 with h1 | h1
      · have : (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        nlinarith [pow_nonneg hx0 m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
      · have h2 : (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        rw [mul_pow] at h2
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    have hxm : x ^ m * Real.exp (-(x ^ 2 / 8)) ≤ 8 ^ m * (m.factorial : ℝ) := by
      rcases le_total x 1 with h1 | h1
      · have h1' : x ^ m ≤ 1 := pow_le_one₀ hx0 h1
        have h2' : Real.exp (-(x ^ 2 / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h3' : (1 : ℝ) ≤ 8 ^ m * (m.factorial : ℝ) := by
          have : (1 : ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
          have : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          nlinarith
        exact ((mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le).trans (by linarith)).trans h3'
      · have hpe := pow_exp_le_factorial hx0 (by norm_num : (0 : ℝ) < 1 / 8) m
        have he2 : Real.exp (-(x ^ 2 / 8)) ≤ Real.exp (-(1 / 8 * x)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hdiv : (m.factorial : ℝ) / (1 / 8 : ℝ) ^ m = 8 ^ m * (m.factorial : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul]; ring
        calc x ^ m * Real.exp (-(x ^ 2 / 8))
            ≤ x ^ m * Real.exp (-(1 / 8 * x)) := mul_le_mul_of_nonneg_left he2 (pow_nonneg hx0 m)
          _ ≤ (m.factorial : ℝ) / (1 / 8 : ℝ) ^ m := hpe
          _ = 8 ^ m * (m.factorial : ℝ) := hdiv
    have hsplit : Real.exp (-(x ^ 2 / 4)) = Real.exp (-(x ^ 2 / 8)) * Real.exp (-(x ^ 2 / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(x ^ 2 / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 + x) ^ m * Real.exp (-(x ^ 2 / 4))
        ≤ 2 ^ m * (1 + x ^ m) * (Real.exp (-(x ^ 2 / 8)) * Real.exp (-(x ^ 2 / 8))) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 ^ m * (Real.exp (-(x ^ 2 / 8)) + x ^ m * Real.exp (-(x ^ 2 / 8))) *
            Real.exp (-(x ^ 2 / 8)) := by ring
      _ ≤ 2 ^ m * (1 + 8 ^ m * (m.factorial : ℝ)) * Real.exp (-(x ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add he1 hxm) (by positivity))
            (Real.exp_pos _).le
  set G_k : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))
  have hGk0 : 0 ≤ G_k := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have : 0 ≤ x := le_of_lt hx; positivity
  set C_k : ℝ := 2 * Real.exp (R_0 ^ 2 / 4) * G_k + 1
  refine ⟨C_k, by positivity, fun {a P N_tail n} ha hP hNtail hn hP_hi {u v} hnorm hint hmeas_u hmeas_v htail => ?_⟩
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  -- Key decay `P^{2B} e^{-a R_0^2 / 2} ≤ cP^{-2B} a^{2B}` using `R_0^2 / 2 ≥ B + 1`
  have hP2B_exp : P ^ (2 * B) * Real.exp (-(a * R_0 ^ 2 / 2)) ≤ cP ^ (-2 * B) * a ^ (2 * B) := by
    have hP2B : P ^ (2 * B) ≤ cP ^ (-2 * B) * a ^ (2 * B) * Real.exp (B * a) := by
      have h1 := Real.rpow_le_rpow hP0.le hP_hi (by linarith : 0 ≤ 2 * B)
      have h2 : ((1 / cP) * a * Real.exp (a / 2)) ^ (2 * B) =
          cP ^ (-2 * B) * a ^ (2 * B) * Real.exp (B * a) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (by positivity) ha0.le, one_div,
          Real.inv_rpow hcP.le, ← Real.rpow_neg hcP.le, ← Real.exp_mul,
          show -(2 * B) = -2 * B by ring, show a / 2 * (2 * B) = B * a by ring]
      linarith
    have hexp_neg : Real.exp (B * a) * Real.exp (-(a * R_0 ^ 2 / 2)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have : a * (B - R_0 ^ 2 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le (by linarith)
      linarith
    calc P ^ (2 * B) * Real.exp (-(a * R_0 ^ 2 / 2))
        ≤ (cP ^ (-2 * B) * a ^ (2 * B) * Real.exp (B * a)) * Real.exp (-(a * R_0 ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hP2B (Real.exp_pos _).le
      _ = cP ^ (-2 * B) * a ^ (2 * B) * (Real.exp (B * a) * Real.exp (-(a * R_0 ^ 2 / 2))) := by ring
      _ ≤ cP ^ (-2 * B) * a ^ (2 * B) * 1 :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = cP ^ (-2 * B) * a ^ (2 * B) := mul_one _
  -- Split `Ioi 0 = Ioc 0 R_0 ∪ Ioi R_0`
  set f_int : ℝ → ℝ := fun x => (1 + x) ^ (2 * k) * (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))
  have hf_meas : AEStronglyMeasurable f_int (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ (2 * k)).aestronglyMeasurable.mul
      ((hmeas_u.pow 2).add (hmeas_v.pow 2))).mul
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x ^ 2 / 2))).aestronglyMeasurable)
  have hunion : Ioi (0 : ℝ) = Ioc 0 R_0 ∪ Ioi R_0 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx; rcases le_or_gt x R_0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hR0_pos.trans hx
  have hdisj : Disjoint (Ioc (0 : ℝ) R_0) (Ioi R_0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt_of_ge hx1.2 hx2
  have hsub_far : Ioi R_0 ⊆ Ioi (0 : ℝ) := fun _ hx => hR0_pos.trans hx
  -- Core `[0, R_0]` integrability and integral bound
  have hcore_pt : ∀ x ∈ Ioc (0 : ℝ) R_0,
      f_int x ≤ (1 + R_0) ^ (2 * k) * ((u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) := by
    intro x hx
    have hpow : (1 + x) ^ (2 * k) ≤ (1 + R_0) ^ (2 * k) :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) (2 * k)
    have h1 := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (by positivity : 0 ≤ u x ^ 2 + v x ^ 2) (Real.exp_pos (-(a * x ^ 2 / 2))).le)
    linarith [show f_int x = (1 + x) ^ (2 * k) * ((u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) by
      simp only [f_int]; ring]
  have hcore_int : IntegrableOn f_int (Ioc 0 R_0) volume := by
    refine ((hint.mono_set Ioc_subset_Ioi_self).const_mul ((1 + R_0) ^ (2 * k))).mono'
      (hf_meas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (by simp only [f_int]; have : 0 < x := hx.1; positivity)]
    exact hcore_pt x hx
  have hcore_bd : ∫ x in Ioc (0 : ℝ) R_0, f_int x ≤ (1 + R_0) ^ (2 * k) * n ^ 2 := by
    have h1 := setIntegral_mono_on hcore_int ((hint.mono_set Ioc_subset_Ioi_self).const_mul _)
      measurableSet_Ioc hcore_pt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc (0 : ℝ) R_0, (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) ≤
        ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) :=
      setIntegral_mono_set hint (ae_of_all _ fun x => mul_nonneg (by positivity) (Real.exp_pos _).le)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Ioc_subset_Ioi_self]; simp))
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hnorm) (by positivity))
  -- Tail `(R_0, ∞)` integrability and integral bound
  set K_tail : ℝ := 2 * Real.exp (R_0 ^ 2 / 4) * N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2
  have hfar_pt : ∀ x ∈ Ioi R_0,
      f_int x ≤ K_tail * ((1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))) := by
    intro x hx
    have hxR : R_0 ≤ x := le_of_lt hx
    have hx0 : 0 ≤ x := by linarith
    have h1x : 1 ≤ 1 + x := by linarith
    obtain ⟨hu_b, hv_b⟩ := htail x hxR
    have hu_sq : u x ^ 2 ≤ N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * (1 + x) := by
      have h1 : u x ^ 2 ≤ (N_tail * P ^ B * n * (1 + x) ^ ((1 : ℝ) / 4)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_b 2
      have hP2 : (P ^ B) ^ 2 = P ^ (2 * B) := by
        rw [show (2 : ℕ) = (2 : ℕ) from rfl, ← Real.rpow_natCast (P ^ B) 2,
          ← Real.rpow_mul hP0.le]; congr 1; push_cast; ring
      have h1x_sq : ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 ≤ 1 + x := by
        rw [← Real.rpow_natCast ((1 + x) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (by linarith)]
        calc (1 + x) ^ ((1 : ℝ) / 4 * (2 : ℕ)) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
          _ = 1 + x := Real.rpow_one _
      calc u x ^ 2 ≤ N_tail ^ 2 * (P ^ B) ^ 2 * n ^ 2 * ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 := by
            linarith [show (N_tail * P ^ B * n * (1 + x) ^ ((1 : ℝ) / 4)) ^ 2 =
              N_tail ^ 2 * (P ^ B) ^ 2 * n ^ 2 * ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 by ring]
        _ = N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 := by rw [hP2]
        _ ≤ N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * (1 + x) :=
            mul_le_mul_of_nonneg_left h1x_sq (by positivity)
    have hv_sq : v x ^ 2 ≤ N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * (1 + x) := by
      have h1 : v x ^ 2 ≤ (N_tail * P ^ B * n) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_b 2
      have hP2 : (P ^ B) ^ 2 = P ^ (2 * B) := by
        rw [← Real.rpow_natCast (P ^ B) 2, ← Real.rpow_mul hP0.le]; congr 1; push_cast; ring
      have h2 : (N_tail * P ^ B * n) ^ 2 = N_tail ^ 2 * P ^ (2 * B) * n ^ 2 := by
        rw [mul_pow, mul_pow, hP2]
      exact (h1.trans_eq h2).trans (le_mul_of_one_le_right (by positivity) h1x)
    have hexp_split : Real.exp (-(a * x ^ 2 / 2)) ≤
        Real.exp (R_0 ^ 2 / 4) * Real.exp (-(a * R_0 ^ 2 / 2)) * Real.exp (-(x ^ 2 / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : R_0 ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith
    have huv : u x ^ 2 + v x ^ 2 ≤ 2 * N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * (1 + x) := by linarith
    calc f_int x
        = (1 + x) ^ (2 * k) * (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) := rfl
      _ ≤ (1 + x) ^ (2 * k) * (2 * N_tail ^ 2 * P ^ (2 * B) * n ^ 2 * (1 + x)) *
            (Real.exp (R_0 ^ 2 / 4) * Real.exp (-(a * R_0 ^ 2 / 2)) * Real.exp (-(x ^ 2 / 4))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left huv (by positivity)) hexp_split
            (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (R_0 ^ 2 / 4) * N_tail ^ 2 * (P ^ (2 * B) * Real.exp (-(a * R_0 ^ 2 / 2))) *
            n ^ 2 * ((1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))) := by
          rw [pow_succ]; ring
      _ ≤ 2 * Real.exp (R_0 ^ 2 / 4) * N_tail ^ 2 * (cP ^ (-2 * B) * a ^ (2 * B)) *
            n ^ 2 * ((1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP2B_exp (by positivity)) (sq_nonneg n))
            (by positivity)
      _ = K_tail * ((1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4))) := by
          simp only [K_tail]; ring
  have hfar_int : IntegrableOn f_int (Ioi R_0) volume := by
    refine ((hgauss_int.mono_set hsub_far).const_mul K_tail).mono'
      (hf_meas.mono_set hsub_far)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (by simp only [f_int]; have : 0 < x := hR0_pos.trans hx; positivity)]
    exact hfar_pt x hx
  have hfar_bd : ∫ x in Ioi R_0, f_int x ≤ C_k * N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2 := by
    have h1 := setIntegral_mono_on hfar_int ((hgauss_int.mono_set hsub_far).const_mul K_tail)
      measurableSet_Ioi hfar_pt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioi R_0, (1 + x) ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 4)) ≤ G_k :=
      setIntegral_mono_set hgauss_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
          mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) _) (Real.exp_pos _).le))
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_far]; simp))
    have h3 : K_tail * G_k ≤ C_k * N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2 := by
      have hK_eq : K_tail * G_k =
          (2 * Real.exp (R_0 ^ 2 / 4) * G_k) * (N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2) := by
        simp only [K_tail]; ring
      have hC_le : 2 * Real.exp (R_0 ^ 2 / 4) * G_k ≤ C_k := by simp only [C_k]; linarith
      calc K_tail * G_k
          = (2 * Real.exp (R_0 ^ 2 / 4) * G_k) * (N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2) := hK_eq
        _ ≤ C_k * (N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = C_k * N_tail ^ 2 * cP ^ (-2 * B) * a ^ (2 * B) * n ^ 2 := by ring
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans h3
  have hfull_int : IntegrableOn f_int (Ioi 0) volume := by
    rw [hunion]; exact hcore_int.union hfar_int
  refine ⟨hfull_int, ?_⟩
  have hsplit_int : ∫ x in Ioi (0 : ℝ), f_int x =
      (∫ x in Ioc (0 : ℝ) R_0, f_int x) + (∫ x in Ioi R_0, f_int x) := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hcore_int hfar_int
  linarith

end OuterDiagMoments

/-! ## Section 6: Theorem `outerdiagv4:theorem` -/

section OuterDiagTheorem

/-- **Theorem `outerdiagv4:theorem`** (*Outer diagonal connections and full column derivatives*,
paper lines 18767–18836):
For the natural physical normalizations `Φ_j = n_j φ_j` (`‖Φ_j‖_{X²} = n_j > 0`, `j = 1, 2, f`),
given:
- the complementary column identity `W_j = Φ̇_j - Π_j Φ̇_j = -𝓡_j 𝓛̇ Φ_j` (`OuterModes.outer_W_identity`),
- the bounded-factor decomposition `𝓛̇ = ȧ D + μ̇ M + C_r 𝓑_loc + 𝓔_far` (`|ȧ| ≤ C_dot`,
  `|μ̇| ≤ C_dot * μ`, `μ ≤ a`, `‖𝓑_loc‖ ≤ N_B P`, `‖𝓔_far‖ ≤ 1`),
- the own-pole bounds of Lemma `outerrowsv4:static` and Lemma `outerdiagv4:inverse`
  (`‖𝓡_{1,2}‖, ‖𝓡_{1,2} C_r‖ ≤ N_inv`, `‖𝓡_{1,2} D‖ ≤ N_inv P`;
  `‖𝓡_f‖ ≤ N_inv / P²`, `‖𝓡_f C_r‖ ≤ N_inv / P`, `‖𝓡_f D‖ ≤ N_inv`),
- the second-moment bound `‖x Φ_j‖_{X²}² ≤ N_mom * n_j²` from Lemma `outerdiagv4:moments` (`k = 1`),
- the scale-derivative bound `|ṅ_j / n_j| ≤ N_scale`, and
- the moving-Gaussian norm derivative identity `⟨Φ_j, Φ̇_j⟩ = n_j ṅ_j + (ȧ / 4) ‖x Φ_j‖²`,

proves ALL THREE displayed assertions of Theorem `outerdiagv4:theorem`:
1. (`outerdiagv4:connections`): `|γ₁| + |γ₂| ≤ N'(a) * P` and `|γ_f| ≤ N'(a)` (`γ_j = ℓ_j Φ̇_j`).
2. (`outerdiagv4:framecolumns`): `‖Φ̇_j‖_{X²} ≤ N'(a) * P * n_j` (`j = 1, 2`).
3. (`outerdiagv4:fastcolumn`): `‖Φ̇_f‖_{X²} ≤ N'(a) * n_f`. -/
theorem outerdiagv4_theorem
    {𝒳 X : Type*}
    [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a P μ C_dot N_B N_inv N_mom N_scale : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hμa : μ ≤ a)
    (hCdot : 0 ≤ C_dot) (hNinv : 0 ≤ N_inv)
    (hNscale : 0 ≤ N_scale)
    (ad μd : ℝ) (had : |ad| ≤ C_dot) (hμd : |μd| ≤ C_dot * μ)
    -- Natural columns, norms, derivatives, complementary parts, diagonal connections, and moments
    (n_fr nd_fr γ_fr M2_fr : Fin 2 → ℝ) (n_f nd_f γ_f M2_f : ℝ)
    (hn_fr : ∀ j : Fin 2, 0 < n_fr j) (hn_f : 0 < n_f)
    (hnd_fr : ∀ j : Fin 2, |nd_fr j / n_fr j| ≤ N_scale) (hnd_f : |nd_f / n_f| ≤ N_scale)
    (hM2_fr : ∀ j : Fin 2, 0 ≤ M2_fr j ∧ M2_fr j ≤ N_mom * n_fr j ^ 2)
    (hM2_f : 0 ≤ M2_f ∧ M2_f ≤ N_mom * n_f ^ 2)
    (Φ_fr Φd_fr W_fr : Fin 2 → 𝒳) (Φ_f Φd_f W_f : 𝒳)
    (hΦ_fr_norm : ∀ j : Fin 2, ‖Φ_fr j‖ = n_fr j) (hΦ_f_norm : ‖Φ_f‖ = n_f)
    (hdec_fr : ∀ j : Fin 2, Φd_fr j = W_fr j + γ_fr j • Φ_fr j)
    (hdec_f : Φd_f = W_f + γ_f • Φ_f)
    -- Moving Gaussian norm differentiation (`OuterModes.outer_gamma`)
    (hinner_fr : ∀ j : Fin 2, inner ℝ (Φ_fr j) (Φd_fr j) = n_fr j * nd_fr j + ad / 4 * M2_fr j)
    (hinner_f : inner ℝ Φ_f Φd_f = n_f * nd_f + ad / 4 * M2_f)
    -- Operators `M_op, E_far, B_loc`, `R_j, R_j C_r, R_j D`
    (M_op E_far : 𝒳 →L[ℝ] 𝒳) (B_loc : 𝒳 →L[ℝ] X)
    (hM_bd : ‖M_op‖ ≤ 1) (hB_bd : ‖B_loc‖ ≤ N_B * P) (hE_bd : ‖E_far‖ ≤ 1)
    (R_fr RD_fr : Fin 2 → 𝒳 →L[ℝ] 𝒳) (RCr_fr : Fin 2 → X →L[ℝ] 𝒳)
    (R_f RD_f : 𝒳 →L[ℝ] 𝒳) (RCr_f : X →L[ℝ] 𝒳)
    (hR_fr : ∀ j : Fin 2, ‖R_fr j‖ ≤ N_inv)
    (hRCr_fr : ∀ j : Fin 2, ‖RCr_fr j‖ ≤ N_inv)
    (hRD_fr : ∀ j : Fin 2, ‖RD_fr j‖ ≤ N_inv * P)
    (hR_f : ‖R_f‖ ≤ N_inv / P ^ 2)
    (hRCr_f : ‖RCr_f‖ ≤ N_inv / P)
    (hRD_f : ‖RD_f‖ ≤ N_inv)
    -- `W_j = -𝓡_j 𝓛̇ Φ_j` (`OuterModes.outer_W_identity`)
    (hW_fr : ∀ j : Fin 2,
      W_fr j = -(ad • RD_fr j (Φ_fr j) + μd • R_fr j (M_op (Φ_fr j)) +
        RCr_fr j (B_loc (Φ_fr j)) + R_fr j (E_far (Φ_fr j))))
    (hW_f :
      W_f = -(ad • RD_f Φ_f + μd • R_f (M_op Φ_f) + RCr_f (B_loc Φ_f) + R_f (E_far Φ_f))) :
    let N_diag : ℝ := max N_scale (C_dot * N_mom / 4)
    let B_fr : ℝ := (C_dot + C_dot * a + N_B + 1) * N_inv
    let B_f : ℝ := (C_dot + C_dot * a + N_B + 1) * N_inv
    -- 1. (`outerdiagv4:connections`)
    |γ_fr 0| + |γ_fr 1| ≤ 2 * (2 * N_diag + B_fr) * P ∧
    |γ_f| ≤ 2 * N_diag + B_f ∧
    -- 2. (`outerdiagv4:framecolumns`)
    (∀ j : Fin 2, ‖Φd_fr j‖ ≤ (2 * N_diag + 2 * B_fr) * P * n_fr j) ∧
    -- 3. (`outerdiagv4:fastcolumn`)
    ‖Φd_f‖ ≤ (2 * N_diag + 2 * B_f) * n_f := by
  intro N_diag B_fr B_f
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have h1_le_P2 : 1 ≤ P ^ 2 := by nlinarith
  have hNdiag0 : 0 ≤ N_diag := le_trans hNscale (le_max_left _ _)
  -- Complementary column norm bounds `‖W_fr j‖ ≤ B_fr * P * n_fr j` and `‖W_f‖ ≤ B_f * n_f`
  have hW_fr_bd : ∀ j : Fin 2, ‖W_fr j‖ ≤ (B_fr * P) * n_fr j := fun j => by
    rw [hW_fr j, norm_neg]
    have ht1 : ‖ad • RD_fr j (Φ_fr j)‖ ≤ C_dot * N_inv * P * n_fr j := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := (RD_fr j).le_opNorm (Φ_fr j)
      rw [hΦ_fr_norm j] at h1
      exact (mul_le_mul had (h1.trans (mul_le_mul_of_nonneg_right (hRD_fr j) (hn_fr j).le))
        (norm_nonneg _) hCdot).trans (le_of_eq (by ring))
    have ht2 : ‖μd • R_fr j (M_op (Φ_fr j))‖ ≤ C_dot * a * N_inv * P * n_fr j := by
      rw [norm_smul, Real.norm_eq_abs]
      have hMΦ : ‖M_op (Φ_fr j)‖ ≤ n_fr j := by
        have := M_op.le_opNorm (Φ_fr j); rw [hΦ_fr_norm j] at this
        exact this.trans ((mul_le_mul_of_nonneg_right hM_bd (hn_fr j).le).trans (by rw [one_mul]))
      have h1 := ((R_fr j).le_opNorm _).trans (mul_le_mul (hR_fr j) hMΦ (norm_nonneg _) hNinv)
      have hμd' : |μd| ≤ C_dot * a := hμd.trans (mul_le_mul_of_nonneg_left hμa hCdot)
      have h2 := mul_le_mul hμd' h1 (norm_nonneg _) (by positivity)
      have hnj0 := hn_fr j
      calc |μd| * ‖R_fr j (M_op (Φ_fr j))‖ ≤ C_dot * a * N_inv * n_fr j := by linarith
        _ ≤ C_dot * a * N_inv * n_fr j * P := le_mul_of_one_le_right (by positivity) hP
        _ = C_dot * a * N_inv * P * n_fr j := by ring
    have ht3 : ‖RCr_fr j (B_loc (Φ_fr j))‖ ≤ N_B * N_inv * P * n_fr j := by
      have hBΦ : ‖B_loc (Φ_fr j)‖ ≤ N_B * P * n_fr j := by
        have := B_loc.le_opNorm (Φ_fr j); rw [hΦ_fr_norm j] at this
        exact this.trans (mul_le_mul_of_nonneg_right hB_bd (hn_fr j).le)
      exact ((RCr_fr j).le_opNorm _).trans
        ((mul_le_mul (hRCr_fr j) hBΦ (norm_nonneg _) hNinv).trans (le_of_eq (by ring)))
    have ht4 : ‖R_fr j (E_far (Φ_fr j))‖ ≤ N_inv * P * n_fr j := by
      have hEΦ : ‖E_far (Φ_fr j)‖ ≤ n_fr j := by
        have := E_far.le_opNorm (Φ_fr j); rw [hΦ_fr_norm j] at this
        exact this.trans ((mul_le_mul_of_nonneg_right hE_bd (hn_fr j).le).trans (by rw [one_mul]))
      have h1 := ((R_fr j).le_opNorm _).trans (mul_le_mul (hR_fr j) hEΦ (norm_nonneg _) hNinv)
      have hnj0 := hn_fr j
      calc ‖R_fr j (E_far (Φ_fr j))‖ ≤ N_inv * n_fr j := h1
        _ ≤ N_inv * n_fr j * P := le_mul_of_one_le_right (by positivity) hP
        _ = N_inv * P * n_fr j := by ring
    have htri : ‖ad • RD_fr j (Φ_fr j) + μd • R_fr j (M_op (Φ_fr j)) +
        RCr_fr j (B_loc (Φ_fr j)) + R_fr j (E_far (Φ_fr j))‖ ≤
        ‖ad • RD_fr j (Φ_fr j)‖ + ‖μd • R_fr j (M_op (Φ_fr j))‖ +
        ‖RCr_fr j (B_loc (Φ_fr j))‖ + ‖R_fr j (E_far (Φ_fr j))‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hrhs : (B_fr * P) * n_fr j =
        C_dot * N_inv * P * n_fr j + C_dot * a * N_inv * P * n_fr j +
        N_B * N_inv * P * n_fr j + N_inv * P * n_fr j := by simp only [B_fr]; ring
    linarith
  have hW_f_bd : ‖W_f‖ ≤ B_f * n_f := by
    rw [hW_f, norm_neg]
    have ht1 : ‖ad • RD_f Φ_f‖ ≤ C_dot * N_inv * n_f := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := RD_f.le_opNorm Φ_f; rw [hΦ_f_norm] at h1
      exact (mul_le_mul had (h1.trans (mul_le_mul_of_nonneg_right hRD_f hn_f.le))
        (norm_nonneg _) hCdot).trans (le_of_eq (by ring))
    have ht2 : ‖μd • R_f (M_op Φ_f)‖ ≤ C_dot * a * N_inv * n_f := by
      rw [norm_smul, Real.norm_eq_abs]
      have hMΦ : ‖M_op Φ_f‖ ≤ n_f := by
        have := M_op.le_opNorm Φ_f; rw [hΦ_f_norm] at this
        exact this.trans ((mul_le_mul_of_nonneg_right hM_bd hn_f.le).trans (by rw [one_mul]))
      have hR_le : ‖R_f‖ ≤ N_inv := hR_f.trans (div_le_self hNinv h1_le_P2)
      have h1 := (R_f.le_opNorm _).trans (mul_le_mul hR_le hMΦ (norm_nonneg _) hNinv)
      have hμd' : |μd| ≤ C_dot * a := hμd.trans (mul_le_mul_of_nonneg_left hμa hCdot)
      exact (mul_le_mul hμd' h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have ht3 : ‖RCr_f (B_loc Φ_f)‖ ≤ N_B * N_inv * n_f := by
      have hBΦ : ‖B_loc Φ_f‖ ≤ N_B * P * n_f := by
        have := B_loc.le_opNorm Φ_f; rw [hΦ_f_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_right hB_bd hn_f.le)
      have h1 := (RCr_f.le_opNorm _).trans (mul_le_mul hRCr_f hBΦ (norm_nonneg _) (by positivity))
      have heq : N_inv / P * (N_B * P * n_f) = N_B * N_inv * n_f := by
        field_simp [hP0.ne']
      linarith
    have ht4 : ‖R_f (E_far Φ_f)‖ ≤ N_inv * n_f := by
      have hEΦ : ‖E_far Φ_f‖ ≤ n_f := by
        have := E_far.le_opNorm Φ_f; rw [hΦ_f_norm] at this
        exact this.trans ((mul_le_mul_of_nonneg_right hE_bd hn_f.le).trans (by rw [one_mul]))
      exact (R_f.le_opNorm _).trans
        (mul_le_mul (hR_f.trans (div_le_self hNinv h1_le_P2)) hEΦ (norm_nonneg _) hNinv)
    have htri : ‖ad • RD_f Φ_f + μd • R_f (M_op Φ_f) + RCr_f (B_loc Φ_f) + R_f (E_far Φ_f)‖ ≤
        ‖ad • RD_f Φ_f‖ + ‖μd • R_f (M_op Φ_f)‖ + ‖RCr_f (B_loc Φ_f)‖ + ‖R_f (E_far Φ_f)‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hrhs : B_f * n_f =
        C_dot * N_inv * n_f + C_dot * a * N_inv * n_f + N_B * N_inv * n_f + N_inv * n_f := by
      simp only [B_f]; ring
    linarith
  -- Apply `OuterModes.outer_gamma` and `OuterModes.outer_column_bound`
  have hfr_res : ∀ j : Fin 2, |γ_fr j| ≤ (2 * N_diag + B_fr) * P ∧
      ‖Φd_fr j‖ ≤ (2 * N_diag + 2 * B_fr) * P * n_fr j := fun j => by
    have hγ := outer_gamma (hn_fr j) (hdec_fr j) (hΦ_fr_norm j) (hinner_fr j)
    have hM_term : |ad / (4 * n_fr j ^ 2) * M2_fr j| ≤ N_diag := by
      rw [abs_mul, abs_div, abs_of_pos (by have := hn_fr j; positivity : 0 < 4 * n_fr j ^ 2),
        abs_of_nonneg (hM2_fr j).1]
      have h1 : |ad| / (4 * n_fr j ^ 2) * M2_fr j ≤ C_dot / (4 * n_fr j ^ 2) * (N_mom * n_fr j ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right had (by have := hn_fr j; positivity))
          (hM2_fr j).2 (hM2_fr j).1 (by positivity)
      have heq : C_dot / (4 * n_fr j ^ 2) * (N_mom * n_fr j ^ 2) = C_dot * N_mom / 4 := by
        have hn0 : n_fr j ≠ 0 := (hn_fr j).ne'
        field_simp [hn0]
      exact (h1.trans (le_of_eq heq)).trans (le_max_right _ _)
    obtain ⟨h1, h2⟩ := outer_column_bound (hn_fr j) (hdec_fr j) (hΦ_fr_norm j) hγ (hW_fr_bd j)
      ((hnd_fr j).trans (le_max_left _ _)) hM_term
    refine ⟨?_, ?_⟩
    · have : 2 * N_diag ≤ 2 * N_diag * P := le_mul_of_one_le_right (by positivity) hP
      linarith
    · have : 2 * N_diag * n_fr j ≤ 2 * N_diag * P * n_fr j :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hP) (hn_fr j).le
      linarith
  have hf_res : |γ_f| ≤ 2 * N_diag + B_f ∧ ‖Φd_f‖ ≤ (2 * N_diag + 2 * B_f) * n_f := by
    have hγ := outer_gamma hn_f hdec_f hΦ_f_norm hinner_f
    have hM_term : |ad / (4 * n_f ^ 2) * M2_f| ≤ N_diag := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * n_f ^ 2), abs_of_nonneg hM2_f.1]
      have h1 : |ad| / (4 * n_f ^ 2) * M2_f ≤ C_dot / (4 * n_f ^ 2) * (N_mom * n_f ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right had (by positivity)) hM2_f.2 hM2_f.1 (by positivity)
      have heq : C_dot / (4 * n_f ^ 2) * (N_mom * n_f ^ 2) = C_dot * N_mom / 4 := by
        have hn0 : n_f ≠ 0 := hn_f.ne'
        field_simp [hn0]
      exact (h1.trans (le_of_eq heq)).trans (le_max_right _ _)
    exact outer_column_bound hn_f hdec_f hΦ_f_norm hγ hW_f_bd
      (hnd_f.trans (le_max_left _ _)) hM_term
  exact ⟨by linarith [(hfr_res 0).1, (hfr_res 1).1], hf_res.1, fun j => (hfr_res j).2, hf_res.2⟩

end OuterDiagTheorem

/-! ## Section 7: Corollary `outerdiagv4:fullrows` -/

section OuterDiagFullRows

/-- **Corollary `outerdiagv4:fullrows`** (*Full physical outer rows and projections*, paper lines
18838–18869):
For the natural physical normalizations `Π_j(t) x = ℓ_j(t)(x) • Φ_j(t)` with `ℓ_j(t)(Φ_j(t)) = 1`
and `‖Φ_j(s)‖ = n_j` (`n_{1,2} = a^{-1/4} P_b^{-1/2}`, `n_f = a^{1/4} P_b^{-1}`), combining
`OuterModes.outer_row_decomp` (`ℓ̇_j = ℓ̇_j (I - Π_j) - γ_j ℓ_j`), `OuterModes.rank_one_proj_deriv`
(`Π̇_j = Φ̇_j ℓ_j + Φ_j ℓ̇_j`), Theorem `outerrowsv4:derivative` (`‖ℓ̇_j (I - Π_j)‖ ≤ N_der * P`),
Lemma `outerrowsv4:static` (`n_j ‖ℓ_j‖ = ‖Π_j‖ ≤ N_Π`), and Theorem `outerdiagv4:theorem`
(`|γ_{1,2}| ≤ N_γ * P`, `|γ_f| ≤ N_γ`, `‖Φ̇_{1,2}‖ ≤ N_Φ * P * n_j`, `‖Φ̇_f‖ ≤ N_Φ * n_f`), proves
BOTH displayed inequalities:
1. For frame modes `j = 1, 2`: `n_j * ‖ℓ̇_j‖ + ‖Π̇_j‖ ≤ N'(a) * P`.
2. For the fast mode `j = f`: `n_f * ‖ℓ̇_f‖ + ‖Π̇_f‖ ≤ N'(a)`. -/
theorem outerdiagv4_fullrows
    {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    {a P P_b cP N_der N_Q N_γ N_Φ s : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hcP : 0 < cP) (hPb_lo : cP * P ≤ P_b)
    (hNder : 0 ≤ N_der) (hNγ : 0 ≤ N_γ) (hNΦ : 0 ≤ N_Φ)
    -- Frame branches (`j : Fin 2`) and fast branch
    (ℓ_fr : Fin 2 → ℝ → 𝒳 →L[ℝ] ℝ) (ℓd_fr : Fin 2 → 𝒳 →L[ℝ] ℝ)
    (Φ_fr : Fin 2 → ℝ → 𝒳) (Φd_fr : Fin 2 → 𝒳)
    (ℓ_f : ℝ → 𝒳 →L[ℝ] ℝ) (ℓd_f : 𝒳 →L[ℝ] ℝ)
    (Φ_f : ℝ → 𝒳) (Φd_f : 𝒳)
    -- Differentiability and biorthogonality `ℓ(t)(Φ(t)) = 1`
    (hℓ_fr_d : ∀ j : Fin 2, HasDerivAt (ℓ_fr j) (ℓd_fr j) s)
    (hΦ_fr_d : ∀ j : Fin 2, HasDerivAt (Φ_fr j) (Φd_fr j) s)
    (hbio_fr : ∀ j : Fin 2, ∀ t, ℓ_fr j t (Φ_fr j t) = 1)
    (hℓ_f_d : HasDerivAt ℓ_f ℓd_f s)
    (hΦ_f_d : HasDerivAt Φ_f Φd_f s)
    (hbio_f : ∀ t, ℓ_f t (Φ_f t) = 1)
    -- Natural column norms `n_j = ‖Φ_j(s)‖`
    (hΦ_fr_norm : ∀ j : Fin 2, ‖Φ_fr j s‖ = a ^ (-(1 : ℝ) / 4) * P_b ^ (-(1 : ℝ) / 2))
    (hΦ_f_norm : ‖Φ_f s‖ = a ^ ((1 : ℝ) / 4) * P_b ^ (-(1 : ℝ)))
    -- Projection norm bounds `n_j ‖ℓ_j(s)‖ ≤ N_Π`
    (hQ_fr_bd : ∀ j : Fin 2, ‖Φ_fr j s‖ * ‖ℓ_fr j s‖ ≤ N_Q)
    (hQ_f_bd : ‖Φ_f s‖ * ‖ℓ_f s‖ ≤ N_Q)
    -- Complementary row derivative bounds from `outerrowsv4:derivative`
    (hcomp_fr : ∀ j : Fin 2, ∀ x : 𝒳,
      |ℓd_fr j (x - (ℓ_fr j s x) • Φ_fr j s)| ≤ N_der * P * ‖x‖)
    (hcomp_f : ∀ x : 𝒳,
      |ℓd_f (x - (ℓ_f s x) • Φ_f s)| ≤ N_der * P * ‖x‖)
    -- Diagonal connection and full column derivative bounds from `outerdiagv4:theorem`
    (hγ_fr : ∀ j : Fin 2, |ℓ_fr j s (Φd_fr j)| ≤ N_γ * P)
    (hΦd_fr : ∀ j : Fin 2, ‖Φd_fr j‖ ≤ N_Φ * P * ‖Φ_fr j s‖)
    (hγ_f : |ℓ_f s Φd_f| ≤ N_γ)
    (hΦd_f : ‖Φd_f‖ ≤ N_Φ * ‖Φ_f s‖) :
    let Qd_fr : Fin 2 → 𝒳 →L[ℝ] 𝒳 :=
      fun j => (ℓ_fr j s).smulRight (Φd_fr j) + (ℓd_fr j).smulRight (Φ_fr j s)
    let Qd_f : 𝒳 →L[ℝ] 𝒳 := (ℓ_f s).smulRight Φd_f + ℓd_f.smulRight (Φ_f s)
    let B_fr : ℝ := 2 * (cP ^ (-(1 : ℝ) / 2) * N_der + N_γ * N_Q) + N_Φ * N_Q
    let B_f : ℝ := 2 * (cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) * N_der + N_γ * N_Q) + N_Φ * N_Q
    -- Projection derivative identities (`Π̇ = Φ̇ ℓ + Φ ℓ̇`)
    (∀ j : Fin 2, ∀ x : 𝒳, HasDerivAt (fun t => (ℓ_fr j t x) • Φ_fr j t) (Qd_fr j x) s) ∧
    (∀ x : 𝒳, HasDerivAt (fun t => (ℓ_f t x) • Φ_f t) (Qd_f x) s) ∧
    -- 1. Frame bounds `n_j ‖ℓ̇_j‖ + ‖Π̇_j‖ ≤ N'(a) * P` (`j = 1, 2`)
    (∀ j : Fin 2, ‖Φ_fr j s‖ * ‖ℓd_fr j‖ + ‖Qd_fr j‖ ≤ B_fr * P) ∧
    -- 2. Fast bound `n_f ‖ℓ̇_f‖ + ‖Π̇_f‖ ≤ N'(a)`
    (‖Φ_f s‖ * ‖ℓd_f‖ + ‖Qd_f‖ ≤ B_f) := by
  intro Qd_fr Qd_f B_fr B_f
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hPb0 : 0 < P_b := lt_of_lt_of_le (mul_pos hcP hP0) hPb_lo
  -- Natural scale upper bounds `n_{1,2} ≤ cP^{-1/2} P^{-1/2} ≤ cP^{-1/2}` and `n_f ≤ cP^{-1} a^{1/4} P^{-1}`
  have hn_fr_le : ∀ j : Fin 2, ‖Φ_fr j s‖ ≤ cP ^ (-(1 : ℝ) / 2) := fun j => by
    rw [hΦ_fr_norm j]
    have ha_le1 : a ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hPb_le : P_b ^ (-(1 : ℝ) / 2) ≤ cP ^ (-(1 : ℝ) / 2) := by
      have h1 : P_b ^ (-(1 : ℝ) / 2) ≤ (cP * P) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hcP hP0) hPb_lo (by norm_num)
      rw [Real.mul_rpow hcP.le hP0.le] at h1
      have hP_le1 : P ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
      exact h1.trans (mul_le_of_le_one_right (by positivity) hP_le1)
    exact (mul_le_mul ha_le1 hPb_le (by positivity) zero_le_one).trans (by rw [one_mul])
  have hn_f_le : ‖Φ_f s‖ ≤ cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) / P := by
    rw [hΦ_f_norm]
    have hPb_le : P_b ^ (-(1 : ℝ)) ≤ cP ^ (-(1 : ℝ)) / P := by
      have h1 : P_b ^ (-(1 : ℝ)) ≤ (cP * P) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hcP hP0) hPb_lo (by norm_num)
      rw [Real.mul_rpow hcP.le hP0.le, Real.rpow_neg_one P, ← div_eq_mul_inv] at h1
      exact h1
    calc a ^ ((1 : ℝ) / 4) * P_b ^ (-(1 : ℝ))
        ≤ a ^ ((1 : ℝ) / 4) * (cP ^ (-(1 : ℝ)) / P) :=
          mul_le_mul_of_nonneg_left hPb_le (by positivity)
      _ = cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) / P := by ring
  -- Helper: row norm bound from `outer_row_decomp` (`n ‖ℓ̇‖ ≤ n ‖ℓ̇(I-Π)‖ + |γ| (n ‖ℓ‖)`)
  have hrow_norm : ∀ (ℓ : ℝ → 𝒳 →L[ℝ] ℝ) (ℓd : 𝒳 →L[ℝ] ℝ) (Φ : ℝ → 𝒳) (Φd : 𝒳) (B_c B_g : ℝ),
      HasDerivAt ℓ ℓd s → HasDerivAt Φ Φd s → (∀ t, ℓ t (Φ t) = 1) →
      (∀ x, |ℓd (x - (ℓ s x) • Φ s)| ≤ B_c * ‖x‖) →
      |ℓ s Φd| ≤ B_g → ‖Φ s‖ * ‖ℓ s‖ ≤ N_Q → 0 ≤ B_c → 0 ≤ B_g →
      ‖Φ s‖ * ‖ℓd‖ ≤ ‖Φ s‖ * B_c + B_g * N_Q := by
    intro ℓ ℓd Φ Φd B_c B_g hℓd hΦd hbio hcomp hγ hQ hBc hBg
    have hℓd_bd : ‖ℓd‖ ≤ B_c + B_g * ‖ℓ s‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [Real.norm_eq_abs, outer_row_decomp hℓd hΦd hbio x]
      calc |ℓd (x - (ℓ s x) • Φ s) - (ℓ s Φd) * (ℓ s x)|
          ≤ |ℓd (x - (ℓ s x) • Φ s)| + |(ℓ s Φd) * (ℓ s x)| := abs_sub _ _
        _ ≤ B_c * ‖x‖ + B_g * ‖ℓ s‖ * ‖x‖ := by
            refine add_le_add (hcomp x) ?_
            rw [abs_mul, ← Real.norm_eq_abs (ℓ s x)]
            exact (mul_le_mul hγ ((ℓ s).le_opNorm x) (norm_nonneg _) hBg).trans (le_of_eq (by ring))
        _ = (B_c + B_g * ‖ℓ s‖) * ‖x‖ := by ring
    calc ‖Φ s‖ * ‖ℓd‖ ≤ ‖Φ s‖ * (B_c + B_g * ‖ℓ s‖) := mul_le_mul_of_nonneg_left hℓd_bd (norm_nonneg _)
      _ = ‖Φ s‖ * B_c + B_g * (‖Φ s‖ * ‖ℓ s‖) := by ring
      _ ≤ ‖Φ s‖ * B_c + B_g * N_Q := add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ hBg)
  -- Helper: projection derivative norm `‖Π̇‖ ≤ ‖Φ̇‖ ‖ℓ‖ + ‖Φ‖ ‖ℓ̇‖`
  have hproj_norm : ∀ (ℓ ℓd : 𝒳 →L[ℝ] ℝ) (Φ Φd : 𝒳),
      ‖ℓ.smulRight Φd + ℓd.smulRight Φ‖ ≤ ‖Φd‖ * ‖ℓ‖ + ‖Φ‖ * ‖ℓd‖ := fun ℓ ℓd Φ Φd => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
    · rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
  refine ⟨fun j x => rank_one_proj_deriv (hℓ_fr_d j) (hΦ_fr_d j) x,
    fun x => rank_one_proj_deriv hℓ_f_d hΦ_f_d x, ?_, ?_⟩
  · intro j
    have hr := hrow_norm (ℓ_fr j) (ℓd_fr j) (Φ_fr j) (Φd_fr j) (N_der * P) (N_γ * P)
      (hℓ_fr_d j) (hΦ_fr_d j) (hbio_fr j) (hcomp_fr j) (hγ_fr j) (hQ_fr_bd j) (by positivity) (by positivity)
    have hr' : ‖Φ_fr j s‖ * ‖ℓd_fr j‖ ≤ (cP ^ (-(1 : ℝ) / 2) * N_der + N_γ * N_Q) * P := by
      have h1 := mul_le_mul_of_nonneg_right (hn_fr_le j) (by positivity : 0 ≤ N_der * P)
      linarith
    have hΦℓ : ‖Φd_fr j‖ * ‖ℓ_fr j s‖ ≤ N_Φ * N_Q * P := by
      calc ‖Φd_fr j‖ * ‖ℓ_fr j s‖
          ≤ (N_Φ * P * ‖Φ_fr j s‖) * ‖ℓ_fr j s‖ :=
            mul_le_mul_of_nonneg_right (hΦd_fr j) (norm_nonneg _)
        _ = N_Φ * P * (‖Φ_fr j s‖ * ‖ℓ_fr j s‖) := by ring
        _ ≤ N_Φ * P * N_Q := mul_le_mul_of_nonneg_left (hQ_fr_bd j) (by positivity)
        _ = N_Φ * N_Q * P := by ring
    have hp := hproj_norm (ℓ_fr j s) (ℓd_fr j) (Φ_fr j s) (Φd_fr j)
    have hrhs : B_fr * P = 2 * ((cP ^ (-(1 : ℝ) / 2) * N_der + N_γ * N_Q) * P) + N_Φ * N_Q * P := by
      simp only [B_fr]; ring
    linarith
  · have hr := hrow_norm ℓ_f ℓd_f Φ_f Φd_f (N_der * P) N_γ
      hℓ_f_d hΦ_f_d hbio_f hcomp_f hγ_f hQ_f_bd (by positivity) hNγ
    have hr' : ‖Φ_f s‖ * ‖ℓd_f‖ ≤ cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) * N_der + N_γ * N_Q := by
      have h1 := mul_le_mul_of_nonneg_right hn_f_le (by positivity : 0 ≤ N_der * P)
      have heq : cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) / P * (N_der * P) =
          cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) * N_der := by
        field_simp [hP0.ne']
      linarith
    have hΦℓ : ‖Φd_f‖ * ‖ℓ_f s‖ ≤ N_Φ * N_Q := by
      calc ‖Φd_f‖ * ‖ℓ_f s‖
          ≤ (N_Φ * ‖Φ_f s‖) * ‖ℓ_f s‖ := mul_le_mul_of_nonneg_right hΦd_f (norm_nonneg _)
        _ = N_Φ * (‖Φ_f s‖ * ‖ℓ_f s‖) := by ring
        _ ≤ N_Φ * N_Q := mul_le_mul_of_nonneg_left hQ_f_bd hNΦ
    have hp := hproj_norm (ℓ_f s) ℓd_f (Φ_f s) Φd_f
    have hrhs : B_f = 2 * (cP ^ (-(1 : ℝ)) * a ^ ((1 : ℝ) / 4) * N_der + N_γ * N_Q) + N_Φ * N_Q := rfl
    linarith

end OuterDiagFullRows

end ThermoBlowup.Wave2
