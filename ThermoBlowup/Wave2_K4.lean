/-
# Track K — Wave 2 File K4: Artificial, Ordinary, and Ambient Frozen Kernels

Formalizes six Track K results from `paper.txt` (lines 17556–17738 and 19075–19480):
1. **Lemma `artificialv4:impulse`** (`artificialv4_impulse`):
   Explicit central impulse `(W_φ, k_φ)` and its `λ`-regularizer `(W_{φ,λ}, k_{φ,λ})` for all
   `q : ℕ`, `ω ∈ (0, 1/2)`, and `λ ≥ -a/2`, including the exact ODE, subtraction identity,
   exponentially weighted moments (`artificialv4:moment`), regularizer integral identities
   (`artificialv4:regW`, `artificialv4:regk`), pointwise bound (`artificialv4:point`), and `t^q`
   integrated regularizer bound.
2. **Corollary `artificialv4:fullkernel`** (`artificialv4_fullkernel`):
   Filter-rate change convolution lemmas (`causal_exp_conv_moments`, `causal_exp_conv_pointwise`)
   and full artificial filtered kernels `(W_{𝒜,ϖ}, k_{𝒜,ϖ}, v_{𝒜,ϖ})` and raw burning pin kernel
   for any `ϖ ≍ P` with `ϖ ≥ 2a`, preserving all prepared, burning, and raw-pin moment and
   pointwise bounds in `Y_0`.
3. **Lemma `ordinarykernelv4:bands`** (`ordinarykernelv4_trace`, `scalar_filter_deriv_bounds`,
   `ordinarykernelv4_bands`):
   - Unconditional Sobolev trace inequality (`ordinarykernelv4:trace`) on the actual `ouDomain ha`
     and `coupledLin` operator using `HighInverse.conjRep_pow_four_le` and real-form identities.
   - All-order scalar filter derivative bounds on `|Re z| ≤ ba`.
   - Coarse low-band (`ordinarykernelv4:low`), high-band (`ordinarykernelv4:high`), and raw-pin
     derivative bounds for all `j : ℕ`.
4. **Theorem `ordinarykernelv4:theorem`** (`ordinarykernelv4_theorem`):
   Ordinary-input frozen kernel `K_ord` and raw pin kernel constructed via `Dyadic.band_inversion`,
   satisfying (`ordinarykernelv4:moments`) for all `q : ℕ` and (`ordinarykernelv4:point`), for both
   the reduced resolvent `R_Q` and the full artificial resolvent `R_𝒜`.
5. **Corollary `ordinarykernelv4:field`** (`ordinarykernelv4_field`):
   Simultaneous realization in the product space `𝒳 × 𝒴` yielding the actual field kernel `K_W`
   satisfying (`ordinarykernelv4:fieldmoment`), (`ordinarykernelv4:fieldprep`), and
   (`ordinarykernelv4:fieldburn`) for both `R_Q` and `R_𝒜`.
6. **Theorem `ambientkernelv4:theorem`** (`ambientkernelv4_theorem`):
   Raw ambient field kernels `U_prep` (`ambientkernelv4:rawprep`) and `U_burn`
   (`ambientkernelv4:rawburn`), scalar filter convolution (`ambientkernelv4:k`), and actual
   filtered field kernels `W_prep`, `W_burn` (`ambientkernelv4:filtered`) for both `R_Q` and
   `R_𝒜`, realized simultaneously with their `Y_0` observations.
-/
import ThermoBlowup.WeakArtificial
import ThermoBlowup.HighInverse
import ThermoBlowup.Wave2_K1

open Real Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ThermoBlowup.Wave2

/-! ### Part 0: Shared elementary integral, derivative, and convolution helpers -/

section Helpers

/-- Elementary exponential-moment integral on `(0, ∞)` for vectors in a complex Banach space `E`. -/
lemma integral_smul_exp_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a lam t : ℝ} (h : 0 < lam + a) (v : E) :
    ∫ u in Ioi (0 : ℝ),
      ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • v =
      ((Real.exp (-(a * t)) / (lam + a) : ℝ) : ℂ) • v := by
  have h1 : (fun u : ℝ => ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • v) =
      fun u : ℝ => (Real.exp (-(a * (t + u))) * Real.exp (-(lam * u))) • v := by
    funext u; rw [mul_comm, Complex.coe_smul]
  rw [h1, integral_smul_const, regularized_exponential h, Complex.coe_smul]

/-- Complex scalar version of `impulse_k_ode`: `k' = -ϖ k + ϖ c e^{-at}` and `k(0) = 0`. -/
lemma impulse_k_ode_complex {ϖ a : ℝ} (c : ℂ) (hne : ϖ - a ≠ 0) (t : ℝ) :
    HasDerivAt
        (fun s : ℝ =>
          (((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
            ((Real.exp (-(a * s)) - Real.exp (-(ϖ * s)) : ℝ) : ℂ)))
        (-((ϖ : ℂ) * (((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
            ((Real.exp (-(a * t)) - Real.exp (-(ϖ * t)) : ℝ) : ℂ))) +
          (ϖ : ℂ) * c * ((Real.exp (-(a * t)) : ℝ) : ℂ)) t ∧
      (((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
        ((Real.exp (-(a * 0)) - Real.exp (-(ϖ * 0)) : ℝ) : ℂ)) = 0 := by
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(a * s)))
        (Real.exp (-(a * t)) * (-a)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_mul a).neg.exp
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(ϖ * s)))
        (Real.exp (-(ϖ * t)) * (-ϖ)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_mul ϖ).neg.exp
    have h3 : HasDerivAt
        (fun s : ℝ => ((Real.exp (-(a * s)) - Real.exp (-(ϖ * s)) : ℝ) : ℂ))
        (((Real.exp (-(a * t)) * (-a) - Real.exp (-(ϖ * t)) * (-ϖ) : ℝ) : ℂ)) t :=
      (h1.sub h2).ofReal_comp
    refine (h3.const_mul ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))).congr_deriv ?_
    have hneC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
    push_cast
    field_simp [hneC]
    ring
  · simp

/-- Complex Banach-space version of `impulse_W_identity`. -/
lemma impulse_W_identity_complex {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (χ F : Y) {ϖ a : ℝ} (c : ℂ) {ea eϖ : ℝ} (hne : ϖ - a ≠ 0) :
    ((ea : ℂ) • (χ + c • F)) -
        ((((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ea - eϖ : ℝ) : ℂ)) • F) =
      (ea : ℂ) • χ +
        ((c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)) • F := by
  have hneC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
  have he : (ea : ℂ) * c - ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ea - eϖ : ℝ) : ℂ) =
      (c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ) := by
    push_cast
    field_simp [hneC]
    ring
  rw [smul_add, smul_smul, add_sub_assoc, ← sub_smul, he]

/-- Helper matching `-(κ * t)` directly on `Ioi 0`. -/
lemma exp_neg_mul_integrableOn_Ioi {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(κ * t))) (Ioi 0) volume := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hκ

/-- Integrability of `t^q * exp (-κ t)` on `Ioi 0` for `κ > 0`. -/
lemma integrableOn_pow_mul_exp_neg_Ioi {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(κ * t))) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ =>
      ((q.factorial : ℝ) / (κ / 2) ^ q) * Real.exp (-((κ / 2) * t))) (Ioi 0) volume :=
    (exp_neg_mul_integrableOn_Ioi (by linarith : 0 < κ / 2)).const_mul _
  refine hdom.mono' ((by fun_prop : Continuous fun t : ℝ =>
      t ^ q * Real.exp (-(κ * t))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := pow_exp_le_factorial ht0 (by linarith : 0 < κ / 2) q
  have hexp : Real.exp (-(κ * t)) = Real.exp (-((κ / 2) * t)) * Real.exp (-((κ / 2) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Full-line Fourier transform of `1_{t ≥ 0} e^{-κ t}` for `κ > 0`. -/
lemma fourier_indicator_exp_neg {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-(ω * t * I)) *
        (if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) else 0) =
      1 / ((ω : ℂ) * I + (κ : ℂ)) := by
  have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) *
        (if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) else 0)) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ => Complex.exp (-((κ : ℂ) + (ω : ℂ) * I) * (t : ℂ))) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Ici.mpr ht)]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp only [ht, ↓reduceIte, mul_zero, Set.indicator_of_notMem (fun h : t ∈ Ici (0 : ℝ) => ht h)]
  rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hre : (-((κ : ℂ) + (ω : ℂ) * I)).re < 0 := by simp [hκ]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (ω : ℂ) * I + (κ : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne' : (κ : ℂ) + (ω : ℂ) * I ≠ 0 := by rwa [add_comm]
  field_simp [hne, hne']
  ring

/-- Vector-valued full-line Fourier transform of `1_{t ≥ 0} e^{-κ t} • v` for `κ > 0`. -/
lemma fourier_indicator_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) (v : E) :
    ∫ t : ℝ, Complex.exp (-(ω * t * I)) •
        (if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v else (0 : E)) =
      (1 / ((ω : ℂ) * I + (κ : ℂ))) • v := by
  have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) •
        (if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v else (0 : E))) =
      fun t : ℝ => (Complex.exp (-(ω * t * I)) *
        (if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) else 0)) • v := by
    funext t
    by_cases ht : 0 ≤ t
    · simp [ht, smul_smul]
    · simp [ht]
  rw [h1, integral_smul_const, fourier_indicator_exp_neg hκ ω]

/-- Full-line integrability of `1_{t ≥ 0} e^{-κ t} • v` for `κ > 0`. -/
lemma integrable_indicator_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : ℝ} (hκ : 0 < κ) (v : E) :
    Integrable (fun t : ℝ =>
      if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v else (0 : E)) volume := by
  have h1 : (fun t : ℝ => if 0 ≤ t then ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v else (0 : E)) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ => ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp only [ht, ↓reduceIte, Set.indicator_of_notMem (fun h : t ∈ Ici (0 : ℝ) => ht h)]
  rw [h1, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have h2 : (fun t : ℝ => ((Real.exp (-(κ * t)) : ℝ) : ℂ) • v) =
      fun t : ℝ => (Real.exp (-(κ * t))) • v := by
    funext t; rw [Complex.coe_smul]
  rw [h2]
  exact (exp_neg_mul_integrableOn_Ioi hκ).smul_const v

/-- Geometric series bound for `2^{-1/2}`: `∑' j : ℕ, (2^(-1/2))^j ≤ 4`. -/
lemma tsum_two_rpow_neg_half_le :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) ∧
      ∑' j : ℕ, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j ≤ 4 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr_sq : r ^ 2 = (1 / 2 : ℝ) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr_le : r ≤ 3 / 4 := by
    have h1 : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hr_sq]; norm_num
    nlinarith [sq_nonneg (r - 3 / 4)]
  refine ⟨summable_geometric_of_lt_one hr0 hr_lt, ?_⟩
  rw [tsum_geometric_of_lt_one hr0 hr_lt]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Geometric series bound for `2^{-1/4}`: `∑' j : ℕ, (2^(-1/4))^j ≤ 7`. -/
lemma tsum_two_rpow_neg_quarter_le :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j) ∧
      ∑' j : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j ≤ 7 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨summable_geometric_of_lt_one hr0 hr_lt, ?_⟩
  rw [tsum_geometric_of_lt_one hr0 hr_lt]
  have hr_le : r ≤ 6 / 7 := by
    have hr4 : r ^ 4 = (1 / 2 : ℝ) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h4 : r ^ 4 ≤ (6 / 7 : ℝ) ^ 4 := by rw [hr4]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Dyadic sum of `(rad a j)^{-1/2}`: for `a > 0`, `∑' j, (rad a j)^(-1/2) ≤ 4 * a^(-1/2)`. -/
lemma summable_rad_neg_half {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => (Dyadic.rad a j) ^ (-(1 / 2 : ℝ))) ∧
      ∑' j : ℕ, (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) ≤ 4 * a ^ (-(1 / 2 : ℝ)) := by
  have heq : (fun j : ℕ => (Dyadic.rad a j) ^ (-(1 / 2 : ℝ))) =
      fun j => a ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    funext j
    unfold Dyadic.rad
    rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, mul_comm]
  rw [heq]
  obtain ⟨hs, hle⟩ := tsum_two_rpow_neg_half_le
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc a ^ (-(1 / 2 : ℝ)) * ∑' j : ℕ, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j
      ≤ a ^ (-(1 / 2 : ℝ)) * 4 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 * a ^ (-(1 / 2 : ℝ)) := by ring

/-- Dyadic sum of `(rad a j)^{-1/4}`: for `a > 0`, `∑' j, (rad a j)^(-1/4) ≤ 7 * a^(-1/4)`. -/
lemma summable_rad_neg_quarter {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => (Dyadic.rad a j) ^ (-(1 / 4 : ℝ))) ∧
      ∑' j : ℕ, (Dyadic.rad a j) ^ (-(1 / 4 : ℝ)) ≤ 7 * a ^ (-(1 / 4 : ℝ)) := by
  have heq : (fun j : ℕ => (Dyadic.rad a j) ^ (-(1 / 4 : ℝ))) =
      fun j => a ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j := by
    funext j
    unfold Dyadic.rad
    rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, mul_comm]
  rw [heq]
  obtain ⟨hs, hle⟩ := tsum_two_rpow_neg_quarter_le
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc a ^ (-(1 / 4 : ℝ)) * ∑' j : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j
      ≤ a ^ (-(1 / 4 : ℝ)) * 7 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 7 * a ^ (-(1 / 4 : ℝ)) := by ring

/-- Power inequality `|u + s|^q ≤ 2^q * (|u|^q + |s|^q)` for all `q : ℕ`. -/
lemma abs_add_pow_le (u s : ℝ) (q : ℕ) :
    |u + s| ^ q ≤ (2 : ℝ) ^ q * (|u| ^ q + |s| ^ q) := by
  have h1 : |u + s| ≤ 2 * max |u| |s| := by
    have := abs_add_le u s
    linarith [le_max_left |u| |s|, le_max_right |u| |s|]
  have h2 : |u + s| ^ q ≤ (2 * max |u| |s|) ^ q :=
    pow_le_pow_left₀ (abs_nonneg _) h1 q
  rw [mul_pow] at h2
  have h3 : (max |u| |s|) ^ q ≤ |u| ^ q + |s| ^ q := by
    rcases le_total |u| |s| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u) q]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg s) q]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- Leibniz rule for `iteratedDeriv` of scalar-vector multiplication `φ(z) • A(z)` on an open
set `U ⊆ ℂ` where both `φ : ℂ → ℂ` and `A : ℂ → E` are holomorphic. -/
lemma iteratedDeriv_smul_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {φ : ℂ → ℂ} {A : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) (hA : DifferentiableOn ℂ A U) :
    ∀ n : ℕ, ∀ z ∈ U,
      iteratedDeriv n (fun w => φ w • A w) z =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) • (iteratedDeriv k φ z • iteratedDeriv (n - k) A z) := by
  have hφ_cd : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k φ) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hφ
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv hU
  have hA_cd : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k A) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hA
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv hU
  intro n
  induction n with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun w => φ w • A w) =ᶠ[𝓝 z]
        fun w => ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) • (iteratedDeriv k φ w • iteratedDeriv (n - k) A w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun w => (n.choose k : ℂ) • (iteratedDeriv k φ w • iteratedDeriv (n - k) A w))
          ((n.choose k : ℂ) •
            (iteratedDeriv (k + 1) φ z • iteratedDeriv (n - k) A z +
             iteratedDeriv k φ z • iteratedDeriv (n - k + 1) A z)) z := by
      intro k _
      have hd1 : HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ z) z := by
        rw [iteratedDeriv_succ]
        exact ((hφ_cd k).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hd2 : HasDerivAt (iteratedDeriv (n - k) A) (iteratedDeriv (n - k + 1) A z) z := by
        rw [iteratedDeriv_succ]
        exact ((hA_cd (n - k)).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      exact ((hd1.smul hd2).const_smul (n.choose k : ℂ)).congr_deriv (by rw [add_comm])
    have hsum : HasDerivAt
        (fun w => ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) • (iteratedDeriv k φ w • iteratedDeriv (n - k) A w))
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) •
            (iteratedDeriv (k + 1) φ z • iteratedDeriv (n - k) A z +
             iteratedDeriv k φ z • iteratedDeriv (n - k + 1) A z)) z :=
      HasDerivAt.fun_sum hterm
    rw [hsum.deriv]
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib]
    set f : ℕ → E := fun k => iteratedDeriv k φ z • iteratedDeriv (n + 1 - k) A z
    have h1 : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) • (iteratedDeriv (k + 1) φ z • iteratedDeriv (n - k) A z) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • f (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, Nat.succ_sub_succ_eq_sub]
    have h2 : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) • (iteratedDeriv k φ z • iteratedDeriv (n - k + 1) A z) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • f k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [f, Nat.succ_sub hkn]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℂ) • f k) (n + 1),
      Finset.sum_range_succ (fun k => (n.choose k : ℂ) • f (k + 1)) n,
      Finset.sum_range_succ' (fun k => (n.choose k : ℂ) • f k) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.sum_range_succ (fun k => ((n + 1).choose (k + 1) : ℂ) • f (k + 1)) n]
    simp only [Nat.choose_self, Nat.cast_one]
    have hmid : ∑ k ∈ Finset.range n, (n.choose k : ℂ) • f (k + 1) +
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℂ) • f (k + 1) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℂ) • f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    rw [← hmid]
    abel

/-- Left-composition resolvent derivative identity: if `R : ℂ → (𝒳 →L[ℂ] 𝒳)` satisfies
`∂_z R = -R ∘ R` and `M : ℂ → (𝒳 →L[ℂ] 𝒴)` satisfies `∂_z M = -(M z).comp (R z)` on open `U`,
then `iteratedDeriv j M z = (-1)^j j! • (M z).comp (R z ^ j)`. -/
lemma iteratedDeriv_comp_resolvent_right
    {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {RQ : ℂ → 𝒳 →L[ℂ] 𝒳} {M : ℂ → 𝒳 →L[ℂ] 𝒴} {U : Set ℂ} (hU : IsOpen U)
    (hRQ : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hM : ∀ z ∈ U, HasDerivAt M (-((M z).comp (RQ z))) z) :
    ∀ j : ℕ, ∀ z ∈ U,
      iteratedDeriv j M z = (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • ((M z).comp (RQ z ^ j))) := by
  have hcomp_deriv : ∀ {f : ℂ → 𝒳 →L[ℂ] 𝒴} {g : ℂ → 𝒳 →L[ℂ] 𝒳} {f' : 𝒳 →L[ℂ] 𝒴}
      {g' : 𝒳 →L[ℂ] 𝒳} {z : ℂ},
      HasDerivAt f f' z → HasDerivAt g g' z →
      HasDerivAt (fun w => (f w).comp (g w)) (f'.comp (g z) + (f z).comp g') z := by
    intro f g f' g' z hf hg
    exact hf.clm_comp hg
  intro j
  induction j with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
    ext x; rfl
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j M =ᶠ[𝓝 z]
        fun w => (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • ((M w).comp (RQ w ^ j))) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hpow := resolvent_pow_hasDerivAt (hRQ z hz) j
    have hprod := hcomp_deriv (hM z hz) hpow
    have hsmul := hprod.const_smul ((-1 : ℂ) ^ j * (j.factorial : ℂ))
    change deriv (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • fun w => (M w).comp (RQ w ^ j)) z = _
    rw [hsmul.deriv]
    have hcomb : (-((M z).comp (RQ z))).comp (RQ z ^ j) +
        (M z).comp (-((j : ℂ) • RQ z ^ (j + 1))) =
        -(((j : ℂ) + 1) • ((M z).comp (RQ z ^ (j + 1)))) := by
      ext x
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        neg_apply, smul_apply, map_neg, map_smul]
      have h1 : (RQ z) ((RQ z ^ j) x) = (RQ z ^ (j + 1)) x := by
        rw [pow_succ']; rfl
      rw [h1, add_smul, one_smul]
      abel
    rw [hcomb, smul_neg, smul_smul, ← neg_smul]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1; ring

/-- Right-composition resolvent derivative identity: if `R : ℂ → (𝒳 →L[ℂ] 𝒳)` satisfies
`∂_z R = -R ∘ R` and `N : ℂ → (𝒰 →L[ℂ] 𝒳)` satisfies `∂_z N = -(R z).comp (N z)` on open `U`,
then `iteratedDeriv j N z = (-1)^j j! • (R z ^ j).comp (N z)`. -/
lemma iteratedDeriv_comp_resolvent_left
    {𝒰 𝒳 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℂ 𝒰]
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    {RQ : ℂ → 𝒳 →L[ℂ] 𝒳} {N : ℂ → 𝒰 →L[ℂ] 𝒳} {U : Set ℂ} (hU : IsOpen U)
    (hRQ : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hN : ∀ z ∈ U, HasDerivAt N (-((RQ z).comp (N z))) z) :
    ∀ j : ℕ, ∀ z ∈ U,
      iteratedDeriv j N z = (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • ((RQ z ^ j).comp (N z))) := by
  have hcomp_deriv : ∀ {f : ℂ → 𝒳 →L[ℂ] 𝒳} {g : ℂ → 𝒰 →L[ℂ] 𝒳} {f' : 𝒳 →L[ℂ] 𝒳}
      {g' : 𝒰 →L[ℂ] 𝒳} {z : ℂ},
      HasDerivAt f f' z → HasDerivAt g g' z →
      HasDerivAt (fun w => (f w).comp (g w)) (f'.comp (g z) + (f z).comp g') z := by
    intro f g f' g' z hf hg
    exact hf.clm_comp hg
  intro j
  induction j with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
    ext x; rfl
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j N =ᶠ[𝓝 z]
        fun w => (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • ((RQ w ^ j).comp (N w))) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hpow := resolvent_pow_hasDerivAt (hRQ z hz) j
    have hprod := hcomp_deriv hpow (hN z hz)
    have hsmul := hprod.const_smul ((-1 : ℂ) ^ j * (j.factorial : ℂ))
    change deriv (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • fun w => (RQ w ^ j).comp (N w)) z = _
    rw [hsmul.deriv]
    have hcomb : (-((j : ℂ) • RQ z ^ (j + 1))).comp (N z) +
        (RQ z ^ j).comp (-((RQ z).comp (N z))) =
        -(((j : ℂ) + 1) • ((RQ z ^ (j + 1)).comp (N z))) := by
      ext x
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        neg_apply, smul_apply, map_neg]
      have h1 : (RQ z ^ j) ((RQ z) ((N z) x)) = (RQ z ^ (j + 1)) ((N z) x) := by
        rw [pow_succ]; rfl
      rw [h1, add_smul, one_smul]
      abel
    rw [hcomb, smul_neg, smul_smul, ← neg_smul]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1; ring

end Helpers

/-! ### Part 1: Lemma `artificialv4:impulse` -/

section ArtificialImpulse

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Unregularized filtered field impulse `W_φ(t)` for `t ≥ 0` (equation `artificialv4:W`). -/
noncomputable def impulseW (ϖ a : ℝ) (c : ℂ) (χ F : Y) (t : ℝ) : Y :=
  ((Real.exp (-(a * t)) : ℝ) : ℂ) • χ +
    ((c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * Real.exp (-(ϖ * t)) - a * Real.exp (-(a * t)) : ℝ) : ℂ)) • F

/-- Unregularized scalar filter impulse `k_φ(t)` for `t ≥ 0` (equation `artificialv4:k`). -/
noncomputable def impulseK (ϖ a : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((Real.exp (-(a * t)) - Real.exp (-(ϖ * t)) : ℝ) : ℂ)

/-- Time derivative `k_φ'(t)` of `impulseK`. -/
noncomputable def impulseK' (ϖ a : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
    ((ϖ * Real.exp (-(ϖ * t)) - a * Real.exp (-(a * t)) : ℝ) : ℂ)

/-- Regularized field impulse `W_{φ,λ}(t)` (equation `artificialv4:regW`). -/
noncomputable def impulseRegW (ϖ a : ℝ) (c : ℂ) (χ F : Y) (lam t : ℝ) : Y :=
  ((Real.exp (-(a * t)) / (lam + a) : ℝ) : ℂ) • χ +
    ((c / ((ϖ - a : ℝ) : ℂ)) *
      ((ϖ * Real.exp (-(ϖ * t)) / (lam + ϖ) - a * Real.exp (-(a * t)) / (lam + a) : ℝ) : ℂ)) • F

/-- Regularized scalar impulse `k_{φ,λ}(t)` (equation `artificialv4:regk`). -/
noncomputable def impulseRegK (ϖ a : ℝ) (c : ℂ) (lam t : ℝ) : ℂ :=
  ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
    ((Real.exp (-(a * t)) / (lam + a) - Real.exp (-(ϖ * t)) / (lam + ϖ) : ℝ) : ℂ)

/-- Time derivative `k_{φ,λ}'(t)` of `impulseRegK`. -/
noncomputable def impulseRegK' (ϖ a : ℝ) (c : ℂ) (lam t : ℝ) : ℂ :=
  ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
    ((ϖ * Real.exp (-(ϖ * t)) / (lam + ϖ) - a * Real.exp (-(a * t)) / (lam + a) : ℝ) : ℂ)

/-- **Lemma `artificialv4:impulse`** (*Explicit central impulse and its regularizer*, paper lines
17556–17640). -/
theorem artificialv4_impulse
    {a P ϖ c₁ c₂ N : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hϖa : 2 * a ≤ ϖ)
    (hc₁ : 0 < c₁) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P) (hN : 1 ≤ N)
    {φ χ F : Y} {c : ℂ} (hsplit : φ = χ + c • F)
    (hc_bd : ‖c‖ ≤ N / P) (hχ_bd : ‖χ‖ ≤ N / P) (hF_bd : ‖F‖ ≤ N * P) :
    let W := impulseW ϖ a c χ F
    let k := impulseK ϖ a c
    let k' := impulseK' ϖ a c
    let C₁ : ℝ := 5 + 4 / c₁
    let C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
    -- (1) ODE and initial condition (`artificialv4:k`)
    ((∀ t : ℝ, HasDerivAt k (k' t) t ∧
        k' t = -(ϖ : ℂ) * k t + (ϖ : ℂ) * c * ((Real.exp (-(a * t)) : ℝ) : ℂ)) ∧
      k 0 = 0) ∧
    -- (2) Filtered field subtraction identity (`artificialv4:W`)
    (∀ t : ℝ, ((Real.exp (-(a * t)) : ℝ) : ℂ) • φ - k t • F = W t) ∧
    -- (3) Unregularized pointwise bound for `t ≥ 0`
    (∀ t : ℝ, 0 ≤ t →
      ‖W t‖ + ‖k t‖ + ‖k' t‖ ≤
        (C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) ∧
    -- (4) Weighted moments (`artificialv4:moment`) for all `q : ℕ` and `0 < ω < 1/2`
    (∀ (q : ℕ) (ω : ℝ), 0 < ω → ω < 1 / 2 →
      IntegrableOn (fun t : ℝ => t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖))
        (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖) ≤
        ((C₁ * (1 + a) / (1 - ω) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2) /
          (P * a ^ q)) ∧
    -- (5)–(6) Regularized formulas (`artificialv4:regW`, `artificialv4:regk`), pointwise bound
    -- (`artificialv4:point`), and `t^q`-weighted integral bound for all `lam ≥ -a/2`
    (∀ lam : ℝ, -(a / 2) ≤ lam →
      let Wlam := impulseRegW ϖ a c χ F lam
      let klam := impulseRegK ϖ a c lam
      let klam' := impulseRegK' ϖ a c lam
      (∀ t : ℝ,
        (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) • W (t + u)) = Wlam t ∧
        (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) * k (t + u)) = klam t ∧
        HasDerivAt klam (klam' t) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖ ≤
          (C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
          (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ)) ∧
      (∀ q : ℕ,
        IntegrableOn (fun t : ℝ => t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖)) (Ioi 0) volume ∧
        ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖) ≤
          ((C₁ * (1 + a) + C₂ / c₁) * (q.factorial : ℝ) * N ^ 2) /
            (P * a ^ q * (lam + a)))) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ_sub : ϖ / 2 ≤ ϖ - a := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hne : ϖ - a ≠ 0 := hϖ_sub0.ne'
  have hc₂ : 0 < c₂ := by
    have : c₁ * P ≤ c₂ * P := hϖ1.trans hϖ2
    have h1 : c₁ ≤ c₂ := le_of_mul_le_mul_right this hP0
    linarith
  have hN_le_N2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  have hN0 : 0 < N := by linarith
  set W := impulseW ϖ a c χ F
  set k := impulseK ϖ a c
  set k' := impulseK' ϖ a c
  set C₁ : ℝ := 5 + 4 / c₁
  set C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hϖ_over_sub : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  have hcF_div : ‖c‖ * ‖F‖ / (ϖ - a) ≤ 2 * N ^ 2 / ϖ := by
    have h1 : ‖c‖ * ‖F‖ ≤ N ^ 2 := by
      calc ‖c‖ * ‖F‖ ≤ (N / P) * (N * P) := mul_le_mul hc_bd hF_bd (norm_nonneg _) (by positivity)
        _ = N ^ 2 := by field_simp
    calc ‖c‖ * ‖F‖ / (ϖ - a) ≤ N ^ 2 / (ϖ / 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) hϖ_sub
      _ = 2 * N ^ 2 / ϖ := by field_simp
  have hϖc_div : ϖ * ‖c‖ / (ϖ - a) ≤ 2 * N / P := by
    calc ϖ * ‖c‖ / (ϖ - a) = (ϖ / (ϖ - a)) * ‖c‖ := by ring
      _ ≤ 2 * (N / P) := mul_le_mul hϖ_over_sub hc_bd (norm_nonneg _) (by norm_num)
      _ = 2 * N / P := by ring
  have hpt_general : ∀ {αs αf : ℝ}, 0 < αs → 0 < αf → ∀ t : ℝ,
      let ea := Real.exp (-(a * t)) * αs
      let eϖ := Real.exp (-(ϖ * t)) * αf
      ‖((ea : ℝ) : ℂ) • χ +
          ((c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)) • F‖ +
        ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ea - eϖ : ℝ) : ℂ)‖ +
        ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)‖ ≤
        (C₁ * (1 + a) * N ^ 2 / P) * ea + (C₂ * N ^ 2) * eϖ := by
    intro αs αf hαs hαf t
    set ea := Real.exp (-(a * t)) * αs
    set eϖ := Real.exp (-(ϖ * t)) * αf
    have hea0 : 0 ≤ ea := by positivity
    have heϖ0 : 0 ≤ eϖ := by positivity
    have h1 : ‖((ea : ℝ) : ℂ) • χ +
          ((c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)) • F‖ ≤
        (N / P) * ea + (2 * N ^ 2 / ϖ) * (ϖ * eϖ + a * ea) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hea0]
        calc ea * ‖χ‖ ≤ ea * (N / P) := mul_le_mul_of_nonneg_left hχ_bd hea0
          _ = (N / P) * ea := by ring
      · rw [norm_smul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hϖ_sub0.le, Real.norm_eq_abs]
        have habs : |ϖ * eϖ - a * ea| ≤ ϖ * eϖ + a * ea := by
          calc |ϖ * eϖ - a * ea| ≤ |ϖ * eϖ| + |a * ea| := abs_sub _ _
            _ = ϖ * eϖ + a * ea := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc ‖c‖ / (ϖ - a) * |ϖ * eϖ - a * ea| * ‖F‖
            = (‖c‖ * ‖F‖ / (ϖ - a)) * |ϖ * eϖ - a * ea| := by ring
          _ ≤ (2 * N ^ 2 / ϖ) * (ϖ * eϖ + a * ea) :=
              mul_le_mul hcF_div habs (abs_nonneg _) (by positivity)
    have h2 : ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ea - eϖ : ℝ) : ℂ)‖ ≤
        (2 * N / P) * (ea + eϖ) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le, Real.norm_eq_abs]
      have habs : |ea - eϖ| ≤ ea + eϖ := by
        calc |ea - eϖ| ≤ |ea| + |eϖ| := abs_sub _ _
          _ = ea + eϖ := by rw [abs_of_nonneg hea0, abs_of_nonneg heϖ0]
      exact mul_le_mul hϖc_div habs (abs_nonneg _) (by positivity)
    have h3 : ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)‖ ≤
        (2 * N / P) * (ϖ * eϖ + a * ea) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le, Real.norm_eq_abs]
      have habs : |ϖ * eϖ - a * ea| ≤ ϖ * eϖ + a * ea := by
        calc |ϖ * eϖ - a * ea| ≤ |ϖ * eϖ| + |a * ea| := abs_sub _ _
          _ = ϖ * eϖ + a * ea := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul hϖc_div habs (abs_nonneg _) (by positivity)
    have hcoef_s : N / P + 2 * N ^ 2 / ϖ * a + 2 * N / P + 2 * N / P * a ≤
        C₁ * (1 + a) * N ^ 2 / P := by
      have ha_div : 2 * N ^ 2 / ϖ * a ≤ (2 / c₁) * a * N ^ 2 / P := by
        have h1' : 1 / ϖ ≤ 1 / (c₁ * P) := one_div_le_one_div_of_le (by positivity) hϖ1
        calc 2 * N ^ 2 / ϖ * a = 2 * a * N ^ 2 * (1 / ϖ) := by ring
          _ ≤ 2 * a * N ^ 2 * (1 / (c₁ * P)) := mul_le_mul_of_nonneg_left h1' (by positivity)
          _ = (2 / c₁) * a * N ^ 2 / P := by field_simp
      have hN1 : (3 + 2 * a) * N / P ≤ (3 + 2 * a) * N ^ 2 / P :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_N2 (by positivity)) hP0.le
      have hsum : (3 + 2 * a) * N ^ 2 / P + (2 / c₁) * a * N ^ 2 / P ≤
          C₁ * (1 + a) * N ^ 2 / P := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have h4 : (3 + 2 * a) + (2 / c₁) * a ≤ (5 + 4 / c₁) * (1 + a) := by
          have : 0 ≤ 1 / c₁ := by positivity
          have h2 : 2 / c₁ = 2 * (1 / c₁) := by ring
          have h4' : 4 / c₁ = 4 * (1 / c₁) := by ring
          rw [h2, h4']; nlinarith
        calc (3 + 2 * a) * N ^ 2 + 2 / c₁ * a * N ^ 2
            = ((3 + 2 * a) + 2 / c₁ * a) * N ^ 2 := by ring
          _ ≤ (5 + 4 / c₁) * (1 + a) * N ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      linarith [show N / P + 2 * N / P + 2 * N / P * a = (3 + 2 * a) * N / P by ring]
    have hcoef_f : 2 * N ^ 2 / ϖ * ϖ + 2 * N / P + 2 * N / P * ϖ ≤ C₂ * N ^ 2 := by
      have h1' : 2 * N ^ 2 / ϖ * ϖ = 2 * N ^ 2 := by field_simp
      have h2' : 2 * N / P ≤ 2 * N ^ 2 := by
        calc 2 * N / P ≤ 2 * N := div_le_self (by positivity) hP
          _ ≤ 2 * N ^ 2 := by linarith
      have h3' : 2 * N / P * ϖ ≤ 2 * c₂ * N ^ 2 := by
        calc 2 * N / P * ϖ ≤ 2 * N / P * (c₂ * P) := mul_le_mul_of_nonneg_left hϖ2 (by positivity)
          _ = 2 * c₂ * N := by field_simp
          _ ≤ 2 * c₂ * N ^ 2 := mul_le_mul_of_nonneg_left hN_le_N2 (by positivity)
      have h4' : 0 ≤ (2 / c₁) * N ^ 2 := by positivity
      unfold C₂; linarith
    have htot := add_le_add (add_le_add h1 h2) h3
    calc ‖((ea : ℝ) : ℂ) • χ +
            ((c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)) • F‖ +
          ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ea - eϖ : ℝ) : ℂ)‖ +
          ‖((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) * ((ϖ * eϖ - a * ea : ℝ) : ℂ)‖
        ≤ (N / P + 2 * N ^ 2 / ϖ * a + 2 * N / P + 2 * N / P * a) * ea +
          (2 * N ^ 2 / ϖ * ϖ + 2 * N / P + 2 * N / P * ϖ) * eϖ := by linarith
      _ ≤ (C₁ * (1 + a) * N ^ 2 / P) * ea + (C₂ * N ^ 2) * eϖ :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef_s hea0)
            (mul_le_mul_of_nonneg_right hcoef_f heϖ0)
  have hpt0 : ∀ t : ℝ, 0 ≤ t →
      ‖W t‖ + ‖k t‖ + ‖k' t‖ ≤
        (C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) := by
    intro t _
    simpa [W, k, k', impulseW, impulseK, impulseK', mul_one] using hpt_general one_pos one_pos t
  refine ⟨⟨?_, ?_⟩, ?_, hpt0, ?_, ?_⟩
  · intro t
    obtain ⟨hd, -⟩ := impulse_k_ode_complex (ϖ := ϖ) (a := a) c hne t
    have hkeq : -(ϖ : ℂ) * k t + (ϖ : ℂ) * c * ((Real.exp (-(a * t)) : ℝ) : ℂ) = k' t := by
      simp only [k, k', impulseK, impulseK']
      have hneC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
      push_cast; field_simp [hneC]; ring
    exact ⟨hd.congr_deriv (by rw [← hkeq]; simp only [k, impulseK]; ring), hkeq.symm⟩
  · exact (impulse_k_ode_complex (ϖ := ϖ) (a := a) c hne 0).2
  · intro t; rw [hsplit]; exact impulse_W_identity_complex χ F c hne
  · -- (4) Weighted moments for `q : ℕ` and `0 < ω < 1/2`
    intro q ω _ hω12
    have hκs : 0 < (1 - ω) * a := mul_pos (by linarith) ha0
    have hκf : 0 < ϖ - ω * a := by linarith
    have hκf_ge_a : a ≤ ϖ - ω * a := by linarith
    have hcont : Continuous (fun t : ℝ => t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖)) := by
      have hcW : Continuous W := by unfold W impulseW; fun_prop
      have hck : Continuous k := by unfold k impulseK; fun_prop
      have hck' : Continuous k' := by unfold k' impulseK'; fun_prop
      fun_prop
    set Cs := C₁ * (1 + a) * N ^ 2 / P
    set Cf := C₂ * N ^ 2
    have hdom_int : IntegrableOn (fun t : ℝ =>
        Cs * (t ^ q * Real.exp (-((1 - ω) * a * t))) +
        Cf * (t ^ q * Real.exp (-((ϖ - ω * a) * t)))) (Ioi 0) volume :=
      ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul Cs).add
        ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul Cf)
    have hle_pt : ∀ t ∈ Ioi (0 : ℝ),
        t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖) ≤
        Cs * (t ^ q * Real.exp (-((1 - ω) * a * t))) +
        Cf * (t ^ q * Real.exp (-((ϖ - ω * a) * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      have h1 := mul_le_mul_of_nonneg_left (hpt0 t ht0) (by positivity : 0 ≤ t ^ q * Real.exp (ω * a * t))
      have he1 : Real.exp (ω * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - ω) * a * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (ω * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - ω * a) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖)
          ≤ t ^ q * Real.exp (ω * a * t) *
              (Cs * Real.exp (-(a * t)) + Cf * Real.exp (-(ϖ * t))) := h1
        _ = Cs * (t ^ q * (Real.exp (ω * a * t) * Real.exp (-(a * t)))) +
            Cf * (t ^ q * (Real.exp (ω * a * t) * Real.exp (-(ϖ * t)))) := by ring
        _ = Cs * (t ^ q * Real.exp (-((1 - ω) * a * t))) +
            Cf * (t ^ q * Real.exp (-((ϖ - ω * a) * t))) := by rw [he1, he2]
    have hint : IntegrableOn (fun t : ℝ =>
        t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖)) (Ioi 0) volume := by
      refine hdom_int.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle_pt t ht
    refine ⟨hint, ?_⟩
    have hint_le : ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖) ≤
        Cs * ((q.factorial : ℝ) / ((1 - ω) * a) ^ (q + 1)) +
        Cf * ((q.factorial : ℝ) / (ϖ - ω * a) ^ (q + 1)) := by
      calc ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖)
          ≤ ∫ t in Ioi (0 : ℝ),
              (Cs * (t ^ q * Real.exp (-((1 - ω) * a * t))) +
               Cf * (t ^ q * Real.exp (-((ϖ - ω * a) * t)))) :=
            setIntegral_mono_on hint hdom_int measurableSet_Ioi hle_pt
        _ = (Cs * ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-((1 - ω) * a * t))) +
            (Cf * ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-((ϖ - ω * a) * t))) := by
            rw [integral_add ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul Cs)
                ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul Cf),
              integral_const_mul, integral_const_mul]
        _ = Cs * ((q.factorial : ℝ) / ((1 - ω) * a) ^ (q + 1)) +
            Cf * ((q.factorial : ℝ) / (ϖ - ω * a) ^ (q + 1)) := by
            rw [gamma_moment hκs q, gamma_moment hκf q]
    have h1ω : 0 < 1 - ω := by linarith
    have hslow : Cs * ((q.factorial : ℝ) / ((1 - ω) * a) ^ (q + 1)) ≤
        (C₁ * (1 + a) / (1 - ω) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
      have ha_pow : a ^ q ≤ a ^ (q + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
      have hden : (1 - ω) ^ (q + 1) * a ^ q ≤ ((1 - ω) * a) ^ (q + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
      calc Cs * ((q.factorial : ℝ) / ((1 - ω) * a) ^ (q + 1))
          ≤ Cs * ((q.factorial : ℝ) / ((1 - ω) ^ (q + 1) * a ^ q)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
        _ = (C₁ * (1 + a) / (1 - ω) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
            unfold Cs; field_simp
    have hfast : Cf * ((q.factorial : ℝ) / (ϖ - ω * a) ^ (q + 1)) ≤
        (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
      have hden : (c₁ * P / 2) * a ^ q ≤ (ϖ - ω * a) ^ (q + 1) := by
        rw [pow_succ']
        have h1' : c₁ * P / 2 ≤ ϖ - ω * a := by linarith
        have h2' : a ^ q ≤ (ϖ - ω * a) ^ q := pow_le_pow_left₀ ha0.le hκf_ge_a q
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      calc Cf * ((q.factorial : ℝ) / (ϖ - ω * a) ^ (q + 1))
          ≤ Cf * ((q.factorial : ℝ) / ((c₁ * P / 2) * a ^ q)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
        _ = (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
            unfold Cf; field_simp
    calc ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖)
        ≤ Cs * ((q.factorial : ℝ) / ((1 - ω) * a) ^ (q + 1)) +
          Cf * ((q.factorial : ℝ) / (ϖ - ω * a) ^ (q + 1)) := hint_le
      _ ≤ (C₁ * (1 + a) / (1 - ω) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) +
          (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := add_le_add hslow hfast
      _ = ((C₁ * (1 + a) / (1 - ω) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2) /
            (P * a ^ q) := by ring
  · -- (5)–(6) Regularizer for `lam ≥ -a/2`
    intro lam hlam
    have hla : 0 < lam + a := by linarith
    have hlϖ : 0 < lam + ϖ := by linarith
    have hla_le_hlϖ : lam + a ≤ lam + ϖ := by linarith
    set Wlam := impulseRegW ϖ a c χ F lam
    set klam := impulseRegK ϖ a c lam
    set klam' := impulseRegK' ϖ a c lam
    have hpt_lam : ∀ t : ℝ, 0 ≤ t →
        ‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖ ≤
          (C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
          (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ) := by
      intro t _
      have h := hpt_general (inv_pos.mpr hla) (inv_pos.mpr hlϖ) t
      dsimp only at h
      have heqW : ((Real.exp (-(a * t)) * (lam + a)⁻¹ : ℝ) : ℂ) • χ +
            ((c / ((ϖ - a : ℝ) : ℂ)) *
              ((ϖ * (Real.exp (-(ϖ * t)) * (lam + ϖ)⁻¹) -
                a * (Real.exp (-(a * t)) * (lam + a)⁻¹) : ℝ) : ℂ)) • F = Wlam t := by
        unfold Wlam impulseRegW
        simp only [div_eq_mul_inv, mul_assoc]
      have heqk : ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
            ((Real.exp (-(a * t)) * (lam + a)⁻¹ -
              Real.exp (-(ϖ * t)) * (lam + ϖ)⁻¹ : ℝ) : ℂ) = klam t := by
        simp only [klam, impulseRegK, div_eq_mul_inv]
      have heqk' : ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) *
            ((ϖ * (Real.exp (-(ϖ * t)) * (lam + ϖ)⁻¹) -
              a * (Real.exp (-(a * t)) * (lam + a)⁻¹) : ℝ) : ℂ) = klam' t := by
        simp only [klam', impulseRegK', div_eq_mul_inv, mul_assoc]
      rw [heqW, heqk, heqk'] at h
      calc ‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖
          ≤ C₁ * (1 + a) * N ^ 2 / P * (Real.exp (-(a * t)) * (lam + a)⁻¹) +
            C₂ * N ^ 2 * (Real.exp (-(ϖ * t)) * (lam + ϖ)⁻¹) := h
        _ = (C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
            (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
    refine ⟨?_, hpt_lam, ?_⟩
    · intro t
      refine ⟨?_, ?_, ?_⟩
      · have hsplitW : (fun u : ℝ => ((Real.exp (-(lam * u)) : ℝ) : ℂ) • W (t + u)) =
            fun u =>
              ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • χ +
              (((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) •
                  ((c / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • F) +
               ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) •
                  ((-(c / ((ϖ - a : ℝ) : ℂ) * (a : ℂ))) • F)) := by
          funext u
          simp only [W, impulseW, smul_add, smul_smul]
          congr 1
          · congr 1; push_cast; ring
          · rw [← add_smul]; congr 1; push_cast; ring
        have hint_a : ∀ (v : Y), IntegrableOn (fun u : ℝ =>
            ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • v) (Ioi 0) volume := by
          intro v
          have h1 : (fun u : ℝ => ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • v) =
              fun u => (Real.exp (-(a * t)) * Real.exp (-((lam + a) * u))) • v := by
            funext u; rw [Complex.coe_smul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          rw [h1]
          exact ((exp_neg_mul_integrableOn_Ioi hla).const_mul (Real.exp (-(a * t)))).smul_const v
        have hint_ϖ : ∀ (v : Y), IntegrableOn (fun u : ℝ =>
            ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) • v) (Ioi 0) volume := by
          intro v
          have h1 : (fun u : ℝ => ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) • v) =
              fun u => (Real.exp (-(ϖ * t)) * Real.exp (-((lam + ϖ) * u))) • v := by
            funext u; rw [Complex.coe_smul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          rw [h1]
          exact ((exp_neg_mul_integrableOn_Ioi hlϖ).const_mul (Real.exp (-(ϖ * t)))).smul_const v
        set v₁ : Y := (c / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • F
        set v₂ : Y := (-(c / ((ϖ - a : ℝ) : ℂ) * (a : ℂ))) • F
        have hint_sum : IntegrableOn (fun u : ℝ =>
            ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) • v₁ +
            ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) • v₂) (Ioi 0) volume :=
          (hint_ϖ v₁).add (hint_a v₂)
        rw [hsplitW, integral_add (hint_a χ) hint_sum,
          integral_add (hint_ϖ v₁) (hint_a v₂),
          integral_smul_exp_shift hla χ, integral_smul_exp_shift hlϖ v₁,
          integral_smul_exp_shift hla v₂]
        simp only [Wlam, impulseRegW, v₁, v₂, smul_smul, ← add_smul]
        congr 2; push_cast; ring
      · have hsplitk : (fun u : ℝ => ((Real.exp (-(lam * u)) : ℝ) : ℂ) * k (t + u)) =
            fun u =>
              ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) •
                  ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) +
              ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) •
                  (-((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))) := by
          funext u
          simp only [k, impulseK, smul_eq_mul]
          push_cast; ring
        have hint1 : IntegrableOn (fun u : ℝ =>
            ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) •
              ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))) (Ioi 0) volume := by
          have h1 : (fun u : ℝ => ((Real.exp (-(lam * u)) * Real.exp (-(a * (t + u))) : ℝ) : ℂ) •
                ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))) =
              fun u => (Real.exp (-(a * t)) * Real.exp (-((lam + a) * u))) •
                ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)) := by
            funext u; rw [Complex.coe_smul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          rw [h1]
          exact ((exp_neg_mul_integrableOn_Ioi hla).const_mul _).smul_const _
        have hint2 : IntegrableOn (fun u : ℝ =>
            ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) •
              (-((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)))) (Ioi 0) volume := by
          have h1 : (fun u : ℝ => ((Real.exp (-(lam * u)) * Real.exp (-(ϖ * (t + u))) : ℝ) : ℂ) •
                (-((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ)))) =
              fun u => (Real.exp (-(ϖ * t)) * Real.exp (-((lam + ϖ) * u))) •
                (-((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))) := by
            funext u; rw [Complex.coe_smul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          rw [h1]
          exact ((exp_neg_mul_integrableOn_Ioi hlϖ).const_mul _).smul_const _
        rw [hsplitk, integral_add hint1 hint2, integral_smul_exp_shift hla _,
          integral_smul_exp_shift hlϖ _]
        simp only [klam, impulseRegK, smul_eq_mul]
        push_cast; ring
      · have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-(a * s)) / (lam + a))
            (Real.exp (-(a * t)) * (-a) / (lam + a)) t := by
          simpa [mul_one] using (((hasDerivAt_id' t).const_mul a).neg.exp).div_const (lam + a)
        have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-(ϖ * s)) / (lam + ϖ))
            (Real.exp (-(ϖ * t)) * (-ϖ) / (lam + ϖ)) t := by
          simpa [mul_one] using (((hasDerivAt_id' t).const_mul ϖ).neg.exp).div_const (lam + ϖ)
        have hd3 := ((hd1.sub hd2).ofReal_comp).const_mul ((ϖ : ℂ) * c / ((ϖ - a : ℝ) : ℂ))
        refine hd3.congr_deriv ?_
        simp only [klam', impulseRegK']; push_cast; ring
    · intro q
      set Cs := C₁ * (1 + a) * N ^ 2 / (P * (lam + a))
      set Cf := C₂ * N ^ 2 / (lam + ϖ)
      have hcont : Continuous (fun t : ℝ => t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖)) := by
        have hcW : Continuous Wlam := by unfold Wlam impulseRegW; fun_prop
        have hck : Continuous klam := by unfold klam impulseRegK; fun_prop
        have hck' : Continuous klam' := by unfold klam' impulseRegK'; fun_prop
        fun_prop
      have hdom : IntegrableOn (fun t : ℝ =>
          Cs * (t ^ q * Real.exp (-(a * t))) + Cf * (t ^ q * Real.exp (-(ϖ * t)))) (Ioi 0) volume :=
        ((integrableOn_pow_mul_exp_neg_Ioi ha0 q).const_mul Cs).add
          ((integrableOn_pow_mul_exp_neg_Ioi hϖ0 q).const_mul Cf)
      have hle_pt : ∀ t ∈ Ioi (0 : ℝ),
          t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖) ≤
            Cs * (t ^ q * Real.exp (-(a * t))) + Cf * (t ^ q * Real.exp (-(ϖ * t))) := by
        intro t ht
        have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        have h1 := mul_le_mul_of_nonneg_left (hpt_lam t ht0) (by positivity : 0 ≤ t ^ q)
        calc t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖)
            ≤ t ^ q * ((C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
              (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ)) := h1
          _ = Cs * (t ^ q * Real.exp (-(a * t))) + Cf * (t ^ q * Real.exp (-(ϖ * t))) := by
              unfold Cs Cf; ring
      have hint : IntegrableOn (fun t : ℝ => t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖))
          (Ioi 0) volume := by
        refine hdom.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle_pt t ht
      refine ⟨hint, ?_⟩
      have hint_le : ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖) ≤
          Cs * ((q.factorial : ℝ) / a ^ (q + 1)) + Cf * ((q.factorial : ℝ) / ϖ ^ (q + 1)) := by
        calc ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖)
            ≤ ∫ t in Ioi (0 : ℝ),
                (Cs * (t ^ q * Real.exp (-(a * t))) + Cf * (t ^ q * Real.exp (-(ϖ * t)))) :=
              setIntegral_mono_on hint hdom measurableSet_Ioi hle_pt
          _ = (Cs * ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(a * t))) +
              (Cf * ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(ϖ * t))) := by
              rw [integral_add ((integrableOn_pow_mul_exp_neg_Ioi ha0 q).const_mul Cs)
                  ((integrableOn_pow_mul_exp_neg_Ioi hϖ0 q).const_mul Cf),
                integral_const_mul, integral_const_mul]
          _ = Cs * ((q.factorial : ℝ) / a ^ (q + 1)) + Cf * ((q.factorial : ℝ) / ϖ ^ (q + 1)) := by
              rw [gamma_moment ha0 q, gamma_moment hϖ0 q]
      have hslow : Cs * ((q.factorial : ℝ) / a ^ (q + 1)) ≤
          C₁ * (1 + a) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q * (lam + a)) := by
        have ha_pow : a ^ q ≤ a ^ (q + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
        calc Cs * ((q.factorial : ℝ) / a ^ (q + 1))
            ≤ Cs * ((q.factorial : ℝ) / a ^ q) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (by positivity) ha_pow) (by positivity)
          _ = C₁ * (1 + a) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q * (lam + a)) := by
              unfold Cs; field_simp
      have hfast : Cf * ((q.factorial : ℝ) / ϖ ^ (q + 1)) ≤
          (C₂ / c₁) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q * (lam + a)) := by
        have hϖ_pow : (c₁ * P) * a ^ q ≤ ϖ ^ (q + 1) := by
          rw [pow_succ']
          exact mul_le_mul hϖ1 (pow_le_pow_left₀ ha0.le (by linarith) q) (by positivity) (by positivity)
        have hden : (lam + a) * ((c₁ * P) * a ^ q) ≤ (lam + ϖ) * ϖ ^ (q + 1) :=
          mul_le_mul hla_le_hlϖ hϖ_pow (by positivity) (by positivity)
        calc Cf * ((q.factorial : ℝ) / ϖ ^ (q + 1))
            = C₂ * N ^ 2 * (q.factorial : ℝ) / ((lam + ϖ) * ϖ ^ (q + 1)) := by
              unfold Cf; field_simp
          _ ≤ C₂ * N ^ 2 * (q.factorial : ℝ) / ((lam + a) * ((c₁ * P) * a ^ q)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (C₂ / c₁) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q * (lam + a)) := by field_simp
      calc ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖)
          ≤ _ := hint_le
        _ ≤ _ := add_le_add hslow hfast
        _ = ((C₁ * (1 + a) + C₂ / c₁) * (q.factorial : ℝ) * N ^ 2) /
              (P * a ^ q * (lam + a)) := by ring

end ArtificialImpulse

/-! ### Part 2: Corollary `artificialv4:fullkernel` -/

section FullArtificialKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Norm bound for rank-one operator `ψ.smulRight x`. -/
lemma norm_smulRight_le' {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (ψ : U →L[ℂ] ℂ) (x : Y) :
    ‖ψ.smulRight x‖ ≤ ‖ψ‖ * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖ψ u‖ * ‖x‖ ≤ (‖ψ‖ * ‖u‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (ψ.le_opNorm u) (norm_nonneg x)
    _ = ‖ψ‖ * ‖x‖ * ‖u‖ := by ring

/-- Modulation by `e^{-i ω t}` preserves Bochner integrability on `ℝ`. -/
lemma integrable_fourier_mod {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {f : ℝ → F'} (ω : ℝ) (hf : Integrable f volume) :
    Integrable (fun t : ℝ => Complex.exp (-(ω * t * I)) • f t) volume := by
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(ω * t * I))‖ = 1 := fun t => by
    rw [show -(ω * t * I) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  exact hf.norm.mono'
    (((by fun_prop : Continuous fun t : ℝ => Complex.exp (-(ω * t * I))).aestronglyMeasurable).smul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => by rw [norm_smul, hnorm, one_mul])

/-- `MeasurableEmbedding` of the shear `(t, u) ↦ (t - u, u)` on `ℝ × ℝ`. -/
lemma measurableEmbedding_sub_prod :
    MeasurableEmbedding (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) :=
  (MeasurableEquiv.mk
    ⟨fun p : ℝ × ℝ => (p.1 - p.2, p.2), fun p : ℝ × ℝ => (p.1 + p.2, p.2),
      fun p => Prod.ext (by dsimp; ring) rfl, fun p => Prod.ext (by dsimp; ring) rfl⟩
    (show Measurable (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) by fun_prop)
    (show Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) by fun_prop)).measurableEmbedding

/-- `QuasiMeasurePreserving` of `(t, u) ↦ t - u` from `volume × (volume.restrict s)` to `volume`. -/
lemma qmp_sub_prod_restrict (s : Set ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2)
      ((volume : Measure ℝ).prod (volume.restrict s)) volume := by
  have hf : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  have h2 : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hle : (volume : Measure ℝ).prod (volume.restrict s) ≤
      (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  exact ⟨hf.aemeasurable,
    Measure.AbsolutelyContinuous.trans (Measure.map_mono hle hf).absolutelyContinuous
      h2.absolutelyContinuous⟩

/-- `QuasiMeasurePreserving` of `u ↦ t - u` from `volume.restrict s` to `volume`. -/
lemma qmp_sub_left_restrict (t : ℝ) (s : Set ℝ) :
    QuasiMeasurePreserving (fun u : ℝ => t - u) (volume.restrict s) volume := by
  have hsub : MeasurePreserving (fun u : ℝ => t - u) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hf : Measurable (fun u : ℝ => t - u) := by fun_prop
  exact ⟨hf.aemeasurable,
    Measure.AbsolutelyContinuous.trans (Measure.map_mono Measure.restrict_le_self hf).absolutelyContinuous
      hsub.quasiMeasurePreserving.absolutelyContinuous⟩

/-- Causal exponential filter convolution `(H_ϖ * K)(t) = ∫_{u > 0} ϖ e^{-ϖ u} K(t - u) du`. -/
noncomputable def causalExpConv (ϖ : ℝ) (K : ℝ → E) (t : ℝ) : E :=
  ∫ u in Ioi (0 : ℝ), ((ϖ * Real.exp (-(ϖ * u)) : ℝ) : ℂ) • K (t - u)

omit [CompleteSpace E] in
set_option maxHeartbeats 600000 in
/-- **Rate-change convolution moments** (used in `artificialv4:fullkernel` and `ambientkernelv4:theorem`). -/
theorem causal_exp_conv_moments {ϖ a c M₀ Mq : ℝ} {q : ℕ} {K : ℝ → E}
    (hϖ : 0 < ϖ) (hca0 : 0 ≤ c * a) (hca : c * a ≤ ϖ / 2)
    (hK_meas : AEStronglyMeasurable K volume)
    (hK0_int : Integrable (fun s : ℝ => Real.exp (c * a * |s|) * ‖K s‖) volume)
    (hKq_int : Integrable (fun s : ℝ => |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖) volume)
    (hM₀ : ∫ s : ℝ, Real.exp (c * a * |s|) * ‖K s‖ ≤ M₀)
    (hMq : ∫ s : ℝ, |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖ ≤ Mq) :
    AEStronglyMeasurable (causalExpConv ϖ K) volume ∧
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖ ≤
      (2 : ℝ) ^ (q + 1) * (Mq + (2 / ϖ) ^ q * (q.factorial : ℝ) * M₀) := by
  have hκ : 0 < ϖ - c * a := by linarith
  have hκ_ge : ϖ / 2 ≤ ϖ - c * a := by linarith
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hme_sub := measurableEmbedding_sub_prod
  have hsub_qmp := qmp_sub_prod_restrict (Ioi (0 : ℝ))
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => ((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) • K (p.1 - p.2))
      (volume.prod μ0) := by
    have hsc : AEStronglyMeasurable (fun p : ℝ × ℝ => ((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ))
        (volume.prod μ0) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => ((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ)).aestronglyMeasurable
    exact hsc.smul (hK_meas.comp_quasiMeasurePreserving hsub_qmp)
  have hconv_meas : AEStronglyMeasurable (causalExpConv ϖ K) volume :=
    hF_meas.integral_prod_right'
  set G : ℝ × ℝ → ℝ := fun p =>
    (2 : ℝ) ^ q * (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
      (p.2 ^ q * (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖) +
       (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖))
  have hG_int1 : Integrable (fun p : ℝ × ℝ =>
      (ϖ * (p.2 ^ q * Real.exp (-((ϖ - c * a) * p.2)))) *
      (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) (volume.prod μ0) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod μ0) (volume.prod μ0) :=
      measurePreserving_sub_prod volume μ0
    have hprod : Integrable (fun q' : ℝ × ℝ =>
        (Real.exp (c * a * |q'.1|) * ‖K q'.1‖) *
        (ϖ * (q'.2 ^ q * Real.exp (-((ϖ - c * a) * q'.2))))) (volume.prod μ0) :=
      hK0_int.mul_prod ((integrableOn_pow_mul_exp_neg_Ioi hκ q).const_mul ϖ)
    exact ((hmp.integrable_comp_emb hme_sub).mpr hprod).congr (Eventually.of_forall fun p => by dsimp; ring)
  have hG_int2 : Integrable (fun p : ℝ × ℝ =>
      (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
      (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) (volume.prod μ0) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod μ0) (volume.prod μ0) :=
      measurePreserving_sub_prod volume μ0
    have hprod : Integrable (fun q' : ℝ × ℝ =>
        (|q'.1| ^ q * Real.exp (c * a * |q'.1|) * ‖K q'.1‖) *
        (ϖ * Real.exp (-((ϖ - c * a) * q'.2)))) (volume.prod μ0) :=
      hKq_int.mul_prod ((exp_neg_mul_integrableOn_Ioi hκ).const_mul ϖ)
    exact ((hmp.integrable_comp_emb hme_sub).mpr hprod).congr (Eventually.of_forall fun p => by dsimp; ring)
  have hG_int : Integrable G (volume.prod μ0) := by
    have heq : G = fun p => (2 : ℝ) ^ q *
        ((ϖ * (p.2 ^ q * Real.exp (-((ϖ - c * a) * p.2)))) *
          (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖) +
         (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
          (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) := by
      funext p; unfold G; ring
    rw [heq]
    exact (hG_int1.add hG_int2).const_mul ((2 : ℝ) ^ q)
  have hG_int_right : Integrable (fun t : ℝ => ∫ u, G (t, u) ∂μ0) volume :=
    hG_int.integral_prod_left
  have hpt_le : ∀ᵐ t ∂volume,
      |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖ ≤ ∫ u, G (t, u) ∂μ0 := by
    filter_upwards [hG_int.prod_right_ae] with t hGt
    have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
    have h1 : ‖causalExpConv ϖ K t‖ ≤
        ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : |t| ^ q * Real.exp (c * a * |t|) *
        ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ =
        ∫ u, |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ∂μ0 := by
      rw [← integral_const_mul]
    have h3 : ∀ u ∈ Ioi (0 : ℝ),
        |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤ G (t, u) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
      have hpow : |t| ^ q ≤ (2 : ℝ) ^ q * (u ^ q + |t - u| ^ q) := by
        have := abs_add_pow_le u (t - u) q
        rw [add_sub_cancel, abs_of_nonneg hu0] at this; exact this
      have hexp : Real.exp (c * a * |t|) * Real.exp (-(ϖ * u)) ≤
          Real.exp (-((ϖ - c * a) * u)) * Real.exp (c * a * |t - u|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htri : |t| ≤ u + |t - u| := by
          have := abs_add_le u (t - u)
          rw [add_sub_cancel, abs_of_nonneg hu0] at this; exact this
        have := mul_le_mul_of_nonneg_left htri hca0
        linarith
      calc |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
          = ϖ * |t| ^ q * (Real.exp (c * a * |t|) * Real.exp (-(ϖ * u))) * ‖K (t - u)‖ := by ring
        _ ≤ ϖ * ((2 : ℝ) ^ q * (u ^ q + |t - u| ^ q)) *
            (Real.exp (-((ϖ - c * a) * u)) * Real.exp (c * a * |t - u|)) * ‖K (t - u)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow hϖ.le) hexp (by positivity) (by positivity))
              (norm_nonneg _)
        _ = G (t, u) := by unfold G; ring
    have hmeas_lhs : AEStronglyMeasurable (fun u =>
        |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)) μ0 := by
      have hKt : AEStronglyMeasurable (fun u : ℝ => K (t - u)) μ0 :=
        hK_meas.comp_quasiMeasurePreserving (qmp_sub_left_restrict t (Ioi 0))
      exact (((by fun_prop : Continuous fun u : ℝ =>
        |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)))).aestronglyMeasurable).mul
        hKt.norm).congr (Eventually.of_forall fun u => by simp only [Pi.mul_apply]; ring)
    have hint_lhs : Integrable (fun u =>
        |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)) μ0 := by
      refine hGt.mono' hmeas_lhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact h3 u hu
    calc |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖
        ≤ |t| ^ q * Real.exp (c * a * |t|) *
            ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ :=
          mul_le_mul_of_nonneg_left h1 hwt0
      _ = ∫ u, |t| ^ q * Real.exp (c * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ∂μ0 := h2
      _ ≤ ∫ u, G (t, u) ∂μ0 := integral_mono_ae hint_lhs hGt
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact h3 u hu)
  have hmeas_out : AEStronglyMeasurable
      (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖) volume :=
    ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
      hconv_meas.norm
  have hint_out : Integrable
      (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖) volume := by
    refine hG_int_right.mono' hmeas_out ?_
    filter_upwards [hpt_le] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact ht
  refine ⟨hconv_meas, hint_out, ?_⟩
  have hFub : ∫ t : ℝ, ∫ u, G (t, u) ∂μ0 = ∫ p, G p ∂(volume.prod μ0) :=
    (integral_prod G hG_int).symm
  have hI1 : ∫ p, (ϖ * (p.2 ^ q * Real.exp (-((ϖ - c * a) * p.2)))) *
      (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖) ∂(volume.prod μ0) =
      (ϖ * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1))) *
      (∫ s : ℝ, Real.exp (c * a * |s|) * ‖K s‖) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod μ0) (volume.prod μ0) :=
      measurePreserving_sub_prod volume μ0
    have h1 := hmp.integral_comp hme_sub (fun q' : ℝ × ℝ =>
      (Real.exp (c * a * |q'.1|) * ‖K q'.1‖) *
      (ϖ * (q'.2 ^ q * Real.exp (-((ϖ - c * a) * q'.2)))))
    have h2 : (fun p : ℝ × ℝ => (ϖ * (p.2 ^ q * Real.exp (-((ϖ - c * a) * p.2)))) *
        (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) =
        fun p : ℝ × ℝ => (Real.exp (c * a * |(p.1 - p.2, p.2).1|) * ‖K (p.1 - p.2, p.2).1‖) *
          (ϖ * ((p.1 - p.2, p.2).2 ^ q * Real.exp (-((ϖ - c * a) * (p.1 - p.2, p.2).2)))) := by
      funext p; dsimp; ring
    rw [h2, h1, integral_prod_mul (f := fun s : ℝ => Real.exp (c * a * |s|) * ‖K s‖)
        (g := fun u : ℝ => ϖ * (u ^ q * Real.exp (-((ϖ - c * a) * u)))),
      integral_const_mul, gamma_moment hκ q, mul_comm]
  have hI2 : ∫ p, (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
      (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖) ∂(volume.prod μ0) =
      (ϖ / (ϖ - c * a)) *
      (∫ s : ℝ, |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod μ0) (volume.prod μ0) :=
      measurePreserving_sub_prod volume μ0
    have h1 := hmp.integral_comp hme_sub (fun q' : ℝ × ℝ =>
      (|q'.1| ^ q * Real.exp (c * a * |q'.1|) * ‖K q'.1‖) *
      (ϖ * Real.exp (-((ϖ - c * a) * q'.2))))
    have h2 : (fun p : ℝ × ℝ => (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
        (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) =
        fun p : ℝ × ℝ => (|(p.1 - p.2, p.2).1| ^ q * Real.exp (c * a * |(p.1 - p.2, p.2).1|) *
          ‖K (p.1 - p.2, p.2).1‖) * (ϖ * Real.exp (-((ϖ - c * a) * (p.1 - p.2, p.2).2))) := by
      funext p; dsimp; ring
    have h0 := gamma_moment hκ 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
    rw [h2, h1, integral_prod_mul (f := fun s : ℝ => |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖)
        (g := fun u : ℝ => ϖ * Real.exp (-((ϖ - c * a) * u))),
      integral_const_mul, h0, mul_comm]
    ring
  have hG_eval : ∫ p, G p ∂(volume.prod μ0) =
      (2 : ℝ) ^ q *
        ((ϖ * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1))) *
          (∫ s : ℝ, Real.exp (c * a * |s|) * ‖K s‖) +
         (ϖ / (ϖ - c * a)) *
          (∫ s : ℝ, |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖)) := by
    have heq : G = fun p => (2 : ℝ) ^ q *
        ((ϖ * (p.2 ^ q * Real.exp (-((ϖ - c * a) * p.2)))) *
          (Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖) +
         (ϖ * Real.exp (-((ϖ - c * a) * p.2))) *
          (|p.1 - p.2| ^ q * Real.exp (c * a * |p.1 - p.2|) * ‖K (p.1 - p.2)‖)) := by
      funext p; unfold G; ring
    rw [heq, integral_const_mul, integral_add hG_int1 hG_int2, hI1, hI2]
  have hrat0 : ϖ / (ϖ - c * a) ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
  have hratq : ϖ * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
      2 * (2 / ϖ) ^ q * (q.factorial : ℝ) := by
    rw [pow_succ']
    have h1' : (ϖ / 2) ^ q ≤ (ϖ - c * a) ^ q := pow_le_pow_left₀ (by positivity) hκ_ge q
    have h2' : (ϖ / 2) * (ϖ / 2) ^ q ≤ (ϖ - c * a) * (ϖ - c * a) ^ q :=
      mul_le_mul hκ_ge h1' (by positivity) hκ.le
    calc ϖ * ((q.factorial : ℝ) / ((ϖ - c * a) * (ϖ - c * a) ^ q))
        ≤ ϖ * ((q.factorial : ℝ) / ((ϖ / 2) * (ϖ / 2) ^ q)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h2') hϖ.le
      _ = 2 * (2 / ϖ) ^ q * (q.factorial : ℝ) := by
          rw [div_pow, div_pow]; field_simp
  have hI0_nn : 0 ≤ ∫ s : ℝ, Real.exp (c * a * |s|) * ‖K s‖ :=
    integral_nonneg fun _ => by positivity
  have hIq_nn : 0 ≤ ∫ s : ℝ, |s| ^ q * Real.exp (c * a * |s|) * ‖K s‖ :=
    integral_nonneg fun _ => by positivity
  calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ K t‖
      ≤ ∫ t : ℝ, ∫ u, G (t, u) ∂μ0 := integral_mono_ae hint_out hG_int_right hpt_le
    _ = ∫ p, G p ∂(volume.prod μ0) := hFub
    _ = _ := hG_eval
    _ ≤ (2 : ℝ) ^ q * (2 * (2 / ϖ) ^ q * (q.factorial : ℝ) * M₀ + 2 * Mq) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hratq hM₀ hI0_nn (by positivity))
            (mul_le_mul hrat0 hMq hIq_nn (by norm_num)))
          (by positivity)
    _ = (2 : ℝ) ^ (q + 1) * (Mq + (2 / ϖ) ^ q * (q.factorial : ℝ) * M₀) := by
        rw [pow_succ]; ring

omit [CompleteSpace E] in
set_option maxHeartbeats 600000 in
/-- **Rate-change convolution pointwise bound** (paper lines 17694–17704). -/
theorem causal_exp_conv_pointwise {ϖ a b D D₁ : ℝ} {K : ℝ → E}
    (hϖ : 0 < ϖ) (hba0 : 0 ≤ b * a) (hba : b * a ≤ ϖ / 4) (hD : 0 ≤ D)
    (hK_int : Integrable K volume)
    (hK_L1 : ∫ s : ℝ, ‖K s‖ ≤ D₁)
    (hK_pt : ∀ s : ℝ, s ≠ 0 → |s| * Real.exp (b * a * |s|) * ‖K s‖ ≤ D)
    {t : ℝ} (ht : t ≠ 0) :
    |t| * Real.exp (b * a * |t|) * ‖causalExpConv ϖ K t‖ ≤ 4 * D + 4 * D₁ := by
  have hD₁ : 0 ≤ D₁ := (integral_nonneg fun _ => norm_nonneg _).trans hK_L1
  have hK_shift : Integrable (fun u : ℝ => ‖K (t - u)‖) volume :=
    ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding).mpr hK_int.norm
  have h1 : ‖causalExpConv ϖ K t‖ ≤
      ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
  have hint_prod : IntegrableOn (fun u : ℝ => ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) (Ioi 0) volume := by
    refine (hK_shift.integrableOn.const_mul ϖ).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun u : ℝ => ϖ * Real.exp (-(ϖ * u))).aestronglyMeasurable).mul
        hK_shift.integrableOn.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
      rw [Real.norm_of_nonneg (by positivity)]
      have he : Real.exp (-(ϖ * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ ≤ ϖ * 1 * ‖K (t - u)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hϖ.le) (norm_nonneg _)
        _ = ϖ * ‖K (t - u)‖ := by ring
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hdom : IntegrableOn (fun u : ℝ => (ϖ * D) * Real.exp (-(ϖ * u))) (Ioi 0) volume :=
      (exp_neg_mul_integrableOn_Ioi hϖ).const_mul (ϖ * D)
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤
          (ϖ * D) * Real.exp (-(ϖ * u)) := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have htu_neg : t - u < 0 := by linarith
      have habs_tu : |t - u| = |t| + u := by
        rw [abs_of_neg htu_neg, abs_of_neg ht_neg]; ring
      have hge : |t| * Real.exp (b * a * |t|) ≤ |t - u| * Real.exp (b * a * |t - u|) := by
        rw [habs_tu]
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (by linarith [abs_nonneg t])
      have h2 : |t| * Real.exp (b * a * |t|) * ‖K (t - u)‖ ≤ D :=
        (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans (hK_pt (t - u) htu_neg.ne)
      calc |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
          = (|t| * Real.exp (b * a * |t|) * ‖K (t - u)‖) * (ϖ * Real.exp (-(ϖ * u))) := by ring
        _ ≤ D * (ϖ * Real.exp (-(ϖ * u))) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ϖ * D) * Real.exp (-(ϖ * u)) := by ring
    have h0 := gamma_moment hϖ 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
    calc |t| * Real.exp (b * a * |t|) * ‖causalExpConv ϖ K t‖
        ≤ |t| * Real.exp (b * a * |t|) *
            ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ :=
          mul_le_mul_of_nonneg_left h1 hwt0
      _ = ∫ u in Ioi (0 : ℝ),
            |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) := by
          rw [← integral_const_mul]
      _ ≤ ∫ u in Ioi (0 : ℝ), (ϖ * D) * Real.exp (-(ϖ * u)) :=
          setIntegral_mono_on (hint_prod.const_mul _) hdom measurableSet_Ioi hpt
      _ = (ϖ * D) * (1 / ϖ) := by rw [integral_const_mul, h0]
      _ = D := by field_simp
      _ ≤ 4 * D + 4 * D₁ := by linarith
  · have hsplit : Ioi (0 : ℝ) = Ioc 0 (t / 2) ∪ Ioi (t / 2) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (t / 2)) (Ioi (t / 2)) := Ioc_disjoint_Ioi_same
    have hint_all : IntegrableOn (fun u : ℝ =>
        |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)) (Ioi 0) volume :=
      hint_prod.const_mul (|t| * Real.exp (b * a * |t|))
    have h_union : ∫ u in Ioi (0 : ℝ),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) =
        (∫ u in Ioc 0 (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)) +
        (∫ u in Ioi (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)) := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (IntegrableOn.mono_set hint_all (by rw [hsplit]; exact subset_union_left))
        (IntegrableOn.mono_set hint_all (by rw [hsplit]; exact subset_union_right))]
    have hκ : 0 < ϖ - b * a := by linarith
    have hdom_all : IntegrableOn (fun u : ℝ => (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u))) (Ioi 0) volume :=
      (exp_neg_mul_integrableOn_Ioi hκ).const_mul (2 * ϖ * D)
    have hpart1 : ∫ u in Ioc 0 (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤ 4 * D := by
      have hdom1 : IntegrableOn (fun u : ℝ => (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u)))
          (Ioc 0 (t / 2)) volume :=
        IntegrableOn.mono_set hdom_all Ioc_subset_Ioi_self
      have hpt1 : ∀ u ∈ Ioc (0 : ℝ) (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤
            (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u)) := by
        intro u hu
        have htu_pos : 0 < t - u := by linarith [hu.2]
        have hK_bd := hK_pt (t - u) htu_pos.ne'
        rw [abs_of_pos htu_pos] at hK_bd
        rw [abs_of_pos ht_pos]
        have ht_le : t ≤ 2 * (t - u) := by linarith [hu.2]
        have hexp : Real.exp (b * a * t) * Real.exp (-(ϖ * u)) =
            Real.exp (b * a * (t - u)) * Real.exp (-((ϖ - b * a) * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc t * Real.exp (b * a * t) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
            = ϖ * t * (Real.exp (b * a * t) * Real.exp (-(ϖ * u))) * ‖K (t - u)‖ := by ring
          _ = ϖ * t * (Real.exp (b * a * (t - u)) * Real.exp (-((ϖ - b * a) * u))) * ‖K (t - u)‖ := by
              rw [hexp]
          _ ≤ ϖ * (2 * (t - u)) * (Real.exp (b * a * (t - u)) * Real.exp (-((ϖ - b * a) * u))) *
                ‖K (t - u)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hϖ.le) (by positivity))
                (norm_nonneg _)
          _ = (2 * ϖ) * ((t - u) * Real.exp (b * a * (t - u)) * ‖K (t - u)‖) *
                Real.exp (-((ϖ - b * a) * u)) := by ring
          _ ≤ (2 * ϖ) * D * Real.exp (-((ϖ - b * a) * u)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK_bd (by positivity)) (Real.exp_pos _).le
          _ = (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u)) := by ring
      have h0 := gamma_moment hκ 0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
      calc ∫ u in Ioc 0 (t / 2),
            |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
          ≤ ∫ u in Ioc 0 (t / 2), (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u)) :=
            setIntegral_mono_on (IntegrableOn.mono_set hint_all Ioc_subset_Ioi_self) hdom1
              measurableSet_Ioc hpt1
        _ ≤ ∫ u in Ioi (0 : ℝ), (2 * ϖ * D) * Real.exp (-((ϖ - b * a) * u)) :=
            setIntegral_mono_set hdom_all
              (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall fun _ hu => hu.1)
        _ = (2 * ϖ * D) * (1 / (ϖ - b * a)) := by rw [integral_const_mul, h0]
        _ = (2 * (ϖ / (ϖ - b * a))) * D := by ring
        _ ≤ 4 * D := by
            have hrat : ϖ / (ϖ - b * a) ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
            nlinarith
    have hpart2 : ∫ u in Ioi (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤ 4 * D₁ := by
      have hdom2 : IntegrableOn (fun u : ℝ => 4 * ‖K (t - u)‖) (Ioi (t / 2)) volume :=
        (hK_shift.const_mul 4).integrableOn
      have hpt2 : ∀ u ∈ Ioi (t / 2),
          |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) ≤
            4 * ‖K (t - u)‖ := by
        intro u hu
        rw [abs_of_pos ht_pos]
        have hu_ge : t / 2 ≤ u := le_of_lt (mem_Ioi.mp hu)
        have hexp : Real.exp (b * a * t) * Real.exp (-(ϖ * u)) ≤ Real.exp (-((ϖ / 4) * t)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : ϖ * (t / 2) ≤ ϖ * u := mul_le_mul_of_nonneg_left hu_ge hϖ.le
          nlinarith
        have hfac : t * ϖ * Real.exp (-((ϖ / 4) * t)) ≤ 4 := by
          have h1' := pow_exp_le_factorial ht_pos.le (by positivity : 0 < ϖ / 4) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
          calc t * ϖ * Real.exp (-((ϖ / 4) * t))
              = ϖ * (t * Real.exp (-((ϖ / 4) * t))) := by ring
            _ ≤ ϖ * (1 / (ϖ / 4)) := mul_le_mul_of_nonneg_left h1' hϖ.le
            _ = 4 := by field_simp
        calc t * Real.exp (b * a * t) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
            = t * ϖ * (Real.exp (b * a * t) * Real.exp (-(ϖ * u))) * ‖K (t - u)‖ := by ring
          _ ≤ (t * ϖ * Real.exp (-((ϖ / 4) * t))) * ‖K (t - u)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
          _ ≤ 4 * ‖K (t - u)‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      have hK_shift_int : ∫ u : ℝ, ‖K (t - u)‖ = ∫ s : ℝ, ‖K s‖ :=
        (Measure.measurePreserving_sub_left volume t).integral_comp
          (MeasurableEquiv.subLeft t).measurableEmbedding (fun s => ‖K s‖)
      calc ∫ u in Ioi (t / 2),
            |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖)
          ≤ ∫ u in Ioi (t / 2), 4 * ‖K (t - u)‖ :=
            setIntegral_mono_on (IntegrableOn.mono_set hint_all (Ioi_subset_Ioi (by linarith)))
              hdom2 measurableSet_Ioi hpt2
        _ ≤ ∫ u : ℝ, 4 * ‖K (t - u)‖ :=
            setIntegral_le_integral (hK_shift.const_mul 4)
              (Eventually.of_forall fun _ => by positivity)
        _ = 4 * ∫ s : ℝ, ‖K s‖ := by rw [integral_const_mul, hK_shift_int]
        _ ≤ 4 * D₁ := mul_le_mul_of_nonneg_left hK_L1 (by norm_num)
    calc |t| * Real.exp (b * a * |t|) * ‖causalExpConv ϖ K t‖
        ≤ |t| * Real.exp (b * a * |t|) *
            ∫ u in Ioi (0 : ℝ), ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖ :=
          mul_le_mul_of_nonneg_left h1 hwt0
      _ = ∫ u in Ioi (0 : ℝ),
            |t| * Real.exp (b * a * |t|) * (ϖ * Real.exp (-(ϖ * u)) * ‖K (t - u)‖) := by
          rw [← integral_const_mul]
      _ = _ := h_union
      _ ≤ 4 * D + 4 * D₁ := add_le_add hpart1 hpart2

/-- Fourier transform of `causalExpConv ϖ K` on `i ℝ`. -/
lemma fourier_causalExpConv {ϖ : ℝ} {K : ℝ → E} (hϖ : 0 < ϖ)
    (hK : Integrable K volume) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-(ω * t * I)) • causalExpConv ϖ K t =
      ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) • ∫ s : ℝ, Complex.exp (-(ω * s * I)) • K s := by
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod μ0) (volume.prod μ0) :=
    measurePreserving_sub_prod volume μ0
  have hme := measurableEmbedding_sub_prod
  have hF_int : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-(ω * p.1 * I)) •
        (((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) • K (p.1 - p.2))) (volume.prod μ0) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (ϖ * Real.exp (-(ϖ * p.2))) * ‖K (p.1 - p.2)‖) (volume.prod μ0) := by
      have h1 : Integrable (fun q' : ℝ × ℝ =>
          ‖K q'.1‖ * (ϖ * Real.exp (-(ϖ * q'.2)))) (volume.prod μ0) :=
        hK.norm.mul_prod ((exp_neg_mul_integrableOn_Ioi hϖ).const_mul ϖ)
      exact ((hmp.integrable_comp_emb hme).mpr h1).congr (Eventually.of_forall fun p => by dsimp; ring)
    have hsub_qmp := qmp_sub_prod_restrict (Ioi (0 : ℝ))
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (-(ω * p.1 * I)) •
          (((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) • K (p.1 - p.2))) (volume.prod μ0) := by
      have hsc : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(ω * p.1 * I)) * ((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) := by fun_prop
      exact (hsc.aestronglyMeasurable.smul (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hsub_qmp)).congr
        (Eventually.of_forall fun p => (smul_smul _ _ _).symm)
    refine hdom.mono' hmeas ?_
    filter_upwards with p
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have he1 : ‖Complex.exp (-(ω * p.1 * I))‖ = 1 := by
      rw [show -(ω * p.1 * I) = ((-(ω * p.1) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [he1, one_mul]
  have h1 : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • causalExpConv ϖ K t =
      ∫ p : ℝ × ℝ, Complex.exp (-(ω * p.1 * I)) •
        (((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) • K (p.1 - p.2)) ∂(volume.prod μ0) := by
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [causalExpConv]
    rw [← integral_smul]
  rw [h1]
  have hrewrite : (fun p : ℝ × ℝ => Complex.exp (-(ω * p.1 * I)) •
        (((ϖ * Real.exp (-(ϖ * p.2)) : ℝ) : ℂ) • K (p.1 - p.2))) =
      fun p : ℝ × ℝ =>
        ((ϖ : ℂ) * Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * ((p.1 - p.2, p.2).2 : ℂ)))) •
          (Complex.exp (-(ω * (p.1 - p.2, p.2).1 * I)) • K (p.1 - p.2, p.2).1) := by
    funext p
    dsimp only
    rw [smul_smul, smul_smul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc,
      mul_comm (Complex.exp _) (ϖ : ℂ), mul_assoc, mul_assoc (ϖ : ℂ),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrewrite, hmp.integral_comp hme (fun q' : ℝ × ℝ =>
      ((ϖ : ℂ) * Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * (q'.2 : ℂ)))) •
        (Complex.exp (-(ω * q'.1 * I)) • K q'.1))]
  have hF2 : Integrable (fun q' : ℝ × ℝ =>
      ((ϖ : ℂ) * Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * (q'.2 : ℂ)))) •
        (Complex.exp (-(ω * q'.1 * I)) • K q'.1)) (volume.prod μ0) := by
    rw [hrewrite] at hF_int
    exact (hmp.integrable_comp_emb hme).mp hF_int
  rw [integral_prod_symm _ hF2]
  have hinner : ∀ u : ℝ,
      ∫ s : ℝ, ((ϖ : ℂ) * Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * (u : ℂ)))) •
        (Complex.exp (-(ω * s * I)) • K s) =
      ((ϖ : ℂ) * Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * (u : ℂ)))) •
        ∫ s : ℝ, Complex.exp (-(ω * s * I)) • K s := fun u => integral_smul _ _
  simp_rw [hinner]
  rw [integral_smul_const]
  congr 1
  rw [integral_const_mul]
  have hre : (-((ϖ : ℂ) + (ω : ℂ) * I)).re < 0 := by simp [hϖ]
  have hfun : (fun u : ℝ => Complex.exp (-(((ϖ : ℂ) + (ω : ℂ) * I) * (u : ℂ)))) =
      fun u : ℝ => Complex.exp (-((ϖ : ℂ) + (ω : ℂ) * I) * (u : ℂ)) := by
    funext u; congr 1; ring
  rw [hfun, integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne' : (ϖ : ℂ) + (ω : ℂ) * I ≠ 0 := by rwa [add_comm]
  field_simp [hne, hne']
  ring

section FullArtDefs

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private lemma aesm_mul_norm {F' : Type*} [NormedAddCommGroup F']
    {w : ℝ → ℝ} {f : ℝ → F'}
    (hw : AEStronglyMeasurable w volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun t : ℝ => w t * ‖f t‖) volume :=
  hw.mul hf.norm

private noncomputable def fullArtDeltaK (P ϖ : ℝ) (v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  ((((ϖ - P : ℝ) : ℂ) / (P : ℂ)) / (ϖ : ℂ)) • causalExpConv ϖ v_P t

private noncomputable def fullArtDeltaV (P ϖ : ℝ) (v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  (((ϖ - P : ℝ) : ℂ) / (P : ℂ)) • (v_P t - causalExpConv ϖ v_P t)

private noncomputable def fullArtDeltaW (P ϖ : ℝ) (Fa : Y) (v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) :
    U →L[ℂ] Y :=
  -((fullArtDeltaK P ϖ v_P t).smulRight Fa)

private noncomputable def fullArtWcen (ϖ a : ℝ) (Fa : Y) (χ : Fin 2 → Y) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] Y :=
  if 0 ≤ t then ∑ i : Fin 2, (ψ i).smulRight (impulseW ϖ a (cc i) (χ i) Fa t) else 0

private noncomputable def fullArtKcen (ϖ a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  if 0 ≤ t then ∑ i : Fin 2, (impulseK ϖ a (cc i) t) • ψ i else 0

private noncomputable def fullArtVcen (ϖ a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  if 0 ≤ t then ∑ i : Fin 2, (impulseK' ϖ a (cc i) t) • ψ i else 0

private noncomputable def fullArtPincen (a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, cc i • ψ i else 0

private noncomputable def fullArtW (P ϖ a : ℝ) (Fa : Y) (χ : Fin 2 → Y) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (W_P : ℝ → U →L[ℂ] Y) (v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] Y :=
  W_P t + fullArtDeltaW P ϖ Fa v_P t + fullArtWcen ϖ a Fa χ cc ψ t

private noncomputable def fullArtK (P ϖ a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (k_P v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  k_P t + fullArtDeltaK P ϖ v_P t + fullArtKcen ϖ a cc ψ t

private noncomputable def fullArtV (P ϖ a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (v_P : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  v_P t + fullArtDeltaV P ϖ v_P t + fullArtVcen ϖ a cc ψ t

private noncomputable def fullArtPin (a : ℝ) (cc : Fin 2 → ℂ)
    (ψ : Fin 2 → U →L[ℂ] ℂ) (K_pinQ : ℝ → U →L[ℂ] ℂ) (t : ℝ) : U →L[ℂ] ℂ :=
  K_pinQ t + fullArtPincen a cc ψ t

omit [CompleteSpace U] [CompleteSpace Y] in
private lemma fullArt_cen_integrable
    {a ϖ : ℝ} (ha0 : 0 < a) (hϖ0 : 0 < ϖ) (hne : ϖ - a ≠ 0)
    {Fa : Y} (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa) :
    Integrable (fullArtWcen ϖ a Fa χ cc ψ) volume ∧
    Integrable (fullArtKcen ϖ a cc ψ) volume ∧
    Integrable (fullArtVcen ϖ a cc ψ) volume ∧
    Integrable (fullArtPincen a cc ψ) volume := by
  have hk : Integrable (fullArtKcen ϖ a cc ψ) volume := by
    have heq : fullArtKcen ϖ a cc ψ = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtKcen, ht, ↓reduceIte, impulseK]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · simp [fullArtKcen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact ((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul hϖ0 _)).add
      ((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul hϖ0 _))
  have hv : Integrable (fullArtVcen ϖ a cc ψ) volume := by
    have heq : fullArtVcen ϖ a cc ψ = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtVcen, ht, ↓reduceIte, impulseK']
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · simp [fullArtVcen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact ((integrable_indicator_exp_neg_smul hϖ0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
      ((integrable_indicator_exp_neg_smul hϖ0 _).add (integrable_indicator_exp_neg_smul ha0 _))
  have hW : Integrable (fullArtWcen ϖ a Fa χ cc ψ) volume := by
    have heq : fullArtWcen ϖ a Fa χ cc ψ = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ((ψ i).smulRight (φ i)) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtWcen, ht, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hWid : ((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa =
            impulseW ϖ a (cc i) (χ i) Fa t := by
          rw [hsplit i]; exact impulse_W_identity_complex (χ i) Fa (cc i) hne
        rw [← hWid]
        ext u
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
          smul_sub, smul_neg, smul_smul]
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [fullArtWcen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _)).add
      (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _))
  exact ⟨hW, hk, hv, integrable_indicator_exp_neg_smul ha0 _⟩

omit [CompleteSpace U] in
set_option maxHeartbeats 600000 in
private lemma fullArt_fourier
    {a P ϖ : ℝ} (ha0 : 0 < a) (hϖ0 : 0 < ϖ) (hne : ϖ - a ≠ 0)
    {Fa : Y} (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (W_P : ℝ → U →L[ℂ] Y) (k_P v_P K_pinQ : ℝ → U →L[ℂ] ℂ)
    (hW_int : Integrable W_P volume) (hk_int : Integrable k_P volume)
    (hv_int : Integrable v_P volume) (hHv_int : Integrable (causalExpConv ϖ v_P) volume)
    (hpin_int : Integrable K_pinQ volume) (ω : ℝ) :
    let α : ℂ := ((ϖ - P : ℝ) : ℂ) / (P : ℂ)
    let fv : U →L[ℂ] ℂ := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • v_P s
    let fk : U →L[ℂ] ℂ := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • k_P s
    let fW : U →L[ℂ] Y := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • W_P s
    let fϖ : ℂ := (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))
    let Δk : U →L[ℂ] ℂ := (α / (ϖ : ℂ) * fϖ) • fv
    (∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtK P ϖ a cc ψ k_P v_P t) =
      fk + Δk + ∑ i : Fin 2, ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i) ∧
    (∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtV P ϖ a cc ψ v_P t) =
      fv + (α * (1 - fϖ)) • fv +
        ∑ i : Fin 2, ((((ω : ℂ) * I * fϖ * cc i) / ((ω : ℂ) * I + (a : ℂ))) • ψ i) ∧
    (∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtW P ϖ a Fa χ cc ψ W_P v_P t) =
      fW - (Δk.smulRight Fa) +
        ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i)) -
          ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa)) ∧
    (∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtPin a cc ψ K_pinQ t) =
      (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_pinQ t) +
        ∑ i : Fin 2, ((cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i) := by
  have hne_a : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hne_ϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
  obtain ⟨hWcen_int, hkcen_int, hvcen_int, hpincen_int⟩ :=
    fullArt_cen_integrable ha0 hϖ0 hne φ χ cc ψ hsplit
  set α : ℂ := ((ϖ - P : ℝ) : ℂ) / (P : ℂ)
  have hΔk_int : Integrable (fullArtDeltaK P ϖ v_P) volume := hHv_int.smul (α / (ϖ : ℂ))
  have hΔv_int : Integrable (fullArtDeltaV P ϖ v_P) volume := (hv_int.sub hHv_int).smul α
  have hΔW_int : Integrable (fullArtDeltaW P ϖ Fa v_P) volume := by
    have h2 : fullArtDeltaW P ϖ Fa v_P =
        fun t => -(((ContinuousLinearMap.smulRightL ℂ U Y).flip Fa) (fullArtDeltaK P ϖ v_P t)) := rfl
    rw [h2]
    exact (((ContinuousLinearMap.smulRightL ℂ U Y).flip Fa).integrable_comp hΔk_int).neg
  have hF_Hv := fourier_causalExpConv hϖ0 hv_int ω
  have hF_Δk : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtDeltaK P ϖ v_P t =
      (α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)))) •
        ∫ s : ℝ, Complex.exp (-(ω * s * I)) • v_P s := by
    have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtDeltaK P ϖ v_P t) =
        fun t : ℝ => (α / (ϖ : ℂ)) • (Complex.exp (-(ω * t * I)) • causalExpConv ϖ v_P t) := by
      funext t; simp only [fullArtDeltaK, α]; rw [smul_comm]
    rw [h1, integral_smul, hF_Hv, smul_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Fourier of `fullArtK`
    have hsplit_k : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtK P ϖ a cc ψ k_P v_P t) =
        fun t : ℝ => (Complex.exp (-(ω * t * I)) • k_P t +
          Complex.exp (-(ω * t * I)) • fullArtDeltaK P ϖ v_P t) +
          Complex.exp (-(ω * t * I)) • fullArtKcen ϖ a cc ψ t := by
      funext t; simp only [fullArtK, smul_add]
    have hk12 : Integrable (fun t : ℝ => Complex.exp (-(ω * t * I)) • k_P t +
        Complex.exp (-(ω * t * I)) • fullArtDeltaK P ϖ v_P t) volume :=
      (integrable_fourier_mod ω hk_int).add (integrable_fourier_mod ω hΔk_int)
    rw [hsplit_k, integral_add hk12 (integrable_fourier_mod ω hkcen_int),
      integral_add (integrable_fourier_mod ω hk_int) (integrable_fourier_mod ω hΔk_int), hF_Δk]
    congr 1
    have hkc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtKcen ϖ a cc ψ t) =
        fun t : ℝ => ∑ i : Fin 2,
          (Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtKcen, ht, ↓reduceIte, impulseK, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · ext u; simp [fullArtKcen, ht]
    rw [hkc_eq]; simp only [Fin.sum_univ_two]
    have hKi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) volume := fun i =>
      (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
    rw [integral_add (hKi 0) (hKi 1)]
    congr 1 <;> (
      rw [integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
        fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul hϖ0 ω _]
      ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring)
  · -- Fourier of `fullArtV`
    have hsplit_v : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtV P ϖ a cc ψ v_P t) =
        fun t : ℝ => (Complex.exp (-(ω * t * I)) • v_P t +
          Complex.exp (-(ω * t * I)) • fullArtDeltaV P ϖ v_P t) +
          Complex.exp (-(ω * t * I)) • fullArtVcen ϖ a cc ψ t := by
      funext t; simp only [fullArtV, smul_add]
    have hv12 : Integrable (fun t : ℝ => Complex.exp (-(ω * t * I)) • v_P t +
        Complex.exp (-(ω * t * I)) • fullArtDeltaV P ϖ v_P t) volume :=
      (integrable_fourier_mod ω hv_int).add (integrable_fourier_mod ω hΔv_int)
    rw [hsplit_v, integral_add hv12 (integrable_fourier_mod ω hvcen_int),
      integral_add (integrable_fourier_mod ω hv_int) (integrable_fourier_mod ω hΔv_int)]
    have hF_Δv' : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtDeltaV P ϖ v_P t =
        (α * (1 - (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)))) •
          ∫ s : ℝ, Complex.exp (-(ω * s * I)) • v_P s := by
      have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtDeltaV P ϖ v_P t) =
          fun t : ℝ => α • (Complex.exp (-(ω * t * I)) • v_P t -
            Complex.exp (-(ω * t * I)) • causalExpConv ϖ v_P t) := by
        funext t
        ext u
        simp only [fullArtDeltaV, α, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [h1, integral_smul, integral_sub (integrable_fourier_mod ω hv_int)
        (integrable_fourier_mod ω hHv_int), hF_Hv]
      rw [show ∀ (x : U →L[ℂ] ℂ) (c' : ℂ), x - c' • x = (1 - c') • x from fun x c' => by
        ext u; simp only [sub_apply, smul_apply, smul_eq_mul]; ring, smul_smul]
    rw [hF_Δv']
    congr 1
    have hvc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtVcen ϖ a cc ψ t) =
        fun t : ℝ => ∑ i : Fin 2,
          (Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtVcen, ht, ↓reduceIte, impulseK', Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · ext u; simp [fullArtVcen, ht]
    rw [hvc_eq]; simp only [Fin.sum_univ_two]
    have hVi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) volume := fun i =>
      (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)).add
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
    rw [integral_add (hVi 0) (hVi 1)]
    congr 1 <;> (
      rw [integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
        fourier_indicator_exp_neg_smul hϖ0 ω _, fourier_indicator_exp_neg_smul ha0 ω _]
      ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring)
  · -- Fourier of `fullArtW`
    have hsplit_W : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtW P ϖ a Fa χ cc ψ W_P v_P t) =
        fun t : ℝ => (Complex.exp (-(ω * t * I)) • W_P t +
          Complex.exp (-(ω * t * I)) • fullArtDeltaW P ϖ Fa v_P t) +
          Complex.exp (-(ω * t * I)) • fullArtWcen ϖ a Fa χ cc ψ t := by
      funext t; simp only [fullArtW, smul_add]
    have hW12 : Integrable (fun t : ℝ => Complex.exp (-(ω * t * I)) • W_P t +
        Complex.exp (-(ω * t * I)) • fullArtDeltaW P ϖ Fa v_P t) volume :=
      (integrable_fourier_mod ω hW_int).add (integrable_fourier_mod ω hΔW_int)
    rw [hsplit_W, integral_add hW12 (integrable_fourier_mod ω hWcen_int),
      integral_add (integrable_fourier_mod ω hW_int) (integrable_fourier_mod ω hΔW_int)]
    have hF_ΔW : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • fullArtDeltaW P ϖ Fa v_P t =
        -(((α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)))) •
          ∫ s : ℝ, Complex.exp (-(ω * s * I)) • v_P s).smulRight Fa) := by
      set L : (U →L[ℂ] ℂ) →L[ℂ] (U →L[ℂ] Y) := (ContinuousLinearMap.smulRightL ℂ U Y).flip Fa
      have hL : ∀ x : U →L[ℂ] ℂ, L x = x.smulRight Fa := fun x => by
        simp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply]
      have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtDeltaW P ϖ Fa v_P t) =
          fun t : ℝ => -(L (Complex.exp (-(ω * t * I)) • fullArtDeltaK P ϖ v_P t)) := by
        funext t
        rw [fullArtDeltaW, ← hL, smul_neg, map_smul]
      rw [h1, integral_neg, L.integral_comp_comm (integrable_fourier_mod ω hΔk_int), hF_Δk, hL]
    rw [hF_ΔW, ← sub_eq_add_neg]
    congr 1
    have hWc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtWcen ϖ a Fa χ cc ψ t) =
        fun t : ℝ => ∑ i : Fin 2,
          ((Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [fullArtWcen, ht, ↓reduceIte, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hWid : ((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa =
            impulseW ϖ a (cc i) (χ i) Fa t := by
          rw [hsplit i]; exact impulse_W_identity_complex (χ i) Fa (cc i) hne
        rw [← hWid]
        ext u
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
          smul_sub, smul_neg, smul_smul]
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
        congr 1 <;> (congr 1; push_cast; ring)
      · ext u; simp [fullArtWcen, ht]
    rw [hWc_eq]; simp only [Fin.sum_univ_two]
    have hWi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
        (Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) volume := fun i =>
      ((integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))).add
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
    have hWterm : ∀ i : Fin 2,
        ∫ t : ℝ, ((Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) =
        (1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i) -
          (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) •
            (ψ i).smulRight Fa := fun i => by
      have hWa : Integrable (fun t : ℝ =>
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) volume :=
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
      rw [integral_add hWa (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
        integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
        fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul ha0 ω _,
        fourier_indicator_exp_neg_smul hϖ0 ω _,
        add_assoc, smul_neg, smul_smul, smul_smul, ← neg_smul, ← add_smul]
      rw [show (-(1 / ((ω : ℂ) * I + (a : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) +
            1 / ((ω : ℂ) * I + (ϖ : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) =
          -(((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) by
        push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring]
      rw [neg_smul, ← sub_eq_add_neg]
    rw [integral_add (hWi 0) (hWi 1), hWterm 0, hWterm 1]
  · -- Fourier of `fullArtPin`
    have hsplit_p : (fun t : ℝ => Complex.exp (-(ω * t * I)) • fullArtPin a cc ψ K_pinQ t) =
        fun t : ℝ => Complex.exp (-(ω * t * I)) • K_pinQ t +
          Complex.exp (-(ω * t * I)) • fullArtPincen a cc ψ t := by
      funext t; simp only [fullArtPin, smul_add]
    rw [hsplit_p, integral_add (integrable_fourier_mod ω hpin_int) (integrable_fourier_mod ω hpincen_int)]
    congr 1
    unfold fullArtPincen
    rw [fourier_indicator_exp_neg_smul ha0 ω _, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, one_div_mul_eq_div]

omit [CompleteSpace U] in
private lemma fullArt_cen_pt
    {a P ϖ c₁ c₂ N G_in : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ)
    (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P) (hN : 1 ≤ N) (hG_in : 0 ≤ G_in) (hG_pin : G_in ≤ 1)
    {Fa : Y} (hFa : ‖Fa‖ ≤ N * P)
    (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hχ : ∀ i, ‖χ i‖ ≤ N / P) (hψ : ∀ i, ‖ψ i‖ ≤ N * G_in) :
    (∀ t : ℝ, 0 ≤ t →
      ‖fullArtWcen ϖ a Fa χ cc ψ t‖ + ‖fullArtKcen ϖ a cc ψ t‖ + ‖fullArtVcen ϖ a cc ψ t‖ ≤
        2 * (N * G_in) *
          (((5 + 4 / c₁) * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) +
           ((4 + 2 * c₂ + 2 / c₁) * N ^ 2) * Real.exp (-(ϖ * t)))) ∧
    (∀ t : ℝ, 0 ≤ t → ‖fullArtPincen a cc ψ t‖ ≤ (2 * N ^ 2 / P) * Real.exp (-(a * t))) := by
  have hP0 : 0 < P := by linarith
  have hN0 : 0 < N := by linarith
  constructor
  · intro t ht
    simp only [fullArtWcen, fullArtKcen, fullArtVcen, ht, ↓reduceIte]
    have h1 : ‖∑ i : Fin 2, (ψ i).smulRight (impulseW ϖ a (cc i) (χ i) Fa t)‖ ≤
        ∑ i : Fin 2, (N * G_in) * ‖impulseW ϖ a (cc i) (χ i) Fa t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_smulRight_le' _ _).trans (mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _)))
    have h2 : ‖∑ i : Fin 2, impulseK ϖ a (cc i) t • ψ i‖ ≤
        ∑ i : Fin 2, (N * G_in) * ‖impulseK ϖ a (cc i) t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _))
    have h3 : ‖∑ i : Fin 2, impulseK' ϖ a (cc i) t • ψ i‖ ≤
        ∑ i : Fin 2, (N * G_in) * ‖impulseK' ϖ a (cc i) t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _))
    calc _ ≤ (∑ i : Fin 2, (N * G_in) * ‖impulseW ϖ a (cc i) (χ i) Fa t‖) +
            (∑ i : Fin 2, (N * G_in) * ‖impulseK ϖ a (cc i) t‖) +
            (∑ i : Fin 2, (N * G_in) * ‖impulseK' ϖ a (cc i) t‖) := add_le_add (add_le_add h1 h2) h3
      _ = ∑ i : Fin 2, (N * G_in) *
            (‖impulseW ϖ a (cc i) (χ i) Fa t‖ + ‖impulseK ϖ a (cc i) t‖ + ‖impulseK' ϖ a (cc i) t‖) := by
          simp only [← Finset.sum_add_distrib, ← mul_add]
      _ ≤ ∑ _i : Fin 2, (N * G_in) *
            (((5 + 4 / c₁) * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) +
             ((4 + 2 * c₂ + 2 / c₁) * N ^ 2) * Real.exp (-(ϖ * t))) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              ((artificialv4_impulse ha hP hϖa hc₁ hϖ1 hϖ2 hN (hsplit i) (hcc i) (hχ i) hFa).2.2.1 t ht)
              (by positivity)
      _ = 2 * (N * G_in) *
            (((5 + 4 / c₁) * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) +
             ((4 + 2 * c₂ + 2 / c₁) * N ^ 2) * Real.exp (-(ϖ * t))) := by
          simp; ring
  · intro t ht
    simp only [fullArtPincen, ht, ↓reduceIte, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsum : ‖∑ i : Fin 2, cc i • ψ i‖ ≤ 2 * N ^ 2 / P := by
      calc ‖∑ i : Fin 2, cc i • ψ i‖ ≤ ∑ i : Fin 2, ‖cc i • ψ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 2, (N / P) * (N * G_in) :=
            Finset.sum_le_sum fun i _ => by
              rw [norm_smul]; exact mul_le_mul (hcc i) (hψ i) (norm_nonneg _) (by positivity)
        _ = 2 * (N ^ 2 / P) * G_in := by simp; ring
        _ ≤ 2 * (N ^ 2 / P) * 1 := mul_le_mul_of_nonneg_left hG_pin (by positivity)
        _ = 2 * N ^ 2 / P := by ring
    calc Real.exp (-(a * t)) * ‖∑ i : Fin 2, cc i • ψ i‖
        ≤ Real.exp (-(a * t)) * (2 * N ^ 2 / P) := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = (2 * N ^ 2 / P) * Real.exp (-(a * t)) := by ring

omit [NormedSpace ℂ Y] [CompleteSpace Y] in
private lemma fullArt_alpha_bounds
    {P ϖ c₁ c₂ N : ℝ} (hP : 1 ≤ P) (hc₁ : 0 < c₁) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hN : 1 ≤ N) {Fa : Y} (hFa : ‖Fa‖ ≤ N * P) :
    let α : ℂ := ((ϖ - P : ℝ) : ℂ) / (P : ℂ)
    ‖α‖ ≤ c₂ + 1 ∧ ‖α / (ϖ : ℂ)‖ ≤ (c₂ + 1) / c₁ ∧ ‖α / (ϖ : ℂ)‖ * ‖Fa‖ ≤ ((c₂ + 1) / c₁) * N := by
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := lt_of_lt_of_le (by positivity) hϖ1
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_of_mul_le_mul_right (hϖ1.trans hϖ2) hP0)
  have hα : ‖((ϖ - P : ℝ) : ℂ) / (P : ℂ)‖ ≤ c₂ + 1 := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hP0.le]
    have h1 : |ϖ - P| ≤ ϖ + P := by
      calc |ϖ - P| ≤ |ϖ| + |P| := abs_sub _ _
        _ = ϖ + P := by rw [abs_of_pos hϖ0, abs_of_pos hP0]
    calc |ϖ - P| / P ≤ (c₂ * P + P) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
      _ = c₂ + 1 := by field_simp
  refine ⟨hα, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
    have h1 : c₁ ≤ ϖ := by nlinarith
    exact div_le_div₀ (by positivity) hα hc₁ h1
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
    calc ‖((ϖ - P : ℝ) : ℂ) / (P : ℂ)‖ / ϖ * ‖Fa‖
        ≤ (c₂ + 1) / (c₁ * P) * (N * P) :=
          mul_le_mul (div_le_div₀ (by positivity) hα (by positivity) hϖ1) hFa
            (norm_nonneg _) (by positivity)
      _ = ((c₂ + 1) / c₁) * N := by field_simp

set_option maxHeartbeats 800000 in
omit [CompleteSpace U] in
private lemma fullArt_moments
    {a c P ϖ c₁ c₂ N D_in G_in : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hc_half : c < 1 / 2)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hN : 1 ≤ N) (hD_in : 0 ≤ D_in) (hG_in : 0 ≤ G_in) (hG_le : G_in / P ≤ D_in) (hG_pin : G_in ≤ 1)
    {Fa : Y} (hFa : ‖Fa‖ ≤ N * P)
    (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hχ : ∀ i, ‖χ i‖ ≤ N / P) (hψ : ∀ i, ‖ψ i‖ ≤ N * G_in)
    (W_P : ℝ → U →L[ℂ] Y) (k_P v_P K_pinQ : ℝ → U →L[ℂ] ℂ)
    (hW_meas : AEStronglyMeasurable W_P volume)
    (hk_meas : AEStronglyMeasurable k_P volume)
    (hv_meas : AEStronglyMeasurable v_P volume)
    (hpin_meas : AEStronglyMeasurable K_pinQ volume)
    (hQ_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q)
    (hHv_mom : ∀ q : ℕ,
      AEStronglyMeasurable (causalExpConv ϖ v_P) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖ ≤
        (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * D_in / a ^ q)
    (hpin_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ ≤ N * (q.factorial : ℝ) * (1 / P) / a ^ q) :
    ∃ C_m : ℕ → ℝ, ∀ q : ℕ, 0 ≤ C_m q ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtK P ϖ a cc ψ k_P v_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtV P ϖ a cc ψ v_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
         ‖fullArtV P ϖ a cc ψ v_P t‖) ≤ C_m q * (1 + a) * N ^ 3 * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖ ≤
        C_m q * N ^ 2 / (P * a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hne : ϖ - a ≠ 0 := by linarith
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_of_mul_le_mul_right (hϖ1.trans hϖ2) hP0)
  have hN_le_N2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  have hN_le_N3 : N ≤ N ^ 3 := le_self_pow₀ hN (by norm_num)
  have hN2_le_N3 : N ^ 2 ≤ N ^ 3 := by
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = N ^ 3 := by ring
  obtain ⟨hα_bd, hα_div_ϖ, hαF_div_ϖ⟩ := fullArt_alpha_bounds hP hc₁ hϖ1 hϖ2 hN hFa
  obtain ⟨hcen_pt, hpin_cen_pt⟩ :=
    fullArt_cen_pt ha hP hc₁ hϖa hϖ1 hϖ2 hN hG_in hG_pin hFa φ χ cc ψ hsplit hcc hχ hψ
  obtain ⟨hWcen_int, hkcen_int, hvcen_int, hpincen_int⟩ :=
    fullArt_cen_integrable ha0 hϖ0 hne φ χ cc ψ hsplit
  have hHv_meas : AEStronglyMeasurable (causalExpConv ϖ v_P) volume := (hHv_mom 0).1
  have hΔk_meas : AEStronglyMeasurable (fullArtDeltaK P ϖ v_P) volume :=
    hHv_meas.const_smul ((((ϖ - P : ℝ) : ℂ) / (P : ℂ)) / (ϖ : ℂ))
  have hΔv_meas : AEStronglyMeasurable (fullArtDeltaV P ϖ v_P) volume :=
    (hv_meas.sub hHv_meas).const_smul (((ϖ - P : ℝ) : ℂ) / (P : ℂ))
  have hΔW_meas : AEStronglyMeasurable (fullArtDeltaW P ϖ Fa v_P) volume := by
    let L : (U →L[ℂ] ℂ) →L[ℂ] (U →L[ℂ] Y) := (ContinuousLinearMap.smulRightL ℂ U Y).flip Fa
    have h2 : AEStronglyMeasurable (fun t : ℝ => L (fullArtDeltaK P ϖ v_P t)) volume :=
      L.continuous.comp_aestronglyMeasurable hΔk_meas
    exact h2.neg
  have hW_full_meas : AEStronglyMeasurable (fullArtW P ϖ a Fa χ cc ψ W_P v_P) volume :=
    (hW_meas.add hΔW_meas).add hWcen_int.aestronglyMeasurable
  have hk_full_meas : AEStronglyMeasurable (fullArtK P ϖ a cc ψ k_P v_P) volume :=
    (hk_meas.add hΔk_meas).add hkcen_int.aestronglyMeasurable
  have hv_full_meas : AEStronglyMeasurable (fullArtV P ϖ a cc ψ v_P) volume :=
    (hv_meas.add hΔv_meas).add hvcen_int.aestronglyMeasurable
  have hpin_full_meas : AEStronglyMeasurable (fullArtPin a cc ψ K_pinQ) volume :=
    hpin_meas.add hpincen_int.aestronglyMeasurable
  set C₁ : ℝ := 5 + 4 / c₁
  set C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  set C_m : ℕ → ℝ := fun q =>
    (3 + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) +
      (c₂ + 1) + 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁)) * (q.factorial : ℝ) +
    (1 + 2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ)
  refine ⟨C_m, fun q => ?_⟩
  have hCm0 : 0 ≤ C_m q := by unfold C_m; positivity
  obtain ⟨hW_q, hk_q, hv_q, hW_le, hk_le, hv_le⟩ := hQ_mom q
  obtain ⟨-, hHv_q, hHv_le⟩ := hHv_mom q
  have hwt_meas : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
    ((continuous_abs.pow q).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  -- Pointwise norm bounds on the full kernels
  have hW_norm : ∀ t : ℝ, ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ ≤
      ‖W_P t‖ + (((c₂ + 1) / c₁) * N) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtWcen ϖ a Fa χ cc ψ t‖ := fun t => by
    have h1 : ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ ≤
        ‖W_P t‖ + ‖fullArtDeltaW P ϖ Fa v_P t‖ + ‖fullArtWcen ϖ a Fa χ cc ψ t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : ‖fullArtDeltaW P ϖ Fa v_P t‖ ≤ (((c₂ + 1) / c₁) * N) * ‖causalExpConv ϖ v_P t‖ := by
      simp only [fullArtDeltaW, fullArtDeltaK, norm_neg]
      refine (norm_smulRight_le' _ _).trans ?_
      rw [norm_smul, mul_assoc, mul_comm ‖causalExpConv ϖ v_P t‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hαF_div_ϖ (norm_nonneg _)
    linarith
  have hk_norm : ∀ t : ℝ, ‖fullArtK P ϖ a cc ψ k_P v_P t‖ ≤
      ‖k_P t‖ + ((c₂ + 1) / c₁) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtKcen ϖ a cc ψ t‖ := fun t => by
    have h1 : ‖fullArtK P ϖ a cc ψ k_P v_P t‖ ≤
        ‖k_P t‖ + ‖fullArtDeltaK P ϖ v_P t‖ + ‖fullArtKcen ϖ a cc ψ t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : ‖fullArtDeltaK P ϖ v_P t‖ ≤ ((c₂ + 1) / c₁) * ‖causalExpConv ϖ v_P t‖ := by
      simp only [fullArtDeltaK, norm_smul]
      exact mul_le_mul_of_nonneg_right hα_div_ϖ (norm_nonneg _)
    linarith
  have hv_norm : ∀ t : ℝ, ‖fullArtV P ϖ a cc ψ v_P t‖ ≤
      (1 + (c₂ + 1)) * ‖v_P t‖ + (c₂ + 1) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtVcen ϖ a cc ψ t‖ := fun t => by
    have h1 : ‖fullArtV P ϖ a cc ψ v_P t‖ ≤
        ‖v_P t‖ + ‖fullArtDeltaV P ϖ v_P t‖ + ‖fullArtVcen ϖ a cc ψ t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : ‖fullArtDeltaV P ϖ v_P t‖ ≤ (c₂ + 1) * (‖v_P t‖ + ‖causalExpConv ϖ v_P t‖) := by
      simp only [fullArtDeltaV, norm_smul]
      exact mul_le_mul hα_bd (norm_sub_le _ _) (norm_nonneg _) (by positivity)
    linarith
  -- Central dominating function `DomCen`
  have hκs : 0 < (1 - c) * a := mul_pos h1c ha0
  have hκf : 0 < ϖ - c * a := by linarith
  set DomCen : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun t : ℝ =>
    (2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P)) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
    (2 * (N * G_in) * (C₂ * N ^ 2)) * (t ^ q * Real.exp (-((ϖ - c * a) * t))))
  have hDomCen_int : Integrable DomCen volume := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _).add
      ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _)
  have hcen_le_Dom : ∀ t : ℝ,
      |t| ^ q * Real.exp (c * a * |t|) *
        (‖fullArtWcen ϖ a Fa χ cc ψ t‖ + ‖fullArtKcen ϖ a cc ψ t‖ + ‖fullArtVcen ϖ a cc ψ t‖) ≤
        DomCen t := by
    intro t
    by_cases ht : 0 ≤ t
    · simp only [DomCen, Set.indicator_of_mem (mem_Ici.mpr ht), abs_of_nonneg ht]
      have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ q * Real.exp (c * a * t) * _
          ≤ t ^ q * Real.exp (c * a * t) * (2 * (N * G_in) *
              ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)))) :=
            mul_le_mul_of_nonneg_left (hcen_pt t ht) (by positivity)
        _ = (2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P)) *
              (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) +
            (2 * (N * G_in) * (C₂ * N ^ 2)) *
              (t ^ q * (Real.exp (c * a * t) * Real.exp (-(ϖ * t)))) := by ring
        _ = _ := by rw [he1, he2]
    · simp [DomCen, fullArtWcen, fullArtKcen, fullArtVcen, ht]
  have hDomCen_eval : ∫ t : ℝ, DomCen t ≤
      2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q := by
    unfold DomCen
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_add ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _)
        ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _),
      integral_const_mul, integral_const_mul, gamma_moment hκs q, gamma_moment hκf q]
    have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
    have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
    have hden2 : (c₁ * P / 2) * a ^ q ≤ (ϖ - c * a) ^ (q + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ ha0.le (by linarith) q) (by positivity) (by positivity)
    have hterm1 : 2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) ≤
        2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q := by
      calc _ ≤ 2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P) *
              ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1) (by positivity)
        _ = (2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 3 / a ^ q) * (G_in / P) := by
            field_simp
        _ ≤ (2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 3 / a ^ q) * D_in :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ = _ := by ring
    have hterm2 : 2 * (N * G_in) * (C₂ * N ^ 2) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
        2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q := by
      have h1a : (1 : ℝ) ≤ 1 + a := by linarith
      calc _ ≤ 2 * (N * G_in) * (C₂ * N ^ 2) * ((q.factorial : ℝ) / ((c₁ * P / 2) * a ^ q)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2) (by positivity)
        _ = (2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 3 / a ^ q) * (G_in / P) := by field_simp
        _ ≤ (2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 3 / a ^ q) * D_in :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ ≤ (2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * ((1 + a) * N ^ 3) / a ^ q) * D_in :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by positivity))
                (by positivity)) hD_in
        _ = _ := by ring
    linarith [show 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q =
      2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q +
      2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q by ring]
  -- Weighted integrability of the four full kernels
  have hW_full_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖) volume := by
    have hdom : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
        (((c₂ + 1) / c₁) * N) * (|t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) +
        DomCen t) volume :=
      (hW_q.add (hHv_q.const_mul (((c₂ + 1) / c₁) * N))).add hDomCen_int
    refine hdom.mono' (aesm_mul_norm hwt_meas hW_full_meas) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hW_norm t) hwt0
    have h2 : |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtWcen ϖ a Fa χ cc ψ t‖ ≤ DomCen t :=
      (mul_le_mul_of_nonneg_left
        (by linarith [norm_nonneg (fullArtKcen ϖ a cc ψ t), norm_nonneg (fullArtVcen ϖ a cc ψ t)]) hwt0).trans
        (hcen_le_Dom t)
    linarith
  have hk_full_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖fullArtK P ϖ a cc ψ k_P v_P t‖) volume := by
    have hdom : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ +
        ((c₂ + 1) / c₁) * (|t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) +
        DomCen t) volume :=
      (hk_q.add (hHv_q.const_mul ((c₂ + 1) / c₁))).add hDomCen_int
    refine hdom.mono' (aesm_mul_norm hwt_meas hk_full_meas) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hk_norm t) hwt0
    have h2 : |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtKcen ϖ a cc ψ t‖ ≤ DomCen t :=
      (mul_le_mul_of_nonneg_left
        (by linarith [norm_nonneg (fullArtWcen ϖ a Fa χ cc ψ t), norm_nonneg (fullArtVcen ϖ a cc ψ t)]) hwt0).trans
        (hcen_le_Dom t)
    linarith
  have hv_full_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖fullArtV P ϖ a cc ψ v_P t‖) volume := by
    have hdom : Integrable (fun t : ℝ => (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
        (c₂ + 1) * (|t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) +
        DomCen t) volume :=
      ((hv_q.const_mul (1 + (c₂ + 1))).add (hHv_q.const_mul (c₂ + 1))).add hDomCen_int
    refine hdom.mono' (aesm_mul_norm hwt_meas hv_full_meas) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hv_norm t) hwt0
    have h2 : |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtVcen ϖ a cc ψ t‖ ≤ DomCen t :=
      (mul_le_mul_of_nonneg_left
        (by linarith [norm_nonneg (fullArtWcen ϖ a Fa χ cc ψ t), norm_nonneg (fullArtKcen ϖ a cc ψ t)]) hwt0).trans
        (hcen_le_Dom t)
    linarith
  set DomPin : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun t : ℝ =>
    (2 * N ^ 2 / P) * (t ^ q * Real.exp (-((1 - c) * a * t))))
  have hDomPin_int : Integrable DomPin volume := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _
  have hpin_le_Dom : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖ ≤
      |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ + DomPin t := by
    intro t
    have h1 : ‖fullArtPin a cc ψ K_pinQ t‖ ≤ ‖K_pinQ t‖ + ‖fullArtPincen a cc ψ t‖ := norm_add_le _ _
    have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
    by_cases ht : 0 ≤ t
    · simp only [DomPin, Set.indicator_of_mem (mem_Ici.mpr ht)]
      have hp := hpin_cen_pt t ht
      have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖
          ≤ |t| ^ q * Real.exp (c * a * |t|) * (‖K_pinQ t‖ + (2 * N ^ 2 / P) * Real.exp (-(a * t))) :=
            mul_le_mul_of_nonneg_left (by linarith) hwt0
        _ = |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ +
            (2 * N ^ 2 / P) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) := by
            rw [abs_of_nonneg ht]; ring
        _ = _ := by rw [he1]
    · simp only [DomPin, Set.indicator_of_notMem (fun h : t ∈ Ici (0 : ℝ) => ht h), add_zero]
      have hp0 : fullArtPincen a cc ψ t = 0 := by simp [fullArtPincen, ht]
      rw [hp0, norm_zero, add_zero] at h1
      exact mul_le_mul_of_nonneg_left h1 hwt0
  have hpin_full_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖fullArtPin a cc ψ K_pinQ t‖) volume := by
    have hdom : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ + DomPin t) volume :=
      (hpin_mom q).1.add hDomPin_int
    refine hdom.mono' (aesm_mul_norm hwt_meas hpin_full_meas) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpin_le_Dom t
  refine ⟨hCm0, hW_full_int, hk_full_int, hv_full_int, hpin_full_int, ?_, ?_⟩
  · -- Combined moment bound
    set Dom : ℝ → ℝ := fun t =>
      (|t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
       |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ +
       (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
       (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) *
         (|t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖)) + DomCen t
    have hDom_int : Integrable Dom volume :=
      (((hW_q.add hk_q).add (hv_q.const_mul _)).add (hHv_q.const_mul _)).add hDomCen_int
    have hsum_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
        (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
         ‖fullArtV P ϖ a cc ψ v_P t‖)) volume := by
      have heq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
          (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
           ‖fullArtV P ϖ a cc ψ v_P t‖)) =
          fun t => (|t| ^ q * Real.exp (c * a * |t|) * ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtK P ϖ a cc ψ k_P v_P t‖) +
            |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtV P ϖ a cc ψ v_P t‖ := by funext t; ring
      rw [heq]; exact (hW_full_int.add hk_full_int).add hv_full_int
    have hle_dom : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
         ‖fullArtV P ϖ a cc ψ v_P t‖) ≤ Dom t := fun t => by
      have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
      have h1 := mul_le_mul_of_nonneg_left
        (show ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
            ‖fullArtV P ϖ a cc ψ v_P t‖ ≤
          ‖W_P t‖ + ‖k_P t‖ + (1 + (c₂ + 1)) * ‖v_P t‖ +
          (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) * ‖causalExpConv ϖ v_P t‖ +
          (‖fullArtWcen ϖ a Fa χ cc ψ t‖ + ‖fullArtKcen ϖ a cc ψ t‖ + ‖fullArtVcen ϖ a cc ψ t‖) by
          linarith [hW_norm t, hk_norm t, hv_norm t]) hwt0
      have h2 := hcen_le_Dom t
      unfold Dom; linarith
    have hsplit_dom : ∫ t : ℝ, Dom t =
        (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖) +
        (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) +
        (1 + (c₂ + 1)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
        (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) *
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) +
        ∫ t : ℝ, DomCen t := by
      unfold Dom
      have hi1 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) volume := hW_q.add hk_q
      have hi2 : Integrable (fun t : ℝ => (|t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) +
          (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖)) volume :=
        hi1.add (hv_q.const_mul _)
      have hi3 : Integrable (fun t : ℝ => ((|t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) +
          (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖)) +
          (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) *
            (|t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖)) volume :=
        hi2.add (hHv_q.const_mul _)
      rw [integral_add hi3 hDomCen_int, integral_add hi2 (hHv_q.const_mul _),
        integral_add hi1 (hv_q.const_mul _), integral_add hW_q hk_q,
        integral_const_mul, integral_const_mul]
    set B := (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in / a ^ q
    have h1a : (1 : ℝ) ≤ 1 + a := by linarith
    have h_base : N * (q.factorial : ℝ) * D_in / a ^ q ≤ B := by
      unfold B
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : N ≤ (1 + a) * N ^ 3 := hN_le_N3.trans (le_mul_of_one_le_left (by positivity) h1a)
      calc N * (q.factorial : ℝ) * D_in = (q.factorial : ℝ) * N * D_in := by ring
        _ ≤ (q.factorial : ℝ) * ((1 + a) * N ^ 3) * D_in :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hD_in
        _ = (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in := by ring
    have h_Hv_term : (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) *
        (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) ≤
        (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * B := by
      have hcoef : ((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1) ≤
          (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * N := by
        have h1 : (c₂ + 1) / c₁ ≤ ((c₂ + 1) / c₁) * N := le_mul_of_one_le_right (by positivity) hN
        have h2 : (c₂ + 1) ≤ (c₂ + 1) * N := le_mul_of_one_le_right (by positivity) hN
        linarith
      have hN2 : N * N ≤ (1 + a) * N ^ 3 := by
        rw [← sq]; exact hN2_le_N3.trans (le_mul_of_one_le_left (by positivity) h1a)
      calc _ ≤ ((1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * N) *
              ((2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * D_in / a ^ q) :=
            mul_le_mul hcoef hHv_le (integral_nonneg fun _ => by positivity) (by positivity)
        _ = (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) *
              ((q.factorial : ℝ) * (N * N) * D_in / a ^ q) := by ring
        _ ≤ (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * B := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
            calc (q.factorial : ℝ) * (N * N) * D_in
                ≤ (q.factorial : ℝ) * ((1 + a) * N ^ 3) * D_in :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (by positivity)) hD_in
              _ = (q.factorial : ℝ) * (1 + a) * N ^ 3 * D_in := by ring
    have hv' : (1 + (c₂ + 1)) * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖ ≤
        (1 + (c₂ + 1)) * B := mul_le_mul_of_nonneg_left (hv_le.trans h_base) (by positivity)
    have hcen' : ∫ t : ℝ, DomCen t ≤ 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * B :=
      hDomCen_eval.trans (le_of_eq (by unfold B; ring))
    have htail0 : 0 ≤ ((1 + 2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ)) *
        ((1 + a) * N ^ 3 * D_in / a ^ q) := by positivity
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
          (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
           ‖fullArtV P ϖ a cc ψ v_P t‖)
        ≤ ∫ t : ℝ, Dom t := integral_mono hsum_int hDom_int hle_dom
      _ = _ := hsplit_dom
      _ ≤ (3 + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) +
            (c₂ + 1) + 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁)) * B := by
          linarith [hW_le.trans h_base, hk_le.trans h_base]
      _ ≤ (3 + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) +
            (c₂ + 1) + 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁)) * B +
          ((1 + 2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ)) * ((1 + a) * N ^ 3 * D_in / a ^ q) := by
          linarith
      _ = C_m q * (1 + a) * N ^ 3 * D_in / a ^ q := by unfold C_m B; ring
  · -- Raw pin moment bound
    have hp_eval : ∫ t : ℝ, DomPin t ≤ (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
      unfold DomPin
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_const_mul, gamma_moment hκs q]
      have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
      have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
      calc (2 * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1))
          ≤ (2 * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1) (by positivity)
        _ = (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by field_simp
    have hQpin' : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ ≤
        (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) := by
      calc _ ≤ N * (q.factorial : ℝ) * (1 / P) / a ^ q := (hpin_mom q).2
        _ = (q.factorial : ℝ) * N / (P * a ^ q) := by field_simp
        _ ≤ (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_N2 (by positivity)) (by positivity)
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖
        ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ + DomPin t) :=
          integral_mono hpin_full_int ((hpin_mom q).1.add hDomPin_int) hpin_le_Dom
      _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖) + ∫ t : ℝ, DomPin t :=
          integral_add (hpin_mom q).1 hDomPin_int
      _ ≤ (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) +
          (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * N ^ 2 / (P * a ^ q) :=
          add_le_add hQpin' hp_eval
      _ = ((1 + 2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ)) * N ^ 2 / (P * a ^ q) := by ring
      _ ≤ C_m q * N ^ 2 / (P * a ^ q) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          unfold C_m
          linarith [show (0 : ℝ) ≤ (3 + (2 : ℝ) ^ (q + 2) *
            (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) + (c₂ + 1) +
            2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁)) * (q.factorial : ℝ) by positivity]

omit [CompleteSpace U] in
private lemma fullArt_pointwise
    {a b P ϖ c₁ c₂ N D_in G_in : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hN : 1 ≤ N) (hD_in : 0 ≤ D_in) (hG_in : 0 ≤ G_in) (hG_le : G_in / P ≤ D_in) (hG_pin : G_in ≤ 1)
    {Fa : Y} (hFa : ‖Fa‖ ≤ N * P)
    (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hχ : ∀ i, ‖χ i‖ ≤ N / P) (hψ : ∀ i, ‖ψ i‖ ≤ N * G_in)
    (W_P : ℝ → U →L[ℂ] Y) (k_P v_P K_pinQ : ℝ → U →L[ℂ] ℂ)
    (hv_int : Integrable v_P volume) (hv_L1 : ∫ t : ℝ, ‖v_P t‖ ≤ N * D_in)
    (hQ_pt : ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖W_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖k_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖v_P t‖ ≤ N * D_in)
    (hpin_pt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K_pinQ t‖ ≤ N / P) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) *
        (‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ + ‖fullArtK P ϖ a cc ψ k_P v_P t‖ +
         ‖fullArtV P ϖ a cc ψ v_P t‖) ≤ C_p * (1 + a) * N ^ 3 * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖ ≤ C_p * N ^ 2 / P := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hba0 : 0 ≤ b * a := by positivity
  have hba_ϖ : b * a ≤ ϖ / 4 := by nlinarith
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_of_mul_le_mul_right (hϖ1.trans hϖ2) hP0)
  have hN_le_N2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  have hN_le_N3 : N ≤ N ^ 3 := le_self_pow₀ hN (by norm_num)
  have hN2_le_N3 : N ^ 2 ≤ N ^ 3 := by
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = N ^ 3 := by ring
  obtain ⟨hα_bd, hα_div_ϖ, hαF_div_ϖ⟩ := fullArt_alpha_bounds hP hc₁ hϖ1 hϖ2 hN hFa
  obtain ⟨hcen_pt, hpin_cen_pt⟩ :=
    fullArt_cen_pt ha hP hc₁ hϖa hϖ1 hϖ2 hN hG_in hG_pin hFa φ χ cc ψ hsplit hcc hχ hψ
  set C₁ : ℝ := 5 + 4 / c₁
  set C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  set C_p : ℝ := 3 + (c₂ + 1) + 8 * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) +
    2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) + 4
  refine ⟨C_p, by unfold C_p; positivity, fun t ht => ?_⟩
  have hHv_pt : |t| * Real.exp (b * a * |t|) * ‖causalExpConv ϖ v_P t‖ ≤ 8 * N * D_in := by
    have h := causal_exp_conv_pointwise hϖ0 hba0 hba_ϖ (by positivity : 0 ≤ N * D_in)
      hv_int hv_L1 (fun s hs => (hQ_pt s hs).2.2) ht
    linarith
  have hW_pt := (hQ_pt t ht).1
  have hk_pt := (hQ_pt t ht).2.1
  have hv_pt := (hQ_pt t ht).2.2
  have hcen_wt : |t| * Real.exp (b * a * |t|) *
      (‖fullArtWcen ϖ a Fa χ cc ψ t‖ + ‖fullArtKcen ϖ a cc ψ t‖ + ‖fullArtVcen ϖ a cc ψ t‖) ≤
      2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) * (1 + a) * N ^ 3 * D_in := by
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0]
      have he1 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 := by
        have h1' := pow_exp_le_factorial ht0 (by nlinarith : 0 < (1 - b) * a) 1
        simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
        have hexp : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, hexp]
        calc t * Real.exp (-((1 - b) * a * t)) ≤ 1 / ((1 - b) * a) := h1'
          _ ≤ 1 / (3 / 4 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
          _ = 4 / 3 := by norm_num
      have he2 : t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)) ≤ 2 / (c₁ * P) := by
        have h1' := pow_exp_le_factorial ht0 (by linarith : 0 < ϖ - b * a) 1
        simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
        have hexp : Real.exp (b * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - b * a) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, hexp]
        calc t * Real.exp (-((ϖ - b * a) * t)) ≤ 1 / (ϖ - b * a) := h1'
          _ ≤ 1 / (c₁ * P / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          _ = 2 / (c₁ * P) := by field_simp
      have h1a : (1 : ℝ) ≤ 1 + a := by linarith
      calc t * Real.exp (b * a * t) * _
          ≤ t * Real.exp (b * a * t) * (2 * (N * G_in) *
              ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)))) :=
            mul_le_mul_of_nonneg_left (hcen_pt t ht0) (by positivity)
        _ = 2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) +
            2 * (N * G_in) * (C₂ * N ^ 2) * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t))) := by ring
        _ ≤ 2 * (N * G_in) * (C₁ * (1 + a) * N ^ 2 / P) * (4 / 3) +
            2 * (N * G_in) * (C₂ * N ^ 2) * (2 / (c₁ * P)) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
              (mul_le_mul_of_nonneg_left he2 (by positivity))
        _ = (2 * C₁ * (4 / 3) * (1 + a) * N ^ 3 + 2 * C₂ * (2 / c₁) * N ^ 3) * (G_in / P) := by
            field_simp
        _ ≤ (2 * C₁ * (4 / 3) * (1 + a) * N ^ 3 + 2 * C₂ * (2 / c₁) * ((1 + a) * N ^ 3)) * D_in := by
            have hA : 2 * C₁ * (4 / 3) * (1 + a) * N ^ 3 + 2 * C₂ * (2 / c₁) * N ^ 3 ≤
                2 * C₁ * (4 / 3) * (1 + a) * N ^ 3 + 2 * C₂ * (2 / c₁) * ((1 + a) * N ^ 3) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by positivity))
            exact mul_le_mul hA hG_le (by positivity) (by positivity)
        _ = 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) * (1 + a) * N ^ 3 * D_in := by ring
    · simp only [fullArtWcen, fullArtKcen, fullArtVcen, ht0, ↓reduceIte, norm_zero, add_zero, mul_zero]
      positivity
  constructor
  · have hW1 : ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ ≤
        ‖W_P t‖ + ((c₂ + 1) / c₁ * N) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtWcen ϖ a Fa χ cc ψ t‖ := by
      have h1 := (norm_add_le (W_P t + fullArtDeltaW P ϖ Fa v_P t) (fullArtWcen ϖ a Fa χ cc ψ t)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖fullArtDeltaW P ϖ Fa v_P t‖ ≤ ((c₂ + 1) / c₁ * N) * ‖causalExpConv ϖ v_P t‖ := by
        simp only [fullArtDeltaW, fullArtDeltaK, norm_neg]
        refine (norm_smulRight_le' _ _).trans ?_
        rw [norm_smul, mul_assoc, mul_comm ‖causalExpConv ϖ v_P t‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hαF_div_ϖ (norm_nonneg _)
      unfold fullArtW; linarith
    have hk1 : ‖fullArtK P ϖ a cc ψ k_P v_P t‖ ≤
        ‖k_P t‖ + ((c₂ + 1) / c₁) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtKcen ϖ a cc ψ t‖ := by
      have h1 := (norm_add_le (k_P t + fullArtDeltaK P ϖ v_P t) (fullArtKcen ϖ a cc ψ t)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖fullArtDeltaK P ϖ v_P t‖ ≤ ((c₂ + 1) / c₁) * ‖causalExpConv ϖ v_P t‖ := by
        simp only [fullArtDeltaK, norm_smul]
        exact mul_le_mul_of_nonneg_right hα_div_ϖ (norm_nonneg _)
      unfold fullArtK; linarith
    have hv1 : ‖fullArtV P ϖ a cc ψ v_P t‖ ≤
        (1 + (c₂ + 1)) * ‖v_P t‖ + (c₂ + 1) * ‖causalExpConv ϖ v_P t‖ + ‖fullArtVcen ϖ a cc ψ t‖ := by
      have h1 := (norm_add_le (v_P t + fullArtDeltaV P ϖ v_P t) (fullArtVcen ϖ a cc ψ t)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖fullArtDeltaV P ϖ v_P t‖ ≤ (c₂ + 1) * (‖v_P t‖ + ‖causalExpConv ϖ v_P t‖) := by
        simp only [fullArtDeltaV, norm_smul]
        exact mul_le_mul hα_bd (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      unfold fullArtV; linarith
    have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
    set B := (1 + a) * N ^ 3 * D_in
    have h1a : (1 : ℝ) ≤ 1 + a := by linarith
    have hND_le : N * D_in ≤ B :=
      mul_le_mul_of_nonneg_right (hN_le_N3.trans (le_mul_of_one_le_left (by positivity) h1a)) hD_in
    have hHv_term : (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) *
        (|t| * Real.exp (b * a * |t|) * ‖causalExpConv ϖ v_P t‖) ≤
        8 * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * B := by
      have hcoef : ((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1) ≤
          (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * N := by
        have h1 : (c₂ + 1) / c₁ ≤ ((c₂ + 1) / c₁) * N := le_mul_of_one_le_right (by positivity) hN
        have h2 : (c₂ + 1) ≤ (c₂ + 1) * N := le_mul_of_one_le_right (by positivity) hN
        linarith
      have hN2 : N * N ≤ (1 + a) * N ^ 3 := by
        rw [← sq]; exact hN2_le_N3.trans (le_mul_of_one_le_left (by positivity) h1a)
      calc _ ≤ ((1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * N) * (8 * N * D_in) :=
            mul_le_mul hcoef hHv_pt (by positivity) (by positivity)
        _ = 8 * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * ((N * N) * D_in) := by ring
        _ ≤ 8 * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) * B :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN2 hD_in) (by positivity)
    have hsum1 := mul_le_mul_of_nonneg_left (show ‖fullArtW P ϖ a Fa χ cc ψ W_P v_P t‖ +
      ‖fullArtK P ϖ a cc ψ k_P v_P t‖ + ‖fullArtV P ϖ a cc ψ v_P t‖ ≤
      ‖W_P t‖ + ‖k_P t‖ + (1 + (c₂ + 1)) * ‖v_P t‖ +
      (((c₂ + 1) / c₁) * N + (c₂ + 1) / c₁ + (c₂ + 1)) * ‖causalExpConv ϖ v_P t‖ +
      (‖fullArtWcen ϖ a Fa χ cc ψ t‖ + ‖fullArtKcen ϖ a cc ψ t‖ + ‖fullArtVcen ϖ a cc ψ t‖) by linarith) hwt0
    have hv' : (1 + (c₂ + 1)) * (|t| * Real.exp (b * a * |t|) * ‖v_P t‖) ≤ (1 + (c₂ + 1)) * B :=
      mul_le_mul_of_nonneg_left (hv_pt.trans hND_le) (by positivity)
    have h4 : 0 ≤ 4 * B := by positivity
    unfold C_p; linarith [hW_pt.trans hND_le, hk_pt.trans hND_le]
  · have h1 : ‖fullArtPin a cc ψ K_pinQ t‖ ≤ ‖K_pinQ t‖ + ‖fullArtPincen a cc ψ t‖ := norm_add_le _ _
    have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
    have hpc : |t| * Real.exp (b * a * |t|) * ‖fullArtPincen a cc ψ t‖ ≤ 3 * N ^ 2 / P := by
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0]
        have h1ba : (3 / 4 : ℝ) ≤ (1 - b) * a := by
          calc (3 / 4 : ℝ) = (3 / 4) * 1 := (mul_one _).symm
            _ ≤ (1 - b) * a := mul_le_mul (by linarith) ha zero_le_one (by linarith)
        have he1 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 := by
          have h1' := pow_exp_le_factorial ht0 (by linarith : 0 < (1 - b) * a) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
          have hexp : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc, hexp]
          calc t * Real.exp (-((1 - b) * a * t)) ≤ 1 / ((1 - b) * a) := h1'
            _ ≤ 1 / (3 / 4 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) h1ba
            _ = 4 / 3 := by norm_num
        calc t * Real.exp (b * a * t) * ‖fullArtPincen a cc ψ t‖
            ≤ t * Real.exp (b * a * t) * ((2 * N ^ 2 / P) * Real.exp (-(a * t))) :=
              mul_le_mul_of_nonneg_left (hpin_cen_pt t ht0) (by positivity)
          _ = (2 * N ^ 2 / P) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) := by ring
          _ ≤ (2 * N ^ 2 / P) * (4 / 3) := mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = (8 / 3) * (N ^ 2 / P) := by ring
          _ ≤ 3 * (N ^ 2 / P) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 3 * N ^ 2 / P := by ring
      · simp only [fullArtPincen, ht0, ↓reduceIte, norm_zero, mul_zero]; positivity
    have hQp : |t| * Real.exp (b * a * |t|) * ‖K_pinQ t‖ ≤ N ^ 2 / P :=
      (hpin_pt t ht).trans (div_le_div_of_nonneg_right hN_le_N2 hP0.le)
    calc |t| * Real.exp (b * a * |t|) * ‖fullArtPin a cc ψ K_pinQ t‖
        ≤ |t| * Real.exp (b * a * |t|) * (‖K_pinQ t‖ + ‖fullArtPincen a cc ψ t‖) :=
          mul_le_mul_of_nonneg_left h1 hwt0
      _ = |t| * Real.exp (b * a * |t|) * ‖K_pinQ t‖ +
          |t| * Real.exp (b * a * |t|) * ‖fullArtPincen a cc ψ t‖ := by ring
      _ ≤ N ^ 2 / P + 3 * N ^ 2 / P := add_le_add hQp hpc
      _ = 4 * (N ^ 2 / P) := by ring
      _ ≤ C_p * (N ^ 2 / P) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold C_p
          have : 0 ≤ 3 + (c₂ + 1) + 8 * (1 + (c₂ + 1) + (c₂ + 1) / c₁ + (c₂ + 1) / c₁) +
            2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) := by positivity
          linarith
      _ = C_p * N ^ 2 / P := by ring

end FullArtDefs

/-- **Corollary `artificialv4:fullkernel`** (*Frozen filtered kernels for the full artificial
operator*, paper lines 17643–17738). -/
theorem artificialv4_fullkernel
    {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {a b c P ϖ c₁ c₂ N D_in G_in : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hN : 1 ≤ N) (hD_in : 0 ≤ D_in) (hG_in : 0 ≤ G_in) (hG_le : G_in / P ≤ D_in)
    {Fa : Y} (hFa : ‖Fa‖ ≤ N * P)
    (φ χ : Fin 2 → Y) (cc : Fin 2 → ℂ) (ψ : Fin 2 → U →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hχ : ∀ i, ‖χ i‖ ≤ N / P)
    (hψ : ∀ i, ‖ψ i‖ ≤ N * G_in)
    (W_P : ℝ → U →L[ℂ] Y) (k_P v_P : ℝ → U →L[ℂ] ℂ)
    (hW_meas : AEStronglyMeasurable W_P volume)
    (hk_meas : AEStronglyMeasurable k_P volume)
    (hv_meas : AEStronglyMeasurable v_P volume)
    (hQ_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖ ≤ N * (q.factorial : ℝ) * D_in / a ^ q)
    (hQ_L1 : Integrable W_P volume ∧ Integrable k_P volume ∧ Integrable v_P volume ∧
      ∫ t : ℝ, ‖v_P t‖ ≤ N * D_in)
    (hQ_pt : ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖W_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖k_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖v_P t‖ ≤ N * D_in)
    (K_pinQ : ℝ → U →L[ℂ] ℂ)
    (hpin_int : Integrable K_pinQ volume)
    (hpin_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ ≤ N * (q.factorial : ℝ) * (1 / P) / a ^ q)
    (hpin_pt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K_pinQ t‖ ≤ N / P)
    (hG_pin : G_in ≤ 1) :
    ∃ (W_full : ℝ → U →L[ℂ] Y) (k_full v_full K_pin_full : ℝ → U →L[ℂ] ℂ),
      (∀ ω : ℝ,
        let α : ℂ := ((ϖ - P : ℝ) : ℂ) / (P : ℂ)
        let fv : U →L[ℂ] ℂ := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • v_P s
        let fk : U →L[ℂ] ℂ := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • k_P s
        let fW : U →L[ℂ] Y := ∫ s : ℝ, Complex.exp (-(ω * s * I)) • W_P s
        let fϖ : ℂ := (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))
        let Δk : U →L[ℂ] ℂ := (α / (ϖ : ℂ) * fϖ) • fv
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • k_full t) =
          fk + Δk +
            ∑ i : Fin 2, ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • v_full t) =
          fv + (α * (1 - fϖ)) • fv +
            ∑ i : Fin 2, ((((ω : ℂ) * I * fϖ * cc i) / ((ω : ℂ) * I + (a : ℂ))) • ψ i) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_full t) =
          fW - (Δk.smulRight Fa) +
            ∑ i : Fin 2,
              (((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i)) -
                ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa)) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_pin_full t) =
          (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_pinQ t) +
            ∑ i : Fin 2, ((cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i)) ∧
      (∃ C_m : ℕ → ℝ, ∀ q : ℕ, 0 ≤ C_m q ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖v_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * (‖W_full t‖ + ‖k_full t‖ + ‖v_full t‖) ≤
          C_m q * (1 + a) * N ^ 3 * D_in / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖ ≤
          C_m q * N ^ 2 / (P * a ^ q)) ∧
      (∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * (‖W_full t‖ + ‖k_full t‖ + ‖v_full t‖) ≤
          C_p * (1 + a) * N ^ 3 * D_in ∧
        |t| * Real.exp (b * a * |t|) * ‖K_pin_full t‖ ≤ C_p * N ^ 2 / P) := by
  have ha0 : 0 < a := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hb0 : 0 < b := hc.trans hcb
  have hne : ϖ - a ≠ 0 := by linarith
  have hca0 : 0 ≤ c * a := by positivity
  have hca_ϖ : c * a ≤ ϖ / 2 := by nlinarith
  have hHv_mom : ∀ q : ℕ,
      AEStronglyMeasurable (causalExpConv ϖ v_P) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpConv ϖ v_P t‖ ≤
        (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * D_in / a ^ q := by
    intro q
    have h0 := hQ_mom 0
    have hq := hQ_mom q
    have h0_int : Integrable (fun s : ℝ => Real.exp (c * a * |s|) * ‖v_P s‖) volume := by
      simpa [pow_zero, one_mul] using h0.2.2.1
    have h0_le : ∫ s : ℝ, Real.exp (c * a * |s|) * ‖v_P s‖ ≤ N * D_in := by
      simpa [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] using h0.2.2.2.2.2
    obtain ⟨hm, hi, hle⟩ := causal_exp_conv_moments hϖ0 hca0 hca_ϖ hv_meas h0_int hq.2.2.1 h0_le hq.2.2.2.2.2
    refine ⟨hm, hi, hle.trans ?_⟩
    have hpow : (2 / ϖ) ^ q ≤ 1 / a ^ q := by
      have h1 : 2 / ϖ ≤ 1 / a := by rw [div_le_div_iff₀ hϖ0 ha0]; linarith
      calc (2 / ϖ) ^ q ≤ (1 / a) ^ q := pow_le_pow_left₀ (by positivity) h1 q
        _ = 1 / a ^ q := by rw [div_pow, one_pow]
    calc (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) * D_in / a ^ q +
            (2 / ϖ) ^ q * (q.factorial : ℝ) * (N * D_in))
        ≤ (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) * D_in / a ^ q +
            (1 / a ^ q) * (q.factorial : ℝ) * (N * D_in)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (q.factorial : ℝ)))
              (by positivity : 0 ≤ N * D_in))) (by positivity)
      _ = (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * D_in / a ^ q := by
          rw [pow_succ (2 : ℝ) (q + 1)]; ring
  have hHv_int : Integrable (causalExpConv ϖ v_P) volume := by
    obtain ⟨hm, hi0, -⟩ := hHv_mom 0
    refine hi0.mono' hm (Eventually.of_forall fun t => ?_)
    simp only [pow_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  refine ⟨fullArtW P ϖ a Fa χ cc ψ W_P v_P, fullArtK P ϖ a cc ψ k_P v_P,
    fullArtV P ϖ a cc ψ v_P, fullArtPin a cc ψ K_pinQ,
    fun ω => fullArt_fourier ha0 hϖ0 hne φ χ cc ψ hsplit W_P k_P v_P K_pinQ
      hQ_L1.1 hQ_L1.2.1 hQ_L1.2.2.1 hHv_int hpin_int ω,
    fullArt_moments ha hP hc (by linarith) hc₁ hϖa hϖ1 hϖ2 hN hD_in hG_in hG_le hG_pin
      hFa φ χ cc ψ hsplit hcc hχ hψ W_P k_P v_P K_pinQ hW_meas hk_meas hv_meas
      hpin_int.aestronglyMeasurable hQ_mom hHv_mom hpin_mom,
    fullArt_pointwise ha hP hb0 hb hc₁ hϖa hϖ1 hϖ2 hN hD_in hG_in hG_le hG_pin
      hFa φ χ cc ψ hsplit hcc hχ hψ W_P k_P v_P K_pinQ hQ_L1.2.2.1 hQ_L1.2.2.2 hQ_pt hpin_pt⟩

end FullArtificialKernel

end ThermoBlowup.Wave2
