/-
Copyright (c) 2026. All rights reserved.

# Track D (D1, Part A): Foundational objects for the forward-time setting (Parts V–VII)

This file defines the base analytic objects used across Parts V–VII of the paper
*Finite-time blowup with bounded fuel in a thermo-diffusive system* (namespace `ThermoBlowup.Dyn`),
reusing the project's existing definitions (`Defs`, `Parameters`, `Chart`, `Shooting`, `MainTheorem`,
`ColdExistence`, `CriticalChartFamily`, `FuelCommonFamily`, `PreparedFamily`, `CoupledOp`,
`RieszProj`, `OUFunctions`, `InnerProfile`, `ColdRaw`):

* `PosPoly`: positive polynomials `N(a)` with nonnegative coefficients and their reciprocals
  `1 / N(a)` (paper lines 25305, 29721, 30462–30470), together with monotonicity and derivative
  lemmas needed in Step 2 of Theorem `rc9:main`.
* Smooth cutoffs and weights (`IsPhysCutoff` / `physCutoff`, `IsPinWeight` / `pinWeight`,
  `IsKappa1` / `kappa1Cutoff`, `IsKappa2` / `kappa2Cutoff`, `truncOp`, `CutsData`) with explicit
  constructions and verified properties (no `opaque` placeholders).
* Canonical constructed reference family objects (`canonK`, `canonK'`, `refA`, `refMu`, `refP`,
  `profF`, `profF'`, `profW`, `profW'`, `profEvalE`, `refFaU`, `refFaV`, `refF0U`, `refSdotU`,
  `refSdotV`, `refFaDotU`, `refFaDotV`, `etaCoord`, `cutPoint`, `stripSet`, `deltaScale`,
  `ambientS`, `deltaFlat`).
* Function-level norms for dynamic perturbations (`xNorm`, `xNuNorm`, `xNuMass`, `xTildeNorm`,
  `x2Norm`, `stripSupFn`, `y0FnNorm`, `calYFnNorm`, `prepFnNorm` = `ThermoBlowup.prepNorm`).
* `ModeIdx`: index type for the five distinguished eigenvalues of `𝓛_β` in `Re z ≥ -a / 32`.
  (The operator-level five-mode spectral package and `augOp` live in `DynStmt2.lean`, importing
  the shared Round 10 definitions from `R10Defs.lean` and `SemigroupAug.lean`.)
-/
import ThermoBlowup.Defs
import ThermoBlowup.Parameters
import ThermoBlowup.Statement
import ThermoBlowup.Chart
import ThermoBlowup.Shooting
import ThermoBlowup.MainTheorem
import ThermoBlowup.Corollaries
import ThermoBlowup.ColdExistence
import ThermoBlowup.CriticalChartFamily
import ThermoBlowup.FuelCommonFamily
import ThermoBlowup.PreparedFamily
import ThermoBlowup.InnerProfile
import ThermoBlowup.ColdRaw
import ThermoBlowup.ChartDAE

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Positive polynomials `N(a)` and reciprocal polynomials `1 / N(a)` -/

/-- A fixed polynomial `N(a) = ∑_{k=0}^d c_k a^k` with nonnegative coefficients and strictly
positive constant term `c_0 > 0` (paper lines 25305, 29721, 30462–30470).

Such polynomials are strictly positive and nondecreasing on `[0, ∞)`, and their reciprocals
`1 / N(a)` are strictly positive and nonincreasing on `[0, ∞)` with
`|(d/ds) log(1 / N(a(s)))| ≤ (deg N) |a'(s)| / a(s)`. -/
structure PosPoly where
  /-- Degree upper bound. -/
  deg : ℕ
  /-- Coefficients `c_k` for `k : ℕ`. -/
  coeff : ℕ → ℝ
  /-- All coefficients are nonnegative. -/
  nonneg : ∀ k, 0 ≤ coeff k
  /-- The constant term is strictly positive. -/
  pos_zero : 0 < coeff 0
  /-- Coefficients above `deg` vanish. -/
  vanish : ∀ k, deg < k → coeff k = 0

namespace PosPoly

/-- Evaluation `N(a) = ∑_{k=0}^deg c_k a^k`. -/
def eval (p : PosPoly) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * a ^ k

/-- Formal derivative evaluation `N'(a) = ∑_{k=1}^deg k c_k a^{k-1}`. -/
def derivEval (p : PosPoly) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.deg + 1), (k : ℝ) * p.coeff k * a ^ (k - 1)

/-- Reciprocal polynomial `1 / N(a)` (paper lines 30467–30469). -/
noncomputable def recip (p : PosPoly) (a : ℝ) : ℝ := (p.eval a)⁻¹

/-- Constant positive polynomial `a ↦ c` (`c > 0`). -/
def const (c : ℝ) (hc : 0 < c) : PosPoly where
  deg := 0
  coeff := fun k => if k = 0 then c else 0
  nonneg := fun k => by split_ifs <;> linarith
  pos_zero := by simp [hc]
  vanish := fun k hk => by simp [Nat.ne_of_gt hk]

/-- Linear positive polynomial `a ↦ c₀ + c₁ a` (`c₀ > 0`, `c₁ ≥ 0`). -/
def linear (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) : PosPoly where
  deg := 1
  coeff := fun k => if k = 0 then c₀ else if k = 1 then c₁ else 0
  nonneg := fun k => by split_ifs <;> linarith
  pos_zero := by simp [hc₀]
  vanish := fun k hk => by
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [h0, h1]

/-- Sum of two positive polynomials. -/
def add (p q : PosPoly) : PosPoly where
  deg := max p.deg q.deg
  coeff := fun k => p.coeff k + q.coeff k
  nonneg := fun k => add_nonneg (p.nonneg k) (q.nonneg k)
  pos_zero := add_pos p.pos_zero q.pos_zero
  vanish := fun k hk => by
    have hp : p.deg < k := lt_of_le_of_lt (le_max_left _ _) hk
    have hq : q.deg < k := lt_of_le_of_lt (le_max_right _ _) hk
    rw [p.vanish k hp, q.vanish k hq, add_zero]

/-- Positive scalar multiple `c • p` (`c > 0`). -/
def smulPos (c : ℝ) (hc : 0 < c) (p : PosPoly) : PosPoly where
  deg := p.deg
  coeff := fun k => c * p.coeff k
  nonneg := fun k => mul_nonneg hc.le (p.nonneg k)
  pos_zero := mul_pos hc p.pos_zero
  vanish := fun k hk => by rw [p.vanish k hk, mul_zero]

/-- Product of two positive polynomials (Cauchy product). -/
def mul (p q : PosPoly) : PosPoly where
  deg := p.deg + q.deg
  coeff := fun k => ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i)
  nonneg := fun k => Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (q.nonneg (k - i))
  pos_zero := by simp [mul_pos p.pos_zero q.pos_zero]
  vanish := fun k hk => by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hp : p.deg < i
    · rw [p.vanish i hp, zero_mul]
    · have hq : q.deg < k - i := by omega
      rw [q.vanish (k - i) hq, mul_zero]

/-- The monomial envelope `a ↦ C (1 + a)^k` (`C > 0`). -/
def oneAddPow (C : ℝ) (hC : 0 < C) : ℕ → PosPoly
  | 0 => const C hC
  | k + 1 => mul (oneAddPow C hC k) (linear 1 1 one_pos zero_le_one)

/-- A positive polynomial dominating both `p` and `q` on `[0, ∞)` (namely `p + q`). -/
def maxPoly (p q : PosPoly) : PosPoly := p.add q

/-- Raising a positive polynomial to a natural power `p^n`. -/
def pow (p : PosPoly) : ℕ → PosPoly
  | 0 => const 1 one_pos
  | n + 1 => (p.pow n).mul p

lemma eval_eq_sum_of_ge (p : PosPoly) {n : ℕ} (hn : p.deg ≤ n) (a : ℝ) :
    p.eval a = ∑ k ∈ Finset.range (n + 1), p.coeff k * a ^ k := by
  unfold eval
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [p.vanish k (by omega), zero_mul]

lemma eval_const (c : ℝ) (hc : 0 < c) (a : ℝ) : (const c hc).eval a = c := by
  simp [const, eval]

lemma eval_linear (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (a : ℝ) :
    (linear c₀ c₁ hc₀ hc₁).eval a = c₀ + c₁ * a := by
  simp [linear, eval, Finset.sum_range_succ]

lemma eval_add (p q : PosPoly) (a : ℝ) : (p.add q).eval a = p.eval a + q.eval a := by
  rw [eval_eq_sum_of_ge p (le_max_left p.deg q.deg),
    eval_eq_sum_of_ge q (le_max_right p.deg q.deg)]
  unfold add eval
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma eval_smulPos (c : ℝ) (hc : 0 < c) (p : PosPoly) (a : ℝ) :
    (p.smulPos c hc).eval a = c * p.eval a := by
  unfold smulPos eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma eval_mul (p q : PosPoly) (a : ℝ) : (p.mul q).eval a = p.eval a * q.eval a := by
  unfold mul eval
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  have h1 : ∑ k ∈ Finset.range (p.deg + q.deg + 1),
      ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) * a ^ k =
      ∑ x ∈ Finset.range (p.deg + 1) ×ˢ Finset.range (q.deg + 1),
        p.coeff x.1 * a ^ x.1 * (q.coeff x.2 * a ^ x.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨k, i⟩ hki hne
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      simp only [Finset.mem_product, Finset.mem_range]
      have hpi : i ≤ p.deg := by
        by_contra h
        push Not at h
        exact hne (by rw [p.vanish i h, zero_mul, zero_mul])
      have hqj : k - i ≤ q.deg := by
        by_contra h
        push Not at h
        exact hne (by rw [q.vanish (k - i) h, mul_zero, zero_mul])
      exact ⟨by omega, by omega⟩
    · rintro ⟨k₁, i₁⟩ h₁ _ ⟨k₂, i₂⟩ h₂ _ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hsub⟩ := heq
      have hk : k₁ = k₂ := by omega
      subst hk
      rfl
    · rintro ⟨i, j⟩ hij hne
      simp only [Finset.mem_product, Finset.mem_range] at hij
      refine ⟨⟨i + j, i⟩, ?_, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro h0
        apply hne
        have : p.coeff i * a ^ i * (q.coeff j * a ^ j) =
            p.coeff i * q.coeff ((i + j) - i) * a ^ (i + j) := by
          rw [Nat.add_sub_cancel_left, pow_add]; ring
        rw [this]; exact h0
      · simp
    · rintro ⟨k, i⟩ hki _
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      have : i + (k - i) = k := by omega
      conv_lhs => rw [← this, pow_add]
      rw [Nat.add_sub_cancel_left]
      ring
  rw [h1, Finset.sum_product]

lemma eval_oneAddPow (C : ℝ) (hC : 0 < C) (k : ℕ) (a : ℝ) :
    (oneAddPow C hC k).eval a = C * (1 + a) ^ k := by
  induction k with
  | zero => simp [oneAddPow, eval_const]
  | succ k ih =>
    simp only [oneAddPow, eval_mul, ih, eval_linear, one_mul, pow_succ]
    ring

lemma eval_pow (p : PosPoly) (n : ℕ) (a : ℝ) : (p.pow n).eval a = (p.eval a) ^ n := by
  induction n with
  | zero => simp [pow, eval_const]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

lemma eval_ge_const (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : p.coeff 0 ≤ p.eval a := by
  unfold eval
  have h0 : 0 ∈ Finset.range (p.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have := Finset.single_le_sum (f := fun k => p.coeff k * a ^ k)
    (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k)) h0
  simpa using this

lemma eval_pos (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : 0 < p.eval a :=
  lt_of_lt_of_le p.pos_zero (p.eval_ge_const ha)

lemma eval_nonneg (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ p.eval a :=
  (p.eval_pos ha).le

lemma eval_mono (p : PosPoly) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (h : a₁ ≤ a₂) :
    p.eval a₁ ≤ p.eval a₂ := by
  unfold eval
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁ h k) (p.nonneg k)

lemma eval_le_maxPoly_left (p q : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    p.eval a ≤ (p.maxPoly q).eval a := by
  rw [maxPoly, eval_add]
  linarith [q.eval_nonneg ha]

lemma eval_le_maxPoly_right (p q : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    q.eval a ≤ (p.maxPoly q).eval a := by
  rw [maxPoly, eval_add]
  linarith [p.eval_nonneg ha]

lemma derivEval_nonneg (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ p.derivEval a := by
  unfold derivEval
  exact Finset.sum_nonneg fun k _ => by positivity [p.nonneg k]

lemma hasDerivAt_eval (p : PosPoly) (a : ℝ) : HasDerivAt p.eval (p.derivEval a) a := by
  unfold eval derivEval
  have h := HasDerivAt.sum (u := Finset.range (p.deg + 1)) fun k _ =>
    ((hasDerivAt_pow k a).const_mul (p.coeff k))
  convert h using 1
  · funext x; simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma contDiff_eval (p : PosPoly) : ContDiff ℝ ∞ p.eval := by
  unfold eval
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

lemma continuous_eval (p : PosPoly) : Continuous p.eval :=
  p.contDiff_eval.continuous

lemma recip_pos (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : 0 < p.recip a :=
  inv_pos.mpr (p.eval_pos ha)

lemma recip_le_one (p : PosPoly) (h1 : 1 ≤ p.coeff 0) {a : ℝ} (ha : 0 ≤ a) :
    p.recip a ≤ 1 := by
  unfold recip
  exact inv_le_one_of_one_le₀ (le_trans h1 (p.eval_ge_const ha))

lemma recip_anti (p : PosPoly) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (h : a₁ ≤ a₂) :
    p.recip a₂ ≤ p.recip a₁ :=
  inv_anti₀ (p.eval_pos ha₁) (p.eval_mono ha₁ h)

/-- Step 2 of `rc9:main` (paper lines 30632–30637): multiplying a nonnegative function `g` with
positive right derivative at `s` by `(p(a(t)))²`, where `p : PosPoly` and `a` is nondecreasing
with `a(s) ≥ 0`, strictly preserves positivity of the right derivative. -/
lemma hasDerivWithinAt_mul_sq_pos (p : PosPoly) {a g : ℝ → ℝ} {s a' d : ℝ}
    (ha0 : 0 ≤ a s) (ha : HasDerivWithinAt a a' (Ici s) s) (ha' : 0 ≤ a')
    (hg0 : 0 ≤ g s) (hg : HasDerivWithinAt g d (Ici s) s) (hd : 0 < d) :
    ∃ d' > 0, HasDerivWithinAt (fun t => (p.eval (a t)) ^ 2 * g t) d' (Ici s) s := by
  have hp : HasDerivWithinAt (fun t => p.eval (a t)) (p.derivEval (a s) * a') (Ici s) s :=
    (p.hasDerivAt_eval (a s)).comp_hasDerivWithinAt s ha
  have hp2 : HasDerivWithinAt (fun t => (p.eval (a t)) ^ 2)
      (2 * p.eval (a s) * (p.derivEval (a s) * a')) (Ici s) s := by
    have h := hp.fun_pow 2
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using h
  have hprod := hp2.mul hg
  refine ⟨2 * p.eval (a s) * (p.derivEval (a s) * a') * g s + p.eval (a s) ^ 2 * d, ?_, hprod⟩
  have h1 : 0 ≤ 2 * p.eval (a s) * (p.derivEval (a s) * a') * g s :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (p.eval_nonneg ha0))
      (mul_nonneg (p.derivEval_nonneg ha0) ha')) hg0
  have h2 : 0 < p.eval (a s) ^ 2 * d := mul_pos (sq_pos_of_pos (p.eval_pos ha0)) hd
  linarith

/-- Logarithmic derivative bound `0 ≤ p'(a) / p(a) ≤ (deg p) / a` for `a > 0`
(paper line 30469). -/
lemma derivEval_div_eval_le (p : PosPoly) {a : ℝ} (ha : 0 < a) :
    p.derivEval a / p.eval a ≤ (p.deg : ℝ) / a := by
  rw [div_le_div_iff₀ (p.eval_pos ha.le) ha]
  have h1 : p.derivEval a * a = ∑ k ∈ Finset.range (p.deg + 1), (k : ℝ) * (p.coeff k * a ^ k) := by
    unfold derivEval
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [h1]
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk_le : (k : ℝ) ≤ p.deg := by exact_mod_cast Nat.lt_succ_iff.mp hk
  exact mul_le_mul_of_nonneg_right hk_le (mul_nonneg (p.nonneg k) (pow_nonneg ha.le k))

end PosPoly

/-! ### Explicit smooth cutoffs, pin weight, truncation operator, and cut ordering -/

/-- A fixed even smooth physical cutoff `χ ∈ C_c^∞(ℝ; [0, 1])` equal to `1` on `|X| ≤ R` and
`0` on `|X| ≥ 2R` (paper lines 24234–24236, 29710). -/
def IsPhysCutoff (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ X, χ (-X) = χ X) ∧ (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) ∧
    (∀ X, |X| ≤ R → χ X = 1) ∧ (∀ X, 2 * R ≤ |X| → χ X = 0)

/-- Concrete smooth physical cutoff `χ_R(X) = smoothTransition((4R² - X²) / (3R²))`. -/
noncomputable def physCutoff (R X : ℝ) : ℝ :=
  smoothTransition ((4 * R ^ 2 - X ^ 2) / (3 * R ^ 2))

lemma isPhysCutoff_physCutoff {R : ℝ} (hR : 0 < R) : IsPhysCutoff R (physCutoff R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold physCutoff
    exact (smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.sub (contDiff_id.pow 2)).div_const (3 * R ^ 2)))
  · intro X; simp [physCutoff]
  · intro X; exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · intro X hX
    unfold physCutoff
    apply smoothTransition.one_of_one_le
    rw [one_le_div (by positivity)]
    have hsq : X ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg X) hX 2
    nlinarith
  · intro X hX
    unfold physCutoff
    apply smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hsq : (2 * R) ^ 2 ≤ X ^ 2 := by
      have h1 : (2 * R) ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
      rwa [sq_abs] at h1
    nlinarith

lemma physCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (physCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) ?_
  intro X hX
  rw [Function.mem_support] at hX
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hge : 2 * R ≤ |X| := by
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hX ((isPhysCutoff_physCutoff hR).2.2.2.2 X hge)

/-- A fixed smooth pin weight `wPin ∈ C_c^∞((-1, 1))` with `d₀ = ∫ wPin(η) ϑ'(η) dη ≠ 0`
(paper lines 17348–17355, `HighCoeffStated.lean`). -/
def IsPinWeight (wPin : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ wPin ∧ (∀ η, 1 ≤ |η| → wPin η = 0) ∧ (∫ η, wPin η * deriv innerTheta η) ≠ 0

/-- Concrete smooth pin weight `wPin(η) = smoothTransition(1 - 4η²)`, supported in `[-1/2, 1/2]`. -/
noncomputable def pinWeight (η : ℝ) : ℝ := smoothTransition (1 - 4 * η ^ 2)

lemma pinWeight_zero_of_half {η : ℝ} (hη : 1 / 2 ≤ |η|) : pinWeight η = 0 := by
  unfold pinWeight
  apply smoothTransition.zero_of_nonpos
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ η ^ 2 := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ |η| ^ 2 := pow_le_pow_left₀ (by positivity) hη 2
    rwa [sq_abs] at h1
  nlinarith

lemma innerF_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < innerF t := by
  unfold innerF
  have h1 : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
  have h2 : (1 + t) * Real.exp (-t) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
    linarith
  linarith

lemma isPinWeight_pinWeight : IsPinWeight pinWeight := by
  have hcd : ContDiff ℝ ∞ pinWeight :=
    (smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hsupp : ∀ η, 1 ≤ |η| → pinWeight η = 0 := fun η hη =>
    pinWeight_zero_of_half (by linarith)
  refine ⟨hcd, hsupp, ?_⟩
  -- `g(η) := -(pinWeight η * deriv innerTheta η) = pinWeight η * √(innerF (innerTheta η)) ≥ 0`
  -- is continuous, compactly supported, and strictly positive at `0`, so its integral is `> 0`.
  set g : ℝ → ℝ := fun η => pinWeight η * √(innerF (innerTheta η)) with hgdef
  have hderiv : ∀ η, deriv innerTheta η = -√(innerF (innerTheta η)) := fun η =>
    (hasDerivAt_innerTheta η).deriv
  have heq : (fun η => pinWeight η * deriv innerTheta η) = fun η => -g η := by
    funext η; rw [hderiv η, hgdef]; ring
  rw [heq, integral_neg]
  suffices hpos : 0 < ∫ η, g η by linarith
  have hg_cont : Continuous g := by
    unfold g
    refine hcd.continuous.mul ?_
    refine Real.continuous_sqrt.comp ?_
    unfold innerF
    exact continuous_const.sub ((continuous_const.add continuous_innerTheta).mul
      (Real.continuous_exp.comp continuous_innerTheta.neg))
  have hg_nn : ∀ η, 0 ≤ g η := fun η =>
    mul_nonneg (smoothTransition.nonneg _) (Real.sqrt_nonneg _)
  have hg0 : 0 < g 0 := by
    unfold g pinWeight
    have hst : smoothTransition (1 - 4 * (0 : ℝ) ^ 2) = 1 :=
      smoothTransition.one_of_one_le (by norm_num)
    rw [hst, one_mul]
    exact Real.sqrt_pos.mpr (innerF_pos_of_pos (innerTheta_pos 0))
  have hg_cs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
    intro η hη
    rw [Function.mem_support] at hη
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hge : 1 ≤ |η| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hη (by simp [g, hsupp η hge])
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cs
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2) (by linarith)
  have hsub : ∀ η ∈ Icc (-δ / 2) (δ / 2), g 0 / 2 ≤ g η := by
    intro η hη
    have hd : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hη.1, hη.2]
    have hdist := hball hd
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hle : ∫ η in Icc (-δ / 2) (δ / 2), g 0 / 2 ≤ ∫ η in Icc (-δ / 2) (δ / 2), g η := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
      measurableSet_Icc hsub
  have hle2 : ∫ η in Icc (-δ / 2) (δ / 2), g η ≤ ∫ η, g η :=
    setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
  have hval : ∫ _ in Icc (-δ / 2) (δ / 2), g 0 / 2 = δ * (g 0 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hδg : 0 < δ * (g 0 / 2) := mul_pos hδ (by linarith)
  linarith

/-- Smooth cutoff `ϰ₁(x)` equal to `1` for `x ≤ X_c` and `0` for `x ≥ X_c + 1`
(paper lines 28956–28957). -/
def IsKappa1 (Xc : ℝ) (κ₁ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ κ₁ ∧ (∀ x, 0 ≤ κ₁ x ∧ κ₁ x ≤ 1) ∧
    (∀ x, x ≤ Xc → κ₁ x = 1) ∧ (∀ x, Xc + 1 ≤ x → κ₁ x = 0)

/-- Concrete smooth cutoff `ϰ₁(x) = smoothTransition(X_c + 1 - x)`. -/
noncomputable def kappa1Cutoff (Xc x : ℝ) : ℝ := smoothTransition (Xc + 1 - x)

lemma isKappa1_kappa1Cutoff (Xc : ℝ) : IsKappa1 Xc (kappa1Cutoff Xc) := by
  refine ⟨(smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id),
    fun x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun x hx => smoothTransition.one_of_one_le (by linarith),
    fun x hx => smoothTransition.zero_of_nonpos (by linarith)⟩

/-- Smooth cutoff `ϰ₂(η)` equal to `1` for `η ≤ 2 Z_f` and `0` for `η ≥ 2 Z_f + 1`
(paper lines 28957–28958). -/
def IsKappa2 (Zf : ℝ) (κ₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ κ₂ ∧ (∀ η, 0 ≤ κ₂ η ∧ κ₂ η ≤ 1) ∧
    (∀ η, η ≤ 2 * Zf → κ₂ η = 1) ∧ (∀ η, 2 * Zf + 1 ≤ η → κ₂ η = 0)

/-- Concrete smooth cutoff `ϰ₂(η) = smoothTransition(2 Z_f + 1 - η)`. -/
noncomputable def kappa2Cutoff (Zf η : ℝ) : ℝ := smoothTransition (2 * Zf + 1 - η)

lemma isKappa2_kappa2Cutoff (Zf : ℝ) : IsKappa2 Zf (kappa2Cutoff Zf) := by
  refine ⟨(smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id),
    fun η => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun η hη => smoothTransition.one_of_one_le (by linarith),
    fun η hη => smoothTransition.zero_of_nonpos (by linarith)⟩

/-- The truncation operator `𝖳(y_u, y_v)(x) = (ϰ₁(x) ϰ₂(c₀ + P(x - 1)) y_u(x), ϰ₁(x) y_v(x))`
used to construct the four-parameter family of data (paper line 28963). -/
noncomputable def truncOp (κ₁ κ₂ : ℝ → ℝ) (P : ℝ) (yu yv : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x => κ₁ x * κ₂ (innerC0 + P * (x - 1)) * yu x, fun x => κ₁ x * yv x)

/-- The ordered orders and logarithmic cuts `(K1)–(K4)` of Section `rc9:data` and step `(0)` of
Section `rc9:mainsec` (paper lines 29629–29669, 30412–30425). -/
structure CutsData where
  /-- Prepared tail order `H ≥ 6`. -/
  H : ℝ
  /-- Prepared spatial exponent `J_sp ≥ 4`. -/
  Jsp : ℝ
  /-- Order of negligibility `H₀ ≥ 8` (`(K1)`). -/
  H0 : ℝ
  /-- Spatial truncation radius `X_c` with `X_c² ≥ 2 H₀ + 2 H + 14` (`(K1)`). -/
  Xc : ℝ
  /-- Hot fuel suppression order `J_f ≥ H` (`(0)`). -/
  Jf : ℝ
  /-- Column fuel-tail cut `K_f > 0` (`(K2)`). -/
  Kf : ℝ
  /-- Absorbing-strip left and right cuts `k_L < k_R` (`(K3)`). -/
  kL : ℝ
  kR : ℝ
  /-- Hot fuel gradient buffer cuts `K₀ < K₁` (`(K3)`). -/
  K0 : ℝ
  K1 : ℝ
  /-- Hot temperature gradient cuts `K_h < K_g` (`(K3)`). -/
  Kh : ℝ
  Kg : ℝ
  /-- Cold cut `K_c > 0` (`(K3)`). -/
  Kc : ℝ
  /-- Own-profile source cut `K_in` (`(K4)`). -/
  Kin : ℝ
  /-- Observation strip width `M` (`(K4)`). -/
  M : ℝ
  /-- Frozen kernel input cut `K_out = 8 (K_in + |c₀| + 1)` (`(K4)`). -/
  Kout : ℝ
  /-- Analysis cut `K` for `Z = K log P` (`(K4)`). -/
  K : ℝ
  /-- Physical cutoff radius `R > 0`. -/
  R : ℝ
  /-- Compact range `[K_-, K_+]` for initial `K₀` (paper line 25367). -/
  Kminus : ℝ
  Kplus : ℝ
  hH : 6 ≤ H
  hJsp : 4 ≤ Jsp
  hH0 : 8 ≤ H0
  hXc_pos : 0 < Xc
  hXc_sq : 2 * H0 + 2 * H + 14 ≤ Xc ^ 2
  hJf : H ≤ Jf
  hKf : 0 < Kf
  hkL : 2 * Kf + 2 < kL
  hkLR : kL < kR
  hK0 : 2 * Kf + 2 < K0
  hK01 : K0 < K1
  hKh : 2 * Kf + 2 < Kh
  hKhg : Kh < Kg
  hKc : 0 < Kc
  hKin_gt_K1 : K1 < Kin
  hKin_gt_Kg : Kg < Kin
  hKin_gt_kR : kR < Kin
  hKin_gt_prof : 20 * (H + 1) + 6 ≤ Kin
  hM_pos : 0 < M
  hM_gt_Kin : Kin + 2 < M
  hM_gt_Kc : Kc + 2 < M
  hKout_eq : Kout = 8 * (Kin + |innerC0| + 1)
  hK_ge_out : Kout + 2 ≤ K
  hK_ge_M : 4 * (M + 1) + 3 * |innerC0| + 1 ≤ K
  hK_ge_Kf : 8 * Kf + 8 ≤ K
  hR_pos : 0 < R
  hKminus_pos : 0 < Kminus
  hKmp : Kminus ≤ Kplus

lemma CutsData.Kin_le_Kout (C : CutsData) : C.Kin ≤ C.Kout := by
  rw [C.hKout_eq]
  have h1 : 0 ≤ |innerC0| := abs_nonneg _
  have h2 : 0 < C.Kin := lt_trans (lt_trans (by linarith [C.hKf]) C.hK0)
    (lt_trans C.hK01 C.hKin_gt_K1)
  linarith

lemma CutsData.five_lt_Xc (C : CutsData) : 5 < C.Xc := by
  have h1 : (25 : ℝ) < C.Xc ^ 2 := by linarith [C.hH, C.hH0, C.hXc_sq]
  nlinarith [C.hXc_pos]

/-! ### Canonical constructed reference family & dynamic scales -/

/-- Canonical cold ODE family `(K_σ, K'_σ)` given by `ThermoBlowup.exists_coldFamily`
(unique on `[0, ∞)` by `ColdSol.cold_unique`). -/
noncomputable def canonK : ℝ → ℝ → ℝ := Classical.choose exists_coldFamily

/-- Canonical derivative family `K'_σ` paired with `canonK`. -/
noncomputable def canonK' : ℝ → ℝ → ℝ := Classical.choose (Classical.choose_spec exists_coldFamily)

/-- Proof that `(canonK, canonK')` is a `ColdFamily`. -/
theorem canonColdFamily : ColdFamily canonK canonK' :=
  Classical.choose_spec (Classical.choose_spec exists_coldFamily)

/-- Reference drift parameter `a(β)` of the constructed family (paper line 25298). -/
noncomputable def refA (ν β : ℝ) : ℝ := famA canonK canonK' ν β

/-- Reference fuel-loss constant `μ(β)` of the constructed family (paper line 25299). -/
noncomputable def refMu (ν β : ℝ) : ℝ := famMu canonK canonK' ν β

/-- Reference scale `P = P_b = P_*(a(β))` (paper line 25299). -/
noncomputable def refP (ν β : ℝ) : ℝ := Pstar (refA ν β)

/-- Logarithmic parameter derivative `β ∂_β g(β)` (paper line 25292). -/
noncomputable def refDot (g : ℝ → ℝ) (β : ℝ) : ℝ := β * deriv g β

/-- The tube scale `Δ = M₀(a) β^{1-p}` (paper line 25301). -/
noncomputable def deltaScale (M₀ : PosPoly) (ρ : ℕ) (a β : ℝ) : ℝ :=
  M₀.eval a * β ^ (1 - pExp ρ)

/-- The smaller ambient scale `𝒮 = Δ + P Δ²` of the sharpened tube `uc8:tube`
(paper lines 25311, 27748). -/
noncomputable def ambientS (P Δ : ℝ) : ℝ := Δ + P * Δ ^ 2

/-- The frame exponent `ω₀ = (p - 1) / 4` (paper line 27752). -/
noncomputable def omega0 (ρ : ℕ) : ℝ := (pExp ρ - 1) / 4

/-- The frame scale `Δ_♭ = Δ P^{-ω₀}` (paper line 27752). -/
noncomputable def deltaFlat (ρ : ℕ) (P Δ : ℝ) : ℝ := Δ * P ^ (-omega0 ρ)

/-- Even extension of the constructed reference fuel profile `f_β(x)` on `ℝ`. -/
noncomputable def profF (ν β x : ℝ) : ℝ :=
  asmF canonK canonK' β ν (mZero canonK canonK' β ν) |x|

/-- Odd extension of the spatial derivative `f'_β(x)` on `ℝ`. -/
noncomputable def profF' (ν β x : ℝ) : ℝ :=
  if 0 ≤ x then asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x
  else -asmF' canonK canonK' β ν (mZero canonK canonK' β ν) (-x)

/-- Even extension of the constructed reference thermal profile `w_{0,β}(x)` on `ℝ`. -/
noncomputable def profW (ν β x : ℝ) : ℝ :=
  asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x|

/-- Odd extension of the spatial derivative `w'_{0,β}(x)` on `ℝ`. -/
noncomputable def profW' (ν β x : ℝ) : ℝ :=
  if 0 ≤ x then asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x
  else -asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (-x)

/-- The reaction coefficient `E_β(x) = exp(w_{0,β}(x))` (paper line 25314), agreeing with
`profE` on `x ≥ 0`. -/
noncomputable def profEvalE (ν β x : ℝ) : ℝ := Real.exp (profW ν β x)

lemma profEvalE_eq_profE {ν β x : ℝ} (hx : 0 ≤ x) :
    profEvalE ν β x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x := by
  unfold profEvalE profW profE
  rw [abs_of_nonneg hx, max_eq_left hx]

/-- The dilation operator `D g(x) = -x ∂_x g(x)` (paper line 25314). -/
noncomputable def dilOp (g : ℝ → ℝ) (x : ℝ) : ℝ := -(x * deriv g x)

/-- Fuel component of the reference scaling column `F_a = D S - 2 J_T = (-x f', -x w' - 2)`
(paper line 25315). -/
noncomputable def refFaU (ν β x : ℝ) : ℝ := -(x * profF' ν β x)

/-- Temperature component of `F_a = (-x f', -x w' - 2)` (paper line 25315). -/
noncomputable def refFaV (ν β x : ℝ) : ℝ := -(x * profW' ν β x) - 2

/-- Fuel component of `F₀ = (f, 0)` (paper line 25314). -/
noncomputable def refF0U (ν β x : ℝ) : ℝ := profF ν β x

/-- Temperature component of `F₀ = (f, 0)` (paper line 25314). -/
def refF0V (_ν _β _x : ℝ) : ℝ := 0

/-- Fuel component of `Ṡ = (ḟ, ẇ₀) = (β ∂_β f, β ∂_β w₀)` (paper lines 25292, 25314). -/
noncomputable def refSdotU (ν β x : ℝ) : ℝ := refDot (fun β' => profF ν β' x) β

/-- Temperature component of `Ṡ = (ḟ, ẇ₀)` (paper lines 25292, 25314). -/
noncomputable def refSdotV (ν β x : ℝ) : ℝ := refDot (fun β' => profW ν β' x) β

/-- Fuel component of `Ḟ_a = β ∂_β F_a` (paper line 25843). -/
noncomputable def refFaDotU (ν β x : ℝ) : ℝ := refDot (fun β' => refFaU ν β' x) β

/-- Temperature component of `Ḟ_a = β ∂_β F_a` (paper line 25843). -/
noncomputable def refFaDotV (ν β x : ℝ) : ℝ := refDot (fun β' => refFaV ν β' x) β

/-- Inner reaction-layer coordinate `η = c₀ + P (x - 1)` (paper line 25326). -/
noncomputable def etaCoord (P x : ℝ) : ℝ := innerC0 + P * (x - 1)

/-- Logarithmic cut point `x(K) = 1 + (K log P - c₀) / P` (paper line 25334). -/
noncomputable def cutPoint (k P : ℝ) : ℝ := 1 + (k * Real.log P - innerC0) / P

/-- Logarithmic observation strip `I_M = {x ≥ 0 : |c₀ + P (x - 1)| ≤ M log P}`
(paper line 25326). -/
noncomputable def stripSet (P M : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ |etaCoord P x| ≤ M * Real.log P}

lemma cutPoint_mono {k₁ k₂ P : ℝ} (hP : 1 ≤ P) (hk : k₁ ≤ k₂) :
    cutPoint k₁ P ≤ cutPoint k₂ P := by
  unfold cutPoint
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  have hnum : k₁ * Real.log P - innerC0 ≤ k₂ * Real.log P - innerC0 := by
    nlinarith
  linarith [div_le_div_of_nonneg_right hnum hP0.le]

/-! ### Function-level weights and norms for dynamic fields -/

/-- Natural fuel Gaussian weight `m_ν(x) = exp(-a L x² / 2) = exp(-a x² / (2ν))`
(paper line 25313). -/
noncomputable def gwNu (a ν x : ℝ) : ℝ := Real.exp (-(a / ν * x ^ 2) / 2)

/-- Half-rate Gaussian weight `exp(-a x² / 4)` of `X̃ = L²(e^{-ax²/4} dx)` (paper line 25313). -/
noncomputable def gwHalf (a x : ℝ) : ℝ := Real.exp (-(a * x ^ 2) / 4)

/-- Common Gaussian `L²` norm `‖u‖_X = (∫₀^∞ u(x)² e^{-ax²/2} dx)^{1/2}` (paper line 25312). -/
noncomputable def xNorm (a : ℝ) (u : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x)

/-- Natural-weight `L²(m_ν)` norm `‖u‖_{L²(m_ν)}` (paper line 24253). -/
noncomputable def xNuNorm (a ν : ℝ) (u : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioi (0 : ℝ), u x ^ 2 * gwNu a ν x)

/-- Natural-weight `L¹(m_ν)` mass `∫₀^∞ m_ν(x) |u(x)| dx` (paper line 24251). -/
noncomputable def xNuMass (a ν : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), |u x| * gwNu a ν x

/-- Half-rate Gaussian norm `‖u‖_{X̃} = (∫₀^∞ u(x)² e^{-ax²/4} dx)^{1/2}` (paper line 25313). -/
noncomputable def xTildeNorm (a : ℝ) (u : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x)

/-- Product Gaussian norm `‖(u, v)‖_{X²} = (∫₀^∞ (u² + v²) e^{-ax²/2} dx)^{1/2}`
(paper line 25312). -/
noncomputable def x2Norm (a : ℝ) (u v : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)

/-- Pointwise supremum `sup_{x ∈ I_M} max(|u(x)|, |v(x)|)` on the observation strip `I_M`
(paper line 25325). -/
noncomputable def stripSupFn (P M : ℝ) (u v : ℝ → ℝ) : ℝ :=
  sSup ((fun x => max |u x| |v x|) '' stripSet P M)

/-- Function-level observation norm
`‖(u, v)‖_{Y₀} = sup_{I_M} |(u, v)| + a^{-1/4} ‖√E u‖_X` (paper line 25325). -/
noncomputable def y0FnNorm (a P M : ℝ) (E u v : ℝ → ℝ) : ℝ :=
  stripSupFn P M u v + a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * u x)

/-- Augmented output norm `‖(W, k, k')‖_𝒴 = ‖W‖_{Y₀} + |k| + |k'|` on `𝒴 = Y₀ × ℝ²`
(paper lines 25339–25340, 26959). -/
noncomputable def calYFnNorm (a P M : ℝ) (E u v : ℝ → ℝ) (k k' : ℝ) : ℝ :=
  y0FnNorm a P M E u v + |k| + |k'|

/-- Prepared source norm `‖(g_u, g_v)‖_{𝒢^{H, J, K}}` reusing `ThermoBlowup.prepNorm`
(paper lines 25330–25334, `PreparedFamily.lean`). -/
noncomputable abbrev prepFnNorm (a P H J Kc : ℝ) (gu gv : ℝ → ℝ) : ℝ :=
  prepNorm a P H J Kc gu gv

lemma xNorm_nonneg (a : ℝ) (u : ℝ → ℝ) : 0 ≤ xNorm a u := Real.sqrt_nonneg _

lemma x2Norm_nonneg (a : ℝ) (u v : ℝ → ℝ) : 0 ≤ x2Norm a u v := Real.sqrt_nonneg _

lemma stripSupFn_nonneg (P M : ℝ) (u v : ℝ → ℝ) : 0 ≤ stripSupFn P M u v :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ le_max_of_le_left (abs_nonneg _)

lemma y0FnNorm_nonneg {a : ℝ} (ha : 0 < a) (P M : ℝ) (E u v : ℝ → ℝ) :
    0 ≤ y0FnNorm a P M E u v := by
  unfold y0FnNorm
  exact add_nonneg (stripSupFn_nonneg P M u v)
    (mul_nonneg (Real.rpow_nonneg ha.le _) (xNorm_nonneg a _))

lemma calYFnNorm_nonneg {a : ℝ} (ha : 0 < a) (P M : ℝ) (E u v : ℝ → ℝ) (k k' : ℝ) :
    0 ≤ calYFnNorm a P M E u v k k' := by
  unfold calYFnNorm
  linarith [y0FnNorm_nonneg ha P M E u v, abs_nonneg k, abs_nonneg k']

/-- At the same profile, enlarging the hot cut reduces the prepared norm:
`‖g‖_{𝒢^{out}} ≤ ‖g‖_{𝒢^{in}}` when `K_in ≤ K_out` (paper line 25338). -/
lemma prepFnNorm_mono_cut {a P H J Kin Kout : ℝ} {gu gv : ℝ → ℝ}
    (hP : 1 ≤ P) (hK : Kin ≤ Kout)
    (hbdd : BddAbove ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint Kin P))) :
    prepFnNorm a P H J Kout gu gv ≤ prepFnNorm a P H J Kin gu gv := by
  unfold prepFnNorm prepNorm
  have hP0 : 0 ≤ P := by linarith
  have hcut : cutPoint Kin P ≤ cutPoint Kout P := cutPoint_mono hP hK
  have hsub : Ici (cutPoint Kout P) ⊆ Ici (cutPoint Kin P) := Ici_subset_Ici.mpr hcut
  have hsup :
      sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint Kout P)) ≤
      sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint Kin P)) :=
    csSup_le_csSup hbdd (nonempty_Ici.image _) (Set.image_mono hsub)
  have hmul := mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP0 H)
  unfold cutPoint at hmul
  linarith

/-! ### Mode indices for the five distinguished eigenvalues of `𝓛_β` -/

/-- Index type for the five distinguished eigenvalues of `𝓛_β` in `Re z ≥ -a/32`
(paper `frozenallv4:five`, lines 8925–8975, 26025–26055). -/
inductive ModeIdx : Type
  | weak   -- `s` (weak central mode, `λ_s < 0`)
  | amp    -- `amp` (amplitude central mode, `|λ_amp| ≤ N(a) μ`)
  | frame1 -- `1` (first unstable frame mode, `λ_1 ∼ a`)
  | frame2 -- `2` (second unstable frame mode, `λ_2 ∼ 2a`)
  | fast   -- `f` (fast unstable mode, `λ_f ∼ Ω₁ P²`)
  deriving DecidableEq, Repr

instance : Fintype ModeIdx where
  elems := {.weak, .amp, .frame1, .frame2, .fast}
  complete := fun x => by cases x <;> simp

end ThermoBlowup.Dyn
