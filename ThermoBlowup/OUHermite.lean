/-
# The Hermite polynomials as Ornstein–Uhlenbeck eigenfunctions

For the probabilists' Hermite polynomials `Heₙ` (Mathlib's `Polynomial.hermite`):
* `(Heₙ₊₁)' = (n + 1)Heₙ` (`hermite_derivative`), the Ornstein–Uhlenbeck equation
  `Heₙ'' - XHeₙ' = -nHeₙ` (`hermite_ode`) and the three-term recurrence
  `Heₙ₊₂ = XHeₙ₊₁ - (n + 1)Heₙ` (`hermite_rec`);
* polynomials times the Gaussian `γ = e^{-x²/2}` are integrable (`integrable_aeval_gauss`);
* the Ornstein–Uhlenbeck operator `p ↦ p'' - xp'` is symmetric in `L²(γ)`:
  `∫(p'' - xp')qγ = -∫p'q'γ` (`ou_symm`, one integration by parts with `(γp')' = γ(p'' - xp')`);
* hence `∫HeⱼHeₖγ = 0` for `j ≠ k` (`hermite_orthogonal`).
-/
import ThermoBlowup.GaussComplete
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

open Polynomial Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### Polynomial identities -/

/-- `(Heₙ₊₁)' = (n + 1)Heₙ`. -/
theorem hermite_derivative (n : ℕ) :
    derivative (hermite (n + 1)) = ((n : ℤ[X]) + 1) * hermite n := by
  induction n with
  | zero => simp [hermite_one, hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul]
    simp only [derivative_add, derivative_natCast, derivative_one, zero_mul, zero_add, add_zero]
    rw [hermite_succ n]
    push_cast
    ring

/-- The three-term recurrence `Heₙ₊₂ = XHeₙ₊₁ - (n + 1)Heₙ`. -/
theorem hermite_rec (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - ((n : ℤ[X]) + 1) * hermite n := by
  rw [hermite_succ (n + 1), hermite_derivative n]

/-- The Ornstein–Uhlenbeck equation `Heₙ'' - XHeₙ' = -nHeₙ`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) =
      -((n : ℤ[X]) * hermite n) := by
  cases n with
  | zero => simp [hermite_zero]
  | succ n =>
    rw [hermite_derivative n, derivative_mul]
    simp only [derivative_add, derivative_natCast, derivative_one, zero_mul, zero_add, add_zero]
    rw [hermite_succ n]
    push_cast
    ring

/-! ### Gaussian integrability of polynomials -/

/-- `xᵏe^{-cx²}` is integrable on `ℝ`. -/
lemma integrable_pow_gauss {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(c * x ^ 2))) := by
  have hG : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (hG.const_mul (k.factorial * Real.exp (2 * (1 / 2) ^ 2 / c))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have h2 := gauss_lin_le (k := 1 / 2) (x := x) hc
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk] at h1
  have e : 2 * (1 / 2 : ℝ) * |x| = |x| := by ring
  rw [e] at h2
  calc |x| ^ k * Real.exp (-(c * x ^ 2)) ≤ (Real.exp |x| * k.factorial) * Real.exp (-(c * x ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = k.factorial * (Real.exp (-(c * x ^ 2)) * Real.exp |x|) := by ring
    _ ≤ k.factorial * (Real.exp (2 * (1 / 2) ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hk.le
    _ = k.factorial * Real.exp (2 * (1 / 2) ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by ring

/-- `p(x)e^{-cx²}` is integrable on `ℝ` for every integer polynomial `p`. -/
lemma integrable_aeval_gauss {c : ℝ} (hc : 0 < c) (p : ℤ[X]) :
    Integrable (fun x : ℝ => aeval x p * Real.exp (-(c * x ^ 2))) := by
  have e : ∀ x : ℝ, aeval x p * Real.exp (-(c * x ^ 2)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * (x ^ i * Real.exp (-(c * x ^ 2))) := by
    intro x
    rw [aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]; ring
  simp_rw [e]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_gauss hc i).const_mul _

/-- The Gaussian of the Hermite normalization, `γ(x) = e^{-x²/2}`. -/
lemma gauss_half (x : ℝ) : Real.exp (-(x ^ 2 / 2)) = Real.exp (-((1 / 2) * x ^ 2)) := by ring_nf

/-- `p(x)e^{-x²/2}` is integrable. -/
lemma integrable_aeval_gamma (p : ℤ[X]) :
    Integrable (fun x : ℝ => aeval x p * Real.exp (-(x ^ 2 / 2))) := by
  simp_rw [gauss_half]; exact integrable_aeval_gauss (by norm_num) p

/-! ### Symmetry of the Ornstein–Uhlenbeck operator and orthogonality -/

/-- **The Ornstein–Uhlenbeck operator is symmetric** on polynomials in `L²(e^{-x²/2})`:
`∫(p'' - xp')qγ = -∫p'q'γ`. -/
theorem ou_symm (p q : ℤ[X]) :
    ∫ x : ℝ, (aeval x (derivative (derivative p)) - x * aeval x (derivative p)) * aeval x q *
        Real.exp (-(x ^ 2 / 2)) =
      -∫ x : ℝ, aeval x (derivative p) * aeval x (derivative q) * Real.exp (-(x ^ 2 / 2)) := by
  set γ : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) with hγ
  have hγd : ∀ x, HasDerivAt γ (-x * γ x) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).div_const 2).const_mul (-1 : ℝ)).exp
    have e : γ = fun y => Real.exp (-1 * (y ^ 2 / 2)) := by
      funext y; simp only [hγ]; ring_nf
    rw [e]
    convert h using 1
    have e2 : -(x ^ 2 / 2) = -1 * (x ^ 2 / 2) := by ring
    simp only []
    norm_num; ring
  -- `u = q`, `v = γp'`
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => aeval x q) (aeval x (derivative q)) x :=
    fun x => Polynomial.hasDerivAt_aeval q x
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => γ x * aeval x (derivative p))
      ((aeval x (derivative (derivative p)) - x * aeval x (derivative p)) * γ x) x := by
    intro x
    have h := (hγd x).fun_mul (Polynomial.hasDerivAt_aeval (derivative p) x)
    convert h using 1; ring
  have i1 : Integrable (fun x : ℝ => aeval x q *
      ((aeval x (derivative (derivative p)) - x * aeval x (derivative p)) * γ x)) := by
    have h := integrable_aeval_gamma (q * (derivative (derivative p) - X * derivative p))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [map_mul, map_sub, aeval_X, hγ]; ring
  have i2 : Integrable (fun x : ℝ => aeval x (derivative q) * (γ x * aeval x (derivative p))) := by
    have h := integrable_aeval_gamma (derivative q * derivative p)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [map_mul, hγ]; ring
  have i3 : Integrable (fun x : ℝ => aeval x q * (γ x * aeval x (derivative p))) := by
    have h := integrable_aeval_gamma (q * derivative p)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [map_mul, hγ]; ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    i1 i2 i3
  have e1 : ∫ x, (aeval x (derivative (derivative p)) - x * aeval x (derivative p)) * aeval x q *
      Real.exp (-(x ^ 2 / 2)) = ∫ x, aeval x q *
        ((aeval x (derivative (derivative p)) - x * aeval x (derivative p)) * γ x) := by
    congr 1; ext x; simp only [hγ]; ring
  have e2 : ∫ x, aeval x (derivative p) * aeval x (derivative q) * Real.exp (-(x ^ 2 / 2)) =
      ∫ x, aeval x (derivative q) * (γ x * aeval x (derivative p)) := by
    congr 1; ext x; simp only [hγ]; ring
  rw [e1, e2]
  exact h

/-- The Ornstein–Uhlenbeck equation evaluated: `Heₙ''(x) - xHeₙ'(x) = -nHeₙ(x)`. -/
lemma hermite_ode_eval (n : ℕ) (x : ℝ) :
    aeval x (derivative (derivative (hermite n))) - x * aeval x (derivative (hermite n)) =
      -(n * aeval x (hermite n)) := by
  have h := congrArg (aeval x) (hermite_ode n)
  simpa [map_sub, map_mul, aeval_X] using h

/-- **Orthogonality of the Hermite polynomials**: `∫HeⱼHeₖe^{-x²/2} = 0` for `j ≠ k`. -/
theorem hermite_orthogonal {j k : ℕ} (hjk : j ≠ k) :
    ∫ x : ℝ, aeval x (hermite j) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2)) = 0 := by
  have h1 := ou_symm (hermite j) (hermite k)
  have h2 := ou_symm (hermite k) (hermite j)
  simp_rw [hermite_ode_eval] at h1 h2
  have e1 : ∫ x : ℝ, -(j * aeval x (hermite j)) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2)) =
      -(j : ℝ) * ∫ x : ℝ, aeval x (hermite j) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x : ℝ, -(k * aeval x (hermite k)) * aeval x (hermite j) * Real.exp (-(x ^ 2 / 2)) =
      -(k : ℝ) * ∫ x : ℝ, aeval x (hermite j) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have e3 : ∫ x : ℝ, aeval x (derivative (hermite k)) * aeval x (derivative (hermite j)) *
      Real.exp (-(x ^ 2 / 2)) = ∫ x : ℝ, aeval x (derivative (hermite j)) *
        aeval x (derivative (hermite k)) * Real.exp (-(x ^ 2 / 2)) := by
    congr 1; ext x; ring
  rw [e1] at h1
  rw [e2, e3] at h2
  have hjk' : (j : ℝ) ≠ k := by exact_mod_cast hjk
  have h3 : ((k : ℝ) - j) * ∫ x : ℝ, aeval x (hermite j) * aeval x (hermite k) *
      Real.exp (-(x ^ 2 / 2)) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hjk'
  · exact h

/-! ### Norms, parity and the Neumann half-line -/

/-- `Heₙ₊₁' = (n + 1)Heₙ` evaluated. -/
lemma hermite_deriv_eval (n : ℕ) (x : ℝ) :
    aeval x (derivative (hermite (n + 1))) = ((n : ℝ) + 1) * aeval x (hermite n) := by
  rw [hermite_derivative]; simp [map_mul]

/-- **The Hermite norms**: `∫Heₙ₊₁²γ = (n + 1)∫Heₙ²γ`, from the symmetry identity with
`p = q = Heₙ₊₁`. -/
theorem hermite_norm_succ (n : ℕ) :
    ∫ x : ℝ, aeval x (hermite (n + 1)) ^ 2 * Real.exp (-(x ^ 2 / 2)) =
      ((n : ℝ) + 1) * ∫ x : ℝ, aeval x (hermite n) ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
  have h := ou_symm (hermite (n + 1)) (hermite (n + 1))
  simp_rw [hermite_ode_eval, hermite_deriv_eval] at h
  have e1 : ∫ x : ℝ, -(((n + 1 : ℕ) : ℝ) * aeval x (hermite (n + 1))) * aeval x (hermite (n + 1)) *
      Real.exp (-(x ^ 2 / 2)) = -((n : ℝ) + 1) *
        ∫ x : ℝ, aeval x (hermite (n + 1)) ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]; congr 1; ext x; push_cast; ring
  have e2 : ∫ x : ℝ, ((n : ℝ) + 1) * aeval x (hermite n) * (((n : ℝ) + 1) * aeval x (hermite n)) *
      Real.exp (-(x ^ 2 / 2)) = ((n : ℝ) + 1) ^ 2 *
        ∫ x : ℝ, aeval x (hermite n) ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [e1, e2] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  set N₁ := ∫ x : ℝ, aeval x (hermite (n + 1)) ^ 2 * Real.exp (-(x ^ 2 / 2)) with hN₁
  set N₀ := ∫ x : ℝ, aeval x (hermite n) ^ 2 * Real.exp (-(x ^ 2 / 2)) with hN₀
  have h3 : ((n : ℝ) + 1) * (N₁ - ((n : ℝ) + 1) * N₀) = 0 := by linear_combination (-1 : ℝ) * h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/-- **The Hermite norms**: `∫Heₙ²e^{-x²/2} = n!√(2π)`. -/
theorem hermite_norm (n : ℕ) :
    ∫ x : ℝ, aeval x (hermite n) ^ 2 * Real.exp (-(x ^ 2 / 2)) = n.factorial * √(2 * π) := by
  induction n with
  | zero =>
    simp only [hermite_zero, map_one, one_pow, one_mul, Nat.factorial_zero, Nat.cast_one]
    have h := integral_gaussian (1 / 2)
    have e : (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) = fun x => Real.exp (-(1 / 2) * x ^ 2) := by
      funext x; ring_nf
    rw [e, h]
    congr 1; field_simp
  | succ n ih =>
    rw [hermite_norm_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- Even Hermite polynomials are even functions. -/
lemma hermite_even_neg (n : ℕ) (t : ℝ) :
    aeval (-t) (hermite (2 * n)) = aeval t (hermite (2 * n)) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_pow]
  · rw [coeff_hermite_of_odd_add ((even_two_mul n).add_odd hi), zero_smul, zero_smul]

/-- `e^{-ax²/2} = e^{-(√ax)²/2}`. -/
lemma gauss_scale {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Real.exp (-(a * x ^ 2 / 2)) = Real.exp (-((√a * x) ^ 2 / 2)) := by
  rw [mul_pow, Real.sq_sqrt ha]

/-- **Orthogonality of the even Hermite functions on the Neumann half-line**: for `m ≠ n`,
`∫_0^∞ He₂ₘ(√ax)He₂ₙ(√ax)e^{-ax²/2} = 0`. -/
theorem hermite_even_orthogonal_Ioi {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Ioi 0, aeval (√a * x) (hermite (2 * m)) * aeval (√a * x) (hermite (2 * n)) *
      Real.exp (-(a * x ^ 2 / 2)) = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => aeval t (hermite (2 * m)) *
      aeval t (hermite (2 * n)) * Real.exp (-(t ^ 2 / 2)) := ⟨_, rfl⟩
  have hFeven : ∀ t, F |t| = F t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, hF]
      simp only [hermite_even_neg, neg_sq]
  have hR : ∫ t, F t = 0 := by
    rw [hF]; exact hermite_orthogonal (by omega)
  have hI : ∫ t in Ioi 0, F t = 0 := by
    have h := integral_comp_abs (f := F)
    simp_rw [hFeven] at h
    linarith
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have e : ∀ x, aeval (√a * x) (hermite (2 * m)) * aeval (√a * x) (hermite (2 * n)) *
      Real.exp (-(a * x ^ 2 / 2)) = F (√a * x) := by
    intro x; rw [hF, gauss_scale ha.le]
  simp_rw [e]
  rw [integral_comp_mul_left_Ioi F 0 hsa, mul_zero, hI, smul_zero]

/-- Integrability on the half-line of `f·(√ax)ʲ·e^{-ax²/2}` for `∫_0^∞ f²e^{-ax²/2} < ∞`. -/
lemma integrableOn_f_pow_gauss {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf2 : IntegrableOn (fun x => f x ^ 2 * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0)) (j : ℕ) :
    IntegrableOn (fun x => f x * (√a * x) ^ j * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) := by
  have hP : Integrable (fun x : ℝ => x ^ (2 * j) * Real.exp (-((a / 2) * x ^ 2))) :=
    integrable_pow_gauss (by positivity) (2 * j)
  have hP' : IntegrableOn (fun x : ℝ => a ^ j * (x ^ (2 * j) * Real.exp (-(a * x ^ 2 / 2))))
      (Ioi 0) := by
    refine (hP.const_mul (a ^ j)).integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only []; ring_nf
  refine Integrable.mono' ((hf2.add hP').div_const 2) ?_ ?_
  · exact ((hfm.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    have he := Real.exp_pos (-(a * x ^ 2 / 2))
    have e1 : ((√a * x) ^ j) ^ 2 = a ^ j * x ^ (2 * j) := by
      calc ((√a * x) ^ j) ^ 2 = ((√a * x) ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = (a * x ^ 2) ^ j := by rw [mul_pow, Real.sq_sqrt ha.le]
        _ = a ^ j * x ^ (2 * j) := by rw [mul_pow, ← pow_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos he]
    have hu : 0 ≤ |f x| := abs_nonneg _
    have hv : 0 ≤ |(√a * x) ^ j| := abs_nonneg _
    have hamgm : |f x| * |(√a * x) ^ j| ≤ (f x ^ 2 + a ^ j * x ^ (2 * j)) / 2 := by
      have h1 : |f x| ^ 2 = f x ^ 2 := sq_abs _
      have h2 : |(√a * x) ^ j| ^ 2 = a ^ j * x ^ (2 * j) := by rw [sq_abs, e1]
      nlinarith [sq_nonneg (|f x| - |(√a * x) ^ j|)]
    calc |f x| * |(√a * x) ^ j| * Real.exp (-(a * x ^ 2 / 2)) ≤
          (f x ^ 2 + a ^ j * x ^ (2 * j)) / 2 * Real.exp (-(a * x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hamgm he.le
      _ = (f x ^ 2 * Real.exp (-(a * x ^ 2 / 2)) +
            a ^ j * (x ^ (2 * j) * Real.exp (-(a * x ^ 2 / 2)))) / 2 := by ring

set_option maxHeartbeats 4000000 in
/-- **Completeness of the even Hermite functions on the Neumann half-line**: a measurable `f` with
`∫_0^∞ f²e^{-ax²/2} < ∞` orthogonal to every `He₂ₙ(√ax)` vanishes a.e. on `(0, ∞)`. -/
theorem hermite_even_complete {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf2 : IntegrableOn (fun x => f x ^ 2 * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0))
    (horth : ∀ n : ℕ, ∫ x in Ioi 0, f x * aeval (√a * x) (hermite (2 * n)) *
      Real.exp (-(a * x ^ 2 / 2)) = 0) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), f x = 0 := by
  set I : ℕ → ℝ := fun j => ∫ x in Ioi 0, f x * (√a * x) ^ j * Real.exp (-(a * x ^ 2 / 2))
    with hI
  have hint := integrableOn_f_pow_gauss ha hfm hf2
  -- the orthogonality relations as linear relations among the moments
  have hexp : ∀ n : ℕ, ∫ x in Ioi 0, f x * aeval (√a * x) (hermite (2 * n)) *
      Real.exp (-(a * x ^ 2 / 2)) =
      ∑ i ∈ Finset.range (2 * n + 1), ((hermite (2 * n)).coeff i : ℝ) * I i := by
    intro n
    have e : ∀ x, f x * aeval (√a * x) (hermite (2 * n)) * Real.exp (-(a * x ^ 2 / 2)) =
        ∑ i ∈ Finset.range (2 * n + 1), ((hermite (2 * n)).coeff i : ℝ) *
          (f x * (√a * x) ^ i * Real.exp (-(a * x ^ 2 / 2))) := by
      intro x
      rw [aeval_eq_sum_range, natDegree_hermite, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul]; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  have hmom : ∀ n : ℕ, I (2 * n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h0 := horth n
      rw [hexp n, Finset.sum_range_succ, coeff_hermite_self] at h0
      have hrest : ∑ i ∈ Finset.range (2 * n), ((hermite (2 * n)).coeff i : ℝ) * I i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i < 2 * n := Finset.mem_range.mp hi
        rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
        · have hk' : i = 2 * k := by omega
          have hkn : k < n := by omega
          rw [hk', ih k hkn, mul_zero]
        · rw [coeff_hermite_of_odd_add ((even_two_mul n).add_odd hodd)]; simp
      rw [hrest, zero_add] at h0
      simpa using h0
  have hmom' : ∀ n : ℕ, ∫ x in Ioi 0, f x * x ^ (2 * n) * Real.exp (-((a / 2) * x ^ 2)) = 0 := by
    intro n
    have h1 := hmom n
    have e : ∀ x, f x * (√a * x) ^ (2 * n) * Real.exp (-(a * x ^ 2 / 2)) =
        a ^ n * (f x * x ^ (2 * n) * Real.exp (-((a / 2) * x ^ 2))) := by
      intro x
      rw [mul_pow, pow_mul, Real.sq_sqrt ha.le]
      ring_nf
    simp only [hI] at h1
    simp_rw [e] at h1
    rw [integral_const_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ ha.ne')
    · exact h2
  have hf2' : IntegrableOn (fun x => f x ^ 2 * Real.exp (-((a / 2) * x ^ 2))) (Ioi 0) := by
    refine hf2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only []; ring_nf
  exact gauss_even_poly_complete (c := a / 2) (by positivity) hfm hf2' hmom'

/-! ### The scaled Hermite functions are Ornstein–Uhlenbeck eigenfunctions -/

/-- **The Ornstein–Uhlenbeck eigen-relation in the physical variable**: `u(x) = Heₖ(√ax)` has
`u' = √aHeₖ'(√ax)`, `u'' = aHeₖ''(√ax)` and `u'' - axu' = -aku`. -/
theorem hermite_scaled_ou {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => aeval (√a * x) (hermite k))
      (√a * aeval (√a * x) (derivative (hermite k))) x ∧
    HasDerivAt (fun x : ℝ => √a * aeval (√a * x) (derivative (hermite k)))
      (a * aeval (√a * x) (derivative (derivative (hermite k)))) x ∧
    a * aeval (√a * x) (derivative (derivative (hermite k))) -
        a * x * (√a * aeval (√a * x) (derivative (hermite k))) =
      -(a * k) * aeval (√a * x) (hermite k) := by
  have hl : HasDerivAt (fun x : ℝ => √a * x) √a x := by
    simpa using (hasDerivAt_id x).const_mul √a
  refine ⟨?_, ?_, ?_⟩
  · have h := (Polynomial.hasDerivAt_aeval (hermite k) (√a * x)).comp x hl
    convert h using 1
    · rfl
    · ring
  · have h := ((Polynomial.hasDerivAt_aeval (derivative (hermite k)) (√a * x)).comp x hl).const_mul √a
    have hsa : √a * √a = a := Real.mul_self_sqrt ha
    convert h using 1
    · rfl
    · linear_combination (-(aeval (√a * x) (derivative (derivative (hermite k))))) * hsa
  · have h := hermite_ode_eval k (√a * x)
    have e : a * x * (√a * aeval (√a * x) (derivative (hermite k))) =
        a * ((√a * x) * aeval (√a * x) (derivative (hermite k))) := by ring
    rw [e]
    linear_combination a * h

/-- **The dilation action** `xu' = kHeₖ(√ax) + k(k - 1)Heₖ₋₂(√ax)` for `u = Heₖ(√ax)`, `k = n + 2`. -/
theorem hermite_scaled_dilation {a : ℝ} (n : ℕ) (x : ℝ) :
    x * (√a * aeval (√a * x) (derivative (hermite (n + 2)))) =
      ((n : ℝ) + 2) * aeval (√a * x) (hermite (n + 2)) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * aeval (√a * x) (hermite n) := by
  have h1 := hermite_deriv_eval (n + 1) (√a * x)
  have h2 := congrArg (aeval (√a * x)) (hermite_rec n)
  simp only [map_sub, map_mul, aeval_X, map_add, map_natCast, map_one] at h2
  rw [h1]
  push_cast
  linear_combination (-((n : ℝ) + 2)) * h2

/-- **The half-line norms of the even Hermite functions**:
`∫_0^∞ He₂ₙ(√ax)²e^{-ax²/2} = (2n)!√(2π)/(2√a)`. -/
theorem hermite_even_norm_Ioi {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x in Ioi 0, aeval (√a * x) (hermite (2 * n)) ^ 2 * Real.exp (-(a * x ^ 2 / 2)) =
      (2 * n).factorial * √(2 * π) / (2 * √a) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => aeval t (hermite (2 * n)) ^ 2 *
      Real.exp (-(t ^ 2 / 2)) := ⟨_, rfl⟩
  have hFeven : ∀ t, F |t| = F t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, hF]
      simp only [hermite_even_neg, neg_sq]
  have hR : ∫ t, F t = (2 * n).factorial * √(2 * π) := by rw [hF]; exact hermite_norm (2 * n)
  have hI : ∫ t in Ioi 0, F t = (2 * n).factorial * √(2 * π) / 2 := by
    have h := integral_comp_abs (f := F)
    simp_rw [hFeven] at h
    linarith
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have e : ∀ x, aeval (√a * x) (hermite (2 * n)) ^ 2 * Real.exp (-(a * x ^ 2 / 2)) =
      F (√a * x) := by
    intro x; rw [hF, gauss_scale ha.le]
  simp_rw [e]
  rw [integral_comp_mul_left_Ioi F 0 hsa, mul_zero, hI, smul_eq_mul]
  field_simp

/-- **The normalized dilation coefficient** of the even Hermite basis (Lemma `framev4:lemma`,
`x∂_xhₙ = 2nhₙ + √(2n(2n-1))hₙ₋₁`): with `hₙ = He₂ₙ(√ax)/cₙ`, `cₙ² = (2n)!√(2π)/(2√a)`,
the shift coefficient `2n(2n - 1)cₙ₋₁/cₙ` equals `√(2n(2n - 1))`. -/
theorem hermite_shift_coeff {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) - 1) *
        √((2 * n).factorial * √(2 * π) / (2 * √a)) /
          √((2 * (n + 1)).factorial * √(2 * π) / (2 * √a)) =
      √((2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) - 1)) := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hf : ((2 * (n + 1)).factorial : ℝ) =
      (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) - 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  set K := ((2 * n).factorial : ℝ) * √(2 * π) / (2 * √a) with hK
  have hK0 : 0 < K := by
    have : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
    positivity
  set q := (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) - 1) with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e : ((2 * (n + 1)).factorial : ℝ) * √(2 * π) / (2 * √a) = q * K := by
    rw [hf, hK]; ring
  rw [e, Real.sqrt_mul hq0.le]
  have hsK : 0 < √K := Real.sqrt_pos.mpr hK0
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq0
  have hq' : q = √q * √q := (Real.mul_self_sqrt hq0.le).symm
  field_simp
  first
    | exact (Real.sq_sqrt hq0.le).symm
    | exact Real.sq_sqrt hq0.le
    | rw [Real.sq_sqrt hq0.le]

end ThermoBlowup
