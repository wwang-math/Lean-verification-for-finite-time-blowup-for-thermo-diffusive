/-
# Elementary facts from the construction of the reference profiles (Part I)

Self-contained statements from Sections 1–2 of the paper ("The scalar inner profile",
"The cold scalar problem") and Lemma `htail:comparison`, checked formally.

Section 1 (`foundationv3:inner`). With `F(v) = 1 - (1+v) e^{-v}`:
* `innerF_deriv`      : `F'(v) = v e^{-v}`;
* `innerF_pos`, `innerF_lt_one` : `0 < F(v) < 1` for `v > 0`;
* `innerF_ge`         : `F(v) ≥ v² e^{-v}/2` (used for the bound on `C₊`);
* `key_ineq`          : `e^{2v} - (1+v) e^v - v²/2 ≥ 0` for `v ≥ 0`;
* `theta_dd_le`       : hence `(v e^{-v}/2)² ≤ F(v)/2`, i.e. `0 < ϑ'' ≤ |ϑ'|/√2` along the inner
  profile (where `ϑ' = -√F(ϑ)`, `ϑ'' = ϑ e^{-ϑ}/2`);
* `theta_second_deriv`: `ϑ' = -√F(ϑ)` implies `ϑ'' = ϑ e^{-ϑ}/2`;
* `Cplus_integrand_le`, `Cplus_bound` : the pointwise and numerical estimates behind
  `log C₊ ≤ e^{1/2} - 1 < log 2`.

Section 2 (`coldv3:firstzero`), for `K'' - x K' + σ K = 0` and `m = e^{-x²/2}`:
* `K₂_solves`         : `K₂(x) = 1 - x²` solves the equation with `σ = 2` (so `b(2) = 1`);
* `flux_identity`     : `(m K')' = -σ m K`;
* `wronskian_identity`: `[m (K y' - K' y)]' = m K²` when `y'' - x y' + σ y = K`.

Lemma `htail:comparison`: the flux identity `(K z')' = K Q z` for `z = x^{-p} f`.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set

namespace ThermoBlowup

/-! ### Section 1: the scalar inner profile -/

lemma hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

/-- `F(v) = 1 - (1+v) e^{-v}`. -/
noncomputable def innerF (v : ℝ) : ℝ := 1 - (1 + v) * exp (-v)

lemma hasDerivAt_innerF (v : ℝ) : HasDerivAt innerF (v * exp (-v)) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 v := (hasDerivAt_id' v).const_add 1
  have h2 : HasDerivAt (fun v : ℝ => exp (-v)) (-exp (-v)) v := by
    simpa using (hasDerivAt_neg' v).exp
  have h3 := (h1.fun_mul h2).const_sub 1
  unfold innerF
  convert h3 using 1
  ring

lemma innerF_deriv : deriv innerF = fun v => v * exp (-v) :=
  funext fun v => (hasDerivAt_innerF v).deriv

lemma innerF_zero : innerF 0 = 0 := by simp [innerF]

/-- `e^v ≥ 1 + v + v²/2` for `v ≥ 0`. -/
lemma quadratic_le_exp {v : ℝ} (hv : 0 ≤ v) : 1 + v + v ^ 2 / 2 ≤ exp v := by
  -- `φ(v) = e^v - 1 - v - v²/2` is monotone on `[0, ∞)`, since `φ'(v) = e^v - 1 - v ≥ 0`
  have hmono : MonotoneOn (fun v => exp v - 1 - v - v ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x _
    have hd : HasDerivAt (fun v => exp v - 1 - v - v ^ 2 / 2) (exp x - 1 - x) x := by
      have := ((((hasDerivAt_exp x).sub_const 1).fun_sub (hasDerivAt_id' x)).fun_sub
        ((hasDerivAt_sq' x).div_const 2))
      convert this using 1
      ring
    rw [hd.deriv]
    linarith [add_one_le_exp x]
  have := hmono self_mem_Ici hv hv
  simp at this
  linarith

/-- `0 < F(v)` for `v > 0`. -/
lemma innerF_pos {v : ℝ} (hv : 0 < v) : 0 < innerF v := by
  unfold innerF
  have h : 1 + v < exp v := by nlinarith [quadratic_le_exp hv.le]
  have he : 0 < exp v := exp_pos v
  have : (1 + v) * exp (-v) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one he]; exact h
  linarith

/-- `F(v) < 1` for `v > -1`. -/
lemma innerF_lt_one {v : ℝ} (hv : -1 < v) : innerF v < 1 := by
  unfold innerF
  have : 0 < (1 + v) * exp (-v) := mul_pos (by linarith) (exp_pos _)
  linarith

/-- `F(v) ≥ v² e^{-v}/2` for `v ≥ 0` (used in the paper to bound `C₊`). -/
lemma innerF_ge {v : ℝ} (hv : 0 ≤ v) : v ^ 2 * exp (-v) / 2 ≤ innerF v := by
  unfold innerF
  have h := quadratic_le_exp hv
  have he : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-v) := exp_pos _
  nlinarith

/-- **The key inequality of Section 1**: `e^{2v} - (1+v) e^v - v²/2 ≥ 0` for `v ≥ 0`.
(Its value and first two derivatives vanish at zero, and its third derivative is
`e^v (8e^v - 4 - v) > 0`.) -/
theorem key_ineq {v : ℝ} (hv : 0 ≤ v) : 0 ≤ exp (2 * v) - (1 + v) * exp v - v ^ 2 / 2 := by
  -- second derivative `h''(v) = 4e^{2v} - (3+v)e^v - 1 ≥ 0`
  have h2 : ∀ x, 0 ≤ x → 0 ≤ 4 * exp (2 * x) - (3 + x) * exp x - 1 := by
    intro x hx
    have hmono : MonotoneOn (fun x => 4 * exp (2 * x) - (3 + x) * exp x - 1) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun x => 4 * exp (2 * x) - (3 + x) * exp x - 1)
          (8 * exp (2 * y) - (4 + y) * exp y) y := by
        have e1 : HasDerivAt (fun x => exp (2 * x)) (exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id' y).const_mul 2).exp
        have e2 : HasDerivAt (fun x => (3 + x) * exp x) (1 * exp y + (3 + y) * exp y) y :=
          ((hasDerivAt_id' y).const_add 3).fun_mul (hasDerivAt_exp y)
        have := ((e1.const_mul 4).fun_sub e2).sub_const 1
        convert this using 1; ring
      rw [hd.deriv]
      have hy0 : 0 < y := hy
      have h1 : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
      have h3 : exp (2 * y) = exp y * exp y := by rw [← exp_add]; ring_nf
      have hey : 0 < exp y := exp_pos y
      rw [h3]
      nlinarith
    have := hmono self_mem_Ici hx hx
    simp at this
    linarith
  -- first derivative `h'(v) = 2e^{2v} - (2+v)e^v - v ≥ 0`
  have h1 : ∀ x, 0 ≤ x → 0 ≤ 2 * exp (2 * x) - (2 + x) * exp x - x := by
    intro x hx
    have hmono : MonotoneOn (fun x => 2 * exp (2 * x) - (2 + x) * exp x - x) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun x => 2 * exp (2 * x) - (2 + x) * exp x - x)
          (4 * exp (2 * y) - (3 + y) * exp y - 1) y := by
        have e1 : HasDerivAt (fun x => exp (2 * x)) (exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id' y).const_mul 2).exp
        have e2 : HasDerivAt (fun x => (2 + x) * exp x) (1 * exp y + (2 + y) * exp y) y :=
          ((hasDerivAt_id' y).const_add 2).fun_mul (hasDerivAt_exp y)
        have := ((e1.const_mul 2).fun_sub e2).fun_sub (hasDerivAt_id' y)
        convert this using 1; ring
      rw [hd.deriv]
      exact h2 y (le_of_lt hy)
    have := hmono self_mem_Ici hx hx
    simp at this
    linarith
  -- the function itself
  have hmono : MonotoneOn (fun x => exp (2 * x) - (1 + x) * exp x - x ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun x => exp (2 * x) - (1 + x) * exp x - x ^ 2 / 2)
        (2 * exp (2 * y) - (2 + y) * exp y - y) y := by
      have e1 : HasDerivAt (fun x => exp (2 * x)) (exp (2 * y) * 2) y := by
        simpa using ((hasDerivAt_id' y).const_mul 2).exp
      have e2 : HasDerivAt (fun x => (1 + x) * exp x) (1 * exp y + (1 + y) * exp y) y :=
        ((hasDerivAt_id' y).const_add 1).fun_mul (hasDerivAt_exp y)
      have := (e1.fun_sub e2).fun_sub ((hasDerivAt_sq' y).div_const 2)
      convert this using 1; ring
    rw [hd.deriv]
    exact h1 y (le_of_lt hy)
  have := hmono self_mem_Ici hv hv
  simp at this
  linarith

/-- **Consequence**: `(v e^{-v}/2)² ≤ F(v)/2` for `v ≥ 0`. Along the inner profile
(`ϑ'' = ϑ e^{-ϑ}/2`, `|ϑ'| = √F(ϑ)`) this is `ϑ'' ≤ |ϑ'|/√2`. -/
theorem theta_dd_le {v : ℝ} (hv : 0 ≤ v) : (v * exp (-v) / 2) ^ 2 ≤ innerF v / 2 := by
  have hk := key_ineq hv
  have h2 : exp (2 * v) = exp v * exp v := by rw [← exp_add]; ring_nf
  rw [h2] at hk
  have hEu : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
  have A1 : exp v * exp v * exp (-v) ^ 2 = 1 := by
    rw [show exp v * exp v * exp (-v) ^ 2 = (exp v * exp (-v)) ^ 2 by ring, hEu]; norm_num
  have A2 : exp v * exp (-v) ^ 2 = exp (-v) := by
    rw [show exp v * exp (-v) ^ 2 = (exp v * exp (-v)) * exp (-v) by ring, hEu, one_mul]
  have hprod := mul_nonneg hk (sq_nonneg (exp (-v)))
  have expand : (exp v * exp v - (1 + v) * exp v - v ^ 2 / 2) * exp (-v) ^ 2 =
      1 - (1 + v) * exp (-v) - v ^ 2 * exp (-v) ^ 2 / 2 := by
    linear_combination A1 - (1 + v) * A2
  rw [expand] at hprod
  unfold innerF
  nlinarith [hprod]

/-- The differential equation of the inner profile: if `ϑ > 0` and `ϑ' = -√F(ϑ)` near `η`,
then `ϑ''(η) = ϑ(η) e^{-ϑ(η)}/2`. -/
theorem theta_second_deriv {ϑ ϑ' : ℝ → ℝ} {η : ℝ} (hϑ : ∀ x, HasDerivAt ϑ (ϑ' x) x)
    (hode : ∀ x, ϑ' x = -√(innerF (ϑ x))) (hpos : 0 < ϑ η) :
    HasDerivAt ϑ' (ϑ η * exp (-ϑ η) / 2) η := by
  have hF : 0 < innerF (ϑ η) := innerF_pos hpos
  have hcomp : HasDerivAt (fun x => innerF (ϑ x)) (ϑ η * exp (-ϑ η) * ϑ' η) η :=
    (hasDerivAt_innerF (ϑ η)).comp η (hϑ η)
  have hsqrt : HasDerivAt (fun x => √(innerF (ϑ x)))
      (ϑ η * exp (-ϑ η) * ϑ' η / (2 * √(innerF (ϑ η)))) η := hcomp.sqrt hF.ne'
  have hfun : ϑ' = fun x => -√(innerF (ϑ x)) := funext hode
  rw [hfun]
  convert hsqrt.neg using 1
  rw [hode η]
  have hs : 0 < √(innerF (ϑ η)) := Real.sqrt_pos.mpr hF
  field_simp

/-- The pointwise estimate behind `log C₊ ≤ e^{1/2} - 1`:
for `0 < v`, `(2F(v))^{-1/2} - 1/v ≤ (e^{v/2} - 1)/v ≤ e^{v/2}/2`. -/
theorem Cplus_integrand_le {v : ℝ} (hv : 0 < v) :
    1 / √(2 * innerF v) - 1 / v ≤ (exp (v / 2) - 1) / v ∧ (exp (v / 2) - 1) / v ≤ exp (v / 2) / 2 := by
  constructor
  · -- `2F(v) ≥ v² e^{-v}` gives `√(2F) ≥ v e^{-v/2}`
    have h1 : v ^ 2 * exp (-v) ≤ 2 * innerF v := by linarith [innerF_ge hv.le]
    have hsq : (v * exp (-v / 2)) ^ 2 = v ^ 2 * exp (-v) := by
      rw [mul_pow, ← exp_nat_mul]; ring_nf
    have h2 : v * exp (-v / 2) ≤ √(2 * innerF v) := by
      rw [← hsq] at h1
      exact Real.le_sqrt_of_sq_le h1
    have h3 : 0 < v * exp (-v / 2) := by positivity
    have h4 : 1 / √(2 * innerF v) ≤ 1 / (v * exp (-v / 2)) :=
      one_div_le_one_div_of_le h3 h2
    have h5 : 1 / (v * exp (-v / 2)) = exp (v / 2) / v := by
      have hm : exp (-v / 2) * exp (v / 2) = 1 := by
        rw [← exp_add, show -v / 2 + v / 2 = 0 by ring, exp_zero]
      rw [div_eq_div_iff (by positivity) hv.ne']
      linear_combination (-v) * hm
    rw [h5] at h4
    have : (exp (v / 2) - 1) / v = exp (v / 2) / v - 1 / v := by ring
    linarith
  · -- `e^x - 1 ≤ x e^x` with `x = v/2`
    rw [div_le_div_iff₀ hv (by norm_num)]
    have h := add_one_le_exp (-(v / 2))
    have he : exp (-(v / 2)) * exp (v / 2) = 1 := by rw [← exp_add]; simp
    have hpos : 0 < exp (v / 2) := exp_pos _
    nlinarith

/-- `∫₀¹ e^{v/2}/2 dv = e^{1/2} - 1 < log 2` (the numerical part of `C₊ < 2`). -/
theorem Cplus_bound : exp (1 / 2) - 1 < log 2 := by
  have h1 : exp (1 / 2) < 1.65 := by
    have he : exp 1 < 2.7182818286 := exp_one_lt_d9
    have hsq : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    have hpos : 0 < exp (1 / 2) := exp_pos _
    nlinarith
  have h2 : 0.6931471803 < log 2 := log_two_gt_d9
  linarith

/-! ### Section 2: the cold scalar problem -/

/-- `K₂(x) = 1 - x²` solves `K'' - x K' + 2 K = 0` with `K(0) = 1`, `K'(0) = 0`; its first
positive zero is `b(2) = 1`. -/
theorem K₂_solves (x : ℝ) :
    deriv (deriv fun x : ℝ => 1 - x ^ 2) x - x * deriv (fun x : ℝ => 1 - x ^ 2) x +
      2 * (1 - x ^ 2) = 0 := by
  have h1 : deriv (fun x : ℝ => 1 - x ^ 2) = fun x => -(2 * x) := by
    funext y
    exact ((hasDerivAt_sq' y).const_sub 1).deriv
  have h2 : deriv (fun x : ℝ => -(2 * x)) x = -2 := by
    have := ((hasDerivAt_id' x).const_mul 2).fun_neg
    rw [this.deriv]; ring
  rw [h1, h2]
  ring

/-- **The flux identity** `(m K')' = -σ m K` for `m = e^{-x²/2}` and
`K'' - x K' + σ K = 0`. -/
theorem flux_identity {K K' K'' : ℝ} {σ x : ℝ} (hK : K'' - x * K' + σ * K = 0) :
    (-x * exp (-x ^ 2 / 2)) * K' + exp (-x ^ 2 / 2) * K'' = -σ * (exp (-x ^ 2 / 2) * K) := by
  have : K'' = x * K' - σ * K := by linarith
  rw [this]; ring

/-- The derivative of the Gaussian weight: `m' = -x m`. -/
lemma hasDerivAt_gaussian (x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-x ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x := by
  have := ((hasDerivAt_sq' x).fun_neg.div_const 2).exp
  convert this using 1
  ring

/-- **The Wronskian identity** of Lemma `coldv3:firstzero`: if `K'' - x K' + σ K = 0` and
`y'' - x y' + σ y = K`, then `[m (K y' - K' y)]' = m K²` with `m = e^{-x²/2}`. -/
theorem wronskian_identity {K K' K'' y y' y'' σ x : ℝ} (hK : K'' - x * K' + σ * K = 0)
    (hy : y'' - x * y' + σ * y = K) :
    (-x * exp (-x ^ 2 / 2)) * (K * y' - K' * y) +
        exp (-x ^ 2 / 2) * (K' * y' + K * y'' - (K'' * y + K' * y')) =
      exp (-x ^ 2 / 2) * K ^ 2 := by
  have e1 : K'' = x * K' - σ * K := by linarith
  have e2 : y'' = K + x * y' - σ * y := by linarith
  rw [e1, e2]; ring

/-- The Wronskian identity as a derivative statement along solutions. -/
theorem hasDerivAt_wronskian {K y K' y' : ℝ → ℝ} {σ x : ℝ}
    (hK : HasDerivAt K (K' x) x) (hK' : HasDerivAt K' (x * K' x - σ * K x) x)
    (hy : HasDerivAt y (y' x) x) (hy' : HasDerivAt y' (K x + x * y' x - σ * y x) x) :
    HasDerivAt (fun t => exp (-t ^ 2 / 2) * (K t * y' t - K' t * y t))
      (exp (-x ^ 2 / 2) * K x ^ 2) x := by
  have h := (hasDerivAt_gaussian x).fun_mul ((hK.fun_mul hy').fun_sub (hK'.fun_mul hy))
  convert h using 1
  ring

/-! ### Lemma `htail:comparison`: the flux identity for the polynomial fuel branch -/

/-- With `p = μ/a`, `b = a/ν`, `z = x^{-p} f`, `𝒦 = x^{2p} e^{-b x²/2}` and
`Q = E/ν + p(1-p)/x²`, a solution of `ν f'' - a x f' + (μ - E) f = 0` satisfies
`z'' + (2p/x - b x) z' = Q z`, which is the flux identity `(𝒦 z')' = 𝒦 Q z`
since `𝒦'/𝒦 = 2p/x - b x`. Here we verify the algebraic identity: substituting
`f = x^p z` into the fuel equation gives `ν x^p (z'' + (2p/x - bx) z' - Q z) = 0`. -/
theorem htail_flux_algebra {a ν p E x z z' z'' : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    -- `f = x^p z`, `f' = p x^{p-1} z + x^p z'`, `f'' = p(p-1) x^{p-2} z + 2p x^{p-1} z' + x^p z''`,
    -- and `μ = a p`
    ν * (p * (p - 1) * x ^ (p - 2) * z + 2 * p * x ^ (p - 1) * z' + x ^ p * z'')
        - a * x * (p * x ^ (p - 1) * z + x ^ p * z') + (a * p - E) * (x ^ p * z) =
      ν * x ^ p * (z'' + (2 * p / x - (a / ν) * x) * z' - (E / ν + p * (1 - p) / x ^ 2) * z) := by
  have h1 : x ^ (p - 1) = x ^ p / x := rpow_sub_one hx.ne' p
  have h2 : x ^ (p - 2) = x ^ p / x ^ 2 := by
    rw [rpow_sub hx, rpow_two]
  rw [h1, h2]
  field_simp
  ring

end ThermoBlowup
