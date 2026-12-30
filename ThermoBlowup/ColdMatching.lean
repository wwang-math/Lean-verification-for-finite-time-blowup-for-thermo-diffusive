/-
# The leading matching equation (Corollary `coldv3:matching`)

> **Corollary `coldv3:matching`.** Fix `c₀` and let `ν ∈ [1/2, 1]`. For `a` large and
> `|z - c₀| ≤ 1` put `P_*(a) = 2a e^{a/2} ∫₀¹ e^{-at²/2} dt`, `ξ_z = 1 + (z - c₀)/P_*(a)`,
> `b = ξ_z √(a/ν)`, `μ_K = a σ(b)`, `g(b) = k(b)/b` and
> `Λ(a, z) = log β + log a - log P_*(a) + log ξ_z + log g(b)`. Uniformly in `ν`:
> `∂_a Λ = -1/2 + 1/(2a) + O(a⁻² + P_*⁻¹)`, `|∂_z Λ| ≤ C/P_*`,
> `∂_a μ_K/μ_K = -1/(2ν) + 3/(2a) + O(a⁻² + a/P_*)`, `|∂_z μ_K|/μ_K ≤ C a/P_*`.
> For all large `β` the equation `Λ(a, c₀) = 0` has exactly one large solution `a_c(β)`, with
> `a_c = 2 log β + O(log log β)`, `β a_c' = 2 + O(a_c⁻¹)` and `P_*(a_c) = β a_c (1 + O(a_c⁻¹))`.
> On `|a - a_c| ≤ 1`, `|z - c₀| ≤ 1`: `μ_K ≤ C a/β` and `μ_K/(ν P_*²) ≤ C/(β³ a)`.

This file starts with the function `P_*`: its closed form `P_*(a) = 2√a e^{a/2} F(√a)`, the exact
derivative `P_*'/P_* = 1/2 + 1/(2a) + 1/P_*`, and `|P_* - √(2πa) e^{a/2}| ≤ 2`.
-/
import ThermoBlowup.ColdAsymptotics

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The function `P_*` -/

/-- `P_*(a) = 2a e^{a/2} ∫₀¹ e^{-at²/2} dt`. -/
noncomputable def Pstar (a : ℝ) : ℝ :=
  2 * a * exp (a / 2) * ∫ t in (0 : ℝ)..1, exp (-(a * t ^ 2) / 2)

/-- The closed form `P_*(a) = 2√a e^{a/2} F(√a)`, `F(t) = ∫₀ᵗ e^{-s²/2}`. -/
lemma Pstar_eq {a : ℝ} (ha : 0 < a) : Pstar a = 2 * √a * exp (a / 2) * gaussF √a := by
  have hs : 0 < √a := sqrt_pos.mpr ha
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun s : ℝ => exp (-s ^ 2 / 2)) hs.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have e : ∀ t : ℝ, exp (-(√a * t) ^ 2 / 2) = exp (-(a * t ^ 2) / 2) := by
    intro t; congr 1; rw [mul_pow, sq_sqrt ha.le]
  simp only [e] at h
  have key : a * (√a)⁻¹ = √a := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', mul_self_sqrt ha.le]
  unfold Pstar gaussF
  rw [h]
  calc 2 * a * exp (a / 2) * ((√a)⁻¹ * ∫ x in (0 : ℝ)..√a, exp (-x ^ 2 / 2)) =
      2 * (a * (√a)⁻¹) * exp (a / 2) * ∫ x in (0 : ℝ)..√a, exp (-x ^ 2 / 2) := by ring
    _ = 2 * √a * exp (a / 2) * ∫ x in (0 : ℝ)..√a, exp (-x ^ 2 / 2) := by rw [key]

/-- **The exact identity** `P_*' = P_* (1/2 + 1/(2a)) + 1`, i.e.
`P_*'/P_* = 1/2 + 1/(2a) + P_*⁻¹`. -/
lemma hasDerivAt_Pstar {a : ℝ} (ha : 0 < a) :
    HasDerivAt Pstar (Pstar a * (1 / 2 + 1 / (2 * a)) + 1) a := by
  have hs : 0 < √a := sqrt_pos.mpr ha
  have h1 : HasDerivAt (fun x => √x) (1 / (2 * √a)) a := hasDerivAt_sqrt ha.ne'
  have h2 : HasDerivAt (fun x : ℝ => exp (x / 2)) (exp (a / 2) * (1 / 2)) a :=
    ((hasDerivAt_id' a).div_const 2).exp
  have h3 : HasDerivAt (fun x => gaussF √x) (exp (-(√a) ^ 2 / 2) * (1 / (2 * √a))) a :=
    (hasDerivAt_gaussF √a).comp a h1
  have h := ((h1.const_mul 2).fun_mul h2).fun_mul h3
  have heq : ∀ᶠ x in 𝓝 a, Pstar x = 2 * √x * exp (x / 2) * gaussF √x := by
    filter_upwards [lt_mem_nhds ha] with x hx using Pstar_eq hx
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Pstar_eq ha, sq_sqrt ha.le]
  have hE : exp (-a / 2) = (exp (a / 2))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [hE]
  have hsa : √a * √a = a := mul_self_sqrt ha.le
  have hE0 : exp (a / 2) ≠ 0 := (exp_pos _).ne'
  have hs0 : √a ≠ 0 := hs.ne'
  set E := exp (a / 2) with hEdef
  set s := √a with hsdef
  rw [← hsa]
  field_simp
  ring

lemma gaussF_one_ge : 1 / 2 ≤ gaussF 1 := by
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => s / 2) (φ' := fun _ => 1 / 2)
    (ψ := gaussF) (ψ' := fun s => exp (-s ^ 2 / 2)) zero_le_one
    (fun s _ => (hasDerivAt_id' s).div_const 2) (fun s _ => hasDerivAt_gaussF s)
    (fun s hs => by
      have := add_one_le_exp (-s ^ 2 / 2)
      nlinarith [hs.1, hs.2])
  simp only [gaussF_zero, zero_div, sub_zero] at hc
  linarith

lemma Pstar_pos {a : ℝ} (ha : 0 < a) : 0 < Pstar a := by
  rw [Pstar_eq ha]
  have := gaussF_nonneg (sqrt_nonneg a)
  have hF : 0 < gaussF √a := by
    have h := (hasDerivAt_gaussF 0).hasDerivWithinAt (s := Ici 0)
    have hmono := monotone_gaussF
    -- `F` is strictly increasing, so `F(√a) > F(0) = 0`
    have hstrict : StrictMono gaussF :=
      strictMono_of_deriv_pos (fun t => by rw [(hasDerivAt_gaussF t).deriv]; exact exp_pos _)
    have := hstrict (sqrt_pos.mpr ha)
    rwa [gaussF_zero] at this
  positivity

/-- Two-sided bound `√a e^{a/2} ≤ P_*(a) ≤ 4√a e^{a/2}` for `a ≥ 1`. -/
lemma Pstar_bounds {a : ℝ} (ha : 1 ≤ a) :
    √a * exp (a / 2) ≤ Pstar a ∧ Pstar a ≤ 4 * √a * exp (a / 2) := by
  have ha0 : 0 < a := by linarith
  rw [Pstar_eq ha0]
  have h1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have hF1 : 1 / 2 ≤ gaussF √a := gaussF_one_ge.trans (monotone_gaussF h1)
  have hF2 : gaussF √a ≤ 2 := (gaussF_le_Jinf _).trans Jinf_le_two
  have hp : 0 ≤ √a * exp (a / 2) := by positivity
  constructor
  · calc √a * exp (a / 2) = 2 * (√a * exp (a / 2)) * (1 / 2) := by ring
      _ ≤ 2 * (√a * exp (a / 2)) * gaussF √a := mul_le_mul_of_nonneg_left hF1 (by positivity)
      _ = 2 * √a * exp (a / 2) * gaussF √a := by ring
  · calc 2 * √a * exp (a / 2) * gaussF √a = 2 * (√a * exp (a / 2)) * gaussF √a := by ring
      _ ≤ 2 * (√a * exp (a / 2)) * 2 := mul_le_mul_of_nonneg_left hF2 (by positivity)
      _ = 4 * √a * exp (a / 2) := by ring

/-- **Gaussian tail integration**: `|P_*(a) - √(2πa) e^{a/2}| ≤ 2`, i.e.
`P_* = √(2πa) e^{a/2} (1 + O(e^{-a/2}/√a))`. -/
theorem Pstar_asymp {a : ℝ} (ha : 0 < a) : |Pstar a - √(2 * π * a) * exp (a / 2)| ≤ 2 := by
  have hs : 0 < √a := sqrt_pos.mpr ha
  have hJ : √(2 * π * a) = 2 * √a * Jinf := by
    rw [show 2 * π * a = (2 * √a * Jinf) ^ 2 by
      rw [mul_pow, mul_pow, sq_sqrt ha.le, Jinf, sq_sqrt (by positivity)]; ring]
    exact sqrt_sq (by have := Jinf_pos; positivity)
  rw [Pstar_eq ha, hJ]
  have htail := Jinf_sub_gaussF_le hs
  have hle := gaussF_le_Jinf √a
  have he : exp (a / 2) * exp (-(√a) ^ 2 / 2) = 1 := by
    rw [sq_sqrt ha.le, ← exp_add]; ring_nf; simp
  have e : 2 * √a * exp (a / 2) * gaussF √a - 2 * √a * Jinf * exp (a / 2) =
      -(2 * √a * exp (a / 2) * (Jinf - gaussF √a)) := by ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  calc 2 * √a * exp (a / 2) * (Jinf - gaussF √a) ≤
      2 * √a * exp (a / 2) * (exp (-(√a) ^ 2 / 2) / √a) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 2 * (exp (a / 2) * exp (-(√a) ^ 2 / 2)) := by field_simp
    _ = 2 := by rw [he, mul_one]

/-- `log P_*(a) = a/2 + (log a)/2 + O(1)`: precisely `0 ≤ log P_* - a/2 - (log a)/2 ≤ log 4`
for `a ≥ 1`. -/
lemma log_Pstar {a : ℝ} (ha : 1 ≤ a) :
    0 ≤ log (Pstar a) - (a / 2 + log a / 2) ∧ log (Pstar a) - (a / 2 + log a / 2) ≤ log 4 := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have hF1 : 1 / 2 ≤ gaussF √a := gaussF_one_ge.trans (monotone_gaussF h1)
  have hF2 : gaussF √a ≤ 2 := (gaussF_le_Jinf _).trans Jinf_le_two
  have hFpos : 0 < gaussF √a := by linarith
  have hlogsqrt : log √a = log a / 2 := by
    rw [sqrt_eq_rpow, log_rpow ha0]; ring
  have e : log (Pstar a) - (a / 2 + log a / 2) = log (2 * gaussF √a) := by
    rw [Pstar_eq ha0, show 2 * √a * exp (a / 2) * gaussF √a =
      (2 * gaussF √a) * √a * exp (a / 2) by ring,
      log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (sqrt_pos.mpr ha0).ne',
      log_exp, hlogsqrt]
    ring
  rw [e]
  constructor
  · exact log_nonneg (by linarith)
  · exact log_le_log (by positivity) (by linarith)

/-! ### The matching quantities and their derivatives -/

/-- `ξ_z = 1 + (z - c₀)/P_*(a)`. -/
noncomputable def xiM (c₀ a z : ℝ) : ℝ := 1 + (z - c₀) / Pstar a

/-- `b = ξ_z √(a/ν)`. -/
noncomputable def bM (ν c₀ a z : ℝ) : ℝ := xiM c₀ a z * √(a / ν)

/-- `g(b) = k(b)/b`, `k(b) = -K'_{σ(b)}(b)`. -/
noncomputable def gK (K K' : ℝ → ℝ → ℝ) (b : ℝ) : ℝ := -K' (ColdFamily.sigmaOf K b) b / b

/-- `Λ(a, z) = log β + log a - log P_*(a) + log ξ_z + log g(b)`. -/
noncomputable def LambdaM (K K' : ℝ → ℝ → ℝ) (β ν c₀ a z : ℝ) : ℝ :=
  log β + log a - log (Pstar a) + log (xiM c₀ a z) + log (gK K K' (bM ν c₀ a z))

/-- `μ_K = a σ(b)`. -/
noncomputable def muK (K : ℝ → ℝ → ℝ) (ν c₀ a z : ℝ) : ℝ :=
  a * ColdFamily.sigmaOf K (bM ν c₀ a z)

/-- The root `a_c(β)` of the scalar matching equation `Λ(a, c₀) = 0` in `[A, ∞)` (the least one;
`ColdFamily.matching_root` shows it is the only one for large `β`). -/
noncomputable def acRoot (K K' : ℝ → ℝ → ℝ) (ν c₀ A β : ℝ) : ℝ :=
  sInf {a | A ≤ a ∧ LambdaM K K' β ν c₀ a c₀ = 0}

lemma LambdaM_eq (K K' : ℝ → ℝ → ℝ) (β ν c₀ a z : ℝ) :
    LambdaM K K' β ν c₀ a z = log β + LambdaM K K' 1 ν c₀ a z := by
  simp only [LambdaM, log_one]; ring

section Algebra

/-- `1/2 ≤ ξ ≤ 3/2`. -/
lemma xi_bounds {ζ P : ℝ} (hP : 2 ≤ P) (hζ : |ζ| ≤ 1) :
    1 / 2 ≤ 1 + ζ / P ∧ 1 + ζ / P ≤ 3 / 2 := by
  have hP0 : 0 < P := by linarith
  have h : |ζ / P| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith
  have := abs_le.mp h
  constructor <;> linarith

/-- `|∂_a ξ| ≤ 2/P_*`. -/
lemma xi_deriv_bound {a ζ P : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ P) (hζ : |ζ| ≤ 1) :
    |-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2| ≤ 2 / P := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hq : 1 / (2 * a) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq0 : 0 ≤ 1 / (2 * a) := by positivity
  have hX : 0 ≤ P * (1 / 2 + 1 / (2 * a)) + 1 := by positivity
  have hX2 : P * (1 / 2 + 1 / (2 * a)) + 1 ≤ 2 * P := by nlinarith
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hX, abs_of_pos (by positivity : (0 : ℝ) < P ^ 2),
    div_le_div_iff₀ (by positivity) hP0]
  have h1 : |ζ| * (P * (1 / 2 + 1 / (2 * a)) + 1) ≤ 1 * (2 * P) :=
    mul_le_mul hζ hX2 hX zero_le_one
  nlinarith

/-- The `a`-derivative of `Λ`, as algebra. -/
lemma Lambda_a_alg {a P ζ r Lg : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ P) (hζ : |ζ| ≤ 1) (hr0 : 0 < r)
    (hr1 : a ≤ r ^ 2) (hLg : |Lg| ≤ 20 / ((1 + ζ / P) * r) ^ 3) :
    |a⁻¹ - (P * (1 / 2 + 1 / (2 * a)) + 1) / P +
        (-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2) / (1 + ζ / P) +
        Lg * ((-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2) * r + (1 + ζ / P) * (r / (2 * a))) -
      (-1 / 2 + 1 / (2 * a))| ≤ 400 * (1 / a ^ 2 + 1 / P) := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP hζ
  have hu := xi_deriv_bound ha hP hζ
  set ξ := 1 + ζ / P with hξ
  set u := -ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 with hudef
  set b := ξ * r with hb
  have hb0 : 0 < b := by positivity
  have hbr : r / 2 ≤ b := by rw [hb]; nlinarith
  -- `r / b³ ≤ 8/a` and `1/b² ≤ 4/a`
  have hb3 : r / b ^ 3 ≤ 8 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h1 : (r / 2) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hbr 3
    nlinarith
  have hb2 : 1 / b ^ 2 ≤ 4 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h1 : (r / 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hbr 2
    nlinarith
  -- the three error terms
  have e1 : |u / ξ| ≤ 4 / P := by
    have hξ0 : 0 < ξ := by linarith
    rw [abs_div, abs_of_pos hξ0, div_le_iff₀ hξ0]
    have h1 : 4 / P * (1 / 2) ≤ 4 / P * ξ := mul_le_mul_of_nonneg_left hξ1 (by positivity)
    have h2 : 4 / P * (1 / 2) = 2 / P := by ring
    linarith
  have e2 : |Lg * (u * r)| ≤ 320 / P := by
    rw [abs_mul, abs_mul, abs_of_pos hr0]
    calc |Lg| * (|u| * r) ≤ 20 / b ^ 3 * (2 / P * r) :=
          mul_le_mul hLg (mul_le_mul_of_nonneg_right hu hr0.le) (by positivity) (by positivity)
      _ = 40 / P * (r / b ^ 3) := by ring
      _ ≤ 40 / P * (8 / a) := mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = 320 / P * (1 / a) := by ring
      _ ≤ 320 / P * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one ha0]; exact ha
      _ = 320 / P := mul_one _
  have e3 : |Lg * (ξ * (r / (2 * a)))| ≤ 40 / a ^ 2 := by
    have : ξ * (r / (2 * a)) = b / (2 * a) := by rw [hb]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < b / (2 * a))]
    calc |Lg| * (b / (2 * a)) ≤ 20 / b ^ 3 * (b / (2 * a)) :=
          mul_le_mul_of_nonneg_right hLg (by positivity)
      _ = 10 / a * (1 / b ^ 2) := by field_simp; ring
      _ ≤ 10 / a * (4 / a) := mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = 40 / a ^ 2 := by ring
  have e : a⁻¹ - (P * (1 / 2 + 1 / (2 * a)) + 1) / P + u / ξ + Lg * (u * r + ξ * (r / (2 * a))) -
      (-1 / 2 + 1 / (2 * a)) = -(1 / P) + u / ξ + Lg * (u * r) + Lg * (ξ * (r / (2 * a))) := by
    field_simp; ring
  rw [e]
  have hP1 : 0 < 1 / P := by positivity
  calc |-(1 / P) + u / ξ + Lg * (u * r) + Lg * (ξ * (r / (2 * a)))| ≤
      |-(1 / P)| + |u / ξ| + |Lg * (u * r)| + |Lg * (ξ * (r / (2 * a)))| := by
        have h1 := abs_add_le (-(1 / P) + u / ξ + Lg * (u * r)) (Lg * (ξ * (r / (2 * a))))
        have h2 := abs_add_le (-(1 / P) + u / ξ) (Lg * (u * r))
        have h3 := abs_add_le (-(1 / P)) (u / ξ)
        linarith
    _ ≤ 1 / P + 4 / P + 320 / P + 40 / a ^ 2 := by
        rw [abs_neg, abs_of_pos hP1]; linarith
    _ ≤ 400 * (1 / a ^ 2 + 1 / P) := by
        have : 0 ≤ 1 / a ^ 2 := by positivity
        have h4 : 1 / P + 4 / P + 320 / P = 325 * (1 / P) := by ring
        have h5 : 40 / a ^ 2 = 40 * (1 / a ^ 2) := by ring
        rw [h4, h5]; nlinarith

/-- The `z`-derivative of `Λ`, as algebra. -/
lemma Lambda_z_alg {a P ζ r Lg : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ P) (hζ : |ζ| ≤ 1) (hr0 : 0 < r)
    (hr1 : a ≤ r ^ 2) (hLg : |Lg| ≤ 20 / ((1 + ζ / P) * r) ^ 3) :
    |1 / P / (1 + ζ / P) + Lg * (1 / P * r)| ≤ 400 / P := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP hζ
  set ξ := 1 + ζ / P with hξ
  set b := ξ * r with hb
  have hb0 : 0 < b := by positivity
  have hbr : r / 2 ≤ b := by rw [hb]; nlinarith
  have hb3 : r / b ^ 3 ≤ 8 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h1 : (r / 2) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hbr 3
    nlinarith
  have e1 : |1 / P / ξ| ≤ 2 / P := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
    have : 2 / P * (1 / 2) ≤ 2 / P * ξ := mul_le_mul_of_nonneg_left hξ1 (by positivity)
    linarith [show 2 / P * (1 / 2) = 1 / P by ring]
  have e2 : |Lg * (1 / P * r)| ≤ 160 / P := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / P * r)]
    calc |Lg| * (1 / P * r) ≤ 20 / b ^ 3 * (1 / P * r) :=
          mul_le_mul_of_nonneg_right hLg (by positivity)
      _ = 20 / P * (r / b ^ 3) := by ring
      _ ≤ 20 / P * (8 / a) := mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = 160 / P * (1 / a) := by ring
      _ ≤ 160 / P * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one ha0]; exact ha
      _ = 160 / P := mul_one _
  calc |1 / P / ξ + Lg * (1 / P * r)| ≤ |1 / P / ξ| + |Lg * (1 / P * r)| := abs_add_le _ _
    _ ≤ 2 / P + 160 / P := add_le_add e1 e2
    _ ≤ 400 / P := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hP0.le

/-- `|σ'/σ| ≤ 2b` from `σ'/σ = -b + b⁻¹ + O(b⁻³)`. -/
lemma abs_le_two_mul_of_shape {b s : ℝ} (hb9 : 9 ≤ b) (hs : |s - (-b + 1 / b)| ≤ 19 / b ^ 3) :
    |s| ≤ 2 * b := by
  have hb0 : 0 < b := by linarith
  have h1 : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have h0 : 0 ≤ 1 / b := by positivity
  have h2 : 19 / b ^ 3 ≤ 1 := div_pow_le_one hb9 (by norm_num)
  have := abs_le.mp hs
  rw [abs_le]; constructor <;> linarith

lemma r_bounds {a ν r : ℝ} (ha : 0 < a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hr2 : r ^ 2 = a / ν) :
    a ≤ r ^ 2 ∧ r ^ 2 ≤ 2 * a := by
  have hν0 : 0 < ν := by linarith [hν.1]
  constructor
  · rw [hr2, le_div_iff₀ hν0]
    have := mul_le_mul_of_nonneg_left hν.2 ha.le
    linarith
  · rw [hr2, div_le_iff₀ hν0]
    have := mul_le_mul_of_nonneg_left hν.1 ha.le
    linarith

/-- The `a`-derivative of `μ_K`, as algebra. -/
lemma mu_a_alg {a P ζ ν r s : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ P) (hζ : |ζ| ≤ 1)
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hr0 : 0 < r) (hr2 : r ^ 2 = a / ν)
    (hb9 : 9 ≤ (1 + ζ / P) * r)
    (hs : |s - (-((1 + ζ / P) * r) + 1 / ((1 + ζ / P) * r))| ≤ 19 / ((1 + ζ / P) * r) ^ 3) :
    |a⁻¹ + s * ((-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2) * r + (1 + ζ / P) * (r / (2 * a))) -
      (-1 / (2 * ν) + 3 / (2 * a))| ≤ 400 * (1 / a ^ 2 + a / P) := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP hζ
  have hu := xi_deriv_bound ha hP hζ
  obtain ⟨har2, hr2a⟩ := r_bounds ha0 hν hr2
  have hsb := abs_le_two_mul_of_shape hb9 hs
  set ξ := 1 + ζ / P with hξ
  set u := -ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 with hudef
  set b := ξ * r with hb
  have hb0 : 0 < b := by positivity
  have hbr : r / 2 ≤ b := by rw [hb]; nlinarith
  have hb2 : 1 / b ^ 2 ≤ 4 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h1 : (r / 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hbr 2
    nlinarith
  -- the identity
  have hb2' : b ^ 2 = ξ ^ 2 * (a / ν) := by rw [hb, mul_pow, hr2]
  have hq : b ^ 2 / (2 * a) = ξ ^ 2 / (2 * ν) := by rw [hb2']; field_simp
  have hbb : 1 / b * b = 1 := by field_simp
  have hξr : ξ * (r / (2 * a)) = b / (2 * a) := by rw [hb]; ring
  have key : a⁻¹ + s * (u * r + ξ * (r / (2 * a))) - (-1 / (2 * ν) + 3 / (2 * a)) =
      s * (u * r) + (1 - ξ ^ 2) / (2 * ν) + (s - (-b + 1 / b)) * b / (2 * a) := by
    rw [hξr]
    linear_combination (1 / (2 * a)) * hbb - hq
  rw [key]
  have t1 : |s * (u * r)| ≤ 12 * a / P := by
    rw [abs_mul, abs_mul, abs_of_pos hr0]
    calc |s| * (|u| * r) ≤ 2 * b * (2 / P * r) :=
          mul_le_mul hsb (mul_le_mul_of_nonneg_right hu hr0.le) (by positivity) (by positivity)
      _ = 4 * ξ * r ^ 2 / P := by rw [hb]; ring
      _ ≤ 4 * (3 / 2) * (2 * a) / P := by
          apply div_le_div_of_nonneg_right _ hP0.le
          apply mul_le_mul (mul_le_mul_of_nonneg_left hξ2 (by norm_num)) hr2a (by positivity)
            (by positivity)
      _ = 12 * a / P := by ring
  have t2 : |(1 - ξ ^ 2) / (2 * ν)| ≤ 3 * a / P := by
    have hζP : |ζ / P| ≤ 1 / P := by
      rw [abs_div, abs_of_pos hP0]; exact div_le_div_of_nonneg_right hζ hP0.le
    have e1 : 1 - ξ ^ 2 = -(ζ / P) * (2 + ζ / P) := by rw [hξ]; ring
    have h2 : |2 + ζ / P| ≤ 3 := by
      have := abs_le.mp hζP
      have : 1 / P ≤ 1 := by rw [div_le_one hP0]; linarith
      rw [abs_le]; constructor <;> linarith
    have haν : 1 ≤ 2 * a * ν := by
      have := mul_le_mul ha hν.1 (by norm_num) ha0.le
      linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ν), e1, abs_mul, abs_neg,
      div_le_iff₀ (by positivity)]
    calc |ζ / P| * |2 + ζ / P| ≤ 1 / P * 3 :=
          mul_le_mul hζP h2 (abs_nonneg _) (by positivity)
      _ = 3 / P * 1 := by ring
      _ ≤ 3 / P * (2 * a * ν) := mul_le_mul_of_nonneg_left haν (by positivity)
      _ = 3 * a / P * (2 * ν) := by ring
  have t3 : |(s - (-b + 1 / b)) * b / (2 * a)| ≤ 38 / a ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hb0, abs_of_pos (by positivity : (0 : ℝ) < 2 * a)]
    calc |s - (-b + 1 / b)| * b / (2 * a) ≤ 19 / b ^ 3 * b / (2 * a) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hs hb0.le
      _ = 19 / (2 * a) * (1 / b ^ 2) := by field_simp
      _ ≤ 19 / (2 * a) * (4 / a) := mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = 38 / a ^ 2 := by field_simp; ring
  have hsum : |s * (u * r) + (1 - ξ ^ 2) / (2 * ν) + (s - (-b + 1 / b)) * b / (2 * a)| ≤
      |s * (u * r)| + |(1 - ξ ^ 2) / (2 * ν)| + |(s - (-b + 1 / b)) * b / (2 * a)| := by
    have h1 := abs_add_le (s * (u * r) + (1 - ξ ^ 2) / (2 * ν)) ((s - (-b + 1 / b)) * b / (2 * a))
    have h2 := abs_add_le (s * (u * r)) ((1 - ξ ^ 2) / (2 * ν))
    linarith
  have h4 : 12 * a / P + 3 * a / P = 15 * (a / P) := by ring
  have h5 : 38 / a ^ 2 = 38 * (1 / a ^ 2) := by ring
  have h6 : 0 ≤ a / P := by positivity
  have h7 : 0 ≤ 1 / a ^ 2 := by positivity
  linarith

/-- The `z`-derivative of `μ_K`, as algebra. -/
lemma mu_z_alg {a P ζ ν r s : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ P) (hζ : |ζ| ≤ 1)
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hr0 : 0 < r) (hr2 : r ^ 2 = a / ν)
    (hb9 : 9 ≤ (1 + ζ / P) * r)
    (hs : |s - (-((1 + ζ / P) * r) + 1 / ((1 + ζ / P) * r))| ≤ 19 / ((1 + ζ / P) * r) ^ 3) :
    |s * (1 / P * r)| ≤ 400 * a / P := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP hζ
  obtain ⟨-, hr2a⟩ := r_bounds ha0 hν hr2
  have hsb := abs_le_two_mul_of_shape hb9 hs
  set ξ := 1 + ζ / P with hξ
  set b := ξ * r with hb
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / P * r)]
  calc |s| * (1 / P * r) ≤ 2 * b * (1 / P * r) := mul_le_mul_of_nonneg_right hsb (by positivity)
    _ = 2 * ξ * r ^ 2 / P := by rw [hb]; ring
    _ ≤ 2 * (3 / 2) * (2 * a) / P := by
        apply div_le_div_of_nonneg_right _ hP0.le
        apply mul_le_mul (mul_le_mul_of_nonneg_left hξ2 (by norm_num)) hr2a (by positivity)
          (by positivity)
    _ ≤ 400 * a / P := by
        apply div_le_div_of_nonneg_right _ hP0.le
        nlinarith

end Algebra

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

/-- The large-`b` estimates of Lemma `coldv3:asymptotics`, from one threshold `b₁ ≥ 9` on. -/
lemma large_b_facts (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ b₁ ≥ (9 : ℝ), ∀ b ≥ b₁,
      |sigmaOf K b - √(2 / π) * b * exp (-b ^ 2 / 2) * (1 - 1 / b ^ 2)| ≤
          40 * (b * exp (-b ^ 2 / 2)) / b ^ 4 ∧
        |-K' (sigmaOf K b) b - (b - 1 / b)| ≤ 18 / b ^ 3 ∧
        |deriv (sigmaOf K) b / sigmaOf K b - (-b + 1 / b)| ≤ 19 / b ^ 3 ∧
        DifferentiableAt ℝ (fun b => log (gK K K' b)) b ∧
        |deriv (fun b => log (gK K K' b)) b| ≤ 20 / b ^ 3 := by
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp
    ((hF.cold_asymptotics.and (hF.cold_log_k_deriv hY)).and (eventually_ge_atTop 9))
  refine ⟨max b₁ 9, le_max_right _ _, fun b hb => ?_⟩
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, -⟩ := hb₁ b (le_of_max_le_left hb)
  exact ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 1000000 in
/-- **Corollary `coldv3:matching`, the derivative estimates**, uniformly in `ν ∈ [1/2, 1]`,
`c₀`, `β` and `|z - c₀| ≤ 1`, for `a ≥ A`:
`∂_a Λ = -1/2 + 1/(2a) + O(a⁻² + P_*⁻¹)`, `|∂_z Λ| ≤ C/P_*`,
`∂_a μ_K/μ_K = -1/(2ν) + 3/(2a) + O(a⁻² + a/P_*)` and `|∂_z μ_K|/μ_K ≤ C a/P_*`
(with `C = 400`). -/
theorem matching_derivatives (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (2 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β z a : ℝ, A ≤ a → |z - c₀| ≤ 1 →
      (∃ L, HasDerivAt (fun a => LambdaM K K' β ν c₀ a z) L a ∧
          |L - (-1 / 2 + 1 / (2 * a))| ≤ 400 * (1 / a ^ 2 + 1 / Pstar a)) ∧
      (∃ L, HasDerivAt (fun z => LambdaM K K' β ν c₀ a z) L z ∧ |L| ≤ 400 / Pstar a) ∧
      (∃ M, HasDerivAt (fun a => muK K ν c₀ a z) M a ∧
          |M / muK K ν c₀ a z - (-1 / (2 * ν) + 3 / (2 * a))| ≤
            400 * (1 / a ^ 2 + a / Pstar a)) ∧
      (∃ M, HasDerivAt (fun z => muK K ν c₀ a z) M z ∧
          |M| / muK K ν c₀ a z ≤ 400 * a / Pstar a) := by
  obtain ⟨b₁, hb₁9, hb₁⟩ := hF.large_b_facts hY
  refine ⟨max 2 (4 * b₁ ^ 2), le_max_left _ _, fun ν hν c₀ β z a ha hz => ?_⟩
  have ha2 : 2 ≤ a := le_trans (le_max_left _ _) ha
  have hab : 4 * b₁ ^ 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPd := hasDerivAt_Pstar ha0
  set P := Pstar a with hPdef
  have hP2 : 2 ≤ P := by
    have h0 := (Pstar_bounds ha1).1
    have h1 : 1 ≤ √a := by
      rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha1
    have h2 : 2 ≤ exp (a / 2) := by have := add_one_le_exp (a / 2); linarith
    have := mul_le_mul h1 h2 (by norm_num) (sqrt_nonneg a)
    linarith
  have hP0 : 0 < P := by linarith
  set ζ := z - c₀ with hζ
  have hra : HasDerivAt (fun x => √(x / ν)) (√(a / ν) / (2 * a)) a := by
    have h := (hasDerivAt_sqrt (div_pos ha0 hν0).ne').comp a ((hasDerivAt_id' a).div_const ν)
    refine h.congr_deriv ?_
    have hr0 : 0 < √(a / ν) := sqrt_pos.mpr (div_pos ha0 hν0)
    have hr2 : √(a / ν) ^ 2 = a / ν := sq_sqrt (div_pos ha0 hν0).le
    have hν' : 1 / ν = √(a / ν) ^ 2 / a := by rw [hr2]; field_simp
    rw [hν']
    field_simp
  set r := √(a / ν) with hr
  have hr0 : 0 < r := sqrt_pos.mpr (div_pos ha0 hν0)
  have hr2 : r ^ 2 = a / ν := sq_sqrt (div_pos ha0 hν0).le
  obtain ⟨har2, hr2a⟩ := r_bounds ha0 hν hr2
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP2 hz
  have hξne : 1 + ζ / P ≠ 0 := by linarith
  have hbge : b₁ ≤ (1 + ζ / P) * r := by
    have h1 : r / 2 ≤ (1 + ζ / P) * r := by nlinarith
    have h2 : 2 * b₁ ≤ r := by
      have h3 : (2 * b₁) ^ 2 ≤ r ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' h3 hr0.le).2
    linarith
  obtain ⟨-, -, hsx, hgd, hgb⟩ := hb₁ _ hbge
  have hb9 : 9 ≤ (1 + ζ / P) * r := le_trans hb₁9 hbge
  have hb1 : 1 < (1 + ζ / P) * r := by linarith
  have hσ := (hF.hasDerivAt_sigmaOf hb1).differentiableAt.hasDerivAt
  have hg := hgd.hasDerivAt
  obtain ⟨⟨hσ0, -⟩, -⟩ := hF.sigmaOf_spec hb1.le
  -- derivatives in `a`
  have hξa : HasDerivAt (fun a => xiM c₀ a z) (-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2) a := by
    have h := ((hPd.inv hP0.ne').const_mul ζ).const_add 1
    have hfun : (fun a => xiM c₀ a z) = fun y => 1 + ζ * (Pstar y)⁻¹ := by
      funext y; simp only [xiM, hζ, div_eq_mul_inv]
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hba : HasDerivAt (fun a => bM ν c₀ a z)
      (-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 * r + (1 + ζ / P) * (r / (2 * a))) a :=
    hξa.fun_mul hra
  -- derivatives in `z`
  have hξz : HasDerivAt (fun z => xiM c₀ a z) (1 / P) z :=
    (((hasDerivAt_id' z).sub_const c₀).div_const P).const_add 1
  have hbz : HasDerivAt (fun z => bM ν c₀ a z) (1 / P * r) z := hξz.mul_const r
  have hg' : HasDerivAt (fun b => log (gK K K' b))
      (deriv (fun b => log (gK K K' b)) ((1 + ζ / P) * r)) (bM ν c₀ a z) := hg
  have hσ' : HasDerivAt (sigmaOf K) (deriv (sigmaOf K) ((1 + ζ / P) * r)) (bM ν c₀ a z) := hσ
  have hgca := hg'.comp a hba
  have hgcz := hg'.comp z hbz
  have hσca := hσ'.comp a hba
  have hσcz := hσ'.comp z hbz
  have hΛa := ((((hasDerivAt_const a (log β)).fun_add (hasDerivAt_log ha0.ne')).fun_sub
      (hPd.log hP0.ne')).fun_add (hξa.log hξne)).fun_add hgca
  have hΛz := ((hasDerivAt_const z (log β + log a - log (Pstar a))).fun_add
      (hξz.log hξne)).fun_add hgcz
  have hμa := (hasDerivAt_id' a).fun_mul hσca
  have hμz := hσcz.const_mul a
  refine ⟨⟨_, hΛa, ?_⟩, ⟨_, hΛz, ?_⟩, ⟨_, hμa, ?_⟩, ⟨_, hμz, ?_⟩⟩
  · rw [zero_add]
    exact Lambda_a_alg ha1 hP2 hz hr0 har2 hgb
  · rw [zero_add]
    exact Lambda_z_alg ha1 hP2 hz hr0 har2 hgb
  · have hμ : muK K ν c₀ a z = a * sigmaOf K ((1 + ζ / P) * r) := rfl
    have hbM : bM ν c₀ a z = (1 + ζ / P) * r := rfl
    have hσne : sigmaOf K ((1 + ζ / P) * r) ≠ 0 := hσ0.ne'
    have ha0' : a ≠ 0 := ha0.ne'
    simp only [Function.comp_apply, hbM]
    rw [hμ]
    have e : (1 * sigmaOf K ((1 + ζ / P) * r) + a * (deriv (sigmaOf K) ((1 + ζ / P) * r) *
        (-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 * r + (1 + ζ / P) * (r / (2 * a))))) /
        (a * sigmaOf K ((1 + ζ / P) * r)) =
        a⁻¹ + deriv (sigmaOf K) ((1 + ζ / P) * r) / sigmaOf K ((1 + ζ / P) * r) *
          (-ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 * r + (1 + ζ / P) * (r / (2 * a))) := by
      set σb := sigmaOf K ((1 + ζ / P) * r)
      set σd := deriv (sigmaOf K) ((1 + ζ / P) * r)
      set B := -ζ * (P * (1 / 2 + 1 / (2 * a)) + 1) / P ^ 2 * r + (1 + ζ / P) * (r / (2 * a))
      field_simp
    rw [e]
    exact mu_a_alg ha1 hP2 hz hν hr0 hr2 hb9 hsx
  · have hμ : muK K ν c₀ a z = a * sigmaOf K ((1 + ζ / P) * r) := rfl
    have hσne : sigmaOf K ((1 + ζ / P) * r) ≠ 0 := hσ0.ne'
    rw [hμ]
    have e : |a * (deriv (sigmaOf K) ((1 + ζ / P) * r) * (1 / P * r))| /
        (a * sigmaOf K ((1 + ζ / P) * r)) =
        |deriv (sigmaOf K) ((1 + ζ / P) * r) / sigmaOf K ((1 + ζ / P) * r) * (1 / P * r)| := by
      simp only [abs_mul, abs_div, abs_one, abs_of_pos ha0, abs_of_pos hP0, abs_of_pos hr0,
        abs_of_pos hσ0]
      field_simp
    rw [e]
    exact mu_z_alg ha1 hP2 hz hν hr0 hr2 hb9 hsx

end ColdFamily

/-- `P_*(a) ≥ a²` for `a ≥ 48`. -/
lemma sq_le_Pstar {a : ℝ} (ha : 48 ≤ a) : a ^ 2 ≤ Pstar a := by
  have ha1 : 1 ≤ a := by linarith
  have h1 := (Pstar_bounds ha1).1
  have h2 : (a / 2) ^ 3 / 6 ≤ exp (a / 2) := by
    have := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 3
    norm_num [Nat.factorial] at this
    linarith
  have h3 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha1
  have h4 : a ^ 2 ≤ (a / 2) ^ 3 / 6 := by
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ a - 48)]
  have h5 : exp (a / 2) ≤ √a * exp (a / 2) := le_mul_of_one_le_left (exp_pos _).le h3
  linarith

/-- `g = k/b = 1 + O(b⁻²)`, from `k = b - b⁻¹ + O(b⁻³)`. -/
lemma g_bounds_alg {b k a : ℝ} (hb9 : 9 ≤ b) (hab : a ≤ b ^ 2) (ha : 4 ≤ a)
    (hk : |k - (b - 1 / b)| ≤ 18 / b ^ 3) :
    |k / b - 1| ≤ 2 / a ∧ 1 / 2 ≤ k / b ∧ k / b ≤ 1 := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have e : k / b - 1 = (k - (b - 1 / b)) / b - 1 / b ^ 2 := by field_simp; ring
  have h1 : |(k - (b - 1 / b)) / b| ≤ 18 / b ^ 4 := by
    rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
    calc |k - (b - 1 / b)| ≤ 18 / b ^ 3 := hk
      _ = 18 / b ^ 4 * b := by field_simp
  have h2 : 18 / b ^ 4 ≤ 1 / b ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (18 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [pow_pos hb0 2]
  have h3 : 1 / b ^ 2 ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
  have h4 : 0 ≤ 1 / b ^ 2 := by positivity
  have h5 : 2 / a = 2 * (1 / a) := by ring
  have h6 : 1 / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ha
  have := abs_le.mp h1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · linarith
  · linarith

/-- `σ ≤ 2 b e^{-b²/2}`, from `σ = √(2/π) b e^{-b²/2}(1 - b⁻² + O(b⁻⁴))`. -/
lemma sigma_le_alg {b E σ : ℝ} (hb9 : 9 ≤ b) (hE : 0 < E)
    (hσx : |σ - √(2 / π) * b * E * (1 - 1 / b ^ 2)| ≤ 40 * (b * E) / b ^ 4) :
    σ ≤ 2 * b * E := by
  have hb0 : 0 < b := by linarith
  have hbE : 0 < b * E := by positivity
  rw [sqrt_two_div_pi] at hσx
  have hσx' := (abs_le.mp hσx).2
  have hinv : Jinf⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_Jinf
  have h1b2 : 1 / b ^ 2 ≤ 1 := div_pow_le_one hb9 (by norm_num)
  have h1b20 : 0 ≤ 1 / b ^ 2 := by positivity
  have h40 : 40 / b ^ 4 ≤ 1 := div_pow_le_one hb9 (by norm_num)
  have h1 : Jinf⁻¹ * b * E * (1 - 1 / b ^ 2) ≤ b * E := by
    have h2 : Jinf⁻¹ * (1 - 1 / b ^ 2) ≤ 1 := by
      calc Jinf⁻¹ * (1 - 1 / b ^ 2) ≤ 1 * 1 :=
            mul_le_mul hinv (by linarith) (by linarith) zero_le_one
        _ = 1 := by ring
    calc Jinf⁻¹ * b * E * (1 - 1 / b ^ 2) = Jinf⁻¹ * (1 - 1 / b ^ 2) * (b * E) := by ring
      _ ≤ 1 * (b * E) := mul_le_mul_of_nonneg_right h2 hbE.le
      _ = b * E := one_mul _
  have h2 : 40 * (b * E) / b ^ 4 ≤ b * E := by
    calc 40 * (b * E) / b ^ 4 = 40 / b ^ 4 * (b * E) := by ring
      _ ≤ 1 * (b * E) := mul_le_mul_of_nonneg_right h40 hbE.le
      _ = b * E := one_mul _
  linarith

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

/-- The facts behind the scalar matching equation `Λ(a, c₀) = 0`, for `a ≥ A`, uniformly in
`ν ∈ [1/2, 1]` and `c₀`: the derivative of `Φ_ν(a) = Λ(a, c₀) - log β` is `-1/2 + O(a⁻¹)`,
`Φ_ν(a) = -a/2 + (log a)/2 + O(1)`, `g(b) = 1 + O(a⁻¹)` at `z = c₀`, and on `|z - c₀| ≤ 1`,
`μ_K ≤ 12 a^{3/2} e^{-a/2}`. -/
lemma root_facts (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (100 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ a : ℝ, A ≤ a →
      (∃ L, HasDerivAt (fun a => LambdaM K K' 1 ν c₀ a c₀) L a ∧ |L + 1 / 2| ≤ 9 / a) ∧
      -a / 2 + log a / 2 - log 8 ≤ LambdaM K K' 1 ν c₀ a c₀ ∧
      LambdaM K K' 1 ν c₀ a c₀ ≤ -a / 2 + log a / 2 ∧
      |gK K K' (bM ν c₀ a c₀) - 1| ≤ 2 / a ∧
      ∀ z, |z - c₀| ≤ 1 → 0 < muK K ν c₀ a z ∧ muK K ν c₀ a z ≤ 12 * a * √a * exp (-a / 2) := by
  obtain ⟨A₁, hA₁2, hA₁⟩ := hF.matching_derivatives hY
  obtain ⟨b₁, hb₁9, hb₁⟩ := hF.large_b_facts hY
  refine ⟨max (max A₁ 100) (4 * b₁ ^ 2), le_trans (le_max_right _ _) (le_max_left _ _),
    fun ν hν c₀ a ha => ?_⟩
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha100 : 100 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have hab₁ : 4 * b₁ ^ 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPa := sq_le_Pstar (by linarith : (48 : ℝ) ≤ a)
  have hP0 : 0 < Pstar a := lt_of_lt_of_le (by positivity) hPa
  have hxi : xiM c₀ a c₀ = 1 := by simp [xiM]
  have hbdef : bM ν c₀ a c₀ = √(a / ν) := by simp [bM, hxi]
  have hb0 : 0 < √(a / ν) := sqrt_pos.mpr (div_pos ha0 hν0)
  have hb2 : √(a / ν) ^ 2 = a / ν := sq_sqrt (div_pos ha0 hν0).le
  obtain ⟨hab2, hb2a⟩ := r_bounds ha0 hν hb2
  have hbb₁ : b₁ ≤ √(a / ν) := by
    have : b₁ ^ 2 ≤ √(a / ν) ^ 2 := by have := sq_nonneg b₁; linarith
    exact (abs_le_of_sq_le_sq' this hb0.le).2
  obtain ⟨-, hkx, -, -, -⟩ := hb₁ _ hbb₁
  have hb9 : 9 ≤ √(a / ν) := le_trans hb₁9 hbb₁
  obtain ⟨hg1, hg2, hg3⟩ := g_bounds_alg hb9 hab2 (by linarith) hkx
  have hgdef : gK K K' (bM ν c₀ a c₀) = -K' (sigmaOf K √(a / ν)) √(a / ν) / √(a / ν) := by
    rw [hbdef]; rfl
  have hΛ : LambdaM K K' 1 ν c₀ a c₀ = log a - log (Pstar a) + log (gK K K' (bM ν c₀ a c₀)) := by
    simp only [LambdaM, hxi, log_one]; ring
  obtain ⟨hlP1, hlP2⟩ := log_Pstar (by linarith : (1 : ℝ) ≤ a)
  have hlg1 : log (gK K K' (bM ν c₀ a c₀)) ≤ 0 := by
    rw [hgdef]; exact log_nonpos (by linarith) hg3
  have hlg2 : -log 2 ≤ log (gK K K' (bM ν c₀ a c₀)) := by
    rw [hgdef, ← log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact log_le_log (by norm_num) hg2
  have hl8 : log 8 = log 4 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨L, hL, hLb⟩, -⟩ := hA₁ ν hν c₀ 1 c₀ a haA₁ (by simp)
    refine ⟨L, hL, ?_⟩
    have h1 : 1 / Pstar a ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) hPa
    have h2 : 1 / a ^ 2 ≤ 1 / (100 * a) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc 100 * a ≤ a * a := mul_le_mul_of_nonneg_right ha100 ha0.le
        _ = a ^ 2 := (sq a).symm
    have h3 : 400 * (1 / a ^ 2 + 1 / Pstar a) ≤ 8 / a := by
      have e : 400 * (1 / (100 * a)) = 4 / a := by field_simp; ring
      have e2 : 4 / a + 4 / a = 8 / a := by ring
      have h6 : 400 * (1 / a ^ 2 + 1 / Pstar a) ≤ 400 * (1 / (100 * a) + 1 / (100 * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
      linarith
    have e : L + 1 / 2 = (L - (-1 / 2 + 1 / (2 * a))) + 1 / (2 * a) := by ring
    rw [e]
    calc |(L - (-1 / 2 + 1 / (2 * a))) + 1 / (2 * a)| ≤
        |L - (-1 / 2 + 1 / (2 * a))| + |1 / (2 * a)| := abs_add_le _ _
      _ ≤ 8 / a + 1 / (2 * a) := by
          rw [abs_of_pos (show (0 : ℝ) < 1 / (2 * a) by positivity)]; linarith
      _ ≤ 9 / a := by
          have : 8 / a + 1 / (2 * a) = (17 / 2) / a := by field_simp; ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ha0.le
  · rw [hΛ]; linarith
  · rw [hΛ]; linarith
  · rw [hgdef]
    exact hg1
  · intro z hz
    -- `b_z = ξ_z √(a/ν)` with `ξ_z = 1 + O(a⁻²)`
    have hP2 : 2 ≤ Pstar a := by
      have : (2 : ℝ) ≤ a ^ 2 := by
        calc (2 : ℝ) ≤ 100 * 100 := by norm_num
          _ ≤ a * a := mul_le_mul ha100 ha100 (by norm_num) ha0.le
          _ = a ^ 2 := (sq a).symm
      linarith
    obtain ⟨hξ1, hξ2⟩ := xi_bounds hP2 hz
    have hζP : |(z - c₀) / Pstar a| ≤ 1 / a ^ 2 := by
      rw [abs_div, abs_of_pos hP0]
      calc |z - c₀| / Pstar a ≤ 1 / Pstar a := div_le_div_of_nonneg_right hz hP0.le
        _ ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) hPa
    have hζ' := abs_le.mp hζP
    have ha2 : 1 / a ^ 2 ≤ 1 / 100 := by
      apply one_div_le_one_div_of_le (by norm_num)
      calc (100 : ℝ) ≤ 1 * a := by linarith
        _ ≤ a * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
        _ = a ^ 2 := (sq a).symm
    set ξ := 1 + (z - c₀) / Pstar a with hξ
    have hbz : bM ν c₀ a z = ξ * √(a / ν) := rfl
    have hbzb₁ : b₁ ≤ ξ * √(a / ν) := by
      have h2b : 2 * b₁ ≤ √(a / ν) := by
        have : (2 * b₁) ^ 2 ≤ √(a / ν) ^ 2 := by
          have e : (2 * b₁) ^ 2 = 4 * b₁ ^ 2 := by ring
          linarith
        exact (abs_le_of_sq_le_sq' this hb0.le).2
      calc b₁ ≤ (1 / 2) * √(a / ν) := by linarith
        _ ≤ ξ * √(a / ν) := mul_le_mul_of_nonneg_right hξ1 hb0.le
    obtain ⟨hσx, -, -, -, -⟩ := hb₁ _ hbzb₁
    have hσ2 := sigma_le_alg (le_trans hb₁9 hbzb₁) (exp_pos _) hσx
    -- `b_z² ≥ a - 1` and `b_z ≤ 3√a`
    have hbz2 : a - 1 ≤ (ξ * √(a / ν)) ^ 2 := by
      rw [mul_pow, hb2]
      have h1 : a ≤ a / ν := by
        rw [le_div_iff₀ hν0]
        have := mul_le_mul_of_nonneg_left hν.2 ha0.le
        linarith
      have h2 : 1 - 2 / a ^ 2 ≤ ξ ^ 2 := by
        have e : ξ ^ 2 = 1 + 2 * ((z - c₀) / Pstar a) + ((z - c₀) / Pstar a) ^ 2 := by
          rw [hξ]; ring
        have := sq_nonneg ((z - c₀) / Pstar a)
        have e2 : 2 / a ^ 2 = 2 * (1 / a ^ 2) := by ring
        linarith [hζ'.1]
      have h3 : (1 - 2 / a ^ 2) * a ≤ ξ ^ 2 * (a / ν) := by
        apply mul_le_mul h2 h1 ha0.le (sq_nonneg _)
      have h4 : (1 - 2 / a ^ 2) * a = a - 2 / a := by field_simp
      have h5 : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    have hsa : √(a / ν) ≤ 2 * √a := by
      rw [show 2 * √a = √(4 * a) by
        rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ hν0]
      have := mul_le_mul_of_nonneg_left hν.1 ha0.le
      linarith
    have hbz3 : ξ * √(a / ν) ≤ 3 * √a := by
      have : ξ * √(a / ν) ≤ (3 / 2) * (2 * √a) :=
        mul_le_mul hξ2 hsa hb0.le (by norm_num)
      linarith
    have hE : exp (-(ξ * √(a / ν)) ^ 2 / 2) ≤ 2 * exp (-a / 2) := by
      have h1 : exp (-(ξ * √(a / ν)) ^ 2 / 2) ≤ exp (-(a - 1) / 2) :=
        exp_le_exp.mpr (by linarith)
      have h2 : exp (-(a - 1) / 2) = exp (1 / 2) * exp (-a / 2) := by
        rw [← exp_add]; ring_nf
      have h3 := exp_half_lt_two
      have h4 := exp_pos (-a / 2)
      have := mul_le_mul_of_nonneg_right h3.le h4.le
      linarith
    have hμ : muK K ν c₀ a z = a * sigmaOf K (ξ * √(a / ν)) := rfl
    rw [hμ]
    have hσpos : 0 < sigmaOf K (ξ * √(a / ν)) :=
      (hF.sigmaOf_spec (by linarith : (1 : ℝ) ≤ ξ * √(a / ν))).1.1
    refine ⟨mul_pos ha0 hσpos, ?_⟩
    have hσle : sigmaOf K (ξ * √(a / ν)) ≤ 12 * √a * exp (-a / 2) := by
      calc sigmaOf K (ξ * √(a / ν)) ≤ 2 * (ξ * √(a / ν)) * exp (-(ξ * √(a / ν)) ^ 2 / 2) := hσ2
        _ ≤ 2 * (3 * √a) * (2 * exp (-a / 2)) := by
            apply mul_le_mul (by linarith) hE (exp_pos _).le (by positivity)
        _ = 12 * √a * exp (-a / 2) := by ring
    calc a * sigmaOf K (ξ * √(a / ν)) ≤ a * (12 * √a * exp (-a / 2)) :=
          mul_le_mul_of_nonneg_left hσle ha0.le
      _ = 12 * a * √a * exp (-a / 2) := by ring

end ColdFamily

lemma log_le_half {x : ℝ} (hx : 0 < x) : log x ≤ x / 2 := by
  have h := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x / 2)
  have h2 : x ≤ exp (x / 2) := by nlinarith [sq_nonneg (x - 2)]
  calc log x ≤ log (exp (x / 2)) := log_le_log hx h2
    _ = x / 2 := log_exp _

/-- Continuity of a solution map `G` of `f (G β) = h β`, when `f` is strictly decreasing on
`[A, ∞)` and `G β > A`. -/
lemma continuousAt_of_strictAntiOn_eq {f G h : ℝ → ℝ} {A β : ℝ} (hf : StrictAntiOn f (Ici A))
    (hh : ContinuousAt h β) (hG : ∀ᶠ β' in 𝓝 β, A ≤ G β' ∧ f (G β') = h β') (hAG : A < G β) :
    ContinuousAt G β := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set a := G β with ha
  set ε' := min ε ((a - A) / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ (a - A) / 2 := min_le_right _ _
  have hfa : f a = h β := (hG.self_of_nhds).2
  have hlo : a - ε' ∈ Ici A := by simp only [mem_Ici]; linarith
  have hhi : a + ε' ∈ Ici A := by simp only [mem_Ici]; linarith
  have haI : a ∈ Ici A := hAG.le
  have h1 : f a < f (a - ε') := hf hlo haI (by linarith)
  have h2 : f (a + ε') < f a := hf haI hhi (by linarith)
  have hU : ∀ᶠ β' in 𝓝 β, h β' ∈ Ioo (f (a + ε')) (f (a - ε')) :=
    hh.eventually (Ioo_mem_nhds (by rw [← hfa]; exact h2) (by rw [← hfa]; exact h1))
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp (hU.and hG)
  refine ⟨δ, hδ, fun {β'} hβ' => ?_⟩
  obtain ⟨⟨hu1, hu2⟩, hA', hf'⟩ := hδU hβ'
  rw [Real.dist_eq]
  refine lt_of_lt_of_le ?_ hε'1
  rw [abs_lt]
  constructor
  · by_contra hc
    push Not at hc
    have : f (a - ε') ≤ f (G β') := hf.antitoneOn (show G β' ∈ Ici A from hA') hlo (by linarith)
    rw [hf'] at this; linarith
  · by_contra hc
    push Not at hc
    have : f (G β') ≤ f (a + ε') := hf.antitoneOn hhi (show G β' ∈ Ici A from hA') (by linarith)
    rw [hf'] at this; linarith

lemma log_256_lt_six : log 4 + 2 * log 8 < 6 := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  rw [h4, h8]
  have := log_two_lt_d9
  linarith

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Corollary `coldv3:matching`, the root `a_c(β)`.** There are `A` and `β₀` such that for every
`ν ∈ [1/2, 1]`, `c₀` and `β > β₀`: the equation `Λ(a, c₀) = 0` has exactly one solution
`a = a_c(β) ≥ A`; `a_c = 2 log β + O(log log β)`; `P_*(a_c) = β a_c (1 + O(a_c⁻¹))`;
`β a_c' = 2 + O(a_c⁻¹)`; and on `|a - a_c| ≤ 1`, `|z - c₀| ≤ 1`:
`μ_K ≤ C a/β` and `μ_K/(ν P_*²) ≤ C/(β³ a)`. All constants are explicit. -/
theorem matching_root (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A β₀ : ℝ, 100 ≤ A ∧ 1 < β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β : ℝ, β₀ < β →
      (∃! a, A ≤ a ∧ LambdaM K K' β ν c₀ a c₀ = 0) ∧
      A + 1 ≤ acRoot K K' ν c₀ A β ∧ LambdaM K K' β ν c₀ (acRoot K K' ν c₀ A β) c₀ = 0 ∧
      |acRoot K K' ν c₀ A β - 2 * log β| ≤ log (log β) + 6 ∧
      |Pstar (acRoot K K' ν c₀ A β) - β * acRoot K K' ν c₀ A β| ≤ 2 * β ∧
      (∃ D, HasDerivAt (acRoot K K' ν c₀ A) D β ∧ |β * D - 2| ≤ 72 / acRoot K K' ν c₀ A β) ∧
      ∀ a z, |a - acRoot K K' ν c₀ A β| ≤ 1 → |z - c₀| ≤ 1 →
        muK K ν c₀ a z ≤ 410 * a / β ∧
          muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ 400000 / (β ^ 3 * a) := by
  obtain ⟨A, hA100, hRF⟩ := hF.root_facts hY
  refine ⟨A, exp (A + 5), hA100, one_lt_exp_iff.mpr (by linarith), fun ν hν c₀ => ?_⟩
  set Φ := fun a => LambdaM K K' 1 ν c₀ a c₀ with hΦ
  have hΛ : ∀ β a, LambdaM K K' β ν c₀ a c₀ = log β + Φ a := fun β a => LambdaM_eq K K' β ν c₀ a c₀
  -- derivative of `Φ`
  have hd : ∀ a, A ≤ a → ∃ L, HasDerivAt Φ L a ∧ |L + 1 / 2| ≤ 9 / a := fun a ha =>
    (hRF ν hν c₀ a ha).1
  have hneg : ∀ a L, A ≤ a → |L + 1 / 2| ≤ 9 / a → L ≤ -1 / 4 := by
    intro a L ha hL
    have h9 : 9 / a ≤ 9 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (le_trans hA100 ha)
    linarith [(abs_le.mp hL).2]
  have hcont : ContinuousOn Φ (Ici A) := fun a ha => by
    obtain ⟨L, hL, -⟩ := hd a ha
    exact hL.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn Φ (Ici A) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici A) hcont fun a ha => ?_
    rw [interior_Ici] at ha
    obtain ⟨L, hL, hLb⟩ := hd a (le_of_lt ha)
    rw [hL.deriv]
    linarith [hneg a L (le_of_lt ha) hLb]
  -- the root, for every `β' > β₀`
  have hroot : ∀ β', exp (A + 5) < β' →
      (∃! a, A ≤ a ∧ LambdaM K K' β' ν c₀ a c₀ = 0) ∧
      A + 1 ≤ acRoot K K' ν c₀ A β' ∧ Φ (acRoot K K' ν c₀ A β') = -log β' := by
    intro β' hβ'
    have hβ'0 : 0 < β' := lt_trans (exp_pos _) hβ'
    have hlogβ : A + 5 < log β' := by
      rw [← log_exp (A + 5)]; exact log_lt_log (exp_pos _) hβ'
    have hlog8 : log 8 < 3 := by
      have : log 8 = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
      rw [this]; linarith [log_two_lt_d9]
    -- sign at `A`
    obtain ⟨-, hΦA, -⟩ := hRF ν hν c₀ A le_rfl
    have hlogA : 0 ≤ log A := log_nonneg (by linarith)
    have hposA : 0 < log β' + Φ A := by
      have : -A / 2 + log A / 2 - log 8 ≤ Φ A := hΦA
      linarith
    -- sign at `X`
    set X := A + 4 * log β' + 1 with hX
    have hAX : A ≤ X := by linarith
    obtain ⟨-, -, hΦX, -⟩ := hRF ν hν c₀ X hAX
    have hnegX : log β' + Φ X < 0 := by
      have h1 : log X ≤ X / 2 := log_le_half (by linarith)
      have : Φ X ≤ -X / 2 + log X / 2 := hΦX
      linarith
    -- existence by the intermediate value theorem
    have hcontX : ContinuousOn (fun a => log β' + Φ a) (Icc A X) :=
      (continuousOn_const.add hcont).mono Icc_subset_Ici_self
    obtain ⟨a₀, ha₀, hΦa₀⟩ := intermediate_value_Icc' hAX hcontX
      (show (0 : ℝ) ∈ Icc (log β' + Φ X) (log β' + Φ A) from ⟨hnegX.le, hposA.le⟩)
    simp only at hΦa₀
    have huniq : ∀ a, A ≤ a ∧ LambdaM K K' β' ν c₀ a c₀ = 0 → a = a₀ := by
      rintro a ⟨ha, hΛa⟩
      rw [hΛ] at hΛa
      exact hanti.injOn ha ha₀.1 (by linarith)
    have hS : {a | A ≤ a ∧ LambdaM K K' β' ν c₀ a c₀ = 0} = {a₀} := by
      ext a
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      constructor
      · exact huniq a
      · rintro rfl; exact ⟨ha₀.1, by rw [hΛ]; exact hΦa₀⟩
    have hac : acRoot K K' ν c₀ A β' = a₀ := by
      rw [acRoot, hS, csInf_singleton]
    -- `a₀ ≥ A + 1` from the bounds on `Φ`
    obtain ⟨-, hΦ1, hΦ2, -⟩ := hRF ν hν c₀ a₀ ha₀.1
    have hlog0 : 0 ≤ log a₀ := log_nonneg (by linarith [ha₀.1])
    refine ⟨⟨a₀, ⟨ha₀.1, by rw [hΛ]; exact hΦa₀⟩, huniq⟩, ?_, ?_⟩
    · rw [hac]
      have : -a₀ / 2 + log a₀ / 2 - log 8 ≤ Φ a₀ := hΦ1
      linarith
    · rw [hac]; linarith
  intro β hβ
  obtain ⟨hex, hac1, hacΦ⟩ := hroot β hβ
  have hβ0 : 0 < β := lt_trans (exp_pos _) hβ
  have hlogβ : A + 5 < log β := by
    rw [← log_exp (A + 5)]; exact log_lt_log (exp_pos _) hβ
  set a₀ := acRoot K K' ν c₀ A β with ha₀def
  have ha₀A : A ≤ a₀ := by linarith
  have ha₀0 : 0 < a₀ := by linarith
  obtain ⟨⟨L, hL, hLb⟩, hΦ1, hΦ2, hg1, hμ⟩ := hRF ν hν c₀ a₀ ha₀A
  have hlog0 : 0 ≤ log a₀ := log_nonneg (by linarith)
  have hΛ0 : LambdaM K K' β ν c₀ a₀ c₀ = 0 := by rw [hΛ]; linarith
  -- `a₀ ≤ 4 log β`
  have ha₀4 : a₀ ≤ 4 * log β := by
    have h1 : log a₀ ≤ a₀ / 2 := log_le_half ha₀0
    have : Φ a₀ ≤ -a₀ / 2 + log a₀ / 2 := hΦ2
    linarith
  have hlogβ0 : 0 < log β := by linarith
  -- `P_*(a₀) = β a₀ g`
  have hxi : xiM c₀ a₀ c₀ = 1 := by simp [xiM]
  set g := gK K K' (bM ν c₀ a₀ c₀) with hgdef
  have hgpos : 0 < g := by
    have := abs_le.mp hg1
    have : 2 / a₀ ≤ 1 / 2 := by rw [div_le_iff₀ ha₀0]; linarith
    linarith
  have hP0 : 0 < Pstar a₀ := Pstar_pos ha₀0
  have hPeq : Pstar a₀ = β * a₀ * g := by
    have h := hΛ0
    simp only [LambdaM, hxi, log_one, add_zero] at h
    have h2 : log (Pstar a₀) = log (β * a₀ * g) := by
      rw [log_mul (by positivity) hgpos.ne', log_mul hβ0.ne' ha₀0.ne']
      linarith
    exact log_injOn_pos (Set.mem_Ioi.mpr hP0) (Set.mem_Ioi.mpr (by positivity)) h2
  have hPa₀ : |Pstar a₀ - β * a₀| ≤ 2 * β := by
    rw [hPeq, show β * a₀ * g - β * a₀ = β * a₀ * (g - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc β * a₀ * |g - 1| ≤ β * a₀ * (2 / a₀) := mul_le_mul_of_nonneg_left hg1 (by positivity)
      _ = 2 * β := by field_simp
  refine ⟨hex, hac1, hΛ0, ?_, hPa₀, ?_, ?_⟩
  · -- `|a₀ - 2 log β| ≤ log log β + 6`
    have hlogA4 : log a₀ ≤ log 4 + log (log β) := by
      rw [← log_mul (by norm_num) hlogβ0.ne']
      exact log_le_log ha₀0 ha₀4
    have h6 := log_256_lt_six
    have hl8 : 0 ≤ log 8 := log_nonneg (by norm_num)
    have hll : 0 ≤ log (log β) := log_nonneg (by linarith)
    have : Φ a₀ = -log β := hacΦ
    have : -a₀ / 2 + log a₀ / 2 - log 8 ≤ Φ a₀ := hΦ1
    have : Φ a₀ ≤ -a₀ / 2 + log a₀ / 2 := hΦ2
    rw [abs_le]; constructor <;> linarith
  · -- the derivative of `a_c`
    have hL4 : L ≤ -1 / 4 := hneg a₀ L ha₀A hLb
    have hLne : L ≠ 0 := by linarith
    -- continuity of `a_c` at `β`
    have hev : ∀ᶠ β' in 𝓝 β, A ≤ acRoot K K' ν c₀ A β' ∧
        Φ (acRoot K K' ν c₀ A β') = (fun β => -log β) β' := by
      filter_upwards [lt_mem_nhds hβ] with β' hβ'
      obtain ⟨-, h1, h2⟩ := hroot β' hβ'
      exact ⟨by linarith, h2⟩
    have hcontac : ContinuousAt (acRoot K K' ν c₀ A) β :=
      continuousAt_of_strictAntiOn_eq hanti (continuousAt_log hβ0.ne').neg hev (by linarith)
    -- `g(y) = a_c(e^{-y})` is a local inverse of `Φ`
    set G := fun y => acRoot K K' ν c₀ A (exp (-y)) with hG
    have hy₀ : exp (-(-log β)) = β := by rw [neg_neg, exp_log hβ0]
    have hGcont : ContinuousAt G (-log β) := by
      have h1 : ContinuousAt (fun y : ℝ => exp (-y)) (-log β) := by fun_prop
      have h2 : ContinuousAt (acRoot K K' ν c₀ A) (exp (-(-log β))) := by rw [hy₀]; exact hcontac
      have h3 := ContinuousAt.comp (f := fun y : ℝ => exp (-y)) (x := -log β) h2 h1
      exact h3
    have hGy₀ : G (-log β) = a₀ := by
      show acRoot K K' ν c₀ A (exp (-(-log β))) = a₀
      rw [hy₀]
    have hfG : HasDerivAt Φ L (G (-log β)) := by rw [hGy₀]; exact hL
    have hev2 : ∀ᶠ y in 𝓝 (-log β), Φ (G y) = y := by
      have h1 : ContinuousAt (fun y : ℝ => exp (-y)) (-log β) := by fun_prop
      have h2 : ∀ᶠ y in 𝓝 (-log β), exp (A + 5) < exp (-y) :=
        h1.eventually (lt_mem_nhds (by beta_reduce; rw [hy₀]; exact hβ))
      filter_upwards [h2] with y hy
      obtain ⟨-, -, h3⟩ := hroot _ hy
      simp only [hG]
      rw [h3, log_exp, neg_neg]
    have hGd : HasDerivAt G L⁻¹ (-log β) := HasDerivAt.of_local_left_inverse hGcont hfG hLne hev2
    have hlogd : HasDerivAt (fun β => -log β) (-β⁻¹) β := (hasDerivAt_log hβ0.ne').neg
    have hcomp : HasDerivAt (G ∘ fun β => -log β) (L⁻¹ * -β⁻¹) β := hGd.comp β hlogd
    have heq : (G ∘ fun β => -log β) =ᶠ[𝓝 β] acRoot K K' ν c₀ A := by
      filter_upwards [lt_mem_nhds hβ0] with β' hβ'
      simp only [Function.comp_apply, hG, neg_neg, exp_log hβ']
    refine ⟨L⁻¹ * -β⁻¹, hcomp.congr_of_eventuallyEq heq.symm, ?_⟩
    have e : β * (L⁻¹ * -β⁻¹) - 2 = -2 * (L + 1 / 2) / L := by field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_neg (by linarith : L < 0)]
    rw [div_le_div_iff₀ (by linarith) ha₀0]
    have h1 : |L + 1 / 2| * a₀ ≤ 9 := by
      have := mul_le_mul_of_nonneg_right hLb ha₀0.le
      rwa [div_mul_cancel₀ _ ha₀0.ne'] at this
    have h2 : (72 : ℝ) * (1 / 4) ≤ 72 * -L := by linarith
    norm_num at h1 ⊢
    nlinarith [abs_nonneg (L + 1 / 2)]
  · -- the box bounds
    intro a z ha hz
    have ha' := abs_le.mp ha
    have haA : A ≤ a := by linarith
    have ha0 : 0 < a := by linarith
    obtain ⟨hμpos, hμa⟩ := (hRF ν hν c₀ a haA).2.2.2.2 z hz
    obtain ⟨-, hPb⟩ := Pstar_bounds (by linarith : (1 : ℝ) ≤ a₀)
    have hPlow : β * a₀ / 2 ≤ Pstar a₀ := by
      have h1 := (abs_le.mp hPa₀).1
      have h2 : β * 2 ≤ β * a₀ / 2 := by nlinarith
      linarith
    have hs₀ : 0 < √a₀ := sqrt_pos.mpr ha₀0
    have hs₀2 : √a₀ ^ 2 = a₀ := sq_sqrt ha₀0.le
    have hs : 0 < √a := sqrt_pos.mpr ha0
    have hs2 : √a ^ 2 = a := sq_sqrt ha0.le
    -- `β √a₀ ≤ 8 e^{a₀/2} ≤ 16 e^{a/2}`
    have hea₀ : β * √a₀ ≤ 8 * exp (a₀ / 2) := by
      have h1 : β * a₀ / 2 ≤ 4 * √a₀ * exp (a₀ / 2) := le_trans hPlow hPb
      have h2 : β * a₀ = β * √a₀ * √a₀ := by rw [mul_assoc, ← sq, hs₀2]
      rw [h2] at h1
      have h3 : β * √a₀ * √a₀ ≤ 8 * exp (a₀ / 2) * √a₀ := by linarith
      exact le_of_mul_le_mul_right h3 hs₀
    have hea : exp (a₀ / 2) ≤ 2 * exp (a / 2) := by
      have h1 : exp (a₀ / 2) ≤ exp (1 / 2) * exp (a / 2) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have h2 := exp_half_lt_two
      have h3 := mul_le_mul_of_nonneg_right h2.le (exp_pos (a / 2)).le
      linarith
    have h16 : β * √a₀ ≤ 16 * exp (a / 2) := by linarith
    -- `√a ≤ 3/2 √a₀` and `√a₀ ≤ 3/2 √a`
    have hsa : √a ≤ 3 / 2 * √a₀ := by
      have h1 : √a ^ 2 ≤ (3 / 2 * √a₀) ^ 2 := by rw [mul_pow, hs2, hs₀2]; linarith
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have hsa₀ : √a₀ ≤ 3 / 2 * √a := by
      have h1 : √a₀ ^ 2 ≤ (3 / 2 * √a) ^ 2 := by rw [mul_pow, hs2, hs₀2]; linarith
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    -- `μ_K ≤ 288 a/β`
    have hE : β * √a₀ * exp (-a / 2) ≤ 16 := by
      have h2 : exp (a / 2) * exp (-a / 2) = 1 := by rw [← exp_add]; ring_nf; simp
      calc β * √a₀ * exp (-a / 2) ≤ 16 * exp (a / 2) * exp (-a / 2) :=
            mul_le_mul_of_nonneg_right h16 (exp_pos _).le
        _ = 16 := by rw [mul_assoc, h2, mul_one]
    have hE2 : √a * exp (-a / 2) ≤ 24 / β := by
      rw [le_div_iff₀ hβ0]
      calc √a * exp (-a / 2) * β ≤ 3 / 2 * √a₀ * exp (-a / 2) * β := by
            apply mul_le_mul_of_nonneg_right _ hβ0.le
            exact mul_le_mul_of_nonneg_right hsa (exp_pos _).le
        _ = 3 / 2 * (β * √a₀ * exp (-a / 2)) := by ring
        _ ≤ 3 / 2 * 16 := mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = 24 := by norm_num
    have hμ1 : muK K ν c₀ a z ≤ 288 * a / β := by
      calc muK K ν c₀ a z ≤ 12 * a * √a * exp (-a / 2) := hμa
        _ = 12 * a * (√a * exp (-a / 2)) := by ring
        _ ≤ 12 * a * (24 / β) := mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = 288 * a / β := by ring
    have hab : 0 ≤ a / β := by positivity
    refine ⟨by rw [mul_div_assoc] at hμ1 ⊢; linarith, ?_⟩
    -- `P_*(a) ≥ β a/24`
    have hPa : β * a / 24 ≤ Pstar a := by
      have h1 := (Pstar_bounds (by linarith : (1 : ℝ) ≤ a)).1
      calc β * a / 24 = β * √a * √a / 24 := by rw [mul_assoc, ← sq, hs2]
        _ ≤ β * (3 / 2 * √a₀) * √a / 24 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            apply mul_le_mul_of_nonneg_right _ hs.le
            exact mul_le_mul_of_nonneg_left hsa hβ0.le
        _ = (β * √a₀) * √a / 16 := by ring
        _ ≤ (16 * exp (a / 2)) * √a / 16 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right h16 hs.le
        _ = √a * exp (a / 2) := by ring
        _ ≤ Pstar a := h1
    have hden : 1 / 2 * (β * a / 24) ^ 2 ≤ ν * Pstar a ^ 2 :=
      mul_le_mul hν.1 (pow_le_pow_left₀ (by positivity) hPa 2) (by positivity)
        (by linarith [hν.1])
    calc muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ muK K ν c₀ a z / (1 / 2 * (β * a / 24) ^ 2) :=
          div_le_div_of_nonneg_left hμpos.le (by positivity) hden
      _ ≤ 288 * a / β / (1 / 2 * (β * a / 24) ^ 2) :=
          div_le_div_of_nonneg_right hμ1 (by positivity)
      _ = 331776 / (β ^ 3 * a) := by field_simp; ring
      _ ≤ 400000 / (β ^ 3 * a) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
end ColdFamily

end ThermoBlowup
