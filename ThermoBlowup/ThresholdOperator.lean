/-
# The scalar threshold operator (Lemma `thresholdv4:lemma`)

> Put `q = e^{-ϑ}/2`, `V = qϑ`, and
> `u₋(x) = ϑ(x) ∫_{-∞}^x ϑ(t)^{-2} dt`, `R₀(x,y) = u₋(min(x,y)) ϑ(max(x,y))`.
> Both `u₋` and `ϑ` solve `-u'' + qu = 0`, and `u₋'ϑ - u₋ϑ' = 1`. ...
>
> **Lemma `thresholdv4:lemma`.** On `L²(ℝ)` define `S₀` by the kernel
> `S₀(x,y) = √V(x) R₀(x,y) √V(y)`. It is compact and self-adjoint, its norm is one, and one is a
> simple eigenvalue with normalized eigenvector `e = √3 √V |ϑ'|`. There is no other eigenvalue
> of modulus one. ... For `u = √V` and `v = ϑ√V`, one has `⟨e,u⟩ = √3/2`, `⟨v,e⟩ = √3`.

This file proves the lemma for the real operator, except for the two operator-theoretic
consequences (compactness from the Hilbert–Schmidt property, and the bounded inverse of
`I - S₀` on `e^⊥`), which need integral operators on `L²` and the spectral theory of compact
operators.

| Paper | Lean |
|---|---|
| `∫ V\|ϑ'\| = 1/2`, `∫ Vϑ\|ϑ'\| = 1`, `∫ V(ϑ')² = 1/3` (absolutely convergent) | `integral_V_absD`, `integral_V_theta_absD`, `integral_V_absD_sq` |
| `‖e‖ = 1`, `⟨e,u⟩ = √3/2`, `⟨v,e⟩ = √3` | `eVec_normalized`, `inner_eVec_uVec`, `inner_vVec_eVec` |
| `(-∂² + q)\|ϑ'\| = V\|ϑ'\|` | `threshold_eigen_ode` |
| `u₋`, `ϑ` solve `-u'' + qu = 0`; `u₋'ϑ - u₋ϑ' = 1`; `u₋ → 1` at `-∞`; `u₋ = O(e^{x/√2})` | `uMinus_solves`, `theta_solves`, `uMinus_wronskian`, `tendsto_uMinus_atBot`, `uMinus_le_exp` |
| `0 < R₀(x,y) ≤ C(1+\|x\|)(1+\|y\|)` (with `C = 3`) | `R0_le` (and the sharper `R0_le_rho`) |
| the kernel of `S₀` is symmetric, positive and square integrable on `ℝ²` | `S0_symm`, `S0_pos`, `S0_hilbertSchmidt` |
| Green formula `R₀(V\|ϑ'\|) = \|ϑ'\|`, hence `S₀e = e` | `green_absD`, `S0_eVec` |
| `\|⟨g, S₀g⟩\| ≤ ‖g‖²` (Schur test with the positive eigenvector) | `S0_quadratic_le` (abstract: `schur_quadratic_le`, `schur_quadratic_abs_le`) |
| `‖S₀‖ = 1` | `S0_norm_le`, `S0_norm_eVec`, `S0_quadratic_eVec` (abstract: `schur_operator_le`) |
| `S₀ ≥ 0` (energy identity with vanishing boundary terms) | `S0_nonneg`, `S0_nonneg_prod` (continuous `h` with compact support) |
| `1` is simple, no other eigenvalue of modulus one | `S0_eigen_simple` (real `g ∈ L²`, `λ = ±1`; abstract: `schur_eigen_simple`) |

Remarks on the proofs.
* The three integrals are computed by the substitution `s = ϑ(x)`, written as the fundamental
  theorem of calculus for `-|ϑ'|²/2`, `-B(ϑ)` and `-|ϑ'|³/3`, where `B(s) = ½∫_0^s t²e^{-t}`.
* `J = ∫_{-∞}^x ϑ^{-2}` converges since `ϑ^{-2} ≤ |ϑ'(x)|^{-1} (1/ϑ)'` on `(-∞, x]`. The same
  comparison gives `1/ϑ ≤ J ≤ 1/(|ϑ'|ϑ)`, i.e. `1 ≤ u₋ ≤ 1/|ϑ'|`.
* Instead of the uniqueness argument of the paper, the Green formula is proved by computing both
  one-sided integrals in closed form: `∫_x^∞ ϑ V|ϑ'| = B(ϑ(x))` and
  `∫_{-∞}^x u₋ V|ϑ'| = |ϑ'|/ϑ - J B(ϑ)` (the derivative identity reduces to `F = |ϑ'|²`).
* Positivity: for `h` supported in `(-L, L)` and `f = √V h`, the function `w = R₀f` satisfies
  `-w'' + qw = f`, and `∫ fw = ∫_{-L}^{L} (w'² + qw²) - w'(L)w(L) + w'(-L)w(-L)`, where
  `w'(L)w(L) = -|ϑ'|ϑA² ≤ 0` and `w'(-L)w(-L) = u₋'u₋B² ≥ 0`.
* Simplicity: equality in the Schur test gives `|g(x)|e(y) = |g(y)|e(x)` and
  `|g(x)||g(y)| = λ g(x)g(y)` for almost every `(x,y)`, by strict positivity of the kernel. The
  first makes `|g|/e` constant; the second forces a constant sign and rules out `λ = -1`.
  (The paper rules out `-1` by positivity; the sign argument avoids the density step.)
-/
import ThermoBlowup.InnerFundamental

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The functions `V = qϑ` and `|ϑ'|` -/

/-- `V = qϑ = ϑ e^{-ϑ}/2`. -/
noncomputable def thV (x : ℝ) : ℝ := innerQ x * innerTheta x

/-- `|ϑ'| = √F(ϑ)`. -/
noncomputable def absD (x : ℝ) : ℝ := √(innerF (innerTheta x))

lemma thV_eq (x : ℝ) : thV x = innerTheta x * exp (-innerTheta x) / 2 := by
  unfold thV innerQ; ring

lemma thV_pos (x : ℝ) : 0 < thV x := by
  rw [thV_eq]; have := innerTheta_pos x; positivity

lemma absD_pos (x : ℝ) : 0 < absD x := sqrt_pos.mpr (innerF_innerTheta_pos x)

lemma absD_le_one (x : ℝ) : absD x ≤ 1 := by
  have := neg_one_le_dtheta x; unfold absD; linarith

lemma absD_sq (x : ℝ) : absD x ^ 2 = innerF (innerTheta x) :=
  sq_sqrt (innerF_innerTheta_pos x).le

lemma continuous_absD : Continuous absD :=
  (continuous_innerF.comp continuous_innerTheta).sqrt

lemma continuous_thV : Continuous thV := by
  have := continuous_innerTheta
  unfold thV innerQ; fun_prop

/-- `ϑ' = -|ϑ'|`. -/
lemma hasDerivAt_theta_absD (x : ℝ) : HasDerivAt innerTheta (-absD x) x :=
  hasDerivAt_innerTheta x

/-- `|ϑ'|' = -ϑ'' = -V`. -/
lemma hasDerivAt_absD (x : ℝ) : HasDerivAt absD (-thV x) x := by
  have h := (hasDerivAt_innerTheta_deriv x).neg
  rw [thV_eq]
  convert h using 1
  funext y; simp [absD]

/-- `V' = -q(1-ϑ)|ϑ'|`. -/
lemma hasDerivAt_thV (x : ℝ) :
    HasDerivAt thV (-(innerQ x * (1 - innerTheta x) * absD x)) x := by
  have h := hasDerivAt_fundY1' x
  have e : fundY1' = thV := by funext y; rw [thV_eq]; rfl
  rw [e] at h
  convert h using 1
  unfold fundY1 absD; ring

/-- **The threshold equation `(-∂² + q)|ϑ'| = V|ϑ'|`**: `|ϑ'|' = -V`,
`(-V)' = q|ϑ'| - V|ϑ'|`, and therefore `-|ϑ'|'' + q|ϑ'| = V|ϑ'|`. -/
theorem threshold_eigen_ode (x : ℝ) :
    HasDerivAt absD (-thV x) x ∧
      HasDerivAt (fun y => -thV y) (innerQ x * absD x - thV x * absD x) x ∧
      -(innerQ x * absD x - thV x * absD x) + innerQ x * absD x = thV x * absD x := by
  refine ⟨hasDerivAt_absD x, ?_, by ring⟩
  convert (hasDerivAt_thV x).neg using 1
  unfold thV; ring

/-- `ϑ` itself solves `-u'' + qu = 0`: `ϑ' = -|ϑ'|` and `(-|ϑ'|)' = qϑ`. -/
theorem theta_solves (x : ℝ) :
    HasDerivAt innerTheta (-absD x) x ∧ HasDerivAt (fun y => -absD y) (innerQ x * innerTheta x) x :=
  ⟨hasDerivAt_theta_absD x, (hasDerivAt_absD x).neg.congr_deriv (by unfold thV; ring)⟩

lemma tendsto_absD_atBot : Tendsto absD atBot (𝓝 1) := by
  have h := tendsto_dtheta_atBot.neg
  rw [neg_neg] at h
  refine h.congr (fun x => ?_); simp [absD]

lemma tendsto_absD_atTop : Tendsto absD atTop (𝓝 0) := by
  have h := tendsto_dtheta_atTop.neg
  rw [neg_zero] at h
  refine h.congr (fun x => ?_); simp [absD]

lemma absD_antitone : Antitone absD :=
  antitone_of_hasDerivAt_nonpos hasDerivAt_absD (fun x => by
    have := thV_pos x; show -thV x ≤ 0; linarith)

lemma integrable_thV : Integrable thV := integral_innerQ_theta.1

/-! ### Integrals of nonnegative derivatives -/

/-- A continuous nonnegative derivative `φ = Φ'` on `(-∞, a]` with `Φ → m` at `-∞` is integrable
there. -/
lemma integrableOn_Iic_of_deriv_nonneg {Φ φ : ℝ → ℝ} {a m : ℝ}
    (hd : ∀ x ≤ a, HasDerivAt Φ (φ x) x) (hφc : ContinuousOn φ (Iic a))
    (hφ : ∀ x ≤ a, 0 ≤ φ x) (hbot : Tendsto Φ atBot (𝓝 m)) : IntegrableOn φ (Iic a) := by
  have hint : ∀ i j, i ≤ j → j ≤ a → IntervalIntegrable φ volume i j := fun i j hij hja =>
    (hφc.mono (fun x hx => by
      rw [uIcc_of_le hij] at hx; exact mem_Iic.mpr (hx.2.trans hja))).intervalIntegrable
  have hdiff : ∀ i j, i ≤ j → j ≤ a → Φ j - Φ i = ∫ x in i..j, φ x := by
    intro i j hij hja
    have hd' : ∀ x ∈ uIcc i j, HasDerivAt Φ (φ x) x := fun x hx =>
      hd x (by rw [uIcc_of_le hij] at hx; exact hx.2.trans hja)
    rw [integral_eq_sub_of_hasDerivAt hd' (hint i j hij hja)]
  have hge : ∀ i ≤ a, m ≤ Φ i := by
    intro i hi
    refine le_of_tendsto hbot ?_
    filter_upwards [eventually_le_atBot i] with j hj
    have h1 := hdiff j i hj hi
    have h0 : 0 ≤ ∫ x in j..i, φ x :=
      intervalIntegral.integral_nonneg hj (fun x hx => hφ x (hx.2.trans hi))
    linarith
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (Φ a - m) a (a := fun i => i)
    (l := atBot) (fun i => ?_) tendsto_id ?_
  · by_cases hia : i ≤ a
    · exact (hint i a hia le_rfl).1
    · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty
  · filter_upwards [eventually_le_atBot a] with i hi
    have e : ∫ x in i..a, ‖φ x‖ = ∫ x in i..a, φ x :=
      integral_congr (fun x hx => by
        rw [uIcc_of_le hi] at hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ x hx.2)])
    rw [e, ← hdiff i a hi le_rfl]
    linarith [hge i hi]

/-- A continuous nonnegative derivative `φ = Φ'` on `ℝ` with limits `m` at `-∞` and `n` at `+∞`
is integrable, with `∫ φ = n - m`. -/
lemma integral_of_deriv_nonneg {Φ φ : ℝ → ℝ} (hd : ∀ x, HasDerivAt Φ (φ x) x)
    (hφc : Continuous φ) (hφ : ∀ x, 0 ≤ φ x) {m n : ℝ}
    (hbot : Tendsto Φ atBot (𝓝 m)) (htop : Tendsto Φ atTop (𝓝 n)) :
    Integrable φ ∧ ∫ x, φ x = n - m := by
  have hI1 : IntegrableOn φ (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hφ x) htop
  have hI2 : IntegrableOn φ (Iic 0) :=
    integrableOn_Iic_of_deriv_nonneg (fun x _ => hd x) hφc.continuousOn (fun x _ => hφ x) hbot
  have hI : Integrable φ := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hI2.union hI1
  exact ⟨hI, integral_of_hasDerivAt_of_tendsto hd hI hbot htop⟩

/-! ### The three explicit integrals -/

/-- `B(s) = ½∫_0^s t² e^{-t} dt = 1 - (s²/2 + s + 1)e^{-s}`. -/
noncomputable def Bexp (s : ℝ) : ℝ := 1 - (s ^ 2 / 2 + s + 1) * exp (-s)

lemma hasDerivAt_Bexp (s : ℝ) : HasDerivAt Bexp (s ^ 2 * exp (-s) / 2) s := by
  have h1 := ((((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).div_const 2).fun_add
    (hasDerivAt_id' s)).add_const 1
  have h2 := (hasDerivAt_neg' s).exp
  have h := (h1.fun_mul h2).const_sub 1
  have e : Bexp = fun t => 1 - ((t * t / 2 + t) + 1) * exp (-t) := by
    funext t; unfold Bexp; ring
  rw [e]
  refine h.congr_deriv ?_
  ring

lemma continuous_Bexp : Continuous Bexp := by unfold Bexp; fun_prop

lemma Bexp_zero : Bexp 0 = 0 := by simp [Bexp]

lemma tendsto_Bexp_atTop : Tendsto Bexp atTop (𝓝 1) := by
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (((h2.div_const 2).add h1).add h0)
  rw [zero_div, add_zero, add_zero, sub_zero] at h
  refine h.congr (fun s => ?_)
  unfold Bexp; ring

lemma Bexp_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Bexp s := by
  have hm : MonotoneOn Bexp (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_Bexp.continuousOn
      (fun x _ => (hasDerivAt_Bexp x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
    rw [(hasDerivAt_Bexp x).deriv]; positivity
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  rwa [Bexp_zero] at this

lemma Bexp_le_one (s : ℝ) (hs : 0 ≤ s) : Bexp s ≤ 1 := by
  unfold Bexp; have := exp_pos (-s); have : 0 ≤ s ^ 2 / 2 + s + 1 := by positivity
  nlinarith

/-- **`∫_ℝ V|ϑ'| = 1/2`** (absolutely convergent). -/
theorem integral_V_absD :
    Integrable (fun x => thV x * absD x) ∧ ∫ x, thV x * absD x = 1 / 2 := by
  have hd : ∀ x, HasDerivAt (fun y => -(absD y * absD y) / 2) (thV x * absD x) x := by
    intro x
    refine ((((hasDerivAt_absD x).fun_mul (hasDerivAt_absD x)).fun_neg).div_const 2).congr_deriv ?_
    ring
  have hbot : Tendsto (fun y => -(absD y * absD y) / 2) atBot (𝓝 (-(1 * 1) / 2)) :=
    ((tendsto_absD_atBot.mul tendsto_absD_atBot).neg).div_const 2
  have htop : Tendsto (fun y => -(absD y * absD y) / 2) atTop (𝓝 (-(0 * 0) / 2)) :=
    ((tendsto_absD_atTop.mul tendsto_absD_atTop).neg).div_const 2
  obtain ⟨hI, hval⟩ := integral_of_deriv_nonneg hd (continuous_thV.mul continuous_absD)
    (fun x => (mul_pos (thV_pos x) (absD_pos x)).le) hbot htop
  refine ⟨hI, ?_⟩
  rw [hval]; norm_num

lemma hasDerivAt_neg_Bexp_theta (x : ℝ) :
    HasDerivAt (fun y => -Bexp (innerTheta y)) (thV x * innerTheta x * absD x) x := by
  refine ((hasDerivAt_Bexp (innerTheta x)).comp x (hasDerivAt_theta_absD x)).neg.congr_deriv ?_
  rw [thV_eq]; ring

/-- **`∫_ℝ V ϑ |ϑ'| = 1`** (absolutely convergent). -/
theorem integral_V_theta_absD :
    Integrable (fun x => thV x * innerTheta x * absD x) ∧
      ∫ x, thV x * innerTheta x * absD x = 1 := by
  have hbot : Tendsto (fun y => -Bexp (innerTheta y)) atBot (𝓝 (-1)) :=
    (tendsto_Bexp_atTop.comp tendsto_innerTheta_atBot).neg
  have htop : Tendsto (fun y => -Bexp (innerTheta y)) atTop (𝓝 (-0)) := by
    have h := (continuous_Bexp.tendsto 0).comp tendsto_innerTheta_nhds_zero
    rw [Bexp_zero] at h
    exact h.neg
  obtain ⟨hI, hval⟩ := integral_of_deriv_nonneg hasDerivAt_neg_Bexp_theta
    ((continuous_thV.mul continuous_innerTheta).mul continuous_absD)
    (fun x => (mul_pos (mul_pos (thV_pos x) (innerTheta_pos x)) (absD_pos x)).le) hbot htop
  refine ⟨hI, ?_⟩
  rw [hval]; norm_num

/-- **`∫_ℝ V(ϑ')² = 1/3`** (absolutely convergent). -/
theorem integral_V_absD_sq :
    Integrable (fun x => thV x * absD x ^ 2) ∧ ∫ x, thV x * absD x ^ 2 = 1 / 3 := by
  have hd : ∀ x, HasDerivAt (fun y => -(absD y * absD y * absD y) / 3) (thV x * absD x ^ 2) x := by
    intro x
    refine (((((hasDerivAt_absD x).fun_mul (hasDerivAt_absD x)).fun_mul
      (hasDerivAt_absD x)).fun_neg).div_const 3).congr_deriv ?_
    ring
  have hbot : Tendsto (fun y => -(absD y * absD y * absD y) / 3) atBot (𝓝 (-(1 * 1 * 1) / 3)) :=
    (((tendsto_absD_atBot.mul tendsto_absD_atBot).mul tendsto_absD_atBot).neg).div_const 3
  have htop : Tendsto (fun y => -(absD y * absD y * absD y) / 3) atTop (𝓝 (-(0 * 0 * 0) / 3)) :=
    (((tendsto_absD_atTop.mul tendsto_absD_atTop).mul tendsto_absD_atTop).neg).div_const 3
  obtain ⟨hI, hval⟩ := integral_of_deriv_nonneg hd
    (continuous_thV.mul (continuous_absD.pow 2))
    (fun x => (mul_pos (thV_pos x) (pow_pos (absD_pos x) 2)).le) hbot htop
  refine ⟨hI, ?_⟩
  rw [hval]; norm_num

/-! ### The vectors `e`, `u`, `v` -/

/-- The eigenvector `e = √3 √V |ϑ'|`. -/
noncomputable def eVec (x : ℝ) : ℝ := √3 * √(thV x) * absD x

/-- `u = √V`. -/
noncomputable def uVec (x : ℝ) : ℝ := √(thV x)

/-- `v = ϑ√V`. -/
noncomputable def vVec (x : ℝ) : ℝ := innerTheta x * √(thV x)

lemma sqrt_thV_mul_self (x : ℝ) : √(thV x) * √(thV x) = thV x := mul_self_sqrt (thV_pos x).le

lemma eVec_pos (x : ℝ) : 0 < eVec x := by
  unfold eVec
  have := sqrt_pos.mpr (thV_pos x); have := absD_pos x
  positivity

lemma continuous_eVec : Continuous eVec := by
  unfold eVec; exact (continuous_const.mul continuous_thV.sqrt).mul continuous_absD

/-- **`‖e‖₂ = 1`**: `∫ e² = 3 ∫ V(ϑ')² = 1`. -/
theorem eVec_normalized : Integrable (fun x => eVec x ^ 2) ∧ ∫ x, eVec x ^ 2 = 1 := by
  have e : (fun x => eVec x ^ 2) = fun x => 3 * (thV x * absD x ^ 2) := by
    funext x; unfold eVec
    have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    calc (√3 * √(thV x) * absD x) ^ 2 = (√3 * √3) * (√(thV x) * √(thV x)) * absD x ^ 2 := by ring
      _ = _ := by rw [h3, sqrt_thV_mul_self]; ring
  obtain ⟨hI, hv⟩ := integral_V_absD_sq
  rw [e]
  refine ⟨hI.const_mul 3, ?_⟩
  rw [MeasureTheory.integral_const_mul, hv]; norm_num

/-- `‖u‖₂ = 1`: `∫ u² = ∫ V = 1`. -/
theorem uVec_normalized : Integrable (fun x => uVec x ^ 2) ∧ ∫ x, uVec x ^ 2 = 1 := by
  have e : (fun x => uVec x ^ 2) = thV := by
    funext x; unfold uVec; rw [sq, sqrt_thV_mul_self]
  rw [e]
  exact integral_innerQ_theta

/-- **`⟨e, u⟩ = √3/2`.** -/
theorem inner_eVec_uVec :
    Integrable (fun x => eVec x * uVec x) ∧ ∫ x, eVec x * uVec x = √3 / 2 := by
  have e : (fun x => eVec x * uVec x) = fun x => √3 * (thV x * absD x) := by
    funext x; unfold eVec uVec
    calc √3 * √(thV x) * absD x * √(thV x) = √3 * ((√(thV x) * √(thV x)) * absD x) := by ring
      _ = _ := by rw [sqrt_thV_mul_self]
  obtain ⟨hI, hv⟩ := integral_V_absD
  rw [e]
  refine ⟨hI.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, hv]; ring

/-- **`⟨v, e⟩ = √3`.** -/
theorem inner_vVec_eVec :
    Integrable (fun x => vVec x * eVec x) ∧ ∫ x, vVec x * eVec x = √3 := by
  have e : (fun x => vVec x * eVec x) = fun x => √3 * (thV x * innerTheta x * absD x) := by
    funext x; unfold eVec vVec
    calc innerTheta x * √(thV x) * (√3 * √(thV x) * absD x)
        = √3 * ((√(thV x) * √(thV x)) * innerTheta x * absD x) := by ring
      _ = _ := by rw [sqrt_thV_mul_self]
  obtain ⟨hI, hv⟩ := integral_V_theta_absD
  rw [e]
  refine ⟨hI.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, hv]; ring

/-! ### The left solution `u₋ = ϑ ∫_{-∞}^x ϑ^{-2}` -/

/-- `(1/ϑ)' = |ϑ'|/ϑ²`. -/
lemma hasDerivAt_inv_theta (x : ℝ) :
    HasDerivAt (fun y => (innerTheta y)⁻¹) (absD x / innerTheta x ^ 2) x := by
  refine ((hasDerivAt_theta_absD x).inv (innerTheta_pos x).ne').congr_deriv ?_
  ring

lemma tendsto_inv_theta_atBot : Tendsto (fun y => (innerTheta y)⁻¹) atBot (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_innerTheta_atBot

lemma continuous_invsq : Continuous (fun t => (innerTheta t ^ 2)⁻¹) :=
  (continuous_innerTheta.pow 2).inv₀ (fun t => (pow_pos (innerTheta_pos t) 2).ne')

lemma integrableOn_dinv (x : ℝ) :
    IntegrableOn (fun t => absD t / innerTheta t ^ 2) (Iic x) :=
  integrableOn_Iic_of_deriv_nonneg (fun t _ => hasDerivAt_inv_theta t)
    ((continuous_absD.div (continuous_innerTheta.pow 2)
      (fun t => (pow_pos (innerTheta_pos t) 2).ne')).continuousOn)
    (fun t _ => by have := absD_pos t; have := innerTheta_pos t; positivity)
    tendsto_inv_theta_atBot

/-- `∫_{-∞}^x |ϑ'|/ϑ² = 1/ϑ(x)`. -/
lemma integral_dinv (x : ℝ) : ∫ t in Iic x, absD t / innerTheta t ^ 2 = (innerTheta x)⁻¹ := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_inv_theta t)
    (integrableOn_dinv x) tendsto_inv_theta_atBot]
  ring

/-- For `t ≤ x`: `ϑ(t)^{-2} ≤ |ϑ'(x)|^{-1} |ϑ'(t)|/ϑ(t)²` (since `|ϑ'|` is decreasing). -/
lemma invsq_le_of_le {t x : ℝ} (ht : t ≤ x) :
    (innerTheta t ^ 2)⁻¹ ≤ (absD x)⁻¹ * (absD t / innerTheta t ^ 2) := by
  have h1 : absD x ≤ absD t := absD_antitone ht
  have hθ := innerTheta_pos t
  have hx := absD_pos x
  rw [show (innerTheta t ^ 2)⁻¹ = (absD x)⁻¹ * (absD x / innerTheta t ^ 2) by field_simp]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)

/-- The improper integral `∫_{-∞}^x ϑ^{-2}` converges. -/
lemma integrableOn_thJ (x : ℝ) : IntegrableOn (fun t => (innerTheta t ^ 2)⁻¹) (Iic x) := by
  refine ((integrableOn_dinv x).const_mul (absD x)⁻¹).mono' continuous_invsq.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (innerTheta_pos t) 2))]
  exact invsq_le_of_le ht

/-- `J(x) = ∫_{-∞}^x ϑ(t)^{-2} dt`. -/
noncomputable def thJ (x : ℝ) : ℝ := ∫ t in Iic x, (innerTheta t ^ 2)⁻¹

lemma hasDerivAt_thJ (x : ℝ) : HasDerivAt thJ ((innerTheta x ^ 2)⁻¹) x := by
  have h := (continuous_invsq.integral_hasStrictDerivAt 0 x).hasDerivAt
  have e : thJ = fun y => thJ 0 + ∫ t in (0 : ℝ)..y, (innerTheta t ^ 2)⁻¹ := by
    funext y
    unfold thJ
    rw [← integral_Iic_sub_Iic (integrableOn_thJ 0) (integrableOn_thJ y)]
    ring
  rw [e]
  exact h.const_add _

/-- `1/ϑ(x) ≤ J(x) ≤ 1/(|ϑ'(x)| ϑ(x))`. -/
theorem thJ_bounds (x : ℝ) :
    (innerTheta x)⁻¹ ≤ thJ x ∧ thJ x ≤ (absD x)⁻¹ * (innerTheta x)⁻¹ := by
  constructor
  · rw [← integral_dinv x]
    refine setIntegral_mono_on (integrableOn_dinv x) (integrableOn_thJ x) measurableSet_Iic
      (fun t _ => ?_)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.mpr (pow_pos (innerTheta_pos t) 2)).le (absD_le_one t)
  · rw [← integral_dinv x, ← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on (integrableOn_thJ x) ((integrableOn_dinv x).const_mul _)
      measurableSet_Iic (fun t ht => invsq_le_of_le ht)

lemma thJ_pos (x : ℝ) : 0 < thJ x :=
  lt_of_lt_of_le (inv_pos.mpr (innerTheta_pos x)) (thJ_bounds x).1

lemma tendsto_thJ_atBot : Tendsto thJ atBot (𝓝 0) := by
  have hup : Tendsto (fun x => (absD x)⁻¹ * (innerTheta x)⁻¹) atBot (𝓝 (1⁻¹ * 0)) :=
    (tendsto_absD_atBot.inv₀ one_ne_zero).mul tendsto_inv_theta_atBot
  rw [mul_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun x => (thJ_pos x).le) (fun x => (thJ_bounds x).2)

/-- `u₋(x) = ϑ(x) ∫_{-∞}^x ϑ(t)^{-2} dt`. -/
noncomputable def uMinus (x : ℝ) : ℝ := innerTheta x * thJ x

/-- `u₋' = -|ϑ'| J + 1/ϑ`. -/
noncomputable def uMinus' (x : ℝ) : ℝ := -(absD x * thJ x) + (innerTheta x)⁻¹

lemma hasDerivAt_uMinus (x : ℝ) : HasDerivAt uMinus (uMinus' x) x := by
  refine ((hasDerivAt_theta_absD x).fun_mul (hasDerivAt_thJ x)).congr_deriv ?_
  unfold uMinus'
  have := (innerTheta_pos x).ne'
  field_simp

lemma hasDerivAt_uMinus' (x : ℝ) : HasDerivAt uMinus' (innerQ x * uMinus x) x := by
  refine ((((hasDerivAt_absD x).fun_mul (hasDerivAt_thJ x)).fun_neg).fun_add
    (hasDerivAt_inv_theta x)).congr_deriv ?_
  unfold uMinus thV
  have := (innerTheta_pos x).ne'
  field_simp
  ring

lemma continuous_uMinus : Continuous uMinus :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_uMinus x).continuousAt

lemma continuous_uMinus' : Continuous uMinus' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_uMinus' x).continuousAt

/-- **`u₋` solves `-u'' + qu = 0`.** -/
theorem uMinus_solves (x : ℝ) :
    HasDerivAt uMinus (uMinus' x) x ∧ HasDerivAt uMinus' (innerQ x * uMinus x) x :=
  ⟨hasDerivAt_uMinus x, hasDerivAt_uMinus' x⟩

/-- **The Wronskian `u₋'ϑ - u₋ϑ' = 1`.** -/
theorem uMinus_wronskian (x : ℝ) : uMinus' x * innerTheta x - uMinus x * (-absD x) = 1 := by
  unfold uMinus' uMinus
  have := (innerTheta_pos x).ne'
  field_simp
  ring

/-- **`1 ≤ u₋ ≤ 1/|ϑ'|`.** -/
theorem uMinus_bounds (x : ℝ) : 1 ≤ uMinus x ∧ uMinus x * absD x ≤ 1 := by
  obtain ⟨h1, h2⟩ := thJ_bounds x
  have hθ := innerTheta_pos x
  have hd := absD_pos x
  constructor
  · unfold uMinus
    calc (1 : ℝ) = innerTheta x * (innerTheta x)⁻¹ := by field_simp
      _ ≤ innerTheta x * thJ x := mul_le_mul_of_nonneg_left h1 hθ.le
  · unfold uMinus
    calc innerTheta x * thJ x * absD x
        ≤ innerTheta x * ((absD x)⁻¹ * (innerTheta x)⁻¹) * absD x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hθ.le) hd.le
      _ = 1 := by field_simp

lemma uMinus_pos (x : ℝ) : 0 < uMinus x := by linarith [(uMinus_bounds x).1]

lemma uMinus_le (x : ℝ) : uMinus x ≤ (absD x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (absD_pos x)]; exact (uMinus_bounds x).2

/-- `u₋' ≥ 0`. -/
theorem uMinus'_nonneg (x : ℝ) : 0 ≤ uMinus' x := by
  have h := uMinus_wronskian x
  have h2 := (uMinus_bounds x).2
  have hθ := innerTheta_pos x
  have : 0 ≤ uMinus' x * innerTheta x := by linarith
  nlinarith

/-- **`u₋ → 1` at `-∞`.** -/
theorem tendsto_uMinus_atBot : Tendsto uMinus atBot (𝓝 1) := by
  have hup : Tendsto (fun x => (absD x)⁻¹) atBot (𝓝 1) := by
    have := tendsto_absD_atBot.inv₀ one_ne_zero; rwa [inv_one] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun x => (uMinus_bounds x).1) uMinus_le

/-! ### Elementary bounds for `ϑ` and `|ϑ'|` -/

/-- `ϑ(x) ≤ 1 + |x|` (since `|ϑ'| ≤ 1` and `ϑ(0) = 1`). -/
lemma innerTheta_le_one_add_abs (x : ℝ) : innerTheta x ≤ 1 + |x| := by
  rcases le_total 0 x with hx | hx
  · linarith [innerTheta_le_one hx, abs_nonneg x]
  · have hm : Monotone (fun t => innerTheta t + t) :=
      monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_theta_absD t).add (hasDerivAt_id' t))
        (fun t => by have := absD_le_one t; show 0 ≤ -absD t + 1; linarith)
    have := hm hx
    simp only [innerTheta_zero, add_zero] at this
    rw [abs_of_nonpos hx]; linarith

/-- `|ϑ'(x)| ≥ 1/2` for `x ≤ 0` (since `F(1) ≥ 1/4`). -/
lemma half_le_absD {x : ℝ} (hx : x ≤ 0) : 1 / 2 ≤ absD x := by
  have hF1 : 1 / 4 ≤ innerF 1 := by
    have : innerF 1 = 1 - 2 * exp (-1) := by unfold innerF; norm_num
    rw [this, exp_neg]
    have h83 : (exp 1)⁻¹ ≤ 3 / 8 := by
      rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith [exp_one_gt_d9]
    linarith
  have h1 := one_le_innerTheta hx
  have hF : 1 / 4 ≤ innerF (innerTheta x) :=
    le_trans hF1 (innerF_monotoneOn (by norm_num) (mem_Ici.mpr (by linarith)) h1)
  unfold absD
  rw [show (1 : ℝ) / 2 = √(1 / 4) by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt hF

/-- `ϑ(x) ≤ √2 e^{1/2} |ϑ'(x)|` for `x ≥ 0` (from `F(v) ≥ v²e^{-v}/2`, `v ≤ 1`). -/
lemma theta_le_absD {x : ℝ} (hx : 0 ≤ x) : innerTheta x ≤ √2 * exp (1 / 2) * absD x := by
  have hθ := innerTheta_pos x
  have hθ1 := innerTheta_le_one hx
  have hF := innerF_ge hθ.le
  have hsq : innerTheta x ^ 2 ≤ (√2 * exp (1 / 2) * absD x) ^ 2 := by
    have e1 : (√2 * exp (1 / 2) * absD x) ^ 2 = 2 * exp 1 * innerF (innerTheta x) := by
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num), absD_sq, ← exp_nat_mul]; norm_num
    rw [e1]
    have he : exp (-innerTheta x) * exp 1 ≥ 1 := by
      rw [← exp_add]; exact one_le_exp (by linarith)
    have h0 : 0 ≤ innerTheta x ^ 2 := sq_nonneg _
    nlinarith [exp_pos 1, exp_pos (-innerTheta x)]
  have hpos : 0 ≤ √2 * exp (1 / 2) * absD x := by have := absD_pos x; positivity
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hθ.le, Real.sqrt_sq hpos] at this

lemma sqrt_two_mul_exp_half_le : √2 * exp (1 / 2) ≤ 3 := by
  have h1 : (√2 * exp (1 / 2)) ^ 2 = 2 * exp 1 := by
    rw [mul_pow, sq_sqrt (by norm_num), ← exp_nat_mul]; norm_num
  have h2 : 2 * exp 1 ≤ 9 := by linarith [exp_one_lt_d9]
  have h0 : 0 ≤ √2 * exp (1 / 2) := by positivity
  nlinarith

/-- **`u₋(x) = O(e^{x/√2})` at `+∞`**: `u₋(x) ≤ √2 e^{1/2} e^{x/√2}` for `x ≥ 0`. -/
theorem uMinus_le_exp {x : ℝ} (hx : 0 ≤ x) : uMinus x ≤ √2 * exp (1 / 2) * exp (x / √2) := by
  have h1 := uMinus_le x
  have h2 := theta_le_absD hx
  have h3 := (innerTheta_bounds_pos hx).1
  have hd := absD_pos x
  have hθ := innerTheta_pos x
  have he : exp (-(x / √2)) * exp (x / √2) = 1 := by rw [← exp_add]; simp
  -- `1/|ϑ'| ≤ √2 e^{1/2}/ϑ ≤ √2 e^{1/2} e^{x/√2}`
  have hk : (absD x)⁻¹ ≤ √2 * exp (1 / 2) * (innerTheta x)⁻¹ := by
    rw [inv_le_comm₀ hd (by positivity), mul_inv, mul_inv, inv_inv]
    calc absD x ≥ innerTheta x / (√2 * exp (1 / 2)) := by
          rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith
      _ = _ := by field_simp
  have hk2 : (innerTheta x)⁻¹ ≤ exp (x / √2) := by
    rw [inv_le_comm₀ hθ (exp_pos _), ← exp_neg]; exact h3
  calc uMinus x ≤ (absD x)⁻¹ := h1
    _ ≤ √2 * exp (1 / 2) * (innerTheta x)⁻¹ := hk
    _ ≤ √2 * exp (1 / 2) * exp (x / √2) :=
        mul_le_mul_of_nonneg_left hk2 (by positivity)

/-! ### The kernel `R₀(x,y) = u₋(min) ϑ(max)` -/

/-- The zero-energy Green function. -/
noncomputable def R0 (x y : ℝ) : ℝ := uMinus (min x y) * innerTheta (max x y)

lemma R0_symm (x y : ℝ) : R0 x y = R0 y x := by unfold R0; rw [min_comm, max_comm]

lemma R0_pos (x y : ℝ) : 0 < R0 x y := mul_pos (uMinus_pos _) (innerTheta_pos _)

lemma R0_of_le {x y : ℝ} (h : x ≤ y) : R0 x y = uMinus x * innerTheta y := by
  unfold R0; rw [min_eq_left h, max_eq_right h]

lemma R0_of_ge {x y : ℝ} (h : y ≤ x) : R0 x y = uMinus y * innerTheta x := by
  unfold R0; rw [min_eq_right h, max_eq_left h]

lemma continuous_R0 : Continuous (fun p : ℝ × ℝ => R0 p.1 p.2) := by
  unfold R0
  exact (continuous_uMinus.comp (continuous_fst.min continuous_snd)).mul
    (continuous_innerTheta.comp (continuous_fst.max continuous_snd))

/-- For `x ≤ y`: `R₀(x,y) ≤ ϑ(x)/|ϑ'(x)|`. -/
lemma R0_le_of_le {x y : ℝ} (h : x ≤ y) : R0 x y ≤ innerTheta x * (absD x)⁻¹ := by
  rw [R0_of_le h]
  have h1 := uMinus_le x
  have h2 : innerTheta y ≤ innerTheta x := innerTheta_strictAnti.antitone h
  have := uMinus_pos x; have := innerTheta_pos y
  calc uMinus x * innerTheta y ≤ (absD x)⁻¹ * innerTheta x :=
        mul_le_mul h1 h2 (innerTheta_pos y).le (inv_pos.mpr (absD_pos x)).le
    _ = _ := mul_comm _ _

/-- The refined kernel bound `R₀(x,y) ≤ 3ρ(x)ρ(y)`, `ρ(t) = 1 + max(-t, 0)`. -/
theorem R0_le_rho (x y : ℝ) : R0 x y ≤ 3 * (1 + max (-x) 0) * (1 + max (-y) 0) := by
  have key : ∀ x y : ℝ, x ≤ y → R0 x y ≤ 3 * (1 + max (-x) 0) * (1 + max (-y) 0) := by
    intro x y hxy
    have hx0 : 0 ≤ max (-x) 0 := le_max_right _ _
    have hy0 : 0 ≤ max (-y) 0 := le_max_right _ _
    rcases le_total x 0 with hx | hx
    · -- `u₋(x) ≤ 2`, `ϑ(y) ≤ 1 + max(-y,0)`
      rw [R0_of_le hxy]
      have h1 : uMinus x ≤ 2 := by
        have := uMinus_le x; have := half_le_absD hx; have := absD_pos x
        calc uMinus x ≤ (absD x)⁻¹ := uMinus_le x
          _ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (half_le_absD hx)
          _ = 2 := by norm_num
      have h2 : innerTheta y ≤ 1 + max (-y) 0 := by
        rcases le_total y 0 with hy | hy
        · have := innerTheta_le_one_add_abs y
          rw [abs_of_nonpos hy] at this; linarith [le_max_left (-y) 0]
        · linarith [innerTheta_le_one hy]
      have := uMinus_pos x; have := innerTheta_pos y
      calc uMinus x * innerTheta y ≤ 2 * (1 + max (-y) 0) :=
            mul_le_mul h1 h2 (innerTheta_pos y).le (by norm_num)
        _ ≤ 3 * (1 + max (-x) 0) * (1 + max (-y) 0) := by nlinarith
    · -- `R₀ ≤ ϑ(x)/|ϑ'(x)| ≤ √2 e^{1/2} ≤ 3`
      have h1 := R0_le_of_le hxy
      have h2 := theta_le_absD hx
      have h3 := sqrt_two_mul_exp_half_le
      have hd := absD_pos x
      have h4 : innerTheta x * (absD x)⁻¹ ≤ 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hd]; nlinarith
      have : (1 : ℝ) ≤ (1 + max (-x) 0) * (1 + max (-y) 0) := by nlinarith
      nlinarith
  rcases le_total x y with h | h
  · exact key x y h
  · rw [R0_symm]; have := key y x h; linarith

/-- **The kernel bound `0 < R₀(x,y) ≤ 3(1+|x|)(1+|y|)`.** -/
theorem R0_le (x y : ℝ) : 0 < R0 x y ∧ R0 x y ≤ 3 * (1 + |x|) * (1 + |y|) := by
  refine ⟨R0_pos x y, (R0_le_rho x y).trans ?_⟩
  have hx : max (-x) 0 ≤ |x| := max_le (neg_le_abs x) (abs_nonneg x)
  have hy : max (-y) 0 ≤ |y| := max_le (neg_le_abs y) (abs_nonneg y)
  have hx0 : 0 ≤ max (-x) 0 := le_max_right _ _
  have hy0 : 0 ≤ max (-y) 0 := le_max_right _ _
  have := abs_nonneg x; have := abs_nonneg y
  nlinarith

/-! ### The Green formula `R₀(V|ϑ'|) = |ϑ'|` -/

/-- Splitting `∫ R₀(x,·) g` at `x`: `∫ R₀(x,y) g(y) dy = ϑ(x) ∫_{-∞}^x u₋ g + u₋(x) ∫_x^∞ ϑ g`. -/
lemma integral_R0_split (x : ℝ) {g : ℝ → ℝ}
    (hA : IntegrableOn (fun y => uMinus y * g y) (Iic x))
    (hB : IntegrableOn (fun y => innerTheta y * g y) (Ioi x)) :
    Integrable (fun y => R0 x y * g y) ∧
      ∫ y, R0 x y * g y = innerTheta x * (∫ y in Iic x, uMinus y * g y) +
        uMinus x * ∫ y in Ioi x, innerTheta y * g y := by
  have e1 : EqOn (fun y => R0 x y * g y) (fun y => innerTheta x * (uMinus y * g y)) (Iic x) := by
    intro y hy; show R0 x y * g y = _; rw [R0_of_ge hy]; ring
  have e2 : EqOn (fun y => R0 x y * g y) (fun y => uMinus x * (innerTheta y * g y)) (Ioi x) := by
    intro y hy; show R0 x y * g y = _; rw [R0_of_le (le_of_lt hy)]; ring
  have hIic : IntegrableOn (fun y => R0 x y * g y) (Iic x) :=
    IntegrableOn.congr_fun (hA.const_mul (innerTheta x)) e1.symm measurableSet_Iic
  have hIoi : IntegrableOn (fun y => R0 x y * g y) (Ioi x) :=
    IntegrableOn.congr_fun (hB.const_mul (uMinus x)) e2.symm measurableSet_Ioi
  refine ⟨by rw [← integrableOn_univ, ← Iic_union_Ioi (a := x)]; exact hIic.union hIoi, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic hIoi, setIntegral_congr_fun measurableSet_Iic e1,
    setIntegral_congr_fun measurableSet_Ioi e2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

lemma integrableOn_theta_source_Ioi (x : ℝ) :
    IntegrableOn (fun y => innerTheta y * (thV y * absD y)) (Ioi x) := by
  have e : (fun y => innerTheta y * (thV y * absD y)) = fun y => thV y * innerTheta y * absD y := by
    funext y; ring
  rw [e]; exact integral_V_theta_absD.1.integrableOn

/-- `∫_x^∞ ϑ V|ϑ'| = 1 - (ϑ²/2 + ϑ + 1)e^{-ϑ}` at `ϑ = ϑ(x)`. -/
theorem integral_theta_source_Ioi (x : ℝ) :
    ∫ y in Ioi x, innerTheta y * (thV y * absD y) = Bexp (innerTheta x) := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun y => -Bexp (innerTheta y))
      (innerTheta y * (thV y * absD y)) y :=
    fun y _ => (hasDerivAt_neg_Bexp_theta y).congr_deriv (by ring)
  have htop : Tendsto (fun y => -Bexp (innerTheta y)) atTop (𝓝 0) := by
    have h := (continuous_Bexp.tendsto 0).comp tendsto_innerTheta_nhds_zero
    rw [Bexp_zero] at h
    simpa using h.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_theta_source_Ioi x) htop]
  ring

/-- The closed form `|ϑ'|/ϑ - J B(ϑ)` of `∫_{-∞}^x u₋ V|ϑ'|`. -/
noncomputable def Aexp (x : ℝ) : ℝ := absD x / innerTheta x - thJ x * Bexp (innerTheta x)

lemma hasDerivAt_Aexp (x : ℝ) : HasDerivAt Aexp (uMinus x * (thV x * absD x)) x := by
  have h1 := (hasDerivAt_absD x).fun_div (hasDerivAt_theta_absD x) (innerTheta_pos x).ne'
  have h2 := (hasDerivAt_thJ x).fun_mul
    ((hasDerivAt_Bexp (innerTheta x)).comp x (hasDerivAt_theta_absD x))
  refine (h1.fun_sub h2).congr_deriv ?_
  have hsq := absD_sq x
  unfold innerF at hsq
  simp only [Function.comp_apply]
  unfold uMinus Bexp
  rw [thV_eq]
  linear_combination (1 / innerTheta x ^ 2) * hsq

lemma tendsto_Aexp_atBot : Tendsto Aexp atBot (𝓝 0) := by
  have h1 : Tendsto (fun x => absD x * (innerTheta x)⁻¹) atBot (𝓝 (1 * 0)) :=
    tendsto_absD_atBot.mul tendsto_inv_theta_atBot
  have h2 : Tendsto (fun x => thJ x * Bexp (innerTheta x)) atBot (𝓝 (0 * 1)) :=
    tendsto_thJ_atBot.mul (tendsto_Bexp_atTop.comp tendsto_innerTheta_atBot)
  have h := h1.sub h2
  rw [mul_zero, zero_mul, sub_zero] at h
  refine h.congr (fun x => ?_)
  unfold Aexp; rw [div_eq_mul_inv]

/-- `0 ≤ u₋ V|ϑ'| ≤ V`, so `u₋ V|ϑ'|` is integrable. -/
lemma integrable_uMinus_source : Integrable (fun y => uMinus y * (thV y * absD y)) := by
  refine integrable_thV.mono'
    ((continuous_uMinus.mul (continuous_thV.mul continuous_absD)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have h1 := (uMinus_bounds y).2
  have h2 := thV_pos y
  have h3 := uMinus_pos y
  have h4 := absD_pos y
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos h3 (mul_pos h2 h4))]
  nlinarith

/-- `∫_{-∞}^x u₋ V|ϑ'| = |ϑ'(x)|/ϑ(x) - J(x) B(ϑ(x))`. -/
theorem integral_uMinus_source_Iic (x : ℝ) :
    ∫ y in Iic x, uMinus y * (thV y * absD y) = Aexp x := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => hasDerivAt_Aexp y)
    integrable_uMinus_source.integrableOn tendsto_Aexp_atBot]
  ring

/-- **The Green formula `R₀(V|ϑ'|) = |ϑ'|`** (the integral converges absolutely). -/
theorem green_absD (x : ℝ) :
    Integrable (fun y => R0 x y * (thV y * absD y)) ∧
      ∫ y, R0 x y * (thV y * absD y) = absD x := by
  obtain ⟨hI, hval⟩ := integral_R0_split x (g := fun y => thV y * absD y)
    integrable_uMinus_source.integrableOn (integrableOn_theta_source_Ioi x)
  refine ⟨hI, ?_⟩
  rw [hval, integral_uMinus_source_Iic, integral_theta_source_Ioi]
  unfold Aexp uMinus
  have hθ := (innerTheta_pos x).ne'
  have e : innerTheta x * (absD x / innerTheta x) = absD x := by field_simp
  linear_combination e

/-! ### The operator `S₀` and its eigenvector -/

/-- The kernel `S₀(x,y) = √V(x) R₀(x,y) √V(y)`. -/
noncomputable def S0 (x y : ℝ) : ℝ := √(thV x) * R0 x y * √(thV y)

lemma S0_symm (x y : ℝ) : S0 x y = S0 y x := by unfold S0; rw [R0_symm]; ring

lemma S0_pos (x y : ℝ) : 0 < S0 x y := by
  unfold S0
  have := sqrt_pos.mpr (thV_pos x); have := sqrt_pos.mpr (thV_pos y); have := R0_pos x y
  positivity

lemma continuous_S0 : Continuous (fun p : ℝ × ℝ => S0 p.1 p.2) := by
  unfold S0
  exact ((continuous_thV.sqrt.comp continuous_fst).mul continuous_R0).mul
    (continuous_thV.sqrt.comp continuous_snd)

/-- **`S₀ e = e`** pointwise, with an absolutely convergent integral. -/
theorem S0_eVec (x : ℝ) :
    Integrable (fun y => S0 x y * eVec y) ∧ ∫ y, S0 x y * eVec y = eVec x := by
  obtain ⟨hI, hv⟩ := green_absD x
  have e : (fun y => S0 x y * eVec y) =
      fun y => (√3 * √(thV x)) * (R0 x y * (thV y * absD y)) := by
    funext y; unfold S0 eVec
    calc √(thV x) * R0 x y * √(thV y) * (√3 * √(thV y) * absD y)
        = √3 * √(thV x) * (R0 x y * ((√(thV y) * √(thV y)) * absD y)) := by ring
      _ = _ := by rw [sqrt_thV_mul_self]
  rw [e]
  refine ⟨hI.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, hv]; unfold eVec; ring

/-! ### The Schur test: `|⟨g, S₀g⟩| ≤ ‖g‖²` -/

/-- **Schur test with a positive eigenfunction.** If `k ≥ 0` is a symmetric kernel and
`∫ k(x,y) e(y) dy = e(x)` with `e > 0`, then `∫∫ k(x,y) |g(x)| |g(y)| ≤ ∫ g²` (as extended
nonnegative integrals, without any integrability assumption). The proof is the paper's:
`2|g(x)g(y)| ≤ |g(x)|² e(y)/e(x) + |g(y)|² e(x)/e(y)`. -/
theorem schur_quadratic_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → α → ℝ} {e : α → ℝ} (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    (he : Measurable e) (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x))
    {g : α → ℝ} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y * |g x| * |g y|) ∂μ ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  set T : α → α → ENNReal := fun x y => ENNReal.ofReal (k x y * e y * (g x ^ 2 / e x)) with hT
  have hpt : ∀ x y, 2 * ENNReal.ofReal (k x y * |g x| * |g y|) ≤ T x y + T y x := by
    intro x y
    have hx := hepos x
    have hy := hepos y
    have hkxy := hk0 x y
    simp only [hT]
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hkxy hy.le) (div_nonneg (sq_nonneg _) hx.le))
      (mul_nonneg (mul_nonneg (hk0 y x) hx.le) (div_nonneg (sq_nonneg _) hy.le)), hsymm y x]
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have key : 2 * (|g x| * |g y|) ≤ e y * (g x ^ 2 / e x) + e x * (g y ^ 2 / e y) := by
      have h1 : g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
      have h2 : g y ^ 2 = |g y| ^ 2 := (sq_abs _).symm
      have hd : e y * (g x ^ 2 / e x) + e x * (g y ^ 2 / e y) - 2 * (|g x| * |g y|) =
          (|g x| * e y - |g y| * e x) ^ 2 / (e x * e y) := by
        rw [h1, h2]; field_simp; ring
      have : 0 ≤ (|g x| * e y - |g y| * e x) ^ 2 / (e x * e y) :=
        div_nonneg (sq_nonneg _) (mul_pos hx hy).le
      linarith
    calc 2 * (k x y * |g x| * |g y|) = k x y * (2 * (|g x| * |g y|)) := by ring
      _ ≤ k x y * (e y * (g x ^ 2 / e x) + e x * (g y ^ 2 / e y)) :=
          mul_le_mul_of_nonneg_left key hkxy
      _ = k x y * e y * (g x ^ 2 / e x) + k x y * e x * (g y ^ 2 / e y) := by ring
  have hkm : Measurable (fun p : α × α => k p.1 p.2) := hk
  have hTm : Measurable (Function.uncurry T) := by
    have h1 : Measurable (fun p : α × α => k p.1 p.2 * e p.2 * (g p.1 ^ 2 / e p.1)) :=
      (hkm.mul (he.comp measurable_snd)).mul
        (((hg.comp measurable_fst).pow_const 2).div (he.comp measurable_fst))
    exact h1.ennreal_ofReal
  have hT1 : ∀ x, ∫⁻ y, T x y ∂μ = ENNReal.ofReal (g x ^ 2) := by
    intro x
    have hx := hepos x
    have e1 : ∀ y, T x y = ENNReal.ofReal (g x ^ 2 / e x) * ENNReal.ofReal (k x y * e y) := by
      intro y; simp only [hT]
      rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hx.le)]
      congr 1; ring
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heig x,
      ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hx.le)]
    congr 1
    field_simp
  have hsum : ∀ x, ∫⁻ y, (T x y + T y x) ∂μ = ∫⁻ y, T x y ∂μ + ∫⁻ y, T y x ∂μ := fun x =>
    lintegral_add_left hTm.of_uncurry_left _
  have hmx1 : Measurable (fun x => ∫⁻ y, T x y ∂μ) := hTm.lintegral_prod_right'
  have hswap : ∫⁻ x, ∫⁻ y, T y x ∂μ ∂μ = ∫⁻ x, ∫⁻ y, T x y ∂μ ∂μ := by
    rw [lintegral_lintegral_swap (f := fun x y => T y x) ((hTm.comp measurable_swap).aemeasurable)]
  have h2 : 2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y * |g x| * |g y|) ∂μ ∂μ ≤
      2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
    calc 2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y * |g x| * |g y|) ∂μ ∂μ
        = ∫⁻ x, ∫⁻ y, 2 * ENNReal.ofReal (k x y * |g x| * |g y|) ∂μ ∂μ := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          congr 1; funext x
          rw [← lintegral_const_mul' _ _ (by simp)]
      _ ≤ ∫⁻ x, ∫⁻ y, (T x y + T y x) ∂μ ∂μ :=
          lintegral_mono fun x => lintegral_mono fun y => hpt x y
      _ = ∫⁻ x, ∫⁻ y, T x y ∂μ ∂μ + ∫⁻ x, ∫⁻ y, T y x ∂μ ∂μ := by
          simp_rw [hsum]
          exact lintegral_add_left hmx1 _
      _ = 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
          rw [hswap, two_mul]; simp_rw [hT1]
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp h2

/-- **The quadratic form bound** (Bochner form): if `∫ g² < ∞` then `g(x) k(x,y) g(y)` is
integrable on the product and `|∫∫ g(x) k(x,y) g(y)| ≤ ∫ g²`. -/
theorem schur_quadratic_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → α → ℝ} {e : α → ℝ} (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    (he : Measurable e) (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x))
    {g : α → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun p : α × α => g p.1 * k p.1 p.2 * g p.2) (μ.prod μ) ∧
      ∫ p, |g p.1 * k p.1 p.2 * g p.2| ∂(μ.prod μ) ≤ ∫ x, g x ^ 2 ∂μ ∧
      |∫ p, g p.1 * k p.1 p.2 * g p.2 ∂(μ.prod μ)| ≤ ∫ x, g x ^ 2 ∂μ := by
  have hS := schur_quadratic_le hk hk0 hsymm he hepos heig hg
  have hkm : Measurable (fun p : α × α => k p.1 p.2) := hk
  have hFm : Measurable (fun p : α × α => g p.1 * k p.1 p.2 * g p.2) :=
    ((hg.comp measurable_fst).mul hkm).mul (hg.comp measurable_snd)
  have hnorm : ∀ p : α × α, ENNReal.ofReal ‖g p.1 * k p.1 p.2 * g p.2‖ =
      ENNReal.ofReal (k p.1 p.2 * |g p.1| * |g p.2|) := by
    intro p; congr 1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk0 p.1 p.2)]; ring
  have hGm : Measurable (fun p : α × α => ENNReal.ofReal (k p.1 p.2 * |g p.1| * |g p.2|)) :=
    ((hkm.mul (continuous_abs.measurable.comp (hg.comp measurable_fst))).mul
      (continuous_abs.measurable.comp (hg.comp measurable_snd))).ennreal_ofReal
  have hlin : ∫⁻ p, ENNReal.ofReal ‖g p.1 * k p.1 p.2 * g p.2‖ ∂(μ.prod μ) ≤
      ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun x => sq_nonneg (g x))]
    simp_rw [hnorm]
    rw [lintegral_prod _ hGm.aemeasurable]
    exact hS
  have hI : Integrable (fun p : α × α => g p.1 * k p.1 p.2 * g p.2) (μ.prod μ) :=
    ⟨hFm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  have h0 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have habs : ∫ p, |g p.1 * k p.1 p.2 * g p.2| ∂(μ.prod μ) ≤ ∫ x, g x ^ 2 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
      (continuous_abs.measurable.comp hFm).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal h0 (by simpa only [Real.norm_eq_abs] using hlin)
  exact ⟨hI, habs, abs_integral_le_integral_abs.trans habs⟩

lemma measurable_S0 : Measurable (Function.uncurry S0) := continuous_S0.measurable

lemma S0_lintegral_eig (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (S0 x y * eVec y) = ENNReal.ofReal (eVec x) := by
  obtain ⟨hI, hv⟩ := S0_eVec x
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun y => (mul_pos (S0_pos x y) (eVec_pos y)).le)]

/-- **`|⟨g, S₀g⟩| ≤ ‖g‖²`** for every measurable `g` with `∫ g² < ∞`. -/
theorem S0_quadratic_le {g : ℝ → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2)) :
    Integrable (fun p : ℝ × ℝ => g p.1 * S0 p.1 p.2 * g p.2) (volume.prod volume) ∧
      |∫ p, g p.1 * S0 p.1 p.2 * g p.2 ∂(volume.prod volume)| ≤ ∫ x, g x ^ 2 :=
  let h := schur_quadratic_abs_le measurable_S0 (fun x y => (S0_pos x y).le) S0_symm
    continuous_eVec.measurable eVec_pos S0_lintegral_eig hg hg2
  ⟨h.1, h.2.2⟩

/-- **The bound is attained at `e`**: `⟨e, S₀e⟩ = 1 = ‖e‖²`. Hence the quadratic form of `S₀` on
the unit sphere has supremum exactly one. -/
theorem S0_quadratic_eVec :
    ∫ p, eVec p.1 * S0 p.1 p.2 * eVec p.2 ∂(volume.prod volume) = 1 := by
  obtain ⟨hI, -⟩ := S0_quadratic_le continuous_eVec.measurable eVec_normalized.1
  rw [integral_prod _ hI]
  have e : ∀ x, ∫ y, eVec (x, y).1 * S0 (x, y).1 (x, y).2 * eVec (x, y).2 = eVec x ^ 2 := by
    intro x
    have h := (S0_eVec x).2
    simp only
    simp_rw [mul_assoc]
    rw [MeasureTheory.integral_const_mul, h, sq]
  simp_rw [e]
  exact eVec_normalized.2

/-! ### Positivity: `⟨h, S₀h⟩ ≥ 0` -/

/-- **`S₀` is positive semidefinite** on continuous compactly supported functions:
`∫ h(x) ∫ S₀(x,y) h(y) dy dx ≥ 0`. As in the paper, put `f = √V h` and
`w = R₀f = ϑ ∫_{-∞}^x u₋f + u₋ ∫_x^∞ ϑf`. Then `-w'' + qw = f` and, for `supp h ⊆ (-L, L)`,
`⟨h, S₀h⟩ = ∫_{-L}^{L} fw = ∫_{-L}^{L} (w'² + qw²) - w'(L)w(L) + w'(-L)w(-L)`. At `L` the
solution is a multiple of `ϑ`, so `w'(L)w(L) = -|ϑ'|ϑ A² ≤ 0`; at `-L` it is a multiple of `u₋`,
so `w'(-L)w(-L) = u₋'u₋ B² ≥ 0`. -/
theorem S0_nonneg {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    0 ≤ ∫ x, h x * ∫ y, S0 x y * h y := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set L := |R| + 1 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hLz : ∀ x, L ≤ |x| → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_abs_self R]
  set f : ℝ → ℝ := fun x => √(thV x) * h x with hf
  have hfc : Continuous f := continuous_thV.sqrt.mul hc
  have hfz : ∀ x, L ≤ |x| → f x = 0 := fun x hx => by simp only [hf, hLz x hx, mul_zero]
  have hcs : ∀ φ : ℝ → ℝ, Continuous φ → Integrable (fun y => φ y * f y) := by
    intro φ hφ
    refine (hφ.mul hfc).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) (fun x hx => ?_)
    have : L ≤ |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    show φ x * f x = 0
    rw [hfz x this, mul_zero]
  have hIu := hcs uMinus continuous_uMinus
  have hIθ := hcs innerTheta continuous_innerTheta
  set A : ℝ → ℝ := fun x => ∫ t in Iic x, uMinus t * f t with hA
  set B : ℝ → ℝ := fun x => ∫ t in Ioi x, innerTheta t * f t with hB
  have hAd : ∀ x, HasDerivAt A (uMinus x * f x) x := by
    intro x
    have hd := ((continuous_uMinus.mul hfc).integral_hasStrictDerivAt 0 x).hasDerivAt
    have e : A = fun y => A 0 + ∫ t in (0 : ℝ)..y, uMinus t * f t := by
      funext y
      simp only [hA]
      rw [← integral_Iic_sub_Iic (a := 0) (b := y) hIu.integrableOn hIu.integrableOn]
      ring
    rw [e]; exact hd.const_add _
  have hBd : ∀ x, HasDerivAt B (-(innerTheta x * f x)) x := by
    intro x
    have hd := ((continuous_innerTheta.mul hfc).integral_hasStrictDerivAt 0 x).hasDerivAt
    have e : B = fun y => ((∫ t, innerTheta t * f t) - ∫ t in Iic 0, innerTheta t * f t) -
        ∫ t in (0 : ℝ)..y, innerTheta t * f t := by
      funext y
      simp only [hB]
      rw [← integral_Iic_sub_Iic (a := 0) (b := y) hIθ.integrableOn hIθ.integrableOn,
        ← intervalIntegral.integral_Iic_add_Ioi (b := y) hIθ.integrableOn hIθ.integrableOn]
      ring
    rw [e]; exact hd.const_sub _
  set w : ℝ → ℝ := fun x => innerTheta x * A x + uMinus x * B x with hw
  set w' : ℝ → ℝ := fun x => -absD x * A x + uMinus' x * B x with hw'
  have hwd : ∀ x, HasDerivAt w (w' x) x := by
    intro x
    refine (((hasDerivAt_theta_absD x).fun_mul (hAd x)).fun_add
      ((hasDerivAt_uMinus x).fun_mul (hBd x))).congr_deriv ?_
    simp only [hw']; ring
  have hw'd : ∀ x, HasDerivAt w' (innerQ x * w x - f x) x := by
    intro x
    refine ((((hasDerivAt_absD x).fun_neg).fun_mul (hAd x)).fun_add
      ((hasDerivAt_uMinus' x).fun_mul (hBd x))).congr_deriv ?_
    have hW := uMinus_wronskian x
    simp only [hw]
    unfold thV
    linear_combination (-(f x)) * hW
  -- `∫ R₀(x, ·) f = w(x)`
  have hRw : ∀ x, ∫ y, R0 x y * f y = w x := by
    intro x
    obtain ⟨-, hv⟩ := integral_R0_split x (g := f) hIu.integrableOn hIθ.integrableOn
    rw [hv]
  -- the quadratic form is `∫ f w`
  have hQ : ∫ x, h x * ∫ y, S0 x y * h y = ∫ x, f x * w x := by
    congr 1; funext x
    have e : (fun y => S0 x y * h y) = fun y => √(thV x) * (R0 x y * f y) := by
      funext y; simp only [hf]; unfold S0; ring
    rw [e, MeasureTheory.integral_const_mul, hRw x]
    simp only [hf]; ring
  have hfw0 : ∀ x, x ∉ Ioc (-L) L → f x * w x = 0 := by
    intro x hx
    have : L ≤ |x| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hfz x this, zero_mul]
  have hint : ∫ x, f x * w x = ∫ x in (-L)..L, f x * w x := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero hfw0]
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hwd x).continuousAt
  have hw'c : Continuous w' := continuous_iff_continuousAt.mpr fun x => (hw'd x).continuousAt
  have hqc : Continuous innerQ := by unfold innerQ; have := continuous_innerTheta; fun_prop
  -- integration by parts: `(w'w)' = (qw - f)w + w'²`
  have hibp : ∫ x in (-L)..L, ((innerQ x * w x - f x) * w x + w' x * w' x) =
      w' L * w L - w' (-L) * w (-L) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => (hw'd x).fun_mul (hwd x))
      ((show Continuous (fun x => (innerQ x * w x - f x) * w x + w' x * w' x) by fun_prop
        ).intervalIntegrable _ _)
  have hlin : ∫ x in (-L)..L, ((innerQ x * w x - f x) * w x + w' x * w' x) =
      (∫ x in (-L)..L, (innerQ x * w x ^ 2 + w' x ^ 2)) - ∫ x in (-L)..L, f x * w x := by
    rw [← intervalIntegral.integral_sub
      ((show Continuous (fun x => innerQ x * w x ^ 2 + w' x ^ 2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => f x * w x) by fun_prop).intervalIntegrable _ _)]
    congr 1; funext x; ring
  -- boundary terms
  have hA_neg : A (-L) = 0 := by
    simp only [hA]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have ht' : t ≤ -L := ht
    have : L ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [hfz t this, mul_zero]
  have hB_pos : B L = 0 := by
    simp only [hB]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have ht' : L < t := ht
    have : L ≤ |t| := by rw [abs_of_pos (by linarith)]; linarith
    rw [hfz t this, mul_zero]
  have hbdryR : w' L * w L ≤ 0 := by
    simp only [hw, hw', hB_pos, mul_zero, add_zero]
    have h1 := absD_pos L; have h2 := innerTheta_pos L
    have : 0 ≤ absD L * innerTheta L * A L ^ 2 := by positivity
    nlinarith
  have hbdryL : 0 ≤ w' (-L) * w (-L) := by
    simp only [hw, hw', hA_neg, mul_zero, zero_add]
    have h1 := uMinus'_nonneg (-L); have h2 := (uMinus_pos (-L)).le
    have : 0 ≤ uMinus' (-L) * uMinus (-L) * B (-L) ^ 2 := by positivity
    nlinarith
  have hbulk : 0 ≤ ∫ x in (-L)..L, (innerQ x * w x ^ 2 + w' x ^ 2) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x _
    have : 0 < innerQ x := by unfold innerQ; positivity
    exact add_nonneg (mul_nonneg this.le (sq_nonneg _)) (sq_nonneg _)
  rw [hQ, hint]
  linarith

/-- The positivity in product-measure form. -/
theorem S0_nonneg_prod {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    0 ≤ ∫ p, h p.1 * S0 p.1 p.2 * h p.2 ∂(volume.prod volume) := by
  have hs2 : HasCompactSupport (fun x => h x ^ 2) :=
    hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have h2 : Integrable (fun x => h x ^ 2) := (hc.pow 2).integrable_of_hasCompactSupport hs2
  obtain ⟨hI, -⟩ := S0_quadratic_le hc.measurable h2
  rw [integral_prod _ hI]
  have e : ∀ x, ∫ y, h (x, y).1 * S0 (x, y).1 (x, y).2 * h (x, y).2 = h x * ∫ y, S0 x y * h y := by
    intro x
    simp only
    simp_rw [mul_assoc]
    rw [MeasureTheory.integral_const_mul]
  simp_rw [e]
  exact S0_nonneg hc hs

/-! ### `S₀` is a Hilbert–Schmidt kernel -/

/-- `ϑ(x) ≥ 1 + |x|/2` for `x ≤ 0`. -/
lemma one_add_half_abs_le_theta {x : ℝ} (hx : x ≤ 0) : 1 + |x| / 2 ≤ innerTheta x := by
  have hder : ∀ t, HasDerivAt (fun t => innerTheta t + t / 2) (-absD t + 1 / 2) t := fun t =>
    (hasDerivAt_theta_absD t).fun_add ((hasDerivAt_id' t).div_const 2)
  have hφ : AntitoneOn (fun t => innerTheta t + t / 2) (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
    · exact (continuous_innerTheta.add (continuous_id.div_const 2)).continuousOn
    · intro t _; exact (hder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hder t).deriv]
      have := half_le_absD (le_of_lt ht)
      linarith
  have := hφ (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
  simp only [innerTheta_zero] at this
  rw [abs_of_nonpos hx]; linarith

/-- `G(s) = ½∫_0^s t³e^{-t} dt = 3 - (s³/2 + 3s²/2 + 3s + 3)e^{-s}`. -/
noncomputable def Gexp (s : ℝ) : ℝ := 3 - (s ^ 3 / 2 + 3 * s ^ 2 / 2 + 3 * s + 3) * exp (-s)

lemma hasDerivAt_Gexp (s : ℝ) : HasDerivAt Gexp (s ^ 3 * exp (-s) / 2) s := by
  have hp : HasDerivAt (fun t : ℝ => t * t * t / 2 + 3 * (t * t) / 2 + 3 * t + 3)
      (((1 * s + s * 1) * s + s * s * 1) / 2 + 3 * (1 * s + s * 1) / 2 + 3 * 1) s :=
    ((((((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).fun_mul (hasDerivAt_id' s)).div_const 2).fun_add
      ((((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul 3).div_const 2)).fun_add
      ((hasDerivAt_id' s).const_mul 3)).add_const 3
  have h := (hp.fun_mul (hasDerivAt_neg' s).exp).const_sub 3
  have e : Gexp = fun t => 3 - (t * t * t / 2 + 3 * (t * t) / 2 + 3 * t + 3) * exp (-t) := by
    funext t; unfold Gexp; ring
  rw [e]
  refine h.congr_deriv ?_
  ring

lemma continuous_Gexp : Continuous Gexp := by unfold Gexp; fun_prop

lemma tendsto_Gexp_atTop : Tendsto Gexp atTop (𝓝 3) := by
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h3 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h := tendsto_const_nhds (x := (3 : ℝ)) |>.sub
    ((((h3.div_const 2).add ((h2.const_mul 3).div_const 2)).add (h1.const_mul 3)).add (h0.const_mul 3))
  simp only [zero_div, mul_zero, add_zero, sub_zero] at h
  refine h.congr (fun s => ?_)
  unfold Gexp; ring

/-- `∫ V ϑ² |ϑ'| = 3` (absolutely convergent). -/
theorem integral_V_theta_sq_absD :
    Integrable (fun x => thV x * innerTheta x ^ 2 * absD x) ∧
      ∫ x, thV x * innerTheta x ^ 2 * absD x = 3 := by
  have hd : ∀ x, HasDerivAt (fun y => -Gexp (innerTheta y)) (thV x * innerTheta x ^ 2 * absD x) x := by
    intro x
    refine ((hasDerivAt_Gexp (innerTheta x)).comp x (hasDerivAt_theta_absD x)).neg.congr_deriv ?_
    rw [thV_eq]; ring
  have hbot : Tendsto (fun y => -Gexp (innerTheta y)) atBot (𝓝 (-3)) :=
    (tendsto_Gexp_atTop.comp tendsto_innerTheta_atBot).neg
  have htop : Tendsto (fun y => -Gexp (innerTheta y)) atTop (𝓝 (-0)) := by
    have h := (continuous_Gexp.tendsto 0).comp tendsto_innerTheta_nhds_zero
    rw [show Gexp 0 = 0 by norm_num [Gexp]] at h
    exact h.neg
  obtain ⟨hI, hval⟩ := integral_of_deriv_nonneg hd
    ((continuous_thV.mul (continuous_innerTheta.pow 2)).mul continuous_absD)
    (fun x => (mul_pos (mul_pos (thV_pos x) (pow_pos (innerTheta_pos x) 2)) (absD_pos x)).le)
    hbot htop
  refine ⟨hI, ?_⟩
  rw [hval]; norm_num

/-- `ρ(t) = 1 + max(-t, 0)`: `∫ V ρ² < ∞`. -/
theorem integrable_thV_rho : Integrable (fun x => thV x * (1 + max (-x) 0) ^ 2) := by
  have hcont : Continuous (fun x => thV x * (1 + max (-x) 0) ^ 2) := by
    have := continuous_thV; fun_prop
  have hneg : IntegrableOn (fun x => thV x * (1 + max (-x) 0) ^ 2) (Iic 0) := by
    refine (integral_V_theta_sq_absD.1.const_mul 8).integrableOn.mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx' : x ≤ 0 := hx
    have h1 := one_add_half_abs_le_theta hx'
    have h2 := half_le_absD hx'
    have hV := thV_pos x
    have hm : max (-x) 0 = |x| := by rw [abs_of_nonpos hx', max_eq_left (by linarith)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hm]
    have hθ : 1 + |x| ≤ 2 * innerTheta x := by linarith [abs_nonneg x]
    have hsq : (1 + |x|) ^ 2 ≤ 4 * innerTheta x ^ 2 := by
      have := abs_nonneg x; nlinarith
    calc thV x * (1 + |x|) ^ 2 ≤ thV x * (4 * innerTheta x ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hV.le
      _ ≤ thV x * (4 * innerTheta x ^ 2) * (2 * absD x) := by
          have : 0 ≤ thV x * (4 * innerTheta x ^ 2) := by positivity
          nlinarith
      _ = 8 * (thV x * innerTheta x ^ 2 * absD x) := by ring
  have hpos : IntegrableOn (fun x => thV x * (1 + max (-x) 0) ^ 2) (Ioi 0) := by
    refine IntegrableOn.congr_fun integrable_thV.integrableOn (fun x hx => ?_) measurableSet_Ioi
    have hx' : 0 < x := hx
    show thV x = thV x * (1 + max (-x) 0) ^ 2
    rw [max_eq_right (by linarith)]; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- **`S₀` is Hilbert–Schmidt**: `∫∫ S₀(x,y)² dx dy < ∞` (from `R₀ ≤ 3ρ(x)ρ(y)` and
`∫ Vρ² < ∞`). This is the input for the compactness of `S₀` in the paper. -/
theorem S0_hilbertSchmidt :
    Integrable (fun p : ℝ × ℝ => S0 p.1 p.2 ^ 2) (volume.prod volume) := by
  have hm := integrable_thV_rho
  refine ((hm.mul_prod hm).const_mul 9).mono' ((continuous_S0.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  obtain ⟨x, y⟩ := p
  show ‖S0 x y ^ 2‖ ≤ 9 * (thV x * (1 + max (-x) 0) ^ 2 * (thV y * (1 + max (-y) 0) ^ 2))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold S0
  have h1 := R0_le_rho x y
  have h2 := (R0_pos x y).le
  have e : (√(thV x) * R0 x y * √(thV y)) ^ 2 = thV x * thV y * R0 x y ^ 2 := by
    calc _ = (√(thV x) * √(thV x)) * (√(thV y) * √(thV y)) * R0 x y ^ 2 := by ring
      _ = _ := by rw [sqrt_thV_mul_self, sqrt_thV_mul_self]
  rw [e]
  have hR2 : R0 x y ^ 2 ≤ (3 * (1 + max (-x) 0) * (1 + max (-y) 0)) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  have hV := (thV_pos x).le
  have hW := (thV_pos y).le
  calc thV x * thV y * R0 x y ^ 2
      ≤ thV x * thV y * (3 * (1 + max (-x) 0) * (1 + max (-y) 0)) ^ 2 :=
        mul_le_mul_of_nonneg_left hR2 (mul_nonneg hV hW)
    _ = 9 * (thV x * (1 + max (-x) 0) ^ 2 * (thV y * (1 + max (-y) 0) ^ 2)) := by ring

/-! ### Simplicity of the eigenvalue one, and `-1` is not an eigenvalue -/

/-- One row of the Schur majorant: `∫ k(x,y) e(y) g(x)²/e(x) dy = g(x)²`. -/
lemma schur_row_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k : α → α → ℝ} {e : α → ℝ} (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x)) (g : α → ℝ)
    (x : α) :
    ∫⁻ y, ENNReal.ofReal (k x y * e y * (g x ^ 2 / e x)) ∂μ = ENNReal.ofReal (g x ^ 2) := by
  have hx := hepos x
  have e1 : ∀ y, ENNReal.ofReal (k x y * e y * (g x ^ 2 / e x)) =
      ENNReal.ofReal (g x ^ 2 / e x) * ENNReal.ofReal (k x y * e y) := by
    intro y
    rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hx.le)]
    congr 1; ring
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heig x,
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hx.le)]
  congr 1
  field_simp

/-- The defect in the elementary inequality of the Schur test. -/
lemma schur_pointwise {k gx gy ex ey : ℝ} (hk : 0 ≤ k) (hx : 0 < ex) (hy : 0 < ey) :
    k * ey * (gx ^ 2 / ex) + k * ex * (gy ^ 2 / ey) - 2 * |gx * k * gy| =
      k * (|gx| * ey - |gy| * ex) ^ 2 / (ex * ey) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have h1 : gx ^ 2 = |gx| ^ 2 := (sq_abs _).symm
  have h2 : gy ^ 2 = |gy| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  field_simp
  ring

/-- **Equality in the Schur test.** Let `k > 0` be a symmetric kernel with
`∫ k(x,y) e(y) dy = e(x)` and `e > 0`. If `g ∈ L²` (real) satisfies `∫ k(x,y) g(y) dy = λ g(x)`
for almost every `x`, with `λ = ±1`, then `g = c e` almost everywhere, and `λ = 1` unless `g = 0`
almost everywhere. So `1` is a simple eigenvalue (eigenvector `e`) and `-1` is not an eigenvalue.

The proof follows the paper: equality in `|⟨g,Sg⟩| ≤ ∫∫ k|g||g| ≤ ‖g‖²` forces, by strict
positivity of `k`, first `|g(x)|e(y) = |g(y)|e(x)` (so `|g|/e` is constant) and then
`|g(x)||g(y)| = λ g(x)g(y)` almost everywhere on the product (so `g` has constant sign, and
`λ = 1`). -/
theorem schur_eigen_simple {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (hμ : μ ≠ 0) {k : α → α → ℝ} {e : α → ℝ} (hk : Measurable (Function.uncurry k))
    (hkpos : ∀ x y, 0 < k x y) (hsymm : ∀ x y, k x y = k y x)
    (he : Measurable e) (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x))
    {g : α → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2) μ)
    {lam : ℝ} (hlam : lam = 1 ∨ lam = -1)
    (heq : ∀ᵐ x ∂μ, ∫ y, k x y * g y ∂μ = lam * g x) :
    (∃ c : ℝ, g =ᵐ[μ] fun x => c * e x) ∧ (¬ g =ᵐ[μ] 0 → lam = 1) := by
  have hk0 : ∀ x y, 0 ≤ k x y := fun x y => (hkpos x y).le
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  have hkm : Measurable (fun p : α × α => k p.1 p.2) := hk
  obtain ⟨hFI, hAbs_le, -⟩ := schur_quadratic_abs_le hk hk0 hsymm he hepos heig hg hg2
  set G := ∫ x, g x ^ 2 ∂μ with hG
  set F : α × α → ℝ := fun p => g p.1 * k p.1 p.2 * g p.2 with hF
  -- `∫∫ F = λ ‖g‖²`
  have hFval : ∫ p, F p ∂(μ.prod μ) = lam * G := by
    rw [integral_prod _ hFI]
    have : ∀ᵐ x ∂μ, ∫ y, F (x, y) ∂μ = lam * g x ^ 2 := by
      filter_upwards [heq] with x hx
      have e1 : (fun y => F (x, y)) = fun y => g x * (k x y * g y) := by
        funext y; simp only [hF]; ring
      rw [e1, MeasureTheory.integral_const_mul, hx]; ring
    rw [integral_congr_ae this, MeasureTheory.integral_const_mul]
  have hAbsI : Integrable (fun p => |F p|) (μ.prod μ) := hFI.abs
  have hlam2 : lam * lam = 1 := by rcases hlam with h | h <;> subst h <;> norm_num
  -- `P = |F| - λF ≥ 0` has integral `0`
  have hP0 : ∀ p, 0 ≤ |F p| - lam * F p := by
    intro p
    rcases hlam with h | h <;> subst h
    · linarith [le_abs_self (F p)]
    · linarith [neg_abs_le (F p)]
  have hPI : Integrable (fun p => |F p| - lam * F p) (μ.prod μ) := hAbsI.sub (hFI.const_mul lam)
  have hPeq : ∫ p, (|F p| - lam * F p) ∂(μ.prod μ) = ∫ p, |F p| ∂(μ.prod μ) - G := by
    rw [integral_sub hAbsI (hFI.const_mul lam), MeasureTheory.integral_const_mul, hFval,
      ← mul_assoc, hlam2, one_mul]
  have hPnn : 0 ≤ ∫ p, (|F p| - lam * F p) ∂(μ.prod μ) := integral_nonneg hP0
  have hAbsval : ∫ p, |F p| ∂(μ.prod μ) = G := by linarith
  have hPae := (integral_eq_zero_iff_of_nonneg (fun p => hP0 p) hPI).mp (by linarith)
  -- the Schur majorant `T(x,y) = k(x,y) e(y) g(x)²/e(x)` has integral `‖g‖²`
  set T : α × α → ℝ := fun p => k p.1 p.2 * e p.2 * (g p.1 ^ 2 / e p.1) with hTdef
  have hTm : Measurable T := (hkm.mul (he.comp measurable_snd)).mul
    (((hg.comp measurable_fst).pow_const 2).div (he.comp measurable_fst))
  have hT0 : ∀ p, 0 ≤ T p := fun p =>
    mul_nonneg (mul_nonneg (hk0 _ _) (hepos _).le) (div_nonneg (sq_nonneg _) (hepos _).le)
  have hTlin : ∫⁻ p, ENNReal.ofReal (T p) ∂(μ.prod μ) = ENNReal.ofReal G := by
    rw [lintegral_prod _ hTm.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun x => sq_nonneg (g x))]
    exact lintegral_congr fun x => schur_row_lintegral hepos heig g x
  have hTI : Integrable T (μ.prod μ) :=
    ⟨hTm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hT0)).mpr
      (by rw [hTlin]; exact ENNReal.ofReal_lt_top)⟩
  have hG0 : 0 ≤ G := integral_nonneg fun x => sq_nonneg _
  have hTval : ∫ p, T p ∂(μ.prod μ) = G := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hT0) hTm.aestronglyMeasurable,
      hTlin, ENNReal.toReal_ofReal hG0]
  have hTsI : Integrable (fun p => T p.swap) (μ.prod μ) := hTI.swap
  have hTsval : ∫ p, T p.swap ∂(μ.prod μ) = G := by rw [integral_prod_swap]; exact hTval
  -- `D = T + T∘swap - 2|F| ≥ 0` has integral `0`
  have hDform : ∀ x y, T (x, y) + T (x, y).swap - 2 * |F (x, y)| =
      k x y * (|g x| * e y - |g y| * e x) ^ 2 / (e x * e y) := by
    intro x y
    simp only [hTdef, hF, Prod.swap_prod_mk]
    rw [hsymm y x]
    exact schur_pointwise (hk0 x y) (hepos x) (hepos y)
  have hD0 : ∀ p, 0 ≤ T p + T p.swap - 2 * |F p| := by
    rintro ⟨x, y⟩
    rw [hDform]
    exact div_nonneg (mul_nonneg (hk0 x y) (sq_nonneg _)) (mul_pos (hepos x) (hepos y)).le
  have hTTI : Integrable (fun p => T p + T p.swap) (μ.prod μ) := hTI.add hTsI
  have hDI : Integrable (fun p => T p + T p.swap - 2 * |F p|) (μ.prod μ) :=
    hTTI.sub (hAbsI.const_mul 2)
  have hDval : ∫ p, (T p + T p.swap - 2 * |F p|) ∂(μ.prod μ) = 0 := by
    rw [integral_sub hTTI (hAbsI.const_mul 2), integral_add hTI hTsI,
      MeasureTheory.integral_const_mul, hTval, hTsval, hAbsval]
    ring
  have hDae := (integral_eq_zero_iff_of_nonneg (fun p => hD0 p) hDI).mp hDval
  -- `|g(x)| e(y) = |g(y)| e(x)` almost everywhere
  have hratio : ∀ᵐ p ∂(μ.prod μ), |g p.1| * e p.2 = |g p.2| * e p.1 := by
    filter_upwards [hDae] with p hp
    obtain ⟨x, y⟩ := p
    have hp' : T (x, y) + T (x, y).swap - 2 * |F (x, y)| = 0 := hp
    rw [hDform] at hp'
    show |g x| * e y = |g y| * e x
    rcases div_eq_zero_iff.mp hp' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hkpos x y).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
    · exact absurd h (mul_pos (hepos x) (hepos y)).ne'
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hratio).exists
  set c := |g x₀| / e x₀ with hc
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) (hepos x₀).le
  have habs : ∀ᵐ y ∂μ, |g y| = c * e y := by
    filter_upwards [hx₀] with y hy
    have hy' : |g x₀| * e y = |g y| * e x₀ := hy
    rw [hc, div_mul_eq_mul_div, eq_div_iff (hepos x₀).ne']
    linarith
  -- `|g(x)||g(y)| = λ g(x) g(y)` almost everywhere
  have hsign : ∀ᵐ p ∂(μ.prod μ), |g p.1| * |g p.2| = lam * (g p.1 * g p.2) := by
    filter_upwards [hPae] with p hp
    obtain ⟨x, y⟩ := p
    have hp' : |F (x, y)| - lam * F (x, y) = 0 := hp
    simp only [hF] at hp'
    rw [abs_mul, abs_mul, abs_of_pos (hkpos x y)] at hp'
    have h2 : k x y * (|g x| * |g y| - lam * (g x * g y)) = 0 := by linear_combination hp'
    show |g x| * |g y| = lam * (g x * g y)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (hkpos x y).ne'
    · linarith
  have hsign2 := Measure.ae_ae_of_ae_prod hsign
  by_cases hcz : c = 0
  · have hg0 : g =ᵐ[μ] 0 := by
      filter_upwards [habs] with y hy
      rw [hcz, zero_mul, abs_eq_zero] at hy
      exact hy
    refine ⟨⟨0, ?_⟩, fun h => absurd hg0 h⟩
    filter_upwards [hg0] with y hy
    rw [hy]; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcz)
  have hgpos : ∀ᵐ y ∂μ, 0 < |g y| := by
    filter_upwards [habs] with y hy
    rw [hy]; exact mul_pos hcpos (hepos y)
  obtain ⟨x₁, hx₁s, hx₁p⟩ := (hsign2.and hgpos).exists
  have hgx : g x₁ ≠ 0 := abs_pos.mp hx₁p
  rcases hlam with hl | hl
  · -- `λ = 1`: `g` has the sign of `g(x₁)`
    refine ⟨⟨g x₁ / |g x₁| * c, ?_⟩, fun _ => hl⟩
    filter_upwards [hx₁s, habs] with y hy1 hy2
    have hy1' : |g x₁| * |g y| = lam * (g x₁ * g y) := hy1
    rw [hl] at hy1'
    have e2 := abs_mul_abs_self (g x₁)
    have key : |g x₁| * (|g x₁| * g y - g x₁ * |g y|) = 0 := by
      linear_combination g y * e2 + (-g x₁) * hy1'
    have key2 : |g x₁| * g y = g x₁ * |g y| := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h hx₁p.ne'
      · linarith
    rw [mul_assoc, ← hy2, div_mul_eq_mul_div, eq_div_iff hx₁p.ne']
    linarith
  · -- `λ = -1` is impossible
    exfalso
    have hneg : ∀ᵐ y ∂μ, g x₁ * g y < 0 := by
      filter_upwards [hx₁s, hgpos] with y hy1 hy2
      have hy1' : |g x₁| * |g y| = lam * (g x₁ * g y) := hy1
      rw [hl] at hy1'
      have := mul_pos hx₁p hy2
      linarith
    obtain ⟨y₁, hy₁n, hy₁s⟩ := (hneg.and hsign2).exists
    have hy₁p : 0 < |g y₁| := abs_pos.mpr (fun h => by rw [h, mul_zero] at hy₁n; exact lt_irrefl _ hy₁n)
    have hneg2 : ∀ᵐ z ∂μ, g y₁ * g z < 0 := by
      filter_upwards [hy₁s, hgpos] with z hz1 hz2
      have hz1' : |g y₁| * |g z| = lam * (g y₁ * g z) := hz1
      rw [hl] at hz1'
      have := mul_pos hy₁p hz2
      linarith
    obtain ⟨z₁, hz₁a, hz₁b⟩ := (hneg.and hneg2).exists
    have h1 := mul_pos_of_neg_of_neg hz₁a hz₁b
    have h2 : g x₁ * g z₁ * (g y₁ * g z₁) = g z₁ ^ 2 * (g x₁ * g y₁) := by ring
    have h3 : g z₁ ^ 2 * (g x₁ * g y₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy₁n.le
    linarith

lemma volume_real_ne_zero : (volume : Measure ℝ) ≠ 0 := by
  intro h
  have := Real.volume_Icc (a := 0) (b := 1)
  rw [h] at this
  simp at this

/-- **`1` is a simple eigenvalue of `S₀` and `-1` is not an eigenvalue** (real `L²`): if
`∫ S₀(x,y) g(y) dy = λ g(x)` a.e. with `∫ g² < ∞` and `λ = ±1`, then `g` is a multiple of `e`
almost everywhere, and `λ = 1` unless `g = 0`. Together with `S0_eVec` this is the spectral
statement of the lemma at the unit circle (for the real operator). -/
theorem S0_eigen_simple {g : ℝ → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2))
    {lam : ℝ} (hlam : lam = 1 ∨ lam = -1) (heq : ∀ᵐ x, ∫ y, S0 x y * g y = lam * g x) :
    (∃ c : ℝ, g =ᵐ[volume] fun x => c * eVec x) ∧ (¬ g =ᵐ[volume] 0 → lam = 1) :=
  schur_eigen_simple volume_real_ne_zero measurable_S0 S0_pos S0_symm continuous_eVec.measurable
    eVec_pos S0_lintegral_eig hg hg2 hlam heq

/-! ### The Schur test for the operator norm: `‖S₀‖ = 1` -/

lemma ennreal_rpow_half_sq (a : ENNReal) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Schur test, operator form.** Under the hypotheses of `schur_quadratic_le`,
`∫ (∫ k(x,y)|g(y)| dy)² dx ≤ ∫ g²`. Pointwise Cauchy–Schwarz gives
`(∫ k(x,·)|g|)² ≤ e(x) ∫ k(x,y) g(y)²/e(y) dy`, and integrating in `x` (using the symmetry and
the eigen-identity) returns `∫ g²`. -/
theorem schur_operator_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → α → ℝ} {e : α → ℝ} (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    (he : Measurable e) (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x))
    {g : α → ℝ} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ) ^ 2 ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  have hkm : Measurable (fun p : α × α => k p.1 p.2) := hk
  have hCS : ∀ x, (∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ) ^ 2 ≤
      ENNReal.ofReal (e x) * ∫⁻ y, ENNReal.ofReal (k x y * (g y ^ 2 / e y)) ∂μ := by
    intro x
    have hkx : Measurable (fun y => k x y) := hk.of_uncurry_left
    set f₁ : α → ENNReal := fun y => ENNReal.ofReal (√(k x y * e y)) with hf₁
    set f₂ : α → ENNReal := fun y => ENNReal.ofReal (√(k x y / e y) * |g y|) with hf₂
    have hf₁m : Measurable f₁ := ((hkx.mul he).sqrt).ennreal_ofReal
    have hf₂m : Measurable f₂ :=
      (((hkx.div he).sqrt).mul (continuous_abs.measurable.comp hg)).ennreal_ofReal
    have hprod : ∀ y, (f₁ * f₂) y = ENNReal.ofReal (k x y * |g y|) := by
      intro y
      have hy := hepos y
      have hk' := hk0 x y
      simp only [Pi.mul_apply, hf₁, hf₂]
      rw [← ENNReal.ofReal_mul (sqrt_nonneg _), ← mul_assoc,
        ← sqrt_mul (mul_nonneg hk' hy.le)]
      congr 1
      have : k x y * e y * (k x y / e y) = k x y ^ 2 := by field_simp
      rw [this, sqrt_sq hk']
    have hp1 : ∀ y, f₁ y ^ (2 : ℝ) = ENNReal.ofReal (k x y * e y) := by
      intro y
      simp only [hf₁]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sqrt_nonneg _),
        sq_sqrt (mul_nonneg (hk0 x y) (hepos y).le)]
    have hp2 : ∀ y, f₂ y ^ (2 : ℝ) = ENNReal.ofReal (k x y * (g y ^ 2 / e y)) := by
      intro y
      simp only [hf₂]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)),
        mul_pow, sq_sqrt (div_nonneg (hk0 x y) (hepos y).le), sq_abs]
      congr 1; ring
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hf₁m.aemeasurable hf₂m.aemeasurable
    have e1 : ∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ = ∫⁻ a, (f₁ * f₂) a ∂μ :=
      lintegral_congr fun y => (hprod y).symm
    have e2 : ∫⁻ a, f₁ a ^ (2 : ℝ) ∂μ = ENNReal.ofReal (e x) := by
      rw [lintegral_congr hp1]; exact heig x
    have e3 : ∫⁻ a, f₂ a ^ (2 : ℝ) ∂μ = ∫⁻ y, ENNReal.ofReal (k x y * (g y ^ 2 / e y)) ∂μ :=
      lintegral_congr hp2
    rw [e2, e3, ← e1] at hH
    calc (∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ) ^ 2
        ≤ (ENNReal.ofReal (e x) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ENNReal.ofReal (k x y * (g y ^ 2 / e y)) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ zero_le hH 2
      _ = ENNReal.ofReal (e x) * ∫⁻ y, ENNReal.ofReal (k x y * (g y ^ 2 / e y)) ∂μ := by
          rw [mul_pow, ennreal_rpow_half_sq, ennreal_rpow_half_sq]
  have hTm : Measurable (fun p : α × α => ENNReal.ofReal (k p.2 p.1 * e p.1 * (g p.2 ^ 2 / e p.2))) :=
    (((hkm.comp measurable_swap).mul (he.comp measurable_fst)).mul
      (((hg.comp measurable_snd).pow_const 2).div (he.comp measurable_snd))).ennreal_ofReal
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (e x) * ∫⁻ y, ENNReal.ofReal (k x y * (g y ^ 2 / e y)) ∂μ ∂μ :=
        lintegral_mono hCS
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k y x * e x * (g y ^ 2 / e y)) ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (hepos x).le, hsymm y x]
        congr 1; ring
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (k y x * e x * (g y ^ 2 / e y)) ∂μ ∂μ :=
        lintegral_lintegral_swap hTm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂μ :=
        lintegral_congr fun y => schur_row_lintegral hepos heig g y

/-- **The operator bound** (Bochner form): `x ↦ (∫ k(x,y) g(y) dy)²` is integrable and
`∫ (∫ k(x,y) g(y) dy)² dx ≤ ∫ g²`. -/
theorem schur_operator_bochner {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → α → ℝ} {e : α → ℝ} (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    (he : Measurable e) (hepos : ∀ x, 0 < e x)
    (heig : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y * e y) ∂μ = ENNReal.ofReal (e x))
    {g : α → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (∫ y, k x y * g y ∂μ) ^ 2) μ ∧
      ∫ x, (∫ y, k x y * g y ∂μ) ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
  have hS := schur_operator_le hk hk0 hsymm he hepos heig hg
  have hkm : Measurable (fun p : α × α => k p.1 p.2) := hk
  have hSM : StronglyMeasurable (fun x => ∫ y, k x y * g y ∂μ) :=
    StronglyMeasurable.integral_prod_right (f := fun x y => k x y * g y)
      ((hkm.mul (hg.comp measurable_snd)).stronglyMeasurable)
  have hm : Measurable (fun x => (∫ y, k x y * g y ∂μ) ^ 2) := hSM.measurable.pow_const 2
  have hpt : ∀ x, ENNReal.ofReal ((∫ y, k x y * g y ∂μ) ^ 2) ≤
      (∫⁻ y, ENNReal.ofReal (k x y * |g y|) ∂μ) ^ 2 := by
    intro x
    have h1 := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun y => k x y * g y)
    have h2 : ∀ y, ‖k x y * g y‖ₑ = ENNReal.ofReal (k x y * |g y|) := by
      intro y; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hk0 x y)]
    rw [lintegral_congr h2, Real.eNorm_eq_ofReal_abs] at h1
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    exact pow_le_pow_left₀ zero_le h1 2
  have hlin : ∫⁻ x, ENNReal.ofReal ((∫ y, k x y * g y ∂μ) ^ 2) ∂μ ≤
      ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun x => sq_nonneg (g x))]
    exact (lintegral_mono hpt).trans hS
  have hI : Integrable (fun x => (∫ y, k x y * g y ∂μ) ^ 2) μ :=
    ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr
        (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x => sq_nonneg _) hlin

/-- **`‖S₀ g‖₂ ≤ ‖g‖₂`** for every measurable `g` with `∫ g² < ∞`. -/
theorem S0_norm_le {g : ℝ → ℝ} (hg : Measurable g) (hg2 : Integrable (fun x => g x ^ 2)) :
    Integrable (fun x => (∫ y, S0 x y * g y) ^ 2) ∧
      ∫ x, (∫ y, S0 x y * g y) ^ 2 ≤ ∫ x, g x ^ 2 :=
  schur_operator_bochner measurable_S0 (fun x y => (S0_pos x y).le) S0_symm
    continuous_eVec.measurable eVec_pos S0_lintegral_eig hg hg2

/-- **The norm is one**: `‖S₀ e‖₂ = 1 = ‖e‖₂`. -/
theorem S0_norm_eVec : ∫ x, (∫ y, S0 x y * eVec y) ^ 2 = 1 := by
  simp_rw [show ∀ x, ∫ y, S0 x y * eVec y = eVec x from fun x => (S0_eVec x).2]
  exact eVec_normalized.2

end ThermoBlowup
