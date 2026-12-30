/-
# Time separation along slowly varying profile paths (Lemma `allpairv4:separation`)

> **Lemma `allpairv4:separation`.** Let `I` be an interval and let `a : I → [a₀, ∞)` be locally
> absolutely continuous. Fix `p > 0`, `k ≥ 0` and `C_v > 0`, and suppose almost everywhere that
> `|a'(t)| ≤ C_v a(t)^k p_*(a(t))^{-p}`. For `s, t ∈ I` put `T = |s - t|` and
> `A_{s,t} = max(a(s), a(t))`. If `|a(s) - a(t)| > 1`, then `T ≥ c p_*(A_{s,t})^p A_{s,t}^{-k}`.
> For each fixed `η, J, D > 0` and `d ≥ 0`, increasing the common lower threshold `a₀` if
> necessary gives `e^{-η a(s) T} (1 + A_{s,t})^d e^{D A_{s,t}} ≤ P(a(s))^{-J}` for every such
> separated pair. The constants and threshold are independent of the length of `I` and of the
> particular path.

Here `p_*(a) = P_b(a) = 2a e^{a/2} ∫_0^1 e^{-ay²/2} dy` is the explicit scale of the paper, and
`P(a) ≍ p_*(a)` is the maximum-defined scale; only the upper bound `P ≤ C_P p_*` is used.

* `time_gap`: the lower bound with the explicit constant `c = (2e^{1/2})^{-p}/C_v`.
* `absorption`: the absorption inequality, with a threshold `a₁` that depends only on
  `p, k, C_v, η, J, D, d, C_P` (the quantifiers put it before the interval and the path).

The proof is the paper's: the primitive `H(A) = ∫_{a₀}^A p_*(v)^p v^{-k} dv` satisfies
`|(H ∘ a)'| ≤ C_v` almost everywhere, `H ∘ a` is absolutely continuous (a Lipschitz function of an
absolutely continuous one), and `|H(a(t)) - H(a(s))| ≥ ∫_{A-1}^{A} p_*^p v^{-k}`, where the ratio
`p_*(A)/p_*(v) ≤ 2e^{1/2}` for `v ∈ [A-1, A]` replaces the bound on `∂_a log p_*`.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The explicit scale `p_*` -/

/-- `I(a) = ∫_0^1 e^{-ay²/2} dy`. -/
noncomputable def gaussI (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, exp (-(a * y ^ 2) / 2)

/-- **The explicit scale** `p_*(a) = P_b(a) = 2a e^{a/2} ∫_0^1 e^{-ay²/2} dy`. -/
noncomputable def pstar (a : ℝ) : ℝ := 2 * a * exp (a / 2) * gaussI a

lemma continuous_gaussI : Continuous gaussI := by
  unfold gaussI
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a y => exp (-(a * y ^ 2) / 2))
    (show Continuous (fun q : ℝ × ℝ => exp (-(q.1 * q.2 ^ 2) / 2)) by fun_prop) 0 1

lemma continuous_pstar : Continuous pstar := by
  have := continuous_gaussI
  unfold pstar; fun_prop

lemma intervalIntegrable_gauss (a c d : ℝ) :
    IntervalIntegrable (fun y => exp (-(a * y ^ 2) / 2)) volume c d :=
  (show Continuous (fun y : ℝ => exp (-(a * y ^ 2) / 2)) by fun_prop).intervalIntegrable _ _

/-- `I(a) ≥ e^{-|a|/2} > 0`. -/
lemma gaussI_ge_exp (a : ℝ) : exp (-|a| / 2) ≤ gaussI a := by
  unfold gaussI
  have h : ∫ y in (0 : ℝ)..1, exp (-|a| / 2) ≤ ∫ y in (0 : ℝ)..1, exp (-(a * y ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (by simp) (intervalIntegrable_gauss a 0 1)
    intro y hy
    apply exp_le_exp.mpr
    have h1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : a * y ^ 2 ≤ |a| := by
      calc a * y ^ 2 ≤ |a| * y ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) h2
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
        _ = |a| := mul_one _
    linarith
  simpa using h

lemma gaussI_pos (a : ℝ) : 0 < gaussI a := lt_of_lt_of_le (exp_pos _) (gaussI_ge_exp a)

lemma gaussI_le_one {a : ℝ} (ha : 0 ≤ a) : gaussI a ≤ 1 := by
  unfold gaussI
  have h : ∫ y in (0 : ℝ)..1, exp (-(a * y ^ 2) / 2) ≤ ∫ y in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_gauss a 0 1) (by simp)
    intro y _
    rw [exp_le_one_iff]
    have : 0 ≤ a * y ^ 2 := by positivity
    linarith
  simpa using h

/-- `I` is decreasing. -/
lemma gaussI_antitone {v A : ℝ} (hvA : v ≤ A) : gaussI A ≤ gaussI v := by
  unfold gaussI
  apply intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_gauss A 0 1)
    (intervalIntegrable_gauss v 0 1)
  intro y _
  apply exp_le_exp.mpr
  have : 0 ≤ y ^ 2 := sq_nonneg y
  nlinarith

/-- `I(A) ≥ e^{-1/2}/√A` for `A ≥ 1` (restrict to `[0, A^{-1/2}]`). -/
lemma gaussI_ge {A : ℝ} (hA : 1 ≤ A) : exp (-(1 / 2)) / √A ≤ gaussI A := by
  set y₀ := 1 / √A with hy₀
  have hsA : 1 ≤ √A := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hA
  have hy₀1 : y₀ ≤ 1 := by rw [hy₀, div_le_one (by positivity)]; exact hsA
  have hy₀0 : 0 ≤ y₀ := by positivity
  have hsplit : gaussI A = (∫ y in (0 : ℝ)..y₀, exp (-(A * y ^ 2) / 2)) +
      ∫ y in y₀..1, exp (-(A * y ^ 2) / 2) := by
    unfold gaussI
    rw [intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_gauss A 0 y₀)
      (intervalIntegrable_gauss A y₀ 1)]
  have h2 : 0 ≤ ∫ y in y₀..1, exp (-(A * y ^ 2) / 2) :=
    intervalIntegral.integral_nonneg hy₀1 (fun y _ => (exp_pos _).le)
  have hAy : A * y₀ ^ 2 = 1 := by
    rw [hy₀, div_pow, sq_sqrt (by linarith)]; field_simp
  have h1 : ∫ y in (0 : ℝ)..y₀, exp (-(1 / 2)) ≤ ∫ y in (0 : ℝ)..y₀, exp (-(A * y ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on hy₀0 (by simp) (intervalIntegrable_gauss A 0 y₀)
    intro y hy
    apply exp_le_exp.mpr
    have hyy : y ^ 2 ≤ y₀ ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    have : A * y ^ 2 ≤ A * y₀ ^ 2 := mul_le_mul_of_nonneg_left hyy (by linarith)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [hsplit]
  calc exp (-(1 / 2)) / √A = y₀ * exp (-(1 / 2)) := by rw [hy₀]; ring
    _ ≤ _ := by linarith

lemma pstar_pos {a : ℝ} (ha : 0 < a) : 0 < pstar a :=
  mul_pos (mul_pos (mul_pos two_pos ha) (exp_pos _)) (gaussI_pos a)

/-- `p_*(a) ≤ 2a e^{a/2}`. -/
lemma pstar_le {a : ℝ} (ha : 0 ≤ a) : pstar a ≤ 2 * a * exp (a / 2) := by
  unfold pstar
  have h0 : 0 ≤ 2 * a * exp (a / 2) := by positivity
  calc 2 * a * exp (a / 2) * gaussI a ≤ 2 * a * exp (a / 2) * 1 :=
        mul_le_mul_of_nonneg_left (gaussI_le_one ha) h0
    _ = _ := by ring

/-- `p_*(A) ≥ e^{A/2}` for `A ≥ 1` (indeed `p_*(A) ≥ 2e^{-1/2}√A e^{A/2}`). -/
lemma exp_half_le_pstar {A : ℝ} (hA : 1 ≤ A) : exp (A / 2) ≤ pstar A := by
  have hI := gaussI_ge hA
  have hsA : 1 ≤ √A := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hA
  have he : 1 / 2 ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2) : ℝ)]
  have hsq : √A * √A = A := mul_self_sqrt (by linarith)
  have hkey : 1 ≤ 2 * A * (exp (-(1 / 2)) / √A) := by
    have e1 : 2 * A * (exp (-(1 / 2)) / √A) = 2 * √A * exp (-(1 / 2)) := by
      have hs0 : √A ≠ 0 := by positivity
      calc 2 * A * (exp (-(1 / 2)) / √A) = 2 * (√A * √A) * (exp (-(1 / 2)) / √A) := by rw [hsq]
        _ = 2 * √A * exp (-(1 / 2)) * (√A / √A) := by ring
        _ = 2 * √A * exp (-(1 / 2)) := by rw [div_self hs0, mul_one]
    rw [e1]; nlinarith
  unfold pstar
  calc exp (A / 2) = exp (A / 2) * 1 := (mul_one _).symm
    _ ≤ exp (A / 2) * (2 * A * (exp (-(1 / 2)) / √A)) :=
        mul_le_mul_of_nonneg_left hkey (exp_pos _).le
    _ = 2 * A * exp (A / 2) * (exp (-(1 / 2)) / √A) := by ring
    _ ≤ 2 * A * exp (A / 2) * gaussI A :=
        mul_le_mul_of_nonneg_left hI (by have := exp_pos (A / 2); positivity)

/-- **The ratio of `p_*` over a unit interval**: `p_*(A) ≤ 2e^{1/2} p_*(v)` for
`1 ≤ v ≤ A ≤ v + 1` (this replaces `0 < ∂_a log p_* ≤ 1/2 + 1/a`). -/
lemma pstar_ratio {v A : ℝ} (hv : 1 ≤ v) (hvA : v ≤ A) (hAv : A ≤ v + 1) :
    pstar A ≤ 2 * exp (1 / 2) * pstar v := by
  unfold pstar
  have hI := gaussI_antitone hvA
  have hI0 : 0 ≤ gaussI A := (gaussI_pos A).le
  have he : exp (A / 2) ≤ exp (v / 2) * exp (1 / 2) := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have h1 : 2 * A * exp (A / 2) ≤ 2 * (2 * v) * (exp (v / 2) * exp (1 / 2)) :=
    mul_le_mul (by linarith) he (exp_pos _).le (by positivity)
  calc 2 * A * exp (A / 2) * gaussI A
      ≤ 2 * (2 * v) * (exp (v / 2) * exp (1 / 2)) * gaussI v :=
        mul_le_mul h1 hI hI0 (by positivity)
    _ = 2 * exp (1 / 2) * (2 * v * exp (v / 2) * gaussI v) := by ring

/-! ### The primitive `H(A) = ∫_{a₀}^A p_*(v)^p v^{-k} dv` -/

/-- The density `φ(v) = p_*(v)^p v^{-k}`. -/
noncomputable def sepDensity (p k v : ℝ) : ℝ := pstar v ^ p * v ^ (-k)

/-- `H(A) = ∫_{a₀}^A p_*(v)^p v^{-k} dv`. -/
noncomputable def sepH (p k a₀ x : ℝ) : ℝ := ∫ v in a₀..x, sepDensity p k v

lemma continuousAt_sepDensity {p k v : ℝ} (hv : 0 < v) : ContinuousAt (sepDensity p k) v :=
  ((continuous_pstar.continuousAt).rpow_const (Or.inl (pstar_pos hv).ne')).mul
    (Real.continuousAt_rpow_const v (-k) (Or.inl hv.ne'))

lemma continuousOn_sepDensity {p k : ℝ} : ContinuousOn (sepDensity p k) (Ioi 0) :=
  fun _ hv => (continuousAt_sepDensity hv).continuousWithinAt

lemma sepDensity_nonneg {p k v : ℝ} (hv : 0 < v) : 0 ≤ sepDensity p k v :=
  mul_nonneg (rpow_nonneg (pstar_pos hv).le _) (rpow_nonneg hv.le _)

/-- `φ(v) · v^k p_*(v)^{-p} = 1`: this is why `|(H ∘ a)'| ≤ C_v`. -/
lemma sepDensity_mul_speed {p k v : ℝ} (hv : 0 < v) :
    sepDensity p k v * (v ^ k * pstar v ^ (-p)) = 1 := by
  unfold sepDensity
  have h1 : 0 < pstar v ^ p := rpow_pos_of_pos (pstar_pos hv) _
  have h2 : 0 < v ^ k := rpow_pos_of_pos hv _
  rw [rpow_neg hv.le, rpow_neg (pstar_pos hv).le]
  field_simp

lemma intervalIntegrable_sepDensity {p k c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntervalIntegrable (sepDensity p k) volume c d := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  have : 0 < v := by
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hv; linarith [hv.1]
    · rw [uIcc_of_ge h] at hv; linarith [hv.1]
  exact (continuousAt_sepDensity this).continuousWithinAt

lemma hasDerivAt_sepH {p k a₀ x : ℝ} (ha₀ : 0 < a₀) (hx : 0 < x) :
    HasDerivAt (sepH p k a₀) (sepDensity p k x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_sepDensity ha₀ hx)
    (continuousOn_sepDensity.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (continuousAt_sepDensity (p := p) (k := k) hx)
  exact h

/-- On a unit interval below `A`, `φ(v) ≥ (2e^{1/2})^{-p} p_*(A)^p A^{-k}`. -/
lemma sepDensity_ge {p k v A : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (hv : 1 ≤ v) (hvA : v ≤ A)
    (hAv : A ≤ v + 1) :
    (2 * exp (1 / 2)) ^ (-p) * (pstar A ^ p * A ^ (-k)) ≤ sepDensity p k v := by
  have hv0 : 0 < v := by linarith
  have hA0 : 0 < A := by linarith
  have hc : 0 < 2 * exp (1 / 2) := by positivity
  have hr := pstar_ratio hv hvA hAv
  have hpA := pstar_pos hA0
  have h1 : pstar A / (2 * exp (1 / 2)) ≤ pstar v := by
    rw [div_le_iff₀ hc]; linarith
  have h2 : (pstar A / (2 * exp (1 / 2))) ^ p ≤ pstar v ^ p :=
    rpow_le_rpow (div_nonneg hpA.le hc.le) h1 hp
  have h3 : (pstar A / (2 * exp (1 / 2))) ^ p = (2 * exp (1 / 2)) ^ (-p) * pstar A ^ p := by
    rw [div_rpow hpA.le hc.le, rpow_neg hc.le]; ring
  have h4 : A ^ (-k) ≤ v ^ (-k) := rpow_le_rpow_of_nonpos hv0 hvA (by linarith)
  unfold sepDensity
  calc (2 * exp (1 / 2)) ^ (-p) * (pstar A ^ p * A ^ (-k))
      = (pstar A / (2 * exp (1 / 2))) ^ p * A ^ (-k) := by rw [h3]; ring
    _ ≤ pstar v ^ p * v ^ (-k) :=
        mul_le_mul h2 h4 (rpow_nonneg hA0.le _) (rpow_nonneg (pstar_pos hv0).le _)

/-- `H(A) - H(m) ≥ (2e^{1/2})^{-p} p_*(A)^p A^{-k}` when `1 ≤ m ≤ A - 1`. -/
lemma sepH_sub_ge {p k a₀ m A : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (ha₀ : 0 < a₀) (hm : 1 ≤ m)
    (hmA : m + 1 ≤ A) :
    (2 * exp (1 / 2)) ^ (-p) * (pstar A ^ p * A ^ (-k)) ≤ sepH p k a₀ A - sepH p k a₀ m := by
  have hm0 : 0 < m := by linarith
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - 1 := by linarith
  unfold sepH
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_sepDensity ha₀ hA0)
    (intervalIntegrable_sepDensity ha₀ hm0)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_sepDensity hm0 hA1)
    (intervalIntegrable_sepDensity hA1 hA0)]
  have h1 : 0 ≤ ∫ v in m..(A - 1), sepDensity p k v :=
    intervalIntegral.integral_nonneg (by linarith) (fun v hv => sepDensity_nonneg (by linarith [hv.1]))
  have h2 : ∫ v in (A - 1)..A, (2 * exp (1 / 2)) ^ (-p) * (pstar A ^ p * A ^ (-k)) ≤
      ∫ v in (A - 1)..A, sepDensity p k v := by
    apply intervalIntegral.integral_mono_on (by linarith) (by simp)
      (intervalIntegrable_sepDensity hA1 hA0)
    intro v hv
    exact sepDensity_ge hp hk (by linarith [hv.1]) hv.2 (by linarith [hv.1])
  rw [intervalIntegral.integral_const, smul_eq_mul, show A - (A - 1) = 1 by ring, one_mul] at h2
  linarith

/-! ### The time gap -/

/-- **Lemma `allpairv4:separation`, time gap.** For a locally absolutely continuous path
`a : I → [a₀, ∞)` with `|a'| ≤ C_v a^k p_*(a)^{-p}` almost everywhere, every pair with
`|a(s) - a(t)| > 1` satisfies `|s - t| ≥ c p_*(A)^p A^{-k}`, `A = max(a(s), a(t))`, with
`c = (2e^{1/2})^{-p}/C_v`. The path need not be monotone. -/
theorem time_gap {p k Cv a₀ : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (ha₀ : 1 ≤ a₀)
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ → ℝ}
    (hac : ∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t)
    (hlow : ∀ t ∈ I, a₀ ≤ a t)
    (hspeed : ∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * pstar (a t) ^ (-p))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hsep : 1 < |a s - a t|) :
    (2 * exp (1 / 2)) ^ (-p) / Cv * (pstar (max (a s) (a t)) ^ p * max (a s) (a t) ^ (-k)) ≤
      |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · have h := this ht hs (by rwa [abs_sub_comm]) (le_of_not_ge hst)
    rwa [max_comm, abs_sub_comm] at h
  have ha₀' : 0 < a₀ := by linarith
  set A := max (a s) (a t) with hA
  set m := min (a s) (a t) with hm
  have hmA : m + 1 ≤ A := by
    rcases le_total (a s) (a t) with h | h
    · rw [hA, hm, max_eq_right h, min_eq_left h]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hsep; linarith
    · rw [hA, hm, max_eq_left h, min_eq_right h]
      rw [abs_of_nonneg (by linarith)] at hsep; linarith
  have hm1 : 1 ≤ m := le_trans ha₀ (le_min (hlow s hs) (hlow t ht))
  -- the primitive along the path
  set H := sepH p k a₀ with hHdef
  have hsub : uIcc s t ⊆ I := hI.uIcc_subset hs ht
  have hacst := hac s hs t ht
  obtain ⟨M, hM⟩ := hacst.exists_bound
  set M' := max M a₀ with hM'
  have hmaps : MapsTo a (uIcc s t) (Icc a₀ M') := by
    intro u hu
    refine ⟨hlow u (hsub hu), ?_⟩
    have := hM u hu
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) (le_trans this (le_max_left _ _))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := sepDensity p k)
    (s := Icc a₀ M') (fun v hv => (continuousAt_sepDensity (by linarith [hv.1])).continuousWithinAt)
  have hLip : LipschitzOnWith K.toNNReal H (Icc a₀ M') := by
    apply (convex_Icc a₀ M').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := sepDensity p k)
    · intro x hx
      exact (hasDerivAt_sepH ha₀' (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact le_max_of_le_left (hK x hx)
  have hHac : AbsolutelyContinuousOnInterval (H ∘ a) s t :=
    hLip.comp_absolutelyContinuousOnInterval hmaps hacst
  have hFTC := hHac.integral_deriv_eq_sub
  -- `|(H ∘ a)'| ≤ C_v` almost everywhere
  have hae : ∀ᵐ u, u ∈ Ioc s t → ‖deriv (H ∘ a) u‖ ≤ Cv := by
    filter_upwards [hspeed, hacst.ae_differentiableAt] with u h1 h2 hu
    have huI : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioc_subset_Icc_self hu
    have hau : 1 ≤ a u := le_trans ha₀ (hlow u (hsub huI))
    have hau0 : 0 < a u := by linarith
    have hd := ((hasDerivAt_sepH (p := p) (k := k) ha₀' hau0).comp u (h2 huI).hasDerivAt)
    rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sepDensity_nonneg hau0)]
    have hb := h1 (hsub huI)
    have hφ := sepDensity_mul_speed (p := p) (k := k) hau0
    have hφ0 := sepDensity_nonneg (p := p) (k := k) hau0
    calc sepDensity p k (a u) * |deriv a u|
        ≤ sepDensity p k (a u) * (Cv * a u ^ k * pstar (a u) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hb hφ0
      _ = Cv * (sepDensity p k (a u) * (a u ^ k * pstar (a u) ^ (-p))) := by ring
      _ = Cv := by rw [hφ, mul_one]
  have hupper : |H (a t) - H (a s)| ≤ Cv * (t - s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hst hae
      (intervalIntegrable_const (c := Cv))
    rw [hFTC, intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at h
    simp only [Function.comp_apply] at h
    linarith
  -- `|H(a(t)) - H(a(s))| ≥ H(A) - H(m)`
  have hlower : (2 * exp (1 / 2)) ^ (-p) * (pstar A ^ p * A ^ (-k)) ≤ |H (a t) - H (a s)| := by
    have h := sepH_sub_ge (a₀ := a₀) hp.le hk ha₀' hm1 hmA
    have e : |H (a t) - H (a s)| = |H A - H m| := by
      rcases le_total (a s) (a t) with hl | hl
      · rw [hA, hm, max_eq_right hl, min_eq_left hl]
      · rw [hA, hm, max_eq_left hl, min_eq_right hl, abs_sub_comm]
    rw [e]
    exact le_trans h (le_abs_self _)
  rw [abs_of_nonpos (by linarith : s - t ≤ 0), div_mul_eq_mul_div, div_le_iff₀ hCv]
  linarith

/-! ### Absorption of fixed scale losses -/

/-- **Lemma `allpairv4:separation`, absorption.** For fixed `η, J, D > 0`, `d ≥ 0` (and the
fixed `p, k, C_v` and comparison constant `C_P` in `P ≤ C_P p_*`), there is a threshold `a₁` such
that whenever the common lower bound satisfies `a₀ ≥ a₁`, every separated pair of every admissible
path on every interval obeys `e^{-η a(s) T} (1 + A)^d e^{D A} ≤ P(a(s))^{-J}`. -/
theorem absorption {p k Cv η J D d CP : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv)
    (hη : 0 < η) (hJ : 0 < J) (hD : 0 < D) (hd : 0 ≤ d) (hCP : 0 < CP) :
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ P : ℝ → ℝ,
      (∀ x, 1 ≤ x → 0 < P x ∧ P x ≤ CP * pstar x) →
      ∀ (I : Set ℝ) (a : ℝ → ℝ), I.OrdConnected →
        (∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * pstar (a t) ^ (-p)) →
        ∀ s ∈ I, ∀ t ∈ I, 1 < |a s - a t| →
          exp (-η * a s * |s - t|) * (1 + max (a s) (a t)) ^ d *
              exp (D * max (a s) (a t)) ≤ P (a s) ^ (-J) := by
  set c := (2 * exp (1 / 2)) ^ (-p) / Cv with hc
  have hc0 : 0 < c := div_pos (rpow_pos_of_pos (by positivity) _) hCv
  set K₁ := d + D + 3 * J / 2 with hK₁
  set K₀ := J * |log (2 * CP)| with hK₀
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- `e^{pA/2} / A^{k+1} → ∞`
  have htend := tendsto_exp_mul_div_rpow_atTop (k + 1) (p / 2) (by positivity)
  obtain ⟨A₁, hA₁⟩ := (htend.eventually_ge_atTop ((K₁ + K₀) / (η * c))).exists_forall_of_atTop
  refine ⟨max A₁ 1, le_max_right _ _, fun a₀ ha₀ P hP I a hI hac hlow hspeed s hs t ht hsep => ?_⟩
  have ha₀1 : 1 ≤ a₀ := le_trans (le_max_right _ _) ha₀
  set A := max (a s) (a t) with hA
  have hgap := time_gap hp hk hCv ha₀1 hI hac hlow hspeed hs ht hsep
  rw [← hA] at hgap
  have has : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := le_trans ha₀1 has
  have hAs : a s ≤ A := le_max_left _ _
  have hA_ge : a₀ + 1 ≤ A := by
    rcases le_total (a s) (a t) with h | h
    · rw [hA, max_eq_right h]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hsep; linarith
    · rw [hA, max_eq_left h]
      rw [abs_of_nonneg (by linarith)] at hsep; linarith [hlow t ht]
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hAA₁ : A₁ ≤ A := by linarith [le_max_left A₁ 1]
  -- `η a(s) T ≥ η c e^{pA/2} A^{-k} ≥ K₁ A + K₀`
  have hT0 : 0 ≤ |s - t| := abs_nonneg _
  have hpst : exp (p / 2 * A) ≤ pstar A ^ p := by
    have h1 := exp_half_le_pstar hA1
    calc exp (p / 2 * A) = exp (A / 2) ^ p := by rw [← exp_mul]; ring_nf
      _ ≤ pstar A ^ p := rpow_le_rpow (exp_pos _).le h1 hp.le
  have hAk : 0 < A ^ (-k) := rpow_pos_of_pos hA0 _
  have hgap2 : c * (exp (p / 2 * A) * A ^ (-k)) ≤ |s - t| := by
    refine le_trans ?_ hgap
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpst hAk.le) hc0.le
  have hbig : (K₁ + K₀) / (η * c) ≤ exp (p / 2 * A) / A ^ (k + 1) := hA₁ A hAA₁
  have hsplit : exp (p / 2 * A) * A ^ (-k) = A * (exp (p / 2 * A) / A ^ (k + 1)) := by
    rw [rpow_add hA0, rpow_one, rpow_neg hA0.le]
    field_simp
  have hmain : K₁ * A + K₀ ≤ η * a s * |s - t| := by
    have h1 : (K₁ + K₀) * A ≤ η * c * (exp (p / 2 * A) * A ^ (-k)) := by
      rw [hsplit]
      have hηc : 0 < η * c := mul_pos hη hc0
      rw [div_le_iff₀ hηc] at hbig
      nlinarith
    have h2 : η * c * (exp (p / 2 * A) * A ^ (-k)) ≤ η * |s - t| := by
      have := mul_le_mul_of_nonneg_left hgap2 hη.le
      linarith
    have h3 : η * |s - t| ≤ η * a s * |s - t| := by
      have : η * |s - t| * 1 ≤ η * |s - t| * a s :=
        mul_le_mul_of_nonneg_left has1 (mul_nonneg hη.le hT0)
      linarith
    nlinarith
  -- the losses
  obtain ⟨hP0, hPle⟩ := hP (a s) has1
  have hlogP : log (P (a s)) ≤ log (2 * CP) + 3 / 2 * A := by
    have h1 : log (P (a s)) ≤ log (CP * pstar (a s)) := log_le_log hP0 hPle
    have h2 : CP * pstar (a s) ≤ CP * (2 * a s * exp (a s / 2)) :=
      mul_le_mul_of_nonneg_left (pstar_le (by linarith)) hCP.le
    have h3 : log (CP * pstar (a s)) ≤ log (CP * (2 * a s * exp (a s / 2))) :=
      log_le_log (mul_pos hCP (pstar_pos (by linarith))) h2
    have h4 : log (CP * (2 * a s * exp (a s / 2))) = log (2 * CP) + log (a s) + a s / 2 := by
      rw [show CP * (2 * a s * exp (a s / 2)) = (2 * CP) * a s * exp (a s / 2) by ring,
        log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (by linarith), log_exp]
    have h5 : log (a s) ≤ a s := by
      have := log_le_sub_one_of_pos (by linarith : 0 < a s); linarith
    linarith
  have hlog1A : log (1 + A) ≤ A := by
    have := log_le_sub_one_of_pos (by linarith : 0 < 1 + A); linarith
  have hexp : d * log (1 + A) + D * A + J * log (P (a s)) ≤ η * a s * |s - t| := by
    have h1 : d * log (1 + A) ≤ d * A := mul_le_mul_of_nonneg_left hlog1A hd
    have h2 : J * log (P (a s)) ≤ J * |log (2 * CP)| + 3 * J / 2 * A := by
      have := mul_le_mul_of_nonneg_left hlogP hJ.le
      have h3 : J * log (2 * CP) ≤ J * |log (2 * CP)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hJ.le
      linarith
    have : K₁ * A + K₀ = d * A + D * A + (J * |log (2 * CP)| + 3 * J / 2 * A) := by
      rw [hK₁, hK₀]; ring
    linarith
  -- assemble in exponential form
  rw [rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + A), rpow_def_of_pos hP0, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  nlinarith

end ThermoBlowup
