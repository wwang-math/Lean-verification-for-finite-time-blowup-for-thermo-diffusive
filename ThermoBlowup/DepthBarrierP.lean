/-
# The depth barrier with parameters (Theorem `coldtrajv5:depth`)

The barrier of Theorem `coldtrajv5:depth` is `G(x) = ∫_x^ζ m̄(t)⁻¹∫_0^t[m̄(r) + r²]dr dt`,
`m̄ = e^{-āx²/2}` (`depthBarrier ā ζ x`, `ColdDepth.lean`). Along a chart trajectory both `ā` and
the endpoint `ζ` move. This file proves what the comparison argument needs about the dependence
on `(ā, ζ)`:

* the integrand `φ(α, t) = e^{αt²/2}∫_0^t(e^{-αr²/2} + r²)dr` (`depthPhi`), its parameter
  derivative `∂_αφ` (`depthPhiA`) with `0 ≤ ∂_αφ ≤ φ/2` on `[0, 1]`;
* `depthBarrier_curve_hasDerivAt`: along differentiable curves `α(s)`, `ζ(s)`,
  `d/ds G(α(s), ζ(s), x) = α'·∫_x^ζ∂_αφ + ζ'·φ(α, ζ)` (the two terms of
  `(coldtrajv5:Gtime)`), and joint continuity;
* evenness in `x`, monotonicity on `[0, ζ]`, `0 ≤ φ(α, ζ) ≤ 2e^{α/2}` for `ζ ≤ 1`;
* the comparison with the cold depth `d_a(x) − d_a(ζ) = ∫_x^ζ V_a` (`depth a ζ x`): for
  `a ≥ 1`, `a ≤ α ≤ a + 1` and `0 ≤ x ≤ ζ ≤ 1`,
  `depth a ζ x/(2a) ≤ G ≤ 3·depth a ζ x` (the content of `(coldtrajv5:Gcompare)`:
  `G_{0,a} ≤ G ≤ N(a)G_{0,a}`, `G_{0,a} = depth/(2a)`).
-/
import ThermoBlowup.ColdDepth
import ThermoBlowup.MovingIntegral
import ThermoBlowup.HeatGradient
import ThermoBlowup.ColdRegionBVP

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The integrand and its parameter derivative -/

/-- The integrand `φ(α, t) = e^{αt²/2}∫_0^t(e^{-αr²/2} + r²)dr` of the depth barrier. -/
noncomputable def depthPhi (α t : ℝ) : ℝ := expSq (α / 2) t * depthInner α t

/-- `∂_α` of the inner integral: `-∫_0^t(r²/2)e^{-αr²/2}dr`. -/
noncomputable def depthInnerA (α t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, -(r ^ 2 / 2) * gw α r

/-- `∂_αφ`. -/
noncomputable def depthPhiA (α t : ℝ) : ℝ :=
  t ^ 2 / 2 * expSq (α / 2) t * depthInner α t + expSq (α / 2) t * depthInnerA α t

lemma gw_hasDerivAt_param (α r : ℝ) :
    HasDerivAt (fun α => gw α r) (-(r ^ 2 / 2) * gw α r) α := by
  unfold gw
  have h : HasDerivAt (fun α : ℝ => -(α * r ^ 2) / 2) (-(r ^ 2 / 2)) α := by
    have h0 : HasDerivAt (fun α : ℝ => α * (-(r ^ 2) / 2)) (1 * (-(r ^ 2) / 2)) α :=
      (hasDerivAt_id' α).mul_const _
    refine (h0.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    beta_reduce
    ring
  refine h.exp.congr_deriv ?_
  ring

lemma continuous_gw2 : Continuous (fun p : ℝ × ℝ => gw p.1 p.2) := by
  unfold gw; fun_prop

lemma continuous_expSq2 : Continuous (fun p : ℝ × ℝ => expSq (p.1 / 2) p.2) := by
  unfold expSq; fun_prop

lemma expSq_hasDerivAt_param (α t : ℝ) :
    HasDerivAt (fun α => expSq (α / 2) t) (t ^ 2 / 2 * expSq (α / 2) t) α := by
  unfold expSq
  have h : HasDerivAt (fun α : ℝ => α / 2 * t ^ 2) (t ^ 2 / 2) α := by
    have h0 : HasDerivAt (fun α : ℝ => α * (t ^ 2 / 2)) (1 * (t ^ 2 / 2)) α :=
      (hasDerivAt_id' α).mul_const _
    refine (h0.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    beta_reduce
    ring
  refine h.exp.congr_deriv ?_
  ring

lemma depthInner_hasDerivAt_param (α t : ℝ) :
    HasDerivAt (fun α => depthInner α t) (depthInnerA α t) α := by
  have hf : Continuous (Function.uncurry fun (α r : ℝ) => gw α r + r ^ 2) :=
    (continuous_gw2.add (continuous_snd.pow 2) : Continuous fun p : ℝ × ℝ => gw p.1 p.2 + p.2 ^ 2)
  have hfs : Continuous (Function.uncurry fun (α r : ℝ) => -(r ^ 2 / 2) * gw α r) :=
    ((((continuous_snd.pow 2).div_const 2).neg).mul continuous_gw2 :
      Continuous fun p : ℝ × ℝ => -(p.2 ^ 2 / 2) * gw p.1 p.2)
  have h := moving_integral_hasDerivAt (f := fun α r => gw α r + r ^ 2)
    (fs := fun α r => -(r ^ 2 / 2) * gw α r) (ζ := fun _ => t) (s₀ := α) (ζ' := 0) hf hfs
    (fun α r => (gw_hasDerivAt_param α r).add_const _) (hasDerivAt_const α t)
  simpa [depthInner, depthInnerA] using h

lemma continuous_depthInner2 : Continuous (fun p : ℝ × ℝ => depthInner p.1 p.2) := by
  have hf : Continuous (Function.uncurry fun (α r : ℝ) => gw α r + r ^ 2) :=
    (continuous_gw2.add (continuous_snd.pow 2) : Continuous fun p : ℝ × ℝ => gw p.1 p.2 + p.2 ^ 2)
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) hf

lemma continuous_depthInnerA2 : Continuous (fun p : ℝ × ℝ => depthInnerA p.1 p.2) := by
  have hfs : Continuous (Function.uncurry fun (α r : ℝ) => -(r ^ 2 / 2) * gw α r) :=
    ((((continuous_snd.pow 2).div_const 2).neg).mul continuous_gw2 :
      Continuous fun p : ℝ × ℝ => -(p.2 ^ 2 / 2) * gw p.1 p.2)
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) hfs

lemma depthPhi_hasDerivAt_param (α t : ℝ) :
    HasDerivAt (fun α => depthPhi α t) (depthPhiA α t) α := by
  have h := (expSq_hasDerivAt_param α t).mul (depthInner_hasDerivAt_param α t)
  exact h

lemma continuous_depthPhi2 : Continuous (fun p : ℝ × ℝ => depthPhi p.1 p.2) :=
  continuous_expSq2.mul continuous_depthInner2

lemma continuous_depthPhiA2 : Continuous (fun p : ℝ × ℝ => depthPhiA p.1 p.2) :=
  ((((continuous_snd.pow 2).div_const 2).mul continuous_expSq2).mul continuous_depthInner2).add
    (continuous_expSq2.mul continuous_depthInnerA2)

lemma continuous_depthPhi (α : ℝ) : Continuous (depthPhi α) := by
  have h1 : Continuous fun t : ℝ => ((α, t) : ℝ × ℝ) := by fun_prop
  have h := continuous_depthPhi2.comp h1
  simpa [Function.comp_def] using h

lemma continuous_depthPhiA (α : ℝ) : Continuous (depthPhiA α) := by
  have h1 : Continuous fun t : ℝ => ((α, t) : ℝ × ℝ) := by fun_prop
  have h := continuous_depthPhiA2.comp h1
  simpa [Function.comp_def] using h

/-! ### The primitive in the endpoint -/

/-- `Ψ(α, y) = ∫_0^yφ(α, t)dt`, so that `G(α, ζ, x) = Ψ(α, ζ) − Ψ(α, x)`. -/
noncomputable def depthPsi (α y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, depthPhi α t

/-- `∂_αΨ`. -/
noncomputable def depthPsiA (α y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, depthPhiA α t

lemma depthPsi_hasDerivAt_param (α y : ℝ) :
    HasDerivAt (fun α => depthPsi α y) (depthPsiA α y) α := by
  have h := moving_integral_hasDerivAt (f := depthPhi) (fs := depthPhiA) (ζ := fun _ => y)
    (s₀ := α) (ζ' := 0) continuous_depthPhi2 continuous_depthPhiA2 depthPhi_hasDerivAt_param
    (hasDerivAt_const α y)
  simpa [depthPsi, depthPsiA] using h

lemma depthPsi_hasDerivAt_y (α y : ℝ) : HasDerivAt (depthPsi α) (depthPhi α y) y :=
  ((continuous_depthPhi α).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma continuous_depthPsi2 : Continuous (fun p : ℝ × ℝ => depthPsi p.1 p.2) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0)
    (continuous_depthPhi2 : Continuous (Function.uncurry depthPhi))

lemma continuous_depthPsiA2 : Continuous (fun p : ℝ × ℝ => depthPsiA p.1 p.2) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0)
    (continuous_depthPhiA2 : Continuous (Function.uncurry depthPhiA))

lemma depthBarrier_eq_psi (α ζ x : ℝ) : depthBarrier α ζ x = depthPsi α ζ - depthPsi α x := by
  unfold depthPsi
  rw [intervalIntegral.integral_interval_sub_left
    ((continuous_depthPhi α).intervalIntegrable _ _) ((continuous_depthPhi α).intervalIntegrable _ _)]
  rfl

lemma depthPsiA_sub (α ζ x : ℝ) :
    depthPsiA α ζ - depthPsiA α x = ∫ t in x..ζ, depthPhiA α t := by
  unfold depthPsiA
  rw [intervalIntegral.integral_interval_sub_left
    ((continuous_depthPhiA α).intervalIntegrable _ _)
    ((continuous_depthPhiA α).intervalIntegrable _ _)]

/-- **The barrier along a curve** (the two terms of `(coldtrajv5:Gtime)`): for differentiable
`α(s)`, `ζ(s)`, `d/ds G(α(s), ζ(s), x) = α'∫_x^ζ∂_αφ + ζ'φ(α, ζ)`. -/
theorem depthBarrier_curve_hasDerivAt {α ζ : ℝ → ℝ} {s α' ζ' : ℝ} (hα : HasDerivAt α α' s)
    (hζ : HasDerivAt ζ ζ' s) (x : ℝ) :
    HasDerivAt (fun s => depthBarrier (α s) (ζ s) x)
      (α' * (depthPsiA (α s) (ζ s) - depthPsiA (α s) x) + ζ' * depthPhi (α s) (ζ s)) s := by
  have hcA : ContinuousOn (Function.uncurry depthPsiA) univ := continuous_depthPsiA2.continuousOn
  have hcP : ContinuousOn (Function.uncurry depthPhi) univ := continuous_depthPhi2.continuousOn
  have h1 : HasDerivAt (fun r => depthPsi (α r) (ζ r))
      (depthPsiA (α s) (ζ s) * α' + depthPhi (α s) (ζ s) * ζ') s :=
    uncurry_comp_hasDerivAt (U := depthPsi) (Ut := depthPsiA) (Ux := depthPhi) (S := univ)
      isOpen_univ (fun p _ => depthPsi_hasDerivAt_param p.1 p.2)
      (fun p _ => depthPsi_hasDerivAt_y p.1 p.2) hcA hcP hα hζ (mem_univ _)
  have h2 : HasDerivAt (fun r => depthPsi (α r) x)
      (depthPsiA (α s) x * α' + depthPhi (α s) x * 0) s :=
    uncurry_comp_hasDerivAt (U := depthPsi) (Ut := depthPsiA) (Ux := depthPhi) (S := univ)
      (b := fun _ => x) isOpen_univ (fun p _ => depthPsi_hasDerivAt_param p.1 p.2)
      (fun p _ => depthPsi_hasDerivAt_y p.1 p.2) hcA hcP hα (hasDerivAt_const s x) (mem_univ _)
  have e : (fun s => depthBarrier (α s) (ζ s) x) =
      fun r => depthPsi (α r) (ζ r) - depthPsi (α r) x :=
    funext fun σ => depthBarrier_eq_psi _ _ _
  rw [e]
  refine (h1.fun_sub h2).congr_deriv ?_
  ring

/-- Joint continuity of the barrier in `(α, ζ, x)`. -/
lemma continuous_depthBarrier3 :
    Continuous (fun p : ℝ × ℝ × ℝ => depthBarrier p.1 p.2.1 p.2.2) := by
  have e : (fun p : ℝ × ℝ × ℝ => depthBarrier p.1 p.2.1 p.2.2) =
      fun p => depthPsi p.1 p.2.1 - depthPsi p.1 p.2.2 := funext fun p => depthBarrier_eq_psi _ _ _
  rw [e]
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ) := by fun_prop
  have a1 := continuous_depthPsi2.comp h1
  have a2 := continuous_depthPsi2.comp h2
  simp only [Function.comp_def] at a1 a2
  exact a1.sub a2

/-! ### Signs and sizes -/

lemma depthInner_nonneg' {α t : ℝ} (ht : 0 ≤ t) : 0 ≤ depthInner α t :=
  intervalIntegral.integral_nonneg ht fun r _ => add_nonneg (gw_pos α r).le (sq_nonneg r)

lemma depthPhi_nonneg {α t : ℝ} (ht : 0 ≤ t) : 0 ≤ depthPhi α t :=
  mul_nonneg (expSq_pos _ _).le (depthInner_nonneg' ht)

lemma depthPhiA_eq (α t : ℝ) : depthPhiA α t = expSq (α / 2) t *
    ∫ r in (0 : ℝ)..t, ((t ^ 2 - r ^ 2) / 2 * gw α r + t ^ 2 / 2 * r ^ 2) := by
  unfold depthPhiA depthInner depthInnerA
  have hg := continuous_gw α
  have h1 : IntervalIntegrable (fun r => gw α r + r ^ 2) volume 0 t :=
    (by fun_prop : Continuous fun r => gw α r + r ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r => -(r ^ 2 / 2) * gw α r) volume 0 t :=
    (by fun_prop : Continuous fun r => -(r ^ 2 / 2) * gw α r).intervalIntegrable _ _
  have e : (∫ r in (0 : ℝ)..t, ((t ^ 2 - r ^ 2) / 2 * gw α r + t ^ 2 / 2 * r ^ 2)) =
      t ^ 2 / 2 * (∫ r in (0 : ℝ)..t, (gw α r + r ^ 2)) +
        ∫ r in (0 : ℝ)..t, -(r ^ 2 / 2) * gw α r := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h1.const_mul _) h2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  rw [e]
  ring

lemma depthPhiA_nonneg {α t : ℝ} (ht : 0 ≤ t) : 0 ≤ depthPhiA α t := by
  rw [depthPhiA_eq]
  refine mul_nonneg (expSq_pos _ _).le (intervalIntegral.integral_nonneg ht fun r hr => ?_)
  have h1 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
  have h2 : 0 ≤ (t ^ 2 - r ^ 2) / 2 * gw α r := mul_nonneg (by linarith) (gw_pos α r).le
  have h3 : 0 ≤ t ^ 2 / 2 * r ^ 2 := by positivity
  linarith

lemma depthPhiA_le {α t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : depthPhiA α t ≤ depthPhi α t / 2 := by
  rw [depthPhiA_eq]
  unfold depthPhi depthInner
  have hg := continuous_gw α
  have hmono : (∫ r in (0 : ℝ)..t, ((t ^ 2 - r ^ 2) / 2 * gw α r + t ^ 2 / 2 * r ^ 2)) ≤
      ∫ r in (0 : ℝ)..t, 1 / 2 * (gw α r + r ^ 2) := by
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun r => (t ^ 2 - r ^ 2) / 2 * gw α r + t ^ 2 / 2 * r ^ 2
        ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => 1 / 2 * (gw α r + r ^ 2)).intervalIntegrable _ _)
      fun r hr => ?_
    have h1 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have h2 : t ^ 2 ≤ 1 := by nlinarith
    have hgp := gw_pos α r
    nlinarith [sq_nonneg r]
  rw [intervalIntegral.integral_const_mul] at hmono
  calc expSq (α / 2) t * ∫ r in (0 : ℝ)..t, ((t ^ 2 - r ^ 2) / 2 * gw α r + t ^ 2 / 2 * r ^ 2)
      ≤ expSq (α / 2) t * (1 / 2 * ∫ r in (0 : ℝ)..t, (gw α r + r ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono (expSq_pos _ _).le
    _ = expSq (α / 2) t * (∫ r in (0 : ℝ)..t, (gw α r + r ^ 2)) / 2 := by ring

lemma depthPsiA_sub_nonneg {α x ζ : ℝ} (hx : 0 ≤ x) (hxζ : x ≤ ζ) :
    0 ≤ depthPsiA α ζ - depthPsiA α x := by
  rw [depthPsiA_sub]
  exact intervalIntegral.integral_nonneg hxζ fun t ht => depthPhiA_nonneg (hx.trans ht.1)

lemma depthPsiA_sub_le {α x ζ : ℝ} (hx : 0 ≤ x) (hxζ : x ≤ ζ) (hζ : ζ ≤ 1) :
    depthPsiA α ζ - depthPsiA α x ≤ depthBarrier α ζ x / 2 := by
  rw [depthPsiA_sub]
  have h : (∫ t in x..ζ, depthPhiA α t) ≤ ∫ t in x..ζ, depthPhi α t / 2 :=
    intervalIntegral.integral_mono_on hxζ ((continuous_depthPhiA α).intervalIntegrable _ _)
      (((continuous_depthPhi α).div_const 2).intervalIntegrable _ _)
      fun t ht => depthPhiA_le (hx.trans ht.1) (ht.2.trans hζ)
  rw [intervalIntegral.integral_div] at h
  exact h

/-- `0 ≤ φ(α, ζ) ≤ 2e^{α/2}` for `0 ≤ ζ ≤ 1`, `α ≥ 0`. -/
lemma depthPhi_le {α ζ : ℝ} (hα : 0 ≤ α) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    depthPhi α ζ ≤ 2 * Real.exp (α / 2) := by
  unfold depthPhi
  have h1 : expSq (α / 2) ζ ≤ Real.exp (α / 2) := by
    unfold expSq
    apply Real.exp_le_exp.mpr
    have : ζ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : depthInner α ζ ≤ 2 := by
    unfold depthInner
    have hg := continuous_gw α
    have h : (∫ r in (0 : ℝ)..ζ, (gw α r + r ^ 2)) ≤ ∫ _r in (0 : ℝ)..ζ, (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hζ0
        ((by fun_prop : Continuous fun r => gw α r + r ^ 2).intervalIntegrable _ _)
        intervalIntegrable_const fun r hr => ?_
      have h3 : gw α r ≤ 1 := by
        unfold gw
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ α * r ^ 2 := by positivity
        linarith
      have h4 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    nlinarith
  calc expSq (α / 2) ζ * depthInner α ζ ≤ Real.exp (α / 2) * 2 :=
        mul_le_mul h1 h2 (depthInner_nonneg' hζ0) (Real.exp_pos _).le
    _ = 2 * Real.exp (α / 2) := by ring

/-! ### Parity -/

lemma integral_zero_neg_of_odd {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) (x : ℝ) :
    ∫ t in (0 : ℝ)..(-x), f t = ∫ t in (0 : ℝ)..x, f t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  rw [neg_zero] at h
  rw [intervalIntegral.integral_symm, ← h]
  simp only [hf, intervalIntegral.integral_neg, neg_neg]

lemma integral_zero_neg_of_even {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) (x : ℝ) :
    ∫ t in (0 : ℝ)..(-x), f t = -∫ t in (0 : ℝ)..x, f t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  rw [neg_zero] at h
  rw [intervalIntegral.integral_symm, ← h]
  simp only [hf]

lemma gw_neg_arg (α r : ℝ) : gw α (-r) = gw α r := by simp [gw]

lemma expSq_neg_arg (c t : ℝ) : expSq c (-t) = expSq c t := by simp [expSq]

lemma depthInner_neg (α t : ℝ) : depthInner α (-t) = -depthInner α t := by
  unfold depthInner
  exact integral_zero_neg_of_even (fun r => by rw [gw_neg_arg, neg_sq]) t

lemma depthInnerA_neg (α t : ℝ) : depthInnerA α (-t) = -depthInnerA α t := by
  unfold depthInnerA
  exact integral_zero_neg_of_even (fun r => by rw [gw_neg_arg, neg_sq]) t

lemma depthPhi_neg (α t : ℝ) : depthPhi α (-t) = -depthPhi α t := by
  unfold depthPhi
  rw [expSq_neg_arg, depthInner_neg]
  ring

lemma depthPhiA_neg (α t : ℝ) : depthPhiA α (-t) = -depthPhiA α t := by
  unfold depthPhiA
  rw [expSq_neg_arg, depthInner_neg, depthInnerA_neg, neg_sq]
  ring

lemma depthPsi_neg (α x : ℝ) : depthPsi α (-x) = depthPsi α x :=
  integral_zero_neg_of_odd (depthPhi_neg α) x

lemma depthPsiA_neg (α x : ℝ) : depthPsiA α (-x) = depthPsiA α x :=
  integral_zero_neg_of_odd (depthPhiA_neg α) x

/-- The barrier is even in `x`. -/
lemma depthBarrier_neg (α ζ x : ℝ) : depthBarrier α ζ (-x) = depthBarrier α ζ x := by
  rw [depthBarrier_eq_psi, depthBarrier_eq_psi, depthPsi_neg]

lemma depthBarrier_abs (α ζ x : ℝ) : depthBarrier α ζ |x| = depthBarrier α ζ x := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, depthBarrier_neg]

lemma depthPsiA_abs (α x : ℝ) : depthPsiA α |x| = depthPsiA α x := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, depthPsiA_neg]

/-- `xφ(α, x) ≥ 0` for every real `x` (so `xG'(x) ≤ 0`). -/
lemma mul_depthPhi_nonneg (α x : ℝ) : 0 ≤ x * depthPhi α x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (depthPhi_nonneg h)
  · have h1 : 0 ≤ depthPhi α (-x) := depthPhi_nonneg (by linarith)
    rw [depthPhi_neg] at h1
    nlinarith

lemma depthPsi_nonneg {α x : ℝ} (hx : 0 ≤ x) : 0 ≤ depthPsi α x :=
  intervalIntegral.integral_nonneg hx fun _ ht => depthPhi_nonneg ht.1

/-- `G(x) ≤ G(0)` on `[0, ζ]`. -/
lemma depthBarrier_le_zero {α x : ℝ} (ζ : ℝ) (hx : 0 ≤ x) :
    depthBarrier α ζ x ≤ depthBarrier α ζ 0 := by
  rw [depthBarrier_eq_psi, depthBarrier_eq_psi]
  have h0 : depthPsi α 0 = 0 := by simp [depthPsi]
  have := depthPsi_nonneg (α := α) hx
  linarith

/-! ### Comparison with the cold depth -/

lemma depth_eq_integral (a ζ x : ℝ) : depth a ζ x = ∫ t in x..ζ, Wd a t := by
  unfold depth Wint
  rw [intervalIntegral.integral_interval_sub_left ((continuous_Wd a).intervalIntegrable _ _)
    ((continuous_Wd a).intervalIntegrable _ _)]

/-- `∫_0^t e^{-αr²/2}dr ≥ e^{-1/2}t/√α` for `0 ≤ t ≤ 1`, `α ≥ 1`. -/
lemma gw_integral_lower {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(1 / 2)) * (t / √α) ≤ ∫ r in (0 : ℝ)..t, gw α r := by
  have hα0 : 0 < α := by linarith
  have hs : 1 ≤ √α := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hα
  have hs0 : 0 < √α := by linarith
  have ht' : t / √α ≤ t := div_le_self ht hs
  have ht'0 : 0 ≤ t / √α := div_nonneg ht hs0.le
  have hg := continuous_gw α
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (t / √α))
    (hg.intervalIntegrable (μ := volume) (t / √α) t)
  have h2 : 0 ≤ ∫ r in (t / √α)..t, gw α r :=
    intervalIntegral.integral_nonneg ht' fun r _ => (gw_pos α r).le
  have h1 : (∫ _r in (0 : ℝ)..(t / √α), Real.exp (-(1 / 2))) ≤ ∫ r in (0 : ℝ)..(t / √α), gw α r := by
    refine intervalIntegral.integral_mono_on ht'0
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Real.exp (-(1 / 2))) volume 0
        (t / √α))
      (hg.intervalIntegrable _ _) fun r hr => ?_
    unfold gw
    apply Real.exp_le_exp.mpr
    have hr2 : r ^ 2 ≤ (t / √α) ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have e : (t / √α) ^ 2 = t ^ 2 / α := by rw [div_pow, Real.sq_sqrt hα0.le]
    rw [e] at hr2
    have h3 : α * r ^ 2 ≤ t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr2 hα0.le
      rwa [mul_div_cancel₀ _ hα0.ne'] at this
    have h4 : t ^ 2 ≤ 1 := by nlinarith
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  linarith [mul_comm (t / √α) (Real.exp (-(1 / 2)))]

/-- `V_a(t) ≤ 2a·φ(α, t)` for `a ≤ α`, `a ≥ 0`, `t ≥ 0`. -/
lemma Wd_le_depthPhi {a α t : ℝ} (ha : 0 ≤ a) (haα : a ≤ α) (ht : 0 ≤ t) :
    Wd a t ≤ 2 * a * depthPhi α t := by
  unfold Wd depthPhi depthInner
  have hg := continuous_gw α
  have key : Real.exp (a * t ^ 2 / 2) * ∫ r in (0 : ℝ)..t, Real.exp (-(a * r ^ 2) / 2) ≤
      expSq (α / 2) t * ∫ r in (0 : ℝ)..t, (gw α r + r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun r => Real.exp (a * t ^ 2 / 2) * Real.exp (-(a * r ^ 2) / 2)
        ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => expSq (α / 2) t * (gw α r + r ^ 2)).intervalIntegrable _ _)
      fun r hr => ?_
    have h1 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have h2 : Real.exp (a * t ^ 2 / 2) * Real.exp (-(a * r ^ 2) / 2) ≤ expSq (α / 2) t * gw α r := by
      unfold expSq gw
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h3 : 0 ≤ expSq (α / 2) t * r ^ 2 := mul_nonneg (expSq_pos _ _).le (sq_nonneg r)
    linarith [mul_add (expSq (α / 2) t) (gw α r) (r ^ 2)]
  have := mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ 2 * a)
  linarith [mul_assoc (2 * a) (Real.exp (a * t ^ 2 / 2)) (∫ r in (0 : ℝ)..t, Real.exp (-(a * r ^ 2) / 2))]

/-- `φ(α, t) ≤ 3V_a(t)` for `a ≥ 1`, `a ≤ α ≤ a + 1`, `0 ≤ t ≤ 1`. -/
lemma depthPhi_le_Wd {a α t : ℝ} (ha : 1 ≤ a) (haα : a ≤ α) (hα : α ≤ a + 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : depthPhi α t ≤ 3 * Wd a t := by
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hg := continuous_gw α
  -- the `r²` part is dominated by the Gaussian part
  have hsq : (∫ r in (0 : ℝ)..t, r ^ 2) ≤ √α * ∫ r in (0 : ℝ)..t, gw α r := by
    have h1 : (∫ r in (0 : ℝ)..t, r ^ 2) = t ^ 3 / 3 := by
      rw [integral_pow]; ring
    have h2 := gw_integral_lower hα1 ht ht1
    have hs0 : 0 < √α := Real.sqrt_pos.mpr hα0
    have he : (1 : ℝ) / 3 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ)
      linarith
    have h3 : t ^ 3 / 3 ≤ t / 3 := by
      have : t ^ 3 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1), sq_nonneg t]
      linarith
    have h4 : t / 3 ≤ √α * (Real.exp (-(1 / 2)) * (t / √α)) := by
      have e : √α * (Real.exp (-(1 / 2)) * (t / √α)) = Real.exp (-(1 / 2)) * t := by
        field_simp
      rw [e]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h2 hs0.le
    linarith
  -- the Gaussian part: change `α` to `a`
  have hG : expSq (α / 2) t * ∫ r in (0 : ℝ)..t, gw α r ≤
      2 * (Real.exp (a * t ^ 2 / 2) * ∫ r in (0 : ℝ)..t, Real.exp (-(a * r ^ 2) / 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun r => expSq (α / 2) t * gw α r).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r =>
        2 * (Real.exp (a * t ^ 2 / 2) * Real.exp (-(a * r ^ 2) / 2))).intervalIntegrable _ _)
      fun r hr => ?_
    have h1 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have h2 : t ^ 2 ≤ 1 := by nlinarith
    have e : expSq (α / 2) t * gw α r =
        Real.exp ((α - a) * (t ^ 2 - r ^ 2) / 2) *
          (Real.exp (a * t ^ 2 / 2) * Real.exp (-(a * r ^ 2) / 2)) := by
      unfold expSq gw
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    have h3 : Real.exp ((α - a) * (t ^ 2 - r ^ 2) / 2) ≤ 2 := by
      have h4 : (α - a) * (t ^ 2 - r ^ 2) / 2 ≤ 1 / 2 := by
        have h5 : (α - a) * (t ^ 2 - r ^ 2) ≤ 1 * 1 :=
          mul_le_mul (by linarith) (by nlinarith [sq_nonneg r]) (by linarith) (by norm_num)
        linarith
      calc Real.exp ((α - a) * (t ^ 2 - r ^ 2) / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h4
        _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h6 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsα : √α ≤ α := by
    have h1 : √α ≤ √α * √α := by
      have hs : 1 ≤ √α := by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_le_sqrt hα1
      nlinarith
    rwa [Real.mul_self_sqrt hα0.le] at h1
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, gw α r :=
    intervalIntegral.integral_nonneg ht fun r _ => (gw_pos α r).le
  have hW0 : 0 ≤ Real.exp (a * t ^ 2 / 2) * ∫ r in (0 : ℝ)..t, Real.exp (-(a * r ^ 2) / 2) :=
    mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg ht fun r _ => (Real.exp_pos _).le)
  unfold depthPhi depthInner Wd
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun r : ℝ => r ^ 2).intervalIntegrable _ _)]
  have hE := expSq_pos (α / 2) t
  have h7 : expSq (α / 2) t * ((∫ r in (0 : ℝ)..t, gw α r) + ∫ r in (0 : ℝ)..t, r ^ 2) ≤
      (1 + α) * (expSq (α / 2) t * ∫ r in (0 : ℝ)..t, gw α r) := by
    have h8 : (∫ r in (0 : ℝ)..t, r ^ 2) ≤ α * ∫ r in (0 : ℝ)..t, gw α r :=
      hsq.trans (mul_le_mul_of_nonneg_right hsα hI0)
    have := mul_le_mul_of_nonneg_left h8 hE.le
    nlinarith
  have h9 : (1 + α) * (expSq (α / 2) t * ∫ r in (0 : ℝ)..t, gw α r) ≤
      (1 + α) * (2 * (Real.exp (a * t ^ 2 / 2) *
        ∫ r in (0 : ℝ)..t, Real.exp (-(a * r ^ 2) / 2))) :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  have h10 : (1 + α) * 2 ≤ 3 * (2 * a) := by nlinarith
  nlinarith

/-- **`(coldtrajv5:Gcompare)`, lower half**: `d_a(x) − d_a(ζ) ≤ 2a·G(x)`. -/
theorem depth_le_depthBarrier {a α x ζ : ℝ} (ha : 0 ≤ a) (haα : a ≤ α) (hx : 0 ≤ x)
    (hxζ : x ≤ ζ) : depth a ζ x ≤ 2 * a * depthBarrier α ζ x := by
  rw [depth_eq_integral]
  have h : (∫ t in x..ζ, Wd a t) ≤ ∫ t in x..ζ, 2 * a * depthPhi α t :=
    intervalIntegral.integral_mono_on hxζ ((continuous_Wd a).intervalIntegrable _ _)
      (((continuous_depthPhi α).const_mul _).intervalIntegrable _ _)
      fun t ht => Wd_le_depthPhi ha haα (hx.trans ht.1)
  rw [intervalIntegral.integral_const_mul] at h
  exact h

/-- **`(coldtrajv5:Gcompare)`, upper half**: `G(x) ≤ 3(d_a(x) − d_a(ζ))`. -/
theorem depthBarrier_le_depth {a α x ζ : ℝ} (ha : 1 ≤ a) (haα : a ≤ α) (hα : α ≤ a + 1)
    (hx : 0 ≤ x) (hxζ : x ≤ ζ) (hζ : ζ ≤ 1) : depthBarrier α ζ x ≤ 3 * depth a ζ x := by
  rw [depth_eq_integral]
  have h : (∫ t in x..ζ, depthPhi α t) ≤ ∫ t in x..ζ, 3 * Wd a t :=
    intervalIntegral.integral_mono_on hxζ ((continuous_depthPhi α).intervalIntegrable _ _)
      (((continuous_Wd a).const_mul _).intervalIntegrable _ _)
      fun t ht => depthPhi_le_Wd ha haα hα (hx.trans ht.1) (ht.2.trans hζ)
  rw [intervalIntegral.integral_const_mul] at h
  exact h

end ThermoBlowup
