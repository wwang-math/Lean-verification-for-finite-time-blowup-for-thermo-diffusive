import ThermoBlowup.FimiLambda2
import ThermoBlowup.BurnRows3a
import ThermoBlowup.DynV1
import ThermoBlowup.ExactFaDot
import ThermoBlowup.ColumnBounds
import ThermoBlowup.ReducedFrame
import ThermoBlowup.CentralAmp

/-!
# The rate of the two frame eigenvalues

The paragraph "Rate for the two frame eigenvalues" of the paper (after the definition of `ϖ_j`, and remark (1) at the end of
Part VII): for each fixed admissible `ν < 1`, `|λ_1 − a| + |λ_2 − 2a| ≤ N_ν(a)/P`, and both frame factors `ϖ_j` are bounded.

The proof differs from the paper, which uses the scalar outer coefficient `c_out`. Here `λ_j` is compared with `ja` by a trial
vector `Y` in the operator domain with `𝓛Y = jaY + g` and `‖g‖ ≤ (N(a)/P)‖Y‖` (`approx_eigen_rate`):

* for `j = 1`, `Y` is the derivative `(f', w')` of the profile, which solves `𝓛Y = aY` but violates the Neumann condition at
  the origin; it is replaced on `[0, 1 − 1/a]` by the even solution `(κ_ue^{ax²/2ν}, κ_ve^{ax²/2})` of the reaction-free
  equations (`trial_one`);
* for `j = 2`, `Y` is the dilation column `F_a`, whose fuel component is replaced on `[0, 1 − 1/a]` by a multiple of the even
  solution of `(A_ν − 2a)g = 0` (`trial_two`).
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameRate

open ThermoBlowup.Dyn ThermoBlowup.BurnRows

/-! ### The backward integral `R(x) = e^{bx²/2}∫_x^X e^{-bt²/2}g(t)dt` -/

/-- `R(x) = e^{bx²/2}∫_x^X e^{-bt²/2}g(t)dt`, the solution of `R' = bxR − g` with `R(X) = 0`. -/
noncomputable def bInt (b X : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (b * x ^ 2 / 2) * ∫ t in x..X, Real.exp (-(b * t ^ 2 / 2)) * g t

lemma hasDerivAt_bInt {b X : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (bInt b X g) (b * x * bInt b X g x - g x) x := by
  have hc : Continuous fun t => Real.exp (-(b * t ^ 2 / 2)) * g t := by fun_prop
  have h1 : HasDerivAt (fun x => ∫ t in x..X, Real.exp (-(b * t ^ 2 / 2)) * g t)
      (-(Real.exp (-(b * x ^ 2 / 2)) * g x)) x :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h3 : HasDerivAt (fun x => b * x ^ 2 / 2) (b * x) x :=
    (((hasDerivAt_pow 2 x).const_mul b).div_const 2).congr_deriv (by push_cast; ring)
  have h := h3.exp.mul h1
  refine h.congr_deriv ?_
  unfold bInt
  have e : Real.exp (b * x ^ 2 / 2) * Real.exp (-(b * x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (-(g x)) * e

lemma continuous_bInt {b X : ℝ} {g : ℝ → ℝ} (hg : Continuous g) : Continuous (bInt b X g) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bInt hg x).continuousAt

lemma bInt_eq_zero {b X : ℝ} {g : ℝ → ℝ} (hz : ∀ t, X ≤ t → g t = 0) {x : ℝ} (hx : X ≤ x) : bInt b X g x = 0 := by
  unfold bInt
  have : ∫ t in x..X, Real.exp (-(b * t ^ 2 / 2)) * g t = ∫ t in x..X, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_ge hx] at ht
    show _ = (0 : ℝ)
    rw [hz t ht.1, mul_zero]
  rw [this, intervalIntegral.integral_zero, mul_zero]

/-- `|R(x)| ≤ (X − x)·sup_{[x, X]}|g|` for `0 ≤ x ≤ X`, `b ≥ 0`. -/
lemma abs_bInt_le {b X M : ℝ} {g : ℝ → ℝ} (hb : 0 ≤ b) {x : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X)
    (hM : ∀ t ∈ Icc x X, |g t| ≤ M) : |bInt b X g x| ≤ M * (X - x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨le_rfl, hxX⟩)
  have h1 : ‖∫ t in x..X, Real.exp (-(b * t ^ 2 / 2)) * g t‖ ≤ Real.exp (-(b * x ^ 2 / 2)) * M * |X - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-(b * x ^ 2 / 2)) * M)
      (f := fun t => Real.exp (-(b * t ^ 2 / 2)) * g t) fun t ht => ?_
    rw [uIoc_of_le hxX] at ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hM t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht.1.le 2) hb
    linarith
  unfold bInt
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs] at h1
  have e : Real.exp (b * x ^ 2 / 2) * Real.exp (-(b * x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc _ ≤ Real.exp (b * x ^ 2 / 2) * (Real.exp (-(b * x ^ 2 / 2)) * M * |X - x|) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (b * x ^ 2 / 2) * Real.exp (-(b * x ^ 2 / 2)) * (M * |X - x|) := by ring
    _ = M * (X - x) := by rw [e, one_mul, abs_of_nonneg (by linarith)]

lemma polyBdd_of_vanish {h : ℝ → ℝ} {X : ℝ} (hc : ContinuousOn h (Ici 0)) (hz : ∀ x, X ≤ x → h x = 0) : PolyBdd h := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max C 0, 0, fun x hx => ?_⟩
  rw [pow_zero, mul_one]
  rcases le_total x X with h1 | h1
  · exact (hC x ⟨hx.le, h1⟩).trans (le_max_left _ _)
  · rw [hz x h1, abs_zero]; exact le_max_right _ _

/-! ### The cutoff -/

/-- The argument of the cutoff: `7/4` at `x = 1 − 2/a` and `2` at `x = 1 − 1/a`. -/
noncomputable def cutArg (a x : ℝ) : ℝ := 7 / 4 + (a * x - a + 2) / 4

/-- The cutoff `ϖ`: `1` for `x ≤ 1 − 2/a` and `0` for `x ≥ 1 − 1/a`. -/
noncomputable def cut (a x : ℝ) : ℝ := 1 - remoteChi (cutArg a x)
/-- `ϖ'`. -/
noncomputable def cut1 (a x : ℝ) : ℝ := -(a / 4 * remoteChi' (cutArg a x))
/-- `ϖ''`. -/
noncomputable def cut2 (a x : ℝ) : ℝ := -(a ^ 2 / 16 * remoteChi'' (cutArg a x))

lemma hasDerivAt_cutArg (a x : ℝ) : HasDerivAt (cutArg a) (a / 4) x := by
  have h1 : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
  exact ((((h1.sub_const a).add_const 2).div_const 4).const_add (7 / 4))

lemma hasDerivAt_cut (a x : ℝ) : HasDerivAt (cut a) (cut1 a x) x := by
  have h := ((hasDerivAt_remoteChi (cutArg a x)).comp x (hasDerivAt_cutArg a x)).const_sub 1
  exact h.congr_deriv (by unfold cut1; ring)

lemma hasDerivAt_cut1 (a x : ℝ) : HasDerivAt (cut1 a) (cut2 a x) x := by
  have h := (((hasDerivAt_remoteChi' (cutArg a x)).comp x (hasDerivAt_cutArg a x)).const_mul (a / 4)).neg
  exact h.congr_deriv (by unfold cut2; ring)

lemma cut_left {a x : ℝ} (ha : 0 < a) (hx : x ≤ 1 - 2 / a) : cut a x = 1 ∧ cut1 a x = 0 ∧ cut2 a x = 0 := by
  have h1 : a * x ≤ a - 2 := by
    have := mul_le_mul_of_nonneg_left hx ha.le
    have e : a * (1 - 2 / a) = a - 2 := by field_simp
    linarith
  have h2 : cutArg a x ≤ 7 / 4 := by unfold cutArg; linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold cut; rw [remoteChi_eq_zero h2, sub_zero]
  · unfold cut1; rw [remoteChi'_eq_zero_of_le h2, mul_zero, neg_zero]
  · unfold cut2 remoteChi'' quinticStep''
    simp [show 4 * (cutArg a x - 7 / 4) ≤ 0 by linarith]

lemma cut_right {a x : ℝ} (ha : 0 < a) (hx : 1 - 1 / a ≤ x) : cut a x = 0 ∧ cut1 a x = 0 ∧ cut2 a x = 0 := by
  have h1 : a - 1 ≤ a * x := by
    have := mul_le_mul_of_nonneg_left hx ha.le
    have e : a * (1 - 1 / a) = a - 1 := by field_simp
    linarith
  have h2 : 2 ≤ cutArg a x := by unfold cutArg; linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold cut; rw [remoteChi_eq_one h2, sub_self]
  · unfold cut1; rw [remoteChi'_eq_zero_of_ge h2, mul_zero, neg_zero]
  · unfold cut2; rw [remoteChi''_eq_zero_of_ge h2, mul_zero, neg_zero]

lemma cut_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ cut a x ∧ cut a x ≤ 1 ∧ |cut1 a x| ≤ 2 * a ∧ |cut2 a x| ≤ 7 * a ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := remoteChi_bounds (cutArg a x)
  refine ⟨by unfold cut; linarith, by unfold cut; linarith, ?_, ?_⟩
  · unfold cut1
    rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    calc a / 4 * |remoteChi' (cutArg a x)| ≤ a / 4 * 8 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * a := by ring
  · unfold cut2
    rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    calc a ^ 2 / 16 * |remoteChi'' (cutArg a x)| ≤ a ^ 2 / 16 * 100 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 7 * a ^ 2 := by nlinarith [sq_nonneg a]

lemma continuous_cut (a : ℝ) : Continuous (cut a) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cut a x).continuousAt

lemma continuous_cut1 (a : ℝ) : Continuous (cut1 a) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cut1 a x).continuousAt

/-! ### Norms -/

/-- A function that vanishes beyond `X ≤ 1` and satisfies `|d|e^{-ax²/4} ≤ M` has norm at most `M` in `L²(m)`. -/
lemma norm_le_of_vanish {a X M : ℝ} {d : ℝ → ℝ} (hm : MemLp (fun x => ((d x : ℝ) : ℂ)) 2 (ouMeasure a))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hM : 0 ≤ M) (hz : ∀ x, X ≤ x → d x = 0)
    (hd : ∀ x, 0 < x → x < X → |d x| * Real.exp (-(a * x ^ 2 / 4)) ≤ M) :
    ‖R10.toLpOU a (fun x => ((d x : ℝ) : ℂ))‖ ≤ M := by
  rw [Exact.norm_toLpOU_real hm]
  refine Real.sqrt_le_iff.mpr ⟨hM, ?_⟩
  have hpt : ∀ x ∈ Ioi (0 : ℝ), d x ^ 2 * gw a x ≤ (Ioc (0 : ℝ) X).indicator (fun _ => M ^ 2) x := by
    intro x hx
    rcases lt_or_ge x X with h | h
    · rw [indicator_of_mem (show x ∈ Ioc (0 : ℝ) X from ⟨hx, h.le⟩)]
      have e : d x ^ 2 * gw a x = (|d x| * Real.exp (-(a * x ^ 2 / 4))) ^ 2 := by
        unfold gw
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [e]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hd x hx h) 2
    · rw [hz x h, zero_pow two_ne_zero, zero_mul]
      exact indicator_nonneg (fun _ _ => sq_nonneg M) x
  have hi : IntegrableOn ((Ioc (0 : ℝ) X).indicator (fun _ => M ^ 2)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn
  calc ∫ x in Ioi (0 : ℝ), d x ^ 2 * gw a x ≤ ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) X).indicator (fun _ => M ^ 2) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le) hi
          (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    _ = X * M ^ 2 := by
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (show Ioc (0 : ℝ) X ⊆ Ioi 0 from fun x hx => hx.1), setIntegral_const,
          measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hX0, smul_eq_mul]
    _ ≤ M ^ 2 := mul_le_of_le_one_left (sq_nonneg M) hX1

/-- A function with `|y| ≥ ½e^{ax²/2}` on `[1 − 3/a, 1 − 2/a]` has norm at least `½a^{-1/2}e^{a/4 − 3/2}`. -/
lemma le_norm_of_large {a : ℝ} (ha : 3 ≤ a) {y : ℝ → ℝ} (hm : MemLp (fun x => ((y x : ℝ) : ℂ)) 2 (ouMeasure a))
    (hy : ∀ x, 1 - 3 / a ≤ x → x ≤ 1 - 2 / a → 1 / 2 * Real.exp (a * x ^ 2 / 2) ≤ |y x|) :
    1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2) ≤ ‖R10.toLpOU a (fun x => ((y x : ℝ) : ℂ))‖ := by
  have ha0 : 0 < a := by linarith
  have hint : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) := by
    have h := (EnergyDom.norm_sq_int hm).1
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show ‖((y x : ℝ) : ℂ)‖ ^ 2 * gw a x = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Exact.norm_toLpOU_real hm]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : 0 ≤ 1 - 3 / a := by rw [sub_nonneg, div_le_one ha0]; exact ha
  have h23 : 1 - 2 / a = 1 - 3 / a + 1 / a := by ring
  have hsub : Ioc (1 - 3 / a) (1 - 2 / a) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt h3 hx.1
  have hsa : (√a)⁻¹ ^ 2 = 1 / a := by rw [inv_pow, Real.sq_sqrt ha0.le, one_div]
  have e1 : (1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2)) ^ 2 = 1 / a * (1 / 4 * Real.exp (a / 2 - 3)) := by
    rw [mul_pow, mul_pow, hsa, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (a / 4 - 3 / 2) = a / 2 - 3 := by push_cast; ring
    rw [this]; ring
  rw [e1]
  have hc : ∫ _ in Ioc (1 - 3 / a) (1 - 2 / a), (1 / 4 * Real.exp (a / 2 - 3)) =
      1 / a * (1 / 4 * Real.exp (a / 2 - 3)) := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, h23, add_sub_cancel_left,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [← hc]
  calc _ ≤ ∫ x in Ioc (1 - 3 / a) (1 - 2 / a), y x ^ 2 * gw a x := by
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (hint.mono_set hsub) measurableSet_Ioc fun x hx => ?_
        have h4 := hy x hx.1.le hx.2
        have hx0 : 0 < x := hsub hx
        have h5 : (1 / 2 * Real.exp (a * x ^ 2 / 2)) ^ 2 ≤ y x ^ 2 := by
          rw [← sq_abs (y x)]; exact pow_le_pow_left₀ (by positivity) h4 2
        have h6 : 1 / 4 * Real.exp (a * x ^ 2 / 2) = (1 / 2 * Real.exp (a * x ^ 2 / 2)) ^ 2 * gw a x := by
          unfold gw
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          have : ((2 : ℕ) : ℝ) * (a * x ^ 2 / 2) + -(a * x ^ 2) / 2 = a * x ^ 2 / 2 := by push_cast; ring
          rw [this]; norm_num
        have h7 : a / 2 - 3 ≤ a * x ^ 2 / 2 := by
          have h8 : (1 - 3 / a) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h3 hx.1.le 2
          have h9 : a * (1 - 3 / a) ^ 2 = a - 6 + 9 / a := by field_simp; ring
          have h10 := mul_le_mul_of_nonneg_left h8 ha0.le
          have h11 : 0 ≤ 9 / a := by positivity
          linarith
        calc 1 / 4 * Real.exp (a / 2 - 3) ≤ 1 / 4 * Real.exp (a * x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h7) (by norm_num)
          _ = (1 / 2 * Real.exp (a * x ^ 2 / 2)) ^ 2 * gw a x := h6
          _ ≤ y x ^ 2 * gw a x := mul_le_mul_of_nonneg_right h5 (gw_pos a x).le
    _ ≤ ∫ x in Ioi (0 : ℝ), y x ^ 2 * gw a x :=
        setIntegral_mono_set hint (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
          (ae_of_all _ hsub)

/-! ### The profile on the cold interval -/

/-- The facts on the reference profile that the trial vectors need: the profile equations on `ℝ` and crude bounds on
`[0, 1 − 1/a]`. -/
structure ColdProf (a μ ν : ℝ) (f f' w w' : ℝ → ℝ) : Prop where
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  ode : ∀ x, PhysODE a μ ν f f' w w' x
  st : SteadyProfile a μ ν f f' w w'
  hμ0 : 0 ≤ μ
  hμ : μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν)))
  hf0 : ∀ x, 0 ≤ x → 0 ≤ f x
  hf : ∀ x, 0 ≤ x → x ≤ 1 - 1 / a → f x ≤ 8 * a * Real.exp (a / 2)
  hfall : ∀ x, 0 ≤ x → f x ≤ 16 * a * Real.exp (a / 2) * (1 + x) ^ 2
  hE : ∀ x, 0 ≤ x → x ≤ 1 - 1 / a → Real.exp (w x) ≤ Real.exp (-(4 * a))
  hw : ∀ x, 0 ≤ x → x ≤ 1 - 1 / a → |w' x| ≤ 2 * a * Real.exp (a / 2)

namespace ColdProf

variable {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}

lemma contf (h : ColdProf a μ ν f f' w w') : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.ode x).1.continuousAt
lemma contf' (h : ColdProf a μ ν f f' w w') : Continuous f' :=
  continuous_iff_continuousAt.mpr fun x => (h.ode x).2.1.continuousAt
lemma contw (h : ColdProf a μ ν f f' w w') : Continuous w :=
  continuous_iff_continuousAt.mpr fun x => (h.ode x).2.2.1.continuousAt
lemma contw' (h : ColdProf a μ ν f f' w w') : Continuous w' :=
  continuous_iff_continuousAt.mpr fun x => (h.ode x).2.2.2.continuousAt

lemma ha0 (h : ColdProf a μ ν f f' w w') : 0 < a := by linarith [h.ha]
lemma hν0 (h : ColdProf a μ ν f f' w w') : 0 < ν := by linarith [h.hν1]

/-- `e^{-a/(2ν)}` lies between `e^{-a}` and `e^{-a/2}`. -/
lemma expν (h : ColdProf a μ ν f f' w w') :
    Real.exp (-a) ≤ Real.exp (-(a / (2 * ν))) ∧ Real.exp (-(a / (2 * ν))) ≤ Real.exp (-(a / 2)) := by
  have ha := h.ha0
  have hν := h.hν0
  constructor
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]; nlinarith [h.hν1]
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [h.hν2]

/-- The size `η = 5a²e^{-a/(2ν)}` of `μ` and of `E` on the cold interval. -/
lemma eta_bound (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    Real.exp (w x) + μ ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
  have h1 := h.hE x hx hx1
  have h2 : Real.exp (-(4 * a)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith [h.ha0])
  have h3 := h.expν.1
  have h4 := h.hμ
  have h5 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ (by linarith [h.ha])
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(a / (2 * ν)))).le
  linarith

end ColdProf

namespace ColdProf

variable {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}

/-- `A = e^{-a/(2ν)}` and `B = e^{a/2}` satisfy `AB ≤ 1`. -/
lemma expAB (h : ColdProf a μ ν f f' w w') : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) ≤ 1 := by
  calc _ ≤ Real.exp (-(a / 2)) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h.expν.2 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `|(E − μ)f| ≤ 40a³` on the cold interval. -/
lemma react_le (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    |(Real.exp (w x) - μ) * f x| ≤ 40 * a ^ 3 := by
  have ha := h.ha0
  have h1 := h.eta_bound hx hx1
  have h2 := h.hf x hx hx1
  have h0 := h.hf0 x hx
  have hE := Real.exp_pos (w x)
  have h3 : |Real.exp (w x) - μ| ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
    rw [abs_le]; constructor <;> linarith [h.hμ0]
  rw [abs_mul, abs_of_nonneg h0]
  calc _ ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) * (8 * a * Real.exp (a / 2)) :=
        mul_le_mul h3 h2 h0 (by positivity)
    _ = 40 * a ^ 3 * (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
    _ ≤ 40 * a ^ 3 := mul_le_of_le_one_right (by positivity) h.expAB

lemma small_exp (h : ColdProf a μ ν f f' w w') : Real.exp (-(4 * a)) * Real.exp (a / 2) ≤ 1 / 100 := by
  have ha := h.ha
  rw [← Real.exp_add]
  have h1 : -(4 * a) + a / 2 = -(7 * a / 2) := by ring
  rw [h1, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.add_one_le_exp (7 * a / 2)
  norm_num
  linarith

/-- `0 ≤ ν⁻¹Ef ≤ a` on the cold interval. -/
lemma burn_le (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    0 ≤ 1 / ν * Real.exp (w x) * f x ∧ 1 / ν * Real.exp (w x) * f x ≤ a := by
  have ha := h.ha0
  have hν := h.hν0
  have h2 := h.hf x hx hx1
  have h0 := h.hf0 x hx
  have hE := Real.exp_pos (w x)
  refine ⟨by positivity, ?_⟩
  have h3 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν]; linarith [h.hν1]
  have h4 : Real.exp (w x) * f x ≤ Real.exp (-(4 * a)) * (8 * a * Real.exp (a / 2)) :=
    mul_le_mul (h.hE x hx hx1) h2 h0 (Real.exp_pos _).le
  have h5 := mul_le_mul_of_nonneg_left h.small_exp (by positivity : 0 ≤ 8 * a)
  calc 1 / ν * Real.exp (w x) * f x = 1 / ν * (Real.exp (w x) * f x) := by ring
    _ ≤ 2 * (Real.exp (-(4 * a)) * (8 * a * Real.exp (a / 2))) :=
        mul_le_mul h3 h4 (by positivity) (by norm_num)
    _ ≤ a := by nlinarith

/-- `|f'| ≤ 80a³e^{ax²/(2ν)}` on the cold interval. -/
lemma fprime_le (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    |f' x| ≤ 80 * a ^ 3 * Real.exp (a * x ^ 2 / (2 * ν)) := by
  have ha := h.ha0
  have hν := h.hν0
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (-(a * t ^ 2 / (2 * ν))) * f' t)
      (Real.exp (-(a * t ^ 2 / (2 * ν))) * ((Real.exp (w t) - μ) * f t / ν)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * t / ν)) t :=
      (((hasDerivAt_pow 2 t).const_mul a).div_const (2 * ν)).neg.congr_deriv (by push_cast; field_simp)
    refine (h1.exp.mul (h.ode t).2.1).congr_deriv ?_
    field_simp
    ring
  have hb : ∀ t ∈ Ico 0 x, ‖Real.exp (-(a * t ^ 2 / (2 * ν))) * ((Real.exp (w t) - μ) * f t / ν)‖ ≤ 80 * a ^ 3 := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hν]
    have h2 := h.react_le ht.1 (ht.2.le.trans hx1)
    have h3 : Real.exp (-(a * t ^ 2 / (2 * ν))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h4 : |(Real.exp (w t) - μ) * f t| / ν ≤ 80 * a ^ 3 := by
      rw [div_le_iff₀ hν]
      have := mul_le_mul_of_nonneg_left h.hν1 (by positivity : 0 ≤ 80 * a ^ 3)
      linarith
    calc _ ≤ 1 * (80 * a ^ 3) := mul_le_mul h3 h4 (by positivity) zero_le_one
      _ = _ := one_mul _
  have h5 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => Real.exp (-(a * t ^ 2 / (2 * ν))) * f' t)
    (fun t _ => (hd t).hasDerivWithinAt) hb x ⟨hx, le_rfl⟩
  have hx2 : x ≤ 1 := hx1.trans (by have : 0 < 1 / a := by positivity
                                    linarith)
  rw [h.st.nf, mul_zero, sub_zero, sub_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h5
  have h6 : Real.exp (-(a * x ^ 2 / (2 * ν))) * |f' x| ≤ 80 * a ^ 3 :=
    h5.trans (mul_le_of_le_one_right (by positivity) hx2)
  have h7 : Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / (2 * ν))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc |f' x| = Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / (2 * ν))) * |f' x| := by rw [h7, one_mul]
    _ = Real.exp (a * x ^ 2 / (2 * ν)) * (Real.exp (-(a * x ^ 2 / (2 * ν))) * |f' x|) := by ring
    _ ≤ Real.exp (a * x ^ 2 / (2 * ν)) * (80 * a ^ 3) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = _ := by ring

/-- `w' ≥ e^{ax²/2}` on `[1/2, 1 − 1/a]`. -/
lemma wprime_ge (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    Real.exp (a * x ^ 2 / 2) ≤ w' x := by
  have ha := h.ha0
  have hν := h.hν0
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (-(a * t ^ 2 / 2)) * w' t)
      (Real.exp (-(a * t ^ 2 / 2)) * (2 * a - 1 / ν * Real.exp (w t) * f t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / 2)) (-(a * t)) t :=
      (((hasDerivAt_pow 2 t).const_mul a).div_const 2).neg.congr_deriv (by push_cast; ring)
    refine (h1.exp.mul (h.ode t).2.2.2).congr_deriv ?_
    ring
  have hs20 : 20 ≤ √a := by
    rw [show (20 : ℝ) = √400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h.ha
  have hs0 : 0 < √a := by linarith
  have hss : √a * √a = a := Real.mul_self_sqrt ha.le
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 1 / √a := ⟨_, rfl⟩
  have ht0 : 0 < t₀ := by rw [ht₀]; positivity
  have ht1 : t₀ ≤ 1 / 2 := by rw [ht₀, div_le_div_iff₀ hs0 two_pos]; linarith
  have hat : a * t₀ = √a := by rw [ht₀, mul_one_div, div_eq_iff hs0.ne']; exact hss.symm
  have hat2 : a * t₀ ^ 2 = 1 := by rw [sq, ← mul_assoc, hat, ht₀]; field_simp
  -- the first piece
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun t => a / 2 * t) (φ' := fun _ => a / 2)
    (ψ := fun t => Real.exp (-(a * t ^ 2 / 2)) * w' t)
    (ψ' := fun t => Real.exp (-(a * t ^ 2 / 2)) * (2 * a - 1 / ν * Real.exp (w t) * f t)) ht0.le
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul (a / 2)) (fun t _ => hd t) (fun t ht => by
      have h2 := (h.burn_le ht.1 ((ht.2.trans ht1).trans (hx.trans hx1))).2
      have h3 : a * t ^ 2 ≤ 1 := by
        rw [← hat2]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) ha.le
      have h4 : 1 / 2 ≤ Real.exp (-(a * t ^ 2 / 2)) := by
        have := Real.add_one_le_exp (-(a * t ^ 2 / 2)); linarith
      calc a / 2 = 1 / 2 * a := by ring
        _ ≤ _ := mul_le_mul h4 (by linarith) ha.le (Real.exp_pos _).le)
  have h5 := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := fun t => Real.exp (-(a * t ^ 2 / 2)) * w' t)
    (ψ' := fun t => Real.exp (-(a * t ^ 2 / 2)) * (2 * a - 1 / ν * Real.exp (w t) * f t)) (ht1.trans hx)
    (fun t _ => hasDerivAt_const t 0) (fun t _ => hd t) (fun t ht => by
      have h2 := (h.burn_le (ht0.le.trans ht.1) (ht.2.trans hx1)).2
      exact mul_nonneg (Real.exp_pos _).le (by linarith))
  simp only [sub_self, mul_zero, h.st.nw, sub_zero] at h1 h5
  have h6 : 1 ≤ Real.exp (-(a * x ^ 2 / 2)) * w' x := by
    have : a / 2 * t₀ = √a / 2 := by rw [← hat]; ring
    linarith
  have h7 : Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (a * x ^ 2 / 2) = Real.exp (a * x ^ 2 / 2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (a * x ^ 2 / 2) * (Real.exp (-(a * x ^ 2 / 2)) * w' x) :=
        mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = w' x := by rw [← mul_assoc, h7, one_mul]

/-- `e^{-ax²/4} ≤ 3e^{-a/4}` for `x ≥ 1 − 2/a`. -/
lemma gauss_edge (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 1 - 2 / a ≤ x) :
    Real.exp (-(a * x ^ 2 / 4)) ≤ 3 * Real.exp (-(a / 4)) := by
  have ha := h.ha0
  have h0 : 0 ≤ 1 - 2 / a := by rw [sub_nonneg, div_le_one ha]; linarith [h.ha]
  have h1 := pow_le_pow_left₀ h0 hx 2
  have h2 : a * (1 - 2 / a) ^ 2 = a - 4 + 4 / a := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 : 0 ≤ 4 / a := by positivity
  have h5 : -(a * x ^ 2 / 4) ≤ 1 + -(a / 4) := by linarith
  calc _ ≤ Real.exp (1 + -(a / 4)) := Real.exp_le_exp.mpr h5
    _ = Real.exp 1 * Real.exp (-(a / 4)) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (-(a / 4)) := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

/-- `|(E − μ)f'|e^{-ax²/4} ≤ 400a⁵e^{-a/4}` on the cold interval. -/
lemma reactd_le (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    |(Real.exp (w x) - μ) * f' x| * Real.exp (-(a * x ^ 2 / 4)) ≤ 400 * a ^ 5 * Real.exp (-(a / 4)) := by
  have ha := h.ha0
  have hν := h.hν0
  have h1 := h.eta_bound hx hx1
  have h2 := h.fprime_le hx hx1
  have hE := Real.exp_pos (w x)
  have h3 : |Real.exp (w x) - μ| ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
    rw [abs_le]; constructor <;> linarith [h.hμ0]
  have hx2 : x ^ 2 ≤ 1 := by
    have : x ≤ 1 := hx1.trans (by have : 0 < 1 / a := by positivity
                                  linarith)
    exact pow_le_one₀ hx this
  have h4 : Real.exp (-(a / (2 * ν))) * Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / 4)) ≤
      Real.exp (-(a / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : a / 4 ≤ a / (2 * ν) := div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [h.hν2])
    have h6 : a * x ^ 2 / (2 * ν) = a / (2 * ν) * x ^ 2 := by ring
    have h7 := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr h5)
    rw [h6]; linarith
  rw [abs_mul]
  calc _ ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) * (80 * a ^ 3 * Real.exp (a * x ^ 2 / (2 * ν))) *
        Real.exp (-(a * x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
    _ = 400 * a ^ 5 * (Real.exp (-(a / (2 * ν))) * Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / 4))) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- `E(|w'|f + |f'|) ≤ 100a³e^{-a/4}` on the cold interval. -/
lemma Ederiv_le (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    Real.exp (w x) * |w' x| * f x ≤ 16 * a ^ 2 * Real.exp (-(a / 4)) ∧
      Real.exp (w x) * |f' x| ≤ 80 * a ^ 3 * Real.exp (-(a / 4)) := by
  have ha := h.ha0
  have hν := h.hν0
  have hE := h.hE x hx hx1
  have hE0 := Real.exp_pos (w x)
  have hx2 : x ^ 2 ≤ 1 := by
    have : x ≤ 1 := hx1.trans (by have : 0 < 1 / a := by positivity
                                  linarith)
    exact pow_le_one₀ hx this
  constructor
  · calc _ ≤ Real.exp (-(4 * a)) * (2 * a * Real.exp (a / 2)) * (8 * a * Real.exp (a / 2)) :=
          mul_le_mul (mul_le_mul hE (h.hw x hx hx1) (abs_nonneg _) (Real.exp_pos _).le) (h.hf x hx hx1)
            (h.hf0 x hx) (by positivity)
      _ = 16 * a ^ 2 * (Real.exp (-(4 * a)) * Real.exp (a / 2) * Real.exp (a / 2)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
  · calc _ ≤ Real.exp (-(4 * a)) * (80 * a ^ 3 * Real.exp (a * x ^ 2 / (2 * ν))) :=
          mul_le_mul hE (h.fprime_le hx hx1) (abs_nonneg _) (Real.exp_pos _).le
      _ = 80 * a ^ 3 * (Real.exp (-(4 * a)) * Real.exp (a * x ^ 2 / (2 * ν))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : a * x ^ 2 / (2 * ν) ≤ a := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [h.hν1, mul_le_mul_of_nonneg_left hx2 ha.le]
          linarith

end ColdProf

/-! ### The operator on classical trial vectors -/

/-- If a classical Neumann pair satisfies `𝓛(φ, ψ) = z(φ, ψ) + (d₁, d₂)` pointwise, then this is an identity in `X²`. -/
lemma coupledOp_approx {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (P : CoupledProfile)
    {φ φ₁ φ₂ ψ ψ₁ ψ₂ : ℝ → ℝ} (hφ : ClassicalNeumann φ φ₁ φ₂) (hψ : ClassicalNeumann ψ ψ₁ ψ₂) {z : ℝ} {d₁ d₂ : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → ν * φ₂ x - a * x * φ₁ x + (P.μ - P.E x) * φ x + -P.F x * ψ x = z * φ x + d₁ x)
    (h2 : ∀ x, 0 < x → ψ₂ x - a * x * ψ₁ x + ν⁻¹ * P.E x * φ x + ν⁻¹ * P.F x * ψ x = z * ψ x + d₂ x) :
    MemLp (fun x => ((d₁ x : ℝ) : ℂ)) 2 (ouMeasure a) ∧ MemLp (fun x => ((d₂ x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨(hφ.toH ha, hψ.toH ha),
        Submodule.mem_prod.mpr ⟨hφ.mem_ouDomain ha, hψ.mem_ouDomain ha⟩⟩ =
      ((z : ℝ) : ℂ) • (hφ.toH ha, hψ.toH ha) +
        (R10.toLpOU a (fun x => ((d₁ x : ℝ) : ℂ)), R10.toLpOU a (fun x => ((d₂ x : ℝ) : ℂ))) := by
  have hU0 : MemLp (fun x => ν * φ₂ x - a * x * φ₁ x + P.Vm.f x * φ x + P.Bm.f x * ψ x) 2 (ouMeasure a) :=
    (hφ.memLpT ha P.Vm.meas P.Vm.bound ν).add (hψ.memLpV ha P.Bm.meas P.Bm.bound)
  have hV0 : MemLp (fun x => ψ₂ x - a * x * ψ₁ x + (P.Cm hν).f x * φ x + (P.Rm hν).f x * ψ x) 2 (ouMeasure a) :=
    ((hψ.memLpOU ha).add (hφ.memLpV ha (P.Cm hν).meas (P.Cm hν).bound)).add
      (hψ.memLpV ha (P.Rm hν).meas (P.Rm hν).bound)
  have hd1 : MemLp d₁ 2 (ouMeasure a) := by
    refine (memLp_congr_ae ?_).mp (hU0.sub ((hφ.memLp0 ha).const_mul z))
    exact ae_ouMeasure_of_pos (b := a) fun x hx => by
      have := h1 x hx
      show ν * φ₂ x - a * x * φ₁ x + (P.μ - P.E x) * φ x + -P.F x * ψ x - z * φ x = d₁ x
      linarith
  have hd2 : MemLp d₂ 2 (ouMeasure a) := by
    refine (memLp_congr_ae ?_).mp (hV0.sub ((hψ.memLp0 ha).const_mul z))
    exact ae_ouMeasure_of_pos (b := a) fun x hx => by
      have := h2 x hx
      show ψ₂ x - a * x * ψ₁ x + ν⁻¹ * P.E x * φ x + ν⁻¹ * P.F x * ψ x - z * ψ x = d₂ x
      linarith
  have hd1' := memLp_complex hd1
  have hd2' := memLp_complex hd2
  refine ⟨hd1', hd2', ?_⟩
  rw [coupledOp_classical ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) hφ hψ (memLp_complex hU0) (memLp_complex hV0)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    apply Lp.ext
    filter_upwards [(memLp_complex hU0).coeFn_toLp,
      Lp.coeFn_add (((z : ℝ) : ℂ) • hφ.toH ha) (R10.toLpOU a (fun x => ((d₁ x : ℝ) : ℂ))),
      Lp.coeFn_smul ((z : ℝ) : ℂ) (hφ.toH ha), R10.toLpOU_coeFn_of_memLp hd1',
      (memLp_complex (hφ.memLp0 ha)).coeFn_toLp, ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e1 e2 e3 e4 e5 hx
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply]
    have e5' : ((hφ.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((φ x : ℝ) : ℂ) := e5
    rw [e5']
    have := h1 x hx
    have e6 : ν * φ₂ x - a * x * φ₁ x + P.Vm.f x * φ x + P.Bm.f x * ψ x = z * φ x + d₁ x := this
    rw [e6]; push_cast; rfl
  · simp only [Prod.snd_add, Prod.smul_snd]
    apply Lp.ext
    filter_upwards [(memLp_complex hV0).coeFn_toLp,
      Lp.coeFn_add (((z : ℝ) : ℂ) • hψ.toH ha) (R10.toLpOU a (fun x => ((d₂ x : ℝ) : ℂ))),
      Lp.coeFn_smul ((z : ℝ) : ℂ) (hψ.toH ha), R10.toLpOU_coeFn_of_memLp hd2',
      (memLp_complex (hψ.memLp0 ha)).coeFn_toLp, ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e1 e2 e3 e4 e5 hx
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply]
    have e5' : ((hψ.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((ψ x : ℝ) : ℂ) := e5
    rw [e5']
    have := h2 x hx
    have e6 : ψ₂ x - a * x * ψ₁ x + (P.Cm hν).f x * φ x + (P.Rm hν).f x * ψ x = z * ψ x + d₂ x := this
    rw [e6]; push_cast; rfl

/-! ### The correction by a backward integral -/

/-- The function `R = bInt b X g` with `g ∈ C¹`: its first two derivatives. -/
lemma bInt_C2 {b X : ℝ} {g g1 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : Continuous g1) :
    (∀ x, HasDerivAt (bInt b X g) (b * x * bInt b X g x - g x) x) ∧
    (∀ x, HasDerivAt (fun x => b * x * bInt b X g x - g x)
      (b * bInt b X g x + b * x * (b * x * bInt b X g x - g x) - g1 x) x) ∧
    Continuous (bInt b X g) ∧ Continuous (fun x => b * x * bInt b X g x - g x) ∧
    Continuous (fun x => b * bInt b X g x + b * x * (b * x * bInt b X g x - g x) - g1 x) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hR := continuous_bInt (b := b) (X := X) hgc
  have hd := hasDerivAt_bInt (b := b) (X := X) hgc
  refine ⟨hd, fun x => ?_, hR, by fun_prop, by fun_prop⟩
  have h1 : HasDerivAt (fun x : ℝ => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
  exact ((h1.mul (hd x)).sub (hg x)).congr_deriv (by ring)

lemma bInt_nonneg {b X : ℝ} {g : ℝ → ℝ} {x : ℝ} (hxX : x ≤ X) (hg : ∀ t ∈ Icc x X, 0 ≤ g t) : 0 ≤ bInt b X g x :=
  mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hxX fun t ht =>
    mul_nonneg (Real.exp_pos _).le (hg t ht))

/-! ### Pointwise bounds of the terms of the defects -/

namespace ColdProf

variable {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}

lemma exp_le_G (h : ColdProf a μ ν f f' w w') :
    Real.exp (-(4 * a)) ≤ Real.exp (-(a / 4)) ∧ Real.exp (-(a / (2 * ν))) ≤ Real.exp (-(a / 4)) ∧
      Real.exp (-(4 * a)) * Real.exp (a / 2) ≤ Real.exp (-(a / 4)) := by
  have ha := h.ha0
  refine ⟨Real.exp_le_exp.mpr (by linarith), h.expν.2.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- `|E − μ| ≤ 5a²e^{-a/4}`, `Ef ≤ 8ae^{-a/4}`, `E ≤ e^{-a/4}` on the cold interval. -/
lemma small_coeff (h : ColdProf a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - 1 / a) :
    |Real.exp (w x) - μ| ≤ 5 * a ^ 2 * Real.exp (-(a / 4)) ∧ Real.exp (w x) * f x ≤ 8 * a * Real.exp (-(a / 4)) ∧
      Real.exp (w x) ≤ Real.exp (-(a / 4)) := by
  have ha := h.ha0
  obtain ⟨g1, g2, g3⟩ := h.exp_le_G
  have h1 := h.eta_bound hx hx1
  have hE := Real.exp_pos (w x)
  refine ⟨?_, ?_, (h.hE x hx hx1).trans g1⟩
  · have h3 : |Real.exp (w x) - μ| ≤ 5 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
      rw [abs_le]; constructor <;> linarith [h.hμ0]
    exact h3.trans (mul_le_mul_of_nonneg_left g2 (by positivity))
  · calc _ ≤ Real.exp (-(4 * a)) * (8 * a * Real.exp (a / 2)) :=
          mul_le_mul (h.hE x hx hx1) (h.hf x hx hx1) (h.hf0 x hx) (Real.exp_pos _).le
      _ = 8 * a * (Real.exp (-(4 * a)) * Real.exp (a / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by positivity)

/-- The derivatives of the cutoff live near `x = 1`: `|ϖ'|e^{-ax²/4} ≤ 6ae^{-a/4}`, `|ϖ''|e^{-ax²/4} ≤ 21a²e^{-a/4}`. -/
lemma cut_edge (h : ColdProf a μ ν f f' w w') (x : ℝ) :
    |cut1 a x| * Real.exp (-(a * x ^ 2 / 4)) ≤ 6 * a * Real.exp (-(a / 4)) ∧
      |cut2 a x| * Real.exp (-(a * x ^ 2 / 4)) ≤ 21 * a ^ 2 * Real.exp (-(a / 4)) := by
  have ha := h.ha0
  rcases le_total x (1 - 2 / a) with hx | hx
  · obtain ⟨-, e1, e2⟩ := cut_left ha hx
    rw [e1, e2, abs_zero, zero_mul]
    constructor <;> positivity
  · obtain ⟨-, -, b1, b2⟩ := cut_bounds ha x
    have hg := h.gauss_edge hx
    constructor
    · calc _ ≤ 2 * a * (3 * Real.exp (-(a / 4))) := mul_le_mul b1 hg (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · calc _ ≤ 7 * a ^ 2 * (3 * Real.exp (-(a / 4))) := mul_le_mul b2 hg (Real.exp_pos _).le (by positivity)
        _ = _ := by ring

end ColdProf

lemma abs_five (p q r s t : ℝ) : |-(p + (q + r)) + s - t| ≤ |p| + |q| + |r| + |s| + |t| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le p, neg_abs_le q, neg_abs_le r, neg_abs_le s, neg_abs_le t, le_abs_self p,
    le_abs_self q, le_abs_self r, le_abs_self s, le_abs_self t]

/-! ### The trial vector for `λ_1` -/

set_option maxHeartbeats 1000000 in
/-- **The trial vector for `λ_1`**: there is `Y` in the operator domain with `𝓛Y = aY + g`, `‖g‖ ≤ 2000a⁵e^{-a/4}` and
`‖Y‖ ≥ ½a^{-1/2}e^{a/4 − 3/2}`. -/
theorem trial_one {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (h : ColdProf a μ ν f f' w w') (P : CoupledProfile)
    (hPμ : P.μ = μ) (hPE : ∀ x, 0 < x → P.E x = Real.exp (w x)) (hPF : ∀ x, 0 < x → P.F x = Real.exp (w x) * f x) :
    ∃ (Y : (ouDomain h.ha0).prod (ouDomain h.ha0)) (g : H2Space a),
      coupledOp h.ha0 h.hν1 h.hν2 P.Vm P.Bm (P.Cm h.hν0) (P.Rm h.hν0) Y = ((a : ℝ) : ℂ) • (Y : H2Space a) + g ∧
      ‖g‖ ≤ 2000 * a ^ 5 * Real.exp (-(a / 4)) ∧
      1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2) ≤ ‖(Y : H2Space a)‖ := by
  have ha := h.ha0
  have hν := h.hν0
  have ha4 := h.ha
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν]; linarith [h.hν1]
  have hνi0 : 0 < 1 / ν := by positivity
  have cf := h.contf
  have cf' := h.contf'
  have cw := h.contw
  have cw' := h.contw'
  have cE : Continuous fun x => Real.exp (w x) := Real.continuous_exp.comp cw
  have cc := continuous_cut a
  have cc1 := continuous_cut1 a
  obtain ⟨X, hX⟩ : ∃ X, X = 1 - 1 / a := ⟨_, rfl⟩
  have hX0 : 1 / 2 ≤ X := by
    rw [hX]; have : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hX1 : X ≤ 1 := by rw [hX]; have : 0 < 1 / a := by positivity
                         linarith
  -- the sources
  obtain ⟨gu, hgu⟩ : ∃ gu : ℝ → ℝ, gu = fun x => cut a x * ((Real.exp (w x) - μ) * f x) / ν := ⟨_, rfl⟩
  obtain ⟨gu1, hgu1⟩ : ∃ gu1 : ℝ → ℝ, gu1 = fun x => (cut1 a x * ((Real.exp (w x) - μ) * f x) +
    cut a x * (Real.exp (w x) * w' x * f x + (Real.exp (w x) - μ) * f' x)) / ν := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ gv : ℝ → ℝ, gv = fun x => cut a x * (2 * a - 1 / ν * Real.exp (w x) * f x) := ⟨_, rfl⟩
  obtain ⟨gv1, hgv1⟩ : ∃ gv1 : ℝ → ℝ, gv1 = fun x => cut1 a x * (2 * a - 1 / ν * Real.exp (w x) * f x) -
    cut a x * (1 / ν * (Real.exp (w x) * w' x * f x + Real.exp (w x) * f' x)) := ⟨_, rfl⟩
  have dgu : ∀ x, HasDerivAt gu (gu1 x) x := by
    intro x
    rw [hgu, hgu1]
    have h1 := ((((h.ode x).2.2.1.exp).sub_const μ).mul (h.ode x).1)
    exact (((hasDerivAt_cut a x).mul h1).div_const ν).congr_deriv (by simp only [Pi.mul_apply]; try ring)
  have dgv : ∀ x, HasDerivAt gv (gv1 x) x := by
    intro x
    rw [hgv, hgv1]
    have h1 := (((h.ode x).2.2.1.exp).const_mul (1 / ν)).mul (h.ode x).1
    exact ((hasDerivAt_cut a x).mul (h1.const_sub (2 * a))).congr_deriv (by simp only [Pi.mul_apply]; try ring)
  have cgu1 : Continuous gu1 := by rw [hgu1]; fun_prop
  have cgv1 : Continuous gv1 := by rw [hgv1]; fun_prop
  have zgu : ∀ t, X ≤ t → gu t = 0 := fun t ht => by
    rw [hgu]; beta_reduce; rw [(cut_right ha (by rw [← hX]; exact ht)).1]; ring
  have zgv : ∀ t, X ≤ t → gv t = 0 := fun t ht => by
    rw [hgv]; beta_reduce; rw [(cut_right ha (by rw [← hX]; exact ht)).1]; ring
  have zgu1 : ∀ t, X ≤ t → gu1 t = 0 := fun t ht => by
    obtain ⟨e1, e2, -⟩ := cut_right ha (show 1 - 1 / a ≤ t by rw [← hX]; exact ht)
    rw [hgu1]; beta_reduce; rw [e1, e2]; ring
  have zgv1 : ∀ t, X ≤ t → gv1 t = 0 := fun t ht => by
    obtain ⟨e1, e2, -⟩ := cut_right ha (show 1 - 1 / a ≤ t by rw [← hX]; exact ht)
    rw [hgv1]; beta_reduce; rw [e1, e2]; ring
  -- the corrections
  obtain ⟨Ru, hRu⟩ : ∃ R, R = bInt (a / ν) X gu := ⟨_, rfl⟩
  obtain ⟨Rv, hRv⟩ : ∃ R, R = bInt a X gv := ⟨_, rfl⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := bInt_C2 (b := a / ν) (X := X) dgu cgu1
  obtain ⟨v1, v2, v3, v4, v5⟩ := bInt_C2 (b := a) (X := X) dgv cgv1
  rw [← hRu] at u1 u2 u3 u4 u5
  rw [← hRv] at v1 v2 v3 v4 v5
  have zRu : ∀ x, X ≤ x → Ru x = 0 := fun x hx => by rw [hRu]; exact bInt_eq_zero zgu hx
  have zRv : ∀ x, X ≤ x → Rv x = 0 := fun x hx => by rw [hRv]; exact bInt_eq_zero zgv hx
  have c0 : cut a 0 = 1 := (cut_left ha (by
    rw [sub_nonneg, div_le_one ha]; linarith)).1
  -- the trial vector
  have cnU : ClassicalNeumann (fun x => f' x + Ru x)
      (fun x => SteadyProfile.f2 a μ ν f f' w x + (a / ν * x * Ru x - gu x))
      (fun x => SteadyProfile.f3 a μ ν f f' w w' x + (a / ν * Ru x + a / ν * x * (a / ν * x * Ru x - gu x) - gu1 x)) :=
    { deriv1 := fun x hx => (h.st.hasDerivAt_f' hx.le).add (u1 x)
      deriv2 := fun x hx => (h.st.hasDerivAt_f2 hx.le).add (u2 x)
      cont0 := h.st.continuousOn_f'.add u3.continuousOn
      cont1 := h.st.continuousOn_f2.add u4.continuousOn
      cont2 := h.st.continuousOn_f3.add u5.continuousOn
      neumann := by
        beta_reduce
        rw [hgu]; beta_reduce; rw [c0]
        unfold SteadyProfile.f2
        ring
      growth := SteadyProfile.growth_of_polyBdd
        (h.st.pf'.add (polyBdd_of_vanish u3.continuousOn zRu))
        (h.st.polyBdd_f2.add (polyBdd_of_vanish u4.continuousOn fun x hx => by
          beta_reduce; rw [zRu x hx, zgu x hx]; ring))
        (h.st.polyBdd_f3.add (polyBdd_of_vanish u5.continuousOn fun x hx => by
          beta_reduce; rw [zRu x hx, zgu x hx, zgu1 x hx]; ring)) }
  have cnV : ClassicalNeumann (fun x => w' x + Rv x)
      (fun x => SteadyProfile.w2 a ν f w w' x + (a * x * Rv x - gv x))
      (fun x => SteadyProfile.w3 a ν f f' w w' x + (a * Rv x + a * x * (a * x * Rv x - gv x) - gv1 x)) :=
    { deriv1 := fun x hx => (h.st.hasDerivAt_w' hx.le).add (v1 x)
      deriv2 := fun x hx => (h.st.hasDerivAt_w2 hx.le).add (v2 x)
      cont0 := h.st.continuousOn_w'.add v3.continuousOn
      cont1 := h.st.continuousOn_w2.add v4.continuousOn
      cont2 := h.st.continuousOn_w3.add v5.continuousOn
      neumann := by
        beta_reduce
        rw [hgv]; beta_reduce; rw [c0]
        unfold SteadyProfile.w2
        ring
      growth := SteadyProfile.growth_of_polyBdd
        (h.st.pw'.add (polyBdd_of_vanish v3.continuousOn zRv))
        (h.st.polyBdd_w2.add (polyBdd_of_vanish v4.continuousOn fun x hx => by
          beta_reduce; rw [zRv x hx, zgv x hx]; ring))
        (h.st.polyBdd_w3.add (polyBdd_of_vanish v5.continuousOn fun x hx => by
          beta_reduce; rw [zRv x hx, zgv x hx, zgv1 x hx]; ring)) }
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℝ → ℝ, d₁ = fun x => -(ν * gu1 x) + (μ - Real.exp (w x)) * Ru x -
    Real.exp (w x) * f x * Rv x := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ℝ → ℝ, d₂ = fun x => -gv1 x + ν⁻¹ * Real.exp (w x) * (Ru x + f x * Rv x) := ⟨_, rfl⟩
  obtain ⟨m1, m2, hop⟩ := coupledOp_approx ha h.hν1 h.hν2 hν P cnU cnV (z := a) (d₁ := d₁) (d₂ := d₂)
    (fun x hx => by
      beta_reduce
      rw [hPμ, hPE x hx, hPF x hx, hd₁]
      beta_reduce
      unfold SteadyProfile.f3 SteadyProfile.f2
      field_simp
      ring)
    (fun x hx => by
      beta_reduce
      rw [hPE x hx, hPF x hx, hd₂]
      beta_reduce
      unfold SteadyProfile.w3 SteadyProfile.w2
      field_simp
      ring)
  refine ⟨_, _, hop, ?_, ?_⟩
  · -- the defect
    have hG := Real.exp_pos (-(a / 4))
    obtain ⟨G, hGe⟩ : ∃ G, G = Real.exp (-(a / 4)) := ⟨_, rfl⟩
    rw [← hGe] at hG ⊢
    have ha1 : 1 ≤ a := by linarith
    have p2 : a ^ 2 ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
    have p3 : a ^ 3 ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
    have p4 : a ^ 4 ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
    have hRub : ∀ x, 0 ≤ x → x ≤ X → |Ru x| ≤ 80 * a ^ 3 := by
      intro x hx hxX
      rw [hRu]
      refine (abs_bInt_le (M := 80 * a ^ 3) (by positivity) hx hxX fun t ht => ?_).trans
        (mul_le_of_le_one_right (by positivity) (by linarith))
      rw [hgu]; beta_reduce
      have h1 := h.react_le (hx.trans ht.1) (by rw [← hX]; exact ht.2)
      obtain ⟨b0, b1, -, -⟩ := cut_bounds ha t
      rw [abs_div, abs_of_pos hν, abs_mul, abs_of_nonneg b0, div_le_iff₀ hν]
      calc _ ≤ 1 * (40 * a ^ 3) := mul_le_mul b1 h1 (abs_nonneg _) zero_le_one
        _ ≤ 80 * a ^ 3 * ν := by
            have := mul_le_mul_of_nonneg_left h.hν1 (by positivity : 0 ≤ 80 * a ^ 3)
            linarith
    have hRvb : ∀ x, 0 ≤ x → x ≤ X → |Rv x| ≤ 2 * a := by
      intro x hx hxX
      rw [hRv]
      refine (abs_bInt_le (M := 2 * a) ha.le hx hxX fun t ht => ?_).trans
        (mul_le_of_le_one_right (by positivity) (by linarith))
      rw [hgv]; beta_reduce
      obtain ⟨h1, h2⟩ := h.burn_le (hx.trans ht.1) (by rw [← hX]; exact ht.2)
      obtain ⟨b0, b1, -, -⟩ := cut_bounds ha t
      have h3 : |2 * a - 1 / ν * Real.exp (w t) * f t| ≤ 2 * a := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg b0]
      calc _ ≤ 1 * (2 * a) := mul_le_mul b1 h3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine norm_le_of_vanish m1 (by linarith) hX1 (by positivity) (fun x hx => ?_) fun x hx0 hxX => ?_
      · rw [hd₁]; beta_reduce; rw [zgu1 x hx, zRu x hx, zRv x hx]; ring
      · have hxX' : x ≤ 1 - 1 / a := by rw [← hX]; exact hxX.le
        obtain ⟨b0, b1, -, -⟩ := cut_bounds ha x
        have f1 := h.react_le hx0.le hxX'
        have f2 := h.reactd_le hx0.le hxX'
        obtain ⟨f3, f4⟩ := h.Ederiv_le hx0.le hxX'
        have f5 := hRub x hx0.le hxX.le
        have f6 := hRvb x hx0.le hxX.le
        obtain ⟨f7, f8, f9⟩ := h.small_coeff hx0.le hxX'
        have f10 := (h.cut_edge x).1
        rw [← hGe] at f2 f3 f4 f7 f8 f9 f10
        have hq1 : Real.exp (-(a * x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hq0 := Real.exp_pos (-(a * x ^ 2 / 4))
        obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(a * x ^ 2 / 4)) := ⟨_, rfl⟩
        rw [← hq] at f2 f10 hq1 hq0 ⊢
        have hE0 := Real.exp_pos (w x)
        have hf0 := h.hf0 x hx0.le
        have e : d₁ x = -(cut1 a x * ((Real.exp (w x) - μ) * f x) + (cut a x * (Real.exp (w x) * w' x * f x) +
            cut a x * ((Real.exp (w x) - μ) * f' x))) + (μ - Real.exp (w x)) * Ru x - Real.exp (w x) * f x * Rv x := by
          rw [hd₁, hgu1]; beta_reduce; field_simp
        rw [e]
        have t1 : |cut1 a x * ((Real.exp (w x) - μ) * f x)| * q ≤ 240 * a ^ 4 * G := by
          rw [abs_mul]
          calc _ = |cut1 a x| * q * |(Real.exp (w x) - μ) * f x| := by ring
            _ ≤ 6 * a * G * (40 * a ^ 3) := mul_le_mul f10 f1 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have t2 : |cut a x * (Real.exp (w x) * w' x * f x)| * q ≤ 16 * a ^ 2 * G := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_pos hE0, abs_of_nonneg hf0]
          calc _ ≤ 1 * (16 * a ^ 2 * G) * 1 := by
                refine mul_le_mul (mul_le_mul b1 f3 (by positivity) zero_le_one) hq1 hq0.le (by positivity)
            _ = _ := by ring
        have t3 : |cut a x * ((Real.exp (w x) - μ) * f' x)| * q ≤ 400 * a ^ 5 * G := by
          rw [abs_mul, abs_of_nonneg b0, mul_assoc]
          calc _ ≤ 1 * (400 * a ^ 5 * G) := mul_le_mul b1 f2 (by positivity) zero_le_one
            _ = _ := one_mul _
        have t4 : |(μ - Real.exp (w x)) * Ru x| * q ≤ 400 * a ^ 5 * G := by
          rw [abs_mul, abs_sub_comm]
          calc _ ≤ 5 * a ^ 2 * G * (80 * a ^ 3) * 1 :=
                mul_le_mul (mul_le_mul f7 f5 (abs_nonneg _) (by positivity)) hq1 hq0.le (by positivity)
            _ = _ := by ring
        have t5 : |Real.exp (w x) * f x * Rv x| * q ≤ 16 * a ^ 2 * G := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hE0.le hf0)]
          calc _ ≤ 8 * a * G * (2 * a) * 1 :=
                mul_le_mul (mul_le_mul f8 f6 (abs_nonneg _) (by positivity)) hq1 hq0.le (by positivity)
            _ = _ := by ring
        refine (mul_le_mul_of_nonneg_right (abs_five _ _ _ _ _) hq0.le).trans ?_
        have g2 := mul_le_mul_of_nonneg_right p2 hG.le
        have g4 := mul_le_mul_of_nonneg_right p4 hG.le
        have g5 : 0 ≤ a ^ 5 * G := by positivity
        linarith
    · refine norm_le_of_vanish m2 (by linarith) hX1 (by positivity) (fun x hx => ?_) fun x hx0 hxX => ?_
      · rw [hd₂]; beta_reduce; rw [zgv1 x hx, zRu x hx, zRv x hx]; ring
      · have hxX' : x ≤ 1 - 1 / a := by rw [← hX]; exact hxX.le
        obtain ⟨b0, b1, -, -⟩ := cut_bounds ha x
        obtain ⟨f1, f1'⟩ := h.burn_le hx0.le hxX'
        obtain ⟨f3, f4⟩ := h.Ederiv_le hx0.le hxX'
        have f5 := hRub x hx0.le hxX.le
        have f6 := hRvb x hx0.le hxX.le
        obtain ⟨f7, f8, f9⟩ := h.small_coeff hx0.le hxX'
        have f10 := (h.cut_edge x).1
        rw [← hGe] at f3 f4 f7 f8 f9 f10
        have hq1 : Real.exp (-(a * x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hq0 := Real.exp_pos (-(a * x ^ 2 / 4))
        obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(a * x ^ 2 / 4)) := ⟨_, rfl⟩
        rw [← hq] at f10 hq1 hq0 ⊢
        have hE0 := Real.exp_pos (w x)
        have hf0 := h.hf0 x hx0.le
        have e : d₂ x = -(cut1 a x * (2 * a - 1 / ν * Real.exp (w x) * f x) +
            (-(cut a x * (1 / ν) * (Real.exp (w x) * w' x * f x)) + -(cut a x * (1 / ν) * (Real.exp (w x) * f' x)))) +
            1 / ν * Real.exp (w x) * Ru x - -(1 / ν * (Real.exp (w x) * f x * Rv x)) := by
          rw [hd₂, hgv1]; beta_reduce; ring
        rw [e]
        have t1 : |cut1 a x * (2 * a - 1 / ν * Real.exp (w x) * f x)| * q ≤ 12 * a ^ 2 * G := by
          have h3 : |2 * a - 1 / ν * Real.exp (w x) * f x| ≤ 2 * a := by rw [abs_le]; constructor <;> linarith
          rw [abs_mul]
          calc _ = |cut1 a x| * q * |2 * a - 1 / ν * Real.exp (w x) * f x| := by ring
            _ ≤ 6 * a * G * (2 * a) := mul_le_mul f10 h3 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have t2 : |-(cut a x * (1 / ν) * (Real.exp (w x) * w' x * f x))| * q ≤ 32 * a ^ 2 * G := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_pos hE0, abs_of_nonneg hf0,
            abs_of_pos hνi0]
          calc _ ≤ 1 * 2 * (16 * a ^ 2 * G) * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul b1 hνi hνi0.le zero_le_one) f3 (by positivity) (by norm_num)) hq1
                  hq0.le (by positivity)
            _ = _ := by ring
        have t3 : |-(cut a x * (1 / ν) * (Real.exp (w x) * f' x))| * q ≤ 160 * a ^ 3 * G := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_pos hE0, abs_of_pos hνi0]
          calc _ ≤ 1 * 2 * (80 * a ^ 3 * G) * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul b1 hνi hνi0.le zero_le_one) f4 (by positivity) (by norm_num)) hq1
                  hq0.le (by positivity)
            _ = _ := by ring
        have t4 : |1 / ν * Real.exp (w x) * Ru x| * q ≤ 160 * a ^ 3 * G := by
          rw [abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos hνi0]
          calc _ ≤ 2 * G * (80 * a ^ 3) * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul hνi f9 hE0.le (by norm_num)) f5 (abs_nonneg _) (by positivity)) hq1
                  hq0.le (by positivity)
            _ = _ := by ring
        have t5 : |-(1 / ν * (Real.exp (w x) * f x * Rv x))| * q ≤ 32 * a ^ 2 * G := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hE0.le hf0), abs_of_pos hνi0]
          calc _ ≤ 2 * (8 * a * G * (2 * a)) * 1 :=
                mul_le_mul (mul_le_mul hνi (mul_le_mul f8 f6 (abs_nonneg _) (by positivity)) (by positivity)
                  (by norm_num)) hq1 hq0.le (by positivity)
            _ = _ := by ring
        refine (mul_le_mul_of_nonneg_right (abs_five _ _ _ _ _) hq0.le).trans ?_
        have g2 := mul_le_mul_of_nonneg_right p2 hG.le
        have g3 := mul_le_mul_of_nonneg_right p3 hG.le
        have g5 : 0 ≤ a ^ 5 * G := by positivity
        linarith
  · -- the size
    have e : (cnV.toH ha : Lp ℂ 2 (ouMeasure a)) = R10.toLpOU a (fun x => ((w' x + Rv x : ℝ) : ℂ)) :=
      (FimiSpec.toLpOU_eq_toH ha cnV fun x _ => rfl).symm
    refine le_trans ?_ (norm_snd_le _)
    show _ ≤ ‖(cnV.toH ha : Lp ℂ 2 (ouMeasure a))‖
    rw [e]
    refine le_norm_of_large (by linarith) (memLp_complex (cnV.memLp0 ha)) fun x hx1 hx2 => ?_
    have h3a : 3 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha two_pos]; linarith
    have h21 : 1 / a ≤ 2 / a := div_le_div_of_nonneg_right (by norm_num) ha.le
    have hxX : x ≤ 1 - 1 / a := by linarith
    have h1 := h.wprime_ge (by linarith) hxX
    have h2 : 0 ≤ Rv x := by
      rw [hRv]
      refine bInt_nonneg (by rw [hX]; exact hxX) fun t ht => ?_
      rw [hgv]; beta_reduce
      have h3 := (h.burn_le (by linarith [ht.1] : 0 ≤ t) (by rw [← hX]; exact ht.2)).2
      exact mul_nonneg (cut_bounds ha t).1 (by linarith)
    have h4 := Real.exp_pos (a * x ^ 2 / 2)
    refine le_trans ?_ (le_abs_self _)
    linarith

/-! ### The trial vector for `λ_2` -/

lemma continuous_quinticStep'' : Continuous quinticStep'' := by
  have e : quinticStep'' = fun t => (fun p : ℝ => 60 * p - 180 * p ^ 2 + 120 * p ^ 3) (max 0 (min t 1)) := by
    funext t
    unfold quinticStep''
    beta_reduce
    by_cases h0 : t ≤ 0
    · have : max 0 (min t 1) = 0 := max_eq_left ((min_le_left _ _).trans h0)
      rw [ite_eq_left h0, this]; norm_num
    · rw [ite_eq_right h0]
      push Not at h0
      by_cases h1 : 1 ≤ t
      · have : max 0 (min t 1) = 1 := by rw [min_eq_right h1]; norm_num
        rw [ite_eq_left h1, this]; norm_num
      · rw [ite_eq_right h1]
        push Not at h1
        rw [min_eq_left h1.le, max_eq_right h0.le]
  rw [e]
  fun_prop

lemma continuous_cut2 (a : ℝ) : Continuous (cut2 a) := by
  have h : Continuous fun x => -(a ^ 2 / 16 * (16 * quinticStep'' (4 * (cutArg a x - 7 / 4)))) := by
    have hc : Continuous (cutArg a) := by unfold cutArg; fun_prop
    have := continuous_quinticStep''.comp (continuous_const.mul (hc.sub continuous_const) :
      Continuous fun x => 4 * (cutArg a x - 7 / 4))
    exact ((this.const_mul 16).const_mul (a ^ 2 / 16)).neg
  exact h

/-- The constant `κ` for which `∫_0^X e^{-bt²/2}(h − κ) = 0`; it is at most `sup|h|`. -/
lemma exists_mean {b X M : ℝ} (hX : 0 < X) {h : ℝ → ℝ} (hc : Continuous h) (hM : ∀ t ∈ Icc 0 X, |h t| ≤ M) :
    ∃ κ : ℝ, |κ| ≤ M ∧ bInt b X (fun t => h t - κ) 0 = 0 := by
  have c1 : Continuous fun t : ℝ => Real.exp (-(b * t ^ 2 / 2)) := by fun_prop
  have c2 : Continuous fun t : ℝ => Real.exp (-(b * t ^ 2 / 2)) * h t := c1.mul hc
  have hI : 0 < ∫ t in (0 : ℝ)..X, Real.exp (-(b * t ^ 2 / 2)) :=
    intervalIntegral.intervalIntegral_pos_of_pos (c1.intervalIntegrable _ _) (fun t => Real.exp_pos _) hX
  obtain ⟨I, hIe⟩ : ∃ I, I = ∫ t in (0 : ℝ)..X, Real.exp (-(b * t ^ 2 / 2)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ t in (0 : ℝ)..X, Real.exp (-(b * t ^ 2 / 2)) * h t := ⟨_, rfl⟩
  rw [← hIe] at hI
  refine ⟨N / I, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hI, div_le_iff₀ hI, hN]
    calc |∫ t in (0 : ℝ)..X, Real.exp (-(b * t ^ 2 / 2)) * h t| ≤ ∫ t in (0 : ℝ)..X, |Real.exp (-(b * t ^ 2 / 2)) * h t| :=
          intervalIntegral.abs_integral_le_integral_abs hX.le
      _ ≤ ∫ t in (0 : ℝ)..X, M * Real.exp (-(b * t ^ 2 / 2)) := by
          refine intervalIntegral.integral_mono_on hX.le (c2.abs.intervalIntegrable _ _)
            ((c1.const_mul M).intervalIntegrable _ _) fun t ht => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hM t ht) (Real.exp_pos _).le
      _ = M * I := by rw [intervalIntegral.integral_const_mul, hIe]
  · unfold bInt
    have e : ∫ t in (0 : ℝ)..X, Real.exp (-(b * t ^ 2 / 2)) * (h t - N / I) = N - N / I * I := by
      rw [hN, hIe, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (c2.intervalIntegrable _ _) ((c1.const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [e, div_mul_cancel₀ _ hI.ne', sub_self, mul_zero]

/-- The Gaussian moment `∫_0^∞e^{-s²/2}(1 + s)⁴ds`. -/
noncomputable def mom4 : ℝ := ∫ s in Ioi (0 : ℝ), ouW 1 s * (1 + s) ^ 4

lemma integrableOn_mom4 {a : ℝ} (ha : 0 < a) : IntegrableOn (fun s => ouW a s * (1 + s) ^ 4) (Ioi 0) := by
  have := isFiniteMeasure_ouMeasure ha
  have hm : MemLp (fun s : ℝ => (1 + s) ^ 4) 2 (ouMeasure a) :=
    memLp_of_poly_growth ha (by fun_prop) (C := 1) (k := 4) fun s hs => by
      rw [one_mul, abs_of_nonneg (by positivity)]
  exact integrableOn_ouW_mul ha (hm.integrable one_le_two)

/-- A function that vanishes on `(0, 1 − 2/a)` and is at most `M(1 + x)²` beyond has norm at most `12√(mom4)Me^{-a/4}`. -/
lemma tail_norm {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (h : ColdProf a μ ν f f' w w') {M : ℝ} (hM : 0 ≤ M) {y : ℝ → ℝ}
    (hm : MemLp (fun x => ((y x : ℝ) : ℂ)) 2 (ouMeasure a)) (h0 : ∀ x, 0 < x → x ≤ 1 - 2 / a → y x = 0)
    (h1 : ∀ x, 1 - 2 / a < x → |y x| ≤ M * (1 + x) ^ 2) :
    ‖R10.toLpOU a (fun x => ((y x : ℝ) : ℂ))‖ ≤ 12 * √mom4 * M * Real.exp (-(a / 4)) := by
  have ha := h.ha0
  have ha4 := h.ha
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = 1 - 2 / a := ⟨_, rfl⟩
  have hx0 : 0 ≤ x₁ := by rw [hx₁, sub_nonneg, div_le_one ha]; linarith
  have hx1 : x₁ ≤ 1 := by rw [hx₁]; have : 0 < 2 / a := by positivity
                          linarith
  have hmom : 0 ≤ mom4 := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (ouW_pos _ _).le (pow_nonneg (by have := mem_Ioi.mp hs; linarith) 4)
  have hint : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) := by
    have h := (EnergyDom.norm_sq_int hm).1
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show ‖((y x : ℝ) : ℂ)‖ ^ 2 * gw a x = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Exact.norm_toLpOU_real hm]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hw : ∀ x, gw a x = ouW a x := fun x => by unfold gw ouW; ring_nf
  have e1 : ∫ x in Ioi (0 : ℝ), y x ^ 2 * gw a x = ∫ x in Ioi x₁, y x ^ 2 * gw a x := by
    have hu : Ioi (0 : ℝ) = Ioc 0 x₁ ∪ Ioi x₁ := (Ioc_union_Ioi_eq_Ioi hx0).symm
    have s1 : Ioc (0 : ℝ) x₁ ⊆ Ioi 0 := fun x hx => hx.1
    have s2 : Ioi x₁ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hx0 hx
    have s3 : Disjoint (Ioc (0 : ℝ) x₁) (Ioi x₁) :=
      disjoint_left.mpr fun x (hx : x ∈ Ioc (0 : ℝ) x₁) (hx' : x ∈ Ioi x₁) => not_lt.mpr hx.2 hx'
    rw [hu, setIntegral_union s3 measurableSet_Ioi (hint.mono_set s1) (hint.mono_set s2)]
    have : ∫ x in Ioc 0 x₁, y x ^ 2 * gw a x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun x hx => by
        beta_reduce; rw [h0 x hx.1 (by rw [← hx₁]; exact hx.2)]; ring]
      simp
    rw [this, zero_add]
  have hi4 := integrableOn_mom4 ha
  have h2 : ∫ x in Ioi x₁, y x ^ 2 * gw a x ≤ ∫ x in Ioi x₁, M ^ 2 * (ouW a x * (1 + x) ^ 4) := by
    refine setIntegral_mono_on (hint.mono_set fun x hx => lt_of_le_of_lt hx0 hx)
      ((hi4.mono_set fun x hx => lt_of_le_of_lt hx0 hx).const_mul _) measurableSet_Ioi fun x hx => ?_
    have h3 := h1 x (by rw [← hx₁]; exact hx)
    have h4 : y x ^ 2 ≤ (M * (1 + x) ^ 2) ^ 2 := by
      rw [← sq_abs (y x)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [hw]
    calc _ ≤ (M * (1 + x) ^ 2) ^ 2 * ouW a x := mul_le_mul_of_nonneg_right h4 (ouW_pos _ _).le
      _ = _ := by ring
  have h3 : ∫ s in Ioi (0 : ℝ), ouW a s * (1 + s) ^ 4 ≤ mom4 := by
    refine setIntegral_mono_on hi4 (integrableOn_mom4 one_pos) measurableSet_Ioi fun s hs => ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by have := mem_Ioi.mp hs; linarith) 4)
    unfold ouW
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ two_pos.le))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have h4 := gauss_poly_tail ha 4 hx0
  have h5 : ouW a x₁ ≤ (3 * Real.exp (-(a / 4))) ^ 2 := by
    have h6 := h.gauss_edge (x := x₁) hx₁.ge
    have h7 : ouW a x₁ = Real.exp (-(a * x₁ ^ 2 / 4)) ^ 2 := by
      unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h7]; exact pow_le_pow_left₀ (Real.exp_pos _).le h6 2
  have h8 : (1 + x₁) ^ 4 ≤ 16 := by
    have : (1 + x₁) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  have hsq : √mom4 ^ 2 = mom4 := Real.sq_sqrt hmom
  rw [e1]
  refine h2.trans ?_
  rw [integral_const_mul]
  have h9 : ouW a x₁ * (1 + x₁) ^ 4 * ∫ s in Ioi (0 : ℝ), ouW a s * (1 + s) ^ 4 ≤
      (3 * Real.exp (-(a / 4))) ^ 2 * 16 * mom4 :=
    mul_le_mul (mul_le_mul h5 h8 (by positivity) (by positivity)) h3
      (setIntegral_nonneg measurableSet_Ioi fun s hs =>
        mul_nonneg (ouW_pos _ _).le (pow_nonneg (by have := mem_Ioi.mp hs; linarith) 4)) (by positivity)
  calc _ ≤ M ^ 2 * ((3 * Real.exp (-(a / 4))) ^ 2 * 16 * mom4) :=
        mul_le_mul_of_nonneg_left (h4.trans h9) (sq_nonneg M)
    _ = (12 * √mom4 * M * Real.exp (-(a / 4))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

set_option maxHeartbeats 1600000 in
/-- **The trial vector for `λ_2`**: there is `Y` in the operator domain with `𝓛Y = 2aY + g`, `‖g‖ ≤ Ca⁵e^{-a/4}` and
`‖Y‖ ≥ ½a^{-1/2}e^{a/4 − 3/2}`. -/
theorem trial_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (h : ColdProf a μ ν f f' w w') (P : CoupledProfile),
    P.μ = μ → (∀ x, 0 < x → P.E x = Real.exp (w x)) → (∀ x, 0 < x → P.F x = Real.exp (w x) * f x) →
    ∃ (Y : (ouDomain h.ha0).prod (ouDomain h.ha0)) (g : H2Space a),
      coupledOp h.ha0 h.hν1 h.hν2 P.Vm P.Bm (P.Cm h.hν0) (P.Rm h.hν0) Y = ((2 * a : ℝ) : ℂ) • (Y : H2Space a) + g ∧
      ‖g‖ ≤ C * a ^ 5 * Real.exp (-(a / 4)) ∧
      1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2) ≤ ‖(Y : H2Space a)‖ := by
  refine ⟨1536 * √mom4 + 20000, by positivity, fun {a μ ν f f' w w'} h P hPμ hPE hPF => ?_⟩
  have ha := h.ha0
  have hν := h.hν0
  have ha4 := h.ha
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν]; linarith [h.hν1]
  have hνi0 : 0 < 1 / ν := by positivity
  have cf := h.contf
  have cf' := h.contf'
  have cw := h.contw
  have cw' := h.contw'
  have cE : Continuous fun x => Real.exp (w x) := Real.continuous_exp.comp cw
  have cc := continuous_cut a
  have cc1 := continuous_cut1 a
  have cc2 := continuous_cut2 a
  obtain ⟨X, hX⟩ : ∃ X, X = 1 - 1 / a := ⟨_, rfl⟩
  have hX0 : 1 / 2 ≤ X := by
    rw [hX]; have : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hX1 : X ≤ 1 := by rw [hX]; have : 0 < 1 / a := by positivity
                         linarith
  -- the source and its mean
  have ch : Continuous fun x => (μ - Real.exp (w x)) * f x := by fun_prop
  have hh : ∀ t ∈ Icc 0 X, |(μ - Real.exp (w t)) * f t| ≤ 40 * a ^ 3 := fun t ht => by
    have := h.react_le ht.1 (by rw [← hX]; exact ht.2)
    rwa [abs_mul, abs_sub_comm, ← abs_mul]
  obtain ⟨κ, hκ, hκ0⟩ := exists_mean (b := a / ν) (by linarith : 0 < X) ch hh
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (μ - Real.exp (w x)) * f x - κ := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℝ → ℝ, g1 = fun x => -(Real.exp (w x) * w' x * f x) + (μ - Real.exp (w x)) * f' x :=
    ⟨_, rfl⟩
  rw [← hg] at hκ0
  have dg : ∀ x, HasDerivAt g (g1 x) x := by
    intro x
    rw [hg, hg1]
    exact ((((h.ode x).2.2.1.exp).const_sub μ).mul (h.ode x).1).sub_const κ |>.congr_deriv (by ring)
  have cg1 : Continuous g1 := by rw [hg1]; fun_prop
  obtain ⟨R, hR⟩ : ∃ R, R = bInt (a / ν) X g := ⟨_, rfl⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := bInt_C2 (b := a / ν) (X := X) dg cg1
  rw [← hR] at u1 u2 u3 u4 u5 hκ0
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ → ℝ, R1 = fun x => a / ν * x * R x - g x := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ → ℝ, R2 = fun x => a / ν * R x + a / ν * x * (a / ν * x * R x - g x) - g1 x := ⟨_, rfl⟩
  have u1' : ∀ x, HasDerivAt R (R1 x) x := by rw [hR1]; exact u1
  have u2' : ∀ x, HasDerivAt R1 (R2 x) x := by rw [hR1, hR2]; exact u2
  have u4' : Continuous R1 := by rw [hR1]; exact u4
  have u5' : Continuous R2 := by rw [hR2]; exact u5
  -- the difference of the fuel component and the even solution
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun x => -(1 / ν * (x * R x)) - κ / a := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ → ℝ, D1 = fun x => -(1 / ν * (R x + x * R1 x)) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ → ℝ, D2 = fun x => -(1 / ν * (2 * R1 x + x * R2 x)) := ⟨_, rfl⟩
  have dD : ∀ x, HasDerivAt D (D1 x) x := by
    intro x
    rw [hD, hD1]
    have h1 : HasDerivAt (fun x => x * R x) (1 * R x + x * R1 x) x := (hasDerivAt_id' x).mul (u1' x)
    exact ((h1.const_mul (1 / ν)).neg.sub_const (κ / a)).congr_deriv (by ring)
  have dD1 : ∀ x, HasDerivAt D1 (D2 x) x := by
    intro x
    rw [hD1, hD2]
    have h1 : HasDerivAt (fun x => x * R1 x) (1 * R1 x + x * R2 x) x := (hasDerivAt_id' x).mul (u2' x)
    exact (((u1' x).add h1).const_mul (1 / ν)).neg.congr_deriv (by ring)
  have cD : Continuous D := by rw [hD]; fun_prop
  have cD1 : Continuous D1 := by rw [hD1]; fun_prop
  have cD2 : Continuous D2 := by rw [hD2]; fun_prop
  -- the equation of `D`
  have key : ∀ x, ν * D2 x - a * x * D1 x - 2 * a * D x =
      2 * ((μ - Real.exp (w x)) * f x) + x * ((μ - Real.exp (w x)) * f' x - Real.exp (w x) * w' x * f x) := by
    intro x
    rw [hD2, hD1, hD, hR2, hR1, hg1, hg]
    beta_reduce
    field_simp
    ring
  have c0 := cut_left ha (show (0 : ℝ) ≤ 1 - 2 / a by rw [sub_nonneg, div_le_one ha]; linarith)
  have zc : ∀ x, X ≤ x → cut a x = 0 ∧ cut1 a x = 0 ∧ cut2 a x = 0 := fun x hx =>
    cut_right ha (by rw [← hX]; exact hx)
  have cn0 := h.st.cnFaU
  have pb0 : PolyBdd (fun x => -(x * f' x)) := by
    obtain ⟨C, k, hC⟩ := cn0.growth; exact ⟨C, k, fun x hx => (hC x hx).1⟩
  have pb1 : PolyBdd (fun x => -(f' x + x * SteadyProfile.f2 a μ ν f f' w x)) := by
    obtain ⟨C, k, hC⟩ := cn0.growth; exact ⟨C, k, fun x hx => (hC x hx).2.1⟩
  have pb2 : PolyBdd (fun x => -(2 * SteadyProfile.f2 a μ ν f f' w x + x * SteadyProfile.f3 a μ ν f f' w w' x)) := by
    obtain ⟨C, k, hC⟩ := cn0.growth; exact ⟨C, k, fun x hx => (hC x hx).2.2⟩
  have q0 : Continuous fun x => cut a x * D x := by fun_prop
  have q1 : Continuous fun x => cut1 a x * D x + cut a x * D1 x := by fun_prop
  have q2 : Continuous fun x => cut2 a x * D x + 2 * cut1 a x * D1 x + cut a x * D2 x := by fun_prop
  have cnU : ClassicalNeumann (fun x => -(x * f' x) - cut a x * D x)
      (fun x => -(f' x + x * SteadyProfile.f2 a μ ν f f' w x) - (cut1 a x * D x + cut a x * D1 x))
      (fun x => -(2 * SteadyProfile.f2 a μ ν f f' w x + x * SteadyProfile.f3 a μ ν f f' w w' x) -
        (cut2 a x * D x + 2 * cut1 a x * D1 x + cut a x * D2 x)) :=
    { deriv1 := fun x hx => (cn0.deriv1 x hx).sub ((hasDerivAt_cut a x).mul (dD x))
      deriv2 := fun x hx => (cn0.deriv2 x hx).sub ((((hasDerivAt_cut1 a x).mul (dD x)).add
        ((hasDerivAt_cut a x).mul (dD1 x))).congr_deriv (by ring))
      cont0 := cn0.cont0.sub q0.continuousOn
      cont1 := cn0.cont1.sub q1.continuousOn
      cont2 := cn0.cont2.sub q2.continuousOn
      neumann := by
        beta_reduce
        rw [c0.1, c0.2.1, h.st.nf, hD1]
        beta_reduce
        rw [hκ0]
        ring
      growth := SteadyProfile.growth_of_polyBdd
        (pb0.sub (polyBdd_of_vanish q0.continuousOn fun x hx => by rw [(zc x hx).1, zero_mul]))
        (pb1.sub (polyBdd_of_vanish q1.continuousOn fun x hx => by
          rw [(zc x hx).1, (zc x hx).2.1, zero_mul, zero_mul, add_zero]))
        (pb2.sub (polyBdd_of_vanish q2.continuousOn fun x hx => by
          rw [(zc x hx).1, (zc x hx).2.1, (zc x hx).2.2]; ring)) }
  have cnV := h.st.cnFaV
  -- the defect
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ → ℝ, e₀ = fun x => 2 * μ * ((1 - cut a x) * f x) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ → ℝ, e₁ = fun x => cut a x * (2 * (Real.exp (w x) * f x) -
      x * ((μ - Real.exp (w x)) * f' x) + x * (Real.exp (w x) * w' x * f x) - (μ - Real.exp (w x)) * D x) -
      ν * (cut2 a x * D x) - 2 * ν * (cut1 a x * D1 x) + a * x * (cut1 a x * D x) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ℝ → ℝ, d₂ = fun x => -(ν⁻¹ * Real.exp (w x) * (cut a x * D x)) := ⟨_, rfl⟩
  obtain ⟨m1, m2, hop⟩ := coupledOp_approx ha h.hν1 h.hν2 hν P cnU cnV (z := 2 * a)
    (d₁ := fun x => e₀ x + e₁ x) (d₂ := d₂)
    (fun x hx => by
      beta_reduce
      rw [hPμ, hPE x hx, hPF x hx, he₀, he₁]
      beta_reduce
      have h1 := SteadyProfile.dilation_u (a := a) (μ := μ) (f := f) (f' := f') (w := w) (w' := w') hν.ne' x
      linear_combination h1 - cut a x * key x)
    (fun x hx => by
      beta_reduce
      rw [hPE x hx, hPF x hx, hd₂]
      beta_reduce
      have h1 := SteadyProfile.dilation_v (a := a) (f := f) (f' := f') (w := w) (w' := w') hν.ne' x
      linear_combination h1)
  refine ⟨_, _, hop, ?_, ?_⟩
  · obtain ⟨G, hGe⟩ : ∃ G, G = Real.exp (-(a / 4)) := ⟨_, rfl⟩
    have hG : 0 < G := by rw [hGe]; exact Real.exp_pos _
    rw [← hGe]
    have ha1 : 1 ≤ a := by linarith
    have p1 : a * G ≤ a ^ 5 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ ha1 (by norm_num)) hG.le
    have p2 : a ^ 2 * G ≤ a ^ 5 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (by norm_num)) hG.le
    have p3 : a ^ 3 * G ≤ a ^ 5 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (by norm_num)) hG.le
    have p5 : 0 ≤ a ^ 5 * G := by positivity
    have hsm : 0 ≤ √mom4 := Real.sqrt_nonneg _
    have p34 : (1 : ℝ) * a ^ 3 ≤ a ^ 4 := by
      rw [show a ^ 4 = a * a ^ 3 by ring]; exact mul_le_mul_of_nonneg_right ha1 (by positivity)
    -- pointwise bounds
    have bg : ∀ t ∈ Icc 0 X, |g t| ≤ 80 * a ^ 3 := fun t ht => by
      rw [hg]; beta_reduce
      have h1 := abs_sub ((μ - Real.exp (w t)) * f t) κ
      linarith [hh t ht]
    have bR : ∀ x, 0 ≤ x → x ≤ X → |R x| ≤ 80 * a ^ 3 := fun x hx hxX => by
      rw [hR]
      exact (abs_bInt_le (M := 80 * a ^ 3) (by positivity) hx hxX fun t ht => bg t ⟨hx.trans ht.1, ht.2⟩).trans
        (mul_le_of_le_one_right (by positivity) (by linarith))
    have bD : ∀ x, 0 ≤ x → x ≤ X → |D x| ≤ 200 * a ^ 3 := fun x hx hxX => by
      rw [hD]; beta_reduce
      have h1 := abs_sub (-(1 / ν * (x * R x))) (κ / a)
      have h2 : |-(1 / ν * (x * R x))| ≤ 160 * a ^ 3 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hνi0, abs_of_nonneg hx]
        calc _ ≤ 2 * (1 * (80 * a ^ 3)) := mul_le_mul hνi (mul_le_mul (hxX.trans hX1) (bR x hx hxX) (abs_nonneg _)
              zero_le_one) (by positivity) (by norm_num)
          _ = _ := by ring
      have h3 : |κ / a| ≤ 40 * a ^ 3 := by
        rw [abs_div, abs_of_pos ha]
        exact (div_le_self (abs_nonneg _) ha1).trans hκ
      linarith
    have bR1 : ∀ x, 0 ≤ x → x ≤ X → |R1 x| ≤ 240 * a ^ 4 := fun x hx hxX => by
      rw [hR1]; beta_reduce
      have h1 := abs_sub (a / ν * x * R x) (g x)
      have h2 : |a / ν * x * R x| ≤ 160 * a ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a / ν), abs_of_nonneg hx]
        have h3 : a / ν ≤ 2 * a := by
          calc a / ν = a * (1 / ν) := by ring
            _ ≤ a * 2 := mul_le_mul_of_nonneg_left hνi ha.le
            _ = 2 * a := by ring
        calc _ ≤ 2 * a * 1 * (80 * a ^ 3) := mul_le_mul (mul_le_mul h3 (hxX.trans hX1) hx (by positivity))
              (bR x hx hxX) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      linarith [bg x ⟨hx, hxX⟩]
    have bD1 : ∀ x, 0 ≤ x → x ≤ X → |D1 x| ≤ 640 * a ^ 4 := fun x hx hxX => by
      rw [hD1]; beta_reduce
      rw [abs_neg, abs_mul, abs_of_pos hνi0]
      have h1 : |R x + x * R1 x| ≤ 320 * a ^ 4 := by
        have h2 := abs_add_le (R x) (x * R1 x)
        have h3 : |x * R1 x| ≤ 240 * a ^ 4 := by
          rw [abs_mul, abs_of_nonneg hx]
          calc _ ≤ 1 * (240 * a ^ 4) := mul_le_mul (hxX.trans hX1) (bR1 x hx hxX) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        linarith [bR x hx hxX]
      calc _ ≤ 2 * (320 * a ^ 4) := mul_le_mul hνi h1 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    -- the two parts of the fuel defect
    have ce0 : Continuous e₀ := by rw [he₀]; fun_prop
    have ce1 : Continuous e₁ := by rw [he₁]; fun_prop
    have ze1 : ∀ x, X ≤ x → e₁ x = 0 := fun x hx => by
      obtain ⟨z1, z2, z3⟩ := zc x hx
      rw [he₁]; beta_reduce; rw [z1, z2, z3]; ring
    have hM : 2 * μ * (16 * a * Real.exp (a / 2)) ≤ 128 * a ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right h.hμ (by positivity : 0 ≤ 32 * a * Real.exp (a / 2))
      have h2 := mul_le_mul_of_nonneg_left h.expAB (by positivity : 0 ≤ 128 * a ^ 3)
      have e : 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) * (32 * a * Real.exp (a / 2)) =
          128 * a ^ 3 * (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
      linarith
    have be0 : ∀ x, 0 ≤ x → |e₀ x| ≤ 2 * μ * (16 * a * Real.exp (a / 2)) * (1 + x) ^ 2 := fun x hx => by
      obtain ⟨b0, b1, -, -⟩ := cut_bounds ha x
      have h1 := h.hfall x hx
      have h0 := h.hf0 x hx
      have hμ0 := h.hμ0
      rw [he₀]; beta_reduce
      rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) h0))]
      calc _ ≤ 2 * μ * (1 * (16 * a * Real.exp (a / 2) * (1 + x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h1 h0 zero_le_one) (by positivity)
        _ = _ := by ring
    have me0 : MemLp (fun x => ((e₀ x : ℝ) : ℂ)) 2 (ouMeasure a) :=
      memLp_complex (memLp_of_poly_growth ha ce0.aestronglyMeasurable fun x hx => be0 x hx.le)
    have me1 : MemLp (fun x => ((e₁ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      obtain ⟨C, k, hC⟩ := polyBdd_of_vanish ce1.continuousOn ze1
      exact memLp_complex (memLp_of_poly_growth ha ce1.aestronglyMeasurable hC)
    have n0 : ‖R10.toLpOU a (fun x => ((e₀ x : ℝ) : ℂ))‖ ≤ 1536 * √mom4 * (a ^ 5 * G) := by
      have h1 := tail_norm h (M := 2 * μ * (16 * a * Real.exp (a / 2))) (by have := h.hμ0; positivity) me0
        (fun x hx hx1 => by rw [he₀]; beta_reduce; rw [(cut_left ha hx1).1]; ring)
        (fun x hx => be0 x (by
          have : 0 ≤ 1 - 2 / a := by rw [sub_nonneg, div_le_one ha]; linarith
          linarith))
      rw [← hGe] at h1
      refine h1.trans ?_
      calc 12 * √mom4 * (2 * μ * (16 * a * Real.exp (a / 2))) * G ≤ 12 * √mom4 * (128 * a ^ 3) * G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) hG.le
        _ = 1536 * √mom4 * (a ^ 3 * G) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p3 (by positivity)
    have n1 : ‖R10.toLpOU a (fun x => ((e₁ x : ℝ) : ℂ))‖ ≤ 20000 * (a ^ 5 * G) := by
      refine norm_le_of_vanish me1 (by linarith) hX1 (by positivity) ze1 fun x hx0 hxX => ?_
      have hxX' : x ≤ 1 - 1 / a := by rw [← hX]; exact hxX.le
      have hx1 : x ≤ 1 := hxX.le.trans hX1
      obtain ⟨b0, b1, -, -⟩ := cut_bounds ha x
      have f2 := h.reactd_le hx0.le hxX'
      obtain ⟨f3, -⟩ := h.Ederiv_le hx0.le hxX'
      obtain ⟨f7, f8, f9⟩ := h.small_coeff hx0.le hxX'
      obtain ⟨f10, f11⟩ := h.cut_edge x
      have f12 := bD x hx0.le hxX.le
      have f13 := bD1 x hx0.le hxX.le
      rw [← hGe] at f2 f3 f7 f8 f9 f10 f11
      have hq1 : Real.exp (-(a * x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hq0 := Real.exp_pos (-(a * x ^ 2 / 4))
      obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(a * x ^ 2 / 4)) := ⟨_, rfl⟩
      rw [← hq] at f2 f10 f11 hq1 hq0 ⊢
      have hE0 := Real.exp_pos (w x)
      have hf0 := h.hf0 x hx0.le
      have hcx : 0 ≤ cut a x * x := mul_nonneg b0 hx0.le
      have hcx1 : cut a x * x ≤ 1 := mul_le_one₀ b1 hx0.le hx1
      have t1 : |cut a x * (2 * (Real.exp (w x) * f x))| * q ≤ 16 * (a * G) := by
        rw [abs_of_nonneg (by positivity)]
        calc _ ≤ 1 * (2 * (8 * a * G)) * 1 := mul_le_mul (mul_le_mul b1 (mul_le_mul_of_nonneg_left f8 zero_le_two)
              (by positivity) zero_le_one) hq1 hq0.le (by positivity)
          _ = _ := by ring
      have t2 : |cut a x * x * ((μ - Real.exp (w x)) * f' x)| * q ≤ 400 * (a ^ 5 * G) := by
        rw [abs_mul, abs_of_nonneg hcx, abs_mul, abs_sub_comm, ← abs_mul, mul_assoc]
        calc _ ≤ 1 * (400 * a ^ 5 * G) := mul_le_mul hcx1 f2 (by positivity) zero_le_one
          _ = _ := by ring
      have t3 : |cut a x * x * (Real.exp (w x) * w' x * f x)| * q ≤ 16 * (a ^ 2 * G) := by
        rw [abs_mul, abs_of_nonneg hcx, abs_mul, abs_mul, abs_of_pos hE0, abs_of_nonneg hf0]
        calc _ ≤ 1 * (16 * a ^ 2 * G) * 1 :=
              mul_le_mul (mul_le_mul hcx1 f3 (by positivity) zero_le_one) hq1 hq0.le (by positivity)
          _ = _ := by ring
      have t4 : |cut a x * ((μ - Real.exp (w x)) * D x)| * q ≤ 1000 * (a ^ 5 * G) := by
        rw [abs_mul, abs_of_nonneg b0, abs_mul, abs_sub_comm]
        calc _ ≤ 1 * (5 * a ^ 2 * G * (200 * a ^ 3)) * 1 :=
              mul_le_mul (mul_le_mul b1 (mul_le_mul f7 f12 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one)
                hq1 hq0.le (by positivity)
          _ = _ := by ring
      have t5 : |ν * (cut2 a x * D x)| * q ≤ 4200 * (a ^ 5 * G) := by
        rw [abs_mul, abs_of_pos hν, abs_mul]
        calc _ = ν * (|cut2 a x| * q * |D x|) := by ring
          _ ≤ 1 * (21 * a ^ 2 * G * (200 * a ^ 3)) :=
              mul_le_mul h.hν2 (mul_le_mul f11 f12 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = _ := by ring
      have t6 : |2 * ν * (cut1 a x * D1 x)| * q ≤ 7680 * (a ^ 5 * G) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ν), abs_mul]
        calc _ = 2 * ν * (|cut1 a x| * q * |D1 x|) := by ring
          _ ≤ 2 * (6 * a * G * (640 * a ^ 4)) :=
              mul_le_mul (by linarith [h.hν2]) (mul_le_mul f10 f13 (abs_nonneg _) (by positivity)) (by positivity)
                zero_le_two
          _ = _ := by ring
      have t7 : |a * x * (cut1 a x * D x)| * q ≤ 1200 * (a ^ 5 * G) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * x), abs_mul]
        calc _ = a * x * (|cut1 a x| * q * |D x|) := by ring
          _ ≤ a * 1 * (6 * a * G * (200 * a ^ 3)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx1 ha.le) (mul_le_mul f10 f12 (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      have e : e₁ x = cut a x * (2 * (Real.exp (w x) * f x)) - cut a x * x * ((μ - Real.exp (w x)) * f' x) +
          cut a x * x * (Real.exp (w x) * w' x * f x) - cut a x * ((μ - Real.exp (w x)) * D x) -
          ν * (cut2 a x * D x) - 2 * ν * (cut1 a x * D1 x) + a * x * (cut1 a x * D x) := by
        rw [he₁]; ring
      obtain ⟨s1, hs1⟩ : ∃ s, s = cut a x * (2 * (Real.exp (w x) * f x)) := ⟨_, rfl⟩
      obtain ⟨s2, hs2⟩ : ∃ s, s = cut a x * x * ((μ - Real.exp (w x)) * f' x) := ⟨_, rfl⟩
      obtain ⟨s3, hs3⟩ : ∃ s, s = cut a x * x * (Real.exp (w x) * w' x * f x) := ⟨_, rfl⟩
      obtain ⟨s4, hs4⟩ : ∃ s, s = cut a x * ((μ - Real.exp (w x)) * D x) := ⟨_, rfl⟩
      obtain ⟨s5, hs5⟩ : ∃ s, s = ν * (cut2 a x * D x) := ⟨_, rfl⟩
      obtain ⟨s6, hs6⟩ : ∃ s, s = 2 * ν * (cut1 a x * D1 x) := ⟨_, rfl⟩
      obtain ⟨s7, hs7⟩ : ∃ s, s = a * x * (cut1 a x * D x) := ⟨_, rfl⟩
      rw [← hs1] at t1 e
      rw [← hs2] at t2 e
      rw [← hs3] at t3 e
      rw [← hs4] at t4 e
      rw [← hs5] at t5 e
      rw [← hs6] at t6 e
      rw [← hs7] at t7 e
      have hab : |e₁ x| ≤ |s1| + |s2| + |s3| + |s4| + |s5| + |s6| + |s7| := by
        rw [e, abs_le]
        constructor <;> linarith [neg_abs_le s1, neg_abs_le s2, neg_abs_le s3, neg_abs_le s4, neg_abs_le s5,
          neg_abs_le s6, neg_abs_le s7, le_abs_self s1, le_abs_self s2, le_abs_self s3, le_abs_self s4, le_abs_self s5,
          le_abs_self s6, le_abs_self s7]
      refine (mul_le_mul_of_nonneg_right hab hq0.le).trans ?_
      have hsum : (|s1| + |s2| + |s3| + |s4| + |s5| + |s6| + |s7|) * q =
          |s1| * q + |s2| * q + |s3| * q + |s4| * q + |s5| * q + |s6| * q + |s7| * q := by ring
      rw [hsum]
      linarith
    have n2 : ‖R10.toLpOU a (fun x => ((d₂ x : ℝ) : ℂ))‖ ≤ 20000 * (a ^ 5 * G) := by
      refine norm_le_of_vanish m2 (by linarith) hX1 (by positivity) (fun x hx => ?_) fun x hx0 hxX => ?_
      · rw [hd₂]; beta_reduce; rw [(zc x hx).1]; ring
      · have hxX' : x ≤ 1 - 1 / a := by rw [← hX]; exact hxX.le
        obtain ⟨b0, b1, -, -⟩ := cut_bounds ha x
        obtain ⟨-, -, f9⟩ := h.small_coeff hx0.le hxX'
        have f12 := bD x hx0.le hxX.le
        rw [← hGe] at f9
        have hq1 : Real.exp (-(a * x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hE0 := Real.exp_pos (w x)
        rw [hd₂]; beta_reduce
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν), abs_of_pos hE0, abs_mul, abs_of_nonneg b0]
        have hνi' : ν⁻¹ ≤ 2 := by rw [← one_div]; exact hνi
        calc _ ≤ 2 * G * (1 * (200 * a ^ 3)) * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul hνi' f9 hE0.le zero_le_two)
                (mul_le_mul b1 f12 (abs_nonneg _) zero_le_one) (by positivity) (by positivity)) hq1 (Real.exp_pos _).le
                (by positivity)
          _ = 400 * (a ^ 3 * G) := by ring
          _ ≤ _ := by linarith
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := (CentralCol.toLpOU_add_le me0 me1).2
      have h2 : (fun x => ((e₀ x + e₁ x : ℝ) : ℂ)) = fun x => ((e₀ x : ℝ) : ℂ) + ((e₁ x : ℝ) : ℂ) := by
        funext x; push_cast; rfl
      show ‖R10.toLpOU a (fun x => ((e₀ x + e₁ x : ℝ) : ℂ))‖ ≤ _
      rw [h2]
      refine h1.trans ?_
      linarith
    · show ‖R10.toLpOU a (fun x => ((d₂ x : ℝ) : ℂ))‖ ≤ _
      refine n2.trans ?_
      have : 0 ≤ 1536 * √mom4 * (a ^ 5 * G) := by positivity
      linarith
  · -- the size
    have e : (cnV.toH ha : Lp ℂ 2 (ouMeasure a)) = R10.toLpOU a (fun x => ((-(x * w' x) - 2 : ℝ) : ℂ)) :=
      (FimiSpec.toLpOU_eq_toH ha cnV fun x _ => rfl).symm
    refine le_trans ?_ (norm_snd_le _)
    show _ ≤ ‖(cnV.toH ha : Lp ℂ 2 (ouMeasure a))‖
    rw [e]
    refine le_norm_of_large (by linarith) (memLp_complex (cnV.memLp0 ha)) fun x hx1 hx2 => ?_
    have h3a : 3 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha two_pos]; linarith
    have h21 : 1 / a ≤ 2 / a := div_le_div_of_nonneg_right (by norm_num) ha.le
    have hxX : x ≤ 1 - 1 / a := by linarith
    have h1 := h.wprime_ge (by linarith) hxX
    have h4 := Real.exp_pos (a * x ^ 2 / 2)
    have h5 : 1 / 2 * Real.exp (a * x ^ 2 / 2) ≤ x * w' x :=
      mul_le_mul (by linarith) h1 h4.le (by linarith)
    rw [show -(x * w' x) - 2 = -(x * w' x + 2) by ring, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-! ### From the trial vectors to the eigenvalues -/

open ThermoBlowup.FimiTwo ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal in
/-- **An approximate eigenvector locates an isolated simple eigenvalue.** Let `λ` be the only eigenvalue in `|z − λ| ≤ r`,
with a rank-one Riesz projection `Π`, let `S(z)` extend `(z − T)⁻¹(I − Π)`, and let `TY = z₀Y + g`, `|z₀ − λ| < r`. If
`‖Π‖, ‖S(z₀)‖ ≤ N`, then `|λ − z₀|‖Y‖ ≤ (1 + |λ − z₀|)N‖g‖`. -/
theorem approx_eigen_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Dm : Submodule ℂ E} {T : Dm →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T (nonEig T) R) (hU : IsOpen (nonEig T))
    (hRd : DifferentiableOn ℂ R (nonEig T)) (hcpt : ∀ z, IsCompactOperator (R z)) {lj z₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (hdisc : ∀ z, dist z lj ≤ r → z ≠ lj → z ∈ nonEig T) (hlj : lj ∉ nonEig T)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lj r : E →ₗ[ℂ] E)) = 1)
    (hz₀ : dist z₀ lj < r) {Sm : ℂ → E →L[ℂ] E}
    (c1 : ∀ z, dist z lj < r → z ≠ lj → Sm z = R z * (1 - rieszP R lj r))
    (c2 : ∀ g, ∃ h : Sm lj g ∈ Dm, lj • Sm lj g - T ⟨Sm lj g, h⟩ = g - rieszP R lj r g)
    (c4 : rieszP R lj r * Sm lj = 0) {Y g : E} (hY : Y ∈ Dm) (hTY : T ⟨Y, hY⟩ = z₀ • Y + g) {N : ℝ}
    (hPi : ‖rieszP R lj r‖ ≤ N) (hSN : ‖Sm z₀‖ ≤ N) :
    ‖lj - z₀‖ * ‖Y‖ ≤ (1 + ‖lj - z₀‖) * N * ‖g‖ := by
  have hS : sphere lj r ⊆ nonEig T := by
    intro w hw
    rw [mem_sphere] at hw
    refine hdisc w hw.le ?_
    rintro rfl
    rw [dist_self] at hw
    linarith
  obtain ⟨-, -, -, -, hTc, -, -⟩ := riesz_package H hU hRd hcpt hr hS
  have hTY' : T ⟨Y, hY⟩ = z₀ • Y + (1 : ℂ) • g := by rw [one_smul]; exact hTY
  obtain ⟨-, ⟨h2, h2'⟩, h3, -⟩ := shifted_column H hU hRd hcpt hr hdisc hlj hrank hz₀ c1 c2 c4 hY hTY'
  obtain ⟨h4, h4'⟩ := hTc ⟨Y, hY⟩
  obtain ⟨V, hV⟩ : ∃ V, V = rieszP R lj r Y := ⟨_, rfl⟩
  have e1 : (lj - z₀) • V = rieszP R lj r g := by
    have h5 : lj • rieszP R lj r Y = rieszP R lj r (T ⟨Y, hY⟩) := h2'.symm.trans h4'
    rw [hTY, map_add, map_smul] at h5
    rw [hV, sub_smul, h5]; abel
  have hN : 0 ≤ N := (norm_nonneg _).trans hPi
  have n1 : ‖lj - z₀‖ * ‖V‖ ≤ N * ‖g‖ := by
    rw [← norm_smul, e1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hPi (norm_nonneg _))
  have n2 : ‖Y‖ ≤ ‖V‖ + N * ‖g‖ := by
    have h6 : Y = V - Sm z₀ g := by rw [← one_smul ℂ (Sm z₀ g), ← h3, hV]; abel
    calc ‖Y‖ = ‖V - Sm z₀ g‖ := by rw [← h6]
      _ ≤ ‖V‖ + ‖Sm z₀ g‖ := norm_sub_le _ _
      _ ≤ _ := by
          have := (ContinuousLinearMap.le_opNorm (Sm z₀) g).trans (mul_le_mul_of_nonneg_right hSN (norm_nonneg g))
          linarith
  have n3 := mul_le_mul_of_nonneg_left n2 (norm_nonneg (lj - z₀))
  calc _ ≤ ‖lj - z₀‖ * (‖V‖ + N * ‖g‖) := n3
    _ = ‖lj - z₀‖ * ‖V‖ + ‖lj - z₀‖ * (N * ‖g‖) := by ring
    _ ≤ N * ‖g‖ + ‖lj - z₀‖ * (N * ‖g‖) := by linarith
    _ = _ := by ring

/-! ### The constructed family -/

/-- `a(14a + 20) ≤ e^{a/2}` for `a ≥ 400`. -/
lemma poly_le_exp {a : ℝ} (ha : 400 ≤ a) : a * (14 * a + 20) ≤ Real.exp (a / 2) := by
  have h1 := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 4
  have e : (a / 2) ^ 4 / (Nat.factorial 4 : ℝ) = a ^ 4 / 384 := by
    norm_num [Nat.factorial]; ring
  rw [e] at h1
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by norm_num)]
  have h2 : 160000 ≤ a ^ 2 := by nlinarith
  have h3 : a * (14 * a + 20) ≤ 15 * a ^ 2 := by nlinarith
  have h4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
  nlinarith [sq_nonneg a]

/-- **The constructed profiles are `ColdProf`** for all large `β`. -/
theorem cold_prof_family : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ColdProf (Dyn.refA ν β) (refMu ν β) ν (Dyn.profF ν β) (Dyn.profF' ν β) (Dyn.profW ν β) (Dyn.profW' ν β) := by
  obtain ⟨β₁, -, h1⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β₂, h2⟩ := steady_profile_family canonColdFamily
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 14) (by norm_num)
  obtain ⟨β₄, h4⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₅, h5⟩ := assembled_mu canonColdFamily
  obtain ⟨β₆, h6⟩ := mZero_spec canonColdFamily
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hβ
  have hode := (h1 ν hν β b1).1
  have hst := h2 β b2 ν hν
  have F := h3 β b3 ν hν
  obtain ⟨-, hfb⟩ := h4 β b4 ν hν
  obtain ⟨hy, -⟩ := h6 β b6 ν hν
  have hmu := h5 β b5 ν hν _ hy
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨a, haa⟩ : ∃ a, a = Dyn.refA ν β := ⟨_, rfl⟩
  have ha : 50000 ≤ a := by rw [haa]; exact F.ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = Pstar a := ⟨_, rfl⟩
  obtain ⟨hPl, hPu⟩ := Pstar_bounds ha1
  rw [← hP] at hPl hPu
  have hsa1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hsa : √a ≤ a := by
    rw [Real.sqrt_le_left ha0.le]; nlinarith
  have hB := Real.exp_pos (a / 2)
  have hPB : Real.exp (a / 2) ≤ P := le_trans (le_mul_of_one_le_left hB.le hsa1) hPl
  have hP4 : P ≤ 4 * a * Real.exp (a / 2) :=
    hPu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsa (by norm_num)) hB.le)
  have hP0 : 0 < P := lt_of_lt_of_le hB hPB
  have hβP : β ≤ P := by rw [hP, haa]; exact F.hPβ
  have hlogP : Real.log P ≤ a := by rw [hP, haa]; exact F.hlogP
  have hlogP2 : a / 2 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; exact hPB
  have hc := innerC0_bounds
  -- the cold cut contains `[0, 1 − 1/a]`
  have hζ : 1 - 1 / a ≤ coldZeta 14 a := by
    unfold coldZeta
    rw [← hP]
    have h7 : (14 * Real.log P + innerC0) / P ≤ 1 / a := by
      rw [div_le_div_iff₀ hP0 ha0]
      have h8 := poly_le_exp (by linarith : 400 ≤ a)
      have h9 : (14 * Real.log P + innerC0) * a ≤ a * (14 * a + 20) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) ha0.le
      linarith
    linarith
  have hcut : ∀ x : ℝ, 0 ≤ x → x ≤ 1 - 1 / a → |x| ≤ coldZeta 14 a ∧ |x| ≤ 1 := fun x hx hx1 => by
    have : 0 < 1 / a := by positivity
    rw [abs_of_nonneg hx]; exact ⟨hx1.trans hζ, by linarith⟩
  have ef : ∀ x, 0 ≤ x → Dyn.profF ν β x = asmF Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) x :=
    fun x hx => by unfold Dyn.profF; rw [abs_of_nonneg hx]
  have ew : ∀ x, 0 ≤ x → Dyn.profW ν β x = asmW Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) x :=
    fun x hx => by unfold Dyn.profW; rw [abs_of_nonneg hx]
  have ef' : ∀ x, 0 ≤ x → Dyn.profF' ν β x = asmF' Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) x :=
    fun x hx => by unfold Dyn.profF'; rw [ite_eq_left hx]
  have ew' : ∀ x, 0 ≤ x → Dyn.profW' ν β x = asmW' Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) x :=
    fun x hx => by unfold Dyn.profW'; rw [ite_eq_left hx]
  have hpb : ∀ {u v : ℝ → ℝ}, (∀ x, 0 ≤ x → u x = v x) → PolyBdd v → PolyBdd u := fun huv hv => by
    obtain ⟨C, k, hC⟩ := hv
    exact ⟨C, k, fun x hx => by rw [huv x hx.le]; exact hC x hx⟩
  rw [← haa]
  have hw0 : Dyn.profW' ν β 0 = 0 := by rw [ew' 0 le_rfl]; exact hst.nw
  refine
    { ha := by linarith
      hν1 := hν.1
      hν2 := hν.2
      ode := by rw [haa]; exact hode
      st :=
        { ode := fun ξ _ => by rw [haa]; exact hode ξ
          nf := by rw [ef' 0 le_rfl]; exact hst.nf
          nw := hw0
          pf := hpb ef hst.pf
          pf' := hpb ef' hst.pf'
          pw := hpb ew hst.pw
          pw' := hpb ew' hst.pw'
          pE := hpb (fun x hx => by beta_reduce; rw [ew x hx]) hst.pE }
      hμ0 := F.hmu.le
      hμ := ?_
      hf0 := fun x hx => by rw [ef x hx]; exact (hfb x hx).1.le
      hf := fun x hx hx1 => ?_
      hfall := fun x hx => ?_
      hE := fun x hx hx1 => ?_
      hw := fun x hx hx1 => ?_ }
  · -- the size of `μ`
    have e1 : (mZero Dyn.canonK Dyn.canonK' β ν).2.2.2.1 = a := by rw [haa]; rfl
    rw [e1] at hmu
    have e2 : mMu Dyn.canonK ν a (mZero Dyn.canonK Dyn.canonK' β ν).2.2.1 = refMu ν β := by rw [haa]; rfl
    rw [e2] at hmu
    obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (-(a / (2 * ν))) := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; exact Real.exp_pos _
    rw [← hA] at hmu ⊢
    have h7 : √(2 * a / (Real.pi * ν)) ≤ 2 * √a := by
      have h8 : 3 / 2 ≤ Real.pi * ν := by nlinarith [Real.pi_gt_three, hν.1]
      calc √(2 * a / (Real.pi * ν)) ≤ √(2 ^ 2 * a) := by
            refine Real.sqrt_le_sqrt ?_
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 ^ 2 * a)
            linarith
        _ = 2 * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h8 : a * √(2 * a / (Real.pi * ν)) * A ≤ 2 * a ^ 2 * A := by
      refine mul_le_mul_of_nonneg_right ?_ hA0.le
      calc a * √(2 * a / (Real.pi * ν)) ≤ a * (2 * a) := mul_le_mul_of_nonneg_left (h7.trans (by linarith)) ha0.le
        _ = 2 * a ^ 2 := by ring
    have h9 : 0 ≤ a * √(2 * a / (Real.pi * ν)) * A := by positivity
    have h10 : 5 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    have h11 := (abs_le.mp hmu).2
    have h12 := mul_le_mul_of_nonneg_right h10 h9
    have h13 : 0 ≤ a ^ 2 * A := by positivity
    linarith
  · -- the fuel on the cold interval
    have h7 : ThermoBlowup.refF Dyn.canonK Dyn.canonK' ν β x ≤ 2 * β := (F.hf x (by rw [← show a = famA Dyn.canonK Dyn.canonK' ν β from haa]; exact (hcut x hx hx1).1)).2
    have h8 : Dyn.profF ν β x = ThermoBlowup.refF Dyn.canonK Dyn.canonK' ν β x := rfl
    rw [h8]; linarith
  · obtain ⟨-, h7, -⟩ := hfb x hx
    rw [ef x hx]
    refine h7.trans ?_
    have e1 : Pstar (mZero Dyn.canonK Dyn.canonK' β ν).2.2.2.1 = P := by rw [hP, haa]; rfl
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · -- the reaction on the cold interval
    obtain ⟨c1, c2⟩ := hcut x hx hx1
    have h7 := (F.hshape x c2).1
    rw [abs_of_nonneg hx] at h7
    have haf : famA Dyn.canonK Dyn.canonK' ν β = a := haa.symm
    rw [haf] at h7
    have h8 := F.hedge.1
    rw [haf, ← hP] at h8
    have h9 := depth_anti (ℓ := 1) ha0.le hx (hx1.trans hζ)
    have h10 := F.hEmax
    rw [haf, ← hP] at h10
    have h11 : ThermoBlowup.refWmax Dyn.canonK Dyn.canonK' ν β ≤ 1 + 2 * Real.log P := by
      have h12 := Real.log_le_log (Real.exp_pos _) h10
      rw [Real.log_exp, Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h12
      have := Real.log_two_lt_d9
      push_cast at h12
      linarith
    have h12 : Dyn.profW ν β x = ThermoBlowup.refW Dyn.canonK Dyn.canonK' ν β x := rfl
    refine Real.exp_le_exp.mpr ?_
    rw [h12]
    linarith [hc.1]
  · -- the temperature slope on the cold interval
    rcases hx.eq_or_lt with rfl | hx0
    · rw [hw0, abs_zero]; positivity
    · have h7 := F.hw' x (by rw [← show a = famA Dyn.canonK Dyn.canonK' ν β from haa]; exact (hcut x hx hx1).1)
      have h8 : ThermoBlowup.refW' Dyn.canonK Dyn.canonK' ν β x = Dyn.profW' ν β x := by
        unfold ThermoBlowup.refW' oddExt Dyn.profW'
        first
          | rfl
          | (rw [ite_eq_left hx]; simp [abs_of_pos hx0, sign_pos hx0])
      rw [h8, show famA Dyn.canonK Dyn.canonK' ν β = a from haa.symm, abs_mul, abs_of_pos hx0] at h7
      have hx2 : x ≤ 1 := by have : 0 < 1 / a := by positivity
                             linarith
      have h9 : a * x ^ 2 / 2 ≤ a / 2 := by nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx2 : x ^ 2 ≤ 1) ha0.le]
      have h10 : x * |Dyn.profW' ν β x| ≤ x * (2 * a * Real.exp (a / 2)) := by
        calc _ ≤ 2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) := h7
          _ = x * (2 * a * (x * Real.exp (a * x ^ 2 / 2))) := by ring
          _ ≤ x * (2 * a * (1 * Real.exp (a / 2))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hx
              exact mul_le_mul hx2 (Real.exp_le_exp.mpr h9) (Real.exp_pos _).le zero_le_one
          _ = _ := by ring
      exact le_of_mul_le_mul_left h10 hx0

/-! ### The rate -/

/-- From the trial vector to the rate: the elementary arithmetic. -/
lemma rate_arith {a P N C₀ K δ y g : ℝ} {m : ℕ} (ha : 400 ≤ a) (hP0 : 0 < P) (hP : P ≤ 4 * √a * Real.exp (a / 2))
    (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hN : N ≤ C₀ * a ^ m) (hN0 : 0 ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ a / 16) (hg0 : 0 ≤ g)
    (h1 : δ * y ≤ (1 + δ) * N * g) (hy : 1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2) ≤ y)
    (hg : g ≤ K * a ^ 5 * Real.exp (-(a / 4))) : δ ≤ 8 * Real.exp (3 / 2) * C₀ * K * a ^ (m + 7) / P := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < √a := Real.sqrt_pos.mpr ha0
  have hss : √a * √a = a := Real.mul_self_sqrt ha0.le
  have h2 : δ * (1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2)) ≤ C₀ * K * a ^ (m + 6) * Real.exp (-(a / 4)) := by
    calc _ ≤ δ * y := mul_le_mul_of_nonneg_left hy hδ0
      _ ≤ (1 + δ) * N * g := h1
      _ ≤ a * (C₀ * a ^ m) * (K * a ^ 5 * Real.exp (-(a / 4))) :=
          mul_le_mul (mul_le_mul (by linarith) hN hN0 ha0.le) hg hg0 (by positivity)
      _ = _ := by ring
  have h3 : 0 ≤ 2 * √a * Real.exp (3 / 2 - a / 4) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have e1 : δ * (1 / 2 * (√a)⁻¹ * Real.exp (a / 4 - 3 / 2)) * (2 * √a * Real.exp (3 / 2 - a / 4)) = δ := by
    have : Real.exp (a / 4 - 3 / 2) * Real.exp (3 / 2 - a / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc _ = δ * ((√a)⁻¹ * √a) * (Real.exp (a / 4 - 3 / 2) * Real.exp (3 / 2 - a / 4)) := by ring
      _ = δ := by rw [this, inv_mul_cancel₀ hs.ne']; ring
  have e2 : C₀ * K * a ^ (m + 6) * Real.exp (-(a / 4)) * (2 * √a * Real.exp (3 / 2 - a / 4)) =
      2 * Real.exp (3 / 2) * C₀ * K * a ^ (m + 6) * √a * Real.exp (-(a / 2)) := by
    have : Real.exp (-(a / 4)) * Real.exp (3 / 2 - a / 4) = Real.exp (3 / 2) * Real.exp (-(a / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = 2 * C₀ * K * a ^ (m + 6) * √a * (Real.exp (-(a / 4)) * Real.exp (3 / 2 - a / 4)) := by ring
      _ = _ := by rw [this]; ring
  rw [e1, e2] at h4
  have h5 : Real.exp (-(a / 2)) ≤ 4 * √a / P := by
    rw [le_div_iff₀ hP0]
    have h6 := mul_le_mul_of_nonneg_left hP (Real.exp_pos (-(a / 2))).le
    have h7 : Real.exp (-(a / 2)) * Real.exp (a / 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ ≤ Real.exp (-(a / 2)) * (4 * √a * Real.exp (a / 2)) := h6
      _ = 4 * √a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by ring
      _ = 4 * √a := by rw [h7, mul_one]
  calc δ ≤ 2 * Real.exp (3 / 2) * C₀ * K * a ^ (m + 6) * √a * Real.exp (-(a / 2)) := h4
    _ ≤ 2 * Real.exp (3 / 2) * C₀ * K * a ^ (m + 6) * √a * (4 * √a / P) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 8 * Real.exp (3 / 2) * C₀ * K * a ^ (m + 6) * (√a * √a) / P := by ring
    _ = _ := by rw [hss, show m + 7 = m + 6 + 1 by ring, pow_succ]; ring

/-- The trial vectors for a realization of `𝓛_β`. -/
theorem trials_real : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν β : ℝ},
    ColdProf (Dyn.refA ν β) (refMu ν β) ν (Dyn.profF ν β) (Dyn.profF' ν β) (Dyn.profW ν β) (Dyn.profW' ν β) →
    ∀ D : ProfileCoupledData ν β (Dyn.refA ν β), ∀ z : ℝ, z = Dyn.refA ν β ∨ z = 2 * Dyn.refA ν β →
      ∃ (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (g : H2Space (Dyn.refA ν β)),
        D.linOp Y = ((z : ℝ) : ℂ) • (Y : H2Space (Dyn.refA ν β)) + g ∧
        ‖g‖ ≤ K * Dyn.refA ν β ^ 5 * Real.exp (-(Dyn.refA ν β / 4)) ∧
        1 / 2 * (√(Dyn.refA ν β))⁻¹ * Real.exp (Dyn.refA ν β / 4 - 3 / 2) ≤ ‖(Y : H2Space (Dyn.refA ν β))‖ := by
  obtain ⟨K₂, hK₂, htwo⟩ := trial_two
  refine ⟨2000 + K₂, by linarith, fun {ν β} hcp D z hz => ?_⟩
  have hPE : ∀ x, 0 < x → D.prof.E x = Real.exp (Dyn.profW ν β x) := fun x hx => by
    rw [D.hE_eq]; unfold profE Dyn.profW; rw [max_eq_left hx.le, abs_of_pos hx]
  have hPF : ∀ x, 0 < x → D.prof.F x = Real.exp (Dyn.profW ν β x) * Dyn.profF ν β x := fun x hx => by
    rw [D.hF_eq]; beta_reduce; unfold profE Dyn.profW Dyn.profF; rw [max_eq_left hx.le, abs_of_pos hx]
  have hp : 0 ≤ Dyn.refA ν β ^ 5 := pow_nonneg hcp.ha0.le 5
  rcases hz with hz | hz
  · subst hz
    obtain ⟨Y, g, t1, t2, t3⟩ := trial_one hcp D.prof D.hμ_eq hPE hPF
    exact ⟨Y, g, t1, t2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (Real.exp_pos _).le), t3⟩
  · subst hz
    obtain ⟨Y, g, t1, t2, t3⟩ := htwo hcp D.prof D.hμ_eq hPE hPF
    exact ⟨Y, g, t1, t2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (Real.exp_pos _).le), t3⟩

open ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal in
/-- The rate at one profile. -/
lemma rate_at {ν β : ℝ} (D : ProfileCoupledData ν β (Dyn.refA ν β)) (ha : 400 ≤ Dyn.refA ν β) {l z C₀ K : ℝ} {m : ℕ}
    (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hz : |l - z| ≤ Dyn.refA ν β / 16)
    (e1 : (l : ℂ) ∉ nonEig D.linOp)
    (e2 : ∀ w, dist w (l : ℂ) ≤ Dyn.refA ν β / 8 → w ≠ (l : ℂ) → w ∈ nonEig D.linOp)
    (e3 : Module.finrank ℂ (LinearMap.range (rieszP D.res (l : ℂ) (Dyn.refA ν β / 8) :
      H2Space (Dyn.refA ν β) →ₗ[ℂ] H2Space (Dyn.refA ν β))) = 1)
    (e4 : ∀ w, dist w (l : ℂ) < Dyn.refA ν β / 8 → w ≠ (l : ℂ) → cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) w =
      D.res w * (1 - rieszP D.res (l : ℂ) (Dyn.refA ν β / 8)))
    (e5 : ∀ g, ∃ h : cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) (l : ℂ) g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      (l : ℂ) • cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) (l : ℂ) g -
        D.linOp ⟨cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) (l : ℂ) g, h⟩ = g - rieszP D.res (l : ℂ) (Dyn.refA ν β / 8) g)
    (e7 : rieszP D.res (l : ℂ) (Dyn.refA ν β / 8) * cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) (l : ℂ) = 0)
    (nPi : ‖rieszP D.res (l : ℂ) (Dyn.refA ν β / 8)‖ ≤ C₀ * Dyn.refA ν β ^ m)
    (nS : ‖cauchyRes D.res (l : ℂ) (Dyn.refA ν β / 8) ((z : ℝ) : ℂ)‖ ≤ C₀ * Dyn.refA ν β ^ m)
    (hY : ∃ (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (g : H2Space (Dyn.refA ν β)),
        D.linOp Y = ((z : ℝ) : ℂ) • (Y : H2Space (Dyn.refA ν β)) + g ∧
        ‖g‖ ≤ K * Dyn.refA ν β ^ 5 * Real.exp (-(Dyn.refA ν β / 4)) ∧
        1 / 2 * (√(Dyn.refA ν β))⁻¹ * Real.exp (Dyn.refA ν β / 4 - 3 / 2) ≤ ‖(Y : H2Space (Dyn.refA ν β))‖) :
    |l - z| ≤ 8 * Real.exp (3 / 2) * C₀ * K * Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β := by
  obtain ⟨Y, g, hop, hg, hYn⟩ := hY
  have ha0 : 0 < Dyn.refA ν β := by linarith
  obtain ⟨hPl, hPu⟩ := Pstar_bounds (by linarith : 1 ≤ Dyn.refA ν β)
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by positivity) hPl
  have hdz : dist ((z : ℝ) : ℂ) (l : ℂ) ≤ Dyn.refA ν β / 16 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hz
  have h11 := approx_eigen_rate D.hres D.hres_open D.hres_diff D.hres_cpt (by positivity : 0 < Dyn.refA ν β / 8) e2 e1 e3
    (lt_of_le_of_lt hdz (by linarith)) e4 e5 e7 Y.2 (g := g) hop nPi nS
  have e : ‖(l : ℂ) - ((z : ℝ) : ℂ)‖ = |l - z| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [e] at h11
  exact rate_arith ha hP0 hPu hC hK le_rfl (by positivity) (abs_nonneg _) hz (norm_nonneg _) h11 hYn hg

open ThermoBlowup.Modes ThermoBlowup.FrameCol ThermoBlowup.FimiRed ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal in
set_option maxHeartbeats 1600000 in
/-- **Rate for the two frame eigenvalues** (paper, the paragraph after the definition of `ϖ_j`, and remark (1) at the end of
Part VII). For each fixed diffusivity `1 < ν⁻¹ < 1 + ε_*` the frame eigenvalues `λ_1, λ_2` of the constructed family satisfy
`|λ_1 − a| + |λ_2 − 2a| ≤ Ca^n/P` for all large `β`. -/
theorem frame_rate_family : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ lam : ℕ → ℝ → ℝ, FrameEigenvalues ν lam → ∃ (C : ℝ) (n : ℕ) (β₀ : ℝ), 1 ≤ C ∧ ∀ β ≥ β₀,
      |lam 1 β - Dyn.refA ν β| + |lam 2 β - 2 * Dyn.refA ν β| ≤ C * Dyn.refA ν β ^ n / Dyn.refP ν β := by
  obtain ⟨ε₁, hε₁, h1⟩ := named_eigenvalues_family
  obtain ⟨ε₂, hε₂, h2⟩ := fimiv7_reduced_family isPinWeight_pinWeight
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 lam hlam => ?_⟩
  obtain ⟨hν, lamN, hn⟩ := h1 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂]))
  obtain ⟨-, lamR, ht1, ht2, hred⟩ := h2 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂]))
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  obtain ⟨C₁, d₁, β₁, hC₁, hd₁, h3⟩ := HalfDisc.prepared_reduced_family isPinWeight_pinWeight hν.1 hν.2 hn (M := 0)
    (H := 6) (J := 0) (Kg := 0) le_rfl le_rfl le_rfl le_rfl
  obtain ⟨C₂, d₂, β₂, hC₂, hd₂, h4⟩ := hred (M := 0) (H := 6) (J := 0) (Kg := 0) le_rfl le_rfl le_rfl le_rfl
  obtain ⟨β₃, h5⟩ := cold_prof_family
  obtain ⟨β₄, h6⟩ := frame_unique hlam hn.frame
  obtain ⟨Cf, nf, β₅, -, h7⟩ := hn.frame.eig
  obtain ⟨β₆, h8⟩ := Metric.tendsto_atTop.mp ht1 (1 / 16) (by norm_num)
  obtain ⟨β₇, h9⟩ := Metric.tendsto_atTop.mp ht2 (1 / 16) (by norm_num)
  obtain ⟨K, hK0, htr⟩ := trials_real
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈d₁⌉₊ + ⌈d₂⌉₊ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ := ⟨_, rfl⟩
  have hC00 : 0 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨16 * Real.exp (3 / 2) * C₀ * K + 1, m + 7, max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (max β₆ β₇)), ?_,
    fun β hβ => ?_⟩
  · have : 0 ≤ 16 * Real.exp (3 / 2) * C₀ * K := by positivity
    linarith
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5, b6, b7⟩ := hβ
  have hcp := h5 β b3 ν hνI
  obtain ⟨⟨D⟩, hfr⟩ := h7 β b5
  obtain ⟨-, hD⟩ := h4 β b2
  obtain ⟨-, hDj⟩ := hD D
  have hu := h6 β b4
  have h8' := h8 β b6
  have h9' := h9 β b7
  rw [Real.dist_eq] at h8' h9'
  have ha4 : 400 ≤ Dyn.refA ν β := hcp.ha
  have ha0 : 0 < Dyn.refA ν β := by linarith
  have ha1 : 1 ≤ Dyn.refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by positivity) (Pstar_bounds ha1).1
  have hpow : ∀ {d : ℝ} {k : ℕ}, ⌈d⌉₊ ≤ k → Dyn.refA ν β ^ d ≤ Dyn.refA ν β ^ k := fun {d k} hdk => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha1 ((Nat.le_ceil d).trans (by exact_mod_cast hdk))
  have r1 : |lamR .frame1 β - Dyn.refA ν β| ≤ Dyn.refA ν β / 16 := by
    have e : lamR .frame1 β - Dyn.refA ν β = (lamR .frame1 β / Dyn.refA ν β - 1) * Dyn.refA ν β := by field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    linarith [mul_le_mul_of_nonneg_right h8'.le ha0.le]
  have r2 : |lamR .frame2 β - 2 * Dyn.refA ν β| ≤ Dyn.refA ν β / 16 := by
    have e : lamR .frame2 β - 2 * Dyn.refA ν β = (lamR .frame2 β / Dyn.refA ν β - 2) * Dyn.refA ν β := by field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    linarith [mul_le_mul_of_nonneg_right h9'.le ha0.le]
  -- the two eigenvalues are the named ones
  have hin : ∀ {l : ℝ} {j : ℕ}, j ∈ ({1, 2} : Finset ℕ) → (l : ℂ) ∉ nonEig D.linOp →
      |l - j * Dyn.refA ν β| ≤ Dyn.refA ν β / 16 → l = frameLam lamN j β := by
    intro l j hj hl hd
    obtain ⟨a2, -, -⟩ := hfr D j hj
    refine Complex.ofReal_injective ((a2 _ ?_).mp hl)
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have q1 : lamR .frame1 β = frameLam lamN 1 β :=
    hin (by simp) (hDj .frame1 (Or.inl rfl)).1 (by rw [Nat.cast_one, one_mul]; exact r1)
  have q2 : lamR .frame2 β = frameLam lamN 2 β :=
    hin (by simp) (hDj .frame2 (Or.inr rfl)).1 (by rw [Nat.cast_ofNat]; exact r2)
  have q1' : frameLam lamN 1 β = lamN .frame1 β := by simp [frameLam]
  have q2' : frameLam lamN 2 β = lamN .frame2 β := by simp [frameLam]
  -- one eigenvalue
  have main : ∀ (i : ModeIdx), (i = .frame1 ∨ i = .frame2) → ∀ z : ℝ, lamR i β = lamN i β →
      (z = Dyn.refA ν β ∨ z = 2 * Dyn.refA ν β) → |lamR i β - z| ≤ Dyn.refA ν β / 16 →
      |lamR i β - z| ≤ 8 * Real.exp (3 / 2) * C₀ * K * Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β := by
    intro i hi z heq hz' hz
    have hr := hDj i hi
    dsimp only at hr
    obtain ⟨e1, e2, e3, e4, e5, -, e7, e8, -⟩ := hr
    have hdz : dist ((z : ℝ) : ℂ) (lamR i β : ℂ) ≤ Dyn.refA ν β / 16 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hz
    have nPi : ‖rieszP D.res (lamR i β : ℂ) (Dyn.refA ν β / 8)‖ ≤ C₀ * Dyn.refA ν β ^ m := by
      have h10 := (h3 β b1 D i hi _ (Or.inr rfl)).1
      rw [← heq] at h10
      exact h10.trans (mul_le_mul (by rw [hC₀]; linarith) (hpow (by omega)) (Real.rpow_nonneg ha0.le _) hC00)
    have nS : ‖cauchyRes D.res (lamR i β : ℂ) (Dyn.refA ν β / 8) ((z : ℝ) : ℂ)‖ ≤ C₀ * Dyn.refA ν β ^ m :=
      (e8 _ hdz).trans (mul_le_mul (by rw [hC₀]; linarith) (hpow (by omega)) (Real.rpow_nonneg ha0.le _) hC00)
    exact rate_at D ha4 hC00 hK0 hz e1 e2 e3 e4 e5 e7 nPi nS (htr hcp D z hz')
  have s1 := main .frame1 (Or.inl rfl) _ (q1.trans q1') (Or.inl rfl) r1
  have s2 := main .frame2 (Or.inr rfl) _ (q2.trans q2') (Or.inr rfl) r2
  rw [hu 1 (by simp), hu 2 (by simp), ← q1, ← q2]
  have h12 : 0 ≤ Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β := by positivity
  calc _ ≤ 8 * Real.exp (3 / 2) * C₀ * K * Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β +
        8 * Real.exp (3 / 2) * C₀ * K * Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β := add_le_add s1 s2
    _ = 16 * Real.exp (3 / 2) * C₀ * K * (Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β) := by ring
    _ ≤ (16 * Real.exp (3 / 2) * C₀ * K + 1) * (Dyn.refA ν β ^ (m + 7) / Dyn.refP ν β) :=
        mul_le_mul_of_nonneg_right (by linarith) h12
    _ = _ := by ring

/-! ### The frame factors -/

/-- `N₀(a) ≤ P` for all large `β`. -/
lemma poly_le_scale {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (N₀ : PosPoly) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, N₀.eval (Dyn.refA ν β) / Dyn.refP ν β < 1 := by
  have h2 : Tendsto (fun β => ∑ k ∈ Finset.range (N₀.deg + 1),
      N₀.coeff k * (Dyn.refA ν β ^ k / Dyn.refP ν β)) atTop (𝓝 (∑ k ∈ Finset.range (N₀.deg + 1), N₀.coeff k * 0)) :=
    tendsto_finsetSum _ fun k _ => (FimiSpec.pow_div_scale hν k).const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at h2
  obtain ⟨β₀, h⟩ := eventually_atTop.mp ((tendsto_order.1 h2).2 1 one_pos)
  refine ⟨β₀, fun β hβ => ?_⟩
  have h3 := h β hβ
  have e : N₀.eval (Dyn.refA ν β) / Dyn.refP ν β =
      ∑ k ∈ Finset.range (N₀.deg + 1), N₀.coeff k * (Dyn.refA ν β ^ k / Dyn.refP ν β) := by
    unfold PosPoly.eval
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]; exact h3

/-- **The frame factors are bounded** (consequence of the rate stated in the paper): `δ_1 log P ≤ 2 + o(1)`, and
`ϖ_j = (N₀(a)P)^{Lδ_j}` is bounded for `j = 1, 2` and every polynomial `N₀`. -/
theorem frame_factors_bounded : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ lam : ℕ → ℝ → ℝ, FrameCol.FrameEigenvalues ν lam →
      (∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, frameDelta ν β (lam 1 β) * Real.log (Dyn.refP ν β) ≤ 2 + ε) ∧
      ∀ N₀ : PosPoly, ∃ β₀ : ℝ, ∀ β ≥ β₀,
        frameVarpi ν β (lam 1 β) N₀ ≤ Real.exp 12 ∧ frameVarpi ν β (lam 2 β) N₀ ≤ Real.exp 8 := by
  obtain ⟨ε₁, hε₁, h1⟩ := frame_rate_family
  obtain ⟨ε₂, hε₂, h2⟩ := FrameCol.frame_eigenvalues_family
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 lam hlam => ?_⟩
  obtain ⟨C, n, β₁, hC, h3⟩ := h1 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂])) lam hlam
  obtain ⟨hν, -⟩ := h2 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂]))
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨β₂, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hδ : ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, frameDelta ν β (lam 1 β) * Real.log (Dyn.refP ν β) ≤ 2 + ε := by
    intro ε hε
    obtain ⟨β₃, h5⟩ := family_a_mu_large canonColdFamily 0 (half_pos hε)
    have h6 := (FimiSpec.pow_div_scale hνI n).const_mul C
    rw [mul_zero] at h6
    obtain ⟨β₄, h7⟩ := eventually_atTop.mp ((tendsto_order.1 h6).2 (ε / 2) (half_pos hε))
    refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β hβ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
    have F := h4 β b2 ν hνI
    have ha : 50000 ≤ Dyn.refA ν β := F.ha
    have ha0 : 0 < Dyn.refA ν β := by linarith
    have hP8 : 10 ^ 8 ≤ Dyn.refP ν β := F.hPb
    have hlogP : Real.log (Dyn.refP ν β) ≤ Dyn.refA ν β := F.hlogP
    have hL0 : 0 < Real.log (Dyn.refP ν β) := Real.log_pos (by linarith)
    obtain ⟨-, hμ0, hμ1⟩ := h5 β b3 ν hνI
    have hμ0' : 0 < refMu ν β := hμ0
    have hμ1' : refMu ν β ≤ ε / 2 := hμ1
    have r1 := h3 β b1
    have r2 : |lam 1 β - Dyn.refA ν β| ≤ ε / 2 := by
      have r3 := h7 β b4
      have e : C * (Dyn.refA ν β ^ n / Dyn.refP ν β) = C * Dyn.refA ν β ^ n / Dyn.refP ν β := by ring
      rw [e] at r3
      linarith [abs_nonneg (lam 2 β - 2 * Dyn.refA ν β)]
    unfold frameDelta
    rw [add_mul, div_mul_cancel₀ _ hL0.ne']
    have h8 : max 0 (1 - (lam 1 β - refMu ν β) / Dyn.refA ν β) ≤ ε / Dyn.refA ν β := by
      refine max_le (by positivity) ?_
      have e : 1 - (lam 1 β - refMu ν β) / Dyn.refA ν β = (Dyn.refA ν β - lam 1 β + refMu ν β) / Dyn.refA ν β := by
        field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      linarith [neg_abs_le (lam 1 β - Dyn.refA ν β)]
    have h9 : max 0 (1 - (lam 1 β - refMu ν β) / Dyn.refA ν β) * Real.log (Dyn.refP ν β) ≤ ε := by
      calc _ ≤ ε / Dyn.refA ν β * Dyn.refA ν β := mul_le_mul h8 hlogP hL0.le (by positivity)
        _ = ε := div_mul_cancel₀ _ ha0.ne'
    linarith
  refine ⟨hδ, fun N₀ => ?_⟩
  obtain ⟨β₃, h5⟩ := hδ 1 one_pos
  obtain ⟨β₄, h6⟩ := poly_le_scale hνI N₀
  obtain ⟨β₅, h7⟩ := CentralCol.varpi_two_le hνI hlam N₀
  refine ⟨max (max β₂ β₃) (max β₄ β₅), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b2, b3⟩, b4, b5⟩ := hβ
  refine ⟨?_, h7 β b5⟩
  have F := h4 β b2 ν hνI
  have ha : 50000 ≤ Dyn.refA ν β := F.ha
  have ha0 : 0 < Dyn.refA ν β := by linarith
  have hP8 : 10 ^ 8 ≤ Dyn.refP ν β := F.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hL0 : 0 < Real.log (Dyn.refP ν β) := Real.log_pos (by linarith)
  have hNP : N₀.eval (Dyn.refA ν β) ≤ Dyn.refP ν β := by
    have := h6 β b4
    rw [div_lt_one hP0] at this
    exact this.le
  have hN0 := N₀.eval_pos ha0.le
  have h8 := h5 β b3
  have hδ0 : 0 ≤ frameDelta ν β (lam 1 β) := by
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (by positivity)
  unfold frameVarpi
  have hb : N₀.eval (Dyn.refA ν β) * Dyn.refP ν β ≤ Dyn.refP ν β ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := mul_le_mul_of_nonneg_right hNP hP0.le
    have e : Dyn.refP ν β ^ 2 = Dyn.refP ν β * Dyn.refP ν β := by ring
    linarith
  have hLi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [hν.1]
  have he0 : 0 ≤ ν⁻¹ * frameDelta ν β (lam 1 β) := mul_nonneg (inv_pos.mpr hν0).le hδ0
  refine (Real.rpow_le_rpow (by positivity) hb he0).trans ?_
  rw [← Real.rpow_mul hP0.le, Real.rpow_def_of_pos hP0]
  refine Real.exp_le_exp.mpr ?_
  have h10 := mul_le_mul hLi h8 (mul_nonneg hδ0 hL0.le) zero_le_two
  calc Real.log (Dyn.refP ν β) * (2 * (ν⁻¹ * frameDelta ν β (lam 1 β))) =
        2 * (ν⁻¹ * (frameDelta ν β (lam 1 β) * Real.log (Dyn.refP ν β))) := by ring
    _ ≤ 2 * (2 * (2 + 1)) := mul_le_mul_of_nonneg_left h10 zero_le_two
    _ = 12 := by norm_num

end ThermoBlowup.FrameRate
