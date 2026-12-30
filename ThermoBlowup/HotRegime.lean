/-
# Lemma `hotv3:construction` in the paper's regime

This file instantiates the abstract hot half-line theorem (`HotData.hot_bvp`) for the paper's
parameters:

> Throughout, `ν ∈ [1/2, 1]`, `L = ν⁻¹`. Fix a large `β`, put `Z = 6 log β`, let `a ≍ log β`,
> `P = P_*(a) ≍ βa`, `R = 1 + (Z - c₀)/P`, `0 < μ ≤ C₀a/β`, `|λ - 1| ≤ 1/10`, `|s| ≤ 1`,
> `A = ϑ(λ(Z - s))`, `q₊ = ½λ²e^{-A}`, `w₊ = log(νP²q₊)`, `b_* = P²A/a`. Put
> `m = e^{-ax²/2}`, `v_a(x) = -2a m(x)⁻¹∫_x^∞ m`, `W(x) = w₊ + ∫_R^x v_a`.

It proves the Mills bounds `hotv3:Mills` (`-2/x ≤ v_a ≤ -2/x + 2/(ax³)`), the bound
`ϑ(η) ≤ C₊e^{-η/√2}` (so `A ≤ 6β^{-3.8}`), the envelope of `e^W`, and checks every field of
`HotData` with the explicit constants `C_w = 3`, `M = 6`, `C_E = 2P²`, `κ₀ = P/5`,
`κ = P/20`, `δ = β^{-1.7}`. The result `hot_region_bvp` is Lemma `hotv3:construction` without
its parameter derivatives: existence and uniqueness in the class
`sup x²|ω'| ≤ β^{-1.7}`, `sup x|σ| ≤ 6`, the bounds `hotv3:temperature` and `hotv3:fuel`, the exact
edge identity `hotv3:edgeexact`, and the values in `hotv3:edgefuel` and
`hotv3:edgetemperature`.
-/
import ThermoBlowup.HotTemperature
import ThermoBlowup.ColdRegionEdge
import ThermoBlowup.InnerProfile

open Real Set Filter Topology MeasureTheory intervalIntegral BoundedContinuousFunction

namespace ThermoBlowup

/-! ### The exponential bound for the inner profile -/

/-- **`ϑ(η) ≤ C₊e^{-η/√2}`** for `η ≥ 0`. -/
lemma innerTheta_le_exp {η : ℝ} (hη : 0 ≤ η) : innerTheta η ≤ Cplus * exp (-(η / √2)) := by
  have hpos := innerTheta_pos η
  have hle := innerTheta_le_one hη
  have h := thetaInv_eq_cplusG hpos hle
  rw [thetaInv_innerTheta] at h
  set u := innerTheta η with hu
  have hG : cplusG u ≤ logCplus := by
    unfold cplusG logCplus
    have hmem : u ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hpos.le, hle⟩
    have h1 : IntervalIntegrable cplusIntegrand volume 0 u :=
      (integrableOn_cplusIntegrand.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)).intervalIntegrable
    have h2 : IntervalIntegrable cplusIntegrand volume u 1 :=
      (integrableOn_cplusIntegrand.mono_set
        (uIcc_subset_uIcc hmem right_mem_uIcc)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ v in (0 : ℝ)..u, cplusIntegrand v := by
      rw [intervalIntegral.integral_of_le hpos.le]
      exact setIntegral_nonneg measurableSet_Ioc fun v hv => cplusIntegrand_nonneg hv.1
    linarith
  have hs2 : 0 < √2 := by positivity
  have hlog : log u ≤ logCplus - η / √2 := by
    have e : η / √2 = cplusG u - log u := by
      rw [h]; field_simp
    linarith
  calc u = exp (log u) := (exp_log hpos).symm
    _ ≤ exp (logCplus - η / √2) := exp_le_exp.mpr hlog
    _ = Cplus * exp (-(η / √2)) := by rw [sub_eq_add_neg, exp_add]; rfl

/-! ### The free temperature slope -/

/-- The reaction-free temperature slope `v_a(x) = -2a m(x)⁻¹ ∫_x^∞ m`, `m = e^{-ax²/2}`. -/
noncomputable def vA (a x : ℝ) : ℝ := -(2 * a) * back (fun x => a * x ^ 2 / 2) (fun _ => 1) x

lemma integrableOn_gauss_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(a * t ^ 2 / 2)) * (fun _ : ℝ => (1 : ℝ)) t) (Ioi x) :=
  (backKernel_gauss ha hx.le).integrableOn_back continuousOn_const (G := 1 / (a * x))
    (fun t ht => by
      rw [abs_one, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left ht ha.le) le_rfl

/-- `v_a' = axv_a + 2a`, i.e. `(m v_a)' = 2am`. -/
lemma hasDerivAt_vA {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (vA a) (a * x * vA a x + 2 * a) x := by
  have h := (backKernel_gauss ha zero_le_one).hasDerivAt_back (g := fun _ => (1 : ℝ))
    continuous_const (integrableOn_gauss_one ha one_pos) x
  have h2 := h.const_mul (-(2 * a))
  unfold vA
  refine h2.congr_deriv ?_
  ring

lemma continuous_vA {a : ℝ} (ha : 0 < a) : Continuous (vA a) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_vA ha x).continuousAt

lemma vA_nonpos {a : ℝ} (ha : 0 < a) (x : ℝ) : vA a x ≤ 0 := by
  unfold vA
  have := BackKernel.back_nonneg (K := fun x => a * x ^ 2 / 2) (g := fun _ => (1 : ℝ)) (x := x)
    fun _ _ => zero_le_one
  nlinarith

/-- **Mills, lower bound**: `v_a(x) ≥ -2/x` for `x > 0`. -/
lemma vA_ge {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : -(2 / x) ≤ vA a x := by
  have h := (backKernel_gauss ha hx.le).abs_back_le (g := fun _ => (1 : ℝ)) le_rfl
    (G := 1 / (a * x)) (fun t ht => by
      rw [abs_one, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left ht ha.le)
  have h1 := (le_abs_self _).trans h
  unfold vA
  have e : -(2 / x) = -(2 * a) * (1 / (a * x)) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonpos_left h1 (by linarith)

/-- **Mills, upper bound** `hotv3:Mills`: `v_a(x) ≤ -2/x + 2/(ax³)` for `x > 0`
(by comparison with the subsolution `1/(at) - 1/(a²t³)` of `y' = aty - 1`). -/
lemma vA_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : vA a x ≤ -(2 / x) + 2 / (a * x ^ 3) := by
  set K₀ := fun x : ℝ => a * x ^ 2 / 2 with hK₀
  have hB := backKernel_gauss ha hx.le
  set y := back K₀ (fun _ => (1 : ℝ)) with hy
  set φ := fun t : ℝ => 1 / (a * t) - 1 / (a ^ 2 * t ^ 3) with hφ
  set g := fun t : ℝ => 3 / (a ^ 2 * t ^ 4) with hg
  have hyd : ∀ t, HasDerivAt y (a * t * y t - 1) t := fun t =>
    (backKernel_gauss ha zero_le_one).hasDerivAt_back (g := fun _ => (1 : ℝ))
      continuous_const (integrableOn_gauss_one ha one_pos) t
  have hφd : ∀ t, 0 < t → HasDerivAt φ (-(1 / (a * t ^ 2)) + 3 / (a ^ 2 * t ^ 4)) t := by
    intro t ht
    have h1 := ((hasDerivAt_id' t).const_mul a).inv (by positivity : a * t ≠ 0)
    have h2 := ((hasDerivAt_pow 3 t).const_mul (a ^ 2)).inv (by positivity : a ^ 2 * t ^ 3 ≠ 0)
    have h3 := h1.sub h2
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
      ring
    · filter_upwards with s
      simp only [hφ, one_div, Pi.sub_apply, Pi.inv_apply]
  have hud : ∀ t ≥ x, HasDerivAt (fun t => y t - φ t) (a * t * (y t - φ t) - g t) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht
    refine ((hyd t).sub (hφd t ht0)).congr_deriv ?_
    simp only [hφ, hg]
    field_simp
    ring
  have hgint : IntegrableOn (fun t => exp (-K₀ t) * g t) (Ioi x) := by
    refine hB.integrableOn_back (fun t ht => ?_) (G := 3 / (a ^ 3 * x ^ 5)) (fun t ht => ?_) le_rfl
    · have ht0 : 0 < t := hx.trans_le ht
      have hc : ContinuousAt (fun t : ℝ => 3 / (a ^ 2 * t ^ 4)) t :=
        ContinuousAt.div (f := fun _ : ℝ => (3 : ℝ)) (g := fun t : ℝ => a ^ 2 * t ^ 4)
          continuousAt_const (by fun_prop) (by positivity)
      exact hc.continuousWithinAt
    · have ht0 : 0 < t := hx.trans_le ht
      simp only [hg]
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have h1 : x ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ hx.le ht 5
      have e : 3 / (a ^ 3 * x ^ 5) * (a * t) * (a ^ 2 * t ^ 4) = 3 * t ^ 5 / x ^ 5 := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
  have hbdd : ∀ t ≥ x, |y t - φ t| ≤ 1 / (a * x) + (1 / (a * x) + 1 / (a ^ 2 * x ^ 3)) := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht
    have h1 := (backKernel_gauss ha ht0.le).abs_back_le (g := fun _ => (1 : ℝ)) le_rfl
      (G := 1 / (a * t)) (fun s hs => by
        rw [abs_one, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_left hs ha.le)
    have h2 : 1 / (a * t) ≤ 1 / (a * x) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht ha.le)
    have h3 : |φ t| ≤ 1 / (a * x) + 1 / (a ^ 2 * x ^ 3) := by
      simp only [hφ]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_pos (by positivity)]; exact h2
      · rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht 3) (sq_nonneg a))
    calc |y t - φ t| ≤ |y t| + |φ t| := abs_sub _ _
      _ ≤ _ := add_le_add (h1.trans h2) h3
  have heq := hB.back_unique hgint hud hbdd
  have hnn : 0 ≤ back K₀ g x :=
    BackKernel.back_nonneg fun t ht => by
      have : 0 < t := hx.trans ht
      simp only [hg]; positivity
  have hyφ : φ x ≤ y x := by linarith
  unfold vA
  rw [← hy]
  have e : -(2 / x) + 2 / (a * x ^ 3) = -(2 * a) * φ x := by
    simp only [hφ]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonpos_left hyφ (by linarith)

/-! ### The free temperature -/

/-- `W(x) = w₊ + ∫_R^x v_a`. -/
noncomputable def Wfree (a R wp x : ℝ) : ℝ := wp + ∫ t in R..x, vA a t

lemma hasDerivAt_Wfree {a R wp : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (Wfree a R wp) (vA a x) x := by
  unfold Wfree
  exact ((continuous_vA ha).integral_hasStrictDerivAt R x).hasDerivAt.const_add wp

lemma Wfree_self (a R wp : ℝ) : Wfree a R wp R = wp := by simp [Wfree]

/-- `W(x) ≥ W(R)` for `x ≤ R`. -/
lemma Wfree_left {a R wp x : ℝ} (ha : 0 < a) (hx : x ≤ R) : wp ≤ Wfree a R wp x := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := Wfree a R wp) (φ' := vA a)
    (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hx (fun t _ => hasDerivAt_Wfree ha t)
    (fun t _ => hasDerivAt_const t 0) (fun t _ => vA_nonpos ha t)
  rw [Wfree_self] at h
  linarith

/-- The envelope of the free temperature on `[R, ∞)`:
`w₊ - 2log(x/R) ≤ W(x) ≤ w₊ - 2log(x/R) + 1/(aR²)`. -/
lemma Wfree_bounds {a R wp x : ℝ} (ha : 0 < a) (hR : 0 < R) (hx : R ≤ x) :
    wp - 2 * log (x / R) ≤ Wfree a R wp x ∧
      Wfree a R wp x ≤ wp - 2 * log (x / R) + 1 / (a * R ^ 2) := by
  have hx0 : 0 < x := hR.trans_le hx
  have hlog : log (x / R) = log x - log R := log_div hx0.ne' hR.ne'
  constructor
  · have h := sub_le_sub_of_hasDerivAt_le (φ := fun t => -(2 * log t)) (φ' := fun t => -(2 / t))
      (ψ := Wfree a R wp) (ψ' := vA a) hx
      (fun t ht => by
        have ht0 : t ≠ 0 := (hR.trans_le ht.1).ne'
        have := ((hasDerivAt_log ht0).const_mul 2).neg
        refine this.congr_deriv ?_
        field_simp)
      (fun t _ => hasDerivAt_Wfree ha t) (fun t ht => vA_ge ha (hR.trans_le ht.1))
    rw [Wfree_self] at h
    rw [hlog]; linarith
  · have h := sub_le_sub_of_hasDerivAt_le (φ := Wfree a R wp) (φ' := vA a)
      (ψ := fun t => -(2 * log t) - 1 / (a * t ^ 2)) (ψ' := fun t => -(2 / t) + 2 / (a * t ^ 3)) hx
      (fun t _ => hasDerivAt_Wfree ha t)
      (fun t ht => by
        have ht0 : 0 < t := hR.trans_le ht.1
        have h1 := ((hasDerivAt_log ht0.ne').const_mul 2).neg
        have h2 := ((hasDerivAt_pow 2 t).const_mul a).inv (by positivity : a * t ^ 2 ≠ 0)
        refine (h1.sub h2).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
        · field_simp; ring
        · filter_upwards with s
          simp only [one_div, Pi.sub_apply, Pi.neg_apply, Pi.inv_apply])
      (fun t ht => vA_le ha (hR.trans_le ht.1))
    rw [Wfree_self] at h
    have h3 : 0 ≤ 1 / (a * x ^ 2) := by positivity
    rw [hlog]; linarith

/-- `e^{-2 log(x/R)} = (R/x)²`. -/
lemma exp_neg_two_log {x R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    exp (-(2 * log (x / R))) = R ^ 2 / x ^ 2 := by
  rw [show -(2 * log (x / R)) = log ((R / x) ^ 2) by
    rw [log_pow, log_div hR.ne' hx.ne', log_div hx.ne' hR.ne']; push_cast; ring,
    exp_log (by positivity), div_pow]

/-! ### The parameters -/

/-- The hot edge `R = 1 + (Z - c₀)/P`. -/
noncomputable def hotR (c₀ β a : ℝ) : ℝ := 1 + (cutZ β - c₀) / Pstar a

/-- The edge fuel `A = ϑ(λ(Z - s))`. -/
noncomputable def hotA (β lam s : ℝ) : ℝ := innerTheta (lam * (cutZ β - s))

/-- `q₊ = λ²e^{-A}/2`. -/
noncomputable def hotq (β lam s : ℝ) : ℝ := lam ^ 2 * exp (-hotA β lam s) / 2

/-- `w₊ = log(νP²q₊)`. -/
noncomputable def hotwp (ν a β lam s : ℝ) : ℝ := log (ν * Pstar a ^ 2 * hotq β lam s)

/-- The radius of the uniqueness class, `δ = β^{-1.7}`. -/
noncomputable def hotδ (β : ℝ) : ℝ := exp (-(17 / 10 * log β))

lemma sqrt_two_le : √2 ≤ 142 / 100 := by
  rw [show (142 / 100 : ℝ) = √((142 / 100) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- `0 < A ≤ 1` and `A ≤ 4β^{-3.8}`. -/
lemma hotA_bounds {β lam s : ℝ} (hβ : 1 ≤ log β) (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    0 < hotA β lam s ∧ hotA β lam s ≤ 1 ∧ hotA β lam s ≤ 4 * exp (-(38 / 10 * log β)) := by
  have hl := abs_le.mp hlam
  have hs' := abs_le.mp hs
  have hZ : cutZ β = 6 * log β := rfl
  have hη : 0 ≤ lam * (cutZ β - s) := mul_nonneg (by linarith) (by rw [hZ]; linarith)
  refine ⟨innerTheta_pos _, innerTheta_le_one hη, ?_⟩
  have h1 := innerTheta_le_exp hη
  have h2 : 54 / 10 * log β - 9 / 10 ≤ lam * (cutZ β - s) := by
    rw [hZ]
    have : 9 / 10 * (6 * log β - 1) ≤ lam * (6 * log β - s) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hs2 : 0 < √2 := by positivity
  have h3 : 38 / 10 * log β - 64 / 100 ≤ lam * (cutZ β - s) / √2 := by
    rw [le_div_iff₀ hs2]
    have h4 := sqrt_two_le
    have h5 : (38 / 10 * log β - 64 / 100) * √2 ≤ (38 / 10 * log β - 64 / 100) * (142 / 100) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith
  have h6 : exp (-(lam * (cutZ β - s) / √2)) ≤ exp (64 / 100 - 38 / 10 * log β) :=
    exp_le_exp.mpr (by linarith)
  have h7 : exp (64 / 100 - 38 / 10 * log β) ≤ 2 * exp (-(38 / 10 * log β)) := by
    rw [sub_eq_add_neg, exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h8 := Real.log_two_gt_d9
    calc exp (64 / 100) ≤ exp (log 2) := exp_le_exp.mpr (by linarith)
      _ = 2 := exp_log (by norm_num)
  have hC := Cplus_lt_two
  have hC0 := Cplus_pos
  calc hotA β lam s ≤ Cplus * exp (-(lam * (cutZ β - s) / √2)) := h1
    _ ≤ 2 * (2 * exp (-(38 / 10 * log β))) :=
        mul_le_mul hC.le (h6.trans h7) (exp_pos _).le (by norm_num)
    _ = 4 * exp (-(38 / 10 * log β)) := by ring

/-- `e/25 ≤ q₊ ≤ 0.605`. -/
lemma hotq_bounds {β lam s : ℝ} (hβ : 1 ≤ log β) (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    exp 1 / 25 ≤ hotq β lam s ∧ hotq β lam s ≤ 605 / 1000 := by
  obtain ⟨hA0, hA1, -⟩ := hotA_bounds hβ hlam hs
  have hl := abs_le.mp hlam
  have hl2 : 81 / 100 ≤ lam ^ 2 := by nlinarith
  have hl3 : lam ^ 2 ≤ 121 / 100 := by nlinarith
  have he1 : exp (-hotA β lam s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he2 : exp (-1) ≤ exp (-hotA β lam s) := exp_le_exp.mpr (by linarith)
  have he3 := exp_one_lt_d9
  have he4 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  unfold hotq
  constructor
  · have h1 : 81 / 100 * exp (-1) ≤ lam ^ 2 * exp (-hotA β lam s) :=
      mul_le_mul hl2 he2 (exp_pos _).le (by positivity)
    have h2 : exp 1 / 25 ≤ 81 / 100 * exp (-1) / 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [exp_pos (1 : ℝ), exp_pos (-1 : ℝ)]
    linarith
  · have h1 : lam ^ 2 * exp (-hotA β lam s) ≤ 121 / 100 * 1 :=
      mul_le_mul hl3 he1 (exp_pos _).le (by norm_num)
    linarith

/-- Numerical facts in the regime `log β ≥ |c₀| + 50000`, `a ≥ log β`. -/
lemma hot_numeric {β a c₀ : ℝ} (hβ : |c₀| + 50000 ≤ log β) (ha : log β ≤ a) :
    50000 ≤ a ∧ 10 ^ 9 * a ≤ Pstar a ∧ 1000 * a ^ 2 ≤ Pstar a ∧
      1 ≤ hotR c₀ β a ∧ hotR c₀ β a ≤ 11 / 10 := by
  have hc := abs_nonneg c₀
  have ha5 : 50000 ≤ a := by linarith
  have hP4 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
  have ha2 : 2500000000 ≤ a ^ 2 := by nlinarith
  have hP1 : 10 ^ 9 * a ≤ Pstar a := by
    have h1 : 384 * 10 ^ 9 ≤ a ^ 3 := by nlinarith
    have h2 : a * (384 * 10 ^ 9) ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  have hP2 : 1000 * a ^ 2 ≤ Pstar a := by
    have h1 : a ^ 2 * (384 * 1000) ≤ a ^ 2 * a ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    nlinarith
  have hP0 : 0 < Pstar a := by nlinarith
  have hZ : cutZ β = 6 * log β := rfl
  refine ⟨ha5, hP1, hP2, ?_, ?_⟩
  · unfold hotR
    have : 0 ≤ (cutZ β - c₀) / Pstar a :=
      div_nonneg (by rw [hZ]; linarith [le_abs_self c₀]) hP0.le
    linarith
  · unfold hotR
    have : (cutZ β - c₀) / Pstar a ≤ 1 / 10 := by
      rw [div_le_iff₀ hP0, hZ]
      linarith [neg_abs_le c₀]
    linarith

/-! ### The hypotheses of the abstract theorem hold in the regime -/

set_option maxHeartbeats 2000000 in
/-- **The hot data in the paper's regime**: for `log β ≥ 4|C₀| + |c₀| + 60000`,
`log β ≤ a ≤ 3 log β`, `P_*(a) ≤ 32βa`, `0 < μ ≤ C₀a/β`, `|λ - 1| ≤ 1/10`, `|s| ≤ 1`, the free
temperature `W = w₊ + ∫_R^x v_a` satisfies `HotData` with `L = 1/ν`, `δ = β^{-1.7}`, `M = 6`,
`C_w = 3`, `C_E = 2P²`, `κ₀ = P/5`, `κ = P/20`. -/
theorem hotData_regime {ν a μ β c₀ C₀ lam s : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hβ : 4 * |C₀| + |c₀| + 60000 ≤ log β) (ha : log β ≤ a) (ha3 : a ≤ 3 * log β)
    (hP : Pstar a ≤ 32 * β * a) (hμ0 : 0 < μ) (hμC : μ ≤ C₀ * a / β)
    (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    HotData ν a μ (hotR c₀ β a) (hotA β lam s) (1 / ν) (hotδ β) 6 3 (2 * Pstar a ^ 2)
      (Pstar a / 5) (Pstar a / 20) (Wfree a (hotR c₀ β a) (hotwp ν a β lam s)) (vA a) := by
  have hc := abs_nonneg c₀
  have hC := abs_nonneg C₀
  obtain ⟨ha5, hP1, hP2, hR1, hR2⟩ := hot_numeric (by linarith : |c₀| + 50000 ≤ log β) ha
  have hlogβ : 60000 ≤ log β := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hA0, hA1, hAsm⟩ := hotA_bounds (by linarith) hlam hs
  obtain ⟨hq1, hq2⟩ := hotq_bounds (by linarith) hlam hs
  have hν0 : 0 < ν := by linarith [hν.1]
  have he := exp_one_lt_d9
  have he1 : 2 < exp 1 := by linarith [exp_one_gt_d9]
  set P := Pstar a with hPdef
  set R := hotR c₀ β a with hRdef
  set A := hotA β lam s with hAdef
  set q := hotq β lam s with hqdef
  set wp := hotwp ν a β lam s with hwpdef
  have hP0 : 0 < P := by nlinarith
  have hPa : 1 ≤ P := by nlinarith
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    have : 32 * β * a ≤ 0 := by nlinarith
    linarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
  have hwp : exp wp = ν * P ^ 2 * q := exp_log (by positivity)
  have hβexp : exp (log β) = β := exp_log hβ0
  have hβlarge : 4 * |C₀| ≤ β := by
    have := add_one_le_exp (log β)
    rw [hβexp] at this
    linarith
  have hμa : μ ≤ a / 4 := by
    refine hμC.trans ?_
    rw [div_le_div_iff₀ hβ0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hβlarge ha0.le
    nlinarith [le_abs_self C₀]
  -- the envelope of the free temperature
  have hWup : ∀ x ≥ R, exp (Wfree a R wp x) ≤ 2 * P ^ 2 / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have h1 := (Wfree_bounds (wp := wp) ha0 hR0 hx).2
    have h2 : exp (Wfree a R wp x) ≤ exp wp * exp (-(2 * log (x / R))) * exp (1 / (a * R ^ 2)) := by
      rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    rw [hwp, exp_neg_two_log hx0 hR0] at h2
    have h3 : exp (1 / (a * R ^ 2)) ≤ 2 := by
      refine le_trans (exp_le_exp.mpr ?_) exp_half_lt_two.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : ν * q * R ^ 2 * 2 ≤ 2 := by
      have h5 : R ^ 2 ≤ 121 / 100 := by nlinarith
      have h6 : ν * q ≤ 1 * (605 / 1000) := mul_le_mul hν.2 hq2 hq0.le (by norm_num)
      nlinarith
    calc exp (Wfree a R wp x) ≤ ν * P ^ 2 * q * (R ^ 2 / x ^ 2) * exp (1 / (a * R ^ 2)) := h2
      _ ≤ ν * P ^ 2 * q * (R ^ 2 / x ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ν * q * R ^ 2 * 2 * (P ^ 2 / x ^ 2) := by ring
      _ ≤ 2 * (P ^ 2 / x ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * P ^ 2 / x ^ 2 := by ring
  have hWlow : ∀ x ≥ R, P / 5 / x ≤ √(exp (Wfree a R wp x - 1) / ν) := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have h1 := (Wfree_bounds (wp := wp) ha0 hR0 hx).1
    have h2 : exp wp * exp (-(2 * log (x / R))) * exp (-1) ≤ exp (Wfree a R wp x - 1) := by
      rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    rw [hwp, exp_neg_two_log hx0 hR0] at h2
    have hem : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
    have h3 : (P / 5 / x) ^ 2 ≤ exp (Wfree a R wp x - 1) / ν := by
      rw [le_div_iff₀ hν0]
      refine le_trans ?_ h2
      have h4 : 1 / 25 ≤ q * exp (-1) := by
        have := mul_le_mul_of_nonneg_right hq1 (exp_pos (-1)).le
        have e : exp 1 / 25 * exp (-1) = 1 / 25 := by rw [div_mul_eq_mul_div, hem]
        linarith
      have h5 : 1 ≤ R ^ 2 := by nlinarith
      have e2 : ν * P ^ 2 * q * (R ^ 2 / x ^ 2) * exp (-1) =
          (q * exp (-1)) * R ^ 2 * (ν * P ^ 2 / x ^ 2) := by ring
      have e3 : (P / 5 / x) ^ 2 * ν = 1 / 25 * 1 * (ν * P ^ 2 / x ^ 2) := by ring
      rw [e2, e3]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul h4 h5 zero_le_one (by positivity)
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  -- the smallness condition
  have hΘ : hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) ≤ 1090 := by
    unfold hotTheta hotLam
    have e1 : exp 1 * (2 * P ^ 2) / (ν * (P / 5)) = 10 * exp 1 * P / ν := by
      field_simp; ring
    rw [e1]
    have h1 : 10 * exp 1 * P / ν / (P / 20) ≤ 1088 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : 10 * exp 1 * P ≤ 1088 * (ν * (P / 20)) := by
        have h2 : 1088 * (1 / 2 * (P / 20)) ≤ 1088 * (ν * (P / 20)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν.1 (by positivity))
            (by norm_num)
        nlinarith
      linarith
    have h3 : exp (-(P / 20 * (2 - R))) * (1 + 4 * (10 * exp 1 * P / ν)) ≤ 1 := by
      have h4 : 10 * exp 1 * P / ν ≤ 20 * exp 1 * P := by
        rw [div_le_iff₀ hν0]
        have := mul_le_mul_of_nonneg_left hν.1 (by positivity : (0 : ℝ) ≤ 20 * exp 1 * P)
        nlinarith
      have h5 : exp (-(P / 20 * (2 - R))) ≤ exp (-(9 * P / 200)) :=
        exp_le_exp.mpr (by nlinarith)
      have h6 := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * P / 200)
      have h7 : exp (-(9 * P / 200)) * exp (9 * P / 200) = 1 := by rw [← exp_add]; simp
      have h8 : 1 + 4 * (10 * exp 1 * P / ν) ≤ 219 * P := by nlinarith
      have h9 : 219 * P ≤ exp (9 * P / 200) := by nlinarith
      calc exp (-(P / 20 * (2 - R))) * (1 + 4 * (10 * exp 1 * P / ν)) ≤
          exp (-(9 * P / 200)) * exp (9 * P / 200) :=
            mul_le_mul h5 (h8.trans h9) (by positivity) (exp_pos _).le
        _ = 1 := h7
    linarith
  have hsmall : 2 * (1 / ν) * exp 1 * (2 * P ^ 2) * A * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20)
      ≤ a * hotδ β := by
    have h1 : 2 * (1 / ν) * exp 1 * (2 * P ^ 2) * A * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20)
        ≤ 24000 * (P ^ 2 * A) := by
      have h2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
      have h3 : 0 ≤ P ^ 2 * A := by positivity
      have h4 : 2 * (1 / ν) * exp 1 * (2 * P ^ 2) * A *
          hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) =
          (4 * (1 / ν) * exp 1 * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20)) * (P ^ 2 * A) := by
        ring
      rw [h4]
      apply mul_le_mul_of_nonneg_right _ h3
      have hΘ0 : 0 ≤ hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) := by
        unfold hotTheta hotLam; positivity
      have h5 : 4 * (1 / ν) * exp 1 ≤ 4 * 2 * (27183 / 10000) := by
        have := mul_le_mul h2 he.le (exp_pos 1).le (by norm_num)
        norm_num at this ⊢; nlinarith
      calc 4 * (1 / ν) * exp 1 * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) ≤
          4 * 2 * (27183 / 10000) * 1090 := mul_le_mul h5 hΘ hΘ0 (by norm_num)
        _ ≤ 24000 := by norm_num
    have hP2' : P ^ 2 ≤ 1024 * β ^ 2 * a ^ 2 := by
      have := pow_le_pow_left₀ hP0.le hP 2
      nlinarith
    have hβ2 : β ^ 2 = exp (2 * log β) := by
      rw [show 2 * log β = ((2 : ℕ) : ℝ) * log β by norm_num, exp_nat_mul, hβexp]
    have hδ : hotδ β = exp (-(17 / 10 * log β)) := rfl
    -- `98304000 a ≤ e^{0.1 log β}`
    have hkey : 98304000 * a ≤ exp (1 / 10 * log β) := by
      have h1' := pow4_le_exp (x := 1 / 10 * log β) (by positivity)
      have h2' : 98304000 * a ≤ 98304000 * (3 * log β) := by linarith
      have h3' : 98304000 * (3 * log β) ≤ (1 / 10 * log β) ^ 4 / 24 := by
        have h4' : (60000 : ℝ) ^ 3 ≤ log β ^ 3 := pow_le_pow_left₀ (by norm_num) hlogβ 3
        have h5' : log β * 60000 ^ 3 ≤ log β * log β ^ 3 :=
          mul_le_mul_of_nonneg_left h4' (by linarith)
        nlinarith
      linarith
    calc 2 * (1 / ν) * exp 1 * (2 * P ^ 2) * A * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20)
        ≤ 24000 * (P ^ 2 * A) := h1
      _ ≤ 24000 * ((1024 * β ^ 2 * a ^ 2) * (4 * exp (-(38 / 10 * log β)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hP2' hAsm hA0.le (by positivity)
      _ = 98304000 * a * a * exp (-(18 / 10 * log β)) := by
          rw [hβ2]
          have : exp (2 * log β) * exp (-(38 / 10 * log β)) = exp (-(18 / 10 * log β)) := by
            rw [← exp_add]; ring_nf
          calc 24000 * (1024 * exp (2 * log β) * a ^ 2 * (4 * exp (-(38 / 10 * log β)))) =
              98304000 * a * a * (exp (2 * log β) * exp (-(38 / 10 * log β))) := by ring
            _ = _ := by rw [this]
      _ ≤ exp (1 / 10 * log β) * a * exp (-(18 / 10 * log β)) := by
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          exact mul_le_mul_of_nonneg_right hkey ha0.le
      _ = a * hotδ β := by
          rw [hδ]
          have : exp (1 / 10 * log β) * exp (-(18 / 10 * log β)) = exp (-(17 / 10 * log β)) := by
            rw [← exp_add]; ring_nf
          calc exp (1 / 10 * log β) * a * exp (-(18 / 10 * log β)) =
              a * (exp (1 / 10 * log β) * exp (-(18 / 10 * log β))) := by ring
            _ = _ := by rw [this]
  exact {
    hν := hν0
    hν1 := hν.2
    ha := ha0
    hμ := hμ0
    hμa4 := by linarith
    hR := hR1
    hR2 := by linarith
    hA := hA0
    hL := by positivity
    hδ := exp_pos _
    hδ1 := exp_le_one_iff.mpr (by nlinarith)
    hW := fun x => hasDerivAt_Wfree ha0 x
    hW' := fun x => hasDerivAt_vA ha0 x
    hWleft := fun x hx => by rw [Wfree_self]; exact Wfree_left ha0 hx
    hμE := by
      rw [Wfree_self, sub_eq_add_neg, exp_add, hwp]
      have h1 : exp 1 ^ 2 ≤ 8 := by nlinarith
      have h2 : exp (-2) = (exp 1 ^ 2)⁻¹ := by
        rw [← exp_nat_mul, ← exp_neg]; norm_num
      have h3 : 1 / 8 ≤ exp (-2) := by
        rw [h2, one_div]; exact inv_anti₀ (by positivity) h1
      have h4 : (1 / 2) * P ^ 2 * (exp 1 / 25) * (1 / 8) ≤ ν * P ^ 2 * q * exp (-2) := by
        apply mul_le_mul _ h3 (by norm_num) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hν.1 (by positivity)) hq1
          (by positivity) (by positivity)
      have h5 : a < (1 / 2) * P ^ 2 * (exp 1 / 25) * (1 / 8) := by nlinarith
      linarith
    hμ4 := by nlinarith [hν.2]
    hμ8 := by
      have h1 : ν * μ ≤ 1 * μ := mul_le_mul_of_nonneg_right hν.2 hμ0.le
      have h2 : 2 * a ≤ a ^ 2 := by nlinarith
      have h3 : a ^ 2 ≤ a ^ 2 * R ^ 2 := le_mul_of_one_le_right (sq_nonneg a) (by nlinarith)
      linarith
    hCw := by norm_num
    hWd := fun x hx => by
      have hx0 : 0 < x := hR0.trans_le hx
      rw [abs_le]
      constructor
      · have := vA_ge ha0 hx0
        have e : -((3 - 1) / x) = -(2 / x) := by ring
        linarith
      · have := vA_nonpos ha0 x
        have : 0 ≤ (3 - 1) / x := by positivity
        linarith
    hCE := by positivity
    hWup := hWup
    hκ₀ := by positivity
    hWlow := hWlow
    hκ := by positivity
    hdecay := fun x hx => by
      have hx0 : 0 < x := hR0.trans_le hx.1
      have h1 := hWlow x hx.1
      have h2 : P / 10 ≤ P / 5 / x := by
        rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hx.2]
      have h3 : a * x / (2 * ν) ≤ 2 * a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hx.2, hν.1]
      have h4 : 6 / x ≤ 6 := by
        rw [div_le_iff₀ hx0]; nlinarith [hx.1]
      have h5 : P / 20 + 2 * a + 6 ≤ P / 10 := by nlinarith
      linarith
    hM := by norm_num
    hMa := by nlinarith [hν.2]
    hsmall := hsmall }

/-! ### The theorem -/

/-- `|√X - √q| ≤ |X - q|/√q` for `X ≥ 0`, `q > 0`. -/
lemma abs_sqrt_sub_sqrt_le {X q : ℝ} (hX : 0 ≤ X) (hq : 0 < q) :
    |√X - √q| ≤ |X - q| / √q := by
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  have hsX := Real.sqrt_nonneg X
  have e : (√X - √q) * (√X + √q) = X - q := by
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hq.le
    nlinarith
  rw [le_div_iff₀ hsq]
  have h3 : |√X - √q| * √q ≤ |√X - √q| * (√X + √q) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [← abs_of_pos (by positivity : 0 < √X + √q), ← abs_mul, e] at h3
  simpa [abs_of_pos (by positivity : 0 < √X + √q)] using h3

/-- **The assertions of Lemma `hotv3:construction`** (without parameter derivatives) for given
`f, f', w, w'`: the boundary problem on `[R, ∞)`, the class, `hotv3:temperature`,
`hotv3:fuel`, the exact edge identity `hotv3:edgeexact` (with `σ(R) = -f'(R)/f(R) - ρ_r(R)`,
`ε₊ = aR/(2νP)`, `δ_μ = μ/(νP²)`), the values in `hotv3:edgefuel` and
`hotv3:edgetemperature`, and uniqueness in the class `sup x²|ω'| ≤ β^{-1.7}`, `sup x|σ| ≤ 6`.
Here `P = P_*(a)`, `R = 1 + (Z - c₀)/P`, `A = ϑ(λ(Z - s))`, `q₊ = λ²e^{-A}/2`,
`w₊ = log(νP²q₊)`, `ω' = w' - v_a`. -/
def HotRegionSol (ν a μ c₀ β lam s : ℝ) (f f' w w' : ℝ → ℝ) : Prop :=
  (∀ x ≥ hotR c₀ β a, HasDerivAt f (f' x) x ∧
    HasDerivAt f' ((a * x * f' x - (μ - exp (w x)) * f x) / ν) x ∧
    HasDerivAt w (w' x) x ∧
    HasDerivAt w' (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a) x) ∧
  f (hotR c₀ β a) = hotA β lam s ∧ w (hotR c₀ β a) = hotwp ν a β lam s ∧
  -- the class
  (∀ x ≥ hotR c₀ β a, |w' x - vA a x| ≤ hotδ β / x ^ 2) ∧
  (∀ x ≥ hotR c₀ β a, |-f' x / f x - rhoR ν a μ (fun y => exp (w y)) x| ≤ 6 / x) ∧
  -- `hotv3:temperature`
  (∀ x ≥ hotR c₀ β a, 0 ≤ w' x - vA a x ∧
    w' x - vA a x ≤ 11 * (Pstar a ^ 2 * hotA β lam s / a) * x ^ (μ / a) / x ^ 3) ∧
  (∀ x ≥ hotR c₀ β a, Pstar a ^ 2 / (50 * x ^ 2) ≤ exp (w x) ∧
    exp (w x) ≤ 6 * Pstar a ^ 2 / x ^ 2) ∧
  -- `hotv3:fuel`
  (∀ x ≥ hotR c₀ β a, 0 < f x) ∧
  (∀ x ∈ Icc (hotR c₀ β a) 2, f x ≤ hotA β lam s * exp (-(Pstar a * (x - hotR c₀ β a) / 20))) ∧
  (∀ x ≥ 2, f x ≤ hotA β lam s * exp (-(Pstar a / 25)) * (x / 2) ^ (μ / a)) ∧
  -- `hotv3:edgeexact`
  -f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a)) =
    √((a * hotR c₀ β a / (2 * ν * Pstar a)) ^ 2 + hotq β lam s - μ / (ν * Pstar a ^ 2)) -
      a * hotR c₀ β a / (2 * ν * Pstar a) +
      (-f' (hotR c₀ β a) / f (hotR c₀ β a) -
        rhoR ν a μ (fun y => exp (w y)) (hotR c₀ β a)) / Pstar a ∧
  -- `hotv3:edgefuel` and `hotv3:edgetemperature` (values)
  |-f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a)) - √(hotq β lam s) +
      a * hotR c₀ β a / (2 * ν * Pstar a)| ≤ 13 / Pstar a ∧
  -(2 / Pstar a) ≤ w' (hotR c₀ β a) / Pstar a ∧ w' (hotR c₀ β a) / Pstar a < 0 ∧
  -- uniqueness in the class
  (∀ g g' v v' : ℝ → ℝ,
    (∀ x ≥ hotR c₀ β a, HasDerivAt g (g' x) x ∧
      HasDerivAt g' ((a * x * g' x - (μ - exp (v x)) * g x) / ν) x ∧
      HasDerivAt v (v' x) x ∧
      HasDerivAt v' (a * x * v' x - 1 / ν * exp (v x) * g x + 2 * a) x) →
    g (hotR c₀ β a) = hotA β lam s → v (hotR c₀ β a) = hotwp ν a β lam s →
    (∀ x ≥ hotR c₀ β a, 0 < g x) →
    (∀ x ≥ hotR c₀ β a, |v' x - vA a x| ≤ hotδ β / x ^ 2) →
    (∀ x ≥ hotR c₀ β a, |-g' x / g x - rhoR ν a μ (fun y => exp (v y)) x| ≤ 6 / x) →
    ∀ x ≥ hotR c₀ β a, g x = f x ∧ v x = w x)

set_option maxHeartbeats 4000000 in
/-- **Lemma `hotv3:construction`** (without parameter derivatives). Fix `C₀` and `c₀`. For every
sufficiently large `β`, every `ν ∈ [1/2, 1]`, every `a` with `log β ≤ a ≤ 3 log β` and
`P_*(a) ≤ 32βa` (this holds for `|a - a_c(β)| ≤ 1`), every `0 < μ ≤ C₀a/β`, `|λ - 1| ≤ 1/10`,
`|s| ≤ 1`, the hot half-line problem has a solution with all the assertions of `HotRegionSol`,
and it is unique in the stated class. -/
theorem hot_region_bvp_log {C₀ c₀ β ν a μ lam s : ℝ}
    (hlogβ : 4 * |C₀| + |c₀| + 60000 ≤ log β) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : log β ≤ a)
    (ha3 : a ≤ 3 * log β) (hP : Pstar a ≤ 32 * β * a) (hμ0 : 0 < μ) (hμC : μ ≤ C₀ * a / β)
    (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    ∃ f f' w w' : ℝ → ℝ, HotRegionSol ν a μ c₀ β lam s f f' w w' := by
  have hD := hotData_regime hν hlogβ ha ha3 hP hμ0 hμC hlam hs
  have hc := abs_nonneg c₀
  have hC := abs_nonneg C₀
  obtain ⟨ha5, hP1, hP2, hR1, hR2⟩ := hot_numeric (by linarith : |c₀| + 50000 ≤ log β) ha
  obtain ⟨hA0, hA1, hAsm⟩ := hotA_bounds (by linarith) hlam hs
  obtain ⟨hq1, hq2⟩ := hotq_bounds (by linarith) hlam hs
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  have he := exp_one_lt_d9
  obtain ⟨f, f', w, w', hsol, hfR, hwR, hclass, hω, hE, hfpos, hdec, hfar, huniq⟩ := hD.hot_bvp
  rw [Wfree_self] at hwR
  refine ⟨f, f', w, w', ?_⟩
  unfold HotRegionSol
  set P := Pstar a with hPdef
  set R := hotR c₀ β a with hRdef
  set A := hotA β lam s with hAdef
  set q := hotq β lam s with hqdef
  set wp := hotwp ν a β lam s with hwpdef
  have hP0 : 0 < P := by nlinarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
  have hwp : exp wp = ν * P ^ 2 * q := exp_log (by positivity)
  -- `LeC_E A/a ≤ δ/2`
  have hLE : 1 / ν * exp 1 * (2 * P ^ 2) * A / a ≤ hotδ β / 2 := by
    have h1 := hD.hsmall
    have h2 := hD.hTheta
    rw [div_le_iff₀ ha0]
    have h3 : 0 ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A := by positivity
    have h4 : 1 / ν * exp 1 * (2 * P ^ 2) * A * 1 ≤
        1 / ν * exp 1 * (2 * P ^ 2) * A * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) :=
      mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  have hp1 : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith [hD.hμa4, hD.hμ]
  have hp0 : 0 ≤ μ / a := div_nonneg hμ0.le ha0.le
  -- the temperature correction
  have hωb : ∀ x ≥ R, 0 ≤ w' x - vA a x ∧
      w' x - vA a x ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A / a * x ^ (μ / a) / x ^ 3 := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    obtain ⟨h1, h2⟩ := hω x hx
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (x / R) ^ (μ / a) ≤ x ^ (μ / a) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hR1) hp0
    have h4 : 0 ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A / a := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h4) (by positivity)
  refine ⟨hsol, hfR, hwR, ?_, hclass, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun g g' v v' h1 h2 h3 => huniq g g' v v' h1 h2 (by rw [Wfree_self]; exact h3)⟩
  · -- the class bound on `ω'`
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    obtain ⟨h1, h2⟩ := hωb x hx
    rw [abs_of_nonneg h1]
    refine h2.trans ?_
    have hxp : x ^ (μ / a) ≤ x := by
      calc x ^ (μ / a) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
        _ = x := Real.rpow_one x
    have hδ0 := hD.hδ
    calc 1 / ν * exp 1 * (2 * P ^ 2) * A / a * x ^ (μ / a) / x ^ 3 ≤
        hotδ β / 2 * x / x ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hLE hxp (by positivity) (by positivity)
      _ ≤ hotδ β / x ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : hotδ β / 2 * x * x ^ 2 ≤ hotδ β * x ^ 3 := by
            have e : hotδ β / 2 * x * x ^ 2 = hotδ β / 2 * x ^ 3 := by ring
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
  · -- `hotv3:temperature`, the correction
    intro x hx
    obtain ⟨h1, h2⟩ := hωb x hx
    refine ⟨h1, h2.trans ?_⟩
    have hx0 : 0 < x := hR0.trans_le hx
    have h3 : 1 / ν * exp 1 * (2 * P ^ 2) * A / a ≤ 11 * (P ^ 2 * A / a) := by
      have h4 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
      have h5 : 1 / ν * exp 1 ≤ 2 * (27183 / 10000) :=
        mul_le_mul h4 (he.trans (by norm_num)).le (exp_pos 1).le (by norm_num)
      have e : 1 / ν * exp 1 * (2 * P ^ 2) * A / a = (1 / ν * exp 1) * 2 * (P ^ 2 * A / a) := by
        ring
      rw [e]
      have h6 : 0 ≤ P ^ 2 * A / a := by positivity
      nlinarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le _)
  · -- `hotv3:temperature`, the potential
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    obtain ⟨h1, h2⟩ := hE x hx
    constructor
    · refine le_trans ?_ h1
      have h3 := (Wfree_bounds (wp := wp) ha0 hR0 hx).1
      have h4 : exp wp * exp (-(2 * log (x / R))) * exp (-1) ≤ exp (Wfree a R wp x - 1) := by
        rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
      rw [hwp, exp_neg_two_log hx0 hR0] at h4
      refine le_trans ?_ h4
      have hem : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
      have h5 : 1 / 25 ≤ q * exp (-1) := by
        have := mul_le_mul_of_nonneg_right hq1 (exp_pos (-1)).le
        have e : exp 1 / 25 * exp (-1) = 1 / 25 := by rw [div_mul_eq_mul_div, hem]
        linarith
      have h6 : 1 ≤ R ^ 2 := by nlinarith
      have e2 : ν * P ^ 2 * q * (R ^ 2 / x ^ 2) * exp (-1) =
          ν * (q * exp (-1)) * R ^ 2 * (P ^ 2 / x ^ 2) := by ring
      have e3 : P ^ 2 / (50 * x ^ 2) = 1 / 2 * (1 / 25) * 1 * (P ^ 2 / x ^ 2) := by
        field_simp; ring
      rw [e2, e3]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul hν.1 h5 (by norm_num) hν0.le) h6 zero_le_one (by positivity)
    · refine h2.trans ?_
      have e : exp 1 * (2 * P ^ 2) / x ^ 2 = (2 * exp 1) * (P ^ 2 / x ^ 2) := by ring
      have e2 : 6 * P ^ 2 / x ^ 2 = 6 * (P ^ 2 / x ^ 2) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro x hx
    exact hfpos x hx |>.1
  · intro x hx
    refine (hdec x hx).trans_eq ?_
    congr 2; ring
  · intro x hx
    refine (hfar x hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    apply mul_le_mul_of_nonneg_left _ hA0.le
    exact exp_le_exp.mpr (by nlinarith)
  · -- `hotv3:edgeexact`
    have hfR0 : 0 < f R := (hfpos R le_rfl).1
    have hER : exp (w R) = ν * P ^ 2 * q := by rw [hwR, hwp]
    have hX : a ^ 2 * R ^ 2 / (4 * ν ^ 2) + (exp (w R) - μ) / ν =
        P ^ 2 * ((a * R / (2 * ν * P)) ^ 2 + q - μ / (ν * P ^ 2)) := by
      rw [hER]; field_simp; ring
    have hrho : rhoR ν a μ (fun y => exp (w y)) R =
        -(a * R) / (2 * ν) + P * √((a * R / (2 * ν * P)) ^ 2 + q - μ / (ν * P ^ 2)) := by
      unfold rhoR Qf
      rw [hX, Real.sqrt_mul (by positivity), Real.sqrt_sq hP0.le]
    rw [hrho]
    field_simp
    ring
  · -- `hotv3:edgefuel`, the value
    have hfR0 : 0 < f R := (hfpos R le_rfl).1
    have hER : exp (w R) = ν * P ^ 2 * q := by rw [hwR, hwp]
    set X := (a * R / (2 * ν * P)) ^ 2 + q - μ / (ν * P ^ 2) with hXdef
    have hX : a ^ 2 * R ^ 2 / (4 * ν ^ 2) + (exp (w R) - μ) / ν = P ^ 2 * X := by
      rw [hER, hXdef]; field_simp; ring
    have hrho : rhoR ν a μ (fun y => exp (w y)) R = -(a * R) / (2 * ν) + P * √X := by
      unfold rhoR Qf
      rw [hX, Real.sqrt_mul (by positivity), Real.sqrt_sq hP0.le]
    have hσR := hclass R le_rfl
    set σR := -f' R / f R - rhoR ν a μ (fun y => exp (w y)) R with hσRdef
    have e : -f' R / (P * f R) - √q + a * R / (2 * ν * P) = (√X - √q) + σR / P := by
      rw [hσRdef, hrho]
      field_simp
      ring
    rw [e]
    -- the size of `X - q`
    have hε : (a * R / (2 * ν * P)) ^ 2 ≤ 1 / P := by
      have h1 : a * R / (2 * ν * P) ≤ 11 / 10 * a / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have : a * R * P ≤ 11 / 10 * a * (2 * ν * P) := by
          have h2 : 1 ≤ 2 * ν := by linarith [hν.1]
          have h3 : a * R * P ≤ a * (11 / 10) * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 ha0.le) hP0.le
          have h4 : a * (11 / 10) * P * 1 ≤ a * (11 / 10) * P * (2 * ν) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        linarith
      have h4 : 0 ≤ a * R / (2 * ν * P) := by positivity
      have h5 : (a * R / (2 * ν * P)) ^ 2 ≤ (11 / 10 * a / P) ^ 2 := pow_le_pow_left₀ h4 h1 2
      have h6 : (11 / 10 * a / P) ^ 2 ≤ 1 / P := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hP0]
        nlinarith
      linarith
    have hδμ : μ / (ν * P ^ 2) ≤ 1 / P := by
      rw [div_le_div_iff₀ (by positivity) hP0]
      have h1 : μ ≤ a / 4 := by linarith [hD.hμa4]
      have h2 : 1 / 2 * P ^ 2 ≤ ν * P ^ 2 := mul_le_mul_of_nonneg_right hν.1 (by positivity)
      nlinarith
    have hδμ0 : 0 ≤ μ / (ν * P ^ 2) := by positivity
    have hXq : |X - q| ≤ 2 / P := by
      rw [hXdef]
      have e : (a * R / (2 * ν * P)) ^ 2 + q - μ / (ν * P ^ 2) - q =
          (a * R / (2 * ν * P)) ^ 2 - μ / (ν * P ^ 2) := by ring
      rw [e, abs_le]
      have : 0 ≤ (a * R / (2 * ν * P)) ^ 2 := sq_nonneg _
      constructor <;> linarith [show 2 / P = 1 / P + 1 / P by ring]
    have hX0 : 0 ≤ X := by
      have h1 : 1 / P ≤ 1 / 10 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
      have h2 : (1 / 10 : ℝ) ≤ exp 1 / 25 := by linarith [exp_one_gt_d9]
      rw [hXdef]; nlinarith [sq_nonneg (a * R / (2 * ν * P))]
    have hsq : 3 / 10 ≤ √q := by
      rw [show (3 / 10 : ℝ) = √((3 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [exp_one_gt_d9])
    have h1 := abs_sqrt_sub_sqrt_le hX0 hq0
    have h2 : |X - q| / √q ≤ 2 / P / (3 / 10) :=
      div_le_div₀ (by positivity) hXq (by norm_num) hsq
    have h3 : |σR / P| ≤ 6 / P := by
      rw [abs_div, abs_of_pos hP0]
      apply div_le_div_of_nonneg_right _ hP0.le
      exact hσR.trans (div_le_self (by norm_num) hR1)
    calc |√X - √q + σR / P| ≤ |√X - √q| + |σR / P| := abs_add_le _ _
      _ ≤ 2 / P / (3 / 10) + 6 / P := add_le_add (h1.trans h2) h3
      _ ≤ 13 / P := by
          rw [div_div, div_add_div _ _ (by positivity) hP0.ne',
            div_le_div_iff₀ (by positivity) hP0]
          nlinarith
  · -- `hotv3:edgetemperature`, lower bound
    have h1 := vA_ge ha0 hR0
    have h2 := (hωb R le_rfl).1
    rw [le_div_iff₀ hP0]
    have h3 : 2 / R ≤ 2 := div_le_self (by norm_num) hR1
    have e : -(2 / P) * P = -2 := by field_simp
    rw [e]
    linarith
  · -- `hotv3:edgetemperature`, upper bound
    have h1 := vA_le ha0 hR0
    have h2 : |w' R - vA a R| ≤ hotδ β / R ^ 2 := by
      have := (hωb R le_rfl)
      rw [abs_of_nonneg this.1]
      refine this.2.trans ?_
      have hxp : R ^ (μ / a) ≤ R := by
        calc R ^ (μ / a) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 hp1
          _ = R := Real.rpow_one R
      calc 1 / ν * exp 1 * (2 * P ^ 2) * A / a * R ^ (μ / a) / R ^ 3 ≤ hotδ β / 2 * R / R ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hLE hxp (by positivity) (by have := hD.hδ; positivity)
        _ ≤ hotδ β / R ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hδ0 := hD.hδ
            have e : hotδ β / 2 * R * R ^ 2 = hotδ β / 2 * R ^ 3 := by ring
            rw [e]
            nlinarith [pow_pos hR0 3]
    have h3 : hotδ β / R ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := hD.hδ1
      nlinarith
    have h4 := (abs_le.mp h2).2
    have h5 : 2 / (a * R ^ 3) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ zero_le_one hR1 3]
    have h6 : 2 / R ≥ 2 / (11 / 10) := div_le_div_of_nonneg_left (by norm_num) hR0 hR2
    have h7 : w' R < 0 := by
      have : w' R ≤ -(2 / R) + 2 / (a * R ^ 3) + hotδ β / R ^ 2 := by linarith
      have e : (2 : ℝ) / (11 / 10) = 20 / 11 := by norm_num
      linarith
    exact div_neg_of_neg_of_pos h7 hP0

/-- **Lemma `hotv3:construction`** (without parameter derivatives), with an unspecified
threshold `β₀`. -/
theorem hot_region_bvp (C₀ c₀ : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a μ lam s : ℝ,
      log β ≤ a → a ≤ 3 * log β → Pstar a ≤ 32 * β * a → 0 < μ → μ ≤ C₀ * a / β →
      |lam - 1| ≤ 1 / 10 → |s| ≤ 1 →
      ∃ f f' w w' : ℝ → ℝ, HotRegionSol ν a μ c₀ β lam s f f' w w' := by
  refine ⟨exp (4 * |C₀| + |c₀| + 60000), exp_pos _, ?_⟩
  intro β hβ ν hν a μ lam s ha ha3 hP hμ0 hμC hlam hs
  have hlogβ : 4 * |C₀| + |c₀| + 60000 ≤ log β := by
    rw [← log_exp (4 * |C₀| + |c₀| + 60000)]; exact log_le_log (exp_pos _) hβ
  exact hot_region_bvp_log hlogβ hν ha ha3 hP hμ0 hμC hlam hs

/-- **Lemma `hotv3:construction` near the matching root** (without parameter derivatives): with
`a_c(β)` the matching root of Corollary `coldv3:matching`, for large `β` every `a` with
`|a - a_c(β)| ≤ 1` satisfies `log β ≤ a ≤ 3 log β` and `P_*(a) ≤ 32βa`, so `hot_region_bvp`
applies. -/
theorem ColdFamily.hot_region_bvp_matching {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    (C₀ c₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a μ lam s : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → 0 < μ → μ ≤ C₀ * a / β →
      |lam - 1| ≤ 1 / 10 →
      |s| ≤ 1 → ∃ f f' w w' : ℝ → ℝ, HotRegionSol ν a μ c₀ β lam s f f' w w' := by
  obtain ⟨β₁, hA, -, hroot⟩ := hF.coldA_spec
  set A₁ := coldA K K' with hA₁def
  obtain ⟨β₂, hβ₂0, hmain⟩ := hot_region_bvp C₀ c₀
  refine ⟨max (max β₁ β₂) (exp 14) + 1, fun β hβ ν hν a μ lam s ha hμ0 hμC hlam hs => ?_⟩
  have hm1 := le_max_left (max β₁ β₂) (exp 14)
  have hm2 := le_max_right (max β₁ β₂) (exp 14)
  have hm3 := le_max_left β₁ β₂
  have hm4 := le_max_right β₁ β₂
  have hβ₁ : β₁ < β := by linarith
  have hβ₂ : β₂ ≤ β := by linarith
  have hβe : exp 14 < β := by linarith
  have hβ0 : 0 < β := (exp_pos 14).trans hβe
  have hlogβ : 14 < log β := by
    rw [← log_exp 14]; exact log_lt_log (exp_pos _) hβe
  obtain ⟨-, hAc, -, hac, hPac, -⟩ := hroot ν hν c₀ β hβ₁
  have hll : log (log β) ≤ log β / 2 := log_le_half (by linarith)
  have hac' := abs_le.mp hac
  have ha' := abs_le.mp ha
  have hla : log β ≤ a := by linarith
  have ha3 : a ≤ 3 * log β := by linarith
  have hP := Pstar_le_of_near (by linarith) ha hβ0 hPac
  exact hmain β hβ₂ ν hν a μ lam s hla ha3 hP hμ0 hμC hlam hs

end ThermoBlowup
