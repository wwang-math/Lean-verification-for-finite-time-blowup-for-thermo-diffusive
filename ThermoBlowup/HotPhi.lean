/-
# The free temperature as an explicit smooth function of `(a, x)`

Step 4 of the proof of Lemma `hotv3:construction` uses the exact formula

> `v_a(x) = -(2/x)Φ(1/(ax²))`, `Φ(ε) = ∫_0^∞ e^{-v - εv²/2} dv`; since `|Φ'| ≤ 1`, it gives
> `|∂_a v_a| ≤ 2a⁻²x⁻³` and `|v_a'| ≤ Cx⁻²`.

This file proves the formula (`vA_eq_phi`, by the substitution `t = x + v/(ax)`), the
derivatives of the moments `M_n(ε) = ∫_0^∞ vⁿ e^{-v - εv²/2}` (`hasDerivAt_phiM`,
`M_n' = -M_{n+2}/2`, `0 ≤ M_n ≤ n!`), so that `-1 ≤ Φ' ≤ 0` and `0 ≤ Φ'' ≤ 6`, and introduces
`Ψ(ε) = (Φ(ε) - 1)/ε` (`-1 ≤ Ψ ≤ 0`, `0 ≤ Ψ' ≤ 3`) and its primitive `Ξ(e) = ∫_0^e Ψ`. With
`G(a, x) = -2 log x + Ξ(1/(ax²))` one has `∂_xG = v_a` (`hasDerivAt_hotG`), hence the closed form
of the free temperature `W(x) = w₊ + G(a, x) - G(a, R)` (`Wfree_eq_hotG`). In this form all
parameter derivatives of `W` are explicit.
-/
import ThermoBlowup.HotRegime
import Mathlib.Analysis.Calculus.ParametricIntegral

open Real Set Filter Topology MeasureTheory Metric
open scoped Nat

namespace ThermoBlowup

/-! ### The moments `M_n(ε)` -/

/-- `M_n(ε) = ∫_0^∞ vⁿ e^{-v - εv²/2} dv`. -/
noncomputable def phiM (n : ℕ) (ε : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), v ^ n * exp (-v - ε * v ^ 2 / 2)

lemma integrableOn_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * exp (-v)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  ring

lemma integral_pow_mul_exp_neg (n : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ n * exp (-v) = n ! := by
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  ring

lemma exp_quad_le {v ε : ℝ} (hε : 0 ≤ ε) : exp (-v - ε * v ^ 2 / 2) ≤ exp (-v) :=
  exp_le_exp.mpr (by nlinarith [sq_nonneg v])

lemma integrableOn_phiM (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IntegrableOn (fun v => v ^ n * exp (-v - ε * v ^ 2 / 2)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_pow_mul_exp_neg n) ?_ ?_
  · exact (by fun_prop : Continuous fun v : ℝ => v ^ n * exp (-v - ε * v ^ 2 / 2)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv0 : 0 < v := hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_quad_le hε) (by positivity)

lemma phiM_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ phiM n ε :=
  setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (pow_nonneg (le_of_lt hv) n) (exp_pos _).le

lemma phiM_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : phiM n ε ≤ n ! := by
  rw [← integral_pow_mul_exp_neg n]
  refine setIntegral_mono_on (integrableOn_phiM n hε) (integrableOn_pow_mul_exp_neg n)
    measurableSet_Ioi fun v hv => ?_
  exact mul_le_mul_of_nonneg_left (exp_quad_le hε) (pow_nonneg (le_of_lt hv) n)

/-- **`M_n' = -M_{n+2}/2`** (differentiation under the integral sign). -/
lemma hasDerivAt_phiM (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (phiM n) (-(phiM (n + 2) ε) / 2) ε := by
  have hs : ball ε (ε / 2) ∈ 𝓝 ε := ball_mem_nhds ε (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x v => v ^ n * exp (-v - x * v ^ 2 / 2))
    (F' := fun x v => -(v ^ (n + 2) * exp (-v - x * v ^ 2 / 2)) / 2)
    (bound := fun v => v ^ (n + 2) * exp (-v) / 2) hs
    (Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun v : ℝ => v ^ n * exp (-v - x * v ^ 2 / 2)).aestronglyMeasurable)
    (integrableOn_phiM n hε.le)
    ((by fun_prop : Continuous fun v : ℝ =>
      -(v ^ (n + 2) * exp (-v - ε * v ^ 2 / 2)) / 2).aestronglyMeasurable)
    ?_ ((integrableOn_pow_mul_exp_neg (n + 2)).div_const 2) ?_
  · obtain ⟨-, h⟩ := key
    have e : (∫ v in Ioi (0 : ℝ), -(v ^ (n + 2) * exp (-v - ε * v ^ 2 / 2)) / 2) =
        -(phiM (n + 2) ε) / 2 := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_neg]; rfl
    rw [e] at h
    exact h
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv x hx => ?_)
    have hv0 : 0 < v := hv
    have hx0 : 0 ≤ x := by
      have h1 := mem_ball.mp hx
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (exp_quad_le hx0) (by positivity)
  · refine Eventually.of_forall fun v x _ => ?_
    have h1 : HasDerivAt (fun x => -v - x * v ^ 2 / 2) (-(v ^ 2 / 2)) x :=
      ((((hasDerivAt_id' x).mul_const (v ^ 2)).div_const 2).const_sub (-v)).congr_deriv
        (by ring)
    have h3 := (h1.exp).const_mul (v ^ n)
    convert h3 using 1
    ring

/-! ### `Φ`, `Ψ = (Φ - 1)/ε` and its primitive `Ξ` -/

/-- `Φ(ε) = ∫_0^∞ e^{-v - εv²/2} dv`. -/
noncomputable def hotPhi (ε : ℝ) : ℝ := phiM 0 ε

lemma hotPhi_eq (ε : ℝ) : hotPhi ε = ∫ v in Ioi (0 : ℝ), exp (-v - ε * v ^ 2 / 2) := by
  unfold hotPhi phiM
  simp

lemma integral_exp_neg_Ioi_zero' : ∫ v in Ioi (0 : ℝ), exp (-v) = 1 := by
  have := integral_pow_mul_exp_neg 0
  simpa using this

/-- `Φ' = -M_2/2`. -/
noncomputable def hotPhiD (ε : ℝ) : ℝ := -(phiM 2 ε) / 2

lemma hasDerivAt_hotPhi {ε : ℝ} (hε : 0 < ε) : HasDerivAt hotPhi (hotPhiD ε) ε :=
  hasDerivAt_phiM 0 hε

lemma hasDerivAt_hotPhiD {ε : ℝ} (hε : 0 < ε) : HasDerivAt hotPhiD (phiM 4 ε / 4) ε := by
  have h := (hasDerivAt_phiM 2 hε).const_mul (-1 / 2)
  have e : hotPhiD = fun x => -1 / 2 * phiM 2 x := by funext x; unfold hotPhiD; ring
  rw [e]
  refine h.congr_deriv ?_
  show -1 / 2 * (-(phiM 4 ε) / 2) = phiM 4 ε / 4
  ring

lemma phiM_two_le {ε : ℝ} (hε : 0 ≤ ε) : phiM 2 ε ≤ 2 := by
  have := phiM_le 2 hε; simpa using this

lemma phiM_four_le {ε : ℝ} (hε : 0 ≤ ε) : phiM 4 ε ≤ 24 := by
  have := phiM_le 4 hε
  have e : ((4 : ℕ)! : ℝ) = 24 := by norm_num [Nat.factorial]
  linarith

/-- `0 ≤ 1 - e^{-z} ≤ z` and `0 ≤ 1 - (1 + z)e^{-z} ≤ z²/2` for `z ≥ 0`. -/
lemma one_sub_exp_neg_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 1 - exp (-z) ∧ 1 - exp (-z) ≤ z := by
  have h1 : exp (-z) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 := add_one_le_exp (-z)
  constructor <;> linarith

lemma one_sub_one_add_mul_exp_neg_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 1 - (1 + z) * exp (-z) ∧ 1 - (1 + z) * exp (-z) ≤ z ^ 2 / 2 := by
  constructor
  · have h := add_one_le_exp z
    have e : (1 + z) * exp (-z) ≤ exp z * exp (-z) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    rw [← exp_add, add_neg_cancel, exp_zero] at e
    linarith
  · -- `h(z) = z²/2 - 1 + (1 + z)e^{-z}` is nondecreasing with `h(0) = 0`
    have hd : ∀ u, HasDerivAt (fun u => u ^ 2 / 2 - 1 + (1 + u) * exp (-u))
        (u * (1 - exp (-u))) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - 1) u u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).sub_const 1
        convert this using 1; push_cast; ring
      have h2 : HasDerivAt (fun u : ℝ => (1 + u) * exp (-u)) (exp (-u) - (1 + u) * exp (-u)) u := by
        have := ((hasDerivAt_id' u).const_add 1).fun_mul ((hasDerivAt_neg u).exp)
        convert this using 1; ring
      convert h1.fun_add h2 using 1
      ring
    have hmono : MonotoneOn (fun u => u ^ 2 / 2 - 1 + (1 + u) * exp (-u)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
      rw [(hd u).deriv]
      have hu' : 0 ≤ u := by
        rw [interior_Ici] at hu; exact le_of_lt hu
      exact mul_nonneg hu' (one_sub_exp_neg_bounds hu').1
    have := hmono (Set.mem_Ici.mpr le_rfl) hz hz
    simp at this
    linarith

lemma hotPhi_le_one {ε : ℝ} (hε : 0 ≤ ε) : hotPhi ε ≤ 1 := by
  have := phiM_le 0 hε; simpa [hotPhi] using this

/-- `1 - Φ(ε) = ∫_0^∞ e^{-v}(1 - e^{-εv²/2})`. -/
lemma one_sub_hotPhi {ε : ℝ} (hε : 0 ≤ ε) :
    1 - hotPhi ε = ∫ v in Ioi (0 : ℝ), exp (-v) * (1 - exp (-(ε * v ^ 2 / 2))) := by
  have i0 : IntegrableOn (fun v : ℝ => exp (-v)) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg 0
  have i1 : IntegrableOn (fun v : ℝ => exp (-v - ε * v ^ 2 / 2)) (Ioi 0) := by
    simpa using integrableOn_phiM 0 hε
  have e : ∀ v : ℝ, exp (-v) * (1 - exp (-(ε * v ^ 2 / 2))) =
      exp (-v) - exp (-v - ε * v ^ 2 / 2) := by
    intro v; rw [mul_sub, mul_one, ← exp_add]; ring_nf
  simp_rw [e]
  rw [MeasureTheory.integral_sub (f := fun v => exp (-v))
    (g := fun v => exp (-v - ε * v ^ 2 / 2)) i0 i1, integral_exp_neg_Ioi_zero', hotPhi_eq]

lemma hotPhi_ge {ε : ℝ} (hε : 0 ≤ ε) : 1 - ε ≤ hotPhi ε := by
  have h := one_sub_hotPhi hε
  have hle : ∫ v in Ioi (0 : ℝ), exp (-v) * (1 - exp (-(ε * v ^ 2 / 2))) ≤
      ∫ v in Ioi (0 : ℝ), ε / 2 * (v ^ 2 * exp (-v)) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun v hv => ?_
    · refine Integrable.mono' (integrableOn_pow_mul_exp_neg 0) ?_ ?_
      · exact (by fun_prop : Continuous fun v : ℝ =>
          exp (-v) * (1 - exp (-(ε * v ^ 2 / 2)))).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
        have hz : 0 ≤ ε * v ^ 2 / 2 := by positivity
        obtain ⟨h1, h2⟩ := one_sub_exp_neg_bounds hz
        have h3 : 1 - exp (-(ε * v ^ 2 / 2)) ≤ 1 := by linarith [exp_pos (-(ε * v ^ 2 / 2))]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le h1)]
        simp only [pow_zero, one_mul]
        exact mul_le_of_le_one_right (exp_pos _).le h3
    · exact (integrableOn_pow_mul_exp_neg 2).const_mul _
    · have hz : 0 ≤ ε * v ^ 2 / 2 := by positivity
      have h2 := (one_sub_exp_neg_bounds hz).2
      calc exp (-v) * (1 - exp (-(ε * v ^ 2 / 2))) ≤ exp (-v) * (ε * v ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = ε / 2 * (v ^ 2 * exp (-v)) := by ring
  rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg 2] at hle
  norm_num at hle
  linarith

/-- `Ψ(ε) = (Φ(ε) - 1)/ε`. -/
noncomputable def hotPsi (ε : ℝ) : ℝ := (hotPhi ε - 1) / ε

lemma hotPsi_bounds {ε : ℝ} (hε : 0 < ε) : -1 ≤ hotPsi ε ∧ hotPsi ε ≤ 0 := by
  have h1 := hotPhi_ge hε.le
  have h2 := hotPhi_le_one hε.le
  unfold hotPsi
  constructor
  · rw [le_div_iff₀ hε]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

lemma abs_hotPsi_le {ε : ℝ} (hε : 0 < ε) : |hotPsi ε| ≤ 1 := by
  obtain ⟨h1, h2⟩ := hotPsi_bounds hε
  exact abs_le.mpr ⟨h1, by linarith⟩

lemma hotPhi_eq_psi {ε : ℝ} (hε : 0 < ε) : hotPhi ε = 1 + ε * hotPsi ε := by
  unfold hotPsi; field_simp; ring

/-- The numerator of `Ψ'`: `εΦ'(ε) - Φ(ε) + 1 = ∫ e^{-v}(1 - (1 + εv²/2)e^{-εv²/2})`. -/
lemma psi_num_eq {ε : ℝ} (hε : 0 ≤ ε) :
    ε * hotPhiD ε - hotPhi ε + 1 =
      ∫ v in Ioi (0 : ℝ), exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2))) := by
  have i0 : IntegrableOn (fun v : ℝ => exp (-v)) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg 0
  have i1 : IntegrableOn (fun v : ℝ => exp (-v - ε * v ^ 2 / 2)) (Ioi 0) := by
    simpa using integrableOn_phiM 0 hε
  have i2 : IntegrableOn (fun v : ℝ => ε / 2 * (v ^ 2 * exp (-v - ε * v ^ 2 / 2))) (Ioi 0) :=
    (integrableOn_phiM 2 hε).const_mul (ε / 2)
  have e : ∀ v : ℝ, exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2))) =
      exp (-v) - exp (-v - ε * v ^ 2 / 2) - ε / 2 * (v ^ 2 * exp (-v - ε * v ^ 2 / 2)) := by
    intro v
    have e3 : exp (-v - ε * v ^ 2 / 2) = exp (-v) * exp (-(ε * v ^ 2 / 2)) := by
      rw [← exp_add]; ring_nf
    rw [e3]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_sub (f := fun v => exp (-v) - exp (-v - ε * v ^ 2 / 2))
      (g := fun v => ε / 2 * (v ^ 2 * exp (-v - ε * v ^ 2 / 2))) (i0.sub i1) i2,
    MeasureTheory.integral_sub (f := fun v => exp (-v))
      (g := fun v => exp (-v - ε * v ^ 2 / 2)) i0 i1,
    integral_exp_neg_Ioi_zero', MeasureTheory.integral_const_mul, ← hotPhi_eq]
  unfold hotPhiD phiM
  ring

lemma psi_num_bounds {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ε * hotPhiD ε - hotPhi ε + 1 ∧ ε * hotPhiD ε - hotPhi ε + 1 ≤ 3 * ε ^ 2 := by
  rw [psi_num_eq hε]
  have hint : IntegrableOn
      (fun v : ℝ => exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2)))) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_pow_mul_exp_neg 4).const_mul (ε ^ 2 / 8)) ?_ ?_
    · exact (by fun_prop : Continuous fun v : ℝ =>
        exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2)))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
      have hz : 0 ≤ ε * v ^ 2 / 2 := by positivity
      obtain ⟨h1, h2⟩ := one_sub_one_add_mul_exp_neg_bounds hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le h1)]
      calc exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2))) ≤
            exp (-v) * ((ε * v ^ 2 / 2) ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = ε ^ 2 / 8 * (v ^ 4 * exp (-v)) := by ring
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
    have hz : 0 ≤ ε * v ^ 2 / 2 := by positivity
    exact mul_nonneg (exp_pos _).le (one_sub_one_add_mul_exp_neg_bounds hz).1
  · have hle := setIntegral_mono_on hint ((integrableOn_pow_mul_exp_neg 4).const_mul (ε ^ 2 / 8))
      measurableSet_Ioi (fun v _ => by
        have hz : 0 ≤ ε * v ^ 2 / 2 := by positivity
        have h2 := (one_sub_one_add_mul_exp_neg_bounds hz).2
        calc exp (-v) * (1 - (1 + ε * v ^ 2 / 2) * exp (-(ε * v ^ 2 / 2))) ≤
              exp (-v) * ((ε * v ^ 2 / 2) ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
          _ = ε ^ 2 / 8 * (v ^ 4 * exp (-v)) := by ring)
    rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg 4] at hle
    norm_num [Nat.factorial] at hle
    linarith

/-- `Ψ' = (εΦ'(ε) - Φ(ε) + 1)/ε²`. -/
noncomputable def hotPsiD (ε : ℝ) : ℝ := (ε * hotPhiD ε - hotPhi ε + 1) / ε ^ 2

lemma hasDerivAt_hotPsi {ε : ℝ} (hε : 0 < ε) : HasDerivAt hotPsi (hotPsiD ε) ε := by
  have h : HasDerivAt (fun x => (hotPhi x - 1) / x)
      ((hotPhiD ε * ε - (hotPhi ε - 1) * 1) / ε ^ 2) ε :=
    ((hasDerivAt_hotPhi hε).sub_const 1).fun_div (hasDerivAt_id' ε) hε.ne'
  unfold hotPsi hotPsiD
  refine h.congr_deriv ?_
  ring

lemma hotPsiD_bounds {ε : ℝ} (hε : 0 < ε) : 0 ≤ hotPsiD ε ∧ hotPsiD ε ≤ 3 := by
  obtain ⟨h1, h2⟩ := psi_num_bounds hε.le
  unfold hotPsiD
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- `|Ψ(y) - Ψ(z)| ≤ 3|y - z|` on `(0, ∞)`. -/
lemma hotPsi_lip {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : |hotPsi y - hotPsi z| ≤ 3 * |y - z| := by
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := hotPsi)
    (fun u hu => (hasDerivAt_hotPsi hu).hasDerivWithinAt)
    (fun u hu => by
      obtain ⟨h1, h2⟩ := hotPsiD_bounds hu
      rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2) hz hy
  simpa [Real.norm_eq_abs] using this

/-- `|Φ'(y) - Φ'(z)| ≤ 6|y - z|` on `(0, ∞)`. -/
lemma hotPhiD_lip {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    |hotPhiD y - hotPhiD z| ≤ 6 * |y - z| := by
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := hotPhiD)
    (C := 6) (fun u hu => (hasDerivAt_hotPhiD hu).hasDerivWithinAt)
    (fun u hu => by
      have h1 := phiM_nonneg 4 u
      have h2 := phiM_four_le (le_of_lt hu)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith) hz hy
  simpa [Real.norm_eq_abs] using this

lemma abs_hotPhiD_le {ε : ℝ} (hε : 0 ≤ ε) : |hotPhiD ε| ≤ 1 := by
  have h1 := phiM_nonneg 2 ε
  have h2 := phiM_two_le hε
  unfold hotPhiD
  rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  linarith

lemma continuousOn_hotPsi : ContinuousOn hotPsi (Ioi 0) := fun ε hε =>
  (hasDerivAt_hotPsi hε).continuousAt.continuousWithinAt

/-- `Ξ(e) = ∫_0^e Ψ`. -/
noncomputable def hotXi (e : ℝ) : ℝ := ∫ s in (0 : ℝ)..e, hotPsi s

lemma intervalIntegrable_hotPsi {e : ℝ} (he : 0 < e) : IntervalIntegrable hotPsi volume 0 e := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le he.le]
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp)) ?_ ?_
  · exact (continuousOn_hotPsi.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs]; exact abs_hotPsi_le hs.1

lemma hasDerivAt_hotXi {e : ℝ} (he : 0 < e) : HasDerivAt hotXi (hotPsi e) e :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_hotPsi he)
    (continuousOn_hotPsi.stronglyMeasurableAtFilter isOpen_Ioi e he)
    (continuousOn_hotPsi.continuousAt (Ioi_mem_nhds he))

/-! ### The formula for `v_a` and the closed form of the free temperature -/

/-- **`v_a(x) = -(2/x)Φ(1/(ax²))`** (substitution `t = x + v/(ax)`). -/
lemma vA_eq_phi {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    vA a x = -(2 / x) * hotPhi (1 / (a * x ^ 2)) := by
  have hc : 0 < 1 / (a * x) := by positivity
  set c := 1 / (a * x) with hcdef
  have himg : (fun v => x + c * v) '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have : 0 < c * v := mul_pos hc hv
      simp only [mem_Ioi]; linarith
    · intro hy
      have hyx : 0 < y - x := by simp only [mem_Ioi] at hy; linarith
      refine ⟨(y - x) / c, div_pos hyx hc, ?_⟩
      simp only
      field_simp
      ring
  have hinj : InjOn (fun v => x + c * v) (Ioi 0) := by
    intro u _ v _ huv
    simp only at huv
    have := mul_left_cancel₀ hc.ne' (by linarith : c * u = c * v)
    exact this
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun v => x + c * v) (f' := fun _ => c) measurableSet_Ioi
    (fun v _ => (((hasDerivAt_id v).const_mul c).const_add x).hasDerivWithinAt.congr_deriv
      (by simp)) hinj (fun t => exp (-(a * t ^ 2 / 2)) * 1)
  rw [himg] at hsub
  unfold vA back
  simp only at hsub ⊢
  rw [hsub]
  have e1 : ∀ v : ℝ, |c| • (exp (-(a * (x + c * v) ^ 2 / 2)) * 1) =
      c * exp (-(a * x ^ 2 / 2)) * exp (-v - 1 / (a * x ^ 2) * v ^ 2 / 2) := by
    intro v
    rw [abs_of_pos hc, smul_eq_mul, mul_one, mul_assoc, ← exp_add]
    congr 2
    rw [hcdef]
    field_simp
    ring
  simp_rw [e1]
  rw [MeasureTheory.integral_const_mul, ← hotPhi_eq]
  have e2 : exp (a * x ^ 2 / 2) * (c * exp (-(a * x ^ 2 / 2)) * hotPhi (1 / (a * x ^ 2))) =
      c * hotPhi (1 / (a * x ^ 2)) := by
    rw [show exp (a * x ^ 2 / 2) * (c * exp (-(a * x ^ 2 / 2)) * hotPhi (1 / (a * x ^ 2))) =
      c * hotPhi (1 / (a * x ^ 2)) * (exp (a * x ^ 2 / 2) * exp (-(a * x ^ 2 / 2))) by ring,
      ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [e2, hcdef]
  field_simp

/-- The primitive `G(a, x) = -2 log x + Ξ(1/(ax²))` of `v_a`. -/
noncomputable def hotG (a x : ℝ) : ℝ := -2 * log x + hotXi (1 / (a * x ^ 2))

lemma hasDerivAt_hotG {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (hotG a) (vA a x) x := by
  have hε : 0 < 1 / (a * x ^ 2) := by positivity
  have h1 : HasDerivAt (fun x => 1 / (a * x ^ 2)) (-(2 / (a * x ^ 3))) x := by
    have h2 := ((hasDerivAt_pow 2 x).const_mul a).inv (by positivity : a * x ^ 2 ≠ 0)
    convert h2 using 1
    · funext y; simp [one_div]
    · field_simp; ring
  have h4 : HasDerivAt (hotXi ∘ fun y => 1 / (a * y ^ 2))
      (hotPsi (1 / (a * x ^ 2)) * -(2 / (a * x ^ 3))) x := (hasDerivAt_hotXi hε).comp x h1
  have h3 : HasDerivAt (fun y => -2 * log y + hotXi (1 / (a * y ^ 2)))
      (-2 * x⁻¹ + hotPsi (1 / (a * x ^ 2)) * -(2 / (a * x ^ 3))) x :=
    ((hasDerivAt_log hx.ne').const_mul (-2)).fun_add h4
  unfold hotG
  refine h3.congr_deriv ?_
  rw [vA_eq_phi ha hx, hotPhi_eq_psi hε]
  field_simp
  ring

/-- **The closed form of the free temperature**: `W(x) = w₊ + G(a, x) - G(a, R)`. -/
lemma Wfree_eq_hotG {a R wp x : ℝ} (ha : 0 < a) (hR : 0 < R) (hx : 0 < x) :
    Wfree a R wp x = wp + (hotG a x - hotG a R) := by
  unfold Wfree
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    have hu0 : 0 < u := by
      rcases le_total R x with h | h
      · rw [uIcc_of_le h] at hu; linarith [hu.1]
      · rw [uIcc_of_ge h] at hu; linarith [hu.1]
    exact hasDerivAt_hotG ha hu0
  · exact (continuous_vA ha).intervalIntegrable R x

end ThermoBlowup
