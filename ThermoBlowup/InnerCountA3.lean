/-
Copyright (c) 2026. All rights reserved.

# Track I, Part 3: Decay Bounds, Holomorphic Fixed Points, `volK`, Left Volterra & Compact IVP

This file builds the first half of the analytic ODE machinery for the scalar resolvent
`R_{ℓ²} = (ℓ² - ∂² + q)⁻¹`:

* Exponential decay bounds for `innerQ` at `-∞`, `innerQ - 1/2` at `+∞`, and `uVec` on `ℝ`
  (`uVec x ≤ CwDecay * exp(-|x| / 3)`).
* Elementary calculus tools: `hasDerivAt_of_quadratic_remainder`, `hasDerivAt_glue`, and
  `ode_unique_on_univ` (Gronwall uniqueness for `u'' = V u`).
* Reusable Banach-space holomorphic fixed point engine `holoFixedPt` (`u(z) = (1 - L(z))⁻¹ b(z)`),
  with uniqueness, norm bound, holomorphy, and conjugation symmetry `holoFixedPt_conj`.
* Entire Volterra kernel `volK z r = ∫_0^r e^{-2zs} ds` with bounds and quadratic Taylor
  remainders in `z`.
* Junction points `xLeft < 0`, `xRight = 6`, and right decay exponent `gammaL ℓ = √(1/2 + ℓ²)`.
* **Piece 1 (`LeftVolterra`)**: `leftH ℓ` and `leftU ℓ x = e^{ℓx} leftH ℓ x` solving
  `u'' = (q + ℓ²) u` on `(-∞, xLeft]`, holomorphic on `ball 0 (1 / 32)`, with sharp decay bounds
  `|leftH ℓ x - 1| ≤ 12 CqLeft e^x` and conjugation symmetry.
* **Piece 2 (`CompactIVP`)**: weighted Picard IVP `cmpU` for `u'' = (V + ℓ²) u` on any compact
  interval `[a, b]` (`|V| ≤ 1/2`, `‖ℓ‖ ≤ 1/2`), holomorphic, even/conjugation-preserving.
-/
import ThermoBlowup.InnerCountA2
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.InnerCount

/-! ### Exponential decay bounds for `innerQ` and `uVec` -/

/-- The constant `C_q = e^{-c₀}/2 > 0` controlling `q(x) ≤ C_q e^x` on `(-∞, 0]`. -/
noncomputable def CqLeft : ℝ := Real.exp (-innerC0) / 2

lemma CqLeft_pos : 0 < CqLeft := by unfold CqLeft; positivity

lemma innerQ_le_exp_neg {x : ℝ} (hx : x ≤ 0) :
    innerQ x ≤ CqLeft * Real.exp x := by
  have h1 := (innerTheta_sub_le hx).1
  unfold innerQ CqLeft
  have hexp : Real.exp (-innerTheta x) ≤ Real.exp (-innerC0) * Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

lemma abs_innerQ_sub_half_le {x : ℝ} (hx : 0 ≤ x) :
    |innerQ x - 1 / 2| ≤ Real.exp (-(x / √2)) := by
  have hle : innerQ x ≤ 1 / 2 := innerQ_le_half x
  rw [abs_of_nonpos (by linarith), neg_sub]
  unfold innerQ
  have h1 : 1 - Real.exp (-innerTheta x) ≤ innerTheta x := by
    linarith [Real.add_one_le_exp (-innerTheta x)]
  have h2 : innerTheta x ≤ Cplus * Real.exp (-(x / √2)) := (innerTheta_bounds_pos hx).2
  have h3 : Cplus < 2 := Cplus_lt_two
  have h4 : 0 < Real.exp (-(x / √2)) := Real.exp_pos _
  nlinarith

/-- Global exponential decay constant for `w(x) = uVec x = √(V(x))`. -/
noncomputable def CwDecay : ℝ := max 1 (√(3 / 2) * Real.exp (-innerC0 / 3))

lemma CwDecay_pos : 0 < CwDecay := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem uVec_le_exp_neg_third (x : ℝ) : uVec x ≤ CwDecay * Real.exp (-|x| / 3) := by
  unfold uVec
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hV : thV x ≤ Real.exp (-(x / √2)) := by
      unfold thV
      have hq := innerQ_le_half x
      have hqp := innerQ_pos' x
      have hθ := (innerTheta_bounds_pos hx).2
      have hθp := innerTheta_pos x
      have hC := Cplus_lt_two
      have he := Real.exp_pos (-(x / √2))
      nlinarith
    have hrate : -(x / (2 * √2)) ≤ -x / 3 := by
      have hs : 2 * √2 ≤ 3 := by
        have hsq : (2 * √2) ^ 2 ≤ 3 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hpos : 0 < 2 * √2 := by positivity
      have hdiv : x / 3 ≤ x / (2 * √2) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos]
        nlinarith
      linarith
    have hsq : √(thV x) ≤ Real.exp (-x / 3) := by
      calc √(thV x) ≤ √(Real.exp (-(x / √2))) := Real.sqrt_le_sqrt hV
        _ = Real.exp (-(x / (2 * √2))) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
            congr 1; ring
        _ ≤ Real.exp (-x / 3) := Real.exp_le_exp.mpr hrate
    have h1 : (1 : ℝ) ≤ CwDecay := le_max_left _ _
    have he := Real.exp_pos (-x / 3)
    nlinarith
  · rw [abs_of_nonpos hx]
    have hθ := (innerTheta_sub_le hx).1
    have hθp := innerTheta_pos x
    have ht : innerTheta x * Real.exp (-innerTheta x / 3) ≤ 3 := by
      have h1 : innerTheta x / 3 ≤ Real.exp (innerTheta x / 3) := by
        linarith [Real.add_one_le_exp (innerTheta x / 3)]
      have he : Real.exp (-innerTheta x / 3) * Real.exp (innerTheta x / 3) = 1 := by
        rw [← Real.exp_add, show -innerTheta x / 3 + innerTheta x / 3 = 0 by ring, Real.exp_zero]
      have hep := Real.exp_pos (-innerTheta x / 3)
      nlinarith
    have hV : thV x ≤ (3 / 2) * Real.exp (-2 * innerC0 / 3) * Real.exp (2 * x / 3) := by
      rw [thV_eq]
      have hsplit : Real.exp (-innerTheta x) =
          Real.exp (-innerTheta x / 3) * Real.exp (-2 * innerTheta x / 3) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-2 * innerTheta x / 3) ≤
          Real.exp (-2 * innerC0 / 3) * Real.exp (2 * x / 3) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hep := Real.exp_pos (-2 * innerTheta x / 3)
      have hep2 := Real.exp_pos (-innerTheta x / 3)
      calc innerTheta x * Real.exp (-innerTheta x) / 2 =
            (innerTheta x * Real.exp (-innerTheta x / 3)) * Real.exp (-2 * innerTheta x / 3) / 2 := by
              rw [hsplit]; ring
        _ ≤ 3 * (Real.exp (-2 * innerC0 / 3) * Real.exp (2 * x / 3)) / 2 := by
              gcongr
        _ = (3 / 2) * Real.exp (-2 * innerC0 / 3) * Real.exp (2 * x / 3) := by ring
    have hsqrt : √(thV x) ≤ √(3 / 2) * Real.exp (-innerC0 / 3) * Real.exp (x / 3) := by
      calc √(thV x) ≤ √((3 / 2) * Real.exp (-2 * innerC0 / 3) * Real.exp (2 * x / 3)) :=
            Real.sqrt_le_sqrt hV
        _ = √(3 / 2) * √(Real.exp (-2 * innerC0 / 3)) * √(Real.exp (2 * x / 3)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        _ = √(3 / 2) * Real.exp (-innerC0 / 3) * Real.exp (x / 3) := by
            have hse : ∀ a : ℝ, √(Real.exp a) = Real.exp (a / 2) := fun a => by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
            rw [hse, hse]
            have e1 : -2 * innerC0 / 3 / 2 = -innerC0 / 3 := by ring
            have e2 : 2 * x / 3 / 2 = x / 3 := by ring
            rw [e1, e2]
    have hC : √(3 / 2) * Real.exp (-innerC0 / 3) ≤ CwDecay := le_max_right _ _
    have he := Real.exp_pos (x / 3)
    have hneg : - -x / 3 = x / 3 := by ring
    rw [hneg]
    nlinarith

lemma integrableOn_exp_neg_div_sqrt_two (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t / √2))) (Ici a) volume ∧
      ∫ t in Ici a, Real.exp (-(t / √2)) = √2 * Real.exp (-(a / √2)) := by
  have heq : (fun t : ℝ => Real.exp (-(t / √2))) = fun t => Real.exp ((-(1 / √2)) * t) := by
    funext t; congr 1; ring
  have hneg : -(1 / √2 : ℝ) < 0 := by
    have hpos : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-(t / √2))) (Ioi a) volume := by
    rw [heq]; exact integrableOn_exp_mul_Ioi hneg a
  have hIci : IntegrableOn (fun t : ℝ => Real.exp (-(t / √2))) (Ici a) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hIci, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun t : ℝ => -√2 * Real.exp (-(t / √2)))
      (Real.exp (-(t / √2))) t := fun t _ => by
    have h := (((hasDerivAt_id' t).const_mul (-(1 / √2))).exp).const_mul (-√2)
    have hfn : (fun y : ℝ => -√2 * Real.exp (-(1 / √2) * y)) =
        fun y : ℝ => -√2 * Real.exp (-(y / √2)) := by
      funext y; congr 2; ring
    rw [hfn] at h
    refine h.congr_deriv ?_
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    have he1 : -(1 / √2) * t = -(t / √2) := by ring
    rw [he1]; field_simp
  have htop : Tendsto (fun t : ℝ => -√2 * Real.exp (-(t / √2))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul (-√2)
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    show -√2 * Real.exp (-(1 / √2) * t) = -√2 * Real.exp (-(t / √2))
    congr 2; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hIoi htop]
  ring

/-! ### Elementary calculus helpers: quadratic remainder, gluing, ODE uniqueness -/

lemma hasDerivAt_of_quadratic_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} {f' : E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hquad : ∀ h : ℂ, ‖h‖ < r → ‖f (z + h) - f z - h • f'‖ ≤ C * ‖h‖ ^ 2) :
    HasDerivAt f f' z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r (ε / (C + 1)), lt_min hr (by positivity), fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hhr : ‖h‖ < r := lt_of_lt_of_le hh (min_le_left _ _)
  have hhe : ‖h‖ < ε / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  have h1 := hquad h hhr
  have h2 : C * ‖h‖ ≤ ε := by
    have hCp : 0 < C + 1 := by linarith
    have h3 : ‖h‖ * (C + 1) ≤ ε := (lt_div_iff₀ hCp).mp hhe |>.le
    nlinarith [norm_nonneg h]
  calc ‖f (z + h) - f z - h • f'‖ ≤ C * ‖h‖ ^ 2 := h1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

/-- Gluing two functions with matching value and one-sided derivatives at `c`. -/
lemma hasDerivAt_glue (c : ℝ) {f g f' g' : ℝ → ℂ}
    (hf : ∀ x ≤ c, HasDerivWithinAt f (f' x) (Iic c) x)
    (hg : ∀ x ≥ c, HasDerivWithinAt g (g' x) (Ici c) x)
    (hval : f c = g c) (hder : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ c then f t else g t) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | hxc | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hnhds : Iio c ∈ 𝓝 x := isOpen_Iio.mem_nhds hlt
    have hmem : Iic c ∈ 𝓝 x := Filter.mem_of_superset hnhds Iio_subset_Iic_self
    have hd : HasDerivAt f (f' x) x := (hf x hlt.le).hasDerivAt hmem
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    simp [le_of_lt (mem_Iio.mp ht)]
  · subst hxc
    simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun t => if t ≤ x then f t else g t) (f' x) (Iic x) x :=
      (hf x le_rfl).congr (fun t ht => by simp [mem_Iic.mp ht]) (by simp)
    have hR : HasDerivWithinAt (fun t => if t ≤ x then f t else g t) (f' x) (Ici x) x := by
      rw [hder]
      refine (hg x le_rfl).congr (fun t ht => ?_) (by simp [hval])
      by_cases htc : t ≤ x
      · have heq : t = x := le_antisymm htc ht
        simp [heq, hval]
      · simp [htc]
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hU.hasDerivAt Filter.univ_mem
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hnhds : Ioi c ∈ 𝓝 x := isOpen_Ioi.mem_nhds hgt
    have hmem : Ici c ∈ 𝓝 x := Filter.mem_of_superset hnhds Ioi_subset_Ici_self
    have hd : HasDerivAt g (g' x) x := (hg x hgt.le).hasDerivAt hmem
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    simp [not_le.mpr (mem_Ioi.mp ht)]

/-- **Global uniqueness for `u'' = V u`** with bounded `V : ℝ → ℂ`, proved via Gronwall
monotonicity of `E(x) = ‖u(x)‖² + ‖u'(x)‖²`. -/
theorem ode_unique_on_univ {V u u' : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ x, ‖V x‖ ≤ B)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (V x * u x) x)
    {c : ℝ} (hc0 : u c = 0) (hc1 : u' c = 0) (x : ℝ) :
    u x = 0 ∧ u' x = 0 := by
  let E : ℝ → ℝ := fun t => ‖u t‖ ^ 2 + ‖u' t‖ ^ 2
  let E' : ℝ → ℝ := fun t => 2 * (conj (u t) * u' t).re + 2 * (conj (u' t) * (V t * u t)).re
  have hnorm_deriv : ∀ {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ),
      HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f' t).re) t := by
    intro f f' hf t
    have hre : HasDerivAt (fun s => (f s).re) (f' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t)
    have him : HasDerivAt (fun s => (f s).im) (f' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t)
    have hsq := (hre.pow 2).add (him.pow 2)
    have heq : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    refine hsq.congr_deriv ?_
    simp [Complex.mul_re]; ring
  have hE : ∀ t, HasDerivAt E (E' t) t := fun t => (hnorm_deriv hu t).add (hnorm_deriv hu' t)
  set M : ℝ := 1 + B with hMdef
  have hEbd : ∀ t, |E' t| ≤ M * E t := by
    intro t
    have h1 : |(conj (u t) * u' t).re| ≤ ‖u t‖ * ‖u' t‖ := by
      calc |(conj (u t) * u' t).re| ≤ ‖conj (u t) * u' t‖ := Complex.abs_re_le_norm _
        _ = ‖u t‖ * ‖u' t‖ := by rw [norm_mul, Complex.norm_conj]
    have h2 : |(conj (u' t) * (V t * u t)).re| ≤ B * (‖u t‖ * ‖u' t‖) := by
      calc |(conj (u' t) * (V t * u t)).re| ≤ ‖conj (u' t) * (V t * u t)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖u' t‖ * (‖V t‖ * ‖u t‖) := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖u' t‖ * (B * ‖u t‖) := by gcongr; exact hV t
        _ = B * (‖u t‖ * ‖u' t‖) := by ring
    have h3 : 2 * (‖u t‖ * ‖u' t‖) ≤ ‖u t‖ ^ 2 + ‖u' t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u t‖ - ‖u' t‖)]
    have htri : |E' t| ≤ 2 * |(conj (u t) * u' t).re| + 2 * |(conj (u' t) * (V t * u t)).re| := by
      unfold E'
      calc |2 * (conj (u t) * u' t).re + 2 * (conj (u' t) * (V t * u t)).re| ≤
            |2 * (conj (u t) * u' t).re| + |2 * (conj (u' t) * (V t * u t)).re| := abs_add_le _ _
        _ = 2 * |(conj (u t) * u' t).re| + 2 * |(conj (u' t) * (V t * u t)).re| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    show |E' t| ≤ (1 + B) * (‖u t‖ ^ 2 + ‖u' t‖ ^ 2)
    nlinarith
  have hEc : E c = 0 := by simp [E, hc0, hc1]
  have hEx0 : E x = 0 := by
    have hEnn : 0 ≤ E x := by unfold E; positivity
    rcases le_total c x with hcx | hxc
    · have hanti : Antitone (fun t => Real.exp (-M * t) * E t) :=
        antitone_of_hasDerivAt_nonpos
          (fun t => (((hasDerivAt_id' t).const_mul (-M)).exp.mul (hE t)))
          (fun t => by
            have hle := (abs_le.mp (hEbd t)).2
            have he := Real.exp_pos (-M * t)
            show Real.exp (-M * t) * (-M * 1) * E t + Real.exp (-M * t) * E' t ≤ 0
            have hfac : Real.exp (-M * t) * (-M * 1) * E t + Real.exp (-M * t) * E' t =
                Real.exp (-M * t) * (E' t - M * E t) := by ring
            rw [hfac]
            exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith))
      have hle : Real.exp (-M * x) * E x ≤ Real.exp (-M * c) * E c := hanti hcx
      rw [hEc, mul_zero] at hle
      have he := Real.exp_pos (-M * x)
      nlinarith
    · have hmono : Monotone (fun t => Real.exp (M * t) * E t) :=
        monotone_of_hasDerivAt_nonneg
          (fun t => (((hasDerivAt_id' t).const_mul M).exp.mul (hE t)))
          (fun t => by
            have hge := (abs_le.mp (hEbd t)).1
            have he := Real.exp_pos (M * t)
            show 0 ≤ Real.exp (M * t) * (M * 1) * E t + Real.exp (M * t) * E' t
            have hfac : Real.exp (M * t) * (M * 1) * E t + Real.exp (M * t) * E' t =
                Real.exp (M * t) * (E' t + M * E t) := by ring
            rw [hfac]
            exact mul_nonneg he.le (by linarith))
      have hle : Real.exp (M * x) * E x ≤ Real.exp (M * c) * E c := hmono hxc
      rw [hEc, mul_zero] at hle
      have he := Real.exp_pos (M * x)
      nlinarith
  have h1 : ‖u x‖ ^ 2 = 0 := by unfold E at hEx0; nlinarith [sq_nonneg ‖u x‖, sq_nonneg ‖u' x‖]
  have h2 : ‖u' x‖ ^ 2 = 0 := by unfold E at hEx0; nlinarith [sq_nonneg ‖u x‖, sq_nonneg ‖u' x‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

/-! ### Reusable Holomorphic Banach Fixed Point Engine -/

/-- The fixed point `u(z) = (1 - L(z))⁻¹ b(z)` of `u = b + L u` in a complex Banach space. -/
noncomputable def holoFixedPt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (L : ℂ → (X →L[ℂ] X)) (b : ℂ → X) (z : ℂ) : X :=
  Ring.inverse (1 - L z) (b z)

lemma holoFixedPt_isUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : ℂ → (X →L[ℂ] X)} {z : ℂ} (hL : ‖L z‖ < 1) :
    IsUnit ((1 : X →L[ℂ] X) - L z) :=
  Units.isUnit (Units.oneSub (L z) hL)

lemma holoFixedPt_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : ℂ → (X →L[ℂ] X)} {b : ℂ → X} {z : ℂ} (hL : ‖L z‖ < 1) :
    holoFixedPt L b z = b z + L z (holoFixedPt L b z) := by
  have hu := holoFixedPt_isUnit hL
  have h1 : ((1 : X →L[ℂ] X) - L z) (holoFixedPt L b z) = b z := by
    unfold holoFixedPt
    change (((1 : X →L[ℂ] X) - L z) * Ring.inverse (1 - L z)) (b z) = b z
    rw [Ring.mul_inverse_cancel _ hu]; rfl
  change holoFixedPt L b z - L z (holoFixedPt L b z) = b z at h1
  linear_combination (norm := module) h1

lemma holoFixedPt_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : ℂ → (X →L[ℂ] X)} {b : ℂ → X} {z : ℂ} (hL : ‖L z‖ < 1) {v : X}
    (hv : v = b z + L z v) : v = holoFixedPt L b z := by
  have hu := holoFixedPt_isUnit hL
  have h1 : ((1 : X →L[ℂ] X) - L z) v = b z := by
    change v - L z v = b z
    linear_combination (norm := module) hv
  have h2 : Ring.inverse (1 - L z) (((1 : X →L[ℂ] X) - L z) v) = v := by
    change (Ring.inverse (1 - L z) * ((1 : X →L[ℂ] X) - L z)) v = v
    rw [Ring.inverse_mul_cancel _ hu]; rfl
  rw [h1] at h2
  exact h2.symm

lemma holoFixedPt_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : ℂ → (X →L[ℂ] X)} {b : ℂ → X} {z : ℂ} (hL : ‖L z‖ ≤ 1 / 2) :
    ‖holoFixedPt L b z‖ ≤ 2 * ‖b z‖ := by
  have hlt : ‖L z‖ < 1 := by linarith
  have heq := holoFixedPt_eq (b := b) hlt
  have h1 : ‖holoFixedPt L b z‖ ≤ ‖b z‖ + ‖L z‖ * ‖holoFixedPt L b z‖ := by
    calc ‖holoFixedPt L b z‖ = ‖b z + L z (holoFixedPt L b z)‖ := congrArg norm heq
      _ ≤ ‖b z‖ + ‖L z (holoFixedPt L b z)‖ := norm_add_le _ _
      _ ≤ ‖b z‖ + ‖L z‖ * ‖holoFixedPt L b z‖ := by gcongr; exact (L z).le_opNorm _
  have h2 : ‖L z‖ * ‖holoFixedPt L b z‖ ≤ (1 / 2) * ‖holoFixedPt L b z‖ :=
    mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  linarith

lemma holoFixedPt_differentiableAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {L : ℂ → (X →L[ℂ] X)} {b : ℂ → X} {z : ℂ}
    (hL : ‖L z‖ < 1) (hLd : DifferentiableAt ℂ L z) (hbd : DifferentiableAt ℂ b z) :
    DifferentiableAt ℂ (holoFixedPt L b) z := by
  have hu := holoFixedPt_isUnit hL
  have hinv : DifferentiableAt ℂ (fun w => Ring.inverse ((1 : X →L[ℂ] X) - L w)) z :=
    ((differentiableAt_const _).sub hLd).inverse hu
  exact hinv.clm_apply hbd

/-- Pointwise evaluation `f ↦ f x` on `S →ᵇ ℂ` as a continuous linear map of norm `≤ 1`. -/
noncomputable def bcfEvalCLM {S : Type*} [TopologicalSpace S] (x : S) : (S →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact f.norm_coe_le_norm x)

/-- Pointwise complex conjugation on `S →ᵇ ℂ`. -/
noncomputable def bcfConj {S : Type*} [TopologicalSpace S] (f : S →ᵇ ℂ) : S →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => conj (f x))
    (Complex.conjCLE.continuous.comp f.continuous) ‖f‖ fun x => by
      rw [Complex.norm_conj]; exact f.norm_coe_le_norm x

@[simp] lemma bcfConj_apply {S : Type*} [TopologicalSpace S] (f : S →ᵇ ℂ) (x : S) :
    bcfConj f x = conj (f x) := rfl

lemma holoFixedPt_conj {S : Type*} [TopologicalSpace S]
    {L : ℂ → ((S →ᵇ ℂ) →L[ℂ] (S →ᵇ ℂ))} {b : ℂ → (S →ᵇ ℂ)} {z : ℂ}
    (hL : ‖L (conj z)‖ < 1) (hL0 : ‖L z‖ < 1)
    (hLconj : ∀ v : S →ᵇ ℂ, L (conj z) (bcfConj v) = bcfConj (L z v))
    (hbconj : b (conj z) = bcfConj (b z)) :
    holoFixedPt L b (conj z) = bcfConj (holoFixedPt L b z) := by
  symm
  refine holoFixedPt_unique hL ?_
  have heq := holoFixedPt_eq (b := b) hL0
  ext x
  simp only [bcfConj_apply, FunLike.coe_add, Pi.add_apply, hLconj, hbconj]
  rw [← map_add]
  exact congrArg conj (congrFun (congrArg DFunLike.coe heq) x)

lemma conj_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    conj (∫ t, f t ∂μ) = ∫ t, conj (f t) ∂μ :=
  (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf).symm

lemma conj_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    conj (∫ t in a..b, f t) = ∫ t in a..b, conj (f t) :=
  (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

/-! ### The entire Volterra kernel `volK z r = ∫_0^r e^{-2zs} ds` -/

/-- Entire Volterra kernel `K_z(r) = ∫_0^r e^{-2zs} ds` (equals `(1 - e^{-2zr})/(2z)` for `z ≠ 0`
and `r` at `z = 0`). -/
noncomputable def volK (z : ℂ) (r : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ))

/-- Its `z`-derivative `∂_z K_z(r) = ∫_0^r (-2s) e^{-2zs} ds`. -/
noncomputable def volK' (z : ℂ) (r : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..r, (-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))

lemma volK_zero (z : ℂ) : volK z 0 = 0 := by simp [volK]

lemma volK_at_zero (r : ℝ) : volK 0 r = (r : ℂ) := by
  simp [volK]

lemma continuous_volK (z : ℂ) : Continuous (volK z) := by
  unfold volK
  exact intervalIntegral.continuous_primitive (fun a b =>
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable a b) 0

lemma continuous_volK' (z : ℂ) : Continuous (volK' z) := by
  unfold volK'
  exact intervalIntegral.continuous_primitive (fun a b =>
    (by fun_prop : Continuous fun s : ℝ =>
      (-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable a b) 0

lemma volK_conj (z : ℂ) (r : ℝ) : volK (conj z) r = conj (volK z r) := by
  unfold volK
  have hi : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))) volume 0 r :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable 0 r
  rw [conj_intervalIntegral hi]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_neg, map_ofNat]

lemma volK_eq_div {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    volK z r = (1 - Complex.exp (-2 * z * (r : ℂ))) / (2 * z) := by
  unfold volK
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hd : ∀ s ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun s : ℝ => -Complex.exp (-2 * z * (s : ℂ)) / (2 * z))
        (Complex.exp (-2 * z * (s : ℂ))) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => -2 * z * (s : ℂ)) (-2 * z) s := by
      have := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-2 * z)
      simpa using this
    have h2 := (h1.cexp.neg).div_const (2 * z)
    refine h2.congr_deriv ?_
    field_simp
  have hi : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))) volume 0 r :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

lemma norm_volK_le_of_re_pos {z : ℂ} {a r : ℝ} (ha : 0 < a) (hre : a ≤ z.re) (hr : 0 ≤ r) :
    ‖volK z r‖ ≤ (2 * a)⁻¹ := by
  unfold volK
  calc ‖∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖Complex.exp (-2 * z * (s : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, Real.exp (-(2 * a) * s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ => ‖Complex.exp (-2 * z * (s : ℂ))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(2 * a) * s)).intervalIntegrable _ _
          · rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have hs0 : 0 ≤ s := hs.1
            have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
            rw [this]; nlinarith
    _ = (1 - Real.exp (-(2 * a) * r)) / (2 * a) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => -Real.exp (-(2 * a) * s) / (2 * a))
                (Real.exp (-(2 * a) * s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).const_mul (-(2 * a))).exp.neg).div_const (2 * a)
            refine h.congr_deriv ?_; field_simp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(2 * a) * s)).intervalIntegrable _ _)]
          simp; ring
    _ ≤ (2 * a)⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff_of_pos_right (by positivity)]
          linarith [Real.exp_pos (-(2 * a) * r)]

lemma norm_volK_le_exp {z : ℂ} {r : ℝ} (hz : -(1 / 8 : ℝ) ≤ z.re) (hr : 0 ≤ r) :
    ‖volK z r‖ ≤ 4 * Real.exp (r / 4) := by
  unfold volK
  calc ‖∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖Complex.exp (-2 * z * (s : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, Real.exp ((1 / 4 : ℝ) * s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ => ‖Complex.exp (-2 * z * (s : ℂ))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ => Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _
          · rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have hs0 : 0 ≤ s := hs.1
            have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
            rw [this]; nlinarith
    _ = 4 * (Real.exp (r / 4) - 1) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => 4 * Real.exp ((1 / 4 : ℝ) * s))
                (Real.exp ((1 / 4 : ℝ) * s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).const_mul (1 / 4 : ℝ)).exp).const_mul 4
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ => Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _)]
          simp only [mul_zero, Real.exp_zero]; ring_nf
    _ ≤ 4 * Real.exp (r / 4) := by linarith

lemma norm_volK'_le_of_re_pos {z : ℂ} {r : ℝ} (hre : (1 / 2 : ℝ) ≤ z.re) (hr : 0 ≤ r) :
    ‖volK' z r‖ ≤ 2 := by
  unfold volK'
  calc ‖∫ s in (0 : ℝ)..r, (-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖(-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, 2 * s * Real.exp (-s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ =>
              ‖(-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ => 2 * s * Real.exp (-s)).intervalIntegrable _ _
          · rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hs.1, Complex.norm_exp]
            have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
            rw [this]
            have hexp : Real.exp (-2 * z.re * s) ≤ Real.exp (-s) :=
              Real.exp_le_exp.mpr (by nlinarith [hs.1])
            have hs0 : 0 ≤ 2 * s := by linarith [hs.1]
            gcongr
    _ = 2 * (1 - (r + 1) * Real.exp (-r)) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => -2 * (s + 1) * Real.exp (-s))
                (2 * s * Real.exp (-s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).add_const 1).const_mul (-2)).mul (hasDerivAt_neg' s).exp
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ => 2 * s * Real.exp (-s)).intervalIntegrable _ _)]
          simp; ring
    _ ≤ 2 := by
          have : 0 ≤ (r + 1) * Real.exp (-r) := by positivity
          linarith

lemma norm_volK'_le_exp {z : ℂ} {r : ℝ} (hz : -(1 / 16 : ℝ) ≤ z.re) (hr : 0 ≤ r) :
    ‖volK' z r‖ ≤ 256 * Real.exp (r / 4) := by
  unfold volK'
  calc ‖∫ s in (0 : ℝ)..r, (-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖(-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, 64 * Real.exp ((1 / 4 : ℝ) * s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ =>
              ‖(-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ => 64 * Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _
          · rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hs.1, Complex.norm_exp]
            have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
            rw [this]
            have h1 : s / 8 ≤ Real.exp (s / 8) := by linarith [Real.add_one_le_exp (s / 8)]
            have h2 : Real.exp (-2 * z.re * s) ≤ Real.exp (s / 8) :=
              Real.exp_le_exp.mpr (by nlinarith [hs.1])
            have h3 : Real.exp (s / 8) * Real.exp (s / 8) = Real.exp ((1 / 4 : ℝ) * s) := by
              rw [← Real.exp_add]; congr 1; ring
            have hs0 := hs.1
            calc 2 * s * Real.exp (-2 * z.re * s) ≤ 2 * (8 * Real.exp (s / 8)) * Real.exp (s / 8) := by
                  gcongr; linarith
              _ = 16 * Real.exp ((1 / 4 : ℝ) * s) := by linear_combination 16 * h3
              _ ≤ 64 * Real.exp ((1 / 4 : ℝ) * s) := by linarith [Real.exp_pos ((1 / 4 : ℝ) * s)]
    _ = 256 * (Real.exp (r / 4) - 1) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => 256 * Real.exp ((1 / 4 : ℝ) * s))
                (64 * Real.exp ((1 / 4 : ℝ) * s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).const_mul (1 / 4 : ℝ)).exp).const_mul 256
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ => 64 * Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _)]
          simp only [mul_zero, Real.exp_zero]; ring_nf
    _ ≤ 256 * Real.exp (r / 4) := by linarith

/-- Quadratic Taylor remainder for `Complex.exp`: `‖e^w - 1 - w‖ ≤ ‖w‖² e^{‖w‖}`. -/
lemma norm_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hid : Complex.exp w - 1 - w =
      w ^ 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w) * (1 + ((1 - t : ℝ) : ℂ) * w) -
            (1 + w))
          (w ^ 2 * (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w))) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w))
          (w * Complex.exp ((t : ℂ) * w)) t := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
        simpa [mul_comm] using ht.cexp
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℂ) + ((1 - t : ℝ) : ℂ) * w) (-w) t := by
        have ht : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1) t := by
          have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
          have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub
          exact hcomp.congr_deriv (by simp)
        have hmul : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * w) (-w) t := by
          simpa using ht.mul_const w
        simpa using hmul.const_add (1 : ℂ)
      have h3 := (h1.fun_mul h2).sub_const (1 + w)
      refine h3.congr_deriv ?_; ring
    have hi : IntervalIntegrable
        (fun t : ℝ => w ^ 2 * (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ =>
        w ^ 2 * (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, zero_mul, add_zero, one_mul,
      mul_one, Complex.exp_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
    linear_combination -hftc
  rw [hid, norm_mul, norm_pow]
  have hint : ‖∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w)‖ ≤
      Real.exp ‖w‖ := by
    calc ‖∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w)‖ ≤
          ∫ t in (0 : ℝ)..1, ‖((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, Real.exp ‖w‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
              fun t ht => ?_
            · exact (by fun_prop : Continuous fun t : ℝ =>
                ‖((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w)‖).intervalIntegrable 0 1
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
                Complex.norm_exp]
              have h1 : 1 - t ≤ 1 := by linarith [ht.1]
              have h2 : ((t : ℂ) * w).re ≤ ‖w‖ := by
                calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
                  _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg ht.1]
                  _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
                  _ = ‖w‖ := one_mul _
              calc (1 - t) * Real.exp ((t : ℂ) * w).re ≤ 1 * Real.exp ‖w‖ :=
                    mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le zero_le_one
                _ = Real.exp ‖w‖ := one_mul _
      _ = Real.exp ‖w‖ := by simp
  exact mul_le_mul_of_nonneg_left hint (sq_nonneg _)

/-- Taylor remainder of `volK` for small `z` (`-1/32 ≤ z.re`, `‖h‖ ≤ 1/32`). -/
lemma norm_volK_sub_taylor_exp {z h : ℂ} {r : ℝ} (hz : -(1 / 32 : ℝ) ≤ z.re) (hh : ‖h‖ ≤ 1 / 32)
    (hr : 0 ≤ r) :
    ‖volK (z + h) r - volK z r - h * volK' z r‖ ≤ 4 * 256 ^ 2 * ‖h‖ ^ 2 * Real.exp (r / 4) := by
  have heq : volK (z + h) r - volK z r - h * volK' z r =
      ∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ)) *
        (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ))) := by
    unfold volK volK'
    rw [← intervalIntegral.integral_const_mul]
    have i1 : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * (z + h) * (s : ℂ))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * (z + h) * (s : ℂ))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun s : ℝ => h * ((-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ)))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ =>
        h * ((-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : Complex.exp (-2 * (z + h) * (s : ℂ)) =
        Complex.exp (-2 * z * (s : ℂ)) * Complex.exp (-2 * h * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  calc ‖∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ)) *
          (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖Complex.exp (-2 * z * (s : ℂ)) *
          (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, (256 ^ 2 * ‖h‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ =>
              ‖Complex.exp (-2 * z * (s : ℂ)) *
                (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ =>
              (256 ^ 2 * ‖h‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _
          · rw [norm_mul, Complex.norm_exp]
            have hrem := norm_exp_sub_one_sub_le (-2 * h * (s : ℂ))
            have hwn : ‖-2 * h * (s : ℂ)‖ = 2 * ‖h‖ * s := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hs.1]
            rw [hwn] at hrem
            have hre1 : (-2 * z * (s : ℂ)).re ≤ s / 16 := by
              have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
              rw [this]; nlinarith [hs.1]
            have hre2 : 2 * ‖h‖ * s ≤ s / 16 := by nlinarith [hs.1]
            have hs_exp : s ≤ 16 * Real.exp (s / 16) := by
              have := Real.add_one_le_exp (s / 16); linarith
            have hs2 : s ^ 2 ≤ 256 * Real.exp (s / 8) := by
              calc s ^ 2 ≤ (16 * Real.exp (s / 16)) ^ 2 :=
                    pow_le_pow_left₀ hs.1 hs_exp 2
                _ = 256 * (Real.exp (s / 16) * Real.exp (s / 16)) := by ring
                _ = 256 * Real.exp (s / 8) := by rw [← Real.exp_add]; congr 2; ring
            calc Real.exp (-2 * z * (s : ℂ)).re *
                    ‖Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ))‖ ≤
                  Real.exp (s / 16) * ((2 * ‖h‖ * s) ^ 2 * Real.exp (s / 16)) := by
                    gcongr
                    exact hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) (sq_nonneg _))
              _ = 4 * ‖h‖ ^ 2 * s ^ 2 * Real.exp (s / 8) := by
                    have : Real.exp (s / 16) * Real.exp (s / 16) = Real.exp (s / 8) := by
                      rw [← Real.exp_add]; congr 1; ring
                    linear_combination (4 * ‖h‖ ^ 2 * s ^ 2) * this
              _ ≤ 4 * ‖h‖ ^ 2 * (256 * Real.exp (s / 8)) * Real.exp (s / 8) := by gcongr
              _ = 1024 * ‖h‖ ^ 2 * Real.exp ((1 / 4 : ℝ) * s) := by
                    have : Real.exp (s / 8) * Real.exp (s / 8) = Real.exp ((1 / 4 : ℝ) * s) := by
                      rw [← Real.exp_add]; congr 1; ring
                    linear_combination (1024 * ‖h‖ ^ 2) * this
              _ ≤ (256 ^ 2 * ‖h‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * s) := by
                    gcongr; norm_num
    _ = 4 * 256 ^ 2 * ‖h‖ ^ 2 * (Real.exp (r / 4) - 1) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => 4 * 256 ^ 2 * ‖h‖ ^ 2 * Real.exp ((1 / 4 : ℝ) * s))
                ((256 ^ 2 * ‖h‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).const_mul (1 / 4 : ℝ)).exp).const_mul
              (4 * 256 ^ 2 * ‖h‖ ^ 2)
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ =>
              (256 ^ 2 * ‖h‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * s)).intervalIntegrable _ _)]
          simp only [mul_zero, Real.exp_zero]; ring_nf
    _ ≤ 4 * 256 ^ 2 * ‖h‖ ^ 2 * Real.exp (r / 4) := by
          have : 0 ≤ 4 * 256 ^ 2 * ‖h‖ ^ 2 := by positivity
          nlinarith

/-- Uniform Taylor remainder of `volK` for `Re z ≥ 1/2`, `‖h‖ ≤ 1/8`. -/
lemma norm_volK_sub_taylor_pos {z h : ℂ} {r : ℝ} (hz : (1 / 2 : ℝ) ≤ z.re) (hh : ‖h‖ ≤ 1 / 8)
    (hr : 0 ≤ r) :
    ‖volK (z + h) r - volK z r - h * volK' z r‖ ≤ 512 * ‖h‖ ^ 2 := by
  have heq : volK (z + h) r - volK z r - h * volK' z r =
      ∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ)) *
        (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ))) := by
    unfold volK volK'
    rw [← intervalIntegral.integral_const_mul]
    have i1 : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * (z + h) * (s : ℂ))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * (z + h) * (s : ℂ))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (-2 * z * (s : ℂ))).intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun s : ℝ => h * ((-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ)))) volume 0 r :=
      (by fun_prop : Continuous fun s : ℝ =>
        h * ((-2 * (s : ℂ)) * Complex.exp (-2 * z * (s : ℂ)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : Complex.exp (-2 * (z + h) * (s : ℂ)) =
        Complex.exp (-2 * z * (s : ℂ)) * Complex.exp (-2 * h * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  calc ‖∫ s in (0 : ℝ)..r, Complex.exp (-2 * z * (s : ℂ)) *
          (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖ ≤
        ∫ s in (0 : ℝ)..r, ‖Complex.exp (-2 * z * (s : ℂ)) *
          (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in (0 : ℝ)..r, (128 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s) := by
          refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s : ℝ =>
              ‖Complex.exp (-2 * z * (s : ℂ)) *
                (Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ)))‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ =>
              (128 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s)).intervalIntegrable _ _
          · rw [norm_mul, Complex.norm_exp]
            have hrem := norm_exp_sub_one_sub_le (-2 * h * (s : ℂ))
            have hwn : ‖-2 * h * (s : ℂ)‖ = 2 * ‖h‖ * s := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hs.1]
            rw [hwn] at hrem
            have hre1 : (-2 * z * (s : ℂ)).re ≤ -s := by
              have : (-2 * z * (s : ℂ)).re = -2 * z.re * s := by simp [Complex.mul_re]
              rw [this]; nlinarith [hs.1]
            have hre2 : 2 * ‖h‖ * s ≤ s / 4 := by nlinarith [hs.1]
            have hs_exp : s ≤ 4 * Real.exp (s / 4) := by
              have := Real.add_one_le_exp (s / 4); linarith
            have hs2 : s ^ 2 ≤ 16 * Real.exp (s / 2) := by
              calc s ^ 2 ≤ (4 * Real.exp (s / 4)) ^ 2 := pow_le_pow_left₀ hs.1 hs_exp 2
                _ = 16 * (Real.exp (s / 4) * Real.exp (s / 4)) := by ring
                _ = 16 * Real.exp (s / 2) := by rw [← Real.exp_add]; congr 2; ring
            calc Real.exp (-2 * z * (s : ℂ)).re *
                    ‖Complex.exp (-2 * h * (s : ℂ)) - 1 - (-2 * h * (s : ℂ))‖ ≤
                  Real.exp (-s) * ((2 * ‖h‖ * s) ^ 2 * Real.exp (s / 4)) := by
                    gcongr
                    exact hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) (sq_nonneg _))
              _ = 4 * ‖h‖ ^ 2 * s ^ 2 * Real.exp (-(3 / 4 : ℝ) * s) := by
                    have : Real.exp (-s) * Real.exp (s / 4) = Real.exp (-(3 / 4 : ℝ) * s) := by
                      rw [← Real.exp_add]; congr 1; ring
                    linear_combination (4 * ‖h‖ ^ 2 * s ^ 2) * this
              _ ≤ 4 * ‖h‖ ^ 2 * (16 * Real.exp (s / 2)) * Real.exp (-(3 / 4 : ℝ) * s) := by gcongr
              _ = 64 * ‖h‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * s) := by
                    have : Real.exp (s / 2) * Real.exp (-(3 / 4 : ℝ) * s) =
                        Real.exp (-(1 / 4 : ℝ) * s) := by
                      rw [← Real.exp_add]; congr 1; ring
                    linear_combination (64 * ‖h‖ ^ 2) * this
              _ ≤ (128 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s) := by
                    gcongr; norm_num
    _ = 512 * ‖h‖ ^ 2 * (1 - Real.exp (-(1 / 4 : ℝ) * r)) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) r,
              HasDerivAt (fun s : ℝ => -(512 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s))
                ((128 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s)) s := fun s _ => by
            have h := (((hasDerivAt_id' s).const_mul (-(1 / 4 : ℝ))).exp).const_mul
              (-(512 * ‖h‖ ^ 2))
            refine h.congr_deriv ?_; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun s : ℝ =>
              (128 * ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * s)).intervalIntegrable _ _)]
          simp only [mul_zero, Real.exp_zero]; ring_nf
    _ ≤ 512 * ‖h‖ ^ 2 := by
          have : 0 ≤ 512 * ‖h‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * r) := by positivity
          linarith

/-! ### Explicit junction points `x₀ < 0` and `x₁ = 6`, and the right exponent `γ(ℓ)` -/

/-- Left junction point `x₀ = -log(128 C_q + 2) < 0` so that `128 C_q e^{x₀} < 1`. -/
noncomputable def xLeft : ℝ := -Real.log (128 * CqLeft + 2)

/-- Right junction point `x₁ = 6`. -/
noncomputable def xRight : ℝ := 6

lemma xLeft_neg : xLeft < 0 := by
  unfold xLeft
  have h : (1 : ℝ) < 128 * CqLeft + 2 := by linarith [CqLeft_pos]
  linarith [Real.log_pos h]

lemma xLeft_le_zero : xLeft ≤ 0 := xLeft_neg.le

lemma xLeft_lt_xRight : xLeft < xRight := lt_trans xLeft_neg (by norm_num [xRight])

lemma CqLeft_mul_exp_xLeft_lt : 128 * CqLeft * Real.exp xLeft < 1 := by
  unfold xLeft
  rw [Real.exp_neg, Real.exp_log (by linarith [CqLeft_pos])]
  rw [mul_inv_lt_iff₀ (by linarith [CqLeft_pos])]
  linarith [CqLeft_pos]

lemma exp_neg_xRight_div_sqrt_two_lt : √2 * Real.exp (-(xRight / √2)) < 1 / 4 := by
  unfold xRight
  have h1 : (4 : ℝ) ≤ 6 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (4 * √2) ^ 2 ≤ 6 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : Real.exp (-(6 / √2)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (16 : ℝ) < Real.exp 4 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; norm_num; exact h3
  have hs2 : √2 < 2 := by
    have : (√2) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hep := Real.exp_pos (-(6 / √2))
  nlinarith

/-- The right-hand decay rate `γ(ℓ) = √(1/2 + ℓ²)` (even and holomorphic on `ball 0 (1/2)`). -/
noncomputable def gammaL (ℓ : ℂ) : ℂ := slitSqrt ((1 / 2 : ℂ) + ℓ ^ 2)

lemma gammaL_even (ℓ : ℂ) : gammaL (-ℓ) = gammaL ℓ := by
  unfold gammaL; rw [neg_sq]

lemma half_add_sq_mem_slitPlane {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) :
    ((1 / 2 : ℂ) + ℓ ^ 2) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |(ℓ ^ 2).re| ≤ ‖ℓ‖ ^ 2 := by
    calc |(ℓ ^ 2).re| ≤ ‖ℓ ^ 2‖ := Complex.abs_re_le_norm _
      _ = ‖ℓ‖ ^ 2 := norm_pow _ _
  have h2 : ‖ℓ‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg ℓ]
  have h3 := (abs_le.mp h1).1
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
  linarith

lemma gammaL_sq {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) : gammaL ℓ ^ 2 = (1 / 2 : ℂ) + ℓ ^ 2 :=
  slitSqrt_sq (half_add_sq_mem_slitPlane hℓ)

lemma gammaL_zero : gammaL 0 = ((1 / √2 : ℝ) : ℂ) := by
  unfold gammaL
  rw [zero_pow two_ne_zero, add_zero]
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, slitSqrt_ofReal (by norm_num)]
  congr 1
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

lemma gammaL_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) : gammaL (conj ℓ) = conj (gammaL ℓ) := by
  unfold gammaL
  have h1 : (1 / 2 : ℂ) + conj ℓ ^ 2 = conj ((1 / 2 : ℂ) + ℓ ^ 2) := by
    rw [map_add, map_pow, map_div₀, map_one, map_ofNat]
  rw [h1, slitSqrt_conj (half_add_sq_mem_slitPlane hℓ)]

lemma gammaL_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) : DifferentiableAt ℂ gammaL ℓ := by
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) + z ^ 2) ℓ :=
    (differentiableAt_id.pow 2).const_add (1 / 2 : ℂ)
  have hd2 : DifferentiableAt ℂ slitSqrt ((1 / 2 : ℂ) + ℓ ^ 2) :=
    (hasDerivAt_slitSqrt (half_add_sq_mem_slitPlane hℓ)).differentiableAt
  exact DifferentiableAt.comp ℓ hd2 hd1

lemma gammaL_re_ge {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : (3 / 5 : ℝ) ≤ (gammaL ℓ).re := by
  have hlt : ‖ℓ‖ < 1 / 2 := by linarith
  have hpos : 0 < (gammaL ℓ).re := slitSqrt_re_pos (half_add_sq_mem_slitPlane hlt)
  have hsq := congrArg Complex.re (gammaL_sq hlt)
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re] at hsq
  have hℓre : |(ℓ * ℓ).re| ≤ 1 / 64 := by
    calc |(ℓ * ℓ).re| ≤ ‖ℓ * ℓ‖ := Complex.abs_re_le_norm _
      _ = ‖ℓ‖ * ‖ℓ‖ := norm_mul _ _
      _ ≤ (1 / 8) * (1 / 8) := by nlinarith [norm_nonneg ℓ]
      _ = 1 / 64 := by norm_num
  have hge : 31 / 64 ≤ (gammaL ℓ).re * (gammaL ℓ).re := by
    have hlow := (abs_le.mp hℓre).1
    simp only [Complex.mul_re] at hlow
    nlinarith [sq_nonneg (gammaL ℓ).im]
  nlinarith

lemma gammaL_norm_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : ‖gammaL ℓ‖ ≤ 1 := by
  have hlt : ‖ℓ‖ < 1 / 2 := by linarith
  have hsq : ‖gammaL ℓ‖ ^ 2 = ‖(1 / 2 : ℂ) + ℓ ^ 2‖ := by
    rw [← norm_pow, gammaL_sq hlt]
  have hbd : ‖(1 / 2 : ℂ) + ℓ ^ 2‖ ≤ 1 := by
    calc ‖(1 / 2 : ℂ) + ℓ ^ 2‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
      _ = 1 / 2 + ‖ℓ‖ ^ 2 := by rw [norm_pow]; norm_num
      _ ≤ 1 := by nlinarith [norm_nonneg ℓ]
  nlinarith [norm_nonneg (gammaL ℓ)]

/-! ### Helper extensions of `BoundedContinuousFunction` on half-lines and intervals -/

/-- Extend `h : Iic a →ᵇ ℂ` continuously to `ℝ` by clamping at `a`. -/
noncomputable def extIic {a : ℝ} (h : Iic a →ᵇ ℂ) (t : ℝ) : ℂ :=
  h ⟨min t a, min_le_right t a⟩

lemma extIic_eq {a : ℝ} (h : Iic a →ᵇ ℂ) {t : ℝ} (ht : t ≤ a) :
    extIic h t = h ⟨t, ht⟩ := by
  unfold extIic; congr 1; exact Subtype.ext (min_eq_left ht)

lemma continuous_extIic {a : ℝ} (h : Iic a →ᵇ ℂ) : Continuous (extIic h) :=
  h.continuous.comp ((continuous_id.min continuous_const).subtype_mk fun t => min_le_right t a)

lemma norm_extIic_le {a : ℝ} (h : Iic a →ᵇ ℂ) (t : ℝ) : ‖extIic h t‖ ≤ ‖h‖ :=
  h.norm_coe_le_norm _

lemma extIic_conj {a : ℝ} (h : Iic a →ᵇ ℂ) (t : ℝ) :
    extIic (bcfConj h) t = conj (extIic h t) := rfl

/-- Extend `f : Ici a →ᵇ ℂ` continuously to `ℝ` by clamping at `a`. -/
noncomputable def extIci {a : ℝ} (f : Ici a →ᵇ ℂ) (t : ℝ) : ℂ :=
  f ⟨max t a, le_max_right t a⟩

lemma extIci_eq {a : ℝ} (f : Ici a →ᵇ ℂ) {t : ℝ} (ht : a ≤ t) :
    extIci f t = f ⟨t, ht⟩ := by
  unfold extIci; congr 1; exact Subtype.ext (max_eq_left ht)

lemma continuous_extIci {a : ℝ} (f : Ici a →ᵇ ℂ) : Continuous (extIci f) :=
  f.continuous.comp ((continuous_id.max continuous_const).subtype_mk fun t => le_max_right t a)

lemma norm_extIci_le {a : ℝ} (f : Ici a →ᵇ ℂ) (t : ℝ) : ‖extIci f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

lemma extIci_conj {a : ℝ} (f : Ici a →ᵇ ℂ) (t : ℝ) :
    extIci (bcfConj f) t = conj (extIci f t) := rfl

/-- Extend `z : Icc a b →ᵇ ℂ` continuously to `ℝ` by clamping to `[a, b]`. -/
noncomputable def extIcc {a b : ℝ} (hab : a ≤ b) (z : Icc a b →ᵇ ℂ) (t : ℝ) : ℂ :=
  z ⟨max a (min t b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩⟩

lemma extIcc_eq {a b : ℝ} (hab : a ≤ b) (z : Icc a b →ᵇ ℂ) {t : ℝ} (ht : t ∈ Icc a b) :
    extIcc hab z t = z ⟨t, ht⟩ := by
  unfold extIcc; congr 1; apply Subtype.ext
  change max a (min t b) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

lemma continuous_extIcc {a b : ℝ} (hab : a ≤ b) (z : Icc a b →ᵇ ℂ) : Continuous (extIcc hab z) :=
  z.continuous.comp
    ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun _ =>
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩)

lemma norm_extIcc_le {a b : ℝ} (hab : a ≤ b) (z : Icc a b →ᵇ ℂ) (t : ℝ) :
    ‖extIcc hab z t‖ ≤ ‖z‖ :=
  z.norm_coe_le_norm _

lemma extIcc_conj {a b : ℝ} (hab : a ≤ b) (z : Icc a b →ᵇ ℂ) (t : ℝ) :
    extIcc hab (bcfConj z) t = conj (extIcc hab z t) := rfl

/-! ### Reusable integral helpers on `Iic` and `Icc` -/

lemma integral_exp_three_quarters_Iic (x : ℝ) :
    ∫ t in Iic x, Real.exp ((3 / 4 : ℝ) * t) = (4 / 3) * Real.exp ((3 / 4 : ℝ) * x) := by
  have hd : ∀ t ∈ Iic x, HasDerivAt (fun t : ℝ => (4 / 3) * Real.exp ((3 / 4 : ℝ) * t))
      (Real.exp ((3 / 4 : ℝ) * t)) t := fun t _ => by
    have h := (((hasDerivAt_id' t).const_mul (3 / 4 : ℝ)).exp).const_mul (4 / 3)
    refine h.congr_deriv ?_; ring
  have hbot : Tendsto (fun t : ℝ => (4 / 3) * Real.exp ((3 / 4 : ℝ) * t)) atBot (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3 / 4))).const_mul (4 / 3)
    simpa using h
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hd
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) x) hbot]
  ring

/-- Continuity of `x ↦ ∫ t in Iic x, K(x - t) q(t) h(t)` on `Iic xLeft` for any continuous kernel
`K : ℝ → ℂ` with `‖K r‖ ≤ M e^{r/4}` (`r ≥ 0`). -/
lemma continuous_leftKernel_integral {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) (h : Iic xLeft →ᵇ ℂ) :
    Continuous fun x : Iic xLeft => ∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t := by
  let F : Iic xLeft → ℝ → ℂ := fun x t =>
    (Iic (x : ℝ)).indicator (fun t => K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) t
  have heq : (fun x : Iic xLeft => ∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) =
      fun x => ∫ t, F x t := by
    funext x; rw [MeasureTheory.integral_indicator measurableSet_Iic]
  rw [heq]
  let bound : ℝ → ℝ :=
    (Iic xLeft).indicator (fun t => (M * CqLeft * ‖h‖ * Real.exp (xLeft / 4)) * Real.exp ((3 / 4 : ℝ) * t))
  have hbound : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) xLeft).const_mul _
  refine continuous_iff_continuousAt.mpr fun x₀ =>
    MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun x => ?_
    have hc : Continuous fun t : ℝ => K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t :=
      ((hKc.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_ofReal.comp continuous_innerQ)).mul (continuous_extIic h)
    exact (hc.aestronglyMeasurable).indicator measurableSet_Iic
  · refine Eventually.of_forall fun x => Eventually.of_forall fun t => ?_
    simp only [F, bound]
    have hxL : (x : ℝ) ≤ xLeft := x.2
    have hCq := CqLeft_pos
    by_cases ht : t ≤ (x : ℝ)
    · have htxL : t ≤ xLeft := le_trans ht hxL
      have hqt := innerQ_pos' t
      rw [indicator_of_mem ht, indicator_of_mem htxL, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hqt]
      have h1 := hKb ((x : ℝ) - t) (sub_nonneg.mpr ht)
      have h2 := innerQ_le_exp_neg (le_trans htxL xLeft_le_zero)
      have h3 := norm_extIic_le h t
      have h4 : Real.exp (((x : ℝ) - t) / 4) * Real.exp t ≤
          Real.exp (xLeft / 4) * Real.exp ((3 / 4 : ℝ) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc ‖K ((x : ℝ) - t)‖ * innerQ t * ‖extIic h t‖ ≤
            (M * Real.exp (((x : ℝ) - t) / 4)) * (CqLeft * Real.exp t) * ‖h‖ := by gcongr
        _ = (M * CqLeft * ‖h‖) * (Real.exp (((x : ℝ) - t) / 4) * Real.exp t) := by ring
        _ ≤ (M * CqLeft * ‖h‖) * (Real.exp (xLeft / 4) * Real.exp ((3 / 4 : ℝ) * t)) := by
              gcongr
        _ = (M * CqLeft * ‖h‖ * Real.exp (xLeft / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by ring
    · rw [indicator_of_notMem ht, norm_zero]
      by_cases htxL : t ≤ xLeft
      · rw [indicator_of_mem htxL]; positivity
      · rw [indicator_of_notMem htxL]
  · have hae : ∀ᵐ t ∂volume, t ≠ (x₀ : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    have hcont_t : ContinuousAt (fun x : Iic xLeft => K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) x₀ :=
      (((hKc.comp (continuous_subtype_val.sub continuous_const)).mul continuous_const).mul
        continuous_const).continuousAt
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : ∀ᶠ x in 𝓝 x₀, F x t = K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t := by
        have hopen : {x : Iic xLeft | t < (x : ℝ)} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hlt
        filter_upwards [hopen] with x hx
        exact indicator_of_mem (le_of_lt hx) _
      have h0 : F x₀ t = K ((x₀ : ℝ) - t) * (innerQ t : ℂ) * extIic h t :=
        indicator_of_mem (le_of_lt hlt) _
      exact hcont_t.congr_of_eventuallyEq (by filter_upwards [hev] with x hx; exact hx)
    · have hev : ∀ᶠ x in 𝓝 x₀, F x t = 0 := by
        have hopen : {x : Iic xLeft | (x : ℝ) < t} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hgt
        filter_upwards [hopen] with x hx
        exact indicator_of_notMem (not_le.mpr hx) _
      exact continuousAt_const.congr_of_eventuallyEq (by filter_upwards [hev] with x hx; exact hx)

lemma leftKernel_integrableOn {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) (h : Iic xLeft →ᵇ ℂ)
    {x : ℝ} (hx : x ≤ xLeft) :
    IntegrableOn (fun t : ℝ => K (x - t) * (innerQ t : ℂ) * extIic h t) (Iic x) volume := by
  have hcont : Continuous fun t : ℝ => K (x - t) * (innerQ t : ℂ) * extIic h t :=
    ((hKc.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp continuous_innerQ)).mul (continuous_extIic h)
  have hdom : IntegrableOn (fun t : ℝ => (M * CqLeft * ‖h‖ * Real.exp (x / 4)) *
      Real.exp ((3 / 4 : ℝ) * t)) (Iic x) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) x).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Eventually.of_forall fun t ht => ?_
  have ht0 : t ≤ 0 := le_trans (le_trans ht hx) xLeft_le_zero
  have hqt := innerQ_pos' t
  have hCq := CqLeft_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqt]
  have h1 := hKb (x - t) (sub_nonneg.mpr ht)
  have h2 := innerQ_le_exp_neg ht0
  have h3 := norm_extIic_le h t
  calc ‖K (x - t)‖ * innerQ t * ‖extIic h t‖ ≤
        (M * Real.exp ((x - t) / 4)) * (CqLeft * Real.exp t) * ‖h‖ := by gcongr
    _ = (M * CqLeft * ‖h‖ * Real.exp (x / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by
          have he : Real.exp ((x - t) / 4) * Real.exp t =
              Real.exp (x / 4) * Real.exp ((3 / 4 : ℝ) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination (M * CqLeft * ‖h‖) * he

lemma leftKernel_integral_norm_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) (h : Iic xLeft →ᵇ ℂ)
    {x : ℝ} (hx : x ≤ xLeft) :
    ‖∫ t in Iic x, K (x - t) * (innerQ t : ℂ) * extIic h t‖ ≤
      (4 / 3) * M * CqLeft * Real.exp x * ‖h‖ := by
  have hdom : IntegrableOn (fun t : ℝ => (M * CqLeft * ‖h‖ * Real.exp (x / 4)) *
      Real.exp ((3 / 4 : ℝ) * t)) (Iic x) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) x).const_mul _
  calc ‖∫ t in Iic x, K (x - t) * (innerQ t : ℂ) * extIic h t‖ ≤
        ∫ t in Iic x, ‖K (x - t) * (innerQ t : ℂ) * extIic h t‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Iic x, (M * CqLeft * ‖h‖ * Real.exp (x / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by
          refine setIntegral_mono_on (leftKernel_integrableOn hKc hM hKb h hx).norm hdom
            measurableSet_Iic fun t ht => ?_
          have ht0 : t ≤ 0 := le_trans (le_trans ht hx) xLeft_le_zero
          have hqt := innerQ_pos' t
          have hCq := CqLeft_pos
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqt]
          have h1 := hKb (x - t) (sub_nonneg.mpr ht)
          have h2 := innerQ_le_exp_neg ht0
          have h3 := norm_extIic_le h t
          calc ‖K (x - t)‖ * innerQ t * ‖extIic h t‖ ≤
                (M * Real.exp ((x - t) / 4)) * (CqLeft * Real.exp t) * ‖h‖ := by gcongr
            _ = (M * CqLeft * ‖h‖ * Real.exp (x / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by
                  have he : Real.exp ((x - t) / 4) * Real.exp t =
                      Real.exp (x / 4) * Real.exp ((3 / 4 : ℝ) * t) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  linear_combination (M * CqLeft * ‖h‖) * he
    _ = (M * CqLeft * ‖h‖ * Real.exp (x / 4)) * ((4 / 3) * Real.exp ((3 / 4 : ℝ) * x)) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_three_quarters_Iic]
    _ = (4 / 3) * M * CqLeft * Real.exp x * ‖h‖ := by
          have he : Real.exp (x / 4) * Real.exp ((3 / 4 : ℝ) * x) = Real.exp x := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination ((4 / 3) * M * CqLeft * ‖h‖) * he

/-- Constructor for bounded linear Volterra operators on `Iic xLeft →ᵇ ℂ`. -/
noncomputable def mkLeftVolCLM (K : ℝ → ℂ) (hKc : Continuous K) (M : ℝ) (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) :
    (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Iic xLeft => ∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t)
          (continuous_leftKernel_integral hKc hM hKb h)
          ((4 / 3) * M * CqLeft * Real.exp xLeft * ‖h‖)
          (fun x => (leftKernel_integral_norm_le hKc hM hKb h x.2).trans (by
            have hC := CqLeft_pos; gcongr; exact x.2))
      map_add' := fun h₁ h₂ => by
        ext x
        change (∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic (h₁ + h₂) t) =
          (∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h₁ t) +
          (∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h₂ t)
        rw [← integral_add (leftKernel_integrableOn hKc hM hKb h₁ x.2)
          (leftKernel_integrableOn hKc hM hKb h₂ x.2)]
        refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
        show K ((x : ℝ) - t) * (innerQ t : ℂ) * (extIic h₁ t + extIic h₂ t) = _
        ring
      map_smul' := fun c h => by
        ext x
        change (∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic (c • h) t) =
          c * (∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t)
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
        show K ((x : ℝ) - t) * (innerQ t : ℂ) * (c * extIic h t) = _
        ring }
    ((4 / 3) * M * CqLeft * Real.exp xLeft)
    (fun h => by
      have hC := CqLeft_pos
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      exact (leftKernel_integral_norm_le hKc hM hKb h x.2).trans (by gcongr; exact x.2))

lemma mkLeftVolCLM_apply {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) (h : Iic xLeft →ᵇ ℂ) (x : Iic xLeft) :
    mkLeftVolCLM K hKc M hM hKb h x =
      ∫ t in Iic (x : ℝ), K ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t := rfl

lemma norm_mkLeftVolCLM_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r ≥ 0, ‖K r‖ ≤ M * Real.exp (r / 4)) :
    ‖mkLeftVolCLM K hKc M hM hKb‖ ≤ (4 / 3) * M * CqLeft * Real.exp xLeft := by
  have hC := CqLeft_pos
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### Piece 1: Left Volterra solution `u_-^ℓ(x) = e^{ℓx} h_ℓ(x)` on `(-∞, xLeft]` -/

section LeftVolterra

/-- The left Volterra operator `(L_-(ℓ) h)(x) = ∫_{-∞}^x volK ℓ (x - t) q(t) h(t) dt` on
`Iic xLeft →ᵇ ℂ` (for `-1/8 ≤ Re ℓ`, and `0` otherwise). -/
noncomputable def leftVolOp (ℓ : ℂ) : (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
  open Classical in
  if h : -(1 / 8 : ℝ) ≤ ℓ.re then
    mkLeftVolCLM (volK ℓ) (continuous_volK ℓ) 4 (by norm_num) fun _ hr => norm_volK_le_exp h hr
  else 0

lemma leftVolOp_apply {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (h : Iic xLeft →ᵇ ℂ) (x : Iic xLeft) :
    leftVolOp ℓ h x = ∫ t in Iic (x : ℝ), volK ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t := by
  unfold leftVolOp
  split_ifs with h'
  · rfl
  · exact (h' hℓ).elim

lemma norm_leftVolOp_le {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) :
    ‖leftVolOp ℓ‖ ≤ 1 / 2 := by
  unfold leftVolOp
  split_ifs with h'
  · have h1 := norm_mkLeftVolCLM_le (continuous_volK ℓ) (by norm_num) (fun _ hr => norm_volK_le_exp h' hr)
    have h2 := CqLeft_mul_exp_xLeft_lt
    linarith
  · exact (h' hℓ).elim

lemma leftVolOp_conj {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (h : Iic xLeft →ᵇ ℂ) :
    leftVolOp (conj ℓ) (bcfConj h) = bcfConj (leftVolOp ℓ h) := by
  have hℓc : -(1 / 8 : ℝ) ≤ (conj ℓ).re := by simpa using hℓ
  ext x
  rw [leftVolOp_apply hℓc, bcfConj_apply, leftVolOp_apply hℓ]
  have hint := leftKernel_integrableOn (continuous_volK ℓ) (by norm_num)
    (fun _ hr => norm_volK_le_exp hℓ hr) h x.2
  rw [conj_integral hint]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [volK_conj, extIic_conj, map_mul, map_mul, Complex.conj_ofReal]

lemma leftVolOp_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) :
    DifferentiableAt ℂ leftVolOp ℓ := by
  have hre : -(1 / 32 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hre16 : -(1 / 16 : ℝ) ≤ ℓ.re := by linarith
  have hre8 : -(1 / 8 : ℝ) ≤ ℓ.re := by linarith
  let L' : (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
    mkLeftVolCLM (volK' ℓ) (continuous_volK' ℓ) 256 (by norm_num) fun _ hr =>
      norm_volK'_le_exp hre16 hr
  refine (hasDerivAt_of_quadratic_remainder (f := leftVolOp) (f' := L') (r := 1 / 32)
    (C := (4 / 3) * (4 * 256 ^ 2) * CqLeft * Real.exp xLeft) (by norm_num)
    (by have := CqLeft_pos; positivity) fun d hd => ?_).differentiableAt
  have hℓd8 : -(1 / 8 : ℝ) ≤ (ℓ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := CqLeft_pos; positivity) fun h => ?_
  refine (BoundedContinuousFunction.norm_le (by have := CqLeft_pos; positivity)).mpr fun x => ?_
  change ‖leftVolOp (ℓ + d) h x - leftVolOp ℓ h x - d * L' h x‖ ≤ _
  rw [leftVolOp_apply hℓd8, leftVolOp_apply hre8]
  change ‖(∫ t in Iic (x : ℝ), volK (ℓ + d) ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) -
      (∫ t in Iic (x : ℝ), volK ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) -
      d * ∫ t in Iic (x : ℝ), volK' ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t‖ ≤ _
  have i1 := leftKernel_integrableOn (continuous_volK (ℓ + d)) (by norm_num)
    (fun _ hr => norm_volK_le_exp hℓd8 hr) h x.2
  have i2 := leftKernel_integrableOn (continuous_volK ℓ) (by norm_num)
    (fun _ hr => norm_volK_le_exp hre8 hr) h x.2
  have i3 := (leftKernel_integrableOn (continuous_volK' ℓ) (by norm_num)
    (fun _ hr => norm_volK'_le_exp hre16 hr) h x.2).const_mul d
  have i12 : IntegrableOn (fun t : ℝ =>
      volK (ℓ + d) ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t -
        volK ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t) (Iic (x : ℝ)) volume := i1.sub i2
  rw [← MeasureTheory.integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
  let Krem : ℝ → ℂ := fun r => volK (ℓ + d) r - volK ℓ r - d * volK' ℓ r
  have hKrem_c : Continuous Krem :=
    ((continuous_volK (ℓ + d)).sub (continuous_volK ℓ)).sub (continuous_const.mul (continuous_volK' ℓ))
  have hKrem_b : ∀ r ≥ 0, ‖Krem r‖ ≤ (4 * 256 ^ 2 * ‖d‖ ^ 2) * Real.exp (r / 4) := fun r hr =>
    norm_volK_sub_taylor_exp hre hd.le hr
  have hcongr : (∫ t in Iic (x : ℝ),
        (volK (ℓ + d) ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t -
          volK ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t -
          d * (volK' ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t))) =
      ∫ t in Iic (x : ℝ), Krem ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp only [Krem]; ring
  rw [hcongr]
  have hbd := leftKernel_integral_norm_le hKrem_c (by positivity) hKrem_b h x.2
  have hC := CqLeft_pos
  calc ‖∫ t in Iic (x : ℝ), Krem ((x : ℝ) - t) * (innerQ t : ℂ) * extIic h t‖ ≤
        (4 / 3) * (4 * 256 ^ 2 * ‖d‖ ^ 2) * CqLeft * Real.exp (x : ℝ) * ‖h‖ := hbd
    _ ≤ (4 / 3) * (4 * 256 ^ 2 * ‖d‖ ^ 2) * CqLeft * Real.exp xLeft * ‖h‖ := by
          gcongr; exact x.2
    _ = (4 / 3) * (4 * 256 ^ 2) * CqLeft * Real.exp xLeft * ‖d‖ ^ 2 * ‖h‖ := by ring

/-- The left Volterra solution `h_ℓ ∈ Iic xLeft →ᵇ ℂ` solving `h_ℓ = 1 + L_-(ℓ) h_ℓ`. -/
noncomputable def leftH (ℓ : ℂ) : Iic xLeft →ᵇ ℂ :=
  holoFixedPt leftVolOp (fun _ => BoundedContinuousFunction.const _ 1) ℓ

lemma leftH_eq {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (x : Iic xLeft) :
    leftH ℓ x = 1 + ∫ t in Iic (x : ℝ), volK ℓ ((x : ℝ) - t) * (innerQ t : ℂ) * extIic (leftH ℓ) t := by
  have hlt : ‖leftVolOp ℓ‖ < 1 := lt_of_le_of_lt (norm_leftVolOp_le hℓ) (by norm_num)
  have heq := holoFixedPt_eq (b := fun _ => BoundedContinuousFunction.const _ (1 : ℂ)) hlt
  have hx := congrFun (congrArg DFunLike.coe heq) x
  simpa [leftH, leftVolOp_apply hℓ] using hx

lemma leftH_norm_le {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) : ‖leftH ℓ‖ ≤ 2 := by
  unfold leftH
  have h := holoFixedPt_norm_le (b := fun _ => BoundedContinuousFunction.const (Iic xLeft) (1 : ℂ))
    (norm_leftVolOp_le hℓ)
  have hb : ‖BoundedContinuousFunction.const (Iic xLeft) (1 : ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ => by simp
  linarith

lemma leftH_sub_one_le {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) {x : ℝ} (hx : x ≤ xLeft) :
    ‖extIic (leftH ℓ) x - 1‖ ≤ 12 * CqLeft * Real.exp x := by
  rw [extIic_eq _ hx, leftH_eq hℓ ⟨x, hx⟩, add_sub_cancel_left]
  dsimp only
  have hbd := leftKernel_integral_norm_le (continuous_volK ℓ) (by norm_num)
    (fun _ hr => norm_volK_le_exp hℓ hr) (leftH ℓ) hx
  have hn := leftH_norm_le hℓ
  have hC := CqLeft_pos
  have he := Real.exp_pos x
  have hprod : 0 < CqLeft * Real.exp x := mul_pos hC he
  nlinarith

lemma leftH_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) : DifferentiableAt ℂ leftH ℓ := by
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  exact holoFixedPt_differentiableAt (lt_of_le_of_lt (norm_leftVolOp_le hre) (by norm_num))
    (leftVolOp_differentiableAt hℓ) (differentiableAt_const _)

lemma leftH_conj {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) :
    leftH (conj ℓ) = bcfConj (leftH ℓ) := by
  have hℓc : -(1 / 8 : ℝ) ≤ (conj ℓ).re := by simpa using hℓ
  refine holoFixedPt_conj (lt_of_le_of_lt (norm_leftVolOp_le hℓc) (by norm_num))
    (lt_of_le_of_lt (norm_leftVolOp_le hℓ) (by norm_num))
    (fun v => leftVolOp_conj hℓ v) ?_
  ext x; simp

/-- The auxiliary derivative function `J_-(ℓ, h)(u) = e^{-2ℓu} ∫_{-∞}^u e^{2ℓt} q(t) h(t) dt`. -/
noncomputable def leftVolJ (ℓ : ℂ) (h : Iic xLeft →ᵇ ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-2 * ℓ * (u : ℂ)) *
    ∫ t in Iic u, Complex.exp (2 * ℓ * (t : ℂ)) * (innerQ t : ℂ) * extIic h t

private lemma leftVolF_integrableOn {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re)
    (h : Iic xLeft →ᵇ ℂ) {u : ℝ} (hu : u ≤ xLeft) :
    IntegrableOn (fun t : ℝ => Complex.exp (2 * ℓ * (t : ℂ)) * (innerQ t : ℂ) * extIic h t)
      (Iic u) volume := by
  have hcont : Continuous fun t : ℝ =>
      Complex.exp (2 * ℓ * (t : ℂ)) * (innerQ t : ℂ) * extIic h t := by
    have := continuous_extIic h; have := continuous_innerQ; fun_prop
  have hdom : IntegrableOn (fun t : ℝ => (CqLeft * ‖h‖) * Real.exp ((3 / 4 : ℝ) * t)) (Iic u) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) u).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Eventually.of_forall fun t ht => ?_
  have ht0 : t ≤ 0 := le_trans (le_trans ht hu) xLeft_le_zero
  have hqt := innerQ_pos' t
  have hCq := CqLeft_pos
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hqt]
  have hre : (2 * ℓ * (t : ℂ)).re ≤ -(1 / 4 : ℝ) * t := by
    have : (2 * ℓ * (t : ℂ)).re = 2 * ℓ.re * t := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have h1 := innerQ_le_exp_neg ht0
  have h2 := norm_extIic_le h t
  calc Real.exp (2 * ℓ * (t : ℂ)).re * innerQ t * ‖extIic h t‖ ≤
        Real.exp (-(1 / 4 : ℝ) * t) * (CqLeft * Real.exp t) * ‖h‖ := by gcongr
    _ = (CqLeft * ‖h‖) * Real.exp ((3 / 4 : ℝ) * t) := by
          have he : Real.exp (-(1 / 4 : ℝ) * t) * Real.exp t = Real.exp ((3 / 4 : ℝ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (CqLeft * ‖h‖) * he

lemma leftVolJ_eq_exp_sub {ℓ : ℂ} (h : Iic xLeft →ᵇ ℂ) (u : ℝ) :
    leftVolJ ℓ h u =
      ∫ t in Iic u, Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t := by
  unfold leftVolJ
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 3; push_cast; ring

lemma norm_leftVolJ_le {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re)
    (h : Iic xLeft →ᵇ ℂ) {u : ℝ} (hu : u ≤ xLeft) :
    ‖leftVolJ ℓ h u‖ ≤ (4 / 3) * CqLeft * Real.exp u * ‖h‖ := by
  rw [leftVolJ_eq_exp_sub]
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * ℓ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * ℓ * (r : ℂ))‖ ≤ 1 * Real.exp (r / 4) := fun r hr => by
    rw [one_mul, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  simpa using leftKernel_integral_norm_le hKc zero_le_one hKb h hu

lemma leftVolJ_conj {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (h : Iic xLeft →ᵇ ℂ) {u : ℝ}
    (hu : u ≤ xLeft) :
    leftVolJ (conj ℓ) (bcfConj h) u = conj (leftVolJ ℓ h u) := by
  rw [leftVolJ_eq_exp_sub, leftVolJ_eq_exp_sub]
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * ℓ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * ℓ * (r : ℂ))‖ ≤ 1 * Real.exp (r / 4) := fun r hr => by
    rw [one_mul, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hint := leftKernel_integrableOn hKc zero_le_one hKb h hu
  rw [conj_integral hint]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [extIic_conj, map_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2; simp [map_mul, map_neg, map_ofNat]

lemma hasDerivWithinAt_leftVolJ {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re)
    (h : Iic xLeft →ᵇ ℂ) {x : ℝ} (hx : x ≤ xLeft) :
    HasDerivWithinAt (leftVolJ ℓ h)
      (-2 * ℓ * leftVolJ ℓ h x + (innerQ x : ℂ) * extIic h x) (Iic xLeft) x := by
  let F : ℝ → ℂ := fun t => Complex.exp (2 * ℓ * (t : ℂ)) * (innerQ t : ℂ) * extIic h t
  have hFc : Continuous F := by
    have := continuous_extIic h; have := continuous_innerQ; fun_prop
  have hI_eq : ∀ u ≤ xLeft, (∫ t in Iic u, F t) = (∫ t in Iic xLeft, F t) - ∫ t in u..xLeft, F t := by
    intro u hu
    have hsub := intervalIntegral.integral_Iic_sub_Iic
      (leftVolF_integrableOn hℓ h hu) (leftVolF_integrableOn hℓ h le_rfl)
    linear_combination -hsub
  have hId : HasDerivWithinAt (fun u => ∫ t in Iic u, F t) (F x) (Iic xLeft) x := by
    have hprim : HasDerivAt (fun u => (∫ t in Iic xLeft, F t) - ∫ t in u..xLeft, F t) (F x) x := by
      have h1 : HasDerivAt (fun u => ∫ t in u..xLeft, F t) (-F x) x :=
        intervalIntegral.integral_hasDerivAt_left (hFc.intervalIntegrable x xLeft)
          (hFc.stronglyMeasurableAtFilter volume (𝓝 x)) hFc.continuousAt
      simpa using (hasDerivAt_const x (∫ t in Iic xLeft, F t)).fun_sub h1
    exact hprim.hasDerivWithinAt.congr (fun u hu => hI_eq u hu) (hI_eq x hx)
  have he : HasDerivAt (fun u : ℝ => Complex.exp (-2 * ℓ * (u : ℂ)))
      ((-2 * ℓ) * Complex.exp (-2 * ℓ * (x : ℂ))) x := by
    have ht : HasDerivAt (fun u : ℝ => -2 * ℓ * (u : ℂ)) (-2 * ℓ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * ℓ)
    simpa [mul_comm] using ht.cexp
  refine (he.hasDerivWithinAt.mul hId).congr_deriv ?_
  have hcancel : Complex.exp (-2 * ℓ * (x : ℂ)) * Complex.exp (2 * ℓ * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold leftVolJ F
  linear_combination ((innerQ x : ℂ) * extIic h x) * hcancel

lemma leftVolJ_integrableOn {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re)
    (h : Iic xLeft →ᵇ ℂ) {x : ℝ} (hx : x ≤ xLeft) :
    IntegrableOn (leftVolJ ℓ h) (Iic x) volume := by
  have hcont : ContinuousOn (leftVolJ ℓ h) (Iic xLeft) := fun u hu =>
    (hasDerivWithinAt_leftVolJ hℓ h hu).continuousWithinAt
  have hdom : IntegrableOn (fun u : ℝ => ((4 / 3) * CqLeft * ‖h‖) * Real.exp u) (Iic x) volume :=
    ((integrableOn_exp_mul_Iic zero_lt_one x).const_mul ((4 / 3) * CqLeft * ‖h‖)).congr
      (Eventually.of_forall fun u => by simp)
  refine hdom.mono' ((hcont.mono (Iic_subset_Iic.mpr hx)).aestronglyMeasurable measurableSet_Iic) ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Eventually.of_forall fun u hu => ?_
  have h1 := norm_leftVolJ_le hℓ h (le_trans hu hx)
  linarith

/-- Fubini identity: `∫_{-∞}^x J_-(u) du = ∫_{-∞}^x volK ℓ (x - t) q(t) h(t) dt`. -/
lemma integral_leftVolJ_eq {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re)
    (h : Iic xLeft →ᵇ ℂ) {x : ℝ} (hx : x ≤ xLeft) :
    ∫ u in Iic x, leftVolJ ℓ h u =
      ∫ t in Iic x, volK ℓ (x - t) * (innerQ t : ℂ) * extIic h t := by
  let g : ℝ → ℝ → ℂ := fun u t =>
    if t ≤ u then Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t
    else 0
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * ℓ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * ℓ * (r : ℂ))‖ ≤ 1 * Real.exp (r / 4) := fun r hr => by
    rw [one_mul, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hgm : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Iic x)).prod (volume.restrict (Iic x))) := by
    have hc : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-2 * ℓ * ((p.1 - p.2 : ℝ) : ℂ)) * (innerQ p.2 : ℂ) * extIic h p.2) := by
      have := continuous_extIic h; have := continuous_innerQ; fun_prop
    exact (hc.measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const).aestronglyMeasurable
  have hg_slice : ∀ u ≤ x, Integrable (fun t => g u t) (volume.restrict (Iic x)) ∧
      ∫ t in Iic x, g u t = leftVolJ ℓ h u ∧
      ∫ t in Iic x, ‖g u t‖ ≤ ((4 / 3) * CqLeft * ‖h‖) * Real.exp u := by
    intro u hu
    have huL : u ≤ xLeft := le_trans hu hx
    have hEq : (fun t => g u t) = (Iic u).indicator
        (fun t => Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t) := by
      funext t
      by_cases htu : t ≤ u
      · simp [g, htu, indicator_of_mem]
      · simp [g, htu, indicator_of_notMem]
    have hint_u := leftKernel_integrableOn hKc zero_le_one hKb h huL
    have hint_x : Integrable (fun t => g u t) (volume.restrict (Iic x)) := by
      rw [hEq, integrable_indicator_iff measurableSet_Iic]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Iic, inter_eq_left.mpr (Iic_subset_Iic.mpr hu)]
      exact hint_u
    have hval : ∫ t in Iic x, g u t = leftVolJ ℓ h u := by
      rw [hEq, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_eq_left.mpr (Iic_subset_Iic.mpr hu),
        leftVolJ_eq_exp_sub]
    have hnorm : ∫ t in Iic x, ‖g u t‖ ≤ ((4 / 3) * CqLeft * ‖h‖) * Real.exp u := by
      have hEqn : (fun t => ‖g u t‖) = (Iic u).indicator
          (fun t => ‖Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t‖) := by
        funext t
        have hEq_t := congrFun hEq t
        rw [hEq_t]
        by_cases htu : t ≤ u <;> simp [htu]
      rw [hEqn, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_eq_left.mpr (Iic_subset_Iic.mpr hu)]
      have hdom : IntegrableOn (fun t : ℝ => (CqLeft * ‖h‖ * Real.exp (u / 4)) *
          Real.exp ((3 / 4 : ℝ) * t)) (Iic u) volume :=
        (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 4) u).const_mul _
      calc ∫ t in Iic u, ‖Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t‖ ≤
            ∫ t in Iic u, (CqLeft * ‖h‖ * Real.exp (u / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by
              refine setIntegral_mono_on hint_u.norm hdom measurableSet_Iic fun t ht => ?_
              have ht0 : t ≤ 0 := le_trans (le_trans ht huL) xLeft_le_zero
              have hqt := innerQ_pos' t
              have hCq := CqLeft_pos
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqt]
              have h1 := hKb (u - t) (sub_nonneg.mpr ht)
              have h2 := innerQ_le_exp_neg ht0
              have h3 := norm_extIic_le h t
              calc ‖Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ))‖ * innerQ t * ‖extIic h t‖ ≤
                    (1 * Real.exp ((u - t) / 4)) * (CqLeft * Real.exp t) * ‖h‖ := by gcongr
                _ = (CqLeft * ‖h‖ * Real.exp (u / 4)) * Real.exp ((3 / 4 : ℝ) * t) := by
                      have he : Real.exp ((u - t) / 4) * Real.exp t =
                          Real.exp (u / 4) * Real.exp ((3 / 4 : ℝ) * t) := by
                        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                      linear_combination (CqLeft * ‖h‖) * he
        _ = (CqLeft * ‖h‖ * Real.exp (u / 4)) * ((4 / 3) * Real.exp ((3 / 4 : ℝ) * u)) := by
              rw [MeasureTheory.integral_const_mul, integral_exp_three_quarters_Iic]
        _ = ((4 / 3) * CqLeft * ‖h‖) * Real.exp u := by
              have he : Real.exp (u / 4) * Real.exp ((3 / 4 : ℝ) * u) = Real.exp u := by
                rw [← Real.exp_add]; congr 1; ring
              linear_combination ((4 / 3) * CqLeft * ‖h‖) * he
    exact ⟨hint_x, hval, hnorm⟩
  have hgint : Integrable (Function.uncurry g)
      ((volume.restrict (Iic x)).prod (volume.restrict (Iic x))) := by
    rw [MeasureTheory.integrable_prod_iff hgm]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Iic]
      exact Eventually.of_forall fun u hu => (hg_slice u hu).1
    · have hdom : Integrable (fun u : ℝ => ((4 / 3) * CqLeft * ‖h‖) * Real.exp u)
          (volume.restrict (Iic x)) :=
        ((integrableOn_exp_mul_Iic zero_lt_one x).const_mul ((4 / 3) * CqLeft * ‖h‖)).congr
          (Eventually.of_forall fun u => by simp)
      refine hdom.mono' (hgm.norm.integral_prod_right') ?_
      rw [ae_restrict_iff' measurableSet_Iic]
      refine Eventually.of_forall fun u hu => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hg_slice u hu).2.2
  have hswap := MeasureTheory.integral_integral_swap hgint
  have hLHS : ∫ u in Iic x, ∫ t in Iic x, g u t = ∫ u in Iic x, leftVolJ ℓ h u :=
    setIntegral_congr_fun measurableSet_Iic fun u hu => (hg_slice u hu).2.1
  have hRHS : ∫ t in Iic x, ∫ u in Iic x, g u t =
      ∫ t in Iic x, volK ℓ (x - t) * (innerQ t : ℂ) * extIic h t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have hEq : (fun u => g u t) = (Ici t).indicator
        (fun u => Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t) := by
      funext u
      by_cases htu : t ≤ u
      · simp [g, htu, indicator_of_mem]
      · simp [g, htu, indicator_of_notMem]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici t ∩ Iic x = Icc t x := rfl
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht]
    have hmul : (∫ u in t..x, Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic h t) =
        (∫ u in t..x, Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ))) * ((innerQ t : ℂ) * extIic h t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ => by ring
    have hch : (∫ u in t..x, Complex.exp (-2 * ℓ * ((u - t : ℝ) : ℂ))) = volK ℓ (x - t) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun s : ℝ => Complex.exp (-2 * ℓ * (s : ℂ))) t (a := t) (b := x)
      rw [volK, h, sub_self]
    rw [hmul, hch, mul_assoc]
  rw [← hLHS, hswap, hRHS]

/-- `leftH ℓ` has derivative `leftVolJ ℓ (leftH ℓ)` on `Iic xLeft`. -/
lemma hasDerivWithinAt_leftH {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) {x : ℝ} (hx : x ≤ xLeft) :
    HasDerivWithinAt (extIic (leftH ℓ)) (leftVolJ ℓ (leftH ℓ) x) (Iic xLeft) x := by
  let Jext : ℝ → ℂ := fun s => leftVolJ ℓ (leftH ℓ) (min s xLeft)
  have hJc : ContinuousOn (leftVolJ ℓ (leftH ℓ)) (Iic xLeft) := fun u hu =>
    (hasDerivWithinAt_leftVolJ hℓ (leftH ℓ) hu).continuousWithinAt
  have hJext_c : Continuous Jext :=
    hJc.comp_continuous (continuous_id.min continuous_const) fun s => min_le_right s xLeft
  have hval : ∀ u ≤ xLeft, extIic (leftH ℓ) u =
      1 + (∫ s in Iic xLeft, leftVolJ ℓ (leftH ℓ) s) - ∫ s in u..xLeft, Jext s := by
    intro u hu
    rw [extIic_eq _ hu, leftH_eq hℓ ⟨u, hu⟩, ← integral_leftVolJ_eq hℓ (leftH ℓ) hu]
    have hsub := intervalIntegral.integral_Iic_sub_Iic
      (leftVolJ_integrableOn hℓ (leftH ℓ) hu) (leftVolJ_integrableOn hℓ (leftH ℓ) le_rfl)
    have hcongr : ∫ s in u..xLeft, Jext s = ∫ s in u..xLeft, leftVolJ ℓ (leftH ℓ) s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu] at hs
      simp [Jext, min_eq_left hs.2]
    rw [hcongr]
    linear_combination -hsub
  have hd : HasDerivAt
      (fun u => 1 + (∫ s in Iic xLeft, leftVolJ ℓ (leftH ℓ) s) - ∫ s in u..xLeft, Jext s)
      (Jext x) x := by
    have h1 : HasDerivAt (fun u => ∫ s in u..xLeft, Jext s) (-Jext x) x :=
      intervalIntegral.integral_hasDerivAt_left (hJext_c.intervalIntegrable x xLeft)
        (hJext_c.stronglyMeasurableAtFilter volume (𝓝 x)) hJext_c.continuousAt
    simpa using (hasDerivAt_const x (1 + ∫ s in Iic xLeft, leftVolJ ℓ (leftH ℓ) s)).fun_sub h1
  have hJeq : Jext x = leftVolJ ℓ (leftH ℓ) x := by simp [Jext, min_eq_left hx]
  rw [hJeq] at hd
  exact hd.hasDerivWithinAt.congr (fun u hu => hval u hu) (hval x hx)

/-- `h ↦ leftVolJ ℓ h xLeft` as a bounded linear functional on `Iic xLeft →ᵇ ℂ`, holomorphic in `ℓ`. -/
noncomputable def leftVolJEndCLM (ℓ : ℂ) : (Iic xLeft →ᵇ ℂ) →L[ℂ] ℂ :=
  open Classical in
  if h : -(1 / 8 : ℝ) ≤ ℓ.re then
    LinearMap.mkContinuous
      { toFun := fun f => leftVolJ ℓ f xLeft
        map_add' := fun f₁ f₂ => by
          rw [leftVolJ_eq_exp_sub, leftVolJ_eq_exp_sub, leftVolJ_eq_exp_sub]
          have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * ℓ * (r : ℂ))) := by fun_prop
          have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * ℓ * (r : ℂ))‖ ≤ 1 * Real.exp (r / 4) := fun r hr => by
            rw [one_mul, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
            have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
            rw [this]; nlinarith
          rw [← integral_add (leftKernel_integrableOn hKc zero_le_one hKb f₁ le_rfl)
            (leftKernel_integrableOn hKc zero_le_one hKb f₂ le_rfl)]
          refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
          show Complex.exp (-2 * ℓ * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) *
              (extIic f₁ t + extIic f₂ t) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, leftVolJ_eq_exp_sub, leftVolJ_eq_exp_sub,
            ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
          show Complex.exp (-2 * ℓ * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * (c * extIic f t) = _
          ring }
      ((4 / 3) * CqLeft * Real.exp xLeft)
      (fun f => norm_leftVolJ_le h f le_rfl)
  else 0

lemma leftVolJEndCLM_apply {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (f : Iic xLeft →ᵇ ℂ) :
    leftVolJEndCLM ℓ f = leftVolJ ℓ f xLeft := by
  unfold leftVolJEndCLM
  split_ifs with h'
  · rfl
  · exact (h' hℓ).elim

lemma leftVolJEndCLM_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) :
    DifferentiableAt ℂ leftVolJEndCLM ℓ := by
  have hre : -(1 / 32 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hre8 : -(1 / 8 : ℝ) ≤ ℓ.re := by linarith
  let K' : ℝ → ℂ := fun r => (-2 * (r : ℂ)) * Complex.exp (-2 * ℓ * (r : ℂ))
  have hK'c : Continuous K' := by fun_prop
  have hK'b : ∀ r : ℝ, 0 ≤ r → ‖K' r‖ ≤ 16 * Real.exp (r / 4) := fun r hr => by
    simp only [K', norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
    have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
    rw [this]
    have h1 : r / 8 ≤ Real.exp (r / 8) := by linarith [Real.add_one_le_exp (r / 8)]
    have h2 : Real.exp (-2 * ℓ.re * r) ≤ Real.exp (r / 8) := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (r / 8) * Real.exp (r / 8) = Real.exp (r / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * r * Real.exp (-2 * ℓ.re * r) ≤ 2 * (8 * Real.exp (r / 8)) * Real.exp (r / 8) := by
          gcongr; linarith
      _ = 16 * Real.exp (r / 4) := by linear_combination 16 * h3
  let J' : (Iic xLeft →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ t in Iic xLeft, K' (xLeft - t) * (innerQ t : ℂ) * extIic f t
        map_add' := fun f₁ f₂ => by
          rw [← integral_add (leftKernel_integrableOn hK'c (by norm_num) hK'b f₁ le_rfl)
            (leftKernel_integrableOn hK'c (by norm_num) hK'b f₂ le_rfl)]
          refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
          show K' (xLeft - t) * (innerQ t : ℂ) * (extIic f₁ t + extIic f₂ t) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
          show K' (xLeft - t) * (innerQ t : ℂ) * (c * extIic f t) = _
          ring }
      ((4 / 3) * 16 * CqLeft * Real.exp xLeft)
      (fun f => leftKernel_integral_norm_le hK'c (by norm_num) hK'b f le_rfl)
  refine (hasDerivAt_of_quadratic_remainder (f := leftVolJEndCLM) (f' := J') (r := 1 / 32)
    (C := (4 / 3) * 1024 * CqLeft * Real.exp xLeft) (by norm_num)
    (by have := CqLeft_pos; positivity) fun d hd => ?_).differentiableAt
  have hℓd8 : -(1 / 8 : ℝ) ≤ (ℓ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := CqLeft_pos; positivity) fun f => ?_
  change ‖leftVolJEndCLM (ℓ + d) f - leftVolJEndCLM ℓ f - d * J' f‖ ≤ _
  rw [leftVolJEndCLM_apply hℓd8, leftVolJEndCLM_apply hre8, leftVolJ_eq_exp_sub, leftVolJ_eq_exp_sub]
  change ‖(∫ t in Iic xLeft, Complex.exp (-2 * (ℓ + d) * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t) -
      (∫ t in Iic xLeft, Complex.exp (-2 * ℓ * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t) -
      d * ∫ t in Iic xLeft, K' (xLeft - t) * (innerQ t : ℂ) * extIic f t‖ ≤ _
  have hKb1 : ∀ (z : ℂ), -(1 / 8 : ℝ) ≤ z.re → ∀ r : ℝ, 0 ≤ r →
      ‖Complex.exp (-2 * z * (r : ℂ))‖ ≤ 1 * Real.exp (r / 4) := fun z hz r hr => by
    rw [one_mul, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have : (-2 * z * (r : ℂ)).re = -2 * z.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have i1 := leftKernel_integrableOn (by fun_prop) zero_le_one (hKb1 (ℓ + d) hℓd8) f le_rfl
  have i2 := leftKernel_integrableOn (by fun_prop) zero_le_one (hKb1 ℓ hre8) f le_rfl
  have i3 := (leftKernel_integrableOn hK'c (by norm_num) hK'b f le_rfl).const_mul d
  have i12 : IntegrableOn (fun t : ℝ =>
      Complex.exp (-2 * (ℓ + d) * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t -
        Complex.exp (-2 * ℓ * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t)
      (Iic xLeft) volume := i1.sub i2
  rw [← MeasureTheory.integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
  let Krem : ℝ → ℂ := fun r =>
    Complex.exp (-2 * (ℓ + d) * (r : ℂ)) - Complex.exp (-2 * ℓ * (r : ℂ)) - d * K' r
  have hKrem_c : Continuous Krem := by unfold Krem K'; fun_prop
  have hKrem_b : ∀ r ≥ 0, ‖Krem r‖ ≤ (1024 * ‖d‖ ^ 2) * Real.exp (r / 4) := fun r hr => by
    have heq : Krem r = Complex.exp (-2 * ℓ * (r : ℂ)) *
        (Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))) := by
      unfold Krem K'
      have hexp : Complex.exp (-2 * (ℓ + d) * (r : ℂ)) =
          Complex.exp (-2 * ℓ * (r : ℂ)) * Complex.exp (-2 * d * (r : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [heq, norm_mul, Complex.norm_exp]
    have hrem := norm_exp_sub_one_sub_le (-2 * d * (r : ℂ))
    have hwn : ‖-2 * d * (r : ℂ)‖ = 2 * ‖d‖ * r := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr]
    rw [hwn] at hrem
    have hre1 : (-2 * ℓ * (r : ℂ)).re ≤ r / 16 := by
      have : (-2 * ℓ * (r : ℂ)).re = -2 * ℓ.re * r := by simp [Complex.mul_re]
      rw [this]; nlinarith
    have hre2 : 2 * ‖d‖ * r ≤ r / 16 := by nlinarith
    have hr_exp : r ≤ 16 * Real.exp (r / 16) := by linarith [Real.add_one_le_exp (r / 16)]
    have hr2 : r ^ 2 ≤ 256 * Real.exp (r / 8) := by
      calc r ^ 2 ≤ (16 * Real.exp (r / 16)) ^ 2 := pow_le_pow_left₀ hr hr_exp 2
        _ = 256 * (Real.exp (r / 16) * Real.exp (r / 16)) := by ring
        _ = 256 * Real.exp (r / 8) := by rw [← Real.exp_add]; congr 2; ring
    calc Real.exp (-2 * ℓ * (r : ℂ)).re *
            ‖Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))‖ ≤
          Real.exp (r / 16) * ((2 * ‖d‖ * r) ^ 2 * Real.exp (r / 16)) := by
            gcongr
            exact hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) (sq_nonneg _))
      _ = 4 * ‖d‖ ^ 2 * r ^ 2 * Real.exp (r / 8) := by
            have : Real.exp (r / 16) * Real.exp (r / 16) = Real.exp (r / 8) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (4 * ‖d‖ ^ 2 * r ^ 2) * this
      _ ≤ 4 * ‖d‖ ^ 2 * (256 * Real.exp (r / 8)) * Real.exp (r / 8) := by gcongr
      _ = (1024 * ‖d‖ ^ 2) * Real.exp (r / 4) := by
            have : Real.exp (r / 8) * Real.exp (r / 8) = Real.exp (r / 4) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (1024 * ‖d‖ ^ 2) * this
  have hcongr : (∫ t in Iic xLeft,
        (Complex.exp (-2 * (ℓ + d) * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t -
          Complex.exp (-2 * ℓ * ((xLeft - t : ℝ) : ℂ)) * (innerQ t : ℂ) * extIic f t -
          d * (K' (xLeft - t) * (innerQ t : ℂ) * extIic f t))) =
      ∫ t in Iic xLeft, Krem (xLeft - t) * (innerQ t : ℂ) * extIic f t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp only [Krem]; ring
  rw [hcongr]
  have hbd := leftKernel_integral_norm_le hKrem_c (by positivity) hKrem_b f le_rfl
  linarith

/-- The left solution `u_-^ℓ(x) = e^{ℓx} h_ℓ(x)` on `(-∞, xLeft]`. -/
noncomputable def leftU (ℓ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (ℓ * (x : ℂ)) * extIic (leftH ℓ) x

/-- Its derivative `(u_-^ℓ)'(x) = e^{ℓx} (ℓ h_ℓ(x) + J_-(ℓ, h_ℓ)(x))` on `(-∞, xLeft]`. -/
noncomputable def leftU' (ℓ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (ℓ * (x : ℂ)) * (ℓ * extIic (leftH ℓ) x + leftVolJ ℓ (leftH ℓ) x)

lemma leftU_hasDerivWithinAt {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) {x : ℝ} (hx : x ≤ xLeft) :
    HasDerivWithinAt (leftU ℓ) (leftU' ℓ x) (Iic xLeft) x ∧
      HasDerivWithinAt (leftU' ℓ) (((innerQ x : ℂ) + ℓ ^ 2) * leftU ℓ x) (Iic xLeft) x := by
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (ℓ * (t : ℂ)))
      (ℓ * Complex.exp (ℓ * (x : ℂ))) x := by
    have ht : HasDerivAt (fun t : ℝ => ℓ * (t : ℂ)) ℓ x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ℓ
    simpa [mul_comm] using ht.cexp
  have hh := hasDerivWithinAt_leftH hℓ hx
  have hJ := hasDerivWithinAt_leftVolJ hℓ (leftH ℓ) hx
  constructor
  · refine (hexp.hasDerivWithinAt.mul hh).congr_deriv ?_
    unfold leftU'; ring
  · have hinner : HasDerivWithinAt
        (fun t => ℓ * extIic (leftH ℓ) t + leftVolJ ℓ (leftH ℓ) t)
        (ℓ * leftVolJ ℓ (leftH ℓ) x + (-2 * ℓ * leftVolJ ℓ (leftH ℓ) x +
          (innerQ x : ℂ) * extIic (leftH ℓ) x)) (Iic xLeft) x :=
      (hh.const_mul ℓ).add hJ
    refine (hexp.hasDerivWithinAt.mul hinner).congr_deriv ?_
    unfold leftU; ring

lemma leftU_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) (x : ℝ) :
    DifferentiableAt ℂ (fun z => leftU z x) ℓ := by
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * (x : ℂ))) ℓ :=
    (differentiableAt_id.mul (differentiableAt_const _)).cexp
  have hh : DifferentiableAt ℂ (fun z => extIic (leftH z) x) ℓ := by
    let p : Iic xLeft := ⟨min x xLeft, min_le_right x xLeft⟩
    have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ leftH) ℓ :=
      (bcfEvalCLM p).differentiableAt.comp ℓ (leftH_differentiableAt hℓ)
    exact hcomp
  exact he.mul hh

lemma leftU'_xLeft_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) :
    DifferentiableAt ℂ (fun z => leftU' z xLeft) ℓ := by
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * (xLeft : ℂ))) ℓ :=
    (differentiableAt_id.mul (differentiableAt_const _)).cexp
  have hh : DifferentiableAt ℂ (fun z => extIic (leftH z) xLeft) ℓ := by
    let p : Iic xLeft := ⟨min xLeft xLeft, min_le_right xLeft xLeft⟩
    have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ leftH) ℓ :=
      (bcfEvalCLM p).differentiableAt.comp ℓ (leftH_differentiableAt hℓ)
    exact hcomp
  have hJ : DifferentiableAt ℂ (fun z => leftVolJ z (leftH z) xLeft) ℓ := by
    have hloc : ∀ᶠ z in 𝓝 ℓ, leftVolJ z (leftH z) xLeft = leftVolJEndCLM z (leftH z) := by
      have hopen : {z : ℂ | ‖z‖ < 1 / 32} ∈ 𝓝 ℓ :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hℓ
      filter_upwards [hopen] with z hz
      have hre : -(1 / 8 : ℝ) ≤ z.re := by
        have := Complex.abs_re_le_norm z; linarith [(abs_le.mp this).1]
      rw [leftVolJEndCLM_apply hre]
    exact ((leftVolJEndCLM_differentiableAt hℓ).clm_apply
      (leftH_differentiableAt hℓ)).congr_of_eventuallyEq hloc
  exact he.mul ((differentiableAt_id.mul hh).add hJ)

lemma leftU_conj {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) (x : ℝ) :
    leftU (conj ℓ) x = conj (leftU ℓ x) := by
  unfold leftU
  rw [leftH_conj hℓ, extIic_conj, map_mul, ← Complex.exp_conj]
  congr 2; simp [map_mul]

lemma leftU'_conj {ℓ : ℂ} (hℓ : -(1 / 8 : ℝ) ≤ ℓ.re) {x : ℝ} (hx : x ≤ xLeft) :
    leftU' (conj ℓ) x = conj (leftU' ℓ x) := by
  unfold leftU'
  rw [leftH_conj hℓ, extIic_conj, leftVolJ_conj hℓ (leftH ℓ) hx, map_mul, map_add, map_mul,
    ← Complex.exp_conj]
  congr 2; simp [map_mul]

end LeftVolterra

/-! ### Piece 2: Weighted Picard IVP on any compact interval `[a, b]` -/

section CompactIVP

/-- Elementary integral `∫_a^t (t - s) e^{-2(t - s)} ds ≤ 1 / 4` for `a ≤ t`. -/
lemma integral_sub_mul_exp_le {a t : ℝ} (hat : a ≤ t) :
    ∫ s in a..t, (t - s) * Real.exp (-2 * (t - s)) ≤ 1 / 4 := by
  have hd : ∀ s ∈ uIcc a t,
      HasDerivAt (fun s : ℝ => ((2 * (t - s) + 1) / 4) * Real.exp (-2 * (t - s)))
        ((t - s) * Real.exp (-2 * (t - s))) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => (2 * (t - s) + 1) / 4) (-(1 / 2 : ℝ)) s := by
      have := (((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).const_mul 2).add_const 1
      refine (this.div_const 4).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * (t - s)))
        (2 * Real.exp (-2 * (t - s))) s := by
      have := (((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).const_mul (-2)).exp
      refine this.congr_deriv ?_; ring
    refine (h1.fun_mul h2).congr_deriv ?_; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => (t - s) * Real.exp (-2 * (t - s))).intervalIntegrable a t)]
  simp only [sub_self, mul_zero, zero_add, Real.exp_zero, mul_one]
  have hnn : 0 ≤ ((2 * (t - a) + 1) / 4) * Real.exp (-2 * (t - a)) := by
    have : 0 ≤ t - a := sub_nonneg.mpr hat
    positivity
  linarith

/-- Continuity of `t ↦ ∫_a^t (t - s) e^{-2(t - s)} W(s) z(s) ds` on `Icc a b`. -/
private lemma continuous_cmpKernel {a b : ℝ} (hab : a ≤ b) {W : ℝ → ℝ} (hWc : Continuous W)
    (z : Icc a b →ᵇ ℂ) :
    Continuous fun t : Icc a b =>
      ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
        (W s : ℂ) * extIcc hab z s := by
  let F : ℝ → ℂ := fun s => Real.exp (2 * s) * (W s : ℂ) * extIcc hab z s
  have hFc : Continuous F := by
    have := continuous_extIcc hab z; fun_prop
  have hFc2 : Continuous fun s : ℝ => (s : ℂ) * F s :=
    Complex.continuous_ofReal.mul hFc
  have h1 : Continuous fun t : ℝ => ∫ s in a..t, F s :=
    intervalIntegral.continuous_primitive (fun u v => hFc.intervalIntegrable u v) a
  have h2 : Continuous fun t : ℝ => ∫ s in a..t, (s : ℂ) * F s :=
    intervalIntegral.continuous_primitive (fun u v => hFc2.intervalIntegrable u v) a
  have heq : (fun t : Icc a b =>
        ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
          (W s : ℂ) * extIcc hab z s) =
      fun t : Icc a b => Real.exp (-2 * (t : ℝ)) *
        (((t : ℝ) : ℂ) * (∫ s in a..(t : ℝ), F s) - ∫ s in a..(t : ℝ), (s : ℂ) * F s) := by
    funext t
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hFc.intervalIntegrable a t).const_mul _) (hFc2.intervalIntegrable a t),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [F]
    have hexp : ((Real.exp (-2 * ((t : ℝ) - s)) : ℝ) : ℂ) =
        ((Real.exp (-2 * (t : ℝ)) : ℝ) : ℂ) * ((Real.exp (2 * s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hexp]; push_cast; ring
  rw [heq]
  have hct1 : Continuous fun t : Icc a b => ((Real.exp (-2 * (t : ℝ)) : ℝ) : ℂ) := by
    exact Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)))
  exact hct1.mul (((Complex.continuous_ofReal.comp continuous_subtype_val).mul
    (h1.comp continuous_subtype_val)).sub (h2.comp continuous_subtype_val))

private lemma cmpVol_norm_le {a b : ℝ} (hab : a ≤ b) {W : ℝ → ℝ} (hWc : Continuous W)
    {M : ℝ} (hM : 0 ≤ M) (hWb : ∀ s ∈ Icc a b, |W s| ≤ M) (z : Icc a b →ᵇ ℂ) (t : Icc a b) :
    ‖∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
      (W s : ℂ) * extIcc hab z s‖ ≤ (M / 4) * ‖z‖ := by
  calc ‖∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) *
          Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) * extIcc hab z s‖ ≤
        ∫ s in a..(t : ℝ), ‖(((t : ℝ) - s : ℝ) : ℂ) *
          Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) * extIcc hab z s‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ ≤ ∫ s in a..(t : ℝ), (M * ‖z‖) * (((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s))) := by
          refine intervalIntegral.integral_mono_on t.2.1 ?_ ?_ fun s hs => ?_
          · have := continuous_extIcc hab z
            exact (by fun_prop : Continuous fun s : ℝ =>
              ‖(((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) *
                extIcc hab z s‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s : ℝ =>
              (M * ‖z‖) * (((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s)))).intervalIntegrable _ _
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_pos (Real.exp_pos _)]
            have hsI : s ∈ Icc a b := ⟨hs.1, le_trans hs.2 t.2.2⟩
            have h1 := hWb s hsI
            have h2 := norm_extIcc_le hab z s
            have hnn : 0 ≤ ((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s)) :=
              mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_pos _).le
            calc ((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s)) * |W s| * ‖extIcc hab z s‖ ≤
                  ((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s)) * M * ‖z‖ := by gcongr
              _ = (M * ‖z‖) * (((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s))) := by ring
    _ = (M * ‖z‖) * ∫ s in a..(t : ℝ), ((t : ℝ) - s) * Real.exp (-2 * ((t : ℝ) - s)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (M * ‖z‖) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (integral_sub_mul_exp_le t.2.1) (by positivity)
    _ = (M / 4) * ‖z‖ := by ring

/-- Weighted Volterra operator `(T_W z)(t) = ∫_a^t (t - s) e^{-2(t - s)} W(s) z(s) ds` on
`Icc a b →ᵇ ℂ`. -/
noncomputable def cmpVolCLM {a b : ℝ} (hab : a ≤ b) (W : ℝ → ℝ) (hWc : Continuous W)
    (M : ℝ) (hM : 0 ≤ M) (hWb : ∀ s ∈ Icc a b, |W s| ≤ M) :
    (Icc a b →ᵇ ℂ) →L[ℂ] (Icc a b →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t : Icc a b => ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) *
            Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) * extIcc hab z s)
          (continuous_cmpKernel hab hWc z)
          ((M / 4) * ‖z‖)
          (cmpVol_norm_le hab hWc hM hWb z)
      map_add' := fun z₁ z₂ => by
        ext t
        change (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
            (W s : ℂ) * extIcc hab (z₁ + z₂) s) =
          (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
            (W s : ℂ) * extIcc hab z₁ s) +
          (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
            (W s : ℂ) * extIcc hab z₂ s)
        have hi : ∀ z : Icc a b →ᵇ ℂ, IntervalIntegrable (fun s : ℝ =>
            (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) *
              extIcc hab z s) volume a (t : ℝ) := fun z => by
          have := continuous_extIcc hab z
          exact (by fun_prop : Continuous fun s : ℝ =>
            (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) *
              extIcc hab z s).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) *
            (extIcc hab z₁ s + extIcc hab z₂ s) = _
        ring
      map_smul' := fun c z => by
        ext t
        change (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
            (W s : ℂ) * extIcc hab (c • z) s) =
          c * (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
            (W s : ℂ) * extIcc hab z s)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (W s : ℂ) *
            (c * extIcc hab z s) = _
        ring }
    (M / 4)
    (fun z => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
      cmpVol_norm_le hab hWc hM hWb z t)

lemma cmpVolCLM_apply {a b : ℝ} (hab : a ≤ b) {W : ℝ → ℝ} (hWc : Continuous W)
    {M : ℝ} (hM : 0 ≤ M) (hWb : ∀ s ∈ Icc a b, |W s| ≤ M) (z : Icc a b →ᵇ ℂ) (t : Icc a b) :
    cmpVolCLM hab W hWc M hM hWb z t =
      ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
        (W s : ℂ) * extIcc hab z s := rfl

lemma norm_cmpVolCLM_le {a b : ℝ} (hab : a ≤ b) {W : ℝ → ℝ} (hWc : Continuous W)
    {M : ℝ} (hM : 0 ≤ M) (hWb : ∀ s ∈ Icc a b, |W s| ≤ M) :
    ‖cmpVolCLM hab W hWc M hM hWb‖ ≤ M / 4 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The quadratic operator family `L_cmp(ℓ) = T_V + ℓ² T_1` on `Icc a b →ᵇ ℂ`. -/
noncomputable def cmpOp {a b : ℝ} (hab : a ≤ b) (V : ℝ → ℝ) (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (ℓ : ℂ) : (Icc a b →ᵇ ℂ) →L[ℂ] (Icc a b →ᵇ ℂ) :=
  cmpVolCLM hab V hVc (1 / 2) (by norm_num) hVb +
    ℓ ^ 2 • cmpVolCLM hab (fun _ => 1) continuous_const 1 zero_le_one (fun _ _ => by simp)

lemma norm_cmpOp_le {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) :
    ‖cmpOp hab V hVc hVb ℓ‖ ≤ 1 / 2 := by
  unfold cmpOp
  have h1 := norm_cmpVolCLM_le hab hVc (by norm_num) hVb
  have h2 := norm_cmpVolCLM_le hab continuous_const zero_le_one (fun _ _ => by simp : ∀ s ∈ Icc a b, |(1 : ℝ)| ≤ 1)
  calc ‖cmpVolCLM hab V hVc (1 / 2) (by norm_num) hVb +
          ℓ ^ 2 • cmpVolCLM hab (fun _ => 1) continuous_const 1 zero_le_one _‖ ≤
        ‖cmpVolCLM hab V hVc (1 / 2) (by norm_num) hVb‖ +
          ‖ℓ ^ 2‖ * ‖cmpVolCLM hab (fun _ => 1) continuous_const 1 zero_le_one _‖ := by
          exact (norm_add_le _ _).trans (by rw [norm_smul])
    _ ≤ (1 / 2) / 4 + ‖ℓ‖ ^ 2 * (1 / 4) := by
          rw [norm_pow]; gcongr
    _ ≤ 1 / 2 := by nlinarith [norm_nonneg ℓ]

lemma cmpOp_differentiableAt {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (ℓ : ℂ) :
    DifferentiableAt ℂ (cmpOp hab V hVc hVb) ℓ := by
  unfold cmpOp
  have hsq : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) ℓ := differentiableAt_id.pow 2
  exact (differentiableAt_const _).fun_add
    (hsq.smul_const (cmpVolCLM hab (fun _ => 1) continuous_const 1 zero_le_one
      (fun _ _ => by simp)))

lemma cmpOp_even {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (ℓ : ℂ) :
    cmpOp hab V hVc hVb (-ℓ) = cmpOp hab V hVc hVb ℓ := by
  unfold cmpOp; rw [neg_sq]

lemma cmpOp_conj {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (ℓ : ℂ) (z : Icc a b →ᵇ ℂ) :
    cmpOp hab V hVc hVb (conj ℓ) (bcfConj z) = bcfConj (cmpOp hab V hVc hVb ℓ z) := by
  ext t
  change (∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
      (V s : ℂ) * extIcc hab (bcfConj z) s) +
      conj ℓ ^ 2 * ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
        ((1 : ℝ) : ℂ) * extIcc hab (bcfConj z) s =
    conj ((∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
        (V s : ℂ) * extIcc hab z s) +
      ℓ ^ 2 * ∫ s in a..(t : ℝ), (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) *
        ((1 : ℝ) : ℂ) * extIcc hab z s)
  have hc1 : IntervalIntegrable (fun s : ℝ =>
      (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (V s : ℂ) * extIcc hab z s)
      volume a (t : ℝ) := by
    have := continuous_extIcc hab z
    exact (by fun_prop : Continuous fun s : ℝ =>
      (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * (V s : ℂ) *
        extIcc hab z s).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun s : ℝ =>
      (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * ((1 : ℝ) : ℂ) * extIcc hab z s)
      volume a (t : ℝ) := by
    have := continuous_extIcc hab z
    exact (by fun_prop : Continuous fun s : ℝ =>
      (((t : ℝ) - s : ℝ) : ℂ) * Real.exp (-2 * ((t : ℝ) - s)) * ((1 : ℝ) : ℂ) *
        extIcc hab z s).intervalIntegrable _ _
  rw [map_add, map_mul, map_pow, conj_intervalIntegral hc1, conj_intervalIntegral hc2]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ => ?_
    rw [extIcc_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal]
  · congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [extIcc_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal]

/-- The two basis right-hand sides `e₀(t) = e^{-2(t-a)}` and `e₁(t) = (t-a) e^{-2(t-a)}` in
`Icc a b →ᵇ ℂ`. -/
noncomputable def cmpBasis0 {a b : ℝ} : Icc a b →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Icc a b => (Real.exp (-2 * ((t : ℝ) - a)) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.sub continuous_const))))
    1
    (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [t.2.1]))

noncomputable def cmpBasis1 {a b : ℝ} : Icc a b →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Icc a b => ((((t : ℝ) - a) * Real.exp (-2 * ((t : ℝ) - a)) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const)))))
    1
    (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr t.2.1
      rw [abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
      have h1 : 2 * ((t : ℝ) - a) ≤ Real.exp (2 * ((t : ℝ) - a)) := by
        linarith [Real.add_one_le_exp (2 * ((t : ℝ) - a))]
      have he : Real.exp (-2 * ((t : ℝ) - a)) * Real.exp (2 * ((t : ℝ) - a)) = 1 := by
        rw [← Real.exp_add, show -2 * ((t : ℝ) - a) + 2 * ((t : ℝ) - a) = 0 by ring, Real.exp_zero]
      have hep := Real.exp_pos (-2 * ((t : ℝ) - a))
      nlinarith)

noncomputable def cmpRHS {a b : ℝ} (u₀ v₀ : ℂ → ℂ) (ℓ : ℂ) : Icc a b →ᵇ ℂ :=
  u₀ ℓ • cmpBasis0 + v₀ ℓ • cmpBasis1

/-- Weighted solution `z_ℓ ∈ Icc a b →ᵇ ℂ` of `u'' = (V + ℓ²) u` with `u(a) = u₀(ℓ)`, `u'(a) = v₀(ℓ)`. -/
noncomputable def cmpZ {a b : ℝ} (hab : a ≤ b) (V : ℝ → ℝ) (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (u₀ v₀ : ℂ → ℂ) (ℓ : ℂ) : Icc a b →ᵇ ℂ :=
  holoFixedPt (cmpOp hab V hVc hVb) (cmpRHS u₀ v₀) ℓ

/-- The IVP solution `u_ℓ(t) = e^{2(t - a)} z_ℓ(t)` on `[a, b]`. -/
noncomputable def cmpU {a b : ℝ} (hab : a ≤ b) (V : ℝ → ℝ) (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (u₀ v₀ : ℂ → ℂ) (ℓ : ℂ) (t : ℝ) : ℂ :=
  (Real.exp (2 * (t - a)) : ℂ) * extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) t

/-- Its derivative `u_ℓ'(t) = v₀(ℓ) + ∫_a^t (V(s) + ℓ²) u_ℓ(s) ds` on `[a, b]`. -/
noncomputable def cmpU' {a b : ℝ} (hab : a ≤ b) (V : ℝ → ℝ) (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (u₀ v₀ : ℂ → ℂ) (ℓ : ℂ) (t : ℝ) : ℂ :=
  v₀ ℓ + ∫ s in a..t, ((V s : ℂ) + ℓ ^ 2) * cmpU hab V hVc hVb u₀ v₀ ℓ s

lemma cmpZ_norm_le {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) :
    ‖cmpZ hab V hVc hVb u₀ v₀ ℓ‖ ≤ 2 * (‖u₀ ℓ‖ + ‖v₀ ℓ‖) := by
  unfold cmpZ
  have h1 := holoFixedPt_norm_le (b := cmpRHS u₀ v₀) (norm_cmpOp_le hab hVc hVb hℓ)
  have h2 : ‖cmpRHS (a := a) (b := b) u₀ v₀ ℓ‖ ≤ ‖u₀ ℓ‖ + ‖v₀ ℓ‖ := by
    unfold cmpRHS
    have hb0 : ‖(cmpBasis0 (a := a) (b := b))‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => by
        change ‖(Real.exp (-2 * ((t : ℝ) - a)) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [t.2.1])
    have hb1 : ‖(cmpBasis1 (a := a) (b := b))‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => by
        change ‖((((t : ℝ) - a) * Real.exp (-2 * ((t : ℝ) - a)) : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h0 : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr t.2.1
        rw [abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
        have h1 : 2 * ((t : ℝ) - a) ≤ Real.exp (2 * ((t : ℝ) - a)) := by
          linarith [Real.add_one_le_exp (2 * ((t : ℝ) - a))]
        have he : Real.exp (-2 * ((t : ℝ) - a)) * Real.exp (2 * ((t : ℝ) - a)) = 1 := by
          rw [← Real.exp_add, show -2 * ((t : ℝ) - a) + 2 * ((t : ℝ) - a) = 0 by ring, Real.exp_zero]
        have hep := Real.exp_pos (-2 * ((t : ℝ) - a))
        nlinarith
    calc ‖u₀ ℓ • cmpBasis0 + v₀ ℓ • cmpBasis1‖ ≤ ‖u₀ ℓ • cmpBasis0‖ + ‖v₀ ℓ • cmpBasis1‖ :=
          norm_add_le _ _
      _ = ‖u₀ ℓ‖ * ‖cmpBasis0‖ + ‖v₀ ℓ‖ * ‖cmpBasis1‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖u₀ ℓ‖ * 1 + ‖v₀ ℓ‖ * 1 := by gcongr
      _ = ‖u₀ ℓ‖ + ‖v₀ ℓ‖ := by ring
  linarith

lemma cmpU_norm_le {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖cmpU hab V hVc hVb u₀ v₀ ℓ t‖ ≤ 2 * Real.exp (2 * (b - a)) * (‖u₀ ℓ‖ + ‖v₀ ℓ‖) := by
  unfold cmpU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (2 * (t - a)) ≤ Real.exp (2 * (b - a)) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have h2 := (norm_extIcc_le hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) t).trans
    (cmpZ_norm_le hab hVc hVb (u₀ := u₀) (v₀ := v₀) hℓ)
  calc Real.exp (2 * (t - a)) * ‖extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) t‖ ≤
        Real.exp (2 * (b - a)) * (2 * (‖u₀ ℓ‖ + ‖v₀ ℓ‖)) := by gcongr
    _ = 2 * Real.exp (2 * (b - a)) * (‖u₀ ℓ‖ + ‖v₀ ℓ‖) := by ring

lemma cmpZ_differentiableAt {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    (hu₀ : DifferentiableAt ℂ u₀ ℓ) (hv₀ : DifferentiableAt ℂ v₀ ℓ) :
    DifferentiableAt ℂ (cmpZ hab V hVc hVb u₀ v₀) ℓ := by
  have hb : DifferentiableAt ℂ (cmpRHS (a := a) (b := b) u₀ v₀) ℓ :=
    (hu₀.smul_const cmpBasis0).fun_add (hv₀.smul_const cmpBasis1)
  exact holoFixedPt_differentiableAt (lt_of_le_of_lt (norm_cmpOp_le hab hVc hVb hℓ) (by norm_num))
    (cmpOp_differentiableAt hab hVc hVb ℓ) hb

lemma cmpU_differentiableAt {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    (hu₀ : DifferentiableAt ℂ u₀ ℓ) (hv₀ : DifferentiableAt ℂ v₀ ℓ) (t : ℝ) :
    DifferentiableAt ℂ (fun z => cmpU hab V hVc hVb u₀ v₀ z t) ℓ := by
  let p : Icc a b := ⟨max a (min t b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩⟩
  have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ cmpZ hab V hVc hVb u₀ v₀) ℓ :=
    (bcfEvalCLM p).differentiableAt.comp ℓ (cmpZ_differentiableAt hab hVc hVb hℓ hu₀ hv₀)
  exact hcomp.const_mul (Real.exp (2 * (t - a)) : ℂ)

lemma cmpU'_differentiableAt {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    (hu₀ : DifferentiableAt ℂ u₀ ℓ) (hv₀ : DifferentiableAt ℂ v₀ ℓ) {t : ℝ} (ht : t ∈ Icc a b) :
    DifferentiableAt ℂ (fun z => cmpU' hab V hVc hVb u₀ v₀ z t) ℓ := by
  let L0 : (Icc a b →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ s in a..t, (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s
        map_add' := fun f₁ f₂ => by
          have hi : ∀ f : Icc a b →ᵇ ℂ, IntervalIntegrable
              (fun s : ℝ => (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s) volume a t := fun f => by
            have := continuous_extIcc hab f
            exact (by fun_prop : Continuous fun s : ℝ =>
              (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s).intervalIntegrable a t
          rw [← intervalIntegral.integral_add (hi f₁) (hi f₂)]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * (extIcc hab f₁ s + extIcc hab f₂ s) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * (c * extIcc hab f s) = _
          ring }
      ((t - a) * (1 / 2) * Real.exp (2 * (b - a)))
      (fun f => by
        calc ‖∫ s in a..t, (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖ ≤
              ∫ s in a..t, ‖(V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ _s in a..t, (1 / 2) * Real.exp (2 * (b - a)) * ‖f‖ := by
                refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const fun s hs => ?_
                · have := continuous_extIcc hab f
                  exact (by fun_prop : Continuous fun s : ℝ =>
                    ‖(V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖).intervalIntegrable a t
                · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                  have h1 := hVb s ⟨hs.1, le_trans hs.2 ht.2⟩
                  have h2 : Real.exp (2 * (s - a)) ≤ Real.exp (2 * (b - a)) :=
                    Real.exp_le_exp.mpr (by linarith [hs.2, ht.2])
                  have h3 := norm_extIcc_le hab f s
                  gcongr
          _ = (t - a) * (1 / 2) * Real.exp (2 * (b - a)) * ‖f‖ := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  let L1 : (Icc a b →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ s in a..t, (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s
        map_add' := fun f₁ f₂ => by
          have hi : ∀ f : Icc a b →ᵇ ℂ, IntervalIntegrable
              (fun s : ℝ => (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s) volume a t := fun f => by
            have := continuous_extIcc hab f
            exact (by fun_prop : Continuous fun s : ℝ =>
              (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s).intervalIntegrable a t
          rw [← intervalIntegral.integral_add (hi f₁) (hi f₂)]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show (Real.exp (2 * (s - a)) : ℂ) * (extIcc hab f₁ s + extIcc hab f₂ s) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show (Real.exp (2 * (s - a)) : ℂ) * (c * extIcc hab f s) = _
          ring }
      ((t - a) * Real.exp (2 * (b - a)))
      (fun f => by
        calc ‖∫ s in a..t, (Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖ ≤
              ∫ s in a..t, ‖(Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ _s in a..t, Real.exp (2 * (b - a)) * ‖f‖ := by
                refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const fun s hs => ?_
                · have := continuous_extIcc hab f
                  exact (by fun_prop : Continuous fun s : ℝ =>
                    ‖(Real.exp (2 * (s - a)) : ℂ) * extIcc hab f s‖).intervalIntegrable a t
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                  have h2 : Real.exp (2 * (s - a)) ≤ Real.exp (2 * (b - a)) :=
                    Real.exp_le_exp.mpr (by linarith [hs.2, ht.2])
                  have h3 := norm_extIcc_le hab f s
                  gcongr
          _ = (t - a) * Real.exp (2 * (b - a)) * ‖f‖ := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have heq : (fun z => cmpU' hab V hVc hVb u₀ v₀ z t) =
      fun z => v₀ z + (L0 (cmpZ hab V hVc hVb u₀ v₀ z) +
        z ^ 2 * L1 (cmpZ hab V hVc hVb u₀ v₀ z)) := by
    funext z
    unfold cmpU' cmpU
    have hi0 : IntervalIntegrable (fun s : ℝ => (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s) volume a t := by
      have := continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z)
      exact (by fun_prop : Continuous fun s : ℝ =>
        (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s).intervalIntegrable a t
    have hi1 : IntervalIntegrable (fun s : ℝ => z ^ 2 * ((Real.exp (2 * (s - a)) : ℂ) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s)) volume a t := by
      have := continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z)
      exact (by fun_prop : Continuous fun s : ℝ =>
        z ^ 2 * ((Real.exp (2 * (s - a)) : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s)).intervalIntegrable a t
    congr 1
    change ∫ s in a..t, ((V s : ℂ) + z ^ 2) * ((Real.exp (2 * (s - a)) : ℂ) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s) =
      (∫ s in a..t, (V s : ℂ) * (Real.exp (2 * (s - a)) : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s) +
        z ^ 2 * ∫ s in a..t, (Real.exp (2 * (s - a)) : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ z) s
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi0 hi1]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [heq]
  have hZ := cmpZ_differentiableAt hab hVc hVb hℓ hu₀ hv₀
  have hL0 : DifferentiableAt ℂ (fun z => L0 (cmpZ hab V hVc hVb u₀ v₀ z)) ℓ :=
    L0.differentiableAt.comp ℓ hZ
  have hL1 : DifferentiableAt ℂ (fun z => L1 (cmpZ hab V hVc hVb u₀ v₀ z)) ℓ :=
    L1.differentiableAt.comp ℓ hZ
  exact hv₀.fun_add (hL0.fun_add ((differentiableAt_id.pow 2).fun_mul hL1))

/-- `cmpU` solves `u'' = (V + ℓ²) u` on `Icc a b` with `u(a) = u₀(ℓ)`, `u'(a) = v₀(ℓ)`. -/
theorem cmpU_spec {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) (u₀ v₀ : ℂ → ℂ) {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) :
    cmpU hab V hVc hVb u₀ v₀ ℓ a = u₀ ℓ ∧
      cmpU' hab V hVc hVb u₀ v₀ ℓ a = v₀ ℓ ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (cmpU hab V hVc hVb u₀ v₀ ℓ) (cmpU' hab V hVc hVb u₀ v₀ ℓ t) (Icc a b) t ∧
        HasDerivWithinAt (cmpU' hab V hVc hVb u₀ v₀ ℓ)
          (((V t : ℂ) + ℓ ^ 2) * cmpU hab V hVc hVb u₀ v₀ ℓ t) (Icc a b) t := by
  set u := cmpU hab V hVc hVb u₀ v₀ ℓ with hudef
  set u' := cmpU' hab V hVc hVb u₀ v₀ ℓ with hu'def
  let F : ℝ → ℂ := fun s => ((V s : ℂ) + ℓ ^ 2) * u s
  have huc : Continuous u := by
    unfold u cmpU
    have := continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ); fun_prop
  have hFc : Continuous F := by
    have : Continuous (fun s : ℝ => (V s : ℂ) + ℓ ^ 2) :=
      (Complex.continuous_ofReal.comp hVc).add continuous_const
    exact this.mul huc
  have hvol : ∀ t ∈ Icc a b,
      u t = u₀ ℓ + v₀ ℓ * ((t - a : ℝ) : ℂ) + ∫ s in a..t, ((t - s : ℝ) : ℂ) * F s := by
    intro t ht
    have hlt : ‖cmpOp hab V hVc hVb ℓ‖ < 1 :=
      lt_of_le_of_lt (norm_cmpOp_le hab hVc hVb hℓ) (by norm_num)
    have hfp := congrFun (congrArg DFunLike.coe
      (holoFixedPt_eq (L := cmpOp hab V hVc hVb) (b := cmpRHS u₀ v₀) hlt)) ⟨t, ht⟩
    change cmpZ hab V hVc hVb u₀ v₀ ℓ ⟨t, ht⟩ =
      (u₀ ℓ * (Real.exp (-2 * (t - a)) : ℂ) +
        v₀ ℓ * ((((t - a) * Real.exp (-2 * (t - a)) : ℝ) : ℂ))) +
      ((∫ s in a..t, ((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) * (V s : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s) +
        ℓ ^ 2 * ∫ s in a..t, ((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) * ((1 : ℝ) : ℂ) *
          extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s) at hfp
    have hmul := congrArg ((Real.exp (2 * (t - a)) : ℂ) * ·) hfp
    have hcancel : (Real.exp (2 * (t - a)) : ℂ) * (Real.exp (-2 * (t - a)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have hi1 : IntervalIntegrable (fun s : ℝ => ((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) *
        (V s : ℂ) * extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s) volume a t := by
      have := continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ)
      exact (by fun_prop : Continuous fun s : ℝ => ((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) *
        (V s : ℂ) * extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s).intervalIntegrable a t
    have hi2 : IntervalIntegrable (fun s : ℝ => ℓ ^ 2 * (((t - s : ℝ) : ℂ) *
        Real.exp (-2 * (t - s)) * ((1 : ℝ) : ℂ) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s)) volume a t := by
      have := continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ)
      exact (by fun_prop : Continuous fun s : ℝ => ℓ ^ 2 * (((t - s : ℝ) : ℂ) *
        Real.exp (-2 * (t - s)) * ((1 : ℝ) : ℂ) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s)).intervalIntegrable a t
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
      mul_add, mul_add, ← intervalIntegral.integral_const_mul] at hmul
    have hLHS : (Real.exp (2 * (t - a)) : ℂ) * cmpZ hab V hVc hVb u₀ v₀ ℓ ⟨t, ht⟩ = u t := by
      unfold u cmpU; rw [extIcc_eq hab _ ht]
    rw [hLHS] at hmul
    have hA : (Real.exp (2 * (t - a)) : ℂ) * (u₀ ℓ * (Real.exp (-2 * (t - a)) : ℂ)) = u₀ ℓ := by
      linear_combination u₀ ℓ * hcancel
    have hB : (Real.exp (2 * (t - a)) : ℂ) *
        (v₀ ℓ * ((((t - a) * Real.exp (-2 * (t - a)) : ℝ) : ℂ))) =
        v₀ ℓ * ((t - a : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]; linear_combination (v₀ ℓ * ((t - a : ℝ) : ℂ)) * hcancel
    have hInt : (∫ s in a..t, (Real.exp (2 * (t - a)) : ℂ) *
          (((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) * (V s : ℂ) *
              extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s +
            ℓ ^ 2 * (((t - s : ℝ) : ℂ) * Real.exp (-2 * (t - s)) * ((1 : ℝ) : ℂ) *
              extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s))) =
        ∫ s in a..t, ((t - s : ℝ) : ℂ) * F s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [F, u, cmpU, Complex.ofReal_one, mul_one]
      have hexp : (Real.exp (2 * (t - a)) : ℂ) * (Real.exp (-2 * (t - s)) : ℂ) =
          (Real.exp (2 * (s - a)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      linear_combination (((t - s : ℝ) : ℂ) * ((V s : ℂ) + ℓ ^ 2) *
        extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s) * hexp
    rw [hA, hB, hInt] at hmul
    exact hmul
  -- Check `∫_a^t (t - s) F(s) ds = ∫_a^t (∫_a^r F(s) ds) dr` by differentiating `r ↦ ∫_a^r (r - s) F(s) ds`
  have hdu : ∀ t : ℝ, HasDerivAt
      (fun r : ℝ => u₀ ℓ + v₀ ℓ * ((r - a : ℝ) : ℂ) + ∫ s in a..r, ((r - s : ℝ) : ℂ) * F s)
      (u' t) t := by
    intro t
    have hFc2 : Continuous fun s : ℝ => (s : ℂ) * F s := Complex.continuous_ofReal.mul hFc
    have hsplit : (fun r : ℝ => ∫ s in a..r, ((r - s : ℝ) : ℂ) * F s) =
        fun r : ℝ => (r : ℂ) * (∫ s in a..r, F s) - ∫ s in a..r, (s : ℂ) * F s := by
      funext r
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((hFc.intervalIntegrable a r).const_mul _) (hFc2.intervalIntegrable a r)]
      refine intervalIntegral.integral_congr fun s _ => by push_cast; ring
    have hd1 : HasDerivAt (fun r : ℝ => ∫ s in a..r, F s) (F t) t :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable a t)
        (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
    have hd2 : HasDerivAt (fun r : ℝ => ∫ s in a..r, (s : ℂ) * F s) ((t : ℂ) * F t) t :=
      intervalIntegral.integral_hasDerivAt_right (hFc2.intervalIntegrable a t)
        (hFc2.stronglyMeasurableAtFilter _ _) hFc2.continuousAt
    have hd_int : HasDerivAt (fun r : ℝ => ∫ s in a..r, ((r - s : ℝ) : ℂ) * F s)
        (∫ s in a..t, F s) t := by
      rw [hsplit]
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).fun_mul hd1).fun_sub hd2
      refine this.congr_deriv ?_; simp
    have hd_lin : HasDerivAt (fun r : ℝ => u₀ ℓ + v₀ ℓ * ((r - a : ℝ) : ℂ)) (v₀ ℓ) t := by
      have hr : HasDerivAt (fun r : ℝ => ((r - a : ℝ) : ℂ)) 1 t := by
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).sub_const a)
        exact hcomp.congr_deriv (by simp)
      simpa using (hr.const_mul (v₀ ℓ)).const_add (u₀ ℓ)
    exact (hd_lin.fun_add hd_int).congr_deriv (by rfl)
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have h := hvol a ⟨le_rfl, hab⟩; simpa using h
  · simp [u', cmpU']
  · exact (hdu t).hasDerivWithinAt.congr hvol (hvol t ht)
  · have hd' : HasDerivAt u' (F t) t := by
      have h1 : HasDerivAt (fun r : ℝ => ∫ s in a..r, F s) (F t) t :=
        intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable a t)
          (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
      exact h1.const_add (v₀ ℓ)
    exact hd'.hasDerivWithinAt

lemma cmpU_even {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ}
    (hu₀ : u₀ (-ℓ) = u₀ ℓ) (hv₀ : v₀ (-ℓ) = v₀ ℓ) (t : ℝ) :
    cmpU hab V hVc hVb u₀ v₀ (-ℓ) t = cmpU hab V hVc hVb u₀ v₀ ℓ t ∧
      cmpU' hab V hVc hVb u₀ v₀ (-ℓ) t = cmpU' hab V hVc hVb u₀ v₀ ℓ t := by
  have hZ : cmpZ hab V hVc hVb u₀ v₀ (-ℓ) = cmpZ hab V hVc hVb u₀ v₀ ℓ := by
    unfold cmpZ holoFixedPt cmpRHS
    rw [cmpOp_even hab hVc hVb, hu₀, hv₀]
  constructor
  · unfold cmpU; rw [hZ]
  · unfold cmpU' cmpU; rw [hv₀, neg_sq, hZ]

lemma cmpZ_conj {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    (hu₀ : u₀ (conj ℓ) = conj (u₀ ℓ)) (hv₀ : v₀ (conj ℓ) = conj (v₀ ℓ)) :
    cmpZ hab V hVc hVb u₀ v₀ (conj ℓ) = bcfConj (cmpZ hab V hVc hVb u₀ v₀ ℓ) := by
  have hℓc : ‖conj ℓ‖ ≤ 1 / 2 := by simpa using hℓ
  unfold cmpZ
  refine holoFixedPt_conj (lt_of_le_of_lt (norm_cmpOp_le hab hVc hVb hℓc) (by norm_num))
    (lt_of_le_of_lt (norm_cmpOp_le hab hVc hVb hℓ) (by norm_num))
    (cmpOp_conj hab hVc hVb ℓ) ?_
  ext x
  have hb0 : cmpBasis0 (a := a) (b := b) x = (Real.exp (-2 * ((x : ℝ) - a)) : ℂ) := rfl
  have hb1 : cmpBasis1 (a := a) (b := b) x =
      ((((x : ℝ) - a) * Real.exp (-2 * ((x : ℝ) - a)) : ℝ) : ℂ) := rfl
  have hL : cmpRHS (a := a) (b := b) u₀ v₀ (conj ℓ) x =
      u₀ (conj ℓ) * cmpBasis0 x + v₀ (conj ℓ) * cmpBasis1 x := rfl
  have hR : bcfConj (cmpRHS (a := a) (b := b) u₀ v₀ ℓ) x =
      conj (u₀ ℓ * cmpBasis0 x + v₀ ℓ * cmpBasis1 x) := rfl
  rw [hL, hR, hb0, hb1, hu₀, hv₀, map_add, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

lemma cmpU_conj {a b : ℝ} (hab : a ≤ b) {V : ℝ → ℝ} (hVc : Continuous V)
    (hVb : ∀ s ∈ Icc a b, |V s| ≤ 1 / 2) {u₀ v₀ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2)
    (hu₀ : u₀ (conj ℓ) = conj (u₀ ℓ)) (hv₀ : v₀ (conj ℓ) = conj (v₀ ℓ)) (t : ℝ) :
    cmpU hab V hVc hVb u₀ v₀ (conj ℓ) t = conj (cmpU hab V hVc hVb u₀ v₀ ℓ t) ∧
      cmpU' hab V hVc hVb u₀ v₀ (conj ℓ) t = conj (cmpU' hab V hVc hVb u₀ v₀ ℓ t) := by
  have hZ := cmpZ_conj hab hVc hVb hℓ hu₀ hv₀
  have hU : ∀ s : ℝ, cmpU hab V hVc hVb u₀ v₀ (conj ℓ) s =
      conj (cmpU hab V hVc hVb u₀ v₀ ℓ s) := fun s => by
    unfold cmpU; rw [hZ, extIcc_conj, map_mul, Complex.conj_ofReal]
  refine ⟨hU t, ?_⟩
  unfold cmpU'
  have hi : IntervalIntegrable (fun s : ℝ => ((V s : ℂ) + ℓ ^ 2) *
      cmpU hab V hVc hVb u₀ v₀ ℓ s) volume a t := by
    have hcont : Continuous (fun s : ℝ => ((V s : ℂ) + ℓ ^ 2) *
        ((Real.exp (2 * (s - a)) : ℂ) * extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ) s)) :=
      ((Complex.continuous_ofReal.comp hVc).add continuous_const).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).mul
          (continuous_extIcc hab (cmpZ hab V hVc hVb u₀ v₀ ℓ)))
    exact hcont.intervalIntegrable a t
  rw [map_add, ← hv₀, conj_intervalIntegral hi]
  refine congrArg (v₀ (conj ℓ) + ·) (intervalIntegral.integral_congr fun s _ => ?_)
  rw [hU s, map_mul, map_add, Complex.conj_ofReal, map_pow]

end CompactIVP

end ThermoBlowup.InnerCount
