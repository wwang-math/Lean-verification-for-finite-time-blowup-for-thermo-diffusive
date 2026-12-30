/-
Copyright (c) 2026. All rights reserved.

# The weak and central circles of the pocket outer coefficient

(`pocketv4:outer`, equations `pocketv4:weakcircle` and `pocketv4:centralcircle`.)

From the representation `c_out(2ab) = (1 + c_*(1 + bℰ)(1 + ε₁))/(bℰ(1 + ε₂))`
(`pocket_outer_formula`), Rouché's theorem in its logarithmic-derivative form
(`rouche_logDeriv`) compares `c_out` on the weak circle `|z - z₀| = r|z₀|`,
`z₀ = -(2a/ℰ)(1 + c_*⁻¹)`, with `c_*(z - z₀)/z` (winding one), and on the central circle
`|z| = 2aN₀/ℰ` with `2a/(ℰz)` (winding minus one).
-/
import ThermoBlowup.PocketFormula
import ThermoBlowup.RootCount

open Real Set Filter Topology Metric MeasureTheory Complex

namespace ThermoBlowup

/-- `∮ g'/g = 2πi` for `g(z) = κ(z - p)/z` on a circle around `p` that does not enclose `0`. -/
theorem integral_logDeriv_linfrac {κ p c : ℂ} {R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0)
    (hp : p ∈ ball c R) (h0 : (0 : ℂ) ∉ closedBall c R) :
    (∮ z in C(c, R), deriv (fun z => κ * (z - p) / z) z / (κ * (z - p) / z)) = 2 * π * I := by
  have hz0 : ∀ z ∈ closedBall c R, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hderiv : ∀ z : ℂ, z ≠ 0 → deriv (fun z => κ * (z - p) / z) z = κ * p / z ^ 2 := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => κ * (z - p)) (κ * 1) z :=
      ((hasDerivAt_id' z).sub_const p).const_mul κ
    have h2 : HasDerivAt (fun z => κ * (z - p) / z) ((κ * 1 * z - κ * (z - p) * 1) / z ^ 2) z :=
      h1.div (hasDerivAt_id' z) hz
    rw [h2.deriv]
    field_simp
    ring
  have hp' : ∀ z ∈ sphere c R, z - p ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h; rw [h] at hz
    exact (ne_of_lt (mem_ball.mp hp)) (mem_sphere.mp hz)
  have heq : EqOn (fun z => deriv (fun z => κ * (z - p) / z) z / (κ * (z - p) / z))
      (fun z => (z - p)⁻¹ - (z - 0)⁻¹) (sphere c R) := by
    intro z hz
    have hz' : z ≠ 0 := hz0 z (sphere_subset_closedBall hz)
    have hzp := hp' z hz
    simp only
    rw [hderiv z hz', sub_zero]
    field_simp
    ring
  rw [circleIntegral.integral_congr hR.le heq]
  have hi1 : CircleIntegrable (fun z => (z - p)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le
      ((by fun_prop : Continuous fun z : ℂ => z - p).continuousOn.inv₀ hp')
  have hq' : ∀ z ∈ closedBall c R, z - 0 ≠ 0 := fun z hz => by rw [sub_zero]; exact hz0 z hz
  have hi2 : CircleIntegrable (fun z => (z - 0)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le
      ((by fun_prop : Continuous fun z : ℂ => z - 0).continuousOn.inv₀
        fun z hz => hq' z (sphere_subset_closedBall hz))
  rw [circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_sub_inv_of_mem_ball hp]
  have h0' : (∮ z in C(c, R), (z - 0)⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      countable_empty ((by fun_prop : Continuous fun z : ℂ => z - 0).continuousOn.inv₀ hq')
      (fun z hz => ?_)
    exact ((differentiableAt_id.sub_const 0).inv (hq' z (ball_subset_closedBall hz.1)))
  rw [h0', sub_zero]

/-- `∮ g'/g = -2πi` for `g(z) = κ/z` on a circle around `0`. -/
theorem integral_logDeriv_const_div {κ : ℂ} {R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) :
    (∮ z in C(0, R), deriv (fun z => κ / z) z / (κ / z)) = -(2 * π * I) := by
  have heq : EqOn (fun z => deriv (fun z => κ / z) z / (κ / z)) (fun z => (-1) * (z - 0)⁻¹)
      (sphere 0 R) := by
    intro z hz
    have hz' : z ≠ 0 := by
      intro h; rw [h, mem_sphere, dist_self] at hz; exact hR.ne' hz.symm
    simp only
    have h2 : HasDerivAt (fun z => κ / z) ((0 * z - κ * 1) / z ^ 2) z :=
      (hasDerivAt_const z κ).div (hasDerivAt_id' z) hz'
    rw [h2.deriv, sub_zero]
    field_simp
    ring
  rw [circleIntegral.integral_congr hR.le heq, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR)]
  ring

/-- **A perturbed ratio**: if `‖ε‖ ≤ 1/8` and `‖X‖ ≤ ‖R₀‖/8`, then
`‖(R₀ + X)/(β(1 + ε)) - R₀/β‖ < ‖R₀/β‖/2`. -/
lemma ratio_perturb {R₀ X β ε : ℂ} (hβ : β ≠ 0) (hR₀ : R₀ ≠ 0) (hε : ‖ε‖ ≤ 1 / 8)
    (hX : ‖X‖ ≤ ‖R₀‖ / 8) :
    ‖(R₀ + X) / (β * (1 + ε)) - R₀ / β‖ < ‖R₀ / β‖ / 2 := by
  have hD : (7 : ℝ) / 8 ≤ ‖1 + ε‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-ε)
    rw [sub_neg_eq_add, norm_neg, norm_one] at h
    linarith
  have hD0 : (1 : ℂ) + ε ≠ 0 := by
    intro h; rw [h, norm_zero] at hD; linarith
  have e : (R₀ + X) / (β * (1 + ε)) - R₀ / β = (X - R₀ * ε) / (β * (1 + ε)) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, norm_div]
  have hβp : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hRp : 0 < ‖R₀‖ := norm_pos_iff.mpr hR₀
  have hnum : ‖X - R₀ * ε‖ ≤ ‖R₀‖ / 4 := by
    calc ‖X - R₀ * ε‖ ≤ ‖X‖ + ‖R₀ * ε‖ := norm_sub_le _ _
      _ = ‖X‖ + ‖R₀‖ * ‖ε‖ := by rw [norm_mul]
      _ ≤ ‖R₀‖ / 8 + ‖R₀‖ * (1 / 8) := add_le_add hX (mul_le_mul_of_nonneg_left hε hRp.le)
      _ = ‖R₀‖ / 4 := by ring
  rw [div_lt_iff₀ (by positivity)]
  calc ‖X - R₀ * ε‖ ≤ ‖R₀‖ / 4 := hnum
    _ < ‖R₀‖ * (7 / 16) := by linarith
    _ = ‖R₀‖ / ‖β‖ / 2 * (‖β‖ * (7 / 8)) := by field_simp; ring
    _ ≤ ‖R₀‖ / ‖β‖ / 2 * (‖β‖ * ‖1 + ε‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hβp.le) (by positivity)

/-- The centre `z₀ = -(2a/ℰ_a)(1 + c_*⁻¹)` of the weak circle. -/
noncomputable def pocketZ0 (a ν : ℝ) : ℂ :=
  ((-(2 * a / kumG (a / 2)) * (1 + a ^ 2 / (2 * (1 - ν))) : ℝ) : ℂ)

lemma kumG_half_lower {a : ℝ} (haS : 2 * kumS ≤ a) :
    kumG kumS * Real.exp (-(kumS / 2)) * Real.exp (a / 4) ≤ kumG (a / 2) := by
  have hS := kumS_ge
  have h := kumG_growth (le_refl kumS) (show kumS ≤ a / 2 by linarith)
  calc kumG kumS * Real.exp (-(kumS / 2)) * Real.exp (a / 4) =
      kumG kumS * Real.exp ((a / 2 - kumS) / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ kumG (a / 2) := h

/-- `1 + c_*(1 + bℰ) = (c_*ℰ/(2a))(z - z₀)` for `b = z/(2a)`, `z₀ = -(2a/ℰ)(1 + t)`,
`c_*t = 1`. -/
lemma pocket_R0_identity {a E cs t : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) (hcst : cs * t = 1) (z : ℂ) :
    (1 : ℂ) + cs * (1 + z / (2 * a) * E) =
      ((cs * E / (2 * a) : ℝ) : ℂ) * (z - ((-(2 * a / E) * (1 + t) : ℝ) : ℂ)) := by
  have k : cs * E / (2 * a) * (2 * a / E * (1 + t)) = cs + 1 := by
    rw [show cs * E / (2 * a) * (2 * a / E * (1 + t)) = cs * (1 + t) by field_simp]
    linear_combination hcst
  have kc : ((cs * E / (2 * a) : ℝ) : ℂ) * ((2 * a / E * (1 + t) : ℝ) : ℂ) = (cs : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, k]; push_cast; ring
  have kz : ((cs * E / (2 * a) : ℝ) : ℂ) * z = cs * (z / (2 * a) * E) := by
    push_cast; ring
  calc (1 : ℂ) + cs * (1 + z / (2 * a) * E) = cs * (z / (2 * a) * E) + ((cs : ℂ) + 1) := by ring
    _ = ((cs * E / (2 * a) : ℝ) : ℂ) * z +
        ((cs * E / (2 * a) : ℝ) : ℂ) * ((2 * a / E * (1 + t) : ℝ) : ℂ) := by rw [kz, kc]
    _ = _ := by push_cast; ring

lemma pocket_g_identity {a E cs : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) {z w : ℂ} (hz : z ≠ 0) :
    ((cs * E / (2 * a) : ℝ) : ℂ) * w / (z / (2 * a) * E) = (cs : ℂ) * w / z := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  push_cast
  field_simp

lemma pocket_inv_identity {a E : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (1 : ℂ) / (z / (2 * a) * E) = ((2 * a / E : ℝ) : ℂ) / z := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  push_cast
  field_simp

lemma pocket_R0_identity' {a E cs t q : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) (hq : q = 2 * a / E)
    (hcst : cs * t = 1) (z : ℂ) :
    (1 : ℂ) + cs * (1 + z / (2 * a) * E) =
      ((cs * E / (2 * a) : ℝ) : ℂ) * (z - ((-q * (1 + t) : ℝ) : ℂ)) := by
  subst hq; exact pocket_R0_identity ha hE hcst z

set_option maxHeartbeats 1600000 in
/-- **Lemma `pocketv4:outer`, equations `(pocketv4:weakcircle)` and `(pocketv4:centralcircle)`.**
For `1/2 ≤ ν < 1`, `N₀ ≥ 4` and `0 < r ≤ 1/4` there is `A` such that for `a ≥ A` and every shift
`0 ≤ μ ≤ 4/ℰ_a` (`ℰ_a = G(a/2)`): on the weak circle `|z - z₀| = r|z₀|`,
`z₀ = -(2a/ℰ_a)(1 + c_*⁻¹)`, `c_ra⁻² ≤ |c_out(z)| ≤ a⁻²` (`c_r = (1 - ν)r/(1 + r)`) and
`∮ c_out'/c_out = 2πi` (winding one); on the central circle `|z| = 2aN₀/ℰ_a`,
`|c_out(z)bℰ_a - 1| < 1/2` (`b = z/(2a)`) and `∮ c_out'/c_out = -2πi` (winding minus one);
`c_out` is holomorphic on an open set containing both circles. -/
theorem pocket_windings {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ r : ℝ} (hN₀ : 4 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 →
      (∀ z ∈ sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖),
          (1 - ν) * r / ((1 + r) * a ^ 2) ≤ ‖cOut a ν μ z‖) ∧
      (∮ z in C(pocketZ0 a ν, r * ‖pocketZ0 a ν‖), deriv (cOut a ν μ) z / cOut a ν μ z) =
        2 * π * I ∧
      (∀ z ∈ sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)),
        ‖cOut a ν μ z * (z / (2 * a) * kumG (a / 2)) - 1‖ < 1 / 2) ∧
      (∮ z in C(0, 2 * a * N₀ / kumG (a / 2)), deriv (cOut a ν μ) z / cOut a ν μ z) =
        -(2 * π * I) ∧
      (∀ z ∈ sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖), ‖cOut a ν μ z‖ ≤ 1 / a ^ 2) ∧
      (∃ V : Set ℂ, IsOpen V ∧ sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) ⊆ V ∧
        sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆ V ∧ DifferentiableOn ℂ (cOut a ν μ) V) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  obtain ⟨A₀, C, hA₀, hC, hform⟩ := pocket_outer_formula hν1 hν2
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_pow_mul_exp_le 4
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < kumG kumS * Real.exp (-(kumS / 2)) / (8 * C)))
  refine ⟨max (max A₀ A₁) (max (max 200 (2 * kumS)) (max (24 * C / r) (16 * (1 + N₀) * (1 + C)))),
    ?_⟩
  intro a ha μ hμ0 hμE
  have haA₀ : A₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have hamid : max (max 200 (2 * kumS)) (max (24 * C / r) (16 * (1 + N₀) * (1 + C))) ≤ a :=
    le_trans (le_max_right _ _) ha
  have ha200 : 200 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hamid
  have haS : 2 * kumS ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hamid
  have haC : 24 * C / r ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hamid
  have haN : 16 * (1 + N₀) * (1 + C) ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hamid
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  -- `|ε₂| ≤ 1/8`
  have hε₂s : C * a ^ 3 * Real.log a / kumG (a / 2) ≤ 1 / 8 := by
    have hE := kumG_half_lower haS
    have hlog : Real.log a ≤ a := by have := Real.log_le_sub_one_of_pos ha0; linarith
    have h1 : C * a ^ 3 * Real.log a ≤ C * a ^ 4 := by
      have : a ^ 3 * Real.log a ≤ a ^ 3 * a := mul_le_mul_of_nonneg_left hlog (by positivity)
      calc C * a ^ 3 * Real.log a = C * (a ^ 3 * Real.log a) := by ring
        _ ≤ C * (a ^ 3 * a) := mul_le_mul_of_nonneg_left this hC.le
        _ = C * a ^ 4 := by ring
    have h4 := pow_le_mul_exp_of (hA₁ a haA₁)
    rw [show (1 : ℝ) / 4 * a = a / 4 by ring] at h4
    have h5 : C * a ^ 4 ≤ kumG kumS * Real.exp (-(kumS / 2)) / 8 * Real.exp (a / 4) := by
      calc C * a ^ 4 ≤ C * (kumG kumS * Real.exp (-(kumS / 2)) / (8 * C) * Real.exp (a / 4)) :=
            mul_le_mul_of_nonneg_left h4 hC.le
        _ = (C / C) * (kumG kumS * Real.exp (-(kumS / 2)) / 8 * Real.exp (a / 4)) := by ring
        _ = kumG kumS * Real.exp (-(kumS / 2)) / 8 * Real.exp (a / 4) := by
            rw [div_self hC.ne', one_mul]
    rw [div_le_iff₀ hEp]
    linarith
  -- abbreviations
  set E := kumG (a / 2) with hE
  set q := 2 * a / E with hq
  set t := a ^ 2 / (2 * (1 - ν)) with ht
  set cs := 2 * (1 - ν) / a ^ 2 with hcs
  have hane : a ≠ 0 := ha0.ne'
  have hEne : E ≠ 0 := hEp.ne'
  have hνne : 1 - ν ≠ 0 := h1ν.ne'
  have hq0 : 0 < q := by positivity
  have ht0 : 0 < t := by positivity
  have hcs0 : 0 < cs := by positivity
  have hcst : cs * t = 1 := by rw [hcs, ht]; field_simp
  have hEq : E / (2 * a) * q = 1 := by rw [hq]; field_simp
  have hta : a ^ 2 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 2 * (1 - ν) ≤ 1 by linarith) (sq_nonneg a)
    linarith
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have hcs4 : cs ≤ 1 / 4 := by
    rw [hcs, div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ a ^ 2 := by nlinarith
    linarith
  -- the open annulus `2q < |z| < 4tq`
  set U : Set ℂ := {z | 2 * q < ‖z‖} ∩ {z | ‖z‖ < 4 * t * q} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hnβ : ∀ z : ℂ, ‖z / (2 * a) * E‖ = ‖z‖ / q := by
    intro z
    have h2a : ‖(2 : ℂ) * a‖ = 2 * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
    rw [norm_mul, norm_div, h2a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEp, hq,
      div_div_eq_mul_div]
    ring
  -- the representation at the points of `U`
  have hat : ∀ z ∈ U, DifferentiableAt ℂ (cOut a ν μ) z ∧ z ≠ 0 ∧
      ‖pocketEps1 a ν μ (z / (2 * a))‖ ≤ C / a ∧ ‖pocketEps2 a (z / (2 * a))‖ ≤ 1 / 8 ∧
      cOut a ν μ z = (1 + (cs : ℂ) * (1 + z / (2 * a) * E) * (1 + pocketEps1 a ν μ (z / (2 * a)))) /
        (z / (2 * a) * E * (1 + pocketEps2 a (z / (2 * a)))) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    simp only [Set.mem_setOf_eq] at hz1 hz2
    have hzpos : 0 < ‖z‖ := lt_trans (by positivity) hz1
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
    have hnb : ‖z / (2 * a)‖ * E = ‖z‖ / q := by
      rw [← hnβ z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEp]
    have hbE1 : 2 ≤ ‖z / (2 * a)‖ * E := by
      rw [hnb, le_div_iff₀ hq0]; linarith
    have hbE2 : ‖z / (2 * a)‖ * E ≤ 2 * a ^ 2 / (1 - ν) := by
      rw [hnb, div_le_iff₀ hq0]
      have : 2 * a ^ 2 / (1 - ν) = 4 * t := by rw [ht]; field_simp; ring
      rw [this]; linarith
    have hμ2 : μ ≤ 2 * ‖z / (2 * a)‖ := by
      have k : μ * E ≤ 2 * ‖z / (2 * a)‖ * E := by linarith
      exact le_of_mul_le_mul_right k hEp
    obtain ⟨⟨h1, h2, h3, h4, -⟩, hε₁, hε₂, hrep⟩ :=
      hform a haA₀ (z / (2 * a)) μ hbE1 hbE2 hμ0 hμ2
    have hzb : 2 * (a : ℂ) * (z / (2 * a)) = z := by
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast hane
      field_simp
    rw [hzb] at h1 h2 h3 h4 hrep
    rw [← hE] at hε₂ hrep
    refine ⟨cOut_differentiableAt (μ := μ) ha200 hν0 h3 h2 h1 h4, hz0, hε₁, hε₂.trans hε₂s, ?_⟩
    rw [hrep, hcs]
  have hgdiff : ∀ κ w : ℂ, DifferentiableOn ℂ (fun z : ℂ => κ * (z - w) / z) U := by
    intro κ w z hz
    exact (((differentiableAt_id.sub_const w).const_mul κ).div differentiableAt_id
      (hat z hz).2.1).differentiableWithinAt
  have hfdiff : DifferentiableOn ℂ (cOut a ν μ) U := fun z hz => (hat z hz).1.differentiableWithinAt
  have hCa : C / a ≤ r / 24 := by
    rw [div_le_iff₀ ha0]; rw [div_le_iff₀ hr0] at haC; linarith
  -- the weak circle
  have hz₀ : pocketZ0 a ν = ((-q * (1 + t) : ℝ) : ℂ) := by
    unfold pocketZ0; rw [← hE, ← hq, ← ht]
  have hz₀n : ‖pocketZ0 a ν‖ = q * (1 + t) := by
    have hpos : 0 < q * (1 + t) := by positivity
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hρ0 : 0 < r * ‖pocketZ0 a ν‖ := by rw [hz₀n]; positivity
  have hweak : ∀ z ∈ sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖),
      ‖cOut a ν μ z - (cs : ℂ) * (z - pocketZ0 a ν) / z‖ <
        ‖(cs : ℂ) * (z - pocketZ0 a ν) / z‖ / 2 ∧
      r * cs / (1 + r) ≤ ‖(cs : ℂ) * (z - pocketZ0 a ν) / z‖ ∧ z ∈ U := by
    intro z hz
    have hd : ‖z - pocketZ0 a ν‖ = r * (q * (1 + t)) := by
      rw [← dist_eq_norm, mem_sphere.mp hz, hz₀n]
    have k1 := norm_sub_norm_le z (pocketZ0 a ν)
    have k2 := norm_sub_norm_le (pocketZ0 a ν) z
    rw [norm_sub_rev] at k2
    rw [hd, hz₀n] at k1 k2
    have hzU : z ∈ U := by
      refine ⟨?_, ?_⟩
      · show 2 * q < ‖z‖
        have h3 : 2 < (1 - r) * (1 + t) := by
          have : (3 / 4) * (1 + t) ≤ (1 - r) * (1 + t) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          nlinarith
        have := mul_lt_mul_of_pos_left h3 hq0
        nlinarith
      · show ‖z‖ < 4 * t * q
        have h3 : (1 + r) * (1 + t) < 4 * t := by
          have : (1 + r) * (1 + t) ≤ (5 / 4) * (1 + t) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          nlinarith
        have := mul_lt_mul_of_pos_left h3 hq0
        nlinarith
    obtain ⟨-, hz0, hε₁, hε₂, hrep⟩ := hat z hzU
    set β : ℂ := z / (2 * a) * E with hβ
    set R₀ : ℂ := 1 + (cs : ℂ) * (1 + β) with hR₀
    set X : ℂ := (cs : ℂ) * (1 + β) * pocketEps1 a ν μ (z / (2 * a)) with hX
    have hβn : ‖β‖ = ‖z‖ / q := hnβ z
    have hβpos : 0 < ‖β‖ := by rw [hβn]; exact div_pos (norm_pos_iff.mpr hz0) hq0
    have hβ0 : β ≠ 0 := norm_pos_iff.mp hβpos
    have hβle : ‖β‖ ≤ (1 + r) * (1 + t) := by
      rw [hβn, div_le_iff₀ hq0]; nlinarith
    have hR₀id : R₀ = ((cs * E / (2 * a) : ℝ) : ℂ) * (z - pocketZ0 a ν) := by
      rw [hR₀, hβ, hz₀]; exact pocket_R0_identity' hane hEne hq hcst z
    have hR₀n : ‖R₀‖ = r * (1 + cs) := by
      rw [hR₀id, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hd]
      calc cs * E / (2 * a) * (r * (q * (1 + t))) = r * (cs + cs * t) * (E / (2 * a) * q) := by
            ring
        _ = r * (1 + cs) := by rw [hEq, hcst]; ring
    have hR₀0 : R₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hR₀n; nlinarith
    have hgz : (cs : ℂ) * (z - pocketZ0 a ν) / z = R₀ / β := by
      rw [hR₀id, hβ, pocket_g_identity hane hEne hz0]
    have hXb : ‖X‖ ≤ ‖R₀‖ / 8 := by
      have h1β : ‖1 + β‖ ≤ 1 + (1 + r) * (1 + t) := by
        calc ‖1 + β‖ ≤ ‖(1 : ℂ)‖ + ‖β‖ := norm_add_le _ _
          _ ≤ 1 + (1 + r) * (1 + t) := by rw [norm_one]; linarith
      have e1 : cs * r * t = r := by rw [mul_right_comm, hcst, one_mul]
      have e2 : cs * r ≤ 1 / 4 * (1 / 4) := mul_le_mul hcs4 hr hr0.le (by norm_num)
      have hcsb : cs * (1 + (1 + r) * (1 + t)) ≤ 2 := by
        have expand : cs * (1 + (1 + r) * (1 + t)) = 2 * cs + cs * r + cs * t + cs * r * t := by
          ring
        rw [expand, hcst, e1]; linarith
      have hε₁0 : 0 ≤ ‖pocketEps1 a ν μ (z / (2 * a))‖ := norm_nonneg _
      calc ‖X‖ = cs * ‖1 + β‖ * ‖pocketEps1 a ν μ (z / (2 * a))‖ := by
            rw [hX, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs0]
        _ ≤ cs * (1 + (1 + r) * (1 + t)) * (C / a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1β hcs0.le) hε₁ hε₁0 (by positivity)
        _ ≤ 2 * (r / 24) := mul_le_mul hcsb hCa (by positivity) (by norm_num)
        _ ≤ ‖R₀‖ / 8 := by rw [hR₀n]; have := mul_pos hr0 hcs0; linarith
    have hfz : cOut a ν μ z = (R₀ + X) / (β * (1 + pocketEps2 a (z / (2 * a)))) := by
      rw [hrep, hR₀, hX, hβ]; ring
    have hmain := ratio_perturb hβ0 hR₀0 hε₂ hXb
    rw [← hfz, ← hgz] at hmain
    refine ⟨hmain, ?_, hzU⟩
    rw [hgz, norm_div, hR₀n, div_le_div_iff₀ (by positivity) hβpos]
    have k3 : cs * ‖β‖ ≤ (1 + r) * (cs + 1) := by
      calc cs * ‖β‖ ≤ cs * ((1 + r) * (1 + t)) := mul_le_mul_of_nonneg_left hβle hcs0.le
        _ = (1 + r) * (cs + cs * t) := by ring
        _ = (1 + r) * (cs + 1) := by rw [hcst]
    have := mul_le_mul_of_nonneg_left k3 hr0.le
    nlinarith
  have hcs_eq : r * cs / (1 + r) / 2 = (1 - ν) * r / ((1 + r) * a ^ 2) := by
    rw [hcs]; field_simp
  -- the central circle
  have hR2 : 2 * a * N₀ / E = q * N₀ := by rw [hq]; ring
  have hN0pos : 0 < N₀ := by linarith
  have hcs1 : cs * (1 + N₀) * (1 + C / a) ≤ 1 / 8 := by
    have hCa1 : C / a ≤ C := div_le_self hC.le ha1
    have hcsa : cs * a ^ 2 = 2 * (1 - ν) := by rw [hcs]; field_simp
    have k1 : cs * (1 + N₀) * (1 + C / a) ≤ cs * ((1 + N₀) * (1 + C)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hcs0.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : cs * ((1 + N₀) * (1 + C)) ≤ cs * (a / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) hcs0.le
    have k3 : cs * a ≤ cs * a ^ 2 := mul_le_mul_of_nonneg_left ha2 hcs0.le
    linarith
  have hcentral : ∀ z ∈ sphere (0 : ℂ) (2 * a * N₀ / E),
      ‖cOut a ν μ z - ((2 * a / E : ℝ) : ℂ) / z‖ < ‖((2 * a / E : ℝ) : ℂ) / z‖ / 2 ∧
      ‖cOut a ν μ z * (z / (2 * a) * E) - 1‖ < 1 / 2 ∧ z ∈ U ∧ z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = q * N₀ := by rw [mem_sphere_zero_iff_norm.mp hz, hR2]
    have hN4t : N₀ < 4 * t := by nlinarith
    have hzU : z ∈ U := by
      refine ⟨?_, ?_⟩
      · show 2 * q < ‖z‖
        rw [hzn]
        have := mul_lt_mul_of_pos_left (show (2 : ℝ) < N₀ by linarith) hq0
        linarith
      · show ‖z‖ < 4 * t * q
        rw [hzn]
        have := mul_lt_mul_of_pos_left hN4t hq0
        linarith
    obtain ⟨-, hz0, hε₁, hε₂, hrep⟩ := hat z hzU
    set β : ℂ := z / (2 * a) * E with hβ
    set X : ℂ := (cs : ℂ) * (1 + β) * (1 + pocketEps1 a ν μ (z / (2 * a))) with hX
    have hβn : ‖β‖ = N₀ := by rw [hnβ z, hzn]; field_simp
    have hβ0 : β ≠ 0 := by intro h; rw [h, norm_zero] at hβn; linarith
    have hXb : ‖X‖ ≤ ‖(1 : ℂ)‖ / 8 := by
      rw [norm_one]
      have hb1 : ‖1 + β‖ ≤ 1 + N₀ := by
        calc ‖1 + β‖ ≤ ‖(1 : ℂ)‖ + ‖β‖ := norm_add_le _ _
          _ = 1 + N₀ := by rw [norm_one, hβn]
      have hb2 : ‖1 + pocketEps1 a ν μ (z / (2 * a))‖ ≤ 1 + C / a := by
        calc ‖1 + pocketEps1 a ν μ (z / (2 * a))‖ ≤
            ‖(1 : ℂ)‖ + ‖pocketEps1 a ν μ (z / (2 * a))‖ := norm_add_le _ _
          _ ≤ 1 + C / a := by rw [norm_one]; linarith
      calc ‖X‖ = cs * ‖1 + β‖ * ‖1 + pocketEps1 a ν μ (z / (2 * a))‖ := by
            rw [hX, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs0]
        _ ≤ cs * (1 + N₀) * (1 + C / a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 hcs0.le) hb2 (norm_nonneg _)
              (by positivity)
        _ ≤ 1 / 8 := hcs1
    have hfz : cOut a ν μ z = (1 + X) / (β * (1 + pocketEps2 a (z / (2 * a)))) := by
      rw [hrep, hX, hβ]
    have hmain := ratio_perturb hβ0 one_ne_zero hε₂ hXb
    rw [← hfz] at hmain
    have hgz : ((2 * a / E : ℝ) : ℂ) / z = 1 / β := by
      rw [hβ, pocket_inv_identity hane hEne hz0]
    have hmain' := hmain
    rw [← hgz] at hmain'
    refine ⟨hmain', ?_, hzU, hz0⟩
    have e : cOut a ν μ z * β - 1 = β * (cOut a ν μ z - 1 / β) := by
      rw [mul_sub, mul_one_div_cancel hβ0]; ring
    rw [e, norm_mul, hβn]
    rw [norm_div, norm_one, hβn] at hmain
    calc N₀ * ‖cOut a ν μ z - 1 / β‖ < N₀ * (1 / N₀ / 2) := mul_lt_mul_of_pos_left hmain hN0pos
      _ = 1 / 2 := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨U, hUo, fun z hz => (hweak z hz).2.2,
    fun z hz => (hcentral z hz).2.2.1, hfdiff⟩⟩
  · -- the lower bound on the weak circle
    intro z hz
    obtain ⟨hmain, hglow, -⟩ := hweak z hz
    have h := norm_sub_norm_le ((cs : ℂ) * (z - pocketZ0 a ν) / z) (cOut a ν μ z)
    rw [norm_sub_rev] at h
    rw [← hcs_eq]
    linarith
  · -- the winding on the weak circle
    have hsU : sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) ⊆ U := fun z hz => (hweak z hz).2.2
    rw [rouche_logDeriv hρ0 hUo hsU hfdiff (hgdiff (cs : ℂ) (pocketZ0 a ν)) (fun z hz => by
      obtain ⟨hmain, hglow, -⟩ := hweak z hz
      have : 0 < ‖(cs : ℂ) * (z - pocketZ0 a ν) / z‖ := lt_of_lt_of_le (by positivity) hglow
      linarith)]
    refine integral_logDeriv_linfrac hρ0 (by exact_mod_cast hcs0.ne') (mem_ball_self hρ0) ?_
    intro h
    rw [mem_closedBall, dist_comm, dist_eq_norm, sub_zero, hz₀n] at h
    have hp : 0 < q * (1 + t) := by positivity
    have : r * (q * (1 + t)) ≤ 1 / 4 * (q * (1 + t)) := mul_le_mul_of_nonneg_right hr hp.le
    linarith
  · -- the central circle
    intro z hz
    exact (hcentral z hz).2.1
  · -- the winding on the central circle
    have hRpos : 0 < 2 * a * N₀ / E := by rw [hR2]; positivity
    have hsU : sphere (0 : ℂ) (2 * a * N₀ / E) ⊆ U := fun z hz => (hcentral z hz).2.2.1
    have hκ : ((2 * a / E : ℝ) : ℂ) ≠ 0 := by
      have : 2 * a / E ≠ 0 := by positivity
      exact_mod_cast this
    have hgd : DifferentiableOn ℂ (fun z : ℂ => ((2 * a / E : ℝ) : ℂ) / z) U := by
      intro z hz
      exact ((differentiableAt_const _).div differentiableAt_id
        (hat z hz).2.1).differentiableWithinAt
    rw [rouche_logDeriv hRpos hUo hsU hfdiff hgd (fun z hz => by
      obtain ⟨hmain, -, -, hz0⟩ := hcentral z hz
      have : 0 < ‖((2 * a / E : ℝ) : ℂ) / z‖ := by
        rw [norm_div]; exact div_pos (norm_pos_iff.mpr hκ) (norm_pos_iff.mpr hz0)
      linarith)]
    exact integral_logDeriv_const_div hRpos hκ
  · -- the upper bound on the weak circle: `|c_out| < (3/2)c_*r/(1 - r) ≤ c_*/2 ≤ a⁻²`
    intro z hz
    obtain ⟨hmain, -, -⟩ := hweak z hz
    have hd : ‖z - pocketZ0 a ν‖ = r * (q * (1 + t)) := by
      rw [← dist_eq_norm, mem_sphere.mp hz, hz₀n]
    have k2 := norm_sub_norm_le (pocketZ0 a ν) z
    rw [norm_sub_rev, hd, hz₀n] at k2
    have hp : 0 < q * (1 + t) := by positivity
    have hzlow : (3 / 4) * (q * (1 + t)) ≤ ‖z‖ := by
      have : r * (q * (1 + t)) ≤ 1 / 4 * (q * (1 + t)) := mul_le_mul_of_nonneg_right hr hp.le
      linarith
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlow
    have hg : ‖(cs : ℂ) * (z - pocketZ0 a ν) / z‖ ≤ cs / 3 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs0, hd,
        div_le_iff₀ hzpos]
      have : cs * (r * (q * (1 + t))) ≤ cs * (1 / 4 * (q * (1 + t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hp.le) hcs0.le
      nlinarith
    have h1 := norm_le_insert' (cOut a ν μ z) ((cs : ℂ) * (z - pocketZ0 a ν) / z)
    have hcsa : cs ≤ 1 / a ^ 2 := by
      rw [hcs, div_le_div_iff_of_pos_right (by positivity)]; linarith
    calc ‖cOut a ν μ z‖ ≤ ‖(cs : ℂ) * (z - pocketZ0 a ν) / z‖ +
          ‖cOut a ν μ z - (cs : ℂ) * (z - pocketZ0 a ν) / z‖ := by
          have := norm_sub_norm_le (cOut a ν μ z) ((cs : ℂ) * (z - pocketZ0 a ν) / z)
          linarith
      _ ≤ cs / 3 + cs / 3 / 2 := by linarith
      _ ≤ 1 / a ^ 2 := by linarith

lemma pkEps1_differentiableAt {a ν E F₁ : ℝ} {X₁ Xν : ℂ → ℂ} {b : ℂ}
    (hX₁ : DifferentiableAt ℂ X₁ b) (hXν : DifferentiableAt ℂ Xν b)
    (hc1 : ((a * F₁ / E : ℝ) : ℂ) ≠ 0)
    (hc2 : ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * E) ≠ 0) :
    DifferentiableAt ℂ (fun b => pkEps1 a ν E F₁ b (X₁ b) (Xν b)) b := by
  unfold pkEps1
  have hB : DifferentiableAt ℂ (fun b : ℂ => 1 + b * (E : ℂ)) b := by fun_prop
  have h1 : DifferentiableAt ℂ (fun b => (Xν b - X₁ b - ((a * (1 / ν - 1) : ℝ) : ℂ)) *
      (1 + b * E) / ((a * F₁ / E : ℝ) : ℂ) - 1) b :=
    ((((hXν.sub hX₁).sub_const _).mul hB).div_const _).sub_const _
  exact (h1.div (hB.const_mul _) hc2).sub_const _

lemma pkEps2_differentiableAt {a E F₁ : ℝ} {X₁ T : ℂ → ℂ} {b : ℂ}
    (hX₁ : DifferentiableAt ℂ X₁ b) (hT : DifferentiableAt ℂ T b)
    (hc3 : ((a * F₁ / E : ℝ) : ℂ) * (b * E) ≠ 0) :
    DifferentiableAt ℂ (fun b => pkEps2 a E F₁ b (X₁ b) (T b)) b := by
  unfold pkEps2
  have hB : DifferentiableAt ℂ (fun b : ℂ => 1 + b * (E : ℂ)) b := by fun_prop
  have hD : DifferentiableAt ℂ (fun b : ℂ => ((a * F₁ / E : ℝ) : ℂ) * (b * E)) b := by fun_prop
  exact ((((hX₁.sub hT).mul hB).div hD hc3)).sub_const _

lemma kumM_ne_zero_of_serSol {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ)
    (h : serSol d a 0 (2 * a * b - a) 1 ≠ 0) : kumM b (a / (2 * d)) ≠ 0 := by
  obtain ⟨h1, -⟩ := serSol_kummer_transform hd a b 1
  have e1 := serSol_kummer hd a b 1
  simp only [one_pow, mul_one] at e1 h1
  rw [e1] at h1
  intro hM; apply h; rw [h1, hM, mul_zero]

set_option maxHeartbeats 800000 in
/-- **Lemma `pocketv4:outer`: the remainders are holomorphic.** For `a ≥ A` and `0 ≤ μ ≤ 4/ℰ_a`,
`ε₁` and `ε₂` of `(pocketv4:outerformula)` are holomorphic on the open annulus
`2 < |b|ℰ_a < 2a²/(1 - ν)` (a neighborhood of the annulus `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)`): there the
Kummer logarithmic derivatives coincide with the endpoint quotients `V_d + a/d` of the even
solutions, which are holomorphic in `b`. -/
theorem pocket_remainders_holomorphic {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 →
      DifferentiableOn ℂ (pocketEps1 a ν μ)
          {b : ℂ | 2 < ‖b‖ * kumG (a / 2) ∧ ‖b‖ * kumG (a / 2) < 2 * a ^ 2 / (1 - ν)} ∧
        DifferentiableOn ℂ (pocketEps2 a)
          {b : ℂ | 2 < ‖b‖ * kumG (a / 2) ∧ ‖b‖ * kumG (a / 2) < 2 * a ^ 2 / (1 - ν)} := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨A₀, C, hA₀, hC, hform⟩ := pocket_outer_formula hν1 hν2
  refine ⟨max A₀ 200, ?_⟩
  intro a ha μ hμ0 hμE
  have ha200 : 200 ≤ a := le_trans (le_max_right _ _) ha
  have haA₀ : A₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : 0 < a := by linarith
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have hF₁p : 0 < kumF (a / 2) := kumF_pos (by positivity)
  set E := kumG (a / 2) with hE
  set F₁ := kumF (a / 2) with hF₁
  set S : Set ℂ := {b : ℂ | 2 < ‖b‖ * E ∧ ‖b‖ * E < 2 * a ^ 2 / (1 - ν)} with hS
  -- the nonvanishing data on `S`
  have hnz : ∀ b ∈ S, serSol 1 a 0 (2 * a * b - a) 1 ≠ 0 ∧
      serSol ν a 0 (2 * a * b - a - μ) 1 ≠ 0 ∧ 2 * a * b - a ∈ lowDisc 1 a 1 ∧
      1 + b * E ≠ 0 ∧ b ≠ 0 := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := hb
    have hμ2 : μ ≤ 2 * ‖b‖ := by
      have k : μ * E ≤ 2 * ‖b‖ * E := by linarith
      exact le_of_mul_le_mul_right k hEp
    obtain ⟨⟨h1, h2, h3, -, h5⟩, -, -, -⟩ := hform a haA₀ b μ hb1.le hb2.le hμ0 hμ2
    have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero, zero_mul] at hb1; linarith
    exact ⟨h1, h2, h3, h5, hb0⟩
  -- the endpoint quotients
  set V1 : ℂ → ℂ := fun l => serSol1 1 a 0 l 1 / serSol 1 a 0 l 1 with hV1
  set Vν : ℂ → ℂ := fun l => serSol1 ν a 0 l 1 / serSol ν a 0 l 1 with hVν
  have hk : ∀ b : ℂ, 2 * (a : ℂ) * (b - μ / (2 * a)) - a = 2 * a * b - a - μ := by
    intro b
    have k : 2 * (a : ℂ) * (μ / (2 * a)) = μ := by field_simp
    rw [mul_sub, k]; ring
  have hX₁ : ∀ b ∈ S, (a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2) = V1 (2 * a * b - a) + a := by
    intro b hb
    obtain ⟨h1, -, -, -, -⟩ := hnz b hb
    have hM := kumM_ne_zero_of_serSol one_pos a b h1
    obtain ⟨-, hV⟩ := even_logDeriv_kummer one_pos a b hM
    rw [show a / (2 * 1) = a / 2 by ring] at hV
    simp only [hV1]
    rw [hV]
    push_cast
    ring
  have hXν : ∀ b ∈ S, ((a / ν : ℝ) : ℂ) * kumM1 (b - μ / (2 * a)) (a / (2 * ν)) /
      kumM (b - μ / (2 * a)) (a / (2 * ν)) = Vν (2 * a * b - a - μ) + ((a / ν : ℝ) : ℂ) := by
    intro b hb
    obtain ⟨-, h2, -, -, -⟩ := hnz b hb
    have hM := kumM_ne_zero_of_serSol hν0 a (b - μ / (2 * a)) (by rw [hk]; exact h2)
    obtain ⟨-, hV⟩ := even_logDeriv_kummer hν0 a (b - μ / (2 * a)) hM
    rw [hk] at hV
    simp only [hVν]
    rw [hV]
    ring
  have heq1 : EqOn (pocketEps1 a ν μ) (fun b => pkEps1 a ν E F₁ b (V1 (2 * a * b - a) + a)
      (Vν (2 * a * b - a - μ) + ((a / ν : ℝ) : ℂ))) S := by
    intro b hb
    simp only
    unfold pocketEps1
    rw [← hE, ← hF₁, hX₁ b hb, hXν b hb]
  have heq2 : EqOn (pocketEps2 a) (fun b => pkEps2 a E F₁ b (V1 (2 * a * b - a) + a)
      (recU1 a (2 * a * b - a) + a)) S := by
    intro b hb
    simp only
    unfold pocketEps2
    rw [← hE, ← hF₁, hX₁ b hb]
  -- holomorphy of the building blocks
  have hl : ∀ (w : ℂ) (b : ℂ), DifferentiableAt ℂ (fun b : ℂ => 2 * (a : ℂ) * b - w) b :=
    fun w b => by fun_prop
  have hdV1 : ∀ b ∈ S, DifferentiableAt ℂ (fun b : ℂ => V1 (2 * a * b - a)) b := by
    intro b hb
    obtain ⟨h1, -, -, -, -⟩ := hnz b hb
    have hd : DifferentiableAt ℂ V1 (2 * a * b - a) :=
      ((serSol1_differentiable (p := 0) one_pos a (by norm_num) 1 _).div
        (serSol_differentiable (p := 0) one_pos a (by norm_num) 1 _) h1)
    have hc := hd.comp b (hl (a : ℂ) b)
    exact hc
  have hdVν : ∀ b ∈ S, DifferentiableAt ℂ (fun b : ℂ => Vν (2 * a * b - a - μ)) b := by
    intro b hb
    obtain ⟨-, h2, -, -, -⟩ := hnz b hb
    have hd : DifferentiableAt ℂ Vν (2 * a * b - a - μ) :=
      ((serSol1_differentiable (p := 0) hν0 a (by norm_num) 1 _).div
        (serSol_differentiable (p := 0) hν0 a (by norm_num) 1 _) h2)
    have hl' : DifferentiableAt ℂ (fun b : ℂ => 2 * (a : ℂ) * b - a - μ) b := by fun_prop
    have hc := hd.comp b hl'
    exact hc
  have hdU : ∀ b ∈ S, DifferentiableAt ℂ (fun b : ℂ => recU1 a (2 * a * b - a)) b := by
    intro b hb
    obtain ⟨-, -, h3, -, -⟩ := hnz b hb
    have hfun : (fun b : ℂ => recU1 a (2 * a * b - a)) =
        fun b => recUlow 1 a 1 (2 * a * b - a) := by
      funext b; exact recU1_eq_recUlow a _
    rw [hfun]
    have hd := (recUlow_differentiableOn (d := 1) (a := a) ha0 one_pos one_pos
      (by norm_num; linarith)).differentiableAt ((lowDisc_isOpen 1 a 1).mem_nhds h3)
    have hc := hd.comp b (hl (a : ℂ) b)
    exact hc
  have hc1 : ((a * F₁ / E : ℝ) : ℂ) ≠ 0 := by
    have : a * F₁ / E ≠ 0 := by positivity
    exact_mod_cast this
  have hcs : ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 2 * (1 - ν) / a ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hEp.ne'
  have hB : ∀ b : ℂ, DifferentiableAt ℂ (fun b : ℂ => 1 + b * (E : ℂ)) b := fun b => by fun_prop
  clear_value V1 Vν E F₁ S
  refine ⟨DifferentiableOn.congr ?_ heq1, DifferentiableOn.congr ?_ heq2⟩
  · intro b hb
    obtain ⟨-, -, -, h5, -⟩ := hnz b hb
    have hX := (hdV1 b hb).add_const (a : ℂ)
    have hY := (hdVν b hb).add_const ((a / ν : ℝ) : ℂ)
    exact (pkEps1_differentiableAt (E := E) (F₁ := F₁) hX hY hc1
      (mul_ne_zero hcs h5)).differentiableWithinAt
  · intro b hb
    obtain ⟨-, -, -, -, hb0⟩ := hnz b hb
    have hX := (hdV1 b hb).add_const (a : ℂ)
    have hT := (hdU b hb).add_const (a : ℂ)
    exact (pkEps2_differentiableAt (F₁ := F₁) hX hT
      (mul_ne_zero hc1 (mul_ne_zero hb0 hEc))).differentiableWithinAt

end ThermoBlowup
