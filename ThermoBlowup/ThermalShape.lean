/-
# Lemma `mixedreactv4:thermal` for the constructed family: the thermal shapes

With `V_a(y) = 2a∫_0^ye^{a(y² - z²)/2}dz` (`= W'(y)`, `thermalV_eq_Wd`) and
`d_a(x) = ∫_x^1 V_a` (`= depth a 1 x`, `depth_one_eq_integral`), the actual profile of the
constructed family (the profile at the matching zero, `E = e^w`, `P = P_*(a)`) satisfies, for every
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`:

* equation `mixedreactv4:coldshape`: `P²e^{-d_a(x)}/10⁴ ≤ E(x) ≤ 10⁴P²e^{-d_a(x)}` on `[0, 1]`;
* equation `mixedreactv4:hotshape`: `P²/(10⁴(1 + x)²) ≤ E(x) ≤ 24P²/(1 + x)²` on `[1, ∞)`.

The proof follows the paper. On the cold region `[0, ℓ]` the cold solution satisfies
`Zϑ - d(ξ) ≤ w ≤ Zϑ - d(ξ) + 800βq` (`d` the depth from `ℓ`), the matching box gives
`|Zϑ - θ_c| ≤ 1` with `θ_c = log(νP_*(a_c)²/2) - c₀ - Z` and `P_*(a_c) ≍ P`, and the edge depth is
`d_a(ℓ) = Z + c₀ + O(1)`, because `P - (P + 2)a(1 - s) ≤ V_a(s) ≤ P` on `[ℓ, 1]` and
`a(Z + c₀)² ≤ P`. On the middle interval `w = log(νP²/2) - ϑ(ζ) + O(1/5)`, `ζ = c₀ + P(x - 1)`,
`ϑ(ζ) = c₀ - ζ + O(1)` for `ζ ≤ c₀` and `d_a(x) = c₀ - ζ + O(1)`; for `x ≥ 1`, `ϑ(ζ) ≤ 9/4`. The
hot region is `P²/(50x²) ≤ E ≤ 6P²/x²`.

Consequently (equation `mixedreactv4:halfratio`): if `|a_r - a_s| ≤ 1` then
`d_{a_r} ≥ κd_{a_s}` with `κ = e^{-11/20} > 1/2`, `P_r ≤ 2P_s`, and
`E_r ≤ 4·10⁶P_se^{-(κ - 1/2)d_{a_s}(x)}√E_s` on `[0, 1]`, `E_r ≤ 10⁴P_s(1 + x)⁻¹√E_s` on `[1, ∞)`.
The integrated form of `0 ≤ ∂_a log d_a(x) - 1/a ≤ 1/2` is `depth_ratio_bounds`.
-/
import ThermoBlowup.FixedCutBranch
import ThermoBlowup.MixedReact
import ThermoBlowup.RecutZero
import ThermoBlowup.ExtTails

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The thermal shape density and the depth -/

/-- `V_a = W'`: the thermal shape density is the slope of the cold temperature. -/
lemma thermalV_eq_Wd (a y : ℝ) : thermalV a y = Wd a y := by
  unfold thermalV Wd
  have e : (∫ z in (0 : ℝ)..y, exp (a * (y ^ 2 - z ^ 2) / 2)) =
      exp (a * y ^ 2 / 2) * ∫ t in (0 : ℝ)..y, exp (-(a * t ^ 2) / 2) := by
    rw [← intervalIntegral.integral_const_mul (exp (a * y ^ 2 / 2))
      (fun t => exp (-(a * t ^ 2) / 2))]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← exp_add]; congr 1; ring
  rw [e]; ring

lemma thermalV_continuous (a : ℝ) : Continuous (thermalV a) := by
  have e : thermalV a = Wd a := funext (thermalV_eq_Wd a)
  rw [e]; exact continuous_Wd a

/-- `d_a(x) = ∫_x^1 V_a`. -/
lemma depth_one_eq_integral (a x : ℝ) : depth a 1 x = ∫ y in x..1, thermalV a y := by
  unfold depth Wint
  simp only [thermalV_eq_Wd]
  exact intervalIntegral.integral_interval_sub_left
    ((continuous_Wd a).intervalIntegrable _ _) ((continuous_Wd a).intervalIntegrable _ _)

/-- `d_a(t) ≥ P(1 - t) - (P + 2)a(1 - t)²/2` for `0 ≤ t ≤ 1`, `P = W'(1)`. -/
lemma depth_one_ge {a t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Wd a 1 * (1 - t) - (Wd a 1 + 2) * a * (1 - t) ^ 2 / 2 ≤ depth a 1 t := by
  set P := Wd a 1 with hP
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => -(P * (1 - s)) + (P + 2) * a * ((1 - s) * (1 - s)) / 2)
      (P - (P + 2) * a * (1 - s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h2 := ((h1.const_mul P).neg).add (((h1.mul h1).const_mul ((P + 2) * a)).div_const 2)
    refine h2.congr_deriv ?_
    ring
  have h := sub_le_sub_of_hasDerivAt_le
    (φ := fun s => -(P * (1 - s)) + (P + 2) * a * ((1 - s) * (1 - s)) / 2)
    (φ' := fun s => P - (P + 2) * a * (1 - s)) (ψ := fun s => -depth a 1 s)
    (ψ' := fun s => Wd a s) ht1 (fun s _ => hφ s)
    (fun s _ => (hasDerivAt_depth a 1 s).neg.congr_deriv (neg_neg _))
    (fun s hs => by
      have hs0 : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hs.1, hs.2⟩
      have hg := Wd_gronwall ha hs0
      rw [← hP] at hg
      have he := add_one_le_exp (-(a * (1 - s)))
      have hP0 : 0 ≤ P + 2 := by have := Wd_nonneg ha zero_le_one; rw [← hP] at this; linarith
      have := mul_le_mul_of_nonneg_left he hP0
      nlinarith)
  simp only [depth_self, neg_zero, sub_self, mul_zero, zero_div, add_zero] at h
  nlinarith

/-- **The integrated depth derivative** (`mixedreactv4:depthderivative`): for `0 < a ≤ a'` and
`0 ≤ x ≤ 1`, `(a'/a)d_a(x) ≤ d_{a'}(x) ≤ (a'/a)e^{(a' - a)/2}d_a(x)`. -/
theorem depth_ratio_bounds {a a' x : ℝ} (ha : 0 < a) (haa : a ≤ a') (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a' / a * depth a 1 x ≤ depth a' 1 x ∧
      depth a' 1 x ≤ a' / a * exp ((a' - a) / 2) * depth a 1 x := by
  rw [depth_one_eq_integral, depth_one_eq_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hi : ∀ (b c : ℝ), IntervalIntegrable (fun y => c * thermalV b y) volume x 1 := fun b c =>
    (continuous_const.mul (thermalV_continuous b)).intervalIntegrable _ _
  have hi' : ∀ b : ℝ, IntervalIntegrable (fun y => thermalV b y) volume x 1 := fun b =>
    (thermalV_continuous b).intervalIntegrable _ _
  constructor
  · exact intervalIntegral.integral_mono_on hx1 (hi a (a' / a)) (hi' a') fun y hy =>
      (V_ratio_bounds ha haa (hx0.trans hy.1) hy.2).1
  · exact intervalIntegral.integral_mono_on hx1 (hi' a') (hi a _) fun y hy =>
      (V_ratio_bounds ha haa (hx0.trans hy.1) hy.2).2

/-- `e^{11/20} ≤ 2`. -/
lemma exp_eleven_twentieths_le : exp (11 / 20 : ℝ) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc exp (11 / 20 : ℝ) ≤ exp (log 2) := exp_le_exp.mpr (by linarith)
    _ = 2 := exp_log (by norm_num)

/-- `V_{a'} ≥ e^{-11/20}V_a` for `|a' - a| ≤ 1`, `a, a' ≥ 20`, `0 ≤ y ≤ 1`. -/
lemma V_lower_near {a a' y : ℝ} (ha : 20 ≤ a) (ha' : 20 ≤ a') (haa : |a' - a| ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : exp (-(11 / 20)) * thermalV a y ≤ thermalV a' y := by
  have hV0 : 0 ≤ thermalV a y := by rw [thermalV_eq_Wd]; exact Wd_nonneg (by linarith) hy0
  have hV0' : 0 ≤ thermalV a' y := by rw [thermalV_eq_Wd]; exact Wd_nonneg (by linarith) hy0
  have hk1 : exp (-(11 / 20) : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hkk : exp (-(11 / 20) : ℝ) * exp (11 / 20) = 1 := by rw [← exp_add]; simp
  have haa' := abs_le.mp haa
  rcases le_total a a' with h | h
  · have h1 := (V_ratio_bounds (by linarith) h hy0 hy1).1
    have hr : 1 ≤ a' / a := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : thermalV a y ≤ a' / a * thermalV a y := le_mul_of_one_le_left hV0 hr
    have h3 : exp (-(11 / 20)) * thermalV a y ≤ thermalV a y := mul_le_of_le_one_left hV0 hk1
    linarith
  · have h1 := (V_ratio_bounds (by linarith) h hy0 hy1).2
    obtain ⟨-, h2, -⟩ := scale_ratio_numeric ha' h (by linarith)
    have h3 : thermalV a y ≤ exp (11 / 20) * thermalV a' y :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hV0')
    have h4 := mul_le_mul_of_nonneg_left h3 (exp_pos (-(11 / 20) : ℝ)).le
    calc exp (-(11 / 20)) * thermalV a y ≤ exp (-(11 / 20)) * (exp (11 / 20) * thermalV a' y) := h4
      _ = thermalV a' y := by rw [← mul_assoc, hkk, one_mul]

/-- `d_{a'}(x) ≥ e^{-11/20}d_a(x)` for `|a' - a| ≤ 1`, `a, a' ≥ 20`, `0 ≤ x ≤ 1`. -/
lemma depth_near_ratio {a a' x : ℝ} (ha : 20 ≤ a) (ha' : 20 ≤ a') (haa : |a' - a| ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : exp (-(11 / 20)) * depth a 1 x ≤ depth a' 1 x := by
  rw [depth_one_eq_integral, depth_one_eq_integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hx1
    ((continuous_const.mul (thermalV_continuous a)).intervalIntegrable _ _)
    ((thermalV_continuous a').intervalIntegrable _ _)
    fun y hy => V_lower_near ha ha' haa (hx0.trans hy.1) hy.2

/-- `P_*(a') ≤ 2P_*(a)` for `|a' - a| ≤ 1`, `a, a' ≥ 20`. -/
lemma Pstar_near_le {a a' : ℝ} (ha : 20 ≤ a) (ha' : 20 ≤ a') (haa : |a' - a| ≤ 1) :
    Pstar a' ≤ 2 * Pstar a := by
  have e : ∀ b : ℝ, 0 < b → Pstar b = thermalV b 1 := fun b hb => by
    rw [thermalV_eq_Wd, Wd_one hb]
  rw [e a (by linarith), e a' (by linarith)]
  have hV0 : 0 ≤ thermalV a 1 := by rw [thermalV_eq_Wd]; exact Wd_nonneg (by linarith) zero_le_one
  have hV0' : 0 ≤ thermalV a' 1 := by rw [thermalV_eq_Wd]; exact Wd_nonneg (by linarith) zero_le_one
  have haa' := abs_le.mp haa
  rcases le_total a a' with h | h
  · have h1 := (V_ratio_bounds (by linarith) h zero_le_one le_rfl).2
    obtain ⟨-, h2, -⟩ := scale_ratio_numeric ha h (by linarith)
    have h3 := exp_eleven_twentieths_le
    have h4 : a' / a * exp ((a' - a) / 2) ≤ 2 := h2.trans h3
    exact h1.trans (mul_le_mul_of_nonneg_right h4 hV0)
  · have h1 := (V_ratio_bounds (by linarith) h zero_le_one le_rfl).1
    have hr : 1 ≤ a / a' := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : thermalV a' 1 ≤ a / a' * thermalV a' 1 := le_mul_of_one_le_left hV0' hr
    linarith

/-- `ϑ(u) - (c₀ - η) ∈ [-2, 5]` when `|u - η| ≤ 1/100` and `η ≤ c₀`. -/
lemma innerTheta_near_line {u η : ℝ} (hη : η ≤ innerC0) (hu : |u - η| ≤ 1 / 100) :
    -2 ≤ innerTheta u - (innerC0 - η) ∧ innerTheta u - (innerC0 - η) ≤ 5 := by
  have hc := innerC0_bounds
  have hu' := abs_le.mp hu
  rcases le_or_gt u 0 with h | h
  · obtain ⟨h1, h2⟩ := innerTheta_sub_le h
    have ht1 := one_le_innerTheta h
    have hb : 2 * (2 + innerTheta u) * exp (-innerTheta u) ≤ 4 := by
      have he := add_one_le_exp (innerTheta u)
      have hneg := exp_pos (-innerTheta u)
      have e1 : exp (-innerTheta u) * exp (innerTheta u) = 1 := by rw [← exp_add]; simp
      have h3 : 2 + innerTheta u ≤ 2 * exp (innerTheta u) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hneg.le
      have h5 : exp (-innerTheta u) * (2 * exp (innerTheta u)) = 2 := by
        rw [mul_left_comm, e1, mul_one]
      nlinarith
    constructor <;> linarith
  · have h1 := innerTheta_pos u
    have h2 := innerTheta_le_one h.le
    constructor <;> linarith

/-- `e^n ≤ 3^n`. -/
lemma exp_nat_le_three_pow (n : ℕ) : exp (n : ℝ) ≤ 3 ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) n

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 1000000 in
/-- **The middle temperature on the line**: `|w - (log(νP²/2) - ϑ(ζ))| ≤ 1/5` on `(ℓ, R]`,
`ζ = c₀ + P(ξ - 1)`. -/
lemma mid_line (F : AsmFacts K K' β ν y) {ξ : ℝ} (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
      innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))| ≤ 1 / 5 := by
  obtain ⟨Δ, -, -, hd⟩ := F.mid ξ h1 h2
  have hPb := F.Pb_pos
  have hε0 := F.hε0
  have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
    rw [div_self hPb.ne', sub_self, abs_zero]; positivity
  obtain ⟨hf, -⟩ := F.mid_compare hPb hρ h1 h2
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
  have hzE := F.hzEps
  have hlog : |log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  have e2 : |2 * log y.1| = 2 * |log y.1| := by rw [abs_mul]; norm_num
  set L := log (ν * Pstar y.2.2.2.1 ^ 2 / 2)
  set f := asmF K K' β ν y ξ
  set θη := innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))
  have e : asmW K K' β ν y ξ - (L - θη) =
      (asmW K K' β ν y ξ - (L - f) - 2 * log y.1) + 2 * log y.1 + -(f - θη) := by ring
  rw [e]
  have b1 := abs_add_le (asmW K K' β ν y ξ - (L - f) - 2 * log y.1 + 2 * log y.1) (-(f - θη))
  have b2 := abs_add_le (asmW K K' β ν y ξ - (L - f) - 2 * log y.1) (2 * log y.1)
  rw [abs_neg] at b1
  linarith

set_option maxHeartbeats 1000000 in
/-- **The edge depth**: `(P + 2)a(1 - ℓ)²/2 ≤ 1` and `Z + c₀ - 1 ≤ d_a(ℓ) ≤ Z + c₀`. -/
lemma edge_depth (F : AsmFacts K K' β ν y) :
    (Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - aEll β y) ^ 2 / 2 ≤ 1 ∧
      cutZ β + innerC0 - 1 ≤ depth y.2.2.2.1 1 (aEll β y) ∧
      depth y.2.2.2.1 1 (aEll β y) ≤ cutZ β + innerC0 := by
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hW1 : Wd y.2.2.2.1 1 = Pstar y.2.2.2.1 := Wd_one ha0
  have hℓ := F.hηℓ
  have hPD : Pstar y.2.2.2.1 * (1 - aEll β y) = cutZ β + innerC0 := by linarith
  have hc := innerC0_bounds
  have hZ := F.Z_ge
  have haZ := F.a_le_half_Z
  have hPβ := (abs_le.mp F.hPβ).1
  have hb := F.hβ
  have hbig := F.hbig
  have hPge : β ≤ Pstar y.2.2.2.1 := by
    have : 5 * β ≤ β * y.2.2.2.1 := by nlinarith [F.ha]
    linarith
  have hZ3 : 2 * cutZ β ^ 3 ≤ β := by
    have h7 : cutZ β ^ 3 ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h70 : 0 ≤ cutZ β ^ 7 := by positivity
    nlinarith
  have key : y.2.2.2.1 * (cutZ β + innerC0) ^ 2 ≤ Pstar y.2.2.2.1 := by
    have h1 : 0 ≤ cutZ β + innerC0 := by linarith
    have h2 : cutZ β + innerC0 ≤ 2 * cutZ β := by linarith
    have h3 : (cutZ β + innerC0) ^ 2 ≤ (2 * cutZ β) ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : y.2.2.2.1 * (cutZ β + innerC0) ^ 2 ≤ (cutZ β / 2) * (2 * cutZ β) ^ 2 :=
      mul_le_mul haZ h3 (sq_nonneg _) (by linarith)
    have e : (cutZ β / 2) * (2 * cutZ β) ^ 2 = 2 * cutZ β ^ 3 := by ring
    linarith
  have hX : (Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - aEll β y) ^ 2 ≤ 2 := by
    have e : Pstar y.2.2.2.1 ^ 2 * ((Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - aEll β y) ^ 2) =
        (Pstar y.2.2.2.1 + 2) * (y.2.2.2.1 * (Pstar y.2.2.2.1 * (1 - aEll β y)) ^ 2) := by ring
    rw [hPD] at e
    have h5 : (Pstar y.2.2.2.1 + 2) * (y.2.2.2.1 * (cutZ β + innerC0) ^ 2) ≤
        (2 * Pstar y.2.2.2.1) * Pstar y.2.2.2.1 :=
      mul_le_mul (by linarith) key (by positivity) (by positivity)
    by_contra hcon
    have hcon' := lt_of_not_ge hcon
    have h6 := mul_lt_mul_of_pos_left hcon' (by positivity : (0 : ℝ) < Pstar y.2.2.2.1 ^ 2)
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h := depth_one_ge ha0.le (by linarith [F.hℓ0]) F.hℓ1.le
    rw [hW1] at h
    linarith
  · have h := depth_le_of_le_one ha0.le (by linarith [F.hℓ0]) F.hℓ1.le le_rfl
    rw [hW1] at h
    linarith

set_option maxHeartbeats 4000000 in
/-- **The thermal shapes of one assembled profile** (`mixedreactv4:coldshape`,
`mixedreactv4:hotshape`), given the lower cold bound `Zϑ - d ≤ w` on `[0, ℓ]`, the box bound
`|Zϑ - θ_c| ≤ 1` and `P_*(a_c) ≍ P`. -/
theorem thermal_shape (F : AsmFacts K K' β ν y)
    (hlow : ∀ ξ ∈ Icc 0 (aEll β y),
      cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ ≤ asmW K K' β ν y ξ)
    (hθ : |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 1)
    (hPc1 : Pstar (mAc K K' β ν) / 16 ≤ Pstar y.2.2.2.1)
    (hPc2 : Pstar y.2.2.2.1 ≤ 16 * Pstar (mAc K K' β ν)) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      Pstar y.2.2.2.1 ^ 2 * exp (-depth y.2.2.2.1 1 x) / 10 ^ 4 ≤ exp (asmW K K' β ν y x) ∧
        exp (asmW K K' β ν y x) ≤ 10 ^ 4 * Pstar y.2.2.2.1 ^ 2 * exp (-depth y.2.2.2.1 1 x)) ∧
    (∀ x ≥ (1 : ℝ),
      Pstar y.2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ exp (asmW K K' β ν y x) ∧
        exp (asmW K K' β ν y x) ≤ 24 * Pstar y.2.2.2.1 ^ 2 / (1 + x) ^ 2) := by
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hc := innerC0_bounds
  have hb := F.hβ
  have hW1 : Wd y.2.2.2.1 1 = Pstar y.2.2.2.1 := Wd_one ha0
  obtain ⟨hX, hd1, hd2⟩ := F.edge_depth
  have e2 := exp_nat_le_three_pow 2
  have e3 := exp_nat_le_three_pow 3
  have e7 := exp_nat_le_three_pow 7
  push_cast at e2 e3 e7
  have hL : ∀ t : ℝ, exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + t) =
      ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp t := fun t => by
    rw [exp_add, exp_log (by positivity)]
  -- the middle interval below `x = 1`
  have hmid : ∀ x, aEll β y < x → x ≤ 1 →
      Pstar y.2.2.2.1 ^ 2 * exp (-depth y.2.2.2.1 1 x) / 10 ^ 4 ≤ exp (asmW K K' β ν y x) ∧
        exp (asmW K K' β ν y x) ≤ 10 ^ 4 * Pstar y.2.2.2.1 ^ 2 * exp (-depth y.2.2.2.1 1 x) := by
    intro x h1 h2
    have hx0 : 0 ≤ x := by linarith [F.hℓ0]
    have hline := abs_le.mp (F.mid_line h1 (h2.trans F.hR1))
    set η := innerC0 + Pstar y.2.2.2.1 * (x - 1) with hη
    have hηc : η ≤ innerC0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hPb.le (by linarith : x - 1 ≤ 0); linarith
    obtain ⟨ht1, ht2⟩ := innerTheta_near_line (u := η) hηc (by rw [sub_self, abs_zero]; norm_num)
    -- the depth on the line
    have hdu := depth_le_of_le_one ha0.le hx0 h2 le_rfl
    have hdl := depth_one_ge ha0.le hx0 h2
    rw [hW1] at hdu hdl
    have hsq : (1 - x) ^ 2 ≤ (1 - aEll β y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hX' : (Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - x) ^ 2 ≤
        (Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - aEll β y) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith) ha0.le)
    have hPx : Pstar y.2.2.2.1 * (1 - x) = innerC0 - η := by rw [hη]; ring
    set d := depth y.2.2.2.1 1 x
    have hlo : log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + -7 + -d ≤ asmW K K' β ν y x := by linarith
    have hhi : asmW K K' β ν y x ≤ log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + 3 + -d := by linarith
    have hE1 := exp_le_exp.mpr hlo
    have hE2 := exp_le_exp.mpr hhi
    rw [exp_add, hL] at hE1
    rw [exp_add, hL] at hE2
    have hed := exp_pos (-d)
    have hP2 : 0 ≤ Pstar y.2.2.2.1 ^ 2 * exp (-d) := by positivity
    have h7 : exp (-7 : ℝ) * exp 7 = 1 := by rw [← exp_add]; simp
    have h7' : 1 / 2187 ≤ exp (-7 : ℝ) := by
      have h70 := exp_pos (-7 : ℝ)
      have h71 := exp_pos (7 : ℝ)
      nlinarith
    have hνP : Pstar y.2.2.2.1 ^ 2 / 2 ≤ ν * Pstar y.2.2.2.1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right F.hν.1 (sq_nonneg (Pstar y.2.2.2.1)); linarith
    have hνP' : ν * Pstar y.2.2.2.1 ^ 2 ≤ Pstar y.2.2.2.1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hν1 (sq_nonneg (Pstar y.2.2.2.1)); linarith
    constructor
    · have h8 : ν * Pstar y.2.2.2.1 ^ 2 / 2 * (1 / 2187) ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-7) :=
        mul_le_mul_of_nonneg_left h7' (by positivity)
      have h9 := mul_le_mul_of_nonneg_right h8 hed.le
      have h10 := mul_le_mul_of_nonneg_right hνP hed.le
      linarith
    · have h8 : ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp 3 ≤ Pstar y.2.2.2.1 ^ 2 * 27 :=
        mul_le_mul (by linarith) (by linarith) (exp_pos _).le (by positivity)
      have h9 := mul_le_mul_of_nonneg_right h8 hed.le
      linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt x (aEll β y) with hxℓ | hxℓ
    · -- the cold region
      have hxI : x ∈ Icc 0 (aEll β y) := ⟨hx.1, hxℓ⟩
      have hw0 := hlow x hxI
      obtain ⟨-, hw, -, -, -⟩ := F.cold x hxI
      have hw1 := F.colddepth x hxI
      rw [← hw] at hw1
      have hsplit : depth y.2.2.2.1 1 x =
          depth y.2.2.2.1 1 (aEll β y) + depth y.2.2.2.1 (aEll β y) x := by
        unfold depth; ring
      -- `800βq ≤ 1/2`
      have hq := F.hq
      have hq0 : 0 ≤ coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) := by unfold coldQ; positivity
      have hb7 : (10 : ℝ) ^ 7 ≤ β := by
        have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
        linarith [F.hbig]
      have h800 : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 1 / 2 := by
        have hb6 : (10 : ℝ) ^ 42 ≤ β ^ 6 := by
          calc (10 : ℝ) ^ 42 = ((10 : ℝ) ^ 7) ^ 6 := by norm_num
            _ ≤ β ^ 6 := pow_le_pow_left₀ (by norm_num) hb7 6
        have hq' : coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) * β ^ 6 ≤ 10 ^ 4 := by
          rwa [le_div_iff₀ (by positivity)] at hq
        -- `β q ≤ 10⁴/β⁵ ≤ 10⁴/10³⁵`
        have hb5 : (10 : ℝ) ^ 35 ≤ β ^ 5 := by
          calc (10 : ℝ) ^ 35 = ((10 : ℝ) ^ 7) ^ 5 := by norm_num
            _ ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) hb7 5
        have e : coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) * β ^ 6 =
            (β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)) * β ^ 5 := by ring
        rw [e] at hq'
        have hβq0 : 0 ≤ β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) := by positivity
        have : β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) * 10 ^ 35 ≤ 10 ^ 4 :=
          (mul_le_mul_of_nonneg_left hb5 hβq0).trans hq'
        nlinarith
      -- `θ` against `θ_c`
      have hθ' := abs_le.mp hθ
      have hmT : mThc K K' β ν = log (ν * Pstar (mAc K K' β ν) ^ 2 / 2) - innerC0 - cutZ β := rfl
      have hPc0 : 0 < Pstar (mAc K K' β ν) := by linarith
      set Lc := log (ν * Pstar (mAc K K' β ν) ^ 2 / 2)
      have hLc : ∀ t : ℝ, exp (Lc + t) = ν * Pstar (mAc K K' β ν) ^ 2 / 2 * exp t := fun t => by
        rw [exp_add, exp_log (by positivity)]
      set d := depth y.2.2.2.1 1 x
      have hlo : Lc + -2 + -d ≤ asmW K K' β ν y x := by linarith
      have hhi : asmW K K' β ν y x ≤ Lc + 2 + -d := by linarith
      have hE1 := exp_le_exp.mpr hlo
      have hE2 := exp_le_exp.mpr hhi
      rw [exp_add, hLc] at hE1
      rw [exp_add, hLc] at hE2
      have hed := exp_pos (-d)
      have hP2 : 0 ≤ Pstar y.2.2.2.1 ^ 2 * exp (-d) := by positivity
      have h2 : exp (-2 : ℝ) * exp 2 = 1 := by rw [← exp_add]; simp
      have h2' : 1 / 9 ≤ exp (-2 : ℝ) := by
        have h20 := exp_pos (-2 : ℝ)
        have h21 := exp_pos (2 : ℝ)
        nlinarith
      constructor
      · -- `νP_c²/2 ≥ P²/1024`
        have hPc' : Pstar y.2.2.2.1 / 16 ≤ Pstar (mAc K K' β ν) := by linarith
        have hsq : (Pstar y.2.2.2.1 / 16) ^ 2 ≤ Pstar (mAc K K' β ν) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hPc' 2
        have h8 : Pstar y.2.2.2.1 ^ 2 / 1024 ≤ ν * Pstar (mAc K K' β ν) ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_right F.hν.1 (sq_nonneg (Pstar (mAc K K' β ν)))
          linarith
        have h9 : Pstar y.2.2.2.1 ^ 2 / 1024 * (1 / 9) ≤
            ν * Pstar (mAc K K' β ν) ^ 2 / 2 * exp (-2) :=
          mul_le_mul h8 h2' (by norm_num) (by positivity)
        have h10 := mul_le_mul_of_nonneg_right h9 hed.le
        linarith
      · have hsq : Pstar (mAc K K' β ν) ^ 2 ≤ (16 * Pstar y.2.2.2.1) ^ 2 :=
          pow_le_pow_left₀ hPc0.le (by linarith) 2
        have h8 : ν * Pstar (mAc K K' β ν) ^ 2 / 2 ≤ 128 * Pstar y.2.2.2.1 ^ 2 := by
          have := mul_le_mul_of_nonneg_right hν1 (sq_nonneg (Pstar (mAc K K' β ν)))
          linarith
        have h9 : ν * Pstar (mAc K K' β ν) ^ 2 / 2 * exp 2 ≤ 128 * Pstar y.2.2.2.1 ^ 2 * 9 :=
          mul_le_mul h8 (by linarith) (exp_pos _).le (by positivity)
        have h10 := mul_le_mul_of_nonneg_right h9 hed.le
        linarith
    · exact hmid x hxℓ hx.2
  · have hx0 : 0 ≤ x := by linarith
    refine ⟨?_, F.E_global hx0⟩
    have hden : 0 < 10 ^ 4 * (1 + x) ^ 2 := by positivity
    rcases le_or_gt x (aR β y) with hxR | hxR
    · -- the middle interval above `x = 1`
      have h1 : aEll β y < x := by linarith [F.hℓ1]
      have hline := abs_le.mp (F.mid_line h1 hxR)
      have hη : -(5 / 4 : ℝ) ≤ innerC0 + Pstar y.2.2.2.1 * (x - 1) := by
        have := mul_nonneg hPb.le (by linarith : (0 : ℝ) ≤ x - 1); linarith [hc.1]
      have hθ1 : innerTheta (innerC0 + Pstar y.2.2.2.1 * (x - 1)) ≤ 9 / 4 := by
        have h1 := innerTheta_strictAnti.antitone hη
        have h2 := innerTheta_le_one_add_abs (-(5 / 4 : ℝ))
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at h2
        linarith
      have hlo : log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + -3 ≤ asmW K K' β ν y x := by linarith
      have hE1 := exp_le_exp.mpr hlo
      rw [hL] at hE1
      have h3 : exp (-3 : ℝ) * exp 3 = 1 := by rw [← exp_add]; simp
      have h3' : 1 / 27 ≤ exp (-3 : ℝ) := by
        have h30 := exp_pos (-3 : ℝ)
        have h31 := exp_pos (3 : ℝ)
        nlinarith
      have h8 : Pstar y.2.2.2.1 ^ 2 / 4 ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right F.hν.1 (sq_nonneg (Pstar y.2.2.2.1)); linarith
      have h9 : Pstar y.2.2.2.1 ^ 2 / 4 * (1 / 27) ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-3) :=
        mul_le_mul h8 h3' (by norm_num) (by positivity)
      have h10 : Pstar y.2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ Pstar y.2.2.2.1 ^ 2 / 4 * (1 / 27) := by
        rw [div_le_iff₀ hden]
        have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith
        have := sq_nonneg (Pstar y.2.2.2.1)
        nlinarith
      linarith
    · -- the hot region
      have hh := (F.hotE x hxR.le).1
      have hxpos : 0 < x := by linarith
      have hx2 : 0 < 50 * x ^ 2 := by positivity
      have : Pstar y.2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ Pstar y.2.2.2.1 ^ 2 / (50 * x ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hx2 (by nlinarith)
      linarith

end AsmFacts

set_option maxHeartbeats 4000000 in
/-- **The cold temperature from below at the matching zero**: on `[0, ℓ]`, `w ≥ Zϑ - d(ξ)` (the
cold solution class); with the box facts `|Zϑ - θ_c| ≤ 1` and `P_*(a_c)/16 ≤ P ≤ 16P_*(a_c)`. -/
theorem asm_cold_low (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (∀ ξ ∈ Icc 0 (aEll β y),
        cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ ≤ asmW K K' β ν y ξ) ∧
      |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 1 ∧
      Pstar (mAc K K' β ν) / 16 ≤ Pstar y.2.2.2.1 ∧ Pstar y.2.2.2.1 ≤ 16 * Pstar (mAc K K' β ν) := by
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  refine ⟨max βI βE, fun β hβ ν hν y hy => ?_⟩
  have I := hI β (le_trans (le_max_left _ _) hβ) ν hν
  have S := I.S
  obtain ⟨-, -, hz, ha, -, hθw⟩ := I.box_mem hy
  obtain ⟨-, haw, hzw, hq, -, -, -, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hCsol, -⟩ := coldSol_spec (hE β (le_trans (le_max_right _ _) hβ) ν hν _ _ _ haw hzw hq)
  obtain ⟨-, -, -, -, -, hCcls, -, -, -⟩ := hCsol
  have hCcls' : ∀ ξ ∈ Icc 0 (aEll β y),
      0 ≤ (cPiece K K' β ν y).2.2.1 ξ -
          (cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ) ∧
        (cPiece K K' β ν y).2.2.1 ξ -
            (cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ) ≤
          800 * β * (exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) := hCcls
  refine ⟨fun ξ hξ => ?_, hθw, (S.hPwin _ ha).1, (S.hPwin _ ha).2⟩
  have hw : asmW K K' β ν y ξ = (cPiece K K' β ν y).2.2.1 ξ := glue3_left hξ.2
  obtain ⟨h0, -⟩ := hCcls' ξ hξ
  rw [hw]; linarith

/-- **Lemma `mixedreactv4:thermal`, equations `mixedreactv4:coldshape` and
`mixedreactv4:hotshape`, for the constructed family**: for every sufficiently large `β`,
uniformly in `ν ∈ [1/2, 1]`, the profile at the matching zero (`E = e^w`, `P = P_*(a)`,
`d_a(x) = ∫_x^1 V_a`) satisfies `P²e^{-d_a(x)}/10⁴ ≤ E(x) ≤ 10⁴P²e^{-d_a(x)}` on `[0, 1]` and
`P²/(10⁴(1 + x)²) ≤ E(x) ≤ 24P²/(1 + x)²` on `[1, ∞)`; also `a ≥ 50000`. -/
theorem thermal_shapes (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      50000 ≤ (mZero K K' β ν).2.2.2.1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * exp (-depth (mZero K K' β ν).2.2.2.1 1 x) / 10 ^ 4 ≤
            exp (asmW K K' β ν (mZero K K' β ν) x) ∧
          exp (asmW K K' β ν (mZero K K' β ν) x) ≤
            10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
              exp (-depth (mZero K K' β ν).2.2.2.1 1 x)) ∧
      (∀ x ≥ (1 : ℝ),
        Pstar (mZero K K' β ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
            exp (asmW K K' β ν (mZero K K' β ν) x) ∧
          exp (asmW K K' β ν (mZero K K' β ν) x) ≤
            24 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 / (1 + x) ^ 2) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βL, hL⟩ := asm_cold_low hF
  refine ⟨max βZ (max βA βL), fun β hβ ν hν => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_max_left _ _) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβL : βL ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨hlow, hθ, hPc1, hPc2⟩ := hL β hβL ν hν _ hy
  exact ⟨F.ha, F.thermal_shape hlow hθ hPc1 hPc2⟩

set_option maxHeartbeats 1000000 in
/-- **Lemma `mixedreactv4:thermal`, equation `mixedreactv4:halfratio`, for the constructed
family**: there is `β₁` such that for all `βs, βr ≥ β₁` (uniformly in `ν`) with
`|a_r - a_s| ≤ 1`: `d_{a_r} ≥ κd_{a_s}` on `[0, 1]` with `κ = e^{-11/20} > 1/2`, `P_r ≤ 2P_s`, and
`E_r ≤ 4·10⁶P_se^{-(κ - 1/2)d_{a_s}(x)}√E_s` on `[0, 1]`, `E_r ≤ 10⁴P_s(1 + x)⁻¹√E_s` on `[1, ∞)`. -/
theorem thermal_halfratio (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, (1 : ℝ) / 2 < exp (-(11 / 20)) ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βr : ℝ, β₁ ≤ βs → β₁ ≤ βr →
      |(mZero K K' βr ν).2.2.2.1 - (mZero K K' βs ν).2.2.2.1| ≤ 1 →
      Pstar (mZero K K' βr ν).2.2.2.1 ≤ 2 * Pstar (mZero K K' βs ν).2.2.2.1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        exp (-(11 / 20)) * depth (mZero K K' βs ν).2.2.2.1 1 x ≤
            depth (mZero K K' βr ν).2.2.2.1 1 x ∧
          exp (asmW K K' βr ν (mZero K K' βr ν) x) ≤
            4 * 10 ^ 6 * Pstar (mZero K K' βs ν).2.2.2.1 *
              exp (-((exp (-(11 / 20)) - 1 / 2) * depth (mZero K K' βs ν).2.2.2.1 1 x)) *
              √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) ∧
      (∀ x ≥ (1 : ℝ),
        exp (asmW K K' βr ν (mZero K K' βr ν) x) ≤
          10 ^ 4 * Pstar (mZero K K' βs ν).2.2.2.1 / (1 + x) *
            √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) := by
  obtain ⟨β₁, hT⟩ := thermal_shapes hF
  have hκ : (1 : ℝ) / 2 < exp (-(11 / 20)) :=
    (scale_ratio_numeric (a := 20) (a' := 20) le_rfl le_rfl (by norm_num)).2.2
  refine ⟨β₁, hκ, fun ν hν βs βr hs hr hrs => ?_⟩
  obtain ⟨has, hTs1, hTs2⟩ := hT βs hs ν hν
  obtain ⟨har, hTr1, hTr2⟩ := hT βr hr ν hν
  set as := (mZero K K' βs ν).2.2.2.1
  set ar := (mZero K K' βr ν).2.2.2.1
  have hPs : 0 < Pstar as := Pstar_pos (by linarith)
  have hPr : 0 < Pstar ar := Pstar_pos (by linarith)
  have hρ : Pstar ar ≤ 2 * Pstar as := Pstar_near_le (by linarith) (by linarith) hrs
  have hsc : √(1 / 10 ^ 4 : ℝ) = 1 / 100 := by
    rw [show (1 / 10 ^ 4 : ℝ) = (1 / 100) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨hρ, fun x hx => ?_, fun x hx => ?_⟩
  · have hdr := depth_near_ratio (by linarith) (by linarith) hrs hx.1 hx.2
    refine ⟨hdr, ?_⟩
    have hEs : 1 / 10 ^ 4 * Pstar as ^ 2 * exp (-depth as 1 x) ≤
        exp (asmW K K' βs ν (mZero K K' βs ν) x) := by
      have := (hTs1 x hx).1
      have e : 1 / 10 ^ 4 * Pstar as ^ 2 * exp (-depth as 1 x) =
          Pstar as ^ 2 * exp (-depth as 1 x) / 10 ^ 4 := by ring
      rw [e]; exact this
    have h := half_ratio_chain (Er := exp (asmW K K' βr ν (mZero K K' βr ν) x))
      (Es := exp (asmW K K' βs ν (mZero K K' βs ν) x)) (C := 10 ^ 4) (c := 1 / 10 ^ 4) (ρ := 2)
      (κ := exp (-(11 / 20))) (by norm_num) (by norm_num) hPs hPr.le hρ hdr (hTr1 x hx).2 hEs
    rw [hsc] at h
    have e : (10 : ℝ) ^ 4 * 2 ^ 2 / (1 / 100) = 4 * 10 ^ 6 := by norm_num
    rw [e] at h
    exact h
  · have hx0 : 0 ≤ x := by linarith
    have h1x : 0 < 1 + x := by linarith
    obtain ⟨hs1, -⟩ := hTs2 x hx
    obtain ⟨-, hr2⟩ := hTr2 x hx
    -- `√E_s ≥ P_s/(100(1 + x))`
    have hsq : Pstar as / (100 * (1 + x)) ≤ √(exp (asmW K K' βs ν (mZero K K' βs ν) x)) := by
      rw [Real.le_sqrt (by positivity) (exp_pos _).le]
      have e : (Pstar as / (100 * (1 + x))) ^ 2 = Pstar as ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := by
        rw [div_pow, mul_pow]; norm_num
      rw [e]; exact hs1
    have hr2' : exp (asmW K K' βr ν (mZero K K' βr ν) x) ≤ 96 * Pstar as ^ 2 / (1 + x) ^ 2 := by
      have hsq2 : Pstar ar ^ 2 ≤ (2 * Pstar as) ^ 2 := pow_le_pow_left₀ hPr.le hρ 2
      have : 24 * Pstar ar ^ 2 / (1 + x) ^ 2 ≤ 96 * Pstar as ^ 2 / (1 + x) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity); nlinarith
      linarith
    have hfac : 0 ≤ 10 ^ 4 * Pstar as / (1 + x) := by positivity
    have := mul_le_mul_of_nonneg_left hsq hfac
    have e : 10 ^ 4 * Pstar as / (1 + x) * (Pstar as / (100 * (1 + x))) =
        100 * Pstar as ^ 2 / (1 + x) ^ 2 := by field_simp; ring
    rw [e] at this
    have h96 : 96 * Pstar as ^ 2 / (1 + x) ^ 2 ≤ 100 * Pstar as ^ 2 / (1 + x) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Pstar as)]) (by positivity)
    linarith

end ThermoBlowup
