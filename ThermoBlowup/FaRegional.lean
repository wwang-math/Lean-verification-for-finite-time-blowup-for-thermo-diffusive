/-
Copyright (c) 2026. All rights reserved.

# The scaling column `F_a = (−xf', −xw' − 2)` and its derivative, region by region

The bounds used in Proposition `rc9:frames` and Corollary `rc9:fast` (paper lines 29352–29400 and
29452–29462), for the constructed family, with `P = P_b`, `x_c = x(−K)`, `x_Z = x(K)`:

* `cold_flux_bounds`, `cold_Fa_deriv`: on `[0, x_c]`, `m_ν|f'| ≤ 6μP`, `f' ≤ 0`, `m|w'| ≤ 2a + 2`,
  `m_ν|F_{a,u}'| ≤ CaμP`, `m|F_{a,v}'| ≤ Ca²`, from the flux forms of the profile equations;
* `strip_Fa_deriv`: `|F_a'| ≤ CaP²` on `[1/2, 2]`; `hot_Fa_fuel`: the hot fuel suppression;
* `edge_weights`: `m_ν(x_c) ≤ μ`, `m(x_c) ≤ 100a²/P`;
* `FaRegional`, `faRegional_at`, **`faRegional_family`**: all of these for the constructed family, and `f ≥ 1` on
  `[0, x_c]`, `|F_{a,v}'| ≤ 6`, `|F_{a,u}| + |F_{a,u}'| ≤ P^{−H}(1 + x)²` for `x ≥ x_Z`.
-/
import ThermoBlowup.FastColumnThm
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.EdgeLayerShape

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn ThermoBlowup.FimiSpec

/-! ### The derivatives of the scaling column -/

/-- `f''` from the fuel equation. -/
noncomputable def f2 (a μ ν : ℝ) (f f' w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * x * f' x - (μ - Real.exp (w x)) * f x) / ν

/-- `w''` from the temperature equation. -/
noncomputable def w2 (a ν : ℝ) (f w w' : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a

section Cold

variable {a μ ν P ε xc : ℝ} {f f' w w' : ℝ → ℝ}

/-- **The flux bounds of the profile on the cold side** `[0, x_c]`, `x_c ≤ 1`: with `0 ≤ f ≤ 2P`,
`E, Ef ≤ ε ≤ min(μ, μP, 1)`: `m_ν|f'| ≤ 6μP`, `f' ≤ 0`, `m|w'| ≤ 2a + 2`. -/
lemma cold_flux_bounds (hS : ∀ ξ, 0 ≤ ξ → PhysODE a μ ν f f' w w' ξ) (nf : f' 0 = 0)
    (nw : w' 0 = 0) (ha : 0 ≤ a) (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hP : 0 ≤ P)
    (hxc : xc ≤ 1) (hf : ∀ x ∈ Icc 0 xc, 0 ≤ f x ∧ f x ≤ 2 * P)
    (hE : ∀ x ∈ Icc 0 xc, Real.exp (w x) ≤ ε ∧ Real.exp (w x) * f x ≤ ε) (hε1 : ε ≤ 1)
    (hεμ : ε ≤ μ) (hεP : ε ≤ μ * P) :
    ∀ x ∈ Icc 0 xc, ouW (a / ν) x * |f' x| ≤ 6 * (μ * P) ∧ f' x ≤ 0 ∧
      ouW a x * |w' x| ≤ 2 * a + 2 := by
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hμP : 0 ≤ μ * P := mul_nonneg hμ0 hP
  have hW1 : ∀ b x : ℝ, 0 ≤ b → ouW b x ≤ 1 := by
    intro b x hb
    unfold ouW
    rw [Real.exp_le_one_iff]
    have : 0 ≤ b * x ^ 2 / 2 := by positivity
    linarith
  have hd1 : ∀ x ∈ Icc 0 xc, HasDerivAt (fun x => ouW (a / ν) x * f' x)
      (ouW (a / ν) x * (ν⁻¹ * (Real.exp (w x) * f x - μ * f x))) x := by
    intro x hx
    have h := (hasDerivAt_ouW (a / ν) x).mul (hS x hx.1).2.1
    refine h.congr_deriv ?_
    field_simp
    ring
  have hd2 : ∀ x ∈ Icc 0 xc, HasDerivAt (fun x => ouW a x * w' x)
      (ouW a x * (2 * a - ν⁻¹ * (Real.exp (w x) * f x))) x := by
    intro x hx
    have h := (hasDerivAt_ouW a x).mul (hS x hx.1).2.2.2
    refine h.congr_deriv ?_
    rw [one_div]
    ring
  intro x hx
  have hsub : Icc 0 x ⊆ Icc 0 xc := Icc_subset_Icc_right hx.2
  have h0 : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx.1⟩
  have hxx : x ∈ Icc 0 x := ⟨hx.1, le_rfl⟩
  have hx1 : x ≤ 1 := hx.2.trans hxc
  have hmν := ouW_pos (a / ν) x
  have hm := ouW_pos a x
  refine ⟨?_, ?_, ?_⟩
  · have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd1 t (hsub ht)).hasDerivWithinAt) (C := 6 * (μ * P)) (fun t ht => ?_) h0 hxx
    · rw [nf, mul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos hmν, abs_of_nonneg hx.1] at h
      refine h.trans (mul_le_of_le_one_right (by positivity) hx1)
    · obtain ⟨g1, g2⟩ := hf t (hsub ht)
      obtain ⟨g3, g4⟩ := hE t (hsub ht)
      have g5 : 0 ≤ Real.exp (w t) * f t := mul_nonneg (Real.exp_pos _).le g1
      have g6 : 0 ≤ μ * f t := mul_nonneg hμ0 g1
      have g7 : μ * f t ≤ μ * (2 * P) := mul_le_mul_of_nonneg_left g2 hμ0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ouW_pos _ _), abs_mul, abs_of_pos hLi]
      have g8 : |Real.exp (w t) * f t - μ * f t| ≤ 3 * (μ * P) := by
        rw [abs_le]; constructor <;> linarith
      have g9 : ν⁻¹ * |Real.exp (w t) * f t - μ * f t| ≤ 2 * (3 * (μ * P)) :=
        mul_le_mul hL2 g8 (abs_nonneg _) (by norm_num)
      calc ouW (a / ν) t * (ν⁻¹ * |Real.exp (w t) * f t - μ * f t|) ≤ 1 * (2 * (3 * (μ * P))) :=
            mul_le_mul (hW1 _ _ (by positivity)) g9 (by positivity) zero_le_one
        _ = 6 * (μ * P) := by ring
  · have hanti : AntitoneOn (fun x => ouW (a / ν) x * f' x) (Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht => (hd1 t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hd1 t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' := hsub (interior_subset ht)
      rw [(hd1 t ht').deriv]
      obtain ⟨g1, g2⟩ := hf t ht'
      obtain ⟨g3, g4⟩ := hE t ht'
      refine mul_nonpos_of_nonneg_of_nonpos (ouW_pos _ _).le
        (mul_nonpos_of_nonneg_of_nonpos hLi.le ?_)
      have := mul_le_mul_of_nonneg_right (g3.trans hεμ) g1
      linarith
    have h := hanti h0 hxx hx.1
    simp only [nf, mul_zero] at h
    exact nonpos_of_mul_nonpos_right h hmν
  · have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd2 t (hsub ht)).hasDerivWithinAt) (C := 2 * a + 2) (fun t ht => ?_) h0 hxx
    · rw [nw, mul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos hm, abs_of_nonneg hx.1] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) hx1)
    · obtain ⟨g1, g2⟩ := hf t (hsub ht)
      obtain ⟨g3, g4⟩ := hE t (hsub ht)
      have g5 : 0 ≤ Real.exp (w t) * f t := mul_nonneg (Real.exp_pos _).le g1
      have g6 : ν⁻¹ * (Real.exp (w t) * f t) ≤ 2 * 1 :=
        mul_le_mul hL2 (g4.trans hε1) g5 (by norm_num)
      have g7 : 0 ≤ ν⁻¹ * (Real.exp (w t) * f t) := mul_nonneg hLi.le g5
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ouW_pos _ _)]
      calc ouW a t * |2 * a - ν⁻¹ * (Real.exp (w t) * f t)| ≤ 1 * (2 * a + 2) := by
            refine mul_le_mul (hW1 _ _ ha) ?_ (abs_nonneg _) zero_le_one
            rw [abs_le]; constructor <;> linarith
        _ = 2 * a + 2 := one_mul _

/-- **The derivative of the scaling column on the cold side**: `m_ν|F_{a,u}'| ≤ 20aμP`,
`m|F_{a,v}'| ≤ 10a²`, `F_{a,u}' = −(f' + xf'')`, `F_{a,v}' = −(w' + xw'')`. -/
lemma cold_Fa_deriv (hS : ∀ ξ, 0 ≤ ξ → PhysODE a μ ν f f' w w' ξ) (nf : f' 0 = 0)
    (nw : w' 0 = 0) (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hP : 0 ≤ P)
    (hxc : xc ≤ 1) (hf : ∀ x ∈ Icc 0 xc, 0 ≤ f x ∧ f x ≤ 2 * P)
    (hE : ∀ x ∈ Icc 0 xc, Real.exp (w x) ≤ ε ∧ Real.exp (w x) * f x ≤ ε) (hε1 : ε ≤ 1)
    (hεμ : ε ≤ μ) (hεP : ε ≤ μ * P) :
    ∀ x ∈ Icc 0 xc, ouW (a / ν) x * |f' x + x * f2 a μ ν f f' w x| ≤ 24 * a * (μ * P) ∧
      ouW a x * |w' x + x * w2 a ν f w w' x| ≤ 14 * a ^ 2 := by
  intro x hx
  obtain ⟨h1, -, h3⟩ := cold_flux_bounds hS nf nw (by linarith) hν1 hμ0 hP hxc hf hE hε1 hεμ hεP
    x hx
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hμP : 0 ≤ μ * P := mul_nonneg hμ0 hP
  have hx1 : x ≤ 1 := hx.2.trans hxc
  have hx0 : 0 ≤ x := hx.1
  have hm1 : ∀ b : ℝ, 0 ≤ b → ouW b x ≤ 1 := by
    intro b hb
    unfold ouW
    rw [Real.exp_le_one_iff]
    have : 0 ≤ b * x ^ 2 / 2 := by positivity
    linarith
  obtain ⟨g1, g2⟩ := hf x hx
  obtain ⟨g3, g4⟩ := hE x hx
  have g5 : 0 ≤ Real.exp (w x) * f x := mul_nonneg (Real.exp_pos _).le g1
  have g6 : 0 ≤ μ * f x := mul_nonneg hμ0 g1
  have g7 : μ * f x ≤ μ * (2 * P) := mul_le_mul_of_nonneg_left g2 hμ0
  have hmν := ouW_pos (a / ν) x
  have hm := ouW_pos a x
  constructor
  · have e : f' x + x * f2 a μ ν f f' w x = f' x + ν⁻¹ * (a * x ^ 2 * f' x) +
        ν⁻¹ * (x * (Real.exp (w x) * f x - μ * f x)) := by
      unfold f2; field_simp; ring
    have k1 : |ν⁻¹ * (a * x ^ 2 * f' x)| ≤ 2 * (a * |f' x|) := by
      rw [abs_mul, abs_of_pos hLi, abs_mul, abs_of_nonneg (by positivity)]
      have : a * x ^ 2 * |f' x| ≤ a * |f' x| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hx0 hx1)
      exact mul_le_mul hL2 this (by positivity) (by norm_num)
    have k2 : |ν⁻¹ * (x * (Real.exp (w x) * f x - μ * f x))| ≤ 6 * (μ * P) := by
      rw [abs_mul, abs_of_pos hLi, abs_mul, abs_of_nonneg hx0]
      have g8 : |Real.exp (w x) * f x - μ * f x| ≤ 3 * (μ * P) := by
        rw [abs_le]; constructor <;> linarith
      have g9 : x * |Real.exp (w x) * f x - μ * f x| ≤ 1 * (3 * (μ * P)) :=
        mul_le_mul hx1 g8 (abs_nonneg _) zero_le_one
      have := mul_le_mul hL2 g9 (by positivity) (by norm_num)
      linarith
    have k3 : |f' x + x * f2 a μ ν f f' w x| ≤ 3 * a * |f' x| + 6 * (μ * P) := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (f' x) (ν⁻¹ * (a * x ^ 2 * f' x))
      have h4 : |f' x| ≤ a * |f' x| := le_mul_of_one_le_left (abs_nonneg _) ha
      linarith
    have k4 := mul_le_mul_of_nonneg_left k3 hmν.le
    have k5 : ouW (a / ν) x * (6 * (μ * P)) ≤ 1 * (6 * (μ * P)) :=
      mul_le_mul_of_nonneg_right (hm1 _ (by positivity)) (by positivity)
    have k6 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3 * a)
    have k7 : μ * P ≤ a * (μ * P) := le_mul_of_one_le_left hμP ha
    linarith
  · have e : w' x + x * w2 a ν f w w' x = w' x + a * x ^ 2 * w' x +
        x * (2 * a - ν⁻¹ * (Real.exp (w x) * f x)) := by
      unfold w2; rw [one_div]; ring
    have g6 : ν⁻¹ * (Real.exp (w x) * f x) ≤ 2 * 1 :=
      mul_le_mul hL2 (g4.trans hε1) g5 (by norm_num)
    have g7 : 0 ≤ ν⁻¹ * (Real.exp (w x) * f x) := mul_nonneg hLi.le g5
    have k1 : |a * x ^ 2 * w' x| ≤ a * |w' x| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hx0 hx1)
    have k2 : |x * (2 * a - ν⁻¹ * (Real.exp (w x) * f x))| ≤ 2 * a + 2 := by
      rw [abs_mul, abs_of_nonneg hx0]
      have g8 : |2 * a - ν⁻¹ * (Real.exp (w x) * f x)| ≤ 2 * a + 2 := by
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul hx1 g8 (abs_nonneg _) zero_le_one
      linarith
    have k3 : |w' x + x * w2 a ν f w w' x| ≤ 2 * a * |w' x| + (2 * a + 2) := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (w' x) (a * x ^ 2 * w' x)
      have h4 : |w' x| ≤ a * |w' x| := le_mul_of_one_le_left (abs_nonneg _) ha
      linarith
    have k4 := mul_le_mul_of_nonneg_left k3 hm.le
    have k5 : ouW a x * (2 * a + 2) ≤ 1 * (2 * a + 2) :=
      mul_le_mul_of_nonneg_right (hm1 _ (by linarith)) (by linarith)
    have k6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * a)
    have k7 : a ≤ a ^ 2 := le_self_pow₀ ha (by norm_num)
    have k8 : 1 ≤ a ^ 2 := one_le_pow₀ ha
    linarith

end Cold

/-- `F_{a,u} = −xf'` and `F_{a,v} = −xw' − 2` have the derivatives `−(f' + xf'')`, `−(w' + xw'')`. -/
lemma Fa_hasDerivAt {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {x : ℝ} (h : PhysODE a μ ν f f' w w' x) :
    HasDerivAt (fun x => -(x * f' x)) (-(f' x + x * f2 a μ ν f f' w x)) x ∧
      HasDerivAt (fun x => -(x * w' x) - 2) (-(w' x + x * w2 a ν f w w' x)) x := by
  constructor
  · refine (((hasDerivAt_id' x).mul h.2.1).neg).congr_deriv ?_
    unfold f2; ring
  · refine ((((hasDerivAt_id' x).mul h.2.2.2).neg).sub_const 2).congr_deriv ?_
    unfold w2; ring

/-! ### The regional bounds of the scaling column for the constructed family -/

/-- The profile hypotheses `DirectHypM M` hold at the scale `Q = P_max`, and `P_b/2 ≤ Q ≤ 2P_b`. -/
theorem direct_at_Pb {M : ℝ} (hM : 10 ≤ M) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ Q : ℝ, DirectHypM M (refA ν β) ν (refMu ν β) Q innerC0 Cq
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) ∧
        Dyn.refP ν β / 2 ≤ Q ∧ Q ≤ 2 * Dyn.refP ν β := by
  obtain ⟨Cq, hCq, βD, hD⟩ := directHypM_family canonColdFamily hM
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨Cq, hCq, max βD βC, fun β hβ ν hν1 hν2 => ?_⟩
  obtain ⟨hβD, hβC⟩ := max_le_iff.mp hβ
  have F0 := hC β hβC ν ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Q, H, ⟨ξm, hξm, hEm⟩, -⟩ := hD β hβD ν hν1 hν2
  have hQe : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) H.hPa.1
  have hQeq : Q = ThermoBlowup.refP canonK canonK' ν β := by
    have hwm : ∀ ξ ≥ 0, asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξ ≤
        asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
      intro ξ hξ
      have h1 := (H.hE ξ hξ).2
      rw [← hEm] at h1
      unfold profE at h1
      rw [max_eq_left hξ, max_eq_left hξm] at h1
      exact Real.exp_le_exp.mp h1
    unfold ThermoBlowup.refP
    rw [refWmax_eq hξm hwm]
    have h2 : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) =
        ν * Q ^ 2 / 2 := by
      rw [← hEm]; unfold profE; rw [max_eq_left hξm]
    rw [h2, show 2 * (ν * Q ^ 2 / 2) / ν = Q ^ 2 by field_simp, Real.sqrt_sq hQe.le]
  exact ⟨Q, H, by rw [hQeq]; exact F0.hP.1, by rw [hQeq]; exact F0.hP.2⟩

/-- **The regional bounds of the scaling column** `F_a = (−xf', −xw' − 2)` and of its derivative
`F_a' = (−(f' + xf''), −(w' + xw''))`, with the edge weights. -/
structure FaRegional (a P μ ν H K : ℝ) (f f' w w' : ℝ → ℝ) : Prop where
  ode : ∀ x, 0 ≤ x → PhysODE a μ ν f f' w w' x
  nf : f' 0 = 0
  nw : w' 0 = 0
  val : ∀ x, 0 ≤ x → |x * f' x| ≤ 30 * P * (1 + x) ∧ |x * w' x + 2| ≤ 30 * P * (1 + x)
  cold : ∀ x ∈ Icc 0 (cutPoint (-K) P), 1 ≤ f x ∧
    ouW (a / ν) x * |f' x + x * f2 a μ ν f f' w x| ≤ 72 * a * (μ * P) ∧
    ouW a x * |w' x + x * w2 a ν f w w' x| ≤ 14 * a ^ 2
  strip : ∀ x ∈ Icc (1 / 2 : ℝ) 2, |f' x + x * f2 a μ ν f f' w x| +
    |w' x + x * w2 a ν f w w' x| ≤ 2000 * a * P ^ 2
  hot : ∀ x, cutPoint K P ≤ x → |w' x + x * w2 a ν f w w' x| ≤ 6 ∧
    |x * f' x| + |f' x + x * f2 a μ ν f f' w x| ≤ P ^ (-H) * (1 + x) ^ 2
  wν : ouW (a / ν) (cutPoint (-K) P) ≤ μ
  w1 : ouW a (cutPoint (-K) P) ≤ 100 * a ^ 2 / P
  hμ : P ^ (-3 : ℝ) ≤ μ

/-- The two edge weights at `x_c = 1 − δ`, `aδ ≤ 1`. -/
lemma edge_weights {a P μ ν δ : ℝ} (ha : 50000 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hδ : a * δ ≤ 1) (hP : 0 < P) (hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2))
    (hμ : |μ - a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))))) :
    ouW (a / ν) (1 - δ) ≤ μ ∧ ouW a (1 - δ) ≤ 100 * a ^ 2 / P := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 7.4 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    have := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
    linarith
  have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
  constructor
  · obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(a / (2 * ν))) := ⟨_, rfl⟩
    rw [← hE] at hμ
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hs1 : 1 ≤ √(2 * a / (π * ν)) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ (by positivity)]
      have h1 : π * ν ≤ 4 * 1 := mul_le_mul Real.pi_le_four hν2 hν0.le (by norm_num)
      linarith
    obtain ⟨A, hA⟩ : ∃ A, A = a * √(2 * a / (π * ν)) * E := ⟨_, rfl⟩
    rw [← hA] at hμ
    have hA1 : a * E ≤ A := by
      rw [hA]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha0.le hs1) hE0.le
    have hA0 : 0 ≤ A := le_trans (by positivity) hA1
    have h5 : 5 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hA0
    have h7 := (abs_le.mp hμ).1
    have h8 : 8 * E ≤ μ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) ≤ a) hE0.le
      linarith
    refine le_trans ?_ h8
    unfold ouW
    have h9 : -(a / ν * (1 - δ) ^ 2 / 2) ≤ 2 + -(a / (2 * ν)) := by
      have h10 : a / ν * (1 - 2 * δ) ≤ a / ν * (1 - δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h11 : a / ν * δ ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hν0]; linarith
      have h12 : a / (2 * ν) = a / ν / 2 := by field_simp
      rw [h12]
      linarith
    calc Real.exp (-(a / ν * (1 - δ) ^ 2 / 2)) ≤ Real.exp (2 + -(a / (2 * ν))) :=
          Real.exp_le_exp.mpr h9
      _ = Real.exp 2 * E := by rw [Real.exp_add, hE]
      _ ≤ 8 * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
  · unfold ouW
    have h9 : -(a * (1 - δ) ^ 2 / 2) ≤ 1 + -(a / 2) := by
      have h10 := mul_le_mul_of_nonneg_left hsq ha0.le
      linarith
    have h1 : Real.exp (-(a / 2)) * P ≤ 4 * (1 + a) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hPa (Real.exp_pos (-(a / 2))).le
      have h3 : Real.exp (-(a / 2)) * (4 * (1 + a) ^ 2 * Real.exp (a / 2)) = 4 * (1 + a) ^ 2 := by
        rw [mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    have h2 : 4 * (1 + a) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    rw [le_div_iff₀ hP]
    calc Real.exp (-(a * (1 - δ) ^ 2 / 2)) * P ≤ Real.exp (1 + -(a / 2)) * P :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h9) hP.le
      _ = Real.exp 1 * (Real.exp (-(a / 2)) * P) := by rw [Real.exp_add]; ring
      _ ≤ 2.72 * (16 * a ^ 2) := mul_le_mul he1 (h1.trans h2) (by positivity) (by norm_num)
      _ ≤ 100 * a ^ 2 := by linarith [sq_nonneg a]

/-- The strip bound of `F_a'` from the values. -/
lemma strip_Fa_deriv {a μ ν P x fx f'x w'x E : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P)
    (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hx : x ∈ Icc (1 / 2 : ℝ) 2)
    (h1 : |x * f'x| ≤ 30 * P * (1 + x)) (h2 : |x * w'x + 2| ≤ 30 * P * (1 + x)) (hf0 : 0 ≤ fx)
    (hf : fx ≤ 6 * P) (hE0 : 0 ≤ E) (hEf : E * fx ≤ 100 * P ^ 2) :
    |f'x + x * ((a * x * f'x - (μ - E) * fx) / ν)| +
      |w'x + x * (a * x * w'x - 1 / ν * E * fx + 2 * a)| ≤ 2000 * a * P ^ 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x := by linarith
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
  have haP : P ^ 2 ≤ a * P ^ 2 := le_mul_of_one_le_left (by positivity) ha
  have haP' : a * P ≤ a * P ^ 2 := mul_le_mul_of_nonneg_left hP2 (by linarith)
  have haP'' : a ≤ a * P := le_mul_of_one_le_right (by linarith) hP
  have h90 : 30 * P * (1 + x) ≤ 90 * P := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + x ≤ 3) (by linarith : 0 ≤ 30 * P)
    linarith
  have hEf0 : 0 ≤ E * fx := mul_nonneg hE0 hf0
  -- the first derivatives
  have hf' : |f'x| ≤ 180 * P := by
    rw [abs_mul, abs_of_pos hx0] at h1
    have := mul_le_mul_of_nonneg_right hx1 (abs_nonneg f'x)
    linarith
  have hw'' : |x * w'x| ≤ 92 * P := by
    have := abs_sub (x * w'x + 2) 2
    rw [add_sub_cancel_right, abs_two] at this
    linarith
  have hw' : |w'x| ≤ 184 * P := by
    rw [abs_mul, abs_of_pos hx0] at hw''
    have := mul_le_mul_of_nonneg_right hx1 (abs_nonneg w'x)
    linarith
  have hμf : μ * fx ≤ 1 * (6 * P) := mul_le_mul hμ1 hf hf0 zero_le_one
  have hμf0 : 0 ≤ μ * fx := mul_nonneg hμ0 hf0
  -- the fuel
  have k1 : |x * ((a * x * f'x - (μ - E) * fx) / ν)| ≤ 2 * (2 * (a * (90 * P)) +
      2 * (6 * P + 100 * P ^ 2)) := by
    have e : x * ((a * x * f'x - (μ - E) * fx) / ν) =
        ν⁻¹ * (x * (a * (x * f'x)) + x * (E * fx - μ * fx)) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hLi]
    refine mul_le_mul hL2 ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by norm_num)
    · rw [abs_mul, abs_of_pos hx0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
      exact mul_le_mul hx2 (mul_le_mul_of_nonneg_left (h1.trans h90) (by linarith))
        (by positivity) (by norm_num)
    · rw [abs_mul, abs_of_pos hx0]
      refine mul_le_mul hx2 ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]; constructor <;> linarith
  -- the temperature
  have k2 : |x * (a * x * w'x - 1 / ν * E * fx + 2 * a)| ≤ 2 * (a * (92 * P)) +
      2 * (2 * (100 * P ^ 2) + 2 * a) := by
    have e : x * (a * x * w'x - 1 / ν * E * fx + 2 * a) =
        x * (a * (x * w'x)) + x * (2 * a - ν⁻¹ * (E * fx)) := by rw [one_div]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hx0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
      exact mul_le_mul hx2 (mul_le_mul_of_nonneg_left hw'' (by linarith))
        (by positivity) (by norm_num)
    · rw [abs_mul, abs_of_pos hx0]
      refine mul_le_mul hx2 ?_ (abs_nonneg _) (by norm_num)
      have h3 : ν⁻¹ * (E * fx) ≤ 2 * (100 * P ^ 2) := mul_le_mul hL2 hEf hEf0 (by norm_num)
      have h4 : 0 ≤ ν⁻¹ * (E * fx) := mul_nonneg hLi.le hEf0
      rw [abs_le]; constructor <;> linarith
  have k3 := abs_add_le f'x (x * ((a * x * f'x - (μ - E) * fx) / ν))
  have k4 := abs_add_le w'x (x * (a * x * w'x - 1 / ν * E * fx + 2 * a))
  linarith

/-- The hot bound of the fuel component of `F_a` and `F_a'`. -/
lemma hot_Fa_fuel {a μ ν P B x fx f'x E : ℝ} (ha : 1 ≤ a) (haP : a ≤ P)
    (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hx : 1 ≤ x)
    (h1 : |x * f'x| ≤ 5 * P * fx) (hf0 : 0 ≤ fx) (hf : fx ≤ P ^ (-B) * (1 + x))
    (hE0 : 0 ≤ E) (hE : E ≤ 6 * P ^ 2 / x ^ 2) :
    |x * f'x| + |f'x + x * ((a * x * f'x - (μ - E) * fx) / ν)| ≤
      40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hP1 : 1 ≤ P := ha.trans haP
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hf' : |f'x| ≤ |x * f'x| := by
    rw [abs_mul, abs_of_pos hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx
  have hEx : x * E ≤ 6 * P ^ 2 := by
    have h2 : 6 * P ^ 2 / x ^ 2 ≤ 6 * P ^ 2 / x := by
      refine div_le_div_of_nonneg_left (by positivity) hx0 ?_
      rw [pow_two]; exact le_mul_of_one_le_left hx0.le hx
    have h3 := mul_le_mul_of_nonneg_left (hE.trans h2) hx0.le
    rwa [mul_div_cancel₀ _ hx0.ne'] at h3
  have k1 : |x * ((a * x * f'x - (μ - E) * fx) / ν)| ≤
      2 * (P * (x * (5 * P * fx)) + (x * fx + 6 * P ^ 2 * fx)) := by
    have e : x * ((a * x * f'x - (μ - E) * fx) / ν) =
        ν⁻¹ * (a * (x * (x * f'x)) + (x * E * fx - x * (μ * fx))) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hLi]
    refine mul_le_mul hL2 ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by norm_num)
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a), abs_mul, abs_of_pos hx0]
      exact mul_le_mul haP (mul_le_mul_of_nonneg_left h1 hx0.le) (by positivity) hP0.le
    · have h2 : x * E * fx ≤ 6 * P ^ 2 * fx := mul_le_mul_of_nonneg_right hEx hf0
      have h3 : 0 ≤ x * E * fx := by positivity
      have h4 : x * (μ * fx) ≤ x * (1 * fx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ1 hf0) hx0.le
      have h5 : 0 ≤ x * (μ * fx) := by positivity
      rw [abs_le]; constructor <;> linarith
  have k2 := abs_add_le f'x (x * ((a * x * f'x - (μ - E) * fx) / ν))
  -- everything is at most `40P²(1 + x)f`
  have hxf : 0 ≤ x * fx := mul_nonneg hx0.le hf0
  have m1 : fx ≤ x * fx := le_mul_of_one_le_left hf0 hx
  have m2 : P * fx ≤ P ^ 2 * (x * fx) := mul_le_mul hP2 m1 hf0 (by positivity)
  have m3 : x * fx ≤ P ^ 2 * (x * fx) := le_mul_of_one_le_left hxf hP21
  have m4 : P ^ 2 * fx ≤ P ^ 2 * (x * fx) := mul_le_mul_of_nonneg_left m1 (by positivity)
  have m5 : |x * f'x| + |f'x + x * ((a * x * f'x - (μ - E) * fx) / ν)| ≤
      40 * P ^ 2 * (x * fx) := by linarith
  refine m5.trans ?_
  have hPB : 0 < P ^ (-B) := Real.rpow_pos_of_pos hP0 _
  have m6 : x * fx ≤ (1 + x) * (P ^ (-B) * (1 + x)) :=
    mul_le_mul (by linarith) hf hf0 (by linarith)
  calc 40 * P ^ 2 * (x * fx) ≤ 40 * P ^ 2 * ((1 + x) * (P ^ (-B) * (1 + x))) :=
        mul_le_mul_of_nonneg_left m6 (by positivity)
    _ = 40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
/-- **The regional bounds of the scaling column for the constructed family**, for every order `H` and
every cut `K ≥ 20(H + 10) + 700`. -/
theorem faRegional_at {H K : ℝ} (hH : 0 ≤ H) (hK : 20 * (H + 10) + 700 ≤ K) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      FaRegional (refA ν β) (Dyn.refP ν β) (refMu ν β) ν H K
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨Cq, hCq, βD, hD⟩ := direct_at_Pb (M := 2 * K + 10) (by linarith)
  obtain ⟨βF, hF⟩ := fastProfile_family (H₁ := 4) (Kc := K) (by norm_num) (by linarith)
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨CFa, -, βa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βh, hh⟩ := hot_profile_family canonColdFamily (B := H + 10) (by linarith)
  obtain ⟨βt, ht⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (8 * Cq * 3 ^ 6) 6
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (3 * K + 6) 2
  refine ⟨max (max (max βD βF) (max βC βS)) (max (max βa βh) (max (max βt βM)
    (max (max βZ βA) (max (max P₁ P₂) (max (Real.exp (2 * K + 100)) (4 * 10 ^ 5)))))),
    fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβD, hβF⟩, hβC, hβS⟩, ⟨hβa, hβh⟩, ⟨hβt, hβM⟩, ⟨hβZ, hβA⟩, ⟨hβ1, hβ2⟩, hβ3, hβ4⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hC β hβC ν hνI
  have FP := hF β hβF ν hν1 hν2
  obtain ⟨Q, HQ, hQ1, hQ2⟩ := hD β hβD ν hν1 hν2
  have hSt := hS β hβS ν hνI
  obtain ⟨hval, -, -⟩ := hFa β hβa ν hνI
  obtain ⟨hα, hhot⟩ := hh β hβh ν hνI
  obtain ⟨-, -, hth⟩ := ht β hβt ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have Fa := hA β hβA ν hνI _ hy hy0
  have hmu := hM β hβM ν hνI _ hy
  obtain ⟨a, haeq⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  obtain ⟨P, hPeq⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨μ, hμeq⟩ : ∃ μ, μ = refMu ν β := ⟨_, rfl⟩
  have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hPeq]; rfl
  have hPst' : Pstar (famA canonK canonK' ν β) = P := by rw [hPeq]; rfl
  have haa : (mZero canonK canonK' β ν).2.2.2.1 = a := by rw [haeq]; rfl
  have hmm : mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 = μ := by
    rw [hμeq, haeq]; rfl
  rw [← haeq, ← hPeq, ← hμeq] at FP
  rw [← haeq, ← hμeq] at HQ
  rw [← hPeq] at hQ1 hQ2
  rw [haa] at hα
  rw [hmm] at hα
  rw [hPst] at hval hhot
  rw [hPst'] at hth
  rw [haa] at hhot hmu
  rw [hmm] at hhot hmu
  rw [← haeq, ← hPeq, ← hμeq]
  have hode : ∀ x, 0 ≤ x → PhysODE a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x := by
    intro x hx
    have := hSt.ode x hx
    rw [haeq, hμeq]; exact this
  -- scales
  have ha : 50000 ≤ a := by rw [haeq]; exact F0.ha
  have hPβ : β ≤ P := by rw [hPeq]; exact F0.hPβ
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have haP : a ≤ P := FP.haP
  have halog : a ≤ 3 * Real.log P := by
    have h1 : a ≤ 3 * Real.log β := by rw [haeq]; exact F0.halog
    have h2 := Real.log_le_log (by linarith) hPβ
    linarith
  have hlog : 2 * K + 100 ≤ Real.log P := by
    rw [← Real.log_exp (2 * K + 100)]
    exact Real.log_le_log (Real.exp_pos _) (hβ3.trans hPβ)
  have hlog0 : 0 < Real.log P := by linarith
  obtain ⟨c1, c2⟩ := innerC0_bounds
  have hKl : 1000 ≤ K * Real.log P := by
    have := mul_le_mul (by linarith : (700 : ℝ) ≤ K) (by linarith : (100 : ℝ) ≤ Real.log P)
      (by norm_num) hK0.le
    linarith
  have hQ0 : 0 < Q := by linarith
  have hEeq : ∀ x, 0 ≤ x → profE canonK canonK' β ν (mZero canonK canonK' β ν) x =
      Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    intro x hx; unfold profE; rw [max_eq_left hx]
  have hcm : cutPoint (-K) P = 1 + (-(K * Real.log P) - innerC0) / P := by
    unfold cutPoint; rw [neg_mul]
  -- the lower bound of `μ`
  have hμlow : P ^ (-3 : ℝ) ≤ μ := by
    refine le_trans ?_ HQ.hμ.1
    have h1 : Q ^ (-2 : ℝ) ≤ Q ^ (-(1 / ν)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
      linarith
    have h2 : (2 * P) ^ (-2 : ℝ) ≤ Q ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hQ0 hQ2 (by norm_num)
    have h3 : (2 * P) ^ (-2 : ℝ) = (4 * P ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]; congr 1; ring
    have h4 : P ^ (-3 : ℝ) = (P ^ 3)⁻¹ := by
      rw [Real.rpow_neg hP0.le]; congr 1
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4]
    refine le_trans ?_ (div_le_div_of_nonneg_right (h2.trans h1) (by norm_num))
    rw [h3, ← one_div, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right (hβ4.trans hPβ) (sq_nonneg P)
    have h6 : P * P ^ 2 = P ^ 3 := by ring
    linarith
  have hμ0 : 0 ≤ μ := FP.hμ0
  have hμ1 : μ ≤ 1 := FP.hμ1
  -- the fuel values
  have hf0 : ∀ x, 0 ≤ x → 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    fun x hx => (HQ.henv x hx).1
  have hEf : ∀ x, 0 ≤ x → Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 100 * P ^ 2 := by
    intro x hx
    have := (FP.hF x hx).2
    rw [← hEeq x hx]
    simp only [max_eq_left hx] at this
    exact this
  -- the cold side
  have hε : P ^ (-(4 : ℝ)) ≤ P ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hε0 : 0 < P ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hP0 _
  have hεμ : P ^ (-(4 : ℝ)) ≤ μ := hε.trans hμlow
  have hxc1 : cutPoint (-K) P ≤ 1 := by rw [hcm]; exact FP.hxc.2
  have hδ : cutPoint (-K) P = 1 - (K * Real.log P + innerC0) / P := by rw [hcm]; ring
  -- the cut lies in the cold region of the scale `Q`
  have hlogQ1 : Real.log P - 1 ≤ Real.log Q := by
    have h1 := Real.log_le_log (by positivity) hQ1
    rw [Real.log_div hP0.ne' (by norm_num)] at h1
    linarith [Real.log_two_lt_d9]
  have hη : ∃ η, η = innerC0 + Q * (cutPoint (-K) P - 1) ∧ η ≤ -400 ∧
      |η| ≤ (2 * K + 10) * Real.log Q := by
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hδ]
      have h1 : P / 2 * ((K * Real.log P + innerC0) / P) ≤ Q * ((K * Real.log P + innerC0) / P) :=
        mul_le_mul_of_nonneg_right hQ1 (div_nonneg (by linarith) hP0.le)
      have h2 : P / 2 * ((K * Real.log P + innerC0) / P) = (K * Real.log P + innerC0) / 2 := by
        field_simp
      have h3 : Q * (1 - (K * Real.log P + innerC0) / P - 1) =
          -(Q * ((K * Real.log P + innerC0) / P)) := by ring
      rw [h3]; linarith
    · rw [hδ]
      have h1 : Q * ((K * Real.log P + innerC0) / P) ≤
          2 * P * ((K * Real.log P + innerC0) / P) :=
        mul_le_mul_of_nonneg_right hQ2 (div_nonneg (by linarith) hP0.le)
      have h2 : 2 * P * ((K * Real.log P + innerC0) / P) = 2 * (K * Real.log P + innerC0) := by
        field_simp
      have h3 : Q * (1 - (K * Real.log P + innerC0) / P - 1) =
          -(Q * ((K * Real.log P + innerC0) / P)) := by ring
      have h4 : 0 ≤ Q * ((K * Real.log P + innerC0) / P) :=
        mul_nonneg hQ0.le (div_nonneg (by linarith) hP0.le)
      have h5 : 2 * (K * Real.log P) + 6 ≤ (2 * K + 10) * Real.log Q := by
        have h6 := mul_le_mul_of_nonneg_left hlogQ1 (by linarith : 0 ≤ 2 * K + 10)
        linarith
      rw [h3, abs_le]
      constructor <;> linarith
  obtain ⟨η, hηd, hη400, hηM⟩ := hη
  have hfxc : 1 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) (cutPoint (-K) P) := by
    have h1 := HQ.hH2 η hηM
    have h2 : 1 + (η - innerC0) / Q = cutPoint (-K) P := by rw [hηd]; field_simp; ring
    rw [h2] at h1
    have h3 := (abs_nonneg (profE canonK canonK' β ν (mZero canonK canonK' β ν)
      (cutPoint (-K) P) / (ν * Q ^ 2) - innerQ η))
    have h4 := innerTheta_neg_ge (Z := -η) (by linarith)
    rw [neg_neg] at h4
    have h5 : Cq * a ^ 6 / Q ≤ 1 / 4 := by
      rw [div_le_iff₀ hQ0]
      have h6 := hP₁ P (hβ1.trans hPβ)
      have h7 : a ^ 6 ≤ (3 * Real.log P) ^ 6 := pow_le_pow_left₀ (by linarith) halog 6
      have h8 := mul_le_mul_of_nonneg_left h7 hCq.le
      have h9 : 8 * Cq * 3 ^ 6 * Real.log P ^ 6 = 8 * (Cq * (3 * Real.log P) ^ 6) := by ring
      linarith
    have h6 : Cq * a ^ 6 / Q * (1 + |η|) ≤ 1 / 4 * (1 + |η|) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    rw [abs_of_neg (by linarith : η < 0)] at h1 h6
    have h7 := (abs_le.mp (le_of_add_le_of_nonneg_right h1 h3)).1
    linarith
  have hf6 : ∀ x ∈ Icc (0 : ℝ) 2,
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 6 * P := by
    intro x hx
    have h1 := (HQ.henv x hx.1).2
    have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ 3 := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by norm_num)
        _ = 1 + x := Real.rpow_one _
        _ ≤ 3 := by linarith [hx.2]
    have h3 := mul_le_mul (HQ.hf0.trans hQ2) h2 (Real.rpow_nonneg (by linarith [hx.1]) _)
      (by linarith)
    linarith
  have hcoldf : ∀ x ∈ Icc 0 (cutPoint (-K) P),
      0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 2 * (3 * P) := by
    intro x hx
    refine ⟨(hf0 x hx.1).le, ?_⟩
    have := hf6 x ⟨hx.1, by linarith [hx.2]⟩
    linarith
  have hcoldE : ∀ x ∈ Icc 0 (cutPoint (-K) P),
      Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤ P ^ (-(4 : ℝ)) ∧
      Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ P ^ (-(4 : ℝ)) := by
    intro x hx
    have h1 := FP.hcold x (by rw [← hcm]; exact hx)
    simp only [max_eq_left hx.1] at h1
    rw [hEeq x hx.1] at h1
    exact h1
  have hεP : P ^ (-(4 : ℝ)) ≤ μ * (3 * P) :=
    hεμ.trans (le_mul_of_one_le_right hμ0 (by linarith))
  have hε1 : P ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
  have hflux := cold_flux_bounds hode hSt.nf hSt.nw (by linarith) hν1 hμ0
    (by linarith : 0 ≤ 3 * P) hxc1 hcoldf hcoldE hε1 hεμ hεP
  have hderc := cold_Fa_deriv hode hSt.nf hSt.nw (by linarith) hν1 hμ0
    (by linarith : 0 ≤ 3 * P) hxc1 hcoldf hcoldE hε1 hεμ hεP
  have hxc0 : 1 / 2 ≤ cutPoint (-K) P := by rw [hcm]; exact FP.hxc.1
  have hanti : AntitoneOn (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (Icc 0 (cutPoint (-K) P)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hode t ht.1).1.continuousAt.continuousWithinAt)
      (fun t ht => (hode t (interior_subset ht).1).1.differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hode t (interior_subset ht).1).1.deriv]
    exact (hflux t (interior_subset ht)).2.1
  have hthr : a * ((K * Real.log P + innerC0) / P) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hP0]
    have h1 := hP₂ P (hβ2.trans hPβ)
    have h2 : a * (K * Real.log P + innerC0) ≤ 3 * Real.log P * (K * Real.log P + 2 * Real.log P) :=
      mul_le_mul halog (by linarith) (by linarith) (by linarith)
    have h3 : 3 * Real.log P * (K * Real.log P + 2 * Real.log P) =
        (3 * K + 6) * Real.log P ^ 2 := by ring
    linarith
  have hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2) := by
    have h1 := (Pstar_le_poly (a := a) (by linarith)).2
    rw [Real.rpow_two] at h1
    rw [hPeq, haeq]
    rw [haeq] at h1
    exact h1
  obtain ⟨hw1, hw2⟩ := edge_weights ha hν1 hν2.le hthr hP0 hPa hmu
  rw [← hδ] at hw1 hw2
  -- the hot cut
  have hhotcut : ∀ B : ℝ, B ≤ H + 10 → ∀ x, cutPoint K P ≤ x →
      aR β (mZero canonK canonK' β ν) + 20 * B * Real.log P / P ≤ x := by
    intro B hB x hx
    refine le_trans ?_ hx
    have h1 := Fa.hηR
    rw [hPst] at h1
    unfold cutZ at h1
    have h2 : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      field_simp; linarith
    rw [h2]
    unfold cutPoint
    have h3 : 1 + (6 * Real.log β - innerC0) / P + 20 * B * Real.log P / P =
        1 + (6 * Real.log β + 20 * B * Real.log P - innerC0) / P := by ring
    rw [h3]
    have h4 : Real.log β ≤ Real.log P := Real.log_le_log (by linarith) hPβ
    have h5 : 20 * B * Real.log P ≤ 20 * (H + 10) * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0.le
    have h6 : (20 * (H + 10) + 6) * Real.log P ≤ K * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0.le
    have h7 : (6 * Real.log β + 20 * B * Real.log P - innerC0) / P ≤
        (K * Real.log P - innerC0) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have hxZ1 : 1 ≤ cutPoint K P := by unfold cutPoint; exact FP.hxZ.1
  refine
    { ode := hode
      nf := hSt.nf
      nw := hSt.nw
      val := fun x hx => hval x hx
      cold := fun x hx => ⟨hfxc.trans (hanti hx ⟨by linarith, le_rfl⟩ hx.2), ?_, (hderc x hx).2⟩
      strip := fun x hx => ?_
      hot := fun x hx => ⟨?_, ?_⟩
      wν := hw1
      w1 := hw2
      hμ := hμlow }
  · have := (hderc x hx).1
    have e : 24 * a * (μ * (3 * P)) = 72 * a * (μ * P) := by ring
    linarith
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    exact strip_Fa_deriv (by linarith) hP1 hν1 hμ0 hμ1 hx (hval x hx0).1 (hval x hx0).2
      (hf0 x hx0).le (hf6 x ⟨hx0, hx.2⟩) (Real.exp_pos _).le (hEf x hx0)
  · -- the temperature on the hot side
    have hx1 : 1 ≤ x := hxZ1.trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨-, -, -, -, -, -, -, -, -, -, w'', hw'', hw''b⟩ := hth x (by
      have := hhotcut 4 (by linarith) x hx
      have e : 20 * (1 + 3) * Real.log P / P = 20 * 4 * Real.log P / P := by norm_num
      rw [e]; exact this)
    obtain ⟨-, -, h3, -⟩ := hhot x (hhotcut (H + 10) le_rfl x hx)
    have h4 : w'' = w2 a ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x :=
      hw''.unique (hode x hx0.le).2.2.2
    rw [← h4]
    have h5 : |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 3 := by
      rw [abs_mul, abs_of_pos hx0] at h3
      exact (le_mul_of_one_le_left (abs_nonneg _) hx1).trans h3
    have h6 : |x * w''| ≤ 3 := by
      rw [abs_mul, abs_of_pos hx0]
      have h7 := mul_le_mul_of_nonneg_left hw''b hx0.le
      have h8 : x * (3 / x ^ 2) = 3 / x := by field_simp
      rw [h8] at h7
      exact h7.trans (div_le_self (by norm_num) hx1)
    have := abs_add_le (asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) (x * w'')
    linarith
  · -- the fuel on the hot side
    have hx1 : 1 ≤ x := hxZ1.trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨h1, h2, -, h4⟩ := hhot x (hhotcut (H + 10) le_rfl x hx)
    have h5 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
        P ^ (-(H + 10)) * (1 + x) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hP0.le _))
      calc (1 + x) ^ (μ / a) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 + x := Real.rpow_one _
    refine (hot_Fa_fuel (by linarith) haP hν1 hμ0 hμ1 hx1 h2 (hf0 x hx0.le).le h5
      (Real.exp_pos _).le h4).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h6 : P ^ 2 * P ^ (-(H + 10)) = P ^ (-(8 : ℝ)) * P ^ (-H) := by
      rw [← Real.rpow_two, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
    have h7 : 40 * P ^ (-(8 : ℝ)) ≤ 1 := by
      have h8 : P ^ (-(8 : ℝ)) ≤ P ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      have h9 : 40 * P ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hP0]; linarith
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hP0.le (-H))
    calc 40 * P ^ 2 * P ^ (-(H + 10)) = 40 * (P ^ 2 * P ^ (-(H + 10))) := by ring
      _ = 40 * P ^ (-(8 : ℝ)) * P ^ (-H) := by rw [h6]; ring
      _ ≤ P ^ (-H) := by linarith

/-- **The regional bounds of the scaling column for the constructed family**, for every order `H` and
every cut `K ≥ K₀(H)`. -/
theorem faRegional_family {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      FaRegional (refA ν β) (Dyn.refP ν β) (refMu ν β) ν H K
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
  ⟨20 * (H + 10) + 700, by linarith, fun _ hK => faRegional_at hH hK⟩

end ThermoBlowup.FastCol
