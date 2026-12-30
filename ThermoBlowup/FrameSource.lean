/-
Copyright (c) 2026. All rights reserved.

# Proposition `rc9:frames`: the strip gradients of the pinned remainders

* `Fa_second`: `𝓛F_a = 2aF_a + 2μ(f, 0)` as the pointwise second-order equations of the scaling column;
* `CplxCol.hasDeriv`: the complex column equations at `x > 0`;
* `interior_deriv`, `strip_source_grad`: `|p'|, |q'| ≤ 500PX` on a strip for a solution of the column
  equations with a source, `|p|, |q| ≤ X`, `|g| ≤ P²X` (the inner interior estimate
  `uc8:stripderivative`, applied to `χ_j` in the proof of `rc9:frames` (b), paper lines 29368–29372).
-/
import ThermoBlowup.FramePinned
import ThermoBlowup.FastRemainder

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-! ### The second derivatives of the scaling column -/

/-- **`𝓛F_a = 2aF_a + 2μ(f, 0)` pointwise**: `F_a = (−xf', −xw' − 2)` satisfies
`νF_{a,u}'' = axF_{a,u}' + (2a − μ + E)F_{a,u} + EfF_{a,v} + 2μf` and
`F_{a,v}'' = axF_{a,v}' + 2aF_{a,v} − LEF_{a,u} − LEfF_{a,v}`. -/
lemma Fa_second {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {x : ℝ} (hν : ν ≠ 0)
    (h : PhysODE a μ ν f f' w w' x) :
    HasDerivAt (fun x => -(f' x + x * f2 a μ ν f f' w x))
      (ν⁻¹ * (a * x * -(f' x + x * f2 a μ ν f f' w x) +
        (2 * a - μ + Real.exp (w x)) * -(x * f' x) +
        Real.exp (w x) * f x * (-(x * w' x) - 2) + 2 * μ * f x)) x ∧
    HasDerivAt (fun x => -(w' x + x * w2 a ν f w w' x))
      (a * x * -(w' x + x * w2 a ν f w w' x) + 2 * a * (-(x * w' x) - 2) -
        ν⁻¹ * Real.exp (w x) * -(x * f' x) -
        ν⁻¹ * (Real.exp (w x) * f x) * (-(x * w' x) - 2)) x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf2 : HasDerivAt (f2 a μ ν f f' w)
      ((a * f' x + a * x * f2 a μ ν f f' w x -
        (-(Real.exp (w x) * w' x) * f x + (μ - Real.exp (w x)) * f' x)) / ν) x := by
    have h5 := ((((hasDerivAt_id' x).const_mul a).mul h2).sub
      ((h3.exp.const_sub μ).mul h1)).div_const ν
    refine h5.congr_deriv ?_
    unfold f2; ring
  have hw2 : HasDerivAt (w2 a ν f w w')
      (a * w' x + a * x * w2 a ν f w w' x -
        1 / ν * (Real.exp (w x) * w' x * f x + Real.exp (w x) * f' x)) x := by
    have h5 := ((((hasDerivAt_id' x).const_mul a).mul h4).sub
      ((h3.exp.const_mul (1 / ν)).mul h1)).add_const (2 * a)
    refine h5.congr_deriv ?_
    unfold w2; ring
  have e2 : (a * x * f' x - (μ - Real.exp (w x)) * f x) / ν = f2 a μ ν f f' w x := rfl
  have e4 : a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a = w2 a ν f w w' x := rfl
  rw [e2] at h2
  rw [e4] at h4
  constructor
  · refine ((h2.add ((hasDerivAt_id' x).mul hf2)).neg).congr_deriv ?_
    unfold f2; field_simp; ring
  · refine ((h4.add ((hasDerivAt_id' x).mul hw2)).neg).congr_deriv ?_
    unfold w2; field_simp; ring

/-! ### The complex column equations -/

lemma hasDerivAt_of_re_im {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h1 : HasDerivAt (fun t => (g t).re) g'.re x)
    (h2 : HasDerivAt (fun t => (g t).im) g'.im x) : HasDerivAt g g' x := by
  have h := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
  rw [Complex.re_add_im] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (Complex.re_add_im (g t)).symm

/-- The column equations for the complex column at `x > 0`. -/
lemma CplxCol.hasDeriv {a ν lam μ : ℝ} {E F : ℝ → ℝ} {u u' v v' : ℝ → ℂ}
    (R : CplxCol a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    (HasDerivAt u (u' x) x ∧ HasDerivAt u' ((ν⁻¹ : ℂ) * ((a : ℂ) * x * u' x +
      ((lam - μ + E x : ℝ) : ℂ) * u x + (F x : ℂ) * v x)) x) ∧
    (HasDerivAt v (v' x) x ∧ HasDerivAt v' ((a : ℂ) * x * v' x + (lam : ℂ) * v x -
      (ν⁻¹ : ℂ) * E x * u x - (ν⁻¹ : ℂ) * F x * v x) x) := by
  have r := R.re
  have i := R.im
  have ev : ∀ g : ℝ → ℝ, (fun t => g t) =ᶠ[𝓝 x] evenExt g := fun g => by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (evenExt_of_nonneg (le_of_lt ht)).symm
  have od : ∀ g : ℝ → ℝ, (fun t => g t) =ᶠ[𝓝 x] oddExt g := fun g => by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (oddExt_of_nonneg (le_of_lt ht)).symm
  refine ⟨⟨hasDerivAt_of_re_im ?_ ?_, hasDerivAt_of_re_im ?_ ?_⟩, hasDerivAt_of_re_im ?_ ?_,
    hasDerivAt_of_re_im ?_ ?_⟩
  · have h := (r.du x).congr_of_eventuallyEq (ev _)
    rwa [oddExt_of_nonneg hx.le] at h
  · have h := (i.du x).congr_of_eventuallyEq (ev _)
    rwa [oddExt_of_nonneg hx.le] at h
  · refine ((r.du' x).congr_of_eventuallyEq (od _)).congr_deriv ?_
    rw [oddExt_of_nonneg hx.le, evenExt_of_nonneg hx.le, evenExt_of_nonneg hx.le,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, mul_assoc (a : ℂ),
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  · refine ((i.du' x).congr_of_eventuallyEq (od _)).congr_deriv ?_
    rw [oddExt_of_nonneg hx.le, evenExt_of_nonneg hx.le, evenExt_of_nonneg hx.le,
      ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.add_im, Complex.add_im, mul_assoc (a : ℂ),
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · have h := (r.dv x).congr_of_eventuallyEq (ev _)
    rwa [oddExt_of_nonneg hx.le] at h
  · have h := (i.dv x).congr_of_eventuallyEq (ev _)
    rwa [oddExt_of_nonneg hx.le] at h
  · refine ((r.dv' x).congr_of_eventuallyEq (od _)).congr_deriv ?_
    rw [oddExt_of_nonneg hx.le, evenExt_of_nonneg hx.le, evenExt_of_nonneg hx.le,
      ← Complex.ofReal_inv, Complex.sub_re, Complex.sub_re, Complex.add_re, mul_assoc (a : ℂ),
      mul_assoc ((ν⁻¹ : ℝ) : ℂ), mul_assoc ((ν⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  · refine ((i.dv' x).congr_of_eventuallyEq (od _)).congr_deriv ?_
    rw [oddExt_of_nonneg hx.le, evenExt_of_nonneg hx.le, evenExt_of_nonneg hx.le,
      ← Complex.ofReal_inv, Complex.sub_im, Complex.sub_im, Complex.add_im, mul_assoc (a : ℂ),
      mul_assoc ((ν⁻¹ : ℝ) : ℂ), mul_assoc ((ν⁻¹ : ℝ) : ℂ), Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    ring

/-! ### Interior derivative bounds on a strip -/

/-- If `|y''| ≤ 4a|y'| + 220P²X` and `|y| ≤ X` on `[r₁, r₂]`, `P(r₂ − r₁) ≥ 2`, `8a ≤ P`, then
`|y'| ≤ 500PX` there. -/
lemma interior_deriv {a P X r₁ r₂ : ℝ} {y y' y2 : ℝ → ℂ} (ha : 0 ≤ a) (hP : 0 < P)
    (haP : 8 * a ≤ P) (hX : 0 ≤ X) (hlen : 2 ≤ P * (r₂ - r₁))
    (hy : ∀ t ∈ Icc r₁ r₂, HasDerivAt y (y' t) t) (hy' : ∀ t ∈ Icc r₁ r₂, HasDerivAt y' (y2 t) t)
    (hc : ContinuousOn y2 (Icc r₁ r₂)) (hyX : ∀ t ∈ Icc r₁ r₂, ‖y t‖ ≤ X)
    (hode : ∀ t ∈ Icc r₁ r₂, ‖y2 t‖ ≤ 4 * a * ‖y' t‖ + 220 * P ^ 2 * X) :
    ∀ t ∈ Icc r₁ r₂, ‖y' t‖ ≤ 500 * (P * X) := by
  intro t ht
  have hℓ : 0 < 1 / P := by positivity
  have key : ∀ t₀, r₁ ≤ t₀ → t₀ + 1 / P ≤ r₂ → t ∈ Icc t₀ (t₀ + 1 / P) →
      ‖y' t‖ ≤ 500 * (P * X) := by
    intro t₀ h1 h2 h3
    have hsub : Icc t₀ (t₀ + 1 / P) ⊆ Icc r₁ r₂ := Icc_subset_Icc h1 h2
    have h4 := ode_deriv_bound_on_interval (a₀ := t₀) (b₀ := t₀ + 1 / P) (M₀ := X) (A := 4 * a)
      (B := 220 * P ^ 2 * X) (y := y) (y' := y') (y'' := y2) (by linarith) hX (by positivity)
      (by positivity) (by
        rw [add_sub_cancel_left, mul_one_div, div_le_iff₀ hP]; linarith)
      (fun s hs => hy s (hsub hs)) (fun s hs => hy' s (hsub hs)) (hc.mono hsub)
      (fun s hs => hyX s (hsub hs)) (fun s hs => hode s (hsub hs)) t h3
    refine h4.trans ?_
    rw [add_sub_cancel_left]
    have e : 4 / (1 / P) * X + 2 * (1 / P) * (220 * P ^ 2 * X) = 444 * (P * X) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ P * X := by positivity
    linarith
  rcases le_total (t + 1 / P) r₂ with h | h
  · exact key t ht.1 h ⟨le_rfl, by linarith⟩
  · have h5 : 2 / P ≤ r₂ - r₁ := by rw [div_le_iff₀ hP]; linarith
    have h6 : 2 / P = 1 / P + 1 / P := by ring
    refine key (t - 1 / P) (by linarith) (by linarith [ht.2]) ⟨by linarith, by linarith⟩

/-- `|p'|, |q'| ≤ 500PX` on a strip for a solution of the column equations with a source of size
`P²X`. -/
theorem strip_source_grad {a ν lam μ P X r₁ r₂ : ℝ} {E G : ℝ → ℝ} {p p' q q' gu gv : ℝ → ℂ}
    (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hl : |lam| ≤ 3 * a) (haP : 8 * a ≤ P) (hX : 0 ≤ X)
    (hlen : 2 ≤ P * (r₂ - r₁)) (hr₁ : 0 ≤ r₁) (hr₂ : r₂ ≤ 2)
    (hEc : ContinuousOn E (Icc r₁ r₂)) (hGc : ContinuousOn G (Icc r₁ r₂))
    (hguc : ContinuousOn gu (Icc r₁ r₂)) (hgvc : ContinuousOn gv (Icc r₁ r₂))
    (hE : ∀ t ∈ Icc r₁ r₂, 0 ≤ E t ∧ E t ≤ 2 * P ^ 2)
    (hG : ∀ t ∈ Icc r₁ r₂, 0 ≤ G t ∧ G t ≤ 100 * P ^ 2)
    (hgu : ∀ t ∈ Icc r₁ r₂, ‖gu t‖ ≤ P ^ 2 * X) (hgv : ∀ t ∈ Icc r₁ r₂, ‖gv t‖ ≤ P ^ 2 * X)
    (hpq : ∀ t ∈ Icc r₁ r₂, ‖p t‖ ≤ X ∧ ‖q t‖ ≤ X)
    (dp : ∀ t ∈ Icc r₁ r₂, HasDerivAt p (p' t) t) (dq : ∀ t ∈ Icc r₁ r₂, HasDerivAt q (q' t) t)
    (dp' : ∀ t ∈ Icc r₁ r₂, HasDerivAt p' ((ν⁻¹ : ℂ) * ((a : ℂ) * t * p' t +
      ((lam - μ + E t : ℝ) : ℂ) * p t + (G t : ℂ) * q t + gu t)) t)
    (dq' : ∀ t ∈ Icc r₁ r₂, HasDerivAt q' ((a : ℂ) * t * q' t + (lam : ℂ) * q t -
      (ν⁻¹ : ℂ) * E t * p t - (ν⁻¹ : ℂ) * G t * q t + gv t) t) :
    ∀ t ∈ Icc r₁ r₂, ‖p' t‖ ≤ 500 * (P * X) ∧ ‖q' t‖ ≤ 500 * (P * X) := by
  obtain ⟨hl0, hl1⟩ := abs_le.mp hl
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hP8 : 8 ≤ P := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have cp : ContinuousOn p (Icc r₁ r₂) := fun t ht => (dp t ht).continuousAt.continuousWithinAt
  have cq : ContinuousOn q (Icc r₁ r₂) := fun t ht => (dq t ht).continuousAt.continuousWithinAt
  have cp' : ContinuousOn p' (Icc r₁ r₂) := fun t ht => (dp' t ht).continuousAt.continuousWithinAt
  have cq' : ContinuousOn q' (Icc r₁ r₂) := fun t ht => (dq' t ht).continuousAt.continuousWithinAt
  have cE : ContinuousOn (fun t => (E t : ℂ)) (Icc r₁ r₂) := Complex.continuous_ofReal.comp_continuousOn hEc
  have cG : ContinuousOn (fun t => (G t : ℂ)) (Icc r₁ r₂) := Complex.continuous_ofReal.comp_continuousOn hGc
  have cx : ContinuousOn (fun t : ℝ => (a : ℂ) * (t : ℂ)) (Icc r₁ r₂) :=
    continuousOn_const.mul Complex.continuous_ofReal.continuousOn
  have hr : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hiν : ‖(ν⁻¹ : ℂ)‖ ≤ 2 := by
    rw [← Complex.ofReal_inv, hr _ hL0.le]; exact hL2
  have hP2 : 8 * a ≤ P ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ P) hP0.le
    have e : P ^ 2 = P * P := by ring
    linarith
  have hP2' : 1 ≤ P ^ 2 := by linarith
  have hPX : 0 ≤ P ^ 2 * X := by positivity
  have haX : 8 * a * X ≤ P ^ 2 * X := mul_le_mul_of_nonneg_right hP2 hX
  have h1X : 1 * X ≤ P ^ 2 * X := mul_le_mul_of_nonneg_right hP2' hX
  have hax : ∀ (t : ℝ) (z : ℂ), t ∈ Icc r₁ r₂ → ‖(a : ℂ) * t * z‖ ≤ 2 * a * ‖z‖ := by
    intro t z ht
    have ht0 : 0 ≤ t := hr₁.trans ht.1
    rw [norm_mul, norm_mul, hr a (by linarith), hr t ht0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left (ht.2.trans hr₂) (by linarith : 0 ≤ a)
    linarith
  intro t ht
  constructor
  · refine interior_deriv (a := a) (by linarith) hP0 haP hX hlen dp dp' ?_ (fun s hs => (hpq s hs).1)
      (fun s hs => ?_) t ht
    · refine continuousOn_const.mul ((((cx.mul cp').add (ContinuousOn.mul ?_ cp)).add
        (cG.mul cq)).add hguc)
      exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add hEc)
    · obtain ⟨e1, e2⟩ := hE s hs
      obtain ⟨g1, g2⟩ := hG s hs
      obtain ⟨b1, b2⟩ := hpq s hs
      have k1 : ‖((lam - μ + E s : ℝ) : ℂ) * p s‖ ≤ (3 * a + 1 + 2 * P ^ 2) * X := by
        rw [norm_mul]
        refine mul_le_mul ?_ b1 (norm_nonneg _) (by positivity)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have k2 : ‖(G s : ℂ) * q s‖ ≤ 100 * P ^ 2 * X := by
        rw [norm_mul, hr _ g1]
        exact mul_le_mul g2 b2 (norm_nonneg _) (by positivity)
      have k3 := hax s (p' s) hs
      have k4 : ‖(a : ℂ) * s * p' s + ((lam - μ + E s : ℝ) : ℂ) * p s + (G s : ℂ) * q s + gu s‖ ≤
          2 * a * ‖p' s‖ + (3 * a + 1 + 2 * P ^ 2) * X + 100 * P ^ 2 * X + P ^ 2 * X :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add k3 k1)) k2)) (hgu s hs))
      rw [norm_mul]
      refine (mul_le_mul hiν k4 (norm_nonneg _) (by norm_num)).trans ?_
      linarith
  · refine interior_deriv (a := a) (by linarith) hP0 haP hX hlen dq dq' ?_ (fun s hs => (hpq s hs).2)
      (fun s hs => ?_) t ht
    · exact ((((cx.mul cq').add (continuousOn_const.mul cq)).sub
        ((continuousOn_const.mul cE).mul cp)).sub ((continuousOn_const.mul cG).mul cq)).add hgvc
    · obtain ⟨e1, e2⟩ := hE s hs
      obtain ⟨g1, g2⟩ := hG s hs
      obtain ⟨b1, b2⟩ := hpq s hs
      have k1 : ‖(lam : ℂ) * q s‖ ≤ 3 * a * X := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hl b2 (norm_nonneg _) (by linarith)
      have k2 : ‖(ν⁻¹ : ℂ) * E s * p s‖ ≤ 2 * (2 * P ^ 2) * X := by
        rw [norm_mul, norm_mul, hr _ e1]
        exact mul_le_mul (mul_le_mul hiν e2 e1 (by norm_num)) b1 (norm_nonneg _) (by positivity)
      have k3 : ‖(ν⁻¹ : ℂ) * G s * q s‖ ≤ 2 * (100 * P ^ 2) * X := by
        rw [norm_mul, norm_mul, hr _ g1]
        exact mul_le_mul (mul_le_mul hiν g2 g1 (by norm_num)) b2 (norm_nonneg _) (by positivity)
      have k4 := hax s (q' s) hs
      have k5 : ‖(a : ℂ) * s * q' s + (lam : ℂ) * q s - (ν⁻¹ : ℂ) * E s * p s -
          (ν⁻¹ : ℂ) * G s * q s + gv s‖ ≤
          2 * a * ‖q' s‖ + 3 * a * X + 2 * (2 * P ^ 2) * X + 2 * (100 * P ^ 2) * X + P ^ 2 * X :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k4 k1)) k2))
            k3)) (hgv s hs))
      refine k5.trans ?_
      have := mul_nonneg (by linarith : 0 ≤ a) (norm_nonneg (q' s))
      linarith

end ThermoBlowup.FrameCol
