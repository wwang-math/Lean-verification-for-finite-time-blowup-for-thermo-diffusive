/-
Copyright (c) 2026. All rights reserved.

# Weighted `L¹` decay for signed gradient solutions (`coldgradv5:theorem`)

The positivity assumption of `cold_gradient_L1_decay` is removed by the smooth approximation
to the absolute value `φ_η(r) = √(r² + η²) - η` mentioned in the paper: with
`I_η(s) = ∫_0^{ζ(s)} mφ_η(w)`, the moving-endpoint and flux terms vanish because
`φ_η(0) = φ_η'(0) = 0`, convexity `φ_η'' ≥ 0` gives the sign of the diffusion term, and
`0 ≤ rφ_η'(r) - φ_η(r) ≤ η` controls the zeroth-order term, so
`I_η' ≤ -c₁aI_η + η|A - ε|ζ`. Grönwall and `η → 0` give
`∫_0^{ζ(t₁)} m|w(t₁)| ≤ e^{-c₁∫_{t₀}^{t₁}a}∫_0^{ζ(t₀)} m|w(t₀)|` (`cold_signed_L1_decay`): the
contraction `‖S(s, t)‖_{1→1} ≤ e^{-c₁∫_t^s a}` of the Dirichlet evolution with moving endpoints.
-/
import ThermoBlowup.ColdGradDecay

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The smooth absolute value -/

/-- `φ_η(r) = √(r² + η²) - η`. -/
noncomputable def smoothAbs (η r : ℝ) : ℝ := √(r ^ 2 + η ^ 2) - η

/-- `φ_η'(r) = r/√(r² + η²)`. -/
noncomputable def smoothAbsD (η r : ℝ) : ℝ := r / √(r ^ 2 + η ^ 2)

/-- `φ_η''(r) = η²/((r² + η²)√(r² + η²))`. -/
noncomputable def smoothAbsDD (η r : ℝ) : ℝ := η ^ 2 / ((r ^ 2 + η ^ 2) * √(r ^ 2 + η ^ 2))

section SmoothAbs

variable {η : ℝ} (hη : 0 < η)
include hη

lemma smoothAbs_sq_pos (r : ℝ) : 0 < r ^ 2 + η ^ 2 := by positivity

lemma smoothAbs_sqrt_pos (r : ℝ) : 0 < √(r ^ 2 + η ^ 2) :=
  Real.sqrt_pos.mpr (smoothAbs_sq_pos hη r)

lemma smoothAbs_hasDerivAt (r : ℝ) : HasDerivAt (smoothAbs η) (smoothAbsD η r) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + η ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (η ^ 2)
  have h2 := (h1.sqrt (smoothAbs_sq_pos hη r).ne').sub_const η
  unfold smoothAbs smoothAbsD
  convert h2 using 1
  have := smoothAbs_sqrt_pos hη r
  field_simp

lemma smoothAbsD_hasDerivAt (r : ℝ) : HasDerivAt (smoothAbsD η) (smoothAbsDD η r) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + η ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (η ^ 2)
  have h2 := (hasDerivAt_id' r).div (h1.sqrt (smoothAbs_sq_pos hη r).ne')
    (smoothAbs_sqrt_pos hη r).ne'
  unfold smoothAbsD smoothAbsDD
  convert h2 using 1
  have hs := smoothAbs_sqrt_pos hη r
  have hsq : √(r ^ 2 + η ^ 2) ^ 2 = r ^ 2 + η ^ 2 := Real.sq_sqrt (smoothAbs_sq_pos hη r).le
  field_simp
  rw [hsq]
  ring

lemma smoothAbs_continuous : Continuous (smoothAbs η) := by unfold smoothAbs; fun_prop

lemma smoothAbsD_continuous : Continuous (smoothAbsD η) := by
  unfold smoothAbsD
  exact continuous_id.div (by fun_prop) fun r => (smoothAbs_sqrt_pos hη r).ne'

lemma smoothAbsDD_continuous : Continuous (smoothAbsDD η) := by
  unfold smoothAbsDD
  have h1 : Continuous fun r : ℝ => r ^ 2 + η ^ 2 := by fun_prop
  exact continuous_const.div (h1.mul (Real.continuous_sqrt.comp h1)) fun r =>
    (mul_pos (smoothAbs_sq_pos hη r) (smoothAbs_sqrt_pos hη r)).ne'

lemma smoothAbs_zero : smoothAbs η 0 = 0 := by
  unfold smoothAbs
  rw [show (0 : ℝ) ^ 2 + η ^ 2 = η ^ 2 by ring, Real.sqrt_sq hη.le, sub_self]

lemma smoothAbsD_zero : smoothAbsD η 0 = 0 := by unfold smoothAbsD; simp

lemma smoothAbsDD_nonneg (r : ℝ) : 0 ≤ smoothAbsDD η r := by
  unfold smoothAbsDD
  have := smoothAbs_sqrt_pos hη r
  have := smoothAbs_sq_pos hη r
  positivity

lemma smoothAbs_nonneg (r : ℝ) : 0 ≤ smoothAbs η r := by
  unfold smoothAbs
  have : η ≤ √(r ^ 2 + η ^ 2) :=
    (Real.le_sqrt hη.le (by positivity)).mpr (by nlinarith [sq_nonneg r])
  linarith

lemma smoothAbs_le_abs (r : ℝ) : smoothAbs η r ≤ |r| := by
  unfold smoothAbs
  have : √(r ^ 2 + η ^ 2) ≤ |r| + η := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg r, sq_abs r]
  linarith

lemma abs_le_smoothAbs_add (r : ℝ) : |r| ≤ smoothAbs η r + η := by
  unfold smoothAbs
  have : |r| ≤ √(r ^ 2 + η ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
  linarith

/-- `0 ≤ rφ_η'(r) - φ_η(r) ≤ η`. -/
lemma smoothAbs_euler (r : ℝ) :
    0 ≤ r * smoothAbsD η r - smoothAbs η r ∧ r * smoothAbsD η r - smoothAbs η r ≤ η := by
  unfold smoothAbs smoothAbsD
  have hs := smoothAbs_sqrt_pos hη r
  have hsq : √(r ^ 2 + η ^ 2) ^ 2 = r ^ 2 + η ^ 2 := Real.sq_sqrt (smoothAbs_sq_pos hη r).le
  have hge : η ≤ √(r ^ 2 + η ^ 2) :=
    (Real.le_sqrt hη.le (by positivity)).mpr (by nlinarith [sq_nonneg r])
  have e : r * (r / √(r ^ 2 + η ^ 2)) - (√(r ^ 2 + η ^ 2) - η) =
      η - η ^ 2 / √(r ^ 2 + η ^ 2) := by
    field_simp
    nlinarith [hsq]
  rw [e]
  constructor
  · have : η ^ 2 / √(r ^ 2 + η ^ 2) ≤ η := by
      rw [div_le_iff₀ hs]; nlinarith
    linarith
  · have : 0 ≤ η ^ 2 / √(r ^ 2 + η ^ 2) := by positivity
    linarith

end SmoothAbs

/-! ### The signed decay -/

/-- **The pointwise inequality** for `∂_s(mφ_η(w))` along the gradient equation. -/
lemma cold_signed_pointwise {k d x M Mx Mxx φ φd φdd w0 ws0 wx0 wxx0 as0 a0 A0 ε0 η : ℝ}
    (hk : k ≠ 0) (hd : 0 ≤ d) (hM : 0 < M) (hφdd : 0 ≤ φdd)
    (heul : 0 ≤ w0 * φd - φ ∧ w0 * φd - φ ≤ η)
    (hMx : Mx = -(a0 * x / k) * M) (hMxx : Mxx = (a0 ^ 2 * x ^ 2 / k ^ 2 - a0 / k) * M)
    (hpde : ws0 = d * wxx0 - A0 * x * wx0 - (A0 - ε0) * w0) :
    -(as0 * x ^ 2 / (2 * k)) * M * φ + M * (φd * ws0) ≤
      (-(d * a0 / k) + a0 / k * (d * a0 / k - A0) * x ^ 2 - as0 * x ^ 2 / (2 * k) + ε0) *
          (M * φ) + |A0 - ε0| * η * M +
        (d * (Mx * (φd * wx0) + M * (φdd * wx0 * wx0 + φd * wxx0)) -
          d * (Mxx * φ + Mx * (φd * wx0)) -
          A0 * ((M + x * Mx) * φ + x * M * (φd * wx0))) := by
  have key : -(as0 * x ^ 2 / (2 * k)) * M * φ + M * (φd * ws0) -
      ((-(d * a0 / k) + a0 / k * (d * a0 / k - A0) * x ^ 2 - as0 * x ^ 2 / (2 * k) + ε0) *
          (M * φ) +
        (d * (Mx * (φd * wx0) + M * (φdd * wx0 * wx0 + φd * wxx0)) -
          d * (Mxx * φ + Mx * (φd * wx0)) -
          A0 * ((M + x * Mx) * φ + x * M * (φd * wx0)))) =
      -(d * M * φdd * wx0 ^ 2) + (A0 - ε0) * M * (φ - w0 * φd) := by
    rw [hpde, hMxx, hMx]
    field_simp
    ring
  have h1 : 0 ≤ d * M * φdd * wx0 ^ 2 := by positivity
  have h2 : (A0 - ε0) * (φ - w0 * φd) ≤ |A0 - ε0| * η := by
    calc (A0 - ε0) * (φ - w0 * φd) ≤ |(A0 - ε0) * (φ - w0 * φd)| := le_abs_self _
      _ = |A0 - ε0| * |φ - w0 * φd| := abs_mul _ _
      _ ≤ |A0 - ε0| * η := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith [heul.1, heul.2]
  have h3 : (A0 - ε0) * M * (φ - w0 * φd) ≤ |A0 - ε0| * η * M := by
    have := mul_le_mul_of_nonneg_right h2 hM.le
    linarith
  linarith

section Signed

variable {w ws wx wxx : ℝ → ℝ → ℝ} {a as A ε ζ ζs : ℝ → ℝ} {d k : ℝ}

variable (hk : 0 < k) (hd : 0 < d)
  (hwc : Continuous (Function.uncurry w)) (hwsc : Continuous (Function.uncurry ws))
  (hws : ∀ s x, HasDerivAt (fun s => w s x) (ws s x) s)
  (hwx : ∀ s x, HasDerivAt (w s) (wx s x) x) (hwxx : ∀ s x, HasDerivAt (wx s) (wxx s x) x)
  (hwxc : ∀ s, Continuous (wx s)) (hwxxc : ∀ s, Continuous (wxx s))
  (ha : ∀ s, HasDerivAt a (as s) s) (hac : Continuous a) (hasc : Continuous as)
  (hζ : ∀ s, HasDerivAt ζ (ζs s) s)

include hk hd hwc hwxx hwxc hwxxc hac in
/-- **The integrated smoothed inequality** at a fixed time `s`:
`∫_0^{ζ}∂_s(mφ_η(w)) ≤ ∫_0^{ζ}κmφ_η(w) + η|A - ε|∫_0^{ζ}m`. -/
theorem cold_signed_integral_bound {s η : ℝ} (hη : 0 < η) (hζ0 : 0 ≤ ζ s)
    (hpde : ∀ x ∈ Icc 0 (ζ s), ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : w s 0 = 0) (hbζ : w s (ζ s) = 0) (hwsc' : Continuous (ws s))
    (hwx' : ∀ x, HasDerivAt (w s) (wx s x) x) :
    (∫ x in (0 : ℝ)..ζ s, (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
        coldWeight a k s x * (smoothAbsD η (w s x) * ws s x))) ≤
      (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
          as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * smoothAbs η (w s x))) +
        |A s - ε s| * η * ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x := by
  have hk0 : k ≠ 0 := hk.ne'
  have hφc := smoothAbs_continuous hη
  have hφdc := smoothAbsD_continuous hη
  -- opaque names at time `s`
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, ∀ x, M x = coldWeight a k s x := ⟨_, fun _ => rfl⟩
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ → ℝ, ∀ x, Mx x = -(a s * x / k) * M x := ⟨_, fun _ => rfl⟩
  obtain ⟨Mxx, hMxx⟩ : ∃ Mxx : ℝ → ℝ, ∀ x, Mxx x = (a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * M x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ x, φ x = smoothAbs η (w s x) := ⟨_, fun _ => rfl⟩
  obtain ⟨φd, hφd⟩ : ∃ φd : ℝ → ℝ, ∀ x, φd x = smoothAbsD η (w s x) := ⟨_, fun _ => rfl⟩
  obtain ⟨φdd, hφdd⟩ : ∃ φdd : ℝ → ℝ, ∀ x, φdd x = smoothAbsDD η (w s x) := ⟨_, fun _ => rfl⟩
  have hMd : ∀ x, HasDerivAt M (Mx x) x := by
    intro x
    rw [show M = coldWeight a k s from funext hM, hMx, hM]
    exact coldWeight_hasDerivAt_x a k s x hk0
  have hMxd : ∀ x, HasDerivAt Mx (Mxx x) x := by
    intro x
    rw [show Mx = fun x => -(a s * x / k) * coldWeight a k s x from funext fun y => by
      rw [hMx, hM], hMxx, hM]
    exact coldWeight_hasDerivAt_xx a k s x hk0
  have hφx : ∀ x, HasDerivAt φ (φd x * wx s x) x := by
    intro x
    rw [show φ = fun x => smoothAbs η (w s x) from funext hφ, hφd]
    exact (smoothAbs_hasDerivAt hη (w s x)).comp x (hwx' x)
  have hφdx : ∀ x, HasDerivAt φd (φdd x * wx s x) x := by
    intro x
    rw [show φd = fun x => smoothAbsD η (w s x) from funext hφd, hφdd]
    exact (smoothAbsD_hasDerivAt hη (w s x)).comp x (hwx' x)
  have hMc : Continuous M := by
    rw [show M = coldWeight a k s from funext hM]; exact coldWeight_continuous_x a k s
  have hwsx : Continuous (w s) := hwc.comp (continuous_const.prodMk continuous_id)
  have hφc' : Continuous φ := by
    rw [show φ = fun x => smoothAbs η (w s x) from funext hφ]; exact hφc.comp hwsx
  have hφdc' : Continuous φd := by
    rw [show φd = fun x => smoothAbsD η (w s x) from funext hφd]; exact hφdc.comp hwsx
  have hφddc : Continuous φdd := by
    rw [show φdd = fun x => smoothAbsDD η (w s x) from funext hφdd]
    exact (smoothAbsDD_continuous hη).comp hwsx
  have hMxc : Continuous Mx := by
    rw [show Mx = fun x => -(a s * x / k) * M x from funext hMx]; fun_prop
  have hMxxc : Continuous Mxx := by
    rw [show Mxx = fun x => (a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * M x from funext hMxx]; fun_prop
  -- the flux `Ψ = d(mφ'w_x) - dm_xφ - Axmφ`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, ∀ x, Ψ x =
      d * (M x * (φd x * wx s x)) - d * (Mx x * φ x) - A s * (x * M x * φ x) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : ℝ → ℝ, ∀ x, Ψ' x =
      d * (Mx x * (φd x * wx s x) + M x * (φdd x * wx s x * wx s x + φd x * wxx s x)) -
        d * (Mxx x * φ x + Mx x * (φd x * wx s x)) -
        A s * ((M x + x * Mx x) * φ x + x * M x * (φd x * wx s x)) := ⟨_, fun _ => rfl⟩
  have hΨd : ∀ x, HasDerivAt Ψ (Ψ' x) x := by
    intro x
    have hg : HasDerivAt (fun x => φd x * wx s x) (φdd x * wx s x * wx s x + φd x * wxx s x) x :=
      (hφdx x).mul (hwxx s x)
    have h1 := ((hMd x).mul hg).const_mul d
    have h2 := ((hMxd x).mul (hφx x)).const_mul d
    have h3 : HasDerivAt (fun x => x * M x) (1 * M x + x * Mx x) x := (hasDerivAt_id' x).mul (hMd x)
    have h4 := (h3.mul (hφx x)).const_mul (A s)
    have h5 := (h1.sub h2).sub h4
    rw [show Ψ = fun x => d * (M x * (φd x * wx s x)) - d * (Mx x * φ x) - A s * (x * M x * φ x)
      from funext hΨ, hΨ']
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  have hΨ'c : Continuous Ψ' := by
    rw [show Ψ' = fun x => d * (Mx x * (φd x * wx s x) + M x * (φdd x * wx s x * wx s x +
      φd x * wxx s x)) - d * (Mxx x * φ x + Mx x * (φd x * wx s x)) -
      A s * ((M x + x * Mx x) * φ x + x * M x * (φd x * wx s x)) from funext hΨ']
    have := hwxc s; have := hwxxc s
    fun_prop
  have hκc : Continuous (fun x => (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
      as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x)) := by fun_prop
  -- pointwise bound and integration
  have hpt : ∀ x ∈ Icc 0 (ζ s),
      -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
        coldWeight a k s x * (smoothAbsD η (w s x) * ws s x) ≤
      (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 - as s * x ^ 2 / (2 * k) + ε s) *
          (M x * φ x) + |A s - ε s| * η * M x + Ψ' x := by
    intro x hx
    rw [← hM, ← hφ, ← hφd, hΨ']
    have hdd : 0 ≤ φdd x := by rw [hφdd]; exact smoothAbsDD_nonneg hη _
    have heul : 0 ≤ w s x * φd x - φ x ∧ w s x * φd x - φ x ≤ η := by
      rw [hφ, hφd]; exact smoothAbs_euler hη _
    have hM0 : 0 < M x := by rw [hM]; exact coldWeight_pos a k s x
    exact cold_signed_pointwise hk0 hd.le hM0 hdd heul (hMx x) (hMxx x) (hpde x hx)
  have hcL : Continuous (fun x => -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x *
      smoothAbs η (w s x) + coldWeight a k s x * (smoothAbsD η (w s x) * ws s x)) := by
    have h1 : Continuous (coldWeight a k s) := coldWeight_continuous_x a k s
    have h2 : Continuous (fun x => smoothAbs η (w s x)) := hφc.comp hwsx
    have h3 : Continuous (fun x => smoothAbsD η (w s x)) := hφdc.comp hwsx
    fun_prop
  have hcR : Continuous (fun x => ((-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
      as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x) + |A s - ε s| * η * M x) + Ψ' x) :=
    (hκc.add (continuous_const.mul hMc)).add hΨ'c
  have hmono := intervalIntegral.integral_mono_on hζ0 (hcL.intervalIntegrable (μ := volume) _ _)
    (hcR.intervalIntegrable (μ := volume) _ _) hpt
  have hsplit : (∫ x in (0 : ℝ)..ζ s, ((-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x) + |A s - ε s| * η * M x) + Ψ' x) =
      (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x)) +
      |A s - ε s| * η * (∫ x in (0 : ℝ)..ζ s, M x) + (Ψ (ζ s) - Ψ 0) := by
    have c2 : Continuous (fun x => |A s - ε s| * η * M x) := continuous_const.mul hMc
    have c12 : Continuous (fun x => (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x) + |A s - ε s| * η * M x) := hκc.add c2
    rw [intervalIntegral.integral_add (c12.intervalIntegrable (μ := volume) _ _)
      (hΨ'c.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_add (hκc.intervalIntegrable (μ := volume) _ _)
      (c2.intervalIntegrable (μ := volume) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΨd x)
        (hΨ'c.intervalIntegrable _ _)]
  have hΨζ : Ψ (ζ s) = 0 := by
    rw [hΨ, hφd, hφ, hbζ, smoothAbsD_zero hη, smoothAbs_zero hη]; ring
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨ, hφd, hφ, hb0, smoothAbsD_zero hη, smoothAbs_zero hη]; ring
  rw [hsplit, hΨζ, hΨ0, sub_zero, add_zero] at hmono
  have e1 : (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (M x * φ x)) =
      ∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * smoothAbs η (w s x)) :=
    intervalIntegral.integral_congr fun x _ => by simp only [hM, hφ]
  have e2 : (∫ x in (0 : ℝ)..ζ s, M x) = ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x :=
    intervalIntegral.integral_congr fun x _ => by simp only [hM]
  rw [e1, e2] at hmono
  exact hmono

include hk hd hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc hζ in
/-- **The smoothed differential inequality**: at a time `s` where the gradient equation holds
on `[0, ζ(s)]` with `w(s, 0) = w(s, ζ(s)) = 0`,
`I_η'(s) ≤ ∫_0^{ζ}κmφ_η(w) + η|A - ε|∫_0^{ζ}m`. -/
theorem cold_signed_ibp {s η : ℝ} (hη : 0 < η) (hζ0 : 0 ≤ ζ s)
    (hpde : ∀ x ∈ Icc 0 (ζ s), ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : w s 0 = 0) (hbζ : w s (ζ s) = 0) :
    ∃ D, HasDerivAt (fun s => ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * smoothAbs η (w s x)) D s ∧
      D ≤ (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
          as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * smoothAbs η (w s x))) +
        |A s - ε s| * η * ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x := by
  have hmc := coldWeight_continuous hac k
  have hφc := smoothAbs_continuous hη
  have hφdc := smoothAbsD_continuous hη
  have hfc : Continuous (Function.uncurry fun s x => coldWeight a k s x * smoothAbs η (w s x)) :=
    hmc.mul (hφc.comp hwc)
  have hfsc : Continuous (Function.uncurry fun s x =>
      -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
        coldWeight a k s x * (smoothAbsD η (w s x) * ws s x)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => -(as p.1 * p.2 ^ 2 / (2 * k))) := by fun_prop
    exact ((h1.mul hmc).mul (hφc.comp hwc)).add (hmc.mul ((hφdc.comp hwc).mul hwsc))
  have hfd : ∀ s x, HasDerivAt (fun s => coldWeight a k s x * smoothAbs η (w s x))
      (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
        coldWeight a k s x * (smoothAbsD η (w s x) * ws s x)) s := by
    intro s x
    have h0 := (smoothAbs_hasDerivAt hη (w s x)).comp s (hws s x)
    have h1 : HasDerivAt (fun s => smoothAbs η (w s x)) (smoothAbsD η (w s x) * ws s x) s := h0
    exact (coldWeight_hasDerivAt_s ha k s x).mul h1
  have hL := moving_integral_hasDerivAt hfc hfsc hfd (hζ s)
  have hbound := cold_signed_integral_bound (w := w) (ws := ws) (wx := wx) (wxx := wxx) (a := a)
    (as := as) (A := A) (ε := ε) (ζ := ζ) hk hd hwc hwxx hwxc hwxxc hac hη hζ0 hpde hb0 hbζ
    (hwsc.comp (continuous_const.prodMk continuous_id)) (hwx s)
  refine ⟨_, hL, ?_⟩
  rw [hbζ, smoothAbs_zero hη, mul_zero, mul_zero, add_zero]
  exact hbound

include hk hd hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc hζ in
/-- **The signed weighted `L¹` contraction** of the gradient evolution with zero Dirichlet data
at both moving endpoints (`‖S(s, t)‖_{1,t→1,s} ≤ e^{-c₁∫_t^s a}` in `coldgradv5:theorem`). -/
theorem cold_signed_L1_decay {t₀ t₁ c₁ B Z : ℝ} (ht : t₀ ≤ t₁) (hc₁ : 0 ≤ c₁)
    (ha0 : ∀ s ∈ Icc t₀ t₁, 0 ≤ a s) (hζ0 : ∀ s ∈ Icc t₀ t₁, 0 < ζ s)
    (hζZ : ∀ s ∈ Icc t₀ t₁, ζ s ≤ Z) (hB : ∀ s ∈ Icc t₀ t₁, |A s - ε s| ≤ B)
    (hpde : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s),
      ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : ∀ s ∈ Icc t₀ t₁, w s 0 = 0) (hbζ : ∀ s ∈ Icc t₀ t₁, w s (ζ s) = 0)
    (hcoef : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s),
      -(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 - as s * x ^ 2 / (2 * k) + ε s ≤
        -(c₁ * a s)) :
    (∫ x in (0 : ℝ)..ζ t₁, coldWeight a k t₁ x * |w t₁ x|) ≤
      Real.exp (-(c₁ * ∫ s in t₀..t₁, a s)) *
        ∫ x in (0 : ℝ)..ζ t₀, coldWeight a k t₀ x * |w t₀ x| := by
  have hmc := coldWeight_continuous hac k
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ s, G s = ∫ r in t₀..s, a r := ⟨_, fun _ => rfl⟩
  have hGd : ∀ s, HasDerivAt G (a s) s := by
    intro s
    rw [show G = fun s => ∫ r in t₀..s, a r from funext hG]
    exact intervalIntegral.integral_hasDerivAt_right (hac.intervalIntegrable _ _)
      hac.aestronglyMeasurable.stronglyMeasurableAtFilter hac.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hGd s).continuousAt
  have hGmono : ∀ s ∈ Icc t₀ t₁, G s ≤ G t₁ := by
    intro s hs
    have h1 := intervalIntegral.integral_interval_sub_left
      (hac.intervalIntegrable (μ := volume) t₀ t₁) (hac.intervalIntegrable (μ := volume) t₀ s)
    have : 0 ≤ ∫ r in s..t₁, a r :=
      intervalIntegral.integral_nonneg hs.2 fun r hr => ha0 r ⟨le_trans hs.1 hr.1, hr.2⟩
    rw [hG, hG]
    linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB t₀ (left_mem_Icc.mpr ht))
  have hZ0 : 0 ≤ Z := le_trans (hζ0 t₀ (left_mem_Icc.mpr ht)).le (hζZ t₀ (left_mem_Icc.mpr ht))
  -- the weight is at most one and its integral at most `ζ`
  have hm1 : ∀ s ∈ Icc t₀ t₁, ∀ x, coldWeight a k s x ≤ 1 := by
    intro s hs x
    unfold coldWeight
    rw [Real.exp_le_one_iff]
    have := ha0 s hs
    have : 0 ≤ a s * x ^ 2 / (2 * k) := by positivity
    linarith
  have hmint : ∀ s ∈ Icc t₀ t₁, (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x) ≤ Z := by
    intro s hs
    have h1 : (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x) ≤ ∫ _ in (0 : ℝ)..ζ s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (hζ0 s hs).le
        ((coldWeight_continuous_x a k s).intervalIntegrable _ _) intervalIntegrable_const
        fun x _ => hm1 s hs x
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    linarith [hζZ s hs]
  -- Step 1: the smoothed estimate for every `η > 0`
  have hstep : ∀ η > 0, (∫ x in (0 : ℝ)..ζ t₁, coldWeight a k t₁ x * |w t₁ x|) ≤
      Real.exp (-(c₁ * G t₁)) * (∫ x in (0 : ℝ)..ζ t₀, coldWeight a k t₀ x * |w t₀ x|) +
        η * (B * Z * (t₁ - t₀) + Z) := by
    intro η hη
    have hφc := smoothAbs_continuous hη
    have hφdc := smoothAbsD_continuous hη
    obtain ⟨Iη, hIη⟩ : ∃ I : ℝ → ℝ, ∀ s,
        I s = ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * smoothAbs η (w s x) := ⟨_, fun _ => rfl⟩
    have hIfun : Iη = fun s => ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * smoothAbs η (w s x) :=
      funext hIη
    have hIc : Continuous Iη := by
      have hfc : Continuous (Function.uncurry fun s x =>
          coldWeight a k s x * smoothAbs η (w s x)) := hmc.mul (hφc.comp hwc)
      have hfsc : Continuous (Function.uncurry fun s x =>
          -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
            coldWeight a k s x * (smoothAbsD η (w s x) * ws s x)) := by
        have h1 : Continuous (fun p : ℝ × ℝ => -(as p.1 * p.2 ^ 2 / (2 * k))) := by fun_prop
        exact ((h1.mul hmc).mul (hφc.comp hwc)).add (hmc.mul ((hφdc.comp hwc).mul hwsc))
      have hfd : ∀ s x, HasDerivAt (fun s => coldWeight a k s x * smoothAbs η (w s x))
          (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * smoothAbs η (w s x) +
            coldWeight a k s x * (smoothAbsD η (w s x) * ws s x)) s := by
        intro s x
        have h0 := (smoothAbs_hasDerivAt hη (w s x)).comp s (hws s x)
        have h1 : HasDerivAt (fun s => smoothAbs η (w s x)) (smoothAbsD η (w s x) * ws s x) s := h0
        exact (coldWeight_hasDerivAt_s ha k s x).mul h1
      rw [hIfun]
      exact continuous_iff_continuousAt.mpr fun s =>
        (moving_integral_hasDerivAt hfc hfsc hfd (hζ s)).continuousAt
    have hIder : ∀ s ∈ Icc t₀ t₁, ∃ D, HasDerivAt Iη D s ∧
        D ≤ -(c₁ * a s) * Iη s + η * (B * Z) := by
      intro s hs
      obtain ⟨D, hD, hDle⟩ := cold_signed_ibp hk hd hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc
        hζ hη (hζ0 s hs).le (hpde s hs) (hb0 s hs) (hbζ s hs)
      rw [← hIfun] at hD
      refine ⟨D, hD, ?_⟩
      have hMsc : Continuous (coldWeight a k s) := coldWeight_continuous_x a k s
      have hwsx : Continuous (w s) := hwc.comp (continuous_const.prodMk continuous_id)
      have hmφ : Continuous (fun x => coldWeight a k s x * smoothAbs η (w s x)) :=
        hMsc.mul (hφc.comp hwsx)
      have hκ : Continuous (fun x => -(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
          as s * x ^ 2 / (2 * k) + ε s) := by fun_prop
      have h1 : (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
            as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * smoothAbs η (w s x))) ≤
          -(c₁ * a s) * Iη s := by
        rw [hIη, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (hζ0 s hs).le
        · exact (hκ.mul hmφ).intervalIntegrable _ _
        · exact (continuous_const.mul hmφ).intervalIntegrable _ _
        · intro x hx
          exact mul_le_mul_of_nonneg_right (hcoef s hs x hx)
            (mul_nonneg (coldWeight_pos a k s x).le (smoothAbs_nonneg hη _))
      have h2 : |A s - ε s| * η * (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x) ≤ η * (B * Z) := by
        have hint0 : 0 ≤ ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x :=
          intervalIntegral.integral_nonneg (hζ0 s hs).le fun x _ => (coldWeight_pos a k s x).le
        calc |A s - ε s| * η * (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x)
            ≤ B * η * Z := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right (hB s hs) hη.le) (hmint s hs) hint0
              positivity
          _ = η * (B * Z) := by ring
      linarith
    -- Grönwall with a constant source
    have hE₁ : ∀ s ∈ Icc t₀ t₁, Real.exp (c₁ * G s) ≤ Real.exp (c₁ * G t₁) := fun s hs =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hGmono s hs) hc₁)
    have hanti : AntitoneOn (fun s => Iη s * Real.exp (c₁ * G s) -
        η * (B * Z) * Real.exp (c₁ * G t₁) * (s - t₀)) (Icc t₀ t₁) := by
      have hJc : ContinuousOn (fun s => Iη s * Real.exp (c₁ * G s) -
          η * (B * Z) * Real.exp (c₁ * G t₁) * (s - t₀)) (Icc t₀ t₁) :=
        ((hIc.mul (Real.continuous_exp.comp (continuous_const.mul hGc))).sub
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hJc
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨D, hD, _⟩ := hIder s (Ioo_subset_Icc_self hs)
        exact ((hD.fun_mul ((hGd s).const_mul c₁).exp).fun_sub
          (((hasDerivAt_id' s).sub_const t₀).const_mul _)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsI := Ioo_subset_Icc_self hs
        obtain ⟨D, hD, hDle⟩ := hIder s hsI
        rw [((hD.fun_mul ((hGd s).const_mul c₁).exp).fun_sub
          (((hasDerivAt_id' s).sub_const t₀).const_mul _)).deriv]
        have he := Real.exp_pos (c₁ * G s)
        have hE := hE₁ s hsI
        have hcan : (D + c₁ * a s * Iη s) * Real.exp (c₁ * G s) ≤
            η * (B * Z) * Real.exp (c₁ * G s) :=
          mul_le_mul_of_nonneg_right (by linarith) he.le
        have hηBZ : 0 ≤ η * (B * Z) := by positivity
        have : η * (B * Z) * Real.exp (c₁ * G s) ≤ η * (B * Z) * Real.exp (c₁ * G t₁) :=
          mul_le_mul_of_nonneg_left hE hηBZ
        nlinarith
    have hJle := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simp only at hJle
    rw [hG t₀, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one, sub_self,
      mul_zero, sub_zero] at hJle
    -- back to `Iη(t₁)`
    have hE₁pos := Real.exp_pos (c₁ * G t₁)
    have hIt₁ : Iη t₁ ≤ Real.exp (-(c₁ * G t₁)) * Iη t₀ + η * (B * Z) * (t₁ - t₀) := by
      have h1 : Iη t₁ * Real.exp (c₁ * G t₁) ≤
          Iη t₀ + η * (B * Z) * Real.exp (c₁ * G t₁) * (t₁ - t₀) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c₁ * G t₁))).le
      have hinv : Real.exp (c₁ * G t₁) * Real.exp (-(c₁ * G t₁)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have e1 : Iη t₁ * Real.exp (c₁ * G t₁) * Real.exp (-(c₁ * G t₁)) = Iη t₁ := by
        rw [mul_assoc, hinv, mul_one]
      have e2 : (Iη t₀ + η * (B * Z) * Real.exp (c₁ * G t₁) * (t₁ - t₀)) *
          Real.exp (-(c₁ * G t₁)) =
          Real.exp (-(c₁ * G t₁)) * Iη t₀ + η * (B * Z) * (t₁ - t₀) := by
        linear_combination (η * (B * Z) * (t₁ - t₀)) * hinv
      linarith
    -- comparison of `Iη` with the weighted `L¹` norms
    have hcmp1 : (∫ x in (0 : ℝ)..ζ t₁, coldWeight a k t₁ x * |w t₁ x|) ≤ Iη t₁ + η * Z := by
      have hs := right_mem_Icc.mpr ht
      have hMsc := coldWeight_continuous_x a k t₁
      have hwsx : Continuous (w t₁) := hwc.comp (continuous_const.prodMk continuous_id)
      have h1 : (∫ x in (0 : ℝ)..ζ t₁, coldWeight a k t₁ x * |w t₁ x|) ≤
          ∫ x in (0 : ℝ)..ζ t₁, (coldWeight a k t₁ x * smoothAbs η (w t₁ x) +
            η * coldWeight a k t₁ x) := by
        apply intervalIntegral.integral_mono_on (hζ0 t₁ hs).le
        · exact (hMsc.mul hwsx.abs).intervalIntegrable _ _
        · exact ((hMsc.mul (hφc.comp hwsx)).add (continuous_const.mul hMsc)).intervalIntegrable _ _
        · intro x _
          have h2 := abs_le_smoothAbs_add hη (w t₁ x)
          have h3 := (coldWeight_pos a k t₁ x).le
          nlinarith
      have hc1 : Continuous (fun x => coldWeight a k t₁ x * smoothAbs η (w t₁ x)) :=
        hMsc.mul (hφc.comp hwsx)
      have hc2 : Continuous (fun x => η * coldWeight a k t₁ x) := continuous_const.mul hMsc
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, ← hIη] at h1
      have := mul_le_mul_of_nonneg_left (hmint t₁ hs) hη.le
      linarith
    have hcmp0 : Iη t₀ ≤ ∫ x in (0 : ℝ)..ζ t₀, coldWeight a k t₀ x * |w t₀ x| := by
      have hs := left_mem_Icc.mpr ht
      have hMsc := coldWeight_continuous_x a k t₀
      have hwsx : Continuous (w t₀) := hwc.comp (continuous_const.prodMk continuous_id)
      rw [hIη]
      apply intervalIntegral.integral_mono_on (hζ0 t₀ hs).le
      · exact (hMsc.mul (hφc.comp hwsx)).intervalIntegrable _ _
      · exact (hMsc.mul hwsx.abs).intervalIntegrable _ _
      · intro x _
        exact mul_le_mul_of_nonneg_left (smoothAbs_le_abs hη _) (coldWeight_pos a k t₀ x).le
    have hexp0 : 0 ≤ Real.exp (-(c₁ * G t₁)) := (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left hcmp0 hexp0
    nlinarith
  -- Step 2: `η → 0`
  rw [← hG t₁]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hK : 0 < B * Z * (t₁ - t₀) + Z + 1 := by
    have : 0 ≤ B * Z * (t₁ - t₀) := mul_nonneg (mul_nonneg hB0 hZ0) (by linarith)
    linarith
  have h := hstep (δ / (B * Z * (t₁ - t₀) + Z + 1)) (div_pos hδ hK)
  have h2 : δ / (B * Z * (t₁ - t₀) + Z + 1) * (B * Z * (t₁ - t₀) + Z) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith
  linarith

end Signed

end ThermoBlowup
