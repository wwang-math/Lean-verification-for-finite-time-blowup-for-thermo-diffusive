/-
Copyright (c) 2026. All rights reserved.

# Weighted `L¹` decay of positive gradient solutions with moving Dirichlet endpoints
(`coldgradv5:theorem`)

Let `w` solve `w_s = dw_xx - A(s)xw_x - (A(s) - ε(s))w` on `0 ≤ x ≤ ζ(s)` with
`w(s, 0) = w(s, ζ(s)) = 0` and `w ≥ 0`, and put `m(s, x) = e^{-a(s)x²/(2k)}`,
`I(s) = ∫_0^{ζ(s)} m w`. The weighted integration by parts with moving endpoints gives

`I'(s) = ∫_0^{ζ} κ m w + d[m w_x]_0^{ζ}`,
`κ = -da/k + (a/k)(da/k - A)x² - a_sx²/(2k) + ε`

(`cold_weighted_ibp`: the moving-endpoint term vanishes since `w(s, ζ(s)) = 0`, and
`∂_s(mw) = κmw + Φ_x` with the flux `Φ = d(mw_x - m_xw) - Axmw`). Both diffusion fluxes are
nonpositive for positive solutions, so `κ ≤ -c₁a` gives `I' ≤ -c₁aI` and
`I(t₁) ≤ e^{-c₁∫_{t₀}^{t₁}a}I(t₀)` (`cold_gradient_L1_decay`).
-/
import ThermoBlowup.MovingIntegral
import ThermoBlowup.ColdRaw

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- At a right endpoint zero of a function that is nonnegative to its left, the derivative is
nonpositive. -/
lemma deriv_nonpos_of_right_zero {g : ℝ → ℝ} {b g' c : ℝ} (hcb : c < b) (hg : HasDerivAt g g' b)
    (hgb : g b = 0) (hpos : ∀ y ∈ Ioo c b, 0 ≤ g y) : g' ≤ 0 := by
  have h := hasDerivAt_iff_tendsto_slope.mp hg
  have h' : Tendsto (slope g b) (𝓝[<] b) (𝓝 g') :=
    h.mono_left (nhdsWithin_mono b fun y hy => ne_of_lt hy)
  have hev : ∀ᶠ y in 𝓝[<] b, slope g b y ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hcb] with y hy
    rw [slope_def_field, hgb, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos y hy) (by linarith [hy.2])
  exact le_of_tendsto h' hev

/-- At a left endpoint zero of a function that is nonnegative to its right, the derivative is
nonnegative. -/
lemma deriv_nonneg_of_left_zero {g : ℝ → ℝ} {a g' c : ℝ} (hac : a < c) (hg : HasDerivAt g g' a)
    (hga : g a = 0) (hpos : ∀ y ∈ Ioo a c, 0 ≤ g y) : 0 ≤ g' := by
  have h := hasDerivAt_iff_tendsto_slope.mp hg
  have h' : Tendsto (slope g a) (𝓝[>] a) (𝓝 g') :=
    h.mono_left (nhdsWithin_mono a fun y hy => ne_of_gt hy)
  have hev : ∀ᶠ y in 𝓝[>] a, 0 ≤ slope g a y := by
    filter_upwards [Ioo_mem_nhdsGT hac] with y hy
    rw [slope_def_field, hga, sub_zero]
    exact div_nonneg (hpos y hy) (by linarith [hy.1])
  exact ge_of_tendsto h' hev

section ColdGrad

variable {w ws wx wxx : ℝ → ℝ → ℝ} {a as A ε ζ ζs : ℝ → ℝ} {d k : ℝ}

/-- The Gaussian weight `m(s, x) = e^{-a(s)x²/(2k)}`. -/
noncomputable def coldWeight (a : ℝ → ℝ) (k s x : ℝ) : ℝ := Real.exp (-(a s * x ^ 2 / (2 * k)))

lemma coldWeight_pos (a : ℝ → ℝ) (k s x : ℝ) : 0 < coldWeight a k s x := Real.exp_pos _

lemma coldWeight_hasDerivAt_x (a : ℝ → ℝ) (k s x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (coldWeight a k s) (-(a s * x / k) * coldWeight a k s x) x := by
  unfold coldWeight
  have h : HasDerivAt (fun x : ℝ => -(a s * x ^ 2 / (2 * k))) (-(a s * (2 * x) / (2 * k))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (a s)).div_const (2 * k)
    convert this.neg using 1
    simp
  convert h.exp using 1
  field_simp

lemma coldWeight_hasDerivAt_xx (a : ℝ → ℝ) (k s x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun x => -(a s * x / k) * coldWeight a k s x)
      ((a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * coldWeight a k s x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(a s * x / k)) (-(a s / k)) x := by
    have := ((hasDerivAt_id' x).const_mul (a s)).div_const k
    convert this.neg using 1
    simp
  have := h1.mul (coldWeight_hasDerivAt_x a k s x hk)
  convert this using 1
  field_simp
  ring

lemma coldWeight_hasDerivAt_s (ha : ∀ s, HasDerivAt a (as s) s) (k s x : ℝ) :
    HasDerivAt (fun s => coldWeight a k s x) (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x) s := by
  unfold coldWeight
  have h : HasDerivAt (fun s => -(a s * x ^ 2 / (2 * k))) (-(as s * x ^ 2 / (2 * k))) s :=
    (((ha s).mul_const (x ^ 2)).div_const (2 * k)).neg
  convert h.exp using 1
  ring

lemma coldWeight_continuous_x (a : ℝ → ℝ) (k s : ℝ) : Continuous (coldWeight a k s) := by
  unfold coldWeight; fun_prop

lemma coldWeight_continuous (hac : Continuous a) (k : ℝ) :
    Continuous (Function.uncurry (coldWeight a k)) := by
  unfold coldWeight Function.uncurry
  fun_prop

/-- **The pointwise weighted identity** `∂_s(mw) = κmw + Φ_x` along the gradient equation. -/
lemma cold_pointwise_identity {x M Mx Mxx w0 ws0 wx0 wxx0 as0 a0 A0 ε0 : ℝ}
    (hk : k ≠ 0) (hMx : Mx = -(a0 * x / k) * M) (hMxx : Mxx = (a0 ^ 2 * x ^ 2 / k ^ 2 - a0 / k) * M)
    (hpde : ws0 = d * wxx0 - A0 * x * wx0 - (A0 - ε0) * w0) :
    -(as0 * x ^ 2 / (2 * k)) * M * w0 + M * ws0 =
      (-(d * a0 / k) + a0 / k * (d * a0 / k - A0) * x ^ 2 - as0 * x ^ 2 / (2 * k) + ε0) *
          (M * w0) +
        (d * (Mx * wx0 + M * wxx0) - d * (Mxx * w0 + Mx * wx0) -
          A0 * ((M + x * Mx) * w0 + x * M * wx0)) := by
  rw [hpde, hMxx, hMx]
  field_simp
  ring

variable (hk : 0 < k) (hd : 0 < d)
  (hwc : Continuous (Function.uncurry w)) (hwsc : Continuous (Function.uncurry ws))
  (hws : ∀ s x, HasDerivAt (fun s => w s x) (ws s x) s)
  (hwx : ∀ s x, HasDerivAt (w s) (wx s x) x) (hwxx : ∀ s x, HasDerivAt (wx s) (wxx s x) x)
  (hwxc : ∀ s, Continuous (wx s)) (hwxxc : ∀ s, Continuous (wxx s))
  (ha : ∀ s, HasDerivAt a (as s) s) (hac : Continuous a) (hasc : Continuous as)
  (hζ : ∀ s, HasDerivAt ζ (ζs s) s)

include hk hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc hζ in
/-- **The weighted integration by parts with moving endpoints.** At a time `s` where the
gradient equation holds on `[0, ζ(s)]` and `w(s, 0) = w(s, ζ(s)) = 0`,
`I'(s) = ∫_0^{ζ}κmw + d(m w_x)(s, ζ) - d(m w_x)(s, 0)`. -/
theorem cold_weighted_ibp {s : ℝ} (hζ0 : 0 ≤ ζ s)
    (hpde : ∀ x ∈ Icc 0 (ζ s), ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : w s 0 = 0) (hbζ : w s (ζ s) = 0) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * w s x)
      ((∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
          as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * w s x)) +
        (d * (coldWeight a k s (ζ s) * wx s (ζ s)) - d * (coldWeight a k s 0 * wx s 0))) s := by
  have hk0 : k ≠ 0 := hk.ne'
  have hmc := coldWeight_continuous hac k
  have hfc : Continuous (Function.uncurry fun s x => coldWeight a k s x * w s x) := hmc.mul hwc
  have hfsc : Continuous (Function.uncurry fun s x =>
      -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x + coldWeight a k s x * ws s x) := by
    have h1 : Continuous (fun p : ℝ × ℝ => -(as p.1 * p.2 ^ 2 / (2 * k))) := by fun_prop
    exact ((h1.mul hmc).mul hwc).add (hmc.mul hwsc)
  have hfd : ∀ s x, HasDerivAt (fun s => coldWeight a k s x * w s x)
      (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x + coldWeight a k s x * ws s x) s :=
    fun s x => (coldWeight_hasDerivAt_s ha k s x).mul (hws s x)
  have hL := moving_integral_hasDerivAt hfc hfsc hfd (hζ s)
  refine hL.congr_deriv ?_
  rw [hbζ, mul_zero, mul_zero, add_zero]
  -- opaque names for the weight, the flux and its derivative at time `s`
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, ∀ x, M x = coldWeight a k s x := ⟨_, fun _ => rfl⟩
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ → ℝ, ∀ x, Mx x = -(a s * x / k) * M x := ⟨_, fun _ => rfl⟩
  obtain ⟨Mxx, hMxx⟩ : ∃ Mxx : ℝ → ℝ, ∀ x, Mxx x = (a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * M x :=
    ⟨_, fun _ => rfl⟩
  have hMd : ∀ x, HasDerivAt M (Mx x) x := by
    intro x
    have h := coldWeight_hasDerivAt_x a k s x hk0
    rw [show M = coldWeight a k s from funext hM, hMx, hM]; exact h
  have hMxd : ∀ x, HasDerivAt Mx (Mxx x) x := by
    intro x
    have h := coldWeight_hasDerivAt_xx a k s x hk0
    rw [show Mx = fun x => -(a s * x / k) * coldWeight a k s x from funext fun y => by
      rw [hMx, hM], hMxx, hM]
    exact h
  have hMc : Continuous M := by
    rw [show M = coldWeight a k s from funext hM]
    exact coldWeight_continuous_x a k s
  have hwsx : Continuous (w s) := hwc.comp (continuous_const.prodMk continuous_id)
  have hMxc : Continuous Mx := by
    rw [show Mx = fun x => -(a s * x / k) * M x from funext hMx]; fun_prop
  have hMxxc : Continuous Mxx := by
    rw [show Mxx = fun x => (a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * M x from funext hMxx]; fun_prop
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, ∀ x, Φ x =
      d * (M x * wx s x) - d * (Mx x * w s x) - A s * (x * M x * w s x) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : ℝ → ℝ, ∀ x, Φ' x = d * (Mx x * wx s x + M x * wxx s x) -
      d * (Mxx x * w s x + Mx x * wx s x) -
      A s * ((M x + x * Mx x) * w s x + x * M x * wx s x) := ⟨_, fun _ => rfl⟩
  have hΦd : ∀ x, HasDerivAt Φ (Φ' x) x := by
    intro x
    have h1 := ((hMd x).mul (hwxx s x)).const_mul d
    have h2 := ((hMxd x).mul (hwx s x)).const_mul d
    have h3 : HasDerivAt (fun x => x * M x) (1 * M x + x * Mx x) x := (hasDerivAt_id' x).mul (hMd x)
    have h4 := (h3.mul (hwx s x)).const_mul (A s)
    have h5 := (h1.sub h2).sub h4
    rw [show Φ = fun x => d * (M x * wx s x) - d * (Mx x * w s x) - A s * (x * M x * w s x)
      from funext hΦ, hΦ']
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  have hΦ'c : Continuous Φ' := by
    rw [show Φ' = fun x => d * (Mx x * wx s x + M x * wxx s x) -
      d * (Mxx x * w s x + Mx x * wx s x) -
      A s * ((M x + x * Mx x) * w s x + x * M x * wx s x) from funext hΦ']
    have := hwxc s; have := hwxxc s
    fun_prop
  have hκc : Continuous (fun x => (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
      as s * x ^ 2 / (2 * k) + ε s) * (M x * w s x)) := by fun_prop
  have hpt : EqOn (fun x => -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x +
      coldWeight a k s x * ws s x)
      (fun x => (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) * (M x * w s x) + Φ' x) (uIcc 0 (ζ s)) := by
    intro x hx
    rw [uIcc_of_le hζ0] at hx
    simp only
    rw [← hM, hΦ']
    exact cold_pointwise_identity (d := d) hk0 (hMx x) (hMxx x) (hpde x hx)
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add (hκc.intervalIntegrable _ _) (hΦ'c.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΦd x) (hΦ'c.intervalIntegrable _ _),
    hΦ, hΦ, hbζ, hb0, ← hM, ← hM]
  simp only [mul_zero, sub_zero, zero_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [hM]

include hk hd hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc hζ in
/-- **The `L¹` decay of positive solutions** (the homogeneous estimate of
`coldgradv5:theorem` for positive solutions): if on `[t₀, t₁]` the gradient equation holds on
`[0, ζ(s)]`, `ζ > 0`, `w(s, 0) = w(s, ζ(s)) = 0`, `w ≥ 0`, and the weighted coefficient satisfies
`κ ≤ -c₁a`, then `I(t₁) ≤ e^{-c₁∫_{t₀}^{t₁}a}I(t₀)`. -/
theorem cold_gradient_L1_decay {t₀ t₁ c₁ : ℝ} (ht : t₀ ≤ t₁)
    (hζ0 : ∀ s ∈ Icc t₀ t₁, 0 < ζ s)
    (hpde : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s),
      ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : ∀ s ∈ Icc t₀ t₁, w s 0 = 0) (hbζ : ∀ s ∈ Icc t₀ t₁, w s (ζ s) = 0)
    (hpos : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s), 0 ≤ w s x)
    (hcoef : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s),
      -(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 - as s * x ^ 2 / (2 * k) + ε s ≤
        -(c₁ * a s)) :
    (∫ x in (0 : ℝ)..ζ t₁, coldWeight a k t₁ x * w t₁ x) ≤
      Real.exp (-(c₁ * ∫ s in t₀..t₁, a s)) * ∫ x in (0 : ℝ)..ζ t₀, coldWeight a k t₀ x * w t₀ x := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, ∀ s, I s = ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * w s x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ s, G s = ∫ r in t₀..s, a r := ⟨_, fun _ => rfl⟩
  have hIfun : I = fun s => ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * w s x := funext hI
  have hGd : ∀ s, HasDerivAt G (a s) s := by
    intro s
    rw [show G = fun s => ∫ r in t₀..s, a r from funext hG]
    exact intervalIntegral.integral_hasDerivAt_right (hac.intervalIntegrable _ _)
      hac.aestronglyMeasurable.stronglyMeasurableAtFilter hac.continuousAt
  have hmc := coldWeight_continuous hac k
  -- continuity of `I`
  have hIc : Continuous I := by
    have hfc : Continuous (Function.uncurry fun s x => coldWeight a k s x * w s x) := hmc.mul hwc
    have hfsc : Continuous (Function.uncurry fun s x =>
        -(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x + coldWeight a k s x * ws s x) := by
      have h1 : Continuous (fun p : ℝ × ℝ => -(as p.1 * p.2 ^ 2 / (2 * k))) := by fun_prop
      exact ((h1.mul hmc).mul hwc).add (hmc.mul hwsc)
    have hfd : ∀ s x, HasDerivAt (fun s => coldWeight a k s x * w s x)
        (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x + coldWeight a k s x * ws s x) s :=
      fun s x => (coldWeight_hasDerivAt_s ha k s x).mul (hws s x)
    rw [hIfun]
    exact continuous_iff_continuousAt.mpr fun s =>
      (moving_integral_hasDerivAt hfc hfsc hfd (hζ s)).continuousAt
  -- the differential inequality `I' ≤ -c₁aI` on `[t₀, t₁]`
  have hIder : ∀ s ∈ Icc t₀ t₁, ∃ D, HasDerivAt I D s ∧ D ≤ -(c₁ * a s) * I s := by
    intro s hs
    have h := cold_weighted_ibp hk hwc hwsc hws hwx hwxx hwxc hwxxc ha hac hasc hζ (hζ0 s hs).le
      (hpde s hs) (hb0 s hs) (hbζ s hs)
    rw [← hIfun] at h
    refine ⟨_, h, ?_⟩
    have hp : ∀ y ∈ Ioo 0 (ζ s), 0 ≤ w s y := fun y hy => hpos s hs y ⟨hy.1.le, hy.2.le⟩
    have hwxζ : wx s (ζ s) ≤ 0 := deriv_nonpos_of_right_zero (hζ0 s hs) (hwx s (ζ s)) (hbζ s hs) hp
    have hwx0 : 0 ≤ wx s 0 := deriv_nonneg_of_left_zero (hζ0 s hs) (hwx s 0) (hb0 s hs) hp
    have hflux : d * (coldWeight a k s (ζ s) * wx s (ζ s)) - d * (coldWeight a k s 0 * wx s 0) ≤ 0 := by
      have h1 : coldWeight a k s (ζ s) * wx s (ζ s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (coldWeight_pos a k s _).le hwxζ
      have h2 : 0 ≤ coldWeight a k s 0 * wx s 0 := mul_nonneg (coldWeight_pos a k s 0).le hwx0
      have h3 : d * (coldWeight a k s (ζ s) * wx s (ζ s)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le h1
      have h4 : 0 ≤ d * (coldWeight a k s 0 * wx s 0) := mul_nonneg hd.le h2
      linarith
    have hMsc : Continuous (coldWeight a k s) := coldWeight_continuous_x a k s
    have hwsx : Continuous (w s) := hwc.comp (continuous_const.prodMk continuous_id)
    have hmw : Continuous (fun x => coldWeight a k s x * w s x) := hMsc.mul hwsx
    have hκ : Continuous (fun x => -(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
        as s * x ^ 2 / (2 * k) + ε s) := by fun_prop
    have hmono : (∫ x in (0 : ℝ)..ζ s, (-(d * a s / k) + a s / k * (d * a s / k - A s) * x ^ 2 -
          as s * x ^ 2 / (2 * k) + ε s) * (coldWeight a k s x * w s x)) ≤
        ∫ x in (0 : ℝ)..ζ s, -(c₁ * a s) * (coldWeight a k s x * w s x) := by
      apply intervalIntegral.integral_mono_on (hζ0 s hs).le
      · exact (hκ.mul hmw).intervalIntegrable _ _
      · exact (continuous_const.mul hmw).intervalIntegrable _ _
      · intro x hx
        exact mul_le_mul_of_nonneg_right (hcoef s hs x hx)
          (mul_nonneg (coldWeight_pos a k s x).le (hpos s hs x hx))
    rw [intervalIntegral.integral_const_mul, ← hI] at hmono
    linarith
  -- Grönwall through the antitone `J = Ie^{c₁G}`
  have hJanti : AntitoneOn (fun s => I s * Real.exp (c₁ * G s)) (Icc t₀ t₁) := by
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hGd s).continuousAt
    have hJc : ContinuousOn (fun s => I s * Real.exp (c₁ * G s)) (Icc t₀ t₁) :=
      (hIc.mul (Real.continuous_exp.comp (continuous_const.mul hGc))).continuousOn
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hJc
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨D, hD, _⟩ := hIder s (Ioo_subset_Icc_self hs)
      exact (hD.fun_mul ((hGd s).const_mul c₁).exp).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨D, hD, hDle⟩ := hIder s (Ioo_subset_Icc_self hs)
      rw [(hD.fun_mul ((hGd s).const_mul c₁).exp).deriv]
      have he := Real.exp_pos (c₁ * G s)
      have : D * Real.exp (c₁ * G s) + I s * (Real.exp (c₁ * G s) * (c₁ * a s)) =
          (D + c₁ * a s * I s) * Real.exp (c₁ * G s) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  have hJle := hJanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only at hJle
  rw [hG t₀, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hJle
  rw [← hI, ← hI, ← hG]
  have he := Real.exp_pos (-(c₁ * G t₁))
  have hsplit : I t₁ = I t₁ * Real.exp (c₁ * G t₁) * Real.exp (-(c₁ * G t₁)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hsplit]
  have h2 := mul_le_mul_of_nonneg_right hJle he.le
  linarith

end ColdGrad

end ThermoBlowup
