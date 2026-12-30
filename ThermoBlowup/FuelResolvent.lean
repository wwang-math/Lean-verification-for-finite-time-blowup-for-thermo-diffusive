/-
# The uniform regular scalar resolvent (Theorem `fuelcommonv4:resolvent`, quantitative core)

> **Theorem `fuelcommonv4:resolvent`.** For the constructed profiles, take `β` large so that
> `C_h ≤ 2` and `μ ≤ a/20`. Let `T_Y` be the part of `T_m` in `Y_f`. Then
> `Re⟨-T_Y u, u⟩_X ≥ (a/5)‖u‖²_X` (`fuelcommonv4:coercive`), and for every `Re z ≥ -a/16`,
> `‖(z - T_Y)^{-1}‖ ≤ 12/(a + |z|)` (`fuelcommonv4:Yresolvent`). Consequently ... (pole
> decomposition and derivative bounds).

Here `T = ν∂² - ax∂ + μ - E` on `X = L²(m dx)`, `m = e^{-ax²/2}`, `ν ∈ [1/2, 1]`, and
`Y_f = {u : ⟨u, h⟩_X = 0}` with `h = f m_ν/m`.

The paper's argument is quantitative and works on the form level. This file proves it in that
form.

* `fuel_coercive`: from the real-part identity
  `Re⟨-Tu,u⟩ = ν‖u'‖² + (1-ν)a²/2 ‖xu‖² + ‖√E u‖² - ((1-ν)a/2 + μ)‖u‖²` and the constrained
  Poincaré inequality `‖u'‖² ≥ a‖u‖²` (that is, `C_h ≤ 2` in `fuelcommonv4:poincare`):
  `Re⟨-Tu,u⟩ ≥ (a/5)‖u‖²`.
* `fuel_imag_le`: `|Im⟨-Tu,u⟩| ≤ (1-ν)a‖xu‖‖u'‖` implies `|Im| ≤ 2 Re`.
* `sector_geometry`: if `Re z ≥ -a/16` and `w = α + iγ` with `α ≥ a/5`, `|γ| ≤ 2α`, then
  `a + |z| < 12|z + w|`.
* `resolvent_lower_bound`, `fuel_resolvent_abstract`: in any complex inner product space these
  give `‖(z - T)u‖ ≥ (a + |z|)/12 ‖u‖`, the a priori form of `fuelcommonv4:Yresolvent`.
* `fuel_form_identity`, `fuel_coercive_test`: the real-part identity by integration by parts, and
  the coercivity `⟨-Tf, f⟩_X ≥ (a/5)‖f‖²_X` for the actual operator on real `C²` test functions
  with `f'(0) = 0`, compact support and `⟨f, h⟩_X = 0`, using the formalized constrained Poincaré
  inequality.

Not formalized: the closed operator `T_Y` and its domain, existence of the resolvent (which uses
the spectral gap of Theorem `fuelv4:theorem`), the pole decomposition and the derivative bounds.
-/
import ThermoBlowup.GaussPoincare
import ThermoBlowup.CoreConstraint
import Mathlib.Analysis.InnerProductSpace.Basic

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The numerical range -/

/-- **Coercivity** (`fuelcommonv4:coercive`), on the level of the quadratic form:
with `U2 = ‖u‖²`, `D2 = ‖u'‖² ≥ a U2`, `X2 = ‖xu‖²`, `E2 = ‖√E u‖²`,
`ν D2 + (1-ν)a²/2 X2 + E2 - ((1-ν)a/2 + μ) U2 ≥ (a/5) U2`. -/
theorem fuel_coercive {a ν μ U2 D2 X2 E2 : ℝ} (ha : 0 < a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hμ : μ ≤ a / 20) (hU : 0 ≤ U2) (hX : 0 ≤ X2) (hE : 0 ≤ E2) (hP : a * U2 ≤ D2) :
    a / 5 * U2 ≤ ν * D2 + (1 - ν) * a ^ 2 / 2 * X2 + E2 - ((1 - ν) * a / 2 + μ) * U2 := by
  obtain ⟨hν1, hν2⟩ := hν
  have h1 : ν * (a * U2) ≤ ν * D2 := mul_le_mul_of_nonneg_left hP (by linarith)
  have h2 : 0 ≤ (1 - ν) * a ^ 2 / 2 * X2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (mul_nonneg ha.le hU),
    mul_nonneg (sub_nonneg.mpr hμ) hU]

/-- **The imaginary part is at most twice the real part**: if
`Im² ≤ ((1-ν)a)² ‖xu‖² ‖u'‖²`, then `|Im| ≤ 2 Re`, where `Re` is the real-part form. -/
theorem fuel_imag_le {a ν μ U2 D2 X2 E2 I : ℝ} (ha : 0 < a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hμ : μ ≤ a / 20) (hU : 0 ≤ U2) (hD : 0 ≤ D2) (hX : 0 ≤ X2) (hE : 0 ≤ E2)
    (hP : a * U2 ≤ D2) (hI : I ^ 2 ≤ ((1 - ν) * a) ^ 2 * X2 * D2) :
    |I| ≤ 2 * (ν * D2 + (1 - ν) * a ^ 2 / 2 * X2 + E2 - ((1 - ν) * a / 2 + μ) * U2) := by
  obtain ⟨hν1, hν2⟩ := hν
  have hs := fuel_coercive ha ⟨hν1, hν2⟩ hμ hU hX hE hP
  set s := ν * D2 + (1 - ν) * a ^ 2 / 2 * X2 + E2 - ((1 - ν) * a / 2 + μ) * U2 with hsdef
  set Q := ν * D2 + (1 - ν) * a ^ 2 / 2 * X2 with hQdef
  have h1ν : 0 ≤ 1 - ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  -- `Q² ≥ 2ν(1-ν)a² X2 D2`
  have hQ2 : 2 * ν * (1 - ν) * a ^ 2 * X2 * D2 ≤ Q ^ 2 := by
    nlinarith [sq_nonneg (ν * D2 - (1 - ν) * a ^ 2 / 2 * X2)]
  -- `I² ≤ Q²/2`
  have hI2 : I ^ 2 ≤ Q ^ 2 / 2 := by
    have h3 : 2 * ν * ((1 - ν) * a) ^ 2 * X2 * D2 ≤ ν * Q ^ 2 := by
      have h4 : 2 * ν * ((1 - ν) * a) ^ 2 * X2 * D2 =
          (1 - ν) * (2 * ν * (1 - ν) * a ^ 2 * X2 * D2) := by ring
      have h5 : (1 - ν) * (2 * ν * (1 - ν) * a ^ 2 * X2 * D2) ≤ (1 - ν) * Q ^ 2 :=
        mul_le_mul_of_nonneg_left hQ2 h1ν
      have h6 : (1 - ν) * Q ^ 2 ≤ ν * Q ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Q)
      linarith
    have h7 : 2 * ((1 - ν) * a) ^ 2 * X2 * D2 ≤ Q ^ 2 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hν0
      nlinarith
    linarith
  -- `Q ≤ s + ωU2 ≤ (5/2) s`
  have hω : ((1 - ν) * a / 2 + μ) * U2 ≤ 3 / 2 * s := by
    have h8 : (1 - ν) * a / 2 + μ ≤ 3 * a / 10 := by nlinarith
    have h9 : ((1 - ν) * a / 2 + μ) * U2 ≤ 3 * a / 10 * U2 :=
      mul_le_mul_of_nonneg_right h8 hU
    nlinarith
  have hQs : Q ≤ 5 / 2 * s := by
    have : s = Q + E2 - ((1 - ν) * a / 2 + μ) * U2 := by rw [hsdef, hQdef]
    linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hQ2s : Q ^ 2 ≤ (5 / 2 * s) ^ 2 := pow_le_pow_left₀ hQ0 hQs 2
  have hfin : I ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' hfin (by positivity) |> fun h => abs_le.mpr h

/-- **The sector geometry** of the paper: if `Re z ≥ -a/16` and `w = α + iγ` with `α ≥ a/5`,
`|γ| ≤ 2α`, then `a + |z| < 12 |z + w|`. -/
theorem sector_geometry {a : ℝ} (ha : 0 < a) {z w : ℂ} (hz : -(a / 16) ≤ z.re)
    (hα : a / 5 ≤ w.re) (hγ : |w.im| ≤ 2 * w.re) : a + ‖z‖ < 12 * ‖z + w‖ := by
  set d := ‖z + w‖ with hd
  have hd1 : (z + w).re ≤ d := Complex.re_le_norm _
  have hre : (z + w).re = z.re + w.re := Complex.add_re _ _
  have hd0 : 11 * a / 80 ≤ d := by linarith
  have hαd : w.re ≤ d + a / 16 := by linarith
  have hw0 : 0 ≤ w.re := by linarith
  have hw : ‖w‖ ≤ √5 * w.re := by
    have h1 : ‖w‖ ^ 2 ≤ (√5 * w.re) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_sqrt (by norm_num)]
      have : w.im ^ 2 ≤ (2 * w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
      nlinarith
    have h2 : 0 ≤ √5 * w.re := by positivity
    nlinarith [norm_nonneg w]
  have hz' : ‖z‖ ≤ d + ‖w‖ := by
    calc ‖z‖ = ‖(z + w) - w‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + w‖ + ‖w‖ := norm_sub_le _ _
  have h5 : √5 < 9 / 4 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have h5' : 0 ≤ √5 := sqrt_nonneg _
  have h6 : √5 * w.re ≤ √5 * (d + a / 16) := mul_le_mul_of_nonneg_left hαd h5'
  have h7 : √5 * (d + a / 16) ≤ 9 / 4 * (d + a / 16) :=
    mul_le_mul_of_nonneg_right h5.le (by linarith)
  linarith

/-- **The a priori resolvent bound**: in a complex inner product space, if `v` (standing for `Tu`)
satisfies `Re⟨u, -v⟩ ≥ (a/5)‖u‖²` and `|Im⟨u, -v⟩| ≤ 2 Re⟨u, -v⟩`, then
`‖z u - v‖ ≥ (a + |z|)/12 ‖u‖` for every `Re z ≥ -a/16`. -/
theorem resolvent_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : ℝ} (ha : 0 < a) {u v : E} (hre : a / 5 * ‖u‖ ^ 2 ≤ (inner ℂ u (-v)).re)
    (him : |(inner ℂ u (-v)).im| ≤ 2 * (inner ℂ u (-v)).re) {z : ℂ} (hz : -(a / 16) ≤ z.re) :
    (a + ‖z‖) / 12 * ‖u‖ ≤ ‖z • u - v‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn2 : 0 < ‖u‖ ^ 2 := by positivity
  set p : ℂ := inner ℂ u (-v) with hp
  set w : ℂ := p / ((‖u‖ ^ 2 : ℝ) : ℂ) with hw
  have hc : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
  have hwre : w.re = p.re / ‖u‖ ^ 2 := by rw [hw, Complex.div_ofReal_re]
  have hwim : w.im = p.im / ‖u‖ ^ 2 := by rw [hw, Complex.div_ofReal_im]
  have hα : a / 5 ≤ w.re := by rw [hwre, le_div_iff₀ hn2]; linarith
  have hγ : |w.im| ≤ 2 * w.re := by
    rw [hwim, hwre, abs_div, abs_of_pos hn2, ← mul_div_assoc, div_le_div_iff_of_pos_right hn2]
    exact him
  have hgeo := sector_geometry ha hz hα hγ
  have hpv : inner ℂ u v = -p := by rw [hp, inner_neg_right, neg_neg]
  have hinner : inner ℂ u (z • u - v) = ((‖u‖ ^ 2 : ℝ) : ℂ) * (z + w) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hpv, hw, mul_add,
      mul_div_cancel₀ _ hc]
    push_cast
    ring_nf
    rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u (z • u - v)
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn2] at hcs
  -- `‖u‖² ‖z + w‖ ≤ ‖u‖ ‖zu - v‖`
  have h1 : ‖u‖ * ‖z + w‖ ≤ ‖z • u - v‖ := by
    have : ‖u‖ * (‖u‖ * ‖z + w‖) ≤ ‖u‖ * ‖z • u - v‖ := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have h2 : (a + ‖z‖) / 12 ≤ ‖z + w‖ := by linarith
  calc (a + ‖z‖) / 12 * ‖u‖ ≤ ‖z + w‖ * ‖u‖ := mul_le_mul_of_nonneg_right h2 hn.le
    _ = ‖u‖ * ‖z + w‖ := mul_comm _ _
    _ ≤ ‖z • u - v‖ := h1

/-- **Theorem `fuelcommonv4:resolvent`, form level.** In a complex inner product space, let
`v = Tu` satisfy the real-part identity
`Re⟨u, -v⟩ = ν D2 + (1-ν)a²/2 X2 + E2 - ((1-ν)a/2 + μ)‖u‖²` with `D2, X2, E2 ≥ 0`, the
imaginary-part bound `Im⟨u, -v⟩² ≤ ((1-ν)a)² X2 D2`, and the constrained Poincaré inequality
`D2 ≥ a‖u‖²`. Then `Re⟨-Tu, u⟩ ≥ (a/5)‖u‖²` and `‖(z - T)u‖ ≥ (a + |z|)/12 ‖u‖` for
`Re z ≥ -a/16`. (With `D2 = ‖u'‖²`, `X2 = ‖xu‖²`, `E2 = ‖√E u‖²` these are the paper's
hypotheses on `D(T_Y)`.) -/
theorem fuel_resolvent_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a ν μ : ℝ} (ha : 0 < a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hμ : μ ≤ a / 20)
    {u v : E} {D2 X2 E2 : ℝ} (hD : 0 ≤ D2) (hX : 0 ≤ X2) (hE : 0 ≤ E2)
    (hreal : (inner ℂ u (-v)).re =
      ν * D2 + (1 - ν) * a ^ 2 / 2 * X2 + E2 - ((1 - ν) * a / 2 + μ) * ‖u‖ ^ 2)
    (himag : (inner ℂ u (-v)).im ^ 2 ≤ ((1 - ν) * a) ^ 2 * X2 * D2)
    (hP : a * ‖u‖ ^ 2 ≤ D2) :
    a / 5 * ‖u‖ ^ 2 ≤ (inner ℂ u (-v)).re ∧
      ∀ z : ℂ, -(a / 16) ≤ z.re → (a + ‖z‖) / 12 * ‖u‖ ≤ ‖z • u - v‖ := by
  have hU : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hco := fuel_coercive ha hν hμ hU hX hE hP
  have him := fuel_imag_le ha hν hμ hU hD hX hE hP himag
  rw [← hreal] at hco him
  exact ⟨hco, fun z hz => resolvent_lower_bound ha hco him hz⟩

/-! ### The real-part identity for the actual operator -/

/-- **The real-form identity** (`fuelcommonv4:realform`) for real test functions: for `f ∈ C²`
with `f'(0) = 0` and `f(L) = 0`,
`∫_0^L (-Tf) f m = ∫_0^L (ν f'² + (1-ν)a²/2 x²f² + E f² - ((1-ν)a/2 + μ) f²) m`, where
`T f = ν f'' - a x f' + μ f - E f` and `m = e^{-ax²/2}`. The boundary terms are those of
`-ν f' f m + (1-ν)(a/2) x f² m`, which vanish at both ends. -/
theorem fuel_form_identity {a ν μ L : ℝ} {E f f' f'' : ℝ → ℝ}
    (hEc : Continuous E) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''c : Continuous f'') (h0 : f' 0 = 0) (hL0 : f L = 0) :
    ∫ x in (0 : ℝ)..L, (-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x * gw a x =
      ∫ x in (0 : ℝ)..L, (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) +
        E x * f x ^ 2 - ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hgc := continuous_gw a
  set Φ : ℝ → ℝ := fun x => -ν * (f' x * f x * gw a x) + (1 - ν) * a / 2 * (x * (f x * f x) *
    gw a x) with hΦ
  have hΦd : ∀ x, HasDerivAt Φ
      ((-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x * gw a x -
        (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) + E x * f x ^ 2 -
          ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x) x := by
    intro x
    have h1 := (((hf' x).fun_mul (hf x)).fun_mul (hasDerivAt_gw a x)).const_mul (-ν)
    have h2 := (((hasDerivAt_id' x).fun_mul ((hf x).fun_mul (hf x))).fun_mul
      (hasDerivAt_gw a x)).const_mul ((1 - ν) * a / 2)
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  have hcont : Continuous (fun x => (-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x *
      gw a x - (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) + E x * f x ^ 2 -
        ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x) := by fun_prop
  have hint := integral_eq_sub_of_hasDerivAt (fun x _ => hΦd x) (hcont.intervalIntegrable 0 L)
  have hΦL : Φ L = 0 := by simp only [hΦ, hL0]; ring
  have hΦ0 : Φ 0 = 0 := by simp only [hΦ, h0]; ring
  rw [hΦL, hΦ0, sub_zero] at hint
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x =>
      (-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x * gw a x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x => (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) +
      E x * f x ^ 2 - ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x)).intervalIntegrable _ _)] at hint
  linarith

/-- On `(0, ∞)`, a continuous function vanishing on `[L, ∞)` is integrable and its integral is
the integral over `[0, L]`. -/
lemma setIntegral_Ioi_eq_interval {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : Continuous g)
    (hz : ∀ x, L ≤ x → g x = 0) :
    IntegrableOn g (Ioi 0) ∧ ∫ x in Ioi 0, g x = ∫ x in (0 : ℝ)..L, g x := by
  have hzero : ∀ x, x ∉ Ioc 0 L → x ∈ Ioi (0 : ℝ) → g x = 0 := by
    intro x hx hpos
    have : L < x := by
      by_contra h; push Not at h; exact hx ⟨hpos, h⟩
    exact hz x this.le
  have h1 : IntegrableOn g (Ioc 0 L) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn g (Ioi L) := by
    refine (integrableOn_zero (μ := volume) (s := Ioi L)).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    exact (hz x (le_of_lt hx)).symm
  have hI : IntegrableOn g (Ioi 0) := by
    have : Ioi (0 : ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL).symm
    rw [this]; exact h1.union h2
  refine ⟨hI, ?_⟩
  rw [intervalIntegral.integral_of_le hL]
  have e : ∫ x in Ioi 0, g x = ∫ x in Ioi 0, (Ioc 0 L).indicator g x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    by_cases h : x ∈ Ioc 0 L
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hzero x h hx]
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- **Coercivity on real test functions** (`fuelcommonv4:coercive` for real `C²` functions with
`f'(0) = 0` and support in `[0, L]`): if `C_h ≤ 2`, `ν ∈ [1/2, 1]`, `μ ≤ a/20` and
`E ≥ 0`, then `⟨f, h⟩_X = 0` implies `⟨-Tf, f⟩_X ≥ (a/5)‖f‖²_X`. -/
theorem fuel_coercive_test {a ν μ L : ℝ} (ha : 0 < a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hμ : μ ≤ a / 20) (hL : 0 ≤ L) {E f f' f'' h : ℝ → ℝ}
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''c : Continuous f'') (h0 : f' 0 = 0) (hsupp : ∀ x, L ≤ x → f x = 0 ∧ f' x = 0)
    (hhc : Continuous h) (hh2 : IntegrableOn (fun x => h x ^ 2 * gw a x) (Ioi 0))
    (hB : ∫ x in Ioi 0, h x * gw a x ≠ 0) (hCh : constraintConst a h ≤ 2)
    (horth : ∫ x in Ioi 0, f x * h x * gw a x = 0) :
    a / 5 * ∫ x in Ioi 0, f x ^ 2 * gw a x ≤
      ∫ x in Ioi 0, (-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x * gw a x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hgc := continuous_gw a
  -- the integrals over `(0, ∞)` are integrals over `[0, L]`
  obtain ⟨hU2i, hU2⟩ := setIntegral_Ioi_eq_interval (g := fun x => f x ^ 2 * gw a x) hL
    (by fun_prop) (fun x hx => by simp [(hsupp x hx).1])
  obtain ⟨hD2i, hD2⟩ := setIntegral_Ioi_eq_interval (g := fun x => f' x ^ 2 * gw a x) hL
    (by fun_prop) (fun x hx => by simp [(hsupp x hx).2])
  obtain ⟨-, hLHS⟩ := setIntegral_Ioi_eq_interval
    (g := fun x => (-(ν * f'' x - a * x * f' x + μ * f x - E x * f x)) * f x * gw a x) hL
    (by fun_prop) (fun x hx => by simp [(hsupp x hx).1])
  -- the constrained Poincaré inequality with `C_h ≤ 2`
  have hPoinc := constrained_gauss_poincare ha hfc (fun x _ => hf x) hf'c.continuousOn hhc hU2i
    hD2i hh2 horth hB
  have hCh' : (∫ x in Ioi 0, gw a x) * (∫ x in Ioi 0, h x ^ 2 * gw a x) /
      (∫ x in Ioi 0, h x * gw a x) ^ 2 ≤ 2 := hCh
  have hD0 : 0 ≤ ∫ x in Ioi 0, f' x ^ 2 * gw a x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hP : a * ∫ x in Ioi 0, f x ^ 2 * gw a x ≤ ∫ x in Ioi 0, f' x ^ 2 * gw a x := by
    have h1 : ((∫ x in Ioi 0, gw a x) * (∫ x in Ioi 0, h x ^ 2 * gw a x) /
        (∫ x in Ioi 0, h x * gw a x) ^ 2) / (2 * a) * ∫ x in Ioi 0, f' x ^ 2 * gw a x ≤
        2 / (2 * a) * ∫ x in Ioi 0, f' x ^ 2 * gw a x :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCh' (by positivity)) hD0
    have h2 : 2 / (2 * a) * ∫ x in Ioi 0, f' x ^ 2 * gw a x =
        (∫ x in Ioi 0, f' x ^ 2 * gw a x) / a := by field_simp
    have h3 := le_trans hPoinc (h1.trans h2.le)
    rw [le_div_iff₀ ha] at h3
    linarith
  -- the form identity and its splitting
  have hform := fuel_form_identity (a := a) (ν := ν) (μ := μ) hEc hf hf' hf''c h0
    (hsupp L le_rfl).1
  have hsplit : ∫ x in (0 : ℝ)..L, (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) +
        E x * f x ^ 2 - ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x =
      ν * (∫ x in (0 : ℝ)..L, f' x ^ 2 * gw a x) +
        (1 - ν) * a ^ 2 / 2 * (∫ x in (0 : ℝ)..L, x ^ 2 * f x ^ 2 * gw a x) +
        (∫ x in (0 : ℝ)..L, E x * f x ^ 2 * gw a x) -
        ((1 - ν) * a / 2 + μ) * (∫ x in (0 : ℝ)..L, f x ^ 2 * gw a x) := by
    have e : (fun x => (ν * f' x ^ 2 + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2) +
        E x * f x ^ 2 - ((1 - ν) * a / 2 + μ) * f x ^ 2) * gw a x) =
        fun x => ν * (f' x ^ 2 * gw a x) + (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2 * gw a x) +
          E x * f x ^ 2 * gw a x - ((1 - ν) * a / 2 + μ) * (f x ^ 2 * gw a x) := by
      funext x; ring
    rw [e]
    have c1 : Continuous (fun x => f' x ^ 2 * gw a x) := by fun_prop
    have c2 : Continuous (fun x => x ^ 2 * f x ^ 2 * gw a x) := by fun_prop
    have c3 : Continuous (fun x => E x * f x ^ 2 * gw a x) := by fun_prop
    have c4 : Continuous (fun x => f x ^ 2 * gw a x) := by fun_prop
    have i123 : Continuous (fun x => ν * (f' x ^ 2 * gw a x) +
        (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2 * gw a x) + E x * f x ^ 2 * gw a x) := by fun_prop
    have i12 : Continuous (fun x => ν * (f' x ^ 2 * gw a x) +
        (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2 * gw a x)) := by fun_prop
    have i1 : Continuous (fun x => ν * (f' x ^ 2 * gw a x)) := by fun_prop
    have i2 : Continuous (fun x => (1 - ν) * a ^ 2 / 2 * (x ^ 2 * f x ^ 2 * gw a x)) := by fun_prop
    have i4 : Continuous (fun x => ((1 - ν) * a / 2 + μ) * (f x ^ 2 * gw a x)) := by fun_prop
    rw [intervalIntegral.integral_sub (i123.intervalIntegrable _ _) (i4.intervalIntegrable _ _),
      intervalIntegral.integral_add (i12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hX0 : 0 ≤ ∫ x in (0 : ℝ)..L, x ^ 2 * f x ^ 2 * gw a x :=
    intervalIntegral.integral_nonneg hL fun x _ => by have := gw_pos a x; positivity
  have hE0' : 0 ≤ ∫ x in (0 : ℝ)..L, E x * f x ^ 2 * gw a x :=
    intervalIntegral.integral_nonneg hL fun x _ => by
      have := gw_pos a x; have := hE0 x; positivity
  have hU0 : 0 ≤ ∫ x in (0 : ℝ)..L, f x ^ 2 * gw a x :=
    intervalIntegral.integral_nonneg hL fun x _ => by have := gw_pos a x; positivity
  rw [hU2, hD2] at hP
  have hco := fuel_coercive ha hν hμ hU0 hX0 hE0' hP
  rw [hLHS, hform, hsplit, hU2]
  exact hco

end ThermoBlowup
