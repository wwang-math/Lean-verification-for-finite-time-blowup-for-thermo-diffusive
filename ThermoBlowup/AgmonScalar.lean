/-
# Task B, part 1: rotated coercivity of the scalar form on the sector `|arg z| ≤ π/2 + δ₀`
(Theorem `agmonv4:scalar`, first step; milestone M1) and existence of the scalar inverse there.

Setting (the project's realization, `FuelCommon.lean`): `𝓗 = L²((0, ∞), e^{-ax²/2}dx)`
(`Lp ℂ 2 (ouMeasure a)`), `T = commonOp = ν∂² - ax∂ + V` on the Hermite domain `ouDomain`, with a
bounded measurable real potential `V`. The paper's operator `z - 𝒜_d - μ + E` is `z - T` with
`d = ν ∈ [1/2, 1]` and `V = μ - E`; the hypotheses `V ≤ μ ≤ a` are exactly `E ≥ 0`, `μ ≤ a`
(no bound on `sup E` enters any constant).

* `sector_of_arg`: `|arg z| ≤ π/2 + δ₀` with `0 ≤ δ₀ < π/8` implies `Re z ≥ -(2/5)|z|`; the
  estimates of M1–M4 are proved on the larger set `Re z ≥ -(11/20)|z|`, `|z| ≥ 10a` (which contains
  the paper's sector), those of M5 on `Re z ≥ -(2/5)|z|`, `|z| ≥ 20a` (`AgmonScalar7.lean`).
* `sector_rotation`: on `Re z ≥ -(11/20)|z|`, `Re z + |Im z| ≥ |z|/4` (the rotation by
  `e^{-iθ}`, `θ = sgn(Im z)π/4`, up to the factor `√2`).
* `sector_coercive` (**M1**): with `Q(u) = ν‖u'‖² + (1 - ν)(a²/2)‖xu‖²` and
  `𝓔(u) = ∫(μ - V)|u|² = ‖E^{1/2}u‖²`, for `|z| ≥ 10a`:
  `Q(u)/4 + 𝓔(u) + (|z|/8)‖u‖² ≤ 2|⟨u, (z - T)u⟩|`, hence
  `Q(u) + 𝓔(u) + |z|‖u‖² ≤ 16|⟨u, (z - T)u⟩|` (`sector_energy_coercive`).
* `sector_inverse_exists`: `z - T` is injective, and the compact-resolvent realization gives a
  bounded inverse `Φ_z : 𝓗 → ouDomain`; it is a two-sided inverse, `‖Φ_z‖ ≤ 16/|z|`, and the energy
  bound `Q(Φ_zg) + 𝓔(Φ_zg) + |z|‖Φ_zg‖² ≤ 256‖g‖²/|z|` holds (`sector_inverse_bounds`).
-/
import ThermoBlowup.KernelJoint
import ThermoBlowup.TransOut

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### The sector -/

/-- `sin δ₀ < 2/5` for `0 ≤ δ₀ < π/8`. -/
lemma sin_lt_two_fifths {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ < π / 8) : Real.sin δ₀ < 2 / 5 := by
  have hs : Real.sin δ₀ ≤ δ₀ := Real.sin_le h0
  have hpi : π < 3.15 := Real.pi_lt_d2
  linarith

/-- **The sector in terms of the real part**: if `0 ≤ δ₀ < π/8` and `|arg z| ≤ π/2 + δ₀`, then
`Re z ≥ -(sin δ₀)|z| ≥ -(2/5)|z|`. -/
theorem sector_of_arg {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ < π / 8) {z : ℂ}
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) : -(2 / 5 * ‖z‖) ≤ z.re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hcos : Real.cos (π / 2 + δ₀) ≤ Real.cos (Complex.arg z) := by
    rw [← Real.cos_abs (Complex.arg z)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ harg
    linarith [Real.pi_pos]
  rw [add_comm, Real.cos_add_pi_div_two] at hcos
  have hre := Complex.norm_mul_cos_arg z
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hs := sin_lt_two_fifths h0 h1
  have : ‖z‖ * (-Real.sin δ₀) ≤ ‖z‖ * Real.cos (Complex.arg z) :=
    mul_le_mul_of_nonneg_left hcos hn
  nlinarith

/-- **The rotation inequality on the sector**: if `Re z ≥ -(11/20)|z|`, then
`Re z + |Im z| ≥ |z|/4`. -/
theorem sector_rotation {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) : ‖z‖ / 4 ≤ z.re + |z.im| := by
  have hR : ‖z‖ ^ 2 = z.re ^ 2 + |z.im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hy : 0 ≤ |z.im| := abs_nonneg _
  by_contra hcon'
  have hcon := not_le.mp hcon'
  -- `|Im z| < |z|/4 - Re z`, so `|z|² < 2Re z² - |z|Re z/2 + |z|²/16 ≤ 0.9425|z|²`
  have h1 : |z.im| ^ 2 < (‖z‖ / 4 - z.re) ^ 2 := by
    have h2 : |z.im| < ‖z‖ / 4 - z.re := by linarith
    exact pow_lt_pow_left₀ h2 hy (by norm_num)
  have hxl : z.re < ‖z‖ / 4 := by linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ z.re + 11 / 20 * ‖z‖) (by linarith : 0 ≤ ‖z‖ / 4 - z.re)]

/-! ### Rotated coercivity on the sector (M1) -/

section Sector

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- The coercive part of the scalar form, `Q(u) = ν‖u'‖² + (1 - ν)(a/2)‖B‖²`, where
`‖u'‖² = formD2 u = ∫m|û'|²` and `‖B‖²/a = ∫m x²|û|²`; so `Q(u) = ν‖u'‖² + (1 - ν)(a²/2)‖xu‖²`. -/
noncomputable def formQ (ν : ℝ) (u : ouDomain ha) : ℝ :=
  ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2

/-- The potential energy `𝓔(u) = μ‖u‖² - Re⟨u, M_Vu⟩ = ∫(μ - V)|u|²m = ‖E^{1/2}u‖²`. -/
noncomputable def potE (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (μ : ℝ) (u : 𝓗) : ℝ :=
  μ * ‖u‖ ^ 2 - (inner ℂ u (mulOp V hV hK0 hK u)).re

lemma formQ_nonneg (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) : 0 ≤ formQ ν u := by
  have := formD2_nonneg u
  have : 0 ≤ 1 - ν := by linarith
  have : 0 ≤ ν := by linarith
  unfold formQ
  have := ha.le
  positivity

lemma potE_nonneg (hVμ : ∀ x, V x ≤ μ) (u : 𝓗) : 0 ≤ potE V hV hK0 hK μ u := by
  have := re_inner_mulOp_le V hV hK0 hK hVμ u
  unfold potE
  linarith

/-- `𝓔(u) = ∫(μ - V)|u|² dm`. -/
lemma potE_eq_integral (u : 𝓗) :
    potE V hV hK0 hK μ u = ∫ x, (μ - V x) * ‖u x‖ ^ 2 ∂(ouMeasure a) := by
  have hi : Integrable (fun x => ‖u x‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hi2 : Integrable (fun x => V x * ‖u x‖ ^ 2) (ouMeasure a) := by
    refine Integrable.mono' (hi.const_mul K) ?_ (ae_of_all _ fun x => ?_)
    · exact (hV.aestronglyMeasurable).mul hi.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hK x) (by positivity)
  unfold potE
  rw [re_inner_mulOp_self, norm_sq_eq_integral, ← integral_const_mul,
    ← integral_sub (hi.const_mul μ) hi2]
  congr 1; funext x; ring

/-- **M1, the rotated coercivity on the sector** (proof of Theorem `agmonv4:scalar`): for
`μ ≤ a`, `Re z ≥ -(11/20)|z|` and `|z| ≥ 10a`, every `u` in the domain satisfies
`Q(u)/4 + 𝓔(u) + (|z|/8)‖u‖² ≤ 2|⟨u, (z - T)u⟩|`. The constants do not depend on `E = μ - V`,
`a`, `ν ∈ [1/2, 1]` or `μ`. -/
theorem sector_coercive (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (u : ouDomain ha) :
    formQ ν u / 4 + potE V hV hK0 hK μ (u : 𝓗) + ‖z‖ / 8 * ‖(u : 𝓗)‖ ^ 2 ≤
      2 * ‖inner ℂ (u : 𝓗) (z • (u : 𝓗) - 𝐓 u)‖ := by
  set S : ℝ := ‖(u : 𝓗)‖ ^ 2 with hS
  set A := inner ℂ (u : 𝓗) (-(𝐓 u)) with hA
  set Q := formQ ν u with hQ
  set P := potE V hV hK0 hK μ (u : 𝓗) with hP
  set Z := inner ℂ (u : 𝓗) (z • (u : 𝓗) - 𝐓 u) with hZ
  have hS0 : 0 ≤ S := by positivity
  have hZe : Z = z * (S : ℂ) + A := by
    rw [hZ, inner_sub_right, inner_smul_right, inner_self_ofReal, hA, inner_neg_right]; ring
  have hZr : Z.re = z.re * S + A.re := by rw [hZe]; simp [Complex.mul_re]
  have hZi : Z.im = z.im * S + A.im := by rw [hZe]; simp [Complex.mul_im]
  -- the real part of the form: `Re A = Q + 𝓔 - ((1 - ν)a/2 + μ)S`
  have hAr : A.re = Q + P - ((1 - ν) * a / 2 + μ) * S := by
    have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) ha
      (μ := μ) u
    rw [hA, hf, hQ, hP, formQ, potE]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hAi : |A.im| ≤ 3 / 4 * Q := commonOp_imag_le ha hν1 hν2 V hV hK0 hK u
  have hImZ : |z.im| * S - |A.im| ≤ |Z.im| := by
    rw [hZi]
    have e : |z.im| * S = |z.im * S| := by rw [abs_mul, abs_of_nonneg hS0]
    rw [e]
    have h := abs_sub_abs_le_abs_sub (z.im * S) (-A.im)
    rw [abs_neg, sub_neg_eq_add] at h
    exact h
  have hreZ : Z.re ≤ |Z.re| := le_abs_self _
  have hrot := sector_rotation hz
  have hzS : ‖z‖ / 4 * S ≤ (z.re + |z.im|) * S := mul_le_mul_of_nonneg_right hrot hS0
  have hμS : μ * S ≤ a * S := mul_le_mul_of_nonneg_right hμa hS0
  have hνS : (1 - ν) * a / 2 * S ≤ a / 4 * S :=
    mul_le_mul_of_nonneg_right (by nlinarith) hS0
  have hRS : 10 * a * S ≤ ‖z‖ * S := mul_le_mul_of_nonneg_right hzR hS0
  have hZn : ‖Z‖ ≤ ‖(u : 𝓗)‖ * ‖z • (u : 𝓗) - 𝐓 u‖ := norm_inner_le_norm _ _
  have hri : |Z.re| + |Z.im| ≤ 2 * ‖Z‖ := by
    linarith only [Complex.abs_re_le_norm Z, Complex.abs_im_le_norm Z]
  have hQ0 : 0 ≤ Q := formQ_nonneg hν1 hν2 u
  linarith only [hZr, hAr, hAi, hImZ, hreZ, hzS, hμS, hνS, hRS, hri, hQ0]

/-- **M1 in the energy norm**: `‖u‖²_{V_R} = Q(u) + 𝓔(u) + |z|‖u‖² ≤ 16|⟨u, (z - T)u⟩|`. -/
theorem sector_energy_coercive (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (u : ouDomain ha) :
    formQ ν u + potE V hV hK0 hK μ (u : 𝓗) + ‖z‖ * ‖(u : 𝓗)‖ ^ 2 ≤
      16 * ‖inner ℂ (u : 𝓗) (z • (u : 𝓗) - 𝐓 u)‖ := by
  have h := sector_coercive (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hμa hz hzR u
  have hP := potE_nonneg (hV := hV) (hK0 := hK0) (hK := hK) hVμ (u : 𝓗)
  have hQ := formQ_nonneg hν1 hν2 u
  linarith

/-- The resolvent bounds from the coercivity: `‖u‖ ≤ 16‖f‖/|z|`, the energy
`Q(u) + 𝓔(u) + |z|‖u‖² ≤ 256‖f‖²/|z|`, for `f = (z - T)u`. -/
theorem sector_apriori (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (u : ouDomain ha) :
    ‖(u : 𝓗)‖ ≤ 16 / ‖z‖ * ‖z • (u : 𝓗) - 𝐓 u‖ ∧
      formQ ν u + potE V hV hK0 hK μ (u : 𝓗) + ‖z‖ * ‖(u : 𝓗)‖ ^ 2 ≤
        256 / ‖z‖ * ‖z • (u : 𝓗) - 𝐓 u‖ ^ 2 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h := sector_coercive (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hμa hz hzR u
  have hP := potE_nonneg (hV := hV) (hK0 := hK0) (hK := hK) hVμ (u : 𝓗)
  have hQ := formQ_nonneg hν1 hν2 u
  set f := z • (u : 𝓗) - 𝐓 u
  have hZn : ‖inner ℂ (u : 𝓗) f‖ ≤ ‖(u : 𝓗)‖ * ‖f‖ := norm_inner_le_norm _ _
  have hn : ‖(u : 𝓗)‖ ≤ 16 / ‖z‖ * ‖f‖ := by
    rcases (norm_nonneg (u : 𝓗)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖z‖ / 8 * ‖(u : 𝓗)‖ * ‖(u : 𝓗)‖ ≤ 2 * ‖f‖ * ‖(u : 𝓗)‖ := by nlinarith
      have h2 := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
      nlinarith
  refine ⟨hn, ?_⟩
  have h3 : ‖(u : 𝓗)‖ * ‖f‖ ≤ 16 / ‖z‖ * ‖f‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hn (norm_nonneg f)
    calc ‖(u : 𝓗)‖ * ‖f‖ ≤ 16 / ‖z‖ * ‖f‖ * ‖f‖ := this
      _ = 16 / ‖z‖ * ‖f‖ ^ 2 := by ring
  have h4 := sector_energy_coercive (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa
    hz hzR u
  calc formQ ν u + potE V hV hK0 hK μ (u : 𝓗) + ‖z‖ * ‖(u : 𝓗)‖ ^ 2
      ≤ 16 * ‖inner ℂ (u : 𝓗) f‖ := h4
    _ ≤ 16 * (16 / ‖z‖ * ‖f‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left (hZn.trans h3) (by norm_num)
    _ = 256 / ‖z‖ * ‖f‖ ^ 2 := by ring

/-- **`z - T` is injective on the sector.** -/
theorem sector_injective (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (u : ouDomain ha)
    (hu : z • (u : 𝓗) - 𝐓 u = 0) : (u : 𝓗) = 0 := by
  have h := (sector_apriori (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hz hzR hz0
    u).1
  rw [hu, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- **The scalar inverse exists on the sector** (Theorem `agmonv4:scalar`, "the scalar inverse
exists"): there is a bounded `Φ_z : 𝓗 → 𝓗` with range in the domain and `(z - T)Φ_z = I`. -/
theorem sector_inverse_exists (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) :
    ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain ha, ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g := by
  have hnot : ∀ u : ouDomain ha,
      commonOp ha hν1 hν2 (⟨V, hV, K, hK0, hK⟩ : Mult).f (⟨V, hV, K, hK0, hK⟩ : Mult).meas
        (⟨V, hV, K, hK0, hK⟩ : Mult).K0 (⟨V, hV, K, hK0, hK⟩ : Mult).bound u = z • (u : 𝓗) →
        (u : 𝓗) = 0 := by
    intro u hu
    have hu' : 𝐓 u = z • (u : 𝓗) := hu
    exact sector_injective (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hz hzR hz0
      u (by rw [hu', sub_self])
  exact commonOp_resolvent_clm ha hν1 hν2 ⟨V, hV, K, hK0, hK⟩ z hnot

/-- The inverse is two-sided: `Φ_z(z - T)u = u` on the domain. -/
theorem sector_left_inverse (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (u : ouDomain ha) :
    Φ (z • (u : 𝓗) - 𝐓 u) = (u : 𝓗) := by
  set v : ouDomain ha := ⟨Φ (z • (u : 𝓗) - 𝐓 u), hm _⟩ with hv
  have hd : z • ((v - u : ouDomain ha) : 𝓗) - 𝐓 (v - u) = 0 := by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    have h := hΦ (z • (u : 𝓗) - 𝐓 u)
    rw [show z • (v : 𝓗) - z • (u : 𝓗) - (𝐓 v - 𝐓 u) = (z • (v : 𝓗) - 𝐓 v) - (z • (u : 𝓗) - 𝐓 u)
      by abel]
    rw [show z • (v : 𝓗) - 𝐓 v = z • Φ (z • (u : 𝓗) - 𝐓 u) - 𝐓 ⟨_, hm _⟩ from rfl, h, sub_self]
  have h0 := sector_injective (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hz hzR hz0
    (v - u) hd
  rw [Submodule.coe_sub, sub_eq_zero] at h0
  exact h0

/-- **The bounds of the scalar inverse on the sector**: `‖Φ_z‖ ≤ 16/|z|` and
`Q(Φ_zg) + 𝓔(Φ_zg) + |z|‖Φ_zg‖² ≤ 256‖g‖²/|z|` (equation `greenV4:L2-to-energy` on the sector). -/
theorem sector_inverse_bounds (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    ‖Φ‖ ≤ 16 / ‖z‖ ∧ ∀ g, formQ ν (⟨Φ g, hm g⟩ : ouDomain ha) + potE V hV hK0 hK μ (Φ g) +
      ‖z‖ * ‖Φ g‖ ^ 2 ≤ 256 / ‖z‖ * ‖g‖ ^ 2 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have key := fun g => sector_apriori (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa
    hz hzR hz0 ⟨Φ g, hm g⟩
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_, fun g => ?_⟩
  · have h := (key g).1
    rw [show z • ((⟨Φ g, hm g⟩ : ouDomain ha) : 𝓗) - 𝐓 ⟨Φ g, hm g⟩ = g from hΦ g] at h
    exact h
  · have h := (key g).2
    rw [show z • ((⟨Φ g, hm g⟩ : ouDomain ha) : 𝓗) - 𝐓 ⟨Φ g, hm g⟩ = g from hΦ g] at h
    exact h

end Sector

end ThermoBlowup.AgmonScalar
