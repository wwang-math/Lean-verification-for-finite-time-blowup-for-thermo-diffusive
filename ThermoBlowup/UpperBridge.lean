import ThermoBlowup.PreInter

/-!
# The upper bridge and the frozen source kernels: `upperbridgev4:comparison`,
`upperbridgev4:inverse`, `upperbridgev4:rows`, `filteredkernelv4:theorem`

* Lemma `upperbridgev4:comparison`: `normalized_scalar_scales` (`P²(C/R) = C/κ²`,
  `P(C/√R) = C/κ` with `κ = √R/P`).
* Lemma `upperbridgev4:inverse`: `cone_im_lower` (`|z| ≤ (1 + ε)|Im z|` on the cone
  `|Re z| ≤ ε|Im z|`), with `c_infty_pos`, `nearby_invertible`, `fast_ordinary_chain`.
* Theorem `upperbridgev4:rows`: `cone_disc_inclusion` (a disc of radius `δ|Im z|`,
  `δ ≤ ε/(2(1 + ε))`, about a point of the narrower cone lies in the wider cone).
* Theorem `filteredkernelv4:theorem`: `kernel_moment_identity`
  (`∫_0^∞t^{n+1}e^{ct}(Ae^{-bt}/t)dt = An!/(b - c)^{n+1}`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `upperbridgev4:comparison` -/

/-- **Lemma `upperbridgev4:comparison`, the normalized scalar scales.** With `κ = √R/P`
(`R, P > 0`): `P²(C/R) = C/κ²` and `P(C/√R) = C/κ`. -/
theorem normalized_scalar_scales {C R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    P ^ 2 * (C / R) = C / (√R / P) ^ 2 ∧ P * (C / √R) = C / (√R / P) := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  constructor
  · rw [div_pow, Real.sq_sqrt hR.le]
    field_simp
  · field_simp

/-! ### Lemma `upperbridgev4:inverse` -/

/-- **Lemma `upperbridgev4:inverse`, the cone.** If `|Re z| ≤ ε|Im z|` (`ε ≥ 0`), then
`|z| ≤ (1 + ε)|Im z|`. -/
theorem cone_im_lower {z : ℂ} {ε : ℝ} (h : |z.re| ≤ ε * |z.im|) : ‖z‖ ≤ (1 + ε) * |z.im| := by
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  linarith

/-! ### Theorem `upperbridgev4:rows` -/

/-- **Theorem `upperbridgev4:rows`, the Cauchy discs.** If `|Re z| ≤ (ε/2)|Im z|`,
`|w - z| ≤ δ|Im z|` with `δ ≤ ε/(2(1 + ε))` and `ε ≥ 0`, then
`|Re w| ≤ ε|Im w|`. -/
theorem cone_disc_inclusion {z w : ℂ} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : δ * (2 * (1 + ε)) ≤ ε) (hz : |z.re| ≤ ε / 2 * |z.im|) (hw : ‖w - z‖ ≤ δ * |z.im|) :
    |w.re| ≤ ε * |w.im| := by
  have hre : |w.re - z.re| ≤ δ * |z.im| := by
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    linarith
  have him : |w.im - z.im| ≤ δ * |z.im| := by
    have := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im] at this
    linarith
  have h1 : |w.re| ≤ (ε / 2 + δ) * |z.im| := by
    have := abs_sub_abs_le_abs_sub w.re z.re
    nlinarith
  have h2 : (1 - δ) * |z.im| ≤ |w.im| := by
    have := abs_sub_abs_le_abs_sub z.im w.im
    rw [abs_sub_comm] at him
    nlinarith
  have h3 : (ε / 2 + δ) * |z.im| ≤ ε * ((1 - δ) * |z.im|) := by
    have hk : ε / 2 + δ ≤ ε * (1 - δ) := by nlinarith
    have := mul_le_mul_of_nonneg_right hk (abs_nonneg z.im)
    linarith
  have h4 : ε * ((1 - δ) * |z.im|) ≤ ε * |w.im| := mul_le_mul_of_nonneg_left h2 hε
  linarith

/-! ### Theorem `filteredkernelv4:theorem` -/

/-- **Theorem `filteredkernelv4:theorem`, the moments.** If the kernel is bounded by
`Ae^{-b|t|}/|t|` (equation `filteredkernelv4:prepared-point`), its `(n + 1)`st moment with weight
`e^{c|t|}` on `t > 0` is `∫_0^∞t^{n+1}e^{ct}(Ae^{-bt}/t)dt = An!/(b - c)^{n+1}` for `b > c`. -/
theorem kernel_moment_identity {A b c : ℝ} (hbc : c < b) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (n + 1) * Real.exp (c * t) * (A * Real.exp (-(b * t)) / t) =
      A * (n.factorial / (b - c) ^ (n + 1)) := by
  have hcongr : EqOn (fun t : ℝ => t ^ (n + 1) * Real.exp (c * t) * (A * Real.exp (-(b * t)) / t))
      (fun t => A * (t ^ n * Real.exp (-((b - c) * t)))) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    simp only
    have e : Real.exp (c * t) * Real.exp (-(b * t)) = Real.exp (-((b - c) * t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [← e]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    gamma_moment (by linarith : 0 < b - c) n]

end ThermoBlowup
