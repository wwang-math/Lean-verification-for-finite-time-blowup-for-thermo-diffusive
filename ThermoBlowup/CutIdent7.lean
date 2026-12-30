/-
# Task I, part 7: the identification with the cold solution of `ColdRiccati`

`cut_identification_cold`: the hypotheses `g_c(b) ≠ 0` and `10a ≤ |z|` of `cut_identification`
are discharged in the setting of `native_cold_size` (`ColdRiccati`): `a ≥ 4`, `σ ≤ 1/96`,
`196a² ≤ |z|`, a continuous cold potential `E = μ - V` with `0 ≤ E ≤ ε ≤ 1`, the cold solution
normalised by `g_c(0) = 1` and solving the cold equation on `[0, 1]`, and the cut point
`b = x(-Z) ≤ 1`.

`M4` (optional; README rows "native Green bounds are inputs", e.g. `centralspacev4:local`,
`driftsourcev4:fuel`): with the identification, the bounds of Theorem `nativesectorv4:green`
transfer to the scalar kernel on the cut region `x ≥ b`:
* `scalar_far_on_cut` (from `nativesectorv4:far-common`): for `x(η) ≥ 2`,
  `|Φ̂_z(x(η), x(y))| ≤ (νP)⁻¹√(2016C_trZP)e^{-γP/4}e^{-a(x(η)² - 4)/16}`;
* `scalar_L1_on_cut` (from `nativesectorv4:L1`):
  `∫_b^∞(1 + x²)|Φ̂_z(x, x(y))|dx ≤ C_tr(360 + 900/γ + 9·10⁶/γ²)Z²/(νP²)`;
* `scalar_L2_on_cut` (from `nativesectorv4:L2`):
  `∫_b^∞(1 + x²)|Φ̂_z(x, x(y))|²dx ≤ C_tr²(64800 + 302400/γ + 2·10¹⁰/γ²)Z³/(ν²P³)`;
all for `y ∈ [-Z, Z]`.
-/
import ThermoBlowup.CutIdent6
import ThermoBlowup.ColdRiccati

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen SectorGreen.Robin AgmonScalar

variable {a : ℝ}

/-- **`M3` in the setting of `ColdRiccati`**: `𝔑_z(η, y) = νP Φ̂_z(x(η), x(y))` for
`η, y ≥ -Z`, with `θ_c` the log-derivative of the cold solution of `native_cold_size`. -/
theorem cut_identification_cold (N : Native) (D : ScalarData a) (hNa : N.a = a)
    (hNν : N.ν = D.ν) {Z : ℝ} (hc : N.Cut Z) (hb1 : N.xx (-Z) ≤ 1)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (ha4 : 4 ≤ a) (hσ : N.σ ≤ 1 / 96) (hR : 196 * a ^ 2 ≤ ‖N.z‖) {ε : ℝ} (hε1 : ε ≤ 1)
    (hVc : Continuous D.V) (hE0 : ∀ x, 0 ≤ N.μ - D.V x) (hEε : ∀ x, N.μ - D.V x ≤ ε)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 1, (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hg0 : gc 0 = 1)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    N.frak Z η y = ((N.ν * N.P : ℝ) : ℂ) * D.kernel N.z (N.xx η) (N.xx y) := by
  have hb0 : 0 ≤ N.xx (-Z) := le_trans (by norm_num) (cut_xx_ge hc)
  have hRa : 10 * a ≤ ‖N.z‖ := by nlinarith
  have hre : -(N.σ * ‖N.z‖) ≤ N.z.re := N.hre
  have hEc : Continuous fun x => N.μ - D.V x := continuous_const.sub hVc
  have hsize := native_cold_size (E := fun x => N.μ - D.V x) ha4 hσ N.hμ0 N.hμ1 D.hν1 D.hν2
    hε1 hre hR hgc hgc1 (continuous_of_hasDerivAt hgc) (continuous_of_hasDerivAt hgc1) hEc hE0
    hEε hode hneu hg0
  have hgb : gc (N.xx (-Z)) ≠ 0 := (hsize (N.xx (-Z)) ⟨hb0, hb1⟩).1
  exact cut_identification N D hNa hNν hc hq hRa hgc hgc1
    (fun x hx => hode x ⟨hx.1, hx.2.trans hb1⟩) hneu hgb hθ hη hy

/-! ### `M4`: the native Green bounds for the scalar kernel on the cut -/

section Transfer

variable (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν) {Z : ℝ}
  (hc : N.Cut Z) (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
  (hRa : 10 * a ≤ ‖N.z‖) {gc gc1 gc2 : ℝ → ℂ}
  (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
  (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
    ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
  (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
  (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
    ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)

include hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ

/-- `|Φ̂_z(x(η), x(y))| = |𝔑_z(η, y)|/(νP)` on the cut. -/
lemma norm_kernel_eq {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    ‖D.kernel N.z (N.xx η) (N.xx y)‖ = (N.ν * N.P)⁻¹ * ‖N.frak Z η y‖ := by
  have hνP : 0 < N.ν * N.P := mul_pos N.ν_pos N.hP
  rw [cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hη hy, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hνP, ← mul_assoc, inv_mul_cancel₀ hνP.ne',
    one_mul]

/-- **The far bound for `Φ̂_z`** (from `nativesectorv4:far-common`). -/
theorem scalar_far_on_cut (haP : 4 * N.a ≤ N.γ * N.P) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z)
    (hη : N.H ≤ η) :
    ‖D.kernel N.z (N.xx η) (N.xx y)‖ ≤ (N.ν * N.P)⁻¹ * (√(2016 * N.Ctr * Z * N.P) *
      Real.exp (-(N.γ * N.P / 4)) * Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16))) := by
  have hη' : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  rw [norm_kernel_eq N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hη' hy]
  exact mul_le_mul_of_nonneg_left (Native.native_far_common hc haP hy hyZ hη)
    (inv_nonneg.mpr (mul_pos N.ν_pos N.hP).le)

/-- The change of variable for the transferred integrands: for `p > 0`,
`∫_b^∞(1 + x²)|Φ̂_z(x, x(y))|^p dx = (ν^p P^{p+1})⁻¹ ∫_{-Z}^∞(1 + x(η)²)|𝔑_z(η, y)|^p dη`, with
integrability. -/
lemma transfer_integral {y : ℝ} (hy : -Z ≤ y) (p : ℕ) :
    (IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ p) (Ioi (-Z)) →
      IntegrableOn (fun x => (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ^ p) (Ioi (N.xx (-Z)))) ∧
    ∫ x in Ioi (N.xx (-Z)), (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ^ p =
      N.P⁻¹ * ((N.ν * N.P) ^ p)⁻¹ * ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ p := by
  have hνP : 0 < N.ν * N.P := mul_pos N.ν_pos N.hP
  have hP := N.hP
  set F : ℝ → ℝ := fun x => (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ^ p with hF
  have hpt : ∀ η, -Z ≤ η → F (xOf N.P N.c₀ η) =
      ((N.ν * N.P) ^ p)⁻¹ * ((1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ p) := by
    intro η hη
    show (1 + N.xx η ^ 2) * ‖D.kernel N.z (N.xx η) (N.xx y)‖ ^ p = _
    rw [norm_kernel_eq N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hη hy, mul_pow, inv_pow]
    ring
  refine ⟨fun hI => ?_, ?_⟩
  · have hIη : IntegrableOn (fun η => F (xOf N.P N.c₀ η)) (Ioi (-Z)) :=
      IntegrableOn.congr_fun (hI.const_mul ((N.ν * N.P) ^ p)⁻¹)
        (fun η hη => (hpt η (le_of_lt hη)).symm) measurableSet_Ioi
    exact (integrableOn_xOf_Ioi_iff F N.hP N.c₀ (-Z)).mp hIη
  · have h1 : ∫ η in Ioi (-Z), F (xOf N.P N.c₀ η) = ((N.ν * N.P) ^ p)⁻¹ *
        ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ p := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun η hη => hpt η (le_of_lt hη))
    have h3 : ∫ x in Ioi (xOf N.P N.c₀ (-Z)), F x = N.P⁻¹ * ∫ η in Ioi (-Z), F (xOf N.P N.c₀ η) := by
      rw [integral_xOf_Ioi F N.hP N.c₀ (-Z), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP.ne',
        one_mul]
    show ∫ x in Ioi (xOf N.P N.c₀ (-Z)), F x = _
    rw [h3, h1, mul_assoc]

/-- **The `L¹` bound for `Φ̂_z` on the cut** (from `nativesectorv4:L1`). -/
theorem scalar_L1_on_cut (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P) {y : ℝ}
    (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun x => (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖) (Ioi (N.xx (-Z))) ∧
      ∫ x in Ioi (N.xx (-Z)), (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ≤
        N.Ctr * (360 + 900 / N.γ + 9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 / (N.ν * N.P ^ 2) := by
  obtain ⟨hI, hB⟩ := Native.native_L1 hc haP haZ hy hyZ
  obtain ⟨hT1, hT2⟩ := transfer_integral N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hy 1
  simp only [pow_one] at hT1 hT2
  refine ⟨hT1 hI, ?_⟩
  have hνP : 0 < N.ν * N.P := mul_pos N.ν_pos N.hP
  have hP := N.hP
  rw [hT2]
  have e : N.P⁻¹ * (N.ν * N.P)⁻¹ = (N.ν * N.P ^ 2)⁻¹ := by
    rw [← mul_inv]; ring_nf
  rw [e, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (mul_pos N.ν_pos (pow_pos N.hP 2)).le)

/-- **The `L²` bound for `Φ̂_z` on the cut** (from `nativesectorv4:L2`). -/
theorem scalar_L2_on_cut (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P) {y : ℝ}
    (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun x => (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ^ 2) (Ioi (N.xx (-Z))) ∧
      ∫ x in Ioi (N.xx (-Z)), (1 + x ^ 2) * ‖D.kernel N.z x (N.xx y)‖ ^ 2 ≤
        N.Ctr ^ 2 * (64800 + 302400 / N.γ + 2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 /
          (N.ν ^ 2 * N.P ^ 3) := by
  obtain ⟨hI, hB⟩ := Native.native_L2 hc haP haZ hy hyZ
  obtain ⟨hT1, hT2⟩ := transfer_integral N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hy 2
  refine ⟨hT1 hI, ?_⟩
  have hνP : 0 < N.ν * N.P := mul_pos N.ν_pos N.hP
  have hP := N.hP
  rw [hT2]
  have e : N.P⁻¹ * ((N.ν * N.P) ^ 2)⁻¹ = (N.ν ^ 2 * N.P ^ 3)⁻¹ := by
    rw [← mul_inv]; ring_nf
  rw [e, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hB
    (inv_nonneg.mpr (mul_pos (pow_pos N.ν_pos 2) (pow_pos N.hP 3)).le)

end Transfer

end ThermoBlowup.CutIdent
