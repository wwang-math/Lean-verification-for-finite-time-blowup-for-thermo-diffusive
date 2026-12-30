/-
# Task N (self-assigned), part 3: the local frame rows in the sector

For the scalar column `Y = Φ_zg` of a burning source `|g| ≤ s|h|` (`s² ≤ ΛE`, `E = μ − V`):

* `burning_energy_mass` (with `burning_energy`, `burning_norm`): `∫E|Y|²m ≤ 256Λ‖h‖²` and
  `|z|‖Y‖² ≤ 256Λ‖h‖²`, from the rotated sector coercivity. With `s = √E`, `Λ = 1` this is
  `burninterv4:energy-E`: `‖√EΦ_z√E‖ ≤ 16`, `‖Φ_z√E‖ ≤ 16R^{−1/2}` (both sides in the same norm,
  so the normalization of `X` does not enter);
* `hot_mass`: on a hot interval with `E ≥ c²P²/(1 + y)²`, `∫_{y>B} m|Y|²/(1 + y)² ≤
  256Λ‖h‖²/(c²P²)` (the paper's `‖Y/(1 + y)‖_{X(y ≥ x_h)} ≤ N(a)/P`);
* `frame_mid`, `frame_hot`: the compact and the hot part of the frame integral, from the frame
  kernel bounds `frameKernel_compact`, `frameKernel_weighted`;
* `local_frame`: **the local frame rows** (`burninterv4:local-E`, `burninterv4:local-r`, frame
  parts): for every `η ∈ [−Z, Z]`, with `x = x(η)`, `B = x(Z)` and
  `L = (√(72e²ΛC_trZ/(νP)) + 128R^{−1/2}√(Λε_E))‖h‖`,
  `|B_zY(x)| ≤ ν'e^{ax²/4}L + 2¹⁶(1 + x)²e^{aB²/4}(e^{768}L + (1 + e^{768})128R^{−1/2}√(Λε_E)‖h‖)
     + √(3·2¹⁶·6!(1 + x)⁶√R/m(x))·16√Λ‖h‖/(cP)`.
  Here `‖h‖` is the norm of `L²(e^{−ay²/2}dy)`, equal to `κ^{−1/2}‖h‖_X ≍ a^{−1/4}e^{−a/4}√P‖h‖_X`
  for the paper's `X` (`m = κe^{−ay²/2}`, `Pm(1) ≍ √a`). With `2aZ ≤ P`, `|c₀| ≤ Z` (so
  `e^{a(B²−1)/4} ≤ e`), `R ≤ C_*P²` and a small cold input (`Λε_E ≤ R/P`, as after the paper's
  discarding of the cold side, where `ε_E ≤ P^{−A}`), every term is at most `N(a)‖h‖_X`, the factor
  `√Z` being the logarithmic factor the paper counts in `N(a)`. This is the paper's
  `sup_{I_M ∪ {x_c}}|B_zΦ_z√Eh| ≤ N(a)‖h‖_X`.
-/
import ThermoBlowup.GreenIdent8
import ThermoBlowup.AgmonFrameK6

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval Nat

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar CutDecomp

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The burning energy -/

/-- **The burning pairing**: `|⟨u, g⟩| ≤ √(Λ∫(μ − V)|u|²m)·‖h‖` for `|g| ≤ s|h|`,
`s² ≤ Λ(μ − V)`. -/
lemma burning_inner (D : ScalarData a) {s : ℝ → ℝ}
    (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y)) {u g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖) :
    ‖inner ℂ u g‖ ≤ √(Λ * potE D.V D.hV D.hK0 D.hK D.μ u) * ‖h‖ := by
  set Pe := potE D.V D.hV D.hK0 D.hK D.μ u with hPe
  have hac : ouMeasure a ≪ volume.restrict (Ioi 0) := by
    unfold ouMeasure; exact withDensity_absolutelyContinuous _ _
  have hgs' : ∀ᵐ y ∂(ouMeasure a), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖ :=
    hac.ae_le hgs
  have hum : AEStronglyMeasurable (fun y => ‖(u : 𝓗) y‖) (ouMeasure a) :=
    (Lp.aestronglyMeasurable _).norm
  have hhm : AEStronglyMeasurable (fun y => ‖(h : 𝓗) y‖) (ouMeasure a) :=
    (Lp.aestronglyMeasurable _).norm
  have hu2 : Integrable (fun y => ‖(u : 𝓗) y‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hh2 : Integrable (fun y => ‖(h : 𝓗) y‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hbound : ∀ y, s y ^ 2 ≤ Λ * (D.μ + D.K) := fun y => by
    have := hsE y; have := (abs_le.mp (D.hK y)).1; nlinarith
  have hsu2 : Integrable (fun y => (s y * ‖(u : 𝓗) y‖) ^ 2) (ouMeasure a) := by
    refine Integrable.mono' (hu2.const_mul (Λ * (D.μ + D.K)))
      ((hsm.aestronglyMeasurable.mul hum).pow 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    exact mul_le_mul_of_nonneg_right (hbound y) (sq_nonneg _)
  have hcs := AgmonScalar.integral_mul_le_sqrt (μ := ouMeasure a)
    (fun y => mul_nonneg (hs0 y) (norm_nonneg ((u : 𝓗) y))) (fun y => norm_nonneg ((h : 𝓗) y))
    (hsm.aestronglyMeasurable.mul hum) hhm hsu2 hh2
  have hsuP : ∫ y, (s y * ‖(u : 𝓗) y‖) ^ 2 ∂(ouMeasure a) ≤ Λ * Pe := by
    rw [hPe, potE_eq_integral, ← integral_const_mul]
    refine integral_mono hsu2 ((Integrable.const_mul ?_ Λ)) (fun y => ?_)
    · -- `(μ − V)|u|²` is integrable
      refine Integrable.mono' (hu2.const_mul (D.μ + D.K))
        ((((measurable_const.sub D.hV).aestronglyMeasurable).mul (hum.pow 2)))
        (ae_of_all _ fun y => ?_)
      have h1 := (abs_le.mp (D.hK y)).1
      have h2 := D.hVμ y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · show (s y * ‖(u : 𝓗) y‖) ^ 2 ≤ Λ * ((D.μ - D.V y) * ‖(u : 𝓗) y‖ ^ 2)
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsE y) (sq_nonneg _)
  have hinner : ‖inner ℂ (u : 𝓗) g‖ ≤ ∫ y, s y * ‖(u : 𝓗) y‖ * ‖(h : 𝓗) y‖ ∂(ouMeasure a) := by
    rw [MeasureTheory.L2.inner_def]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
    · exact (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u : 𝓗) g).norm
    · exact ((memLp_two_iff_integrable_sq (hsm.aestronglyMeasurable.mul hum)).mpr hsu2
        ).integrable_mul ((memLp_two_iff_integrable_sq hhm).mpr hh2)
    · filter_upwards [hgs'] with y hy
      calc ‖inner ℂ ((u : 𝓗) y) ((g : 𝓗) y)‖ ≤ ‖(u : 𝓗) y‖ * ‖(g : 𝓗) y‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖(u : 𝓗) y‖ * (s y * ‖(h : 𝓗) y‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = s y * ‖(u : 𝓗) y‖ * ‖(h : 𝓗) y‖ := by ring
  have hh : √(∫ y, ‖(h : 𝓗) y‖ ^ 2 ∂(ouMeasure a)) = ‖h‖ := by
    rw [← norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg _)]
  refine hinner.trans (hcs.trans ?_)
  rw [hh]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsuP) (norm_nonneg _)

/-- **The burning energy and mass** (`burninterv4:energy-E` in the conjugated scalar form): for
`|g| ≤ s|h|`, `s² ≤ Λ(μ − V)`, the column `u = Φ_zg` has `∫(μ − V)|u|²m ≤ 256Λ‖h‖²` and
`|z|‖u‖² ≤ 256Λ‖h‖²`. With `s = √E`, `Λ = 1` these are `‖√EΦ_z√E‖ ≤ 16` and
`‖Φ_z√E‖ ≤ 16R^{−1/2}`. -/
theorem burning_energy_mass (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {s : ℝ → ℝ}
    (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖) :
    potE D.V D.hV D.hK0 D.hK D.μ (D.inv z g) ≤ 256 * Λ * ‖h‖ ^ 2 ∧
      ‖z‖ * ‖D.inv z g‖ ^ 2 ≤ 256 * Λ * ‖h‖ ^ 2 := by
  have ha := D.ha
  set u : ouDomain D.ha := ⟨D.inv z g, ScalarData.inv_mem hgood g⟩ with hud
  have hco := sector_energy_coercive (hν1 := D.hν1) (hν2 := D.hν2) (hV := D.hV) (hK0 := D.hK0)
    (hK := D.hK) D.hVμ D.hμa hgood.1 hgood.2 u
  have hzu : z • (u : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u = g :=
    ScalarData.inv_eq hgood g
  rw [hzu] at hco
  have hQ := formQ_nonneg D.hν1 D.hν2 u
  set Pe := potE D.V D.hV D.hK0 D.hK D.μ (u : 𝓗) with hPe
  have hP0 : 0 ≤ Pe := potE_nonneg D.hVμ _
  have hM0 : 0 ≤ ‖z‖ * ‖(u : 𝓗)‖ ^ 2 := by positivity
  have hIP := burning_inner D hsm hs0 hΛ hsE (u := (u : 𝓗)) hgs
  -- `Pe ≤ 16√(ΛPe)‖h‖` gives `Pe ≤ 256Λ‖h‖²`
  set w := √(Λ * Pe) with hw
  have hw2 : w ^ 2 = Λ * Pe := Real.sq_sqrt (mul_nonneg hΛ hP0)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h1 : Pe ≤ 16 * w * ‖h‖ := by nlinarith
  have h2 : w ≤ 16 * Λ * ‖h‖ := by
    rcases eq_or_lt_of_le hw0 with h0 | h0
    · rw [← h0]; positivity
    · have : w ^ 2 ≤ 16 * Λ * ‖h‖ * w := by
        rw [hw2]; nlinarith [norm_nonneg h]
      nlinarith
  have hE : Pe ≤ 256 * Λ * ‖h‖ ^ 2 := by nlinarith [norm_nonneg h]
  refine ⟨hE, ?_⟩
  have h3 : ‖z‖ * ‖(u : 𝓗)‖ ^ 2 ≤ 16 * w * ‖h‖ := by nlinarith
  have h4 : 16 * w * ‖h‖ ≤ 256 * Λ * ‖h‖ ^ 2 := by nlinarith [norm_nonneg h]
  exact h3.trans h4

/-- **The burning energy**: `∫(μ − V)|Φ_zg|²m ≤ 256Λ‖h‖²` for `|g| ≤ s|h|`, `s² ≤ Λ(μ − V)`. -/
theorem burning_energy (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {s : ℝ → ℝ}
    (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖) :
    potE D.V D.hV D.hK0 D.hK D.μ (D.inv z g) ≤ 256 * Λ * ‖h‖ ^ 2 :=
  (burning_energy_mass D hgood hsm hs0 hΛ hsE hgs).1

/-- **The burning mass**: `‖Φ_zg‖ ≤ 16√Λ‖h‖/√|z|`. -/
theorem burning_norm (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {s : ℝ → ℝ}
    (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖) :
    ‖D.inv z g‖ ≤ 16 * √Λ * ‖h‖ / √‖z‖ := by
  have hR := hgood.pos
  have h1 := (burning_energy_mass D hgood hsm hs0 hΛ hsE hgs).2
  have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hR
  rw [le_div_iff₀ hsR]
  have e1 : (‖D.inv z g‖ * √‖z‖) ^ 2 = ‖z‖ * ‖D.inv z g‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR.le]; ring
  have e2 : (16 * √Λ * ‖h‖) ^ 2 = 256 * Λ * ‖h‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hΛ]; ring
  have h2 : (‖D.inv z g‖ * √‖z‖) ^ 2 ≤ (16 * √Λ * ‖h‖) ^ 2 := by rw [e1, e2]; exact h1
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

/-! ### The hot weighted mass -/

/-- **The hot mass**: `∫_{y>B} m|Y|²/(1 + y)² ≤ 256Λ‖h‖²/(c²P²)` when `E ≥ c²P²/(1 + y)²`
on `(B, ∞)`. -/
theorem hot_mass (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {s : ℝ → ℝ}
    (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {B c P : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hP : 0 < P)
    (hhot : ∀ y, B < y → c ^ 2 * P ^ 2 / (1 + y) ^ 2 ≤ D.μ - D.V y) :
    IntegrableOn (fun y => ouW a y * ‖ouRep D.ha (D.inv z g) y‖ ^ 2 / (1 + y) ^ 2) (Ioi B) ∧
      ∫ y in Ioi B, ouW a y * ‖ouRep D.ha (D.inv z g) y‖ ^ 2 / (1 + y) ^ 2 ≤
        256 * Λ * ‖h‖ ^ 2 / (c ^ 2 * P ^ 2) := by
  have ha := D.ha
  have hE := burning_energy D hgood hsm hs0 hΛ hsE hgs
  set Y : ouDomain D.ha := ⟨D.inv z g, ScalarData.inv_mem hgood g⟩ with hYd
  set Yr := ouRep D.ha (Y : 𝓗) with hYr
  have hYf := mem_formDomain_of_ouDomain D.ha Y
  have hYL : IntegrableOn (fun y => ouW a y * ‖Yr y‖ ^ 2) (Ioi 0) :=
    integrableOn_sq_of_memLp D.ha (nice_ouRep D.ha Y).memL
  have hYc : ContinuousOn Yr (Ici 0) := (ouRep_spec D.ha hYf).1
  have hmY : AEStronglyMeasurable Yr (volume.restrict (Ioi 0)) :=
    (hYc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  -- `potE = ∫_0^∞ m(μ − V)|Y|²`
  set F : ℝ → ℝ := fun y => ouW a y * ((D.μ - D.V y) * ‖Yr y‖ ^ 2) with hFd
  have hFI : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' (hYL.const_mul (D.μ + D.K)) ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y _ => ?_))
    · exact ((continuous_ouW a).aestronglyMeasurable).mul
        (((measurable_const.sub D.hV).aestronglyMeasurable).mul (hmY.norm.pow 2))
    · have h1 := (abs_le.mp (D.hK y)).1
      have h2 := D.hVμ y
      have hw := ouW_pos a y
      simp only [hFd]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (mul_nonneg (by linarith)
        (sq_nonneg _)))]
      have : (D.μ - D.V y) * ‖Yr y‖ ^ 2 ≤ (D.μ + D.K) * ‖Yr y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
  have hpot : ∫ y in Ioi 0, F y = potE D.V D.hV D.hK0 D.hK D.μ (D.inv z g) := by
    rw [potE_eq_integral, integral_ouMeasure_real]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hae : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (D.inv z g : ℝ → ℂ) y = Yr y :=
      (ouMeasure_ac a).ae_le (ouRep_spec D.ha hYf).2.1
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    filter_upwards [hae] with y hy hy0
    simp only [hFd, hy hy0]
  -- the pointwise comparison on `(B, ∞)`
  have hcP : 0 < c ^ 2 * P ^ 2 := by positivity
  have hpt : ∀ y ∈ Ioi B, ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2 ≤ F y / (c ^ 2 * P ^ 2) := by
    intro y hy
    have h1 := hhot y hy
    have hy1 : 0 < (1 + y) ^ 2 := by have : 0 ≤ y := hB.trans (le_of_lt hy); positivity
    have hw := ouW_pos a y
    simp only [hFd]
    rw [div_le_div_iff₀ hy1 hcP]
    have h2 : c ^ 2 * P ^ 2 ≤ (D.μ - D.V y) * (1 + y) ^ 2 := by
      rwa [div_le_iff₀ hy1] at h1
    have h3 : 0 ≤ ouW a y * ‖Yr y‖ ^ 2 := by positivity
    nlinarith
  have hmeas : AEStronglyMeasurable (fun y => ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2)
      (volume.restrict (Ioi B)) :=
    (((((continuous_ouW a).aestronglyMeasurable).mul (hmY.norm.pow 2)).aemeasurable.div
      (by fun_prop : Continuous fun y : ℝ => (1 + y) ^ 2).aemeasurable).aestronglyMeasurable
      ).mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hB) le_rfl)
  have hFIB : IntegrableOn F (Ioi B) := hFI.mono_set (Ioi_subset_Ioi hB)
  have hint : IntegrableOn (fun y => ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2) (Ioi B) := by
    refine Integrable.mono' (hFIB.div_const (c ^ 2 * P ^ 2)) hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := ouW_pos a y; positivity)]
    exact hpt y hy
  refine ⟨hint, ?_⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    have := D.hVμ y; have := ouW_pos a y; simp only [hFd]
    exact mul_nonneg this.le (mul_nonneg (by linarith) (sq_nonneg _))
  calc ∫ y in Ioi B, ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2
      ≤ ∫ y in Ioi B, F y / (c ^ 2 * P ^ 2) :=
        setIntegral_mono_on hint (hFIB.div_const _) measurableSet_Ioi hpt
    _ = (∫ y in Ioi B, F y) / (c ^ 2 * P ^ 2) := integral_div _ _
    _ ≤ (∫ y in Ioi 0, F y) / (c ^ 2 * P ^ 2) := by
        apply div_le_div_of_nonneg_right _ hcP.le
        exact setIntegral_mono_set hFI (ae_of_all _ fun y => hF0 y)
          (Eventually.of_forall (Ioi_subset_Ioi hB))
    _ ≤ 256 * Λ * ‖h‖ ^ 2 / (c ^ 2 * P ^ 2) := by
        rw [hpot]; exact div_le_div_of_nonneg_right hE hcP.le

/-! ### The two parts of the frame integral -/

section Frame

variable (ha : 0 < a) {ν' μ' : ℝ} (hν1 : 1 / 2 ≤ ν') (hν2 : ν' ≤ 1) (hμ0 : 0 ≤ μ')
  (hμ1 : μ' ≤ 1) {z : ℂ} (h : (thermalData ha).Good z) (hR : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖)
  {x : ℝ} (hx : 0 ≤ x)

include hν1 hν2 hμ0 hμ1 h hR haR hx

/-- **The compact part**: `|∫_0^B 𝓕_z(x, y)Y(y)dy| ≤ 2¹⁶(1 + x)²·sup_{(0,B]}|Y|`. -/
lemma frame_mid {B : ℝ} (hxB : x ≤ B) (haB : 2 * (a * B) ≤ √‖z‖ / 65) {Yr : ℝ → ℂ}
    (hI : IntegrableOn (fun y => frameKernel ha ν' μ' z x y * Yr y) (Ioc 0 B)) {S : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ y ∈ Ioc 0 B, ‖Yr y‖ ≤ S) :
    ‖∫ y in Ioc 0 B, frameKernel ha ν' μ' z x y * Yr y‖ ≤ 2 ^ 16 * (1 + x) ^ 2 * S := by
  obtain ⟨iC, bC⟩ := frameKernel_compact ha hν1 hν2 hμ0 hμ1 h hR haR hx hxB haB
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ y ∈ Ioc 0 B, ‖frameKernel ha ν' μ' z x y * Yr y‖ ≤
      ‖frameKernel ha ν' μ' z x y‖ * S := by
    intro y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hS y hy) (norm_nonneg _)
  calc ∫ y in Ioc 0 B, ‖frameKernel ha ν' μ' z x y * Yr y‖
      ≤ ∫ y in Ioc 0 B, ‖frameKernel ha ν' μ' z x y‖ * S :=
        setIntegral_mono_on hI.norm (iC.mul_const _) measurableSet_Ioc hle
    _ = (∫ y in Ioc 0 B, ‖frameKernel ha ν' μ' z x y‖) * S := integral_mul_const _ _
    _ ≤ 2 ^ 16 * (1 + x) ^ 2 * S := mul_le_mul_of_nonneg_right bC hS0

/-- **The hot part**: `|∫_B^∞ 𝓕_z(x, y)Y(y)dy| ≤ √(3·2¹⁶·6!(1 + x)⁶√R/m(x))·
(∫_B^∞ m|Y|²/(1 + y)²)^{1/2}`. -/
lemma frame_hot {B : ℝ} (hB : 0 ≤ B) {Yr : ℝ → ℂ} (hYm : AEStronglyMeasurable Yr
      (volume.restrict (Ioi B)))
    (hYL : IntegrableOn (fun y => ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2) (Ioi B)) :
    IntegrableOn (fun y => frameKernel ha ν' μ' z x y * Yr y) (Ioi B) ∧
      ‖∫ y in Ioi B, frameKernel ha ν' μ' z x y * Yr y‖ ≤
        √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x) *
          √(∫ y in Ioi B, ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2) := by
  obtain ⟨iW, bW⟩ := frameKernel_weighted ha hν1 hν2 hμ0 hμ1 h hR haR hx 2
  have hsub : Ioi B ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_le_of_lt hB hy
  have hsq : ∀ y, √(ouW a y) ^ 2 = ouW a y := fun y => Real.sq_sqrt (ouW_pos a y).le
  have hsqpos : ∀ y, 0 < √(ouW a y) := fun y => Real.sqrt_pos.mpr (ouW_pos a y)
  set u : ℝ → ℝ := fun y => (1 + y) * ‖frameKernel ha ν' μ' z x y‖ * (√(ouW a y))⁻¹ with hu
  set v : ℝ → ℝ := fun y => √(ouW a y) * ‖Yr y‖ / (1 + y) with hv
  have huv : ∀ y ∈ Ioi B, ‖frameKernel ha ν' μ' z x y * Yr y‖ = u y * v y := by
    intro y hy
    have hy1 : 0 < 1 + y := by have := hB.trans (le_of_lt hy); linarith
    have hs := (hsqpos y).ne'
    simp only [hu, hv]
    rw [norm_mul]
    field_simp
  have hu2 : ∀ y, u y ^ 2 = (1 + y) ^ 2 * ‖frameKernel ha ν' μ' z x y‖ ^ 2 / ouW a y := by
    intro y; simp only [hu]; rw [mul_pow, mul_pow, inv_pow, hsq, div_eq_mul_inv]
  have hv2 : ∀ y, v y ^ 2 = ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2 := by
    intro y; simp only [hv]; rw [div_pow, mul_pow, hsq]
  have hmF : AEStronglyMeasurable (fun y => frameKernel ha ν' μ' z x y)
      (volume.restrict (Ioi B)) := by
    have := (aesm_frameQ (ν := ν') (μ := μ') ha (thermal_row_form ha h hx)).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    have e : (fun y => frameKernel ha ν' μ' z x y) = fun y =>
        (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) * frameQ ha ν' μ' z x y := by
      funext y; exact frameKernel_eq ha ν' μ' z x y
    rw [e]
    exact (Continuous.aestronglyMeasurable (continuous_const.mul
      (continuous_ofReal.comp (continuous_ouW a)))).mul this
  have hum : AEStronglyMeasurable u (volume.restrict (Ioi B)) :=
    ((by fun_prop : Continuous fun y : ℝ => 1 + y).aestronglyMeasurable.mul hmF.norm).mul
      (Continuous.aestronglyMeasurable ((Real.continuous_sqrt.comp
        (continuous_ouW a)).inv₀ fun y => (hsqpos y).ne'))
  have hvm : AEStronglyMeasurable v (volume.restrict (Ioi B)) :=
    (((Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp (continuous_ouW a))).mul
      hYm.norm).aemeasurable.div
        (by fun_prop : Continuous fun y : ℝ => 1 + y).aemeasurable).aestronglyMeasurable
  have iu2 : Integrable (fun y => u y ^ 2) (volume.restrict (Ioi B)) := by
    simp only [hu2]
    have : IntegrableOn (fun y => (1 + y) ^ 2 * ‖frameKernel ha ν' μ' z x y‖ ^ 2 / ouW a y)
        (Ioi 0) := iW
    exact this.mono_set hsub
  have iv2 : Integrable (fun y => v y ^ 2) (volume.restrict (Ioi B)) := by
    simp only [hv2]; exact hYL
  have hu0 : ∀ y ∈ Ioi B, 0 ≤ u y := fun y hy => by
    have hy1 : 0 < 1 + y := by have := hB.trans (le_of_lt hy); linarith
    simp only [hu]; have := (hsqpos y).le; positivity
  have hv0 : ∀ y ∈ Ioi B, 0 ≤ v y := fun y hy => by
    have hy1 : 0 < 1 + y := by have := hB.trans (le_of_lt hy); linarith
    simp only [hv]; have := (hsqpos y).le; positivity
  -- clip `u`, `v` to be nonnegative everywhere (they are on `(B, ∞)`)
  set u' : ℝ → ℝ := fun y => |u y| with hu'
  set v' : ℝ → ℝ := fun y => |v y| with hv'
  have iu2' : Integrable (fun y => u' y ^ 2) (volume.restrict (Ioi B)) := by
    simp only [hu', sq_abs]; exact iu2
  have iv2' : Integrable (fun y => v' y ^ 2) (volume.restrict (Ioi B)) := by
    simp only [hv', sq_abs]; exact iv2
  have hcs := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioi B))
    (fun y => abs_nonneg (u y)) (fun y => abs_nonneg (v y)) hum.norm hvm.norm iu2' iv2'
  have hmaj : IntegrableOn (fun y => u' y * v' y) (Ioi B) :=
    ((memLp_two_iff_integrable_sq hum.norm).mpr iu2').integrable_mul
      ((memLp_two_iff_integrable_sq hvm.norm).mpr iv2')
  have hint : IntegrableOn (fun y => frameKernel ha ν' μ' z x y * Yr y) (Ioi B) := by
    refine Integrable.mono' hmaj (hmF.mul hYm) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun y hy => ?_))
    rw [huv y hy, hu', hv']
    simp only
    rw [abs_of_nonneg (hu0 y hy), abs_of_nonneg (hv0 y hy)]
  refine ⟨hint, ?_⟩
  have e1 : ∫ y in Ioi B, u' y ^ 2 = ∫ y in Ioi B, u y ^ 2 := by simp only [hu', sq_abs]
  have e2 : ∫ y in Ioi B, v' y ^ 2 = ∫ y in Ioi B, ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2 := by
    simp only [hv', sq_abs, hv2]
  have hu2b : ∫ y in Ioi B, u y ^ 2 ≤
      3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x := by
    simp only [hu2]
    refine le_trans ?_ bW
    exact setIntegral_mono_set iW (ae_of_all _ fun y => by have := ouW_pos a y; positivity)
      (Eventually.of_forall hsub)
  calc ‖∫ y in Ioi B, frameKernel ha ν' μ' z x y * Yr y‖
      ≤ ∫ y in Ioi B, u' y * v' y := by
        refine norm_integral_le_of_norm_le hmaj ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun y hy => ?_))
        rw [huv y hy, hu', hv']
        simp only
        rw [abs_of_nonneg (hu0 y hy), abs_of_nonneg (hv0 y hy)]
    _ ≤ √(∫ y in Ioi B, u' y ^ 2) * √(∫ y in Ioi B, v' y ^ 2) := hcs
    _ ≤ √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x) *
          √(∫ y in Ioi B, ouW a y * ‖Yr y‖ ^ 2 / (1 + y) ^ 2) := by
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu2b) (Real.sqrt_nonneg _)

end Frame

/-! ### The local frame rows -/

/-- **The local frame rows in the sector** (`burninterv4:local-E`, `burninterv4:local-r`, frame
parts): for every `η ∈ [−Z, Z]`, `x = x(η)`, `B = x(Z)`,
`|B_zY(x)| ≤ ν'e^{ax²/4}L + 2¹⁶(1 + x)²e^{aB²/4}(e^{768}L + (1 + e^{768})C_c)
  + √(3·2¹⁶·6!(1 + x)⁶√R/m(x))·√(256Λ‖h‖²/(c²P²))`,
`L = √(72e²ΛC_trZ/(νP))‖h‖ + C_c`, `C_c = 128R^{−1/2}√(Λε_Ex_c)‖h‖`, `Y = Φ_zg`. -/
theorem local_frame (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν) {Z : ℝ}
    (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) (hc₀Z : |N.c₀| ≤ Z)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (hRa : 10 * a ≤ ‖N.z‖) (hμμ : D.μ = N.μ) {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hg0 : gc 0 = 1) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    (hσ96 : N.σ ≤ 1 / 96) (ha4 : 4 ≤ a) (hR196 : 196 * a ^ 2 ≤ ‖N.z‖)
    {εE : ℝ} (hεE : εE ≤ 1) (hVc : ContinuousOn (fun x => N.μ - D.V x) (Icc 0 (N.xx (-Z))))
    (hV0 : ∀ x ∈ Icc 0 (N.xx (-Z)), 0 ≤ N.μ - D.V x)
    (hVε : ∀ x ∈ Icc 0 (N.xx (-Z)), N.μ - D.V x ≤ εE)
    {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (N.μ - D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {ν' μ' : ℝ} (hν1' : 1 / 2 ≤ ν') (hν2' : ν' ≤ 1) (hμ0' : 0 ≤ μ') (hμ1' : μ' ≤ 1)
    (hR4225 : 4225 ≤ ‖N.z‖) (haB : 2 * (a * N.xx Z) ≤ √‖N.z‖ / 65)
    {c : ℝ} (hc0 : 0 < c) (hhot : ∀ y, N.xx Z < y → c ^ 2 * N.P ^ 2 / (1 + y) ^ 2 ≤ N.μ - D.V y)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖ouRep D.ha (frameOp D.ha N.z (good_of_native D hRa).ne_zero ν' μ' (D.inv N.z g)) (N.xx η)‖ ≤
      ν' * Real.exp (a * N.xx η ^ 2 / 4) *
          ((√(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) +
            128 / √‖N.z‖ * √(Λ * εE * N.xx (-Z))) * ‖h‖) +
        2 ^ 16 * (1 + N.xx η) ^ 2 * (Real.exp (a * N.xx Z ^ 2 / 4) *
          (Real.exp 768 * ((√(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) +
            128 / √‖N.z‖ * √(Λ * εE * N.xx (-Z))) * ‖h‖) +
            (1 + Real.exp 768) * (128 / √‖N.z‖ * √(Λ * εE * N.xx (-Z)) * ‖h‖))) +
        √(3 * 2 ^ 16 * (2 + 4)! * (1 + N.xx η) ^ (2 + 4) * √‖N.z‖ / ouW a (N.xx η)) *
          √(256 * Λ * ‖h‖ ^ 2 / (c ^ 2 * N.P ^ 2)) := by
  have ha := D.ha
  have hP := N.hP
  have hZ := hc.Z_pos
  have hgood : D.Good N.z := good_of_native D hRa
  have ht : (thermalData D.ha).Good N.z := hgood
  have haR : a ^ 2 ≤ ‖N.z‖ := by nlinarith
  set xc := N.xx (-Z) with hxcd
  set B := N.xx Z with hBd
  set x := N.xx η with hxd
  have hxc0 : 0 ≤ xc := hc.xx_nonneg le_rfl
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, Native.xx]
    have : (-Z - N.c₀) / N.P ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [neg_abs_le N.c₀]) hP.le
    linarith
  have hx0 : 0 ≤ x := hxc0.trans (N.xx_mono hη.1)
  have hxB : x ≤ B := N.xx_mono hη.2
  have hB0 : 0 ≤ B := hx0.trans hxB
  -- the hypotheses of the rows
  have hscut : ∀ t, -Z ≤ t → s (N.xx t) ^ 2 ≤ Λ * (D.ν * N.P ^ 2 * N.q t) := by
    intro t ht'
    have hν0 : 0 < D.ν := by linarith [D.hν1]
    rw [hq t ht', mul_div_cancel₀ _ (by positivity)]
    exact hsE _
  have hcoldb : ∀ y ∈ Ioc 0 xc, s y ^ 2 ≤ Λ * εE := fun y hy =>
    (hsE y).trans (mul_le_mul_of_nonneg_left (hVε y ⟨le_of_lt hy.1, hy.2⟩) hΛ)
  have hscold : IntegrableOn (fun y => s y ^ 2) (Ioc 0 xc) := by
    refine Measure.integrableOn_of_bounded (M := Λ * εE) (by simp [Real.volume_Ioc])
      (hsm.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcoldb y hy
  have hεc : ∫ y in Ioc 0 xc, s y ^ 2 ≤ Λ * εE * xc := by
    calc ∫ y in Ioc 0 xc, s y ^ 2 ≤ ∫ y in Ioc 0 xc, Λ * εE :=
          setIntegral_mono_on hscold (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc hcoldb
      _ = Λ * εE * xc := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  set L := (√(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) +
    128 / √‖N.z‖ * √(Λ * εE * xc)) * ‖h‖ with hLd
  set Cc := 128 / √‖N.z‖ * √(Λ * εE * xc) * ‖h‖ with hCcd
  have hL0 : 0 ≤ L := by positivity
  have hCc0 : 0 ≤ Cc := by positivity
  -- the rows on the cut
  have hrow : ∀ η' ∈ Icc (-Z) Z, ‖conjRep D.ha (D.inv N.z g) (N.xx η')‖ ≤ L := fun η' hη' =>
    local_row N D hNa hNν hc haZ hq hRa hgc hgc1 hode hneu hgb hθ hsm hs0 hΛ hscut hscold hεc
      hgs hη'
  -- the cold rows
  have hcold : ∀ y ∈ Icc 0 xc, ‖conjRep D.ha (D.inv N.z g) y‖ ≤
      Real.exp 768 * L + (1 + Real.exp 768) * Cc := by
    intro y hy
    have h1 := cold_rows D hgood N.hσ0 hσ96 N.hre ha4 hR196 N.hμ0 N.hμ1 hxc0 hxc1 hεE hVc hV0
      hVε hgc hgc1 hode hneu hg0 hsm hs0 hscold hεc hgs hy
    have h2 := hrow (-Z) ⟨le_rfl, by linarith⟩
    calc ‖conjRep D.ha (D.inv N.z g) y‖ ≤ Real.exp 768 * ‖conjRep D.ha (D.inv N.z g) xc‖ +
          (1 + Real.exp 768) * Cc := h1
      _ ≤ Real.exp 768 * L + (1 + Real.exp 768) * Cc := by gcongr
  -- the sup on `(0, B]`
  set S := Real.exp (a * B ^ 2 / 4) * (Real.exp 768 * L + (1 + Real.exp 768) * Cc) with hSd
  have hS0 : 0 ≤ S := by positivity
  set Y : ouDomain D.ha := ⟨D.inv N.z g, ScalarData.inv_mem hgood g⟩ with hYd
  set Yr := ouRep D.ha (Y : 𝓗) with hYr
  have hphys : ∀ y, ‖Yr y‖ = Real.exp (a * y ^ 2 / 4) * ‖conjRep D.ha (D.inv N.z g) y‖ := by
    intro y
    rw [hYr, ouRep_eq_conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hSb : ∀ y ∈ Ioc 0 B, ‖Yr y‖ ≤ S := by
    intro y hy
    rw [hphys y]
    have hE : Real.exp (a * y ^ 2 / 4) ≤ Real.exp (a * B ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have : y ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (le_of_lt hy.1) hy.2 2
      have := ha.le; nlinarith
    have hrow' : ‖conjRep D.ha (D.inv N.z g) y‖ ≤ Real.exp 768 * L + (1 + Real.exp 768) * Cc := by
      rcases le_total y xc with hyc | hyc
      · exact hcold y ⟨le_of_lt hy.1, hyc⟩
      · -- `y = x(η')` with `η' ∈ [−Z, Z]`
        set η' := ηOf N.P N.c₀ y with hη'
        have hxη : N.xx η' = y := xOf_ηOf hP.ne' N.c₀ y
        have hη'Z : η' ∈ Icc (-Z) Z := by
          constructor
          · exact le_of_not_gt fun hlt => by
              have := xx_lt_xx N hlt; rw [hxη] at this; linarith
          · exact le_of_not_gt fun hlt => by
              have := xx_lt_xx N hlt; rw [hxη] at this; linarith [hy.2]
        have := hrow η' hη'Z
        rw [hxη] at this
        have h1 : 1 ≤ Real.exp 768 := Real.one_le_exp (by norm_num)
        nlinarith
    calc Real.exp (a * y ^ 2 / 4) * ‖conjRep D.ha (D.inv N.z g) y‖
        ≤ Real.exp (a * B ^ 2 / 4) * (Real.exp 768 * L + (1 + Real.exp 768) * Cc) :=
          mul_le_mul hE hrow' (norm_nonneg _) (Real.exp_pos _).le
      _ = S := rfl
  -- the frame identity and the split at `B`
  have hfrid := frame_identity D.ha ht hx0 Y ν' μ'
  have I1 := integrableOn_phys_mul D.ha ht hx0 Y
  have I2 := integrableOn_dil_mul D.ha ht hx0 Y
  have IF : IntegrableOn (fun y => frameKernel D.ha ν' μ' N.z x y * Yr y) (Ioi 0) := by
    have := (I1.const_mul ((1 - ν') * N.z - μ')).sub (I2.const_mul ((((1 - ν') * a : ℝ) : ℂ)))
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    simp only [frameKernel, Pi.sub_apply]
    ring
  have hsplit : ∫ y in Ioi 0, frameKernel D.ha ν' μ' N.z x y * Yr y =
      (∫ y in Ioc 0 B, frameKernel D.ha ν' μ' N.z x y * Yr y) +
        ∫ y in Ioi B, frameKernel D.ha ν' μ' N.z x y * Yr y := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB0, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (IF.mono_set Ioc_subset_Ioi_self)
      (IF.mono_set (Ioi_subset_Ioi hB0))]
  -- the three bounds
  have hmid := frame_mid D.ha hν1' hν2' hμ0' hμ1' ht hR4225 haR hx0 hxB haB
    (IF.mono_set Ioc_subset_Ioi_self) hS0 hSb
  have hYf := mem_formDomain_of_ouDomain D.ha Y
  have hYm : AEStronglyMeasurable Yr (volume.restrict (Ioi B)) :=
    ((ouRep_spec D.ha hYf).1.mono (Ioi_subset_Ici hB0)).aestronglyMeasurable measurableSet_Ioi
  have hsE' : ∀ y, s y ^ 2 ≤ Λ * (D.μ - D.V y) := fun y => by rw [hμμ]; exact hsE y
  have hhot' : ∀ y, B < y → c ^ 2 * N.P ^ 2 / (1 + y) ^ 2 ≤ D.μ - D.V y := fun y hy => by
    rw [hμμ]; exact hhot y hy
  obtain ⟨hmI, hmB⟩ := hot_mass D hgood hsm hs0 hΛ hsE' hgs hB0 hc0 hP hhot'
  obtain ⟨-, hhotb⟩ := frame_hot D.ha hν1' hν2' hμ0' hμ1' ht hR4225 haR hx0 hB0 hYm hmI
  have hYx : ‖Yr x‖ ≤ Real.exp (a * x ^ 2 / 4) * L := by
    rw [hphys x]
    exact mul_le_mul_of_nonneg_left (hrow η hη) (Real.exp_pos _).le
  -- assemble
  have hfr : ouRep D.ha (frameOp D.ha N.z (good_of_native D hRa).ne_zero ν' μ'
      (D.inv N.z g)) x = (ν' : ℂ) * Yr x +
        ((∫ y in Ioc 0 B, frameKernel D.ha ν' μ' N.z x y * Yr y) +
          ∫ y in Ioi B, frameKernel D.ha ν' μ' N.z x y * Yr y) := by
    rw [← hsplit]; exact hfrid
  rw [hfr]
  have hν'0 : 0 ≤ ν' := by linarith
  have hnorm : ‖(ν' : ℂ) * Yr x‖ ≤ ν' * (Real.exp (a * x ^ 2 / 4) * L) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν'0]
    exact mul_le_mul_of_nonneg_left hYx hν'0
  have hhotb' : ‖∫ y in Ioi B, frameKernel D.ha ν' μ' N.z x y * Yr y‖ ≤
      √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖N.z‖ / ouW a x) *
        √(256 * Λ * ‖h‖ ^ 2 / (c ^ 2 * N.P ^ 2)) :=
    hhotb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmB) (Real.sqrt_nonneg _))
  calc ‖(ν' : ℂ) * Yr x + ((∫ y in Ioc 0 B, frameKernel D.ha ν' μ' N.z x y * Yr y) +
        ∫ y in Ioi B, frameKernel D.ha ν' μ' N.z x y * Yr y)‖
      ≤ ‖(ν' : ℂ) * Yr x‖ + (‖∫ y in Ioc 0 B, frameKernel D.ha ν' μ' N.z x y * Yr y‖ +
          ‖∫ y in Ioi B, frameKernel D.ha ν' μ' N.z x y * Yr y‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ν' * (Real.exp (a * x ^ 2 / 4) * L) + (2 ^ 16 * (1 + x) ^ 2 * S +
          √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖N.z‖ / ouW a x) *
            √(256 * Λ * ‖h‖ ^ 2 / (c ^ 2 * N.P ^ 2))) :=
        add_le_add hnorm (add_le_add hmid hhotb')
    _ = _ := by rw [hSd]; ring

end ThermoBlowup.GreenIdent
