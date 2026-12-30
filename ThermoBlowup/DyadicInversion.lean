/-
Copyright (c) 2026. All rights reserved.

# The conditional dyadic inversion lemma (`v3:dyadic-lemma`)

For `M : ℂ → E` (`E` a complex Banach space, e.g. `𝓑(U, V)`) holomorphic on a neighborhood of the
closed strip `|Re z| ≤ ba`, bounded there, with the band bounds
`‖∂_ω^k M(σ + iω)‖ ≤ DA_jR_j^{-k}` (`σ = ±ba`, `k ≤ 2`, `ω` in the `j`-th dyadic band, `R_j = 2^ja`,
`∑A_j < ∞`), the inverse Fourier transform of `M(i·)` has an integrable representative `K`:
`∫e^{-iωt}K(t)dt = M(iω)` for every `ω`, `|t|e^{ba|t|}‖K(t)‖ ≤ CD∑A_j` and
`∫|t|^qe^{ca|t|}‖K(t)‖dt ≤ C(q!/(b - c)^q)Da^{-q}∑A_j` (`dyadic_inversion`).

The proof follows the paper: a fixed smooth even cutoff `χ` (`chi`) gives the dyadic partition
`χ_j` (`part`, `sum_part`); the band inverses `G_j = 𝓕⁻¹[χ_jM(σ + i·)]` (`bandInv`) obey
`‖G_j(t)‖ ≤ CDA_jR_j/(1 + (R_jt)²)` by two integrations by parts (`ibp_exp`, `bandInv_bound`,
equation `v3:scaled-band`); `K_σ = ∑G_j` (`Kline`); the kernel is `e^{-bat}K_{-ba}` on `t > 0`
and `e^{bat}K_{ba}` on `t < 0`. Its Fourier transform is computed by Fubini band by band
(`band_laplace_pos`, `band_laplace_neg`), the dyadic sum is removed by dominated convergence, and
the two line integrals sum to `M(iω)` by the Cauchy theorem on the rectangles
`[-ba, ba] × [-T, T]` applied to `dslope M (iω)`, `T → ∞` (`strip_cauchy`, the identity
`v3:shift-identity`).
-/
import ThermoBlowup.OrdinaryKernel
import Mathlib.Analysis.Complex.RemovableSingularity

open Real Complex MeasureTheory Set Filter Topology

namespace ThermoBlowup

namespace Dyadic

noncomputable section

/-! ### The cutoff -/

/-- The fixed cutoff `χ(ω) = s((4 - ω²)/3)` (`s` the smooth transition): even, `[0, 1]`-valued,
`1` on `[-1, 1]`, `0` outside `(-2, 2)`, nonincreasing in `|ω|`. -/
def chi (ω : ℝ) : ℝ := Real.smoothTransition ((4 - ω ^ 2) / 3)

lemma chi_nonneg (ω : ℝ) : 0 ≤ chi ω := Real.smoothTransition.nonneg _

lemma chi_le_one (ω : ℝ) : chi ω ≤ 1 := Real.smoothTransition.le_one _

lemma chi_eq_one {ω : ℝ} (h : |ω| ≤ 1) : chi ω = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : ω ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ω]
  linarith

lemma chi_eq_zero {ω : ℝ} (h : 2 ≤ |ω|) : chi ω = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 ≤ ω ^ 2 := by
    rw [← sq_abs]; nlinarith
  linarith

lemma chi_anti {ω ω' : ℝ} (h : |ω| ≤ |ω'|) : chi ω' ≤ chi ω := by
  apply Real.smoothTransition.monotone
  have : ω ^ 2 ≤ ω' ^ 2 := by
    rw [← sq_abs, ← sq_abs ω']; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

lemma chi_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi := by
  unfold chi
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

/-- `χ'`. -/
def chi1 (ω : ℝ) : ℝ := deriv chi ω

/-- `χ''`. -/
def chi2 (ω : ℝ) : ℝ := deriv chi1 ω

lemma chi1_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi1 := by
  have h := chi_smooth.iterate_deriv 1
  exact h

lemma chi2_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi2 := by
  have h := chi_smooth.iterate_deriv 2
  exact h

lemma hasDerivAt_chi (ω : ℝ) : HasDerivAt chi (chi1 ω) ω :=
  ((chi_smooth.differentiable (by simp)) ω).hasDerivAt

lemma hasDerivAt_chi1 (ω : ℝ) : HasDerivAt chi1 (chi2 ω) ω :=
  ((chi1_smooth.differentiable (by simp)) ω).hasDerivAt

lemma chi1_eq_zero_of_lt {x : ℝ} (h : |x| < 1) : chi1 x = 0 := by
  have hev : chi =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
    exact chi_eq_one hy.le
  simp [chi1, hev.deriv_eq]

lemma chi1_eq_zero_of_gt {x : ℝ} (h : 2 < |x|) : chi1 x = 0 := by
  have hev : chi =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℝ => (2 : ℝ)) continuous_abs).mem_nhds h] with y hy
    exact chi_eq_zero hy.le
  simp [chi1, hev.deriv_eq]

lemma chi2_eq_zero_of_lt {x : ℝ} (h : |x| < 1) : chi2 x = 0 := by
  have hev : chi1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
    exact chi1_eq_zero_of_lt hy
  simp [chi2, hev.deriv_eq]

lemma chi2_eq_zero_of_gt {x : ℝ} (h : 2 < |x|) : chi2 x = 0 := by
  have hev : chi1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℝ => (2 : ℝ)) continuous_abs).mem_nhds h] with y hy
    exact chi1_eq_zero_of_gt hy
  simp [chi2, hev.deriv_eq]

lemma exists_bound_of_support {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 2 < |x| → f x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : |x| ≤ 2
  · have hx' : x ∈ Icc (-2 : ℝ) 2 := ⟨(abs_le.mp hx).1, (abs_le.mp hx).2⟩
    have := hC x hx'
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [h x (not_le.mp hx), abs_zero]; exact le_max_right _ _

lemma exists_chi1_bound : ∃ C, 0 ≤ C ∧ ∀ x, |chi1 x| ≤ C :=
  exists_bound_of_support chi1_smooth.continuous fun _ hx => chi1_eq_zero_of_gt hx

lemma exists_chi2_bound : ∃ C, 0 ≤ C ∧ ∀ x, |chi2 x| ≤ C :=
  exists_bound_of_support chi2_smooth.continuous fun _ hx => chi2_eq_zero_of_gt hx

lemma chi_ne_zero {x : ℝ} (h : chi x ≠ 0) : |x| < 2 := by
  by_contra h'; exact h (chi_eq_zero (not_lt.mp h'))

lemma chi1_ne_zero {x : ℝ} (h : chi1 x ≠ 0) : 1 ≤ |x| ∧ |x| ≤ 2 := by
  refine ⟨?_, ?_⟩
  · by_contra h'; exact h (chi1_eq_zero_of_lt (not_le.mp h'))
  · by_contra h'; exact h (chi1_eq_zero_of_gt (not_le.mp h'))

lemma chi2_ne_zero {x : ℝ} (h : chi2 x ≠ 0) : 1 ≤ |x| ∧ |x| ≤ 2 := by
  refine ⟨?_, ?_⟩
  · by_contra h'; exact h (chi2_eq_zero_of_lt (not_le.mp h'))
  · by_contra h'; exact h (chi2_eq_zero_of_gt (not_le.mp h'))

/-! ### The dyadic partition -/

/-- `R_j = 2^ja`. -/
def rad (a : ℝ) (j : ℕ) : ℝ := 2 ^ j * a

lemma rad_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < rad a j := by unfold rad; positivity

lemma rad_succ (a : ℝ) (j : ℕ) : rad a (j + 1) = 2 * rad a j := by unfold rad; ring

lemma rad_zero (a : ℝ) : rad a 0 = a := by simp [rad]

/-- The dyadic partition `χ₀(ω) = χ(ω/a)`, `χ_{j+1}(ω) = χ(ω/R_{j+1}) - χ(ω/R_j)`. -/
def part (a : ℝ) : ℕ → ℝ → ℝ
  | 0, ω => chi (ω / rad a 0)
  | j + 1, ω => chi (ω / rad a (j + 1)) - chi (ω / rad a j)

/-- `χ_j'`. -/
def part1 (a : ℝ) : ℕ → ℝ → ℝ
  | 0, ω => chi1 (ω / rad a 0) / rad a 0
  | j + 1, ω => chi1 (ω / rad a (j + 1)) / rad a (j + 1) - chi1 (ω / rad a j) / rad a j

/-- `χ_j''`. -/
def part2 (a : ℝ) : ℕ → ℝ → ℝ
  | 0, ω => chi2 (ω / rad a 0) / rad a 0 ^ 2
  | j + 1, ω => chi2 (ω / rad a (j + 1)) / rad a (j + 1) ^ 2 - chi2 (ω / rad a j) / rad a j ^ 2

/-- The dyadic bands: `|ω| ≤ 2a` and `R_{j+1}/2 ≤ |ω| ≤ 2R_{j+1}`. -/
def band (a : ℝ) : ℕ → Set ℝ
  | 0 => {ω | |ω| ≤ 2 * a}
  | j + 1 => {ω | rad a j ≤ |ω| ∧ |ω| ≤ 2 * rad a (j + 1)}

lemma hasDerivAt_chi_scale (R x : ℝ) :
    HasDerivAt (fun x => chi (x / R)) (chi1 (x / R) / R) x := by
  have h := (hasDerivAt_chi (x / R)).comp x ((hasDerivAt_id x).div_const R)
  simp only [Function.comp_def, id] at h
  convert h using 1
  ring

lemma hasDerivAt_chi1_scale (R x : ℝ) :
    HasDerivAt (fun x => chi1 (x / R) / R) (chi2 (x / R) / R ^ 2) x := by
  have h := ((hasDerivAt_chi1 (x / R)).comp x ((hasDerivAt_id x).div_const R)).div_const R
  simp only [Function.comp_def, id] at h
  convert h using 1
  ring

lemma hasDerivAt_part (a : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (part a j) (part1 a j x) x := by
  cases j with
  | zero => exact hasDerivAt_chi_scale _ x
  | succ j => exact (hasDerivAt_chi_scale _ x).sub (hasDerivAt_chi_scale _ x)

lemma hasDerivAt_part1 (a : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (part1 a j) (part2 a j x) x := by
  cases j with
  | zero => exact hasDerivAt_chi1_scale _ x
  | succ j => exact (hasDerivAt_chi1_scale _ x).sub (hasDerivAt_chi1_scale _ x)

lemma continuous_part (a : ℝ) (j : ℕ) : Continuous (part a j) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_part a j x).continuousAt

lemma continuous_part1 (a : ℝ) (j : ℕ) : Continuous (part1 a j) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_part1 a j x).continuousAt

lemma continuous_part2 (a : ℝ) (j : ℕ) : Continuous (part2 a j) := by
  cases j with
  | zero => exact (chi2_smooth.continuous.comp (continuous_id.div_const _)).div_const _
  | succ j =>
    exact ((chi2_smooth.continuous.comp (continuous_id.div_const _)).div_const _).sub
      ((chi2_smooth.continuous.comp (continuous_id.div_const _)).div_const _)

/-- **The partition telescopes**: `∑_{j ≤ N} χ_j(ω) = χ(ω/R_N)`. -/
lemma sum_part (a ω : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), part a j ω = chi (ω / rad a N) := by
  induction N with
  | zero => simp [part]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp [part]

lemma abs_div_rad {a : ℝ} (ha : 0 < a) (ω : ℝ) (j : ℕ) : |ω / rad a j| = |ω| / rad a j := by
  rw [abs_div, abs_of_pos (rad_pos ha j)]

lemma part_nonneg {a : ℝ} (ha : 0 < a) (j : ℕ) (ω : ℝ) : 0 ≤ part a j ω := by
  cases j with
  | zero => exact chi_nonneg _
  | succ j =>
    simp only [part, sub_nonneg]
    apply chi_anti
    rw [abs_div_rad ha, abs_div_rad ha, rad_succ]
    have h0 := rad_pos ha j
    exact div_le_div_of_nonneg_left (abs_nonneg _) h0 (by linarith)

lemma part_le_one {a : ℝ} (j : ℕ) (ω : ℝ) : part a j ω ≤ 1 := by
  cases j with
  | zero => exact chi_le_one _
  | succ j => simp only [part]; linarith [chi_le_one (ω / rad a (j + 1)), chi_nonneg (ω / rad a j)]

lemma abs_part_le_one {a : ℝ} (ha : 0 < a) (j : ℕ) (ω : ℝ) : |part a j ω| ≤ 1 := by
  rw [abs_of_nonneg (part_nonneg ha j ω)]; exact part_le_one j ω

lemma mem_band_of_part_ne_zero {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (h : part a j ω ≠ 0) :
    ω ∈ band a j := by
  cases j with
  | zero =>
    have h1 := chi_ne_zero h
    rw [abs_div_rad ha, rad_zero, div_lt_iff₀ ha] at h1
    show |ω| ≤ 2 * a
    linarith
  | succ j =>
    have hj := rad_pos ha j
    have hj1 : rad a (j + 1) = 2 * rad a j := rad_succ a j
    show rad a j ≤ |ω| ∧ |ω| ≤ 2 * rad a (j + 1)
    simp only [part] at h
    constructor
    · by_contra hlt
      push Not at hlt
      apply h
      rw [chi_eq_one, chi_eq_one]
      · simp
      · rw [abs_div_rad ha, div_le_one hj]; linarith
      · rw [abs_div_rad ha, div_le_one (rad_pos ha _)]; linarith
    · by_contra hlt
      push Not at hlt
      apply h
      rw [chi_eq_zero, chi_eq_zero]
      · simp
      · rw [abs_div_rad ha, le_div_iff₀ hj]; linarith
      · rw [abs_div_rad ha, le_div_iff₀ (rad_pos ha _)]; linarith

lemma mem_band_of_part1_ne_zero {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (h : part1 a j ω ≠ 0) :
    ω ∈ band a j := by
  cases j with
  | zero =>
    have h1 : chi1 (ω / rad a 0) ≠ 0 := by
      intro h0; apply h; simp [part1, h0]
    have h2 := (chi1_ne_zero h1).2
    rw [abs_div_rad ha, rad_zero, div_le_iff₀ ha] at h2
    show |ω| ≤ 2 * a
    linarith
  | succ j =>
    have hj := rad_pos ha j
    have hj1 : rad a (j + 1) = 2 * rad a j := rad_succ a j
    show rad a j ≤ |ω| ∧ |ω| ≤ 2 * rad a (j + 1)
    simp only [part1] at h
    by_cases h1 : chi1 (ω / rad a (j + 1)) = 0
    · have h2 : chi1 (ω / rad a j) ≠ 0 := by
        intro h0; apply h; rw [h1, h0]; simp
      obtain ⟨l, u⟩ := chi1_ne_zero h2
      rw [abs_div_rad ha, le_div_iff₀ hj, one_mul] at l
      rw [abs_div_rad ha, div_le_iff₀ hj] at u
      constructor <;> linarith
    · obtain ⟨l, u⟩ := chi1_ne_zero h1
      rw [abs_div_rad ha, le_div_iff₀ (rad_pos ha _), one_mul] at l
      rw [abs_div_rad ha, div_le_iff₀ (rad_pos ha _)] at u
      constructor <;> linarith

lemma mem_band_of_part2_ne_zero {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (h : part2 a j ω ≠ 0) :
    ω ∈ band a j := by
  cases j with
  | zero =>
    have h1 : chi2 (ω / rad a 0) ≠ 0 := by
      intro h0; apply h; simp [part2, h0]
    have h2 := (chi2_ne_zero h1).2
    rw [abs_div_rad ha, rad_zero, div_le_iff₀ ha] at h2
    show |ω| ≤ 2 * a
    linarith
  | succ j =>
    have hj := rad_pos ha j
    have hj1 : rad a (j + 1) = 2 * rad a j := rad_succ a j
    show rad a j ≤ |ω| ∧ |ω| ≤ 2 * rad a (j + 1)
    simp only [part2] at h
    by_cases h1 : chi2 (ω / rad a (j + 1)) = 0
    · have h2 : chi2 (ω / rad a j) ≠ 0 := by
        intro h0; apply h; rw [h1, h0]; simp
      obtain ⟨l, u⟩ := chi2_ne_zero h2
      rw [abs_div_rad ha, le_div_iff₀ hj, one_mul] at l
      rw [abs_div_rad ha, div_le_iff₀ hj] at u
      constructor <;> linarith
    · obtain ⟨l, u⟩ := chi2_ne_zero h1
      rw [abs_div_rad ha, le_div_iff₀ (rad_pos ha _), one_mul] at l
      rw [abs_div_rad ha, div_le_iff₀ (rad_pos ha _)] at u
      constructor <;> linarith

lemma band_subset {a : ℝ} (j : ℕ) : band a j ⊆ {ω | |ω| ≤ 2 * rad a j} := by
  intro ω hω
  cases j with
  | zero => show |ω| ≤ 2 * rad a 0; rw [rad_zero]; exact hω
  | succ j => exact hω.2

lemma part_eq_zero_of_gt {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (h : 2 * rad a j < |ω|) :
    part a j ω = 0 := by
  by_contra h'
  have := band_subset j (mem_band_of_part_ne_zero ha h')
  simp only [mem_ofPred_eq] at this
  linarith

lemma part1_eq_zero_of_gt {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (h : 2 * rad a j < |ω|) :
    part1 a j ω = 0 := by
  by_contra h'
  have := band_subset j (mem_band_of_part1_ne_zero ha h')
  simp only [mem_ofPred_eq] at this
  linarith

lemma abs_part1_le {a : ℝ} (ha : 0 < a) {C1 : ℝ} (hC1 : ∀ x, |chi1 x| ≤ C1) (j : ℕ) (ω : ℝ) :
    |part1 a j ω| ≤ 3 * C1 / rad a j := by
  have hC0 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  cases j with
  | zero =>
    simp only [part1]
    rw [abs_div, abs_of_pos (rad_pos ha 0), div_le_div_iff_of_pos_right (rad_pos ha 0)]
    linarith [hC1 (ω / rad a 0)]
  | succ j =>
    simp only [part1]
    have hj := rad_pos ha j
    have hj1 : rad a (j + 1) = 2 * rad a j := rad_succ a j
    calc |chi1 (ω / rad a (j + 1)) / rad a (j + 1) - chi1 (ω / rad a j) / rad a j|
        ≤ |chi1 (ω / rad a (j + 1)) / rad a (j + 1)| + |chi1 (ω / rad a j) / rad a j| :=
          abs_sub _ _
      _ ≤ C1 / rad a (j + 1) + C1 / rad a j := by
          rw [abs_div, abs_div, abs_of_pos hj, abs_of_pos (rad_pos ha _)]
          exact add_le_add (div_le_div_of_nonneg_right (hC1 _) (rad_pos ha _).le)
            (div_le_div_of_nonneg_right (hC1 _) hj.le)
      _ = 3 * C1 / rad a (j + 1) := by rw [hj1]; field_simp; ring

lemma abs_part2_le {a : ℝ} (ha : 0 < a) {C2 : ℝ} (hC2 : ∀ x, |chi2 x| ≤ C2) (j : ℕ) (ω : ℝ) :
    |part2 a j ω| ≤ 5 * C2 / rad a j ^ 2 := by
  have hC0 : 0 ≤ C2 := (abs_nonneg _).trans (hC2 0)
  cases j with
  | zero =>
    simp only [part2]
    have h0 := rad_pos ha 0
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < rad a 0 ^ 2),
      div_le_div_iff_of_pos_right (by positivity)]
    linarith [hC2 (ω / rad a 0)]
  | succ j =>
    simp only [part2]
    have hj := rad_pos ha j
    have hj1 : rad a (j + 1) = 2 * rad a j := rad_succ a j
    have hj2 := rad_pos ha (j + 1)
    calc |chi2 (ω / rad a (j + 1)) / rad a (j + 1) ^ 2 - chi2 (ω / rad a j) / rad a j ^ 2|
        ≤ |chi2 (ω / rad a (j + 1)) / rad a (j + 1) ^ 2| + |chi2 (ω / rad a j) / rad a j ^ 2| :=
          abs_sub _ _
      _ ≤ C2 / rad a (j + 1) ^ 2 + C2 / rad a j ^ 2 := by
          rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < rad a j ^ 2),
            abs_of_pos (by positivity : (0 : ℝ) < rad a (j + 1) ^ 2)]
          exact add_le_add (div_le_div_of_nonneg_right (hC2 _) (by positivity))
            (div_le_div_of_nonneg_right (hC2 _) (by positivity))
      _ = 5 * C2 / rad a (j + 1) ^ 2 := by rw [hj1]; field_simp; ring

/-- **The bands cover the line.** -/
lemma exists_mem_band {a : ℝ} (ha : 0 < a) (ω : ℝ) : ∃ j, ω ∈ band a j := by
  by_cases h0 : |ω| ≤ 2 * a
  · exact ⟨0, h0⟩
  push Not at h0
  have hex : ∃ n : ℕ, |ω| < rad a n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|ω| / a) one_lt_two
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ ha] at hn
    unfold rad; linarith
  classical
  set n := Nat.find hex with hn
  have hspec : |ω| < rad a n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [h, rad_zero] at hspec; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hmin : ¬ |ω| < rad a m := Nat.find_min hex (by omega)
  refine ⟨m + 1, ?_⟩
  show rad a m ≤ |ω| ∧ |ω| ≤ 2 * rad a (m + 1)
  have hm' : m + 1 = n := hm.symm
  rw [hm']
  constructor
  · exact not_lt.mp hmin
  · have := rad_pos ha n; linarith

/-! ### Band functions and band inverses -/

lemma smul_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ} {x : E}
    {B1 B2 : ℝ} (hc : |c| ≤ B1) (hx : c ≠ 0 → ‖x‖ ≤ B2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) :
    ‖(c : ℂ) • x‖ ≤ B1 * B2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : c = 0
  · rw [h, abs_zero, zero_mul]; positivity
  · exact mul_le_mul hc (hx h) (norm_nonneg _) hB1

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The hypotheses on one line `Re z = σ`: holomorphy and the band bounds
`‖∂^kM(σ + iω)‖ ≤ B_jL_j^{-k}` on the `j`-th band (`L_j = R_j^θ` in equation `v3:scaled-band`;
`B_j = DA_j`, `L_j = R_j` in equation `v3:band-hyp`). -/
structure LineHyp (a σ : ℝ) (M : ℂ → E) (B L : ℕ → ℝ) : Prop where
  d0 : ∀ η : ℝ, DifferentiableAt ℂ M (σ + η * I)
  d1 : ∀ η : ℝ, DifferentiableAt ℂ (deriv M) (σ + η * I)
  c2 : Continuous fun η : ℝ => deriv (deriv M) (σ + η * I)
  b0 : ∀ j, ∀ η ∈ band a j, ‖M (σ + η * I)‖ ≤ B j
  b1 : ∀ j, ∀ η ∈ band a j, ‖deriv M (σ + η * I)‖ ≤ B j / L j
  b2 : ∀ j, ∀ η ∈ band a j, ‖deriv (deriv M) (σ + η * I)‖ ≤ B j / L j ^ 2

/-- The band function `f_j(η) = χ_j(η)M(σ + iη)`. -/
def bandFn (a σ : ℝ) (M : ℂ → E) (j : ℕ) (η : ℝ) : E := (part a j η : ℂ) • M (σ + η * I)

/-- `f_j'`. -/
def bandFn1 (a σ : ℝ) (M : ℂ → E) (j : ℕ) (η : ℝ) : E :=
  (part1 a j η : ℂ) • M (σ + η * I) + (part a j η : ℂ) • (I • deriv M (σ + η * I))

/-- `f_j''`. -/
def bandFn2 (a σ : ℝ) (M : ℂ → E) (j : ℕ) (η : ℝ) : E :=
  (part2 a j η : ℂ) • M (σ + η * I) + (2 * part1 a j η : ℂ) • (I • deriv M (σ + η * I)) -
    (part a j η : ℂ) • deriv (deriv M) (σ + η * I)

/-- The band inverse `G_j(t) = (2π)⁻¹∫e^{iηt}f_j(η)dη` (`f_j` vanishes outside `[-2R_j, 2R_j]`). -/
def bandInv (a σ : ℝ) (M : ℂ → E) (j : ℕ) (t : ℝ) : E :=
  ((2 * π : ℝ) : ℂ)⁻¹ • ∫ η in -(3 * rad a j)..(3 * rad a j),
    Complex.exp (η * t * I) • bandFn a σ M j η

lemma hasDerivAt_ofReal_line (σ η : ℝ) : HasDerivAt (fun η : ℝ => (σ : ℂ) + η * I) I η := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 η := by
    have := (hasDerivAt_id η).ofReal_comp
    rwa [Complex.ofReal_one] at this
  have h2 := (h1.mul_const I).const_add (σ : ℂ)
  rwa [one_mul] at h2

lemma hasDerivAt_line {M : ℂ → E} {σ η : ℝ} (h : DifferentiableAt ℂ M (σ + η * I)) :
    HasDerivAt (fun η : ℝ => M (σ + η * I)) (I • deriv M (σ + η * I)) η :=
  HasDerivAt.scomp (𝕜' := ℂ) η h.hasDerivAt (hasDerivAt_ofReal_line σ η)

lemma hasDerivAt_bandFn {a σ : ℝ} {M : ℂ → E} (j : ℕ) {η : ℝ}
    (h : DifferentiableAt ℂ M (σ + η * I)) :
    HasDerivAt (bandFn a σ M j) (bandFn1 a σ M j η) η := by
  have h1 := (hasDerivAt_part a j η).ofReal_comp.smul (hasDerivAt_line h)
  unfold bandFn bandFn1
  convert h1 using 1
  beta_reduce
  rw [add_comm]

lemma hasDerivAt_bandFn1 {a σ : ℝ} {M : ℂ → E} (j : ℕ) {η : ℝ}
    (h : DifferentiableAt ℂ M (σ + η * I)) (h' : DifferentiableAt ℂ (deriv M) (σ + η * I)) :
    HasDerivAt (bandFn1 a σ M j) (bandFn2 a σ M j η) η := by
  have h1 := (hasDerivAt_part1 a j η).ofReal_comp.smul (hasDerivAt_line h)
  have h2 := (hasDerivAt_part a j η).ofReal_comp.smul ((hasDerivAt_line h').const_smul I)
  unfold bandFn1 bandFn2
  convert h1.add h2 using 1
  simp only [Pi.smul_apply]
  rw [smul_smul I I, I_mul_I]
  module

variable {a σ : ℝ} {M : ℂ → E} {B L : ℕ → ℝ}

lemma LineHyp.continuous0 (H : LineHyp a σ M B L) : Continuous fun η : ℝ => M (σ + η * I) :=
  continuous_iff_continuousAt.2 fun η => (hasDerivAt_line (H.d0 η)).continuousAt

lemma LineHyp.continuous1 (H : LineHyp a σ M B L) :
    Continuous fun η : ℝ => deriv M (σ + η * I) :=
  continuous_iff_continuousAt.2 fun η => (hasDerivAt_line (H.d1 η)).continuousAt

lemma LineHyp.continuous_bandFn (H : LineHyp a σ M B L) (j : ℕ) : Continuous (bandFn a σ M j) :=
  (continuous_ofReal.comp (continuous_part a j)).smul H.continuous0

lemma LineHyp.continuous_bandFn1 (H : LineHyp a σ M B L) (j : ℕ) :
    Continuous (bandFn1 a σ M j) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_bandFn1 j (H.d0 x) (H.d1 x)).continuousAt

lemma LineHyp.continuous_bandFn2 (H : LineHyp a σ M B L) (j : ℕ) :
    Continuous (bandFn2 a σ M j) := by
  have h0 := H.continuous0
  have h1 := H.continuous1
  have h2 := H.c2
  have p0 := continuous_part a j
  have p1 := continuous_part1 a j
  have p2 := continuous_part2 a j
  have e : bandFn2 a σ M j = fun η => (part2 a j η : ℂ) • M (σ + η * I) +
      (2 * (part1 a j η : ℂ)) • (I • deriv M (σ + η * I)) -
      (part a j η : ℂ) • deriv (deriv M) (σ + η * I) := rfl
  rw [e]
  refine ((Continuous.smul ?_ h0).add (Continuous.smul ?_ (h1.const_smul I))).sub
    (Continuous.smul ?_ h2)
  · exact continuous_ofReal.comp p2
  · exact continuous_const.mul (continuous_ofReal.comp p1)
  · exact continuous_ofReal.comp p0

lemma bandFn_eq_zero {a : ℝ} (ha : 0 < a) (σ : ℝ) (M : ℂ → E) {j : ℕ} {η : ℝ}
    (h : 2 * rad a j < |η|) : bandFn a σ M j η = 0 := by
  simp [bandFn, part_eq_zero_of_gt ha h]

lemma bandFn1_eq_zero {a : ℝ} (ha : 0 < a) (σ : ℝ) (M : ℂ → E) {j : ℕ} {η : ℝ}
    (h : 2 * rad a j < |η|) : bandFn1 a σ M j η = 0 := by
  simp [bandFn1, part_eq_zero_of_gt ha h, part1_eq_zero_of_gt ha h]

lemma LineHyp.norm_bandFn_le (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    (j : ℕ) (η : ℝ) : ‖bandFn a σ M j η‖ ≤ B j := by
  have := smul_bound (x := M (σ + η * I)) (abs_part_le_one ha j η)
    (fun h => H.b0 j η (mem_band_of_part_ne_zero ha h)) zero_le_one (hB j)
  rw [one_mul] at this
  exact this

lemma LineHyp.norm_bandFn2_le (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j, 0 < L j) (hLR : ∀ j, L j ≤ rad a j)
    {C1 C2 : ℝ} (hC1 : ∀ x, |chi1 x| ≤ C1) (hC2 : ∀ x, |chi2 x| ≤ C2) (j : ℕ) (η : ℝ) :
    ‖bandFn2 a σ M j η‖ ≤ (5 * C2 + 6 * C1 + 1) * B j / L j ^ 2 := by
  have hR := rad_pos ha j
  have hLj := hL j
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hC2 0)
  have hD := hB j
  have p1 : |part1 a j η| ≤ 3 * C1 / L j :=
    (abs_part1_le ha hC1 j η).trans (div_le_div_of_nonneg_left (by positivity) hLj (hLR j))
  have p2 : |part2 a j η| ≤ 5 * C2 / L j ^ 2 :=
    (abs_part2_le ha hC2 j η).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hLj.le (hLR j) 2))
  have t1 := smul_bound (x := M (σ + η * I)) p2
    (fun h => H.b0 j η (mem_band_of_part2_ne_zero ha h)) (by positivity) hD
  have t2 := smul_bound (x := I • deriv M (σ + η * I)) (B2 := B j / L j) p1
    (fun h => by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact H.b1 j η (mem_band_of_part1_ne_zero ha h)) (by positivity) (by positivity)
  have t3 := smul_bound (x := deriv (deriv M) (σ + η * I)) (abs_part_le_one ha j η)
    (fun h => H.b2 j η (mem_band_of_part_ne_zero ha h)) zero_le_one (by positivity)
  unfold bandFn2
  have e2 : ((2 * part1 a j η : ℝ) : ℂ) = 2 * (part1 a j η : ℂ) := by norm_cast
  have t2' : ‖(2 * part1 a j η : ℂ) • (I • deriv M (σ + η * I))‖ ≤
      2 * (3 * C1 / L j * (B j / L j)) := by
    rw [← e2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at t2
    linarith
  calc ‖(part2 a j η : ℂ) • M (σ + η * I) + (2 * part1 a j η : ℂ) • (I • deriv M (σ + η * I)) -
        (part a j η : ℂ) • deriv (deriv M) (σ + η * I)‖
      ≤ ‖(part2 a j η : ℂ) • M (σ + η * I)‖ +
          ‖(2 * part1 a j η : ℂ) • (I • deriv M (σ + η * I))‖ +
          ‖(part a j η : ℂ) • deriv (deriv M) (σ + η * I)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 5 * C2 / L j ^ 2 * B j + 2 * (3 * C1 / L j * (B j / L j)) +
          1 * (B j / L j ^ 2) := add_le_add (add_le_add t1 t2') t3
    _ = (5 * C2 + 6 * C1 + 1) * B j / L j ^ 2 := by field_simp; ring

/-- **Integration by parts against `e^{iηt}`.** -/
lemma ibp_exp {f f' : ℝ → E} {L t : ℝ} (ht : t ≠ 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (h1 : f L = 0) (h2 : f (-L) = 0) :
    ∫ η in -L..L, Complex.exp (η * t * I) • f η =
      -((t * I : ℂ)⁻¹ • ∫ η in -L..L, Complex.exp (η * t * I) • f' η) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have htI : (t * I : ℂ) ≠ 0 := mul_ne_zero ht' I_ne_zero
  set u : ℝ → ℂ := fun η => (t * I : ℂ)⁻¹ * Complex.exp (η * t * I) with hu_def
  have hu : ∀ η : ℝ, HasDerivAt u (Complex.exp (η * t * I)) η := by
    intro η
    have h0 : HasDerivAt (fun η : ℝ => (η : ℂ) * t * I) (t * I) η := by
      have := ((hasDerivAt_id η).ofReal_comp.mul_const (t : ℂ)).mul_const I
      simpa using this
    have := (h0.cexp).const_mul (t * I : ℂ)⁻¹
    convert this using 1
    field_simp
  have hcu : Continuous fun η : ℝ => Complex.exp (η * t * I) := by fun_prop
  have key := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (a := -L) (b := L)
    (fun x _ => (hu x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => hu x) (fun x _ => hf x) (hcu.intervalIntegrable _ _) (hf'.intervalIntegrable _ _)
  rw [h1, h2, smul_zero, smul_zero, sub_zero, zero_sub] at key
  have e : ∫ η in -L..L, u η • f' η =
      (t * I : ℂ)⁻¹ • ∫ η in -L..L, Complex.exp (η * t * I) • f' η := by
    rw [← intervalIntegral.integral_smul]
    congr 1; ext η; simp only [hu_def, mul_smul]
  rw [e] at key
  rw [key, neg_neg]

lemma integrable_profile {R : ℝ} (hR : 0 < R) :
    Integrable (fun t : ℝ => R / (1 + (R * t) ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' hR.ne').const_mul R
  refine h.congr (Eventually.of_forall fun t => ?_)
  show R * (1 + (R * t) ^ 2)⁻¹ = R / (1 + (R * t) ^ 2)
  rw [div_eq_mul_inv]

lemma integral_profile {R : ℝ} (hR : 0 < R) : ∫ t : ℝ, R / (1 + (R * t) ^ 2) = π := by
  have h := Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) R
  have e : (fun t : ℝ => R / (1 + (R * t) ^ 2)) = fun t => R * (1 + (R * t) ^ 2)⁻¹ := by
    ext t; rw [div_eq_mul_inv]
  rw [e, integral_const_mul, h, integral_univ_inv_one_add_sq, abs_inv, abs_of_pos hR,
    smul_eq_mul]
  field_simp

lemma profile_sup {R t : ℝ} (hR : 0 < R) : |t| * (R / (1 + (R * t) ^ 2)) ≤ 1 / 2 := by
  have h := band_profile_sup R t
  rw [abs_mul, abs_of_pos hR] at h
  calc |t| * (R / (1 + (R * t) ^ 2)) = R * |t| / (1 + (R * t) ^ 2) := by ring
    _ ≤ 1 / 2 := h

/-- **The band estimate** (equation `v3:scaled-band` with `n = 2`):
`‖G_j(t)‖ ≤ C_χB_jR_j/(1 + (L_jt)²)` (two integrations by parts; the cutoff derivatives cost
`R_j^{-1} ≤ L_j^{-1}`). -/
theorem LineHyp.bandInv_bound (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j, 0 < L j) (hLR : ∀ j, L j ≤ rad a j)
    {C1 C2 : ℝ} (hC1 : ∀ x, |chi1 x| ≤ C1) (hC2 : ∀ x, |chi2 x| ≤ C2) (j : ℕ) (t : ℝ) :
    ‖bandInv a σ M j t‖ ≤
      6 * (5 * C2 + 6 * C1 + 1) / π * B j * (rad a j / (1 + (L j * t) ^ 2)) := by
  set R := rad a j with hRdef
  have hR : 0 < R := rad_pos ha j
  have hLj := hL j
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hC2 0)
  set K0 := 5 * C2 + 6 * C1 + 1 with hK0
  have hK01 : 1 ≤ K0 := by rw [hK0]; linarith
  have hD := hB j
  set X := (2 * π)⁻¹ * (6 * K0 * B j * R) with hX
  have hpi : 0 < π := Real.pi_pos
  have hcoef : ‖(((2 * π : ℝ) : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp : ∀ η : ℝ, ‖Complex.exp (η * t * I)‖ = 1 := fun η => by
    rw [Complex.norm_exp]; simp
  have hend1 : bandFn a σ M j (3 * R) = 0 :=
    bandFn_eq_zero ha σ M (by rw [abs_of_pos (by positivity)]; linarith)
  have hend2 : bandFn a σ M j (-(3 * R)) = 0 :=
    bandFn_eq_zero ha σ M (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hend1' : bandFn1 a σ M j (3 * R) = 0 :=
    bandFn1_eq_zero ha σ M (by rw [abs_of_pos (by positivity)]; linarith)
  have hend2' : bandFn1 a σ M j (-(3 * R)) = 0 :=
    bandFn1_eq_zero ha σ M (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  -- the undifferentiated bound
  have hI0 : ‖∫ η in -(3 * R)..(3 * R), Complex.exp (η * t * I) • bandFn a σ M j η‖ ≤
      B j * |3 * R - -(3 * R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro η _
    rw [norm_smul, hexp, one_mul]
    exact H.norm_bandFn_le ha hB j η
  have h1 : ‖bandInv a σ M j t‖ ≤ X := by
    unfold bandInv
    rw [norm_smul, hcoef, ← hRdef]
    have e : |3 * R - -(3 * R)| = 6 * R := by rw [abs_of_pos (by linarith)]; ring
    rw [e] at hI0
    rw [hX]
    have : 6 * R * B j ≤ 6 * K0 * B j * R := by
      nlinarith [mul_nonneg hR.le hD]
    calc (2 * π)⁻¹ * ‖∫ η in -(3 * R)..(3 * R), Complex.exp (η * t * I) • bandFn a σ M j η‖
        ≤ (2 * π)⁻¹ * (B j * (6 * R)) :=
          mul_le_mul_of_nonneg_left hI0 (by positivity)
      _ ≤ (2 * π)⁻¹ * (6 * K0 * B j * R) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the twice-differentiated bound
  have h2 : (L j * t) ^ 2 * ‖bandInv a σ M j t‖ ≤ X := by
    by_cases ht : t = 0
    · rw [ht, mul_zero]
      have hX0 : 0 ≤ X := mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by linarith) hD) hR.le)
      simpa using hX0
    have hibp1 := ibp_exp (L := 3 * R) ht (fun x => hasDerivAt_bandFn j (H.d0 x))
      (H.continuous_bandFn1 j) hend1 hend2
    have hibp2 := ibp_exp (L := 3 * R) ht (fun x => hasDerivAt_bandFn1 j (H.d0 x) (H.d1 x))
      (H.continuous_bandFn2 j) hend1' hend2'
    rw [hibp2, smul_neg, neg_neg, smul_smul] at hibp1
    have hI2 : ‖∫ η in -(3 * R)..(3 * R), Complex.exp (η * t * I) • bandFn2 a σ M j η‖ ≤
        K0 * B j / L j ^ 2 * |3 * R - -(3 * R)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro η _
      rw [norm_smul, hexp, one_mul]
      exact H.norm_bandFn2_le ha hB hL hLR hC1 hC2 j η
    have e : |3 * R - -(3 * R)| = 6 * R := by rw [abs_of_pos (by linarith)]; ring
    rw [e] at hI2
    have htI : ‖((t * I : ℂ)⁻¹ * (t * I : ℂ)⁻¹)‖ = (t ^ 2)⁻¹ := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, ← mul_inv, ← sq, sq_abs]
    unfold bandInv
    rw [norm_smul, hcoef, ← hRdef, hibp1, norm_smul, htI]
    set N := ‖∫ η in -(3 * R)..(3 * R), Complex.exp (η * t * I) • bandFn2 a σ M j η‖ with hN
    have ht2 : 0 < t ^ 2 := by positivity
    have hN' : N ≤ K0 * B j / L j ^ 2 * (6 * R) := hI2
    have e1 : (L j * t) ^ 2 * ((2 * π)⁻¹ * ((t ^ 2)⁻¹ * N)) = (2 * π)⁻¹ * (L j ^ 2 * N) := by
      field_simp
    rw [e1]
    calc (2 * π)⁻¹ * (L j ^ 2 * N) ≤
          (2 * π)⁻¹ * (L j ^ 2 * (K0 * B j / L j ^ 2 * (6 * R))) := by
          gcongr
      _ = X := by rw [hX]; field_simp
  have hb := band_pointwise (g := ‖bandInv a σ M j t‖) (X := X) (R := L j) (t := t)
    (by rw [abs_norm]; exact h1) (by rw [abs_norm]; exact h2)
  rw [abs_norm] at hb
  calc ‖bandInv a σ M j t‖ ≤ 2 * X / (1 + (L j * t) ^ 2) := hb
    _ = 6 * K0 / π * B j * (R / (1 + (L j * t) ^ 2)) := by
        rw [hX]; field_simp

end Band

/-! ### Series of integrable functions -/

section TsumInt

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- A series of integrable functions with summable `L¹` norms is integrable. -/
theorem integrable_tsum_of_summable {G : ℕ → α → F} (hG : ∀ i, Integrable (G i) μ)
    (hs : Summable fun i => ∫ x, ‖G i x‖ ∂μ) : Integrable (fun x => ∑' i, G i x) μ := by
  have hmeas : ∀ i, AEStronglyMeasurable (G i) μ := fun i => (hG i).1
  have hm' : ∀ i, AEMeasurable (fun x => ‖G i x‖ₑ) μ := fun i => (hmeas i).eNorm
  have hlin : ∀ i, ∫⁻ x, ‖G i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖G i x‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hG i)).symm
  have hfin : ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm']
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x ∂μ, Summable fun i => ‖G i x‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm') hfin] with x hx
    have h1 : ∑' i, ((‖G i x‖₊ : NNReal) : ENNReal) ≠ ⊤ := by
      simpa [eNorm_eq_nnNorm] using hx.ne
    have h2 := ENNReal.tsum_coe_ne_top_iff_summable.mp h1
    exact (NNReal.summable_coe.mpr h2)
  have hmeasT : AEStronglyMeasurable (fun x => ∑' i, G i x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x => ∑ i ∈ Finset.range N, G i x) (fun N => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => hmeas i
    · filter_upwards [hae] with x hx
      exact (Summable.of_norm hx).hasSum.tendsto_sum_nat
  refine ⟨hmeasT, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc ∫⁻ x, ‖∑' i, G i x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hae] with x hx
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖∑' i, G i x‖ ≤ ENNReal.ofReal (∑' i, ‖G i x‖) :=
              ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hx)
          _ = ∑' i, ENNReal.ofReal ‖G i x‖ :=
              ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) hx
          _ = ∑' i, ‖G i x‖ₑ := by simp_rw [ofReal_norm]
    _ < ⊤ := lt_top_iff_ne_top.mpr hfin

/-- `∫‖∑G_i‖ ≤ ∑∫‖G_i‖`. -/
theorem integral_norm_tsum_le {G : ℕ → α → F} (hG : ∀ i, Integrable (G i) μ)
    (hs : Summable fun i => ∫ x, ‖G i x‖ ∂μ) :
    ∫ x, ‖∑' i, G i x‖ ∂μ ≤ ∑' i, ∫ x, ‖G i x‖ ∂μ := by
  have hGn : ∀ i, Integrable (fun x => ‖G i x‖) μ := fun i => (hG i).norm
  have hs' : Summable fun i => ∫ x, ‖‖G i x‖‖ ∂μ := by simpa using hs
  have hint := integrable_tsum_of_summable hGn hs'
  rw [integral_tsum_of_summable_integral_norm hGn hs']
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hint
  have hlin : ∀ i, ∫⁻ x, ‖G i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖G i x‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hG i)).symm
  have hm' : ∀ i, AEMeasurable (fun x => ‖G i x‖ₑ) μ := fun i => (hG i).1.eNorm
  have hfin : ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm']
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm') hfin] with x hx
  have h1 : ∑' i, ((‖G i x‖₊ : NNReal) : ENNReal) ≠ ⊤ := by
    simpa [eNorm_eq_nnNorm] using hx.ne
  have h2 := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h1)
  exact norm_tsum_le_tsum_norm h2

end TsumInt

/-! ### The line kernels `K_σ = ∑_jG_j` -/

section Kline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a σ : ℝ} {M : ℂ → E} {B L : ℕ → ℝ}

/-- The line kernel `K_σ(t) = ∑_jG_j(t)`. -/
def Kline (a σ : ℝ) (M : ℂ → E) (t : ℝ) : E := ∑' j, bandInv a σ M j t

/-- The constant `C_χ = 6(5C₂ + 6C₁ + 1)/π`. -/
def cchi (C1 C2 : ℝ) : ℝ := 6 * (5 * C2 + 6 * C1 + 1) / π

lemma cchi_pos {C1 C2 : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) : 0 < cchi C1 C2 := by
  unfold cchi; have := Real.pi_pos; positivity

lemma LineHyp.continuous_bandInv (H : LineHyp a σ M B L) (j : ℕ) :
    Continuous (bandInv a σ M j) := by
  unfold bandInv
  apply Continuous.const_smul
  have hc := H.continuous_bandFn j
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  show Continuous fun p : ℝ × ℝ => Complex.exp (p.2 * p.1 * I) • bandFn a σ M j p.2
  exact (Complex.continuous_exp.comp (by fun_prop)).smul (hc.comp continuous_snd)

/-- The band weight `W_j = B_jR_j/L_j` (`= DA_j` for `B_j = DA_j`, `L_j = R_j`). -/
def bandWeight (a : ℝ) (B L : ℕ → ℝ) (j : ℕ) : ℝ := B j * (rad a j / L j)

omit [CompleteSpace E] in
lemma bandWeight_nonneg {a : ℝ} (ha : 0 < a) {B L : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j, 0 < L j) (j : ℕ) : 0 ≤ bandWeight a B L j := by
  unfold bandWeight; have := hL j; have := rad_pos ha j; have := hB j; positivity

variable (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j) (hL : ∀ j, 0 < L j)
  (hLR : ∀ j, L j ≤ rad a j)
  {C1 C2 : ℝ} (hC1 : ∀ x, |chi1 x| ≤ C1) (hC2 : ∀ x, |chi2 x| ≤ C2)

include H ha hB hL hLR hC1 hC2

lemma LineHyp.bandInv_bound' (j : ℕ) (t : ℝ) :
    ‖bandInv a σ M j t‖ ≤ cchi C1 C2 * bandWeight a B L j * (L j / (1 + (L j * t) ^ 2)) := by
  have h := H.bandInv_bound ha hB hL hLR hC1 hC2 j t
  have hLj := hL j
  have e : 6 * (5 * C2 + 6 * C1 + 1) / π * B j * (rad a j / (1 + (L j * t) ^ 2)) =
      cchi C1 C2 * bandWeight a B L j * (L j / (1 + (L j * t) ^ 2)) := by
    unfold cchi bandWeight; field_simp
  rw [← e]; exact h

lemma LineHyp.integrable_bandInv (j : ℕ) : Integrable (bandInv a σ M j) := by
  refine ((integrable_profile (hL j)).const_mul (cchi C1 C2 * bandWeight a B L j)).mono'
    (H.continuous_bandInv j).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  exact H.bandInv_bound' ha hB hL hLR hC1 hC2 j t

lemma LineHyp.integral_norm_bandInv_le (j : ℕ) :
    ∫ t, ‖bandInv a σ M j t‖ ≤ cchi C1 C2 * π * bandWeight a B L j := by
  have hint := (integrable_profile (hL j)).const_mul (cchi C1 C2 * bandWeight a B L j)
  calc ∫ t, ‖bandInv a σ M j t‖
      ≤ ∫ t, cchi C1 C2 * bandWeight a B L j * (L j / (1 + (L j * t) ^ 2)) :=
        integral_mono (H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm hint
          (fun t => H.bandInv_bound' ha hB hL hLR hC1 hC2 j t)
    _ = cchi C1 C2 * π * bandWeight a B L j := by
        rw [integral_const_mul, integral_profile (hL j)]; ring

lemma LineHyp.summable_integral_norm (hW : Summable (bandWeight a B L)) :
    Summable fun j => ∫ t, ‖bandInv a σ M j t‖ := by
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
    (fun j => H.integral_norm_bandInv_le ha hB hL hLR hC1 hC2 j) ?_
  exact hW.mul_left (cchi C1 C2 * π)

lemma LineHyp.integrable_Kline (hW : Summable (bandWeight a B L)) : Integrable (Kline a σ M) :=
  integrable_tsum_of_summable (H.integrable_bandInv ha hB hL hLR hC1 hC2)
    (H.summable_integral_norm ha hB hL hLR hC1 hC2 hW)

lemma LineHyp.integral_norm_Kline_le (hW : Summable (bandWeight a B L)) :
    ∫ t, ‖Kline a σ M t‖ ≤ cchi C1 C2 * π * ∑' j, bandWeight a B L j := by
  have h := integral_norm_tsum_le (H.integrable_bandInv ha hB hL hLR hC1 hC2)
    (H.summable_integral_norm ha hB hL hLR hC1 hC2 hW)
  refine h.trans ?_
  have hs := H.summable_integral_norm ha hB hL hLR hC1 hC2 hW
  have hs2 : Summable fun j => cchi C1 C2 * π * bandWeight a B L j := hW.mul_left _
  calc ∑' j, ∫ t, ‖bandInv a σ M j t‖ ≤ ∑' j, cchi C1 C2 * π * bandWeight a B L j :=
        Summable.tsum_le_tsum (fun j => H.integral_norm_bandInv_le ha hB hL hLR hC1 hC2 j) hs hs2
    _ = cchi C1 C2 * π * ∑' j, bandWeight a B L j := by rw [tsum_mul_left]

lemma LineHyp.norm_bandInv_le_inv (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖bandInv a σ M j t‖ ≤ cchi C1 C2 * bandWeight a B L j / (2 * |t|) := by
  have htp : 0 < |t| := abs_pos.mpr ht
  have hb := H.bandInv_bound' ha hB hL hLR hC1 hC2 j t
  have hp := profile_sup (R := L j) (t := t) (hL j)
  have hc := cchi_pos ((abs_nonneg _).trans (hC1 0)) ((abs_nonneg _).trans (hC2 0))
  have hW0 : 0 ≤ bandWeight a B L j := bandWeight_nonneg ha hB hL j
  have hq : L j / (1 + (L j * t) ^ 2) ≤ 1 / (2 * |t|) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  calc ‖bandInv a σ M j t‖ ≤ cchi C1 C2 * bandWeight a B L j * (L j / (1 + (L j * t) ^ 2)) := hb
    _ ≤ cchi C1 C2 * bandWeight a B L j * (1 / (2 * |t|)) := by gcongr
    _ = cchi C1 C2 * bandWeight a B L j / (2 * |t|) := by ring

lemma LineHyp.summable_norm_bandInv (hW : Summable (bandWeight a B L)) {t : ℝ} (ht : t ≠ 0) :
    Summable fun j => ‖bandInv a σ M j t‖ :=
  Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => H.norm_bandInv_le_inv ha hB hL hLR hC1 hC2 j ht)
    ((hW.mul_left (cchi C1 C2)).div_const _)

/-- **The pointwise bound** `|t|‖K_σ(t)‖ ≤ C_χ∑W_j/2`. -/
lemma LineHyp.Kline_pointwise (hW : Summable (bandWeight a B L)) {t : ℝ} (ht : t ≠ 0) :
    |t| * ‖Kline a σ M t‖ ≤ cchi C1 C2 * (∑' j, bandWeight a B L j) / 2 := by
  have htp : 0 < |t| := abs_pos.mpr ht
  have hs := H.summable_norm_bandInv ha hB hL hLR hC1 hC2 hW ht
  have hs2 : Summable fun j => cchi C1 C2 * bandWeight a B L j / (2 * |t|) :=
    (hW.mul_left (cchi C1 C2)).div_const _
  have h1 : ‖Kline a σ M t‖ ≤ ∑' j, cchi C1 C2 * bandWeight a B L j / (2 * |t|) :=
    (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun j => H.norm_bandInv_le_inv ha hB hL hLR hC1 hC2 j ht) hs hs2)
  rw [tsum_div_const, tsum_mul_left] at h1
  calc |t| * ‖Kline a σ M t‖ ≤ |t| * ((cchi C1 C2 * ∑' j, bandWeight a B L j) / (2 * |t|)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = cchi C1 C2 * (∑' j, bandWeight a B L j) / 2 := by field_simp

end Kline

/-! ### The Laplace transforms of the band inverses (Fubini) -/

section Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a σ : ℝ} {M : ℂ → E} {B L : ℕ → ℝ}

lemma bandInv_smul_eq {a : ℝ} (ha : 0 < a) (σ : ℝ) (M : ℂ → E) (j : ℕ) (c : ℂ) (t : ℝ) :
    c • bandInv a σ M j t = ((2 * π : ℝ) : ℂ)⁻¹ •
      ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j),
        (c * Complex.exp (η * t * I)) • bandFn a σ M j η := by
  unfold bandInv
  have hR := rad_pos ha j
  rw [smul_comm, intervalIntegral.integral_of_le (by linarith), ← integral_smul]
  congr 2; ext η; rw [mul_smul]

lemma norm_cexp_neg_mul (z : ℂ) (t : ℝ) : ‖Complex.exp (-(z * t))‖ = Real.exp (-z.re * t) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma norm_cexp_mul (z : ℂ) (t : ℝ) : ‖Complex.exp (z * t)‖ = Real.exp (z.re * t) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma norm_cexp_I (η t : ℝ) : ‖Complex.exp (η * t * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- **Laplace transform of a band inverse on `t > 0`**:
`∫_0^∞e^{-zt}G_j(t)dt = (2π)⁻¹∫(z - iη)⁻¹f_j(η)dη` (`Re z > 0`). -/
theorem LineHyp.band_laplace_pos (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) • bandInv a σ M j t =
      ((2 * π : ℝ) : ℂ)⁻¹ • ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j),
        (z - η * I)⁻¹ • bandFn a σ M j η := by
  simp_rw [bandInv_smul_eq ha σ M j]
  rw [integral_smul]
  congr 1
  have hcont : Continuous (Function.uncurry fun (t : ℝ) (η : ℝ) =>
      (Complex.exp (-(z * t)) * Complex.exp (η * t * I)) • bandFn a σ M j η) := by
    have hc := H.continuous_bandFn j
    show Continuous fun p : ℝ × ℝ =>
      (Complex.exp (-(z * p.1)) * Complex.exp (p.2 * p.1 * I)) • bandFn a σ M j p.2
    exact ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (by fun_prop))).smul (hc.comp continuous_snd)
  have hbound : Integrable (fun p : ℝ × ℝ => Real.exp (-z.re * p.1) * B j)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-(3 * rad a j)) (3 * rad a j)))) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod (integrable_const (B j))
  have hint : Integrable (Function.uncurry fun (t : ℝ) (η : ℝ) =>
      (Complex.exp (-(z * t)) * Complex.exp (η * t * I)) • bandFn a σ M j η)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (-(3 * rad a j)) (3 * rad a j)))) := by
    refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖(Complex.exp (-(z * p.1)) * Complex.exp (p.2 * p.1 * I)) • bandFn a σ M j p.2‖ ≤ _
    rw [norm_smul, norm_mul, norm_cexp_neg_mul, norm_cexp_I, mul_one]
    exact mul_le_mul_of_nonneg_left (H.norm_bandFn_le ha hB j p.2) (Real.exp_pos _).le
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc (fun η _ => ?_)
  show ∫ t in Ioi (0 : ℝ), (Complex.exp (-(z * t)) * Complex.exp (η * t * I)) •
    bandFn a σ M j η = (z - η * I)⁻¹ • bandFn a σ M j η
  rw [integral_smul_const]
  congr 1
  have e : ∀ t : ℝ, Complex.exp (-(z * t)) * Complex.exp (η * t * I) =
      Complex.exp (-(z - η * I) * t) := by
    intro t; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  have hre : (-(z - η * I)).re < 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div_neg_eq, one_div]

/-- **Laplace transform of a band inverse on `t < 0`**:
`∫_{-∞}^0e^{zt}G_j(t)dt = (2π)⁻¹∫(z + iη)⁻¹f_j(η)dη` (`Re z > 0`). -/
theorem LineHyp.band_laplace_neg (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ∫ t in Iic (0 : ℝ), Complex.exp (z * t) • bandInv a σ M j t =
      ((2 * π : ℝ) : ℂ)⁻¹ • ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j),
        (z + η * I)⁻¹ • bandFn a σ M j η := by
  simp_rw [bandInv_smul_eq ha σ M j]
  rw [integral_smul]
  congr 1
  have hcont : Continuous (Function.uncurry fun (t : ℝ) (η : ℝ) =>
      (Complex.exp (z * t) * Complex.exp (η * t * I)) • bandFn a σ M j η) := by
    have hc := H.continuous_bandFn j
    show Continuous fun p : ℝ × ℝ =>
      (Complex.exp (z * p.1) * Complex.exp (p.2 * p.1 * I)) • bandFn a σ M j p.2
    exact ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (by fun_prop))).smul (hc.comp continuous_snd)
  have hbound : Integrable (fun p : ℝ × ℝ => Real.exp (z.re * p.1) * B j)
      ((volume.restrict (Iic (0 : ℝ))).prod (volume.restrict (Ioc (-(3 * rad a j)) (3 * rad a j)))) :=
    (integrableOn_exp_mul_Iic hz 0).mul_prod (integrable_const (B j))
  have hint : Integrable (Function.uncurry fun (t : ℝ) (η : ℝ) =>
      (Complex.exp (z * t) * Complex.exp (η * t * I)) • bandFn a σ M j η)
      ((volume.restrict (Iic (0 : ℝ))).prod
        (volume.restrict (Ioc (-(3 * rad a j)) (3 * rad a j)))) := by
    refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖(Complex.exp (z * p.1) * Complex.exp (p.2 * p.1 * I)) • bandFn a σ M j p.2‖ ≤ _
    rw [norm_smul, norm_mul, norm_cexp_mul, norm_cexp_I, mul_one]
    exact mul_le_mul_of_nonneg_left (H.norm_bandFn_le ha hB j p.2) (Real.exp_pos _).le
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc (fun η _ => ?_)
  show ∫ t in Iic (0 : ℝ), (Complex.exp (z * t) * Complex.exp (η * t * I)) •
    bandFn a σ M j η = (z + η * I)⁻¹ • bandFn a σ M j η
  rw [integral_smul_const]
  congr 1
  have e : ∀ t : ℝ, Complex.exp (z * t) * Complex.exp (η * t * I) =
      Complex.exp ((z + η * I) * t) := by
    intro t; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  have hre : 0 < (z + η * I).re := by simp; linarith
  rw [integral_exp_mul_complex_Iic hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]

end Laplace

/-! ### Summation over the bands -/

lemma band_subset_Icc {a : ℝ} (ha : 0 < a) (j : ℕ) :
    band a j ⊆ Icc (-(2 * rad a j)) (2 * rad a j) := fun η hη => by
  have h := band_subset j hη
  simp only [mem_ofPred_eq] at h
  exact ⟨by linarith [neg_abs_le η], by linarith [le_abs_self η]⟩

lemma isClosed_band (a : ℝ) (j : ℕ) : IsClosed (band a j) := by
  cases j with
  | zero => exact isClosed_le continuous_abs continuous_const
  | succ j =>
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)

lemma isCompact_band {a : ℝ} (ha : 0 < a) (j : ℕ) : IsCompact (band a j) :=
  isCompact_Icc.of_isClosed_subset (isClosed_band a j) (band_subset_Icc ha j)

lemma iUnion_band {a : ℝ} (ha : 0 < a) : (⋃ j, band a j) = univ :=
  eq_univ_of_forall fun η => mem_iUnion.2 (exists_mem_band ha η)

lemma eventually_chi_cutoff {a : ℝ} (ha : 0 < a) (η : ℝ) :
    ∀ᶠ N in atTop, chi (η / rad a N) = 1 := by
  have ht : Tendsto (fun N => rad a N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ha
  filter_upwards [ht.eventually_ge_atTop |η|] with N hN
  apply chi_eq_one
  rw [abs_div_rad ha, div_le_one (rad_pos ha N)]
  exact hN

lemma norm_inv_le_aux {z w : ℂ} (hz : z.re ≠ 0) (hre : w.re = z.re) {η : ℝ}
    (hη : |η| ≤ ‖z‖ + ‖w‖) : ‖w⁻¹‖ ≤ (1 + (1 + ‖z‖) / |z.re|) / (1 + |η|) := by
  have hr : 0 < |z.re| := abs_pos.mpr hz
  have hw : |z.re| ≤ ‖w‖ := by rw [← hre]; exact Complex.abs_re_le_norm w
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hr hw
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hwpos (by positivity), one_mul]
  have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) / |z.re| * ‖w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  nlinarith

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a σ : ℝ} {M : ℂ → E} {B L : ℕ → ℝ}

/-- **`‖M(σ + iη)‖/(1 + |η|)` is integrable** (the band bounds, summed over the bands). -/
theorem LineHyp.integrable_weighted (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j)
    (hBs : Summable B) :
    Integrable (fun η : ℝ => ‖M (σ + η * I)‖ / (1 + |η|)) := by
  have hcont : Continuous (fun η : ℝ => ‖M (σ + η * I)‖ / (1 + |η|)) :=
    H.continuous0.norm.div (continuous_const.add continuous_abs) (fun η => by positivity)
  have hon : ∀ j, IntegrableOn (fun η : ℝ => ‖M (σ + η * I)‖ / (1 + |η|)) (band a j) :=
    fun j => hcont.continuousOn.integrableOn_compact (isCompact_band ha j)
  have hle : ∀ j, ∫ η in band a j, ‖‖M (σ + η * I)‖ / (1 + |η|)‖ ≤ (4 * a + 8) * B j := by
    intro j
    have hR := rad_pos ha j
    have hDA : 0 ≤ B j := hB j
    have hvol : volume.real (band a j) ≤ 4 * rad a j := by
      calc volume.real (band a j) ≤ volume.real (Icc (-(2 * rad a j)) (2 * rad a j)) :=
            measureReal_mono (band_subset_Icc ha j) measure_Icc_lt_top.ne
        _ = 4 * rad a j := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hfin : volume (band a j) < ⊤ := (isCompact_band ha j).measure_lt_top
    have hnn : 0 ≤ ∫ η in band a j, ‖‖M (σ + η * I)‖ / (1 + |η|)‖ :=
      integral_nonneg fun η => norm_nonneg _
    cases j with
    | zero =>
      have hC : ∀ η ∈ band a 0, ‖‖‖M (σ + η * I)‖ / (1 + |η|)‖‖ ≤ B 0 := by
        intro η hη
        rw [norm_norm, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        have := H.b0 0 η hη
        nlinarith [abs_nonneg η]
      have h := norm_setIntegral_le_of_norm_le_const hfin hC
      rw [Real.norm_of_nonneg hnn] at h
      rw [rad_zero] at hvol
      calc _ ≤ B 0 * volume.real (band a 0) := h
        _ ≤ B 0 * (4 * a) := mul_le_mul_of_nonneg_left hvol hDA
        _ ≤ (4 * a + 8) * B 0 := by nlinarith
    | succ j =>
      have hRj := rad_pos ha j
      have hC : ∀ η ∈ band a (j + 1), ‖‖‖M (σ + η * I)‖ / (1 + |η|)‖‖ ≤
          B (j + 1) / rad a j := by
        intro η hη
        rw [norm_norm, Real.norm_of_nonneg (by positivity)]
        have h1 := H.b0 (j + 1) η hη
        have h2 : rad a j ≤ 1 + |η| := by have := hη.1; linarith
        calc ‖M (σ + η * I)‖ / (1 + |η|) ≤ B (j + 1) / (1 + |η|) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ B (j + 1) / rad a j :=
              div_le_div_of_nonneg_left (hB _) hRj h2
      have h := norm_setIntegral_le_of_norm_le_const hfin hC
      rw [Real.norm_of_nonneg hnn] at h
      rw [rad_succ] at hvol
      calc _ ≤ B (j + 1) / rad a j * volume.real (band a (j + 1)) := h
        _ ≤ B (j + 1) / rad a j * (4 * (2 * rad a j)) :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = 8 * B (j + 1) := by field_simp; ring
        _ ≤ (4 * a + 8) * B (j + 1) := by nlinarith
  have hsum : Summable fun j => ∫ η in band a j, ‖‖M (σ + η * I)‖ / (1 + |η|)‖ :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun η => norm_nonneg _) hle
      (hBs.mul_left _)
  have h := integrableOn_iUnion_of_summable_integral_norm hon hsum
  rwa [iUnion_band ha, integrableOn_univ] at h

/-- **The resolvent-weighted line function is integrable**: `w(η)M(σ + iη)` with
`‖w(η)‖ ≤ K/(1 + |η|)`. -/
theorem LineHyp.integrable_weighted_smul (H : LineHyp a σ M B L) (ha : 0 < a)
    (hB : ∀ j, 0 ≤ B j) (hBs : Summable B) {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ}
    (hK : ∀ η, ‖w η‖ ≤ K / (1 + |η|)) :
    Integrable (fun η : ℝ => w η • M (σ + η * I)) := by
  refine ((H.integrable_weighted ha hB hBs).const_mul K).mono'
    (hw.smul H.continuous0).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
  rw [norm_smul]
  calc ‖w η‖ * ‖M (σ + η * I)‖ ≤ K / (1 + |η|) * ‖M (σ + η * I)‖ :=
        mul_le_mul_of_nonneg_right (hK η) (norm_nonneg _)
    _ = K * (‖M (σ + η * I)‖ / (1 + |η|)) := by ring

lemma LineHyp.sum_resolvent_band (H : LineHyp a σ M B L) (ha : 0 < a) {w : ℝ → ℂ}
    (hw : Continuous w) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j), w η • bandFn a σ M j η =
      ∫ η : ℝ, w η • ((chi (η / rad a N) : ℂ) • M (σ + η * I)) := by
  have hsupp : ∀ j, ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j), w η • bandFn a σ M j η =
      ∫ η, w η • bandFn a σ M j η := by
    intro j
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro η hη
    have hR := rad_pos ha j
    have h2 : 2 * rad a j < |η| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
      rcases hη with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [bandFn_eq_zero ha σ M h2, smul_zero]
  simp_rw [hsupp]
  have hint : ∀ j, Integrable (fun η => w η • bandFn a σ M j η) := by
    intro j
    apply Continuous.integrable_of_hasCompactSupport (hw.smul (H.continuous_bandFn j))
    apply HasCompactSupport.intro (isCompact_Icc (a := -(2 * rad a j)) (b := 2 * rad a j))
    intro η hη
    have hR := rad_pos ha j
    have h2 : 2 * rad a j < |η| := by
      simp only [mem_Icc, not_and_or, not_le] at hη
      rcases hη with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    show w η • bandFn a σ M j η = 0
    rw [bandFn_eq_zero ha σ M h2, smul_zero]
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  congr 1; ext η
  rw [← Finset.smul_sum]
  congr 1
  unfold bandFn
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_part]

/-- The dyadic cutoffs converge under the integral (dominated convergence). -/
lemma LineHyp.tendsto_cutoff_integral (H : LineHyp a σ M B L) (ha : 0 < a) {w : ℝ → ℂ}
    (hw : Continuous w) (hint : Integrable fun η : ℝ => w η • M (σ + η * I)) :
    Tendsto (fun N => ∫ η : ℝ, w η • ((chi (η / rad a N) : ℂ) • M (σ + η * I))) atTop
      (𝓝 (∫ η : ℝ, w η • M (σ + η * I))) := by
  apply tendsto_integral_of_dominated_convergence (fun η => ‖w η • M (σ + η * I)‖)
  · intro N
    exact (hw.smul ((continuous_ofReal.comp
      (chi_smooth.continuous.comp (continuous_id.div_const _))).smul
        H.continuous0)).aestronglyMeasurable
  · exact hint.norm
  · intro N
    filter_upwards with η
    rw [smul_comm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (chi_nonneg _)]
    have := chi_le_one (η / rad a N)
    have h0 := norm_nonneg (w η • M (σ + η * I))
    nlinarith
  · filter_upwards with η
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_chi_cutoff ha η] with N hN
    rw [hN, Complex.ofReal_one, one_smul]

variable (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j) (hL : ∀ j, 0 < L j)
  (hLR : ∀ j, L j ≤ rad a j) (hW : Summable (bandWeight a B L)) (hBs : Summable B)
  {C1 C2 : ℝ} (hC1 : ∀ x, |chi1 x| ≤ C1) (hC2 : ∀ x, |chi2 x| ≤ C2)

include H ha hB hL hLR hW hBs hC1 hC2

/-- **The Laplace transform of `K_σ` on `t > 0`**:
`∫_0^∞e^{-zt}K_σ(t)dt = (2π)⁻¹∫(z - iη)⁻¹M(σ + iη)dη`. -/
theorem LineHyp.laplace_Kline_pos {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) • Kline a σ M t =
      ((2 * π : ℝ) : ℂ)⁻¹ • ∫ η : ℝ, (z - η * I)⁻¹ • M (σ + η * I) := by
  have hzne : ∀ η : ℝ, z - η * I ≠ 0 := by
    intro η h
    have := congrArg Complex.re h
    simp at this; linarith
  have hw : Continuous fun η : ℝ => (z - η * I)⁻¹ :=
    (continuous_const.sub (by fun_prop)).inv₀ hzne
  have hK : ∀ η : ℝ, ‖(z - η * I)⁻¹‖ ≤ (1 + (1 + ‖z‖) / |z.re|) / (1 + |η|) := by
    intro η
    apply norm_inv_le_aux hz.ne' (by simp)
    have : ‖(η : ℂ) * I‖ = |η| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [← this]
    calc ‖(η : ℂ) * I‖ = ‖z - (z - η * I)‖ := by congr 1; ring
      _ ≤ ‖z‖ + ‖z - η * I‖ := norm_sub_le _ _
  have hint := H.integrable_weighted_smul ha hB hBs hw hK
  -- the band series
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set F : ℕ → ℝ → E := fun j t => Complex.exp (-(z * t)) • bandInv a σ M j t with hF
  have hFle : ∀ j, ∀ᵐ t ∂μ, ‖F j t‖ ≤ ‖bandInv a σ M j t‖ := by
    intro j
    rw [hμ, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    rw [hF, norm_smul, norm_cexp_neg_mul]
    have : Real.exp (-z.re * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mem_Ioi.mp ht])
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hFint : ∀ j, Integrable (F j) μ := by
    intro j
    refine ((H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm.restrict).mono' ?_ (hFle j)
    exact ((Complex.continuous_exp.comp (by fun_prop)).smul
      (H.continuous_bandInv j)).aestronglyMeasurable
  have hFsum : Summable fun j => ∫ t, ‖F j t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
      (fun j => ?_) (H.summable_integral_norm ha hB hL hLR hC1 hC2 hW)
    calc ∫ t, ‖F j t‖ ∂μ ≤ ∫ t, ‖bandInv a σ M j t‖ ∂μ :=
          integral_mono_ae (hFint j).norm
            (H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm.restrict (hFle j)
      _ ≤ ∫ t, ‖bandInv a σ M j t‖ :=
          setIntegral_le_integral (H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm
            (Eventually.of_forall fun t => norm_nonneg _)
  have hsum := hasSum_integral_of_summable_integral_norm hFint hFsum
  have htsum : (fun t : ℝ => ∑' j, F j t) =
      fun t : ℝ => Complex.exp (-(z * t)) • Kline a σ M t := by
    ext t; rw [hF]; unfold Kline; rw [tsum_const_smul'']
  rw [htsum] at hsum
  -- each band term
  have hterm : ∀ j, ∫ t, F j t ∂μ = ((2 * π : ℝ) : ℂ)⁻¹ •
      ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j), (z - η * I)⁻¹ • bandFn a σ M j η :=
    fun j => H.band_laplace_pos ha hB hz j
  have hlim1 := (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ∫ t, F j t ∂μ = ((2 * π : ℝ) : ℂ)⁻¹ •
      ∫ η : ℝ, (z - η * I)⁻¹ • ((chi (η / rad a N) : ℂ) • M (σ + η * I)) := by
    intro N
    simp_rw [hterm]
    rw [← Finset.smul_sum, H.sum_resolvent_band ha hw N]
  have hlim2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), ∫ t, F j t ∂μ) atTop
      (𝓝 (((2 * π : ℝ) : ℂ)⁻¹ • ∫ η : ℝ, (z - η * I)⁻¹ • M (σ + η * I))) := by
    simp_rw [hpart]
    exact (H.tendsto_cutoff_integral ha hw hint).const_smul _
  exact tendsto_nhds_unique hlim1 hlim2

/-- **The Laplace transform of `K_σ` on `t < 0`**:
`∫_{-∞}^0e^{zt}K_σ(t)dt = (2π)⁻¹∫(z + iη)⁻¹M(σ + iη)dη`. -/
theorem LineHyp.laplace_Kline_neg {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Iic (0 : ℝ), Complex.exp (z * t) • Kline a σ M t =
      ((2 * π : ℝ) : ℂ)⁻¹ • ∫ η : ℝ, (z + η * I)⁻¹ • M (σ + η * I) := by
  have hzne : ∀ η : ℝ, z + η * I ≠ 0 := by
    intro η h
    have := congrArg Complex.re h
    simp at this; linarith
  have hw : Continuous fun η : ℝ => (z + η * I)⁻¹ :=
    (continuous_const.add (by fun_prop)).inv₀ hzne
  have hK : ∀ η : ℝ, ‖(z + η * I)⁻¹‖ ≤ (1 + (1 + ‖z‖) / |z.re|) / (1 + |η|) := by
    intro η
    apply norm_inv_le_aux hz.ne' (by simp)
    have : ‖(η : ℂ) * I‖ = |η| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [← this]
    calc ‖(η : ℂ) * I‖ = ‖(z + η * I) - z‖ := by congr 1; ring
      _ ≤ ‖z + η * I‖ + ‖z‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z + η * I‖ := add_comm _ _
  have hint := H.integrable_weighted_smul ha hB hBs hw hK
  set μ := volume.restrict (Iic (0 : ℝ)) with hμ
  set F : ℕ → ℝ → E := fun j t => Complex.exp (z * t) • bandInv a σ M j t with hF
  have hFle : ∀ j, ∀ᵐ t ∂μ, ‖F j t‖ ≤ ‖bandInv a σ M j t‖ := by
    intro j
    rw [hμ, ae_restrict_iff' measurableSet_Iic]
    filter_upwards with t ht
    rw [hF, norm_smul, norm_cexp_mul]
    have : Real.exp (z.re * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mem_Iic.mp ht])
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hFint : ∀ j, Integrable (F j) μ := by
    intro j
    refine ((H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm.restrict).mono' ?_ (hFle j)
    exact ((Complex.continuous_exp.comp (by fun_prop)).smul
      (H.continuous_bandInv j)).aestronglyMeasurable
  have hFsum : Summable fun j => ∫ t, ‖F j t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
      (fun j => ?_) (H.summable_integral_norm ha hB hL hLR hC1 hC2 hW)
    calc ∫ t, ‖F j t‖ ∂μ ≤ ∫ t, ‖bandInv a σ M j t‖ ∂μ :=
          integral_mono_ae (hFint j).norm
            (H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm.restrict (hFle j)
      _ ≤ ∫ t, ‖bandInv a σ M j t‖ :=
          setIntegral_le_integral (H.integrable_bandInv ha hB hL hLR hC1 hC2 j).norm
            (Eventually.of_forall fun t => norm_nonneg _)
  have hsum := hasSum_integral_of_summable_integral_norm hFint hFsum
  have htsum : (fun t : ℝ => ∑' j, F j t) =
      fun t : ℝ => Complex.exp (z * t) • Kline a σ M t := by
    ext t; rw [hF]; unfold Kline; rw [tsum_const_smul'']
  rw [htsum] at hsum
  have hterm : ∀ j, ∫ t, F j t ∂μ = ((2 * π : ℝ) : ℂ)⁻¹ •
      ∫ η in Ioc (-(3 * rad a j)) (3 * rad a j), (z + η * I)⁻¹ • bandFn a σ M j η :=
    fun j => H.band_laplace_neg ha hB hz j
  have hlim1 := (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ∫ t, F j t ∂μ = ((2 * π : ℝ) : ℂ)⁻¹ •
      ∫ η : ℝ, (z + η * I)⁻¹ • ((chi (η / rad a N) : ℂ) • M (σ + η * I)) := by
    intro N
    simp_rw [hterm]
    rw [← Finset.smul_sum, H.sum_resolvent_band ha hw N]
  have hlim2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), ∫ t, F j t ∂μ) atTop
      (𝓝 (((2 * π : ℝ) : ℂ)⁻¹ • ∫ η : ℝ, (z + η * I)⁻¹ • M (σ + η * I))) := by
    simp_rw [hpart]
    exact (H.tendsto_cutoff_integral ha hw hint).const_smul _
  exact tendsto_nhds_unique hlim1 hlim2

end Sum

/-! ### The Cauchy formula on the strip -/

/-- `(s + iu)⁻¹ + (s - iu)⁻¹ = 2s/(s² + u²)`. -/
lemma inv_add_inv_conj {s : ℝ} (hs : s ≠ 0) (u : ℝ) :
    ((s : ℂ) + u * I)⁻¹ + ((s : ℂ) - u * I)⁻¹ = ((2 * s / (s ^ 2 + u ^ 2) : ℝ) : ℂ) := by
  have hq : s ^ 2 + u ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Complex.inv_re, Complex.normSq_apply]
    field_simp
    ring
  · rw [Complex.ofReal_im]
    simp [Complex.inv_im, Complex.normSq_apply]
    ring

lemma integral_poisson {s : ℝ} (hs : 0 < s) (ω T : ℝ) :
    ∫ y in (-T)..T, 2 * s / (s ^ 2 + (y - ω) ^ 2) =
      2 * Real.arctan ((T - ω) / s) - 2 * Real.arctan ((-T - ω) / s) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => 2 * Real.arctan ((y - ω) / s))
      (2 * s / (s ^ 2 + (y - ω) ^ 2)) y := by
    intro y
    have h := ((Real.hasDerivAt_arctan ((y - ω) / s)).comp y
      (((hasDerivAt_id y).sub_const ω).div_const s)).const_mul 2
    simp only [Function.comp_def, id] at h
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun y => (by positivity : s ^ 2 + (y - ω) ^ 2 ≠ 0))

lemma tendsto_poisson {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, 2 * s / (s ^ 2 + (y - ω) ^ 2)) atTop (𝓝 (2 * π)) := by
  simp_rw [integral_poisson hs ω]
  have h1 : Tendsto (fun T : ℝ => (T - ω) / s) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-ω) tendsto_id).atTop_div_const hs |>.congr
      (fun T => by simp [sub_eq_add_neg])
  have h2 : Tendsto (fun T : ℝ => (-T - ω) / s) atTop atBot :=
    (tendsto_atBot_add_const_right _ (-ω) tendsto_neg_atTop_atBot).atBot_div_const hs |>.congr
      (fun T => by simp [sub_eq_add_neg])
  have h3 := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have h4 := (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
  have := (h3.const_mul 2).sub (h4.const_mul 2)
  have e : 2 * (π / 2) - 2 * -(π / 2) = 2 * π := by ring
  rw [e] at this
  exact this


section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The Cauchy formula on the strip** (the identity `v3:shift-identity`): for `M` holomorphic
near `|Re z| ≤ s` and bounded there, the two line integrals with the Cauchy kernel sum to
`2πM(iω)` (rectangles `[-s, s] × [-T, T]`, `dslope M (iω)`, `T → ∞`). -/
theorem strip_cauchy {s : ℝ} (hs : 0 < s) {M : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ z : ℂ, |z.re| ≤ s → z ∈ U) (hM : DifferentiableOn ℂ M U) {B : ℝ}
    (hB : ∀ z : ℂ, |z.re| ≤ s → ‖M z‖ ≤ B) (ω : ℝ)
    (hint : Integrable fun y : ℝ => ((s : ℂ) + (y - ω) * I)⁻¹ • M (s + y * I) +
      ((s : ℂ) - (y - ω) * I)⁻¹ • M (-s + y * I)) :
    ∫ y : ℝ, (((s : ℂ) + (y - ω) * I)⁻¹ • M (s + y * I) +
      ((s : ℂ) - (y - ω) * I)⁻¹ • M (-s + y * I)) = (2 * π : ℂ) • M (ω * I) := by
  set z₀ : ℂ := ω * I with hz₀def
  set g := dslope M z₀ with hgdef
  have hz₀ : z₀ ∈ U := hsub z₀ (by simp [z₀]; linarith)
  have hg : DifferentiableOn ℂ g U := (Complex.differentiableOn_dslope (hU.mem_nhds hz₀)).2 hM
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ (by simp [z₀]; linarith))
  have hslope : ∀ w : ℂ, w ≠ z₀ → g w = (w - z₀)⁻¹ • (M w - M z₀) := by
    intro w hw
    rw [hgdef, dslope_of_ne _ hw, slope_def_module]
  -- the vertical lines
  have hvert : ∀ σ' : ℝ, σ' ≠ 0 → ∀ y : ℝ,
      g (σ' + y * I) = ((σ' : ℂ) + (y - ω) * I)⁻¹ • (M (σ' + y * I) - M z₀) := by
    intro σ' hσ' y
    have hne : (σ' : ℂ) + y * I ≠ z₀ := by
      intro h; have := congrArg Complex.re h; simp [z₀] at this; exact hσ' this
    rw [hslope _ hne]
    congr 2
    simp only [z₀]; ring
  -- the rectangle identity
  have hrect : ∀ T : ℝ, 0 < T →
      I • ((∫ y in (-T)..T, g (s + y * I)) - ∫ y in (-T)..T, g ((-s : ℝ) + y * I)) =
        (∫ x in (-s)..s, g (x + T * I)) - ∫ x in (-s)..s, g (x + (-T : ℝ) * I) := by
    intro T hT
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ⟨-s, -T⟩ ⟨s, T⟩ (hg.mono fun z hz => hsub z ?_)
    · dsimp only at h
      rw [smul_sub]
      have e : ∀ X Y Z W : E, X - Y + Z - W = 0 → Z - W = Y - X := by
        intro X Y Z W h0
        rw [← sub_eq_zero]
        rw [← h0]; abel
      exact e _ _ _ _ h
    · rw [Complex.mem_reProdIm] at hz
      have h1 := hz.1
      dsimp only at h1
      rw [Set.uIcc_of_le (by linarith)] at h1
      exact abs_le.mpr ⟨h1.1, h1.2⟩
  -- the horizontal sides
  have hhor : ∀ c δ : ℝ, 0 < δ → δ ≤ |c - ω| →
      ‖∫ x in (-s)..s, g (x + c * I)‖ ≤ 2 * B / δ * (2 * s) := by
    intro c δ hδ hc
    have hb : ∀ x ∈ Set.uIoc (-s) s, ‖g (x + c * I)‖ ≤ 2 * B / δ := by
      intro x hx
      have hx' : |x| ≤ s := by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact abs_le.mpr ⟨hx.1.le, hx.2⟩
      have hne : (x : ℂ) + c * I ≠ z₀ := by
        intro h; have := congrArg Complex.im h; simp [z₀] at this
        rw [this, sub_self, abs_zero] at hc; linarith
      rw [hslope _ hne, norm_smul, norm_inv]
      have hw : δ ≤ ‖(x : ℂ) + c * I - z₀‖ := by
        refine hc.trans ?_
        have : ((x : ℂ) + c * I - z₀).im = c - ω := by simp [z₀]
        rw [← this]; exact Complex.abs_im_le_norm _
      have hM2 : ‖M (x + c * I) - M z₀‖ ≤ 2 * B := by
        have h1 := hB (x + c * I) (by simpa using hx')
        have h2 := hB z₀ (by simp [z₀]; linarith)
        calc _ ≤ ‖M (x + c * I)‖ + ‖M z₀‖ := norm_sub_le _ _
          _ ≤ 2 * B := by linarith
      calc ‖(x : ℂ) + c * I - z₀‖⁻¹ * ‖M (x + c * I) - M z₀‖ ≤ δ⁻¹ * (2 * B) :=
            mul_le_mul (inv_anti₀ hδ hw) hM2 (norm_nonneg _) (by positivity)
        _ = 2 * B / δ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    calc _ ≤ 2 * B / δ * |s - -s| := this
      _ = 2 * B / δ * (2 * s) := by rw [abs_of_pos (by linarith)]; ring
  -- the vertical combination
  set h : ℝ → E := fun y => ((s : ℂ) + (y - ω) * I)⁻¹ • M (s + y * I) +
    ((s : ℂ) - (y - ω) * I)⁻¹ • M (-s + y * I) with hh
  set c : ℝ → ℂ := fun y => ((s : ℂ) + (y - ω) * I)⁻¹ + ((s : ℂ) - (y - ω) * I)⁻¹ with hc
  have hdiff : ∀ y : ℝ, g (s + y * I) - g ((-s : ℝ) + y * I) = h y - c y • M z₀ := by
    intro y
    rw [hvert s hs.ne' y, hvert (-s) (by linarith) y]
    have e : ((((-s : ℝ)) : ℂ) + (y - ω) * I)⁻¹ = -(((s : ℂ) - (y - ω) * I)⁻¹) := by
      rw [← inv_neg]; congr 1; push_cast; ring
    rw [e]
    simp only [hh, hc]
    push_cast
    rw [smul_sub, smul_sub, neg_smul, neg_smul, add_smul]
    abel
  have hcre : ∀ y : ℝ, c y = ((2 * s / (s ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) := by
    intro y
    have := inv_add_inv_conj hs.ne' (y - ω)
    push_cast at this ⊢
    exact this
  have hccont : Continuous c := by
    have : c = fun y : ℝ => ((2 * s / (s ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) := funext hcre
    rw [this]
    exact continuous_ofReal.comp (continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => (by positivity : s ^ 2 + (y - ω) ^ 2 ≠ 0)))
  have hcont_line : ∀ σ' : ℝ, |σ'| ≤ s → Continuous fun y : ℝ => g (σ' + y * I) := by
    intro σ' hσ'
    apply continuous_iff_continuousAt.2
    intro y
    have hmem : (σ' : ℂ) + y * I ∈ U := hsub _ (by simpa using hσ')
    have h1 : ContinuousAt g ((σ' : ℂ) + y * I) :=
      (hg.differentiableAt (hU.mem_nhds hmem)).continuousAt
    have h2 : ContinuousAt (fun y : ℝ => (σ' : ℂ) + y * I) y :=
      (by fun_prop : Continuous fun y : ℝ => (σ' : ℂ) + y * I).continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => (σ' : ℂ) + y * I) (x := y) h1 h2
  have hV : ∀ T : ℝ, (∫ y in (-T)..T, g (s + y * I)) - ∫ y in (-T)..T, g ((-s : ℝ) + y * I) =
      (∫ y in (-T)..T, h y) - (∫ y in (-T)..T, c y) • M z₀ := by
    intro T
    rw [← intervalIntegral.integral_sub
      ((hcont_line s (by rw [abs_of_pos hs])).intervalIntegrable _ _)
      ((hcont_line (-s) (by rw [abs_neg, abs_of_pos hs])).intervalIntegrable _ _)]
    simp_rw [hdiff]
    have hci : IntervalIntegrable (fun y => c y • M z₀) volume (-T) T :=
      (hccont.smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint.intervalIntegrable hci,
      intervalIntegral.integral_smul_const]
  -- the limits
  have hL1 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, h y) atTop (𝓝 (∫ y, h y)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hL2 : Tendsto (fun T : ℝ => (∫ y in (-T)..T, c y) • M z₀) atTop
      (𝓝 ((2 * π : ℂ) • M z₀)) := by
    have hcint : ∀ T : ℝ, ∫ y in (-T)..T, c y =
        ((∫ y in (-T)..T, 2 * s / (s ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) := by
      intro T
      simp_rw [hcre]
      exact intervalIntegral.integral_ofReal
    simp_rw [hcint]
    have := ((continuous_ofReal.tendsto _).comp (tendsto_poisson hs ω)).smul_const (M z₀)
    push_cast at this
    exact this
  have hlim0 : Tendsto (fun T : ℝ => (∫ y in (-T)..T, g (s + y * I)) -
      ∫ y in (-T)..T, g ((-s : ℝ) + y * I)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun T : ℝ => 2 * (2 * B / (T - |ω|) * (2 * s))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T - |ω|) atTop atTop :=
        tendsto_atTop_add_const_right _ (-|ω|) tendsto_id |>.congr (fun T => by simp only [id]; ring)
      have h2 := (tendsto_const_nhds (x := 2 * B)).div_atTop h1
      have := (h2.mul_const (2 * s)).const_mul 2
      simpa using this
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (|ω|)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hδ : 0 < T - |ω| := by linarith
    have hr := hrect T hT0
    have hn : ‖(∫ y in (-T)..T, g (s + y * I)) - ∫ y in (-T)..T, g ((-s : ℝ) + y * I)‖ =
        ‖(∫ x in (-s)..s, g (x + T * I)) - ∫ x in (-s)..s, g (x + (-T : ℝ) * I)‖ := by
      rw [← hr, norm_smul, Complex.norm_I, one_mul]
    rw [hn]
    have b1 := hhor T (T - |ω|) hδ (by
      have := abs_sub_abs_le_abs_sub T ω
      rw [abs_of_pos hT0] at this; linarith)
    have b2 := hhor (-T) (T - |ω|) hδ (by
      have := abs_sub_abs_le_abs_sub (-T) ω
      rw [abs_neg, abs_of_pos hT0] at this; linarith)
    calc _ ≤ ‖∫ x in (-s)..s, g (x + T * I)‖ + ‖∫ x in (-s)..s, g (x + (-T : ℝ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (2 * B / (T - |ω|) * (2 * s)) := by linarith
  have hlim1 : Tendsto (fun T : ℝ => (∫ y in (-T)..T, g (s + y * I)) -
      ∫ y in (-T)..T, g ((-s : ℝ) + y * I)) atTop (𝓝 ((∫ y, h y) - (2 * π : ℂ) • M z₀)) := by
    simp_rw [hV]
    exact hL1.sub hL2
  have := tendsto_nhds_unique hlim1 hlim0
  exact sub_eq_zero.mp this

end Strip

/-! ### The conditional dyadic inversion lemma -/

universe u

/-- **The band inversion with the strip identity** (equations `v3:scaled-band` with `n = 2`, `q = 0`,
and `v3:shift-identity`). There is an absolute constant `C` (depending only on the fixed cutoff `χ`)
such that: if `M : ℂ → E` is holomorphic on an open set `U` containing the closed strip
`|Re z| ≤ ba` and bounded there, and on both lines `σ = ±ba` the band bounds
`‖∂_ω^kM(σ + iω)‖ ≤ B_jL_j^{-k}` hold for `k ≤ 2` and `ω` in the `j`-th dyadic band, with
`0 < L_j ≤ R_j` (`L_j = R_j^θ`, `0 < θ ≤ 1`, `a ≥ 1`) and `∑B_jR_j/L_j < ∞`, then there is an
integrable `K` with Fourier transform `M(i·)`, `|t|e^{ba|t|}‖K(t)‖ ≤ C∑B_jR_j/L_j`,
`∫e^{ba|t|}‖K(t)‖dt ≤ C∑B_jR_j/L_j` and `∫|t|^qe^{ca|t|}‖K(t)‖dt ≤ C(q!/((b - c)a)^q)∑B_jR_j/L_j`. -/
theorem band_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c Bd : ℝ} {B L : ℕ → ℝ} {M : ℂ → E} {U : Set ℂ},
      0 < a → 0 < c → c < b → (∀ j, 0 ≤ B j) → (∀ j, 0 < L j) → (∀ j, L j ≤ rad a j) →
      Summable (bandWeight a B L) →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ Bd) →
      (∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
        ‖M (σ + ω * I)‖ ≤ B j ∧ ‖deriv M (σ + ω * I)‖ ≤ B j / L j ∧
        ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ^ 2) →
      ∃ K : ℝ → E, Integrable K ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K t = M (ω * I)) ∧
        (∀ t : ℝ, t ≠ 0 →
          |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * ∑' j, bandWeight a B L j) ∧
        Integrable (fun t => Real.exp (b * a * |t|) * ‖K t‖) ∧
        ∫ t, Real.exp (b * a * |t|) * ‖K t‖ ≤ C * ∑' j, bandWeight a B L j ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
            C * (q.factorial / ((b - c) * a) ^ q) * ∑' j, bandWeight a B L j := by
  obtain ⟨C1, hC10, hC1⟩ := exists_chi1_bound
  obtain ⟨C2, hC20, hC2⟩ := exists_chi2_bound
  have hcc := cchi_pos hC10 hC20
  refine ⟨2 * π * cchi C1 C2, by positivity, ?_⟩
  intro E _ _ _ a b c Bd B L M U ha hc hcb hB hL hLR hW hU hsub hM hBd hband
  have hb : 0 < b := lt_trans hc hcb
  set s := b * a with hsdef
  have hs : 0 < s := mul_pos hb ha
  have hSW : 0 ≤ ∑' j, bandWeight a B L j := tsum_nonneg (bandWeight_nonneg ha hB hL)
  have hBs : Summable B := by
    refine Summable.of_nonneg_of_le hB (fun j => ?_) hW
    unfold bandWeight
    have h1 : 1 ≤ rad a j / L j := by rw [le_div_iff₀ (hL j), one_mul]; exact hLR j
    nlinarith [hB j]
  have hM1 : DifferentiableOn ℂ (deriv M) U := hM.deriv hU
  have hM2 : DifferentiableOn ℂ (deriv (deriv M)) U := hM1.deriv hU
  have hline : ∀ σ : ℝ, |σ| ≤ s → ∀ η : ℝ, (σ : ℂ) + η * I ∈ U :=
    fun σ hσ η => hsub _ (by simpa using hσ)
  have mkH : ∀ σ ∈ ({-s, s} : Set ℝ), LineHyp a σ M B L := by
    intro σ hσ
    have hσs : |σ| ≤ s := by
      rcases hσ with h | h <;> rw [h]
      · rw [abs_neg, abs_of_pos hs]
      · rw [abs_of_pos hs]
    refine ⟨fun η => hM.differentiableAt (hU.mem_nhds (hline σ hσs η)),
      fun η => hM1.differentiableAt (hU.mem_nhds (hline σ hσs η)), ?_,
      fun j η hη => (hband σ hσ j η hη).1, fun j η hη => (hband σ hσ j η hη).2.1,
      fun j η hη => (hband σ hσ j η hη).2.2⟩
    exact continuous_iff_continuousAt.2 fun η =>
      ContinuousAt.comp (f := fun η : ℝ => (σ : ℂ) + η * I) (x := η)
        (hM2.differentiableAt (hU.mem_nhds (hline σ hσs η))).continuousAt
        (by fun_prop : Continuous fun η : ℝ => (σ : ℂ) + η * I).continuousAt
  have Hm := mkH (-s) (by simp)
  have Hp := mkH s (by simp)
  set Km := Kline a (-s) M with hKm
  set Kp := Kline a s M with hKp
  have iKm := Hm.integrable_Kline ha hB hL hLR hC1 hC2 hW
  have iKp := Hp.integrable_Kline ha hB hL hLR hC1 hC2 hW
  set K : ℝ → E := fun t => if 0 < t then ((Real.exp (-(s * t)) : ℝ) : ℂ) • Km t
    else ((Real.exp (s * t) : ℝ) : ℂ) • Kp t with hKdef
  have hKpos : ∀ t, 0 < t → K t = ((Real.exp (-(s * t)) : ℝ) : ℂ) • Km t := fun t ht => by
    simp only [hKdef, ite_eq_left_iff, ht, if_true]
  have hKneg : ∀ t, t ≤ 0 → K t = ((Real.exp (s * t) : ℝ) : ℂ) • Kp t := fun t ht => by
    simp only [hKdef, (not_lt.mpr ht), if_false]
  -- integrability of the two pieces
  have hpos_int : IntegrableOn (fun t => ((Real.exp (-(s * t)) : ℝ) : ℂ) • Km t) (Ioi 0) := by
    refine iKm.norm.integrableOn.mono' ?_ ?_
    · exact ((continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
        iKm.aestronglyMeasurable).restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  have hneg_int : IntegrableOn (fun t => ((Real.exp (s * t) : ℝ) : ℂ) • Kp t) (Iic 0) := by
    refine iKp.norm.integrableOn.mono' ?_ ?_
    · exact ((continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
        iKp.aestronglyMeasurable).restrict
    · rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards with t ht
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Iic.mp ht]))
  have hKpos_int : IntegrableOn K (Ioi 0) :=
    hpos_int.congr_fun (fun t ht => (hKpos t ht).symm) measurableSet_Ioi
  have hKneg_int : IntegrableOn K (Iic 0) :=
    hneg_int.congr_fun (fun t ht => (hKneg t ht).symm) measurableSet_Iic
  have hKint : Integrable K := by
    have := hKneg_int.union hKpos_int
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  -- the weighted norm
  set W : ℝ → ℝ := fun t => Real.exp (b * a * |t|) * ‖K t‖ with hWdef
  have hWpos : ∀ t, 0 < t → W t = ‖Km t‖ := fun t ht => by
    simp only [hWdef]
    rw [hKpos t ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_pos ht, ← mul_assoc, ← Real.exp_add, hsdef]
    simp
  have hWneg : ∀ t, t ≤ 0 → W t = ‖Kp t‖ := fun t ht => by
    simp only [hWdef]
    rw [hKneg t ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_nonpos ht, ← mul_assoc, ← Real.exp_add, hsdef]
    simp
  have hWint : Integrable W := by
    have h1 : IntegrableOn W (Ioi 0) :=
      iKm.norm.integrableOn.congr_fun (fun t ht => (hWpos t ht).symm) measurableSet_Ioi
    have h2 : IntegrableOn W (Iic 0) :=
      iKp.norm.integrableOn.congr_fun (fun t ht => (hWneg t ht).symm) measurableSet_Iic
    have := h2.union h1
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  have hWle : ∫ t, W t ≤ 2 * π * cchi C1 C2 * ∑' j, bandWeight a B L j := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hWint.integrableOn hWint.integrableOn]
    have e1 : ∫ t in Ioi (0 : ℝ), W t = ∫ t in Ioi (0 : ℝ), ‖Km t‖ :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => hWpos t ht)
    have e2 : ∫ t in Iic (0 : ℝ), W t = ∫ t in Iic (0 : ℝ), ‖Kp t‖ :=
      setIntegral_congr_fun measurableSet_Iic (fun t ht => hWneg t ht)
    rw [e1, e2]
    have b1 := Hm.integral_norm_Kline_le ha hB hL hLR hC1 hC2 hW
    have b2 := Hp.integral_norm_Kline_le ha hB hL hLR hC1 hC2 hW
    have c1 : ∫ t in Ioi (0 : ℝ), ‖Km t‖ ≤ ∫ t, ‖Km t‖ :=
      setIntegral_le_integral iKm.norm (Eventually.of_forall fun t => norm_nonneg _)
    have c2 : ∫ t in Iic (0 : ℝ), ‖Kp t‖ ≤ ∫ t, ‖Kp t‖ :=
      setIntegral_le_integral iKp.norm (Eventually.of_forall fun t => norm_nonneg _)
    linarith
  refine ⟨K, hKint, ?_, ?_, hWint, hWle, ?_⟩
  · -- the Fourier transform
    intro ω
    have hFint : Integrable fun t : ℝ => Complex.exp (-(ω * t * I)) • K t := by
      refine hKint.norm.mono' (((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (-(ω * t * I))).aestronglyMeasurable).smul hKint.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]
      simp
    rw [← intervalIntegral.integral_Iic_add_Ioi hFint.integrableOn hFint.integrableOn]
    have h1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(ω * t * I)) • K t =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(((s : ℂ) + ω * I) * t)) • Km t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [hKpos t ht, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h2 : ∫ t in Iic (0 : ℝ), Complex.exp (-(ω * t * I)) • K t =
        ∫ t in Iic (0 : ℝ), Complex.exp (((s : ℂ) - ω * I) * t) • Kp t := by
      refine setIntegral_congr_fun measurableSet_Iic (fun t ht => ?_)
      rw [hKneg t ht, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hzp : 0 < ((s : ℂ) + ω * I).re := by simp [hs]
    have hzm : 0 < ((s : ℂ) - ω * I).re := by simp [hs]
    rw [h1, h2, Hm.laplace_Kline_pos ha hB hL hLR hW hBs hC1 hC2 hzp,
      Hp.laplace_Kline_neg ha hB hL hLR hW hBs hC1 hC2 hzm]
    have hwp : ∀ η : ℝ, ((s : ℂ) + ω * I - η * I)⁻¹ = ((s : ℂ) - (η - ω) * I)⁻¹ := fun η => by
      congr 1; ring
    have hwm : ∀ η : ℝ, ((s : ℂ) - ω * I + η * I)⁻¹ = ((s : ℂ) + (η - ω) * I)⁻¹ := fun η => by
      congr 1; ring
    simp_rw [hwp, hwm]
    have hneg : ∀ η : ℝ, M (((-s : ℝ) : ℂ) + η * I) = M (-(s : ℂ) + η * I) := fun η => by
      push_cast; rfl
    simp_rw [hneg]
    -- integrability of the two parts
    have hηI : ∀ η : ℝ, ‖(η : ℂ) * I‖ = |η| := fun η => by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hbp : ∀ η : ℝ, ‖((s : ℂ) + (η - ω) * I)⁻¹‖ ≤
        (1 + (1 + ‖(s : ℂ) - ω * I‖) / |((s : ℂ) - ω * I).re|) / (1 + |η|) := by
      intro η
      apply norm_inv_le_aux (by simp; exact hs.ne') (by simp)
      rw [← hηI]
      calc ‖(η : ℂ) * I‖ = ‖((s : ℂ) + (η - ω) * I) - ((s : ℂ) - ω * I)‖ := by congr 1; ring
        _ ≤ ‖(s : ℂ) + (η - ω) * I‖ + ‖(s : ℂ) - ω * I‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have hbm : ∀ η : ℝ, ‖((s : ℂ) - (η - ω) * I)⁻¹‖ ≤
        (1 + (1 + ‖(s : ℂ) + ω * I‖) / |((s : ℂ) + ω * I).re|) / (1 + |η|) := by
      intro η
      apply norm_inv_le_aux (by simp; exact hs.ne') (by simp)
      rw [← hηI]
      calc ‖(η : ℂ) * I‖ = ‖((s : ℂ) + ω * I) - ((s : ℂ) - (η - ω) * I)‖ := by congr 1; ring
        _ ≤ ‖(s : ℂ) + ω * I‖ + ‖(s : ℂ) - (η - ω) * I‖ := norm_sub_le _ _
    have hcp : Continuous fun η : ℝ => ((s : ℂ) + (η - ω) * I)⁻¹ :=
      (continuous_const.add (by fun_prop)).inv₀ (fun η h => by
        have := congrArg Complex.re h; simp at this; linarith)
    have hcm : Continuous fun η : ℝ => ((s : ℂ) - (η - ω) * I)⁻¹ :=
      (continuous_const.sub (by fun_prop)).inv₀ (fun η h => by
        have := congrArg Complex.re h; simp at this; linarith)
    have hIp : Integrable fun η : ℝ => ((s : ℂ) + (η - ω) * I)⁻¹ • M (s + η * I) :=
      Hp.integrable_weighted_smul ha hB hBs hcp hbp
    have hIm : Integrable fun η : ℝ => ((s : ℂ) - (η - ω) * I)⁻¹ • M (-(s : ℂ) + η * I) := by
      refine (Hm.integrable_weighted_smul ha hB hBs hcm hbm).congr
        (Eventually.of_forall fun η => ?_)
      simp only [Complex.ofReal_neg]
    have hcauchy := strip_cauchy hs hU (fun z hz => hsub z hz) hM (fun z hz => hBd z hz) ω
      (hIp.add hIm)
    rw [integral_add hIp hIm] at hcauchy
    rw [← smul_add, hcauchy, smul_smul]
    have : ((2 * π : ℝ) : ℂ)⁻¹ * (2 * π : ℂ) = 1 := by
      push_cast; field_simp
    rw [this, one_smul]
  · -- the pointwise bound
    intro t ht
    have hpi := Real.two_le_pi
    have h0 : 0 ≤ cchi C1 C2 * ∑' j, bandWeight a B L j := by positivity
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hp := Hp.Kline_pointwise ha hB hL hLR hC1 hC2 hW ht
      have hWt := hWneg t hneg.le
      simp only [hWdef] at hWt
      calc |t| * Real.exp (b * a * |t|) * ‖K t‖ = |t| * (Real.exp (b * a * |t|) * ‖K t‖) := by
            ring
        _ = |t| * ‖Kp t‖ := by rw [hWt]
        _ ≤ cchi C1 C2 * (∑' j, bandWeight a B L j) / 2 := hp
        _ ≤ 2 * π * cchi C1 C2 * ∑' j, bandWeight a B L j := by nlinarith
    · have hp := Hm.Kline_pointwise ha hB hL hLR hC1 hC2 hW ht
      have hWt := hWpos t hpos
      simp only [hWdef] at hWt
      calc |t| * Real.exp (b * a * |t|) * ‖K t‖ = |t| * (Real.exp (b * a * |t|) * ‖K t‖) := by
            ring
        _ = |t| * ‖Km t‖ := by rw [hWt]
        _ ≤ cchi C1 C2 * (∑' j, bandWeight a B L j) / 2 := hp
        _ ≤ 2 * π * cchi C1 C2 * ∑' j, bandWeight a B L j := by nlinarith
  · -- the time moments
    intro q
    have hmom : ∀ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
        q.factorial / ((b - c) * a) ^ q * W t := by
      intro t
      have h := moment_weight_le (t := t) ha hcb q
      simp only [hWdef]
      calc |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
            q.factorial / ((b - c) * a) ^ q * Real.exp (b * a * |t|) * ‖K t‖ :=
            mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = q.factorial / ((b - c) * a) ^ q * (Real.exp (b * a * |t|) * ‖K t‖) := by ring
    have hmeas : AEStronglyMeasurable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) :=
      ((by fun_prop : Continuous fun t : ℝ =>
        |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
        hKint.aestronglyMeasurable.norm
    have hmint : Integrable fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ :=
      (hWint.const_mul (q.factorial / ((b - c) * a) ^ q)).mono' hmeas
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hmom t)
    refine ⟨hmint, ?_⟩
    have hk : 0 ≤ (q.factorial : ℝ) / ((b - c) * a) ^ q := by
      have : 0 < (b - c) * a := mul_pos (by linarith) ha
      positivity
    calc ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖
        ≤ ∫ t, q.factorial / ((b - c) * a) ^ q * W t :=
          integral_mono hmint (hWint.const_mul _) hmom
      _ = q.factorial / ((b - c) * a) ^ q * ∫ t, W t := integral_const_mul _ _
      _ ≤ q.factorial / ((b - c) * a) ^ q * (2 * π * cchi C1 C2 * ∑' j, bandWeight a B L j) :=
          mul_le_mul_of_nonneg_left hWle hk
      _ = 2 * π * cchi C1 C2 * (q.factorial / ((b - c) * a) ^ q) *
            ∑' j, bandWeight a B L j := by ring

/-- **Lemma `v3:dyadic-lemma`.** There is an absolute constant `C` (depending only on the fixed
cutoff `χ`) such that: if `M : ℂ → E` is holomorphic on an open set `U` containing the closed strip
`|Re z| ≤ ba` and bounded on the strip, and on both boundary lines `σ = ±ba`
`‖∂_ω^kM(σ + iω)‖ ≤ DA_jR_j^{-k}` for `k ≤ 2` and `ω` in the `j`-th dyadic band (equation
`v3:band-hyp`; `∂_ω^kM(σ + iω) = i^kM^{(k)}(σ + iω)`), with `∑A_j < ∞`, then there is an integrable
`K : ℝ → E` whose Fourier transform is `M(i·)` (`∫e^{-iωt}K(t)dt = M(iω)` for every `ω`, i.e. `K` is
the inverse Fourier transform of `M(i·)`), with `|t|e^{ba|t|}‖K(t)‖ ≤ CD∑A_j` for `t ≠ 0`
(equation `v3:kernel-pointwise`) and `∫|t|^qe^{ca|t|}‖K(t)‖dt ≤ C(q!/((b - c)a)^q)D∑A_j`
(equation `v3:kernel-moments`, `C_{q,b,c,χ} = Cq!/(b - c)^q`). -/
theorem dyadic_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c D Bd : ℝ} {A : ℕ → ℝ} {M : ℂ → E} {U : Set ℂ},
      0 < a → 0 < c → c < b → 0 ≤ D → (∀ j, 0 ≤ A j) → Summable A →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ Bd) →
      (∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
        ‖M (σ + ω * I)‖ ≤ D * A j ∧ ‖deriv M (σ + ω * I)‖ ≤ D * A j / rad a j ∧
        ‖deriv (deriv M) (σ + ω * I)‖ ≤ D * A j / rad a j ^ 2) →
      ∃ K : ℝ → E, Integrable K ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K t = M (ω * I)) ∧
        (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * D * ∑' j, A j) ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
            C * (q.factorial / ((b - c) * a) ^ q) * D * ∑' j, A j := by
  obtain ⟨C, hC, hmain⟩ := band_inversion.{u}
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ a b c D Bd A M U ha hc hcb hD hA hAs hU hsub hM hBd hband
  have hw : bandWeight a (fun j => D * A j) (rad a) = fun j => D * A j := by
    ext j; unfold bandWeight; rw [div_self (rad_pos ha j).ne', mul_one]
  have hsum : ∑' j, bandWeight a (fun j => D * A j) (rad a) j = D * ∑' j, A j := by
    rw [hw, tsum_mul_left]
  obtain ⟨K, hK1, hK2, hK3, -, -, hK5⟩ := hmain (B := fun j => D * A j) (L := rad a) ha hc hcb
    (fun j => mul_nonneg hD (hA j)) (rad_pos ha) (fun j => le_rfl)
    (by rw [hw]; exact hAs.mul_left D) hU hsub hM hBd hband
  refine ⟨K, hK1, hK2, fun t ht => ?_, fun q => ⟨(hK5 q).1, ?_⟩⟩
  · have := hK3 t ht; rw [hsum] at this; linarith
  · have := (hK5 q).2; rw [hsum] at this; linarith
/-- **The decay hypothesis gives the boundedness**: if `M` is holomorphic near the closed strip and
`‖M(z)‖ ≤ 1` for `|Im z| ≥ T` in the strip (in particular if `M(z) → 0` uniformly as `|Im z| → ∞`,
the hypothesis of `v3:dyadic-lemma`), then `M` is bounded on the strip. -/
theorem bounded_of_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : ℝ}
    {M : ℂ → E} {U : Set ℂ} (hsub : ∀ z : ℂ, |z.re| ≤ s → z ∈ U) (hM : DifferentiableOn ℂ M U)
    (hdecay : ∃ T, ∀ z : ℂ, |z.re| ≤ s → T ≤ |z.im| → ‖M z‖ ≤ 1) :
    ∃ B, ∀ z : ℂ, |z.re| ≤ s → ‖M z‖ ≤ B := by
  obtain ⟨T, hT⟩ := hdecay
  set Kc := Metric.closedBall (0 : ℂ) (|s| + |T|) ∩ {z : ℂ | |z.re| ≤ s} with hKcdef
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
  have hcont : ContinuousOn M Kc := hM.continuousOn.mono (fun z hz => hsub z hz.2)
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max B0 1, fun z hz => ?_⟩
  by_cases him : T ≤ |z.im|
  · exact (hT z hz him).trans (le_max_right _ _)
  · push Not at him
    have hzK : z ∈ Kc := by
      refine ⟨?_, hz⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ |s| + |T| := add_le_add (hz.trans (le_abs_self s)) (him.le.trans (le_abs_self T))
    exact (hB0 z hzK).trans (le_max_left _ _)

/-- **The derivative band inversion** (Theorem `driftkernelv4:theorem`). For a multiplier `M`
whose inverse transform `K = 𝓕⁻¹[M(i·)]` need not be integrable, the band inversion applied to
`∂_zM` gives an integrable `H` with `∫e^{-iωt}H(t)dt = M'(iω)`; on the Fourier side this says
`H = -tK` (the representative of `tK`), and its time moments obey
`∫|t|^pe^{ca|t|}‖H(t)‖dt ≤ C(p!/((b - c)a)^p)∑B_jR_j/L_j`, given band bounds on the derivatives
of orders `1` to `3` of the multiplier (`n = 2` integrations by parts). -/
theorem derivative_band_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c Bd : ℝ} {B L : ℕ → ℝ} {M : ℂ → E} {U : Set ℂ},
      0 < a → 0 < c → c < b → (∀ j, 0 ≤ B j) → (∀ j, 0 < L j) → (∀ j, L j ≤ rad a j) →
      Summable (bandWeight a B L) →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a → ‖deriv M z‖ ≤ Bd) →
      (∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
        ‖deriv M (σ + ω * I)‖ ≤ B j ∧ ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ∧
        ‖deriv (deriv (deriv M)) (σ + ω * I)‖ ≤ B j / L j ^ 2) →
      ∃ H : ℝ → E, Integrable H ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • H t = deriv M (ω * I)) ∧
        ∀ p : ℕ, Integrable (fun t => |t| ^ p * Real.exp (c * a * |t|) * ‖H t‖) ∧
          ∫ t, |t| ^ p * Real.exp (c * a * |t|) * ‖H t‖ ≤
            C * (p.factorial / ((b - c) * a) ^ p) * ∑' j, bandWeight a B L j := by
  obtain ⟨C, hC, h⟩ := band_inversion.{u}
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ a b c Bd B L M U ha hc hcb hB hL hLR hW hU hsub hM hBd hband
  obtain ⟨H, h1, h2, -, -, -, h5⟩ := h ha hc hcb hB hL hLR hW hU hsub (hM.deriv hU) hBd hband
  exact ⟨H, h1, h2, h5⟩

end

end Dyadic

end ThermoBlowup
