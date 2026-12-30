/-
Copyright (c) 2026. All rights reserved.

# The cold Riccati estimates (`largeinterv4:cold`, `nativesectorv4:robin`)

Applications of the even-root estimate (`riccati_even_root`) with `λ = z - a - μ`:

* `cold_strip_bootstrap` (`largeinterv4:cold`): for `Re z ≥ -ca` (`c ≤ 1`), `|z| ≥ 2a²`,
  `a ≥ 50`, `d ∈ [1/2, 1]`, `0 ≤ E ≤ ε ≤ 1`, the even solution has no zero on `[0, 1]` and
  `|V| ≤ 36(a + √|z|)`, `Re V ≥ -324` (the constants do not grow with `|z|`).
* `native_cold_size`, `native_cold_growth` (`nativesectorv4:cold-size`,
  `nativesectorv4:cold-growth`): in the fixed sector `Re z ≥ -σ|z|` (`σ ≤ 1/96`) with
  `|z| ≥ 196a²`, `|V| ≤ 36√|z|` on `[0, 1]` and `Re V ≥ √|z|/32` for `100/√|z| ≤ x ≤ 1`.
* `sqrt_alignment` and `native_robin_bound` (`nativesectorv4:robin-bound`): with
  `e^{-iα} = conj(√z)/√|z|`, `α = (arg z)/2`, `|V(b) + ab/(2d)| ≤ 37√|z|` and
  `Re(e^{-iα}(V(b) + ab/(2d))) ≥ 3√|z|/32` for `b ∈ [3/4, 1]`.
-/
import ThermoBlowup.RiccatiEven

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- Size facts for `λ = z - (a + μ)`. -/
lemma lam_shift_bounds {z : ℂ} {a μ : ℝ} (ha : 0 ≤ a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ‖z‖ - (a + 1) ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ ∧ ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ ‖z‖ + (a + 1) ∧
      (z - ((a + μ : ℝ) : ℂ)).re = z.re - (a + μ) := by
  have hn : ‖((a + μ : ℝ) : ℂ)‖ = a + μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨?_, ?_, by simp⟩
  · have := norm_sub_norm_le z ((a + μ : ℝ) : ℂ)
    rw [hn] at this; linarith
  · have := norm_sub_le z ((a + μ : ℝ) : ℂ)
    rw [hn] at this; linarith

/-- In the strip `Re z ≥ -ca` with `|z| ≥ 2a²` and `a ≥ 50`, `λ = z - a - μ` lies in the
`1/48`-sector and `|z|/2 ≤ |λ| ≤ 2|z|`. -/
lemma strip_lambda_sector {z : ℂ} {a μ c : ℝ} (ha : 50 ≤ a) (hc1 : c ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(c * a) ≤ z.re) (hR : 2 * a ^ 2 ≤ ‖z‖) :
    z - ((a + μ : ℝ) : ℂ) ≠ 0 ∧
      -(1 / 48 * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤ (z - ((a + μ : ℝ) : ℂ)).re ∧
      ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ ∧ ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ ∧
      -(2 * a + 1) ≤ (z - ((a + μ : ℝ) : ℂ)).re ∧ 48 * (2 * a + 1) ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by
  obtain ⟨h1, h2, h3⟩ := lam_shift_bounds (z := z) (by linarith : (0 : ℝ) ≤ a) hμ0 hμ1
  have ha2 : 2 * (a + 1) ≤ 2 * a ^ 2 := by nlinarith
  have hl : ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by linarith
  have hca : c * a ≤ 1 * a := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have hre' : -(2 * a + 1) ≤ (z - ((a + μ : ℝ) : ℂ)).re := by rw [h3]; linarith
  have h48 : 48 * (2 * a + 1) ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by
    have : 0 ≤ (a - 50) * (2 * a + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨?_, ?_, hl, by linarith, hre', h48⟩
  · intro h; rw [h, norm_zero] at h48; linarith
  · linarith

/-- In the fixed sector `Re z ≥ -σ|z|` (`σ ≤ 1/96`) with `|z| ≥ 196a²`, `a ≥ 1`, the parameter
`λ = z - a - μ` lies in the `1/48`-sector and `|z|/2 ≤ |λ| ≤ 2|z|`. -/
lemma fixed_lambda_sector {z : ℂ} {a μ σ : ℝ} (ha : 1 ≤ a) (hσ : σ ≤ 1 / 96)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖) :
    z - ((a + μ : ℝ) : ℂ) ≠ 0 ∧
      -(1 / 48 * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤ (z - ((a + μ : ℝ) : ℂ)).re ∧
      ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ ∧ ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ := by
  obtain ⟨h1, h2, h3⟩ := lam_shift_bounds (z := z) (by linarith : (0 : ℝ) ≤ a) hμ0 hμ1
  have h98 : 98 * (a + 1) ≤ ‖z‖ := by nlinarith
  have hl : ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by linarith
  have hσz : σ * ‖z‖ ≤ 1 / 96 * ‖z‖ := mul_le_mul_of_nonneg_right hσ (norm_nonneg z)
  refine ⟨?_, ?_, hl, by linarith⟩
  · intro h; rw [h, norm_zero] at hl; nlinarith
  · rw [h3]; linarith

/-! ### `largeinterv4:cold` -/

/-- **The cold Riccati bootstrap** (`largeinterv4:cold`). -/
theorem cold_strip_bootstrap {z : ℂ} {a μ c d ε : ℝ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}
    (ha : 50 ≤ a) (hc1 : c ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 2 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 1, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 1, g x ≠ 0 ∧ ‖g1 x / g x‖ ≤ 36 * (a + √‖z‖) ∧ -324 ≤ (g1 x / g x).re := by
  obtain ⟨hl0, hsec, hlz, hlz2, hre', h48⟩ := strip_lambda_sector ha hc1 hμ0 hμ1 hre hR
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z - ((a + μ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hlam] at hl0 hsec hlz hlz2 hre' h48 hode
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlam8 : 8 * a + 4 * ε ≤ ‖lam‖ := by linarith
  have hroot := riccati_even_root hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hEc hE0 hEε hode hneu hg0
  have hsize := riccati_even_size hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hEc hE0 hEε hode hneu hg0
  have hode' : ∀ x ∈ Icc (0 : ℝ) 1, (d : ℂ) * g2 x - ((-a) * x : ℝ) * g1 x - (E x : ℂ) * g x =
      lam * g x := by
    intro x hx
    have := hode x hx
    push_cast at this ⊢
    linear_combination this
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have haρ : a ≤ ρ := by nlinarith
  intro x hx
  obtain ⟨hnz, -, -⟩ := hroot x hx
  -- the size bound
  have hV : ‖g1 x / g x‖ ≤ 36 * (a + ρ) := by
    have h1 := hsize x hx
    have hx2 : (a * x) ^ 2 ≤ a ^ 2 := by
      have : a * x ≤ a := by nlinarith [hx.2, hx.1]
      have : 0 ≤ a * x := mul_nonneg ha0 hx.1
      nlinarith
    have h2 : (a * x) ^ 2 + 4 * d * ‖lam‖ ≤ (a + 3 * ρ) ^ 2 := by
      have : 4 * d * ‖lam‖ ≤ 8 * ρ ^ 2 := by
        rw [hρ2]
        have := mul_le_mul_of_nonneg_left hd2 (norm_nonneg lam)
        nlinarith
      nlinarith
    have h3 : √((a * x) ^ 2 + 4 * d * ‖lam‖) ≤ a + 3 * ρ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    have h4 : 6 * √((a * x) ^ 2 + 4 * d * ‖lam‖) / d ≤ 12 * (a + 3 * ρ) := by
      rw [div_le_iff₀ hd]
      have h5 := Real.sqrt_nonneg ((a * x) ^ 2 + 4 * d * ‖lam‖)
      nlinarith
    linarith
  refine ⟨hnz, by rw [← hρ]; exact hV, ?_⟩
  -- the real part, from the cone with the sharp sector constant `(2a + 1)/|λ|`
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hl0
  obtain ⟨s', t, hs', ht, heq⟩ :=
    cone_logDeriv hd hg hg1 hgc hg1c hEc hE0 hode' hneu hx hnz
  have hc' : -((2 * a + 1) / ‖lam‖ * ‖lam‖) ≤ lam.re := by
    rw [div_mul_cancel₀ _ hlampos.ne']; exact hre'
  have hcone := cone_sector_re (c := (2 * a + 1) / ‖lam‖) (by positivity)
    (by rw [div_le_one hlampos]; linarith) hc' hs' ht
  rw [← heq] at hcone
  have hbound : (2 * a + 1) / ‖lam‖ * ‖g1 x / g x‖ ≤ 324 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlampos]
    have h1 : (2 * a + 1) * ‖g1 x / g x‖ ≤ (2 * a + 1) * (36 * (a + ρ)) :=
      mul_le_mul_of_nonneg_left hV (by linarith)
    have h2 : (2 * a + 1) * (36 * (a + ρ)) ≤ 162 * ρ ^ 2 := by nlinarith
    rw [hρ2] at h2
    linarith
  linarith

/-! ### `nativesectorv4:robin` -/

section Native

variable {z : ℂ} {a μ σ d ε : ℝ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}

/-- **Cold size in the fixed sector** (`nativesectorv4:cold-size`): `|V| ≤ 36√|z|` on
`[0, 1]`, and `g` has no zero there. -/
theorem native_cold_size (ha : 4 ≤ a) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 1, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 1, g x ≠ 0 ∧ ‖g1 x / g x‖ ≤ 36 * √‖z‖ := by
  obtain ⟨hl0, hsec, hlz, hlz2⟩ := fixed_lambda_sector (by linarith) hσ hμ0 hμ1 hre hR
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z - ((a + μ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hlam] at hl0 hsec hlz hlz2 hode
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlam8 : 8 * a + 4 * ε ≤ ‖lam‖ := by nlinarith
  have hroot := riccati_even_root hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hEc hE0 hEε hode hneu hg0
  have hsize := riccati_even_size hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hEc hE0 hEε hode hneu hg0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  intro x hx
  refine ⟨(hroot x hx).1, ?_⟩
  rw [← hρ]
  have h1 := hsize x hx
  have hx2 : (a * x) ^ 2 ≤ a ^ 2 := by
    have : a * x ≤ a := by nlinarith [hx.2, hx.1]
    have : 0 ≤ a * x := mul_nonneg ha0 hx.1
    nlinarith
  have h2 : (a * x) ^ 2 + 4 * d * ‖lam‖ ≤ (3 * ρ) ^ 2 := by
    have : 4 * d * ‖lam‖ ≤ 8 * ρ ^ 2 := by
      rw [hρ2]
      have := mul_le_mul_of_nonneg_left hd2 (norm_nonneg lam)
      nlinarith
    nlinarith
  have h3 : √((a * x) ^ 2 + 4 * d * ‖lam‖) ≤ 3 * ρ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have h4 : 6 * √((a * x) ^ 2 + 4 * d * ‖lam‖) / d ≤ 12 * (3 * ρ) := by
    rw [div_le_iff₀ hd]
    have h5 := Real.sqrt_nonneg ((a * x) ^ 2 + 4 * d * ‖lam‖)
    nlinarith
  linarith

/-- **Cold growth in the fixed sector** (`nativesectorv4:cold-growth`): for
`100/√|z| ≤ x ≤ 1`, `Re V(x) ≥ √|z|/32`, and the even-root error there is at most
`√(2d|λ|)/(16d)`. -/
theorem native_cold_growth (ha : 4 ≤ a) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 1, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 1, 100 ≤ √‖z‖ * x →
      ‖g1 x / g x - rootV a d (z - ((a + μ : ℝ) : ℂ)) x‖ ≤
          √(2 * d * ‖z - ((a + μ : ℝ) : ℂ)‖) / (16 * d) ∧
        √(2 * d * ‖z - ((a + μ : ℝ) : ℂ)‖) / (16 * d) ≤ (g1 x / g x).re ∧
        √‖z‖ / 32 ≤ (g1 x / g x).re := by
  obtain ⟨hl0, hsec, hlz, hlz2⟩ := fixed_lambda_sector (by linarith) hσ hμ0 hμ1 hre hR
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z - ((a + μ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hlam] at hl0 hsec hlz hlz2 hode ⊢
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hE0 0).trans (hEε 0)
  have hlam128 : 128 * (2 * a + ε) ≤ ‖lam‖ := by
    have : 0 ≤ (a - 4) * (98 * a + 136) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hgrow := riccati_even_growth hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam128 hg hg1
    hgc hg1c hEc hE0 hEε hode hneu hg0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * d * ‖lam‖) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrρ : ρ ^ 2 / 2 ≤ r ^ 2 := by
    rw [hr2, hρ2]
    have := mul_le_mul_of_nonneg_right hd1 (norm_nonneg lam)
    nlinarith
  intro x hx hρx
  rw [← hρ] at hρx ⊢
  have hκx : 8 ≤ r / (8 * d) * x := by
    have h1 : 64 ≤ r * x := by
      have : (64 : ℝ) ^ 2 ≤ (r * x) ^ 2 := by
        rw [mul_pow]
        have h2 : 100 ^ 2 ≤ (ρ * x) ^ 2 := pow_le_pow_left₀ (by norm_num) hρx 2
        rw [mul_pow] at h2
        have h3 : ρ ^ 2 / 2 * x ^ 2 ≤ r ^ 2 * x ^ 2 :=
          mul_le_mul_of_nonneg_right hrρ (sq_nonneg _)
        nlinarith
      exact (sq_le_sq₀ (by norm_num) (mul_nonneg hr0 hx.1)).mp this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hax : 4 * (a * x) ≤ r := by
    have h1 : (4 * (a * x)) ^ 2 ≤ r ^ 2 := by
      have hx2 : (a * x) ^ 2 ≤ a ^ 2 := by
        have : a * x ≤ a := by nlinarith [hx.2, hx.1]
        have : 0 ≤ a * x := mul_nonneg ha0 hx.1
        nlinarith
      nlinarith
    exact (sq_le_sq₀ (by have := mul_nonneg ha0 hx.1; positivity) hr0).mp h1
  rw [← hr] at hgrow ⊢
  obtain ⟨he, hreV⟩ := hgrow x hx hκx hax
  refine ⟨he, hreV, ?_⟩
  have h1 : ρ / 2 ≤ r := by
    have : (ρ / 2) ^ 2 ≤ r ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) hr0).mp this
  have h2 : r / 16 ≤ r / (16 * d) := div_le_div_of_nonneg_left hr0 (by positivity) (by linarith)
  linarith

end Native

/-- **Alignment with `√z`**: if `Q² = 4dz + c₀` with `c₀` real, `3|c₀| ≤ 4d|z|`,
`Re Q ≥ |Q|/2` and `Re z ≥ -σ|z|` with `σ ≤ 1/8`, then `Re(conj(√z) Q) ≥ √|z| |Q|/2`. -/
lemma sqrt_alignment {z Q : ℂ} {c₀ d σ : ℝ} (hd : 0 < d) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 8)
    (hz : -(σ * ‖z‖) ≤ z.re) (hz0 : z ≠ 0)
    (hQ2 : Q ^ 2 = 4 * d * z + c₀) (hc : 3 * |c₀| ≤ 4 * d * ‖z‖)
    (hQre : ‖Q‖ / 2 ≤ Q.re) (hQ0 : Q ≠ 0) :
    √‖z‖ * ‖Q‖ / 2 ≤ (conj (z ^ (2⁻¹ : ℂ)) * Q).re := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = z ^ (2⁻¹ : ℂ) := ⟨_, rfl⟩
  rw [← hζ]
  have hζsq : ζ ^ 2 = z := by rw [hζ]; simp
  have hζn : ‖ζ‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hζsq]
  have hζnorm : ‖ζ‖ = √‖z‖ := by rw [← hζn, Real.sqrt_sq (norm_nonneg _)]
  have hζre : 0 ≤ ζ.re := by rw [hζ, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hzre : z.re = ζ.re ^ 2 - ζ.im ^ 2 := by
    rw [← hζsq]; simp only [sq, Complex.mul_re]
  have hzn : ‖z‖ = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← hζn, Complex.sq_norm, Complex.normSq_apply]; ring
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- `|Im ζ| ≤ (5/4) Re ζ`
  have hIm : |ζ.im| ≤ 5 / 4 * ζ.re := by
    have h1 : (1 - σ) * ζ.im ^ 2 ≤ (1 + σ) * ζ.re ^ 2 := by
      rw [hzre, hzn] at hz; nlinarith
    have h2 : ζ.im ^ 2 ≤ (5 / 4 * ζ.re) ^ 2 := by nlinarith [sq_nonneg ζ.im, sq_nonneg ζ.re]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  -- `P = conj ζ · Q`
  obtain ⟨P, hP⟩ : ∃ P, P = conj ζ * Q := ⟨_, rfl⟩
  rw [← hP]
  have hPn : ‖P‖ = √‖z‖ * ‖Q‖ := by rw [hP, norm_mul, Complex.norm_conj, hζnorm]
  have hP2 : P ^ 2 = ((4 * d * ‖z‖ ^ 2 : ℝ) : ℂ) + (c₀ : ℂ) * conj z := by
    rw [hP, mul_pow, hQ2, ← map_pow, hζsq]
    have : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at this ⊢
    linear_combination (4 * (d : ℂ)) * this
  have hRe : P.re ^ 2 - P.im ^ 2 = 4 * d * ‖z‖ ^ 2 + c₀ * z.re := by
    have : (P ^ 2).re = P.re ^ 2 - P.im ^ 2 := by simp only [sq, Complex.mul_re]
    rw [← this, hP2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.conj_re]
  have hNorm : P.re ^ 2 + P.im ^ 2 = ‖P‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hNormUp : ‖P‖ ^ 2 ≤ 4 * d * ‖z‖ ^ 2 + |c₀| * ‖z‖ := by
    rw [← norm_pow, hP2]
    calc ‖((4 * d * ‖z‖ ^ 2 : ℝ) : ℂ) + (c₀ : ℂ) * conj z‖
        ≤ ‖((4 * d * ‖z‖ ^ 2 : ℝ) : ℂ)‖ + ‖(c₀ : ℂ) * conj z‖ := norm_add_le _ _
      _ = 4 * d * ‖z‖ ^ 2 + |c₀| * ‖z‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul,
            Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hcre : -(|c₀| * ‖z‖) ≤ c₀ * z.re := by
    have h1 : |c₀ * z.re| ≤ |c₀| * ‖z‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)
    linarith [neg_abs_le (c₀ * z.re)]
  have hcz : 3 * (|c₀| * ‖z‖) ≤ 4 * d * ‖z‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc hzpos.le
    nlinarith
  have hPre2 : 3 * ‖P‖ ^ 2 ≤ 4 * P.re ^ 2 := by nlinarith
  have hPim2 : 3 * P.im ^ 2 ≤ P.re ^ 2 := by nlinarith
  -- the sign of `Re P`
  have hPre0 : 0 ≤ P.re := by
    by_contra hneg
    push Not at hneg
    have hzQ : ζ * P = ((‖z‖ : ℝ) : ℂ) * Q := by
      rw [hP, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]
    have hre1 : ‖z‖ * Q.re = ζ.re * P.re - ζ.im * P.im := by
      have := congrArg Complex.re hzQ
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at this
      linarith
    have hPim : |P.im| ≤ 3 / 5 * |P.re| := by
      have : P.im ^ 2 ≤ (3 / 5 * |P.re|) ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
    have h1 : -(ζ.im * P.im) ≤ |ζ.im| * |P.im| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h2 : |ζ.im| * |P.im| ≤ 5 / 4 * ζ.re * (3 / 5 * |P.re|) :=
      mul_le_mul hIm hPim (abs_nonneg _) (by positivity)
    have h3 : |P.re| = -P.re := abs_of_neg hneg
    have hQpos : 0 < Q.re := by
      have := norm_pos_iff.mpr hQ0; linarith
    have h4 : 0 < ‖z‖ * Q.re := mul_pos hzpos hQpos
    rw [h3] at h2
    nlinarith
  have hfin : ‖P‖ / 2 ≤ P.re := by
    have : (‖P‖ / 2) ^ 2 ≤ P.re ^ 2 := by nlinarith [sq_nonneg ‖P‖]
    exact (sq_le_sq₀ (by positivity) hPre0).mp this
  rw [hPn] at hfin
  linarith

/-- The real correction `c₀ = a²b² - 4d(a + μ)` in `Q(b)² = 4dz + c₀` is small. -/
lemma robin_c0_bound {a b d μ Z : ℝ} (ha : 10 ≤ a) (hb0 : 0 ≤ b) (hb2 : b ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hZ : 196 * a ^ 2 ≤ Z) :
    3 * |(a * b) ^ 2 - 4 * d * (a + μ)| ≤ 4 * d * Z := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : |(a * b) ^ 2 - 4 * d * (a + μ)| ≤ (a * b) ^ 2 + 4 * d * (a + μ) := by
    have : 0 ≤ 4 * d * (a + μ) := by have : 0 ≤ d := by linarith
                                     positivity
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a * b)]
  have h2 : (a * b) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha0 hb0) (mul_le_of_le_one_right ha0 hb2) 2
  have h3 : d * (a + μ) ≤ 1 * (a + 1) := mul_le_mul hd2 (by linarith) (by linarith) (by norm_num)
  have h4 : 4 * (a + 1) ≤ a ^ 2 := by nlinarith
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hZ
  have h5 : 2 * Z ≤ 4 * d * Z := by nlinarith
  nlinarith

/-- **The Robin bound** (`nativesectorv4:robin-bound`). With `ρ = √|z|`, `b ∈ [3/4, 1]`,
`a ≥ 10` and `θ = V(b) + ab/(2d)` (so that `θ_c = θ/P` and `κ = ρ/P`): `|θ| ≤ 37ρ` and
`Re(e^{-iα}θ) ≥ 3ρ/32`, where `e^{-iα} = conj(√z)/ρ`, `α = (arg z)/2`. -/
theorem native_robin_bound {z : ℂ} {a μ σ d ε b : ℝ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}
    (ha : 10 ≤ a) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1) (hb1 : 3 / 4 ≤ b) (hb2 : b ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 1, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ‖g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)‖ ≤ 37 * √‖z‖ ∧
      3 * √‖z‖ / 32 ≤
        (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * (g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ))).re := by
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb2⟩
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨-, hVb⟩ := native_cold_size (by linarith) hσ hμ0 hμ1 hd1 hd2 hε1 hre hR hg hg1 hgc
    hg1c hEc hE0 hEε hode hneu hg0 b hb
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hρa : 14 * a ≤ ρ := by
    have : (14 * a) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by positivity) hρ0).mp this
  have hρb : 100 ≤ √‖z‖ * b := by rw [← hρ]; nlinarith
  obtain ⟨he, -, -⟩ := native_cold_growth (by linarith) hσ hμ0 hμ1 hd1 hd2 hε1 hre hR hg hg1
    hgc hg1c hEc hE0 hEε hode hneu hg0 b hb hρb
  rw [← hρ] at hVb ⊢
  -- the parameter `λ`
  obtain ⟨hl0, hsec, hlz, hlz2⟩ := fixed_lambda_sector (by linarith) hσ hμ0 hμ1 hre hR
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z - ((a + μ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hlam] at hl0 hsec hlz hlz2 he
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hl0
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * d * ‖lam‖) := ⟨_, rfl⟩
  rw [← hr] at he
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrρ : ρ / 2 ≤ r := by
    have : (ρ / 2) ^ 2 ≤ r ^ 2 := by
      rw [hr2, div_pow, hρ2]
      have := mul_le_mul_of_nonneg_right hd1 (norm_nonneg lam)
      nlinarith
    exact (sq_le_sq₀ (by positivity) hr0).mp this
  -- the norm bound
  have hab : a * b / (2 * d) ≤ a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hab0 : 0 ≤ a * b / (2 * d) := by have : 0 ≤ b := by linarith
                                        positivity
  refine ⟨?_, ?_⟩
  · calc ‖g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)‖
        ≤ ‖g1 b / g b‖ + ‖((a * b / (2 * d) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 36 * ρ + a := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hab0]; linarith
      _ ≤ 37 * ρ := by linarith
  -- the lower bound
  have hs1 : (1 / 48 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hQsq, -, hQre⟩ := rootQ_facts (a := a) hd (by norm_num) hs1 hsec b
  have hQ0 := rootQ_ne_zero (a := a) hd (by norm_num) hs1 hsec hl0 b
  have hQl := (rootQ_norm_lower (a := a) hd (by norm_num) hs1 hsec b).1
  rw [← hr] at hQl
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hR; nlinarith
  have hQ2 : rootQ a d lam b ^ 2 = 4 * d * z + (((a * b) ^ 2 - 4 * d * (a + μ) : ℝ) : ℂ) := by
    rw [hQsq, hlam]; unfold rootW; push_cast; ring
  have hc := robin_c0_bound ha (by linarith) hb2 hd1 hd2 hμ0 hμ1 hR
  have halign := sqrt_alignment hd hσ0 (by linarith) hre hz0 hQ2 hc hQre hQ0
  rw [← hρ] at halign
  -- decomposition `θ = Q/(2d) + e`
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = z ^ (2⁻¹ : ℂ) := ⟨_, rfl⟩
  rw [← hζ] at halign ⊢
  have hζn : ‖ζ‖ = ρ := by
    have h1 : ‖ζ‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hζ]; simp
    rw [hρ, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hθ : g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ) =
      rootQ a d lam b / ((2 * d : ℝ) : ℂ) + (g1 b / g b - rootV a d lam b) := by
    unfold rootV
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    push_cast
    field_simp
    ring
  have hρpos : 0 < ρ := by nlinarith
  have hsplit : (conj ζ / (ρ : ℂ) * (g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ))).re =
      ((conj ζ * rootQ a d lam b).re / (2 * d) +
        (conj ζ * (g1 b / g b - rootV a d lam b)).re) / ρ := by
    rw [hθ]
    have : conj ζ / (ρ : ℂ) * (rootQ a d lam b / ((2 * d : ℝ) : ℂ) +
        (g1 b / g b - rootV a d lam b)) =
        ((conj ζ * rootQ a d lam b) / ((2 * d : ℝ) : ℂ) +
          conj ζ * (g1 b / g b - rootV a d lam b)) / (ρ : ℂ) := by ring
    rw [this, Complex.div_ofReal_re, Complex.add_re, Complex.div_ofReal_re]
  rw [hsplit]
  have he2 : -(ρ * ‖g1 b / g b - rootV a d lam b‖) ≤
      (conj ζ * (g1 b / g b - rootV a d lam b)).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (conj ζ * (g1 b / g b - rootV a d lam b)))).1
    rwa [norm_mul, Complex.norm_conj, hζn] at this
  have hQ4 : ρ * r / (4 * d) ≤ (conj ζ * rootQ a d lam b).re / (2 * d) := by
    have : ρ * r / 2 ≤ (conj ζ * rootQ a d lam b).re := by
      have := mul_le_mul_of_nonneg_left hQl hρ0
      linarith
    calc ρ * r / (4 * d) = (ρ * r / 2) / (2 * d) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right this (by positivity)
  have hE2 : ρ * ‖g1 b / g b - rootV a d lam b‖ ≤ ρ * r / (16 * d) := by
    have := mul_le_mul_of_nonneg_left he hρ0
    calc ρ * ‖g1 b / g b - rootV a d lam b‖ ≤ ρ * (r / (16 * d)) := this
      _ = ρ * r / (16 * d) := by ring
  have hsum : ρ * (3 * r / (16 * d)) ≤ (conj ζ * rootQ a d lam b).re / (2 * d) +
      (conj ζ * (g1 b / g b - rootV a d lam b)).re := by
    have : ρ * (3 * r / (16 * d)) = ρ * r / (4 * d) - ρ * r / (16 * d) := by field_simp; ring
    linarith
  rw [le_div_iff₀ hρpos]
  have h3r : 3 * ρ / 32 ≤ 3 * r / (16 * d) := by
    calc 3 * ρ / 32 ≤ 3 * r / 16 := by linarith
      _ ≤ 3 * r / (16 * d) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h3r hρ0
  nlinarith

end ThermoBlowup
