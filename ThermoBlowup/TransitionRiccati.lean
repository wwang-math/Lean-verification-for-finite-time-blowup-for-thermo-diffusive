/-
Copyright (c) 2026. All rights reserved.

# The Riccati bounds on the drift transition (`burntransitionv4:scalar`, `transv4:theorem`)

On the transition range `Re z ≥ -ca` (`c ≤ 1`), `|z| ≥ 576a`, with `λ = z - a - μ`:

* `transition_lambda_sector`: `λ` lies in the `1/48`-sector, `|z|/2 ≤ |λ| ≤ 2|z|`.
* `transition_logDeriv_bounds`: on `[0, 1]` the even solutions have no zero,
  `|V(y)| ≤ 12ay + 36√|z|` and `Re V(y) ≥ -(6a/|z|)(12ay + 36√|z|)` (the cone with excess angle
  `O(a/|z|)`).
* `transition_product_rate`: `Re(V₁ + V_E + ay/ν) ≥ (3/4)ay - 432a/√|z|`.
* `transition_robin`: for `b ∈ [3/4, 1]` and `a ≥ 9216`, `Re(V_E(b) + ab/(2d)) ≥ 3a/16` and
  `|V_E(b) + ab/(2d)| ≤ 13a + 36√|z|`; hence `Re θ_c ≥ (3/16)a/P` and `|θ_c| ≤ (13a + 36√|z|)/P`.
-/
import ThermoBlowup.OuterRecessive

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- On the transition range, `λ = z - a - μ` lies in the `1/48`-sector. -/
lemma transition_lambda_sector {z : ℂ} {a μ c : ℝ} (ha : 50 ≤ a) (hc1 : c ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hre : -(c * a) ≤ z.re) (hR : 576 * a ≤ ‖z‖) :
    z - ((a + μ : ℝ) : ℂ) ≠ 0 ∧
      -(1 / 48 * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤ (z - ((a + μ : ℝ) : ℂ)).re ∧
      ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ ∧ ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ ∧
      -(2 * a + 1) ≤ (z - ((a + μ : ℝ) : ℂ)).re ∧ 48 * (2 * a + 1) ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by
  obtain ⟨h1, h2, h3⟩ := lam_shift_bounds (z := z) (by linarith : (0 : ℝ) ≤ a) hμ0 hμ1
  have hl : ‖z‖ / 2 ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by linarith
  have hca : c * a ≤ 1 * a := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have hre' : -(2 * a + 1) ≤ (z - ((a + μ : ℝ) : ℂ)).re := by rw [h3]; linarith
  have h48 : 48 * (2 * a + 1) ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by linarith
  refine ⟨?_, ?_, hl, by linarith, hre', h48⟩
  · intro h; rw [h, norm_zero] at h48; linarith
  · linarith

section Transition

variable {z : ℂ} {a μ c d ε : ℝ} {E : ℝ → ℝ} {g g1 g2 : ℝ → ℂ}

/-- **The transition Riccati bounds** (`burntransitionv4:scalar`): no zero on `[0, 1]`,
`|V(y)| ≤ 12ay + 36√|z|`, and `Re V(y) ≥ -(6a/|z|)(12ay + 36√|z|)`. -/
theorem transition_logDeriv_bounds (ha : 50 ≤ a) (hc1 : c ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    (hS : EvenSol z a μ d E g g1 g2) (hEε : ∀ x, E x ≤ ε) :
    ∀ y ∈ Icc (0 : ℝ) 1, g y ≠ 0 ∧ ‖g1 y / g y‖ ≤ 12 * (a * y) + 36 * √‖z‖ ∧
      -(6 * a / ‖z‖ * (12 * (a * y) + 36 * √‖z‖)) ≤ (g1 y / g y).re := by
  obtain ⟨hl0, hsec, hlz, hlz2, hre', h48⟩ := transition_lambda_sector ha hc1 hμ0 hμ1 hre hR
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hS.hE0 0).trans (hEε 0)
  have hlam8 : 8 * a + 4 * ε ≤ ‖z - ((a + μ : ℝ) : ℂ)‖ := by linarith
  have hroot := riccati_even_root hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hS.hg hS.hg1
    hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  have hsize := riccati_even_size hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hS.hg hS.hg1
    hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hzpos : 0 < ‖z‖ := by linarith
  intro y hy
  obtain ⟨hnz, -, -⟩ := hroot y hy
  have hay : 0 ≤ a * y := mul_nonneg ha0 hy.1
  have hV : ‖g1 y / g y‖ ≤ 12 * (a * y) + 36 * ρ := by
    have h1 := hsize y hy
    have h2 : (a * y) ^ 2 + 4 * d * ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ (a * y + 3 * ρ) ^ 2 := by
      have : 4 * d * ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ 8 * ρ ^ 2 := by
        rw [hρ2]
        have := mul_le_mul_of_nonneg_left hd2 (norm_nonneg (z - ((a + μ : ℝ) : ℂ)))
        nlinarith
      nlinarith
    have h3 : √((a * y) ^ 2 + 4 * d * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤ a * y + 3 * ρ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    have h4 : 6 * √((a * y) ^ 2 + 4 * d * ‖z - ((a + μ : ℝ) : ℂ)‖) / d ≤ 12 * (a * y + 3 * ρ) := by
      rw [div_le_iff₀ hd]
      have h5 := Real.sqrt_nonneg ((a * y) ^ 2 + 4 * d * ‖z - ((a + μ : ℝ) : ℂ)‖)
      nlinarith
    linarith
  refine ⟨hnz, by rw [← hρ]; exact hV, ?_⟩
  -- the cone with the sharp sector constant `(2a + 1)/|λ|`
  have hlampos : 0 < ‖z - ((a + μ : ℝ) : ℂ)‖ := norm_pos_iff.mpr hl0
  have hc' : -((2 * a + 1) / ‖z - ((a + μ : ℝ) : ℂ)‖ * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤
      (z - ((a + μ : ℝ) : ℂ)).re := by
    rw [div_mul_cancel₀ _ hlampos.ne']; exact hre'
  have k := hS.re_lower (c := (2 * a + 1) / ‖z - ((a + μ : ℝ) : ℂ)‖) hd (by positivity)
    (by rw [div_le_one hlampos]; linarith) hc' hy hnz
  have hc6 : (2 * a + 1) / ‖z - ((a + μ : ℝ) : ℂ)‖ ≤ 6 * a / ‖z‖ := by
    rw [div_le_div_iff₀ hlampos hzpos]
    have : 2 * a + 1 ≤ 3 * a := by linarith
    nlinarith
  have k2 : (2 * a + 1) / ‖z - ((a + μ : ℝ) : ℂ)‖ * ‖g1 y / g y‖ ≤
      6 * a / ‖z‖ * (12 * (a * y) + 36 * ρ) :=
    mul_le_mul hc6 hV (norm_nonneg _) (by positivity)
  rw [← hρ]
  linarith

/-- **The rate of the product `g₁H_E`** (`burntransitionv4:scalar`):
`Re(V₁ + V_E + ay/ν) ≥ (3/4)ay - 432a/√|z|`. -/
theorem transition_product_rate {ν : ℝ} {g₁ g₁1 g₁2 : ℝ → ℂ} (ha : 50 ≤ a) (hc1 : c ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    (hS1 : EvenSol z a 0 1 (fun _ => 0) g₁ g₁1 g₁2)
    (hSE : EvenSol z a μ ν E g g1 g2) (hEε : ∀ x, E x ≤ ε) :
    ∀ y ∈ Icc (0 : ℝ) 1, 3 / 4 * (a * y) - 432 * a / √‖z‖ ≤
      ((((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y)).re := by
  have hB1 := transition_logDeriv_bounds (μ := 0) (d := 1) (ε := 0) ha hc1 le_rfl zero_le_one
    (by norm_num) le_rfl zero_le_one hre hR hS1 (fun _ => le_rfl)
  have hBE := transition_logDeriv_bounds ha hc1 hμ0 hμ1 hν1 hν2 hε1 hre hR hSE hEε
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  rw [← hρ] at hB1 hBE ⊢
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hρpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hρ2; linarith
  intro y hy
  have k1 := (hB1 y hy).2.2
  have k2 := (hBE y hy).2.2
  have hay : 0 ≤ a * y := mul_nonneg ha0 hy.1
  have hre_eq : (((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y).re =
      a * y / ν + (g₁1 y / g₁ y).re + (g1 y / g y).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
  rw [hre_eq]
  -- `6a/|z|·12ay ≤ ay/8` and `6a/|z|·36ρ = 216a/ρ`
  have e1 : 6 * a / ‖z‖ * (12 * (a * y) + 36 * ρ) = 72 * a * (a * y) / ‖z‖ + 216 * a / ρ := by
    rw [← hρ2]; field_simp; ring
  have e2 : 72 * a * (a * y) / ‖z‖ ≤ (a * y) / 8 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 72 * (a * y))
    nlinarith
  have hν' : a * y ≤ a * y / ν := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hν2 hay
    linarith
  rw [e1] at k1 k2
  have e3 : 432 * a / ρ = 216 * a / ρ + 216 * a / ρ := by ring
  linarith

/-- **The Robin coefficient on the transition** (`burntransitionv4:scalar`, `transv4:theorem`):
for `b ∈ [3/4, 1]`, `a ≥ 9216`: `Re(V_E(b) + ab/(2d)) ≥ 3a/16` and
`|V_E(b) + ab/(2d)| ≤ 13a + 36√|z|`; thus `Re θ_c ≥ (3/16)a/P`. -/
theorem transition_robin {b : ℝ} (ha : 9216 ≤ a) (hc1 : c ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    (hS : EvenSol z a μ d E g g1 g2) (hEε : ∀ x, E x ≤ ε) (hb1 : 3 / 4 ≤ b) (hb2 : b ≤ 1) :
    3 * a / 16 ≤ (g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)).re ∧
      ‖g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)‖ ≤ 13 * a + 36 * √‖z‖ := by
  have hB := transition_logDeriv_bounds (by linarith) hc1 hμ0 hμ1 hd1 hd2 hε1 hre hR hS hEε
  have hbm : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb2⟩
  obtain ⟨-, hV, hVre⟩ := hB b hbm
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  rw [← hρ] at hV hVre ⊢
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := by linarith
  have hd : 0 < d := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hρbig : 2304 ≤ ρ := by
    have : (2304 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by norm_num) hρ0).mp this
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 (by linarith)
  have hab2 : a * b / 2 ≤ a * b / (2 * d) := div_le_div_of_nonneg_left hab0 (by linarith)
    (by linarith)
  have hab3 : a * b / (2 * d) ≤ a * b := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hab4 : a * b ≤ a := mul_le_of_le_one_right ha0 hb2
  constructor
  · have e1 : 6 * a / ‖z‖ * (12 * (a * b) + 36 * ρ) = 72 * a * (a * b) / ‖z‖ + 216 * a / ρ := by
      rw [← hρ2]; field_simp; ring
    have e2 : 72 * a * (a * b) / ‖z‖ ≤ (a * b) / 8 := by
      rw [div_le_div_iff₀ hzpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 72 * (a * b))
      nlinarith
    have e3 : 216 * a / ρ ≤ 3 * a / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hre_eq : (g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)).re =
        (g1 b / g b).re + a * b / (2 * d) := by
      simp only [Complex.add_re, Complex.ofReal_re]
    rw [hre_eq]
    rw [e1] at hVre
    have hab5 : 3 * a / 4 ≤ a * b := by nlinarith
    linarith
  · calc ‖g1 b / g b + ((a * b / (2 * d) : ℝ) : ℂ)‖
        ≤ ‖g1 b / g b‖ + ‖((a * b / (2 * d) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (12 * (a * b) + 36 * ρ) + a * b := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith
      _ ≤ 13 * a + 36 * ρ := by linarith

end Transition

end ThermoBlowup
