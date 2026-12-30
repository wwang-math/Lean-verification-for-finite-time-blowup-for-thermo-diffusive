/-
Copyright (c) 2026. All rights reserved.

# The outer coefficient in the wider sector (`sectorcoupledv4:outer`)

For `z` in the sector `Re z ≥ -σ|z|` (`σ ≤ 1/192`, i.e. `δ₀` decreased once) above the squared
drift scale, with `λ = z - a`:

* `sector_lam_facts`: `|z|/2 ≤ |λ| ≤ 2|z|` and `Re λ ≥ -|λ|/96`.
* `sector_cout_bounds`: if `(1 - ν)|z| ≥ 497664a²`, `a ≥ 200`, then, given the recessive solution,
  `(1 - ν)/432 ≤ |c_out(z)| ≤ 1536(1 - ν)`.
* `sector_outer_logderivs`: if `|z| ≥ 400a²`, `a ≥ 400`, then on `[3/4, 5/4]`
  `|V₁| + |V_ν| + |U| ≤ 80√|z|` and `|V₁ - U| ≥ √|z|/2`; for all `x ≥ 3/4`,
  `|U(x)| ≤ ax + 2√|z| + 12/x`.
-/
import ThermoBlowup.OuterRecessive

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- The sector facts for `λ = z - a - μ`. -/
lemma sector_lam_facts {z : ℂ} {a μ σ : ℝ} (ha : 1 ≤ a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖) :
    ‖z‖ / 2 ≤ ‖z - (a : ℂ) - (μ : ℂ)‖ ∧ ‖z - (a : ℂ) - (μ : ℂ)‖ ≤ 2 * ‖z‖ ∧
      -(1 / 96 * ‖z - (a : ℂ) - (μ : ℂ)‖) ≤ (z - (a : ℂ) - (μ : ℂ)).re := by
  have e : z - (a : ℂ) - (μ : ℂ) = z - ((a + μ : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  obtain ⟨h1, h2, h3⟩ := lam_shift_bounds (z := z) (by linarith : (0 : ℝ) ≤ a) hμ0 hμ1
  have hz2 : 2 * (a + 1) ≤ ‖z‖ := by nlinarith
  have hσz : σ * ‖z‖ ≤ 1 / 192 * ‖z‖ := mul_le_mul_of_nonneg_right hσ (norm_nonneg z)
  have h194 : 194 * (a + 1) ≤ ‖z‖ := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [h3]
  linarith

section Sector

variable {z : ℂ} {a ν μ σ : ℝ}

/-- **The outer coefficient in the wider sector** (`sectorcoupledv4:outer`): for
`Re z ≥ -σ|z|` (`σ ≤ 1/192`), `(1 - ν)|z| ≥ 497664a²`, `a ≥ 200`, given the recessive solution,
`(1 - ν)/432 ≤ |c_out(z)| ≤ 1536(1 - ν)`. -/
theorem sector_cout_bounds {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = (z - a) * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (z - a - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0)) :
    g1 1 / g 1 - gm1 1 / gm 1 ≠ 0 ∧
      (1 - ν) / 432 ≤ ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ≤ 1536 * (1 - ν) := by
  have ha0 : 0 ≤ a := by linarith
  have hνpos : 0 < 1 - ν := by linarith
  have hzR : 497664 * a ^ 2 ≤ ‖z‖ := by
    have : (1 - ν) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  obtain ⟨hl1, hl2, hsec96⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one hσ hre
    (by have := sq_nonneg a; linarith)
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hl2 hsec96
  have hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖ := by
    have k1 : (1 - ν) * (‖z‖ / 2) ≤ (1 - ν) * ‖z - (a : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hl1 hνpos.le
    have k2 : 248832 * a ≤ 248832 * a ^ 2 := by nlinarith
    linarith
  obtain ⟨hD, hlo, hup⟩ := outer_cout_bounds_sec (lam := z - a) ha hν0 hν1 hμ0 hμ1 hsec96 hM hg
    hg1 hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem hmnz hmlim
  refine ⟨hD, ?_, ?_⟩
  · refine le_trans ?_ hlo
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖z - (a : ℂ)‖ := ⟨_, rfl⟩
    rw [← hρ]
    rw [← hρ] at hl1
    have hρa : a ^ 2 ≤ ρ := by nlinarith
    have hρpos : 0 < ρ := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (a ^ 2 + ρ) ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 hνpos.le
    nlinarith
  · refine hup.trans ?_
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖z - (a : ℂ)‖ := ⟨_, rfl⟩
    rw [← hρ]
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
    have hpos : 0 < (a ^ 2 + ρ) ^ 2 := by
      have : 0 < a ^ 2 := by positivity
      positivity
    rw [div_le_iff₀ hpos]
    have h1 : ρ ^ 2 ≤ (a ^ 2 + ρ) ^ 2 := by nlinarith [sq_nonneg a]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1536 * (1 - ν))
    nlinarith

end Sector

/-- `|v₋(x)| ≤ (ax + |Q(x)|)/2`. -/
lemma rootVm_norm_le' {a x : ℝ} {lam : ℂ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ‖rootVm a lam x‖ ≤ (a * x + ‖rootQ a 1 lam x‖) / 2 := by
  unfold rootVm
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have h3 : ‖-(((a * x : ℝ)) : ℂ) - rootQ a 1 lam x‖ ≤ a * x + ‖rootQ a 1 lam x‖ := by
    calc _ ≤ ‖-(((a * x : ℝ)) : ℂ)‖ + ‖rootQ a 1 lam x‖ := norm_sub_le _ _
      _ = a * x + ‖rootQ a 1 lam x‖ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hx)]
  linarith

/-- `|Q_d(x)| ≤ ax + 3√|z|` when `|λ| ≤ 2|z|`, `d ≤ 1`. -/
lemma rootQ_norm_le_sector {a d x : ℝ} {lam z : ℂ} (ha : 0 ≤ a) (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : 0 ≤ x) (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hl : ‖lam‖ ≤ 2 * ‖z‖) :
    ‖rootQ a d lam x‖ ≤ a * x + 3 * √‖z‖ := by
  have k := rootQ_norm_sq_le (a := a) hd (by norm_num) (by norm_num) hsec x
  have hρ2 : (√‖z‖) ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have hρ0 := Real.sqrt_nonneg ‖z‖
  have hax : 0 ≤ a * x := mul_nonneg ha hx
  have h4 : 4 * d * ‖lam‖ ≤ 8 * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hd1 (norm_nonneg lam); nlinarith
  have : ‖rootQ a d lam x‖ ^ 2 ≤ (a * x + 3 * √‖z‖) ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp this

/-- The size of an even logarithmic derivative from its root error. -/
lemma sector_V_bound {a d x ρ : ℝ} {l V : ℂ} (ha0 : 0 ≤ a) (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1)
    (hx0 : 0 ≤ x) (hx : x ≤ 5 / 4) (hρa : 20 * a ≤ ρ)
    (hsl : -(1 / 48 * ‖l‖) ≤ l.re) (hQ : ‖rootQ a d l x‖ ≤ a * x + 3 * ρ)
    (hb : ‖V - rootV a d l x‖ ≤ 4 * (‖rootQ a d l x‖ / d)) : ‖V‖ ≤ 37 * ρ := by
  have hd : 0 < d := by linarith
  have hvn := rootV_norm_le (a := a) hd (by norm_num) (by norm_num) hsl hx0 ha0
  rw [mul_div_assoc] at hvn
  have k := norm_sub_norm_le V (rootV a d l x)
  have hQd : ‖rootQ a d l x‖ / d ≤ 2 * ‖rootQ a d l x‖ := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ 2 * ‖rootQ a d l x‖)
    linarith
  have hax : a * x ≤ 5 / 4 * a := by
    have := mul_le_mul_of_nonneg_left hx ha0; linarith
  linarith

/-- The even-root error past `x = 3/4` is at most `r/4`, `r = √(2|λ|)`. -/
lemma sector_e1_bound {a r x L E1 : ℝ} (ha0 : 0 ≤ a) (hx : 3 / 4 ≤ x) (hr0 : 0 ≤ r)
    (hr8000 : 8000 ≤ r) (hr2 : r ^ 2 = 2 * 1 * L) (hL : 0 ≤ L) (ha : 64 * a ≤ L)
    (hE : E1 ≤ √(L / 1) * Real.exp (-(r / (8 * 1) * x)) + 8 * (2 * a + 0) / r) :
    E1 ≤ r / 4 := by
  have hsq : √(L / 1) ≤ r := by
    rw [div_one, show r = √(r ^ 2) from (Real.sqrt_sq hr0).symm]
    apply Real.sqrt_le_sqrt; rw [hr2]; linarith
  have hexp : Real.exp (-(r / (8 * 1) * x)) ≤ 1 / 8 := by
    have k3 : 3 ≤ r / (8 * 1) * x := by
      have h1 : 1000 ≤ r / (8 * 1) := by rw [le_div_iff₀ (by norm_num)]; linarith
      have := mul_le_mul h1 hx (by norm_num) (by linarith)
      linarith
    have k4 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ r / (8 * 1) * x)
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hterm2 : 8 * (2 * a + 0) / r ≤ r / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num), ← sq, hr2]
    linarith
  have hterm1 : √(L / 1) * Real.exp (-(r / (8 * 1) * x)) ≤ r * (1 / 8) :=
    mul_le_mul hsq hexp (Real.exp_pos _).le hr0
  linarith

section Sector2

variable {z : ℂ} {a ν μ σ : ℝ}

/-- **The outer logarithmic derivatives in the wider sector** (`sectorcoupledv4:outer`): for
`Re z ≥ -σ|z|` (`σ ≤ 1/192`), `|z| ≥ 400a²`, `a ≥ 400`: on `[3/4, 5/4]`,
`|V₁| + |V_ν| + |U| ≤ 80√|z|` and `|V₁ - U| ≥ √|z|/2`; for `x ≥ 3/4`,
`|U(x)| ≤ ax + 2√|z| + 12/x`. -/
theorem sector_outer_logderivs {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ}
    (ha : 400 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) (5 / 4), g2 x + (a * x : ℝ) * g1 x = (z - a) * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) (5 / 4), (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x =
      (z - a - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 3 / 4 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 3 / 4 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0)) :
    (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4),
        ‖g1 x / g x‖ + ‖h1 x / h x‖ + ‖gm1 x / gm x‖ ≤ 80 * √‖z‖ ∧
          √‖z‖ / 2 ≤ ‖g1 x / g x - gm1 x / gm x‖) ∧
      ∀ x, 3 / 4 ≤ x → ‖gm1 x / gm x‖ ≤ a * x + 2 * √‖z‖ + 12 / x := by
  have ha0 : 0 ≤ a := by linarith
  have hν : 0 < ν := by linarith
  -- the parameters `λ₁ = z - a`, `λ_ν = z - a - μ`
  obtain ⟨hl1, hl2, hs1⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one hσ
    hre hR
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hl2 hs1
  obtain ⟨hlν1, hlν2, hsν⟩ := sector_lam_facts (a := a) (μ := μ) (by linarith) hμ0 hμ1 hσ hre hR
  have hsec1 : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  have hsecν : -(1 / 48 * ‖z - (a : ℂ) - (μ : ℂ)‖) ≤ (z - (a : ℂ) - (μ : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ) - (μ : ℂ))]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hρa : 20 * a ≤ ρ := by
    have : (20 * a) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by positivity) hρ0).mp this
  have hl0 : z - (a : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl1; nlinarith
  have hlν0 : z - (a : ℂ) - (μ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlν1; nlinarith
  have hl8 : 8 * a + 4 * 0 ≤ ‖z - (a : ℂ)‖ := by nlinarith
  have hl8ν : 8 * a + 4 * 0 ≤ ‖z - (a : ℂ) - (μ : ℂ)‖ := by nlinarith
  -- the even solutions on `[0, 5/4]`
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) (5 / 4), ((1 : ℝ) : ℂ) * g2 x + (a * x : ℝ) * g1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * g x = (z - (a : ℂ)) * g x := by
    intro x hx; have := hodeg x hx
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hodeh' : ∀ x ∈ Icc (0 : ℝ) (5 / 4), (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * h x = (z - (a : ℂ) - (μ : ℂ)) * h x := by
    intro x hx; have := hodeh x hx
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hr1 := riccati_even_root (E := fun _ => 0) (ε := 0) one_pos ha0 (by norm_num) (by norm_num)
    hsec1 hl0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeg'
    hneug hg0
  have hrν := riccati_even_root (E := fun _ => 0) (ε := 0) hν ha0 (by norm_num) (by norm_num)
    hsecν hlν0 hl8ν hh hh1 hhc hh1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeh'
    hneuh hh0
  -- the recessive solution on `[3/4, ∞)`
  have hrm := recessive_error_bound (x₁ := 3 / 4) (by norm_num) (by norm_num) (by nlinarith)
    hsec1 hl0 hm hm1 hmc hm1c hodem hmnz hmlim
  -- (c)
  have hU : ∀ x, 3 / 4 ≤ x → ‖gm1 x / gm x‖ ≤ a * x + 3 / 2 * ρ + 12 / x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have k1 := hrm x hx
    have k2 := rootVm_norm_le' (lam := z - (a : ℂ)) ha0 hx0
    have k3 := rootQ_norm_le_sector (z := z) ha0 one_pos le_rfl hx0 hsec1 hl2
    rw [← hρ] at k3
    have k4 := norm_sub_norm_le (gm1 x / gm x) (rootVm a (z - (a : ℂ)) x)
    linarith
  refine ⟨?_, fun x hx => by have := hU x hx; rw [← hρ]; linarith⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxm : x ∈ Icc (0 : ℝ) (5 / 4) := ⟨hx0, hx.2⟩
  obtain ⟨hgx, hb1, hb1'⟩ := hr1 x hxm
  obtain ⟨hhx, hbν, -⟩ := hrν x hxm
  have hax : a * x ≤ 5 / 4 * a := by nlinarith [hx.2]
  have hax0 : 0 ≤ a * x := mul_nonneg ha0 hx0
  -- sizes of `V₁`, `V_ν`
  have hQ1x := rootQ_norm_le_sector (z := z) ha0 one_pos le_rfl hx0 hsec1 hl2
  have hQνx := rootQ_norm_le_sector (z := z) ha0 hν hν1 hx0 hsecν hlν2
  rw [← hρ] at hQ1x hQνx
  have hV1 : ‖g1 x / g x‖ ≤ 37 * ρ :=
    sector_V_bound ha0 (by norm_num) le_rfl hx0 hx.2 hρa hsec1 hQ1x (by simpa using hb1)
  have hVν : ‖h1 x / h x‖ ≤ 37 * ρ := sector_V_bound ha0 hν0 hν1 hx0 hx.2 hρa hsecν hQνx hbν
  have hUx := hU x hx.1
  have h12 : 12 / x ≤ 16 := by
    rw [div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1]
  have h16 : 16 ≤ ρ / 4 := by linarith
  have hax' : a * x ≤ ρ / 16 := by linarith
  refine ⟨by rw [← hρ]; linarith, ?_⟩
  -- `V₁ - U = Q₁ + e₁ - e₋`
  have hdiff : rootV a 1 (z - (a : ℂ)) x - rootVm a (z - (a : ℂ)) x = rootQ a 1 (z - (a : ℂ)) x := by
    unfold rootV rootVm; push_cast; ring
  have hdec : g1 x / g x - gm1 x / gm x = rootQ a 1 (z - (a : ℂ)) x +
      (g1 x / g x - rootV a 1 (z - (a : ℂ)) x) - (gm1 x / gm x - rootVm a (z - (a : ℂ)) x) := by
    rw [← hdiff]; ring
  rw [hdec, ← hρ]
  have hQlo := (rootQ_norm_lower (a := a) one_pos (by norm_num) (by norm_num) hsec1 x).1
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * 1 * ‖z - (a : ℂ)‖) := ⟨_, rfl⟩
  rw [← hr] at hQlo hb1'
  have hr2 : r ^ 2 = 2 * 1 * ‖z - (a : ℂ)‖ := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrρ : ρ ≤ r := (sq_le_sq₀ hρ0 hr0).mp (by rw [hr2, hρ2]; linarith)
  -- `|e₁(x)| ≤ r/4`
  have hL64 : 64 * a ≤ ‖z - (a : ℂ)‖ := by nlinarith
  have he1 : ‖g1 x / g x - rootV a 1 (z - (a : ℂ)) x‖ ≤ r / 4 :=
    sector_e1_bound ha0 hx.1 hr0 (by linarith) hr2 (norm_nonneg _) hL64 hb1'
  have hem : ‖gm1 x / gm x - rootVm a (z - (a : ℂ)) x‖ ≤ 16 := (hrm x hx.1).trans h12
  have htri1 := norm_sub_norm_le (rootQ a 1 (z - (a : ℂ)) x +
    (g1 x / g x - rootV a 1 (z - (a : ℂ)) x)) (gm1 x / gm x - rootVm a (z - (a : ℂ)) x)
  have htri2 := norm_sub_norm_le (rootQ a 1 (z - (a : ℂ)) x)
    (-(g1 x / g x - rootV a 1 (z - (a : ℂ)) x))
  rw [sub_neg_eq_add, norm_neg] at htri2
  linarith

end Sector2

/-- A strip `Re z ≥ -ca` (`c ≤ 1`) above `|z| ≥ 192a` lies in the sector `Re z ≥ -|z|/192`. -/
lemma strip_in_sector {z : ℂ} {a c : ℝ} (ha : 0 ≤ a) (hc1 : c ≤ 1) (hre : -(c * a) ≤ z.re)
    (hR : 192 * a ≤ ‖z‖) : -(1 / 192 * ‖z‖) ≤ z.re := by
  have : c * a ≤ 1 * a := mul_le_mul_of_nonneg_right hc1 ha
  linarith

/-- The even-root error past `x = 3/4`, for general `d ∈ [1/2, 1]`: at most `r/(8d)`,
`r = √(2d|λ|)`. -/
lemma sector_e_bound {a d r x L E1 : ℝ} (ha0 : 0 ≤ a) (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1)
    (hx : 3 / 4 ≤ x) (hr0 : 0 ≤ r) (hr64 : 64 ≤ r) (hr2 : r ^ 2 = 2 * d * L) (hL : 0 ≤ L)
    (ha : 128 * a ≤ L)
    (hE : E1 ≤ √(L / d) * Real.exp (-(r / (8 * d) * x)) + 8 * (2 * a + 0) / r) :
    E1 ≤ r / (8 * d) := by
  have hd : 0 < d := by linarith
  have hsq : √(L / d) ≤ r / d := by
    rw [show r / d = √((r / d) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_pow, hr2, div_le_div_iff₀ hd (by positivity)]
    nlinarith
  have hexp : Real.exp (-(r / (8 * d) * x)) ≤ 1 / 16 := by
    have k3 : 6 ≤ r / (8 * d) * x := by
      have h1 : 8 ≤ r / (8 * d) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have := mul_le_mul h1 hx (by norm_num) (by linarith)
      linarith
    have k4 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ r / (8 * d) * x)
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hterm2 : 8 * (2 * a + 0) / r ≤ r / (16 * d) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : 8 * (2 * a + 0) * (16 * d) = 256 * a * d := by ring
    rw [this]
    have h1 : r * r = 2 * d * L := by rw [← sq]; exact hr2
    rw [h1]
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * d)
    nlinarith
  have hterm1 : √(L / d) * Real.exp (-(r / (8 * d) * x)) ≤ r / d * (1 / 16) :=
    mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
  have e : r / d * (1 / 16) = r / (16 * d) := by field_simp
  have e2 : r / (16 * d) + r / (16 * d) = r / (8 * d) := by field_simp; ring
  linarith

/-- **The unrotated Robin bound past `3/4`** (`largeinterv4:lower`, `nativesectorv4:robin`): for an
even solution `dg'' + axg' = λg` on `[0, X]` with `λ` in the `1/48`-sector,
`|z|/2 ≤ |λ| ≤ 2|z|`, `|z| ≥ 400a²`, `a ≥ 400`: for `x ∈ [3/4, min(X, 5/4)]`,
`Re(V(x) + ax/(2d)) ≥ √|z|/16` and `|V(x) + ax/(2d)| ≤ 38√|z|`. -/
theorem sector_robin_real {z lam : ℂ} {a d X x : ℝ} {g g1 g2 : ℝ → ℂ}
    (ha : 400 ≤ a) (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hl1 : ‖z‖ / 2 ≤ ‖lam‖) (hl2 : ‖lam‖ ≤ 2 * ‖z‖)
    (hR : 400 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hode : ∀ x ∈ Icc (0 : ℝ) X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) (hx1 : 3 / 4 ≤ x) (hx2 : x ≤ 5 / 4) (hxX : x ≤ X) :
    √‖z‖ / 16 ≤ (g1 x / g x + ((a * x / (2 * d) : ℝ) : ℂ)).re ∧
      ‖g1 x / g x + ((a * x / (2 * d) : ℝ) : ℂ)‖ ≤ 38 * √‖z‖ := by
  have ha0 : 0 ≤ a := by linarith
  have hd : 0 < d := by linarith
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hρa : 20 * a ≤ ρ := by
    have : (20 * a) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by positivity) hρ0).mp this
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl1; nlinarith
  have hl8 : 8 * a + 4 * 0 ≤ ‖lam‖ := by nlinarith
  have hode' : ∀ x ∈ Icc (0 : ℝ) X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * g x = lam * g x := by
    intro x hx; have := hode x hx
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hr := riccati_even_root (E := fun _ => 0) (ε := 0) hd ha0 (by norm_num) (by norm_num)
    hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hode'
    hneu hg0
  obtain ⟨-, hb, hb'⟩ := hr x ⟨hx0, hxX⟩
  have hQ := rootQ_norm_le_sector (z := z) ha0 hd hd2 hx0 hsec hl2
  rw [← hρ] at hQ ⊢
  have hV := sector_V_bound ha0 hd1 hd2 hx0 hx2 hρa hsec hQ hb
  obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) hd (by norm_num) (by norm_num) hsec x
  have hQlo := (rootQ_norm_lower (a := a) hd (by norm_num) (by norm_num) hsec x).1
  obtain ⟨r, hr'⟩ : ∃ r, r = √(2 * d * ‖lam‖) := ⟨_, rfl⟩
  rw [← hr'] at hQlo hb'
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := by rw [hr']; exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := by rw [hr']; exact Real.sqrt_nonneg _
  have hrρ : ρ / 2 ≤ r := by
    have : (ρ / 2) ^ 2 ≤ r ^ 2 := by
      rw [hr2, div_pow, hρ2]
      have := mul_le_mul_of_nonneg_right hd1 (norm_nonneg lam)
      nlinarith
    exact (sq_le_sq₀ (by positivity) hr0).mp this
  have hL128 : 128 * a ≤ ‖lam‖ := by nlinarith
  have he := sector_e_bound ha0 hd1 hd2 hx1 hr0 (by linarith) hr2 (norm_nonneg _) hL128 hb'
  -- `V + ax/(2d) = Q/(2d) + e`
  have hdec : g1 x / g x + ((a * x / (2 * d) : ℝ) : ℂ) =
      rootQ a d lam x / ((2 * d : ℝ) : ℂ) + (g1 x / g x - rootV a d lam x) := by
    unfold rootV
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    push_cast
    field_simp
    ring
  have hax : a * x ≤ 5 / 4 * a := by
    have := mul_le_mul_of_nonneg_left hx2 ha0; linarith
  constructor
  · rw [hdec, Complex.add_re, Complex.div_ofReal_re]
    have k1 := (abs_le.mp (Complex.abs_re_le_norm (g1 x / g x - rootV a d lam x))).1
    have k2 : r / (4 * d) ≤ (rootQ a d lam x).re / (2 * d) := by
      calc r / (4 * d) = (r / 2) / (2 * d) := by field_simp; ring
        _ ≤ (rootQ a d lam x).re / (2 * d) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    have k3 : r / (8 * d) = r / (4 * d) - r / (8 * d) := by field_simp; ring
    have k4 : ρ / 16 ≤ r / (8 * d) := by
      calc ρ / 16 = (ρ / 2) / 8 := by ring
        _ ≤ r / 8 := by linarith
        _ ≤ r / (8 * d) := div_le_div_of_nonneg_left hr0 (by positivity) (by linarith)
    linarith
  · calc ‖g1 x / g x + ((a * x / (2 * d) : ℝ) : ℂ)‖
        ≤ ‖g1 x / g x‖ + ‖((a * x / (2 * d) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 37 * ρ + 5 / 4 * a := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have : a * x / (2 * d) ≤ a * x := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg ha0 hx0)
            nlinarith [mul_nonneg ha0 hx0]
          linarith
      _ ≤ 38 * ρ := by linarith

end ThermoBlowup
