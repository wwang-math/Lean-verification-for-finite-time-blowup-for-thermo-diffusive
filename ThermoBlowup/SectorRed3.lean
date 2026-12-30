/-
# Task P (round 5), M2 part 1: the rank-one inputs of the sector reduction

In the proof of `sectorcoupledv4:reduction` the rank-one term `c_out(z)w⟨ϑw, ·⟩` comes from the
exact cut coefficient `ĉ(x) = (V_ν − V₁)/(V₁ − U)` at the cold cut `x_c`; the paper states:
"Lemma `sectorcoupledv4:outer` gives the unchanged `O(√R)` logarithmic-derivative bounds near
`x = 1`. Their Riccati equations give `O(R)` derivative bounds. Thus the exact cold coefficient
`ĉ` differs from `c_out(z)` by `O(κZ)`". This file proves these inputs on the wider sector
`Re z ≥ −σ|z|` (`σ ≤ 1/192`), `|z| ≥ 400a²`, `a ≥ 400`:

* `sector_even_ne_zero`: the even series solutions `g = serSol 1 a 0 (z − a)` and
  `h = serSol ν a 0 (z − a − μ)` have no zero on `[0, 1]` (the cold ratio bound with `E = 0`);
* `sector_chatC_lipschitz`: `|ĉ(x) − ĉ(1)| ≤ 2²²√|z|(1 − x)` for `x ∈ [3/4, 1]`;
* `sector_rank_inputs`: at a cut `x_c ∈ [3/4, 1]`, `g(x_c) ≠ 0`, `V₁(x_c) − U(x_c) ≠ 0`,
  `|ĉ(x_c) − c_out(z)| ≤ 2²²√|z|(1 − x_c)` (with `c_out = ĉ(1)`), and
  `|c_out(z)| ≤ 1536(1 − ν)`.

With `1 − x_c = (Z + c₀)/P` this is `|ĉ(x_c) − c_out| ≤ CκZ`, `κ = √|z|/P`.
-/
import ThermoBlowup.GreenIdent8
import ThermoBlowup.SectorOuter
import ThermoBlowup.RedOuterLocal

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup.SectorRed

/-- The norm of a Riccati right-hand side: `|(λ − tV)/d − V²| ≤ 2(|λ| + t|V|) + |V|²` for
`d ≥ 1/2`, `t ≥ 0`. -/
lemma riccati_rhs_le {lam V : ℂ} {d t : ℝ} (hd : 1 / 2 ≤ d) (ht : 0 ≤ t) :
    ‖(lam - (t : ℂ) * V) / (d : ℂ) - V ^ 2‖ ≤ 2 * (‖lam‖ + t * ‖V‖) + ‖V‖ ^ 2 := by
  have hd0 : 0 < d := by linarith
  have h1 : ‖(lam - (t : ℂ) * V) / (d : ℂ)‖ ≤ 2 * (‖lam‖ + t * ‖V‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0, div_le_iff₀ hd0]
    have h2 : ‖lam - (t : ℂ) * V‖ ≤ ‖lam‖ + t * ‖V‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have h3 : 0 ≤ ‖lam‖ + t * ‖V‖ := by positivity
    nlinarith
  calc ‖(lam - (t : ℂ) * V) / (d : ℂ) - V ^ 2‖ ≤ ‖(lam - (t : ℂ) * V) / (d : ℂ)‖ + ‖V ^ 2‖ :=
        norm_sub_le _ _
    _ ≤ 2 * (‖lam‖ + t * ‖V‖) + ‖V‖ ^ 2 := by rw [norm_pow]; linarith

/-- **The even series solutions have no zero on `[0, 1]`** in the sector (the cold ratio bound
with `E = 0`). -/
theorem sector_even_ne_zero {z : ℂ} {a d μ σ : ℝ} (ha : 4 ≤ a) (hd : 1 / 2 ≤ d) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : serSol d a 0 (z - a - μ) x ≠ 0 := by
  have hd0 : 0 < d := by linarith
  have h := GreenIdent.cold_ratio_bound (E := fun _ => 0) (ε := 0) (X := 1)
    (g := serSol d a 0 (z - a - μ)) (g1 := serSol1 d a 0 (z - a - μ))
    (g2 := serSol2 d a 0 (z - a - μ)) ha hσ hμ0 hμ1 hd zero_le_one hre hR zero_le_one le_rfl
    (fun x => serSol_hasDerivAt hd0 a (by norm_num) _ x)
    (fun x => serSol1_hasDerivAt hd0 a (by norm_num) _ x) continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun x _ => by
      have := serSol_ode hd0 a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
      push_cast at this ⊢
      linear_combination this)
    (serSol1_even_zero d a _) (serSol_even_zero d a _)
  exact h.1 x hx

set_option maxHeartbeats 1000000 in
/-- **The Lipschitz bound of the cut coefficient in the sector**:
`|ĉ(x) − ĉ(1)| ≤ 2²²√|z|(1 − x)` for `x ∈ [3/4, 1]`. -/
theorem sector_chatC_lipschitz {z : ℂ} {a ν μ σ : ℝ} {gm gm1 gm2 : ℝ → ℂ}
    (ha : 400 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 3 / 4 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 3 / 4 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) 1) :
    ‖chatC a ν μ z gm gm1 x - chatC a ν μ z gm gm1 1‖ ≤ 2 ^ 22 * √‖z‖ * (1 - x) := by
  have ha0 : 0 ≤ a := by linarith
  have hν : 0 < ν := by linarith
  have hσ' : σ ≤ 1 / 96 := by linarith
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by nlinarith
  -- the even series solutions
  set g := serSol 1 a 0 (z - a) with hgd
  set g1 := serSol1 1 a 0 (z - a) with hg1d
  set g2 := serSol2 1 a 0 (z - a) with hg2d
  set h := serSol ν a 0 (z - a - μ) with hhd
  set h1 := serSol1 ν a 0 (z - a - μ) with hh1d
  set h2 := serSol2 ν a 0 (z - a - μ) with hh2d
  have hgD : ∀ x, HasDerivAt g (g1 x) x := fun x => serSol_hasDerivAt one_pos a (by norm_num) _ x
  have hg1D : ∀ x, HasDerivAt g1 (g2 x) x :=
    fun x => serSol1_hasDerivAt one_pos a (by norm_num) _ x
  have hhD : ∀ x, HasDerivAt h (h1 x) x := fun x => serSol_hasDerivAt hν a (by norm_num) _ x
  have hh1D : ∀ x, HasDerivAt h1 (h2 x) x := fun x => serSol1_hasDerivAt hν a (by norm_num) _ x
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hgD x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.mpr fun x => (hg1D x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hhD x).continuousAt
  have hh1c : Continuous h1 := continuous_iff_continuousAt.mpr fun x => (hh1D x).continuousAt
  have hodeg : ∀ x ∈ Icc (0 : ℝ) (5 / 4), g2 x + (a * x : ℝ) * g1 x = (z - a) * g x := by
    intro x _
    have := serSol_ode one_pos a (by norm_num : (0 : ℕ) ≤ 1) (z - a) x
    push_cast at this ⊢
    linear_combination this
  have hodeh : ∀ x ∈ Icc (0 : ℝ) (5 / 4), (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x =
      (z - a - μ) * h x := by
    intro x _
    have := serSol_ode hν a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
    push_cast at this ⊢
    linear_combination this
  obtain ⟨hb, -⟩ := sector_outer_logderivs ha hν0 hν1 hμ0 hμ1 hσ hre hR hgD hg1D hgc hg1c hodeg
    (serSol1_even_zero 1 a _) (serSol_even_zero 1 a _) hhD hh1D hhc hh1c hodeh
    (serSol1_even_zero ν a _) (serSol_even_zero ν a _) hm hm1 hmc hm1c hodem hmnz hmlim
  -- no zeros on `[0, 1]`
  have hgnz : ∀ y ∈ Icc (0 : ℝ) 1, g y ≠ 0 := fun y hy => by
    have := sector_even_ne_zero (d := 1) (μ := 0) (by linarith) (by norm_num) le_rfl
      zero_le_one hσ' hre hR196 hy
    simpa [hgd] using this
  have hhnz : ∀ y ∈ Icc (0 : ℝ) 1, h y ≠ 0 := fun y hy =>
    sector_even_ne_zero (d := ν) (μ := μ) (by linarith) hν0 hμ0 hμ1 hσ' hre hR196 hy
  -- the sizes
  obtain ⟨hl1, hl2, -⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one hσ
    hre hR
  obtain ⟨hlν1, hlν2, -⟩ := sector_lam_facts (a := a) (μ := μ) (by linarith) hμ0 hμ1 hσ hre hR
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hl2
  set ρ := √‖z‖ with hρd
  have hρ2 : ρ ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρa : 20 * a ≤ ρ := by
    have : (20 * a) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by positivity) hρ0).mp this
  have hρpos : 0 < ρ := by linarith
  -- the functions
  set V1 : ℝ → ℂ := fun y => evenV 1 a (z - a) y with hV1d
  set Vn : ℝ → ℂ := fun y => evenV ν a (z - a - μ) y with hVnd
  set U : ℝ → ℂ := fun y => gm1 y / gm y with hUd
  have hV1g : ∀ y, V1 y = g1 y / g y := fun y => rfl
  have hVnh : ∀ y, Vn y = h1 y / h y := fun y => rfl
  have hc : chatC a ν μ z gm gm1 = fun y => (Vn y - V1 y) / (V1 y - U y) := by
    funext y; rfl
  -- the explicit derivative
  set V1d : ℝ → ℂ := fun y => (z - (a : ℂ) - ((a * y : ℝ) : ℂ) * evenV 1 a (z - a) y) /
    ((1 : ℝ) : ℂ) - evenV 1 a (z - a) y ^ 2 with hV1dd
  set Vnd : ℝ → ℂ := fun y => (z - (a : ℂ) - (μ : ℂ) - ((a * y : ℝ) : ℂ) *
    evenV ν a (z - a - μ) y) / (ν : ℂ) - evenV ν a (z - a - μ) y ^ 2 with hVndd
  set Ud : ℝ → ℂ := fun y => z - (a : ℂ) - ((a * y : ℝ) : ℂ) * (gm1 y / gm y) -
    (gm1 y / gm y) ^ 2 with hUdd
  set cd : ℝ → ℂ := fun y => ((Vnd y - V1d y) * (V1 y - U y) - (Vn y - V1 y) * (V1d y - Ud y)) /
    (V1 y - U y) ^ 2 with hcdd
  -- the derivative and its bound on `[3/4, 1]`
  have hder : ∀ y ∈ Icc (3 / 4 : ℝ) 1, HasDerivAt (chatC a ν μ z gm gm1) (cd y) y ∧
      ‖cd y‖ ≤ 2 ^ 22 * ρ := by
    intro y hy
    have hy0 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    have hy54 : y ∈ Icc (3 / 4 : ℝ) (5 / 4) := ⟨hy.1, by linarith [hy.2]⟩
    obtain ⟨hsum, hsep⟩ := hb y hy54
    have hUy : U y = gm1 y / gm y := rfl
    rw [← hV1g, ← hVnh, ← hUy] at hsum
    rw [← hV1g, ← hUy] at hsep
    have hV1b : ‖V1 y‖ ≤ 80 * ρ := by linarith [norm_nonneg (Vn y), norm_nonneg (U y)]
    have hVnb : ‖Vn y‖ ≤ 80 * ρ := by linarith [norm_nonneg (V1 y), norm_nonneg (U y)]
    have hUb : ‖U y‖ ≤ 80 * ρ := by linarith [norm_nonneg (V1 y), norm_nonneg (Vn y)]
    have hD0 : V1 y - U y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsep; linarith
    -- the Riccati derivatives
    have dV1 := hasDerivAt_evenV (a := a) one_pos (z - a) (hgnz y hy0)
    have dVn := hasDerivAt_evenV (a := a) hν (z - a - μ) (hhnz y hy0)
    have dU := hasDerivAt_recU (a := a) (hm y) (hm1 y) (hodem y hy.1) (hmnz y hy.1)
    have hq := (dVn.sub dV1).div (dV1.sub dU) hD0
    refine ⟨by rw [hc]; exact hq, ?_⟩
    -- sizes of the derivatives
    have hay : a * y ≤ ρ / 20 := by
      have : a * y ≤ a * 1 := mul_le_mul_of_nonneg_left hy.2 ha0
      linarith
    have hay0 : 0 ≤ a * y := by nlinarith [hy.1]
    have r1 := riccati_rhs_le (lam := z - a) (V := evenV 1 a (z - a) y) (d := 1) (t := a * y)
      (by norm_num) hay0
    have rn := riccati_rhs_le (lam := z - a - μ) (V := evenV ν a (z - a - μ) y) (d := ν)
      (t := a * y) hν0 hay0
    have rU := riccati_rhs_le (lam := z - a) (V := gm1 y / gm y) (d := 1) (t := a * y)
      (by norm_num) hay0
    simp only [Complex.ofReal_one, div_one] at rU
    have hl1' : ‖z - (a : ℂ)‖ ≤ 2 * ρ ^ 2 := by rw [hρ2]; exact hl2
    have hln' : ‖z - (a : ℂ) - (μ : ℂ)‖ ≤ 2 * ρ ^ 2 := by rw [hρ2]; exact hlν2
    have e1 : ∀ V : ℂ, ‖V‖ ≤ 80 * ρ → 2 * (2 * ρ ^ 2 + a * y * ‖V‖) + ‖V‖ ^ 2 ≤ 6500 * ρ ^ 2 := by
      intro V hV
      have h1 : a * y * ‖V‖ ≤ ρ / 20 * (80 * ρ) :=
        mul_le_mul hay hV (norm_nonneg _) (by positivity)
      have h2 : ‖V‖ ^ 2 ≤ (80 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
      nlinarith
    have dV1b : ‖V1d y‖ ≤ 6500 * ρ ^ 2 := by
      have := e1 _ hV1b
      show ‖(z - (a : ℂ) - ((a * y : ℝ) : ℂ) * evenV 1 a (z - a) y) / ((1 : ℝ) : ℂ) -
        evenV 1 a (z - a) y ^ 2‖ ≤ _
      linarith [r1, hl1']
    have dVnb : ‖Vnd y‖ ≤ 6500 * ρ ^ 2 := by
      have := e1 _ hVnb
      show ‖(z - (a : ℂ) - (μ : ℂ) - ((a * y : ℝ) : ℂ) * evenV ν a (z - a - μ) y) / (ν : ℂ) -
        evenV ν a (z - a - μ) y ^ 2‖ ≤ _
      linarith [rn, hln']
    have dUb : ‖Ud y‖ ≤ 6500 * ρ ^ 2 := by
      have := e1 _ hUb
      show ‖z - (a : ℂ) - ((a * y : ℝ) : ℂ) * (gm1 y / gm y) - (gm1 y / gm y) ^ 2‖ ≤ _
      linarith [rU, hl1']
    -- the quotient
    have hN'b : ‖Vnd y - V1d y‖ ≤ 13000 * ρ ^ 2 := (norm_sub_le _ _).trans (by linarith)
    have hD'b : ‖V1d y - Ud y‖ ≤ 13000 * ρ ^ 2 := (norm_sub_le _ _).trans (by linarith)
    have hNb : ‖Vn y - V1 y‖ ≤ 80 * ρ :=
      (norm_sub_le _ _).trans (by linarith [norm_nonneg (U y)])
    have hDb : ρ / 2 ≤ ‖V1 y - U y‖ := hsep
    have hDpos : 0 < ‖V1 y - U y‖ := by linarith
    show ‖((Vnd y - V1d y) * (V1 y - U y) - (Vn y - V1 y) * (V1d y - Ud y)) /
      (V1 y - U y) ^ 2‖ ≤ 2 ^ 22 * ρ
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have t1 : ‖(Vnd y - V1d y) * (V1 y - U y) - (Vn y - V1 y) * (V1d y - Ud y)‖ ≤
        ‖Vnd y - V1d y‖ * ‖V1 y - U y‖ + ‖Vn y - V1 y‖ * ‖V1d y - Ud y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
    have t2 : ‖Vnd y - V1d y‖ * ‖V1 y - U y‖ ≤ 13000 * ρ ^ 2 * ‖V1 y - U y‖ :=
      mul_le_mul_of_nonneg_right hN'b (norm_nonneg _)
    have t3 : ‖Vn y - V1 y‖ * ‖V1d y - Ud y‖ ≤ 80 * ρ * (13000 * ρ ^ 2) :=
      mul_le_mul hNb hD'b (norm_nonneg _) (by positivity)
    -- `13000ρ²d ≤ 2¹⁵ρd²` and `80·13000ρ³ ≤ (2²² − 2¹⁵)ρd²` for `d ≥ ρ/2`
    have t4 : 13000 * ρ ^ 2 * ‖V1 y - U y‖ ≤ 2 ^ 15 * ρ * ‖V1 y - U y‖ ^ 2 := by
      have h1 : 13000 * ρ ≤ 2 ^ 15 * ‖V1 y - U y‖ := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ0 (norm_nonneg (V1 y - U y)))
      nlinarith
    have t5 : 80 * ρ * (13000 * ρ ^ 2) ≤ (2 ^ 22 - 2 ^ 15) * ρ * ‖V1 y - U y‖ ^ 2 := by
      have h1 : ρ ^ 2 / 4 ≤ ‖V1 y - U y‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hDb 2
        nlinarith
      have h2 : 80 * 13000 * ρ ^ 2 ≤ (2 ^ 22 - 2 ^ 15) * ‖V1 y - U y‖ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hρ0]
    nlinarith
  -- the mean value inequality on `[x, 1]`
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := chatC a ν μ z gm gm1)
    (a := x) (b := 1) (C := 2 ^ 22 * ρ) (f' := cd)
    (fun y hy => (hder y ⟨le_trans hx.1 hy.1, hy.2⟩).1.hasDerivWithinAt)
    (fun y hy => (hder y ⟨le_trans hx.1 hy.1, hy.2.le⟩).2) 1 ⟨hx.2, le_rfl⟩
  rw [norm_sub_rev]
  exact hmv

/-- **The rank-one inputs of the sector reduction** at a cut `x_c ∈ [3/4, 1]`: the thermal even
solution has no zero at `x_c`, the denominator of `ĉ` is large there, `|V₁ − U| ≥ √|z|/2`,
`|ĉ(x_c) − c_out(z)| ≤ 2²²√|z|(1 − x_c)`, and `(1 − ν)/432 ≤ |c_out(z)| ≤ 1536(1 − ν)`
(Lemma `sectorcoupledv4:outer`). -/
theorem sector_rank_inputs {z : ℂ} {a ν μ σ : ℝ} {gm gm1 gm2 : ℝ → ℂ}
    (ha : 400 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 3 / 4 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 3 / 4 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0))
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    {xc : ℝ} (hxc : xc ∈ Icc (3 / 4 : ℝ) 1) :
    serSol 1 a 0 (z - a) xc ≠ 0 ∧
      √‖z‖ / 2 ≤ ‖evenV 1 a (z - a) xc - gm1 xc / gm xc‖ ∧
      ‖chatC a ν μ z gm gm1 xc - cOut a ν μ z‖ ≤ 2 ^ 22 * √‖z‖ * (1 - xc) ∧
      (1 - ν) / 432 ≤ ‖cOut a ν μ z‖ ∧ ‖cOut a ν μ z‖ ≤ 1536 * (1 - ν) := by
  have ha0 : 0 ≤ a := by linarith
  have hν : 0 < ν := by linarith
  have hσ' : σ ≤ 1 / 96 := by linarith
  have hz1 : ‖z‖ ≤ (1 - ν) * ‖z‖ / (1 - ν) := by
    rw [mul_div_assoc, mul_div_cancel₀ _ (by linarith : (1 - ν) ≠ 0)]
  have hR400 : 400 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by
      have := norm_nonneg z; nlinarith
    nlinarith
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by nlinarith
  have hxc0 : xc ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hxc.1], hxc.2⟩
  -- the even solutions
  have hgnz : serSol 1 a 0 (z - a) xc ≠ 0 := by
    have := sector_even_ne_zero (d := 1) (μ := 0) (by linarith) (by norm_num) le_rfl
      zero_le_one hσ' hre hR196 hxc0
    simpa using this
  refine ⟨hgnz, ?_, ?_, ?_, ?_⟩
  · -- `|V₁ − U| ≥ √|z|/2`
    set g := serSol 1 a 0 (z - a)
    have hgD : ∀ x, HasDerivAt g (serSol1 1 a 0 (z - a) x) x :=
      fun x => serSol_hasDerivAt one_pos a (by norm_num) _ x
    have hg1D : ∀ x, HasDerivAt (serSol1 1 a 0 (z - a)) (serSol2 1 a 0 (z - a) x) x :=
      fun x => serSol1_hasDerivAt one_pos a (by norm_num) _ x
    have hhD : ∀ x, HasDerivAt (serSol ν a 0 (z - a - μ)) (serSol1 ν a 0 (z - a - μ) x) x :=
      fun x => serSol_hasDerivAt hν a (by norm_num) _ x
    have hh1D : ∀ x, HasDerivAt (serSol1 ν a 0 (z - a - μ)) (serSol2 ν a 0 (z - a - μ) x) x :=
      fun x => serSol1_hasDerivAt hν a (by norm_num) _ x
    obtain ⟨hb, -⟩ := sector_outer_logderivs ha hν0 hν1.le hμ0 hμ1 hσ hre hR400 hgD hg1D
      (continuous_iff_continuousAt.mpr fun x => (hgD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hg1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode one_pos a (by norm_num : (0 : ℕ) ≤ 1) (z - a) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero 1 a _) (serSol_even_zero 1 a _) hhD hh1D
      (continuous_iff_continuousAt.mpr fun x => (hhD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hh1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode hν a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero ν a _) (serSol_even_zero ν a _) hm hm1 hmc hm1c hodem hmnz hmlim
    exact (hb xc ⟨hxc.1, by linarith [hxc.2]⟩).2
  · rw [cOut_eq_chatC (ν := ν) (μ := μ) hrec, norm_sub_rev]
    rw [norm_sub_rev]
    exact sector_chatC_lipschitz ha hν0 hν1.le hμ0 hμ1 hσ hre hR400 hm hm1 hmc hm1c hodem hmnz
      hmlim hxc
  · -- `sector_cout_bounds`
    have hgD : ∀ x, HasDerivAt (serSol 1 a 0 (z - a)) (serSol1 1 a 0 (z - a) x) x :=
      fun x => serSol_hasDerivAt one_pos a (by norm_num) _ x
    have hg1D : ∀ x, HasDerivAt (serSol1 1 a 0 (z - a)) (serSol2 1 a 0 (z - a) x) x :=
      fun x => serSol1_hasDerivAt one_pos a (by norm_num) _ x
    have hhD : ∀ x, HasDerivAt (serSol ν a 0 (z - a - μ)) (serSol1 ν a 0 (z - a - μ) x) x :=
      fun x => serSol_hasDerivAt hν a (by norm_num) _ x
    have hh1D : ∀ x, HasDerivAt (serSol1 ν a 0 (z - a - μ)) (serSol2 ν a 0 (z - a - μ) x) x :=
      fun x => serSol1_hasDerivAt hν a (by norm_num) _ x
    have hm1' : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x :=
      fun x hx => hodem x (by linarith)
    have hmnz' : ∀ x, 1 ≤ x → gm x ≠ 0 := fun x hx => hmnz x (by linarith)
    have hc := sector_cout_bounds (ha := by linarith) hν0 hν1 hμ0 hμ1 hσ hre hR hgD hg1D
      (continuous_iff_continuousAt.mpr fun x => (hgD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hg1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode one_pos a (by norm_num : (0 : ℕ) ≤ 1) (z - a) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero 1 a _) (serSol_even_zero 1 a _) hhD hh1D
      (continuous_iff_continuousAt.mpr fun x => (hhD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hh1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode hν a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero ν a _) (serSol_even_zero ν a _) hm hm1 hmc hm1c hm1' hmnz' hmlim
    rw [cOut_eq_chatC (ν := ν) (μ := μ) hrec]
    exact hc.2.1
  · -- `sector_cout_bounds`, the upper bound
    have hgD : ∀ x, HasDerivAt (serSol 1 a 0 (z - a)) (serSol1 1 a 0 (z - a) x) x :=
      fun x => serSol_hasDerivAt one_pos a (by norm_num) _ x
    have hg1D : ∀ x, HasDerivAt (serSol1 1 a 0 (z - a)) (serSol2 1 a 0 (z - a) x) x :=
      fun x => serSol1_hasDerivAt one_pos a (by norm_num) _ x
    have hhD : ∀ x, HasDerivAt (serSol ν a 0 (z - a - μ)) (serSol1 ν a 0 (z - a - μ) x) x :=
      fun x => serSol_hasDerivAt hν a (by norm_num) _ x
    have hh1D : ∀ x, HasDerivAt (serSol1 ν a 0 (z - a - μ)) (serSol2 ν a 0 (z - a - μ) x) x :=
      fun x => serSol1_hasDerivAt hν a (by norm_num) _ x
    have hm1' : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x :=
      fun x hx => hodem x (by linarith)
    have hmnz' : ∀ x, 1 ≤ x → gm x ≠ 0 := fun x hx => hmnz x (by linarith)
    have hc := sector_cout_bounds (ha := by linarith) hν0 hν1 hμ0 hμ1 hσ hre hR hgD hg1D
      (continuous_iff_continuousAt.mpr fun x => (hgD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hg1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode one_pos a (by norm_num : (0 : ℕ) ≤ 1) (z - a) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero 1 a _) (serSol_even_zero 1 a _) hhD hh1D
      (continuous_iff_continuousAt.mpr fun x => (hhD x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hh1D x).continuousAt)
      (fun x _ => by
        have := serSol_ode hν a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero ν a _) (serSol_even_zero ν a _) hm hm1 hmc hm1c hm1' hmnz' hmlim
    rw [cOut_eq_chatC (ν := ν) (μ := μ) hrec]
    exact hc.2.2

end ThermoBlowup.SectorRed
