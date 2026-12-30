/-
Copyright (c) 2026. All rights reserved.

# Existence of the even and recessive solutions; the outer coefficient without hypotheses

The even solutions of `d g'' + axg' - E(x)g = c g`, `g(0) = 1`, `g'(0) = 0` (`d > 0`, `E`
continuous) exist on the line: after clamping the coefficients outside `[-X, X]` the field on
`ℂ × ℂ` is uniformly Lipschitz, and the global existence theorem `LipField.exists_global`
applies (`even_solution_exists`, `EvenSol.exists`). With the recessive solution
(`recessive_exists`) this removes the solution hypotheses from `outv4:theorem`
(`outer_cout_exists`) and from `sectorcoupledv4:outer` (`sector_cout_exists`,
`sector_outer_exists`).
-/
import ThermoBlowup.RecessiveConstruct
import ThermoBlowup.GlobalODE

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

lemma prod_fst_hasDerivAt {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

lemma prod_snd_hasDerivAt {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

/-- The clamp `t ↦ max (-X) (min t X)`. -/
noncomputable def clampX (X t : ℝ) : ℝ := max (-X) (min t X)

lemma clampX_continuous (X : ℝ) : Continuous (clampX X) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampX_of_mem {X t : ℝ} (ht : t ∈ Icc (-X) X) : clampX X t = t := by
  unfold clampX; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma clampX_mem {X : ℝ} (hX : 0 ≤ X) (t : ℝ) : clampX X t ∈ Icc (-X) X := by
  unfold clampX
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma abs_clampX_le {X : ℝ} (hX : 0 ≤ X) (t : ℝ) : |clampX X t| ≤ X :=
  abs_le.mpr (clampX_mem hX t)

/-- The even-solution field on `ℂ × ℂ`, with the coefficients clamped outside `[-X, X]`. -/
noncomputable def evenField (d a X : ℝ) (c : ℂ) (E : ℝ → ℝ) (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, ((c + (E (clampX X t) : ℂ)) * p.1 - ((a * clampX X t : ℝ) : ℂ) * p.2) / d)

lemma evenField_sub (d a X : ℝ) (c : ℂ) (E : ℝ → ℝ) (t : ℝ) (p q : ℂ × ℂ) :
    evenField d a X c E t p - evenField d a X c E t q = evenField d a X c E t (p - q) := by
  unfold evenField
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.snd_sub]
  · simp only [Prod.fst_sub, Prod.snd_sub]
    ring

lemma evenField_norm_le {d a X : ℝ} {c : ℂ} {E : ℝ → ℝ} {M : ℝ} (hd : 0 < d) (hX : 0 ≤ X)
    (hM : ∀ t ∈ Icc (-X) X, |E t| ≤ M) (t : ℝ) (p : ℂ × ℂ) :
    ‖evenField d a X c E t p‖ ≤ (1 + (‖c‖ + M + |a| * X) / d) * ‖p‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hX⟩)
  have hK0 : 0 ≤ (‖c‖ + M + |a| * X) / d := by positivity
  have hp1 := norm_fst_le p
  have hp2 := norm_snd_le p
  have hp0 := norm_nonneg p
  unfold evenField
  rw [norm_prod_le_iff]
  constructor
  · calc ‖p.2‖ ≤ 1 * ‖p‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp0
  · have hE := hM _ (clampX_mem hX t)
    have hcl := abs_clampX_le hX t
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    have h1 : ‖(c + (E (clampX X t) : ℂ)) * p.1‖ ≤ (‖c‖ + M) * ‖p‖ := by
      rw [norm_mul]
      have : ‖c + (E (clampX X t) : ℂ)‖ ≤ ‖c‖ + M := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      exact mul_le_mul this hp1 (norm_nonneg _) (by positivity)
    have h2 : ‖((a * clampX X t : ℝ) : ℂ) * p.2‖ ≤ |a| * X * ‖p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcl (abs_nonneg a)) hp2 (norm_nonneg _)
        (by positivity)
    have h3 := norm_sub_le ((c + (E (clampX X t) : ℂ)) * p.1) (((a * clampX X t : ℝ) : ℂ) * p.2)
    have hnum : ‖(c + (E (clampX X t) : ℂ)) * p.1 - ((a * clampX X t : ℝ) : ℂ) * p.2‖ ≤
        (‖c‖ + M + |a| * X) * ‖p‖ := by nlinarith
    calc ‖(c + (E (clampX X t) : ℂ)) * p.1 - ((a * clampX X t : ℝ) : ℂ) * p.2‖ / d
        ≤ (‖c‖ + M + |a| * X) * ‖p‖ / d := div_le_div_of_nonneg_right hnum hd.le
      _ = (‖c‖ + M + |a| * X) / d * ‖p‖ := by ring
      _ ≤ (1 + (‖c‖ + M + |a| * X) / d) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hp0

lemma evenField_lipField {d a X : ℝ} {c : ℂ} {E : ℝ → ℝ} {M : ℝ} (hd : 0 < d) (hX : 0 ≤ X)
    (hEc : Continuous E) (hM : ∀ t ∈ Icc (-X) X, |E t| ≤ M) :
    LipField (evenField d a X c E) (1 + (‖c‖ + M + |a| * X) / d) 0 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hX⟩)
  refine ⟨fun p => ?_, by positivity, le_rfl, fun t p q => ?_, fun t p => ?_⟩
  · have h1 := clampX_continuous X
    have h2 : Continuous fun t => ((c + (E (clampX X t) : ℂ)) * p.1 -
        ((a * clampX X t : ℝ) : ℂ) * p.2) / (d : ℂ) :=
      (((continuous_const.add (Complex.continuous_ofReal.comp (hEc.comp h1))).mul
        continuous_const).sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const)).div_const _
    exact continuous_const.prodMk h2
  · rw [dist_eq_norm, dist_eq_norm, evenField_sub]
    exact evenField_norm_le hd hX hM t (p - q)
  · have := evenField_norm_le (a := a) (c := c) hd hX hM t p
    linarith

/-- **Existence of the even solutions**: for `d > 0`, `X ≥ 0` and a continuous `E`, there is a
solution of `d g'' + axg' - E(x)g = c g` on `[-X, X]` with `g(0) = 1`, `g'(0) = 0`, given with
its first two derivatives on the line. -/
theorem even_solution_exists {d a X : ℝ} {c : ℂ} {E : ℝ → ℝ} (hd : 0 < d) (hX : 0 ≤ X)
    (hEc : Continuous E) :
    ∃ g g1 g2 : ℝ → ℂ, (∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
      Continuous g ∧ Continuous g1 ∧
      (∀ x ∈ Icc (-X) X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = c * g x) ∧
      g1 0 = 0 ∧ g 0 = 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-X) X) hEc.continuousOn
  have hM' : ∀ t ∈ Icc (-X) X, |E t| ≤ M := fun t ht => by
    have := hM t ht
    rwa [Real.norm_eq_abs] at this
  have hLF := evenField_lipField (a := a) (c := c) hd hX hEc hM'
  obtain ⟨α, hα0, hα⟩ := hLF.exists_global 0 ((1 : ℂ), (0 : ℂ))
  have hg : ∀ x, HasDerivAt (fun x => (α x).1) (α x).2 x := fun x => prod_fst_hasDerivAt (hα x)
  have hg1 : ∀ x, HasDerivAt (fun x => (α x).2) (evenField d a X c E x (α x)).2 x :=
    fun x => prod_snd_hasDerivAt (hα x)
  refine ⟨fun x => (α x).1, fun x => (α x).2, fun x => (evenField d a X c E x (α x)).2,
    hg, hg1, continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt, ?_, ?_, ?_⟩
  · intro x hx
    simp only [evenField, clampX_of_mem hx]
    have key : ∀ N : ℂ, (d : ℂ) * (N / d) = N := fun N => by
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    rw [key]
    ring
  · simp [hα0]
  · simp [hα0]

/-- The even solutions of the native and transition problems (`EvenSol`) exist. -/
theorem EvenSol.exists {z : ℂ} {a μ d : ℝ} {E : ℝ → ℝ} (hd : 0 < d) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) : ∃ g g1 g2 : ℝ → ℂ, EvenSol z a μ d E g g1 g2 := by
  obtain ⟨g, g1, g2, hg, hg1, hgc, hg1c, hode, hneu, hg0⟩ :=
    even_solution_exists (a := a) (X := 1) (c := z - ((a + μ : ℝ) : ℂ)) hd zero_le_one hEc
  exact ⟨g, g1, g2, hg, hg1, hgc, hg1c, hEc, hE0,
    fun x hx => hode x ⟨by linarith [hx.1], hx.2⟩, hneu, hg0⟩

/-- The even solution of `ν g'' + axg' = c g` on `[0, X]`, `g(0) = 1`, `g'(0) = 0`. -/
theorem even_solution_exists' {ν a X : ℝ} {c : ℂ} (hν : 0 < ν) (hX : 0 ≤ X) :
    ∃ g g1 g2 : ℝ → ℂ, (∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
      Continuous g ∧ Continuous g1 ∧
      (∀ x ∈ Icc (0 : ℝ) X, (ν : ℂ) * g2 x + (a * x : ℝ) * g1 x = c * g x) ∧
      g1 0 = 0 ∧ g 0 = 1 := by
  obtain ⟨g, g1, g2, hg, hg1, hgc, hg1c, hode, hneu, hg0⟩ :=
    even_solution_exists (a := a) (X := X) (c := c) (E := fun _ => 0) hν hX continuous_const
  refine ⟨g, g1, g2, hg, hg1, hgc, hg1c, fun x hx => ?_, hneu, hg0⟩
  have := hode x ⟨by linarith [hx.1], hx.2⟩
  simpa using this

/-- **`outv4:theorem` without hypotheses on the solutions**: for `a ≥ 200`, `ν ∈ [1/2, 1)`,
`μ ∈ [0, 1]`, `Re λ ≥ -|λ|/96` and `(1 - ν)|λ| ≥ 248832a`, the even solutions `g` (`ν = 1`) and
`h` and the recessive solution `g₋` exist, and `c_out` is defined and satisfies
`(1 - ν)|λ|²/(108(a² + |λ|)²) ≤ |c_out| ≤ 1536(1 - ν)|λ|²/(a² + |λ|)²`
(the bounds hold for every such triple, `outer_cout_bounds_sec`). -/
theorem outer_cout_exists {a ν μ : ℝ} {lam : ℂ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖) :
    ∃ g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ,
      ((∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x) ∧ g1 0 = 0 ∧ g 0 = 1) ∧
      ((∀ x, HasDerivAt h (h1 x) x) ∧ (∀ x, HasDerivAt h1 (h2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x) ∧
        h1 0 = 0 ∧ h 0 = 1) ∧
      ((∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x) ∧ (∀ x, gm x ≠ 0) ∧
        Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0)) ∧
      g1 1 / g 1 - gm1 1 / gm 1 ≠ 0 ∧
      (1 - ν) * ‖lam‖ ^ 2 / (108 * (a ^ 2 + ‖lam‖) ^ 2) ≤
        ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ≤
        1536 * (1 - ν) * ‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2 := by
  have hνpos : 0 < 1 - ν := by linarith
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at hM
    linarith
  have hsec : -(1 / 48 * ‖lam‖) ≤ lam.re := by linarith [norm_nonneg lam]
  obtain ⟨g, g1, g2, hg, hg1, hgc, hg1c, hodeg, hneug, hg0⟩ :=
    even_solution_exists' (ν := 1) (a := a) (X := 1) (c := lam) one_pos zero_le_one
  obtain ⟨h, h1, h2, hh, hh1, hhc, hh1c, hodeh, hneuh, hh0⟩ :=
    even_solution_exists' (ν := ν) (a := a) (X := 1) (c := lam - μ) (by linarith) zero_le_one
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 1) (by linarith) one_pos (by linarith) hsec hlam0
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x := by
    intro x hx
    have := hodeg x hx
    simpa using this
  obtain ⟨hD, hlo, hup⟩ := outer_cout_bounds_sec ha hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1 hgc hg1c
    hodeg' hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem
    (fun x _ => hmnz x) hmlim
  exact ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg', hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, hD, hlo, hup⟩

/-- **`sectorcoupledv4:outer`, the outer coefficient, without hypotheses on the solutions**:
for `Re z ≥ -σ|z|` (`σ ≤ 1/192`), `(1 - ν)|z| ≥ 497664a²`, `a ≥ 200`, the solutions exist and
`(1 - ν)/432 ≤ |c_out(z)| ≤ 1536(1 - ν)`. -/
theorem sector_cout_exists {z : ℂ} {a ν μ σ : ℝ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖) :
    ∃ g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ,
      ((∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = (z - a) * g x) ∧ g1 0 = 0 ∧
        g 0 = 1) ∧
      ((∀ x, HasDerivAt h (h1 x) x) ∧ (∀ x, HasDerivAt h1 (h2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (z - a - μ) * h x) ∧
        h1 0 = 0 ∧ h 0 = 1) ∧
      ((∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x) ∧ (∀ x, gm x ≠ 0) ∧
        Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0)) ∧
      g1 1 / g 1 - gm1 1 / gm 1 ≠ 0 ∧
      (1 - ν) / 432 ≤ ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ≤ 1536 * (1 - ν) := by
  have hνpos : 0 < 1 - ν := by linarith
  have hzR : 497664 * a ^ 2 ≤ ‖z‖ := by
    have : (1 - ν) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  obtain ⟨hl1, -, hsec96⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one
    hσ hre (by have := sq_nonneg a; linarith)
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hsec96
  have hlam0 : z - (a : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hl1
    have : 0 < a ^ 2 := by positivity
    linarith
  have hsec : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  obtain ⟨g, g1, g2, hg, hg1, hgc, hg1c, hodeg, hneug, hg0⟩ :=
    even_solution_exists' (ν := 1) (a := a) (X := 1) (c := z - a) one_pos zero_le_one
  obtain ⟨h, h1, h2, hh, hh1, hhc, hh1c, hodeh, hneuh, hh0⟩ :=
    even_solution_exists' (ν := ν) (a := a) (X := 1) (c := z - a - μ) (by linarith) zero_le_one
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 1) (by linarith) one_pos (by linarith) hsec hlam0
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = (z - a) * g x := by
    intro x hx
    have := hodeg x hx
    simpa using this
  obtain ⟨hD, hlo, hup⟩ := sector_cout_bounds ha hν0 hν1 hμ0 hμ1 hσ hre hR hg hg1 hgc hg1c
    hodeg' hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem
    (fun x _ => hmnz x) hmlim
  exact ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg', hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, hD, hlo, hup⟩

/-- **`sectorcoupledv4:outer`, the logarithmic derivatives, without hypotheses on the
solutions**: for `Re z ≥ -σ|z|` (`σ ≤ 1/192`), `|z| ≥ 400a²`, `a ≥ 400`, the even solutions on
`[0, 5/4]` and the recessive solution from `3/4` exist, and on `[3/4, 5/4]`:
`|V₁| + |V_ν| + |U| ≤ 80√|z|`, `|V₁ - U| ≥ √|z|/2`, and `|U(x)| ≤ ax + 2√|z| + 12/x` for
`x ≥ 3/4`. -/
theorem sector_outer_exists {z : ℂ} {a ν μ σ : ℝ}
    (ha : 400 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖) :
    ∃ g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ,
      ((∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) (5 / 4), g2 x + (a * x : ℝ) * g1 x = (z - a) * g x) ∧ g1 0 = 0 ∧
        g 0 = 1) ∧
      ((∀ x, HasDerivAt h (h1 x) x) ∧ (∀ x, HasDerivAt h1 (h2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) (5 / 4), (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (z - a - μ) * h x) ∧
        h1 0 = 0 ∧ h 0 = 1) ∧
      ((∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 3 / 4 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x) ∧ (∀ x, gm x ≠ 0) ∧
        Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4),
        ‖g1 x / g x‖ + ‖h1 x / h x‖ + ‖gm1 x / gm x‖ ≤ 80 * √‖z‖ ∧
          √‖z‖ / 2 ≤ ‖g1 x / g x - gm1 x / gm x‖) ∧
      ∀ x, 3 / 4 ≤ x → ‖gm1 x / gm x‖ ≤ a * x + 2 * √‖z‖ + 12 / x := by
  obtain ⟨hl1, -, hsec96⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one
    hσ hre hR
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hsec96
  have hlam0 : z - (a : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hl1
    have : 0 < a ^ 2 := by positivity
    linarith
  have hsec : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  obtain ⟨g, g1, g2, hg, hg1, hgc, hg1c, hodeg, hneug, hg0⟩ :=
    even_solution_exists' (ν := 1) (a := a) (X := 5 / 4) (c := z - a) one_pos (by norm_num)
  obtain ⟨h, h1, h2, hh, hh1, hhc, hh1c, hodeh, hneuh, hh0⟩ :=
    even_solution_exists' (ν := ν) (a := a) (X := 5 / 4) (c := z - a - μ) (by linarith)
      (by norm_num)
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 3 / 4) (by linarith) (by norm_num) (by nlinarith) hsec hlam0
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) (5 / 4), g2 x + (a * x : ℝ) * g1 x = (z - a) * g x := by
    intro x hx
    have := hodeg x hx
    simpa using this
  obtain ⟨hA, hB⟩ := sector_outer_logderivs ha hν0 hν1 hμ0 hμ1 hσ hre hR hg hg1 hgc hg1c
    hodeg' hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem
    (fun x _ => hmnz x) hmlim
  exact ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg', hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, hA, hB⟩

end ThermoBlowup
