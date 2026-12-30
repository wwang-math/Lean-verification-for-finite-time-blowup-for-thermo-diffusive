/-
Copyright (c) 2026. All rights reserved.

# The maximum principle on a half disc for a resolvent with two simple poles

* `halfDisc_max`: a function which is holomorphic on `{|z| ≤ r, Re z ≥ 0}` except for two simple poles
  `p, q` in the interior and bounded by `K` on `{|z| = r, Re z ≥ 0} ∪ {Re z = 0, |z| ≤ r}` satisfies
  `|z − p||z − q||f(z)| ≤ (2r)²K`;
* **`reducedRes_halfDisc`**: this bound for the observed reduced resolvent `Λ(R_Q(z)g)`, where `Λ` is a linear
  functional which is bounded on the range of one resolvent `(w₀ − T)⁻¹`.
-/
import ThermoBlowup.FimiReduced
import ThermoBlowup.SpecChain10

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.HalfDisc

/-- The open half disc. -/
def hd (r : ℝ) : Set ℂ := {z | ‖z‖ < r ∧ 0 < z.re}

lemma isOpen_hd (r : ℝ) : IsOpen (hd r) := by
  have h1 : IsOpen {z : ℂ | ‖z‖ < r} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact h1.inter h2

lemma closure_hd_subset (r : ℝ) : closure (hd r) ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.re} :=
  closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
    ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_re))

lemma frontier_hd_subset (r : ℝ) :
    frontier (hd r) ⊆ {z | (‖z‖ = r ∧ 0 ≤ z.re) ∨ (‖z‖ ≤ r ∧ z.re = 0)} := by
  intro z hz
  rw [frontier, (isOpen_hd r).interior_eq] at hz
  obtain ⟨h1, h2⟩ := closure_hd_subset r hz.1
  by_cases h3 : ‖z‖ < r
  · right
    refine ⟨h1, le_antisymm ?_ h2⟩
    by_contra h4
    push Not at h4
    exact hz.2 ⟨h3, h4⟩
  · left; exact ⟨le_antisymm h1 (not_lt.mp h3), h2⟩

/-- Every point of the closed half disc is in the closure of the open one. -/
lemma subset_closure_hd {r : ℝ} (hr : 0 < r) : {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.re} ⊆ closure (hd r) := by
  intro z hz
  -- the segment from `r/2` to `z`
  have hc : ((r / 2 : ℝ) : ℂ) ∈ hd r := by
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · rw [Complex.ofReal_re]; linarith
  have hlim : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * ((r / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have h1 : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * ((r / 2 : ℝ) : ℂ) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine mem_closure_of_tendsto hlim ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht0
  have ht0' : (0 : ℝ) < t := ht0
  constructor
  · calc ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * ((r / 2 : ℝ) : ℂ)‖ ≤ (1 - t) * ‖z‖ + t * (r / 2) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - t),
            abs_of_pos ht0', abs_of_pos (by linarith : 0 < r / 2)]
      _ < r := by nlinarith [hz.1]
  · have h3 := hz.2
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    nlinarith

/-- **The maximum principle with two simple poles.** -/
theorem halfDisc_max {r K : ℝ} (hr : 0 < r) {p q : ℂ} (hpq : p ≠ q) (hp : p ∈ hd r) (hq : q ∈ hd r)
    {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ ≤ r → 0 ≤ z.re → z ≠ p → z ≠ q → DifferentiableAt ℂ f z)
    (hpf : ∃ (c : ℂ) (h : ℂ → ℂ), DifferentiableAt ℂ h p ∧ ∀ᶠ z in 𝓝[≠] p, f z = c / (z - p) + h z)
    (hqf : ∃ (c : ℂ) (h : ℂ → ℂ), DifferentiableAt ℂ h q ∧ ∀ᶠ z in 𝓝[≠] q, f z = c / (z - q) + h z)
    (hK1 : ∀ z, ‖z‖ = r → 0 ≤ z.re → ‖f z‖ ≤ K) (hK2 : ∀ z, ‖z‖ ≤ r → z.re = 0 → ‖f z‖ ≤ K)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hz0 : 0 ≤ z.re) (hzp : z ≠ p) (hzq : z ≠ q) :
    ‖z - p‖ * ‖z - q‖ * ‖f z‖ ≤ (2 * r) ^ 2 * K := by
  obtain ⟨c, h, hh, hfp⟩ := hpf
  obtain ⟨c', h', hh', hfq⟩ := hqf
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => if z = p then (p - q) * c else if z = q then (q - p) * c' else
    (z - p) * (z - q) * f z := ⟨_, rfl⟩
  have Fgen : ∀ z, z ≠ p → z ≠ q → F z = (z - p) * (z - q) * f z := fun z h1 h2 => by
    rw [hF]; beta_reduce; rw [ite_eq_right h1, ite_eq_right h2]
  have dF : ∀ z, ‖z‖ ≤ r → 0 ≤ z.re → DifferentiableAt ℂ F z := by
    intro z hz hz0
    by_cases h1 : z = p
    · subst h1
      have hev : F =ᶠ[𝓝 z] fun w => (w - q) * c + (w - z) * (w - q) * h w := by
        have h2 : ∀ᶠ w in 𝓝 z, w ≠ q := isOpen_ne.mem_nhds hpq
        rw [eventually_nhdsWithin_iff] at hfp
        filter_upwards [hfp, h2] with w g1 g2
        by_cases h3 : w = z
        · rw [h3, hF]; beta_reduce; rw [ite_eq_left rfl]; ring
        · have h4 : w - z ≠ 0 := sub_ne_zero.mpr h3
          rw [Fgen w h3 g2, g1 h3]
          field_simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((differentiableAt_id.sub_const q).mul_const c).add
        (((differentiableAt_id.sub_const z).mul (differentiableAt_id.sub_const q)).mul hh)
    · by_cases h2 : z = q
      · subst h2
        have hev : F =ᶠ[𝓝 z] fun w => (w - p) * c' + (w - p) * (w - z) * h' w := by
          have h2 : ∀ᶠ w in 𝓝 z, w ≠ p := isOpen_ne.mem_nhds hpq.symm
          rw [eventually_nhdsWithin_iff] at hfq
          filter_upwards [hfq, h2] with w g1 g2
          by_cases h3 : w = z
          · rw [h3, hF]; beta_reduce; rw [ite_eq_right h1, ite_eq_left rfl]; ring
          · have h4 : w - z ≠ 0 := sub_ne_zero.mpr h3
            rw [Fgen w g2 h3, g1 h3]
            field_simp
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        exact ((differentiableAt_id.sub_const p).mul_const c').add
          (((differentiableAt_id.sub_const p).mul (differentiableAt_id.sub_const z)).mul hh')
      · have hev : F =ᶠ[𝓝 z] fun w => (w - p) * (w - q) * f w := by
          filter_upwards [isOpen_ne.mem_nhds h1, isOpen_ne.mem_nhds h2] with w g1 g2
          exact Fgen w g1 g2
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        exact ((differentiableAt_id.sub_const p).mul (differentiableAt_id.sub_const q)).mul
          (hf z hz hz0 h1 h2)
  have hbdd : Bornology.IsBounded (hd r) := (isBounded_ball (x := (0 : ℂ)) (r := r)).subset fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.1
  have hcl : DiffContOnCl ℂ F (hd r) :=
    DifferentiableOn.diffContOnCl fun z hz =>
      (dF z (closure_hd_subset r hz).1 (closure_hd_subset r hz).2).differentiableWithinAt
  have hbd : ∀ w ∈ frontier (hd r), ‖F w‖ ≤ (2 * r) ^ 2 * K := by
    intro w hw
    have hw' := hw
    rw [frontier, (isOpen_hd r).interior_eq] at hw'
    have hwp : w ≠ p := fun h => hw'.2 (h ▸ hp)
    have hwq : w ≠ q := fun h => hw'.2 (h ▸ hq)
    have h1 : ‖w‖ ≤ r := (closure_hd_subset r hw'.1).1
    have h2 : ‖f w‖ ≤ K := by
      rcases frontier_hd_subset r hw with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact hK1 w g1 g2
      · exact hK2 w g1 g2
    have h3 : ‖w - p‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith [hp.1])
    have h4 : ‖w - q‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith [hq.1])
    rw [Fgen w hwp hwq, norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul h3 h4 (norm_nonneg _) (by linarith)) h2 (norm_nonneg _) (by positivity)
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hcl hbd (subset_closure_hd hr ⟨hz, hz0⟩)
  rw [Fgen z hzp hzq, norm_mul, norm_mul] at key
  exact key

/-! ### The observed resolvent -/

section Res

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

omit [CompleteSpace E] in
/-- `Λ(V) = ev((w₀ − T)V)` on the domain, for a functional which is bounded on `ran (w₀ − T)⁻¹`. -/
lemma functional_dom (H : IsResolventOn T U R) {w₀ : ℂ} (hw₀ : w₀ ∈ U) {Λ : E → ℂ} {ev : E →L[ℂ] ℂ}
    (hev : ∀ g, Λ (R w₀ g) = ev g) (V : D) : Λ (V : E) = ev (w₀ • (V : E) - T V) := by
  rw [← hev, H.left w₀ hw₀ V]

/-- An isolated simple eigenvalue: a punctured closed disc in the resolvent set with a rank-one projection. -/
structure SimplePole (U : Set ℂ) (R : ℂ → E →L[ℂ] E) (lam : ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  disc : ∀ z, dist z lam ≤ ρ → z ≠ lam → z ∈ U
  rank : Module.finrank ℂ (LinearMap.range (rieszP R lam ρ : E →ₗ[ℂ] E)) = 1

omit [CompleteSpace E] in
lemma SimplePole.sphere_sub {lam : ℂ} {ρ : ℝ} (h : SimplePole U R lam ρ) : sphere lam ρ ⊆ U := fun z hz =>
  h.disc z (mem_sphere.mp hz).le (by
    rintro rfl
    rw [mem_sphere, dist_self] at hz
    exact absurd hz h.pos.ne)

/-- **The observed resolvent near a simple pole**: `Λ(R(z)g) = c/(z − λ) + h(z)` with `h` differentiable at `λ`. -/
lemma observed_pole (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {ρ : ℝ} (hp : SimplePole U R lam ρ) {w₀ : ℂ}
    (hw₀ : w₀ ∈ U) {Λ : E → ℂ} {ev : E →L[ℂ] ℂ} (hev : ∀ g, Λ (R w₀ g) = ev g) (g : E) :
    ∃ (c : ℂ) (h : ℂ → ℂ), DifferentiableAt ℂ h lam ∧ ∀ᶠ z in 𝓝[≠] lam, Λ (R z g) = c / (z - lam) + h z := by
  have hS := hp.sphere_sub
  have hRc := hRd.continuousOn.mono hS
  have honly := only_eigen_of_disc H hp.disc
  have hzU : circleMap lam ρ 0 ∈ U := hS (circleMap_mem_sphere lam hp.pos.le 0)
  obtain ⟨⟨hX, -⟩, -⟩ := rieszP_eigen_range H hU hRd hcpt hp.pos hS hp.rank honly g hzU
  refine ⟨Λ (rieszP R lam ρ g), fun z => ev ((w₀ - z) • cauchyRes R lam ρ z g + (g - rieszP R lam ρ g)), ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ (cauchyRes R lam ρ) lam :=
      differentiableAt_cauchyRes hp.pos.le hRc (by rw [mem_sphere, dist_self]; exact hp.pos.ne)
    have h2 : DifferentiableAt ℂ (fun z => cauchyRes R lam ρ z g) lam :=
      h1.clm_apply (differentiableAt_const g)
    have h3 : DifferentiableAt ℂ (fun z => (w₀ - z) • cauchyRes R lam ρ z g + (g - rieszP R lam ρ g)) lam :=
      (((differentiableAt_const w₀).sub differentiableAt_id).smul h2).add_const _
    exact ev.differentiableAt.comp lam h3
  · have h1 : ∀ᶠ z in 𝓝[≠] lam, dist z lam < ρ := nhdsWithin_le_nhds (Metric.ball_mem_nhds lam hp.pos)
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hne
    have hzl : z - lam ≠ 0 := sub_ne_zero.mpr hne
    have hzU' := hp.disc z hz.le hne
    have e1 := resolvent_laurent H hU hRd hcpt hp.pos hS hp.rank honly hz hzU' hne
    obtain ⟨hY, e2⟩ := cauchyRes_T H hp.pos hS hRc hz g
    have e3 : R z g = ((z - lam)⁻¹ • (⟨rieszP R lam ρ g, hX⟩ : D) + ⟨cauchyRes R lam ρ z g, hY⟩ : D) := by
      have := congrArg (fun S : E →L[ℂ] E => S g) e1
      exact this
    rw [e3, functional_dom H hw₀ hev, map_add, map_smul]
    have e4 : w₀ • ((((z - lam)⁻¹ • (⟨rieszP R lam ρ g, hX⟩ : D) + ⟨cauchyRes R lam ρ z g, hY⟩ : D)) : E) -
        ((z - lam)⁻¹ • T ⟨rieszP R lam ρ g, hX⟩ + T ⟨cauchyRes R lam ρ z g, hY⟩) =
        (z - lam)⁻¹ • (w₀ • rieszP R lam ρ g - T ⟨rieszP R lam ρ g, hX⟩) +
          ((w₀ - z) • cauchyRes R lam ρ z g + (g - rieszP R lam ρ g)) := by
      rw [← e2]
      show w₀ • ((z - lam)⁻¹ • rieszP R lam ρ g + cauchyRes R lam ρ z g) - _ = _
      module
    rw [e4, map_add, map_smul, ← functional_dom H hw₀ hev ⟨rieszP R lam ρ g, hX⟩, smul_eq_mul]
    congr 1
    rw [div_eq_inv_mul]

/-- **The observed reduced resolvent on the half disc.** Let `R_Q` be the resolvent reduced at the spectrum in
`|z| < r₀`, let `p, q` be simple poles in the interior of the half disc `{|z| ≤ r, Re z ≥ 0}`, which contains no
other spectrum outside `|z| < r₀`, and let `Λ` be a functional which is bounded on `ran (w₀ − T)⁻¹`. If
`|Λ(R_Q(z)g)| ≤ K` for `|z| = r`, `Re z ≥ 0` and for `Re z = 0`, `|z| ≤ r`, then
`|z − p||z − q||Λ(R_Q(z)g)| ≤ (2r)²K` on the half disc. -/
theorem reducedRes_halfDisc (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {r₀ r K : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    (hS : sphere (0 : ℂ) r₀ ⊆ U) {p q : ℂ} (hpq : p ≠ q) (hp : p ∈ hd r) (hq : q ∈ hd r) {ρ₁ ρ₂ : ℝ}
    (hp' : SimplePole U R p ρ₁) (hq' : SimplePole U R q ρ₂)
    (hspec : ∀ z, ‖z‖ ≤ r → 0 ≤ z.re → z ≠ p → z ≠ q → ‖z‖ < r₀ ∨ z ∈ U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) {Λ : E → ℂ} {ev : E →L[ℂ] ℂ} (hev : ∀ g, Λ (R w₀ g) = ev g) (g : E)
    (hK1 : ∀ z, ‖z‖ = r → 0 ≤ z.re → ‖Λ (SpecChain.reducedRes R r₀ z g)‖ ≤ K)
    (hK2 : ∀ z, ‖z‖ ≤ r → z.re = 0 → ‖Λ (SpecChain.reducedRes R r₀ z g)‖ ≤ K)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hz0 : 0 ≤ z.re) (hzp : z ≠ p) (hzq : z ≠ q) :
    ‖z - p‖ * ‖z - q‖ * ‖Λ (SpecChain.reducedRes R r₀ z g)‖ ≤ (2 * r) ^ 2 * K := by
  have hRc := hRd.continuousOn.mono hS
  have hQ : ∀ {z : ℂ}, z ∈ U → SpecChain.reducedRes R r₀ z g = R z (g - rieszP R 0 r₀ g) := by
    intro z hz
    rw [SpecChain.reducedRes_eq_mul_Q H hr₀ hS hRc hz]
    rfl
  have hpole : ∀ {lam : ℂ} {ρ : ℝ}, SimplePole U R lam ρ → ∃ (c : ℂ) (h : ℂ → ℂ), DifferentiableAt ℂ h lam ∧
      ∀ᶠ z in 𝓝[≠] lam, Λ (SpecChain.reducedRes R r₀ z g) = c / (z - lam) + h z := by
    intro lam ρ hl
    obtain ⟨c, h, h1, h2⟩ := observed_pole H hU hRd hcpt hl hw₀ hev (g - rieszP R 0 r₀ g)
    refine ⟨c, h, h1, ?_⟩
    have h3 : ∀ᶠ z in 𝓝[≠] lam, dist z lam < ρ := nhdsWithin_le_nhds (Metric.ball_mem_nhds lam hl.pos)
    filter_upwards [h2, h3, self_mem_nhdsWithin] with z g1 g2 g3
    rw [hQ (hl.disc z g2.le g3)]; exact g1
  refine halfDisc_max hr hpq hp hq (f := fun z => Λ (SpecChain.reducedRes R r₀ z g)) ?_ (hpole hp') (hpole hq')
    hK1 hK2 hz hz0 hzp hzq
  intro z hz hz0 hzp hzq
  rcases hspec z hz hz0 hzp hzq with h1 | h1
  · -- inside the central disc
    have hV : DifferentiableAt ℂ (fun z => cauchyRes R 0 r₀ z g) z :=
      (differentiableAt_cauchyRes hr₀.le hRc (by rw [mem_sphere_zero_iff_norm]; exact h1.ne)).clm_apply
        (differentiableAt_const g)
    have hev' : (fun z => Λ (SpecChain.reducedRes R r₀ z g)) =ᶠ[𝓝 z] fun w =>
        ev ((w₀ - w) • cauchyRes R 0 r₀ w g + (g - rieszP R 0 r₀ g)) := by
      have h2 : ∀ᶠ w in 𝓝 z, ‖w‖ < r₀ := (isOpen_lt continuous_norm continuous_const).mem_nhds h1
      filter_upwards [h2] with w hw
      have hw' : dist w 0 < r₀ := by rw [dist_zero_right]; exact hw
      obtain ⟨hY, e2⟩ := cauchyRes_T H hr₀ hS hRc hw' g
      have e3 : SpecChain.reducedRes R r₀ w g = ((⟨cauchyRes R 0 r₀ w g, hY⟩ : D) : E) := by
        unfold SpecChain.reducedRes; rw [ite_eq_left hw]
      rw [e3, functional_dom H hw₀ hev, ← e2]
      congr 1
      module
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev'
    exact ev.differentiableAt.comp z
      ((((differentiableAt_const w₀).sub differentiableAt_id).smul hV).add_const _)
  · -- in the resolvent set
    obtain ⟨g', hg'⟩ : ∃ g', g' = g - rieszP R 0 r₀ g := ⟨_, rfl⟩
    have hV : DifferentiableAt ℂ (fun z => R z g') z :=
      ((hRd z h1).differentiableAt (hU.mem_nhds h1)).clm_apply (differentiableAt_const g')
    have hev' : (fun z => Λ (SpecChain.reducedRes R r₀ z g)) =ᶠ[𝓝 z] fun w => ev ((w₀ - w) • R w g' + g') := by
      filter_upwards [hU.mem_nhds h1] with w hw
      have hY := H.mem w hw g'
      have e2 := H.right w hw g'
      have e3 : SpecChain.reducedRes R r₀ w g = ((⟨R w g', hY⟩ : D) : E) := by rw [hQ hw, ← hg']
      rw [e3, functional_dom H hw₀ hev]
      congr 1
      linear_combination (norm := module) e2
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev'
    exact ev.differentiableAt.comp z
      ((((differentiableAt_const w₀).sub differentiableAt_id).smul hV).add_const _)

end Res

end ThermoBlowup.HalfDisc
