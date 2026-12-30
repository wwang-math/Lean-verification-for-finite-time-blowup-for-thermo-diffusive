/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `hotfuelgradv5:prepared` along the chart: the prepared hot fuel tail

The normalized fuel gradient `g_u = Du/(PΔ)` of the physical solution in the chart
(`DynCold.ChartCtx`, gauge `(H1)`) has the prepared fuel tail of any order `H`, a bounded compact
hot supremum and hot common Gaussian norm `≤ N(a)/√P` (`HotPreparedOn`, which also records the
natural mass and norm with their factors `μ`, `√μ`):

* on the physical cutoff region `[c, R_g/λ]`, for every hot cut `c ≥ b₁(s)`;
* on the entire half-line `[c, ∞)` for the smooth physical cutoff `V_u = χ(λx)u`, whose support and
  derivative annulus lie inside the value and gradient region (`2R ≤ R_g`);
* on the entire half-line for the uncut raw chart, under the global fuel cap `𝓕 ≤ C_Fβ`, the
  flattened temperature comparison (`v ≤ 2δ` up to `R_f/λ`, `T ≤ σΘ` for `X ≥ R_f`, `σ < 1`) and
  the coarse initial bound `|∂_x𝓕(s₀, x)| ≤ N(a₀)β₀(P₀ + a₀x)`

(`hotfuelgradv5_prepared_chart`).  Together with the cold and strip gradient estimates this gives
the scalar prepared bound `‖(g_u, 0)‖_𝒢 ≤ N(a)` in both settings
(`hotfuelgradv5_prepared_scalar_chart`), under the hypotheses of `rawprepv5_theorem_chart`.

Ingredients:

* `remote_fuel_gradient`: the local gradient estimate `region_local_gradient_weak` on the cylinders
  of radius `1/(160(P + ax))` with a nondecreasing value cap `M` in place of the sharp barrier:
  `|𝓕_x| ≤ C(P + ax)(M(s) + L₀)`;
* `flattened_potential`: beyond `R_f` the absorption is
  `λ²e^{T^ρ} ≤ e^{𝒲_h − (1 − σ^ρ)B} ≤ 1`; before `R_f` it is `≤ CP²` (`hot_potential_chart`);
* `remote_absorb`: on `x ≥ R_g/λ` every fixed power of `P` is absorbed by `(1 + x)²`, since
  `λ = e^{(𝒲 − B)/2 + h}` with `B ≥ 7β log β`;
* `cutPoint_max_scale`: a cut computed with the maximum-defined scale `P_max` and a larger
  logarithmic constant lies beyond `b₁` (`P_max/P_b → 1`);
* `coarse_initial_of_reference`: the coarse initial bound holds for cut-off reference data.
-/
import ThermoBlowup.DynCutSmall
import ThermoBlowup.DynChartGlue

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup

/-! ### The gradient of the full fuel under the physical fuel cap -/

/-- **The gradient of the full fuel under a nondecreasing value cap** (Corollary
`hotfuelgradv5:prepared`, the uncut case).  Let `Φ` solve
`Φ_s = νΦ_xx − a_effxΦ_x + (ε − 𝒜)Φ` on the half-line `x > lo ≥ 1` over a slow chart, with
`|ε| ≤ 1`, `0 ≤ 𝒜 ≤ C_pP²`, `|Φ| ≤ M(s)` for a nondecreasing `M`, and initially
`|Φ_x(s₀, x)| ≤ L₀(P₀ + a₀x)`.  Then `|Φ_x(s, x)| ≤ C(P + ax)(M(s) + L₀)` for `x ≥ lo + 1`, with
`C` depending only on `C_p` (the local gradient estimate on the backward cylinders of radius
`1/(160(P + ax))`, cut at the initial time). -/
theorem remote_fuel_gradient {Cl Cp : ℝ} (hCl : 0 ≤ Cl) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν s₀ s₁ L₀ lo : ℝ} {a P δ Ξ aeff e ε M : ℝ → ℝ} {Φ Ab : ℝ → ℝ → ℝ},
      1 / 2 ≤ ν → ν ≤ 1 →
      SlowChartO s₀ s₁ Cl a P δ Ξ aeff e →
      (∀ t ∈ Icc s₀ s₁, Cl ≤ P t) →
      ContinuousOn (Function.uncurry Φ) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y, lo < y → DifferentiableAt ℝ (Φ t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y, lo < y →
        ∃ Φxx Φt : ℝ, HasDerivAt (deriv (Φ t)) Φxx y ∧ HasDerivAt (fun t' => Φ t' y) Φt t ∧
          Φt = ν * Φxx - aeff t * y * deriv (Φ t) y + (ε t - Ab t y) * Φ t y) →
      (∀ t ∈ Icc s₀ s₁, |ε t| ≤ 1) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y, lo < y → 0 ≤ Ab t y ∧ Ab t y ≤ Cp * P t ^ 2) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, lo < y → |Φ t y| ≤ M t) →
      (∀ t ∈ Icc s₀ s₁, ∀ s ∈ Icc s₀ s₁, t ≤ s → M t ≤ M s) →
      0 ≤ L₀ → 1 ≤ lo →
      (∀ y, lo < y → HasDerivAt (Φ s₀) (deriv (Φ s₀) y) y ∧
        |deriv (Φ s₀) y| ≤ L₀ * (P s₀ + a s₀ * y)) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, lo + 1 ≤ x →
        |deriv (Φ s) x| ≤ C * (P s + a s * x) * (M s + L₀) := by
  obtain ⟨C₁, hC₁, hloc⟩ := region_local_gradient_weak
  have hC₁0 : 0 ≤ C₁ := by linarith
  refine ⟨C₁ * (165 + 4 * Cp), by positivity, ?_⟩
  intro ν s₀ s₁ L₀ lo a P δ Ξ aeff e ε M Φ Ab hν1 hν2 hS hClP hΦc hdx hpde hε hAb hval hmono hL₀
    hlo hinit s hs x hx
  obtain ⟨has, hPs, -, -, -, -, -⟩ := hS.pos s hs
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hax : a s ≤ a s * x := le_mul_of_one_le_right (by linarith) (by linarith)
  have hax0 : 0 ≤ a s * x := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = P s + a s * x := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hPQ : P s ≤ Q := by linarith
  have haQ : a s ≤ Q := by linarith
  have haxQ : a s * x ≤ Q := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (160 * Q) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrQ : r * Q = 1 / 160 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 160 := by
    have := mul_le_mul_of_nonneg_left hQ1 hr0.le
    linarith
  have hr2Q : r ^ 2 * Q ≤ 1 / 160 := by
    have e : r ^ 2 * Q = r * (r * Q) := by ring
    rw [e, hrQ]
    linarith
  have hr2 : 0 < r ^ 2 := by positivity
  -- comparison of the scales over the cylinder
  have hcmp : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
      P t ≤ 2 * P s ∧ a t ≤ 5 / 4 * a s ∧ |aeff t| ≤ 5 / 2 * a s := by
    intro t ht htr
    have hst : s - t ≤ r ^ 2 / 2 := by linarith
    have hst0 : 0 ≤ s - t := by linarith [ht.2]
    have h1 : Cl * (s - t) ≤ 1 / 4 := by
      have h2 : Cl * (s - t) ≤ Q * (r ^ 2 / 2) :=
        mul_le_mul ((hClP s hs).trans hPQ) hst hst0 hQ0.le
      have h3 : Q * (r ^ 2 / 2) = r ^ 2 * Q / 2 := by ring
      linarith
    have h2 : 12 * a s * (s - t) ≤ 1 := by
      have h3 : a s * (s - t) ≤ Q * (r ^ 2 / 2) := mul_le_mul haQ hst hst0 hQ0.le
      have h4 : Q * (r ^ 2 / 2) = r ^ 2 * Q / 2 := by ring
      linarith
    obtain ⟨hP2, -, ha2, -⟩ := hS.compare hCl ht.1 ht.2 hs.2 h1 h2
    have ha3 := (abs_le.mp ha2).2
    have ha4 : a t ≤ 5 / 4 * a s := by linarith
    have ht' : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    have h5 := (hS.pos t ht').2.2.2.2.2.2
    exact ⟨hP2, ha4, by linarith⟩
  have hM0 : 0 ≤ M s := (abs_nonneg _).trans (hval s hs x (by linarith))
  have hylo : ∀ y, x - 4 * r ≤ y → lo < y := fun y hy => by linarith
  -- the local estimate
  have key := hloc (d := ν) (s₀ := s₀) (s₁ := s₁) (s := s) (x := x) (r := r) (M := M s)
    (Hm := (1 + 4 * Cp * P s ^ 2) * M s) (L₀ := 4 * L₀ * Q) (lo := fun _ => lo)
    (hi := fun _ => x + 4 * r + 1) (A := aeff) (v := Φ)
    (H := fun t y => (ε t - Ab t y) * Φ t y) hν1 hν2
    (hΦc.mono fun p hp => hp.1) (fun t ht y hy => hdx t ht y hy.1)
    (fun t ht y hy => hpde t ht y hy.1) hs hr0
    (fun t _ _ => ⟨by linarith, by linarith⟩)
    (fun t ht htr => by
      obtain ⟨-, -, h3⟩ := hcmp t ht htr
      constructor
      · rw [abs_mul, abs_of_pos hx0]
        have h4 : |aeff t| * x ≤ 5 / 2 * a s * x := mul_le_mul_of_nonneg_right h3 hx0.le
        have h5 : |aeff t| * x ≤ 5 / 2 * Q := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
        have h7 : r * (5 / 2 * Q) = 5 / 2 * (r * Q) := by ring
        rw [h7, hrQ] at h6
        linarith
      · have h5 : |aeff t| ≤ 5 / 2 * Q := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 hr2.le
        have h7 : r ^ 2 * (5 / 2 * Q) = 5 / 2 * (r ^ 2 * Q) := by ring
        rw [h7] at h6
        linarith)
    (fun t ht _ y hy => by
      have ht' : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      exact (hval t ht' y (hylo y hy.1)).trans (hmono t ht' s hs ht.2))
    (by positivity)
    (fun t ht0 htr hts y hy => by
      have ht' : t ∈ Icc s₀ s₁ := ⟨ht0.le, hts.le.trans hs.2⟩
      have hto : t ∈ Ioo s₀ s₁ := ⟨ht0, lt_of_lt_of_le hts hs.2⟩
      have hyl : lo < y := hylo y hy.1.le
      obtain ⟨hP2, -, -⟩ := hcmp t ⟨ht0.le, hts.le⟩ htr.le
      obtain ⟨hA0, hA1⟩ := hAb t hto y hyl
      have hPt0 : 0 ≤ P t := by linarith [(hS.pos t ht').2.1]
      have hP4 : P t ^ 2 ≤ 4 * P s ^ 2 := by
        have := pow_le_pow_left₀ hPt0 hP2 2
        have e : (2 * P s) ^ 2 = 4 * P s ^ 2 := by ring
        linarith
      have hA2 : Ab t y ≤ 4 * Cp * P s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hP4 hCp
        linarith
      have h1 : |ε t - Ab t y| ≤ 1 + 4 * Cp * P s ^ 2 := by
        have h2 := abs_sub (ε t) (Ab t y)
        rw [abs_of_nonneg hA0] at h2
        linarith [hε t ht']
      show |(ε t - Ab t y) * Φ t y| ≤ (1 + 4 * Cp * P s ^ 2) * M s
      rw [abs_mul]
      exact mul_le_mul h1 ((hval t ht' y hyl).trans (hmono t ht' s hs hts.le)) (abs_nonneg _)
        (by positivity))
    (by positivity)
    (fun hsr y hy => by
      have hs₀I : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      obtain ⟨hP2, ha2, -⟩ := hcmp s₀ hs₀I (by linarith)
      have hyl : lo < y := hylo y hy.1.le
      obtain ⟨hd, hb⟩ := hinit y hyl
      refine ⟨hd, hb.trans ?_⟩
      have hy2 : y ≤ 2 * x := by linarith [hy.2]
      have hy0 : 0 ≤ y := by linarith
      have h1 : a s₀ * y ≤ 5 / 4 * a s * (2 * x) :=
        mul_le_mul ha2 hy2 hy0 (by linarith)
      have h2 : P s₀ + a s₀ * y ≤ 4 * Q := by
        have e : 5 / 4 * a s * (2 * x) = 5 / 2 * (a s * x) := by ring
        rw [hQ]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hL₀
      linarith)
    (by
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h]
        exact (hinit x (by linarith)).1
      · exact (hdx s ⟨h, hs.2⟩ x (by linarith)).hasDerivAt)
  refine key.trans ?_
  have e1 : M s / r = 160 * (Q * M s) := by
    rw [hr]; field_simp
  have e2 : r * ((1 + 4 * Cp * P s ^ 2) * M s) ≤ (1 + 4 * Cp) * (Q * M s) := by
    have h1 : 1 + 4 * Cp * P s ^ 2 ≤ (1 + 4 * Cp) * Q ^ 2 := by
      have h2 : P s ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hPQ 2
      have h3 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
      have h4 := mul_le_mul_of_nonneg_left h2 hCp
      have e : (1 + 4 * Cp) * Q ^ 2 = Q ^ 2 + 4 * (Cp * Q ^ 2) := by ring
      linarith
    have h2 : r * ((1 + 4 * Cp * P s ^ 2) * M s) ≤ r * (((1 + 4 * Cp) * Q ^ 2) * M s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hM0) hr0.le
    have h3 : r * (((1 + 4 * Cp) * Q ^ 2) * M s) = (r * Q) * ((1 + 4 * Cp) * (Q * M s)) := by ring
    rw [h3, hrQ] at h2
    have h4 : 0 ≤ (1 + 4 * Cp) * (Q * M s) := by positivity
    linarith
  have h1 : M s / r + r * ((1 + 4 * Cp * P s ^ 2) * M s) + 4 * L₀ * Q ≤
      (165 + 4 * Cp) * (Q * (M s + L₀)) := by
    rw [e1]
    have h2 : 0 ≤ Q * M s := by positivity
    have h3 : 0 ≤ Q * L₀ := by positivity
    have h4 : 0 ≤ Cp * (Q * L₀) := by positivity
    have e3 : (165 + 4 * Cp) * (Q * (M s + L₀)) =
        165 * (Q * M s) + 4 * Cp * (Q * M s) + 165 * (Q * L₀) + 4 * (Cp * (Q * L₀)) := by ring
    have e4 : (1 + 4 * Cp) * (Q * M s) = Q * M s + 4 * Cp * (Q * M s) := by ring
    have e5 : 4 * L₀ * Q = 4 * (Q * L₀) := by ring
    rw [e3, e5]
    rw [e4] at e2
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hC₁0
  refine h2.trans (le_of_eq ?_)
  rw [hQ]; ring

end ThermoBlowup

namespace ThermoBlowup.DynCold

/-! ### The hot part of the prepared norm on a subset of the hot half-line -/

/-- **The hot part of the prepared fuel bound** (Corollary `hotfuelgradv5:prepared`) of a
normalized fuel gradient `g` on a subset `S` of the hot half-line, with bound `N`:

* the prepared fuel tail `P^H(1 + x)^{−J_sp}|g(x)| ≤ N` on `S`;
* the compact hot supremum `|g(x)| ≤ N` on `S ∩ [0, 3]`;
* the common Gaussian norm `(∫_S g²e^{−ax²/2})^{1/2} ≤ N/√P`;
* the natural mass `∫_S |g|e^{−aLx²/2} ≤ Nμ` and natural norm
  `(∫_S g²e^{−aLx²/2})^{1/2} ≤ N√μ`, `L = ν⁻¹`,

all integrals being convergent. -/
structure HotPreparedOn (a P μ ν H Jsp N : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop where
  tail : ∀ x ∈ S, P ^ H * (1 + x) ^ (-Jsp) * |g x| ≤ N
  compact : ∀ x ∈ S, x ≤ 3 → |g x| ≤ N
  common_int : IntegrableOn (fun x => g x ^ 2 * gw a x) S
  common : √(∫ x in S, g x ^ 2 * gw a x) ≤ N / √P
  mass_int : IntegrableOn (fun x => |g x| * gwNu a ν x) S
  mass : (∫ x in S, |g x| * gwNu a ν x) ≤ N * μ
  natural_int : IntegrableOn (fun x => g x ^ 2 * gwNu a ν x) S
  natural : √(∫ x in S, g x ^ 2 * gwNu a ν x) ≤ N * √μ

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos (1 / 2)
  by_contra hc
  rw [not_le] at hc
  have : 2 * 2 < Real.exp (1 / 2) * Real.exp (1 / 2) :=
    mul_lt_mul hc hc.le (by norm_num) h0.le
  linarith

/-- A measurable function dominated by `c(1 + x)^kG_b(x)` on a subset of `[1, ∞)` is integrable
there with integral at most `2ce^{−b/2}∫₀^∞(1 + x)^kG₁`. -/
lemma integral_le_tail_moment {b : ℝ} (hb : 1 ≤ b) (k : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hS1 : S ⊆ Ici 1) {G : ℝ → ℝ} (hG : Measurable G) {c : ℝ} (hc : 0 ≤ c)
    (hG0 : ∀ x ∈ S, 0 ≤ G x) (hGb : ∀ x ∈ S, G x ≤ c * ((1 + x) ^ k * gw b x)) :
    IntegrableOn G S ∧ ∫ x in S, G x ≤ c * (2 * Real.exp (-(b / 2)) * momC k) := by
  obtain ⟨h1, h2⟩ := tail_moment_le hb le_rfl k
  have h1' : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ici 1) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
  have h1S : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) S := h1'.mono_set hS1
  have hφS : IntegrableOn (fun x : ℝ => c * ((1 + x) ^ k * gw b x)) S := h1S.const_mul c
  have hGi : IntegrableOn G S := by
    refine Integrable.mono' hφS hG.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hS]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_of_nonneg (hG0 x hx)]
    exact hGb x hx
  refine ⟨hGi, ?_⟩
  have h3 : ∫ x in S, G x ≤ ∫ x in S, c * ((1 + x) ^ k * gw b x) :=
    setIntegral_mono_on hGi hφS hS hGb
  have h4 : ∫ x in S, c * ((1 + x) ^ k * gw b x) = c * ∫ x in S, (1 + x) ^ k * gw b x :=
    integral_const_mul _ _
  have h5 : ∫ x in S, (1 + x) ^ k * gw b x ≤ ∫ x in Ici (1 : ℝ), (1 + x) ^ k * gw b x := by
    refine setIntegral_mono_set h1' ?_ (Eventually.of_forall hS1)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ici]
    exact Eventually.of_forall fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ici.mp hx]) _) (gw_pos _ _).le
  rw [integral_Ici_eq_integral_Ioi] at h5
  have h6 : Real.exp (1 / 2) * Real.exp (-(b / 2)) * momC k ≤
      2 * Real.exp (-(b / 2)) * momC k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right exp_half_le_two (Real.exp_pos _).le)
      (momC_nonneg k)
  rw [h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (h5.trans (h2.trans h6)) hc)

/-- The constant of `hotPreparedOn_of_pointwise`. -/
noncomputable def hotK : ℝ := 257 + 8 * momC 8 + 2 * momC 4

lemma hotK_facts : 257 ≤ hotK ∧ 8 * momC 8 ≤ hotK ∧ 2 * momC 4 ≤ hotK := by
  unfold hotK
  have h8 := momC_nonneg 8
  have h4 := momC_nonneg 4
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The hot prepared bound from one pointwise envelope**: if `|g(x)| ≤ nP^{−H}(1 + x)⁴` on
`S ⊆ [1, ∞)`, then all the bounds of `HotPreparedOn` hold with `N = K₀an` (`J_sp ≥ 4`,
`P ≤ 4ae^{a/2}`, `e^{−a/(2ν)} ≤ μ`). -/
theorem hotPreparedOn_of_pointwise {a P μ ν H Jsp n : ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hPa : P ≤ 4 * a * Real.exp (a / 2))
    (hμ : Real.exp (-(a / (2 * ν))) ≤ μ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hH : 0 ≤ H)
    (hJsp : 4 ≤ Jsp) (hn : 0 ≤ n) (hS : MeasurableSet S) (hS1 : S ⊆ Ici 1) (hg : Measurable g)
    (h : ∀ x ∈ S, |g x| ≤ n * P ^ (-H) * (1 + x) ^ 4) :
    HotPreparedOn a P μ ν H Jsp (hotK * a * n) S g := by
  obtain ⟨hK1, hK2, hK3⟩ := hotK_facts
  have hm8 := momC_nonneg 8
  have hm4 := momC_nonneg 4
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (Real.exp_pos _) hμ
  have hK0 : 0 ≤ hotK := by linarith
  have hKa : hotK ≤ hotK * a := le_mul_of_one_le_right hK0 ha
  have hKa1 : 257 ≤ hotK * a := hK1.trans hKa
  have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPH0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hx1 : ∀ x ∈ S, 1 ≤ x := fun x hx => hS1 hx
  have h' : ∀ x ∈ S, |g x| ≤ n * (1 + x) ^ 4 := by
    intro x hx
    refine (h x hx).trans ?_
    have h4 : 0 ≤ (1 + x) ^ 4 := pow_nonneg (by linarith [hx1 x hx]) _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn hPH1) h4
  have hsq : ∀ x ∈ S, g x ^ 2 ≤ n ^ 2 * (1 + x) ^ 8 := by
    intro x hx
    have h1 := sq_le_of_abs_le (h' x hx)
    have e : (n * (1 + x) ^ 4) ^ 2 = n ^ 2 * (1 + x) ^ 8 := by ring
    linarith
  have hgwm : ∀ b : ℝ, Measurable (gw b) := fun b => by unfold gw; fun_prop
  have hb1 : 1 ≤ a / ν := by
    rw [le_div_iff₀ hν0]; linarith
  have hν2a : a / ν / 2 = a / (2 * ν) := by field_simp
  have hN0 : 0 ≤ hotK * a * n := by positivity
  -- the common Gaussian norm
  obtain ⟨i1, i2⟩ := integral_le_tail_moment (G := fun x => g x ^ 2 * gw a x) ha 8 hS hS1
    ((hg.pow_const 2).mul (hgwm a)) (sq_nonneg n)
    (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_right (hsq x hx) (gw_pos a x).le
      have e : n ^ 2 * (1 + x) ^ 8 * gw a x = n ^ 2 * ((1 + x) ^ 8 * gw a x) := by ring
      linarith)
  -- the natural mass
  obtain ⟨j1, j2⟩ := integral_le_tail_moment (G := fun x => |g x| * gw (a / ν) x) hb1 4 hS hS1
    ((continuous_abs.measurable.comp hg).mul (hgwm (a / ν))) hn
    (fun x _ => mul_nonneg (abs_nonneg _) (gw_pos _ _).le)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_right (h' x hx) (gw_pos (a / ν) x).le
      have e : n * (1 + x) ^ 4 * gw (a / ν) x = n * ((1 + x) ^ 4 * gw (a / ν) x) := by ring
      linarith)
  -- the natural norm
  obtain ⟨k1, k2⟩ := integral_le_tail_moment (G := fun x => g x ^ 2 * gw (a / ν) x) hb1 8 hS hS1
    ((hg.pow_const 2).mul (hgwm (a / ν))) (sq_nonneg n)
    (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_right (hsq x hx) (gw_pos (a / ν) x).le
      have e : n ^ 2 * (1 + x) ^ 8 * gw (a / ν) x = n ^ 2 * ((1 + x) ^ 8 * gw (a / ν) x) := by
        ring
      linarith)
  rw [hν2a] at j2 k2
  have hKsq : hotK ≤ (hotK * a) ^ 2 := by
    have h1 : hotK * a * 1 ≤ hotK * a * (hotK * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : (hotK * a) ^ 2 = hotK * a * (hotK * a) := by ring
    linarith
  refine ⟨?_, ?_, i1, ?_, j1, ?_, k1, ?_⟩
  · -- the tail
    intro x hx
    have hx1' := hx1 x hx
    have h1x : 1 ≤ 1 + x := by linarith
    have hw0 : 0 ≤ P ^ H * (1 + x) ^ (-Jsp) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith) _)
    have e1 : P ^ H * P ^ (-H) = 1 := by
      rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have e2 : (1 + x) ^ (-Jsp) * (1 + x) ^ 4 ≤ 1 := by
      have h3 : (1 + x) ^ 4 = (1 + x) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [h3, ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
    calc P ^ H * (1 + x) ^ (-Jsp) * |g x|
        ≤ P ^ H * (1 + x) ^ (-Jsp) * (n * P ^ (-H) * (1 + x) ^ 4) :=
          mul_le_mul_of_nonneg_left (h x hx) hw0
      _ = (P ^ H * P ^ (-H)) * n * ((1 + x) ^ (-Jsp) * (1 + x) ^ 4) := by ring
      _ ≤ 1 * n * 1 := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left e2 (by linarith)
      _ ≤ hotK * a * n := by
          have := mul_le_mul_of_nonneg_right hKa1 hn
          linarith
  · -- the compact supremum
    intro x hx hx3
    have hx1' := hx1 x hx
    have h4 : (1 + x) ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h5 := mul_le_mul_of_nonneg_left h4 hn
    have h6 := mul_le_mul_of_nonneg_right hKa1 hn
    have h7 := h' x hx
    norm_num at h5
    linarith
  · -- the common Gaussian norm
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hN0 (Real.sqrt_nonneg _), i2.trans ?_⟩
    rw [div_pow, Real.sq_sqrt hP0.le, le_div_iff₀ hP0]
    have h1 : P * Real.exp (-(a / 2)) ≤ 4 * a := by
      have h2 := mul_le_mul_of_nonneg_right hPa (Real.exp_pos (-(a / 2))).le
      have e : 4 * a * Real.exp (a / 2) * Real.exp (-(a / 2)) = 4 * a := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    have h3 : n ^ 2 * (2 * Real.exp (-(a / 2)) * momC 8) * P =
        2 * momC 8 * n ^ 2 * (P * Real.exp (-(a / 2))) := by ring
    rw [h3]
    have h4 : 2 * momC 8 * n ^ 2 * (P * Real.exp (-(a / 2))) ≤ 2 * momC 8 * n ^ 2 * (4 * a) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : 2 * momC 8 * n ^ 2 * (4 * a) = (8 * momC 8) * a * n ^ 2 := by ring
    have h6 : (8 * momC 8) * a ≤ (hotK * a) ^ 2 := by
      have h7 : (8 * momC 8) * a ≤ hotK * a := mul_le_mul_of_nonneg_right hK2 ha0
      have h8 : hotK * a * 1 ≤ hotK * a * (hotK * a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e : (hotK * a) ^ 2 = hotK * a * (hotK * a) := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg n)
    have e : (hotK * a * n) ^ 2 = (hotK * a) ^ 2 * n ^ 2 := by ring
    linarith
  · -- the natural mass
    refine j2.trans ?_
    have h1 : 2 * Real.exp (-(a / (2 * ν))) * momC 4 ≤ 2 * μ * momC 4 :=
      mul_le_mul_of_nonneg_right (by linarith) hm4
    have h2 := mul_le_mul_of_nonneg_left h1 hn
    have h3 : 2 * momC 4 ≤ hotK * a := hK3.trans hKa
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hn hμ0.le)
    have e1 : n * (2 * μ * momC 4) = 2 * momC 4 * (n * μ) := by ring
    have e2 : hotK * a * n * μ = hotK * a * (n * μ) := by ring
    linarith
  · -- the natural norm
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg hN0 (Real.sqrt_nonneg _), k2.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hμ0.le]
    have h1 : 2 * Real.exp (-(a / (2 * ν))) * momC 8 ≤ 2 * μ * momC 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hm8
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg n)
    have h3 : 2 * momC 8 ≤ (hotK * a) ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg n) hμ0.le)
    have e1 : n ^ 2 * (2 * μ * momC 8) = 2 * momC 8 * (n ^ 2 * μ) := by ring
    have e2 : (hotK * a * n) ^ 2 * μ = (hotK * a) ^ 2 * (n ^ 2 * μ) := by ring
    linarith

/-- The bounds pass to measurable subsets and to larger constants (in particular to every later
hot cut). -/
lemma HotPreparedOn.mono {a P μ ν H Jsp N N' : ℝ} {S S' : Set ℝ} {g : ℝ → ℝ}
    (h : HotPreparedOn a P μ ν H Jsp N S g) (hSS : S' ⊆ S) (hS : MeasurableSet S)
    (hN : N ≤ N') (hμ : 0 ≤ μ) : HotPreparedOn a P μ ν H Jsp N' S' g := by
  have hsub : S' ≤ᵐ[volume] S := Eventually.of_forall hSS
  have hgn : ∀ x, 0 ≤ gwNu a ν x := fun x => (Real.exp_pos _).le
  have m1 : ∫ x in S', g x ^ 2 * gw a x ≤ ∫ x in S, g x ^ 2 * gw a x := by
    refine setIntegral_mono_set h.common_int ?_ hsub
    rw [Filter.EventuallyLE, ae_restrict_iff' hS]
    exact Eventually.of_forall fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  have m2 : ∫ x in S', |g x| * gwNu a ν x ≤ ∫ x in S, |g x| * gwNu a ν x := by
    refine setIntegral_mono_set h.mass_int ?_ hsub
    rw [Filter.EventuallyLE, ae_restrict_iff' hS]
    exact Eventually.of_forall fun x _ => mul_nonneg (abs_nonneg _) (hgn x)
  have m3 : ∫ x in S', g x ^ 2 * gwNu a ν x ≤ ∫ x in S, g x ^ 2 * gwNu a ν x := by
    refine setIntegral_mono_set h.natural_int ?_ hsub
    rw [Filter.EventuallyLE, ae_restrict_iff' hS]
    exact Eventually.of_forall fun x _ => mul_nonneg (sq_nonneg _) (hgn x)
  refine ⟨fun x hx => (h.tail x (hSS hx)).trans hN, fun x hx h3 => (h.compact x (hSS hx) h3).trans hN,
    h.common_int.mono_set hSS, ?_, h.mass_int.mono_set hSS, ?_, h.natural_int.mono_set hSS, ?_⟩
  · exact ((Real.sqrt_le_sqrt m1).trans h.common).trans
      (div_le_div_of_nonneg_right hN (Real.sqrt_nonneg _))
  · exact (m2.trans h.mass).trans (mul_le_mul_of_nonneg_right hN hμ)
  · exact ((Real.sqrt_le_sqrt m3).trans h.natural).trans
      (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _))

/-! ### Pointwise envelopes of the normalized fuel gradient -/

/-- The hot fuel gradient `(hotfuelgradv5:polynomial)` divided by `PΔ`: `≤ 2n_fn_δ²P^{−H}(1 + x)⁴`
for `H ≤ J + 2`. -/
lemma hot_region_pointwise {nf nd Δ P J H a x d : ℝ} (hnf : 0 ≤ nf) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hP : 1 ≤ P) (hHJ : H ≤ J + 2) (ha0 : 0 ≤ a) (haP : a ≤ P) (hx : 0 ≤ x)
    (h : |d| ≤ nf * (nd * Δ) ^ 2 * P ^ (-J - 1) *
      (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ))) :
    |d / (P * Δ)| ≤ 2 * nf * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 := by
  have hP0 : 0 < P := by linarith
  have hPΔ : 0 < P * Δ := mul_pos hP0 hΔ0
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have h72 : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four h1x (by norm_num)
  have hx52 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 :=
    ((Real.rpow_le_rpow hx (by linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num))).trans h72
  have hx72 : x ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 :=
    (Real.rpow_le_rpow hx (by linarith) (by norm_num)).trans h72
  have hx72' : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg hx _
  have haP1 : a / P ≤ 1 := by rw [div_le_one hP0]; exact haP
  have hsum : x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) ≤ 2 * (1 + x) ^ 4 := by
    have : a / P * x ^ (7 / 2 : ℝ) ≤ 1 * x ^ (7 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right haP1 hx72'
    linarith
  have hPJ : P ^ (-J - 1) ≤ P ^ (-H) * P := by
    have e : P ^ (-H) * P = P ^ (-H + 1) := by rw [Real.rpow_add hP0, Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-J - 1) := Real.rpow_nonneg hP0.le _
  have hPH0 : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP0.le _
  have hA : 0 ≤ nf * (nd * Δ) ^ 2 := mul_nonneg hnf (sq_nonneg _)
  have h1 : |d| ≤ nf * (nd * Δ) ^ 2 * (P ^ (-H) * P) * (2 * (1 + x) ^ 4) :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hPJ hA) hsum
      (add_nonneg (Real.rpow_nonneg hx _) (mul_nonneg (div_nonneg ha0 hP0.le) hx72'))
      (mul_nonneg hA (mul_nonneg hPH0 hP0.le)))
  rw [abs_div, abs_of_pos hPΔ, div_le_iff₀ hPΔ]
  refine h1.trans ?_
  have hΔ2 : Δ * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hΔ1 hΔ0.le
  have hB : 0 ≤ 2 * nf * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 * P := by positivity
  have h2 := mul_le_mul_of_nonneg_left hΔ2 hB
  have e1 : nf * (nd * Δ) ^ 2 * (P ^ (-H) * P) * (2 * (1 + x) ^ 4) =
      2 * nf * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 * P * (Δ * Δ) := by ring
  have e2 : 2 * nf * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 * (P * Δ) =
      2 * nf * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 * P * (1 * Δ) := by ring
  linarith

/-- The fuel barrier with its powers of `P`: `F̄ ≤ 50C_*aδ²P^{−J−2}x²` from `E ≥ P²/(50x²)`,
`Q_B ≥ 0`, `x ≥ b_h`. -/
lemma barrier_le_sharp {Cst a δ P J E Q bh x : ℝ} (hCst : 0 ≤ Cst) (ha : 0 ≤ a) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hx : 0 < x) (hE : 1 / 50 * P ^ 2 / x ^ 2 ≤ E) (hbx : bh ≤ x) :
    Cst * a * δ ^ 2 * P ^ (-J) / (E * Real.exp Q) * √(bh / x) ≤
      50 * Cst * a * δ ^ 2 * P ^ (-J) * x ^ 2 / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hE0 : 0 < 1 / 50 * P ^ 2 / x ^ 2 := by positivity
  have hEpos : 0 < E := lt_of_lt_of_le hE0 hE
  have hexpQ : 1 ≤ Real.exp Q := Real.one_le_exp hQ
  have hden : 1 / 50 * P ^ 2 / x ^ 2 ≤ E * Real.exp Q :=
    hE.trans (le_mul_of_one_le_right hEpos.le hexpQ)
  have hsq1 : √(bh / x) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hx).mpr hbx)
  have hPJ0 : 0 ≤ P ^ (-J) := Real.rpow_nonneg hP0.le _
  have hnum0 : 0 ≤ Cst * a * δ ^ 2 * P ^ (-J) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCst ha) (sq_nonneg _)) hPJ0
  have h1 : Cst * a * δ ^ 2 * P ^ (-J) / (E * Real.exp Q) ≤
      Cst * a * δ ^ 2 * P ^ (-J) / (1 / 50 * P ^ 2 / x ^ 2) :=
    div_le_div_of_nonneg_left hnum0 hE0 hden
  have h3 : Cst * a * δ ^ 2 * P ^ (-J) / (1 / 50 * P ^ 2 / x ^ 2) =
      50 * Cst * a * δ ^ 2 * P ^ (-J) * x ^ 2 / P ^ 2 := by
    field_simp
  have h5 : 0 ≤ Cst * a * δ ^ 2 * P ^ (-J) / (E * Real.exp Q) :=
    div_nonneg hnum0 (mul_nonneg hEpos.le (Real.exp_pos _).le)
  calc Cst * a * δ ^ 2 * P ^ (-J) / (E * Real.exp Q) * √(bh / x)
      ≤ Cst * a * δ ^ 2 * P ^ (-J) / (E * Real.exp Q) * 1 := mul_le_mul_of_nonneg_left hsq1 h5
    _ ≤ 50 * Cst * a * δ ^ 2 * P ^ (-J) * x ^ 2 / P ^ 2 := by rw [mul_one, ← h3]; exact h1

/-- The value term on the cutoff annulus, normalized: `|u| ≤ 50C_*aδ²P^{−J−2}x²` gives
`|u|/(PΔ) ≤ 50C_*an_δ²P^{−H}(1 + x)⁴`. -/
lemma value_term_pointwise {Cst nd Δ P J H a x u : ℝ} (hCst : 0 ≤ Cst) (hΔ0 : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (hP : 1 ≤ P) (hHJ : H ≤ J + 2) (ha0 : 0 ≤ a) (hx : 0 ≤ x)
    (h : |u| ≤ 50 * Cst * a * (nd * Δ) ^ 2 * P ^ (-J) * x ^ 2 / P ^ 2) :
    |u| / (P * Δ) ≤ 50 * Cst * a * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 := by
  have hP0 : 0 < P := by linarith
  have hPΔ : 0 < P * Δ := mul_pos hP0 hΔ0
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hx2 : x ^ 2 ≤ (1 + x) ^ 4 :=
    (pow_le_pow_left₀ hx (by linarith) 2).trans (pow_le_pow_right₀ h1x (by norm_num))
  have hPJ : P ^ (-J) / P ^ 2 ≤ P ^ (-H) := by
    have e : P ^ (-J) / P ^ 2 = P ^ (-J - 2) := by
      rw [Real.rpow_sub hP0, Real.rpow_two]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have hPH0 : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP0.le _
  have hA : 0 ≤ 50 * Cst * a * (nd * Δ) ^ 2 := by positivity
  have h1 : |u| ≤ 50 * Cst * a * (nd * Δ) ^ 2 * (P ^ (-H) * (1 + x) ^ 4) := by
    refine h.trans ?_
    have e : 50 * Cst * a * (nd * Δ) ^ 2 * P ^ (-J) * x ^ 2 / P ^ 2 =
        50 * Cst * a * (nd * Δ) ^ 2 * (P ^ (-J) / P ^ 2 * x ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hPJ hx2 (sq_nonneg _) hPH0) hA
  rw [div_le_iff₀ hPΔ]
  refine h1.trans ?_
  have hΔ2 : Δ * Δ ≤ P * Δ := mul_le_mul_of_nonneg_right (hΔ1.trans hP) hΔ0.le
  have hB : 0 ≤ 50 * Cst * a * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hΔ2 hB
  have e1 : 50 * Cst * a * (nd * Δ) ^ 2 * (P ^ (-H) * (1 + x) ^ 4) =
      50 * Cst * a * nd ^ 2 * P ^ (-H) * (1 + x) ^ 4 * (Δ * Δ) := by ring
  linarith

/-- The remote region of the uncut chart: with `|𝓕_x| ≤ C(P + ax)kβ`, `|xf′| ≤ 5(1 + x)^{1/4}`,
`Δ ≥ m₀/P` and `((Ck + 5)/m₀)P^{H+2} ≤ (1 + x)²`, the normalized gradient is at most
`P^{−H}(1 + x)⁴`. -/
lemma remote_pointwise {C k m0 a P Δ β x F' f' H : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hm0 : 0 < m0)
    (haP : a ≤ P) (hP : 1 ≤ P) (hβ0 : 0 ≤ β) (hβP : β ≤ P) (hΔ : m0 / P ≤ Δ)
    (hx : 0 ≤ x) (hF : |F'| ≤ C * (P + a * x) * (k * β))
    (hf : |x * f'| ≤ 5 * (1 + x) ^ (1 / 4 : ℝ))
    (habs : (C * k + 5) / m0 * P ^ (H + 2) ≤ (1 + x) ^ 2) :
    |-(x * (F' - f')) / (P * Δ)| ≤ P ^ (-H) * (1 + x) ^ 4 := by
  have hP0 : 0 < P := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have h1x0 : (0 : ℝ) ≤ 1 + x := by linarith
  have hPΔ : m0 ≤ P * Δ := by
    rw [div_le_iff₀ hP0] at hΔ
    linarith
  have hPΔ0 : 0 < P * Δ := lt_of_lt_of_le hm0 hPΔ
  -- the numerator
  have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le h1x (show (1 / 4 : ℝ) ≤ 2 by norm_num)
    rwa [Real.rpow_two] at h
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hn1 : |x * F'| ≤ C * k * (P ^ 2 * (1 + x) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx]
    have h1 : P + a * x ≤ P * (1 + x) := by
      have := mul_le_mul_of_nonneg_right haP hx
      linarith
    have h2 : C * (P + a * x) * (k * β) ≤ C * (P * (1 + x)) * (k * P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left hβP hk)
        (mul_nonneg hk hβ0) (mul_nonneg hC (mul_nonneg hP0.le h1x0))
    have h3 : x * |F'| ≤ (1 + x) * (C * (P * (1 + x)) * (k * P)) :=
      mul_le_mul (by linarith) (hF.trans h2) (abs_nonneg _) h1x0
    have e : (1 + x) * (C * (P * (1 + x)) * (k * P)) = C * k * (P ^ 2 * (1 + x) ^ 2) := by ring
    linarith
  have hn2 : |x * f'| ≤ 5 * (P ^ 2 * (1 + x) ^ 2) := by
    have h1 : 1 * (1 + x) ^ 2 ≤ P ^ 2 * (1 + x) ^ 2 :=
      mul_le_mul_of_nonneg_right hP2 (sq_nonneg _)
    linarith
  have hnum : |-(x * (F' - f'))| ≤ (C * k + 5) * (P ^ 2 * (1 + x) ^ 2) := by
    have e : -(x * (F' - f')) = x * f' - x * F' := by ring
    rw [e]
    have h1 := abs_sub (x * f') (x * F')
    have e2 : (C * k + 5) * (P ^ 2 * (1 + x) ^ 2) =
        C * k * (P ^ 2 * (1 + x) ^ 2) + 5 * (P ^ 2 * (1 + x) ^ 2) := by ring
    linarith
  rw [abs_div, abs_of_pos hPΔ0]
  have hn0 : 0 ≤ (C * k + 5) * (P ^ 2 * (1 + x) ^ 2) := (abs_nonneg _).trans hnum
  have h1 : |-(x * (F' - f'))| / (P * Δ) ≤ (C * k + 5) * (P ^ 2 * (1 + x) ^ 2) / m0 :=
    (div_le_div_of_nonneg_right hnum hPΔ0.le).trans (div_le_div_of_nonneg_left hn0 hm0 hPΔ)
  refine h1.trans ?_
  have hPH0 : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP0.le _
  have e3 : P ^ 2 = P ^ (H + 2) * P ^ (-H) := by
    rw [← Real.rpow_add hP0, show H + 2 + -H = (2 : ℝ) by ring, Real.rpow_two]
  have e4 : (C * k + 5) * (P ^ 2 * (1 + x) ^ 2) / m0 =
      (C * k + 5) / m0 * P ^ (H + 2) * (P ^ (-H) * (1 + x) ^ 2) := by
    rw [e3]; ring
  rw [e4]
  have h2 := mul_le_mul_of_nonneg_right habs (mul_nonneg hPH0 (sq_nonneg (1 + x)))
  have e5 : (1 + x) ^ 2 * (P ^ (-H) * (1 + x) ^ 2) = P ^ (-H) * (1 + x) ^ 4 := by ring
  linarith

/-- **Absorption of the polynomial losses on the remote region**: `N(a)P^{H+2} ≤ (R_g/λ)²` for
large `β`, since `λ = e^{(𝒲 − B)/2 + h}` with `B ≥ 7β log β`. -/
lemma remote_absorb (N : PosPoly) {H Rg : ℝ} (hH : 0 ≤ H) (hRg : 0 < Rg) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ {a P B W h lam : ℝ}, 1 ≤ β → 1 ≤ Real.log β → 1 ≤ a →
      a ≤ 3 * Real.log β → 1 ≤ P → P ≤ 2 * β * a → 7 * β * Real.log β ≤ B →
      W ≤ 4 * Real.log β → |h| ≤ 1 → lam = Real.exp ((W - B) / 2 + h) →
      N.eval a * P ^ (H + 2) ≤ (Rg / lam) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ Finset.range (N.deg + 1), N.coeff k := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact posPoly_sum_nonneg N
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = S * 3 ^ N.deg * (6 : ℝ) ^ (H + 2) := ⟨_, rfl⟩
  have h60 : (0 : ℝ) ≤ (6 : ℝ) ^ (H + 2) := Real.rpow_nonneg (by norm_num) _
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hRg2 : 0 < Rg ^ 2 := by positivity
  refine ⟨C / Rg ^ 2 + N.deg + 2 * H + 10, ?_⟩
  intro β hβ a P B W h lam hβ1 hl1 ha1 hal hP1 hPa hB hW hh hlam
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log β := ⟨_, rfl⟩
  rw [← hℓ] at hl1 hal hB hW
  have hβ0 : 0 < β := by linarith
  have hβe : β = Real.exp ℓ := by rw [hℓ, Real.exp_log hβ0]
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hℓβ : ℓ ≤ β := by rw [hβe]; linarith [Real.add_one_le_exp ℓ]
  -- the left side
  have hNa : N.eval a ≤ S * 3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ) := by
    have h1 := posPoly_eval_le N ha1
    rw [← hS] at h1
    have h2 : a ^ N.deg ≤ (3 * β) ^ N.deg := pow_le_pow_left₀ ha0 (by linarith) _
    have h3 : (3 * β) ^ N.deg = 3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ) := by
      rw [mul_pow, hβe, ← Real.exp_nat_mul]
    have h4 := mul_le_mul_of_nonneg_left h2 hS0
    rw [h3] at h4
    have e : S * (3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ)) =
        S * 3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ) := by ring
    linarith
  have hPP : P ^ (H + 2) ≤ (6 : ℝ) ^ (H + 2) * Real.exp (2 * (H + 2) * ℓ) := by
    have h1 : P ≤ 6 * Real.exp (2 * ℓ) := by
      have h2 : 2 * β * a ≤ 2 * β * (3 * β) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e : Real.exp (2 * ℓ) = β * β := by
        rw [two_mul, Real.exp_add, ← hβe]
      rw [e]
      have e2 : 2 * β * (3 * β) = 6 * (β * β) := by ring
      linarith
    have h2 := Real.rpow_le_rpow hP0 h1 (by linarith : (0 : ℝ) ≤ H + 2)
    have e : (6 * Real.exp (2 * ℓ)) ^ (H + 2) =
        (6 : ℝ) ^ (H + 2) * Real.exp (2 * (H + 2) * ℓ) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    rw [e] at h2
    exact h2
  have hL : N.eval a * P ^ (H + 2) ≤ C * Real.exp (((N.deg : ℝ) + 2 * (H + 2)) * ℓ) := by
    have h1 := mul_le_mul hNa hPP (Real.rpow_nonneg hP0 _)
      (by positivity : (0 : ℝ) ≤ S * 3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ))
    have e : S * 3 ^ N.deg * Real.exp ((N.deg : ℝ) * ℓ) *
        ((6 : ℝ) ^ (H + 2) * Real.exp (2 * (H + 2) * ℓ)) =
        C * Real.exp (((N.deg : ℝ) + 2 * (H + 2)) * ℓ) := by
      rw [hC, add_mul, Real.exp_add]; ring
    linarith
  -- the right side
  have hRR : (Rg / lam) ^ 2 = Rg ^ 2 * Real.exp (B - W - 2 * h) := by
    rw [hlam, div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  rw [hRR]
  refine hL.trans ?_
  have hCR : C ≤ Rg ^ 2 * Real.exp (C / Rg ^ 2) := by
    have h1 : C / Rg ^ 2 ≤ Real.exp (C / Rg ^ 2) := by
      linarith [Real.add_one_le_exp (C / Rg ^ 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 hRg2.le
    have e : Rg ^ 2 * (C / Rg ^ 2) = C := by field_simp
    linarith
  have h1 : C * Real.exp (((N.deg : ℝ) + 2 * (H + 2)) * ℓ) ≤
      Rg ^ 2 * Real.exp (C / Rg ^ 2) * Real.exp (((N.deg : ℝ) + 2 * (H + 2)) * ℓ) :=
    mul_le_mul_of_nonneg_right hCR (Real.exp_pos _).le
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hRg2.le
  apply Real.exp_le_exp.mpr
  have hh1 := (abs_le.mp hh).2
  have hCR0 : 0 ≤ C / Rg ^ 2 := div_nonneg hC0 hRg2.le
  have h2 : (C / Rg ^ 2 + N.deg + 2 * H + 10) * ℓ ≤ β * ℓ :=
    mul_le_mul_of_nonneg_right hβ (by linarith)
  have h3 : C / Rg ^ 2 ≤ C / Rg ^ 2 * ℓ := le_mul_of_one_le_right hCR0 hl1
  have h4 : 0 ≤ β * ℓ := by positivity
  have e1 : (C / Rg ^ 2 + N.deg + 2 * H + 10) * ℓ =
      C / Rg ^ 2 * ℓ + ((N.deg : ℝ) + 2 * (H + 2)) * ℓ + 6 * ℓ := by ring
  have e2 : 7 * β * ℓ = 7 * (β * ℓ) := by ring
  linarith

/-- **The absorption beyond the flattening radius**: if `0 ≤ T ≤ σΘ` at the physical point `λx`,
`σ < 1`, then `𝒜 = Ee^{v + Q_B(y_h + v)} = λ²e^{T^ρ} ≤ e^{𝒲_h − (1 − σ^ρ)B} ≤ 1` for large `β`. -/
lemma flattened_potential {ρ : ℕ} (hρ : 2 ≤ ρ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ β₁ : ℝ, ∀ {ν x : ℝ} {y : ChartState} {T : ℝ → ℝ → ℝ}, β₁ ≤ y.β → 1 ≤ y.β → 0 < y.K →
      1 ≤ Real.log y.β → |y.h| ≤ 1 → 7 * y.β * Real.log y.β ≤ y.B ρ →
      calW y.β ≤ 4 * Real.log y.β →
      0 ≤ T y.τ (y.lam ρ * x) → T y.τ (y.lam ρ * x) ≤ σ * y.Theta ρ →
      Real.exp (profW ν y.β x) * rawExp ρ (y.B ρ) (profW ν y.β x - calW y.β - 2 * y.h)
        (y.rawZv ν ρ T x) ≤ 1 := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hσρ : σ ^ (ρ : ℝ) < 1 := Real.rpow_lt_one hσ0 hσ1 hρ0
  have hσρ' : 0 < 1 - σ ^ (ρ : ℝ) := by linarith
  refine ⟨1 / (1 - σ ^ (ρ : ℝ)), ?_⟩
  intro ν x y T hβ hβ1 hK hl1 hh hB hW hT0 hT1
  have hβ0 : 0 < y.β := by linarith
  obtain ⟨hΘ, hq, hΘρ⟩ := theta_facts hρ hβ0 hK
  have hΘ' : 0 < y.Theta ρ := hΘ
  have hq' : y.β / y.K = (ρ : ℝ) * y.Theta ρ ^ ((ρ : ℝ) - 1) := hq
  have hΘρ' : y.Theta ρ ^ (ρ : ℝ) = y.B ρ := hΘρ
  have hqpos : 0 < y.β / y.K := div_pos hβ0 hK
  have hqΘ : y.β / y.K * y.Theta ρ = (ρ : ℝ) * y.B ρ := by
    rw [hq', ← hΘρ', mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hΘ'.ne']
    congr 1; ring
  have hTform : T y.τ (y.lam ρ * x) = y.Theta ρ +
      ((profW ν y.β x - calW y.β - 2 * y.h) + y.rawZv ν ρ T x) / (y.β / y.K) := by
    have e : y.rawZv ν ρ T x = y.β / y.K * (T y.τ (y.lam ρ * x) - y.Theta ρ) -
        profW ν y.β x + (calW y.β + 2 * y.h) := rfl
    rw [e]
    field_simp
    ring
  have key := reaction_exponent_identity (Θ := y.Theta ρ) (ρ := (ρ : ℝ)) (B := y.B ρ)
    (q := y.β / y.K) (T := T y.τ (y.lam ρ * x)) (y := profW ν y.β x - calW y.β - 2 * y.h)
    (v := y.rawZv ν ρ T x) (W := calW y.β) (h := y.h) (w₀ := profW ν y.β x)
    (lam2 := Real.exp (calW y.β - y.B ρ + 2 * y.h)) hΘ' hρ0 hΘρ'.symm hqΘ hTform hT0 rfl rfl
  have hcap := absorption_cap (lam2 := Real.exp (calW y.β - y.B ρ + 2 * y.h))
    (W := calW y.β + 2 * y.h) (B := y.B ρ) (Tρ := T y.τ (y.lam ρ * x) ^ (ρ : ℝ))
    (σρ := σ ^ (ρ : ℝ)) (Real.exp_pos _) (by rw [Real.log_exp]; ring)
    (by
      have h1 := Real.rpow_le_rpow hT0 hT1 hρ0.le
      rw [Real.mul_rpow hσ0 hΘ'.le, hΘρ'] at h1
      exact h1)
    (by
      have h1 := (abs_le.mp hh).2
      have h2 : 1 ≤ y.β * (1 - σ ^ (ρ : ℝ)) := by
        rwa [div_le_iff₀ hσρ'] at hβ
      have h3 : 1 * Real.log y.β ≤ y.β * (1 - σ ^ (ρ : ℝ)) * Real.log y.β :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hB hσρ'.le
      have e : (1 - σ ^ (ρ : ℝ)) * (7 * y.β * Real.log y.β) =
          7 * (y.β * (1 - σ ^ (ρ : ℝ)) * Real.log y.β) := by ring
      linarith)
  have h5 := hcap.2
  rw [key] at h5
  exact h5

/-! ### The cut defined with the maximum-defined scale -/

/-- **The hot cut in the maximum-defined scale** `P_max = (2 max E/ν)^{1/2}`: since `P_max/P_b → 1`,
for `k < k'` the cut `x_{k'}` computed with `P_max` lies beyond the cut `x_k` computed with `P_b`,
for large `β` (enlarge the logarithmic constant). -/
lemma cutPoint_max_scale {k k' : ℝ} (hk : 0 < k) (hkk : k < k') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      cutPoint k (Dyn.refP ν β) ≤ cutPoint k' (ThermoBlowup.refP canonK canonK' ν β) := by
  obtain ⟨βS, hS⟩ := asm_scale canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hd : 0 < k' - k := by linarith
  refine ⟨max (max βS βZ) (max βC (Real.exp (4 * (k' + 2) / (k' - k) + k / (k' - k)))),
    fun β hβ ν hν => ?_⟩
  have h1 : βS ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βZ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βC ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have h4 : Real.exp (4 * (k' + 2) / (k' - k) + k / (k' - k)) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hy, hy0⟩ := hZ β h2 ν hν
  obtain ⟨Fa, ξm, hξm, hmax, hP0, hrat⟩ := hS β h1 ν hν _ hy hy0
  have Fc := hCF β h3 ν hν
  have hPm : ThermoBlowup.refP canonK canonK' ν β =
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
  have hexpP : Real.exp (refA ν β / 2) ≤ Dyn.refP ν β := Fc.hexpP
  have hloga : Real.log β ≤ refA ν β := Fc.hloga
  have hrat' : |asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm / Dyn.refP ν β - 1| ≤
      10 ^ 28 * asmEps canonK canonK' β ν := hrat
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm :=
    ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 10 ^ 28 * asmEps canonK canonK' β ν := ⟨_, rfl⟩
  rw [hPm, ← hP, ← hP']
  rw [← hP] at hP8 hexpP
  rw [← hP, ← hP', ← hε] at hrat'
  have hPpos : 0 < P := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hP'0 : 0 < P' := by rw [hP']; exact hP0
  have hβ0 : 0 < β := Fa.hβ
  have hlogβ : (10 : ℝ) ^ 6 ≤ Real.log β := Fa.hlog
  have hlogβ0 : 0 < Real.log β := by
    have : (0 : ℝ) < 10 ^ 6 := by norm_num
    linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact mul_nonneg (by positivity) Fa.hε0.le
  -- `ε ≤ 1/log β`
  have hεl : ε * Real.log β ≤ 1 := by
    have hZ0 : cutZ β = 6 * Real.log β := rfl
    have hZ1 : 1 ≤ cutZ β := by
      rw [hZ0]
      have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
      linarith
    have hZ0' : 0 ≤ cutZ β := by linarith
    have e1 := Fa.hεβ
    have e2 := Fa.hbig
    have h5 : ε * β ≤ 2 * 10 ^ 28 * cutZ β ^ 2 := by
      rw [le_div_iff₀ hβ0] at e1
      rw [hε]
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 10 ^ 28)
      linarith
    have h6 : cutZ β ^ 3 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h7 : ε * β * cutZ β ≤ β := by
      have h8 := mul_le_mul_of_nonneg_right h5 hZ0'
      have e3 : 2 * 10 ^ 28 * cutZ β ^ 2 * cutZ β = 2 * 10 ^ 28 * cutZ β ^ 3 := by ring
      have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 28)
      linarith
    have h8 : ε * cutZ β ≤ 1 := by
      have e3 : ε * β * cutZ β = ε * cutZ β * β := by ring
      rw [e3] at h7
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_right hc hβ0
      linarith
    have h9 : ε * Real.log β ≤ ε * cutZ β := by
      apply mul_le_mul_of_nonneg_left _ hε0
      rw [hZ0]; linarith
    linarith
  have hL : 4 * (k' + 2) / (k' - k) + k / (k' - k) ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos _) h4
    rwa [Real.log_exp] at this
  have hd1 : 0 ≤ 4 * (k' + 2) / (k' - k) := div_nonneg (by linarith) hd.le
  have hd2 : 0 ≤ k / (k' - k) := div_nonneg hk.le hd.le
  have hPβ : β ≤ P := by rw [hP]; exact Fc.hPβ
  have hlogP3 : Real.log P ≤ 3 * Real.log β := by
    have h5 : Real.log (Dyn.refP ν β) ≤ refA ν β := Fc.hlogP
    have h6 : refA ν β ≤ 3 * Real.log β := Fc.halog
    rw [hP]; linarith
  have hlogPβ : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hPβ
  have hεP : ε * Real.log P ≤ 3 := by
    have h5 := mul_le_mul_of_nonneg_left hlogP3 hε0
    linarith
  have hε2 : ε ≤ 1 / 2 := by
    have h5 : (10 : ℝ) ^ 6 * ε ≤ Real.log β * ε := mul_le_mul_of_nonneg_right hlogβ hε0
    linarith
  obtain ⟨r1, r2⟩ := abs_le.mp hrat'
  have hP'hi : P' ≤ (1 + ε) * P := by
    have : P' / P ≤ 1 + ε := by linarith
    rwa [div_le_iff₀ hPpos] at this
  have hP'lo : (1 - ε) * P ≤ P' := by
    have : 1 - ε ≤ P' / P := by linarith
    rwa [le_div_iff₀ hPpos] at this
  have hlogP' : Real.log P - 1 ≤ Real.log P' := by
    have h5 : P / 2 ≤ P' := by
      have := mul_le_mul_of_nonneg_right hε2 hPpos.le
      linarith
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_div hPpos.ne' (by norm_num)] at h6
    linarith [Real.log_two_lt_d9]
  obtain ⟨c1, c2⟩ := innerC0_bounds
  have hkL : 4 * (k' + 2) + k ≤ (k' - k) * Real.log P := by
    have e : 4 * (k' + 2) / (k' - k) + k / (k' - k) = (4 * (k' + 2) + k) / (k' - k) := by
      rw [add_div]
    rw [e, div_le_iff₀ hd] at hL
    have := mul_le_mul_of_nonneg_left hlogPβ hd.le
    linarith
  have hlogP0 : 0 ≤ Real.log P := by linarith
  unfold cutPoint
  have hmain : (k * Real.log P - innerC0) / P ≤ (k' * Real.log P' - innerC0) / P' := by
    rw [div_le_div_iff₀ hPpos hP'0]
    -- the right side
    have h5 : (k' * (Real.log P - 1) - innerC0) * P ≤ (k' * Real.log P' - innerC0) * P := by
      apply mul_le_mul_of_nonneg_right _ hPpos.le
      have := mul_le_mul_of_nonneg_left hlogP' (by linarith : (0 : ℝ) ≤ k')
      linarith
    -- the left side
    have h6 : (k * Real.log P - innerC0) * P' ≤
        (k * Real.log P - innerC0) * P + (k * Real.log P + 2) * (ε * P) := by
      have h7 : |P' - P| ≤ ε * P := by
        rw [abs_le]; constructor <;> linarith
      have h8 : |k * Real.log P - innerC0| ≤ k * Real.log P + 2 := by
        have h9 : 0 ≤ k * Real.log P := mul_nonneg hk.le hlogP0
        rw [abs_le]; constructor <;> linarith
      have h9 : (k * Real.log P - innerC0) * (P' - P) ≤ (k * Real.log P + 2) * (ε * P) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul h8 h7 (abs_nonneg _) (by linarith [mul_nonneg hk.le hlogP0])
      linarith
    refine h6.trans (le_trans ?_ h5)
    have h7 : (k * Real.log P + 2) * ε ≤ 3 * k + 1 := by
      have h8 := mul_le_mul_of_nonneg_left hεP hk.le
      linarith
    have h8 : k * Real.log P - innerC0 + (k * Real.log P + 2) * ε ≤
        k' * (Real.log P - 1) - innerC0 := by
      linarith
    have h9 := mul_le_mul_of_nonneg_right h8 hPpos.le
    linarith
  linarith


/-! ### The coarse initial bound for cut-off reference data -/

/-- **The coarse initial gradient bound for cut-off reference data** (end of the proof of
Corollary `hotfuelgradv5:prepared`): if the initial scaled fuel is `𝓕(s₀, x) = χ(λ₀x)f_{β₀}(x)`
with a physical cutoff `χ` and `λ₀ ≤ 1`, then on the whole initial hot half-line
`x ≥ x(K₀)`, `K₀ ≥ 26`, it is differentiable and `|∂_x𝓕(s₀, x)| ≤ Cβ₀(P₀ + a₀x)` with a fixed
constant `C`, for large `β₀`. -/
theorem coarse_initial_of_reference {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {R K₀ : ℝ}
    (hK₀ : 26 ≤ K₀) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ C βstar : ℝ, 0 < C ∧ 1 < βstar ∧ ∀ (F : ℝ → ℝ → ℝ) (y₀ : ChartState),
      βstar ≤ y₀.β → y₀.lam ρ ≤ 1 →
      (∀ x, 0 < x → y₀.fullFuel ν ρ F x = χ (y₀.lam ρ * x) * Dyn.profF ν y₀.β x) →
      ∀ x, cutPoint K₀ (y₀.P ν) ≤ x →
        DifferentiableAt ℝ (y₀.fullFuel ν ρ F) x ∧
        |deriv (y₀.fullFuel ν ρ F) x| ≤ C * y₀.β * (y₀.P ν + y₀.a ν * x) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨S, hS0, hSχ⟩ := physCutoff_deriv_bounded hχ
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βS, hSP⟩ := steady_profile_family canonColdFamily
  refine ⟨S + 5, max (max (max βHP βC) (max βZ βA)) (max βS 2), by linarith,
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro F y₀ hβ hlam1 hF x hx
  have h1 : βHP ≤ y₀.β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have h2 : βC ≤ y₀.β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have h3 : βZ ≤ y₀.β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have h4 : βA ≤ y₀.β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have h5 : βS ≤ y₀.β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ2 : (2 : ℝ) ≤ y₀.β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have Fc := hCF y₀.β h2 ν hνI
  have ha50 : (50000 : ℝ) ≤ y₀.a ν := Fc.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ y₀.P ν := Fc.hPb
  have hP1 : (1 : ℝ) ≤ y₀.P ν := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < y₀.P ν := by linarith
  have hPβ : y₀.β ≤ y₀.P ν := Fc.hPβ
  have hlogP0 : 0 ≤ Real.log (y₀.P ν) := Real.log_nonneg hP1
  -- the point lies beyond the hot cut of the profile bounds
  obtain ⟨hy, hy0⟩ := hZ y₀.β h3 ν hνI
  have Fa := hA y₀.β h4 ν hνI _ hy hy0
  have hηR : innerC0 + y₀.P ν * (aR y₀.β (mZero canonK canonK' y₀.β ν) - 1) = cutZ y₀.β := Fa.hηR
  have haR : aR y₀.β (mZero canonK canonK' y₀.β ν) = 1 + (cutZ y₀.β - innerC0) / y₀.P ν := by
    have : y₀.P ν * (aR y₀.β (mZero canonK canonK' y₀.β ν) - 1) = cutZ y₀.β - innerC0 := by
      linarith
    field_simp
    linarith
  have hx20 : x ≥ aR y₀.β (mZero canonK canonK' y₀.β ν) +
      20 * 1 * Real.log (Pstar (mZero canonK canonK' y₀.β ν).2.2.2.1) /
        Pstar (mZero canonK canonK' y₀.β ν).2.2.2.1 := by
    show aR y₀.β (mZero canonK canonK' y₀.β ν) + 20 * 1 * Real.log (y₀.P ν) / y₀.P ν ≤ x
    refine le_trans ?_ hx
    rw [haR]
    have hcutZ : cutZ y₀.β = 6 * Real.log y₀.β := rfl
    have hlogβP : Real.log y₀.β ≤ Real.log (y₀.P ν) := Real.log_le_log (by linarith) hPβ
    have e : 1 + (cutZ y₀.β - innerC0) / y₀.P ν + 20 * 1 * Real.log (y₀.P ν) / y₀.P ν =
        1 + (cutZ y₀.β - innerC0 + 20 * Real.log (y₀.P ν)) / y₀.P ν := by ring
    rw [e]
    unfold cutPoint
    have h6 : cutZ y₀.β - innerC0 + 20 * Real.log (y₀.P ν) ≤
        K₀ * Real.log (y₀.P ν) - innerC0 := by
      have h7 := mul_le_mul_of_nonneg_right hK₀ hlogP0
      rw [hcutZ]; linarith
    linarith [div_le_div_of_nonneg_right h6 hP0.le]
  have hx1 : 1 ≤ x := by
    have h6 : 1 ≤ aR y₀.β (mZero canonK canonK' y₀.β ν) := Fa.hR1
    have h7 : 0 ≤ 20 * 1 * Real.log (Pstar (mZero canonK canonK' y₀.β ν).2.2.2.1) /
        Pstar (mZero canonK canonK' y₀.β ν).2.2.2.1 := by
      show 0 ≤ 20 * 1 * Real.log (y₀.P ν) / y₀.P ν
      positivity
    linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hr0, hpt⟩ := hHP y₀.β h1 ν hνI
  obtain ⟨hfP, hfd, -, -⟩ := hpt x hx20
  have hf : Dyn.profF ν y₀.β x = asmF canonK canonK' y₀.β ν (mZero canonK canonK' y₀.β ν) x := by
    show asmF canonK canonK' y₀.β ν (mZero canonK canonK' y₀.β ν) |x| = _
    rw [abs_of_pos hx0]
  have hf' : refF' canonK canonK' ν y₀.β x =
      asmF' canonK canonK' y₀.β ν (mZero canonK canonK' y₀.β ν) x := by
    show oddExt (asmF' canonK canonK' y₀.β ν (mZero canonK canonK' y₀.β ν)) x = _
    exact oddExt_of_nonneg hx0.le
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hpos : 0 < Dyn.profF ν y₀.β x := by rw [hf]; exact Fa.fpos x hx0.le
  -- `P f ≤ (1 + x)`
  have hPf : y₀.P ν * Dyn.profF ν y₀.β x ≤ 1 + x := by
    have h6 : Dyn.profF ν y₀.β x ≤ (y₀.P ν) ^ (-(1 : ℝ)) * (1 + x) := by
      rw [hf]
      refine hfP.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hP0.le _)
      have h7 := Real.rpow_le_rpow_of_exponent_le h1x (hr0.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))
      rwa [Real.rpow_one] at h7
    have h7 := mul_le_mul_of_nonneg_left h6 hP0.le
    rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h7
    exact h7
  have hf1 : Dyn.profF ν y₀.β x ≤ 1 + x :=
    (le_mul_of_one_le_left hpos.le hP1).trans hPf
  have hfd1 : |refF' canonK canonK' ν y₀.β x| ≤ 5 * (1 + x) := by
    have h6 : |x * refF' canonK canonK' ν y₀.β x| ≤ 5 * y₀.P ν * Dyn.profF ν y₀.β x := by
      rw [hf', hf]; exact hfd
    rw [abs_mul, abs_of_pos hx0] at h6
    have h7 : |refF' canonK canonK' ν y₀.β x| ≤ x * |refF' canonK canonK' ν y₀.β x| :=
      le_mul_of_one_le_left (abs_nonneg _) hx1
    linarith
  -- the derivative
  have hχd : HasDerivAt (fun z => χ (y₀.lam ρ * z)) (deriv χ (y₀.lam ρ * x) * y₀.lam ρ) x := by
    have h6 : HasDerivAt (fun z : ℝ => y₀.lam ρ * z) (y₀.lam ρ) x := by
      simpa using (hasDerivAt_id x).const_mul (y₀.lam ρ)
    exact HasDerivAt.comp (h₂ := χ) x
      ((hχ.1.differentiable (by simp)) (y₀.lam ρ * x)).hasDerivAt h6
  have hfder : HasDerivAt (fun z => Dyn.profF ν y₀.β z) (refF' canonK canonK' ν y₀.β x) x :=
    (steady_even (hSP y₀.β h5 ν hνI) hν0 x).1
  have hprod := hχd.mul hfder
  have hFd : HasDerivAt (y₀.fullFuel ν ρ F)
      (deriv χ (y₀.lam ρ * x) * y₀.lam ρ * Dyn.profF ν y₀.β x +
        χ (y₀.lam ρ * x) * refF' canonK canonK' ν y₀.β x) x := by
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with z hz
    exact hF z hz
  refine ⟨hFd.differentiableAt, ?_⟩
  rw [hFd.deriv]
  have hlam0 : 0 < y₀.lam ρ := Real.exp_pos _
  obtain ⟨hc0, hc1⟩ := hχ.2.2.1 (y₀.lam ρ * x)
  have t1 : |deriv χ (y₀.lam ρ * x) * y₀.lam ρ * Dyn.profF ν y₀.β x| ≤ S * (1 + x) := by
    rw [abs_mul, abs_mul, abs_of_pos hlam0, abs_of_pos hpos]
    have h6 : |deriv χ (y₀.lam ρ * x)| * y₀.lam ρ ≤ S * 1 :=
      mul_le_mul (hSχ _) hlam1 hlam0.le hS0
    have h7 := mul_le_mul h6 hf1 hpos.le (by linarith)
    linarith
  have t2 : |χ (y₀.lam ρ * x) * refF' canonK canonK' ν y₀.β x| ≤ 5 * (1 + x) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hfd1
  have t3 := abs_add_le (deriv χ (y₀.lam ρ * x) * y₀.lam ρ * Dyn.profF ν y₀.β x)
    (χ (y₀.lam ρ * x) * refF' canonK canonK' ν y₀.β x)
  have t4 : 1 + x ≤ y₀.P ν + y₀.a ν * x := by
    have h6 : 1 * x ≤ y₀.a ν * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
    linarith
  have t5 : (S + 5) * (1 + x) ≤ (S + 5) * y₀.β * (y₀.P ν + y₀.a ν * x) := by
    have h6 : (S + 5) * 1 ≤ (S + 5) * y₀.β :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h7 : 0 ≤ (S + 5) * y₀.β := mul_nonneg (by linarith) (by linarith)
    exact mul_le_mul (by linarith) t4 (by linarith) h7
  linarith


/-! ### Corollary `hotfuelgradv5:prepared` along the chart -/

set_option maxHeartbeats 12800000 in
/-- **Corollary `hotfuelgradv5:prepared` along the chart of the physical solution.** Let
`1/2 ≤ ν < 1`, `ρ ≥ 2` an integer, `0 < K₋ ≤ K₊`, `M₀, N_g, N_δ, N_in, N_co` polynomials, a tail
order `H ≥ 0`, a prepared exponent `J_sp ≥ 4`, a barrier order `J ≥ 0` with `H ≤ J + 2`, hot cuts
`20(J + 2p + 4) + 7 ≤ K₀ < K₁ < K₂`, radii `0 < 2R ≤ R_g < R_e`, `R_f > 0`, and constants
`C_* > 0`, `C_p, C_F ≥ 0`, `0 ≤ σ < 1`. There are a polynomial `N` and a threshold such that for
every even nonnegative classical solution `(F, T)` and every chart trajectory of it on `[s₀, s₁]`
with `β(s₀)` large which satisfies the gauge `(H1)` and the hypotheses of Theorem
`hotfuelgradv5:theorem` — the value barrier `(hotfuelgradv5:value)` and the potential bound
`(hotfuelgradv5:potential)` on `b₀ ≤ x ≤ R_e/λ`, the initial bound
`(hotfuelgradv5:initialgradient)` — the following holds at every `s ∈ [s₀, s₁]`, with
`b₁ = x(K₁)`:

* the cut `x(K₂)` computed with the maximum-defined scale `P_max = (2 max E/ν)^{1/2}` lies beyond
  `b₁`;
* for every hot cut `c ≥ b₁`, the normalized fuel gradient `g_u = Du/(PΔ)`, `u = rawZu`, satisfies
  `HotPreparedOn` with bound `N(a)` on the physical cutoff region `[c, R_g/λ]`;
* **setting 1**: `D(χ(λ·)u)/(PΔ)` satisfies it on the entire half-line `[c, ∞)`, for a physical
  cutoff `χ` with `χ = 1` on `|X| ≤ R`, `χ = 0` on `|X| ≥ 2R`;
* **setting 2**: `Du/(PΔ)` itself satisfies it on the entire half-line `[c, ∞)` if moreover
  `0 ≤ 𝓕 ≤ C_Fβ` on the hot half-line, `v ≤ 2δ` on `b₀ ≤ x ≤ R_f/λ`, `T ≤ σΘ` for `X ≥ R_f`, and
  `|∂_x𝓕(s₀, x)| ≤ N_co(a₀)β₀(P₀ + a₀x)` on the initial hot half-line.

`HotPreparedOn` is the prepared fuel tail `P^H(1 + x)^{−J_sp}|g_u| ≤ N(a)`, the compact hot
supremum `|g_u| ≤ N(a)` for `x ≤ 3`, the common Gaussian norm `≤ N(a)/√P`, and the natural mass and
norm `≤ N(a)μ`, `≤ N(a)√μ`. -/
theorem hotfuelgradv5_prepared_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nin Nco : PosPoly) {H Jsp J K₀ K₁ K₂ R Rg Re Rf Cst Cp CF σ : ℝ}
    (hH : 0 ≤ H) (hJsp : 4 ≤ Jsp) (hJ : 0 ≤ J) (hHJ : H ≤ J + 2)
    (hK₀ : 20 * (J + 2 * pExp ρ + 4) + 7 ≤ K₀) (hK₁ : K₀ < K₁) (hK₂ : K₁ < K₂)
    (hR : 0 < R) (hRg : 2 * R ≤ Rg) (hRe : Rg < Re) (hRf : 0 < Rf)
    (hCst : 0 < Cst) (hCp : 0 ≤ Cp) (hCF : 0 ≤ CF) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤
            Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint K₀ ((y.state s).P ν) / x)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤ Cp * (y.state s).P ν ^ 2) →
        (∀ x ∈ Ioo (cutPoint K₀ ((y.state s₀).P ν)) (Re / (y.state s₀).lam ρ),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
            (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-J) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint K₀ ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          cutPoint K₁ ((y.state s).P ν) ≤ cutPoint K₂ (ThermoBlowup.refP canonK canonK' ν (y.β s)) ∧
          ∀ c : ℝ, cutPoint K₁ ((y.state s).P ν) ≤ c →
            HotPreparedOn ((y.state s).a ν) ((y.state s).P ν) ((y.state s).mu ν) ν H Jsp (N.eval ((y.state s).a ν))
              (Icc c (Rg / (y.state s).lam ρ)) (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ∧
            HotPreparedOn ((y.state s).a ν) ((y.state s).P ν) ((y.state s).mu ν) ν H Jsp (N.eval ((y.state s).a ν))
              (Ici c) (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ∧
            ((∀ s ∈ Icc s₀ s₁, ∀ x, cutPoint K₀ ((y.state s).P ν) ≤ x →
              0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ CF * y.β s) →
             (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Rf / (y.state s).lam ρ),
              (y.state s).rawZv ν ρ T x ≤ 2 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) →
             (∀ s ∈ Icc s₀ s₁, ∀ X, Rf ≤ X → T (y.τ s) X ≤ σ * (y.state s).Theta ρ) →
             (∀ x, cutPoint K₀ ((y.state s₀).P ν) ≤ x →
              DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
              |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nco.eval ((y.state s₀).a ν) * y.β s₀ * ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
              HotPreparedOn ((y.state s).a ν) ((y.state s).P ν) ((y.state s).mu ν) ν H Jsp (N.eval ((y.state s).a ν))
                (Ici c) (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : 1 ≤ ρ := le_trans (by norm_num) hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hK₀47 : 127 ≤ K₀ := by linarith
  have hRg0 : 0 < Rg := by linarith
  have hCl0 : (0 : ℝ) ≤ 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by
    have h1 : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
    linarith
  have hm0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨Nf, βf, hβf1, hfuelg⟩ := hotfuelgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nin
    (K₀ := K₀) (K₁ := K₁) (Rg := Rg) (Re := Re) (Cst := Cst) (Cp := Cp) (J := J)
    hK₀ hK₁ hRg0 hRe hCst hCp hJ
  obtain ⟨βk, hβk1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nin
    (K₀ := K₀) (K₁ := K₁) (Rg := Rg) (Re := Re) (Cst := Cst) (Cp := Cp) (J := J)
    hK₀ hK₁ hRg0 hRe hCst hJ 0
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR (Kc := 21)
    le_rfl (192 * K₁)
  obtain ⟨βc, hβc1, hscal⟩ := chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ)
  obtain ⟨Cp', βp, hCp'0, hβp1, hpotf⟩ := hot_potential_chart hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := Rf) (Kh := K₀) hRf (by linarith)
  obtain ⟨βslow, hβslow1, hslow⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng Nδ (R := 1) one_pos
  obtain ⟨βraw, hβraw1, hraw⟩ := raw_equations_full hρ
  obtain ⟨βcont, hβcont1, hcont⟩ := raw_continuousOn_all hρ
  obtain ⟨βenv, henv⟩ := ref_far_envelopes
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βflat, hflat⟩ := flattened_potential hρ hσ0 hσ1
  obtain ⟨βmax, hmaxs⟩ := cutPoint_max_scale (k := K₁) (k' := K₂) (by linarith) hK₂
  obtain ⟨S, hS0, hSχ⟩ := physCutoff_deriv_bounded hχ
  obtain ⟨Cr, hCr0, hremote⟩ := remote_fuel_gradient hCl0 (Cp := Cp' + 1) (by linarith)
  -- the polynomial of the remote region
  obtain ⟨Sco, hSco⟩ : ∃ Sco : ℝ, Sco = ∑ k ∈ Finset.range (Nco.deg + 1), Nco.coeff k := ⟨_, rfl⟩
  have hSco0 : 0 ≤ Sco := by rw [hSco]; exact posPoly_sum_nonneg Nco
  obtain ⟨Nr, hNr⟩ := exists_posPoly_ge ((Cr * (CF + Sco * 3 ^ Nco.deg) + 5) / M₀.coeff 0) Nco.deg
  obtain ⟨βabs, habs⟩ := remote_absorb Nr hH hRg0
  -- the final polynomial
  obtain ⟨N, hN⟩ : ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a →
      hotK * a * (2 * Nf.eval a * Nδ.eval a ^ 2 + 100 * R * S * Cst * a * Nδ.eval a ^ 2 + 1) ≤
        N.eval a := by
    obtain ⟨hKK, -, -⟩ := hotK_facts
    have hK00 : 0 ≤ hotK := by linarith
    obtain ⟨Nδ2, hδ2⟩ := posPoly_mul_le Nδ Nδ
    obtain ⟨Nf2, hf2⟩ := posPoly_mul_le Nf Nδ2
    obtain ⟨N1, h1⟩ := posPoly_scale_le (2 * hotK) (by positivity) 1 Nf2
    obtain ⟨N2, h2⟩ := posPoly_scale_le (100 * R * S * Cst * hotK) (by positivity) 2 Nδ2
    obtain ⟨N3, h3⟩ := exists_posPoly_ge hotK 1
    obtain ⟨S1, g1⟩ := posPoly_sum_le N1 N2
    obtain ⟨S2, g2⟩ := posPoly_sum_le S1 N3
    refine ⟨S2, fun a ha => ?_⟩
    have ha0 : 0 ≤ a := by linarith
    have e1 := h1 a ha
    have e2 := h2 a ha
    have e3 := h3 a ha0
    have eδ : Nδ.eval a ^ 2 ≤ Nδ2.eval a := by rw [pow_two]; exact hδ2 a ha
    have ef := hf2 a ha
    rw [pow_one] at e1 e3
    have t1 : hotK * a * (2 * Nf.eval a * Nδ.eval a ^ 2) ≤ N1.eval a := by
      have h4 : Nf.eval a * Nδ.eval a ^ 2 ≤ Nf2.eval a :=
        (mul_le_mul_of_nonneg_left eδ (Nf.eval_nonneg ha0)).trans ef
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * hotK * a)
      have e : hotK * a * (2 * Nf.eval a * Nδ.eval a ^ 2) =
          2 * hotK * a * (Nf.eval a * Nδ.eval a ^ 2) := by ring
      linarith
    have t2 : hotK * a * (100 * R * S * Cst * a * Nδ.eval a ^ 2) ≤ N2.eval a := by
      have h5 := mul_le_mul_of_nonneg_left eδ
        (by positivity : (0 : ℝ) ≤ 100 * R * S * Cst * hotK * a ^ 2)
      have e : hotK * a * (100 * R * S * Cst * a * Nδ.eval a ^ 2) =
          100 * R * S * Cst * hotK * a ^ 2 * Nδ.eval a ^ 2 := by ring
      linarith
    have q1 := g1 a ha
    have q2 := g2 a ha
    have e : hotK * a * (2 * Nf.eval a * Nδ.eval a ^ 2 +
        100 * R * S * Cst * a * Nδ.eval a ^ 2 + 1) =
        hotK * a * (2 * Nf.eval a * Nδ.eval a ^ 2) +
          hotK * a * (100 * R * S * Cst * a * Nδ.eval a ^ 2) + hotK * a := by ring
    linarith
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βf| + |βk| + |βb| + |βc| + |βp| + |βslow| + |βraw| + |βcont| + |βenv| + |βS| + |βflat| + |βmax| + |βabs| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + 18 := ⟨_, rfl⟩
  have hs_f : βf ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βf), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_k : βk ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βk), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_b : βb ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βb), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_c : βc ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βc), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_p : βp ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_slow : βslow ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βslow), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_raw : βraw ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βraw), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_cont : βcont ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βcont), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_env : βenv ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βenv), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_S : βS ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βS), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_flat : βflat ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βflat), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_max : βmax ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βmax), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_abs : βabs ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βabs), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_8K : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]
  have hs_18 : (18 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc), abs_nonneg (βp), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βenv), abs_nonneg (βS), abs_nonneg (βflat), abs_nonneg (βmax), abs_nonneg (βabs), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus)]

  refine ⟨N, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hfv hpot hfin
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  have hsca := hscal F₀ T₀ F T τmax y s₀ s₁ (hs_c.trans hβs₀) hctx hH1
  have hHe : ∀ t ∈ Icc s₀ s₁, 0 ≤ (y.state t).speedE ν ρ := fun t ht => (hH1 t ht).2.2.1
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hβmono0 := beta_mono hctx hβ₀pos hHe
  have hβge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht => hβs₀.trans (hβmono0 t ht)
  have hβmono : ∀ t ∈ Icc s₀ s₁, ∀ s ∈ Icc s₀ s₁, t ≤ s → y.β t ≤ y.β s := by
    intro t ht s hs hts
    have hβt : 0 < y.β t := by linarith [hβge t ht]
    exact beta_mono (hctx.mono ht.1 le_rfl) hβt
      (fun u hu => hHe u ⟨ht.1.trans hu.1, hu.2⟩) s ⟨hts, hs.2⟩
  have hKt : ∀ t ∈ Icc s₀ s₁, 0 < y.K t ∧ y.K t ≤ Kplus := fun t ht =>
    ⟨by linarith [(hH1 t ht).1], (hH1 t ht).2.1⟩
  -- scalar facts at every time
  have hsc : ∀ t ∈ Icc s₀ s₁,
      (50000 : ℝ) ≤ (y.state t).a ν ∧ (1 : ℝ) ≤ (y.state t).P ν ∧
      (y.state t).a ν ≤ (y.state t).P ν ∧ y.β t ≤ (y.state t).P ν ∧
      (y.state t).P ν ≤ 4 * (y.state t).a ν * Real.exp ((y.state t).a ν / 2) ∧
      Real.exp (-((y.state t).a ν / (2 * ν))) ≤ (y.state t).mu ν ∧
      1 ≤ cutPoint K₀ ((y.state t).P ν) ∧
      cutPoint K₀ ((y.state t).P ν) ≤ cutPoint K₁ ((y.state t).P ν) ∧
      cutPoint K₁ ((y.state t).P ν) ≤ 2 ∧ Real.log (y.β t) ≤ (y.state t).a ν := by
    intro t ht
    obtain ⟨Fc, -, -, -, -, -, hD, -, -⟩ := hbas t ht
    have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := Fc.cf.hPb
    have hP1 : (1 : ℝ) ≤ (y.state t).P ν := by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith
    have hlogP : Real.log ((y.state t).P ν) ≤ (y.state t).a ν := Fc.cf.hlogP
    have hP4 : (y.state t).a ν ^ 4 / 384 ≤ (y.state t).P ν :=
      Pstar_ge_pow4 (a := (y.state t).a ν) (by linarith)
    have hbigK : 768 * ((21 : ℝ) + 1) ≤ (y.state t).a ν := Fc.hbigK
    have hKga : 192 * K₁ ≤ (y.state t).a ν := hD
    obtain ⟨-, -, g3, g4⟩ := cut_scalar_facts (Kc := 21) (Kh := K₀) (Kg := K₁) ha50 hP4 hlogP
      (Real.log_nonneg hP1) (by norm_num) hbigK (by linarith) hK₁.le hKga
    have hc0 : 1 ≤ cutPoint K₀ ((y.state t).P ν) := by
      unfold cutPoint
      have hP0 : 0 < (y.state t).P ν := by linarith
      have hl : 1 ≤ Real.log ((y.state t).P ν) := by
        rw [Real.le_log_iff_exp_le hP0]
        have h1 := Real.exp_one_lt_d9
        have h2 : (3 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith
      have h1 : 0 ≤ K₀ * Real.log ((y.state t).P ν) - innerC0 := by
        have h2 := innerC0_bounds.2
        have h3 : K₀ * 1 ≤ K₀ * Real.log ((y.state t).P ν) :=
          mul_le_mul_of_nonneg_left hl (by linarith)
        linarith
      have h2 : 0 ≤ (K₀ * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν :=
        div_nonneg h1 hP0.le
      linarith
    exact ⟨ha50, hP1, g4, Fc.cf.hPβ, Fc.hPb_hi, Fc.hmu_lo, hc0, cutPoint_mono hP1 hK₁.le, g3,
      Fc.cf.hloga⟩
  -- the hot fuel gradient on `[b₁, R_g/λ]`
  have hfuelc := hfuelg F₀ T₀ F T τmax y s₀ s₁ (hs_f.trans hβs₀) hctx hH1 hfv hpot hfin
  obtain ⟨hW, -, -, -, -, hεs, -, -, -, hrefs, -, hbar, -⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ (hs_k.trans hβs₀) hctx hH1 hfv hpot hfin
  -- a fixed time
  intro s hs
  obtain ⟨ha50, hP1, haP, hβP, hPhi, hμlo, hc01, hc0c1, hc12, hloga⟩ := hsc s hs
  obtain ⟨-, hΔpos, hΔ1, hδ1, hlam0, hlam, -, hprof, hdpos⟩ := hbas s hs
  obtain ⟨-, -, hlog1, hh1, -, -, -, hB7, hW4, halog, hPβa⟩ := hsca s hs
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hΔ1' : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := hΔ1
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have ha0 : (0 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hμ0 : 0 < (y.state s).mu ν := lt_of_lt_of_le (Real.exp_pos _) hμlo
  have hβ1 : 1 ≤ y.β s := by linarith [hβge s hs]
  have hs₀I : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
  have hPΔ : 0 < (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_pos hP0 hΔpos'
  have hNf0 : 0 ≤ Nf.eval ((y.state s).a ν) := Nf.eval_nonneg ha0
  have hΞ4 : 4 ≤ R / (y.state s).lam ρ := by
    rw [le_div_iff₀ hlam0]; linarith
  have hRgΞ : 2 * (R / (y.state s).lam ρ) ≤ Rg / (y.state s).lam ρ := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hRg hlam0.le
  refine ⟨hmaxs (y.β s) (hs_max.trans (hβge s hs)) ν hνI, fun c hc => ?_⟩
  have hc1' : 1 ≤ c := by linarith
  -- the normalized polynomial envelope
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 +
      100 * R * S * Cst * (y.state s).a ν * Nδ.eval ((y.state s).a ν) ^ 2 + 1 := ⟨_, rfl⟩
  have hn1 : 0 ≤ 2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 := by positivity
  have hn2 : 0 ≤ 100 * R * S * Cst * (y.state s).a ν * Nδ.eval ((y.state s).a ν) ^ 2 := by positivity
  have hn0 : 0 ≤ n := by linarith
  have hnN : hotK * (y.state s).a ν * n ≤ N.eval ((y.state s).a ν) := by rw [hn]; exact hN _ ha1
  have hw0 : ∀ x : ℝ, 0 ≤ (y.state s).P ν ^ (-H) * (1 + x) ^ 4 := fun x =>
    mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
  -- (0) the region `[b₁, R_g/λ]`
  have hpt0 : ∀ x, cutPoint K₁ ((y.state s).P ν) ≤ x → x ≤ Rg / (y.state s).lam ρ →
      |Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤
        2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 := by
    intro x hx1 hx2
    exact hot_region_pointwise hNf0 hΔpos' hΔ1' hP1 hHJ ha0 haP (by linarith)
      (hfuelc s hs x ⟨hx1, hx2⟩).2.1
  have hle_n : ∀ x k : ℝ, k ≤ n → k * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 ≤ n * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 := by
    intro x k hk
    have h1 := mul_le_mul_of_nonneg_right hk (hw0 x)
    have e1 : k * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 = k * ((y.state s).P ν ^ (-H) * (1 + x) ^ 4) := by ring
    have e2 : n * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 = n * ((y.state s).P ν ^ (-H) * (1 + x) ^ 4) := by ring
    linarith
  have hmeasU : Measurable (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) :=
    ((measurable_id.mul (measurable_deriv ((y.state s).rawZu ν ρ F))).neg).div_const _
  have hmeasV : Measurable (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) :=
    ((measurable_id.mul (measurable_deriv ((y.state s).cutVu ν ρ χ F))).neg).div_const _
  have hfin' : ∀ {S' : Set ℝ} {g : ℝ → ℝ}, MeasurableSet S' → S' ⊆ Ici 1 → Measurable g →
      (∀ x ∈ S', |g x| ≤ n * (y.state s).P ν ^ (-H) * (1 + x) ^ 4) →
      HotPreparedOn ((y.state s).a ν) ((y.state s).P ν) ((y.state s).mu ν) ν H Jsp (N.eval ((y.state s).a ν)) S' g := by
    intro S' g hS' hS1' hg hgb
    exact (hotPreparedOn_of_pointwise ha1 hP1 hPhi hμlo hν1 hν2.le hH hJsp hn0 hS' hS1' hg hgb).mono
      (Subset.refl S') hS' hnN hμ0.le
  refine ⟨?_, ?_, ?_⟩
  · -- (0)
    refine hfin' measurableSet_Icc (fun x hx => hc1'.trans hx.1) hmeasU (fun x hx => ?_)
    exact (hpt0 x (hc.trans hx.1) hx.2).trans (hle_n x _ (by linarith))
  · -- (1) the physical cutoff
    refine hfin' measurableSet_Ici (fun x hx => hc1'.trans hx) hmeasV (fun x hx => ?_)
    have hx1 : cutPoint K₁ ((y.state s).P ν) ≤ x := hc.trans hx
    have hx0 : 0 < x := by linarith
    have hX0 : 0 ≤ (y.state s).lam ρ * x := mul_nonneg hlam0.le hx0.le
    show |Dyn.dilOp (fun z => χ ((y.state s).lam ρ * z) * (y.state s).rawZu ν ρ F z) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤ _
    rcases lt_or_ge ((y.state s).lam ρ * x) R with hin | hin
    · rw [dilOp_cut_inner hχ (by rw [abs_of_nonneg hX0]; exact hin)]
      have hx2 : x ≤ Rg / (y.state s).lam ρ := by
        rw [le_div_iff₀ hlam0]; linarith
      exact (hpt0 x hx1 hx2).trans (hle_n x _ (by linarith))
    · rcases le_or_gt ((y.state s).lam ρ * x) (2 * R) with hmid | hout
      · have hx2 : x ≤ Rg / (y.state s).lam ρ := by
          rw [le_div_iff₀ hlam0]; linarith
        have hx2e : x ≤ Re / (y.state s).lam ρ :=
          hx2.trans (div_le_div_of_nonneg_right hRe.le hlam0.le)
        have hx4 : 4 ≤ x := by
          refine hΞ4.trans ?_
          rw [div_le_iff₀ hlam0]; linarith
        -- differentiability on the annulus
        have hd : DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x := by
          rcases eq_or_lt_of_le hs.1 with h | h
          · have hxI : x ∈ Ioo (cutPoint K₀ ((y.state s₀).P ν)) (Re / (y.state s₀).lam ρ) := by
              rw [h]
              refine ⟨by linarith, ?_⟩
              rw [lt_div_iff₀ hlam0]; linarith
            have hF := (hfin x hxI).1
            have hf := ((hbas s₀ hs₀I).2.2.2.2.2.2.2.1 x).1
            have h2 : DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x := hF.sub hf
            rw [← h]; exact h2
          · exact (hdpos h x).1
        have hcut := dilOp_cut_le hχ hSχ hd hX0 hmid
        -- the value on the annulus
        have hval := hfv s hs x ⟨by linarith, hx2e⟩
        have hx2' : x ≤ Rg * (1 / (y.state s).lam ρ) := by rw [mul_one_div]; exact hx2
        obtain ⟨-, hf0, hfb, -, hElow⟩ := hrefs s hs x hx1 hx2'
        rw [hbar s hs x hx0] at hfb
        have hElow' : 1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x := hElow
        have hxΞ : x < Re * (1 / (y.state s).lam ρ) := by
          rw [mul_one_div, lt_div_iff₀ hlam0]; linarith
        have hQ0 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) := by
          obtain ⟨-, hylo, -, -⟩ := hW.px s hs x (by
            show cutPoint K₀ ((y.state s).P ν) < x
            linarith) hxΞ
          have hylo' : -(y.state s).B ρ ≤ (y.state s).yh ν x := hylo
          have hBpos : 0 < (y.state s).B ρ := by
            have : 0 < 7 * y.β s * Real.log (y.β s) := by positivity
            linarith
          apply lawQB_nonneg hBpos hρ1
          have hρB : 0 < (ρ : ℝ) * (y.state s).B ρ := mul_pos hρ0 hBpos
          have h1 : -1 ≤ (y.state s).yh ν x / ((ρ : ℝ) * (y.state s).B ρ) := by
            rw [le_div_iff₀ hρB]
            have h2 : 1 * (y.state s).B ρ ≤ (ρ : ℝ) * (y.state s).B ρ :=
              mul_le_mul_of_nonneg_right (by linarith) hBpos.le
            linarith
          linarith
        have hsharp := barrier_le_sharp (Cst := Cst) (a := (y.state s).a ν) (δ := (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) (P := (y.state s).P ν) (J := J)
          (E := profEvalE ν (y.β s) x) (Q := lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) (bh := cutPoint K₀ ((y.state s).P ν)) (x := x) hCst.le ha0 hP1 hQ0 hx0 hElow'
          (by linarith)
        have hub : |(y.state s).rawZu ν ρ F x| ≤ 50 * Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J) * x ^ 2 / (y.state s).P ν ^ 2 := by
          refine le_trans ?_ hsharp
          have e : (y.state s).rawZu ν ρ F x = (y.state s).fullFuel ν ρ F x - refF canonK canonK' ν (y.β s) x := rfl
          rw [e, abs_le]
          have hfb' : refF canonK canonK' ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint K₀ ((y.state s).P ν) / x) := hfb
          constructor
          · linarith [hval.1]
          · linarith [hval.2]
        have hv := value_term_pointwise hCst.le hΔpos' hΔ1' hP1 hHJ ha0 hx0.le hub
        have h0 := hpt0 x hx1 hx2
        rw [abs_div, abs_of_pos hPΔ] at h0 ⊢
        have h1 : |Dyn.dilOp (fun z => χ ((y.state s).lam ρ * z) * (y.state s).rawZu ν ρ F z) x| / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤
            |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) + 2 * R * S * (|(y.state s).rawZu ν ρ F x| / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) := by
          have h2 := div_le_div_of_nonneg_right hcut hPΔ.le
          have e : (|Dyn.dilOp ((y.state s).rawZu ν ρ F) x| + 2 * R * S * |(y.state s).rawZu ν ρ F x|) / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) =
              |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) + 2 * R * S * (|(y.state s).rawZu ν ρ F x| / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) := by
            ring
          rw [e] at h2
          exact h2
        have h2 := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 2 * R * S)
        have h3 := hle_n x (2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 +
          100 * R * S * Cst * (y.state s).a ν * Nδ.eval ((y.state s).a ν) ^ 2) (by linarith)
        have e2 : (2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 +
            100 * R * S * Cst * (y.state s).a ν * Nδ.eval ((y.state s).a ν) ^ 2) * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 =
            2 * Nf.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ^ 2 * (y.state s).P ν ^ (-H) * (1 + x) ^ 4 +
              2 * R * S * (50 * Cst * (y.state s).a ν * Nδ.eval ((y.state s).a ν) ^ 2 * (y.state s).P ν ^ (-H) * (1 + x) ^ 4) := by
          ring
        linarith
      · rw [dilOp_cut_outer hχ (by rw [abs_of_nonneg hX0]; exact hout), zero_div, abs_zero]
        exact mul_nonneg (mul_nonneg hn0 (Real.rpow_nonneg hP0.le _)) (by positivity)
  · -- (2) the uncut chart
    intro hcap hvf hTf hcoarse
    refine hfin' measurableSet_Ici (fun x hx => hc1'.trans hx) hmeasU (fun x hx => ?_)
    have hx1 : cutPoint K₁ ((y.state s).P ν) ≤ x := hc.trans hx
    rcases le_or_gt x (Rg / (y.state s).lam ρ) with hxg | hxg
    · exact (hpt0 x hx1 hxg).trans (hle_n x _ (by linarith))
    · have hx8 : 8 ≤ x := by linarith
      have hx0 : 0 < x := by linarith
      -- the absorption on the hot half-line
      have hAb : ∀ t ∈ Ioo s₀ s₁, ∀ z, (2 : ℝ) < z →
          0 ≤ (fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x))) t z ∧ (fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x))) t z ≤ (Cp' + 1) * (fun t => Dyn.refP ν (y.β t)) t ^ 2 := by
        intro t ht z hz
        have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
        obtain ⟨-, hP1t, -, -, -, -, -, hc0c1t, hc12t, -⟩ := hsc t htI
        obtain ⟨-, hΔpost, -, hδ1t, hlam0t, -, -, -, -⟩ := hbas t htI
        obtain ⟨-, -, hlog1t, hh1t, -, -, -, hB7t, hW4t, -, -⟩ := hsca t htI
        have hP2t : 1 ≤ (y.state t).P ν ^ 2 := one_le_pow₀ hP1t
        have hP2t' : 0 ≤ Cp' * (y.state t).P ν ^ 2 := by positivity
        refine ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
        show Real.exp (refW canonK canonK' ν (y.β t) z) * rawExp ρ (chartB ρ (y.β t) (y.K t))
          (refW canonK canonK' ν (y.β t) z - calW (y.β t) - 2 * y.h t)
          ((y.state t).rawZv ν ρ T z) ≤ (Cp' + 1) * (y.state t).P ν ^ 2
        rcases le_or_gt z (Rf / (y.state t).lam ρ) with hzf | hzf
        · have hzI : z ∈ Icc (cutPoint K₀ ((y.state t).P ν)) (Rf / (y.state t).lam ρ) :=
            ⟨by linarith, hzf⟩
          have hv2 : (y.state t).rawZv ν ρ T z ≤ 2 := by
            have h1 := hvf t htI z hzI
            have h2 : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 :=
              hδ1t
            linarith
          have h1 := (hpotf F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1 t htI z hzI hv2).2.2
          have hyheq : (y.state t).yh ν z =
              refW canonK canonK' ν (y.β t) z - calW (y.β t) - 2 * y.h t := by
            show profW ν (y.β t) z - (calW (y.β t) + 2 * y.h t) = _
            rw [profW_eq]; ring
          rw [exp_lawQB, hyheq] at h1
          have h2 : Real.exp (refW canonK canonK' ν (y.β t) z) *
              rawExp ρ (chartB ρ (y.β t) (y.K t))
                (refW canonK canonK' ν (y.β t) z - calW (y.β t) - 2 * y.h t)
                ((y.state t).rawZv ν ρ T z) ≤ Cp' * (y.state t).P ν ^ 2 := h1
          linarith
        · have hX : Rf ≤ (y.state t).lam ρ * z := by
            rw [div_lt_iff₀ hlam0t] at hzf
            linarith
          have h1 := hflat (ν := ν) (x := z) (y := y.state t) (T := T)
            (hs_flat.trans (hβge t htI)) (by
              show 1 ≤ y.β t
              linarith [hβge t htI]) (hKt t htI).1 hlog1t hh1t hB7t hW4t
            (hctx.nonneg_T _ (hctx.τ_mem t htI) _) (hTf t htI _ hX)
          have h2 : Real.exp (refW canonK canonK' ν (y.β t) z) *
              rawExp ρ (chartB ρ (y.β t) (y.K t))
                (refW canonK canonK' ν (y.β t) z - calW (y.β t) - 2 * y.h t)
                ((y.state t).rawZv ν ρ T z) ≤ 1 := h1
          linarith
      -- the gradient of the full fuel under the cap
      obtain ⟨-, hcF, -⟩ := hcont ν hνI hctx (fun t ht => hs_cont.trans (hβge t ht))
        (fun t ht => (hKt t ht).1)
      have hL₀0 : 0 ≤ Nco.eval ((y.state s₀).a ν) * y.β s₀ :=
        mul_nonneg (Nco.eval_nonneg (by linarith [(hsc s₀ hs₀I).1])) hβ₀pos.le
      have hgradF := hremote (ν := ν) (s₀ := s₀) (s₁ := s₁) (L₀ := Nco.eval ((y.state s₀).a ν) * y.β s₀)
        (lo := 2) (a := fun t => refA ν (y.β t)) (P := fun t => Dyn.refP ν (y.β t))
        (δ := fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
        (Ξ := fun t => 1 / (y.state t).lam ρ) (aeff := fun t => y.aEff ν t)
        (e := fun t => (y.state t).speedE ν ρ) (ε := fun t => (y.state t).eps ν ρ)
        (M := fun t => CF * y.β t) (Φ := fun t x => (y.state t).fullFuel ν ρ F x)
        (Ab := fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x))) hν1 hν2.le
        (hslow (hs_slow.trans hβs₀) hctx hH1)
        (fun t ht => by
          obtain ⟨hD', -⟩ := hsca t ht
          exact hD'.trans (hsc t ht).2.2.2.1)
        hcF
        (fun t ht z _ => by
          have htI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
          have hτ0 : 0 < y.τ t := tau_pos hctx t ht
          have hτ : y.τ t ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem t htI).2⟩
          have hF2 : Differentiable ℝ (F (y.τ t)) :=
            (hctx.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
          have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state t).lam ρ * z) z :=
            differentiableAt_id.const_mul _
          exact ((hF2 _).comp z hlin).const_mul _)
        (fun t ht z _ => by
          have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
          have hτ0 : 0 < y.τ t := tau_pos hctx t ⟨ht.1, ht.2.le⟩
          have hBW := two_calWdot_le hρ (hs_E.trans (hβge t htI)) (hKt t htI).1 (hKt t htI).2
            (hs_8K.trans (hβge t htI))
          obtain ⟨⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩, -⟩ := hraw ν hνI hctx t ht
            (hs_raw.trans (hβge t htI)) (hKt t htI).1 hτ0 hBW z
          have hd1 : deriv (fun x => (y.state t).fullFuel ν ρ F x) =ᶠ[𝓝 z] Φx :=
            hΦx.mono fun z hz => hz.deriv
          have hd2 : HasDerivAt (deriv (fun x => (y.state t).fullFuel ν ρ F x)) Φxx z :=
            hΦxx.congr_of_eventuallyEq hd1
          have hd3 : deriv (fun x => (y.state t).fullFuel ν ρ F x) z = Φx z :=
            hΦx.self_of_nhds.deriv
          refine ⟨Φxx, _, hd2, hΦs, ?_⟩
          rw [hd3]
          rfl)
        hεs hAb
        (fun t ht z hz => by
          have h1 := hcap t ht z (by linarith [(hsc t ht).2.2.2.2.2.2.2.1, (hsc t ht).2.2.2.2.2.2.2.2.1])
          rw [abs_of_nonneg h1.1]
          exact h1.2)
        (fun t ht s' hs' hts => mul_le_mul_of_nonneg_left (hβmono t ht s' hs' hts) hCF)
        hL₀0 (by norm_num)
        (fun z hz => by
          have h1 := hcoarse z (by linarith [(hsc s₀ hs₀I).2.2.2.2.2.2.2.1, (hsc s₀ hs₀I).2.2.2.2.2.2.2.2.1])
          exact ⟨h1.1.hasDerivAt, h1.2⟩)
        s hs x (by linarith)
      -- the initial polynomial in the current parameter
      have hNco3 : Nco.eval ((y.state s₀).a ν) ≤ Nco.eval (3 * (y.state s).a ν) := by
        apply Nco.eval_mono (by linarith [(hsc s₀ hs₀I).1])
        obtain ⟨-, -, -, -, -, -, -, -, -, halog0, -⟩ := hsca s₀ hs₀I
        have h1 : Real.log (y.β s₀) ≤ Real.log (y.β s) := Real.log_le_log hβ₀pos (hβmono0 s hs)
        have h2 : (y.state s₀).a ν ≤ 3 * Real.log (y.β s₀) := halog0
        linarith
      have hNco30 : 0 ≤ Nco.eval (3 * (y.state s).a ν) := Nco.eval_nonneg (by linarith)
      obtain ⟨k, hk⟩ : ∃ k : ℝ, k = CF + Nco.eval (3 * (y.state s).a ν) := ⟨_, rfl⟩
      have hk0 : 0 ≤ k := by linarith
      have hgradF' : |deriv ((y.state s).fullFuel ν ρ F) x| ≤ Cr * ((y.state s).P ν + (y.state s).a ν * x) * (k * y.β s) := by
        refine hgradF.trans ?_
        have h1 : CF * y.β s + Nco.eval ((y.state s₀).a ν) * y.β s₀ ≤ k * y.β s := by
          have h2 := mul_le_mul hNco3 (hβmono0 s hs) hβ₀pos.le hNco30
          rw [hk]; linarith
        exact mul_le_mul_of_nonneg_left h1
          (mul_nonneg hCr0 (add_nonneg hP0.le (mul_nonneg ha0 hx0.le)))
      -- the reference gradient
      obtain ⟨-, henvx⟩ := henv (y.β s) (hs_env.trans (hβge s hs)) ν hνI
      obtain ⟨-, hPf, hFau, -⟩ := henvx x (by linarith)
      have hf5 : |x * refF' canonK canonK' ν (y.β s) x| ≤ 5 * (1 + x) ^ (1 / 4 : ℝ) := by
        have h1 : |refFaU ν (y.β s) x| = |x * refF' canonK canonK' ν (y.β s) x| := by
          show |-(x * refF' canonK canonK' ν (y.β s) x)| = _
          rw [abs_neg]
        rw [h1] at hFau
        linarith
      -- absorption
      have hlamdef : (y.state s).lam ρ = Real.exp ((calW (y.β s) - (y.state s).B ρ) / 2 + y.h s) := rfl
      have habs1 := habs (y.β s) (hs_abs.trans (hβge s hs)) (a := (y.state s).a ν) (P := (y.state s).P ν)
        (B := (y.state s).B ρ) (W := calW (y.β s)) (h := y.h s) (lam := (y.state s).lam ρ)
        hβ1 hlog1 ha1 halog hP1 hPβa hB7 hW4 hh1 hlamdef
      have hNrk : (Cr * k + 5) / M₀.coeff 0 ≤ Nr.eval ((y.state s).a ν) := by
        refine le_trans ?_ (hNr _ ha0)
        have had : 1 ≤ ((y.state s).a ν) ^ Nco.deg := one_le_pow₀ ha1
        have h1 : Nco.eval (3 * (y.state s).a ν) ≤ Sco * 3 ^ Nco.deg * ((y.state s).a ν) ^ Nco.deg := by
          have h2 := posPoly_eval_le Nco (by linarith : (1 : ℝ) ≤ 3 * (y.state s).a ν)
          rw [← hSco, mul_pow] at h2
          linarith
        have h2 : k ≤ (CF + Sco * 3 ^ Nco.deg) * ((y.state s).a ν) ^ Nco.deg := by
          have h3 : CF * 1 ≤ CF * ((y.state s).a ν) ^ Nco.deg := mul_le_mul_of_nonneg_left had hCF
          rw [hk, add_mul]; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hCr0
        have h4 : Cr * k + 5 ≤ (Cr * (CF + Sco * 3 ^ Nco.deg) + 5) * ((y.state s).a ν) ^ Nco.deg := by
          have e : (Cr * (CF + Sco * 3 ^ Nco.deg) + 5) * ((y.state s).a ν) ^ Nco.deg =
              Cr * ((CF + Sco * 3 ^ Nco.deg) * ((y.state s).a ν) ^ Nco.deg) + 5 * ((y.state s).a ν) ^ Nco.deg := by ring
          linarith
        have h5 := div_le_div_of_nonneg_right h4 hm0.le
        have e : (Cr * (CF + Sco * 3 ^ Nco.deg) + 5) / M₀.coeff 0 * ((y.state s).a ν) ^ Nco.deg =
            (Cr * (CF + Sco * 3 ^ Nco.deg) + 5) * ((y.state s).a ν) ^ Nco.deg / M₀.coeff 0 := by ring
        rw [e]; exact h5
      have habs2 : (Cr * k + 5) / M₀.coeff 0 * (y.state s).P ν ^ (H + 2) ≤ (1 + x) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hNrk (Real.rpow_nonneg hP0.le (H + 2))
        have h2 : (Rg / (y.state s).lam ρ) ^ 2 ≤ (1 + x) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hRg0.le hlam0.le) (by linarith) 2
        linarith
      -- the lower bound of `Δ`
      have hΔlow : M₀.coeff 0 / (y.state s).P ν ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        have hβ0 : 0 < y.β s := by linarith
        have h1 : (y.β s) ^ (-1 : ℝ) ≤ (y.β s) ^ (1 - pExp ρ) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have h2 : ((y.state s).P ν)⁻¹ ≤ (y.β s)⁻¹ := inv_anti₀ hβ0 hβP
        have h3 : M₀.coeff 0 ≤ M₀.eval ((y.state s).a ν) := M₀.eval_ge_const ha0
        show M₀.coeff 0 / (y.state s).P ν ≤ M₀.eval ((y.state s).a ν) * (y.β s) ^ (1 - pExp ρ)
        rw [div_eq_mul_inv]
        exact mul_le_mul h3 (h2.trans h1) (inv_nonneg.mpr hP0.le) (M₀.eval_nonneg ha0)
      have hfinal := remote_pointwise (C := Cr) (k := k) (m0 := M₀.coeff 0) (a := (y.state s).a ν) (P := (y.state s).P ν)
        (Δ := deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) (β := y.β s) (x := x) (F' := deriv ((y.state s).fullFuel ν ρ F) x)
        (f' := refF' canonK canonK' ν (y.β s) x) (H := H) hCr0 hk0 hm0 haP hP1
        (by linarith) hβP hΔlow hx0.le hgradF' hf5 habs2
      -- the derivative of the raw perturbation
      have hdF : HasDerivAt ((y.state s).fullFuel ν ρ F) (deriv ((y.state s).fullFuel ν ρ F) x) x := by
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h]
          exact (hcoarse x (by
            have h1 := (hsc s₀ hs₀I).2.2.2.2.2.2.2.1
            have h2 := (hsc s₀ hs₀I).2.2.2.2.2.2.2.2.1
            linarith)).1.hasDerivAt
        · have hd1 := (hdpos h x).1
          have hd2 := (hprof x).1
          have hd3 : DifferentiableAt ℝ
              (fun z => (y.state s).rawZu ν ρ F z + Dyn.profF ν (y.β s) z) x := hd1.add hd2
          have e : (fun z => (y.state s).rawZu ν ρ F z + Dyn.profF ν (y.β s) z) = (y.state s).fullFuel ν ρ F := by
            funext z
            show (y.state s).fullFuel ν ρ F z - Dyn.profF ν (y.β s) z + Dyn.profF ν (y.β s) z = (y.state s).fullFuel ν ρ F z
            ring
          rw [e] at hd3
          exact hd3.hasDerivAt
      have hdf : HasDerivAt (fun z => refF canonK canonK' ν (y.β s) z)
          (refF' canonK canonK' ν (y.β s) x) x :=
        (steady_even (hS (y.β s) (hs_S.trans (hβge s hs)) ν hνI) hν0 x).1
      have hdU : deriv ((y.state s).rawZu ν ρ F) x = deriv ((y.state s).fullFuel ν ρ F) x - refF' canonK canonK' ν (y.β s) x :=
        (hdF.sub hdf).deriv
      show |-(x * deriv ((y.state s).rawZu ν ρ F) x) / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤ n * (y.state s).P ν ^ (-H) * (1 + x) ^ 4
      rw [hdU]
      refine hfinal.trans ?_
      have h1 := hle_n x 1 (by linarith)
      linarith


/-! ### The scalar prepared bound -/

/-- **Assembly of the scalar prepared norm**: the common Gaussian bound `N₁/√P` on `(0, b]`, the
supremum `N₁` on `[0, 3]` and the hot prepared bounds `HotPreparedOn` on `[b, ∞)` with constant
`N₂` give `‖(g, 0)‖_𝒢 ≤ 2N₁ + 2N₂` for every hot cut beyond `b`. -/
lemma scalar_prepared_of_regions {a P μ ν H Jsp K N₁ N₂ b : ℝ} {g : ℝ → ℝ} (hP : 1 ≤ P)
    (hb : 0 ≤ b) (hbK : b ≤ cutPoint K P) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hc1 : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioc 0 b))
    (hc2 : ∫ x in Ioc 0 b, g x ^ 2 * gw a x ≤ N₁ ^ 2 / P)
    (hsup : ∀ x ∈ Icc (0 : ℝ) 3, |g x| ≤ N₁)
    (hhot : HotPreparedOn a P μ ν H Jsp N₂ (Ici b) g) :
    IntegrableOn (fun x => (g x ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) ∧
      prepFnNorm a P H Jsp K g (fun _ => 0) ≤ 2 * N₁ + 2 * N₂ := by
  have hP0 : 0 < P := by linarith
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have e0 : (fun x => (g x ^ 2 + (0 : ℝ) ^ 2) * gw a x) = fun x => g x ^ 2 * gw a x := by
    funext x; ring
  have hh1 : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi b) :=
    hhot.common_int.mono_set Ioi_subset_Ici_self
  have hh2 : ∫ x in Ioi b, g x ^ 2 * gw a x ≤ N₂ ^ 2 / P := by
    have h1 := hhot.common
    rw [integral_Ici_eq_integral_Ioi, Real.sqrt_le_iff] at h1
    have h2 := h1.2
    rwa [div_pow, Real.sq_sqrt hP0.le] at h2
  have hunion : Ioc 0 b ∪ Ioi b = Ioi 0 := Ioc_union_Ioi_eq_Ioi hb
  have hdisj : Disjoint (Ioc 0 b) (Ioi b) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx')
  have hint : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) := by
    rw [← hunion]; exact hc1.union hh1
  have hval : ∫ x in Ioi 0, g x ^ 2 * gw a x ≤ (N₁ ^ 2 + N₂ ^ 2) / P := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hc1 hh1, add_div]
    exact add_le_add hc2 hh2
  refine ⟨by rw [e0]; exact hint, ?_⟩
  have hX : √(∫ x in Ioi 0, (g x ^ 2 + (0 : ℝ) ^ 2) * gw a x) ≤ (N₁ + N₂) / √P := by
    rw [e0, Real.sqrt_le_iff]
    refine ⟨div_nonneg (by linarith) hsP.le, hval.trans ?_⟩
    rw [div_pow, Real.sq_sqrt hP0.le]
    apply div_le_div_of_nonneg_right _ hP0.le
    have := mul_nonneg hN₁ hN₂
    have e : (N₁ + N₂) ^ 2 = N₁ ^ 2 + N₂ ^ 2 + 2 * (N₁ * N₂) := by ring
    linarith
  have hT : ∀ x ≥ 1 + (K * Real.log P - innerC0) / P, (1 + x) ^ (-Jsp) * |g x| ≤ N₂ * P ^ (-H) := by
    intro x hx
    have h1 := hhot.tail x (hbK.trans hx)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP0.le (-H))
    have e : P ^ H * (1 + x) ^ (-Jsp) * |g x| * P ^ (-H) =
        (P ^ H * P ^ (-H)) * ((1 + x) ^ (-Jsp) * |g x|) := by ring
    rw [e, ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, one_mul] at h2
    exact h2
  have key := prepNorm_le (a := a) (P := P) (H := H) (J := Jsp) (Kc := K) (gu := g)
    (gv := fun _ => 0) hP0.le hX
    (fun x hx => by rw [abs_zero, add_zero]; exact hsup x hx) hT
  refine key.trans ?_
  have e1 : √P * ((N₁ + N₂) / √P) = N₁ + N₂ := by field_simp
  have e2 : P ^ H * (N₂ * P ^ (-H)) = N₂ := by
    have : P ^ H * (N₂ * P ^ (-H)) = N₂ * (P ^ H * P ^ (-H)) := by ring
    rw [this, ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [e1, e2]
  linarith


set_option maxHeartbeats 12800000 in
/-- **Corollary `hotfuelgradv5:prepared`, the scalar prepared bound**: "combining its common norm
with already established cold and strip fuel gradient estimates gives the corresponding scalar
prepared bound". Under the hypotheses of Theorem `rawprepv5:theorem` along the chart
(`rawprepv5_theorem_chart`: the cold fuel cap, the strip values, the hot value comparisons on
`[b_h, 4Ξ]`, `Ξ = R/λ`, and the initial derivative hypotheses), for every tail order
`0 ≤ H ≤ J_f`, `J_f ≥ 6`, `J_sp ≥ 4`, at every `s ∈ [s₀, s₁]`:

* the cut-off fuel gradient `g_u = D(χ(λ·)u)/(PΔ)` satisfies `‖(g_u, 0)‖_{𝒢^{H,J_sp,K_p}} ≤ N(a)`;
* the uncut fuel gradient `g_u = Du/(PΔ)` satisfies `‖(g_u, 0)‖_{𝒢^{H,J_sp,K_p}} ≤ N(a)` under the
  additional hypotheses of setting 2 of `hotfuelgradv5_prepared_chart`

(both with square integrability of `g_u` for the common Gaussian weight). No temperature component
is asserted. -/
theorem hotfuelgradv5_prepared_scalar_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nval Ncin Ncgi Nsin Nhin Nfin Nco : PosPoly)
    {R Rf Cf Cm Cst CF σ H Jsp Jf : ℝ} (hR : 0 < R) (hRf : 0 < Rf) (hCf : 0 < Cf) (hCm : 0 ≤ Cm)
    (hCst : 0 < Cst) (hCF : 0 ≤ CF) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hH : 0 ≤ H) (hJsp : 4 ≤ Jsp) (hJf : H ≤ Jf) (hJf6 : 6 ≤ Jf)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kout,
          |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤ Nval.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |(y.state s₀).rawZv ν ρ T x| ≤ Ncin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + refDepth ν (y.β s₀) x) ∧
          gwNu ((y.state s₀).a ν) ν x * |deriv ((y.state s₀).rawZu ν ρ F) x| ≤ Ncgi.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ∧
          gw ((y.state s₀).a ν) x * |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Ncgi.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) Kout,
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nsin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) * (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) * (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-Jf) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          (IntegrableOn (fun x => ((fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 + (0 : ℝ) ^ 2) *
              gw ((y.state s).a ν) x) (Ioi 0) ∧
            prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H Jsp Kp
                (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) (fun _ => 0) ≤ N.eval ((y.state s).a ν)) ∧
          ((∀ s ∈ Icc s₀ s₁, ∀ x, cutPoint Kh ((y.state s).P ν) ≤ x →
              0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ CF * y.β s) →
           (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (Rf / (y.state s).lam ρ),
              (y.state s).rawZv ν ρ T x ≤ 2 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) →
           (∀ s ∈ Icc s₀ s₁, ∀ X, Rf ≤ X → T (y.τ s) X ≤ σ * (y.state s).Theta ρ) →
           (∀ x, cutPoint Kh ((y.state s₀).P ν) ≤ x →
              DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
              |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nco.eval ((y.state s₀).a ν) * y.β s₀ * ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
            IntegrableOn (fun x => ((fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 + (0 : ℝ) ^ 2) *
              gw ((y.state s).a ν) x) (Ioi 0) ∧
            prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H Jsp Kp
                (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) (fun _ => 0) ≤ N.eval ((y.state s).a ν)) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp (by
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith)
  obtain ⟨Kc₀, hraw⟩ := rawprepv5_theorem_chart hν1 hν2 hρ hp hKm hKmp M₀ Ng Nδ Nval Ncin Ncgi
    Nsin Nhin Nfin (H := Jf) (Jsp := Jsp) (Jf := Jf) hR hCf hCm hCst hJf6 hJsp le_rfl hχ
  refine ⟨Kc₀, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp => ?_⟩
  obtain ⟨N₁, βr, hβr1, hrawq⟩ := hraw Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp
  obtain ⟨Nq0, hraw0⟩ := hrawq 0
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := hot_potential_chart hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := 4 * R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨N₂, βa, hβa1, hprep⟩ := hotfuelgradv5_prepared_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    Nco (H := H) (Jsp := Jsp) (J := Jf) (K₀ := Kh) (K₁ := Kg) (K₂ := Kg + 1) (R := R)
    (Rg := 2 * R) (Re := 4 * R) (Rf := Rf) (Cst := Cst) (Cp := Cp) (CF := CF) (σ := σ)
    hH hJsp (by linarith) (by linarith) hKh hKg (by linarith) hR le_rfl (by linarith) hRf hCst hCp0
    hCF hσ0 hσ1 hχ
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR (Kc := 21)
    le_rfl (192 * Kg)
  obtain ⟨N, hN⟩ : ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → 2 * N₁.eval a + 2 * N₂.eval a ≤ N.eval a := by
    obtain ⟨S1, g1⟩ := posPoly_sum_le N₁ N₂
    obtain ⟨S2, g2⟩ := posPoly_scale_le 2 (by norm_num) 0 S1
    refine ⟨S2, fun a ha => ?_⟩
    have q1 := g1 a ha
    have q2 := g2 a ha
    rw [pow_zero] at q2
    linarith
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βr| + |βp| + |βa| + |βb| + 18 := ⟨_, rfl⟩
  have hs_r : βr ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βr), abs_nonneg (βr), abs_nonneg (βp), abs_nonneg (βa), abs_nonneg (βb)]
  have hs_p : βp ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βp), abs_nonneg (βr), abs_nonneg (βp), abs_nonneg (βa), abs_nonneg (βb)]
  have hs_a : βa ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βa), abs_nonneg (βr), abs_nonneg (βp), abs_nonneg (βa), abs_nonneg (βb)]
  have hs_b : βb ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βb), abs_nonneg (βr), abs_nonneg (βp), abs_nonneg (βa), abs_nonneg (βb)]
  have hs_18 : (18 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βr), abs_nonneg (βp), abs_nonneg (βa), abs_nonneg (βb)]

  refine ⟨N, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 hcap hsv htv hfv hcin hsin hhin1 hhin2 hfin
  have hΞe : ∀ t : ℝ, 4 * R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  have hrawc := hraw0 F₀ T₀ F T τmax y s₀ s₁ hs01 (hs_r.trans hβs₀) hctx hH1 hcap hsv htv hfv
    hcin hsin hhin1 hhin2 hfin
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨Fc, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (htv t ht x hx).2
    have hδ1' : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := hδ1
    have hΔpos' : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := hΔpos
    have h50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hδ0 : 0 ≤ Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  have hprepc := hprep F₀ T₀ F T τmax y s₀ s₁ (hs_a.trans hβs₀) hctx hH1
    (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)
    (fun t ht x hx => (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)).2.2)
    (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  intro s hs
  obtain ⟨hr1, -, -, -, -, hr6, hr7, -⟩ := hrawc s hs
  obtain ⟨-, hprepc'⟩ := hprepc s hs
  obtain ⟨-, hP1c, hP2c⟩ := hprepc' (cutPoint Kg ((y.state s).P ν)) le_rfl
  obtain ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hD, hprof, hdpos⟩ := hbas s hs
  have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := Fc.cf.ha
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have ha0 : (0 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := Fc.cf.hPb
  have hP1 : (1 : ℝ) ≤ (y.state s).P ν := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hlogP : Real.log ((y.state s).P ν) ≤ (y.state s).a ν := Fc.cf.hlogP
  have hP4 : (y.state s).a ν ^ 4 / 384 ≤ (y.state s).P ν := Pstar_ge_pow4 (a := (y.state s).a ν) (by linarith)
  have hbigK : 768 * ((21 : ℝ) + 1) ≤ (y.state s).a ν := Fc.hbigK
  have hKga : 192 * Kg ≤ (y.state s).a ν := hD
  obtain ⟨-, -, hg2, -⟩ := cut_scalar_facts (Kc := 21) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
    (Real.log_nonneg hP1) (by norm_num) hbigK (by linarith) hKg.le hKga
  have hg0 : 0 ≤ cutPoint Kg ((y.state s).P ν) := by
    have hl : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg hP1
    unfold cutPoint
    have h1 : -1 ≤ (Kg * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν := by
      rw [le_div_iff₀ hP0]
      have h2 := innerC0_bounds.2
      have h3 : 0 ≤ Kg * Real.log ((y.state s).P ν) := mul_nonneg (by linarith) hl
      linarith
    linarith
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hPΔ : 0 < (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_pos hP0 hΔpos'
  have hN₁0 : 0 ≤ N₁.eval ((y.state s).a ν) := N₁.eval_nonneg ha0
  have hN₂0 : 0 ≤ N₂.eval ((y.state s).a ν) := N₂.eval_nonneg ha0
  have hΞ4 : 4 ≤ R / (y.state s).lam ρ := by
    rw [le_div_iff₀ hlam0]; linarith
  -- the cut-off field on `(0, b₁]`
  have hgwm : Measurable (gw ((y.state s).a ν)) := by unfold gw; fun_prop
  have hmeasV : Measurable (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) :=
    (measurable_id.mul (measurable_deriv ((y.state s).cutVu ν ρ χ F))).neg
  have hsub : Ioc 0 (cutPoint Kg ((y.state s).P ν)) ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have hV1 : IntegrableOn (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) := by
    refine Integrable.mono' hr1 (((hmeasV.pow_const 2).mul hgwm).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    have h1 : 0 ≤ Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x := mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    rw [Real.norm_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos _ _).le
  have hV2 : ∫ x in Ioi 0, Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x ≤
      (N₁.eval ((y.state s).a ν) * √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 := by
    have h1 : ∫ x in Ioi 0, Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x ≤
        ∫ x in Ioi 0, (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 + Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x ^ 2) *
          gw ((y.state s).a ν) x :=
      setIntegral_mono_on hV1 hr1 measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos _ _).le
    have h2 := hr6
    unfold x2Norm at h2
    rw [Real.sqrt_le_iff] at h2
    exact h1.trans h2.2
  have eq2 : ∀ x, (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x =
      (((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2)⁻¹ * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x) := by
    intro x
    show (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ^ 2 * gw ((y.state s).a ν) x = _
    rw [div_pow, div_eq_mul_inv]; ring
  have hc1V : IntegrableOn (fun x => (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x) (Ioc 0 (cutPoint Kg ((y.state s).P ν))) := by
    simp only [eq2]
    exact (hV1.mono_set hsub).const_mul _
  have hc2V : ∫ x in Ioc 0 (cutPoint Kg ((y.state s).P ν)), (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x ≤
      N₁.eval ((y.state s).a ν) ^ 2 / (y.state s).P ν := by
    simp only [eq2]
    rw [integral_const_mul]
    have h1 : ∫ x in Ioc 0 (cutPoint Kg ((y.state s).P ν)), Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x ≤
        ∫ x in Ioi 0, Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gw ((y.state s).a ν) x := by
      refine setIntegral_mono_set hV1 ?_ (Eventually.of_forall hsub)
      exact Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hV2)
      (inv_nonneg.mpr (sq_nonneg ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))))
    refine h2.trans (le_of_eq ?_)
    have hsq : √((y.state s).P ν) ^ 2 = (y.state s).P ν := Real.sq_sqrt hP0.le
    have e1 : (N₁.eval ((y.state s).a ν) * √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 = N₁.eval ((y.state s).a ν) ^ 2 * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
    rw [e1]
    have hΔne : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≠ 0 := hΔpos'.ne'
    have hPne : (y.state s).P ν ≠ 0 := hP0.ne'
    field_simp
  have hsupV : ∀ x ∈ Icc (0 : ℝ) 3, |(fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x| ≤ N₁.eval ((y.state s).a ν) := by
    intro x hx
    show |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤ _
    rw [abs_div, abs_of_pos hPΔ, div_le_iff₀ hPΔ]
    have h1 := hr7 x hx
    have h2 := abs_nonneg (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x)
    linarith
  have hbK : cutPoint Kg ((y.state s).P ν) ≤ cutPoint Kp ((y.state s).P ν) := cutPoint_mono hP1 hKp
  have hNfin := hN ((y.state s).a ν) ha1
  refine ⟨?_, fun h1 h2 h3 h4 => ?_⟩
  · obtain ⟨g1, g2⟩ := scalar_prepared_of_regions (K := Kp) hP1 hg0 hbK hN₁0 hN₂0 hc1V hc2V
      hsupV hP1c
    exact ⟨g1, g2.trans hNfin⟩
  · -- the uncut field agrees with the cut-off one on `[0, 3]`
    have heq : ∀ x, 0 ≤ x → x ≤ 3 → (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x = (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x := by
      intro x hx0 hx3
      show Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) =
        Dyn.dilOp (fun z => χ ((y.state s).lam ρ * z) * (y.state s).rawZu ν ρ F z) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))
      rw [dilOp_cut_inner hχ (by
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
        have h5 : (y.state s).lam ρ * x ≤ (y.state s).lam ρ * 3 := mul_le_mul_of_nonneg_left hx3 hlam0.le
        linarith)]
    have hg3 : cutPoint Kg ((y.state s).P ν) ≤ 3 := by linarith
    have hc1U : IntegrableOn (fun x => (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x)
        (Ioc 0 (cutPoint Kg ((y.state s).P ν))) := by
      refine hc1V.congr_fun (fun x hx => ?_) measurableSet_Ioc
      show (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x = (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x
      rw [heq x hx.1.le (hx.2.trans hg3)]
    have hc2U : ∫ x in Ioc 0 (cutPoint Kg ((y.state s).P ν)), (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x ≤
        N₁.eval ((y.state s).a ν) ^ 2 / (y.state s).P ν := by
      refine le_trans (le_of_eq ?_) hc2V
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      show (fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x = (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x ^ 2 * gw ((y.state s).a ν) x
      rw [heq x hx.1.le (hx.2.trans hg3)]
    have hsupU : ∀ x ∈ Icc (0 : ℝ) 3, |(fun x => Dyn.dilOp ((y.state s).rawZu ν ρ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) x| ≤ N₁.eval ((y.state s).a ν) := by
      intro x hx
      rw [heq x hx.1 hx.2]
      exact hsupV x hx
    obtain ⟨g1, g2⟩ := scalar_prepared_of_regions (K := Kp) hP1 hg0 hbK hN₁0 hN₂0 hc1U hc2U
      hsupU (hP2c h1 h2 h3 h4)
    exact ⟨g1, g2.trans hNfin⟩

end ThermoBlowup.DynCold
