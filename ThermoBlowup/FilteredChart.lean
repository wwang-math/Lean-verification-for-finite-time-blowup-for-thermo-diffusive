/-
Copyright (c) 2026. All rights reserved.

# The filtered field along the chart

* `raw_colBound_chart`: the column bounds of `V = χ(λx)Z` along the chart;
* **`filteredprepv6_rawreserve_chart`**: Lemma `filteredprepv6:rawreserve`;
* **`filteredprepv6_theorem_chart`**: Theorem `filteredprepv6:theorem`;
* **`filteredprepv6_nearby_chart`**: Corollary `filteredprepv6:nearby`.
-/
import ThermoBlowup.FilteredField
import ThermoBlowup.PreparedTransfer

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.DynCold

/-! ### The raw field along the chart -/

/-- The reference reaction weight `E = e^{w₀}`: continuous, `0 ≤ E ≤ 2P²`. -/
lemma profEvalE_family :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, Continuous (profEvalE ν β) ∧
      ∀ x, 0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ 2 * Dyn.refP ν β ^ 2 := by
  obtain ⟨β₁, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₂, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨max β₁ β₂, fun β hβ ν hν => ?_⟩
  have F0 := hC β ((le_max_left _ _).trans hβ) ν hν
  have hSP := hS β ((le_max_right _ _).trans hβ) ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hc : Continuous (fun x => profW ν β x) := continuous_iff_continuousAt.mpr fun x =>
    (steady_even hSP hν0 x).2.2.1.continuousAt
  refine ⟨hc.rexp, fun x => ⟨(Real.exp_pos _).le, ?_⟩⟩
  have h1 : refW canonK canonK' ν β x ≤ refWmax canonK canonK' ν β := by linarith [F0.hd0 x]
  exact (Real.exp_le_exp.mpr h1).trans F0.hEmax

set_option maxHeartbeats 1600000 in
/-- **The column bounds of the cutoff raw field along the chart.** Under the conditional regional
hypotheses of Theorem `rawprepv5:theorem`, the field `V = χ(λx)Z` and its dilation satisfy the bounds
of `ColBound` with amplitudes `N(a)PΔ` (values, `X̃`, dilation), `N(a)μPΔ`, `N(a)√μPΔ` (natural fuel)
and `N_q(a)√PΔ` (moments), at every time of `[s₀, s₁]`. -/
theorem raw_colBound_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hJf : H ≤ Q.Jf)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp →
      ∃ (N : PosPoly) (Nq : ℕ → PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ (a P μ Δ : ℝ) (Vu Vv : ℝ → ℝ),
          a = refA ν (y.β s) → P = Dyn.refP ν (y.β s) → μ = refMu ν (y.β s) →
          Δ = Q.Δ ν ρ (y.state s) →
          Vu = (y.state s).cutVu ν ρ χ F → Vv = (y.state s).cutVv ν ρ χ T →
          βstar ≤ y.β s ∧ 0 < Δ ∧ Δ ≤ 1 ∧ 0 ≤ cutPoint Kp P ∧
          (∀ x, 0 ≤ x → DifferentiableAt ℝ Vu x ∧ DifferentiableAt ℝ Vv x) ∧
          (∀ x ∈ stripSet P Kout, |Vu x| + |Vv x| ≤ N.eval a * Δ) ∧
          (∀ x, 0 ≤ x → |Vu x| + |Vv x| ≤ N.eval a * (P * Δ) * (1 + x) ^ 2) ∧
          ∀ M : ℝ, ColBound a P ν H Jsp Kp M (profEvalE ν (y.β s)) (N.eval a * (P * Δ))
            (stripSupFn P M Vu Vv)
            (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(profEvalE ν (y.β s) x) * Vu x))
            (N.eval a * (P * Δ)) (N.eval a * (P * Δ)) (N.eval a * (μ * (P * Δ)))
            (N.eval a * (√μ * (P * Δ))) (fun q => (Nq q).eval a / √P * (P * Δ))
            (fun x => (Vu x : ℂ)) (fun x => (Vv x : ℂ)) (fun x => (Dyn.dilOp Vu x : ℂ))
            (fun x => (Dyn.dilOp Vv x : ℂ)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨K₁, h1⟩ := raw_values_chart hν1 hν2 hρ hp Q (by linarith) hχ
  obtain ⟨K₂, h2⟩ := rawprep_bundled hν1 hν2 hρ hp Q hH hJsp hJf hχ
  obtain ⟨β₃, h3⟩ := profEvalE_family
  obtain ⟨β₄, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hp1 : 1 < pExp ρ := one_lt_pExp (by have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
                                           linarith)
  refine ⟨max K₁ K₂, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp => ?_⟩
  obtain ⟨N₁, β₁, hβ₁, h1'⟩ := h1 Kc ((le_max_left _ _).trans hKc) Kh hKh Kg hKg Kout hKout
  obtain ⟨N₂, β₂, hβ₂, h2'⟩ := h2 Kc ((le_max_right _ _).trans hKc) Kh hKh Kg hKg Kout hKout Kp hKp
  choose Nq hNq using h2'
  obtain ⟨N₃, hN₃⟩ := posPoly_scale_le (√(momC 2)) (Real.sqrt_nonneg _) 0 N₁
  refine ⟨(N₁.add N₂).add N₃, Nq, max (max β₁ β₂) (max β₃ β₄),
    lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ HR s hs a P μ Δ Vu Vv ea eP eμ eΔ eu ev
  simp only [max_le_iff] at hβ
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hβ
  have hmono := beta_mono HR.ctx (by linarith) (fun t ht => (HR.gauge t ht).2.2.1)
  have hβs := hmono s hs
  have F0 := hC (y.β s) (hb4.trans hβs) ν hνI
  have ha5 : 50000 ≤ a := by rw [ea]; exact F0.ha
  have hPb : 10 ^ 8 ≤ P := by rw [eP]; exact F0.hPb
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨-, hΔ0, hΔ1, hdiff, hval, hstrip⟩ := h1' F₀ T₀ F T τmax y s₀ s₁ hb1 HR s hs
  rw [← eΔ] at hΔ0 hΔ1
  have ea' : (y.state s).a ν = a := ea.symm
  have eP' : (y.state s).P ν = P := eP.symm
  have eμ' : (y.state s).mu ν = μ := eμ.symm
  rw [ea', eP', ← eΔ, ← eu, ← ev] at hval
  rw [ea', eP', ← eΔ, ← eu, ← ev] at hstrip
  rw [← eu, ← ev] at hdiff
  have hS0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have n1 := N₁.eval_nonneg ha0
  have n2 := N₂.eval_nonneg ha0
  have n3 := N₃.eval_nonneg ha0
  have hN : ((N₁.add N₂).add N₃).eval a = N₁.eval a + N₂.eval a + N₃.eval a := by
    rw [PosPoly.eval_add, PosPoly.eval_add]
  have hμ0 : 0 ≤ μ := by rw [eμ]; exact F0.hmu.le
  have hcut : 0 ≤ cutPoint Kp P := by
    have hKp1 : 1 ≤ Kp := by linarith
    have hlog : 1 ≤ Real.log P := by
      have h5 := Real.log_le_log (by norm_num) hPb
      have h6 : (1 : ℝ) ≤ Real.log (10 ^ 8) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num; linarith
      linarith
    have h7 : 1 * 1 ≤ Kp * Real.log P := mul_le_mul hKp1 hlog zero_le_one (by linarith)
    have h8 := innerC0_bounds.2
    unfold cutPoint
    have h9 : 0 ≤ (Kp * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
    linarith
  obtain ⟨cE, hE⟩ := h3 (y.β s) (hb3.trans hβs) ν hνI
  -- the raw estimates of the dilation
  have raw := fun q => hNq q F₀ T₀ F T τmax y s₀ s₁ hb2 HR s hs a P μ Δ (Dyn.dilOp Vu) (Dyn.dilOp Vv)
    ea eP eμ eΔ (by rw [eu]) (by rw [ev])
  obtain ⟨r1, r2, -, r4, r5, r6, r7, r8, -⟩ := raw 0
  have hmeasD : ∀ g : ℝ → ℝ, Measurable (Dyn.dilOp g) := fun g =>
    (measurable_id.mul (measurable_deriv g)).neg
  have hcV : ContinuousOn Vu (Ici 0) ∧ ContinuousOn Vv (Ici 0) :=
    ⟨fun x hx => (hdiff x hx).1.continuousAt.continuousWithinAt,
      fun x hx => (hdiff x hx).2.continuousAt.continuousWithinAt⟩
  have hval' : ∀ x, 0 ≤ x → |Vu x| + |Vv x| ≤ N₁.eval a * (P * Δ) * (1 + x) ^ 2 := by
    intro x hx; refine (hval x hx).trans (le_of_eq (by ring))
  refine ⟨max_le (max_le (hb1.trans hβs) (hb2.trans hβs)) (max_le (hb3.trans hβs) (hb4.trans hβs)),
    hΔ0, hΔ1, hcut, hdiff, fun x hx => ?_, fun x hx => ?_, fun M => ?_⟩
  · refine (hstrip x hx).trans ?_
    rw [hN]; exact mul_le_mul_of_nonneg_right (by linarith) hΔ0.le
  · refine (hval' x hx).trans ?_
    rw [hN]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
      (by positivity)
  · have c := real_colBound (a := a) (P := P) (ν := ν) (H := H) (J := Jsp) (K := Kp) (M := M)
      (A := N₁.eval a * (P * Δ)) (Ad := N₂.eval a * (P * Δ)) (Am := N₂.eval a * (μ * (P * Δ)))
      (An := N₂.eval a * (√μ * (P * Δ))) (s := P * Δ) (Np := N₂.eval a)
      (Bq := fun q => (Nq q).eval a / √P) (E := profEvalE ν (y.β s)) (Vu := Vu) (Vv := Vv)
      (Du := Dyn.dilOp Vu) (Dv := Dyn.dilOp Vv) (by linarith) hP1 hcut hJsp hS0 (by positivity) n2
      le_rfl cE.continuousOn (fun x _ => by rw [eP]; exact hE x) hcV.1 hcV.2 hval'
      (hmeasD _).aestronglyMeasurable (hmeasD _).aestronglyMeasurable
      (fun x hx => (r5 x hx).trans (le_of_eq (by ring))) r8 r4 (fun q => (raw q).2.2.1)
      (fun q => (raw q).2.2.2.2.2.2.2.2) r1 (r6.trans (le_of_eq (by ring))) r2
      (r7.trans (le_of_eq (by ring)))
    have h12 : N₁.eval a * (P * Δ) ≤ ((N₁.add N₂).add N₃).eval a * (P * Δ) := by
      rw [hN]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have h22 : ∀ {t : ℝ}, 0 ≤ t → N₂.eval a * t ≤ ((N₁.add N₂).add N₃).eval a * t := by
      intro t ht
      rw [hN]; exact mul_le_mul_of_nonneg_right (by linarith) ht
    have h32 : √(momC 2) * (N₁.eval a * (P * Δ)) ≤ ((N₁.add N₂).add N₃).eval a * (P * Δ) := by
      have h5 := hN₃ a ha1
      rw [pow_zero, mul_one] at h5
      have h6 := mul_le_mul_of_nonneg_right h5 hS0.le
      have h7 : N₃.eval a * (P * Δ) ≤ ((N₁.add N₂).add N₃).eval a * (P * Δ) := by
        rw [hN]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
      linarith
    exact c.mono hP0.le h12 le_rfl le_rfl h32 (h22 hS0.le) (h22 (by positivity))
      (h22 (by positivity)) (fun q => le_of_eq (mul_comm _ _))

/-- The class in `X²` of a pair of real functions. -/
noncomputable def toX2 (a : ℝ) (u v : ℝ → ℝ) : H2Space a :=
  (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))

/-- The function norms of a pair of real functions with column bounds. -/
lemma ColBound.real_norms {a P ν H J K M Av As Af At Ad Am An : ℝ} {Aq : ℕ → ℝ} {E Vu Vv : ℝ → ℝ}
    {du dv : ℝ → ℂ} (ha : 0 ≤ a)
    (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq (fun x => (Vu x : ℂ))
      (fun x => (Vv x : ℂ)) du dv) :
    ((toX2 a Vu Vv).1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (Vu x : ℂ)) ∧
    ((toX2 a Vu Vv).2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (Vv x : ℂ)) ∧
    ‖toX2 a Vu Vv‖ ≤ At ∧
    IntegrableOn (fun x => (Vu x ^ 2 + Vv x ^ 2) * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => Vu x ^ 2 * gwHalf a x) (Ioi 0) ∧
    IntegrableOn (fun x => Vv x ^ 2 * gwHalf a x) (Ioi 0) ∧
    x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ 4 * At := by
  have hAt : 0 ≤ At := (norm_nonneg _).trans h.wu
  obtain ⟨m1, n1⟩ := memLp_of_wide ha h.wuM
  obtain ⟨m2, n2⟩ := memLp_of_wide ha h.wvM
  have nr : ∀ t : ℝ, ‖(t : ℂ)‖ ^ 2 = t ^ 2 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have b1 := n1.trans h.wu
  have b2 := n2.trans h.wv
  obtain ⟨i1, i2⟩ := x2Norm_le_two hAt m1 m2 b1 b2
  obtain ⟨j1, e1⟩ := sq_integral_of_memLp h.wuM
  obtain ⟨j2, e2⟩ := sq_integral_of_memLp h.wvM
  simp only [nr, ouW_eq_gwHalf] at j1 j2 e1 e2 i1
  have e3 : x2Norm a (fun x => ‖(Vu x : ℂ)‖) (fun x => ‖(Vv x : ℂ)‖) = x2Norm a Vu Vv := by
    unfold x2Norm; simp only [nr]
  rw [e3] at i2
  refine ⟨R10.toLpOU_coeFn_of_memLp m1, R10.toLpOU_coeFn_of_memLp m2, ?_, i1, j1, j2, ?_⟩
  · unfold toX2; rw [Prod.norm_def]; exact max_le b1 b2
  · have k1 : xTildeNorm a Vu = ‖R10.toLpOU (a / 2) (fun x => (Vu x : ℂ))‖ := by
      unfold xTildeNorm; rw [e1, Real.sqrt_sq (norm_nonneg _)]
    have k2 : xTildeNorm a Vv = ‖R10.toLpOU (a / 2) (fun x => (Vv x : ℂ))‖ := by
      unfold xTildeNorm; rw [e2, Real.sqrt_sq (norm_nonneg _)]
    have k3 : √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ 2 * At := by
      rw [k1, k2, Real.sqrt_le_left (by linarith)]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h.wu 2
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h.wv 2
      have h5 : (2 * At) ^ 2 = 4 * At ^ 2 := by ring
      have h6 := sq_nonneg At
      linarith
    linarith

/-- **The modal budget at a fixed profile**: `Σ|ψ_i(V + bF_a)| ≤ 2N(‖V‖ + μP|b|)`. -/
lemma modal_budget_fixed {ν β : ℝ} {ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ} {V : H2Space (refA ν β)}
    {b : ℂ} {N m : ℝ} (h1 : ‖ψS‖ ≤ N) (h2 : ‖ψA‖ ≤ N)
    (h3 : ‖ψS (refColAt ν β (refA ν β))‖ ≤ N * m) (h4 : ‖ψA (refColAt ν β (refA ν β))‖ ≤ N * m) :
    ‖ψS (V + b • refColAt ν β (refA ν β))‖ + ‖ψA (V + b • refColAt ν β (refA ν β))‖ ≤
      2 * N * (‖V‖ + m * ‖b‖) := by
  have key : ∀ ψ : H2Space (refA ν β) →L[ℂ] ℂ, ‖ψ‖ ≤ N →
      ‖ψ (refColAt ν β (refA ν β))‖ ≤ N * m →
      ‖ψ (V + b • refColAt ν β (refA ν β))‖ ≤ N * (‖V‖ + m * ‖b‖) := by
    intro ψ h5 h6
    rw [map_add, map_smul, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h7 := (ψ.le_opNorm V).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
    have h8 := mul_le_mul_of_nonneg_left h6 (norm_nonneg b)
    linarith
  have := add_le_add (key ψS h1 h3) (key ψA h2 h4)
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma `filteredprepv6:rawreserve` (A raw reserve and the ordinary modal budget)** along the
chart of the physical solution, for the constructed family. Under the conditional regional hypotheses
of Theorem `rawprepv5:theorem` (`RawRegional`), at every time of `[s₀, s₁]` the cutoff raw field
`V = χ(λx)Z` satisfies `|V(x)| ≤ N(a)PΔ(1 + x)²` and `‖V‖_{X²} + ‖V‖_{X̃²} ≤ N(a)PΔ`; and for the central
modes `φ_s, φ_amp` with dual rows `ψ_s, ψ_amp` of any realization of `𝓛_{β(s)}` and every phase `b`
with `|b| ≤ N_bΔ`, the coefficients `q_i = ψ_i(V + bF_a)` satisfy `Σ|q_i| ≤ N(a)(1 + N_b)PΔ`. -/
theorem filteredprepv6_rawreserve_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {lamS lamA : ℝ → ℝ} (hlam : CentralEigenvalues ν lamS lamA)
    (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hJf : H ≤ Q.Jf)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ (a P Δ : ℝ) (Vu Vv : ℝ → ℝ),
          a = refA ν (y.β s) → P = Dyn.refP ν (y.β s) → Δ = Q.Δ ν ρ (y.state s) →
          Vu = (y.state s).cutVu ν ρ χ F → Vv = (y.state s).cutVv ν ρ χ T →
          -- `(filteredprepv6:rawbound)`
          (∀ x, 0 ≤ x → |Vu x| + |Vv x| ≤ N.eval a * (P * Δ) * (1 + x) ^ 2) ∧
          (IntegrableOn (fun x => (Vu x ^ 2 + Vv x ^ 2) * gw a x) (Ioi 0) ∧
            IntegrableOn (fun x => Vu x ^ 2 * gwHalf a x) (Ioi 0) ∧
            IntegrableOn (fun x => Vv x ^ 2 * gwHalf a x) (Ioi 0) ∧
            x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N.eval a * (P * Δ)) ∧
          -- `(filteredprepv6:modalbudget)`
          ∀ (D : ProfileCoupledData ν (y.β s) (refA ν (y.β s)))
            (φS φA : (ouDomain D.ha).prod (ouDomain D.ha))
            (ψS ψA : H2Space (refA ν (y.β s)) →L[ℂ] ℂ),
            CentralPair D (lamS (y.β s)) (lamA (y.β s)) φS φA ψS ψA →
            ∀ (b : ℂ) (Nb : ℝ), 0 ≤ Nb → ‖b‖ ≤ Nb * Δ →
              ‖ψS (toX2 (refA ν (y.β s)) Vu Vv + b • refColAt ν (y.β s) (refA ν (y.β s)))‖ +
                ‖ψA (toX2 (refA ν (y.β s)) Vu Vv + b • refColAt ν (y.β s) (refA ν (y.β s)))‖ ≤
                N.eval a * (1 + Nb) * (P * Δ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Kc₀, h1⟩ := raw_colBound_chart hν1 hν2 hρ hp Q hH hJsp hJf hχ
  obtain ⟨C, n, hC1, β₁, h2⟩ := central_rows_family hν1 hν2 hlam
  obtain ⟨β₂, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₃, hμs⟩ := FimiTwo.mu_sqrt_small hνI (C := 1) (ε := 1) zero_le_one one_pos 0
  refine ⟨Kc₀, fun Kc hKc Kh hKh Kg hKg Kout hKout => ?_⟩
  obtain ⟨N₁, Nq, β₄, hβ₄, h3⟩ := h1 Kc hKc Kh hKh Kg hKg Kout hKout Kg le_rfl
  obtain ⟨N₂, hN₂⟩ := exists_posPoly_ge (2 * C) n
  obtain ⟨N₃, hN₃⟩ := posPoly_mul_le N₂ (N₁.add (PosPoly.const 1 one_pos))
  obtain ⟨N₄, hN₄⟩ := posPoly_scale_le 4 (by norm_num) 0 N₁
  refine ⟨N₄.add N₃, max β₄ (max β₁ (max β₂ β₃)), lt_of_lt_of_le hβ₄ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ HR s hs a P Δ Vu Vv ea eP eΔ eu ev
  simp only [max_le_iff] at hβ
  obtain ⟨hb4, hb1, hb2, hb3⟩ := hβ
  have hmono := beta_mono HR.ctx (by linarith) (fun t ht => (HR.gauge t ht).2.2.1)
  have hβs := hmono s hs
  have F0 := hC (y.β s) (hb2.trans hβs) ν hνI
  have ha5 : 50000 ≤ a := by rw [ea]; exact F0.ha
  have hPb : 10 ^ 8 ≤ P := by rw [eP]; exact F0.hPb
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨-, hΔ0, hΔ1, -, -, -, hval, hcol⟩ := h3 F₀ T₀ F T τmax y s₀ s₁ hb4 HR s hs a P
    (refMu ν (y.β s)) Δ Vu Vv ea eP rfl eΔ eu ev
  have hS0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have n1 := N₁.eval_nonneg ha0
  have n2 := N₂.eval_nonneg ha0
  have n3 := N₃.eval_nonneg ha0
  have n4 := N₄.eval_nonneg ha0
  have g4 := hN₄ a ha1
  rw [pow_zero, mul_one] at g4
  have hN : (N₄.add N₃).eval a = N₄.eval a + N₃.eval a := PosPoly.eval_add _ _ _
  obtain ⟨-, -, r1, r2, r3, r4, r5⟩ := (hcol 0).real_norms ha0
  refine ⟨fun x hx => (hval x hx).trans ?_, ⟨r2, r3, r4, r5.trans ?_⟩, ?_⟩
  · rw [hN]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
      (by positivity)
  · rw [hN]
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * N₁.eval a ≤ N₄.eval a + N₃.eval a) hS0.le
    linarith
  intro D φS φA ψS ψA HP b Nb hNb hb
  obtain ⟨-, -, hrows⟩ := h2 (y.β s) (hb1.trans hβs) D
  obtain ⟨-, -, nS, nA, pS, pA⟩ := hrows φS φA ψS ψA HP
  have hμ0 : 0 < refMu ν (y.β s) := F0.hmu
  have hμ1 : refMu ν (y.β s) ≤ 1 := by
    have h5 := hμs (y.β s) (hb3.trans hβs)
    rw [pow_zero, one_mul, one_mul, ← eP] at h5
    have h6 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
    have h7 := mul_le_mul_of_nonneg_left h6 hμ0.le
    linarith
  have h5 := modal_budget_fixed (V := toX2 (refA ν (y.β s)) Vu Vv) (b := b) nS nA pS pA
  refine h5.trans ?_
  rw [← eP, ← ea]
  have r1' : ‖toX2 (refA ν (y.β s)) Vu Vv‖ ≤ N₁.eval a * (P * Δ) := by rw [← ea]; exact r1
  have h6 : refMu ν (y.β s) * P * ‖b‖ ≤ Nb * (P * Δ) := by
    have h7 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ refMu ν (y.β s) * P)
    have h8 := mul_le_mul_of_nonneg_right hμ1 (by positivity : 0 ≤ P * (Nb * Δ))
    linarith
  have h7 := hN₂ a ha0
  have h8 := hN₃ a ha1
  rw [PosPoly.eval_add, PosPoly.eval_const] at h8
  have h9 : 0 ≤ C * a ^ n := by positivity
  rw [← ea] at r1'
  have h10 : ‖toX2 a Vu Vv‖ + refMu ν (y.β s) * P * ‖b‖ ≤
      (N₁.eval a + 1) * (1 + Nb) * (P * Δ) := by
    have h11 : (N₁.eval a + Nb) * (P * Δ) ≤ (N₁.eval a + 1) * (1 + Nb) * (P * Δ) := by
      refine mul_le_mul_of_nonneg_right ?_ hS0.le
      have : 0 ≤ N₁.eval a * Nb := mul_nonneg n1 hNb
      linarith
    linarith
  have hB0 : 0 ≤ (1 + Nb) * (P * Δ) := by positivity
  have q1 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 2 * (C * a ^ n))
  have q2 : 2 * (C * a ^ n) * ((N₁.eval a + 1) * (1 + Nb) * (P * Δ)) ≤
      N₂.eval a * (N₁.eval a + 1) * ((1 + Nb) * (P * Δ)) := by
    have h11 := mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ N₁.eval a + 1)
    have h12 := mul_le_mul_of_nonneg_right h11 hB0
    linarith
  have q3 := mul_le_mul_of_nonneg_right h8 hB0
  have q4 : N₃.eval a * ((1 + Nb) * (P * Δ)) ≤ (N₄.add N₃).eval a * (1 + Nb) * (P * Δ) := by
    rw [hN]
    have := mul_nonneg n4 hB0
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem `filteredprepv6:theorem` (Prepared filtered dilation with its exact defect budget)**
along the chart of the physical solution, for the constructed family. Under the conditional regional
hypotheses of Theorem `rawprepv5:theorem` (`RawRegional`), at every time `s` of `[s₀, s₁]`, for the
central modes with their dual rows of any realization of `𝓛_{β(s)}`, every phase `b` and every filter
variable `k`, put `V = χ(λx)Z` and define `q_i, c_i, χ_i, R, W, d` by `(filteredprepv6:definitions)`
(`FilteredField`), `Q = Σ|q_i|`, `𝔅 = 1 + Q/(PΔ) + P|d|/Δ`. Then `W = V − Σq_iχ_i + dF_a` pointwise,
`DW = DV − Σq_iDχ_i + dDF_a`, and

* `‖DW/(PΔ)‖_{𝒢^{H,J,K}} ≤ N𝔅`, `‖(1 + x)^rDW/(PΔ)‖_{X²} ≤ N_q𝔅/√P` for all real `r ≤ q`,
  `|DW/(PΔ)| ≤ N𝔅(1 + x)⁴`;
* `‖W‖_{X̃²} ≤ N(PΔ + Q + P|d|)`, `|W| ≤ N(PΔ + Q + P|d|)(1 + x)²`,
  `‖W‖_{Y₀} ≤ ‖V‖_{Y₀} + NQ/P + NP|d|`;
* if `|b| ≤ N_bΔ` and `|d| ≤ N_dΔ/P` (in particular if `d = 0`), then with `N' = N(1 + N_b + N_d)`:
  `‖DW/(PΔ)‖_𝒢 ≤ N'`, `‖W‖_{X̃²} ≤ N'PΔ`, `∫ m_ν|DW_u| ≤ N'μPΔ`, `‖DW_u‖_{L²(m_ν)} ≤ N'√μPΔ` and
  `‖W‖_{Y₀} ≤ ‖V‖_{Y₀} + N'Δ`.

Here `N = N(a)`, `N_q = N_q(a)` are polynomials and the hot cut `K = K_p` is any sufficiently wide one. -/
theorem filteredprepv6_theorem_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {lamS lamA : ℝ → ℝ} (hlam : CentralEigenvalues ν lamS lamA)
    {ω : ℝ → ℝ} (hω : IsPinWeight ω) (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp)
    (hJf : H ≤ Q.Jf) {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) (M : ℝ) :
    ∃ Kc₀ Kp₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp → Kp₀ ≤ Kp →
      ∃ (N : PosPoly) (Nq : ℕ → PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ (D : ProfileCoupledData ν (y.β s) (refA ν (y.β s)))
          (φS φA : (ouDomain D.ha).prod (ouDomain D.ha))
          (ψS ψA : H2Space (refA ν (y.β s)) →L[ℂ] ℂ),
          CentralPair D (lamS (y.β s)) (lamA (y.β s)) φS φA ψS ψA →
        ∀ (a P μ Δ : ℝ) (Vu Vv : ℝ → ℝ),
          a = refA ν (y.β s) → P = Dyn.refP ν (y.β s) → μ = refMu ν (y.β s) →
          Δ = Q.Δ ν ρ (y.state s) →
          Vu = (y.state s).cutVu ν ρ χ F → Vv = (y.state s).cutVv ν ρ χ T →
        ∀ (b k cS cA qS qA d : ℂ) (χS χA R W : H2Space (refA ν (y.β s))),
          FilteredField D ω φS φA ψS ψA (toX2 (refA ν (y.β s)) Vu Vv) b k cS cA qS qA d χS χA R W →
        ∀ (Qc B : ℝ) (Wu Wv DWu DWv : ℝ → ℂ),
          Qc = ‖qS‖ + ‖qA‖ → B = 1 + Qc / (P * Δ) + P * ‖d‖ / Δ →
          Wu = (fun x => (Vu x : ℂ) - (qS * ouRep D.ha χS.1 x + qA * ouRep D.ha χA.1 x) +
            d * (refFaU ν (y.β s) x : ℂ)) →
          Wv = (fun x => (Vv x : ℂ) - (qS * ouRep D.ha χS.2 x + qA * ouRep D.ha χA.2 x) +
            d * (refFaV ν (y.β s) x : ℂ)) →
          DWu = (fun x : ℝ => -((x : ℂ) * deriv Wu x)) → DWv = (fun x : ℝ => -((x : ℂ) * deriv Wv x)) →
          -- the pointwise field, its class, and the exact dilation
          W = toX2 (refA ν (y.β s)) Vu Vv - (qS • χS + qA • χA) +
            d • refColAt ν (y.β s) (refA ν (y.β s)) ∧
          ((W.1 : ℝ → ℂ) =ᵐ[ouMeasure a] Wu ∧ (W.2 : ℝ → ℂ) =ᵐ[ouMeasure a] Wv) ∧
          (∀ x, 0 < x → DifferentiableAt ℝ Wu x ∧ DifferentiableAt ℝ Wv x) ∧
          (∀ x, 0 ≤ x →
            DWu x = ((Dyn.dilOp Vu x : ℝ) : ℂ) - (qS * -((x : ℂ) * ouRepD D.ha χS.1 x) +
              qA * -((x : ℂ) * ouRepD D.ha χA.1 x)) + d * ((Dyn.dilOp (refFaU ν (y.β s)) x : ℝ) : ℂ) ∧
            DWv x = ((Dyn.dilOp Vv x : ℝ) : ℂ) - (qS * -((x : ℂ) * ouRepD D.ha χS.2 x) +
              qA * -((x : ℂ) * ouRepD D.ha χA.2 x)) + d * ((Dyn.dilOp (refFaV ν (y.β s)) x : ℝ) : ℂ)) ∧
          -- `(filteredprepv6:transfer)`, `(filteredprepv6:transfermoments)`, `(…:transferenvelope)`
          prepFnNorm a P H Jsp Kp (fun x => ‖DWu x‖ / (P * Δ)) (fun x => ‖DWv x‖ / (P * Δ)) ≤
            N.eval a * B ∧
          (∀ (q : ℕ) (r : ℝ), r ≤ q →
            IntegrableOn (fun x => (((1 + x) ^ r * (‖DWu x‖ / (P * Δ))) ^ 2 +
              ((1 + x) ^ r * (‖DWv x‖ / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
            x2Norm a (fun x => (1 + x) ^ r * (‖DWu x‖ / (P * Δ)))
              (fun x => (1 + x) ^ r * (‖DWv x‖ / (P * Δ))) ≤ (Nq q).eval a * B / √P) ∧
          (∀ x, 0 ≤ x → ‖DWu x‖ / (P * Δ) + ‖DWv x‖ / (P * Δ) ≤ N.eval a * B * (1 + x) ^ 4) ∧
          -- `(filteredprepv6:reserve)`, `(…:valueenvelope)`, `(…:observation)`
          (IntegrableOn (fun x => ‖Wu x‖ ^ 2 * gwHalf a x) (Ioi 0) ∧
            IntegrableOn (fun x => ‖Wv x‖ ^ 2 * gwHalf a x) (Ioi 0) ∧
            √(xTildeNorm a (fun x => ‖Wu x‖) ^ 2 + xTildeNorm a (fun x => ‖Wv x‖) ^ 2) ≤
              N.eval a * (P * Δ + Qc + P * ‖d‖)) ∧
          (∀ x, 0 ≤ x → ‖Wu x‖ + ‖Wv x‖ ≤ N.eval a * (P * Δ + Qc + P * ‖d‖) * (1 + x) ^ 2) ∧
          (IntegrableOn (fun x => (√(profEvalE ν (y.β s) x) * ‖Wu x‖) ^ 2 * gw a x) (Ioi 0) ∧
            y0FnNorm a P M (profEvalE ν (y.β s)) (fun x => ‖Wu x‖) (fun x => ‖Wv x‖) ≤
              y0FnNorm a P M (profEvalE ν (y.β s)) Vu Vv + N.eval a * Qc / P +
                N.eval a * P * ‖d‖) ∧
          (IntegrableOn (fun x => ‖DWu x‖ * gwNu a ν x) (Ioi 0) ∧
            IntegrableOn (fun x => ‖DWu x‖ ^ 2 * gwNu a ν x) (Ioi 0)) ∧
          -- the sufficient budgets, `(filteredprepv6:filterednatural)`
          ∀ Nb Nd : ℝ, 0 ≤ Nb → 0 ≤ Nd → ‖b‖ ≤ Nb * Δ → ‖d‖ ≤ Nd * Δ / P →
            prepFnNorm a P H Jsp Kp (fun x => ‖DWu x‖ / (P * Δ)) (fun x => ‖DWv x‖ / (P * Δ)) ≤
              N.eval a * (1 + Nb + Nd) ∧
            B ≤ N.eval a * (1 + Nb + Nd) ∧
            √(xTildeNorm a (fun x => ‖Wu x‖) ^ 2 + xTildeNorm a (fun x => ‖Wv x‖) ^ 2) ≤
              N.eval a * (1 + Nb + Nd) * (P * Δ) ∧
            xNuMass a ν (fun x => ‖DWu x‖) ≤ N.eval a * (1 + Nb + Nd) * (μ * (P * Δ)) ∧
            xNuNorm a ν (fun x => ‖DWu x‖) ≤ N.eval a * (1 + Nb + Nd) * (√μ * (P * Δ)) ∧
            y0FnNorm a P M (profEvalE ν (y.β s)) (fun x => ‖Wu x‖) (fun x => ‖Wv x‖) ≤
              y0FnNorm a P M (profEvalE ν (y.β s)) Vu Vv + N.eval a * (1 + Nb + Nd) * Δ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Kc₀, h1⟩ := raw_colBound_chart hν1 hν2 hρ hp Q hH hJsp hJf hχ
  obtain ⟨Kp₀, h2⟩ := colBound_family hν1 hν2 hlam hω H Jsp M (by linarith) (by linarith)
  obtain ⟨C₂, n₂, hC₂, β₁, h3⟩ := central_rows_family hν1 hν2 hlam
  obtain ⟨β₂, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₃, hμs⟩ := FimiTwo.mu_sqrt_small hνI (C := 1) (ε := 1) zero_le_one one_pos 0
  obtain ⟨β₄, h4⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₅, h5⟩ := faRegional_at (H := 0) (K := 900) le_rfl (by norm_num)
  refine ⟨Kc₀, Kp₀, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp hKp2 => ?_⟩
  obtain ⟨N₀, Nq₀, β₆, hβ₆, h6⟩ := h1 Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp
  obtain ⟨C, n, Cq, hC1, hCq, β₇, h7⟩ := h2 Kp hKp2
  obtain ⟨pc, hpc⟩ := exists_posPoly_ge C n
  have hpq := fun q => exists_posPoly_ge (Cq q) n
  choose pq hpq using hpq
  obtain ⟨pr, hpr⟩ := exists_posPoly_ge C₂ n₂
  obtain ⟨X, hX⟩ : ∃ X : PosPoly, X = (((N₀.add pc).add (Nq₀ 0)).add (pq 0)).add
    (PosPoly.const 1 one_pos) := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ := posPoly_mul_le X X
  obtain ⟨X3, hX3⟩ := posPoly_mul_le X2 ((PosPoly.const 1 one_pos).add pr)
  obtain ⟨N, hN⟩ := posPoly_scale_le 10 (by norm_num) 0 X3
  have hNq := fun q : ℕ => posPoly_scale_le 2 (by norm_num) 0 ((Nq₀ q).add (pq q))
  choose Nq hNq using hNq
  refine ⟨N, Nq, max β₆ (max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₇))),
    lt_of_lt_of_le hβ₆ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ HR s hs D φS φA ψS ψA HP a P μ Δ Vu Vv ea eP eμ eΔ eu ev
    b k cS cA qS qA d χS χA R W HF Qc B Wu Wv DWu DWv eQ eB eWu eWv eDu eDv
  simp only [max_le_iff] at hβ
  obtain ⟨hb6, ⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5, hb7⟩ := hβ
  have hmono := beta_mono HR.ctx (by linarith) (fun t ht => (HR.gauge t ht).2.2.1)
  have hβs := hmono s hs
  have F0 := hC (y.β s) (hb2.trans hβs) ν hνI
  have ha5 : 50000 ≤ a := by rw [ea]; exact F0.ha
  have hPb : 10 ^ 8 ≤ P := by rw [eP]; exact F0.hPb
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hμ0 : 0 < μ := by rw [eμ]; exact F0.hmu
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hμ1 : μ ≤ 1 := by
    have h8 := hμs (y.β s) (hb3.trans hβs)
    rw [pow_zero, one_mul, one_mul, ← eP, ← eμ] at h8
    have h9 := mul_le_mul_of_nonneg_left hsP1 hμ0.le
    linarith
  obtain ⟨-, hΔ0, -, hcut, hdiff, -, -, hcolV⟩ := h6 F₀ T₀ F T τmax y s₀ s₁ hb6 HR s hs a P μ Δ Vu Vv
    ea eP eμ eΔ eu ev
  have hS0 : 0 < P * Δ := mul_pos hP0 hΔ0
  -- the polynomials at `a`
  obtain ⟨x, hx⟩ : ∃ x, x = X.eval a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = pr.eval a := ⟨_, rfl⟩
  have e0 := N₀.eval_nonneg ha0
  have e1 := pc.eval_nonneg ha0
  have e2 := (Nq₀ 0).eval_nonneg ha0
  have e3 := (pq 0).eval_nonneg ha0
  have hxe : x = N₀.eval a + pc.eval a + (Nq₀ 0).eval a + (pq 0).eval a + 1 := by
    rw [hx, hX]; simp only [PosPoly.eval_add, PosPoly.eval_const]
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact pr.eval_nonneg ha0
  have hxx : x ≤ x * x := le_mul_of_one_le_left hx0 hx1
  have hNx : 10 * (x * x * (1 + r)) ≤ N.eval a := by
    have k1 := hX2 a ha1
    have k2 := hX3 a ha1
    have k3 := hN a ha1
    rw [PosPoly.eval_add, PosPoly.eval_const, ← hr] at k2
    rw [pow_zero, mul_one] at k3
    rw [← hx] at k1
    have k4 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ 1 + r)
    linarith
  have hxr : x * x ≤ x * x * (1 + r) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hN10 : 10 * x ≤ N.eval a := by linarith
  have hN0 : 0 ≤ N.eval a := by linarith
  -- the columns
  have hβ7 := hb7.trans hβs
  obtain ⟨cF, cχ⟩ := h7 (y.β s) hβ7 D P (C * refA ν (y.β s) ^ n) μ eP rfl eμ
  obtain ⟨dS, -, colS⟩ := cχ _ φS HP.eigS (Or.inl ⟨rfl, HP.normS⟩) cS χS (by rw [HF.hcS, eP])
    HF.hχS
  obtain ⟨dA, -, colA⟩ := cχ _ φA HP.eigA (Or.inr ⟨rfl, HP.normA⟩) cA χA (by rw [HF.hcA, eP])
    HF.hχA
  obtain ⟨hFdom, hFrep, -⟩ := h4 (y.β s) (hb4.trans hβs) ν hνI D.ha
  obtain ⟨dF, -, -, -, -⟩ := refFa_deriv (h5 (y.β s) (hb5.trans hβs) ν hν1 hν2)
  subst ea
  obtain ⟨a, haeq⟩ : ∃ a, a = refA ν (y.β s) := ⟨_, rfl⟩
  have hCx : C * refA ν (y.β s) ^ n ≤ x := by
    have := hpc _ ha0; linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun q => (Nq₀ q).eval (refA ν (y.β s)) +
    (pq q).eval (refA ν (y.β s)) := ⟨_, rfl⟩
  have hz1 : ∀ q, (Nq₀ q).eval (refA ν (y.β s)) ≤ z q := fun q => by
    rw [hz]; exact le_add_of_nonneg_right ((pq q).eval_nonneg ha0)
  have hz2 : ∀ q, Cq q * refA ν (y.β s) ^ n ≤ z q := fun q => by
    rw [hz]
    exact (hpq q _ ha0).trans (le_add_of_nonneg_left ((Nq₀ q).eval_nonneg ha0))
  have hz0 : ∀ q, 0 ≤ z q := fun q => ((Nq₀ q).eval_nonneg ha0).trans (hz1 q)
  have hz0x : z 0 ≤ x := by rw [hz]; beta_reduce; linarith
  have cV := (hcolV M).mono (Av' := x * (P * Δ)) (At' := x * (P * Δ)) (Ad' := x * (P * Δ))
    (Am' := x * (μ * (P * Δ))) (An' := x * (√μ * (P * Δ))) (Aq' := fun q => z q / √P * (P * Δ))
    hP0.le (mul_le_mul_of_nonneg_right (by linarith) hS0.le) le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
    (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (fun q => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hz1 q) hsP0.le) hS0.le)
  have cχm : ∀ {yu yv du dv : ℝ → ℂ}, ColBound (refA ν (y.β s)) P ν H Jsp Kp M (profEvalE ν (y.β s))
      (C * refA ν (y.β s) ^ n) (C * refA ν (y.β s) ^ n / P) (C * refA ν (y.β s) ^ n / P)
      (C * refA ν (y.β s) ^ n) (C * refA ν (y.β s) ^ n) (C * refA ν (y.β s) ^ n * μ)
      (C * refA ν (y.β s) ^ n * √μ) (fun q => Cq q * refA ν (y.β s) ^ n / √P) yu yv du dv →
      ColBound (refA ν (y.β s)) P ν H Jsp Kp M (profEvalE ν (y.β s)) x (x / P) (x / P) x x (x * μ)
        (x * √μ) (fun q => z q / √P) yu yv du dv := fun hc =>
    hc.mono hP0.le hCx (div_le_div_of_nonneg_right hCx hP0.le)
      (div_le_div_of_nonneg_right hCx hP0.le) hCx hCx (mul_le_mul_of_nonneg_right hCx hμ0.le)
      (mul_le_mul_of_nonneg_right hCx (Real.sqrt_nonneg _))
      (fun q => div_le_div_of_nonneg_right (hz2 q) hsP0.le)
  have cFm := cF.mono (Av' := x * P) (As' := x * P) (Af' := x * P) (At' := x * P) (Ad' := x * P ^ 2)
    (Am' := x * (μ * P)) (An' := x * (√μ * (P * √P))) (Aq' := fun q => z q * P) hP0.le
    (mul_le_mul_of_nonneg_right hCx hP0.le) (mul_le_mul_of_nonneg_right hCx hP0.le)
    (mul_le_mul_of_nonneg_right hCx hP0.le) (mul_le_mul_of_nonneg_right hCx hP0.le)
    (mul_le_mul_of_nonneg_right hCx (by positivity)) (mul_le_mul_of_nonneg_right hCx (by positivity))
    (mul_le_mul_of_nonneg_right hCx (by positivity))
    (fun q => mul_le_mul_of_nonneg_right (hz2 q) hP0.le)
  obtain ⟨v1, v2, v3, -, -, -, -⟩ := (hcolV M).real_norms ha0
  -- the derivative of `W`
  have hder : ∀ x : ℝ, 0 < x →
      HasDerivAt Wu (((deriv Vu x : ℝ) : ℂ) - (qS * ouRepD D.ha χS.1 x + qA * ouRepD D.ha χA.1 x) +
        d * (refFaU1 ν (y.β s) x : ℂ)) x ∧
      HasDerivAt Wv (((deriv Vv x : ℝ) : ℂ) - (qS * ouRepD D.ha χS.2 x + qA * ouRepD D.ha χA.2 x) +
        d * (refFaV1 ν (y.β s) x : ℂ)) x := by
    intro x hx
    obtain ⟨s1, s2⟩ := Submodule.mem_prod.mp dS
    obtain ⟨t1, t2⟩ := Submodule.mem_prod.mp dA
    obtain ⟨d1, d2⟩ := hdiff x hx.le
    rw [eWu, eWv]
    exact ⟨(d1.hasDerivAt.ofReal_comp.sub
        ((((ouRep_domain D.ha ⟨_, s1⟩).2.2.1 x hx).const_mul qS).add
          (((ouRep_domain D.ha ⟨_, t1⟩).2.2.1 x hx).const_mul qA))).add
        (((dF x hx).1.ofReal_comp).const_mul d),
      (d2.hasDerivAt.ofReal_comp.sub
        ((((ouRep_domain D.ha ⟨_, s2⟩).2.2.1 x hx).const_mul qS).add
          (((ouRep_domain D.ha ⟨_, t2⟩).2.2.1 x hx).const_mul qA))).add
        (((dF x hx).2.ofReal_comp).const_mul d)⟩
  have hD0 : ∀ x : ℝ, 0 ≤ x →
      DWu x = ((Dyn.dilOp Vu x : ℝ) : ℂ) - (qS * -((x : ℂ) * ouRepD D.ha χS.1 x) +
        qA * -((x : ℂ) * ouRepD D.ha χA.1 x)) + d * -((x : ℂ) * (refFaU1 ν (y.β s) x : ℂ)) ∧
      DWv x = ((Dyn.dilOp Vv x : ℝ) : ℂ) - (qS * -((x : ℂ) * ouRepD D.ha χS.2 x) +
        qA * -((x : ℂ) * ouRepD D.ha χA.2 x)) + d * -((x : ℂ) * (refFaV1 ν (y.β s) x : ℂ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h0 | h0
    · rw [← h0, eDu, eDv]
      unfold Dyn.dilOp
      simp
    · obtain ⟨g1, g2⟩ := hder x h0
      rw [eDu, eDv]
      beta_reduce
      rw [g1.deriv, g2.deriv]
      unfold Dyn.dilOp
      push_cast
      constructor <;> ring
  have hDF : ∀ x : ℝ, 0 ≤ x → ((Dyn.dilOp (refFaU ν (y.β s)) x : ℝ) : ℂ) =
      -((x : ℂ) * (refFaU1 ν (y.β s) x : ℂ)) ∧
      ((Dyn.dilOp (refFaV ν (y.β s)) x : ℝ) : ℂ) = -((x : ℂ) * (refFaV1 ν (y.β s) x : ℂ)) := by
    intro x hx
    unfold Dyn.dilOp
    rcases eq_or_lt_of_le hx with h0 | h0
    · rw [← h0]; simp
    · rw [(dF x h0).1.deriv, (dF x h0).2.deriv]
      push_cast
      exact ⟨rfl, rfl⟩
  obtain ⟨hrep, colW⟩ := filtered_colBound HF v1 v2 cV dS dA (cχm colS) (cχm colA) cFm hFrep hFdom
    (Wu := Wu) (Wv := Wv) (dWu := DWu) (dWv := DWv) (fun x _ => by rw [eWu]) (fun x _ => by rw [eWv])
    (fun x hx => (hD0 x hx).1) (fun x hx => (hD0 x hx).2)
  rw [← eQ] at colW
  have hQ0 : 0 ≤ Qc := by rw [eQ]; positivity
  have hd0 := norm_nonneg d
  have hB0 : 1 ≤ B := by
    rw [eB]
    have h8 : 0 ≤ Qc / (P * Δ) := by positivity
    have h9 : 0 ≤ P * ‖d‖ / Δ := by positivity
    linarith
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := filtered_fixed (x := x) (y := z) (e := ‖d‖) (Vu := Vu)
    (Vv := Vv) hP1 hcut hμ0.le hΔ0 hx0 hz0 hQ0 hd0 eB colW
  have hA0 : 0 ≤ P * Δ + Qc + P * ‖d‖ := by positivity
  have g1 : (2 * z 0 + 3 * x) * B ≤ N.eval (refA ν (y.β s)) * B :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨HF.identity, hrep, fun x hx => ⟨(hder x hx).1.differentiableAt,
    (hder x hx).2.differentiableAt⟩, fun x hx => ?_, f1.trans g1, fun q r hr => ⟨(f2 q r hr).1, ?_⟩,
    fun x hx => ?_, ⟨f4.1, f4.2.1, ?_⟩, fun x hx => ?_, ⟨f6.1, ?_⟩, ⟨f7.1, f8⟩, ?_⟩
  · rw [(hDF x hx).1, (hDF x hx).2]; exact hD0 x hx
  · refine (f2 q r hr).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (by linarith)) hsP0.le)
    have := hNq q _ ha1
    rw [pow_zero, mul_one, PosPoly.eval_add] at this
    rw [hz]; exact this
  · refine (f3 x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith))
      (by positivity))
    linarith
  · exact f4.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hA0)
  · exact (f5 x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA0)
      (by positivity))
  · refine f6.2.trans ?_
    have k1 : 2 * x * Qc / P ≤ N.eval (refA ν (y.β s)) * Qc / P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hQ0) hP0.le
    have k2 : 2 * x * P * ‖d‖ ≤ N.eval (refA ν (y.β s)) * P * ‖d‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0.le) hd0
    linarith
  -- the budgets
  intro Nb Nd hNb hNd hb hd
  obtain ⟨-, -, hrows⟩ := h3 (y.β s) (hb1.trans hβs) D
  obtain ⟨-, -, nS, nA, pS, pA⟩ := hrows φS φA ψS ψA HP
  have hmod := modal_budget_fixed (V := toX2 (refA ν (y.β s)) Vu Vv) (b := b) nS nA pS pA
  rw [← HF.hqS, ← HF.hqA, ← eQ, ← eμ, ← eP] at hmod
  have hCr : C₂ * refA ν (y.β s) ^ n₂ ≤ r := by rw [hr]; exact hpr _ ha0
  have hV : ‖toX2 (refA ν (y.β s)) Vu Vv‖ ≤ x * (P * Δ) :=
    v3.trans (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
  have hbP : μ * P * ‖b‖ ≤ Nb * (P * Δ) := by
    have k1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ μ * P)
    have k2 := mul_le_mul_of_nonneg_right hμ1 (by positivity : 0 ≤ P * (Nb * Δ))
    linarith
  have hQb : Qc ≤ 2 * r * (x + Nb) * (P * Δ) := by
    refine hmod.trans ?_
    have k1 : ‖toX2 (refA ν (y.β s)) Vu Vv‖ + μ * P * ‖b‖ ≤ (x + Nb) * (P * Δ) := by linarith
    have k2 := mul_le_mul (mul_le_mul_of_nonneg_left hCr (by norm_num : (0 : ℝ) ≤ 2)) k1
      (by positivity) (by linarith)
    linarith
  have hdP : P * ‖d‖ ≤ Nd * Δ := by
    rw [le_div_iff₀ hP0] at hd; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + Nb + Nd := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by linarith
  have hBb : B ≤ 2 * (x * (1 + r)) * t := by
    have k1 : Qc / (P * Δ) ≤ 2 * r * (x + Nb) := by rw [div_le_iff₀ hS0]; exact hQb
    have k2 : P * ‖d‖ / Δ ≤ Nd := by rw [div_le_iff₀ hΔ0]; exact hdP
    have k3 : 2 * r * (x + Nb) ≤ 2 * r * x * (1 + Nb) := by
      have : 0 ≤ r * Nb * (x - 1) := by
        have : 0 ≤ x - 1 := by linarith
        positivity
      linarith
    have k4 : 2 * (x * (1 + r)) * t = 2 * x * (1 + r) * (1 + Nb) + 2 * x * (1 + r) * Nd := by
      rw [ht]; ring
    have k5 : 1 ≤ 2 * x * (1 + Nb) := by
      have : 0 ≤ x * Nb := by positivity
      linarith
    have k6 : Nd ≤ 2 * x * (1 + r) * Nd := by
      refine le_mul_of_one_le_left hNd ?_
      have : 0 ≤ x * r := by positivity
      linarith
    rw [eB, k4]
    linarith
  rw [← ht]
  have hB00 : 0 ≤ B := by linarith
  have kN : ∀ {c : ℝ}, 0 ≤ c → c ≤ 5 → c * x * B ≤ N.eval (refA ν (y.β s)) * t := by
    intro c hc0 hc
    have k1 := mul_le_mul_of_nonneg_left hBb (by positivity : 0 ≤ c * x)
    have k2 : c * (x * x * (1 + r) * t) ≤ 5 * (x * x * (1 + r) * t) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have k3 := mul_le_mul_of_nonneg_right hNx (by linarith : 0 ≤ t)
    linarith
  have hBS := budget_eq (P := P) (Δ := Δ) (Qc := Qc) (e := ‖d‖) hP0 hΔ0
  rw [← eB] at hBS
  have hPe : P * ‖d‖ ≤ P ^ 2 * ‖d‖ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hP1 (by norm_num)) hd0
  refine ⟨f1.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 * z 0 + 3 * x ≤ 5 * x)
      hB00) (kN (by norm_num) le_rfl)), ?_, f4.2.2.trans ?_, f7.2.trans ?_, f9.trans ?_,
      f6.2.trans ?_⟩
  · have k1 := kN (c := 1) zero_le_one (by norm_num)
    have k2 : B ≤ x * B := le_mul_of_one_le_left hB00 hx1
    linarith
  · have k1 : 2 * x * (P * Δ + Qc + P * ‖d‖) ≤ 2 * x * ((P * Δ) * B) :=
      mul_le_mul_of_nonneg_left (by rw [hBS]; linarith) (by positivity)
    have k2 := mul_le_mul_of_nonneg_right (kN (c := 2) (by norm_num) (by norm_num)) hS0.le
    linarith
  · have k2 := mul_le_mul_of_nonneg_right (kN (c := 1) zero_le_one (by norm_num))
      (by positivity : 0 ≤ μ * (P * Δ))
    linarith
  · have k2 := mul_le_mul_of_nonneg_right (kN (c := 1) zero_le_one (by norm_num))
      (by positivity : 0 ≤ √μ * (P * Δ))
    linarith
  · have k1 : 2 * x * Qc / P ≤ 2 * x * (2 * r * (x + Nb)) * Δ := by
      rw [div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_left hQb (by positivity : 0 ≤ 2 * x)
      linarith
    have k2 : 2 * x * P * ‖d‖ ≤ 2 * x * Nd * Δ := by
      have := mul_le_mul_of_nonneg_left hdP (by positivity : 0 ≤ 2 * x)
      linarith
    have k3 : (2 * x * (2 * r * (x + Nb)) + 2 * x * Nd) * Δ ≤ N.eval (refA ν (y.β s)) * t * Δ := by
      refine mul_le_mul_of_nonneg_right ?_ hΔ0.le
      have k4 := mul_le_mul_of_nonneg_right hNx (by linarith : 0 ≤ t)
      have k5 : 2 * x * (2 * r * (x + Nb)) + 2 * x * Nd ≤ 4 * (x * x * (1 + r) * t) := by
        have a1 : 0 ≤ x * r * Nb * (x - 1) := by
          have : 0 ≤ x - 1 := by linarith
          positivity
        have a2 : 0 ≤ (x * x - x) * Nd := mul_nonneg (by linarith) hNd
        have a3 : 0 ≤ x * x * r * Nd := by positivity
        have a4 : 0 ≤ x * x * (1 + Nb) := by positivity
        have a5 : 0 ≤ x * x * Nd := by positivity
        rw [ht]
        have e : 4 * (x * x * (1 + r) * (1 + Nb + Nd)) = 4 * (x * x * (1 + Nb)) +
          4 * (x * x * Nd) + 4 * (x * x * r) + 4 * (x * x * r * Nb) + 4 * (x * x * r * Nd) := by ring
        rw [e]
        linarith
      have k6 : 0 ≤ x * x * (1 + r) * t := by positivity
      linarith
    linarith

/-! ### Transfer to nearby profiles -/

/-- The unbundled prepared bound from the prepared norm of a function with a polynomial envelope. -/
lemma preparedBound_of_prepFnNorm {a P H J K N B : ℝ} {gu gv : ℝ → ℝ} (hP : 0 < P)
    (hcut : 0 ≤ cutPoint K P) (hJ : 4 ≤ J) (hB : 0 ≤ B)
    (henv : ∀ x, 0 ≤ x → |gu x| + |gv x| ≤ B * (1 + x) ^ 4)
    (hint : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0))
    (h : prepFnNorm a P H J K gu gv ≤ N) : PreparedBound a P innerC0 H J K N gu gv := by
  have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP _
  have hS0 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨t, _, ht⟩ => ht ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hT0 : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := hcut.trans ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  have h' : √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) +
      sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
        Ici (1 + (K * Real.log P - innerC0) / P)) ≤ N := h
  have hI0 : 0 ≤ √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := by positivity
  have hT1 := mul_nonneg hPH.le hT0
  refine ⟨hint, by linarith, fun x hx => ?_, fun x hx0 hx => ?_⟩
  · have hbdd : BddAbove ((fun x => |gu x| + |gv x|) '' Icc 0 3) := by
      refine ⟨B * 256, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      refine (henv t ht.1).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2] : 1 + t ≤ 4) 4
      norm_num at this; exact this
    have h1 := le_csSup hbdd ⟨x, hx, rfl⟩
    have h2 : √(gu x ^ 2 + gv x ^ 2) ≤ |gu x| + |gv x| := by
      rw [Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
      have : 0 ≤ 2 * |gu x| * |gv x| := by positivity
      linarith
    beta_reduce at h1
    linarith
  · have h1 := tail_of_prepFnNorm hP hcut hJ hB (fun t ht =>
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (henv t ht)) h x hx
    have hJ0 : 0 < (1 + x) ^ J := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.rpow_neg (by linarith)]
    rw [Real.rpow_neg hP.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ P ^ H * ((1 + x) ^ J)⁻¹)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    field_simp

/-- A real power of `1 + a` below a positive polynomial. -/
lemma exists_posPoly_rpow (C m : ℝ) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → C * (1 + a) ^ m ≤ N.eval a := by
  refine ⟨PosPoly.oneAddPow (max C 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) ⌈m⌉₊,
    fun a ha => ?_⟩
  rw [PosPoly.eval_oneAddPow]
  have h1 : (1 + a) ^ m ≤ (1 + a) ^ ⌈m⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil m)
  have h0 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  exact mul_le_mul (le_max_left _ _) h1 (Real.rpow_nonneg (by linarith) _) h0

/-- **The filtered source `g_t = DW(t)/(P_tΔ_t)`** of a chart trajectory at time `t`, by the absolute
values of its components: `W` is the projected and filtered field `(filteredprepv6:definitions)` built
from `V = χ(λx)Z(t)`, the central modes of a realization of `𝓛_{β(t)}`, a phase `b` and a filter
variable `k`, with the budgets `|b| ≤ N_bΔ`, `|d| ≤ N_dΔ/P` for the defect `d = b − k − Σc_iq_i`. -/
def IsFilteredSource (ν : ℝ) (ρ : ℕ) (Q : RawParams) (χ ω : ℝ → ℝ) (lamS lamA : ℝ → ℝ)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (t Nb Nd : ℝ) (gu gv : ℝ → ℝ) : Prop :=
  ∃ (D : ProfileCoupledData ν (y.β t) (refA ν (y.β t)))
    (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν (y.β t)) →L[ℂ] ℂ)
    (b k cS cA qS qA d : ℂ) (χS χA R W : H2Space (refA ν (y.β t))) (Wu Wv : ℝ → ℂ),
    CentralPair D (lamS (y.β t)) (lamA (y.β t)) φS φA ψS ψA ∧
    FilteredField D ω φS φA ψS ψA
      (toX2 (refA ν (y.β t)) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))
      b k cS cA qS qA d χS χA R W ∧
    ‖b‖ ≤ Nb * Q.Δ ν ρ (y.state t) ∧ ‖d‖ ≤ Nd * Q.Δ ν ρ (y.state t) / Dyn.refP ν (y.β t) ∧
    Wu = (fun x => ((y.state t).cutVu ν ρ χ F x : ℂ) -
      (qS * ouRep D.ha χS.1 x + qA * ouRep D.ha χA.1 x) + d * (refFaU ν (y.β t) x : ℂ)) ∧
    Wv = (fun x => ((y.state t).cutVv ν ρ χ T x : ℂ) -
      (qS * ouRep D.ha χS.2 x + qA * ouRep D.ha χA.2 x) + d * (refFaV ν (y.β t) x : ℂ)) ∧
    gu = (fun x : ℝ => ‖-((x : ℂ) * deriv Wu x)‖ / (Dyn.refP ν (y.β t) * Q.Δ ν ρ (y.state t))) ∧
    gv = (fun x : ℝ => ‖-((x : ℂ) * deriv Wv x)‖ / (Dyn.refP ν (y.β t) * Q.Δ ν ρ (y.state t)))

set_option maxHeartbeats 2000000 in
/-- **Corollary `filteredprepv6:nearby` (Nearby transfer of the unchanged filtered source)** along the
chart of the physical solution, for the constructed family. Under the hypotheses of
`filteredprepv6_theorem_chart` let `g_t = DW(t)/(P_tΔ_t)` with the sufficient coefficient budgets
`|b| ≤ N_b(a_t)Δ_t`, `|d| ≤ N_d(a_t)Δ_t/P_t`. For every large profile `β'` with `|a' − a_t| ≤ 1` and
`R₀⁻¹ ≤ P'/P_t ≤ R₀`, and every output hot cut `K_o ≥ 4R₀(K_p + |c₀| + 1)`, the unchanged function `g_t`
satisfies `‖g_t‖_{𝒢'^{H,J,K_o}} ≤ N(a')`, `‖(1 + x)^qg_t‖_{X'²} ≤ N_q(a')/√P'` for every real `q ≥ 0`, and
for every `A > 0` its Gaussian tail beyond a fixed radius `R_A` is at most `N_A(a')P'^{−A}`. -/
theorem filteredprepv6_nearby_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {lamS lamA : ℝ → ℝ} (hlam : CentralEigenvalues ν lamS lamA)
    {ω : ℝ → ℝ} (hω : IsPinWeight ω) (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp)
    (hJf : H ≤ Q.Jf) {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) (Nb Nd : PosPoly) {R₀ : ℝ}
    (hR₀ : 1 ≤ R₀) :
    ∃ Kc₀ Kp₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp → Kp₀ ≤ Kp →
      ∀ Ko : ℝ, 4 * R₀ * (Kp + |innerC0| + 1) ≤ Ko →
      ∃ (N : PosPoly) (Nq : ℝ → PosPoly) (RA : ℝ → ℝ) (NA : ℝ → PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ t ∈ Icc s₀ s₁, ∀ gu gv : ℝ → ℝ,
          IsFilteredSource ν ρ Q χ ω lamS lamA F T y t (Nb.eval (refA ν (y.β t)))
            (Nd.eval (refA ν (y.β t))) gu gv →
          ∀ β' ≥ βstar, |refA ν β' - refA ν (y.β t)| ≤ 1 →
            R₀⁻¹ ≤ Dyn.refP ν β' / Dyn.refP ν (y.β t) →
            Dyn.refP ν β' / Dyn.refP ν (y.β t) ≤ R₀ →
            prepFnNorm (refA ν β') (Dyn.refP ν β') H Jsp Ko gu gv ≤ N.eval (refA ν β') ∧
            (∀ q : ℝ, 0 ≤ q →
              IntegrableOn (fun x => (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) *
                gw (refA ν β') x) (Ioi 0) ∧
              x2Norm (refA ν β') (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
                (Nq q).eval (refA ν β') / √(Dyn.refP ν β')) ∧
            ∀ A : ℝ, 0 < A → 0 < RA A ∧
              √(∫ x in Ioi (RA A), (gu x ^ 2 + gv x ^ 2) * gw (refA ν β') x) ≤
                (NA A).eval (refA ν β') * Dyn.refP ν β' ^ (-A) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Kc₀, Kp₀, h1⟩ := filteredprepv6_theorem_chart hν1 hν2 hρ hp hlam hω Q hH hJsp hJf hχ 0
  obtain ⟨β₂, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨Kc₀, Kp₀, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp hKp2 Ko hKo => ?_⟩
  obtain ⟨N₁, Nq₁, β₁, hβ₁, h2⟩ := h1 Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp hKp2
  have hpe : 1 < pExp ρ := one_lt_pExp (by have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
                                           linarith)
  have hKp0 : 1 ≤ Kp := by linarith
  -- one polynomial for the norm and the envelope at time `t`
  obtain ⟨N₂, hN₂⟩ := posPoly_mul_le N₁ (((PosPoly.const 1 one_pos).add Nb).add Nd)
  obtain ⟨N₃, hN₃⟩ := posPoly_mul_le N₁ N₂
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ∑ k ∈ Finset.range ((N₂.add N₃).deg + 1), (N₂.add N₃).coeff k :=
    ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; exact posPoly_sum_nonneg _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = ((N₂.add N₃).deg : ℝ) := ⟨_, rfl⟩
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; exact Nat.cast_nonneg _
  have hKb : ∀ a : ℝ, 1 ≤ a → N₂.eval a ≤ K₀ * (1 + a) ^ m₀ ∧ N₃.eval a ≤ K₀ * (1 + a) ^ m₀ := by
    intro a ha
    have h3 := posPoly_eval_le (N₂.add N₃) ha
    rw [← hK₀] at h3
    have h4 : a ^ (N₂.add N₃).deg ≤ (1 + a) ^ m₀ := by
      rw [hm₀, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have h5 := mul_le_mul_of_nonneg_left h4 hK₀0
    have e2 := N₂.eval_nonneg (a := a) (by linarith)
    have e3 := N₃.eval_nonneg (a := a) (by linarith)
    rw [PosPoly.eval_add] at h3
    constructor <;> linarith
  -- the transfer lemma for every `(q, A)`
  have htr := fun q A : ℝ =>
    prepared_transfer_of_prepared (R := R₀) (c₀ := innerC0) (H := H) (J := Jsp) (Kin := Kp)
      (Kout := Ko) (q₀ := 4) (q := |q|) (A := |A|) (K₀ := K₀) (m₀ := m₀) (cP := 4) hR₀ (by linarith)
      (by linarith) hKo (by norm_num) (abs_nonneg q) (abs_nonneg A) hK₀0 hm₀0 (by norm_num)
  choose Cf mf hCf hmf hmain using htr
  have hpol := fun q A : ℝ => exists_posPoly_rpow (Cf q A) (mf q A)
  choose Np hNp using hpol
  refine ⟨(((Np 0 0).add (Np 0 0)).add (Np 0 0)).add (Np 0 0),
    fun q => (PosPoly.const 1 one_pos).add (Np q 0), fun A => transferRadius 0 |A|,
    fun A => (PosPoly.const 1 one_pos).add (Np 0 A), max β₁ (max β₂ (max (Real.exp 1) R₀)),
    lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ HR t ht gu gv hsrc β' hβ' hda hr1 hr2
  simp only [ge_iff_le, max_le_iff] at hβ hβ'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hβ
  obtain ⟨-, hb2', hb3', hb4'⟩ := hβ'
  have hmono := beta_mono HR.ctx (by linarith) (fun t ht => (HR.gauge t ht).2.2.1) t ht
  -- scales of both profiles
  have scale : ∀ β : ℝ, β₂ ≤ β → Real.exp 1 ≤ β → R₀ ≤ β → 1 ≤ refA ν β ∧ 1 ≤ Dyn.refP ν β ∧
      max 1 (Real.log R₀) ≤ Real.log (Dyn.refP ν β) := by
    intro β h3 h4 h5
    have F0 := hC β h3 ν hνI
    have ha5 : 50000 ≤ refA ν β := F0.ha
    have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
    have he := Real.exp_pos 1
    refine ⟨by linarith, ?_, max_le ?_ ?_⟩
    · have := Real.add_one_le_exp (1 : ℝ); linarith
    · rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    · exact Real.log_le_log (by linarith) (h5.trans hPβ)
  obtain ⟨as1, Ps1, ls1⟩ := scale β' hb2' hb3' hb4'
  obtain ⟨at1, Pt1, lt1⟩ := scale (y.β t) (hb2.trans hmono) (hb3.trans hmono) (hb4.trans hmono)
  have Ps0 : 0 < Dyn.refP ν β' := by linarith
  have Pt0 : 0 < Dyn.refP ν (y.β t) := by linarith
  have hsPs : 0 < √(Dyn.refP ν β') := Real.sqrt_pos.mpr Ps0
  have hr3 : Dyn.refP ν (y.β t) / Dyn.refP ν β' ≤ R₀ := by
    rw [← inv_div]; exact inv_le_of_inv_le₀ (by linarith) hr1
  -- the source at time `t`
  obtain ⟨D, φS, φA, ψS, ψA, b, k, cS, cA, qS, qA, d, χS, χA, R, W, Wu, Wv, HP, HF, hb, hd, eWu, eWv,
    egu, egv⟩ := hsrc
  obtain ⟨-, -, -, -, f1, f2, f3, -, -, -, -, f4⟩ := h2 F₀ T₀ F T τmax y s₀ s₁ hb1 HR t ht D φS φA ψS ψA
    HP _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl b k cS cA qS qA d χS χA R W HF _ _ Wu Wv _ _ rfl rfl eWu eWv
    rfl rfl
  have ha0 : 0 ≤ refA ν (y.β t) := by linarith
  obtain ⟨g1, g2, -⟩ := f4 _ _ (Nb.eval_nonneg ha0) (Nd.eval_nonneg ha0) hb hd
  have eD : (y.state t).β = y.β t := rfl
  have k1 := hN₂ _ at1
  rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const] at k1
  have k2 := hN₃ _ at1
  obtain ⟨k3, k4⟩ := hKb _ at1
  have n1 := N₁.eval_nonneg ha0
  have n2 := N₂.eval_nonneg ha0
  have hBig0 : 0 ≤ K₀ * (1 + refA ν (y.β t)) ^ m₀ := n2.trans k3
  have hprep : prepFnNorm (refA ν (y.β t)) (Dyn.refP ν (y.β t)) H Jsp Kp gu gv ≤
      K₀ * (1 + refA ν (y.β t)) ^ m₀ := by
    rw [egu, egv]; exact g1.trans (k1.trans k3)
  have hgu0 : ∀ x, 0 ≤ x → |gu x| + |gv x| = gu x + gv x := by
    have hΔ0 : 0 ≤ Q.Δ ν ρ (y.state t) := by
      have h5 : 0 < y.β t := by linarith [Real.exp_pos 1, hb3.trans hmono]
      exact mul_nonneg (Q.M₀.eval_nonneg ha0) (Real.rpow_nonneg h5.le _)
    intro x _
    have h5 : 0 ≤ gu x := by rw [egu]; positivity
    have h6 : 0 ≤ gv x := by rw [egv]; positivity
    rw [abs_of_nonneg h5, abs_of_nonneg h6]
  have henv : ∀ x, 0 ≤ x → |gu x| + |gv x| ≤ K₀ * (1 + refA ν (y.β t)) ^ m₀ * (1 + x) ^ 4 := by
    intro x hx
    rw [hgu0 x hx, egu, egv]
    refine (f3 x hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h5 := mul_le_mul_of_nonneg_left (g2.trans k1) n1
    linarith
  have hint : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw (refA ν (y.β t)) x) (Ioi 0) := by
    have := (f2 0 0 (by norm_num)).1
    simp only [Real.rpow_zero, one_mul] at this
    rw [egu, egv]; exact this
  have hcut : 0 ≤ cutPoint Kp (Dyn.refP ν (y.β t)) := by
    have hlog : 1 ≤ Real.log (Dyn.refP ν (y.β t)) := (le_max_left _ _).trans lt1
    have h7 : 1 * 1 ≤ Kp * Real.log (Dyn.refP ν (y.β t)) :=
      mul_le_mul hKp0 hlog zero_le_one (by linarith)
    have h8 := innerC0_bounds.2
    unfold cutPoint
    have h9 : 0 ≤ (Kp * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t) :=
      div_nonneg (by linarith) Pt0.le
    linarith
  have hPB := preparedBound_of_prepFnNorm Pt0 hcut hJsp hBig0 henv hint hprep
  have henv' : ∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤
      K₀ * (1 + refA ν (y.β t)) ^ m₀ * (1 + x) ^ (4 : ℝ) := by
    intro x hx
    have h5 : √(gu x ^ 2 + gv x ^ 2) ≤ |gu x| + |gv x| := by
      rw [Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
      have : 0 ≤ 2 * |gu x| * |gv x| := by positivity
      linarith
    have e : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [e]; exact h5.trans (henv x hx)
  have mgu : Measurable gu := by
    rw [egu]
    exact ((Complex.measurable_ofReal.mul (measurable_deriv Wu)).neg.norm).div_const _
  have mgv : Measurable gv := by
    rw [egv]
    exact ((Complex.measurable_ofReal.mul (measurable_deriv Wv)).neg.norm).div_const _
  have hall := fun q A : ℝ => hmain q A as1 hda Ps1 Pt0 hr2 hr3 ls1 lt1 (Pstar_bounds as1).2 mgu mgv
    hPB henv'
  have hsq1 : ∀ {X : ℝ}, 0 ≤ X → √X ≤ 1 + X := by
    intro X hX
    rw [Real.sqrt_le_left (by linarith)]
    have : 0 ≤ X ^ 2 := sq_nonneg X
    have e : (1 + X) ^ 2 = 1 + 2 * X + X ^ 2 := by ring
    linarith
  have hKnn : ∀ q A : ℝ, 0 ≤ Cf q A * (1 + refA ν β') ^ mf q A := fun q A =>
    mul_nonneg (hCf q A) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, fun q hq => ?_, fun A hA => ⟨?_, ?_⟩⟩
  · -- the prepared norm
    obtain ⟨⟨-, p1, p2, p3⟩, -⟩ := hall 0 0
    have hPH : 0 < Dyn.refP ν β' ^ H := Real.rpow_pos_of_pos Ps0 _
    obtain ⟨X, hX⟩ : ∃ X, X = Cf 0 0 * (1 + refA ν β') ^ mf 0 0 := ⟨_, rfl⟩
    rw [← hX] at p1 p2 p3
    have hX0 : 0 ≤ X := by rw [hX]; exact hKnn 0 0
    have hcut' : 0 ≤ cutPoint Ko (Dyn.refP ν β') := by
      have hlog : 1 ≤ Real.log (Dyn.refP ν β') := (le_max_left _ _).trans ls1
      have hKo1 : 1 ≤ Ko := by
        refine le_trans ?_ hKo
        have h7 : 1 ≤ Kp + |innerC0| + 1 := by linarith [abs_nonneg innerC0]
        have h8 := mul_le_mul (by linarith : (1 : ℝ) ≤ 4 * R₀) h7 zero_le_one (by linarith)
        linarith
      have h7 : 1 * 1 ≤ Ko * Real.log (Dyn.refP ν β') :=
        mul_le_mul hKo1 hlog zero_le_one (by linarith)
      have h8 := innerC0_bounds.2
      unfold cutPoint
      have h9 : 0 ≤ (Ko * Real.log (Dyn.refP ν β') - innerC0) / Dyn.refP ν β' :=
        div_nonneg (by linarith) Ps0.le
      linarith
    have h5 := prepNorm_le (a := refA ν β') (P := Dyn.refP ν β') (H := H) (J := Jsp) (Kc := Ko)
      (A := X / √(Dyn.refP ν β')) (S := 2 * X) (T := X / Dyn.refP ν β' ^ H) (gu := gu) (gv := gv)
      Ps0.le (by rw [le_div_iff₀' hsPs]; exact p1)
      (fun x hx => by
        have h6 := p2 x hx
        have h7 := (abs_le_vec (gu x) (gv x)).trans h6
        have h8 : |gv x| ≤ √(gu x ^ 2 + gv x ^ 2) := by
          rw [add_comm]; exact abs_le_vec (gv x) (gu x)
        linarith [h8.trans h6])
      (fun x hx => by
        have h6 := p3 x (hcut'.trans hx) hx
        rwa [le_div_iff₀' hPH])
    refine h5.trans ?_
    have e1 : √(Dyn.refP ν β') * (X / √(Dyn.refP ν β')) = X := by field_simp
    have e2 : Dyn.refP ν β' ^ H * (X / Dyn.refP ν β' ^ H) = X := by field_simp
    have h6 := hNp 0 0 _ as1
    rw [← hX] at h6
    rw [e1, e2]
    simp only [PosPoly.eval_add]
    linarith
  · -- the moments
    obtain ⟨-, p1, p2, -⟩ := hall q 0
    rw [abs_of_nonneg hq] at p1 p2
    have hpt : ∀ x ∈ Ioi (0 : ℝ), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (refA ν β') x =
        (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) * gw (refA ν β') x := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      have e : (1 + x) ^ (2 * q) = ((1 + x) ^ q) ^ 2 := by
        rw [← Real.rpow_natCast ((1 + x) ^ q) 2, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      rw [e]; ring
    refine ⟨p1.congr_fun hpt measurableSet_Ioi, ?_⟩
    unfold x2Norm
    rw [← setIntegral_congr_fun measurableSet_Ioi hpt]
    refine (Real.sqrt_le_sqrt p2).trans ?_
    rw [Real.sqrt_mul (hKnn q 0), Real.rpow_neg_one, Real.sqrt_inv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hsPs.le
    have h6 := hNp q 0 _ as1
    rw [PosPoly.eval_add, PosPoly.eval_const]
    linarith [hsq1 (hKnn q 0)]
  · have := three_le_transferRadius 0 |A|
    linarith
  · -- the remote tail
    obtain ⟨-, -, -, p1⟩ := hall 0 A
    simp only [abs_zero, mul_zero, Real.rpow_zero, one_mul] at p1
    rw [abs_of_pos hA] at p1
    beta_reduce
    rw [abs_of_pos hA]
    refine (Real.sqrt_le_sqrt p1).trans ?_
    have e : Dyn.refP ν β' ^ (-(2 * A)) = (Dyn.refP ν β' ^ (-A)) ^ 2 := by
      rw [← Real.rpow_natCast (Dyn.refP ν β' ^ (-A)) 2, ← Real.rpow_mul Ps0.le]
      congr 1; push_cast; ring
    rw [Real.sqrt_mul (hKnn 0 A), e, Real.sqrt_sq (Real.rpow_nonneg Ps0.le _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg Ps0.le _)
    have h6 := hNp 0 A _ as1
    rw [PosPoly.eval_add, PosPoly.eval_const]
    linarith [hsq1 (hKnn 0 A)]

end ThermoBlowup.CentralCol
