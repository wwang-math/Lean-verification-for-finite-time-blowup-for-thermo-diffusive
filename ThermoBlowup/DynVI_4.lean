import ThermoBlowup.DynStmtR3
import ThermoBlowup.DynVI_1
import ThermoBlowup.HotTempGradient
import ThermoBlowup.HotFuelGradient
import ThermoBlowup.CutResidual
import ThermoBlowup.ProfileH6
import ThermoBlowup.FaFamily
import ThermoBlowup.HotFlatFamily

/-!
# Round 11 Track EVI — File 4 (`#20`: Theorem `cutresv6:small`)

Proves **#20 Theorem `cutresv6:small`** (paper lines 24969–25060) directly from the physical
classical solution and snapshot lemmas, with **zero cross-track hypotheses** and **zero `Need.*`
assumptions**:

* Physical-coordinate local parabolic gradient estimates (`HotTempGradient.region_local_gradient`
  and `HotFuelGradient.region_local_gradient_nu`, with zero drift `A ≡ 0`) on the fixed physical
  box `[y.τ s₀, y.τ s] × [C.R / 2, 4 * C.R]` give `|∂_x Z_u| + |∂_x Z_v| ≤ exp (C B)` on the
  annulus `[Ξ, 2 Ξ]`.
* `CutResidual.interpolated_temperature` controls the interpolated temperature
  `Θ + (y_h + χ v)/q = (1 - χ) T_ref + χ T ∈ [0, max 2 C_cap · Θ]` on `[Ξ, 2 Ξ]`, bounding both
  raw and cutoff reaction nonlinearities by `exp (C B)`.
* `profile_H6`, `Fa_family`, `AsmFacts.f_envelope`, and `hot_flat_reference_family` bound the far
  reference terms `(1 - χ) (...)` on `x ≥ Ξ`.
* Since `cutResU'` and `cutResV'` vanish identically on `(0, Ξ)`, splitting
  `gwHalf a x ≤ exp (-a Ξ² / 8) * gw (1 / 4) x` on `x ≥ Ξ` yields
  `x2Norm a Iu Iv ≤ √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) ≤ exp (Cj B - cj a Ξ²)`,
  and `CutResidual.annulus_smallness` concludes `≤ P ^ (-H)`.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.Dyn.VI

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. Repaired statement of `#20` (`cutresv6_small_statement''`) -/

/-- Repaired statement of **#20 Theorem `cutresv6:small`** (paper line 24969):
adds the two regularity/initial-gradient hypotheses required by the paper's proof
(paper L25008 citing Theorem `hottempgradv5:theorem` and Lemma `hottempgradv5:localheat`):
1. the far initial temperature derivative `(hottempgradv5:initialfar)` (paper L23606) on
   `[Ξ(s₀) / 2, 4 Ξ(s₀)]`, and
2. joint continuity of `dSpace F` and `dSpace T` up to `τ = 0` (`Ico 0 τmax ×ˢ univ`),
   needed by `HotTempGradient.region_local_gradient` / `HotFuelGradient.region_local_gradient_nu`
   when `y.τ s₀ = 0`. -/
def cutresv6_small_statement'' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar CF S0 Ccap H : ℝ) (j : ℕ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap → 0 < H →
    ∃ (Cj cj βstar : ℝ), 0 < Cj ∧ 0 < cj ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        ContinuousOn (Function.uncurry (dSpace F)) (Ico 0 τmax ×ˢ univ) →
        ContinuousOn (Function.uncurry (dSpace T)) (Ico 0 τmax ×ˢ univ) →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh := cutPoint C.Kh P
          (∀ x ∈ stripSet P C.M,
            |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
          (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
            -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
          let ys₀ := y.state s₀
          let a₀ := ys₀.a ν
          let P₀ := ys₀.P ν
          let μ₀ := ys₀.mu ν
          let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
          gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
          gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ≥ cutPoint C.Kh ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Ngi.eval ((y.state s₀).a ν) * y.β s₀ *
              ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
        (∀ x ∈ Icc ((y.state s₀).Xi ρ C.R / 2) (4 * (y.state s₀).Xi ρ C.R),
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ngi.eval ((y.state s₀).a ν) * Nδ.eval ((y.state s₀).a ν) *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + x) ^ (3 / 2 : ℝ)) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Xi := ys.Xi ρ C.R
          let Iu := fun x => (1 + x) ^ j * y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x
          let Iv := fun x => (1 + x) ^ j * y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x
          IntegrableOn (fun x => Iu x ^ 2 * gwHalf a x) (Ioi 0) ∧
          IntegrableOn (fun x => Iv x ^ 2 * gwHalf a x) (Ioi 0) ∧
          √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) ∧
          x2Norm a Iu Iv ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) ∧
          Real.exp (Cj * B - cj * a * Xi ^ 2) ≤ P ^ (-H)

/-! ### 2. Chart parameter monotonicity & algebraic identities -/

/-- Exact identities `ys.Theta ρ ^ ρ = ys.B ρ` and `ys.q * ys.Theta ρ = ρ * ys.B ρ` for `ρ ≥ 2`. -/
private lemma chartState_Theta_B_identities {ρ : ℕ} (hρ : 2 ≤ ρ) {ys : ChartState}
    (hβ : 0 < ys.β) (hK : 0 < ys.K) :
    0 < ys.Theta ρ ∧
    ys.Theta ρ ^ ρ = ys.B ρ ∧
    ys.q * ys.Theta ρ = (ρ : ℝ) * ys.B ρ := by
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ1]
  have hρsub : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith only [hρ1]
  have hbase : 0 < ys.β / ((ρ : ℝ) * ys.K) := div_pos hβ (mul_pos hρ0 hK)
  have hΘpos : 0 < ys.Theta ρ := Real.rpow_pos_of_pos hbase _
  have hpow : ys.Theta ρ ^ ρ = ys.B ρ := by
    unfold ChartState.Theta ChartState.B chartB pExp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    congr 1; ring
  have hqΘ : ys.q * ys.Theta ρ = (ρ : ℝ) * ys.B ρ := by
    unfold ChartState.q ChartState.Theta ChartState.B chartB pExp
    have heq : ys.β / ys.K = (ρ : ℝ) * (ys.β / ((ρ : ℝ) * ys.K)) := by
      field_simp [hρ0.ne', hK.ne']
    rw [heq, mul_assoc, ← Real.rpow_one_add' hbase.le (by positivity)]
    congr 2
    field_simp [hρsub.ne']; ring
  exact ⟨hΘpos, hpow, hqΘ⟩

/-- Monotonicity of `y.β`, antitonicity of `y.K`, and hence monotonicity of `Theta` and `B`
along `ChartCtx` + `ChartGaugeH1'`. -/
private lemma chart_mono_Theta_B {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hρ : 2 ≤ ρ)
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hG : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁)
    (hμ_nn : ∀ t ∈ Icc s₀ s₁, 0 ≤ refMu ν (y.β t)) :
    MonotoneOn y.β (Icc s₀ s₁) ∧
    AntitoneOn y.K (Icc s₀ s₁) ∧
    (∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s,
      y.β t ≤ y.β s ∧ y.K s ≤ y.K t ∧
      (y.state t).Theta ρ ≤ (y.state s).Theta ρ ∧
      (y.state t).B ρ ≤ (y.state s).B ρ) := by
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hctx.cont_β
      (fun t ht => (hctx.deriv_β t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hctx.deriv_β t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hd.deriv]
    unfold ChartState.phiBeta
    have hβ0 : 0 ≤ (y.state t).β := by
      change 0 ≤ y.β t; linarith only [hctx.β_gt_one t (Ioo_subset_Icc_self ht)]
    exact mul_nonneg hβ0 (hG t (Ioo_subset_Icc_self ht)).2.2.1
  have hK_anti : AntitoneOn y.K (Icc s₀ s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s₁) hctx.cont_K
      (fun t ht => (hctx.deriv_K t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt y.K ((y.state t).phiK ν) t :=
      (hctx.deriv_K t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hd.deriv]
    unfold ChartState.phiK ChartState.A ChartState.mu
    change -(Real.exp (2 * y.h t) * refMu ν (y.β t) * y.K t) ≤ 0
    have h1 : 0 ≤ Real.exp (2 * y.h t) * refMu ν (y.β t) * y.K t :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hμ_nn t (Ioo_subset_Icc_self ht)))
        (hctx.K_pos t (Ioo_subset_Icc_self ht)).le
    linarith only [h1]
  refine ⟨hβ_mono, hK_anti, fun s hs t ht => ?_⟩
  have ht_cc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
  have hβ_le : y.β t ≤ y.β s := hβ_mono ht_cc hs ht.2
  have hK_le : y.K s ≤ y.K t := hK_anti ht_cc hs ht.2
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ1]
  have hρsub : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith only [hρ1]
  have hbase_le : y.β t / ((ρ : ℝ) * y.K t) ≤ y.β s / ((ρ : ℝ) * y.K s) := by
    calc y.β t / ((ρ : ℝ) * y.K t)
        ≤ y.β s / ((ρ : ℝ) * y.K t) :=
          div_le_div_of_nonneg_right hβ_le (mul_pos hρ0 (hctx.K_pos t ht_cc)).le
      _ ≤ y.β s / ((ρ : ℝ) * y.K s) :=
          div_le_div_of_nonneg_left (by linarith only [hctx.β_gt_one s hs])
            (mul_pos hρ0 (hctx.K_pos s hs)) (mul_le_mul_of_nonneg_left hK_le hρ0.le)
  have hbase_nn : 0 ≤ y.β t / ((ρ : ℝ) * y.K t) :=
    div_nonneg (by linarith only [hctx.β_gt_one t ht_cc]) (mul_pos hρ0 (hctx.K_pos t ht_cc)).le
  refine ⟨hβ_le, hK_le, ?_, ?_⟩
  · unfold ChartState.Theta
    exact Real.rpow_le_rpow hbase_nn hbase_le (by positivity)
  · unfold ChartState.B chartB pExp
    exact Real.rpow_le_rpow hbase_nn hbase_le (by positivity)

/-! ### 3. Cutoff derivative bounds & vanishing inside `(0, Ξ)` -/

/-- Global uniform bounds on `|deriv χ|` and `|deriv (deriv χ)|`, plus exact vanishing of
`deriv χ` and `deriv (deriv χ)` on `(-R, R)` and `{|X| > 2R}`. -/
private lemma isPhysCutoff_deriv_props {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    (∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ ∀ X : ℝ, |deriv χ X| ≤ M1 ∧ |deriv (deriv χ) X| ≤ M2) ∧
    (∀ X : ℝ, |X| < R → χ X = 1 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0) ∧
    (∀ X : ℝ, 2 * R < |X| → χ X = 0 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0) := by
  have hinner : ∀ X : ℝ, |X| < R → χ X = 1 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X hX
    have hev : χ =ᶠ[𝓝 X] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {Y : ℝ | |Y| < R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hX] with Y hY using hχ.2.2.2.1 Y hY.le
    have hev' : deriv χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {Y : ℝ | |Y| < R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hX] with Y hY
      have hYev : χ =ᶠ[𝓝 Y] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hY] with Z hZ using hχ.2.2.2.1 Z hZ.le
      rw [hYev.deriv_eq, deriv_const]
    exact ⟨hχ.2.2.2.1 X hX.le, by rw [hev.deriv_eq, deriv_const], by rw [hev'.deriv_eq, deriv_const]⟩
  have houter : ∀ X : ℝ, 2 * R < |X| → χ X = 0 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X hX
    have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {Y : ℝ | 2 * R < |Y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hX] with Y hY using hχ.2.2.2.2 Y hY.le
    have hev' : deriv χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {Y : ℝ | 2 * R < |Y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hX] with Y hY
      have hYev : χ =ᶠ[𝓝 Y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hY] with Z hZ using hχ.2.2.2.2 Z hZ.le
      rw [hYev.deriv_eq, deriv_const]
    exact ⟨hχ.2.2.2.2 X hX.le, by rw [hev.deriv_eq, deriv_const], by rw [hev'.deriv_eq, deriv_const]⟩
  refine ⟨?_, hinner, houter⟩
  have hc1 : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
  have hχ2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞) χ := hχ.1.of_le (by simp)
  have hχ1_c1 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ2).2.2
  have hc2 : Continuous (deriv (deriv χ)) := hχ1_c1.continuous_deriv le_rfl
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -(3 * R)) (b := 3 * R)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -(3 * R)) (b := 3 * R)).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max M1 0, max M2 0, le_max_right _ _, le_max_right _ _, fun X => ?_⟩
  by_cases hX : |X| ≤ 3 * R
  · have hm : X ∈ Icc (-(3 * R)) (3 * R) := abs_le.mp hX
    exact ⟨le_trans (by simpa [Real.norm_eq_abs] using hM1 X hm) (le_max_left _ _),
      le_trans (by simpa [Real.norm_eq_abs] using hM2 X hm) (le_max_left _ _)⟩
  · push Not at hX
    have h2 : 2 * R < |X| := by linarith only [hX, hR]
    obtain ⟨_, h1, h2'⟩ := houter X h2
    rw [h1, h2', abs_zero]; exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- On `(0, Ξ(s))`, both `cutResU'` and `cutResV'` vanish identically. -/
private lemma cutRes_eq_zero_of_lt_Xi {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {I : Set ℝ} {s x : ℝ}
    (hR : 0 < R) (hχ : IsPhysCutoff R χ) (hx0 : 0 ≤ x) (hx : x < (y.state s).Xi ρ R) :
    y.cutResU' ν ρ χ F T I s x = 0 ∧ y.cutResV' ν ρ χ F T I s x = 0 := by
  have hlam : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hX : |(y.state s).lam ρ * x| < R := by
    rw [abs_of_nonneg (mul_nonneg hlam.le hx0)]
    unfold ChartState.Xi at hx
    exact (lt_div_iff₀' hlam).mp hx
  obtain ⟨h1, h2, h3⟩ := (isPhysCutoff_deriv_props hR hχ).2.1 _ hX
  have hVu : (y.state s).cutVu ν ρ χ F x = (y.state s).rawZu ν ρ F x := by
    unfold ChartState.cutVu; rw [h1, one_mul]
  have hVv : (y.state s).cutVv ν ρ χ T x = (y.state s).rawZv ν ρ T x := by
    unfold ChartState.cutVv; rw [h1, one_mul]
  constructor
  · unfold ChartTraj.cutResU' nonlinExpOnlyU lawRemLhU
    dsimp only; rw [h1, h2, h3, hVu, hVv]; ring
  · unfold ChartTraj.cutResV' nonlinExpOnlyV lawRemLhV
    dsimp only; rw [h1, h2, h3, hVu, hVv]; ring

/-! ### 4. Physical-coordinate local parabolic gradient estimate on `[C.R, 2 * C.R]` -/

set_option maxHeartbeats 1600000 in
/-- Physical-coordinate gradient estimate on the fixed annulus `X ∈ [C.R, 2 * C.R]` via
`HotTempGradient.region_local_gradient` (for `T`) and `HotFuelGradient.region_local_gradient_nu`
(for `F`), with zero drift `A ≡ 0` and fixed radius `r := C.R / 16`. -/
private lemma annulus_physical_gradients :
    ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ {ν : ℝ} {ρ : ℕ} {R : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ s₁ s : ℝ} {MF MT Hm L0F L0T : ℝ},
        1 / 2 ≤ ν → ν < 1 → 0 < R →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        ContinuousOn (Function.uncurry (dSpace F)) (Ico 0 τmax ×ˢ univ) →
        ContinuousOn (Function.uncurry (dSpace T)) (Ico 0 τmax ×ˢ univ) →
        s ∈ Icc s₀ s₁ →
        0 ≤ Hm → 0 ≤ L0F → 0 ≤ L0T →
        (∀ t ∈ Icc s₀ s, ∀ X ∈ Icc (R / 2) (4 * R),
          |F (y.τ t) X| ≤ MF ∧ |T (y.τ t) X| ≤ MT ∧
          |F (y.τ t) X * expPow ρ (T (y.τ t) X)| ≤ Hm) →
        (∀ X ∈ Icc (R / 2) (4 * R),
          |deriv (F (y.τ s₀)) X| ≤ L0F ∧ |deriv (T (y.τ s₀)) X| ≤ L0T) →
        ∀ X ∈ Icc R (2 * R),
          |deriv (F (y.τ s)) X| ≤ Cg * (MF / (R / 16) + (R / 16) * Hm + L0F) / √ν ∧
          |deriv (T (y.τ s)) X| ≤ Cg * (MT / (R / 16) + (R / 16) * Hm + L0T) := by
  obtain ⟨CT, hCT1, hlocT⟩ := region_local_gradient
  obtain ⟨CF', hCF1, hlocF⟩ := region_local_gradient_nu
  refine ⟨max CT CF', le_trans hCT1 (le_max_left _ _), ?_⟩
  intro ν ρ R F₀ T₀ F T τmax y s₀ s₁ s MF MT Hm L0F L0T hν1 hν2 hR hctx hF₀ hT₀ hdFc hdTc
    hs hHm hL0F hL0T hbox hinit X hX
  have hν0 : 0 < ν := by linarith only [hν1]
  have hsqrt_pos : 0 < √ν := Real.sqrt_pos.mpr hν0
  set τ₀ := y.τ s₀
  set τ₁ := y.τ s₁
  set τs := y.τ s
  set r := R / 16
  have hr : 0 < r := by positivity
  have hτ_mono := hctx.strictMonoOn_τ
  have hτ0_le_τs : τ₀ ≤ τs := hτ_mono.monotoneOn ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hs hs.1
  have hτs_le_τ1 : τs ≤ τ₁ := hτ_mono.monotoneOn hs ⟨hctx.s₀_lt_s₁.le, le_rfl⟩ hs.2
  have hτ0_nn : 0 ≤ τ₀ := (hctx.τ_mem s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).1
  have hτ1_lt : τ₁ < τmax := (hctx.τ_mem s₁ ⟨hctx.s₀_lt_s₁.le, le_rfl⟩).2
  have hIcc_sub : Icc τ₀ τ₁ ⊆ Ico 0 τmax := fun τ hτ => ⟨hτ0_nn.trans hτ.1, lt_of_le_of_lt hτ.2 hτ1_lt⟩
  have hIoc_sub : Ioc τ₀ τ₁ ⊆ Ioo 0 τmax := fun τ hτ => ⟨lt_of_le_of_lt hτ0_nn hτ.1, lt_of_le_of_lt hτ.2 hτ1_lt⟩
  have hIoo_sub : Ioo τ₀ τ₁ ⊆ Ioo 0 τmax := fun τ hτ => hIoc_sub ⟨hτ.1, hτ.2.le⟩
  -- Every `τ ∈ [τ₀, τs]` lies in `y.τ '' [s₀, s]` by IVT
  have hτ_surj : ∀ τ ∈ Icc τ₀ τs, ∃ t ∈ Icc s₀ s, y.τ t = τ := fun τ hτ => by
    have hsub := intermediate_value_Icc hs.1 (hctx.cont_τ.mono (Icc_subset_Icc_right hs.2))
    exact hsub hτ
  -- `F (y.τ t)` and `T (y.τ t)` are `C¹` at `t = s₀` and `t = s`
  have hFT_c1 : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ 1 (F (y.τ t)) ∧ ContDiff ℝ 1 (T (y.τ t)) := by
    intro t ht
    rcases eq_or_lt_of_le (hctx.τ_mem t ht).1 with h0 | hpos
    · rw [← h0]
      have hFeq : F 0 = F₀ := funext hctx.sol.initial_F
      have hTeq : T 0 = T₀ := funext hctx.sol.initial_T
      rw [hFeq, hTeq]; exact ⟨hF₀, hT₀⟩
    · have hmem : y.τ t ∈ Ioo 0 τmax := ⟨hpos, (hctx.τ_mem t ht).2⟩
      exact ⟨(hctx.sol.contDiffSpace_F _ hmem).of_le (by norm_num),
        (hctx.sol.contDiffSpace_T _ hmem).of_le (by norm_num)⟩
  have hF_s0_d : ∀ Y : ℝ, HasDerivAt (F τ₀) (deriv (F τ₀) Y) Y := fun Y =>
    ((hFT_c1 s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).1.differentiable one_ne_zero Y).hasDerivAt
  have hT_s0_d : ∀ Y : ℝ, HasDerivAt (T τ₀) (deriv (T τ₀) Y) Y := fun Y =>
    ((hFT_c1 s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).2.differentiable one_ne_zero Y).hasDerivAt
  have hF_s_d : HasDerivAt (F τs) (deriv (F τs) X) X :=
    ((hFT_c1 s hs).1.differentiable one_ne_zero X).hasDerivAt
  have hT_s_d : HasDerivAt (T τs) (deriv (T τs) X) X :=
    ((hFT_c1 s hs).2.differentiable one_ne_zero X).hasDerivAt
  have hX_box : ∀ Y ∈ Icc (X - 4 * r) (X + 4 * r), Y ∈ Icc (R / 2) (4 * R) := fun Y hY =>
    ⟨by unfold r at hY; linarith only [hY.1, hX.1, hR],
     by unfold r at hY; linarith only [hY.2, hX.2, hR]⟩
  have hH_cont : ContinuousOn (Function.uncurry fun τ Y => F τ Y * expPow ρ (T τ Y))
      {p : ℝ × ℝ | p.1 ∈ Ioo τ₀ τ₁ ∧ R / 2 < p.2 ∧ p.2 < 4 * R} := by
    have hsub : {p : ℝ × ℝ | p.1 ∈ Ioo τ₀ τ₁ ∧ R / 2 < p.2 ∧ p.2 < 4 * R} ⊆ Ico 0 τmax ×ˢ univ :=
      fun p hp => ⟨hIcc_sub (Ioo_subset_Icc_self hp.1), mem_univ _⟩
    have hFc := hctx.sol.cont_F.mono hsub
    have hTc := hctx.sol.cont_T.mono hsub
    have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (Function.uncurry T p ^ ρ))
        {p : ℝ × ℝ | p.1 ∈ Ioo τ₀ τ₁ ∧ R / 2 < p.2 ∧ p.2 < 4 * R} :=
      Real.continuous_exp.comp_continuousOn (hTc.pow ρ)
    exact hFc.mul hexp
  constructor
  · have hbF := hlocF (ν := ν) (s₀ := τ₀) (s₁ := τ₁) (s := τs) (x := X) (r := r)
      (M := MF) (Hm := Hm) (L₀ := L0F) (lo := fun _ => R / 2) (hi := fun _ => 4 * R)
      (A := fun _ => 0) (v := F) (H := fun τ Y => -(F τ Y * expPow ρ (T τ Y)))
      hν0 hν2.le
      (hctx.sol.cont_F.mono fun p hp => ⟨hIcc_sub hp.1, mem_univ _⟩)
      (fun τ hτ => (hctx.sol.contDiffSpace_F τ (hIoc_sub hτ)).contDiffOn)
      (hdFc.mono fun p hp => ⟨hIcc_sub hp.1, mem_univ _⟩)
      (fun τ hτ Y _ => (hctx.sol.diffTime_F τ (hIoo_sub hτ) Y).hasDerivAt)
      (hctx.sol.contDeriv_F.1.mono fun p hp => ⟨hIoo_sub hp.1, mem_univ _⟩)
      hH_cont.neg
      (fun τ hτ Y _ => by rw [hctx.sol.pde_F τ (hIoo_sub hτ) Y]; ring)
      continuous_const ⟨hτ0_le_τs, hτs_le_τ1⟩ hr
      (fun _ _ _ => ⟨by unfold r; linarith only [hX.1, hR], by unfold r; linarith only [hX.2, hR]⟩)
      (fun _ _ _ => ⟨by simp; positivity, by simp⟩)
      (fun τ hτ _ Y hY => by
        obtain ⟨t, ht, rfl⟩ := hτ_surj τ hτ
        exact (hbox t ht Y (hX_box Y hY)).1)
      hHm
      (fun τ hτ0 _ hτs Y hY => by
        obtain ⟨t, ht, rfl⟩ := hτ_surj τ ⟨hτ0.le, hτs.le⟩
        rw [abs_neg]
        exact (hbox t ht Y (hX_box Y (Ioo_subset_Icc_self hY))).2.2)
      hL0F
      (fun _ Y hY => ⟨hF_s0_d Y, (hinit Y (hX_box Y (Ioo_subset_Icc_self hY))).1⟩)
      hF_s_d
    have hnn : 0 ≤ MF / r + r * Hm + L0F := by
      have hMF0 : 0 ≤ MF := le_trans (abs_nonneg _) (hbox s ⟨hs.1, le_rfl⟩ X ⟨by linarith only [hX.1, hR], by linarith only [hX.2, hR]⟩).1
      positivity
    exact hbF.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right CT CF') hnn) hsqrt_pos.le)
  · have hbT := hlocT (s₀ := τ₀) (s₁ := τ₁) (s := τs) (x := X) (r := r)
      (M := MT) (Hm := Hm) (L₀ := L0T) (lo := fun _ => R / 2) (hi := fun _ => 4 * R)
      (A := fun _ => 0) (v := T) (H := fun τ Y => F τ Y * expPow ρ (T τ Y))
      (hctx.sol.cont_T.mono fun p hp => ⟨hIcc_sub hp.1, mem_univ _⟩)
      (fun τ hτ => (hctx.sol.contDiffSpace_T τ (hIoc_sub hτ)).contDiffOn)
      (hdTc.mono fun p hp => ⟨hIcc_sub hp.1, mem_univ _⟩)
      (fun τ hτ Y _ => (hctx.sol.diffTime_T τ (hIoo_sub hτ) Y).hasDerivAt)
      (hctx.sol.contDeriv_T.1.mono fun p hp => ⟨hIoo_sub hp.1, mem_univ _⟩)
      hH_cont
      (fun τ hτ Y _ => by rw [hctx.sol.pde_T τ (hIoo_sub hτ) Y]; ring)
      continuous_const ⟨hτ0_le_τs, hτs_le_τ1⟩ hr
      (fun _ _ _ => ⟨by unfold r; linarith only [hX.1, hR], by unfold r; linarith only [hX.2, hR]⟩)
      (fun _ _ _ => ⟨by simp, by simp⟩)
      (fun τ hτ _ Y hY => by
        obtain ⟨t, ht, rfl⟩ := hτ_surj τ hτ
        exact (hbox t ht Y (hX_box Y hY)).2.1)
      hHm
      (fun τ hτ0 _ hτs Y hY => by
        obtain ⟨t, ht, rfl⟩ := hτ_surj τ ⟨hτ0.le, hτs.le⟩
        exact (hbox t ht Y (hX_box Y (Ioo_subset_Icc_self hY))).2.2)
      hL0T
      (fun _ Y hY => ⟨hT_s0_d Y, (hinit Y (hX_box Y (Ioo_subset_Icc_self hY))).2⟩)
      hT_s_d
    have hnn : 0 ≤ MT / r + r * Hm + L0T := by
      have hMT0 : 0 ≤ MT := le_trans (abs_nonneg _) (hbox s ⟨hs.1, le_rfl⟩ X ⟨by linarith only [hX.1, hR], by linarith only [hX.2, hR]⟩).2.1
      positivity
    exact hbT.trans (mul_le_mul_of_nonneg_right (le_max_left CT CF') hnn)

/-! ### 5. Measurability of `refSdotU`, `refSdotV`, and `cutResU'`, `cutResV'` on `(0, ∞)` -/

/-- `refSdotU ν β` and `refSdotV ν β` are `AEStronglyMeasurable` on `Ioi 0` for all large `β`. -/
private lemma refSdot_aestronglyMeasurable {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁,
      AEStronglyMeasurable (refSdotU ν β₀) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (refSdotV ν β₀) (volume.restrict (Ioi 0)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βP, hP⟩ := profile_H6 canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max βP (max βZ βA), fun β₀ hβ₀ => ?_⟩
  have hβP : βP ≤ β₀ := le_trans (le_max_left _ _) hβ₀
  have hβZ : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have hFa : ∀ β ≥ β₀, AsmFacts canonK canonK' β ν (mZero canonK canonK' β ν) := fun β hβ => by
    obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
    exact hA β (hβA.trans hβ) ν hνI _ hy hy0
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  constructor
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) x => β₀ * ((1 / ((n : ℝ) + 1))⁻¹ *
        (asmF canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν (mZero canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν) x -
          asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x))) (fun n => ?_) ?_
    · have hc1 : ContinuousOn (fun x => asmF canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν
          (mZero canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν) x) (Ioi 0) :=
        fun x hx => ((hFa _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).ode x hx.le).1.continuousAt.continuousWithinAt
      have hc0 : ContinuousOn (fun x => asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) (Ioi 0) :=
        fun x hx => ((hFa β₀ le_rfl).ode x hx.le).1.continuousAt.continuousWithinAt
      exact (continuousOn_const.mul (continuousOn_const.mul (hc1.sub hc0))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨_, fd, _, _, hfd, _⟩ := hP β₀ hβP ν hνI x hx.le
      have heq : refSdotU ν β₀ x = β₀ * fd := by
        unfold refSdotU refDot profF
        simp only [abs_of_pos (mem_Ioi.mp hx)]; rw [hfd.deriv]
      rw [heq]
      refine ((hfd.tendsto_slope_zero.comp hseq).const_mul β₀).congr fun n => ?_
      simp only [Function.comp, smul_eq_mul]
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) x => β₀ * ((1 / ((n : ℝ) + 1))⁻¹ *
        (asmW canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν (mZero canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν) x -
          asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x))) (fun n => ?_) ?_
    · have hc1 : ContinuousOn (fun x => asmW canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν
          (mZero canonK canonK' (β₀ + 1 / ((n : ℝ) + 1)) ν) x) (Ioi 0) :=
        fun x hx => ((hFa _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).ode x hx.le).2.2.1.continuousAt.continuousWithinAt
      have hc0 : ContinuousOn (fun x => asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) (Ioi 0) :=
        fun x hx => ((hFa β₀ le_rfl).ode x hx.le).2.2.1.continuousAt.continuousWithinAt
      exact (continuousOn_const.mul (continuousOn_const.mul (hc1.sub hc0))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨wd, _, _, hwd, _⟩ := hP β₀ hβP ν hνI x hx.le
      have heq : refSdotV ν β₀ x = β₀ * wd := by
        unfold refSdotV refDot profW
        simp only [abs_of_pos (mem_Ioi.mp hx)]; rw [hwd.deriv]
      rw [heq]
      refine ((hwd.tendsto_slope_zero.comp hseq).const_mul β₀).congr fun n => ?_
      simp only [Function.comp, smul_eq_mul]

/-- `cutResU'` and `cutResV'` are `AEStronglyMeasurable` on `Ioi 0`. -/
private lemma cutRes_aestronglyMeasurable {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ}
    (hχ : IsPhysCutoff R χ)
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hF₀ : ContDiff ℝ 1 F₀) (hT₀ : ContDiff ℝ 1 T₀) (hs : s ∈ Icc s₀ s₁)
    (hode : ∀ ξ ≥ 0, PhysODE (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) ξ)
    (hmSU : AEStronglyMeasurable (refSdotU ν (y.β s)) (volume.restrict (Ioi 0)))
    (hmSV : AEStronglyMeasurable (refSdotV ν (y.β s)) (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (volume.restrict (Ioi 0)) ∧
    AEStronglyMeasurable (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) (volume.restrict (Ioi 0)) := by
  set ys := y.state s
  set β := y.β s
  set lam := ys.lam ρ
  have hy_eq : y.state s = ys := rfl
  have hβ_eq : y.β s = β := rfl
  have hysβ : ys.β = β := rfl
  -- `F (y.τ s)` and `T (y.τ s)` are `C¹` on `ℝ`
  have hFT_c1 : ContDiff ℝ 1 (F (y.τ s)) ∧ ContDiff ℝ 1 (T (y.τ s)) := by
    rcases eq_or_lt_of_le (hctx.τ_mem s hs).1 with h0 | hpos
    · rw [← h0, show F 0 = F₀ from funext hctx.sol.initial_F,
        show T 0 = T₀ from funext hctx.sol.initial_T]
      exact ⟨hF₀, hT₀⟩
    · have hm : y.τ s ∈ Ioo 0 τmax := ⟨hpos, (hctx.τ_mem s hs).2⟩
      exact ⟨(hctx.sol.contDiffSpace_F _ hm).of_le (by norm_num),
        (hctx.sol.contDiffSpace_T _ hm).of_le (by norm_num)⟩
  -- Continuity of `profF`, `profF'`, `profW`, `profW'` on `Ioi 0`
  have hpf_c : ContinuousOn (profF ν β) (Ioi 0) :=
    ContinuousOn.congr (fun x hx => (hode x (mem_Ioi.mp hx).le).1.continuousAt.continuousWithinAt)
      fun x hx => by unfold profF; rw [abs_of_pos (mem_Ioi.mp hx)]
  have hpf'_c : ContinuousOn (profF' ν β) (Ioi 0) :=
    ContinuousOn.congr (fun x hx => (hode x (mem_Ioi.mp hx).le).2.1.continuousAt.continuousWithinAt)
      fun x hx => by unfold profF'; simp [(mem_Ioi.mp hx).le]
  have hpw_c : ContinuousOn (profW ν β) (Ioi 0) :=
    ContinuousOn.congr (fun x hx => (hode x (mem_Ioi.mp hx).le).2.2.1.continuousAt.continuousWithinAt)
      fun x hx => by unfold profW; rw [abs_of_pos (mem_Ioi.mp hx)]
  have hpw'_c : ContinuousOn (profW' ν β) (Ioi 0) :=
    ContinuousOn.congr (fun x hx => (hode x (mem_Ioi.mp hx).le).2.2.2.continuousAt.continuousWithinAt)
      fun x hx => by unfold profW'; simp [(mem_Ioi.mp hx).le]
  have hchi_c : Continuous fun x => χ (lam * x) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
  have hchi'_c : Continuous fun x => deriv χ (lam * x) :=
    (hχ.1.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id)
  have hχ2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞) χ := hχ.1.of_le (by simp)
  have hχ1_c1 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ2).2.2
  have hchi''_c : Continuous fun x => deriv (deriv χ) (lam * x) :=
    (hχ1_c1.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)
  have hZu_c : ContinuousOn (ys.rawZu ν ρ F) (Ioi 0) :=
    ((hFT_c1.1.continuous.comp (continuous_const.mul continuous_id)).const_mul _).continuousOn.sub hpf_c
  have hZv_c : ContinuousOn (ys.rawZv ν ρ T) (Ioi 0) :=
    ((((hFT_c1.2.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).const_mul _).continuousOn.sub hpw_c).add
      continuousOn_const
  have hVu_c : ContinuousOn (ys.cutVu ν ρ χ F) (Ioi 0) := hchi_c.continuousOn.mul hZu_c
  have hVv_c : ContinuousOn (ys.cutVv ν ρ χ T) (Ioi 0) := hchi_c.continuousOn.mul hZv_c
  have hdZu_c : ContinuousOn (deriv (ys.rawZu ν ρ F)) (Ioi 0) := by
    have h1 : ContinuousOn (fun x => ys.q * ν * (deriv (F (y.τ s)) (lam * x) * lam) - profF' ν β x) (Ioi 0) :=
      ((continuous_const.mul (((hFT_c1.1.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)).mul
        continuous_const)).continuousOn).sub hpf'_c
    refine h1.congr fun x hx => ?_
    have hpos : 0 < x := mem_Ioi.mp hx
    have hdF : HasDerivAt (fun t => ys.q * ν * F (y.τ s) (lam * t))
        (ys.q * ν * (deriv (F (y.τ s)) (lam * x) * lam)) x :=
      (((hFT_c1.1.differentiable one_ne_zero (lam * x)).hasDerivAt.comp x
        ((hasDerivAt_id' x).const_mul lam)).const_mul _).congr_deriv (by ring)
    have hdpf : HasDerivAt (profF ν β) (profF' ν β x) x := by
      have hev : profF ν β =ᶠ[𝓝 x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht using by unfold profF; rw [abs_of_pos (mem_Ioi.mp ht)]
      have h' := (hode x hpos.le).1.congr_of_eventuallyEq hev
      simpa only [profF', hpos.le, ↓reduceIte] using h'
    exact (hdF.sub hdpf).deriv
  have hdZv_c : ContinuousOn (deriv (ys.rawZv ν ρ T)) (Ioi 0) := by
    have h1 : ContinuousOn (fun x => ys.q * (deriv (T (y.τ s)) (lam * x) * lam) - profW' ν β x) (Ioi 0) :=
      ((continuous_const.mul (((hFT_c1.2.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)).mul
        continuous_const)).continuousOn).sub hpw'_c
    refine h1.congr fun x hx => ?_
    have hpos : 0 < x := mem_Ioi.mp hx
    have hdT : HasDerivAt (fun t => ys.q * (T (y.τ s) (lam * t) - ys.Theta ρ))
        (ys.q * (deriv (T (y.τ s)) (lam * x) * lam)) x :=
      ((((hFT_c1.2.differentiable one_ne_zero (lam * x)).hasDerivAt.comp x
        ((hasDerivAt_id' x).const_mul lam)).sub_const _).const_mul _).congr_deriv (by ring)
    have hdpw : HasDerivAt (profW ν β) (profW' ν β x) x := by
      have hev : profW ν β =ᶠ[𝓝 x] asmW canonK canonK' β ν (mZero canonK canonK' β ν) := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht using by unfold profW; rw [abs_of_pos (mem_Ioi.mp ht)]
      have h' := (hode x hpos.le).2.2.1.congr_of_eventuallyEq hev
      simpa only [profW', hpos.le, ↓reduceIte] using h'
    exact ((hdT.sub hdpw).add_const _).deriv
  have hE_c : ContinuousOn (profEvalE ν β) (Ioi 0) := Real.continuous_exp.comp_continuousOn hpw_c
  have hyh_c : ContinuousOn (ys.yh ν) (Ioi 0) := hpw_c.sub continuousOn_const
  have hFaU_c : ContinuousOn (refFaU ν β) (Ioi 0) := (continuousOn_id.mul hpf'_c).neg
  have hFaV_c : ContinuousOn (refFaV ν β) (Ioi 0) := (continuousOn_id.mul hpw'_c).neg.sub continuousOn_const
  have hnl_c : ∀ {u v : ℝ → ℝ}, ContinuousOn u (Ioi 0) → ContinuousOn v (Ioi 0) →
      ContinuousOn (nonlinExpOnlyU ν β u v) (Ioi 0) ∧
      ContinuousOn (nonlinExpOnlyV ν β u v) (Ioi 0) ∧
      ContinuousOn (lawRemLhU ν ρ ys u v) (Ioi 0) ∧
      ContinuousOn (lawRemLhV ν ρ ys u v) (Ioi 0) := by
    intro u v hu hv
    have hexpv : ContinuousOn (fun x => Real.exp (v x)) (Ioi 0) := Real.continuous_exp.comp_continuousOn hv
    have hcore : ContinuousOn (fun x => profF ν β x * (Real.exp (v x) - 1 - v x) + u x * (Real.exp (v x) - 1)) (Ioi 0) :=
      (hpf_c.mul ((hexpv.sub continuousOn_const).sub hv)).add (hu.mul (hexpv.sub continuousOn_const))
    have hQB : ContinuousOn (fun x => lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) (Ioi 0) := by
      unfold lawQB
      exact (continuousOn_const.mul ((((continuousOn_const.add ((hyh_c.add hv).div_const _)).pow ρ).sub continuousOn_const))).sub
        (hyh_c.add hv)
    have hLh : ContinuousOn (fun x => profEvalE ν β x * (profF ν β x + u x) * Real.exp (v x) * (Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) - 1)) (Ioi 0) :=
      ((hE_c.mul (hpf_c.add hu)).mul hexpv).mul ((Real.continuous_exp.comp_continuousOn hQB).sub continuousOn_const)
    exact ⟨by unfold nonlinExpOnlyU; exact (hE_c.mul hcore).neg,
      by unfold nonlinExpOnlyV; exact (continuousOn_const.mul hE_c).mul hcore,
      by unfold lawRemLhU; simp only [hysβ]; exact hLh.neg,
      by unfold lawRemLhV; simp only [hysβ]
         exact ((((continuousOn_const.mul hE_c).mul (hpf_c.add hu)).mul hexpv).mul
           ((Real.continuous_exp.comp_continuousOn hQB).sub continuousOn_const))⟩
  obtain ⟨hnlZuU, hnlZuV, hLhZuU, hLhZuV⟩ := hnl_c hZu_c hZv_c
  obtain ⟨hnlVuU, hnlVuV, hLhVuU, hLhVuV⟩ := hnl_c hVu_c hVv_c
  have hm_of_c : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ioi 0) → AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    fun hf => hf.aestronglyMeasurable measurableSet_Ioi
  constructor
  · unfold ChartTraj.cutResU'; dsimp only; simp only [hy_eq, hβ_eq]
    have h1 : ContinuousOn (fun x => -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x)) +
        (χ (lam * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
        χ (lam * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) (Ioi 0) :=
      (((continuousOn_const.mul (((continuousOn_const.mul hchi''_c.continuousOn).mul hZu_c).add
        ((continuousOn_const.mul hchi'_c.continuousOn).mul hdZu_c))).neg).add
        ((hchi_c.continuousOn.mul hnlZuU).sub hnlVuU)).add
        (hchi_c.continuousOn.mul (hLhZuU.sub hLhVuU))
    have h2 : AEStronglyMeasurable (fun x => (1 - χ (lam * x)) *
        (y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
          ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))) (volume.restrict (Ioi 0)) :=
      (hm_of_c (continuousOn_const.sub hchi_c.continuousOn)).mul
        (((hm_of_c (continuousOn_const.mul hFaU_c)).add
          (hm_of_c (continuousOn_const.mul hpf_c))).add
          (aestronglyMeasurable_const.mul ((hm_of_c hpf_c).sub hmSU)))
    exact (hm_of_c h1).sub h2
  · unfold ChartTraj.cutResV'; dsimp only; simp only [hy_eq, hβ_eq]
    have h1 : ContinuousOn (fun x => -(lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x) +
        (χ (lam * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
        χ (lam * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) (Ioi 0) :=
      ((((continuousOn_const.mul hchi''_c.continuousOn).mul hZv_c).add
        ((continuousOn_const.mul hchi'_c.continuousOn).mul hdZv_c)).neg.add
        ((hchi_c.continuousOn.mul hnlZuV).sub hnlVuV)).add
        (hchi_c.continuousOn.mul (hLhZuV.sub hLhVuV))
    have h2 : AEStronglyMeasurable (fun x => (1 - χ (lam * x)) *
        (y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
          ys.speedE ν ρ * refSdotV ν β x)) (volume.restrict (Ioi 0)) :=
      (hm_of_c (continuousOn_const.sub hchi_c.continuousOn)).mul
        (((hm_of_c (continuousOn_const.mul hFaV_c)).add
          (hm_of_c (continuousOn_const.mul hyh_c))).sub
          (aestronglyMeasurable_const.mul hmSV))
    exact (hm_of_c h1).sub h2

/-! ### 6. Nonlinear term bound on `[Ξ, 2 Ξ]` via `CutResidual.interpolated_temperature` -/

/-- Bounds the exponential + law-remainder nonlinearities at any interpolated value `θ ∈ [0, 1]`
(with `u_Y = θ Zu`, `v_Y = θ Zv`), using `CutResidual.interpolated_temperature`. -/
private lemma exp_lawQB_bound_interpolated {ν : ℝ} {ρ : ℕ} {ys : ChartState} {Tval x θ Ccap : ℝ}
    (hρ : 2 ≤ ρ) (hβ : 0 < ys.β) (hK : 0 < ys.K) (hB : 0 < ys.B ρ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (_hCcap : 0 < Ccap)
    (hT0 : 0 ≤ Tval) (hTcap : Tval ≤ Ccap * ys.Theta ρ)
    (hyh_lo : -ys.B ρ ≤ ys.yh ν x) (hyh_hi : ys.yh ν x ≤ ys.B ρ) :
    let v := ys.q * (Tval - ys.Theta ρ) - ys.yh ν x
    profEvalE ν ys.β x * Real.exp (θ * v + lawQB ρ (ys.B ρ) (ys.yh ν x + θ * v)) ≤
      Real.exp (ys.Wh + (max 2 Ccap) ^ ρ * ys.B ρ) := by
  dsimp only
  obtain ⟨hΘ0, hΘpow, hqΘ⟩ := chartState_Theta_B_identities hρ hβ hK
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hq0 : 0 < ys.q := div_pos hβ hK
  have hρB0 : 0 < (ρ : ℝ) * ys.B ρ := mul_pos (by linarith only [hρ1]) hB
  -- Exact algebraic collapse: `profW x + θ v + lawQB(y_h + θ v) = Wh + B ((1 + (y_h + θ v)/(ρ B))^ρ - 1)`
  have hexp_eq : profEvalE ν ys.β x *
      Real.exp (θ * (ys.q * (Tval - ys.Theta ρ) - ys.yh ν x) +
        lawQB ρ (ys.B ρ) (ys.yh ν x + θ * (ys.q * (Tval - ys.Theta ρ) - ys.yh ν x))) =
      Real.exp (ys.Wh + ys.B ρ *
        ((1 + (ys.yh ν x + θ * (ys.q * (Tval - ys.Theta ρ) - ys.yh ν x)) / ((ρ : ℝ) * ys.B ρ)) ^ ρ - 1)) := by
    unfold profEvalE lawQB ChartState.yh
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  apply Real.exp_le_exp.mpr
  -- Identify `1 + (y_h + θ v) / (ρ B) = ((1 - θ) (Θ + y_h / q) + θ Tval) / Θ`
  have hratio : 1 + (ys.yh ν x + θ * (ys.q * (Tval - ys.Theta ρ) - ys.yh ν x)) / ((ρ : ℝ) * ys.B ρ) =
      (1 - θ) * (1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ)) + θ * (Tval / ys.Theta ρ) := by
    have hinterp := interpolated_temperature (Θ := ys.Theta ρ) (yh := ys.yh ν x)
      (v := ys.q * (Tval - ys.Theta ρ) - ys.yh ν x) (q := ys.q) (χ := θ) hq0.ne'
    have hsimp : ys.Theta ρ + (ys.yh ν x + (ys.q * (Tval - ys.Theta ρ) - ys.yh ν x)) / ys.q = Tval := by
      field_simp [hq0.ne']; ring
    rw [hsimp] at hinterp
    have hdiv := congrArg (· / ys.Theta ρ) hinterp
    rw [← hqΘ]
    field_simp [hq0.ne', hΘ0.ne'] at hdiv ⊢
    linarith only [hdiv]
  rw [hratio]
  have href_lo : 0 ≤ 1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ) := by
    have h1 : -(ys.B ρ) / ((ρ : ℝ) * ys.B ρ) ≤ ys.yh ν x / ((ρ : ℝ) * ys.B ρ) :=
      div_le_div_of_nonneg_right hyh_lo hρB0.le
    have h2 : -1 ≤ -(ys.B ρ) / ((ρ : ℝ) * ys.B ρ) := by
      rw [le_div_iff₀ hρB0]; nlinarith only [hρ1, hB]
    linarith only [h1, h2]
  have href_hi : 1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ) ≤ 2 := by
    have h1 : ys.yh ν x / ((ρ : ℝ) * ys.B ρ) ≤ ys.B ρ / ((ρ : ℝ) * ys.B ρ) :=
      div_le_div_of_nonneg_right hyh_hi hρB0.le
    have h2 : ys.B ρ / ((ρ : ℝ) * ys.B ρ) ≤ 1 := by
      rw [div_le_one hρB0]; nlinarith only [hρ1, hB]
    linarith only [h1, h2]
  have hT_lo : 0 ≤ Tval / ys.Theta ρ := div_nonneg hT0 hΘ0.le
  have hT_hi : Tval / ys.Theta ρ ≤ Ccap := (div_le_iff₀ hΘ0).mpr hTcap
  have hcomb_nn : 0 ≤ (1 - θ) * (1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ)) + θ * (Tval / ys.Theta ρ) :=
    add_nonneg (mul_nonneg (by linarith only [hθ1]) href_lo) (mul_nonneg hθ0 hT_lo)
  have hcomb_hi : (1 - θ) * (1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ)) + θ * (Tval / ys.Theta ρ) ≤ max 2 Ccap := by
    have h1 : (1 - θ) * (1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ)) ≤ (1 - θ) * max 2 Ccap :=
      mul_le_mul_of_nonneg_left (href_hi.trans (le_max_left 2 Ccap)) (by linarith only [hθ1])
    have h2 : θ * (Tval / ys.Theta ρ) ≤ θ * max 2 Ccap :=
      mul_le_mul_of_nonneg_left (hT_hi.trans (le_max_right 2 Ccap)) hθ0
    linarith only [h1, h2]
  have hpow_le : ((1 - θ) * (1 + ys.yh ν x / ((ρ : ℝ) * ys.B ρ)) + θ * (Tval / ys.Theta ρ)) ^ ρ ≤
      (max 2 Ccap) ^ ρ :=
    pow_le_pow_left₀ hcomb_nn hcomb_hi ρ
  nlinarith only [hpow_le, hB]

/-! ### 7. Proof of `#20` Theorem `cutresv6:small` -/

/-- Auxiliary elementary bound: for any `C ≥ 0`, `c > 0`, `k : ℕ`, eventually `C * (x + 1)^k ≤ exp (c * x)`. -/
private lemma eventually_poly_le_exp' (C c : ℝ) (k : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * (x + 1) ^ k ≤ Real.exp (c * x) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.tendsto_id.const_mul_atTop hc)).eventually (gt_mem_nhds (show (0 : ℝ) < c ^ k / (max C 1 * 2 ^ k) by positivity))
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simp only [Function.comp_apply, id_eq] at hx
  have h1 : (c * x) ^ k * Real.exp (-(c * x)) < c ^ k / (max C 1 * 2 ^ k) := hx
  have h2 : x ^ k * Real.exp (-(c * x)) < 1 / (max C 1 * 2 ^ k) := by
    rw [mul_pow, mul_assoc] at h1
    have hc0 : 0 < c ^ k := pow_pos hc k
    have hdiv := (lt_div_iff₀' hc0).mpr h1
    rwa [div_div, mul_comm (max C 1 * 2 ^ k), ← div_div, div_self hc0.ne'] at hdiv
  have h3 : (x + 1) ^ k ≤ 2 ^ k * x ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hx1]) (by linarith only [hx1]) k
  have h4 : C * (x + 1) ^ k ≤ max C 1 * 2 ^ k * x ^ k := by
    calc C * (x + 1) ^ k ≤ max C 1 * (x + 1) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 1 * (2 ^ k * x ^ k) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = max C 1 * 2 ^ k * x ^ k := by ring
  have h5 : max C 1 * 2 ^ k * x ^ k * Real.exp (-(c * x)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2.le (by positivity : 0 ≤ max C 1 * 2 ^ k)
    have hcancel : max C 1 * 2 ^ k * (1 / (max C 1 * 2 ^ k)) = 1 := by field_simp
    linarith only [this, hcancel, show max C 1 * 2 ^ k * x ^ k * Real.exp (-(c * x)) =
      max C 1 * 2 ^ k * (x ^ k * Real.exp (-(c * x))) by ring]
  have h6 : C * (x + 1) ^ k * Real.exp (-(c * x)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans h5
  have := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (c * x)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this

set_option maxHeartbeats 4000000 in
/-- **#20 Theorem `cutresv6:small`** (paper lines 24969–25060):
proved unconditionally from `ChartCtx`, `ChartGaugeH1'`, `RegionalHypH2`, initial gradients, and
snapshot lemmas — ZERO cross-track hypotheses and ZERO `Need.*` assumptions! -/
theorem cutresv6_small_of (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    cutresv6_small_statement'' ν ρ C χ := by
  intro hν1 hν2 hρ2 _hpν hχ M₀ Ng Nδ Nn Ngi Cstar CF S0 Ccap H j _hCstar hCF _hS0 hCcap hH
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hR : 0 < C.R := C.hR_pos
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hp_gt1 : 1 < pExp ρ := by
    unfold pExp; rw [one_lt_div (by linarith only [hρ_gt1])]; linarith only [hρ_gt1]
  have hp_sub : 0 < pExp ρ - 1 := by linarith only [hp_gt1]
  -- Gather snapshot families & constants (all independent of the trajectory!)
  obtain ⟨Cg, hCg1, hgrad⟩ := annulus_physical_gradients
  obtain ⟨⟨Mχ1, Mχ2, hMχ1, hMχ2, hχ_d⟩, _, hχ_out⟩ := isPhysCutoff_deriv_props hR hχ
  obtain ⟨_, _, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨β_hf, hhf⟩ := hot_flat_reference_family canonColdFamily
  obtain ⟨β_H6, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨β_Sdot, hSdot_m⟩ := refSdot_aestronglyMeasurable hν1 hν2
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  -- Gaussian integral constant `Mj := ∫_0^∞ (1 + x)^(2j + 4) gw (1/4) x`
  have hMj_int : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * j + 4) * gw (1 / 4) x) (Ioi 0) := by
    let n : ℕ := 2 * j + 4
    have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1 / 4) (Nat.cast_nonneg n) (by norm_num)
    exact h.congr_fun (fun x _ => by dsimp only [n]; rw [Real.rpow_natCast]) measurableSet_Ioi
  set Mj := ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * j + 4) * gw (1 / 4) x
  have hMj0 : 0 ≤ Mj := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos _ x).le
  -- Explicit exponents `C_raw`, `Cj`, `cj` depending ONLY on `(ρ, Ccap, j)`
  set M_cap : ℝ := max 2 Ccap
  have hMcap2 : 2 ≤ M_cap := le_max_left 2 Ccap
  have hMcap0 : 0 < M_cap := by linarith only [hMcap2]
  set C_raw : ℝ := M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 12
  have hCraw_pos : 0 < C_raw := by positivity
  set Cj : ℝ := C_raw + √Mj + 2
  set cj : ℝ := 1 / 16
  have hCj_pos : 0 < Cj := by positivity
  have hcj_pos : 0 < cj := by positivity
  -- Polynomial majorant for `Ng, Ngi, Nδ, M₀` (3-factor product covers `Ng`, `M₀`, `Ng*M₀`, `Ngi`, `Ngi*Nδ*M₀`)
  set P_1 : PosPoly := Ng.add (Ngi.add (Nδ.add (M₀.add (PosPoly.const 1 one_pos))))
  set P_all : PosPoly := P_1.mul (P_1.mul P_1)
  set C_pol : ℝ := ∑ k ∈ Finset.range (P_all.deg + 1), P_all.coeff k
  set d_pol : ℕ := P_all.deg
  have hCpol0 : 0 ≤ C_pol := Finset.sum_nonneg fun k _ => P_all.nonneg k
  -- Elementary large-`B` / large-`β` thresholds
  set K_const : ℝ :=
    (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
      Ccap / (C.R / 16) + 100) +
    (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
    10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) +
    16 * (Cj + H + 1) / C.R ^ 2 + 1000
  have hKconst_pos : 0 < K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    positivity
  have hK_ge1 : (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
      Ccap / (C.R / 16) + 100) ≤ K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hrest : 0 ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
        10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) +
        16 * (Cj + H + 1) / C.R ^ 2 + 1000 := by positivity
    simp only [K_const]; linarith only [hrest]
  have hK_ge2 : (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) ≤ K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hrest : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
        Ccap / (C.R / 16) + 100) +
        10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) +
        16 * (Cj + H + 1) / C.R ^ 2 + 1000 := by positivity
    simp only [K_const]; linarith only [hrest]
  have hK_ge3 : 10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) ≤ K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hrest : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
        Ccap / (C.R / 16) + 100) +
        (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
        16 * (Cj + H + 1) / C.R ^ 2 + 1000 := by positivity
    simp only [K_const]; linarith only [hrest]
  have hK_ge23 : (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
      10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) ≤ K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hrest : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
        Ccap / (C.R / 16) + 100) +
        16 * (Cj + H + 1) / C.R ^ 2 + 1000 := by positivity
    simp only [K_const]; linarith only [hrest]
  have hK_ge4 : 16 * (Cj + H + 1) / C.R ^ 2 ≤ K_const := by
    have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hrest : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
        Ccap / (C.R / 16) + 100) +
        (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
        10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) + 1000 := by positivity
    simp only [K_const]; linarith only [hrest]
  obtain ⟨B_exp1, hB_exp1⟩ := eventually_atTop.mp (eventually_poly_le_exp' K_const (1 / 4) (d_pol + 8) (by norm_num))
  obtain ⟨B_exp2, hB_exp2⟩ := eventually_atTop.mp (eventually_poly_le_exp' (C_pol * 5 ^ (d_pol + 1)) (pExp ρ - 1) (d_pol + 1) hp_sub)
  set C_K : ℝ := (ρ : ℝ) * C.Kplus
  have hCK_pos : 0 < C_K := mul_pos (by linarith only [hρ_gt1]) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
  set β_B : ℝ := max (C_K ^ (pExp ρ / (pExp ρ - 1)) + 1)
    (max (max B_exp1 (Real.exp B_exp2))
      (max (Real.exp 16) (max (C.Kplus + (20 * C.Kh + 800) ^ 2 + 100)
        (100 * (C.R + 1) + 16 * |Real.log (C.R / 4)| + 16 * |Real.log C.R| + 400 * C.Kh + 400))))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max 800 (400 + 20 * |innerC0|)))
  set βstar : ℝ := max (max (max β_Fa β_hf) (max β_H6 β_Sdot)) (max (max β_Z β_A) (max β_B β_a))
  have hβstar_gt1 : 1 < βstar := by
    have h1 : Real.exp 16 ≤ β_B :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have h2 : 1 < Real.exp 16 := Real.one_lt_exp_iff.mpr (by norm_num)
    exact lt_of_lt_of_le h2 (h1.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
  refine ⟨Cj, cj, βstar, hCj_pos, hcj_pos, hβstar_gt1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hdFc hdTc hβ₀ hG hH2 hwide _ _ hinitF hinitT
  -- Every `t ∈ [s₀, s₁]` has `y.β t ≥ βstar`
  have hβ_mono_all : MonotoneOn y.β (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hctx.cont_β
      (fun t ht => (hctx.deriv_β t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hctx.deriv_β t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hd.deriv]; unfold ChartState.phiBeta
    have hβ0 : 0 ≤ (y.state t).β := by change 0 ≤ y.β t; linarith only [hctx.β_gt_one t (Ioo_subset_Icc_self ht)]
    exact mul_nonneg hβ0 (hG t (Ioo_subset_Icc_self ht)).2.2.1
  have hβ_ge_star : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (hβ_mono_all ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1)
  have hμ_nn : ∀ t ∈ Icc s₀ s₁, 0 ≤ refMu ν (y.β t) := fun t ht => by
    have bZ : β_Z ≤ y.β t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (hβ_ge_star t ht)
    have bA : β_A ≤ y.β t := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (hβ_ge_star t ht)
    obtain ⟨hy, hy0⟩ := hZ (y.β t) bZ ν hνI
    exact (hA (y.β t) bA ν hνI _ hy hy0).hμ.1.le
  obtain ⟨_, _, hmono_TB⟩ := chart_mono_Theta_B hρ2 hctx hG hμ_nn
  -- Uniform profile & scale bundle at ANY `t ∈ [s₀, s₁]`
  have hscale_at : ∀ t ∈ Icc s₀ s₁,
      let yt := y.state t
      let βt := y.β t
      let at' := refA ν βt
      let Pt := refP ν βt
      let Bt := yt.B ρ
      800 ≤ at' ∧ 12 ≤ Real.log βt ∧ βt ≤ Bt ∧ at' ≤ 4 * Real.log βt ∧
      Pt ≤ βt * (at' + 4) ∧ βt ≤ Pt ∧
      |y.h t| ≤ 1 ∧ |yt.b| ≤ 1 ∧ |y.cVelWithin ν s₀ s₁ t| ≤ 1 ∧
      0 ≤ yt.speedE ν ρ ∧ yt.speedE ν ρ ≤ 1 ∧
      0 ≤ yt.eps ν ρ ∧ yt.eps ν ρ ≤ 2 * at' + 1 ∧
      calW βt ≤ 4 * Real.log βt ∧ 0 ≤ calW βt ∧
      4 * Real.log βt + 4 ≤ Bt / 2 ∧
      yt.lam ρ ≤ C.R / 4 ∧ 4 ≤ yt.Xi ρ C.R ∧
      (yt.lam ρ)⁻¹ ≤ Real.exp (Bt / 2 + 1) ∧
      aR βt (mZero canonK canonK' βt ν) + 20 * (1 + 3) * Real.log Pt / Pt ≤ 2 ∧
      cutPoint C.Kh Pt ≤ 2 ∧
      P_all.eval at' ≤ Real.exp (Bt / 4) ∧
      Ngi.eval at' * Nδ.eval at' * deltaScale M₀ ρ at' βt ≤ 1 ∧
      K_const * (Bt + 1) ^ (d_pol + 8) ≤ Real.exp (Bt / 4) := by
    intro t ht
    have hβt_s := hβ_ge_star t ht
    have hRt := le_trans (le_max_right _ _) hβt_s
    have bZ : β_Z ≤ y.β t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRt
    have bA : β_A ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRt
    have bB : β_B ≤ y.β t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRt
    have ba : β_a ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRt
    obtain ⟨hy, hy0⟩ := hZ (y.β t) bZ ν hνI
    have Ft := hA (y.β t) bA ν hνI _ hy hy0
    obtain ⟨hKt_lo, hKt_hi, he_nn, he_hi, hbhc⟩ := hG t ht
    set yt := y.state t
    set βt := y.β t
    set at' := refA ν βt
    set Pt := refP ν βt
    set Bt := yt.B ρ
    have ha_ge := hβa βt ba
    have ha800 : 800 ≤ at' := le_trans (le_max_left _ _) ha_ge
    have ha0 : 0 < at' := by linarith only [ha800]
    have hβt0 : 0 < βt := Ft.hβ
    have hBR := le_trans (le_max_right _ _) bB
    have hB16 : Real.exp 16 ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBR
    have hlog12 : 12 ≤ Real.log βt := by
      have h2 := Real.log_le_log (Real.exp_pos 16) hB16; rw [Real.log_exp] at h2; linarith only [h2]
    have hKt0 : 0 < y.K t := lt_of_lt_of_le (by linarith only [C.hKminus_pos]) hKt_lo
    have hBt_ge_βt : βt ≤ Bt := by
      unfold Bt ChartState.B chartB
      have h1 : βt / C_K ≤ βt / ((ρ : ℝ) * y.K t) :=
        div_le_div_of_nonneg_left hβt0.le (mul_pos (by linarith only [hρ_gt1]) hKt0)
          (mul_le_mul_of_nonneg_left hKt_hi (by linarith only [hρ_gt1]))
      have h2 := Real.rpow_le_rpow (div_nonneg hβt0.le hCK_pos.le) h1 (by linarith only [hp_gt1])
      refine le_trans ?_ h2
      rw [Real.div_rpow hβt0.le hCK_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hCK_pos _)]
      have hβC : C_K ^ (pExp ρ / (pExp ρ - 1)) ≤ βt :=
        le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_left _ _) bB)
      have h3 : C_K ^ pExp ρ ≤ βt ^ (pExp ρ - 1) := by
        have hp := Real.rpow_le_rpow (Real.rpow_nonneg hCK_pos.le _) hβC hp_sub.le
        rwa [← Real.rpow_mul hCK_pos.le, div_mul_cancel₀ _ hp_sub.ne'] at hp
      have h4 : βt * βt ^ (pExp ρ - 1) = βt ^ pExp ρ := by
        rw [← Real.rpow_one_add' hβt0.le (by linarith only [hp_gt1])]; congr 1; ring
      nlinarith only [h3, h4, hβt0]
    have ha_le4 : at' ≤ 4 * Real.log βt := by
      have h1 := (abs_le.mp Ft.haβ).2
      change at' - 2 * Real.log βt ≤ Real.log (Real.log βt) + 7 at h1
      have h2 : Real.log (Real.log βt) ≤ Real.log βt - 1 :=
        Real.log_le_sub_one_of_pos (by linarith only [hlog12])
      linarith only [h1, h2, hlog12]
    have hPt_hi : Pt ≤ βt * (at' + 4) := by
      have h1 := (abs_le.mp Ft.hPβ).2
      change Pt - βt * at' ≤ 4 * βt at h1; linarith only [h1]
    have hPt_lo : βt ≤ Pt := by
      have h1 := (abs_le.mp Ft.hPβ).1
      change -(4 * βt) ≤ Pt - βt * at' at h1; nlinarith only [h1, ha800, hβt0]
    have hPt_pos : 0 < Pt := lt_of_lt_of_le hβt0 hPt_lo
    have hP_all_le : P_all.eval at' ≤ C_pol * (at' + 1) ^ d_pol := by
      have := PosPoly.eval_le_sum_mul_oneAddPow P_all ha0.le
      rw [add_comm 1 at', Real.rpow_natCast] at this
      exact this
    -- `P_all.eval at' * βt ^ (1 - p) ≤ 1` from `B_exp2`
    have hPall_small : P_all.eval at' * βt ^ (1 - pExp ρ) ≤ 1 := by
      have heB2 : Real.exp B_exp2 ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBR
      have hlogB2 : B_exp2 ≤ Real.log βt := by
        have := Real.log_le_log (Real.exp_pos _) heB2; rwa [Real.log_exp] at this
      have hstep := hB_exp2 (Real.log βt) hlogB2
      have ha5 : at' + 1 ≤ 5 * (Real.log βt + 1) := by linarith only [ha_le4, hlog12]
      have hpow : (at' + 1) ^ d_pol ≤ 5 ^ (d_pol + 1) * (Real.log βt + 1) ^ (d_pol + 1) := by
        have h1 : (at' + 1) ^ d_pol ≤ (5 * (Real.log βt + 1)) ^ d_pol :=
          pow_le_pow_left₀ (by positivity) ha5 d_pol
        have h2 : (5 * (Real.log βt + 1)) ^ d_pol ≤ (5 * (Real.log βt + 1)) ^ (d_pol + 1) :=
          pow_le_pow_right₀ (by linarith only [hlog12]) (Nat.le_succ d_pol)
        rw [← mul_pow]; exact h1.trans h2
      have hle_exp : P_all.eval at' ≤ βt ^ (pExp ρ - 1) := by
        have h1 : P_all.eval at' ≤ C_pol * 5 ^ (d_pol + 1) * (Real.log βt + 1) ^ (d_pol + 1) :=
          hP_all_le.trans ((mul_le_mul_of_nonneg_left hpow hCpol0).trans_eq (by ring))
        have h2 : Real.exp ((pExp ρ - 1) * Real.log βt) = βt ^ (pExp ρ - 1) := by
          rw [Real.rpow_def_of_pos hβt0]; congr 1; ring
        exact (h1.trans hstep).trans_eq h2
      have hcancel : βt ^ (pExp ρ - 1) * βt ^ (1 - pExp ρ) = 1 := by
        rw [← Real.rpow_add hβt0, show (pExp ρ - 1) + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
      calc P_all.eval at' * βt ^ (1 - pExp ρ)
          ≤ βt ^ (pExp ρ - 1) * βt ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right hle_exp (Real.rpow_nonneg hβt0.le _)
        _ = 1 := hcancel
    -- Monotonicity of `P_1` & `P_all`
    have hP1_ge1 : 1 ≤ P_1.eval at' := by
      simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
      have h1 := Ng.eval_nonneg ha0.le; have h2 := Ngi.eval_nonneg ha0.le
      have h3 := Nδ.eval_nonneg ha0.le; have h4 := M₀.eval_nonneg ha0.le
      linarith only [h1, h2, h3, h4]
    have hNg_le : Ng.eval at' ≤ P_1.eval at' := by
      simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
      have h2 := Ngi.eval_nonneg ha0.le; have h3 := Nδ.eval_nonneg ha0.le; have h4 := M₀.eval_nonneg ha0.le
      linarith only [h2, h3, h4]
    have hNgi_le : Ngi.eval at' ≤ P_1.eval at' := by
      simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
      have h1 := Ng.eval_nonneg ha0.le; have h3 := Nδ.eval_nonneg ha0.le; have h4 := M₀.eval_nonneg ha0.le
      linarith only [h1, h3, h4]
    have hNδ_le : Nδ.eval at' ≤ P_1.eval at' := by
      simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
      have h1 := Ng.eval_nonneg ha0.le; have h2 := Ngi.eval_nonneg ha0.le; have h4 := M₀.eval_nonneg ha0.le
      linarith only [h1, h2, h4]
    have hM0_le : M₀.eval at' ≤ P_1.eval at' := by
      simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
      have h1 := Ng.eval_nonneg ha0.le; have h2 := Ngi.eval_nonneg ha0.le; have h3 := Nδ.eval_nonneg ha0.le
      linarith only [h1, h2, h3]
    have hNgM0_le : Ng.eval at' * M₀.eval at' ≤ P_all.eval at' := by
      simp only [P_all, PosPoly.eval_mul]
      have h1 : Ng.eval at' * M₀.eval at' ≤ P_1.eval at' * P_1.eval at' :=
        mul_le_mul hNg_le hM0_le (M₀.eval_nonneg ha0.le) (by linarith only [hP1_ge1])
      exact h1.trans (le_mul_of_one_le_right (by positivity) hP1_ge1) |>.trans_eq (by ring)
    have hNg_le_all : Ng.eval at' ≤ P_all.eval at' := by
      simp only [P_all, PosPoly.eval_mul]
      have hsq : 1 ≤ P_1.eval at' * P_1.eval at' := one_le_mul_of_one_le_of_one_le hP1_ge1 hP1_ge1
      exact hNg_le.trans (le_mul_of_one_le_right (by linarith only [hP1_ge1]) hsq)
    have htri_le : Ngi.eval at' * Nδ.eval at' * M₀.eval at' ≤ P_all.eval at' := by
      simp only [P_all, PosPoly.eval_mul]
      have h12 : Ngi.eval at' * Nδ.eval at' ≤ P_1.eval at' * P_1.eval at' :=
        mul_le_mul hNgi_le hNδ_le (Nδ.eval_nonneg ha0.le) (by linarith only [hP1_ge1])
      exact (mul_le_mul h12 hM0_le (M₀.eval_nonneg ha0.le) (by positivity)).trans_eq (by ring)
    have hNgΔ_le1 : Ng.eval at' * deltaScale M₀ ρ at' βt ≤ 1 := by
      have he : Ng.eval at' * deltaScale M₀ ρ at' βt = (Ng.eval at' * M₀.eval at') * βt ^ (1 - pExp ρ) := by
        unfold deltaScale; ring
      rw [he]; exact (mul_le_mul_of_nonneg_right hNgM0_le (Real.rpow_nonneg hβt0.le _)).trans hPall_small
    have htriΔ_le1 : Ngi.eval at' * Nδ.eval at' * deltaScale M₀ ρ at' βt ≤ 1 := by
      have he : Ngi.eval at' * Nδ.eval at' * deltaScale M₀ ρ at' βt =
          (Ngi.eval at' * Nδ.eval at' * M₀.eval at') * βt ^ (1 - pExp ρ) := by unfold deltaScale; ring
      rw [he]; exact (mul_le_mul_of_nonneg_right htri_le (Real.rpow_nonneg hβt0.le _)).trans hPall_small
    change |yt.b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval at' * deltaScale M₀ ρ at' βt at hbhc
    have hh_le1 : |y.h t| ≤ 1 := by linarith only [hbhc, hNgΔ_le1, abs_nonneg yt.b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have hb_le1 : |yt.b| ≤ 1 := by linarith only [hbhc, hNgΔ_le1, abs_nonneg (y.h t), abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have hc_le1 : |y.cVelWithin ν s₀ s₁ t| ≤ 1 := by linarith only [hbhc, hNgΔ_le1, abs_nonneg yt.b, abs_nonneg (y.h t)]
    have he_le1 : yt.speedE ν ρ ≤ 1 := by
      change yt.speedE ν ρ ≤ Ng.eval at' * βt ^ (-pExp ρ) at he_hi
      have hpow : βt ^ (-pExp ρ) ≤ βt ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hctx.β_gt_one t ht]) (by linarith)
      exact he_hi.trans ((mul_le_mul hNg_le_all hpow (Real.rpow_nonneg hβt0.le _) (P_all.eval_nonneg ha0.le)).trans hPall_small)
    have hμ_le_a4 : 4 * refMu ν βt ≤ at' := Ft.hμ.2
    have heps_nn : 0 ≤ yt.eps ν ρ := add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le Ft.hμ.1.le)
    have heps_le : yt.eps ν ρ ≤ 2 * at' + 1 := by
      change yt.speedE ν ρ + Real.exp (2 * y.h t) * yt.mu ν ≤ 2 * at' + 1
      have hA_le : Real.exp (2 * y.h t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh_le1).2])
      have he2 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9.le
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [this, Real.exp_pos 1]
      have hAμ : Real.exp (2 * y.h t) * yt.mu ν ≤ 2 * at' := by
        change Real.exp (2 * y.h t) * refMu ν βt ≤ 2 * at'
        have h1 : Real.exp (2 * y.h t) * refMu ν βt ≤ 8 * refMu ν βt :=
          mul_le_mul_of_nonneg_right (hA_le.trans he2) Ft.hμ.1.le
        linarith only [h1, hμ_le_a4]
      linarith only [he_le1, hAμ]
    -- `calW` and `Bt / 2` estimates
    have hcalW_hi : calW βt ≤ 4 * Real.log βt := by
      unfold calW
      have h1 : Real.log (Real.log βt) ≤ Real.log βt := by
        linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog12] : 0 < Real.log βt)]
      linarith only [h1]
    have hcalW_nn : 0 ≤ calW βt := by
      unfold calW
      have h1 : 0 ≤ Real.log (Real.log βt) := Real.log_nonneg (by linarith only [hlog12])
      linarith only [h1, hlog12]
    have hsqrtβ_ge : 2000 ≤ √βt := by
      have h1 : (2000 : ℝ) ^ 2 ≤ Real.exp 16 := by
        have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
        have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h16]
        have hpow := pow_le_pow_left₀ (by norm_num) he1 16
        norm_num at hpow ⊢; linarith only [hpow]
      rw [show (2000 : ℝ) = √(2000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (h1.trans hB16)
    have hlogβ_div : Real.log βt ≤ √βt * 2 := by
      have h1 : Real.log βt = 2 * Real.log √βt := by
        rw [← Real.log_rpow (Real.sqrt_pos.mpr hβt0), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.sq_sqrt hβt0.le]
      have h2 : Real.log √βt ≤ √βt - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβt0)
      linarith only [h1, h2]
    have hlogβ_tiny : 1000 * Real.log βt ≤ βt := by
      have hsq : √βt * √βt = βt := Real.mul_self_sqrt hβt0.le
      nlinarith only [hlogβ_div, hsqrtβ_ge, hsq]
    have hB_Rbound : 100 * (C.R + 1) + 16 * |Real.log (C.R / 4)| + 16 * |Real.log C.R| + 400 * C.Kh + 400 ≤ βt :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hBR)
    have h4log_B2 : 4 * Real.log βt + 4 ≤ Bt / 2 := by
      have hβ400 : 400 ≤ βt := by
        have hKh := C.hKh; have hKf := C.hKf
        linarith only [hB_Rbound, hR, abs_nonneg (Real.log (C.R / 4)), abs_nonneg (Real.log C.R), hKh, hKf]
      linarith only [hlogβ_tiny, hBt_ge_βt, hβ400]
    have hlam_le : yt.lam ρ ≤ C.R / 4 := by
      change Real.exp ((calW βt - Bt) / 2 + y.h t) ≤ C.R / 4
      rw [← Real.exp_log (by positivity : 0 < C.R / 4)]
      apply Real.exp_le_exp.mpr
      have h1 : -|Real.log (C.R / 4)| ≤ Real.log (C.R / 4) := neg_abs_le _
      have h2 : 16 * |Real.log (C.R / 4)| + 400 ≤ Bt := by
        have hKh := C.hKh; have hKf := C.hKf
        linarith only [hB_Rbound, hBt_ge_βt, hR, abs_nonneg (Real.log C.R), hKh, hKf]
      linarith only [hcalW_hi, h4log_B2, (abs_le.mp hh_le1).2, h1, h2, abs_nonneg (Real.log (C.R / 4))]
    have hXi_ge4 : 4 ≤ yt.Xi ρ C.R := by
      unfold ChartState.Xi
      rw [le_div_iff₀ (by unfold ChartState.lam; exact Real.exp_pos _)]
      linarith only [hlam_le]
    have hlam_inv : (yt.lam ρ)⁻¹ ≤ Real.exp (Bt / 2 + 1) := by
      change (Real.exp ((calW βt - Bt) / 2 + y.h t))⁻¹ ≤ Real.exp (Bt / 2 + 1)
      rw [← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith only [hcalW_nn, (abs_le.mp hh_le1).1]
    -- `log Pt / Pt` smallness -> `aR + 80 log Pt / Pt ≤ 2` and `cutPoint C.Kh Pt ≤ 2`
    have hlogPt_le : Real.log Pt ≤ 5 * Real.log βt := by
      have h1 : Pt ≤ βt ^ 2 := by nlinarith only [hPt_hi, ha_le4, hlogβ_tiny, hβt0, hlog12]
      have h2 := Real.log_le_log hPt_pos h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, hlog12]
    have hsqrt_Kh : 20 * C.Kh + 800 ≤ √βt := by
      have h1 : (20 * C.Kh + 800) ^ 2 ≤ βt := by
        have h2 : C.Kplus + (20 * C.Kh + 800) ^ 2 + 100 ≤ βt :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hBR)
        have hKp : 0 ≤ C.Kplus := (lt_of_lt_of_le C.hKminus_pos C.hKmp).le
        linarith only [h2, hKp]
      have hKh0 : 0 ≤ 20 * C.Kh + 800 := by linarith only [C.hKh, C.hKf]
      rw [← Real.sqrt_sq hKh0]; exact Real.sqrt_le_sqrt h1
    have hlogβ_Kh : (5 * C.Kh + 200) * Real.log βt ≤ βt / 2 := by
      have hsq : √βt * √βt = βt := Real.mul_self_sqrt hβt0.le
      have hKh0 : 0 ≤ 5 * C.Kh + 200 := by linarith only [C.hKh, C.hKf]
      nlinarith only [hlogβ_div, hsqrt_Kh, hsq, hKh0, hlog12, Real.sqrt_nonneg βt]
    have hR_le2 : aR βt (mZero canonK canonK' βt ν) + 20 * (1 + 3) * Real.log Pt / Pt ≤ 2 := by
      have hR_eq : aR βt (mZero canonK canonK' βt ν) = 1 + (6 * Real.log βt - innerC0) / Pt := by
        have h := Ft.hηR; unfold cutZ at h
        change innerC0 + Pt * (aR βt (mZero canonK canonK' βt ν) - 1) = 6 * Real.log βt at h
        field_simp [hPt_pos.ne']; linarith only [h]
      rw [hR_eq]
      have hc := innerC0_bounds
      have hnum : 6 * Real.log βt - innerC0 + 20 * (1 + 3) * Real.log Pt ≤ Pt := by
        have hKh0 : 0 ≤ C.Kh := by linarith only [C.hKh, C.hKf]
        have hβ200 : 200 ≤ βt := by nlinarith only [hsqrtβ_ge, Real.mul_self_sqrt hβt0.le]
        nlinarith only [hlogPt_le, hlogβ_tiny, hPt_lo, hc.1, hβ200]
      have hdiv : (6 * Real.log βt - innerC0 + 20 * (1 + 3) * Real.log Pt) / Pt ≤ 1 :=
        (div_le_one hPt_pos).mpr hnum
      have e : (6 * Real.log βt - innerC0) / Pt + 20 * (1 + 3) * Real.log Pt / Pt =
          (6 * Real.log βt - innerC0 + 20 * (1 + 3) * Real.log Pt) / Pt := by ring
      linarith only [hdiv, e]
    have hKh_le2 : cutPoint C.Kh Pt ≤ 2 := by
      unfold cutPoint; have hc := innerC0_bounds
      have hKh0 : 0 ≤ C.Kh := by linarith only [C.hKh, C.hKf]
      have hβ200 : 200 ≤ βt := by nlinarith only [hsqrtβ_ge, Real.mul_self_sqrt hβt0.le]
      have hnum : C.Kh * Real.log Pt - innerC0 ≤ Pt := by
        have h1 : C.Kh * Real.log Pt ≤ 5 * C.Kh * Real.log βt := by nlinarith only [hlogPt_le, hKh0]
        nlinarith only [h1, hlogβ_Kh, hPt_lo, hc.1, hβ200, hlog12]
      linarith only [(div_le_one hPt_pos).mpr hnum]
    have hK_Bt_exp : K_const * (Bt + 1) ^ (d_pol + 8) ≤ Real.exp (Bt / 4) := by
      have hB1 : B_exp1 ≤ Bt :=
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBR).trans hBt_ge_βt
      have h := hB_exp1 Bt hB1
      rwa [show (1 / 4 : ℝ) * Bt = Bt / 4 by ring] at h
    have hPall_exp : P_all.eval at' ≤ Real.exp (Bt / 4) := by
      have hC_le : C_pol ≤ K_const := by
        simp only [K_const]
        have h1 := C.hKminus_pos; have h2 := lt_of_lt_of_le C.hKminus_pos C.hKmp
        have h3 : (1 : ℝ) ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
        have h4 : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
            Ccap / (C.R / 16) + 100) +
            (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
            16 * (Cj + H + 1) / C.R ^ 2 + 1000 := by positivity
        have h5 : 0 ≤ 1 + |innerC0| + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by positivity
        nlinarith only [h3, h4, h5, hCpol0]
      have ha_B : at' + 1 ≤ Bt + 1 := by linarith only [ha_le4, h4log_B2, hBt_ge_βt, hβt0]
      have hpow : (at' + 1) ^ d_pol ≤ (Bt + 1) ^ (d_pol + 8) :=
        (pow_le_pow_left₀ (by positivity) ha_B d_pol).trans
          (pow_le_pow_right₀ (by linarith only [hBt_ge_βt, hβt0]) (Nat.le_add_right d_pol 8))
      exact hP_all_le.trans ((mul_le_mul hC_le hpow (by positivity) hKconst_pos.le).trans hK_Bt_exp)
    exact ⟨ha800, hlog12, hBt_ge_βt, ha_le4, hPt_hi, hPt_lo, hh_le1, hb_le1, hc_le1,
      he_nn, he_le1, heps_nn, heps_le, hcalW_hi, hcalW_nn, h4log_B2,
      hlam_le, hXi_ge4, hlam_inv, hR_le2, hKh_le2, hPall_exp, htriΔ_le1, hK_Bt_exp⟩
  -- Now prove the theorem at any `s ∈ Icc s₀ s₁`
  intro s hs
  dsimp only
  set ys := y.state s
  set β := y.β s
  have hy_eq : y.state s = ys := rfl
  have hβ_eq : y.β s = β := rfl
  have hysβ : ys.β = β := rfl
  have hysh : ys.h = y.h s := rfl
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set B := ys.B ρ
  set Xi := ys.Xi ρ C.R
  set Iu : ℝ → ℝ := fun x => (1 + x) ^ j * y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x
  set Iv : ℝ → ℝ := fun x => (1 + x) ^ j * y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x
  -- Unpack scale & profile facts at `s` and `s₀`
  have hs0_mem : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
  obtain ⟨ha800, hlog12, hB_ge_β, ha_le4, hP_hi, hP_lo, hh_le1, hb_le1, hc_le1,
    he_nn, he_le1, heps_nn, heps_le10, hcalW_hi, hcalW_nn, h4log_B2,
    hlam_le, hXi_ge4, hlam_inv, hR_le2, hKh_le2, hPall_exp, _, hK_B_exp⟩ := hscale_at s hs
  obtain ⟨ha0_800, hlog0_12, hB0_ge_β0, ha0_le4, hP0_hi, hP0_lo, hh0_le1, _, _,
    _, _, _, _, hcalW0_hi, hcalW0_nn, _, hlam0_le, hXi0_ge4, hlam0_inv, hR0_le2, hKh0_le2,
    hPall0_exp, htri0_le1, hK_B0_exp⟩ := hscale_at s₀ hs0_mem
  have hβ_s := hβ_ge_star s hs
  have hβ0_s := hβ_ge_star s₀ hs0_mem
  have ha0 : 0 < a := by linarith only [ha800]
  have hβ0_pos : 0 < y.β s₀ := by linarith only [hctx.β_gt_one s₀ hs0_mem]
  have hβ_pos : 0 < β := by linarith only [hctx.β_gt_one s hs]
  have hB0_pos : 0 < (y.state s₀).B ρ := lt_of_lt_of_le hβ0_pos hB0_ge_β0
  have hB_pos : 0 < B := lt_of_lt_of_le hβ_pos hB_ge_β
  have hB_ge1 : 1 ≤ B := by linarith only [hctx.β_gt_one s hs, hB_ge_β]
  have hB0_le_B : (y.state s₀).B ρ ≤ B := (hmono_TB s hs s₀ ⟨le_rfl, hs.1⟩).2.2.2
  have hP_pos : 0 < P := lt_of_lt_of_le hβ_pos hP_lo
  have hP1 : 1 ≤ P := by linarith only [hctx.β_gt_one s hs, hP_lo]
  have hK_lo := (hG s hs).1; have hK_hi := (hG s hs).2.1
  have hK_pos : 0 < y.K s := hctx.K_pos s hs
  have hK0_lo := (hG s₀ hs0_mem).1; have hK0_hi := (hG s₀ hs0_mem).2.1
  have hK0_pos : 0 < y.K s₀ := hctx.K_pos s₀ hs0_mem
  -- Snapshot facts at `β` and `β₀`
  have hL_s := le_trans (le_max_left _ _) hβ_s
  have hR_s := le_trans (le_max_right _ _) hβ_s
  have bFa : β_Fa ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_s
  have bhf : β_hf ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_s
  have bH6 : β_H6 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_s
  have bSd : β_Sdot ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_s
  have bZ : β_Z ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR_s
  have bA : β_A ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_s
  have bhf0 : β_hf ≤ y.β s₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hβ0_s)
  have bZ0 : β_Z ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ0_s)
  have bA0 : β_A ≤ y.β s₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ0_s)
  obtain ⟨hyZ, hyG⟩ := hZ β bZ ν hνI
  have F_asm := hA β bA ν hνI _ hyZ hyG
  obtain ⟨hyZ0, hyG0⟩ := hZ (y.β s₀) bZ0 ν hνI
  have F_asm0 := hA (y.β s₀) bA0 ν hνI _ hyZ0 hyG0
  obtain ⟨hFa_pt, _, _⟩ := hFa β bFa ν hνI
  have hhf_s := hhf β bhf ν hνI
  have hhf_0 := hhf (y.β s₀) bhf0 ν hνI
  have hH6_s := hH6 β bH6 ν hνI
  obtain ⟨hmSU, hmSV⟩ := hSdot_m β bSd
  obtain ⟨hmU, hmV⟩ := cutRes_aestronglyMeasurable hχ hctx hF₀ hT₀ hs F_asm.ode hmSU hmSV
  obtain ⟨hΘ_pos, hΘ_pow, hqΘ⟩ := chartState_Theta_B_identities (ys := ys) hρ2 hβ_pos hK_pos
  have hΘ_le_B : ys.Theta ρ ≤ B := by
    by_cases h1 : 1 ≤ ys.Theta ρ
    · calc ys.Theta ρ = ys.Theta ρ ^ 1 := (pow_one _).symm
        _ ≤ ys.Theta ρ ^ ρ := pow_le_pow_right₀ h1 (by omega)
        _ = B := hΘ_pow
    · linarith only [h1, hB_ge1]
  -- Step 1: Physical-coordinate gradients on `X ∈ [C.R, 2 * C.R]` via `annulus_physical_gradients`
  set MF : ℝ := 2 * CF * C.Kplus
  set MT : ℝ := Ccap * ys.Theta ρ
  set Hm : ℝ := MF * Real.exp (Ccap ^ ρ * B)
  have hMF0 : 0 ≤ MF := by have := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity
  have hHm0 : 0 ≤ Hm := by positivity
  have hL0F_bd : ∀ X ∈ Icc (C.R / 2) (4 * C.R), |deriv (F (y.τ s₀)) X| ≤ Real.exp (2 * B) := by
    intro X hX
    set ys₀ := y.state s₀
    set β₀ := y.β s₀
    set a₀ := refA ν β₀
    set P₀ := refP ν β₀
    set B₀ := ys₀.B ρ
    set lam₀ := ys₀.lam ρ
    set x₀ := X / lam₀
    have hlam₀_pos : 0 < lam₀ := Real.exp_pos _
    have hx0_lo : 2 ≤ x₀ := by
      have h1 : ys₀.Xi ρ C.R / 2 ≤ x₀ := by
        change C.R / lam₀ / 2 ≤ X / lam₀
        rw [div_div, mul_comm lam₀ 2, ← div_div]
        exact div_le_div_of_nonneg_right hX.1 hlam₀_pos.le
      linarith only [h1, hXi0_ge4]
    have hx0_hi : x₀ ≤ 4 * C.R * lam₀⁻¹ := by
      unfold x₀; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hX.2 (inv_nonneg.mpr hlam₀_pos.le)
    have hF0_c1 : ContDiff ℝ 1 (F (y.τ s₀)) := by
      rcases eq_or_lt_of_le (hctx.τ_mem s₀ hs0_mem).1 with h0 | hpos
      · rw [← h0, show F 0 = F₀ from funext hctx.sol.initial_F]; exact hF₀
      · exact (hctx.sol.contDiffSpace_F _ ⟨hpos, (hctx.τ_mem s₀ hs0_mem).2⟩).of_le (by norm_num)
    have hd_rel : deriv (ys₀.fullFuel ν ρ F) x₀ = ys₀.q * ν * lam₀ * deriv (F (y.τ s₀)) X := by
      have h1 : HasDerivAt (ys₀.fullFuel ν ρ F) (ys₀.q * ν * (deriv (F (y.τ s₀)) (lam₀ * x₀) * lam₀)) x₀ :=
        (((hF0_c1.differentiable one_ne_zero (lam₀ * x₀)).hasDerivAt.comp x₀
          ((hasDerivAt_id' x₀).const_mul lam₀)).const_mul (ys₀.q * ν)).congr_deriv (by ring)
      rw [h1.deriv, mul_div_cancel₀ X hlam₀_pos.ne']; ring
    have hq0_pos : 0 < ys₀.q := div_pos hβ0_pos hK0_pos
    have hqνlam0 : 0 < ys₀.q * ν * lam₀ := by positivity
    have hinv_q : (ys₀.q * ν)⁻¹ ≤ 2 * C.Kplus / β₀ := by
      have h1 : β₀ / (2 * C.Kplus) ≤ ys₀.q * ν := by
        change β₀ / (2 * C.Kplus) ≤ β₀ / y.K s₀ * ν
        have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK0_pos]
        have h1' : y.K s₀ ≤ ν * (2 * C.Kplus) := by nlinarith only [hK0_hi, hν1, hKp0]
        nlinarith only [h1', hβ0_pos]
      have := inv_anti₀ (by have := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity) h1
      rwa [inv_div] at this
    have hinit_f : |deriv (ys₀.fullFuel ν ρ F) x₀| ≤ Ngi.eval a₀ * β₀ * (P₀ + a₀ * x₀) := by
      have h := hinitF x₀ (by
        have hP0_eq : (y.state s₀).P ν = P₀ := rfl
        rw [hP0_eq]; exact hKh0_le2.trans hx0_lo)
      have ha0_eq : (y.state s₀).a ν = a₀ := rfl
      have hP0_eq : (y.state s₀).P ν = P₀ := rfl
      rw [ha0_eq, hP0_eq] at h
      exact h
    rw [hd_rel, abs_mul, abs_of_pos hqνlam0] at hinit_f
    have habs_F : |deriv (F (y.τ s₀)) X| ≤ (2 * C.Kplus) * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹)) * lam₀⁻¹ := by
      have h2 := mul_le_mul_of_nonneg_left hinit_f (inv_nonneg.mpr hqνlam0.le)
      rw [← mul_assoc, inv_mul_cancel₀ hqνlam0.ne', one_mul] at h2
      have h3 : (ys₀.q * ν * lam₀)⁻¹ = (ys₀.q * ν)⁻¹ * lam₀⁻¹ := mul_inv _ _
      rw [h3] at h2
      have h4 : (ys₀.q * ν)⁻¹ * (Ngi.eval a₀ * β₀ * (P₀ + a₀ * x₀)) ≤
          2 * C.Kplus * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹)) := by
        have hax : P₀ + a₀ * x₀ ≤ P₀ + a₀ * (4 * C.R * lam₀⁻¹) := by
          have := mul_le_mul_of_nonneg_left hx0_hi (by linarith only [ha0_800] : 0 ≤ a₀); linarith only [this]
        have hNgi0 : 0 ≤ Ngi.eval a₀ := Ngi.eval_nonneg (by linarith only [ha0_800])
        have hP00 : 0 ≤ P₀ := le_trans hβ0_pos.le hP0_lo
        calc (ys₀.q * ν)⁻¹ * (Ngi.eval a₀ * β₀ * (P₀ + a₀ * x₀))
            ≤ (2 * C.Kplus / β₀) * (Ngi.eval a₀ * β₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹))) :=
              mul_le_mul hinv_q (mul_le_mul_of_nonneg_left hax (by positivity)) (by positivity)
                (by have := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity)
          _ = 2 * C.Kplus * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹)) := by field_simp [hβ0_pos.ne']
      calc |deriv (F (y.τ s₀)) X|
          ≤ ((ys₀.q * ν)⁻¹ * (Ngi.eval a₀ * β₀ * (P₀ + a₀ * x₀))) * lam₀⁻¹ := by linarith only [h2]
        _ ≤ (2 * C.Kplus * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹))) * lam₀⁻¹ :=
            mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hlam₀_pos.le)
    have hNgi_all : Ngi.eval a₀ ≤ P_all.eval a₀ := by
      have hP1 : 1 ≤ P_1.eval a₀ := by
        simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
        have := Ng.eval_nonneg (by linarith only [ha0_800]); have := Ngi.eval_nonneg (by linarith only [ha0_800])
        have := Nδ.eval_nonneg (by linarith only [ha0_800]); have := M₀.eval_nonneg (by linarith only [ha0_800]); linarith
      have hle : Ngi.eval a₀ ≤ P_1.eval a₀ := by
        simp only [P_1, PosPoly.eval_add, PosPoly.eval_const]
        have := Ng.eval_nonneg (by linarith only [ha0_800]); have := Nδ.eval_nonneg (by linarith only [ha0_800])
        have := M₀.eval_nonneg (by linarith only [ha0_800]); linarith
      simp only [P_all, PosPoly.eval_mul]
      exact hle.trans (le_mul_of_one_le_right (by linarith only [hP1]) (one_le_mul_of_one_le_of_one_le hP1 hP1))
    have hbr : P₀ + a₀ * (4 * C.R * lam₀⁻¹) ≤ (B₀ + 1) ^ 2 * (1 + 4 * C.R) * Real.exp (B₀ / 2 + 1) := by
      have ha0_B : a₀ ≤ B₀ := by linarith only [ha0_le4, hB0_ge_β0, hlog0_12,
        (show 4 * Real.log β₀ ≤ B₀ by linarith only [(hscale_at s₀ hs0_mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB0_pos])]
      have hP0_B : P₀ ≤ (B₀ + 1) ^ 2 := by
        have ha0_B2 : a₀ + 4 ≤ B₀ / 2 := by linarith only [ha0_le4, (hscale_at s₀ hs0_mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have : β₀ * (a₀ + 4) ≤ B₀ * B₀ := mul_le_mul hB0_ge_β0 (by linarith only [ha0_B2, hB0_pos]) (by linarith only [ha0_800]) hB0_pos.le
        nlinarith only [hP0_hi, this, hB0_pos]
      have he1 : 1 ≤ Real.exp (B₀ / 2 + 1) := Real.one_le_exp (by positivity)
      have h1 : P₀ ≤ (B₀ + 1) ^ 2 * Real.exp (B₀ / 2 + 1) := hP0_B.trans (le_mul_of_one_le_right (by positivity) he1)
      have h2 : a₀ * (4 * C.R * lam₀⁻¹) ≤ (B₀ + 1) ^ 2 * (4 * C.R) * Real.exp (B₀ / 2 + 1) := by
        have ha_sq : a₀ ≤ (B₀ + 1) ^ 2 := by nlinarith only [ha0_B, hB0_pos]
        calc a₀ * (4 * C.R * lam₀⁻¹) ≤ (B₀ + 1) ^ 2 * (4 * C.R * Real.exp (B₀ / 2 + 1)) :=
              mul_le_mul ha_sq (mul_le_mul_of_nonneg_left hlam0_inv (by positivity)) (by positivity) (by positivity)
          _ = (B₀ + 1) ^ 2 * (4 * C.R) * Real.exp (B₀ / 2 + 1) := by ring
      linarith only [h1, h2]
    have hK_fac : 2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2 * Real.exp 2 ≤ Real.exp (B₀ / 4) := by
      have he2 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9.le; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [this, Real.exp_pos 1]
      have hC_ge : 2 * C.Kplus * (1 + 4 * C.R) * 8 ≤ K_const := by
        have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
        have h1 : 1 + 4 * C.R ≤ 4 * (C.R + 1) ^ 4 := by
          have : 1 + C.R ≤ (C.R + 1) ^ 4 := (by linarith only [hR] : 1 + C.R ≤ C.R + 1).trans
            (le_self_pow₀ (by linarith only [hR]) (by norm_num))
          linarith only [this, hR]
        have h2 : 2 * C.Kplus * (1 + 4 * C.R) * 8 ≤ 10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
          have h3 : 2 * C.Kplus * (1 + 4 * C.R) * 8 ≤ 64 * (C.R + 1) ^ 4 * C.Kplus := by nlinarith only [h1, hKp0]
          have h4 : C.Kplus ≤ 1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by
            have hnn : 0 ≤ 1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + 1 := by positivity
            linarith only [hnn]
          nlinarith only [h3, h4, hKp0, show (0 : ℝ) ≤ (C.R + 1) ^ 4 by positivity]
        exact h2.trans hK_ge3
      have hpow : (B₀ + 1) ^ 2 ≤ (B₀ + 1) ^ (d_pol + 8) := pow_le_pow_right₀ (by linarith only [hB0_pos]) (by omega)
      calc 2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2 * Real.exp 2
          ≤ (2 * C.Kplus * (1 + 4 * C.R) * 8) * (B₀ + 1) ^ 2 := by
            have : 0 ≤ 2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2 := by have := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity
            nlinarith only [he2, this]
        _ ≤ K_const * (B₀ + 1) ^ (d_pol + 8) := mul_le_mul hC_ge hpow (by positivity) hKconst_pos.le
        _ ≤ Real.exp (B₀ / 4) := hK_B0_exp
    have hstep : (2 * C.Kplus) * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹)) * lam₀⁻¹ ≤ Real.exp (2 * B₀) := by
      have h1 : Ngi.eval a₀ ≤ Real.exp (B₀ / 4) := hNgi_all.trans hPall0_exp
      calc (2 * C.Kplus) * Ngi.eval a₀ * (P₀ + a₀ * (4 * C.R * lam₀⁻¹)) * lam₀⁻¹
          ≤ (2 * C.Kplus) * Real.exp (B₀ / 4) * ((B₀ + 1) ^ 2 * (1 + 4 * C.R) * Real.exp (B₀ / 2 + 1)) * Real.exp (B₀ / 2 + 1) := by
            have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hbr
              (by have := lt_of_lt_of_le hβ0_pos hP0_lo; positivity) (by positivity)) hlam0_inv (inv_nonneg.mpr hlam₀_pos.le) (by positivity)
        _ = (2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2 * Real.exp 2) * Real.exp (B₀ / 4 + B₀) := by
            have hexp : Real.exp (B₀ / 4) * Real.exp (B₀ / 2 + 1) * Real.exp (B₀ / 2 + 1) =
                Real.exp 2 * Real.exp (B₀ / 4 + B₀) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (2 * C.Kplus) * Real.exp (B₀ / 4) *
                  ((B₀ + 1) ^ 2 * (1 + 4 * C.R) * Real.exp (B₀ / 2 + 1)) * Real.exp (B₀ / 2 + 1)
                = (2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2) *
                  (Real.exp (B₀ / 4) * Real.exp (B₀ / 2 + 1) * Real.exp (B₀ / 2 + 1)) := by ring
              _ = (2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2) *
                  (Real.exp 2 * Real.exp (B₀ / 4 + B₀)) := by rw [hexp]
              _ = (2 * C.Kplus * (1 + 4 * C.R) * (B₀ + 1) ^ 2 * Real.exp 2) * Real.exp (B₀ / 4 + B₀) := by ring
        _ ≤ Real.exp (B₀ / 4) * Real.exp (B₀ / 4 + B₀) := mul_le_mul_of_nonneg_right hK_fac (Real.exp_pos _).le
        _ = Real.exp (3 / 2 * B₀) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (2 * B₀) := Real.exp_le_exp.mpr (by linarith only [hB0_pos])
    exact habs_F.trans (hstep.trans (Real.exp_le_exp.mpr (by linarith only [hB0_le_B])))
  have hL0T_bd : ∀ X ∈ Icc (C.R / 2) (4 * C.R), |deriv (T (y.τ s₀)) X| ≤ Real.exp (2 * B) := by
    intro X hX
    set ys₀ := y.state s₀
    set β₀ := y.β s₀
    set a₀ := refA ν β₀
    set P₀ := refP ν β₀
    set B₀ := ys₀.B ρ
    set lam₀ := ys₀.lam ρ
    set x₀ := X / lam₀
    have hlam₀_pos : 0 < lam₀ := Real.exp_pos _
    have hx0_mem : x₀ ∈ Icc (ys₀.Xi ρ C.R / 2) (4 * ys₀.Xi ρ C.R) := by
      change X / lam₀ ∈ Icc (C.R / lam₀ / 2) (4 * (C.R / lam₀))
      exact ⟨by rw [div_div, mul_comm lam₀ 2, ← div_div]; exact div_le_div_of_nonneg_right hX.1 hlam₀_pos.le,
        by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hX.2 hlam₀_pos.le⟩
    have hx0_ge2 : 2 ≤ x₀ := by linarith only [hx0_mem.1, hXi0_ge4]
    have hT0_c1 : ContDiff ℝ 1 (T (y.τ s₀)) := by
      rcases eq_or_lt_of_le (hctx.τ_mem s₀ hs0_mem).1 with h0 | hpos
      · rw [← h0, show T 0 = T₀ from funext hctx.sol.initial_T]; exact hT₀
      · exact (hctx.sol.contDiffSpace_T _ ⟨hpos, (hctx.τ_mem s₀ hs0_mem).2⟩).of_le (by norm_num)
    have hd_rel : deriv (ys₀.rawZv ν ρ T) x₀ = ys₀.q * lam₀ * deriv (T (y.τ s₀)) X - profW' ν β₀ x₀ := by
      have h1 : HasDerivAt (fun t => ys₀.q * (T (y.τ s₀) (lam₀ * t) - ys₀.Theta ρ))
          (ys₀.q * (deriv (T (y.τ s₀)) (lam₀ * x₀) * lam₀)) x₀ :=
        ((((hT0_c1.differentiable one_ne_zero (lam₀ * x₀)).hasDerivAt.comp x₀
          ((hasDerivAt_id' x₀).const_mul lam₀)).sub_const _).const_mul _).congr_deriv (by ring)
      have h2 : HasDerivAt (profW ν β₀) (profW' ν β₀ x₀) x₀ := by
        have hev : profW ν β₀ =ᶠ[𝓝 x₀] asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) := by
          filter_upwards [Ioi_mem_nhds (by linarith only [hx0_ge2] : 0 < x₀)] with t ht using by unfold profW; rw [abs_of_pos (mem_Ioi.mp ht)]
        have h' := (F_asm0.ode x₀ (by linarith only [hx0_ge2])).2.2.1.congr_of_eventuallyEq hev
        simpa only [profW', show 0 ≤ x₀ by linarith only [hx0_ge2], ↓reduceIte] using h'
      have h3 : deriv (ys₀.rawZv ν ρ T) x₀ = ys₀.q * (deriv (T (y.τ s₀)) (lam₀ * x₀) * lam₀) - profW' ν β₀ x₀ :=
        ((h1.sub h2).add_const ys₀.Wh).deriv
      rw [mul_div_cancel₀ X hlam₀_pos.ne'] at h3
      linarith only [h3]
    have hq0_ge1 : 1 ≤ ys₀.q := by
      change 1 ≤ β₀ / y.K s₀
      have h1 : C.Kplus ≤ β₀ := by
        have bB0 : β_B ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hβ0_s)
        have h2 : C.Kplus + (20 * C.Kh + 800) ^ 2 + 100 ≤ β₀ :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) bB0))
        have hKh0 : 0 ≤ (20 * C.Kh + 800) ^ 2 := sq_nonneg _
        linarith only [h2, hKh0]
      exact (one_le_div hK0_pos).mpr (hK0_hi.trans h1)
    have hinit_t : |deriv (ys₀.rawZv ν ρ T) x₀| ≤
        Ngi.eval a₀ * Nδ.eval a₀ * deltaScale M₀ ρ a₀ β₀ * (1 + x₀) ^ (3 / 2 : ℝ) := by
      have h := hinitT x₀ hx0_mem
      have ha0_eq : (y.state s₀).a ν = a₀ := rfl
      rw [ha0_eq] at h
      exact h
    have h1x_pow : (1 + x₀) ^ (3 / 2 : ℝ) ≤ (1 + x₀) ^ 2 := by
      rw [← Real.rpow_natCast (1 + x₀) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0_ge2]) (by norm_num)
    have hZv0_bd : |deriv (ys₀.rawZv ν ρ T) x₀| ≤ (1 + x₀) ^ 2 :=
      hinit_t.trans ((mul_le_mul_of_nonneg_right htri0_le1 (by positivity)).trans (by linarith only [h1x_pow]))
    have hW'0_bd : |profW' ν β₀ x₀| ≤ 6 := by
      have hhf := (hhf_0 x₀ (hR0_le2.trans hx0_ge2)).2.1
      obtain ⟨w'', _, hw''⟩ := hhf
      have heq : profW' ν β₀ x₀ = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x₀ := by
        unfold profW'; simp [show 0 ≤ x₀ by linarith only [hx0_ge2]]
      rw [heq]
      have h1 : |asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x₀| ≤ 6 / x₀ := by
        have : 0 ≤ x₀ * |w''| := mul_nonneg (by linarith only [hx0_ge2]) (abs_nonneg _)
        linarith only [hw'', this]
      have h2 : 6 / x₀ ≤ 6 := div_le_self (by norm_num) (by linarith only [hx0_ge2])
      exact h1.trans h2
    have hsum : ys₀.q * lam₀ * |deriv (T (y.τ s₀)) X| ≤ (1 + x₀) ^ 2 + 6 := by
      have h1 : ys₀.q * lam₀ * deriv (T (y.τ s₀)) X = deriv (ys₀.rawZv ν ρ T) x₀ + profW' ν β₀ x₀ := by
        linarith only [hd_rel]
      have h2 : |ys₀.q * lam₀ * deriv (T (y.τ s₀)) X| ≤ |deriv (ys₀.rawZv ν ρ T) x₀| + |profW' ν β₀ x₀| := by
        rw [h1]; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (mul_pos (by linarith only [hq0_ge1]) hlam₀_pos)] at h2
      linarith only [h2, hZv0_bd, hW'0_bd]
    -- Clean bound without needing `1 ≤ lam₀⁻¹`:
    have h1x_exp : 1 + x₀ ≤ (1 + 4 * C.R) * Real.exp (B₀ / 2 + 1) := by
      have he1 : 1 ≤ Real.exp (B₀ / 2 + 1) := Real.one_le_exp (by positivity)
      have hx_le : x₀ ≤ 4 * C.R * Real.exp (B₀ / 2 + 1) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right hX.2 (inv_nonneg.mpr hlam₀_pos.le)).trans
          (mul_le_mul_of_nonneg_left hlam0_inv (by positivity))
      linarith only [he1, hx_le]
    have hT_le : |deriv (T (y.τ s₀)) X| ≤ (((1 + 4 * C.R) ^ 2 + 6) * Real.exp 3) * Real.exp (3 / 2 * B₀) := by
      have hdiv : |deriv (T (y.τ s₀)) X| ≤ ((1 + x₀) ^ 2 + 6) * lam₀⁻¹ := by
        have h1 : lam₀ * |deriv (T (y.τ s₀)) X| ≤ ys₀.q * lam₀ * |deriv (T (y.τ s₀)) X| := by
          have := mul_le_mul_of_nonneg_right hq0_ge1 (mul_nonneg hlam₀_pos.le (abs_nonneg (deriv (T (y.τ s₀)) X)))
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right (h1.trans hsum) (inv_nonneg.mpr hlam₀_pos.le)
        rwa [mul_comm lam₀, mul_assoc, mul_inv_cancel₀ hlam₀_pos.ne', mul_one] at h2
      have hsq : (1 + x₀) ^ 2 + 6 ≤ ((1 + 4 * C.R) ^ 2 + 6) * Real.exp (B₀ + 2) := by
        have h1 : (1 + x₀) ^ 2 ≤ (1 + 4 * C.R) ^ 2 * Real.exp (B₀ + 2) := by
          have := pow_le_pow_left₀ (by linarith only [hx0_ge2]) h1x_exp 2
          rwa [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (B₀ / 2 + 1) = B₀ + 2 by push_cast; ring] at this
        have h2 : 6 ≤ 6 * Real.exp (B₀ + 2) := by
          have := Real.one_le_exp (by positivity : 0 ≤ B₀ + 2); linarith only [this]
        linarith only [h1, h2]
      calc |deriv (T (y.τ s₀)) X|
          ≤ (((1 + 4 * C.R) ^ 2 + 6) * Real.exp (B₀ + 2)) * Real.exp (B₀ / 2 + 1) :=
            hdiv.trans (mul_le_mul hsq hlam0_inv (inv_nonneg.mpr hlam₀_pos.le) (by positivity))
        _ = (((1 + 4 * C.R) ^ 2 + 6) * Real.exp 3) * Real.exp (3 / 2 * B₀) := by
            rw [mul_assoc, ← Real.exp_add, show B₀ + 2 + (B₀ / 2 + 1) = 3 + 3 / 2 * B₀ by ring, Real.exp_add]; ring
    have hcoef_le : ((1 + 4 * C.R) ^ 2 + 6) * Real.exp 3 ≤ Real.exp (B₀ / 4) := by
      have he3 : Real.exp 3 ≤ 27 := by
        have := Real.exp_one_lt_d9.le
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith only [this, Real.exp_pos 1]
      have h1 : ((1 + 4 * C.R) ^ 2 + 6) * Real.exp 3 ≤ K_const := by
        have hR4 : (1 + 4 * C.R) ^ 2 + 6 ≤ 32 * (C.R + 1) ^ 4 := by
          have h1' : 1 + C.R ≤ (C.R + 1) ^ 2 := (by linarith only [hR] : 1 + C.R ≤ C.R + 1).trans
            (le_self_pow₀ (by linarith only [hR]) (by norm_num))
          have h2' : (1 + 4 * C.R) ^ 2 ≤ 16 * (C.R + 1) ^ 2 := by nlinarith only [hR]
          have h3' : (C.R + 1) ^ 2 ≤ (C.R + 1) ^ 4 := pow_le_pow_right₀ (by linarith only [hR]) (by norm_num)
          have h4' : 1 ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
          linarith only [h2', h3', h4']
        have hK_ge : 32 * 27 * (C.R + 1) ^ 4 ≤ K_const := by
          have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
          have hpos2 : 0 ≤ |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus := by positivity
          have hle : 32 * 27 * (C.R + 1) ^ 4 ≤
              10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
            nlinarith only [hpos2, show (0 : ℝ) ≤ (C.R + 1) ^ 4 by positivity]
          exact hle.trans hK_ge3
        nlinarith only [hR4, he3, hK_ge, show (0 : ℝ) ≤ (1 + 4 * C.R) ^ 2 + 6 by positivity]
      have hB1 : 1 ≤ (B₀ + 1) ^ (d_pol + 8) := one_le_pow₀ (by linarith only [hB0_pos])
      exact (h1.trans (le_mul_of_one_le_right hKconst_pos.le hB1)).trans hK_B0_exp
    calc |deriv (T (y.τ s₀)) X|
        ≤ Real.exp (B₀ / 4) * Real.exp (3 / 2 * B₀) := hT_le.trans (mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le)
      _ = Real.exp (7 / 4 * B₀) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (by linarith only [hB0_pos, hB0_le_B])
  -- Apply `annulus_physical_gradients` on `[s₀, s]`
  have hgrad_ann : ∀ X ∈ Icc C.R (2 * C.R),
      |deriv (F (y.τ s)) X| ≤ Real.exp ((Ccap ^ ρ + 3) * B) ∧
      |deriv (T (y.τ s)) X| ≤ Real.exp ((Ccap ^ ρ + 3) * B) := by
    intro X hX
    have hbox : ∀ t ∈ Icc s₀ s, ∀ Y ∈ Icc (C.R / 2) (4 * C.R),
        |F (y.τ t) Y| ≤ MF ∧ |T (y.τ t) Y| ≤ MT ∧ |F (y.τ t) Y * expPow ρ (T (y.τ t) Y)| ≤ Hm := by
      intro t ht Y _
      have ht_cc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      have hF0' := (hH2 t ht_cc).2.2 Y
      obtain ⟨hT0', hTcap'⟩ := (hH2 t ht_cc).2.1 Y
      have hFcap := (hwide t ht_cc).2.2 Y
      have hKt_hi' := (hG t ht_cc).2.1
      have hβt0 : 0 < y.β t := by linarith only [hctx.β_gt_one t ht_cc]
      have hKt0 : 0 < y.K t := hctx.K_pos t ht_cc
      have hFle : F (y.τ t) Y ≤ MF := by
        have hqν : 0 < (y.state t).q * ν := mul_pos (div_pos hβt0 hKt0) hν0
        have h1 : F (y.τ t) Y ≤ CF * y.β t / ((y.state t).q * ν) := (le_div_iff₀' hqν).mpr hFcap
        have h2 : CF * y.β t / ((y.state t).q * ν) = CF * y.K t / ν := by
          change CF * y.β t / (y.β t / y.K t * ν) = CF * y.K t / ν
          field_simp [hβt0.ne', hKt0.ne', hν0.ne']
        rw [h2] at h1
        have h3 : CF * y.K t / ν ≤ 2 * CF * C.Kplus := by
          rw [div_le_iff₀ hν0]
          have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
          have h1' : y.K t ≤ 2 * C.Kplus * ν := by nlinarith only [hKt_hi', hν1, h2']
          nlinarith only [h1', hCF]
        exact h1.trans h3
      have hTle : T (y.τ t) Y ≤ MT :=
        hTcap'.trans (mul_le_mul_of_nonneg_left (hmono_TB s hs t ht).2.2.1 hCcap.le)
      have hHle : F (y.τ t) Y * expPow ρ (T (y.τ t) Y) ≤ Hm := by
        unfold expPow Hm
        have hpow : T (y.τ t) Y ^ ρ ≤ Ccap ^ ρ * B := by
          calc T (y.τ t) Y ^ ρ ≤ (Ccap * ys.Theta ρ) ^ ρ := pow_le_pow_left₀ hT0' hTle ρ
            _ = Ccap ^ ρ * ys.Theta ρ ^ ρ := mul_pow _ _ _
            _ = Ccap ^ ρ * B := by rw [hΘ_pow]
        exact mul_le_mul hFle (Real.exp_le_exp.mpr hpow) (Real.exp_pos _).le hMF0
      exact ⟨by rwa [abs_of_nonneg hF0'], by rwa [abs_of_nonneg hT0'],
        by rwa [abs_of_nonneg (mul_nonneg hF0' (by unfold expPow; exact (Real.exp_pos _).le))]⟩
    obtain ⟨hbF, hbT⟩ := hgrad hν1 hν2 hR hctx hF₀ hT₀ hdFc hdTc hs hHm0 (Real.exp_pos _).le (Real.exp_pos _).le
      hbox (fun Y hY => ⟨hL0F_bd Y hY, hL0T_bd Y hY⟩) X hX
    have hsqrt_ge : √(1 / 2) ≤ √ν := Real.sqrt_le_sqrt hν1
    have hsqrt_pos : 0 < √(1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hK_le_exp : K_const * (B + 1) ≤ Real.exp (B / 4) := by
      have h1 : B + 1 ≤ (B + 1) ^ (d_pol + 8) := le_self_pow₀ (by linarith only [hB_pos]) (by omega)
      exact (mul_le_mul_of_nonneg_left h1 hKconst_pos.le).trans hK_B_exp
    have hCcap_nn : 0 ≤ Ccap ^ ρ * B := by positivity
    have h1_le_exp : 1 ≤ Real.exp (Ccap ^ ρ * B) := Real.one_le_exp hCcap_nn
    have h2B_le : Real.exp (2 * B) ≤ Real.exp (2 * B) * Real.exp (Ccap ^ ρ * B) :=
      le_mul_of_one_le_right (Real.exp_pos _).le h1_le_exp
    have hB_le_exp2 : B + 1 ≤ (B + 1) * Real.exp (2 * B) := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    constructor
    · have h1 : Cg * (MF / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B)) / √ν ≤
          (Cg / √(1 / 2)) * (MF / (C.R / 16) + (C.R / 16) * MF + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
        have hnum : MF / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B) ≤
            (MF / (C.R / 16) + (C.R / 16) * MF + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
          have he1 : Real.exp (Ccap ^ ρ * B) ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.exp_le_exp.mpr (by linarith only [hB_pos])
          have he2 : Real.exp (2 * B) ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.exp_le_exp.mpr (by nlinarith only [hCcap_nn])
          have he0 : 1 ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.one_le_exp (by positivity)
          have hMF1 : MF / (C.R / 16) ≤ MF / (C.R / 16) * Real.exp ((Ccap ^ ρ + 2) * B) :=
            le_mul_of_one_le_right (by positivity) he0
          have hHm1 : (C.R / 16) * Hm ≤ (C.R / 16) * MF * Real.exp ((Ccap ^ ρ + 2) * B) := by
            unfold Hm; rw [mul_assoc (C.R / 16)]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hMF0) (by positivity)
          linarith only [hMF1, hHm1, he2]
        calc Cg * (MF / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B)) / √ν
            ≤ Cg * (MF / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B)) / √(1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_ge
          _ = (Cg / √(1 / 2)) * (MF / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B)) := by ring
          _ ≤ (Cg / √(1 / 2)) * ((MF / (C.R / 16) + (C.R / 16) * MF + 1) * Real.exp ((Ccap ^ ρ + 2) * B)) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
          _ = _ := by ring
      have hcoef : (Cg / √(1 / 2)) * (MF / (C.R / 16) + (C.R / 16) * MF + 1) ≤ Real.exp B := by
        have hle : (Cg / √(1 / 2)) * (MF / (C.R / 16) + (C.R / 16) * MF + 1) ≤ K_const := by
          have hcg0 : 0 ≤ Cg / √(1 / 2) := by positivity
          have hrest : 0 ≤ Ccap / (C.R / 16) + 99 := by positivity
          have hsub : (Cg / √(1 / 2)) * (MF / (C.R / 16) + (C.R / 16) * MF + 1) ≤
              (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
                Ccap / (C.R / 16) + 100) := by
            simp only [MF]; nlinarith only [hcg0, hrest]
          exact hsub.trans hK_ge1
        exact (hle.trans (le_mul_of_one_le_right hKconst_pos.le (by linarith only [hB_pos]))).trans
          (hK_le_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos])))
      calc |deriv (F (y.τ s)) X|
          ≤ Real.exp B * Real.exp ((Ccap ^ ρ + 2) * B) := (hbF.trans h1).trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
        _ = Real.exp ((Ccap ^ ρ + 3) * B) := by rw [← Real.exp_add]; congr 1; ring
    · have h1 : Cg * (MT / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B)) ≤
          ((Cg / √(1 / 2)) * (Ccap / (C.R / 16) + (C.R / 16) * MF + 1) * (B + 1)) * Real.exp ((Ccap ^ ρ + 2) * B) := by
        have hCg_div : Cg ≤ Cg / √(1 / 2) := by
          rw [le_div_iff₀ hsqrt_pos]
          have : √(1 / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
          nlinarith only [this, hCg1]
        have hnum : MT / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B) ≤
            (Ccap / (C.R / 16) + (C.R / 16) * MF + 1) * (B + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
          have he1 : Real.exp (Ccap ^ ρ * B) ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.exp_le_exp.mpr (by linarith only [hB_pos])
          have he2 : Real.exp (2 * B) ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.exp_le_exp.mpr (by nlinarith only [hCcap_nn])
          have he0 : 1 ≤ Real.exp ((Ccap ^ ρ + 2) * B) := Real.one_le_exp (by positivity)
          have hB1' : 1 ≤ B + 1 := by linarith only [hB_pos]
          have hMT1 : MT / (C.R / 16) ≤ Ccap / (C.R / 16) * (B + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
            have h1' : MT / (C.R / 16) ≤ Ccap / (C.R / 16) * (B + 1) := by
              unfold MT; rw [mul_div_right_comm]
              exact mul_le_mul_of_nonneg_left (by linarith only [hΘ_le_B]) (by positivity)
            exact h1'.trans (le_mul_of_one_le_right (by positivity) he0)
          have hHm1 : (C.R / 16) * Hm ≤ (C.R / 16) * MF * (B + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
            unfold Hm
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hMF0) (by positivity : 0 ≤ C.R / 16)
            have h2' := le_mul_of_one_le_right (by positivity : 0 ≤ (C.R / 16) * MF) hB1'
            calc (C.R / 16) * (MF * Real.exp (Ccap ^ ρ * B))
                ≤ (C.R / 16) * (MF * Real.exp ((Ccap ^ ρ + 2) * B)) := this
              _ = ((C.R / 16) * MF) * Real.exp ((Ccap ^ ρ + 2) * B) := by ring
              _ ≤ ((C.R / 16) * MF * (B + 1)) * Real.exp ((Ccap ^ ρ + 2) * B) := mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le
          have hE1 : Real.exp (2 * B) ≤ 1 * (B + 1) * Real.exp ((Ccap ^ ρ + 2) * B) := by
            rw [one_mul]; exact he2.trans (le_mul_of_one_le_left (Real.exp_pos _).le hB1')
          linarith only [hMT1, hHm1, hE1]
        calc Cg * (MT / (C.R / 16) + (C.R / 16) * Hm + Real.exp (2 * B))
            ≤ (Cg / √(1 / 2)) * ((Ccap / (C.R / 16) + (C.R / 16) * MF + 1) * (B + 1) * Real.exp ((Ccap ^ ρ + 2) * B)) :=
              mul_le_mul hCg_div hnum (by positivity) (by positivity)
          _ = _ := by ring
      have hcoef : (Cg / √(1 / 2)) * (Ccap / (C.R / 16) + (C.R / 16) * MF + 1) * (B + 1) ≤ Real.exp B := by
        have hle : (Cg / √(1 / 2)) * (Ccap / (C.R / 16) + (C.R / 16) * MF + 1) ≤ K_const := by
          have hcg0 : 0 ≤ Cg / √(1 / 2) := by positivity
          have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
          have hrest : 0 ≤ 2 * CF * C.Kplus / (C.R / 16) + 99 := by positivity
          have hsub : (Cg / √(1 / 2)) * (Ccap / (C.R / 16) + (C.R / 16) * MF + 1) ≤
              (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
                Ccap / (C.R / 16) + 100) := by
            simp only [MF]; nlinarith only [hcg0, hrest]
          exact hsub.trans hK_ge1
        exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
          (hK_le_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos])))
      calc |deriv (T (y.τ s)) X|
          ≤ Real.exp B * Real.exp ((Ccap ^ ρ + 2) * B) := (hbT.trans h1).trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
        _ = Real.exp ((Ccap ^ ρ + 3) * B) := by rw [← Real.exp_add]; congr 1; ring
  -- Step 2: Pointwise envelope on ALL `x ≥ Xi`: `|cutResU' s x| + |cutResV' s x| ≤ exp (C_raw * B) * (1 + x)^2`
  have hfar_ref : ∀ x ≥ Xi,
      |y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
          ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| +
      |y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
          ys.speedE ν ρ * refSdotV ν β x| ≤
        Real.exp (2 * B) * (1 + x) ^ 2 := by
    intro x hx
    have hx4 : 4 ≤ x := hXi_ge4.trans hx
    have hx1 : 1 ≤ x := by linarith only [hx4]
    have hx0 : 0 ≤ x := by linarith only [hx4]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x_sq : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ h1x (by norm_num)
    have h1x_14 : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
    -- `Fa`, `F0`, `SdotU`, `SdotV`, `yh` bounds on `x ≥ Xi ≥ 4`
    obtain ⟨hFaU, hFaV⟩ := hFa_pt x hx0
    have hFaU_bd : |refFaU ν β x| ≤ 30 * P * (1 + x) := by
      unfold refFaU profF'; simp only [hx0, ↓reduceIte, abs_neg]; exact hFaU
    have hFaV_bd : |refFaV ν β x| ≤ 30 * P * (1 + x) := by
      have heq : refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by
        unfold refFaV profW'; simp only [hx0, ↓reduceIte]; ring
      rw [heq, abs_neg]; exact hFaV
    have hf0_pos : 0 ≤ profF ν β x := by
      unfold profF; rw [abs_of_nonneg hx0]; exact (F_asm.fpos x hx0).le
    have hf0_le : profF ν β x ≤ 4 * (1 + x) := by
      unfold profF; rw [abs_of_nonneg hx0]
      exact ((F_asm.f_envelope hx0).2 hx1).trans (mul_le_mul_of_nonneg_left h1x_14 (by norm_num))
    have hF0_bd : |refF0U ν β x| ≤ 4 * (1 + x) := by
      unfold refF0U; rwa [abs_of_nonneg hf0_pos]
    obtain ⟨wd, fd, _, hwd, hfd, _, _, hhot_H6, _, hfd_bd⟩ := hH6_s x hx0
    have hSV_bd : |refSdotV ν β x| ≤ 450 := by
      have heq : refSdotV ν β x = β * wd := by
        unfold refSdotV refDot profW; simp only [abs_of_nonneg hx0]; rw [hwd.deriv]
      rw [heq]; exact (hhot_H6 hx1).1
    have hSU_bd : |refSdotU ν β x| ≤ 40000 * (2 + 6 * Real.log β + |innerC0| + P) * (1 + x) ^ 2 := by
      have heq : refSdotU ν β x = β * fd := by
        unfold refSdotU refDot profF; simp only [abs_of_nonneg hx0]; rw [hfd.deriv]
      rw [heq]
      have hcutZ : cutZ (β * Real.exp (1 / 24)) ≤ 6 * Real.log β + 1 := by
        unfold cutZ
        rw [Real.log_mul hβ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith only []
      have hmax : max 0 (innerC0 + P * (x - 1)) ≤ |innerC0| + P * (1 + x) := by
        refine max_le (by positivity) ?_
        have h1 : innerC0 ≤ |innerC0| := le_abs_self _
        have h2 : P * (x - 1) ≤ P * (1 + x) := mul_le_mul_of_nonneg_left (by linarith only []) hP_pos.le
        linarith only [h1, h2]
      have hfac : 1 + cutZ (β * Real.exp (1 / 24)) + max 0 (innerC0 + P * (x - 1)) ≤
          (2 + 6 * Real.log β + |innerC0| + P) * (1 + x) := by
        have h1 : 1 + cutZ (β * Real.exp (1 / 24)) + |innerC0| ≤ (2 + 6 * Real.log β + |innerC0|) * (1 + x) := by
          have : 0 ≤ 2 + 6 * Real.log β + |innerC0| := by linarith only [hlog12, abs_nonneg innerC0]
          have := le_mul_of_one_le_right this h1x
          linarith only [this, hcutZ]
        linarith only [h1, hmax]
      have hf_eq : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = profF ν β x := by
        unfold profF; rw [abs_of_nonneg hx0]
      have hP_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
      rw [hf_eq, hP_eq] at hfd_bd
      calc |β * fd|
          ≤ 10000 * ((2 + 6 * Real.log β + |innerC0| + P) * (1 + x)) * (4 * (1 + x)) :=
            hfd_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) hf0_le hf0_pos (by positivity))
        _ = 40000 * (2 + 6 * Real.log β + |innerC0| + P) * (1 + x) ^ 2 := by ring
    have hyh_bd : |ys.yh ν x| ≤ (2 * P + 4 * Real.log β + 20) * (1 + x) := by
      have hw_hf := (hhf_s x (hR_le2.trans (by linarith only [hx4]))).1
      change |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x - (2 * Real.log P - 2 * Real.log x)| ≤ Real.log 50 at hw_hf
      have hw_eq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        unfold profW; rw [abs_of_nonneg hx0]
      have hlogx : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos (by linarith only [hx4] : 0 < x)]
      have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hlogP : Real.log P ≤ P := by linarith only [Real.log_le_sub_one_of_pos hP_pos]
      have hlog50 : Real.log 50 ≤ 5 := by
        have h1 : (50 : ℝ) ≤ Real.exp 5 := by
          have he1 := Real.exp_one_gt_d9.le
          have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h5]; have := pow_le_pow_left₀ (by norm_num) he1 5; norm_num at this ⊢; linarith only [this]
        have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
      have hw_abs : |profW ν β x| ≤ 2 * P + 2 * x + 5 := by
        rw [hw_eq]
        have h1 := abs_sub_abs_le_abs_sub (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) (2 * Real.log P - 2 * Real.log x)
        have h2 : |2 * Real.log P - 2 * Real.log x| ≤ 2 * Real.log P + 2 * Real.log x := by
          have := abs_sub (2 * Real.log P) (2 * Real.log x)
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hP1)),
            abs_of_nonneg (mul_nonneg (by norm_num) hlogx0)] at this; exact this
        linarith only [hw_hf, h1, h2, hlogP, hlogx, hlog50]
      have hWh_abs : |ys.Wh| ≤ 4 * Real.log β + 2 := by
        change |calW β + 2 * y.h s| ≤ 4 * Real.log β + 2
        have h1 := abs_add_le (calW β) (2 * y.h s)
        rw [abs_of_nonneg hcalW_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith only [h1, hcalW_hi, hh_le1]
      change |profW ν β x - ys.Wh| ≤ (2 * P + 4 * Real.log β + 20) * (1 + x)
      have htri := abs_sub (profW ν β x) ys.Wh
      have hstep : 2 * P + 2 * x + 5 + (4 * Real.log β + 2) ≤ (2 * P + 4 * Real.log β + 20) * (1 + x) := by
        have hpos : 0 ≤ 2 * P + 4 * Real.log β + 20 := by linarith only [hP_pos, hlog12]
        nlinarith only [hpos, hx0, hP_pos, hlog12]
      linarith only [htri, hw_abs, hWh_abs, hstep]
    -- Combine all six terms
    have hysμ : ys.mu ν = μ := rfl
    have hμ_pos : 0 < ys.mu ν := hysμ.symm ▸ F_asm.hμ.1
    have hμ_le_a4 : 4 * ys.mu ν ≤ a := hysμ.symm ▸ F_asm.hμ.2
    have hc_le1' : |y.cVelOn ν (Icc s₀ s₁) s| ≤ 1 := hc_le1
    have he_nn' : 0 ≤ ys.speedE ν ρ := he_nn
    have he_le1' : ys.speedE ν ρ ≤ 1 := he_le1
    have hb_le1' : |ys.b| ≤ 1 := hb_le1
    have hU_term : |y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
        ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| ≤
        (30 * P + 4 * a + 4 + 40000 * (2 + 6 * Real.log β + |innerC0| + P)) * (1 + x) ^ 2 := by
      have t1 := abs_add_le (y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x)
        (ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))
      have t2 := abs_add_le (y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x) (2 * ys.mu ν * ys.b * refF0U ν β x)
      have t3 := abs_sub (refF0U ν β x) (refSdotU ν β x)
      rw [abs_mul] at t1; rw [abs_mul, abs_mul] at t2
      have h1 : |y.cVelOn ν (Icc s₀ s₁) s| * |refFaU ν β x| ≤ 30 * P * (1 + x) ^ 2 :=
        (mul_le_of_le_one_left (abs_nonneg _) hc_le1').trans
          (hFaU_bd.trans (mul_le_mul_of_nonneg_left h1x_sq (by positivity)))
      have h2 : |2 * ys.mu ν * ys.b| * |refF0U ν β x| ≤ 4 * a * (1 + x) ^ 2 := by
        have hcoef : |2 * ys.mu ν * ys.b| ≤ a := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ_pos.le]
          have h2μ : 2 * ys.mu ν ≤ a := by linarith only [hμ_le_a4, hμ_pos]
          exact (mul_le_of_le_one_right (by linarith only [hμ_pos]) hb_le1').trans h2μ
        exact (mul_le_mul hcoef hF0_bd (abs_nonneg _) ha0.le).trans
          (by have := mul_le_mul_of_nonneg_left h1x_sq (by positivity : (0 : ℝ) ≤ 4 * a); linarith only [this])
      have h3 : |ys.speedE ν ρ| * |refF0U ν β x - refSdotU ν β x| ≤
          (4 + 40000 * (2 + 6 * Real.log β + |innerC0| + P)) * (1 + x) ^ 2 := by
        have he_abs : |ys.speedE ν ρ| ≤ 1 := by rwa [abs_of_nonneg he_nn']
        have hF0_sq : |refF0U ν β x| ≤ 4 * (1 + x) ^ 2 := hF0_bd.trans (mul_le_mul_of_nonneg_left h1x_sq (by norm_num))
        exact (mul_le_of_le_one_left (abs_nonneg _) he_abs).trans (by linarith only [t3, hF0_sq, hSU_bd])
      linarith only [t1, t2, h1, h2, h3]
    have hV_term : |y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
        ys.speedE ν ρ * refSdotV ν β x| ≤
        (30 * P + (2 * a + 1) * (2 * P + 4 * Real.log β + 20) + 450) * (1 + x) ^ 2 := by
      have t1 := abs_sub (y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x)
        (ys.speedE ν ρ * refSdotV ν β x)
      have t2 := abs_add_le (y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x) (ys.eps ν ρ * ys.yh ν x)
      rw [abs_mul] at t1; rw [abs_mul, abs_mul] at t2
      have h1 : |y.cVelOn ν (Icc s₀ s₁) s| * |refFaV ν β x| ≤ 30 * P * (1 + x) ^ 2 :=
        (mul_le_of_le_one_left (abs_nonneg _) hc_le1').trans
          (hFaV_bd.trans (mul_le_mul_of_nonneg_left h1x_sq (by positivity)))
      have heps_nn' : 0 ≤ ys.eps ν ρ := heps_nn
      have heps_le' : ys.eps ν ρ ≤ 2 * a + 1 := heps_le10
      have h2 : |ys.eps ν ρ| * |ys.yh ν x| ≤ (2 * a + 1) * (2 * P + 4 * Real.log β + 20) * (1 + x) ^ 2 := by
        rw [abs_of_nonneg heps_nn']
        have h2a := mul_le_mul heps_le' hyh_bd (abs_nonneg _) (by positivity)
        have h2b := mul_le_mul_of_nonneg_left h1x_sq (by positivity : 0 ≤ (2 * a + 1) * (2 * P + 4 * Real.log β + 20))
        linarith only [h2a, h2b]
      have h3 : |ys.speedE ν ρ| * |refSdotV ν β x| ≤ 450 * (1 + x) ^ 2 := by
        have he_abs : |ys.speedE ν ρ| ≤ 1 := by rwa [abs_of_nonneg he_nn']
        have h1sq : (1 : ℝ) ≤ (1 + x) ^ 2 := one_le_pow₀ h1x
        exact (mul_le_of_le_one_left (abs_nonneg _) he_abs).trans (hSV_bd.trans (by linarith only [h1sq]))
      linarith only [t1, t2, h1, h2, h3]
    have hP_B2 : P ≤ B ^ 2 := by
      have ha_B2 : a + 4 ≤ B := by linarith only [ha_le4, h4log_B2, hB_pos]
      have := mul_le_mul hB_ge_β ha_B2 (by linarith only [ha800]) hB_pos.le
      nlinarith only [hP_hi, this]
    have htot_coef : (30 * P + 4 * a + 4 + 40000 * (2 + 6 * Real.log β + |innerC0| + P)) +
        (30 * P + (2 * a + 1) * (2 * P + 4 * Real.log β + 20) + 450) ≤ Real.exp (2 * B) := by
      have h1 : (30 * P + 4 * a + 4 + 40000 * (2 + 6 * Real.log β + |innerC0| + P)) +
          (30 * P + (2 * a + 1) * (2 * P + 4 * Real.log β + 20) + 450) ≤ 10 ^ 6 * (1 + |innerC0|) * (B + 1) ^ 3 := by
        have hlogB : Real.log β ≤ B := by linarith only [h4log_B2, hB_pos]
        have haB : a ≤ B := by linarith only [ha_le4, h4log_B2, hB_pos]
        have hB1 : 1 ≤ (B + 1) ^ 3 := one_le_pow₀ (by linarith only [hB_pos])
        have hBB : B ≤ (B + 1) ^ 3 := (by linarith only [hB_pos] : B ≤ B + 1).trans (le_self_pow₀ (by linarith only [hB_pos]) (by norm_num))
        have hP2' : P ≤ (B + 1) ^ 2 := by nlinarith only [hP_B2, hB_pos]
        have hP3' : P ≤ (B + 1) ^ 3 := hP2'.trans (pow_le_pow_right₀ (by linarith only [hB_pos]) (by norm_num))
        have hprod : (2 * a + 1) * (2 * P + 4 * Real.log β + 20) ≤ 52 * (B + 1) ^ 3 := by
          have f1 : 2 * a + 1 ≤ 2 * (B + 1) := by linarith only [haB]
          have f2 : 2 * P + 4 * Real.log β + 20 ≤ 26 * (B + 1) ^ 2 := by
            have hB2_1 : 1 ≤ (B + 1) ^ 2 := one_le_pow₀ (by linarith only [hB_pos])
            have hB2_B : B ≤ (B + 1) ^ 2 := by nlinarith only [hB_pos]
            nlinarith only [hP2', hlogB, hB2_1, hB2_B]
          have := mul_le_mul f1 f2 (by positivity) (by positivity)
          have e : 2 * (B + 1) * (26 * (B + 1) ^ 2) = 52 * (B + 1) ^ 3 := by ring
          linarith only [this, e]
        nlinarith only [hlogB, haB, hB1, hBB, hP3', hprod, abs_nonneg innerC0]
      have h2 : 10 ^ 6 * (1 + |innerC0|) ≤ K_const := by
        have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
        have hR4 : 1 ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
        have hpos2 : 0 ≤ C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by positivity
        have hsub : 10 ^ 6 * (1 + |innerC0|) ≤
            10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
          have h1' : 10 ^ 6 ≤ 10 ^ 6 * (C.R + 1) ^ 4 := le_mul_of_one_le_right (by norm_num) hR4
          have h2'' : 1 + |innerC0| ≤ 1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by
            linarith only [hpos2]
          exact mul_le_mul h1' h2'' (by positivity) (by positivity)
        exact hsub.trans hK_ge3
      have hpow : (B + 1) ^ 3 ≤ (B + 1) ^ (d_pol + 8) := pow_le_pow_right₀ (by linarith only [hB_pos]) (by omega)
      exact h1.trans ((mul_le_mul h2 hpow (by positivity) hKconst_pos.le).trans
        (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
    calc _ ≤ ((30 * P + 4 * a + 4 + 40000 * (2 + 6 * Real.log β + |innerC0| + P)) +
            (30 * P + (2 * a + 1) * (2 * P + 4 * Real.log β + 20) + 450)) * (1 + x) ^ 2 := by linarith only [hU_term, hV_term]
      _ ≤ Real.exp (2 * B) * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right htot_coef (sq_nonneg _)
  -- Full pointwise bound on `x ≥ Xi`
  have hpt_far : ∀ x ≥ Xi,
      |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
        Real.exp (C_raw * B) * (1 + x) ^ 2 := by
    intro x hx
    have hx4 : 4 ≤ x := hXi_ge4.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx4]
    have h1x_sq : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx0])
    have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
    have hchi_bd := hχ.2.2.1 (ys.lam ρ * x)
    have h1mchi : |1 - χ (ys.lam ρ * x)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith only [hchi_bd.2])]; linarith only [hchi_bd.1]
    rcases le_or_gt x (2 * Xi) with hx2 | hx2
    · -- Annulus `x ∈ [Xi, 2 * Xi]`
      have hX_mem : ys.lam ρ * x ∈ Icc C.R (2 * C.R) := by
        unfold Xi ChartState.Xi at hx hx2
        exact ⟨(div_le_iff₀' hlam_pos).mp hx, by rw [← mul_div_assoc] at hx2; exact (le_div_iff₀' hlam_pos).mp hx2⟩
      obtain ⟨hdF_bd, hdT_bd⟩ := hgrad_ann (ys.lam ρ * x) hX_mem
      -- Bound `Zu`, `Zv`, `deriv Zu`, `deriv Zv` on `[Xi, 2 * Xi]`
      have h2Xi_le : 2 * Xi ≤ 2 * C.R * Real.exp (B / 2 + 1) := by
        unfold Xi ChartState.Xi; rw [← mul_div_assoc, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hlam_inv (by positivity)
      have hx_exp : 1 + x ≤ (1 + 2 * C.R) * Real.exp (B / 2 + 1) := by
        have he1 : 1 ≤ Real.exp (B / 2 + 1) := Real.one_le_exp (by positivity)
        linarith only [hx2, h2Xi_le, he1]
      have hf0_le : profF ν β x ≤ 4 * (1 + x) := by
        unfold profF; rw [abs_of_nonneg hx0]
        have h14 : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx0]) (by norm_num : (1 : ℝ) / 4 ≤ 1)
          rwa [Real.rpow_one] at this
        exact ((F_asm.f_envelope hx0).2 (by linarith only [hx4])).trans (mul_le_mul_of_nonneg_left h14 (by norm_num))
      have hf0_nn : 0 ≤ profF ν β x := by unfold profF; rw [abs_of_nonneg hx0]; exact (F_asm.fpos x hx0).le
      have hZu_bd : |ys.rawZu ν ρ F x| ≤ Real.exp (2 * B) := by
        have hF_nn : 0 ≤ ys.fullFuel ν ρ F x := mul_nonneg (mul_nonneg (div_nonneg hβ_pos.le hK_pos.le) hν0.le)
          ((hH2 s hs).2.2 (ys.lam ρ * x))
        have hF_hi : ys.fullFuel ν ρ F x ≤ CF * β := (hwide s hs).2.2 (ys.lam ρ * x)
        have htri : |ys.rawZu ν ρ F x| ≤ CF * β + 4 * (1 + x) := by
          have hraw : ys.rawZu ν ρ F x = ys.fullFuel ν ρ F x - profF ν β x := by
            unfold ChartState.rawZu ChartState.fullFuel; simp only [hysβ]
          rw [hraw]
          exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hF_nn]) (by rwa [abs_of_nonneg hf0_nn]))
        have h1 : CF * β + 4 * (1 + x) ≤ (CF + 4 * (1 + 2 * C.R)) * (B + 1) * Real.exp (B / 2 + 1) := by
          have he1 : 1 ≤ Real.exp (B / 2 + 1) := Real.one_le_exp (by positivity)
          have hB1' : 1 ≤ B + 1 := by linarith only [hB_pos]
          have hCFb : CF * β ≤ CF * (B + 1) * Real.exp (B / 2 + 1) := by
            have h1' : CF * β ≤ CF * (B + 1) := by nlinarith only [hB_ge_β, hCF]
            exact h1'.trans (le_mul_of_one_le_right (by positivity) he1)
          have h4x : 4 * (1 + x) ≤ 4 * (1 + 2 * C.R) * (B + 1) * Real.exp (B / 2 + 1) := by
            have := mul_le_mul_of_nonneg_left hx_exp (by norm_num : (0 : ℝ) ≤ 4)
            have h2' := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * (1 + 2 * C.R)) hB1'
            calc 4 * (1 + x) ≤ (4 * (1 + 2 * C.R)) * Real.exp (B / 2 + 1) := by linarith only [this]
              _ ≤ (4 * (1 + 2 * C.R) * (B + 1)) * Real.exp (B / 2 + 1) := mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le
          linarith only [hCFb, h4x]
        have hK_le : (CF + 4 * (1 + 2 * C.R)) * Real.exp 1 ≤ K_const := by
          have he1 := Real.exp_one_lt_d9.le
          have h1' := C.hKminus_pos
          have hR2 : 1 ≤ C.R ^ 2 + C.R + 1 := by nlinarith only [hR]
          have hM1 : 1 ≤ Mχ1 + Mχ2 + 1 := by linarith only [hMχ1, hMχ2]
          have hCF_le : CF * 3 ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by
            have hkm : 0 ≤ 2 / C.Kminus := by positivity
            have h1'' : CF * 3 ≤ 2 / C.Kminus + 4 * CF + 100 := by linarith only [hkm, hCF]
            have h3'' : CF * 3 ≤ (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) :=
              h1''.trans (le_mul_of_one_le_left (by positivity) hR2)
            exact h3''.trans (by
              calc (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)
                  ≤ (Mχ1 + Mχ2 + 1) * ((C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)) :=
                    le_mul_of_one_le_left (by positivity) hM1
                _ = (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by ring)
          have hR4 : 1 + 2 * C.R ≤ 2 * (C.R + 1) ^ 4 := by
            have : C.R + 1 ≤ (C.R + 1) ^ 4 := le_self_pow₀ (by linarith only [hR]) (by norm_num)
            linarith only [this, hR]
          have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
          have hpos3 : 0 ≤ |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus := by positivity
          have hR_le : 4 * (1 + 2 * C.R) * 3 ≤
              10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
            nlinarith only [hR4, hpos3, show (0 : ℝ) ≤ (C.R + 1) ^ 4 by positivity]
          have hsum_le : (CF + 4 * (1 + 2 * C.R)) * Real.exp 1 ≤
              (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
              10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
            have : 0 ≤ CF + 4 * (1 + 2 * C.R) := by positivity
            have he3 : Real.exp 1 ≤ 3 := by linarith only [he1]
            nlinarith only [he3, this, hCF_le, hR_le]
          exact hsum_le.trans hK_ge23
        have hstep : (CF + 4 * (1 + 2 * C.R)) * (B + 1) * Real.exp (B / 2 + 1) ≤ Real.exp (2 * B) := by
          have hpow : B + 1 ≤ (B + 1) ^ (d_pol + 8) := le_self_pow₀ (by linarith only [hB_pos]) (by omega)
          calc (CF + 4 * (1 + 2 * C.R)) * (B + 1) * Real.exp (B / 2 + 1)
              = ((CF + 4 * (1 + 2 * C.R)) * Real.exp 1 * (B + 1)) * Real.exp (B / 2) := by rw [Real.exp_add]; ring
            _ ≤ (K_const * (B + 1) ^ (d_pol + 8)) * Real.exp (B / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hK_le hpow (by positivity) hKconst_pos.le) (Real.exp_pos _).le
            _ ≤ Real.exp (B / 4) * Real.exp (B / 2) := mul_le_mul_of_nonneg_right hK_B_exp (Real.exp_pos _).le
            _ = Real.exp (3 / 4 * B) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (by linarith only [hB_pos])
        exact htri.trans (h1.trans hstep)
      -- Bound `-B ≤ ys.yh ν x ≤ B` on `[Xi, 2 * Xi]` using `hot_flat_reference_family`
      have hE_hf : P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ 50 * P ^ 2 / x ^ 2 := by
        have hw_hf := (hhf_s x (hR_le2.trans (by linarith only [hx4]))).1
        change |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x - (2 * Real.log P - 2 * Real.log x)| ≤ Real.log 50 at hw_hf
        have hw_eq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          unfold profW; rw [abs_of_nonneg hx0]
        unfold profEvalE; rw [hw_eq]
        have hlo : 2 * Real.log P - 2 * Real.log x - Real.log 50 ≤ asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          linarith only [(abs_le.mp hw_hf).1]
        have hhi : asmW canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 2 * Real.log P - 2 * Real.log x + Real.log 50 := by
          linarith only [(abs_le.mp hw_hf).2]
        have hexp_lo : Real.exp (2 * Real.log P - 2 * Real.log x - Real.log 50) = P ^ 2 / (50 * x ^ 2) := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 50),
            show 2 * Real.log P = ((2 : ℕ) : ℝ) * Real.log P by norm_num, Real.exp_nat_mul, Real.exp_log hP_pos,
            show 2 * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hx4])]
          rw [div_div, mul_comm 50]
        have hexp_hi : Real.exp (2 * Real.log P - 2 * Real.log x + Real.log 50) = 50 * P ^ 2 / x ^ 2 := by
          rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 50),
            show 2 * Real.log P = ((2 : ℕ) : ℝ) * Real.log P by norm_num, Real.exp_nat_mul, Real.exp_log hP_pos,
            show 2 * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hx4])]
          ring
        exact ⟨hexp_lo ▸ Real.exp_le_exp.mpr hlo, (Real.exp_le_exp.mpr hhi).trans_eq hexp_hi⟩
      have hyh_bounds : -B ≤ ys.yh ν x ∧ ys.yh ν x ≤ B := by
        have hw_hf := (hhf_s x (hR_le2.trans (by linarith only [hx4]))).1
        change |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x - (2 * Real.log P - 2 * Real.log x)| ≤ Real.log 50 at hw_hf
        have hw_eq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          unfold profW; rw [abs_of_nonneg hx0]
        have hlog50 : Real.log 50 ≤ 5 := by
          have h1 : (50 : ℝ) ≤ Real.exp 5 := by
            have he1 := Real.exp_one_gt_d9.le
            have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h5]; have := pow_le_pow_left₀ (by norm_num) he1 5; norm_num at this ⊢; linarith only [this]
          have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
        have hlogx_hi : Real.log x ≤ Real.log (2 * C.R) - ((calW β - B) / 2 + y.h s) := by
          have h1 : x ≤ 2 * C.R / ys.lam ρ := by unfold Xi ChartState.Xi at hx2; rw [← mul_div_assoc] at hx2; exact hx2
          have h2 := Real.log_le_log (by linarith only [hx4]) h1
          unfold ChartState.lam at h2
          rwa [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
        have hlogP_ge_R : Real.log 50 + 2 * Real.log (2 * C.R) ≤ 2 * Real.log P := by
          have hβR : 100 * C.R ≤ β := by
            have hβ_B : β_B ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_s)
            have h1 : 100 * (C.R + 1) + 16 * |Real.log (C.R / 4)| + 16 * |Real.log C.R| + 400 * C.Kh + 400 ≤ β :=
              (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_B)))
            have hKh' := C.hKh; have hKf' := C.hKf
            linarith only [h1, hR, abs_nonneg (Real.log (C.R / 4)), abs_nonneg (Real.log C.R), hKh', hKf']
          have hsq : 50 * (2 * C.R) ^ 2 ≤ P ^ 2 := by nlinarith only [hβR, hP_lo, hR]
          have h1 := Real.log_le_log (by positivity : 0 < 50 * (2 * C.R) ^ 2) hsq
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
          push_cast at h1; exact h1
        change -B ≤ profW ν β x - (calW β + 2 * y.h s) ∧ profW ν β x - (calW β + 2 * y.h s) ≤ B
        rw [hw_eq]
        constructor
        · linarith only [(abs_le.mp hw_hf).1, hlogx_hi, hlogP_ge_R]
        · have hlogP_hi : Real.log P ≤ 2 * Real.log β := by
            have h1 : P ≤ β ^ 2 := by
              have haB : a + 4 ≤ β := by
                have h2 := h4log_B2; have h1' : 200 * Real.log β ≤ β := by
                  have h12 : Real.exp 12 ≤ β := by rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr hlog12
                  have hsq1 : (400 : ℝ) ^ 2 ≤ Real.exp 12 := by
                    have he1 := Real.exp_one_gt_d9.le
                    have h12' : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
                    rw [h12']; have := pow_le_pow_left₀ (by norm_num) he1 12; norm_num at this ⊢; linarith only [this]
                  have hsq2 : 400 ≤ √β := by
                    rw [show (400 : ℝ) = √(400 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
                    exact Real.sqrt_le_sqrt (hsq1.trans h12)
                  have hl : Real.log β ≤ 2 * √β := by
                    have h1'' : Real.log β = 2 * Real.log √β := by
                      rw [← Real.log_rpow (Real.sqrt_pos.mpr hβ_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                        Real.rpow_natCast, Real.sq_sqrt hβ_pos.le]
                    linarith only [h1'', Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβ_pos)]
                  nlinarith only [hl, hsq2, Real.mul_self_sqrt hβ_pos.le]
                linarith only [ha_le4, h1', hlog12]
              nlinarith only [hP_hi, haB, hβ_pos]
            have h2 := Real.log_le_log hP_pos h1; rw [Real.log_pow] at h2; push_cast at h2; exact h2
          have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx4])
          linarith only [(abs_le.mp hw_hf).2, hlogP_hi, hlog50, hlogx0, hcalW_nn, (abs_le.mp hh_le1).1, h4log_B2, hlog12]
      have hZv_bd : |ys.rawZv ν ρ T x| ≤ ((Ccap + 1) * (ρ : ℝ) + 1) * B := by
        obtain ⟨hT0', hTcap'⟩ := (hH2 s hs).2.1 (ys.lam ρ * x)
        have hq0 : 0 < ys.q := div_pos hβ_pos hK_pos
        have h1 : |ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ)| ≤ (Ccap + 1) * (ρ : ℝ) * B := by
          rw [abs_mul, abs_of_pos hq0]
          have hsub : |T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ| ≤ (Ccap + 1) * ys.Theta ρ :=
            abs_le.mpr ⟨by nlinarith only [hT0', hCcap, hΘ_pos], by linarith only [hTcap', hΘ_pos]⟩
          calc ys.q * |T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ|
              ≤ ys.q * ((Ccap + 1) * ys.Theta ρ) := mul_le_mul_of_nonneg_left hsub hq0.le
            _ = (Ccap + 1) * (ys.q * ys.Theta ρ) := by ring
            _ = (Ccap + 1) * (ρ : ℝ) * B := by rw [hqΘ]; ring
        have h2 : |ys.yh ν x| ≤ B := abs_le.mpr hyh_bounds
        have heq : ys.rawZv ν ρ T x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - ys.yh ν x := by
          have hysτ : ys.τ = y.τ s := rfl
          unfold ChartState.rawZv ChartState.yh; rw [hysτ]; ring
        rw [heq]; linarith only [abs_sub (ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ)) (ys.yh ν x), h1, h2]
      -- Bound `deriv Zu` and `deriv Zv` on `[Xi, 2 * Xi]`
      have hFT_c1 : ContDiff ℝ 1 (F (y.τ s)) ∧ ContDiff ℝ 1 (T (y.τ s)) := by
        rcases eq_or_lt_of_le (hctx.τ_mem s hs).1 with h0 | hpos
        · rw [← h0, show F 0 = F₀ from funext hctx.sol.initial_F, show T 0 = T₀ from funext hctx.sol.initial_T]
          exact ⟨hF₀, hT₀⟩
        · have hm : y.τ s ∈ Ioo 0 τmax := ⟨hpos, (hctx.τ_mem s hs).2⟩
          exact ⟨(hctx.sol.contDiffSpace_F _ hm).of_le (by norm_num),
            (hctx.sol.contDiffSpace_T _ hm).of_le (by norm_num)⟩
      have hdZu_bd : |deriv (ys.rawZu ν ρ F) x| ≤ Real.exp ((Ccap ^ ρ + 4) * B) := by
        have hd : deriv (ys.rawZu ν ρ F) x = ys.q * ν * ys.lam ρ * deriv (F (y.τ s)) (ys.lam ρ * x) - profF' ν β x := by
          have h1 : HasDerivAt (fun t => ys.q * ν * F (y.τ s) (ys.lam ρ * t))
              (ys.q * ν * (deriv (F (y.τ s)) (ys.lam ρ * x) * ys.lam ρ)) x :=
            (((hFT_c1.1.differentiable one_ne_zero (ys.lam ρ * x)).hasDerivAt.comp x
              ((hasDerivAt_id' x).const_mul (ys.lam ρ))).const_mul _).congr_deriv (by ring)
          have h2 : HasDerivAt (profF ν β) (profF' ν β x) x := by
            have hev : profF ν β =ᶠ[𝓝 x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
              filter_upwards [Ioi_mem_nhds (by linarith only [hx4] : 0 < x)] with t ht using by unfold profF; rw [abs_of_pos (mem_Ioi.mp ht)]
            have h' := (F_asm.ode x hx0).1.congr_of_eventuallyEq hev
            simpa only [profF', hx0, ↓reduceIte] using h'
          have hfun : ys.rawZu ν ρ F = (fun t => ys.q * ν * F (y.τ s) (ys.lam ρ * t)) - profF ν β :=
            funext fun t => by unfold ChartState.rawZu; simp only [Pi.sub_apply, hysβ]; rfl
          rw [hfun, (h1.sub h2).deriv]; ring
        have hpf'_bd : |profF' ν β x| ≤ 30 * P * (1 + x) := by
          have h1 := (hFa_pt x hx0).1
          rw [abs_mul, abs_of_pos (by linarith only [hx4] : 0 < x)] at h1
          have h2 : |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ x * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| :=
            le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hx4])
          unfold profF'; simp only [hx0, ↓reduceIte]; exact h2.trans h1
        have hqlam : ys.q * ν * ys.lam ρ ≤ (2 / C.Kminus) * C.R * B := by
          unfold ChartState.q
          have hq : β / y.K s ≤ 2 / C.Kminus * B := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hK_pos C.hKminus_pos]
            have := mul_le_mul hB_ge_β hK_lo (by linarith only [C.hKminus_pos] : 0 ≤ C.Kminus / 2) hB_pos.le
            nlinarith only [this, hB_pos, hK_pos]
          have hνlam : ν * ys.lam ρ ≤ C.R := by nlinarith only [hlam_le, hν2, hlam_pos]
          calc β / y.K s * ν * ys.lam ρ = (β / y.K s) * (ν * ys.lam ρ) := by ring
            _ ≤ (2 / C.Kminus * B) * C.R := mul_le_mul hq hνlam (by positivity) (by have := C.hKminus_pos; positivity)
            _ = (2 / C.Kminus) * C.R * B := by ring
        rw [hd]
        have h1 : |ys.q * ν * ys.lam ρ * deriv (F (y.τ s)) (ys.lam ρ * x)| ≤
            ((2 / C.Kminus) * C.R * B) * Real.exp ((Ccap ^ ρ + 3) * B) := by
          have hq_pos : 0 < ys.q := div_pos hβ_pos hK_pos
          rw [abs_mul, abs_of_pos (by positivity : 0 < ys.q * ν * ys.lam ρ)]
          exact mul_le_mul hqlam hdF_bd (abs_nonneg _) (by have := C.hKminus_pos; positivity)
        have h2 : 30 * P * (1 + x) ≤ (30 * (1 + 2 * C.R) * (B + 1) ^ 2 * Real.exp 1) * Real.exp (B / 2) := by
          have hP_B2 : P ≤ (B + 1) ^ 2 := by
            have ha_B2 : a + 4 ≤ B := by linarith only [ha_le4, h4log_B2, hB_pos]
            have := mul_le_mul hB_ge_β ha_B2 (by linarith only [ha800]) hB_pos.le; nlinarith only [hP_hi, this, hB_pos]
          calc 30 * P * (1 + x) ≤ 30 * (B + 1) ^ 2 * ((1 + 2 * C.R) * Real.exp (B / 2 + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP_B2 (by norm_num)) hx_exp (by positivity) (by positivity)
            _ = (30 * (1 + 2 * C.R) * (B + 1) ^ 2 * Real.exp 1) * Real.exp (B / 2) := by rw [Real.exp_add]; ring
        have hcoef : (2 / C.Kminus) * C.R * B + 30 * (1 + 2 * C.R) * (B + 1) ^ 2 * Real.exp 1 ≤ Real.exp B := by
          have hK_ge : (2 / C.Kminus) * C.R + 30 * (1 + 2 * C.R) * Real.exp 1 ≤ K_const := by
            have he1 := Real.exp_one_lt_d9.le
            have h1' := C.hKminus_pos; have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
            have hR4 : 1 + 2 * C.R ≤ 2 * (C.R + 1) ^ 4 := by
              have : C.R + 1 ≤ (C.R + 1) ^ 4 := le_self_pow₀ (by linarith only [hR]) (by norm_num); linarith only [this, hR]
            have ha1 : (2 / C.Kminus) * C.R ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by
              have hM1 : 1 ≤ Mχ1 + Mχ2 + 1 := by linarith only [hMχ1, hMχ2]
              have hR1 : C.R ≤ C.R ^ 2 + C.R + 1 := by nlinarith only [hR]
              have hK1 : 2 / C.Kminus ≤ 2 / C.Kminus + 4 * CF + 100 := by linarith only [hCF]
              have hkm : 0 ≤ 2 / C.Kminus := by positivity
              have hprod : C.R * (2 / C.Kminus) ≤ (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) :=
                mul_le_mul hR1 hK1 hkm (by positivity)
              exact (by linarith only [hprod] : (2 / C.Kminus) * C.R ≤ (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)).trans
                (by
                  calc (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)
                      ≤ (Mχ1 + Mχ2 + 1) * ((C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)) :=
                        le_mul_of_one_le_left (by positivity) hM1
                    _ = (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by ring)
            have ha2 : 30 * (1 + 2 * C.R) * Real.exp 1 ≤
                10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
              have hpos3 : 0 ≤ |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus := by positivity
              nlinarith only [he1, hR4, hpos3, show (0 : ℝ) ≤ (C.R + 1) ^ 4 by positivity, hR]
            exact (add_le_add ha1 ha2).trans hK_ge23
          have hB2 : B ≤ (B + 1) ^ 2 := by nlinarith only [hB_pos]
          have hpow : (B + 1) ^ 2 ≤ (B + 1) ^ (d_pol + 8) := pow_le_pow_right₀ (by linarith only [hB_pos]) (by omega)
          have h1' : (2 / C.Kminus) * C.R * B + 30 * (1 + 2 * C.R) * (B + 1) ^ 2 * Real.exp 1 ≤
              ((2 / C.Kminus) * C.R + 30 * (1 + 2 * C.R) * Real.exp 1) * (B + 1) ^ 2 := by
            have : 0 ≤ (2 / C.Kminus) * C.R := by have := C.hKminus_pos; positivity
            nlinarith only [hB2, this]
          exact h1'.trans ((mul_le_mul hK_ge hpow (by positivity) hKconst_pos.le).trans
            (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
        have he_le : Real.exp (B / 2) ≤ Real.exp ((Ccap ^ ρ + 3) * B) := Real.exp_le_exp.mpr (by nlinarith only [hB_pos, show (0 : ℝ) ≤ Ccap ^ ρ by positivity])
        calc |ys.q * ν * ys.lam ρ * deriv (F (y.τ s)) (ys.lam ρ * x) - profF' ν β x|
            ≤ ((2 / C.Kminus) * C.R * B + 30 * (1 + 2 * C.R) * (B + 1) ^ 2 * Real.exp 1) * Real.exp ((Ccap ^ ρ + 3) * B) := by
              have h2' := h2.trans (mul_le_mul_of_nonneg_left he_le (by positivity))
              have htri := abs_sub (ys.q * ν * ys.lam ρ * deriv (F (y.τ s)) (ys.lam ρ * x)) (profF' ν β x)
              linarith only [htri, h1, hpf'_bd, h2']
          _ ≤ Real.exp B * Real.exp ((Ccap ^ ρ + 3) * B) := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
          _ = Real.exp ((Ccap ^ ρ + 4) * B) := by rw [← Real.exp_add]; congr 1; ring
      have hdZv_bd : |deriv (ys.rawZv ν ρ T) x| ≤ Real.exp ((Ccap ^ ρ + 4) * B) := by
        have hd : deriv (ys.rawZv ν ρ T) x = ys.q * ys.lam ρ * deriv (T (y.τ s)) (ys.lam ρ * x) - profW' ν β x := by
          have h1 : HasDerivAt (fun t => ys.q * (T (y.τ s) (ys.lam ρ * t) - ys.Theta ρ))
              (ys.q * (deriv (T (y.τ s)) (ys.lam ρ * x) * ys.lam ρ)) x :=
            ((((hFT_c1.2.differentiable one_ne_zero (ys.lam ρ * x)).hasDerivAt.comp x
              ((hasDerivAt_id' x).const_mul (ys.lam ρ))).sub_const _).const_mul _).congr_deriv (by ring)
          have h2 : HasDerivAt (profW ν β) (profW' ν β x) x := by
            have hev : profW ν β =ᶠ[𝓝 x] asmW canonK canonK' β ν (mZero canonK canonK' β ν) := by
              filter_upwards [Ioi_mem_nhds (by linarith only [hx4] : 0 < x)] with t ht using by unfold profW; rw [abs_of_pos (mem_Ioi.mp ht)]
            have h' := (F_asm.ode x hx0).2.2.1.congr_of_eventuallyEq hev
            simpa only [profW', hx0, ↓reduceIte] using h'
          have hfun : ys.rawZv ν ρ T = fun t => ((fun u => ys.q * (T (y.τ s) (ys.lam ρ * u) - ys.Theta ρ)) - profW ν β) t + ys.Wh :=
            funext fun t => by unfold ChartState.rawZv; simp only [Pi.sub_apply, hysβ]; rfl
          rw [hfun, ((h1.sub h2).add_const ys.Wh).deriv]; ring
        have hpw'_bd : |profW' ν β x| ≤ 6 := by
          obtain ⟨w'', _, hw''⟩ := (hhf_s x (hR_le2.trans (by linarith only [hx4]))).2.1
          have heq : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
            unfold profW'; simp only [hx0, ↓reduceIte]
          rw [heq]
          have h1 : |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 6 / x := by
            have : 0 ≤ x * |w''| := mul_nonneg hx0 (abs_nonneg _); linarith only [hw'', this]
          exact h1.trans (div_le_self (by norm_num) (by linarith only [hx4]))
        have hqlam : ys.q * ys.lam ρ ≤ (2 / C.Kminus) * C.R * B := by
          unfold ChartState.q
          have hq : β / y.K s ≤ 2 / C.Kminus * B := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hK_pos C.hKminus_pos]
            have := mul_le_mul hB_ge_β hK_lo (by linarith only [C.hKminus_pos] : 0 ≤ C.Kminus / 2) hB_pos.le
            nlinarith only [this, hB_pos, hK_pos]
          calc β / y.K s * ys.lam ρ ≤ (2 / C.Kminus * B) * C.R :=
                mul_le_mul hq (by linarith only [hlam_le, hR]) hlam_pos.le (by have := C.hKminus_pos; positivity)
            _ = (2 / C.Kminus) * C.R * B := by ring
        rw [hd]
        have h1 : |ys.q * ys.lam ρ * deriv (T (y.τ s)) (ys.lam ρ * x)| ≤
            ((2 / C.Kminus) * C.R * B) * Real.exp ((Ccap ^ ρ + 3) * B) := by
          have hq_pos : 0 < ys.q := div_pos hβ_pos hK_pos
          rw [abs_mul, abs_of_pos (mul_pos hq_pos hlam_pos)]
          exact mul_le_mul hqlam hdT_bd (abs_nonneg _) (by have := C.hKminus_pos; positivity)
        have hcoef : (2 / C.Kminus) * C.R * B + 6 ≤ Real.exp B := by
          have hK_ge : (2 / C.Kminus) * C.R + 6 ≤ K_const := by
            have h1' := C.hKminus_pos
            have hM1 : 1 ≤ Mχ1 + Mχ2 + 1 := by linarith only [hMχ1, hMχ2]
            have hR1 : C.R + 1 ≤ C.R ^ 2 + C.R + 1 := by nlinarith only [hR]
            have hkm : 0 ≤ 2 / C.Kminus := by positivity
            have hsub : (2 / C.Kminus) * C.R + 6 ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by
              have hprod : (C.R + 1) * (2 / C.Kminus + 6) ≤ (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) :=
                mul_le_mul hR1 (by linarith only [hCF]) (by positivity) (by positivity)
              have h1'' : (2 / C.Kminus) * C.R + 6 ≤ (C.R + 1) * (2 / C.Kminus + 6) := by nlinarith only [hkm, hR]
              exact (h1''.trans hprod).trans (by
                calc (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)
                    ≤ (Mχ1 + Mχ2 + 1) * ((C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100)) :=
                      le_mul_of_one_le_left (by positivity) hM1
                  _ = (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by ring)
            exact hsub.trans hK_ge2
          have hpow : B + 1 ≤ (B + 1) ^ (d_pol + 8) := le_self_pow₀ (by linarith only [hB_pos]) (by omega)
          have h1' : (2 / C.Kminus) * C.R * B + 6 ≤ ((2 / C.Kminus) * C.R + 6) * (B + 1) := by
            have : 0 ≤ (2 / C.Kminus) * C.R := by have := C.hKminus_pos; positivity
            nlinarith only [hB_pos, this]
          exact h1'.trans ((mul_le_mul hK_ge hpow (by positivity) hKconst_pos.le).trans
            (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
        have he1 : 1 ≤ Real.exp ((Ccap ^ ρ + 3) * B) := Real.one_le_exp (by positivity)
        calc |ys.q * ys.lam ρ * deriv (T (y.τ s)) (ys.lam ρ * x) - profW' ν β x|
            ≤ ((2 / C.Kminus) * C.R * B + 6) * Real.exp ((Ccap ^ ρ + 3) * B) := by
              have htri := abs_sub (ys.q * ys.lam ρ * deriv (T (y.τ s)) (ys.lam ρ * x)) (profW' ν β x)
              have h6 : 6 ≤ 6 * Real.exp ((Ccap ^ ρ + 3) * B) := by linarith only [he1]
              linarith only [htri, h1, hpw'_bd, h6]
          _ ≤ Real.exp B * Real.exp ((Ccap ^ ρ + 3) * B) := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
          _ = Real.exp ((Ccap ^ ρ + 4) * B) := by rw [← Real.exp_add]; congr 1; ring
      -- Bound commutator terms in `cutResU'` and `cutResV'`
      have hcomm_bd : |ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)| +
          |ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x| ≤
          Real.exp ((Ccap ^ ρ + 6) * B) := by
        obtain ⟨hχ1, hχ2⟩ := hχ_d (ys.lam ρ * x)
        have hlam_R : ys.lam ρ ≤ C.R := by linarith only [hlam_le, hR]
        have hlam2_R : ys.lam ρ ^ 2 ≤ C.R ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_R 2
        have hZv_exp : |ys.rawZv ν ρ T x| ≤ ((Ccap + 1) * (ρ : ℝ) + 1) * Real.exp ((Ccap ^ ρ + 4) * B) := by
          have hBe : B ≤ Real.exp ((Ccap ^ ρ + 4) * B) :=
            (by linarith only [Real.add_one_le_exp B, hB_pos] : B ≤ Real.exp B).trans
              (Real.exp_le_exp.mpr (by nlinarith only [hB_pos, show (0 : ℝ) ≤ Ccap ^ ρ by positivity]))
          exact hZv_bd.trans (mul_le_mul_of_nonneg_left hBe (by positivity))
        have hZu_exp : |ys.rawZu ν ρ F x| ≤ Real.exp ((Ccap ^ ρ + 4) * B) :=
          hZu_bd.trans (Real.exp_le_exp.mpr (by nlinarith only [hB_pos, show (0 : ℝ) ≤ Ccap ^ ρ by positivity]))
        have htU : |ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)| ≤
            (C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) * Real.exp ((Ccap ^ ρ + 4) * B) := by
          rw [abs_mul, abs_of_pos hν0]
          refine (mul_le_of_le_one_left (abs_nonneg _) hν2.le).trans ?_
          have h1 := abs_add_le (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x)
            (2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)] at h1
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlam_pos)] at h1
          have h1a : ys.lam ρ ^ 2 * |deriv (deriv χ) (ys.lam ρ * x)| * |ys.rawZu ν ρ F x| ≤
              C.R ^ 2 * Mχ2 * Real.exp ((Ccap ^ ρ + 4) * B) :=
            mul_le_mul (mul_le_mul hlam2_R hχ2 (abs_nonneg _) (sq_nonneg _)) hZu_exp (abs_nonneg _) (by positivity)
          have h1b : 2 * ys.lam ρ * |deriv χ (ys.lam ρ * x)| * |deriv (ys.rawZu ν ρ F) x| ≤
              2 * C.R * Mχ1 * Real.exp ((Ccap ^ ρ + 4) * B) :=
            mul_le_mul (mul_le_mul (by linarith only [hlam_R]) hχ1 (abs_nonneg _) (by positivity)) hdZu_bd (abs_nonneg _) (by positivity)
          linarith only [h1, h1a, h1b]
        have htV : |ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x| ≤
            (C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) + 2 * C.R * Mχ1) * Real.exp ((Ccap ^ ρ + 4) * B) := by
          have h1 := abs_add_le (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x)
            (2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)] at h1
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlam_pos)] at h1
          have h1a : ys.lam ρ ^ 2 * |deriv (deriv χ) (ys.lam ρ * x)| * |ys.rawZv ν ρ T x| ≤
              C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) * Real.exp ((Ccap ^ ρ + 4) * B) :=
            (mul_le_mul (mul_le_mul hlam2_R hχ2 (abs_nonneg _) (sq_nonneg _)) hZv_exp (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have h1b : 2 * ys.lam ρ * |deriv χ (ys.lam ρ * x)| * |deriv (ys.rawZv ν ρ T) x| ≤
              2 * C.R * Mχ1 * Real.exp ((Ccap ^ ρ + 4) * B) :=
            mul_le_mul (mul_le_mul (by linarith only [hlam_R]) hχ1 (abs_nonneg _) (by positivity)) hdZv_bd (abs_nonneg _) (by positivity)
          linarith only [h1, h1a, h1b]
        have hcoef : (C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) + (C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) + 2 * C.R * Mχ1) ≤
            Real.exp (2 * B) := by
          have h1 : (C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) + (C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) + 2 * C.R * Mχ1) ≤
              K_const * K_const := by
            have hA : C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1 ≤ K_const := by
              have h1' := C.hKminus_pos
              have hM : C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1 ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) := by
                have : C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1 ≤ 2 * (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) := by nlinarith only [hMχ1, hMχ2, hR]
                have h3 : 2 ≤ 2 / C.Kminus + 4 * CF + 100 := by
                  have hnn : 0 ≤ 2 / C.Kminus + 4 * CF := by positivity
                  linarith only [hnn]
                nlinarith only [this, h3, show (0 : ℝ) ≤ (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) by positivity]
              exact hM.trans hK_ge2
            have hB' : 2 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ K_const := by
              have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
              have hR4 : 1 ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
              have hpos2 : 0 ≤ |innerC0| + C_pol + C.Kplus := by positivity
              have hsub : 2 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤
                  10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
                have h1'' : 2 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ 3 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
                  have hC_nn : 0 ≤ (Ccap + 1) * (ρ : ℝ) := by positivity
                  linarith only [hpos2, hC_nn]
                have h2'' : (3 : ℝ) ≤ 10 ^ 6 * (C.R + 1) ^ 4 := by linarith only [hR4]
                exact h1''.trans (mul_le_mul_of_nonneg_right h2'' (by positivity))
              exact hsub.trans hK_ge3
            have h2a : (C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) + (C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) + 2 * C.R * Mχ1) ≤
                (C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) * (2 + ((Ccap + 1) * (ρ : ℝ) + 1)) := by
              set X := C.R ^ 2 * Mχ2
              set Y := 2 * C.R * Mχ1
              set Z := (Ccap + 1) * (ρ : ℝ) + 1
              nlinarith only [show 0 ≤ X by positivity, show 0 ≤ Y by positivity, show 0 ≤ Z by positivity]
            exact h2a.trans (mul_le_mul hA hB' (by positivity) hKconst_pos.le)
          have hK_expB : K_const ≤ Real.exp B := by
            have hB1 : 1 ≤ (B + 1) ^ (d_pol + 8) := one_le_pow₀ (by linarith only [hB_pos])
            exact (le_mul_of_one_le_right hKconst_pos.le hB1).trans
              (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos])))
          calc _ ≤ K_const * K_const := h1
            _ ≤ Real.exp B * Real.exp B := mul_le_mul hK_expB hK_expB hKconst_pos.le (Real.exp_pos _).le
            _ = Real.exp (2 * B) := by rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ ((C.R ^ 2 * Mχ2 + 2 * C.R * Mχ1) +
              (C.R ^ 2 * Mχ2 * ((Ccap + 1) * (ρ : ℝ) + 1) + 2 * C.R * Mχ1)) * Real.exp ((Ccap ^ ρ + 4) * B) := by
              linarith only [htU, htV]
          _ ≤ Real.exp (2 * B) * Real.exp ((Ccap ^ ρ + 4) * B) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
          _ = Real.exp ((Ccap ^ ρ + 6) * B) := by rw [← Real.exp_add]; congr 1; ring
      -- Bound nonlinear terms in `cutResU'` and `cutResV'` via `exp_lawQB_bound_interpolated`
      have hK_expB : K_const ≤ Real.exp B := by
        have hB1 : 1 ≤ (B + 1) ^ (d_pol + 8) := one_le_pow₀ (by linarith only [hB_pos])
        exact (le_mul_of_one_le_right hKconst_pos.le hB1).trans
          (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos])))
      have hE_le_expB : profEvalE ν β x ≤ Real.exp B := by
        have hP_B2 : P ≤ B ^ 2 := by
          have ha_B2 : a + 4 ≤ B := by linarith only [ha_le4, h4log_B2, hB_pos]
          have := mul_le_mul hB_ge_β ha_B2 (by linarith only [ha800]) hB_pos.le
          nlinarith only [hP_hi, this]
        have hx2_1 : 1 ≤ x ^ 2 := one_le_pow₀ (by linarith only [hx4])
        have hE50 : profEvalE ν β x ≤ 50 * B ^ 4 := by
          have h1 : 50 * P ^ 2 / x ^ 2 ≤ 50 * P ^ 2 := div_le_self (by positivity) hx2_1
          have h2 : P ^ 2 ≤ B ^ 4 := by
            have := pow_le_pow_left₀ hP_pos.le hP_B2 2
            rwa [← pow_mul] at this
          linarith only [hE_hf.2, h1, h2]
        have h50K : (50 : ℝ) ≤ K_const := by
          simp only [K_const]
          have h1' := C.hKminus_pos; have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
          have hpos : 0 ≤ (Cg / √(1 / 2)) * (2 * CF * C.Kplus / (C.R / 16) + (C.R / 16) * (2 * CF * C.Kplus) +
              Ccap / (C.R / 16) + 100) +
              (Mχ1 + Mχ2 + 1) * (C.R ^ 2 + C.R + 1) * (2 / C.Kminus + 4 * CF + 100) +
              10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) +
              16 * (Cj + H + 1) / C.R ^ 2 := by positivity
          linarith only [hpos]
        have hB4 : B ^ 4 ≤ (B + 1) ^ (d_pol + 8) :=
          (pow_le_pow_left₀ hB_pos.le (by linarith only [hB_pos]) 4).trans
            (pow_le_pow_right₀ (by linarith only [hB_pos]) (by omega))
        exact hE50.trans ((mul_le_mul h50K hB4 (by positivity) hKconst_pos.le).trans
          (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
      have hWh_le_B : ys.Wh ≤ B := by
        change calW β + 2 * y.h s ≤ B
        linarith only [hcalW_hi, h4log_B2, (abs_le.mp hh_le1).2, hB_pos]
      have hsum_nl_θ : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          |nonlinExpOnlyU ν β (fun t => θ * ys.rawZu ν ρ F t) (fun t => θ * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => θ * ys.rawZu ν ρ F t) (fun t => θ * ys.rawZv ν ρ T t) x| ≤
          Real.exp ((M_cap ^ ρ + 5) * B) * (1 + x) ^ 2 := by
        intro θ hθ0 hθ1
        set uθ := θ * ys.rawZu ν ρ F x
        set vθ := θ * ys.rawZv ν ρ T x
        have hcoll : nonlinExpOnlyU ν β (fun t => θ * ys.rawZu ν ρ F t) (fun t => θ * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => θ * ys.rawZu ν ρ F t) (fun t => θ * ys.rawZv ν ρ T t) x =
            -(profEvalE ν β x * Real.exp (vθ + lawQB ρ B (ys.yh ν x + vθ)) * (profF ν β x + uθ)) +
            profEvalE ν β x * (profF ν β x * (1 + vθ) + uθ) := by
          unfold nonlinExpOnlyU lawRemLhU
          simp only [hysβ]
          rw [Real.exp_add]; ring
        rw [hcoll]
        have htri := abs_add_le
          (-(profEvalE ν β x * Real.exp (vθ + lawQB ρ B (ys.yh ν x + vθ)) * (profF ν β x + uθ)))
          (profEvalE ν β x * (profF ν β x * (1 + vθ) + uθ))
        rw [abs_neg, abs_mul, abs_mul, abs_mul] at htri
        have hE_nn : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        rw [abs_of_nonneg hE_nn, abs_of_pos (Real.exp_pos _)] at htri
        have huθ_bd : |uθ| ≤ Real.exp (2 * B) := by
          unfold uθ; rw [abs_mul, abs_of_nonneg hθ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hZu_bd
        have hvθ_bd : |vθ| ≤ ((Ccap + 1) * (ρ : ℝ) + 1) * B := by
          unfold vθ; rw [abs_mul, abs_of_nonneg hθ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hZv_bd
        have hfu_bd : |profF ν β x + uθ| ≤ 5 * Real.exp (2 * B) * (1 + x) ^ 2 := by
          have t1 := abs_add_le (profF ν β x) uθ
          rw [abs_of_nonneg hf0_nn] at t1
          have he1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
          have h1x_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
          have h1 : profF ν β x ≤ 4 * Real.exp (2 * B) * (1 + x) ^ 2 := by
            have a1 := hf0_le.trans (mul_le_mul_of_nonneg_left h1x_le (by norm_num))
            have a2 := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * (1 + x) ^ 2) he1
            linarith only [a1, a2]
          have h2 : |uθ| ≤ Real.exp (2 * B) * (1 + x) ^ 2 :=
            huθ_bd.trans (le_mul_of_one_le_right (Real.exp_pos _).le h1x_sq)
          linarith only [t1, h1, h2]
        have hEexp_bd : profEvalE ν β x * Real.exp (vθ + lawQB ρ B (ys.yh ν x + vθ)) ≤
            Real.exp ((M_cap ^ ρ + 1) * B) := by
          obtain ⟨hT0', hTcap'⟩ := (hH2 s hs).2.1 (ys.lam ρ * x)
          have h1 := exp_lawQB_bound_interpolated (ν := ν) (ρ := ρ) (ys := ys)
            (Tval := T (y.τ s) (ys.lam ρ * x)) (x := x) (θ := θ) (Ccap := Ccap)
            hρ2 hβ_pos hK_pos hB_pos hθ0 hθ1 hCcap hT0' hTcap' hyh_bounds.1 hyh_bounds.2
          have hv_eq : ys.rawZv ν ρ T x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - ys.yh ν x := by
            have hysτ : ys.τ = y.τ s := rfl
            unfold ChartState.rawZv ChartState.yh; rw [hysτ]; ring
          have h1' : profEvalE ν β x * Real.exp (vθ + lawQB ρ B (ys.yh ν x + vθ)) ≤
              Real.exp (ys.Wh + M_cap ^ ρ * B) := by
            dsimp only at h1; simp only [hysβ] at h1; rw [← hv_eq] at h1; exact h1
          exact h1'.trans (Real.exp_le_exp.mpr (by linarith only [hWh_le_B]))
        have hterm1 : profEvalE ν β x * Real.exp (vθ + lawQB ρ B (ys.yh ν x + vθ)) * |profF ν β x + uθ| ≤
            5 * Real.exp ((M_cap ^ ρ + 3) * B) * (1 + x) ^ 2 := by
          calc _ ≤ Real.exp ((M_cap ^ ρ + 1) * B) * (5 * Real.exp (2 * B) * (1 + x) ^ 2) :=
                mul_le_mul hEexp_bd hfu_bd (abs_nonneg _) (Real.exp_pos _).le
            _ = 5 * (Real.exp ((M_cap ^ ρ + 1) * B) * Real.exp (2 * B)) * (1 + x) ^ 2 := by ring
            _ = 5 * Real.exp ((M_cap ^ ρ + 3) * B) * (1 + x) ^ 2 := by
                rw [← Real.exp_add, show (M_cap ^ ρ + 1) * B + 2 * B = (M_cap ^ ρ + 3) * B by ring]
        have hterm2 : profEvalE ν β x * |profF ν β x * (1 + vθ) + uθ| ≤
            5 * Real.exp (4 * B) * (1 + x) ^ 2 := by
          have hlin : |profF ν β x * (1 + vθ) + uθ| ≤ 5 * Real.exp (3 * B) * (1 + x) ^ 2 := by
            have t1 := abs_add_le (profF ν β x * (1 + vθ)) uθ
            rw [abs_mul, abs_of_nonneg hf0_nn] at t1
            have h1v : |1 + vθ| ≤ Real.exp (3 * B) := by
              have t2 := abs_add_le (1 : ℝ) vθ
              rw [abs_one] at t2
              have hK_rho : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ K_const := by
                have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
                have hR4 : 1 ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
                have hpos2 : 0 ≤ |innerC0| + C_pol + C.Kplus := by positivity
                have hsub : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤
                    10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
                  have hnn_cr : 0 ≤ (Ccap + 1) * (ρ : ℝ) := mul_nonneg (by linarith only [hCcap]) (by linarith only [hρ_gt1])
                  have h1t : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ 1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by
                    linarith only [hpos2]
                  exact h1t.trans (le_mul_of_one_le_left (by linarith only [hpos2, hnn_cr]) (by linarith only [hR4]))
                exact hsub.trans hK_ge3
              have hle : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) * B ≤ K_const * (B + 1) ^ (d_pol + 8) := by
                have : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) * B ≤ (1 + ((Ccap + 1) * (ρ : ℝ) + 1)) * (B + 1) := by
                  nlinarith only [hB_pos, hCcap, hρ_gt1]
                have hB_pow : B + 1 ≤ (B + 1) ^ (d_pol + 8) := le_self_pow₀ (by linarith only [hB_pos]) (by omega)
                exact this.trans (mul_le_mul hK_rho hB_pow (by positivity) hKconst_pos.le)
              exact (t2.trans (by linarith only [hvθ_bd])).trans
                (hle.trans (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
            have h1x_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
            have a1 : profF ν β x * |1 + vθ| ≤ 4 * Real.exp (3 * B) * (1 + x) ^ 2 := by
              calc profF ν β x * |1 + vθ| ≤ (4 * (1 + x)) * Real.exp (3 * B) :=
                    mul_le_mul hf0_le h1v (abs_nonneg _) (by positivity)
                _ = 4 * Real.exp (3 * B) * (1 + x) := by ring
                _ ≤ 4 * Real.exp (3 * B) * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h1x_le (by positivity)
            have a2 : |uθ| ≤ Real.exp (3 * B) * (1 + x) ^ 2 :=
              (huθ_bd.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))).trans
                (le_mul_of_one_le_right (Real.exp_pos _).le h1x_sq)
            linarith only [t1, a1, a2]
          calc profEvalE ν β x * |profF ν β x * (1 + vθ) + uθ|
              ≤ Real.exp B * (5 * Real.exp (3 * B) * (1 + x) ^ 2) :=
                mul_le_mul hE_le_expB hlin (abs_nonneg _) (Real.exp_pos _).le
            _ = 5 * (Real.exp B * Real.exp (3 * B)) * (1 + x) ^ 2 := by ring
            _ = 5 * Real.exp (4 * B) * (1 + x) ^ 2 := by
                rw [← Real.exp_add, show B + 3 * B = 4 * B by ring]
        have hM4 : 4 * B ≤ (M_cap ^ ρ + 3) * B := by
          have h1 : (1 : ℝ) ≤ M_cap ^ ρ := one_le_pow₀ (by linarith only [hMcap2])
          nlinarith only [h1, hB_pos]
        have h10e : (10 : ℝ) ≤ Real.exp (2 * B) := by
          have hB12 : 12 ≤ B := by
            have := Real.add_one_le_exp (12 : ℝ)
            have h12 : Real.exp 12 ≤ β := by rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr hlog12
            linarith only [this, h12, hB_ge_β]
          linarith only [Real.add_one_le_exp (2 * B), hB12]
        calc _ ≤ 5 * Real.exp ((M_cap ^ ρ + 3) * B) * (1 + x) ^ 2 + 5 * Real.exp (4 * B) * (1 + x) ^ 2 := by
              linarith only [htri, hterm1, hterm2]
          _ ≤ 10 * Real.exp ((M_cap ^ ρ + 3) * B) * (1 + x) ^ 2 := by
              have := Real.exp_le_exp.mpr hM4; nlinarith only [this, sq_nonneg (1 + x)]
          _ ≤ Real.exp (2 * B) * Real.exp ((M_cap ^ ρ + 3) * B) * (1 + x) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10e (Real.exp_pos _).le) (sq_nonneg _)
          _ = Real.exp ((M_cap ^ ρ + 5) * B) * (1 + x) ^ 2 := by rw [← Real.exp_add]; congr 2; ring
      -- Bound `|nonlinExpOnlyU V|` directly using `exp(Vv) ≤ exp(|Zv|) ≤ exp(((Ccap+1)*ρ + 1) * B)`
      have hnlV_bd : |nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| ≤
          Real.exp (((Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
        set uV := ys.cutVu ν ρ χ F x
        set vV := ys.cutVv ν ρ χ T x
        have huV_bd : |uV| ≤ Real.exp (2 * B) := by
          unfold uV ChartState.cutVu; rw [abs_mul, abs_of_nonneg hchi_bd.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hchi_bd.2).trans hZu_bd
        have hvV_bd : |vV| ≤ ((Ccap + 1) * (ρ : ℝ) + 1) * B := by
          unfold vV ChartState.cutVv; rw [abs_mul, abs_of_nonneg hchi_bd.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hchi_bd.2).trans hZv_bd
        have hcoll : nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x =
            -(profEvalE ν β x * ((profF ν β x + uV) * Real.exp vV - (profF ν β x * (1 + vV) + uV))) := by
          unfold nonlinExpOnlyU; ring
        have hE_nn : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        rw [hcoll, abs_neg, abs_mul, abs_of_nonneg hE_nn]
        have htri := abs_sub ((profF ν β x + uV) * Real.exp vV) (profF ν β x * (1 + vV) + uV)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
        have hexpv : Real.exp vV ≤ Real.exp (((Ccap + 1) * (ρ : ℝ) + 1) * B) :=
          Real.exp_le_exp.mpr ((le_abs_self vV).trans hvV_bd)
        have hfu : |profF ν β x + uV| ≤ 5 * Real.exp (2 * B) * (1 + x) ^ 2 := by
          have t1 := abs_add_le (profF ν β x) uV; rw [abs_of_nonneg hf0_nn] at t1
          have he1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
          have h1x_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
          have a1 : profF ν β x ≤ 4 * Real.exp (2 * B) * (1 + x) ^ 2 := by
            have := hf0_le.trans (mul_le_mul_of_nonneg_left h1x_le (by norm_num))
            have := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * (1 + x) ^ 2) he1
            linarith only [‹profF ν β x ≤ _›, this]
          have a2 : |uV| ≤ Real.exp (2 * B) * (1 + x) ^ 2 :=
            huV_bd.trans (le_mul_of_one_le_right (Real.exp_pos _).le h1x_sq)
          linarith only [t1, a1, a2]
        have hlin : |profF ν β x * (1 + vV) + uV| ≤ 5 * Real.exp (3 * B) * (1 + x) ^ 2 := by
          have t1 := abs_add_le (profF ν β x * (1 + vV)) uV; rw [abs_mul, abs_of_nonneg hf0_nn] at t1
          have h1v : |1 + vV| ≤ Real.exp (3 * B) := by
            have t2 := abs_add_le (1 : ℝ) vV; rw [abs_one] at t2
            have hK_rho : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ K_const := by
              have h2' := lt_of_lt_of_le C.hKminus_pos C.hKmp
              have hR4 : 1 ≤ (C.R + 1) ^ 4 := one_le_pow₀ (by linarith only [hR])
              have hpos2 : 0 ≤ |innerC0| + C_pol + C.Kplus := by positivity
              have hsub : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤
                  10 ^ 6 * (C.R + 1) ^ 4 * (1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1) := by
                have hnn_cr : 0 ≤ (Ccap + 1) * (ρ : ℝ) := mul_nonneg (by linarith only [hCcap]) (by linarith only [hρ_gt1])
                have h1t : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) ≤ 1 + |innerC0| + C_pol + (Ccap + 1) * (ρ : ℝ) + C.Kplus + 1 := by
                  linarith only [hpos2]
                exact h1t.trans (le_mul_of_one_le_left (by linarith only [hpos2, hnn_cr]) (by linarith only [hR4]))
              exact hsub.trans hK_ge3
            have hle : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) * B ≤ K_const * (B + 1) ^ (d_pol + 8) := by
              have : 1 + ((Ccap + 1) * (ρ : ℝ) + 1) * B ≤ (1 + ((Ccap + 1) * (ρ : ℝ) + 1)) * (B + 1) := by
                nlinarith only [hB_pos, hCcap, hρ_gt1]
              exact this.trans (mul_le_mul hK_rho (le_self_pow₀ (by linarith only [hB_pos]) (by omega))
                (by positivity) hKconst_pos.le)
            exact (t2.trans (by linarith only [hvV_bd])).trans
              (hle.trans (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))))
          have h1x_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
          have a1 : profF ν β x * |1 + vV| ≤ 4 * Real.exp (3 * B) * (1 + x) ^ 2 := by
            calc profF ν β x * |1 + vV| ≤ (4 * (1 + x)) * Real.exp (3 * B) :=
                  mul_le_mul hf0_le h1v (abs_nonneg _) (by positivity)
              _ = 4 * Real.exp (3 * B) * (1 + x) := by ring
              _ ≤ 4 * Real.exp (3 * B) * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h1x_le (by positivity)
          have a2 : |uV| ≤ Real.exp (3 * B) * (1 + x) ^ 2 :=
            (huV_bd.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos]))).trans
              (le_mul_of_one_le_right (Real.exp_pos _).le h1x_sq)
          linarith only [t1, a1, a2]
        have h10e : (10 : ℝ) ≤ Real.exp (2 * B) := by
          have hB12 : 12 ≤ B := by
            have := Real.add_one_le_exp (12 : ℝ)
            have h12 : Real.exp 12 ≤ β := by rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr hlog12
            linarith only [this, h12, hB_ge_β]
          linarith only [Real.add_one_le_exp (2 * B), hB12]
        have hterm1 : |profF ν β x + uV| * Real.exp vV ≤ 5 * Real.exp (((Ccap + 1) * (ρ : ℝ) + 3) * B) * (1 + x) ^ 2 := by
          calc _ ≤ (5 * Real.exp (2 * B) * (1 + x) ^ 2) * Real.exp (((Ccap + 1) * (ρ : ℝ) + 1) * B) :=
                mul_le_mul hfu hexpv (Real.exp_pos _).le (by positivity)
            _ = 5 * (Real.exp (2 * B) * Real.exp (((Ccap + 1) * (ρ : ℝ) + 1) * B)) * (1 + x) ^ 2 := by ring
            _ = 5 * Real.exp (((Ccap + 1) * (ρ : ℝ) + 3) * B) * (1 + x) ^ 2 := by
                rw [← Real.exp_add, show 2 * B + ((Ccap + 1) * (ρ : ℝ) + 1) * B = ((Ccap + 1) * (ρ : ℝ) + 3) * B by ring]
        have he3 : Real.exp (3 * B) ≤ Real.exp (((Ccap + 1) * (ρ : ℝ) + 3) * B) := by
          have hnn_cr : 0 ≤ (Ccap + 1) * (ρ : ℝ) := mul_nonneg (by linarith only [hCcap]) (by linarith only [hρ_gt1])
          exact Real.exp_le_exp.mpr (by nlinarith only [hB_pos, hnn_cr])
        have hbr : |(profF ν β x + uV) * Real.exp vV - (profF ν β x * (1 + vV) + uV)| ≤
            Real.exp (((Ccap + 1) * (ρ : ℝ) + 5) * B) * (1 + x) ^ 2 := by
          calc _ ≤ 10 * Real.exp (((Ccap + 1) * (ρ : ℝ) + 3) * B) * (1 + x) ^ 2 := by
                nlinarith only [htri, hterm1, hlin, he3, sq_nonneg (1 + x)]
            _ ≤ Real.exp (2 * B) * Real.exp (((Ccap + 1) * (ρ : ℝ) + 3) * B) * (1 + x) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10e (Real.exp_pos _).le) (sq_nonneg _)
            _ = Real.exp (((Ccap + 1) * (ρ : ℝ) + 5) * B) * (1 + x) ^ 2 := by rw [← Real.exp_add]; congr 2; ring
        calc profEvalE ν β x * |(profF ν β x + uV) * Real.exp vV - (profF ν β x * (1 + vV) + uV)|
            ≤ Real.exp B * (Real.exp (((Ccap + 1) * (ρ : ℝ) + 5) * B) * (1 + x) ^ 2) :=
              mul_le_mul hE_le_expB hbr (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (((Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      -- Assemble all nonlinear terms in `cutResU'` and `cutResV'`
      have hnl_U_comb : |(χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
          3 * Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
        set c := χ (ys.lam ρ * x)
        have hrew : (c * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            c * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) =
            c * (nonlinExpOnlyU ν β (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x +
              lawRemLhU ν ρ ys (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x) -
            c * (nonlinExpOnlyU ν β (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x +
              lawRemLhU ν ρ ys (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x) -
            (1 - c) * nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x := by
          have e1u : nonlinExpOnlyU ν β (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x =
              nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x := by unfold nonlinExpOnlyU; simp only [one_mul]
          have e1l : lawRemLhU ν ρ ys (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x =
              lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x := by unfold lawRemLhU; simp only [one_mul]
          have e2u : nonlinExpOnlyU ν β (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x =
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x := by
            unfold nonlinExpOnlyU ChartState.cutVu ChartState.cutVv; rfl
          have e2l : lawRemLhU ν ρ ys (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x =
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x := by
            unfold lawRemLhU ChartState.cutVu ChartState.cutVv; rfl
          rw [e1u, e1l, e2u, e2l]; ring
        rw [hrew]
        have t1 := abs_sub
          (c * (nonlinExpOnlyU ν β (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x) -
          c * (nonlinExpOnlyU ν β (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x))
          ((1 - c) * nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)
        have t2 := abs_sub
          (c * (nonlinExpOnlyU ν β (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => 1 * ys.rawZu ν ρ F t) (fun t => 1 * ys.rawZv ν ρ T t) x))
          (c * (nonlinExpOnlyU ν β (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x +
            lawRemLhU ν ρ ys (fun t => c * ys.rawZu ν ρ F t) (fun t => c * ys.rawZv ν ρ T t) x))
        rw [abs_mul, abs_mul, abs_of_nonneg hchi_bd.1] at t2
        rw [abs_mul] at t1
        have h1 := (mul_le_of_le_one_left (abs_nonneg _) hchi_bd.2).trans (hsum_nl_θ 1 zero_le_one le_rfl)
        have h2 := (mul_le_of_le_one_left (abs_nonneg _) hchi_bd.2).trans (hsum_nl_θ c hchi_bd.1 hchi_bd.2)
        have h3 := (mul_le_of_le_one_left (abs_nonneg _) h1mchi).trans hnlV_bd
        have hC_nn : 0 ≤ (Ccap + 1) * (ρ : ℝ) := by positivity
        have he1 : Real.exp ((M_cap ^ ρ + 5) * B) ≤ Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) :=
          Real.exp_le_exp.mpr (by nlinarith only [hB_pos, hC_nn])
        have he2 : Real.exp (((Ccap + 1) * (ρ : ℝ) + 6) * B) ≤ Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) :=
          Real.exp_le_exp.mpr (by nlinarith only [hB_pos, show (0 : ℝ) ≤ M_cap ^ ρ by positivity])
        nlinarith only [t1, t2, h1, h2, h3, he1, he2, sq_nonneg (1 + x)]
      have hnl_V_comb : |(χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
          6 * Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
        have hrel : (χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) =
            (-ν⁻¹) * ((χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) := by
          unfold nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV; simp only [hysβ]; ring
        rw [hrel, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hν0)]
        have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num : (0 : ℝ) < 2)]; linarith only [hν1]
        have := mul_le_mul hνi hnl_U_comb (abs_nonneg _) (by norm_num)
        linarith only [this]
      -- Combine commutator + nonlinear + `(1 - χ) * far_ref`
      have htriU : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| ≤
          |ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)| +
          |(χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| +
          |y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| := by
        unfold ChartTraj.cutResU'; dsimp only; simp only [hy_eq, hβ_eq]
        set A := ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)
        set NL := (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)
        set R := y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)
        have heq : -A + (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
            (1 - χ (ys.lam ρ * x)) * R = (-A + NL) - (1 - χ (ys.lam ρ * x)) * R := by ring
        rw [heq]
        have t1 := abs_sub (-A + NL) ((1 - χ (ys.lam ρ * x)) * R)
        have t2 := abs_add_le (-A) NL
        rw [abs_neg] at t2; rw [abs_mul] at t1
        have t3 : |1 - χ (ys.lam ρ * x)| * |R| ≤ |R| := mul_le_of_le_one_left (abs_nonneg _) h1mchi
        linarith only [t1, t2, t3]
      have htriV : |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
          |ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x| +
          |(χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| +
          |y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
            ys.speedE ν ρ * refSdotV ν β x| := by
        unfold ChartTraj.cutResV'; dsimp only; simp only [hy_eq, hβ_eq]
        set A := ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x
        set NL := (χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)
        set R := y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
            ys.speedE ν ρ * refSdotV ν β x
        have heq : -A + (χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
            χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
              lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
            (1 - χ (ys.lam ρ * x)) * R = (-A + NL) - (1 - χ (ys.lam ρ * x)) * R := by ring
        rw [heq]
        have t1 := abs_sub (-A + NL) ((1 - χ (ys.lam ρ * x)) * R)
        have t2 := abs_add_le (-A) NL
        rw [abs_neg] at t2; rw [abs_mul] at t1
        have t3 : |1 - χ (ys.lam ρ * x)| * |R| ≤ |R| := mul_le_of_le_one_left (abs_nonneg _) h1mchi
        linarith only [t1, t2, t3]
      have hcomm_x2 : Real.exp ((Ccap ^ ρ + 6) * B) ≤ Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
        have hC_M : Ccap ^ ρ ≤ M_cap ^ ρ := pow_le_pow_left₀ hCcap.le (le_max_right 2 Ccap) ρ
        have hC_nn : 0 ≤ (Ccap + 1) * (ρ : ℝ) := by positivity
        have he := Real.exp_le_exp.mpr (by nlinarith only [hC_M, hB_pos, hC_nn] :
          (Ccap ^ ρ + 6) * B ≤ (M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B)
        exact he.trans (le_mul_of_one_le_right (Real.exp_pos _).le h1x_sq)
      have hfar_x2 : Real.exp (2 * B) * (1 + x) ^ 2 ≤ Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hB_pos, show (0 : ℝ) ≤ M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) by positivity])) (sq_nonneg _)
      have h11e : (11 : ℝ) ≤ Real.exp (6 * B) := by
        have hB12 : 12 ≤ B := by
          have := Real.add_one_le_exp (12 : ℝ)
          have h12 : Real.exp 12 ≤ β := by rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr hlog12
          linarith only [this, h12, hB_ge_β]
        linarith only [Real.add_one_le_exp (6 * B), hB12]
      calc |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x|
          ≤ 11 * Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 := by
            linarith only [htriU, htriV, hcomm_bd, hcomm_x2, hnl_U_comb, hnl_V_comb, hfar_ref x hx, hfar_x2]
        _ ≤ Real.exp (6 * B) * Real.exp ((M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) + 6) * B) * (1 + x) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h11e (Real.exp_pos _).le) (sq_nonneg _)
        _ = Real.exp (C_raw * B) * (1 + x) ^ 2 := by rw [← Real.exp_add]; congr 2; unfold C_raw; ring
    · -- Far exterior `x > 2 * Xi`: `χ = χ' = χ'' = 0`, `Vu = Vv = 0`!
      have hX : 2 * C.R < |ys.lam ρ * x| := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx0)]
        unfold Xi ChartState.Xi at hx2
        rw [← mul_div_assoc] at hx2; exact (div_lt_iff₀' hlam_pos).mp hx2
      obtain ⟨h0, h1, h2⟩ := hχ_out _ hX
      have hVu0 : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [h0, zero_mul]
      have hVv0 : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [h0, zero_mul]
      have hnl0U : nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x = 0 := by
        unfold nonlinExpOnlyU; rw [hVu0, hVv0, Real.exp_zero]; ring
      have hnl0V : nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x = 0 := by
        unfold nonlinExpOnlyV; rw [hVu0, hVv0, Real.exp_zero]; ring
      have heqU : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x =
          -(y.cVelOn ν (Icc s₀ s₁) s * refFaU ν β x + 2 * ys.mu ν * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)) := by
        unfold ChartTraj.cutResU'; dsimp only; simp only [hy_eq, hβ_eq]; rw [h0, h1, h2, hnl0U]; ring
      have heqV : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x =
          -(y.cVelOn ν (Icc s₀ s₁) s * refFaV ν β x + ys.eps ν ρ * ys.yh ν x -
            ys.speedE ν ρ * refSdotV ν β x) := by
        unfold ChartTraj.cutResV'; dsimp only; simp only [hy_eq, hβ_eq]; rw [h0, h1, h2, hnl0V]; ring
      rw [heqU, heqV, abs_neg, abs_neg]
      have h2_le_Craw : 2 ≤ C_raw := by
        have hnn : (0 : ℝ) ≤ M_cap ^ ρ + (Ccap + 1) * (ρ : ℝ) := by positivity
        simp only [C_raw]; linarith only [hnn]
      exact (hfar_ref x hx).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [h2_le_Craw, hB_pos])) (sq_nonneg _))
  -- Step 3: Gaussian `L²` integration on `(0, ∞)` = `(Xi, ∞)` and `annulus_smallness`
  have hdom_all : ∀ x ∈ Ioi (0 : ℝ),
      (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x ≤
        Real.exp (2 * C_raw * B - a * Xi ^ 2 / 8) * ((1 + x) ^ (2 * j + 4) * gw (1 / 4) x) := by
    intro x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rcases lt_or_ge x Xi with hlt | hge
    · obtain ⟨h0U, h0V⟩ := cutRes_eq_zero_of_lt_Xi (ν := ν) (F := F) (T := T) (I := Icc s₀ s₁) hR hχ hx0 hlt
      simp only [Iu, Iv, h0U, h0V, mul_zero, sq, zero_add, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (by linarith only [hx0] : 0 ≤ 1 + x) _) (gw_pos _ x).le)
    · have hpt := hpt_far x hge
      have hsq : Iu x ^ 2 + Iv x ^ 2 ≤ Real.exp (2 * C_raw * B) * (1 + x) ^ (2 * j + 4) := by
        have h1 : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| ^ 2 + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ^ 2 ≤
            (|y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x|) ^ 2 := by
          nlinarith only [abs_nonneg (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x), abs_nonneg (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x)]
        have h2 : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x ^ 2 + y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x ^ 2 ≤
            (Real.exp (C_raw * B) * (1 + x) ^ 2) ^ 2 := by
          rw [← sq_abs (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x), ← sq_abs (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x)]
          exact h1.trans (pow_le_pow_left₀ (by positivity) hpt 2)
        have h3 : (Real.exp (C_raw * B) * (1 + x) ^ 2) ^ 2 = Real.exp (2 * C_raw * B) * (1 + x) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (C_raw * B) = 2 * C_raw * B by push_cast; ring]; ring
        rw [h3] at h2
        calc Iu x ^ 2 + Iv x ^ 2
            = (1 + x) ^ (2 * j) * (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x ^ 2 +
                y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x ^ 2) := by
              unfold Iu Iv; rw [mul_pow, mul_pow, ← pow_mul, mul_comm j 2]; ring
          _ ≤ (1 + x) ^ (2 * j) * (Real.exp (2 * C_raw * B) * (1 + x) ^ 4) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith only [hx0]) _)
          _ = Real.exp (2 * C_raw * B) * (1 + x) ^ (2 * j + 4) := by rw [pow_add]; ring
      have hgw : gwHalf a x ≤ Real.exp (-(a * Xi ^ 2 / 8)) * gw (1 / 4) x := by
        unfold gwHalf gw; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hx2 : Xi ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith only [hXi_ge4]) hge 2
        have ha1 : 1 ≤ a := by linarith only [ha800]
        nlinarith only [hx2, ha1, sq_nonneg x]
      calc (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x
          ≤ (Real.exp (2 * C_raw * B) * (1 + x) ^ (2 * j + 4)) * (Real.exp (-(a * Xi ^ 2 / 8)) * gw (1 / 4) x) :=
            mul_le_mul hsq hgw (Real.exp_pos _).le (by positivity)
        _ = (Real.exp (2 * C_raw * B) * Real.exp (-(a * Xi ^ 2 / 8))) * ((1 + x) ^ (2 * j + 4) * gw (1 / 4) x) := by ring
        _ = Real.exp (2 * C_raw * B - a * Xi ^ 2 / 8) * ((1 + x) ^ (2 * j + 4) * gw (1 / 4) x) := by
            rw [← Real.exp_add, sub_eq_add_neg]
  have hmIu : AEStronglyMeasurable Iu (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ j).aestronglyMeasurable.mul hmU
  have hmIv : AEStronglyMeasurable Iv (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ j).aestronglyMeasurable.mul hmV
  have hgwH_m : AEStronglyMeasurable (gwHalf a) (volume.restrict (Ioi 0)) :=
    (by unfold gwHalf; fun_prop : Continuous (gwHalf a)).aestronglyMeasurable
  have hIu_int : IntegrableOn (fun x => Iu x ^ 2 * gwHalf a x) (Ioi 0) :=
    (hMj_int.const_mul _).mono' ((hmIu.pow 2).mul hgwH_m)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hgwH_nn : 0 ≤ gwHalf a x := (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgwH_nn)]
        exact (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Iv x)]) hgwH_nn).trans (hdom_all x hx)))
  have hIv_int : IntegrableOn (fun x => Iv x ^ 2 * gwHalf a x) (Ioi 0) :=
    (hMj_int.const_mul _).mono' ((hmIv.pow 2).mul hgwH_m)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hgwH_nn : 0 ≤ gwHalf a x := (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgwH_nn)]
        exact (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Iu x)]) hgwH_nn).trans (hdom_all x hx)))
  have hsum_int : IntegrableOn (fun x => (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x) (Ioi 0) :=
    IntegrableOn.congr_fun (hIu_int.add hIv_int) (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hxt_bd : √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) := by
    have hIu_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Iu x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hIv_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Iv x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hint_le : ∫ x in Ioi (0 : ℝ), (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x ≤
        Real.exp (2 * C_raw * B - a * Xi ^ 2 / 8) * Mj := by
      have h1 := setIntegral_mono_on hsum_int (hMj_int.const_mul _) measurableSet_Ioi hdom_all
      rwa [integral_const_mul] at h1
    have hsum_eq : xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2 =
        ∫ x in Ioi (0 : ℝ), (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x := by
      unfold xTildeNorm
      rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn, ← integral_add hIu_int hIv_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hsum_eq]
    have hsqrt_e : √(Real.exp (2 * C_raw * B - a * Xi ^ 2 / 8) * Mj) =
        Real.exp (C_raw * B - cj * a * Xi ^ 2) * √Mj := by
      rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
      congr 2; unfold cj; ring
    have hsM_exp : √Mj ≤ Real.exp ((√Mj + 2) * B) := by
      have h1 : √Mj ≤ Real.exp (√Mj) := by linarith only [Real.add_one_le_exp (√Mj)]
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hB_ge1, Real.sqrt_nonneg Mj]))
    calc √(∫ x in Ioi (0 : ℝ), (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x)
        ≤ Real.exp (C_raw * B - cj * a * Xi ^ 2) * √Mj := (Real.sqrt_le_sqrt hint_le).trans_eq hsqrt_e
      _ ≤ Real.exp (C_raw * B - cj * a * Xi ^ 2) * Real.exp ((√Mj + 2) * B) :=
          mul_le_mul_of_nonneg_left hsM_exp (Real.exp_pos _).le
      _ = Real.exp (Cj * B - cj * a * Xi ^ 2) := by rw [← Real.exp_add]; congr 1; unfold Cj; ring
  have hx2_bd : x2Norm a Iu Iv ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) := by
    have hIu_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Iu x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hIv_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Iv x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hgw_m : AEStronglyMeasurable (gw a) (volume.restrict (Ioi 0)) :=
      (by unfold gw; fun_prop : Continuous (gw a)).aestronglyMeasurable
    have hgw_int : IntegrableOn (fun x => (Iu x ^ 2 + Iv x ^ 2) * gw a x) (Ioi 0) :=
      hsum_int.mono' (((hmIu.pow 2).add (hmIv.pow 2)).mul hgw_m)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
          have hsq_nn : 0 ≤ Iu x ^ 2 + Iv x ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg hsq_nn (gw_pos a x).le)]
          have hle : gw a x ≤ gwHalf a x := by
            unfold gw gwHalf; apply Real.exp_le_exp.mpr; nlinarith only [ha0, sq_nonneg x]
          exact mul_le_mul_of_nonneg_left hle hsq_nn))
    have hle : x2Norm a Iu Iv ≤ √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) := by
      unfold x2Norm xTildeNorm
      rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn, ← integral_add hIu_int hIv_int]
      have hrew : ∫ x in Ioi (0 : ℝ), (Iu x ^ 2 * gwHalf a x + Iv x ^ 2 * gwHalf a x) =
          ∫ x in Ioi (0 : ℝ), (Iu x ^ 2 + Iv x ^ 2) * gwHalf a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      rw [hrew]
      apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on hgw_int hsum_int measurableSet_Ioi fun x _ => ?_
      have hle' : gw a x ≤ gwHalf a x := by
        unfold gw gwHalf; apply Real.exp_le_exp.mpr; nlinarith only [ha0, sq_nonneg x]
      exact mul_le_mul_of_nonneg_left hle' (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hle.trans hxt_bd
  have hsmall : Real.exp (Cj * B - cj * a * Xi ^ 2) ≤ P ^ (-H) := by
    apply annulus_smallness hP_pos
    have hXi_sq : C.R ^ 2 * Real.exp (B / 2) ≤ a * Xi ^ 2 := by
      have ha1 : 1 ≤ a := by linarith only [ha800]
      have hXi_eq : Xi ^ 2 = C.R ^ 2 * Real.exp (B - calW β - 2 * y.h s) := by
        unfold Xi ChartState.Xi ChartState.lam
        have hBdef : chartB ρ ys.β ys.K = B := rfl
        rw [div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg, hBdef, hysβ, hysh]
        congr 2; push_cast; ring
      have hexp : Real.exp (B / 2) ≤ Real.exp (B - calW β - 2 * y.h s) :=
        Real.exp_le_exp.mpr (by linarith only [hcalW_hi, h4log_B2, (abs_le.mp hh_le1).2])
      calc C.R ^ 2 * Real.exp (B / 2)
          ≤ C.R ^ 2 * Real.exp (B - calW β - 2 * y.h s) := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = Xi ^ 2 := hXi_eq.symm
        _ ≤ a * Xi ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha1
    have hlogP_leB : Real.log P ≤ B := by
      have h1 : P ≤ β ^ 2 := by
        have ha_B2 : a + 4 ≤ B := by linarith only [ha_le4, h4log_B2, hB_pos]
        -- Use `P ≤ β * (a + 4) ≤ β^2`
        have h2 : a + 4 ≤ β := by
          have h12 : Real.exp 12 ≤ β := by rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr hlog12
          have hsq1 : (400 : ℝ) ^ 2 ≤ Real.exp 12 := by
            have he1 := Real.exp_one_gt_d9.le
            have h12' : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h12']; have := pow_le_pow_left₀ (by norm_num) he1 12; norm_num at this ⊢; linarith only [this]
          have hsq2 : 400 ≤ √β := by
            rw [show (400 : ℝ) = √(400 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (hsq1.trans h12)
          have hl : Real.log β ≤ 2 * √β := by
            have h1'' : Real.log β = 2 * Real.log √β := by
              rw [← Real.log_rpow (Real.sqrt_pos.mpr hβ_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, Real.sq_sqrt hβ_pos.le]
            linarith only [h1'', Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβ_pos)]
          nlinarith only [ha_le4, hl, hsq2, Real.mul_self_sqrt hβ_pos.le, hlog12]
        nlinarith only [hP_hi, h2, hβ_pos]
      have h2 := Real.log_le_log hP_pos h1; rw [Real.log_pow] at h2; push_cast at h2
      linarith only [h2, h4log_B2, hB_pos]
    have hK_ge : 16 * (Cj + H) / C.R ^ 2 ≤ K_const :=
      (div_le_div_of_nonneg_right (by linarith only [] : 16 * (Cj + H) ≤ 16 * (Cj + H + 1)) (sq_nonneg _)).trans hK_ge4
    have h1 : 16 * (Cj * B + H * Real.log P) ≤ C.R ^ 2 * Real.exp (B / 2) := by
      have hpow : B + 1 ≤ (B + 1) ^ (d_pol + 8) := le_self_pow₀ (by linarith only [hB_pos]) (by omega)
      have h2 : 16 * (Cj + H) / C.R ^ 2 * (B + 1) ≤ Real.exp (B / 2) :=
        (mul_le_mul hK_ge hpow (by positivity) hKconst_pos.le).trans
          (hK_B_exp.trans (Real.exp_le_exp.mpr (by linarith only [hB_pos])))
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C.R)
      have he : C.R ^ 2 * (16 * (Cj + H) / C.R ^ 2 * (B + 1)) = 16 * (Cj + H) * (B + 1) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')]
      rw [he] at h3
      have h4 : 16 * (Cj * B + H * Real.log P) ≤ 16 * (Cj + H) * (B + 1) := by
        nlinarith only [hlogP_leB, hCj_pos, hH, hB_pos]
      exact h4.trans h3
    unfold cj; linarith only [h1, hXi_sq]
  have hysa : ys.a ν = a := by unfold ChartState.a; rw [hysβ]
  have hysP : ys.P ν = P := by unfold ChartState.P; rw [hysβ]
  change IntegrableOn (fun x => Iu x ^ 2 * gwHalf (ys.a ν) x) (Ioi 0) ∧
    IntegrableOn (fun x => Iv x ^ 2 * gwHalf (ys.a ν) x) (Ioi 0) ∧
    √(xTildeNorm (ys.a ν) Iu ^ 2 + xTildeNorm (ys.a ν) Iv ^ 2) ≤ Real.exp (Cj * B - cj * ys.a ν * Xi ^ 2) ∧
    x2Norm (ys.a ν) Iu Iv ≤ Real.exp (Cj * B - cj * ys.a ν * Xi ^ 2) ∧
    Real.exp (Cj * B - cj * ys.a ν * Xi ^ 2) ≤ ys.P ν ^ (-H)
  rw [hysa, hysP]
  exact ⟨hIu_int, hIv_int, hxt_bd, hx2_bd, hsmall⟩

end ThermoBlowup.Dyn.VI
