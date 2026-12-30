import ThermoBlowup.FinC4c
import ThermoBlowup.FinC2
import ThermoBlowup.FinalRegionalStrip
import ThermoBlowup.DynV8
import ThermoBlowup.DynV9
import ThermoBlowup.DynHotTempGrad
import ThermoBlowup.DynHotFuelGrad
import ThermoBlowup.DynVIIB2a
import Batteries.Tactic.OpenPrivate

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open private hot_potential_bound' from ThermoBlowup.DynV8

/-- The barrier polynomials and constants of the regional table. -/
structure RegionalConsts where
  /-- The barrier polynomial `M = N_δ`, `δ = N_δ(a)Δ`. -/
  Nδ : PosPoly
  /-- A larger barrier polynomial `N_δ' ≥ N_δ` used for the gradients on the hot region. -/
  Nδ' : PosPoly
  N₁ : PosPoly
  N₂ : PosPoly
  N₃ : PosPoly
  N₇ : PosPoly
  N₈ : PosPoly
  N₉ : PosPoly
  /-- The polynomials of the `q`-moments of the raw preparation. -/
  Nq : ℕ → PosPoly
  Ccap : ℝ

/-- **The conclusions (R1)–(R9) of the table in Section `rc9:regional`** on a chart interval `[s₀, s₁]`. The parameters
`J` (cold reaction order), `[K₁, K₂]` and `J'` (interior hot cuts and suppression order of the absorbing strip) are
arbitrary, subject to the lower bounds for the cuts. -/
structure RegionalRows (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (rc : RegionalConsts)
    (J K₁ K₂ J' : ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  /-- (R1) cold depth: `|v| ≤ NΔ(1 + d)` and `|𝔯| ≤ P^{−J}` on `[0, ζ]`. -/
  R1 : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)),
    |(y.state s).rawZv ν ρ T x| ≤ rc.N₁.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
      (1 + refDepth ν (y.β s) x) ∧
    |rawReactRem ν ρ F T (y.state s) x| ≤ ((y.state s).P ν) ^ (-J)
  /-- (R2) strip gradient: `|∂_x(u, v)| ≤ NPΔ` on the strip of width `M − 1`, which contains all cuts. -/
  R2 : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) (C.M - 1),
    |deriv ((y.state s).rawZu ν ρ F) x| + |deriv ((y.state s).rawZv ν ρ T) x| ≤
      rc.N₂.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)
  /-- (R3) cold gradients `(coldgradv5:physicalpoint)` and `(coldgradv5:physicalmass)`. -/
  R3 : ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let ζ := cutPoint (-C.Kc) P
    let Du := dilOp (ys.rawZu ν ρ F)
    let Dv := dilOp (ys.rawZv ν ρ T)
    (∀ x ∈ Icc 0 ζ, |Du x| ≤ rc.N₃.eval a * μ * P * Δ / gwNu a ν x ∧
      |Dv x| ≤ rc.N₃.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
    √(∫ x in Icc 0 ζ, (Du x ^ 2 + Dv x ^ 2) * gw a x) ≤ rc.N₃.eval a * √P * Δ ∧
    (∫ x in Icc 0 ζ, gwNu a ν x * |Du x|) ≤ rc.N₃.eval a * μ * P * Δ ∧
    √(∫ x in Icc 0 ζ, Du x ^ 2 * gwNu a ν x) ≤ rc.N₃.eval a * √μ * P * Δ
  /-- (R4) absorbing strip: `𝓕 ≤ P^{−J'}` on the interior hot cuts. -/
  R4 : ∀ s ∈ Icc s₀ s₁, ∀ Kx ∈ Icc K₁ K₂,
    (y.state s).fullFuel ν ρ F (cutPoint Kx ((y.state s).P ν)) ≤ ((y.state s).P ν) ^ (-J')
  /-- (R5) exterior fuel: `0 ≤ 𝓕 ≤ 𝓕̄` on `[b_h, 4Ξ]`. -/
  R5 : ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let δ := rc.Nδ.eval a * deltaScale M₀ ρ a (y.β s)
    let bh := cutPoint C.Kh P
    ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x))
      0 ≤ ys.fullFuel ν ρ F x ∧ ys.fullFuel ν ρ F x ≤ a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)
  /-- (R6) hot temperature: the two barriers for `v`, `T ≤ T̄`, and the cap `0 ≤ T ≤ CΘ` on `ℝ`. -/
  R6 : ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let δ := rc.Nδ.eval a * deltaScale M₀ ρ a (y.β s)
    let bh := cutPoint C.Kh P
    (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
      -(rc.N₁.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧ ys.rawZv ν ρ T x ≤ 2 * δ) ∧
    (∀ X ≥ ys.lam ρ * bh,
      let z := flatEll C.R X / ys.lam ρ
      T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) ∧
    (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ rc.Ccap * ys.Theta ρ)
  /-- (R7) hot temperature gradients, near and far. -/
  R7 : ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let δ := rc.Nδ'.eval a * deltaScale M₀ ρ a (y.β s)
    let bh := cutPoint C.Kh P
    (∀ x ∈ Icc (cutPoint C.Kg P) (bh + 2 / a), |dilOp (ys.rawZv ν ρ T) x| ≤ rc.N₇.eval a * P * δ) ∧
    (∀ x ∈ Icc (bh + 2 / a) (2 * ys.Xi ρ C.R),
      |dilOp (ys.rawZv ν ρ T) x| ≤ rc.N₇.eval a * δ * (1 + x) ^ (5 / 2 : ℝ))
  /-- (R8) hot fuel gradients: barrier, reference-subtracted and compensated bounds on `[x(K_g), 2Ξ]`, and the prepared
  fuel tail of the localized field. -/
  R8 : ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let δ := rc.Nδ'.eval a * Δ
    let bh := cutPoint C.Kh P
    let Du := dilOp (ys.rawZu ν ρ F)
    (∀ x ∈ Icc (cutPoint C.Kg P) (2 * ys.Xi ρ C.R),
      let Q := lawQB ρ (ys.B ρ) (ys.yh ν x)
      let Fbar := a * δ ^ 2 * P ^ (-C.Jf) / (profEvalE ν (y.β s) x * Real.exp Q) * √(bh / x)
      |dilOp (ys.fullFuel ν ρ F) x| + |Du x| ≤ rc.N₈.eval a * x * (P + a * x) * Fbar ∧
      |Du x| ≤ rc.N₈.eval a * δ ^ 2 * P ^ (-C.Jf - 1) * (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ)) ∧
      √(profEvalE ν (y.β s) x) * Real.exp Q * |Du x| ≤
        rc.N₈.eval a * δ ^ 2 * P ^ (-C.Jf) * (x ^ (3 / 2 : ℝ) + a / P * x ^ (5 / 2 : ℝ))) ∧
    (∀ x ≥ cutPoint (max C.Kg 110) P,
      |dilOp (ys.cutVu ν ρ χ F) x| ≤ rc.N₈.eval a * Δ ^ 2 * P ^ (-C.Jf - 1) * (1 + x) ^ (7 / 2 : ℝ))
  /-- (R9) raw preparation `(rawprepv5:prepared)`–`(rawprepv5:envelope)`. -/
  R9 : ∀ q : ℕ, ∀ s ∈ Icc s₀ s₁,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let DVu := dilOp (ys.cutVu ν ρ χ F)
    let DVv := dilOp (ys.cutVv ν ρ χ T)
    let gu := fun x => DVu x / (P * Δ)
    let gv := fun x => DVv x / (P * Δ)
    prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ rc.N₉.eval a ∧
    x2Norm a DVu DVv ≤ rc.N₉.eval a * √P * Δ ∧
    (∀ x ∈ Icc 0 3, |DVu x| + |DVv x| ≤ rc.N₉.eval a * P * Δ) ∧
    xNuMass a ν DVu ≤ rc.N₉.eval a * μ * P * Δ ∧
    xNuNorm a ν DVu ≤ rc.N₉.eval a * √μ * P * Δ ∧
    (∀ x ≥ 0, |gu x| + |gv x| ≤ rc.N₉.eval a * (1 + x) ^ 4) ∧
    x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤ (rc.Nq q).eval a / √P

set_option maxHeartbeats 1600000 in
/-- **The potential bound `(hotfuelgradv5:potential)`**: `𝒜 = Ee^{v + Q_B(y_h + v)} ≤ C_pP²` on the hot region `x ≥ b_h`
wherever `v ≤ 2` and `T ≥ 0`. -/
theorem hot_potential_chart {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus Kplus Kh : ℝ} (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (hKh : 106 ≤ Kh) :
    ∃ Cp βstar : ℝ, 0 ≤ Cp ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (T : ℝ → ℝ → ℝ) (ys : ChartState),
      βstar ≤ ys.β → Kminus / 2 ≤ ys.K → ys.K ≤ Kplus → |ys.h| ≤ 1 →
      ∀ x ≥ cutPoint Kh (ys.P ν), ys.rawZv ν ρ T x ≤ 2 → 0 ≤ T ys.τ (ys.lam ρ * x) →
        profEvalE ν ys.β x * Real.exp (ys.rawZv ν ρ T x +
          lawQB ρ (ys.B ρ) (ys.yh ν x + ys.rawZv ν ρ T x)) ≤ Cp * ys.P ν ^ 2 := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  obtain ⟨βForc, C₀, hC₀, hForc⟩ := hot_forcing_family canonColdFamily (Astar := 2) (by norm_num)
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 5) (by norm_num)
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 2) (Kh := Kh) (by norm_num) (by linarith only [hKh])
  obtain ⟨β7, _, h7⟩ := DynCold.chartB_ge_seven hρ hKp
  refine ⟨6 * Real.exp (3 * C₀ + 4), max (max βForc βHP) (max (max βcut β7) (max (Real.exp 1) (2 * (C₀ + 2)))),
    by positivity, fun ν hν T ys hβ hK1 hK2 hh x hx hv hT => ?_⟩
  have b1 : βForc ≤ ys.β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have b2 : βHP ≤ ys.β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have b3 : βcut ≤ ys.β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have b4 : β7 ≤ ys.β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have b5 : Real.exp 1 ≤ ys.β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have b6 : 2 * (C₀ + 2) ≤ ys.β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have hβ0 : 0 < ys.β := lt_of_lt_of_le (Real.exp_pos 1) b5
  have hK0 : 0 < ys.K := by linarith only [hK1, hKm]
  obtain ⟨c1, _, c3⟩ := hcut ys.β b3 ν hν
  have hx1 : 1 ≤ x := c1.trans hx
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have hxR : aR ys.β (mZero canonK canonK' ys.β ν) + 20 * 5 * Real.log (ys.P ν) / ys.P ν ≤ x := by
    refine le_trans ?_ hx
    have h : (2 : ℝ) + 3 = 5 := by norm_num
    rw [h] at c3; exact c3
  have hlog : 1 ≤ Real.log ys.β := by
    have := Real.log_le_log (Real.exp_pos 1) b5; rwa [Real.log_exp] at this
  have hB2 : 2 * (C₀ + 2) ≤ ys.B ρ := by
    have h := h7 ys.β b4 ys.K hK0 hK2
    have h' : ys.β ≤ 7 * ys.β * Real.log ys.β := by nlinarith only [hlog, hβ0]
    exact b6.trans (h'.trans h)
  have hWeq : ∀ z : ℝ, 0 ≤ z → profW ν ys.β z = asmW canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν) z := by
    intro z hz
    show asmW canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν) |z| = _
    rw [abs_of_nonneg hz]
  have hE_le : Real.exp (ys.Wh + ys.yh ν x) ≤ 6 * ys.P ν ^ 2 / x ^ 2 := by
    have h1 := ((hHP ys.β b2 ν hν).2 x hxR).2.2.2
    have h2 : ys.Wh + ys.yh ν x = asmW canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν) x := by
      rw [← hWeq x hx0]; unfold ChartState.yh; ring
    rw [h2]; exact h1
  have hyh_abs : |ys.yh ν x + 2 * Real.log x| ≤ C₀ := by
    have h1 := (hForc ys.β b1 ν hν ys.h 0 0 0 hh le_rfl le_rfl x (by
      have h : (2 : ℝ) + 3 = 5 := by norm_num
      rw [h]; exact hxR)).1.1
    have h2 : ys.yh ν x = asmW canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν) x - calW ys.β - 2 * ys.h := by
      rw [← hWeq x hx0]; unfold ChartState.yh ChartState.Wh; ring
    rw [h2]; exact h1
  have hpos : 0 ≤ 1 + (ys.yh ν x + ys.rawZv ν ρ T x) / ((ρ : ℝ) * ys.B ρ) := by
    rw [Dyn.V.one_add_yh_add_v_div_eq hρ hβ0 hK0 x]
    exact div_nonneg hT (Dyn.V.Theta_pos_of_pos hρ hβ0 hK0).le
  have hpot := (hot_potential_bound' hρ hC₀ hx1 hB2 hE_le hyh_abs hv hpos).2
  have hE_eq : profEvalE ν ys.β x = Real.exp (ys.Wh + ys.yh ν x) := by
    unfold profEvalE ChartState.yh; congr 1; ring
  rw [hE_eq]; exact hpot

/-- The scaled fuel cap `𝓕 ≤ C_fβ` from the physical bound `F ≤ C`. -/
theorem scaled_fuel_cap {ν Cbd Kminus β Kv Fval : ℝ}
    (hν : 0 < ν) (hKm : 0 < Kminus) (hβ : 0 < β)
    (hK : Kminus / 2 ≤ Kv) (hF0 : 0 ≤ Fval) (hF : Fval ≤ Cbd) :
    (β / Kv) * ν * Fval ≤ max (2 * ν * Cbd / Kminus) 1 * β := by
  have hK0 : 0 < Kv := by linarith only [hKm, hK]
  have hCbd : 0 ≤ Cbd := hF0.trans hF
  have h1 : β / Kv ≤ β / (Kminus / 2) := div_le_div_of_nonneg_left hβ.le (by linarith only [hKm]) hK
  have h2 : (β / Kv) * ν * Fval ≤ (β / (Kminus / 2)) * ν * Cbd :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 hν.le) hF hF0 (by positivity)
  have h3 : (β / (Kminus / 2)) * ν * Cbd = (2 * ν * Cbd / Kminus) * β := by field_simp
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le)

set_option maxHeartbeats 6400000 in
/-- **Theorem `rc9:closure`, the regional conclusions (R1)–(R9).** For a datum `D(α)` of the final family and every chart
interval `[s₀, s₁]`, `s₀ < s₁`, on which (TI1)–(TI3) hold, the conclusions (R1)–(R9) of the table of Section
`rc9:regional` hold with constants which depend only on `N_g`, on the initial polynomials and on the cuts. (R10), the
hypotheses (H2), (N1)–(N5), the envelope of the cutoff residual and the tube bounds (T1), (T3), (T3⁺), (T9) are
`C.rc9_closure_final_exists_Kin`; at `s₁ = s₀` the bounds are the initial conditions `C.init_slice_bounds_of_adm`. -/
theorem rc9_regional_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hKc : 70 ≤ C.Kc)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh) (hM : C.Kh + 200 * (C.Jf + 7) ≤ C.M)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C) (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp Ng : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0)
    {J K₁ K₂ J' : ℝ} (hJ : 0 < J) (hJKc : 2 * (J + 1) + 8 ≤ C.Kc)
    (hJ' : 0 < J') (hK₁₂ : K₁ ≤ K₂) (hK₁ : 200 * (J' + 2) + 1 ≤ K₁) (hK₂ : K₂ + 200 * (J' + 2) ≤ C.M) :
    ∃ (rc : RegionalConsts) (βstar : ℝ), 0 < rc.Ccap ∧ Φ.β₁ ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
          ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) τmax F T y s₀ s_ext →
          s₀ < s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
          y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α →
          TubeInputsTIOn Φ.PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
          RegionalRows ν ρ C χ M₀ rc J K₁ K₂ J' F T y s₀ s₁ := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν23 : 2 / 3 < ν := Φ.two_thirds_lt
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hν23]
  have hp32 : pExp ρ < 3 / 2 := hpL.trans hinv
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKh1 : 1401 ≤ C.Kh := by linarith only [hKh, hJf0]
  have hKh20 : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh := by linarith only [hKh, hJf0, hp32]
  have hMKc : C.Kc < C.M - 1 := by linarith only [C.hM_gt_Kc]
  have hKhM : C.Kh < C.M := by linarith only [hM, hJf0]
  have hR0 := C.hR_pos
  -- barriers and initial slice
  obtain ⟨Nδ, Nn, Ngi, CGc, Cbd, βreg, hCbd, hβreg, hreg⟩ := regional_barriers_of_adm Φ hρ hpL
    (by linarith only [hKc]) hKh hM hχ hK2 hAdm M₀ Pf Pamp Ng hPf1 hPamp1
  obtain ⟨Cbd', Nδ0, Ngi0, βinit, hCbd', hβinit, hinit⟩ := init_slice_bounds_of_adm Φ hρ hpL hKh20 hχ hK2 hAdm
    M₀ Pf Pamp hPf1 hPamp1 (Cstar := 1) (Cminus := 1) one_pos le_rfl
  set Cf : ℝ := max (2 * ν * Cbd / C.Kminus) 1 with hCf_def
  have hCf0 : 0 < Cf := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- (R1)
  obtain ⟨Ndep, hdep⟩ := coldtrajv5_depth_chart_explicit_Kc hν1 hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Ng Nn Nn hCf0
    (J := J) hJ (Kc := C.Kc) (max_le (by linarith only [hKc]) hJKc)
  obtain ⟨βdep, _, hDep⟩ := hdep 1 one_pos
  -- (R2)
  obtain ⟨N₂, βst, _, hStrip⟩ := Dyn.V.coldgradv5_strip_of ν ρ C.Kminus C.Kplus hν1 hν2 hρ hpL C.hKminus_pos C.hKmp
    M₀ Ng Nn Ngi (C.M - 1) C.M (by linarith only [hMKc, hKc]) (by linarith only [])
  -- (R3)
  obtain ⟨N₃, βph, _, hPh⟩ := Dyn.V.coldgradv5_physical_of_depth_bound ν ρ C.Kminus C.Kplus
    GradTransport.coldgradv5_theorem_proved hν1 hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Ng Nn N₂ Ngi Cf C.Kc hCf0
    (max_le (by linarith only [hKc]) (by rw [one_div]; linarith only [hKc, hinv, hp32]))
  -- (R4)
  obtain ⟨βR4, _, hR4⟩ := hot_strip_trace_general hν1 hν2 hρ hpL hJ' hK₁₂ hK₁ hK₂ M₀ Ng hCbd'
  -- cap
  obtain ⟨Ccap, _, βcap, hCcap, _, hcapH⟩ := Dyn.V.hottempv5_reserve_of ν ρ C.Kminus C.Kplus hν1 hν2 hρ hpL
    C.hKminus_pos C.hKmp M₀ Ng Nδ Nn Nn C.R C.Kc C.Kh 1 Cbd hR0 (by linarith only [hKc]) (by linarith only [hKh1])
    one_pos hCbd
  obtain ⟨βH, _, hcap⟩ := hcapH 3 (by linarith only [hp32])
  -- (R7)
  let Nδ' : PosPoly := Nδ.mul ((PosPoly.const 1 one_pos).add Nn)
  obtain ⟨N₇, _, βR7, _, hR7⟩ := DynCold.hottempgradv5_chart hν1 hν2 hρ C.hKminus_pos C.hKmp M₀ Ng Nδ' Ngi
    (R := C.R) (Kh := C.Kh) (Kg := C.Kg) (Cm := 1) (CF := 1) (J := C.Jf) (q := 0) hR0
    (by linarith only [hKh1, hp32]) C.hKhg zero_le_one zero_le_one hJf0 le_rfl
  -- (R8)
  obtain ⟨Cp, βpot, hCp, hpot⟩ := hot_potential_chart hρ C.hKminus_pos C.hKmp (Kh := C.Kh) (by linarith only [hKh1])
  obtain ⟨N₈a, βR8, _, hR8⟩ := DynCold.hotfuelgradv5_chart hν1 hν2 hρ C.hKminus_pos C.hKmp M₀ Ng Nδ' Ngi
    (K₀ := C.Kh) (K₁ := C.Kg) (Rg := 2 * C.R) (Re := 4 * C.R) (Cst := 1) (Cp := Cp) (J := C.Jf)
    hKh20 C.hKhg (by linarith only [hR0]) (by linarith only [hR0]) one_pos hCp hJf0
  obtain ⟨N₈b, βR8b, _, hR8b⟩ := Dyn.V.hot_fuel_cutoff_chart hνI hν2 hρ C.hKminus_pos C.hKmp hR0 hχ
    (K₀ := C.Kh) (K₁ := C.Kg) (by linarith only [hKh1]) C.hKhg (Cstar := 1) (Jf := C.Jf) one_pos hJf0 M₀ Ng Nδ Ngi
  -- (R9)
  obtain ⟨N₉, βraw, _, hraw⟩ := Dyn.V.rawprepv5_theorem_proved ν ρ C χ hν1 hν2 hρ hpL hχ M₀ Ng Nδ Nn Ngi 1 Cf 4 Ccap
    one_pos hCf0 le_rfl hCcap
  choose Nq hNq using hraw
  -- small `δ'`, profile facts
  obtain ⟨βsm, hsm⟩ := VIIB.eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1) one_pos (((Nδ'.add Ng).add Nn).mul M₀)
  obtain ⟨βsc, _, hsc⟩ := VIIB.ref_profile_scales hν1 hν2
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨_, βstat, _, hStat⟩ := static_N1_N2_N5_profile hν1 hν2 (Kc := C.Kc) (Kh := C.Kh) (by linarith only [hKc])
    (by linarith only [hKh1])
  let N₁ : PosPoly := Ndep.add Nn
  let rc : RegionalConsts := ⟨Nδ, Nδ', N₁, N₂, N₃, N₇, N₈a.add N₈b, N₉, Nq, Ccap⟩
  set βs1 : ℝ := max (max (max βreg βinit) (max βdep βst)) (max (max βph βR4) (max βH βR7))
  set βs2 : ℝ := max (max (max βpot βR8) (max βR8b βraw)) (max (max βsm βsc) (max βode βstat))
  refine ⟨rc, max βs1 βs2, hCcap, hβreg.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))), ?_⟩
  intro β₀ K₀ hβ₀ α hβs hKlo hKhi hα F T τmax y s₀ s₁ s_ext hctx hlt hs1e hyβ hyK hyτ hyh hTI
  have t1 : βs1 ≤ β₀ := (le_max_left _ _).trans hβs
  have t2 : βs2 ≤ β₀ := (le_max_right _ _).trans hβs
  have eβreg : βreg ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans t1
  have eβinit : βinit ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans t1
  have eβdep : βdep ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans t1
  have eβst : βst ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans t1
  have eβph : βph ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans t1
  have eβR4 : βR4 ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans t1
  have eβH : βH ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans t1
  have eβR7 : βR7 ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans t1
  have eβpot : βpot ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans t2
  have eβR8 : βR8 ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans t2
  have eβR8b : βR8b ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans t2
  have eβraw : βraw ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans t2
  have eβsm : βsm ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans t2
  have eβsc : βsc ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans t2
  have eβode : βode ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans t2
  have eβstat : βstat ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans t2
  have hs01 : s₀ ≤ s₁ := hlt.le
  have hs0I : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
  obtain ⟨⟨hAdmF, hAdmT, hFcap, _⟩, hN15, hTbar, hwide, ⟨hIcold, hIstrip, hIhot⟩, _⟩ :=
    hreg β₀ K₀ hβ₀ α eβreg hKlo hKhi hα F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyβ hyK hyτ hyh hTI
  obtain ⟨⟨_, _, hFcap', _⟩, _, _, _, ⟨hI4, _⟩⟩ :=
    hinit Nδ0 (fun _ _ => le_rfl) β₀ K₀ hβ₀ α eβinit hKlo hKhi hα F T τmax y s₀ s_ext hctx hyβ hyK hyτ hyh
  have hctx1 : ChartCtx ν ρ _ _ τmax F T y s₀ s₁ := chartCtx_restrict hctx hlt hs1e
  have hH1 : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ :=
    (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hTI.1).1
  have hF1 : ContDiff ℝ 1 (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hAdmF.smooth.of_le (by simp)
  have hT1 : ContDiff ℝ 1 (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hAdmT.smooth.of_le (by simp)
  have hβmono : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := fun s hs => by
    rw [← hyβ]; exact VIIA.chartPathCtx_beta_ge_init hctx1.toChartPathCtx hH1 hs
  -- pointwise scale facts
  have hfac : ∀ s ∈ Icc s₀ s₁,
      1 ≤ (y.state s).a ν ∧ 10 ^ 8 ≤ (y.state s).P ν ∧ 0 < y.β s ∧ 0 < (y.state s).mu ν ∧
      0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
      Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 ∧ |y.h s| ≤ 1 ∧
      Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := fun s hs => by
    have h := hsc (y.β s) (eβsc.trans (hβmono s hs))
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx1.β_gt_one s hs)
    have ha1 : 1 ≤ refA ν (y.β s) := by linarith only [h.1]
    have ha0 : 0 ≤ refA ν (y.β s) := by linarith only [ha1]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have h2 := hsm (y.β s) (eβsm.trans (hβmono s hs))
    have h3 : (Nδ'.eval (refA ν (y.β s)) + Ng.eval (refA ν (y.β s)) + Nn.eval (refA ν (y.β s))) *
        deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
      refine le_trans (le_of_eq ?_) h2
      have he : ∀ x : ℝ, (((Nδ'.add Ng).add Nn).mul M₀).eval x =
          (Nδ'.eval x + Ng.eval x + Nn.eval x) * M₀.eval x := fun x => by
        rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_add]
      unfold deltaScale
      rw [he, show -(pExp ρ - 1) = 1 - pExp ρ by ring, mul_assoc]
    have n1 := mul_nonneg (Nδ'.eval_nonneg ha0) hΔ0
    have n2 := mul_nonneg (Ng.eval_nonneg ha0) hΔ0
    have n3 := mul_nonneg (Nn.eval_nonneg ha0) hΔ0
    have h4 := (hH1 s hs).2.2.2.2
    refine ⟨ha1, h.2.2.2.2.1, hβ0, h.2.2.2.2.2.2.2.2.2.2.1, hΔ0, ?_, ?_, ?_⟩
    · show Nδ'.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1
      linarith only [h3, n2, n3]
    · have h5 : |(y.state s).b| + |y.h s| + |y.cVelOn ν (Icc s₀ s₁) s| ≤
          Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := h4
      linarith only [h5, h3, n1, n3, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s₁) s)]
    · show Nn.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1
      linarith only [h3, n1, n2]
  have hNδ' : ∀ b : ℝ, Nδ'.eval b = Nδ.eval b * (1 + Nn.eval b) := fun b => by
    simp only [Nδ', PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  have hNδle : ∀ b : ℝ, 0 ≤ b → Nδ.eval b ≤ Nδ'.eval b ∧ Nn.eval b * Nδ.eval b ≤ Nδ'.eval b := fun b hb => by
    have e1 := Nδ.eval_nonneg hb
    have e2 := Nn.eval_nonneg hb
    rw [hNδ']
    exact ⟨by nlinarith only [e1, e2, mul_nonneg e1 e2], by nlinarith only [e1, e2, mul_nonneg e1 e2]⟩
  have hfuelcap : ∀ s ∈ Icc s₀ s₁, ∀ x : ℝ,
      0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s := fun s hs x => by
    have hF := hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) ((y.state s).lam ρ * x)
    have hβ0 := (hfac s hs).2.2.1
    have hK0 := hctx.K_pos s (hsub hs)
    exact ⟨mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) hF.1,
      scaled_fuel_cap hν0 C.hKminus_pos hβ0 (hTI.1 s hs).1 hF.1 hF.2⟩
  -- cuts inside the strips
  have heta : ∀ s ∈ Icc s₀ s₁, ∀ Kx : ℝ, etaCoord ((y.state s).P ν) (cutPoint Kx ((y.state s).P ν)) =
      Kx * Real.log ((y.state s).P ν) := fun s hs Kx => by
    have hP0 : 0 < (y.state s).P ν := by linarith only [(hfac s hs).2.1]
    unfold etaCoord cutPoint; field_simp [hP0.ne']; ring
  have hlogP : ∀ s ∈ Icc s₀ s₁, 0 ≤ Real.log ((y.state s).P ν) := fun s hs =>
    Real.log_nonneg (by linarith only [(hfac s hs).2.1])
  have hstat : ∀ s ∈ Icc s₀ s₁, 0 ≤ cutPoint (-C.Kc) ((y.state s).P ν) ∧ 1 ≤ cutPoint C.Kh ((y.state s).P ν) :=
    fun s hs => by
      have h := (hStat (y.β s) (eβstat.trans (hβmono s hs))).1
      exact ⟨h.1, h.2.2.1⟩
  have hζmem : ∀ s ∈ Icc s₀ s₁, ∀ Mx : ℝ, C.Kc ≤ Mx →
      cutPoint (-C.Kc) ((y.state s).P ν) ∈ stripSet ((y.state s).P ν) Mx := fun s hs Mx hMx => by
    refine ⟨(hstat s hs).1, ?_⟩
    rw [heta s hs, abs_mul, abs_neg, abs_of_pos (by linarith only [hKc] : 0 < C.Kc), abs_of_nonneg (hlogP s hs)]
    exact mul_le_mul_of_nonneg_right hMx (hlogP s hs)
  -- (R2)
  have hr2 := hStrip _ _ F T τmax y s₀ s₁ hctx1 hF1 hT1 (by rw [hyβ]; exact eβst) hH1
    (fun s hs x hx => (hwide s hs).1 x hx) hIstrip
  -- (R1)
  have hv1 : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)),
      |(y.state s).rawZv ν ρ T x| ≤ Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
        (1 + refDepth ν (y.β s) x) := fun s hs x hx => ((hN15 s hs).1.2 x hx).1
  have hr1 := hDep _ _ F T τmax y s₀ s₁ (by rw [hyβ]; exact eβdep) hctx1 hH1 (fun s hs x _ => hfuelcap s hs x)
    (fun s hs => by
      have h1 := (hwide s hs).1 _ (hζmem s hs C.M (by linarith only [hMKc]))
      linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F (cutPoint (-C.Kc) ((y.state s).P ν)))])
    (hv1 s₀ hs0I)
  -- (R3)
  have hr3 := hPh _ _ F T τmax y s₀ s₁ hctx1 hF1 hT1 (by rw [hyβ]; exact eβph) hH1
    (fun s hs x hx => ⟨(hfuelcap s hs x).1, (hfuelcap s hs x).2, hv1 s hs x hx⟩)
    (fun s hs => hr2 s hs _ (hζmem s hs (C.M - 1) hMKc.le)) hIcold
  -- (R4)
  have hr4 := hR4 _ _ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyτ (by rw [hyβ]; exact eβR4) hTI.1 hFcap'
    (fun s hs x hx => by
      have h1 := (hwide s hs).1 x hx
      have h2 := (hfac s hs).2.2.2.2.2.2.2
      linarith only [h1, h2, abs_nonneg ((y.state s).rawZu ν ρ F x)])
    (fun x hx => by rw [hyβ]; exact hI4 x hx)
  -- hot values
  have hhot : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ C.R),
      0 < x ∧ √(cutPoint C.Kh ((y.state s).P ν) / x) ≤ 1 ∧
      0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := fun s hs x hx => by
    have hb1 := (hstat s hs).2
    have hx0 : 0 < x := by linarith only [hb1, hx.1]
    refine ⟨hx0, ?_, mul_nonneg (Nδ.eval_nonneg (by linarith only [(hfac s hs).1])) (hfac s hs).2.2.2.2.1⟩
    exact Real.sqrt_le_one.mpr ((div_le_one hx0).mpr hx.1)
  -- the cap
  have hcapp := hcap (flatEll C.R) _ _ F T τmax y s₀ s₁ (flatEll_isHotFlattening hR0) hctx1 (by rw [hyβ]; exact eβH) hH1
    (fun s hs X => (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).2)
    (fun s hs => ⟨hv1 s hs, fun x hx => by
      have h1 := ((hN15 s hs).2.1 x hx).1
      have h2 : |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
          Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := h1
      linarith only [h2, abs_nonneg ((y.state s).rawZu ν ρ F x)], hTbar s hs⟩)
  have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn 1 4 Ccap F T y s₀ s₁ := fun s hs =>
    ⟨hN15 s hs, (hcapp s hs).1, fun X => (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).1⟩
  -- (R9)
  have hv2 : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ C.R),
      (y.state s).rawZv ν ρ T x ≤
        2 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := fun s hs x hx => by
    have h := ((hwide s hs).2 x hx).2.2.2
    have h2 := (hhot s hs x hx).2.2
    have h3 := Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x)
    nlinarith only [h, h2, h3]
  have hr9 : ∀ q : ℕ, _ := fun q => hNq q _ _ F T τmax y s₀ s₁ hctx1 hF1 hT1 (by rw [hyβ]; exact eβraw) hH1 hH2
    (fun s hs => ⟨(hwide s hs).1, fun x hx => ⟨((hwide s hs).2 x hx).2.1, ((hwide s hs).2 x hx).2.2.1, hv2 s hs x hx⟩,
      fun X => scaled_fuel_cap hν0 C.hKminus_pos (hfac s hs).2.2.1 (hTI.1 s hs).1
        (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).1 (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).2⟩)
    hIcold hIstrip hIhot
  -- (R8), localized field
  have hr8b := hR8b _ _ F T τmax y s₀ s₁ hctx1 hF1 hT1 (by rw [hyβ]; exact eβR8b) hH1
    (fun s hs => ⟨fun X => ⟨((hcapp s hs).1 X).1, (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).1⟩,
      fun x hx => ⟨((hwide s hs).2 x hx).2.1, hv2 s hs x hx⟩,
      fun x hx => ((hN15 s hs).2.2.1 x ⟨(cutPoint_mono (by linarith only [(hfac s hs).2.1]) C.hKhg.le).trans hx.1, hx.2⟩).2.2.1⟩)
    hIhot.2.2
  -- the trajectory with a two-sided phase derivative
  set y' : ChartTraj := extendH y s₀ s₁
  have hctx' : DynCold.ChartCtx ν ρ _ _ τmax F T y' s₀ s₁ := extendH_toDynCold hctx1
  have hH' : ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y' s₀ s₁ := extendH_chartGaugeH1 hctx1 hH1
  have hst : ∀ s ∈ Icc s₀ s₁, y'.state s = y.state s := fun _ hs => extendH_state_eq hs
  have hβ' : ∀ s, y'.β s = y.β s := fun _ => rfl
  -- values with the larger barrier polynomial
  have hvals : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ C.R),
      (-(1 * (Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
          √(x / cutPoint C.Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
        (y.state s).rawZv ν ρ T x ≤ Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
          (2 - √(cutPoint C.Kh ((y.state s).P ν) / x))) ∧
      0 ≤ (y.state s).fullFuel ν ρ F x ∧
        (y.state s).fullFuel ν ρ F x ≤ 1 * (y.state s).a ν *
          (Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-C.Jf) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
            √(cutPoint C.Kh ((y.state s).P ν) / x) := fun s hs x hx => by
    obtain ⟨g1, g2, g3, g4⟩ := (hwide s hs).2 x hx
    obtain ⟨hx0, hq1, hδ0⟩ := hhot s hs x hx
    obtain ⟨ha1, hP8, hβ0, _, hΔ0, _, _, _⟩ := hfac s hs
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha1]
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    obtain ⟨n1, n2⟩ := hNδle _ ha0
    have m1 := mul_le_mul_of_nonneg_right n1 hΔ0
    have m2 := mul_le_mul_of_nonneg_right n2 hΔ0
    have q0 := Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x)
    have q2 := Real.sqrt_nonneg (x / cutPoint C.Kh ((y.state s).P ν))
    refine ⟨⟨?_, ?_⟩, g1, ?_⟩
    · refine le_trans ?_ g3
      have h := mul_le_mul_of_nonneg_right m2 q2
      linarith only [h]
    · refine g4.trans (mul_le_mul_of_nonneg_right m1 (by linarith only [hq1]))
    · refine g2.trans ?_
      have hE : 0 < profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hsq := pow_le_pow_left₀ hδ0 m1 2
      have hPJ : 0 ≤ (y.state s).P ν ^ (-C.Jf) := Real.rpow_nonneg hP0.le _
      rw [← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hE.le) q0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by linarith only [ha0])) hPJ
  -- differentiability at the initial time
  have hdiff0 : ∀ x, DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x := fun x => by
    have hode0 := hode_all ν hνI (y.β s₀) (by rw [hyβ]; exact eβode)
    have hF0_diff : Differentiable ℝ (F (y.τ s₀)) := by
      have heq : F (y.τ s₀) = familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α := funext fun X => by
        rw [hyτ]; exact hctx.sol.initial_F X
      rw [heq]; exact hAdmF.smooth.differentiable (by simp)
    have hT0_diff : Differentiable ℝ (T (y.τ s₀)) := by
      have heq : T (y.τ s₀) = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α := funext fun X => by
        rw [hyτ]; exact hctx.sol.initial_T X
      rw [heq]; exact hAdmT.smooth.differentiable (by simp)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state s₀).lam ρ * z) x := differentiableAt_id.const_mul _
    exact ⟨((hF0_diff _).comp x hlin).const_mul _,
      ((((hT0_diff _).comp x hlin).sub_const _).const_mul _).sub (hode0.2.2.differentiable (by simp) x)
        |>.add_const _⟩
  obtain ⟨ha01, hP08, _, _, hΔ00, _, _, _⟩ := hfac s₀ hs0I
  have ha00 : 0 ≤ (y.state s₀).a ν := by linarith only [ha01]
  have hNgi0 := Ngi.eval_nonneg ha00
  have m0 := mul_le_mul_of_nonneg_right (hNδle _ ha00).1 hΔ00
  -- (R7)
  have hr7 := hR7 _ _ F T τmax y' s₀ s₁ (by rw [hβ', hyβ]; exact eβR7) hctx' hH'
    (fun s hs x hx => by rw [hst s hs] at hx ⊢; rw [hβ']; exact (hvals s hs x hx).1)
    (fun s hs x hx => by rw [hst s hs] at hx ⊢; rw [hβ']; exact (hvals s hs x hx).2)
    (fun x hx => by
      rw [hst s₀ hs0I] at hx ⊢; rw [hβ']
      refine ⟨(hdiff0 x).2, (hIhot.1 x hx).trans ?_⟩
      exact mul_le_mul_of_nonneg_left m0 (mul_nonneg hNgi0 (by linarith only [hP08])))
    (fun x hx => by
      rw [hst s₀ hs0I] at hx ⊢; rw [hβ']
      refine ⟨(hdiff0 x).2, (hIhot.2.1 x hx).trans ?_⟩
      have hb1 := (hstat s₀ hs0I).2
      have hx0 : 0 ≤ 1 + x := by
        have : 0 ≤ 1 / (y.state s₀).a ν := by positivity
        linarith only [hx.1, hb1, this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m0 hNgi0) (Real.rpow_nonneg hx0 _))
  -- (R8)
  have hXi : ∀ (s : ℝ) (c : ℝ), c * C.R / (y.state s).lam ρ = c * (y.state s).Xi ρ C.R := fun s c => by
    unfold ChartState.Xi; rw [mul_div_assoc]
  have hr8 := hR8 _ _ F T τmax y' s₀ s₁ (by rw [hβ', hyβ]; exact eβR8) hctx' hH'
    (fun s hs x hx => by
      rw [hst s hs] at hx ⊢; rw [hXi] at hx; rw [hβ']; exact (hvals s hs x hx).2)
    (fun s hs x hx => by
      rw [hst s hs] at hx ⊢; rw [hXi] at hx; rw [hβ']
      have hv := hv2 s hs x hx
      have hδ1 : Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hNδle _ (by linarith only [(hfac s hs).1])).1 (hfac s hs).2.2.2.2.1).trans
          (hfac s hs).2.2.2.2.2.1
      exact hpot ν hνI T (y.state s) (eβpot.trans (hβmono s hs)) (hTI.1 s hs).1 (hTI.1 s hs).2.1
        (hfac s hs).2.2.2.2.2.2.1 x hx.1 (by linarith only [hv, hδ1]) ((hcapp s hs).1 _).1)
    (fun x hx => by
      rw [hst s₀ hs0I] at hx ⊢; rw [hXi] at hx; rw [hβ']
      refine ⟨(hdiff0 x).1, (hIhot.2.2 x hx).trans ?_⟩
      obtain ⟨hx0, _, hδ0⟩ := hhot s₀ hs0I x ⟨hx.1.le, hx.2.le⟩
      have hE : 0 < profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hsq := pow_le_pow_left₀ hδ0 m0 2
      have hPJ : 0 ≤ (y.state s₀).P ν ^ (-C.Jf) := Real.rpow_nonneg (by linarith only [hP08]) _
      have hq0 := Real.sqrt_nonneg (cutPoint C.Kh ((y.state s₀).P ν) / x)
      have hlead : 0 ≤ Ngi.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) :=
        mul_nonneg hNgi0 (add_nonneg (by linarith only [hP08]) (mul_nonneg ha00 hx0.le))
      refine mul_le_mul_of_nonneg_left ?_ hlead
      rw [← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hE.le) hq0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by linarith only [ha00])) hPJ)
  -- assembly
  have hadd : ∀ (A B : PosPoly) (b : ℝ), 0 ≤ b → A.eval b ≤ (A.add B).eval b ∧ B.eval b ≤ (A.add B).eval b :=
    fun A B b hb => by
      rw [PosPoly.eval_add]
      exact ⟨by linarith only [B.eval_nonneg hb], by linarith only [A.eval_nonneg hb]⟩
  refine ⟨?_, hr2, hr3, hr4, ?_, ?_, ?_, ?_, hr9⟩
  · intro s hs x hx
    obtain ⟨h1, h2, _⟩ := hr1 s hs x hx
    refine ⟨h1.trans ?_, h2⟩
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [(hfac s hs).1]
    have hd0 : 0 ≤ refDepth ν (y.β s) x :=
      (hStat (y.β s) (eβstat.trans (hβmono s hs))).1.2.2.2.2.2.2.2 x hx.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hadd Ndep Nn _ ha0).1 (hfac s hs).2.2.2.2.1)
      (by linarith only [hd0])
  · intro s hs
    dsimp only
    intro x hx
    obtain ⟨g1, g2, _, _⟩ := (hwide s hs).2 x hx
    refine ⟨g1, g2.trans (le_of_eq ?_)⟩
    rw [one_mul]
  · intro s hs
    refine ⟨fun x hx => ⟨?_, hv2 s hs x hx⟩, hTbar s hs, (hcapp s hs).1⟩
    refine le_trans ?_ ((hwide s hs).2 x hx).2.2.1
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [(hfac s hs).1]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hadd Ndep Nn _ ha0).2 (hhot s hs x hx).2.2)
      (Real.sqrt_nonneg (x / cutPoint C.Kh ((y.state s).P ν)))
    exact neg_le_neg h
  · intro s hs
    have h := hr7 s hs
    rw [hst s hs, hβ'] at h
    exact ⟨h.1, h.2.1⟩
  · intro s hs
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [(hfac s hs).1]
    have hP0 : 0 < (y.state s).P ν := by linarith only [(hfac s hs).2.1]
    obtain ⟨k1, k2⟩ := hadd N₈a N₈b _ ha0
    have hKg0 : 0 ≤ cutPoint C.Kg ((y.state s).P ν) :=
      le_trans (by linarith only [(hstat s hs).2]) (cutPoint_mono (by linarith only [(hfac s hs).2.1]) C.hKhg.le)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h := hr8 s hs x (by rw [hst s hs, hXi]; exact hx)
      rw [hst s hs, hβ'] at h
      have hx0 : 0 ≤ x := hKg0.trans hx.1
      have hE : 0 < profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hPp : ∀ r : ℝ, 0 ≤ (y.state s).P ν ^ r := fun r => Real.rpow_nonneg hP0.le r
      refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩
      · rw [one_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hx0) ?_) ?_
        · exact add_nonneg hP0.le (mul_nonneg ha0 hx0)
        · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha0 (sq_nonneg _)) (hPp _)) hE.le) (Real.sqrt_nonneg _)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (sq_nonneg _)) (hPp _)) ?_
        exact add_nonneg (Real.rpow_nonneg hx0 _) (mul_nonneg (div_nonneg ha0 hP0.le) (Real.rpow_nonneg hx0 _))
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (sq_nonneg _)) (hPp _)) ?_
        exact add_nonneg (Real.rpow_nonneg hx0 _) (mul_nonneg (div_nonneg ha0 hP0.le) (Real.rpow_nonneg hx0 _))
    · refine ((hr8b s hs).2 x hx).trans ?_
      have hx0 : 0 ≤ 1 + x := by
        have : cutPoint C.Kg ((y.state s).P ν) ≤ cutPoint (max C.Kg 110) ((y.state s).P ν) :=
          cutPoint_mono (by linarith only [(hfac s hs).2.1]) (le_max_left _ _)
        linarith only [this, hKg0, hx]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (sq_nonneg _))
        (Real.rpow_nonneg hP0.le _)) (Real.rpow_nonneg hx0 _)

end ThermoBlowup.Dyn.Final.C
