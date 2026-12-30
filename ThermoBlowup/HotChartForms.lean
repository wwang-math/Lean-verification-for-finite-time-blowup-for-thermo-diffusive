/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.DynHotTempGrad
import ThermoBlowup.StripAbsorption
import ThermoBlowup.AssemblyHot

/-!
# Lemmas `hotstripv5:absorption` and `hottempgradv5:forcing` along the chart of the physical solution

`strip_absorption` (`StripAbsorption.lean`) is the first lemma at one point. For the chart of the physical solution
(`hotstripv5_absorption_chart`) the absorption coefficient `𝒜 = E exp{v + Q_B(y_h + v)}` satisfies `𝒜 ≥ c_AP²`, `c_A = e^{−1}c_E`, on the
strip `x_{k_L} ≤ x ≤ x_{k_R}`; the bound `E ≥ c_EP²` of the reference profile (`(hotstripv5:E)`) is proved with `c_E = 1/1000`.

`hot_forcing_raw` (`HotTempGradient.lean`) is the lemma at one point, with the conclusions of Theorem `hottempv5:theorem` and the
slow chart bounds as hypotheses on numbers. Here it is stated for the chart of the physical solution (`hottempgradv5_forcing_chart`):
the raw temperature equation has the form `v_s − v_xx + a_eff x v_x = H` with `H = εv + LE₀G(v)𝓕 + g` (`rawForcingV`), and
`|H| ≤ N(a)aδ(1 + x)^{1/2}` on `b_h ≤ x ≤ 4Ξ`, `δ = N_δ(a)Δ`. The verification of the pointwise hypotheses is the one in
`hottempgradv5_chart` (`DynHotTempGrad.lean`).
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- **The reference reaction on a hot strip `(hotstripv5:E)`**: for fixed `k_L > 0` and `k_R` there is a threshold such that
`E ≥ P²/1000` on `x_{k_L} ≤ x ≤ x_{k_R}`, `x_k = 1 + (k log P − c₀)/P`. -/
theorem strip_E_lower {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {kL kR : ℝ} (hkL : 0 < kL) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀, 0 < Dyn.refP ν β ∧ ∀ x ∈ Icc (cutPoint kL (Dyn.refP ν β)) (cutPoint kR (Dyn.refP ν β)),
      1 ≤ x ∧ x ≤ 2 ∧ 1 / 1000 * Dyn.refP ν β ^ 2 ≤ profEvalE ν β x := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βAH, hAH⟩ := assembled_hot_hyp canonColdFamily
  obtain ⟨βe, -, henv⟩ := core_envelope_family canonColdFamily
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_poly_le_exp (|kR| + |innerC0| + 1) (1 / 2) 1 (by norm_num))
  have hc0 := innerC0_bounds
  refine ⟨max (max βcf (max βZ βe)) (max (max βAH 2) (max (Real.exp (25 / kL)) (Real.exp A₁))), ?_, fun β hβ => ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      ((le_max_right βAH 2).trans ((le_max_left _ _).trans (le_max_right _ _)))
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2, b7⟩, ⟨b3, b4⟩, b5, b6⟩ := hβ
  have Fc := hcf β b1 ν hνI
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  have hβ0 : 0 < β := by linarith
  have ha50 : (50000 : ℝ) ≤ refA ν β := Fc.ha
  have hlogP : 25 / kL ≤ Real.log (Dyn.refP ν β) := by
    have h := Real.log_le_log (Real.exp_pos _) (b5.trans Fc.hPβ)
    rwa [Real.log_exp] at h
  have h25 : 25 ≤ kL * Real.log (Dyn.refP ν β) := by
    have := mul_le_mul_of_nonneg_left hlogP hkL.le
    rwa [mul_div_cancel₀ _ hkL.ne'] at this
  have hlogP0 : 0 ≤ Real.log (Dyn.refP ν β) := (div_nonneg (by norm_num) hkL.le).trans hlogP
  refine ⟨hP0, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  unfold cutPoint at hx1 hx2
  have hPx : 25 - innerC0 ≤ Dyn.refP ν β * (x - 1) := by
    have h := (div_le_iff₀ hP0).mp (show (kL * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β ≤ x - 1 by linarith)
    linarith
  have hx1' : 1 ≤ x := by
    have h : 0 ≤ (kL * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β := div_nonneg (by linarith [hc0.2]) hP0.le
    linarith
  have hx2' : x ≤ 2 := by
    have hA : A₁ ≤ refA ν β := by
      have h := Real.log_le_log (Real.exp_pos A₁) b6
      rw [Real.log_exp] at h
      exact h.trans Fc.hloga
    have hbig := hA₁ (refA ν β) hA
    have hexpP : Real.exp (1 / 2 * refA ν β) ≤ Dyn.refP ν β := by
      rw [show (1 / 2 : ℝ) * refA ν β = refA ν β / 2 by ring]; exact Fc.hexpP
    have h1 : kR * Real.log (Dyn.refP ν β) ≤ |kR| * refA ν β :=
      (mul_le_mul_of_nonneg_right (le_abs_self kR) hlogP0).trans (mul_le_mul_of_nonneg_left Fc.hlogP (abs_nonneg _))
    have h2 : kR * Real.log (Dyn.refP ν β) - innerC0 ≤ Dyn.refP ν β := by
      refine le_trans ?_ (hbig.trans hexpP)
      rw [pow_one]
      nlinarith [neg_le_abs innerC0, abs_nonneg innerC0, abs_nonneg kR]
    have h3 : (kR * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β ≤ 1 := (div_le_one hP0).mpr h2
    linarith
  refine ⟨hx1', hx2', ?_⟩
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨hy, hG⟩ := hZ β b2 ν hνI
  obtain ⟨ξm, -, -, ⟨-, hPm, -⟩, h3a, -⟩ := hAH β b3 ν hνI _ hy hG
  obtain ⟨Pm, hPmd⟩ : ∃ p, p = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := ⟨_, rfl⟩
  rw [← hPmd] at hPm h3a
  have hPm' : 99 / 100 * Dyn.refP ν β ≤ Pm := hPm
  have h20 : 20 ≤ innerC0 + Pm * (x - 1) := by
    have h := mul_le_mul_of_nonneg_right hPm' (by linarith : 0 ≤ x - 1)
    nlinarith [hc0.1, hc0.2]
  have h3 := h3a x h20 hx2'
  have hPm0 : 0 < Pm := lt_of_lt_of_le (by positivity) hPm'
  have hf : 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    have h := ((henv β b7 ν hνI).2 x hx0).1
    have hβν : 0 < β * ν := mul_pos hβ0 (by linarith)
    exact ((div_pos_iff_of_pos_right hβν).mp h).le
  have hE : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) = profEvalE ν β x := by
    unfold profEvalE
    rw [profW_eq, refW_eq_abs, abs_of_nonneg hx0]
  rw [hE] at h3
  have hE0 : 0 < profEvalE ν β x := Real.exp_pos _
  have hν0 : 0 < ν := by linarith
  have h4 : 1 / 400 * (ν * Pm ^ 2) ≤ profEvalE ν β x := by
    have h : 1 / 400 ≤ profEvalE ν β x / (ν * Pm ^ 2) :=
      h3.trans (mul_le_of_le_one_right (div_nonneg hE0.le (by positivity)) (by linarith))
    rwa [le_div_iff₀ (by positivity)] at h
  have hsq : (99 / 100 : ℝ) ^ 2 * Dyn.refP ν β ^ 2 ≤ Pm ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hPm' 2
    linarith [mul_pow (99 / 100 : ℝ) (Dyn.refP ν β) 2]
  nlinarith [sq_nonneg (Dyn.refP ν β), sq_nonneg Pm]

/-- **Lemma `hotstripv5:absorption` for the chart of the physical solution.** Fix `0 < k_L`, `k_R`. For every even nonnegative
classical solution and every chart trajectory of it, at every time with `β(s)` large and `K(s) > 0`: if
`v(s, x) ≥ −δ` with `δ ≤ 1` at a point of the strip `x_{k_L} ≤ x ≤ x_{k_R}`, then `𝒜(s, x) = E exp{v + Q_B(y_h + v)} ≥ e^{−1}c_EP²`
there, where `E ≥ c_EP²` on the strip with `c_E = 1/1000`. No upper bound on the temperature is used. -/
theorem hotstripv5_absorption_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hρ : 2 ≤ ρ) {kL kR : ℝ} (hkL : 0 < kL) :
    ∃ (cE βstar : ℝ), 0 < cE ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s → 0 < y.K s →
        ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
          cE * (y.state s).P ν ^ 2 ≤ profEvalE ν (y.β s) x ∧
          ∀ δ : ℝ, δ ≤ 1 → -δ ≤ (y.state s).rawZv ν ρ T x →
            Real.exp (-1) * cE * (y.state s).P ν ^ 2 ≤ profEvalE ν (y.β s) x *
              Real.exp ((y.state s).rawZv ν ρ T x +
                lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) := by
  obtain ⟨β₀, hβ₀, h⟩ := strip_E_lower hν1 hν2 (kR := kR) hkL
  refine ⟨1 / 1000, β₀, by norm_num, hβ₀, fun F₀ T₀ F T τmax y s₀ s₁ hctx s hs hβs hK x hx => ?_⟩
  obtain ⟨-, h2⟩ := h (y.β s) hβs
  obtain ⟨-, -, hE⟩ := h2 x hx
  refine ⟨hE, fun δ hδ hv => ?_⟩
  have hβ0 : 0 < y.β s := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK
  have hB0 : 0 < (y.state s).B ρ := by
    show 0 < chartB ρ (y.β s) (y.K s)
    rw [← hΘB]; exact Real.rpow_pos_of_pos hΘ0 _
  have hqΘ : (y.state s).q * (y.state s).Theta ρ = (ρ : ℝ) * (y.state s).B ρ := by
    show y.β s / y.K s * (y.β s / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1)) = (ρ : ℝ) * chartB ρ (y.β s) (y.K s)
    rw [hqΘ', mul_assoc, ← Real.rpow_add_one hΘ0.ne', sub_add_cancel, hΘB]
  have hT : T (y.τ s) ((y.state s).lam ρ * x) = (y.state s).Theta ρ +
      ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) / (y.state s).q := by
    have e : (y.state s).yh ν x + (y.state s).rawZv ν ρ T x =
        (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) := by
      unfold ChartState.rawZv ChartState.yh; dsimp only [ChartTraj.state]; ring
    rw [e, mul_div_cancel_left₀ _ hq0.ne']; ring
  have h3 := strip_absorption (ρ := (ρ : ℝ)) (by linarith) hB0 hΘ0 hq0 hqΘ hT (hctx.nonneg_T _ (hctx.τ_mem s hs) _)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) hE hv hδ
  rw [Real.rpow_natCast] at h3
  exact h3

/-- **The right side of the raw temperature equation** along the chart, `H = εv + LE₀G(v)𝓕 + g` with `E₀ = Ee^{Q_B(y_h)}`,
`G(v) = e^{v + Q_B(y_h + v) − Q_B(y_h)}`, `𝓕 = f + u` and `g = −r − eẇ₀ + εy_h + cF_{a,v}`, `y_h = w₀ − 𝒲 − 2h`, `r = LEf`. -/
noncomputable def rawForcingV (ν : ℝ) (ρ : ℕ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (t x : ℝ) : ℝ :=
  (y.state t).eps ν ρ * (y.state t).rawZv ν ρ T x + ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) *
        Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x) -
          QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) * (y.state t).fullFuel ν ρ F x +
      (-(ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) - (y.state t).speedE ν ρ * (y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t)) + (y.state t).eps ν ρ * (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + y.cVel ν t * (-(x * refW' canonK canonK' ν (y.β t) x) - 2))

set_option maxHeartbeats 6400000 in
/-- **Lemma `hottempgradv5:forcing` for the chart of the physical solution.** Let `1/2 ≤ ν < 1`, `ρ ≥ 2` an integer,
`0 < K₋ ≤ K₊`, `M₀, N_g, N_δ` polynomials, `R > 0`, a hot cut `K_h ≥ 66 + 20p`, and `C_− ≥ 0`, `C_F' ≥ 0`, `J ≥ 0`. There are a
polynomial `N` and a threshold such that for every even nonnegative classical solution and every chart trajectory of it on
`[s₀, s₁]` with `β(s₀)` large which satisfies the gauge `(H1)`, the value conclusions `(hottempv5:bounds)` with `δ = N_δ(a)Δ` and
the fuel input `(hottempv5:fuelinput)` on `b_h ≤ x ≤ 4Ξ`: the raw perturbation `v` solves `v_s = v_xx − a_eff x v_x + H` with
`H = εv + LE₀G(v)𝓕 + g`, and `|H(s, x)| ≤ N(a)aδ(1 + x)^{1/2}` for `b_h ≤ x ≤ 4Ξ`. -/
theorem hottempgradv5_forcing_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ : PosPoly) {R Kh Cm CF J : ℝ} (hR : 0 < R)
    (hKh : 66 + 20 * pExp ρ ≤ Kh) (hCm : 0 ≤ Cm) (hCF : 0 ≤ CF) (hJ : 0 ≤ J) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
              √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤
              Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
                (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
            (y.state s).fullFuel ν ρ F x ≤
              CF * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ s ∈ Ioo s₀ s₁, ∀ x : ℝ, ∃ (vx : ℝ → ℝ) (vxx : ℝ),
          (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZv ν ρ T z) (vx z) z) ∧ HasDerivAt vx vxx x ∧
          HasDerivAt (fun σ => (y.state σ).rawZv ν ρ T x)
            (vxx - y.aEff ν s * x * vx x + rawForcingV ν ρ F T y s x) s) ∧
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          |rawForcingV ν ρ F T y s x| ≤ N.eval ((y.state s).a ν) * (y.state s).a ν *
            (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(1 + x) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    rw [div_le_iff₀ (by linarith)]; linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh0 : 0 < Kh := by linarith
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
  obtain ⟨Nδ', hNδ'⟩ := posPoly_sum_le Nδ Ng
  obtain ⟨β₁, C₀, hC₀, hforce⟩ := hot_forcing_family canonColdFamily (Astar := pExp ρ) hp1.le
  obtain ⟨P₀, -⟩ : ∃ p : ℝ, p = 0 := ⟨0, rfl⟩
  obtain ⟨Kf, hKf0, hKf⟩ := hot_forcing_raw (ρ := (ρ : ℝ)) (C₀ := C₀) (CF := CF) (L := ν⁻¹) (Cm := Cm) (Nc := 1)
    (A := pExp ρ) (J := J) hρ2 hC₀ hCF (inv_nonneg.mpr hν0.le) hCm (by norm_num) hJ
  obtain ⟨Nout, hNout⟩ := posPoly_dominate Kf hKf0 0 Nδ' Nδ
  obtain ⟨βslow, -⟩ : ∃ p : ℝ, p = 0 := ⟨0, rfl⟩
  obtain ⟨βeq, hβeq1, hveq⟩ := raw_v_equation hρ
  obtain ⟨βcont, -⟩ : ∃ p : ℝ, p = 0 := ⟨0, rfl⟩
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nδ' M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨cδM, hcδM⟩ : ∃ c : ℝ, c = Nδ'.coeff 0 * M₀.coeff 0 := ⟨_, rfl⟩
  have hcδM0 : 0 < cδM := by rw [hcδM]; exact mul_pos Nδ'.pos_zero M₀.pos_zero
  have hcM0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨β7, hβ7, h7⟩ := poly_rpow_small (128 * Real.exp 7) 3 (κ := ν⁻¹ + 1 - pExp ρ)
    (η := cδM / 2) (by linarith) (by positivity)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βslow| + |βeq| + |βcont| + |βC| + |βS| + |βZ| + |βA| + |βB| + |β5| + |β6| + |β7| + |β₁| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + |2 / M₀.coeff 0| + |1 / cδM| + |C₀ + 2| + |Real.exp (384 * |P₀| + 1)| + |Real.log (R / 4)| + |Real.exp (C₀ + |Real.log (4 * R)| + 1)| + 5 := ⟨_, rfl⟩
  have hs_slow : βslow ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βslow), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_eq : βeq ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βeq), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cont : βcont ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βcont), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_S : βS ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βS), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_Z : βZ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βZ), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_A : βA ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βA), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_6 : β6 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β6), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_7 : β7 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β7), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_force : β₁ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β₁), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_8 : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cM : 2 / M₀.coeff 0 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (2 / M₀.coeff 0), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cδM : 1 / cδM ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (1 / cδM), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_C0 : C₀ + 2 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (C₀ + 2), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_P0 : Real.exp (384 * |P₀| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (384 * |P₀| + 1)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_R : Real.log (R / 4) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.log (R / 4)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_W : Real.exp (C₀ + |Real.log (4 * R)| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (C₀ + |Real.log (4 * R)| + 1)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_Rabs : |Real.log (R / 4)| ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  refine ⟨Nout, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hfuel
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hmono s hs)
  have hΔdef : ∀ b : ℝ, deltaScale M₀ ρ (refA ν b) b = M₀.eval (refA ν b) * b ^ (1 - pExp ρ) :=
    fun b => rfl
  -- profile facts at a large parameter
  have hprofb : ∀ b : ℝ, βstar ≤ b →
      ColdFacts canonK canonK' ν 7 b ∧
      Nδ.eval (refA ν b) ≤ Nδ'.eval (refA ν b) ∧ Ng.eval (refA ν b) ≤ Nδ'.eval (refA ν b) ∧
      Ng.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤ 1 ∧
      Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤ 1 ∧
      8 * refMu ν b ≤ cδM / 2 * b ^ (1 - pExp ρ) ∧
      b ^ (-pExp ρ) ≤ M₀.coeff 0 / 2 * b ^ (1 - pExp ρ) ∧
      Dyn.refP ν b ^ (-pExp ρ) ≤ cδM * b ^ (1 - pExp ρ) ∧
      P₀ * refA ν b ^ 2 ≤ Dyn.refP ν b ∧
      cδM * b ^ (1 - pExp ρ) ≤ Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b := by
    intro b hb
    have Fc := hCFacts b (hs_C.trans hb) ν hνI
    have ha50 : (50000 : ℝ) ≤ refA ν b := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν b := by linarith
    have ha0 : (0 : ℝ) < refA ν b := by linarith
    have halog : refA ν b ≤ 3 * Real.log b := Fc.halog
    have hloga : Real.log b ≤ refA ν b := Fc.hloga
    have hb5 : (5 : ℝ) ≤ b := hs_five.trans hb
    have hb0 : 0 < b := by linarith
    have hexp : b ^ (1 - pExp ρ) = b ^ (-(pExp ρ - 1)) := by congr 1; ring
    have hr0 : 0 < b ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hb0 _
    have hsum := hNδ' (refA ν b) ha1
    have hNg0 := Ng.eval_nonneg ha0.le
    have hNδ0 := Nδ.eval_nonneg ha0.le
    have hsplit : b ^ (-pExp ρ) = b ^ (1 - pExp ρ) * b⁻¹ := by
      rw [show -pExp ρ = (1 - pExp ρ) + (-1) by ring, Real.rpow_add hb0, Real.rpow_neg_one]
    have hPb : b ≤ Dyn.refP ν b := Fc.hPβ
    refine ⟨Fc, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h5 b (hs_5.trans hb) _ ha1 halog
      rw [pow_zero] at h
      rw [hΔdef, hexp]; linarith
    · have h := h6 b (hs_6.trans hb) _ ha1 halog
      rw [pow_zero] at h
      rw [hΔdef, hexp]; linarith
    · have hμP : refMu ν b * Dyn.refP ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        Fc.hmuP
      have hμ0 : 0 < refMu ν b := Fc.hmu
      have h1 : refMu ν b * b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        le_trans (mul_le_mul_of_nonneg_left hPb hμ0.le) hμP
      have hsplit2 : b ^ (1 - 1 / ν) = b * b ^ (-(ν⁻¹)) := by
        rw [show (1 : ℝ) - 1 / ν = 1 + (-(ν⁻¹)) by rw [one_div]; ring, Real.rpow_add hb0,
          Real.rpow_one]
      rw [hsplit2] at h1
      have h2 : refMu ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹)) := by
        have : refMu ν b * b ≤ (16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹))) * b := by
          linarith
        exact le_of_mul_le_mul_right this hb0
      have h3 := h7 b (hs_7.trans hb) _ ha0.le halog
      have hsplit3 : b ^ (-(ν⁻¹)) = b ^ (-(ν⁻¹ + 1 - pExp ρ)) * b ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      rw [hsplit3] at h2
      have h4 := mul_le_mul_of_nonneg_right h3 hr0.le
      calc 8 * refMu ν b
          ≤ 8 * (16 * Real.exp 7 * refA ν b ^ 3 *
              (b ^ (-(ν⁻¹ + 1 - pExp ρ)) * b ^ (1 - pExp ρ))) := by linarith
        _ = 128 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹ + 1 - pExp ρ)) *
              b ^ (1 - pExp ρ) := by ring
        _ ≤ cδM / 2 * b ^ (1 - pExp ρ) := h4
    · rw [hsplit]
      have h1 : b⁻¹ ≤ (2 / M₀.coeff 0)⁻¹ := inv_anti₀ (by positivity) (hs_cM.trans hb)
      rw [inv_div] at h1
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    · have h0 : Dyn.refP ν b ^ (-pExp ρ) ≤ b ^ (-pExp ρ) :=
        Real.rpow_le_rpow_of_nonpos hb0 hPb (by linarith)
      rw [hsplit] at h0
      have h1 : b⁻¹ ≤ (1 / cδM)⁻¹ := inv_anti₀ (by positivity) (hs_cδM.trans hb)
      rw [one_div, inv_inv] at h1
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    · have hlogb : 384 * |P₀| + 1 ≤ Real.log b := by
        have := Real.log_le_log (Real.exp_pos _) (hs_P0.trans hb)
        rwa [Real.log_exp] at this
      have h1 : P₀ ≤ |P₀| := le_abs_self _
      have h2 : 384 * |P₀| ≤ refA ν b := by linarith
      have ha2 : 0 ≤ refA ν b ^ 2 := sq_nonneg _
      have h3 : 384 * (P₀ * refA ν b ^ 2) ≤ refA ν b * refA ν b ^ 2 := by
        have e1 := mul_le_mul_of_nonneg_right h1 ha2
        have e2 := mul_le_mul_of_nonneg_right h2 ha2
        linarith
      have h4 : refA ν b * refA ν b ^ 2 ≤ refA ν b ^ 4 := by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ refA ν b ^ 3) ha1
        calc refA ν b * refA ν b ^ 2 = refA ν b ^ 3 := by ring
          _ ≤ refA ν b * refA ν b ^ 3 := this
          _ = refA ν b ^ 4 := by ring
      have h5 : refA ν b ^ 4 / 384 ≤ Dyn.refP ν b := Pstar_ge_pow4 ha1
      linarith
    · rw [hΔdef, hcδM]
      have h1 : Nδ'.coeff 0 ≤ Nδ'.eval (refA ν b) := Nδ'.eval_ge_const ha0.le
      have h2 : M₀.coeff 0 ≤ M₀.eval (refA ν b) := M₀.eval_ge_const ha0.le
      have h3 : Nδ'.coeff 0 * M₀.coeff 0 ≤ Nδ'.eval (refA ν b) * M₀.eval (refA ν b) :=
        mul_le_mul h1 h2 hcM0.le (Nδ'.eval_nonneg ha0.le)
      have := mul_le_mul_of_nonneg_right h3 hr0.le
      linarith
  -- chart facts at each time
  have hchart : ∀ t ∈ Icc s₀ s₁, 0 < y.K t ∧ |y.h t| ≤ 1 ∧
      2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) ∧
      7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) ∧
      (y.state t).lam ρ ≤ R / 4 ∧ 1 ≤ Real.log (y.β t) ∧
      |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
    intro t ht
    obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH t ht
    have hβt := hβge t ht
    obtain ⟨Fc, -, -, hσ1, -, -, -, -, -, -⟩ := hprofb (y.β t) hβt
    have hK0 : 0 < y.K t := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β t) := Fc.hlogβ
    have hlog1 : 1 ≤ Real.log (y.β t) := by
      have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
      linarith
    have hh1 : |y.h t| ≤ 1 := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVel ν t)]
    have hc : |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have hB7 : 7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) :=
      hBB (y.β t) (hs_B.trans hβt) (y.K t) hK0 hK2
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    have hW4 : calW (y.β t) ≤ 4 * Real.log (y.β t) := by
      unfold calW
      have : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) :=
        Real.log_le_log (by linarith) (Real.log_le_self hβ0.le)
      linarith
    have hexpo : (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t ≤ Real.log (R / 4) := by
      have h1 : -(y.β t) ≤ Real.log (R / 4) := by
        have := neg_abs_le (Real.log (R / 4))
        linarith [hs_Rabs.trans hβt]
      have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      have h3 : 5 * Real.log (y.β t) ≤ y.β t * Real.log (y.β t) :=
        mul_le_mul_of_nonneg_right hβ5 (by linarith)
      linarith
    have hlam : (y.state t).lam ρ ≤ R / 4 := by
      have := Real.exp_le_exp.mpr hexpo
      rw [Real.exp_log (by positivity)] at this
      exact this
    exact ⟨hK0, hh1, two_calWdot_le hρ (hs_E.trans hβt) hK0 hK2 (hs_8.trans hβt), hB7, hlam,
      hlog1, hc⟩
  -- the hypotheses in explicit form
  have hvalue' : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ 4 * (R / (y.state t).lam ρ) →
      -(Cm * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * √(x / stripCut Kh innerC0 (Dyn.refP ν (y.β t)))) ≤ (y.state t).rawZv ν ρ T x ∧
        (y.state t).rawZv ν ρ T x ≤ (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * (2 - √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x)) :=
    fun t ht x hx1 hx2 => hvalue t ht x ⟨hx1, hx2⟩
  have hfuel' : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ 4 * (R / (y.state t).lam ρ) →
      0 ≤ (y.state t).fullFuel ν ρ F x ∧ (y.state t).fullFuel ν ρ F x ≤ CF * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J) /
        (profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x))) *
        √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x) :=
    fun t ht x hx1 hx2 => hfuel t ht x ⟨hx1, hx2⟩
  have hlaw : ∀ Bq z : ℝ, lawQB ρ Bq z = QBf (ρ : ℝ) Bq z := fun Bq z => by
    unfold lawQB QBf
    rw [Real.rpow_natCast]
  -- comparison of the two scales
  have hδδ' : ∀ b : ℝ, βstar ≤ b → 0 ≤ deltaScale M₀ ρ (refA ν b) b ∧
      0 ≤ Nδ.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ∧
      Nδ.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤
        Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b := by
    intro b hb
    obtain ⟨Fc, hNδle, -, -, -, -, -, -, -, -⟩ := hprofb b hb
    have ha50 : (50000 : ℝ) ≤ refA ν b := Fc.ha
    have ha0 : (0 : ℝ) ≤ refA ν b := by linarith
    have hb0 : 0 < b := by linarith [hs_five.trans hb]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν b) b := by
      rw [hΔdef]
      exact mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hb0.le _)
    exact ⟨hΔ0, mul_nonneg (Nδ.eval_nonneg ha0) hΔ0, mul_le_mul_of_nonneg_right hNδle hΔ0⟩
  have hval : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ 4 * (R / (y.state t).lam ρ) →
      1 ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ∧ -(Cm * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * √(x / stripCut Kh innerC0 (Dyn.refP ν (y.β t)))) ≤ ((y.state t).rawZv ν ρ T x) ∧
        ((y.state t).rawZv ν ρ T x) ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * (2 - √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x)) := by
    intro t ht x hx1 hx2
    obtain ⟨h1, h2⟩ := hvalue' t ht x hx1 hx2
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β t) (hβge t ht)
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have hcut1 : 1 ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β t)) := by
      have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
      have hP0 : 0 < Dyn.refP ν (y.β t) := by
        have : (0 : ℝ) < 10 ^ 8 := by norm_num
        linarith
      have hlogP : 0 ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith)
      have hl1 : 1 ≤ Real.log (Dyn.refP ν (y.β t)) := by
        have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Dyn.refP ν (y.β t) by
          have := Real.exp_one_lt_d9
          have h8 : (3 : ℝ) ≤ 10 ^ 8 := by norm_num
          linarith)
        rwa [Real.log_exp] at h
      have hc0 := innerC0_bounds
      have : 0 ≤ (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t) := by
        apply div_nonneg _ hP0.le
        have : 66 * 1 ≤ Kh * Real.log (Dyn.refP ν (y.β t)) :=
          mul_le_mul (by linarith) hl1 (by norm_num) hKh0.le
        linarith [hc0.2]
      show 1 ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t)
      linarith
    have hx0 : 0 < x := by linarith
    have hsq1 : √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by
        rw [one_pow]; exact (div_le_one hx0).mpr hx1⟩
    refine ⟨hcut1, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hCm)
        (Real.sqrt_nonneg (x / stripCut Kh innerC0 (Dyn.refP ν (y.β t))))
      linarith
    · have := mul_le_mul_of_nonneg_right hle
        (by linarith : (0 : ℝ) ≤ 2 - √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x))
      linarith
  have hslowf : ∀ t ∈ Icc s₀ s₁, ((y.state t).speedE ν ρ) ≤ ((y.state t).eps ν ρ) ∧ ((y.state t).eps ν ρ) ≤ (refA ν (y.β t)) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤ 1 ∧
      |(y.cVel ν t)| ≤ 1 * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧ (Dyn.refP ν (y.β t)) ^ (-pExp ρ) ≤ (refA ν (y.β t)) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧ C₀ + 2 ≤ (chartB ρ (y.β t) (y.K t)) := by
    intro t ht
    have htI : t ∈ Icc s₀ s₁ := ht
    have hβt := hβge t htI
    obtain ⟨hK0, hh1, hBW, hB7, hlam, hlog1, hc⟩ := hchart t htI
    obtain ⟨hK1, hK2, he0, he1, -⟩ := hH t htI
    obtain ⟨Fc, hNδle, hNgle, hσ1, hδ'1, hμ8, hbp, hPp, hP₀a, hcδle⟩ := hprofb (y.β t) hβt
    obtain ⟨hΔ0, -, -⟩ := hδδ' (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hμ0 : 0 < refMu ν (y.β t) := Fc.hmu
    have hr0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    have hδ'0 : 0 ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := mul_nonneg (Nδ'.eval_nonneg ha0.le) hΔ0
    have hA8 : Real.exp (2 * y.h t) ≤ 8 := by
      have : Real.exp (2 * y.h t) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh1).2])
      exact this.trans exp_two_le_eight
    have heps : (y.state t).eps ν ρ = (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) := rfl
    have hAμ : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ cδM / 2 * (y.β t) ^ (1 - pExp ρ) :=
      le_trans (mul_le_mul_of_nonneg_right hA8 hμ0.le) hμ8
    have hehalf : (y.state t).speedE ν ρ ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) / 2 := by
      have h1 : Ng.eval (refA ν (y.β t)) * (y.β t) ^ (-pExp ρ) ≤
          Ng.eval (refA ν (y.β t)) * (M₀.coeff 0 / 2 * (y.β t) ^ (1 - pExp ρ)) :=
        mul_le_mul_of_nonneg_left hbp (Ng.eval_nonneg ha0.le)
      have h2 : M₀.coeff 0 ≤ M₀.eval (refA ν (y.β t)) := M₀.eval_ge_const ha0.le
      have h3 : Ng.eval (refA ν (y.β t)) * (M₀.coeff 0 * (y.β t) ^ (1 - pExp ρ)) ≤
          Nδ'.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) :=
        mul_le_mul hNgle (mul_le_mul_of_nonneg_right h2 hr0.le)
          (mul_nonneg hcM0.le hr0.le) (Nδ'.eval_nonneg ha0.le)
      rw [← hΔdef] at h3
      linarith
    refine ⟨?_, ?_, hδ'1, ?_, ?_, ?_⟩
    · rw [heps]
      linarith [mul_nonneg (Real.exp_pos (2 * y.h t)).le hμ0.le]
    · rw [heps]
      have h1 : (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤ refA ν (y.β t) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := le_mul_of_one_le_left hδ'0 ha1
      linarith
    · rw [one_mul]
      exact hc.trans (mul_le_mul_of_nonneg_right hNgle hΔ0)
    · have h1 : (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤ refA ν (y.β t) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := le_mul_of_one_le_left hδ'0 ha1
      linarith
    · have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      have := hs_C0.trans hβt
      linarith
  have hprof : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kh innerC0 (Dyn.refP ν (y.β t))) (4 * (R / (y.state t).lam ρ)),
      0 < (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) ∧ |(refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + 2 * Real.log x| ≤ C₀ ∧ |(y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t))| ≤ C₀ ∧ 0 ≤ (ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) ∧
        (ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) ≤ (Dyn.refP ν (y.β t)) ^ (-pExp ρ) * x ^ (-(7 / 4 : ℝ)) ∧
        |(-(x * refW' canonK canonK' ν (y.β t) x) - 2)| ≤ C₀ / ((refA ν (y.β t)) * x ^ 2) + (Dyn.refP ν (y.β t)) ^ (-pExp ρ) * x ^ (-(7 / 4 : ℝ)) ∧
        -(chartB ρ (y.β t) (y.K t)) ≤ (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ∧ 0 ≤ 1 + ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + ((y.state t).rawZv ν ρ T x)) / ((ρ : ℝ) * (chartB ρ (y.β t) (y.K t))) ∧
        0 ≤ ((y.state t).fullFuel ν ρ F x) ∧ ((y.state t).fullFuel ν ρ F x) ≤ CF * (refA ν (y.β t)) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * (Dyn.refP ν (y.β t)) ^ (-J) / (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) * √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x) := by
    intro t ht x hx
    obtain ⟨hx1, hx2⟩ := hx
    have htI : t ∈ Icc s₀ s₁ := ht
    have hβt := hβge t htI
    obtain ⟨hK0, hh1, hBW, hB7, hlam, hlog1, hc⟩ := hchart t htI
    obtain ⟨Fc, hNδle, hNgle, hσ1, hδ'1, hμ8, hbp, hPp, hP₀a, hcδle⟩ := hprofb (y.β t) hβt
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β t) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hPβ : y.β t ≤ Dyn.refP ν (y.β t) := Fc.hPβ
    have hlogP0 : 0 ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith)
    have hlogβP : Real.log (y.β t) ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_le_log hβ0 hPβ
    have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    -- the hot cut lies beyond the cut of the forcing lemma
    obtain ⟨hy, hy0⟩ := hZ (y.β t) (hs_Z.trans hβt) ν hνI
    have Fa := hA (y.β t) (hs_A.trans hβt) ν hνI _ hy hy0
    have hηR : innerC0 + Dyn.refP ν (y.β t) * (aR (y.β t) (mZero canonK canonK' (y.β t) ν) - 1) =
        cutZ (y.β t) := Fa.hηR
    have haR : aR (y.β t) (mZero canonK canonK' (y.β t) ν) =
        1 + (cutZ (y.β t) - innerC0) / Dyn.refP ν (y.β t) := by
      have : Dyn.refP ν (y.β t) * (aR (y.β t) (mZero canonK canonK' (y.β t) ν) - 1) =
          cutZ (y.β t) - innerC0 := by linarith
      field_simp
      linarith
    have hcut : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β t)) := by
      rw [haR]
      show _ ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t)
      have hcutZ : cutZ (y.β t) = 6 * Real.log (y.β t) := rfl
      rw [hcutZ]
      have h1 : (66 + 20 * pExp ρ) * Real.log (Dyn.refP ν (y.β t)) ≤ Kh * Real.log (Dyn.refP ν (y.β t)) :=
        mul_le_mul_of_nonneg_right hKh hlogP0
      have h2 : 6 * Real.log (y.β t) - innerC0 + 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) ≤
          Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0 := by linarith
      have e : 1 + (6 * Real.log (y.β t) - innerC0) / Dyn.refP ν (y.β t) +
          20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) =
          1 + (6 * Real.log (y.β t) - innerC0 + 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t))) /
            Dyn.refP ν (y.β t) := by ring
      rw [e]
      have := div_le_div_of_nonneg_right h2 hP0.le
      linarith
    have hR1 : 1 ≤ aR (y.β t) (mZero canonK canonK' (y.β t) ν) := Fa.hR1
    have hx_ge : x ≥ aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := le_trans hcut hx1
    have hx1' : 1 ≤ x := by
      have : 0 ≤ 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := by
        apply div_nonneg _ hP0.le
        exact mul_nonneg (by linarith) hlogP0
      linarith
    have hx0 : 0 < x := by linarith
    obtain ⟨⟨hyh, hwdot, hr0, hr1, hFav⟩, -, -, -⟩ := hforce (y.β t) (hs_force.trans hβt) ν hνI
      (y.h t) 0 0 0 hh1 le_rfl le_rfl x hx_ge
    have hW : refW canonK canonK' ν (y.β t) x = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      rw [refW_eq_abs, abs_of_pos hx0]
    have hWd : (fun β' => refW canonK canonK' ν β' x) =
        fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'
      rw [refW_eq_abs, abs_of_pos hx0]
    have hF : refF canonK canonK' ν (y.β t) x =
        asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _
      rw [abs_of_pos hx0]
    have hW' : refW' canonK canonK' ν (y.β t) x =
        asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
      oddExt_of_nonneg hx0.le
    have hRR : (ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) = profR canonK canonK' ν (y.β t) x := by
      rw [hW, hF]; unfold profR; ring
    have hB0 : 0 < chartB ρ (y.β t) (y.K t) := by
      have : 0 < 7 * y.β t * Real.log (y.β t) := by positivity
      linarith
    have hE0pos : 0 < (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hyh' : |(refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + 2 * Real.log x| ≤ C₀ := by rw [hW]; exact hyh
    have hfu := hfuel' t htI x hx1 hx2
    have hyhdef : (y.state t).yh ν x = (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) := by
      show profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) = _
      rw [profW_eq]; ring
    have hE0eq : profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x)) =
        (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) := by
      rw [hyhdef, hlaw]; rfl
    rw [hE0eq] at hfu
    refine ⟨hE0pos, hyh', ?_, ?_, ?_, ?_, ?_, ?_, hfu.1, ?_⟩
    · rw [hWd]; exact hwdot
    · rw [hRR]; exact hr0
    · rw [hRR]; exact hr1
    · rw [hW']; exact hFav
    · -- `y_h ≥ −B`
      have hyl : -C₀ - 2 * Real.log x ≤ (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) := by linarith [(abs_le.mp hyh').1]
      have hlogx : Real.log x ≤ Real.log (4 * R) -
          ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) := by
        have h1 := Real.log_le_log hx0 hx2
        have h2 : Real.log (4 * (R / (y.state t).lam ρ)) =
            Real.log (4 * R) - Real.log ((y.state t).lam ρ) := by
          rw [show 4 * (R / (y.state t).lam ρ) = 4 * R / (y.state t).lam ρ by ring,
            Real.log_div (by positivity) hlam0.ne']
        have h3 : Real.log ((y.state t).lam ρ) = (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t :=
          Real.log_exp _
        linarith
      have hWlow : 2 * Real.log (y.β t) ≤ calW (y.β t) := by
        unfold calW
        linarith [Real.log_nonneg hlog1]
      have hlogβ : C₀ + |Real.log (4 * R)| + 1 ≤ Real.log (y.β t) := by
        have := Real.log_le_log (Real.exp_pos _) (hs_W.trans hβt)
        rwa [Real.log_exp] at this
      have := le_abs_self (Real.log (4 * R))
      linarith
    · -- physical nonnegativity
      obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
      have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
      have hqΘ : (y.state t).q * (y.state t).Theta ρ = ρ * chartB ρ (y.β t) (y.K t) := by
        show y.β t / y.K t * (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) = _
        rw [hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
        field_simp
      have hYV : (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x = (y.state t).q *
          (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) := by
        show (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) -
          (y.state t).Theta ρ) - profW ν (y.β t) x + (calW (y.β t) + 2 * y.h t)) = _
        rw [profW_eq]; ring
      rw [hYV]
      have hT0 : 0 ≤ T (y.τ t) ((y.state t).lam ρ * x) :=
        hctx.nonneg_T _ (hctx.τ_mem t htI) _
      have hρB : 0 < (ρ : ℝ) * chartB ρ (y.β t) (y.K t) := mul_pos hρ0 hB0
      have e1 : 1 + (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) -
            (y.state t).Theta ρ) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) =
          (y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) := by
        rw [mul_sub, hqΘ]
        field_simp
        ring
      rw [e1]
      exact div_nonneg (mul_nonneg hq0.le hT0) hρB.le
    · -- the fuel barrier with the larger scale
      refine hfu.2.trans ?_
      have hδ2 : (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 := pow_le_pow_left₀ hδ0 hle 2
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hCF ha0.le))
          (Real.rpow_nonneg hP0.le _)) hE0pos.le) (Real.sqrt_nonneg _)
  refine ⟨fun t ht x => ?_, fun t ht x hx => ?_⟩
  · have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hτ0 : 0 < y.τ t := tau_pos hctx t ⟨ht.1, ht.2.le⟩
    obtain ⟨hK0, -, hBW, -, -, -, -⟩ := hchart t htI
    obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hveq ν hνI hctx t ht (hs_eq.trans (hβge t htI)) hK0 hτ0 hBW x
    have hΦ := fullFuel_eq ν ρ F y t x
    have hG : Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) *
        Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x) -
          QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) =
        rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x) := by
      rw [← Real.exp_add]
      show _ = Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x))
      congr 1; ring
    have haeff : y.aEff ν t = refA ν (y.β t) + y.cVel ν t := rfl
    refine ⟨vx, vxx, hvx, hvxx, hvs.congr_deriv ?_⟩
    unfold rawForcingV
    rw [haeff, ← hG, hΦ]
    ring
  · obtain ⟨hcut1, hv1, hv2⟩ := hval t ht x hx.1 hx.2
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hslowf t ht
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hprof t ht x hx
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β t) (hβge t ht)
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith
    have hP1 : (1 : ℝ) ≤ Dyn.refP ν (y.β t) := by
      have h8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith
    have h := hKf (H := rawForcingV ν ρ F T y t x) hcut1 hx.1 ha1 hP1 (hH t ht).2.2.1 g1 g2 (hδ0.trans hle) g3 g4 g5 g6
      k1 k2 k3 k4 k5 k6 k7 k8 hv1 hv2 k9 k10 rfl
    have h2 := hNout (refA ν (y.β t)) ha1
    rw [pow_zero, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : (0 : ℝ) ≤ refA ν (y.β t))
      (mul_nonneg hΔ0 (Real.sqrt_nonneg (1 + x))))
    show _ ≤ Nout.eval (refA ν (y.β t)) * refA ν (y.β t) *
      (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * √(1 + x)
    linarith

end ThermoBlowup.DynCold
