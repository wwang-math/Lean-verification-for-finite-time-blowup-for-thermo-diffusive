/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.HotFuelMatChart
import ThermoBlowup.HotFuelGradientWeak

/-!
# Backward cylinders for the exterior fuel along the chart of the physical solution

Lemma `hotfuelgradv5:cylinders` for the chart: the logarithmic derivatives of the barrier `F̄` (`chartFuelBar`), the inclusion of the
backward cylinders in the value domain, the comparability of `F̄` on a cylinder, and the coefficient bounds of the local estimate
`hotfuelgradv5:local` for the rescaled equation. The chart and profile facts `HotFuelChartW` are proved for every chart trajectory
which satisfies the gauge `(H1)` (`hot_fuel_chartW`).
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

set_option maxHeartbeats 1600000 in
/-- **The chart and profile facts of Section `hotfuelgradv5:section` along a chart trajectory**, with `Ξ = 1/λ` and `C₁ = 3`. -/
theorem hot_fuel_chartW {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hpL : pExp ρ < ν⁻¹) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng Nδ : PosPoly) {Re K₀ : ℝ} (hRe : 0 < Re)
    (hK₀ : 86 ≤ K₀) (βmin : ℝ) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧ 5 ≤ βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s ∧ SlowAt ν ρ Kplus (1 / 2000) y s) ∧
        HotFuelChartW s₀ s₁ (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) K₀ innerC0 3 Re
          (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
          (fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (fun t => 1 / (y.state t).lam ρ)
          (fun t => y.aEff ν t) (fun t => (y.state t).speedE ν ρ) (fun t => (y.state t).Wh) (fun t => (y.state t).B ρ)
          (deriv fun t => (y.state t).Wh) (deriv fun t => (y.state t).B ρ) (fun t x => profW ν (y.β t) x)
          (fun t x => deriv (fun σ => profW ν (y.β σ) x) t) (fun t x => Dyn.profW' ν (y.β t) x) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βpt, hpt⟩ := hot_point_facts hν1 hν2.le hK₀
  obtain ⟨βO, -, hO⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng Nδ one_pos
  obtain ⟨βJ, -, hJ⟩ := raw_continuousOn_all hρ
  obtain ⟨Csc, βsc, hCsc, hsc, -⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (Kminus / 2) Kplus hν1 hν2 hρ hpL (by linarith) (by linarith)
    M₀ Ng Re 1 hRe (by norm_num)
  obtain ⟨βstar, hb, h5, hS⟩ := chart_slowAt hν1 hν2 hρ hKm hKmp M₀ Ng (by norm_num : (0 : ℝ) < 1 / 2000)
    (max (max (max βpt βO) (max βsc βJ)) (max βmin (Real.exp 100)))
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨bpt, bO⟩, bsc, bJ⟩, bm, b100⟩ := hb
  refine ⟨βstar, bm, h5, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1
  have hS' := hS hβs₀ hctx hH1
  have hsl := hO (bO.trans hβs₀) hctx hH1
  refine ⟨hS', ?_⟩
  obtain ⟨cW, cB, -⟩ := chart_scalar_continuousOn hρ hctx (fun s hs => by linarith [(hS' s hs).2.β5]) (fun s hs => (hS' s hs).2.K0)
  obtain ⟨-, -, hwc⟩ := hJ ν hνI hctx (fun s hs => bJ.trans (hS' s hs).1) (fun s hs => (hS' s hs).2.K0)
  have hBlog : ∀ t ∈ Icc s₀ s₁, 13 * Real.log (y.β t) ≤ (y.state t).B ρ := fun t ht => by
    have h := (hS' t ht).2
    have h1 := h.B7
    have h2 : 35 * Real.log (y.β t) ≤ 7 * y.β t * Real.log (y.β t) :=
      mul_le_mul_of_nonneg_right (by linarith [h.β5]) (by linarith [h.logβ])
    show 13 * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t)
    linarith [h.logβ]
  refine
    { slow := hsl
      Wc := cW
      Bc := cB
      WBd := fun t ht => ?_
      B1 := fun t ht => by linarith [hBlog t ht, (hS' t ht).2.logβ]
      w₀c := hwc.mono fun p hp => hp.1
      px := fun t ht x hx1 hx2 => ?_
      pt := fun t ht x hx1 hx2 => ?_ }
  · have htI := Ioo_subset_Icc_self ht
    obtain ⟨hβt, h⟩ := hS' t htI
    have ha50 := h.a5
    obtain ⟨hWd, hBd⟩ := clock_derivs hρ y (by linarith [h.β5]) h.K0 h.BW (hctx.dβ t ht) (hctx.dK t ht) (hctx.dh t ht)
    refine ⟨hWd.differentiableAt.hasDerivAt, hBd.differentiableAt.hasDerivAt, by rw [hWd.deriv, hBd.deriv]; rfl, ?_⟩
    have hh' : deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t := by unfold ChartTraj.cVel; ring
    rw [hWd.deriv, hh']
    have hc4 : |calWdot (y.β t)| ≤ 4 := by
      unfold calWdot
      have h2 : 0 ≤ 2 / Real.log (y.β t) := div_nonneg (by norm_num) (by linarith [h.logβ])
      have h3 : 2 / Real.log (y.β t) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [h.logβ])]; linarith [h.logβ]
      rw [abs_of_nonneg (by linarith)]; linarith
    have t1 : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 4 * (1 / 2000) := by
      rw [abs_mul, abs_of_nonneg h.e0]; exact mul_le_mul hc4 h.e1 h.e0 (by norm_num)
    have t2 : |2 * refA ν (y.β t) * (y.state t).b| ≤ 2 * refA ν (y.β t) * (1 / 2000) := by
      rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left h.b1 (by linarith)
    have t3 := h.c1
    have t4 := abs_add_le (calWdot (y.β t) * (y.state t).speedE ν ρ) (2 * (2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t))
    have t5 := abs_sub (2 * refA ν (y.β t) * (y.state t).b) (y.cVel ν t)
    rw [abs_mul 2, abs_two] at t4
    show _ ≤ refA ν (y.β t)
    linarith
  · obtain ⟨hβt, h⟩ := hS' t ht
    obtain ⟨⟨hb1, hb2⟩, hprof⟩ := hpt (y.β t) (bpt.trans hβt)
    have hx1' : 1 ≤ x := hb1.trans hx1.le
    have hx0 : 0 < x := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith [h.a5]
    obtain ⟨-, -, hwl, -, hw1, hw1b, -, -⟩ := hprof x hx1.le
    have hx8 : x ≤ 1 * (y.state t).Xi ρ Re := by
      show x ≤ 1 * (Re / (y.state t).lam ρ)
      have e : Re * (1 / (y.state t).lam ρ) = 1 * (Re / (y.state t).lam ρ) := by ring
      rw [← e]; exact hx2.le
    have hH := hH1 t ht
    have hlo := (hsc (y.state t) (bsc.trans hβt) hH.1 hH.2.1 (le_trans (by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVel ν t)] :
        |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVel ν t|) hH.2.2.2.2)).1 x ⟨hx0.le, hx8⟩
    refine ⟨hw1, hlo, ?_, hw1b⟩
    -- `y_h ≤ B`
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1'
    have hl50 : Real.log 50 ≤ 4 := by
      have he4 : (50 : ℝ) < Real.exp 4 := by
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have := pow_lt_pow_left₀ he (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
        rw [h4]; norm_num at this ⊢; linarith
      have hl := Real.log_lt_log (by norm_num) he4
      rw [Real.log_exp] at hl; exact hl.le
    have hlogP : Real.log (Dyn.refP ν (y.β t)) ≤ 1 + Real.log (y.β t) + Real.log (refA ν (y.β t)) := by
      have hPle : Dyn.refP ν (y.β t) ≤ 2 * y.β t * refA ν (y.β t) := h.cold.hPβa
      have h1 := Real.log_le_log h.P0 hPle
      rw [Real.log_mul (mul_pos two_pos h.β0).ne' ha0.ne', Real.log_mul two_ne_zero h.β0.ne'] at h1
      have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    have hloga' : Real.log (refA ν (y.β t)) ≤ 3 * Real.log (y.β t) := (Real.log_le_self ha0.le).trans h.cold.halog
    have hWlo : 2 * Real.log (y.β t) - 1 ≤ (y.state t).Wh := by
      show _ ≤ calW (y.β t) + 2 * y.h t
      unfold calW
      have h1 := Real.log_nonneg h.logβ
      have h2 := (abs_le.mp h.h1).1
      linarith
    have h1 := (abs_le.mp hwl).2
    have h2 := hBlog t ht
    show profW ν (y.β t) x - (y.state t).Wh ≤ (y.state t).B ρ
    linarith [h.logβ]
  · have htI := Ioo_subset_Icc_self ht
    obtain ⟨hβt, h⟩ := hS' t htI
    obtain ⟨-, hprof⟩ := hpt (y.β t) (bpt.trans hβt)
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith [h.a5]
    have hdβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hctx.dβ t ht
    obtain ⟨-, -, -, ⟨wd, hwd, hwdb⟩, -, -, hw1c, -⟩ := hprof x hx1.le
    have hwt : HasDerivAt (fun σ => profW ν (y.β σ) x) (wd * (y.β t * (y.state t).speedE ν ρ)) t :=
      HasDerivAt.comp (h₂ := fun b => profW ν b x) t hwd hdβ
    refine ⟨hwt.differentiableAt.hasDerivAt, ?_⟩
    rw [hwt.deriv]
    have hwtb : |wd * (y.β t * (y.state t).speedE ν ρ)| ≤ 450 * (1 / 2000) := by
      rw [show wd * (y.β t * (y.state t).speedE ν ρ) = y.β t * wd * (y.state t).speedE ν ρ by ring, abs_mul,
        abs_of_nonneg h.e0]
      exact mul_le_mul hwdb h.e1 h.e0 (by norm_num)
    have haeff2 : |y.aEff ν t| ≤ 2 * refA ν (y.β t) := by
      show |refA ν (y.β t) + y.cVel ν t| ≤ _
      have h1 := abs_le.mp h.c1
      have h2 := h.a5
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have h6 : |y.aEff ν t * (x * Dyn.profW' ν (y.β t) x + 2)| ≤ 6 := by
      rw [abs_mul]
      have h1 := mul_le_mul haeff2 hw1c (abs_nonneg _) (by linarith)
      rwa [show 2 * refA ν (y.β t) * (3 / refA ν (y.β t)) = 6 by field_simp; norm_num] at h1
    have h7 := abs_add_le (wd * (y.β t * (y.state t).speedE ν ρ)) (y.aEff ν t * (x * Dyn.profW' ν (y.β t) x + 2))
    show _ ≤ refA ν (y.β t)
    linarith [h.a5]

lemma chartFuelBar_pos {ν : ℝ} {ρ : ℕ} {M₀ Nδ : PosPoly} {Cst J Kh Kplus η : ℝ} {y : ChartTraj} {t x : ℝ} (hCst : 0 < Cst)
    (h : SlowAt ν ρ Kplus η y t) (hx : 0 < x) (hb : 0 < cutPoint Kh ((y.state t).P ν)) :
    0 < chartFuelBar ν ρ M₀ Nδ Cst J Kh y t x := by
  have ha0 : (0 : ℝ) < (y.state t).a ν := by
    have : (50000 : ℝ) ≤ (y.state t).a ν := h.a5
    linarith
  have hP0 : 0 < (y.state t).P ν := h.P0
  have hδ0 : 0 < Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
    mul_pos (Nδ.eval_pos ha0.le) (mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos h.β0 _))
  have hE0 : 0 < profEvalE ν (y.β t) x * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x)) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold chartFuelBar
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hCst ha0) (pow_pos hδ0 2)) (Real.rpow_pos_of_pos hP0 _))
    (inv_pos.mpr hE0)) (Real.sqrt_pos.mpr (div_pos hb hx))

set_option maxHeartbeats 1600000 in
/-- **Lemma `hotfuelgradv5:cylinders` for the chart of the physical solution.** Let `K₁ > K₀ ≥ 86`, `0 < R_g < R_e`, `J ≥ 0`,
`C_* > 0`, `C_p ≥ 0`. There are fixed `c > 0`, `C_x`, `C_t`, `Λ` such that for every chart trajectory with large `β(s₀)` which satisfies
the gauge `(H1)`: on the value domain `b₀ < x < R_e/λ` the barrier `F̄` has `|∂_x log F̄| ≤ C_x/x` and `|∂_s log F̄| ≤ C_ta`
(`(hotfuelgradv5:logvariation)`); and for every `(s, x)` with `b₁(s) ≤ x ≤ R_g/λ(s)` and `r = c/(P + ax)`, the backward cylinder of
spatial radius `2r` and time length `r²`, truncated at `s₀`, lies in the value domain, `e^{−Λ}F̄(s, x) ≤ F̄(t, y) ≤ e^ΛF̄(s, x)` on it,
and the rescaled equation meets the coefficient bounds of Lemma `hotfuelgradv5:local` (`hotfuelgradv5_local_stated`):
`r|a_eff|x + r²|a_eff| ≤ 1/80`, and `r²|ε − 𝒜| ≤ 1 + C_p` when `0 ≤ 𝒜 ≤ C_pP²` on the value domain (`(hotfuelgradv5:potential)`). -/
theorem hotfuelgradv5_cylinders_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hpL : pExp ρ < ν⁻¹) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng Nδ : PosPoly) {K₀ K₁ Rg Re Cst J Cp : ℝ}
    (hK₀ : 86 ≤ K₀) (hK₁ : K₀ < K₁) (hRg : 0 < Rg) (hRe : Rg < Re) (hCst : 0 < Cst) (hJ : 0 ≤ J) (hCp : 0 ≤ Cp) :
    ∃ c Cx Ct Λ βstar : ℝ, 0 < c ∧ 0 ≤ Λ ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
            lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤ Cp * (y.state s).P ν ^ 2) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Ioo (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          ∃ ℓ, HasDerivAt (fun z => Real.log (chartFuelBar ν ρ M₀ Nδ Cst J K₀ y s z)) ℓ x ∧ |ℓ| ≤ Cx / x) ∧
        (∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          ∃ ℓ, HasDerivAt (fun σ => Real.log (chartFuelBar ν ρ M₀ Nδ Cst J K₀ y σ x)) ℓ s ∧ |ℓ| ≤ Ct * (y.state s).a ν) ∧
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ),
          ∀ r, r = c / ((y.state s).P ν + (y.state s).a ν * x) → 0 < r ∧
            ∀ t ∈ Icc s₀ s, s - r ^ 2 ≤ t →
              cutPoint K₀ ((y.state t).P ν) < x - 2 * r ∧ x + 2 * r < Re / (y.state t).lam ρ ∧
              |r * (y.aEff ν t * x)| + |r ^ 2 * y.aEff ν t| ≤ 1 / 80 ∧
              ∀ z ∈ Icc (x - 2 * r) (x + 2 * r),
                chartFuelBar ν ρ M₀ Nδ Cst J K₀ y t z ≤ Real.exp Λ * chartFuelBar ν ρ M₀ Nδ Cst J K₀ y s x ∧
                chartFuelBar ν ρ M₀ Nδ Cst J K₀ y s x ≤ Real.exp Λ * chartFuelBar ν ρ M₀ Nδ Cst J K₀ y t z ∧
                |r ^ 2 * ((y.state t).eps ν ρ - profEvalE ν (y.β t) z * Real.exp ((y.state t).rawZv ν ρ T z +
                  lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z)))| ≤ 1 + Cp := by
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hCl : (0 : ℝ) ≤ 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by positivity
  obtain ⟨P₀, c₁, Cx, Ct, Λ, hc₁, -, hΛ, hcyl⟩ := hot_fuel_cylinders_weak (ρ := (ρ : ℝ)) (ν₀ := ν) (J := J) (Cst := Cst)
    (K₀ := K₀) (K₁ := K₁) (c₀ := innerC0) (Cl := 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) (C₁ := 3) (Rg := Rg) (Re := Re)
    hρ2 hν0 hν2.le hJ hCst (by linarith) hK₁ hCl (by norm_num) hRg hRe
  obtain ⟨c, hc⟩ : ∃ c, c = min (c₁ / 2) (1 / 400) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcc₁ : c ≤ c₁ / 2 := by rw [hc]; exact min_le_left _ _
  have hc4 : c ≤ 1 / 400 := by rw [hc]; exact min_le_right _ _
  obtain ⟨βstar, hbm, h5, hW⟩ := hot_fuel_chartW hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nδ (Re := Re) (K₀ := K₀) (by linarith) hK₀
    (Real.exp (384 * |P₀| + 1))
  refine ⟨c, Cx, Ct, Λ, βstar, hc0, hΛ, by linarith, fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hpot => ?_⟩
  obtain ⟨hS, hchart⟩ := hW hβs₀ hctx hH1
  have hP₀a : ∀ t ∈ Icc s₀ s₁, P₀ * refA ν (y.β t) ^ 2 ≤ Dyn.refP ν (y.β t) := by
    intro t ht
    obtain ⟨hβt, h⟩ := hS t ht
    have hlogb : 384 * |P₀| + 1 ≤ Real.log (y.β t) := by
      have := Real.log_le_log (Real.exp_pos _) (hbm.trans hβt)
      rwa [Real.log_exp] at this
    have hloga : Real.log (y.β t) ≤ refA ν (y.β t) := h.cold.hloga
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith [h.a5]
    have h1 : P₀ ≤ |P₀| := le_abs_self _
    have h2 : 384 * |P₀| ≤ refA ν (y.β t) := by linarith
    have ha2 : 0 ≤ refA ν (y.β t) ^ 2 := sq_nonneg _
    have h3 : 384 * (P₀ * refA ν (y.β t) ^ 2) ≤ refA ν (y.β t) * refA ν (y.β t) ^ 2 := by
      have e1 := mul_le_mul_of_nonneg_right h1 ha2
      have e2 := mul_le_mul_of_nonneg_right h2 ha2
      linarith
    have h4 : refA ν (y.β t) * refA ν (y.β t) ^ 2 ≤ refA ν (y.β t) ^ 4 := by
      have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ refA ν (y.β t) ^ 3) ha1
      calc refA ν (y.β t) * refA ν (y.β t) ^ 2 = refA ν (y.β t) ^ 3 := by ring
        _ ≤ refA ν (y.β t) * refA ν (y.β t) ^ 3 := this
        _ = refA ν (y.β t) ^ 4 := by ring
    have h5 : refA ν (y.β t) ^ 4 / 384 ≤ Dyn.refP ν (y.β t) := Pstar_ge_pow4 ha1
    linarith
  obtain ⟨k1, k2, k3, k4⟩ := hcyl hchart hP₀a
  -- the barrier in the form of the general theorem
  have hcut0 : ∀ t ∈ Icc s₀ s₁, 0 < cutPoint K₀ (Dyn.refP ν (y.β t)) := fun t ht => by
    have h : 1 ≤ cutPoint K₀ (Dyn.refP ν (y.β t)) := (k4 t ht).1
    linarith
  have hbar : ∀ t ∈ Icc s₀ s₁, ∀ z, 0 < z → chartFuelBar ν ρ M₀ Nδ Cst J K₀ y t z =
      fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (fun t => (y.state t).Wh)
        (fun t => (y.state t).B ρ) (fun t x => profW ν (y.β t) x) t z := fun t ht z hz =>
    chartFuelBar_eq_hotBar hz (hcut0 t ht)
  have hpos : ∀ t ∈ Icc s₀ s₁, ∀ z, 0 < z → 0 < chartFuelBar ν ρ M₀ Nδ Cst J K₀ y t z := fun t ht z hz =>
    chartFuelBar_pos hCst (hS t ht).2 hz (hcut0 t ht)
  have hRe' : ∀ t, Re * (1 / (y.state t).lam ρ) = Re / (y.state t).lam ρ := fun t => mul_one_div _ _
  have hRg' : ∀ t, Rg * (1 / (y.state t).lam ρ) = Rg / (y.state t).lam ρ := fun t => mul_one_div _ _
  refine ⟨fun s hs x hx => ?_, fun s hs x hx => ?_, fun s hs x hx r hr => ?_⟩
  · have hx0 : 0 < x := (hcut0 s hs).trans hx.1
    obtain ⟨ℓ, hℓ, hℓb⟩ := k1 s hs x hx.1 (by rw [hRe']; exact hx.2)
    refine ⟨ℓ, ?_, hℓb⟩
    have h1 := hbar s hs x hx0
    have hE : chartFuelBar ν ρ M₀ Nδ Cst J K₀ y s =ᶠ[𝓝 x] _ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun z hz => hbar s hs z hz
    have h2 := (hℓ.congr_of_eventuallyEq hE).log (hpos s hs x hx0).ne'
    refine h2.congr_deriv ?_
    rw [h1, mul_div_cancel_left₀]
    rw [← h1]; exact (hpos s hs x hx0).ne'
  · have hsI := Ioo_subset_Icc_self hs
    have hx0 : 0 < x := (hcut0 s hsI).trans hx.1
    obtain ⟨ℓ, hℓ, hℓb⟩ := k2 s hs x hx.1 (by rw [hRe']; exact hx.2)
    refine ⟨ℓ, ?_, hℓb⟩
    have h1 := hbar s hsI x hx0
    have hE : (fun σ => chartFuelBar ν ρ M₀ Nδ Cst J K₀ y σ x) =ᶠ[𝓝 s] _ :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun σ hσ => hbar σ (Ioo_subset_Icc_self hσ) x hx0
    have h2 := (hℓ.congr_of_eventuallyEq hE).log (hpos s hsI x hx0).ne'
    refine h2.congr_deriv ?_
    rw [h1, mul_div_cancel_left₀]
    rw [← h1]; exact (hpos s hsI x hx0).ne'
  · obtain ⟨hβs, h⟩ := hS s hs
    obtain ⟨hr₁0, hr8, hx1, hcy⟩ := k3 s hs x hx.1 (by rw [hRg']; exact hx.2) _ rfl
    have hx0 : 0 < x := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith [h.a5]
    have hD : 0 < Dyn.refP ν (y.β s) + refA ν (y.β s) * x := add_pos h.P0 (mul_pos ha0 hx0)
    have hr' : r = c / (Dyn.refP ν (y.β s) + refA ν (y.β s) * x) := hr
    have hr0 : 0 < r := by rw [hr']; exact div_pos hc0 hD
    have hrr₁ : 2 * r ≤ c₁ / (Dyn.refP ν (y.β s) + refA ν (y.β s) * x) := by
      rw [hr', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = c₁ / (Dyn.refP ν (y.β s) + refA ν (y.β s) * x) := ⟨_, rfl⟩
    rw [← hr₁] at hrr₁ hcy hr₁0
    refine ⟨hr0, fun t ht hts => ?_⟩
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    obtain ⟨hβt, h't⟩ := hS t htI
    have hts' : s - r₁ ^ 2 / 2 ≤ t := by nlinarith
    obtain ⟨m1, m2, -, -, hPt, hat, m3⟩ := hcy t ht hts'
    have hlow : cutPoint K₀ (Dyn.refP ν (y.β t)) < x - 2 * r := lt_of_lt_of_le m1 (by linarith)
    have hup : x + 2 * r < Re / (y.state t).lam ρ := by
      rw [← hRe']; exact lt_of_le_of_lt (by linarith) m2
    -- the drift
    have hap : refA ν (y.β t) ≤ 2 * refA ν (y.β s) := hat
    have haeff : |y.aEff ν t| ≤ 4 * refA ν (y.β s) := by
      show |refA ν (y.β t) + y.cVel ν t| ≤ _
      have h1 := abs_le.mp h't.c1
      have h2 := h't.a5
      have h3 := h.a5
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have hrD : r * (Dyn.refP ν (y.β s) + refA ν (y.β s) * x) = c := by rw [hr', div_mul_cancel₀ _ hD.ne']
    have hrax : r * (refA ν (y.β s) * x) ≤ c := by
      have := mul_pos hr0 h.P0
      linarith [hrD, mul_add r (Dyn.refP ν (y.β s)) (refA ν (y.β s) * x)]
    have hrP : r * Dyn.refP ν (y.β s) ≤ c := by
      have := mul_pos hr0 (mul_pos ha0 hx0)
      linarith [hrD, mul_add r (Dyn.refP ν (y.β s)) (refA ν (y.β s) * x)]
    have hra : r * refA ν (y.β s) ≤ c := by
      have h1 : refA ν (y.β s) ≤ refA ν (y.β s) * x := le_mul_of_one_le_right ha0.le hx1
      exact (mul_le_mul_of_nonneg_left h1 hr0.le).trans hrax
    have hP1 : 1 ≤ Dyn.refP ν (y.β s) := le_trans (by norm_num) h.P8
    have hr1 : r ≤ c := (le_mul_of_one_le_right hr0.le hP1).trans hrP
    have hdrift : |r * (y.aEff ν t * x)| + |r ^ 2 * y.aEff ν t| ≤ 1 / 80 := by
      have e1 : |r * (y.aEff ν t * x)| ≤ 4 * c := by
        rw [abs_mul, abs_of_pos hr0, abs_mul, abs_of_pos hx0]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haeff hx0.le) hr0.le
        linarith
      have e2 : |r ^ 2 * y.aEff ν t| ≤ 4 * (c * c) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        have h1 := mul_le_mul_of_nonneg_left haeff (sq_nonneg r)
        have h2 : r * (r * refA ν (y.β s)) ≤ c * c := mul_le_mul hr1 hra (mul_pos hr0 ha0).le hc0.le
        calc r ^ 2 * |y.aEff ν t| ≤ r ^ 2 * (4 * refA ν (y.β s)) := h1
          _ = 4 * (r * (r * refA ν (y.β s))) := by ring
          _ ≤ 4 * (c * c) := by linarith
      have e3 : c * c ≤ 1 / 400 * (1 / 400) := mul_le_mul hc4 hc4 hc0.le (by norm_num)
      linarith
    refine ⟨hlow, hup, hdrift, fun z hz => ?_⟩
    have hz0 : 0 < z := (hcut0 t htI).trans (lt_of_lt_of_le hlow hz.1)
    obtain ⟨n1, n2⟩ := m3 z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [← hbar t htI z hz0, ← hbar s hs x hx0] at n1 n2
    refine ⟨n1, n2, ?_⟩
    -- the potential
    have hA1 := hpot t htI z ⟨(lt_of_lt_of_le hlow hz.1).le, (lt_of_le_of_lt hz.2 hup).le⟩
    have hA0 : 0 ≤ profEvalE ν (y.β t) z * Real.exp ((y.state t).rawZv ν ρ T z +
        lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z)) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hPt' : (y.state t).P ν ≤ 2 * Dyn.refP ν (y.β s) := hPt
    have hPt0 : 0 < (y.state t).P ν := h't.P0
    have hrPt : r ^ 2 * (y.state t).P ν ^ 2 ≤ 1 := by
      have h1 : r * (y.state t).P ν ≤ 2 * c := by
        have := mul_le_mul_of_nonneg_left hPt' hr0.le
        linarith
      have h2 : (r * (y.state t).P ν) ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (mul_pos hr0 hPt0).le h1 2
      have h3 : (2 * c) ^ 2 ≤ 1 := by nlinarith
      rw [← mul_pow]; exact h2.trans h3
    have hr21 : r ^ 2 ≤ 1 := by nlinarith
    have hAr : r ^ 2 * (profEvalE ν (y.β t) z * Real.exp ((y.state t).rawZv ν ρ T z +
        lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z))) ≤ Cp := by
      have h1 := mul_le_mul_of_nonneg_left hA1 (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_left hrPt hCp
      calc _ ≤ r ^ 2 * (Cp * (y.state t).P ν ^ 2) := h1
        _ = Cp * (r ^ 2 * (y.state t).P ν ^ 2) := by ring
        _ ≤ Cp := by linarith
    have hεr : r ^ 2 * (y.state t).eps ν ρ ≤ 1 := by
      have h1 := mul_le_mul hr21 h't.ε1 h't.ε0 zero_le_one
      linarith
    have hεr0 : 0 ≤ r ^ 2 * (y.state t).eps ν ρ := mul_nonneg (sq_nonneg r) h't.ε0
    have hAr0 := mul_nonneg (sq_nonneg r) hA0
    rw [mul_sub, abs_le]
    constructor <;> linarith

end ThermoBlowup.DynCold
