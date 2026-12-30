/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.ChartSlow
import ThermoBlowup.FinC4a
import ThermoBlowup.HotMaterialStated

/-!
# The exterior fuel barrier along the chart of the physical solution

Lemma `hotfuelv5:material` for the chart: `F̄ = C_*aδ²P^{−J}E₀^{−1}(b_h/x)^{1/2}` (`chartFuelBar`) is differentiable on
`b_h < x < R_e/λ` and satisfies `(∂_s − ν∂_x² + a_eff x∂_x − ε)F̄ ≥ ¼aF̄` there (`hotfuelv5_material_chart`). The general form
(`hotfuelv5_material_stated`) has the slow bounds and the profile bounds as hypotheses.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- **The reference temperature beyond the hot cut**, at one large parameter: for `K_h ≥ 86` and `x ≥ b_h = 1 + (K_h log P − c₀)/P`:
`P²/(50x²) ≤ E ≤ 6P²/x²`, `|w₀ − 2 log P + 2 log x| ≤ log 50`, `|β∂_βw₀| ≤ 450`, `|w₀′| ≤ 3/x`, `|xw₀′ + 2| ≤ 3/a`, `|w₀″| ≤ 3/x²`. -/
theorem hot_point_facts {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Kh : ℝ} (hKh : 86 ≤ Kh) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, (1 ≤ cutPoint Kh (Dyn.refP ν β) ∧ cutPoint Kh (Dyn.refP ν β) ≤ 2) ∧
      ∀ x ≥ cutPoint Kh (Dyn.refP ν β),
        Dyn.refP ν β ^ 2 / (50 * x ^ 2) ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ 6 * Dyn.refP ν β ^ 2 / x ^ 2 ∧
        |profW ν β x - (2 * Real.log (Dyn.refP ν β) - 2 * Real.log x)| ≤ Real.log 50 ∧
        (∃ wd, HasDerivAt (fun β' => profW ν β' x) wd β ∧ |β * wd| ≤ 450) ∧
        HasDerivAt (profW ν β) (Dyn.profW' ν β x) x ∧ |Dyn.profW' ν β x| ≤ 3 / x ∧
        |x * Dyn.profW' ν β x + 2| ≤ 3 / refA ν β ∧
        ∃ w2, HasDerivAt (Dyn.profW' ν β) w2 x ∧ |w2| ≤ 3 / x ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨βprof, hprof⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βcut, -, hcut⟩ := Dyn.Final.C.cutPoint_ge_hotCut (Astar := 1) (Kh := Kh) le_rfl (by linarith)
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βode, -, hode⟩ := Dyn.V.prof_physODE_and_smooth
  refine ⟨max (max βprof βcut) (max βcf βode), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  obtain ⟨hc1, hc2, hc3⟩ := hcut β b2 ν hνI
  have Fc := hcf β b3 ν hνI
  refine ⟨⟨hc1, hc2⟩, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans hc1 hx
  have hx0 : 0 < x := by linarith
  have ha50 : (50000 : ℝ) ≤ refA ν β := Fc.ha
  have ha0 : 0 < refA ν β := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
  have hP00 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  have hpt := (hprof β b1 ν hνI).2.2 x (hc3.trans hx)
  obtain ⟨hE1, hE2, hwlog, ⟨wd, hwd, hwd450⟩, -, -, -, hw'2, -, hxw2, ⟨w'', hw'', hw''3⟩⟩ := hpt
  have hweq : ∀ b, profW ν b x = asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
    show asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x| = _; rw [abs_of_pos hx0]
  have hw'eq : Dyn.profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := ite_eq_left hx0.le
  have hev_w' : Dyn.profW' ν β =ᶠ[𝓝 x] asmW' canonK canonK' β ν (mZero canonK canonK' β ν) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun t ht => ite_eq_left (le_of_lt ht)
  have hEeq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold profEvalE; rw [hweq]
  have hxw_le : |x * Dyn.profW' ν β x + 2| ≤ 3 / refA ν β := by
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have h1 : 2 / (refA ν β * x ^ 2) ≤ 2 / refA ν β := div_le_div_of_nonneg_left (by norm_num) ha0 (by nlinarith)
    have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hPa : refA ν β ≤ Dyn.refP ν β := by
      have hP4 : refA ν β ^ 4 / 384 ≤ Dyn.refP ν β := Pstar_ge_pow4 (by linarith)
      have h4 : refA ν β ^ 4 = refA ν β * refA ν β ^ 3 := by ring
      have ha2 : 50000 ^ 2 ≤ refA ν β ^ 2 := by nlinarith
      have ha3 : 50000 ^ 3 ≤ refA ν β ^ 3 := by nlinarith
      nlinarith
    have hPinv : Dyn.refP ν β ^ (-1 : ℝ) ≤ 1 / refA ν β := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ ha0 hPa
    have h2 : Dyn.refP ν β ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ 1 / refA ν β :=
      (mul_le_of_le_one_right (Real.rpow_nonneg hP00.le _) hx74).trans hPinv
    have hxw' : |x * Dyn.profW' ν β x + 2| ≤
        2 / (refA ν β * x ^ 2) + Dyn.refP ν β ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) := by rw [hw'eq]; exact hxw2
    have h3 : 2 / refA ν β + 1 / refA ν β = 3 / refA ν β := by ring
    linarith
  have hw3 : |Dyn.profW' ν β x| ≤ 3 / x := by
    have h1 : |x * Dyn.profW' ν β x| ≤ 3 := by
      have h2 : 3 / refA ν β ≤ 1 := (div_le_one ha0).mpr (by linarith)
      have h3 := abs_le.mp (hxw_le.trans h2)
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    rw [abs_mul, abs_of_pos hx0] at h1
    rw [le_div_iff₀ hx0]; linarith
  refine ⟨by rw [hEeq]; exact hE1, by rw [hEeq]; exact hE2, by rw [hweq]; exact hwlog,
    ⟨wd, by simpa only [← hweq] using hwd, hwd450⟩, ((hode ν hνI β b4).1 x).2.2.1, hw3, hxw_le,
    ⟨w'', hw''.congr_of_eventuallyEq hev_w', hw''3⟩⟩

/-- **The exterior fuel barrier** `F̄(s, x) = C_*aδ²P^{−J}E₀^{−1}(b_h/x)^{1/2}` along the chart, `(hotfuelv5:barrier)`, with
`δ = N_δ(a)Δ`, `E₀ = Ee^{Q_B(y_h)}`, `b_h = 1 + (K_h log P − c₀)/P`. -/
noncomputable def chartFuelBar (ν : ℝ) (ρ : ℕ) (M₀ Nδ : PosPoly) (Cst J Kh : ℝ) (y : ChartTraj) (t x : ℝ) : ℝ :=
  Cst * (y.state t).a ν * (Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) ^ 2 * (y.state t).P ν ^ (-J) *
    (profEvalE ν (y.β t) x * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x)))⁻¹ *
    √(cutPoint Kh ((y.state t).P ν) / x)

/-- The barrier in the form of the general theorems. -/
lemma chartFuelBar_eq_hotBar {ν : ℝ} {ρ : ℕ} {M₀ Nδ : PosPoly} {Cst J Kh : ℝ} {y : ChartTraj} {t x : ℝ} (hx : 0 < x)
    (hb : 0 < cutPoint Kh ((y.state t).P ν)) :
    chartFuelBar ν ρ M₀ Nδ Cst J Kh y t x = hotBar (ρ : ℝ) (1 / 2)
      (fun t => Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
        Dyn.refP ν (y.β t) ^ (-J)) (fun t => (y.state t).Wh) (fun t => (y.state t).B ρ)
      (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) (fun t x => profW ν (y.β t) x) t x := by
  have hb' : 0 < cutPoint Kh (Dyn.refP ν (y.β t)) := hb
  rw [hotBar_eq (bh := fun t => cutPoint Kh (Dyn.refP ν (y.β t))) hx hb', hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow]
  have hQeq : QBf (ρ : ℝ) ((y.state t).B ρ) (profW ν (y.β t) x - (y.state t).Wh) =
      lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x) := by
    unfold QBf lawQB ChartState.yh; dsimp only [ChartTraj.state]; rw [Real.rpow_natCast]
  rw [hQeq]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Lemma `hotfuelv5:material` for the chart of the physical solution.** Let `1/2 ≤ ν < 1`, `ρ ≥ 2`, `p < ν⁻¹`, `K_h ≥ 86`, `R > 0`,
`J ≥ 0`, `C_* > 0`. For every chart trajectory with large `β(s₀)` which satisfies the gauge `(H1)`, at every `s ∈ (s₀, s₁)` and
`b_h < x < 8R/λ`: `(∂_s − ν∂_x² + a_eff x∂_x − ε)F̄ ≥ ¼aF̄` (`(hotfuelv5:super)`, `c_ρ = 1/4`). The bound does not depend on the
length of the time interval, and no bound of the perturbation `v` is assumed. -/
theorem hotfuelv5_material_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hpL : pExp ρ < ν⁻¹) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng Nδ : PosPoly) {R Kh J Cst : ℝ} (hR : 0 < R)
    (hKh : 86 ≤ Kh) (hJ : 0 ≤ J) (hCst : 0 < Cst) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Ioo s₀ s₁, ∀ x, cutPoint Kh ((y.state s).P ν) < x → x < 8 * (R / (y.state s).lam ρ) →
          DifferentiableAt ℝ (fun σ => chartFuelBar ν ρ M₀ Nδ Cst J Kh y σ x) s ∧
          DifferentiableAt ℝ (chartFuelBar ν ρ M₀ Nδ Cst J Kh y s) x ∧
          DifferentiableAt ℝ (deriv (chartFuelBar ν ρ M₀ Nδ Cst J Kh y s)) x ∧
          1 / 4 * (y.state s).a ν * chartFuelBar ν ρ M₀ Nδ Cst J Kh y s x ≤
            deriv (fun σ => chartFuelBar ν ρ M₀ Nδ Cst J Kh y σ x) s -
              ν * deriv (deriv (chartFuelBar ν ρ M₀ Nδ Cst J Kh y s)) x +
              y.aEff ν s * x * deriv (chartFuelBar ν ρ M₀ Nδ Cst J Kh y s) x -
              (y.state s).eps ν ρ * chartFuelBar ν ρ M₀ Nδ Cst J Kh y s x := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  obtain ⟨Cl, hCl⟩ : ∃ Cl, Cl = 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := ⟨_, rfl⟩
  have hCl0 : 0 < Cl := by rw [hCl]; positivity
  obtain ⟨η, a₀, hη0, ha₀, hmat⟩ := hotfuelv5_material_stated (ρ := (ρ : ℝ)) (ν := ν) (C₁ := 3) (C₂ := 3) hρ2 hν0 hν2.le
    (by norm_num) (by norm_num)
  obtain ⟨βpt, hpt⟩ := hot_point_facts hν1 hν2.le hKh
  obtain ⟨βO, -, hO⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng Nδ one_pos
  obtain ⟨Csc, βsc, hCsc, hsc, -⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (Kminus / 2) Kplus hν1 hν2 hρ hpL (by linarith) (by linarith)
    M₀ Ng R 8 hR (by norm_num)
  -- the smallness of the slow quantities
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = min (1 / 8) (min (η / 20) (min (η / (Cl * (3 + J))) (min (η / (6 * Kh + 8)) (η / 2000)))) :=
    ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁]; positivity
  have e1 : η₁ ≤ 1 / 8 := by rw [hη₁]; exact min_le_left _ _
  have e2 : η₁ ≤ η / 20 := by rw [hη₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η₁ ≤ η / (Cl * (3 + J)) := by
    rw [hη₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η₁ ≤ η / (6 * Kh + 8) := by
    rw [hη₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : η₁ ≤ η / 2000 := by
    rw [hη₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨βstar, hb, h5, hS⟩ := chart_slowAt hν1 hν2 hρ hKm hKmp M₀ Ng hη₁0
    (max (max (max βpt βO) βsc) (max (Real.exp a₀) (Real.exp (20 / η))))
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨bpt, bO⟩, bsc⟩, ba, bη⟩ := hb
  refine ⟨βstar, by linarith, fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs x hx1 hx2 => ?_⟩
  have hS' := hS hβs₀ hctx hH1
  have hsl := hO (bO.trans hβs₀) hctx hH1
  have hsm : ∀ t ∈ Icc s₀ s₁, 1 ≤ cutPoint Kh (Dyn.refP ν (y.β t)) := fun t ht => (hpt (y.β t) (bpt.trans (hS' t ht).1)).1.1
  have hIoc : ∀ t ∈ Ioc s₀ s, t ∈ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩
  -- the derivatives of the slow quantities at interior times
  have hder : ∀ t ∈ Ioo s₀ s₁, ∃ pQ, HasDerivAt (fun t => Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) *
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J)) pQ t ∧
      0 < Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
        Dyn.refP ν (y.β t) ^ (-J) ∧
      |pQ / (Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
        Dyn.refP ν (y.β t) ^ (-J))| ≤ η * refA ν (y.β t) := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨-, h⟩ := hS' t htI
    obtain ⟨pa, hpa, hpab⟩ := hsl.ad t ht
    obtain ⟨pP, hpP, hpPb⟩ := hsl.Pd t ht
    obtain ⟨pd, hpd, hpdb⟩ := hsl.δd t ht
    obtain ⟨ha1, hP1, hδ0, -, he0, he1, -⟩ := hsl.pos t htI
    rw [← hCl] at hpab hpPb hpdb
    obtain ⟨a, hadef⟩ : ∃ a, a = refA ν (y.β t) := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P, P = Dyn.refP ν (y.β t) := ⟨_, rfl⟩
    obtain ⟨δ, hδdef⟩ : ∃ δ, δ = Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [hadef]; linarith
    have hP0 : 0 < P := by rw [hPdef]; linarith
    have hPJ : HasDerivAt (fun t => Dyn.refP ν (y.β t) ^ (-J)) (pP * (-J) * P ^ (-J - 1)) t := by
      rw [hPdef]; exact hpP.rpow_const (Or.inl (by linarith))
    have hd2 : HasDerivAt (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2) (2 * δ * pd) t := by
      rw [hδdef]; exact (hpd.pow 2).congr_deriv (by ring)
    have hPQ : HasDerivAt (fun t => Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
        Dyn.refP ν (y.β t) ^ (-J)) (((Cst * pa) * δ ^ 2 + Cst * a * (2 * δ * pd)) * P ^ (-J) +
          Cst * a * δ ^ 2 * (pP * (-J) * P ^ (-J - 1))) t :=
      (((hpa.const_mul Cst).mul hd2).mul hPJ).congr_deriv (by rw [hadef, hPdef, hδdef]; rfl)
    refine ⟨_, hPQ, ?_, ?_⟩
    · rw [← hδdef, ← hadef, ← hPdef]
      rw [← hδdef] at hδ0
      exact mul_pos (mul_pos (mul_pos hCst ha0) (pow_pos hδ0 2)) (Real.rpow_pos_of_pos hP0 _)
    · rw [← hδdef] at hδ0 hpdb
      rw [← hPdef] at hpPb
      rw [← hadef] at ha1
      rw [← hδdef, ← hadef, ← hPdef]
      have hsplit : (((Cst * pa) * δ ^ 2 + Cst * a * (2 * δ * pd)) * P ^ (-J) + Cst * a * δ ^ 2 * (pP * (-J) * P ^ (-J - 1))) /
          (Cst * a * δ ^ 2 * P ^ (-J)) = pa / a + 2 * (pd / δ) - J * (pP / P) := by
        have hPne : P ^ (-J) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
        rw [Real.rpow_sub_one hP0.ne']
        field_simp
        ring
      rw [hsplit]
      obtain ⟨e, hedef⟩ : ∃ e, e = (y.state t).speedE ν ρ := ⟨_, rfl⟩
      rw [← hedef] at hpab hpPb hpdb he0
      have hee : e ≤ η₁ := by rw [hedef]; exact h.e1
      have t1 : |pa / a| ≤ Cl * e := by
        rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
        exact hpab.trans (le_mul_of_one_le_right (mul_nonneg hCl0.le he0) ha1)
      have t2 : |pd / δ| ≤ Cl * e := by
        rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]; exact hpdb
      have t3 : |J * (pP / P)| ≤ J * (Cl * e) := by
        rw [abs_mul, abs_of_nonneg hJ]; exact mul_le_mul_of_nonneg_left hpPb hJ
      have t4 : |pa / a + 2 * (pd / δ) - J * (pP / P)| ≤ Cl * (3 + J) * e := by
        have q1 := abs_sub (pa / a + 2 * (pd / δ)) (J * (pP / P))
        have q2 := abs_add_le (pa / a) (2 * (pd / δ))
        rw [abs_mul, abs_two] at q2
        linarith
      have t5 : Cl * (3 + J) * e ≤ η := by
        have hpos : 0 < Cl * (3 + J) := mul_pos hCl0 (by linarith)
        have := mul_le_mul_of_nonneg_left (hee.trans e3) hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      exact t4.trans (t5.trans (le_mul_of_one_le_right hη0.le ha1))
  -- the remaining facts at interior times
  have hall : ∀ t ∈ Ioc s₀ s, (HasDerivAt (fun t => (y.state t).Wh) (deriv (fun t => (y.state t).Wh) t) t ∧
        HasDerivAt (fun t => (y.state t).B ρ) (deriv (fun t => (y.state t).B ρ) t) t ∧
        HasDerivAt (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) (deriv (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) t) t ∧
        deriv (fun t => (y.state t).B ρ) t = deriv (fun t => (y.state t).Wh) t + 2 * y.aEff ν t) ∧
      (a₀ ≤ refA ν (y.β t) ∧ 1 ≤ (y.state t).B ρ) ∧
      (|deriv (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) t / cutPoint Kh (Dyn.refP ν (y.β t))| ≤ η * refA ν (y.β t) ∧
        |deriv (fun t => (y.state t).Wh) t| ≤ η * refA ν (y.β t) ∧ |y.aEff ν t - refA ν (y.β t)| ≤ η * refA ν (y.β t) ∧
        (y.state t).eps ν ρ ≤ η * refA ν (y.β t)) ∧
      ∀ x, cutPoint Kh (Dyn.refP ν (y.β t)) < x → x < 8 * R / (y.state t).lam ρ →
        HasDerivAt (fun σ => profW ν (y.β σ) x) (deriv (fun σ => profW ν (y.β σ) x) t) t ∧
        HasDerivAt (profW ν (y.β t)) (Dyn.profW' ν (y.β t) x) x ∧
        HasDerivAt (Dyn.profW' ν (y.β t)) (deriv (Dyn.profW' ν (y.β t)) x) x ∧
        -(y.state t).B ρ ≤ profW ν (y.β t) x - (y.state t).Wh ∧ profW ν (y.β t) x - (y.state t).Wh ≤ (y.state t).B ρ ∧
        |Dyn.profW' ν (y.β t) x| ≤ 3 / x ∧ |deriv (Dyn.profW' ν (y.β t)) x| ≤ 3 / x ^ 2 ∧
        |deriv (fun σ => profW ν (y.β σ) x) t + y.aEff ν t * (x * Dyn.profW' ν (y.β t) x + 2)| ≤ η * refA ν (y.β t) := by
    intro t ht'
    have ht := hIoc t ht'
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨hβt, h⟩ := hS' t htI
    obtain ⟨⟨hb1, hb2⟩, hprof⟩ := hpt (y.β t) (bpt.trans hβt)
    have ha50 := h.a5
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hloga : Real.log (y.β t) ≤ refA ν (y.β t) := h.cold.hloga
    have hηa : η ≤ η * refA ν (y.β t) := le_mul_of_one_le_right hη0.le ha1
    have hη20 : 20 ≤ η * refA ν (y.β t) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (bη.trans hβt)
      rw [Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hloga) hη0.le
      rwa [mul_div_cancel₀ _ hη0.ne'] at h2
    have hdβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hctx.dβ t ht
    obtain ⟨hWd, hBd⟩ := clock_derivs hρ y (by linarith [h.β5]) h.K0 h.BW (hctx.dβ t ht) (hctx.dK t ht) (hctx.dh t ht)
    obtain ⟨P', hP', hP'b⟩ := h.cold.hdP
    have hP'b' : |y.β t * P'| ≤ 3 * Dyn.refP ν (y.β t) := hP'b
    obtain ⟨hbd, hbb⟩ := cut_deriv_bound (Pf := fun b => Dyn.refP ν b) (βf := y.β) (s := t) (Kh := Kh) (by linarith) h.e0
      (le_trans (by norm_num) h.P8) hdβ hP' hP'b'
    have hh' : deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t := by unfold ChartTraj.cVel; ring
    have hB1 : 13 * Real.log (y.β t) ≤ (y.state t).B ρ := by
      have h1 := h.B7
      have h2 : 35 * Real.log (y.β t) ≤ 7 * y.β t * Real.log (y.β t) :=
        mul_le_mul_of_nonneg_right (by linarith [h.β5]) (by linarith [h.logβ])
      show 13 * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t)
      linarith [h.logβ]
    refine ⟨⟨hWd.differentiableAt.hasDerivAt, hBd.differentiableAt.hasDerivAt, hbd.hasDerivAt, ?_⟩, ⟨?_, by linarith [h.logβ]⟩,
      ⟨?_, ?_, ?_, ?_⟩, fun x hx1 hx2 => ?_⟩
    · rw [hWd.deriv, hBd.deriv]; rfl
    · have h1 := Real.log_le_log (Real.exp_pos _) (ba.trans hβt)
      rw [Real.log_exp] at h1
      exact h1.trans hloga
    · refine (hbb.trans ?_).trans hηa
      have h1 := mul_le_mul_of_nonneg_left (h.e1.trans e4) (by linarith : (0 : ℝ) ≤ 6 * Kh + 8)
      rwa [mul_div_cancel₀ _ (by linarith : (6 * Kh + 8 : ℝ) ≠ 0)] at h1
    · rw [hWd.deriv, hh']
      have hc4 : |calWdot (y.β t)| ≤ 4 := by
        unfold calWdot
        have h2 : 0 ≤ 2 / Real.log (y.β t) := div_nonneg (by norm_num) (by linarith [h.logβ])
        have h3 : 2 / Real.log (y.β t) ≤ 2 := by
          rw [div_le_iff₀ (by linarith [h.logβ])]; linarith [h.logβ]
        rw [abs_of_nonneg (by linarith)]; linarith
      have t1 : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 4 * η₁ := by
        rw [abs_mul, abs_of_nonneg h.e0]; exact mul_le_mul hc4 h.e1 h.e0 (by norm_num)
      have t2 : |2 * refA ν (y.β t) * (y.state t).b| ≤ 2 * refA ν (y.β t) * η₁ := by
        rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left h.b1 (by linarith)
      have t3 := h.c1
      have t4 := abs_add_le (calWdot (y.β t) * (y.state t).speedE ν ρ)
        (2 * (2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t))
      have t5 := abs_sub (2 * refA ν (y.β t) * (y.state t).b) (y.cVel ν t)
      rw [abs_mul 2, abs_two] at t4
      have t6 : 20 * (refA ν (y.β t) * η₁) ≤ η * refA ν (y.β t) := by
        have := mul_le_mul_of_nonneg_left e2 ha0.le
        linarith
      have t7 : η₁ ≤ refA ν (y.β t) * η₁ := le_mul_of_one_le_left hη₁0.le ha1
      linarith
    · show |refA ν (y.β t) + y.cVel ν t - refA ν (y.β t)| ≤ _
      rw [add_sub_cancel_left]
      linarith [h.c1]
    · linarith [h.ε1]
    · have hx1' : 1 ≤ x := hb1.trans hx1.le
      have hx0 : 0 < x := by linarith
      obtain ⟨hE1, hE2, hwl, ⟨wd, hwd, hwdb⟩, hw1, hw1b, hw1c, w2, hw2, hw2b⟩ := hprof x hx1.le
      have hwt : HasDerivAt (fun σ => profW ν (y.β σ) x) (wd * (y.β t * (y.state t).speedE ν ρ)) t :=
        HasDerivAt.comp (h₂ := fun b => profW ν b x) t hwd hdβ
      have hx8 : x ≤ 8 * (y.state t).Xi ρ R := by
        show x ≤ 8 * (R / (y.state t).lam ρ)
        rw [← mul_div_assoc]; exact hx2.le
      have hH := hH1 t htI
      have hlo := (hsc (y.state t) (bsc.trans hβt) hH.1 hH.2.1 (le_trans (by
        linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVel ν t)] :
          |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVel ν t|) hH.2.2.2.2)).1 x ⟨hx0.le, hx8⟩
      refine ⟨hwt.differentiableAt.hasDerivAt, hw1, hw2.differentiableAt.hasDerivAt, hlo, ?_, hw1b, by rw [hw2.deriv]; exact hw2b, ?_⟩
      · -- `y_h ≤ B`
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
          have h2 := (abs_le.mp (h.h1.trans e1)).1
          linarith
        have h1 := (abs_le.mp hwl).2
        linarith [h.logβ]
      · rw [hwt.deriv]
        have hwtb : |wd * (y.β t * (y.state t).speedE ν ρ)| ≤ 450 * η₁ := by
          rw [show wd * (y.β t * (y.state t).speedE ν ρ) = y.β t * wd * (y.state t).speedE ν ρ by ring, abs_mul,
            abs_of_nonneg h.e0]
          exact mul_le_mul hwdb h.e1 h.e0 (by norm_num)
        have haeff2 : |y.aEff ν t| ≤ 2 * refA ν (y.β t) := by
          show |refA ν (y.β t) + y.cVel ν t| ≤ _
          have h1 := abs_le.mp (h.c1.trans e1)
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
        have h6 : |y.aEff ν t * (x * Dyn.profW' ν (y.β t) x + 2)| ≤ 6 := by
          rw [abs_mul]
          have h1 := mul_le_mul haeff2 hw1c (abs_nonneg _) (by linarith)
          rwa [show 2 * refA ν (y.β t) * (3 / refA ν (y.β t)) = 6 by field_simp; norm_num] at h1
        have h7 := abs_add_le (wd * (y.β t * (y.state t).speedE ν ρ)) (y.aEff ν t * (x * Dyn.profW' ν (y.β t) x + 2))
        linarith
  have hmain := hmat (s₀ := s₀) (s₁ := s) (Re := 8 * R) (a := fun t => refA ν (y.β t))
    (Pi := fun t => Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
      Dyn.refP ν (y.β t) ^ (-J)) (W := fun t => (y.state t).Wh) (B := fun t => (y.state t).B ρ)
    (bh := fun t => cutPoint Kh (Dyn.refP ν (y.β t))) (lam := fun t => (y.state t).lam ρ) (aeff := y.aEff ν)
    (ε := fun t => (y.state t).eps ν ρ)
    (Pid := deriv fun t => Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 *
      Dyn.refP ν (y.β t) ^ (-J)) (Wd := deriv fun t => (y.state t).Wh) (Bd := deriv fun t => (y.state t).B ρ)
    (bhd := deriv fun t => cutPoint Kh (Dyn.refP ν (y.β t))) (w₀ := fun t x => profW ν (y.β t) x)
    (wt := fun t x => deriv (fun σ => profW ν (y.β σ) x) t) (w1 := fun t x => Dyn.profW' ν (y.β t) x)
    (w2 := fun t x => deriv (Dyn.profW' ν (y.β t)) x)
    (fun t ht => by
      obtain ⟨p, hp, -, -⟩ := hder t (hIoc t ht)
      obtain ⟨⟨k1, k2, k3, k4⟩, -, -, -⟩ := hall t ht
      exact ⟨hp.differentiableAt.hasDerivAt, k1, k2, k3, k4⟩)
    (fun t ht => by
      obtain ⟨p, -, hp, -⟩ := hder t (hIoc t ht)
      obtain ⟨-, ⟨k1, k2⟩, -, -⟩ := hall t ht
      exact ⟨k1, hp, k2, hsm t (Ioo_subset_Icc_self (hIoc t ht))⟩)
    (fun t ht => by
      obtain ⟨p, hp, -, hpb⟩ := hder t (hIoc t ht)
      obtain ⟨-, -, ⟨k1, k2, k3, k4⟩, -⟩ := hall t ht
      exact ⟨by rw [hp.deriv]; exact hpb, k1, k2, k3, k4⟩)
    (fun t ht x h1 h2 => (hall t ht).2.2.2 x h1 h2) s ⟨hs.1, le_rfl⟩ x hx1 (by rw [mul_div_assoc]; exact hx2)
  obtain ⟨d1, d2, d3, d4⟩ := hmain
  have hsI := Ioo_subset_Icc_self hs
  have hx0 : 0 < x := lt_of_lt_of_le (by linarith [hsm s hsI] : (0 : ℝ) < cutPoint Kh (Dyn.refP ν (y.β s))) hx1.le
  -- transfer from the general form of the barrier
  have E1 : (fun σ => chartFuelBar ν ρ M₀ Nδ Cst J Kh y σ x) =ᶠ[𝓝 s] _ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun σ hσ =>
      chartFuelBar_eq_hotBar (M₀ := M₀) (Nδ := Nδ) (Cst := Cst) (J := J) hx0
        (by linarith [hsm σ (Ioo_subset_Icc_self hσ)] : (0 : ℝ) < cutPoint Kh (Dyn.refP ν (y.β σ)))
  have E2 : chartFuelBar ν ρ M₀ Nδ Cst J Kh y s =ᶠ[𝓝 x] _ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun z hz =>
      chartFuelBar_eq_hotBar (M₀ := M₀) (Nδ := Nδ) (Cst := Cst) (J := J) hz
        (by linarith [hsm s hsI] : (0 : ℝ) < cutPoint Kh (Dyn.refP ν (y.β s)))
  have E3 := E2.deriv
  refine ⟨d1.congr_of_eventuallyEq E1, d2.congr_of_eventuallyEq E2, d3.congr_of_eventuallyEq E3, ?_⟩
  rw [E1.deriv_eq, E3.deriv_eq, E2.deriv_eq, E2.eq_of_nhds]
  exact d4

end ThermoBlowup.DynCold
