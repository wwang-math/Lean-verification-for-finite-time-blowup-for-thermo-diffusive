/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.FinC4a
import ThermoBlowup.DynVI_3

/-!
# The exterior fuel comparison for the chart of the physical solution

Theorem `hotfuelv5:theorem` and Corollary `hotfuelv5:reaction` for the chart of the physical solution, with the hypotheses of the
paper: the inner data `(hotfuelv5:innerdata)` and the initial data `(hotfuelv5:initialdata)`, for every order `J ≥ 0`, every outer
radius and every compact range of `K`. The proof is that of `hot_fuel_reaction_chart` (`FinC4a.lean`), which has the special inner
data `𝓕(s, b_h) ≤ P^{−(J+5)}` and the cuts of the main theorem.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn

/-- Self-contained crossing reaction bound in terms of `lawQB`:
if `E * exp(lawQB ρ B y) * F ≤ X` with `E, F ≥ 0`, `1 ≤ B`, `-B ≤ y ≤ B`, `0 ≤ δ ≤ 1`,
`v ≤ 2 δ`, and `0 ≤ 1 + (y + v)/(ρ B)`, then
`E * exp(v + lawQB ρ B (y + v)) * F ≤ exp(2 * 3^(ρ - 1)) * X`. -/
private lemma crossing_reaction_lawQB' {ρ : ℕ} (hρ : 2 ≤ ρ) {B y v δ E F X : ℝ}
    (hB : 1 ≤ B) (hy1 : -B ≤ y) (hy2 : y ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hv : v ≤ 2 * δ) (hphys : 0 ≤ 1 + (y + v) / ((ρ : ℝ) * B))
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hE0F : E * Real.exp (lawQB ρ B y) * F ≤ X) :
    E * Real.exp (v + lawQB ρ B (y + v)) * F ≤ Real.exp (2 * 3 ^ (ρ - 1)) * X := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hB0 : 0 < B := by linarith only [hB]
  have hρB0 : 0 < (ρ : ℝ) * B := by positivity
  set s := 1 + (y + v) / ((ρ : ℝ) * B)
  set t := 1 + (y + 2 * δ) / ((ρ : ℝ) * B)
  set h := 1 + y / ((ρ : ℝ) * B)
  have hH : 0 ≤ h := by
    have : -1 / 2 ≤ y / ((ρ : ℝ) * B) := by rw [div_le_div_iff₀ (by norm_num) hρB0]; nlinarith only [hy1, hρ2, hB]
    linarith only [this]
  have hst : s ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hv]) hρB0.le)
  have hht : h ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hδ0]) hρB0.le)
  have ht3 : t ≤ 3 := by
    have : (y + 2 * δ) / ((ρ : ℝ) * B) ≤ 2 := (div_le_iff₀ hρB0).mpr (by nlinarith only [hy2, hδ1, hρ2, hB])
    linarith only [this]
  have hdiff_id : v + lawQB ρ B (y + v) - lawQB ρ B y = B * (s ^ ρ - h ^ ρ) := by
    unfold lawQB; dsimp only [s, h]; ring
  have hD : v + lawQB ρ B (y + v) - lawQB ρ B y ≤ 2 * 3 ^ (ρ - 1) := by
    rw [hdiff_id]
    have h1 : s ^ ρ ≤ t ^ ρ := pow_le_pow_left₀ hphys hst ρ
    obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 1 := ⟨ρ - 1, by omega⟩
    have hgeom : t ^ (n + 1) - h ^ (n + 1) = (t - h) * ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j) := by
      have h0 := geom_sum₂_mul t h (n + 1)
      simp only [Nat.add_sub_cancel] at h0
      linarith only [h0]
    have hsum : ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j) ≤ ((n + 1 : ℕ) : ℝ) * t ^ n := by
      have ht0 : 0 ≤ t := hH.trans hht
      calc ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j)
          ≤ ∑ j ∈ Finset.range (n + 1), t ^ n := Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_range] at hj
            have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hht (n - j)) (pow_nonneg ht0 j)
            rw [← pow_add, show j + (n - j) = n by omega] at h2; exact h2
        _ = ((n + 1 : ℕ) : ℝ) * t ^ n := by simp [Finset.sum_const, Finset.card_range]
    have htmh : t - h = 2 * δ / (((n + 1 : ℕ) : ℝ) * B) := by dsimp only [t, h]; ring
    have h2 : B * (t ^ (n + 1) - h ^ (n + 1)) ≤ 2 * δ * t ^ n := by
      rw [hgeom]
      have h3 : B * ((t - h) * ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j)) ≤
          B * ((t - h) * (((n + 1 : ℕ) : ℝ) * t ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hht)) hB0.le
      have h4 : B * ((t - h) * (((n + 1 : ℕ) : ℝ) * t ^ n)) = 2 * δ * t ^ n := by
        rw [htmh]; field_simp [hB0.ne', (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      linarith only [h3, h4]
    have h3 : 2 * δ * t ^ n ≤ 2 * 3 ^ n := by
      have htn : t ^ n ≤ 3 ^ n := pow_le_pow_left₀ (hH.trans hht) ht3 n
      have h2δ : 2 * δ ≤ 2 := by linarith only [hδ1]
      exact mul_le_mul h2δ htn (pow_nonneg (hH.trans hht) n) zero_le_two
    have h4 : B * (s ^ (n + 1) - h ^ (n + 1)) ≤ B * (t ^ (n + 1) - h ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hB0.le
    simpa [Nat.add_sub_cancel] using h4.trans (h2.trans h3)
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (mul_nonneg hE (Real.exp_pos _).le) hF) hE0F
  have he : E * Real.exp (v + lawQB ρ B (y + v)) * F =
      (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) := by
    have hexp : Real.exp (lawQB ρ B y) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) =
        Real.exp (v + lawQB ρ B (y + v)) := by rw [← Real.exp_add]; congr 1; ring
    calc E * Real.exp (v + lawQB ρ B (y + v)) * F
        = E * (Real.exp (lawQB ρ B y) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y)) * F := by rw [hexp]
      _ = (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) := by ring
  rw [he]
  calc (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y)
      ≤ X * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) :=
        mul_le_mul_of_nonneg_right hE0F (Real.exp_pos _).le
    _ ≤ X * Real.exp (2 * 3 ^ (ρ - 1)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) hX0
    _ = Real.exp (2 * 3 ^ (ρ - 1)) * X := by ring

set_option maxHeartbeats 3000000 in
/-- **Theorem `hotfuelv5:theorem` and Corollary `hotfuelv5:reaction` for the chart of the physical solution.** Let `1/2 ≤ ν < 1`,
`ρ ≥ 2`, `p < ν⁻¹`, `0 < K₋ ≤ K₊`, a radius `R > 0` (the outer radius is `R_e = 8R`), an order `J ≥ 0`, a hot cut
`K_h ≥ 20(J + 2p + 4) + 7`, and constants `C_*, C > 0`. For every chart trajectory of a classical solution with the fuel cap
`0 ≤ F ≤ C` and large `β(s₀)` which satisfies the gauge `(H1)`: if `𝓕(s, b_h) ≤ F̄(s, b_h)` (`(hotfuelv5:innerdata)`) and
`𝓕(s₀, x) ≤ F̄(s₀, x)` for `b_h ≤ x ≤ X_e` (`(hotfuelv5:initialdata)`), then for `b_h ≤ x ≤ X_e = R_e/λ`:
`0 ≤ 𝓕 ≤ F̄ = C_*aδ²P^{−J}E₀^{−1}(b_h/x)^{1/2}`; `𝓕 ≤ 100C_*aδ²P^{−J−2}x^{3/2}`; and for every `v ≤ 2δ` for which the temperature is
nonnegative, `Ee^{v + Q_B(y_h + v)}𝓕 ≤ C'aδ²P^{−J}(b_h/x)^{1/2}` with `C' = C_*e^{2·3^{ρ−1}}`. No upper bound of the temperature is used
for the fuel. -/
theorem hotfuelv5_reaction_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R Kh J : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R)
    (hJ : 0 ≤ J) (hKh : 20 * (J + 2 * pExp ρ + 4) + 7 ≤ Kh)
    (M₀ Ng Nδ : PosPoly) {Cstar Cbd : ℝ} (hCstar : 0 < Cstar) (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
          ys.fullFuel ν ρ F bh ≤ Cstar * a * δ ^ 2 * P ^ (-J) *
            (profEvalE ν (y.β s) bh * Real.exp (lawQB ρ B (ys.yh ν bh)))⁻¹ * √(bh / bh)) →
        (∀ x ∈ Icc (cutPoint Kh ((y.state s₀).P ν)) (8 * (y.state s₀).Xi ρ R),
          let ys₀ := y.state s₀
          let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
          let δ₀ := Nδ.eval a₀ * deltaScale M₀ ρ a₀ (y.β s₀)
          let bh₀ := cutPoint Kh P₀
          let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
          ys₀.fullFuel ν ρ F x ≤ Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-J) * E0⁻¹ * √(bh₀ / x)) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s)
          let bh := cutPoint Kh P
          ∀ x ∈ Icc bh (8 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) ∧
            E0 * ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * √(bh / x) ∧
            ys.fullFuel ν ρ F x ≤ 100 * Cstar * a * δ ^ 2 * P ^ (-J - 2) * x ^ (3 / 2 : ℝ) ∧
            ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
              profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
                Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by
  have _ := hpL; have _ := hCbd
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hJf0 : 0 ≤ J := hJ
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh_pos : 0 < Kh := by linarith only [hKh, hJ, hp0]
  set CF : ℝ := max (2 * Cbd / Kminus) 1
  have hCF0 : 0 < CF := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cδ : ℝ := Nδ.coeff 0 * M₀.coeff 0
  have hcδ0 : 0 < cδ := mul_pos Nδ.pos_zero M₀.pos_zero
  set CPi : ℝ := J + 2 * pExp ρ + 10
  set Cβ : ℝ := |Real.log CF| + 4
  set Cy : ℝ := 2 * |Real.log (8 * R)| + 20
  obtain ⟨η, a₀_r, KB, hη0, hreact⟩ := hot_fuel_comparison (ρ := (ρ : ℝ)) (ν := ν)
    (C₁ := 3) (C₂ := 3) (Cy := Cy) (CW := 6) (CPi := CPi) (Cβ := Cβ) (Re := 8 * R)
    hρ2 hν0 hν2.le (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by positivity) (by positivity) (by linarith only [hR])
  obtain ⟨βprof, hprof⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := Kh) le_rfl (by linarith only [hKh, hJf0, hp0])
  obtain ⟨βraw, _, hraw⟩ := DynCold.raw_equations_full hρ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βrd, _, hrd⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨_, βsc, _, hsc_main, _⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (Kminus / 2) Kplus
    hν1 hν2 hρ hpL (by linarith only [hKm]) (by linarith only [hKm, hKmp])
    M₀ Ng R 8 hR (by norm_num)
  -- Polynomial / exponential thresholds for all `η`-smallness conditions
  set NδM : PosPoly := Nδ.mul M₀
  set Cder : ℝ := 3 + 2 * (3 * (NδM.deg : ℝ) + pExp ρ) + 3 * J + (6 * Kh + 8) + 20
  obtain ⟨βsm_e, _, hsm_e⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := pExp ρ) (η := min (η / (2 * max Cder 450 + 1)) (1 / 8)) hp0 (by positivity)
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := min (η / 16) (1 / 8)) (by linarith only [hp1]) (by positivity)
  obtain ⟨βsm_δ, _, hsm_δ⟩ := DynCold.posPoly_prod_small Nδ M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 2) (by linarith only [hp1]) (by norm_num)
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((max (max KB Cy) 20 + 2 * |Real.log (8 * R)| + 100) /
      ((1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ)) 1 hp0)
  -- Threshold for `100 * a / (Cstar * cδ^2) ≤ P` (for `P^{-(Jf+5)} ≤ hotBar` at `x = bh`)
  obtain ⟨A_bar, hAbar⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (100 * Real.exp 2 / (Cstar * cδ ^ 2) + 1) (1 / 2) 1 (by norm_num))
  set β_misc : ℝ := max (max (Real.exp (max (max a₀_r A_bar) (max (10 / η) (max (|Real.log (Cstar * cδ ^ 2)| + 20) (4 * |Real.log (8 * R)| + 100)))))
    (max (8 * (ρ : ℝ) * Kplus) (max ((2 : ℝ) ^ ρ * 3600 + 100) (max βrd βode)))) (max (2 * (ρ : ℝ) * Kplus) (Real.exp 25))
  set βstar : ℝ := max (max (max (max βprof βcut) (max βraw βcf)) (max (max βB7 βj) (max βsc β_Bbig)))
    (max (max βsm_e βsm_g) (max βsm_δ β_misc))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ β_misc := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h3 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h3.trans (h1.trans h2)
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hβs₀ hH1 hFcap hinner hinit => ?_⟩
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Common pointwise bounds along `Icc s₀ s₁`
  have hCF_all : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β s) := fun s hs =>
    hcf (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
      (hβge s hs)) ν hνI
  have hmisc_all : ∀ s ∈ Icc s₀ s₁, β_misc ≤ y.β s := fun s hs =>
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge s hs)
  have hlogβ_all : ∀ s ∈ Icc s₀ s₁,
      max (max a₀_r A_bar) (max (10 / η) (max (|Real.log (Cstar * cδ ^ 2)| + 20)
        (4 * |Real.log (8 * R)| + 100))) ≤ Real.log (y.β s) := fun s hs => by
    have h1 := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_all s hs)
    have hl := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at hl
  have hcut_all : ∀ s ∈ Icc s₀ s₁,
      1 ≤ cutPoint Kh ((y.state s).P ν) ∧ cutPoint Kh ((y.state s).P ν) ≤ 2 ∧
      aR (y.β s) (mZero canonK canonK' (y.β s) ν) + 20 * (1 + 3) * Real.log ((y.state s).P ν) / (y.state s).P ν ≤
        cutPoint Kh ((y.state s).P ν) := fun s hs =>
    hcut (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
      (hβge s hs)) ν hνI
  have hprof_all : ∀ s ∈ Icc s₀ s₁, ∀ x ≥ cutPoint Kh ((y.state s).P ν),
      (y.state s).P ν ^ 2 / (50 * x ^ 2) ≤ profEvalE ν (y.β s) x ∧
      profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 / x ^ 2 ∧
      |profW ν (y.β s) x - (2 * Real.log ((y.state s).P ν) - 2 * Real.log x)| ≤ Real.log 50 ∧
      (∃ wd, HasDerivAt (fun β => profW ν β x) wd (y.β s) ∧ |y.β s * wd| ≤ 450) ∧
      |profW' ν (y.β s) x| ≤ 3 / x ∧
      |x * profW' ν (y.β s) x + 2| ≤ 2 / ((y.state s).a ν * x ^ 2) + ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ∧
      ∃ w'', HasDerivAt (profW' ν (y.β s)) w'' x ∧ |w''| ≤ 3 / x ^ 2 := by
    intro s hs x hx
    have hβs := hβge s hs
    have hFc := hCF_all s hs
    have hx1 : 1 ≤ x := (hcut_all s hs).1.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    have hpt := (hprof (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβs)
      ν hνI).2.2 x ((hcut_all s hs).2.2.trans hx)
    obtain ⟨hE1, hE2, hwlog, ⟨wd, hwd, hwd450⟩, _, _, _, hw'2, _, hxw2, ⟨w'', hw'', hw''3⟩⟩ := hpt
    have hweq : ∀ b, profW ν b x = asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
      show asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x| = _; rw [abs_of_pos hx0]
    have hw'eq : profW' ν (y.β s) x = asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x :=
      ite_eq_left hx0.le
    have hev_w' : profW' ν (y.β s) =ᶠ[𝓝 x] asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun t ht => ite_eq_left (le_of_lt ht)
    have hw'_le : |profW' ν (y.β s) x| ≤ 3 / x := by
      rw [hw'eq]
      have h1 : |asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x| ≤
          2 / x + (2 / ((y.state s).a ν * x ^ 3) +
            ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν) := by
        have htri := abs_sub_abs_le_abs_sub (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) (-(2 / x))
        rw [sub_neg_eq_add, abs_neg, abs_div, abs_two, abs_of_pos hx0] at htri
        have hw'2' : |asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x + 2 / x| ≤
            2 / ((y.state s).a ν * x ^ 3) +
              ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν := hw'2
        linarith only [htri, hw'2']
      have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := hFc.ha
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
      have hαq : refMu ν (y.β s) / (y.state s).a ν ≤ 1 / 4 :=
        (hprof (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβs)
          ν hνI).2.1
      have hxpow : x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) ≤ x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hαq])
      rw [Real.rpow_neg_one] at hxpow
      have hPinv : ((y.state s).P ν) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hP8)
      have hterm1 : 2 / ((y.state s).a ν * x ^ 3) ≤ 1 / (2 * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx1]
        have h3 : x ^ 3 = x * x ^ 2 := by ring
        have hax : 4 * x ≤ (y.state s).a ν * x * x ^ 2 := by
          have hax1 : 4 * x ≤ (y.state s).a ν * x := by nlinarith only [ha50, hx0]
          exact hax1.trans (le_mul_of_one_le_right (by positivity) hx2)
        nlinarith only [h3, hax]
      have hterm2 : ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν ≤ 1 / (2 * x) := by
        have hP0 : 0 < ((y.state s).P ν) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hP8) _
        have hmul : ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) ≤ 1 / x := by
          have h := mul_le_mul hPinv hxpow (Real.rpow_nonneg hx0.le _) zero_le_one
          simpa only [one_mul, one_div] using h
        have h2a : 2 * x ≤ x * (y.state s).a ν := by nlinarith only [ha50, hx0]
        exact (div_le_div_of_nonneg_right hmul (by linarith only [ha50])).trans
          (by rw [div_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2a)
      have hsum : 2 / x + (1 / (2 * x) + 1 / (2 * x)) = 3 / x := by ring
      linarith only [h1, hterm1, hterm2, hsum]
    have hEeq : profEvalE ν (y.β s) x = Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) := by
      unfold profEvalE; rw [hweq]
    refine ⟨by rw [hEeq]; exact hE1, by rw [hEeq]; exact hE2, by rw [hweq]; exact hwlog,
      ⟨wd, by simpa only [← hweq] using hwd, hwd450⟩, hw'_le, by rw [hw'eq]; exact hxw2,
      ⟨w'', hw''.congr_of_eventuallyEq hev_w', hw''3⟩⟩
  -- Handle `s₀ = s₁` directly from `hinit` + `crossing_reaction`!
  have hcross_of_Fbar : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ R),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
      0 ≤ ys.fullFuel ν ρ F x →
      ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) →
      ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
        profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
          Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by
    intro s hs x hx ys a P B δ bh E0 hF0 hFbar v hv hphys
    have hFc := hCF_all s hs
    have hβs := hβge s hs
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβstar2.trans hβs)
    have ha50 : (50000 : ℝ) ≤ a := hFc.ha
    have ha1 : 1 ≤ a := by linarith only [ha50]
    have hB1 : 1 ≤ B := by
      have h1 : 2 * (ρ : ℝ) * Kplus ≤ y.β s :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_all s hs)
      have h2 : 2 ≤ y.β s / ((ρ : ℝ) * y.K s) := by
        rw [le_div_iff₀ (mul_pos hρ0 hK0)]
        have := mul_le_mul_of_nonneg_left (hH1 s hs).2.1 hρ0.le; linarith only [h1, this]
      exact le_trans (by norm_num) (h2.trans (Real.self_le_rpow_of_one_le (by linarith only [h2]) hp1.le))
    have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg (by linarith only [ha1]))
      (mul_nonneg (M₀.eval_nonneg (by linarith only [ha1])) (Real.rpow_nonneg hβ0.le _))
    have hδ1 : δ ≤ 1 := by
      have h1 := hsm_δ (y.β s) ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (le_trans (le_max_right _ _) hβs)) a ha1 hFc.halog
      simp only [pow_zero, mul_one] at h1
      have heq : Nδ.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = δ := by
        unfold δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      rw [heq] at h1; linarith only [h1]
    have hsc := hsc_main (y.state s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβs) (hH1 s hs).1 (hH1 s hs).2.1
      (le_trans (by linarith only [abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)] :
        |y.h s| ≤ |(y.state s).b| + |y.h s| + |y.cVelOn ν (Icc s₀ s_ext) s|) (hH1 s hs).2.2.2.2)
    have hy1 : -B ≤ ys.yh ν x := hsc.1 x ⟨(by linarith only [(hcut_all s hs).1, hx.1]), hx.2⟩
    have hy2 : ys.yh ν x ≤ B := by
      have hd0 : 0 ≤ refDepth ν (y.β s) x := hsc.2.1 x (by linarith only [(hcut_all s hs).1, hx.1])
      have hh1 : |y.h s| ≤ 1 / 8 := by
        have h1 := hsm_g (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβs) a ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = Ng.eval a * deltaScale M₀ ρ a (y.β s) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1
        have hH := (hH1 s hs).2.2.2.2.trans (h1.trans (min_le_right _ _))
        linarith only [hH, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
      have hA : |sSup (profW ν (y.β s) '' Ici 0) - ys.Wh| ≤ 16 := by
        have h14 := (hrd ν hνI (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all s hs))).2.2.2.1
        have hsp : sSup (profW ν (y.β s) '' Ici 0) - ys.Wh =
            (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) - 2 * y.h s := by
          unfold ys ChartState.Wh; dsimp only [ChartTraj.state]; ring
        rw [hsp]
        have htri := abs_sub (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) (2 * y.h s)
        rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
      have hyh_eq : ys.yh ν x = (sSup (profW ν (y.β s) '' Ici 0) - ys.Wh) - refDepth ν (y.β s) x := by
        unfold ChartState.yh refDepth; dsimp only [ys, ChartTraj.state]; ring
      have hB16 : 16 ≤ B := by
        have h7 : 7 * y.β s * Real.log (y.β s) ≤ B := hB7 (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβs) (y.K s) hK0 (hH1 s hs).2.1
        have hlog25 : 25 ≤ Real.log (y.β s) := by
          have h1 : Real.exp 25 ≤ y.β s := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all s hs)
          have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
        nlinarith only [h7, hlog25, hβ0, hβstar2, hβs]
      linarith only [hyh_eq, (abs_le.mp hA).2, hd0, hB16]
    have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hE0F : profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x)) * ys.fullFuel ν ρ F x ≤
        Cstar * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by
      have h1 := mul_le_mul_of_nonneg_left hFbar hE0_pos.le
      have heq : E0 * (Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x)) =
          Cstar * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by field_simp [hE0_pos.ne']
      rw [heq] at h1; exact h1
    have hcr := crossing_reaction_lawQB' hρ hB1 hy1 hy2 hδ0 hδ1 hv hphys (Real.exp_pos _).le hF0 hE0F
    exact hcr.trans_eq (by ring)
  -- the second form of the bound
  have hsecond : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ R),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
      ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) →
      E0 * ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * √(bh / x) ∧
      ys.fullFuel ν ρ F x ≤ 100 * Cstar * a * δ ^ 2 * P ^ (-J - 2) * x ^ (3 / 2 : ℝ) := by
    intro s hs x hx ys a P B δ bh E0 hFb
    have hFc := hCF_all s hs
    have hβs := hβge s hs
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβstar2.trans hβs)
    have ha50 : (50000 : ℝ) ≤ a := hFc.ha
    have ha0 : 0 < a := by linarith only [ha50]
    have hP0 : 0 < P := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
    have hB0 : 0 < B := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 hK0)) _
    have hbh1 : 1 ≤ bh := (hcut_all s hs).1
    have hbh2 : bh ≤ 2 := (hcut_all s hs).2.1
    have hx1 : 1 ≤ x := hbh1.trans hx.1
    have hx0 : 0 < x := by linarith only [hx1]
    have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hG0 : 0 ≤ Cstar * a * δ ^ 2 * P ^ (-J) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCstar.le ha0.le) (sq_nonneg _)) (Real.rpow_nonneg hP0.le _)
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hFb hE0_pos.le
      have heq : E0 * (Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x)) = Cstar * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by
        field_simp [hE0_pos.ne']
      rw [heq] at h1; exact h1
    · -- `E₀ ≥ E ≥ P²/(50x²)`
      have hsc := hsc_main (y.state s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβs) (hH1 s hs).1 (hH1 s hs).2.1
        (le_trans (by linarith only [abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)] :
          |y.h s| ≤ |(y.state s).b| + |y.h s| + |y.cVelOn ν (Icc s₀ s_ext) s|) (hH1 s hs).2.2.2.2)
      have hy1 : -B ≤ ys.yh ν x := hsc.1 x ⟨hx0.le, hx.2⟩
      have hQ0 : 0 ≤ lawQB ρ B (ys.yh ν x) :=
        Dyn.VI.lawQB_nonneg_of_ge_neg_rho_mul hρ hB0 (by nlinarith only [hy1, hρ2, hB0])
      have hE1 : P ^ 2 / (50 * x ^ 2) ≤ E0 := by
        have h1 := (hprof_all s hs x hx.1).1
        have h2 : profEvalE ν (y.β s) x ≤ E0 :=
          le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hQ0)
        exact h1.trans h2
      have hinv : E0⁻¹ ≤ 50 * x ^ 2 / P ^ 2 := by
        rw [← inv_div]; exact inv_anti₀ (by positivity) hE1
      have hsq : √(bh / x) ≤ 2 * x ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_div (by linarith only [hbh1]), Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hbh2])
      have hx32 : x ^ (3 / 2 : ℝ) = x ^ 2 * x ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]; norm_num
      have hPJ2 : P ^ (-J - 2) = P ^ (-J) / P ^ 2 := by
        rw [Real.rpow_sub hP0, Real.rpow_two]
      calc ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) := hFb
        _ ≤ Cstar * a * δ ^ 2 * P ^ (-J) * (50 * x ^ 2 / P ^ 2) * (2 * x ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv hG0) hsq (Real.sqrt_nonneg _) (by positivity)
        _ = 100 * Cstar * a * δ ^ 2 * P ^ (-J - 2) * x ^ (3 / 2 : ℝ) := by rw [hx32, hPJ2]; ring
  rcases hs01.eq_or_lt with hs01_eq | hlt
  · intro s hs; dsimp only; intro x hx
    have hs_eq : s = s₀ := le_antisymm (hs.2.trans hs01_eq.ge) hs.1
    rw [hs_eq] at hx ⊢
    have hs0_cc : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
    have hF0 : 0 ≤ (y.state s₀).fullFuel ν ρ F x :=
      mul_nonneg (mul_nonneg (div_pos (lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge s₀ hs0_cc)))
        (hctx.K_pos s₀ (Icc_subset_Icc_right hs1e hs0_cc))).le hν0.le)
        (hFcap _ (hctx.τ_mem s₀ (Icc_subset_Icc_right hs1e hs0_cc)) _).1
    have hFb := hinit x hx
    exact ⟨hF0, hFb, (hsecond s₀ hs0_cc x hx hFb).1, (hsecond s₀ hs0_cc x hx hFb).2, hcross_of_Fbar s₀ hs0_cc x hx hF0 hFb⟩
  -- For `s₀ < s₁`: apply `hotfuelv5_reaction_stated` on `[s₀, s_end]` for every `s_end ∈ Ioo s₀ s₁`
  have hsub_bar : ∀ s_end ∈ Ioo s₀ s₁, ∀ s ∈ Icc s₀ s_end,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      ∀ x ∈ Icc bh (8 * ys.Xi ρ R),
        let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
        ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) := by
    intro s_end hs_end
    have hsub1 : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2.le
    have hsubE : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.le.trans hs1e)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs_end.2⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht => ⟨ht.1, lt_of_lt_of_le (lt_of_le_of_lt ht.2 hs_end.2) hs1e⟩
    have hδ_f : ∀ t, Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) =
        NδM.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ) := fun t => by
      dsimp only [NδM, ChartState.a, ChartTraj.state]; unfold deltaScale; rw [PosPoly.eval_mul]; ring
    -- Define scalar functions on `[s₀, s_end]`
    let af : ℝ → ℝ := fun t => (y.state t).a ν
    let Pf : ℝ → ℝ := fun t => (y.state t).P ν
    let δf : ℝ → ℝ := fun t => Nδ.eval (af t) * deltaScale M₀ ρ (af t) (y.β t)
    let Pif : ℝ → ℝ := fun t => Cstar * af t * δf t ^ 2 * Pf t ^ (-J)
    let Wf : ℝ → ℝ := fun t => (y.state t).Wh
    let Bf : ℝ → ℝ := fun t => (y.state t).B ρ
    let bhf : ℝ → ℝ := fun t => cutPoint Kh (Pf t)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let aeff_f : ℝ → ℝ := fun t => refA ν (y.β t) + y.cVelOn ν (Icc s₀ s_ext) t
    let εf : ℝ → ℝ := fun t => (y.state t).eps ν ρ
    -- Continuity on `Icc s₀ s_end`
    have ha_c : ContinuousOn af (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_all t (hsub1 ht)).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
    have hP_c : ContinuousOn Pf (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_all t (hsub1 ht)).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
    have hβ0_on : ∀ t ∈ Icc s₀ s_end, 0 < y.β t := fun t ht =>
      lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t (hsub1 ht)))
    have hδ_c : ContinuousOn δf (Icc s₀ s_end) := by
      have h1 : ContinuousOn (fun t => NδM.eval (af t) * (y.β t) ^ (1 - pExp ρ)) (Icc s₀ s_end) :=
        ((NδM.continuous_eval.continuousOn).comp ha_c (fun _ _ => mem_univ _)).mul
          ((hctx.cont_β.mono hsubE).rpow_const fun t ht => Or.inl (hβ0_on t ht).ne')
      exact h1.congr fun t _ => hδ_f t
    have hPi_c : ContinuousOn Pif (Icc s₀ s_end) :=
      ((continuousOn_const.mul ha_c).mul (hδ_c.pow 2)).mul
        (hP_c.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')
    have hW_c : ContinuousOn Wf (Icc s₀ s_end) := by
      have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s_end) := by
        unfold calW
        have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_on t ht).ne')
        exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
          (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
      exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
    have hB_c : ContinuousOn Bf (Icc s₀ s_end) := by
      unfold Bf ChartState.B chartB
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hbh_c : ContinuousOn bhf (Icc s₀ s_end) :=
      continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')).sub continuousOn_const).div
        hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')
    have hlam_c : ContinuousOn lamf (Icc s₀ s_end) := by
      have h1 : ∀ t, lamf t = Real.exp ((Wf t - Bf t) / 2) := fun t => by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
          Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
      exact (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => h1 t
    have haeff_c : ContinuousOn aeff_f (Icc s₀ s_end) := by
      have hdh_c : ContinuousOn (derivWithin y.h (Icc s₀ s_ext)) (Icc s₀ s_end) :=
        (hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl).mono hsubE
      have hb_c : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s_end) :=
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hctx.cont_h.mono hsubE))).sub continuousOn_const).div_const 2
      have hc_c : ContinuousOn (y.cVelOn ν (Icc s₀ s_ext)) (Icc s₀ s_end) :=
        ((continuousOn_const.mul ha_c).mul hb_c).sub hdh_c
      exact ha_c.add hc_c
    have haeff_eq : ∀ t ∈ Ioc s₀ s_end, aeff_f t = y.aEff ν t := fun t ht => by
      dsimp only [aeff_f, ChartTraj.aEff]
      rw [(chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t (hIoc_sub ht)]
    -- Helper bounds on `Icc s₀ s_end`
    have hsmall_on : ∀ t ∈ Icc s₀ s_end,
        (y.state t).speedE ν ρ ≤ min (η / (2 * max Cder 450 + 1)) (1 / 8) ∧
        |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ min (η / 16) (1 / 8) ∧
        δf t ≤ 1 / 2 ∧ 0 < δf t ∧ a₀_r ≤ af t ∧ 10 / η ≤ af t ∧ 1 ≤ Bf t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * Bf t ∧
        εf t ≤ 1 := by
      intro t ht
      have ht1 := hsub1 ht
      have hFc := hCF_all t ht1
      have hβt := hβge t ht1
      have hH := hH1 t ht1
      have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
      have ha1 : 1 ≤ af t := by linarith only [ha50]
      have ha_log : Real.log (y.β t) ≤ af t := hFc.hloga
      have hlog := hlogβ_all t ht1
      have he_bd : (y.state t).speedE ν ρ ≤ min (η / (2 * max Cder 450 + 1)) (1 / 8) := by
        have h1 := hsm_e (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        exact hH.2.2.2.1.trans h1
      have hbg_bd : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ min (η / 16) (1 / 8) := by
        have h1 := hsm_g (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval (af t) * M₀.eval (af t) * (y.β t) ^ (-(pExp ρ - 1)) =
            Ng.eval (af t) * deltaScale M₀ ρ (af t) (y.β t) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact hH.2.2.2.2.trans h1
      have hδ_le : δf t ≤ 1 / 2 := by
        have h1 := hsm_δ (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Nδ.eval (af t) * M₀.eval (af t) * (y.β t) ^ (-(pExp ρ - 1)) = δf t := by
          unfold δf deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact h1
      have hδ_pos : 0 < δf t := mul_pos (Nδ.eval_pos (by linarith only [ha1]))
        (mul_pos (M₀.eval_pos (by linarith only [ha1])) (Real.rpow_pos_of_pos (hβ0_on t ht) _))
      have hK0 := hctx.K_pos t (hsubE ht)
      have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β t :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hmisc_all t ht1)
      have he1 : Real.exp 1 ≤ y.β t :=
        (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 25)).trans
          ((le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1))
      have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * Bf t := DynCold.two_calWdot_le hρ he1 hK0 hH.2.1 h8
      have hB1 : 1 ≤ Bf t := by
        have h2 : 8 ≤ y.β t / ((ρ : ℝ) * y.K t) := by
          rw [le_div_iff₀ (mul_pos hρ0 hK0)]
          have := mul_le_mul_of_nonneg_left hH.2.1 hρ0.le; linarith only [h8, this]
        exact (by norm_num : (1 : ℝ) ≤ 8).trans (h2.trans (Real.self_le_rpow_of_one_le (by linarith only [h2]) hp1.le))
      have hmu_pos : 0 < refMu ν (y.β t) := hFc.hmu
      have hμ_le : refMu ν (y.β t) ≤ 1 / 4 := by
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hbr : (y.β t) ^ (1 - 1 / ν) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hFc.hβ])
            (by have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le; linarith only [this])
        have h1 : refMu ν (y.β t) * Pf t ≤ 16 * Real.exp 7 * (af t) ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
        have h2 : refMu ν (y.β t) * Pf t ≤ 16 * Real.exp 7 * (af t) ^ 3 :=
          h1.trans (mul_le_of_le_one_right (by positivity) hbr)
        have hexpP : Real.exp (af t / 2) ≤ Pf t := hFc.hexpP
        have hP5 : (af t / 2) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (af t / 2) :=
          Real.pow_div_factorial_le_exp _ (by linarith only [ha1]) 5
        norm_num [Nat.factorial] at hP5
        have he7 : Real.exp 7 < 3 ^ 7 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        have ha3nn : 0 ≤ (af t) ^ 3 := pow_nonneg (by linarith only [ha1]) 3
        have hpow5 : (af t / 2) ^ 5 = (af t) ^ 2 / 32 * (af t) ^ 3 := by ring
        have ha2ge : (50000 : ℝ) ^ 2 ≤ (af t) ^ 2 := by nlinarith only [ha50]
        nlinarith only [h2, ha2ge, hexpP, hP5, he7, hP0, ha3nn, hpow5]
      have hε1 : εf t ≤ 1 := by
        have hh1 : |y.h t| ≤ 1 / 8 :=
          (by linarith only [hbg_bd, min_le_right (η / 16) (1 / 8), abs_nonneg (y.state t).b,
            abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)])
        have hexp2 : Real.exp (2 * y.h t) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh1).2] : 2 * y.h t ≤ 1 / 2)).trans exp_half_lt_two.le
        have he_18 : (y.state t).speedE ν ρ ≤ 1 / 8 := he_bd.trans (min_le_right _ _)
        show (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 1
        nlinarith only [he_18, hexp2, hμ_le, hmu_pos]
      exact ⟨he_bd, hbg_bd, hδ_le, hδ_pos,
        (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hlog.trans ha_log),
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hlog.trans ha_log),
        hB1, hBW, hε1⟩
    -- Derivatives on `Ioc s₀ s_end`
    have hder_on : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt Pif (deriv Pif t) t ∧ HasDerivAt Wf (deriv Wf t) t ∧
        HasDerivAt Bf (deriv Bf t) t ∧ HasDerivAt bhf (deriv bhf t) t ∧
        deriv Bf t = deriv Wf t + 2 * aeff_f t ∧
        |deriv Pif t / Pif t| ≤ η * af t ∧ |deriv bhf t / bhf t| ≤ η * af t ∧
        |deriv Wf t| ≤ η * af t ∧ |aeff_f t - af t| ≤ η * af t ∧ εf t ≤ η * af t := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have ht1 := hsub1 htI
      have hte := hIoc_ext ht
      have hFc := hCF_all t ht1
      have hsm := hsmall_on t htI
      have hH := hH1 t ht1
      have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
      have ha1 : 1 ≤ af t := by linarith only [ha50]
      have ha0 : 0 < af t := by linarith only [ha1]
      have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have hP2 : 2 ≤ Pf t := le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 8) hFc.hPb
      have he0 : 0 ≤ (y.state t).speedE ν ρ := hH.2.2.1
      have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
        (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdβ' : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hdβ
      have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
        (hctx.deriv_K t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdh : DifferentiableAt ℝ y.h t :=
        (hctx.contDiff_h.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hte)).differentiableAt
          (Icc_mem_nhds hte.1 hte.2)
      obtain ⟨hWh_d, hB_d⟩ := DynCold.clock_derivs hρ y (hctx.β_gt_one t (Ioo_subset_Icc_self hte))
        (hctx.K_pos t (Ioo_subset_Icc_self hte)) hsm.2.2.2.2.2.2.2.1 hdβ hdK hdh
      obtain ⟨a', ha', ha'1, ha'2⟩ := hFc.hda
      obtain ⟨P', hP', hP'b⟩ := hFc.hdP
      have ha_d : HasDerivAt af (a' * (y.β t * (y.state t).speedE ν ρ)) t :=
        HasDerivAt.comp (h₂ := fun b => refA ν b) t ha' hdβ'
      have hP_d : HasDerivAt Pf (P' * (y.β t * (y.state t).speedE ν ρ)) t :=
        HasDerivAt.comp (h₂ := fun b => refP ν b) t hP' hdβ'
      obtain ⟨hδ_diff, hδ_b⟩ := DynCold.delta_deriv_bound NδM (af := fun b => refA ν b) (βf := y.β)
        hp1 (hβ0_on t htI) ha1 he0 hdβ' ha' (by linarith only [ha'1]) (by linarith only [ha'2])
      have hδ_eq : δf = fun σ => NδM.eval (refA ν (y.β σ)) * (y.β σ) ^ (1 - pExp ρ) := funext hδ_f
      have hδ_d : HasDerivAt δf (deriv δf t) t := by rw [hδ_eq]; exact hδ_diff.hasDerivAt
      have hδ_b' : |deriv δf t| ≤ (3 * (NδM.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ * δf t := by
        rw [hδ_eq]; exact hδ_b
      have hPpow_d : HasDerivAt (fun σ => Pf σ ^ (-J))
          (P' * (y.β t * (y.state t).speedE ν ρ) * (-J) * Pf t ^ (-J - 1)) t :=
        hP_d.rpow_const (Or.inl hP0.ne')
      have hPi_d : HasDerivAt Pif
          (((Cstar * (a' * (y.β t * (y.state t).speedE ν ρ))) * δf t ^ 2 +
            Cstar * af t * (2 * δf t * deriv δf t)) * Pf t ^ (-J) +
            Cstar * af t * δf t ^ 2 * (P' * (y.β t * (y.state t).speedE ν ρ) * (-J) * Pf t ^ (-J - 1))) t := by
        have hδ2 : HasDerivAt (fun σ => δf σ ^ 2) (2 * δf t * deriv δf t) t := by
          have := hδ_d.pow 2
          exact this.congr_deriv (by ring)
        exact ((ha_d.const_mul Cstar).mul hδ2).mul hPpow_d
      obtain ⟨hbh_diff, hbh_b⟩ := DynCold.cut_deriv_bound (Pf := fun b => refP ν b) (βf := y.β)
        hKh_pos he0 hP2 hdβ' hP' hP'b
      have hPi0 : 0 < Pif t := mul_pos (mul_pos (mul_pos hCstar ha0) (pow_pos hsm.2.2.2.1 2))
        (Real.rpow_pos_of_pos hP0 _)
      have hPi_ratio : |deriv Pif t / Pif t| ≤ Cder * (y.state t).speedE ν ρ := by
        rw [hPi_d.deriv]
        have hPpow_ne : Pf t ^ (-J) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
        have hPsplit : Pf t ^ (-J - 1) = Pf t ^ (-J) / Pf t := Real.rpow_sub_one hP0.ne' (-J)
        have hsplit : (((Cstar * (a' * (y.β t * (y.state t).speedE ν ρ))) * δf t ^ 2 +
            Cstar * af t * (2 * δf t * deriv δf t)) * Pf t ^ (-J) +
            Cstar * af t * δf t ^ 2 * (P' * (y.β t * (y.state t).speedE ν ρ) * (-J) * Pf t ^ (-J - 1))) /
            Pif t =
            (a' * y.β t / af t) * (y.state t).speedE ν ρ + 2 * (deriv δf t / δf t) -
              J * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ := by
          dsimp only [Pif]; rw [hPsplit]
          have hδne : δf t ≠ 0 := hsm.2.2.2.1.ne'
          field_simp [hCstar.ne', ha0.ne', hδne, hP0.ne', hPpow_ne]; ring
        rw [hsplit]
        have t1 : |(a' * y.β t / af t) * (y.state t).speedE ν ρ| ≤ 3 * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_of_nonneg he0, abs_div, abs_of_pos ha0]
          have h1 : |a' * y.β t| ≤ 3 := abs_le.mpr ⟨by linarith only [ha'1], by linarith only [ha'2]⟩
          exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) ha1).trans h1) he0
        have t2 : |2 * (deriv δf t / δf t)| ≤ 2 * (3 * (NδM.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_two, abs_div, abs_of_pos hsm.2.2.2.1, mul_div_assoc', div_le_iff₀ hsm.2.2.2.1]
          nlinarith only [hδ_b']
        have t3 : |J * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ| ≤ 3 * J * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hJf0, abs_of_nonneg he0, abs_div, abs_of_pos hP0]
          have hP'b' : |y.β t * P'| ≤ 3 * Pf t := hP'b
          have h1 : |y.β t * P'| / Pf t ≤ 3 := (div_le_iff₀ hP0).mpr hP'b'
          have h2 := mul_le_mul_of_nonneg_left h1 hJf0
          have h3 := mul_le_mul_of_nonneg_right h2 he0
          linarith only [h3]
        have htri := abs_sub ((a' * y.β t / af t) * (y.state t).speedE ν ρ + 2 * (deriv δf t / δf t))
          (J * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ)
        have htri2 := abs_add_le ((a' * y.β t / af t) * (y.state t).speedE ν ρ) (2 * (deriv δf t / δf t))
        have hCder : 3 + 2 * (3 * (NδM.deg : ℝ) + pExp ρ) + 3 * J ≤ Cder := by
          dsimp only [Cder]; linarith only [hKh_pos]
        nlinarith only [htri, htri2, t1, t2, t3, hCder, he0]
      have hCder_e : Cder * (y.state t).speedE ν ρ ≤ η / 2 := by
        have h1 : (y.state t).speedE ν ρ ≤ η / (2 * max Cder 450 + 1) := hsm.1.trans (min_le_left _ _)
        have hCder_pos : 0 < Cder := by dsimp only [Cder]; positivity
        have hden : 0 < 2 * max Cder 450 + 1 := by positivity
        have h2 := mul_le_mul_of_nonneg_left h1 hCder_pos.le
        have h3 : Cder * (η / (2 * max Cder 450 + 1)) ≤ η / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden two_pos]
          nlinarith only [hη0, le_max_left Cder 450, hCder_pos]
        exact h2.trans h3
      have hη_le_ηa : η / 2 ≤ η * af t := by nlinarith only [hη0, ha1]
      have hWd_bd : |deriv Wf t| ≤ η * af t := by
        rw [hWh_d.deriv]
        have hcalW4 : |calWdot (y.β t)| ≤ 4 := by
          have hlog1 : 1 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rw [Real.log_exp] at hl; linarith only [hl]
          unfold calWdot
          have h2 : 0 ≤ 2 / Real.log (y.β t) := by positivity
          have h3 : 2 / Real.log (y.β t) ≤ 2 := by rw [div_le_iff₀ (by linarith only [hlog1])]; linarith only [hlog1]
          rw [abs_of_nonneg (by linarith only [h2])]; linarith only [h3]
        have hdh_eq : deriv y.h t = 2 * af t * (y.state t).b - y.cVel ν t := by
          show deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b - (2 * refA ν (y.β t) * (y.state t).b - deriv y.h t); ring
        rw [hdh_eq]
        have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t (hIoc_sub ht)
        have hbg := hsm.2.1.trans (min_le_left _ _)
        have hb_le : |(y.state t).b| ≤ η / 16 := by
          linarith only [hbg, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
        have hc_le : |y.cVel ν t| ≤ η / 16 := by
          rw [← hc_eq]; linarith only [hbg, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        have t1 : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 4 * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_of_nonneg he0]; exact mul_le_mul_of_nonneg_right hcalW4 he0
        have t2 : |2 * (2 * af t * (y.state t).b - y.cVel ν t)| ≤ 4 * af t * (η / 16) + 2 * (η / 16) := by
          rw [abs_mul, abs_two]
          have htri := abs_sub (2 * af t * (y.state t).b) (y.cVel ν t)
          have hmul : |2 * af t * (y.state t).b| = 2 * af t * |(y.state t).b| := by
            rw [abs_mul, abs_of_pos (by positivity)]
          nlinarith only [htri, hmul, hb_le, hc_le, ha0]
        have h4e : 4 * (y.state t).speedE ν ρ ≤ Cder * (y.state t).speedE ν ρ := by
          have : 4 ≤ Cder := by dsimp only [Cder]; linarith only [hKh_pos, hJf0, hp0]
          exact mul_le_mul_of_nonneg_right this he0
        have htri := abs_add_le (calWdot (y.β t) * (y.state t).speedE ν ρ) (2 * (2 * af t * (y.state t).b - y.cVel ν t))
        nlinarith only [htri, t1, t2, h4e, hCder_e, ha1, hη0]
      have hbh_bd : |deriv bhf t / bhf t| ≤ η * af t := by
        have h1 : (6 * Kh + 8) * (y.state t).speedE ν ρ ≤ Cder * (y.state t).speedE ν ρ := by
          have : 6 * Kh + 8 ≤ Cder := by dsimp only [Cder]; linarith only [hJf0, hp0]
          exact mul_le_mul_of_nonneg_right this he0
        exact hbh_b.trans (h1.trans (hCder_e.trans hη_le_ηa))
      have haeff_bd : |aeff_f t - af t| ≤ η * af t := by
        rw [show aeff_f t - af t = y.cVelOn ν (Icc s₀ s_ext) t by dsimp only [aeff_f, af, ChartState.a, ChartTraj.state]; ring]
        have hbg := hsm.2.1.trans (min_le_left _ _)
        have hc : |y.cVelOn ν (Icc s₀ s_ext) t| ≤ η / 16 := by
          linarith only [hbg, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        nlinarith only [hc, ha1, hη0]
      have hε_bd : εf t ≤ η * af t := by
        have h10 : 10 ≤ η * af t := by
          have := mul_le_mul_of_nonneg_left hsm.2.2.2.2.2.1 hη0.le
          rwa [mul_div_cancel₀ _ hη0.ne'] at this
        linarith only [hsm.2.2.2.2.2.2.2.2, h10]
      refine ⟨hPi_d.differentiableAt.hasDerivAt, hWh_d.differentiableAt.hasDerivAt,
        hB_d.differentiableAt.hasDerivAt, hbh_diff.hasDerivAt, ?_,
        hPi_ratio.trans (hCder_e.trans hη_le_ηa), hbh_bd, hWd_bd, haeff_bd, hε_bd⟩
      rw [hB_d.deriv, hWh_d.deriv, haeff_eq t ht]; rfl
    -- Continuity of `w₀` and `F` on the moving region
    set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ bhf p.1 ≤ p.2 ∧ p.2 ≤ 8 * R / lamf p.1}
    have hw₀_c : ContinuousOn (Function.uncurry fun t x => profW ν (y.β t) x) D := by
      have hU_c : ContinuousOn (fun t => 8 * R / lamf t) (Icc s₀ s_end) :=
        continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
      set Xmax := max M 0
      have hWc := (hjoint ν hνI Xmax (le_max_right _ _)).2.2.1
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) D :=
        ((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd
      have hcomp := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2) (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
        hWc hmap fun p hp => ⟨
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans
            (hβge p.1 (hsub1 hp.1)),
          ⟨by linarith only [(hcut_all p.1 (hsub1 hp.1)).1, hp.2.1],
           hp.2.2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM p.1 hp.1)).trans (le_max_left _ _))⟩⟩
      exact hcomp
    have hF_c : ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x) D := by
      have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s_end) :=
        ((hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE)
          (fun t ht => (hctx.K_pos t (hsubE ht)).ne')).mul continuousOn_const
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, lamf p.1 * p.2)) D :=
        ((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd)
      have hcomp : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).fullFuel ν ρ F p.2) D :=
        (hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
          (hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩)
      exact hcomp
    -- Apply `HotBarrier.hot_fuel_comparison` directly!
    have hmain := hreact (s₀ := s₀) (s₁ := s_end)
      (a := af) (Pi := Pif) (W := Wf) (B := Bf) (bh := bhf) (lam := lamf)
      (aeff := aeff_f) (ε := εf) (CFβ := fun t => CF * y.β t)
      (Pid := deriv Pif) (Wd := deriv Wf) (Bd := deriv Bf) (bhd := deriv bhf)
      (w₀ := fun t x => profW ν (y.β t) x)
      (wt := fun t x => (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
      (w1 := fun t x => profW' ν (y.β t) x)
      (w2 := fun t x => deriv (profW' ν (y.β t)) x)
      (F := fun t x => (y.state t).fullFuel ν ρ F x)
      (Ab := fun t x => profEvalE ν (y.β t) x * rawExp ρ (Bf t) ((y.state t).yh ν x) ((y.state t).rawZv ν ρ T x))
      hPi_c hW_c hB_c hbh_c hlam_c haeff_c
      (fun t ht => let d := hder_on t ht; ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1⟩)
      (fun t ht => by
        have hsm := hsmall_on t ht
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb
        have ha50 : (50000 : ℝ) ≤ af t := (hCF_all t (hsub1 ht)).ha
        have ha0 : 0 < af t := by linarith only [ha50]
        have hPi0 : 0 < Pif t := mul_pos (mul_pos (mul_pos hCstar ha0) (pow_pos hsm.2.2.2.1 2))
          (Real.rpow_pos_of_pos hP0 _)
        have hlam_sq : lamf t ^ 2 = Real.exp (Wf t - Bf t) := by
          show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) ^ 2 =
            Real.exp (calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t))
          rw [sq, ← Real.exp_add]; congr 1; ring
        exact ⟨hsm.2.2.2.2.1, hPi0, hsm.2.2.2.2.2.2.1, (hcut_all t (hsub1 ht)).1, Real.exp_pos _,
          hlam_sq, hsm.2.2.2.2.2.2.2.2⟩)
      (fun t ht => let d := hder_on t ht; ⟨d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2⟩)
      hw₀_c
      -- Profile estimates on `bhf t < x < 8 * R / lamf t`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have ht1 := hsub1 htI
        have hte := hIoc_ext ht
        have hsm := hsmall_on t htI
        have hFc := hCF_all t ht1
        have hpt := hprof_all t ht1 x hx1.le
        obtain ⟨_, _, _, ⟨wd, hwd, hwd450⟩, hw'3, hxw, ⟨w'', hw'', hw''3⟩⟩ := hpt
        have hx_pos : 0 < x := lt_of_lt_of_le (by linarith only [(hcut_all t ht1).1]) hx1.le
        have hx_ge1 : 1 ≤ x := (hcut_all t ht1).1.trans hx1.le
        have hdβ : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := by
          have h := (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
          rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
        have hwt_d : HasDerivAt (fun σ => profW ν (y.β σ) x) ((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) t := by
          have h1 := hwd.comp t hdβ
          have hsd : refSdotV ν (y.β t) x = y.β t * wd := by unfold refSdotV refDot; rw [hwd.deriv]
          rw [hsd]; exact h1.congr_deriv (by ring)
        have hw1_d : HasDerivAt (profW ν (y.β t)) (profW' ν (y.β t) x) x := by
          have hβode : βode ≤ y.β t :=
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1)
          exact ((hode_all ν hνI (y.β t) hβode).1 x).2.2.1
        have hw2_d : HasDerivAt (profW' ν (y.β t)) (deriv (profW' ν (y.β t)) x) x := by
          rw [hw''.deriv]; exact hw''
        have hsc := hsc_main (y.state t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge t ht1))
          (hH1 t ht1).1 (hH1 t ht1).2.1
          (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
            |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) (hH1 t ht1).2.2.2.2)
        have hy_lo : -Bf t ≤ profW ν (y.β t) x - Wf t := hsc.1 x ⟨hx_pos.le, by
          show x ≤ 8 * (R / lamf t); linarith only [hx2, show 8 * (R / lamf t) = 8 * R / lamf t by ring]⟩
        have hy_hi : profW ν (y.β t) x - Wf t ≤ Bf t := by
          have hd0 : 0 ≤ refDepth ν (y.β t) x := hsc.2.1 x hx_pos.le
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have := hsm.2.1.trans (min_le_right _ _)
            linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hA : |sSup (profW ν (y.β t) '' Ici 0) - Wf t| ≤ 16 := by
            have h14 := (hrd ν hνI (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1))).2.2.2.1
            have hsp : sSup (profW ν (y.β t) '' Ici 0) - Wf t =
                (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) - 2 * y.h t := by
              unfold Wf ChartState.Wh; dsimp only [ChartTraj.state]; ring
            rw [hsp]
            have htri := abs_sub (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) (2 * y.h t)
            rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
          have hB16 : 16 ≤ Bf t := by
            have h7 : 7 * y.β t * Real.log (y.β t) ≤ Bf t := hB7 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge t ht1))
              (y.K t) (hctx.K_pos t (Ioo_subset_Icc_self hte)) (hH1 t ht1).2.1
            have hlog25 : 25 ≤ Real.log (y.β t) := by
              have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
              have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
            nlinarith only [h7, hlog25, hβ0_on t htI, hβstar2, hβge t ht1]
          have hyh_eq : profW ν (y.β t) x - Wf t = (sSup (profW ν (y.β t) '' Ici 0) - Wf t) - refDepth ν (y.β t) x := by
            unfold refDepth; ring
          linarith only [hyh_eq, (abs_le.mp hA).2, hd0, hB16]
        have hrem_bd : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x + aeff_f t * (x * profW' ν (y.β t) x + 2)| ≤
            η * af t := by
          have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
          have ha1 : 1 ≤ af t := by linarith only [ha50]
          have ha0 : 0 < af t := by linarith only [ha1]
          have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht1).2.2.1
          have hwt_le : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ η * af t / 4 := by
            have hsd : |refSdotV ν (y.β t) x| ≤ 450 := by unfold refSdotV refDot; rw [hwd.deriv]; exact hwd450
            have he1 : (y.state t).speedE ν ρ ≤ η / (2 * max Cder 450 + 1) := hsm.1.trans (min_le_left _ _)
            rw [abs_mul, abs_of_nonneg he0]
            have h1 : (y.state t).speedE ν ρ * |refSdotV ν (y.β t) x| ≤ η / (2 * max Cder 450 + 1) * 450 :=
              mul_le_mul he1 hsd (abs_nonneg _) (by positivity)
            have h2 : η / (2 * max Cder 450 + 1) * 450 ≤ η / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
              nlinarith only [hη0, le_max_right Cder 450]
            have h3 : η / 2 ≤ η * af t / 4 := by nlinarith only [hη0, ha50]
            exact h1.trans (h2.trans h3)
          have haeff_le : |aeff_f t| ≤ 2 * af t := by
            have h1 := (hder_on t ht).2.2.2.2.2.2.2.2.1
            have hc : |y.cVelOn ν (Icc s₀ s_ext) t| ≤ 1 / 8 := by
              have := hsm.2.1.trans (min_le_right _ _)
              linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
            have htri := abs_add_le (af t) (y.cVelOn ν (Icc s₀ s_ext) t)
            rw [abs_of_pos ha0] at htri; dsimp only [aeff_f, af, ChartState.a, ChartTraj.state] at htri ha1 ⊢
            linarith only [htri, hc, ha1]
          have hxw_le : |x * profW' ν (y.β t) x + 2| ≤ 3 / af t := by
            have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx_ge1]
            have h1 : 2 / (af t * x ^ 2) ≤ 2 / af t := div_le_div_of_nonneg_left (by norm_num) ha0 (by nlinarith only [ha0, hx2])
            have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by norm_num)
            have hPa : af t ≤ Pf t := by
              have hP4 : af t ^ 4 / 384 ≤ Pf t := Pstar_ge_pow4 ha1
              have h4 : af t ^ 4 = af t * af t ^ 3 := by ring
              have ha2 : 50000 ^ 2 ≤ af t ^ 2 := by nlinarith only [ha50]
              have ha3 : 50000 ^ 3 ≤ af t ^ 3 := by nlinarith only [ha50, ha2]
              nlinarith only [hP4, h4, ha3, ha50]
            have hPinv : Pf t ^ (-1 : ℝ) ≤ 1 / af t := by
              rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ ha0 hPa
            have h2 : Pf t ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ 1 / af t :=
              (mul_le_of_le_one_right (Real.rpow_nonneg (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb).le _) hx74).trans hPinv
            have hxw' : |x * profW' ν (y.β t) x + 2| ≤ 2 / (af t * x ^ 2) + Pf t ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) := hxw
            have h3 : 2 / af t + 1 / af t = 3 / af t := by ring
            linarith only [hxw', h1, h2, h3]
          have hterm2 : |aeff_f t * (x * profW' ν (y.β t) x + 2)| ≤ 6 := by
            rw [abs_mul]
            have h1 := mul_le_mul haeff_le hxw_le (abs_nonneg _) (by positivity)
            have heq : 2 * af t * (3 / af t) = 6 := by field_simp [ha0.ne']; ring
            linarith only [h1, heq]
          have h6_le : (6 : ℝ) ≤ 3 * η * af t / 4 := by
            have h10 : 10 ≤ η * af t := by
              have := mul_le_mul_of_nonneg_left hsm.2.2.2.2.2.1 hη0.le
              rwa [mul_div_cancel₀ _ hη0.ne'] at this
            linarith only [h10]
          exact (abs_add_le _ _).trans (by linarith only [hwt_le, hterm2, h6_le])
        exact ⟨hwt_d, hw1_d, hw2_d, hy_lo, hy_hi, hw'3, by rw [hw''.deriv]; exact hw''3, hrem_bd⟩)
      -- Asymptotic / scalar bounds `hasym` on `Icc s₀ s_end`
      (fun t ht => by
        have ht1 := hsub1 ht
        have hFc := hCF_all t ht1
        have hβt := hβge t ht1
        have hsm := hsmall_on t ht
        have hH := hH1 t ht1
        have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
        have ha1 : 1 ≤ af t := by linarith only [ha50]
        have ha0 : 0 < af t := by linarith only [ha1]
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hK0 := hctx.K_pos t (hsubE ht)
        have hc₁0 : 0 < (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
        have hBlow : (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ * (y.β t) ^ pExp ρ ≤ Bf t := by
          unfold Bf ChartState.B chartB
          rw [← Real.mul_rpow (by positivity) (hβ0_on t ht).le]
          apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_on t ht).le) _ hp0.le
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (hβ0_on t ht).le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hH.2.1 hρ0.le)
        have hBbig : (max (max KB Cy) 20 + 2 * |Real.log (8 * R)| + 100) * af t ≤ Bf t := by
          have h := hBbig_ev (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) (af t) ha0.le hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          exact h.trans (by rw [mul_comm]; exact hBlow)
        have h8Xi_ge : bhf t ≤ 8 * R / lamf t := by
          have hbh2 := (hcut_all t ht1).2.1
          have hlogβ : 25 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          have hW4 : |Wf t| ≤ 6 * af t := by
            have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
              linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
            have hh1 : |y.h t| ≤ 1 / 8 := by
              have := hsm.2.1.trans (min_le_right _ _)
              linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
            have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
            rw [abs_le]; constructor <;> (unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]) <;>
              linarith only [hlogβ, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
          have hlam_le : lamf t ≤ 4 * R := by
            have h1 : (Wf t - Bf t) / 2 ≤ Real.log (4 * R) := by
              have hl : Real.log (8 * R) = Real.log 2 + Real.log (4 * R) := by
                rw [show 8 * R = 2 * (4 * R) by ring, Real.log_mul two_ne_zero (by linarith only [hR])]
              have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
              have hKB_nn : 0 ≤ max (max KB Cy) 20 := le_trans (by norm_num) (le_max_right _ _)
              nlinarith only [hBbig, (abs_le.mp hW4).2, hl, hl2, neg_abs_le (Real.log (8 * R)), abs_nonneg (Real.log (8 * R)), hKB_nn, ha1]
            have he := Real.exp_le_exp.mpr h1
            rwa [Real.exp_log (by linarith only [hR]), show Real.exp ((Wf t - Bf t) / 2) = lamf t by
              show _ = Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)
              unfold Wf Bf ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; congr 1; ring] at he
          have hlam0 : 0 < lamf t := Real.exp_pos _
          have h2le : 2 ≤ 8 * R / lamf t := by
            rw [le_div_iff₀ hlam0]; linarith only [hlam_le]
          exact hbh2.trans h2le
        have hsc := hsc_main (y.state t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) hH.1 hH.2.1
          (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
            |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) hH.2.2.2.2)
        have hlam0 : 0 < lamf t := Real.exp_pos _
        have hy_end_lo : -Bf t ≤ profW ν (y.β t) (8 * R / lamf t) - Wf t :=
          hsc.1 (8 * R / lamf t) ⟨div_nonneg (by linarith only [hR]) hlam0.le,
            by show 8 * R / lamf t ≤ 8 * (R / lamf t); rw [mul_div_assoc]⟩
        have hy_end_hi : profW ν (y.β t) (8 * R / lamf t) - Wf t ≤ -Bf t + Cy * af t := by
          have hwlog := (hprof_all t ht1 (8 * R / lamf t) h8Xi_ge).2.2.1
          have hloglam : Real.log (lamf t) = (Wf t - Bf t) / 2 := by
            show Real.log (Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)) = _
            rw [Real.log_exp]; unfold Wf Bf ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; ring
          have hlogdiv : Real.log (8 * R / lamf t) = Real.log (8 * R) - (Wf t - Bf t) / 2 := by
            rw [Real.log_div (by linarith only [hR]) hlam0.ne', hloglam]
          have h2logP : 2 * Real.log (Pf t) - Wf t ≤ 2 * af t + 2 := by
            have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
            have hlogβ : 25 ≤ Real.log (y.β t) := by
              have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
              have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
            have hW_nn : -1 ≤ Wf t := by
              have hh1 : |y.h t| ≤ 1 / 8 := by
                have := hsm.2.1.trans (min_le_right _ _)
                linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
              have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
              unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]; linarith only [hlogβ, hll0, (abs_le.mp hh1).1]
            linarith only [hlogP_le, hW_nn]
          have hl50 : Real.log 50 ≤ 4 := by
            have h1 : (50 : ℝ) < Real.exp 4 := by
              have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              have he2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith only [he]
              have he4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith only [he2]
              rw [h4]; linarith only [he4]
            have hl := Real.log_lt_log (by norm_num) h1; rw [Real.log_exp] at hl; exact hl.le
          rw [hlogdiv] at hwlog
          have h1 : profW ν (y.β t) (8 * R / lamf t) -
              (2 * Real.log (Pf t) - 2 * (Real.log (8 * R) - (Wf t - Bf t) / 2)) ≤ Real.log 50 :=
            (abs_le.mp hwlog).2
          have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
          dsimp only [Cy]; nlinarith only [h1, hlogP_le, hl50, neg_le_abs (Real.log (8 * R)), abs_nonneg (Real.log (8 * R)), ha1]
        have hW_bd : |Wf t| ≤ 6 * af t := by
          have hlogβ : 25 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
            linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have := hsm.2.1.trans (min_le_right _ _)
            linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          rw [abs_le]; constructor <;> (unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]) <;>
            linarith only [hlogβ, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
        have hPi_lo : -(CPi * af t) ≤ Real.log (Pif t) := by
          have hβp0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos (hβ0_on t ht) _
          have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
            unfold δf deltaScale cδ
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
              M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) hβp0.le
          have hPi_ge : (Cstar * cδ ^ 2) * (y.β t) ^ (2 * (1 - pExp ρ)) * (Pf t) ^ (-J) ≤ Pif t := by
            have h1 : cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ)) ≤ δf t ^ 2 := by
              have hsq := pow_le_pow_left₀ (mul_nonneg hcδ0.le hβp0.le) hδ_lo 2
              rw [mul_pow, ← Real.rpow_natCast ((y.β t) ^ (1 - pExp ρ)) 2, ← Real.rpow_mul (hβ0_on t ht).le] at hsq
              simpa [mul_comm] using hsq
            have h2 : Cstar * (cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ))) ≤ Cstar * af t * δf t ^ 2 := by
              have h3 : cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ)) ≤ af t * δf t ^ 2 :=
                h1.trans (le_mul_of_one_le_left (sq_nonneg _) ha1)
              have := mul_le_mul_of_nonneg_left h3 hCstar.le; linarith only [this]
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hP0 (-J)).le
            linarith only [h3]
          have hCc0 : 0 < Cstar * cδ ^ 2 := mul_pos hCstar (pow_pos hcδ0 2)
          have hβ2p0 : 0 < (y.β t) ^ (2 * (1 - pExp ρ)) := Real.rpow_pos_of_pos (hβ0_on t ht) _
          have hPJ0 : 0 < (Pf t) ^ (-J) := Real.rpow_pos_of_pos hP0 _
          have hl := Real.log_le_log (mul_pos (mul_pos hCc0 hβ2p0) hPJ0) hPi_ge
          rw [Real.log_mul (mul_pos hCc0 hβ2p0).ne' hPJ0.ne',
            Real.log_mul hCc0.ne' hβ2p0.ne',
            Real.log_rpow (hβ0_on t ht), Real.log_rpow hP0] at hl
          have hlogC : |Real.log (Cstar * cδ ^ 2)| + 20 ≤ af t :=
            ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hlogβ_all t ht1)).trans hFc.hloga
          have hlogβ0 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hFc.hβ])
          have hlogβ_le : Real.log (y.β t) ≤ af t := hFc.hloga
          have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
          have h1 : -(2 * pExp ρ * af t) ≤ 2 * (1 - pExp ρ) * Real.log (y.β t) := by
            nlinarith only [hp1, hlogβ0, hlogβ_le]
          have h2 : -(J * af t) ≤ -J * Real.log (Pf t) := by nlinarith only [hJf0, hlogP_le]
          have h3 : -(af t) ≤ Real.log (Cstar * cδ ^ 2) := by linarith only [neg_abs_le (Real.log (Cstar * cδ ^ 2)), hlogC]
          dsimp only [CPi]; linarith only [hl, h1, h2, h3, ha1]
        have hCFβ_hi : Real.log (CF * y.β t) ≤ Cβ * af t := by
          rw [Real.log_mul hCF0.ne' (hβ0_on t ht).ne']
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          dsimp only [Cβ]; nlinarith only [le_abs_self (Real.log CF), abs_nonneg (Real.log CF), hloga, ha1]
        have hCyB : Cy * af t ≤ Bf t := by
          have : Cy ≤ max (max KB Cy) 20 + 2 * |Real.log (8 * R)| + 100 := by
            have h1 : Cy ≤ max (max KB Cy) 20 := le_trans (le_max_right KB Cy) (le_max_left _ _)
            linarith only [h1, abs_nonneg (Real.log (8 * R))]
          nlinarith only [this, hBbig, ha0]
        have hKBB : KB * af t ≤ Bf t := by
          have : KB ≤ max (max KB Cy) 20 + 2 * |Real.log (8 * R)| + 100 := by
            have h1 : KB ≤ max (max KB Cy) 20 := le_trans (le_max_left KB Cy) (le_max_left _ _)
            linarith only [h1, abs_nonneg (Real.log (8 * R))]
          nlinarith only [this, hBbig, ha0]
        exact ⟨hy_end_lo, hy_end_hi, hCyB, hW_bd, hPi_lo, mul_pos hCF0 (hβ0_on t ht), hCFβ_hi, hKBB⟩)
      hF_c
      -- PDE for `fullFuel` on `Ioc s₀ s_end`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have ht1 := hsub1 htI
        have hsm := hsmall_on t htI
        have hτpos := DynCold.tau_pos (chartCtx_toDynCold_sub hctx hlt hs1e) t ⟨(hIoc_sub ht).1, (hIoc_sub ht).2.le⟩
        obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := (hraw ν hνI (chartCtx_toDynCold_sub hctx hlt hs1e) t (hIoc_sub ht)
          ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
            (hβge t ht1))
          (hctx.K_pos t (Ioo_subset_Icc_self (hIoc_ext ht))) hτpos hsm.2.2.2.2.2.2.2.1 x).1
        have hd1 : deriv ((y.state t).fullFuel ν ρ F) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
        have hΦxx' := hΦxx.congr_of_eventuallyEq hd1
        have hΦx0 := hΦx.self_of_nhds
        refine ⟨hΦs.differentiableAt, hΦx0.differentiableAt, hΦxx'.differentiableAt, ?_, ?_⟩
        · rw [hΦs.deriv, hΦxx'.deriv, hΦx0.deriv, haeff_eq t ht]
          have hEeq : Real.exp (refW canonK canonK' ν (y.β t) x) = profEvalE ν (y.β t) x := rfl
          have hyheq : refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t = (y.state t).yh ν x := by
            show profW ν (y.β t) x - calW (y.β t) - 2 * y.h t = profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t); ring
          rw [hEeq, hyheq]; rfl
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      -- Fuel cap `0 ≤ fullFuel ≤ CF * β`
      (fun t ht x _ _ => by
        have hH := hH1 t (hsub1 ht)
        have hF := hFcap (y.τ t) (hctx.τ_mem t (hsubE ht)) (lamf t * x)
        have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t ht) (hctx.K_pos t (hsubE ht))
        refine ⟨mul_nonneg (mul_nonneg hq0.le hν0.le) hF.1, ?_⟩
        show (y.β t / y.K t) * ν * F (y.τ t) (lamf t * x) ≤ CF * y.β t
        have hKm2 : 0 < Kminus / 2 := by linarith only [hKm]
        have h1 : y.β t / y.K t ≤ y.β t / (Kminus / 2) :=
          div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
        have h2 : (y.β t / y.K t) * ν * F (y.τ t) (lamf t * x) ≤ (y.β t / (Kminus / 2)) * 1 * Cbd :=
          mul_le_mul (mul_le_mul h1 hν2.le hν0.le (div_nonneg (hβ0_on t ht).le hKm2.le)) hF.2 hF.1
            (mul_nonneg (div_nonneg (hβ0_on t ht).le hKm2.le) zero_le_one)
        have h3 : (y.β t / (Kminus / 2)) * 1 * Cbd = (2 * Cbd / Kminus) * y.β t := by ring
        nlinarith only [h2, h3, le_max_left (2 * Cbd / Kminus) 1, hβ0_on t ht])
      -- Inner boundary from `(hotfuelv5:innerdata)`
      (fun t ht => by
        have ht1 := hsub1 ht
        have hbh0 : 0 < bhf t := by linarith only [(hcut_all t ht1).1]
        have h0 := hinner t ht1
        rw [hotBar_eq hbh0 hbh0, hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow]
        have hQeq : QBf (ρ : ℝ) (Bf t) (profW ν (y.β t) (bhf t) - Wf t) =
            lawQB ρ (Bf t) ((y.state t).yh ν (bhf t)) := by
          unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
        rw [hQeq]; exact h0)
      -- Initial domination at `s₀` from `hinit`!
      (fun x hx1 hx2 => by
        have hxI : x ∈ Icc (cutPoint Kh ((y.state s₀).P ν)) (8 * (y.state s₀).Xi ρ R) :=
          ⟨hx1, by show x ≤ 8 * (R / lamf s₀); linarith only [hx2, show 8 * (R / lamf s₀) = 8 * R / lamf s₀ by ring]⟩
        have h0 := hinit x hxI
        have hbh0 : 0 < bhf s₀ := by linarith only [(hcut_all s₀ (left_mem_Icc.mpr hs01)).1]
        have hx0 : 0 < x := lt_of_lt_of_le hbh0 hx1
        rw [hotBar_eq hx0 hbh0, hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow]
        have hQeq : QBf (ρ : ℝ) (Bf s₀) (profW ν (y.β s₀) x - Wf s₀) =
            lawQB ρ (Bf s₀) ((y.state s₀).yh ν x) := by
          unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
        rw [hQeq]; exact h0)
    -- Extract `fullFuel ≤ Fbar` from `hmain`
    intro s hs; dsimp only; intro x hx
    have hx_le : x ≤ 8 * R / lamf s := by
      show x ≤ 8 * R / (y.state s).lam ρ
      linarith only [hx.2, show 8 * (y.state s).Xi ρ R = 8 * R / (y.state s).lam ρ by
        show 8 * (R / (y.state s).lam ρ) = _; ring]
    have hbh0 : 0 < bhf s := by linarith only [(hcut_all s (hsub1 hs)).1]
    have hx0 : 0 < x := lt_of_lt_of_le hbh0 hx.1
    have hFb := (hmain s hs x hx.1 hx_le).2
    rw [hotBar_eq hx0 hbh0, hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow] at hFb
    have hQeq : QBf (ρ : ℝ) (Bf s) (profW ν (y.β s) x - Wf s) = lawQB ρ (Bf s) ((y.state s).yh ν x) := by
      unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
    rw [hQeq] at hFb
    exact hFb
  -- Transfer from `Ico s₀ s₁` to `s₁` via `le_at_right_endpoint_Icc'`!
  have hbar_all : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ R),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
      ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-J) * E0⁻¹ * √(bh / x) := by
    intro s hs; dsimp only; intro x hx
    rcases hs.2.eq_or_lt with hs_eq | hslt
    · -- Right endpoint `s = s₁`
      rw [hs_eq] at hx ⊢
      have hβ0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.β t := fun t ht =>
        lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t ht))
      have hsubE : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
      have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hda, _, _⟩ := (hCF_all t ht).hda
        exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
      have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
      have hbh_c : ContinuousOn (fun t => cutPoint Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
        continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
          hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
      have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) := by
        have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
          unfold calW
          have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_all t ht).ne')
          exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
            (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
        exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
      have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
        unfold ChartState.B chartB
        exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
          (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
          (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
      have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
        (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => by
          show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
            Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
      have hU_c : ContinuousOn (fun t => 8 * (y.state t).Xi ρ R) (Icc s₀ s₁) :=
        continuousOn_const.mul (continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne')
      have hLU_all : ∀ t ∈ Icc s₀ s₁, cutPoint Kh ((y.state t).P ν) < 8 * (y.state t).Xi ρ R := by
        intro t ht
        have hbh2 := (hcut_all t ht).2.1
        have hFc := hCF_all t ht
        have hβt := hβge t ht
        have hc₁0 : 0 < (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
        have hBlow : (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ * (y.β t) ^ pExp ρ ≤ (y.state t).B ρ := by
          unfold ChartState.B chartB
          rw [← Real.mul_rpow (by positivity) (hβ0_all t ht).le]
          apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_all t ht).le) _ hp0.le
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (hβ0_all t ht).le (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))
            (mul_le_mul_of_nonneg_left (hH1 t ht).2.1 hρ0.le)
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha1 : (1 : ℝ) ≤ (y.state t).a ν := by linarith only [ha50]
        have hloga : Real.log (y.β t) ≤ (y.state t).a ν := hFc.hloga
        have hBbig : (max (max KB Cy) 20 + 2 * |Real.log (8 * R)| + 100) * (y.state t).a ν ≤ (y.state t).B ρ := by
          have h := hBbig_ev (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν)
            (by linarith only [ha50]) hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          exact h.trans (by rw [mul_comm]; exact hBlow)
        have hlogβ : 25 ≤ Real.log (y.β t) := by
          have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht)
          have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
        have hWh_hi : (y.state t).Wh ≤ 6 * (y.state t).a ν := by
          have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
            linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have h1 := hsm_g (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
              ((y.state t).a ν) ha1 hFc.halog
            simp only [pow_zero, mul_one] at h1
            have heq : Ng.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * (y.β t) ^ (-(pExp ρ - 1)) =
                Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
              unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            rw [heq] at h1
            have hH := (hH1 t ht).2.2.2.2.trans (h1.trans (min_le_right _ _))
            linarith only [hH, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hWh_eq : (y.state t).Wh = 2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t := rfl
          rw [hWh_eq]; linarith only [hll, hloga, (abs_le.mp hh1).2, ha50]
        have hlam_le : (y.state t).lam ρ ≤ 2 * R := by
          have h1 : ((y.state t).Wh - (y.state t).B ρ) / 2 ≤ Real.log (2 * R) := by
            have hl : Real.log (8 * R) = Real.log 4 + Real.log (2 * R) := by
              rw [show 8 * R = 4 * (2 * R) by ring, Real.log_mul (by norm_num) (by linarith only [hR])]
            have hl4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
            have hKB_nn : 0 ≤ max (max KB Cy) 20 := le_trans (by norm_num) (le_max_right _ _)
            nlinarith only [hBbig, hWh_hi, hl, hl4, neg_abs_le (Real.log (8 * R)), abs_nonneg (Real.log (8 * R)), hKB_nn, ha50]
          have he := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log (by linarith only [hR]), show Real.exp (((y.state t).Wh - (y.state t).B ρ) / 2) = (y.state t).lam ρ by
            show _ = Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)
            unfold ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; congr 1; ring] at he
        have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
        have h4 : 4 ≤ 8 * (y.state t).Xi ρ R := by
          show 4 ≤ 8 * (R / (y.state t).lam ρ)
          rw [← mul_div_assoc, le_div_iff₀ hlam0]; linarith only [hlam_le]
        linarith only [hbh2, h4]
      -- Continuity of LHS and RHS on the moving interval
      set D := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ cutPoint Kh ((y.state p.1).P ν) ≤ p.2 ∧ p.2 ≤ 8 * (y.state p.1).Xi ρ R}
      have hF_c : ContinuousOn (Function.uncurry fun t z => (y.state t).fullFuel ν ρ F z) D := by
        have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s₁) :=
          ((hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE)
            (fun t ht => (hctx.K_pos t (hsubE ht)).ne')).mul continuousOn_const
        have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D :=
          ((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
            ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd)
        have hcomp : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).fullFuel ν ρ F p.2) D :=
          (hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
            (hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩)
        exact hcomp
      have hR_c : ContinuousOn (Function.uncurry fun t z =>
          Cstar * (y.state t).a ν * (Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) ^ 2 *
            ((y.state t).P ν) ^ (-J) *
            (profEvalE ν (y.β t) z * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z)))⁻¹ *
            √(cutPoint Kh ((y.state t).P ν) / z)) D := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
        set Xmax := max M 0
        have hWc := (hjoint ν hνI Xmax (le_max_right _ _)).2.2.1
        have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) D := by
          have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2) (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
            hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
            fun p hp => ⟨(le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge p.1 hp.1),
              ⟨by linarith only [(hcut_all p.1 hp.1).1, hp.2.1],
               hp.2.2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM p.1 hp.1)).trans (le_max_left _ _))⟩⟩
          exact h1
        have hδ_c : ContinuousOn (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
          ((((Nδ.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
            ((M₀.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _)).mul
            ((hctx.cont_β.mono hsubE).rpow_const (p := 1 - pExp ρ) fun t ht => Or.inl (hβ0_all t ht).ne')).congr fun t _ => by
              dsimp only [Function.comp_apply, Pi.mul_apply]; unfold deltaScale; ring
        have hpref_c : ContinuousOn (fun p : ℝ × ℝ =>
            Cstar * (y.state p.1).a ν * (Nδ.eval ((y.state p.1).a ν) * deltaScale M₀ ρ ((y.state p.1).a ν) (y.β p.1)) ^ 2 *
              ((y.state p.1).P ν) ^ (-J)) D :=
          ((((continuousOn_const.mul (ha_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul
            ((hδ_c.pow 2).comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul
            ((hP_c.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne').comp
              (continuousOn_fst (s := D)) fun _ hp => hp.1)))
        have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) D :=
          hw_c.sub (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
        have hB_cD : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).B ρ) D :=
          hB_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1
        have hlaw_c : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)) D := by
          unfold lawQB
          have hBpos : ∀ p ∈ D, (y.state p.1).B ρ ≠ 0 := fun p hp =>
            (Real.rpow_pos_of_pos (div_pos (hβ0_all p.1 hp.1) (mul_pos hρ0 (hctx.K_pos p.1 (hsubE hp.1)))) _).ne'
          exact (hB_cD.mul ((((continuousOn_const.add (hyh_c.div (continuousOn_const.mul hB_cD)
            fun p hp => (mul_pos hρ0 (Real.rpow_pos_of_pos (div_pos (hβ0_all p.1 hp.1)
              (mul_pos hρ0 (hctx.K_pos p.1 (hsubE hp.1)))) _)).ne')).pow ρ).sub continuousOn_const))).sub hyh_c
        have hE0_c : ContinuousOn (fun p : ℝ × ℝ =>
            (profEvalE ν (y.β p.1) p.2 * Real.exp (lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)))⁻¹) D :=
          ((Real.continuous_exp.comp_continuousOn hw_c).mul (Real.continuous_exp.comp_continuousOn hlaw_c)).inv₀
            fun p _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
        have hsq_c : ContinuousOn (fun p : ℝ × ℝ => √(cutPoint Kh ((y.state p.1).P ν) / p.2)) D :=
          ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div continuousOn_snd fun p hp =>
            (by linarith only [(hcut_all p.1 hp.1).1, hp.2.1] : (0 : ℝ) < p.2).ne').sqrt
        exact (hpref_c.mul hE0_c).mul hsq_c
      exact le_at_right_endpoint_Icc' hlt hbh_c hU_c (fun t ht => (hLU_all t ht).le)
        (hLU_all s₁ (right_mem_Icc.mpr hlt.le)) hF_c hR_c
        (fun t ht z hz => by
          rcases ht.1.eq_or_lt with rfl | htgt
          · exact hinit z hz
          · exact hsub_bar t ⟨htgt, ht.2⟩ t ⟨htgt.le, le_rfl⟩ z hz) x hx
    · rcases hs.1.eq_or_lt with rfl | hsgt
      · exact hinit x hx
      · exact hsub_bar s ⟨hsgt, hslt⟩ s ⟨hsgt.le, le_rfl⟩ x hx
  intro s hs; dsimp only; intro x hx
  have hF0 : 0 ≤ (y.state s).fullFuel ν ρ F x :=
    mul_nonneg (mul_nonneg (div_pos (lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge s hs)))
      (hctx.K_pos s (Icc_subset_Icc_right hs1e hs))).le hν0.le)
      (hFcap _ (hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)) _).1
  have hFb := hbar_all s hs x hx
  exact ⟨hF0, hFb, (hsecond s hs x hx hFb).1, (hsecond s hs x hx hFb).2, hcross_of_Fbar s hs x hx hF0 hFb⟩

end ThermoBlowup.Dyn.Final.C
