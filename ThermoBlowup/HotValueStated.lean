import ThermoBlowup.FinC4b

/-!
# Theorem `hottempv5:theorem` (hot value comparisons) along the chart of the physical solution

`FinC4b.lean` proves the upper and the lower barrier (`hot_upper_barrier_chart`, `hot_lower_barrier_chart`). Here they are put
together in the form of the paper: from the exterior fuel input `(hottempv5:fuelinput)`, the inner boundary bound
`|v(s, b_h)| ≤ N_bd(a)Δ` with any fixed polynomial `N_bd`, and the initial inequalities `(hottempv5:initial)`, for a suitable
polynomial `M` in `δ = M(a)Δ`, to the two-sided bound `(hottempv5:bounds)` on `b_h ≤ x ≤ 4Ξ` and the bound `T ≤ T̄` on the whole
exterior `X ≥ λb_h`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.HotValueStated

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.C

/-- The crossing reaction bound (last assertion of Corollary `hotfuelv5:reaction`, in terms of `lawQB`): if
`E·exp(lawQB ρ B y)·F ≤ X` with `E, F ≥ 0`, `1 ≤ B`, `−B ≤ y ≤ B`, `0 ≤ δ ≤ 1`, `v ≤ 2δ` and `0 ≤ 1 + (y + v)/(ρB)`, then
`E·exp(v + lawQB ρ B (y + v))·F ≤ exp(2·3^{ρ−1})·X`. -/
lemma crossing_lawQB {ρ : ℕ} (hρ : 2 ≤ ρ) {B y v δ E F X : ℝ} (hB : 1 ≤ B) (hy1 : -B ≤ y) (hy2 : y ≤ B) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hv : v ≤ 2 * δ) (hphys : 0 ≤ 1 + (y + v) / ((ρ : ℝ) * B)) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hE0F : E * Real.exp (lawQB ρ B y) * F ≤ X) :
    E * Real.exp (v + lawQB ρ B (y + v)) * F ≤ Real.exp (2 * 3 ^ (ρ - 1)) * X := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hB0 : 0 < B := by linarith only [hB]
  have hρB0 : 0 < (ρ : ℝ) * B := by positivity
  set s := 1 + (y + v) / ((ρ : ℝ) * B)
  set t := 1 + (y + 2 * δ) / ((ρ : ℝ) * B)
  set h := 1 + y / ((ρ : ℝ) * B)
  have hH : 0 ≤ h := by
    have : -1 / 2 ≤ y / ((ρ : ℝ) * B) := by
      rw [div_le_div_iff₀ (by norm_num) hρB0]; nlinarith only [hy1, hρ2, hB]
    linarith only [this]
  have hst : s ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hv]) hρB0.le)
  have hht : h ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hδ0]) hρB0.le)
  have ht3 : t ≤ 3 := by
    have : (y + 2 * δ) / ((ρ : ℝ) * B) ≤ 2 := (div_le_iff₀ hρB0).mpr (by nlinarith only [hy2, hδ1, hρ2, hB])
    linarith only [this]
  have ht0 : 0 ≤ t := hH.trans hht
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
    have h3 : 2 * δ * t ^ n ≤ 2 * 3 ^ n :=
      mul_le_mul (by linarith only [hδ1]) (pow_le_pow_left₀ ht0 ht3 n) (pow_nonneg ht0 n) zero_le_two
    have h4 : B * (s ^ (n + 1) - h ^ (n + 1)) ≤ B * (t ^ (n + 1) - h ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hB0.le
    simpa [Nat.add_sub_cancel] using h4.trans (h2.trans h3)
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (mul_nonneg hE (Real.exp_pos _).le) hF) hE0F
  have he : E * Real.exp (v + lawQB ρ B (y + v)) * F =
      (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) := by
    have hexp : Real.exp (lawQB ρ B y) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) =
        Real.exp (v + lawQB ρ B (y + v)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [he, mul_comm (Real.exp (2 * 3 ^ (ρ - 1)))]
  exact mul_le_mul hE0F (Real.exp_le_exp.mpr hD) (Real.exp_pos _).le hX0

set_option maxHeartbeats 1600000 in
/-- **The crossing reaction bound from the fuel input `(hottempv5:fuelinput)`** on `[b_h, 8Ξ]`, at one time of the chart. -/
theorem crossing_of_fuelinput {ν : ℝ} {ρ : ℕ} {C : CutsData} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hpL : pExp ρ < ν⁻¹) (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh) (M₀ Ng Nδ : PosPoly) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧ ∀ (F : ℝ → ℝ → ℝ) (y : ChartTraj) (s : ℝ) (CF : ℝ), βstar ≤ y.β s →
      C.Kminus / 2 ≤ y.K s → y.K s ≤ C.Kplus →
      |y.h s| ≤ Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) →
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      ∀ x ∈ Icc bh (8 * ys.Xi ρ C.R),
        let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
        0 ≤ ys.fullFuel ν ρ F x →
        ys.fullFuel ν ρ F x ≤ CF * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) →
        ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
          profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
            CF * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := C.Kh) le_rfl (by linarith only [hKh, hJf0, hp0])
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βrd, _, hrd⟩ := Dyn.V.refDepth_bounds
  obtain ⟨_, βsc, _, hsc_main, _⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (C.Kminus / 2) C.Kplus
    hν1 hν2 hρ hpL (by linarith only [C.hKminus_pos]) (by linarith only [C.hKminus_pos, C.hKmp])
    M₀ Ng C.R 8 C.hR_pos (by norm_num)
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 8) (by linarith only [hp1]) (by norm_num)
  obtain ⟨βsm_δ, _, hsm_δ⟩ := DynCold.posPoly_prod_small Nδ M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 2) (by linarith only [hp1]) (by norm_num)
  refine ⟨max (max (max βcut βcf) (max βB7 βrd)) (max (max βsc βsm_g) (max βsm_δ (max (2 * (ρ : ℝ) * C.Kplus) (Real.exp 25)))),
    ?_, fun F y s CF hβ hK1 hK2 hh => ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h1.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  simp only [max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8, b9⟩ := hβ
  intro ys a P B δ bh x hx E0 hF0 hFbar v hv hphys
  have hFc := hcf (y.β s) b2 ν hνI
  have hcut' := hcut (y.β s) b1 ν hνI
  have hbh1 : 1 ≤ bh := hcut'.1
  have hx1 : 1 ≤ x := hbh1.trans hx.1
  have hβ0 : 0 < y.β s := by linarith only [hFc.hβ]
  have hK0 : 0 < y.K s := by linarith only [hK1, C.hKminus_pos]
  have ha50 : (50000 : ℝ) ≤ a := hFc.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hB16 : 16 ≤ B := by
    have h7 : 7 * y.β s * Real.log (y.β s) ≤ B := hB7 (y.β s) b3 (y.K s) hK0 hK2
    have hlog25 : 25 ≤ Real.log (y.β s) := by
      have hl := Real.log_le_log (Real.exp_pos 25) b9; rwa [Real.log_exp] at hl
    nlinarith only [h7, hlog25, hFc.hβ]
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg (by linarith only [ha1]))
    (mul_nonneg (M₀.eval_nonneg (by linarith only [ha1])) (Real.rpow_nonneg hβ0.le _))
  have hδ1 : δ ≤ 1 := by
    have h1 := hsm_δ (y.β s) b7 a ha1 hFc.halog
    simp only [pow_zero, mul_one] at h1
    have heq : Nδ.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = δ := by
      unfold δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    rw [heq] at h1; linarith only [h1]
  have hsc := hsc_main (y.state s) b5 hK1 hK2 hh
  have hy1 : -B ≤ ys.yh ν x := hsc.1 x ⟨by linarith only [hx1], hx.2⟩
  have hy2 : ys.yh ν x ≤ B := by
    have hd0 : 0 ≤ refDepth ν (y.β s) x := hsc.2.1 x (by linarith only [hx1])
    have hh1 : |y.h s| ≤ 1 / 8 := by
      have h1 := hsm_g (y.β s) b6 a ha1 hFc.halog
      simp only [pow_zero, mul_one] at h1
      have heq : Ng.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = Ng.eval a * deltaScale M₀ ρ a (y.β s) := by
        unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      rw [heq] at h1
      exact hh.trans h1
    have hA : |sSup (profW ν (y.β s) '' Ici 0) - ys.Wh| ≤ 16 := by
      have h14 := (hrd ν hνI (y.β s) b4).2.2.2.1
      have hsp : sSup (profW ν (y.β s) '' Ici 0) - ys.Wh =
          (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) - 2 * y.h s := by
        unfold ys ChartState.Wh; dsimp only [ChartTraj.state]; ring
      rw [hsp]
      have htri := abs_sub (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) (2 * y.h s)
      rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
    have hyh_eq : ys.yh ν x = (sSup (profW ν (y.β s) '' Ici 0) - ys.Wh) - refDepth ν (y.β s) x := by
      unfold ChartState.yh refDepth; dsimp only [ys, ChartTraj.state]; ring
    linarith only [hyh_eq, (abs_le.mp hA).2, hd0, hB16]
  have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hE0F : profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x)) * ys.fullFuel ν ρ F x ≤
      CF * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
    have h1 := mul_le_mul_of_nonneg_left hFbar hE0_pos.le
    have heq : E0 * (CF * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)) =
        CF * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by field_simp [hE0_pos.ne']
    rw [heq] at h1; exact h1
  have hcr := crossing_lawQB hρ hB1 hy1 hy2 hδ0 hδ1 hv hphys (Real.exp_pos _).le hF0 hE0F
  exact hcr.trans_eq (by ring)

set_option maxHeartbeats 3200000 in
/-- **Theorem `hottempv5:theorem` (hot value comparisons) for the constructed family, along the chart of the physical
solution.** Let `ν ∈ [1/2, 1)`, `ρ ≥ 2` with `p < ν⁻¹`, `J = J_f ≥ 0` the suppression order, `K_h ≥ 20(J + 2p + 4) + 7`,
`b_h = 1 + (K_h log P − c₀)/P`, and let `M₀` (in `Δ`), `N_g` (gauge bounds) and `N_bd` be fixed polynomials. There is a
polynomial `M` such that, with `δ = M(a)Δ`, for all `C_F′ > 0`, every bound of the initial fuel and every `C_− ≥ 1`, for all
sufficiently large initial parameters the following holds on `[s₀, s₁]`. Assume the fuel input `(hottempv5:fuelinput)`
`0 ≤ 𝓕 ≤ C_F′aδ²P^{−J}E₀^{−1}(b_h/x)^{1/2}` on `b_h ≤ x ≤ 8Ξ`, `|v(s, b_h)| ≤ N_bd(a)Δ`, and the initial inequalities
`(hottempv5:initial)`: `T ≤ T̄` for `X ≥ λ₀b_h`, where `T̄ = Θ + (y_h(z) + δ{2 − (b_h/z)^{1/2}})/q`, `z = ℓ(X)/λ` with the
smooth flattening `ℓ` (`ℓ(X) = X` for `X ≤ 4R`), and `v ≥ −C_−δ(x/b_h)^{1/2}` for `b_h ≤ x ≤ 4Ξ₀`. Then `(hottempv5:bounds)`
`−C_−δ(x/b_h)^{1/2} ≤ v ≤ δ{2 − (b_h/x)^{1/2}} ≤ 2δ` on `b_h ≤ x ≤ 4Ξ`, and `T ≤ T̄` on the entire exterior `X ≥ λb_h`. -/
theorem hottempv5_theorem_chart {ν : ℝ} {ρ : ℕ} {C : CutsData} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hpL : pExp ρ < ν⁻¹) (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh) (M₀ Ng Nbd : PosPoly) :
    ∃ M : PosPoly, ∀ {CF Cbd Cminus : ℝ}, 0 < CF → 0 < Cbd → 1 ≤ Cminus → ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext → s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        -- the fuel input
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν
          let δ := M.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          ∀ x ∈ Icc bh (8 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧ ys.fullFuel ν ρ F x ≤ CF * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)) →
        -- the inner boundary data
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          |ys.rawZv ν ρ T (cutPoint C.Kh (ys.P ν))| ≤ Nbd.eval (ys.a ν) * deltaScale M₀ ρ (ys.a ν) (y.β s)) →
        -- the initial inequalities
        (let ys₀ := y.state s₀; let a₀ := ys₀.a ν
          let δ₀ := M.eval a₀ * deltaScale M₀ ρ a₀ (y.β s₀); let bh₀ := cutPoint C.Kh (ys₀.P ν)
          (∀ X ≥ ys₀.lam ρ * bh₀, let z := flatEll C.R X / ys₀.lam ρ
            T (y.τ s₀) X ≤ ys₀.Theta ρ + (ys₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / ys₀.q) ∧
          ∀ x ∈ Icc bh₀ (4 * ys₀.Xi ρ C.R), -(Cminus * δ₀ * √(x / bh₀)) ≤ ys₀.rawZv ν ρ T x) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν
          let δ := M.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh (ys.P ν)
          (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R), -(Cminus * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x)) ∧ δ * (2 - √(bh / x)) ≤ 2 * δ) ∧
          ∀ X ≥ ys.lam ρ * bh, let z := flatEll C.R X / ys.lam ρ
            T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q := by
  -- `M = (N_g + 4)(N_bd + 1)`; then `δ = (N_g + 4)(a)Δ₁` with `Δ₁ = (N_bd + 1)(a)Δ`
  let N1 : PosPoly := Nbd.add (PosPoly.const 1 one_pos)
  let M1 : PosPoly := N1.mul M₀
  let Nδ : PosPoly := Ng.add (PosPoly.const 4 (by norm_num))
  have hNδ : ∀ a ≥ 0, Ng.eval a + 4 ≤ Nδ.eval a := fun a _ => by
    simp only [Nδ, PosPoly.eval_add, PosPoly.eval_const]; exact le_rfl
  have hδeq : ∀ a β : ℝ, (Nδ.mul N1).eval a * deltaScale M₀ ρ a β = Nδ.eval a * deltaScale M1 ρ a β := fun a β => by
    unfold deltaScale; simp only [M1, PosPoly.eval_mul]; ring
  have hΔ1 : ∀ a β : ℝ, deltaScale M1 ρ a β = (Nbd.eval a + 1) * deltaScale M₀ ρ a β := fun a β => by
    unfold deltaScale; simp only [M1, N1, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]; ring
  refine ⟨Nδ.mul N1, fun {CF Cbd Cminus} hCF hCbd hCm => ?_⟩
  obtain ⟨β₁, hβ₁2, hup⟩ := hot_upper_barrier_chart (C := C) hν1 hν2 hρ hpL hKh M1 Ng Nδ hNδ hCF hCbd
  obtain ⟨β₂, -, hlo⟩ := hot_lower_barrier_chart (C := C) hν1 hν2 hρ hpL hKh M1 Ng Nδ hNδ hCm
  obtain ⟨β₃, -, hcr⟩ := crossing_of_fuelinput (C := C) hν1 hν2 hρ hpL hKh M1 Ng Nδ
  obtain ⟨β₄, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast lt_of_lt_of_le one_lt_two hρ)
  obtain ⟨β₅, -, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := C.Kh) le_rfl
    (by linarith only [hKh, C.hH, C.hJf, hp1])
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), hβ₁2.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hFcap hfuel hbd hinit => ?_⟩
  simp only [max_le_iff] at hβs₀
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβs₀
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβ₁2, b1])
        (fun s hs => (hH1 s hs).2.2.1)
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hfacts : ∀ s ∈ Icc s₀ s₁, 0 ≤ (y.state s).a ν ∧ 0 < y.β s := fun s hs => by
    have k := hcf (y.β s) (b4.trans (hβ_mono s hs)) ν hνI
    have h1 : (50000 : ℝ) ≤ (y.state s).a ν := k.ha
    exact ⟨by linarith only [h1], by linarith only [k.hβ]⟩
  have hΔ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := fun s hs => by
    obtain ⟨h1, h2⟩ := hfacts s hs
    unfold deltaScale
    exact mul_nonneg (M₀.eval_nonneg h1) (Real.rpow_nonneg h2.le _)
  have hΔle : ∀ s ∈ Icc s₀ s₁, deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ deltaScale M1 ρ ((y.state s).a ν) (y.β s) :=
    fun s hs => by
    rw [hΔ1]
    have h1 := Nbd.eval_nonneg (hfacts s hs).1
    nlinarith only [h1, hΔ0 s hs]
  have hH1' : ChartGaugeH1On ν ρ C.Kminus C.Kplus M1 Ng y (Icc s₀ s_ext) s₀ s₁ := fun s hs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH1 s hs
    exact ⟨h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_left (hΔle s hs) (Ng.eval_nonneg (hfacts s hs).1))⟩
  have hbd' : ∀ s ∈ Icc s₀ s₁,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let Δ := deltaScale M1 ρ a (y.β s); let bh := cutPoint C.Kh P
      |ys.rawZv ν ρ T bh| ≤ 4 * Δ := fun s hs => by
    refine (hbd s hs).trans ?_
    show _ ≤ 4 * deltaScale M1 ρ ((y.state s).a ν) (y.β s)
    rw [hΔ1]
    have h1 := Nbd.eval_nonneg (hfacts s hs).1
    nlinarith only [mul_nonneg h1 (hΔ0 s hs), hΔ0 s hs]
  obtain ⟨hinit1, hinit2⟩ := hinit
  simp only [hδeq] at hfuel hinit1 hinit2 ⊢
  have hU := hup F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 b1 hH1' hFcap
    (fun s hs x hx v hv hphys => by
      have hx8 : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R) := by
        refine ⟨hx.1, hx.2.trans ?_⟩
        have hΞ : 0 ≤ (y.state s).Xi ρ C.R := by
          have h1 : 1 ≤ cutPoint C.Kh ((y.state s).P ν) := (hcut (y.β s) (b5.trans (hβ_mono s hs)) ν hνI).1
          linarith only [h1, hx.1.trans hx.2]
        linarith only [hΞ]
      obtain ⟨h1, h2⟩ := hfuel s hs x hx8
      obtain ⟨k1, k2, -, -, k5⟩ := hH1' s hs
      exact hcr F y s CF (b3.trans (hβ_mono s hs)) k1 k2
        (le_trans (by linarith only [abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]) k5) x hx8 h1 h2 v hv hphys)
    hbd' hinit1
  have hL := hlo F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 b2 hH1' hbd' hinit2
  intro s hs
  obtain ⟨hU1, hU2⟩ := hU s hs
  refine ⟨fun x hx => ⟨hL s hs x hx, (hU2 x hx).1, ?_⟩, hU1⟩
  have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M1 ρ ((y.state s).a ν) (y.β s) :=
    mul_nonneg (Nδ.eval_nonneg (hfacts s hs).1) ((hΔ0 s hs).trans (hΔle s hs))
  nlinarith only [hδ0, Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x),
    mul_nonneg hδ0 (Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x))]

end ThermoBlowup.HotValueStated
