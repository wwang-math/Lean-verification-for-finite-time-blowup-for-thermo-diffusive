import ThermoBlowup.InitCutoff

/-!
# Proposition `rc9:initialstate`: `B⁻¹`, `μ`, `P⁻¹` against `Δ`; the chart speed and the central eigenvalues
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-! ### The small quantities -/

lemma posPoly_coeff0_le_eval (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) : p.coeff 0 ≤ p.eval a := by
  unfold PosPoly.eval
  have h0 : p.coeff 0 = p.coeff 0 * a ^ 0 := by rw [pow_zero, mul_one]
  rw [h0]
  exact Finset.single_le_sum (f := fun k => p.coeff k * a ^ k)
    (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k)) (Finset.mem_range.mpr (Nat.succ_pos _))

/-- `N(a)/B ≤ ηΔ` and `N(a)P/B ≤ η` for `K ≤ K₊`. -/
lemma ev_Binv {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {Kplus : ℝ} (hKp : 0 < Kplus) (M₀ N : PosPoly)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → 0 < chartB ρ β K ∧
      N.eval (refA ν β) * (chartB ρ β K)⁻¹ ≤ η * deltaScale M₀ ρ (refA ν β) β ∧
      N.eval (refA ν β) * (Dyn.refP ν β * (chartB ρ β K)⁻¹) ≤ η := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
  have hp : 0 < pExp ρ - 1 := by linarith [one_lt_pExp hρ1]
  have hp0 : 0 ≤ pExp ρ := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((ρ : ℝ) * Kplus) ^ pExp ρ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Real.rpow_pos_of_pos (by positivity) _
  have hm0 : 0 < M₀.coeff 0 := M₀.pos_zero
  filter_upwards [ev_scales hν, ev_poly hν (N.mul (PosPoly.const c hc0)) (κ := 1) one_pos (η := η * M₀.coeff 0) (by positivity),
    ev_poly hν ((N.mul (PosPoly.linear 4 1 (by norm_num) zero_le_one)).mul (PosPoly.const c hc0)) hp hη]
    with β ⟨s1, s2, s3, s4, s5, _, s7, _⟩ h1 h2 K hK hK1
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 ≤ refA ν β := by linarith
  have hN0 := N.eval_nonneg ha0
  have hB0 : 0 < chartB ρ β K := by unfold chartB; exact Real.rpow_pos_of_pos (by positivity) _
  have hBi : (chartB ρ β K)⁻¹ ≤ c * β ^ (-pExp ρ) := by
    unfold chartB
    have e1 : c * β ^ (-pExp ρ) = ((β / ((ρ : ℝ) * Kplus)) ^ pExp ρ)⁻¹ := by
      rw [Real.div_rpow hβ0.le (by positivity), ← hc, Real.rpow_neg hβ0.le, inv_div, div_eq_mul_inv]
    rw [e1]
    apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    apply Real.rpow_le_rpow (by positivity) _ hp0
    exact div_le_div_of_nonneg_left hβ0.le (by positivity) (mul_le_mul_of_nonneg_left hK1 hρ0.le)
  have hBi0 : 0 ≤ (chartB ρ β K)⁻¹ := inv_nonneg.mpr hB0.le
  refine ⟨hB0, ?_, ?_⟩
  · rw [PosPoly.eval_mul, PosPoly.eval_const] at h1
    have h3 : M₀.coeff 0 ≤ M₀.eval (refA ν β) := posPoly_coeff0_le_eval M₀ ha0
    have e2 : β ^ (-pExp ρ) = β ^ (-(1 : ℝ)) * β ^ (1 - pExp ρ) := by rw [← Real.rpow_add hβ0]; congr 1; ring
    have h4 : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    unfold deltaScale
    calc N.eval (refA ν β) * (chartB ρ β K)⁻¹ ≤ N.eval (refA ν β) * (c * β ^ (-pExp ρ)) :=
          mul_le_mul_of_nonneg_left hBi hN0
      _ = (N.eval (refA ν β) * c * β ^ (-(1 : ℝ))) * β ^ (1 - pExp ρ) := by rw [e2]; ring
      _ ≤ (η * M₀.coeff 0) * β ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right h1 h4.le
      _ = η * (M₀.coeff 0 * β ^ (1 - pExp ρ)) := by ring
      _ ≤ η * (M₀.eval (refA ν β) * β ^ (1 - pExp ρ)) := by gcongr
  · rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear] at h2
    have hP : Dyn.refP ν β ≤ β * (4 + 1 * refA ν β) := by
      have := (abs_le.mp s7).2
      linarith
    have hP0 : 0 ≤ Dyn.refP ν β := by linarith
    have e2 : β * β ^ (-pExp ρ) = β ^ (-(pExp ρ - 1)) := by
      nth_rewrite 1 [← Real.rpow_one β]
      rw [← Real.rpow_add hβ0]; congr 1; ring
    calc N.eval (refA ν β) * (Dyn.refP ν β * (chartB ρ β K)⁻¹) ≤
          N.eval (refA ν β) * (β * (4 + 1 * refA ν β) * (c * β ^ (-pExp ρ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP hBi hBi0 (by positivity)) hN0
      _ = N.eval (refA ν β) * (4 + 1 * refA ν β) * c * (β * β ^ (-pExp ρ)) := by ring
      _ ≤ η := by rw [e2]; exact h2

/-- `N(a)μ ≤ ηΔ` when `p < L`. -/
lemma ev_mu_delta {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hp : pExp ρ < ν⁻¹) (M₀ N : PosPoly)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ β in atTop, 0 ≤ refMu ν β ∧
      N.eval (refA ν β) * refMu ν β ≤ η * deltaScale M₀ ρ (refA ν β) β := by
  have hν := hνI Φ
  obtain ⟨Nc, βc, -, h1⟩ := final_mainsec Φ PF.canonCutsData
  have hκ : 0 < ν⁻¹ + 1 - pExp ρ := by linarith
  have hm0 : 0 < M₀.coeff 0 := M₀.pos_zero
  filter_upwards [ev_scales hν, eventually_ge_atTop βc, eventually_ge_atTop Φ.β₁,
    ev_poly hν (N.mul Nc) hκ (η := η * M₀.coeff 0) (by positivity)] with β ⟨s1, s2, s3, s4, s5, _⟩ q1 q2 q3
  obtain ⟨-, -, m1, m2, -⟩ := h1 β q2 q1
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 ≤ refA ν β := by linarith
  have hN0 := N.eval_nonneg ha0
  refine ⟨m1, ?_⟩
  rw [PosPoly.eval_mul] at q3
  have h3 : M₀.coeff 0 ≤ M₀.eval (refA ν β) := posPoly_coeff0_le_eval M₀ ha0
  have e2 : β ^ (-ν⁻¹) = β ^ (-(ν⁻¹ + 1 - pExp ρ)) * β ^ (1 - pExp ρ) := by rw [← Real.rpow_add hβ0]; congr 1; ring
  have h4 : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  unfold deltaScale
  calc N.eval (refA ν β) * refMu ν β ≤ N.eval (refA ν β) * (Nc.eval (refA ν β) * β ^ (-ν⁻¹)) :=
        mul_le_mul_of_nonneg_left m2 hN0
    _ = (N.eval (refA ν β) * Nc.eval (refA ν β) * β ^ (-(ν⁻¹ + 1 - pExp ρ))) * β ^ (1 - pExp ρ) := by rw [e2]; ring
    _ ≤ (η * M₀.coeff 0) * β ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right q3 h4.le
    _ = η * (M₀.coeff 0 * β ^ (1 - pExp ρ)) := by ring
    _ ≤ η * (M₀.eval (refA ν β) * β ^ (1 - pExp ρ)) := by gcongr

/-- `N(a)P⁻¹ ≤ ηΔ` when `p < 2`. -/
lemma ev_Pinv_delta {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hp : pExp ρ < 2) (M₀ N : PosPoly)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ β in atTop,
      N.eval (refA ν β) * (Dyn.refP ν β)⁻¹ ≤ η * deltaScale M₀ ρ (refA ν β) β := by
  have hκ : 0 < 2 - pExp ρ := by linarith
  have hm0 : 0 < M₀.coeff 0 := M₀.pos_zero
  filter_upwards [ev_scales hν, ev_poly hν N hκ (η := η * M₀.coeff 0) (by positivity)] with β ⟨s1, s2, s3, s4, s5, _⟩ q3
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 ≤ refA ν β := by linarith
  have hN0 := N.eval_nonneg ha0
  have h3 : M₀.coeff 0 ≤ M₀.eval (refA ν β) := posPoly_coeff0_le_eval M₀ ha0
  have e2 : β⁻¹ = β ^ (-(2 - pExp ρ)) * β ^ (1 - pExp ρ) := by
    rw [← Real.rpow_add hβ0, ← Real.rpow_neg_one]; congr 1; ring
  have h4 : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  unfold deltaScale
  calc N.eval (refA ν β) * (Dyn.refP ν β)⁻¹ ≤ N.eval (refA ν β) * β⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hβ0 s5) hN0
    _ = (N.eval (refA ν β) * β ^ (-(2 - pExp ρ))) * β ^ (1 - pExp ρ) := by rw [e2]; ring
    _ ≤ (η * M₀.coeff 0) * β ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right q3 h4.le
    _ = η * (M₀.coeff 0 * β ^ (1 - pExp ρ)) := by ring
    _ ≤ η * (M₀.eval (refA ν β) * β ^ (1 - pExp ρ)) := by gcongr

/-- **The chart speed**: `0 ≤ e ≤ 32a/B` and `0 ≤ ε ≤ 32a/B + 8μ` for `|h| ≤ 1`. -/
lemma ev_speed {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {Kminus Kplus : ℝ}
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) : ∀ᶠ β in atTop, ∀ y : ChartState, y.β = β → Kminus ≤ y.K → y.K ≤ Kplus →
      |y.h| ≤ 1 → 0 ≤ y.speedE ν ρ ∧ y.speedE ν ρ ≤ 32 * refA ν β * (y.B ρ)⁻¹ ∧ 0 ≤ y.eps ν ρ ∧
        y.eps ν ρ ≤ 32 * refA ν β * (y.B ρ)⁻¹ + 8 * refMu ν β := by
  have hν := hνI Φ
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1' : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hp0 : 0 ≤ pExp ρ := by linarith
  obtain ⟨Nc, βc, -, h1⟩ := final_mainsec Φ PF.canonCutsData
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Kminus ^ pExp ρ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact inv_pos.mpr (Real.rpow_pos_of_pos hKm _)
  filter_upwards [ev_scales hν, eventually_ge_atTop βc, eventually_ge_atTop Φ.β₁, ev_B hν hρ hKp 8,
    ev_poly hν ((PosPoly.const (2 * c) (by positivity)).mul Nc) (κ := ν⁻¹ - pExp ρ) (by linarith) (η := 1) one_pos,
    eventually_ge_atTop (Real.exp 1)]
    with β ⟨s1, s2, s3, s4, s5, _⟩ q1 q2 q3 q4 q5 y hyβ hK1 hK2 hh
  obtain ⟨-, -, m1, m2, -⟩ := h1 β q2 q1
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hK0 : 0 < y.K := lt_of_lt_of_le hKm hK1
  have eB : y.B ρ = chartB ρ β y.K := by unfold ChartState.B; rw [hyβ]
  have hB8 : 8 ≤ y.B ρ := by rw [eB]; exact (q3 y.K hK0 hK2).2
  have hB0 : 0 < y.B ρ := by linarith
  have hBu : y.B ρ ≤ c * β ^ pExp ρ := by
    rw [eB, hc]
    unfold chartB
    calc (β / ((ρ : ℝ) * y.K)) ^ pExp ρ ≤ (β / Kminus) ^ pExp ρ := by
          apply Real.rpow_le_rpow (by positivity) _ hp0
          exact div_le_div_of_nonneg_left hβ0.le hKm (hK1.trans (le_mul_of_one_le_left hK0.le hρ1'))
      _ = _ := by rw [Real.div_rpow hβ0.le hKm.le, div_eq_mul_inv, mul_comm]
  obtain ⟨w1, w2⟩ := V.calWdot_bounds q5
  have hA0 : 0 < y.A := Real.exp_pos _
  have hA8 : y.A ≤ 8 := by
    unfold ChartState.A
    have h3 := (abs_le.mp hh).2
    calc Real.exp (2 * y.h) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ ≤ 2.72 * 2.72 := mul_le_mul (by linarith [Real.exp_one_lt_d9]) (by linarith [Real.exp_one_lt_d9])
          (Real.exp_pos _).le (by norm_num)
      _ ≤ 8 := by norm_num
  have hsmall : pExp ρ * y.B ρ * refMu ν β ≤ refA ν β := by
    have h3 : pExp ρ * y.B ρ * refMu ν β ≤ 2 * (c * β ^ pExp ρ) * (Nc.eval (refA ν β) * β ^ (-ν⁻¹)) := by
      apply mul_le_mul _ m2 m1 (by positivity)
      exact mul_le_mul hp2 hBu hB0.le (by norm_num)
    rw [PosPoly.eval_mul, PosPoly.eval_const] at q4
    have e2 : β ^ (-(ν⁻¹ - pExp ρ)) = β ^ pExp ρ * β ^ (-ν⁻¹) := by rw [← Real.rpow_add hβ0]; congr 1; ring
    rw [e2] at q4
    have e3 : 2 * (c * β ^ pExp ρ) * (Nc.eval (refA ν β) * β ^ (-ν⁻¹)) =
        2 * c * Nc.eval (refA ν β) * (β ^ pExp ρ * β ^ (-ν⁻¹)) := by ring
    rw [e3] at h3
    linarith
  have hpB : 0 < pExp ρ * y.B ρ := by positivity
  have hpB2 : y.B ρ ≤ pExp ρ * y.B ρ := le_mul_of_one_le_left hB0.le hp1.le
  obtain ⟨e1, e2⟩ := chart_speed_bounds hA0 ha0 hpB m1 hsmall (by linarith) (by linarith : 2 * calWdot β ≤ pExp ρ * y.B ρ)
  have eS : y.speedE ν ρ = chartSpeed y.A (refA ν β) (pExp ρ * y.B ρ) (refMu ν β) (calWdot β) := by
    unfold ChartState.speedE ChartState.a ChartState.mu; rw [hyβ]
  rw [← eS] at e1 e2
  have he0 : 0 ≤ y.speedE ν ρ := le_trans (by positivity) e1
  have he1 : y.speedE ν ρ ≤ 32 * refA ν β * (y.B ρ)⁻¹ := by
    refine e2.trans ?_
    calc 4 * y.A * refA ν β / (pExp ρ * y.B ρ) ≤ 4 * y.A * refA ν β / y.B ρ :=
          div_le_div_of_nonneg_left (by positivity) hB0 hpB2
      _ = 4 * y.A * (refA ν β * (y.B ρ)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ 4 * 8 * (refA ν β * (y.B ρ)⁻¹) := by gcongr
      _ = _ := by ring
  have eE : y.eps ν ρ = y.speedE ν ρ + y.A * refMu ν β := by unfold ChartState.eps ChartState.mu; rw [hyβ]
  have hAμ : y.A * refMu ν β ≤ 8 * refMu ν β := mul_le_mul_of_nonneg_right hA8 m1
  have hAμ0 : 0 ≤ y.A * refMu ν β := mul_nonneg hA0.le m1
  exact ⟨he0, he1, by rw [eE]; linarith, by rw [eE]; linarith⟩

/-- The central eigenvalues: `|λ_amp| ≤ 3μ`, `|λ_s| ≤ a`. -/
lemma ev_central_eig {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    |(Φ.PF.five β hβ).eig .amp| ≤ 3 * refMu ν β ∧ |(Φ.PF.five β hβ).eig .weak| ≤ refA ν β := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  have hC := Φ.isNamed.named.central
  obtain ⟨C, n, β₁, -, h1⟩ := hC.eig
  filter_upwards [hC.asympA.eventually (gt_mem_nhds (show ν⁻¹ < 3 by linarith)), eventually_ge_atTop β₁,
    ev_mu hν one_pos, ev_scales hν] with β q1 q2 ⟨q3, _⟩ ⟨s1, s2, s3, _⟩ hβ
  obtain ⟨-, k1, k2, k3, k4, -⟩ := h1 β q2
  rw [Φ.isNamed.eig_eq β hβ, Φ.isNamed.eig_eq β hβ]
  constructor
  · rw [abs_of_pos k2]
    rw [div_lt_iff₀ q3] at q1
    exact q1.le
  · linarith

end ThermoBlowup.Datum
