import ThermoBlowup.TermHot

/-!
# Corollary `evo:terminal`: what holds for all large values of the parameter

Smallness and largeness facts for `β → ∞` at a fixed diffusivity `ν ∈ [1/2, 1]`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

section

variable {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
include hν

lemma ev_scales : ∀ᶠ β in atTop, 1 < β ∧ 10 ^ 6 ≤ Real.log β ∧ Real.log β ≤ Dyn.refA ν β ∧
    Dyn.refA ν β ≤ 3 * Real.log β ∧ β ≤ Dyn.refP ν β ∧
    |Dyn.refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 ∧
    |Dyn.refP ν β - β * Dyn.refA ν β| ≤ 4 * β ∧ Real.log (Dyn.refP ν β) ≤ Dyn.refA ν β := by
  obtain ⟨β₁, h1, h⟩ := scales_sharp
  filter_upwards [eventually_ge_atTop β₁] with β hβ
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h β hβ ν hν
  exact ⟨lt_of_lt_of_le h1 hβ, a3, a4, a5, a6, a1, a2, a7⟩

/-- `N(a)β^{-κ} → 0`. -/
lemma ev_poly (N : PosPoly) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ β in atTop, N.eval (Dyn.refA ν β) * β ^ (-κ) ≤ η := by
  have h1 := (N.tendsto_eval_three_log_mul_rpow_neg hκ).eventually (gt_mem_nhds hη)
  filter_upwards [h1, ev_scales hν] with β hβ ⟨b1, b2, b3, b4, _⟩
  refine le_trans ?_ hβ.le
  exact mul_le_mul_of_nonneg_right (N.eval_mono (by linarith) b4)
    (Real.rpow_nonneg (by linarith) _)

/-- `N(a)δ → 0`, `δ = N_δ(a)M₀(a)β^{1-p}`. -/
lemma ev_delta {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ Nδ N : PosPoly) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β in atTop, 0 ≤ hotDelta ν ρ M₀ Nδ β ∧
      N.eval (Dyn.refA ν β) * hotDelta ν ρ M₀ Nδ β ≤ η := by
  have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
  have hp : 0 < pExp ρ - 1 := by linarith [one_lt_pExp hρ1]
  filter_upwards [ev_poly hν (N.mul (Nδ.mul M₀)) hp hη, ev_scales hν] with β hβ ⟨b1, b2, b3, _⟩
  have ha0 : 0 ≤ Dyn.refA ν β := by linarith
  have e : 1 - pExp ρ = -(pExp ρ - 1) := by ring
  have hpow : 0 ≤ β ^ (-(pExp ρ - 1)) := Real.rpow_nonneg (by linarith) _
  constructor
  · unfold hotDelta deltaScale
    rw [e]
    exact mul_nonneg (Nδ.eval_nonneg ha0) (mul_nonneg (M₀.eval_nonneg ha0) hpow)
  · rw [PosPoly.eval_mul, PosPoly.eval_mul] at hβ
    unfold hotDelta deltaScale
    rw [e]
    linarith

/-- `C_*aδ²P^{-J}·β → 0` for `J ≥ 6`. -/
lemma ev_hotC {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ Nδ : PosPoly) {Cstar Jf η : ℝ} (hCs : 0 < Cstar)
    (hJ : 6 ≤ Jf) (hη : 0 < η) :
    ∀ᶠ β in atTop, 0 ≤ hotC ν ρ M₀ Nδ Cstar Jf β ∧ hotC ν ρ M₀ Nδ Cstar Jf β * β ≤ η := by
  filter_upwards [ev_poly hν (PosPoly.linear Cstar Cstar hCs hCs.le) (κ := 5) (by norm_num) hη,
    ev_delta hν hρ M₀ Nδ (PosPoly.const 1 one_pos) one_pos, ev_scales hν] with β h1 ⟨d0, d1⟩
    ⟨b1, b2, b3, b4, b5, _⟩
  rw [PosPoly.eval_const, one_mul] at d1
  rw [PosPoly.eval_linear] at h1
  have ha0 : 0 ≤ Dyn.refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hβ0 : 0 < β := by linarith
  have hd2 : hotDelta ν ρ M₀ Nδ β ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ d0 d1 2
    simpa using this
  have hPJ : Dyn.refP ν β ^ (-Jf) ≤ β ^ (-(5 : ℝ)) * β⁻¹ := by
    have h2 : Dyn.refP ν β ^ (-Jf) ≤ Dyn.refP ν β ^ (-(6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : Dyn.refP ν β ^ (-(6 : ℝ)) ≤ β ^ (-(6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hβ0 b5 (by norm_num)
    refine h2.trans (h3.trans (le_of_eq ?_))
    rw [← Real.rpow_neg_one, ← Real.rpow_add hβ0]; norm_num
  have hPJ0 : 0 ≤ Dyn.refP ν β ^ (-Jf) := Real.rpow_nonneg hP0.le _
  have hC : hotC ν ρ M₀ Nδ Cstar Jf β = Cstar * Dyn.refA ν β * hotDelta ν ρ M₀ Nδ β ^ 2 *
      Dyn.refP ν β ^ (-Jf) := rfl
  constructor
  · rw [hC]; positivity
  · rw [hC]
    have h4 : Cstar * Dyn.refA ν β * hotDelta ν ρ M₀ Nδ β ^ 2 ≤ Cstar * Dyn.refA ν β * 1 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    have h5 : Cstar * Dyn.refA ν β * hotDelta ν ρ M₀ Nδ β ^ 2 * Dyn.refP ν β ^ (-Jf) ≤
        Cstar * Dyn.refA ν β * 1 * (β ^ (-(5 : ℝ)) * β⁻¹) :=
      mul_le_mul h4 hPJ hPJ0 (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h5 hβ0.le
    have h7 : Cstar * Dyn.refA ν β * 1 * (β ^ (-(5 : ℝ)) * β⁻¹) * β =
        Cstar * Dyn.refA ν β * β ^ (-(5 : ℝ)) := by field_simp
    rw [h7] at h6
    have h8 : 0 ≤ Cstar * β ^ (-(5 : ℝ)) := by positivity
    linarith

/-- The hot cut lies in `[1, 2]`. -/
lemma ev_cut {k : ℝ} (hk : 1 ≤ k) :
    ∀ᶠ β in atTop, 1 ≤ cutPoint k (Dyn.refP ν β) ∧ cutPoint k (Dyn.refP ν β) ≤ 2 := by
  filter_upwards [ev_poly hν (PosPoly.linear 2 k two_pos (by linarith)) (κ := 1) one_pos one_pos,
    ev_scales hν] with β h1 ⟨b1, b2, b3, b4, b5, _, _, b8⟩
  have hc := innerC0_bounds
  have hβ0 : 0 < β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hlP : Real.log β ≤ Real.log (Dyn.refP ν β) := Real.log_le_log hβ0 b5
  unfold cutPoint
  constructor
  · have : 0 ≤ (k * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β := by
      apply div_nonneg _ hP0.le
      nlinarith [hc.2]
    linarith
  · rw [PosPoly.eval_linear, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hβ0] at h1
    have h2 : (k * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β ≤ 1 := by
      rw [div_le_one hP0]
      have := mul_le_mul_of_nonneg_left b8 (by linarith : (0 : ℝ) ≤ k)
      linarith [hc.1]
    linarith

/-- `log log β ≤ η log β`. -/
lemma ev_loglog {η : ℝ} (hη : 0 < η) : ∀ᶠ β in atTop, Real.log (Real.log β) ≤ η * Real.log β := by
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound hη
  filter_upwards [h1, ev_scales hν] with β h2 ⟨b1, b2, _⟩
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log β)] at h2
  exact (le_abs_self _).trans h2

/-- `2 log P ≤ 𝒲(β) + 2` and `𝒲(β) ≤ 2 log P`. -/
lemma ev_logP : ∀ᶠ β in atTop, 2 * Real.log (Dyn.refP ν β) ≤ calW β + 2 ∧
    calW β ≤ 2 * Real.log (Dyn.refP ν β) := by
  filter_upwards [ev_loglog hν (η := 1 / 100) (by norm_num), ev_scales hν] with β h1
    ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 < Real.log β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have h6 := abs_le.mp b6
  have h7 := abs_le.mp b7
  unfold calW
  constructor
  · -- `P ≤ β log β e`
    have h8 : Dyn.refP ν β ≤ β * Real.log β * Real.exp 1 := by
      have he : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h9 : Dyn.refA ν β + 4 ≤ 2.7 * Real.log β := by linarith [h6.2]
      have h10 : Dyn.refP ν β ≤ β * (Dyn.refA ν β + 4) := by linarith [h7.2]
      calc Dyn.refP ν β ≤ β * (2.7 * Real.log β) := h10.trans (mul_le_mul_of_nonneg_left h9 hβ0.le)
        _ = β * Real.log β * 2.7 := by ring
        _ ≤ β * Real.log β * Real.exp 1 := mul_le_mul_of_nonneg_left he.le (by positivity)
    have h9 := Real.log_le_log hP0 h8
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_mul hβ0.ne' hl0.ne',
      Real.log_exp] at h9
    linarith
  · have h8 : β * Real.log β ≤ Dyn.refP ν β := by
      have h9 : Real.log β ≤ Dyn.refA ν β - 4 := by linarith [h6.1]
      have h10 : β * (Dyn.refA ν β - 4) ≤ Dyn.refP ν β := by linarith [h7.1]
      exact (mul_le_mul_of_nonneg_left h9 hβ0.le).trans h10
    have h9 := Real.log_le_log (by positivity) h8
    rw [Real.log_mul hβ0.ne' hl0.ne'] at h9
    linarith

/-- `2 log P + c ≤ 3 log β`. -/
lemma ev_logP3 (c : ℝ) : ∀ᶠ β in atTop, 2 * Real.log (Dyn.refP ν β) + c ≤ 3 * Real.log β := by
  have h0 : ∀ᶠ β in atTop, 2 * (c + 2) ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ev_loglog hν (η := 1 / 4) (by norm_num), ev_logP hν, h0] with β h1 h2 h3
  have h4 := h2.1
  unfold calW at h4
  linarith

/-- `B` dominates every multiple of `log β`. -/
lemma ev_B {ρ : ℕ} (hρ : 2 ≤ ρ) {Kplus : ℝ} (hKp : 0 < Kplus) (M : ℝ) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → M * Real.log β ≤ chartB ρ β K ∧
      M ≤ chartB ρ β K := by
  have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hp : 0 < pExp ρ := by linarith
  -- `log β/β^p → 0`
  have h1 := (isLittleO_log_rpow_atTop hp).bound
    (c := (|M| + 1)⁻¹ * (((ρ : ℝ) * Kplus) ^ pExp ρ)⁻¹) (by positivity)
  filter_upwards [h1, ev_scales hν] with β h2 ⟨b1, b2, _⟩ K hK hKK
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 < Real.log β := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hl0, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hβ0 _)]
    at h2
  have hden : 0 < ((ρ : ℝ) * Kplus) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
  have h3 : (|M| + 1) * Real.log β ≤ β ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ := by
    rw [le_div_iff₀ hden]
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ (|M| + 1) * ((ρ : ℝ) * Kplus) ^ pExp ρ)
    have e : (|M| + 1) * ((ρ : ℝ) * Kplus) ^ pExp ρ *
        ((|M| + 1)⁻¹ * (((ρ : ℝ) * Kplus) ^ pExp ρ)⁻¹ * β ^ pExp ρ) = β ^ pExp ρ := by
      field_simp
    rw [e] at h4
    linarith
  have h4 : β ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ ≤ chartB ρ β K := by
    unfold chartB
    rw [← Real.div_rpow hβ0.le (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hp.le
    exact div_le_div_of_nonneg_left hβ0.le (by positivity) (mul_le_mul_of_nonneg_left hKK hρ0.le)
  have h5 : M * Real.log β ≤ (|M| + 1) * Real.log β :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hl0.le
  have h6 : M ≤ (|M| + 1) * Real.log β := by
    have : |M| + 1 ≤ (|M| + 1) * Real.log β :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith [le_abs_self M]
  exact ⟨h5.trans (h3.trans h4), h6.trans (h3.trans h4)⟩

end

end ThermoBlowup.Terminal
