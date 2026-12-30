/-
# Lemma `extcutv4:tails` for the constructed family

For every `N > 0` there is a fixed `K_N` such that, for all sufficiently large `β`, uniformly in
`ν ∈ [1/2, 1]`, the reaction potential `V_β = q_βf_β` of the assembled profile (extended by zero
below `c₀ - P`) satisfies `∫_{ℝ ∖ [-K_N log P, K_N log P]} V_β ≤ P^{-N}` and `∫_ℝ V_β ≤ 2`, and
`e^w ≤ P^{-N}` on `0 ≤ x ≤ x(-K_N log P)`.  The global coefficient bounds
`0 < E ≤ 25P²(1 + x)^{-2}`, `q_β ≥ 1/400` on `20 ≤ η ≤ η(2)`, `μ ≤ 1` and
`log P/2 ≤ a ≤ 3 log P` also hold.

The cold tail uses the cold suppression of `momv4:cold-tail`; the hot tail is computed in the
physical variable from the hot fuel decay `f ≤ Ae^{-P_b(x - R)/20}` on `[R, 2]` and the far
estimate on `[2, ∞)`.
-/
import ThermoBlowup.MomentsFourth

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

/-- Two maximizers of the temperature define the same scale `P`. -/
lemma asmP_congr {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ≥ 0) (h₂ : ξ₂ ≥ 0)
    (m₁ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁)
    (m₂ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₂) :
    asmP K K' β ν y ξ₁ = asmP K K' β ν y ξ₂ := by
  have h : asmW K K' β ν y ξ₁ = asmW K K' β ν y ξ₂ := le_antisymm (m₂ ξ₁ h₁) (m₁ ξ₂ h₂)
  unfold asmP; rw [h]

namespace AsmFacts

/-- `log log β + 7 ≤ log β`. -/
lemma loglog_le (F : AsmFacts K K' β ν y) : log (log β) + 7 ≤ log β := by
  have hl := F.hlog
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < log β / 16)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
  linarith

/-- `β ≤ P_b/2`. -/
lemma beta_le_Pb (F : AsmFacts K K' β ν y) : β ≤ Pstar y.2.2.2.1 / 2 := by
  have h := (abs_le.mp F.hPβ).1
  have ha := F.ha
  have hb := F.hβ
  nlinarith

/-- **The hot reaction mass from `x₀ ∈ [R, 2]`**: `∫_{x₀}^2 e^wf ≤ 120P_bAe^{-P_b(x₀ - R)/20}`. -/
lemma hot_mass_from (F : AsmFacts K K' β ν y) {x₀ : ℝ} (h1 : aR β y ≤ x₀) (h2 : x₀ ≤ 2) :
    ∫ ξ in x₀..2, asmR K K' β ν y ξ ≤
      120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
        exp (-(Pstar y.2.2.2.1 * (x₀ - aR β y) / 20)) := by
  have hP := F.Pb_pos
  have hA0 := F.hA.1
  set g : ℝ → ℝ := fun ξ =>
    6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hpt : ∀ ξ ∈ Ioc x₀ 2, ‖asmR K K' β ν y ξ‖ ≤ g ξ := by
    intro ξ hξ
    have hRξ : aR β y < ξ := by linarith [hξ.1]
    have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
    rw [Real.norm_eq_abs, abs_of_nonneg (F.R_nonneg (by linarith))]
    have hE := (F.hotE ξ hRξ.le).2
    have hf := F.hotf12 ξ ⟨hRξ, hξ.2⟩
    have hf0 := (F.fpos ξ (by linarith)).le
    have hE2 : 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ hξ1)
    unfold asmR
    calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
        ≤ (6 * Pstar y.2.2.2.1 ^ 2) *
          (hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) :=
          mul_le_mul (hE.trans hE2) hf hf0 (by positivity)
      _ = g ξ := by rw [hg]; ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) h2
    (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
  have hd : ∀ ξ, HasDerivAt (fun ξ => -(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1) *
      exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) (g ξ) ξ := by
    intro ξ
    have h1' : HasDerivAt (fun ξ => -(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))
        (-(Pstar y.2.2.2.1 / 20)) ξ := by
      have h := ((hasDerivAt_id ξ).const_mul (-(Pstar y.2.2.2.1 / 20))).add_const
        (Pstar y.2.2.2.1 * aR β y / 20)
      convert h using 1
      · funext x; simp only [id]; ring
      · ring
    refine ((h1'.exp).const_mul (-(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1))).congr_deriv ?_
    rw [hg]; ring
  have hgi : ∫ ξ in x₀..2, g ξ ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 * (x₀ - aR β y) / 20)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ)
      (hgc.intervalIntegrable _ _)]
    have h4 : 0 ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
        exp (-(Pstar y.2.2.2.1 * (2 - aR β y) / 20)) := by positivity
    linarith
  have := le_abs_self (∫ ξ in x₀..2, asmR K K' β ν y ξ)
  rw [Real.norm_eq_abs] at hb
  linarith

/-- **The hot tail beyond `x₀ ∈ [R, 2]`** in the inner variable:
`∫_{c₀+P(x₀-1)}^∞ q_βf_β ≤ (νP)⁻¹(120P_bAe^{-P_b(x₀ - R)/20} + 8P_b²Ae^{-P_b/25})`. -/
lemma hot_tail_from (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P) {x₀ : ℝ}
    (h1 : aR β y ≤ x₀) (h2 : x₀ ≤ 2) :
    ∫ η in Ioi (innerC0 + P * (x₀ - 1)), momQ K K' β ν y P η * momF K K' β ν y P η ≤
      1 / (ν * P) * (120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
          exp (-(Pstar y.2.2.2.1 * (x₀ - aR β y) / 20)) +
        8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25))) := by
  have hν0 : 0 < ν := by linarith [F.hν.1]
  rw [integral_Ioi_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP]
  have hx : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) *
      momF K K' β ν y P (innerC0 + P * (ξ - 1)) = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by
      rw [show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring,
        mul_div_cancel_left₀ _ hP.ne']; ring
    unfold momQ momF asmR; rw [e]; ring
  simp only [hx]
  rw [MeasureTheory.integral_const_mul]
  have hx0 : 0 ≤ x₀ := by linarith [F.hR1]
  have hII : IntervalIntegrable (asmR K K' β ν y) volume x₀ 2 := F.intervalIntegrable_R hx0 h2
  rw [← intervalIntegral.integral_interval_add_Ioi' hII F.far_integrable]
  have h3 := F.hot_mass_from h1 h2
  obtain ⟨-, h4⟩ := F.far_mass
  have e : P * (1 / (ν * P ^ 2) * ((∫ ξ in x₀..2, asmR K K' β ν y ξ) +
      ∫ ξ in Ioi 2, asmR K K' β ν y ξ)) = 1 / (ν * P) * ((∫ ξ in x₀..2, asmR K K' β ν y ξ) +
      ∫ ξ in Ioi 2, asmR K K' β ν y ξ) := by
    field_simp; try ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)

/-- **The cold tail up to `x₀ ∈ [0, 1]`** in the inner variable: if `e^wf ≤ M` on `[0, x₀]`, then
`∫_{c₀-P}^{c₀+P(x₀-1)} q_βf_β ≤ M/(νP)`. -/
lemma cold_tail_from (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P) {x₀ M : ℝ} (h0 : 0 ≤ x₀)
    (h1 : x₀ ≤ 1) (hM : ∀ ξ ∈ Icc 0 x₀, asmR K K' β ν y ξ ≤ M) :
    ∫ η in (innerC0 - P)..(innerC0 + P * (x₀ - 1)),
        momQ K K' β ν y P η * momF K K' β ν y P η ≤ M / (ν * P) := by
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hM0 : 0 ≤ M := (F.R_nonneg le_rfl).trans (hM 0 ⟨le_rfl, h0⟩)
  have hcv := integral_interval_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP
    innerC0 0 x₀
  have e0 : innerC0 + P * (0 - 1) = innerC0 - P := by ring
  rw [e0] at hcv
  have hxe : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) *
      momF K K' β ν y P (innerC0 + P * (ξ - 1)) = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by
      rw [show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring,
        mul_div_cancel_left₀ _ hP.ne']; ring
    unfold momQ momF asmR; rw [e]; ring
  simp only [hxe] at hcv
  rw [intervalIntegral.integral_const_mul] at hcv
  rw [hcv]
  have h2 : ∫ ξ in (0 : ℝ)..x₀, asmR K K' β ν y ξ ≤ ∫ ξ in (0 : ℝ)..x₀, M :=
    intervalIntegral.integral_mono_on h0 (F.intervalIntegrable_R le_rfl h0)
      intervalIntegrable_const (fun ξ hξ => hM ξ hξ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h3 : x₀ * M ≤ M := by nlinarith
  have e : P * (1 / (ν * P ^ 2) * ∫ ξ in (0 : ℝ)..x₀, asmR K K' β ν y ξ) =
      (∫ ξ in (0 : ℝ)..x₀, asmR K K' β ν y ξ) / (ν * P) := by
    field_simp; try ring
  rw [e]
  exact div_le_div_of_nonneg_right (h2.trans h3) (by positivity)

/-- **The temperature on the half-line**: `e^w ≤ 24P_b²(1 + ξ)⁻²`. -/
lemma E_global (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    exp (asmW K K' β ν y ξ) ≤ 24 * Pstar y.2.2.2.1 ^ 2 / (1 + ξ) ^ 2 := by
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hP2 : 0 ≤ Pstar y.2.2.2.1 ^ 2 := sq_nonneg _
  have hEw := exp_pos (asmW K K' β ν y ξ)
  rcases le_or_gt ξ (aEll β y) with hℓ | hℓ
  · -- the cold region
    obtain ⟨-, hw, -, -, hwθ⟩ := F.cold ξ ⟨hξ, hℓ⟩
    set q := coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) with hq
    have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
    have hq0 : 0 ≤ q := by rw [hq]; unfold coldQ; positivity
    have hb := F.hβ
    have hb7 : (10 : ℝ) ^ 7 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
      linarith [F.hbig]
    have hβq : 800 * β * q ≤ 1 := by
      have h1 : β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 hb.le
      have h2 : β * (10 ^ 4 / β ^ 6) ≤ 1 / 800 := by
        rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        have := pow_le_pow_left₀ (by norm_num) hb7 5
        norm_num at this ⊢; linarith
      linarith
    have hq3 : q ≤ 1 / 3 := by
      have h1 : (1 : ℝ) ≤ 800 * β := by linarith
      nlinarith
    have heθ : exp (cutZ β * y.2.2.2.2) = ν * Pstar y.2.2.2.1 ^ 2 * q := by
      rw [hq]; unfold coldQ; field_simp
    have h1 : exp (asmW K K' β ν y ξ) ≤ exp (cutZ β * y.2.2.2.2) * exp 1 := by
      rw [← exp_add, hw]; exact exp_le_exp.mpr (by linarith)
    have he : exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h2 : exp (asmW K K' β ν y ξ) ≤ Pstar y.2.2.2.1 ^ 2 := by
      rw [heθ] at h1
      have a1 : ν * Pstar y.2.2.2.1 ^ 2 ≤ 1 * Pstar y.2.2.2.1 ^ 2 :=
        mul_le_mul_of_nonneg_right hν1 hP2
      have a2 : ν * Pstar y.2.2.2.1 ^ 2 * q ≤ 1 * Pstar y.2.2.2.1 ^ 2 * (1 / 3) :=
        mul_le_mul a1 hq3 hq0 (by positivity)
      have a3 : ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 ≤ 1 * Pstar y.2.2.2.1 ^ 2 * (1 / 3) * 3 :=
        mul_le_mul a2 he (exp_pos _).le (by positivity)
      linarith
    have h3 : (1 + ξ) ^ 2 ≤ 4 := by
      have : ξ ≤ 1 := by linarith [F.hℓ1]
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul h2 h3 (sq_nonneg _) hP2
    linarith
  rcases le_or_gt ξ (aR β y) with hR | hR
  · -- the middle region
    have h1 := F.mid_E_le hℓ hR
    have h2 : exp (asmW K K' β ν y ξ) ≤ Pstar y.2.2.2.1 ^ 2 := by
      have : ν * Pstar y.2.2.2.1 ^ 2 ≤ 1 * Pstar y.2.2.2.1 ^ 2 :=
        mul_le_mul_of_nonneg_right hν1 hP2
      linarith
    have h3 : (1 + ξ) ^ 2 ≤ 9 := by
      have : ξ ≤ 2 := by linarith [F.hR2]
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul h2 h3 (sq_nonneg _) hP2
    linarith
  · -- the hot region
    have h1 := (F.hotE ξ hR.le).2
    have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
    calc exp (asmW K K' β ν y ξ) ≤ 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 := h1
      _ ≤ 24 * Pstar y.2.2.2.1 ^ 2 / (1 + ξ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : (1 + ξ) ^ 2 ≤ 4 * ξ ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 * Pstar y.2.2.2.1 ^ 2)
        nlinarith

/-- `β ≤ P ≤ β²` once `|P/P_b - 1| ≤ 10⁻⁵`. -/
lemma P_bounds (F : AsmFacts K K' β ν y) {P : ℝ} (h1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P)
    (h2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1) : β ≤ P ∧ P ≤ β ^ 2 := by
  have hb := F.hβ
  have hβPb := F.beta_le_Pb
  have hPb := F.Pb_pos
  constructor
  · linarith
  · have hZ := F.Z_ge
    have hZ7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hbig := F.hbig
    have haZ := F.a_le_half_Z
    have hPβ := (abs_le.mp F.hPβ).2
    have ha := F.ha
    have h3 : y.2.2.2.1 + 5 ≤ β / 2 := by linarith
    have h4 : Pstar y.2.2.2.1 ≤ β * y.2.2.2.1 + 4 * β := by linarith
    have hba : 0 ≤ β * y.2.2.2.1 := mul_nonneg hb.le (by linarith)
    have h5 : P ≤ 2 * (β * (y.2.2.2.1 + 5)) := by
      have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10 ^ 5)
      nlinarith
    have h6 : β * (y.2.2.2.1 + 5) ≤ β * (β / 2) := mul_le_mul_of_nonneg_left h3 hb.le
    have e : 2 * (β * (β / 2)) = β ^ 2 := by ring
    linarith

end AsmFacts

set_option maxHeartbeats 4000000 in
/-- **Lemma `extcutv4:tails`, the tails** (equations `extcutv4:mass-tail`,
`extcutv4:cold-suppression`): for every `N > 0` there is a fixed `K_N > 0` such that, for all
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero, with
`J = [-K_N log P, K_N log P] ⊆ (c₀ - P, ∞)`:
`∫_{c₀-P}^{-K_N log P} V_β + ∫_{K_N log P}^∞ V_β ≤ P^{-N}`, `∫_{c₀-P}^∞ V_β ≤ 2` and
`e^w ≤ P^{-N}` on `0 ≤ x ≤ x(-K_N log P)`.  One may take `K_N = max(K_B, 0) + 21N + 60` with `K_B`
from `momv4:cold-tail` for `B = N/2 + 1`. -/
theorem ext_tails (hF : ColdFamily K K') {N : ℝ} (hN : 0 < N) :
    ∃ KN : ℝ, 0 < KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        innerC0 - asmP K K' β ν y ξm < -(KN * log (asmP K K' β ν y ξm)) ∧
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * log (asmP K K' β ν y ξm))),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
          (∫ η in Ioi (KN * log (asmP K K' β ν y ξm)),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
          asmP K K' β ν y ξm ^ (-N) ∧
        (∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
          2 ∧
        ∀ ξ ∈ Icc 0 (1 + (-(KN * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
          exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-N) := by
  obtain ⟨KB, β₁, hCT⟩ := mom_cold_tail hF (B := N / 2 + 1) (by positivity)
  obtain ⟨β₂, hM⟩ := mom_mass hF 1 one_pos
  obtain ⟨β₃, hS⟩ := asm_scale hF
  obtain ⟨KN, hKN⟩ : ∃ KN, KN = max KB 0 + 21 * N + 60 := ⟨_, rfl⟩
  have hKN0 : 0 < KN := by have := le_max_right KB 0; rw [hKN]; linarith
  have hKNB : KB + 60 ≤ KN := by have := le_max_left KB 0; rw [hKN]; linarith
  have hKNN : 21 * N + 60 ≤ KN := by have := le_max_right KB 0; rw [hKN]; linarith
  -- the eventual size conditions
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (192 * 2 ^ (N + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hX : ∀ᶠ x in atTop, x ^ (N + 1) * exp (-(1 / 25) * x) ≤ c :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N + 1) (1 / 25) (by norm_num)).eventually
      (Iic_mem_nhds hc0)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hX
  have hev : ∀ᶠ β in atTop, (2 * KN + 10) * log β + 10 ≤ β := by
    have h := Real.isLittleO_log_id_atTop.bound
      (by positivity : (0 : ℝ) < 1 / (2 * (2 * KN + 10)))
    filter_upwards [h, eventually_ge_atTop (20 : ℝ)] with β hβ hβ20
    have hl : 0 ≤ log β := log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, id, abs_of_pos (by linarith)] at hβ
    have h2 : (2 * KN + 10) * log β ≤ (2 * KN + 10) * (1 / (2 * (2 * KN + 10)) * β) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have e : (2 * KN + 10) * (1 / (2 * (2 * KN + 10)) * β) = β / 2 := by field_simp
    linarith
  obtain ⟨β₄, hβ₄⟩ := eventually_atTop.mp hev
  refine ⟨KN, hKN0, max (max β₁ β₂) (max β₃ (max X₀ β₄)), fun β hβ ν hν y hy hG => ?_⟩
  have hβ1' : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2' : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3' : β₃ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hX₀' : X₀ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hβ4' : β₄ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := hS β hβ3' ν hν y hy hG
  obtain ⟨ξ1, hξ1, hmax1, hct⟩ := hCT β hβ1' ν hν y hy hG
  obtain ⟨ξ2, hξ2, hmax2, hmass⟩ := hM β hβ2' ν hν y hy hG
  rw [asmP_congr hξ1 hξm hmax1 hmax] at hct
  rw [asmP_congr hξ2 hξm hmax2 hmax] at hmass
  have hsize := hβ₄ β hβ4'
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  clear_value P
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hb := F.hβ
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have hρ' := abs_le.mp hρ
  have ht := F.t_small
  have hcc := innerC0_bounds
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  obtain ⟨hβP, hPβ2⟩ := F.P_bounds hPP1 hPP2
  have hlogβ := F.hlog
  have hZ6 : cutZ β = 6 * log β := rfl
  have hβPb := F.beta_le_Pb
  have hlogP1 : log β ≤ log P := log_le_log hb hβP
  have hlogP2 : log P ≤ 2 * log β := by
    have := log_le_log hP hPβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hL : 10 ^ 6 ≤ log P := by linarith
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ log P := by linarith
    by_contra hcon; push Not at hcon
    have := Real.log_lt_log hP hcon
    rw [Real.log_one] at this; linarith
  -- `K_N log P + 10 ≤ P`
  have hKLP : KN * log P + 10 ≤ P := by
    have h1 := mul_le_mul_of_nonneg_left hlogP2 hKN0.le
    have h2 : 0 ≤ 10 * log β := by linarith
    nlinarith
  have hKL60 : 60 * log P ≤ KN * log P :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨by linarith [hcc.2], ?_⟩
  -- the cold endpoint `x_c = x(-K_N log P)`
  obtain ⟨xc, hxc⟩ : ∃ xc, xc = 1 + (-(KN * log P) - innerC0) / P := ⟨_, rfl⟩
  have hxc0 : 0 ≤ xc := by
    have : -1 ≤ (-(KN * log P) - innerC0) / P := by rw [le_div_iff₀ hP]; linarith [hcc.2]
    rw [hxc]; linarith
  have hxc1 : xc ≤ 1 := by
    have : (-(KN * log P) - innerC0) / P ≤ 0 := by
      rw [div_le_iff₀ hP]; linarith [hcc.1]
    rw [hxc]; linarith
  have hxcB : xc ≤ 1 - KB * log P / P := by
    have h1 := mul_le_mul_of_nonneg_right hKNB (by linarith : (0 : ℝ) ≤ log P)
    have : (-(KN * log P) - innerC0) / P ≤ -(KB * log P) / P :=
      div_le_div_of_nonneg_right (by linarith [hcc.1]) hP.le
    rw [neg_div] at this
    rw [hxc]; linarith
  have exc : innerC0 + P * (xc - 1) = -(KN * log P) := by
    rw [hxc, show 1 + (-(KN * log P) - innerC0) / P - 1 = (-(KN * log P) - innerC0) / P by ring,
      mul_div_cancel₀ _ hP.ne']; ring
  -- the cold pointwise bounds
  have hsq : (P ^ (-(N / 2 + 1))) ^ 2 = P ^ (-(N + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]; congr 1; push_cast; ring
  have hcold_pt : ∀ ξ ∈ Icc 0 xc, exp (asmW K K' β ν y ξ) ≤ P ^ (-(N + 2)) ∧
      asmR K K' β ν y ξ ≤ ν * P ^ (-(N + 2)) := by
    intro ξ hξ
    have hξ' : ξ ∈ Icc 0 (1 - KB * log P / P) := ⟨hξ.1, hξ.2.trans hxcB⟩
    have h := hct ξ hξ'
    have hr0 := Real.rpow_nonneg hP.le (-(N / 2 + 1))
    have hs1 : √(exp (asmW K K' β ν y ξ)) ≤ P ^ (-(N / 2 + 1)) := by
      have := Real.sqrt_nonneg (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ); linarith
    have hs2 : √(1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ) ≤ P ^ (-(N / 2 + 1)) := by
      have := Real.sqrt_nonneg (exp (asmW K K' β ν y ξ)); linarith
    have hE := (Real.sqrt_le_left hr0).mp hs1
    have hR := (Real.sqrt_le_left hr0).mp hs2
    rw [hsq] at hE hR
    refine ⟨hE, ?_⟩
    have e : asmR K K' β ν y ξ = ν * (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ) := by
      unfold asmR; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hR hν0.le
  have hNN : P ^ (-(N + 2)) ≤ P ^ (-N) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hu0 : 0 < P ^ (-N) := Real.rpow_pos_of_pos hP _
  have hu2 : P ^ (-(N + 2)) = P ^ (-N) / P ^ 2 := by
    rw [show -(N + 2) = -N + -2 by ring, Real.rpow_add hP, Real.rpow_neg hP.le (2 : ℝ),
      Real.rpow_two, div_eq_mul_inv]
  -- the cold tail
  have hcold := F.cold_tail_from hP hxc0 hxc1 (M := ν * P ^ (-(N + 2)))
    (fun ξ hξ => (hcold_pt ξ hξ).2)
  rw [exc] at hcold
  have hcold' : ν * P ^ (-(N + 2)) / (ν * P) ≤ P ^ (-N) / 3 := by
    rw [hu2, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : ν * (P ^ (-N) / P ^ 2) * 3 = ν * P ^ (-N) * (3 / P ^ 2) := by ring
    rw [e]
    have h3 : 3 / P ^ 2 ≤ P := by
      have hP7 : (10 : ℝ) ^ 7 ≤ P := by linarith
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ν * P ^ (-N))
    linarith
  -- the hot endpoint `x_h = x(K_N log P)`
  obtain ⟨xh, hxh⟩ : ∃ xh, xh = 1 + (KN * log P - innerC0) / P := ⟨_, rfl⟩
  have exh : innerC0 + P * (xh - 1) = KN * log P := by
    rw [hxh, show 1 + (KN * log P - innerC0) / P - 1 = (KN * log P - innerC0) / P by ring,
      mul_div_cancel₀ _ hP.ne']; ring
  have hxh2 : xh ≤ 2 := by
    have : (KN * log P - innerC0) / P ≤ 1 := by rw [div_le_iff₀ hP]; linarith [hcc.1]
    rw [hxh]; linarith
  have hR' : Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β - innerC0 := by
    have := F.hηR; linarith
  obtain ⟨T, hT⟩ : ∃ T, T = KN * log P - innerC0 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; linarith [hcc.2]
  have hT1 : (1 - 1 / 10 ^ 5) * T ≤ Pstar y.2.2.2.1 * T / P := by
    rw [le_div_iff₀ hP]
    have h1 := mul_le_mul_of_nonneg_left hPP2 hT0
    have h2 : 0 ≤ T * Pstar y.2.2.2.1 := mul_nonneg hT0 hPb.le
    nlinarith
  have e3 : Pstar y.2.2.2.1 * (xh - aR β y) = Pstar y.2.2.2.1 * T / P - (cutZ β - innerC0) := by
    have : Pstar y.2.2.2.1 * (xh - aR β y) =
        Pstar y.2.2.2.1 * ((KN * log P - innerC0) / P) - Pstar y.2.2.2.1 * (aR β y - 1) := by
      rw [hxh]; ring
    rw [this, hR', hT, mul_div_assoc]
  have hkey : 20 * ((N + 2) * log P) ≤ Pstar y.2.2.2.1 * (xh - aR β y) := by
    rw [e3]
    have hKNL := mul_le_mul_of_nonneg_right hKNN (by linarith : (0 : ℝ) ≤ log P)
    have hNL : 0 ≤ N * log P := mul_nonneg hN.le (by linarith)
    have hT2 : KN * log P - 1 ≤ T := by rw [hT]; linarith [hcc.2]
    have hZ : cutZ β ≤ 6 * log P := by rw [hZ6]; linarith
    linarith [hcc.1]
  have hxhR : aR β y ≤ xh := by
    by_contra hcon; push Not at hcon
    have := mul_lt_mul_of_pos_left (sub_neg.mpr hcon) hPb
    rw [mul_zero] at this
    have : 0 ≤ 20 * ((N + 2) * log P) := by
      have : 0 ≤ (N + 2) * log P := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hhot := F.hot_tail_from hP hxhR hxh2
  rw [exh] at hhot
  -- bounding the hot tail
  set A := hotA β y.1 y.2.1 with hAdef
  have hA0 : 0 < A := F.hA.1
  have hA1 : A ≤ 1 := by
    have h := F.hA.2
    have : 6 / β ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hb7 3
      norm_num at this ⊢; linarith
    linarith
  have hPbP : Pstar y.2.2.2.1 ≤ 2 * P := by linarith
  have hνP : 1 / (ν * P) ≤ 2 / P := by
    rw [div_le_div_iff₀ (by positivity) hP]; nlinarith [F.hν.1]
  have hexp1 : exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) ≤ P ^ (-(N + 2)) := by
    rw [Real.rpow_def_of_pos hP]
    exact exp_le_exp.mpr (by linarith)
  have hT1' : 120 * Pstar y.2.2.2.1 * A * exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) ≤
      120 * (2 * P) * 1 * P ^ (-(N + 2)) := by
    have a1 : 120 * Pstar y.2.2.2.1 * A ≤ 120 * (2 * P) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPbP (by norm_num)) hA1 hA0.le (by positivity)
    exact mul_le_mul a1 hexp1 (exp_pos _).le (by positivity)
  have hT2' : 8 * Pstar y.2.2.2.1 ^ 2 * A * exp (-(Pstar y.2.2.2.1 / 25)) ≤
      8 * (2 * P) ^ 2 * 1 * exp (-(Pstar y.2.2.2.1 / 25)) := by
    have a1 : 8 * Pstar y.2.2.2.1 ^ 2 * A ≤ 8 * (2 * P) ^ 2 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPb.le hPbP 2) (by norm_num))
        hA1 hA0.le (by positivity)
    exact mul_le_mul_of_nonneg_right a1 (exp_pos _).le
  -- the far factor `192P^{N+1}e^{-P_b/25} ≤ 1`
  have hfar : 192 * P * exp (-(Pstar y.2.2.2.1 / 25)) ≤ P ^ (-N) := by
    have hXb := hX₀ (Pstar y.2.2.2.1) (by linarith)
    have e1 : exp (-(1 / 25) * Pstar y.2.2.2.1) = exp (-(Pstar y.2.2.2.1 / 25)) := by
      congr 1; ring
    rw [e1] at hXb
    have hPN1 : P ^ (N + 1) ≤ 2 ^ (N + 1) * Pstar y.2.2.2.1 ^ (N + 1) := by
      rw [← Real.mul_rpow (by norm_num) hPb.le]
      exact Real.rpow_le_rpow hP.le (by linarith) (by linarith)
    have hc' : 192 * 2 ^ (N + 1) * c = 1 := by rw [hc]; field_simp
    have h2 : 192 * (P ^ (N + 1) * exp (-(Pstar y.2.2.2.1 / 25))) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_right hPN1 (exp_pos (-(Pstar y.2.2.2.1 / 25))).le
      have h4 : 2 ^ (N + 1) * Pstar y.2.2.2.1 ^ (N + 1) * exp (-(Pstar y.2.2.2.1 / 25)) ≤
          2 ^ (N + 1) * c := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hXb (by positivity)
      nlinarith
    have e2 : P ^ (N + 1) = P ^ N * P := by rw [Real.rpow_add hP, Real.rpow_one]
    rw [e2] at h2
    have hPN : 0 < P ^ N := Real.rpow_pos_of_pos hP N
    rw [Real.rpow_neg hP.le, ← one_div, le_div_iff₀ hPN]
    nlinarith
  have hhot' : 1 / (ν * P) * (120 * Pstar y.2.2.2.1 * A *
      exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) +
      8 * Pstar y.2.2.2.1 ^ 2 * A * exp (-(Pstar y.2.2.2.1 / 25))) ≤ 2 * (P ^ (-N) / 3) := by
    have hS0 : 0 ≤ 120 * Pstar y.2.2.2.1 * A * exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) +
        8 * Pstar y.2.2.2.1 ^ 2 * A * exp (-(Pstar y.2.2.2.1 / 25)) := by positivity
    have h1 := mul_le_mul hνP (add_le_add hT1' hT2') hS0 (by positivity)
    have e : 2 / P * (120 * (2 * P) * 1 * P ^ (-(N + 2)) +
        8 * (2 * P) ^ 2 * 1 * exp (-(Pstar y.2.2.2.1 / 25))) =
        480 * P ^ (-(N + 2)) + 64 * P * exp (-(Pstar y.2.2.2.1 / 25)) := by
      field_simp; ring
    rw [e] at h1
    have h2 : 480 * P ^ (-(N + 2)) ≤ P ^ (-N) / 3 := by
      rw [hu2]
      have hP7 : (10 : ℝ) ^ 7 ≤ P := by linarith
      have hP2 : 1440 ≤ P ^ 2 := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hP2 hu0.le
      nlinarith
    have h3 : 64 * P * exp (-(Pstar y.2.2.2.1 / 25)) ≤ P ^ (-N) / 3 := by
      have := hfar; nlinarith [exp_pos (-(Pstar y.2.2.2.1 / 25))]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith [(abs_le.mp hmass).2]
  · intro ξ hξ
    have hξ' : ξ ∈ Icc 0 xc := by rw [hxc]; exact hξ
    exact (hcold_pt ξ hξ').1.trans hNN

set_option maxHeartbeats 4000000 in
/-- **Lemma `extcutv4:tails`, the global coefficient bounds** (equation
`extcutv4:global-coefficients`): for all sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at
the matching zero, `0 < E(ξ) ≤ 25P²(1 + ξ)⁻²` on `[0, ∞)`, `q_β ≥ 1/400` for `20 ≤ η ≤ η(2)`,
`μ ≤ 1` and `log P/2 ≤ a ≤ 3 log P`. -/
theorem ext_coefficients (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        (∀ ξ ≥ 0, 0 < exp (asmW K K' β ν y ξ) ∧
          exp (asmW K K' β ν y ξ) ≤ 25 * asmP K K' β ν y ξm ^ 2 / (1 + ξ) ^ 2) ∧
        (∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → ξ ≤ 2 →
          1 / 400 ≤ exp (asmW K K' β ν y ξ) / (ν * asmP K K' β ν y ξm ^ 2)) ∧
        mMu K ν y.2.2.2.1 y.2.2.1 ≤ 1 ∧
        log (asmP K K' β ν y ξm) / 2 ≤ y.2.2.2.1 ∧
        y.2.2.2.1 ≤ 3 * log (asmP K K' β ν y ξm) := by
  obtain ⟨β₁, hS⟩ := asm_scale hF
  obtain ⟨β₂, hH⟩ := assembled_hot_hyp hF
  obtain ⟨β₃, hμ⟩ := assembled_mu hF
  refine ⟨max β₁ (max β₂ β₃), fun β hβ ν hν y hy hG => ?_⟩
  have hβ1' : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ2' : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ3' : β₃ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := hS β hβ1' ν hν y hy hG
  obtain ⟨ξ2, hξ2, hmax2, -, hH3a, -⟩ := hH β hβ2' ν hν y hy hG
  rw [asmP_congr hξ2 hξm hmax2 hmax] at hH3a
  have hmu := hμ β hβ3' ν hν y hy
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  clear_value P
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hb := F.hβ
  have hρ' := abs_le.mp hρ
  have ht := F.t_small
  have hcc := innerC0_bounds
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  obtain ⟨hβP, hPβ2⟩ := F.P_bounds hPP1 hPP2
  have hlogP2 : log P ≤ 2 * log β := by
    have := log_le_log hP hPβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogP1 : log β ≤ log P := log_le_log hb hβP
  refine ⟨fun ξ hξ => ⟨exp_pos _, ?_⟩, fun ξ h1 h2 => ?_, ?_, ?_, ?_⟩
  · -- the temperature
    have h := F.E_global hξ
    have h24 : 24 * Pstar y.2.2.2.1 ^ 2 ≤ 25 * P ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (by norm_num) hPb.le) hPP1 2
      rw [mul_pow] at this
      nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
    exact h.trans (div_le_div_of_nonneg_right h24 (sq_nonneg _))
  · -- the hot lower bound
    have hH := hH3a ξ h1 h2
    have hξ1 : 1 ≤ ξ := by
      by_contra hcon; push Not at hcon
      nlinarith [hcc.2]
    have hf := F.fpos ξ (by linarith)
    have hq0 : 0 ≤ exp (asmW K K' β ν y ξ) / (ν * P ^ 2) := by positivity
    have : exp (asmW K K' β ν y ξ) / (ν * P ^ 2) * (1 - asmF K K' β ν y ξ) ≤
        exp (asmW K K' β ν y ξ) / (ν * P ^ 2) :=
      mul_le_of_le_one_right hq0 (by linarith)
    linarith
  · -- `μ ≤ 1`
    have ha := F.ha
    have hν1 := F.hν
    set a := y.2.2.2.1 with hadef
    have ha0 : 0 < a := by linarith
    have hX := (abs_le.mp hmu).2
    have hsq : √(2 * a / (π * ν)) ≤ a := by
      rw [Real.sqrt_le_left ha0.le, div_le_iff₀ (by positivity)]
      have hπ := Real.pi_gt_three
      have h1 : 3 / 2 ≤ π * ν := by nlinarith [hν1.1]
      have h2 : a * (3 / 2) ≤ a * (π * ν) := mul_le_mul_of_nonneg_left h1 ha0.le
      nlinarith
    have hexp : exp (-(a / (2 * ν))) ≤ exp (-(a / 2)) := by
      apply exp_le_exp.mpr
      have : a / 2 ≤ a / (2 * ν) :=
        div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith [hν1.2])
      linarith
    have hXle : a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) ≤ a * a * exp (-(a / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq ha0.le) hexp (exp_pos _).le (by positivity)
    have h48 : a * a * exp (-(a / 2)) ≤ 48 / a := by
      have h3 := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) 3
      have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf] at h3
      have he : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add]; simp
      rw [le_div_iff₀ ha0]
      have h4 : a ^ 3 ≤ 48 * exp (a / 2) := by
        have e : (a / 2) ^ 3 / 6 = a ^ 3 / 48 := by ring
        rw [e] at h3; linarith
      have h5 : a * a * exp (-(a / 2)) * a = a ^ 3 * exp (-(a / 2)) := by ring
      rw [h5]
      calc a ^ 3 * exp (-(a / 2)) ≤ 48 * exp (a / 2) * exp (-(a / 2)) :=
            mul_le_mul_of_nonneg_right h4 (exp_pos _).le
        _ = 48 := by rw [mul_assoc, he, mul_one]
    have h5a : 5 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    have hX0 : 0 ≤ a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) := by positivity
    have h6 : 5 / a * (a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))) ≤
        a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) := mul_le_of_le_one_left hX0 h5a
    have h7 : 48 / a ≤ 1 / 1000 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  · -- `log P/2 ≤ a`
    have h1 := (abs_le.mp F.haβ).1
    have h2 := F.loglog_le
    linarith
  · -- `a ≤ 3 log P`
    have h1 := F.a_le_half_Z
    have hZ6 : cutZ β = 6 * log β := rfl
    linarith

end ThermoBlowup
