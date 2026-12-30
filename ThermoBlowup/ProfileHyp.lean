/-
# The profile hypotheses (H1)–(H4) of the direct argument for the constructed family
(Assumption `directv4:hyp:H`, verified in Corollary `directv4:actual`)

With `P = (2e^{max w}/ν)^{1/2}`, `L = 1/ν`, `m(ξ) = e^{-aξ²/2}`, `η = c₀ + P(ξ - 1)`,
`Z = M log P`, `ξ₋ = ξ(-Z)`, for every fixed `M ≥ 10`, for all large `β`, uniformly in
`ν ∈ [1/2, 1]`, at the matching zero:

* (H1) `e^{a/3} ≤ P ≤ e^a`; `P^{-L}/10⁵ ≤ μ ≤ 10⁵a⁶P^{-L}`; `1/120 ≤ Pm(1) ≤ 120a²`;
  `0 < f ≤ f(0) = βν ≤ P` on `[0, ξ₋]` (the flux `e^{-aξ²/(2ν)}f'` decreases from `0`, since
  `E ≤ CP^{2-M} ≤ μ` there);
* (H2) `|q_β - q| + |f_β - ϑ| ≤ Ca⁶(1 + |η|)/P` on `|η| ≤ M log P` (`ext_bridge`);
* (H3) `assemblev3:H3a`–`assemblev3:H3d` (`assembled_hot_hyp`);
* (H4) `E ≤ CP²e^{-Z}` on `[0, ξ₋]` (`ext_explicit_tails`).
-/
import ThermoBlowup.RelBridge
import ThermoBlowup.ExtExplicit
import ThermoBlowup.ExtTails
import ThermoBlowup.AssemblyHot
import ThermoBlowup.FastTransfer

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `log x ≤ x/4` for `x ≥ 32`. -/
lemma log_le_quarter {x : ℝ} (hx : 32 ≤ x) : log x ≤ x / 4 := by
  have hx0 : 0 < x := by linarith
  rw [← Real.exp_le_exp, Real.exp_log hx0]
  have h := Real.pow_div_factorial_le_exp (x := x / 4) (by positivity) 2
  norm_num [Nat.factorial] at h
  nlinarith

/-- For `x > 0` and `1 ≤ L ≤ 2`: `min(1, x²) ≤ x^L ≤ max(x, x²)`. -/
lemma rpow_L_bounds {x L : ℝ} (hx : 0 < x) (hL1 : 1 ≤ L) (hL2 : L ≤ 2) :
    min 1 (x ^ 2) ≤ x ^ L ∧ x ^ L ≤ max x (x ^ 2) := by
  rcases le_total 1 x with h1 | h1
  · have a1 : x ^ (1 : ℝ) ≤ x ^ L := Real.rpow_le_rpow_of_exponent_le h1 hL1
    have a2 : x ^ L ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hL2
    rw [Real.rpow_one] at a1
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at a2
    exact ⟨(min_le_left _ _).trans (h1.trans a1), a2.trans (le_max_right _ _)⟩
  · have a1 : x ^ (2 : ℝ) ≤ x ^ L := Real.rpow_le_rpow_of_exponent_ge hx h1 hL2
    have a2 : x ^ L ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx h1 hL1
    rw [Real.rpow_one] at a2
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at a1
    exact ⟨(min_le_right _ _).trans a1, a2.trans (le_max_left _ _)⟩

set_option maxHeartbeats 16000000 in
/-- **(H1), the scales**: `e^{a/3} ≤ P ≤ e^a`, `1/120 ≤ Pm(1) ≤ 120a²`,
`P^{-L}/10⁵ ≤ μ ≤ 10⁵a⁶P^{-L}`. -/
theorem profile_H1_scales (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        exp (y.2.2.2.1 / 3) ≤ asmP K K' β ν y ξm ∧ asmP K K' β ν y ξm ≤ exp y.2.2.2.1 ∧
        1 / 120 ≤ asmP K K' β ν y ξm * exp (-(y.2.2.2.1 / 2)) ∧
        asmP K K' β ν y ξm * exp (-(y.2.2.2.1 / 2)) ≤ 120 * y.2.2.2.1 ^ 2 ∧
        asmP K K' β ν y ξm ^ (-(1 / ν)) / 10 ^ 5 ≤ mMu K ν y.2.2.2.1 y.2.2.1 ∧
        mMu K ν y.2.2.2.1 y.2.2.1 ≤ 10 ^ 5 * y.2.2.2.1 ^ 6 * asmP K K' β ν y ξm ^ (-(1 / ν)) ∧
        100 ≤ y.2.2.2.1 ∧ 1000 ≤ asmP K K' β ν y ξm ∧
        β * y.2.2.2.1 / 2 ≤ asmP K K' β ν y ξm ∧ 0 < β := by
  obtain ⟨βS, hS⟩ := assembled_scales hF
  obtain ⟨βH, hH⟩ := assembled_hot_hyp hF
  obtain ⟨βM, hM⟩ := assembled_mu hF
  obtain ⟨βC, hC⟩ := ext_coefficients hF
  obtain ⟨βI, hI⟩ := input_facts hF
  refine ⟨max (max βS βH) (max (max βM βC) βI), fun β hβ ν hν y hy hG => ?_⟩
  have hm1 := le_max_left (max βS βH) (max (max βM βC) βI)
  have hm2 := le_max_right (max βS βH) (max (max βM βC) βI)
  have hβS : βS ≤ β := le_trans (le_trans (le_max_left _ _) hm1) hβ
  have hβH : βH ≤ β := le_trans (le_trans (le_max_right _ _) hm1) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨hsc1, hsc2, ξm, hξm, hmax, -⟩ := hS β hβS ν hν y hy hG
  obtain ⟨ξ₁, hξ₁, hmax₁, ⟨hPb0, hP1, hP2⟩, -⟩ := hH β hβH ν hν y hy hG
  obtain ⟨ξ₂, hξ₂, hmax₂, -, -, -, -, hac3⟩ := hC β hβC ν hν y hy hG
  have hmu := hM β hβM ν hν y hy
  have I := hI β hβI ν hν
  have S := I.S
  have eP1 := asmP_congr hξm hξ₁ hmax hmax₁
  have eP2 := asmP_congr hξm hξ₂ hmax hmax₂
  rw [← eP1] at hP1 hP2
  rw [← eP2] at hac3
  refine ⟨ξm, hξm, hmax, ?_⟩
  set a := y.2.2.2.1 with ha
  set P := asmP K K' β ν y ξm with hPdef
  set Pb := Pstar a with hPbdef
  have hb := S.β_pos
  have hb1 := S.hβ
  set ℓ := log β with hℓdef
  have hℓ := S.hlog
  have hℓ0 : 0 < ℓ := by linarith
  have hLL : log ℓ ≤ ℓ / 4 := log_le_quarter (by linarith)
  have hLL0 : 0 ≤ log ℓ := Real.log_nonneg (by linarith)
  have hsc1' := abs_le.mp hsc1
  have hsc2' := abs_le.mp hsc2
  have ha_lo : ℓ ≤ a := by linarith
  have ha_hi : a ≤ 3 * ℓ := by linarith
  have ha100 : 100 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 := hν.2
  -- `P ≍ βa`
  have hPlo : β * a / 2 ≤ P := by nlinarith
  have hPhi : P ≤ 2 * β * a := by nlinarith
  have hP0 : 0 < P := by nlinarith
  -- `e^{-a/2}` against `1/β`
  have hEhi : exp (-(a / 2)) ≤ 60 * ℓ / β := by
    have h1 : exp (-(a / 2)) ≤ exp (-ℓ + log ℓ + 7 / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : exp (-ℓ + log ℓ + 7 / 2) = ℓ / β * exp (7 / 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hℓ0, Real.exp_log hb]
      field_simp
    have h3 : exp (7 / 2 : ℝ) ≤ 60 := by
      have h0 := Real.exp_one_lt_d9
      have h4 : exp (7 / 2 : ℝ) ≤ exp 4 := Real.exp_le_exp.mpr (by norm_num)
      have h5 : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le h0.le 4
      have h7 : (2.7182818286 : ℝ) ^ 4 ≤ 60 := by norm_num
      calc exp (7 / 2 : ℝ) ≤ exp 4 := h4
        _ = exp 1 ^ 4 := h5
        _ ≤ (2.7182818286 : ℝ) ^ 4 := h6
        _ ≤ 60 := h7
    rw [h2] at h1
    have h6 : ℓ / β * exp (7 / 2) ≤ ℓ / β * 60 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have : ℓ / β * 60 = 60 * ℓ / β := by ring
    linarith
  have hElo : 1 / (60 * ℓ * β) ≤ exp (-(a / 2)) := by
    have h1 : exp (-ℓ - log ℓ - 7 / 2) ≤ exp (-(a / 2)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : exp (-ℓ - log ℓ - 7 / 2) = 1 / (β * ℓ * exp (7 / 2)) := by
      rw [show -ℓ - log ℓ - 7 / 2 = -(ℓ + log ℓ + 7 / 2) by ring, Real.exp_neg,
        Real.exp_add, Real.exp_add, Real.exp_log hb, Real.exp_log hℓ0]
      field_simp
    have h3 : exp (7 / 2 : ℝ) ≤ 60 := by
      have h0 := Real.exp_one_lt_d9
      have h4 : exp (7 / 2 : ℝ) ≤ exp 4 := Real.exp_le_exp.mpr (by norm_num)
      have h5 : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le h0.le 4
      have h7 : (2.7182818286 : ℝ) ^ 4 ≤ 60 := by norm_num
      calc exp (7 / 2 : ℝ) ≤ exp 4 := h4
        _ = exp 1 ^ 4 := h5
        _ ≤ (2.7182818286 : ℝ) ^ 4 := h6
        _ ≤ 60 := h7
    rw [h2] at h1
    have h4 : 1 / (60 * ℓ * β) ≤ 1 / (β * ℓ * exp (7 / 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : β * ℓ * exp (7 / 2) ≤ β * ℓ * 60 := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    linarith
  -- `Pm(1)`
  have hm1lo : 1 / 120 ≤ P * exp (-(a / 2)) := by
    have h1 : β * a / 2 * (1 / (60 * ℓ * β)) ≤ P * exp (-(a / 2)) :=
      mul_le_mul hPlo hElo (by positivity) hP0.le
    have h2 : β * a / 2 * (1 / (60 * ℓ * β)) = a / (120 * ℓ) := by field_simp; ring
    have h3 : 1 / 120 ≤ a / (120 * ℓ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hm1hi : P * exp (-(a / 2)) ≤ 120 * a ^ 2 := by
    have h1 : P * exp (-(a / 2)) ≤ 2 * β * a * (60 * ℓ / β) :=
      mul_le_mul hPhi hEhi (exp_pos _).le (by positivity)
    have h2 : 2 * β * a * (60 * ℓ / β) = 120 * a * ℓ := by field_simp; ring
    have h3 : 120 * a * ℓ ≤ 120 * a ^ 2 := by nlinarith
    linarith
  -- `e^{a/3} ≤ P ≤ e^a`
  have hPe1 : exp (a / 3) ≤ P := by
    rw [← Real.exp_log hP0]; exact Real.exp_le_exp.mpr (by linarith)
  have hPe2 : P ≤ exp a := by
    rw [← Real.exp_log hP0, Real.exp_le_exp]
    have h1 : log P ≤ log (2 * β * a) := Real.log_le_log hP0 hPhi
    have h2 : log (2 * β * a) = log 2 + ℓ + log a := by
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hb.ne']
    have h3 : log a ≤ log 3 + log ℓ := by
      rw [← Real.log_mul (by norm_num) hℓ0.ne']
      exact Real.log_le_log ha0 (by linarith)
    have h4 : log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h5 : log 3 < 2 := by
      have : log 3 < log (exp 2) := by
        have h6 : (3 : ℝ) < exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          have h7 : exp 1 ^ 2 = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have h8 := Real.exp_one_gt_d9
          nlinarith
        exact Real.log_lt_log (by norm_num) h6
      rwa [Real.log_exp] at this
    linarith
  -- `μ`
  set m₀ := a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) with hm₀
  have hm0 : 0 < m₀ := by positivity
  have hμlo : m₀ / 2 ≤ mMu K ν a y.2.2.1 := by
    have h1 := (abs_le.mp hmu).1
    have h2 : 5 / a * m₀ ≤ m₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    linarith
  have hμhi : mMu K ν a y.2.2.1 ≤ 2 * m₀ := by
    have h1 := (abs_le.mp hmu).2
    have h2 : 5 / a * m₀ ≤ m₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith
    linarith
  set L := 1 / ν with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hν0]; linarith
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith [hν.1]
  have hEL : exp (-(a / (2 * ν))) = exp (-(a / 2)) ^ L := by
    rw [← Real.exp_mul]; congr 1; rw [hL]; field_simp
  have hPL : P ^ L * P ^ (-L) = 1 := by
    rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
  have hPL0 : 0 < P ^ (-L) := Real.rpow_pos_of_pos hP0 _
  have hPL1 : 0 < P ^ L := Real.rpow_pos_of_pos hP0 _
  -- `μP^L = a√(2a/(πν))(Pm(1))^L`
  have hkey : m₀ * P ^ L = a * √(2 * a / (π * ν)) * (P * exp (-(a / 2))) ^ L := by
    rw [hm₀, hEL, Real.mul_rpow hP0.le (exp_pos _).le]; ring
  set X := P * exp (-(a / 2)) with hX
  have hX0 : 0 < X := by positivity
  obtain ⟨hXL1, hXL2⟩ := rpow_L_bounds hX0 hL1 hL2
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hXLlo : 1 / 14400 ≤ X ^ L := by
    refine le_trans ?_ hXL1
    rcases le_total 1 (X ^ 2) with h | h
    · rw [min_eq_left h]; norm_num
    · rw [min_eq_right h]
      have h2 := pow_le_pow_left₀ (by norm_num) hm1lo 2
      have h3 : (1 / 120 : ℝ) ^ 2 = 1 / 14400 := by norm_num
      linarith
  have hXLhi : X ^ L ≤ 14400 * a ^ 4 := by
    refine hXL2.trans (max_le ?_ ?_)
    · have h1 : 120 * a ^ 2 ≤ 14400 * a ^ 4 := by
        have : 120 * a ^ 2 * 1 ≤ 120 * a ^ 2 * (120 * a ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      linarith
    · have h1 := pow_le_pow_left₀ hX0.le hm1hi 2
      have h2 : (120 * a ^ 2) ^ 2 = 14400 * a ^ 4 := by ring
      linarith
  have hsq1 : 1 ≤ √(2 * a / (π * ν)) := by
    rw [Real.one_le_sqrt]
    rw [le_div_iff₀ (by positivity)]
    have hπ := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have hsq2 : √(2 * a / (π * ν)) ≤ 2 * a := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hπ := Real.pi_gt_three
    have h1 : 3 / 2 ≤ π * ν := by nlinarith [hν.1]
    have h2 : (2 * a) ^ 2 * (3 / 2) ≤ (2 * a) ^ 2 * (π * ν) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  refine ⟨hPe1, hPe2, hm1lo, hm1hi, ?_, ?_, ha100, by nlinarith, hPlo, hb⟩
  · -- lower bound for `μ`
    have h2 : 1 ≤ a * √(2 * a / (π * ν)) := by nlinarith
    have h1 : 1 / 14400 ≤ m₀ * P ^ L := by
      rw [hkey]
      have := mul_le_mul h2 hXLlo (by norm_num) (by positivity)
      linarith
    have h3 : P ^ (-L) = 1 / P ^ L := by rw [Real.rpow_neg hP0.le, one_div]
    have h4 : P ^ (-L) / 10 ^ 5 ≤ m₀ / 2 := by
      rw [h3, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 * 2 ≤ 10 ^ 5 * (m₀ * P ^ L) := by linarith
      calc 1 * 2 ≤ 10 ^ 5 * (m₀ * P ^ L) := this
        _ = m₀ * (P ^ L * 10 ^ 5) := by ring
    linarith
  · -- upper bound for `μ`
    have h2 : a * √(2 * a / (π * ν)) ≤ 2 * a ^ 2 := by nlinarith
    have h1 : m₀ * P ^ L ≤ 2 * a ^ 2 * (14400 * a ^ 4) := by
      rw [hkey]
      exact mul_le_mul h2 hXLhi (by positivity) (by positivity)
    have h3 : P ^ (-L) = 1 / P ^ L := by rw [Real.rpow_neg hP0.le, one_div]
    have h4 : 2 * m₀ ≤ 10 ^ 5 * a ^ 6 * P ^ (-L) := by
      rw [h3, ← mul_div_assoc, le_div_iff₀ hPL1]
      have h5 : 2 * (m₀ * P ^ L) ≤ 2 * (2 * a ^ 2 * (14400 * a ^ 4)) := by linarith
      have h6 : 2 * (2 * a ^ 2 * (14400 * a ^ 4)) ≤ 10 ^ 5 * a ^ 6 * 1 := by nlinarith
      calc 2 * m₀ * P ^ L = 2 * (m₀ * P ^ L) := by ring
        _ ≤ 10 ^ 5 * a ^ 6 * 1 := h5.trans h6
    linarith

set_option maxHeartbeats 16000000 in
/-- **(H1), the cold fuel, and (H4)**: for `M ≥ 10`, on `[0, ξ₋]`, `ξ₋ = 1 + (-M log P - c₀)/P`:
`E ≤ CP²e^{-M log P}`, and `E ≤ μ` there, so the flux `e^{-aξ²/(2ν)}f'` decreases from `0` and
`0 < f ≤ f(0) = βν ≤ P`. -/
theorem profile_H1_fuel (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        asmF K K' β ν y 0 = β * ν ∧ β * ν ≤ asmP K K' β ν y ξm ∧
        ∀ ξ ∈ Icc 0 (1 + (-(M * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
          exp (asmW K K' β ν y ξ) ≤
            C * asmP K K' β ν y ξm ^ 2 * exp (-(M * log (asmP K K' β ν y ξm))) ∧
          exp (asmW K K' β ν y ξ) ≤ mMu K ν y.2.2.2.1 y.2.2.1 ∧
          0 < asmF K K' β ν y ξ ∧ asmF K K' β ν y ξ ≤ asmF K K' β ν y 0 := by
  obtain ⟨C, hC, βE, hE⟩ := ext_explicit_tails hF hM
  obtain ⟨βA, hA⟩ := assembled_profile hF
  obtain ⟨βU, hU⟩ := input_matching hF
  obtain ⟨βH, hH⟩ := profile_H1_scales hF
  refine ⟨C, hC, max (max (max βE βA) (max βU βH)) (10 ^ 5 * C + 1000), ?_⟩
  intro β hβ ν hν y hy hG
  have hB1 := le_trans (le_max_left _ _) hβ
  have hβC : 10 ^ 5 * C + 1000 ≤ β := le_trans (le_max_right _ _) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB1
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB1
  have hβU : βU ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB1
  have hβH : βH ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB1
  obtain ⟨ξm, hξm, hmax, htail, -, -⟩ := hE β hβE ν hν y hy hG
  obtain ⟨ξ₁, hξ₁, hmax₁, -, -, -, -, hμlo, -, ha100, hP1000, hPβ, hb0⟩ :=
    hH β hβH ν hν y hy hG
  have eP := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← eP] at hμlo hP1000 hPβ
  obtain ⟨y', hy', hG', hode, hf0, hf'0, -, hfpos, -, -⟩ := hA β hβA ν hν
  obtain ⟨huq, -, -, -⟩ := hU β hβU ν hν
  have hyy : y' = y := huq.unique ⟨hy', hG'⟩ ⟨hy, hG⟩
  subst hyy
  set P := asmP K K' β ν y' ξm with hPdef
  set a := y'.2.2.2.1 with ha
  set μ := mMu K ν a y'.2.2.1 with hμdef
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 := hν.2
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hβP : β ≤ P := by nlinarith
  refine ⟨ξm, hξm, hmax, hf0, by nlinarith, ?_⟩
  set X := 1 + (-(M * log P) - innerC0) / P with hXdef
  -- `CP^{2-M} = CP²e^{-M log P} ≤ P^{-L}/10⁵ ≤ μ`
  set L := 1 / ν with hL
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith [hν.1]
  have hPM : P ^ (2 - M) = P ^ 2 * exp (-(M * log P)) := by
    rw [show (2 : ℝ) - M = 2 + -M by ring, Real.rpow_add hP0, Real.rpow_two,
      Real.rpow_def_of_pos hP0 (-M), show log P * -M = -(M * log P) by ring]
  have hEμ : C * P ^ (2 - M) ≤ μ := by
    have h1 : P ^ (2 - M) = P ^ (-L) * P ^ (2 - M + L) := by
      rw [← Real.rpow_add hP0]; ring_nf
    have h2 : P ^ (2 - M + L) ≤ P ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have h3 : P ^ (-1 : ℝ) = 1 / P := by rw [Real.rpow_neg_one, one_div]
    have hPL0 : 0 < P ^ (-L) := Real.rpow_pos_of_pos hP0 _
    have h4 : C * P ^ (2 - M) ≤ C * (P ^ (-L) * (1 / P)) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2.trans h3.le) hPL0.le) hC.le
    have h5 : C * (P ^ (-L) * (1 / P)) ≤ P ^ (-L) / 10 ^ 5 := by
      rw [show C * (P ^ (-L) * (1 / P)) = P ^ (-L) * (C / P) by ring,
        show P ^ (-L) / 10 ^ 5 = P ^ (-L) * (1 / 10 ^ 5) by ring]
      apply mul_le_mul_of_nonneg_left _ hPL0.le
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      linarith
    linarith
  intro ξ hξ
  have hξ0 : 0 ≤ ξ := hξ.1
  have hEξ : exp (asmW K K' β ν y' ξ) ≤ C * P ^ 2 * exp (-(M * log P)) := by
    have := htail ξ hξ
    rw [hPM] at this
    linarith
  have hEμξ : exp (asmW K K' β ν y' ξ) ≤ μ := by
    have := htail ξ hξ
    linarith
  refine ⟨hEξ, hEμξ, hfpos ξ hξ0, ?_⟩
  -- the flux `g = e^{-aξ²/(2ν)} f'` decreases from `0` on `[0, X]`
  set g : ℝ → ℝ := fun x => exp (-(a / (2 * ν)) * x ^ 2) * asmF' K K' β ν y' x with hg
  set g' : ℝ → ℝ := fun x => exp (-(a / (2 * ν)) * x ^ 2) *
    ((exp (asmW K K' β ν y' x) - μ) * asmF K K' β ν y' x / ν) with hg'
  have hgd : ∀ x ≥ 0, HasDerivAt g (g' x) x := by
    intro x hx
    obtain ⟨-, h2, -, -⟩ := hode x hx
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hm := (hsq.const_mul (-(a / (2 * ν)))).exp
    have h := hm.mul h2
    convert h using 1
    simp only [hg']
    field_simp
    ring
  have hgX : ∀ x ∈ Icc 0 X, g x ≤ 0 := by
    have hanti : AntitoneOn g (Icc 0 X) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
      · exact fun x hx => (hgd x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hgd x hx.1.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hgd x hx.1.le).deriv]
        have hEx := htail x ⟨hx.1.le, hx.2.le⟩
        have hEμx : exp (asmW K K' β ν y' x) ≤ μ := by linarith
        have hfx := hfpos x hx.1.le
        simp only [hg']
        apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        apply div_nonpos_of_nonpos_of_nonneg _ hν0.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hfx.le
    intro x hx
    have h0 : g 0 = 0 := by simp only [hg]; rw [hf'0]; ring
    have := hanti ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
    rw [h0] at this
    exact this
  -- `f' ≤ 0` on `[0, X]`, so `f` decreases
  have hf'X : ∀ x ∈ Icc 0 X, asmF' K K' β ν y' x ≤ 0 := by
    intro x hx
    have h := hgX x hx
    simp only [hg] at h
    by_contra hpos
    push Not at hpos
    have := mul_pos (exp_pos (-(a / (2 * ν)) * x ^ 2)) hpos
    linarith
  have hfanti : AntitoneOn (asmF K K' β ν y') (Icc 0 X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
    · exact fun x hx => (hode x hx.1).1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hode x hx.1.le).1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hode x hx.1.le).1.deriv]
      exact hf'X x ⟨hx.1.le, hx.2.le⟩
  exact hfanti ⟨le_rfl, hξ.1.trans hξ.2⟩ hξ hξ.1

set_option maxHeartbeats 16000000 in
/-- **Assumption `directv4:hyp:H` for the constructed family (Corollary `directv4:actual`)**: for
every fixed `M ≥ 10`, for all large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero, with
`P = (2e^{max w}/ν)^{1/2}`, `η = c₀ + P(ξ - 1)`, `Z = M log P`, `ξ₋ = ξ(-Z)`, `L = 1/ν`,
`m(1) = e^{-a/2}`, the profile bounds (H1)–(H4) hold with `N(a) = 10⁵a⁶`. -/
theorem profile_hyp_H (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
      -- (H1)
      (exp (y.2.2.2.1 / 3) ≤ asmP K K' β ν y ξm ∧ asmP K K' β ν y ξm ≤ exp y.2.2.2.1 ∧
        asmP K K' β ν y ξm ^ (-(1 / ν)) / 10 ^ 5 ≤ mMu K ν y.2.2.2.1 y.2.2.1 ∧
        mMu K ν y.2.2.2.1 y.2.2.1 ≤ 10 ^ 5 * y.2.2.2.1 ^ 6 * asmP K K' β ν y ξm ^ (-(1 / ν)) ∧
        1 / 120 ≤ asmP K K' β ν y ξm * exp (-(y.2.2.2.1 / 2)) ∧
        asmP K K' β ν y ξm * exp (-(y.2.2.2.1 / 2)) ≤ 120 * y.2.2.2.1 ^ 2 ∧
        asmF K K' β ν y 0 = β * ν ∧ β * ν ≤ asmP K K' β ν y ξm ∧
        ∀ ξ ∈ Icc 0 (1 + (-(M * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
          0 < asmF K K' β ν y ξ ∧ asmF K K' β ν y ξ ≤ asmF K K' β ν y 0) ∧
      -- (H2)
      (∀ η, |η| ≤ M * log (asmP K K' β ν y ξm) →
        |momQ K K' β ν y (asmP K K' β ν y ξm) η - innerQ η| +
            |momF K K' β ν y (asmP K K' β ν y ξm) η - innerTheta η| ≤
          C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm * (1 + |η|)) ∧
      -- (H3)
      ((∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → ξ ≤ 2 →
          1 / 400 ≤ exp (asmW K K' β ν y ξ) / (ν * asmP K K' β ν y ξm ^ 2) *
            (1 - asmF K K' β ν y ξ)) ∧
        (∀ ξ ≥ 2, asmP K K' β ν y ξm ^ 2 / (400 * (1 + ξ) ^ 2) ≤ exp (asmW K K' β ν y ξ) ∧
          exp (asmW K K' β ν y ξ) ≤ 20 * asmP K K' β ν y ξm ^ 2 / (1 + ξ) ^ 2) ∧
        (∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → ξ ≤ 2 →
          asmF K K' β ν y ξ ≤ 23 * exp (-((innerC0 + asmP K K' β ν y ξm * (ξ - 1) - 20) / 50))) ∧
        (∀ ξ ≥ 2, exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ ≤
          exp (-(asmP K K' β ν y ξm / 50)) / (1 + ξ))) ∧
      -- (H4)
      (∀ ξ ∈ Icc 0 (1 + (-(M * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
        exp (asmW K K' β ν y ξ) ≤
          C * asmP K K' β ν y ξm ^ 2 * exp (-(M * log (asmP K K' β ν y ξm)))) := by
  obtain ⟨β₁, h1⟩ := profile_H1_scales hF
  obtain ⟨C₂, hC₂, β₂, h2⟩ := profile_H1_fuel hF hM
  obtain ⟨C₃, hC₃, β₃, h3⟩ := ext_bridge hF (Kc := M) (by linarith)
  obtain ⟨β₄, h4⟩ := assembled_hot_hyp hF
  refine ⟨max C₂ C₃, lt_max_of_lt_left hC₂, max (max β₁ β₂) (max β₃ β₄), ?_⟩
  intro β hβ ν hν y hy hG
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3 : β₃ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ4 : β₄ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨ξ₁, hξ₁, hm₁, s1, s2, s3, s4, s5, s6, s7, s8, -, -⟩ := h1 β hβ1 ν hν y hy hG
  obtain ⟨ξ₂, hξ₂, hm₂, f1, f2, f3⟩ := h2 β hβ2 ν hν y hy hG
  obtain ⟨ξ₃, hξ₃, hm₃, b1⟩ := h3 β hβ3 ν hν y hy hG
  obtain ⟨ξ₄, hξ₄, hm₄, -, k1, k2, k3, k4⟩ := h4 β hβ4 ν hν y hy hG
  have e2 := asmP_congr hξ₁ hξ₂ hm₁ hm₂
  have e3 := asmP_congr hξ₁ hξ₃ hm₁ hm₃
  have e4 := asmP_congr hξ₁ hξ₄ hm₁ hm₄
  rw [← e2] at f2 f3
  rw [← e3] at b1
  rw [← e4] at k1 k2 k3 k4
  have hP0 : 0 < asmP K K' β ν y ξ₁ := by
    have := exp_pos (y.2.2.2.1 / 3); linarith
  refine ⟨ξ₁, hξ₁, hm₁, ⟨s1, s2, s5, s6, s3, s4, f1, f2, fun ξ hξ =>
    ⟨(f3 ξ hξ).2.2.1, (f3 ξ hξ).2.2.2⟩⟩, ?_, ⟨k1, k2, k3, k4⟩, ?_⟩
  · intro η hη
    refine (b1 η hη).trans ?_
    have hη0 : 0 ≤ 1 + |η| := by positivity
    have : C₃ * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξ₁ ≤
        max C₂ C₃ * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξ₁ := by
      apply div_le_div_of_nonneg_right _ hP0.le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right this hη0
  · intro ξ hξ
    refine (f3 ξ hξ).1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end ThermoBlowup
