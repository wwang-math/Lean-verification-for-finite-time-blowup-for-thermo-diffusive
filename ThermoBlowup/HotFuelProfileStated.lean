/-
Copyright (c) 2026. All rights reserved.

# Lemma `hotfuelv5:profile` as stated for the constructed family

With the paper's hot cut `b_h = 1 + (K_h log P_b - c₀)/P_b` (`K_h = 20(A_* + 3) + 6`, beyond the
cut of `hot_fuel_profile_family`), the reference, reaction and derivative bounds hold on
`x ≥ b_h` for every `A_* > 0`; and for the raw chart quantities
`W_h = 𝒲 + 2h`, `𝒲 = 2 log β + 2 log log β` (`calW`) (`|h| ≤ 1`), `B = (β/(ρK))^{ρ/(ρ-1)}` (`K ∈ [K₋, K₊]`),
`λ = e^{(W_h - B)/2}`, `X_e = R_e/λ`, `y_h = w₀ - W_h`, `H = 1 + y_h/(ρB)`, `E₀ = Ee^{Q_B(y_h)}`,
the scalar range `(hotfuelv5:Hrange)` holds on `[b_h, X_e]`: `1 - 1/ρ ≤ H ≤ 1 + C/B`,
`E ≤ E₀ ≤ CP_b²`, `∂_xE₀ < 0`.
-/
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.HotStripComparison
import ThermoBlowup.AmpGCore

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `X_e = R_e/λ`, `λ = e^{(W_h - B)/2}`. -/
noncomputable def hotXe (Re W B : ℝ) : ℝ := Re / exp ((W - B) / 2)

/-- `log y ≤ y/2` for `y > 0`. -/
lemma log_le_half_self {y : ℝ} (hy : 0 < y) : log y ≤ y / 2 := by
  rw [log_le_iff_le_exp hy]
  have h := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y / 2)
  nlinarith [sq_nonneg (y - 2)]

/-- `log y ≤ √y` for `y > 0`. -/
lemma log_le_sqrt_self {y : ℝ} (hy : 0 < y) : log y ≤ √y := by
  have hs : 0 < √y := sqrt_pos.mpr hy
  have h1 : log y = 2 * log √y := by
    rw [← log_rpow hs, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_sqrt hy.le]
  rw [h1]
  linarith [log_le_half_self hs]

/-- `β log β ≤ P ≤ 3β log β` from `|a - 2 log β| ≤ log log β + 7`, `|P - βa| ≤ 4β`,
`log β ≥ 22`. -/
lemma P_ratio_bounds {β a P : ℝ} (hβ : 22 ≤ log β) (ha : |a - 2 * log β| ≤ log (log β) + 7)
    (hP : |P - β * a| ≤ 4 * β) (hβ0 : 0 < β) :
    β * log β ≤ P ∧ P ≤ 3 * (β * log β) := by
  have hL0 : 0 < log β := by linarith
  have hℓ := log_le_half_self hL0
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hP1, hP2⟩ := abs_le.mp hP
  constructor
  · have : β * (log β) ≤ β * (a - 4) := by
      apply mul_le_mul_of_nonneg_left _ hβ0.le
      linarith
    nlinarith
  · have : β * (a + 4) ≤ β * (3 * log β) := by
      apply mul_le_mul_of_nonneg_left _ hβ0.le
      linarith
    nlinarith

/-- `|2 log P - 2 log β - 2 log log β| ≤ 2 log 3` under `β log β ≤ P ≤ 3β log β`. -/
lemma log_P_window {β P : ℝ} (hβ0 : 0 < β) (hL : 1 ≤ log β) (h1 : β * log β ≤ P)
    (h2 : P ≤ 3 * (β * log β)) :
    |2 * log P - 2 * log β - 2 * log (log β)| ≤ 2 * log 3 := by
  have hL0 : 0 < log β := by linarith
  have hb : 0 < β * log β := mul_pos hβ0 hL0
  have hP0 : 0 < P := lt_of_lt_of_le hb h1
  have e : 2 * log P - 2 * log β - 2 * log (log β) = 2 * log (P / (β * log β)) := by
    rw [log_div hP0.ne' hb.ne', log_mul hβ0.ne' hL0.ne']; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr1 : 1 ≤ P / (β * log β) := by rw [le_div_iff₀ hb]; linarith
  have hr3 : P / (β * log β) ≤ 3 := by rw [div_le_iff₀ hb]; linarith
  rw [abs_of_nonneg (log_nonneg hr1)]
  have := log_le_log (by linarith) hr3
  linarith

/-- The derivative of `Q_B(g - W)`: `g'((1 + (g - W)/(ρB))^{ρ-1} - 1)`. -/
lemma hasDerivAt_QBf_comp {ρ B W g' t : ℝ} {g : ℝ → ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => QBf ρ B (g s - W))
      (g' * ((1 + (g t - W) / (ρ * B)) ^ (ρ - 1) - 1)) t := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : HasDerivAt (fun s => 1 + (g s - W) / (ρ * B)) (g' / (ρ * B)) t := by
    have := ((hg.sub_const W).div_const (ρ * B)).const_add 1
    simpa using this
  have h2 := h1.rpow_const (p := ρ) (Or.inr hρ)
  have h3 := ((h2.sub_const 1).const_mul B).sub (hg.sub_const W)
  unfold QBf
  refine h3.congr_deriv ?_
  field_simp

/-- `μ/a ≤ 96/a` from `μ ≤ 12a^{3/2}e^{-a/(2ν)}`, `ν ≤ 1`, `a ≥ 1`. -/
lemma mu_div_a_le {a μ ν : ℝ} (ha : 1 ≤ a) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : μ ≤ 12 * a * √a * exp (-(a / (2 * ν)))) : μ / a ≤ 96 / a := by
  have ha0 : 0 < a := by linarith
  have hs1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have hsa : √a ≤ a := by
    have h := mul_le_mul_of_nonneg_left hs1 (sqrt_nonneg a)
    rw [mul_one, mul_self_sqrt ha0.le] at h
    exact h
  have he1 : exp (-(a / (2 * ν))) ≤ exp (-(a / 2)) := by
    apply exp_le_exp.mpr
    have : a / 2 ≤ a / (2 * ν) := div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
    linarith
  have he2 : a ^ 2 / 8 ≤ exp (a / 2) := by
    have h := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a / 2)
    have : 0 ≤ 1 + a / 2 := by linarith
    have e : (a / 2) ^ 2 / 2 = a ^ 2 / 8 := by ring
    linarith
  have h2 : exp (-(a / 2)) * exp (a / 2) = 1 := by rw [← exp_add]; simp
  have hE : 0 < exp (-(a / 2)) := exp_pos _
  -- `a√a e^{-a/2} ≤ 8`
  have h3 : a * √a * exp (-(a / 2)) ≤ 8 := by
    have h4 : a * √a * exp (-(a / 2)) * (a ^ 2 / 8) ≤ a * √a * exp (-(a / 2)) * exp (a / 2) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    have h4' : a * √a * exp (-(a / 2)) * exp (a / 2) = a * √a := by
      rw [mul_assoc, h2, mul_one]
    rw [h4'] at h4
    have h5 : a * √a ≤ a * a := mul_le_mul_of_nonneg_left hsa ha0.le
    have h7 : a * √a * exp (-(a / 2)) * (a ^ 2 / 8) ≤ 8 * (a ^ 2 / 8) := by
      have e : 8 * (a ^ 2 / 8) = a * a := by ring
      rw [e]; exact h4.trans h5
    exact le_of_mul_le_mul_right h7 (by positivity)
  have h6 : μ ≤ 12 * (a * √a * exp (-(a / 2))) := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 12 * a * √a)
    have e : 12 * a * √a * exp (-(a / 2)) = 12 * (a * √a * exp (-(a / 2))) := by ring
    linarith
  rw [div_le_div_iff_of_pos_right ha0]
  linarith

/-- The paper's cut `1 + (K_h log P - c₀)/P`, `K_h = 20(A + 3) + 6`, is beyond the cut
`1 + (6 log β - c₀)/P + 20(A + 3)log P/P` when `β ≤ P`. -/
lemma cut_le_stripCut {β P c₀ A : ℝ} (hP0 : 0 < P) (hlog : log β ≤ log P) :
    1 + (6 * log β - c₀) / P + 20 * (A + 3) * log P / P ≤
      stripCut (20 * (A + 3) + 6) c₀ P := by
  unfold stripCut
  rw [add_assoc, ← add_div]
  have h1 : 6 * log β - c₀ + 20 * (A + 3) * log P ≤ (20 * (A + 3) + 6) * log P - c₀ := by
    linarith
  have h2 := div_le_div_of_nonneg_right h1 hP0.le
  linarith

/-- `1 ≤ b_h ≤ 2` for `P ≥ (K_h + 2)²`, `log P ≥ 1`. -/
lemma stripCut_bounds {Kh c₀ P : ℝ} (hKh : 26 ≤ Kh) (hc1 : -5 / 4 ≤ c₀) (hc2 : c₀ ≤ 1)
    (hP : (Kh + 2) ^ 2 ≤ P) (hlP : 1 ≤ log P) : 1 ≤ stripCut Kh c₀ P ∧ stripCut Kh c₀ P ≤ 2 := by
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hsP : Kh + 2 ≤ √P := by
    rw [show Kh + 2 = √((Kh + 2) ^ 2) by rw [sqrt_sq (by linarith)]]
    exact sqrt_le_sqrt hP
  have hls := log_le_sqrt_self hP0
  unfold stripCut
  constructor
  · have h1 : 26 ≤ Kh * log P := by nlinarith
    have : 0 ≤ (Kh * log P - c₀) / P := div_nonneg (by linarith) hP0.le
    linarith
  · have h1 : Kh * log P ≤ Kh * √P := mul_le_mul_of_nonneg_left hls (by linarith)
    have h2 : (Kh + 2) * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsP (sqrt_nonneg _)
    have h3 : √P * √P = P := mul_self_sqrt hP0.le
    have h4 : 2 * 1 ≤ 2 * √P := by
      have : 1 ≤ √P := by linarith
      linarith
    have : (Kh * log P - c₀) / P ≤ 1 := by
      rw [div_le_one hP0]
      linarith
    linarith

/-- `X_e = R_e e^{(B - W)/2} > 2` when `B ≥ W + 2|log(2/R_e)| + 2`. -/
lemma hotXe_gt_two {Re W B : ℝ} (hRe : 0 < Re) (h : W + 2 * |log (2 / Re)| + 2 ≤ B) :
    2 < hotXe Re W B := by
  have hXe : hotXe Re W B = Re * exp ((B - W) / 2) := by
    rw [hotXe, div_eq_mul_inv, ← exp_neg]; congr 2; ring
  rw [hXe]
  have h1 : log (2 / Re) < (B - W) / 2 := by
    have := le_abs_self (log (2 / Re))
    linarith
  have h2 : 2 / Re < exp ((B - W) / 2) := by
    rw [← exp_log (by positivity : (0 : ℝ) < 2 / Re)]
    exact exp_lt_exp.mpr h1
  rw [div_lt_iff₀ hRe] at h2
  linarith

/-- `B = (β/(ρK))^{ρ/(ρ-1)} ≥ β/(ρK)` when `β ≥ ρK`. -/
lemma chartB_ge {ρ : ℕ} (hρ : 2 ≤ ρ) {β Kc : ℝ} (hKc : 0 < Kc) (h1 : (ρ : ℝ) * Kc ≤ β) :
    β / (ρ * Kc) ≤ chartB ρ β Kc := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hq : 0 < (ρ : ℝ) * Kc := by positivity
  have h2 : 1 ≤ β / (ρ * Kc) := by rw [le_div_iff₀ hq]; linarith
  have h3 : (1 : ℝ) ≤ pExp ρ := by
    unfold pExp
    rw [le_div_iff₀ (by linarith)]; linarith
  exact self_le_rpow_of_one_le h2 h3

/-- `3√β + c ≤ β/q` when `(6q)² ≤ β` and `2qc ≤ β`. -/
lemma sqrt_threshold {β q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (h1 : (6 * q) ^ 2 ≤ β)
    (h2 : 2 * q * c ≤ β) : 3 * √β + c ≤ β / q := by
  have hβ0 : 0 ≤ β := le_trans (sq_nonneg _) h1
  have hs : 6 * q ≤ √β := by
    rw [show 6 * q = √((6 * q) ^ 2) by rw [sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt h1
  have hββ : √β * √β = β := mul_self_sqrt hβ0
  rw [le_div_iff₀ hq]
  have h3 : 3 * √β * q * 2 ≤ √β * √β := by
    have := mul_le_mul_of_nonneg_left hs (sqrt_nonneg β)
    nlinarith [sqrt_nonneg β]
  nlinarith

/-- `|w - (𝒲 + 2h) + 2 log x| ≤ 55` from `|w - (2 log P - 2 log x)| ≤ log 50`,
`|2 log P - 𝒲| ≤ 2 log 3` and `|h| ≤ 1`. -/
lemma yh_window {w lP lb llb lx h : ℝ} (h1 : |w - (2 * lP - 2 * lx)| ≤ log 50)
    (h2 : |2 * lP - 2 * lb - 2 * llb| ≤ 2 * log 3) (hh : |h| ≤ 1) :
    |w - (2 * lb + 2 * llb + 2 * h) + 2 * lx| ≤ 55 := by
  have hlog50 : log 50 ≤ 49 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50); linarith
  have hlog3 : log 3 ≤ 2 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp hh
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **The scalar range `(hotfuelv5:Hrange)`** on `[b, X_e]` for a decreasing temperature `w`
with `|w - W + 2 log x| ≤ C_y`: `1 - 1/ρ ≤ H ≤ 1 + C_y/B`, `E ≤ E₀ ≤ 3E(b)`, `E₀' < 0`. -/
theorem hot_chart_range {ρ : ℕ} (hρ : 2 ≤ ρ) {w w' : ℝ → ℝ} {b Re W B Cy Eb : ℝ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hRe : 0 < Re) (hB : 0 < B) (hCy : 0 ≤ Cy)
    (hBy : Cy + 2 ≤ B) (hBQ : Kρ ρ * (Cy + 2) ^ 2 ≤ B) (hW : Cy + 2 * log Re ≤ W)
    (hd : ∀ t ∈ Icc b (hotXe Re W B), HasDerivAt w (w' t) t ∧ w' t < 0)
    (hy : ∀ t ∈ Icc b (hotXe Re W B), |w t - W + 2 * log t| ≤ Cy)
    (hEb : exp (w b) ≤ Eb) :
    ∀ x ∈ Icc b (hotXe Re W B),
      1 - 1 / (ρ : ℝ) ≤ 1 + (w x - W) / ((ρ : ℝ) * B) ∧
      1 + (w x - W) / ((ρ : ℝ) * B) ≤ 1 + Cy / B ∧
      exp (w x) ≤ exp (w x) * exp (QBf (ρ : ℝ) B (w x - W)) ∧
      exp (w x) * exp (QBf (ρ : ℝ) B (w x - W)) ≤ 3 * Eb ∧
      ∃ E₀' : ℝ, HasDerivAt (fun t => exp (w t) * exp (QBf (ρ : ℝ) B (w t - W))) E₀' x ∧
        E₀' < 0 := by
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρB : 0 < (ρ : ℝ) * B := mul_pos hρ0 hB
  -- the lower bound `y ≥ -B` and `H > 0`
  have hyB : ∀ t ∈ Icc b (hotXe Re W B), -B ≤ w t - W := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : log t ≤ log Re - (W - B) / 2 := by
      have := log_le_log ht0 ht.2
      rw [hotXe, log_div hRe.ne' (exp_pos _).ne', log_exp] at this
      exact this
    have h1 := (abs_le.mp (hy t ht)).1
    linarith
  have hHlow : ∀ t ∈ Icc b (hotXe Re W B), 1 - 1 / (ρ : ℝ) ≤ 1 + (w t - W) / ((ρ : ℝ) * B) := by
    intro t ht
    have h1 : -1 / (ρ : ℝ) ≤ (w t - W) / ((ρ : ℝ) * B) := by
      rw [div_le_div_iff₀ hρ0 hρB]
      have := hyB t ht
      have : -1 * ((ρ : ℝ) * B) = ρ * (-B) := by ring
      nlinarith
    have e : 1 - 1 / (ρ : ℝ) = 1 + -1 / ρ := by ring
    linarith
  have hHpos : ∀ t ∈ Icc b (hotXe Re W B), 0 < 1 + (w t - W) / ((ρ : ℝ) * B) := by
    intro t ht
    have h1 := hHlow t ht
    have h2 : 1 / (ρ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
    linarith
  -- the derivative of `E₀`
  have hderiv : ∀ t ∈ Icc b (hotXe Re W B),
      HasDerivAt (fun t => exp (w t) * exp (QBf (ρ : ℝ) B (w t - W)))
        (exp (w t) * exp (QBf (ρ : ℝ) B (w t - W)) *
          (w' t * (1 + (w t - W) / ((ρ : ℝ) * B)) ^ ((ρ : ℝ) - 1))) t ∧
      exp (w t) * exp (QBf (ρ : ℝ) B (w t - W)) *
          (w' t * (1 + (w t - W) / ((ρ : ℝ) * B)) ^ ((ρ : ℝ) - 1)) < 0 := by
    intro t ht
    obtain ⟨hg, hneg⟩ := hd t ht
    have hQ := hasDerivAt_QBf_comp (W := W) hρ1 hB hg
    have hE := hg.exp.mul hQ.exp
    refine ⟨hE.congr_deriv (by ring), ?_⟩
    have hp : 0 < (1 + (w t - W) / ((ρ : ℝ) * B)) ^ ((ρ : ℝ) - 1) := rpow_pos_of_pos (hHpos t ht) _
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hneg hp)
  intro x hx
  refine ⟨hHlow x hx, ?_, ?_, ?_, ⟨_, (hderiv x hx).1, (hderiv x hx).2⟩⟩
  · -- `H ≤ 1 + C_y/B`
    have hx0 : 0 < x := by linarith [hx.1]
    have hlx : 0 ≤ log x := log_nonneg (by linarith [hx.1])
    have h1 : w x - W ≤ Cy := by
      have := (abs_le.mp (hy x hx)).2; linarith
    have h2 : (w x - W) / ((ρ : ℝ) * B) ≤ Cy / B := by
      rw [div_le_div_iff₀ hρB hB]
      have h3 : (w x - W) * B ≤ Cy * B := mul_le_mul_of_nonneg_right h1 hB.le
      have h4 : Cy * B ≤ Cy * ((ρ : ℝ) * B) := by
        apply mul_le_mul_of_nonneg_left _ hCy
        nlinarith
      linarith
    linarith
  · -- `E ≤ E₀`
    have hQ0 : 0 ≤ QBf (ρ : ℝ) B (w x - W) := by
      apply QBf_nonneg hρ1 hB
      have := hyB x hx
      nlinarith
    have h1 : 1 ≤ exp (QBf (ρ : ℝ) B (w x - W)) := one_le_exp hQ0
    have h2 := exp_pos (w x)
    calc exp (w x) = exp (w x) * 1 := (mul_one _).symm
      _ ≤ exp (w x) * exp (QBf (ρ : ℝ) B (w x - W)) := mul_le_mul_of_nonneg_left h1 h2.le
  · -- `E₀(x) ≤ E₀(b) ≤ 3E(b)`
    set E₀ : ℝ → ℝ := fun t => exp (w t) * exp (QBf (ρ : ℝ) B (w t - W)) with hE₀def
    have hmono : E₀ x ≤ E₀ b := by
      rcases eq_or_lt_of_le hx.1 with he | hlt
      · rw [he]
      · have hcont : ContinuousOn E₀ (Icc b x) := fun t ht =>
          (hderiv t ⟨ht.1, ht.2.trans hx.2⟩).1.continuousAt.continuousWithinAt
        obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope E₀ _ hlt hcont
          (fun t ht => (hderiv t ⟨ht.1.le, ht.2.le.trans hx.2⟩).1)
        have hneg := (hderiv c ⟨hc.1.le, hc.2.le.trans hx.2⟩).2
        rw [hcd] at hneg
        have hpos : 0 < x - b := by linarith
        have h3 : E₀ x - E₀ b < 0 := by
          by_contra h4
          push Not at h4
          have : 0 ≤ (E₀ x - E₀ b) / (x - b) := div_nonneg h4 hpos.le
          linarith
        linarith
    have hlb : log b ≤ 1 := by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < b); linarith
    have hlb0 : 0 ≤ log b := log_nonneg hb1
    have hbX : b ∈ Icc b (hotXe Re W B) := ⟨le_rfl, hx.1.trans hx.2⟩
    have hyb := hy b hbX
    have hy2 : |w b - W| ≤ Cy + 2 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hyb).1, (abs_le.mp hyb).2]
    have hQb : QBf (ρ : ℝ) B (w b - W) ≤ 1 := by
      have hz : |w b - W| ≤ (ρ : ℝ) * B / 2 := by
        have : B ≤ (ρ : ℝ) * B / 2 := by nlinarith
        linarith
      refine (QBf_le hρ1 hB hz).trans ?_
      rw [div_le_one hB]
      have h1 : (w b - W) ^ 2 ≤ (Cy + 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy2 2
      have h2 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg hρ1
      have := mul_le_mul_of_nonneg_left h1 h2
      linarith
    have he1 : exp (1 : ℝ) ≤ 3 := by
      have := exp_one_lt_d9; norm_num at this; linarith
    have hval : E₀ b ≤ Eb * 3 := by
      show exp (w b) * exp (QBf (ρ : ℝ) B (w b - W)) ≤ Eb * 3
      exact mul_le_mul hEb ((exp_le_exp.mpr hQb).trans he1) (exp_pos _).le
        (le_trans (exp_pos _).le hEb)
    show E₀ x ≤ 3 * Eb
    linarith


set_option maxHeartbeats 8000000 in
/-- **Lemma `hotfuelv5:profile`, as stated, for the constructed family** (see the module
docstring). The constants `K_h` and `C` are fixed (they depend on `A_*` only); the threshold on
`β` depends also on `ρ`, `K₋`, `K₊`, `R_e`. -/
theorem hotfuelv5_profile_stated (hF : ColdFamily K K') {ρ : ℕ} {Km KM Re Astar : ℝ}
    (hρ : 2 ≤ ρ) (hKm : 0 < Km) (hRe : 0 < Re) (hA : 0 < Astar) :
    ∃ Kh C : ℝ, 0 < Kh ∧ 0 < C ∧
      (∀ ε > 0, ∃ β₂ : ℝ, ∀ β ≥ β₂, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        famMu K K' ν β / famA K K' ν β ≤ ε) ∧
      ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        0 < famMu K K' ν β / famA K K' ν β ∧ famMu K K' ν β / famA K K' ν β ≤ 1 / 4 ∧
        1 ≤ stripCut Kh innerC0 (Pstar (famA K K' ν β)) ∧
        stripCut Kh innerC0 (Pstar (famA K K' ν β)) ≤ 2 ∧
        (∀ x ≥ stripCut Kh innerC0 (Pstar (famA K K' ν β)),
          Pstar (famA K K' ν β) ^ 2 / (C * x ^ 2) ≤ exp (asmW K K' β ν (mZero K K' β ν) x) ∧
          exp (asmW K K' β ν (mZero K K' β ν) x) ≤ C * Pstar (famA K K' ν β) ^ 2 / x ^ 2 ∧
          (∃ wd, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x) wd β ∧ |β * wd| ≤ C) ∧
          (∀ h, |h| ≤ 1 → |asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h) + 2 * log x| ≤ C) ∧
          0 ≤ profR K K' ν β x ∧
          profR K K' ν β x ≤ Pstar (famA K K' ν β) ^ (-Astar) *
            x ^ (-2 + famMu K K' ν β / famA K K' ν β) ∧
          (∃ r', HasDerivAt (profR K K' ν β) r' x ∧
            |r'| ≤ C * Pstar (famA K K' ν β) * profR K K' ν β x / x) ∧
          |asmW' K K' β ν (mZero K K' β ν) x + 2 / x| ≤
            C / (famA K K' ν β * x ^ 3) + Pstar (famA K K' ν β) ^ (-Astar) *
              x ^ (-3 + famMu K K' ν β / famA K K' ν β) / famA K K' ν β ∧
          (∃ w'', HasDerivAt (asmW' K K' β ν (mZero K K' β ν)) w'' x ∧ |w''| ≤ C / x ^ 2) ∧
          asmW' K K' β ν (mZero K K' β ν) x < 0 ∧
          |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤
            C / (famA K K' ν β * x ^ 2) + Pstar (famA K K' ν β) ^ (-Astar) *
              x ^ (-(7 / 4 : ℝ))) ∧
        ∀ h, |h| ≤ 1 → ∀ Kc ∈ Icc Km KM,
          2 < hotXe Re (calW β + 2 * h) (chartB ρ β Kc) ∧
          ∀ x ∈ Icc (stripCut Kh innerC0 (Pstar (famA K K' ν β)))
              (hotXe Re (calW β + 2 * h) (chartB ρ β Kc)),
            1 - 1 / (ρ : ℝ) ≤ 1 + (asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h)) /
              ((ρ : ℝ) * chartB ρ β Kc) ∧
            1 + (asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h)) /
              ((ρ : ℝ) * chartB ρ β Kc) ≤ 1 + C / chartB ρ β Kc ∧
            exp (asmW K K' β ν (mZero K K' β ν) x) ≤
              exp (asmW K K' β ν (mZero K K' β ν) x) *
                exp (QBf (ρ : ℝ) (chartB ρ β Kc)
                  (asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h))) ∧
            exp (asmW K K' β ν (mZero K K' β ν) x) *
                exp (QBf (ρ : ℝ) (chartB ρ β Kc)
                  (asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h))) ≤
              C * Pstar (famA K K' ν β) ^ 2 ∧
            ∃ E₀' : ℝ, HasDerivAt (fun t => exp (asmW K K' β ν (mZero K K' β ν) t) *
                exp (QBf (ρ : ℝ) (chartB ρ β Kc)
                  (asmW K K' β ν (mZero K K' β ν) t - (calW β + 2 * h)))) E₀' x ∧ E₀' < 0 := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set A' := max Astar 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hAA : Astar ≤ A' := le_max_left _ _
  obtain ⟨β₀, hfam⟩ := hot_fuel_profile_family hF hA'1
  obtain ⟨βC, hC⟩ := core_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  set Kh : ℝ := 20 * (A' + 3) + 6 with hKh
  have hKh0 : 26 ≤ Kh := by rw [hKh]; linarith
  set KM' := max KM Km with hKM'
  have hKM'0 : 0 < KM' := lt_of_lt_of_le hKm (le_max_right _ _)
  set Kr := Kρ (ρ : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := Kρ_nonneg (by linarith)
  set c : ℝ := 57 + Kr * 57 ^ 2 + 4 + 2 * |log (2 / Re)| with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hq0 : 0 < (ρ : ℝ) * KM' := mul_pos hρ0 hKM'0
  obtain ⟨hc1, hc2⟩ := innerC0_bounds
  refine ⟨Kh, 500, by linarith, by norm_num, ?_, ?_⟩
  · -- `α = μ/a → 0`
    intro ε hε
    refine ⟨max βC (exp (96 / ε)), fun β hβ ν hν => ?_⟩
    obtain ⟨ha400, hlog, -, -, -, -, -, hμ, -⟩ := hC β (le_trans (le_max_left _ _) hβ) ν hν
    have hν0 : 0 < ν := by linarith [hν.1]
    have ha0 : 0 < famA K K' ν β := by linarith
    have h1 := mu_div_a_le (by linarith) hν0 hν.2 hμ
    have h2 : 96 / ε ≤ log β := by
      have := log_le_log (exp_pos _) (le_trans (le_max_right _ _) hβ)
      rwa [log_exp] at this
    have h3 : 96 / famA K K' ν β ≤ ε := by
      rw [div_le_iff₀ ha0]
      rw [div_le_iff₀ hε] at h2
      have := mul_le_mul_of_nonneg_right hlog hε.le
      linarith
    linarith
  · -- the main bounds
    set T1 : ℝ := exp (60 + |log Re|) with hT1
    set T2 : ℝ := (Kh + 2) ^ 2 with hT2
    set T3 : ℝ := (6 * ((ρ : ℝ) * KM')) ^ 2 + 2 * ((ρ : ℝ) * KM') * c with hT3
    refine ⟨max (max (max β₀ βC) (max βZ βA)) (max T1 (max T2 T3)), fun β hβ ν hν => ?_⟩
    have hb1 := le_max_left (max (max β₀ βC) (max βZ βA)) (max T1 (max T2 T3))
    have hb2 := le_max_right (max (max β₀ βC) (max βZ βA)) (max T1 (max T2 T3))
    have hβ₀ : β₀ ≤ β := by
      have := le_trans (le_max_left _ _) (le_max_left (max β₀ βC) (max βZ βA)); linarith
    have hβC : βC ≤ β := by
      have := le_trans (le_max_right _ _) (le_max_left (max β₀ βC) (max βZ βA)); linarith
    have hβZ : βZ ≤ β := by
      have := le_trans (le_max_left _ _) (le_max_right (max β₀ βC) (max βZ βA)); linarith
    have hβA : βA ≤ β := by
      have := le_trans (le_max_right _ _) (le_max_right (max β₀ βC) (max βZ βA)); linarith
    have hβT1 : T1 ≤ β := by have := le_max_left T1 (max T2 T3); linarith
    have hβT2 : T2 ≤ β := by
      have := le_trans (le_max_left _ _) (le_max_right T1 (max T2 T3)); linarith
    have hβT3 : T3 ≤ β := by
      have := le_trans (le_max_right _ _) (le_max_right T1 (max T2 T3)); linarith
    obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
    have F := hAf β hβA ν hν _ hy hy0
    obtain ⟨hα0, hα4, hbd⟩ := hfam β hβ₀ ν hν
    obtain ⟨ha400, -, hβP, hβ1, -⟩ := hC β hβC ν hν
    have hβ0 : 0 < β := by linarith
    have hL : 60 + |log Re| ≤ log β := by
      have := log_le_log (exp_pos _) hβT1
      rwa [log_exp] at this
    have hLabs := abs_nonneg (log Re)
    have hL22 : 22 ≤ log β := by linarith
    have hPβ : |Pstar (famA K K' ν β) - β * famA K K' ν β| ≤ 4 * β := F.hPβ
    have haβ : |famA K K' ν β - 2 * log β| ≤ log (log β) + 7 := F.haβ
    obtain ⟨hPr1, hPr2⟩ := P_ratio_bounds hL22 haβ hPβ hβ0
    have hwin := log_P_window hβ0 (by linarith) hPr1 hPr2
    have hP0 : 0 < Pstar (famA K K' ν β) := lt_of_lt_of_le hβ0 hβP
    have hlogP : log β ≤ log (Pstar (famA K K' ν β)) := log_le_log hβ0 hβP
    have hlP1 : 1 ≤ log (Pstar (famA K K' ν β)) := by linarith
    have hcut : aR β (mZero K K' β ν) + 20 * (A' + 3) * log (Pstar (famA K K' ν β)) /
        Pstar (famA K K' ν β) ≤ stripCut Kh innerC0 (Pstar (famA K K' ν β)) :=
      cut_le_stripCut (c₀ := innerC0) (A := A') hP0 hlogP
    obtain ⟨hbh1, hbh2⟩ := stripCut_bounds (c₀ := innerC0) hKh0 hc1 hc2
      (le_trans hβT2 hβP) hlP1
    have hPA : Pstar (famA K K' ν β) ^ (-A') ≤ Pstar (famA K K' ν β) ^ (-Astar) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ha0 : 0 < famA K K' ν β := by linarith
    -- the window for `y_h`
    have hy55 : ∀ x ≥ stripCut Kh innerC0 (Pstar (famA K K' ν β)), ∀ h, |h| ≤ 1 →
        |asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h) + 2 * log x| ≤ 55 := by
      intro x hx h hh
      obtain ⟨-, -, b3, -⟩ := hbd x (le_trans hcut hx)
      exact yh_window b3 hwin hh
    -- the bounds past `b_h`
    have hpast : ∀ x ≥ stripCut Kh innerC0 (Pstar (famA K K' ν β)),
        Pstar (famA K K' ν β) ^ 2 / (500 * x ^ 2) ≤ exp (asmW K K' β ν (mZero K K' β ν) x) ∧
        exp (asmW K K' β ν (mZero K K' β ν) x) ≤ 500 * Pstar (famA K K' ν β) ^ 2 / x ^ 2 ∧
        (∃ wd, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x) wd β ∧ |β * wd| ≤ 500) ∧
        (∀ h, |h| ≤ 1 →
          |asmW K K' β ν (mZero K K' β ν) x - (calW β + 2 * h) + 2 * log x| ≤ 500) ∧
        0 ≤ profR K K' ν β x ∧
        profR K K' ν β x ≤ Pstar (famA K K' ν β) ^ (-Astar) *
          x ^ (-2 + famMu K K' ν β / famA K K' ν β) ∧
        (∃ r', HasDerivAt (profR K K' ν β) r' x ∧
          |r'| ≤ 500 * Pstar (famA K K' ν β) * profR K K' ν β x / x) ∧
        |asmW' K K' β ν (mZero K K' β ν) x + 2 / x| ≤
          500 / (famA K K' ν β * x ^ 3) + Pstar (famA K K' ν β) ^ (-Astar) *
            x ^ (-3 + famMu K K' ν β / famA K K' ν β) / famA K K' ν β ∧
        (∃ w'', HasDerivAt (asmW' K K' β ν (mZero K K' β ν)) w'' x ∧ |w''| ≤ 500 / x ^ 2) ∧
        asmW' K K' β ν (mZero K K' β ν) x < 0 ∧
        |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤
          500 / (famA K K' ν β * x ^ 2) + Pstar (famA K K' ν β) ^ (-Astar) *
            x ^ (-(7 / 4 : ℝ)) := by
      intro x hx
      have hx1 : 1 ≤ x := le_trans hbh1 hx
      have hx0 : 0 < x := by linarith
      have hx2 : 0 < x ^ 2 := by positivity
      have hsqx := sq_nonneg x
      have hsqP := sq_nonneg (Pstar (famA K K' ν β))
      obtain ⟨b1, b2, -, ⟨wd, hwd, hwdb⟩, b5, b6, ⟨r', hr', hr'b⟩, b8, b9, b10, ⟨w'', hw'', hw''b⟩⟩ :=
        hbd x (le_trans hcut hx)
      refine ⟨?_, ?_, ⟨wd, hwd, by linarith⟩, fun h hh => by linarith [hy55 x hx h hh], b5, ?_,
        ⟨r', hr', ?_⟩, ?_, ⟨w'', hw'', ?_⟩, b9, ?_⟩
      · refine le_trans ?_ b1
        apply div_le_div_of_nonneg_left hsqP (by positivity)
        linarith
      · refine b2.trans ?_
        apply div_le_div_of_nonneg_right _ hx2.le
        linarith
      · exact b6.trans (mul_le_mul_of_nonneg_right hPA (by positivity))
      · refine hr'b.trans ?_
        apply div_le_div_of_nonneg_right _ hx0.le
        have h1 : 0 ≤ Pstar (famA K K' ν β) * profR K K' ν β x := mul_nonneg hP0.le b5
        have e1 : 8 * Pstar (famA K K' ν β) * profR K K' ν β x =
            8 * (Pstar (famA K K' ν β) * profR K K' ν β x) := by ring
        have e2 : 500 * Pstar (famA K K' ν β) * profR K K' ν β x =
            500 * (Pstar (famA K K' ν β) * profR K K' ν β x) := by ring
        rw [e1, e2]; linarith
      · refine b8.trans ?_
        have h1 : 2 / (famA K K' ν β * x ^ 3) ≤ 500 / (famA K K' ν β * x ^ 3) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : Pstar (famA K K' ν β) ^ (-A') * x ^ (-3 + famMu K K' ν β / famA K K' ν β) /
            famA K K' ν β ≤ Pstar (famA K K' ν β) ^ (-Astar) *
              x ^ (-3 + famMu K K' ν β / famA K K' ν β) / famA K K' ν β :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPA (by positivity)) ha0.le
        linarith
      · exact hw''b.trans (div_le_div_of_nonneg_right (by norm_num) hx2.le)
      · refine b10.trans ?_
        have h1 : 2 / (famA K K' ν β * x ^ 2) ≤ 500 / (famA K K' ν β * x ^ 2) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : Pstar (famA K K' ν β) ^ (-A') * x ^ (-(7 / 4 : ℝ)) ≤
            Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hPA (by positivity)
        linarith
    refine ⟨hα0, hα4, hbh1, hbh2, hpast, fun h hh Kc hKc => ?_⟩
    -- the chart quantities
    have hKc0 : 0 < Kc := lt_of_lt_of_le hKm hKc.1
    have hKcM : Kc ≤ KM' := le_trans hKc.2 (le_max_left _ _)
    have hsq6 := sq_nonneg (6 * ((ρ : ℝ) * KM'))
    have h2qc : 0 ≤ 2 * ((ρ : ℝ) * KM') * c := by positivity
    have hthr := sqrt_threshold (β := β) hq0 hc0 (by linarith) (by linarith)
    have hρK : (ρ : ℝ) * Kc ≤ β := by
      have h1 : (ρ : ℝ) * Kc ≤ (ρ : ℝ) * KM' := mul_le_mul_of_nonneg_left hKcM hρ0.le
      have h2 : (ρ : ℝ) * KM' ≤ β / ((ρ : ℝ) * KM') * ((ρ : ℝ) * KM') := by
        have h3 : 1 ≤ β / ((ρ : ℝ) * KM') := by
          have h4 : 57 ≤ c := by
            rw [hcdef]; linarith [abs_nonneg (log (2 / Re))]
          have := sqrt_nonneg β; linarith
        nlinarith
      rw [div_mul_cancel₀ _ hq0.ne'] at h2
      linarith
    have hB1 := chartB_ge hρ hKc0 hρK
    have hBq : β / ((ρ : ℝ) * KM') ≤ chartB ρ β Kc := by
      refine le_trans ?_ hB1
      apply div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hKc0)
      exact mul_le_mul_of_nonneg_left hKcM hρ0.le
    have hsβ := sqrt_nonneg β
    have hlogβs := log_le_sqrt_self hβ0
    have hll : log (log β) ≤ log β / 2 := log_le_half_self (by linarith)
    have hll0 : 0 ≤ log (log β) := log_nonneg (by linarith)
    obtain ⟨hh1, hh2⟩ := abs_le.mp hh
    have hWup : calW β + 2 * h ≤ 3 * √β + 2 := by unfold calW; linarith
    have hWlow : 55 + 2 * log Re ≤ calW β + 2 * h := by
      unfold calW
      have := le_abs_self (log Re)
      linarith
    have hBc : c ≤ chartB ρ β Kc := by linarith
    have hBpos : 0 < chartB ρ β Kc := by
      have : (0 : ℝ) < 57 := by norm_num
      have : 0 ≤ Kr * 57 ^ 2 := by positivity
      have : 0 ≤ 2 * |log (2 / Re)| := by positivity
      linarith
    have hBy : (55 : ℝ) + 2 ≤ chartB ρ β Kc := by
      have : 0 ≤ Kr * 57 ^ 2 := by positivity
      have : 0 ≤ 2 * |log (2 / Re)| := by positivity
      linarith
    have hBQ : Kρ (ρ : ℝ) * (55 + 2) ^ 2 ≤ chartB ρ β Kc := by
      have : 0 ≤ 2 * |log (2 / Re)| := by positivity
      norm_num
      linarith
    have hXe2 : 2 < hotXe Re (calW β + 2 * h) (chartB ρ β Kc) := by
      apply hotXe_gt_two hRe
      have : 0 ≤ Kr * 57 ^ 2 := by positivity
      linarith
    -- the hypotheses of `hot_chart_range`
    have hd : ∀ t ∈ Icc (stripCut Kh innerC0 (Pstar (famA K K' ν β)))
        (hotXe Re (calW β + 2 * h) (chartB ρ β Kc)),
        HasDerivAt (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν) t) t ∧
          asmW' K K' β ν (mZero K K' β ν) t < 0 := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      exact ⟨(F.ode t ht0).2.2.1, (hpast t ht.1).2.2.2.2.2.2.2.2.2.1⟩
    have hyw : ∀ t ∈ Icc (stripCut Kh innerC0 (Pstar (famA K K' ν β)))
        (hotXe Re (calW β + 2 * h) (chartB ρ β Kc)),
        |asmW K K' β ν (mZero K K' β ν) t - (calW β + 2 * h) + 2 * log t| ≤ 55 :=
      fun t ht => hy55 t ht.1 h hh
    have hEb : exp (asmW K K' β ν (mZero K K' β ν) (stripCut Kh innerC0 (Pstar (famA K K' ν β)))) ≤
        6 * Pstar (famA K K' ν β) ^ 2 := by
      obtain ⟨-, b2, -⟩ := hbd _ hcut
      refine b2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ stripCut Kh innerC0 (Pstar (famA K K' ν β)) ^ 2 := by
        have := mul_le_mul hbh1 hbh1 zero_le_one (by linarith)
        simpa [sq] using this
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * Pstar (famA K K' ν β) ^ 2)
      linarith
    have hR := hot_chart_range hρ hbh1 hbh2 hRe hBpos (by norm_num) hBy hBQ hWlow hd hyw hEb
    refine ⟨hXe2, fun x hx => ?_⟩
    obtain ⟨r1, r2, r3, r4, r5⟩ := hR x hx
    refine ⟨r1, r2.trans ?_, r3, r4.trans ?_, r5⟩
    · have : 55 / chartB ρ β Kc ≤ 500 / chartB ρ β Kc :=
        div_le_div_of_nonneg_right (by norm_num) hBpos.le
      linarith
    · have := sq_nonneg (Pstar (famA K K' ν β))
      linarith

end ThermoBlowup
