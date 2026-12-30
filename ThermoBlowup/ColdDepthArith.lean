/-
# Pointwise estimates for Theorem `coldtrajv5:depth`

Pure real-variable lemmas used in the proof of Theorem `coldtrajv5:depth` for the constructed
family:

* `eventually_poly_le_rpow`: `C a^k ≤ β^κ` for all large `β`, uniformly in `0 ≤ a ≤ 3 log β`;
* `cold_small_arith`: the time variation of the barrier field and `εZ` are at most `m/2`
  (the step "`|Z_s| + |ε|Z = o(MΔ)`");
* `cold_exponent_bound`: `|w + Q_B(y_h + w)| ≤ (1 + d)/2` when `|w| ≤ (1 + d)/4`,
  `|y_h| ≤ 7 + d` and `B` is large against `P_b`
  (`|y_h + v|/B = o(1)`, `|Q_B(y_h + v)| ≤ C|y_h + v|²/B = o(1)(1 + d)`);
* `cold_reaction_bound`, `cold_reaction_rpow`: `|𝔑| ≤ 4(C + 1)P_b³e^{-d/2}`, and
  `≤ 4(C + 1)e⁸P_b^{-(J+1)}` once `d ≥ K_c log P_b − 16`, `K_c ≥ 2J + 8`
  (`|𝔑| ≤ N(a)P³exp[−(1 − o(1))d]`);
* `rawExp_lipschitz`: the reaction factor `e^{v + Q_B(y_h + v)}` is Lipschitz in `v` on bounded
  sets, uniformly for `B` in a compact subset of `(0, ∞)` and bounded `y_h`.
-/
import ThermoBlowup.ColdRawFamily
import ThermoBlowup.ChartStated
import ThermoBlowup.ColdTraj

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `C a^k ≤ β^κ` for all large `β`, uniformly in `0 ≤ a ≤ 3 log β`. -/
lemma eventually_poly_le_rpow (C : ℝ) (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ β in atTop, ∀ a : ℝ, 0 ≤ a → a ≤ 3 * log β → C * a ^ k ≤ β ^ κ := by
  have h1 := polylog_le_rpow 3 (by norm_num) k (half_pos hκ)
  have h2 : ∀ᶠ β : ℝ in atTop, |C| ≤ β ^ (κ / 2) :=
    (tendsto_rpow_atTop (half_pos hκ)).eventually_ge_atTop |C|
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with β hb1 hb2 hβ a ha0 ha
  have h3 : a ^ k ≤ (1 + 3 * log β) ^ k := pow_le_pow_left₀ ha0 (by linarith) k
  have h4 : 0 ≤ a ^ k := pow_nonneg ha0 k
  calc C * a ^ k ≤ |C| * a ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) h4
    _ ≤ β ^ (κ / 2) * β ^ (κ / 2) := mul_le_mul hb2 (h3.trans hb1) h4 (Real.rpow_nonneg hβ.le _)
    _ = β ^ κ := by rw [← Real.rpow_add hβ]; congr 1; ring

/-- **The time variation of the barrier field** is at most `m/2`. -/
lemma cold_small_arith {m m' α' ζ' ε e μ a Pb G0 φζ Kc N p : ℝ} {n : ℕ} (hm : 0 ≤ m)
    (he : 0 ≤ e) (hμ : 0 ≤ μ) (ha : 1 ≤ a) (haP : a ≤ Pb) (hKc : 0 ≤ Kc) (hp : 0 ≤ p)
    (hG0 : 0 ≤ G0) (hG0P : G0 ≤ 3 * Pb) (hφ0 : 0 ≤ φζ) (hφP : φζ ≤ 4 * Pb)
    (hα' : |α'| ≤ 3 * e) (hζ' : |ζ'| ≤ 3 * e * (2 * Kc * a) / Pb)
    (hm' : |m'| ≤ (3 * n + p) * e * m) (hε : |ε| ≤ e + 3 * μ)
    (hN : N = 12 * n + 4 * p + 24 * Kc + 12)
    (hsmall : (e + μ) * Pb * N ≤ 1 / 2) :
    (|m'| + |ε| * m) * (1 + G0) + m * (|α'| / 2 * G0 + |ζ'| * φζ) ≤ m / 2 := by
  have hPb : 0 < Pb := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (|m'| + |ε| * m) * (1 + G0) ≤ ((3 * n + p) * e + (e + 3 * μ)) * m * (4 * Pb) := by
    have a1 : |m'| + |ε| * m ≤ ((3 * n + p) * e + (e + 3 * μ)) * m := by
      have := mul_le_mul_of_nonneg_right hε hm
      linarith
    have a2 : 1 + G0 ≤ 4 * Pb := by linarith
    exact mul_le_mul a1 a2 (by linarith) (by positivity)
  have h2 : |α'| / 2 * G0 ≤ 3 * e / 2 * (3 * Pb) :=
    mul_le_mul (by linarith) hG0P hG0 (by positivity)
  have h3 : |ζ'| * φζ ≤ 3 * e * (2 * Kc * a) / Pb * (4 * Pb) :=
    mul_le_mul hζ' hφP hφ0 (by positivity)
  have e3 : 3 * e * (2 * Kc * a) / Pb * (4 * Pb) = 24 * e * Kc * a := by
    field_simp
    ring
  have h4 : 24 * e * Kc * a ≤ 24 * e * Kc * Pb :=
    mul_le_mul_of_nonneg_left haP (by positivity)
  have h5 : m * (|α'| / 2 * G0 + |ζ'| * φζ) ≤ m * (9 / 2 * e * Pb + 24 * e * Kc * Pb) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have h6 : ((3 * n + p) * e + (e + 3 * μ)) * m * (4 * Pb) + m * (9 / 2 * e * Pb + 24 * e * Kc * Pb)
      ≤ m * ((e + μ) * Pb * N) := by
    rw [hN]
    have a3 : 0 ≤ m * (e * Pb) := by positivity
    have a4 : 0 ≤ m * (μ * Pb) := by positivity
    have a5 : 0 ≤ m * (μ * Pb) * n := by positivity
    have a6 : 0 ≤ m * (μ * Pb) * p := by positivity
    have a7 : 0 ≤ m * (μ * Pb) * Kc := by positivity
    nlinarith
  have h7 : m * ((e + μ) * Pb * N) ≤ m * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hm
  linarith

/-- **The reaction exponent is small against the depth**: `|w + Q_B(y_h + w)| ≤ (1 + d)/2`. -/
lemma cold_exponent_bound {ρ B yh w d Pb Kq : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hd0 : 0 ≤ d)
    (hw : |w| ≤ (1 + d) / 4) (hyh : |yh| ≤ 7 + d) (hdPb : d ≤ Pb + 10) (hPb : 10 ^ 8 ≤ Pb)
    (hKq : Kq = ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)))
    (hBP : 128 * Kq * Pb ≤ B) (hBP' : 6 * Pb ≤ ρ * B) :
    |w + (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - (yh + w))| ≤ (1 + d) / 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hKq0 : 0 ≤ Kq := by
    rw [hKq]
    have : 0 ≤ (1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2) := by positivity
    exact mul_nonneg (mul_nonneg hρ0.le (by linarith)) this
  have hz : |yh + w| ≤ 8 + 2 * d := by
    have := abs_add_le yh w
    linarith
  have hz2 : |yh + w| ≤ ρ * B / 2 := by linarith
  have hQ := QB_bound hρ hB hz2
  rw [← hKq] at hQ
  have hzsq : (yh + w) ^ 2 ≤ 32 * Pb * (1 + d) := by
    have h1 : (yh + w) ^ 2 = |yh + w| ^ 2 := (sq_abs _).symm
    rw [h1]
    have h2 : |yh + w| ^ 2 ≤ (8 + 2 * d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    nlinarith
  have hρ2 : 1 ≤ ρ ^ 2 := by nlinarith
  have hQ2 : Kq * (yh + w) ^ 2 / (ρ ^ 2 * B) ≤ (1 + d) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Kq * (yh + w) ^ 2 ≤ Kq * (32 * Pb * (1 + d)) :=
      mul_le_mul_of_nonneg_left hzsq hKq0
    have h2 : Kq * (32 * Pb * (1 + d)) = (128 * Kq * Pb) * ((1 + d) / 4) := by ring
    have h3 : (128 * Kq * Pb) * ((1 + d) / 4) ≤ B * ((1 + d) / 4) :=
      mul_le_mul_of_nonneg_right hBP (by linarith)
    have h4 : B * ((1 + d) / 4) ≤ ρ ^ 2 * B * ((1 + d) / 4) := by
      have : B ≤ ρ ^ 2 * B := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith [mul_comm ((1 + d) / 4) (ρ ^ 2 * B)]
  have := abs_add_le w (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - (yh + w))
  linarith

/-- **The reaction on the cold interval**: `|E(Φe^R − f)| ≤ 4(C + 1)P_b³e^{−d/2}`. -/
lemma cold_reaction_bound {E Φ f R d Pb β Cf : ℝ} (hd0 : 0 ≤ d) (hR : |R| ≤ (1 + d) / 2)
    (hE0 : 0 ≤ E) (hE : E ≤ 2 * Pb ^ 2 * exp (-d)) (hf0 : 0 ≤ f) (hf : f ≤ 2 * β)
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ Cf * β) (hβ0 : 0 < β) (hβP : β ≤ Pb) (hCf : 0 ≤ Cf) :
    |E * (Φ * exp R - f)| ≤ 4 * (Cf + 1) * Pb ^ 3 * exp (-(d / 2)) := by
  have hPb : 0 < Pb := by linarith
  have heR : exp R ≤ 2 * exp (d / 2) := by
    have h1 : R ≤ 1 / 2 + d / 2 := by linarith [le_abs_self R]
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h6 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    calc exp R ≤ exp (1 / 2 + d / 2) := exp_le_exp.mpr h1
      _ = exp (1 / 2) * exp (d / 2) := exp_add _ _
      _ ≤ 2 * exp (d / 2) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  have hed : exp (-d) * exp (d / 2) = exp (-(d / 2)) := by
    rw [← exp_add]; congr 1; ring
  have hed2 : exp (-d) ≤ exp (-(d / 2)) := exp_le_exp.mpr (by linarith)
  have h1 : |Φ * exp R - f| ≤ Cf * β * (2 * exp (d / 2)) + 2 * β := by
    have a1 : |Φ * exp R - f| ≤ Φ * exp R + f := by
      rw [abs_le]
      constructor <;> nlinarith [exp_pos R, mul_nonneg hΦ0 (exp_pos R).le]
    have a2 : Φ * exp R ≤ Cf * β * (2 * exp (d / 2)) :=
      mul_le_mul hΦ heR (exp_pos _).le (by positivity)
    linarith
  rw [abs_mul, abs_of_nonneg hE0]
  have h2 : E * |Φ * exp R - f| ≤
      2 * Pb ^ 2 * exp (-d) * (Cf * β * (2 * exp (d / 2)) + 2 * β) :=
    mul_le_mul hE h1 (abs_nonneg _) (by positivity)
  have h3 : 2 * Pb ^ 2 * exp (-d) * (Cf * β * (2 * exp (d / 2)) + 2 * β) =
      4 * Pb ^ 2 * β * (Cf * (exp (-d) * exp (d / 2)) + exp (-d)) := by ring
  rw [h3, hed] at h2
  have h4 : 4 * Pb ^ 2 * β * (Cf * exp (-(d / 2)) + exp (-d)) ≤
      4 * Pb ^ 2 * Pb * (Cf * exp (-(d / 2)) + exp (-(d / 2))) := by
    have a1 : 4 * Pb ^ 2 * β ≤ 4 * Pb ^ 2 * Pb := mul_le_mul_of_nonneg_left hβP (by positivity)
    have a2 : Cf * exp (-(d / 2)) + exp (-d) ≤ Cf * exp (-(d / 2)) + exp (-(d / 2)) := by
      linarith
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  calc E * |Φ * exp R - f| ≤ 4 * Pb ^ 2 * Pb * (Cf * exp (-(d / 2)) + exp (-(d / 2))) :=
        h2.trans h4
    _ = 4 * (Cf + 1) * Pb ^ 3 * exp (-(d / 2)) := by ring

/-- `4(C + 1)P_b³e^{−d/2} ≤ 4(C + 1)e⁸P_b^{−(J+1)}` once `d ≥ K_c log P_b − 16` and
`K_c ≥ 2J + 8`. -/
lemma cold_reaction_rpow {d Pb Cf Kc J : ℝ} (hPb : 1 ≤ Pb) (hCf : 0 ≤ Cf)
    (hd : Kc * log Pb - 16 ≤ d) (hKc : 2 * J + 8 ≤ Kc) :
    4 * (Cf + 1) * Pb ^ 3 * exp (-(d / 2)) ≤ 4 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1)) := by
  have hPb0 : 0 < Pb := by linarith
  have hl : 0 ≤ log Pb := Real.log_nonneg hPb
  have h1 : exp (-(d / 2)) ≤ exp 8 * Pb ^ (-(J + 4)) := by
    rw [Real.rpow_def_of_pos hPb0, ← exp_add]
    apply exp_le_exp.mpr
    nlinarith
  have h2 : Pb ^ 3 * Pb ^ (-(J + 4)) = Pb ^ (-(J + 1)) := by
    rw [← Real.rpow_natCast Pb 3, ← Real.rpow_add hPb0]
    congr 1
    push_cast
    ring
  calc 4 * (Cf + 1) * Pb ^ 3 * exp (-(d / 2))
      ≤ 4 * (Cf + 1) * Pb ^ 3 * (exp 8 * Pb ^ (-(J + 4))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * (Cf + 1) * exp 8 * (Pb ^ 3 * Pb ^ (-(J + 4))) := by ring
    _ = 4 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1)) := by rw [h2]

/-- The reaction factor with an integer exponent. -/
lemma rawExp_natCast (ρ : ℕ) (B yh w : ℝ) :
    rawExp (ρ : ℝ) B yh w = exp (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh) := by
  unfold rawExp
  rw [Real.rpow_natCast]
  congr 1
  ring

/-- **The reaction factor is locally Lipschitz in `v`**, uniformly for `B ∈ [B₁, B₂]`,
`B₁ > 0`, and `|y_h| ≤ Y`. -/
lemma rawExp_lipschitz {ρ : ℕ} (hρ : 1 ≤ ρ) {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ Y R : ℝ) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧ ∀ B yh w₁ w₂ : ℝ, B₁ ≤ B → B ≤ B₂ → |yh| ≤ Y → |w₁| ≤ R → |w₂| ≤ R →
      |rawExp (ρ : ℝ) B yh w₁ - rawExp (ρ : ℝ) B yh w₂| ≤ Lip * |w₁ - w₂| := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + (|Y| + |R|) / (ρ * B₁) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨exp (|B₂| * (q ^ ρ + 1) + |Y|) * q ^ (ρ - 1), by positivity, ?_⟩
  intro B yh w₁ w₂ hB1 hB2 hyh hw₁ hw₂
  have hB0 : 0 < B := lt_of_lt_of_le hB₁ hB1
  have hder : ∀ w : ℝ, HasDerivAt (fun w => rawExp (ρ : ℝ) B yh w)
      (exp (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh) *
        (1 + (yh + w) / (ρ * B)) ^ (ρ - 1)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => 1 + (yh + w) / (ρ * B)) (1 / (ρ * B)) w := by
      have := (((hasDerivAt_id w).const_add yh).div_const (ρ * B)).const_add 1
      simpa using this
    have h2 := h1.pow ρ
    have h3 : HasDerivAt (fun w : ℝ => B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh)
        ((1 + (yh + w) / (ρ * B)) ^ (ρ - 1)) w := by
      have := ((h2.sub_const 1).const_mul B).sub_const yh
      refine this.congr_deriv ?_
      field_simp
    have h4 := h3.exp
    have e : (fun w => rawExp (ρ : ℝ) B yh w) =
        fun w => exp (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh) :=
      funext fun w => rawExp_natCast ρ B yh w
    rw [e]
    exact h4
  have hbound : ∀ w ∈ Icc (-R) R, ‖exp (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh) *
      (1 + (yh + w) / (ρ * B)) ^ (ρ - 1)‖ ≤ exp (|B₂| * (q ^ ρ + 1) + |Y|) * q ^ (ρ - 1) := by
    intro w hw
    have hwR : |w| ≤ R := abs_le.mpr hw
    have hz : |yh + w| ≤ |Y| + |R| := by
      have := abs_add_le yh w
      linarith [le_abs_self Y, le_abs_self R]
    have ht : |(yh + w) / (ρ * B)| ≤ (|Y| + |R|) / (ρ * B₁) := by
      rw [abs_div, abs_of_pos (mul_pos hρ0 hB0)]
      have h1 : (|Y| + |R|) / (ρ * B) ≤ (|Y| + |R|) / (ρ * B₁) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hρ0 hB₁)
          (mul_le_mul_of_nonneg_left hB1 hρ0.le)
      exact (div_le_div_of_nonneg_right hz (mul_pos hρ0 hB0).le).trans h1
    have h1q : |1 + (yh + w) / (ρ * B)| ≤ q := by
      rw [hq]
      have := abs_add_le 1 ((yh + w) / (ρ * B))
      rw [abs_one] at this
      linarith
    have hpow : (1 + (yh + w) / (ρ * B)) ^ ρ ≤ q ^ ρ :=
      (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1q ρ)
    have hpow1 : |(1 + (yh + w) / (ρ * B)) ^ (ρ - 1)| ≤ q ^ (ρ - 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1q (ρ - 1)
    have hqρ : 0 ≤ q ^ ρ := pow_nonneg hq0 ρ
    have hexp : B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - yh ≤ |B₂| * (q ^ ρ + 1) + |Y| := by
      have a1 : B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) ≤ B * q ^ ρ := by
        have : (1 + (yh + w) / (ρ * B)) ^ ρ - 1 ≤ q ^ ρ := by linarith
        exact mul_le_mul_of_nonneg_left this hB0.le
      have a2 : B * q ^ ρ ≤ |B₂| * q ^ ρ :=
        mul_le_mul_of_nonneg_right (hB2.trans (le_abs_self _)) hqρ
      have a3 : -yh ≤ |Y| := (neg_le_abs yh).trans (hyh.trans (le_abs_self Y))
      have a4 : 0 ≤ |B₂| := abs_nonneg _
      nlinarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr hexp) hpow1 (abs_nonneg _) (exp_pos _).le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hder w).hasDerivWithinAt) hbound (convex_Icc (-R) R) (abs_le.mp hw₂)
    (abs_le.mp hw₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this

set_option maxHeartbeats 1600000 in
/-- **The forcing of the raw temperature equation on the cold interval**, as arithmetic
(`(coldtrajv5:forcing)` and `(coldtrajv5:smallreaction)`): with `m = C_M a^n β^{1−p}`,
`𝒥 = 1 + x²/m̄`, `y_h = (w_f − 𝒲) − d − 2h`, and any `w` with `|w| ≤ m(1 + G)`,
`|cF_{a,v} + εy_h − eẇ₀ + L𝔑(w)| ≤ (m/2)𝒥`, `|𝔑(w)| ≤ 4(C + 1)e⁸P_b^{−(J+1)}`,
`|y_h + w| ≤ 3P_b` and `|w| ≤ (1 + d)/4`. -/
lemma cold_forcing_arith {ρ a Pb β L μ d yh wmc w E Φf f xw wdβ b h c e 𝒥 Cg CM Cf CMm M0 J Kc B
    Kq D1 Dp G : ℝ} {Dg DM n : ℕ}
    (hρ : 1 ≤ ρ) (hL0 : 0 ≤ L) (hL2 : L ≤ 2) (ha : 50000 ≤ a) (hPb : 10 ^ 8 ≤ Pb) (hβ0 : 0 < β)
    (hβP : β ≤ Pb) (hPβa : Pb ≤ 2 * β * a) (hμ : 0 < μ) (hD1 : 0 < D1) (hDp : 0 ≤ Dp)
    (hDpβ : Dp * β = D1)
    (hd0 : 0 ≤ d) (hdlow : Kc * log Pb - 16 ≤ d) (hdup : d ≤ Pb + 10) (hKcJ : 2 * J + 8 ≤ Kc)
    (hG40 : 1 + G ≤ 40 * (1 + d))
    (hw : |w| ≤ CMm * a ^ n * D1 * (1 + G))
    (hyh : yh = wmc - d - 2 * h) (hwmc : |wmc| ≤ 5)
    (hE0 : 0 ≤ E) (hE : E ≤ 2 * Pb ^ 2 * exp (-d)) (hf0 : 0 ≤ f) (hf : f ≤ 2 * β)
    (hΦ0 : 0 ≤ Φf) (hΦ : Φf ≤ Cf * β) (hCf : 0 ≤ Cf)
    (h𝒥 : 1 ≤ 𝒥) (hxw : |xw| ≤ 2 * a * (𝒥 - 1)) (hwd : |wdβ| ≤ 300 * Pb)
    (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM) (hM00 : 0 ≤ M0) (hM0 : M0 ≤ CM * a ^ DM)
    (hg : |b| + |h| + |c| ≤ Cg * a ^ Dg * (M0 * D1))
    (he0 : 0 ≤ e) (he : e ≤ Cg * a ^ Dg * Dp)
    (S1 : Cg * CM * a ^ (Dg + DM + 1) * D1 ≤ 1) (S4 : 6 * (μ * Pb) ≤ D1)
    (S5 : 8 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1)) ≤ D1) (S6 : 160 * (CMm * a ^ n * D1) ≤ 1)
    (hB : 0 < B) (hKq : Kq = ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)))
    (S7a : 128 * Kq * Pb ≤ B) (S7b : 6 * Pb ≤ ρ * B)
    (hn : Dg + DM + 1 ≤ n) (hCMm : 2 * (2 * Cg * CM + 604 * Cg + 2) ≤ CMm) :
    |c * (-xw - 2) + (e + (1 + 2 * b) * μ) * yh - e * wdβ +
        L * (E * (Φf * rawExp ρ B yh w - f))| ≤ CMm * a ^ n * D1 / 2 * 𝒥 ∧
      |E * (Φf * rawExp ρ B yh w - f)| ≤ 4 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1)) ∧
      |yh + w| ≤ 3 * Pb ∧ |w| ≤ (1 + d) / 4 := by
  have ha0 : 0 < a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hPb0 : 0 < Pb := by linarith
  have hCMm0 : 0 ≤ CMm := by
    have := mul_nonneg hCg hCM
    linarith
  have han : 0 < a ^ n := pow_pos ha0 n
  have hm0 : 0 ≤ CMm * a ^ n * D1 := by positivity
  -- the amplitude is small against the depth
  have hw4 : |w| ≤ (1 + d) / 4 := by
    have h1 : CMm * a ^ n * D1 * (1 + G) ≤ CMm * a ^ n * D1 * (40 * (1 + d)) :=
      mul_le_mul_of_nonneg_left hG40 hm0
    have h2 : CMm * a ^ n * D1 * (40 * (1 + d)) = 160 * (CMm * a ^ n * D1) * ((1 + d) / 4) := by
      ring
    have h3 : 160 * (CMm * a ^ n * D1) * ((1 + d) / 4) ≤ 1 * ((1 + d) / 4) :=
      mul_le_mul_of_nonneg_right S6 (by linarith)
    linarith
  -- the gauge is small
  have hgk : Cg * a ^ Dg * (M0 * D1) * a ≤ Cg * CM * a ^ (Dg + DM + 1) * D1 := by
    have h1 : Cg * a ^ Dg * (M0 * D1) ≤ Cg * a ^ Dg * (CM * a ^ DM * D1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM0 hD1.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
    have h3 : Cg * a ^ Dg * (CM * a ^ DM * D1) * a = Cg * CM * a ^ (Dg + DM + 1) * D1 := by ring
    linarith
  have hg' : Cg * a ^ Dg * (M0 * D1) ≤ 1 / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have hinv : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have hb1 : |b| ≤ 1 := by linarith [abs_nonneg h, abs_nonneg c]
  have hh1 : |h| ≤ 1 := by linarith [abs_nonneg b, abs_nonneg c]
  have hcg : |c| ≤ Cg * a ^ Dg * (M0 * D1) := by linarith [abs_nonneg b, abs_nonneg h]
  -- the reference argument
  have hyh' : |yh| ≤ 7 + d := by
    rw [hyh, abs_le]
    obtain ⟨w1, w2⟩ := abs_le.mp hwmc
    obtain ⟨h1, h2⟩ := abs_le.mp hh1
    constructor <;> linarith
  -- the exponent and the reaction
  have hR := cold_exponent_bound hρ hB hd0 hw4 hyh' hdup hPb hKq S7a S7b
  have hreact : |E * (Φf * rawExp ρ B yh w - f)| ≤ 4 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1)) := by
    have h1 := cold_reaction_bound (R := w + (B * ((1 + (yh + w) / (ρ * B)) ^ ρ - 1) - (yh + w)))
      hd0 hR hE0 hE hf0 hf hΦ0 hΦ hβ0 hβP hCf
    exact h1.trans (cold_reaction_rpow (by linarith) hCf hdlow hKcJ)
  refine ⟨?_, hreact, ?_, hw4⟩
  · -- the forcing
    have t1 : |c * (-xw - 2)| ≤ 2 * (Cg * CM * a ^ (Dg + DM + 1) * D1) * 𝒥 := by
      rw [abs_mul]
      have h1 : |-xw - 2| ≤ 2 * a * 𝒥 := by
        have := abs_sub (-xw) 2
        rw [abs_neg, abs_two] at this
        linarith
      calc |c| * |-xw - 2| ≤ Cg * a ^ Dg * (M0 * D1) * (2 * a * 𝒥) :=
            mul_le_mul hcg h1 (abs_nonneg _) (by positivity)
        _ = 2 * (Cg * a ^ Dg * (M0 * D1) * a) * 𝒥 := by ring
        _ ≤ 2 * (Cg * CM * a ^ (Dg + DM + 1) * D1) * 𝒥 :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hePb : e * Pb ≤ 2 * (Cg * a ^ (Dg + 1) * D1) := by
      have h1 : e * Pb ≤ Cg * a ^ Dg * Dp * (2 * β * a) :=
        mul_le_mul he hPβa hPb0.le (by positivity)
      have h2 : Cg * a ^ Dg * Dp * (2 * β * a) = 2 * (Cg * a ^ (Dg + 1) * (Dp * β)) := by ring
      rw [h2, hDpβ] at h1
      exact h1
    have t2 : |(e + (1 + 2 * b) * μ) * yh| ≤ (e + 3 * μ) * (2 * Pb) := by
      rw [abs_mul]
      have h1 : |e + (1 + 2 * b) * μ| ≤ e + 3 * μ := by
        obtain ⟨b1, b2⟩ := abs_le.mp hb1
        have hbμ1 : b * μ ≤ 1 * μ := mul_le_mul_of_nonneg_right b2 hμ.le
        have hbμ2 : -1 * μ ≤ b * μ := mul_le_mul_of_nonneg_right b1 hμ.le
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
    have t3 : |e * wdβ| ≤ e * (300 * Pb) := by
      rw [abs_mul, abs_of_nonneg he0]
      exact mul_le_mul_of_nonneg_left hwd he0
    have t4 : |L * (E * (Φf * rawExp ρ B yh w - f))| ≤ D1 := by
      rw [abs_mul, abs_of_nonneg hL0]
      have h1 : L * |E * (Φf * rawExp ρ B yh w - f)| ≤
          2 * (4 * (Cf + 1) * exp 8 * Pb ^ (-(J + 1))) :=
        mul_le_mul hL2 hreact (abs_nonneg _) (by norm_num)
      linarith
    have hk1 : a ^ (Dg + DM + 1) ≤ a ^ n := pow_le_pow_right₀ ha1 hn
    have hk2 : a ^ (Dg + 1) ≤ a ^ n := pow_le_pow_right₀ ha1 (by omega)
    have hk3 : (1 : ℝ) ≤ a ^ n := one_le_pow₀ ha1
    have hsum : |c * (-xw - 2) + (e + (1 + 2 * b) * μ) * yh - e * wdβ +
        L * (E * (Φf * rawExp ρ B yh w - f))| ≤
        |c * (-xw - 2)| + |(e + (1 + 2 * b) * μ) * yh| + |e * wdβ| +
          |L * (E * (Φf * rawExp ρ B yh w - f))| := by
      have a1 := abs_add_le (c * (-xw - 2) + (e + (1 + 2 * b) * μ) * yh - e * wdβ)
        (L * (E * (Φf * rawExp ρ B yh w - f)))
      have a2 := abs_sub (c * (-xw - 2) + (e + (1 + 2 * b) * μ) * yh) (e * wdβ)
      have a3 := abs_add_le (c * (-xw - 2)) ((e + (1 + 2 * b) * μ) * yh)
      linarith
    have hlin : (e + 3 * μ) * (2 * Pb) + e * (300 * Pb) ≤ 604 * (Cg * a ^ (Dg + 1) * D1) + D1 := by
      linarith
    have hCa1 : Cg * CM * a ^ (Dg + DM + 1) * D1 ≤ Cg * CM * a ^ n * D1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 (by positivity)) hD1.le
    have hCa2 : Cg * a ^ (Dg + 1) * D1 ≤ Cg * a ^ n * D1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hCg) hD1.le
    have hD1n : D1 ≤ a ^ n * D1 := le_mul_of_one_le_left hD1.le hk3
    have hfin : 2 * (Cg * CM * a ^ n * D1) * 𝒥 + (604 * (Cg * a ^ n * D1) + a ^ n * D1) +
        a ^ n * D1 ≤ CMm * a ^ n * D1 / 2 * 𝒥 := by
      have hX : 0 ≤ a ^ n * D1 := by positivity
      have h1 : 604 * (Cg * a ^ n * D1) + a ^ n * D1 + a ^ n * D1 ≤
          (604 * Cg + 2) * (a ^ n * D1) * 𝒥 := by
        have : (604 * Cg + 2) * (a ^ n * D1) ≤ (604 * Cg + 2) * (a ^ n * D1) * 𝒥 :=
          le_mul_of_one_le_right (by positivity) h𝒥
        linarith
      have h2 : (2 * Cg * CM + 604 * Cg + 2) * (a ^ n * D1) * 𝒥 ≤
          CMm / 2 * (a ^ n * D1) * 𝒥 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hX) (by linarith)
      linarith
    have t1' : |c * (-xw - 2)| ≤ 2 * (Cg * CM * a ^ n * D1) * 𝒥 :=
      t1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    linarith
  · have := abs_add_le yh w
    linarith

end ThermoBlowup
