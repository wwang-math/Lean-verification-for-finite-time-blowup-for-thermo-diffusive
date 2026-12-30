/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` at a general strip width `M` for a row: scaling, the regime, and the
sizes of the direct inputs.

* `RowODE.smul`, `RowGrowth.smul`: the adjoint system and the qualitative growth are linear, so a
  row may be normalized by `‖ψ‖`.
* `regime_of_hypM`, `mu_le_one_of_hypM`: under `DirectHypM` and `P ≥ D_M(a + 1)¹²`, the standing
  regime holds and `μ ≤ 1`.
* `thmB_X_le`: for a normalized row, `X ≤ 480|λ| + 1440C_q P^{1-M/2}` (`P^{1-M/2} = Pe^{-Z/2}`).
-/
import ThermoBlowup.ThmBAsymM

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Scale

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- The real adjoint system is linear. -/
lemma RowODE.smul (R : RowODE a ν lam μ E F u u' v v') (c : ℝ) :
    RowODE a ν lam μ E F (fun x => c * u x) (fun x => c * u' x) (fun x => c * v x)
      (fun x => c * v' x) where
  du x hx := (R.du x hx).const_mul c
  dv x hx := (R.dv x hx).const_mul c
  du' x hx := ((R.du' x hx).const_mul c).congr_deriv (by ring)
  dv' x hx := ((R.dv' x hx).const_mul c).congr_deriv (by ring)
  cu := continuousOn_const.mul R.cu
  cv := continuousOn_const.mul R.cv
  cu' := continuousOn_const.mul R.cu'
  cv' := continuousOn_const.mul R.cv'
  u'0 := by simp [R.u'0]
  v'0 := by simp [R.v'0]

/-- The qualitative growth is preserved by scaling. -/
lemma RowGrowth.smul (G : RowGrowth a ν u u' v v') (c : ℝ) :
    RowGrowth a ν (fun x => c * u x) (fun x => c * u' x) (fun x => c * v x)
      (fun x => c * v' x) where
  lin := by
    obtain ⟨C, hC⟩ := G.lin
    refine ⟨|c| * C, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hC x hx
    have hc := abs_nonneg c
    simp only [abs_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hc
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hc
  limv := by
    have := G.limv.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  limu := by
    have := G.limu.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring

end Scale

section Regime

variable {Mc a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- `D_M ≥ 10³⁰`. -/
lemma thmBD_ge {K : ℝ} (hMc : 100 ≤ Mc) (hK : 0 ≤ K) (hCq : 0 ≤ Cq) :
    10 ^ 30 ≤ thmBD Mc K Cq := by
  have := (thmBQ_facts hMc hK hCq).1
  unfold thmBD; nlinarith

/-- **The standing regime** under `DirectHypM` once `P ≥ D_M(a + 1)¹²`. -/
lemma regime_of_hypM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {K : ℝ} (hMc : 100 ≤ Mc)
    (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) : Regime a ν P := by
  have hD := thmBD_ge hMc hK hCq
  have ha := H.ha
  have hA : 1 ≤ (a + 1) ^ 12 := one_le_pow₀ (by linarith)
  have hPA : 10 ^ 30 * (a + 1) ^ 12 ≤ P :=
    le_trans (mul_le_mul_of_nonneg_right hD (by positivity)) hPbig
  have hP0 : 0 < P := by nlinarith
  refine ⟨ha, H.hν1, H.hν2, ?_, by nlinarith, hPA⟩
  calc log P ≤ log (exp a) := Real.log_le_log hP0 H.hPa.2
    _ = a := Real.log_exp a

/-- `μ ≤ 1` (and `μ ≥ 0`) under `DirectHypM` once `P ≥ D_M(a + 1)¹²`. -/
lemma mu_le_one_of_hypM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {K : ℝ}
    (hMc : 100 ≤ Mc) (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    0 ≤ μ ∧ μ ≤ 1 := by
  have h := regime_of_hypM H hMc hK hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [H.hν2]
  have hrp : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  rw [Real.rpow_neg_one] at hrp
  have hpos : 0 < P ^ (-(1 / ν)) := Real.rpow_pos_of_pos hP0 _
  refine ⟨le_trans (by positivity) H.hμ.1, ?_⟩
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have h6 : a ^ 6 ≤ (a + 1) ^ 12 := by
    calc a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
      _ ≤ (a + 1) ^ 12 := pow_le_pow_right₀ hA1 (by norm_num)
  have hPA := h.hPA
  have h1 : 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) ≤ 10 ^ 5 * a ^ 6 * P⁻¹ :=
    mul_le_mul_of_nonneg_left hrp (by positivity)
  have h2 : 10 ^ 5 * a ^ 6 * P⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP0]; nlinarith
  linarith [H.hμ.2]

/-- `gw a 1 = e^{-a/2}`. -/
lemma gw_one (a : ℝ) : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring

/-- `νPm(1) ≥ 1/240` under `DirectHypM`. -/
lemma nuPm_ge (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') : 1 / 240 ≤ ν * P * gw a 1 := by
  rw [gw_one]
  have h1 := H.hm1.1
  have hν := H.hν1
  have : 0 ≤ P * exp (-(a / 2)) := by linarith
  nlinarith

/-- `P^{1-M/2} = Pe^{-Z/2} ≤ 1/P` (`Z = Mc log P ≥ 4 log P`), and `P³e^{-Z} ≤ Pe^{-Z/2}`. -/
lemma cut_eps_facts (hMc : 100 ≤ Mc) (hP : 1 ≤ P) :
    0 ≤ P * exp (-(Mc * log P) / 2) ∧ P * exp (-(Mc * log P) / 2) ≤ 1 / P ∧
      P ^ 2 * exp (-(Mc * log P)) = (P * exp (-(Mc * log P) / 2)) ^ 2 ∧
      P ^ 3 * exp (-(Mc * log P)) ≤ P * exp (-(Mc * log P) / 2) := by
  have hP0 : 0 < P := by linarith
  have hl := Real.log_nonneg hP
  have hZ : 4 * log P ≤ Mc * log P := mul_le_mul_of_nonneg_right (by linarith) hl
  have e2 : P ^ 2 = exp (2 * log P) := by
    rw [show (2 : ℝ) * log P = log P + log P by ring, Real.exp_add, Real.exp_log hP0]; ring
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hP0]
    calc P * exp (-(Mc * log P) / 2) * P = P ^ 2 * exp (-(Mc * log P) / 2) := by ring
      _ = exp (2 * log P - Mc * log P / 2) := by rw [e2, ← Real.exp_add]; congr 1; ring
      _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · rw [mul_pow, sq (exp (-(Mc * log P) / 2)), ← Real.exp_add]; congr 2; ring
  · calc P ^ 3 * exp (-(Mc * log P)) = P * (P ^ 2 * exp (-(Mc * log P))) := by ring
      _ = P * exp (2 * log P - Mc * log P) := by rw [e2, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ P * exp (-(Mc * log P) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hP0.le
          exact exp_le_exp.mpr (by linarith)

/-- **The size of `X` for a normalized row** (`Np = 1`): `X ≤ 480|λ| + 1440C_qP^{1-M/2}`. -/
lemma thmB_X_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hCq : 0 ≤ Cq)
    {lam : ℝ} :
    clXM Mc a ν P Cq lam 1 ≤ 480 * |lam| + 1440 * Cq * (P * exp (-(Mc * log P) / 2)) := by
  have hden := nuPm_ge H
  have hPl := P_large H.ha H.hPa.1
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨he0, -, -, he3⟩ := cut_eps_facts hMc hP1
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 ≤ ν⁻¹ := by positivity
  unfold clXM
  have hden0 : 0 < ν * P * gw a 1 := by linarith
  rw [div_le_iff₀ hden0]
  have hnum : |lam| * (1 + 1 ^ 2) + Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2)
      ≤ 2 * |lam| + 6 * Cq * (P * exp (-(Mc * log P) / 2)) := by
    have e : Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2) =
        2 * (1 + ν⁻¹) * (Cq * (P ^ 3 * exp (-(Mc * log P)))) := by ring
    rw [e]
    have h1 : Cq * (P ^ 3 * exp (-(Mc * log P))) ≤ Cq * (P * exp (-(Mc * log P) / 2)) :=
      mul_le_mul_of_nonneg_left he3 hCq
    have h2 : 0 ≤ Cq * (P ^ 3 * exp (-(Mc * log P))) := by positivity
    have h3 : 2 * (1 + ν⁻¹) * (Cq * (P ^ 3 * exp (-(Mc * log P)))) ≤
        6 * (Cq * (P * exp (-(Mc * log P) / 2))) := by
      calc 2 * (1 + ν⁻¹) * (Cq * (P ^ 3 * exp (-(Mc * log P)))) ≤
            6 * (Cq * (P ^ 3 * exp (-(Mc * log P)))) :=
            mul_le_mul_of_nonneg_right (by linarith) h2
        _ ≤ 6 * (Cq * (P * exp (-(Mc * log P) / 2))) := by linarith
    norm_num
    linarith
  have hrhs : 0 ≤ 480 * |lam| + 1440 * Cq * (P * exp (-(Mc * log P) / 2)) := by positivity
  calc |lam| * (1 + 1 ^ 2) + Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2) ≤
        2 * |lam| + 6 * Cq * (P * exp (-(Mc * log P) / 2)) := hnum
    _ = (480 * |lam| + 1440 * Cq * (P * exp (-(Mc * log P) / 2))) * (1 / 240) := by ring
    _ ≤ (480 * |lam| + 1440 * Cq * (P * exp (-(Mc * log P) / 2))) * (ν * P * gw a 1) :=
        mul_le_mul_of_nonneg_left hden hrhs

end Regime

section RowArith

/-- The base of the polynomial bounds, `Y = (1 + M₁₀)(1 + M₄)M_c(1 + K)(1 + C_q)(a + 1)`. -/
noncomputable def thmBY (Mc K Cq a : ℝ) : ℝ :=
  (1 + clM10) * (1 + clM4) * Mc * (1 + K) * (1 + Cq) * (a + 1)

lemma thmBY_facts {Mc K Cq a : ℝ} (hMc : 100 ≤ Mc) (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (ha : 0 ≤ a) :
    1 ≤ thmBY Mc K Cq a ∧ 1 + clM10 ≤ thmBY Mc K Cq a ∧ 1 + clM4 ≤ thmBY Mc K Cq a ∧
    Mc ≤ thmBY Mc K Cq a ∧ 1 + K ≤ thmBY Mc K Cq a ∧ 1 + Cq ≤ thmBY Mc K Cq a ∧
    a + 1 ≤ thmBY Mc K Cq a := by
  have h10 := clM10_nonneg
  have h4 := clM4_nonneg
  have p1 : 1 ≤ 1 + clM10 := by linarith
  have p2 : 1 ≤ 1 + clM4 := by linarith
  have p3 : 1 ≤ Mc := by linarith
  have p4 : 1 ≤ 1 + K := by linarith
  have p5 : 1 ≤ 1 + Cq := by linarith
  have p6 : 1 ≤ a + 1 := by linarith
  -- the partial products
  set q2 := (1 + clM10) * (1 + clM4) with hq2
  have hq2a : 1 + clM10 ≤ q2 := le_mul_of_one_le_right (by linarith) p2
  have hq2b : 1 + clM4 ≤ q2 := le_mul_of_one_le_left (by linarith) p1
  have hq21 : 1 ≤ q2 := le_trans p1 hq2a
  set q3 := q2 * Mc with hq3
  have hq3a : q2 ≤ q3 := le_mul_of_one_le_right (by linarith) p3
  have hq3b : Mc ≤ q3 := le_mul_of_one_le_left (by linarith) hq21
  have hq31 : 1 ≤ q3 := le_trans hq21 hq3a
  set q4 := q3 * (1 + K) with hq4
  have hq4a : q3 ≤ q4 := le_mul_of_one_le_right (by linarith) p4
  have hq4b : 1 + K ≤ q4 := le_mul_of_one_le_left (by linarith) hq31
  have hq41 : 1 ≤ q4 := le_trans hq31 hq4a
  set q5 := q4 * (1 + Cq) with hq5
  have hq5a : q4 ≤ q5 := le_mul_of_one_le_right (by linarith) p5
  have hq5b : 1 + Cq ≤ q5 := le_mul_of_one_le_left (by linarith) hq41
  have hq51 : 1 ≤ q5 := le_trans hq41 hq5a
  have hY : thmBY Mc K Cq a = q5 * (a + 1) := rfl
  have hq6a : q5 ≤ q5 * (a + 1) := le_mul_of_one_le_right (by linarith) p6
  have hq6b : a + 1 ≤ q5 * (a + 1) := le_mul_of_one_le_left (by linarith) hq51
  rw [hY]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hq6b⟩

/-- The arithmetic of the `S_v` bound (Theorem `directv4:thm:B`(b)). -/
lemma sv_arith {Y sP l X Cq ε Uw cw C1 : ℝ} (hY : 1 ≤ Y) (hsP : 1 ≤ sP) (hl : 0 ≤ l)
    (hX0 : 0 ≤ X) (hX : X ≤ 480 * l + 1440 * Cq * ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hCq0 : 0 ≤ Cq)
    (hCq : Cq ≤ Y) (hUw : Uw ≤ 55 * Y * sP + 4 * Y ^ 2 * X) (hcw0 : 0 ≤ cw)
    (hcw : cw ≤ 12 * Y ^ 2) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ 740 * Y ^ 5) :
    2 * (Uw + cw * (C1 * X)) ≤ 3 * 10 ^ 7 * Y ^ 8 * (sP + l) := by
  have hY0 : 0 ≤ Y := by linarith
  have y27 : Y ^ 2 ≤ Y ^ 7 := pow_le_pow_right₀ hY (by norm_num)
  have y78 : Y ^ 7 ≤ Y ^ 8 := pow_le_pow_right₀ hY (by norm_num)
  have y18 : Y ≤ Y ^ 8 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 8 := pow_le_pow_right₀ hY (by norm_num)
  have hcC : cw * C1 ≤ 8880 * Y ^ 7 := by
    calc cw * C1 ≤ (12 * Y ^ 2) * (740 * Y ^ 5) := mul_le_mul hcw hC1 hC10 (by positivity)
      _ = 8880 * Y ^ 7 := by ring
  have hX' : X ≤ 480 * l + 1440 * Y * sP := by
    have : Cq * ε ≤ Y * sP := mul_le_mul hCq (hε.trans hsP) hε0 hY0
    nlinarith
  have h1 : Uw + cw * (C1 * X) ≤ 55 * Y * sP + 8884 * Y ^ 7 * X := by
    have : cw * (C1 * X) ≤ 8880 * Y ^ 7 * X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcC hX0
    have : 4 * Y ^ 2 * X ≤ 4 * Y ^ 7 * X := by
      apply mul_le_mul_of_nonneg_right _ hX0; linarith
    linarith
  have h2 : 8884 * Y ^ 7 * X ≤ 8884 * Y ^ 7 * (480 * l + 1440 * Y * sP) :=
    mul_le_mul_of_nonneg_left hX' (by positivity)
  have h3 : 8884 * Y ^ 7 * (480 * l + 1440 * Y * sP) =
      4264320 * (Y ^ 7 * l) + 12792960 * (Y ^ 8 * sP) := by ring
  have h4 : Y ^ 7 * l ≤ Y ^ 8 * l := mul_le_mul_of_nonneg_right y78 hl
  have h5 : Y * sP ≤ Y ^ 8 * sP := mul_le_mul_of_nonneg_right y18 (by linarith)
  have e : 3 * 10 ^ 7 * Y ^ 8 * (sP + l) = 30000000 * (Y ^ 8 * sP) + 30000000 * (Y ^ 8 * l) := by
    ring
  have e2 : 55 * Y * sP = 55 * (Y * sP) := by ring
  have hpos : 0 ≤ Y ^ 8 * l := by positivity
  have hsP0 : 0 ≤ sP := by linarith
  have hpos2 : 0 ≤ Y ^ 8 * sP := by positivity
  nlinarith

/-- The arithmetic of the burning bound (Theorem `directv4:thm:B`(a)). -/
lemma burn_arith {Y T Sg cold strip hot : ℝ} (hY : 1 ≤ Y) (hT : 0 ≤ T) (hSg0 : 0 ≤ Sg)
    (hSg : Sg ≤ 7 * 10 ^ 12 * Y ^ 8 * T) (hcold : cold ≤ 18 * Y * T ^ 2)
    (hstrip : strip ≤ 180 * Y ^ 4 * Sg ^ 2)
    (hhot : hot ≤ 43000000 * Y ^ 3 * (3 * Sg ^ 2 + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2)) :
    cold + strip + hot ≤ (10 ^ 17 * Y ^ 10 * T) ^ 2 := by
  have hY0 : 0 ≤ Y := by linarith
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hSg2 : Sg ^ 2 ≤ 49 * 10 ^ 24 * Y ^ 16 * T ^ 2 := by
    have := pow_le_pow_left₀ hSg0 hSg 2
    calc Sg ^ 2 ≤ (7 * 10 ^ 12 * Y ^ 8 * T) ^ 2 := this
      _ = 49 * 10 ^ 24 * Y ^ 16 * T ^ 2 := by ring
  have y : ∀ k : ℕ, k ≤ 20 → Y ^ k * T ^ 2 ≤ Y ^ 20 * T ^ 2 := fun k hk =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hk) hT2
  have t1 : cold ≤ 18 * (Y ^ 20 * T ^ 2) := by
    have := y 1 (by norm_num); rw [pow_one] at this
    have e : 18 * Y * T ^ 2 = 18 * (Y * T ^ 2) := by ring
    linarith
  have t2 : strip ≤ 8820 * 10 ^ 24 * (Y ^ 20 * T ^ 2) := by
    have h1 : 180 * Y ^ 4 * Sg ^ 2 ≤ 180 * Y ^ 4 * (49 * 10 ^ 24 * Y ^ 16 * T ^ 2) :=
      mul_le_mul_of_nonneg_left hSg2 (by positivity)
    have e : 180 * Y ^ 4 * (49 * 10 ^ 24 * Y ^ 16 * T ^ 2) = 8820 * 10 ^ 24 * (Y ^ 20 * T ^ 2) := by
      ring
    linarith
  have t3 : hot ≤ (6321 * 10 ^ 30 + 344 * 10 ^ 14) * (Y ^ 20 * T ^ 2) := by
    have h1 : 3 * Sg ^ 2 + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2 ≤
        3 * (49 * 10 ^ 24 * Y ^ 16 * T ^ 2) + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2 := by linarith
    have h2 : 43000000 * Y ^ 3 * (3 * Sg ^ 2 + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2) ≤
        43000000 * Y ^ 3 * (3 * (49 * 10 ^ 24 * Y ^ 16 * T ^ 2) + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 43000000 * Y ^ 3 * (3 * (49 * 10 ^ 24 * Y ^ 16 * T ^ 2) + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2) =
        6321 * 10 ^ 30 * (Y ^ 19 * T ^ 2) + 344 * 10 ^ 14 * (Y ^ 7 * T ^ 2) := by ring
    have k1 := y 19 (by norm_num)
    have k2 := y 7 (by norm_num)
    have e2 : (6321 * 10 ^ 30 + 344 * 10 ^ 14) * (Y ^ 20 * T ^ 2) =
        6321 * 10 ^ 30 * (Y ^ 20 * T ^ 2) + 344 * 10 ^ 14 * (Y ^ 20 * T ^ 2) := by ring
    nlinarith
  have e : (10 ^ 17 * Y ^ 10 * T) ^ 2 = 10 ^ 34 * (Y ^ 20 * T ^ 2) := by ring
  have hpos : 0 ≤ Y ^ 20 * T ^ 2 := by positivity
  rw [e]
  nlinarith

end RowArith

section RowB

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `√(a/m(1)) ≤ 11(a + 1)√P` under `DirectHypM`. -/
lemma sqrt_a_m1_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') :
    √(a / gw a 1) ≤ 11 * (a + 1) * √P := by
  rw [gw_one]
  have ha0 : 0 < a := by linarith [H.ha]
  have h1 := H.hm1.1
  have hm := exp_pos (-(a / 2))
  have e : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hexp : exp (a / 2) ≤ 120 * P := by nlinarith [exp_pos (a / 2)]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have h2 : a / exp (-(a / 2)) = a * exp (a / 2) := by
    rw [Real.exp_neg, div_inv_eq_mul]
  have h3 : a / exp (-(a / 2)) ≤ (11 * (a + 1)) ^ 2 * P := by
    rw [h2]
    have k : 120 * a ≤ (11 * (a + 1)) ^ 2 := by nlinarith
    calc a * exp (a / 2) ≤ a * (120 * P) := mul_le_mul_of_nonneg_left hexp ha0.le
      _ = (120 * a) * P := by ring
      _ ≤ (11 * (a + 1)) ^ 2 * P := mul_le_mul_of_nonneg_right k hP0.le
  calc √(a / exp (-(a / 2))) ≤ √((11 * (a + 1)) ^ 2 * P) := Real.sqrt_le_sqrt h3
    _ = 11 * (a + 1) * √P := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The common bounds of the closing coefficients in terms of `Y`. -/
lemma thmB_coef_Y (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    clC1M Mc a ν P K ≤ 740 * thmBY Mc K Cq a ^ 5 ∧
    clC2M Mc a ν P K lam ≤ 6 * 10 ^ 12 * thmBY Mc K Cq a ^ 8 / P ^ 2 ∧
    Mc * log P ≤ thmBY Mc K Cq a ^ 2 ∧
    clCwM Mc a ν P ≤ 12 * thmBY Mc K Cq a ^ 2 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have ha0 := h.a0
  have hM4 := clM4_nonneg
  have hMc0 : 0 < Mc := by linarith
  obtain ⟨hY1, -, hY4, hYM, hYK, hYC, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc clC1M Mc a ν P K ≤ 740 * Mc ^ 2 * (1 + K) * (a + 1) ^ 2 := clC1M_le hMc h hK0
      _ ≤ 740 * Y ^ 2 * Y * Y ^ 2 := by gcongr
      _ = 740 * Y ^ 5 := by ring
  · refine (clC2M_le hMc h H.hcut hK0 hlam).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have c1 : 148 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) ≤ 6 * 10 ^ 12 * Y := by nlinarith
    calc 148 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * Mc ^ 2 * (1 + K) * (a + 1) ^ 4 ≤
          (6 * 10 ^ 12 * Y) * Y ^ 2 * Y * Y ^ 4 := by gcongr
      _ = 6 * 10 ^ 12 * Y ^ 8 := by ring
  · calc Mc * log P ≤ Mc * a := cutM_le hMc h
      _ ≤ Y * Y := mul_le_mul hYM (by linarith) ha0.le hY0
      _ = Y ^ 2 := by ring
  · calc clCwM Mc a ν P ≤ 12 * Mc * (a + 1) := clCwM_le hMc h
      _ ≤ 12 * Y * Y := by gcongr
      _ = 12 * Y ^ 2 := by ring

/-- **The `S_v` bound for a normalized row**: `S̄_w ≤ 3·10⁷Y⁸(P^{1/2} + |λ|)`. -/
lemma thmB_sv_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    clSvWM Mc a ν P Cq lam 1 K ≤ 3 * 10 ^ 7 * thmBY Mc K Cq a ^ 8 * (√P + |lam|) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν1 : ν ≤ 1 := H.hν2.le
  have hν0 : 0 < ν := by linarith [H.hν1]
  obtain ⟨hY1, -, -, hYM, hYK, hYC, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨hC1Y, -, hZY, hcwY⟩ := thmB_coef_Y H hMc hK0 hCq hlam hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨he0, he1, -, -⟩ := cut_eps_facts hMc hP1
  have hε1 : P * exp (-(Mc * log P) / 2) ≤ 1 := he1.trans (by rw [div_le_one hP0]; exact hP1)
  have hX := thmB_X_le H hMc hCq (lam := lam)
  have hX0 : 0 ≤ clXM Mc a ν P Cq lam 1 := by
    unfold clXM
    have := gw_pos a 1
    positivity
  have hsP1 : 1 ≤ √P := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  unfold clSvWM
  refine sv_arith hY1 hsP1 (abs_nonneg lam) hX0 hX he0 hε1 hCq (by linarith) ?_
    (clCwM_nonneg' hMc h) hcwY (clC1M_nonneg' hMc h hK0) hC1Y
  unfold clUwM
  have hsq := sqrt_a_m1_le H
  have h1 : 5 * 1 * √(a / gw a 1) ≤ 55 * Y * √P := by
    calc 5 * 1 * √(a / gw a 1) ≤ 5 * 1 * (11 * (a + 1) * √P) := by linarith
      _ = 55 * (a + 1) * √P := by ring
      _ ≤ 55 * Y * √P := by gcongr
  have h2 : 4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam 1 ≤
      4 * Y ^ 2 * clXM Mc a ν P Cq lam 1 := by
    apply mul_le_mul_of_nonneg_right _ hX0
    calc 4 * ν * (Mc * log P) ≤ 4 * 1 * (Mc * log P) := by gcongr
      _ ≤ 4 * Y ^ 2 := by linarith
  linarith

/-- `Σ̄ = C₁X + C₂S ≤ 7·10¹²Y⁸T` with `T = |λ| + P^{-3/2}S + P^{1-M/2}`. -/
lemma thmB_Sg_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S : ℝ}
    (hS0 : 0 ≤ S) :
    0 ≤ clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 + clC2M Mc a ν P K lam * S ∧
    clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 + clC2M Mc a ν P K lam * S ≤
      7 * 10 ^ 12 * thmBY Mc K Cq a ^ 8 *
        (|lam| + S / (P * √P) + P * exp (-(Mc * log P) / 2)) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  obtain ⟨hY1, -, -, -, -, hYC, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨hC1Y, hC2Y, -, -⟩ := thmB_coef_Y H hMc hK0 hCq hlam hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨he0, -, -, -⟩ := cut_eps_facts hMc hP1
  set ε := P * exp (-(Mc * log P) / 2) with hεdef
  have hX := thmB_X_le H hMc hCq (lam := lam)
  have hX0 : 0 ≤ clXM Mc a ν P Cq lam 1 := by
    unfold clXM
    have := gw_pos a 1
    have : 0 < ν := by linarith [H.hν1]
    positivity
  have hC10 := clC1M_nonneg' hMc h hK0 (ν := ν) (a := a)
  have hC20 := clC2M_nonneg' hMc h hK0 (ν := ν) (a := a) (lam := lam)
  have hsP0 : 0 < √P := by positivity
  have hsPP : √P ≤ P := Real.sqrt_le_iff.mpr ⟨hP0.le, by nlinarith⟩
  set T := |lam| + S / (P * √P) + ε with hTdef
  have hSP0 : 0 ≤ S / (P * √P) := by positivity
  have hT0 : 0 ≤ T := by positivity
  refine ⟨by positivity, ?_⟩
  have k1 : clXM Mc a ν P Cq lam 1 ≤ 1440 * Y * T := by
    have a1 : 480 * |lam| ≤ 1440 * (Y * |lam|) := by nlinarith [abs_nonneg lam]
    have a2 : Cq * ε ≤ Y * ε := mul_le_mul_of_nonneg_right (by linarith) he0
    have a3 : Y * |lam| + Y * ε ≤ Y * T := by
      rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hY0; linarith
    have e : 1440 * Y * T = 1440 * (Y * T) := by ring
    have e2 : 1440 * Cq * ε = 1440 * (Cq * ε) := by ring
    linarith
  have k2 : clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 ≤ 1065600 * (Y ^ 8 * T) := by
    calc clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 ≤ (740 * Y ^ 5) * (1440 * Y * T) :=
          mul_le_mul hC1Y k1 hX0 (by positivity)
      _ = 1065600 * (Y ^ 6 * T) := by ring
      _ ≤ 1065600 * (Y ^ 8 * T) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY1 (by norm_num : 6 ≤ 8)) hT0)
          (by norm_num)
  have k4 : S / P ^ 2 ≤ S / (P * √P) := by
    apply div_le_div_of_nonneg_left hS0 (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left hsPP hP0.le
  have k5 : clC2M Mc a ν P K lam * S ≤ 6 * 10 ^ 12 * (Y ^ 8 * T) := by
    calc clC2M Mc a ν P K lam * S ≤ (6 * 10 ^ 12 * Y ^ 8 / P ^ 2) * S :=
          mul_le_mul_of_nonneg_right hC2Y hS0
      _ = 6 * 10 ^ 12 * Y ^ 8 * (S / P ^ 2) := by ring
      _ ≤ 6 * 10 ^ 12 * Y ^ 8 * T := by
          apply mul_le_mul_of_nonneg_left (k4.trans (by linarith [abs_nonneg lam])) (by positivity)
      _ = 6 * 10 ^ 12 * (Y ^ 8 * T) := by ring
  have : 0 ≤ Y ^ 8 * T := by positivity
  have e : 7 * 10 ^ 12 * Y ^ 8 * T = 7 * 10 ^ 12 * (Y ^ 8 * T) := by ring
  linarith

/-- The cold piece: `C_qP²e^{-Z}(1 + L)²·2 ≤ 18YT²`. -/
lemma thmB_cold_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {T : ℝ}
    (hT : P * exp (-(Mc * log P) / 2) ≤ T) :
    Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ^ 2 * (2 * 1 ^ 2) ≤
      18 * thmBY Mc K Cq a * T ^ 2 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP1 := h.P1
  have ha0 := h.a0
  obtain ⟨hY1, -, -, -, -, hYC, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨he0, -, he2, -⟩ := cut_eps_facts hMc hP1
  have e : Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ^ 2 * (2 * 1 ^ 2) =
      2 * (1 + ν⁻¹) ^ 2 * (Cq * (P * exp (-(Mc * log P) / 2)) ^ 2) := by
    rw [mul_assoc Cq, he2]; ring
  rw [e]
  have c1 : (1 + ν⁻¹) ^ 2 ≤ 9 := by
    calc (1 + ν⁻¹) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 9 := by norm_num
  have c2 : Cq * (P * exp (-(Mc * log P) / 2)) ^ 2 ≤ thmBY Mc K Cq a * T ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ he0 hT 2) (sq_nonneg _) (by linarith)
  have c3 : 0 ≤ Cq * (P * exp (-(Mc * log P) / 2)) ^ 2 := by positivity
  calc 2 * (1 + ν⁻¹) ^ 2 * (Cq * (P * exp (-(Mc * log P) / 2)) ^ 2) ≤
        2 * 9 * (thmBY Mc K Cq a * T ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num)) c2 c3 (by norm_num)
    _ = 18 * thmBY Mc K Cq a * T ^ 2 := by ring

/-- The strip piece: `(3/2)m(1)(νP²/2)Σ̄²(2Z/P) ≤ 180Y⁴Σ̄²`. -/
lemma thmB_strip_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc)
    (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) (Sg : ℝ) :
    3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg ^ 2 * (2 * (Mc * log P) / P) ≤
      180 * thmBY Mc K Cq a ^ 4 * Sg ^ 2 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have ha0 := h.a0
  have hν1 : ν ≤ 1 := H.hν2.le
  have hν0 : 0 < ν := by linarith [H.hν1]
  obtain ⟨hY1, -, -, -, -, -, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨-, -, hZY, -⟩ := thmB_coef_Y H hMc hK0 hCq hlam hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have e : 3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg ^ 2 * (2 * (Mc * log P) / P) =
      3 / 2 * ν * (P * gw a 1) * (Mc * log P) * Sg ^ 2 := by field_simp
  rw [e]
  have hm : P * gw a 1 ≤ 120 * Y ^ 2 := by
    rw [gw_one]
    calc P * exp (-(a / 2)) ≤ 120 * a ^ 2 := H.hm1.2
      _ ≤ 120 * Y ^ 2 := by gcongr; linarith
  have hm0 : 0 ≤ P * gw a 1 := by have := gw_pos a 1; positivity
  have c1 : 3 / 2 * ν * (P * gw a 1) * (Mc * log P) ≤ 3 / 2 * 1 * (120 * Y ^ 2) * Y ^ 2 := by
    gcongr
  have c2 : 3 / 2 * 1 * (120 * Y ^ 2) * Y ^ 2 = 180 * Y ^ 4 := by ring
  exact mul_le_mul_of_nonneg_right (c1.trans (le_of_eq c2)) (sq_nonneg _)

/-- The hot piece: `c(N₀)(Σ̄² + (k_SS + k_GΣ̄)²P) ≤ 4.3·10⁷Y³(3Σ̄² + 8·10⁸Y⁴T²)`. -/
lemma thmB_hot_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc)
    (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S Sg T : ℝ}
    (hS0 : 0 ≤ S) (hSg0 : 0 ≤ Sg) (hTS : S / (P * √P) ≤ T) :
    (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) *
        (Sg ^ 2 + (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 * P) ≤
      43000000 * thmBY Mc K Cq a ^ 3 * (3 * Sg ^ 2 + 8 * 10 ^ 8 * thmBY Mc K Cq a ^ 4 * T ^ 2) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν1 : ν ≤ 1 := H.hν2.le
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hM10 := clM10_nonneg
  obtain ⟨hY1, hY10, -, -, -, -, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hsP0 : 0 < √P := by positivity
  have hSP0 : 0 ≤ S / (P * √P) := by positivity
  have hks := clKhSM_le hMc h (ν := ν)
  have hks0 := clKhSM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have hkg := clKhGM_le hMc h (ν := ν)
  have hkg0 := clKhGM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have hc0 : (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) ≤
      43000000 * Y ^ 3 := by
    have c1 : 3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν ≤ 177180 := by norm_num; linarith
    have c2 : 240 * a ^ 2 * (1 + clM10) + 2 ≤ 242 * Y ^ 3 := by
      have d1 : a ^ 2 * (1 + clM10) ≤ Y ^ 2 * Y := by
        gcongr; linarith
      have d2 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
      have e : Y ^ 2 * Y = Y ^ 3 := by ring
      linarith
    have c0 : 0 ≤ 240 * a ^ 2 * (1 + clM10) + 2 := by positivity
    calc (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) ≤
          177180 * (242 * Y ^ 3) := mul_le_mul c1 c2 c0 (by norm_num)
      _ ≤ 43000000 * Y ^ 3 := by have := pow_nonneg hY0 3; linarith
  have hc00 : 0 ≤ (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) := by
    positivity
  have hkS : (clKhSM Mc a ν P * S) ^ 2 * P ≤ 4 * 10 ^ 8 * Y ^ 4 * T ^ 2 := by
    have h1 : clKhSM Mc a ν P * S ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * S :=
      mul_le_mul_of_nonneg_right hks hS0
    have h2 : (clKhSM Mc a ν P * S) ^ 2 * P ≤ (2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * S) ^ 2 * P :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) hP0.le
    have h3 : (2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * S) ^ 2 * P =
        4 * 10 ^ 8 * (a + 1) ^ 4 * (S / (P * √P)) ^ 2 := by
      have hs2 : √P ^ 2 = P := Real.sq_sqrt hP0.le
      field_simp
      rw [hs2]; ring
    have h4 : (a + 1) ^ 4 ≤ Y ^ 4 := pow_le_pow_left₀ (by linarith) hYa 4
    have h5 : (S / (P * √P)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hSP0 hTS 2
    rw [h3] at h2
    calc (clKhSM Mc a ν P * S) ^ 2 * P ≤ 4 * 10 ^ 8 * (a + 1) ^ 4 * (S / (P * √P)) ^ 2 := h2
      _ ≤ 4 * 10 ^ 8 * Y ^ 4 * T ^ 2 := by gcongr
  have hkG : (clKhGM Mc a ν P * Sg) ^ 2 * P ≤ Sg ^ 2 := by
    have h1 : clKhGM Mc a ν P * Sg ≤ 10 ^ 7 * (a + 1) / P ^ 3 * Sg :=
      mul_le_mul_of_nonneg_right hkg hSg0
    have h2 : (clKhGM Mc a ν P * Sg) ^ 2 * P ≤ (10 ^ 7 * (a + 1) / P ^ 3 * Sg) ^ 2 * P :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) hP0.le
    have h3 : (10 ^ 7 * (a + 1) / P ^ 3 * Sg) ^ 2 * P =
        Sg ^ 2 * (10 ^ 14 * (a + 1) ^ 2 / P ^ 5) := by field_simp
    have h4 : 10 ^ 14 * (a + 1) ^ 2 / P ^ 5 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hPA := h.hPA
      have hA1 : 1 ≤ a + 1 := by linarith
      have hA12 : (a + 1) ^ 2 ≤ (a + 1) ^ 12 := pow_le_pow_right₀ hA1 (by norm_num)
      have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP1
      have : P ≤ P ^ 5 := by
        calc P = P * 1 := (mul_one P).symm
          _ ≤ P * P ^ 4 := mul_le_mul_of_nonneg_left hP4 hP0.le
          _ = P ^ 5 := by ring
      nlinarith
    rw [h3] at h2
    calc (clKhGM Mc a ν P * Sg) ^ 2 * P ≤ Sg ^ 2 * (10 ^ 14 * (a + 1) ^ 2 / P ^ 5) := h2
      _ ≤ Sg ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = Sg ^ 2 := mul_one _
  have hsq : (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 * P ≤
      2 * ((clKhSM Mc a ν P * S) ^ 2 * P) + 2 * ((clKhGM Mc a ν P * Sg) ^ 2 * P) := by
    have h0 := sq_nonneg (clKhSM Mc a ν P * S - clKhGM Mc a ν P * Sg)
    have h1 : (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 ≤
        2 * (clKhSM Mc a ν P * S) ^ 2 + 2 * (clKhGM Mc a ν P * Sg) ^ 2 := by nlinarith
    calc (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 * P ≤
          (2 * (clKhSM Mc a ν P * S) ^ 2 + 2 * (clKhGM Mc a ν P * Sg) ^ 2) * P :=
          mul_le_mul_of_nonneg_right h1 hP0.le
      _ = 2 * ((clKhSM Mc a ν P * S) ^ 2 * P) + 2 * ((clKhGM Mc a ν P * Sg) ^ 2 * P) := by ring
  have hin : Sg ^ 2 + (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 * P ≤
      3 * Sg ^ 2 + 8 * 10 ^ 8 * Y ^ 4 * T ^ 2 := by linarith
  have hin0 : 0 ≤ Sg ^ 2 + (clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg) ^ 2 * P := by positivity
  exact mul_le_mul hc0 hin hin0 (by positivity)

/-- **Theorem `directv4:thm:B`(a), (b) for a normalized row** (`‖ψ_u‖, ‖ψ_v‖ ≤ 1` in `L²(m)`) at
the strip width `Mc ≥ 100`: with `Y = thmBY Mc K C_q a` and once `P ≥ D_M(a + 1)¹²`,
`S_v ≤ 3·10⁷Y⁸(P^{1/2} + |λ|)`, and for every `S ≥ S_v`
`‖C_r^*ψ‖² = ∫_0^∞mEς² ≤ (10¹⁷Y¹⁰(|λ| + P^{-3/2}S + P^{1-M/2}))²`. -/
theorem thmB_unit (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ 1)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ 1)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    (∀ ξ ≥ stripX P (-(Mc * log P)),
      |v ξ| ≤ 3 * 10 ^ 7 * thmBY Mc K Cq a ^ 8 * (√P + |lam|) * (1 + ξ)) ∧
    (∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) →
      IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        (10 ^ 17 * thmBY Mc K Cq a ^ 10 *
          (|lam| + S / (P * √P) + P * exp (-(Mc * log P) / 2))) ^ 2) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, hμ1⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hα₁, hα23, hθ, hθw, hc, hCV, has, hP5, hPa, hP40, hfsmall, -⟩ :=
    thmB_conditionsM hMc h H.hcut hK0 hCq hlam hPbig
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ := nu_conditions H.hν1 H.hν2 H.ha haν hμ0 hμ1
  have hu2' : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [one_pow]; exact hu2
  have hv2' : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [one_pow]; exact hv2
  constructor
  · obtain ⟨hDI1, -⟩ := weak_direct_inputsM R H G zero_le_one hu hu2' hv hv2' hK0 hK hlam hμ1
      hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθw
    intro ξ hξ
    have hξ0 : 0 ≤ 1 + ξ := by
      have := (xi_minus_factsM H).1
      linarith
    exact (hDI1 ξ hξ).trans (mul_le_mul_of_nonneg_right
      (thmB_sv_rhs H hMc hK0 hCq hlam hPbig) hξ0)
  · intro S hS0 hS
    have hcl := actual_strip_closeM R H G hu hu2' hv hv2' hS0 hS hK0 hK hlam hμ1 hcond hcond2
      hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23
    have hDI2 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
        |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
          clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 + clC2M Mc a ν P K lam * S := by
      intro η hη
      refine (hcl η hη).trans (le_of_eq ?_)
      unfold clC1M clC2M clXM; ring
    obtain ⟨hint, hb⟩ := burning_from_inputsM R H G zero_le_one hu hu2' hv hv2' hS hDI2 hlam hμ1
      hcond hcond2 hcond3 hcond4 hfsmall has hPa hP40
    refine ⟨hint, hb.trans ?_⟩
    have hP0 := h.P0
    have hsP0 : 0 < √P := by positivity
    have hSP0 : 0 ≤ S / (P * √P) := by positivity
    obtain ⟨he0, -, -, -⟩ := cut_eps_facts hMc h.P1
    obtain ⟨hSg0, hSgle⟩ := thmB_Sg_rhs H hMc hK0 hCq hlam hPbig hS0
    have hT0 : 0 ≤ |lam| + S / (P * √P) + P * exp (-(Mc * log P) / 2) := by positivity
    exact burn_arith (thmBY_facts hMc hK0 hCq h.a0.le).1 hT0 hSg0 hSgle
      (thmB_cold_rhs H hMc hK0 hCq hPbig (by linarith [abs_nonneg lam]))
      (thmB_strip_rhs H hMc hK0 hCq hlam hPbig _)
      (thmB_hot_rhs H hMc hK0 hCq hPbig hS0 hSg0 (by linarith [abs_nonneg lam]))

end RowB

section RowScaled

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `∫ g·(c y)² = c²∫ g·y²` on `(0, ∞)`. -/
lemma integral_scale_sq (g y : ℝ → ℝ) (c : ℝ) :
    ∫ x in Ioi (0 : ℝ), g x * (c * y x) ^ 2 = c ^ 2 * ∫ x in Ioi (0 : ℝ), g x * y x ^ 2 := by
  rw [← integral_const_mul]; congr 1; funext x; ring

lemma integrableOn_scale_sq {g y : ℝ → ℝ} (hy : IntegrableOn (fun x => g x * y x ^ 2) (Ioi 0))
    (c : ℝ) : IntegrableOn (fun x => g x * (c * y x) ^ 2) (Ioi 0) :=
  IntegrableOn.congr_fun (hy.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi

set_option maxHeartbeats 1000000 in
/-- **Theorem `directv4:thm:B`(a), (b) for a row** at the strip width `Mc ≥ 100`, with
`‖ψ_u‖, ‖ψ_v‖ ≤ N_p` in `L²(m)` (`N_p = ‖ψ‖`): `S_v ≤ 3·10⁷Y⁸(P^{1/2} + |λ|)N_p`; for every
`S ≥ S_v`, `‖C_r^*ψ‖ = (∫_0^∞mEς²)^{1/2} ≤ 10¹⁷Y¹⁰(|λ|N_p + P^{-3/2}S + P^{1-M/2}N_p)`; and
`‖C_r^*ψ‖ ≤ 10²⁵Y¹⁸(|λ| + P^{-1})N_p`. -/
theorem thmB_row (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0)) {Np : ℝ} (hNp : 0 < Np)
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    (∀ ξ ≥ stripX P (-(Mc * log P)),
      |v ξ| ≤ 3 * 10 ^ 7 * thmBY Mc K Cq a ^ 8 * (√P + |lam|) * Np * (1 + ξ)) ∧
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
    (∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) →
      √(∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) ≤
        10 ^ 17 * thmBY Mc K Cq a ^ 10 *
          (|lam| * Np + S / (P * √P) + P * exp (-(Mc * log P) / 2) * Np)) ∧
    √(∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) ≤
      10 ^ 25 * thmBY Mc K Cq a ^ 18 * (|lam| + 1 / P) * Np := by
  set c := Np⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hNp
  have hcN : c * Np = 1 := inv_mul_cancel₀ hNp.ne'
  have R' := R.smul c
  have G' := G.smul c
  have hu' := integrableOn_scale_sq hu c
  have hv' := integrableOn_scale_sq hv c
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ 1 := by
    rw [integral_scale_sq]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ 1 := by
    rw [integral_scale_sq]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  obtain ⟨hb, ha⟩ := thmB_unit R' H G' hu' hu2' hv' hv2' hMc hK0 hK hCq hlam haν hPbig
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  obtain ⟨hY1, -⟩ := thmBY_facts hMc hK0 hCq h.a0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hsP0 : 0 < √P := by positivity
  have hsP1 : 1 ≤ √P := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  obtain ⟨he0, he1, -, -⟩ := cut_eps_facts hMc hP1
  have hm0 := (xi_minus_factsM H).1
  -- the `S_v` bound
  have hSv : ∀ ξ ≥ stripX P (-(Mc * log P)),
      |v ξ| ≤ 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np * (1 + ξ) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    rw [abs_mul, abs_of_pos hc0] at h1
    have h2 : |v ξ| = Np * (c * |v ξ|) := by rw [← mul_assoc, mul_comm Np c, hcN, one_mul]
    rw [h2]
    calc Np * (c * |v ξ|) ≤ Np * (3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * (1 + ξ)) :=
          mul_le_mul_of_nonneg_left h1 hNp.le
      _ = 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np * (1 + ξ) := by ring
  -- the scaled burning integral
  have hscale : ∫ x in Ioi 0, gw a x * E x * (-(c * u x) + ν⁻¹ * (c * v x)) ^ 2 =
      c ^ 2 * ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hburn : ∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) →
      IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      √(∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) ≤
        10 ^ 17 * Y ^ 10 * (|lam| * Np + S / (P * √P) + P * exp (-(Mc * log P) / 2) * Np) := by
    intro S hS0 hS
    have hS' : ∀ ξ ≥ stripX P (-(Mc * log P)), |c * v ξ| ≤ (c * S) * (1 + ξ) := by
      intro ξ hξ
      rw [abs_mul, abs_of_pos hc0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hS ξ hξ) hc0.le
    obtain ⟨hint, hbd⟩ := ha (c * S) (by positivity) hS'
    refine ⟨?_, ?_⟩
    · have := hint.const_mul (Np ^ 2)
      refine IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi
      have e : Np ^ 2 * (gw a x * E x * (-(c * u x) + ν⁻¹ * (c * v x)) ^ 2) =
          (c * Np) ^ 2 * (gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) := by ring
      rw [e, hcN, one_pow, one_mul]
    · rw [hscale] at hbd
      set I := ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 with hI
      set B := 10 ^ 17 * Y ^ 10 * (|lam| + c * S / (P * √P) + P * exp (-(Mc * log P) / 2))
        with hB
      have hB0 : 0 ≤ B := by positivity
      have hI' : I ≤ (Np * B) ^ 2 := by
        have : I = Np ^ 2 * (c ^ 2 * I) := by
          rw [← mul_assoc, ← mul_pow, mul_comm Np c, hcN, one_pow, one_mul]
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      calc √I ≤ √((Np * B) ^ 2) := Real.sqrt_le_sqrt hI'
        _ = Np * B := Real.sqrt_sq (by positivity)
        _ = 10 ^ 17 * Y ^ 10 * (|lam| * Np + (c * Np) * S / (P * √P) +
              P * exp (-(Mc * log P) / 2) * Np) := by rw [hB]; ring
        _ = 10 ^ 17 * Y ^ 10 * (|lam| * Np + S / (P * √P) + P * exp (-(Mc * log P) / 2) * Np) := by
            rw [hcN, one_mul]
  -- the second part of `(b)`
  have hSb0 : 0 ≤ 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np := by positivity
  obtain ⟨hint, hb2⟩ := hburn _ hSb0 hSv
  refine ⟨hSv, hint, fun S hS0 hS => (hburn S hS0 hS).2, hb2.trans ?_⟩
  have k1 : 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np / (P * √P) ≤
      3 * 10 ^ 7 * Y ^ 8 * (1 / P + |lam|) * Np := by
    have e : 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np / (P * √P) =
        3 * 10 ^ 7 * Y ^ 8 * (1 / P + |lam| / (P * √P)) * Np := by
      field_simp
    rw [e]
    have : |lam| / (P * √P) ≤ |lam| := by
      apply div_le_self (abs_nonneg _)
      nlinarith
    gcongr
  have k2 : P * exp (-(Mc * log P) / 2) * Np ≤ 1 / P * Np :=
    mul_le_mul_of_nonneg_right he1 hNp.le
  have hY8 : 1 ≤ Y ^ 8 := one_le_pow₀ hY1
  have hl0 := abs_nonneg lam
  have hP' : 0 ≤ 1 / P := by positivity
  calc 10 ^ 17 * Y ^ 10 * (|lam| * Np + 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np / (P * √P) +
        P * exp (-(Mc * log P) / 2) * Np) ≤
        10 ^ 17 * Y ^ 10 * (|lam| * Np + 3 * 10 ^ 7 * Y ^ 8 * (1 / P + |lam|) * Np +
          1 / P * Np) := by gcongr
    _ = 10 ^ 17 * Y ^ 10 * ((1 + 3 * 10 ^ 7 * Y ^ 8) * (|lam| + 1 / P) * Np) := by ring
    _ ≤ 10 ^ 17 * Y ^ 10 * ((4 * 10 ^ 7 * Y ^ 8) * (|lam| + 1 / P) * Np) := by
        gcongr; linarith
    _ = 4 * 10 ^ 24 * Y ^ 18 * (|lam| + 1 / P) * Np := by ring
    _ ≤ 10 ^ 25 * Y ^ 18 * (|lam| + 1 / P) * Np := by gcongr; norm_num

end RowScaled

section RowC

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `1/P² ≤ 10⁵μ` (`μ ≥ P^{-L}/10⁵`, `L ≤ 2`). -/
lemma inv_sq_le_mu (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') : 1 / P ^ 2 ≤ 10 ^ 5 * μ := by
  have hPl := P_large H.ha H.hPa.1
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [H.hν1]
  have h1 : P ^ (-(2 : ℝ)) ≤ P ^ (-(1 / ν)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have h2 : P ^ (-(2 : ℝ)) = 1 / P ^ 2 := by rw [Real.rpow_neg hP0.le, Real.rpow_two, one_div]
  rw [h2] at h1
  have h3 := H.hμ.1
  linarith

/-- `e^{-Z} ≤ 1/P⁷` and `Pe^{-Z/2} ≤ 1/P²` (`Z = Mc log P`, `Mc ≥ 100`). -/
lemma expZ_le (hMc : 100 ≤ Mc) (hP1 : 1 ≤ P) :
    exp (-(Mc * log P)) ≤ 1 / P ^ 7 ∧ P * exp (-(Mc * log P) / 2) ≤ 1 / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hl := Real.log_nonneg hP1
  have hpow : ∀ n : ℕ, exp (-((n : ℝ) * log P)) = 1 / P ^ n := fun n => by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hP0, one_div]
  refine ⟨?_, ?_⟩
  · have h1 : exp (-(Mc * log P)) ≤ exp (-(((7 : ℕ) : ℝ) * log P)) :=
      exp_le_exp.mpr (by push_cast; nlinarith)
    rwa [hpow] at h1
  · have h1 : exp (-(Mc * log P) / 2) ≤ exp (-(((3 : ℕ) : ℝ) * log P)) :=
      exp_le_exp.mpr (by push_cast; nlinarith)
    rw [hpow] at h1
    calc P * exp (-(Mc * log P) / 2) ≤ P * (1 / P ^ 3) := mul_le_mul_of_nonneg_left h1 hP0.le
      _ = 1 / P ^ 2 := by field_simp

/-- `e^{-a(L-1)/2} ≤ 1.2·10⁷a²μP` (`P e^{-a/2} ≤ 120a²`, `μ ≥ P^{-L}/10⁵`). -/
lemma exp_L_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') :
    exp (-(a * (ν⁻¹ - 1) / 2)) ≤ 12000000 * a ^ 2 * μ * P := by
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith [H.ha]
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hx0 := exp_pos (-(a / 2))
  have hx : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
    rw [le_div_iff₀ hP0]; linarith [H.hm1.2]
  have e : exp (-(a * (ν⁻¹ - 1) / 2)) = exp (-(a / 2)) ^ (ν⁻¹ - 1) := by
    rw [Real.rpow_def_of_pos hx0, Real.log_exp]; congr 1; ring
  have h1 : exp (-(a / 2)) ^ (ν⁻¹ - 1) ≤ (120 * a ^ 2 / P) ^ (ν⁻¹ - 1) :=
    Real.rpow_le_rpow hx0.le hx (by linarith)
  have hA : 1 ≤ 120 * a ^ 2 := by nlinarith [H.ha]
  have h2 : (120 * a ^ 2 / P) ^ (ν⁻¹ - 1) = (120 * a ^ 2) ^ (ν⁻¹ - 1) / P ^ (ν⁻¹ - 1) :=
    Real.div_rpow (by positivity) hP0.le _
  have h3 : (120 * a ^ 2) ^ (ν⁻¹ - 1) ≤ 120 * a ^ 2 := by
    calc (120 * a ^ 2) ^ (ν⁻¹ - 1) ≤ (120 * a ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by linarith)
      _ = 120 * a ^ 2 := Real.rpow_one _
  have hPL0 : 0 < P ^ ν⁻¹ := Real.rpow_pos_of_pos hP0 _
  have h4 : 1 / P ^ (ν⁻¹ - 1) = P * P ^ (-(1 / ν)) := by
    rw [Real.rpow_sub hP0, Real.rpow_one, Real.rpow_neg hP0.le, one_div ν]
    field_simp
  have h5 : P ^ (-(1 / ν)) ≤ 10 ^ 5 * μ := by have := H.hμ.1; linarith
  have hPL1 : 0 < P ^ (ν⁻¹ - 1) := Real.rpow_pos_of_pos hP0 _
  calc exp (-(a * (ν⁻¹ - 1) / 2)) = exp (-(a / 2)) ^ (ν⁻¹ - 1) := e
    _ ≤ (120 * a ^ 2) ^ (ν⁻¹ - 1) / P ^ (ν⁻¹ - 1) := h2 ▸ h1
    _ ≤ (120 * a ^ 2) / P ^ (ν⁻¹ - 1) := div_le_div_of_nonneg_right h3 hPL1.le
    _ = 120 * a ^ 2 * (1 / P ^ (ν⁻¹ - 1)) := by ring
    _ = 120 * a ^ 2 * (P * P ^ (-(1 / ν))) := by rw [h4]
    _ ≤ 120 * a ^ 2 * (P * (10 ^ 5 * μ)) := by gcongr
    _ = 12000000 * a ^ 2 * μ * P := by ring

/-- The cold bound for a normalized row: `Ψ̄ ≤ (1 + 10¹⁰Y⁶C₀)·10⁶Y`. -/
lemma clPsiMM_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc)
    (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) :
    clPsiMM Mc a ν P Cq C₀ 1 ≤ (1 + 10 ^ 10 * thmBY Mc K Cq a ^ 6 * C₀) *
      (10 ^ 6 * thmBY Mc K Cq a) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨hY1, -, -, -, -, hYC, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  unfold clPsiMM
  -- the prefactor
  have k1 : 1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * C₀ ≤ 1 + 10 ^ 10 * Y ^ 6 * C₀ := by
    have ha6 : a ^ 6 ≤ Y ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    have : 3 * 10 ^ 9 * a ^ 6 * exp 1 * C₀ ≤ 3 * 10 ^ 9 * Y ^ 6 * 3 * C₀ := by gcongr
    nlinarith [pow_nonneg hY0 6]
  -- `2/√(e^{-1}/a) ≤ 4(a + 1)`
  have k2 : 2 * 1 / √(exp (-1) * (1 / a)) ≤ 4 * Y := by
    have hs : 1 / (2 * (a + 1)) ≤ √(exp (-1) * (1 / a)) := by
      apply Real.le_sqrt_of_sq_le
      have hem : 1 / 3 ≤ exp (-1) := by
        rw [Real.exp_neg]; exact (one_div_le_one_div_of_le (exp_pos 1) he3).trans (le_of_eq (one_div _))
      have : (1 / (2 * (a + 1))) ^ 2 ≤ 1 / 3 * (1 / a) := by
        rw [div_pow, one_pow, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 / (2 * (a + 1))) ^ 2 ≤ 1 / 3 * (1 / a) := this
        _ ≤ exp (-1) * (1 / a) := mul_le_mul_of_nonneg_right hem (by positivity)
    have hs0 : 0 < 1 / (2 * (a + 1)) := by positivity
    calc 2 * 1 / √(exp (-1) * (1 / a)) ≤ 2 * 1 / (1 / (2 * (a + 1))) :=
          div_le_div_of_nonneg_left (by norm_num) hs0 hs
      _ = 4 * (a + 1) := by field_simp; ring
      _ ≤ 4 * Y := by linarith
  -- the forcing term
  have k3 : 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) * (1 + ν⁻¹) *
      (1 + 1 ^ 2)) ≤ 864000 * Y := by
    have hm := H.hm1.1
    have hexp : exp (a / 2) ≤ 120 * P := by
      have e : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [exp_pos (a / 2), exp_pos (-(a / 2))]
    have hq : expSq (a * ν⁻¹ / 2) 1 ≤ 14400 * P ^ 2 := by
      unfold expSq
      have h1 : exp (a * ν⁻¹ / 2 * 1 ^ 2) ≤ exp (a / 2 * 2) :=
        exp_le_exp.mpr (by nlinarith)
      have h2 : exp (a / 2 * 2) = exp (a / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : exp (a / 2) ^ 2 ≤ (120 * P) ^ 2 := pow_le_pow_left₀ (exp_pos _).le hexp 2
      nlinarith
    have hZ := (expZ_le hMc hP1).1
    have hc : Cq * P ^ 2 * exp (-(Mc * log P)) ≤ Cq / P ^ 5 := by
      calc Cq * P ^ 2 * exp (-(Mc * log P)) ≤ Cq * P ^ 2 * (1 / P ^ 7) :=
            mul_le_mul_of_nonneg_left hZ (by positivity)
        _ = Cq / P ^ 5 := by field_simp
    have hq0 : 0 ≤ expSq (a * ν⁻¹ / 2) 1 := (expSq_pos _ _).le
    have hc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by positivity
    have hprod : expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) ≤ 14400 * Cq := by
      calc expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) ≤
            (14400 * P ^ 2) * (Cq / P ^ 5) := mul_le_mul hq hc hc0 (by positivity)
        _ = 14400 * Cq * (1 / P ^ 3) := by field_simp
        _ ≤ 14400 * Cq * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1
        _ = 14400 * Cq := mul_one _
    have hprod0 : 0 ≤ expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) := by positivity
    calc 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) * (1 + ν⁻¹) *
          (1 + 1 ^ 2)) = 10 * ν⁻¹ * (1 + ν⁻¹) *
            (expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P)))) := by ring
      _ ≤ 10 * 2 * 3 * (14400 * Cq) := by gcongr; linarith
      _ ≤ 864000 * Y := by nlinarith
  have hk20 : 0 ≤ 2 * 1 / √(exp (-1) * (1 / a)) := by positivity
  have hk30 : 0 ≤ 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
      (1 + ν⁻¹) * (1 + 1 ^ 2)) := by have := expSq_pos (a * ν⁻¹ / 2) 1; positivity
  calc (1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * C₀) * (2 * 1 / √(exp (-1) * (1 / a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) * (1 + ν⁻¹) *
          (1 + 1 ^ 2))) ≤ (1 + 10 ^ 10 * Y ^ 6 * C₀) * (4 * Y + 864000 * Y) :=
        mul_le_mul k1 (by linarith) (by positivity) (by positivity)
    _ ≤ (1 + 10 ^ 10 * Y ^ 6 * C₀) * (10 ^ 6 * Y) := by gcongr; linarith

lemma clCsgM_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    0 ≤ clCsgM Mc a ν P ∧ clCsgM Mc a ν P ≤ 14 * thmBY Mc K Cq a ^ 4 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have ha0 := h.a0
  obtain ⟨hY1, -, -, hYM, -, -, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hst := clStM_le hMc h
  have hst0 := clStM_nonneg' hMc h
  have hρ := clRhoM_le hMc h (ν := ν)
  have hρ0 := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hP7 : 10 ^ 7 ≤ P := h.hP
  unfold clCsgM
  have hsP : clStM Mc P * P ≤ Y ^ 2 := by
    calc clStM Mc P * P ≤ Mc * (a + 1) / P * P := mul_le_mul_of_nonneg_right hst hP0.le
      _ = Mc * (a + 1) := by field_simp
      _ ≤ Y * Y := mul_le_mul hYM hYa (by linarith) hY0
      _ = Y ^ 2 := by ring
  have h1 : 12 * clStM Mc P ^ 2 * P ^ 2 ≤ 12 * Y ^ 4 := by
    have : (clStM Mc P * P) ^ 2 ≤ (Y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsP 2
    nlinarith
  have hτa : clTau P / (2 * a) ≤ 1 / P ^ 2 := by
    calc clTau P / (2 * a) ≤ clTau P := div_le_self hτ0 (by linarith [h.ha])
      _ ≤ 1 / P ^ 2 := hτ
  have h2 : clRhoM Mc ν P + clTau P / (2 * a) ≤ 1 := by
    have : 1200 / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith
    have : 1 / P ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ hY1
  refine ⟨by positivity, by linarith⟩

/-- The condition `C_ΣC₂ + Θ_v ≤ 1/2` for `|λ| ≤ 2` once `P ≥ 10⁴⁰Y²⁰`. -/
lemma cond_θv (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) (hl2 : |lam| ≤ 2)
    (hPY : 10 ^ 40 * thmBY Mc K Cq a ^ 20 ≤ P) :
    clCsgM Mc a ν P * clC2M Mc a ν P K lam + clThvM Mc a ν P lam ≤ 1 / 2 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have ha0 := h.a0
  have hlam : |lam| ≤ a / 16 := by linarith [H.ha]
  obtain ⟨hY1, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨-, hC2Y, -, -⟩ := thmB_coef_Y H hMc hK0 hCq hlam hPbig
  obtain ⟨hcs0, hcs⟩ := clCsgM_le H hMc hK0 hCq hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hC20 := clC2M_nonneg' hMc h hK0 (ν := ν) (a := a) (lam := lam)
  have hth := clThvM_le hMc h (ν := ν) (lam := lam)
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have t1 : clCsgM Mc a ν P * clC2M Mc a ν P K lam ≤ 1 / 4 := by
    have hY12 : Y ^ 12 ≤ Y ^ 20 := pow_le_pow_right₀ hY1 (by norm_num)
    calc clCsgM Mc a ν P * clC2M Mc a ν P K lam ≤ (14 * Y ^ 4) * (6 * 10 ^ 12 * Y ^ 8 / P ^ 2) :=
          mul_le_mul hcs hC2Y hC20 (by positivity)
      _ = 84 * 10 ^ 12 * Y ^ 12 / P ^ 2 := by ring
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          have hPP : P ≤ P ^ 2 := by nlinarith [h.P1]
          nlinarith
  have t2 : clThvM Mc a ν P lam ≤ 1 / 4 := by
    have h1 : 3 * |lam| / a ≤ 6 / 400 := by
      rw [div_le_iff₀ ha0]; nlinarith [H.ha]
    have h2 : 43206 / P ≤ 1 / 200 := by rw [div_le_iff₀ hP0]; linarith
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **The `S_v` bound of Theorem `directv4:thm:B`(c) for a normalized row**:
if `|λ - μ| ≤ C₀μ`, then `S̄ ≤ 2·10²⁴Y¹⁰(1 + C₀)μP`. -/
lemma thmB_svB_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc)
    (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hℓ : |lam - μ| ≤ C₀ * μ) :
    clSvBM Mc a ν P Cq lam μ C₀ 1 K ≤
      2 * 10 ^ 24 * thmBY Mc K Cq a ^ 10 * (1 + C₀) * μ * P := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, -⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨hY1, -, -, hYM, -, hYC, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨hC1Y, -, -, -⟩ := thmB_coef_Y H hMc hK0 hCq hlam hPbig
  obtain ⟨hcs0, hcs⟩ := clCsgM_le H hMc hK0 hCq hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hmu := inv_sq_le_mu H
  obtain ⟨hZ7, hε2⟩ := expZ_le hMc hP1
  obtain ⟨he0, -, -, -⟩ := cut_eps_facts hMc hP1
  have hμP : μ ≤ μ * P := le_mul_of_one_le_right hμ0 hP1
  have hlμ : |lam| ≤ (1 + C₀) * μ := by
    have := abs_sub_abs_le_abs_sub lam μ
    rw [abs_of_nonneg hμ0] at this
    nlinarith
  -- `(i)` the cold term
  have hexpL := exp_L_le H
  have hpsi := clPsiMM_le H hMc hK0 hCq hPbig hC₀
  have hpsi0 : 0 ≤ clPsiMM Mc a ν P Cq C₀ 1 := by
    unfold clPsiMM
    have := expSq_pos (a * ν⁻¹ / 2) 1
    have := exp_pos (1 : ℝ)
    positivity
  have ha2 : a ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
  have t1 : 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiMM Mc a ν P Cq C₀ 1 ≤
      (24 * 10 ^ 12 * Y ^ 3 + 24 * 10 ^ 22 * (Y ^ 9 * C₀)) * (μ * P) := by
    calc 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiMM Mc a ν P Cq C₀ 1 ≤
          2 * (12000000 * Y ^ 2 * μ * P) * ((1 + 10 ^ 10 * Y ^ 6 * C₀) * (10 ^ 6 * Y)) := by
          gcongr
          calc exp (-(a * (ν⁻¹ - 1) / 2)) ≤ 12000000 * a ^ 2 * μ * P := hexpL
            _ ≤ 12000000 * Y ^ 2 * μ * P := by gcongr
      _ = (24 * 10 ^ 12 * Y ^ 3 + 24 * 10 ^ 22 * (Y ^ 9 * C₀)) * (μ * P) := by ring
  -- `(ii)` the strip transfer
  have hst := clStM_le hMc h
  have hst0 := clStM_nonneg' hMc h
  have hstY : clStM Mc P ≤ Y ^ 2 / P := by
    calc clStM Mc P ≤ Mc * (a + 1) / P := hst
      _ ≤ Y ^ 2 / P := by
          apply div_le_div_of_nonneg_right _ hP0.le
          calc Mc * (a + 1) ≤ Y * Y := mul_le_mul hYM hYa (by linarith) hY0
            _ = Y ^ 2 := by ring
  have hm1 : 1 / gw a 1 ≤ 120 * P := by
    rw [gw_one, div_le_iff₀ (exp_pos _)]; linarith [H.hm1.1]
  have hEc : Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ≤ 3 * 10 ^ 5 * Y * μ := by
    have k1 : Cq * P ^ 2 * exp (-(Mc * log P)) ≤ Cq * (1 / P ^ 2) := by
      calc Cq * P ^ 2 * exp (-(Mc * log P)) ≤ Cq * P ^ 2 * (1 / P ^ 7) :=
            mul_le_mul_of_nonneg_left hZ7 (by positivity)
        _ = Cq * (1 / P ^ 2 * (1 / P ^ 3)) := by field_simp
        _ ≤ Cq * (1 / P ^ 2 * 1) := by
            gcongr
            rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1
        _ = Cq * (1 / P ^ 2) := by rw [mul_one]
    have k0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by positivity
    calc Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ≤ Cq * (1 / P ^ 2) * 3 :=
          mul_le_mul k1 (by linarith) (by linarith) (by positivity)
      _ ≤ Y * (10 ^ 5 * μ) * 3 := by gcongr; linarith
      _ = 3 * 10 ^ 5 * Y * μ := by ring
  have t2 : 8 * ν⁻¹ * clStM Mc P * ((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
      (1 + 1 ^ 2) / gw a 1) ≤ (3840 * (Y ^ 2 * C₀) + 1152 * 10 ^ 6 * Y ^ 3) * (μ * P) := by
    have k1 : |lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ≤
        (C₀ + 3 * 10 ^ 5 * Y) * μ := by nlinarith
    have k0 : 0 ≤ |lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) := by positivity
    have e : 8 * ν⁻¹ * clStM Mc P * ((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
        (1 + 1 ^ 2) / gw a 1) = 16 * ν⁻¹ * clStM Mc P *
          (|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) * (1 / gw a 1) := by ring
    rw [e]
    have hgw0 : 0 < gw a 1 := gw_pos a 1
    calc 16 * ν⁻¹ * clStM Mc P * (|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
          (1 / gw a 1) ≤ 16 * 2 * (Y ^ 2 / P) * ((C₀ + 3 * 10 ^ 5 * Y) * μ) * (120 * P) := by
          gcongr
      _ = (3840 * (Y ^ 2 * C₀) + 1152 * 10 ^ 6 * Y ^ 3) * μ := by field_simp; ring
      _ ≤ (3840 * (Y ^ 2 * C₀) + 1152 * 10 ^ 6 * Y ^ 3) * (μ * P) := by
          apply mul_le_mul_of_nonneg_left hμP (by positivity)
  -- `(iii)` the strip and hot transfer
  have hX := thmB_X_le H hMc hCq (lam := lam)
  have hX0 : 0 ≤ clXM Mc a ν P Cq lam 1 := by
    unfold clXM
    have := gw_pos a 1
    positivity
  have hXμ : clXM Mc a ν P Cq lam 1 ≤ (480 * (1 + C₀) + 144 * 10 ^ 6 * Y) * μ := by
    have k1 : 1440 * Cq * (P * exp (-(Mc * log P) / 2)) ≤ 144 * 10 ^ 6 * Y * μ := by
      calc 1440 * Cq * (P * exp (-(Mc * log P) / 2)) ≤ 1440 * Y * (10 ^ 5 * μ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (hε2.trans hmu)
              (by positivity) (by positivity)
        _ = 144 * 10 ^ 6 * Y * μ := by ring
    nlinarith
  have hC10 := clC1M_nonneg' hMc h hK0 (ν := ν) (a := a)
  have t3 : clCsgM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1) ≤
      (4972800 * (Y ^ 9 * (1 + C₀)) + 1491840 * 10 ^ 6 * Y ^ 10) * (μ * P) := by
    calc clCsgM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1) ≤
          (14 * Y ^ 4) * ((740 * Y ^ 5) * ((480 * (1 + C₀) + 144 * 10 ^ 6 * Y) * μ)) := by
          gcongr
      _ = (4972800 * (Y ^ 9 * (1 + C₀)) + 1491840 * 10 ^ 6 * Y ^ 10) * μ := by ring
      _ ≤ (4972800 * (Y ^ 9 * (1 + C₀)) + 1491840 * 10 ^ 6 * Y ^ 10) * (μ * P) := by
          apply mul_le_mul_of_nonneg_left hμP (by positivity)
  -- the total
  unfold clSvBM clUM
  have y3 : Y ^ 3 ≤ Y ^ 10 := pow_le_pow_right₀ hY1 (by norm_num)
  have y2 : Y ^ 2 ≤ Y ^ 10 := pow_le_pow_right₀ hY1 (by norm_num)
  have y9 : Y ^ 9 ≤ Y ^ 10 := pow_le_pow_right₀ hY1 (by norm_num)
  have hμP0 : 0 ≤ μ * P := by positivity
  have hsum : (24 * 10 ^ 12 * Y ^ 3 + 24 * 10 ^ 22 * (Y ^ 9 * C₀)) +
      (3840 * (Y ^ 2 * C₀) + 1152 * 10 ^ 6 * Y ^ 3) +
      (4972800 * (Y ^ 9 * (1 + C₀)) + 1491840 * 10 ^ 6 * Y ^ 10) ≤
      10 ^ 24 * Y ^ 10 * (1 + C₀) := by
    have a1 : Y ^ 9 * C₀ ≤ Y ^ 10 * C₀ := mul_le_mul_of_nonneg_right y9 hC₀
    have a2 : Y ^ 2 * C₀ ≤ Y ^ 10 * C₀ := mul_le_mul_of_nonneg_right y2 hC₀
    have a3 : Y ^ 9 * (1 + C₀) ≤ Y ^ 10 * (1 + C₀) := mul_le_mul_of_nonneg_right y9 (by linarith)
    have e : 10 ^ 24 * Y ^ 10 * (1 + C₀) = 10 ^ 24 * Y ^ 10 + 10 ^ 24 * (Y ^ 10 * C₀) := by ring
    have e2 : Y ^ 10 * (1 + C₀) = Y ^ 10 + Y ^ 10 * C₀ := by ring
    have p1 : 0 ≤ Y ^ 10 * C₀ := by positivity
    have p2 : 0 ≤ Y ^ 10 := by positivity
    nlinarith
  have htot : 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiMM Mc a ν P Cq C₀ 1 +
      8 * ν⁻¹ * clStM Mc P * ((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
        (1 + 1 ^ 2) / gw a 1) + clCsgM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1) ≤
      10 ^ 24 * Y ^ 10 * (1 + C₀) * (μ * P) := by
    have := mul_le_mul_of_nonneg_right hsum hμP0
    nlinarith
  have e : 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P = 2 * (10 ^ 24 * Y ^ 10 * (1 + C₀) * (μ * P)) := by
    ring
  rw [e]
  linarith

end RowC

section RowCMain

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Theorem `directv4:thm:B`(c) for a row** at the strip width `Mc ≥ 100`: if in addition
`|λ - μ| ≤ C₀μ` (and `C₀μ ≤ 1`, `P ≥ 10⁴⁰Y²⁰`), then `S_v ≤ 2·10²⁴Y¹⁰(1 + C₀)μP N_p` and
`‖C_r^*ψ‖ ≤ 3·10⁴¹Y²⁰(1 + C₀)μN_p`. -/
theorem thmB_row_c (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0)) {Np : ℝ} (hNp : 0 < Np)
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1)
    (hPY : 10 ^ 40 * thmBY Mc K Cq a ^ 20 ≤ P) :
    (∀ ξ ≥ stripX P (-(Mc * log P)),
      |v ξ| ≤ 2 * 10 ^ 24 * thmBY Mc K Cq a ^ 10 * (1 + C₀) * μ * P * Np * (1 + ξ)) ∧
    √(∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) ≤
      3 * 10 ^ 41 * thmBY Mc K Cq a ^ 20 * (1 + C₀) * μ * Np := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, hμ1⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hα₁, hα23, hθ, -, hc, hCV, has, hP5, hPa, hP40, hfsmall, -⟩ :=
    thmB_conditionsM hMc h H.hcut hK0 hCq hlam hPbig
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ := nu_conditions H.hν1 H.hν2 H.ha haν hμ0 hμ1
  have hlμ : |lam| ≤ (1 + C₀) * μ := by
    have := abs_sub_abs_le_abs_sub lam μ
    rw [abs_of_nonneg hμ0] at this
    nlinarith
  have hl2 : |lam| ≤ 2 := by nlinarith
  have hθv := cond_θv H hMc hK0 hCq hPbig hl2 hPY
  set c := Np⁻¹ with hc'
  have hc0 : 0 < c := inv_pos.mpr hNp
  have hcN : c * Np = 1 := inv_mul_cancel₀ hNp.ne'
  have hu' := integrableOn_scale_sq hu c
  have hv' := integrableOn_scale_sq hv c
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  obtain ⟨hDI1, -, -⟩ := actual_direct_inputsM (R.smul c) H (G.smul c) zero_le_one hu' hu2' hv'
    hv2' hK0 hK hC₀ hℓ hC₀μ hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁
    hθ hα23 hθv
  have hsv := thmB_svB_rhs H hMc hK0 hCq hlam hPbig hC₀ hℓ
  have hP0 := h.P0
  have hP1 := h.P1
  obtain ⟨hY1, -⟩ := thmBY_facts hMc hK0 hCq h.a0.le
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hm0 := (xi_minus_factsM H).1
  have hSv : ∀ ξ ≥ stripX P (-(Mc * log P)),
      |v ξ| ≤ 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np * (1 + ξ) := by
    intro ξ hξ
    have hξ0 : 0 ≤ 1 + ξ := by linarith
    have h1 := (hDI1 ξ hξ).trans (mul_le_mul_of_nonneg_right hsv hξ0)
    rw [abs_mul, abs_of_pos hc0] at h1
    have h2 : |v ξ| = Np * (c * |v ξ|) := by rw [← mul_assoc, mul_comm Np c, hcN, one_mul]
    rw [h2]
    calc Np * (c * |v ξ|) ≤ Np * (2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * (1 + ξ)) :=
          mul_le_mul_of_nonneg_left h1 hNp.le
      _ = 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np * (1 + ξ) := by ring
  refine ⟨hSv, ?_⟩
  obtain ⟨-, -, hburn, -⟩ := thmB_row R H G hu hv hNp hu2 hv2 hMc hK0 hK hCq hlam haν hPbig
  have hSb0 : 0 ≤ 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np := by positivity
  refine (hburn _ hSb0 hSv).trans ?_
  have hsP1 : 1 ≤ √P := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have hsP0 : 0 < √P := by linarith
  have k1 : 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np / (P * √P) ≤
      2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * Np := by
    have e : 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np / (P * √P) =
        2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * Np / √P := by field_simp
    rw [e]
    exact div_le_self (by positivity) hsP1
  have k2 : P * exp (-(Mc * log P) / 2) * Np ≤ 10 ^ 5 * μ * Np :=
    mul_le_mul_of_nonneg_right ((expZ_le hMc hP1).2.trans (inv_sq_le_mu H)) hNp.le
  have k3 : |lam| * Np ≤ (1 + C₀) * μ * Np := mul_le_mul_of_nonneg_right hlμ hNp.le
  have hY10 : 1 ≤ Y ^ 10 := one_le_pow₀ hY1
  have hμN : 0 ≤ μ * Np := by positivity
  calc 10 ^ 17 * Y ^ 10 * (|lam| * Np + 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * P * Np / (P * √P) +
        P * exp (-(Mc * log P) / 2) * Np) ≤
        10 ^ 17 * Y ^ 10 * ((1 + C₀) * μ * Np + 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * Np +
          10 ^ 5 * μ * Np) := by gcongr
    _ ≤ 10 ^ 17 * Y ^ 10 * ((1 + C₀) * (3 * 10 ^ 24 * Y ^ 10) * (μ * Np)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (1 + C₀) * μ * Np + 2 * 10 ^ 24 * Y ^ 10 * (1 + C₀) * μ * Np + 10 ^ 5 * μ * Np =
            ((1 + C₀) * (1 + 2 * 10 ^ 24 * Y ^ 10) + 10 ^ 5) * (μ * Np) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ hμN
        nlinarith
    _ = 3 * 10 ^ 41 * Y ^ 20 * (1 + C₀) * μ * Np := by ring

end RowCMain

end ThermoBlowup
