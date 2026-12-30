import ThermoBlowup.DatumPhase
import ThermoBlowup.DynV3
import ThermoBlowup.DynV4

/-!
# The profile in the three regions of the initial datum

Static estimates for the phase velocity of the datum (paper, proof of Proposition `rc9:initialstate`):

* `nlT`: the scalar nonlinearity `(f + u)e^{v + Q_B(y + v)} − f − u − fv`, with the quadratic bound `nl_strip` and the coarse
  bound `nl_coarse`; `law_upper`: the exponent of the reaction law is bounded above on bounded sets;
* `ev_cold_region`, `ev_strip_region`, `ev_hot_region`: the reference profile for `η < −K log P`, `|η| ≤ K log P`,
  `η > K log P`;
* `ev_B_upper`: `B ≤ C P²`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-! ### The scalar nonlinearity -/

/-- The scalar nonlinearity `(f + u)e^{v + Q_B(y + v)} − f − u − fv`. -/
noncomputable def nlT (ρ : ℕ) (B f u v y : ℝ) : ℝ :=
  (f + u) * Real.exp (v + lawQB ρ B (y + v)) - f - u - f * v

lemma law_add (ρ : ℕ) (B y v : ℝ) :
    v + lawQB ρ B (y + v) = B * ((1 + (y + v) / ((ρ : ℝ) * B)) ^ ρ - 1) - y := by
  unfold lawQB; ring

/-- The exponent of the reaction law in terms of the physical temperature: bounded above on bounded sets. -/
lemma law_upper {ρ : ℕ} (hρ : 2 ≤ ρ) {B Y₀ κ Y : ℝ} (hB : 0 < B) (hY0 : 0 ≤ Y₀) (hBY : 2 ^ ρ * Y₀ ≤ B)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (h1 : -((ρ : ℝ) * B) ≤ Y) (h2 : Y ≤ Y₀) :
    B * ((κ * (1 + Y / ((ρ : ℝ) * B))) ^ ρ - 1) ≤ 2 * Y₀ := by
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hρB : 0 < (ρ : ℝ) * B := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + Y / ((ρ : ℝ) * B) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    have h3 : -1 ≤ Y / ((ρ : ℝ) * B) := by rw [le_div_iff₀ hρB]; linarith
    linarith
  rw [← ht]
  have h3 : (κ * t) ^ ρ ≤ t ^ ρ := pow_le_pow_left₀ (mul_nonneg hκ0 ht0) (mul_le_of_le_one_left ht0 hκ1) ρ
  have h4 : B * ((κ * t) ^ ρ - 1) ≤ B * (t ^ ρ - 1) := mul_le_mul_of_nonneg_left (by linarith) hB.le
  refine h4.trans ?_
  rcases le_or_gt Y 0 with hY | hY
  · have h5 : t ≤ 1 := by
      have : Y / ((ρ : ℝ) * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hY hρB.le
      linarith
    have h6 : t ^ ρ ≤ 1 := pow_le_one₀ ht0 h5
    have h7 : B * (t ^ ρ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)
    linarith
  · have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ one_le_two
    have hYB : Y ≤ B := by
      refine h2.trans (le_trans ?_ hBY)
      exact le_mul_of_one_le_left hY0 h2ρ
    have h5 : |Y| ≤ (ρ : ℝ) * B := by
      rw [abs_of_pos hY]
      exact hYB.trans (le_mul_of_one_le_left hB.le hρ1)
    have h6 := VIIA.lawQB_le_sq_of_ge_one (ρ := ρ) (by omega) hB h5
    have h7 : lawQB ρ B Y = B * (t ^ ρ - 1) - Y := by rw [ht]; rfl
    have h8 : 2 ^ ρ * Y ^ 2 / B ≤ Y := by
      rw [div_le_iff₀ hB]
      calc 2 ^ ρ * Y ^ 2 = Y * (2 ^ ρ * Y) := by ring
        _ ≤ Y * (2 ^ ρ * Y₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hY.le
        _ ≤ Y * B := mul_le_mul_of_nonneg_left hBY hY.le
    linarith

/-- The nonlinearity is quadratically small where the perturbation is small. -/
lemma nl_strip {ρ : ℕ} {B f u v y t q Nf : ℝ} (hNf : 1 ≤ Nf) (hf0 : 0 ≤ f) (hf : f ≤ Nf)
    (ht : |u| + |v| ≤ t) (ht1 : t ≤ 1 / 2) (hq0 : 0 ≤ lawQB ρ B (y + v)) (hq : lawQB ρ B (y + v) ≤ q)
    (hq1 : q ≤ 1 / 2) : |nlT ρ B f u v y| ≤ 5 * Nf * (t ^ 2 + q) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = lawQB ρ B (y + v) := ⟨_, rfl⟩
  rw [← hQ] at hq0 hq
  have hu0 := abs_nonneg u
  have hv0 := abs_nonneg v
  have ht0 : 0 ≤ t := by linarith
  have hw : |v + Q| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hq0]; linarith
  have h1 := Real.abs_exp_sub_one_sub_id_le hw
  have h2 : (v + Q) ^ 2 ≤ 2 * t ^ 2 + q := by
    have h3 : v ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ hv0 (by linarith) 2
    have h4 : Q ^ 2 ≤ q / 2 := by nlinarith
    nlinarith [sq_nonneg (v - Q)]
  have h5 : |f + u| ≤ 2 * Nf := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hf0]; linarith
  have h6 : |u * v| ≤ t ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (by linarith) (by linarith) hv0 ht0
  have e : nlT ρ B f u v y = (f + u) * (Real.exp (v + Q) - 1 - (v + Q)) + (f + u) * Q + u * v := by
    unfold nlT; rw [← hQ]; ring
  rw [e]
  have h7 : |(f + u) * (Real.exp (v + Q) - 1 - (v + Q))| ≤ 2 * Nf * (2 * t ^ 2 + q) := by
    rw [abs_mul]
    exact mul_le_mul h5 (h1.trans h2) (abs_nonneg _) (by linarith)
  have h8 : |(f + u) * Q| ≤ 2 * Nf * q := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul h5 hq hq0 (by linarith)
  have h9 := abs_add_le ((f + u) * (Real.exp (v + Q) - 1 - (v + Q)) + (f + u) * Q) (u * v)
  have h10 := abs_add_le ((f + u) * (Real.exp (v + Q) - 1 - (v + Q))) ((f + u) * Q)
  have h11 : t ^ 2 ≤ Nf * t ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hNf
  have h12 : 0 ≤ Nf * q := mul_nonneg (by linarith) (hq0.trans hq)
  nlinarith

/-- The coarse bound of the nonlinearity. -/
lemma nl_coarse {ρ : ℕ} {B f u v y E : ℝ} (hE : 0 ≤ E) (hf0 : 0 ≤ f) (h1 : 0 ≤ f + u) (h2 : f + u ≤ 2 * f)
    (hu : |u| ≤ f) :
    E * |nlT ρ B f u v y| ≤ f * (2 * (E * Real.exp (v + lawQB ρ B (y + v))) + (2 + |v|) * E) := by
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (v + lawQB ρ B (y + v)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact (Real.exp_pos _).le
  have h3 : |nlT ρ B f u v y| ≤ f * (2 * W + 2 + |v|) := by
    unfold nlT
    rw [← hW]
    have e1 : (f + u) * W - f - u - f * v = (f + u) * W + (-f) + (-u) + (-(f * v)) := by ring
    rw [e1]
    have h4 := abs_add_le ((f + u) * W + (-f) + (-u)) (-(f * v))
    have h5 := abs_add_le ((f + u) * W + (-f)) (-u)
    have h6 := abs_add_le ((f + u) * W) (-f)
    rw [abs_neg, abs_mul, abs_of_nonneg hf0] at h4
    rw [abs_neg] at h5
    rw [abs_neg, abs_of_nonneg hf0, abs_of_nonneg (mul_nonneg h1 hW0)] at h6
    have h7 : (f + u) * W ≤ 2 * f * W := mul_le_mul_of_nonneg_right h2 hW0
    linarith
  calc E * |nlT ρ B f u v y| ≤ E * (f * (2 * W + 2 + |v|)) := mul_le_mul_of_nonneg_left h3 hE
    _ = _ := by rw [← hW]; ring


/-! ### The profile in the three regions of the datum -/

/-- `P^{−k}`-smallness from the cold cut: `P²e^{−K log P} ≤ …`. -/
lemma exp_cut {P K : ℝ} {m : ℕ} (hP : 1 ≤ P) (hK : (m : ℝ) ≤ K) : Real.exp (-(K * Real.log P)) ≤ (P ^ m)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hl : 0 ≤ Real.log P := Real.log_nonneg hP
  have e : (P ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log P)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hP0 m)]
  rw [e]
  exact Real.exp_le_exp.mpr (by nlinarith)

section Regions

variable {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)

include hν

/-- **The cold region** `η < −K log P`. -/
lemma ev_cold_region (C : CutsData) : ∀ᶠ β in atTop, ∀ x, 0 ≤ x → Dyn.etaCoord (Dyn.refP ν β) x < -(C.K * Real.log (Dyn.refP ν β)) →
    x ≤ 1 ∧ Dyn.profF ν β x ≤ Dyn.refP ν β ∧ profEvalE ν β x ≤ (Dyn.refP ν β ^ 8)⁻¹ ∧
    refDepth ν β x ≤ Dyn.refP ν β + 20 ∧
    Real.exp (sSup (Dyn.profW ν β '' Ici 0) + 1 / 4 - 3 / 4 * refDepth ν β x) ≤ (Dyn.refP ν β ^ 8)⁻¹ := by
  obtain ⟨NH, h1⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₁, h1⟩ := h1 C
  obtain ⟨β₂, -, h2⟩ := V.refDepth_bounds
  filter_upwards [eventually_ge_atTop β₁, eventually_ge_atTop β₂, ev_scales hν,
    eventually_ge_atTop (Real.exp 100)] with β q1 q2 ⟨s1, s2, s3, s4, s5, _⟩ q3 x hx hη
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hP] at hη s5 ⊢
  have hPe : Real.exp 100 ≤ P := q3.trans s5
  have hP100 : (101 : ℝ) ≤ P := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hl100 : 100 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hPe
  have hK := PF.cutsData_K_ge_thousand C
  have hc0 := innerC0_bounds
  have hKl : 1000 * Real.log P ≤ C.K * Real.log P := mul_le_mul_of_nonneg_right hK (by linarith)
  obtain ⟨⟨-, -, -, -, hf⟩, -, -, hE, -⟩ := h1 β q1 ν hν
  rw [← hP] at hf hE
  obtain ⟨-, -, d1, -, d2, -⟩ := h2 ν hν β q2
  rw [← hP] at d1 d2
  -- the position
  have hx1 : x ≤ cutPoint (-C.K) P := by
    unfold Dyn.etaCoord at hη
    unfold cutPoint
    have h3 : x - 1 ≤ (-C.K * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  have hxc : cutPoint (-C.K) P ≤ 1 := by
    unfold cutPoint
    have h3 : (-C.K * Real.log P - innerC0) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc0.1, hc0.2]) hP0.le
    linarith
  have hx2 : x ≤ 1 := hx1.trans hxc
  obtain ⟨f1, f2, f3⟩ := hf x ⟨hx, hx1⟩
  have hE1 := hE x ⟨hx, hx1⟩
  have hpow : ∀ m : ℕ, (m : ℝ) ≤ 1000 → Real.exp (-(C.K * Real.log P)) ≤ (P ^ m)⁻¹ := fun m hm =>
    exp_cut hP1 (hm.trans hK)
  have hE2 : profEvalE ν β x ≤ 40000 * P ^ 2 * (P ^ 13)⁻¹ :=
    hE1.trans (mul_le_mul_of_nonneg_left (hpow 13 (by norm_num)) (by positivity))
  have h40 : (40000 : ℝ) ≤ P ^ 3 := by
    calc (40000 : ℝ) ≤ 101 ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP100 3
  have hE3 : profEvalE ν β x ≤ (P ^ 8)⁻¹ := by
    refine hE2.trans ?_
    have e : 40000 * P ^ 2 * (P ^ 13)⁻¹ = 40000 * (P ^ 3)⁻¹ * (P ^ 8)⁻¹ := by field_simp
    rw [e]
    have h4 : 40000 * (P ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h40
    exact mul_le_of_le_one_left (by positivity) h4
  have hd : refDepth ν β x ≤ P + 20 := d2 x ⟨hx, hx2⟩
  refine ⟨hx2, f2.trans f3, hE3, hd, ?_⟩
  -- the depth is large
  have hd2 : 1000 * Real.log P - 121 ≤ refDepth ν β x := by
    have h3 : Dyn.profW ν β x ≤ Real.log (40000 * P ^ 2 * Real.exp (-(C.K * Real.log P))) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact hE1
    have h4 : Real.log (40000 * P ^ 2 * Real.exp (-(C.K * Real.log P))) =
        Real.log 40000 + 2 * Real.log P - C.K * Real.log P := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast; ring
    have h5 : Real.log 40000 ≤ 100 + 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h6 : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      calc (40000 : ℝ) ≤ 2.7 ^ 11 := by norm_num
        _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) h7 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (100 + 1) := Real.exp_le_exp.mpr (by norm_num)
    have h6 := (abs_le.mp d1).1
    unfold refDepth
    linarith
  have h3 := (abs_le.mp d1).2
  have h4 : sSup (Dyn.profW ν β '' Ici 0) + 1 / 4 - 3 / 4 * refDepth ν β x ≤ -((8 : ℕ) * Real.log P) := by
    push_cast
    linarith
  have e : (P ^ 8)⁻¹ = Real.exp (-(((8 : ℕ) : ℝ) * Real.log P)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hP0 8)]
  rw [e]
  exact Real.exp_le_exp.mpr h4

set_option maxHeartbeats 1000000 in
/-- **The strip** `|η| ≤ K log P`. -/
lemma ev_strip_region (C : CutsData) : ∃ N : PosPoly, ∀ᶠ β in atTop, 1 ≤ N.eval (refA ν β) ∧
    ∀ x, 0 ≤ x → |Dyn.etaCoord (Dyn.refP ν β) x| ≤ C.K * Real.log (Dyn.refP ν β) →
      1 / 2 ≤ x ∧ x ≤ 3 / 2 ∧ Dyn.profF ν β x ≤ N.eval (refA ν β) ∧ refDepth ν β x ≤ N.eval (refA ν β) ∧
      |x - 1| ≤ N.eval (refA ν β) / Dyn.refP ν β ∧ gw (refA ν β) x ≤ N.eval (refA ν β) / Dyn.refP ν β := by
  obtain ⟨NH, h1⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₁, h1⟩ := h1 C
  obtain ⟨β₂, -, h2⟩ := V.refDepth_bounds
  obtain ⟨β₃, -, h3⟩ := V.strip_profile_bounds
  obtain ⟨β₄, -, h4⟩ := V.profF_strip_linear
  have hKp : 0 < C.K := by linarith [PF.cutsData_K_ge_thousand C]
  -- `N = 400(1 + K(1 + a)) + 10 N_H`
  obtain ⟨N0, hN0⟩ : ∃ N0 : PosPoly, N0 = PosPoly.linear (1000 + 200 * C.K) (200 * C.K) (by positivity) (by positivity) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : PosPoly, N = N0.add ((PosPoly.const 3 (by norm_num)).mul NH) := ⟨_, rfl⟩
  refine ⟨N, ?_⟩
  filter_upwards [eventually_ge_atTop β₁, eventually_ge_atTop β₂, eventually_ge_atTop β₃, eventually_ge_atTop β₄, ev_scales hν,
    ev_poly hν ((PosPoly.linear 3 C.K (by norm_num) hKp.le).mul (PosPoly.linear 3 C.K (by norm_num) hKp.le)) (κ := 1) one_pos
      (η := 1 / 4) (by norm_num)] with β q1 q2 q3 q4 ⟨s1, s2, s3, s4, s5, _, _, s8⟩ q5
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  have hβ0 : 0 < β := by linarith
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have hNH0 : 0 ≤ NH.eval a := NH.eval_nonneg ha0
  have eN0 : N0.eval a = 1000 + 200 * C.K + 200 * C.K * a := by rw [hN0, PosPoly.eval_linear]
  have eN : N.eval a = 1000 + 200 * C.K + 200 * C.K * a + 3 * NH.eval a := by
    rw [hN, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, eN0]
  have hKa : 0 ≤ C.K * a := by positivity
  rw [← ha, ← hP]
  refine ⟨by rw [eN]; linarith, fun x hx hη => ?_⟩
  have hc0 := innerC0_bounds
  rw [← hP, ← ha] at s8
  have hKl : C.K * Real.log P ≤ C.K * a := mul_le_mul_of_nonneg_left s8 hKp.le
  have hη' := abs_le.mp hη
  unfold Dyn.etaCoord at hη'
  -- the position
  obtain ⟨m, hm⟩ : ∃ m, m = 3 + C.K * a := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by linarith
  have hxP : |P * (x - 1)| ≤ m := by rw [abs_le]; constructor <;> linarith [hc0.1, hc0.2]
  have hmP : m * m ≤ P / 4 := by
    rw [PosPoly.eval_mul, PosPoly.eval_linear, ← ha, ← hm, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hβ0] at q5
    rw [← hP] at s5
    linarith
  have hx1 : |x - 1| ≤ m / P := by
    rw [le_div_iff₀ hP0]
    rw [abs_mul, abs_of_pos hP0] at hxP
    linarith
  have hmP2 : m / P ≤ 1 / 12 := by
    rw [div_le_iff₀ hP0]
    have h5 : 3 * m ≤ m * m := mul_le_mul_of_nonneg_right hm3 (by linarith)
    linarith
  have hx2 := abs_le.mp (hx1.trans hmP2)
  have hx3 : 1 / 2 ≤ x ∧ x ≤ 3 / 2 := ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  refine ⟨hx3.1, hx3.2, ?_, ?_, ?_, ?_⟩
  · have h5 := h4 ν hν β q4 x ⟨hx3.1, hx3.2⟩
    rw [← hP] at h5
    rw [abs_mul, abs_of_pos hP0] at hxP
    have h6 : 150 * P * |x - 1| ≤ 150 * m := by
      calc 150 * P * |x - 1| = 150 * (P * |x - 1|) := by ring
        _ ≤ 150 * m := by linarith
    rw [eN]; linarith
  · obtain ⟨-, -, d1, -, -, d3⟩ := h2 ν hν β q2
    rw [← hP] at d1 d3
    have d1' := abs_le.mp d1
    rw [eN]
    unfold refDepth
    rcases le_or_gt x 1 with hx4 | hx4
    · obtain ⟨-, -, g1, -⟩ := h3 ν hν β q3
      obtain ⟨g2, g3⟩ := g1 x ⟨hx, hx4⟩
      rw [← hP] at g2 g3
      have h5 : Real.log (P ^ 2 * Real.exp (-depth (refA ν β) 1 x) / 10 ^ 4) ≤ Dyn.profW ν β x := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact g2
      have h6 : Real.log (P ^ 2 * Real.exp (-depth (refA ν β) 1 x) / 10 ^ 4) =
          2 * Real.log P - depth (refA ν β) 1 x - Real.log (10 ^ 4) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_pow]
        push_cast; ring
      have h7 : Real.log ((10 : ℝ) ^ 4) ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        calc ((10 : ℝ) ^ 4) ≤ 2.7 ^ 10 := by norm_num
          _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h7 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h8 : P * (1 - x) ≤ m := by
        have := (abs_le.mp hxP).1
        linarith
      rw [h6] at h5
      clear h6 g2
      generalize Real.log ((10 : ℝ) ^ 4) = L at h5 h7
      linarith [d1'.2]
    · have h5 := (abs_le.mp (d3 x hx4.le)).1
      have h6 : Real.log (1 + x) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
        linarith
      linarith [d1'.2]
  · refine hx1.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    rw [eN]; linarith
  · obtain ⟨⟨-, p2, -⟩, -⟩ := h1 β q1 ν hν
    rw [← hP, ← ha] at p2
    -- `gw a x ≤ 3 gw a 1`
    have h5 : gw a x ≤ 3 * gw a 1 := by
      unfold gw
      have h6 : -(a * x ^ 2) / 2 ≤ 1 + -(a * 1 ^ 2) / 2 := by
        have h7 : a * |x - 1| ≤ 1 / 4 := by
          have h8 : a ≤ m := by
            have : a ≤ C.K * a := le_mul_of_one_le_left ha0 (by linarith [PF.cutsData_K_ge_thousand C])
            linarith
          calc a * |x - 1| ≤ m * (m / P) := mul_le_mul h8 hx1 (abs_nonneg _) (by linarith)
            _ = m * m / P := by ring
            _ ≤ 1 / 4 := by rw [div_le_iff₀ hP0]; linarith
        have h9 : -(a * x ^ 2) / 2 - -(a * 1 ^ 2) / 2 = -(a * (x - 1)) * (x + 1) / 2 := by ring
        have h10 : -(a * (x - 1)) ≤ 1 / 4 := by
          calc -(a * (x - 1)) = a * -(x - 1) := by ring
            _ ≤ a * |x - 1| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha0
            _ ≤ 1 / 4 := h7
        have h11 : -(a * (x - 1)) * (x + 1) ≤ 1 / 4 * (x + 1) := mul_le_mul_of_nonneg_right h10 (by linarith)
        linarith [hx3.2]
      calc Real.exp (-(a * x ^ 2) / 2) ≤ Real.exp (1 + -(a * 1 ^ 2) / 2) := Real.exp_le_exp.mpr h6
        _ = Real.exp 1 * Real.exp (-(a * 1 ^ 2) / 2) := Real.exp_add _ _
        _ ≤ 3 * Real.exp (-(a * 1 ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
    rw [le_div_iff₀ hP0]
    have h6 : gw a x * P ≤ 3 * (P * gw a 1) := by
      calc gw a x * P ≤ 3 * gw a 1 * P := mul_le_mul_of_nonneg_right h5 hP0.le
        _ = _ := by ring
    rw [eN]; linarith

/-- **The hot region** `η > K log P`: the reference fuel is negligible. -/
lemma ev_hot_region (C : CutsData) : ∀ᶠ β in atTop, ∀ x, 0 ≤ x → C.K * Real.log (Dyn.refP ν β) < Dyn.etaCoord (Dyn.refP ν β) x →
    1 ≤ x ∧ Dyn.profF ν β x ≤ (Dyn.refP ν β ^ 9)⁻¹ * (1 + x) := by
  obtain ⟨NH, h1⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₁, h1⟩ := h1 C
  have hE : ∀ᶠ P : ℝ in atTop, P ^ (9 : ℝ) * Real.exp (-(1 / 100) * P) ≤ 1 / 800 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 (1 / 100) (by norm_num)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 800))
  obtain ⟨P₀, hE⟩ := eventually_atTop.mp hE
  filter_upwards [eventually_ge_atTop β₁, ev_scales hν, eventually_ge_atTop (Real.exp 100), eventually_ge_atTop P₀]
    with β q1 ⟨s1, s2, s3, s4, s5, _⟩ q3 q4 x hx hη
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hP] at hη s5 ⊢
  have hPe : Real.exp 100 ≤ P := q3.trans s5
  have hP100 : (101 : ℝ) ≤ P := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hl100 : 100 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hPe
  have hK := PF.cutsData_K_ge_thousand C
  have hc0 := innerC0_bounds
  have hKl : 1000 * Real.log P ≤ C.K * Real.log P := mul_le_mul_of_nonneg_right hK (by linarith)
  obtain ⟨-, -, ⟨hot1, hot2⟩, -⟩ := h1 β q1 ν hν
  rw [← hP] at hot1 hot2
  have hx1 : 1 ≤ x := by
    unfold Dyn.etaCoord at hη
    by_contra h
    push Not at h
    have : P * (x - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
    linarith [hc0.2]
  refine ⟨hx1, ?_⟩
  rcases le_or_gt x 2 with h2 | h2
  · obtain ⟨-, h3⟩ := hot1 x hx (by linarith) h2
    refine h3.trans ?_
    have h4 : -(1 / 100 * (Dyn.etaCoord P x - 21)) ≤ 1 + -(((10 : ℕ) : ℝ) * Real.log P) := by push_cast; linarith
    have h5 : Real.exp (-(1 / 100 * (Dyn.etaCoord P x - 21))) ≤ 3 * (P ^ 10)⁻¹ := by
      calc _ ≤ Real.exp (1 + -(((10 : ℕ) : ℝ) * Real.log P)) := Real.exp_le_exp.mpr h4
        _ = Real.exp 1 * (P ^ 10)⁻¹ := by
            rw [Real.exp_add, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hP0 10)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
    have hPbig : (120000 : ℝ) ≤ P := by
      refine le_trans ?_ hPe
      have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      calc (120000 : ℝ) ≤ 2.7 ^ 12 := by norm_num
        _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) h7 12
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    calc 40000 * Real.exp (-(1 / 100 * (Dyn.etaCoord P x - 21))) ≤ 40000 * (3 * (P ^ 10)⁻¹) :=
          mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = 120000 / P * (P ^ 9)⁻¹ := by field_simp; norm_num
      _ ≤ 1 * (P ^ 9)⁻¹ := mul_le_mul_of_nonneg_right (by rw [div_le_one hP0]; exact hPbig) (by positivity)
      _ ≤ (P ^ 9)⁻¹ * (1 + x) := by
          rw [one_mul]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
  · obtain ⟨g1, -, g3⟩ := hot2 x h2.le
    have h1x : 0 < 1 + x := by linarith
    have hE0 : 0 < profEvalE ν β x := Real.exp_pos _
    have e2 : (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1x.le]; norm_num
    rw [e2] at g1
    have h3 := hE P (q4.trans s5)
    have h4 : P ^ (9 : ℝ) = P ^ 9 := by norm_cast
    rw [h4] at h3
    -- `f ≤ e^{−P/100}(1+x)⁻¹ / E`
    have h5 : Dyn.profF ν β x ≤ Real.exp (-(1 / 100 * P)) * (1 + x)⁻¹ / profEvalE ν β x := by
      rw [le_div_iff₀ hE0]; linarith
    have h6 : 0 < 1 / 800 * P ^ 2 * ((1 + x) ^ 2)⁻¹ := by positivity
    refine h5.trans ((div_le_div_of_nonneg_left (by positivity) h6 g1).trans ?_)
    have h7 : Real.exp (-(1 / 100 * P)) * (1 + x)⁻¹ / (1 / 800 * P ^ 2 * ((1 + x) ^ 2)⁻¹) =
        800 * (P ^ 9 * Real.exp (-(1 / 100) * P)) * ((P ^ 9)⁻¹ * (1 + x)) / P ^ 2 := by
      rw [show -(1 / 100) * P = -(1 / 100 * P) by ring]
      field_simp
    rw [h7]
    have h8 : 800 * (P ^ 9 * Real.exp (-(1 / 100) * P)) ≤ 1 := by linarith
    have h9 : 0 ≤ (P ^ 9)⁻¹ * (1 + x) := by positivity
    calc _ ≤ 1 * ((P ^ 9)⁻¹ * (1 + x)) / P ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 h9) (by positivity)
      _ ≤ (P ^ 9)⁻¹ * (1 + x) := by
          rw [one_mul]
          exact div_le_self h9 (one_le_pow₀ hP1)

end Regions


/-- `B ≤ C P²` for `K ≥ K₋`. -/
lemma ev_B_upper {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus : ℝ} (hKm : 0 < Kminus) :
    ∃ CB : ℝ, 0 < CB ∧ ∀ᶠ β in atTop, ∀ K, Kminus ≤ K → chartB ρ β K ≤ CB * Dyn.refP ν β ^ 2 := by
  refine ⟨(1 + 1 / Kminus) ^ 2, by positivity, ?_⟩
  filter_upwards [ev_scales hν] with β ⟨s1, s2, s3, s4, s5, _⟩ K hK
  have hK0 : 0 < K := lt_of_lt_of_le hKm hK
  have hβ0 : 0 < β := by linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hp0 : 0 ≤ pExp ρ := by
    unfold pExp
    exact div_nonneg (by linarith) (by linarith)
  have h1 : β / ((ρ : ℝ) * K) ≤ (1 + 1 / Kminus) * Dyn.refP ν β := by
    have h2 : β / ((ρ : ℝ) * K) ≤ β / Kminus := by
      apply div_le_div_of_nonneg_left hβ0.le hKm
      exact hK.trans (le_mul_of_one_le_left hK0.le hρ1)
    refine h2.trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    have h3 : β / Kminus ≤ Dyn.refP ν β / Kminus := div_le_div_of_nonneg_right s5 hKm.le
    linarith
  have h2 : 1 ≤ (1 + 1 / Kminus) * Dyn.refP ν β := by
    have : 1 ≤ 1 + 1 / Kminus := by
      have : 0 < 1 / Kminus := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le this hP1
  unfold chartB
  calc (β / ((ρ : ℝ) * K)) ^ pExp ρ ≤ ((1 + 1 / Kminus) * Dyn.refP ν β) ^ pExp ρ :=
        Real.rpow_le_rpow (by positivity) h1 hp0
    _ ≤ ((1 + 1 / Kminus) * Dyn.refP ν β) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hp2
    _ = (1 + 1 / Kminus) ^ 2 * Dyn.refP ν β ^ 2 := by
        rw [Real.rpow_two, mul_pow]

end ThermoBlowup.Datum
