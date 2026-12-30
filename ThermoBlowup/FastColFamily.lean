/-
Copyright (c) 2026. All rights reserved.

# The fast column of the constructed family: working bounds

* `fastProfile_family`: the profile facts at the scale `P_b = P_*(a)`: `E ≤ 2P²`, `Ef ≤ 100P²`,
  `Ef ≤ P^{−H₁}` for `x ≥ x(K)` and `E, Ef ≤ P^{−H₁}` for `x ≤ x(−K)`, `K ≥ 100H₁ + 300`;
* `fuelHyp_family`: the fuel realization of every `ProfileCoupledData`;
* **`fastcol_core`**: for `c_LP² ≤ λ ≤ C_ΛP²`, every eigenvector of the realized `𝓛_β` with
  eigenvalue `λ` and components of norm at most one satisfies all the bounds of
  `FastColReal.lean` with `B = 8C_ΛP`.
-/
import ThermoBlowup.FastColOp
import ThermoBlowup.FimiSpectralFamily
import ThermoBlowup.DirectHypM

open MeasureTheory Set Filter Topology
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn

/-! ### Elementary thresholds in the scale `P` -/

lemma exists_log_pow_le (C : ℝ) (n : ℕ) : ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P ≥ P₀, C * Real.log P ^ n ≤ P := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).const_mul C
  rw [mul_zero] at h
  have h1 := (h.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp h1
  refine ⟨max P₀ 1, le_max_right _ _, fun P hP => ?_⟩
  obtain ⟨h2, h3⟩ := hP₀ P ((le_max_left _ _).trans hP)
  have hP0 : 0 < P := by linarith
  rw [one_mul, add_zero, ← mul_div_assoc, div_lt_one hP0] at h2
  exact h2.le

lemma rpow_neg_eq_exp {P H : ℝ} (hP : 0 < P) : P ^ (-H) = Real.exp (-(H * Real.log P)) := by
  rw [Real.rpow_def_of_pos hP]
  congr 1
  ring

/-- The thresholds used for the fast column: for `P ≥ P₀`, `a ≤ 3 log P`. -/
lemma fast_thresholds {cL CΛ Kc H₁ Cq M : ℝ} (hcL : 0 < cL) (hH : 0 ≤ H₁) (hK : 0 ≤ Kc)
    (hM : 0 ≤ M) :
    ∃ P₀ : ℝ, 4 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ a, 1 ≤ a → a ≤ 3 * Real.log P →
      16 * a ≤ P ∧ 64 * CΛ ≤ cL ^ 2 * P ∧
      Real.exp (-(cL * P ^ 2 / (128 * a))) ≤ P ^ (-H₁) ∧
      a * (Kc * Real.log P + 2) ≤ P ∧ 2 * (Kc * Real.log P + 2) ≤ P ∧
      16 * Real.exp 7 * a ^ 3 ≤ P ∧ Real.exp (-(P / 100)) ≤ P ^ (-H₁) ∧
      72 ≤ P ∧ 8 * Cq * Real.exp M ≤ P ∧ 2 * M + 4 ≤ Real.log P ∧ 42 ≤ Real.log P := by
  obtain ⟨P₁, -, h1⟩ := exists_log_pow_le 48 1
  obtain ⟨P₂, -, h2⟩ := exists_log_pow_le (384 * H₁ / cL) 2
  obtain ⟨P₃, -, h3⟩ := exists_log_pow_le (3 * Kc + 6) 2
  obtain ⟨P₄, -, h4⟩ := exists_log_pow_le (16 * Real.exp 7 * 27) 3
  obtain ⟨P₅, -, h5⟩ := exists_log_pow_le (100 * H₁) 1
  obtain ⟨P₆, -, h6⟩ := exists_log_pow_le (2 * Kc + 4) 1
  refine ⟨max (max (max P₁ P₂) (max P₃ P₄)) (max (max P₅ P₆) (max (max 72 (64 * CΛ / cL ^ 2))
    (max (8 * Cq * Real.exp M) (Real.exp (2 * M + 42))))), ?_, fun P hP a ha1 haP => ?_⟩
  · exact le_trans (by norm_num : (4 : ℝ) ≤ 72) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  simp only [ge_iff_le, max_le_iff] at hP
  obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, ⟨p5, p6⟩, ⟨p7, p8⟩, p9, p10⟩ := hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hlog : 2 * M + 42 ≤ Real.log P := by
    rw [← Real.log_exp (2 * M + 42)]
    exact Real.log_le_log (Real.exp_pos _) p10
  have hl1 : 1 ≤ Real.log P := by linarith
  have hl0 : 0 ≤ Real.log P := by linarith
  have ha0 : 0 < a := by linarith
  have q1 := h1 P p1
  have q2 := h2 P p2
  have q3 := h3 P p3
  have q4 := h4 P p4
  have q5 := h5 P p5
  have q6 := h6 P p6
  rw [pow_one] at q1 q5 q6
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, p7, p9, by linarith, by linarith⟩
  · rw [div_le_iff₀ (by positivity)] at p8; linarith
  · rw [rpow_neg_eq_exp hP0]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    have e1 : 384 * H₁ / cL * Real.log P ^ 2 * cL = 384 * H₁ * Real.log P ^ 2 := by field_simp
    have e2 : 384 * H₁ * Real.log P ^ 2 ≤ P * cL := by
      rw [← e1]; exact mul_le_mul_of_nonneg_right q2 hcL.le
    have e3 : H₁ * Real.log P * (128 * a) ≤ H₁ * Real.log P * (128 * (3 * Real.log P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : P * cL ≤ cL * P ^ 2 := by
      have : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hP0.le hP1
      have := mul_le_mul_of_nonneg_left this hcL.le
      linarith
    have e5 : H₁ * Real.log P * (128 * (3 * Real.log P)) = 384 * H₁ * Real.log P ^ 2 := by ring
    linarith
  · have e1 : a * (Kc * Real.log P + 2) ≤ 3 * Real.log P * (Kc * Real.log P + 2 * Real.log P) :=
      mul_le_mul haP (by linarith) (by positivity) (by positivity)
    have e2 : 3 * Real.log P * (Kc * Real.log P + 2 * Real.log P) =
        (3 * Kc + 6) * Real.log P ^ 2 := by ring
    linarith
  · have e1 : 2 * (Kc * Real.log P + 2) ≤ (2 * Kc + 4) * Real.log P := by linarith
    linarith
  · have e1 : a ^ 3 ≤ (3 * Real.log P) ^ 3 := pow_le_pow_left₀ ha0.le haP 3
    have e2 : 16 * Real.exp 7 * a ^ 3 ≤ 16 * Real.exp 7 * (3 * Real.log P) ^ 3 :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : 16 * Real.exp 7 * (3 * Real.log P) ^ 3 = 16 * Real.exp 7 * 27 * Real.log P ^ 3 := by
      ring
    linarith
  · rw [rpow_neg_eq_exp hP0]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    linarith

/-! ### The profile facts at the scale `P_b` -/

/-- The scale-independent part of the profile facts used for the fast column. -/
structure FastProfile (a P μ H₁ Kc : ℝ) (E F f : ℝ → ℝ) : Prop where
  ha : 50000 ≤ a
  hexpP : Real.exp (a / 2) ≤ P
  haP : a ≤ P
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ 2 * P ^ 2
  hF : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ 100 * P ^ 2
  hf : ∀ x, 0 ≤ x → 0 < f x ∧ F x = E x * f x
  hhot : ∀ x, 1 + (Kc * Real.log P - innerC0) / P ≤ x → F x ≤ P ^ (-H₁)
  hcold : ∀ x ∈ Icc 0 (1 + (-(Kc * Real.log P) - innerC0) / P), E x ≤ P ^ (-H₁) ∧ F x ≤ P ^ (-H₁)
  hxc : 1 / 2 ≤ 1 + (-(Kc * Real.log P) - innerC0) / P ∧
    1 + (-(Kc * Real.log P) - innerC0) / P ≤ 1
  hxZ : 1 ≤ 1 + (Kc * Real.log P - innerC0) / P ∧
    1 + (Kc * Real.log P - innerC0) / P ≤ 1 + 1 / a
  hfar : ∃ R₀ : ℝ, 0 < R₀ ∧ 4 ≤ a * R₀ ^ 2 ∧ ∀ x, R₀ < x → E x ≤ 1 ∧ F x ≤ 1

set_option maxHeartbeats 1000000 in
/-- **The profile facts for the constructed family** at the scale `P_b = P_*(a)`. -/
theorem fastProfile_family {H₁ Kc : ℝ} (hH : 0 ≤ H₁) (hKc : 100 * H₁ + 300 ≤ Kc) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      FastProfile (refA ν β) (Dyn.refP ν β) (refMu ν β) H₁ Kc
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) := by
  obtain ⟨M, hMd⟩ : ∃ M, M = H₁ + 10 := ⟨_, rfl⟩
  have hM10 : 10 ≤ M := by linarith
  obtain ⟨Cq, hCq, βD, hD⟩ := directHypM_family canonColdFamily hM10
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βR, hR⟩ := react_sup_family canonColdFamily
  obtain ⟨P₀, hP₀4, hP₀⟩ := fast_thresholds (cL := 1) (CΛ := 1) (Kc := Kc) (H₁ := H₁) (Cq := Cq)
    (M := M) one_pos hH (by linarith) (by linarith)
  refine ⟨max (max βD βC) (max βR P₀), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβD, hβC⟩, hβR, hβP⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hC β hβC ν hνI
  obtain ⟨Q, H, ⟨ξm, hξm, hEm⟩, -⟩ := hD β hβD ν hν1 hν2
  have hR' := hR β hβR ν hνI
  set a := refA ν β with hadef
  set P := Dyn.refP ν β with hPdef
  have ha : 50000 ≤ a := F0.ha
  have hP8 : 10 ^ 8 ≤ P := F0.hPb
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP8
  have hβP' : β ≤ P := F0.hPβ
  have halog : a ≤ 3 * Real.log P := by
    have h1 : a ≤ 3 * Real.log β := F0.halog
    have h2 := Real.log_le_log (by linarith [F0.hβ]) hβP'
    linarith
  obtain ⟨t1, -, -, t4, t5, t6, t7, t8, t9, t10, t11⟩ :=
    hP₀ P (hβP.trans hβP') a (by linarith) halog
  have hexpP : Real.exp (a / 2) ≤ P := F0.hexpP
  -- `Q` is the maximum-defined scale
  have hQe : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) H.hPa.1
  have hQeq : Q = ThermoBlowup.refP canonK canonK' ν β := by
    have hwm : ∀ ξ ≥ 0, asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξ ≤
        asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
      intro ξ hξ
      have h1 := (H.hE ξ hξ).2
      rw [← hEm] at h1
      unfold profE at h1
      rw [max_eq_left hξ, max_eq_left hξm] at h1
      exact Real.exp_le_exp.mp h1
    unfold ThermoBlowup.refP
    rw [refWmax_eq hξm hwm]
    have h2 : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) =
        ν * Q ^ 2 / 2 := by
      rw [← hEm]; unfold profE; rw [max_eq_left hξm]
    rw [h2, show 2 * (ν * Q ^ 2 / 2) / ν = Q ^ 2 by field_simp, Real.sqrt_sq hQe.le]
  have hQ1 : P / 2 ≤ Q := by rw [hQeq]; exact F0.hP.1
  have hQ2 : Q ≤ 2 * P := by rw [hQeq]; exact F0.hP.2
  obtain ⟨c1, c2⟩ := innerC0_bounds
  have hlog0 : 0 < Real.log P := by linarith
  have hKl : 42 ≤ Kc * Real.log P := by
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ Kc) t11 (by norm_num) (by linarith)
    linarith
  have hE' : ∀ x, 0 ≤ x → 0 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
      profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 2 * P ^ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := H.hE x hx
    refine ⟨h1, h2.trans ?_⟩
    have h3 : Q ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hQe.le hQ2 2
    have h4 : ν * Q ^ 2 ≤ 1 * (2 * P) ^ 2 := mul_le_mul hν2.le h3 (by positivity) zero_le_one
    linarith
  have hFeq : ∀ x, 0 ≤ x → profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) =
      profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; rw [max_eq_left hx]
  have hpowsplit : ∀ s : ℝ, P ^ (2 : ℝ) = P ^ 2 := fun _ => Real.rpow_two P
  refine
    { ha := ha
      hexpP := hexpP
      haP := by linarith
      hμ0 := (F0.hmu).le
      hμ1 := ?_
      hE := hE'
      hF := fun x hx => ?_
      hf := fun x hx => ⟨(H.henv x hx).1, hFeq x hx⟩
      hhot := fun x hx => ?_
      hcold := fun x hx => ?_
      hxc := ⟨?_, ?_⟩
      hxZ := ⟨?_, ?_⟩
      hfar := ⟨5 * Q + 2, by linarith, ?_, fun x hx => ?_⟩ }
  · -- `μ ≤ 1`
    have h1 := F0.hmuP
    have h2 : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [F0.hβ]) ?_
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
      linarith
    have h3 : 16 * Real.exp 7 * famA canonK canonK' ν β ^ 3 * β ^ (1 - 1 / ν) ≤ P := by
      have h4 : 0 ≤ 16 * Real.exp 7 * famA canonK canonK' ν β ^ 3 := by
        have : 0 ≤ famA canonK canonK' ν β := by linarith [F0.ha]
        positivity
      calc 16 * Real.exp 7 * famA canonK canonK' ν β ^ 3 * β ^ (1 - 1 / ν) ≤
          16 * Real.exp 7 * famA canonK canonK' ν β ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 h4
        _ = 16 * Real.exp 7 * a ^ 3 := by rw [mul_one]; rfl
        _ ≤ P := t6
    have h5 : refMu ν β * P ≤ 1 * P := by rw [one_mul]; exact h1.trans h3
    exact le_of_mul_le_mul_right h5 hP0
  · -- `Ef ≤ 100P²`
    show 0 ≤ _ * _ ∧ _
    rw [hFeq x hx]
    refine ⟨mul_nonneg (hE' x hx).1 (H.henv x hx).1.le, ?_⟩
    have h1 := hR' x hx
    unfold profE
    rw [max_eq_left hx]
    refine h1.trans ?_
    have h2 : 100 * ν ≤ 100 * 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg P)
    rw [mul_one] at h3
    exact h3
  · -- the hot side
    have hd0 : 0 ≤ (Kc * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
    have hx0 : 0 ≤ x := by linarith
    show _ * _ ≤ _
    rw [hFeq x hx0]
    rcases le_total x 2 with h2 | h2
    · have h3 : Kc * Real.log P - innerC0 ≤ P * (x - 1) := by
        have h4 : (Kc * Real.log P - innerC0) / P ≤ x - 1 := by linarith
        rw [div_le_iff₀ hP0] at h4; linarith
      have h5 : (Kc * Real.log P - innerC0) / 2 ≤ Q * (x - 1) := by
        have h6 : P / 2 * (x - 1) ≤ Q * (x - 1) :=
          mul_le_mul_of_nonneg_right hQ1 (by linarith)
        linarith
      have h7 : Kc / 2 * Real.log P - 1 ≤ innerC0 + Q * (x - 1) := by linarith
      have h8 := H.hH3iii x (by linarith) h2
      have h9 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 36 * P ^ (-(H₁ + 3)) := by
        refine h8.trans ?_
        rw [rpow_neg_eq_exp hP0]
        have e1 : Real.exp (-((innerC0 + Q * (x - 1) - 20) / 50)) ≤
            Real.exp (21 / 50) * Real.exp (-((H₁ + 3) * Real.log P)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have e2 : (H₁ + 3) * Real.log P ≤ Kc / 100 * Real.log P :=
            mul_le_mul_of_nonneg_right (by linarith) hlog0.le
          linarith
        have e3 : Real.exp (21 / 50) ≤ 36 / 23 := by
          have h10 : Real.exp (21 / 50) ≤ Real.exp (1 / 2) - (Real.exp (1 / 2) - Real.exp (21 / 50)) :=
            by linarith
          have h11 := Real.exp_bound' (x := 21 / 50) (by norm_num) (by norm_num) (n := 4)
            (by norm_num)
          refine h11.trans ?_
          norm_num [Finset.sum_range_succ, Nat.factorial]
        have e4 := mul_le_mul_of_nonneg_right e3 (Real.exp_pos (-((H₁ + 3) * Real.log P))).le
        linarith
      have h10 := mul_le_mul (hE' x hx0).2 h9 (H.henv x hx0).1.le (by positivity)
      refine h10.trans ?_
      have e1 : 2 * P ^ 2 * (36 * P ^ (-(H₁ + 3))) = 72 * P ^ (-1 : ℝ) * P ^ (-H₁) := by
        have : P ^ (-(H₁ + 3)) = P ^ (-(2 : ℝ)) * P ^ (-1 : ℝ) * P ^ (-H₁) := by
          rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
        rw [this, Real.rpow_neg hP0.le 2, Real.rpow_two]
        field_simp
        ring
      rw [e1]
      refine mul_le_of_le_one_left (Real.rpow_nonneg hP0.le _) ?_
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hP0]
      exact t8
    · have h3 := H.hH3iv x h2
      refine h3.trans ?_
      have h4 : Real.exp (-(Q / 50)) / (1 + x) ≤ Real.exp (-(Q / 50)) :=
        div_le_self (Real.exp_pos _).le (by linarith)
      refine h4.trans (le_trans (Real.exp_le_exp.mpr ?_) t7)
      linarith
  · -- the cold side
    have hx0 : 0 ≤ x := hx.1
    have hlogQ : Real.log Q ≤ Real.log P + 1 := by
      have h1 := Real.log_le_log hQe hQ2
      rw [Real.log_mul (by norm_num) hP0.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogQ' : Real.log P - 1 ≤ Real.log Q := by
      have h1 := Real.log_le_log (by positivity) hQ1
      rw [Real.log_div hP0.ne' (by norm_num)] at h1
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hMQ : 0 ≤ M * Real.log Q + innerC0 := by
      have := mul_le_mul hM10 (by linarith : (1 : ℝ) ≤ Real.log Q) zero_le_one (by linarith)
      linarith
    have hin : x ∈ Icc 0 (1 + (-(M * Real.log Q) - innerC0) / Q) := by
      refine ⟨hx0, hx.2.trans ?_⟩
      have h1 : (M * Real.log Q + innerC0) / Q ≤ (Kc * Real.log P + innerC0) / P := by
        rw [div_le_div_iff₀ hQe hP0]
        have h2 : M * Real.log Q + innerC0 ≤ M * (Real.log P + 1) + 1 := by
          have := mul_le_mul_of_nonneg_left hlogQ (by linarith : 0 ≤ M)
          linarith
        have h3 : 2 * (M * (Real.log P + 1) + 1) ≤ Kc * Real.log P + innerC0 := by
          have h4 : (2 * M + 1) * Real.log P ≤ Kc * Real.log P :=
            mul_le_mul_of_nonneg_right (by linarith) hlog0.le
          linarith
        have h5 : (M * Real.log Q + innerC0) * P ≤ (M * Real.log Q + innerC0) * (2 * Q) :=
          mul_le_mul_of_nonneg_left (by linarith) hMQ
        have h6 : (M * Real.log Q + innerC0) * (2 * Q) ≤ (Kc * Real.log P + innerC0) * Q := by
          have := mul_le_mul_of_nonneg_right (by linarith :
            2 * (M * Real.log Q + innerC0) ≤ Kc * Real.log P + innerC0) hQe.le
          linarith
        linarith
      have e1 : (-(M * Real.log Q) - innerC0) / Q = -((M * Real.log Q + innerC0) / Q) := by ring
      have e2 : (-(Kc * Real.log P) - innerC0) / P = -((Kc * Real.log P + innerC0) / P) := by ring
      rw [e1, e2]
      linarith
    have hEc : profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
        4 * Cq * Real.exp M * (P ^ 2 * P ^ (-M)) := by
      refine (H.hH4 x hin).trans ?_
      have h1 : Q ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hQe.le hQ2 2
      have h2 : Real.exp (-(M * Real.log Q)) ≤ Real.exp M * P ^ (-M) := by
        rw [rpow_neg_eq_exp hP0, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hlogQ' (by linarith : 0 ≤ M)
        linarith
      have h3 : Cq * Q ^ 2 ≤ Cq * (2 * P) ^ 2 := mul_le_mul_of_nonneg_left h1 hCq.le
      calc Cq * Q ^ 2 * Real.exp (-(M * Real.log Q)) ≤
          Cq * (2 * P) ^ 2 * (Real.exp M * P ^ (-M)) :=
            mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
        _ = 4 * Cq * Real.exp M * (P ^ 2 * P ^ (-M)) := by ring
    have hfc : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 2 * P :=
      ((H.hfcold x hin).trans H.hf0).trans hQ2
    have hpow : P ^ 2 * P ^ (-M) = P ^ (-8 : ℝ) * P ^ (-H₁) := by
      rw [← Real.rpow_two, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; rw [hMd]; ring
    have hP1 : 1 ≤ P := by linarith
    have hP8' : P ^ (-8 : ℝ) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hP2' : P ^ (-2 : ℝ) = (P * P)⁻¹ := by
      rw [Real.rpow_neg hP0.le, Real.rpow_two, pow_two]
    have hPH : 0 < P ^ (-H₁) := Real.rpow_pos_of_pos hP0 _
    have hmainc : 8 * Cq * Real.exp M * P * (P ^ 2 * P ^ (-M)) ≤ P ^ (-H₁) := by
      rw [hpow]
      have h1 : 8 * Cq * Real.exp M * P * P ^ (-8 : ℝ) ≤ 1 := by
        have h2 : 8 * Cq * Real.exp M * P * P ^ (-8 : ℝ) ≤ P * P * P ^ (-2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right t9 hP0.le) hP8' (Real.rpow_nonneg hP0.le _)
            (by positivity)
        rw [hP2', mul_inv_cancel₀ (by positivity)] at h2
        exact h2
      have h3 := mul_le_mul_of_nonneg_right h1 hPH.le
      linarith
    have hX0 : 0 ≤ Cq * Real.exp M * (P ^ 2 * P ^ (-M)) := by
      have := Real.rpow_nonneg hP0.le (-M); positivity
    constructor
    · refine hEc.trans (le_trans ?_ hmainc)
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 8 * P) hX0
      linarith
    · show _ * _ ≤ _
      rw [hFeq x hx0]
      refine (mul_le_mul hEc hfc (H.henv x hx0).1.le (by linarith)).trans (le_trans ?_ hmainc)
      linarith
  · have h1 : (Kc * Real.log P + innerC0) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith
    have e2 : (-(Kc * Real.log P) - innerC0) / P = -((Kc * Real.log P + innerC0) / P) := by ring
    rw [e2]; linarith
  · have h1 : 0 ≤ (Kc * Real.log P + innerC0) / P := div_nonneg (by linarith) hP0.le
    have e2 : (-(Kc * Real.log P) - innerC0) / P = -((Kc * Real.log P + innerC0) / P) := by ring
    rw [e2]; linarith
  · have h1 : 0 ≤ (Kc * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
    linarith
  · have ha0 : 0 < a := by linarith
    have h1 : (Kc * Real.log P - innerC0) / P ≤ 1 / a := by
      rw [div_le_div_iff₀ hP0 ha0, one_mul]
      have := mul_le_mul_of_nonneg_left (by linarith : Kc * Real.log P - innerC0 ≤
        Kc * Real.log P + 2) ha0.le
      linarith
    linarith
  · have h1 : (4 : ℝ) ≤ (5 * Q + 2) ^ 2 := by nlinarith
    have h2 := mul_le_mul (by linarith : (1 : ℝ) ≤ a) h1 (by norm_num) (by linarith)
    linarith
  · have hx2 : 2 ≤ x := by linarith
    have hx0 : 0 ≤ x := by linarith
    constructor
    · refine (H.hH3ii x hx2).2.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : (5 * Q) ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg Q]
    · show _ * _ ≤ _
      rw [hFeq x hx0]
      refine (H.hH3iv x hx2).trans ?_
      rw [div_le_one (by linarith)]
      have h1 : Real.exp (-(Q / 50)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ Q / 50 := by positivity
        linarith
      linarith

/-- The profile facts give the hypotheses `FastHyp` of the real-variable analysis. -/
lemma FastProfile.fastHyp {a P μ H₁ Kc ν lam cL CΛ : ℝ} {E F f : ℝ → ℝ}
    (h : FastProfile a P μ H₁ Kc E F f) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hH : 0 ≤ H₁)
    (hcL0 : 0 < cL) (hcL1 : cL ≤ 1) (hCΛ : 100 ≤ CΛ) (h16 : 16 * a ≤ P)
    (h64 : 64 * CΛ ≤ cL ^ 2 * P) (hex : Real.exp (-(cL * P ^ 2 / (128 * a))) ≤ P ^ (-H₁))
    (hl1 : cL * P ^ 2 ≤ lam) (hl2 : lam ≤ CΛ * P ^ 2) :
    FastHyp a ν lam μ P cL CΛ (P ^ (-H₁)) (1 + (-(Kc * Real.log P) - innerC0) / P)
      (1 + (Kc * Real.log P - innerC0) / P) (evenExt E) (evenExt F) (evenExt f) := by
  have ha := h.ha
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have hxc0 : ∀ x ∈ Icc 0 (1 + (-(Kc * Real.log P) - innerC0) / P), 0 ≤ x := fun x hx => hx.1
  refine
    { ha := by linarith
      hν1 := hν1
      hν2 := hν2
      hμ0 := h.hμ0
      hμ1 := h.hμ1
      hcL0 := hcL0
      hcL1 := hcL1
      hCM := by linarith
      hPa := h16
      hPc := h64
      hlam1 := hl1
      hlam2 := hl2
      hE := fun x hx => ?_
      hF := fun x hx => ?_
      hf := fun x hx => ?_
      hε0 := Real.rpow_pos_of_pos hP0 _
      hε1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      hexp := hex
      hhot := fun x hx => ?_
      hcold := fun x hx => ?_
      hxc := h.hxc
      hxZ := ⟨h.hxZ.1, h.hxZ.2.trans ?_⟩ }
  · rw [evenExt_of_nonneg hx]
    refine ⟨(h.hE x hx).1, (h.hE x hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) hP2)⟩
  · rw [evenExt_of_nonneg hx]
    exact ⟨(h.hF x hx).1, (h.hF x hx).2.trans (mul_le_mul_of_nonneg_right hCΛ hP2)⟩
  · rw [evenExt_of_nonneg hx, evenExt_of_nonneg hx, evenExt_of_nonneg hx]
    exact ⟨(h.hf x hx).1.le, (h.hf x hx).2⟩
  · rw [evenExt_of_nonneg (by linarith [h.hxZ.1])]
    exact h.hhot x hx
  · rw [evenExt_of_nonneg hx.1, evenExt_of_nonneg hx.1]
    exact h.hcold x hx
  · have : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-! ### The fuel realization of a coupled profile -/

/-- The coefficients of every `ProfileCoupledData` are continuous, and its fuel realization
satisfies the standing hypotheses `FuelHyp` on the natural space. -/
theorem fuelHyp_family : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ∀ D : ProfileCoupledData ν β (refA ν β),
      Continuous D.prof.E ∧ Continuous D.prof.F ∧
      ∃ (hb : 0 < refA ν β / ν) (Fn : ouDomain hb),
        FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn := by
  obtain ⟨βH, hH⟩ := commonHyp_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max βH (max βZ βA), fun β hβ ν hν D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨hβH, hβZ, hβA⟩ := hβ
  obtain ⟨-, -, KE, -, hcn, -⟩ := hH β hβH ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hA β hβA ν hν _ hy hy0
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha : 50000 ≤ refA ν β := Fa.ha
  have hμ := Fa.hμ
  have hμ1 : 0 < refMu ν β := hμ.1
  have hμ2 : 4 * refMu ν β ≤ refA ν β := hμ.2
  refine ⟨by rw [D.hE_eq]; exact profE_continuous Fa, by rw [D.hF_eq]; exact profEF_continuous Fa,
    div_pos D.ha hν0, _, fuelHyp_of_profile D.ha hν0 (by rw [D.hμ_eq]; exact hμ1.le)
    (by rw [D.hμ_eq]; linarith) D.prof.hE D.prof.hE0 D.prof.hEb hcn (fun x hx => ?_)
    (fun x hx => Fa.fpos x hx.le)⟩
  rw [D.hμ_eq, D.hE_eq]
  unfold profF2 profE
  rw [max_eq_left hx.le]
  show ν * ((refA ν β * x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x -
    (refMu ν β - Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) / ν) - refA ν β * x *
      asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
    (refMu ν β - Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = 0
  field_simp
  ring

/-! ### The bounds for one real component and for the complex column -/

section Column

variable {a ν lam μ P cL CM ε xc xZ : ℝ} {E F f u u' v v' : ℝ → ℝ}

/-- All bounds of `FastColReal.lean` for one real column, `G = 33(C_M/c_L)B`. -/
lemma column_bounds (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {B G : ℝ} (hB : 0 < B) (hG : G = 33 * (CM / cL) * B)
    (hval : ∀ x ∈ Icc 0 xZ, |u x| ≤ B ∧ |v x| ≤ B) :
    B ≤ G ∧ (∀ x, 0 ≤ x → |u x| ≤ G * (1 + x) ∧ |v x| ≤ G * (1 + x)) ∧
    (∀ x ∈ Icc (0 : ℝ) 3, |u' x| ≤ 64 * CM * P * G ∧ |v' x| ≤ 64 * CM * P * G) ∧
    (∀ x, 0 ≤ x → |u' x| ≤ CM * P ^ 2 * G * (1 + x) ∧ |v' x| ≤ CM * P ^ 2 * G * (1 + x)) ∧
    (∀ x ∈ Icc 0 xc,
      |u x| + |v x| ≤ 4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B ∧
      |u' x| ≤ 20 * CM * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B) ∧
      |v' x| ≤ 20 * CM * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B)) ∧
    (∀ x, xZ ≤ x →
      |u x| ≤ B * Real.exp (-(cL / 4 * P) * (x - xZ)) + 3 * (ε * G) * (1 + x) ∧
      |v x| ≤ 9 * (CM / cL) * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
        24 * (CM / cL) * (ε * G) * (1 + x)) ∧
    ∀ x, xZ ≤ x →
      |u' x| ≤ 16 * (CM / cL) * P * B * Real.exp (-(cL / 4 * P) * (x - xZ)) +
        CM * P ^ 2 * (ε * G) * (1 + x) ∧
      |v' x| ≤ 176 * (CM / cL) ^ 2 * P * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
        6 * CM * (CM / cL) * P ^ 2 * (ε * G) * (1 + x) := by
  obtain ⟨-, -, -, -, -, -, -, -, hq0, hq1, -, -⟩ := H.basic
  have hBG : B ≤ G := by
    have h1 : B ≤ CM / cL * B := le_mul_of_one_le_left hB.le hq1
    rw [hG]; linarith
  have hG0 : 0 < G := lt_of_lt_of_le hB hBG
  have hglob := global_values H R hB hval
  rw [← hG] at hglob
  exact ⟨hBG, hglob, deriv_near H R hG0 hglob, deriv_global H R hG0 hglob,
    cold_localization H R hB hval, hot_localization_values H R hB hBG hval hglob,
    hot_localization_deriv H R hB hBG hval hglob⟩

end Column

/-- `‖z‖ ≤ 2T` from bounds of the real and imaginary parts. -/
lemma norm_le_two {z : ℂ} {T : ℝ} (h1 : |z.re| ≤ T) (h2 : |z.im| ≤ T) : ‖z‖ ≤ 2 * T := by
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith

set_option maxHeartbeats 1000000 in
/-- **The fast column of the constructed family: the working bounds.** For `c_LP² ≤ λ ≤ C_ΛP²`,
every eigenvector `φ = (u, v)` of the realized `𝓛_β` with eigenvalue `λ` and components of norm at
most one satisfies the bounds of `column_bounds` with `B = 8C_ΛP` (twice, for the two real parts). -/
theorem fastcol_core {cL CΛ H₁ Kc : ℝ} (hcL0 : 0 < cL) (hcL1 : cL ≤ 1) (hCΛ : 100 ≤ CΛ)
    (hH : 0 ≤ H₁) (hKc : 100 * H₁ + 300 ≤ Kc) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) →
        cL * Dyn.refP ν β ^ 2 ≤ lam → lam ≤ CΛ * Dyn.refP ν β ^ 2 →
        ‖(φ : H2Space (refA ν β)).1‖ ≤ 1 → ‖(φ : H2Space (refA ν β)).2‖ ≤ 1 →
        ∀ (P B G ε xc xZ : ℝ) (u u' v v' : ℝ → ℂ), P = Dyn.refP ν β → B = 8 * CΛ * P →
          G = 33 * (CΛ / cL) * B → ε = P ^ (-H₁) →
          xc = 1 + (-(Kc * Real.log P) - innerC0) / P → xZ = 1 + (Kc * Real.log P - innerC0) / P →
          u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
          v = ouRep D.ha (φ : H2Space (refA ν β)).2 → v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 →
          (∀ x, 0 ≤ x → ‖u x‖ ≤ 2 * (G * (1 + x)) ∧ ‖v x‖ ≤ 2 * (G * (1 + x))) ∧
          (∀ x ∈ Icc (0 : ℝ) 3, ‖u' x‖ ≤ 2 * (64 * CΛ * P * G) ∧
            ‖v' x‖ ≤ 2 * (64 * CΛ * P * G)) ∧
          (∀ x, 0 ≤ x → ‖u' x‖ ≤ 2 * (CΛ * P ^ 2 * G * (1 + x)) ∧
            ‖v' x‖ ≤ 2 * (CΛ * P ^ 2 * G * (1 + x))) ∧
          (∀ x ∈ Icc 0 xc,
            ‖u x‖ ≤ 2 * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B) ∧
            ‖v x‖ ≤ 2 * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B) ∧
            ‖u' x‖ ≤ 2 * (20 * CΛ * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B)) ∧
            ‖v' x‖ ≤ 2 * (20 * CΛ * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B))) ∧
          (∀ x, xZ ≤ x →
            ‖u x‖ ≤ 2 * (B * Real.exp (-(cL / 4 * P) * (x - xZ)) + 3 * (ε * G) * (1 + x)) ∧
            ‖v x‖ ≤ 2 * (9 * (CΛ / cL) * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
              24 * (CΛ / cL) * (ε * G) * (1 + x))) ∧
          ∀ x, xZ ≤ x →
            ‖u' x‖ ≤ 2 * (16 * (CΛ / cL) * P * B * Real.exp (-(cL / 4 * P) * (x - xZ)) +
              CΛ * P ^ 2 * (ε * G) * (1 + x)) ∧
            ‖v' x‖ ≤ 2 * (176 * (CΛ / cL) ^ 2 * P * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
              6 * CΛ * (CΛ / cL) * P ^ 2 * (ε * G) * (1 + x)) := by
  obtain ⟨βF, hF⟩ := fastProfile_family hH hKc
  obtain ⟨βH, hHy⟩ := fuelHyp_family
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨P₀, hP₀4, hP₀⟩ := fast_thresholds (cL := cL) (CΛ := CΛ) (Kc := Kc) (H₁ := H₁) (Cq := 1)
    (M := 0) hcL0 hH (by linarith) le_rfl
  refine ⟨max (max βF βH) (max βC P₀), fun β hβ ν hν1 hν2 D φ lam hφ hl1 hl2 hn1 hn2
    P B G ε xc xZ u u' v v' hP hB hG hε hxc hxZ hu hu' hv hv' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβF, hβH⟩, hβC, hβP⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hC β hβC ν hνI
  have FP := hF β hβF ν hν1 hν2
  obtain ⟨hEc, hFc, hb, Fn, Hn⟩ := hHy β hβH ν hνI D
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have halog : refA ν β ≤ 3 * Real.log (Dyn.refP ν β) := by
    have h1 : refA ν β ≤ 3 * Real.log β := F0.halog
    have h2 := Real.log_le_log (by linarith [F0.hβ]) hPβ
    linarith
  obtain ⟨t1, t2, t3, -, -, -, -, t8, -, -, -⟩ :=
    hP₀ (Dyn.refP ν β) (hβP.trans hPβ) (refA ν β) (by linarith) halog
  have H := FP.fastHyp (lam := lam) hν1 hν2.le hH hcL0 hcL1 hCΛ t1 t2 t3 hl1 hl2
  rw [← hP] at H hl1 hl2 t1 t2 t3 t8 FP
  rw [← hε, ← hxc, ← hxZ] at H
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  -- the profile
  have hEq : D.prof.E = profE canonK canonK' β ν (mZero canonK canonK' β ν) := D.hE_eq
  have hFq := D.hF_eq
  have hμq := D.hμ_eq
  rw [← hFq, ← hEq, ← hμq] at H FP
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (lam : ℂ) • (φ : H2Space (refA ν β)) := hφ
  obtain ⟨-, -, hP512, hlam0, -, -, -, -, -, -, -, hlam1⟩ := H.basic
  obtain ⟨R₀, hR0, hRa, hrow⟩ := FP.hfar
  have hvals := fast_values D.prof D.ha (by linarith) hν1 hν2.le hν0 FP.hμ1 (P := P) (CM := CΛ)
    (lam := lam) FP.hexpP FP.haP (by linarith) (by linarith)
    (fun x hx => (FP.hE x (le_of_lt hx)).2.trans (mul_le_mul_of_nonneg_right (by linarith) hP2))
    (fun x hx => (FP.hF x (le_of_lt hx)).2.trans (mul_le_mul_of_nonneg_right hCΛ hP2))
    hlam0.le hl2 φ hU hn1 hn2
  rw [← hu, ← hv, ← hB] at hvals
  have hxZa : xZ ≤ 1 + 1 / refA ν β := by rw [hxZ]; exact FP.hxZ.2
  have hxZ0 : 0 ≤ xZ := by linarith [H.hxZ.1]
  have hxc1 : xc ≤ 1 := H.hxc.2
  -- one real component
  have key : ∀ (L : ℂ →L[ℝ] ℝ), (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) →
      (∀ z, |L z| ≤ ‖z‖) →
      (∀ x, 0 ≤ x → |L (u x)| ≤ G * (1 + x) ∧ |L (v x)| ≤ G * (1 + x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 3, |L (u' x)| ≤ 64 * CΛ * P * G ∧ |L (v' x)| ≤ 64 * CΛ * P * G) ∧
      (∀ x, 0 ≤ x → |L (u' x)| ≤ CΛ * P ^ 2 * G * (1 + x) ∧
        |L (v' x)| ≤ CΛ * P ^ 2 * G * (1 + x)) ∧
      (∀ x ∈ Icc 0 xc,
        |L (u x)| + |L (v x)| ≤ 4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B ∧
        |L (u' x)| ≤ 20 * CΛ * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B) ∧
        |L (v' x)| ≤ 20 * CΛ * P * (4 * B * Real.exp (-(cL / 4 * P * (xc - x))) + ε * B)) ∧
      (∀ x, xZ ≤ x →
        |L (u x)| ≤ B * Real.exp (-(cL / 4 * P) * (x - xZ)) + 3 * (ε * G) * (1 + x) ∧
        |L (v x)| ≤ 9 * (CΛ / cL) * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
          24 * (CΛ / cL) * (ε * G) * (1 + x)) ∧
      ∀ x, xZ ≤ x →
        |L (u' x)| ≤ 16 * (CΛ / cL) * P * B * Real.exp (-(cL / 4 * P) * (x - xZ)) +
          CΛ * P ^ 2 * (ε * G) * (1 + x) ∧
        |L (v' x)| ≤ 176 * (CΛ / cL) ^ 2 * P * B * Real.exp (-(cL / 4 * P / 2) * (x - xZ)) +
          6 * CΛ * (CΛ / cL) * P ^ 2 * (ε * G) * (1 + x) := by
    intro L hL hL1
    have R := colODE_of_eigen D.prof D.ha hν1 hν2 hν0 hEc hFc Hn φ hU hR0 hRa hlam1 FP.hμ1
      hrow L hL hL1
    rw [← hu, ← hv, ← hu', ← hv'] at R
    obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := column_bounds H R hB0 hG (fun x hx => by
      obtain ⟨h1, h2⟩ := hvals x ⟨hx.1, hx.2.trans hxZa⟩
      rw [evenExt_of_nonneg hx.1, evenExt_of_nonneg hx.1]
      exact ⟨(hL1 _).trans h1, (hL1 _).trans h2⟩)
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · have h := k1 x hx
      rwa [evenExt_of_nonneg hx, evenExt_of_nonneg hx] at h
    · have h := k2 x hx
      rwa [oddExt_of_nonneg hx.1, oddExt_of_nonneg hx.1] at h
    · have h := k3 x hx
      rwa [oddExt_of_nonneg hx, oddExt_of_nonneg hx] at h
    · have h := k4 x hx
      rwa [evenExt_of_nonneg hx.1, evenExt_of_nonneg hx.1, oddExt_of_nonneg hx.1,
        oddExt_of_nonneg hx.1] at h
    · have h := k5 x hx
      rwa [evenExt_of_nonneg (hxZ0.trans hx), evenExt_of_nonneg (hxZ0.trans hx)] at h
    · have h := k6 x hx
      rwa [oddExt_of_nonneg (hxZ0.trans hx), oddExt_of_nonneg (hxZ0.trans hx)] at h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := key Complex.reCLM (fun r z => Complex.re_ofReal_mul r z)
    Complex.abs_re_le_norm
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := key Complex.imCLM (fun r z => Complex.im_ofReal_mul r z)
    Complex.abs_im_le_norm
  refine ⟨fun x hx => ⟨norm_le_two (r1 x hx).1 (i1 x hx).1, norm_le_two (r1 x hx).2 (i1 x hx).2⟩,
    fun x hx => ⟨norm_le_two (r2 x hx).1 (i2 x hx).1, norm_le_two (r2 x hx).2 (i2 x hx).2⟩,
    fun x hx => ⟨norm_le_two (r3 x hx).1 (i3 x hx).1, norm_le_two (r3 x hx).2 (i3 x hx).2⟩,
    fun x hx => ?_,
    fun x hx => ⟨norm_le_two (r5 x hx).1 (i5 x hx).1, norm_le_two (r5 x hx).2 (i5 x hx).2⟩,
    fun x hx => ⟨norm_le_two (r6 x hx).1 (i6 x hx).1, norm_le_two (r6 x hx).2 (i6 x hx).2⟩⟩
  obtain ⟨a1, a2, a3⟩ := r4 x hx
  obtain ⟨b1, b2, b3⟩ := i4 x hx
  exact ⟨norm_le_two (le_trans (le_add_of_nonneg_right (abs_nonneg _)) a1)
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) b1),
    norm_le_two (le_trans (le_add_of_nonneg_left (abs_nonneg _)) a1)
      (le_trans (le_add_of_nonneg_left (abs_nonneg _)) b1),
    norm_le_two a2 b2, norm_le_two a3 b3⟩

end ThermoBlowup.FastCol
