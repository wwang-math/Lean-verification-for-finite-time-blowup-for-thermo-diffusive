/-
Copyright (c) 2026. All rights reserved.

# Track EV (Part 2): Unconditional Part V theorems (#8, #2, #10, #9)

Proves four Part V primed statements from `DynStmtR2.lean` unconditionally (zero cross-track
hypotheses, zero `Need.*` hypotheses):
1. **#8 `hotflatv5:reference`** (`hotflatv5_reference_of : hotflatv5_reference_statement'`).
2. **#2 `coldtrajv5:scalarcut`** (`coldtrajv5_scalarcut_of : coldtrajv5_scalarcut_statement'`).
3. **#10 `hottempv5:initialdata`** (`hottempv5_initialdata_of : hottempv5_initialdata_statement'`).
4. **#9 `hottempv5:reserve`** (`hottempv5_reserve_of : hottempv5_reserve_statement'`).
-/
import ThermoBlowup.DynV1
import ThermoBlowup.DynStmt7
import ThermoBlowup.ColdTraj
import ThermoBlowup.HotInitial
import ThermoBlowup.HotFuelGrad
import ThermoBlowup.GaussianReserve

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.V

/-! ### Self-contained elementary helpers for `lawQB` (`depthobsv4:scalar`) -/

private noncomputable def kappaRho' (ρ : ℕ) : ℝ := (1 - 1 / (ρ : ℝ)) ^ ρ

private lemma kappaRho'_lt_half {ρ : ℕ} (hρ : 1 ≤ ρ) : kappaRho' ρ < 1 / 2 := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hnn : 0 ≤ 1 - 1 / (ρ : ℝ) := by
    rw [sub_nonneg, div_le_one hρ0]; exact_mod_cast hρ
  have h1 : 1 - 1 / (ρ : ℝ) < Real.exp (-1 / ρ) := by
    have := Real.add_one_lt_exp (show -1 / (ρ : ℝ) ≠ 0 from div_ne_zero (by norm_num) hρ0.ne')
    linarith [show -1 / (ρ : ℝ) + 1 = 1 - 1 / (ρ : ℝ) by ring]
  have h2 : kappaRho' ρ < Real.exp (-1) := by
    calc kappaRho' ρ = (1 - 1 / (ρ : ℝ)) ^ ρ := rfl
      _ < Real.exp (-1 / ρ) ^ ρ := pow_lt_pow_left₀ h1 hnn (by omega)
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : Real.exp (-1) < 1 / 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) he
  exact h2.trans h3

private lemma lawQB_chord {ρ : ℕ} (hρ : 1 ≤ ρ) {B u : ℝ} (hB : 0 < B)
    (hu0 : 0 ≤ u) (huB : u ≤ B) : lawQB ρ B (-u) ≤ kappaRho' ρ * u := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hs0 : 0 ≤ u / B := div_nonneg hu0 hB.le
  have hs1 : u / B ≤ 1 := (div_le_one hB).mpr huB
  have hnn : 0 ≤ 1 - 1 / (ρ : ℝ) := by
    rw [sub_nonneg, div_le_one hρ0]; exact_mod_cast hρ
  have hconv := (convexOn_pow ρ).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 1 - 1 / (ρ : ℝ) ∈ Set.Ici 0 from hnn)
    (show 0 ≤ 1 - u / B by linarith) hs0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have e1 : 1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) = 1 + -u / (ρ * B) := by field_simp; ring
  rw [e1] at hconv
  have h2 : B * ((1 + -u / (ρ * B)) ^ ρ - 1) ≤
      B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have e2 : B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) =
      -u + (1 - 1 / (ρ : ℝ)) ^ ρ * u := by field_simp; ring
  unfold lawQB kappaRho'
  linarith

private lemma lawQB_le_sq {ρ : ℕ} (hρ : 1 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : |z| ≤ ρ * B) :
    lawQB ρ B z ≤ 2 ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  set t := z / (ρ * B)
  have ht : |t| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ * B), div_le_one (by positivity)]
    exact hz
  have hgeom : ∀ k : ℕ, (1 + t) ^ k - 1 = t * ∑ j ∈ Finset.range k, (1 + t) ^ j := fun k => by
    rw [← geom_sum_mul (1 + t) k]; ring
  have e : (1 + t) ^ ρ - 1 - ρ * t = t * ∑ k ∈ Finset.range ρ, ((1 + t) ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, hgeom ρ]
    ring
  have e2 : (1 + t) ^ ρ - 1 - ρ * t =
      t ^ 2 * ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j := by
    rw [e]; simp_rw [hgeom]; rw [← Finset.mul_sum]; ring
  have hpos : 0 ≤ 1 + t := by linarith [neg_abs_le t]
  have hle2 : 1 + t ≤ 2 := by linarith [le_abs_self t]
  have hsum : ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ := by
    calc ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j
        ≤ ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ ρ := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_range] at hk hj
          exact (pow_le_pow_left₀ hpos hle2 j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = ∑ k ∈ Finset.range ρ, (k : ℝ) * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ k ∈ Finset.range ρ, (ρ : ℝ) * 2 ^ ρ := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
      _ = (ρ : ℝ) ^ 2 * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]; ring
  have h1 : (1 + t) ^ ρ - 1 - ρ * t ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by
    rw [e2]
    calc t ^ 2 * ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j
        ≤ t ^ 2 * ((ρ : ℝ) ^ 2 * 2 ^ ρ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg t)
      _ = (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by ring
  have hBt : B * (ρ * t) = z := by unfold t; field_simp
  calc lawQB ρ B z = B * ((1 + t) ^ ρ - 1 - ρ * t) := by unfold lawQB t; linear_combination hBt
    _ ≤ B * ((ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2) := mul_le_mul_of_nonneg_left h1 hB.le
    _ = 2 ^ ρ * z ^ 2 / B := by unfold t; field_simp

private lemma depthobs_scalar' {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C θ : ℝ, 0 < θ ∧ ∀ B A d : ℝ, 0 < B → 0 ≤ d → -B ≤ A - d → |A| ≤ θ * B →
      lawQB ρ B (A - d) ≤ (kappaRho' ρ + ε) * d + C * A ^ 2 / B := by
  have hρ1 : 1 ≤ ρ := by omega
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hκ0 : 0 ≤ kappaRho' ρ := pow_nonneg (by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < ρ)]; exact_mod_cast hρ1) ρ
  set κ := kappaRho' ρ
  set M := 1 + κ / ε
  have hM : 1 ≤ M := by have := div_nonneg hκ0 hε.le; linarith
  have hM0 : 0 < M := by linarith
  refine ⟨2 ^ ρ * M ^ 2, 1 / M, by positivity, fun B A d hB hd hz hA => ?_⟩
  have hAB : M * |A| ≤ B := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM0] at hA; linarith
  have hAB' : |A| ≤ B := le_trans (le_mul_of_one_le_left (abs_nonneg A) hM) hAB
  have hρB : B ≤ ρ * B := le_mul_of_one_le_left hB.le hρR
  have hCA : 0 ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by positivity
  rcases le_or_gt 0 (A - d) with hpos | hneg
  · have hz1 : |A - d| ≤ |A| := by rw [abs_of_nonneg hpos]; linarith [le_abs_self A]
    have h := lawQB_le_sq hρ1 hB (le_trans hz1 (le_trans hAB' hρB))
    have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
      have h1 : (A - d) ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      exact h1.trans (le_mul_of_one_le_left (sq_nonneg A) (by nlinarith))
    have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B :=
      div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ); linarith) hB.le
    have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
    linarith
  · rcases le_or_gt (κ * |A| / ε) d with hdbig | hdsmall
    · have h := lawQB_chord hρ1 hB (by linarith : 0 ≤ d - A) (by linarith : d - A ≤ B)
      rw [show -(d - A) = A - d by ring] at h
      have h1 : κ * |A| ≤ ε * d := by rw [div_le_iff₀ hε] at hdbig; linarith
      have h2 : κ * (d - A) ≤ κ * d + κ * |A| := by have := neg_abs_le A; nlinarith
      linarith
    · have hz1 : |A - d| ≤ M * |A| := by
        rw [abs_of_neg hneg]
        have h1 : d < κ / ε * |A| := by linarith [show κ * |A| / ε = κ / ε * |A| by ring]
        have h2 : -A ≤ |A| := neg_le_abs A
        have h3 : M * |A| = |A| + κ / ε * |A| := by ring
        linarith
      have h := lawQB_le_sq hρ1 hB (le_trans hz1 (le_trans hAB hρB))
      have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B :=
        div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ); linarith) hB.le
      have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
      linarith

private lemma one_add_pow_le_exp' {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (j : ℕ) :
    (1 + d) ^ j ≤ (1 + (j : ℝ) / ε) ^ j * Real.exp (ε * d) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Real.one_le_exp (by positivity : 0 ≤ ε * d)]
  · have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 + d ≤ (1 + (j : ℝ) / ε) * Real.exp (ε / j * d) := by
      have h2 := Real.add_one_le_exp (ε / j * d)
      have h3 : (1 + (j : ℝ) / ε) * (ε / j * d + 1) = 1 + d + (j : ℝ) / ε + ε / j * d := by
        field_simp [hε.ne', hjR.ne']; ring
      have h4 : 1 + d ≤ (1 + (j : ℝ) / ε) * (ε / j * d + 1) := by
        rw [h3]; have : 0 ≤ (j : ℝ) / ε := by positivity
        have : 0 ≤ ε / j * d := by positivity
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (1 + d) ^ j ≤ ((1 + (j : ℝ) / ε) * Real.exp (ε / j * d)) ^ j :=
          pow_le_pow_left₀ (by linarith) h1 j
      _ = (1 + (j : ℝ) / ε) ^ j * Real.exp (ε * d) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [hjR.ne']

/-! ### Shared auxiliary bounds for `B`, `λ`, `profF`, `refMu`, and `IsHotFlattening` -/

/-- `gwHalf a x = gw (a / 2) x`. -/
lemma gwHalf_eq_gw_half (a x : ℝ) : gwHalf a x = gw (a / 2) x := by
  unfold gwHalf gw; congr 1; ring

/-- For `2 ≤ ρ`, `K ∈ [Kminus/2, Kplus]`, and `β` large enough, `B = chartB ρ β K` dominates
`C * β + M`, `1`, `calW β + M`, and `C * refP ν β + M`. -/
lemma chartB_large_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus Kplus : ℝ}
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (C M : ℝ) :
    ∃ β₀ : ℝ, 4 < β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₀, ∀ K ∈ Icc (Kminus / 2) Kplus,
      C * β + M ≤ chartB ρ β K ∧
      1 ≤ chartB ρ β K ∧
      calW β + M ≤ chartB ρ β K ∧
      C * refP ν β + M ≤ chartB ρ β K := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKp0 : 0 < Kplus := by linarith
  set cB : ℝ := ((ρ : ℝ) * Kplus) ^ (-pExp ρ) with hcB_def
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  let Q : PosPoly := PosPoly.linear (|C| + |M| + 10) (2 * (|C| + 1)) (by positivity) (by positivity)
  obtain ⟨βQ, hβQ, hQ⟩ := posPoly_refA_mul_rpow_neg_le Q hpm1 (div_pos hcB_pos (by norm_num : (0 : ℝ) < 2))
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨max (max βQ βS) (Real.exp 4), lt_of_lt_of_le hβS (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun ν hν β hβ K hK => ?_⟩
  have hβQ' : βQ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβS' : βS ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβe : Real.exp 4 ≤ β := le_trans (le_max_right _ _) hβ
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hβ1 : 1 ≤ β := by have := Real.one_le_exp (show (0 : ℝ) ≤ 4 by norm_num); linarith
  have hsc := hS ν hν β hβS'
  have hB_lo : cB * β ^ pExp ρ ≤ chartB ρ β K := by
    have hb := (chartB_bounds hρ hKm hK.1 hK.2 hβpos).1
    have hdiv : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
      rw [div_rpow hβpos.le (mul_pos hρ0 hKp0).le, hcB_def, Real.rpow_neg (mul_pos hρ0 hKp0).le]
      ring
    linarith
  have hQ_le : Q.eval (refA ν β) * β ^ (-(pExp ρ - 1)) ≤ cB / 2 := hQ ν hν β hβQ'
  have hβp_pos : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβpos _
  have hQ_mul : Q.eval (refA ν β) * β ≤ (cB / 2) * β ^ pExp ρ := by
    have h1 := mul_le_mul_of_nonneg_right hQ_le hβp_pos.le
    have hpow : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβpos]; ring_nf; exact Real.rpow_one β
    calc Q.eval (refA ν β) * β
        = Q.eval (refA ν β) * β ^ (-(pExp ρ - 1)) * β ^ pExp ρ := by rw [mul_assoc, hpow]
      _ ≤ (cB / 2) * β ^ pExp ρ := h1
  have hQeval : Q.eval (refA ν β) = (|C| + |M| + 10) + 2 * (|C| + 1) * refA ν β := by
    simp [Q, PosPoly.eval_linear]
  have hB_ge : Q.eval (refA ν β) * β ≤ chartB ρ β K := by
    have hpos : 0 < cB * β ^ pExp ρ := mul_pos hcB_pos hβp_pos
    linarith only [hB_lo, hQ_mul, hpos]
  have hlogβ : Real.log β ≤ β := (Real.log_le_sub_one_of_pos hβpos).trans (by linarith)
  have hlog4 : 4 ≤ Real.log β := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos _) hβe
  have hll : Real.log (Real.log β) ≤ Real.log β :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hW_le : calW β ≤ 4 * β := by unfold calW; linarith
  have ha5 : (50000 : ℝ) ≤ refA ν β := hsc.1
  have hP_le : refP ν β ≤ 2 * β * refA ν β := hsc.2.2.2.2.1
  have hP0 : 0 ≤ refP ν β := by linarith only [hsc.2.2.2.2.2.1, hβpos]
  have hterm_nn : 0 ≤ 2 * (|C| + 1) * refA ν β * β := by positivity
  have hC0β : 0 ≤ |C| * β := mul_nonneg (abs_nonneg C) hβpos.le
  have hM0β : 0 ≤ |M| * β := mul_nonneg (abs_nonneg M) hβpos.le
  have hCM1 : C * β + M ≤ Q.eval (refA ν β) * β := by
    rw [hQeval]
    have h1 : C * β ≤ |C| * β := mul_le_mul_of_nonneg_right (le_abs_self C) hβpos.le
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : |M| ≤ |M| * β := le_mul_of_one_le_right (abs_nonneg M) hβ1
    linarith only [h1, h2, h3, hterm_nn, hβpos]
  have hCM2 : 1 ≤ Q.eval (refA ν β) * β := by
    rw [hQeval]; linarith only [hterm_nn, hC0β, hM0β, hβ1]
  have hCM3 : calW β + M ≤ Q.eval (refA ν β) * β := by
    rw [hQeval]
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : |M| ≤ |M| * β := le_mul_of_one_le_right (abs_nonneg M) hβ1
    linarith only [hW_le, h2, h3, hterm_nn, hC0β, hβpos]
  have hCM4 : C * refP ν β + M ≤ Q.eval (refA ν β) * β := by
    rw [hQeval]
    have h1 : C * refP ν β ≤ |C| * (2 * β * refA ν β) := by
      calc C * refP ν β ≤ |C| * refP ν β := mul_le_mul_of_nonneg_right (le_abs_self C) hP0
        _ ≤ |C| * (2 * β * refA ν β) := mul_le_mul_of_nonneg_left hP_le (abs_nonneg C)
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : |M| ≤ |M| * β := le_mul_of_one_le_right (abs_nonneg M) hβ1
    have h4 : 0 ≤ 2 * refA ν β * β := by positivity
    linarith only [h1, h2, h3, h4, hC0β, hβpos]
  exact ⟨hCM1.trans hB_ge, hCM2.trans hB_ge, hCM3.trans hB_ge, hCM4.trans hB_ge⟩

/-- Elementary global upper bound `innerTheta u ≤ 4 + |innerC0| + max 0 (-u)`. -/
lemma innerTheta_upper_linear (u : ℝ) : innerTheta u ≤ 4 + |innerC0| + max 0 (-u) := by
  rcases le_total 0 u with hu | hu
  · have h1 : innerTheta u ≤ 1 := innerTheta_le_one hu
    have h2 : 0 ≤ max 0 (-u) := le_max_left _ _
    linarith [abs_nonneg innerC0]
  · have hsub := (innerTheta_sub_le hu).2
    have hpos : 0 ≤ innerTheta u := (innerTheta_pos u).le
    have hexp : (2 + innerTheta u) * Real.exp (-innerTheta u) ≤ 2 := by
      have h1 : 2 + innerTheta u ≤ 2 * Real.exp (innerTheta u) := by
        have := Real.add_one_le_exp (innerTheta u)
        linarith
      calc (2 + innerTheta u) * Real.exp (-innerTheta u)
          ≤ 2 * Real.exp (innerTheta u) * Real.exp (-innerTheta u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (innerTheta u) * Real.exp (-innerTheta u)) := by ring
        _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hmax : -u ≤ max 0 (-u) := le_max_right _ _
    linarith [le_abs_self innerC0]

set_option maxHeartbeats 800000 in
/-- Global upper bound on the reference fuel `profF ν β x` on `[0, ∞)` and sharper bound on
`[2, ∞)` for all large `β`. -/
lemma profF_global_upper :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      (∀ x ≥ 0, 0 < profF ν β x ∧ profF ν β x ≤ 2 * β * (1 + x) ^ (1 / 4 : ℝ)) ∧
      (∀ x ≥ 2, profF ν β x ≤ (1 + x) ^ (refMu ν β / refA ν β)) ∧
      0 < refMu ν β ∧ refMu ν β / refA ν β ≤ 1 / 4 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨max (max (max βZ βA) βS) (10 + |innerC0|),
    lt_of_lt_of_le hβS (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun ν hν β hβ => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hβ)
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hβ)
  have hβS' : βS ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβc0 : 10 + |innerC0| ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  have hsc := hS ν hν β hβS'
  have hβ2 : 2 ≤ β := by linarith only [hβS, hβS']
  have ha0 : 0 < refA ν β := by linarith only [hsc.1]
  have hμpos : 0 < refMu ν β := F.hμ.1
  have hμa_le : refMu ν β / refA ν β ≤ 1 / 4 := by
    rw [div_le_iff₀ ha0]
    have := F.hμ.2
    change 4 * refMu ν β ≤ refA ν β at this
    linarith
  have hμa_nn : 0 ≤ refMu ν β / refA ν β := div_nonneg hμpos.le ha0.le
  have hβ3 : (6 : ℝ) ≤ β ^ 3 := by
    have h1 : (2 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hβ2 3
    norm_num at h1; linarith
  have hhot2 : ∀ x ≥ 2, profF ν β x ≤ (1 + x) ^ (refMu ν β / refA ν β) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hf2 := F.hotf2 x hx
    have hA_le : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 1 := by
      have h1 := F.hA.2
      have h3 : 6 / β ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hβ3
      linarith
    have hexp_le : Real.exp (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 / 25)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [F.hPb])
    have hxpow : (x / 2) ^ (refMu ν β / refA ν β) ≤ (1 + x) ^ (refMu ν β / refA ν β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hμa_nn
    have hprod : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
        Real.exp (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 / 25)) ≤ 1 := by
      have hA0 := F.hA.1.le
      nlinarith [Real.exp_pos (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 / 25))]
    have hf2' : profF ν β x ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
        Real.exp (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 / 25)) *
        (x / 2) ^ (refMu ν β / refA ν β) := by
      simpa [profF, refMu, refA, famMu, famA, abs_of_nonneg hx0] using hf2
    calc profF ν β x
        ≤ 1 * (x / 2) ^ (refMu ν β / refA ν β) :=
          hf2'.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by positivity) _))
      _ = (x / 2) ^ (refMu ν β / refA ν β) := one_mul _
      _ ≤ (1 + x) ^ (refMu ν β / refA ν β) := hxpow
  refine ⟨fun x hx => ?_, hhot2, hμpos, hμa_le⟩
  have hfpos : 0 < profF ν β x := by
    simpa [profF, abs_of_nonneg hx] using F.fpos x hx
  refine ⟨hfpos, ?_⟩
  have h1x : 1 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  by_cases h1 : x ≤ aEll β (mZero canonK canonK' β ν)
  · obtain ⟨hfeq, _, hU0, hU2, _⟩ := F.cold x ⟨hx, h1⟩
    have hfeq' : profF ν β x = β * ν * (cPiece canonK canonK' β ν (mZero canonK canonK' β ν)).1 x := by
      simpa [profF, abs_of_nonneg hx] using hfeq
    rw [hfeq']
    have hνU : ν * (cPiece canonK canonK' β ν (mZero canonK canonK' β ν)).1 x ≤ 2 := by
      nlinarith only [hν.1, hν.2, hU0, hU2]
    have h1' : β * ν * (cPiece canonK canonK' β ν (mZero canonK canonK' β ν)).1 x ≤ 2 * β := by
      rw [mul_assoc]; nlinarith only [hνU, F.hβ]
    nlinarith only [h1', h1x, F.hβ]
  · push Not at h1
    by_cases h2 : x ≤ aR β (mZero canonK canonK' β ν)
    · obtain ⟨Δ, hfeq, hΔ, _⟩ := F.mid x h1 h2
      have hfeq' : profF ν β x = innerTheta ((mZero canonK canonK' β ν).1 *
          (innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) + Δ -
            (mZero canonK canonK' β ν).2.1)) := by
        simpa [profF, abs_of_nonneg hx] using hfeq
      have harg_lo : -(2 * cutZ β + 4) ≤ (mZero canonK canonK' β ν).1 *
          (innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) + Δ -
            (mZero canonK canonK' β ν).2.1) := by
        have hP0 : 0 < Pstar (mZero canonK canonK' β ν).2.2.2.1 := by linarith [F.hPb]
        have hη1 : -cutZ β ≤ innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) := by
          have := F.hηℓ
          nlinarith
        have hΔ1 : |Δ| ≤ 1 := by
          have hs := F.hsmall
          have hz := F.hzEps
          have hZ1 : (1 : ℝ) ≤ cutZ β := by unfold cutZ; linarith [F.hlog]
          have hZ5 : cutZ β ≤ cutZ β ^ 5 := le_self_pow₀ hZ1 (by norm_num)
          have hε0 := F.hε0
          nlinarith
        have hs1 : |(mZero canonK canonK' β ν).2.1| ≤ 1 := by
          have h := F.hs1; rw [abs_le]; exact h
        have hlam1 := F.hlam1
        have hsum : -(cutZ β + 2) ≤ innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) +
            Δ - (mZero canonK canonK' β ν).2.1 := by
          linarith [(abs_le.mp hΔ1).1, (abs_le.mp hs1).2]
        nlinarith [hlam1.1, hlam1.2, F.hlog, show 0 ≤ cutZ β by unfold cutZ; linarith [F.hlog]]
      have hcutZ_le : 4 + |innerC0| + (2 * cutZ β + 4) ≤ 2 * β := by
        have hZ1 : (1 : ℝ) ≤ cutZ β := by unfold cutZ; linarith [F.hlog]
        have hZ7 : cutZ β ≤ cutZ β ^ 7 := le_self_pow₀ hZ1 (by norm_num)
        linarith [F.hbig, hβc0]
      have hf_le : profF ν β x ≤ 2 * β := by
        rw [hfeq']
        have hth := innerTheta_upper_linear ((mZero canonK canonK' β ν).1 *
          (innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) + Δ -
            (mZero canonK canonK' β ν).2.1))
        have hmax : max 0 (-((mZero canonK canonK' β ν).1 *
            (innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1) + Δ -
              (mZero canonK canonK' β ν).2.1))) ≤ 2 * cutZ β + 4 := by
          apply max_le
          · unfold cutZ; linarith [F.hlog]
          · linarith
        linarith
      nlinarith
    · push Not at h2
      by_cases h3 : x ≤ 2
      · have hf12 := F.hotf12 x ⟨h2, h3⟩
        have hA_le : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 1 := by
          have h1 := F.hA.2
          have hβp : 0 < β ^ 3 := pow_pos F.hβ 3
          have hdiv := (div_le_one hβp).mpr hβ3
          linarith only [h1, hdiv]
        have hexp_le : Real.exp (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 *
            (x - aR β (mZero canonK canonK' β ν)) / 20)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hP0 : 0 < Pstar (mZero canonK canonK' β ν).2.2.2.1 := by linarith [F.hPb]
            have : 0 ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1 *
                (x - aR β (mZero canonK canonK' β ν)) / 20 := by nlinarith
            linarith)
        have hf_le : profF ν β x ≤ 1 := by
          have hf12' : profF ν β x ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
              Real.exp (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 *
                (x - aR β (mZero canonK canonK' β ν)) / 20)) := by
            simpa [profF, abs_of_nonneg hx] using hf12
          nlinarith [F.hA.1, Real.exp_pos (-(Pstar (mZero canonK canonK' β ν).2.2.2.1 *
            (x - aR β (mZero canonK canonK' β ν)) / 20))]
        nlinarith
      · push Not at h3
        have hf2 := hhot2 x h3.le
        have hpow : (1 + x) ^ (refMu ν β / refA ν β) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hμa_le
        have h1x' : 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
        nlinarith

set_option maxHeartbeats 800000 in
/-- Upper bound `refMu ν β / refA ν β ≤ 10000 * (refA ν β) ^ 2 * β ^ (-ν⁻¹)` for all large `β`
and `ν ∈ [1/2, 1]`. -/
lemma refMu_div_refA_le :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      refMu ν β / refA ν β ≤ 10000 * (refA ν β) ^ 2 * β ^ (-ν⁻¹) := by
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨max βA βS, lt_of_lt_of_le hβS (le_max_right _ _), fun ν hν β hβ => ?_⟩
  have hβA : βA ≤ β := le_trans (le_max_left _ _) hβ
  have hβS' : βS ≤ β := le_trans (le_max_right _ _) hβ
  have hsc := hS ν hν β hβS'
  have hpt := (hA ν hν).2.2.2.2.2.2.2 β hβA
  obtain ⟨_, _, _, _, _, _, _, _, _, hAlog, _, hMu_est, _⟩ := hpt
  have ha5 : (50000 : ℝ) ≤ refA ν β := hsc.1
  have ha0 : 0 < refA ν β := by linarith
  have hβpos : 0 < β := by linarith [hβS, hβS']
  have hνpos : 0 < ν := by linarith [hν.1]
  have hlogβ_pos : 0 < Real.log β := by
    have : (1 : ℝ) < β := by linarith [hβS, hβS']
    exact Real.log_pos this
  set M := refA ν β * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν))) with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hMu_hi : refMu ν β ≤ 2 * M := by
    have h1 : refMu ν β - M ≤ 5 / refA ν β * M := (abs_le.mp hMu_est).2
    have h5a : 5 / refA ν β ≤ 1 := (div_le_one ha0).mpr (by linarith)
    nlinarith
  have hdiv_le : refMu ν β / refA ν β ≤
      2 * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν))) := by
    rw [div_le_iff₀ ha0]
    have : 2 * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν))) * refA ν β = 2 * M := by
      rw [hM_def]; ring
    linarith
  -- Bound `√(2 a / (π ν)) ≤ a`: since `π * ν ≥ 3/2 > 1` and `a ≥ 50000`, `2a / (π ν) ≤ 2a ≤ a^2`
  have hsqrt : √(2 * refA ν β / (Real.pi * ν)) ≤ refA ν β := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hden : 1 ≤ Real.pi * ν := by nlinarith [hν.1]
    have hq : 2 * refA ν β / (Real.pi * ν) ≤ refA ν β ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc √(2 * refA ν β / (Real.pi * ν)) ≤ √(refA ν β ^ 2) := Real.sqrt_le_sqrt hq
      _ = refA ν β := Real.sqrt_sq ha0.le
  -- Bound `exp(-a / (2ν)) ≤ exp 7 * (log β) * β^(-ν⁻¹)`
  have hA_lo : 2 * Real.log β - Real.log (Real.log β) - 7 ≤ refA ν β := by
    have := (abs_le.mp hAlog).1
    change -(Real.log (Real.log β) + 7) ≤ refA ν β - 2 * Real.log β at this
    linarith
  have hexp_le : Real.exp (-(refA ν β / (2 * ν))) ≤ Real.exp 7 * refA ν β * β ^ (-ν⁻¹) := by
    have h2ν_pos : 0 < 2 * ν := by linarith
    have hinv2ν : 1 / (2 * ν) ≤ 1 := by rw [div_le_one h2ν_pos]; linarith [hν.1]
    have hll_nn : 0 ≤ Real.log (Real.log β) := by
      have : 1 ≤ Real.log β := by linarith [hsc.2.2.1, ha5]
      exact Real.log_nonneg this
    have hexp_arg : -(refA ν β / (2 * ν)) ≤ 7 + Real.log (Real.log β) + (-ν⁻¹) * Real.log β := by
      have h1 : -(refA ν β / (2 * ν)) ≤ -(2 * Real.log β - Real.log (Real.log β) - 7) / (2 * ν) := by
        rw [neg_div]
        have := div_le_div_of_nonneg_right hA_lo h2ν_pos.le
        linarith only [this]
      have h2 : -(2 * Real.log β - Real.log (Real.log β) - 7) / (2 * ν) =
          (-ν⁻¹) * Real.log β + (Real.log (Real.log β) + 7) * (1 / (2 * ν)) := by
        field_simp [hνpos.ne']
        ring
      have h3 : (Real.log (Real.log β) + 7) * (1 / (2 * ν)) ≤ Real.log (Real.log β) + 7 := by
        nlinarith only [hinv2ν, hll_nn]
      linarith only [h1, h2, h3]
    have hstep := Real.exp_le_exp.mpr hexp_arg
    rw [Real.exp_add, Real.exp_add, Real.exp_log hlogβ_pos, mul_comm (-ν⁻¹) (Real.log β),
      ← Real.rpow_def_of_pos hβpos] at hstep
    have hlog_le_a : Real.log β ≤ refA ν β := hsc.2.1
    have hrpow0 : 0 ≤ β ^ (-ν⁻¹) := Real.rpow_nonneg hβpos.le _
    calc Real.exp (-(refA ν β / (2 * ν)))
        ≤ Real.exp 7 * Real.log β * β ^ (-ν⁻¹) := hstep
      _ ≤ Real.exp 7 * refA ν β * β ^ (-ν⁻¹) := by gcongr
  have hexp7 : Real.exp 7 ≤ 5000 := by
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    have he7 : Real.exp 7 ≤ (3 : ℝ) ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he1 7
    norm_num at he7
    linarith
  calc refMu ν β / refA ν β
      ≤ 2 * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν))) := hdiv_le
    _ ≤ 2 * refA ν β * (Real.exp 7 * refA ν β * β ^ (-ν⁻¹)) := by
        have h1 : 0 ≤ √(2 * refA ν β / (Real.pi * ν)) := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.exp (-(refA ν β / (2 * ν))) := (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hexp_le h2 (by positivity)
    _ = 2 * Real.exp 7 * refA ν β ^ 2 * β ^ (-ν⁻¹) := by ring
    _ ≤ 10000 * refA ν β ^ 2 * β ^ (-ν⁻¹) := by
        have : 0 ≤ refA ν β ^ 2 * β ^ (-ν⁻¹) := by positivity
        nlinarith

/-- Any smooth hot flattening `ell` (`IsHotFlattening R ell`) is monotone nondecreasing on `[0, ∞)`
and maps `[4 R, ∞)` into `[4 R, 6 R]`. -/
lemma hotFlattening_monotoneOn_Ici {R : ℝ} {ell : ℝ → ℝ} (h : IsHotFlattening R ell) :
    MonotoneOn ell (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.1.continuous.continuousOn
    (fun x _ => (h.1.differentiable (by simp) x).differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact (h.2.2.2.1 x hx.le).1

lemma hotFlattening_mem_Icc_of_ge {R : ℝ} {ell : ℝ → ℝ} (hR : 0 < R)
    (h : IsHotFlattening R ell) {X : ℝ} (hX : 4 * R ≤ X) :
    4 * R ≤ ell X ∧ ell X ≤ 6 * R := by
  have hmono := hotFlattening_monotoneOn_Ici h
  have h4 : ell (4 * R) = 4 * R := h.2.1 (4 * R) ⟨by linarith only [hR], le_rfl⟩
  have hlo : 4 * R ≤ ell X := by
    rw [← h4]
    exact hmono (Set.mem_Ici.mpr (by linarith only [hR])) (Set.mem_Ici.mpr (by linarith only [hR, hX])) hX
  rcases le_total X (8 * R) with hX8 | hX8
  · have h8 : ell (8 * R) = 6 * R := h.2.2.1 (8 * R) le_rfl
    exact ⟨hlo, by
      rw [← h8]
      exact hmono (Set.mem_Ici.mpr (by linarith only [hR, hX])) (Set.mem_Ici.mpr (by linarith only [hR])) hX8⟩
  · rw [h.2.2.1 X hX8]
    exact ⟨by linarith only [hR], le_rfl⟩

/-! ### 1. #8 `hotflatv5:reference` (`hotflatv5_reference_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional proof of #8 `hotflatv5:reference` (`DynStmtR2.hotflatv5_reference_statement'`).** -/
theorem hotflatv5_reference_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    hotflatv5_reference_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nδ R Kh hR hKh
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  have hp_pos : 0 < pExp ρ := by linarith
  -- Choose `Cconst` and `N` independent of `ε`
  set Cconst : ℝ := max 450 ((21 / 10 : ℝ) * (Nδ.deg : ℝ) + pExp ρ) with hCconst_def
  have hCconst_pos : 0 < Cconst := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 450) (le_max_left _ _)
  let N : PosPoly := PosPoly.const 1 one_pos
  -- Thresholds for `βstar` (independent of `ε`)
  obtain ⟨βP, hProf⟩ := hotflatv5_profile_of_snapshot
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  -- Ensure `B ≥ calW β + 2 log(4 / R) + 20` so `4 R / λ ≥ 100`
  obtain ⟨βB, hβB, hB⟩ := chartB_large_bounds hρ hKm hKmp 1 (2 * |Real.log (4 / R)| + 24)
  -- Ensure `Ng(a) * M₀(a) * β^{1 - p} ≤ 1` so `|h| ≤ 1`
  obtain ⟨βg1, hβg1, hg1⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) hpm1 one_pos
  -- Ensure `Kh * log P + |innerC0| + Kh ≤ P / 20` (for `bh ≥ 1/2` and `|bh'/bh| ≤ e`)
  -- Since `P ≥ β` and `log P ≤ 3 a`, `(Kh * 3 * a + |innerC0| + Kh) / β ≤ 1 / 20`
  let Qbh : PosPoly := PosPoly.linear (|innerC0| + Kh + 1) (3 * Kh) (by positivity) (by positivity)
  obtain ⟨βbh, hβbh, hbh⟩ := posPoly_refA_mul_rpow_neg_le Qbh one_pos (show (0 : ℝ) < 1 / 20 by norm_num)
  set βstar : ℝ := max (max (max βP βS) (max βZ βA)) (max (max βB βg1) (max βbh (Real.exp 20))) with hβstar_def
  have hβstar_gt1 : 1 < βstar := by
    have : (1 : ℝ) < βS := by linarith
    exact lt_of_lt_of_le this (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨Cconst, N, βstar, hCconst_pos, hβstar_gt1, fun ε hε => ?_⟩
  -- ε-dependent thresholds
  let ε₁ : ℝ := min (ε / 10) 1
  have hε₁ : 0 < ε₁ := lt_min (by positivity) one_pos
  obtain ⟨βe1, hβe1, he1⟩ := posPoly_refA_mul_rpow_neg_le Ng hp_pos hε₁
  obtain ⟨βe2, hβe2, he2⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) hpm1 hε₁
  obtain ⟨βe3, hβe3, he3⟩ := posPoly_refA_mul_rpow_neg_le Nδ hpm1 hε
  set βε : ℝ := max (max βstar (Real.exp (3 / ε))) (max (max βe1 βe2) βe3) with hβε_def
  refine ⟨βε, le_trans (le_max_left _ _) (le_max_left _ _), fun y s₀ s₁ hctx hβ₀ hH1 s hs => ?_⟩
  have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  -- Propagate `βε ≤ y.β s` via `ChartPathCtx.β_ge_initial`
  have hβ_ge : βε ≤ y.β s :=
    hβ₀.trans (ChartPathCtx.β_ge_initial hctx (fun t ht => (hH1 t ht).2.2.1) hs_cc)
  set β := y.β s with hβ_def
  set K := y.K s with hK_def
  set ys := y.state s with hys_def
  set a := ys.a ν with ha_def
  set P := ys.P ν with hP_def
  set B := ys.B ρ with hB_def
  set e := ys.speedE ν ρ with he_def
  set lam := ys.lam ρ with hlam_def
  have hβstar_le : βstar ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_ge
  have hβP : βP ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβstar_le
  have hβS' : βS ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβstar_le
  have hβZ' : βZ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβstar_le
  have hβA' : βA ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβstar_le
  have hβB' : βB ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβstar_le
  have hβg1' : βg1 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβstar_le
  have hβbh' : βbh ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβstar_le
  have hβexp20 : Real.exp 20 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβstar_le
  have hβexpε : Real.exp (3 / ε) ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_ge
  have hβe1' : βe1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ_ge)
  have hβe2' : βe2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ_ge)
  have hβe3' : βe3 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ_ge)
  have hsc := hS ν hν β hβS'
  have hgs := hH1 s hs_cc
  have hKmem : K ∈ Icc (Kminus / 2) Kplus := ⟨hgs.1, hgs.2.1⟩
  have hBbig := hB ν hν β hβB' K hKmem
  have ha5 : (50000 : ℝ) ≤ a := hsc.1
  have ha0 : 0 < a := by linarith only [ha5]
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβexp20
  have hβ_le_P : β ≤ P := hsc.2.2.2.2.2.1
  have hPpos : 0 < P := by linarith only [hβpos, hβ_le_P]
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ β := by have := Real.one_le_exp (show (0 : ℝ) ≤ 20 by norm_num); linarith only [this, hβexp20]
    linarith only [h1, hβ_le_P]
  have he_nn : 0 ≤ e := hgs.2.2.1
  have he_le : e ≤ ε₁ := (hgs.2.2.2.1).trans (he1 ν hν β hβe1')
  have hbhc_le : |ys.b| + |y.h s| + |y.cVelWithin ν s₀ s₁ s| ≤ ε₁ := by
    have h1 := hgs.2.2.2.2
    have h2 : Ng.eval a * deltaScale M₀ ρ a β = (Ng.mul M₀).eval a * β ^ (-(pExp ρ - 1)) := by
      unfold deltaScale
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]
      ring
    rw [h2] at h1
    exact h1.trans (he2 ν hν β hβe2')
  have hb_le : |ys.b| ≤ ε₁ := by linarith [abs_nonneg (y.h s), abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
  have hh_le : |y.h s| ≤ ε₁ := by linarith [abs_nonneg ys.b, abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
  have hc_le : |y.cVelWithin ν s₀ s₁ s| ≤ ε₁ := by linarith [abs_nonneg ys.b, abs_nonneg (y.h s)]
  have hh1 : |y.h s| ≤ 1 := hh_le.trans (min_le_right _ _)
  -- Lower bound `4 * R / lam ≥ 100`
  have h4R_ge : 100 ≤ 4 * R / lam := by
    have hlam_pos : 0 < lam := Real.exp_pos _
    rw [le_div_iff₀ hlam_pos]
    have hlog_lam : Real.log lam = (calW β - B) / 2 + y.h s := log_lam_eq ys ρ
    have h1 : Real.log (4 / R) ≤ |Real.log (4 / R)| := le_abs_self _
    have hW_B : calW β + (2 * |Real.log (4 / R)| + 24) ≤ B := hBbig.2.2.1
    have hlam_le : lam ≤ R / 4 * Real.exp (-10) := by
      have harg : (calW β - B) / 2 + y.h s ≤ Real.log (R / 4) - 10 := by
        have hlog_inv : Real.log (R / 4) = -Real.log (4 / R) := by
          rw [← Real.log_inv, inv_div]
        linarith [(abs_le.mp hh1).2]
      calc lam = Real.exp ((calW β - B) / 2 + y.h s) := rfl
        _ ≤ Real.exp (Real.log (R / 4) - 10) := Real.exp_le_exp.mpr harg
        _ = R / 4 * Real.exp (-10) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
    have hexp10 : (100 : ℝ) * Real.exp (-10) ≤ 16 := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith only [this]
      rw [Real.exp_neg]
      have hinv : (Real.exp 10)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h10
      nlinarith only [hinv]
    calc 100 * lam ≤ 100 * (R / 4 * Real.exp (-10)) := mul_le_mul_of_nonneg_left hlam_le (by norm_num)
      _ = R / 4 * (100 * Real.exp (-10)) := by ring
      _ ≤ R / 4 * 16 := mul_le_mul_of_nonneg_left hexp10 (by positivity)
      _ = 4 * R := by ring
  -- Instantiate `hotflatv5_profile_of_snapshot` for `x ∈ [4 R / lam, 6 R / lam]`
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hν
  have F := hA β hβA' ν hν _ hy hy0
  have hlogP_div_P : 80 * Real.log P / P ≤ 80 := by
    have h1 : Real.log P ≤ P := (Real.log_le_sub_one_of_pos hPpos).trans (by linarith)
    rw [div_le_iff₀ hPpos]; linarith
  have hprof_part : ∀ x ∈ Icc (4 * R / lam) (6 * R / lam),
      |ys.yh ν x - (-B + 2 * Real.log P - 2 * Real.log (lam * x))| ≤ Cconst ∧
      |profW' ν β x| + x * |deriv (profW' ν β) x| ≤ Cconst / x ∧
      |x * profW' ν β x + 2| ≤ ε ∧
      |refSdotV ν β x| ≤ Cconst := by
    intro x hx
    have hx100 : 100 ≤ x := h4R_ge.trans hx.1
    have hxpos : 0 < x := by linarith
    have hx_ge : x ≥ aR β (mZero canonK canonK' β ν) + 80 * Real.log P / P := by
      linarith [F.hR2, hlogP_div_P]
    obtain ⟨hWlog, ⟨w'', hw'', hw''_bd⟩, hxw', ⟨wd, hwd, hwd_bd⟩⟩ := hProf β hβP ν hν x hx_ge
    -- (a) `yh - (-B + 2 log P - 2 log (lam * x)) = profW - (2 log P - 2 log x)`
    have ha_part : |ys.yh ν x - (-B + 2 * Real.log P - 2 * Real.log (lam * x))| ≤ Cconst := by
      have heq : ys.yh ν x - (-B + 2 * Real.log P - 2 * Real.log (lam * x)) =
          profW ν β x - (2 * Real.log P - 2 * Real.log x) := by
        unfold ChartState.yh ChartState.Wh
        have hlam_pos : 0 < lam := Real.exp_pos _
        rw [Real.log_mul hlam_pos.ne' hxpos.ne', log_lam_eq ys ρ]
        change profW ν β x - (calW β + 2 * y.h s) -
            (-B + 2 * Real.log P - 2 * ((calW β - B) / 2 + y.h s + Real.log x)) = _
        ring
      rw [heq]
      have hlog50 : Real.log 50 ≤ 450 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50)).trans (by norm_num)
      exact hWlog.trans (hlog50.trans (le_max_left _ _))
    -- Agreement of `profW' ν β` with `asmW'` on open `Ioi 0 ∈ 𝓝 x`
    have hev : profW' ν β =ᶠ[𝓝 x] asmW' canonK canonK' β ν (mZero canonK canonK' β ν) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hxpos)] with t ht
      exact ite_eq_left_iff.mpr fun h => absurd (le_of_lt (Set.mem_Ioi.mp ht)) h
    have hval_w' : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := hev.eq_of_nhds
    have hderiv_w' : deriv (profW' ν β) x = w'' := by
      rw [hev.deriv_eq, hw''.deriv]
    -- (b) `|profW'| + x |deriv profW'| ≤ 6 / x ≤ Cconst / x`
    have hb_part : |profW' ν β x| + x * |deriv (profW' ν β) x| ≤ Cconst / x := by
      rw [hval_w', hderiv_w']
      refine hw''_bd.trans (div_le_div_of_nonneg_right ?_ hxpos.le)
      exact (by norm_num : (6 : ℝ) ≤ 450).trans (le_max_left _ _)
    -- (c) `|x * profW' + 2| ≤ 3 / a ≤ ε`
    have hc_part : |x * profW' ν β x + 2| ≤ ε := by
      rw [hval_w']
      refine hxw'.trans ?_
      change 3 / a ≤ ε
      rw [div_le_iff₀ ha0]
      have hlogε : 3 / ε ≤ Real.log β := by
        rw [← Real.log_exp (3 / ε)]
        exact Real.log_le_log (Real.exp_pos _) hβexpε
      have h3a : 3 / ε ≤ a := hlogε.trans hsc.2.1
      have := (div_le_iff₀ hε).mp h3a
      linarith only [this]
    -- (d) `|refSdotV| = |β * wd| ≤ 450 ≤ Cconst`
    have hd_part : |refSdotV ν β x| ≤ Cconst := by
      unfold refSdotV refDot
      rw [hwd.deriv]
      exact hwd_bd.trans (le_max_left _ _)
    exact ⟨ha_part, hb_part, hc_part, hd_part⟩
  -- (e) `|y.aEffWithin / a - 1| ≤ ε`
  have he_part : |y.aEffWithin ν s₀ s₁ s / a - 1| ≤ ε := by
    have heq : y.aEffWithin ν s₀ s₁ s / a - 1 = y.cVelWithin ν s₀ s₁ s / a := by
      unfold ChartTraj.aEffWithin ChartTraj.aEffOn
      change (a + y.cVelWithin ν s₀ s₁ s) / a - 1 = _
      field_simp [ha0.ne']
      ring
    rw [heq, abs_div, abs_of_pos ha0]
    calc |y.cVelWithin ν s₀ s₁ s| / a ≤ ε₁ / 1 := div_le_div₀ hε₁.le hc_le one_pos (by linarith)
      _ = ε₁ := div_one _
      _ ≤ ε := (min_le_left _ _).trans (by linarith)
  -- (f) `|deriv (fun t => (y.state t).Wh) s| ≤ ε * a`
  have hβe1 : Real.exp 1 ≤ β := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20)).trans hβexp20
  have hWdot_bds := calWdot_bounds hβe1
  have hWdot : calWdot β ≤ 4 := hWdot_bds.2
  have hWdot0 : 0 ≤ calWdot β := by linarith only [hWdot_bds.1]
  have hf_part : |deriv (fun t => (y.state t).Wh) s| ≤ ε * a := by
    have hWh := ChartPathCtx.hasDerivAt_Wh hctx hs
    rw [hWh.deriv]
    have hh'_eq : derivWithin y.h (Icc s₀ s₁) s = 2 * a * ys.b - y.cVelWithin ν s₀ s₁ s := by
      unfold ChartTraj.cVelWithin ChartTraj.cVelOn
      change derivWithin y.h (Icc s₀ s₁) s = 2 * a * ys.b - (2 * a * ys.b - derivWithin y.h (Icc s₀ s₁) s)
      ring
    rw [hh'_eq]
    have htri : |calWdot β * e + 2 * (2 * a * ys.b - y.cVelWithin ν s₀ s₁ s)| ≤
        4 * e + 4 * a * |ys.b| + 2 * |y.cVelWithin ν s₀ s₁ s| := by
      calc |calWdot β * e + 2 * (2 * a * ys.b - y.cVelWithin ν s₀ s₁ s)|
          ≤ |calWdot β * e| + |4 * a * ys.b - 2 * y.cVelWithin ν s₀ s₁ s| := by
            have : 2 * (2 * a * ys.b - y.cVelWithin ν s₀ s₁ s) = 4 * a * ys.b - 2 * y.cVelWithin ν s₀ s₁ s := by ring
            rw [this]; exact abs_add_le _ _
        _ ≤ calWdot β * e + (|4 * a * ys.b| + |2 * y.cVelWithin ν s₀ s₁ s|) := by
            rw [abs_of_nonneg (mul_nonneg hWdot0 he_nn)]
            gcongr; exact abs_sub _ _
        _ = calWdot β * e + (4 * a * |ys.b| + 2 * |y.cVelWithin ν s₀ s₁ s|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos ha0,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * e + 4 * a * |ys.b| + 2 * |y.cVelWithin ν s₀ s₁ s| := by nlinarith only [hWdot, he_nn]
    have hε₁_le : ε₁ ≤ ε / 10 := min_le_left _ _
    have hfin : 4 * e + 4 * a * |ys.b| + 2 * |y.cVelWithin ν s₀ s₁ s| ≤ ε * a := by
      nlinarith only [he_le, hb_le, hc_le, hε₁_le, ha5, hε]
    exact htri.trans hfin
  -- (g) `|deriv (fun t => (y.state t).B ρ) s / a - 2| ≤ ε`
  have hg_part : |deriv (fun t => (y.state t).B ρ) s / a - 2| ≤ ε := by
    have hBsub := ChartPathCtx.hasDerivAt_B_sub_calW hctx hρ hs
    have hW := ChartPathCtx.hasDerivAt_calW hctx hs
    have hBd : HasDerivAt (fun t => (y.state t).B ρ) (2 * a * ys.A + calWdot β * e) s := by
      have hsum := hBsub.add hW
      have hfun : ((fun t => (y.state t).B ρ - calW (y.β t)) + fun t => calW (y.β t)) =
          fun t => (y.state t).B ρ := by funext t; simp [Pi.add_apply]
      rw [hfun] at hsum
      exact hsum
    rw [hBd.deriv]
    have hA_eq : ys.A = 1 + 2 * ys.b := by unfold ChartState.A ChartState.b; ring
    have heq : (2 * a * ys.A + calWdot β * e) / a - 2 = 4 * ys.b + calWdot β * e / a := by
      rw [hA_eq]; field_simp [ha0.ne']; ring
    rw [heq]
    have htri : |4 * ys.b + calWdot β * e / a| ≤ 4 * |ys.b| + 4 * e / a := by
      calc |4 * ys.b + calWdot β * e / a|
          ≤ |4 * ys.b| + |calWdot β * e / a| := abs_add_le _ _
        _ = 4 * |ys.b| + calWdot β * e / a := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_nonneg (div_nonneg (mul_nonneg hWdot0 he_nn) ha0.le)]
        _ ≤ 4 * |ys.b| + 4 * e / a := by gcongr
    have hε₁_le : ε₁ ≤ ε / 10 := min_le_left _ _
    have he_div : 4 * e / a ≤ 4 * ε₁ := by
      have h1 : 4 * e / a ≤ 4 * e / 1 := div_le_div_of_nonneg_left (by linarith only [he_nn]) one_pos (by linarith only [ha5])
      linarith only [h1, he_le]
    linarith only [htri, hb_le, he_div, hε₁_le, hε]
  -- (h) `δ s ≤ ε`
  have hh_part : Nδ.eval a * β ^ (1 - pExp ρ) ≤ ε := by
    have h1 := he3 ν hν β hβe3'
    rwa [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
  -- (i) `|deriv δ s| ≤ Cconst * e * δ s`
  have hi_part : |deriv (fun t => Nδ.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ)) s| ≤
      Cconst * e * (Nδ.eval a * β ^ (1 - pExp ρ)) := by
    have hdβ : HasDerivAt y.β (e * β) s := ChartPathCtx.hasDerivAt_β hctx hs
    have hdA : HasDerivAt (refA ν) (deriv (refA ν) β) β := hsc.2.2.2.2.2.2.2.2.1
    have hdA_t : HasDerivAt (fun t => (y.state t).a ν) (deriv (refA ν) β * (e * β)) s :=
      hdA.comp s hdβ
    have hdN : HasDerivAt (fun t => Nδ.eval ((y.state t).a ν))
        (Nδ.derivEval a * (deriv (refA ν) β * (e * β))) s := by
      change HasDerivAt (Nδ.eval ∘ fun t => (y.state t).a ν) _ s
      exact (Nδ.hasDerivAt_eval a).comp s hdA_t
    have hdPow : HasDerivAt (fun t => y.β t ^ (1 - pExp ρ))
        ((1 - pExp ρ) * β ^ (1 - pExp ρ - 1) * (e * β)) s :=
      (hdβ.rpow_const (p := 1 - pExp ρ) (Or.inl hβpos.ne')).congr_deriv (by ring)
    have hdδ : HasDerivAt (fun t => Nδ.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ))
        (Nδ.derivEval a * (deriv (refA ν) β * (e * β)) * β ^ (1 - pExp ρ) +
          Nδ.eval a * ((1 - pExp ρ) * β ^ (1 - pExp ρ - 1) * (e * β))) s :=
      hdN.mul hdPow
    rw [hdδ.deriv]
    have hβpow : β ^ (1 - pExp ρ - 1) * β = β ^ (1 - pExp ρ) := by
      rw [Real.rpow_sub_one hβpos.ne']
      field_simp [hβpos.ne']
    have hfac : Nδ.derivEval a * (deriv (refA ν) β * (e * β)) * β ^ (1 - pExp ρ) +
        Nδ.eval a * ((1 - pExp ρ) * β ^ (1 - pExp ρ - 1) * (e * β)) =
        (Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β) + (1 - pExp ρ)) *
          e * (Nδ.eval a * β ^ (1 - pExp ρ)) := by
      have hNpos : 0 < Nδ.eval a := Nδ.eval_pos ha0.le
      have h1 : (1 - pExp ρ) * β ^ (1 - pExp ρ - 1) * (e * β) =
          (1 - pExp ρ) * e * β ^ (1 - pExp ρ) := by
        calc (1 - pExp ρ) * β ^ (1 - pExp ρ - 1) * (e * β)
            = (1 - pExp ρ) * e * (β ^ (1 - pExp ρ - 1) * β) := by ring
          _ = (1 - pExp ρ) * e * β ^ (1 - pExp ρ) := by rw [hβpow]
      rw [h1]
      field_simp [hNpos.ne']
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg he_nn,
      abs_of_pos (mul_pos (Nδ.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _))]
    have hlogd_nn : 0 ≤ Nδ.derivEval a / Nδ.eval a :=
      div_nonneg (Nδ.derivEval_nonneg ha0.le) (Nδ.eval_pos ha0.le).le
    have hlogd_le : Nδ.derivEval a / Nδ.eval a ≤ Nδ.deg := by
      have h1 := Nδ.derivEval_div_eval_le ha0
      have h2 : (Nδ.deg : ℝ) / a ≤ (Nδ.deg : ℝ) / 1 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) one_pos (by linarith)
      linarith
    have ha'_lo : 0 ≤ β * deriv (refA ν) β := by linarith [hsc.2.2.2.2.2.2.2.2.2.1]
    have ha'_hi : β * deriv (refA ν) β ≤ 21 / 10 := hsc.2.2.2.2.2.2.2.2.2.2.1
    have hcoeff : |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β) + (1 - pExp ρ)| ≤ Cconst := by
      have h1 : |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β)| ≤ (21 / 10) * Nδ.deg := by
        rw [abs_of_nonneg (mul_nonneg hlogd_nn ha'_lo)]
        nlinarith only [hlogd_nn, hlogd_le, ha'_lo, ha'_hi]
      have h2 : |1 - pExp ρ| ≤ pExp ρ := by
        rw [abs_of_neg (by linarith : 1 - pExp ρ < 0)]
        linarith
      calc |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β) + (1 - pExp ρ)|
          ≤ |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β)| + |1 - pExp ρ| := abs_add_le _ _
        _ ≤ (21 / 10) * Nδ.deg + pExp ρ := add_le_add h1 h2
        _ ≤ Cconst := le_max_right _ _
    have hprod_nn : 0 ≤ e * (Nδ.eval a * β ^ (1 - pExp ρ)) :=
      mul_nonneg he_nn (mul_nonneg (Nδ.eval_pos ha0.le).le (Real.rpow_pos_of_pos hβpos _).le)
    calc |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β) + (1 - pExp ρ)| *
          e * (Nδ.eval a * β ^ (1 - pExp ρ))
        = |Nδ.derivEval a / Nδ.eval a * (β * deriv (refA ν) β) + (1 - pExp ρ)| *
          (e * (Nδ.eval a * β ^ (1 - pExp ρ))) := by ring
      _ ≤ Cconst * (e * (Nδ.eval a * β ^ (1 - pExp ρ))) :=
          mul_le_mul_of_nonneg_right hcoeff hprod_nn
      _ = Cconst * e * (Nδ.eval a * β ^ (1 - pExp ρ)) := by ring
  -- (j) `|deriv bh s / bh s| ≤ N.eval a * e`
  have hj_part : |deriv (fun t => cutPoint Kh ((y.state t).P ν)) s / cutPoint Kh P| ≤ N.eval a * e := by
    have hdβ : HasDerivAt y.β (e * β) s := ChartPathCtx.hasDerivAt_β hctx hs
    have hdP : HasDerivAt (refP ν) (deriv (refP ν) β) β := hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdP_t : HasDerivAt (fun t => (y.state t).P ν) (deriv (refP ν) β * (e * β)) s :=
      hdP.comp s hdβ
    -- Derivative of `p ↦ 1 + (Kh * log p - innerC0) / p` at `P > 0`
    have hd_cut : HasDerivAt (fun p => cutPoint Kh p)
        ((Kh + innerC0 - Kh * Real.log P) / P ^ 2) P := by
      unfold cutPoint
      have hnum : HasDerivAt (fun p => Kh * Real.log p - innerC0) (Kh * P⁻¹) P :=
        ((Real.hasDerivAt_log hPpos.ne').const_mul Kh).sub_const innerC0
      have hdiv := hnum.div (hasDerivAt_id' P) hPpos.ne'
      refine (hdiv.const_add 1).congr_deriv ?_
      field_simp [hPpos.ne']
      ring
    have hdbh : HasDerivAt (fun t => cutPoint Kh ((y.state t).P ν))
        ((Kh + innerC0 - Kh * Real.log P) / P ^ 2 * (deriv (refP ν) β * (e * β))) s := by
      change HasDerivAt ((fun p => cutPoint Kh p) ∘ fun t => (y.state t).P ν) _ s
      exact hd_cut.comp s hdP_t
    rw [hdbh.deriv]
    -- Bound `(Kh * log P + |innerC0| + Kh) / P ≤ 1 / 20`
    have ha_eq : refA ν β = a := rfl
    have hlogP_le : Real.log P ≤ 3 * a := by
      have hP_hi : P ≤ 2 * β * a := hsc.2.2.2.2.1
      have h1 := Real.log_le_log hPpos hP_hi
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith only [])
      have hlogβ_a : Real.log β ≤ a := by rw [← ha_eq]; exact hsc.2.1
      linarith only [h1, h2, h3, hlogβ_a, ha5]
    have hQbh_le : (|innerC0| + Kh + 1 + 3 * Kh * a) / P ≤ 1 / 20 := by
      have h1 := hbh ν hν β hβbh'
      rw [ha_eq] at h1
      have h1' : (|innerC0| + Kh + 1 + 3 * Kh * a) / β ≤ 1 / 20 := by
        simpa [Qbh, PosPoly.eval_linear, Real.rpow_neg_one, div_eq_mul_inv] using h1
      have hnum_nn : 0 ≤ |innerC0| + Kh + 1 + 3 * Kh * a := by positivity
      exact (div_le_div_of_nonneg_left hnum_nn hβpos hsc.2.2.2.2.2.1).trans h1'
    have hbh_ge : 1 / 2 ≤ cutPoint Kh P := by
      unfold cutPoint
      have h1 : |Kh * Real.log P - innerC0| / P ≤ 1 / 20 := by
        have hnum : |Kh * Real.log P - innerC0| ≤ |innerC0| + Kh + 1 + 3 * Kh * a := by
          have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
          calc |Kh * Real.log P - innerC0|
              ≤ |Kh * Real.log P| + |innerC0| := abs_sub _ _
            _ = Kh * Real.log P + |innerC0| := by rw [abs_of_nonneg (mul_nonneg hKh.le hlogP0)]
            _ ≤ 3 * Kh * a + |innerC0| := by nlinarith only [hKh, hlogP_le]
            _ ≤ |innerC0| + Kh + 1 + 3 * Kh * a := by linarith only [hKh]
        exact (div_le_div_of_nonneg_right hnum hPpos.le).trans hQbh_le
      have h2 := (abs_le.mp (show |(Kh * Real.log P - innerC0) / P| ≤ 1 / 20 by
        rwa [abs_div, abs_of_pos hPpos])).1
      linarith
    have hbh_pos : 0 < cutPoint Kh P := by linarith
    have hP'_bd : |β * deriv (refP ν) β| ≤ (21 / 10) * P := hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnum_bd : |Kh + innerC0 - Kh * Real.log P| / P ≤ 1 / 20 := by
      have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
      have h1 : |Kh + innerC0 - Kh * Real.log P| ≤ |innerC0| + Kh + 1 + 3 * Kh * a := by
        calc |Kh + innerC0 - Kh * Real.log P|
            ≤ |Kh + innerC0| + |Kh * Real.log P| := abs_sub _ _
          _ ≤ (|Kh| + |innerC0|) + Kh * Real.log P := by
              rw [abs_of_nonneg (mul_nonneg hKh.le hlogP0)]; gcongr; exact abs_add_le _ _
          _ = Kh + |innerC0| + Kh * Real.log P := by rw [abs_of_pos hKh]
          _ ≤ |innerC0| + Kh + 1 + 3 * Kh * a := by nlinarith only [hKh, hlogP_le]
      exact (div_le_div_of_nonneg_right h1 hPpos.le).trans hQbh_le
    have hrewrite : (Kh + innerC0 - Kh * Real.log P) / P ^ 2 * (deriv (refP ν) β * (e * β)) =
        ((Kh + innerC0 - Kh * Real.log P) / P) * ((β * deriv (refP ν) β) / P) * e := by
      field_simp [hPpos.ne']
    rw [hrewrite, abs_div, abs_of_pos hbh_pos, abs_mul, abs_mul, abs_of_nonneg he_nn,
      abs_div, abs_of_pos hPpos, abs_div, abs_of_pos hPpos]
    have hP'_div : |β * deriv (refP ν) β| / P ≤ 21 / 10 := (div_le_iff₀ hPpos).mpr hP'_bd
    have hprod_le : (|Kh + innerC0 - Kh * Real.log P| / P) * (|β * deriv (refP ν) β| / P) ≤ 1 / 2 := by
      have h1 : 0 ≤ |Kh + innerC0 - Kh * Real.log P| / P := by positivity
      have h2 : 0 ≤ |β * deriv (refP ν) β| / P := by positivity
      nlinarith only [hnum_bd, hP'_div, h1, h2]
    have hNeval : N.eval a = 1 := by simp [N, PosPoly.eval_const]
    rw [hNeval, one_mul, div_le_iff₀ hbh_pos]
    nlinarith only [hprod_le, hbh_ge, he_nn]
  exact ⟨hprof_part, he_part, hf_part, hg_part, hh_part, hi_part, hj_part⟩

/-! ### 2. #2 `coldtrajv5:scalarcut` (`coldtrajv5_scalarcut_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional proof of #2 `coldtrajv5:scalarcut` (`DynStmtR2.coldtrajv5_scalarcut_statement'`).** -/
theorem coldtrajv5_scalarcut_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldtrajv5_scalarcut_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL hKm hKmp M₀ Nh Rphys Ccut hR hC
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1 : 1 ≤ ρ := by omega
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  let N0 : PosPoly := PosPoly.const 16 (by norm_num)
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βD, hβD, hD⟩ := refDepth_bounds
  -- `Nh(a) * M₀(a) * β^{1 - p} ≤ 1` so `|h| ≤ 1`
  obtain ⟨βh1, hβh1, hh1⟩ := posPoly_refA_mul_rpow_neg_le (Nh.mul M₀) hpm1 one_pos
  -- `B ≥ P + 36` AND `B ≥ calW β + 2 * |log Rphys| + 4` (so `Ξ = Rphys / lam ≥ 1`)
  obtain ⟨βB1, hβB1, hB1⟩ := chartB_large_bounds hρ hKm hKmp 1 (max 36 (2 * |Real.log Rphys| + 4))
  -- `2 log β ≥ 10 + 2 * log ((Ccut + 1) * Rphys)`
  set βlog : ℝ := Real.exp (5 + |Real.log ((Ccut + 1) * Rphys)| + 1) with hβlog_def
  set βstar : ℝ := max (max (max βS βD) (max βh1 βB1)) (max βlog (Real.exp 10)) with hβstar_def
  have hβstar_gt1 : 1 < βstar := by
    have : (1 : ℝ) < βS := by linarith
    exact lt_of_lt_of_le this (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  -- Helper proving Part 1 for any `y` with `βstar ≤ y.β`
  have hPart1 : ∀ (y : ChartState),
      βstar ≤ y.β → Kminus ≤ y.K → y.K ≤ Kplus →
      |y.h| ≤ Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β →
      (∀ x ∈ Icc 0 (Ccut * y.Xi ρ Rphys), -(y.B ρ) ≤ y.yh ν x) ∧
      (∀ x ≥ 0, 0 ≤ refDepth ν y.β x) ∧
      |sSup (profW ν y.β '' Ici 0) - y.Wh| ≤ N0.eval (y.a ν) := by
    intro y hβ hK1 hK2 hh
    have hβS' : βS ≤ y.β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
    have hβD' : βD ≤ y.β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
    have hβh1' : βh1 ≤ y.β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
    have hβB1' : βB1 ≤ y.β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
    have hβlog' : βlog ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hsc := hS ν hν y.β hβS'
    have hd := hD ν hν y.β hβD'
    have hKmem : y.K ∈ Icc (Kminus / 2) Kplus := ⟨by linarith, hK2⟩
    have hBbig := hB1 ν hν y.β hβB1' y.K hKmem
    have hh_le1 : |y.h| ≤ 1 := by
      have h1 : Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β =
          (Nh.mul M₀).eval (y.a ν) * y.β ^ (-(pExp ρ - 1)) := by
        unfold deltaScale
        rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        ring
      rw [h1] at hh
      exact hh.trans (hh1 ν hν y.β hβh1')
    have hA_bd : |sSup (profW ν y.β '' Ici 0) - y.Wh| ≤ N0.eval (y.a ν) := by
      have hNe : N0.eval (y.a ν) = 16 := by simp [N0, PosPoly.eval_const]
      rw [hNe]
      unfold ChartState.Wh
      calc |sSup (profW ν y.β '' Ici 0) - (calW y.β + 2 * y.h)|
          = |(sSup (profW ν y.β '' Ici 0) - calW y.β) - 2 * y.h| := by ring_nf
        _ ≤ |sSup (profW ν y.β '' Ici 0) - calW y.β| + |2 * y.h| := abs_sub _ _
        _ = |sSup (profW ν y.β '' Ici 0) - calW y.β| + 2 * |y.h| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 14 + 2 * 1 := by linarith [hd.2.2.2.1, hh_le1]
        _ = 16 := by norm_num
    refine ⟨fun x hx => ?_, hd.2.1, hA_bd⟩
    rcases le_total x 1 with hx1 | hx1
    · -- Cold/middle `[0, 1]`: `yh x = profW x - calW β - 2 h ≥ -P - 36 ≥ -B`
      have hd_le : refDepth ν y.β x ≤ y.P ν + 20 := hd.2.2.2.2.1 x ⟨hx.1, hx1⟩
      have hsup_lo : calW y.β - 14 ≤ sSup (profW ν y.β '' Ici 0) := by
        linarith [(abs_le.mp hd.2.2.2.1).1]
      have hPB : y.P ν + 36 ≤ y.B ρ := by
        have := hBbig.2.2.2
        have h36 : (36 : ℝ) ≤ max 36 (2 * |Real.log Rphys| + 4) := le_max_left _ _
        change 1 * y.P ν + max 36 (2 * |Real.log Rphys| + 4) ≤ y.B ρ at this
        linarith
      simp only [ChartState.yh, ChartState.Wh, refDepth] at hd_le ⊢
      linarith only [hd_le, hsup_lo, hPB, (abs_le.mp hh_le1).2]
    · -- Hot `[1, Ccut * Ξ]`: apply `ColdTraj.scalar_cut_chain`
      have hΞ_ge1 : 1 ≤ y.Xi ρ Rphys := by
        unfold ChartState.Xi
        rw [one_le_div (show 0 < y.lam ρ from Real.exp_pos _)]
        have hW_B : calW y.β + (2 * |Real.log Rphys| + 4) ≤ y.B ρ := by
          have := hBbig.2.2.1
          have hle : 2 * |Real.log Rphys| + 4 ≤ max 36 (2 * |Real.log Rphys| + 4) := le_max_right _ _
          change calW y.β + max 36 (2 * |Real.log Rphys| + 4) ≤ y.B ρ at this
          linarith only [this, hle]
        have harg : (calW y.β - y.B ρ) / 2 + y.h ≤ Real.log Rphys := by
          have := neg_abs_le (Real.log Rphys)
          linarith only [hW_B, this, (abs_le.mp hh_le1).2]
        calc y.lam ρ = Real.exp ((calW y.β - y.B ρ) / 2 + y.h) := rfl
          _ ≤ Real.exp (Real.log Rphys) := Real.exp_le_exp.mpr harg
          _ = Rphys := Real.exp_log hR
      have hw_lo : 2 * Real.log (y.P ν) + Real.log (Real.exp (-10)) - 2 * Real.log (1 + x) ≤
          profW ν y.β x := by
        rw [Real.log_exp]
        have h1 : |profW ν y.β x - (2 * Real.log (y.P ν) - 2 * Real.log (1 + x))| ≤ 10 :=
          hd.2.2.2.2.2 x hx1
        linarith only [(abs_le.mp h1).1]
      have hchain := scalar_cut_chain (w₀ := profW ν y.β x) (P := y.P ν) (c := Real.exp (-10))
        (x := x) (C := Ccut) (Ξ := y.Xi ρ Rphys) (R := Rphys) (lamb := y.lam ρ)
        (W := calW y.β) (B := y.B ρ) (h := y.h)
        (by linarith) (by linarith) hR (Real.exp_pos _) hw_lo
        (by linarith [hx.2]) rfl (log_lam_eq y ρ)
      rw [Real.log_exp] at hchain
      have hβpos : 0 < y.β := by linarith [hβS, hβS']
      have hlogP_ge : Real.log y.β ≤ Real.log (y.P ν) :=
        Real.log_le_log hβpos hsc.2.2.2.2.2.1
      have hlogβ_ge : 5 + |Real.log ((Ccut + 1) * Rphys)| + 1 ≤ Real.log y.β := by
        rw [← Real.log_exp (5 + |Real.log ((Ccut + 1) * Rphys)| + 1)]
        exact Real.log_le_log (Real.exp_pos _) hβlog'
      have hpos_term : 0 ≤ 2 * Real.log (y.P ν) + (-10) - 2 * Real.log ((Ccut + 1) * Rphys) := by
        linarith [le_abs_self (Real.log ((Ccut + 1) * Rphys))]
      unfold ChartState.yh ChartState.Wh
      linarith
  refine ⟨N0, βstar, hβstar_gt1, hPart1, fun j c₀ H' hc₀ hH' => ?_⟩
  -- Part 2: Pointwise observation upgrade directly via `depthobs_scalar'`
  have hκ : kappaRho' ρ < 1 / 2 := kappaRho'_lt_half hρ1
  set ε : ℝ := (1 / 2 - kappaRho' ρ) / 4 with hε_def
  have hε0 : 0 < ε := by rw [hε_def]; linarith only [hκ]
  obtain ⟨C₁, θ, hθ, hscalar⟩ := depthobs_scalar' hρ hε0
  set M : ℝ := 1 + (j : ℝ) / ε with hM_def
  set AH : ℝ := (H' + 2) / ε with hAH_def
  have hAH0 : 0 < AH := by positivity
  set CL : ℝ := 3 with hCL_def
  let NH : PosPoly := PosPoly.oneAddPow (Real.exp 2 * (1 + AH * CL) ^ j) (by positivity) j
  -- Thresholds for `βH`
  -- 1. `c₀ * M₀(a) * β^{1 - p} ≤ ε`
  obtain ⟨β1, hβ1, h1⟩ := posPoly_refA_mul_rpow_neg_le
    (M₀.smulPos (c₀ + 1) (by linarith only [hc₀])) hpm1 hε0
  -- 2. `c₀ * AH * 3 * (1 + a) * M₀(a) * β^{1 - p} ≤ 1`
  obtain ⟨β2, hβ2, h2⟩ := posPoly_refA_mul_rpow_neg_le
    ((PosPoly.linear 1 1 one_pos zero_le_one).mul M₀ |>.smulPos ((c₀ + 1) * AH * 3) (by positivity))
    hpm1 one_pos
  -- 3. `B ≥ max (16 / θ) (max C₁ 0 * 16^2)` and `B ≥ max (2^ρ * (16 + 3 * AH)^2 * (1 + a)^2) ((16 + 3 * AH) * (1 + a) / ρ)`
  -- Since `(1 + a)^2 ≤ 10 * β` eventually (by `posPoly_refA_mul_rpow_neg_le` with `r = 1`),
  -- we just bound `((1 + a)^2) / β ≤ 1` and use `chartB_large_bounds`!
  obtain ⟨β3, hβ3, h3⟩ := posPoly_refA_mul_rpow_neg_le
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2) one_pos one_pos
  set CB : ℝ := max (2 ^ ρ * (16 + 3 * AH) ^ 2) ((16 + 3 * AH) / (ρ : ℝ)) + 1 with hCB_def
  set MB : ℝ := max (16 / θ) (max C₁ 0 * 16 ^ 2) + 1 with hMB_def
  obtain ⟨β4, hβ4, h4⟩ := chartB_large_bounds hρ hKm hKmp CB MB
  -- 4. `exp 1 * M^j * exp 5 ≤ β ≤ P`
  set β5 : ℝ := Real.exp 1 * M ^ j * Real.exp 5 + 1 with hβ5_def
  set βH : ℝ := max (max βstar (max β1 β2)) (max (max β3 β4) β5) with hβH_def
  refine ⟨NH, βH, le_trans (le_max_left _ _) (le_max_left _ _), fun y hβ hK1 hK2 hh x hx => ?_⟩
  have hβstar_le : βstar ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ1' : β1 ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ2' : β2 ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ3' : β3 ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ)
  have hβ4' : β4 ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ)
  have hβ5' : β5 ≤ y.β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  have hβS' : βS ≤ y.β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβstar_le
  have hβD' : βD ≤ y.β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβstar_le
  have hp1_res := hPart1 y hβstar_le hK1 hK2 hh
  have hsc := hS ν hν y.β hβS'
  have hd_bd := hD ν hν y.β hβD'
  have hKmem : y.K ∈ Icc (Kminus / 2) Kplus := ⟨by linarith, hK2⟩
  have hBbig := h4 ν hν y.β hβ4' y.K hKmem
  set a := y.a ν
  set P := y.P ν
  set B := y.B ρ
  set Δ := deltaScale M₀ ρ a y.β
  set wf := sSup (profW ν y.β '' Ici 0)
  set A := wf - y.Wh
  set d := refDepth ν y.β x
  have hβpos : 0 < y.β := by linarith only [hβS, hβS']
  have ha5 : (50000 : ℝ) ≤ a := hsc.1
  have ha0 : 0 < a := by linarith only [ha5]
  have hβP : y.β ≤ P := hsc.2.2.2.2.2.1
  have hPpos : 0 < P := by linarith only [hβpos, hβP]
  have hP1 : 1 ≤ P := by linarith only [hβP, hβS, hβS']
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hBbig.2.1
  have hd0 : 0 ≤ d := hp1_res.2.1 x hx.1
  have hyh_eq : y.yh ν x = A - d := by simp only [ChartState.yh, A, d, refDepth]; ring
  have hz : -B ≤ A - d := by rw [← hyh_eq]; exact hp1_res.1 x hx
  have hA16 : |A| ≤ 16 := by
    have := hp1_res.2.2
    simpa [N0, PosPoly.eval_const] using this
  have hE_eq : profEvalE ν y.β x = Real.exp (wf - d) := by
    simp only [profEvalE, d, refDepth]; congr 1; ring
  have hS_eq : √(profEvalE ν y.β x) = Real.exp (wf / 2) * Real.exp (-d / 2) := by
    rw [hE_eq, ← Real.exp_add]
    have hsq : Real.exp (wf - d) = Real.exp ((wf - d) / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    congr 1; ring
  have hwf_le : Real.exp (wf / 2) ≤ Real.exp 5 * P := by
    have hwf_abs : |wf - 2 * Real.log P| ≤ 10 := hd_bd.2.2.1
    have hwf1 : wf ≤ 2 * Real.log P + 10 := by linarith only [(abs_le.mp hwf_abs).2]
    calc Real.exp (wf / 2) ≤ Real.exp (Real.log P + 5) := Real.exp_le_exp.mpr (by linarith only [hwf1])
      _ = Real.exp 5 * P := by rw [Real.exp_add, Real.exp_log hPpos]; ring
  have hlogP_le : Real.log P ≤ CL * (1 + a) := by
    have hP_hi : P ≤ 2 * y.β * a := hsc.2.2.2.2.1
    have ha_lo : Real.log y.β ≤ a := hsc.2.1
    have hl := Real.log_le_log hPpos hP_hi
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at hl
    have h2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h3' : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith only [ha0])
    rw [hCL_def]
    linarith only [hl, h2', h3', ha_lo, ha0]
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβpos.le _)
  have hNH_eval : NH.eval a = Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ j := by
    simp [NH, PosPoly.eval_oneAddPow]
  have hNH_nn : 0 ≤ NH.eval a := NH.eval_nonneg ha0.le
  have hS_nn : 0 ≤ √(profEvalE ν y.β x) := Real.sqrt_nonneg _
  have hPH_pos : 0 < P ^ (-H') := Real.rpow_pos_of_pos hPpos _
  rw [hyh_eq]
  by_cases hdeep : AH * Real.log P < d
  · -- Deep set
    have hAθ : |A| ≤ θ * B := by
      have h16θ : 16 / θ ≤ B := by
        have h1 := hBbig.1
        have hCB0 : 0 ≤ CB * y.β := by positivity
        have hM1 : 16 / θ ≤ MB := by
          rw [hMB_def]; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
        change CB * y.β + MB ≤ B at h1
        exact hM1.trans (by linarith only [h1, hCB0])
      have h16le : 16 ≤ B * θ := (div_le_iff₀ hθ).mp h16θ
      linarith only [hA16, h16le]
    have hQ := hscalar B A d hB0 hd0 hz hAθ
    have hCA : C₁ * A ^ 2 / B ≤ 1 := by
      rw [div_le_one hB0]
      have hA2 : A ^ 2 ≤ 16 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA16 2
      have hMB2 : max C₁ 0 * 16 ^ 2 ≤ B := by
        have h1 := hBbig.1
        have hCB0 : 0 ≤ CB * y.β := by positivity
        have hM2 : max C₁ 0 * 16 ^ 2 ≤ MB := by
          rw [hMB_def]; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
        change CB * y.β + MB ≤ B at h1
        exact hM2.trans (by linarith only [h1, hCB0])
      calc C₁ * A ^ 2 ≤ max C₁ 0 * A ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max C₁ 0 * 16 ^ 2 := mul_le_mul_of_nonneg_left hA2 (le_max_right _ _)
        _ ≤ B := hMB2
    have hQ' : lawQB ρ B (A - d) ≤ (kappaRho' ρ + ε) * d + 1 := by linarith only [hQ, hCA]
    have hpow : (1 + d) ^ j ≤ M ^ j * Real.exp (ε * d) := one_add_pow_le_exp' hε0 hd0 j
    have hcΔ : c₀ * Δ ≤ ε := by
      have h1' := h1 ν hν y.β hβ1'
      rw [PosPoly.eval_smulPos, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1'
      have hM0_nn : 0 ≤ M₀.eval a := M₀.eval_nonneg ha0.le
      have hbp_nn : 0 ≤ y.β ^ (1 - pExp ρ) := Real.rpow_nonneg hβpos.le (1 - pExp ρ)
      have h1'' : (c₀ + 1) * M₀.eval a * y.β ^ (1 - pExp ρ) ≤ ε := h1'
      have hle : c₀ * Δ ≤ (c₀ + 1) * M₀.eval a * y.β ^ (1 - pExp ρ) := by
        unfold Δ deltaScale; nlinarith only [hM0_nn, hbp_nn]
      linarith only [hle, h1'']
    have hΔd : c₀ * Δ * d ≤ ε * d := mul_le_mul_of_nonneg_right hcΔ hd0
    have hdecay : Real.exp (-(ε * d)) ≤ P ^ (-(H' + 2)) := by
      rw [Real.rpow_def_of_pos hPpos]
      apply Real.exp_le_exp.mpr
      have h1 : ε * (AH * Real.log P) = (H' + 2) * Real.log P := by rw [hAH_def]; field_simp
      have hlt : ε * (AH * Real.log P) ≤ ε * d := mul_le_mul_of_nonneg_left hdeep.le hε0.le
      linarith only [h1, hlt]
    have hkey : √(profEvalE ν y.β x) * Real.exp (lawQB ρ B (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ * d) ≤
        Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := by
      have F1 : Real.exp (lawQB ρ B (A - d)) ≤ Real.exp ((kappaRho' ρ + ε) * d + 1) := Real.exp_le_exp.mpr hQ'
      have F3 : Real.exp (c₀ * Δ * d) ≤ Real.exp (ε * d) := Real.exp_le_exp.mpr hΔd
      have hM_nn : 0 ≤ M := by rw [hM_def]; positivity
      have step : √(profEvalE ν y.β x) * Real.exp (lawQB ρ B (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ * d) ≤
          √(profEvalE ν y.β x) * Real.exp ((kappaRho' ρ + ε) * d + 1) * (M ^ j * Real.exp (ε * d)) * Real.exp (ε * d) := by
        apply mul_le_mul _ F3 (Real.exp_pos _).le (by positivity)
        apply mul_le_mul _ hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left F1 hS_nn
      refine step.trans (le_of_eq ?_)
      rw [hS_eq]
      have e1 : Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho' ρ + ε) * d + 1) * Real.exp (ε * d) *
          Real.exp (ε * d) = Real.exp (wf / 2 + -d / 2 + ((kappaRho' ρ + ε) * d + 1) + ε * d + ε * d) := by
        simp only [Real.exp_add]
      have e2 : wf / 2 + -d / 2 + ((kappaRho' ρ + ε) * d + 1) + ε * d + ε * d =
          1 + wf / 2 + -(ε * d) := by rw [hε_def]; ring
      calc Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho' ρ + ε) * d + 1) *
            (M ^ j * Real.exp (ε * d)) * Real.exp (ε * d)
          = M ^ j * (Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho' ρ + ε) * d + 1) *
              Real.exp (ε * d) * Real.exp (ε * d)) := by ring
        _ = M ^ j * Real.exp (1 + wf / 2 + -(ε * d)) := by rw [e1, e2]
        _ = Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    have hM_nn : 0 ≤ M := by rw [hM_def]; positivity
    have hcoeffP : Real.exp 1 * M ^ j * Real.exp 5 ≤ P := by
      have h1 : β5 ≤ P := hβ5'.trans hsc.2.2.2.2.2.1
      rw [hβ5_def] at h1
      linarith only [h1]
    calc √(profEvalE ν y.β x) * Real.exp (lawQB ρ B (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ * d)
        ≤ Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := hkey
      _ ≤ Real.exp 1 * M ^ j * (Real.exp 5 * P) * P ^ (-(H' + 2)) := by
          apply mul_le_mul _ hdecay (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hwf_le (by positivity)
      _ = Real.exp 1 * M ^ j * Real.exp 5 * (P * P ^ (-(H' + 2))) := by ring
      _ = Real.exp 1 * M ^ j * Real.exp 5 * P ^ (-(H' + 1)) := by
          rw [show -(H' + 1) = 1 + -(H' + 2) by ring, Real.rpow_add hPpos, Real.rpow_one]
      _ ≤ P * P ^ (-(H' + 1)) := mul_le_mul_of_nonneg_right hcoeffP (Real.rpow_pos_of_pos hPpos _).le
      _ = P ^ (-H') := by rw [show -H' = 1 + -(H' + 1) by ring, Real.rpow_add hPpos, Real.rpow_one]
      _ ≤ NH.eval a * √(profEvalE ν y.β x) + P ^ (-H') := by
          have h1 := mul_nonneg hNH_nn hS_nn; linarith only [h1]
  · -- Shallow set
    rw [not_lt] at hdeep
    have hd_le : d ≤ AH * CL * (1 + a) := by
      calc d ≤ AH * Real.log P := hdeep
        _ ≤ AH * (CL * (1 + a)) := mul_le_mul_of_nonneg_left hlogP_le hAH0.le
        _ = AH * CL * (1 + a) := by ring
    have hZ : |A - d| ≤ (16 + 3 * AH) * (1 + a) := by
      have t1 : |A - d| ≤ |A| + d := by
        calc |A - d| ≤ |A| + |d| := abs_sub _ _
          _ = |A| + d := by rw [abs_of_nonneg hd0]
      rw [hCL_def] at hd_le
      nlinarith only [t1, hA16, hd_le, ha0]
    have ha_sq_le_β : (1 + a) ^ 2 ≤ y.β := by
      have h3' := h3 ν hν y.β hβ3'
      rw [PosPoly.eval_pow, PosPoly.eval_linear, one_mul, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_le_one hβpos] at h3'
      exact h3'
    have ha_le_β : 1 + a ≤ y.β := by
      have h1 : (1 + a) ≤ (1 + a) ^ 2 := by nlinarith only [ha0]
      linarith only [h1, ha_sq_le_β]
    have hZρ : |A - d| ≤ (ρ : ℝ) * B := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have hCB_ge : (16 + 3 * AH) / (ρ : ℝ) ≤ CB := by
        rw [hCB_def]
        exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      have hB_ge : CB * y.β ≤ B := by
        have h1 := hBbig.1
        have hMB0 : 0 ≤ MB := by positivity
        change CB * y.β + MB ≤ B at h1
        linarith only [h1, hMB0]
      have h1 : (16 + 3 * AH) / (ρ : ℝ) * (1 + a) ≤ B := by
        calc (16 + 3 * AH) / (ρ : ℝ) * (1 + a)
            ≤ CB * (1 + a) := mul_le_mul_of_nonneg_right hCB_ge (by linarith only [ha0])
          _ ≤ CB * y.β := mul_le_mul_of_nonneg_left ha_le_β (by positivity)
          _ ≤ B := hB_ge
      have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
      have h3'' : (ρ : ℝ) * ((16 + 3 * AH) / (ρ : ℝ) * (1 + a)) = (16 + 3 * AH) * (1 + a) := by
        field_simp [hρ0.ne']
      rw [h3''] at h2
      exact hZ.trans h2
    have hQ1 : lawQB ρ B (A - d) ≤ 1 := by
      refine (lawQB_le_sq hρ1 hB0 hZρ).trans ?_
      rw [div_le_one hB0]
      have hsq : (A - d) ^ 2 ≤ (16 + 3 * AH) ^ 2 * (1 + a) ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
      have hCB_ge : 2 ^ ρ * (16 + 3 * AH) ^ 2 ≤ CB := by
        rw [hCB_def]
        exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      have hB_ge : CB * y.β ≤ B := by
        have h1 := hBbig.1
        have hMB0 : 0 ≤ MB := by positivity
        change CB * y.β + MB ≤ B at h1
        linarith only [h1, hMB0]
      calc 2 ^ ρ * (A - d) ^ 2
          ≤ 2 ^ ρ * ((16 + 3 * AH) ^ 2 * (1 + a) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 ^ ρ * (16 + 3 * AH) ^ 2) * (1 + a) ^ 2 := by ring
        _ ≤ CB * y.β := mul_le_mul hCB_ge ha_sq_le_β (sq_nonneg _) (by positivity)
        _ ≤ B := hB_ge
    have hpowd : (1 + d) ^ j ≤ (1 + AH * CL) ^ j * (1 + a) ^ j := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by linarith only [hd0])
      have h1 : 1 + AH * CL * (1 + a) ≤ (1 + AH * CL) * (1 + a) := by
        have hnn : 0 ≤ AH * CL := by positivity
        nlinarith only [ha0, hnn]
      linarith only [hd_le, h1]
    have hΔd : c₀ * Δ * d ≤ 1 := by
      have h2' := h2 ν hν y.β hβ2'
      rw [PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, one_mul,
        show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2'
      have h2'' : c₀ * AH * CL * (1 + a) * Δ ≤ 1 := by
        unfold Δ deltaScale
        rw [hCL_def]
        have hnonneg : 0 ≤ AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) := by
          have := M₀.eval_nonneg ha0.le
          have := Real.rpow_nonneg hβpos.le (1 - pExp ρ)
          positivity
        have h2''' : (c₀ + 1) * AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) ≤ 1 := by
          have ha_eq : refA ν y.β = a := rfl
          rw [ha_eq] at h2'
          have heq : (c₀ + 1) * AH * 3 * ((1 + a) * M₀.eval a) * y.β ^ (1 - pExp ρ) =
              (c₀ + 1) * AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) := by ring
          linarith only [h2', heq]
        have hle : c₀ * AH * 3 * (1 + a) * (M₀.eval a * y.β ^ (1 - pExp ρ)) ≤
            (c₀ + 1) * AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) := by
          have heq : (c₀ + 1) * AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) -
              c₀ * AH * 3 * (1 + a) * (M₀.eval a * y.β ^ (1 - pExp ρ)) =
              AH * 3 * (1 + a) * M₀.eval a * y.β ^ (1 - pExp ρ) := by ring
          linarith only [hnonneg, heq]
        linarith only [hle, h2''']
      calc c₀ * Δ * d ≤ c₀ * Δ * (AH * CL * (1 + a)) :=
            mul_le_mul_of_nonneg_left hd_le (mul_nonneg hc₀ hΔ_nn)
        _ = c₀ * AH * CL * (1 + a) * Δ := by ring
        _ ≤ 1 := h2''
    calc √(profEvalE ν y.β x) * Real.exp (lawQB ρ B (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ * d)
        ≤ √(profEvalE ν y.β x) * Real.exp 1 * ((1 + AH * CL) ^ j * (1 + a) ^ j) * Real.exp 1 := by
          apply mul_le_mul _ (Real.exp_le_exp.mpr hΔd) (Real.exp_pos _).le (by positivity)
          apply mul_le_mul _ hpowd (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hQ1) hS_nn
      _ = Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ j * √(profEvalE ν y.β x) := by
          have : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
          calc √(profEvalE ν y.β x) * Real.exp 1 * ((1 + AH * CL) ^ j * (1 + a) ^ j) * Real.exp 1
              = (Real.exp 1 * Real.exp 1) * (1 + AH * CL) ^ j * (1 + a) ^ j * √(profEvalE ν y.β x) := by ring
            _ = _ := by rw [this]
      _ = NH.eval a * √(profEvalE ν y.β x) := by rw [hNH_eval]
      _ ≤ NH.eval a * √(profEvalE ν y.β x) + P ^ (-H') := by linarith only [hPH_pos]

/-! ### 3. #10 `hottempv5:initialdata` (`hottempv5_initialdata_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional proof of #10 `hottempv5:initialdata` (`DynStmtR2.hottempv5_initialdata_statement'`).** -/
theorem hottempv5_initialdata_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) :
    hottempv5_initialdata_statement' ν ρ Kminus Kplus R χ := by
  intro hν1 hν2 hρ hpL hKm hKmp hR hχ M₀ Nh Nδ Kh Cminus hKh hCm
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hνpos : 0 < ν := by linarith only [hν1]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  have hgap : 0 < ν⁻¹ - pExp ρ := sub_pos.mpr hpL
  -- Obtain scalar cut for `Ccut = 6` (covers `[0, 6 Ξ]`, including `ell([4R, ∞)) / λ ⊆ [4Ξ, 6Ξ]`)
  obtain ⟨_, βsc, hβsc, hsc_main, _⟩ :=
    coldtrajv5_scalarcut_of ν ρ Kminus Kplus hν1 hν2 hρ hpL hKm hKmp M₀ Nh R 6 hR (by norm_num)
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βD, hβD, hD⟩ := refDepth_bounds
  obtain ⟨βF, hβF, hF⟩ := profF_global_upper
  obtain ⟨βM, hβM, hM⟩ := refMu_div_refA_le
  -- `Nh(a) * M₀(a) * β^{1 - p} ≤ 1` so `|h₀| ≤ 1`
  obtain ⟨βh1, hβh1, hh1⟩ := posPoly_refA_mul_rpow_neg_le (Nh.mul M₀) hpm1 one_pos
  -- Bound `(Kh * log P - innerC0) / P ≤ 1` so `bh₀ ∈ [1/2, 2]`
  let Qbh : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * Kh) (by positivity) (by positivity)
  obtain ⟨βbh, hβbh, hbh⟩ := posPoly_refA_mul_rpow_neg_le Qbh one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  -- Ensure `(μ₀ / a₀) * (B₀ + |log (2 R)| + 2) ≤ 1` using `pExp ρ < ν⁻¹`
  set cBK : ℝ := ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) with hcBK_def
  have hcBK_pos : 0 < cBK := Real.rpow_pos_of_pos (by positivity) _
  let Qμ : PosPoly := ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2).smulPos
    (10000 * (cBK + |Real.log (2 * R)| + 4)) (by positivity)
  obtain ⟨βμ, hβμ, hμ_small⟩ := posPoly_refA_mul_rpow_neg_le Qμ hgap one_pos
  -- Ensure `B` is large enough for:
  --  (1) `B ≥ 16`, `B ≥ calW β + 2 * |log (R / 2)| + 4` (so `lam * 2 ≤ R`, hence `bh₀ ≤ Ξ₀`)
  --  (2) `calW β / 4 + 1 / 2 + (pExp ρ - 1) * log β ≤ B / 8`
  --  (3) `B / 2 ≥ 32 * (2 * (ρ + 1) / (Nδ.coeff 0 * √(R / 2)))`
  set Cexp : ℝ := 2 * ((ρ : ℝ) + 1) / (Nδ.coeff 0 * M₀.coeff 0 * √(R / 2)) with hCexp_def
  have hCexp_pos : 0 < Cexp :=
    div_pos (by positivity) (mul_pos (mul_pos Nδ.pos_zero M₀.pos_zero) (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨βB, hβB, hB⟩ := chartB_large_bounds hρ hKm hKmp (32 * pExp ρ + 32)
    (max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8))
  -- Constant `Cbd`
  set Cbd : ℝ := max 2 (6 * Kplus) with hCbd_def
  have hCbd_pos : 0 < Cbd := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  set βstar : ℝ := max (max (max (max βsc βsm) (max βS βD)) (max (max βF βM) (max βh1 βbh)))
    (max (max βμ βB) (Real.exp 10)) with hβstar_def
  have hβstar_gt1 : 1 < βstar := by
    have : (1 : ℝ) < βS := by linarith only [hβS]
    exact lt_of_lt_of_le this
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨Cbd, βstar, hCbd_pos, hβstar_gt1, fun ell hell β₀ K₀ h₀ hβ hK1 hK2 hh => ?_⟩
  -- Unpack thresholds
  have hβ_L : max (max (max βsc βsm) (max βS βD)) (max (max βF βM) (max βh1 βbh)) ≤ β₀ :=
    le_trans (le_max_left _ _) hβ
  have hβ_LL : max (max βsc βsm) (max βS βD) ≤ β₀ := le_trans (le_max_left _ _) hβ_L
  have hβ_LR : max (max βF βM) (max βh1 βbh) ≤ β₀ := le_trans (le_max_right _ _) hβ_L
  have hβ_R : max (max βμ βB) (Real.exp 10) ≤ β₀ := le_trans (le_max_right _ _) hβ
  have hβsc' : βsc ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_LL
  have hβsm' : βsm ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_LL
  have hβS' : βS ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_LL
  have hβD' : βD ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_LL
  have hβF' : βF ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_LR
  have hβM' : βM ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_LR
  have hβh1' : βh1 ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_LR
  have hβbh' : βbh ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_LR
  have hβμ' : βμ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_R
  have hβB' : βB ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_R
  have hβe10 : Real.exp 10 ≤ β₀ := le_trans (le_max_right _ _) hβ_R
  -- Setup chart state `y₀` and scales
  set y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩ with hy₀_def
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set B₀ := y₀.B ρ
  set q₀ := y₀.q
  set Θ₀ := y₀.Theta ρ
  set lam₀ := y₀.lam ρ
  set Ξ₀ := y₀.Xi ρ R
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set δ₀ := Nδ.eval a₀ * Δ₀
  set bh₀ := cutPoint Kh P₀
  set F₀ := baseF0 ν ρ χ β₀ K₀ h₀
  set T₀ := baseT0Fn ν ρ χ β₀ K₀ h₀
  set Fconst : ℝ → ℝ → ℝ := fun _ X => F₀ X
  set Tconst : ℝ → ℝ → ℝ := fun _ X => T₀ X
  have hβpos : 0 < β₀ := lt_of_lt_of_le (Real.exp_pos _) hβe10
  have hKpos : 0 < K₀ := lt_of_lt_of_le hKm hK1
  have hKmem : K₀ ∈ Icc (Kminus / 2) Kplus := ⟨by linarith only [hKm, hK1], hK2⟩
  have hsc := hS ν hν β₀ hβS'
  have hd := hD ν hν β₀ hβD'
  have hFu := hF ν hν β₀ hβF'
  have hMu := hM ν hν β₀ hβM'
  have hBbig := hB ν hν β₀ hβB' K₀ hKmem
  have hscal := hsc_main y₀ hβsc' hK1 hK2 hh
  have hprof_sm := (hsm ν hν β₀ hβsm').2
  have ha0 : 0 < a₀ := by linarith only [hsc.1]
  have hPpos : 0 < P₀ := by linarith only [hβpos, hsc.2.2.2.2.2.1]
  have hP1 : 1 ≤ P₀ := by linarith only [hsc.2.2.2.2.2.1, hβS, hβS']
  have hqpos : 0 < q₀ := div_pos hβpos hKpos
  have hΘpos : 0 < Θ₀ := Theta_pos_of_pos hρ hβpos hKpos
  have hBpos : 0 < B₀ := B_pos_of_pos hρ hβpos hKpos
  have hlam_pos : 0 < lam₀ := Real.exp_pos _
  have hqΘ : q₀ * Θ₀ = (ρ : ℝ) * B₀ := q_mul_Theta_eq hρ hβpos hKpos
  have hh_le1 : |h₀| ≤ 1 := by
    have h1 : Nh.eval a₀ * deltaScale M₀ ρ a₀ β₀ = (Nh.mul M₀).eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
      unfold deltaScale
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]
      ring
    rw [h1] at hh
    exact hh.trans (hh1 ν hν β₀ hβh1')
  have hyh_hi : ∀ x ≥ 0, y₀.yh ν x ≤ 16 := fun x hx => by
    have hsup := le_csSup hd.1 ⟨x, hx, rfl⟩
    have hW := (abs_le.mp hd.2.2.2.1).2
    have hh_lo := (abs_le.mp hh_le1).1
    change profW ν β₀ x - (calW β₀ + 2 * h₀) ≤ 16
    linarith only [hsup, hW, hh_lo]
  -- `bh₀ ∈ [1/2, 2]` and `lam₀ * 2 ≤ R` (so `bh₀ ≤ Ξ₀`)
  have hbh_bounds : 1 / 2 ≤ bh₀ ∧ bh₀ ≤ 2 := by
    have hlogP_le : Real.log P₀ ≤ 3 * a₀ := by
      have h1 := Real.log_le_log hPpos hsc.2.2.2.2.1
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log a₀ ≤ a₀ := (Real.log_le_sub_one_of_pos ha0).trans (by linarith only [])
      linarith only [h1, h2, h3, hsc.1, hsc.2.1]
    have hq_le : |Kh * Real.log P₀ - innerC0| / P₀ ≤ 1 / 2 := by
      have h1 := hbh ν hν β₀ hβbh'
      have h1' : (|innerC0| + 1 + 3 * Kh * a₀) / β₀ ≤ 1 / 2 := by
        simpa [Qbh, PosPoly.eval_linear, Real.rpow_neg_one, div_eq_mul_inv] using h1
      have hnum : |Kh * Real.log P₀ - innerC0| ≤ |innerC0| + 1 + 3 * Kh * a₀ := by
        have hlogP0 : 0 ≤ Real.log P₀ := Real.log_nonneg hP1
        calc |Kh * Real.log P₀ - innerC0|
            ≤ |Kh * Real.log P₀| + |innerC0| := abs_sub _ _
          _ = Kh * Real.log P₀ + |innerC0| := by rw [abs_of_nonneg (mul_nonneg hKh.le hlogP0)]
          _ ≤ 3 * Kh * a₀ + |innerC0| := by nlinarith only [hKh, hlogP_le]
          _ ≤ |innerC0| + 1 + 3 * Kh * a₀ := by linarith only []
      calc |Kh * Real.log P₀ - innerC0| / P₀
          ≤ (|innerC0| + 1 + 3 * Kh * a₀) / P₀ := div_le_div_of_nonneg_right hnum hPpos.le
        _ ≤ (|innerC0| + 1 + 3 * Kh * a₀) / β₀ :=
            div_le_div_of_nonneg_left (by positivity) hβpos hsc.2.2.2.2.2.1
        _ ≤ 1 / 2 := h1'
    have habs : |(Kh * Real.log P₀ - innerC0) / P₀| ≤ 1 / 2 := by
      rwa [abs_div, abs_of_pos hPpos]
    unfold bh₀ cutPoint
    have hlo := (abs_le.mp habs).1
    have hhi := (abs_le.mp habs).2
    constructor <;> linarith only [hlo, hhi]
  have hbh_pos : 0 < bh₀ := by linarith only [hbh_bounds.1]
  have hlam2_le_R : 2 * lam₀ ≤ R := by
    have hW_B : calW β₀ + (2 * |Real.log (R / 2)| + 8) ≤ B₀ := by
      have h1 := hBbig.2.2.1
      have hle : 2 * |Real.log (R / 2)| + 8 ≤ max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) :=
        le_max_right _ _
      change calW β₀ + max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) ≤ B₀ at h1
      linarith only [h1, hle]
    have harg : (calW β₀ - B₀) / 2 + h₀ ≤ Real.log (R / 2) := by
      have h1 := neg_abs_le (Real.log (R / 2))
      have hh_hi := (abs_le.mp hh_le1).2
      linarith only [hW_B, h1, hh_hi]
    have hlam_le : lam₀ ≤ R / 2 := by
      calc lam₀ = Real.exp ((calW β₀ - B₀) / 2 + h₀) := rfl
        _ ≤ Real.exp (Real.log (R / 2)) := Real.exp_le_exp.mpr harg
        _ = R / 2 := Real.exp_log (by positivity)
    linarith only [hlam_le]
  have hbh_le_Xi : bh₀ ≤ Ξ₀ := by
    unfold Ξ₀ ChartState.Xi
    rw [le_div_iff₀ hlam_pos]
    nlinarith only [hbh_bounds.2, hlam2_le_R, hlam_pos]
  -- (1) `IsAdmissibleDatum F₀`
  have hAdmF : IsAdmissibleDatum F₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `smooth`: rewrite `|X| / lam₀` to `X / lam₀` via evenness of `profF`
      have hfun : F₀ = fun X => (ν⁻¹ / q₀) * χ X * profF ν β₀ (X / lam₀) := by
        funext X
        unfold F₀ baseF0
        change (ν⁻¹ / q₀) * χ X * profF ν β₀ (|X| / lam₀) = _
        rcases le_total 0 X with hX | hX
        · rw [abs_of_nonneg hX]
        · rw [abs_of_nonpos hX, neg_div, profF_even]
      rw [hfun]
      exact (contDiff_const.mul hχ.1).mul (hprof_sm.1.comp (contDiff_id.div_const lam₀))
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) ?_
      intro X hX
      rw [Function.mem_support] at hX
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have h2R : 2 * R ≤ |X| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith only [h1, hR])]; linarith only [h1]
        · rw [abs_of_pos (by linarith only [h2, hR])]; linarith only [h2]
      exact hX (by unfold F₀ baseF0; rw [hχ.2.2.2.2 X h2R]; ring)
    · intro X
      unfold F₀ baseF0
      rw [hχ.2.1 X, abs_neg]
    · intro X
      unfold F₀ baseF0
      have hfpos := (hFu.1 (|X| / lam₀) (by positivity)).1
      have hχ0 := (hχ.2.2.1 X).1
      exact mul_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr hνpos.le) hqpos.le) hχ0) hfpos.le
  -- (2) `IsAdmissibleDatum T₀`
  have hAdmT : IsAdmissibleDatum T₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfun : T₀ = fun X => χ X * (Θ₀ + (profW ν β₀ (X / lam₀) - y₀.Wh) / q₀) := by
        funext X
        unfold T₀ baseT0Fn ChartState.yh
        change χ X * (Θ₀ + (profW ν β₀ (|X| / lam₀) - y₀.Wh) / q₀) = _
        rcases le_total 0 X with hX | hX
        · rw [abs_of_nonneg hX]
        · rw [abs_of_nonpos hX, neg_div, profW_even]
      rw [hfun]
      exact hχ.1.mul (contDiff_const.add
        (((hprof_sm.2.comp (contDiff_id.div_const lam₀)).sub contDiff_const).div_const q₀))
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) ?_
      intro X hX
      rw [Function.mem_support] at hX
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have h2R : 2 * R ≤ |X| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith only [h1, hR])]; linarith only [h1]
        · rw [abs_of_pos (by linarith only [h2, hR])]; linarith only [h2]
      exact hX (by unfold T₀ baseT0Fn; rw [hχ.2.2.2.2 X h2R]; ring)
    · intro X
      unfold T₀ baseT0Fn
      rw [hχ.2.1 X, abs_neg]
    · intro X
      unfold T₀ baseT0Fn
      by_cases hX : 2 * R ≤ |X|
      · rw [hχ.2.2.2.2 X hX, zero_mul]
      · push Not at hX
        have hxmem : |X| / lam₀ ∈ Icc 0 (6 * Ξ₀) := by
          refine ⟨by positivity, ?_⟩
          change |X| / lam₀ ≤ 6 * (R / lam₀)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith only [hX, hR]) hlam_pos.le
        have hyh_lo : -B₀ ≤ y₀.yh ν (|X| / lam₀) := hscal.1 _ hxmem
        have hpos_val : 0 ≤ Θ₀ + y₀.yh ν (|X| / lam₀) / q₀ := by
          have : Θ₀ + y₀.yh ν (|X| / lam₀) / q₀ = (q₀ * Θ₀ + y₀.yh ν (|X| / lam₀)) / q₀ := by
            field_simp [hqpos.ne']
          rw [this, hqΘ]
          exact div_nonneg (by nlinarith only [hρ2, hBpos, hyh_lo]) hqpos.le
        exact mul_nonneg (hχ.2.2.1 X).1 hpos_val
  -- (3) Global upper caps `F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * Θ₀`
  have hCaps : ∀ X : ℝ, F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * Θ₀ := by
    intro X
    by_cases hX : 2 * R ≤ |X|
    · have hχ0 : χ X = 0 := hχ.2.2.2.2 X hX
      refine ⟨?_, ?_⟩
      · unfold F₀ baseF0; rw [hχ0]; simp [hCbd_pos.le]
      · unfold T₀ baseT0Fn; rw [hχ0, zero_mul]; exact mul_nonneg hCbd_pos.le hΘpos.le
    · push Not at hX
      set x := |X| / lam₀
      have hx0 : 0 ≤ x := by positivity
      have hx_le : x ≤ 2 * Ξ₀ := by
        change |X| / lam₀ ≤ 2 * (R / lam₀)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hX.le hlam_pos.le
      have hxmem : x ∈ Icc 0 (6 * Ξ₀) := ⟨hx0, by
        have hΞpos : 0 < Ξ₀ := div_pos hR hlam_pos
        linarith only [hx_le, hΞpos]⟩
      -- Temperature cap: `T₀ X ≤ 2 * Θ₀ ≤ Cbd * Θ₀`
      have hTcap : T₀ X ≤ Cbd * Θ₀ := by
        have hyh_lo : -B₀ ≤ y₀.yh ν x := hscal.1 x hxmem
        have hpos_val : 0 ≤ Θ₀ + y₀.yh ν x / q₀ := by
          have : Θ₀ + y₀.yh ν x / q₀ = (q₀ * Θ₀ + y₀.yh ν x) / q₀ := by field_simp [hqpos.ne']
          rw [this, hqΘ]; exact div_nonneg (by nlinarith only [hρ2, hBpos, hyh_lo]) hqpos.le
        have hB16 : 16 ≤ B₀ := by
          have := hBbig.1
          have h1 : (16 : ℝ) ≤ max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) :=
            le_trans (by linarith only [hCexp_pos]) (le_max_left _ _)
          have h2 : 0 ≤ (32 * pExp ρ + 32) * β₀ := by positivity
          change (32 * pExp ρ + 32) * β₀ + max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) ≤ B₀ at this
          linarith only [this, h1, h2]
        have hup_val : Θ₀ + y₀.yh ν x / q₀ ≤ 2 * Θ₀ := by
          have : Θ₀ + y₀.yh ν x / q₀ = (q₀ * Θ₀ + y₀.yh ν x) / q₀ := by field_simp [hqpos.ne']
          rw [this, div_le_iff₀ hqpos, hqΘ]
          have h1 := hyh_hi x hx0
          nlinarith only [h1, hB16, hρ2, hqΘ]
        have hcc := (cutoff_cap (hχ.2.2.1 X).1 (hχ.2.2.1 X).2 hpos_val hup_val).2
        have h2Cbd : (2 : ℝ) ≤ Cbd := le_max_left _ _
        unfold T₀ baseT0Fn
        exact hcc.trans (mul_le_mul_of_nonneg_right h2Cbd hΘpos.le)
      -- Fuel cap: `F₀ X ≤ 6 * Kplus ≤ Cbd`
      have hFcap : F₀ X ≤ Cbd := by
        have hf_le : profF ν β₀ x ≤ 3 * β₀ := by
          rcases le_total x 2 with hx2 | hx2
          · have h1 := (hFu.1 x hx0).2
            have h34 : (1 + x) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
              have h3 : (1 + x) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
              have hpow4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ) := by
                rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
                norm_num
              have hnn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
              have hle : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
                by_contra hlt; push Not at hlt
                have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : 4 ≠ 0)
                linarith only [hpow4, this]
              exact h3.trans hle
            nlinarith only [h1, h34, hβpos]
          · -- `x ∈ [2, 2 Ξ₀]`: use `profF ≤ (1 + x)^{μ₀/a₀} ≤ exp 1 ≤ 3 ≤ 3 β₀`!
            have hf2 := hFu.2.1 x hx2
            have hlog_1x : Real.log (1 + x) ≤ B₀ + |Real.log (2 * R)| + 4 := by
              have h1x_le : 1 + x ≤ 4 * Ξ₀ := by
                have hΞhalf : 1 / 2 ≤ Ξ₀ := le_trans hbh_bounds.1 hbh_le_Xi
                linarith only [hx_le, hΞhalf]
              have hl := Real.log_le_log (by linarith only [hx0]) h1x_le
              have hΞ_eq : Real.log (4 * Ξ₀) = Real.log 2 + Real.log (2 * R) - Real.log lam₀ := by
                unfold Ξ₀ ChartState.Xi
                rw [show 4 * (R / lam₀) = 2 * (2 * R) / lam₀ by ring,
                  Real.log_div (by positivity) hlam_pos.ne', Real.log_mul (by norm_num) (by positivity)]
              rw [hΞ_eq, log_lam_eq y₀ ρ] at hl
              have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
              have hW_nn : 0 ≤ calW β₀ := by
                unfold calW
                have hlog10 : 10 ≤ Real.log β₀ := by
                  rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβe10
                have hll0 : 0 ≤ Real.log (Real.log β₀) := Real.log_nonneg (by linarith only [hlog10])
                linarith only [hlog10, hll0]
              have hlog2R := le_abs_self (Real.log (2 * R))
              have hB_half : B₀ / 2 ≤ B₀ := by linarith only [hBpos]
              have hh_lo : -1 ≤ h₀ := (abs_le.mp hh_le1).1
              change Real.log (1 + x) ≤ Real.log 2 + Real.log (2 * R) - ((calW β₀ - B₀) / 2 + h₀) at hl
              linarith only [hl, hlog2, hW_nn, hlog2R, hB_half, hh_lo]
            have hB_hi : B₀ ≤ cBK * β₀ ^ pExp ρ := by
              have h1 := (chartB_bounds hρ hKm hKmem.1 hKmem.2 hβpos).2
              have hdiv : (β₀ / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ = cBK * β₀ ^ pExp ρ := by
                rw [div_rpow hβpos.le (by positivity), hcBK_def, Real.rpow_neg (by positivity)]
                ring
              change chartB ρ β₀ K₀ ≤ cBK * β₀ ^ pExp ρ
              linarith only [h1, hdiv]
            have hβp1 : 1 ≤ β₀ ^ pExp ρ := Real.one_le_rpow (by linarith only [hβS, hβS']) (by linarith only [hp1])
            have hlog_bd : Real.log (1 + x) ≤ (cBK + |Real.log (2 * R)| + 4) * β₀ ^ pExp ρ := by
              have h1 : |Real.log (2 * R)| + 4 ≤ (|Real.log (2 * R)| + 4) * β₀ ^ pExp ρ :=
                le_mul_of_one_le_right (by positivity) hβp1
              linarith only [hlog_1x, hB_hi, h1]
            have hexp_le1 : refMu ν β₀ / a₀ * Real.log (1 + x) ≤ 1 := by
              have hμ_nn : 0 ≤ refMu ν β₀ / a₀ := div_nonneg hFu.2.2.1.le ha0.le
              have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx0])
              calc refMu ν β₀ / a₀ * Real.log (1 + x)
                  ≤ (10000 * a₀ ^ 2 * β₀ ^ (-ν⁻¹)) * ((cBK + |Real.log (2 * R)| + 4) * β₀ ^ pExp ρ) :=
                    mul_le_mul hMu hlog_bd hlog_nn (by positivity)
                _ = 10000 * (cBK + |Real.log (2 * R)| + 4) * a₀ ^ 2 * (β₀ ^ (-ν⁻¹) * β₀ ^ pExp ρ) := by ring
                _ ≤ 10000 * (cBK + |Real.log (2 * R)| + 4) * (1 + a₀) ^ 2 * (β₀ ^ (-ν⁻¹) * β₀ ^ pExp ρ) := by
                    have hsq : a₀ ^ 2 ≤ (1 + a₀) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only []) 2
                    have hnn1 : 0 ≤ 10000 * (cBK + |Real.log (2 * R)| + 4) := by positivity
                    have hnn2 : 0 ≤ β₀ ^ (-ν⁻¹) * β₀ ^ pExp ρ := by positivity
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hnn1) hnn2
                _ = Qμ.eval a₀ * β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
                    rw [← Real.rpow_add hβpos, show -ν⁻¹ + pExp ρ = -(ν⁻¹ - pExp ρ) by ring]
                    simp [Qμ, PosPoly.eval_smulPos, PosPoly.eval_pow, PosPoly.eval_linear]
                _ ≤ 1 := hμ_small ν hν β₀ hβμ'
            have hpow_le3 : (1 + x) ^ (refMu ν β₀ / a₀) ≤ 3 := by
              rw [Real.rpow_def_of_pos (by linarith only [hx0] : 0 < 1 + x)]
              calc Real.exp (Real.log (1 + x) * (refMu ν β₀ / a₀))
                  ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith only [hexp_le1])
                _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have hβ1 : 1 ≤ β₀ := by linarith only [hβS, hβS']
            linarith only [hf2, hpow_le3, hβ1]
        unfold F₀ baseF0
        have hχ1 := (hχ.2.2.1 X).2
        have hf0 := (hFu.1 x hx0).1.le
        have hq_lo : β₀ / Kplus ≤ q₀ := div_le_div_of_nonneg_left hβpos.le hKpos hK2
        have hinv_le : ν⁻¹ / q₀ ≤ 2 * Kplus / β₀ := by
          have hν_inv : ν⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hνpos (by norm_num)]; linarith
          calc ν⁻¹ / q₀ ≤ 2 / q₀ := div_le_div_of_nonneg_right hν_inv hqpos.le
            _ ≤ 2 / (β₀ / Kplus) := div_le_div_of_nonneg_left (by norm_num) (div_pos hβpos (by linarith)) hq_lo
            _ = 2 * Kplus / β₀ := by rw [div_div_eq_mul_div]
        have hprod : (ν⁻¹ / q₀) * χ X * profF ν β₀ x ≤ 6 * Kplus := by
          calc (ν⁻¹ / q₀) * χ X * profF ν β₀ x
              ≤ (ν⁻¹ / q₀) * 1 * (3 * β₀) := by
                have h1 : (ν⁻¹ / q₀) * χ X ≤ (ν⁻¹ / q₀) * 1 :=
                  mul_le_mul_of_nonneg_left hχ1 (by positivity)
                exact mul_le_mul h1 hf_le hf0 (by positivity)
            _ = (ν⁻¹ / q₀) * (3 * β₀) := by ring
            _ ≤ (2 * Kplus / β₀) * (3 * β₀) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
            _ = 6 * Kplus := by field_simp [hβpos.ne']; ring
        exact hprod.trans (le_max_right _ _)
      exact ⟨hFcap, hTcap⟩
  -- (4) Exterior initial fuel domination `0 ≤ fullFuel ≤ profF`
  have hFuelDom : ∀ x ≥ 0, 0 ≤ y₀.fullFuel ν ρ Fconst x ∧ y₀.fullFuel ν ρ Fconst x ≤ profF ν β₀ x := by
    intro x hx
    have heq : y₀.fullFuel ν ρ Fconst x = χ (lam₀ * x) * profF ν β₀ x := by
      unfold ChartState.fullFuel Fconst F₀ baseF0
      have h1 : |lam₀ * x| / lam₀ = x := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx), mul_div_cancel_left₀ _ hlam_pos.ne']
      change q₀ * ν * ((ν⁻¹ / q₀) * χ (lam₀ * x) * profF ν β₀ (|lam₀ * x| / lam₀)) = _
      rw [h1]
      field_simp [hqpos.ne', hνpos.ne']
    rw [heq]
    have hf0 := (hFu.1 x hx).1.le
    have hχb := hχ.2.2.1 (lam₀ * x)
    exact ⟨mul_nonneg hχb.1 hf0, by nlinarith only [hχb.2, hf0]⟩
  -- (5) Far initial condition `∀ X ≥ 4 R, T₀ X ≤ (1/2) * (1 - 1/ρ) * Θ₀`
  have hFar : ∀ X ≥ 4 * R, T₀ X ≤ (1 / 2) * (1 - 1 / (ρ : ℝ)) * Θ₀ := by
    intro X hX
    have hχ0 : χ X = 0 := hχ.2.2.2.2 X (by rw [abs_of_nonneg (by linarith)]; linarith)
    unfold T₀ baseT0Fn
    rw [hχ0, zero_mul]
    have h1 : 0 ≤ 1 - 1 / (ρ : ℝ) := by
      rw [sub_nonneg, div_le_one hρ0]; linarith
    positivity
  -- (6) Flattened hot upper barrier on `X ≥ lam₀ * bh₀`
  have hFlatUp : ∀ X ≥ lam₀ * bh₀,
      let z := ell X / lam₀
      T₀ X ≤ Θ₀ + (y₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / q₀ := by
    intro X hX
    dsimp only
    set z := ell X / lam₀
    have hX0 : 0 ≤ X := le_trans (mul_nonneg hlam_pos.le hbh_pos.le) hX
    have hδ0 : 0 < δ₀ := mul_pos (Nδ.eval_pos ha0.le)
      (mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _))
    -- Note `z ≥ bh₀` (since `lam₀ * bh₀ ≤ 4 R` and `ell` is monotone with `ell(lam₀ * bh₀) = lam₀ * bh₀`)
    have hlam_bh_le : lam₀ * bh₀ ≤ 4 * R := by nlinarith only [hbh_bounds.2, hlam2_le_R, hlam_pos, hR]
    have hz_ge : bh₀ ≤ z := by
      have h1 : ell (lam₀ * bh₀) = lam₀ * bh₀ := hell.2.1 (lam₀ * bh₀) ⟨by positivity, hlam_bh_le⟩
      have h2 : ell (lam₀ * bh₀) ≤ ell X :=
        hotFlattening_monotoneOn_Ici hell (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hX0) hX
      unfold z
      rw [le_div_iff₀ hlam_pos]
      linarith only [h1, h2]
    have hVplus_pos : 0 < δ₀ * (2 - √(bh₀ / z)) := by
      have hratio : bh₀ / z ≤ 1 := (div_le_one (by linarith only [hbh_pos, hz_ge])).mpr hz_ge
      have hsq : √(bh₀ / z) ≤ 1 := by
        calc √(bh₀ / z) ≤ √1 := Real.sqrt_le_sqrt hratio
          _ = 1 := Real.sqrt_one
      nlinarith only [hδ0, hsq]
    rcases le_total X (4 * R) with hX4 | hX4
    · have hellX : ell X = X := hell.2.1 X ⟨hX0, hX4⟩
      have hz_eq : z = |X| / lam₀ := by unfold z; rw [hellX, abs_of_nonneg hX0]
      have hz_mem : z ∈ Icc 0 (6 * Ξ₀) := by
        refine ⟨by linarith only [hbh_pos, hz_ge], ?_⟩
        unfold z Ξ₀ ChartState.Xi
        rw [hellX, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hX4, hR]) hlam_pos.le
      have hyh_lo : -B₀ ≤ y₀.yh ν z := hscal.1 z hz_mem
      have hT_eq : T₀ X = Θ₀ + y₀.yh ν z / q₀ + (χ X - 1) * ((ρ : ℝ) * B₀ + y₀.yh ν z) / q₀ := by
        change χ X * (Θ₀ + y₀.yh ν (|X| / lam₀) / q₀) = _
        rw [← hz_eq]
        have : Θ₀ + y₀.yh ν z / q₀ = ((ρ : ℝ) * B₀ + y₀.yh ν z) / q₀ := by
          rw [← hqΘ]; field_simp [hqpos.ne']
        rw [this]; ring
      have hnonpos : (χ X - 1) * ((ρ : ℝ) * B₀ + y₀.yh ν z) ≤ 0 :=
        cutoff_perturbation_nonpos (hχ.2.2.1 X).2 (by nlinarith only [hρ2, hBpos, hyh_lo])
      have hdiv_np : (χ X - 1) * ((ρ : ℝ) * B₀ + y₀.yh ν z) / q₀ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnonpos hqpos.le
      have hstep : T₀ X ≤ Θ₀ + y₀.yh ν z / q₀ := by linarith only [hT_eq, hdiv_np]
      have hadd : (y₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / q₀ =
          y₀.yh ν z / q₀ + δ₀ * (2 - √(bh₀ / z)) / q₀ := add_div _ _ _
      rw [hadd]
      have : 0 < δ₀ * (2 - √(bh₀ / z)) / q₀ := div_pos hVplus_pos hqpos
      linarith only [hstep, this]
    · -- `X ≥ 4 R`: `T₀ X = 0`, while `z ∈ [4 Ξ₀, 6 Ξ₀]` so `Θ₀ + y_h(z) / q₀ > 0`
      have hχ0 : χ X = 0 := hχ.2.2.2.2 X (by rw [abs_of_nonneg hX0]; linarith only [hX4, hR])
      have hT0 : T₀ X = 0 := by unfold T₀ baseT0Fn; rw [hχ0, zero_mul]
      rw [hT0]
      obtain ⟨_, hell_hi⟩ := hotFlattening_mem_Icc_of_ge hR hell hX4
      have hz_mem : z ∈ Icc 0 (6 * Ξ₀) := by
        refine ⟨by linarith only [hbh_pos, hz_ge], ?_⟩
        unfold z Ξ₀ ChartState.Xi
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hell_hi hlam_pos.le
      have hyh_lo : -B₀ ≤ y₀.yh ν z := hscal.1 z hz_mem
      have hpos1 : 0 ≤ Θ₀ + y₀.yh ν z / q₀ := by
        have : Θ₀ + y₀.yh ν z / q₀ = (q₀ * Θ₀ + y₀.yh ν z) / q₀ := by field_simp [hqpos.ne']
        rw [this, hqΘ]; exact div_nonneg (by nlinarith only [hρ2, hBpos, hyh_lo]) hqpos.le
      rw [add_div]
      have : 0 < δ₀ * (2 - √(bh₀ / z)) / q₀ := div_pos hVplus_pos hqpos
      linarith only [hpos1, this]
  -- (7) Lower barrier on `[bh₀, 4 Ξ₀]`
  have hHotLo : ∀ x ∈ Icc bh₀ (4 * Ξ₀),
      -(Cminus * δ₀ * √(x / bh₀)) ≤ y₀.rawZv ν ρ Tconst x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hbh_pos.le hx.1
    have hzv_eq : y₀.rawZv ν ρ Tconst x = (χ (lam₀ * x) - 1) * ((ρ : ℝ) * B₀ + y₀.yh ν x) := by
      have h1 : |lam₀ * x| / lam₀ = x := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx0), mul_div_cancel_left₀ _ hlam_pos.ne']
      have hTval : Tconst y₀.τ (lam₀ * x) = χ (lam₀ * x) * (Θ₀ + y₀.yh ν x / q₀) := by
        change χ (lam₀ * x) * (Θ₀ + y₀.yh ν (|lam₀ * x| / lam₀) / q₀) = _
        rw [h1]
      have hraw : y₀.rawZv ν ρ Tconst x = q₀ * (Tconst y₀.τ (lam₀ * x) - Θ₀) - y₀.yh ν x := by
        change q₀ * (Tconst y₀.τ (lam₀ * x) - Θ₀) - profW ν β₀ x + y₀.Wh =
          q₀ * (Tconst y₀.τ (lam₀ * x) - Θ₀) - (profW ν β₀ x - y₀.Wh)
        ring
      rw [hraw, hTval, ← hqΘ]
      field_simp [hqpos.ne']
      ring
    rw [hzv_eq]
    rcases le_total x Ξ₀ with hxΞ | hxΞ
    · have hX_le : |lam₀ * x| ≤ R := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx0)]
        have := (le_div_iff₀ hlam_pos).mp hxΞ
        linarith
      rw [hχ.2.2.2.1 _ hX_le, sub_self, zero_mul]
      have hδ0 : 0 ≤ δ₀ := mul_nonneg (Nδ.eval_nonneg ha0.le)
        (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβpos.le _))
      have : 0 ≤ Cminus * δ₀ * √(x / bh₀) := by positivity
      linarith
    · -- `x ∈ [Ξ₀, 4 Ξ₀]`: `(χ - 1) * (ρ B₀ + y_h) ≥ -((ρ + 1) B₀)`, crushed by `δ₀ * √(Ξ₀ / bh₀)`
      have hB16 : 16 ≤ B₀ := by
        have := hBbig.1
        have h1 : (16 : ℝ) ≤ max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) :=
          le_trans (by linarith) (le_max_left _ _)
        have h2 : 0 ≤ (32 * pExp ρ + 32) * β₀ := by positivity
        change (32 * pExp ρ + 32) * β₀ + max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) ≤ B₀ at this
        linarith
      have hupper_sum : (ρ : ℝ) * B₀ + y₀.yh ν x ≤ ((ρ : ℝ) + 1) * B₀ := by
        linarith [hyh_hi x hx0]
      have hlower_sum : 0 ≤ (ρ : ℝ) * B₀ + y₀.yh ν x := by
        have hΞ0 : 0 < Ξ₀ := div_pos hR hlam_pos
        have hxmem : x ∈ Icc 0 (6 * Ξ₀) := ⟨hx0, by linarith only [hx.2, hΞ0]⟩
        have h1 := hscal.1 x hxmem
        nlinarith only [h1, hρ2, hBpos]
      have hneg_lo : -(((ρ : ℝ) + 1) * B₀) ≤ (χ (lam₀ * x) - 1) * ((ρ : ℝ) * B₀ + y₀.yh ν x) := by
        have hχ0 := (hχ.2.2.1 (lam₀ * x)).1
        nlinarith only [hχ0, hupper_sum, hlower_sum]
      -- Now show `((ρ + 1) * B₀) ≤ Cminus * δ₀ * √(x / bh₀)`
      have hδ_lo : Nδ.coeff 0 * M₀.coeff 0 * β₀ ^ (1 - pExp ρ) ≤ δ₀ := by
        have hN : Nδ.coeff 0 ≤ Nδ.eval a₀ := Nδ.eval_ge_const ha0.le
        have hM1 : M₀.coeff 0 ≤ M₀.eval a₀ := M₀.eval_ge_const ha0.le
        have hNM : Nδ.coeff 0 * M₀.coeff 0 ≤ Nδ.eval a₀ * M₀.eval a₀ :=
          mul_le_mul hN hM1 M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)
        unfold δ₀ Δ₀ deltaScale
        calc Nδ.coeff 0 * M₀.coeff 0 * β₀ ^ (1 - pExp ρ)
            ≤ Nδ.eval a₀ * M₀.eval a₀ * β₀ ^ (1 - pExp ρ) :=
              mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg hβpos.le _)
          _ = Nδ.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) := by ring
      have hsqrt_lo : √(R / 2) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2) ≤ √(x / bh₀) := by
        have hx_div : R / (2 * lam₀) ≤ x / bh₀ := by
          have h1 : Ξ₀ / 2 ≤ x / bh₀ := by
            calc Ξ₀ / 2 ≤ x / 2 := div_le_div_of_nonneg_right hxΞ (by norm_num)
              _ ≤ x / bh₀ := div_le_div_of_nonneg_left hx0 hbh_pos hbh_bounds.2
          have h2 : Ξ₀ / 2 = R / (2 * lam₀) := by unfold Ξ₀ ChartState.Xi; rw [div_div, mul_comm lam₀ 2]
          linarith
        have hlam_inv_sqrt : √(1 / lam₀) = Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2) := by
          have h1 : 1 / lam₀ = Real.exp (((B₀ - calW β₀) / 4 - h₀ / 2) * 2) := by
            change 1 / Real.exp ((calW β₀ - B₀) / 2 + h₀) = _
            rw [one_div, ← Real.exp_neg]
            congr 1; ring
          rw [h1, Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_pos _).le]
        have hprod_eq : R / (2 * lam₀) = (R / 2) * (1 / lam₀) := by ring
        calc √(R / 2) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2)
            = √(R / 2) * √(1 / lam₀) := by rw [hlam_inv_sqrt]
          _ = √((R / 2) * (1 / lam₀)) := (Real.sqrt_mul (by positivity) _).symm
          _ = √(R / (2 * lam₀)) := by rw [← hprod_eq]
          _ ≤ √(x / bh₀) := Real.sqrt_le_sqrt hx_div
      have hlogβ : Real.log β₀ ≤ β₀ := (Real.log_le_sub_one_of_pos hβpos).trans (by linarith)
      have hW_le : calW β₀ ≤ 4 * β₀ := by
        have hlog10 : 10 ≤ Real.log β₀ := by
          rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβe10
        have hll : Real.log (Real.log β₀) ≤ Real.log β₀ :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        unfold calW; linarith
      have hB_lin : (32 * pExp ρ + 32) * β₀ + (64 * Cexp + 32) ≤ B₀ := by
        have := hBbig.1
        have hmax : 64 * Cexp + 32 ≤ max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) := le_max_left _ _
        change (32 * pExp ρ + 32) * β₀ + max (64 * Cexp + 32) (2 * |Real.log (R / 2)| + 8) ≤ B₀ at this
        linarith
      have hexp_ge : Real.exp ((B₀ / 2) / 4) ≤ β₀ ^ (1 - pExp ρ) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2) := by
        rw [Real.rpow_def_of_pos hβpos, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlog_p : (pExp ρ - 1) * Real.log β₀ ≤ pExp ρ * β₀ := by
          have hlog_nn : 0 ≤ Real.log β₀ := by
            have hlog10 : 10 ≤ Real.log β₀ := by
              rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβe10
            linarith only [hlog10]
          nlinarith only [hlogβ, hlog_nn, hp1]
        have hlog_p' : -(pExp ρ * β₀) ≤ Real.log β₀ * (1 - pExp ρ) := by
          have : Real.log β₀ * (1 - pExp ρ) = -((pExp ρ - 1) * Real.log β₀) := by ring
          linarith only [hlog_p, this]
        have hh_hi : h₀ ≤ 1 := (abs_le.mp hh_le1).2
        have h32 : 8 * pExp ρ * β₀ + 8 * β₀ ≤ (32 * pExp ρ + 32) * β₀ := by nlinarith only [hp1, hβpos]
        linarith only [hlog_p', hW_le, hB_lin, hh_hi, hCexp_pos, h32]
      have hdom := (exp_quarter_dominates (B := B₀ / 2) (C := Cexp) (by linarith only [hBpos]) (by
        have hnn : 0 ≤ (32 * pExp ρ + 32) * β₀ := by positivity
        linarith only [hB_lin, hnn])).2
      have hdom' : Cexp * (B₀ / 2) ≤ β₀ ^ (1 - pExp ρ) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2) :=
        hdom.trans hexp_ge
      have hkey : ((ρ : ℝ) + 1) * B₀ ≤ δ₀ * √(x / bh₀) := by
        have hsqrtR_pos : 0 < √(R / 2) := Real.sqrt_pos.mpr (by positivity)
        have hcoef_pos : 0 < Nδ.coeff 0 * M₀.coeff 0 * √(R / 2) :=
          mul_pos (mul_pos Nδ.pos_zero M₀.pos_zero) hsqrtR_pos
        have hcancel : (Nδ.coeff 0 * M₀.coeff 0 * √(R / 2)) * (Cexp * (B₀ / 2)) = ((ρ : ℝ) + 1) * B₀ := by
          rw [hCexp_def]
          field_simp [Nδ.pos_zero.ne', M₀.pos_zero.ne', hsqrtR_pos.ne']
        calc ((ρ : ℝ) + 1) * B₀
            = (Nδ.coeff 0 * M₀.coeff 0 * √(R / 2)) * (Cexp * (B₀ / 2)) := hcancel.symm
          _ ≤ (Nδ.coeff 0 * M₀.coeff 0 * √(R / 2)) *
              (β₀ ^ (1 - pExp ρ) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2)) :=
              mul_le_mul_of_nonneg_left hdom' hcoef_pos.le
          _ = (Nδ.coeff 0 * M₀.coeff 0 * β₀ ^ (1 - pExp ρ)) *
              (√(R / 2) * Real.exp ((B₀ - calW β₀) / 4 - h₀ / 2)) := by ring
          _ ≤ δ₀ * √(x / bh₀) :=
              mul_le_mul hδ_lo hsqrt_lo (by positivity) (by
                have := Nδ.eval_nonneg ha0.le
                have := M₀.eval_nonneg ha0.le
                have := Real.rpow_nonneg hβpos.le (1 - pExp ρ)
                unfold δ₀ Δ₀ deltaScale; positivity)
      have hδx_nn : 0 ≤ δ₀ * √(x / bh₀) := by
        have := Nδ.eval_nonneg ha0.le
        have := M₀.eval_nonneg ha0.le
        have := Real.rpow_nonneg hβpos.le (1 - pExp ρ)
        unfold δ₀ Δ₀ deltaScale; positivity
      have hCm_mul : δ₀ * √(x / bh₀) ≤ Cminus * δ₀ * √(x / bh₀) := by nlinarith only [hCm, hδx_nn]
      linarith only [hneg_lo, hkey, hCm_mul]
  -- (8) Cold & reaction-strip raw perturbations and derivatives vanish on `0 ≤ x < Ξ₀`
  have hVanish : ∀ x ∈ Ico 0 Ξ₀,
      y₀.rawZu ν ρ Fconst x = 0 ∧ y₀.rawZv ν ρ Tconst x = 0 ∧
      deriv (y₀.rawZu ν ρ Fconst) x = 0 ∧ deriv (y₀.rawZv ν ρ Tconst) x = 0 := by
    intro x hx
    have hU : Ioo (-Ξ₀) Ξ₀ ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith [hx.1, hx.2], hx.2⟩
    have hZu_ev : y₀.rawZu ν ρ Fconst =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU] with t ht
      have ht_abs : |lam₀ * t| ≤ R := by
        rw [abs_mul, abs_of_pos hlam_pos]
        have habs : |t| ≤ Ξ₀ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        have h1 := mul_le_mul_of_nonneg_left habs hlam_pos.le
        have h2 : lam₀ * Ξ₀ = R := mul_div_cancel₀ R hlam_pos.ne'
        linarith
      have hχ1 : χ (lam₀ * t) = 1 := hχ.2.2.2.1 _ ht_abs
      have habs_div : |lam₀ * t| / lam₀ = |t| := by
        rw [abs_mul, abs_of_pos hlam_pos, mul_div_cancel_left₀ _ hlam_pos.ne']
      have hprof_abs : profF ν β₀ |t| = profF ν β₀ t := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, profF_even]
      unfold ChartState.rawZu Fconst F₀ baseF0
      change q₀ * ν * ((ν⁻¹ / q₀) * χ (lam₀ * t) * profF ν β₀ (|lam₀ * t| / lam₀)) - profF ν β₀ t = 0
      rw [hχ1, habs_div, hprof_abs]
      field_simp [hqpos.ne', hνpos.ne']
      ring
    have hZv_ev : y₀.rawZv ν ρ Tconst =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU] with t ht
      have ht_abs : |lam₀ * t| ≤ R := by
        rw [abs_mul, abs_of_pos hlam_pos]
        have habs : |t| ≤ Ξ₀ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        have h1 := mul_le_mul_of_nonneg_left habs hlam_pos.le
        have h2 : lam₀ * Ξ₀ = R := mul_div_cancel₀ R hlam_pos.ne'
        linarith
      have hχ1 : χ (lam₀ * t) = 1 := hχ.2.2.2.1 _ ht_abs
      have habs_div : |lam₀ * t| / lam₀ = |t| := by
        rw [abs_mul, abs_of_pos hlam_pos, mul_div_cancel_left₀ _ hlam_pos.ne']
      have hprof_abs : y₀.yh ν |t| = y₀.yh ν t := by
        unfold ChartState.yh
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, profW_even]
      unfold ChartState.rawZv Tconst T₀ baseT0Fn
      change q₀ * (χ (lam₀ * t) * (Θ₀ + y₀.yh ν (|lam₀ * t| / lam₀) / q₀) - Θ₀) -
          profW ν β₀ t + y₀.Wh = 0
      rw [hχ1, habs_div, hprof_abs]
      unfold ChartState.yh
      field_simp [hqpos.ne']
      ring
    refine ⟨hZu_ev.eq_of_nhds, hZv_ev.eq_of_nhds, ?_, ?_⟩
    · rw [hZu_ev.deriv_eq]; exact deriv_const x (0 : ℝ)
    · rw [hZv_ev.deriv_eq]; exact deriv_const x (0 : ℝ)
  exact ⟨hAdmF, hAdmT, hCaps, hFuelDom, hFar, hFlatUp, hHotLo, hVanish⟩

/-! ### 4. #9 `hottempv5:reserve` (`hottempv5_reserve_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional proof of #9 `hottempv5:reserve` (`DynStmtR2.hottempv5_reserve_statement'`).** -/
theorem hottempv5_reserve_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    hottempv5_reserve_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nδ Ndep Nstr R Kc Kh Ccut Fstar hR hKc hKh hCcut hFstar
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  -- Gaussian reserve constant `C₁` for `m = 1`
  obtain ⟨C₁, hC₁, hphys_norm⟩ := physical_reserve_norm (m := 1) zero_le_one
  -- Scalar cut on `[0, Ccut * Ξ]` for `K ∈ [Kminus / 2, Kplus]`
  obtain ⟨_, βsc, hβsc, hsc_main, _⟩ :=
    coldtrajv5_scalarcut_of ν ρ (Kminus / 2) Kplus hν1 hν2 hρ hpL (by linarith) (by linarith)
      M₀ Ng R Ccut hR hCcut
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βD, hβD, hD⟩ := refDepth_bounds
  obtain ⟨βF, hβF, hF⟩ := profF_global_upper
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  -- Constant polynomial `N` and `Ccap = 2`
  set cBK : ℝ := ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) with hcBK_def
  have hcBK_pos : 0 < cBK := Real.rpow_pos_of_pos (by positivity) _
  set C₀ : ℝ := (2 * Fstar / Kminus + 2) + ((ρ : ℝ) + 1) * cBK with hC₀_def
  have hC₀_pos : 0 < C₀ := by positivity
  let Ccap : ℝ := 2
  let N : PosPoly := PosPoly.const (max C₀ (C₁ * C₀ * max 1 (M₀.coeff 0)⁻¹ + 1)) (by positivity)
  -- Thresholds for `βstar`
  -- 1. `(Ng * M₀)(a) β^{1 - p} ≤ 1`, `(Nstr * M₀)(a) β^{1 - p} ≤ 1`, `(2 * Nδ * M₀)(a) β^{1 - p} ≤ 1`
  obtain ⟨βg1, hβg1, hg1⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) hpm1 one_pos
  obtain ⟨βstr, hβstr, hstr⟩ := posPoly_refA_mul_rpow_neg_le (Nstr.mul M₀) hpm1 one_pos
  obtain ⟨βδ, hβδ, hδ_small⟩ := posPoly_refA_mul_rpow_neg_le
    ((Nδ.mul M₀).smulPos 2 (by norm_num)) hpm1 one_pos
  -- 2. Cold depth: `Ndep(a) * M₀(a) * (2 a + 21) * β^{2 - 2p} ≤ cBlo`
  have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  set cBlo : ℝ := ((ρ : ℝ) * Kplus) ^ (-pExp ρ) with hcBlo_def
  have hcBlo_pos : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  let Qdep : PosPoly := (Ndep.mul M₀).mul (PosPoly.linear 21 2 (by norm_num) (by norm_num))
  obtain ⟨βdep, hβdep, hdep⟩ := posPoly_refA_mul_rpow_neg_le Qdep (show 0 < 2 * (pExp ρ - 1) by linarith) hcBlo_pos
  -- 3. `bh ≤ 2`, `ζ ≤ 1`, `lam * 2 ≤ 4 R`, `16 ≤ B`
  let Qbh : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * Kh) (by positivity) (by positivity)
  obtain ⟨βbh, hβbh, hbh⟩ := posPoly_refA_mul_rpow_neg_le Qbh one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨βB, hβB, hB⟩ := chartB_large_bounds hρ hKm hKmp 1 (max 20 (2 * |Real.log (2 * R)| + 8))
  set βkc : ℝ := Real.exp ((|innerC0| + 1) / Kc) with hβkc_def
  set βstar : ℝ := max (max (max (max βsc βS) (max βD βF)) (max (max βsm βg1) (max βstr βδ)))
    (max (max βdep βbh) (max βB (max βkc (Real.exp 10)))) with hβstar_def
  have hβstar_gt1 : 1 < βstar := by
    have : (1 : ℝ) < βS := by linarith
    exact lt_of_lt_of_le this
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨Ccap, N, βstar, by norm_num, hβstar_gt1, fun H hH => ⟨βstar, le_rfl, ?_⟩⟩
  intro ell F₀ T₀ F T τmax y s₀ s₁ hell hctx hβ₀ hH1 hFcap hReg s hs
  -- Propagate `βstar ≤ y.β s` via `ChartPathCtx.β_ge_initial`
  have hβ : βstar ≤ y.β s :=
    hβ₀.trans (ChartPathCtx.β_ge_initial hctx.toChartPathCtx (fun t ht => (hH1 t ht).2.2.1) hs)
  -- Unpack thresholds
  have hβ_L : max (max (max βsc βS) (max βD βF)) (max (max βsm βg1) (max βstr βδ)) ≤ y.β s :=
    le_trans (le_max_left _ _) hβ
  have hβ_LL : max (max βsc βS) (max βD βF) ≤ y.β s := le_trans (le_max_left _ _) hβ_L
  have hβ_LR : max (max βsm βg1) (max βstr βδ) ≤ y.β s := le_trans (le_max_right _ _) hβ_L
  have hβ_R : max (max βdep βbh) (max βB (max βkc (Real.exp 10))) ≤ y.β s :=
    le_trans (le_max_right _ _) hβ
  have hβsc' : βsc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_LL
  have hβS' : βS ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_LL
  have hβD' : βD ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_LL
  have hβF' : βF ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_LL
  have hβsm' : βsm ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_LR
  have hβg1' : βg1 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_LR
  have hβstr' : βstr ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_LR
  have hβδ' : βδ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_LR
  have hβdep' : βdep ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_R
  have hβbh' : βbh ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_R
  have hβB' : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_R
  have hβkc' : βkc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hβ_R)
  have hβe10 : Real.exp 10 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hβ_R)
  -- Setup state at `s`
  set ys := y.state s
  set β := y.β s
  set K := y.K s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  set q := ys.q
  set Θ := ys.Theta ρ
  set lam := ys.lam ρ
  set Δ := deltaScale M₀ ρ a β
  set δ := Nδ.eval a * Δ
  set ζ := cutPoint (-Kc) P
  set bh := cutPoint Kh P
  have hgs := hH1 s hs
  have hKmem : K ∈ Icc (Kminus / 2) Kplus := ⟨hgs.1, hgs.2.1⟩
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe10
  have hKpos : 0 < K := by linarith only [hKm, hKmem.1]
  have hsc := hS ν hν β hβS'
  have hd := hD ν hν β hβD'
  have hFu := hF ν hν β hβF'
  have hBbig := hB ν hν β hβB' K hKmem
  have hprof_sm := (hsm ν hν β hβsm').2
  have ha0 : 0 < a := by linarith only [hsc.1]
  have ha1 : 1 ≤ a := by linarith only [hsc.1]
  have hPpos : 0 < P := by linarith only [hβpos, hsc.2.2.2.2.2.1]
  have hP1 : 1 ≤ P := by linarith only [hsc.2.2.2.2.2.1, hβS, hβS']
  have hqpos : 0 < q := div_pos hβpos hKpos
  have hΘpos : 0 < Θ := Theta_pos_of_pos hρ hβpos hKpos
  have hBpos : 0 < B := B_pos_of_pos hρ hβpos hKpos
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hqΘ : q * Θ = (ρ : ℝ) * B := q_mul_Theta_eq hρ hβpos hKpos
  have hh_bd : |y.h s| ≤ Ng.eval a * Δ := by
    have hsum_bd : |ys.b| + |y.h s| + |y.cVelWithin ν s₀ s₁ s| ≤ Ng.eval a * Δ := hgs.2.2.2.2
    linarith only [hsum_bd, abs_nonneg ys.b, abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
  have hh_le1 : |y.h s| ≤ 1 := by
    have h1 : Ng.eval a * Δ = (Ng.mul M₀).eval a * β ^ (-(pExp ρ - 1)) := by
      unfold Δ deltaScale
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    exact hh_bd.trans (by rw [h1]; exact hg1 ν hν β hβg1')
  have hscal := hsc_main ys hβsc' hKmem.1 hKmem.2 hh_bd
  have hyh_hi : ∀ x ≥ 0, ys.yh ν x ≤ 16 := fun x hx => by
    have hsup := le_csSup hd.1 ⟨x, hx, rfl⟩
    have hW := (abs_le.mp hd.2.2.2.1).2
    change profW ν β x - (calW β + 2 * y.h s) ≤ 16
    linarith only [hsup, hW, (abs_le.mp hh_le1).1]
  have hB16 : 16 ≤ B := by
    have := hBbig.1
    have h1 : (20 : ℝ) ≤ max 20 (2 * |Real.log (2 * R)| + 8) := le_max_left _ _
    change 1 * β + max 20 (2 * |Real.log (2 * R)| + 8) ≤ B at this
    linarith
  -- `ζ ≤ 1`, `bh ∈ [1/2, 2]`, `lam * bh ≤ 4 R`
  have hζ_le1 : ζ ≤ 1 := by
    unfold ζ cutPoint
    have hlogP : (|innerC0| + 1) / Kc ≤ Real.log P := by
      have h1 : (|innerC0| + 1) / Kc ≤ Real.log β := by
        rw [← Real.log_exp ((|innerC0| + 1) / Kc)]
        exact Real.log_le_log (Real.exp_pos _) hβkc'
      exact h1.trans (Real.log_le_log hβpos hsc.2.2.2.2.2.1)
    have hnum : -Kc * Real.log P - innerC0 ≤ 0 := by
      have h1 := (div_le_iff₀ hKc).mp hlogP
      linarith [neg_abs_le innerC0]
    have hdiv : (-Kc * Real.log P - innerC0) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hPpos.le
    linarith
  have hbh_bounds : 1 / 2 ≤ bh ∧ bh ≤ 2 := by
    have hlogP_le : Real.log P ≤ 3 * a := by
      have h1 := Real.log_le_log hPpos hsc.2.2.2.2.1
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
      linarith [hsc.2.1]
    have hq_le : |Kh * Real.log P - innerC0| / P ≤ 1 / 2 := by
      have h1 := hbh ν hν β hβbh'
      have h1' : (|innerC0| + 1 + 3 * Kh * a) / β ≤ 1 / 2 := by
        simpa [Qbh, PosPoly.eval_linear, Real.rpow_neg_one, div_eq_mul_inv] using h1
      have hnum : |Kh * Real.log P - innerC0| ≤ |innerC0| + 1 + 3 * Kh * a := by
        have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
        calc |Kh * Real.log P - innerC0|
            ≤ |Kh * Real.log P| + |innerC0| := abs_sub _ _
          _ = Kh * Real.log P + |innerC0| := by rw [abs_of_nonneg (mul_nonneg hKh.le hlogP0)]
          _ ≤ 3 * Kh * a + |innerC0| := by nlinarith
          _ ≤ |innerC0| + 1 + 3 * Kh * a := by linarith
      calc |Kh * Real.log P - innerC0| / P
          ≤ (|innerC0| + 1 + 3 * Kh * a) / P := div_le_div_of_nonneg_right hnum hPpos.le
        _ ≤ (|innerC0| + 1 + 3 * Kh * a) / β :=
            div_le_div_of_nonneg_left (by positivity) hβpos hsc.2.2.2.2.2.1
        _ ≤ 1 / 2 := h1'
    have habs : |(Kh * Real.log P - innerC0) / P| ≤ 1 / 2 := by rwa [abs_div, abs_of_pos hPpos]
    unfold bh cutPoint
    have hlo := (abs_le.mp habs).1
    have hhi := (abs_le.mp habs).2
    constructor <;> linarith only [hlo, hhi]
  have hbh_pos : 0 < bh := by linarith [hbh_bounds.1]
  have hlam_bh_le : lam * bh ≤ 4 * R := by
    have hW_B : calW β + (2 * |Real.log (2 * R)| + 8) ≤ B := by
      have := hBbig.2.2.1
      have hle : 2 * |Real.log (2 * R)| + 8 ≤ max 20 (2 * |Real.log (2 * R)| + 8) := le_max_right _ _
      change calW β + max 20 (2 * |Real.log (2 * R)| + 8) ≤ B at this
      linarith
    have harg : (calW β - B) / 2 + y.h s ≤ Real.log (2 * R) := by
      have := neg_abs_le (Real.log (2 * R))
      linarith [(abs_le.mp hh_le1).2]
    have hlam_le : lam ≤ 2 * R := by
      calc lam = Real.exp ((calW β - B) / 2 + y.h s) := rfl
        _ ≤ Real.exp (Real.log (2 * R)) := Real.exp_le_exp.mpr harg
        _ = 2 * R := Real.exp_log (by positivity)
    nlinarith only [hbh_bounds.2, hlam_le, hlam_pos, hR]
  -- (A) Physical temperature cap: `0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ 2 * Θ`
  obtain ⟨hCold, hStrip, hHot⟩ := hReg s hs
  have hT_cap : ∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * Θ := by
    have hT_nonneg_X : ∀ X : ℝ, 0 ≤ T (y.τ s) X := fun X => hctx.nonneg_T (y.τ s) (hctx.τ_mem s hs) X
    have hT_le_of_nonneg : ∀ X ≥ 0, T (y.τ s) X ≤ 2 * Θ := by
      intro X hX
      set x := X / lam
      have hx0 : 0 ≤ x := div_nonneg hX hlam_pos.le
      have hX_eq : lam * x = X := mul_div_cancel₀ X hlam_pos.ne'
      have hT_of_v : T (y.τ s) X = Θ + (ys.yh ν x + ys.rawZv ν ρ T x) / q := by
        unfold ChartState.rawZv ChartState.yh
        change T (y.τ s) X = Θ + ((profW ν β x - ys.Wh) + (q * (T (y.τ s) (lam * x) - Θ) - profW ν β x + ys.Wh)) / q
        rw [hX_eq]
        field_simp [hqpos.ne']
        ring
      by_cases hx1 : x ≤ ζ
      · -- Cold region `[0, ζ]`
        have hv_bd : |ys.rawZv ν ρ T x| ≤ Ndep.eval a * Δ * (1 + refDepth ν β x) :=
          hCold x ⟨hx0, hx1⟩
        have hd_le : refDepth ν β x ≤ P + 20 := hd.2.2.2.2.1 x ⟨hx0, hx1.trans hζ_le1⟩
        have hv_le_B : ys.rawZv ν ρ T x ≤ B := by
          have hP_hi : P ≤ 2 * β * a := hsc.2.2.2.2.1
          have h1d : 1 + refDepth ν β x ≤ (21 + 2 * a) * β := by
            have hβ1 : 1 ≤ β := by linarith only [hβS, hβS']
            nlinarith only [hd_le, hP_hi, hβ1]
          have hB_lo : cBlo * β ^ pExp ρ ≤ B := by
            have hb := (chartB_bounds hρ hKm hKmem.1 hKmem.2 hβpos).1
            have hdiv : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cBlo * β ^ pExp ρ := by
              rw [div_rpow hβpos.le (mul_pos hρ0 hKp0).le, hcBlo_def, Real.rpow_neg (mul_pos hρ0 hKp0).le]
              ring
            change cBlo * β ^ pExp ρ ≤ chartB ρ β K
            linarith only [hb, hdiv]
          have hQ_le : Qdep.eval a * β ^ (-(2 * (pExp ρ - 1))) ≤ cBlo := hdep ν hν β hβdep'
          have hQ_eval : Qdep.eval a = Ndep.eval a * M₀.eval a * (21 + 2 * a) := by
            simp [Qdep, PosPoly.eval_mul, PosPoly.eval_linear]
          have hpow : β ^ (1 - pExp ρ) * β = β ^ (-(2 * (pExp ρ - 1))) * β ^ pExp ρ := by
            rw [← Real.rpow_add_one hβpos.ne', ← Real.rpow_add hβpos]
            congr 1; ring
          have hΔ_nn : 0 ≤ Ndep.eval a * Δ :=
            mul_nonneg (Ndep.eval_nonneg ha0.le) (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβpos.le _))
          calc ys.rawZv ν ρ T x ≤ |ys.rawZv ν ρ T x| := le_abs_self _
            _ ≤ Ndep.eval a * Δ * (1 + refDepth ν β x) := hv_bd
            _ ≤ Ndep.eval a * Δ * ((21 + 2 * a) * β) := mul_le_mul_of_nonneg_left h1d hΔ_nn
            _ = Qdep.eval a * (β ^ (1 - pExp ρ) * β) := by rw [hQ_eval]; unfold Δ deltaScale; ring
            _ = (Qdep.eval a * β ^ (-(2 * (pExp ρ - 1)))) * β ^ pExp ρ := by rw [hpow]; ring
            _ ≤ cBlo * β ^ pExp ρ := mul_le_mul_of_nonneg_right hQ_le (Real.rpow_pos_of_pos hβpos _).le
            _ ≤ B := hB_lo
        rw [hT_of_v]
        have hsum : ys.yh ν x + ys.rawZv ν ρ T x ≤ q * Θ := by
          rw [hqΘ]; have h1 := hyh_hi x hx0; nlinarith only [h1, hB16, hv_le_B, hρ2]
        have hdiv : (ys.yh ν x + ys.rawZv ν ρ T x) / q ≤ Θ := (div_le_iff₀ hqpos).mpr (by linarith only [hsum])
        linarith only [hdiv]
      · push Not at hx1
        by_cases hx2 : x ≤ bh
        · -- Strip `[ζ, bh]`
          have hv_bd : |ys.rawZv ν ρ T x| ≤ Nstr.eval a * Δ := hStrip x ⟨hx1.le, hx2⟩
          have hv_le1 : ys.rawZv ν ρ T x ≤ 1 := by
            have h1 : Nstr.eval a * Δ = (Nstr.mul M₀).eval a * β ^ (-(pExp ρ - 1)) := by
              unfold Δ deltaScale; rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            exact (le_abs_self _).trans (hv_bd.trans (by rw [h1]; exact hstr ν hν β hβstr'))
          rw [hT_of_v]
          have hsum : ys.yh ν x + ys.rawZv ν ρ T x ≤ q * Θ := by
            rw [hqΘ]; have h1 := hyh_hi x hx0; nlinarith only [h1, hB16, hv_le1, hρ2]
          have hdiv : (ys.yh ν x + ys.rawZv ν ρ T x) / q ≤ Θ := (div_le_iff₀ hqpos).mpr (by linarith only [hsum])
          linarith only [hdiv]
        · push Not at hx2
          -- Hot region `x > bh` (i.e. `X ≥ lam * bh`)
          have hX_ge : lam * bh ≤ X := by
            have := (lt_div_iff₀ hlam_pos).mp hx2
            linarith only [this]
          have hhot_bd := hHot X hX_ge
          dsimp only at hhot_bd
          set z := ell X / lam
          have hz_ge : bh ≤ z := by
            have h1 : ell (lam * bh) = lam * bh := hell.2.1 (lam * bh) ⟨by positivity, hlam_bh_le⟩
            have h2 : ell (lam * bh) ≤ ell X :=
              hotFlattening_monotoneOn_Ici hell (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hX) hX_ge
            unfold z; rw [le_div_iff₀ hlam_pos]; linarith only [h1, h2]
          have hz0 : 0 ≤ z := by linarith only [hbh_pos, hz_ge]
          have h2δ_le1 : 2 * δ ≤ 1 := by
            have h1 : 2 * δ = ((Nδ.mul M₀).smulPos 2 (by norm_num)).eval a * β ^ (-(pExp ρ - 1)) := by
              unfold δ Δ deltaScale
              rw [PosPoly.eval_smulPos, PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            rw [h1]; exact hδ_small ν hν β hβδ'
          have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0.le)
            (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβpos.le _))
          have hVplus_le1 : δ * (2 - √(bh / z)) ≤ 1 := by
            have hsq0 : 0 ≤ √(bh / z) := Real.sqrt_nonneg _
            nlinarith only [h2δ_le1, hδ_nn, hsq0]
          have hsum : ys.yh ν z + δ * (2 - √(bh / z)) ≤ q * Θ := by
            rw [hqΘ]; have h1 := hyh_hi z hz0; nlinarith only [h1, hB16, hVplus_le1, hρ2]
          have hdiv : (ys.yh ν z + δ * (2 - √(bh / z))) / q ≤ Θ := (div_le_iff₀ hqpos).mpr (by linarith only [hsum])
          change T (y.τ s) X ≤ Θ + (ys.yh ν z + δ * (2 - √(bh / z))) / q at hhot_bd
          linarith only [hhot_bd, hdiv]
    intro X
    refine ⟨hT_nonneg_X X, ?_⟩
    rcases le_total 0 X with hX | hX
    · exact hT_le_of_nonneg X hX
    · rw [← hctx.even_T (y.τ s) (hctx.τ_mem s hs) X]
      exact hT_le_of_nonneg (-X) (by linarith)
  refine ⟨hT_cap, fun χs hχs_m hχs_bd hχs_supp => ?_⟩
  -- (B) Reserve bounds for `Uu, Uv`
  set Uu : ℝ → ℝ := fun x => χs x * ys.rawZu ν ρ F x
  set Uv : ℝ → ℝ := fun x => χs x * ys.rawZv ν ρ T x
  have hB_hi : B ≤ cBK * P ^ pExp ρ := by
    have h1 := (chartB_bounds hρ hKm hKmem.1 hKmem.2 hβpos).2
    have hdiv : (β / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ = cBK * β ^ pExp ρ := by
      rw [div_rpow hβpos.le (by positivity), hcBK_def, Real.rpow_neg (by positivity)]; ring
    have hβP : β ^ pExp ρ ≤ P ^ pExp ρ := Real.rpow_le_rpow hβpos.le hsc.2.2.2.2.2.1 (by linarith only [hp1])
    change chartB ρ β K ≤ cBK * P ^ pExp ρ
    nlinarith only [h1, hdiv, hβP, hcBK_pos]
  have hβ_le_Pp : β ≤ P ^ pExp ρ := by
    have h1 : P ≤ P ^ pExp ρ := by
      calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
        _ ≤ P ^ pExp ρ := Real.rpow_le_rpow_of_exponent_le hP1 hp1.le
    linarith only [h1, hsc.2.2.2.2.2.1]
  have hpt_env : ∀ x ≥ 0, |Uu x| + |Uv x| ≤ C₀ * P ^ pExp ρ * (1 + x) := by
    intro x hx
    by_cases hxC : Ccut * ys.Xi ρ R < x
    · have h0 : χs x = 0 := hχs_supp x hxC
      simp only [Uu, Uv, h0, zero_mul, abs_zero, add_zero]
      positivity
    · push Not at hxC
      have hχb := hχs_bd x
      -- Bound `|rawZu x|`
      have hZu_bd : |ys.rawZu ν ρ F x| ≤ (2 * Fstar / Kminus + 2) * P ^ pExp ρ * (1 + x) := by
        have hF0 : 0 ≤ F (y.τ s) (lam * x) := hctx.nonneg_F (y.τ s) (hctx.τ_mem s hs) (lam * x)
        have hFhi : F (y.τ s) (lam * x) ≤ Fstar := hFcap s hs (lam * x)
        have hq_hi : q ≤ 2 * β / Kminus := by
          change β / K ≤ 2 * β / Kminus
          have h1 : β / K ≤ β / (Kminus / 2) := div_le_div_of_nonneg_left hβpos.le (by linarith only [hKm]) hKmem.1
          linarith only [h1, show β / (Kminus / 2) = 2 * β / Kminus by ring]
        have hqνF : q * ν * F (y.τ s) (lam * x) ≤ (2 * Fstar / Kminus) * β := by
          have h1 : q * ν ≤ 2 * β / Kminus := by nlinarith only [hq_hi, hqpos, hν2]
          have h2 : q * ν * F (y.τ s) (lam * x) ≤ (2 * β / Kminus) * Fstar :=
            mul_le_mul h1 hFhi hF0 (by positivity)
          linarith only [h2, show (2 * β / Kminus) * Fstar = (2 * Fstar / Kminus) * β by ring]
        have hf_bd : profF ν β x ≤ 2 * β * (1 + x) := by
          have h1 := (hFu.1 x hx).2
          have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
            calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
              _ = 1 + x := Real.rpow_one _
          nlinarith only [h1, h2, hβpos]
        have hqνF_nn : 0 ≤ q * ν * F (y.τ s) (lam * x) := mul_nonneg (mul_nonneg hqpos.le (by linarith only [hν1])) hF0
        have hf_nn : 0 ≤ profF ν β x := (hFu.1 x hx).1.le
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        unfold ChartState.rawZu
        calc |q * ν * F (y.τ s) (lam * x) - profF ν β x|
            ≤ |q * ν * F (y.τ s) (lam * x)| + |profF ν β x| := abs_sub _ _
          _ = q * ν * F (y.τ s) (lam * x) + profF ν β x := by
              rw [abs_of_nonneg hqνF_nn, abs_of_nonneg hf_nn]
          _ ≤ (2 * Fstar / Kminus) * β * (1 + x) + 2 * β * (1 + x) := by
              have h1 : (2 * Fstar / Kminus) * β ≤ (2 * Fstar / Kminus) * β * (1 + x) :=
                le_mul_of_one_le_right (by positivity) h1x
              linarith only [hqνF, hf_bd, h1]
          _ = (2 * Fstar / Kminus + 2) * β * (1 + x) := by ring
          _ ≤ (2 * Fstar / Kminus + 2) * P ^ pExp ρ * (1 + x) := by
              have hcoef : 0 ≤ (2 * Fstar / Kminus + 2) := by positivity
              have h1 : (2 * Fstar / Kminus + 2) * β ≤ (2 * Fstar / Kminus + 2) * P ^ pExp ρ :=
                mul_le_mul_of_nonneg_left hβ_le_Pp hcoef
              exact mul_le_mul_of_nonneg_right h1 (by linarith only [hx])
      -- Bound `|rawZv x|`
      have hZv_bd : |ys.rawZv ν ρ T x| ≤ ((ρ : ℝ) + 1) * cBK * P ^ pExp ρ * (1 + x) := by
        have hT := hT_cap (lam * x)
        have hT_diff : |T (y.τ s) (lam * x) - Θ| ≤ Θ := by
          rw [abs_le]; constructor <;> linarith only [hT.1, hT.2]
        have hyh_abs : |ys.yh ν x| ≤ B := by
          rw [abs_le]
          exact ⟨hscal.1 x ⟨hx, hxC⟩, (hyh_hi x hx).trans hB16⟩
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have hZv_eq : ys.rawZv ν ρ T x = q * (T (y.τ s) (lam * x) - Θ) - ys.yh ν x := by
          change q * (T (y.τ s) (lam * x) - Θ) - profW ν β x + ys.Wh =
            q * (T (y.τ s) (lam * x) - Θ) - (profW ν β x - ys.Wh)
          ring
        rw [hZv_eq]
        calc |q * (T (y.τ s) (lam * x) - Θ) - ys.yh ν x|
            ≤ |q * (T (y.τ s) (lam * x) - Θ)| + |ys.yh ν x| := abs_sub _ _
          _ = q * |T (y.τ s) (lam * x) - Θ| + |ys.yh ν x| := by rw [abs_mul, abs_of_pos hqpos]
          _ ≤ q * Θ + B := by nlinarith only [hqpos, hT_diff, hyh_abs]
          _ = ((ρ : ℝ) + 1) * B := by rw [hqΘ]; ring
          _ ≤ ((ρ : ℝ) + 1) * (cBK * P ^ pExp ρ) := by nlinarith only [hρ0, hB_hi]
          _ ≤ ((ρ : ℝ) + 1) * cBK * P ^ pExp ρ * (1 + x) := by
              have hnn : 0 ≤ ((ρ : ℝ) + 1) * cBK * P ^ pExp ρ := by positivity
              have heq : ((ρ : ℝ) + 1) * (cBK * P ^ pExp ρ) = ((ρ : ℝ) + 1) * cBK * P ^ pExp ρ := by ring
              rw [heq]; exact le_mul_of_one_le_right hnn h1x
      calc |Uu x| + |Uv x|
          = χs x * (|ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x|) := by
            simp only [Uu, Uv, abs_mul, abs_of_nonneg hχb.1]; ring
        _ ≤ 1 * (|ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x|) :=
            mul_le_mul_of_nonneg_right hχb.2 (by positivity)
        _ ≤ C₀ * P ^ pExp ρ * (1 + x) := by rw [one_mul, hC₀_def]; linarith only [hZu_bd, hZv_bd]
  -- Measurability of `Uu, Uv` from `ChartCtx.sol.cont_F/cont_T` and smoothness of `profF/profW`
  have hF_cont : Continuous (fun x => F (y.τ s) (lam * x)) := by
    have hmap : Continuous (fun x : ℝ => (y.τ s, lam * x)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    have hsub : ∀ x : ℝ, (y.τ s, lam * x) ∈ Ico 0 τmax ×ˢ (univ : Set ℝ) := fun x =>
      ⟨hctx.τ_mem s hs, mem_univ _⟩
    exact hctx.sol.cont_F.comp_continuous hmap hsub
  have hT_cont : Continuous (fun x => T (y.τ s) (lam * x)) := by
    have hmap : Continuous (fun x : ℝ => (y.τ s, lam * x)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    have hsub : ∀ x : ℝ, (y.τ s, lam * x) ∈ Ico 0 τmax ×ˢ (univ : Set ℝ) := fun x =>
      ⟨hctx.τ_mem s hs, mem_univ _⟩
    exact hctx.sol.cont_T.comp_continuous hmap hsub
  have hUu_meas : Measurable Uu := by
    have hZu_cont : Continuous (ys.rawZu ν ρ F) :=
      ((continuous_const.mul hF_cont).sub hprof_sm.1.continuous)
    exact hχs_m.mul hZu_cont.measurable
  have hUv_meas : Measurable Uv := by
    have hZv_cont : Continuous (ys.rawZv ν ρ T) :=
      (((continuous_const.mul (hT_cont.sub continuous_const)).sub hprof_sm.2.continuous).add continuous_const)
    exact hχs_m.mul hZv_cont.measurable
  -- Apply `GaussianReserve.physical_reserve_norm` with `m = 1`
  have hsq_env : ∀ x, 0 ≤ x → √(Uu x ^ 2 + Uv x ^ 2) ≤ C₀ * P ^ pExp ρ * (1 + x) ^ (1 : ℝ) := by
    intro x hx
    rw [Real.rpow_one]
    have hle : √(Uu x ^ 2 + Uv x ^ 2) ≤ |Uu x| + |Uv x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [sq_abs (Uu x), sq_abs (Uv x), abs_nonneg (Uu x), abs_nonneg (Uv x)]
    exact hle.trans (hpt_env x hx)
  obtain ⟨hInt_sum, hNorm_sum⟩ := hphys_norm ha1 hPpos hUu_meas hUv_meas hsq_env
  have hInt_sum' : IntegrableOn (fun x => (Uu x ^ 2 + Uv x ^ 2) * gwHalf a x) (Ioi 0) := by
    simpa only [gwHalf_eq_gw_half] using hInt_sum
  have hgwHalf_meas : Measurable (gwHalf a) := by
    have : gwHalf a = gw (a / 2) := funext (gwHalf_eq_gw_half a)
    rw [this]; exact (continuous_gw (a / 2)).measurable
  have hIu : IntegrableOn (fun x => Uu x ^ 2 * gwHalf a x) (Ioi 0) := by
    refine Integrable.mono' hInt_sum' (by fun_prop) (ae_of_all _ fun x => ?_)
    have hgw_pos : 0 < gwHalf a x := by rw [gwHalf_eq_gw_half]; exact gw_pos _ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgw_pos.le)]
    nlinarith only [sq_nonneg (Uv x), hgw_pos]
  have hIv : IntegrableOn (fun x => Uv x ^ 2 * gwHalf a x) (Ioi 0) := by
    refine Integrable.mono' hInt_sum' (by fun_prop) (ae_of_all _ fun x => ?_)
    have hgw_pos : 0 < gwHalf a x := by rw [gwHalf_eq_gw_half]; exact gw_pos _ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgw_pos.le)]
    nlinarith only [sq_nonneg (Uu x), hgw_pos]
  have hnorm_eq : √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) =
      √(∫ x in Ioi 0, (Uu x ^ 2 + Uv x ^ 2) * gw (a / 2) x) := by
    unfold xTildeNorm
    have hnnU : 0 ≤ ∫ x in Ioi 0, Uu x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (sq_nonneg _) (by rw [gwHalf_eq_gw_half]; exact (gw_pos _ _).le)
    have hnnV : 0 ≤ ∫ x in Ioi 0, Uv x ^ 2 * gwHalf a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (sq_nonneg _) (by rw [gwHalf_eq_gw_half]; exact (gw_pos _ _).le)
    rw [Real.sq_sqrt hnnU, Real.sq_sqrt hnnV, ← integral_add hIu hIv]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [gwHalf_eq_gw_half]; ring
  have hNeval : N.eval a = max C₀ (C₁ * C₀ * max 1 (M₀.coeff 0)⁻¹ + 1) := by
    simp [N, PosPoly.eval_const]
  have hC0_le_N : C₀ ≤ N.eval a := by rw [hNeval]; exact le_max_left _ _
  have hC1_le_N : C₁ * C₀ ≤ N.eval a := by
    rw [hNeval]
    have h1 : C₁ * C₀ ≤ C₁ * C₀ * max 1 (M₀.coeff 0)⁻¹ + 1 := by
      have hle : (1 : ℝ) ≤ max 1 (M₀.coeff 0)⁻¹ := le_max_left _ _
      nlinarith only [hle, mul_nonneg hC₁ hC₀_pos.le]
    exact h1.trans (le_max_right _ _)
  have hC1M_le_N : C₁ * C₀ * (M₀.coeff 0)⁻¹ ≤ N.eval a := by
    rw [hNeval]
    have h1 : C₁ * C₀ * (M₀.coeff 0)⁻¹ ≤ C₁ * C₀ * max 1 (M₀.coeff 0)⁻¹ + 1 := by
      have hle : (M₀.coeff 0)⁻¹ ≤ max 1 (M₀.coeff 0)⁻¹ := le_max_right _ _
      nlinarith only [hle, mul_nonneg hC₁ hC₀_pos.le]
    exact h1.trans (le_max_right _ _)
  have hBound1 : ∀ x ≥ 0, |Uu x| + |Uv x| ≤ N.eval a * P ^ pExp ρ * (1 + x) := fun x hx =>
    (hpt_env x hx).trans (by
      have hnn : 0 ≤ P ^ pExp ρ * (1 + x) := by positivity
      calc C₀ * P ^ pExp ρ * (1 + x) = C₀ * (P ^ pExp ρ * (1 + x)) := by ring
        _ ≤ N.eval a * (P ^ pExp ρ * (1 + x)) := mul_le_mul_of_nonneg_right hC0_le_N hnn
        _ = N.eval a * P ^ pExp ρ * (1 + x) := by ring)
  have hBound2 : √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) ≤ N.eval a * P ^ pExp ρ := by
    rw [hnorm_eq]
    exact hNorm_sum.trans (mul_le_mul_of_nonneg_right hC1_le_N (Real.rpow_pos_of_pos hPpos _).le)
  have hBound3 : P ^ (-H) * √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) ≤ N.eval a * Δ := by
    rw [hnorm_eq]
    have hpow1 : P ^ (-H) * P ^ pExp ρ ≤ P ^ (1 - pExp ρ) :=
      reserve_power hP1 (by linarith)
    have hpow2 : P ^ (1 - pExp ρ) ≤ β ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_nonpos hβpos hsc.2.2.2.2.2.1 (by linarith)
    have hpow3 : β ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ := by
      unfold Δ deltaScale
      have hM : M₀.coeff 0 ≤ M₀.eval a := M₀.eval_ge_const ha0.le
      have h1 : 1 ≤ (M₀.coeff 0)⁻¹ * M₀.eval a := by
        rw [inv_mul_eq_div, one_le_div M₀.pos_zero]; exact hM
      calc β ^ (1 - pExp ρ) = 1 * β ^ (1 - pExp ρ) := (one_mul _).symm
        _ ≤ ((M₀.coeff 0)⁻¹ * M₀.eval a) * β ^ (1 - pExp ρ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le _)
        _ = (M₀.coeff 0)⁻¹ * (M₀.eval a * β ^ (1 - pExp ρ)) := by ring
    have hΔ_nn : 0 ≤ Δ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβpos.le _)
    calc P ^ (-H) * √(∫ x in Ioi 0, (Uu x ^ 2 + Uv x ^ 2) * gw (a / 2) x)
        ≤ P ^ (-H) * (C₁ * C₀ * P ^ pExp ρ) :=
          mul_le_mul_of_nonneg_left hNorm_sum (Real.rpow_pos_of_pos hPpos _).le
      _ = C₁ * C₀ * (P ^ (-H) * P ^ pExp ρ) := by ring
      _ ≤ C₁ * C₀ * P ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ C₁ * C₀ * β ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ ≤ C₁ * C₀ * ((M₀.coeff 0)⁻¹ * Δ) := mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = (C₁ * C₀ * (M₀.coeff 0)⁻¹) * Δ := by ring
      _ ≤ N.eval a * Δ := mul_le_mul_of_nonneg_right hC1M_le_N hΔ_nn
  exact ⟨hBound1, hIu, hIv, hBound2, hBound3⟩

end ThermoBlowup.Dyn.V

