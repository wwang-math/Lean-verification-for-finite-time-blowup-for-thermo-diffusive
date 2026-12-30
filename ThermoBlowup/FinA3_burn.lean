/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 3_burn): Coarse Burning Density `xNorm` Bound (`burnDensity_xNorm_coarse`)

Namespace: `ThermoBlowup.Dyn.Final.A`

Standalone low-import re-export of `DynVIIA8`'s private `burnDensity_xNorm_coarse` so that
peak RSS stays well below 5.5 GiB.
-/
import ThermoBlowup.DynVIIA8

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA

private lemma lawQB_le_sq_div {ρ : ℕ} {B z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B)
    (hz : |z| / B ≤ 1) : lawQB ρ B z ≤ (2 : ℝ) ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  set t : ℝ := z / ((ρ : ℝ) * B)
  have ht1 : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (mul_pos hρ0 hB)]
    have h1 : |z| / ((ρ : ℝ) * B) ≤ |z| / B := by
      have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
      exact div_le_div_of_nonneg_left (abs_nonneg z) hB (by nlinarith only [hρ1, hB])
    exact h1.trans hz
  have hbinom : (1 + t) ^ ρ - 1 - (ρ : ℝ) * t ≤ (2 : ℝ) ^ ρ * t ^ 2 := by
    set S2 : Finset ℕ := (Finset.range (ρ + 1)).filter (fun m => 2 ≤ m)
    have hsum : (1 + t) ^ ρ - 1 - (ρ : ℝ) * t =
        ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ) := by
      have h01 : Finset.range (ρ + 1) = {0, 1} ∪ S2 := by
        ext m; dsimp only [S2]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) S2 := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        dsimp only [S2] at hm2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        simp only [Finset.mem_filter] at hm2; omega
      have hpow : (1 + t) ^ ρ = 1 + (ρ : ℝ) * t + ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ) := by
        have hcomm : (1 + t) ^ ρ = (t + 1) ^ ρ := by ring
        rw [hcomm, add_pow, h01, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
        simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one]
        ring
      linarith only [hpow]
    rw [hsum]
    calc ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ)
        ≤ ∑ m ∈ S2, t ^ 2 * (ρ.choose m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have htm : t ^ m ≤ t ^ 2 := by
            have habs : |t ^ m| ≤ |t| ^ 2 := by
              rw [abs_pow]
              exact pow_le_pow_of_le_one (abs_nonneg t) ht1 hm2
            rw [sq_abs] at habs
            exact (le_abs_self _).trans habs
          exact mul_le_mul_of_nonneg_right htm (Nat.cast_nonneg _)
      _ = t ^ 2 * ∑ m ∈ S2, (ρ.choose m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ t ^ 2 * ∑ m ∈ Finset.range (ρ + 1), (ρ.choose m : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _) (sq_nonneg t)
      _ = (2 : ℝ) ^ ρ * t ^ 2 := by
          have h2 : ∑ m ∈ Finset.range (ρ + 1), (ρ.choose m : ℝ) = (2 : ℝ) ^ ρ := by
            exact_mod_cast Nat.sum_range_choose ρ
          rw [h2, mul_comm]
  have heq : lawQB ρ B z = B * ((1 + t) ^ ρ - 1 - (ρ : ℝ) * t) := by
    unfold lawQB; dsimp only [t]; field_simp [hρ0.ne', hB.ne']
  rw [heq]
  have ht2 : t ^ 2 ≤ z ^ 2 / B ^ 2 := by
    dsimp only [t]; rw [div_pow, mul_pow]
    have hρ2 : (1 : ℝ) ≤ (ρ : ℝ) ^ 2 := by
      have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
      nlinarith only [hρR1]
    exact div_le_div_of_nonneg_left (sq_nonneg z) (sq_pos_of_pos hB) (by nlinarith only [hρ2, sq_pos_of_pos hB])
  calc B * ((1 + t) ^ ρ - 1 - (ρ : ℝ) * t)
      ≤ B * ((2 : ℝ) ^ ρ * t ^ 2) := mul_le_mul_of_nonneg_left hbinom hB.le
    _ ≤ B * ((2 : ℝ) ^ ρ * (z ^ 2 / B ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 (by positivity)) hB.le
    _ = (2 : ℝ) ^ ρ * z ^ 2 / B := by field_simp [hB.ne']

private lemma exists_Q2_poly (ρ : ℕ) (Cstrip : ℝ) (hCs : 0 < Cstrip) (Nn : PosPoly) :
    ∃ Q2 : PosPoly, ∀ a : ℝ,
      Q2.eval a = 2 ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) := by
  refine ⟨(PosPoly.const (2 ^ ρ * 32 * (Cstrip + 1) ^ 2) (by positivity)).mul
    (((Nn.add (PosPoly.const 1 one_pos)).pow 2).mul
      ((Nn.add (PosPoly.const 2 two_pos)).mul (posOneAdd.pow 2))), fun a => ?_⟩
  simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add, eval_posOneAdd]
  ring

private lemma exists_Nburn_poly (Kbig : ℝ) (hK : 0 < Kbig) (Nn : PosPoly) :
    ∃ Nburn : PosPoly, ∀ a : ℝ,
      Nburn.eval a = 10 ^ 5 * Kbig ^ 2 * ((a + 1) ^ 4 * (Nn.eval a + 4) ^ 5) := by
  refine ⟨(PosPoly.const (10 ^ 5 * Kbig ^ 2) (by positivity)).mul
    ((posOneAdd.pow 4).mul ((Nn.add (PosPoly.const 4 (by norm_num))).pow 5)), fun a => ?_⟩
  simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add, eval_posOneAdd]
  ring

set_option maxHeartbeats 400000 in
private lemma burnDensity_poly_dom {C_st C_qb Cstar a n M_R2 : ℝ}
    (hC_st : 0 < C_st) (hC_qb : 0 < C_qb) (hCstar : 0 < Cstar)
    (ha1 : 1 ≤ a) (hn : 0 ≤ n) (hM0 : 0 < M_R2)
    (hM : M_R2 ≤ 100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) :
    (3000 * a ^ 2) ^ 2 + C_st * a * (n + 4) * M_R2 ^ 2 +
      384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤
      (10 ^ 5 * (C_st + C_qb + Cstar + 10) ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5)) ^ 2 := by
  set K := C_st + C_qb + Cstar + 10
  set N := 10 ^ 5 * K ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5)
  have ha0 : 0 < a := by linarith only [ha1]
  have hK10 : 10 ≤ K := by dsimp only [K]; linarith only [hC_st, hC_qb, hCstar]
  have hK1 : 1 ≤ K := by linarith only [hK10]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hA0 : 0 ≤ a + 1 := by linarith only [ha1]
  have hN0 : 0 ≤ n + 4 := by linarith only [hn]
  have h1 : 3000 * a ^ 2 ≤ N / 3 := by
    have hA : a ^ 2 ≤ (a + 1) ^ 4 := by nlinarith only [ha1]
    have hB : (1 : ℝ) ≤ (n + 4) ^ 5 := one_le_pow₀ (by linarith only [hn])
    have hC : (10 : ℝ) ≤ K ^ 2 := by nlinarith only [hK10]
    have hprod : 10 ^ 5 * 10 * (a ^ 2 * 1) ≤ N := by
      dsimp only [N]; gcongr
    rw [mul_one] at hprod
    linarith only [hprod, sq_nonneg a]
  have h2 : C_st * a * (n + 4) * M_R2 ^ 2 ≤ (N / 3) ^ 2 := by
    have hC : C_st * a * (n + 4) ≤ K * (a + 1) * (n + 4) := by
      have h1' : C_st ≤ K := by dsimp only [K]; linarith only [hC_qb, hCstar]
      have h2' : a ≤ a + 1 := by linarith only []
      gcongr
    have hCq : C_qb + 1 ≤ K := by dsimp only [K]; linarith only [hC_st, hCstar]
    have hsub : K * (a + 1) * (n + 4) * (100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) ^ 2 ≤
        10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 := by
      have halg1 : ∀ X Y Z W : ℝ, X * Y * Z * (100 * W * Y ^ 2 * Z ^ 4) ^ 2 =
          10 ^ 4 * X * Y ^ 5 * Z ^ 9 * W ^ 2 := fun X Y Z W => by ring
      have halg2 : ∀ X Y Z : ℝ, 10 ^ 4 * X * Y ^ 5 * Z ^ 9 * X ^ 2 =
          10 ^ 4 * X ^ 3 * Y ^ 5 * Z ^ 9 := fun X Y Z => by ring
      calc K * (a + 1) * (n + 4) * (100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) ^ 2
          = 10 ^ 4 * K * (a + 1) ^ 5 * (n + 4) ^ 9 * (C_qb + 1) ^ 2 := halg1 K (a + 1) (n + 4) (C_qb + 1)
        _ ≤ 10 ^ 4 * K * (a + 1) ^ 5 * (n + 4) ^ 9 * K ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hC_qb]) hCq 2)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg hA0 5)) (pow_nonneg hN0 9))
        _ = 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 := halg2 K (a + 1) (n + 4)
    have hsub2 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 ≤ (N / 3) ^ 2 := by
      have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
      have hA58 : (a + 1) ^ 5 ≤ (a + 1) ^ 8 := pow_le_pow_right₀ (by linarith only [ha1]) (by norm_num)
      have hN910 : (n + 4) ^ 9 ≤ (n + 4) ^ 10 := pow_le_pow_right₀ (by linarith only [hn]) (by norm_num)
      have hnum : (10 : ℝ) ^ 4 ≤ (10 ^ 5 / 3) ^ 2 := by norm_num
      have hnum0 : (0 : ℝ) ≤ (10 ^ 5 / 3) ^ 2 := sq_nonneg _
      have hm1 : 10 ^ 4 * K ^ 3 ≤ (10 ^ 5 / 3) ^ 2 * K ^ 4 := mul_le_mul hnum hK34 (pow_nonneg hK0 3) hnum0
      have hm2 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 ≤ (10 ^ 5 / 3) ^ 2 * K ^ 4 * (a + 1) ^ 8 :=
        mul_le_mul hm1 hA58 (pow_nonneg hA0 5) (mul_nonneg hnum0 (pow_nonneg hK0 4))
      have hm3 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 ≤
          (10 ^ 5 / 3) ^ 2 * K ^ 4 * (a + 1) ^ 8 * (n + 4) ^ 10 :=
        mul_le_mul hm2 hN910 (pow_nonneg hN0 9)
          (mul_nonneg (mul_nonneg hnum0 (pow_nonneg hK0 4)) (pow_nonneg hA0 8))
      have halg3 : ∀ X Y Z : ℝ, (10 ^ 5 / 3) ^ 2 * X ^ 4 * Y ^ 8 * Z ^ 10 =
          (10 ^ 5 * X ^ 2 * (Y ^ 4 * Z ^ 5) / 3) ^ 2 := fun X Y Z => by ring
      exact hm3.trans_eq (halg3 K (a + 1) (n + 4))
    exact (mul_le_mul hC (pow_le_pow_left₀ hM0.le hM 2) (sq_nonneg _)
      (mul_nonneg (mul_nonneg hK0 hA0) hN0)).trans (hsub.trans hsub2)
  have h3 : 384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤ (N / 3) ^ 2 := by
    have hbase : 20 * (600 * Cstar * a * (n + 4)) ≤ N / 3 := by
      have hA : a ≤ (a + 1) ^ 4 :=
        (by linarith only [ha1] : a ≤ a + 1).trans (le_self_pow₀ (by linarith only [ha1]) (by norm_num))
      have hB : n + 4 ≤ (n + 4) ^ 5 := le_self_pow₀ (by linarith only [hn]) (by norm_num)
      have hC : Cstar ≤ K ^ 2 := (by dsimp only [K]; linarith only [hC_st, hC_qb] : Cstar ≤ K).trans
        (le_self_pow₀ hK1 (by norm_num))
      have hp1 : Cstar * a ≤ K ^ 2 * (a + 1) ^ 4 := mul_le_mul hC hA ha0.le (sq_nonneg K)
      have hp2 : Cstar * a * (n + 4) ≤ K ^ 2 * (a + 1) ^ 4 * (n + 4) ^ 5 :=
        mul_le_mul hp1 hB hN0 (mul_nonneg (sq_nonneg K) (pow_nonneg hA0 4))
      have hpos : 0 ≤ K ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5) :=
        mul_nonneg (sq_nonneg K) (mul_nonneg (pow_nonneg hA0 4) (pow_nonneg hN0 5))
      have h12 := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 12000)
      dsimp only [N]; linarith only [h12, hpos]
    have hsq := pow_le_pow_left₀ (by positivity) hbase 2
    have h384 : 384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤ (20 * (600 * Cstar * a * (n + 4))) ^ 2 := by
      have := sq_nonneg (600 * Cstar * a * (n + 4)); linarith only [this]
    exact h384.trans hsq
  have h1sq := pow_le_pow_left₀ (by positivity) h1 2
  have h39 : ∀ x : ℝ, (x / 3) ^ 2 + (x / 3) ^ 2 + (x / 3) ^ 2 ≤ x ^ 2 := fun x => by
    have hsq := sq_nonneg x
    have heq : (x / 3) ^ 2 + (x / 3) ^ 2 + (x / 3) ^ 2 = x ^ 2 / 3 := by ring
    linarith only [hsq, heq]
  exact (add_le_add (add_le_add h1sq h2) h3).trans (h39 N)

set_option maxHeartbeats 1500000 in
/-- **Coarse `L²(gw)` bound on `burnDensity`** along any `ChartCtx` trajectory satisfying
`(H1)` and `(H2)`: for `s ∈ Ioo s₀ S`, `burnDensity` is `MemLp 2 (ouMeasure a)` and
`xNorm a (burnDensity ...) ≤ Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)`. -/
lemma burnDensity_xNorm_coarse {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) {Cstar S0 Ccap : ℝ}
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (_hCcap : 0 < Ccap) :
    ∃ (Nburn : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ∀ s ∈ Ioo s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          xNorm a (burnDensity ν ρ χ F T ys) ≤
            Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : 1 ≤ ρ := by omega
  have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  have hJf6 : 6 ≤ C.Jf := C.hH.trans C.hJf
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βμ, _, hμ_as⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨βFu, _, hF_up⟩ := Dyn.V.profF_global_upper
  obtain ⟨βD, hβD4, hD⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
  obtain ⟨βAs, hAs_thm⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  set Ccap2 : ℝ := max 2 Ccap
  have hCcap2_ge2 : 2 ≤ Ccap2 := le_max_left _ _
  have hCcap2_pos : 0 < Ccap2 := by linarith only [hCcap2_ge2]
  set Ccap_fac : ℝ := max 1 (2 * Ccap2 ^ (ρ - 1))
  have hCcap_fac_pos : 0 < Ccap_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Cstrip : ℝ := 3 * C.Kc + 26 + |innerC0|
  have hCstrip_pos : 0 < Cstrip := by dsimp only [Cstrip]; linarith only [C.hKc, abs_nonneg innerC0]
  let Q1 : PosPoly := (Nn.add (Nδ.add Ng)).mul M₀
  obtain ⟨βQ1, _, hQ1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q1 hpm1
    (show (0 : ℝ) < 1 / (32 * Ccap_fac) by positivity)
  obtain ⟨Q2, hQ2_eval⟩ := exists_Q2_poly ρ Cstrip hCstrip_pos Nn
  obtain ⟨βQ2, _, hQ2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q2 hpm1
    (show (0 : ℝ) < cB / 32 by positivity)
  obtain ⟨βB, hβB4, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 20
    (2 * |Real.log (3 * C.R)| + 20)
  have hcut_lim : Tendsto (fun β => (|innerC0| + (C.Kc + C.Kh) * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
    have hKcKh : 0 < C.Kc + C.Kh := by linarith only [C.hKc, C.hKf, C.hKh]
    have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (|innerC0| + 1) (3 * (C.Kc + C.Kh)) (by positivity) (by positivity))
      hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_pos : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
      let L_st : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * (C.Kc + C.Kh)) (by positivity) (by positivity)
      have hlin : |innerC0| + (C.Kc + C.Kh) * (3 * refA ν β) ≤ L_st.eval (refA ν β) := by
        dsimp only [L_st]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
      have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc |innerC0| + (C.Kc + C.Kh) * (3 * refA ν β)
          ≤ L_st.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
        _ = L_st.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
        _ = (L_st.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_st.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
  obtain ⟨βcut, hβcut⟩ := eventually_atTop.mp (hcut_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set βR : ℝ := max (300 * C.R + 2) (max 10 (Real.exp (2 / C.Kc + 2 / C.Kh + 2)))
  set C_st : ℝ := 1200 * (C.Kh + C.Kc + 1)
  have hC_st_pos : 0 < C_st := by dsimp only [C_st]; linarith only [C.hKc, C.hKf, C.hKh]
  set C_qb : ℝ := 2 ^ ρ * (Cstrip + 1) ^ 2
  have hC_qb_pos : 0 < C_qb := by dsimp only [C_qb]; positivity
  obtain ⟨Nburn, hNburn_eval⟩ := exists_Nburn_poly (C_st + C_qb + Cstar + 10) (by positivity) Nn
  set β₀ : ℝ := max (max (max βF βμ) (max βFu βD))
    (max (max (max βT βAs) (max βQ1 βQ2)) (max (max βB βcut) βR))
  have hβ₀4 : 4 < β₀ := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 10)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  refine ⟨Nburn, β₀, hβ₀4, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH2 s hs => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβ_ge : β₀ ≤ y.β s := le_trans hβ₀ (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs_cc)
  have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ_ge
  have hβμ_s : βμ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ_ge
  have hβFu_s : βFu ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ_ge
  have hβD_s : βD ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ_ge
  have hβT_s : βT ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβQ1_s : βQ1 ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβQ2_s : βQ2 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβB_s : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ_ge
  have hβcut_s : βcut ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ_ge
  have hβR_s : βR ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set δ := Nδ.eval a * Δ
  set Xi := ys.Xi ρ C.R
  set ζ := cutPoint (-C.Kc) P
  set bh := cutPoint C.Kh P
  set E := profEvalE ν β
  set f := profF ν β
  set u := ys.rawZu ν ρ F
  set v := ys.rawZv ν ρ T
  set wf := sSup (profW ν β '' Ici 0)
  set d := fun x => wf - profW ν β x
  set hs_fn := fun x => burnDensity ν ρ χ F T ys x
  have hys_β : ys.β = β := rfl
  have hFs := hF β hβF_s ν hν
  have ha5 : 50000 ≤ a := hFs.1
  have ha_pos : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hFs.2.2.2.1
  have hP_pos : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβ10 : 10 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβR_s
  have hβ_pos : 0 < β := by linarith only [hβ10]
  have hlogP_le : Real.log P ≤ 3 * a := by
    have h1 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
    have h2 : 2 * β * a ≤ Real.exp (3 * a) := by
      have hβe : β ≤ Real.exp a := by have := Real.exp_le_exp.mpr hFs.2.2.1; rwa [Real.exp_log hβ_pos] at this
      have h2ae : 2 * a ≤ Real.exp (2 * a) := by linarith only [Real.add_one_le_exp (2 * a)]
      calc 2 * β * a = (2 * a) * β := by ring
        _ ≤ Real.exp (2 * a) * Real.exp a := mul_le_mul h2ae hβe hβ_pos.le (Real.exp_pos _).le
        _ = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.log_le_log hP_pos (h1.trans h2); rwa [Real.log_exp] at h3
  have hH1s := hH1 s hs_cc
  have hB_lo : cB * β ^ pExp ρ ≤ B := by
    have hb := (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
    have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
      dsimp only [cB]; rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
    exact heq.symm.le.trans hb
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
  -- Continuity of `u, v, E, f, hs_fn` on `Ici 0`, and vanishing of `hs_fn` for `x ≥ 2 * Xi`
  have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
  have hT_c2 : ContDiff ℝ 2 (T (y.τ s)) := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
  have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
    ((hAs_thm ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
  have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
    ((hAs_thm ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
  have hf_cont : ContinuousOn f (Ici 0) :=
    hprofF_c.continuousOn.congr fun x hx => Dyn.V.profF_eq_pc1 hx
  have hw_cont : ContinuousOn (profW ν β) (Ici 0) :=
    hprofW_c.continuousOn.congr fun x hx => Dyn.V.profW_eq_pc1 hx
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_const.mul (hF_c2.continuous.comp (continuous_const.mul continuous_id))).continuousOn.sub hf_cont
  have hv_cont : ContinuousOn v (Ici 0) :=
    (((continuous_const.mul ((hT_c2.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
      hw_cont).add continuousOn_const
  have hE_cont : ContinuousOn E (Ici 0) := Real.continuous_exp.comp_continuousOn hw_cont
  have hhs_cont : ContinuousOn hs_fn (Ici 0) := by
    have hχc : ContinuousOn (fun x => χ (ys.lam ρ * x)) (Ici 0) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    have hQB_c : ContinuousOn (fun x => lawQB ρ B (ys.yh ν x + v x)) (Ici 0) := by
      unfold lawQB ChartState.yh
      have hyhv : ContinuousOn (fun x => profW ν β x - ys.Wh + v x) (Ici 0) :=
        (hw_cont.sub continuousOn_const).add hv_cont
      exact (continuousOn_const.mul (((continuousOn_const.add (hyhv.div_const ((ρ : ℝ) * B))).pow ρ).sub continuousOn_const)).sub hyhv
    dsimp only [hs_fn]; unfold burnDensity
    exact (hχc.mul (Real.continuous_sqrt.comp_continuousOn hE_cont)).mul
      (((((hf_cont.add hu_cont).mul (Real.continuous_exp.comp_continuousOn (hv_cont.add hQB_c))).sub hf_cont).sub
        hu_cont).sub (hf_cont.mul hv_cont))
  have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
  have hXi_pos : 0 < Xi := div_pos hR0 hlam_pos
  have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
  have hhs_zero_far : ∀ x ≥ 2 * Xi, hs_fn x = 0 := fun x hx => by
    have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
      rw [abs_of_nonneg (mul_nonneg hlam_pos.le (by linarith only [hXi_pos, hx]))]
      have h1 := mul_le_mul_of_nonneg_left hx hlam_pos.le
      nlinarith only [h1, hXi_mul]
    dsimp only [hs_fn]; unfold burnDensity; rw [hχ.2.2.2.2 _ h2R, zero_mul, zero_mul]
  -- `MemLp` of `hs_fn`, `nonlinExpU`, `nonlinExpV` from continuity on `[0, 2 Xi]` + compact support!
  have hhs_mem : MemLp (fun x => (hs_fn x : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hhs_cont.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mh) ha_pos (hhs_cont.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have := hMh x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mh)
    · rw [hhs_zero_far x (le_of_not_ge hle), abs_zero]; exact le_max_left 0 Mh
  have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := by
    have hc : ContinuousOn (nonlinExpU ν ρ χ F T ys) (Ici 0) :=
      ((Real.continuous_sqrt.comp_continuousOn hE_cont).mul hhs_cont).neg
    obtain ⟨Mn, hMn⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mn) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have := hMn x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mn)
    · have h0 : nonlinExpU ν ρ χ F T ys x = 0 := by
        unfold nonlinExpU
        rw [show burnDensity ν ρ χ F T ys x = hs_fn x from rfl,
          hhs_zero_far x (le_of_not_ge hle), mul_zero, neg_zero]
      rw [h0, abs_zero]; exact le_max_left 0 Mn
  have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) =
        fun x => (-(ν⁻¹ : ℝ) : ℂ) * (nonlinExpU ν ρ χ F T ys x : ℂ) := by
      funext x; unfold nonlinExpU nonlinExpV; push_cast; ring
    rw [heq]; exact hnu_mem.const_mul _
  -- Quantitative bounds on `Q1`, `Q2`, `ζ`, `bh`, `Xi`
  have hQ1_s : (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ ≤ 1 / (32 * Ccap_fac) := by
    have h1 := hQ1 ν hν β hβQ1_s
    have hQ1_eq : Q1.eval a = (Nn.eval a + Nδ.eval a + Ng.eval a) * M₀.eval a := by
      dsimp only [Q1]; simp only [PosPoly.eval_mul, PosPoly.eval_add]; ring
    rw [hQ1_eq] at h1
    have hpow : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
    rw [hpow] at h1
    unfold Δ deltaScale; linarith only [h1]
  have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
  have hNnΔ : Nn.eval a * Δ ≤ 1 / 32 := by
    have h1 : 1 / (32 * Ccap_fac) ≤ 1 / 32 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))])
    have h2 : 0 ≤ (Nδ.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nδ.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
    linarith only [hQ1_s, h1, h2]
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 1 / (32 * Ccap_fac) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))]) (by positivity)
    have h2 : 0 ≤ (Nn.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
    dsimp only [δ]; linarith only [hQ1_s, h1, h2]
  have hCcap2_δ : 2 * Ccap2 ^ (ρ - 1) * δ ≤ 1 := by
    have h1 : 2 * Ccap2 ^ (ρ - 1) ≤ Ccap_fac := le_max_right _ _
    have h2 : δ ≤ 1 / (32 * Ccap_fac) := by
      have : 0 ≤ (Nn.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
      dsimp only [δ]; linarith only [hQ1_s, this]
    have h3 : 2 * Ccap2 ^ (ρ - 1) * δ ≤ Ccap_fac * (1 / (32 * Ccap_fac)) :=
      mul_le_mul h1 h2 (mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le) hCcap_fac_pos.le
    have h4 : Ccap_fac * (1 / (32 * Ccap_fac)) = 1 / 32 := by field_simp [hCcap_fac_pos.ne']
    linarith only [h3, h4]
  have hh_abs : |y.h s| ≤ 1 / 8 := by
    have h1 := hH1s.2.2.2.2
    have h2 : Ng.eval a * Δ ≤ 1 / 32 := by
      have hA : 1 / (32 * Ccap_fac) ≤ 1 / 32 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))])
      have hB : 0 ≤ (Nn.eval a + Nδ.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Nδ.eval_nonneg ha_pos.le)) hΔ_pos.le
      linarith only [hQ1_s, hA, hB]
    change |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ at h1
    linarith only [h1, h2, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
  have hQ2_B_full : Q2.eval a * β / B ≤ 1 / 32 := by
    have h1 := hQ2 ν hν β hβQ2_s
    have hβp_pos : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ_pos _
    have hpow_mul : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβ_pos]; ring_nf; exact Real.rpow_one β
    have h2 : Q2.eval a * β ≤ (cB / 32) * β ^ pExp ρ := by
      calc Q2.eval a * β = (Q2.eval a * β ^ (-(pExp ρ - 1))) * β ^ pExp ρ := by rw [mul_assoc, hpow_mul]
        _ ≤ (cB / 32) * β ^ pExp ρ := mul_le_mul_of_nonneg_right h1 hβp_pos.le
    rw [div_le_iff₀ hB_pos]
    exact h2.trans (by linarith only [hB_lo])
  have hQ2_B : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) / B ≤ 1 / 32 := by
    have hnum : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) ≤ Q2.eval a * β := by
      rw [hQ2_eval a]
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have hP2 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
      have hCs1 : (1 : ℝ) ≤ (Cstrip + 1) ^ 2 := by nlinarith only [hCstrip_pos]
      have hA : 1 + Nn.eval a * P + P + 20 ≤ 32 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
        have h1' : (Nn.eval a + 1) * P ≤ (Nn.eval a + 2) * (2 * β * a) := by nlinarith only [hP2, hNn_nn, hP_pos]
        have h2' : 2 * a ≤ 2 * (a + 1) ^ 2 := by nlinarith only [ha1]
        have h3' : 21 ≤ 21 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
          have ha2 : 1 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          have hnb : 1 ≤ (Nn.eval a + 2) * β := by nlinarith only [hNn_nn, hβ10]
          have hprod : 1 ≤ (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
            have := mul_le_mul hnb ha2 zero_le_one (by positivity); linarith only [this]
          linarith only [hprod]
        have h4' : (Nn.eval a + 2) * (2 * β * a) ≤ 2 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
          have := mul_le_mul_of_nonneg_left h2' (mul_nonneg (by linarith only [hNn_nn] : 0 ≤ Nn.eval a + 2) hβ_pos.le)
          linarith only [this]
        have hpos : 0 ≤ (Nn.eval a + 2) * (a + 1) ^ 2 * β := by positivity
        linarith only [h1', h3', h4', hpos]
      have hfac := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (2 : ℝ) ^ ρ * (Nn.eval a + 1) ^ 2)
      have hfac2 : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (32 * (Nn.eval a + 2) * (a + 1) ^ 2 * β) ≤
          2 ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β := by
        have hpos : 0 ≤ 2 ^ ρ * 32 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β := by positivity
        have := mul_le_mul_of_nonneg_left hCs1 hpos
        linarith only [this]
      linarith only [hfac, hfac2]
    exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_B_full
  have hQ2_strip : 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 / B ≤ 1 / 32 := by
    have hnum : 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 ≤ Q2.eval a * β := by
      rw [hQ2_eval a]
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have h1 : 1 + Cstrip * a ≤ (Cstrip + 1) * (a + 1) := by nlinarith only [ha1, hCstrip_pos]
      have hsq1 : (1 + Cstrip * a) ^ 2 ≤ (Cstrip + 1) ^ 2 * (a + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [this, show ((Cstrip + 1) * (a + 1)) ^ 2 = (Cstrip + 1) ^ 2 * (a + 1) ^ 2 by ring]
      have hsqN : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
      have hprod : Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 ≤
          (Nn.eval a + 1) ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2) :=
        mul_le_mul hsqN hsq1 (by positivity) (by positivity)
      have hfac32 : (1 : ℝ) ≤ 32 * (Nn.eval a + 2) * β := by nlinarith only [hNn_nn, hβ10]
      have hpos : 0 ≤ 2 ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) := by positivity
      have h32 := mul_le_mul_of_nonneg_left hfac32 hpos
      have hm := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
      linarith only [hm, h32, show (2 : ℝ) ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 = (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2) by ring,
        show (2 : ℝ) ^ ρ * ((Nn.eval a + 1) ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2)) = (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) by ring,
        show (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) * (32 * (Nn.eval a + 2) * β) =
          (2 : ℝ) ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β by ring]
    exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_B_full
  -- Interval endpoints: `1/2 ≤ ζ < 1 < bh ≤ 3/2` and `3 ≤ Xi`
  have hζ_bh : 1 / 2 ≤ ζ ∧ ζ < 1 ∧ 1 < bh ∧ bh ≤ 3 / 2 := by
    have h1 := hβcut β hβcut_s
    have hKc_pos : 0 < C.Kc := by linarith only [C.hKc]
    have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
    have hlogP_gt8 : 8 < Real.log P := by
      have h8 : Real.exp 8 < P := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have hp : Real.exp 1 ^ 8 < (3 : ℝ) ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp, hP8]
      have := Real.log_lt_log (Real.exp_pos 8) h8; rwa [Real.log_exp] at this
    have hlogP_kc : 2 / C.Kc + 2 / C.Kh + 2 ≤ Real.log P := by
      have h1 : Real.exp (2 / C.Kc + 2 / C.Kh + 2) ≤ P :=
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβR_s).trans hFs.2.2.2.2.1
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    have hζ1 : ζ < 1 := by
      unfold ζ cutPoint
      have hKc_log : 2 ≤ C.Kc * Real.log P := by
        have h1 : 2 / C.Kc ≤ Real.log P := by linarith only [hlogP_kc, div_pos two_pos hKh_pos]
        linarith only [(div_le_iff₀ hKc_pos).mp h1]
      have hnum : -C.Kc * Real.log P - innerC0 < 0 := by linarith only [hKc_log, innerC0_bounds.1]
      have := div_neg_of_neg_of_pos hnum hP_pos; linarith only [this]
    have hζlo : 1 / 2 ≤ ζ := by
      unfold ζ cutPoint
      have hnum : C.Kc * Real.log P + innerC0 ≤ |innerC0| + (C.Kc + C.Kh) * (3 * a) := by
        have hA : C.Kc * Real.log P ≤ C.Kc * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKc_pos.le
        have hB : 0 ≤ C.Kh * (3 * a) := by positivity
        linarith only [hA, hB, le_abs_self innerC0]
      have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
      have heq : (-C.Kc * Real.log P - innerC0) / P = -((C.Kc * Real.log P + innerC0) / P) := by ring
      rw [heq]; linarith only [hdiv]
    have hbh1 : 1 < bh := by
      unfold bh cutPoint
      have hKh2 : 2 < C.Kh := by linarith only [C.hKf, C.hKh]
      have hnum : 0 < C.Kh * Real.log P - innerC0 := by nlinarith only [hKh2, hlogP_gt8, innerC0_bounds.2]
      have := div_pos hnum hP_pos; linarith only [this]
    have hbhhi : bh ≤ 3 / 2 := by
      unfold bh cutPoint
      have hnum : C.Kh * Real.log P - innerC0 ≤ |innerC0| + (C.Kc + C.Kh) * (3 * a) := by
        have hA : C.Kh * Real.log P ≤ C.Kh * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
        have hB : 0 ≤ C.Kc * (3 * a) := by positivity
        linarith only [hA, hB, neg_le_abs innerC0]
      have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
      linarith only [hdiv]
    exact ⟨hζlo, hζ1, hbh1, hbhhi⟩
  have hXi_ge4 : 4 ≤ Xi := by
    have hBb := hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩
    unfold Xi ChartState.Xi ChartState.lam
    have hXi_eq : C.R / Real.exp ((calW β - B) / 2 + y.h s) =
        Real.exp ((B - calW β) / 2 - y.h s + Real.log C.R) := by
      conv_rhs => rw [Real.exp_add, Real.exp_log hR0]
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]; congr 2; ring
    change 4 ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s)
    rw [hXi_eq]
    have hlogR : -|Real.log (3 * C.R)| - 2 ≤ Real.log C.R := by
      have h1 : Real.log (3 * C.R) = Real.log 3 + Real.log C.R := Real.log_mul (by norm_num) hR0.ne'
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      linarith only [neg_abs_le (Real.log (3 * C.R)), h1, hlog3]
    have hexp4 : 4 ≤ Real.exp (4 : ℝ) := by have := Real.add_one_le_exp (4 : ℝ); linarith only [this]
    have hBsub : calW β + (2 * |Real.log (3 * C.R)| + 20) ≤ B := hBb.2.2.1
    exact hexp4.trans (Real.exp_le_exp.mpr (by linarith only [hBsub, hlogR, (abs_le.mp hh_abs).2, abs_nonneg (Real.log (3 * C.R))]))
  -- Extract `(N1)–(N5)`, thermal shapes, and depth facts
  obtain ⟨⟨_, hN1⟩, hN2, hN3, _, hN5⟩ := (hH2 s hs_cc).1
  have hTcap := (hH2 s hs_cc).2.1
  obtain ⟨hD_bdd, hD_nn, hD_wf, hD_calW, hD_cold, hD_hot⟩ := hD ν hν β hβD_s
  obtain ⟨_, hcold_sh, hhot_sh⟩ := hT_shape β hβT_s ν hν
  -- **Region 1 (`[0, ζ]`): `|hs_fn x| ≤ 3000 * a^2 * P ^ (-1/4)`**
  have hR1 : ∀ x ∈ Icc (0 : ℝ) ζ, |hs_fn x| ≤ 3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
    intro x hx
    by_cases hχ0 : χ (ys.lam ρ * x) = 0
    · dsimp only [hs_fn]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, abs_zero]; positivity
    -- Bound `|u x| ≤ 5 * a^2 * Nn(a) * P * Δ ≤ 5 * a^2 * P` via MVT on `[x, ζ]`
    have hu_bd : |u x| ≤ 5 * a ^ 2 * P := by
      have huζ : |u ζ| ≤ Nn.eval a * Δ := by
        have h1 : |u ζ| + |v ζ| ≤ Nn.eval a * Δ := (hN2 ζ ⟨le_rfl, hζ_bh.2.1.le.trans hζ_bh.2.2.1.le⟩).1
        linarith only [h1, abs_nonneg (v ζ)]
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have h1 : (1 : ℝ) ≤ 5 * a ^ 2 * P := by nlinarith only [ha1, hP1]
        linarith only [huζ, hNnΔ, h1]
      · have hu_diff : ∀ t ∈ Ioo x ζ, HasDerivAt u (deriv u t) t := fun t ht => by
          have ht0 : 0 < t := lt_of_le_of_lt hx.1 ht.1
          have hd1 : DifferentiableAt ℝ (fun z => ys.q * ν * F (y.τ s) (ys.lam ρ * z)) t :=
            ((hF_c2.differentiable (by simp) (ys.lam ρ * t)).comp t
              ((differentiableAt_const _).mul differentiableAt_id)).const_mul _
          have hd2 : DifferentiableAt ℝ f t := by
            have hev : f =ᶠ[𝓝 t] ProfileC1.refF canonK canonK' ν β :=
              Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)
            exact ((hprofF_c.differentiableOn (by simp) t ht0.le).differentiableAt (Ici_mem_nhds ht0)).congr_of_eventuallyEq hev
          exact (hd1.sub hd2).hasDerivAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx_lt
          (hu_cont.mono fun z hz => hx.1.trans hz.1) hu_diff
        have hc_cc : c ∈ Icc (0 : ℝ) ζ := ⟨hx.1.trans hc.1.le, hc.2.le⟩
        have hN1c : gwNu a ν c * |deriv u c| ≤ Nn.eval a * μ * P * Δ := (hN1 c hc_cc).2.2.1
        have hgw_lo : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν c := by
          unfold gwNu; apply Real.exp_le_exp.mpr
          have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc_cc.1, hc_cc.2, hζ_bh.2.1]
          have h1 : a * c ^ 2 / (2 * ν) ≤ a / (2 * ν) := by
            rw [div_le_div_iff_of_pos_right (by linarith only [hν1])]; nlinarith only [ha_pos, hc2]
          have heq : a / ν * c ^ 2 / 2 = a * c ^ 2 / (2 * ν) := by ring
          linarith only [h1, heq]
        have hμ_exp : μ * Real.exp (a / (2 * ν)) ≤ 4 * a ^ 2 := by
          have h1 := (hμ_as β hβμ_s).2
          have hsqrt : √(2 * a / (Real.pi * ν)) ≤ 2 * a := by
            have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
            have hq : 2 * a / (Real.pi * ν) ≤ (2 * a) ^ 2 := by
              rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1, hden]
            exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by linarith only [ha_pos]))
          have h1' : μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
            calc μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := h1
              _ ≤ 2 * (a * (2 * a) * Real.exp (-(a / (2 * ν)))) := by gcongr
              _ = 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by ring
          have hex : Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν)) = 1 := by rw [← Real.exp_add]; simp
          calc μ * Real.exp (a / (2 * ν))
              ≤ (4 * a ^ 2 * Real.exp (-(a / (2 * ν)))) * Real.exp (a / (2 * ν)) :=
                mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
            _ = 4 * a ^ 2 * (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) := by ring
            _ = 4 * a ^ 2 := by rw [hex, mul_one]
        have hdu_c : |deriv u c| ≤ 4 * a ^ 2 * Nn.eval a * P * Δ := by
          have h1 : |deriv u c| ≤ Nn.eval a * μ * P * Δ / gwNu a ν c :=
            (le_div_iff₀' (Real.exp_pos _)).mpr hN1c
          have h2 : (gwNu a ν c)⁻¹ ≤ Real.exp (a / (2 * ν)) := by
            have := inv_anti₀ (Real.exp_pos _) hgw_lo; rwa [← Real.exp_neg, neg_neg] at this
          have hμ_nn : 0 ≤ μ := hFs.2.2.2.2.2.2.2.1.le
          calc |deriv u c| ≤ Nn.eval a * μ * P * Δ * (gwNu a ν c)⁻¹ := by rw [← div_eq_mul_inv]; exact h1
            _ ≤ Nn.eval a * μ * P * Δ * Real.exp (a / (2 * ν)) :=
                mul_le_mul_of_nonneg_left h2 (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = (Nn.eval a * P * Δ) * (μ * Real.exp (a / (2 * ν))) := by ring
            _ ≤ (Nn.eval a * P * Δ) * (4 * a ^ 2) :=
                mul_le_mul_of_nonneg_left hμ_exp (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = 4 * a ^ 2 * Nn.eval a * P * Δ := by ring
        have hsub : |u x - u ζ| ≤ 4 * a ^ 2 * P := by
          have heq : u ζ - u x = deriv u c * (ζ - x) := by
            have hne : ζ - x ≠ 0 := (sub_pos.mpr hx_lt).ne'
            field_simp [hne] at hslope; linarith only [hslope]
          have hlen : ζ - x ≤ 1 := by linarith only [hx.1, hζ_bh.2.1]
          calc |u x - u ζ| = |u ζ - u x| := abs_sub_comm _ _
            _ = |deriv u c| * (ζ - x) := by rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hx_lt)]
            _ ≤ (4 * a ^ 2 * Nn.eval a * P * Δ) * 1 :=
                mul_le_mul hdu_c hlen (sub_pos.mpr hx_lt).le (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = 4 * a ^ 2 * P * (Nn.eval a * Δ) := by ring
            _ ≤ 4 * a ^ 2 * P * 1 := mul_le_mul_of_nonneg_left (by linarith only [hNnΔ]) (by positivity)
            _ = 4 * a ^ 2 * P := mul_one _
        have htri : |u x| ≤ |u x - u ζ| + |u ζ| := by have := abs_add_le (u x - u ζ) (u ζ); simpa using this
        have h1 : 1 ≤ a ^ 2 * P := by nlinarith only [ha1, hP1]
        linarith only [htri, hsub, huζ, hNnΔ, h1]
    have hf_bd : 0 < f x ∧ f x ≤ 4 * P := by
      obtain ⟨hf0, hfle⟩ := (hF_up ν hν β hβFu_s).1 x hx.1
      refine ⟨hf0, ?_⟩
      have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2, hζ_bh.2.1]) (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hβP : β ≤ P := hFs.2.2.2.2.1
      calc f x ≤ 2 * β * (1 + x) ^ (1 / 4 : ℝ) := hfle
        _ ≤ 2 * β * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
        _ ≤ 4 * P := by linarith only [hβP]
    obtain ⟨hv_bd, hd_le_P, _, hE_S0⟩ := hN1 x hx
    change |v x| ≤ Nn.eval a * Δ * (1 + d x) at hv_bd
    change d x ≤ Nn.eval a * P at hd_le_P
    change E x ≤ P ^ (-S0) at hE_S0
    have hd_nn : 0 ≤ d x := hD_nn x hx.1
    have hE_P4 : E x ≤ P ^ (-4 : ℝ) := hE_S0.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hS0]))
    have hE_d : E x ≤ Real.exp 10 * P ^ 2 * Real.exp (-d x) := by
      have h1 : profW ν β x = wf - d x := by dsimp only [d]; ring
      have h2 : wf ≤ 2 * Real.log P + 10 := by linarith only [(abs_le.mp hD_wf).2]
      have h3 : Real.exp (2 * Real.log P + 10) = Real.exp 10 * P ^ 2 := by
        rw [Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hP_pos, Real.rpow_two]; ring
      change Real.exp (profW ν β x) ≤ _
      rw [h1, sub_eq_add_neg, Real.exp_add, ← h3]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
    have hsqrtE : √(E x) ≤ 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by
      have hE_pos : 0 < E x := Real.exp_pos _
      have hsplit : √(E x) = (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hE_pos]; congr 1; norm_num
      have h1 : (E x) ^ (3 / 8 : ℝ) ≤ P ^ (-(3 / 2 : ℝ)) := by
        calc (E x) ^ (3 / 8 : ℝ) ≤ (P ^ (-4 : ℝ)) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow hE_pos.le hE_P4 (by norm_num)
          _ = P ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
      have h2 : (E x) ^ (1 / 8 : ℝ) ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
        have he10 : (Real.exp 10) ^ (1 / 8 : ℝ) ≤ 4 := by
          rw [← Real.exp_mul]
          have h1' : (10 : ℝ) * (1 / 8) ≤ 5 / 4 := by norm_num
          have h2' : Real.exp (5 / 4 : ℝ) ≤ 4 := by
            have h3 := Real.add_one_le_exp (-(5 / 4 : ℝ))
            have h4 : Real.exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have h5 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
              have := Real.add_one_le_exp (-(1 / 4 : ℝ))
              have hm : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
              nlinarith only [this, hm, Real.exp_pos (1 / 4 : ℝ)]
            rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.exp_add]
            nlinarith only [h4, h5, Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 4 : ℝ)]
          exact (Real.exp_le_exp.mpr h1').trans h2'
        calc (E x) ^ (1 / 8 : ℝ) ≤ (Real.exp 10 * P ^ 2 * Real.exp (-d x)) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow hE_pos.le hE_d (by norm_num)
          _ = (Real.exp 10) ^ (1 / 8 : ℝ) * (P ^ 2) ^ (1 / 8 : ℝ) * (Real.exp (-d x)) ^ (1 / 8 : ℝ) := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le (sq_nonneg P)]
          _ ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
              have hp2 : (P ^ 2) ^ (1 / 8 : ℝ) = P ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
              have he2 : (Real.exp (-d x)) ^ (1 / 8 : ℝ) = Real.exp (-(d x / 8)) := by
                rw [← Real.exp_mul]; congr 1; ring
              rw [hp2, he2]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he10 (Real.rpow_nonneg hP_pos.le _)) (Real.exp_pos _).le
      rw [hsplit]
      calc (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ)
          ≤ P ^ (-(3 / 2 : ℝ)) * (4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8))) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hP_pos.le _)
        _ = 4 * (P ^ (-(3 / 2 : ℝ)) * P ^ (1 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by ring
        _ = 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by rw [← Real.rpow_add hP_pos]; congr 2; norm_num
    -- Bound `v x + lawQB ρ B (yh x + v x) ≤ (1/16) * (1 + d x)`
    have hN5x := hN5.2.2 x ⟨hx.1, hx.2.trans (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le)⟩ hχ0
    change |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B at hN5x
    have hyhv_B : |ys.yh ν x + v x| / B ≤ 1 := by
      have h1 : Nn.eval a * (1 + d x) ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) := by
        have hNn_nn := Nn.eval_nonneg ha_pos.le
        have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
        have hA : Nn.eval a ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 := by nlinarith only [h2ρ, hNn_nn]
        have hB : 1 + d x ≤ 1 + Nn.eval a * P + P + 20 := by linarith only [hd_le_P, hP_pos]
        exact mul_le_mul hA hB (by linarith only [hd_nn]) (by positivity)
      exact hN5x.trans ((div_le_div_of_nonneg_right h1 hB_pos.le).trans (by linarith only [hQ2_B]))
    have hQB_bd : lawQB ρ B (ys.yh ν x + v x) ≤ (1 / 32 : ℝ) * (1 + d x) := by
      have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
      have h2 : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) := (div_le_div_iff_of_pos_right hB_pos).mp hN5x
      have h3 : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + d x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h4 : (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B ≤ (1 / 32 : ℝ) * (1 + d x) := by
        have hA : (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 ≤
            (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20)) * (1 + d x) := by
          have hNn_nn := Nn.eval_nonneg ha_pos.le
          have hN2 : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
          have hd2 : 1 + d x ≤ 1 + Nn.eval a * P + P + 20 := by linarith only [hd_le_P, hP_pos]
          have hprod : Nn.eval a ^ 2 * (1 + d x) ≤ (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) :=
            mul_le_mul hN2 hd2 (by linarith only [hd_nn]) (by positivity)
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (by linarith only [hd_nn] : 0 ≤ 1 + d x)) (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
          linarith only [this, show (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 = (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * (1 + d x) * (1 + d x)) by ring,
            show (2 : ℝ) ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) * (1 + d x) = (2 : ℝ) ^ ρ * ((Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) * (1 + d x)) by ring]
        calc (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B
            ≤ (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20)) * (1 + d x) / B :=
              div_le_div_of_nonneg_right hA hB_pos.le
          _ = (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) / B) * (1 + d x) := by ring
          _ ≤ (1 / 32 : ℝ) * (1 + d x) := mul_le_mul_of_nonneg_right hQ2_B (by linarith only [hd_nn])
      exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hB_pos.le).trans h4)
    have hv_small : |v x| ≤ (1 / 32 : ℝ) * (1 + d x) :=
      hv_bd.trans (mul_le_mul_of_nonneg_right hNnΔ (by linarith only [hd_nn]))
    have hexp_comb : Real.exp (-(d x / 8)) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 2 := by
      rw [← Real.exp_add]
      have hle : -(d x / 8) + (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 1 / 16 := by
        linarith only [(abs_le.mp hv_small).2, hQB_bd, hd_nn]
      have he16 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
        have := Real.add_one_le_exp (-(1 / 16 : ℝ))
        have hm : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith only [this, hm, Real.exp_pos (1 / 16 : ℝ)]
      exact (Real.exp_le_exp.mpr hle).trans he16
    have hd_exp : (1 + d x) * Real.exp (-(d x / 8)) ≤ 10 := by
      have h1 : 1 + d x / 8 ≤ Real.exp (d x / 8) := by linarith only [Real.add_one_le_exp (d x / 8)]
      have hm : Real.exp (d x / 8) * Real.exp (-(d x / 8)) = 1 := by rw [← Real.exp_add]; simp
      have h2 : 1 + d x ≤ 8 * (1 + d x / 8) := by linarith only [hd_nn]
      have h3 : (1 + d x) * Real.exp (-(d x / 8)) ≤ 8 * (Real.exp (d x / 8) * Real.exp (-(d x / 8))) := by
        have := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
          (Real.exp_pos (-(d x / 8))).le
        linarith only [this]
      rw [hm, mul_one] at h3; linarith only [h3]
    have hP54_eq : P * P ^ (-(5 / 4 : ℝ)) = P ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one P]
      rw [← Real.rpow_add hP_pos]; congr 1; norm_num
    have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
    dsimp only [hs_fn]; unfold burnDensity
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hinner : √(E x) * |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
        3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
      have htri : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
          (|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + |f x| + |u x| + |f x| * |v x| := by
        have h1 : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
            |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))| + |f x| + |u x| + |f x * v x| :=
          (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right (abs_add_le (f x) (u x))
          (Real.exp_pos (v x + lawQB ρ B (ys.yh ν x + v x))).le
        linarith only [h1, h2]
      have hfu : |f x| + |u x| ≤ 9 * a ^ 2 * P := by
        rw [abs_of_pos hf_bd.1]
        have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
        have : 4 * P ≤ 4 * a ^ 2 * P := by nlinarith only [ha2, hP_pos]
        linarith only [hf_bd.2, hu_bd, this]
      have ht1 : √(E x) * ((|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) ≤
          72 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        calc √(E x) * ((|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)))
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8))) * ((9 * a ^ 2 * P) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) := by gcongr
          _ = 36 * a ^ 2 * (P * P ^ (-(5 / 4 : ℝ))) * (Real.exp (-(d x / 8)) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) := by ring
          _ ≤ 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) * 2 := by rw [hP54_eq]; gcongr
          _ = 72 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by ring
      have ht2 : √(E x) * (|f x| + |u x|) ≤ 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        have he1 : Real.exp (-(d x / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd_nn])
        calc √(E x) * (|f x| + |u x|)
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * 1) * (9 * a ^ 2 * P) := by
              have hsq' : √(E x) ≤ 4 * P ^ (-(5 / 4 : ℝ)) * 1 := hsqrtE.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
              exact mul_le_mul hsq' hfu (by positivity) (by positivity)
          _ = 36 * a ^ 2 * (P * P ^ (-(5 / 4 : ℝ))) := by ring
          _ = 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by rw [hP54_eq]
      have ht3 : √(E x) * (|f x| * |v x|) ≤ 160 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        have hfv : |f x| * |v x| ≤ 4 * P * ((1 / 32 : ℝ) * (1 + d x)) := by
          rw [abs_of_pos hf_bd.1]; exact mul_le_mul hf_bd.2 hv_small (abs_nonneg _) (by positivity)
        calc √(E x) * (|f x| * |v x|)
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8))) * (4 * P * ((1 / 32 : ℝ) * (1 + d x))) := by gcongr
          _ = (1 / 2 : ℝ) * (P * P ^ (-(5 / 4 : ℝ))) * ((1 + d x) * Real.exp (-(d x / 8))) := by ring
          _ ≤ (1 / 2 : ℝ) * P ^ (-(1 / 4 : ℝ)) * 10 := by rw [hP54_eq]; gcongr
          _ ≤ 160 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
              have h1 : (5 : ℝ) ≤ 160 * a ^ 2 := by nlinarith only [ha1]
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP_pos.le (-(1 / 4 : ℝ)))
              linarith only [h2]
      have hmul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (E x))
      have hpos : 0 ≤ a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by positivity
      linarith only [hmul, ht1, ht2, ht3, hpos]
    rw [mul_assoc]
    exact (mul_le_mul hχ1 hinner (by positivity) zero_le_one).trans_eq (one_mul _)
  -- **Region 2 (`[ζ, bh]`): `∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ ... * (Δ + B⁻¹)^2`**
  have hexp_lip : ∀ w : ℝ, |w| ≤ 2 → |Real.exp w - 1| ≤ 8 * |w| := fun w hw => by
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have := Real.exp_one_lt_d9; nlinarith only [this, Real.exp_pos 1]
    rcases lt_trichotomy w 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
        Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
      rw [Real.exp_zero, zero_sub] at hslope
      have hne : -w ≠ 0 := (neg_pos.mpr hlt).ne'
      have heq : 1 - Real.exp w = Real.exp c * (-w) := by field_simp [hlt.ne] at hslope; linarith only [hslope]
      rw [abs_sub_comm, heq, abs_mul, abs_of_pos (Real.exp_pos c), abs_neg, abs_of_neg hlt]
      have hce : Real.exp c ≤ 8 := (Real.exp_le_exp.mpr (hc.2.le.trans (by norm_num : (0 : ℝ) ≤ 2))).trans he2
      nlinarith only [hce, hlt]
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
        Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
      rw [Real.exp_zero, sub_zero] at hslope
      have heq : Real.exp w - 1 = Real.exp c * w := by field_simp [hgt.ne'] at hslope; linarith only [hslope]
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos c), abs_of_pos hgt]
      have hce : Real.exp c ≤ 8 := (Real.exp_le_exp.mpr (hc.2.le.trans (abs_le.mp hw).2)).trans he2
      nlinarith only [hce, hgt]
  set M_R2 : ℝ := 100 * (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1)
  have hM_R2_pos : 0 < M_R2 := by dsimp only [M_R2]; have := Nn.eval_nonneg ha_pos.le; positivity
  have hR2_int : (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) ≤
      C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by
    have hpt : ∀ x ∈ Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ (Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by
      intro x hx
      by_cases hχ0 : χ (ys.lam ρ * x) = 0
      · dsimp only [hs_fn]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, zero_pow two_ne_zero, zero_mul]
        have := Nn.eval_nonneg ha_pos.le; positivity
      obtain ⟨huv, hgw, hEx, hfx⟩ := hN2 x hx
      change |u x| + |v x| ≤ Nn.eval a * Δ at huv
      change gw a x ≤ Nn.eval a / P at hgw
      change E x ≤ Nn.eval a * P ^ 2 at hEx
      change f x ≤ Nn.eval a at hfx
      have hx0 : 0 ≤ x := by linarith only [hζ_bh.1, hx.1]
      have hf_nn : 0 ≤ f x := ((hF_up ν hν β hβFu_s).1 x hx0).1.le
      have hu_le : |u x| ≤ Nn.eval a * Δ := by linarith only [huv, abs_nonneg (v x)]
      have hv_le : |v x| ≤ Nn.eval a * Δ := by linarith only [huv, abs_nonneg (u x)]
      have hu1 : |u x| ≤ 1 / 32 := hu_le.trans hNnΔ
      have hv1 : |v x| ≤ 1 / 32 := hv_le.trans hNnΔ
      -- Sharp strip depth bound `d x ≤ Cstrip * a` on `Icc ζ bh`
      have hd_strip : d x ≤ Cstrip * a := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have hlow := (hcold_sh x ⟨hx0, hx1⟩).1
          have hEeq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
            unfold E profEvalE profW; rw [abs_of_nonneg hx0]
          rw [← hEeq] at hlow
          have hlog_lo : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) ≤ profW ν β x := by
            rw [Real.log_le_iff_le_exp (by positivity)]; exact hlow
          have hlog_exp : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) =
              2 * Real.log P - depth a 1 x - Real.log (10 ^ 4 : ℝ) := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; push_cast; ring
          have hd_up : depth a 1 x ≤ P * (1 - x) := by
            have h := depth_le_of_le_one ha_pos.le hx0 hx1 le_rfl
            rwa [Wd_one ha_pos] at h
          have h1mx : P * (1 - x) ≤ C.Kc * Real.log P + |innerC0| := by
            have h1 : 1 - x ≤ 1 - ζ := by linarith only [hx.1]
            have h2 : P * (1 - ζ) = C.Kc * Real.log P + innerC0 := by
              unfold ζ cutPoint; field_simp [hP_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left h1 hP_pos.le
            linarith only [h3, h2, le_abs_self innerC0]
          have hlog10 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have he27 : (27 : ℝ) / 10 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
            have hpow : ((27 : ℝ) / 10) ^ 10 ≤ Real.exp 10 := by
              have h1 := pow_le_pow_left₀ (by norm_num) he27 10
              rwa [Real.exp_one_pow, Nat.cast_ofNat] at h1
            norm_num at hpow ⊢; linarith only [hpow]
          have hKc3 : C.Kc * Real.log P ≤ 3 * C.Kc * a := by
            have := mul_le_mul_of_nonneg_left hlogP_le C.hKc.le; linarith only [this]
          have hrest : 20 + |innerC0| ≤ (26 + |innerC0|) * a := by nlinarith only [ha1, abs_nonneg innerC0]
          have hD_wf' : wf - 2 * Real.log P ≤ 10 := by
            have := (abs_le.mp hD_wf).2; change wf - 2 * Real.log P ≤ 10 at this; exact this
          rw [hlog_exp] at hlog_lo
          dsimp only [d, Cstrip]
          have hgoal : wf - profW ν β x ≤ 3 * C.Kc * a + (26 + |innerC0|) * a := by
            linarith only [hD_wf', hlog_lo, hd_up, h1mx, hlog10, hKc3, hrest]
          linarith only [hgoal,
            show (3 * C.Kc + 26 + |innerC0|) * a = 3 * C.Kc * a + (26 + |innerC0|) * a by ring]
        · have h1 := hD_hot x hx1.le
          have hlog1x : Real.log (1 + x) ≤ 2 := by
            have hle : 1 + x ≤ Real.exp 2 := by
              have := Real.add_one_le_exp (2 : ℝ); linarith only [this, hx.2, hζ_bh.2.2.2]
            have := Real.log_le_log (by linarith only [hx1]) hle; rwa [Real.log_exp] at this
          have h24 : (24 : ℝ) ≤ Cstrip * a := by
            dsimp only [Cstrip]; have : 0 ≤ 3 * C.Kc + |innerC0| := by linarith only [C.hKc, abs_nonneg innerC0]
            nlinarith only [ha1, this]
          dsimp only [d]; linarith only [(abs_le.mp hD_wf).2, (abs_le.mp h1).1, hlog1x, h24]
      have hN5x := hN5.2.2 x ⟨hx0, hx.2⟩ hχ0
      change |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B at hN5x
      have hd_nn := hD_nn x hx0
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have hyhv_le : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + Cstrip * a) := by
        have h1 : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) := (div_le_div_iff_of_pos_right hB_pos).mp hN5x
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hd_strip]) hNn_nn)
      have hyhv_B : |ys.yh ν x + v x| / B ≤ 1 := by
        have h1 : Nn.eval a * (1 + Cstrip * a) ≤ 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 + 1 := by
          have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
          have hpos : 0 ≤ Nn.eval a * (1 + Cstrip * a) := by positivity
          nlinarith only [h2ρ, hpos, sq_nonneg (Nn.eval a * (1 + Cstrip * a) - 1)]
        have hB1 : 1 / B ≤ 1 / 2 := by
          have h2le : 2 ≤ B := by
            have h1 := (hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩).1
            change 20 * β + (2 * |Real.log (3 * C.R)| + 20) ≤ B at h1
            linarith only [h1, hβ10, abs_nonneg (Real.log (3 * C.R))]
          rw [div_le_div_iff₀ hB_pos two_pos]; linarith only [h2le]
        calc |ys.yh ν x + v x| / B
            ≤ (Nn.eval a * (1 + Cstrip * a)) / B := div_le_div_of_nonneg_right hyhv_le hB_pos.le
          _ ≤ (2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 + 1) / B := div_le_div_of_nonneg_right h1 hB_pos.le
          _ = 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 / B + 1 / B := add_div _ _ _
          _ ≤ 1 / 32 + 1 / 2 := add_le_add hQ2_strip hB1
          _ ≤ 1 := by norm_num
      have hQB_nn : 0 ≤ lawQB ρ B (ys.yh ν x + v x) := by
        have h := QB_nonneg (z := ys.yh ν x + v x) hB_pos hρR1 (by
          have h1 : |ys.yh ν x + v x| ≤ B := (div_le_one hB_pos).mp hyhv_B
          nlinarith only [(abs_le.mp h1).1, hρR1, hB_pos])
        rwa [Real.rpow_natCast] at h
      have hQB_bd : lawQB ρ B (ys.yh ν x + v x) ≤ C_qb * (Nn.eval a) ^ 2 * (a + 1) ^ 2 * B⁻¹ := by
        have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + Cstrip * a)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_le 2
        have h2 : 1 + Cstrip * a ≤ (Cstrip + 1) * (a + 1) := by nlinarith only [ha1, hCstrip_pos]
        have hsq2 : (1 + Cstrip * a) ^ 2 ≤ (Cstrip + 1) ^ 2 * (a + 1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2 2
          linarith only [this, show ((Cstrip + 1) * (a + 1)) ^ 2 = (Cstrip + 1) ^ 2 * (a + 1) ^ 2 by ring]
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ (2 : ℝ) ^ ρ * (ys.yh ν x + v x) ^ 2 / B := h1
          _ ≤ (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2)) / B := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB_pos.le
              calc (ys.yh ν x + v x) ^ 2 ≤ Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 := by linarith only [hsq, show (Nn.eval a * (1 + Cstrip * a)) ^ 2 = Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 by ring]
                _ ≤ Nn.eval a ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
          _ = C_qb * (Nn.eval a) ^ 2 * (a + 1) ^ 2 * B⁻¹ := by dsimp only [C_qb]; rw [div_eq_mul_inv]; ring
      have hQB1 : lawQB ρ B (ys.yh ν x + v x) ≤ 1 := by
        have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + Cstrip * a)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_le 2
        exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hB_pos.le).trans
          (by linarith only [hQ2_strip]))
      have hhs_pt : |hs_fn x| ≤ M_R2 * P * (Δ + B⁻¹) := by
        have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
          obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
        have hsqE : √(E x) ≤ (Nn.eval a + 1) * P := by
          have hsqNn : √(Nn.eval a) ≤ Nn.eval a + 1 := by
            have := Real.sq_sqrt hNn_nn; nlinarith only [this, Real.sqrt_nonneg (Nn.eval a)]
          calc √(E x) ≤ √(Nn.eval a * P ^ 2) := Real.sqrt_le_sqrt hEx
            _ = √(Nn.eval a) * √(P ^ 2) := Real.sqrt_mul hNn_nn _
            _ = √(Nn.eval a) * P := by rw [Real.sqrt_sq hP_pos.le]
            _ ≤ (Nn.eval a + 1) * P := mul_le_mul_of_nonneg_right hsqNn hP_pos.le
        set w := v x + lawQB ρ B (ys.yh ν x + v x)
        have hw2 : |w| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hQB_nn]; linarith only [hv1, hQB1])
        have hw_bd : |w| ≤ (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
          have h1 : |w| ≤ |v x| + lawQB ρ B (ys.yh ν x + v x) := by
            have := abs_add_le (v x) (lawQB ρ B (ys.yh ν x + v x)); rwa [abs_of_nonneg hQB_nn] at this
          have h2 : Nn.eval a * Δ ≤ (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * Δ :=
            mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 by positivity]) hΔ_pos.le
          have h3 : C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 * B⁻¹ ≤
              (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * B⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith only [hNn_nn]) (inv_nonneg.mpr hB_pos.le)
          linarith only [h1, hv_le, hQB_bd, h2, h3]
        have halg : (f x + u x) * Real.exp w - f x - u x - f x * v x =
            f x * (Real.exp w - 1) - f x * v x + u x * (Real.exp w - 1) := by ring
        have hexp_w := hexp_lip w hw2
        have htri : |(f x + u x) * Real.exp w - f x - u x - f x * v x| ≤
            10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
          rw [halg]
          have h1 : |f x * (Real.exp w - 1) - f x * v x + u x * (Real.exp w - 1)| ≤
              |f x * (Real.exp w - 1)| + |f x * v x| + |u x * (Real.exp w - 1)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hf_nn] at h1
          have htA : f x * |Real.exp w - 1| ≤ 8 * Nn.eval a * |w| := by
            have := mul_le_mul hfx hexp_w (abs_nonneg _) hNn_nn; linarith only [this]
          have htB : f x * |v x| ≤ Nn.eval a * (Nn.eval a * Δ) := mul_le_mul hfx hv_le (abs_nonneg _) hNn_nn
          have htB' : Nn.eval a * (Nn.eval a * Δ) ≤
              (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
            have hA : Nn.eval a ≤ Nn.eval a + 1 := by linarith only []
            have hB : Nn.eval a ≤ Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 := by
              have h0 : 0 ≤ C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 := by positivity
              linarith only [h0]
            have hC : Δ ≤ Δ + B⁻¹ := by linarith only [inv_pos.mpr hB_pos]
            have hAB := mul_le_mul hA hB hNn_nn (by positivity)
            exact (mul_le_mul hAB hC hΔ_pos.le (by positivity)).trans_eq' (by ring)
          have htC : |u x| * |Real.exp w - 1| ≤ 8 * |w| := by
            have := mul_le_mul (by linarith only [hu1] : |u x| ≤ 1) hexp_w (abs_nonneg _) zero_le_one
            linarith only [this]
          have htAC : (8 * Nn.eval a + 8) * |w| ≤
              8 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
            have := mul_le_mul_of_nonneg_left hw_bd (by positivity : 0 ≤ 8 * (Nn.eval a + 1))
            linarith only [this]
          have hpos : 0 ≤ (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by positivity
          linarith only [h1, htA, htB, htB', htC, htAC, hpos]
        dsimp only [hs_fn]; unfold burnDensity
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hcoef : (Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) ≤ M_R2 := by
          dsimp only [M_R2]
          have h1 : Nn.eval a + 1 ≤ Nn.eval a + 4 := by linarith only []
          have h2 : Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 ≤
              (Nn.eval a + 4) ^ 2 * (C_qb * (a + 1) ^ 2 + 1) := by
            have hA : Nn.eval a ≤ (Nn.eval a + 4) ^ 2 := by nlinarith only [hNn_nn]
            have hB : Nn.eval a ^ 2 ≤ (Nn.eval a + 4) ^ 2 := by nlinarith only [hNn_nn]
            have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ C_qb * (a + 1) ^ 2)
            linarith only [hA, hC]
          have hsq : (Nn.eval a + 1) ^ 2 ≤ (Nn.eval a + 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          have hp := mul_le_mul hsq h2 (by positivity) (by positivity)
          have hpos : 0 ≤ (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1) := by positivity
          linarith only [hp, hpos, show (Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) =
            10 * ((Nn.eval a + 1) ^ 2 * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) by ring,
            show (Nn.eval a + 4) ^ 2 * ((Nn.eval a + 4) ^ 2 * (C_qb * (a + 1) ^ 2 + 1)) = (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1) by ring]
        have h1 : √(E x) * |(f x + u x) * Real.exp w - f x - u x - f x * v x| ≤ M_R2 * P * (Δ + B⁻¹) := by
          calc √(E x) * |(f x + u x) * Real.exp w - f x - u x - f x * v x|
              ≤ ((Nn.eval a + 1) * P) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹)) :=
                mul_le_mul hsqE htri (abs_nonneg _) (by positivity)
            _ = ((Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2))) * (P * (Δ + B⁻¹)) := by ring
            _ ≤ M_R2 * (P * (Δ + B⁻¹)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = M_R2 * P * (Δ + B⁻¹) := by ring
        rw [mul_assoc]
        exact (mul_le_mul hχ1 h1 (by positivity) zero_le_one).trans_eq (one_mul _)
      have hsq : hs_fn x ^ 2 ≤ (M_R2 * P * (Δ + B⁻¹)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhs_pt 2
      have hNn_le : Nn.eval a ≤ Nn.eval a + 4 := by linarith only []
      calc hs_fn x ^ 2 * gw a x
          ≤ (M_R2 * P * (Δ + B⁻¹)) ^ 2 * (Nn.eval a / P) :=
            mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
        _ = Nn.eval a * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by field_simp [hP_pos.ne']
        _ ≤ (Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by gcongr
    have hlen : bh - ζ ≤ 3 * (C.Kh + C.Kc + 1) * a / P := by
      have h1 : bh - ζ = (C.Kh + C.Kc) * Real.log P / P := by unfold bh ζ cutPoint; ring
      rw [h1]
      have hKcKh : 0 ≤ C.Kh + C.Kc := by linarith only [C.hKc, C.hKf, C.hKh]
      have hnum : (C.Kh + C.Kc) * Real.log P ≤ 3 * (C.Kh + C.Kc + 1) * a := by
        have hA := mul_le_mul_of_nonneg_left hlogP_le hKcKh; linarith only [hA, ha_pos]
      exact div_le_div_of_nonneg_right hnum hP_pos.le
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc ζ bh) :=
      (((hhs_cont.mono fun x hx => by show 0 ≤ x; linarith only [hζ_bh.1, hx.1]).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc
    have hmono := setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le)] at hmono
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    have hCst_ge : 3 * (C.Kh + C.Kc + 1) ≤ C_st := by dsimp only [C_st]; linarith only [C.hKc, C.hKf, C.hKh]
    calc ∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x
        ≤ (bh - ζ) * ((Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2) := hmono
      _ ≤ (3 * (C.Kh + C.Kc + 1) * a / P) * ((Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 3 * (C.Kh + C.Kc + 1) * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by field_simp [hP_pos.ne']
      _ ≤ C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by gcongr
  -- **Region 3 (`[bh, 2 * Xi]`): `∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x ≤ ... / P^2`**
  have hR3_int : (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x) ≤
      384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := by
    have hpt : ∀ x ∈ Icc bh (2 * Xi),
        hs_fn x ^ 2 * gw a x ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x) := by
      intro x hx
      have hx1 : 1 ≤ x := hζ_bh.2.2.1.le.trans hx.1
      have hx_pos : 0 < x := by linarith only [hx1]
      have hx_nn : 0 ≤ x := hx_pos.le
      have hE_eq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
        unfold E profEvalE profW; rw [abs_of_nonneg hx_nn]
      obtain ⟨hE_lo, hE_hi⟩ := hhot_sh x hx1
      rw [← hE_eq] at hE_lo hE_hi
      have hE_pos : 0 < E x := Real.exp_pos _
      -- Lower bound `-B ≤ ys.yh ν x` and upper bound `ys.yh ν x ≤ ρ * B`
      have hyh_ge : -B ≤ ys.yh ν x := by
        have h300R : 300 * C.R ≤ P := by
          have h1 : 300 * C.R + 2 ≤ β := le_trans (le_max_left _ _) hβR_s
          linarith only [h1, hFs.2.2.2.2.1]
        have h1x_le : 1 + x ≤ 3 * Xi := by linarith only [hx.2, hXi_ge4]
        have h1x_sq : (1 + x) ^ 2 ≤ 9 * Xi ^ 2 := by nlinarith only [h1x_le, hx_pos, hXi_ge4]
        have hratio : ys.lam ρ ^ 2 ≤ E x := by
          have hlam_eq : ys.lam ρ = C.R / Xi := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
          rw [hlam_eq, div_pow]
          have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
            rw [le_div_iff₀ (by positivity)]
            have := pow_le_pow_left₀ (by positivity) h300R 2
            linarith only [this, show (300 * C.R) ^ 2 = 9 * 10 ^ 4 * C.R ^ 2 by ring]
          calc C.R ^ 2 / Xi ^ 2
              ≤ (P ^ 2 / (9 * 10 ^ 4)) / Xi ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = P ^ 2 / (10 ^ 4 * (9 * Xi ^ 2)) := by ring
            _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [h1x_sq])
            _ ≤ E x := hE_lo
        rw [ChartCtx.lam_sq_eq ys ρ, hys_β] at hratio
        dsimp only [E] at hratio
        unfold profEvalE at hratio
        have hlog := Real.exp_le_exp.mp hratio
        unfold ChartState.yh ChartState.Wh
        rw [hys_β]
        linarith only [hlog]
      have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
        have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
        rwa [Real.rpow_natCast] at h
      have hyh_le : ys.yh ν x ≤ (ρ : ℝ) * B := by
        have hE24 : E x ≤ 24 * P ^ 2 := hE_hi.trans (div_le_self (by positivity) (by nlinarith only [hx1]))
        have hw_le : profW ν β x ≤ 6 * a + 4 := by
          have hlog := Real.log_le_log hE_pos hE24
          change Real.log (Real.exp (profW ν β x)) ≤ Real.log (24 * P ^ 2) at hlog
          rw [Real.log_exp, Real.log_mul (by norm_num) (sq_pos_of_pos hP_pos).ne', Real.log_pow] at hlog
          have hlog24 : Real.log 24 ≤ 4 := by
            have h24 : (24 : ℝ) ≤ Real.exp 4 := by
              have h1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
              have h4 := pow_le_pow_left₀ (by norm_num) h1 4
              rw [Real.exp_one_pow, Nat.cast_ofNat] at h4; norm_num at h4; linarith only [h4]
            have := Real.log_le_log (by norm_num) h24; rwa [Real.log_exp] at this
          push_cast at hlog; linarith only [hlog, hlog24, hlogP_le]
        have hWh_ge : -1 ≤ ys.Wh := by
          unfold ChartState.Wh calW
          have hlog1 : 1 ≤ Real.log β := by
            have he1 : Real.exp 1 ≤ β := by have := Real.exp_one_lt_d9; linarith only [this, hβ10]
            have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
          have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hlog1
          change -1 ≤ (2 * Real.log β + 2 * Real.log (Real.log β)) + 2 * y.h s
          linarith only [hlog1, hll, (abs_le.mp hh_abs).1]
        have hBb := (hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩).1
        have hlog_le_β : Real.log β ≤ β := by linarith only [Real.log_le_sub_one_of_pos hβ_pos]
        have ha_le_3β : a ≤ 3 * β := by linarith only [hFs.2.1, hlog_le_β]
        have hB_big' : 6 * a + 5 ≤ (ρ : ℝ) * B := by
          have hB20 : 20 * β + 20 ≤ B := by
            change 20 * β + (2 * |Real.log (3 * C.R)| + 20) ≤ B at hBb
            linarith only [hBb, abs_nonneg (Real.log (3 * C.R))]
          have : 6 * a + 5 ≤ B := by linarith only [hB20, ha_le_3β, hβ10]
          nlinarith only [this, hρR1, ha_pos]
        unfold ChartState.yh; rw [hys_β]; linarith only [hw_le, hWh_ge, hB_big']
      -- Extract `(N3)` at `x`
      obtain ⟨hfu_nn, hfu_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x hx
      change -(Nn.eval a * δ * √(x / bh)) ≤ v x at hv_lo
      change v x ≤ 2 * δ at hv_hi
      set Fbar : ℝ := Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
        (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
      have hfu_eq : ys.fullFuel ν ρ F x = f x + u x := by
        dsimp only [f, u]; unfold ChartState.fullFuel ChartState.rawZu; rw [hys_β]; ring
      rw [hfu_eq] at hfu_nn hfu_le
      -- Exponential comparison `exp(v + QB(yh + v)) ≤ 3 * exp(QB(yh))`
      set Y := 1 + ys.yh ν x / ((ρ : ℝ) * B)
      have hY_pos : 0 < Y := by
        dsimp only [Y]
        have h1 : -(1 / (ρ : ℝ)) ≤ ys.yh ν x / ((ρ : ℝ) * B) := by
          rw [← neg_div, div_le_div_iff₀ hρ0 (mul_pos hρ0 hB_pos)]; nlinarith only [hyh_ge, hρ0]
        have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have h3 : 1 / (ρ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ0 two_pos]; linarith only [h2]
        linarith only [h1, h3]
      set Xw := 1 + (ys.yh ν x + v x) / ((ρ : ℝ) * B)
      have hTh_pos : 0 < ys.Theta ρ := hctx.Theta_pos hρ hs_cc
      have hq_pos : 0 < ys.q := hctx.q_pos hs_cc
      have hqTh : ys.q * ys.Theta ρ = (ρ : ℝ) * B := Dyn.V.q_mul_Theta_eq hρ hβ_pos (hctx.K_pos s hs_cc)
      have hXw_eq : Xw = T (y.τ s) (ys.lam ρ * x) / ys.Theta ρ := by
        dsimp only [Xw]
        have hyhv : ys.yh ν x + v x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) := by
          dsimp only [v]; unfold ChartState.yh ChartState.rawZv
          have hτ : ys.τ = y.τ s := rfl; rw [hτ]; ring
        rw [hyhv, ← hqTh]; field_simp [hq_pos.ne', hTh_pos.ne']; ring
      have hXw_nn : 0 ≤ Xw := by rw [hXw_eq]; exact div_nonneg (hTcap (ys.lam ρ * x)).1 hTh_pos.le
      have hXw_le : Xw ≤ Ccap2 :=
        ((hXw_eq.le).trans ((div_le_iff₀ hTh_pos).mpr (hTcap (ys.lam ρ * x)).2)).trans (le_max_right _ _)
      have hexp_cmp : Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by
        have hdiff_id : v x + lawQB ρ B (ys.yh ν x + v x) = lawQB ρ B (ys.yh ν x) + B * (Xw ^ ρ - Y ^ ρ) := by
          unfold lawQB; dsimp only [Xw, Y]; ring
        rw [hdiff_id, Real.exp_add]
        have hBdiff : B * (Xw ^ ρ - Y ^ ρ) ≤ 1 := by
          rcases le_or_gt (v x) 0 with hv0 | hv0
          · have hXY : Xw ≤ Y := by
              dsimp only [Xw, Y]
              linarith only [div_le_div_of_nonneg_right (by linarith only [hv0] : ys.yh ν x + v x ≤ ys.yh ν x) (by positivity : 0 ≤ (ρ : ℝ) * B)]
            have hpow : Xw ^ ρ ≤ Y ^ ρ := pow_le_pow_left₀ hXw_nn hXY ρ
            have := mul_nonpos_of_nonneg_of_nonpos hB_pos.le (by linarith only [hpow] : Xw ^ ρ - Y ^ ρ ≤ 0)
            linarith only [this]
          · have hYX : Y ≤ Xw := by
              dsimp only [Xw, Y]
              linarith only [div_le_div_of_nonneg_right (by linarith only [hv0] : ys.yh ν x ≤ ys.yh ν x + v x) (by positivity : 0 ≤ (ρ : ℝ) * B)]
            have hmv := rpow_sub_rpow_le_mul hY_pos hYX hρR1
            rw [Real.rpow_natCast, Real.rpow_natCast] at hmv
            have hXmY : Xw - Y = v x / ((ρ : ℝ) * B) := by dsimp only [Xw, Y]; ring
            have hXrpow : Xw ^ ((ρ : ℝ) - 1) = Xw ^ (ρ - 1) := by
              rw [← Real.rpow_natCast, Nat.cast_sub hρ1, Nat.cast_one]
            rw [hXmY, hXrpow] at hmv
            have h1 : B * (Xw ^ ρ - Y ^ ρ) ≤ Xw ^ (ρ - 1) * v x := by
              calc B * (Xw ^ ρ - Y ^ ρ) ≤ B * ((ρ : ℝ) * Xw ^ (ρ - 1) * (v x / ((ρ : ℝ) * B))) :=
                    mul_le_mul_of_nonneg_left hmv hB_pos.le
                _ = Xw ^ (ρ - 1) * v x := by field_simp [hρ0.ne', hB_pos.ne']
            have h2 : Xw ^ (ρ - 1) * v x ≤ Ccap2 ^ (ρ - 1) * (2 * δ) :=
              mul_le_mul (pow_le_pow_left₀ hXw_nn hXw_le (ρ - 1)) hv_hi hv0.le (by positivity)
            linarith only [h1, h2, hCcap2_δ]
        have he1 : Real.exp (B * (Xw ^ ρ - Y ^ ρ)) ≤ 3 :=
          (Real.exp_le_exp.mpr hBdiff).trans (by have := Real.exp_one_lt_d9; linarith only [this])
        calc Real.exp (lawQB ρ B (ys.yh ν x)) * Real.exp (B * (Xw ^ ρ - Y ^ ρ))
            ≤ Real.exp (lawQB ρ B (ys.yh ν x)) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
          _ = 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by ring
      have hEFbar : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar ≤ Cstar * a := by
        have hcancel : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar =
            Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
          dsimp only [Fbar]; field_simp [hE_pos.ne', (Real.exp_pos _).ne']
        rw [hcancel]
        have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_le1]
        have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hJf6])
        have hbhx : √(bh / x) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact (div_le_one hx_pos).mpr hx.1
        calc Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x)
            ≤ Cstar * a * 1 * 1 * 1 := by gcongr
          _ = Cstar * a := by ring
      have hEFbar0 : E x * Fbar ≤ Cstar * a := by
        have h1 : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQyh_nn
        calc E x * Fbar = E x * 1 * Fbar := by ring
          _ ≤ E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar := by
              have hFbar_nn : 0 ≤ Fbar := by dsimp only [Fbar]; positivity
              gcongr
          _ ≤ Cstar * a := hEFbar
      have hinv_sqE : (√(E x))⁻¹ ≤ 100 * (1 + x) / P := by
        have hlo : P / (100 * (1 + x)) ≤ √(E x) := by
          have heq : P / (100 * (1 + x)) = √(P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) := by
            rw [Real.sqrt_div (sq_nonneg P), Real.sqrt_sq hP_pos.le,
              show (10 : ℝ) ^ 4 * (1 + x) ^ 2 = (100 * (1 + x)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          rw [heq]; exact Real.sqrt_le_sqrt hE_lo
        have h1 := inv_anti₀ (by positivity : 0 < P / (100 * (1 + x))) hlo
        rwa [inv_div] at h1
      have hv_abs : |v x| ≤ (Nn.eval a + 2) * (1 + x) := by
        have hxbh : √(x / bh) ≤ 1 + x := by
          have h1 : x / bh ≤ x := div_le_self hx_nn hζ_bh.2.2.1.le
          have h2 : √x ≤ 1 + x := by have := Real.sq_sqrt hx_nn; nlinarith only [this, Real.sqrt_nonneg x]
          exact (Real.sqrt_le_sqrt h1).trans h2
        have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : Nn.eval a * δ * √(x / bh) ≤ Nn.eval a * 1 * (1 + x) := by
            have := Nn.eval_nonneg ha_pos.le; gcongr
          have h2 : 0 ≤ 2 * (1 + x) := by positivity
          linarith only [hv_lo, h1, h2]
        · have h1 : 2 * δ ≤ 2 * (1 + x) := by nlinarith only [hδ_le1, hx1]
          have h2 : 0 ≤ Nn.eval a * (1 + x) := mul_nonneg (Nn.eval_nonneg ha_pos.le) (by positivity)
          linarith only [hv_hi, h1, h2]
      have hf_nn : 0 ≤ f x := ((hF_up ν hν β hβFu_s).1 x hx_nn).1.le
      have hhs_pt : |hs_fn x| ≤ 600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
        have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
          obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
        have hsqE_pos : 0 < √(E x) := Real.sqrt_pos.mpr hE_pos
        have hsqE_mul : √(E x) = E x * (√(E x))⁻¹ := by
          have hsq := Real.mul_self_sqrt hE_pos.le
          field_simp [hsqE_pos.ne']; linarith only [hsq]
        change |χ (ys.lam ρ * x) * √(E x) *
            ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x)| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg hsqE_pos.le]
        have halg : (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x =
            (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x := by ring
        rw [halg]
        have htri : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
            (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + (f x + u x) + f x * |v x| := by
          have h1 : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))| + |f x + u x| + |f x * v x| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hfu_nn, abs_mul, abs_of_nonneg hf_nn] at h1
          exact h1
        have ht1 : √(E x) * ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) ≤
            300 * Cstar * a * (1 + x) / P := by
          calc √(E x) * ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)))
              ≤ √(E x) * (Fbar * (3 * Real.exp (lawQB ρ B (ys.yh ν x)))) := by
                have hFbar_nn : 0 ≤ Fbar := by dsimp only [Fbar]; positivity
                exact mul_le_mul_of_nonneg_left (mul_le_mul hfu_le hexp_cmp (Real.exp_pos _).le hFbar_nn) hsqE_pos.le
            _ = 3 * (E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar) * (√(E x))⁻¹ := by
                (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ 3 * (Cstar * a) * (100 * (1 + x) / P) := by gcongr
            _ = 300 * Cstar * a * (1 + x) / P := by ring
        have ht2 : √(E x) * (f x + u x) ≤ 100 * Cstar * a * (1 + x) / P := by
          calc √(E x) * (f x + u x)
              ≤ √(E x) * Fbar := mul_le_mul_of_nonneg_left hfu_le hsqE_pos.le
            _ = (E x * Fbar) * (√(E x))⁻¹ := by (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ (Cstar * a) * (100 * (1 + x) / P) := by gcongr
            _ = 100 * Cstar * a * (1 + x) / P := by ring
        have ht3 : √(E x) * (f x * |v x|) ≤ 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P := by
          calc √(E x) * (f x * |v x|)
              ≤ (√(E x) * Fbar) * ((Nn.eval a + 2) * (1 + x)) := by
                rw [← mul_assoc]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le hsqE_pos.le) hv_abs (abs_nonneg _)
                  (by dsimp only [Fbar]; positivity)
            _ = ((E x * Fbar) * (√(E x))⁻¹) * ((Nn.eval a + 2) * (1 + x)) := by (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ ((Cstar * a) * (100 * (1 + x) / P)) * ((Nn.eval a + 2) * (1 + x)) := by
                have := Nn.eval_nonneg ha_pos.le; gcongr
            _ = 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P := by ring
        have h1x_le : (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx1]
        have hmul := mul_le_mul_of_nonneg_left htri hsqE_pos.le
        have htot : √(E x) * |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
            600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
          have hA : 400 * Cstar * a * (1 + x) / P ≤ 400 * Cstar * a * (1 + x) ^ 2 / P := by gcongr
          have hB : 400 * Cstar * a * (1 + x) ^ 2 / P + 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P ≤
              600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
            have hNn_nn := Nn.eval_nonneg ha_pos.le
            have hpos : 0 ≤ Cstar * a * (1 + x) ^ 2 / P := by positivity
            have hN : 400 + 100 * (Nn.eval a + 2) ≤ 600 * (Nn.eval a + 4) := by linarith only [hNn_nn]
            calc 400 * Cstar * a * (1 + x) ^ 2 / P + 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P
                = (400 + 100 * (Nn.eval a + 2)) * (Cstar * a * (1 + x) ^ 2 / P) := by ring
              _ ≤ (600 * (Nn.eval a + 4)) * (Cstar * a * (1 + x) ^ 2 / P) := mul_le_mul_of_nonneg_right hN hpos
              _ = 600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by ring
          rw [mul_add, mul_add] at hmul
          have h300 : 300 * Cstar * a * (1 + x) / P + 100 * Cstar * a * (1 + x) / P =
              400 * Cstar * a * (1 + x) / P := by ring
          linarith only [hmul, ht1, ht2, ht3, h300, hA, hB]
        rw [mul_assoc]
        exact (mul_le_mul hχ1 htot (by positivity) zero_le_one).trans_eq (one_mul _)
      have hsq : hs_fn x ^ 2 ≤ (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4 := by
        rw [← sq_abs]
        calc |hs_fn x| ^ 2 ≤ (600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hhs_pt 2
          _ = (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4 := by ring
      have h1x4_gw : (1 + x) ^ 4 * gw a x ≤ 384 * Real.exp (-x) := by
        have h1x2 : 1 + x ≤ 2 * x := by linarith only [hx1]
        have h1x4 : (1 + x) ^ 4 ≤ 16 * x ^ 4 := by
          have := pow_le_pow_left₀ (by positivity) h1x2 4
          linarith only [this, show (2 * x) ^ 4 = 16 * x ^ 4 by ring]
        have hx4_exp : x ^ 4 ≤ 24 * Real.exp x := by
          have hsum := Real.sum_le_exp_of_nonneg hx_nn 5
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          have : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
          linarith only [hsum, this]
        have hgw_le : gw a x ≤ Real.exp (-(2 * x)) := by
          unfold gw; apply Real.exp_le_exp.mpr
          have hx2 : x ≤ x ^ 2 := by nlinarith only [hx1]
          nlinarith only [ha5, hx2]
        have heq : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 + x) ^ 4 * gw a x
            ≤ (16 * (24 * Real.exp x)) * Real.exp (-(2 * x)) :=
              mul_le_mul (h1x4.trans (mul_le_mul_of_nonneg_left hx4_exp (by norm_num))) hgw_le (gw_pos a x).le (by positivity)
          _ = 384 * (Real.exp x * Real.exp (-(2 * x))) := by ring
          _ = 384 * Real.exp (-x) := by rw [heq]
      calc hs_fn x ^ 2 * gw a x
          ≤ ((600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4) * gw a x :=
            mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
        _ = (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * ((1 + x) ^ 4 * gw a x) := by ring
        _ ≤ (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (384 * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h1x4_gw (by positivity)
        _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x) := by ring
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc bh (2 * Xi)) :=
      (((hhs_cont.mono fun x (hx : x ∈ Icc bh (2 * Xi)) => by show (0 : ℝ) ≤ x; linarith only [hζ_bh.2.2.1, hx.1]).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc
    have hint_rhs : IntegrableOn (fun x => 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x))
        (Icc bh (2 * Xi)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc
    have hbh_le_2Xi : bh ≤ 2 * Xi := by linarith only [hζ_bh.2.2.2, hXi_ge4]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt
    have hrew_exp : (∫ x in Icc bh (2 * Xi), Real.exp (-x)) = ∫ x in bh..(2 * Xi), Real.exp (-x) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hbh_le_2Xi]
    rw [integral_const_mul, hrew_exp] at hmono
    have hexp_int : ∫ x in bh..(2 * Xi), Real.exp (-x) ≤ 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := bh) (b := 2 * Xi)
        (f := fun x => -Real.exp (-x)) (f' := fun x => Real.exp (-x))
        (fun x _ => (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring))
        (Real.continuous_exp.comp continuous_neg).continuousOn.intervalIntegrable
      rw [hftc]
      have h1 : Real.exp (-bh) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hζ_bh.2.2.1])
      linarith only [h1, Real.exp_pos (-(2 * Xi))]
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    calc ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x
        ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * ∫ x in bh..(2 * Xi), Real.exp (-x) := hmono
      _ ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := mul_one _
  -- **Combine all 3 regions into `xNorm a hs_fn ≤ Nburn.eval a * (P ^ (-1/4) + Δ + B⁻¹)`**
  refine ⟨hhs_mem, hnu_mem, hnv_mem, ?_⟩
  have hR1_int : (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) ≤ (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc (0 : ℝ) ζ) :=
      (((hhs_cont.mono fun x (hx : x ∈ Icc (0 : ℝ) ζ) => hx.1).pow 2).mul (continuous_gw a).continuousOn).integrableOn_Icc
    have hmono := setIntegral_mono_on hint_lhs
      (integrableOn_const (C := (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc
      fun x hx => by
        have hsq : hs_fn x ^ 2 ≤ (3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR1 x hx) 2
        have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha_pos, sq_nonneg x])
        calc hs_fn x ^ 2 * gw a x ≤ (3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ))) ^ 2 * 1 :=
              mul_le_mul hsq hgw1 (gw_pos a x).le (by positivity)
          _ = (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hζ_bh.1]), sub_zero] at hmono
    calc ∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x
        ≤ ζ * ((3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) := hmono
      _ ≤ 1 * ((3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hζ_bh.2.1.le (by positivity)
      _ = (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := one_mul _
  have hIoi_eq : (∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x) =
      (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) +
      (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) +
      (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x) := by
    have htrunc : (∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x) =
        ∫ x in Ioc (0 : ℝ) (2 * Xi), hs_fn x ^ 2 * gw a x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self
        (Filter.Eventually.of_forall fun x hx => ?_)
      have hge : 2 * Xi ≤ x := by
        by_contra hlt; exact hx.2 ⟨hx.1, le_of_not_ge hlt⟩
      rw [hhs_zero_far x hge, zero_pow two_ne_zero, zero_mul]
    have hsplit1 : Ioc (0 : ℝ) (2 * Xi) = Ioc 0 ζ ∪ Ioc ζ (2 * Xi) :=
      (Ioc_union_Ioc_eq_Ioc (by linarith only [hζ_bh.1]) (by linarith only [hζ_bh.2.1, hXi_ge4])).symm
    have hsplit2 : Ioc ζ (2 * Xi) = Ioc ζ bh ∪ Ioc bh (2 * Xi) :=
      (Ioc_union_Ioc_eq_Ioc (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le) (by linarith only [hζ_bh.2.2.2, hXi_ge4])).symm
    have hint0 : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Ioc (0 : ℝ) (2 * Xi)) :=
      ((((hhs_cont.mono fun x (hx : x ∈ Icc (0 : ℝ) (2 * Xi)) => hx.1).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [htrunc, hsplit1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint0.mono_set (Ioc_subset_Ioc_right (by linarith only [hζ_bh.2.1, hXi_ge4])))
        (hint0.mono_set (Ioc_subset_Ioc_left (by linarith only [hζ_bh.1]))),
      hsplit2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint0.mono_set (Ioc_subset_Ioc (by linarith only [hζ_bh.1]) (by linarith only [hζ_bh.2.2.2, hXi_ge4])))
        (hint0.mono_set (Ioc_subset_Ioc_left (by linarith only [hζ_bh.2.2.1]))),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, add_assoc]
  set S_sc : ℝ := P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹
  have hS_sc_pos : 0 < S_sc := by dsimp only [S_sc]; positivity
  have hP2_le : (1 : ℝ) / P ^ 2 ≤ (P ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast (P ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hP_pos.le, one_div,
      ← Real.rpow_natCast P 2, ← Real.rpow_neg hP_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hNburn_ge : (3000 * a ^ 2) ^ 2 + C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 +
      384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 ≤ Nburn.eval a ^ 2 := by
    rw [hNburn_eval a]
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    have hM_le : M_R2 ≤ 100 * (C_qb + 1) * (a + 1) ^ 2 * (Nn.eval a + 4) ^ 4 := by
      dsimp only [M_R2]
      have h1' : C_qb * (a + 1) ^ 2 + 1 ≤ (C_qb + 1) * (a + 1) ^ 2 := by nlinarith only [ha1, hC_qb_pos]
      have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 100 * (Nn.eval a + 4) ^ 4)
      linarith only [this]
    exact burnDensity_poly_dom hC_st_pos hC_qb_pos hCstar ha1 hNn_nn hM_R2_pos hM_le
  have htot_int : ∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x ≤ (Nburn.eval a * S_sc) ^ 2 := by
    rw [hIoi_eq]
    have hP14_le : (P ^ (-(1 / 4 : ℝ))) ^ 2 ≤ S_sc ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hP_pos.le _) (by dsimp only [S_sc]; linarith only [hΔ_pos, inv_pos.mpr hB_pos]) 2
    have hΔB_le : (Δ + B⁻¹) ^ 2 ≤ S_sc ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [S_sc]; linarith only [Real.rpow_pos_of_pos hP_pos (-(1 / 4 : ℝ))]) 2
    have hR3' : ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x ≤
        384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * S_sc ^ 2 := by
      calc ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x
          ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := hR3_int
        _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * (1 / P ^ 2) := by ring
        _ ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * S_sc ^ 2 :=
            mul_le_mul_of_nonneg_left (hP2_le.trans hP14_le) (by positivity)
    have hR1' : ∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x ≤ (3000 * a ^ 2) ^ 2 * S_sc ^ 2 :=
      hR1_int.trans (mul_le_mul_of_nonneg_left hP14_le (by positivity))
    have hR2' : ∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * S_sc ^ 2 :=
      hR2_int.trans (mul_le_mul_of_nonneg_left hΔB_le (by have := Nn.eval_nonneg ha_pos.le; positivity))
    have hsum := add_le_add (add_le_add hR1' hR2') hR3'
    calc (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) + (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) +
          (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x)
        ≤ ((3000 * a ^ 2) ^ 2 + C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 +
            384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2) * S_sc ^ 2 :=
          hsum.trans_eq (by rw [← add_mul, ← add_mul])
      _ ≤ (Nburn.eval a) ^ 2 * S_sc ^ 2 := mul_le_mul_of_nonneg_right hNburn_ge (sq_nonneg _)
      _ = (Nburn.eval a * S_sc) ^ 2 := (mul_pow _ _ 2).symm
  unfold xNorm
  exact (Real.sqrt_le_sqrt htot_int).trans_eq (Real.sqrt_sq (mul_nonneg (Nburn.eval_nonneg ha_pos.le) hS_sc_pos.le))


end ThermoBlowup.Dyn.Final.A
