/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 2): Proof of Lemma `rc9:layer` (#60)

Proves `ThermoBlowup.Dyn.rc9_layer_statement'` unconditionally (from the snapshot profile
estimates `ColdDepthFacts`, `AssemblyFacts`, `AssemblyScales`, `EdgeLayer`, `EdgeLayerShape`).
-/
import ThermoBlowup.DynStmtR6
import ThermoBlowup.EdgeLayerShape
import ThermoBlowup.ColdDepthFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIC

private lemma oneAddPow_coeff_zero (C : ℝ) (hC : 0 < C) :
    ∀ k : ℕ, (PosPoly.oneAddPow C hC k).coeff 0 = C
  | 0 => by simp [PosPoly.oneAddPow, PosPoly.const]
  | k + 1 => by
    simp [PosPoly.oneAddPow, PosPoly.mul, PosPoly.linear, oneAddPow_coeff_zero C hC k]

private lemma exists_oneAddPow (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ p : PosPoly, p.coeff 0 = C ∧ ∀ a : ℝ, p.eval a = C * (1 + a) ^ k :=
  ⟨PosPoly.oneAddPow C hC k, oneAddPow_coeff_zero C hC k, PosPoly.eval_oneAddPow C hC k⟩

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h2 : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma hasDerivAt_gmL (a L t : ℝ) :
    HasDerivAt (gmL a L) (-(a * L * t) * gmL a L t) t := by
  unfold gmL
  have h1 : HasDerivAt (fun s => -(a * L * s ^ 2 / 2)) (-(a * L * t)) t := by
    have := (((hasDerivAt_pow 2 t).const_mul (a * L)).div_const 2).neg
    convert this using 1
    push_cast; ring
  convert h1.exp using 1
  ring

private lemma gwNu_eq_gmL (a ν x : ℝ) : gwNu a ν x = gmL a ν⁻¹ x := by
  unfold gwNu gmL
  congr 1
  rw [div_eq_mul_inv]
  ring

private lemma cutPoint_neg_eq_coldZeta (K ν β : ℝ) :
    cutPoint (-K) (refP ν β) = coldZeta K (refA ν β) := by
  unfold cutPoint coldZeta refP
  ring

private lemma profW_image_Ici_eq_range (ν β : ℝ) :
    profW ν β '' Ici (0 : ℝ) = Set.range (refW canonK canonK' ν β) := by
  ext r
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨|x|, abs_nonneg x, ?_⟩
    unfold profW
    rw [refW_eq_abs, abs_abs]

private lemma refDepth_eq_refWmax_sub (ν β x : ℝ) :
    refDepth ν β x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x := by
  unfold refDepth refWmax
  rw [profW_image_Ici_eq_range]
  rfl

private lemma hasDerivAt_even_abs {g g' : ℝ → ℝ} (hg0 : g' 0 = 0)
    {X : ℝ} (hX : 0 ≤ X) (hd : ∀ t ∈ Icc 0 X, HasDerivAt g (g' t) t) :
    ∀ t ∈ Icc 0 X, HasDerivAt (fun s => g |s|) (g' t) t := by
  intro t ht
  rcases ht.1.lt_or_eq with hpos | rfl
  · have hmem : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds hpos
    exact (hd t ht).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun s hs => by simp [abs_of_pos (mem_Ioi.mp hs)])
  · have hd0 : HasDerivAt g (0 : ℝ) (0 : ℝ) := by simpa [hg0] using hd 0 ⟨le_rfl, hX⟩
    have hR : HasDerivWithinAt (fun s : ℝ => g |s|) (0 : ℝ) (Ici (0 : ℝ)) 0 :=
      hd0.hasDerivWithinAt.congr (fun s hs => by simp [abs_of_nonneg (mem_Ici.mp hs)]) (by simp)
    have hL : HasDerivWithinAt (fun s : ℝ => g |s|) (0 : ℝ) (Iic (0 : ℝ)) 0 := by
      have hneg : HasDerivAt (fun s : ℝ => g (-s)) (0 : ℝ) (0 : ℝ) := by
        have h1 : HasDerivAt (g ∘ fun s : ℝ => -s) (0 * -1) (0 : ℝ) :=
          HasDerivAt.comp (0 : ℝ) (by simpa using hd0) (hasDerivAt_neg (0 : ℝ))
        rw [zero_mul] at h1
        exact h1
      exact hneg.hasDerivWithinAt.congr (fun s hs => by simp [abs_of_nonpos (mem_Iic.mp hs)]) (by simp)
    have hu := hL.union hR
    have huniv : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := Iic_union_Ici
    rw [huniv, hasDerivWithinAt_univ] at hu
    rw [hg0]
    exact hu

private lemma pow11_div_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 11 / 39916800 ≤ Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x hx 11
  have h2 : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
  rwa [h2] at h1

private lemma sqrt_le_one_add {a : ℝ} (ha : 0 ≤ a) : √a ≤ 1 + a := by
  have h1 : √a ≤ √((1 + a) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at h1

private lemma cutsData_seven_le_K (C : CutsData) : 7 ≤ C.K := by
  have h1 : 146 ≤ C.Kin := by linarith [C.hH, C.hKin_gt_prof]
  have h2 : 1176 ≤ C.Kout := by linarith [C.hKout_eq, abs_nonneg innerC0]
  linarith [C.hK_ge_out]

/-- Helper: `μ / 2 ≤ μ - exp(w(x)) ≤ μ` on `[0, aEll β y]` for `β ≥ 4 * 10^10`. -/
private lemma layer_k_bounds {ν β Kc : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hβ410 : (4 * 10 ^ 10 : ℝ) ≤ β)
    (CF : ColdFacts canonK canonK' ν Kc β)
    (Fa : AsmFacts canonK canonK' β ν (mZero canonK canonK' β ν))
    (hmu_asymp : |refMu ν β -
        refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β *
        (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν))))) :
    ∀ x ∈ Icc 0 (aEll β (mZero canonK canonK' β ν)),
      refMu ν β / 2 ≤ refMu ν β - Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ∧
      refMu ν β - Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤ refMu ν β := by
  set y := mZero canonK canonK' β ν
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  have hν0 : 0 < ν := by linarith
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have hβ0 : 0 < β := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) CF.hPb
  have hlogβ : 10 ^ 6 ≤ Real.log β := CF.hlogβ
  set Mμ := a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))
  have hMμ_pos : 0 < Mμ := by positivity
  have hμ_lo_M : Mμ / 2 ≤ μ := by
    have h5 : 5 / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
    have habs := (abs_le.mp hmu_asymp).1
    have h5M : 5 / a * Mμ ≤ Mμ / 2 := by
      calc 5 / a * Mμ ≤ 1 / 2 * Mμ := mul_le_mul_of_nonneg_right h5 hMμ_pos.le
        _ = Mμ / 2 := by ring
    linarith
  have hsq_lo : 1 ≤ √(2 * a / (π * ν)) := by
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    rw [one_le_div (by positivity)]
    have hπ := Real.pi_lt_four
    nlinarith [hν2]
  have hexp_a : Real.exp a ≤ β ^ 2 * Real.log β * Real.exp 7 := by
    have hCFa : |a - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 := CF.haβ
    have ha_up : a ≤ 2 * Real.log β + Real.log (Real.log β) + 7 := by
      linarith [(abs_le.mp hCFa).2]
    calc Real.exp a ≤ Real.exp (2 * Real.log β + Real.log (Real.log β) + 7) :=
          Real.exp_le_exp.mpr ha_up
      _ = Real.exp (2 * Real.log β) * Real.exp (Real.log (Real.log β)) * Real.exp 7 := by
          rw [Real.exp_add, Real.exp_add]
      _ = β ^ 2 * Real.log β * Real.exp 7 := by
          rw [show (2 : ℝ) * Real.log β = ((2 : ℕ) : ℝ) * Real.log β by norm_num,
            Real.exp_nat_mul, Real.exp_log hβ0, Real.exp_log (by linarith)]
  have hexp_neg : (β ^ 2 * Real.log β * Real.exp 7)⁻¹ ≤ Real.exp (-(a / (2 * ν))) := by
    have h1 : -a ≤ -(a / (2 * ν)) := by
      have : a / (2 * ν) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    calc (β ^ 2 * Real.log β * Real.exp 7)⁻¹ ≤ (Real.exp a)⁻¹ :=
          inv_anti₀ (Real.exp_pos a) hexp_a
      _ = Real.exp (-a) := (Real.exp_neg a).symm
      _ ≤ Real.exp (-(a / (2 * ν))) := Real.exp_le_exp.mpr h1
  have hμ_lo : (4 * β ^ 2 * Real.exp 7)⁻¹ ≤ μ / 2 := by
    have hM_lo : (β ^ 2 * Real.exp 7)⁻¹ ≤ Mμ := by
      have hlog_pos : 0 < Real.log β := by linarith
      have h1 : Real.log β * 1 ≤ a * √(2 * a / (π * ν)) :=
        mul_le_mul CF.hloga hsq_lo zero_le_one ha0.le
      have h2 : Real.log β * (β ^ 2 * Real.log β * Real.exp 7)⁻¹ ≤ Mμ :=
        mul_le_mul (by linarith) hexp_neg (by positivity) (by positivity)
      have h3 : Real.log β * (β ^ 2 * Real.log β * Real.exp 7)⁻¹ = (β ^ 2 * Real.exp 7)⁻¹ := by
        field_simp
      linarith
    have : (4 * β ^ 2 * Real.exp 7)⁻¹ = (β ^ 2 * Real.exp 7)⁻¹ / 4 := by ring
    linarith
  have hlog_sq : Real.log β ^ 2 ≤ 4 * β := by
    have hsq : Real.log (√β) ≤ √β :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβ0)).trans (by linarith)
    have hlsq : Real.log β = 2 * Real.log (√β) := by
      rw [Real.log_sqrt hβ0.le]; ring
    have h1 : Real.log β ≤ 2 * √β := by linarith
    have h2 : Real.log β ^ 2 ≤ (2 * √β) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (2 * √β) ^ 2 = 4 * β := by rw [mul_pow, Real.sq_sqrt hβ0.le]; ring
    linarith
  have ha_sq : a ^ 2 ≤ 36 * β := by
    have h1 : a ^ 2 ≤ (3 * Real.log β) ^ 2 := pow_le_pow_left₀ ha0.le CF.halog 2
    nlinarith
  have hexp7 : Real.exp 7 ≤ 2187 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_three.le 7
    norm_num at this ⊢; linarith
  have hcmp : 12 * 10 ^ 4 * a ^ 2 / β ^ 4 ≤ (4 * β ^ 2 * Real.exp 7)⁻¹ := by
    rw [div_le_iff₀ (by positivity), mul_comm _ (β ^ 4), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hA : 12 * 10 ^ 4 * a ^ 2 ≤ 12 * 10 ^ 4 * (36 * β) :=
      mul_le_mul_of_nonneg_left ha_sq (by norm_num)
    have hB : 4 * β ^ 2 * Real.exp 7 ≤ 4 * β ^ 2 * 2187 :=
      mul_le_mul_of_nonneg_left hexp7 (by positivity)
    have h1 := mul_le_mul hA hB (by positivity) (by positivity)
    have h2 : 12 * 10 ^ 4 * (36 * β) * (4 * β ^ 2 * 2187) ≤ β ^ 4 := by
      have hcoef : (12 * 10 ^ 4 * 36 * 4 * 2187 : ℝ) ≤ 4 * 10 ^ 10 := by norm_num
      calc 12 * 10 ^ 4 * (36 * β) * (4 * β ^ 2 * 2187)
          = (12 * 10 ^ 4 * 36 * 4 * 2187) * β ^ 3 := by ring
        _ ≤ β * β ^ 3 := mul_le_mul_of_nonneg_right (hcoef.trans hβ410) (by positivity)
        _ = β ^ 4 := by ring
    exact h1.trans h2
  intro x hx
  refine ⟨?_, by linarith [Real.exp_pos (asmW canonK canonK' β ν y x)]⟩
  obtain ⟨-, hweq, -, -, hwle⟩ := Fa.cold x hx
  set θ := cutZ β * y.2.2.2.2
  set q := coldQ ν y.2.2.2.1 θ
  have hq_le : q ≤ 10 ^ 4 / β ^ 6 := Fa.hq
  have hq_eq : Real.exp θ = ν * P ^ 2 * q := by
    unfold q coldQ
    have hPstar_ne : Pstar a ≠ 0 := hP0.ne'
    change Real.exp θ = ν * Pstar a ^ 2 * (Real.exp θ / (ν * Pstar a ^ 2))
    field_simp [hPstar_ne]
  have h800 : 800 * β * q ≤ 1 := by
    have h1 : 800 * β * q ≤ 800 * β * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    have h2 : 800 * β * (10 ^ 4 / β ^ 6) = 8 * 10 ^ 6 / β ^ 5 := by field_simp; ring
    have h3 : 8 * 10 ^ 6 / β ^ 5 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (10 ^ 10 : ℝ) ^ 5 ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      norm_num at this ⊢; linarith
    linarith
  have hexp_θ : Real.exp θ ≤ 4 * 10 ^ 4 * a ^ 2 / β ^ 4 := by
    rw [hq_eq]
    have hP2 : P ^ 2 ≤ (2 * β * a) ^ 2 := pow_le_pow_left₀ hP0.le CF.hPβa 2
    have hνP2 : ν * P ^ 2 ≤ 4 * β ^ 2 * a ^ 2 := by
      calc ν * P ^ 2 ≤ 1 * (2 * β * a) ^ 2 := mul_le_mul hν2.le hP2 (sq_nonneg P) zero_le_one
        _ = 4 * β ^ 2 * a ^ 2 := by ring
    have h1 : ν * P ^ 2 * q ≤ (4 * β ^ 2 * a ^ 2) * (10 ^ 4 / β ^ 6) :=
      mul_le_mul hνP2 hq_le (by unfold q coldQ; positivity) (by positivity)
    have h2 : (4 * β ^ 2 * a ^ 2) * (10 ^ 4 / β ^ 6) = 4 * 10 ^ 4 * a ^ 2 / β ^ 4 := by
      field_simp
    linarith
  have hexp_w : Real.exp (asmW canonK canonK' β ν y x) ≤ 12 * 10 ^ 4 * a ^ 2 / β ^ 4 := by
    rw [hweq]
    calc Real.exp ((cPiece canonK canonK' β ν y).2.2.1 x)
        ≤ Real.exp (θ + 800 * β * q) := Real.exp_le_exp.mpr hwle
      _ = Real.exp θ * Real.exp (800 * β * q) := Real.exp_add _ _
      _ ≤ (4 * 10 ^ 4 * a ^ 2 / β ^ 4) * Real.exp 1 :=
          mul_le_mul hexp_θ (Real.exp_le_exp.mpr h800) (Real.exp_pos _).le (by positivity)
      _ ≤ (4 * 10 ^ 4 * a ^ 2 / β ^ 4) * 3 :=
          mul_le_mul_of_nonneg_left exp_one_lt_three.le (by positivity)
      _ = 12 * 10 ^ 4 * a ^ 2 / β ^ 4 := by ring
  linarith

/-- Helper: `1 ≤ asmF ... (aEll β y)` by right continuity from the middle region. -/
private lemma layer_f_ell_ge1 {ν β : ℝ}
    (Fa : AsmFacts canonK canonK' β ν (mZero canonK canonK' β ν)) :
    1 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) (aEll β (mZero canonK canonK' β ν)) := by
  set y := mZero canonK canonK' β ν
  set P := Pstar y.2.2.2.1
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) Fa.hPb
  have hell0 : 0 ≤ aEll β y := by linarith [Fa.hℓ0]
  have hg_cont : ContinuousAt (asmF canonK canonK' β ν y) (aEll β y) :=
    (Fa.ode (aEll β y) hell0).1.continuousAt
  set r_end := min (aR β y) (aEll β y + 1 / P)
  have hr_gt : aEll β y < r_end := lt_min (Fa.hℓ1.trans_le Fa.hR1) (by linarith [div_pos one_pos hP0])
  have hev : ∀ᶠ ξ in 𝓝[>] (aEll β y), 1 ≤ asmF canonK canonK' β ν y ξ := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr_gt) fun ξ hξ => ?_
    simp only [mem_ofPred_eq]
    have hξR : ξ ≤ aR β y := hξ.2.le.trans (min_le_left _ _)
    obtain ⟨Δ, hfeq, hΔ, -⟩ := Fa.mid ξ hξ.1 hξR
    rw [hfeq]
    apply one_le_innerTheta
    have hZge : 6 * 10 ^ 6 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
    have hZ1 : 1 ≤ cutZ β := by linarith
    have hΔ1 : |Δ| ≤ 1 := by
      have hzE := Fa.hzEps
      have hsm := Fa.hsmall
      have hZ4 : 1 ≤ cutZ β ^ 4 := one_le_pow₀ hZ1
      have hZ15 : cutZ β ≤ cutZ β ^ 5 := by
        calc cutZ β = cutZ β * 1 := (mul_one _).symm
          _ ≤ cutZ β * cutZ β ^ 4 := mul_le_mul_of_nonneg_left hZ4 (by linarith)
          _ = cutZ β ^ 5 := by ring
      have h1 : zEps y.2.2.2.1 P (cutZ β) * cutZ β ≤
          32 * asmEps canonK canonK' β ν * cutZ β ^ 5 := by
        have h2 := mul_le_mul_of_nonneg_right hzE (by linarith : 0 ≤ cutZ β)
        have h3 := mul_le_mul_of_nonneg_left hZ15 (by linarith [Fa.hε0] : 0 ≤ 32 * asmEps canonK canonK' β ν)
        linarith
      have hcoef : (70 * (3 * 10 ^ 9 + 5) * 32 : ℝ) ≤ 10 ^ 25 := by norm_num
      have hpos : 0 ≤ asmEps canonK canonK' β ν * cutZ β ^ 5 := by positivity [Fa.hε0]
      calc |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 P (cutZ β) * cutZ β := hΔ
        _ = 70 * (3 * 10 ^ 9 + 5) * (zEps y.2.2.2.1 P (cutZ β) * cutZ β) := by ring
        _ ≤ 70 * (3 * 10 ^ 9 + 5) * (32 * asmEps canonK canonK' β ν * cutZ β ^ 5) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (70 * (3 * 10 ^ 9 + 5) * 32) * (asmEps canonK canonK' β ν * cutZ β ^ 5) := by ring
        _ ≤ 10 ^ 25 * (asmEps canonK canonK' β ν * cutZ β ^ 5) :=
            mul_le_mul_of_nonneg_right hcoef hpos
        _ ≤ 1 := by linarith
    have hη_le : innerC0 + P * (ξ - 1) ≤ -cutZ β + 1 := by
      have h1 : innerC0 + P * (ξ - 1) = (innerC0 + P * (aEll β y - 1)) + P * (ξ - aEll β y) := by ring
      have h2 : ξ - aEll β y ≤ 1 / P := by linarith [hξ.2.le.trans (min_le_right _ _)]
      have h3 : P * (ξ - aEll β y) ≤ 1 := by
        calc P * (ξ - aEll β y) ≤ P * (1 / P) := mul_le_mul_of_nonneg_left h2 hP0.le
          _ = 1 := mul_one_div_cancel hP0.ne'
      rw [h1, show innerC0 + P * (aEll β y - 1) = -cutZ β from Fa.hηℓ]
      linarith
    have hy1_pos : 0 < y.1 := by linarith [Fa.hlam1.1]
    have hs_le : -1 ≤ y.2.1 := Fa.hs1.1
    have hΔ_le : Δ ≤ 1 := (abs_le.mp hΔ1).2
    have hbr : innerC0 + P * (ξ - 1) + Δ - y.2.1 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hy1_pos.le hbr
  exact ge_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Helper: smallness `2 * a * (1 - xc) ≤ 1 / 2` and `1 / √a ≤ xe` from large `a`. -/
private lemma layer_xc_xe_bounds {a P L K xc : ℝ} (ha50 : 50000 ≤ a) (hL1 : 1 ≤ L)
    (hK7 : 7 ≤ K) (hlogP_lo : 10 ^ 6 ≤ Real.log P) (hlogP_hi : Real.log P ≤ a)
    (hexpP : Real.exp (a / 2) ≤ P) (hxc_half : 1 / 2 ≤ xc)
    (h1mxc : 1 - xc = (K * Real.log P + innerC0) / P)
    (hbig_cut : 192 * (K + |innerC0| + 1) ≤ a) :
    2 * a * (1 - xc) ≤ 1 / 2 ∧
    1 / √a ≤ xc - 4 * Real.log (8 * (1 + a) ^ 2) / (a * L) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hexpP
  constructor
  · have hP_pow3 : a ^ 3 / 48 ≤ P := by
      have h1 := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 3
      have h2 : (a / 2) ^ 3 / (Nat.factorial 3 : ℝ) = a ^ 3 / 48 := by
        norm_num [Nat.factorial]; ring
      linarith
    have hnum : K * Real.log P + innerC0 ≤ (K + |innerC0|) * a := by
      have hinner : innerC0 ≤ |innerC0| * a :=
        (le_abs_self innerC0).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      have hKlog : K * Real.log P ≤ K * a := mul_le_mul_of_nonneg_left hlogP_hi (by linarith)
      linarith
    rw [h1mxc]
    have hstep1 : 2 * a * ((K * Real.log P + innerC0) / P) ≤
        2 * a * ((K + |innerC0|) * a / (a ^ 3 / 48)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (by positivity) hnum (by positivity) hP_pow3
    have hstep2 : 2 * a * ((K + |innerC0|) * a / (a ^ 3 / 48)) = 96 * (K + |innerC0|) / a := by
      field_simp; ring
    have hstep3 : 96 * (K + |innerC0|) / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha0]; linarith
    linarith
  · have h1a : 1 / √a ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ha0) (by norm_num)]
      have : (4 : ℝ) ≤ √a := by
        rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hlogN₂ : Real.log (8 * (1 + a) ^ 2) ≤ 17 + 2 * (1 + a) / 1000 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog8 : Real.log 8 ≤ 3 := by
        have h : (8 : ℝ) ≤ Real.exp 3 := by
          have := exp_nat_ge 3; norm_num at this ⊢; linarith
        have := Real.log_le_log (by norm_num) h
        rwa [Real.log_exp] at this
      have hlog1a : Real.log (1 + a) ≤ (1 + a) / 1000 + 7 := by
        have h1 : Real.log ((1 + a) / 1000) ≤ (1 + a) / 1000 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at h1
        have hlog1000 : Real.log 1000 ≤ 7 := by
          have h : (1000 : ℝ) ≤ Real.exp 7 := by
            have := exp_nat_ge 7; norm_num at this ⊢; linarith
          have := Real.log_le_log (by norm_num) h
          rwa [Real.log_exp] at this
        linarith
      push_cast; linarith
    have hle_le : 4 * Real.log (8 * (1 + a) ^ 2) / (a * L) ≤ 1 / 4 := by
      have h1 : 4 * Real.log (8 * (1 + a) ^ 2) / (a * L) ≤ 4 * (17 + 2 * (1 + a) / 1000) / a := by
        exact div_le_div₀ (by positivity) (by linarith) ha0 (le_mul_of_one_le_right ha0.le hL1)
      have h2 : 4 * (17 + 2 * (1 + a) / 1000) / a ≤ 1 / 4 := by
        rw [div_le_iff₀ ha0]; linarith
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- **Lemma `rc9:layer` (#60, paper line 29182)**, proved unconditionally for the canonical
constructed profile family. -/
theorem rc9_layer_proved' (ν : ℝ) (C : CutsData) : rc9_layer_statement' ν C := by
  intro hν1 hν2
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2.le
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hK7 : 7 ≤ C.K := cutsData_seven_le_K C
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily hK7
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βP, hP⟩ := assembled_profile canonColdFamily
  obtain ⟨βU, hU⟩ := input_matching canonColdFamily
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨N₁p, -, hN₁p_eval_all⟩ := exists_oneAddPow 4 (by norm_num) 2
  obtain ⟨N₂, hN₂_c0, hN₂_eval_all⟩ := exists_oneAddPow 8 (by norm_num) 2
  obtain ⟨Ne, hNe_c0, hNe_eval_all⟩ := exists_oneAddPow 393216 (by norm_num) 11
  obtain ⟨N, -, hN_eval_all⟩ := exists_oneAddPow 2000000 (by norm_num) 12
  set A_dep : ℝ := 13 * 49152 * 2 ^ 21 * 39916800
  set A_cut : ℝ := max (384 * (C.K + 1) ^ 2) (192 * (C.K + |innerC0| + 1))
  set β_lo : ℝ := max (4 * 10 ^ 10) (max (Real.exp A_dep) (Real.exp A_cut))
  set βstar : ℝ := max (max (max βCF βZ) (max βA βP)) (max (max βU βM) β_lo)
  refine ⟨N₂, Ne, N, 13, βstar, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · norm_num
  · have h4 : (4 * 10 ^ 10 : ℝ) ≤ βstar :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  intro β hβ
  have hm1 : max (max βCF βZ) (max βA βP) ≤ β := (le_max_left _ _).trans hβ
  have hm2 : max (max βU βM) β_lo ≤ β := (le_max_right _ _).trans hβ
  have hβCF : βCF ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hm1
  have hβZ : βZ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hm1
  have hβA : βA ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hm1
  have hβP : βP ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hm1
  have hβU : βU ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hm2
  have hβM : βM ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hm2
  have hβlo : β_lo ≤ β := (le_max_right _ _).trans hm2
  have hβ410 : (4 * 10 ^ 10 : ℝ) ≤ β := (le_max_left _ _).trans hβlo
  have hβAdep : Real.exp A_dep ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβlo
  have hβAcut : Real.exp A_cut ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβlo
  have CF := hCF β hβCF ν hν_mem
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν_mem
  have Fa := hA β hβA ν hν_mem _ hy hy0
  obtain ⟨y', hy', hG', -, hf0', hfp0', -, -, -, -⟩ := hP β hβP ν hν_mem
  obtain ⟨huq, -, -, -⟩ := hU β hβU ν hν_mem
  have hyy : y' = mZero canonK canonK' β ν := huq.unique ⟨hy', hG'⟩ ⟨hy, hy0⟩
  rw [hyy] at hf0' hfp0'
  have hmu_asymp := hM β hβM ν hν_mem _ hy
  set y := mZero canonK canonK' β ν
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set L := ν⁻¹
  set xc := cutPoint (-C.K) P
  set le_val := 4 * (a * L)⁻¹ * Real.log (N₂.eval a)
  set xe := xc - le_val
  set U₀ := refU0 ν β
  set f := profF ν β
  set d := refDepth ν β
  have ha_eq : a = y.2.2.2.1 := rfl
  have hμ_eq : μ = mMu canonK ν y.2.2.2.1 y.2.2.1 := rfl
  have hxc_eq : xc = coldZeta C.K a := cutPoint_neg_eq_coldZeta C.K ν β
  have ha50 : 50000 ≤ a := CF.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hβ0 : 0 < β := by linarith [CF.hβ]
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) CF.hPb
  have hμ0 : 0 < μ := CF.hmu
  have hL0 : 0 < L := inv_pos.mpr hν0
  have hAdep_le : A_dep ≤ a := by
    have h1 : A_dep ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_dep) hβAdep; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβAcut; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  obtain ⟨hxc_half, hxc_lt1, hxc_le_ell, -, -⟩ :=
    Fa.cold_zeta_facts hK7 ((le_max_left _ _).trans hAcut_le)
  rw [← ha_eq, ← hxc_eq] at hxc_half hxc_lt1 hxc_le_ell
  have hxc0 : 0 ≤ xc := by linarith
  have hell0 : 0 ≤ aEll β y := by linarith [Fa.hℓ0]
  -- `U₀` derivatives and integrated flux identity on `[0, aEll β y]`
  set U' : ℝ → ℝ := fun x => asmF' canonK canonK' β ν y x / (β * ν)
  have hU₀_eq : ∀ x ≥ 0, U₀ x = asmF canonK canonK' β ν y x / (β * ν) := fun x hx => by
    show ν⁻¹ * asmF canonK canonK' β ν y |x| / β = asmF canonK canonK' β ν y x / (β * ν)
    rw [abs_of_nonneg hx]; field_simp
  have hU₀_0 : U₀ 0 = 1 := by
    rw [hU₀_eq 0 le_rfl, hf0']; exact div_self (mul_pos hβ0 hν0).ne'
  have hU'_0 : U' 0 = 0 := by simp [U', hfp0']
  have hU₀_pos : ∀ x ≥ 0, 0 < U₀ x := fun x hx => by
    rw [hU₀_eq x hx]; exact div_pos (Fa.fpos x hx) (mul_pos hβ0 hν0)
  have hU₀_deriv : ∀ x ∈ Icc 0 (aEll β y), HasDerivAt U₀ (U' x) x := by
    have h1 := hasDerivAt_even_abs (g := fun s => asmF canonK canonK' β ν y s / (β * ν))
      (g' := U') hU'_0 hell0 (fun t ht => (Fa.ode t ht.1).1.div_const (β * ν))
    intro x hx
    refine (h1 x hx).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show ν⁻¹ * asmF canonK canonK' β ν y |s| / β = asmF canonK canonK' β ν y |s| / (β * ν)
    field_simp
  have hderiv_U₀ : ∀ x ∈ Icc 0 (aEll β y), deriv U₀ x = U' x :=
    fun x hx => (hU₀_deriv x hx).deriv
  set k : ℝ → ℝ := fun x => μ - Real.exp (asmW canonK canonK' β ν y x)
  have hkc : ContinuousOn k (Icc 0 (aEll β y)) := fun x hx =>
    (continuousAt_const.sub (Fa.ode x hx.1).2.2.1.continuousAt.rexp).continuousWithinAt
  have hflux_ell : ∀ x ∈ Icc 0 (aEll β y),
      (1 / L) * gmL a L x * U' x = -∫ t in (0 : ℝ)..x, k t * gmL a L t * U₀ t := by
    intro x hx
    have hd_prod : ∀ t ∈ uIcc 0 x,
        HasDerivAt (fun s => (1 / L) * gmL a L s * U' s) (-(k t * gmL a L t * U₀ t)) t := by
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      have hgm := (hasDerivAt_gmL a L t).const_mul (1 / L)
      have hU'd : HasDerivAt U' ((a * t * U' t - k t * U₀ t) / ν) t := by
        have hode2 := (Fa.ode t ht.1).2.1.div_const (β * ν)
        refine hode2.congr_deriv ?_
        rw [hU₀_eq t ht.1]
        simp only [U', k, ha_eq, hμ_eq]; field_simp
      refine (hgm.mul hU'd).congr_deriv ?_
      have h1L : 1 / L = ν := by simp [L]
      rw [h1L]
      have hLν : L * ν = 1 := inv_mul_cancel₀ hν0.ne'
      field_simp
      linear_combination -(a * t * gmL a L t * U' t) * hLν
    have hint_c : ContinuousOn (fun t => -(k t * gmL a L t * U₀ t)) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      have hsub : Icc 0 x ⊆ Icc 0 (aEll β y) := Icc_subset_Icc le_rfl hx.2
      have hUc : ContinuousOn U₀ (Icc 0 (aEll β y)) :=
        fun t ht => (hU₀_deriv t ht).continuousAt.continuousWithinAt
      exact (((hkc.mono hsub).mul (continuous_gmL a L).continuousOn).mul (hUc.mono hsub)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod hint_c.intervalIntegrable
    rw [intervalIntegral.integral_neg, hU'_0, mul_zero, sub_zero] at hftc
    linarith
  have hk_bounds : ∀ x ∈ Icc 0 (aEll β y), μ / 2 ≤ k x ∧ k x ≤ μ :=
    layer_k_bounds hν1 hν2 hβ410 CF Fa hmu_asymp
  -- Antitonicity of `U₀` on `[0, aEll β y]` and `1 ≤ f xc`
  have hU'_nonpos : ∀ x ∈ Icc 0 (aEll β y), U' x ≤ 0 := by
    intro x hx
    have hfl := hflux_ell x hx
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, k t * gmL a L t * U₀ t := by
      refine intervalIntegral.integral_nonneg hx.1 fun t ht => ?_
      have htI : t ∈ Icc 0 (aEll β y) := ⟨ht.1, ht.2.trans hx.2⟩
      exact mul_nonneg (mul_nonneg (by linarith [(hk_bounds t htI).1]) (gmL_pos a L t).le)
        (hU₀_pos t htI.1).le
    have hpos : 0 < (1 / L) * gmL a L x := mul_pos (by positivity) (gmL_pos a L x)
    exact nonpos_of_mul_nonpos_right (by linarith) hpos
  have hU₀_anti_ell : AntitoneOn U₀ (Icc 0 (aEll β y)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (aEll β y))
      (fun x hx => (hU₀_deriv x hx).continuousAt.continuousWithinAt)
    · intro x hx; rw [interior_Icc] at hx
      exact (hU₀_deriv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [hderiv_U₀ x (Ioo_subset_Icc_self hx)]
      exact hU'_nonpos x (Ioo_subset_Icc_self hx)
  have hU₀_le1 : ∀ x ∈ Icc 0 (aEll β y), U₀ x ≤ 1 := fun x hx => by
    rw [← hU₀_0]; exact hU₀_anti_ell ⟨le_rfl, hell0⟩ hx hx.1
  have hf_xc_ge1 : 1 ≤ f xc := by
    have h1 := layer_f_ell_ge1 Fa
    have hU_le : U₀ (aEll β y) ≤ U₀ xc :=
      hU₀_anti_ell ⟨hxc0, hxc_le_ell⟩ ⟨hell0, le_rfl⟩ hxc_le_ell
    have hf_eq_ell : asmF canonK canonK' β ν y (aEll β y) = β * ν * U₀ (aEll β y) := by
      rw [hU₀_eq (aEll β y) hell0]; field_simp
    have hf_eq_xc : f xc = β * ν * U₀ xc := by
      show asmF canonK canonK' β ν y |xc| = β * ν * U₀ xc
      rw [abs_of_nonneg hxc0, hU₀_eq xc hxc0]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hU_le (mul_pos hβ0 hν0).le
    linarith
  -- Apply `EdgeLayerShape.layer_shape`
  have hN₁_eval : N₁p.eval a = 4 * (1 + a) ^ 2 := hN₁p_eval_all a
  have hN₂_eval_raw : N₂.eval a = 8 * (1 + a) ^ 2 := hN₂_eval_all a
  have hN₂_eval : N₂.eval a = 2 * N₁p.eval a := by rw [hN₂_eval_raw, hN₁_eval]; ring
  have hN₁_ge1 : 1 ≤ N₁p.eval a := by
    rw [hN₁_eval]
    have : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hH1_shape : μ ≤ N₁p.eval a * gmL a L 1 ∧ gmL a L 1 ≤ N₁p.eval a * μ := by
    set Mμ := a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))
    have hMμ_pos : 0 < Mμ := by positivity
    have hgm1_eq : gmL a L 1 = Real.exp (-(a / (2 * ν))) := by
      unfold gmL; congr 1; simp only [L]; field_simp
    have h5M : 5 / a * Mμ ≤ Mμ / 2 := by
      have h5 : 5 / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
      calc 5 / a * Mμ ≤ 1 / 2 * Mμ := mul_le_mul_of_nonneg_right h5 hMμ_pos.le
        _ = Mμ / 2 := by ring
    change |μ - Mμ| ≤ 5 / a * Mμ at hmu_asymp
    have hμ_lo : Mμ / 2 ≤ μ := by linarith [(abs_le.mp hmu_asymp).1]
    have hμ_hi : μ ≤ 2 * Mμ := by linarith [(abs_le.mp hmu_asymp).2]
    rw [hgm1_eq]
    constructor
    · have hsq_hi : √(2 * a / (π * ν)) ≤ 2 * √a := by
        have hπ := Real.pi_gt_three
        have h1 : 2 * a / (π * ν) ≤ 4 * a := by
          rw [div_le_iff₀ (by positivity)]
          have : 3 / 2 ≤ π * ν := by linarith [mul_le_mul_of_nonneg_left hν1 (by linarith : 0 ≤ π)]
          have h2 := mul_le_mul_of_nonneg_left this ha0.le
          linarith
        calc √(2 * a / (π * ν)) ≤ √(4 * a) := Real.sqrt_le_sqrt h1
          _ = 2 * √a := by
            rw [show (4 : ℝ) * a = 2 ^ 2 * a by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
      have hsqa : √a ≤ 1 + a := sqrt_le_one_add ha0.le
      have h2 : a * √(2 * a / (π * ν)) ≤ 2 * (1 + a) ^ 2 := by
        calc a * √(2 * a / (π * ν)) ≤ a * (2 * √a) := mul_le_mul_of_nonneg_left hsq_hi ha0.le
          _ ≤ (1 + a) * (2 * (1 + a)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
          _ = 2 * (1 + a) ^ 2 := by ring
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(a / (2 * ν)))).le
      rw [hN₁_eval]; linarith
    · have hsq_lo : 1 ≤ √(2 * a / (π * ν)) := by
        rw [show (1 : ℝ) = √1 from sqrt_one.symm]
        apply Real.sqrt_le_sqrt
        rw [one_le_div (by positivity)]
        have hπ := Real.pi_lt_four
        have : π * ν ≤ 4 := by
          have h1 := mul_le_mul_of_nonneg_left hν2.le Real.pi_pos.le
          linarith
        linarith
      have h1 : 2 * Real.exp (-(a / (2 * ν))) ≤ Mμ := by
        have h2 : 2 ≤ a * √(2 * a / (π * ν)) := by
          calc (2 : ℝ) ≤ a * 1 := by linarith
            _ ≤ a * √(2 * a / (π * ν)) := mul_le_mul_of_nonneg_left hsq_lo ha0.le
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have h2 : Real.exp (-(a / (2 * ν))) ≤ μ := by linarith
      exact h2.trans (le_mul_of_one_le_left hμ0.le hN₁_ge1)
  have hlogP_lo : 10 ^ 6 ≤ Real.log P := CF.hlogβ.trans (Real.log_le_log hβ0 CF.hPβ)
  have h1mxc_eq : 1 - xc = (C.K * Real.log P + innerC0) / P := by
    rw [hxc_eq]; unfold coldZeta
    change 1 - (1 - (C.K * Real.log P + innerC0) / P) = _
    ring
  obtain ⟨h1mxc_small, hxe_ge_raw⟩ := layer_xc_xe_bounds ha50 hL1 hK7 hlogP_lo CF.hlogP CF.hexpP
    hxc_half h1mxc_eq ((le_max_right _ _).trans hAcut_le)
  have hxe_ge : 1 / √a ≤ xc - 4 * Real.log (2 * N₁p.eval a) / (a * L) := by
    rwa [← hN₂_eval, hN₂_eval_raw]
  have hmxc : gmL a L xc ≤ 2 * gmL a L 1 := by
    rw [gmL_ratio a L 1 xc]
    have hgap : a * L * (1 ^ 2 - xc ^ 2) / 2 ≤ 1 / 2 := by
      have hsq : 1 ^ 2 - xc ^ 2 ≤ 2 * (1 - xc) := by
        have : 1 ^ 2 - xc ^ 2 = (1 - xc) * (1 + xc) := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left (by linarith : 1 + xc ≤ 2) (by linarith)).trans (by linarith)
      have h1 : a * L * (1 ^ 2 - xc ^ 2) ≤ (a * 2) * (2 * (1 - xc)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL2 ha0.le) hsq
          (sub_nonneg.mpr (by rw [one_pow]; exact pow_le_one₀ hxc0 hxc_lt1.le)) (by positivity)
      linarith
    have hexp := (Real.exp_le_exp.mpr hgap).trans exp_half_le_two
    have := mul_le_mul_of_nonneg_left hexp (gmL_pos a L 1).le
    linarith
  have hsub_xc : Icc 0 xc ⊆ Icc 0 (aEll β y) := Icc_subset_Icc le_rfl hxc_le_ell
  obtain ⟨hsh_flux, hsh_cold, hsh_slope⟩ := layer_shape ha1 hL1 hμ0 hN₁_ge1 hxc_lt1.le hxc_half
    (hkc.mono hsub_xc) (fun x hx => hU₀_deriv x (hsub_xc hx))
    (fun x hx => hk_bounds x (hsub_xc hx)) hU₀_0
    (fun x hx => hU₀_pos x hx.1) (fun x hx => hU₀_le1 x (hsub_xc hx))
    (fun x hx => hflux_ell x (hsub_xc hx)) hH1_shape hmxc hxe_ge
  have hxe_eq : xc - 4 * Real.log (2 * N₁p.eval a) / (a * L) = xe := by
    simp only [xe, le_val, hN₂_eval]; ring
  rw [hxe_eq] at hsh_cold hsh_slope hxe_ge
  -- Bound slope denominator by `Ne.eval a`
  have hNe_ge : 8 * N₁p.eval a * (2 * N₁p.eval a) ^ 4 * Real.exp (L / 2) * √a / L ≤ Ne.eval a := by
    have hNe_eq : Ne.eval a = 393216 * (1 + a) ^ 11 := hNe_eval_all a
    have hexpL : Real.exp (L / 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_one_lt_three.le
    have hsqa : √a ≤ 1 + a := sqrt_le_one_add ha0.le
    have hdivL := div_le_self (a := 8 * N₁p.eval a * (2 * N₁p.eval a) ^ 4 * Real.exp (L / 2) * √a)
      (by positivity) hL1
    have hnum_le : 8 * N₁p.eval a * (2 * N₁p.eval a) ^ 4 * Real.exp (L / 2) * √a ≤
        8 * (4 * (1 + a) ^ 2) * (8 * (1 + a) ^ 2) ^ 4 * 3 * (1 + a) := by
      rw [hN₁_eval]
      have h1 : 8 * (4 * (1 + a) ^ 2) * (2 * (4 * (1 + a) ^ 2)) ^ 4 * Real.exp (L / 2) ≤
          8 * (4 * (1 + a) ^ 2) * (8 * (1 + a) ^ 2) ^ 4 * 3 := by
        rw [show 2 * (4 * (1 + a) ^ 2) = 8 * (1 + a) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hexpL (by positivity)
      exact mul_le_mul h1 hsqa (Real.sqrt_nonneg a) (by positivity)
    rw [hNe_eq]
    calc 8 * N₁p.eval a * (2 * N₁p.eval a) ^ 4 * Real.exp (L / 2) * √a / L
        ≤ 8 * (4 * (1 + a) ^ 2) * (8 * (1 + a) ^ 2) ^ 4 * 3 * (1 + a) := hdivL.trans hnum_le
      _ = 393216 * (1 + a) ^ 11 := by ring
  have hNe_pos : 0 < Ne.eval a := PosPoly.eval_pos Ne ha0.le
  have hN_eval : N.eval a = 2000000 * (1 + a) ^ 12 := hN_eval_all a
  have hslope_Ne : ∀ x ∈ Icc xe xc, (Ne.eval a)⁻¹ ≤ |U' x| := fun x hx => by
    have h2 : (Ne.eval a)⁻¹ ≤
        1 / (8 * N₁p.eval a * (2 * N₁p.eval a) ^ 4 * Real.exp (L / 2) * √a / L) := by
      rw [one_div]; exact inv_anti₀ (by positivity) hNe_ge
    exact h2.trans (hsh_slope x hx)
  have hxe0 : 0 < xe := lt_of_lt_of_le (by positivity) hxe_ge
  have hxexc : xe ≤ xc := by
    have hN₂1 : 1 ≤ N₂.eval a := by
      rw [hN₂_eval_raw]
      have : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have hlogN₂_nn : 0 ≤ Real.log (N₂.eval a) := Real.log_nonneg hN₂1
    have hle_nn : 0 ≤ le_val := by positivity
    linarith
  have hslope_neg : ∀ x ∈ Icc xe xc, U' x ≤ -(1 / Ne.eval a) := fun x hx => by
    have hxI : x ∈ Icc 0 (aEll β y) := ⟨hxe0.le.trans hx.1, hx.2.trans hxc_le_ell⟩
    have h1 := hslope_Ne x hx
    rw [abs_of_nonpos (hU'_nonpos x hxI), ← one_div] at h1
    linarith
  have hf_eq_U₀ : ∀ x ∈ Icc 0 xc, f x = β / L * U₀ x := fun x hx => by
    show asmF canonK canonK' β ν y |x| = β / ν⁻¹ * U₀ x
    rw [abs_of_nonneg hx.1, hU₀_eq x hx.1, div_inv_eq_mul]; field_simp
  have hβ_ge_P : P / (2 * a) ≤ β := by
    have hPβa : P ≤ 2 * β * a := CF.hPβa
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hfgrow := layer_fuel_growth_f (by positivity : 0 ≤ β / L)
    (fun x hx => hU₀_deriv x ⟨hxe0.le.trans hx.1, hx.2.trans hxc_le_ell⟩)
    hslope_neg (fun x hx => hf_eq_U₀ x ⟨hxe0.le.trans hx.1, hx.2⟩)
  have hfcold := layer_fuel_cold hL0 (by positivity : 0 < 2 * a) hβ_ge_P
    (fun x hx => (hsh_cold x hx).1)
    (fun x hx => hf_eq_U₀ x ⟨hx.1, hx.2.trans hxexc⟩) hβ0.le
  -- Part (c): `EdgeLayerShape.layer_depth`
  set N₁d : ℝ := 4 * (1 + a)
  have hsqa_ge1 : 1 ≤ √a := by
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hH1_depth : P * Real.exp (-(a / 2)) ≤ N₁d ∧ 1 ≤ N₁d * (P * Real.exp (-(a / 2))) := by
    obtain ⟨hP1, hP2⟩ := Pstar_bounds ha1
    change √a * Real.exp (a / 2) ≤ P at hP1
    change P ≤ 4 * √a * Real.exp (a / 2) at hP2
    have hcancel : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsqa : √a ≤ 1 + a := sqrt_le_one_add ha0.le
    constructor
    · calc P * Real.exp (-(a / 2)) ≤ (4 * √a * Real.exp (a / 2)) * Real.exp (-(a / 2)) :=
            mul_le_mul_of_nonneg_right hP2 (Real.exp_pos _).le
        _ = 4 * √a * (Real.exp (a / 2) * Real.exp (-(a / 2))) := by ring
        _ = 4 * √a := by rw [hcancel, mul_one]
        _ ≤ 4 * (1 + a) := by linarith
    · have hlo : 1 ≤ P * Real.exp (-(a / 2)) := by
        calc (1 : ℝ) ≤ √a := hsqa_ge1
          _ = √a * (Real.exp (a / 2) * Real.exp (-(a / 2))) := by rw [hcancel, mul_one]
          _ = (√a * Real.exp (a / 2)) * Real.exp (-(a / 2)) := by ring
          _ ≤ P * Real.exp (-(a / 2)) := mul_le_mul_of_nonneg_right hP1 (Real.exp_pos _).le
      exact hlo.trans (le_mul_of_one_le_left (by positivity) (by simp only [N₁d]; linarith))
  set K_dep : ℝ := 1 + 4 * Real.log (N₂.eval a)
  have hK_dep : a * (1 - xe) ≤ K_dep := by
    have h1 : 1 - xe = (1 - xc) + le_val := by simp [xe]; ring
    have h2 : a * le_val = 4 * Real.log (N₂.eval a) / L := by simp only [le_val]; field_simp
    have hN₂1 : 1 ≤ N₂.eval a := by
      rw [hN₂_eval_raw]
      have : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have hlogN₂_nn : 0 ≤ Real.log (N₂.eval a) := Real.log_nonneg hN₂1
    have h3 : 4 * Real.log (N₂.eval a) / L ≤ 4 * Real.log (N₂.eval a) :=
      div_le_self (by positivity) hL1
    rw [h1, mul_add, h2]; linarith
  have hd_approx : ∀ x ∈ Icc (0 : ℝ) 1, |d x - ∫ t in x..1, thermalV a t| ≤ 13 := by
    intro x hx
    rw [← depth_one_eq_integral a x]
    have hsh := CF.hshape x (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rw [abs_of_nonneg hx.1] at hsh
    change depth a 1 x - 13 ≤ refWmax canonK canonK' ν β - refW canonK canonK' ν β x ∧
      refWmax canonK canonK' ν β - refW canonK canonK' ν β x ≤ depth a 1 x + 10 at hsh
    rw [show d x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x from
      refDepth_eq_refWmax_sub ν β x, abs_le]
    constructor <;> linarith
  obtain ⟨hd_edge, hd_cold, hd_up⟩ := layer_depth ha0 hP0 (by positivity : 0 < N₁d)
    hH1_depth hxe_ge hxexc hxc_lt1.le hK_dep hd_approx
  have hN1expK : N₁d * Real.exp K_dep ≤ 49152 * (1 + a) ^ 9 := by
    have hN₂_pos : 0 < N₂.eval a := PosPoly.eval_pos N₂ ha0.le
    have hexpK : Real.exp K_dep = Real.exp 1 * N₂.eval a ^ 4 := by
      unfold K_dep
      rw [Real.exp_add, show (4 : ℝ) * Real.log (N₂.eval a) = ((4 : ℕ) : ℝ) * Real.log (N₂.eval a) by
        norm_num, Real.exp_nat_mul, Real.exp_log hN₂_pos]
    rw [hexpK, hN₂_eval_raw]
    have h1 : N₁d * (Real.exp 1 * (8 * (1 + a) ^ 2) ^ 4) ≤ N₁d * (3 * (8 * (1 + a) ^ 2) ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity))
        (by positivity)
    have h2 : N₁d * (3 * (8 * (1 + a) ^ 2) ^ 4) = 49152 * (1 + a) ^ 9 := by
      simp only [N₁d]; ring
    linarith
  have hN_ge_49152 : 49152 * (1 + a) ^ 9 ≤ N.eval a := by
    rw [hN_eval]
    have h1 : (1 + a) ^ 9 ≤ (1 + a) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hN_ge_98304 : 98304 * (1 + a) ^ 10 ≤ N.eval a := by
    rw [hN_eval]
    have h1 : (1 + a) ^ 10 ≤ (1 + a) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  -- Assemble all 9 conjuncts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hU₀_anti_ell.mono hsub_xc
  · exact hsh_cold
  · intro x hx
    rw [gwNu_eq_gmL, hderiv_U₀ x (hsub_xc hx)]
    have h2 : L ≤ N.eval a := by
      rw [hN_eval]
      have : (1 : ℝ) ≤ (1 + a) ^ 12 := one_le_pow₀ (by linarith)
      linarith
    exact (hsh_flux x hx).trans (mul_le_mul_of_nonneg_right h2 hμ0.le)
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [hderiv_U₀ x ⟨hxe0.le.trans hx.1, hx.2.trans hxc_le_ell⟩]; exact hslope_Ne x hx
    · have h1 := hfgrow x hx
      have h2 : P / N.eval a ≤ β / (L * Ne.eval a) := by
        have hN_big : 4 * a * Ne.eval a ≤ N.eval a := by
          rw [hN_eval, hNe_eval_all a]
          calc 4 * a * (393216 * (1 + a) ^ 11)
              ≤ 4 * (1 + a) * (393216 * (1 + a) ^ 11) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 1572864 * (1 + a) ^ 12 := by ring
            _ ≤ 2000000 * (1 + a) ^ 12 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        calc P / N.eval a ≤ P / (4 * a * Ne.eval a) :=
              div_le_div_of_nonneg_left hP0.le (by positivity) hN_big
          _ = (P / (2 * a)) / (2 * Ne.eval a) := by field_simp; ring
          _ ≤ β / (L * Ne.eval a) :=
              div_le_div₀ hβ0.le hβ_ge_P (by positivity) (mul_le_mul_of_nonneg_right hL2 hNe_pos.le)
      rw [show (xc - x) * P / N.eval a = P / N.eval a * (xc - x) by ring]
      have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hx.2)
      linarith
  · exact hf_xc_ge1
  · intro x hx
    have h2 : 2 * L * (2 * a) ≤ N.eval a := by
      rw [hN_eval]
      have h1a : 1 + a ≤ (1 + a) ^ 12 := by
        calc 1 + a = (1 + a) ^ 1 := (pow_one _).symm
          _ ≤ (1 + a) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 2 * L * (2 * a) ≤ 2 * 2 * (2 * (1 + a)) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        _ = 8 * (1 + a) := by ring
        _ ≤ 2000000 * (1 + a) ^ 12 := by linarith
    exact (div_le_div_of_nonneg_left hP0.le (by positivity) h2).trans (hfcold x hx)
  · intro x hx
    have h2 : P / N.eval a ≤ √a * P / (N₁d * Real.exp K_dep) := by
      calc P / N.eval a ≤ P / (49152 * (1 + a) ^ 9) :=
            div_le_div_of_nonneg_left hP0.le (by positivity) hN_ge_49152
        _ ≤ √a * P / (N₁d * Real.exp K_dep) :=
            div_le_div₀ (by positivity) (le_mul_of_one_le_left hP0.le hsqa_ge1)
              (by positivity) hN1expK
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx.2)
    rw [show (xc - x) * P / N.eval a = (xc - x) * (P / N.eval a) by ring]
    linarith [hd_edge x hx]
  · intro x hx
    have hlogN₂_ge1 : 1 ≤ Real.log (N₂.eval a) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      rw [hN₂_eval_raw]
      have : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
      linarith [exp_one_lt_three]
    have hle_lo : 2 / (1 + a) ≤ xc - xe := by
      rw [show xc - xe = le_val by simp [xe]]
      calc 2 / (1 + a) ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha0 (by linarith)
        _ = 4 * 1 / (a * 2) := by ring
        _ ≤ 4 * Real.log (N₂.eval a) / (a * L) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left hL2 ha0.le)
        _ = le_val := by simp only [le_val]; ring
    have hprod_lo : P / (24576 * (1 + a) ^ 10) ≤ (xc - xe) * (√a * P / (N₁d * Real.exp K_dep)) := by
      have hrate : P / (49152 * (1 + a) ^ 9) ≤ √a * P / (N₁d * Real.exp K_dep) :=
        div_le_div₀ (by positivity) (le_mul_of_one_le_left hP0.le hsqa_ge1)
          (by positivity) hN1expK
      have hm := mul_le_mul hle_lo hrate (by positivity) (by linarith)
      have heq : 2 / (1 + a) * (P / (49152 * (1 + a) ^ 9)) = P / (24576 * (1 + a) ^ 10) := by
        field_simp; ring
      linarith
    have h13_le : 13 ≤ P / (49152 * (1 + a) ^ 10) := by
      rw [le_div_iff₀ (by positivity)]
      have hP11 : a ^ 11 / (2 ^ 11 * 39916800) ≤ P := by
        have h1 : (a / 2) ^ 11 / 39916800 ≤ P :=
          (pow11_div_le_exp (x := a / 2) (by linarith)).trans CF.hexpP
        have heq : (a / 2) ^ 11 / 39916800 = a ^ 11 / (2 ^ 11 * 39916800) := by
          rw [div_pow, div_div]
        rwa [heq] at h1
      have h1a10 : (1 + a) ^ 10 ≤ (2 * a) ^ 10 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 10
      have hstep : 13 * (49152 * (1 + a) ^ 10) ≤ 13 * 49152 * 2 ^ 10 * a ^ 10 := by
        rw [mul_pow] at h1a10
        calc 13 * (49152 * (1 + a) ^ 10) = (13 * 49152) * (1 + a) ^ 10 := by ring
          _ ≤ (13 * 49152) * (2 ^ 10 * a ^ 10) := mul_le_mul_of_nonneg_left h1a10 (by norm_num)
          _ = 13 * 49152 * 2 ^ 10 * a ^ 10 := by ring
      have hA_mul : 13 * 49152 * 2 ^ 10 * a ^ 10 * (2 ^ 11 * 39916800) ≤ a ^ 11 := by
        have hmul := mul_le_mul_of_nonneg_right hAdep_le (pow_nonneg ha0.le 10)
        rw [show 13 * 49152 * 2 ^ 10 * a ^ 10 * (2 ^ 11 * 39916800) =
            A_dep * a ^ 10 by simp only [A_dep]; ring, show a ^ 11 = a * a ^ 10 by ring]
        exact hmul
      exact hstep.trans (((le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 11 * 39916800)).mpr hA_mul).trans hP11)
    have hhalf : P / (49152 * (1 + a) ^ 10) ≤ P / (24576 * (1 + a) ^ 10) - 13 := by
      have : P / (24576 * (1 + a) ^ 10) = 2 * (P / (49152 * (1 + a) ^ 10)) := by
        field_simp; ring
      linarith
    have hNstep : P / N.eval a ≤ P / (49152 * (1 + a) ^ 10) :=
      div_le_div_of_nonneg_left hP0.le (by positivity)
        (le_trans (by linarith [pow_pos (by linarith : (0 : ℝ) < 1 + a) 10]) hN_ge_98304)
    linarith [hd_cold x hx]
  · intro x hx
    have h1 := hd_up x ⟨hx.1, hx.2.trans hxc_lt1.le⟩
    have hPb : 10 ^ 8 ≤ P := CF.hPb
    have hP1 : 1 ≤ P := by linarith
    have h2 : 2 * a * N₁d * P + 13 ≤ (2 * a * N₁d + 13) * P := by linarith
    have h3 : 2 * a * N₁d + 13 ≤ N.eval a := by
      rw [hN_eval]
      have h1a2 : (1 + a) ^ 2 ≤ (1 + a) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1_le : (1 : ℝ) ≤ (1 + a) ^ 12 := one_le_pow₀ (by linarith)
      calc 2 * a * N₁d + 13 = 8 * a * (1 + a) + 13 := by simp only [N₁d]; ring
        _ ≤ 8 * (1 + a) * (1 + a) + 13 := by
            linarith [mul_le_mul_of_nonneg_right (by linarith : 8 * a ≤ 8 * (1 + a)) (by linarith : 0 ≤ 1 + a)]
        _ = 8 * (1 + a) ^ 2 + 13 := by ring
        _ ≤ 8 * (1 + a) ^ 12 + 13 * (1 + a) ^ 12 := by linarith
        _ ≤ 2000000 * (1 + a) ^ 12 := by linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hP0.le))

end ThermoBlowup.Dyn.VIIC
