/-
# Lemma `uc8:Fanorm` for the constructed family: `‖F_a‖_{X²} ≤ N(a)√P`

The geometric column `F_a = (Df, -xw' - 2)` (`D = -x∂_x`) satisfies `‖F_a‖_{X²} ≤ N(a)√P`; the
cruder bound `N P` is `Fa_family`. Following the paper: split `(0, ∞)` at `s = min(x_c, ℓ)`
(`x_c = x(-10 log P)` the end of the cold interval of (H8), `ℓ` the cold region edge), so that
`a(1 - s) ≤ 1` and `m(s) ≤ 3e^{-a/2} ≤ 12√a/P`.

* On `(0, s]`: `m_ν|Df| ≤ 2μP̂` (`profile_H8_flux`), `μ ≤ 10⁵a⁶P̂^{-1/ν}`, `P̂e^{-a/2} ∈ [1/120, 120a²]`
  (`profile_H1_scales`) give `(Df)²m ≤ 4μ²P̂²e^{a(1/ν - 1/2)} ≤ N a¹⁶P`; and
  `|xw' + 2| ≤ 2ax²e^{ax²/2} + 3` (`cold_Fav`) gives `(xw' + 2)²m ≤ 8a²e^{a/2} + 18 ≤ 9a²P`.
* On `(s, ∞)`: `|F_a| ≤ 30P(1 + x)` (`Fa_family`) and `m(x) ≤ 3m(s)e^{-x²/2}` give
  `∫ ≤ 5400P²m(s)∫(1 + x)⁴e^{-x²/2} ≤ N√a P`.
-/
import ThermoBlowup.ColdFav
import ThermoBlowup.ProfileH8
import ThermoBlowup.ReserveFamily
import ThermoBlowup.MomentsTail

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- Gaussian tail comparison: `m_a(x) ≤ 3m_a(s)m_1(x)` for `0 ≤ s ≤ min(x, 1)`, `a ≥ 1`. -/
lemma gw_edge_tail_le {a s x : ℝ} (ha : 1 ≤ a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : s ≤ x) :
    gw a x ≤ 3 * (gw a s * gw 1 x) := by
  unfold gw
  rw [← Real.exp_add]
  have hx2 : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs0 hx 2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : -(a * x ^ 2) / 2 ≤ -(a * s ^ 2) / 2 + -(1 * x ^ 2) / 2 + 1 := by nlinarith
  calc exp (-(a * x ^ 2) / 2) ≤ exp (-(a * s ^ 2) / 2 + -(1 * x ^ 2) / 2 + 1) :=
        exp_le_exp.mpr h1
    _ = exp (-(a * s ^ 2) / 2 + -(1 * x ^ 2) / 2) * exp 1 := by rw [← Real.exp_add]
    _ ≤ exp (-(a * s ^ 2) / 2 + -(1 * x ^ 2) / 2) * 3 := by
        gcongr; linarith [Real.exp_one_lt_d9]
    _ = 3 * exp (-(a * s ^ 2) / 2 + -(1 * x ^ 2) / 2) := by ring

/-- Near the edge: `m_a(s) ≤ 3e^{-a/2}` when `a(1 - s) ≤ 1`. -/
lemma gw_near_one {a s : ℝ} (ha : 0 ≤ a) (hs : a * (1 - s) ≤ 1) :
    gw a s ≤ 3 * exp (-(a / 2)) := by
  unfold gw
  have h2 : 2 * s - 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
  have h : -(a * s ^ 2) / 2 ≤ -(a / 2) + 1 := by nlinarith
  calc exp (-(a * s ^ 2) / 2) ≤ exp (-(a / 2) + 1) := exp_le_exp.mpr h
    _ = exp (-(a / 2)) * exp 1 := by rw [Real.exp_add]
    _ ≤ exp (-(a / 2)) * 3 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ = 3 * exp (-(a / 2)) := by ring

/-- The `u`-weight: `m_ν|D| ≤ B` on `[0, 1]` gives `D²m ≤ B²e^{a(1/ν - 1/2)}`. -/
lemma cold_u_weight {a ν x D B : ℝ} (ha : 0 ≤ a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hD : exp (-(a * x ^ 2) / (2 * ν)) * |D| ≤ B) :
    D ^ 2 * gw a x ≤ B ^ 2 * exp (a * (1 / ν - 1 / 2)) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hE : gw a x = exp (-(a * x ^ 2) / (2 * ν)) ^ 2 * exp (a * x ^ 2 * (1 / ν - 1 / 2)) := by
    unfold gw
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hB : 0 ≤ exp (-(a * x ^ 2) / (2 * ν)) * |D| := by positivity
  have h1 : (exp (-(a * x ^ 2) / (2 * ν)) * |D|) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hB hD 2
  have hk : 0 ≤ 1 / ν - 1 / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hν0]; linarith [hν.2]
  have h2 : exp (a * x ^ 2 * (1 / ν - 1 / 2)) ≤ exp (a * (1 / ν - 1 / 2)) := by
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left hx2 (mul_nonneg ha hk)
    nlinarith
  calc D ^ 2 * gw a x =
        (exp (-(a * x ^ 2) / (2 * ν)) * |D|) ^ 2 * exp (a * x ^ 2 * (1 / ν - 1 / 2)) := by
        rw [hE, mul_pow, sq_abs]; ring
    _ ≤ B ^ 2 * exp (a * (1 / ν - 1 / 2)) :=
        mul_le_mul h1 h2 (exp_pos _).le (le_trans (sq_nonneg _) h1)

/-- `μe^{a/(2ν)} ≤ 10⁵·14400·a⁶` from `μ ≤ 10⁵a⁶P^{-1/ν}` and `Pe^{-a/2} ≥ 1/120`. -/
lemma mu_exp_le {μ P a ν : ℝ} (hP : 0 < P) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hPl : 1 / 120 ≤ P * exp (-(a / 2))) (hμ : μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) :
    μ * exp (a / (2 * ν)) ≤ 10 ^ 5 * a ^ 6 * 14400 := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have h1 : P ^ (-(1 / ν)) * exp (a / (2 * ν)) = exp ((a / 2 - log P) / ν) := by
    rw [Real.rpow_def_of_pos hP, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlog : a / 2 - log P ≤ log 120 := by
    have := Real.log_le_log (by norm_num) hPl
    rw [Real.log_mul hP.ne' (exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at this
    linarith
  have h120 : 0 < log 120 := Real.log_pos (by norm_num)
  have h2 : (a / 2 - log P) / ν ≤ 2 * log 120 := by
    rcases le_total (a / 2 - log P) 0 with h | h
    · have : (a / 2 - log P) / ν ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hν0.le
      linarith
    · rw [div_le_iff₀ hν0]
      nlinarith [hν.1]
  have h3 : exp ((a / 2 - log P) / ν) ≤ 14400 := by
    have e : (2 : ℝ) * log 120 = log (120 ^ 2) := by rw [Real.log_pow]; norm_num
    calc exp ((a / 2 - log P) / ν) ≤ exp (2 * log 120) := exp_le_exp.mpr h2
      _ = 14400 := by rw [e, Real.exp_log (by norm_num)]; norm_num
  have hA : 0 ≤ exp (a / (2 * ν)) := (exp_pos _).le
  have ha6 : 0 ≤ 10 ^ 5 * a ^ 6 := by positivity
  calc μ * exp (a / (2 * ν)) ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) * exp (a / (2 * ν)) :=
        mul_le_mul_of_nonneg_right hμ hA
    _ = 10 ^ 5 * a ^ 6 * exp ((a / 2 - log P) / ν) := by rw [mul_assoc, h1]
    _ ≤ 10 ^ 5 * a ^ 6 * 14400 := mul_le_mul_of_nonneg_left h3 ha6

/-- The cold `u`-bound: `(2μQ)²e^{a(1/ν - 1/2)} ≤ 1.2·10²³a¹⁶P`. -/
lemma cold_u_final {μ Q a ν P : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hμ0 : 0 ≤ μ)
    (hμe : μ * exp (a / (2 * ν)) ≤ 10 ^ 5 * a ^ 6 * 14400)
    (hQ : Q ^ 2 * exp (-(a / 2)) ≤ 14400 * a ^ 4 * P) :
    (2 * μ * Q) ^ 2 * exp (a * (1 / ν - 1 / 2)) ≤ 12 * 10 ^ 22 * a ^ 16 * P := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have e : exp (a * (1 / ν - 1 / 2)) = exp (a / (2 * ν)) ^ 2 * exp (-(a / 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h0 : 0 ≤ μ * exp (a / (2 * ν)) := mul_nonneg hμ0 (exp_pos _).le
  have h1 : (μ * exp (a / (2 * ν))) ^ 2 ≤ (10 ^ 5 * a ^ 6 * 14400) ^ 2 :=
    pow_le_pow_left₀ h0 hμe 2
  have hP0 : 0 ≤ 14400 * a ^ 4 * P := le_trans (by positivity) hQ
  calc (2 * μ * Q) ^ 2 * exp (a * (1 / ν - 1 / 2)) =
        4 * (μ * exp (a / (2 * ν))) ^ 2 * (Q ^ 2 * exp (-(a / 2))) := by rw [e]; ring
    _ ≤ 4 * (10 ^ 5 * a ^ 6 * 14400) ^ 2 * (14400 * a ^ 4 * P) := by
        apply mul_le_mul (by linarith) hQ (by positivity) (by positivity)
    _ = 4 * 14400 ^ 3 * 10 ^ 10 * (a ^ 16 * P) := by ring
    _ ≤ 12 * 10 ^ 22 * (a ^ 16 * P) := by
        apply mul_le_mul_of_nonneg_right (by norm_num)
        have : 0 ≤ a ^ 4 * P := by nlinarith [sq_nonneg (a ^ 2)]
        nlinarith [pow_nonneg (sq_nonneg a) 6, sq_nonneg (a ^ 6)]
    _ = 12 * 10 ^ 22 * a ^ 16 * P := by ring

/-- The `v`-weight: `|V| ≤ 2ax²e^{ax²/2} + 3` on `[0, 1]` gives `V²m ≤ 8a²e^{a/2} + 18`. -/
lemma cold_v_weight {a x V : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hV : |V| ≤ 2 * a * x ^ 2 * exp (a * x ^ 2 / 2) + 3) :
    V ^ 2 * gw a x ≤ 8 * a ^ 2 * exp (a / 2) + 18 := by
  set E := exp (a * x ^ 2 / 2) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEg : E * gw a x = 1 := by
    rw [hEdef]; unfold gw; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hg0 : 0 < gw a x := gw_pos a x
  have hg1 : gw a x ≤ 1 := by
    unfold gw; rw [Real.exp_le_one_iff]; have : 0 ≤ a * x ^ 2 := by positivity
    linarith
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ 1 := by nlinarith
  have hEa : E ≤ exp (a / 2) := by
    rw [hEdef]; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hx2 ha
    linarith
  have hT0 : 0 ≤ 2 * a * x ^ 2 * E := by positivity
  have hV2 : V ^ 2 ≤ (2 * a * x ^ 2 * E + 3) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV 2
  have hsq : (2 * a * x ^ 2 * E + 3) ^ 2 ≤ 8 * a ^ 2 * x ^ 4 * E ^ 2 + 18 := by
    nlinarith [sq_nonneg (2 * a * x ^ 2 * E - 3)]
  have key : (8 * a ^ 2 * x ^ 4 * E ^ 2 + 18) * gw a x =
      8 * a ^ 2 * x ^ 4 * E * (E * gw a x) + 18 * gw a x := by ring
  rw [hEg] at key
  have h3 : 8 * a ^ 2 * x ^ 4 * E ≤ 8 * a ^ 2 * exp (a / 2) := by
    have h8 : 0 ≤ 8 * a ^ 2 := by positivity
    calc 8 * a ^ 2 * x ^ 4 * E ≤ 8 * a ^ 2 * 1 * exp (a / 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hx4 h8) hEa (by linarith) (by positivity)
      _ = 8 * a ^ 2 * exp (a / 2) := by ring
  calc V ^ 2 * gw a x ≤ (8 * a ^ 2 * x ^ 4 * E ^ 2 + 18) * gw a x :=
        mul_le_mul_of_nonneg_right (hV2.trans hsq) hg0.le
    _ = 8 * a ^ 2 * x ^ 4 * E * 1 + 18 * gw a x := key
    _ ≤ 8 * a ^ 2 * exp (a / 2) + 18 := by nlinarith

/-- Splitting `(0, ∞)` at `s ∈ [0, 1]`: a bound `G ≤ B_c` on `(0, s]` and
`G ≤ T(1 + x)⁴e^{-x²/2}` on `(s, ∞)` give `∫_0^∞ G ≤ B_c + T∫_0^∞(1 + x)⁴e^{-x²/2}`. -/
lemma Ioi_split_bound {G : ℝ → ℝ} {s Bc T : ℝ} (hint : IntegrableOn G (Ioi 0)) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hBc : 0 ≤ Bc) (hT : 0 ≤ T)
    (hc : ∀ x ∈ Ioc 0 s, G x ≤ Bc) (ht : ∀ x ∈ Ioi s, G x ≤ T * ((1 + x) ^ 4 * gw 1 x)) :
    ∫ x in Ioi 0, G x ≤ Bc + T * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
  have hIc : IntegrableOn G (Ioc 0 s) := hint.mono_set Ioc_subset_Ioi_self
  have hIt : IntegrableOn G (Ioi s) := hint.mono_set (Ioi_subset_Ioi hs0)
  have hsplit : ∫ x in Ioi 0, G x = (∫ x in Ioc 0 s, G x) + ∫ x in Ioi s, G x := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIc hIt]
  rw [hsplit]
  have h1 : ∫ x in Ioc 0 s, G x ≤ Bc := by
    have h := setIntegral_mono_on hIc (integrableOn_const (by simp)) measurableSet_Ioc hc
    rw [setIntegral_const] at h
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs0,
      smul_eq_mul] at h
    nlinarith
  have hMi := integrableOn_poly4_gw
  have h2 : ∫ x in Ioi s, G x ≤ T * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
    have h3 := setIntegral_mono_on hIt ((hMi.mono_set (Ioi_subset_Ioi hs0)).const_mul T)
      measurableSet_Ioi ht
    rw [integral_const_mul] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hT)
    refine setIntegral_mono_set hMi ?_ (ae_of_all _ (Ioi_subset_Ioi hs0))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  linarith

set_option maxHeartbeats 16000000 in
/-- **Lemma `uc8:Fanorm` for the constructed family**: `‖F_a‖_{X²} ≤ N(a)√P` with
`N(a) = C a⁸`, `F_a = (Df, -xw' - 2)`, `‖·‖²_{X²} = ∫_0^∞|·|²e^{-ax²/2}`. -/
theorem Fanorm_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      √(∫ x in Ioi 0, ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
        (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x) ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 8 * √(Pstar (mZero K K' β ν).2.2.2.1) := by
  have hMi := integrableOn_poly4_gw
  set M := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  refine ⟨√(2 * 10 ^ 23 + 64800 * M), Real.sqrt_nonneg _, ?_⟩
  obtain ⟨C₁, -, β₁, hFa⟩ := Fa_family hF
  obtain ⟨β₂, hH8⟩ := profile_H8_flux hF (M := 10) (by norm_num)
  obtain ⟨β₃, hS⟩ := profile_H1_scales hF
  obtain ⟨β₄, hCF⟩ := cold_Fav hF
  obtain ⟨β₅, hZ⟩ := mZero_spec hF
  obtain ⟨β₆, hA⟩ := asm_facts hF
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ β₆), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max β₁ β₂) (max β₃ β₄)) (max β₅ β₆)
  have hm2 := le_max_right (max (max β₁ β₂) (max β₃ β₄)) (max β₅ β₆)
  have hb1 : β₁ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hb2 : β₂ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hb3 : β₃ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hb4 : β₄ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hb5 : β₅ ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hb6 : β₆ ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨hy, hy0⟩ := hZ β hb5 ν hν
  have F := hA β hb6 ν hν _ hy hy0
  obtain ⟨hpt, hint, -⟩ := hFa β hb1 ν hν
  obtain ⟨ξm, hξm, hmax, hflux⟩ := hH8 β hb2 ν hν _ hy hy0
  obtain ⟨ξm', hξm', hmax', hs1, hs2, hs3, hs4, hs5, hs6, -, hs8, hs9, -⟩ :=
    hS β hb3 ν hν _ hy hy0
  have hcold := hCF β hb4 ν hν _ hy hy0
  have hWeq : asmW K K' β ν (mZero K K' β ν) ξm' = asmW K K' β ν (mZero K K' β ν) ξm :=
    le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)
  have hPeq : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    unfold asmP; rw [hWeq]
  rw [hPeq] at hs1 hs2 hs3 hs4 hs5 hs6 hs8 hs9
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set Q := asmP K K' β ν y ξm with hQdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set ℓ := aEll β y with hℓdef
  set xc := 1 + (-(10 * log Q) - innerC0) / Q with hxcdef
  -- scales
  have hβ0 : 0 < β := F.hβ
  have ha5 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : (10 : ℝ) ^ 8 ≤ P := F.hPb
  have hQ0 : 0 < Q := by linarith
  have hZ6 : 6 * 10 ^ 6 ≤ cutZ β := F.Z_ge
  have haZ : a ≤ cutZ β / 2 := F.a_le_half_Z
  have hC0 := innerC0_bounds
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := F.hbig
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ27 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hZ17 : cutZ β ≤ cutZ β ^ 7 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hZ7 : 0 ≤ cutZ β ^ 7 := by positivity
  -- the cold edge `ℓ`
  have hℓ0 : 1 / 2 ≤ ℓ := F.hℓ0
  have hℓ1 : ℓ < 1 := F.hℓ1
  have hPℓ : P * (1 - ℓ) = cutZ β + innerC0 := by linear_combination -F.hηℓ
  have haℓ : a * (1 - ℓ) ≤ 1 := by
    have hPβ := (abs_le.mp F.hPβ).1
    have e1 : a * innerC0 ≤ a := by nlinarith [hC0.2]
    have e2 : a * (cutZ β + 1) ≤ cutZ β / 2 * (cutZ β + 1) :=
      mul_le_mul_of_nonneg_right haZ (by linarith)
    have e3 : β ≤ β * (a - 4) := by nlinarith
    have h1 : a * (cutZ β + innerC0) ≤ P := by nlinarith
    have h2 : a * (1 - ℓ) * P = a * (cutZ β + innerC0) := by rw [← hPℓ]; ring
    have h3 : a * (1 - ℓ) * P ≤ 1 * P := by linarith
    exact le_of_mul_le_mul_right h3 hP0
  -- the end `x_c` of the cold interval of (H8)
  have hlogQ : log Q ≤ a := by
    have := Real.log_le_log hQ0 hs2
    rwa [Real.log_exp] at this
  have hlogQ1 : 1 ≤ log Q := by
    have := Real.log_le_log (exp_pos 1) (show exp 1 ≤ Q by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have h1xc : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
  have haxc : a * (1 - xc) ≤ 1 := by
    rw [h1xc, ← mul_div_assoc, div_le_one hQ0]
    have e1 : a * (10 * log Q + innerC0) ≤ a * (10 * a + 1) := by
      apply mul_le_mul_of_nonneg_left _ ha0; linarith [hC0.2]
    have e2 : 22 * a ≤ β := by nlinarith
    have e3 : 11 * a ^ 2 ≤ β * a / 2 := by nlinarith
    nlinarith
  -- the split point
  obtain ⟨s, hsdef⟩ : ∃ s, s = min xc ℓ := ⟨_, rfl⟩
  have hsxc : s ≤ xc := hsdef ▸ min_le_left _ _
  have hsℓ : s ≤ ℓ := hsdef ▸ min_le_right _ _
  have has : a * (1 - s) ≤ 1 := by
    rcases min_choice xc ℓ with h | h
    · rw [hsdef, h]; exact haxc
    · rw [hsdef, h]; exact haℓ
  have hs1' : s ≤ 1 := by linarith
  have hs0 : 1 / 2 ≤ s := by nlinarith
  -- auxiliary bounds
  have hμ0 : 0 ≤ μ := le_trans (div_nonneg (Real.rpow_pos_of_pos hQ0 _).le (by norm_num)) hs5
  have hμe : μ * exp (a / (2 * ν)) ≤ 10 ^ 5 * a ^ 6 * 14400 := mu_exp_le hQ0 hν hs3 hs6
  have hQle : Q ≤ 120 * a ^ 2 * P := by
    calc Q = Q * exp (-(a / 2)) * exp (a / 2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 120 * a ^ 2 * exp (a / 2) := mul_le_mul_of_nonneg_right hs4 (exp_pos _).le
      _ ≤ 120 * a ^ 2 * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hQ2 : Q ^ 2 * exp (-(a / 2)) ≤ 14400 * a ^ 4 * P := by
    calc Q ^ 2 * exp (-(a / 2)) = Q * (Q * exp (-(a / 2))) := by ring
      _ ≤ (120 * a ^ 2 * P) * (120 * a ^ 2) :=
          mul_le_mul hQle hs4 (by positivity) (by positivity)
      _ = 14400 * a ^ 4 * P := by ring
  have hu' := cold_u_final hν hμ0 hμe hQ2
  have ha16 : a ^ 2 ≤ a ^ 16 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha16P : a ^ 2 * P ≤ a ^ 16 * P := mul_le_mul_of_nonneg_right ha16 hP0.le
  have hv' : 8 * a ^ 2 * exp (a / 2) + 18 ≤ 9 * a ^ 2 * P := by
    have h1 : 8 * a ^ 2 * exp (a / 2) ≤ 8 * a ^ 2 * P :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 18 ≤ a ^ 2 * P := by nlinarith
    linarith
  -- the cold piece
  have hcoldpt : ∀ x ∈ Ioc 0 s, ((x * asmF' K K' β ν y x) ^ 2 +
      (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x ≤ 2 * 10 ^ 23 * a ^ 16 * P := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2.trans hs1'
    have hxc' : x ∈ Icc 0 xc := ⟨hx0, hx.2.trans hsxc⟩
    have hxℓ : x ∈ Icc 0 ℓ := ⟨hx0, hx.2.trans hsℓ⟩
    obtain ⟨-, -, hD⟩ := hflux x hxc'
    have hu := cold_u_weight ha0 hν hx0 hx1 hD
    have hv := cold_v_weight ha0 hx0 hx1 (hcold x hxℓ)
    rw [add_mul]
    linarith
  -- the hot piece
  have htailpt : ∀ x ∈ Ioi s, ((x * asmF' K K' β ν y x) ^ 2 +
      (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x ≤
        5400 * P ^ 2 * gw a s * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hxs : s ≤ x := le_of_lt hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨hu, hv⟩ := hpt x hx0
    have hu2 : (x * asmF' K K' β ν y x) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hv2 : (x * asmW' K K' β ν y x + 2) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hg := gw_edge_tail_le ha1 (by linarith) hs1' hxs
    have h14 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hgx : 0 ≤ gw a x := (gw_pos a x).le
    have hgs : 0 < gw a s := gw_pos a s
    have hg1 : 0 < gw 1 x := gw_pos 1 x
    calc ((x * asmF' K K' β ν y x) ^ 2 + (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x
        ≤ (2 * (30 * P * (1 + x)) ^ 2) * gw a x :=
          mul_le_mul_of_nonneg_right (by linarith) hgx
      _ ≤ (2 * (30 * P * (1 + x)) ^ 2) * (3 * (gw a s * gw 1 x)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 5400 * P ^ 2 * gw a s * ((1 + x) ^ 2 * gw 1 x) := by ring
      _ ≤ 5400 * P ^ 2 * gw a s * ((1 + x) ^ 4 * gw 1 x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14 hg1.le) (by positivity)
  have hI := Ioi_split_bound hint (by linarith) hs1' (by positivity)
    (mul_nonneg (by positivity) (gw_pos a s).le) hcoldpt htailpt
  -- `P²m(s) ≤ 12√a P`
  have hgs : gw a s ≤ 3 * exp (-(a / 2)) := gw_near_one ha0 has
  have hPe : P * exp (-(a / 2)) ≤ 4 * √a := by
    calc P * exp (-(a / 2)) ≤ 4 * √a * exp (a / 2) * exp (-(a / 2)) :=
          mul_le_mul_of_nonneg_right hPs2 (exp_pos _).le
      _ = 4 * √a := by rw [mul_assoc, ← Real.exp_add]; simp
  have hsa : √a ≤ a ^ 16 := by
    have h1 : √a ≤ a := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : a ≤ a ^ 16 := by
      calc a = a ^ 1 := (pow_one _).symm
        _ ≤ a ^ 16 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have htail : 5400 * P ^ 2 * gw a s ≤ 64800 * a ^ 16 * P := by
    have h1 : P ^ 2 * gw a s ≤ P * (3 * (P * exp (-(a / 2)))) := by
      calc P ^ 2 * gw a s ≤ P ^ 2 * (3 * exp (-(a / 2))) :=
            mul_le_mul_of_nonneg_left hgs (by positivity)
        _ = P * (3 * (P * exp (-(a / 2)))) := by ring
    have h2 : P * (3 * (P * exp (-(a / 2)))) ≤ P * (3 * (4 * a ^ 16)) := by
      apply mul_le_mul_of_nonneg_left _ hP0.le
      nlinarith
    nlinarith
  have hfin : ∫ x in Ioi 0, ((x * asmF' K K' β ν y x) ^ 2 +
      (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x ≤ (2 * 10 ^ 23 + 64800 * M) * a ^ 16 * P := by
    have h := mul_le_mul_of_nonneg_right htail hM0
    nlinarith
  calc √(∫ x in Ioi 0, ((x * asmF' K K' β ν y x) ^ 2 +
        (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x)
      ≤ √((2 * 10 ^ 23 + 64800 * M) * a ^ 16 * P) := Real.sqrt_le_sqrt hfin
    _ = √(2 * 10 ^ 23 + 64800 * M) * a ^ 8 * √P := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show a ^ 16 = (a ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end ThermoBlowup
