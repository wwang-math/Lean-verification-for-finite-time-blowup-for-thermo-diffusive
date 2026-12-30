/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6b: The Upper Bridge (`upperbridgev4:comparison`, `upperbridgev4:inverse`, `upperbridgev4:rows`)

Proves all three results of Section `upperbridgev4` (paper lines 14077–14299) unconditionally
for the constructed family (`hF : ColdFamily K K'`):

1. **Lemma `upperbridgev4:comparison`** (`upperbridgev4_comparison_family`, paper lines 14078–14089):
   for every `ν ∈ [1/2, 1]` and fixed `c_* > 0`, `C_* > 0`, throughout the sector
   `Re z ≥ -(1/16) |z|` (`|arg z| ≤ π/2 + arcsin(1/16)`), `c_* a⁻¹² ≤ |z| / Ps² ≤ C_*`,
   both scalar resolvents exist and `‖Š_z - innerSin ν (z / Ps²)‖ ≤ CN · a⁴⁴ / Ps`.
2. **Lemma `upperbridgev4:inverse`** (`upperbridgev4_inverse_family`, paper lines 14142–14154):
   for every `ν` in the near-equality range of `InnerCount.innercountv4_theorem`
   (`1 < ν⁻¹ < 1 + ε_*`) and every fixed `C_* > 0`, there exist `ε ∈ (0, 1/16]`, `C_S > 0`,
   `C_N > 0`, and `β₀` such that for all `β ≥ β₀`, throughout the wide cone
   `|Re z| ≤ ε |Im z|`, `Ps² / (8 a¹²) ≤ |z| ≤ 2 C_* Ps²`,
   `1 - S_z` is invertible with `‖(1 - S_z)⁻¹‖ ≤ C_S`, `z ∈ nonEig 𝓛`, and
   `‖(z - 𝓛)⁻¹‖_{X² → X²} ≤ C_N · a²⁴ / Ps²`.
3. **Theorem `upperbridgev4:rows`** (`upperbridgev4_rows_family`, paper lines 14211–14238):
   for every `ν` in the near-equality range, every fixed `C_* > 0`, `M > 0`, and admissible pin
   test function `ω`, on the narrower cone `|Re z| ≤ (ε / 2) |Im z|`,
   `Ps² / (4 a¹²) ≤ R = |z| ≤ C_* Ps²`, for every `j ∈ {0, 1, 2}`:
   * General vector `h ∈ X²`: `‖∂_z^j [R(·) h](z)‖_{Y₀} ≤ C_N a²⁴ P⁻¹ R⁻ʲ ‖h‖`,
     `‖∂_z^j [ℓ R(·) h](z)‖ ≤ C_N a²⁴ P⁻² R⁻ʲ ‖h‖`, and filtered outputs
     `‖∂_z^j (W_h, k_h, v_h)(z)‖_{Y₀ × ℂ²} ≤ C_N a²⁴ P⁻¹ R⁻ʲ ‖h‖`;
   * Any `z`-independent `Q : X² →L[ℂ] X²` with `‖Q‖ ≤ N_Q` and prepared source `g ∈ X²` with
     `‖g‖ ≤ N_g P⁻¹/²`: (`upperbridgev4:prepared`)
     `‖∂_z^j (W_g, k_g, v_g)(z)‖_{Y₀ × ℂ²} ≤ C_N a²⁴ N_Q N_g P⁻³/² R⁻ʲ`;
   * Any `z`-independent `Q` with `‖Q‖ ≤ N_Q` and `h₀ ∈ X`: (`upperbridgev4:burning` &
     `upperbridgev4:burning-pin`)
     `‖∂_z^j (W_b, k_b, v_b)(z)‖_{Y₀ × ℂ²} ≤ C_N a²⁴ N_Q R⁻ʲ ‖h₀‖` and
     `‖∂_z^j [ℓ R(·) (Q C_r h₀)](z)‖ ≤ C_N a²⁴ N_Q P⁻¹ R⁻ʲ ‖h₀‖`.
-/
import ThermoBlowup.SpecChain8
import ThermoBlowup.SpecChain9
import ThermoBlowup.BurnRows4
import ThermoBlowup.BurnRows3c
import ThermoBlowup.HighInverseFamily
import ThermoBlowup.UpperBridge
import ThermoBlowup.R10Defs

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.SpecChain ThermoBlowup.R10

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Section 1: Lemma `upperbridgev4:comparison` (sector inner comparison) -/

section UpperBridgeComparison

/-- Superexponential tail decay: for `c_star > 0`, `a ≥ max 1000 (1000 / √c_star)`, and
`Ps ≤ exp (2 * a)`, `a ^ 24 * exp (-(√c_star / 20) * a ^ 2) ≤ 1 / Ps`. -/
private lemma upperbridge_superexp_tail {c_star a Ps : ℝ} (hc : 0 < c_star)
    (ha1000 : 1000 ≤ a) (ha_c : 1000 / Real.sqrt c_star ≤ a) (hPs0 : 0 < Ps)
    (hPs_exp : Ps ≤ Real.exp (2 * a)) :
    a ^ 24 * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2)) ≤ 1 / Ps := by
  have ha0 : 0 < a := by linarith only [ha1000]
  have hsc : 0 < Real.sqrt c_star := Real.sqrt_pos.mpr hc
  have h1000 : 1000 ≤ Real.sqrt c_star * a := by
    rw [div_le_iff₀ hsc] at ha_c; linarith only [ha_c]
  have hlog_a : a ^ 24 ≤ Real.exp (24 * a) := by
    have h1 : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
    calc a ^ 24 ≤ (Real.exp a) ^ 24 := pow_le_pow_left₀ ha0.le h1 24
      _ = Real.exp (24 * a) := by rw [← Real.exp_nat_mul]; norm_cast
  have hexp_le : 2 * a + 24 * a - Real.sqrt c_star / 20 * a ^ 2 ≤ 0 := by
    have h1 : 50 * a ≤ Real.sqrt c_star / 20 * a ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1000 ha0.le
      nlinarith only [this, ha0]
    linarith only [h1, ha0]
  have hprod : Ps * (a ^ 24 * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2))) ≤ 1 := by
    calc Ps * (a ^ 24 * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2)))
        ≤ Real.exp (2 * a) * (Real.exp (24 * a) * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2))) :=
          mul_le_mul hPs_exp (mul_le_mul_of_nonneg_right hlog_a (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * a + 24 * a - Real.sqrt c_star / 20 * a ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
      _ = 1 := Real.exp_zero
  rw [le_div_iff₀ hPs0, mul_comm]; exact hprod

/-- Elementary scale helper: `Ps ≤ Real.exp (2 * a)` from `AsmFacts` and `Ps ≤ 2 * Pstar a`. -/
private lemma upperbridge_Ps_le_exp_two_a {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5} {Ps : ℝ}
    (Fa : AsmFacts K K' β ν y) (hPup : Ps ≤ 2 * Pstar y.2.2.2.1) :
    Ps ≤ Real.exp (2 * y.2.2.2.1) := by
  let a := y.2.2.2.1
  have hlogβ : 10 ^ 6 ≤ Real.log β := Fa.hlog
  have hβ0 : 0 < β := Fa.hβ
  have ha50 : 50000 ≤ a := Fa.ha
  have hlog_le_a : Real.log β ≤ a := by
    have h1 := (abs_le.mp Fa.haβ).1
    have hll : Real.log (Real.log β) ≤ Real.log β / 2 := by
      have hlp : 0 < Real.log β := by linarith only [hlogβ]
      have hle := Real.log_le_sub_one_of_pos (show 0 < Real.log β / 2 by positivity)
      have hl2 : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.log_div hlp.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hle
      linarith only [hle, hl2]
    linarith only [h1, hll, hlogβ]
  have hβ_exp : β ≤ Real.exp a := by
    calc β = Real.exp (Real.log β) := (Real.exp_log hβ0).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr hlog_le_a
  have h4a_exp : 4 * a ≤ Real.exp a := by
    have h1 := Real.add_one_le_exp (a / 2)
    have hsq : Real.exp (a / 2) ^ 2 = Real.exp a := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith only [h1, hsq, ha50]
  have hP1 : Pstar a ≤ 2 * a * β := by
    have := (abs_le.mp Fa.hPβ).2; nlinarith only [this, ha50, hβ0]
  calc Ps ≤ 2 * Pstar a := hPup
    _ ≤ 2 * (2 * a * β) := by linarith only [hP1]
    _ = (4 * a) * β := by ring
    _ ≤ Real.exp a * Real.exp a := mul_le_mul h4a_exp hβ_exp hβ0.le (Real.exp_pos _).le
    _ = Real.exp (2 * a) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 2500000 in
/-- **Lemma `upperbridgev4:comparison` (paper lines 14078–14089)** for the constructed family:
for every `ν ∈ [1/2, 1]` and fixed `c_* > 0`, `C_* > 0`, throughout the sector
`Re z ≥ -(1/16) |z|` (`|arg z| ≤ π/2 + arcsin(1/16)`), `c_* a⁻¹² ≤ |z| / Ps² ≤ C_*`,
both scalar resolvents exist and `‖Š_z - innerSin ν (z / Ps²)‖ ≤ CN · a⁴⁴ / Ps`. -/
theorem upperbridgev4_comparison_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν c_star Cstar : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hcstar : 0 < c_star)
    (_hCstar : 0 < Cstar) :
    ∃ β₀ CN : ℝ, 0 < CN ∧ ∀ β ≥ β₀,
      let y := mZero K K' β ν
      let a := y.2.2.2.1
      ∃ (ha : 0 < a) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν y ∧
        P.μ = mMu K ν a y.2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2 P.Vm)
          (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
          Ps = asmP K K' β ν y ξm) ∧
        ∀ z : ℂ, -((1 / 16 : ℝ) * ‖z‖) ≤ z.re →
          c_star * a ^ (-(12 : ℤ)) ≤ ‖z‖ / Ps ^ 2 →
          ‖z‖ / Ps ^ 2 ≤ Cstar →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) ∧
          ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
            innerSin ν (z / ((Ps ^ 2 : ℝ) : ℂ))‖ ≤
            CN * a ^ 44 / Ps := by
  have hν0 : 0 < ν := by linarith
  have hCw0 : 0 < InnerCount.CwDecay := InnerCount.CwDecay_pos
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hsc_pos : 0 < Real.sqrt c_star := Real.sqrt_pos.mpr hcstar
  obtain ⟨KN, _, hdata⟩ := family_scale_data hF 50 (by norm_num)
  let KZ : ℝ := max KN 2000
  have hKZ_ge_KN : KN ≤ KZ := le_max_left _ _
  have hKZ2000 : 2000 ≤ KZ := le_max_right _ _
  obtain ⟨C, hC0, β₁, hdat⟩ := hdata KZ hKZ_ge_KN
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF
    (max (max (1000 : ℝ) (1000 / Real.sqrt c_star)) (100 * KZ)) one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 40 (by norm_num : (0 : ℝ) < 1)
  let M_c : ℝ := max (1 / c_star) 1
  have hMc1 : 1 ≤ M_c := le_max_right _ _
  have hMc0 : 0 < M_c := by linarith only [hMc1]
  have hMc_inv : 1 / c_star ≤ M_c := le_max_left _ _
  have hMc_sq : 1 / Real.sqrt c_star ≤ M_c := by
    have h1 : 1 / Real.sqrt c_star ≤ max (1 / c_star) 1 := by
      rcases le_or_gt 1 c_star with hc1 | hc1
      · have hsq : 1 ≤ Real.sqrt c_star := Real.one_le_sqrt.mpr hc1
        exact ((div_le_one hsc_pos).mpr hsq).trans (le_max_right _ _)
      · have hsq : Real.sqrt c_star ≤ 1 := Real.sqrt_le_one.mpr hc1.le
        have h2 : c_star ≤ Real.sqrt c_star := by
          have := mul_le_mul_of_nonneg_left hsq hsc_pos.le
          rwa [Real.mul_self_sqrt hcstar.le, mul_one] at this
        exact (one_div_le_one_div_of_le hcstar h2).trans (le_max_left _ _)
    exact h1
  let Bpoly : ℝ := max (max (100 * KZ + 1) (16 * 3 ^ 8 + 16 * |innerC0| + 16))
    (max (8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
      (max (1000 * (M_c + 1) * 3 ^ 13)
        (max (1000 * M_c ^ 3 * InnerCount.CwDecay ^ 2) (InnerCount.CqLeft + 1))))
  let c312 : ℝ := (3 : ℝ) ^ 12 + 1
  let L₀ : ℝ := max (max L₁ 100) (max (2 * Real.log (Bpoly + 1) + 10) (2 * Real.log c312 + 10))
  let Cε : ℝ := C + 10 ^ 33
  let Emax : ℝ := Real.exp (Real.sqrt Cstar / 8)
  obtain ⟨CN, hCN_def⟩ : ∃ x : ℝ, x =
      4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax + 48 * C + 8) + 4 :=
    ⟨_, rfl⟩
  have hCN0 : 0 < CN := by rw [hCN_def]; positivity
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp L₀), CN, hCN0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, hβe⟩ := hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, _hla, ha3, hPstar, hrel, _hhot, _hc0,
    _htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, -, -, -⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha_big, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha1000 : 1000 ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_big
  have ha_c : 1000 / Real.sqrt c_star ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_big
  have h100KZ : 100 * KZ ≤ a := (le_max_right _ _).trans ha_big
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2 Pr.Vm
  let Ps := asmP K K' β ν y ξm
  have hPs' : asmP K K' β ν y ξm' = Ps := by
    dsimp only [Ps]; unfold asmP; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  rw [hPs'] at hratio
  have hβ0 : 0 < β := Fa.hβ
  have hlogPs_ge : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans (Real.log_le_log hβ0 hβP)
  have hlogPs100 : 100 ≤ Real.log Ps := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogPs_ge
  have hlogPs_pow : Real.log Ps ^ 40 ≤ Real.exp (Real.log Ps / 2) := by
    simpa [one_mul] using hL₁ (Real.log Ps) (((le_max_left _ _).trans (le_max_left _ _)).trans hlogPs_ge)
  have hBp0 : 0 ≤ Bpoly := by dsimp only [Bpoly]; positivity
  have hBpoly_le : Bpoly ≤ Real.exp (Real.log Ps / 2) := by
    have h2 : 2 * Real.log (Bpoly + 1) + 10 ≤ Real.log Ps :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogPs_ge
    calc Bpoly ≤ Bpoly + 1 := by linarith
      _ = Real.exp (Real.log (Bpoly + 1)) := (Real.exp_log (by linarith only [hBp0])).symm
      _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
  have hB_pow_le_Ps : Bpoly * Real.log Ps ^ 40 ≤ Ps := by
    calc Bpoly * Real.log Ps ^ 40
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul hBpoly_le hlogPs_pow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hPs1 : 1 ≤ Ps := by
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have hlogPs_mono : ∀ k : ℕ, k ≤ 40 → Real.log Ps ^ k ≤ Real.log Ps ^ 40 := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hlogPs100]) hk
  have hPup : Ps ≤ 2 * Pstar a := by
    have hε : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
      have hcz : 2000 ≤ cutZ β ^ 5 := by
        have h6 : (6 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
        calc (2000 : ℝ) ≤ 6 ^ 5 := by norm_num
          _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) h6 5
      have h1 : 10 ^ 25 * asmEps K K' β ν * 2000 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz (by have := Fa.hε0; positivity)
      linarith only [Fa.hsmall, h1,
        show 10 ^ 28 * asmEps K K' β ν = (1 / 2) * (10 ^ 25 * asmEps K K' β ν * 2000) by ring]
    have hr := (abs_le.mp hratio).2
    have h2 : Ps / Pstar a ≤ 2 := by linarith only [hr, hε]
    rwa [div_le_iff₀ Fa.Pb_pos] at h2
  have hPs_exp : Ps ≤ Real.exp (2 * a) := upperbridge_Ps_le_exp_two_a Fa hPup
  have hPs_big : max (max (100 * KZ * Real.log Ps) (16 * a ^ 8 + 16 * |innerC0| + 16))
      (max (8 * C * a ^ 6) (10 ^ 32 * a ^ 2)) ≤ Ps := by
    have hlp1 : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · have h1 : 100 * KZ ≤ Bpoly := le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : Real.log Ps ≤ Real.log Ps ^ 40 := by simpa using hlogPs_mono 1 (by norm_num)
      exact (mul_le_mul h1 h2 (by positivity) hBp0).trans hB_pow_le_Ps
    · have ha8 : a ^ 8 ≤ 3 ^ 8 * Real.log Ps ^ 8 := by
        calc a ^ 8 ≤ (3 * Real.log Ps) ^ 8 := pow_le_pow_left₀ ha.le ha3 8
          _ = 3 ^ 8 * Real.log Ps ^ 8 := by ring
      have h1 : 16 * 3 ^ 8 + 16 * |innerC0| + 16 ≤ Bpoly := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : 1 ≤ Real.log Ps ^ 8 := one_le_pow₀ hlp1
      calc 16 * a ^ 8 + 16 * |innerC0| + 16
          ≤ (16 * 3 ^ 8 + 16 * |innerC0| + 16) * Real.log Ps ^ 8 := by
            nlinarith only [ha8, h2, abs_nonneg innerC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 :=
            mul_le_mul h1 (hlogPs_mono 8 (by norm_num)) (by positivity) hBp0
        _ ≤ Ps := hB_pow_le_Ps
    · have ha6 : a ^ 6 ≤ 3 ^ 6 * Real.log Ps ^ 6 := by
        calc a ^ 6 ≤ (3 * Real.log Ps) ^ 6 := pow_le_pow_left₀ ha.le ha3 6
          _ = 3 ^ 6 * Real.log Ps ^ 6 := by ring
      have h1 : 8 * C * 3 ^ 6 ≤ Bpoly :=
        le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      calc 8 * C * a ^ 6 ≤ (8 * C * 3 ^ 6) * Real.log Ps ^ 6 := by nlinarith only [ha6, hC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 6 (by norm_num)) (by positivity) hBp0
        _ ≤ Ps := hB_pow_le_Ps
    · have ha2 : a ^ 2 ≤ 3 ^ 2 * Real.log Ps ^ 2 := by
        calc a ^ 2 ≤ (3 * Real.log Ps) ^ 2 := pow_le_pow_left₀ ha.le ha3 2
          _ = 3 ^ 2 * Real.log Ps ^ 2 := by ring
      have h1 : 10 ^ 32 * 3 ^ 2 ≤ Bpoly :=
        le_trans (by linarith only [hC0]) ((le_max_left _ _).trans (le_max_right _ _))
      calc 10 ^ 32 * a ^ 2 ≤ (10 ^ 32 * 3 ^ 2) * Real.log Ps ^ 2 := by nlinarith only [ha2]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 2 (by norm_num)) (by positivity) hBp0
        _ ≤ Ps := hB_pow_le_Ps
  have hCq_big : InnerCount.CqLeft ≤ Ps ^ (100 : ℝ) := by
    have h0 : InnerCount.CqLeft + 1 ≤ Bpoly :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 : Bpoly ≤ Ps :=
      (le_mul_of_one_le_right hBp0 (one_le_pow₀ (by linarith only [hlogPs100]))).trans hB_pow_le_Ps
    have h3 : Ps ≤ Ps ^ (100 : ℕ) := (pow_one Ps).symm.le.trans (pow_le_pow_right₀ hPs1 (by norm_num))
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [h0, h2, h3]
  have hKN_le' : ∀ ξ ∈ Icc 0 (1 + (-(KZ * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν y ξ) ≤ Ps ^ (-(50 : ℝ)) := fun ξ hξ =>
    hcold ξ ⟨hξ.1, hξ.2.trans (add_le_add_right
      (div_le_div_of_nonneg_right (by nlinarith only [hKZ_ge_KN, hlogPs100]) hPs0.le) 1)⟩
  obtain ⟨hq_glob, hw_glob, hw_tail, hw_win, hloc⟩ :=
    profile_inner_bounds hν1 hν2 Fa Pr hPE hPμ0.1 hPμ0.2 hPF hmax rfl hPs0 hβP hKZ2000 hKN_le' hC0
      hrel hratio hPstar hPs_big hCq_big
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hsector_re hzlo hzhi => ?_⟩
  let U := gaugeU (a := a) (c₀ := innerC0) hPs0
  let Ω : ℂ := z / ((Ps ^ 2 : ℝ) : ℂ)
  have hΩ_norm : ‖Ω‖ = ‖z‖ / Ps ^ 2 := by
    dsimp only [Ω]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
  have ha12_lo : a ^ (-(12 : ℤ)) = 1 / a ^ 12 := by rw [zpow_neg, zpow_ofNat, one_div]
  rw [ha12_lo] at hzlo
  have hΩ_lo : c_star / a ^ 12 ≤ ‖Ω‖ := by
    rw [hΩ_norm]; linarith only [hzlo, show c_star * (1 / a ^ 12) = c_star / a ^ 12 by ring]
  have hΩ_hi : ‖Ω‖ ≤ Cstar := by rwa [hΩ_norm]
  have hΩ0 : 0 < ‖Ω‖ := lt_of_lt_of_le (by positivity) hΩ_lo
  have hz_lo : c_star * Ps ^ 2 / a ^ 12 ≤ ‖z‖ := by
    rw [hΩ_norm, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hPs0)] at hΩ_lo
    rw [div_le_iff₀ (by positivity)]; linarith only [hΩ_lo]
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_lo
  have ha13_Ps : 1000 * (M_c + 1) * a ^ 13 ≤ Ps := by
    have ha13 : a ^ 13 ≤ 3 ^ 13 * Real.log Ps ^ 13 := by
      calc a ^ 13 ≤ (3 * Real.log Ps) ^ 13 := pow_le_pow_left₀ ha.le ha3 13
        _ = 3 ^ 13 * Real.log Ps ^ 13 := by ring
    have h1 : 1000 * (M_c + 1) * 3 ^ 13 ≤ Bpoly :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc 1000 * (M_c + 1) * a ^ 13
        ≤ (1000 * (M_c + 1) * 3 ^ 13) * Real.log Ps ^ 13 := by nlinarith only [ha13, hMc0]
      _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 13 (by norm_num)) (by positivity) hBp0
      _ ≤ Ps := hB_pow_le_Ps
  have h10a : 10 * a ≤ ‖z‖ := by
    have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
    have h1 : 10 * a ^ 13 ≤ c_star * Ps := by
      have h2 : 10 * (1 / c_star) * a ^ 13 ≤ Ps := by
        have : 10 * (1 / c_star) ≤ 1000 * (M_c + 1) := by linarith only [hMc_inv, hMc0]
        nlinarith only [this, ha13_Ps, pow_nonneg ha.le 13]
      have h3 := mul_le_mul_of_nonneg_left h2 hcstar.le
      have he : c_star * (10 * (1 / c_star) * a ^ 13) = 10 * a ^ 13 := by field_simp [hcstar.ne']
      linarith only [h3, he]
    have h2 : 10 * a ≤ c_star * Ps ^ 2 / a ^ 12 := by
      rw [le_div_iff₀ (by positivity)]
      calc 10 * a * a ^ 12 = 10 * a ^ 13 := by ring
        _ ≤ c_star * Ps := h1
        _ ≤ c_star * Ps ^ 2 := mul_le_mul_of_nonneg_left hPs_sq hcstar.le
    linarith only [h2, hz_lo]
  have hGood : (AgmonScalar.thermalData ha).Good z := ⟨by linarith only [hsector_re, norm_nonneg z], h10a⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let DF : AgmonScalar.ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := by linarith only [hPμ0.2, ha1] }
  have hzΓ : z ∈ nonEig (ouGenLin ha) := fun u hu => by
    apply AgmonScalar.ScalarData.inj hGood u
    rw [AgmonScalar.thermal_op ha u]; change z • (u : _) - ouGenLin ha u = 0; rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) := fun u hu =>
    AgmonScalar.ScalarData.inj (D := DF) hGood u
      (by change z • (u : _) - commonLin ha hν1 hν2 Pr.Vm u = 0; rw [hu, sub_self])
  refine ⟨hzΓ, hzΦ, ?_⟩
  obtain ⟨hΦn, hΓn, -, -, -, -⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2 hPμ0.1 hPμ0.2 HΓ HΦ hGood hzΓ hzΦ
  let Z : ℝ := KZ * Real.log Ps
  let D : ℝ := a ^ 8
  have hZ0 : 0 ≤ Z := by dsimp only [Z, KZ]; positivity
  have hD1 : 1 ≤ D := one_le_pow₀ ha1
  have hD0 : 0 < D := by linarith only [hD1]
  have h2ZD : 2 * Z ≤ D := by
    have hlog_2a : Real.log Ps ≤ 2 * a := by
      have := Real.log_le_log hPs0 hPs_exp; rwa [Real.log_exp] at this
    have ha28 : a ^ 2 ≤ a ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
    have hKZ0 : 0 ≤ KZ := by linarith only [hKZ2000]
    have h1 : KZ * Real.log Ps ≤ KZ * (2 * a) := mul_le_mul_of_nonneg_left hlog_2a hKZ0
    dsimp only [Z, D]; nlinarith only [h1, h100KZ, ha28, ha1000]
  have hDP : 2 * D + |innerC0| ≤ Ps / 4 := by
    have h0 := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
    dsimp only [D]; linarith only [h0, pow_nonneg ha.le 8, abs_nonneg innerC0]
  have hgXi_m : Measurable (gXi Ps innerC0) :=
    (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hPs0 η).continuousAt).measurable
  let wβ := InnerCount.multOp (fun η => (Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps)
    (((Pr.Sr hν0).meas.comp hgXi_m).div_const Ps) (2 * InnerCount.CwDecay) (by positivity) hw_glob
  let qβ := InnerCount.multOp (fun η => Pr.E (gXi Ps innerC0 η) / (ν * Ps ^ 2))
    ((Pr.ME.meas.comp hgXi_m).div_const (ν * Ps ^ 2)) (1 / 2) (by norm_num) hq_glob
  let Gβ : L2R →L[ℂ] L2R := ((Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Γ z)
  let Rβ : L2R →L[ℂ] L2R := ((ν * Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Φ z)
  let Mβ : L2R →L[ℂ] L2R := Gβ * (1 - qβ * Rβ)
  let Min : L2R →L[ℂ] L2R := InnerCount.GRes Ω * (1 - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω)
  have hŠ_eq : conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) = wβ * Mβ * wβ := by
    have h1 := schur_eq_normalized Pr ha hν0 hPs0 (by positivity) hw_glob hq_glob (Γ z) (Φ z)
    dsimp only at h1; simpa only [Mβ, mul_assoc] using h1
  have hSin_eq : innerSin ν Ω = InnerCount.wMult * Min * InnerCount.wMult := by
    unfold innerSin; simp only [Min, mul_assoc]
  have hGβn : ‖Gβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Gβ‖ = Ps ^ 2 * ‖conjU U.symm (Γ z)‖ := by
          dsimp only [Gβ]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
      _ ≤ Ps ^ 2 * ‖Γ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Γ z)) (sq_nonneg Ps)
      _ ≤ Ps ^ 2 * (16 / ‖z‖) := mul_le_mul_of_nonneg_left hΓn (sq_nonneg Ps)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hRβn : ‖Rβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Rβ‖ = ν * Ps ^ 2 * ‖conjU U.symm (Φ z)‖ := by
          dsimp only [Rβ]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ν * Ps ^ 2 * ‖Φ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Φ z)) (by positivity)
      _ ≤ 1 * Ps ^ 2 * (16 / ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hν2 (sq_nonneg Ps)) hΦn (norm_nonneg _) (by positivity)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hΩ_inv : 1 / ‖Ω‖ ≤ M_c * a ^ 12 := by
    rw [div_le_iff₀ hΩ0]
    have h1 : 1 ≤ (1 / c_star) * a ^ 12 * ‖Ω‖ := by
      rw [div_le_iff₀ (by positivity)] at hΩ_lo
      have h2 := mul_le_mul_of_nonneg_left hΩ_lo (show 0 ≤ 1 / c_star by positivity)
      have he : 1 / c_star * c_star = 1 := by field_simp [hcstar.ne']
      linarith only [h2, he, show 1 / c_star * (‖Ω‖ * a ^ 12) = 1 / c_star * a ^ 12 * ‖Ω‖ by ring]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMc_inv (by positivity)) hΩ0.le)
  have hMβn : ‖Mβ‖ ≤ 144 * M_c ^ 2 * a ^ 24 := by
    have hqβn : ‖qβ‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ (by norm_num) _
    have ha12 : 1 ≤ M_c * a ^ 12 := mul_le_mul hMc1 (one_le_pow₀ ha1) zero_le_one hMc0.le |> (by simpa using ·)
    have h1 : ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ 9 * M_c * a ^ 12 := by
      calc ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ ‖(1 : L2R →L[ℂ] L2R)‖ + ‖qβ * Rβ‖ := norm_sub_le _ _
        _ ≤ 1 + ‖qβ‖ * ‖Rβ‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (1 / 2) * (16 / ‖Ω‖) := add_le_add le_rfl (mul_le_mul hqβn hRβn (norm_nonneg _) (by norm_num))
        _ = 1 + 8 * (1 / ‖Ω‖) := by ring
        _ ≤ 9 * M_c * a ^ 12 := by linarith only [hΩ_inv, ha12]
    calc ‖Mβ‖ ≤ ‖Gβ‖ * ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ := norm_mul_le _ _
      _ ≤ (16 * M_c * a ^ 12) * (9 * M_c * a ^ 12) :=
          mul_le_mul (hGβn.trans (by linarith only [hΩ_inv, show 16 / ‖Ω‖ = 16 * (1 / ‖Ω‖) by ring]))
            h1 (norm_nonneg _) (by positivity)
      _ = 144 * M_c ^ 2 * a ^ 24 := by ring
  have hΩre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re := by
    have he : Ω.re = z.re / Ps ^ 2 := by
      dsimp only [Ω]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [he, hΩ_norm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hsector_re]) (sq_nonneg Ps)
  have hMinn : ‖Min‖ ≤ 4 * M_c ^ 2 * a ^ 24 := by
    have hG := GRes_norm_sector hΩ0 hΩre
    have hR := ROmega_norm_sector hν1 hν2 hΩ0 hΩre
    have hq : ‖InnerCount.qMult‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ (by norm_num) _
    have ha12 : 1 ≤ M_c * a ^ 12 := by
      have := mul_le_mul hMc1 (one_le_pow₀ ha1 (n := 12)) zero_le_one hMc0.le; linarith only [this]
    have h1 : ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ ≤ 2 * M_c * a ^ 12 := by
      calc ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖
          ≤ ‖(1 : L2R →L[ℂ] L2R)‖ + ‖InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ := norm_sub_le _ _
        _ ≤ 1 + ‖InnerCount.qMult‖ * ‖InnerCount.ROmega ν⁻¹ Ω‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (1 / 2) * (2 / ‖Ω‖) := add_le_add le_rfl (mul_le_mul hq hR (norm_nonneg _) (by norm_num))
        _ = 1 + 1 / ‖Ω‖ := by ring
        _ ≤ 2 * M_c * a ^ 12 := by linarith only [hΩ_inv, ha12]
    calc ‖Min‖ ≤ ‖InnerCount.GRes Ω‖ * ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ :=
          norm_mul_le _ _
      _ ≤ (2 * M_c * a ^ 12) * (2 * M_c * a ^ 12) :=
          mul_le_mul (hG.trans (by linarith only [hΩ_inv, show 2 / ‖Ω‖ = 2 * (1 / ‖Ω‖) by ring]))
            h1 (norm_nonneg _) (by positivity)
      _ = 4 * M_c ^ 2 * a ^ 24 := by ring
  have hwβn : ‖wβ‖ ≤ 2 * InnerCount.CwDecay := InnerCount.norm_multOp_le _ (by positivity) _
  let J : Set ℝ := Icc (-Z) Z
  have hJm : MeasurableSet J := measurableSet_Icc
  let PJ : L2R →L[ℂ] L2R := indOp J hJm
  let PJc : L2R →L[ℂ] L2R := indOp Jᶜ hJm.compl
  have hsplit_op : ∀ A : L2R →L[ℂ] L2R, A = PJ * A * PJ + PJc * A + PJ * A * PJc := fun A => by
    have h1 : PJ + PJc = 1 := indOp_add_compl hJm
    calc A = 1 * A := (one_mul A).symm
      _ = (PJ + PJc) * A := by rw [← h1]
      _ = PJ * A * 1 + PJc * A := by rw [add_mul, mul_one]
      _ = PJ * A * (PJ + PJc) + PJc * A := by rw [← h1]
      _ = PJ * A * PJ + PJc * A + PJ * A * PJc := by rw [mul_add]; abel
  have hPJc_wβ : ‖PJc * wβ‖ ≤ 1 / Ps ^ 20 ∧ ‖wβ * PJc‖ ≤ 1 / Ps ^ 20 :=
    indOp_mul_eq hJm.compl _ (by positivity) hw_glob (by positivity)
      (fun t ht => hw_tail t (by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)))
  have hPJc_w : ‖PJc * InnerCount.wMult‖ ≤ InnerCount.CwDecay / Ps ^ 20 ∧
      ‖InnerCount.wMult * PJc‖ ≤ InnerCount.CwDecay / Ps ^ 20 :=
    indOp_mul_eq hJm.compl continuous_uVec.measurable zero_le_one _ (by positivity)
      (fun t ht => by
        have hZle : Z ≤ |t| := by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)
        rw [abs_of_nonneg (show 0 ≤ uVec t from Real.sqrt_nonneg _)]
        have h1 := InnerCount.uVec_le_exp_neg_third t
        have hZ60 : 60 * Real.log Ps ≤ Z := by dsimp only [Z]; nlinarith only [hKZ2000, hlogPs100]
        have h2 : Real.exp (-|t| / 3) ≤ 1 / Ps ^ 20 := by
          calc Real.exp (-|t| / 3) ≤ Real.exp (-(20 * Real.log Ps)) :=
                Real.exp_le_exp.mpr (by linarith only [hZle, hZ60])
            _ = (Real.exp (20 * Real.log Ps))⁻¹ := Real.exp_neg _
            _ = ((Real.exp (Real.log Ps)) ^ 20)⁻¹ := by rw [← Real.exp_nat_mul]; norm_cast
            _ = 1 / Ps ^ 20 := by rw [Real.exp_log hPs0, one_div]
        calc uVec t ≤ InnerCount.CwDecay * Real.exp (-|t| / 3) := h1
          _ ≤ InnerCount.CwDecay * (1 / Ps ^ 20) := mul_le_mul_of_nonneg_left h2 hCw0.le
          _ = InnerCount.CwDecay / Ps ^ 20 := by ring)
  have htail_small : 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 ≤ 1 / Ps := by
    have ha24 : a ^ 24 ≤ 3 ^ 24 * Real.log Ps ^ 24 := by
      calc a ^ 24 ≤ (3 * Real.log Ps) ^ 24 := pow_le_pow_left₀ ha.le ha3 24
        _ = 3 ^ 24 * Real.log Ps ^ 24 := by ring
    have hMc23 : M_c ^ 2 ≤ M_c ^ 3 := pow_le_pow_right₀ hMc1 (by norm_num)
    have h1 : 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 ≤ Bpoly := by
      have h0 : 1000 * M_c ^ 3 * InnerCount.CwDecay ^ 2 ≤ Bpoly :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have : 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 ≤ 1000 * M_c ^ 3 * InnerCount.CwDecay ^ 2 := by
        nlinarith only [hMc23, sq_nonneg InnerCount.CwDecay]
      exact this.trans h0
    have h2 : 3 ^ 24 ≤ Ps ^ 2 := by
      have h312 : (3 : ℝ) ^ 12 ≤ Real.exp (Real.log Ps / 2) := by
        have h2a : 2 * Real.log c312 + 10 ≤ Real.log Ps :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hlogPs_ge
        have hc312_pos : 0 < c312 := by dsimp only [c312]; positivity
        calc (3 : ℝ) ^ 12 ≤ c312 := by dsimp only [c312]; linarith
          _ = Real.exp (Real.log c312) := (Real.exp_log hc312_pos).symm
          _ ≤ Real.exp (Real.log Ps / 2) :=
              Real.exp_le_exp.mpr (by rw [le_div_iff₀ two_pos]; linarith only [h2a])
      have h324 : (3 ^ 12 : ℝ) ^ 2 ≤ Ps := by
        calc (3 ^ 12 : ℝ) ^ 2 ≤ Real.exp (Real.log Ps / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h312 2
          _ = Real.exp (Real.log Ps) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ = Ps := Real.exp_log hPs0
      have hPs_le : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      linarith only [h324, hPs_le, show (3 ^ 12 : ℝ) ^ 2 = 3 ^ 24 by norm_num]
    have hnum : 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 ≤ Ps ^ 3 := by
      calc 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24
          ≤ (Bpoly * Real.log Ps ^ 24) * 3 ^ 24 := by
            have h4 : 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 ≤
                (1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * Real.log Ps ^ 24) * 3 ^ 24 := by
              calc _ ≤ 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * (3 ^ 24 * Real.log Ps ^ 24) :=
                    mul_le_mul_of_nonneg_left ha24 (by positivity)
                _ = _ := by ring
            exact h4.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
        _ ≤ (Bpoly * Real.log Ps ^ 40) * Ps ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlogPs_mono 24 (by norm_num)) hBp0) h2 (by positivity) (by positivity)
        _ ≤ Ps * Ps ^ 2 := mul_le_mul_of_nonneg_right hB_pow_le_Ps (sq_nonneg Ps)
        _ = Ps ^ 3 := by ring
    rw [div_le_div_iff₀ (by positivity) hPs0]
    have hPs16 : Ps ^ 4 ≤ Ps ^ 20 := pow_le_pow_right₀ hPs1 (by norm_num)
    calc 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 * Ps ≤ Ps ^ 3 * Ps :=
          mul_le_mul_of_nonneg_right hnum hPs0.le
      _ = Ps ^ 4 := by ring
      _ ≤ 1 * Ps ^ 20 := by linarith only [hPs16]
  have hTail_Š : ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJ * (wβ * Mβ * wβ) * PJc‖ ≤ 1 / Ps := by
    have h1 : ‖PJc * (wβ * Mβ * wβ)‖ ≤ 288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
      rw [show PJc * (wβ * Mβ * wβ) = (PJc * wβ) * Mβ * wβ by simp only [mul_assoc]]
      calc ‖(PJc * wβ) * Mβ * wβ‖ ≤ ‖PJc * wβ‖ * ‖Mβ‖ * ‖wβ‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1 / Ps ^ 20) * (144 * M_c ^ 2 * a ^ 24) * (2 * InnerCount.CwDecay) :=
            mul_le_mul (mul_le_mul hPJc_wβ.1 hMβn (norm_nonneg _) (by positivity)) hwβn
              (norm_nonneg _) (by positivity)
        _ = 288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by ring
    have h2 : ‖PJ * (wβ * Mβ * wβ) * PJc‖ ≤ 288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
      rw [show PJ * (wβ * Mβ * wβ) * PJc = PJ * wβ * Mβ * (wβ * PJc) by simp only [mul_assoc]]
      calc ‖PJ * wβ * Mβ * (wβ * PJc)‖
          ≤ ‖PJ‖ * ‖wβ‖ * ‖Mβ‖ * ‖wβ * PJc‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (2 * InnerCount.CwDecay) * (144 * M_c ^ 2 * a ^ 24) * (1 / Ps ^ 20) := by
            have hP1 : ‖PJ‖ ≤ 1 := norm_indOp_le hJm
            refine mul_le_mul ?_ hPJc_wβ.2 (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hMβn (norm_nonneg _) (by positivity)
            exact mul_le_mul hP1 hwβn (norm_nonneg _) zero_le_one
        _ = 288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by ring
    have hCw1 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
    have hCw2 : InnerCount.CwDecay ≤ InnerCount.CwDecay ^ 2 := by nlinarith only [hCw1]
    calc ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJ * (wβ * Mβ * wβ) * PJc‖
        ≤ 576 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
          linarith only [h1, h2,
            show 288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 +
              288 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 =
              576 * M_c ^ 2 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 by ring]
      _ ≤ 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
          gcongr; nlinarith only [hCw2, hCw0, sq_nonneg M_c]
      _ ≤ 1 / Ps := htail_small
  have hTail_Sin : ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ +
      ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ ≤ 1 / Ps := by
    have hwn2 : ‖InnerCount.wMult‖ ≤ 2 * InnerCount.CwDecay := by
      have h1 : ‖InnerCount.wMult‖ ≤ 1 := InnerCount.norm_multOp_le _ zero_le_one _
      have h2 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
      linarith only [h1, h2]
    have h1 : ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ ≤
        8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
      rw [show PJc * (InnerCount.wMult * Min * InnerCount.wMult) =
          (PJc * InnerCount.wMult) * Min * InnerCount.wMult by simp only [mul_assoc]]
      calc ‖(PJc * InnerCount.wMult) * Min * InnerCount.wMult‖
          ≤ ‖PJc * InnerCount.wMult‖ * ‖Min‖ * ‖InnerCount.wMult‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (InnerCount.CwDecay / Ps ^ 20) * (4 * M_c ^ 2 * a ^ 24) * (2 * InnerCount.CwDecay) :=
            mul_le_mul (mul_le_mul hPJc_w.1 hMinn (norm_nonneg _) (by positivity)) hwn2
              (norm_nonneg _) (by positivity)
        _ = 8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by ring
    have h2 : ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ ≤
        8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
      rw [show PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc =
          PJ * InnerCount.wMult * Min * (InnerCount.wMult * PJc) by simp only [mul_assoc]]
      calc ‖PJ * InnerCount.wMult * Min * (InnerCount.wMult * PJc)‖
          ≤ ‖PJ‖ * ‖InnerCount.wMult‖ * ‖Min‖ * ‖InnerCount.wMult * PJc‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (2 * InnerCount.CwDecay) * (4 * M_c ^ 2 * a ^ 24) * (InnerCount.CwDecay / Ps ^ 20) := by
            have hP1 : ‖PJ‖ ≤ 1 := norm_indOp_le hJm
            refine mul_le_mul ?_ hPJc_w.2 (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hMinn (norm_nonneg _) (by positivity)
            exact mul_le_mul hP1 hwn2 (norm_nonneg _) zero_le_one
        _ = 8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by ring
    calc _ ≤ 16 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
          linarith only [h1, h2,
            show 8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 +
              8 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 =
              16 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 by ring]
      _ ≤ 1000 * M_c ^ 2 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by gcongr; norm_num
      _ ≤ 1 / Ps := htail_small
  -- Main localized block `‖PJ * (Š_z - S_in(Ω)) * PJ‖`
  have hMain : ‖PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ‖ ≤
      4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps := by
    have hχ := smoothCut_props hD0
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    let χM : L2R →L[ℂ] L2R := InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb
    have hPJ_χ : PJ * χM = PJ := indOp_comp_smoothCut hD0 (by linarith only [h2ZD, hZ0])
    let wβJ : L2R →L[ℂ] L2R := PJ * wβ
    let wJ : L2R →L[ℂ] L2R := PJ * InnerCount.wMult
    have hwβ_comm : wβ * PJ = wβJ := (indOp_comm_multOp hJm _ _ _).symm
    have hw_comm : InnerCount.wMult * PJ = wJ := (indOp_comm_multOp hJm _ _ _).symm
    have hdw : ‖wβJ - wJ‖ ≤ 3 * InnerCount.CwDecay * C * a ^ 6 / Ps :=
      indOp_mul_sub_multOp hJm _ continuous_uVec.measurable _ zero_le_one hw_glob _ (by positivity)
        (fun t ht => hw_win t (abs_le.mpr ht))
    have hwβJ_n : ‖wβJ‖ ≤ 2 * InnerCount.CwDecay := norm_indOp_mul_le hJm _ _ _
    have hwJ_n : ‖wJ‖ ≤ 2 * InnerCount.CwDecay := by
      have h1 : ‖wJ‖ ≤ 1 := norm_indOp_mul_le hJm _ zero_le_one _
      have h2 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
      linarith only [h1, h2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hact : (PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ) h =
        wβJ (Mβ (wβJ h) - χM (Min (wβJ h))) +
          (wβJ - wJ) (Min (wβJ h)) + wJ (Min ((wβJ - wJ) h)) := by
      have hχ_act : wβJ (χM (Min (wβJ h))) = wβJ (Min (wβJ h)) := by
        have hcomm : wβJ * χM = wβJ := by
          calc wβJ * χM = (wβ * PJ) * χM := by rw [hwβ_comm]
            _ = wβ * (PJ * χM) := by rw [mul_assoc]
            _ = wβ * PJ := by rw [hPJ_χ]
            _ = wβJ := hwβ_comm
        exact congrArg (fun T : L2R →L[ℂ] L2R => T (Min (wβJ h))) hcomm
      have h1 : (PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ) h =
          wβJ (Mβ (wβJ h)) - wJ (Min (wJ h)) := by
        have heq1 : PJ * (wβ * Mβ * wβ) * PJ = wβJ * Mβ * wβJ := by
          calc PJ * (wβ * Mβ * wβ) * PJ = (PJ * wβ) * Mβ * (wβ * PJ) := by noncomm_ring
            _ = wβJ * Mβ * wβJ := by rw [hwβ_comm]
        have heq2 : PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJ = wJ * Min * wJ := by
          calc PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJ =
                (PJ * InnerCount.wMult) * Min * (InnerCount.wMult * PJ) := by noncomm_ring
            _ = wJ * Min * wJ := by rw [hw_comm]
        have heq : PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ =
            wβJ * Mβ * wβJ - wJ * Min * wJ := by rw [mul_sub, sub_mul, heq1, heq2]
        rw [heq]; rfl
      rw [h1, map_sub, hχ_act, sub_apply, sub_apply, map_sub, map_sub]; abel
    rw [hact]
    let g : L2R := wβJ h
    have hgsupp : ∀ᵐ t ∂volume, t ∉ Icc (-Z) Z → (g : ℝ → ℂ) t = 0 := indOp_supp hJm (wβ h)
    have hεc0 : 0 ≤ Cε * a ^ 8 / Ps := by positivity
    have hloc_g := local_bracket_approx Pr ha hν1 hν2 hPs0 hZ0 hD1 h2ZD hDP hεc0
      HΓ HΦ hzΓ hzΦ hΓn hΦn hz0 (by linarith only [hsector_re]) hq_glob hloc g hgsupp
    dsimp only at hloc_g
    let κ : ℝ := Real.sqrt ‖Ω‖
    let Efac : ℝ := Real.exp (κ / 8)
    let tail : ℝ := Real.exp (κ / 8 - (1 / 20 : ℝ) * κ * D)
    have hκ_lo : Real.sqrt c_star / a ^ 6 ≤ κ := by
      have hsq : (Real.sqrt c_star / a ^ 6) ^ 2 ≤ ‖Ω‖ := by
        rw [div_pow, Real.sq_sqrt hcstar.le, show (a ^ 6) ^ 2 = a ^ 12 by ring]; exact hΩ_lo
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt c_star / a ^ 6)]
      exact Real.sqrt_le_sqrt hsq
    have hκ_hi : κ ≤ Real.sqrt Cstar := Real.sqrt_le_sqrt hΩ_hi
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ_lo
    have hκ_inv : 1 / κ ≤ M_c * a ^ 6 := by
      have h1 : 1 / κ ≤ (1 / Real.sqrt c_star) * a ^ 6 := by
        rw [div_le_iff₀ hκ0]
        have h2 := mul_le_mul_of_nonneg_left hκ_lo (show 0 ≤ (1 / Real.sqrt c_star) * a ^ 6 by positivity)
        have he : (1 / Real.sqrt c_star) * a ^ 6 * (Real.sqrt c_star / a ^ 6) = 1 := by
          field_simp [hsc_pos.ne', (pow_pos ha 6).ne']
        linarith only [h2, he]
      exact h1.trans (mul_le_mul_of_nonneg_right hMc_sq (by positivity))
    have hEfac_le : Efac ≤ Emax := Real.exp_le_exp.mpr (by linarith only [hκ_hi])
    have htail_le : a ^ 24 * tail ≤ Emax / Ps := by
      have hκD : Real.sqrt c_star * a ^ 2 ≤ κ * D := by
        have h1 : (Real.sqrt c_star / a ^ 6) * a ^ 8 ≤ κ * D :=
          mul_le_mul_of_nonneg_right hκ_lo (by positivity)
        have h2 : (Real.sqrt c_star / a ^ 6) * a ^ 8 = Real.sqrt c_star * a ^ 2 := by
          field_simp [(pow_pos ha 6).ne']
        linarith only [h1, h2]
      have ht1 : tail ≤ Emax * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2)) := by
        calc tail = Real.exp (κ / 8) * Real.exp (-((1 / 20 : ℝ) * (κ * D))) := by
              dsimp only [tail]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Emax * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2)) :=
              mul_le_mul hEfac_le (Real.exp_le_exp.mpr (by linarith only [hκD]))
                (Real.exp_pos _).le (by positivity)
      calc a ^ 24 * tail ≤ Emax * (a ^ 24 * Real.exp (-(Real.sqrt c_star / 20 * a ^ 2))) := by
            have := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ha.le 24); linarith only [this]
        _ ≤ Emax * (1 / Ps) :=
            mul_le_mul_of_nonneg_left (upperbridge_superexp_tail hcstar ha1000 ha_c hPs0 hPs_exp) (by positivity)
        _ = Emax / Ps := by ring
    have hMc12 : M_c ≤ M_c ^ 2 := by nlinarith only [hMc1]
    have hMc23 : M_c ^ 2 ≤ M_c ^ 3 := pow_le_pow_right₀ hMc1 (by norm_num)
    have hMc13 : M_c ≤ M_c ^ 3 := hMc12.trans hMc23
    have hcoef_le :
        16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac +
              (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
          64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
          16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
              (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) ≤
        M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps := by
      have ha6_12 : a ^ 6 ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha12_44 : a ^ 12 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha18_24 : a ^ 18 ≤ a ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha32_44 : a ^ 32 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have hΩ2 : 1 / ‖Ω‖ ^ 2 ≤ M_c ^ 2 * a ^ 24 := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 2
        rwa [div_pow, one_pow, mul_pow, show (a ^ 12) ^ 2 = a ^ 24 by ring] at this
      have hΩ3 : 1 / ‖Ω‖ ^ 3 ≤ M_c ^ 3 * a ^ 36 := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 3
        rwa [div_pow, one_pow, mul_pow, show (a ^ 12) ^ 3 = a ^ 36 by ring] at this
      have hΩκ : 1 / (‖Ω‖ * κ) ≤ M_c ^ 2 * a ^ 18 := by
        calc 1 / (‖Ω‖ * κ) = (1 / ‖Ω‖) * (1 / κ) := by ring
          _ ≤ (M_c * a ^ 12) * (M_c * a ^ 6) := mul_le_mul hΩ_inv hκ_inv (by positivity) (by positivity)
          _ = M_c ^ 2 * a ^ 18 := by ring
      have hε_small : Cε * a ^ 8 / Ps ≤ Cε := by
        have h1 : a ^ 8 ≤ Ps := by
          have := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
          linarith only [this, pow_nonneg ha.le 8, abs_nonneg innerC0]
        rw [div_le_iff₀ hPs0]; nlinarith only [h1, hC0, show (0 : ℝ) < Cε by positivity]
      have ht_bd44 : a ^ 36 * tail ≤ Emax * a ^ 44 / Ps := by
        calc a ^ 36 * tail = a ^ 12 * (a ^ 24 * tail) := by ring
          _ ≤ a ^ 12 * (Emax / Ps) := mul_le_mul_of_nonneg_left htail_le (by positivity)
          _ ≤ a ^ 44 * (Emax / Ps) := mul_le_mul_of_nonneg_right ha12_44 (by positivity)
          _ = Emax * a ^ 44 / Ps := by ring
      have ht_cε : Cε * (a ^ 36 * tail) ≤ Cε * Emax * a ^ 44 / Ps := by
        calc Cε * (a ^ 36 * tail) ≤ Cε * (Emax * a ^ 44 / Ps) := mul_le_mul_of_nonneg_left ht_bd44 (by positivity)
          _ = Cε * Emax * a ^ 44 / Ps := by ring
      have hP1 : 16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac) ≤
          64 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 64 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 2) * Efac := by ring
          _ ≤ 64 * (Cε * a ^ 8 / Ps) * (M_c ^ 2 * a ^ 24) * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 64 * M_c ^ 2 * Cε * Emax * a ^ 32 / Ps := by ring
          _ ≤ 64 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by gcongr
      have hP2 : 16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail) ≤ 1216 * M_c ^ 3 * Emax * a ^ 44 / Ps := by
        have h1 : 60 / ‖Ω‖ + 16 / κ ≤ 76 * M_c * a ^ 12 := by
          calc 60 / ‖Ω‖ + 16 / κ = 60 * (1 / ‖Ω‖) + 16 * (1 / κ) := by ring
            _ ≤ 60 * (M_c * a ^ 12) + 16 * (M_c * a ^ 6) := by gcongr
            _ ≤ 76 * M_c * a ^ 12 := by nlinarith only [ha6_12, hMc0]
        calc 16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail)
            = 16 * (1 / ‖Ω‖) * (60 / ‖Ω‖ + 16 / κ) * tail := by ring
          _ ≤ (16 * (M_c * a ^ 12)) * (76 * M_c * a ^ 12) * tail :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hΩ_inv]) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 1216 * M_c ^ 2 * (a ^ 24 * tail) := by ring
          _ ≤ 1216 * M_c ^ 3 * (Emax / Ps) :=
              mul_le_mul (by linarith only [hMc23]) htail_le (by positivity) (by positivity)
          _ ≤ 1216 * M_c ^ 3 * (Emax * a ^ 44 / Ps) := by
              have h1 : Emax / Ps ≤ Emax * a ^ 44 / Ps := by
                have ha44 : (1 : ℝ) ≤ a ^ 44 := one_le_pow₀ ha1
                exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by dsimp only [Emax]; positivity) ha44) hPs0.le
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1216 * M_c ^ 3 * Emax * a ^ 44 / Ps := by ring
      have hP3 : 8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac)) ≤
          1536 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by
        have h1 : 8 / ‖Ω‖ + 4 / κ ≤ 12 * M_c * a ^ 12 := by
          calc 8 / ‖Ω‖ + 4 / κ = 8 * (1 / ‖Ω‖) + 4 * (1 / κ) := by ring
            _ ≤ 8 * (M_c * a ^ 12) + 4 * (M_c * a ^ 6) := by gcongr
            _ ≤ 12 * M_c * a ^ 12 := by nlinarith only [ha6_12, hMc0]
        calc _ = 128 * (1 / ‖Ω‖ ^ 2) * (Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac := by ring
          _ ≤ 128 * (M_c ^ 2 * a ^ 24) * (Cε * a ^ 8 / Ps) * (12 * M_c * a ^ 12) * Emax := by
              refine mul_le_mul ?_ hEfac_le (by positivity) (by positivity)
              refine mul_le_mul ?_ h1 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ2 (by norm_num)) (by positivity)
          _ = 1536 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by ring
      have hP4 : 8 / ‖Ω‖ * (16 / ‖Ω‖ * ((60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) ≤
          M_c ^ 3 * (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps := by
        have h1 : 60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ ≤ (76 + 8 * Cε) * M_c * a ^ 12 := by
          calc _ = 60 * (1 / ‖Ω‖) + 8 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖) + 16 * (1 / κ) := by ring
            _ ≤ 60 * (M_c * a ^ 12) + 8 * Cε * (M_c * a ^ 12) + 16 * (M_c * a ^ 6) := by
                refine add_le_add (add_le_add (by linarith only [hΩ_inv]) ?_) (by linarith only [hκ_inv])
                exact mul_le_mul (by linarith only [hε_small]) hΩ_inv (by positivity) (by positivity)
            _ ≤ (76 + 8 * Cε) * M_c * a ^ 12 := by nlinarith only [ha6_12, hMc0]
        calc _ = 128 * (1 / ‖Ω‖ ^ 2) * (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail := by ring
          _ ≤ 128 * (M_c ^ 2 * a ^ 24) * ((76 + 8 * Cε) * M_c * a ^ 12) * tail :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by norm_num)) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = M_c ^ 3 * (1024 * (Cε * (a ^ 36 * tail)) + 9728 * (a ^ 36 * tail)) := by ring
          _ ≤ M_c ^ 3 * (1024 * (Cε * Emax * a ^ 44 / Ps) + 9728 * (Emax * a ^ 44 / Ps)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left ht_cε (by norm_num))
                  (mul_le_mul_of_nonneg_left ht_bd44 (by norm_num))) (by positivity)
          _ = M_c ^ 3 * (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps := by ring
      have hP5 : 64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac ≤ 64 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 64 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 2) * Efac := by ring
          _ ≤ 64 * (Cε * a ^ 8 / Ps) * (M_c ^ 2 * a ^ 24) * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 64 * M_c ^ 2 * Cε * Emax * a ^ 32 / Ps := by ring
          _ ≤ 64 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by gcongr
      have hP6 : 16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac) ≤
          128 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 128 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 3) * Efac := by ring
          _ ≤ 128 * (Cε * a ^ 8 / Ps) * (M_c ^ 3 * a ^ 36) * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ3 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 128 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by ring
      have hP7 : 16 / ‖Ω‖ * ((120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) ≤
          2432 * M_c ^ 3 * Emax * a ^ 44 / Ps := by
        have h1 : 120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ) ≤ 152 * M_c ^ 2 * a ^ 24 := by
          calc _ = 120 * (1 / ‖Ω‖ ^ 2) + 32 * (1 / (‖Ω‖ * κ)) := by ring
            _ ≤ 120 * (M_c ^ 2 * a ^ 24) + 32 * (M_c ^ 2 * a ^ 18) := by gcongr
            _ ≤ 152 * M_c ^ 2 * a ^ 24 := by nlinarith only [ha18_24, sq_nonneg M_c]
        calc _ = 16 * (1 / ‖Ω‖) * (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail := by ring
          _ ≤ 16 * (M_c * a ^ 12) * (152 * M_c ^ 2 * a ^ 24) * tail :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith only [hΩ_inv]) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 2432 * M_c ^ 3 * (a ^ 36 * tail) := by ring
          _ ≤ 2432 * M_c ^ 3 * (Emax * a ^ 44 / Ps) := mul_le_mul_of_nonneg_left ht_bd44 (by positivity)
          _ = 2432 * M_c ^ 3 * Emax * a ^ 44 / Ps := by ring
      have hsum_eq :
          16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) +
            8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac +
                (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
            64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
            16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
                (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) =
          16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac) +
          16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac)) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
          64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
          16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac) +
          16 / ‖Ω‖ * ((120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) := by simp only [mul_add, add_assoc]
      rw [hsum_eq]
      have hnn1 : 0 ≤ M_c ^ 3 * Cε * Emax * a ^ 44 / Ps := by positivity
      have hnn2 : 0 ≤ M_c ^ 3 * Emax * a ^ 44 / Ps := by positivity
      linarith only [hP1, hP2, hP3, hP4, hP5, hP6, hP7, hnn1, hnn2,
        show 64 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps = 64 * (M_c ^ 3 * Cε * Emax * a ^ 44 / Ps) by ring,
        show 1216 * M_c ^ 3 * Emax * a ^ 44 / Ps = 1216 * (M_c ^ 3 * Emax * a ^ 44 / Ps) by ring,
        show 1536 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps = 1536 * (M_c ^ 3 * Cε * Emax * a ^ 44 / Ps) by ring,
        show M_c ^ 3 * (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps =
          1024 * (M_c ^ 3 * Cε * Emax * a ^ 44 / Ps) + 9728 * (M_c ^ 3 * Emax * a ^ 44 / Ps) by ring,
        show 128 * M_c ^ 3 * Cε * Emax * a ^ 44 / Ps = 128 * (M_c ^ 3 * Cε * Emax * a ^ 44 / Ps) by ring,
        show 2432 * M_c ^ 3 * Emax * a ^ 44 / Ps = 2432 * (M_c ^ 3 * Emax * a ^ 44 / Ps) by ring,
        show M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps =
          12000 * (M_c ^ 3 * Cε * Emax * a ^ 44 / Ps) + 20000 * (M_c ^ 3 * Emax * a ^ 44 / Ps) by ring]
    have hT1 : ‖wβJ (Mβ g - χM (Min g))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ := by
      have hg_n : ‖g‖ ≤ 2 * InnerCount.CwDecay * ‖h‖ :=
        (wβJ.le_opNorm h).trans (mul_le_mul_of_nonneg_right hwβJ_n (norm_nonneg h))
      have hloc_g' : ‖Mβ g - χM (Min g)‖ ≤
          M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖g‖ := by
        have h1 : Mβ g = Gβ (g - qβ (Rβ g)) := rfl
        have h2 : Min g = InnerCount.GRes Ω (g - InnerCount.qMult (InnerCount.ROmega ν⁻¹ Ω g)) := rfl
        rw [h1, h2]
        exact hloc_g.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg g))
      calc ‖wβJ (Mβ g - χM (Min g))‖
          ≤ ‖wβJ‖ * ‖Mβ g - χM (Min g)‖ := wβJ.le_opNorm _
        _ ≤ (2 * InnerCount.CwDecay) * (M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps *
              (2 * InnerCount.CwDecay * ‖h‖)) :=
            mul_le_mul hwβJ_n (hloc_g'.trans (mul_le_mul_of_nonneg_left hg_n (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ := by
            ring
    have ha30_44 : a ^ 30 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
    have hT2 : ‖(wβJ - wJ) (Min (wβJ h))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
      have h1 : ‖(wβJ - wJ) (Min (wβJ h))‖ ≤ ‖wβJ - wJ‖ * ‖Min‖ * ‖wβJ‖ * ‖h‖ := by
        calc _ ≤ ‖wβJ - wJ‖ * ‖Min (wβJ h)‖ := (wβJ - wJ).le_opNorm _
          _ ≤ ‖wβJ - wJ‖ * (‖Min‖ * ‖wβJ h‖) := mul_le_mul_of_nonneg_left (Min.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖wβJ - wJ‖ * (‖Min‖ * (‖wβJ‖ * ‖h‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wβJ.le_opNorm h) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      calc ‖(wβJ - wJ) (Min (wβJ h))‖
          ≤ (3 * InnerCount.CwDecay * C * a ^ 6 / Ps) * (4 * M_c ^ 2 * a ^ 24) * (2 * InnerCount.CwDecay) * ‖h‖ :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hdw hMinn (norm_nonneg _) (by positivity)) hwβJ_n (norm_nonneg _) (by positivity))
              (norm_nonneg h))
        _ = 4 * InnerCount.CwDecay ^ 2 * M_c ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ := by ring
        _ ≤ 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
            have h624 : (6 : ℝ) ≤ 24 := by norm_num
            gcongr
    have hT3 : ‖wJ (Min ((wβJ - wJ) h))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
      have h1 : ‖wJ (Min ((wβJ - wJ) h))‖ ≤ ‖wJ‖ * ‖Min‖ * ‖wβJ - wJ‖ * ‖h‖ := by
        calc _ ≤ ‖wJ‖ * ‖Min ((wβJ - wJ) h)‖ := wJ.le_opNorm _
          _ ≤ ‖wJ‖ * (‖Min‖ * ‖(wβJ - wJ) h‖) := mul_le_mul_of_nonneg_left (Min.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖wJ‖ * (‖Min‖ * (‖wβJ - wJ‖ * ‖h‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((wβJ - wJ).le_opNorm h) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      calc ‖wJ (Min ((wβJ - wJ) h))‖
          ≤ (2 * InnerCount.CwDecay) * (4 * M_c ^ 2 * a ^ 24) * (3 * InnerCount.CwDecay * C * a ^ 6 / Ps) * ‖h‖ :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hwJ_n hMinn (norm_nonneg _) (by positivity)) hdw (norm_nonneg _) (by positivity))
              (norm_nonneg h))
        _ = 4 * InnerCount.CwDecay ^ 2 * M_c ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ := by ring
        _ ≤ 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
            have h624 : (6 : ℝ) ≤ 24 := by norm_num
            gcongr
    calc ‖wβJ (Mβ g - χM (Min g)) + (wβJ - wJ) (Min g) + wJ (Min ((wβJ - wJ) h))‖
        ≤ ‖wβJ (Mβ g - χM (Min g))‖ + ‖(wβJ - wJ) (Min g)‖ + ‖wJ (Min ((wβJ - wJ) h))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ +
          4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ +
          4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (24 * C) * a ^ 44 / Ps * ‖h‖ :=
          add_le_add (add_le_add hT1 hT2) hT3
      _ = 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps * ‖h‖ := by
          ring
  rw [hŠ_eq, hSin_eq]
  let A : L2R →L[ℂ] L2R := wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult
  change ‖A‖ ≤ _
  rw [hsplit_op A]
  have h1 : ‖PJc * A‖ ≤ ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ := by
    dsimp only [A]; rw [mul_sub]; exact norm_sub_le _ _
  have h2 : ‖PJ * A * PJc‖ ≤ ‖PJ * (wβ * Mβ * wβ) * PJc‖ +
      ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ := by
    dsimp only [A]; rw [mul_sub, sub_mul]; exact norm_sub_le _ _
  have h3 : ‖PJ * A * PJ + PJc * A + PJ * A * PJc‖ ≤ ‖PJ * A * PJ‖ + ‖PJc * A‖ + ‖PJ * A * PJc‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h4 : 2 / Ps ≤ 4 * a ^ 44 / Ps :=
    div_le_div_of_nonneg_right (by linarith only [one_le_pow₀ ha1 (n := 44)]) hPs0.le
  have h5 : 4 * InnerCount.CwDecay ^ 2 * M_c ^ 3 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps +
      4 * a ^ 44 / Ps ≤ CN * a ^ 44 / Ps := by
    rw [← add_div, div_le_div_iff_of_pos_right hPs0, hCN_def]
    have hnn : 0 ≤ InnerCount.CwDecay ^ 2 * M_c ^ 3 * a ^ 44 := by positivity
    nlinarith only [hnn]
  linarith only [h3, h1, h2, hMain, hTail_Š, hTail_Sin, h4, h5, show 1 / Ps + 1 / Ps = 2 / Ps by ring]

end UpperBridgeComparison

/-! ### Section 2: Lemma `upperbridgev4:inverse` (coupled inverse on a fixed cone) -/

section UpperBridgeInverse

/-- Sector specialization of `SpecChain.fast_ordinary_resolvent_wide` requiring only
`-(11 / 20) * ‖z‖ ≤ z.re` and `10 * a ≤ ‖z‖` (no strip restriction). -/
theorem fast_ordinary_resolvent_sector (Pr : CoupledProfile) {a ν s : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R)
    (hs : ‖((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ s)
    {z : ℂ} (hsec : -(11 / 20 * ‖z‖) ≤ z.re) (h10a : 10 * a ≤ ‖z‖)
    (huS : IsUnit (1 - schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) :
    have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) ∧
    z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
    ‖R z‖ ≤ 176 / ‖z‖ +
      11520 * s ^ 2 * ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ / ‖z‖ ^ 2 := by
  intro hν0
  have hzpos : 0 < ‖z‖ := by linarith only [h10a, ha]
  have hGood : (AgmonScalar.thermalData ha).Good z := ⟨hsec, h10a⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let DF : AgmonScalar.ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := by linarith only [hμ1, ha1] }
  have hzΓ : z ∈ nonEig (ouGenLin ha) := fun u hu => by
    apply AgmonScalar.ScalarData.inj hGood u
    rw [AgmonScalar.thermal_op ha u]; change z • (u : _) - ouGenLin ha u = 0; rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) := fun u hu =>
    AgmonScalar.ScalarData.inj (D := DF) hGood u
      (by change z • (u : _) - commonLin ha hν1 hν2 Pr.Vm u = 0; rw [hu, sub_self])
  have hzL := sector_coupled_nonEig Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ huS
  refine ⟨hzΓ, hzΦ, hzL, ?_⟩
  obtain ⟨hΦn, hΓn, -, -, -, -⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2 hμ0 hμ1 HΓ HΦ hGood hzΓ hzΦ
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by linarith only [hμ1, ha1, h10a]
  have hAK : ∀ x, ‖Γ z (x - Pr.ME.op (Φ z x))‖ ≤ 56 / ‖z‖ * ‖x‖ := fun x => by
    rw [frameOp_eq_kOp Pr ha hν1 hν2 HΓ HΦ hGood hzΓ hzΦ hμ0 hμz x]
    have hB := SectorFrame.norm_frameOp_apply_le ha hGood hν1 hν2 hμ0 hμz (Φ z x)
    have hΦx : ‖Φ z x‖ ≤ 16 / ‖z‖ * ‖x‖ :=
      ((Φ z).le_opNorm x).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg x))
    calc ‖AgmonScalar.frameOp ha z hGood.ne_zero ν Pr.μ (Φ z x)‖ ≤ 7 / 2 * ‖Φ z x‖ := hB
      _ ≤ 7 / 2 * (16 / ‖z‖ * ‖x‖) := mul_le_mul_of_nonneg_left hΦx (by norm_num)
      _ = 56 / ‖z‖ * ‖x‖ := by ring
  have hReq := coupled_eq_elimSol Pr ha hν1 hν2 hν0 HΓ HΦ HR hzΓ hzΦ hzL huS
  rw [hReq]
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have hb := elim_bound (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)
    (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    hΦn hΓn (by positivity) hAK hs le_rfl hν1 hν2 g
  refine hb.trans (le_of_eq ?_)
  field_simp; ring

/-- Uniform inverse norm bound for `1 - innerSin ν` on any compact subset of `slitPlane` where it
is pointwise invertible. -/
private lemma innerSin_inv_bound_on_compact {ν : ℝ} (hν0 : 0 < ν) {Kc : Set ℂ}
    (hKc : IsCompact Kc) (hKc_slit : Kc ⊆ slitPlane)
    (hKc_unit : ∀ Ω ∈ Kc, IsUnit ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)) :
    ∃ M_K : ℝ, 1 ≤ M_K ∧ ∀ Ω ∈ Kc, ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖ ≤ M_K := by
  have hcont_A : ContinuousOn (fun Ω => (1 : L2R →L[ℂ] L2R) - innerSin ν Ω) Kc :=
    continuousOn_const.sub ((continuousOn_innerSin hν0).mono hKc_slit)
  have hcont_inv : ContinuousOn (fun Ω => ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖) Kc := by
    refine ContinuousOn.norm (fun Ω hΩ => ?_)
    have h1 := hcont_A Ω hΩ
    obtain ⟨U0, hU0⟩ := hKc_unit Ω hΩ
    have hinv_cont : ContinuousAt Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let M : ℝ := max ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ 1
      have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨min (1 / (2 * M)) (ε / (2 * M ^ 2)), lt_min (by positivity) (by positivity), fun T hT => ?_⟩
      rw [dist_eq_norm] at hT ⊢
      let E : L2R →L[ℂ] L2R := (U0 : L2R →L[ℂ] L2R) - T
      have hEn : ‖E‖ < min (1 / (2 * M)) (ε / (2 * M ^ 2)) := by
        simpa only [E, hU0, norm_sub_rev] using hT
      have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
        rw [sub_zero]
        calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
          _ < (1 / (2 * M)) * M := by
              have h1' : ‖E‖ < 1 / (2 * M) := lt_of_lt_of_le hEn (min_le_left _ _)
              have h2' : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M := le_max_left _ _
              rcases eq_or_lt_of_le (norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)) with h0 | hpos
              · rw [← h0, mul_zero]; positivity
              · exact (mul_lt_mul_of_pos_right h1' hpos).trans_le
                  (mul_le_mul_of_nonneg_left h2' (by positivity))
          _ = 1 / 2 := by field_simp
      obtain ⟨huT, hinvT⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
      have hTeq : (U0 : L2R →L[ℂ] L2R) - (E - 0) = T := by simp only [E, sub_zero, sub_sub_cancel]
      rw [hTeq] at huT hinvT
      have hinvT_le : ‖Ring.inverse T‖ ≤ 2 * M := by
        refine hinvT.trans ?_
        have h1' : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have h2' : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M := le_max_left _ _
        nlinarith only [h1', h2', norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]
      have hres_id : Ring.inverse T - Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) =
          Ring.inverse T * (((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T) *
            Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) := by
        obtain ⟨UT, hUT⟩ := huT
        rw [← hUT, ← hU0, Ring.inverse_unit, Ring.inverse_unit]
        calc (↑UT⁻¹ : L2R →L[ℂ] L2R) - ↑U0⁻¹
            = ↑UT⁻¹ * (↑U0 * ↑U0⁻¹) - (↑UT⁻¹ * ↑UT) * ↑U0⁻¹ := by simp
          _ = ↑UT⁻¹ * (↑U0 - ↑UT) * ↑U0⁻¹ := by simp only [mul_sub, sub_mul, mul_assoc]
      rw [hres_id]
      have hU0_inv : ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖ ≤ M := by
        rw [← hU0, Ring.inverse_unit]; exact le_max_left _ _
      have hEn2 : ‖((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T‖ < ε / (2 * M ^ 2) := by
        simpa only [E, hU0] using lt_of_lt_of_le hEn (min_le_right _ _)
      calc ‖Ring.inverse T * (((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T) *
              Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖
          ≤ ‖Ring.inverse T‖ * ‖((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T‖ *
              ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * M) * ‖((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T‖ * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinvT_le (norm_nonneg _)) hU0_inv
              (norm_nonneg _) (by positivity)
        _ = (2 * M ^ 2) * ‖((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) - T‖ := by ring
        _ < (2 * M ^ 2) * (ε / (2 * M ^ 2)) := mul_lt_mul_of_pos_left hEn2 (by positivity)
        _ = ε := by field_simp
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) (f := fun Ω => (1 : L2R →L[ℂ] L2R) - innerSin ν Ω) hinv_cont h1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont_inv
  refine ⟨max B 1, le_max_right _ _, fun Ω hΩ => ?_⟩
  have h1 := hB Ω hΩ
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

set_option maxHeartbeats 2000000 in
/-- **Lemma `upperbridgev4:inverse` (paper lines 14142–14154)** for the constructed family:
for every `ν` in the near-equality range of `InnerCount.innercountv4_theorem`
(`1 < ν⁻¹ < 1 + ε_*`) and every fixed `C_* > 0`, there exist `ε ∈ (0, 1/16]`, `C_S > 0`,
`C_N > 0`, and `β₀` such that for all `β ≥ β₀`, on the wide cone
`|Re z| ≤ ε |Im z|`, `Ps² / (8 a¹²) ≤ |z| ≤ 2 C_* Ps²`:
`z ∈ nonEig` for `ouGenLin`, `commonLin`, `coupledLin`; `1 - S_z` is invertible with
`‖(1 - S_z)⁻¹‖ ≤ C_S`; and `‖R z‖ ≤ C_N a²⁴ / Ps²`. -/
theorem upperbridgev4_inverse_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν Cstar : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 0 < Cstar →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ε_cone C_S C_N β₀ : ℝ,
          0 < ε_cone ∧ ε_cone ≤ 1 / 16 ∧ 0 < C_S ∧ 0 < C_N ∧
          ∀ β ≥ β₀,
            let y := mZero K K' β ν
            let a := y.2.2.2.1
            let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
            ∃ (ha : 0 < a) (Pr : CoupledProfile)
              (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
              (Ps : ℝ) (_ : 0 < Ps),
              let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
              Pr.E = profE K K' β ν y ∧
              Pr.μ = mMu K ν a y.2.2.1 ∧
              Pr.μ ∈ Icc (0 : ℝ) 1 ∧
              (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
              IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
              IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
                (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
              IsResolventOn 𝓛 (nonEig 𝓛) R ∧
              DifferentiableOn ℂ R (nonEig 𝓛) ∧
              IsOpen (nonEig 𝓛) ∧
              (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
                Ps = asmP K K' β ν y ξm) ∧
              ∀ z : ℂ, |z.re| ≤ ε_cone * |z.im| →
                Ps ^ 2 / (8 * a ^ 12) ≤ ‖z‖ → ‖z‖ ≤ 2 * Cstar * Ps ^ 2 →
                z ∈ nonEig (ouGenLin ha) ∧
                z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
                z ∈ nonEig 𝓛 ∧
                IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
                ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ C_S ∧
                ‖R z‖ ≤ C_N * a ^ 24 / Ps ^ 2 := by
  obtain ⟨ε_star, hε_star, hlim⟩ := inner_fast_limiting_data
  refine ⟨ε_star, hε_star, fun {ν Cstar} hL1 hL2 hCstar => ?_⟩
  obtain ⟨hν1, hν2, hν_delta, Ω₁, ρ, _, _, hΩ₁0, hρ0, hρ4, _, _, _, _, _, _, _, _, hcol_fn⟩ :=
    hlim ν hL1 hL2
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨δ_ν, M_ν, hδ0, hMν0, hSin_small⟩ := isUnit_innerSin_near_zero hν1 hν2 hν_delta
  let C_ext' : ℝ := max (2 * Cstar + 1) (2 * (Ω₁ + ρ + 1))
  obtain ⟨ε_col, hεcol0, hKcol_comp, hKcol_slit, hKcol_unit⟩ :=
    hcol_fn (δ_ν / 2) C_ext' (by positivity) (le_max_right _ _)
  obtain ⟨M_K, hMK1, hMK_bd⟩ := innerSin_inv_bound_on_compact hν0 hKcol_comp hKcol_slit hKcol_unit
  let M_lim : ℝ := max M_ν M_K
  have hMlim1 : 1 ≤ M_lim := le_trans hMK1 (le_max_right _ _)
  have hMlim0 : 0 < M_lim := by linarith only [hMlim1]
  let ε_cone : ℝ := min (1 / 16 : ℝ) (min (ε_col / (2 * Cstar + 1)) ((Ω₁ - ρ) / (2 * Cstar + 1)))
  have hΩ₁_sub : 0 < Ω₁ - ρ := by linarith only [hΩ₁0, hρ4]
  have hεc_pos : 0 < ε_cone := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hεc_16 : ε_cone ≤ 1 / 16 := min_le_left _ _
  -- Family inputs: sector inner comparison (`c_* = 1/8`, `C_*' = 2 C_*`) + ordinary Sr bound
  obtain ⟨β_cmp, CN, hCN0, hcmp⟩ := upperbridgev4_comparison_family hF hν1 hν2.le
    (c_star := 1 / 8) (Cstar := 2 * Cstar) (by norm_num) (by positivity)
  obtain ⟨β_ord, hord⟩ := fasttransferv4_ordinary_family hF hν1 hν2.le (c_strip := 1) one_pos
  obtain ⟨KN, _, hsc⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_dat, hdat⟩ := hsc KN le_rfl
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 44 (by norm_num : (0 : ℝ) < 1)
  let B₁ : ℝ := 4 * CN * M_lim * 3 ^ 44 + 100 * 3 ^ 13 + 1
  let L₀ : ℝ := max (max L₁ 100) (2 * Real.log (B₁ + 1) + 10)
  let C_S : ℝ := 2 * M_lim
  let C_N : ℝ := 8 * 176 + 64 * 11520 * (2 * InnerCount.CwDecay) ^ 2 * C_S
  have hCS0 : 0 < C_S := by dsimp only [C_S]; positivity
  have hCN_pos : 0 < C_N := by dsimp only [C_N]; have := InnerCount.CwDecay_pos; positivity
  refine ⟨hν1, hν2, ε_cone, C_S, C_N, max (max β_cmp β_ord) (max β_dat (Real.exp L₀)),
    hεc_pos, hεc_16, hCS0, hCN_pos, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ_cmp, hβ_ord⟩, ⟨hβ_dat, hβ_e⟩⟩ := hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, hPs_eq⟩, hcmp_z⟩ :=
    hcmp β hβ_cmp
  obtain ⟨_, Pr_o, _, _, _, Ps_o, hPs_o0, hPE_o, hPμ_o, _, hPF_o, _, _, _,
    ⟨ξm_o, hξm_o, hmax_o, hPs_o_eq⟩, hSr_o, _⟩ := hord β hβ_ord
  obtain ⟨ξm_d, hξm_d, hmax_d, -, -, Fa, _, hβP_d, ha5, -, ha3, -, -, -, -, -, -⟩ :=
    hdat β hβ_dat ν ⟨hν1, hν2.le⟩
  have hPs_eq_o : Ps_o = Ps := by
    rw [hPs_o_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_o ξm hξm) (hmax ξm_o hξm_o)]
  have hPs_eq_d : asmP K K' β ν y ξm_d = Ps := by
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax_d ξm hξm) (hmax ξm_d hξm_d)]
  rw [hPs_eq_d] at hβP_d ha3
  rw [hPs_eq_o] at hSr_o
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hSr : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
      2 * InnerCount.CwDecay * Ps := by
    have heq : ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr_o.Sr hν0).op :=
      mult_op_eq_of_eq (Pr.Sr hν0) (Pr_o.Sr hν0) fun x => by
        show Real.sqrt (ν⁻¹ * Pr.F x) = Real.sqrt (ν⁻¹ * Pr_o.F x); rw [hPF x, hPF_o x]
    rw [heq]; exact hSr_o
  have hlogPs : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le Fa.hβ).mpr hβ_e).trans (Real.log_le_log Fa.hβ hβP_d)
  have hB1_Ps : B₁ * Real.log Ps ^ 44 ≤ Ps := by
    have hB10 : 0 ≤ B₁ := by dsimp only [B₁]; positivity
    have h1 : B₁ ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (B₁ + 1) + 10 ≤ Real.log Ps := (le_max_right _ _).trans hlogPs
      calc B₁ ≤ B₁ + 1 := by linarith
        _ = Real.exp (Real.log (B₁ + 1)) := (Real.exp_log (by linarith only [hB10])).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 44 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps) (((le_max_left _ _).trans (le_max_left _ _)).trans hlogPs)
    calc B₁ * Real.log Ps ^ 44 ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hlogPs100 : 100 ≤ Real.log Ps := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogPs
  have hPs1 : 1 ≤ Ps := by
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have hpert_small : CN * a ^ 44 / Ps ≤ 1 / (2 * M_lim) := by
    have ha44 : a ^ 44 ≤ 3 ^ 44 * Real.log Ps ^ 44 := by
      calc a ^ 44 ≤ (3 * Real.log Ps) ^ 44 := pow_le_pow_left₀ ha.le ha3 44
        _ = 3 ^ 44 * Real.log Ps ^ 44 := by ring
    have h1 : 2 * M_lim * (CN * a ^ 44) ≤ Ps := by
      have hB : 2 * M_lim * CN * 3 ^ 44 ≤ B₁ := by dsimp only [B₁]; nlinarith only [hCN0, hMlim0]
      calc 2 * M_lim * (CN * a ^ 44)
          ≤ (2 * M_lim * CN * 3 ^ 44) * Real.log Ps ^ 44 := by
            have := mul_le_mul_of_nonneg_left ha44 (show 0 ≤ 2 * M_lim * CN by positivity)
            linarith only [this, show 2 * M_lim * (CN * a ^ 44) = (2 * M_lim * CN) * a ^ 44 by ring,
              show 2 * M_lim * CN * (3 ^ 44 * Real.log Ps ^ 44) =
                (2 * M_lim * CN * 3 ^ 44) * Real.log Ps ^ 44 by ring]
        _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ Ps := hB1_Ps
    rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith only [h1]
  have h80a : 80 * a ^ 13 ≤ Ps := by
    have ha13 : a ^ 13 ≤ 3 ^ 13 * Real.log Ps ^ 13 := by
      calc a ^ 13 ≤ (3 * Real.log Ps) ^ 13 := pow_le_pow_left₀ ha.le ha3 13
        _ = 3 ^ 13 * Real.log Ps ^ 13 := by ring
    have h1 : 100 * 3 ^ 13 ≤ B₁ := by dsimp only [B₁]; nlinarith only [hCN0, hMlim0]
    have h2 : Real.log Ps ^ 13 ≤ Real.log Ps ^ 44 := pow_le_pow_right₀ (by linarith only [hlogPs100]) (by norm_num)
    calc 80 * a ^ 13 ≤ (100 * 3 ^ 13) * Real.log Ps ^ 13 := by nlinarith only [ha13, pow_nonneg ha.le 13]
      _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul h1 h2 (by positivity) (by dsimp only [B₁]; positivity)
      _ ≤ Ps := hB1_Ps
  obtain ⟨R, HR, hRd, hRo, -⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, hRd, hRo,
    ⟨ξm, hξm, hmax, hPs_eq⟩, fun z hcone hzlo hzhi => ?_⟩
  have hre_16 : |z.re| ≤ (1 / 16 : ℝ) * ‖z‖ := by
    calc |z.re| ≤ ε_cone * |z.im| := hcone
      _ ≤ (1 / 16 : ℝ) * ‖z‖ := mul_le_mul hεc_16 (Complex.abs_im_le_norm z) (abs_nonneg _) (by norm_num)
  have hsec16 : -((1 / 16 : ℝ) * ‖z‖) ≤ z.re := (abs_le.mp hre_16).1
  have hzlo_div : (1 / 8 : ℝ) * a ^ (-(12 : ℤ)) ≤ ‖z‖ / Ps ^ 2 := by
    rw [zpow_neg, zpow_ofNat, le_div_iff₀ (sq_pos_of_pos hPs0)]
    linarith only [hzlo, show (1 / 8 : ℝ) * (a ^ 12)⁻¹ * Ps ^ 2 = Ps ^ 2 / (8 * a ^ 12) by ring]
  have hzhi_div : ‖z‖ / Ps ^ 2 ≤ 2 * Cstar := (div_le_iff₀ (sq_pos_of_pos hPs0)).mpr hzhi
  obtain ⟨hzΓ, hzΦ, hcmp_bd⟩ := hcmp_z z hsec16 hzlo_div hzhi_div
  let U := gaugeU (a := a) (c₀ := innerC0) hPs0
  let Ω : ℂ := z / ((Ps ^ 2 : ℝ) : ℂ)
  have hΩ_norm : ‖Ω‖ = ‖z‖ / Ps ^ 2 := by
    dsimp only [Ω]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
  have hΩ_pos : 0 < ‖Ω‖ := by
    rw [hΩ_norm]; exact lt_of_lt_of_le (by positivity) hzlo_div
  have hΩ_re : Ω.re = z.re / Ps ^ 2 := by
    dsimp only [Ω]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have hΩ_im : Ω.im = z.im / Ps ^ 2 := by
    dsimp only [Ω]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
  have hΩ_abs_re : |Ω.re| ≤ ε_cone * ‖Ω‖ := by
    rw [hΩ_re, hΩ_norm, abs_div, abs_of_pos (sq_pos_of_pos hPs0), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (hcone.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hεc_pos.le)) (sq_nonneg Ps)
  have hΩ_slit : Ω ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him0 : Ω.im = 0
    · left
      have hre0 : Ω.re = 0 := by
        have h1 : |Ω.re| ≤ ε_cone * |Ω.im| := by
          rw [hΩ_re, hΩ_im, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPs0), ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hcone (sq_nonneg Ps)
        rw [him0, abs_zero, mul_zero] at h1
        exact abs_nonpos_iff.mp h1
      exfalso; exact (norm_pos_iff.mp hΩ_pos) (Complex.ext hre0 him0)
    · exact Or.inr him0
  -- Limiting inverse bound `‖(1 - innerSin ν Ω)⁻¹‖ ≤ M_lim`
  have hSin_inv : IsUnit ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω) ∧
      ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - innerSin ν Ω)‖ ≤ M_lim := by
    by_cases hsmall : ‖Ω‖ ≤ δ_ν
    · obtain ⟨hu, hbd⟩ := hSin_small Ω hΩ_slit hΩ_pos hsmall
      exact ⟨hu, hbd.trans (le_max_left _ _)⟩
    · push Not at hsmall
      have hΩ_hi : ‖Ω‖ ≤ 2 * Cstar := by rwa [hΩ_norm]
      have hΩ_re_le : |Ω.re| ≤ min ε_col (Ω₁ - ρ) := by
        have h1 : ε_cone ≤ min (ε_col / (2 * Cstar + 1)) ((Ω₁ - ρ) / (2 * Cstar + 1)) := min_le_right _ _
        have h2 : ‖Ω‖ ≤ 2 * Cstar + 1 := by linarith only [hΩ_hi]
        refine le_min ?_ ?_
        · calc |Ω.re| ≤ ε_cone * ‖Ω‖ := hΩ_abs_re
            _ ≤ (ε_col / (2 * Cstar + 1)) * (2 * Cstar + 1) :=
                mul_le_mul (h1.trans (min_le_left _ _)) h2 hΩ_pos.le (by positivity)
            _ = ε_col := by field_simp [(show 0 < 2 * Cstar + 1 by positivity).ne']
        · calc |Ω.re| ≤ ε_cone * ‖Ω‖ := hΩ_abs_re
            _ ≤ ((Ω₁ - ρ) / (2 * Cstar + 1)) * (2 * Cstar + 1) :=
                mul_le_mul (h1.trans (min_le_right _ _)) h2 hΩ_pos.le (by positivity)
            _ = Ω₁ - ρ := by field_simp [(show 0 < 2 * Cstar + 1 by positivity).ne']
      have hΩ_in_K : Ω ∈ {w : ℂ | -ε_col ≤ w.re ∧ δ_ν / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ C_ext' ∧ ρ ≤ ‖w - (Ω₁ : ℂ)‖} := by
        refine ⟨by linarith only [(abs_le.mp (hΩ_re_le.trans (min_le_left _ _))).1],
          by linarith only [hsmall, hδ0], hΩ_hi.trans (le_trans (by linarith) (le_max_left _ _)), ?_⟩
        have h1 : Ω.re ≤ Ω₁ - ρ := (abs_le.mp (hΩ_re_le.trans (min_le_right _ _))).2
        have h2 : ρ ≤ |(Ω - (Ω₁ : ℂ)).re| := by
          rw [Complex.sub_re, Complex.ofReal_re]
          have := neg_le_abs (Ω.re - Ω₁); linarith only [this, h1]
        exact h2.trans (Complex.abs_re_le_norm _)
      exact ⟨hKcol_unit Ω hΩ_in_K, (hMK_bd Ω hΩ_in_K).trans (le_max_right _ _)⟩
  -- Neumann perturbation transfer to `1 - Š_z`, then unitary conjugation back to `1 - S_z`
  obtain ⟨U0, hU0⟩ := hSin_inv.1
  let Š := conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  have hpert_lt : ‖(Š - innerSin ν Ω) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    have hU0n : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M_lim := by
      simpa only [← hU0, Ring.inverse_unit] using hSin_inv.2
    have hdiff : ‖Š - innerSin ν Ω‖ ≤ CN * a ^ 44 / Ps := hcmp_bd
    have hstrict : CN * a ^ 44 / Ps ≤ 1 / (4 * M_lim) := by
      have ha44 : a ^ 44 ≤ 3 ^ 44 * Real.log Ps ^ 44 := by
        calc a ^ 44 ≤ (3 * Real.log Ps) ^ 44 := pow_le_pow_left₀ ha.le ha3 44
          _ = 3 ^ 44 * Real.log Ps ^ 44 := by ring
      have hB : 4 * M_lim * CN * 3 ^ 44 ≤ B₁ := by dsimp only [B₁]; nlinarith only [hCN0, hMlim0]
      have h1 : 4 * M_lim * (CN * a ^ 44) ≤ Ps := by
        calc 4 * M_lim * (CN * a ^ 44)
            ≤ (4 * M_lim * CN * 3 ^ 44) * Real.log Ps ^ 44 := by
              have := mul_le_mul_of_nonneg_left ha44 (show 0 ≤ 4 * M_lim * CN by positivity)
              linarith only [this, show 4 * M_lim * (CN * a ^ 44) = (4 * M_lim * CN) * a ^ 44 by ring,
                show 4 * M_lim * CN * (3 ^ 44 * Real.log Ps ^ 44) =
                  (4 * M_lim * CN * 3 ^ 44) * Real.log Ps ^ 44 by ring]
          _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul_of_nonneg_right hB (by positivity)
          _ ≤ Ps := hB1_Ps
      rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith only [h1]
    calc ‖(Š - innerSin ν Ω) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖
        ≤ ‖Š - innerSin ν Ω‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * M_lim)) * M_lim :=
          mul_le_mul (hdiff.trans hstrict) hU0n (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hMlim0.ne']
      _ < 1 / 2 := by norm_num
  have hpert_eq : (U0 : L2R →L[ℂ] L2R) - (Š - innerSin ν Ω) = 1 - Š := by
    rw [hU0]; abel
  obtain ⟨huŠ, hinvŠ⟩ := perturbed_inverse_bound (L := Š) (L0 := innerSin ν Ω) U0 hpert_lt
  rw [hpert_eq] at huŠ hinvŠ
  have hinvŠ_le : ‖Ring.inverse ((1 : L2R →L[ℂ] L2R) - Š)‖ ≤ C_S := by
    refine hinvŠ.trans ?_
    have h1' : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2' : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M_lim := by
      simpa only [← hU0, Ring.inverse_unit] using hSin_inv.2
    dsimp only [C_S]; nlinarith only [h1', h2', norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]
  -- Conjugate back from `1 - Š` to `1 - S_z` via unitary `U`
  let Sz := schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)
  have hconj_eq : (1 : L2R →L[ℂ] L2R) - Š = conjU U.symm (1 - Sz) := by
    rw [conjU_sub, conjU_one]
  have hS_back : 1 - Sz = conjU U ((1 : L2R →L[ℂ] L2R) - Š) := by
    rw [hconj_eq, conjU_symm_conjU]
  obtain ⟨UŠ, hUŠ⟩ := huŠ
  have huS : IsUnit (1 - Sz) := by
    rw [hS_back, ← hUŠ]
    exact ⟨⟨conjU U (UŠ : L2R →L[ℂ] L2R), conjU U (↑UŠ⁻¹ : L2R →L[ℂ] L2R),
      by rw [← conjU_mul, Units.mul_inv, conjU_one],
      by rw [← conjU_mul, Units.inv_mul, conjU_one]⟩, rfl⟩
  have hinvS_le : ‖Ring.inverse (1 - Sz)‖ ≤ C_S := by
    have heq : Ring.inverse (1 - Sz) = conjU U (Ring.inverse ((1 : L2R →L[ℂ] L2R) - Š)) := by
      rw [hS_back, ← hUŠ, Ring.inverse_unit]
      have hu' : IsUnit (conjU U (UŠ : L2R →L[ℂ] L2R)) := by
        rw [hUŠ, ← hS_back]; exact huS
      let US : (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))ˣ :=
        ⟨conjU U (UŠ : L2R →L[ℂ] L2R), conjU U (↑UŠ⁻¹ : L2R →L[ℂ] L2R),
          by rw [← conjU_mul, Units.mul_inv, conjU_one],
          by rw [← conjU_mul, Units.inv_mul, conjU_one]⟩
      have : conjU U (UŠ : L2R →L[ℂ] L2R) = (US : _) := rfl
      rw [this, Ring.inverse_unit]; rfl
    rw [heq]; exact (norm_conjU_le U _).trans hinvŠ_le
  -- Ordinary resolvent norm bound via `fast_ordinary_resolvent_sector`
  have h10a : 10 * a ≤ ‖z‖ := by
    have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
    have h1 : 10 * a ≤ Ps ^ 2 / (8 * a ^ 12) := by
      rw [le_div_iff₀ (by positivity)]
      calc 10 * a * (8 * a ^ 12) = 80 * a ^ 13 := by ring
        _ ≤ Ps := h80a
        _ ≤ Ps ^ 2 := hPs_sq
    linarith only [h1, hzlo]
  have hsec55 : -(11 / 20 * ‖z‖) ≤ z.re := by linarith only [hsec16, norm_nonneg z]
  obtain ⟨-, -, hzL, hRz⟩ :=
    fast_ordinary_resolvent_sector Pr ha ha1 hν1 hν2.le hPμ0.1 hPμ0.2 HΓ HΦ HR hSr hsec55 h10a huS
  refine ⟨hzΓ, hzΦ, hzL, huS, hinvS_le, hRz.trans ?_⟩
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
  have hinv1 : 1 / ‖z‖ ≤ 8 * a ^ 12 / Ps ^ 2 := by
    rw [div_le_div_iff₀ hzpos (sq_pos_of_pos hPs0)]
    rw [div_le_iff₀ (by positivity)] at hzlo
    linarith only [hzlo]
  have hinv2 : 1 / ‖z‖ ^ 2 ≤ 64 * a ^ 24 / Ps ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hinv1 2
    rwa [div_pow, one_pow, div_pow, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num,
      show (a ^ 12) ^ 2 = a ^ 24 by ring, show (Ps ^ 2) ^ 2 = Ps ^ 4 by ring] at this
  have ha12_24 : a ^ 12 ≤ a ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
  have ht1 : 176 / ‖z‖ ≤ 8 * 176 * a ^ 24 / Ps ^ 2 := by
    calc 176 / ‖z‖ = 176 * (1 / ‖z‖) := by ring
      _ ≤ 176 * (8 * a ^ 12 / Ps ^ 2) := mul_le_mul_of_nonneg_left hinv1 (by norm_num)
      _ = 8 * 176 * a ^ 12 / Ps ^ 2 := by ring
      _ ≤ 8 * 176 * a ^ 24 / Ps ^ 2 := by gcongr
  have ht2 : 11520 * (2 * InnerCount.CwDecay * Ps) ^ 2 * ‖Ring.inverse (1 - Sz)‖ / ‖z‖ ^ 2 ≤
      64 * 11520 * (2 * InnerCount.CwDecay) ^ 2 * C_S * a ^ 24 / Ps ^ 2 := by
    calc 11520 * (2 * InnerCount.CwDecay * Ps) ^ 2 * ‖Ring.inverse (1 - Sz)‖ / ‖z‖ ^ 2
        = 11520 * (2 * InnerCount.CwDecay) ^ 2 * Ps ^ 2 * ‖Ring.inverse (1 - Sz)‖ * (1 / ‖z‖ ^ 2) := by
          ring
      _ ≤ 11520 * (2 * InnerCount.CwDecay) ^ 2 * Ps ^ 2 * C_S * (64 * a ^ 24 / Ps ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinvS_le (by positivity)) hinv2 (by positivity) (by positivity)
      _ = 64 * 11520 * (2 * InnerCount.CwDecay) ^ 2 * C_S * a ^ 24 / Ps ^ 2 := by
          field_simp [hPs0.ne']
  dsimp only [C_N]
  linarith only [ht1, ht2,
    show (8 * 176 + 64 * 11520 * (2 * InnerCount.CwDecay) ^ 2 * C_S) * a ^ 24 / Ps ^ 2 =
      8 * 176 * a ^ 24 / Ps ^ 2 + 64 * 11520 * (2 * InnerCount.CwDecay) ^ 2 * C_S * a ^ 24 / Ps ^ 2 by ring]

end UpperBridgeInverse

/-! ### Section 3: Theorem `upperbridgev4:rows` (real-form observation & Cauchy derivatives) -/

section UpperBridgeRows

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Real-form a priori bound for any coupled resolvent solution** `U = (u, v)` solving
`(z - 𝓛) U = h` (paper lines 14243–14273): uses `commonOp_realform` and `inner_neg_ouGen_self`
with pointwise profile bounds `E, F ≤ 73 P²`, `μ ≤ 1`, `a ≤ P`, `|z.re| ≤ K_re * P²` to bound
`formNormSq u` and `formNormSq v`, hence `‖U‖_{Y₀}` and `|ℓ U|`! -/
theorem upperbridge_real_form_at (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) (_hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {P M K_re M_R C_pin_c : ℝ} {ω w' : ℝ → ℝ}
    (hP1 : 1 ≤ P) (haP : a ≤ P) (hKre0 : 0 ≤ K_re) (hMR0 : 0 ≤ M_R) (hCpinc0 : 0 ≤ C_pin_c)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hE_bd : ∀ x, Pr.E x ≤ 73 * P ^ 2) (hF_bd : ∀ x, Pr.F x ≤ 73 * P ^ 2)
    (hmInv : ∀ x ∈ R10.obsStrip P M, Real.exp (a * x ^ 2 / 4) ≤ 3 * Real.sqrt P)
    (hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x ∧ x ∈ R10.obsStrip P M)
    (hpin_c : |R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
      (∫ η, |ω η|) ≤ C_pin_c)
    {z : ℂ} (hzre : |z.re| ≤ K_re * P ^ 2)
    (U : (ouDomain ha).prod (ouDomain ha)) {h : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = h)
    (hUn : ‖(U : 𝓗 × 𝓗)‖ ≤ M_R / P ^ 2 * ‖h‖) :
    let K_f : ℝ := 2 * M_R + 4 * (K_re + 400) * M_R ^ 2
    let C_st : ℝ := 3 * Real.sqrt (Real.sqrt (4 * M_R ^ 2 * (2 * K_f + M_R ^ 2)))
    let C_E : ℝ := 9 * M_R
    R10.pairFormDomain ha (U : 𝓗 × 𝓗) ∧
    R10.stripSup ha P M (U : 𝓗 × 𝓗) ≤ C_st / P * ‖h‖ ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (U : 𝓗 × 𝓗).1‖ ≤ C_E / P * ‖h‖ ∧
    R10.y0Norm ha Pr P M (U : 𝓗 × 𝓗) ≤ (C_st + C_E) / P * ‖h‖ ∧
    ‖R10.pinX ha ω P w' (U : 𝓗 × 𝓗)‖ ≤ C_pin_c * C_st / P ^ 2 * ‖h‖ := by
  intro K_f C_st C_E
  have hP0 : 0 < P := by linarith only [hP1]
  have hP_le_P2 : P ≤ P ^ 2 := by nlinarith only [hP1]
  have h1_le_P2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hKf0 : 0 ≤ K_f := by dsimp only [K_f]; positivity
  have hCst0 : 0 ≤ C_st := by dsimp only [C_st]; positivity
  have hCE0 : 0 ≤ C_E := by dsimp only [C_E]; positivity
  let u : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩
  let v : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩
  have hUdom : R10.pairFormDomain ha (U : 𝓗 × 𝓗) := R10.pairFormDomain.of_ouDomain U.2
  have hu_le : ‖(u : 𝓗)‖ ≤ M_R / P ^ 2 * ‖h‖ := (norm_fst_le (U : 𝓗 × 𝓗)).trans hUn
  have hv_le : ‖(v : 𝓗)‖ ≤ M_R / P ^ 2 * ‖h‖ := (norm_snd_le (U : 𝓗 × 𝓗)).trans hUn
  have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh2_le : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have h1 := congrArg Prod.fst hU
  have h2 := congrArg Prod.snd hU
  simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2
  -- Multiplier operator bounds using the actual pointwise bounds `E, F ≤ 73 P²`
  have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  have hBm_n : ‖(Pr.Bm.op : 𝓗 →L[ℂ] 𝓗) (v : 𝓗)‖ ≤ 73 * P ^ 2 * ‖(v : 𝓗)‖ :=
    norm_mult_op_le_of_bound (by positivity) Pr.Bm
      (fun x _ => by show |-Pr.F x| ≤ 73 * P ^ 2; rw [abs_neg, abs_of_nonneg (Pr.hF0 x)]; exact hF_bd x) (v : 𝓗)
  have hCm_n : ‖((Pr.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ 146 * P ^ 2 * ‖(u : 𝓗)‖ :=
    norm_mult_op_le_of_bound (by positivity) (Pr.Cm hν0) (fun x _ => by
      show |ν⁻¹ * Pr.E x| ≤ 146 * P ^ 2
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 x))]
      calc ν⁻¹ * Pr.E x ≤ 2 * (73 * P ^ 2) := mul_le_mul hνi (hE_bd x) (Pr.hE0 x) zero_le_two
        _ = 146 * P ^ 2 := by ring) (u : 𝓗)
  have hRm_n : ‖((Pr.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) (v : 𝓗)‖ ≤ 146 * P ^ 2 * ‖(v : 𝓗)‖ :=
    norm_mult_op_le_of_bound (by positivity) (Pr.Rm hν0) (fun x _ => by
      show |ν⁻¹ * Pr.F x| ≤ 146 * P ^ 2
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
      calc ν⁻¹ * Pr.F x ≤ 2 * (73 * P ^ 2) := mul_le_mul hνi (hF_bd x) (Pr.hF0 x) zero_le_two
        _ = 146 * P ^ 2 := by ring) (v : 𝓗)
  -- Real-part energy identity for `u` (via `fuel_energy_le`)
  have hDu : formNormSq ha (u : 𝓗) ≤ 2 * K_f / P ^ 2 * ‖h‖ ^ 2 := by
    have heq1 : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u =
        h.1 + Pr.Bm.op (v : 𝓗) := by linear_combination (norm := module) h1
    have hre := re_inner_neg_le_of_resolvent heq1
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
    have hEint_nn : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
      integral_nonneg fun x => by
        have : Pr.μ - Pr.Vm.f x = Pr.E x := by show Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
        rw [this]; exact mul_nonneg (Pr.hE0 x) (sq_nonneg _)
    have hDnn := formNormSq_nonneg' ha (u : 𝓗)
    have hhalf : (1 / 2 : ℝ) * formNormSq ha (u : 𝓗) ≤ ν * formNormSq ha (u : 𝓗) :=
      mul_le_mul_of_nonneg_right hν1 hDnn
    have hrhs : ‖h.1 + Pr.Bm.op (v : 𝓗)‖ ≤ (1 + 73 * M_R) * ‖h‖ := by
      calc ‖h.1 + Pr.Bm.op (v : 𝓗)‖ ≤ ‖h.1‖ + ‖Pr.Bm.op (v : 𝓗)‖ := norm_add_le _ _
        _ ≤ ‖h‖ + 73 * P ^ 2 * (M_R / P ^ 2 * ‖h‖) :=
            add_le_add hh1_le (hBm_n.trans (mul_le_mul_of_nonneg_left hv_le (by positivity)))
        _ = (1 + 73 * M_R) * ‖h‖ := by field_simp [hP0.ne']
    have hterm1 : ‖(u : 𝓗)‖ * ‖h.1 + Pr.Bm.op (v : 𝓗)‖ ≤ (M_R + 73 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ * ‖h.1 + Pr.Bm.op (v : 𝓗)‖
          ≤ (M_R / P ^ 2 * ‖h‖) * ((1 + 73 * M_R) * ‖h‖) :=
            mul_le_mul hu_le hrhs (norm_nonneg _) (by positivity)
        _ = (M_R + 73 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 := by ring
    have hcoeff : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ (K_re + 2) * P ^ 2 := by
      have : (1 - ν) * a / 2 ≤ P ^ 2 := by nlinarith only [hν1, ha, haP, hP_le_P2]
      linarith only [hzre, this, hμ1, h1_le_P2]
    have hterm2 : (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖(u : 𝓗)‖ ^ 2 ≤
        (K_re + 2) * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by
      calc (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖(u : 𝓗)‖ ^ 2
          ≤ ((K_re + 2) * P ^ 2) * (M_R / P ^ 2 * ‖h‖) ^ 2 :=
            mul_le_mul hcoeff (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _) (by positivity)
        _ = (K_re + 2) * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by field_simp [hP0.ne']
    have hsum_le : (M_R + 73 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 + (K_re + 2) * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 ≤
        K_f / P ^ 2 * ‖h‖ ^ 2 := by
      have h0 : 0 ≤ ‖h‖ ^ 2 / P ^ 2 := by positivity
      have hc : (M_R + 73 * M_R ^ 2) + (K_re + 2) * M_R ^ 2 ≤ K_f := by
        dsimp only [K_f]; nlinarith only [hMR0, hKre0, sq_nonneg M_R]
      calc (M_R + 73 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 + (K_re + 2) * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2
          = ((M_R + 73 * M_R ^ 2) + (K_re + 2) * M_R ^ 2) * (‖h‖ ^ 2 / P ^ 2) := by ring
        _ ≤ K_f * (‖h‖ ^ 2 / P ^ 2) := mul_le_mul_of_nonneg_right hc h0
        _ = K_f / P ^ 2 * ‖h‖ ^ 2 := by ring
    linarith only [hen, hEint_nn, hhalf, hterm1, hterm2, hsum_le,
      show 2 * (K_f / P ^ 2 * ‖h‖ ^ 2) = 2 * K_f / P ^ 2 * ‖h‖ ^ 2 by ring]
  -- Real-part energy identity for `v` (via `inner_neg_ouGen_self`)
  have hDv : formNormSq ha (v : 𝓗) ≤ 2 * K_f / P ^ 2 * ‖h‖ ^ 2 := by
    have heq2 : z • (v : 𝓗) - ouGen ha v = h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗) := by
      linear_combination (norm := module) h2
    have hinner := congrArg (fun w : 𝓗 => (inner ℂ (v : 𝓗) w).re) heq2
    have hL : (inner ℂ (v : 𝓗) (z • (v : 𝓗) - ouGen ha v)).re =
        z.re * ‖(v : 𝓗)‖ ^ 2 + formNormSq ha (v : 𝓗) := by
      rw [inner_sub_right, inner_smul_right, inner_self_ofReal, sub_eq_add_neg,
        show -(inner ℂ (v : 𝓗) (ouGen ha v)) = inner ℂ (v : 𝓗) (-(ouGen ha v)) by rw [inner_neg_right],
        inner_neg_ouGen_self ha v]
      simp [Complex.mul_re, -Complex.ofReal_pow]
    rw [hL] at hinner
    have hrhs : ‖h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗)‖ ≤ (1 + 292 * M_R) * ‖h‖ := by
      have htri : ‖h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗)‖ ≤
          ‖h.2‖ + ‖((Pr.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ + ‖((Pr.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) (v : 𝓗)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      calc _ ≤ ‖h‖ + 146 * P ^ 2 * (M_R / P ^ 2 * ‖h‖) + 146 * P ^ 2 * (M_R / P ^ 2 * ‖h‖) :=
            htri.trans (add_le_add (add_le_add hh2_le
              (hCm_n.trans (mul_le_mul_of_nonneg_left hu_le (by positivity))))
              (hRm_n.trans (mul_le_mul_of_nonneg_left hv_le (by positivity))))
        _ = (1 + 292 * M_R) * ‖h‖ := by field_simp [hP0.ne']; ring
    have hR : (inner ℂ (v : 𝓗) (h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗))).re ≤
        (M_R + 292 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 := by
      calc _ ≤ ‖inner ℂ (v : 𝓗) (h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗))‖ :=
            Complex.re_le_norm _
        _ ≤ ‖(v : 𝓗)‖ * ‖h.2 + (Pr.Cm hν0).op (u : 𝓗) + (Pr.Rm hν0).op (v : 𝓗)‖ := norm_inner_le_norm _ _
        _ ≤ (M_R / P ^ 2 * ‖h‖) * ((1 + 292 * M_R) * ‖h‖) :=
            mul_le_mul hv_le hrhs (norm_nonneg _) (by positivity)
        _ = (M_R + 292 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 := by ring
    have hZ : (-z.re) * ‖(v : 𝓗)‖ ^ 2 ≤ K_re * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by
      have h1 : -z.re ≤ K_re * P ^ 2 := (abs_le.mp hzre).1 |> (by linarith only [·])
      calc (-z.re) * ‖(v : 𝓗)‖ ^ 2 ≤ (K_re * P ^ 2) * (M_R / P ^ 2 * ‖h‖) ^ 2 :=
            mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) (sq_nonneg _) (by positivity)
        _ = K_re * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by field_simp [hP0.ne']
    have hsum_le : (M_R + 292 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 + K_re * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 ≤
        2 * K_f / P ^ 2 * ‖h‖ ^ 2 := by
      have h0 : 0 ≤ ‖h‖ ^ 2 / P ^ 2 := by positivity
      have hc : (M_R + 292 * M_R ^ 2) + K_re * M_R ^ 2 ≤ 2 * K_f := by
        dsimp only [K_f]; nlinarith only [hMR0, hKre0, sq_nonneg M_R]
      calc (M_R + 292 * M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 + K_re * M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2
          = ((M_R + 292 * M_R ^ 2) + K_re * M_R ^ 2) * (‖h‖ ^ 2 / P ^ 2) := by ring
        _ ≤ (2 * K_f) * (‖h‖ ^ 2 / P ^ 2) := mul_le_mul_of_nonneg_right hc h0
        _ = 2 * K_f / P ^ 2 * ‖h‖ ^ 2 := by ring
    linarith only [hinner, hR, hZ, hsum_le]
  -- Pointwise bound on `I_M` via `conjRep_pow_four_le` + `hmInv`
  have hpt_of : ∀ (w : ouDomain ha), ‖(w : 𝓗)‖ ≤ M_R / P ^ 2 * ‖h‖ →
      formNormSq ha (w : 𝓗) ≤ 2 * K_f / P ^ 2 * ‖h‖ ^ 2 →
      ∀ x ∈ R10.obsStrip P M, ‖ouRep ha (w : 𝓗) x‖ ≤ C_st / P * ‖h‖ := fun w hwn hwD x hx => by
    have h4 := conjRep_pow_four_le ha w hx.1
    have ha2P : a / 2 * (M_R / P ^ 2 * ‖h‖) ^ 2 ≤ M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by
      have h1 : a / 2 ≤ P ^ 2 := by linarith only [ha, haP, hP_le_P2]
      calc a / 2 * (M_R / P ^ 2 * ‖h‖) ^ 2 ≤ P ^ 2 * (M_R / P ^ 2 * ‖h‖) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 := by field_simp [hP0.ne']
    have hrad : 4 * ‖(w : 𝓗)‖ ^ 2 * (formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2) ≤
        4 * M_R ^ 2 * (2 * K_f + M_R ^ 2) * (‖h‖ ^ 4 / P ^ 6) := by
      have hwn2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
      have hsum : formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2 ≤ (2 * K_f + M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hwn2 (show 0 ≤ a / 2 by positivity)
        linarith only [hwD, h2, ha2P,
          show 2 * K_f / P ^ 2 * ‖h‖ ^ 2 + M_R ^ 2 / P ^ 2 * ‖h‖ ^ 2 =
            (2 * K_f + M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2 by ring]
      calc 4 * ‖(w : 𝓗)‖ ^ 2 * (formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2)
          ≤ 4 * (M_R / P ^ 2 * ‖h‖) ^ 2 * ((2 * K_f + M_R ^ 2) / P ^ 2 * ‖h‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwn2 (by norm_num)) hsum
              (add_nonneg (formNormSq_nonneg' ha _) (by positivity)) (by positivity)
        _ = 4 * M_R ^ 2 * (2 * K_f + M_R ^ 2) * (‖h‖ ^ 4 / P ^ 6) := by ring
    have hconj : ‖conjRep ha (w : 𝓗) x‖ ≤
        Real.sqrt (Real.sqrt (4 * M_R ^ 2 * (2 * K_f + M_R ^ 2))) * (‖h‖ / (P * Real.sqrt P)) := by
      have hq4 : (‖h‖ / (P * Real.sqrt P)) ^ 4 = ‖h‖ ^ 4 / P ^ 6 := by
        rw [div_pow, mul_pow, show (Real.sqrt P) ^ 4 = ((Real.sqrt P) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hP0.le]; ring
      have hr4 : (Real.sqrt (Real.sqrt (4 * M_R ^ 2 * (2 * K_f + M_R ^ 2))) * (‖h‖ / (P * Real.sqrt P))) ^ 4 =
          4 * M_R ^ 2 * (2 * K_f + M_R ^ 2) * (‖h‖ ^ 4 / P ^ 6) := by
        rw [mul_pow, hq4, show (Real.sqrt (Real.sqrt _)) ^ 4 = ((Real.sqrt (Real.sqrt _)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
        (h4.trans (hrad.trans hr4.symm.le))
    have hrel : ‖ouRep ha (w : 𝓗) x‖ = Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (w : 𝓗) x‖ := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
        ← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero, one_mul]
    rw [hrel]
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (w : 𝓗) x‖
        ≤ (3 * Real.sqrt P) * (Real.sqrt (Real.sqrt (4 * M_R ^ 2 * (2 * K_f + M_R ^ 2))) *
            (‖h‖ / (P * Real.sqrt P))) :=
          mul_le_mul (hmInv x hx) hconj (norm_nonneg _) (by positivity)
      _ = C_st / P * ‖h‖ := by
          dsimp only [C_st]; field_simp [(Real.sqrt_pos.mpr hP0).ne', hP0.ne']
  have hstrip : R10.stripSup ha P M (U : 𝓗 × 𝓗) ≤ C_st / P * ‖h‖ :=
    R10.stripSup_le (by positivity) fun x hx => ⟨hpt_of u hu_le hDu x hx, hpt_of v hv_le hDv x hx⟩
  have hSE : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (U : 𝓗 × 𝓗).1‖ ≤ C_E / P * ‖h‖ := by
    have ha_q : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have hSE_op : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ 9 * P * ‖(u : 𝓗)‖ :=
      norm_mult_op_le_of_bound (by positivity) Pr.SE (fun x _ => by
        show |Real.sqrt (Pr.E x)| ≤ 9 * P
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
        exact (hE_bd x).trans (by nlinarith only [sq_nonneg P])) (u : 𝓗)
    calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖
        ≤ 1 * (9 * P * (M_R / P ^ 2 * ‖h‖)) :=
          mul_le_mul ha_q (hSE_op.trans (mul_le_mul_of_nonneg_left hu_le (by positivity)))
            (norm_nonneg _) zero_le_one
      _ = C_E / P * ‖h‖ := by dsimp only [C_E]; field_simp [hP0.ne']
  have hy0 : R10.y0Norm ha Pr P M (U : 𝓗 × 𝓗) ≤ (C_st + C_E) / P * ‖h‖ := by
    unfold R10.y0Norm; linarith only [hstrip, hSE,
      show C_st / P * ‖h‖ + C_E / P * ‖h‖ = (C_st + C_E) / P * ‖h‖ by ring]
  have hpin : ‖R10.pinX ha ω P w' (U : 𝓗 × 𝓗)‖ ≤ C_pin_c * C_st / P ^ 2 * ‖h‖ := by
    have h1 := R10.pinX_bound_of_stripSup (w' := w') hP0 hω hωs
      (fun x hx => (hpin_in x hx).1) (fun x hx => (hpin_in x hx).2) hUdom
    have hss0 : 0 ≤ R10.stripSup ha P M (U : 𝓗 × 𝓗) := R10.stripSup_nonneg ha P M (U : 𝓗 × 𝓗)
    have h2 : ‖R10.pinX ha ω P w' (U : 𝓗 × 𝓗)‖ ≤ C_pin_c * R10.stripSup ha P M (U : 𝓗 × 𝓗) / P := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpin_c hP0.le) hss0
      linarith only [this,
        show C_pin_c / P * R10.stripSup ha P M (U : 𝓗 × 𝓗) =
          C_pin_c * R10.stripSup ha P M (U : 𝓗 × 𝓗) / P by ring]
    calc ‖R10.pinX ha ω P w' (U : 𝓗 × 𝓗)‖
        ≤ C_pin_c * (C_st / P * ‖h‖) / P :=
          h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstrip hCpinc0) hP0.le)
      _ = C_pin_c * C_st / P ^ 2 * ‖h‖ := by ring
  exact ⟨hUdom, hstrip, hSE, hy0, hpin⟩

/-- Cone disc geometry for Theorem `upperbridgev4:rows`: a closed disc of radius `δ_c * ‖z‖` around
any point `z` of the narrower cone `|Re z| ≤ (ε_cone / 2) |Im z|`, `Ps² / (4 a¹²) ≤ ‖z‖ ≤ C_* Ps²`
lies in the open interior of the wider cone `|Re w| < ε_cone |Im w|`, `Ps² / (8 a¹²) < ‖w‖ < 2 C_* Ps²`. -/
private lemma upperbridge_cone_disc {ε_cone Ps a Cstar : ℝ}
    (hε0 : 0 < ε_cone) (hPs0 : 0 < Ps) (ha0 : 0 < a) (hCstar : 0 < Cstar)
    {z : ℂ} (hcone : |z.re| ≤ ε_cone / 2 * |z.im|)
    (hzlo : Ps ^ 2 / (4 * a ^ 12) ≤ ‖z‖) (hzhi : ‖z‖ ≤ Cstar * Ps ^ 2) :
    let δ_c : ℝ := min (ε_cone / (4 * (1 + ε_cone) ^ 2)) (1 / 4)
    0 < δ_c ∧
    closedBall z (δ_c * ‖z‖) ⊆
      {w : ℂ | |w.re| < ε_cone * |w.im| ∧ Ps ^ 2 / (8 * a ^ 12) < ‖w‖ ∧ ‖w‖ < 2 * Cstar * Ps ^ 2} := by
  intro δ_c
  have hδ0 : 0 < δ_c := lt_min (by positivity) (by norm_num)
  have hδ4 : δ_c ≤ 1 / 4 := min_le_right _ _
  have hδ_ε : δ_c * (1 + ε_cone) ≤ ε_cone / (4 * (1 + ε_cone)) := by
    have h1 : δ_c ≤ ε_cone / (4 * (1 + ε_cone) ^ 2) := min_le_left _ _
    calc δ_c * (1 + ε_cone) ≤ (ε_cone / (4 * (1 + ε_cone) ^ 2)) * (1 + ε_cone) :=
          mul_le_mul_of_nonneg_right h1 (by linarith only [hε0])
      _ = ε_cone / (4 * (1 + ε_cone)) := by field_simp [(show 0 < 1 + ε_cone by linarith only [hε0]).ne']
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
  have hzim : ‖z‖ ≤ (1 + ε_cone) * |z.im| := by
    have h1 : |z.re| ≤ ε_cone * |z.im| := hcone.trans (by nlinarith only [hε0, abs_nonneg z.im])
    exact cone_im_lower h1
  have him_pos : 0 < |z.im| := by
    by_contra h0; push Not at h0
    have h1 : |z.im| = 0 := le_antisymm h0 (abs_nonneg _)
    rw [h1, mul_zero] at hzim; linarith only [hzim, hzpos]
  refine ⟨hδ0, fun w hw => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hw
  have hwn_hi : ‖w‖ ≤ (5 / 4 : ℝ) * ‖z‖ := by
    have h1 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      have := norm_add_le z (w - z); simpa only [add_sub_cancel] using this
    nlinarith only [h1, hw, hδ4, hzpos]
  have hwn_lo : (3 / 4 : ℝ) * ‖z‖ ≤ ‖w‖ := by
    have h1 : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
      have := norm_sub_norm_le z (z - w); rwa [sub_sub_cancel, norm_sub_rev] at this
    nlinarith only [h1, hw, hδ4, hzpos]
  have hw_im : ‖w - z‖ ≤ (ε_cone / (4 * (1 + ε_cone))) * |z.im| := by
    calc ‖w - z‖ ≤ δ_c * ‖z‖ := hw
      _ ≤ δ_c * ((1 + ε_cone) * |z.im|) := mul_le_mul_of_nonneg_left hzim hδ0.le
      _ = (δ_c * (1 + ε_cone)) * |z.im| := by ring
      _ ≤ (ε_cone / (4 * (1 + ε_cone))) * |z.im| := mul_le_mul_of_nonneg_right hδ_ε (abs_nonneg _)
  have hstrict_cone : |w.re| < ε_cone * |w.im| := by
    have hre_d : |w.re - z.re| ≤ (ε_cone / (4 * (1 + ε_cone))) * |z.im| := by
      have := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at this; exact this.trans hw_im
    have him_d : |w.im - z.im| ≤ (ε_cone / (4 * (1 + ε_cone))) * |z.im| := by
      have := Complex.abs_im_le_norm (w - z); rw [Complex.sub_im] at this; exact this.trans hw_im
    have h1 : |w.re| ≤ (ε_cone / 2 + ε_cone / (4 * (1 + ε_cone))) * |z.im| := by
      have := abs_sub_abs_le_abs_sub w.re z.re; nlinarith only [this, hcone, hre_d]
    have h2 : (1 - ε_cone / (4 * (1 + ε_cone))) * |z.im| ≤ |w.im| := by
      have := abs_sub_abs_le_abs_sub z.im w.im; rw [abs_sub_comm] at him_d; nlinarith only [this, him_d]
    have hk : ε_cone / 2 + ε_cone / (4 * (1 + ε_cone)) < ε_cone * (1 - ε_cone / (4 * (1 + ε_cone))) := by
      have hpos : 0 < 4 * (1 + ε_cone) := by positivity
      have he1 : ε_cone * (1 - ε_cone / (4 * (1 + ε_cone))) -
          (ε_cone / 2 + ε_cone / (4 * (1 + ε_cone))) =
          ε_cone * (1 + ε_cone) / (4 * (1 + ε_cone)) := by field_simp [hpos.ne']; ring
      have hpos2 : 0 < ε_cone * (1 + ε_cone) / (4 * (1 + ε_cone)) := by positivity
      linarith only [he1, hpos2]
    have h3 : (ε_cone / 2 + ε_cone / (4 * (1 + ε_cone))) * |z.im| <
        ε_cone * ((1 - ε_cone / (4 * (1 + ε_cone))) * |z.im|) := by
      have := mul_lt_mul_of_pos_right hk him_pos; linarith only [this]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left h2 hε0.le))
  refine ⟨hstrict_cone, ?_, ?_⟩
  · have hpos : 0 < Ps ^ 2 / (8 * a ^ 12) := by positivity
    nlinarith only [hwn_lo, hzlo, hpos, show Ps ^ 2 / (4 * a ^ 12) = 2 * (Ps ^ 2 / (8 * a ^ 12)) by ring]
  · have hpos : 0 < Cstar * Ps ^ 2 := by positivity
    nlinarith only [hwn_hi, hzhi, hpos]

set_option maxHeartbeats 2500000 in
/-- **Theorem `upperbridgev4:rows` (paper lines 14211–14238)** for the constructed family:
for every `ν` in the near-equality range (`1 < ν⁻¹ < 1 + ε_*`), every fixed `C_* > 0`, `M > 0`,
and admissible pin weight `ω`, there exist `ε ∈ (0, 1/16]`, `C_N > 0`, and `β₀` such that for
all `β ≥ β₀`, on the narrower cone `|Re z| ≤ (ε / 2) |Im z|`, `Ps² / (4 a¹²) ≤ R = ‖z‖ ≤ C_* Ps²`,
for every `j ∈ {0, 1, 2}`:
1. For EVERY `h ∈ X²` (independent of `z`):
   - `‖∂_z^j [R · h](z)‖_{X²} ≤ C_N a²⁴ P⁻² R⁻ʲ ‖h‖`,
   - `∂_z^j [R · h](z) ∈ pairFormDomain ha` and
     `‖∂_z^j [R · h](z)‖_{Y₀} ≤ C_N a²⁴ P⁻¹ R⁻ʲ ‖h‖`,
   - `‖ℓ ∂_z^j [R · h](z)‖ ≤ C_N a²⁴ P⁻² R⁻ʲ ‖h‖` and
     `ℓ ∂_z^j [R · h](z) = ∂_z^j [ℓ R · h](z)`,
   - `∂_z^j W_h(z) ∈ pairFormDomain ha` and
     `‖∂_z^j W_h(z)‖_{Y₀} + ‖∂_z^j k_h(z)‖ + ‖∂_z^j v_h(z)‖ ≤ C_N a²⁴ P⁻¹ R⁻ʲ ‖h‖`.
2. (`upperbridgev4:prepared`) For any `Q : X² →L[ℂ] X²` with `‖Q‖ ≤ N_Q` and any `g ∈ X²` with
   `‖g‖ ≤ N_g * P⁻¹/²`, `‖∂_z^j (W_g, k_g, v_g)(z)‖_{Y₀ × ℂ²} ≤ C_N a²⁴ N_Q N_g P⁻³/² R⁻ʲ`.
3. (`upperbridgev4:burning` & `upperbridgev4:burning-pin`) For any `Q` with `‖Q‖ ≤ N_Q` and any
   `h₀ ∈ X`, `‖∂_z^j (W_b, k_b, v_b)(z)‖_{Y₀ × ℂ²} ≤ 20 C_N a²⁴ N_Q R⁻ʲ ‖h₀‖` and
   `‖∂_z^j [ℓ R · (Q C_r h₀)](z)‖ ≤ 20 C_N a²⁴ N_Q P⁻¹ R⁻ʲ ‖h₀‖`. -/
theorem upperbridgev4_rows_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν Cstar M : ℝ} {ω : ℝ → ℝ},
        1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 0 < Cstar → 0 < M →
        Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
        (∫ η, ω η * deriv innerTheta η ≠ 0) →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ε_cone C_N β₀ : ℝ,
          0 < ε_cone ∧ ε_cone ≤ 1 / 16 ∧ 0 < C_N ∧
          ∀ β ≥ β₀,
            let y := mZero K K' β ν
            let a := y.2.2.2.1
            let P := Pstar a
            let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
            let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
            ∃ (ha : 0 < a) (Pr : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
              (Ps : ℝ) (_ : 0 < Ps),
              let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
              Pr.E = profE K K' β ν y ∧
              Pr.μ = mMu K ν a y.2.2.1 ∧
              (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
              IsResolventOn 𝓛 (nonEig 𝓛) R ∧
              DifferentiableOn ℂ R (nonEig 𝓛) ∧
              IsOpen (nonEig 𝓛) ∧
              (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
                Ps = asmP K K' β ν y ξm) ∧
              Ps / 2 ≤ P ∧ P ≤ 2 * Ps ∧
              R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
              R10.pairFormDomain ha Fa ∧
              ∀ z : ℂ, |z.re| ≤ ε_cone / 2 * |z.im| →
                Ps ^ 2 / (4 * a ^ 12) ≤ ‖z‖ → ‖z‖ ≤ Cstar * Ps ^ 2 →
                z ∈ nonEig 𝓛 ∧
                ∀ j : ℕ, j ≤ 2 →
                  -- (1) General `h ∈ X²` bounds
                  (∀ h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                    let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w h
                    let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
                    let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                      fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
                    let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
                    ‖iteratedDeriv j f z‖ ≤ C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ ∧
                    R10.pairFormDomain ha (iteratedDeriv j f z) ∧
                    R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖ ∧
                    ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖ ≤
                      C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ ∧
                    R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z) =
                      iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z ∧
                    R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                    R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                      C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖) ∧
                  -- (2) `upperbridgev4:prepared`: any `Q` with `‖Q‖ ≤ N_Q`, any `g` with `‖g‖ ≤ N_g P^{-1/2}`
                  (∀ (Q : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
                      {N_Q N_g : ℝ}, 0 ≤ N_Q → 0 ≤ N_g → ‖Q‖ ≤ N_Q →
                      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                        ‖g‖ ≤ N_g / Real.sqrt P →
                        let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w (Q g)
                        let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
                        let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
                        let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
                        R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                        R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ +
                            ‖iteratedDeriv j vf z‖ ≤
                          C_N * a ^ 24 * N_Q * N_g / (P * Real.sqrt P) / ‖z‖ ^ j) ∧
                  -- (3) `upperbridgev4:burning` & `upperbridgev4:burning-pin`: any `Q` with `‖Q‖ ≤ N_Q`, any `h₀ ∈ X`
                  (∀ (Q : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
                      {N_Q : ℝ}, 0 ≤ N_Q → ‖Q‖ ≤ N_Q →
                      ∀ h₀ : Lp ℂ 2 (ouMeasure a),
                        let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                          fun w => R w (Q (R10.burnSource ν Pr h₀))
                        let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
                        let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
                        let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
                        R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                        R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ +
                            ‖iteratedDeriv j vf z‖ ≤
                          20 * C_N * a ^ 24 * N_Q / ‖z‖ ^ j * ‖h₀‖ ∧
                        ‖iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z‖ ≤
                          20 * C_N * a ^ 24 * N_Q / P / ‖z‖ ^ j * ‖h₀‖) := by
  obtain ⟨ε_star, hε_star, hinv_all⟩ := upperbridgev4_inverse_family hF
  refine ⟨ε_star, hε_star, fun {ν Cstar M ω} hL1 hL2 hCstar hM0 hω hωs hd₀ => ?_⟩
  obtain ⟨hν1, hν2, ε_cone, C_S, C_inv, β_inv, hεc_pos, hεc_16, _hCS0, hCinv0, hinv⟩ :=
    hinv_all hL1 hL2 hCstar
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let M₁ : ℝ := max M 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
  have hM_le_M₁ : M ≤ M₁ := le_max_left M 1
  obtain ⟨C_Fa, C_pin_c, β_ref, hCFa0, hCpinc0, href⟩ :=
    refCol_y0_pin_family hF hν1 hν2.le hM₁_ge1 hω hωs hd₀
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨β_H, hH_fam⟩ := high_coefficients_family hF
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 12 (by norm_num : (0 : ℝ) < 1)
  -- `δ_c = min (ε_cone / (4 (1 + ε_cone)²)) (1/4)`
  let δ_c : ℝ := min (ε_cone / (4 * (1 + ε_cone) ^ 2)) (1 / 4)
  have hδc0 : 0 < δ_c := lt_min (by positivity) (by norm_num)
  have hδc1 : δ_c ≤ 1 / 4 := min_le_right _ _
  -- Pure polynomial arithmetic constants (independent of `β`)
  let M_0 : ℝ := 4 * C_inv
  have hM0_pos : 0 < M_0 := by dsimp only [M_0]; positivity
  let K_re : ℝ := 8 * Cstar
  let K_f0 : ℝ := 2 * M_0 + 4 * (K_re + 400) * M_0 ^ 2
  let C_st0 : ℝ := 3 * Real.sqrt (Real.sqrt (4 * M_0 ^ 2 * (2 * K_f0 + M_0 ^ 2)))
  let C_E0 : ℝ := 9 * M_0
  -- Note: at `M_R = M_0 * a^24`, `K_f ≤ K_f0 * a^48`, so `4 M_R^2 (2 K_f + M_R^2) ≤ ... * a^96`,
  -- whose fourth root is `C_st0 * a^24`!
  let C_raw : ℝ := max (max M_0 (C_st0 + C_E0)) (C_pin_c * C_st0)
  let C_filt : ℝ := (C_st0 + C_E0) + (4 * C_Fa + 6) * (C_pin_c * C_st0)
  let C_base : ℝ := max C_raw C_filt + 1
  obtain ⟨C_N, hCN_def⟩ : ∃ x : ℝ, x = (2 / δ_c ^ 2) * C_base := ⟨_, rfl⟩
  have hCbase0 : 0 < C_base := by
    dsimp only [C_base, C_raw, C_filt, C_st0, C_E0, K_f0, M_0, K_re]; positivity
  have hCN0 : 0 < C_N := by rw [hCN_def]; positivity
  -- Thresholds for `mInv_IM_le` and `64 a¹² ≤ P`
  let B_12 : ℝ := 64 * 3 ^ 12 + 1
  let L_12 : ℝ := max (max L₁ 100) (2 * Real.log (B_12 + 1) + 10)
  let β_im : ℝ := max (16 * M₁ ^ 2 + 2 * |innerC0|) (Real.exp (384 * (M₁ + |innerC0|) + 6))
  let β_all : ℝ := max (max (max β_inv β_ref) (max β_Z β_R)) (max (max β_H β_im) (Real.exp L_12))
  refine ⟨hν1, hν2, ε_cone, C_N, β_all, hεc_pos, hεc_16, hCN0, fun β hβ => ?_⟩
  dsimp only [β_all, β_im] at hβ
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_inv, hβ_ref⟩, ⟨hβ_Z, hβ_R⟩⟩, ⟨⟨hβ_H, hβ_im1, hβ_im2⟩, hβ_L12⟩⟩ := hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, _, _, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, _, _, HR, hRd, hRo,
    ⟨ξm, hξm, hmax, hPs_eq⟩, hinv_z⟩ := hinv β hβ_inv
  obtain ⟨_, Ps_ref, _, ⟨ξm_ref, hξm_ref, hmax_ref, hPs_ref_eq⟩, h5e4, hP16, _, hP2Ps_ref, hPs2P_ref,
    haP, ha3_ref, _, hpin_nz, _, hpin_in_M₁, hpin_c_le, hFa_dom, hFa_y0_fn⟩ := href β hβ_ref
  obtain ⟨hy_spec, hy0⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, -⟩ := hR_fam β hβ_R ν hνI y hy_spec hy0
  obtain ⟨hco, -, -⟩ := hH_fam β hβ_H ν hνI
  have hPs_ref : Ps_ref = Ps := by
    rw [hPs_ref_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_ref ξm hξm) (hmax ξm_ref hξm_ref)]
  rw [hPs_ref] at hP2Ps_ref hPs2P_ref ha3_ref
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPs_half : Ps / 2 ≤ P := by linarith only [hPs2P_ref]
  have hFa_y0 : R10.y0Norm ha Pr P M₁ Fa ≤ C_Fa * P := hFa_y0_fn Pr hPE
  -- Pointwise bounds `E, F ≤ 73 P²` from `hco`
  have hmu_nn : 0 ≤ mMu K ν a y.2.2.1 := by rw [← hPμ]; exact hPμ0.1
  have hEb : ∀ x, Pr.E x ≤ 73 * P ^ 2 := fun x => by
    rw [hPE]; unfold profE
    have h1 := hco (max x 0) (le_max_right x 0)
    have h2 := mul_pos (Real.exp_pos (asmW K K' β ν y (max x 0)))
      (Fa_facts.fpos (max x 0) (le_max_right x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) ≤ 73 * Pstar a ^ 2
    linarith only [h1, h2, hmu_nn]
  have hFb : ∀ x, Pr.F x ≤ 73 * P ^ 2 := fun x => by
    rw [hPF x, profE]
    have h1 := hco (max x 0) (le_max_right x 0)
    have h2 := Real.exp_pos (asmW K K' β ν y (max x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) * asmF K K' β ν y (max x 0) ≤ 73 * Pstar a ^ 2
    linarith only [h1, h2, hmu_nn]
  -- `mInv_IM_le` on `obsStrip P M₁`
  have hβ0 : 0 < β := Fa_facts.hβ
  have hPβ : β ≤ P := by
    have h1 := (abs_le.mp Fa_facts.hPβ).1
    have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left Fa_facts.ha hβ0.le
    show β ≤ Pstar a; linarith only [h1, h2, hβ0]
  have hMa : 384 * (M₁ + |innerC0|) ≤ a ^ 2 := by
    have h1 : 384 * (M₁ + |innerC0|) + 6 ≤ Real.log β := by
      rw [← Real.exp_le_exp, Real.exp_log hβ0]; exact hβ_im2
    have haβ := (abs_le.mp Fa_facts.haβ).1
    have hll : Real.log (Real.log β) ≤ Real.log β - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [Fa_facts.hlog])
    have : 384 * (M₁ + |innerC0|) ≤ a := by linarith only [h1, haβ, hll]
    nlinarith only [this, ha1]
  have hmInv : ∀ x ∈ R10.obsStrip P M₁, Real.exp (a * x ^ 2 / 4) ≤ 3 * Real.sqrt P := fun x hx =>
    Fa_facts.mInv_IM_le (by linarith only [hM₁_ge1]) (hβ_im1.trans hPβ) hMa hx.1 hx.2
  -- `32 * a ^ 12 ≤ Ps` (so `2 * P ≤ Ps² / (8 a¹²)`, hence `‖w + P‖ ≥ ‖w‖ / 2` on the wide cone!)
  have h32a12 : 32 * a ^ 12 ≤ Ps := by
    have hlogP_ge : L_12 ≤ Real.log P :=
      ((Real.le_log_iff_exp_le hβ0).mpr hβ_L12).trans (Real.log_le_log hβ0 hPβ)
    have hL12_lo : L₁ ≤ Real.log P := ((le_max_left _ _).trans (le_max_left _ _)).trans hlogP_ge
    have hB12_pos : 0 < B_12 := by dsimp only [B_12]; positivity
    have hB12_e : B_12 ≤ Real.exp (Real.log P / 2) := by
      have h2 : 2 * Real.log (B_12 + 1) + 10 ≤ Real.log P := (le_max_right _ _).trans hlogP_ge
      calc B_12 ≤ B_12 + 1 := by linarith
        _ = Real.exp (Real.log (B_12 + 1)) := (Real.exp_log (by linarith only [hB12_pos])).symm
        _ ≤ Real.exp (Real.log P / 2) :=
            Real.exp_le_exp.mpr (by rw [le_div_iff₀ two_pos]; linarith only [h2])
    have hlp12 : Real.log P ^ 12 ≤ Real.exp (Real.log P / 2) := by
      simpa [one_mul] using hL₁ (Real.log P) hL12_lo
    have hB_P : B_12 * Real.log P ^ 12 ≤ P := by
      calc B_12 * Real.log P ^ 12 ≤ Real.exp (Real.log P / 2) * Real.exp (Real.log P / 2) :=
            mul_le_mul hB12_e hlp12 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (Real.log P) := by rw [← Real.exp_add]; congr 1; ring
        _ = P := Real.exp_log hP0
    have ha3P : a ≤ 3 * Real.log P := by
      have hP_lo := (Pstar_bounds ha1).1
      have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      have hexp : Real.exp (a / 2) ≤ P := by linarith only [hP_lo, mul_le_mul_of_nonneg_right hsa (Real.exp_pos (a / 2)).le]
      have hlg := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlg; linarith only [hlg, ha]
    have ha12 : a ^ 12 ≤ 3 ^ 12 * Real.log P ^ 12 := by
      calc a ^ 12 ≤ (3 * Real.log P) ^ 12 := pow_le_pow_left₀ ha.le ha3P 12
        _ = 3 ^ 12 * Real.log P ^ 12 := by ring
    have h64P : 64 * a ^ 12 ≤ P := by
      have h64 : 64 * 3 ^ 12 ≤ B_12 := by dsimp only [B_12]; norm_num
      calc 64 * a ^ 12 ≤ 64 * (3 ^ 12 * Real.log P ^ 12) := mul_le_mul_of_nonneg_left ha12 (by norm_num)
        _ = (64 * 3 ^ 12) * Real.log P ^ 12 := by ring
        _ ≤ B_12 * Real.log P ^ 12 := mul_le_mul_of_nonneg_right h64 (by positivity)
        _ ≤ P := hB_P
    linarith only [h64P, hP2Ps_ref]
  -- Open wider cone `U_wide`
  let U_wide : Set ℂ :=
    {w : ℂ | |w.re| < ε_cone * |w.im| ∧ Ps ^ 2 / (8 * a ^ 12) < ‖w‖ ∧ ‖w‖ < 2 * Cstar * Ps ^ 2}
  have hU_open : IsOpen U_wide :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re)
      (continuous_const.mul (continuous_abs.comp Complex.continuous_im))).inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hU_sub : U_wide ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    fun w hw => (hinv_z w hw.1.le hw.2.1.le hw.2.2.le).2.2.1
  have hPne : ∀ w ∈ U_wide, w + (P : ℂ) ≠ 0 := fun w hw => by
    have h2P : 2 * P ≤ Ps ^ 2 / (8 * a ^ 12) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * P * (8 * a ^ 12) ≤ 2 * (2 * Ps) * (8 * a ^ 12) := by
            nlinarith only [hP2Ps_ref, pow_nonneg ha.le 12]
        _ = (32 * a ^ 12) * Ps := by ring
        _ ≤ Ps * Ps := mul_le_mul_of_nonneg_right h32a12 hPs0.le
        _ = Ps ^ 2 := by ring
    have hden : ‖w‖ / 2 ≤ ‖w + (P : ℂ)‖ := by
      have h1 : ‖w‖ - ‖(P : ℂ)‖ ≤ ‖w + (P : ℂ)‖ := by
        have := norm_sub_norm_le w (-(P : ℂ)); simpa only [sub_neg_eq_add, norm_neg] using this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0] at h1
      linarith only [h1, h2P, hw.2.1]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith only [hw.2.1, show (0 : ℝ) < Ps ^ 2 / (8 * a ^ 12) by positivity]) hden)
  -- Uniform `j = 0` bounds on `U_wide` for any `h : X²`
  have hWide_bd : ∀ w ∈ U_wide, ∀ h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ‖R w h‖ ≤ C_base * a ^ 24 / P ^ 2 * ‖h‖ ∧
      R10.stripSup ha P M₁ (R w h) ≤ C_st0 * a ^ 24 / P * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w h).1‖ ≤
        C_E0 * a ^ 24 / P * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w h)‖ ≤ C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ ∧
      R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w h)) ≤
        (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w h)).1‖ ≤
        (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ ∧
      ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)‖ ≤ 2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ ∧
      ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w h)‖ ≤ 2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by
    intro w hw h
    have hwR := hU_sub hw
    have hRw := (hinv_z w hw.1.le hw.2.1.le hw.2.2.le).2.2.2.2.2
    have hUn : ‖R w h‖ ≤ (M_0 * a ^ 24) / P ^ 2 * ‖h‖ := by
      have h1 : ‖R w h‖ ≤ (C_inv * a ^ 24 / Ps ^ 2) * ‖h‖ :=
        ((R w).le_opNorm h).trans (mul_le_mul_of_nonneg_right hRw (norm_nonneg h))
      have hP4 : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hP2Ps_ref, hP0, hPs0]
      have h2 : C_inv * a ^ 24 / Ps ^ 2 ≤ (4 * C_inv * a ^ 24) / P ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hPs0) (sq_pos_of_pos hP0)]
        have h3 := mul_le_mul_of_nonneg_left hP4 (show 0 ≤ C_inv * a ^ 24 by positivity)
        linarith only [h3, show C_inv * a ^ 24 * (4 * Ps ^ 2) = 4 * C_inv * a ^ 24 * Ps ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [M_0]; linarith only [h2,
        show 4 * C_inv * a ^ 24 / P ^ 2 = 4 * C_inv * a ^ 24 / P ^ 2 by ring]) (norm_nonneg h))
    have hwre : |w.re| ≤ K_re * P ^ 2 := by
      have h1 : |w.re| ≤ 2 * Cstar * Ps ^ 2 := (Complex.abs_re_le_norm w).trans hw.2.2.le
      have hPs4 : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hPs2P_ref, hP0, hPs0]
      dsimp only [K_re]; nlinarith only [h1, hPs4, hCstar]
    let Uw : (ouDomain ha).prod (ouDomain ha) := ⟨R w h, HR.mem w hwR h⟩
    have hUw_eq : w • (Uw : _) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) Uw = h :=
      HR.right w hwR h
    obtain ⟨hdom, hst, hSE, _, hpin⟩ := upperbridge_real_form_at Pr ha ha1 hν1 hν2.le hν0 hPμ0.1 hPμ0.2
      hP1 haP (by dsimp only [K_re]; positivity) (by positivity) hCpinc0 hω hωs hEb hFb
      hmInv hpin_in_M₁ hpin_c_le hwre Uw hUw_eq hUn
    have ha24_1 : 1 ≤ a ^ 24 := one_le_pow₀ ha1
    have hKf_le : 2 * (M_0 * a ^ 24) + 4 * (K_re + 400) * (M_0 * a ^ 24) ^ 2 ≤ K_f0 * a ^ 48 := by
      dsimp only [K_f0]
      have h1 : a ^ 24 ≤ a ^ 48 := pow_le_pow_right₀ ha1 (by norm_num)
      have h2 : (M_0 * a ^ 24) ^ 2 = M_0 ^ 2 * a ^ 48 := by ring
      rw [h2]; nlinarith only [h1, hM0_pos, hCstar, sq_nonneg M_0]
    have hCst_le : 3 * Real.sqrt (Real.sqrt (4 * (M_0 * a ^ 24) ^ 2 *
          (2 * (2 * (M_0 * a ^ 24) + 4 * (K_re + 400) * (M_0 * a ^ 24) ^ 2) + (M_0 * a ^ 24) ^ 2))) ≤
        C_st0 * a ^ 24 := by
      have hrad : 4 * (M_0 * a ^ 24) ^ 2 *
            (2 * (2 * (M_0 * a ^ 24) + 4 * (K_re + 400) * (M_0 * a ^ 24) ^ 2) + (M_0 * a ^ 24) ^ 2) ≤
          4 * M_0 ^ 2 * (2 * K_f0 + M_0 ^ 2) * (a ^ 24) ^ 4 := by
        have h1 : 2 * (2 * (M_0 * a ^ 24) + 4 * (K_re + 400) * (M_0 * a ^ 24) ^ 2) + (M_0 * a ^ 24) ^ 2 ≤
            (2 * K_f0 + M_0 ^ 2) * a ^ 48 := by
          have h2 : (M_0 * a ^ 24) ^ 2 = M_0 ^ 2 * a ^ 48 := by ring
          linarith only [hKf_le, h2]
        calc 4 * (M_0 * a ^ 24) ^ 2 *
              (2 * (2 * (M_0 * a ^ 24) + 4 * (K_re + 400) * (M_0 * a ^ 24) ^ 2) + (M_0 * a ^ 24) ^ 2)
            ≤ 4 * (M_0 * a ^ 24) ^ 2 * ((2 * K_f0 + M_0 ^ 2) * a ^ 48) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * M_0 ^ 2 * (2 * K_f0 + M_0 ^ 2) * (a ^ 24) ^ 4 := by ring
      calc _ ≤ 3 * Real.sqrt (Real.sqrt (4 * M_0 ^ 2 * (2 * K_f0 + M_0 ^ 2) * (a ^ 24) ^ 4)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrad)) (by norm_num)
        _ = C_st0 * a ^ 24 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg _),
              show (a ^ 24) ^ 4 = ((a ^ 24) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
              Real.sqrt_sq (pow_nonneg ha.le 24)]
            dsimp only [C_st0]; ring
    have hst' : R10.stripSup ha P M₁ (R w h) ≤ C_st0 * a ^ 24 / P * ‖h‖ :=
      hst.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCst_le hP0.le) (norm_nonneg h))
    have hSE' : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w h).1‖ ≤
        C_E0 * a ^ 24 / P * ‖h‖ := by
      dsimp only [C_E0]; exact hSE.trans (le_of_eq (by ring))
    have hpin' : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w h)‖ ≤ C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ :=
      hpin.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith only [hCst_le, hCpinc0]) (sq_nonneg P)) (norm_nonneg h))
    -- Rational filter ratios `‖P / (w + P)‖ ≤ 2` and `‖w * P / (w + P)‖ ≤ 2 P` on `U_wide`
    have h2P_w : 2 * P ≤ ‖w‖ := by
      have h1 : 2 * P ≤ Ps ^ 2 / (8 * a ^ 12) := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * P * (8 * a ^ 12) ≤ 2 * (2 * Ps) * (8 * a ^ 12) := by nlinarith only [hP2Ps_ref, pow_nonneg ha.le 12]
          _ = (32 * a ^ 12) * Ps := by ring
          _ ≤ Ps * Ps := mul_le_mul_of_nonneg_right h32a12 hPs0.le
          _ = Ps ^ 2 := by ring
      linarith only [h1, hw.2.1]
    have hden : ‖w‖ / 2 ≤ ‖w + (P : ℂ)‖ := by
      have h1 : ‖w‖ - ‖(P : ℂ)‖ ≤ ‖w + (P : ℂ)‖ := by
        have := norm_sub_norm_le w (-(P : ℂ)); simpa only [sub_neg_eq_add, norm_neg] using this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0] at h1
      linarith only [h1, h2P_w]
    have hwpos : 0 < ‖w‖ := by linarith only [h2P_w, hP0]
    have hden_pos : 0 < ‖w + (P : ℂ)‖ := by linarith only [hden, hwpos]
    have hrat_k : ‖(P : ℂ) / (w + (P : ℂ))‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_le_iff₀ hden_pos]
      linarith only [hden, h2P_w, hP0]
    have hrat_v : ‖w * ((P : ℂ) / (w + (P : ℂ)))‖ ≤ 2 * P := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
        ← mul_div_assoc, div_le_iff₀ hden_pos]
      nlinarith only [hden, hP0, hwpos]
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)‖ ≤
        2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (w + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w h)‖
          ≤ 2 * (C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) := mul_le_mul hrat_k hpin' (norm_nonneg _) zero_le_two
        _ = 2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ := by ring
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w h)‖ ≤
        2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by
      unfold R10.filterV R10.filterK
      rw [← mul_assoc, norm_mul]
      calc ‖w * ((P : ℂ) / (w + (P : ℂ)))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w h)‖
          ≤ (2 * P) * (C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) :=
            mul_le_mul hrat_v hpin' (norm_nonneg _) (by positivity)
        _ = 2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by field_simp [hP0.ne']
    have hFa_st : R10.stripSup ha P M₁ Fa ≤ C_Fa * P := by
      unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, show (0 : ℝ) ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ by positivity]
    have hFa_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
      unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, R10.stripSup_nonneg ha P M₁ Fa]
    have hWst : R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w h)) ≤
        (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ := by
      unfold R10.filterW
      have h1 := R10.stripSup_sub_le (M := M₁) hP0 hdom
        (hFa_dom.smul (R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)))
      have h2 := R10.stripSup_smul_le (M := M₁) hP0 (R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)) hFa_dom
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)‖ * R10.stripSup ha P M₁ Fa ≤
          2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by
        calc _ ≤ (2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) * (C_Fa * P) :=
              mul_le_mul hk_bd hFa_st (R10.stripSup_nonneg _ _ _ _) (by positivity)
          _ = 2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by field_simp [hP0.ne']
      linarith only [h1, h2, h3, hst',
        show C_st0 * a ^ 24 / P * ‖h‖ + 2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ =
          (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ by ring]
    have hWE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w h)).1‖ ≤
        (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ := by
      unfold R10.filterW
      have hsub : ((R w h) - R10.filterK ha ω P (asmW' K K' β ν y) w (R w h) • Fa).1 =
          (R w h).1 - R10.filterK ha ω P (asmW' K K' β ν y) w (R w h) • Fa.1 := rfl
      rw [hsub, map_sub, map_smul]
      have htri : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w h).1 -
            R10.filterK ha ω P (asmW' K K' β ν y) w (R w h) •
              (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w h).1‖ +
            ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)‖ *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by
        simpa only [norm_smul] using norm_sub_le
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w h).1)
          (R10.filterK ha ω P (asmW' K K' β ν y) w (R w h) •
            (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w h)‖ *
          (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
          2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by
        calc _ ≤ (2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) * (C_Fa * P) :=
              mul_le_mul hk_bd hFa_E (by positivity) (by positivity)
          _ = 2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by field_simp [hP0.ne']
      have h4 := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      linarith only [h4, hSE', h3,
        show C_E0 * a ^ 24 / P * ‖h‖ + 2 * C_Fa * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ =
          (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ by ring]
    have hM0_le_base : M_0 ≤ C_base :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (by dsimp only [C_base]; linarith))
    refine ⟨hUn.trans (by gcongr), hst', hSE', hpin', hWst, hWE, hk_bd, hv_bd⟩
  -- Monotonicity of `y0Norm` from `M₁` down to `M`
  have hM_mono : ∀ V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a), R10.pairFormDomain ha V →
      R10.y0Norm ha Pr P M V ≤ R10.y0Norm ha Pr P M₁ V := fun V hV => by
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M V ≤ R10.stripSup ha P M₁ V :=
      R10.stripSup_le (R10.stripSup_nonneg ha P M₁ V) fun x hx => by
        have hx1 : x ∈ R10.obsStrip P M₁ :=
          ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le_M₁ (Real.log_nonneg hP1))⟩
        exact ⟨R10.norm_ouRep_fst_le_stripSup hP0 hV hx1, R10.norm_ouRep_snd_le_stripSup hP0 hV hx1⟩
    linarith only [hs]
  -- Operator norm bound on `burnSource ν Pr`: `‖C_r h₀‖ ≤ 20 * P * ‖h₀‖`
  have hCr_op : ∀ h₀ : Lp ℂ 2 (ouMeasure a), ‖R10.burnSource ν Pr h₀‖ ≤ 20 * P * ‖h₀‖ := fun h₀ => by
    have hSE_op : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h₀‖ ≤ 9 * P * ‖h₀‖ :=
      norm_mult_op_le_of_bound (by positivity) Pr.SE (fun x _ => by
        show |Real.sqrt (Pr.E x)| ≤ 9 * P
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
        exact (hEb x).trans (by nlinarith only [sq_nonneg P])) h₀
    have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
    have h1 : ‖(R10.burnSource ν Pr h₀).1‖ ≤ 20 * P * ‖h₀‖ := by
      show ‖-(Pr.SE.op h₀)‖ ≤ _
      rw [norm_neg]; linarith only [hSE_op, mul_nonneg hP0.le (norm_nonneg h₀)]
    have h2 : ‖(R10.burnSource ν Pr h₀).2‖ ≤ 20 * P * ‖h₀‖ := by
      rw [R10.burnSource_snd, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      calc ν⁻¹ * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h₀‖
          ≤ 2 * (9 * P * ‖h₀‖) := mul_le_mul hνi hSE_op (norm_nonneg _) zero_le_two
        _ ≤ 20 * P * ‖h₀‖ := by nlinarith only [hP0, norm_nonneg h₀]
    exact max_le h1 h2
  -- Return the witness on the narrower cone!
  refine ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPF, HR, hRd, hRo, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hPs_half, hP2Ps_ref, hpin_nz, hFa_dom, fun z hcone hzlo hzhi => ?_⟩
  obtain ⟨_, hdisc⟩ := upperbridge_cone_disc hεc_pos hPs0 ha hCstar hcone hzlo hzhi
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
  have hrz_pos : 0 < δ_c * ‖z‖ := mul_pos hδc0 hzpos
  have hzU : z ∈ U_wide := hdisc (mem_closedBall_self hrz_pos.le)
  have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hU_sub hzU
  refine ⟨hzR, fun j hj => ?_⟩
  -- Cauchy factorial-radius factor `(j! : ℝ) / (δ_c * ‖z‖)^j ≤ (2 / δ_c^2) / ‖z‖^j` for `j ≤ 2`
  have hcau : (j.factorial : ℝ) / (δ_c * ‖z‖) ^ j ≤ (2 / δ_c ^ 2) / ‖z‖ ^ j := by
    have hfac : (j.factorial : ℝ) ≤ 2 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [Nat.factorial]
    have hδj : δ_c ^ 2 ≤ δ_c ^ j := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [pow_zero]; nlinarith only [hδc0, hδc1]
      · rw [pow_one]; nlinarith only [hδc0, hδc1]
      · exact le_rfl
    rw [mul_pow, ← div_div, div_le_div_iff_of_pos_right (pow_pos hzpos j)]
    exact div_le_div₀ zero_le_two hfac (pow_pos hδc0 2) hδj
  -- (1) General `h ∈ X²` bounds via `resolvent_cauchy_deriv_bounds` & `filtered_cauchy_deriv_bounds`
  have hgen : ∀ h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w h
      let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
      let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
        fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
      let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
      ‖iteratedDeriv j f z‖ ≤ C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ ∧
      R10.pairFormDomain ha (iteratedDeriv j f z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖ ≤
        C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ ∧
      R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z) =
        iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z ∧
      R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
        C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖ := by
    intro h f kf Wf vf
    have hRd_U : DifferentiableOn ℂ R U_wide := hRd.mono hU_sub
    obtain ⟨h1, h2, _, _, h3, h4, h5⟩ := resolvent_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0
      hP0 hω hωs hrz_pos HR hU_open hU_sub hRd_U hdisc (g := h)
      (B_amb := C_base * a ^ 24 / P ^ 2 * ‖h‖)
      (B_sup := C_st0 * a ^ 24 / P * ‖h‖)
      (B_E := C_E0 * a ^ 24 / P * ‖h‖)
      (B_pin := C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖)
      (by positivity) (by dsimp only [C_st0]; positivity) (by dsimp only [C_E0]; positivity)
      (by dsimp only [C_st0]; positivity)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.2.1) j
    obtain ⟨h6, _, _, _, _, _, h7⟩ := filtered_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0
      hP0 hω hωs hrz_pos HR hU_open hU_sub hRd_U hPne hFa_dom hdisc (g := h)
      (B_Wsup := (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖)
      (B_WE := (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖)
      (B_k := 2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖)
      (B_v := 2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖)
      (by dsimp only [C_st0]; positivity) (by dsimp only [C_E0, C_st0]; positivity)
      (by dsimp only [C_st0]; positivity) (by dsimp only [C_st0]; positivity)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.2.2.1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.2.2.2.1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.2.2.2.2.1)
      (fun w hw => (hWide_bd w (hdisc (sphere_subset_closedBall hw)) h).2.2.2.2.2.2.2) j
    have hCstE_le : C_st0 + C_E0 ≤ C_base :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (by dsimp only [C_base]; linarith))
    have hCpin_le : C_pin_c * C_st0 ≤ C_base :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (by dsimp only [C_base]; linarith))
    have hCfilt_le : C_filt ≤ C_base := (le_max_right _ _).trans (by dsimp only [C_base]; linarith)
    have h1_P : 1 / P ≤ 1 := (div_le_one hP0).mpr hP1
    have hsum_filt : (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
        (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
        2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ +
        2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ ≤ C_base * a ^ 24 / P * ‖h‖ := by
      have hkP : 2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ ≤
          2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by
        have h0 : 0 ≤ 2 * C_pin_c * C_st0 * a ^ 24 * ‖h‖ := by dsimp only [C_st0]; positivity
        calc _ = (2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖) * (1 / P) := by ring
          _ ≤ (2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖) * 1 :=
              mul_le_mul_of_nonneg_left h1_P (by dsimp only [C_st0]; positivity)
          _ = _ := mul_one _
      have htot_le : (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
          (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
          2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ +
          2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ ≤ C_filt * a ^ 24 / P * ‖h‖ := by
        have hrem : 0 ≤ 2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ := by dsimp only [C_st0]; positivity
        dsimp only [C_filt]
        linarith only [hrem,
          show (C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
              (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
              2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ +
              2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ +
              2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖ =
            (C_st0 + C_E0 + (4 * C_Fa + 6) * (C_pin_c * C_st0)) * a ^ 24 / P * ‖h‖ by ring]
      have hle_b : C_filt * a ^ 24 / P * ‖h‖ ≤ C_base * a ^ 24 / P * ‖h‖ := by gcongr
      linarith only [hkP, htot_le, hle_b]
    refine ⟨?_, h2, ?_, ?_, h5, h6, ?_⟩
    · calc ‖iteratedDeriv j f z‖
          ≤ ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_base * a ^ 24 / P ^ 2 * ‖h‖) := by
            linarith only [h1, show (j.factorial : ℝ) * (C_base * a ^ 24 / P ^ 2 * ‖h‖) / (δ_c * ‖z‖) ^ j =
              ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_base * a ^ 24 / P ^ 2 * ‖h‖) by ring]
        _ ≤ ((2 / δ_c ^ 2) / ‖z‖ ^ j) * (C_base * a ^ 24 / P ^ 2 * ‖h‖) :=
            mul_le_mul_of_nonneg_right hcau (by positivity)
        _ = C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ := by rw [hCN_def]; ring
    · refine (hM_mono _ h2).trans ?_
      calc R10.y0Norm ha Pr P M₁ (iteratedDeriv j f z)
          ≤ ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * ((C_st0 + C_E0) * a ^ 24 / P * ‖h‖) := by
            linarith only [h3,
              show (j.factorial : ℝ) * (C_st0 * a ^ 24 / P * ‖h‖ + C_E0 * a ^ 24 / P * ‖h‖) / (δ_c * ‖z‖) ^ j =
                ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * ((C_st0 + C_E0) * a ^ 24 / P * ‖h‖) by ring]
        _ ≤ ((2 / δ_c ^ 2) / ‖z‖ ^ j) * (C_base * a ^ 24 / P * ‖h‖) :=
            mul_le_mul hcau (by gcongr) (by dsimp only [C_st0, C_E0]; positivity) (by positivity)
        _ = C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖ := by rw [hCN_def]; ring
    · calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖
          ≤ ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) := by
            linarith only [h4,
              show (j.factorial : ℝ) * (C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) / (δ_c * ‖z‖) ^ j =
                ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖) by ring]
        _ ≤ ((2 / δ_c ^ 2) / ‖z‖ ^ j) * (C_base * a ^ 24 / P ^ 2 * ‖h‖) :=
            mul_le_mul hcau (by gcongr) (by dsimp only [C_st0]; positivity) (by positivity)
        _ = C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖h‖ := by rw [hCN_def]; ring
    · have hmonoW := hM_mono _ h6
      have h7' : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
          ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_base * a ^ 24 / P * ‖h‖) := by
        have hstep : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
            ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) *
              ((C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ +
                2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖) := by
          linarith only [hmonoW, h7,
            show (j.factorial : ℝ) * ((C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ +
                2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖) / (δ_c * ‖z‖) ^ j =
              ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) *
                ((C_st0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                  (C_E0 + 2 * C_Fa * C_pin_c * C_st0) * a ^ 24 / P * ‖h‖ +
                  2 * C_pin_c * C_st0 * a ^ 24 / P ^ 2 * ‖h‖ +
                  2 * C_pin_c * C_st0 * a ^ 24 / P * ‖h‖) by ring]
        exact hstep.trans (mul_le_mul_of_nonneg_left hsum_filt (by positivity))
      calc R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖
          ≤ ((j.factorial : ℝ) / (δ_c * ‖z‖) ^ j) * (C_base * a ^ 24 / P * ‖h‖) := h7'
        _ ≤ ((2 / δ_c ^ 2) / ‖z‖ ^ j) * (C_base * a ^ 24 / P * ‖h‖) :=
            mul_le_mul_of_nonneg_right hcau (by positivity)
        _ = C_N * a ^ 24 / P / ‖z‖ ^ j * ‖h‖ := by rw [hCN_def]; ring
  refine ⟨hgen, ?_, ?_⟩
  · -- (2) `upperbridgev4:prepared`
    intro Q N_Q N_g hNQ0 hNg0 hQn g hg
    obtain ⟨_, _, _, _, _, hdomW, hfilt⟩ := hgen (Q g)
    have hQgn : ‖Q g‖ ≤ N_Q * (N_g / Real.sqrt P) :=
      (Q.le_opNorm g).trans (mul_le_mul hQn hg (norm_nonneg g) hNQ0)
    refine ⟨hdomW, hfilt.trans ?_⟩
    calc C_N * a ^ 24 / P / ‖z‖ ^ j * ‖Q g‖
        ≤ C_N * a ^ 24 / P / ‖z‖ ^ j * (N_Q * (N_g / Real.sqrt P)) :=
          mul_le_mul_of_nonneg_left hQgn (by positivity)
      _ = C_N * a ^ 24 * N_Q * N_g / (P * Real.sqrt P) / ‖z‖ ^ j := by ring
  · -- (3) `upperbridgev4:burning` & `upperbridgev4:burning-pin`
    intro Q N_Q hNQ0 hQn h₀
    obtain ⟨_, _, _, hpin, hpin_eq, hdomW, hfilt⟩ := hgen (Q (R10.burnSource ν Pr h₀))
    have hQbn : ‖Q (R10.burnSource ν Pr h₀)‖ ≤ N_Q * (20 * P * ‖h₀‖) :=
      (Q.le_opNorm _).trans (mul_le_mul hQn (hCr_op h₀) (norm_nonneg _) hNQ0)
    refine ⟨hdomW, hfilt.trans ?_, ?_⟩
    · calc C_N * a ^ 24 / P / ‖z‖ ^ j * ‖Q (R10.burnSource ν Pr h₀)‖
          ≤ C_N * a ^ 24 / P / ‖z‖ ^ j * (N_Q * (20 * P * ‖h₀‖)) :=
            mul_le_mul_of_nonneg_left hQbn (by positivity)
        _ = 20 * C_N * a ^ 24 * N_Q / ‖z‖ ^ j * ‖h₀‖ := by field_simp [hP0.ne']
    · rw [← hpin_eq]
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j (fun w => R w (Q (R10.burnSource ν Pr h₀))) z)‖
          ≤ C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * ‖Q (R10.burnSource ν Pr h₀)‖ := hpin
        _ ≤ C_N * a ^ 24 / P ^ 2 / ‖z‖ ^ j * (N_Q * (20 * P * ‖h₀‖)) :=
            mul_le_mul_of_nonneg_left hQbn (by positivity)
        _ = 20 * C_N * a ^ 24 * N_Q / P / ‖z‖ ^ j * ‖h₀‖ := by field_simp [hP0.ne']

end UpperBridgeRows

end ThermoBlowup.BurnRows
