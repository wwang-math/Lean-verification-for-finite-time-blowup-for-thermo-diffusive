/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row of the constructed family, part 3: existence of the data
(`weakRowData_exists`), from the stable eigenvalue of Theorem `pocketv4:two`, the projection bound
of Proposition `centralprojv4:resolvent`, a real normalized eigenvector (`real_eigvec_rank_one`),
the dual row of the rank-one projection and the classical adjoint densities.
-/
import ThermoBlowup.ActualW2

open MeasureTheory Set Filter Topology Metric ComplexConjugate

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The actual weak row exists** for all large `β`, with `‖ψ_s‖ ≤ K_w(a + 1)¹⁸`, `λ_s < 0` and
`|λ_s| ≤ 3a⁴/((1 - ν)P_s)`, `P_s/P_*(a) → 1`. -/
theorem weakRowData_exists (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) (Ps : ℝ),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧
        0 < Ps ∧ |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        |lamS| ≤ 3 * (mZero K K' β ν).2.2.2.1 ^ 4 / ((1 - ν) * Ps) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨Kc, hKc, β₂, hcp⟩ :=
    centralprojv4_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  refine ⟨Kc / 3, by positivity, max (max β₁ β₂) (max βZ βA), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβZ, hβA⟩ := hβ
  obtain ⟨ha, P, R₁, Ps, lamS, lamA, hPE, hPμ, hPF, hPs0, hratio, HR₁, hwS, hlamS0, hlamS, hSs,
    hranks, hdS, -, -, -, -, -, -, -, -, hlS, -, -⟩ := hpk β hβ₁
  obtain ⟨ha₂, P₂, Γ₂, Φ₂, R₂, Ps₂, hPs₂, hP₂E, hP₂μ, hP₂F, -, -, HR₂, -, -, -, -, hPis, -⟩ :=
    hcp β hβ₂
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have FA := hAf β hβA ν hνI _ hy hy0
  have hL₂ := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P₂) (P₂ := P)
    (by rw [hP₂E, hPE]) (funext fun x => by rw [hP₂F x, hPF x]) (by rw [hP₂μ, hPμ])
  rw [hL₂] at HR₂
  -- the canonical resolvent
  obtain ⟨R₀, H₀, hR₀d, -, -⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))
  set z₀ := pocketZ0 (mZero K K' β ν).2.2.2.1 ν with hz₀
  set rs := 1 / 4 * ‖z₀‖ with hrs
  have hrs0 : 0 ≤ rs := by positivity
  have hRc : ContinuousOn R₀ (sphere z₀ rs) := hR₀d.continuousOn.mono hSs
  have hPi₁ : rieszP R₁ z₀ rs = rieszP R₀ z₀ rs := rieszP_congr_res HR₁ H₀ hrs0 hSs
  have hPi₂ : rieszP R₂ z₀ rs = rieszP R₀ z₀ rs := rieszP_congr_res HR₂ H₀ hrs0 hSs
  have hrank₀ : Module.finrank ℂ (LinearMap.range (rieszP R₀ z₀ rs :
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
    rw [← hPi₁]; exact hranks
  have hnorm₀ : ‖rieszP R₀ z₀ rs‖ ≤ Kc / 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 := by
    rw [← hPi₂]
    refine hPis.trans (le_of_eq ?_)
    ring
  -- a real normalized eigenvector
  obtain ⟨w, hw0, hwe⟩ := hwS
  obtain ⟨φ, hφ0, hφn, hφr, hφe, hφfix⟩ := real_eigvec_rank_one ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)) H₀ hrs0 hSs hRc hrank₀
    (lam := lamS) hdS w hw0 hwe
  -- the dual row
  obtain ⟨ψ, hψ1, hPi, hψn⟩ := rank_one_dual (rieszP R₀ z₀ rs) hrank₀ hφ0 hφfix
  have hψn' : ‖ψ‖ ≤ Kc / 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 := by
    rw [hφn, div_one] at hψn
    exact hψn.trans hnorm₀
  have hψe := row_eigen_of_rank_one (T := coupledLin ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) H₀ hrs0 hSs hRc φ ψ hφe hφ0 hPi
  have hreal := coupled_row_real ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
    (P.Rm (ν := ν) (by linarith)) H₀ hrs0 hSs hRc φ ψ hφe hφ0 hφr hdS hPi hψ1
  -- the continuous coefficients and the classical densities
  have hPEc : Continuous P.E := by rw [hPE]; exact profE_continuous FA
  have hPFc : Continuous P.F := by
    have e : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext hPF
    rw [e]; exact profEF_continuous FA
  have hVc : Continuous P.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous P.Bm.f := hPFc.neg
  have hCc : Continuous (P.Cm (ν := ν) (by linarith)).f := continuous_const.mul hPEc
  have hRrc : Continuous (P.Rm (ν := ν) (by linarith)).f := continuous_const.mul hPFc
  obtain ⟨wu, wv, hrep, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ :=
    adjoint_row_classical ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) hVc hBc hCc hRrc ψ (lamS : ℂ) hψe
  obtain ⟨hwu, hwv⟩ := row_density_real ψ hrep hreal
  have hla : |lamS| ≤ (mZero K K' β ν).2.2.2.1 / 16 := by
    have : 0 < (mZero K K' β ν).2.2.2.1 := ha
    linarith
  have hsize : |lamS| ≤ 3 * (mZero K K' β ν).2.2.2.1 ^ 4 / ((1 - ν) * Ps) := by
    have ha4 : 0 < (mZero K K' β ν).2.2.2.1 ^ 4 := by positivity
    have hD : 0 < (1 - ν) * Ps := by positivity
    have h1 := (abs_le.mp hlamS).1
    have hneg : lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≥ -(3 / 2) := by linarith
    rw [abs_of_neg hlamS0, le_div_iff₀ hD]
    have e : lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) *
        (mZero K K' β ν).2.2.2.1 ^ 4 = lamS * ((1 - ν) * Ps) := by field_simp
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt (show -(3 / 2 : ℝ) - 1 / 2 <
      lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) by linarith)) ha4.le
    nlinarith
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, Ps,
    ⟨hPE, hPμ, hPF, hφe, hφn, hφr, hψ1, hψe, hreal, hPEc, hPFc, hla, hrep, hwu, hwv, hDu0, hDv0,
      hWuc, hWvc, hDuc, hDvc, fun x hx => ?_⟩, hψn', hlamS0, hPs0, hratio, hsize⟩
  obtain ⟨h1, h2, h3, h4⟩ := hode x hx
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [Complex.conj_ofReal] at h3; exact h3
  · rw [Complex.conj_ofReal] at h4; exact h4

end ThermoBlowup
