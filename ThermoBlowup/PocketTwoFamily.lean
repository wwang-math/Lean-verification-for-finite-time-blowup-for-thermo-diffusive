/-
Copyright (c) 2026. All rights reserved.

# Theorem `pocketv4:two` for the constructed family

Fix `ν ∈ [1/2, 1)`, `N₀ ≥ N₀*`, `0 < ρ ≤ 1/32` and `ε > 0`. For all large `β` the central cluster
of the coupled operator `𝓛` (its eigenvalues in `|z| < ρa`) consists of exactly two distinct real,
algebraically simple eigenvalues (`pocketv4_two_family`):

* `λ_s < 0`, the only eigenvalue in the weak disc `|z - z₀| < |z₀|/4`, with rank-one Riesz
  projection and `|λ_s(1 - ν)P/a⁴ + 1| ≤ ε`, i.e. `λ_s = -a⁴/((1 - ν)P)(1 + o(1))`;
* `λ_amp`, the only eigenvalue in the pocket disc `|z| < 2aN₀/ℰ_a`, with rank-one Riesz projection
  and `|λ_amp| < 2aN₀/ℰ_a ≤ 12N₀a²/P`.

The counts come from the `det₂`-free formula with model winding (`pocketv4_two_ranks_family`: weak
disc `0 + 0 + 1`, pocket disc `1 + 1 - 1`), reality from conjugation symmetry and uniqueness in a
real-centred disc, and the exhaustion of the cluster from the rank two of Theorem `centralv4:two`.
-/
import ThermoBlowup.PocketTraceCount
import ThermoBlowup.PocketTwoAt

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

set_option maxHeartbeats 4000000 in
/-- **Theorem `pocketv4:two` for the constructed family**: fix `ν ∈ [1/2, 1)`, `N₀ ≥ N₀*`,
`0 < ρ ≤ 1/32` and `ε > 0`. For all large `β`, the eigenvalues of the coupled operator `𝓛` in the
central disc `|z| < ρa` are exactly two distinct real numbers `λ_s ≠ λ_amp`, both algebraically
simple: `λ_s < 0` is the only eigenvalue in `|z - z₀| < |z₀|/4` (rank-one Riesz projection) and
`|λ_s(1 - ν)P/a⁴ + 1| ≤ ε`; `λ_amp` is the only eigenvalue in `|z| < 2aN₀/ℰ_a` (rank-one Riesz
projection) and `|λ_amp| < 2aN₀/ℰ_a ≤ 12N₀a²/P`. -/
theorem pocketv4_two_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ ρ ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧ |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        -- the weak eigenvalue `λ_s`
        (∃ w : (ouDomain ha).prod (ouDomain ha),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = (lamS : ℂ) • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        lamS < 0 ∧
        |lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ ε ∧
        sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
            (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
          (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 ∧
        dist (lamS : ℂ) (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
          1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          dist μ (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
            1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ → μ = lamS) ∧
        -- the pocket eigenvalue `λ_amp`
        (∃ w : (ouDomain ha).prod (ouDomain ha),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = (lamA : ℂ) • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤
          12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps ∧
        sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R 0
          (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        -- the central cluster is `{λ_s, λ_amp}`
        lamS ≠ lamA ∧ |lamS| < ρ * (mZero K K' β ν).2.2.2.1 ∧
        |lamA| < ρ * (mZero K K' β ν).2.2.2.1 ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < ρ * (mZero K K' β ν).2.2.2.1 → μ = lamS ∨ μ = lamA) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀4 : 4 ≤ N₀ := le_trans four_le_pocketN0 hN₀
  have hN₀0 : 0 ≤ N₀ := by linarith
  obtain ⟨r, hr0, hr, A₁, δ, hA₁0, hδ, hasymp⟩ := pocket_lambda_s_asymp hν1 hν2 hε
  obtain ⟨β₁, hranks⟩ := pocketv4_two_ranks_family hF hν1 hν2 hN₀ hr0 hr
  have hμ₀ : 0 < (1 - ν) / 400 := by positivity
  obtain ⟨β₂, Kc, -, hcen⟩ := central_count_family_data hF hν1 hν2 hμ₀ le_rfl hρ0 hρ1
  obtain ⟨A₂, hA₂⟩ := pocket_amp_scale hN₀0
  obtain ⟨A₃, -, hA₃⟩ := pocket_cluster_geometry hν1 hν2 hN₀0 hρ0
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨β₃, hscale⟩ := scale_error_eventually hδ'
  refine ⟨max (max β₁ β₂) (max β₃ (Real.exp (max (max A₁ A₂) (max A₃ (Kc + 1))))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha, P, R, Ps, hPE, hPμ, hPF, hPs, hratio, hla, HR, hRd, hRo, hRc, s1, k1, s2, k2, s3,
    k3⟩ := hranks β hβ₁
  obtain ⟨ha', P₁, Γ₁, Φ₁, R₁, Ps₁, hPs₁, -, hPE₁, hPμ₁, hPF₁, D⟩ := hcen β hβ₂
  have hlog : max (max A₁ A₂) (max A₃ (Kc + 1)) ≤ (mZero K K' β ν).2.2.2.1 := by
    have : max (max A₁ A₂) (max A₃ (Kc + 1)) ≤ Real.log β := by
      rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    exact this.trans hla
  simp only [max_le_iff] at hlog
  obtain ⟨⟨haA₁, haA₂⟩, haA₃, haK⟩ := hlog
  have hk₀ := central_count_two D (by linarith)
  have hrat : |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ min δ (1 / 2) :=
    hratio.trans (hscale β hβ₃)
  have hE : P.E = P₁.E := hPE.trans hPE₁.symm
  have hFq : P.F = P₁.F := funext fun x => (hPF x).trans (hPF₁ x).symm
  have hμ : P.μ = P₁.μ := hPμ.trans hPμ₁.symm
  obtain ⟨lamS, lamA, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    pocket_two_at ha hν1 hν2 hν0 hN₀4 hρ0 hr0 hr hE hFq hμ HR hRd hRo hRc s1 k1 s2 k2 s3 k3
      D.HR D.hRd D.hRo D.hRc D.hRS hk₀
      (hasymp _ haA₁ Ps hPs (hrat.trans (min_le_left _ _)))
      (hA₃ _ haA₃)
  exact ⟨ha, P, R, Ps, lamS, lamA, hPE, hPμ, hPF, hPs, hratio, HR, c1, c2, c3, s2, k2, c4, c5,
    c6, c7, hA₂ _ haA₂ Ps hPs (hrat.trans (min_le_right _ _)), s3, k3, c8, c9, c10, c11, c12⟩

end ThermoBlowup
