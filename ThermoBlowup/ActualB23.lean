/-
Copyright (c) 2026. All rights reserved.

**Theorem `ampadjv4:theorem` for the constructed family** (`AmpAdjDecomp` holds) and the
unconditional **Corollary `ampoverlapv4:positive`**: for every `ε > 0` and all large `β`, the
amplitude eigenvalue satisfies `|λ_amp/μ - ν⁻¹| ≤ ε` and `λ_amp > 0`.

For given `K_A, K_N` the decomposition holds with `k = 325` and
`K_d = 37335√M₂·10⁷⁰((1 + K_A⁺)(1 + K_N⁺)²(1 + C_q)(1 + K))⁵` (`C_q` from
Corollary `directv4:actual`, `K` from the strip lemma at `η_h = 20`), for all `β` beyond the
thresholds of `directHyp_family`, `rowGrowth_of_data` and the three polynomial-versus-exponential
thresholds in `a = a(β) → ∞`.
-/
import ThermoBlowup.ActualB22
import ThermoBlowup.AmpPositive

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- The two scale thresholds `10⁴⁰(1 + K_A)(1 + C_q)(a+1)³⁰ ≤ P`, `D(a+1)¹² ≤ P` from
`P ≥ e^{a/3}`. -/
lemma fin_thresholds {a P KA Cq K : ℝ} (hPa : exp (a / 3) ≤ P)
    (e1 : 10 ^ 40 * (1 + KA) * (1 + Cq) * (a + 1) ^ 30 ≤ exp (1 / 3 * a))
    (e2 : clDbig K Cq * (a + 1) ^ 12 ≤ exp (1 / 3 * a)) :
    10 ^ 40 * (1 + KA) * (1 + Cq) * (a + 1) ^ 30 ≤ P ∧ clDbig K Cq * (a + 1) ^ 12 ≤ P := by
  have e : 1 / 3 * a = a / 3 := by ring
  rw [e] at e1 e2
  exact ⟨e1.trans hPa, e2.trans hPa⟩

lemma scale_le3 {x y z KA KA' : ℝ} (h : x ≤ KA * y * z) (hKA : KA ≤ KA') (hy : 0 ≤ y)
    (hz : 0 ≤ z) : x ≤ KA' * y * z :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKA hy) hz)

lemma scale_le2 {x y KN KN' : ℝ} (h : x ≤ KN * y) (hKN : KN ≤ KN') (hy : 0 ≤ y) :
    x ≤ KN' * y :=
  h.trans (mul_le_mul_of_nonneg_right hKN hy)

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `ampadjv4:theorem` for the constructed family**: `AmpAdjDecomp` holds. -/
theorem ampAdjDecomp_holds (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    AmpAdjDecomp K K' ν N₀ hν1 hν2 := by
  intro KA KN
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hL : 0 < (ν⁻¹ - 1) / 3 := by
    have h1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
    have h2 : 0 < ν⁻¹ - 1 := sub_pos.2 h1
    positivity
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := rowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨KA', hKA'0, hKA'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KA ≤ x :=
    ⟨max KA 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨KN', hKN'0, hKN'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KN ≤ x :=
    ⟨max KN 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    ((eventually_poly_le_exp (10 ^ 40 * (1 + KA') * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      ((eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num)).and
        (eventually_poly_le_exp (4.8 * 10 ^ 7 * (1 + KA')) ((ν⁻¹ - 1) / 3) 27 hL)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨37335 * √clM2 * 10 ^ 70 * ((1 + KA') * (1 + KN') ^ 2 * (1 + Cq) * (1 + Ksv)) ^ 5, 325,
    max (max βH βG) (max βA 1), ?_⟩
  intro β hβ ha P lamA φ ψ wu wv D hψ hlam h₀ hh₀
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβG : βG ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ1 : (1 : ℝ) ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨Ps, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamA φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨e1, e2, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hP0 : 0 < Ps := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hμ0 : 0 < famMu K K' ν β := lt_of_lt_of_le (by positivity) H.hμ.1
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Ps Cq Ksv KA' KN' lamA ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := hKA'0, hKN := hKN'0,
      hlam := scale_le3 hlam hKA' (pow_nonneg hA0 _) hμ0.le,
      hNp0 := norm_nonneg _, hNp := scale_le2 hψ hKN' (pow_nonneg hA0 _),
      hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamA (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := rowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0
    exact R0
  have hβ0 : β ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hβ1)
  exact actual_decomp ha wu wv ψ D.hrep D.hwu D.hwv R H G FH hKsv e3 haν hβ0 h₀ hh₀

/-- **Corollary `ampoverlapv4:positive` for the constructed family** (unconditional): for every
`ε > 0` and all large `β` there is an actual amplitude row whose eigenvalue `λ_amp` is the only
eigenvalue of `𝓛` in `|z| < 2aN₀/ℰ_a`, with `|λ_amp/μ - ν⁻¹| ≤ ε` and `λ_amp > 0`. -/
theorem amp_positive_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        |lamA / famMu K K' ν β - ν⁻¹| ≤ ε ∧ 0 < lamA :=
  amp_positive_of_decomp hF hν1 hν2 hN₀ (ampAdjDecomp_holds hF hν1 hν2) hε

end ThermoBlowup
