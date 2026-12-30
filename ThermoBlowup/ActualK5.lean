/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A (Item 1): Unconditional Explicit Central Impulse (`artificialv4:impulse`)

Instantiates Lemma `artificialv4:impulse` (`paper.txt` lines 17556–17640) unconditionally on the
constructed cold-profile family `hF : ColdFamily K K'`, for BOTH actual normalized central columns
`Canon.phiS` and `Canon.phiA`, with the canonical pinning functional `Actual.pinY0`, geometric
column `Actual.FaY0`, and artificial operator `Actual.Aart`.

Every existential binder is a constant or proof only (Rule 5 of `COMMON.md`), and all uniform
constants sit strictly outside `∀ β ≥ β₀` and `∀ ϖ`.
-/
import ThermoBlowup.ActualK3
import ThermoBlowup.Wave2_K4

open MeasureTheory Set Filter Topology Complex
open ThermoBlowup.Wave2
open scoped Real

namespace ThermoBlowup.Actual

/-- **Headline Theorem (`artificialv4:impulse`, paper line 17556)** (*Explicit central impulse and
its regularizer*):
Unconditional on the constructed family `hF : ColdFamily K K'`, instantiated on BOTH canonical
central columns `Canon.phiS` and `Canon.phiA`, the canonical artificial operator `Actual.Aart`,
canonical pinning functional `Actual.pinY0`, canonical geometric column `Actual.FaY0`, and the
explicit named impulse functions `Wave2.impulseW`, `Wave2.impulseK`, `Wave2.impulseK'`,
`Wave2.impulseRegW`, `Wave2.impulseRegK`, `Wave2.impulseRegK'`.
Every existential binder is a constant or proof only (Rule 5), and all uniform constants sit
outside `∀ β ≥ β₀` and `∀ ϖ`. -/
theorem artificialv4_impulse_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν M c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM : 0 < M)
    (hc₁ : 0 < c₁) (_hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (KN : ℝ) (DN : ℕ) (β₀ : ℝ), 1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β),
          let a := famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          let φ : Fin 2 → (ouDomain ha).prod (ouDomain ha) :=
            ![Canon.phiS K K' ν β hν1 hν2.le ha, Canon.phiA K K' ν β hν1 hν2.le ha]
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          ∀ i : Fin 2,
            ∃ hφ_dom : R10.pairFormDomain ha (φ i).1,
              let φY := toY0 (M := M) ha (prof K K' ν β) hP0 (φ i).1 hφ_dom
              let c_φ := pinY0 K K' ν β M ω φY
              let χ_φ := φY - c_φ • FaY0 K K' ν β M
              -- Artificial eigenvalue equation `𝒜 φ_i = -a φ_i` and impulse ODE `d/dt (e^{-at} φ_i) = 𝒜 (e^{-at} φ_i)`
              Aart K K' ν β ha hν1 hν2.le (φ i) = -(a : ℂ) • (φ i).1 ∧
              (∀ t : ℝ, HasDerivAt
                (fun s : ℝ => ((Real.exp (-(a * s)) : ℝ) : ℂ) • (φ i).1)
                (Aart K K' ν β ha hν1 hν2.le (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i)) t) ∧
              -- For every admissible frozen filter rate `ϖ` (`2a ≤ ϖ`, `c₁ P ≤ ϖ ≤ c₂ P`):
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                let W := impulseW ϖ a c_φ χ_φ (FaY0 K K' ν β M)
                let k := impulseK ϖ a c_φ
                let k' := impulseK' ϖ a c_φ
                let C₁ : ℝ := 5 + 4 / c₁
                let C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
                -- (1) Scalar filter ODE and initial condition (`artificialv4:k`)
                ((∀ t : ℝ, HasDerivAt k (k' t) t ∧
                    k' t = -(ϖ : ℂ) * k t + (ϖ : ℂ) * c_φ * ((Real.exp (-(a * t)) : ℝ) : ℂ)) ∧
                  k 0 = 0) ∧
                -- (2) Filtered field subtraction identity (`artificialv4:W`)
                (∀ t : ℝ, ((Real.exp (-(a * t)) : ℝ) : ℂ) • φY - k t • FaY0 K K' ν β M = W t) ∧
                -- (3) Unregularized pointwise bound for `t ≥ 0`
                (∀ t : ℝ, 0 ≤ t →
                  ‖W t‖ + ‖k t‖ + ‖k' t‖ ≤
                    (C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) +
                    (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) ∧
                -- (4) Weighted moments (`artificialv4:moment`) for all `q : ℕ` and `0 < ω' < 1/2`
                (∀ (q : ℕ) (ω' : ℝ), 0 < ω' → ω' < 1 / 2 →
                  IntegrableOn
                    (fun t : ℝ => t ^ q * Real.exp (ω' * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖))
                    (Ioi 0) volume ∧
                  ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω' * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖) ≤
                    ((C₁ * (1 + a) / (1 - ω') ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2) /
                      (P * a ^ q)) ∧
                -- (5)–(6) Regularized impulse (`artificialv4:regW`, `artificialv4:regk`,
                -- `artificialv4:point`) and `t^q`-weighted integral bound for all `lam ≥ -a/2`
                (∀ lam : ℝ, -(a / 2) ≤ lam →
                  let Wlam := impulseRegW ϖ a c_φ χ_φ (FaY0 K K' ν β M) lam
                  let klam := impulseRegK ϖ a c_φ lam
                  let klam' := impulseRegK' ϖ a c_φ lam
                  (∀ t : ℝ,
                    (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) • W (t + u)) = Wlam t ∧
                    (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) * k (t + u)) = klam t ∧
                    HasDerivAt klam (klam' t) t) ∧
                  (∀ t : ℝ, 0 ≤ t →
                    ‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖ ≤
                      (C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
                      (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ)) ∧
                  (∀ q : ℕ,
                    IntegrableOn (fun t : ℝ => t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖))
                      (Ioi 0) volume ∧
                    ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖) ≤
                      ((C₁ * (1 + a) + C₂ / c₁) * (q.factorial : ℝ) * N ^ 2) /
                        (P * a ^ q * (lam + a)))) := by
  obtain ⟨KN_cm, DN_cm, β_cm, hKNcm1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM hω hωs hd₀
  obtain ⟨C_FaY, _, β_rf, hCFaY0, _, hrf_fam⟩ :=
    BurnRows.refCol_y0_pin_family hF hν1 hν2.le (M₁ := max M 1) (le_max_right _ _) hω hωs hd₀
  let KN : ℝ := max KN_cm C_FaY
  have hKN1 : 1 ≤ KN := hKNcm1.trans (le_max_left _ _)
  refine ⟨KN, DN_cm, max β_cm β_rf, hKN1, fun β hβ => ?_⟩
  have hβ_cm : β_cm ≤ β := (le_max_left _ _).trans hβ
  have hβ_rf : β_rf ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hc_prof, _, _, hφ_dom, _, _, _, hAart_S, hAart_A,
    -, -, -, -, hpin_split⟩ := hcm_fam β hβ_cm
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, hFa_dom_rf, hFa_y0_M1⟩ :=
    hrf_fam β hβ_rf
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N_cm := KN_cm * (a + 1) ^ DN_cm
  let N := KN * (a + 1) ^ DN_cm
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hKN1 (one_le_pow₀ ha1_pos)
  have hNcm_le_N : N_cm ≤ N :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)
  have hPr_E : (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) :=
    (actual_prof_eq_canon_prof hc_prof).1.trans hc_prof.1
  have hFaY_bd : ‖FaY0 K K' ν β M‖ ≤ N * P := by
    rw [FaY0_eq ha hP0 hFa_dom_rf]
    refine (norm_toY0_le hFa_dom_rf).trans ?_
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hsub : R10.obsStrip P M ⊆ R10.obsStrip P (max M 1) := fun x hx =>
      ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le hlogP0)⟩
    have hsup_mono : R10.stripSup ha P M (Fa K K' ν β) ≤ R10.stripSup ha P (max M 1) (Fa K K' ν β) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom_rf (hsub hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom_rf (hsub hx)⟩
    have hy0_mono : R10.y0Norm ha (prof K K' ν β) P M (Fa K K' ν β) ≤
        R10.y0Norm ha (prof K K' ν β) P (max M 1) (Fa K K' ν β) := by
      unfold R10.y0Norm; linarith
    refine (hy0_mono.trans (hFa_y0_M1 (prof K K' ν β) hPr_E)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_max_right KN_cm C_FaY).trans
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ha1_pos))) hP0.le
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun i => ?_⟩
  let φ : Fin 2 → (ouDomain ha).prod (ouDomain ha) :=
    ![Canon.phiS K K' ν β hν1 hν2.le ha, Canon.phiA K K' ν β hν1 hν2.le ha]
  have hφ_dom_i : R10.pairFormDomain ha (φ i).1 := by
    fin_cases i
    · exact hφ_dom 0
    · exact hφ_dom 1
  have hAart_i : Aart K K' ν β ha hν1 hν2.le (φ i) = -(a : ℂ) • (φ i).1 := by
    fin_cases i
    · exact hAart_S
    · exact hAart_A
  refine ⟨hφ_dom_i, hAart_i, fun t => ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · -- Impulse ODE `d/dt (e^{-at} φ_i) = 𝒜 (e^{-at} φ_i)`
    have hexp_d : HasDerivAt (fun s : ℝ => ((Real.exp (-(a * s)) : ℝ) : ℂ))
        (((-(a * Real.exp (-(a * t))) : ℝ) : ℂ)) t := by
      have hreal : HasDerivAt (fun s : ℝ => Real.exp (-(a * s))) (-(a * Real.exp (-(a * t)))) t := by
        have h1 : HasDerivAt (fun s : ℝ => -(a * s)) (-a) t := by
          simpa using ((hasDerivAt_id t).const_mul a).fun_neg
        simpa [mul_comm] using h1.exp
      exact hreal.ofReal_comp
    have hsmul_d := hexp_d.smul_const (φ i).1
    have hrhs : (((-(a * Real.exp (-(a * t))) : ℝ) : ℂ)) • (φ i).1 =
        Aart K K' ν β ha hν1 hν2.le (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i) := by
      rw [map_smul, hAart_i, smul_smul]
      congr 1; push_cast; ring
    rwa [hrhs] at hsmul_d
  · -- Apply `Wave2.artificialv4_impulse` to the canonical pinned split `φY = χ_φ + c_φ • FaY0`
    let φY := toY0 (M := M) ha (prof K K' ν β) hP0 (φ i).1 hφ_dom_i
    let c_φ := pinY0 K K' ν β M ω φY
    let χ_φ := φY - c_φ • FaY0 K K' ν β M
    have hsplit_raw : ‖c_φ‖ ≤ N_cm / P ∧ ‖χ_φ‖ ≤ N_cm / P := by
      fin_cases i
      · exact hpin_split 0 hφ_dom_i
      · exact hpin_split 1 hφ_dom_i
    have hc_bd : ‖c_φ‖ ≤ N / P :=
      hsplit_raw.1.trans (div_le_div_of_nonneg_right hNcm_le_N hP0.le)
    have hχ_bd : ‖χ_φ‖ ≤ N / P :=
      hsplit_raw.2.trans (div_le_div_of_nonneg_right hNcm_le_N hP0.le)
    have hsplit_eq : φY = χ_φ + c_φ • FaY0 K K' ν β M := (sub_add_cancel _ _).symm
    exact Wave2.artificialv4_impulse ha1 hP1 hϖa hc₁ hϖ1 hϖ2 hN1 hsplit_eq hc_bd hχ_bd hFaY_bd

end ThermoBlowup.Actual
