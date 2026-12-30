import ThermoBlowup.ActualK10
import ThermoBlowup.DynV2
import ThermoBlowup.DynColdDepth
import Batteries.Tactic.OpenPrivate

/-!
# Lemma `coldtrajv5:scalarcut`: the boosted kernels at the chart parameters

* `filtered_of_pointwise`: Corollary `depthobsv4:filtered` for every measurable multiplier `w` with
  `|w| ≤ N(a)√E + P⁻³`, with constants that depend on the polynomial `N` only (the proof of
  `depthobsv4_filtered_actual` uses the multiplier `ω_*` through this bound);
* **`coldtrajv5_scalarcut_final`**: at every chart parameter with `K ∈ [K₋, K₊]`, `|h| ≤ N(a)Δ` the hypotheses of Theorem
  `depthobsv4:upgrade` hold for `y_h = A₀ − d` on `{0 ≤ x ≤ C_cutΞ}`, and the boosted kernel conclusions hold there.
-/

open Real Complex MeasureTheory Set Filter Topology Metric Finset
open scoped ENNReal

namespace ThermoBlowup.Actual

open private moment_mono_rate reduced_rate_transfer kernel_fuel_compat boost_kernel_pair_at family_Uobs_spec_strip
  split_YSpace_moments prof_SE_eq_mulOp from ThermoBlowup.ActualK9

set_option maxHeartbeats 1600000 in
/-- **Corollary `depthobsv4:filtered` for a multiplier with the pointwise bound** `|w| ≤ K(1 + a)^m√E + P⁻³`: the
constants depend on `K, m` and on the fixed data only. -/
theorem filtered_of_pointwise {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → ∀ {K_up m_up : ℝ}, 0 ≤ K_up →
        ∃ (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β)
              (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ {w : ℝ → ℝ} {Kw : ℝ} (hwm : Measurable w) (hKw0 : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw),
                -- the pointwise observation upgrade
                (∀ x, |w x| ≤ K_up * (1 + a) ^ m_up * √((prof K K' ν β).E x) + P ^ (-(3 : ℝ))) →
                let ωOp : XSpace a →L[ℂ] XSpace a := mulOp w hwm hKw0 hwb
                -- 0. A.e. characterization of the boosted multiplication operator `ω_*`
                (∀ u : XSpace a, (ωOp u : ℝ → ℂ) =ᵐ[ouMeasure a]
                  fun x => (w x : ℂ) * u x) ∧
                -- 1. Boosted prepared & burning kernel moments (`depthobsv4:prepared`, `:burning`)
                --    for BOTH reduced and full artificial filtered inverses at every rate `ϖ`
                (∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  -- Compatibility of actual ambient fuel component `W_u` with `Y₀` observation
                  (∀ t : ℝ,
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (Wprep K K' ν β M H J Kg ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KprepRate K K' ν β M H J Kg ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (WprepFull K K' ν β M H J Kg ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KprepFull K K' ν β M H J Kg ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (Wburn K K' ν β M ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KburnRate K K' ν β M ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (WburnFull K K' ν β M ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KburnFull K K' ν β M ω ϖ t)))) ∧
                  ∀ q : ℕ,
                    -- (`depthobsv4:prepared`, reduced)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
                        (Wprep K K' ν β M H J Kg ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
                          (Wprep K K' ν β M H J Kg ω ϖ t) ≤
                      C_mom q * N / (P * a ^ q) ∧
                    -- (`depthobsv4:prepared`, full artificial)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
                        (WprepFull K K' ν β M H J Kg ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
                          (WprepFull K K' ν β M H J Kg ω ϖ t) ≤
                      C_mom q * N / (P * a ^ q) ∧
                    -- (`depthobsv4:burning`, reduced)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
                        (Wburn K K' ν β M ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
                          (Wburn K K' ν β M ω ϖ t) ≤
                      C_mom q * N / a ^ q ∧
                    -- (`depthobsv4:burning`, full artificial)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
                        (WburnFull K K' ν β M ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
                          (WburnFull K K' ν β M ω ϖ t) ≤
                      C_mom q * N / a ^ q) ∧
                -- 2. (`depthobsv4:central`) Static pinned central columns `χ_i = φ_i - (ℓ φ_i) F_a`
                (∀ i : Fin 2,
                  let φX : X2Space a :=
                    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1,
                      (Canon.phiA K K' ν β hν1 hν2.le ha).1] i
                  let c_i : ℂ := Canon.pin K K' ω ν β φX
                  let χX : X2Space a := φX - c_i • Fa K K' ν β
                  R10.stripSup ha P M χX + ‖ωOp χX.1‖ ≤ N / P) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  -- 2. Upstream actual family packages (`ActualK2`, `ActualK3`, `ActualK4`)
  obtain ⟨ε_fk, hεfk, hfk_all⟩ :=
    family_filtered_and_central_bounds hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨ε_art, hεart, hart_all⟩ :=
    artificialv4_fullkernel_actual hF hM0 hH6 hJ0 hKg0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε_amb, hεamb, hamb_all⟩ :=
    ambientkernelv4_theorem_actual hF hM0 hH6 hJ0 hKg0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε_obs, hεobs, hobs_all⟩ :=
    family_ordinary_obs_package hF hM0 hω hωs hd₀
  obtain ⟨ε_u, hεu, hu_all⟩ := family_Uobs_spec_strip hF hM0
  let ε_star : ℝ := min (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u
  have hεstar : 0 < ε_star := lt_min (lt_min (lt_min hεfk hεart) (lt_min hεamb hεobs)) hεu
  refine ⟨ε_star, hεstar, fun {ν} hν_lo hν_hi => ?_⟩
  intro K_up m_up hKup0
  have hν_1 : ν⁻¹ < 1 + min (min ε_fk ε_art) (min ε_amb ε_obs) :=
    hν_hi.trans_le (by linarith [min_le_left (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u])
  have hν_fk : ν⁻¹ < 1 + ε_fk :=
    hν_1.trans_le (by linarith [min_le_left ε_fk ε_art, min_le_left (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_art : ν⁻¹ < 1 + ε_art :=
    hν_1.trans_le (by linarith [min_le_right ε_fk ε_art, min_le_left (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_amb : ν⁻¹ < 1 + ε_amb :=
    hν_1.trans_le (by linarith [min_le_left ε_amb ε_obs, min_le_right (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_obs : ν⁻¹ < 1 + ε_obs :=
    hν_1.trans_le (by linarith [min_le_right ε_amb ε_obs, min_le_right (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_u : ν⁻¹ < 1 + ε_u :=
    hν_hi.trans_le (by linarith [min_le_right (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u])
  obtain ⟨hν1, hν2, b_fk, c_fk, KN_fk, DN_fk, β_fk, hcfk0, hcfk_lt, hbfk1024, hKNfk1, hfk_fam⟩ :=
    hfk_all hν_lo hν_fk
  obtain ⟨_, _, _, c_art, _, C_art, D_art, β_art, hcart0, _, _, _, hCart0, hart_fam⟩ :=
    hart_all hν_lo hν_art
  obtain ⟨c_amb, KN_amb, DN_amb, C_amb, β_amb, hcamb0, hKNamb1, hCamb0, hamb_fam⟩ :=
    hamb_all hν_lo hν_amb
  obtain ⟨_, _, KN_obs, DN_obs, β_obs, hKNobs1, hobs_fam⟩ :=
    hobs_all hν_lo hν_obs
  obtain ⟨β_u, hu_fam⟩ := hu_all hν_lo hν_u
  obtain ⟨KN_cm, DN_cm, β_cm, hKNcm1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  -- Common decay rate `c` and uniform constants strictly outside `∀ β ≥ β₀, ∀ ϖ`
  let c : ℝ := min c_fk (min c_art c_amb)
  have hc0 : 0 < c := lt_min hcfk0 (lt_min hcart0 hcamb0)
  have hc_fk : c ≤ c_fk := min_le_left _ _
  have hc_art : c ≤ c_art := (min_le_right _ _).trans (min_le_left _ _)
  have hc_amb : c ≤ c_amb := (min_le_right _ _).trans (min_le_right _ _)
  have hbc_fk : 0 < b_fk - c_fk := by linarith
  let M_tr : ℕ → ℝ := fun q => (1 / (b_fk - c_fk)) ^ q
  let C_tr : ℕ → ℝ := fun q =>
    (3 + (c₂ + 1) + 2 ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
      (1 + 2 / c₁ + 4) / (1 - c_fk) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
      (q.factorial : ℝ) * M_tr q
  have hCtr0 : ∀ q, 0 < C_tr q := fun q => by
    have h1c : 0 < 1 - c_fk := by linarith
    have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have hM0' : 0 < M_tr q := by unfold M_tr; positivity
    unfold C_tr; positivity
  let C_mom : ℕ → ℝ := fun q => max (C_tr q) (max (C_art q) (C_amb q))
  have hCmom0 : ∀ q, 0 < C_mom q := fun q => lt_of_lt_of_le (hCtr0 q) (le_max_left _ _)
  let D_up : ℕ := Nat.ceil (max m_up 0)
  let KN0 : ℝ := max (max (KN_fk ^ 2) KN_amb) (max KN_obs (max KN_cm 1))
  let DN0 : ℕ := max (max (2 * DN_fk + 1) (max D_art DN_amb)) (max DN_obs DN_cm)
  have hKN01 : 1 ≤ KN0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let KN : ℝ := (4 + K_up) * KN0 ^ 2
  let DN : ℕ := 2 * DN0 + D_up + 1
  have hKN1 : 1 ≤ KN := by
    have h1 : (1 : ℝ) ≤ 4 + K_up := by linarith
    have h2 : (1 : ℝ) ≤ KN0 ^ 2 := one_le_pow₀ hKN01
    exact one_le_mul_of_one_le_of_one_le h1 h2
  let β₀ : ℝ := max (max β_fk β_u) (max (max β_art β_amb) (max β_obs β_cm))
  refine ⟨c, KN, DN, C_mom, β₀, hc0, hKN1, hCmom0, fun β hβ => ?_⟩
  have hβ_fk : β_fk ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_u : β_u ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_art : β_art ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_amb : β_amb ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_obs : β_obs ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_cm : β_cm ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFaY_fk, -, -, -, -, -, hKp_c, hKb_c, -, hpt_red, hmom_red⟩ :=
    hfk_fam β hβ_fk
  obtain ⟨_, _, _, -, -, -, hart_ϖ⟩ := hart_fam β hβ_art
  obtain ⟨_, _, _, _, _, hamb_ϖ⟩ := hamb_fam β hβ_amb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFaX_obs, -, -, -, -, -, -, -, -⟩ :=
    hobs_fam β hβ_obs
  have hUobs_spec := hu_fam β hβ_u ha hP0
  obtain ⟨_, _, _, _, _, hc_prof, hpin_in, hFa_dom, hφ_dom, hPi_sum, -, -, -, -,
    hφX_bd, -, -, -, hpin_split⟩ := hcm_fam β hβ_cm
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_let : 1 ≤ a := ha1
  have hP1_let : 1 ≤ P := hP1
  have ha1_pos : 1 ≤ a + 1 := by linarith only [ha0]
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNfk_sq : (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N0 := by
    have hpow : (1 + a) * ((a + 1) ^ DN_fk) ^ 2 = (a + 1) ^ (2 * DN_fk + 1) := by
      rw [← pow_mul, mul_comm DN_fk 2, pow_succ]; ring
    have h1 : (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 = KN_fk ^ 2 * (a + 1) ^ (2 * DN_fk + 1) := by
      rw [mul_pow, ← hpow]; ring
    rw [h1]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_left _ _)))
      (by positivity) (by positivity)
  have hNart_le : (a + 1) ^ D_art ≤ N0 := by
    calc (a + 1) ^ D_art = 1 * (a + 1) ^ D_art := (one_mul _).symm
      _ ≤ KN0 * (a + 1) ^ DN0 := mul_le_mul hKN01
          (pow_le_pow_right₀ ha1_pos (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
          (by positivity) (by positivity)
  have hNamb_le : KN_amb * (a + 1) ^ DN_amb ≤ N0 :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
      (by positivity) (by positivity)
  have hNobs_le : KN_obs * (a + 1) ^ DN_obs ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_right _ _)))
      (by positivity) (by positivity)
  have hNcm_le : KN_cm * (a + 1) ^ DN_cm ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (pow_le_pow_right₀ ha1_pos ((le_max_right _ _).trans (le_max_right _ _)))
      (by positivity) (by positivity)
  have hN3_poly : K_up * (1 + a) ^ m_up ≤ K_up * (a + 1) ^ D_up := by
    have hm_le : m_up ≤ (D_up : ℝ) := (le_max_left m_up 0).trans (Nat.le_ceil _)
    have hpow : (1 + a) ^ m_up ≤ (a + 1) ^ D_up := by
      rw [show (1 : ℝ) + a = a + 1 by ring, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1_pos hm_le
    exact mul_le_mul_of_nonneg_left hpow hKup0
  have ha14_le : a ^ ((1 : ℝ) / 4) ≤ a + 1 := by
    have h1 : a ^ ((1 : ℝ) / 4) ≤ a := by
      calc a ^ ((1 : ℝ) / 4) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1_let (by norm_num)
        _ = a := Real.rpow_one a
    linarith only [h1]
  have hcombo_le : (3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 ≤ N := by
    have h1 : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ K_up * (a + 1) ^ (D_up + 1) := by
      calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)
          ≤ (K_up * (a + 1) ^ D_up) * (a + 1) := mul_le_mul hN3_poly ha14_le (by positivity) (by positivity)
        _ = K_up * (a + 1) ^ (D_up + 1) := by rw [pow_succ]; ring
    have h3 : (3 : ℝ) ≤ 4 * (a + 1) ^ (D_up + 1) := by
      have hp1 : (1 : ℝ) ≤ (a + 1) ^ (D_up + 1) := one_le_pow₀ ha1_pos
      linarith only [hp1]
    have hsum : 3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ (4 + K_up) * (a + 1) ^ (D_up + 1) := by
      have heq : (4 + K_up) * (a + 1) ^ (D_up + 1) = 4 * (a + 1) ^ (D_up + 1) + K_up * (a + 1) ^ (D_up + 1) := by ring
      linarith only [h1, h3, heq]
    have hN0_sq : N0 ≤ KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by
      calc N0 = KN0 * (a + 1) ^ DN0 := rfl
        _ ≤ (KN0 * (a + 1) ^ DN0) ^ 2 := le_self_pow₀ hN01 (by norm_num)
        _ = KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by rw [mul_pow, ← pow_mul, mul_comm DN0 2]
    calc (3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0
        ≤ ((4 + K_up) * (a + 1) ^ (D_up + 1)) * (KN0 ^ 2 * (a + 1) ^ (2 * DN0)) :=
          mul_le_mul hsum hN0_sq (by positivity) (by positivity)
      _ = ((4 + K_up) * KN0 ^ 2) * ((a + 1) ^ (2 * DN0) * (a + 1) ^ (D_up + 1)) := by ring
      _ = N := by unfold N KN DN; rw [← pow_add, add_assoc]
  have hstat_le : (1 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2) ≤ N := by
    have h1 : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0 ≤
        K_up * KN0 ^ 2 * (a + 1) ^ DN := by
      have h1a : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ K_up * (a + 1) ^ (D_up + 1) := by
        calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)
            ≤ (K_up * (a + 1) ^ D_up) * (a + 1) := mul_le_mul hN3_poly ha14_le (by positivity) (by positivity)
          _ = K_up * (a + 1) ^ (D_up + 1) := by rw [pow_succ]; ring
      have hN0_sq : N0 ≤ KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by
        calc N0 ≤ N0 ^ 2 := le_self_pow₀ hN01 (by norm_num)
          _ = KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by unfold N0; rw [mul_pow, ← pow_mul, mul_comm DN0 2]
      calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0
          ≤ (K_up * (a + 1) ^ (D_up + 1)) * (KN0 ^ 2 * (a + 1) ^ (2 * DN0)) :=
            mul_le_mul h1a hN0_sq (by positivity) (by positivity)
        _ = K_up * KN0 ^ 2 * ((a + 1) ^ (2 * DN0) * (a + 1) ^ (D_up + 1)) := by ring
        _ = K_up * KN0 ^ 2 * (a + 1) ^ DN := by unfold DN; rw [← pow_add, add_assoc]
    have h2 : N0 + (N0 + N0 ^ 2) ≤ 4 * KN0 ^ 2 * (a + 1) ^ DN := by
      have hN0_sq : N0 ≤ N0 ^ 2 := le_self_pow₀ hN01 (by norm_num)
      have h3N : N0 + (N0 + N0 ^ 2) ≤ 4 * N0 ^ 2 := by linarith only [hN0_sq, show (0 : ℝ) ≤ N0 ^ 2 by positivity]
      have hpow : (a + 1) ^ (2 * DN0) ≤ (a + 1) ^ DN := pow_le_pow_right₀ ha1_pos (by omega)
      calc N0 + (N0 + N0 ^ 2) ≤ 4 * N0 ^ 2 := h3N
        _ = 4 * KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by unfold N0; rw [mul_pow, ← pow_mul, mul_comm DN0 2]; ring
        _ ≤ 4 * KN0 ^ 2 * (a + 1) ^ DN := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hN_eq : N = 4 * KN0 ^ 2 * (a + 1) ^ DN + K_up * KN0 ^ 2 * (a + 1) ^ DN := by
      unfold N KN; ring
    have hL_eq : (1 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2) =
        (N0 + (N0 + N0 ^ 2)) + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0 := by ring
    linarith only [h1, h2, hN_eq, hL_eq]
  refine ⟨ha, hP0, hν1, hν2, ha1, hP1, h2aP, fun {ω_star Kω} hωm hKω0 hωb hup3' => ?_⟩
  let sE : ℝ → ℝ := fun x => Real.sqrt ((prof K K' ν β).E x)
  have hsEm : Measurable sE := (prof K K' ν β).hE.sqrt
  have hKE0 : 0 ≤ (prof K K' ν β).KE := le_trans ((prof K K' ν β).hE0 0) ((prof K K' ν β).hEb 0)
  have hsE0 : ∀ x, 0 ≤ sE x := fun x => Real.sqrt_nonneg _
  have hsEb : ∀ x, |sE x| ≤ Real.sqrt (prof K K' ν β).KE := fun x => by
    rw [abs_of_nonneg (hsE0 x)]; exact Real.sqrt_le_sqrt ((prof K K' ν β).hEb x)
  let N_3 : ℝ := K_up * (1 + a) ^ m_up
  have hN3_nn : 0 ≤ N_3 := mul_nonneg hKup0 (Real.rpow_nonneg (by linarith only [ha0]) _)
  have hup3 : ∀ x, |ω_star x| ≤ N_3 * sE x + P ^ (-(3 : ℝ)) := hup3'
  refine ⟨fun u => mulOp_ae _ hωm hKω0 hωb u, fun ϖ hϖa hϖ1 hϖ2 => ?_, fun i => ?_⟩
  · -- Section 1 of conclusion: prepared & burning boosted kernels (reduced + full) at rate `ϖ`
    obtain ⟨hKpF_ifc, hKbF_ifc, -, hArt_mom⟩ := hart_ϖ ϖ hϖa hϖ1 hϖ2
    obtain ⟨-, -, -, -, -, -, hWprep_ifc, hWpF_ifc, hWburn_ifc, hWbF_ifc, -, hAmb_mom⟩ :=
      hamb_ϖ ϖ hϖa hϖ1 hϖ2
    obtain ⟨hKpR_ifc, hKbR_ifc, hRed_mom⟩ := reduced_rate_transfer (N := KN_fk * (a + 1) ^ DN_fk)
      ha hP0 ha1 hP1 hcfk0 hcfk_lt (by linarith only [hbfk1024]) hc₁
      (one_le_mul_of_one_le_of_one_le hKNfk1 (one_le_pow₀ ha1_pos)) hFaY_fk
      hKp_c hKb_c (fun t ht => ⟨(hpt_red t ht).1, (hpt_red t ht).2.1⟩)
      (fun q => ⟨(hmom_red q).1, (hmom_red q).2.1, (hmom_red q).2.2.1, (hmom_red q).2.2.2.1⟩)
      hϖa hϖ1 hϖ2
    -- Fuel component compatibility on the imaginary axis `z = i η`
    have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0
      ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
      ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
      hφ_dom hPi_sum
    have hFaY0_2 : (FaY0 K K' ν β M).2 =
        ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1 := by
      rw [FaY0_eq ha hP0 hFa_dom]; rfl
    have hPiCenY0_2 : ∀ g : X2Space a, (PiCenY0 K K' ν β M g).2 =
        ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (PiCen K K' ν β g).1 := fun g => by
      have hPi_g := congrArg (fun T => (T g).2) hPiY0
      rw [hPi_g, hPi_sum g]
      simp only [Fin.sum_univ_two, add_apply, ContinuousLinearMap.smulRight_apply,
        Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_add, toY0]
      change _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ + _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ = _
      rw [smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ), smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hWM_2 : ∀ (η : ℝ) (g : X2Space a),
        (WM K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
          ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (WMX K K' ν β M ω ϖ ((η : ℂ) * I) g).1 := by
      intro η g
      have hzU : |(((η : ℂ) * I)).re| < a / 64 := by simp; positivity
      obtain ⟨hdom, hUeq⟩ := hUobs_spec ((η : ℂ) * I) hzU g
      simp only [WM, WMX, sub_apply, ContinuousLinearMap.smulRight_apply, Prod.snd_sub,
        Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, map_sub, map_smul, smul_sub]
      change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 -
          kM K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1) = _
      rw [smul_comm (kM K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hWMArt_2 : ∀ (η : ℝ) (g : X2Space a),
        (WMArt K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
          ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (WMXArt K K' ν β M ω ϖ ((η : ℂ) * I) g).1 := by
      intro η g
      have hzU : |(((η : ℂ) * I)).re| < a / 64 := by simp; positivity
      obtain ⟨hdom, hUeq⟩ := hUobs_spec ((η : ℂ) * I) hzU g
      simp only [WMArt, WMXArt, UobsArt, Rart, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add,
        Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, hPiCenY0_2, map_sub, map_add, map_smul,
        smul_sub, smul_add]
      change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 +
          ((η : ℂ) * I + (a : ℂ))⁻¹ • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (PiCen K K' ν β g).1) -
          kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1) = _
      rw [smul_comm (((η : ℂ) * I + (a : ℂ))⁻¹) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ),
        smul_comm (kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hcomp_pR := kernel_fuel_compat ha (prof K K' ν β) hKpR_ifc hWprep_ifc
      (fun η v => hWM_2 η (embG K K' ν β H J Kg v))
    have hcomp_pF := kernel_fuel_compat ha (prof K K' ν β) hKpF_ifc hWpF_ifc
      (fun η v => hWMArt_2 η (embG K K' ν β H J Kg v))
    have hcomp_bR := kernel_fuel_compat ha (prof K K' ν β) hKbR_ifc hWburn_ifc
      (fun η u => hWM_2 η (burnOp K K' ν β u))
    have hcomp_bF := kernel_fuel_compat ha (prof K K' ν β) hKbF_ifc hWbF_ifc
      (fun η u => hWMArt_2 η (burnOp K K' ν β u))
    refine ⟨fun t => ⟨hcomp_pR t, hcomp_pF t, hcomp_bR t, hcomp_bF t⟩, ?_⟩
    -- Apply `Wave2.depthobsv4_filtered` to the reduced pair AND to the full artificial pair!
    let N_q : ℕ → ℝ := fun q => C_mom q * N0
    have hNq_nn : ∀ q, 0 ≤ N_q q := fun q => mul_nonneg (hCmom0 q).le (by positivity)
    -- Ambient `fst ∘ W` moment bounds from `ambientkernelv4_theorem_actual` (stronger than `√P` / `P²`)
    have hfst_G_n : ‖(ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
        (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v =>
        (norm_fst_le _).trans (T.le_opNorm v)
    have hfst_B_n : ‖(ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
        (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u =>
        (norm_fst_le _).trans (T.le_opNorm u)
    have hAmb_split : ∀ q : ℕ,
        let Bq := N_q q / a ^ q
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wprep K K' ν β M H J Kg ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wprep K K' ν β M H J Kg ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wburn K K' ν β M ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wburn K K' ν β M ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WprepFull K K' ν β M H J Kg ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WprepFull K K' ν β M H J Kg ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WburnFull K K' ν β M ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WburnFull K K' ν β M ω ϖ t)‖ ≤ Bq) := by
      intro q
      obtain ⟨-, -, -, -, -, -, hWp_i, hWb_i, hWpF_i, hWbF_i, -, -, -, -, -, hWred_b, hWfull_b⟩ := hAmb_mom q
      have hBq_le : C_amb q * (KN_amb * (a + 1) ^ DN_amb) / a ^ q ≤ N_q q / a ^ q :=
        div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hNamb_le (by positivity) (hCmom0 q).le)
          (by positivity)
      have hred_sum : (fun t => |t| ^ q * Real.exp (c_amb * a * |t|) *
            (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖)) =
          fun t => |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ +
            |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ := by funext t; ring
      have hfull_sum : (fun t => |t| ^ q * Real.exp (c_amb * a * |t|) *
            (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖)) =
          fun t => |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ +
            |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ := by funext t; ring
      rw [hred_sum, integral_add hWp_i hWb_i] at hWred_b
      rw [hfull_sum, integral_add hWpF_i hWbF_i] at hWfull_b
      have hWp_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWred_b, hnn, hBq_le]
      have hWb_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWred_b, hnn, hBq_le]
      have hWpF_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWfull_b, hnn, hBq_le]
      have hWbF_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWfull_b, hnn, hBq_le]
      have m1 := moment_mono_rate ha hc_amb hWprep_ifc.1.aestronglyMeasurable hWp_i hWp_b
      have m2 := moment_mono_rate ha hc_amb hWburn_ifc.1.aestronglyMeasurable hWb_i hWb_b
      have m3 := moment_mono_rate ha hc_amb hWpF_ifc.1.aestronglyMeasurable hWpF_i hWpF_b
      have m4 := moment_mono_rate ha hc_amb hWbF_ifc.1.aestronglyMeasurable hWbF_i hWbF_b
      have f1 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_G_n m1.1 m1.2 hWprep_ifc.1.aestronglyMeasurable
      have f2 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_B_n m2.1 m2.2 hWburn_ifc.1.aestronglyMeasurable
      have f3 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_G_n m3.1 m3.2 hWpF_ifc.1.aestronglyMeasurable
      have f4 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_B_n m4.1 m4.2 hWbF_ifc.1.aestronglyMeasurable
      rw [one_mul] at f1 f2 f3 f4
      exact ⟨f1, f2, f3, f4⟩
    -- Component moments for reduced and full kernels at common rate `c`
    have hRed_split : ∀ q : ℕ,
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KprepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KprepRate K K' ν β M H J Kg ω ϖ t‖ ≤
            N_q q / (P * a ^ q)) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KburnRate K K' ν β M ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KburnRate K K' ν β M ω ϖ t‖ ≤
            N_q q / a ^ q) := fun q => by
      obtain ⟨h1i, h1b, h2i, h2b⟩ := hRed_mom q
      have h1b' : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖KprepRate K K' ν β M H J Kg ω ϖ t‖ ≤
          N_q q / (P * a ^ q) := by
        refine h1b.trans ?_
        have hnum : C_tr q * (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N_q q := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left _ _) hNfk_sq (by positivity) (hCmom0 q).le
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have h2b' : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖KburnRate K K' ν β M ω ϖ t‖ ≤
          N_q q / a ^ q := by
        refine h2b.trans ?_
        have hnum : C_tr q * (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N_q q := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left _ _) hNfk_sq (by positivity) (hCmom0 q).le
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact ⟨moment_mono_rate ha hc_fk hKpR_ifc.1.aestronglyMeasurable h1i h1b',
        moment_mono_rate ha hc_fk hKbR_ifc.1.aestronglyMeasurable h2i h2b'⟩
    have hFull_split : ∀ q : ℕ,
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KprepFull K K' ν β M H J Kg ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
            N_q q / (P * a ^ q)) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KburnFull K K' ν β M ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
            N_q q / a ^ q) := fun q => by
      obtain ⟨h1i, h1b, h2i, h2b⟩ := hArt_mom q
      have h1b' : ∫ t, |t| ^ q * Real.exp (c_art * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
          N_q q / (P * a ^ q) :=
        h1b.trans (div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hNart_le (by positivity) (hCmom0 q).le)
          (by positivity))
      have h2b' : ∫ t, |t| ^ q * Real.exp (c_art * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
          N_q q / a ^ q :=
        h2b.trans (div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hNart_le (by positivity) (hCmom0 q).le)
          (by positivity))
      exact ⟨moment_mono_rate ha hc_art hKpF_ifc.1.aestronglyMeasurable h1i h1b',
        moment_mono_rate ha hc_art hKbF_ifc.1.aestronglyMeasurable h2i h2b'⟩
    -- Invoke `boost_kernel_pair_at` on reduced pair and full artificial pair
    have hDF_red := boost_kernel_pair_at (𝒢 := GSpace a P H J Kg) (ℬ := XSpace a)
      ha1_let hP1_let hc0 hN3_nn hNq_nn (prof K K' ν β) hωm hKω0 hωb hup3
      hKpR_ifc.1.aestronglyMeasurable hWprep_ifc.1.aestronglyMeasurable
      hKbR_ifc.1.aestronglyMeasurable hWburn_ifc.1.aestronglyMeasurable
      hcomp_pR hcomp_bR (fun q => (hRed_split q).1) (fun q => (hRed_split q).2)
      (fun q => (hAmb_split q).1) (fun q => (hAmb_split q).2.1)
    have hDF_full := boost_kernel_pair_at (𝒢 := GSpace a P H J Kg) (ℬ := XSpace a)
      ha1_let hP1_let hc0 hN3_nn hNq_nn (prof K K' ν β) hωm hKω0 hωb hup3
      hKpF_ifc.1.aestronglyMeasurable hWpF_ifc.1.aestronglyMeasurable
      hKbF_ifc.1.aestronglyMeasurable hWbF_ifc.1.aestronglyMeasurable
      hcomp_pF hcomp_bF (fun q => (hFull_split q).1) (fun q => (hFull_split q).2)
      (fun q => (hAmb_split q).2.2.1) (fun q => (hAmb_split q).2.2.2)
    intro q
    obtain ⟨hpR_i, hpR_b, hbR_i, hbR_b⟩ := hDF_red q
    obtain ⟨hpF_i, hpF_b, hbF_i, hbF_b⟩ := hDF_full q
    have hcoeff_le : (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q ≤ C_mom q * N := by
      calc (3 + N_3 * a ^ ((1 : ℝ) / 4)) * (C_mom q * N0)
          = C_mom q * ((3 + N_3 * a ^ ((1 : ℝ) / 4)) * N0) := by ring
        _ ≤ C_mom q * N := mul_le_mul_of_nonneg_left hcombo_le (hCmom0 q).le
    exact ⟨hpR_i, hpR_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hpF_i, hpF_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hbR_i, hbR_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hbF_i, hbF_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity))⟩
  · -- Section 2 of conclusion: (`depthobsv4:central`) static pinned central columns `χ_i`
    let φX : X2Space a :=
      ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1] i
    let φY : Y0Space a P M := toY0 (M := M) ha (prof K K' ν β) hP0 φX (hφ_dom i)
    have hc_eq : Canon.pin K K' ω ν β φX = pinY0 K K' ν β M ω φY := by
      have h1 : Canon.pin K K' ω ν β φX = R10.pinX (a := a) ha ω P
          (asmW' K K' β ν (mZero K K' β ν)) φX :=
        Canon.pin_eq_pinX ha hP0 hω hωs (hφ_dom i).2
      have h2 : pinY0 K K' ν β M ω φY = R10.pinX (a := a) ha ω P
          (asmW' K K' β ν (mZero K K' β ν)) φX :=
        pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in (hφ_dom i)
      exact h1.trans h2.symm
    let c_i : ℂ := Canon.pin K K' ω ν β φX
    let χX : X2Space a := φX - c_i • Fa K K' ν β
    have hφX_dom : R10.pairFormDomain ha φX := hφ_dom i
    have hFaX_dom : R10.pairFormDomain ha (Fa K K' ν β) := hFa_dom
    have hχ_dom : R10.pairFormDomain ha χX := hφX_dom.sub (hFaX_dom.smul c_i)
    have hχY_eq : toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom =
        φY - pinY0 K K' ν β M ω φY • FaY0 K K' ν β M := by
      have h1 := toY0_sub (M := M) (Pr := prof K K' ν β) (hP0 := hP0) hφX_dom (hFaX_dom.smul c_i)
      have h2 := toY0_smul (M := M) (Pr := prof K K' ν β) (hP0 := hP0) c_i hFaX_dom
      rw [h2, ← FaY0_eq ha hP0 hFaX_dom] at h1
      change toY0 ha (prof K K' ν β) hP0 (φX - c_i • Fa K K' ν β) (hφX_dom.sub (hFaX_dom.smul c_i)) = _
      rw [h1]
      change φY - Canon.pin K K' ω ν β φX • FaY0 K K' ν β M = _
      rw [hc_eq]
    obtain ⟨hci_bd, hχY_bd⟩ := hpin_split i (hφ_dom i)
    have hci_N0 : ‖c_i‖ ≤ N0 / P := by
      change ‖Canon.pin K K' ω ν β φX‖ ≤ N0 / P
      rw [hc_eq]; exact hci_bd.trans (div_le_div_of_nonneg_right hNcm_le hP0_let.le)
    have hχY_N0 : ‖toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom‖ ≤ N0 / P := by
      rw [hχY_eq]; exact hχY_bd.trans (div_le_div_of_nonneg_right hNcm_le hP0_let.le)
    have hsup_bd : R10.stripSup ha P M χX ≤ N0 / P := by
      have h1 : ‖(toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom).1‖ ≤ N0 / P :=
        (norm_fst_le _).trans hχY_N0
      rwa [toY0, BurnRows.norm_obsMap] at h1
    have hsE_bd : a ^ (-(1 : ℝ) / 4) * ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤ N0 / P := by
      have h1 : ‖(toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom).2‖ ≤ N0 / P :=
        (norm_snd_le _).trans hχY_N0
      change ‖((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op χX.1‖ ≤ N0 / P at h1
      rw [prof_SE_eq_mulOp (a := a) (prof K K' ν β), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha0.le _)] at h1
      rwa [show -(1 / 4 : ℝ) = -(1 : ℝ) / 4 by ring] at h1
    have hχu_bd : ‖χX.1‖ ≤ N0 + N0 ^ 2 := by
      have hφu : ‖φX.1‖ ≤ N0 := ((norm_fst_le φX).trans (hφX_bd i)).trans hNcm_le
      have hFau : ‖(Fa K K' ν β).1‖ ≤ N0 * P :=
        ((norm_fst_le _).trans hFaX_obs).trans (mul_le_mul_of_nonneg_right hNobs_le hP0_let.le)
      calc ‖χX.1‖ = ‖φX.1 - c_i • (Fa K K' ν β).1‖ := rfl
        _ ≤ ‖φX.1‖ + ‖c_i‖ * ‖(Fa K K' ν β).1‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_smul]
        _ ≤ N0 + (N0 / P) * (N0 * P) := add_le_add hφu (mul_le_mul hci_N0 hFau (norm_nonneg _) (by positivity))
        _ = N0 + N0 ^ 2 := by field_simp [hP0_let.ne']
    have hmul_bd := Wave2.depthobsv4_mulOp_norm_le hωm hsEm hKω0 (Real.sqrt_nonneg _) hωb hsEb hN3_nn
      (Real.rpow_nonneg hP0_let.le _) hsE0 hup3 χX.1
    have ha14_cancel : a ^ ((1 : ℝ) / 4) * a ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add ha0]; norm_num
    have hsE_unw : ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤ a ^ ((1 : ℝ) / 4) * (N0 / P) := by
      have h1 := mul_le_mul_of_nonneg_left hsE_bd (Real.rpow_pos_of_pos ha0 ((1 : ℝ) / 4)).le
      rwa [← mul_assoc, ha14_cancel, one_mul] at h1
    have hP3_le : P ^ (-(3 : ℝ)) ≤ 1 / P := by
      calc P ^ (-(3 : ℝ)) ≤ P ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1_let (by norm_num)
        _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
    have hω_bd : ‖mulOp ω_star hωm hKω0 hωb χX.1‖ ≤
        (N_3 * a ^ ((1 : ℝ) / 4) * N0 + (N0 + N0 ^ 2)) / P := by
      refine hmul_bd.trans ?_
      have ht1 : N_3 * ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤
          N_3 * a ^ ((1 : ℝ) / 4) * N0 / P :=
        (mul_le_mul_of_nonneg_left hsE_unw hN3_nn).trans_eq (by ring)
      have ht2 : P ^ (-(3 : ℝ)) * ‖χX.1‖ ≤ (N0 + N0 ^ 2) / P :=
        (mul_le_mul hP3_le hχu_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    change R10.stripSup ha P M χX + ‖mulOp ω_star hωm hKω0 hωb χX.1‖ ≤ N / P
    calc R10.stripSup ha P M χX + ‖mulOp ω_star hωm hKω0 hωb χX.1‖
        ≤ N0 / P + (N_3 * a ^ ((1 : ℝ) / 4) * N0 + (N0 + N0 ^ 2)) / P := add_le_add hsup_bd hω_bd
      _ = ((1 + N_3 * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2)) / P := by ring
      _ ≤ N / P := div_le_div_of_nonneg_right hstat_le hP0_let.le


/-- The conclusions of Corollary `depthobsv4:filtered` for the multiplication operator `ωOp` by `w`: the compatibility of
the ambient and the observed kernels, the boosted prepared and burning moments for the reduced and the full artificial
filtered kernels at every admissible rate `ϖ`, and the boosted observation of the pinned central columns. -/
def BoostedBounds (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg c₁ c₂ : ℝ) (ω : ℝ → ℝ) (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha : 0 < famA K K' ν β) (w : ℝ → ℝ)
    (ωOp : XSpace (famA K K' ν β) →L[ℂ] XSpace (famA K K' ν β)) : Prop :=
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N := KN * (a + 1) ^ DN
  -- 0. A.e. characterization of the boosted multiplication operator `ω_*`
  (∀ u : XSpace a, (ωOp u : ℝ → ℂ) =ᵐ[ouMeasure a]
    fun x => (w x : ℂ) * u x) ∧
  -- 1. Boosted prepared & burning kernel moments (`depthobsv4:prepared`, `:burning`)
  --    for BOTH reduced and full artificial filtered inverses at every rate `ϖ`
  (∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
    -- Compatibility of actual ambient fuel component `W_u` with `Y₀` observation
    (∀ t : ℝ,
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (Wprep K K' ν β M H J Kg ω ϖ t))) =
        ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (KprepRate K K' ν β M H J Kg ω ϖ t))) ∧
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (WprepFull K K' ν β M H J Kg ω ϖ t))) =
        ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (KprepFull K K' ν β M H J Kg ω ϖ t))) ∧
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (Wburn K K' ν β M ω ϖ t))) =
        ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (KburnRate K K' ν β M ω ϖ t))) ∧
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (WburnFull K K' ν β M ω ϖ t))) =
        ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (KburnFull K K' ν β M ω ϖ t)))) ∧
    ∀ q : ℕ,
      -- (`depthobsv4:prepared`, reduced)
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
          (Wprep K K' ν β M H J Kg ω ϖ t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
            (Wprep K K' ν β M H J Kg ω ϖ t) ≤
        C_mom q * N / (P * a ^ q) ∧
      -- (`depthobsv4:prepared`, full artificial)
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
          (WprepFull K K' ν β M H J Kg ω ϖ t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
            (WprepFull K K' ν β M H J Kg ω ϖ t) ≤
        C_mom q * N / (P * a ^ q) ∧
      -- (`depthobsv4:burning`, reduced)
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
          (Wburn K K' ν β M ω ϖ t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
            (Wburn K K' ν β M ω ϖ t) ≤
        C_mom q * N / a ^ q ∧
      -- (`depthobsv4:burning`, full artificial)
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
          (WburnFull K K' ν β M ω ϖ t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
            (WburnFull K K' ν β M ω ϖ t) ≤
        C_mom q * N / a ^ q) ∧
  -- 2. (`depthobsv4:central`) Static pinned central columns `χ_i = φ_i - (ℓ φ_i) F_a`
  (∀ i : Fin 2,
    let φX : X2Space a :=
      ![(Canon.phiS K K' ν β hν1 hν2.le ha).1,
        (Canon.phiA K K' ν β hν1 hν2.le ha).1] i
    let c_i : ℂ := Canon.pin K K' ω ν β φX
    let χX : X2Space a := φX - c_i • Fa K K' ν β
    R10.stripSup ha P M χX + ‖ωOp χX.1‖ ≤ N / P)

end ThermoBlowup.Actual

namespace ThermoBlowup.Dyn.V

open ThermoBlowup.Dyn ThermoBlowup.Actual

/-- The boosted multiplier `ω_* = 1_𝒱√E e^{Q_B(y_h)}(1 + d)^je^{c₀Δd}` at the chart parameter `y`,
`𝒱 = {0 ≤ x ≤ C_cutΞ}`. -/
noncomputable def chartOmega (ν : ℝ) (ρ j : ℕ) (M₀ : PosPoly) (c₀ Rphys Ccut : ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  (Icc 0 (Ccut * y.Xi ρ Rphys)).indicator (fun x => √(profEvalE ν y.β x) * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)) *
    (1 + refDepth ν y.β x) ^ j * Real.exp (c₀ * deltaScale M₀ ρ (y.a ν) y.β * refDepth ν y.β x)) x

set_option maxHeartbeats 1600000 in
/-- **Lemma `coldtrajv5:scalarcut`** (paper lines 21224–21247). For `ν` in the window of the kernel theorems, `p < L`,
`K ∈ [K₋, K₊]`, `|h| ≤ N(a)Δ`, fixed `R_phys, C_cut > 0`: for every large profile and `𝒱 = {0 ≤ x ≤ C_cutΞ}`,
`Ξ = R_phys/λ`,

* `y_h ≥ −B` on `𝒱` (`coldtrajv5:refvalid`), and all hypotheses of Theorem `depthobsv4:upgrade` hold for
  `y_h = A₀ − d`, `A₀ = w_f − 𝒲 − 2h`, `d = w_f − w₀`: `E = e^{w_f − d}`, `d ≥ 0`, `|A₀| ≤ N₀(a)`, `e^{w_f/2} ≤ N₀(a)P`;
* the conclusions of Corollary `depthobsv4:filtered` hold for the multiplier `ω_*` with this cutoff, with constants which
  are uniform in the chart parameters. -/
theorem coldtrajv5_scalarcut_final {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ (ρ : ℕ), 2 ≤ ρ → pExp ρ < ν⁻¹ → ∀ (Kminus Kplus : ℝ), 0 < Kminus → Kminus ≤ Kplus →
      ∀ (M₀ Nh : PosPoly) (Rphys Ccut : ℝ), 0 < Rphys → 0 < Ccut → ∀ (j : ℕ) (c₀ : ℝ), 0 ≤ c₀ →
        ∃ (N₀ : PosPoly) (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
          ∀ y : ChartState, β₀ ≤ y.β → Kminus ≤ y.K → y.K ≤ Kplus →
            |y.h| ≤ Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β →
            let w_f := sSup (profW ν y.β '' Ici 0)
            let A₀ := w_f - calW y.β - 2 * y.h
            (∀ x ∈ Icc 0 (Ccut * y.Xi ρ Rphys), -(y.B ρ) ≤ y.yh ν x ∧ y.yh ν x = A₀ - refDepth ν y.β x) ∧
            (∀ x ≥ 0, 0 ≤ refDepth ν y.β x ∧ profEvalE ν y.β x = Real.exp (w_f - refDepth ν y.β x)) ∧
            |A₀| ≤ N₀.eval (y.a ν) ∧ Real.exp (w_f / 2) ≤ N₀.eval (y.a ν) * y.P ν ∧
            ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha : 0 < Actual.famA canonK canonK' ν y.β)
              (hwm : Measurable (chartOmega ν ρ j M₀ c₀ Rphys Ccut y)) (Kw : ℝ) (hKw0 : 0 ≤ Kw)
              (hwb : ∀ x, |chartOmega ν ρ j M₀ c₀ Rphys Ccut y x| ≤ Kw),
              BoostedBounds canonK canonK' ν y.β M H J Kg c₁ c₂ ω c KN DN C_mom hν1 hν2 ha
                (chartOmega ν ρ j M₀ c₀ Rphys Ccut y) (mulOp (chartOmega ν ρ j M₀ c₀ Rphys Ccut y) hwm hKw0 hwb) := by
  obtain ⟨ε₁, hε₁, h⟩ := filtered_of_pointwise canonColdFamily hM0 hH6 hJ0 hKg0 hc₁ hc₁₂ hω hωs hd₀
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun {ν} hL1 hL2 ρ hρ hpL Kminus Kplus hKm hKmp M₀ Nh Rphys Ccut hR hC j c₀ hc₀ => ?_⟩
  have hν0 : 0 < ν := inv_pos.mp (one_pos.trans hL1)
  have hν2 : ν < 1 := by
    by_contra h0
    exact absurd (inv_le_one_of_one_le₀ (not_lt.mp h0)) (not_le.mpr hL1)
  have hL3 : ν⁻¹ ≤ 2 := by have := min_le_right ε₁ 1; linarith
  have hν1 : 1 / 2 ≤ ν := by
    rw [one_div]; exact inv_le_of_inv_le₀ hν0 hL3
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨N0, βs, hβs1, hsc1, hsc2⟩ := coldtrajv5_scalarcut_of ν ρ Kminus Kplus hν1 hν2 hρ hpL hKm hKmp M₀ Nh Rphys Ccut hR hC
  obtain ⟨NH, βH, hβH, hsc3⟩ := hsc2 j c₀ 3 hc₀ (by norm_num)
  obtain ⟨K_up, hKup⟩ : ∃ K_up, K_up = ∑ k ∈ Finset.range (NH.deg + 1), NH.coeff k := ⟨_, rfl⟩
  have hKup0 : 0 ≤ K_up := by rw [hKup]; exact Finset.sum_nonneg fun k _ => NH.nonneg k
  obtain ⟨c, KN, DN, C_mom, β₁, hc, hKN, hCm, hmain⟩ := h hL1 (hL2.trans_le (add_le_add le_rfl (min_le_left _ _)))
    (K_up := K_up) (m_up := (NH.deg : ℝ)) hKup0
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family canonColdFamily hν1 hν2
  obtain ⟨β_ef, -, hEF⟩ := profile_EF_sup_family canonColdFamily hν1 hν2.le
  obtain ⟨βd, -, hdep⟩ := refDepth_bounds
  refine ⟨N0.add (PosPoly.const (Real.exp 5) (Real.exp_pos 5)), c, KN, DN, C_mom,
    max (max βH β₁) (max β_st (max β_ef βd)), hc, hKN, hCm, fun y hy hK1 hK2 hh => ?_⟩
  have g1 : βH ≤ y.β := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have g2 : β₁ ≤ y.β := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
  have g3 : β_st ≤ y.β := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have g4 : β_ef ≤ y.β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy
  have g5 : βd ≤ y.β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy
  obtain ⟨r1, r2, r3⟩ := hsc1 y (hβH.trans g1) hK1 hK2 hh
  have r4 := hsc3 y g1 hK1 hK2 hh
  obtain ⟨ha, hP0, _, _, ha1, hP1, -, hbd⟩ := hmain y.β g2
  obtain ⟨hEc, -, hEb⟩ := hEF y.β g4
  obtain ⟨-, -, hd3, -⟩ := hdep ν hνI y.β g5
  have hprof : (prof canonK canonK' ν y.β).E = profE canonK canonK' y.β ν (mZero canonK canonK' y.β ν) := by
    obtain ⟨ha_s, hs2⟩ := hst y.β g3
    obtain ⟨-, hcp, -⟩ := hs2 ha_s
    exact (prof_spec ⟨Canon.prof canonK canonK' ν y.β, hcp.1, hcp.2.1, fun x => congrFun hcp.2.2 x⟩).1
  have hEe : ∀ x, 0 ≤ x → (prof canonK canonK' ν y.β).E x = profEvalE ν y.β x := fun x hx => by
    rw [hprof, profEvalE_eq_profE hx]
  have hP : y.P ν = Actual.famP canonK canonK' ν y.β := rfl
  have haa : y.a ν = Actual.famA canonK canonK' ν y.β := rfl
  -- continuity on `[0, ∞)`
  have cE : ContinuousOn (profEvalE ν y.β) (Ici 0) := hEc.congr fun x hx => profEvalE_eq_profE hx
  have cW : ContinuousOn (profW ν y.β) (Ici 0) := by
    refine (cE.log fun x _ => (Real.exp_pos _).ne').congr fun x _ => ?_
    exact (Real.log_exp _).symm
  have cd : ContinuousOn (refDepth ν y.β) (Ici 0) := by
    unfold refDepth; exact continuousOn_const.sub cW
  have cy : ContinuousOn (y.yh ν) (Ici 0) := by
    unfold ChartState.yh; exact cW.sub continuousOn_const
  obtain ⟨V, hV⟩ : ∃ V, V = Icc 0 (Ccut * y.Xi ρ Rphys) := ⟨_, rfl⟩
  have hV0 : ∀ x ∈ V, 0 ≤ x := fun x hx => by rw [hV] at hx; exact hx.1
  have hVI : V ⊆ Ici 0 := fun x hx => hV0 x hx
  have hVm : MeasurableSet V := by rw [hV]; exact measurableSet_Icc
  have hlaw : Continuous (fun z : ℝ => lawQB ρ (y.B ρ) z) := by unfold lawQB; fun_prop
  have hcw : ContinuousOn (fun x => √(profEvalE ν y.β x) * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)) *
      (1 + refDepth ν y.β x) ^ j * Real.exp (c₀ * deltaScale M₀ ρ (y.a ν) y.β * refDepth ν y.β x)) V :=
    ((((cE.mono hVI).sqrt).mul (Real.continuous_exp.comp_continuousOn (hlaw.comp_continuousOn (cy.mono hVI)))).mul
      ((continuousOn_const.add (cd.mono hVI)).pow j)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (cd.mono hVI)))
  have hwm : Measurable (chartOmega ν ρ j M₀ c₀ Rphys Ccut y) := by
    classical
    have h1 := hcw.measurable_piecewise (g := (0 : ℝ → ℝ)) continuousOn_const hVm
    rw [Set.piecewise_eq_indicator, hV] at h1
    exact h1
  have hw0 : ∀ x, 0 ≤ chartOmega ν ρ j M₀ c₀ Rphys Ccut y x := fun x => by
    unfold chartOmega
    refine Set.indicator_nonneg (fun x hx => ?_) x
    have := r2 x hx.1
    positivity
  have hA1 : 0 ≤ 1 + Actual.famA canonK canonK' ν y.β := by linarith
  have hA2 : 0 ≤ (1 + Actual.famA canonK canonK' ν y.β) ^ (NH.deg : ℝ) := Real.rpow_nonneg hA1 _
  have hup : ∀ x, |chartOmega ν ρ j M₀ c₀ Rphys Ccut y x| ≤
      K_up * (1 + Actual.famA canonK canonK' ν y.β) ^ (NH.deg : ℝ) * √((prof canonK canonK' ν y.β).E x) +
        Actual.famP canonK canonK' ν y.β ^ (-(3 : ℝ)) := fun x => by
    rw [abs_of_nonneg (hw0 x)]
    have hn1 : 0 ≤ Actual.famP canonK canonK' ν y.β ^ (-(3 : ℝ)) := Real.rpow_nonneg hP0.le _
    have hn2 : 0 ≤ K_up * (1 + Actual.famA canonK canonK' ν y.β) ^ (NH.deg : ℝ) := by positivity
    unfold chartOmega
    by_cases hx : x ∈ Icc 0 (Ccut * y.Xi ρ Rphys)
    · rw [Set.indicator_of_mem hx, hEe x hx.1]
      have h1 := r4 x hx
      have h2 : NH.eval (y.a ν) ≤ K_up * (1 + Actual.famA canonK canonK' ν y.β) ^ (NH.deg : ℝ) := by
        rw [Real.rpow_natCast, hKup]
        have h3 : (1 : ℝ) ≤ y.a ν := by rw [haa]; exact ha1
        refine (DynCold.posPoly_eval_le NH h3).trans ?_
        have h4 : (0 : ℝ) ≤ y.a ν := by linarith
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 ?_ _) (by rw [← hKup]; exact hKup0)
        rw [haa]; linarith
      refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) (le_of_eq ?_))
      rw [hP]
    · rw [Set.indicator_of_notMem hx]
      positivity
  obtain ⟨Kw, hKw⟩ : ∃ Kw, Kw = K_up * (1 + Actual.famA canonK canonK' ν y.β) ^ (NH.deg : ℝ) *
      √((prof canonK canonK' ν y.β).KE) + Actual.famP canonK canonK' ν y.β ^ (-(3 : ℝ)) := ⟨_, rfl⟩
  have hKw0 : 0 ≤ Kw := by rw [hKw]; positivity
  have hwb : ∀ x, |chartOmega ν ρ j M₀ c₀ Rphys Ccut y x| ≤ Kw := fun x => by
    refine (hup x).trans ?_
    rw [hKw]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((prof canonK canonK' ν y.β).hEb x)) ?_) le_rfl
    positivity
  have hsup : ∀ x, y.yh ν x = sSup (profW ν y.β '' Ici 0) - calW y.β - 2 * y.h - refDepth ν y.β x := fun x => by
    unfold ChartState.yh ChartState.Wh refDepth; ring
  have hNN : (N0.add (PosPoly.const (Real.exp 5) (Real.exp_pos 5))).eval (y.a ν) = N0.eval (y.a ν) + Real.exp 5 := by
    rw [PosPoly.eval_add, PosPoly.eval_const]
  have hN0 : 0 ≤ N0.eval (y.a ν) := N0.eval_nonneg (by rw [haa]; linarith)
  refine ⟨fun x hx => ⟨r1 x hx, hsup x⟩, fun x hx => ⟨r2 x hx, ?_⟩, ?_, ?_, hν1, hν2, ha, hwm, Kw, hKw0, hwb, ?_⟩
  · unfold refDepth profEvalE; congr 1; ring
  · rw [hNN]
    have h1 : sSup (profW ν y.β '' Ici 0) - calW y.β - 2 * y.h = sSup (profW ν y.β '' Ici 0) - y.Wh := by
      unfold ChartState.Wh; ring
    rw [h1]
    linarith [Real.exp_pos 5]
  · have hP0' : 0 < refP ν y.β := hP0
    have h1 : sSup (profW ν y.β '' Ici 0) / 2 ≤ 5 + Real.log (refP ν y.β) := by linarith [(abs_le.mp hd3).2]
    calc Real.exp (sSup (profW ν y.β '' Ici 0) / 2) ≤ Real.exp (5 + Real.log (refP ν y.β)) := Real.exp_le_exp.mpr h1
      _ = Real.exp 5 * refP ν y.β := by rw [Real.exp_add, Real.exp_log hP0']
      _ ≤ (N0.add (PosPoly.const (Real.exp 5) (Real.exp_pos 5))).eval (y.a ν) * y.P ν := by
          rw [hNN]
          exact mul_le_mul_of_nonneg_right (by linarith) hP0'.le
  · exact hbd hwm hKw0 hwb hup

end ThermoBlowup.Dyn.V
