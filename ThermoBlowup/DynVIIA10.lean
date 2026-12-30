/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 10): Helpers, Regularity/Measurability, and Rows A & B for `#35 fimiv7:interior`

Delivers:
- Algebraic helpers (`thetaCore`, `frakC_bounds`, `exists_posPoly_frakC`, `augYNorm_add_le`,
  `augYNormWithDeriv_add_le`, `augYNormWithDeriv_mul_le_smul`, `splitKernel_pairVec_eq`,
  `toLpOU_phi_eq`, `psiFn_remR_eq_zero`, `rpow_comparable_exp_a`, `interior_scale_dominance`),
- `interior_regularity_and_meas`: `C¹(Ioi 0)` regularity of `filtWu/v`, exact
  `dilOp V = dilOp W + q_w dilOp χ_w + q_a dilOp χ_a` under `ExactGaugeH3`, and joint measurability
  of all fields, derivatives, and modal coefficients on `Icc s₀ S ×ˢ univ`,
- Uniform `thetaCore` bounds for ALL Group A and Group B rows of `dividedH_u'/v'`:
  - `interior_row_A1` (`Q_t(c_t D V_t)`),
  - `interior_row_A2a` (`Q_t(nonlinExp_t)` via `fimiv7_allpairinterface_of`),
  - `interior_row_A2b` (`Q_t(annDiff_t)` via `annDiff_prep_and_env`),
  - `interior_row_A3` (`Q_t(e_t (F_0 - Ṡ))` via `fimiv7_P32_profiles_proved`),
  - `interior_row_A4` (`Q_t(-μ_t (V_u, 0))` via `fimiv7_P32_of`),
  - `interior_row_A6` (`Q_t(0, ε_t y_h)` via `fimiv7_P32_profiles_proved`),
  - `interior_row_A7` (`Q_t(b_t e_t Ḟ_a)` via `Need.interior_parts34` + `fimiv7_phase_of`),
  - `interior_row_A8` (`Q_t(b_t (2 h_s - ε_t) F_a)` via `fimiv7_Farow_of`),
  - `interior_row_A9` (`Q_t(cutRes'_t)`),
  - `interior_rows_B` (`-e_t ∑_i ψ̇_i(R_t) φ_i` and `-e_t ∑_i q_{i,t} M_{i,t}`).
-/
import ThermoBlowup.DynVIIA9

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Algebraic helpers, `thetaCore`, `augYNorm` algebra, and `splitKernel` on `(-Fa, 1)` -/

/-- The parameter-free smallness core of `interiorTheta`:
`interiorTheta ν ρ M₀ Nθ H' ys = Nθ.eval (ys.a ν) * thetaCore ν ρ M₀ H' ys`. -/
noncomputable def thetaCore (ν : ℝ) (ρ : ℕ) (M₀ : PosPoly) (H' : ℝ) (ys : ChartState) : ℝ :=
  let a := ys.a ν
  let P := ys.P ν
  let e := ys.speedE ν ρ
  let μ := ys.mu ν
  let Δ := deltaScale M₀ ρ a ys.β
  let B := ys.B ρ
  let p := pExp ρ
  Δ + (e + μ) * √P / Δ + μ * √P + e * P + P ^ (-p) + μ * P ^ (2 - p) + (B * Δ)⁻¹ + P ^ (-H')

lemma interiorTheta_eq_mul_thetaCore (ν : ℝ) (ρ : ℕ) (M₀ Nθ : PosPoly) (H' : ℝ) (ys : ChartState) :
    interiorTheta ν ρ M₀ Nθ H' ys = Nθ.eval (ys.a ν) * thetaCore ν ρ M₀ H' ys := rfl

lemma thetaCore_terms_nonneg {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    let a := ys.a ν
    let P := ys.P ν
    let e := ys.speedE ν ρ
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a ys.β
    let B := ys.B ρ
    let p := pExp ρ
    0 ≤ Δ ∧ 0 ≤ (e + μ) * √P / Δ ∧ 0 ≤ μ * √P ∧ 0 ≤ e * P ∧
    0 ≤ P ^ (-p) ∧ 0 ≤ μ * P ^ (2 - p) ∧ 0 ≤ (B * Δ)⁻¹ ∧ 0 ≤ P ^ (-H') ∧
    0 ≤ thetaCore ν ρ M₀ H' ys := by
  have hΔ_pos : 0 < deltaScale M₀ ρ (ys.a ν) ys.β := by
    unfold deltaScale
    exact mul_pos (PosPoly.eval_pos M₀ ha) (Real.rpow_pos_of_pos hβ _)
  have h1 : 0 ≤ deltaScale M₀ ρ (ys.a ν) ys.β := hΔ_pos.le
  have h2 : 0 ≤ (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) / deltaScale M₀ ρ (ys.a ν) ys.β := by positivity
  have h3 : 0 ≤ ys.mu ν * √(ys.P ν) := by positivity
  have h4 : 0 ≤ ys.speedE ν ρ * ys.P ν := by positivity
  have h5 : 0 ≤ (ys.P ν) ^ (-pExp ρ) := Real.rpow_nonneg hP.le _
  have h6 : 0 ≤ ys.mu ν * (ys.P ν) ^ (2 - pExp ρ) := mul_nonneg hμ (Real.rpow_nonneg hP.le _)
  have h7 : 0 ≤ (ys.B ρ * deltaScale M₀ ρ (ys.a ν) ys.β)⁻¹ := by positivity
  have h8 : 0 ≤ (ys.P ν) ^ (-H') := Real.rpow_nonneg hP.le _
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  unfold thetaCore
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

lemma state_β_eq (y : ChartTraj) (s : ℝ) : (y.state s).β = y.β s := rfl
lemma state_a_eq (ν : ℝ) (y : ChartTraj) (s : ℝ) : (y.state s).a ν = refA ν (y.β s) := rfl
lemma state_P_eq (ν : ℝ) (y : ChartTraj) (s : ℝ) : (y.state s).P ν = refP ν (y.β s) := rfl
lemma state_mu_eq (ν : ℝ) (y : ChartTraj) (s : ℝ) : (y.state s).mu ν = refMu ν (y.β s) := rfl

lemma thetaCore_ge_delta {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    deltaScale M₀ ρ (ys.a ν) ys.β ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_delta_add_B_delta_inv {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    deltaScale M₀ ρ (ys.a ν) ys.β + (ys.B ρ * deltaScale M₀ ρ (ys.a ν) ys.β)⁻¹ ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_e_sqrtP_div_delta {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    ys.speedE ν ρ * √(ys.P ν) / deltaScale M₀ ρ (ys.a ν) ys.β ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  have h1 : ys.speedE ν ρ * √(ys.P ν) / deltaScale M₀ ρ (ys.a ν) ys.β ≤
      (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) / deltaScale M₀ ρ (ys.a ν) ys.β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hμ]) (Real.sqrt_nonneg _)) htc.1
  have h2 : (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) / deltaScale M₀ ρ (ys.a ν) ys.β ≤ thetaCore ν ρ M₀ H' ys := by
    unfold thetaCore; linarith only [htc.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]
  exact h1.trans h2

lemma thetaCore_ge_mu_sqrtP {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    ys.mu ν * √(ys.P ν) ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_e_P {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    ys.speedE ν ρ * ys.P ν ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_e_P_add_mu_sqrtP {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    ys.speedE ν ρ * ys.P ν + ys.mu ν * √(ys.P ν) ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_P_neg_p {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    (ys.P ν) ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_P_neg_p_add_mu_P_2_sub_p {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    (ys.P ν) ^ (-pExp ρ) + ys.mu ν * (ys.P ν) ^ (2 - pExp ρ) ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.2.2.1, htc.2.2.2.2.2.2.2.1]

lemma thetaCore_ge_P_neg_H' {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β) (he : 0 ≤ ys.speedE ν ρ)
    (hμ : 0 ≤ ys.mu ν) (hB : 0 < ys.B ρ) :
    (ys.P ν) ^ (-H') ≤ thetaCore ν ρ M₀ H' ys := by
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ hB
  unfold thetaCore; linarith only [htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.1, htc.2.2.2.2.2.1, htc.2.2.2.2.2.2.1]

lemma toLpOU_congr_pos {a : ℝ} {f g : ℝ → ℂ} (hfg : ∀ x > 0, f x = g x) :
    R10.toLpOU a f = R10.toLpOU a g := by
  have hae : f =ᵐ[ouMeasure a] g := by
    filter_upwards [ouMeasure_ae_pos a] with x hx; exact hfg x hx
  unfold R10.toLpOU
  have hm : MemLp f 2 (ouMeasure a) ↔ MemLp g 2 (ouMeasure a) :=
    ⟨fun h => h.ae_eq hae, fun h => h.ae_eq hae.symm⟩
  by_cases hf : MemLp f 2 (ouMeasure a)
  · have hg := hm.mp hf
    rw [dite_eq_left hf, dite_eq_left hg]
    exact MeasureTheory.MemLp.toLp_congr hf hg hae
  · have hg : ¬ MemLp g 2 (ouMeasure a) := fun h => hf (hm.mpr h)
    rw [dite_eq_right hf, dite_eq_right hg]

lemma prepFnNorm_congr_nonneg {a P H J K : ℝ} {f1 g1 f2 g2 : ℝ → ℝ}
    (hK : 0 ≤ cutPoint K P) (hfg : ∀ x ≥ 0, f1 x = f2 x ∧ g1 x = g2 x) :
    prepFnNorm a P H J K f1 g1 = prepFnNorm a P H J K f2 g2 := by
  unfold prepFnNorm prepNorm
  have h1 : (∫ x in Ioi (0 : ℝ), (f1 x ^ 2 + g1 x ^ 2) * gw a x) =
      ∫ x in Ioi (0 : ℝ), (f2 x ^ 2 + g2 x ^ 2) * gw a x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [(hfg x (le_of_lt hx)).1, (hfg x (le_of_lt hx)).2]
  have h2 : (fun x => |f1 x| + |g1 x|) '' Icc (0 : ℝ) 3 = (fun x => |f2 x| + |g2 x|) '' Icc (0 : ℝ) 3 := by
    ext z; simp only [mem_image, mem_Icc]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      rw [(hfg x hx.1).1, (hfg x hx.1).2]
  have h3 : (fun x => (1 + x) ^ (-J) * |f1 x|) '' Ici (1 + (K * Real.log P - innerC0) / P) =
      (fun x => (1 + x) ^ (-J) * |f2 x|) '' Ici (1 + (K * Real.log P - innerC0) / P) := by
    ext z; simp only [mem_image, mem_Ici]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      rw [(hfg x (hK.trans hx)).1]
  rw [h1, h2, h3]

lemma cutResU'_zero {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) :
    y.cutResU' ν ρ χ F T I s 0 = 0 := by
  have hχ1 : χ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with z hz
    exact hχ.2.2.2.1 z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
  have h0 : χ 0 = 1 := hχ.2.2.2.1 0 (by simp [hR.le])
  have hd1 : deriv χ 0 = 0 := hχ1.deriv_eq.trans (deriv_const 0 (1 : ℝ))
  have hd2_ev : deriv χ =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with z hz
    have hz1 : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact hχ.2.2.2.1 w (abs_le.mpr ⟨hw.1.le, hw.2.le⟩)
    exact hz1.deriv_eq.trans (deriv_const z (1 : ℝ))
  have hd2 : deriv (deriv χ) 0 = 0 := hd2_ev.deriv_eq.trans (deriv_const 0 (0 : ℝ))
  unfold ChartTraj.cutResU' ChartState.cutVu ChartState.cutVv nonlinExpOnlyU lawRemLhU
  simp only [mul_zero, h0, hd1, hd2, one_mul, sub_self, mul_zero, zero_mul, add_zero, neg_zero]

lemma cutResV'_zero {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) :
    y.cutResV' ν ρ χ F T I s 0 = 0 := by
  have hχ1 : χ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with z hz
    exact hχ.2.2.2.1 z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
  have h0 : χ 0 = 1 := hχ.2.2.2.1 0 (by simp [hR.le])
  have hd1 : deriv χ 0 = 0 := hχ1.deriv_eq.trans (deriv_const 0 (1 : ℝ))
  have hd2_ev : deriv χ =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with z hz
    have hz1 : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact hχ.2.2.2.1 w (abs_le.mpr ⟨hw.1.le, hw.2.le⟩)
    exact hz1.deriv_eq.trans (deriv_const z (1 : ℝ))
  have hd2 : deriv (deriv χ) 0 = 0 := hd2_ev.deriv_eq.trans (deriv_const 0 (0 : ℝ))
  unfold ChartTraj.cutResV' ChartState.cutVu ChartState.cutVv nonlinExpOnlyV lawRemLhV
  simp only [mul_zero, h0, hd1, hd2, one_mul, sub_self, mul_zero, zero_mul, add_zero, neg_zero]

lemma frakC_bounds (tp : CoarseTubeParams) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ tp.frakC a ∧
    tp.CP.eval a ≤ tp.frakC a ∧
    tp.K1.eval a ≤ tp.frakC a ∧
    tp.Xstar.eval a ≤ tp.frakC a ∧
    tp.CD.eval a ≤ tp.frakC a ∧
    tp.CZ.eval a ≤ tp.frakC a ∧
    tp.K.eval a ≤ tp.frakC a ∧
    tp.Qstar.eval a ≤ tp.frakC a ∧
    (1 + tp.CD.eval a + tp.CZ.eval a + tp.K.eval a + tp.Qstar.eval a) ^ 2 ≤ tp.frakC a := by
  unfold CoarseTubeParams.frakC
  have hCP := tp.CP.eval_nonneg ha
  have hK1 := tp.K1.eval_nonneg ha
  have hX := tp.Xstar.eval_nonneg ha
  have hCD := tp.CD.eval_nonneg ha
  have hCZ := tp.CZ.eval_nonneg ha
  have hK := tp.K.eval_nonneg ha
  have hQ := tp.Qstar.eval_nonneg ha
  set s := 1 + tp.CD.eval a + tp.CZ.eval a + tp.K.eval a + tp.Qstar.eval a
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith only [hCD, hCZ, hK, hQ]
  have hs_le_sq : s ≤ s ^ 2 := by nlinarith only [hs1]
  have hsq_nn : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨by linarith only [hCP, hK1, hX, hsq_nn],
    by linarith only [hK1, hX, hsq_nn],
    by linarith only [hCP, hX, hsq_nn],
    by linarith only [hCP, hK1, hsq_nn],
    by linarith only [hCP, hK1, hX, hs_le_sq, hCZ, hK, hQ],
    by linarith only [hCP, hK1, hX, hs_le_sq, hCD, hK, hQ],
    by linarith only [hCP, hK1, hX, hs_le_sq, hCD, hCZ, hQ],
    by linarith only [hCP, hK1, hX, hs_le_sq, hCD, hCZ, hK],
    by linarith only [hCP, hK1, hX]⟩

lemma exists_posPoly_frakC (tp : CoarseTubeParams) :
    ∃ Nf : PosPoly, ∀ a : ℝ, tp.frakC a = Nf.eval a := by
  let S : PosPoly := (((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar)
  let Nf : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CP).add tp.K1).add tp.Xstar).add (S.mul S)
  refine ⟨Nf, fun a => ?_⟩
  unfold CoarseTubeParams.frakC
  dsimp only [Nf, S]
  simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  ring

lemma augYNorm_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) {x y : AugSpace a}
    (hx : R10.pairFormDomain D.ha x.1) (hy : R10.pairFormDomain D.ha y.1) :
    S.augYNorm M (x + y) ≤ S.augYNorm M x + S.augYNorm M y := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  dsimp only
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) M (x + y).1 ≤
      R10.y0Norm D.ha D.prof (refP ν β) M x.1 + R10.y0Norm D.ha D.prof (refP ν β) M y.1 := by
    rw [Prod.fst_add]
    exact R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos hx hy
  have h2 : ‖(x + y).2‖ ≤ ‖x.2‖ + ‖y.2‖ := norm_add_le x.2 y.2
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (x + y).1‖ ≤
      ‖(refP ν β : ℂ) * S.ellCLM x.1‖ + ‖(refP ν β : ℂ) * S.ellCLM y.1‖ := by
    rw [Prod.fst_add, map_add, mul_add]
    exact norm_add_le _ _
  linarith only [h1, h2, h3]

lemma augYNormWithDeriv_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) {x y : AugSpace a} {kx ky : ℂ}
    (hx : R10.pairFormDomain D.ha x.1) (hy : R10.pairFormDomain D.ha y.1) :
    S.augYNormWithDeriv M (x + y) (kx + ky) ≤
      S.augYNormWithDeriv M x kx + S.augYNormWithDeriv M y ky := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  dsimp only
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) M (x + y).1 ≤
      R10.y0Norm D.ha D.prof (refP ν β) M x.1 + R10.y0Norm D.ha D.prof (refP ν β) M y.1 := by
    rw [Prod.fst_add]
    exact R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos hx hy
  have h2 : ‖(x + y).2‖ ≤ ‖x.2‖ + ‖y.2‖ := norm_add_le x.2 y.2
  have h3 : ‖kx + ky‖ ≤ ‖kx‖ + ‖ky‖ := norm_add_le kx ky
  linarith only [h1, h2, h3]

lemma augYNormWithDeriv_mul_le_smul {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) {c : ℝ} (hc : 0 < c) {x : AugSpace a} (k : ℂ)
    (hx : R10.pairFormDomain D.ha x.1) :
    c * S.augYNormWithDeriv M x k ≤ S.augYNormWithDeriv M ((c : ℂ) • x) ((c : ℂ) * k) := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  dsimp only
  have hcx_dom : R10.pairFormDomain D.ha ((c : ℂ) • x).1 := hx.smul (c : ℂ)
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) M x.1 ≤
      c⁻¹ * R10.y0Norm D.ha D.prof (refP ν β) M ((c : ℂ) • x).1 := by
    have heq : x.1 = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • x).1 := by
      rw [Prod.smul_fst, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [heq]
    have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos ((c⁻¹ : ℝ) : ℂ) hcx_dom
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at hsm
  have h1' : c * R10.y0Norm D.ha D.prof (refP ν β) M x.1 ≤
      R10.y0Norm D.ha D.prof (refP ν β) M ((c : ℂ) • x).1 := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  have h2 : c * ‖x.2‖ = ‖((c : ℂ) • x).2‖ := by
    rw [Prod.smul_snd, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have h3 : c * ‖k‖ = ‖(c : ℂ) * k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  linarith only [h1', h2, h3]

/-- Exact action of `S.splitKernel τ` on the pair eigenvector `(-Fa, 1)` (unconditional from
`fimiv7_spectral_proved` + `SemigroupReal.semigroup_eigen_of_sectorial`). -/
lemma splitKernel_pairVec_eq {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        ∀ τ : ℝ, S.splitKernel τ (-Fa, (1 : ℂ)) =
          if 0 < τ then Real.exp (-(P * τ)) • (-Fa, (1 : ℂ)) else 0 := by
  obtain ⟨βsp, hβsp_min, hsp⟩ := fimiv7_spectral_proved PF
  refine ⟨βsp, hβsp_min, fun β hβ hβs => ?_⟩
  dsimp only
  intro τ
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set a := refA ν β
  set P := refP ν β
  set Fa := refColAt ν β a
  obtain ⟨_, ⟨hdomF, hF_eig⟩, _, hunst⟩ := hsp β hβ hβs
  have hPsi_zero : ∀ j ∈ unstableModes, S.PsiAug j (-Fa, (1 : ℂ)) = 0 := fun j hj => by
    rw [(hunst j hj).2.2.2.1 (-Fa) 1, map_neg, one_mul, neg_add_cancel]
  have hPu : S.projUnstable (-Fa, (1 : ℂ)) = 0 := by
    unfold FiveModeData.projUnstable
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by
      rw [ContinuousLinearMap.smulRight_apply, hPsi_zero j hj, zero_smul]
  have hPs : S.projStable (-Fa, (1 : ℂ)) = (-Fa, (1 : ℂ)) := by
    unfold FiveModeData.projStable
    simp only [sub_apply, ContinuousLinearMap.id_apply, hPu, sub_zero]
  have hDense : Dense (SemigroupReal.augDom D.ha : Set (AugSpace a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
  unfold FiveModeData.splitKernel
  by_cases hτ : 0 < τ
  · simp only [ite_eq_left hτ, hPs]
    have h := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense ⟨(-Fa, 1), hdomF⟩ hτ.le
      (by show S.augLinOp ⟨(-Fa, 1), hdomF⟩ = ((-P : ℝ) : ℂ) • (-Fa, (1 : ℂ)); rw [Complex.ofReal_neg]; exact hF_eig)
    rw [neg_mul] at h; exact h
  · simp only [ite_eq_right hτ]
    split_ifs with hlt
    · rw [Finset.sum_eq_zero fun j hj => by rw [hPsi_zero j hj, zero_smul, smul_zero], neg_zero]
    · rfl

/-- Real representation of `(S.phi j : H2Space a)` via `toLpOU`. -/
lemma toLpOU_phi_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    (R10.toLpOU a (fun x => (S.phiU j x : ℂ)), R10.toLpOU a (fun x => (S.phiV j x : ℂ))) =
      (S.phi j : H2Space a) ∧
    MemLp (fun x => (S.phiU j x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure a) := by
  have hdom : R10.pairFormDomain D.ha (S.phi j : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi j).2
  have hae1 : (fun x => (S.phiU j x : ℂ)) =ᵐ[ouMeasure a] (S.phi j : H2Space a).1 := by
    filter_upwards [(ouRep_spec D.ha hdom.1).2.1, ouMeasure_ae_pos a] with x hrep hxpos
    unfold FiveModeData.phiU; rw [abs_of_pos hxpos, hrep]
    exact Complex.ext (by simp) (S.hphi_real j x hxpos.le).1.symm
  have hae2 : (fun x => (S.phiV j x : ℂ)) =ᵐ[ouMeasure a] (S.phi j : H2Space a).2 := by
    filter_upwards [(ouRep_spec D.ha hdom.2).2.1, ouMeasure_ae_pos a] with x hrep hxpos
    unfold FiveModeData.phiV; rw [abs_of_pos hxpos, hrep]
    exact Complex.ext (by simp) (S.hphi_real j x hxpos.le).2.symm
  have hmem1 : MemLp (fun x => (S.phiU j x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (S.phi j : H2Space a).1).ae_eq hae1.symm
  have hmem2 : MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (S.phi j : H2Space a).2).ae_eq hae2.symm
  exact ⟨Prod.ext (Lp.ext ((R10.toLpOU_coeFn_of_memLp hmem1).trans hae1))
    (Lp.ext ((R10.toLpOU_coeFn_of_memLp hmem2).trans hae2)), hmem1, hmem2⟩

/-- Exact central annihilation `S.psiFn i (ys.remRu ...) (ys.remRv ...) = 0` for `i ∈ centralModes`. -/
lemma psiFn_remR_eq_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {ys : ChartState} (hβ : βmin ≤ ys.β)
    (hUu : MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν ys.β)))
    (hUv : MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν ys.β)))
    {i : ModeIdx} (hi : i ∈ centralModes) :
    (PF.five ys.β hβ).psiFn i (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) = 0 := by
  set S := PF.five ys.β hβ
  set qw := ys.modeQ PF ρ χ F T hβ .weak
  set qa := ys.modeQ PF ρ χ F T hβ .amp
  have hw := toLpOU_phi_eq S .weak
  have ha := toLpOU_phi_eq S .amp
  have hsmwU : MemLp (fun x => ((-(qw * S.phiU .weak x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((-(qw * S.phiU .weak x) : ℝ) : ℂ)) = fun x => (-(qw : ℂ)) * (S.phiU .weak x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact hw.2.1.const_mul _
  have hsmwV : MemLp (fun x => ((-(qw * S.phiV .weak x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((-(qw * S.phiV .weak x) : ℝ) : ℂ)) = fun x => (-(qw : ℂ)) * (S.phiV .weak x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact hw.2.2.const_mul _
  have hsmaU : MemLp (fun x => ((-(qa * S.phiU .amp x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((-(qa * S.phiU .amp x) : ℝ) : ℂ)) = fun x => (-(qa : ℂ)) * (S.phiU .amp x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact ha.2.1.const_mul _
  have hsmaV : MemLp (fun x => ((-(qa * S.phiV .amp x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((-(qa * S.phiV .amp x) : ℝ) : ℂ)) = fun x => (-(qa : ℂ)) * (S.phiV .amp x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact ha.2.2.const_mul _
  have hsub1u : MemLp (fun x => ((ys.augUu ν ρ χ F x + -(qw * S.phiU .weak x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((ys.augUu ν ρ χ F x + -(qw * S.phiU .weak x) : ℝ) : ℂ)) =
        fun x => (ys.augUu ν ρ χ F x : ℂ) + ((-(qw * S.phiU .weak x) : ℝ) : ℂ) := by funext x; push_cast; rfl
    rw [this]; exact hUu.add hsmwU
  have hsub1v : MemLp (fun x => ((ys.augUv ν ρ χ T x + -(qw * S.phiV .weak x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν ys.β)) := by
    have : (fun x => ((ys.augUv ν ρ χ T x + -(qw * S.phiV .weak x) : ℝ) : ℂ)) =
        fun x => (ys.augUv ν ρ χ T x : ℂ) + ((-(qw * S.phiV .weak x) : ℝ) : ℂ) := by funext x; push_cast; rfl
    rw [this]; exact hUv.add hsmwV
  have hrewU : ys.remRu PF ρ χ F T hβ = fun x =>
      (ys.augUu ν ρ χ F x + -(qw * S.phiU .weak x)) + -(qa * S.phiU .amp x) := by
    funext x; unfold ChartState.remRu; ring
  have hrewV : ys.remRv PF ρ χ F T hβ = fun x =>
      (ys.augUv ν ρ χ T x + -(qw * S.phiV .weak x)) + -(qa * S.phiV .amp x) := by
    funext x; unfold ChartState.remRv; ring
  rw [hrewU, hrewV, psiFn_add_of_memLp S i hsub1u hsub1v hsmaU hsmaV,
    psiFn_add_of_memLp S i hUu hUv hsmwU hsmwV]
  have hsm1 : S.psiFn i (fun x => -(qw * S.phiU .weak x)) (fun x => -(qw * S.phiV .weak x)) =
      (-qw) * S.psiFn i (S.phiU .weak) (S.phiV .weak) := by
    have h1 : (fun x => -(qw * S.phiU .weak x)) = fun x => (-qw) * S.phiU .weak x := by funext x; ring
    have h2 : (fun x => -(qw * S.phiV .weak x)) = fun x => (-qw) * S.phiV .weak x := by funext x; ring
    rw [h1, h2, psiFn_smul_of_memLp S i (-qw) hw.2.1 hw.2.2]
  have hsm2 : S.psiFn i (fun x => -(qa * S.phiU .amp x)) (fun x => -(qa * S.phiV .amp x)) =
      (-qa) * S.psiFn i (S.phiU .amp) (S.phiV .amp) := by
    have h1 : (fun x => -(qa * S.phiU .amp x)) = fun x => (-qa) * S.phiU .amp x := by funext x; ring
    have h2 : (fun x => -(qa * S.phiV .amp x)) = fun x => (-qa) * S.phiV .amp x := by funext x; ring
    rw [h1, h2, psiFn_smul_of_memLp S i (-qa) ha.2.1 ha.2.2]
  rw [hsm1, hsm2, fiveMode_psiFn_phi S i .weak, fiveMode_psiFn_phi S i .amp]
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [qw, qa, ChartState.modeQ, S]

/-- **Universal `rpow` comparability** between `β ^ r`, `refP ν β ^ r`, and `exp ((r / 2) * refA ν β)`
for ANY real exponent `r : ℝ`. -/
lemma rpow_comparable_exp_a {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (r : ℝ) :
    ∃ (N : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
      ∀ β ≥ β₀,
        let a := refA ν β
        let P := refP ν β
        β ^ r ≤ N.eval a * Real.exp ((r / 2) * a) ∧
        Real.exp ((r / 2) * a) ≤ N.eval a * β ^ r ∧
        P ^ r ≤ N.eval a * Real.exp ((r / 2) * a) ∧
        Real.exp ((r / 2) * a) ≤ N.eval a * P ^ r := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βcmp, hβcmp, hcmp⟩ := exp_a_comparable_beta_P_mu hν1 hν2
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set k : ℕ := ⌈|r|⌉₊
  have hr_le : |r| ≤ (k : ℝ) := Nat.le_ceil |r|
  let N : PosPoly := (PosPoly.const (Real.exp (7 * (k : ℝ)) * (2 : ℝ) ^ k) (by positivity)).mul
    (posOneAdd.pow (2 * k))
  set β₀ : ℝ := max βcmp (max βF 16)
  refine ⟨N, β₀, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16) ((le_max_right _ _).trans (le_max_right _ _)),
    fun β hβ => ?_⟩
  have hc := hcmp β ((le_max_left _ _).trans hβ)
  have hFb := hF β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)) ν hν
  set a := refA ν β
  set P := refP ν β
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have ha1 : 1 ≤ a := by linarith only [hFb.1]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hFb.2.2.2.1]
  have hN_eval : N.eval a = Real.exp (7 * (k : ℝ)) * (2 : ℝ) ^ k * (1 + a) ^ (2 * k) := by
    dsimp only [N]; simp [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]
  have hN_ge : ∀ q : ℝ, 0 ≤ q → q ≤ (k : ℝ) →
      (2 * Real.exp 7 * a ^ 2) ^ q ≤ N.eval a ∧ (Real.exp 7 * a) ^ q ≤ N.eval a := fun q hq hqk => by
    rw [hN_eval]
    have h1a : a ≤ 1 + a := by linarith
    have hbase : 2 * Real.exp 7 * a ^ 2 ≤ 2 * Real.exp 7 * (1 + a) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le h1a 2) (by positivity)
    have hge1 : 1 ≤ 2 * Real.exp 7 * (1 + a) ^ 2 := by
      have : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
      have : 1 ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith only [ha1])
      nlinarith only [‹1 ≤ Real.exp 7›, ‹1 ≤ (1 + a) ^ 2›]
    have hpow : (2 * Real.exp 7 * (1 + a) ^ 2) ^ q ≤ (2 * Real.exp 7 * (1 + a) ^ 2) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 hqk
    have hrew : (2 * Real.exp 7 * (1 + a) ^ 2) ^ (k : ℝ) = Real.exp (7 * (k : ℝ)) * (2 : ℝ) ^ k * (1 + a) ^ (2 * k) := by
      rw [Real.rpow_natCast, mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (k : ℝ) 7]; ring
    have hA : (2 * Real.exp 7 * a ^ 2) ^ q ≤ Real.exp (7 * (k : ℝ)) * (2 : ℝ) ^ k * (1 + a) ^ (2 * k) :=
      (Real.rpow_le_rpow (by positivity) hbase hq).trans (hpow.trans_eq hrew)
    have hB : (Real.exp 7 * a) ^ q ≤ (2 * Real.exp 7 * a ^ 2) ^ q :=
      Real.rpow_le_rpow (by positivity) (by
        have ha2 : a ≤ 2 * a ^ 2 := by nlinarith only [ha1]
        have := mul_le_mul_of_nonneg_left ha2 (Real.exp_pos 7).le
        linarith only [this]) hq
    exact ⟨hA, hB.trans hA⟩
  -- Core nonnegative-exponent lemma for any `x > 0` sandwiched as `exp(-7)*a⁻¹*exp(a/2) ≤ x ≤ 2*exp(7)*a^2*exp(a/2)`
  have hcore : ∀ (x : ℝ), 0 < x →
      Real.exp (-7) * a⁻¹ * Real.exp (a / 2) ≤ x →
      x ≤ 2 * Real.exp 7 * a ^ 2 * Real.exp (a / 2) →
      x ^ r ≤ N.eval a * Real.exp ((r / 2) * a) ∧ Real.exp ((r / 2) * a) ≤ N.eval a * x ^ r := fun x hx hlo hhi => by
    have hlo' : Real.exp (a / 2) ≤ Real.exp 7 * a * x := by
      have h1 := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ Real.exp 7 * a)
      refine le_trans (le_of_eq ?_) h1
      rw [show Real.exp 7 * a * (Real.exp (-7) * a⁻¹ * Real.exp (a / 2)) =
          (Real.exp 7 * Real.exp (-7)) * (a * a⁻¹) * Real.exp (a / 2) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_inv_cancel₀ ha0.ne', one_mul, one_mul]
    rcases le_or_gt 0 r with hr0 | hrn
    · have hrk : r ≤ (k : ℝ) := by rwa [abs_of_nonneg hr0] at hr_le
      have h1 : x ^ r ≤ (2 * Real.exp 7 * a ^ 2) ^ r * Real.exp ((r / 2) * a) := by
        calc x ^ r ≤ (2 * Real.exp 7 * a ^ 2 * Real.exp (a / 2)) ^ r := Real.rpow_le_rpow hx.le hhi hr0
          _ = (2 * Real.exp 7 * a ^ 2) ^ r * (Real.exp (a / 2)) ^ r := Real.mul_rpow (by positivity) (Real.exp_pos _).le
          _ = (2 * Real.exp 7 * a ^ 2) ^ r * Real.exp ((r / 2) * a) := by rw [← Real.exp_mul]; congr 2; ring
      have h2 : Real.exp ((r / 2) * a) ≤ (Real.exp 7 * a) ^ r * x ^ r := by
        calc Real.exp ((r / 2) * a) = (Real.exp (a / 2)) ^ r := by rw [← Real.exp_mul]; congr 1; ring
          _ ≤ (Real.exp 7 * a * x) ^ r := Real.rpow_le_rpow (Real.exp_pos _).le hlo' hr0
          _ = (Real.exp 7 * a) ^ r * x ^ r := Real.mul_rpow (by positivity) hx.le
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (hN_ge r hr0 hrk).1 (Real.exp_pos _).le),
        h2.trans (mul_le_mul_of_nonneg_right (hN_ge r hr0 hrk).2 (Real.rpow_nonneg hx.le _))⟩
    · set q := -r
      have hq0 : 0 ≤ q := by dsimp only [q]; linarith only [hrn]
      have hqk : q ≤ (k : ℝ) := by rw [abs_of_neg hrn] at hr_le; exact hr_le
      have h1 : Real.exp ((q / 2) * a) ≤ (Real.exp 7 * a) ^ q * x ^ q := by
        calc Real.exp ((q / 2) * a) = (Real.exp (a / 2)) ^ q := by rw [← Real.exp_mul]; congr 1; ring
          _ ≤ (Real.exp 7 * a * x) ^ q := Real.rpow_le_rpow (Real.exp_pos _).le hlo' hq0
          _ = (Real.exp 7 * a) ^ q * x ^ q := Real.mul_rpow (by positivity) hx.le
      have h2 : x ^ q ≤ (2 * Real.exp 7 * a ^ 2) ^ q * Real.exp ((q / 2) * a) := by
        calc x ^ q ≤ (2 * Real.exp 7 * a ^ 2 * Real.exp (a / 2)) ^ q := Real.rpow_le_rpow hx.le hhi hq0
          _ = (2 * Real.exp 7 * a ^ 2) ^ q * (Real.exp (a / 2)) ^ q := Real.mul_rpow (by positivity) (Real.exp_pos _).le
          _ = (2 * Real.exp 7 * a ^ 2) ^ q * Real.exp ((q / 2) * a) := by rw [← Real.exp_mul]; congr 2; ring
      have hxr : x ^ r = (x ^ q)⁻¹ := by rw [show r = -q by dsimp only [q]; ring, Real.rpow_neg hx.le]
      have her : Real.exp ((r / 2) * a) = (Real.exp ((q / 2) * a))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; dsimp only [q]; ring
      rw [hxr, her]
      have hxq0 : 0 < x ^ q := Real.rpow_pos_of_pos hx q
      have heq0 : 0 < Real.exp ((q / 2) * a) := Real.exp_pos _
      have h1' : (x ^ q)⁻¹ ≤ N.eval a * (Real.exp ((q / 2) * a))⁻¹ := by
        have hA := h1.trans (mul_le_mul_of_nonneg_right (hN_ge q hq0 hqk).2 hxq0.le)
        rw [inv_le_iff_one_le_mul₀' hxq0, ← mul_assoc, ← div_eq_mul_inv, one_le_div heq0]
        linarith only [hA]
      have h2' : (Real.exp ((q / 2) * a))⁻¹ ≤ N.eval a * (x ^ q)⁻¹ := by
        have hB := h2.trans (mul_le_mul_of_nonneg_right (hN_ge q hq0 hqk).1 heq0.le)
        rw [inv_le_iff_one_le_mul₀' heq0, ← mul_assoc, ← div_eq_mul_inv, one_le_div hxq0]
        linarith only [hB]
      exact ⟨h1', h2'⟩
  have hβ_hi : β ≤ 2 * Real.exp 7 * a ^ 2 * Real.exp (a / 2) :=
    hc.2.1.trans (mul_le_mul_of_nonneg_right (by
      have ha2 : a ≤ 2 * a ^ 2 := by nlinarith only [ha1]
      have := mul_le_mul_of_nonneg_left ha2 (Real.exp_pos 7).le
      linarith only [this]) (Real.exp_pos _).le)
  exact ⟨(hcore β hβ0 hc.1 hβ_hi).1, (hcore β hβ0 hc.1 hβ_hi).2,
    (hcore P hP0 hc.2.2.1 hc.2.2.2.1).1, (hcore P hP0 hc.2.2.1 hc.2.2.2.1).2⟩

/-- Universal scale-dominance inequalities for `ρ ≥ 2`, `pExp ρ < ν⁻¹`, and large `β`. -/
lemma interior_scale_dominance {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    {Kminus Kplus : ℝ} (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) :
    ∃ (C_e β₀ : ℝ), 0 < C_e ∧ 4 < β₀ ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ S →
        ∀ t ∈ Icc s₀ S,
          let yt := y.state t
          let β := y.β t
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let Δ := deltaScale M₀ ρ a β
          let e := yt.speedE ν ρ
          let ε := yt.eps ν ρ
          P⁻¹ ≤ (M₀.coeff 0)⁻¹ * Δ ∧
          β ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ ∧
          β ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δ ^ 2 ∧
          μ ≤ β ^ (-pExp ρ) ∧
          Δ ≤ 1 ∧
          ε ≤ (Ng.eval a + 2) * β ^ (-pExp ρ) ∧
          ε ≤ 1 ∧
          β ^ (-pExp ρ) ≤ C_e * e ∧
          P ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * P ^ (-pExp ρ) * Δ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨_, _, βsp, _, _, _, hsp⟩ := chart_speed_two_sided_of_gauge hν1 hν2 hKm hKmp M₀ Ng
  set Qμ : PosPoly := (PosPoly.const (16 * Real.exp 7) (by positivity)).mul (posOneAdd.pow 3)
  obtain ⟨β1, _, h1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qμ (sub_pos.mpr hpν) one_pos
  obtain ⟨β2, _, h2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le M₀ (sub_pos.mpr hp1) one_pos
  obtain ⟨β3, _, h3⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.add (PosPoly.const 2 two_pos))
    (by linarith only [hp1]) one_pos
  obtain ⟨β4, _, h4⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (sub_pos.mpr hp1)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  set C_e : ℝ := 2 * pExp ρ * ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ)
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hCe_pos : 0 < C_e := by positivity
  set β₀ : ℝ := max (max (max βF βsp) (max β1 β2)) (max (max β3 β4) 16)
  refine ⟨C_e, β₀, hCe_pos, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16)
    ((le_max_right _ _).trans (le_max_right _ _)), fun y s₀ S hctx hβ₀ hH1 t ht => ?_⟩
  have hβ_ge : β₀ ≤ y.β t := hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  set β := y.β t
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set Δ := deltaScale M₀ ρ a β
  have hFt := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge))) ν hν
  have hspt := (hsp y s₀ S hctx ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1).2.2.2.1 t ht
  have h1t := h1 ν hν β ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge)))
  have h2t := h2 ν hν β ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge)))
  have h3t := h3 ν hν β ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)))
  have h4t := h4 ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)))
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ1 : 1 ≤ β := by linarith only [hβ16]
  have hβ0 : 0 < β := by linarith only [hβ16]
  have ha50 : 50000 ≤ a := hFt.1
  have ha0 : 0 < a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := hFt.2.2.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hM0_le : M₀.coeff 0 ≤ M₀.eval a := by
    have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg ha0.le j)) h0
  have hΔ_lo : M₀.coeff 0 * β ^ (1 - pExp ρ) ≤ Δ :=
    mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβ0.le _)
  have hPinv : P⁻¹ ≤ (M₀.coeff 0)⁻¹ * Δ := by
    have h1' : P⁻¹ ≤ β ^ (1 - pExp ρ) := by
      calc P⁻¹ ≤ β⁻¹ := inv_anti₀ hβ0 hFt.2.2.2.2.1
        _ = β ^ (-1 : ℝ) := (Real.rpow_neg_one β).symm
        _ ≤ β ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_le2])
    have h2' : β ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ := by
      have := mul_le_mul_of_nonneg_left hΔ_lo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    exact h1'.trans h2'
  have hbp_Δ : β ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ := by
    have h1' : β ^ (-pExp ρ) ≤ β ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have h2' : β ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ := by
      have := mul_le_mul_of_nonneg_left hΔ_lo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    exact h1'.trans h2'
  have hbp_Δ2 : β ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δ ^ 2 := by
    have h1' : β ^ (-pExp ρ) ≤ β ^ (2 - 2 * pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_le2])
    have hsq : β ^ (2 - 2 * pExp ρ) = (β ^ (1 - pExp ρ)) ^ 2 := by
      rw [sq, ← Real.rpow_add hβ0]; congr 1; ring
    have h2' : (β ^ (1 - pExp ρ)) ^ 2 ≤ ((M₀.coeff 0)⁻¹ * Δ) ^ 2 := by
      have h' : β ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δ := by
        have := mul_le_mul_of_nonneg_left hΔ_lo (inv_nonneg.mpr M₀.pos_zero.le)
        rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
      exact pow_le_pow_left₀ (Real.rpow_nonneg hβ0.le _) h' 2
    rw [mul_pow] at h2'
    exact h1'.trans (hsq ▸ h2')
  have hμ_le : μ ≤ β ^ (-pExp ρ) := by
    have hμP : μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - ν⁻¹) := by
      simpa only [one_div] using hFt.2.2.2.2.2.2.2.2.1
    have hμ1 : μ ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by
      have h' := (le_div_iff₀ hβ0).mpr ((mul_le_mul_of_nonneg_left hFt.2.2.2.2.1 hFt.2.2.2.2.2.2.2.1.le).trans hμP)
      calc μ ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - ν⁻¹) / β := h'
        _ = 16 * Real.exp 7 * a ^ 3 * (β ^ (1 - ν⁻¹) / β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by rw [← Real.rpow_sub hβ0]; congr 2; ring
    have hQeq : Qμ.eval a = 16 * Real.exp 7 * (1 + a) ^ 3 := by
      dsimp only [Qμ]; simp [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]
    rw [hQeq] at h1t
    have ha3 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
    have hpow : β ^ (-ν⁻¹) = β ^ (-(ν⁻¹ - pExp ρ)) * β ^ (-pExp ρ) := by rw [← Real.rpow_add hβ0]; congr 1; ring
    calc μ ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := hμ1
      _ ≤ (16 * Real.exp 7 * (1 + a) ^ 3 * β ^ (-(ν⁻¹ - pExp ρ))) * β ^ (-pExp ρ) := by
          rw [hpow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by positivity))
              (Real.rpow_nonneg hβ0.le _)) (Real.rpow_nonneg hβ0.le _)
      _ ≤ 1 * β ^ (-pExp ρ) := mul_le_mul_of_nonneg_right h1t (Real.rpow_nonneg hβ0.le _)
      _ = β ^ (-pExp ρ) := one_mul _
  have hΔ_le1 : Δ ≤ 1 := by
    unfold Δ deltaScale; have hneg : -(pExp ρ - 1) = 1 - pExp ρ := by ring
    rwa [hneg] at h2t
  have hA_le2 : (y.state t).A ≤ 2 := by
    have hh : |y.h t| ≤ 1 / 8 := by
      have h1' : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ Ng.eval a * Δ := (hH1 t ht).2.2.2.2
      have h4' : Ng.eval a * Δ ≤ 1 / 8 := by
        unfold Δ deltaScale; rw [PosPoly.eval_mul] at h4t
        have hneg : -(pExp ρ - 1) = 1 - pExp ρ := by ring
        rw [hneg] at h4t; linarith only [h4t]
      linarith only [h1', h4', abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
    unfold ChartState.A
    refine (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh).2] : 2 * y.h t ≤ 1 / 4)).trans ?_
    by_contra hlt; push Not at hlt
    have h4p : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt zero_le_two (by norm_num)
    rw [← Real.exp_nat_mul] at h4p; norm_num at h4p; linarith only [h4p, Real.exp_one_lt_d9]
  have hε_le : (y.state t).eps ν ρ ≤ (Ng.eval a + 2) * β ^ (-pExp ρ) := by
    unfold ChartState.eps ChartState.mu
    have he : (y.state t).speedE ν ρ ≤ Ng.eval a * β ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hAμ : (y.state t).A * μ ≤ 2 * β ^ (-pExp ρ) :=
      (mul_le_mul_of_nonneg_right hA_le2 hFt.2.2.2.2.2.2.2.1.le).trans (mul_le_mul_of_nonneg_left hμ_le zero_le_two)
    change (y.state t).speedE ν ρ + (y.state t).A * μ ≤ _
    linarith only [he, hAμ]
  have hε_le1 : (y.state t).eps ν ρ ≤ 1 := by
    rw [PosPoly.eval_add, PosPoly.eval_const] at h3t
    exact hε_le.trans h3t
  have hbp_e : β ^ (-pExp ρ) ≤ C_e * (y.state t).speedE ν ρ := by
    have hKm0 : 0 < (ρ : ℝ) * (Kminus / 2) := mul_pos hρ0 (half_pos hKm)
    have hB_hi : (y.state t).B ρ ≤ (β / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ :=
      Real.rpow_le_rpow (div_nonneg hβ0.le (mul_nonneg hρ0.le (hctx.K_pos t ht).le))
        (div_le_div_of_nonneg_left hβ0.le hKm0 (mul_le_mul_of_nonneg_left (hH1 t ht).1 hρ0.le)) hp0.le
    have hB_pos : 0 < (y.state t).B ρ := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 (hctx.K_pos t ht))) _
    have h1' : a / (2 * pExp ρ * (β / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ) ≤ (y.state t).speedE ν ρ :=
      (div_le_div_of_nonneg_left ha0.le (by positivity) (mul_le_mul_of_nonneg_left hB_hi (by positivity))).trans hspt.1
    have h2' := mul_le_mul_of_nonneg_left h1' hCe_pos.le
    refine le_trans ?_ h2'
    rw [Real.div_rpow hβ0.le hKm0.le, Real.rpow_neg hβ0.le]
    dsimp only [C_e]
    rw [Real.rpow_neg hKm0.le]
    have hrew : 2 * pExp ρ * (((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ)⁻¹ *
        (a / (2 * pExp ρ * (β ^ pExp ρ / ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ))) = a * (β ^ pExp ρ)⁻¹ := by
      set x1 := 2 * pExp ρ; set x2 := ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ; set x3 := β ^ pExp ρ
      have hx1 : x1 ≠ 0 := by positivity
      have hx2 : x2 ≠ 0 := (Real.rpow_pos_of_pos hKm0 (pExp ρ)).ne'
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv x1, mul_inv x3, inv_inv]
      calc x1 * x2⁻¹ * (a * (x1⁻¹ * (x3⁻¹ * x2))) = (x1 * x1⁻¹) * (x2⁻¹ * x2) * (a * x3⁻¹) := by ring
        _ = a * x3⁻¹ := by rw [mul_inv_cancel₀ hx1, inv_mul_cancel₀ hx2, one_mul, one_mul]
    rw [hrew]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_pos_of_pos hβ0 (pExp ρ)).le) (by linarith only [ha50])
  have hP4 : P ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * P ^ (-pExp ρ) * Δ := by
    have h1' : P ^ (-4 : ℝ) ≤ P ^ (-pExp ρ) * P⁻¹ := by
      rw [← Real.rpow_neg_one P, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hp_le2])
    exact h1'.trans ((mul_le_mul_of_nonneg_left hPinv (Real.rpow_nonneg hP0.le _)).trans_eq (by ring))
  exact ⟨hPinv, hbp_Δ, hbp_Δ2, hμ_le, hΔ_le1, hε_le, hε_le1, hbp_e, hP4⟩

/-! ### 2. `InteriorRegMeas` and `interior_regularity_and_meas` -/

/-- Named bundle of `C¹(Ioi 0)` regularity, `D V` decomposition, joint measurability, and 1D
coefficient measurability on `Icc s₀ S` (structure projections avoid deep nested `And.elim` trees). -/
structure InteriorRegMeas {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ) : Prop where
  reg_W : ∀ t ∈ Icc s₀ S, ∀ hβt : βmin ≤ y.β t,
    let yt := y.state t
    let St := PF.five (y.β t) hβt
    ContDiffOn ℝ 1 (yt.filtWu PF ρ χ F T hβt) (Ioi 0) ∧
    ContDiffOn ℝ 1 (yt.filtWv PF ρ χ F T hβt) (Ioi 0) ∧
    (∀ x ≥ 0,
      dilOp (yt.cutVu ν ρ χ F) x = dilOp (yt.filtWu PF ρ χ F T hβt) x +
        yt.modeQ PF ρ χ F T hβt .weak * dilOp (St.chiU .weak) x +
        yt.modeQ PF ρ χ F T hβt .amp * dilOp (St.chiU .amp) x ∧
      dilOp (yt.cutVv ν ρ χ T) x = dilOp (yt.filtWv PF ρ χ F T hβt) x +
        yt.modeQ PF ρ χ F T hβt .weak * dilOp (St.chiV .weak) x +
        yt.modeQ PF ρ χ F T hβt .amp * dilOp (St.chiV .amp) x)
  hm_Zu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).rawZu ν ρ F x else 0)
  hm_Zv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).rawZv ν ρ T x else 0)
  hm_Vu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).cutVu ν ρ χ F x else 0)
  hm_Vv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).cutVv ν ρ χ T x else 0)
  hm_Uu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0)
  hm_Uv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0)
  hm_Ru : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0)
  hm_Rv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0)
  hm_Wu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0 else 0)
  hm_Wv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0 else 0)
  hm_DVu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp ((y.state t).cutVu ν ρ χ F) x else 0)
  hm_DVv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp ((y.state t).cutVv ν ρ χ T) x else 0)
  hm_DWu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0)
  hm_DWv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0)
  hm_NexpU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then nonlinExpU ν ρ χ F T (y.state t) x else 0)
  hm_NexpV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then nonlinExpV ν ρ χ F T (y.state t) x else 0)
  hm_annU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then annDiffU ν ρ χ F T (y.state t) x else 0)
  hm_annV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then annDiffV ν ρ χ F T (y.state t) x else 0)
  hm_cutU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResU' ν ρ χ F T (Icc s₀ S) t x else 0)
  hm_cutV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResV' ν ρ χ F T (Icc s₀ S) t x else 0)
  hm_yh : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).yh ν x else 0)
  hm_FaU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0)
  hm_FaV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0)
  hm_F0U : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refF0U ν (y.β t) x else 0)
  hm_SdotU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refSdotU ν (y.β t) x else 0)
  hm_SdotV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refSdotV ν (y.β t) x else 0)
  hm_FaDotU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refFaDotU ν (y.β t) x else 0)
  hm_FaDotV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then refFaDotV ν (y.β t) x else 0)
  hm_modes : ∀ i ∈ centralModes,
    Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiU i x else 0 else 0) ∧
    Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiV i x else 0 else 0) ∧
    Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotU PF (y.β t) h i x else 0 else 0) ∧
    Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotV PF (y.β t) h i x else 0 else 0)
  hm_cVel : Measurable (fun t => if t ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) t else 0)
  hm_h' : Measurable (fun t => if t ∈ Icc s₀ S then derivWithin y.h (Icc s₀ S) t else 0)
  hm_k' : Measurable (fun t => if t ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) t else 0)
  hm_b : Measurable (fun t => if t ∈ Icc s₀ S then (y.state t).b else 0)
  hm_e : Measurable (fun t => if t ∈ Icc s₀ S then (y.state t).speedE ν ρ else 0)
  hm_ε : Measurable (fun t => if t ∈ Icc s₀ S then (y.state t).eps ν ρ else 0)
  hm_μ : Measurable (fun t => if t ∈ Icc s₀ S then (y.state t).mu ν else 0)
  hm_k : Measurable (fun t => if t ∈ Icc s₀ S then y.k t else 0)
  hm_qpsi : ∀ i ∈ centralModes,
    Measurable (fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T h i else 0 else 0) ∧
    Measurable (fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) else 0 else 0)

set_option maxHeartbeats 1600000 in
/-- **Regularity, `D V` decomposition, and joint measurability on `Icc s₀ S ×ˢ univ`** for all
fields appearing in `#35 fimiv7:interior`. -/
lemma interior_regularity_and_meas {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ)
    (hP34 : Need.interior_parts34 PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧ 4 < β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        (∀ t ∈ Icc s₀ S, β₀ ≤ y.β t) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        InteriorRegMeas PF ρ χ F T y s₀ S := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βp1, hp1⟩ := ProfileC1.refProfile_Icc_contDiffAt canonColdFamily
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨Ncol, βcol, _, hcol⟩ := hcols
  obtain ⟨Nraw, βraw, _, hraw_bd⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨_, _, β34, _, _, hβ34_min, _, _, _, _, _, h34_meas⟩ := hP34
  set β₀ : ℝ := max (max (max βAs βC) (max βp1 βF)) (max (max βcol (max βraw β34)) 16)
  refine ⟨β₀, hβ34_min.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))),
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16) ((le_max_right _ _).trans (le_max_right _ _)),
    fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube => ?_⟩
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ₀ t ht)))
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ₀ t ht)))
  have hβ_p1 : ∀ t ∈ Icc s₀ S, βp1 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ₀ t ht)))
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ₀ t ht)))
  have hβ_col : ∀ t ∈ Icc s₀ S, βcol ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ₀ t ht)))
  have hβ_raw : ∀ t ∈ Icc s₀ S, βraw ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ₀ t ht))))
  have hβ_34 : ∀ t ∈ Icc s₀ S, β34 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ₀ t ht))))
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβ34_min.trans (hβ_34 t ht)
  have hFT_c1 : ∀ t ∈ Icc s₀ S, ContDiff ℝ 1 (F (y.τ t)) ∧ ContDiff ℝ 1 (T (y.τ t)) := fun t ht => by
    have hτ := hctx.τ_mem t ht
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · rw [← h0]
      have hFeq : F 0 = F₀ := funext hctx.sol.initial_F
      have hTeq : T 0 = T₀ := funext hctx.sol.initial_T
      rw [hFeq, hTeq]; exact ⟨hF₀, hT₀⟩
    · exact ⟨(hctx.sol.contDiffSpace_F (y.τ t) ⟨hpos, hτ.2⟩).of_le (by norm_num),
        (hctx.sol.contDiffSpace_T (y.τ t) ⟨hpos, hτ.2⟩).of_le (by norm_num)⟩
  -- Part (1): `ContDiffOn ℝ 1 (Ioi 0)` of `Wu/Wv` and `dilOp V = dilOp W + q_w dilOp χ_w + q_a dilOp χ_a`
  have hpart1 : ∀ t ∈ Icc s₀ S, ∀ hβt : βmin ≤ y.β t,
      let yt := y.state t
      let St := PF.five (y.β t) hβt
      ContDiffOn ℝ 1 (yt.filtWu PF ρ χ F T hβt) (Ioi 0) ∧
      ContDiffOn ℝ 1 (yt.filtWv PF ρ χ F T hβt) (Ioi 0) ∧
      (∀ x ≥ 0,
        dilOp (yt.cutVu ν ρ χ F) x = dilOp (yt.filtWu PF ρ χ F T hβt) x +
          yt.modeQ PF ρ χ F T hβt .weak * dilOp (St.chiU .weak) x +
          yt.modeQ PF ρ χ F T hβt .amp * dilOp (St.chiU .amp) x ∧
        dilOp (yt.cutVv ν ρ χ T) x = dilOp (yt.filtWv PF ρ χ F T hβt) x +
          yt.modeQ PF ρ χ F T hβt .weak * dilOp (St.chiV .weak) x +
          yt.modeQ PF ρ χ F T hβt .amp * dilOp (St.chiV .amp) x) := by
    intro t ht hβt
    set yt := y.state t
    set β := y.β t
    set a := refA ν β
    set μ := refMu ν β
    set Dt := PF.coupled β hβt
    set St := PF.five β hβt
    set Vu := yt.cutVu ν ρ χ F
    set Vv := yt.cutVv ν ρ χ T
    set Wu := yt.filtWu PF ρ χ F T hβt
    set Wv := yt.filtWv PF ρ χ F T hβt
    have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 β (hβ_As t ht)
    have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) := hAs_t.2.2.2.2.2.2.1.1
    have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) := hAs_t.2.2.2.2.2.2.1.2
    have hode := hAs_t.1
    have hpf'_hd : ∀ x > 0, HasDerivAt (profF' ν β)
        ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν) x := fun x hx => by
      have hev : profF' ν β =ᶠ[𝓝 x] ProfileC1.refF' canonK canonK' ν β := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        unfold profF'; split_ifs with h
        · rfl
        · exact absurd (mem_Ioi.mp hz).le h
      have h0 := (hode x hx.le).2.1.congr_of_eventuallyEq hev
      have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
      have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
      have h3 : ProfileC1.refF' canonK canonK' ν β x = profF' ν β x := (hev.eq_of_nhds).symm
      rw [h1, h2, h3] at h0; exact h0
    have hpw'_hd : ∀ x > 0, HasDerivAt (profW' ν β)
        (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a) x := fun x hx => by
      have hev : profW' ν β =ᶠ[𝓝 x] ProfileC1.refW' canonK canonK' ν β := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        unfold profW'; split_ifs with h
        · rfl
        · exact absurd (mem_Ioi.mp hz).le h
      have h0 := (hode x hx.le).2.2.2.congr_of_eventuallyEq hev
      have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
      have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
      have h3 : ProfileC1.refW' canonK canonK' ν β x = profW' ν β x := (hev.eq_of_nhds).symm
      rw [h1, h2, h3] at h0; exact h0
    have hpf_c1 : ContDiffOn ℝ 1 (profF ν β) (Ioi 0) :=
      ((hprofF_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profF_eq_pc1 (le_of_lt hx)
    have hpw_c1 : ContDiffOn ℝ 1 (profW ν β) (Ioi 0) :=
      ((hprofW_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profW_eq_pc1 (le_of_lt hx)
    have hFa_c1 : ContDiffOn ℝ 1 (refFaU ν β) (Ioi 0) ∧ ContDiffOn ℝ 1 (refFaV ν β) (Ioi 0) := by
      have hpf'_c : ContinuousOn (profF' ν β) (Ioi 0) := fun x hx => (hpf'_hd x hx).continuousAt.continuousWithinAt
      have hpw'_c : ContinuousOn (profW' ν β) (Ioi 0) := fun x hx => (hpw'_hd x hx).continuousAt.continuousWithinAt
      refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr ⟨fun x hx =>
          ((differentiableAt_id.mul (hpf'_hd x hx).differentiableAt).neg).differentiableWithinAt, ?_⟩,
        (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr ⟨fun x hx =>
          (((differentiableAt_id.mul (hpw'_hd x hx).differentiableAt).neg).sub (differentiableAt_const 2)).differentiableWithinAt, ?_⟩⟩
      · have hc : ContinuousOn (fun x => -(profF' ν β x +
            x * ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν))) (Ioi 0) :=
          (hpf'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpf'_c).sub
            ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hpw_c1.continuousOn)).mul hpf_c1.continuousOn)).div_const ν))).neg
        refine hc.congr fun x hx => ?_
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
        exact ((((hasDerivAt_id x).mul (hpf'_hd x hx)).neg).congr_deriv (by simp only [id_eq]; ring)).deriv
      · have hc : ContinuousOn (fun x => -(profW' ν β x +
            x * (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a))) (Ioi 0) :=
          (hpw'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpw'_c).sub
            ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hpw_c1.continuousOn)).mul hpf_c1.continuousOn)).add continuousOn_const))).neg
        refine hc.congr fun x hx => ?_
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
        exact (((((hasDerivAt_id x).mul (hpw'_hd x hx)).neg).sub_const 2).congr_deriv (by simp only [id_eq]; ring)).deriv
    have hphi_c1 : ∀ i : ModeIdx, ContDiffOn ℝ 1 (St.phiU i) (Ioi 0) ∧ ContDiffOn ℝ 1 (St.phiV i) (Ioi 0) := fun i => by
      have h1 := ouRep_domain Dt.ha ⟨(St.phi i : H2Space a).1, (Submodule.mem_prod.mp (St.phi i).2).1⟩
      have h2 := ouRep_domain Dt.ha ⟨(St.phi i : H2Space a).2, (Submodule.mem_prod.mp (St.phi i).2).2⟩
      refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr ⟨fun x hx => ?_, ?_⟩,
        (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr ⟨fun x hx => ?_, ?_⟩⟩
      · have hev : St.phiU i =ᶠ[𝓝 x] fun z => (ouRep Dt.ha (St.phi i : H2Space a).1 z).re := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos hz]
        exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h1.2.2.1 x hx)).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      · refine (Complex.reCLM.continuous.comp_continuousOn (h1.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (mem_Ioi.mp hx))]
        have hev : St.phiU i =ᶠ[𝓝 x] fun z => (ouRep Dt.ha (St.phi i : H2Space a).1 z).re := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos hz]
        exact hev.deriv_eq.trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h1.2.2.1 x hx)).deriv
      · have hev : St.phiV i =ᶠ[𝓝 x] fun z => (ouRep Dt.ha (St.phi i : H2Space a).2 z).re := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos hz]
        exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h2.2.2.1 x hx)).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      · refine (Complex.reCLM.continuous.comp_continuousOn (h2.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (mem_Ioi.mp hx))]
        have hev : St.phiV i =ᶠ[𝓝 x] fun z => (ouRep Dt.ha (St.phi i : H2Space a).2 z).re := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos hz]
        exact hev.deriv_eq.trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h2.2.2.1 x hx)).deriv
    have hV_c1 : ContDiffOn ℝ 1 Vu (Ioi 0) ∧ ContDiffOn ℝ 1 Vv (Ioi 0) := by
      have hχ1 : ContDiffOn ℝ 1 (fun x => χ (yt.lam ρ * x)) (Ioi 0) :=
        ((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn
      have hZu1 : ContDiffOn ℝ 1 (yt.rawZu ν ρ F) (Ioi 0) :=
        ((contDiff_const.mul ((hFT_c1 t ht).1.comp (contDiff_const.mul contDiff_id))).contDiffOn).sub hpf_c1
      have hZv1 : ContDiffOn ℝ 1 (yt.rawZv ν ρ T) (Ioi 0) :=
        (((contDiff_const.mul (((hFT_c1 t ht).2.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub hpw_c1).add contDiffOn_const
      exact ⟨hχ1.mul hZu1, hχ1.mul hZv1⟩
    have hW_c1 : ContDiffOn ℝ 1 Wu (Ioi 0) ∧ ContDiffOn ℝ 1 Wv (Ioi 0) :=
      ⟨((((hV_c1.1.add (contDiffOn_const.mul hFa_c1.1)).sub
        (contDiffOn_const.mul (hphi_c1 .weak).1)).sub (contDiffOn_const.mul (hphi_c1 .amp).1)).sub
        (contDiffOn_const.mul hFa_c1.1)),
       ((((hV_c1.2.add (contDiffOn_const.mul hFa_c1.2)).sub
        (contDiffOn_const.mul (hphi_c1 .weak).2)).sub (contDiffOn_const.mul (hphi_c1 .amp).2)).sub
        (contDiffOn_const.mul hFa_c1.2))⟩
    refine ⟨hW_c1.1, hW_c1.2, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx0
    · unfold dilOp; simp
    · have hq_id : yt.b - y.k t = St.pinCoeff .weak * yt.modeQ PF ρ χ F T hβt .weak +
          St.pinCoeff .amp * yt.modeQ PF ρ χ F T hβt .amp := by
        have hG0 := hH3.2.1 t ht hβt
        unfold ChartState.gaugeG FiveModeData.sigmaFn at hG0
        change yt.b - y.k t - (St.pinCoeff .weak * yt.modeQ PF ρ χ F T hβt .weak +
          St.pinCoeff .amp * yt.modeQ PF ρ χ F T hβt .amp) = 0 at hG0
        linarith only [hG0]
      have hVu_eq : Vu = Wu + (fun z => yt.modeQ PF ρ χ F T hβt .weak * St.chiU .weak z) +
          (fun z => yt.modeQ PF ρ χ F T hβt .amp * St.chiU .amp z) := by
        funext z
        change Vu z = Wu z + yt.modeQ PF ρ χ F T hβt .weak * St.chiU .weak z +
          yt.modeQ PF ρ χ F T hβt .amp * St.chiU .amp z
        have h1 : Wu z = Vu z + yt.b * refFaU ν β z - y.k t * refFaU ν β z -
            yt.modeQ PF ρ χ F T hβt .weak * St.phiU .weak z -
            yt.modeQ PF ρ χ F T hβt .amp * St.phiU .amp z := by
          dsimp only [Wu, Vu, St, yt, β]; unfold ChartState.filtWu ChartState.remRu ChartState.augUu
          simp only [ChartTraj.state]; ring
        have hcw : St.chiU .weak z = St.phiU .weak z - St.pinCoeff .weak * refFaU ν β z := rfl
        have hca : St.chiU .amp z = St.phiU .amp z - St.pinCoeff .amp * refFaU ν β z := rfl
        rw [h1, hcw, hca]; linear_combination -refFaU ν β z * hq_id
      have hVv_eq : Vv = Wv + (fun z => yt.modeQ PF ρ χ F T hβt .weak * St.chiV .weak z) +
          (fun z => yt.modeQ PF ρ χ F T hβt .amp * St.chiV .amp z) := by
        funext z
        change Vv z = Wv z + yt.modeQ PF ρ χ F T hβt .weak * St.chiV .weak z +
          yt.modeQ PF ρ χ F T hβt .amp * St.chiV .amp z
        have h1 : Wv z = Vv z + yt.b * refFaV ν β z - y.k t * refFaV ν β z -
            yt.modeQ PF ρ χ F T hβt .weak * St.phiV .weak z -
            yt.modeQ PF ρ χ F T hβt .amp * St.phiV .amp z := by
          dsimp only [Wv, Vv, St, yt, β]; unfold ChartState.filtWv ChartState.remRv ChartState.augUv
          simp only [ChartTraj.state]; ring
        have hcw : St.chiV .weak z = St.phiV .weak z - St.pinCoeff .weak * refFaV ν β z := rfl
        have hca : St.chiV .amp z = St.phiV .amp z - St.pinCoeff .amp * refFaV ν β z := rfl
        rw [h1, hcw, hca]; linear_combination -refFaV ν β z * hq_id
      have hchi_d : ∀ i : ModeIdx, DifferentiableAt ℝ (St.chiU i) x ∧ DifferentiableAt ℝ (St.chiV i) x := fun i =>
        ⟨((hphi_c1 i).1.differentiableOn one_ne_zero x hx0 |>.differentiableAt (Ioi_mem_nhds hx0)).sub
            ((hFa_c1.1.differentiableOn one_ne_zero x hx0 |>.differentiableAt (Ioi_mem_nhds hx0)).const_mul _),
          ((hphi_c1 i).2.differentiableOn one_ne_zero x hx0 |>.differentiableAt (Ioi_mem_nhds hx0)).sub
            ((hFa_c1.2.differentiableOn one_ne_zero x hx0 |>.differentiableAt (Ioi_mem_nhds hx0)).const_mul _)⟩
      have hW_du := (hW_c1.1.differentiableOn one_ne_zero x hx0).differentiableAt (Ioi_mem_nhds hx0)
      have hW_dv := (hW_c1.2.differentiableOn one_ne_zero x hx0).differentiableAt (Ioi_mem_nhds hx0)
      constructor
      · unfold dilOp
        have hd := (hW_du.hasDerivAt.add ((hchi_d .weak).1.hasDerivAt.const_mul (yt.modeQ PF ρ χ F T hβt .weak))).add
          ((hchi_d .amp).1.hasDerivAt.const_mul (yt.modeQ PF ρ χ F T hβt .amp))
        change -(x * deriv Vu x) = -(x * deriv Wu x) +
          yt.modeQ PF ρ χ F T hβt .weak * -(x * deriv (St.chiU .weak) x) +
          yt.modeQ PF ρ χ F T hβt .amp * -(x * deriv (St.chiU .amp) x)
        rw [hVu_eq, hd.deriv]; ring
      · unfold dilOp
        have hd := (hW_dv.hasDerivAt.add ((hchi_d .weak).2.hasDerivAt.const_mul (yt.modeQ PF ρ χ F T hβt .weak))).add
          ((hchi_d .amp).2.hasDerivAt.const_mul (yt.modeQ PF ρ χ F T hβt .amp))
        change -(x * deriv Vv x) = -(x * deriv Wv x) +
          yt.modeQ PF ρ χ F T hβt .weak * -(x * deriv (St.chiV .weak) x) +
          yt.modeQ PF ρ χ F T hβt .amp * -(x * deriv (St.chiV .amp) x)
        rw [hVv_eq, hd.deriv]; ring
  have hdiff_Z_V : ∀ t ∈ Icc s₀ S, ∀ x > 0,
      DifferentiableAt ℝ ((y.state t).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state t).rawZv ν ρ T) x ∧
      DifferentiableAt ℝ ((y.state t).cutVu ν ρ χ F) x ∧
      DifferentiableAt ℝ ((y.state t).cutVv ν ρ χ T) x := fun t ht x hx => by
    have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t ht)
    have hpf_c1 : ContDiffOn ℝ 1 (profF ν (y.β t)) (Ioi 0) :=
      ((hAs_t.2.2.2.2.2.2.1.1.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)
    have hpw_c1 : ContDiffOn ℝ 1 (profW ν (y.β t)) (Ioi 0) :=
      ((hAs_t.2.2.2.2.2.2.1.2.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun z hz => Dyn.V.profW_eq_pc1 (le_of_lt hz)
    have hχ1 : ContDiffOn ℝ 1 (fun z => χ ((y.state t).lam ρ * z)) (Ioi 0) :=
      ((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hZu1 : ContDiffOn ℝ 1 ((y.state t).rawZu ν ρ F) (Ioi 0) :=
      ((contDiff_const.mul ((hFT_c1 t ht).1.comp (contDiff_const.mul contDiff_id))).contDiffOn).sub hpf_c1
    have hZv1 : ContDiffOn ℝ 1 ((y.state t).rawZv ν ρ T) (Ioi 0) :=
      (((contDiff_const.mul (((hFT_c1 t ht).2.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub hpw_c1).add contDiffOn_const
    exact ⟨(hZu1.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx),
      (hZv1.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx),
      ((hχ1.mul hZu1).differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx),
      ((hχ1.mul hZv1).differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)⟩
  -- Helper lemmas for `(Icc s₀ S).indicator` and `(Icc s₀ S ×ˢ univ).indicator` measurability
  have hm_ind1 : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc s₀ S) →
      Measurable (fun t => if t ∈ Icc s₀ S then f t else 0) := fun f hf => by
    have h1 : Measurable ((Icc s₀ S).piecewise f (fun _ => 0)) :=
      hf.measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : (Icc s₀ S).piecewise f (fun _ => 0) = fun t => if t ∈ Icc s₀ S then f t else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.piecewise_eq_of_mem _ _ _ ht, ite_eq_left ht]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ ht, ite_eq_right ht]
    rwa [← heq]
  have hjm_cont : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Icc s₀ S ×ˢ univ) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) := fun G hG => by
    have h1 : Measurable ((Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0)) :=
      hG.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        simp only [Set.piecewise_eq_of_mem _ _ _ htx, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.piecewise_eq_of_notMem _ _ _ htx, Function.uncurry, ite_eq_right ht]
    rwa [← heq]
  have hcβ := hctx.cont_β
  have hcK := hctx.cont_K
  have hcτ := hctx.cont_τ
  have hch := hctx.cont_h
  have hch' := hctx.continuousOn_hDeriv
  have hρ0 : (0 : ℝ) < ρ := by
    by_contra h; push Not at h
    have hρz : ρ = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg ρ)
    have hdp := hctx.denom_pos s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le)
    have hW0 : 0 < calWdot (y.β s₀) := by
      unfold calWdot; have := Real.log_pos (hctx.β_gt_one s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le)); positivity
    simp [hρz, pExp] at hdp; linarith only [hdp, hW0]
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hcβ t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hcβ t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hcβ t ht)
  have hcb : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S) := by
    unfold ChartState.b
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)).sub continuousOn_const).div_const 2
  have hccVel : ContinuousOn (fun t => y.cVelOn ν (Icc s₀ S) t) (Icc s₀ S) := by
    unfold ChartTraj.cVelOn; exact ((continuousOn_const.mul hca).mul hcb).sub hch'
  have hck : ContinuousOn y.k (Icc s₀ S) := fun t ht => (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
  have hcB : ContinuousOn (fun r => chartB ρ (y.β r) (y.K r)) (Icc s₀ S) := by
    unfold chartB
    exact (hcβ.div (continuousOn_const.mul hcK) fun r hr =>
      mul_ne_zero hρ0.ne' (hctx.K_pos r hr).ne').rpow_const fun r hr =>
      Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one r hr)) (mul_pos hρ0 (hctx.K_pos r hr))).ne'
  have hce : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
    unfold ChartState.speedE chartSpeed ChartState.A ChartState.B ChartState.a ChartState.mu
    have hcA : ContinuousOn (fun r => Real.exp (2 * y.h r)) (Icc s₀ S) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)
    have hcWdot : ContinuousOn (fun r => calWdot (y.β r)) (Icc s₀ S) := by
      unfold calWdot
      exact continuousOn_const.add (continuousOn_const.div
        (Real.continuousOn_log.comp hcβ fun r hr => (lt_trans zero_lt_one (hctx.β_gt_one r hr)).ne')
        fun r hr => (Real.log_pos (hctx.β_gt_one r hr)).ne')
    exact (hcA.mul ((continuousOn_const.mul hca).sub ((continuousOn_const.mul hcB).mul hcμ))).div
      ((continuousOn_const.mul hcB).sub hcWdot) fun r hr => (sub_pos.mpr (hctx.denom_pos r hr)).ne'
  have hcε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    unfold ChartState.eps ChartState.A ChartState.mu
    exact hce.add ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)).mul hcμ)
  have hccalW : ContinuousOn (fun r => calW (y.β r)) (Icc s₀ S) := by
    unfold calW
    have hlog : ContinuousOn (fun r => Real.log (y.β r)) (Icc s₀ S) :=
      Real.continuousOn_log.comp hcβ fun r hr => (lt_trans zero_lt_one (hctx.β_gt_one r hr)).ne'
    exact (continuousOn_const.mul hlog).add
      (continuousOn_const.mul (Real.continuousOn_log.comp hlog fun r hr => (Real.log_pos (hctx.β_gt_one r hr)).ne'))
  have hclam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
    unfold ChartState.lam
    exact Real.continuous_exp.comp_continuousOn (((hccalW.sub hcB).div_const 2).add hch)
  have hm_b := hm_ind1 _ hcb
  have hm_k := hm_ind1 _ hck
  have hm_cVel := hm_ind1 _ hccVel
  have hm_h' := hm_ind1 _ hch'
  have hm_e := hm_ind1 _ hce
  have hm_ε := hm_ind1 _ hcε
  have hm_μ := hm_ind1 _ hcμ
  -- Measurability of `derivWithin y.k (Icc s₀ S)` via `measurable_deriv y.k` + 2-point endpoints!
  have hm_k' : Measurable (fun t => if t ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) t else 0) := by
    let g : ℝ → ℝ :=
      (Ioo s₀ S).indicator (deriv y.k) +
      ({s₀} : Set ℝ).indicator (fun _ => derivWithin y.k (Icc s₀ S) s₀) +
      ({S} : Set ℝ).indicator (fun _ => derivWithin y.k (Icc s₀ S) S)
    have hg_m : Measurable g :=
      (((measurable_deriv y.k).indicator measurableSet_Ioo).add
        (measurable_const.indicator (measurableSet_singleton s₀))).add
        (measurable_const.indicator (measurableSet_singleton S))
    have hlt : s₀ < S := hctx.s₀_lt_s₁
    have heq : g = fun t => if t ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) t else 0 := by
      ext t; dsimp only [g]; simp only [Pi.add_apply]
      by_cases h1 : t = s₀
      · subst h1
        have hni : t ∉ Ioo t S := fun h => lt_irrefl t h.1
        have hns : t ∉ ({S} : Set ℝ) := fun h => hlt.ne h
        have hcc : t ∈ Icc t S := ⟨le_rfl, hlt.le⟩
        simp only [Set.indicator_of_notMem hni, Set.indicator_of_notMem hns, Set.indicator_of_mem (mem_singleton t),
          zero_add, add_zero, ite_eq_left hcc]
      · by_cases h2 : t = S
        · subst h2
          have hni : t ∉ Ioo s₀ t := fun h => lt_irrefl t h.2
          have hns : t ∉ ({s₀} : Set ℝ) := fun h => hlt.ne' h
          have hcc : t ∈ Icc s₀ t := ⟨hlt.le, le_rfl⟩
          simp only [Set.indicator_of_notMem hni, Set.indicator_of_notMem hns, Set.indicator_of_mem (mem_singleton t),
            zero_add, ite_eq_left hcc]
        · by_cases h3 : t ∈ Ioo s₀ S
          · have hcc : t ∈ Icc s₀ S := Ioo_subset_Icc_self h3
            have hns1 : t ∉ ({s₀} : Set ℝ) := h1
            have hns2 : t ∉ ({S} : Set ℝ) := h2
            simp only [Set.indicator_of_mem h3, Set.indicator_of_notMem hns1, Set.indicator_of_notMem hns2,
              add_zero, ite_eq_left hcc]
            exact (derivWithin_of_mem_nhds (Icc_mem_nhds h3.1 h3.2)).symm
          · have hnc : t ∉ Icc s₀ S := fun hc => h3 ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), lt_of_le_of_ne hc.2 h2⟩
            have hns1 : t ∉ ({s₀} : Set ℝ) := h1
            have hns2 : t ∉ ({S} : Set ℝ) := h2
            simp only [Set.indicator_of_notMem h3, Set.indicator_of_notMem hns1, Set.indicator_of_notMem hns2,
              add_zero, ite_eq_right hnc]
    rwa [← heq]
  -- Joint continuity of `F(τ, λ x)`, `T(τ, λ x)`, `profF`, `profW`, `rawZu/v`, `cutVu/v`, `yh`
  have hmaps_fst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc s₀ S ×ˢ (univ : Set ℝ)) (Icc s₀ S) := fun _ hp => hp.1
  have hcF_jt : ContinuousOn (Function.uncurry fun t x => F (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S ×ˢ univ) :=
    hctx.sol.cont_F.comp ((hcτ.comp continuousOn_fst hmaps_fst).prodMk
      ((hclam.comp continuousOn_fst hmaps_fst).mul continuousOn_snd))
      fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have hcT_jt : ContinuousOn (Function.uncurry fun t x => T (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S ×ˢ univ) :=
    hctx.sol.cont_T.comp ((hcτ.comp continuousOn_fst hmaps_fst).prodMk
      ((hclam.comp continuousOn_fst hmaps_fst).mul continuousOn_snd))
      fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have hc_profFW : ContinuousOn (Function.uncurry fun t x => profF ν (y.β t) x) (Icc s₀ S ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x => profW ν (y.β t) x) (Icc s₀ S ×ˢ univ) := by
    constructor
    · intro ⟨t₀, x₀⟩ hp
      have ht₀ : t₀ ∈ Icc s₀ S := hp.1
      set X : ℝ := |x₀| + 1
      have hX0 : 0 ≤ X := by positivity
      have hbcf_c : ContinuousAt (ProfileC1.refFBcfIcc canonK canonK' ν X) (y.β t₀) :=
        (hp1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X hX0).1.continuousAt
      have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
        hbcf_c.comp_continuousWithinAt (hcβ t₀ ht₀)
      have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
      have hFx_c : Continuous (fun x : ℝ => profF ν (y.β t₀) x) :=
        continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.1.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
      rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hFx_c.continuousAt (ε / 2) (half_pos hε)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
      have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by
        rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
      have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
      have hcFt : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t)) (Icc 0 X) :=
        hAs_t.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
      have hcF0 : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
        hAs0.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
      have heval_t : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profF ν (y.β t) x := by
        unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcFt]; rfl
      have heval_0 : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profF ν (y.β t₀) x := by
        unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcF0]; rfl
      have hA : dist (profF ν (y.β t) x) (profF ν (y.β t₀) x) < ε / 2 := by
        rw [← heval_t, ← heval_0]
        exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
      dsimp only [Function.uncurry]
      exact (dist_triangle _ (profF ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])
    · intro ⟨t₀, x₀⟩ hp
      have ht₀ : t₀ ∈ Icc s₀ S := hp.1
      set X : ℝ := |x₀| + 1
      have hX0 : 0 ≤ X := by positivity
      have hbcf_c : ContinuousAt (ProfileC1.refWBcfIcc canonK canonK' ν X) (y.β t₀) :=
        (hp1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X hX0).2.2.1.continuousAt
      have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
        hbcf_c.comp_continuousWithinAt (hcβ t₀ ht₀)
      have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
      have hWx_c : Continuous (fun x : ℝ => profW ν (y.β t₀) x) :=
        continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.2.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
      rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hWx_c.continuousAt (ε / 2) (half_pos hε)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
      have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by
        rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
      have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
      have hcWt : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t)) (Icc 0 X) :=
        hAs_t.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
      have hcW0 : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
        hAs0.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
      have heval_t : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profW ν (y.β t) x := by
        unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcWt]; rfl
      have heval_0 : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profW ν (y.β t₀) x := by
        unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcW0]; rfl
      have hA : dist (profW ν (y.β t) x) (profW ν (y.β t₀) x) < ε / 2 := by
        rw [← heval_t, ← heval_0]
        exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
      dsimp only [Function.uncurry]
      exact (dist_triangle _ (profW ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])
  have hcq : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) := by
    unfold ChartState.q; exact hcβ.div hcK fun t ht => (hctx.K_pos t ht).ne'
  have hcTh : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
    unfold ChartState.Theta
    exact (hcβ.div (continuousOn_const.mul hcK) fun r hr =>
      mul_ne_zero hρ0.ne' (hctx.K_pos r hr).ne').rpow_const fun r hr =>
      Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one r hr)) (mul_pos hρ0 (hctx.K_pos r hr))).ne'
  have hcWh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := by
    unfold ChartState.Wh; exact hccalW.add (continuousOn_const.mul hch)
  have hcZu : ContinuousOn (Function.uncurry fun t x => (y.state t).rawZu ν ρ F x) (Icc s₀ S ×ˢ univ) := by
    unfold ChartState.rawZu
    exact (((hcq.comp continuousOn_fst hmaps_fst).mul continuousOn_const).mul hcF_jt).sub hc_profFW.1
  have hcZv : ContinuousOn (Function.uncurry fun t x => (y.state t).rawZv ν ρ T x) (Icc s₀ S ×ˢ univ) := by
    unfold ChartState.rawZv
    exact ((((hcq.comp continuousOn_fst hmaps_fst).mul
      (hcT_jt.sub (hcTh.comp continuousOn_fst hmaps_fst))).sub hc_profFW.2).add
      (hcWh.comp continuousOn_fst hmaps_fst))
  have hcχ_jt : ContinuousOn (Function.uncurry fun t x => χ ((y.state t).lam ρ * x)) (Icc s₀ S ×ˢ univ) :=
    hχ.1.continuous.comp_continuousOn ((hclam.comp continuousOn_fst hmaps_fst).mul continuousOn_snd)
  have hcVu : ContinuousOn (Function.uncurry fun t x => (y.state t).cutVu ν ρ χ F x) (Icc s₀ S ×ˢ univ) := hcχ_jt.mul hcZu
  have hcVv : ContinuousOn (Function.uncurry fun t x => (y.state t).cutVv ν ρ χ T x) (Icc s₀ S ×ˢ univ) := hcχ_jt.mul hcZv
  have hcyh : ContinuousOn (Function.uncurry fun t x => (y.state t).yh ν x) (Icc s₀ S ×ˢ univ) := by
    unfold ChartState.yh; exact hc_profFW.2.sub (hcWh.comp continuousOn_fst fun p hp => hp.1)
  have hm_Zu := hjm_cont _ hcZu
  have hm_Zv := hjm_cont _ hcZv
  have hm_Vu := hjm_cont _ hcVu
  have hm_Vv := hjm_cont _ hcVv
  have hm_yh := hjm_cont _ hcyh
  -- Transfer `Ici β34 ×ˢ univ` profile measurability to `Icc s₀ S ×ˢ univ`
  let β_ext : ℝ → ℝ := (Icc s₀ S).piecewise y.β (fun _ => β34)
  have hβ_ext_m : Measurable β_ext := hcβ.measurable_piecewise continuousOn_const measurableSet_Icc
  have htr : ∀ (G : ℝ → ℝ → ℝ),
      Measurable ((Ici β34 ×ˢ univ).indicator (Function.uncurry G)) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G (y.β t) x else 0) := fun G hG => by
    have hcomp : Measurable (fun p : ℝ × ℝ =>
        ((Ici β34 ×ˢ univ).indicator (Function.uncurry G)) (β_ext p.1, p.2)) :=
      hG.comp ((hβ_ext_m.comp measurable_fst).prodMk measurable_snd)
    have heq : (Icc s₀ S ×ˢ univ).indicator (fun p : ℝ × ℝ =>
          ((Ici β34 ×ˢ univ).indicator (Function.uncurry G)) (β_ext p.1, p.2)) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G (y.β t) x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨hβ_34 t ht, mem_univ x⟩
        simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
          Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
    rw [← heq]; exact hcomp.indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hm_FaU := htr (refFaU ν) h34_meas.1
  have hm_FaV := htr (refFaV ν) h34_meas.2.1
  have hm_F0U := htr (refF0U ν) h34_meas.2.2.1
  have hm_SdotU := htr (refSdotU ν) h34_meas.2.2.2.1
  have hm_SdotV := htr (refSdotV ν) h34_meas.2.2.2.2.1
  have hm_FaDotU := htr (refFaDotU ν) h34_meas.2.2.2.2.2.1
  have hm_FaDotV := htr (refFaDotV ν) h34_meas.2.2.2.2.2.2.1
  have hm_modes : ∀ i ∈ centralModes,
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiU i x else 0 else 0) ∧
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiV i x else 0 else 0) ∧
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotU PF (y.β t) h i x else 0 else 0) ∧
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotV PF (y.β t) h i x else 0 else 0) :=
    fun i hi => ⟨htr _ (h34_meas.2.2.2.2.2.2.2 i hi).1, htr _ (h34_meas.2.2.2.2.2.2.2 i hi).2.1,
      htr _ (h34_meas.2.2.2.2.2.2.2 i hi).2.2.1, htr _ (h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.1⟩
  -- `augUu, augUv` measurability & uniform polynomial envelope on `Icc s₀ S` (for `modeQ` measurability!)
  have hm_Uu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0) =
        fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).cutVu ν ρ χ F p.2 else 0) +
          (if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) * (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ChartState.augUu, ite_eq_left ht]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, add_zero]
    rw [heq]; exact hm_Vu.add ((hm_b.comp measurable_fst).mul hm_FaU)
  have hm_Uv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0) =
        fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).cutVv ν ρ χ T p.2 else 0) +
          (if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) * (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ChartState.augUv, ite_eq_left ht]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, add_zero]
    rw [heq]; exact hm_Vv.add ((hm_b.comp measurable_fst).mul hm_FaV)
  -- Uniform envelope on `Icc s₀ S` for `augUu, augUv` and `remRu, remRv` to call `h34_meas` for `modeQ` and `psiDotFn`!
  have hcΔ : ContinuousOn (fun t => deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (Icc s₀ S) := by
    unfold deltaScale
    exact (M₀.continuous_eval.comp_continuousOn hca).mul
      (hcβ.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((Nraw.continuous_eval.comp_continuousOn hca).mul hcP).mul hcΔ |>.add
      ((hcb.abs.mul (Ncol.continuous_eval.comp_continuousOn hca)).mul hcP))
  have hm_modeQ : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T h i else 0 else 0) := by
    intro i hi
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β
      (fun t x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0)
      (fun t x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0)
      (max 0 MU) 2 hctx.s₀_lt_s₁ hcβ hβ_34 hm_Uu hm_Uv fun t ht x hx => by
        simp only [ite_eq_left ht]
        have hraw_t := (hraw_bd F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ (hβ_raw s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le)) hβ_min hH1 hH2 t ht (hβ_min t ht)).1 x hx
        simp only [state_a_eq, state_P_eq] at hraw_t
        have hcol_t := (hcol (y.β t) (hβ_min t ht) (hβ_col t ht)).2.1 x hx
        have htri := add_le_add (abs_add_le ((y.state t).cutVu ν ρ χ F x) ((y.state t).b * refFaU ν (y.β t) x))
          (abs_add_le ((y.state t).cutVv ν ρ χ T x) ((y.state t).b * refFaV ν (y.β t) x))
        rw [abs_mul, abs_mul] at htri
        have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
        have hFa_bd : |(y.state t).b| * |refFaU ν (y.β t) x| + |(y.state t).b| * |refFaV ν (y.β t) x| ≤
            |(y.state t).b| * Ncol.eval (refA ν (y.β t)) * refP ν (y.β t) * (1 + x) ^ 2 := by
          have ha0 : 0 ≤ refA ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1]
          have hP0 : 0 ≤ refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
          have hA : |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval (refA ν (y.β t)) * refP ν (y.β t) * (1 + x) ^ 2 :=
            hcol_t.trans (mul_le_mul_of_nonneg_left h1x (mul_nonneg (Ncol.eval_nonneg ha0) hP0))
          have hB := mul_le_mul_of_nonneg_left hA (abs_nonneg (y.state t).b)
          linarith only [hB]
        have hMU_t : Nraw.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) +
            |(y.state t).b| * Ncol.eval (refA ν (y.β t)) * refP ν (y.β t) ≤ max 0 MU :=
          ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMU t ht)).trans (le_max_right 0 MU)
        have hmul := mul_le_mul_of_nonneg_right hMU_t (sq_nonneg (1 + x))
        rw [add_mul] at hmul
        change |(y.state t).cutVu ν ρ χ F x + (y.state t).b * refFaU ν (y.β t) x| +
          |(y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x| ≤ _
        linarith only [htri, hraw_t, hFa_bd, hmul]).1
    have heq : (Icc s₀ S).indicator (fun t => if h : βmin ≤ y.β t then
          (PF.five (y.β t) h).psiFn i (fun x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0)
            (fun x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0) else 0) =
        fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T h i else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht, ChartState.modeQ]; rfl
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    rwa [← heq]
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hm_Ru : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0) =
        fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then (y.state p.1).augUu ν ρ χ F p.2 else 0) -
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .weak else 0 else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU .weak p.2 else 0 else 0) -
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .amp else 0 else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU .amp p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ite_eq_left ht, dite_eq_left (hβ_min t ht), ChartState.remRu]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]
    exact (hm_Uu.sub (((hm_modeQ .weak hw_mem).comp measurable_fst).mul (hm_modes .weak hw_mem).1)).sub
      (((hm_modeQ .amp ha_mem).comp measurable_fst).mul (hm_modes .amp ha_mem).1)
  have hm_Rv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0) =
        fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then (y.state p.1).augUv ν ρ χ T p.2 else 0) -
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .weak else 0 else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV .weak p.2 else 0 else 0) -
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .amp else 0 else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV .amp p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ite_eq_left ht, dite_eq_left (hβ_min t ht), ChartState.remRv]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]
    exact (hm_Uv.sub (((hm_modeQ .weak hw_mem).comp measurable_fst).mul (hm_modes .weak hw_mem).2.1)).sub
      (((hm_modeQ .amp ha_mem).comp measurable_fst).mul (hm_modes .amp ha_mem).2.1)
  have hm_Wu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0 else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0 else 0) =
        fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRu PF ρ χ F T h p.2 else 0 else 0) -
          (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ite_eq_left ht, dite_eq_left (hβ_min t ht), ChartState.filtWu]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hm_Ru.sub ((hm_k.comp measurable_fst).mul hm_FaU)
  have hm_Wv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0 else 0) := by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0 else 0) =
        fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRv PF ρ χ F T h p.2 else 0 else 0) -
          (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, ite_eq_left ht, dite_eq_left (hβ_min t ht), ChartState.filtWv]; rfl
      · simp only [Function.uncurry, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hm_Rv.sub ((hm_k.comp measurable_fst).mul hm_FaV)
  -- `psiDotFn ... i (remRu) (remRv)` measurability via `h34_meas` + `(T3)` envelope
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((tp.CP.continuous_eval.comp_continuousOn hca).mul hcP).mul hcΔ)
  have hm_psiDotR : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
        psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) else 0 else 0) := by
    intro i hi
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β
      (fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0)
      (fun t x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0)
      (max 0 MR) 2 hctx.s₀_lt_s₁ hcβ hβ_34 hm_Ru hm_Rv fun t ht x hx => by
        simp only [ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        have hT3 := (hTube t ht (hβ_min t ht)).2.2.2.1 x hx
        simp only [state_a_eq, state_P_eq] at hT3
        have hMR_t : tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ max 0 MR :=
          ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMR t ht)).trans (le_max_right 0 MR)
        have hmul := mul_le_mul_of_nonneg_right hMR_t (sq_nonneg (1 + x))
        linarith only [hT3, hmul, abs_nonneg ((y.state t).filtWu PF ρ χ F T (hβ_min t ht) x),
          abs_nonneg ((y.state t).filtWv PF ρ χ F T (hβ_min t ht) x)]).2
    have heq : (Icc s₀ S).indicator (fun t => psiDotFn PF (y.β t) i
          (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0)
          (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0)) =
        fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
          psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    rwa [← heq]
  -- Joint measurability of `dilOp` on `Icc s₀ S ×ˢ Ioi 0` via `measurable_deriv_of_joint` (`DynVIIA9`)!
  have hm_dil : ∀ G : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) →
      (∀ t ∈ Icc s₀ S, ∀ x > 0, DifferentiableAt ℝ (G t) x) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp (G t) x else 0) := fun G hG hdiff => by
    have hd := measurable_deriv_of_joint (s₀ := s₀) (S := S) hG fun t ht x hx => by
      have hfn : (fun z => if t ∈ Icc s₀ S then G t z else 0) = G t := funext fun _ => ite_eq_left ht
      rw [hfn]; exact hdiff t ht x hx
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp (G t) x else 0) =
        fun p : ℝ × ℝ => -(p.2 * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then
          deriv (fun z => if p.1 ∈ Icc s₀ S then G p.1 z else 0) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · have hfn : (fun z => if t ∈ Icc s₀ S then G t z else 0) = G t := funext fun _ => ite_eq_left htx.1
        simp only [Function.uncurry, ite_eq_left htx, hfn, dilOp]
      · simp only [Function.uncurry, ite_eq_right htx, mul_zero, neg_zero]
    rw [heq]; exact (measurable_snd.mul hd).neg
  have hm_DVu := hm_dil (fun t => (y.state t).cutVu ν ρ χ F) hm_Vu fun t ht x hx => (hdiff_Z_V t ht x hx).2.2.1
  have hm_DVv := hm_dil (fun t => (y.state t).cutVv ν ρ χ T) hm_Vv fun t ht x hx => (hdiff_Z_V t ht x hx).2.2.2
  have hm_DWu : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0) := by
    have h1 := hm_dil (fun t x => if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0) hm_Wu fun t ht x hx => by
      have hfn : (fun z => if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h z else 0) = (y.state t).filtWu PF ρ χ F T (hβ_min t ht) :=
        funext fun _ => dite_eq_left (hβ_min t ht)
      rw [hfn]; exact ((hpart1 t ht (hβ_min t ht)).1.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp (fun z => if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h z else 0) x else 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0 := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, ite_eq_left htx, dite_eq_left (hβ_min t htx.1)]
      · simp only [Function.uncurry, ite_eq_right htx]
    rwa [← heq]
  have hm_DWv : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0) := by
    have h1 := hm_dil (fun t x => if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0) hm_Wv fun t ht x hx => by
      have hfn : (fun z => if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h z else 0) = (y.state t).filtWv PF ρ χ F T (hβ_min t ht) :=
        funext fun _ => dite_eq_left (hβ_min t ht)
      rw [hfn]; exact ((hpart1 t ht (hβ_min t ht)).2.1.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then dilOp (fun z => if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h z else 0) x else 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0 := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, ite_eq_left htx, dite_eq_left (hβ_min t htx.1)]
      · simp only [Function.uncurry, ite_eq_right htx]
    rwa [← heq]
  -- Joint measurability of `nonlinExpU/V`, `annDiffU/V`, and `cutResU'/V'`!
  have hcE_jt : ContinuousOn (Function.uncurry fun t x => profEvalE ν (y.β t) x) (Icc s₀ S ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn hc_profFW.2
  have hcQB : ContinuousOn (Function.uncurry fun t x =>
      lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) (Icc s₀ S ×ˢ univ) := by
    unfold lawQB ChartState.B
    have hcB1 : ContinuousOn (fun p : ℝ × ℝ => chartB ρ (y.β p.1) (y.K p.1)) (Icc s₀ S ×ˢ univ) :=
      hcB.comp continuousOn_fst fun p hp => hp.1
    have hcBase : ContinuousOn (fun p : ℝ × ℝ =>
        1 + ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2) / ((ρ : ℝ) * chartB ρ (y.β p.1) (y.K p.1)))
        (Icc s₀ S ×ˢ univ) :=
      continuousOn_const.add ((hcyh.add hcZv).div (continuousOn_const.mul hcB1) fun p hp =>
        mul_ne_zero hρ0.ne' (Real.rpow_pos_of_pos (div_pos (lt_trans zero_lt_one (hctx.β_gt_one p.1 hp.1))
          (mul_pos hρ0 (hctx.K_pos p.1 hp.1))) _).ne')
    exact (hcB1.mul ((hcBase.pow ρ).sub continuousOn_const)).sub (hcyh.add hcZv)
  have hcQB_V : ContinuousOn (Function.uncurry fun t x =>
      lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).cutVv ν ρ χ T x)) (Icc s₀ S ×ˢ univ) := by
    unfold lawQB ChartState.B
    have hcB1 : ContinuousOn (fun p : ℝ × ℝ => chartB ρ (y.β p.1) (y.K p.1)) (Icc s₀ S ×ˢ univ) :=
      hcB.comp continuousOn_fst fun p hp => hp.1
    have hcBase : ContinuousOn (fun p : ℝ × ℝ =>
        1 + ((y.state p.1).yh ν p.2 + (y.state p.1).cutVv ν ρ χ T p.2) / ((ρ : ℝ) * chartB ρ (y.β p.1) (y.K p.1)))
        (Icc s₀ S ×ˢ univ) :=
      continuousOn_const.add ((hcyh.add hcVv).div (continuousOn_const.mul hcB1) fun p hp =>
        mul_ne_zero hρ0.ne' (Real.rpow_pos_of_pos (div_pos (lt_trans zero_lt_one (hctx.β_gt_one p.1 hp.1))
          (mul_pos hρ0 (hctx.K_pos p.1 hp.1))) _).ne')
    exact (hcB1.mul ((hcBase.pow ρ).sub continuousOn_const)).sub (hcyh.add hcVv)
  have hc_NexpU : ContinuousOn (Function.uncurry fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (Icc s₀ S ×ˢ univ) := by
    have hrew : (Function.uncurry fun t x => nonlinExpU ν ρ χ F T (y.state t) x) =
        fun p => -(χ ((y.state p.1).lam ρ * p.2) * (profEvalE ν (y.β p.1) p.2 *
          ((profF ν (y.β p.1) p.2 + (y.state p.1).rawZu ν ρ F p.2) *
            Real.exp ((y.state p.1).rawZv ν ρ T p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2)) -
            profF ν (y.β p.1) p.2 - (y.state p.1).rawZu ν ρ F p.2 - profF ν (y.β p.1) p.2 * (y.state p.1).rawZv ν ρ T p.2))) := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry]
      rw [← chi_mul_nonlin_eq_nonlinExpU, nonlinExpOnlyU_add_lawRemLhU]
      simp only [state_β_eq]; ring
    rw [hrew]
    exact (hcχ_jt.mul (hcE_jt.mul (((((hc_profFW.1.add hcZu).mul
      (Real.continuous_exp.comp_continuousOn (hcZv.add hcQB))).sub hc_profFW.1).sub hcZu).sub
      (hc_profFW.1.mul hcZv)))).neg
  have hc_NexpV : ContinuousOn (Function.uncurry fun t x => nonlinExpV ν ρ χ F T (y.state t) x) (Icc s₀ S ×ˢ univ) := by
    have hrew : (Function.uncurry fun t x => nonlinExpV ν ρ χ F T (y.state t) x) =
        fun p => -(ν⁻¹ * nonlinExpU ν ρ χ F T (y.state p.1) p.2) := by
      ext ⟨t, x⟩; unfold Function.uncurry nonlinExpU nonlinExpV; ring
    rw [hrew]; exact (continuousOn_const.mul hc_NexpU).neg
  have hc_NonlyU_V : ContinuousOn (Function.uncurry fun t x => nonlinExpOnlyU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x) (Icc s₀ S ×ˢ univ) := by
    unfold nonlinExpOnlyU
    exact (hcE_jt.mul ((hc_profFW.1.mul (((Real.continuous_exp.comp_continuousOn hcVv).sub continuousOn_const).sub hcVv)).add
      (hcVu.mul ((Real.continuous_exp.comp_continuousOn hcVv).sub continuousOn_const)))).neg
  have hc_NonlyU_Z : ContinuousOn (Function.uncurry fun t x => nonlinExpOnlyU ν (y.β t) ((y.state t).rawZu ν ρ F) ((y.state t).rawZv ν ρ T) x) (Icc s₀ S ×ˢ univ) := by
    unfold nonlinExpOnlyU
    exact (hcE_jt.mul ((hc_profFW.1.mul (((Real.continuous_exp.comp_continuousOn hcZv).sub continuousOn_const).sub hcZv)).add
      (hcZu.mul ((Real.continuous_exp.comp_continuousOn hcZv).sub continuousOn_const)))).neg
  have hc_LhU_V : ContinuousOn (Function.uncurry fun t x => lawRemLhU ν ρ (y.state t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x) (Icc s₀ S ×ˢ univ) := by
    unfold lawRemLhU
    exact (((hcE_jt.mul (hc_profFW.1.add hcVu)).mul (Real.continuous_exp.comp_continuousOn hcVv)).mul
      ((Real.continuous_exp.comp_continuousOn hcQB_V).sub continuousOn_const)).neg
  have hc_LhU_Z : ContinuousOn (Function.uncurry fun t x => lawRemLhU ν ρ (y.state t) ((y.state t).rawZu ν ρ F) ((y.state t).rawZv ν ρ T) x) (Icc s₀ S ×ˢ univ) := by
    unfold lawRemLhU
    exact (((hcE_jt.mul (hc_profFW.1.add hcZu)).mul (Real.continuous_exp.comp_continuousOn hcZv)).mul
      ((Real.continuous_exp.comp_continuousOn hcQB).sub continuousOn_const)).neg
  have hc_annU : ContinuousOn (Function.uncurry fun t x => annDiffU ν ρ χ F T (y.state t) x) (Icc s₀ S ×ˢ univ) := by
    unfold annDiffU; exact (hc_NonlyU_V.sub (hcχ_jt.mul hc_NonlyU_Z)).add (hcχ_jt.mul (hc_LhU_V.sub hc_LhU_Z))
  have hc_annV : ContinuousOn (Function.uncurry fun t x => annDiffV ν ρ χ F T (y.state t) x) (Icc s₀ S ×ˢ univ) := by
    have hrew : (Function.uncurry fun t x => annDiffV ν ρ χ F T (y.state t) x) =
        fun p => -(ν⁻¹ * annDiffU ν ρ χ F T (y.state p.1) p.2) := by
      ext ⟨t, x⟩; unfold Function.uncurry annDiffU annDiffV nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV; ring
    rw [hrew]; exact (continuousOn_const.mul hc_annU).neg
  have hm_NexpU := hjm_cont _ hc_NexpU
  have hm_NexpV := hjm_cont _ hc_NexpV
  have hm_annU := hjm_cont _ hc_annU
  have hm_annV := hjm_cont _ hc_annV
  -- Joint measurability of `cutResU'` and `cutResV'` on `Icc s₀ S ×ˢ Ioi 0` via `measurable_deriv_of_joint`!
  have hm_dZu := measurable_deriv_of_joint (s₀ := s₀) (S := S) hm_Zu fun t ht x hx => by
    have hfn : (fun z => if t ∈ Icc s₀ S then (y.state t).rawZu ν ρ F z else 0) = (y.state t).rawZu ν ρ F :=
      funext fun _ => ite_eq_left ht
    rw [hfn]; exact (hdiff_Z_V t ht x hx).1
  have hm_dZv := measurable_deriv_of_joint (s₀ := s₀) (S := S) hm_Zv fun t ht x hx => by
    have hfn : (fun z => if t ∈ Icc s₀ S then (y.state t).rawZv ν ρ T z else 0) = (y.state t).rawZv ν ρ T :=
      funext fun _ => ite_eq_left ht
    rw [hfn]; exact (hdiff_Z_V t ht x hx).2.1
  have hm_lam := hm_ind1 _ hclam
  have hm_χ := hjm_cont _ hcχ_jt
  have hm_χ' : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then deriv χ ((y.state t).lam ρ * x) else 0) :=
    hjm_cont _ ((contDiff_infty_deriv hχ.1).continuous.comp_continuousOn
      ((hclam.comp (s := Icc s₀ S ×ˢ univ) continuousOn_fst fun p hp => hp.1).mul continuousOn_snd))
  have hm_χ'' : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then deriv (deriv χ) ((y.state t).lam ρ * x) else 0) :=
    hjm_cont _ ((contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp_continuousOn
      ((hclam.comp (s := Icc s₀ S ×ˢ univ) continuousOn_fst fun p hp => hp.1).mul continuousOn_snd))
  have hm_cutU : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResU' ν ρ χ F T (Icc s₀ S) t x else 0) := by
    have hpos_m : Measurable (fun p : ℝ × ℝ => if 0 < p.2 then (1 : ℝ) else 0) :=
      measurable_const.ite ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd) measurable_const
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResU' ν ρ χ F T (Icc s₀ S) t x else 0) =
        fun p : ℝ × ℝ => (if 0 < p.2 then (1 : ℝ) else 0) * (
          -(ν * ((if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) ^ 2 *
              (if p.1 ∈ Icc s₀ S then deriv (deriv χ) ((y.state p.1).lam ρ * p.2) else 0) *
              (if p.1 ∈ Icc s₀ S then (y.state p.1).rawZu ν ρ F p.2 else 0) +
            2 * (if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) *
              (if p.1 ∈ Icc s₀ S then deriv χ ((y.state p.1).lam ρ * p.2) else 0) *
              (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then deriv (fun z => if p.1 ∈ Icc s₀ S then (y.state p.1).rawZu ν ρ F z else 0) p.2 else 0))) -
          (if p.1 ∈ Icc s₀ S then annDiffU ν ρ χ F T (y.state p.1) p.2 else 0) -
          (1 - (if p.1 ∈ Icc s₀ S then χ ((y.state p.1).lam ρ * p.2) else 0)) *
            ((if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) * (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) +
              2 * (if p.1 ∈ Icc s₀ S then (y.state p.1).mu ν else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) *
                (if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0) +
              (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
                ((if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0) - (if p.1 ∈ Icc s₀ S then refSdotU ν (y.β p.1) p.2 else 0)))) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · have hfn : (fun z => if t ∈ Icc s₀ S then (y.state t).rawZu ν ρ F z else 0) = (y.state t).rawZu ν ρ F :=
          funext fun _ => ite_eq_left htx.1
        simp only [Function.uncurry, ite_eq_left htx, ite_eq_left htx.1, ite_eq_left htx.2, one_mul]
        unfold ChartTraj.cutResU' annDiffU; dsimp only; simp only [state_β_eq]; ring
      · by_cases hx : 0 < x
        · have ht : t ∉ Icc s₀ S := fun h => htx ⟨h, hx⟩
          simp only [Function.uncurry, ite_eq_right htx, ite_eq_right ht, ite_eq_left hx, mul_zero, add_zero, sub_zero, neg_zero]
        · simp only [Function.uncurry, ite_eq_right htx, ite_eq_right hx, zero_mul]
    rw [heq]
    have hlam1 : Measurable (fun p : ℝ × ℝ => if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) :=
      hm_lam.comp measurable_fst
    exact hpos_m.mul ((((measurable_const.mul ((((hlam1.pow_const 2).mul hm_χ'').mul hm_Zu).add
      (((measurable_const.mul hlam1).mul hm_χ').mul hm_dZu))).neg).sub hm_annU).sub
      ((measurable_const.sub hm_χ).mul
        ((((hm_cVel.comp measurable_fst).mul hm_FaU).add
          ((((measurable_const.mul (hm_μ.comp measurable_fst)).mul (hm_b.comp measurable_fst)).mul hm_F0U))).add
          ((hm_e.comp measurable_fst).mul (hm_F0U.sub hm_SdotU)))))
  have hm_cutV : Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResV' ν ρ χ F T (Icc s₀ S) t x else 0) := by
    have hpos_m : Measurable (fun p : ℝ × ℝ => if 0 < p.2 then (1 : ℝ) else 0) :=
      measurable_const.ite ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd) measurable_const
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResV' ν ρ χ F T (Icc s₀ S) t x else 0) =
        fun p : ℝ × ℝ => (if 0 < p.2 then (1 : ℝ) else 0) * (
          -((if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) ^ 2 *
              (if p.1 ∈ Icc s₀ S then deriv (deriv χ) ((y.state p.1).lam ρ * p.2) else 0) *
              (if p.1 ∈ Icc s₀ S then (y.state p.1).rawZv ν ρ T p.2 else 0) +
            2 * (if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) *
              (if p.1 ∈ Icc s₀ S then deriv χ ((y.state p.1).lam ρ * p.2) else 0) *
              (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then deriv (fun z => if p.1 ∈ Icc s₀ S then (y.state p.1).rawZv ν ρ T z else 0) p.2 else 0)) -
          (if p.1 ∈ Icc s₀ S then annDiffV ν ρ χ F T (y.state p.1) p.2 else 0) -
          (1 - (if p.1 ∈ Icc s₀ S then χ ((y.state p.1).lam ρ * p.2) else 0)) *
            ((if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) * (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) +
              (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).yh ν p.2 else 0) -
              (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) * (if p.1 ∈ Icc s₀ S then refSdotV ν (y.β p.1) p.2 else 0))) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · have hfn : (fun z => if t ∈ Icc s₀ S then (y.state t).rawZv ν ρ T z else 0) = (y.state t).rawZv ν ρ T :=
          funext fun _ => ite_eq_left htx.1
        simp only [Function.uncurry, ite_eq_left htx, ite_eq_left htx.1, ite_eq_left htx.2, one_mul]
        unfold ChartTraj.cutResV' annDiffV; dsimp only; simp only [state_β_eq]; ring
      · by_cases hx : 0 < x
        · have ht : t ∉ Icc s₀ S := fun h => htx ⟨h, hx⟩
          simp only [Function.uncurry, ite_eq_right htx, ite_eq_right ht, ite_eq_left hx, mul_zero, add_zero, sub_zero, neg_zero]
        · simp only [Function.uncurry, ite_eq_right htx, ite_eq_right hx, zero_mul]
    rw [heq]
    have hlam1 : Measurable (fun p : ℝ × ℝ => if p.1 ∈ Icc s₀ S then (y.state p.1).lam ρ else 0) :=
      hm_lam.comp measurable_fst
    exact hpos_m.mul (((((((hlam1.pow_const 2).mul hm_χ'').mul hm_Zv).add
      (((measurable_const.mul hlam1).mul hm_χ').mul hm_dZv)).neg).sub hm_annV).sub
      ((measurable_const.sub hm_χ).mul
        ((((hm_cVel.comp measurable_fst).mul hm_FaV).add
          ((hm_ε.comp measurable_fst).mul hm_yh)).sub
          ((hm_e.comp measurable_fst).mul hm_SdotV))))
  exact ⟨hpart1, hm_Zu, hm_Zv, hm_Vu, hm_Vv, hm_Uu, hm_Uv, hm_Ru, hm_Rv, hm_Wu, hm_Wv,
    hm_DVu, hm_DVv, hm_DWu, hm_DWv, hm_NexpU, hm_NexpV, hm_annU, hm_annV, hm_cutU, hm_cutV, hm_yh,
    hm_FaU, hm_FaV, hm_F0U, hm_SdotU, hm_SdotV, hm_FaDotU, hm_FaDotV, hm_modes,
    hm_cVel, hm_h', hm_k', hm_b, hm_e, hm_ε, hm_μ, hm_k, fun i hi => ⟨hm_modeQ i hi, hm_psiDotR i hi⟩⟩

/-! ### 3. `splitKernel` Linearity, Reusable Row Builders, and Group A & B Row Bounds -/

lemma splitKernel_add {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (τ : ℝ) (x y : AugSpace a) :
    S.splitKernel τ (x + y) = S.splitKernel τ x + S.splitKernel τ y := by
  unfold FiveModeData.splitKernel
  split_ifs with h1 h2
  · rw [map_add, map_add]
  · simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, neg_add]
  · simp

lemma splitKernel_smul {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (τ : ℝ) (c : ℂ) (x : AugSpace a) :
    S.splitKernel τ (c • x) = c • S.splitKernel τ x := by
  unfold FiveModeData.splitKernel
  split_ifs with h1 h2
  · rw [map_smul, map_smul]
  · simp only [map_smul, smul_eq_mul, smul_neg, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  · simp

lemma splitKernel_neg {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (τ : ℝ) (x : AugSpace a) :
    S.splitKernel τ (-x) = -S.splitKernel τ x := by
  have h := splitKernel_smul S τ (-1 : ℂ) x
  simpa only [neg_one_smul] using h

lemma splitKernel_sub {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (τ : ℝ) (x y : AugSpace a) :
    S.splitKernel τ (x - y) = S.splitKernel τ x - S.splitKernel τ y := by
  rw [sub_eq_add_neg, splitKernel_add, splitKernel_neg, ← sub_eq_add_neg]

lemma splitKernel_zero {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (τ : ℝ) :
    S.splitKernel τ 0 = 0 := by
  have h := splitKernel_smul S τ (0 : ℂ) 0
  simpa only [zero_smul] using h

lemma projCentral_eq_sum {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (v : H2Space a) :
    S.projCentral v = ∑ i ∈ centralModes, S.psi i v • (S.phi i : H2Space a) := by
  unfold FiveModeData.projCentral
  rw [S.hcentral_split, add_apply, S.hpsi_riesz .weak v, S.hpsi_riesz .amp v]
  simp [centralModes]

/-- Convenience shorthand for the projected `Q_t` kernel row on `Icc s₀ S` multiplied by `Js / Jt`. -/
noncomputable def projRowKernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s) (Gu Gv : ℝ → ℝ → ℝ) :
    ℝ → AugSpace (refA ν (y.β s)) := fun t =>
  let as := refA ν (y.β s)
  let Ss := PF.five (y.β s) hβs
  let Js := y.factorJ ν ρ s₀ s
  let rJ := Js / y.factorJ ν ρ s₀ t
  let QGu := fun x =>
    if ht : βmin ≤ y.β t then
      Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
    else 0
  let QGv := fun x =>
    if ht : βmin ≤ y.β t then
      Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
    else 0
  let src : H2Space as :=
    (R10.toLpOU as (fun x => (QGu x : ℂ)), R10.toLpOU as (fun x => (QGv x : ℂ)))
  ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)

/-- Convenience shorthand for the raw (unprojected) kernel row on `Icc s₀ S` multiplied by `Js / Jt`. -/
noncomputable def rawRowKernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s) (Gu Gv : ℝ → ℝ → ℝ) :
    ℝ → AugSpace (refA ν (y.β s)) := fun t =>
  let as := refA ν (y.β s)
  let Ss := PF.five (y.β s) hβs
  let Js := y.factorJ ν ρ s₀ s
  let rJ := Js / y.factorJ ν ρ s₀ t
  let src : H2Space as :=
    (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
  ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)

set_option maxHeartbeats 1200000 in
/-- **Row A1 (`Q_t(c_t * D V_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`). -/
theorem interior_row_A1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
            (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, Nb, _, Nς, hphase⟩ := fimiv7_phase_of PF ρ C χ hpinned hcols hraw hcompat hC1 hcr hχ
  obtain ⟨_, βph, _, hβph_min, hph⟩ := hphase M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨Npin, βpin, _, hpin_q⟩ := hpinned
  obtain ⟨_, hpin⟩ := hpin_q 0
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP, βrpP, _, hrpP⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 1
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (2 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- Combine `c_t * dilOp V_t` prepared & envelope bounds:
  -- `|c_t| ≤ N_c(a) * (1 + CD + CZ + K + Qstar) * Δt`, `prepFnNorm(D V_t) ≤ N_dv(a) * (CD + Qstar) * Pt * Δt`
  -- Total exponent `c_A1 := 1 / 2 + (1 - pExp ρ)` (since `Pt * Δt^2 ~ exp((1/2 + 1 - p) * at')`)!
  set c_A1 : ℝ := 1 / 2 + (1 - pExp ρ)
  let Nc_core : PosPoly := Nς.mul ((((PosPoly.const 1 one_pos).add Nb).add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero)))))
  let Ndv_core : PosPoly := (PosPoly.const 8 (by norm_num)).mul ((PosPoly.const 1 one_pos).add Npin)
  let Nfrak : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar))
  let N_in : PosPoly := (Nc_core.mul Ndv_core).mul ((Nfrak.mul Nfrak).mul ((NrpP.mul NrpΔ).mul (M₀.mul M₀)))
  obtain ⟨Nout, βpr, hβpr_min, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A1 0 1 4 le_rfl one_pos
  -- At `s`: `Nout(as) * exp(c_A1 * as) / Ps ≤ N(as) * Δs * tp.frakC as * Δs`
  let Nfin : PosPoly := (Nout.mul (NrpP.mul NrpΔ)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity))
  set βstar : ℝ := max (max (max βph βpin) (max βreg βsc)) (max (max βrpP βrpΔ) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := hβph_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hph_all := (hph F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube).2
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVu ν ρ χ F) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Gu, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gu, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVu
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVv ν ρ χ T) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Gv, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gv, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVv
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A1 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 4 := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t)
    set Pt := refP ν (y.β t)
    set Δt := deltaScale M₀ ρ at' (y.β t)
    set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβ0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hΔ0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβ0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hph_t := hph_all t ht hβt
    have hsc_t := hsc_all t ht
    have hT := hTube t ht hβt
    have hpin_t := hpin (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hDV_eq := (hreg_all.reg_W t ht hβt).2.2
    -- 1. Bound `|c_t| ≤ Nc_core(at') * Nfrak(at') * Δt`
    have hc_bd : |y.cVelOn ν (Icc s₀ S) t| ≤ Nc_core.eval at' * Nfrak.eval at' * Δt := by
      have h1 : |y.cVelOn ν (Icc s₀ S) t| ≤ Nς.eval at' *
          ((tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') * Δt +
            (y.state t).eps ν ρ) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hph_t.2.2.2
      have hε_Δ : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt :=
        hsc_t.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsc_t.2.1 (by have := Ng.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
      have hNς := Nς.eval_nonneg hat0.le
      have hNb := Nb.eval_nonneg hat0.le
      have hNg := Ng.eval_nonneg hat0.le
      have hCD := tp.CD.eval_nonneg hat0.le; have hCZ := tp.CZ.eval_nonneg hat0.le
      have hK := tp.K.eval_nonneg hat0.le; have hQ := tp.Qstar.eval_nonneg hat0.le
      have h1_Nfrak : 1 ≤ Nfrak.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; linarith only [hCD, hCZ, hK, hQ]
      have hcore_le : (tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') +
          (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ ≤
          (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' := by
        have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
          dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
        rw [hNfeq]
        have h1' : 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := mul_nonneg (by positivity) (inv_nonneg.mpr M₀.pos_zero.le)
        nlinarith only [hNb, hCD, hCZ, hK, hQ, h1']
      have hNc_eq : Nc_core.eval at' = Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) := by
        dsimp only [Nc_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      rw [hNc_eq]
      have hε' := mul_le_mul_of_nonneg_left hε_Δ hNς
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcore_le hΔ0.le) hNς
      linarith only [h1, hε', hmul]
    -- 2. Bound `prepFnNorm` and pointwise envelope of `dilOp (cutVu/v)` via `dilOp V = dilOp W + q_w dilOp χ_w + q_a dilOp χ_a`!
    set qw := (y.state t).modeQ PF ρ χ F T hβt .weak
    set qa := (y.state t).modeQ PF ρ χ F T hβt .amp
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    have hq_bd : |qw| + |qa| ≤ tp.Qstar.eval at' * Pt * Δt := hT.2.2.2.2.2.2.1
    have hDW_pt : ∀ x ≥ 0, |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤
        tp.CD.eval at' * Pt * Δt * (1 + x) ^ 4 := hT.2.1
    have hDchi_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |dilOp (St.chiU i) x| + |dilOp (St.chiV i) x| ≤
        Npin.eval at' * (1 + x) ^ 4 := fun i hi x hx =>
      (hpin_t i hi).2.2.1 x hx |>.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : 3 ≤ 4))
        (Npin.eval_nonneg hat0.le))
    have hDV_pt : ∀ x ≥ 0, |dilOp ((y.state t).cutVu ν ρ χ F) x| + |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤
        (1 + Npin.eval at') * Nfrak.eval at' * Pt * Δt * (1 + x) ^ 4 := fun x hx => by
      rw [(hDV_eq x hx).1, (hDV_eq x hx).2]
      have htu := (abs_add_le (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + qw * dilOp (St.chiU .weak) x)
        (qa * dilOp (St.chiU .amp) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
      have htv := (abs_add_le (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x + qw * dilOp (St.chiV .weak) x)
        (qa * dilOp (St.chiV .amp) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul, abs_mul] at htu htv
      have hw1 := mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)
      have ha1 := mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)
      have hq1 := mul_le_mul_of_nonneg_right hq_bd (mul_nonneg (Npin.eval_nonneg hat0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
      have hDW1 := hDW_pt x hx
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      have hNpin_nn := Npin.eval_nonneg hat0.le
      have hCD_nn := tp.CD.eval_nonneg hat0.le; have hCZ_nn := tp.CZ.eval_nonneg hat0.le
      have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hfac : (tp.CD.eval at' + tp.Qstar.eval at' * Npin.eval at') ≤ (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hNpin_nn, hCD_nn, hCZ_nn, hK_nn, hQ_nn]
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (mul_nonneg hPt0.le hΔ0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
      linarith only [htu, htv, hw1, ha1, hq1, hDW1, hmul]
    have hDV_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin
        (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) ≤
        Ndv_core.eval at' * Nfrak.eval at' * Pt * Δt := by
      -- Since `prepFnNorm` only evaluates on `x ≥ 0`, replace `dilOp V` with `dilOp W + qw * dilOp χ_w + qa * dilOp χ_a`!
      let fWu := dilOp ((y.state t).filtWu PF ρ χ F T hβt)
      let fWv := dilOp ((y.state t).filtWv PF ρ χ F T hβt)
      let fCu := fun x => qw * dilOp (St.chiU .weak) x + qa * dilOp (St.chiU .amp) x
      let fCv := fun x => qw * dilOp (St.chiV .weak) x + qa * dilOp (St.chiV .amp) x
      have heq_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) =
          prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => fWu x + fCu x) (fun x => fWv x + fCv x) := by
        unfold prepFnNorm prepNorm
        have h1 : (∫ x in Ioi (0 : ℝ), (dilOp ((y.state t).cutVu ν ρ χ F) x ^ 2 + dilOp ((y.state t).cutVv ν ρ χ T) x ^ 2) * gw at' x) =
            ∫ x in Ioi (0 : ℝ), ((fWu x + fCu x) ^ 2 + (fWv x + fCv x) ^ 2) * gw at' x :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            dsimp only [fWu, fWv, fCu, fCv]; rw [(hDV_eq x (le_of_lt hx)).1, (hDV_eq x (le_of_lt hx)).2]; ring
        have h2 : (fun x => |dilOp ((y.state t).cutVu ν ρ χ F) x| + |dilOp ((y.state t).cutVv ν ρ χ T) x|) '' Icc (0 : ℝ) 3 =
            (fun x => |fWu x + fCu x| + |fWv x + fCv x|) '' Icc (0 : ℝ) 3 := by
          ext z; simp only [mem_image, mem_Icc]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
            dsimp only [fWu, fWv, fCu, fCv] <;> rw [(hDV_eq x hx.1).1, (hDV_eq x hx.1).2, add_assoc, add_assoc]
        have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |dilOp ((y.state t).cutVu ν ρ χ F) x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) =
            (fun x => (1 + x) ^ (-C.Jsp) * |fWu x + fCu x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) := by
          ext z; simp only [mem_image, mem_Ici]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
            dsimp only [fWu, fCu] <;> rw [(hDV_eq x (hcut_nn.trans hx)).1, add_assoc]
        rw [h1, h2, h3]
      rw [heq_prep]
      -- `MemLp` and `IsPrepFinite` for `fW` and `fC`
      have hm_fWu : Measurable fWu := (measurable_id.mul (measurable_deriv _)).neg
      have hm_fWv : Measurable fWv := (measurable_id.mul (measurable_deriv _)).neg
      have hmem_fWu : MemLp (fun x => (fWu x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWu fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWv x)]
      have hmem_fWv : MemLp (fun x => (fWv x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWv fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWu x)]
      have hm_dchi : ∀ i ∈ centralModes, Measurable (dilOp (St.chiU i)) ∧ Measurable (dilOp (St.chiV i)) := fun i _ =>
        ⟨(measurable_id.mul (measurable_deriv _)).neg, (measurable_id.mul (measurable_deriv _)).neg⟩
      have hmem_dchi : ∀ i ∈ centralModes,
          MemLp (fun x => (dilOp (St.chiU i) x : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => (dilOp (St.chiV i) x : ℂ)) 2 (ouMeasure at') := fun i hi =>
        ⟨memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 (hm_dchi i hi).1 fun x hx =>
            by linarith only [hDchi_pt i hi x hx, abs_nonneg (dilOp (St.chiV i) x)],
         memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 (hm_dchi i hi).2 fun x hx =>
            by linarith only [hDchi_pt i hi x hx, abs_nonneg (dilOp (St.chiU i) x)]⟩
      have hmem_fCu : MemLp (fun x => (fCu x : ℂ)) 2 (ouMeasure at') := by
        have heq : (fun x => (fCu x : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiU .weak) x : ℂ) + (qa : ℂ) * (dilOp (St.chiU .amp) x : ℂ) := by
          funext x; dsimp only [fCu]; push_cast; ring
        rw [heq]; exact ((hmem_dchi .weak hw_mem).1.const_mul (qw : ℂ)).add ((hmem_dchi .amp ha_mem).1.const_mul (qa : ℂ))
      have hmem_fCv : MemLp (fun x => (fCv x : ℂ)) 2 (ouMeasure at') := by
        have heq : (fun x => (fCv x : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiV .weak) x : ℂ) + (qa : ℂ) * (dilOp (St.chiV .amp) x : ℂ) := by
          funext x; dsimp only [fCv]; push_cast; ring
        rw [heq]; exact ((hmem_dchi .weak hw_mem).2.const_mul (qw : ℂ)).add ((hmem_dchi .amp ha_mem).2.const_mul (qa : ℂ))
      have hfin_W : IsPrepFinite Pt C.Jsp C.Kin fWu fWv :=
        isPrepFinite_of_poly_bound (k := 4) (by have := tp.CD.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn hDW_pt
      have hfin_chi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (dilOp (St.chiU i)) (dilOp (St.chiV i)) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 4) (Npin.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn (hDchi_pt i hi)
      have hfin_qw : IsPrepFinite Pt C.Jsp C.Kin (fun x => qw * dilOp (St.chiU .weak) x) (fun x => qw * dilOp (St.chiV .weak) x) :=
        isPrepFinite_of_poly_bound (M := |qw| * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)).trans_eq (by ring)
      have hfin_qa : IsPrepFinite Pt C.Jsp C.Kin (fun x => qa * dilOp (St.chiU .amp) x) (fun x => qa * dilOp (St.chiV .amp) x) :=
        isPrepFinite_of_poly_bound (M := |qa| * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)).trans_eq (by ring)
      have hfin_C : IsPrepFinite Pt C.Jsp C.Kin fCu fCv :=
        isPrepFinite_of_poly_bound (M := (|qw| + |qa|) * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            have h1 := add_le_add (abs_add_le (qw * dilOp (St.chiU .weak) x) (qa * dilOp (St.chiU .amp) x))
              (abs_add_le (qw * dilOp (St.chiV .weak) x) (qa * dilOp (St.chiV .amp) x))
            rw [abs_mul, abs_mul, abs_mul, abs_mul] at h1
            have hw1 := mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)
            have ha1 := mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)
            linarith only [h1, hw1, ha1]
      have hprep_W : prepFnNorm at' Pt C.H C.Jsp C.Kin fWu fWv ≤ tp.CD.eval at' * Pt * Δt := by
        have h1 : fWu = fun x => (Pt * Δt) * (fWu x / (Pt * Δt)) := by funext x; field_simp [hPt0.ne', hΔ0.ne']
        have h2 : fWv = fun x => (Pt * Δt) * (fWv x / (Pt * Δt)) := by funext x; field_simp [hPt0.ne', hΔ0.ne']
        have hfin_Wdiv : IsPrepFinite Pt C.Jsp C.Kin (fun x => fWu x / (Pt * Δt)) (fun x => fWv x / (Pt * Δt)) :=
          isPrepFinite_of_poly_bound (k := 4) (tp.CD.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (mul_pos hPt0 hΔ0), ← add_div]
            exact (div_le_div_of_nonneg_right (hDW_pt x hx) (mul_pos hPt0 hΔ0).le).trans_eq (by field_simp [hPt0.ne', hΔ0.ne'])
        rw [h1, h2]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := Pt * Δt) hPt0.le hcut_nn hfin_Wdiv
        rw [abs_of_pos (mul_pos hPt0 hΔ0)] at hsm
        have hT1 := hT.1; simp only [state_a_eq, state_P_eq] at hT1
        exact hsm.trans ((mul_le_mul_of_nonneg_left hT1 (mul_pos hPt0 hΔ0).le).trans_eq (by ring))
      have hprep_C : prepFnNorm at' Pt C.H C.Jsp C.Kin fCu fCv ≤ 2 * Npin.eval at' * tp.Qstar.eval at' * Pt * Δt := by
        have hmem_qwU : MemLp (fun x => ((qw * dilOp (St.chiU .weak) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qw * dilOp (St.chiU .weak) x : ℝ) : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiU .weak) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .weak hw_mem).1.const_mul (qw : ℂ)
        have hmem_qwV : MemLp (fun x => ((qw * dilOp (St.chiV .weak) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qw * dilOp (St.chiV .weak) x : ℝ) : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiV .weak) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .weak hw_mem).2.const_mul (qw : ℂ)
        have hmem_qaU : MemLp (fun x => ((qa * dilOp (St.chiU .amp) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qa * dilOp (St.chiU .amp) x : ℝ) : ℂ)) = fun x => (qa : ℂ) * (dilOp (St.chiU .amp) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .amp ha_mem).1.const_mul (qa : ℂ)
        have hmem_qaV : MemLp (fun x => ((qa * dilOp (St.chiV .amp) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qa * dilOp (St.chiV .amp) x : ℝ) : ℂ)) = fun x => (qa : ℂ) * (dilOp (St.chiV .amp) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .amp ha_mem).2.const_mul (qa : ℂ)
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_qwU hmem_qwV hmem_qaU hmem_qaV hfin_qw hfin_qa
        have hsmw := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qw) hPt0.le hcut_nn (hfin_chi .weak hw_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .weak hw_mem).1 (abs_nonneg qw))
        have hsma := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qa) hPt0.le hcut_nn (hfin_chi .amp ha_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .amp ha_mem).1 (abs_nonneg qa))
        have hqmul := mul_le_mul_of_nonneg_right hq_bd (Npin.eval_nonneg hat0.le)
        linarith only [hadd, hsmw, hsma, hqmul]
      have htot := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_fWu hmem_fWv hmem_fCu hmem_fCv hfin_W hfin_C
      have hNdv_eq : Ndv_core.eval at' = 8 * (1 + Npin.eval at') := by
        dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      rw [hNdv_eq]
      have hCD_nn := tp.CD.eval_nonneg hat0.le; have hCZ_nn := tp.CZ.eval_nonneg hat0.le
      have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hNpin_nn := Npin.eval_nonneg hat0.le
      have hcoeff : 2 * tp.CD.eval at' + 4 * Npin.eval at' * tp.Qstar.eval at' ≤ 8 * (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hCD_nn, hCZ_nn, hK_nn, hQ_nn, hNpin_nn]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hPt0.le hΔ0.le)
      linarith only [htot, hprep_W, hprep_C, hmul]
    -- 3. Combine `|c_t|` and `dilOp V_t`, converting `Pt * Δt^2` to `exp (c_A1 * at')`!
    have hPΔ2_exp : Pt * Δt ^ 2 ≤ NrpP.eval at' * NrpΔ.eval at' * M₀.eval at' ^ 2 * Real.exp (c_A1 * at') := by
      have h1P := (hrpP (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      rw [Real.rpow_one] at h1P
      have h1Δ := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hΔsq : Δt ^ 2 = M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
        unfold Δt deltaScale; rw [mul_pow, sq ((y.β t) ^ (1 - pExp ρ)), ← Real.rpow_add hβ0]; congr 2; ring
      rw [hΔsq]
      have hmul := mul_le_mul h1P h1Δ (Real.rpow_nonneg hβ0.le _) (mul_nonneg (NrpP.eval_nonneg hat0.le) (Real.exp_pos _).le)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg (M₀.eval at'))
      have hexp : Real.exp ((1 / 2 : ℝ) * at') * Real.exp (((2 - 2 * pExp ρ) / 2) * at') = Real.exp (c_A1 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
      refine (le_of_eq (by ring : Pt * (M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ)) = M₀.eval at' ^ 2 * (Pt * (y.β t) ^ (2 - 2 * pExp ρ)))).trans
        (hmul2.trans_eq (by rw [← hexp]; ring))
    have hNin_eq : N_in.eval at' = Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') *
        (NrpP.eval at' * NrpΔ.eval at' * (M₀.eval at' * M₀.eval at')) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul]; ring
    have hG_eq_nn : ∀ x ≥ 0,
        Gu t x = y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x ∧
        Gv t x = y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x := fun x hx => by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact ⟨by simp [Gu, dilOp], by simp [Gv, dilOp]⟩
      · exact ⟨by simp only [Gu, ite_eq_left (And.intro ht hxpos)], by simp only [Gv, ite_eq_left (And.intro ht hxpos)]⟩
    have hfin_DV : IsPrepFinite Pt C.Jsp C.Kin (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) :=
      isPrepFinite_of_poly_bound (k := 4) (by have := Npin.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn hDV_pt
    have hNc_nn := Nc_core.eval_nonneg hat0.le
    have hNdv_nn := Ndv_core.eval_nonneg hat0.le
    have hNf_nn := Nfrak.eval_nonneg hat0.le
    constructor
    · rw [prepFnNorm_congr_nonneg hcut_nn hG_eq_nn]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := y.cVelOn ν (Icc s₀ S) t) hPt0.le hcut_nn hfin_DV
      have h1 := hsm.trans (mul_le_mul hc_bd hDV_prep (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left hPΔ2_exp (by positivity : 0 ≤ Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at'))
      rw [hNin_eq]; linarith only [h1, h2]
    · intro x hx
      rw [(hG_eq_nn x hx).1, (hG_eq_nn x hx).2, Real.rpow_zero, mul_one, abs_mul, abs_mul, ← mul_add]
      have h1 := mul_le_mul hc_bd (hDV_pt x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      have h18 : (1 + Npin.eval at') ≤ Ndv_core.eval at' := by
        dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have := Npin.eval_nonneg hat0.le; linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left hPΔ2_exp (by positivity : 0 ≤ Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') * (1 + x) ^ 4)
      have h3 : (Nc_core.eval at' * Nfrak.eval at' * Δt) * ((1 + Npin.eval at') * Nfrak.eval at' * Pt * Δt * (1 + x) ^ 4) ≤
          (Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') * (1 + x) ^ 4) * (Pt * Δt ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ Nc_core.eval at' * Nfrak.eval at' * Nfrak.eval at' * (Pt * Δt ^ 2) * (1 + x) ^ 4)
        linarith only [hm]
      rw [hNin_eq]; linarith only [h1, h2, h3]
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  -- Transfer `Gu, Gv` to un-indicated `cVel * dilOp V` on `Icc s₀ S` and convert `exp(c_A1 * as)` to `thetaCore * frakC * Δs`!
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s)
  set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hΔ_tc : Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A1 * as) ≤ NrpP.eval as * NrpΔ.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps * Δs ^ 2 := by
    have h1P := (hrpP (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
    rw [Real.rpow_one] at h1P
    have h1Δ := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
      have hsq : (y.β s) ^ (2 - 2 * pExp ρ) = ((y.β s) ^ (1 - pExp ρ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hβs0]; congr 1; ring
      have h1 : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
        have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
        rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
      rw [hsq, ← mul_pow]; exact pow_le_pow_left₀ (Real.rpow_nonneg hβs0.le _) h1 2
    have hexp : Real.exp (c_A1 * as) = Real.exp ((1 / 2 : ℝ) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
    rw [hexp]
    have hm1 := mul_le_mul h1P (h1Δ.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP.eval_nonneg has0.le) hPs0.le)
    linarith only [hm1]
  have hNfin_eq : Nfin.eval as = Nout.eval as * NrpP.eval as * NrpΔ.eval as * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn
      (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs
        (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
        (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)) (Icc s₀ S) := fun t ht => by
    unfold projRowKernel
    have hpsi_eq : ∀ (h : βmin ≤ y.β t) (i : ModeIdx),
        (PF.five (y.β t) h).psiFn i (Gu t) (Gv t) =
        (PF.five (y.β t) h).psiFn i (fun x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
          (fun x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x) := fun h i => by
        unfold FiveModeData.psiFn
        refine congrArg (fun v : H2Space (refA ν (y.β t)) => ((PF.five (y.β t) h).psi i v).re) (Prod.ext ?_ ?_)
        · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx)]
        · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx)]
    refine congrArg (fun v : H2Space as =>
      ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (v, 0)) (Prod.ext ?_ ?_)
    · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx), hpsi_eq]
    · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx), hpsi_eq]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 : Nout.eval as * Real.exp (c_A1 * as) / Ps ≤ Nfin.eval as * Δs ^ 2 := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
      refine hm.trans_eq ?_; rw [hNfin_eq]; field_simp [hPs0.ne']
    have h2 : Nfin.eval as * Δs ^ 2 ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    exact h1.trans h2
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 : Nout.eval as * Real.exp (c_A1 * as) ≤ Nfin.eval as * Ps * Δs ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
      rw [hNfin_eq]; linarith only [hm]
    have h2 : Nfin.eval as * Ps * Δs ^ 2 ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_right hΔ_tc (mul_pos hPs0 hΔs0).le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    exact h1.trans h2

set_option maxHeartbeats 2400000 in
/-- **Row A2a (`Q_t(nonlinExp_t)`)**: splits into `nonlinExp_t` (bounded via `fimiv7_allpairinterface_of`)
minus `∑_{i ∈ centralModes} ψ_{i,t}(nonlinExp_t) * φ_{i,t}` (bounded via `prepared_row_with_proj_bound`
raw part + `psiFn_nonlinExp_eq_burnSource` + `Need.central_row_bounds`). -/
theorem interior_row_A2a {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => nonlinExpU ν ρ χ F T (y.state t) x)
            (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, σap, Nburn, βap, hσap_pos, hβap_min, _, hap_q⟩ :=
    fimiv7_allpairinterface_of PF ρ C χ hThm hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Nap0, hap0⟩ := hap_q 0
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσap_pos
  have hcr' := hcr; obtain ⟨Ncr, βcr, _, hcr_bd⟩ := hcr'
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, _, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, _, _, h34_m, _, h34_meas⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (2 - 2 * pExp ρ)
  obtain ⟨NrpPh, βrpPh, _, hrpPh⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-(1 / 2 : ℝ))
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βD, _, hD⟩ := Dyn.V.refDepth_bounds
  set C_A : ℝ := 1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ / (M₀.coeff 0) ^ 2
  have hCA_pos : 0 < C_A := by
    have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
    have := M₀.pos_zero; positivity
  set c_m : ℝ := -(1 / 4 : ℝ) + (1 - pExp ρ)
  let N_m : PosPoly := (PosPoly.const (4 * C_A) (by positivity)).mul
    ((Ncr.mul Nburn).mul ((Nfa.add N34).mul ((M₀.mul M₀).mul (NrpΔ.mul NrpPh))))
  obtain ⟨Nout_m, βpr_m, _, hpr_m⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_m
    c_m 0 1 2 le_rfl one_pos
  let Nfin : PosPoly := Nap0.add ((Nout_m.mul (NrpΔ.mul NrpPh)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)))
  set βstar : ℝ := max (max (max βap βJ) (max βcr βfa))
    (max (max (max β34 βreg) (max βsc βrpΔ)) (max (max βrpPh βF) (max βpr_m (max (max βC βD) 16))))
  have hβstar_min : βmin ≤ βstar := hβap_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set Δs := deltaScale M₀ ρ as (y.β s)
  set Bs := (y.state s).B ρ
  set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by
    linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < Bs := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hap_all := hap0 F₀ T₀ F T τmax y s₀ S hctx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  have hDs_depth := hD ν hν (y.β s)
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))))
  -- Split `f t = fBurn t - fMod t` on `Icc s₀ S`
  let fBurn : ℝ → AugSpace as := rawRowKernel PF ρ y s₀ s hβs
    (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
  let Mu : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiU i x
    else 0 else 0
  let Mv : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiV i x
    else 0 else 0
  let fMod : ℝ → AugSpace as := fun t =>
    let rJ := Js / y.factorJ ν ρ s₀ t
    let src : H2Space as := (R10.toLpOU as (fun x => (Mu t x : ℂ)), R10.toLpOU as (fun x => (Mv t x : ℂ)))
    ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
  -- 1. Uniform upper bound `√(profEvalE ν (y.β t) x) ≤ exp 5 * Pt` and lower bound on `√(Es x)` for `MemLp`
  have hsqrtE_hi : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, √(profEvalE ν (y.β t) x) ≤ Real.exp 5 * refP ν (y.β t) := fun t ht x hx => by
    have hDt := hD ν hν (y.β t)
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))))
    have hPt0 : 0 < refP ν (y.β t) := by
      linarith only [(hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.1]
    have hw_le : profW ν (y.β t) x ≤ 2 * Real.log (refP ν (y.β t)) + 10 :=
      (le_csSup hDt.1 ⟨x, hx, rfl⟩).trans (by linarith only [(abs_le.mp hDt.2.2.1).2])
    have hE_le : profEvalE ν (y.β t) x ≤ (Real.exp 5 * refP ν (y.β t)) ^ 2 := by
      unfold profEvalE
      refine (Real.exp_le_exp.mpr hw_le).trans_eq ?_
      rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (5 : ℝ) = 10 by norm_num,
        mul_comm (2 : ℝ) (Real.log (refP ν (y.β t))), Real.exp_mul, Real.exp_log hPt0, Real.rpow_two, mul_comm]
    exact (Real.sqrt_le_sqrt hE_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrtEs_lo : ∀ x ≥ 0, (√(profEvalE ν (y.β s) x))⁻¹ ≤ Real.exp ((Ps + 30) / 2) * (1 + x) := fun x hx => by
    have hlogPs_nn : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    have hw_lo : -(Ps + 30) - 2 * Real.log (1 + x) ≤ profW ν (y.β s) x := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hd := hDs_depth.2.2.2.2.1 x ⟨hx, hx1⟩
        unfold refDepth at hd
        have hs_lo := (abs_le.mp hDs_depth.2.2.1).1
        have hlog1x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx])
        linarith only [hd, hs_lo, hlogPs_nn, hlog1x_nn]
      · have hh := (abs_le.mp (hDs_depth.2.2.2.2.2 x hx1.le)).1
        linarith only [hh, hlogPs_nn, hPs0]
    have hE_ge : Real.exp (-(Ps + 30)) / (1 + x) ^ 2 ≤ profEvalE ν (y.β s) x := by
      unfold profEvalE
      refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr hw_lo)
      symm
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (2 * Real.log (1 + x)), ← div_eq_mul_inv,
        mul_comm (2 : ℝ) (Real.log (1 + x)), Real.exp_mul,
        Real.exp_log (by linarith only [hx]), Real.rpow_two]
    have hsq_ge : Real.exp (-((Ps + 30) / 2)) / (1 + x) ≤ √(profEvalE ν (y.β s) x) := by
      have h1 : (Real.exp (-((Ps + 30) / 2)) / (1 + x)) ^ 2 = Real.exp (-(Ps + 30)) / (1 + x) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [← h1] at hE_ge
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hE_ge)
    have hinv := inv_anti₀ (by positivity : 0 < Real.exp (-((Ps + 30) / 2)) / (1 + x)) hsq_ge
    refine hinv.trans_eq ?_
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  -- Pointwise polynomial bound for `nonlinExpU/V` (and uniform bound over `Icc s₀ S`)
  have hburn_pt : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤
        (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
          (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3 * (1 + x) := fun t ht x hx => by
    have hapt := hap_all t ht (hβ_min t ht)
    have h1 := hapt.2.2.1 x hx
    simp only [state_a_eq, state_P_eq] at h1
    have hE := hsqrtE_hi t ht x hx
    have hnu : |nonlinExpU ν ρ χ F T (y.state t) x| = √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| := by
      unfold nonlinExpU; simp only [state_β_eq]; rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnv : |nonlinExpV ν ρ χ F T (y.state t) x| = ν⁻¹ * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) := by
      unfold nonlinExpV; simp only [state_β_eq]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [PF.hν1])), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    rw [hnu, hnv]
    have hmul := mul_le_mul hE h1 (abs_nonneg _) (by
      have := (hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.1
      positivity)
    have hν0 : 0 < ν := by linarith only [PF.hν1]
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 1 + ν⁻¹ by positivity)
    refine le_trans (le_of_eq (by ring)) (hmul2.trans_eq (by ring))
  -- Continuity of `refA, refP, factorJ` on `Icc s₀ S`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
      hC (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))))) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ S)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne')).aestronglyMeasurable
      measurableSet_Icc
  have hcont_bp : ContinuousOn (fun t => (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
      (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3) (Icc s₀ S) :=
    (((continuousOn_const.mul (Nburn.continuous_eval.comp_continuousOn hca)).mul
      ((((M₀.continuous_eval.comp_continuousOn hca).pow 2).mul
          (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')).add
        (continuousOn_const.mul (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')))).mul
      (hcP.pow 3))
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_bp
  have hburn_unif : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := fun t ht x hx =>
    (hburn_pt t ht x hx).trans (mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMb t ht)).trans (le_max_right 0 Mb)) (by linarith only [hx]))
  -- 2. Bound `fBurn` via `fimiv7_allpairinterface_of` + `factorJ_ratio_bounds`!
  have hm_NexpU := hreg_all.hm_NexpU
  have hm_NexpV := hreg_all.hm_NexpV
  have hm_yh := hreg_all.hm_yh
  have hm_modes := hreg_all.hm_modes
  have hprofW_m : ∀ t ∈ Icc s₀ S, Measurable (profW ν (y.β t)) := fun t ht => by
    have h1 := hm_yh.comp ((measurable_const (a := t)).prodMk measurable_id)
    have h2 : Measurable (fun x => (y.state t).yh ν x) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using h1
    have heq : profW ν (y.β t) = fun x => (y.state t).yh ν x + (y.state t).Wh := by
      funext x; unfold ChartState.yh; simp only [state_β_eq]; ring
    rw [heq]; exact h2.add measurable_const
  have hburn_id : ∀ t ∈ Icc s₀ S,
      ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))) : H2Space as) =
      R10.burnSource ν Ds.prof (R10.toLpOU as (fun x =>
        (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ))) := by
    intro t ht
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hEs_m : Measurable (fun x => √(profEvalE ν (y.β s) x)) :=
      Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp (hprofW_m s hs))
    have hEp : ∀ β z, 0 < profEvalE ν β z := fun β z => Real.exp_pos _
    have hratio_eq : ∀ x : ℝ, √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x =
        -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β s) x) := fun x => by
      unfold nonlinExpU; simp only [state_β_eq]
      rw [neg_neg, Real.sqrt_div (hEp _ _).le, div_mul_eq_mul_div]
    let rfn : ℝ → ℝ := fun x => √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x
    have hratio_m : Measurable rfn := by
      have h1 : rfn = fun x => -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β s) x) := funext hratio_eq
      rw [h1]; exact hnu_m.neg.div hEs_m
    have hhu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hhv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hhr_mem0 : MemLp (fun x => (rfn x : ℂ)) 2 (ouMeasure as) := by
      refine memLp_ouMeasure_of_poly_bound (M := Real.exp ((Ps + 30) / 2) * max 0 Mb) has0 2 hratio_m fun x hx => ?_
      dsimp only [rfn]
      rw [hratio_eq, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (hEp _ _)), div_eq_mul_inv, mul_comm]
      have h1 := hsqrtEs_lo x hx
      have h2 : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
      calc (√(profEvalE ν (y.β s) x))⁻¹ * |nonlinExpU ν ρ χ F T (y.state t) x|
          ≤ (Real.exp ((Ps + 30) / 2) * (1 + x)) * (max 0 Mb * (1 + x)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = Real.exp ((Ps + 30) / 2) * max 0 Mb * (1 + x) ^ 2 := by ring
    have hrfn_eq : (fun x => (rfn x : ℂ)) =
        fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      funext x; dsimp only [rfn]; push_cast; rfl
    have hhr_mem : MemLp (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      hrfn_eq ▸ hhr_mem0
    set hLp : HSpace as := R10.toLpOU as (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ))
    have hh_ae : (hLp : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      dsimp only [hLp]; rw [R10.toLpOU_eq_of_memLp hhr_mem]; exact hhr_mem.coeFn_toLp
    have hu_ae : (R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hhu_mem]; exact hhu_mem.coeFn_toLp
    have hv_ae : (R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hhv_mem]; exact hhv_mem.coeFn_toLp
    have hSE_ae : ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) hLp : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => ((√(Ds.prof.E x) : ℝ) : ℂ) * (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      filter_upwards [Ds.prof.SE.op_ae (μ := ouMeasure as) hLp, hh_ae] with x h1 h2
      rw [h1, h2]; rfl
    have hsq_mul : ∀ x : ℝ, √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) =
        √(profEvalE ν (y.β t) x) := fun x => by
      rw [← Real.sqrt_mul (hEp _ _).le, mul_div_cancel₀ _ (hEp _ _).ne']
    have h1 : R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) = (R10.burnSource ν Ds.prof hLp).1 := by
      apply Lp.ext; unfold R10.burnSource
      filter_upwards [hu_ae, Lp.coeFn_neg (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hux hneg hse hxpos
      rw [hux]; change (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) = (-(Ds.prof.SE.op hLp) : HSpace as) x
      rw [hneg, Pi.neg_apply, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      refine congrArg Complex.ofReal ?_
      unfold nonlinExpU; simp only [state_β_eq]; rw [← mul_assoc, hsq_mul]
    have h2 : R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) = (R10.burnSource ν Ds.prof hLp).2 := by
      apply Lp.ext; unfold R10.burnSource
      filter_upwards [hv_ae, Lp.coeFn_smul ((ν : ℂ)⁻¹) (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hvx hsm hse hxpos
      rw [hvx]; change (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) = (((ν : ℂ)⁻¹ • Ds.prof.SE.op hLp : HSpace as)) x
      rw [hsm, Pi.smul_apply, smul_eq_mul, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      unfold nonlinExpV; simp only [state_β_eq]; rw [← mul_assoc (√(profEvalE ν (y.β s) x)), hsq_mul]; ring
    exact Prod.ext h1 h2
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hfBurn_m : AEStronglyMeasurable fBurn (volume.restrict (Icc s₀ S)) := by
    have hsrc_m := aestronglyMeasurable_toLpOU_pair_of_joint (s₀ := s₀) (S := S) (M := max 0 Mb) has0 1 hm_NexpU hm_NexpV fun t ht x hx => by
      simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx
    have hsrc_c : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ S)) := by
      refine hsrc_m.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [ite_eq_left ht]
    exact hrJ_aesm.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_c.prodMk aestronglyMeasurable_const))
  have hfBurn_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fBurn t).1 := by
    filter_upwards [hne_ae] with t hne
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfBurn_Ym := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfBurn_m hfBurn_dom
  have hfBurn_Xm : AEStronglyMeasurable (fun t => ‖(fBurn t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hfBurn_m).norm
  have hap_s := (hap_all s hs hβs).2.2.2.1
  have hap_s_bd : (∫ t in Icc s₀ S,
      |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
           (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := Ss.splitKernel (s - t) (src, 0)
         Ss.augYNorm C.M out + ‖out.1‖)) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) := by
    refine hap_s.2.trans_eq ?_
    simp only [state_a_eq, pow_zero, div_one]; rfl
  have hfBurn_pt : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
          (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
           let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
             (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
           let out := Ss.splitKernel (s - t) (src, 0)
           Ss.augYNorm C.M out + ‖out.1‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    rw [pow_zero, one_mul]
    have hr := hJ_s t ht
    have hid := hburn_id t ht
    have hhd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
      ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)
    have hY := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hhd
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at hY
    change Ss.augYNorm C.M (fBurn t) ≤ (Js / y.factorJ ν ρ s₀ t) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)) at hY
    have hX : ‖(fBurn t).1‖ = (Js / y.factorJ ν ρ s₀ t) * ‖(Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖ := by
      dsimp only [fBurn, rawRowKernel]
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have hsum : Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        (Js / y.factorJ ν ρ s₀ t) * (Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
            R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)) +
          ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
              R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖) := by
      linarith only [hY, hX]
    refine hsum.trans ?_
    rw [hid]
    have hto : R10.toLpOU as (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) =
        R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) := rfl
    rw [hto]
    have hr' : Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σap * (y.state s).a ν * |s - t|) := by
      simpa only [state_a_eq] using hr.2.1
    refine mul_le_mul hr' (le_of_eq rfl) (add_nonneg (augYNorm_nonneg_of Ss C.M _) (norm_nonneg _)) (Real.exp_pos _).le
  have hfBurn_Yint : IntegrableOn (fun t => Ss.augYNorm C.M (fBurn t)) (Icc s₀ S) :=
    hap_s.1.mono' hfBurn_Ym (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; linarith only [ht, norm_nonneg (fBurn t).1])
  have hfBurn_Xint : IntegrableOn (fun t => ‖(fBurn t).1‖) (Icc s₀ S) :=
    hap_s.1.mono' hfBurn_Xm (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])
  have hfBurn_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfBurn_m hfBurn_Yint hfBurn_Xint
  have hburn_IY : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fBurn t)) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) :=
    (integral_mono_ae hfBurn_Yint hap_s.1 (hfBurn_pt.mono fun t ht => by linarith only [ht, norm_nonneg (fBurn t).1])).trans hap_s_bd
  have hburn_IX : (∫ t in Icc s₀ S, ‖(fBurn t).1‖) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) :=
    (integral_mono_ae hfBurn_Xint hap_s.1 (hfBurn_pt.mono fun t ht => by linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])).trans hap_s_bd
  -- 3. Bound `fMod` via `prepared_row_with_proj_bound` (raw part `.1`)!
  have hpsi_m : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
        (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0) := by
    intro i hi
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β
      (fun t x => if t ∈ Icc s₀ S then nonlinExpU ν ρ χ F T (y.state t) x else 0)
      (fun t x => if t ∈ Icc s₀ S then nonlinExpV ν ρ χ F T (y.state t) x else 0)
      (max 0 Mb) 1 hctx.s₀_lt_s₁ hctx.cont_β
      (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      hm_NexpU hm_NexpV fun t ht x hx => by
        simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx).1
    have heq : (Icc s₀ S).indicator (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (fun x => if t ∈ Icc s₀ S then nonlinExpU ν ρ χ F T (y.state t) x else 0)
            (fun x => if t ∈ Icc s₀ S then nonlinExpV ν ρ χ F T (y.state t) x else 0) else 0) =
        fun t => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht]
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    rwa [← heq]
  have hMu_m : Measurable (Function.uncurry Mu) := by
    have heq : Function.uncurry Mu = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Mu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mu, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).1
  have hMv_m : Measurable (Function.uncurry Mv) := by
    have heq : Function.uncurry Mv = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Mv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mv, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).2.1
  have hM_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') ∧
      ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Dt := PF.coupled (y.β t) hβt; set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
    have hβt0 : 0 < y.β t := by
      linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hapt := hap_all t ht hβt
    have hsct := hsc_all t ht
    have hcr_t := (hcr_bd (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).1
    have hfa_t := hfa_bd (y.β t) hβt ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have h34_t := h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    -- Bound `A_t ≤ C_A * M₀(at')^2 * β_t^(2 - 2p)`
    have hAt_le : M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) + ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ) ≤
        C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
      have hbp := hsct.2.2.1
      have hΔsq : deltaScale M₀ ρ at' (y.β t) ^ 2 = M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
        unfold deltaScale; rw [mul_pow, sq ((y.β t) ^ (1 - pExp ρ)), ← Real.rpow_add hβt0]; congr 2; ring
      change (y.β t) ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * deltaScale M₀ ρ at' (y.β t) ^ 2 at hbp
      rw [hΔsq] at hbp
      have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
      have h1 := mul_le_mul_of_nonneg_left hbp (Real.rpow_pos_of_pos hKp0 (pExp ρ)).le
      dsimp only [C_A]; rw [div_eq_mul_inv, ← inv_pow]; linarith only [h1]
    -- Bound `|St.psiFn i (nonlinExpU t) (nonlinExpV t)| ≤ Ncr(at') / Pt * Nburn(at') * C_A * M₀(at')^2 * β_t^(2 - 2p)`
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hht_m : Measurable (burnDensity ν ρ χ F T (y.state t)) := by
      have heq : burnDensity ν ρ χ F T (y.state t) = fun x => -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β t) x) := by
        funext x; unfold nonlinExpU; simp only [state_β_eq]
        have hsq_pos : 0 < √(profEvalE ν (y.β t) x) := Real.sqrt_pos.mpr (Real.exp_pos _)
        rw [neg_neg, mul_div_cancel_left₀ _ hsq_pos.ne']
      rw [heq]; exact hnu_m.neg.div (Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp (hprofW_m t ht)))
    have hht_mem : MemLp (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound
        (M := Nburn.eval at' * (M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) + ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * Pt ^ 2)
        hat0 1 hht_m fun x hx => by simpa only [state_a_eq, state_P_eq, pow_one] using hapt.2.2.1 x hx
    have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) hat0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) hat0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hpsi_bd : ∀ i ∈ centralModes,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| ≤
          (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) := fun i hi => by
      rw [psiFn_nonlinExp_eq_burnSource St i rfl hht_mem hnu_mem hnv_mem]
      calc |(St.psi i (R10.burnSource ν Dt.prof (R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))))).re|
          ≤ ‖St.psi i (R10.burnSource ν Dt.prof (R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))))‖ :=
            Complex.abs_re_le_norm _
        _ ≤ (Ncr.eval at' / Pt) * ‖R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))‖ :=
            (hcr_t i hi).2.2.2.2.2.1 _
        _ = (Ncr.eval at' / Pt) * xNorm at' (burnDensity ν ρ χ F T (y.state t)) := by rw [norm_toLpOU_eq_xNorm hht_mem]
        _ ≤ (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) :=
            mul_le_mul_of_nonneg_left (hapt.2.1.trans (mul_le_mul_of_nonneg_left hAt_le (Nburn.eval_nonneg hat0.le)))
              (div_nonneg (Ncr.eval_nonneg hat0.le) hPt0.le)
    -- Convert `Pt^(-1/2) * β_t^(2 - 2p)` to `NrpPh * NrpΔ * exp(c_m * at')`
    have hpow_exp : Pt ^ (-(1 / 2 : ℝ)) * (y.β t) ^ (2 - 2 * pExp ρ) ≤
        NrpΔ.eval at' * NrpPh.eval at' * Real.exp (c_m * at') := by
      have h1 := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
      have h2 := (hrpPh (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      have hexp : Real.exp ((-(1 / 2 : ℝ) / 2) * at') * Real.exp (((2 - 2 * pExp ρ) / 2) * at') = Real.exp (c_m * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
      have hmul := mul_le_mul h2 h1 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpPh.eval_nonneg hat0.le) (Real.exp_pos _).le)
      refine hmul.trans_eq ?_; rw [← hexp]; ring
    have hinv_sq : √Pt / Pt = Pt ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hPt0.le, ← one_div, div_eq_div_iff hPt0.ne' (Real.rpow_pos_of_pos hPt0 _).ne',
        one_mul, ← Real.rpow_add hPt0]; norm_num
    set S_b : ℝ := C_A * Ncr.eval at' * Nburn.eval at' * M₀.eval at' ^ 2 * (NrpΔ.eval at' * NrpPh.eval at') * Real.exp (c_m * at')
    have hSb_nn : 0 ≤ S_b := by
      have hCA_nn : 0 ≤ C_A := by
        dsimp only [C_A]; have := M₀.pos_zero
        have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
        positivity
      have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le
      have := NrpΔ.eval_nonneg hat0.le; have := NrpPh.eval_nonneg hat0.le; positivity
    have hpsi_sqP : ∀ i ∈ centralModes,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt| ≤ S_b := fun i hi => by
      rw [abs_mul, abs_of_pos hsqPt0]
      have h1 := mul_le_mul_of_nonneg_right (hpsi_bd i hi) hsqPt0.le
      have hrew : Ncr.eval at' / Pt * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) * √Pt =
          (C_A * Ncr.eval at' * Nburn.eval at' * M₀.eval at' ^ 2) * ((√Pt / Pt) * (y.β t) ^ (2 - 2 * pExp ρ)) := by ring
      rw [hrew, hinv_sq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow_exp (by
        have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le; positivity)).trans_eq (by dsimp only [S_b]; ring))
    have hNm_eval : N_m.eval at' = 4 * (Nfa.eval at' + N34.eval at') * S_b / Real.exp (c_m * at') := by
      dsimp only [N_m, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      field_simp [(Real.exp_pos (c_m * at')).ne']
    have hNm_exp : N_m.eval at' * Real.exp (c_m * at') = 4 * (Nfa.eval at' + N34.eval at') * S_b := by
      rw [hNm_eval, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    have hMu_eq : Mu t = fun x =>
        St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .weak x +
        St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .amp x := by
      funext x; dsimp only [Mu, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
    have hMv_eq : Mv t = fun x =>
        St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .weak x +
        St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .amp x := by
      funext x; dsimp only [Mv, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
    have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x| +
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x| ≤
          S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
      rw [abs_mul, abs_mul, ← mul_add]
      have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).1 x hx) (abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))))
      have hrew : |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| * (N34.eval at' * √Pt * (1 + x) ^ 2) =
          |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
        rw [abs_mul, abs_of_pos hsqPt0]; ring
      rw [hrew] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (hpsi_sqP i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
    have hfin_phi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
      refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
      rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
      exact (div_le_div_of_nonneg_right ((h34_t i hi).1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
    have hprep_mode : ∀ i ∈ centralModes,
        prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) ≤
          S_b * Nfa.eval at' := fun i hi => by
      set sc := St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt
      have hU : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x) =
          fun x => sc * (St.phiU i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
      have hV : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) =
          fun x => sc * (St.phiV i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
      rw [hU, hV]
      exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn (hfin_phi i hi)).trans
        (mul_le_mul (hpsi_sqP i hi) (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hSb_nn)
    have hphi_mem : ∀ i ∈ centralModes,
        MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
        MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
      have hmU : Measurable (St.phiU i) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).1.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hmV : Measurable (St.phiV i) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
      exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by
          linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x)],
        memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by
          linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)]⟩
    have hfin_mode : ∀ i ∈ centralModes,
        IsPrepFinite Pt C.Jsp C.Kin
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) := fun i hi =>
      isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
    change prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') ∧
      ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2
    rw [hMu_eq, hMv_eq, hNm_exp]
    constructor
    · have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
        (hphi_mem .weak hw_mem).1 (hphi_mem .weak hw_mem).2 (hphi_mem .amp ha_mem).1 (hphi_mem .amp ha_mem).2
        (hfin_mode .weak hw_mem) (hfin_mode .amp ha_mem)
      have hnn := mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)
      linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hnn]
    · intro x hx
      rw [Real.rpow_zero, mul_one]
      have htri := add_le_add
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .amp x))
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .amp x))
      have hnn := mul_nonneg (mul_nonneg hSb_nn (Nfa.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
      have hnn2 := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
      linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, hnn, hnn2]
  have hmod_res := (hpr_m y s₀ S Mu Mv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hMu_m hMv_m hM_bds s hs hβs).1
  -- 4. Combine `f t = fBurn t - fMod t` on `Icc s₀ S`!
  have hf_eq : Set.EqOn
      (projRowKernel PF ρ y s₀ s hβs (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x))
      (fun t => fBurn t - fMod t) (Icc s₀ S) := fun t ht => by
    have hβt := hβ_min t ht
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hMu_mem : MemLp (fun x => (Mu t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t))) has0 2 (hMu_m.comp ((measurable_const (a := t)).prodMk measurable_id)) fun x hx => by
        have h1 := (hM_bds t ht).2 x hx; simp only [Real.rpow_zero, mul_one] at h1
        linarith only [h1, abs_nonneg (Mv t x)]
    have hMv_mem : MemLp (fun x => (Mv t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t))) has0 2 (hMv_m.comp ((measurable_const (a := t)).prodMk measurable_id)) fun x hx => by
        have h1 := (hM_bds t ht).2 x hx; simp only [Real.rpow_zero, mul_one] at h1
        linarith only [h1, abs_nonneg (Mu t x)]
    have hsubU : R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then nonlinExpU ν ρ χ F T (y.state t) x -
        ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
          (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
        R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mu t x : ℂ)) := by
      have h1 : (fun x => (((if h : βmin ≤ y.β t then nonlinExpU ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
          fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) + (-1 : ℂ) * (Mu t x : ℂ) := by
        funext x; dsimp only [Mu]; rw [dite_eq_left hβt, ite_eq_left ht, dite_eq_left hβt]; push_cast; ring
      rw [h1, toLpOU_add_of_memLp hnu_mem (hMu_mem.const_mul (-1)), toLpOU_smul_of_memLp (-1) hMu_mem, neg_one_smul, sub_eq_add_neg]
    have hsubV : R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then nonlinExpV ν ρ χ F T (y.state t) x -
        ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
          (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mv t x : ℂ)) := by
      have h1 : (fun x => (((if h : βmin ≤ y.β t then nonlinExpV ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
          fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) + (-1 : ℂ) * (Mv t x : ℂ) := by
        funext x; dsimp only [Mv]; rw [dite_eq_left hβt, ite_eq_left ht, dite_eq_left hβt]; push_cast; ring
      rw [h1, toLpOU_add_of_memLp hnv_mem (hMv_mem.const_mul (-1)), toLpOU_smul_of_memLp (-1) hMv_mem, neg_one_smul, sub_eq_add_neg]
    dsimp only [projRowKernel, fBurn, fMod, rawRowKernel]
    rw [hsubU, hsubV]
    have hpair : ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mu t x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mv t x : ℂ))), (0 : ℂ)) =
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), (0 : ℂ)) -
        ((R10.toLpOU as (fun x => (Mu t x : ℂ)), R10.toLpOU as (fun x => (Mv t x : ℂ))), (0 : ℂ)) := by
      ext <;> simp
    rw [hpair, splitKernel_sub, smul_sub]
  have hf_int : IntegrableOn (projRowKernel PF ρ y s₀ s hβs
      (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)) (Icc s₀ S) :=
    (hfBurn_int.sub hmod_res.1).congr_fun (fun t ht => (hf_eq ht).symm) measurableSet_Icc
  have hfMod_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fMod t).1 := by
    filter_upwards [hne_ae] with t hne
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hf_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fBurn t - fMod t).1 := by
    filter_upwards [hfBurn_dom, hfMod_dom] with t h1 h2
    exact h1.sub h2
  have hf_Ym : AEStronglyMeasurable (fun t => Ss.augYNorm C.M (fBurn t - fMod t)) (volume.restrict (Icc s₀ S)) :=
    aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) (hfBurn_int.sub hmod_res.1).aestronglyMeasurable hf_dom
  have hY_tri : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fBurn t - fMod t) ≤ Ss.augYNorm C.M (fBurn t) + Ss.augYNorm C.M (fMod t) := by
    filter_upwards [hfBurn_dom, hfMod_dom] with t h1 h2
    set u : AugSpace as := fBurn t; set v : AugSpace as := fMod t
    have h2neg : R10.pairFormDomain Ds.ha (-v).1 := h2.neg
    have hneg : Ss.augYNorm C.M (-v) = Ss.augYNorm C.M v := by
      have hsc1 := augYNorm_smul_le_of Ss C.M (-1 : ℂ) h2
      have hsc2 := augYNorm_smul_le_of Ss C.M (-1 : ℂ) h2neg
      simp only [neg_one_smul, norm_neg, norm_one, one_mul, neg_neg] at hsc1 hsc2
      exact le_antisymm hsc1 hsc2
    rw [sub_eq_add_neg]; exact (augYNorm_add_le Ss C.M h1 h2neg).trans_eq (by rw [hneg])
  have hf_Yint_sub : IntegrableOn (fun t => Ss.augYNorm C.M (fBurn t - fMod t)) (Icc s₀ S) :=
    (hfBurn_Yint.add hmod_res.2.1).mono' hf_Ym (hY_tri.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hf_Xint_sub : IntegrableOn (fun t => ‖(fBurn t - fMod t).1‖) (Icc s₀ S) :=
    (hfBurn_Xint.add hmod_res.2.2.1).mono' (continuous_fst.comp_aestronglyMeasurable (hfBurn_int.sub hmod_res.1).aestronglyMeasurable).norm
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le (fBurn t).1 (fMod t).1)
  -- Final `thetaCore` comparison at `s`
  have hexp_s : Real.exp (c_m * as) ≤ NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2 := by
    have h1 := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
    have h2 := (hrpPh (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
      have hsq : (y.β s) ^ (2 - 2 * pExp ρ) = ((y.β s) ^ (1 - pExp ρ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hβs0]; congr 1; ring
      have h1' : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
        have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
        rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
      rw [hsq, ← mul_pow]; exact pow_le_pow_left₀ (Real.rpow_nonneg hβs0.le _) h1' 2
    have hexp : Real.exp (c_m * as) = Real.exp ((-(1 / 2 : ℝ) / 2) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
    rw [hexp]
    have hm := mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpPh.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    linarith only [hm]
  have hΔB_tc : Δs ^ 2 + Bs⁻¹ ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have h1 : Δs + (Bs * Δs)⁻¹ ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_delta_add_B_delta_inv (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hrew : (Δs + (Bs * Δs)⁻¹) * Δs = Δs ^ 2 + Bs⁻¹ := by field_simp [hBs0.ne', hΔs0.ne']
    rw [← hrew]; exact mul_le_mul_of_nonneg_right h1 hΔs0.le
  have hΔ_tc : Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfr1 := (frakC_bounds tp has0.le).1
  have hNfin_eq : Nfin.eval as = Nap0.eval as + Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hPnh_le1 : Ps ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  refine ⟨hf_int,
    hf_Yint_sub.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hf_eq ht).symm) measurableSet_Icc,
    hf_Xint_sub.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hf_eq ht).symm) measurableSet_Icc, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hf_eq ht)]
    have h1 := (integral_mono_ae hf_Yint_sub (hfBurn_Yint.add hmod_res.2.1) hY_tri).trans_eq (integral_add hfBurn_Yint hmod_res.2.1)
    have h1' : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fBurn t - fMod t)) ≤
        Nap0.eval as * (Δs ^ 2 + Bs⁻¹) + Nout_m.eval as * Real.exp (c_m * as) / Ps :=
      h1.trans (add_le_add hburn_IY hmod_res.2.2.2.1)
    have h2 : Nout_m.eval as * Real.exp (c_m * as) / Ps ≤
        (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * (thetaCore ν ρ M₀ H' (y.state s) * Δs) := by
      have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout_m.eval_nonneg has0.le)) hPs0.le
      have hPdiv : Ps ^ (-(1 / 2 : ℝ)) / Ps ≤ 1 := (div_le_self (Real.rpow_nonneg hPs0.le _) hPs1).trans hPnh_le1
      have hB : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) / Ps ≤
          (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * Δs ^ 2 := by
        have hrew : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) / Ps =
            (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) * (Ps ^ (-(1 / 2 : ℝ)) / Ps) := by ring
        rw [hrew]
        exact mul_le_of_le_one_right (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity) hPdiv
      have hC : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      exact hA.trans (hB.trans (mul_le_mul_of_nonneg_left hC (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)))
    have h3 : Nap0.eval as * (Δs ^ 2 + Bs⁻¹) ≤ Nap0.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) :=
      mul_le_mul_of_nonneg_left hΔB_tc (Nap0.eval_nonneg has0.le)
    have h4 : Nfin.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) hfr1
      linarith only [this]
    refine h1'.trans ?_
    rw [hNfin_eq] at h4
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [h2, h3, h4]
  · rw [setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hf_eq ht)]
    have h1 := (integral_mono_ae hf_Xint_sub (hfBurn_Xint.add hmod_res.2.2.1)
      (ae_of_all _ fun t => norm_sub_le (fBurn t).1 (fMod t).1)).trans_eq (integral_add hfBurn_Xint hmod_res.2.2.1)
    have h1' : (∫ t in Icc s₀ S, ‖(fBurn t - fMod t).1‖) ≤
        Nap0.eval as * (Δs ^ 2 + Bs⁻¹) + Nout_m.eval as * Real.exp (c_m * as) :=
      h1.trans (add_le_add hburn_IX hmod_res.2.2.2.2.1)
    have h2 : Nout_m.eval as * Real.exp (c_m * as) ≤
        (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * (thetaCore ν ρ M₀ H' (y.state s) * Δs) := by
      have hA := mul_le_mul_of_nonneg_left hexp_s (Nout_m.eval_nonneg has0.le)
      have hB : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) ≤
          (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * Δs ^ 2 := by
        have hrew : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) =
            (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) * Ps ^ (-(1 / 2 : ℝ)) := by ring
        rw [hrew]
        exact mul_le_of_le_one_right (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity) hPnh_le1
      have hC : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      exact hA.trans (hB.trans (mul_le_mul_of_nonneg_left hC (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)))
    have h3 : Nap0.eval as * (Δs ^ 2 + Bs⁻¹) ≤ Nap0.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) :=
      mul_le_mul_of_nonneg_left hΔB_tc (Nap0.eval_nonneg has0.le)
    have h4 : Nfin.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hPfr : 1 ≤ tp.frakC as * Ps := by nlinarith only [hfr1, hPs1]
      have := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) hPfr
      linarith only [this]
    refine h1'.trans ?_
    rw [hNfin_eq] at h4
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [h2, h3, h4]

set_option maxHeartbeats 1200000 in
/-- **Row A2b (`Q_t(annDiff_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
with ZERO shift in `H'` via `Ps⁻¹ ≤ (M₀.coeff 0)⁻¹ * Δs`! -/
theorem interior_row_A2b {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => annDiffU ν ρ χ F T (y.state t) x)
            (fun t x => annDiffV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βann, _, hann⟩ := annDiff_prep_and_env PF.hν1 PF.hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap hH'
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpH, βrpH, _, hrpH⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-H')
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng NrpH
    ((-H') / 2) 0 1 0 le_rfl one_pos
  let Nfin : PosPoly := (Nout.mul NrpH).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  set βstar : ℝ := max (max (max βann βreg) (max βsc βrpH)) (max (max βF βpr) 16)
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_annU := hreg_all.hm_annU
  have hm_annV := hreg_all.hm_annV
  have hann_all := hann F₀ T₀ F T τmax y s₀ S hctx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hH2
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then annDiffU ν ρ χ F T (y.state t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then annDiffV ν ρ χ F T (y.state t) x else 0
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 0 := fun t ht => by
    have h1 := hann_all t ht
    have h2 := (hrpH (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
    have hGu_eq : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left ht]
    have hGv_eq : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left ht]
    rw [hGu_eq, hGv_eq]
    exact ⟨h1.1.trans h2, fun x hx => by rw [Real.rpow_zero, pow_zero, mul_one, mul_one]; exact (h1.2 x hx).trans h2⟩
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hm_annU hm_annV hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hPH_tc : Ps ^ (-H') ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_H' (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hrp_s := (hrpH (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
  have hNfin_eq : Nfin.eval as = Nout.eval as * NrpH.eval as * (M₀.coeff 0)⁻¹ := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => annDiffU ν ρ χ F T (y.state t) x) (fun t x => annDiffV ν ρ χ F T (y.state t) x)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left ht]
      have h2 : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left ht]
      simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)) hPs0.le
    simp only [div_eq_mul_inv] at h1 ⊢
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) * Ps⁻¹ at h1
    have h2 := mul_le_mul_of_nonneg_left hsc_s.1 (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H')))
    change Nout.eval as * NrpH.eval as * Ps ^ (-H') * Ps⁻¹ ≤ Nout.eval as * NrpH.eval as * Ps ^ (-H') * ((M₀.coeff 0)⁻¹ * Δs) at h2
    have h3 : Nfin.eval as * (Ps ^ (-H') * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc hΔs0.le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) at h1
    have h1P : (1 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps * Δs := by
      have := mul_le_mul_of_nonneg_left hsc_s.1 hPs0.le
      rw [mul_inv_cancel₀ hPs0.ne'] at this; linarith only [this]
    have h2 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H'))) h1P
    have h3 : Nfin.eval as * (Ps ^ (-H') * Ps * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc (mul_pos hPs0 hΔs0).le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]

set_option maxHeartbeats 1200000 in
/-- **Row A3 (`Q_t(e_t * (F_0 - Ṡ))`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `fimiv7_P32_profiles_proved` + `β^(-p) ≤ C_e * e` (using `(e + μ) * √P / Δ` in `thetaCore`)! -/
theorem interior_row_A3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
            (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpBp, βrpBp, _, hrpBp⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A3 : ℝ := 3 / 4 - pExp ρ / 2
  let N_in : PosPoly := (PosPoly.const 2 two_pos).mul ((Ng.mul Nprof).mul (NrpP32.mul NrpBp))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A3 (1 / 2) 1 2 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const C_e hCe_pos).mul (Nout.mul (NrpP32.mul NrpBp))
  set βstar : ℝ := max (max (max βp32 βreg) (max βsc βrpP32)) (max (max βrpBp βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_F0U := hreg_all.hm_F0U
  have hm_SdotU := hreg_all.hm_SdotU
  have hm_SdotV := hreg_all.hm_SdotV
  have hm_e := hreg_all.hm_e
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        ((if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0) - (if p.1 ∈ Icc s₀ S then refSdotU ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, sub_self, mul_zero]
    rw [heq]; exact (hm_e.comp measurable_fst).mul (hm_F0U.sub hm_SdotU)
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        (if p.1 ∈ Icc s₀ S then refSdotV ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hm_e.comp measurable_fst).mul hm_SdotV).neg
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A3 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hp_t := hp32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) 0 (by norm_num)
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hpow_exp : Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ) ≤ NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpBp (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp ((-pExp ρ / 2) * at') = Real.exp (c_A3 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = 2 * (Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at')) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hP32_pos : 0 < Pt ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPt0 _
    have hF0_m : Measurable (refF0U ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_F0U.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hSu_m : Measurable (refSdotU ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_SdotU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hSv_m : Measurable (refSdotV ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_SdotV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hfin_F0 : IsPrepFinite Pt C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, add_zero, abs_div, abs_of_pos hP32_pos, div_le_iff₀ hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by
            rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by linarith only [h1, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          rw [← hP2] at hle; linarith only [hle]
    have hfin_S : IsPrepFinite Pt C.Jsp C.Kin (fun x => -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) (fun x => -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_neg, abs_neg, abs_div, abs_div, abs_of_pos hP32_pos, ← add_div, div_le_iff₀ hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [h1, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          rw [← hP2] at hle; linarith only [hle]
    have hmem_F0 : MemLp (fun x => ((refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hF0_m.div_const _) fun x hx => by
        rw [abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hmem_Su : MemLp (fun x => ((-(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hSu_m.div_const _).neg fun x hx => by
        rw [abs_neg, abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hmem_Sv : MemLp (fun x => ((-(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hSv_m.div_const _).neg fun x hx => by
        rw [abs_neg, abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hfin_diff : IsPrepFinite Pt C.Jsp C.Kin
        (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
        (fun x => 0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          have htri := abs_add_le (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (-(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
          rw [abs_neg, abs_div, abs_div, abs_of_pos hP32_pos] at htri
          rw [zero_add, abs_neg, abs_div, abs_of_pos hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : (|refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) / Pt ^ (3 / 2 : ℝ) ≤
              Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
            rw [div_le_iff₀ hP32_pos]
            have hle' : |refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
              linarith only [h1, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
            rw [← hP2] at hle'; linarith only [hle']
          have hrew : |refF0U ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) + |refSdotU ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) + |refSdotV ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) =
              (|refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) / Pt ^ (3 / 2 : ℝ) := by ring
          linarith only [htri, hrew, hle]
    have hprep_diff : prepFnNorm at' Pt C.H C.Jsp C.Kin
        (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
        (fun x => 0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) ≤ 2 * Nprof.eval at' := by
      have hmem_zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure at') := by
        convert (MeasureTheory.MemLp.zero (p := 2) (μ := ouMeasure at') : MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure at')) using 1
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_F0 hmem_zero hmem_Su hmem_Sv hfin_F0 hfin_S
      rw [prepFnNorm_neg_eq] at hadd
      have hnn := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn (fun _ => 0)
        (fun x => (profW ν (y.β t) x - (calW (y.β t) + 2 * 0)) / Pt ^ (3 / 2 : ℝ))
      linarith only [hadd, hp_t.1, hnn]
    set sc := (y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ)
    have hGu_eq : Gu t = fun x => sc * (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']; ring
    have hGv_eq : Gv t = fun x => sc * (0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']; ring
    have hsc_bd : |sc| ≤ Ng.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') := by
      dsimp only [sc]; rw [abs_of_nonneg (mul_nonneg he_nn hP32_pos.le)]
      have h1 := mul_le_mul_of_nonneg_right he_hi hP32_pos.le
      have h2 := mul_le_mul_of_nonneg_left hpow_exp (Ng.eval_nonneg hat0.le)
      linarith only [h1, h2]
    constructor
    · rw [hGu_eq, hGv_eq]
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_diff).trans
        (mul_le_mul hsc_bd hprep_diff (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := Ng.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity))
      rw [hNin_eq]; linarith only [hsm]
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, abs_neg, abs_mul, abs_of_nonneg he_nn, ← mul_add]
      have htri := abs_sub (refF0U ν (y.β t) x) (refSdotU ν (y.β t) x)
      have hle : |refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hPt0]; norm_num
      have h1 : (y.state t).speedE ν ρ * (|refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) ≤
          (y.state t).speedE ν ρ * (Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [htri, hle]) he_nn
      have h2 := mul_le_mul_of_nonneg_right he_hi (show 0 ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 by have := Nprof.eval_nonneg hat0.le; positivity)
      rw [hP2] at h1 h2
      have hrew2 : Ng.eval at' * (y.β t) ^ (-pExp ρ) * (Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) =
          (Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; positivity)
      have hnn : 0 ≤ Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
        have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity
      have hrew3 : (Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at')) =
          Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by ring
      rw [hrew3] at h3
      rw [hNin_eq]; linarith only [h1, h2, h3, hnn]
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hesq_tc : (y.state s).speedE ν ρ * √Ps / Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_sqrtP_div_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A3 * as) ≤ C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs := by
    have h1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpBp (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hbp_e := hsc_s.2.2.2.2.2.2.2.1
    have hexp : Real.exp (c_A3 * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
    rw [hexp]
    have hm := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hbp_e (NrpBp.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    refine hm.trans_eq ?_
    have hP32 : Ps ^ (3 / 2 : ℝ) = √Ps * Ps := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPs0.ne']; norm_num
    rw [hP32]; field_simp [hΔs0.ne']; ring
  have hNfin_eq : Nfin.eval as = C_e * (Nout.eval as * NrpP32.eval as * NrpBp.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
        (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))) (Icc s₀ S) := fun t ht => by
    unfold projRowKernel
    have h1 : Gu t = fun x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) := by funext x; simp only [Gu, ite_eq_left ht]
    have h2 : Gv t = fun x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) := by funext x; simp only [Gv, ite_eq_left ht]
    simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

set_option maxHeartbeats 1200000 in
/-- **Row A4 (`Q_t(-(μ_t * V_{u,t}), 0)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `fimiv7_P32_of` + `exp_a_comparable_beta_P_mu` (using `μ * √P` in `thetaCore`)! -/
theorem interior_row_A4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hchi_hot : Need.centralspacev4_hot PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x))
            (fun _ _ => 0)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, _, hβ0_min, _, hp32_q⟩ := fimiv7_P32_of PF ρ C χ hraw hcols hchi_hot hχ
  obtain ⟨N32, β32, hβ32_0, hp32⟩ := hp32_q M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A4 : ℝ := -(1 / (2 * ν)) + 3 / 4 + (1 - pExp ρ) / 2
  let N_tp : PosPoly := ((PosPoly.const 1 one_pos).add tp.Qstar).add tp.K
  let N_in : PosPoly := (PosPoly.const 4 (by norm_num)).mul
    (((posOneAdd.pow 2).mul (N32.mul N_tp)).mul (M₀.mul (NrpP32.mul NrpΔ)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A4 (1 / 2) 1 2 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const (4 * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout.mul (NrpP32.mul NrpΔ))
  set βstar : ℝ := max (max (max β32 βreg) (max βexp βrpP32)) (max (max βrpΔ βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := (hβ0_min.trans hβ32_0).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_Vu := hreg_all.hm_Vu
  have hm_μ := hreg_all.hm_μ
  have hp32_all := hp32 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) else 0
  let Gv : ℝ → ℝ → ℝ := fun _ _ => 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).mu ν else 0) *
        (if p.1 ∈ Icc s₀ S then (y.state p.1).cutVu ν ρ χ F p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hm_μ.comp measurable_fst).mul hm_Vu).neg
  have hGv_m : Measurable (Function.uncurry Gv) := measurable_const
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A4 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hp_t := hp32_all t ht hβt
    simp only [state_a_eq, state_P_eq] at hp_t
    have hex_t := hexp_cmp (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hμ0 : 0 ≤ (y.state t).mu ν := hFt.2.2.2.2.2.2.2.1.le
    have hpow_exp : (y.state t).mu ν * (Pt ^ (3 / 2 : ℝ) * Δt) ≤
        4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpΔ (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hμ_le : (y.state t).mu ν ≤ 4 * (1 + at') ^ 2 * Real.exp (-(at' / (2 * ν))) :=
        hex_t.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hat0.le (by linarith) 2) (by norm_num)) (Real.exp_pos _).le)
      have hPΔ : Pt ^ (3 / 2 : ℝ) * Δt ≤ M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') *
          (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) := by
        unfold Δt deltaScale
        have hm := mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)
        have hm2 := mul_le_mul_of_nonneg_left hm (M₀.eval_nonneg hat0.le)
        linarith only [hm2, show Pt ^ (3 / 2 : ℝ) * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) = M₀.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (1 - pExp ρ)) by ring,
          show M₀.eval at' * (NrpP32.eval at' * Real.exp ((3 / 2 / 2 : ℝ) * at') * (NrpΔ.eval at' * Real.exp (((1 - pExp ρ) / 2) * at'))) =
            M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) by ring]
      have hexp : Real.exp (-(at' / (2 * ν))) * (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) = Real.exp (c_A4 * at') := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_A4]; ring
      exact (mul_le_mul hμ_le hPΔ (by positivity) (by positivity)).trans_eq (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = 4 * ((1 + at') ^ 2 * (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at'))) *
        (M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at')) := by
      dsimp only [N_in, N_tp]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]; ring
    set sc0 := Pt ^ (3 / 2 : ℝ) * Δt
    have hsc0_pos : 0 < sc0 := mul_pos (Real.rpow_pos_of_pos hPt0 _) hΔt0
    have hfin_Vu : IsPrepFinite Pt C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) :=
      isPrepFinite_of_poly_bound (M := N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
        (by have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, add_zero, abs_div, abs_of_pos hsc0_pos, div_le_iff₀ hsc0_pos]
          have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg ((y.state t).cutVv ν ρ χ T x), abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
              abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          refine h1.trans_eq ?_; dsimp only [sc0]; rw [← hP2]; ring
    have hprep_Vu : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) ≤
        N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') := by
      have hnn1 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun x => (y.state t).cutVv ν ρ χ T x / sc0)
      have hnn3 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).filtWu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).filtWv PF ρ χ F T hβt x / sc0)
      have hnn4 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).remRu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).remRv PF ρ χ F T hβt x / sc0)
      linarith only [hp_t.1, hnn1, hnn3, hnn4]
    constructor
    · have hGu_eq : Gu t = fun x => -((y.state t).mu ν * sc0) * ((y.state t).cutVu ν ρ χ F x / sc0) := by
        funext x; simp only [Gu, ite_eq_left ht]; field_simp [hsc0_pos.ne']
      have hGv_eq : Gv t = fun x => -((y.state t).mu ν * sc0) * (0 : ℝ) := by funext x; simp [Gv]
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |-((y.state t).mu ν * sc0)| ≤
          4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at') := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hμ0 hsc0_pos.le)]; exact hpow_exp
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := -((y.state t).mu ν * sc0)) hPt0.le hcut_nn hfin_Vu).trans
        (mul_le_mul hsc_bd hprep_Vu
          (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpΔ.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, abs_zero, add_zero, abs_neg, abs_mul, abs_of_nonneg hμ0]
      have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg ((y.state t).cutVv ν ρ χ T x), abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hPt0]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 hμ0
      rw [hP2] at h2
      have hrew2 : (y.state t).mu ν * (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * Δt * (1 + x) ^ 2) =
          (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * ((y.state t).mu ν * (Pt ^ (3 / 2 : ℝ) * Δt)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp
        (show 0 ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by
          have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
      exact h2.trans (h3.trans_eq (by rw [hNin_eq]; ring))
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have has1 : 1 ≤ as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hμsq_tc : (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_mu_sqrtP (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A4 * as) ≤ 4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs := by
    have hex_s := hexp_cmp (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))
    have h1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpΔ (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hμ_ge : Real.exp (-(as / (2 * ν))) ≤ 4 * (y.state s).mu ν := by
      simp only [state_mu_eq]
      have hA : (1 / 4) * Real.exp (-(as / (2 * ν))) ≤ (1 / 4) * as * Real.exp (-(as / (2 * ν))) := by
        have := le_mul_of_one_le_right (Real.exp_pos (-(as / (2 * ν)))).le has1; linarith only [this]
      linarith only [hA, hex_s.2.2.2.2.1]
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
      have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
      have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    have hexp : Real.exp (c_A4 * as) = Real.exp (-(as / (2 * ν))) * (Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - pExp ρ) / 2) * as)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_A4]; ring
    rw [hexp]
    have hm1 := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    have hm2 := mul_le_mul hμ_ge hm1 (by positivity) (by simp only [state_mu_eq]; linarith only [hFs.2.2.2.2.2.2.2.1])
    refine hm2.trans_eq ?_
    have hP32 : Ps ^ (3 / 2 : ℝ) = √Ps * Ps := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPs0.ne']; norm_num
    rw [hP32]; ring
  have hNfin_eq : Nfin.eval as = 4 * (M₀.coeff 0)⁻¹ * (Nout.eval as * NrpP32.eval as * NrpΔ.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x)) (fun _ _ => 0)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = fun x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) := by funext x; simp only [Gu, ite_eq_left ht]
      simp only [h1, Gv]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).mu ν * √Ps * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hμsq_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs) =
        Nfin.eval as * ((y.state s).mu ν * √Ps * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hμsq_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

set_option maxHeartbeats 1200000 in
/-- **Row A6 (`Q_t(0, ε_t * y_{h,t})`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `fimiv7_P32_profiles_proved` + `ε_t ≤ (Ng + 2) * β^(-p)`! -/
theorem interior_row_A6 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun _ _ => 0)
            (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpBp, βrpBp, _, hrpBp⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-pExp ρ)
  obtain ⟨βh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (sub_pos.mpr hp1) one_pos
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A6 : ℝ := 3 / 4 - pExp ρ / 2
  let N_in : PosPoly := ((Ng.add (PosPoly.const 2 two_pos)).mul Nprof).mul (NrpP32.mul NrpBp)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A6 (1 / 2) 1 2 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const C_e hCe_pos).mul (Nout.mul (NrpP32.mul NrpBp))
  set βstar : ℝ := max (max (max βp32 βreg) (max βsc βrpP32)) (max (max βrpBp βh1) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_yh := hreg_all.hm_yh
  have hm_ε := hreg_all.hm_ε
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  let Gu : ℝ → ℝ → ℝ := fun _ _ => 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then (y.state t).eps ν ρ * (y.state t).yh ν x else 0
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0) *
        (if p.1 ∈ Icc s₀ S then (y.state p.1).yh ν p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hm_ε.comp measurable_fst).mul hm_yh
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A6 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A6 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hh_le1 : |y.h t| ≤ 1 := by
      have h1 := hh1 ν hν (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
      have h2 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ Ng.eval at' * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) at h2
      linarith only [h1, h2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
    have hp_t := hp32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) (y.h t) hh_le1
    have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
    have hε_hi : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) := (hsc_all t ht).2.2.2.2.2.1
    have hpow_exp : Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ) ≤ NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A6 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpBp (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp ((-pExp ρ / 2) * at') = Real.exp (c_A6 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A6]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = (Ng.eval at' + 2) * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    have hP32_pos : 0 < Pt ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPt0 _
    have hyh_eq : (y.state t).yh ν = fun x => profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) := rfl
    have hfin_yh : IsPrepFinite Pt C.Jsp C.Kin (fun _ => 0) (fun x => (y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, zero_add, abs_div, abs_of_pos hP32_pos, div_le_iff₀ hP32_pos, hyh_eq]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          have hle : |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]
          rw [← hP2] at hle; linarith only [hle]
    have hprep_yh : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun _ => 0) (fun x => (y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) ≤ Nprof.eval at' := by
      have hnn1 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0)
      have hnn2 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn (fun x => refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun x => refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))
      rw [hyh_eq]; linarith only [hp_t.1, hnn1, hnn2]
    set sc := (y.state t).eps ν ρ * Pt ^ (3 / 2 : ℝ)
    constructor
    · have hGu_eq : Gu t = fun x => sc * (0 : ℝ) := by funext x; simp [Gu]
      have hGv_eq : Gv t = fun x => sc * ((y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |sc| ≤ (Ng.eval at' + 2) * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A6 * at') := by
        dsimp only [sc]; rw [abs_of_nonneg (mul_nonneg hε_nn hP32_pos.le)]
        have h1 := mul_le_mul_of_nonneg_right hε_hi hP32_pos.le
        have hrew1 : (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) * Pt ^ (3 / 2 : ℝ) =
            (Ng.eval at' + 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
        rw [hrew1] at h1
        have h2 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ Ng.eval at' + 2 by have := Ng.eval_nonneg hat0.le; positivity)
        exact h1.trans (h2.trans_eq (by ring))
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_yh).trans
        (mul_le_mul hsc_bd hprep_yh (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := Ng.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, abs_zero, zero_add, abs_mul, abs_of_nonneg hε_nn, hyh_eq]
      have hle : |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hPt0]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hle hε_nn
      have h2 := mul_le_mul_of_nonneg_right hε_hi (show 0 ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 by have := Nprof.eval_nonneg hat0.le; positivity)
      rw [hP2] at h1 h2
      have hrew2 : (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) * (Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) =
          ((Ng.eval at' + 2) * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ (Ng.eval at' + 2) * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; positivity)
      exact h1.trans (h2.trans (h3.trans_eq (by rw [hNin_eq]; ring)))
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 measurable_const hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hesq_tc : (y.state s).speedE ν ρ * √Ps / Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_sqrtP_div_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A6 * as) ≤ C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs := by
    have h1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpBp (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hbp_e := (hsc_all s hs).2.2.2.2.2.2.2.1
    have hexp : Real.exp (c_A6 * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A6]; ring
    rw [hexp]
    have hm := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hbp_e (NrpBp.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    refine hm.trans_eq ?_
    have hP32 : Ps ^ (3 / 2 : ℝ) = √Ps * Ps := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPs0.ne']; norm_num
    rw [hP32]; field_simp [hΔs0.ne']; ring
  have hNfin_eq : Nfin.eval as = C_e * (Nout.eval as * NrpP32.eval as * NrpBp.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun _ _ => 0) (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have h2 : Gv t = fun x => (y.state t).eps ν ρ * (y.state t).yh ν x := by funext x; simp only [Gv, ite_eq_left ht]
      simp only [Gu, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

set_option maxHeartbeats 1200000 in
/-- **Row A7 (`Q_t(b_t * e_t * Ḟ_{a,t})`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `Need.interior_parts34` part (1) + `(H1)` (using `e * P` in `thetaCore`)! -/
theorem interior_row_A7 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
            (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, hβ34_min, _, h34_g, _, _, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A7 : ℝ := 3 / 2 - pExp ρ
  let N_in : PosPoly := ((Ng.mul Ng).mul (M₀.mul N34)).mul (NrpP2.mul NrpB)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A7 0 1 2 le_rfl one_pos
  let Nfin : PosPoly := (PosPoly.const (C_e * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout.mul (NrpP2.mul NrpB))
  set βstar : ℝ := max (max (max β34 βreg) (max βsc βrpP2)) (max (max βrpB βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := hβ34_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_FaDotU := hreg_all.hm_FaDotU
  have hm_FaDotV := hreg_all.hm_FaDotV
  have hm_b := hreg_all.hm_b
  have hm_e := hreg_all.hm_e
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) *
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero]
    rw [heq]; exact (((hm_b.comp measurable_fst).mul (hm_e.comp measurable_fst)).mul hm_FaDotU)
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) *
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (((hm_b.comp measurable_fst).mul (hm_e.comp measurable_fst)).mul hm_FaDotV)
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A7 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A7 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hg_t := h34_g (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hb_hi : |(y.state t).b| ≤ Ng.eval at' * deltaScale M₀ ρ at' (y.β t) := by
      have h1 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ Ng.eval at' * deltaScale M₀ ρ at' (y.β t) at h1
      linarith only [h1, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hpow_exp : Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ) ≤ NrpP2.eval at' * NrpB.eval at' * Real.exp (c_A7 * at') := by
      have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast] at h1
      have h2 := (hrpB (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_A7 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A7]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hbe_bd : |(y.state t).b * (y.state t).speedE ν ρ * Pt ^ 2| ≤
        (Ng.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * Real.exp (c_A7 * at') := by
      rw [abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_pos (sq_pos_of_pos hPt0)]
      have hΔ_nn : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hb_hi he_hi he_nn (mul_nonneg (Ng.eval_nonneg hat0.le) hΔ_nn)) (sq_nonneg Pt)
      have hrew : Ng.eval at' * deltaScale M₀ ρ at' (y.β t) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2 =
          (Ng.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ)) := by
        unfold deltaScale
        have hp : (y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by
          rw [← Real.rpow_add hβt0]; congr 1; ring
        rw [← hp]; ring
      rw [hrew] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow_exp (by have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
    have hNin_eq : N_in.eval at' = (Ng.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * N34.eval at' := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul]; ring
    have hfin_Fd : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaDotU ν (y.β t) x / Pt ^ 2) (fun x => refFaDotV ν (y.β t) x / Pt ^ 2) :=
      isPrepFinite_of_poly_bound (M := N34.eval at') (k := 2) (N34.eval_nonneg hat0.le)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, div_le_iff₀ (sq_pos_of_pos hPt0)]
          exact (hg_t.2.2 x hx).trans_eq (by ring)
    set sc := (y.state t).b * (y.state t).speedE ν ρ * Pt ^ 2
    constructor
    · have hGu_eq : Gu t = fun x => sc * (refFaDotU ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      have hGv_eq : Gv t = fun x => sc * (refFaDotV ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      rw [hGu_eq, hGv_eq]
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_Fd).trans
        (mul_le_mul hbe_bd hg_t.2.1 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, Real.rpow_zero, mul_one, abs_mul, ← mul_add]
      have h1 := mul_le_mul_of_nonneg_left (hg_t.2.2 x hx) (mul_nonneg (abs_nonneg (y.state t).b) (abs_nonneg ((y.state t).speedE ν ρ)))
      have hrew : |(y.state t).b| * |(y.state t).speedE ν ρ| * (N34.eval at' * Pt ^ 2 * (1 + x) ^ 2) =
          |sc| * (N34.eval at' * (1 + x) ^ 2) := by dsimp only [sc]; rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hPt0)]; ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right hbe_bd (show 0 ≤ N34.eval at' * (1 + x) ^ 2 by have := N34.eval_nonneg hat0.le; positivity)
      exact h1.trans (h2.trans_eq (by rw [hNin_eq]; ring))
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have heP_tc : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A7 * as) ≤ C_e * (M₀.coeff 0)⁻¹ * NrpP2.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
    have h1 := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast] at h1
    have h2 := (hrpB (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
      have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
      have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    have hβ12p : (y.β s) ^ (1 - 2 * pExp ρ) ≤ C_e * (M₀.coeff 0)⁻¹ * (y.state s).speedE ν ρ * Δs := by
      have hsp : (y.β s) ^ (1 - 2 * pExp ρ) = (y.β s) ^ (1 - pExp ρ) * (y.β s) ^ (-pExp ρ) := by
        rw [← Real.rpow_add hβs0]; congr 1; ring
      rw [hsp]
      exact (mul_le_mul hβΔ hsc_s.2.2.2.2.2.2.2.1 (Real.rpow_nonneg hβs0.le _) (by have := M₀.pos_zero; positivity)).trans_eq (by ring)
    have hexp : Real.exp (c_A7 * as) = Real.exp ((2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A7]; ring
    rw [hexp]
    have hm := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hβ12p (NrpB.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP2.eval_nonneg has0.le) (sq_nonneg Ps))
    linarith only [hm, show NrpP2.eval as * Ps ^ 2 * (NrpB.eval as * (C_e * (M₀.coeff 0)⁻¹ * (y.state s).speedE ν ρ * Δs)) =
      C_e * (M₀.coeff 0)⁻¹ * NrpP2.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs by ring]
  have hNfin_eq : Nfin.eval as = C_e * (M₀.coeff 0)⁻¹ * (Nout.eval as * NrpP2.eval as * NrpB.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
        (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)) (Icc s₀ S) := fun t ht => by
    unfold projRowKernel
    have h1 : Gu t = fun x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x := by funext x; simp only [Gu, ite_eq_left ht]
    have h2 : Gv t = fun x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x := by funext x; simp only [Gv, ite_eq_left ht]
    simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (C_e * (M₀.coeff 0)⁻¹ * NrpP2.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).speedE ν ρ * Ps * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right heP_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (C_e * (M₀.coeff 0)⁻¹ * NrpP2.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs) =
        Nfin.eval as * ((y.state s).speedE ν ρ * Ps * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right heP_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

/-- Doubling bound on a positive polynomial: for `1 ≤ a`, `P.eval (a + 1) ≤ 2 ^ P.deg * P.eval a`. -/
lemma posPoly_eval_add_one_le (P : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    P.eval (a + 1) ≤ (2 : ℝ) ^ P.deg * P.eval a := by
  unfold PosPoly.eval
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (a + 1) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith only [ha]) (by linarith only [ha]) k
  rw [mul_pow] at h1
  have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ P.deg := pow_le_pow_right₀ one_le_two hk_le
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith only [ha]) k)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (P.nonneg k)
  linarith only [h4]

set_option maxHeartbeats 1600000 in
/-- **Row A8 (`Q_t(b_t * (2 h_s - ε_t) * F_{a,t})`)**: `nearSet` via `fimiv7_Farow_of` + frozen
`Q_s F_{a,s}`, `farSet` via `prepared_row_with_proj_bound` (`c = 1, J' = 6`). -/
theorem interior_row_A8 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hnear_prep : filteredprepv6_nearby_statement' ν C)
    (hC1 : Need.mode_classical_C1 PF)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
            (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, Nb, _, Nς, hphase⟩ := fimiv7_phase_of PF ρ C χ hpinned hcols hraw hcompat hC1 hcr hχ
  obtain ⟨_, βph, _, hβph_min, hph⟩ := hphase M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨σFa, βFa0, hσFa_pos, hβFa0_min, _, hFa_q, hFa_near_q⟩ :=
    fimiv7_Farow_of PF ρ C hcols hnear_prep hEig hOp hFaRows hFaDiff
  obtain ⟨NFa0, hFa0⟩ := hFa_q 0
  obtain ⟨NFaN, βFa1, hβFa1_ge, hFaN⟩ := hFa_near_q M₀ Ng
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, _, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, σimp, β34, Nimp, hσi_pos, _, _, h34_g, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng one_pos
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Coefficient bound `|b_t * (2 h_t' - ε_t)| ≤ N_γ(at') * Δt ^ 2`
  let Nfrak : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar))
  let Nh_core : PosPoly := ((PosPoly.const 2 two_pos).mul Nς).mul ((((PosPoly.const 1 one_pos).add Nb).add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))))) |>.add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero)))
  let Nγ : PosPoly := (Ng.mul Nh_core).mul Nfrak
  -- Global prepared + envelope bound for `farSet`: `prepFnNorm(γ * Fa) ≤ N_far(at') * exp (1 * at')`
  let N_far : PosPoly := (Nγ.mul (N34.add Ncol)).mul NrpP2
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_far
    1 0 6 1 le_rfl (by norm_num)
  -- Near-set effective bound `γstar = Nγ_near(as) * Δs ^ 2`
  set CΔ : ℝ := Real.exp (|1 - pExp ρ| / 2) * (M₀.coeff 0)⁻¹
  have hCΔ_pos : 0 < CΔ := by have := M₀.pos_zero; positivity
  let NΔ_near : PosPoly := ((PosPoly.const (CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg)) (by positivity)).mul (M₀.mul (NrpΔ.mul NrpΔ)))
  let Nγ_near : PosPoly := ((PosPoly.const (8 * (2 : ℝ) ^ Nγ.deg) (by positivity)).mul Nγ).mul (NΔ_near.mul NΔ_near)
  -- Combined final polynomial `Nfin`
  let Nnear_tot : PosPoly := Nγ_near.mul (NFaN.add (NFa0.add ((PosPoly.const 2 two_pos).mul (Nfa.mul (Nimp 0)))))
  let Nfar_tot : PosPoly := (Nout.mul NrpP2).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  let Nfin : PosPoly := Nnear_tot.add Nfar_tot
  set βstar : ℝ := max (max (max (max βph βFa1) (max βcol βfa)) (max (max β34 βreg) (max βsc βJ)))
    (max (max (max βrpP2 βrpΔ) (max βF βC)) (max βpr 16))
  have hβstar_min : βmin ≤ βstar :=
    hβph_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hm_FaU := hreg_all.hm_FaU
  have hm_FaV := hreg_all.hm_FaV
  have hm_h' := hreg_all.hm_h'
  have hm_b := hreg_all.hm_b
  have hm_ε := hreg_all.hm_ε
  have hph_all := (hph F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hβ_min hH1 hH2 hH3 hTube).2
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 s hs
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has0 : 0 < as := by linarith only [has50]
  have has1 : 1 ≤ as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  -- Scalar coefficient `γraw t = b_t * (2 h_t' - ε_t)` satisfies `|γraw t| ≤ Nγ(at') * Δt ^ 2`
  let γraw : ℝ → ℝ := fun t => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ)
  have hγraw_bd : ∀ t ∈ Icc s₀ S, |γraw t| ≤ Nγ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hph_t := hph_all t ht hβt
    have hsc_t := hsc_all t ht
    have hb_bd : |(y.state t).b| ≤ Ng.eval at' * Δt := by
      have h1 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ Ng.eval at' * Δt at h1
      linarith only [h1, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
    have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
    have hε_Δ : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt :=
      hsc_t.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsc_t.2.1 (by have := Ng.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
    have hh'_bd : |derivWithin y.h (Icc s₀ S) t| ≤ Nς.eval at' *
        ((tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') * Δt + (y.state t).eps ν ρ) :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hph_t.2.2.2
    have hCD := tp.CD.eval_nonneg hat0.le; have hCZ := tp.CZ.eval_nonneg hat0.le
    have hK := tp.K.eval_nonneg hat0.le; have hQ := tp.Qstar.eval_nonneg hat0.le
    have hNb := Nb.eval_nonneg hat0.le; have hNς := Nς.eval_nonneg hat0.le
    have hNf_eq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
      dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
    have h1_Nf : 1 ≤ Nfrak.eval at' := by rw [hNf_eq]; linarith only [hCD, hCZ, hK, hQ]
    have hNh_eq : Nh_core.eval at' = 2 * Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) +
        (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := by
      dsimp only [Nh_core]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h2h_ε : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ Nh_core.eval at' * Nfrak.eval at' * Δt := by
      have htri : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * |derivWithin y.h (Icc s₀ S) t| + (y.state t).eps ν ρ := by
        have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
        conv_rhs at this => rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hε_nn]
        exact this
      have hcore : tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at' +
          (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ ≤ (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' := by
        rw [hNf_eq]
        have h1' : 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := by have := Ng.eval_nonneg hat0.le; have := M₀.pos_zero; positivity
        nlinarith only [hNb, hCD, hCZ, hK, hQ, h1']
      have h1' : 2 * |derivWithin y.h (Icc s₀ S) t| ≤ 2 * Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' * Δt := by
        have hε' := mul_le_mul_of_nonneg_left hε_Δ (show 0 ≤ 2 * Nς.eval at' by positivity)
        have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcore hΔt0.le) (show 0 ≤ 2 * Nς.eval at' by positivity)
        linarith only [hh'_bd, hε', hA]
      have h2' : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Nfrak.eval at' * Δt := by
        have hA := le_mul_of_one_le_right (show 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt by have := Ng.eval_nonneg hat0.le; have := M₀.pos_zero; positivity) h1_Nf
        linarith only [hε_Δ, hA]
      rw [hNh_eq]; linarith only [htri, h1', h2']
    dsimp only [γraw]; rw [abs_mul]
    have hmul := mul_le_mul hb_bd h2h_ε (abs_nonneg _) (mul_nonneg (Ng.eval_nonneg hat0.le) hΔt0.le)
    have hNγ_eq : Nγ.eval at' = Ng.eval at' * Nh_core.eval at' * Nfrak.eval at' := by dsimp only [Nγ]; simp [PosPoly.eval_mul]
    rw [hNγ_eq]; linarith only [hmul]
  -- 1. Global integrability + `farSet` bound via `prepared_row_with_proj_bound` (`c = 1, J' = 6`)
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then γraw t * refFaU ν (y.β t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then γraw t * refFaV ν (y.β t) x else 0
  have hγ_m : Measurable (fun t => if t ∈ Icc s₀ S then γraw t else 0) := by
    have heq : (fun t => if t ∈ Icc s₀ S then γraw t else 0) = fun t =>
        (if t ∈ Icc s₀ S then (y.state t).b else 0) *
          (2 * (if t ∈ Icc s₀ S then derivWithin y.h (Icc s₀ S) t else 0) - (if t ∈ Icc s₀ S then (y.state t).eps ν ρ else 0)) := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [γraw, ite_eq_left ht]
      · simp only [γraw, ite_eq_right ht, mul_zero, sub_self]
    rw [heq]; exact hm_b.mul ((measurable_const.mul hm_h').sub hm_ε)
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => (if p.1 ∈ Icc s₀ S then γraw p.1 else 0) *
        (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hγ_m.comp measurable_fst).mul hm_FaU
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => (if p.1 ∈ Icc s₀ S then γraw p.1 else 0) *
        (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hγ_m.comp measurable_fst).mul hm_FaV
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_far.eval at' * Real.exp (1 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_far.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 1 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hΔ1 : deltaScale M₀ ρ at' (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
    have hγ1 : |γraw t| ≤ Nγ.eval at' := (hγraw_bd t ht).trans
      (mul_le_of_le_one_right (Nγ.eval_nonneg hat0.le) (by nlinarith only [hΔ0, hΔ1]))
    have hP2_exp : Pt ^ 2 ≤ NrpP2.eval at' * Real.exp (1 * at') := by
      have h1 := (hrpP2 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      change Pt ^ (2 : ℝ) ≤ NrpP2.eval at' * Real.exp (2 / 2 * at') at h1
      simpa only [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] using h1
    have hg_t := h34_g (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    have hcol_t := (hcol (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1
    change ∀ x ≥ 0, |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval at' * Pt * (1 + x) at hcol_t
    have hfin_Fa : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaU ν (y.β t) x / Pt ^ 2) (fun x => refFaV ν (y.β t) x / Pt ^ 2) :=
      isPrepFinite_of_poly_bound (M := Ncol.eval at') (k := 1) (Ncol.eval_nonneg hat0.le)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, div_le_iff₀ (sq_pos_of_pos hPt0), pow_one]
          have h1 := hcol_t x hx
          have hP_le : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (Ncol.eval_nonneg hat0.le)) (show 0 ≤ 1 + x by linarith only [hx])
          linarith only [h1, h2]
    have hNf_eval : N_far.eval at' = Nγ.eval at' * (N34.eval at' + Ncol.eval at') * NrpP2.eval at' := by
      dsimp only [N_far]; simp only [PosPoly.eval_mul, PosPoly.eval_add]
    constructor
    · set sc := γraw t * Pt ^ 2
      have hGu_eq : Gu t = fun x => sc * (refFaU ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      have hGv_eq : Gv t = fun x => sc * (refFaV ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |sc| ≤ Nγ.eval at' * NrpP2.eval at' * Real.exp (1 * at') := by
        dsimp only [sc]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hPt0)]
        exact (mul_le_mul hγ1 hP2_exp (sq_nonneg Pt) (Nγ.eval_nonneg hat0.le)).trans_eq (by ring)
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_Fa).trans
        (mul_le_mul hsc_bd hg_t.1 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := Nγ.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; positivity))
      rw [hNf_eval]
      have hnn := mul_nonneg (mul_nonneg (Nγ.eval_nonneg hat0.le) (Ncol.eval_nonneg hat0.le))
        (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos (1 * at')).le)
      linarith only [hsm, hnn]
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, Real.rpow_zero, mul_one, pow_one, abs_mul, ← mul_add]
      have h1 := mul_le_mul hγ1 (hcol_t x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Nγ.eval_nonneg hat0.le)
      have hP_le : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
      have h2 : Nγ.eval at' * (Ncol.eval at' * Pt * (1 + x)) ≤
          Nγ.eval at' * Ncol.eval at' * (NrpP2.eval at' * Real.exp (1 * at')) * (1 + x) := by
        have hA := mul_le_mul_of_nonneg_left (hP_le.trans hP2_exp) (mul_nonneg (Nγ.eval_nonneg hat0.le) (Ncol.eval_nonneg hat0.le))
        have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1 + x by linarith only [hx])
        linarith only [hB]
      rw [hNf_eval]
      have hnn : 0 ≤ Nγ.eval at' * N34.eval at' * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) := by
        have := Nγ.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; positivity
      linarith only [h1, h2, hnn]
  have hpr_res := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  let f := projRowKernel PF ρ y s₀ s hβs
    (fun t x => γraw t * refFaU ν (y.β t) x) (fun t x => γraw t * refFaV ν (y.β t) x)
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv) f (Icc s₀ S) := fun t ht => by
    dsimp only [f]; unfold projRowKernel
    have h1 : Gu t = fun x => γraw t * refFaU ν (y.β t) x := by funext x; simp only [Gu, ite_eq_left ht]
    have h2 : Gv t = fun x => γraw t * refFaV ν (y.β t) x := by funext x; simp only [Gv, ite_eq_left ht]
    simp only [h1, h2]
  have hf_int : IntegrableOn f (Icc s₀ S) := hpr_res.1.congr_fun hcongr measurableSet_Icc
  have hf_Yint : IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) :=
    hpr_res.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc
  have hf_Xint : IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) :=
    hpr_res.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc
  -- Split `Icc s₀ S = nearSet ∪ farSet`
  set nearSet : Set ℝ := {t ∈ Icc s₀ S | |refA ν (y.β t) - as| ≤ 1}
  set farSet : Set ℝ := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
      hC (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hfar_m : MeasurableSet farSet := by
    let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : farSet = Icc s₀ S ∩ g ⁻¹' Ioi 1 := by
      ext t; simp only [farSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
  have hnear_m : MeasurableSet nearSet := by
    let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : nearSet = Icc s₀ S ∩ g ⁻¹' Iic 1 := by
      ext t; simp only [nearSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
  have hunion : Icc s₀ S = nearSet ∪ farSet := by
    ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ht; rcases le_or_gt |refA ν (y.β t) - as| 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hdisj : Disjoint nearSet farSet := Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.2
  -- 2. `farSet` bound: `∫_{farSet} (augYNorm + ‖·.1‖) ≤ Nfar_tot(as) * Ps^(-p) * Δs`
  have hfar_bd : (∫ t in farSet, Ss.augYNorm C.M (f t) + ‖(f t).1‖) ≤
      Nfar_tot.eval as * (Ps ^ (-pExp ρ) * Δs) := by
    have hsub : farSet ⊆ Icc s₀ S := inter_subset_left
    rw [← setIntegral_congr_fun hfar_m fun t ht => congrArg (fun v : AugSpace as => Ss.augYNorm C.M v + ‖v.1‖) (hcongr (hsub ht))]
    refine hpr_res.2.2.2.2.2.trans ?_
    have h1 := (hrpP2 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
    rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h1
    have h2 : Nout.eval as * Real.exp (1 * as) / Ps ^ (6 : ℝ) ≤ Nout.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) := by
      have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nout.eval_nonneg has0.le)) (Real.rpow_pos_of_pos hPs0 (6 : ℝ)).le
      refine hA.trans_eq ?_
      have hP4 : Ps ^ 2 / Ps ^ (6 : ℝ) = Ps ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_sub hPs0]; norm_num
      rw [mul_assoc, mul_div_assoc, mul_div_assoc, hP4, ← mul_assoc]
    have h3 := (hsc_all s hs).2.2.2.2.2.2.2.2
    have hNf_eq : Nfar_tot.eval as = Nout.eval as * NrpP2.eval as * (M₀.coeff 0)⁻¹ := by
      dsimp only [Nfar_tot]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nout.eval_nonneg has0.le) (NrpP2.eval_nonneg has0.le))
    rw [hNf_eq]; linarith only [h2, h4]
  -- 3. `nearSet` bound via `fimiv7_Farow_of` + frozen `Q_s F_{a,s}`
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  let γeff : ℝ → ℝ := nearSet.indicator fun t => (Js / y.factorJ ν ρ s₀ t) * γraw t
  have hγeff_m : Measurable γeff := by
    let rJ_ext : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => Js / y.factorJ ν ρ s₀ t) (fun _ => 0)
    have hrJ_m : Measurable rJ_ext :=
      (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : γeff = nearSet.indicator (fun t => rJ_ext t * (if t ∈ Icc s₀ S then γraw t else 0)) := by
      ext t; by_cases ht : t ∈ nearSet
      · simp only [γeff, Set.indicator_of_mem ht, rJ_ext, Set.piecewise_eq_of_mem _ _ _ ht.1, ite_eq_left ht.1]
      · simp only [γeff, Set.indicator_of_notMem ht]
    rw [heq]; exact (hrJ_m.mul hγ_m).indicator hnear_m
  set γstar : ℝ := Nγ_near.eval as * Δs ^ 2
  have hγstar_nn : 0 ≤ γstar := mul_nonneg (Nγ_near.eval_nonneg has0.le) (sq_nonneg Δs)
  have hγeff_bd : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t ∧ |γeff t| ≤ γstar := fun t ht => by
    refine ⟨hβ_min t ht, ?_⟩
    by_cases hnt : t ∈ nearSet
    · simp only [γeff, Set.indicator_of_mem hnt, abs_mul]
      set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hat_le : at' ≤ as + 1 := by linarith only [(abs_le.mp hnt.2).2]
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hJ8 : Js / y.factorJ ν ρ s₀ t ≤ 8 := (hJ_s t ht).2.2.1 hnt.2
      have hJ0 : 0 < Js / y.factorJ ν ρ s₀ t := (hJ_s t ht).1
      -- Bound `Δt ≤ NΔ_near(as) * Δs`
      have hΔt_le : Δt ≤ NΔ_near.eval as * Δs := by
        have h1 := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
        have h2 := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
        have hexp_diff : Real.exp (((1 - pExp ρ) / 2) * at') ≤ Real.exp (|1 - pExp ρ| / 2) * Real.exp (((1 - pExp ρ) / 2) * as) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h1' : ((1 - pExp ρ) / 2) * (at' - as) ≤ |((1 - pExp ρ) / 2) * (at' - as)| := le_abs_self _
          simp only [abs_mul, abs_div, abs_two] at h1'
          have h2' := mul_le_of_le_one_right (div_nonneg (abs_nonneg (1 - pExp ρ)) zero_le_two) hnt.2
          linarith only [h1', h2']
        have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
          have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
          simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
        have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
          have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
          have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
          rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
        have hM0_at : M₀.eval at' ≤ (2 : ℝ) ^ M₀.deg * M₀.eval as :=
          (M₀.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le M₀ has1)
        have hNrp_at : NrpΔ.eval at' ≤ (2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as :=
          (NrpΔ.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le NrpΔ has1)
        have hbt_le : (y.β t) ^ (1 - pExp ρ) ≤ (2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as * (CΔ * NrpΔ.eval as * Δs) := by
          have hA : NrpΔ.eval at' * Real.exp (((1 - pExp ρ) / 2) * at') ≤
              ((2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as) * (Real.exp (|1 - pExp ρ| / 2) * (NrpΔ.eval as * ((M₀.coeff 0)⁻¹ * Δs))) :=
            mul_le_mul hNrp_at (hexp_diff.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le))) (Real.exp_pos _).le))
              (Real.exp_pos _).le (by have := NrpΔ.eval_nonneg has0.le; positivity)
          exact h1.trans (hA.trans_eq (by dsimp only [CΔ]; ring))
        have hND_eq : NΔ_near.eval as = CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg) * (M₀.eval as * (NrpΔ.eval as * NrpΔ.eval as)) := by
          dsimp only [NΔ_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
        unfold Δt deltaScale
        have hmul := mul_le_mul hM0_at hbt_le (Real.rpow_nonneg (by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]) _)
          (by have := M₀.eval_nonneg has0.le; positivity)
        refine hmul.trans_eq ?_; rw [hND_eq, pow_add]; ring
      have hNγ_at : Nγ.eval at' ≤ (2 : ℝ) ^ Nγ.deg * Nγ.eval as :=
        (Nγ.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le Nγ has1)
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
      have hΔt_nn : 0 ≤ Δt := by unfold Δt deltaScale; have := M₀.eval_nonneg hat0.le; positivity
      have hγt := (hγraw_bd t ht).trans (mul_le_mul hNγ_at (pow_le_pow_left₀ hΔt_nn hΔt_le 2) (sq_nonneg Δt) (by have := Nγ.eval_nonneg has0.le; positivity))
      rw [abs_of_pos hJ0]
      have htot := mul_le_mul hJ8 hγt (abs_nonneg _) (by norm_num)
      refine htot.trans_eq ?_
      dsimp only [γstar, Nγ_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
    · simp only [γeff, Set.indicator_of_notMem hnt, abs_zero]; exact hγstar_nn
  have hFa_near := hFaN y s₀ S γeff γstar hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hγeff_m hγeff_bd hH1 s hs hβs
  have hFa_stat := hFa0 (y.β s) hβs (hβFa1_ge.trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))))
  have hfa_s := hfa_bd (y.β s) hβs ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have himp_s := h34_m (y.β s) hβs ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  -- Pointwise decomposition of `f t` on `nearSet` (a.e. `t ≠ s`)
  let diffQF : ℝ → H2Space as := fun t =>
    if ht : βmin ≤ y.β t then
      let St := PF.five (y.β t) ht
      let QFt : H2Space as :=
        (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
          St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
         R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
          St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
      ((γeff t : ℝ) : ℂ) • (QFt - Ss.projComp (refColAt ν (y.β s) as))
    else 0
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict nearSet), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hf_decomp : ∀ t ∈ nearSet,
      f t = Ss.splitKernel (s - t) (diffQF t, 0) +
        ((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0) := by
    intro t ht
    have hβt := hβ_min t ht.1
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht.1))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hFaU_m : Measurable (refFaU ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht.1] using hm_FaU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hFaV_m : Measurable (refFaV ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht.1] using hm_FaV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hcol_t := (hcol (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))).2.1
    change ∀ x ≥ 0, |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval at' * Pt * (1 + x) at hcol_t
    have hFaU_mem_t : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) hat0 1 hFaU_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaV ν (y.β t) x)]
    have hFaV_mem_t : MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) hat0 1 hFaV_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaU ν (y.β t) x)]
    have hFaU_mem_s : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) has0 1 hFaU_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaV ν (y.β t) x)]
    have hFaV_mem_s : MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) has0 1 hFaV_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaU ν (y.β t) x)]
    have hphi_mem_s : ∀ i ∈ centralModes, MemLp (fun x => (St.phiU i x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (St.phiV i x : ℂ)) 2 (ouMeasure as) := fun i hi => by
      have hDt := PF.coupled (y.β t) hβt
      have hcU : Continuous (St.phiU i) := by
        unfold FiveModeData.phiU
        have h1 := (ouRep_spec hDt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1
        exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
      have hcV : Continuous (St.phiV i) := by
        unfold FiveModeData.phiV
        have h1 := (ouRep_spec hDt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1
        exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
      have h34_t := (h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1))))) i hi).1
      change ∀ x ≥ 0, |St.phiU i x| + |St.phiV i x| ≤ N34.eval at' * √Pt * (1 + x) ^ 2 at h34_t
      exact ⟨memLp_ouMeasure_of_poly_bound (M := N34.eval at' * √Pt) has0 2 hcU.measurable fun x hx => by linarith only [h34_t x hx, abs_nonneg (St.phiV i x)],
        memLp_ouMeasure_of_poly_bound (M := N34.eval at' * √Pt) has0 2 hcV.measurable fun x hx => by linarith only [h34_t x hx, abs_nonneg (St.phiU i x)]⟩
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    set QFt : H2Space as :=
      (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
       R10.toLpOU as (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
    have hQF_memU : MemLp (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
        St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)) 2 (ouMeasure as) := by
      have h1 : (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)) =
          fun x => (refFaU ν (y.β t) x : ℂ) - ((St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiU .weak x : ℂ) -
            ((St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiU .amp x : ℂ) := by funext x; ring
      rw [h1]; exact (hFaU_mem_s.sub ((hphi_mem_s .weak hw_mem).1.const_mul _)).sub ((hphi_mem_s .amp ha_mem).1.const_mul _)
    have hQF_memV : MemLp (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
        St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)) 2 (ouMeasure as) := by
      have h1 : (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)) =
          fun x => (refFaV ν (y.β t) x : ℂ) - ((St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiV .weak x : ℂ) -
            ((St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiV .amp x : ℂ) := by funext x; ring
      rw [h1]; exact (hFaV_mem_s.sub ((hphi_mem_s .weak hw_mem).2.const_mul _)).sub ((hphi_mem_s .amp ha_mem).2.const_mul _)
    have hsrc_eq : ((R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaU ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaV ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ))) : H2Space as) = ((γraw t : ℝ) : ℂ) • QFt := by
      have hU : (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaU ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
          fun x => ((γraw t : ℝ) : ℂ) * ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ) := by
        funext x; rw [dite_eq_left hβt]; simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
        rw [psiFn_smul_of_memLp St .weak (γraw t) hFaU_mem_t hFaV_mem_t, psiFn_smul_of_memLp St .amp (γraw t) hFaU_mem_t hFaV_mem_t]
        push_cast; ring
      have hV : (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaV ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
          fun x => ((γraw t : ℝ) : ℂ) * ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ) := by
        funext x; rw [dite_eq_left hβt]; simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
        rw [psiFn_smul_of_memLp St .weak (γraw t) hFaU_mem_t hFaV_mem_t, psiFn_smul_of_memLp St .amp (γraw t) hFaU_mem_t hFaV_mem_t]
        push_cast; ring
      rw [hU, hV, toLpOU_smul_of_memLp _ hQF_memU, toLpOU_smul_of_memLp _ hQF_memV]; rfl
    dsimp only [f, projRowKernel]; rw [hsrc_eq]
    have hsm : ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (((γraw t : ℝ) : ℂ) • QFt, 0) =
        Ss.splitKernel (s - t) (((γeff t : ℝ) : ℂ) • QFt, 0) := by
      rw [← splitKernel_smul, Prod.smul_mk, smul_zero, smul_smul]
      congr 2; dsimp only [γeff]; rw [Set.indicator_of_mem ht]; push_cast; rfl
    rw [hsm]
    have hQFt_sp : ((γeff t : ℝ) : ℂ) • QFt = diffQF t + ((γeff t : ℝ) : ℂ) • refColAt ν (y.β s) as +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • (Ss.phi .weak : H2Space as) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • (Ss.phi .amp : H2Space as) := by
      dsimp only [diffQF]; rw [dite_eq_left hβt]
      have hpc : Ss.projComp (refColAt ν (y.β s) as) = refColAt ν (y.β s) as -
          (Ss.psi .weak (refColAt ν (y.β s) as) • (Ss.phi .weak : H2Space as) +
           Ss.psi .amp (refColAt ν (y.β s) as) • (Ss.phi .amp : H2Space as)) := by
        unfold FiveModeData.projComp; rw [sub_apply, ContinuousLinearMap.id_apply, projCentral_eq_sum]
        simp [centralModes]
      rw [hpc, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, neg_smul, neg_smul]
      abel
    rw [hQFt_sp]
    have hpair : (diffQF t + ((γeff t : ℝ) : ℂ) • refColAt ν (y.β s) as +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • (Ss.phi .weak : H2Space as) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • (Ss.phi .amp : H2Space as), (0 : ℂ)) =
        (diffQF t, (0 : ℂ)) + ((γeff t : ℝ) : ℂ) • (refColAt ν (y.β s) as, (0 : ℂ)) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • ((Ss.phi .weak : H2Space as), (0 : ℂ)) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • ((Ss.phi .amp : H2Space as), (0 : ℂ)) := by
      ext <;> simp
    rw [hpair, splitKernel_add, splitKernel_add, splitKernel_add, splitKernel_smul, splitKernel_smul, splitKernel_smul]
  -- Pointwise bounds on `nearSet` (in `𝒴` and `X²`)
  have hnear_Ypt : ∀ᵐ t ∂(volume.restrict nearSet),
      Ss.augYNorm C.M (f t) ≤
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0)) +
        γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)) +
        (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)) +
        (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)) := by
    filter_upwards [ae_restrict_mem hnear_m, hne_ae] with t ht hne
    rw [hf_decomp t ht]
    set v1 : AugSpace as := Ss.splitKernel (s - t) (diffQF t, 0)
    set v2 : AugSpace as := ((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)
    set v3 : AugSpace as := (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)
    set v4 : AugSpace as := (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)
    have hd1 : R10.pairFormDomain Ds.ha v1.1 := splitKernel_mem_pairFormDomain Ss hPhi_dom hne (diffQF t, 0)
    have hd2 : R10.pairFormDomain Ds.ha v2.1 := (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (refColAt ν (y.β s) as, 0)).smul _
    have hd3 : R10.pairFormDomain Ds.ha v3.1 := (splitKernel_mem_pairFormDomain Ss hPhi_dom hne ((Ss.phi .weak : H2Space as), 0)).smul _
    have hd4 : R10.pairFormDomain Ds.ha v4.1 := (splitKernel_mem_pairFormDomain Ss hPhi_dom hne ((Ss.phi .amp : H2Space as), 0)).smul _
    have hd12 : R10.pairFormDomain Ds.ha (v1 + v2).1 := hd1.add hd2
    have hd123 : R10.pairFormDomain Ds.ha ((v1 + v2) + v3).1 := hd12.add hd3
    have ht12 := augYNorm_add_le Ss C.M hd1 hd2
    have ht123 := augYNorm_add_le Ss C.M hd12 hd3
    have ht1234 := augYNorm_add_le Ss C.M hd123 hd4
    have htri : Ss.augYNorm C.M (((v1 + v2) + v3) + v4) ≤ Ss.augYNorm C.M v1 + Ss.augYNorm C.M v2 + Ss.augYNorm C.M v3 + Ss.augYNorm C.M v4 := by
      linarith only [ht12, ht123, ht1234]
    have hγt : |γeff t| ≤ γstar := (hγeff_bd t ht.1).2
    have hsc2 : Ss.augYNorm C.M (((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)) ≤
        γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)) := by
      have h1 := augYNorm_smul_le_of Ss C.M ((γeff t : ℝ) : ℂ) (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (refColAt ν (y.β s) as, 0))
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hγt (augYNorm_nonneg_of Ss C.M _))
    have hsc3 : ∀ i : ModeIdx, Ss.augYNorm C.M ((-(((γeff t : ℝ) : ℂ) * Ss.psi i (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)) ≤
        (γstar * ‖Ss.psi i (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)) := fun i => by
      have h1 := augYNorm_smul_le_of Ss C.M (-(((γeff t : ℝ) : ℂ) * Ss.psi i (refColAt ν (y.β s) as)))
        (splitKernel_mem_pairFormDomain Ss hPhi_dom hne ((Ss.phi i : H2Space as), 0))
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt (norm_nonneg _)) (augYNorm_nonneg_of Ss C.M _))
    linarith only [htri, hsc2, hsc3 .weak, hsc3 .amp]
  have hnear_Xpt : ∀ᵐ t ∂(volume.restrict nearSet),
      ‖(f t).1‖ ≤
        ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
        γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖ +
        (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖ +
        (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖ := by
    filter_upwards [ae_restrict_mem hnear_m] with t ht
    rw [hf_decomp t ht]
    have hγt : |γeff t| ≤ γstar := (hγeff_bd t ht.1).2
    set v1 : H2Space as := (Ss.splitKernel (s - t) (diffQF t, 0)).1
    set v2 : H2Space as := (((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1
    set v3 : H2Space as := ((-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1
    set v4 : H2Space as := ((-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1
    have htri : ‖(v1 + v2 + v3 + v4)‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ :=
      (norm_add_le (v1 + v2 + v3) v4).trans (add_le_add ((norm_add_le (v1 + v2) v3).trans (add_le_add (norm_add_le v1 v2) le_rfl)) le_rfl)
    have htri' : ‖(Ss.splitKernel (s - t) (diffQF t, 0) +
        ((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖ ≤
        ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := by
      simpa only [Prod.fst_add] using htri
    simp only [v1, v2, v3, v4, Prod.smul_fst, norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri'
    have hsc2 := mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1)
    have hsc3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.psi .weak (refColAt ν (y.β s) as))))
      (norm_nonneg (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1)
    have hsc4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.psi .amp (refColAt ν (y.β s) as))))
      (norm_nonneg (Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1)
    linarith only [htri', hsc2, hsc3, hsc4]
  -- Integrability & integral bounds for the 3 frozen pieces on `ℝ` (dominated by `exp(σ * as * |τ|) ≥ 1`)
  have hFa_unw : Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) ∧
      Integrable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) ∧
      (∫ τ, Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) ≤ NFa0.eval as ∧
      (∫ τ, ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) ≤ NFa0.eval as * Ps := by
    have h1 := hFa_stat.1; have h2 := hFa_stat.2.1; have h3 := hFa_stat.2.2.1; have h4 := hFa_stat.2.2.2
    simp only [pow_zero, one_mul, div_one] at h1 h2 h3 h4
    have hle1 : ∀ τ : ℝ, 1 ≤ Real.exp (σFa * as * |τ|) := fun τ => Real.one_le_exp (by positivity)
    have hm1 : AEStronglyMeasurable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) volume := by
      have hrew : (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) =
          fun τ => Real.exp (-(σFa * as * |τ|)) * (Real.exp (σFa * as * |τ|) * Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h1.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) volume := by
      have hrew : (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) =
          fun τ => Real.exp (-(σFa * as * |τ|)) * (Real.exp (σFa * as * |τ|) * ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h2.aestronglyMeasurable
    have hi1 : Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) :=
      h1.mono' hm1 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ))
    have hi2 : Integrable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) :=
      h2.mono' hm2 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact le_mul_of_one_le_left (norm_nonneg _) (hle1 τ))
    exact ⟨hi1, hi2, (integral_mono hi1 h1 fun τ => le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ)).trans h3,
      (integral_mono hi2 h2 fun τ => le_mul_of_one_le_left (norm_nonneg _) (hle1 τ)).trans h4⟩
  have himp_unw : ∀ i ∈ centralModes,
      Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) ∧
      Integrable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) ∧
      (∫ τ, Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) ≤ (Nimp 0).eval as / Ps ∧
      (∫ τ, ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) ≤ (Nimp 0).eval as := fun i hi => by
    have h0 := (h34_m (y.β s) hβs ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))) i hi).2.2.2.2 0
    have h1 := h0.1; have h2 := h0.2.1; have h3 := h0.2.2.1; have h4 := h0.2.2.2
    simp only [pow_zero, one_mul, mul_one, div_one] at h1 h2 h3 h4
    have hle1 : ∀ τ : ℝ, 1 ≤ Real.exp (σimp * as * |τ|) := fun τ => Real.one_le_exp (by positivity)
    have hm1 : AEStronglyMeasurable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) volume := by
      have hrew : (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) =
          fun τ => Real.exp (-(σimp * as * |τ|)) * (Real.exp (σimp * as * |τ|) * Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h1.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume := by
      have hrew : (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) =
          fun τ => Real.exp (-(σimp * as * |τ|)) * (Real.exp (σimp * as * |τ|) * ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h2.aestronglyMeasurable
    have hi1 : Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) :=
      h1.mono' hm1 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ))
    have hi2 : Integrable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) :=
      h2.mono' hm2 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact le_mul_of_one_le_left (norm_nonneg _) (hle1 τ))
    exact ⟨hi1, hi2, (integral_mono hi1 h1 fun τ => le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ)).trans h3,
      (integral_mono hi2 h2 fun τ => le_mul_of_one_le_left (norm_nonneg _) (hle1 τ)).trans h4⟩
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hΔs1 : Δs ≤ 1 := (hsc_all s hs).2.2.2.2.1
  have hsqPs_le_Ps : √Ps ≤ Ps := by rw [Real.sqrt_le_left hPs0.le]; nlinarith only [hPs1]
  have h1_le_sqPs : 1 ≤ √Ps := by rw [Real.le_sqrt zero_le_one hPs0.le]; linarith only [hPs1]
  have htc_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have htc_μsq : (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_mu_sqrtP (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have htc_Δ : Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have htc_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have htc_eP_μsq : (y.state s).speedE ν ρ * Ps + (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P_add_mu_sqrtP (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfr1 := (frakC_bounds tp has0.le).1
  have hNnear_eq : Nnear_tot.eval as = Nγ_near.eval as * (NFaN.eval as + (NFa0.eval as + 2 * (Nfa.eval as * (Nimp 0).eval as))) := by
    dsimp only [Nnear_tot]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hNfin_eq : Nfin.eval as = Nnear_tot.eval as + Nfar_tot.eval as := PosPoly.eval_add _ _ _
  have hμs_nn : 0 ≤ (y.state s).mu ν := hFs.2.2.2.2.2.2.2.1.le
  have hes_nn : 0 ≤ (y.state s).speedE ν ρ := (hH1 s hs).2.2.1
  -- Final assembly for `𝒴` and `X²`!
  refine ⟨hf_int, hf_Yint, hf_Xint, ?_, ?_⟩
  · have hsplitY : (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) =
        (∫ t in nearSet, Ss.augYNorm C.M (f t)) + (∫ t in farSet, Ss.augYNorm C.M (f t)) := by
      have h := setIntegral_union hdisj hfar_m (hf_Yint.mono_set fun t ht => ht.1) (hf_Yint.mono_set inter_subset_left)
      rwa [← hunion] at h
    change (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ _
    rw [hsplitY]
    have hfar_Y : (∫ t in farSet, Ss.augYNorm C.M (f t)) ≤ Nfar_tot.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      have h1 : (∫ t in farSet, Ss.augYNorm C.M (f t)) ≤ ∫ t in farSet, Ss.augYNorm C.M (f t) + ‖(f t).1‖ :=
        setIntegral_mono_on (hf_Yint.mono_set inter_subset_left) ((hf_Yint.add hf_Xint).mono_set inter_subset_left) hfar_m
          fun t _ => le_add_of_nonneg_right (norm_nonneg _)
      exact h1.trans (hfar_bd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htc_Pp hΔs0.le) (Nfar_tot.eval_nonneg has0.le) |>.trans_eq (by ring)))
    have hnear_Y : (∫ t in nearSet, Ss.augYNorm C.M (f t)) ≤ Nnear_tot.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      have hi1 : Integrable (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) (volume.restrict nearSet) := hFa_near.2.2.1
      have hi2 : Integrable (fun t => γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0))) (volume.restrict nearSet) :=
        ((hFa_unw.1.comp_sub_left s).integrableOn (s := nearSet)).const_mul γstar
      have hi3 : Integrable (fun t => (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0))) (volume.restrict nearSet) :=
        (((himp_unw .weak hw_mem).1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖)
      have hi4 : Integrable (fun t => (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0))) (volume.restrict nearSet) :=
        (((himp_unw .amp ha_mem).1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖)
      have h12 : Integrable (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0)) +
          γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0))) (volume.restrict nearSet) := hi1.add hi2
      have h123 : Integrable (fun t => (Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0)) +
          γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0))) +
          (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0))) (volume.restrict nearSet) := h12.add hi3
      have h1234 : Integrable (fun t => ((Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0)) +
          γstar * Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0))) +
          (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0))) +
          (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0))) (volume.restrict nearSet) := h123.add hi4
      have hmono := integral_mono_ae (hf_Yint.mono_set (show nearSet ⊆ Icc s₀ S from fun _ ht => ht.1)) h1234 hnear_Ypt
      rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hA : (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) ≤
          NFaN.eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        refine hFa_near.2.2.2.2.2.2.2.2.1.trans ?_
        have hsum : (y.state s).speedE ν ρ * Ps + (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) := htc_eP_μsq
        have hD2 : Δs ^ 2 ≤ Δs := by nlinarith only [hΔs0, hΔs1]
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul hsum hD2 (sq_nonneg Δs) htc.2.2.2.2.2.2.2.2)
          (mul_nonneg (NFaN.eval_nonneg has0.le) (Nγ_near.eval_nonneg has0.le))
        simp only [state_mu_eq] at hm
        change NFaN.eval as * ((y.state s).speedE ν ρ * Ps + refMu ν (y.β s) * √Ps) * (Nγ_near.eval as * Δs ^ 2) ≤ _
        linarith only [hm]
      have hB : γstar * (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0))) ≤
          NFa0.eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        have hle := (setIntegral_le_integral (s := nearSet) (hFa_unw.1.comp_sub_left s) (ae_of_all _ fun t => augYNorm_nonneg_of Ss C.M _)).trans_eq
          (MeasureTheory.integral_sub_left_eq_self (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) volume s) |>.trans hFa_unw.2.2.1
        have hD2 : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by rw [sq]; exact mul_le_mul_of_nonneg_right htc_Δ hΔs0.le
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul hD2 hle (setIntegral_nonneg hnear_m fun _ _ => augYNorm_nonneg_of Ss C.M _)
          (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) (Nγ_near.eval_nonneg has0.le)
        dsimp only [γstar]; linarith only [hm]
      have hC : ∀ i ∈ centralModes,
          (γstar * ‖Ss.psi i (refColAt ν (y.β s) as)‖) * (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))) ≤
          Nfa.eval as * (Nimp 0).eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := fun i hi => by
        have hle := (setIntegral_le_integral (s := nearSet) ((himp_unw i hi).1.comp_sub_left s) (ae_of_all _ fun t => augYNorm_nonneg_of Ss C.M _)).trans_eq
          (MeasureTheory.integral_sub_left_eq_self (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) volume s) |>.trans (himp_unw i hi).2.2.1
        have h1 : ‖Ss.psi i (refColAt ν (y.β s) as)‖ * ((Nimp 0).eval as / Ps) ≤ Nfa.eval as * (Nimp 0).eval as * (y.state s).mu ν := by
          simp only [state_mu_eq]
          have hm := mul_le_mul_of_nonneg_right (hfa_s i hi).1 (div_nonneg ((Nimp 0).eval_nonneg has0.le) hPs0.le)
          refine hm.trans_eq ?_; field_simp [hPs0.ne']; ring
        have hμ_tc : (y.state s).mu ν ≤ thetaCore ν ρ M₀ H' (y.state s) :=
          (le_mul_of_one_le_right hμs_nn h1_le_sqPs).trans htc_μsq
        have hD2 : Δs ^ 2 ≤ Δs := by nlinarith only [hΔs0, hΔs1]
        have hm1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hγstar_nn (norm_nonneg (Ss.psi i (refColAt ν (y.β s) as))))
        have hm2 := mul_le_mul_of_nonneg_left h1 hγstar_nn
        have hm3 := mul_le_mul_of_nonneg_left (mul_le_mul hμ_tc hD2 (sq_nonneg Δs) htc.2.2.2.2.2.2.2.2)
          (mul_nonneg (mul_nonneg (Nfa.eval_nonneg has0.le) ((Nimp 0).eval_nonneg has0.le)) (Nγ_near.eval_nonneg has0.le))
        dsimp only [γstar] at hm1 hm2 ⊢; linarith only [hm1, hm2, hm3]
      have htot := hmono.trans (add_le_add (add_le_add (add_le_add hA hB) (hC .weak hw_mem)) (hC .amp ha_mem))
      refine htot.trans_eq ?_; rw [hNnear_eq]; ring
    have hsum := add_le_add hnear_Y hfar_Y
    have hfr := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hΔs0.le) hfr1
    rw [hNfin_eq] at hfr
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [hsum, hfr]
  · have hsplitX : (∫ t in Icc s₀ S, ‖(f t).1‖) =
        (∫ t in nearSet, ‖(f t).1‖) + (∫ t in farSet, ‖(f t).1‖) := by
      have h := setIntegral_union hdisj hfar_m (hf_Xint.mono_set fun t ht => ht.1) (hf_Xint.mono_set inter_subset_left)
      rwa [← hunion] at h
    change (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ _
    rw [hsplitX]
    have hfar_X : (∫ t in farSet, ‖(f t).1‖) ≤ Nfar_tot.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      have h1 : (∫ t in farSet, ‖(f t).1‖) ≤ ∫ t in farSet, Ss.augYNorm C.M (f t) + ‖(f t).1‖ :=
        setIntegral_mono_on (hf_Xint.mono_set inter_subset_left) ((hf_Yint.add hf_Xint).mono_set inter_subset_left) hfar_m
          fun t _ => le_add_of_nonneg_left (augYNorm_nonneg_of Ss C.M _)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Nfar_tot.eval_nonneg has0.le) (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) hPs1
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htc_Pp hΔs0.le) (Nfar_tot.eval_nonneg has0.le)
      linarith only [h1, hfar_bd, h2, h3]
    have hnear_X : (∫ t in nearSet, ‖(f t).1‖) ≤ Nnear_tot.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      have hi1 : Integrable (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) (volume.restrict nearSet) := hFa_near.2.2.2.1
      have hi2 : Integrable (fun t => γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) (volume.restrict nearSet) :=
        ((hFa_unw.2.1.comp_sub_left s).integrableOn (s := nearSet)).const_mul γstar
      have hi3 : Integrable (fun t => (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) (volume.restrict nearSet) :=
        (((himp_unw .weak hw_mem).2.1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖)
      have hi4 : Integrable (fun t => (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖) (volume.restrict nearSet) :=
        (((himp_unw .amp ha_mem).2.1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖)
      have h12 : Integrable (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
          γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) (volume.restrict nearSet) := hi1.add hi2
      have h123 : Integrable (fun t => (‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
          γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) +
          (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) (volume.restrict nearSet) := h12.add hi3
      have h1234 : Integrable (fun t => ((‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
          γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) +
          (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) +
          (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖) (volume.restrict nearSet) := h123.add hi4
      have hmono := integral_mono_ae (hf_Xint.mono_set (show nearSet ⊆ Icc s₀ S from fun _ ht => ht.1)) h1234 hnear_Xpt
      rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hA : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
          NFaN.eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
        refine hFa_near.2.2.2.2.2.2.2.2.2.1.trans ?_
        have hP32 : Ps ^ (3 / 2 : ℝ) = Ps * √Ps := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPs0.le (by norm_num)]; norm_num
        have hsum : (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) + (y.state s).mu ν * Ps ≤
            thetaCore ν ρ M₀ H' (y.state s) * Ps := by
          rw [hP32]
          have h1 : (y.state s).speedE ν ρ * √Ps + (y.state s).mu ν ≤ (y.state s).speedE ν ρ * Ps + (y.state s).mu ν * √Ps :=
            add_le_add (mul_le_mul_of_nonneg_left hsqPs_le_Ps hes_nn) (le_mul_of_one_le_right hμs_nn h1_le_sqPs)
          have h2 : (y.state s).speedE ν ρ * Ps + (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) := htc_eP_μsq
          have hm := mul_le_mul_of_nonneg_right (h1.trans h2) hPs0.le
          linarith only [hm]
        have hD2 : Δs ^ 2 ≤ Δs := by nlinarith only [hΔs0, hΔs1]
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul hsum hD2 (sq_nonneg Δs) (mul_nonneg htc.2.2.2.2.2.2.2.2 hPs0.le))
          (mul_nonneg (NFaN.eval_nonneg has0.le) (Nγ_near.eval_nonneg has0.le))
        simp only [state_mu_eq] at hm
        change NFaN.eval as * ((y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) + refMu ν (y.β s) * Ps) * (Nγ_near.eval as * Δs ^ 2) ≤ _
        linarith only [hm]
      have hB : γstar * (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) ≤
          NFa0.eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
        have hle := (setIntegral_le_integral (s := nearSet) (hFa_unw.2.1.comp_sub_left s) (ae_of_all _ fun t => norm_nonneg _)).trans_eq
          (MeasureTheory.integral_sub_left_eq_self (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) volume s) |>.trans hFa_unw.2.2.2
        have hD2 : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by rw [sq]; exact mul_le_mul_of_nonneg_right htc_Δ hΔs0.le
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul hD2 hle (setIntegral_nonneg hnear_m fun _ _ => norm_nonneg _)
          (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) (Nγ_near.eval_nonneg has0.le)
        dsimp only [γstar]; linarith only [hm]
      have hC : ∀ i ∈ centralModes,
          (γstar * ‖Ss.psi i (refColAt ν (y.β s) as)‖) * (∫ t in nearSet, ‖(Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)).1‖) ≤
          Nfa.eval as * (Nimp 0).eval as * Nγ_near.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := fun i hi => by
        have hle := (setIntegral_le_integral (s := nearSet) ((himp_unw i hi).2.1.comp_sub_left s) (ae_of_all _ fun t => norm_nonneg _)).trans_eq
          (MeasureTheory.integral_sub_left_eq_self (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume s) |>.trans (himp_unw i hi).2.2.2
        have hμ_tc : (y.state s).mu ν ≤ thetaCore ν ρ M₀ H' (y.state s) :=
          (le_mul_of_one_le_right hμs_nn h1_le_sqPs).trans htc_μsq
        have hD2 : Δs ^ 2 ≤ Δs := by nlinarith only [hΔs0, hΔs1]
        have hm1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hγstar_nn (norm_nonneg (Ss.psi i (refColAt ν (y.β s) as))))
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfa_s i hi).1 hγstar_nn) ((Nimp 0).eval_nonneg has0.le)
        have hm3 := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hμ_tc hPs0.le) hD2 (sq_nonneg Δs)
          (mul_nonneg htc.2.2.2.2.2.2.2.2 hPs0.le))
          (mul_nonneg (mul_nonneg (Nfa.eval_nonneg has0.le) ((Nimp 0).eval_nonneg has0.le)) (Nγ_near.eval_nonneg has0.le))
        simp only [state_mu_eq] at hm3 ⊢; dsimp only [γstar] at hm1 hm2 ⊢; linarith only [hm1, hm2, hm3]
      have htot := hmono.trans (add_le_add (add_le_add (add_le_add hA hB) (hC .weak hw_mem)) (hC .amp ha_mem))
      refine htot.trans_eq ?_; rw [hNnear_eq]; ring
    have hsum := add_le_add hnear_X hfar_X
    have hfr := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hPs0.le) hΔs0.le) hfr1
    rw [hNfin_eq] at hfr
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [hsum, hfr]

set_option maxHeartbeats 1200000 in
/-- **Row A9 (`Q_t(cutRes'_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
with ZERO shift in `H'` via `Ps⁻¹ ≤ (M₀.coeff 0)⁻¹ * Δs`! -/
theorem interior_row_A9 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ t ∈ Icc s₀ S,
          prepFnNorm ((y.state t).a ν) ((y.state t).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) t) (y.cutResV' ν ρ χ F T (Icc s₀ S) t) ≤ ((y.state t).P ν) ^ (-H') ∧
          ∀ x ≥ 0, |y.cutResU' ν ρ χ F T (Icc s₀ S) t x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) t x| ≤
            Ncut.eval ((y.state t).a ν) * ((y.state t).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ S) t x)
            (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ S) t x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpH, βrpH, _, hrpH⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-H')
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  let N_in : PosPoly := NrpH.add (Ncut.mul NrpH)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    ((-H') / 2) (H' + 4) 1 mcut (by linarith only [hH']) one_pos
  let Nfin : PosPoly := (Nout.mul NrpH).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  set βstar : ℝ := max (max (max βreg βsc) (max βrpH βF)) (max βpr 16)
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_cutU := hreg_all.hm_cutU
  have hm_cutV := hreg_all.hm_cutV
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResU' ν ρ χ F T (Icc s₀ S) t x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cutResV' ν ρ χ F T (Icc s₀ S) t x else 0
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (((-H') / 2) * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (H' + 4) * (1 + x) ^ mcut := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have h1 := hcut t ht
    simp only [state_a_eq, state_P_eq] at h1
    have h2 := (hrpH (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
    have hG_eq_nn : ∀ x ≥ 0, Gu t x = y.cutResU' ν ρ χ F T (Icc s₀ S) t x ∧ Gv t x = y.cutResV' ν ρ χ F T (Icc s₀ S) t x := fun x hx => by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact ⟨by simp [Gu, cutResU'_zero C.hR_pos hχ], by simp [Gv, cutResV'_zero C.hR_pos hχ]⟩
      · exact ⟨by simp only [Gu, ite_eq_left (And.intro ht hxpos)], by simp only [Gv, ite_eq_left (And.intro ht hxpos)]⟩
    have hNin_eq : N_in.eval at' = NrpH.eval at' + Ncut.eval at' * NrpH.eval at' := by
      dsimp only [N_in]; simp only [PosPoly.eval_add, PosPoly.eval_mul]
    dsimp only; rw [hNin_eq]
    constructor
    · rw [prepFnNorm_congr_nonneg hcut_nn hG_eq_nn]
      have hnn : 0 ≤ Ncut.eval at' * NrpH.eval at' * Real.exp (((-H') / 2) * at') := by
        have := Ncut.eval_nonneg hat0.le; have := NrpH.eval_nonneg hat0.le; positivity
      linarith only [h1.1, h2, hnn]
    · intro x hx
      rw [(hG_eq_nn x hx).1, (hG_eq_nn x hx).2]
      have hP4 : Pt ^ 4 = Pt ^ (-H') * Pt ^ (H' + 4) := by
        rw [← Real.rpow_add hPt0, show -H' + (H' + 4) = (4 : ℕ) by push_cast; ring, Real.rpow_natCast]
      have hA := h1.2 x hx
      change |y.cutResU' ν ρ χ F T (Icc s₀ S) t x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) t x| ≤ Ncut.eval at' * Pt ^ 4 * (1 + x) ^ mcut at hA
      rw [hP4] at hA
      have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Ncut.eval_nonneg hat0.le))
        (show 0 ≤ Pt ^ (H' + 4) * (1 + x) ^ mcut by positivity)
      have hnn : 0 ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (H' + 4) * (1 + x) ^ mcut := by
        have := NrpH.eval_nonneg hat0.le; positivity
      linarith only [hA, hB, hnn]
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))
    hH1 hm_cutU hm_cutV hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hPH_tc : Ps ^ (-H') ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_H' (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hrp_s := (hrpH (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
  have hNfin_eq : Nfin.eval as = Nout.eval as * NrpH.eval as * (M₀.coeff 0)⁻¹ := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ S) t x) (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ S) t x)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have hpsi_eq : ∀ (h : βmin ≤ y.β t) (i : ModeIdx),
          (PF.five (y.β t) h).psiFn i (Gu t) (Gv t) =
          (PF.five (y.β t) h).psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ S) t) (y.cutResV' ν ρ χ F T (Icc s₀ S) t) := fun h i => by
        unfold FiveModeData.psiFn
        refine congrArg (fun v : H2Space (refA ν (y.β t)) => ((PF.five (y.β t) h).psi i v).re) (Prod.ext ?_ ?_)
        · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx)]
        · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx)]
      refine congrArg (fun v : H2Space as =>
        ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (v, 0)) (Prod.ext ?_ ?_)
      · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx), hpsi_eq]
      · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx), hpsi_eq]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)) hPs0.le
    simp only [div_eq_mul_inv] at h1 ⊢
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) * Ps⁻¹ at h1
    have h2 := mul_le_mul_of_nonneg_left hsc_s.1 (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H')))
    change Nout.eval as * NrpH.eval as * Ps ^ (-H') * Ps⁻¹ ≤ Nout.eval as * NrpH.eval as * Ps ^ (-H') * ((M₀.coeff 0)⁻¹ * Δs) at h2
    have h3 : Nfin.eval as * (Ps ^ (-H') * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc hΔs0.le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) at h1
    have h1P : (1 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps * Δs := by
      have := mul_le_mul_of_nonneg_left hsc_s.1 hPs0.le
      rw [mul_inv_cancel₀ hPs0.ne'] at this; linarith only [this]
    have h2 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H'))) h1P
    have h3 : Nfin.eval as * (Ps ^ (-H') * Ps * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc (mul_pos hPs0 hΔs0).le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]

set_option maxHeartbeats 1400000 in
/-- **Group B rows (`B1 = -e_t ∑_i ψ̇_i(R_t) φ_{i,t}` and `B2 = -e_t ∑_i q_{i,t} M_{i,t}`)**:
both share the scale `e_t * Pt^(3/2) * Δt ~ exp((3/4 + (1 - 2p)/2) * at')` and are bounded via
`prepared_row_with_proj_bound` (raw part `.1`)! -/
theorem interior_rows_B {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let fB1 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
                (PF.five (y.β t) ht).phiU i x) else 0)
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
                (PF.five (y.β t) ht).phiV i x) else 0)
          let fB2 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0)
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0)
          (IntegrableOn fB1 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fB1 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fB1 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fB1 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fB1 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) ∧
          (IntegrableOn fB2 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fB2 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fB2 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fB2 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fB2 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, hβfa_min, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, _, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_B : ℝ := 3 / 4 + (1 - 2 * pExp ρ) / 2
  let N_in : PosPoly := (PosPoly.const 4 (by norm_num)).mul
    ((Ng.mul (M₀.mul (NrpP32.mul NrpB))).mul (((N34.mul tp.Xstar).mul (Nfa.add N34)).add (tp.Qstar.mul N34)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_B 0 1 2 le_rfl one_pos
  let Nfin : PosPoly := (PosPoly.const (C_e * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout.mul (NrpP32.mul NrpB))
  set βstar : ℝ := max (max (max βfa β34) (max βreg βsc)) (max (max βrpP32 βrpB) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := hβfa_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_Ru := hreg_all.hm_Ru
  have hm_Rv := hreg_all.hm_Rv
  have hm_modes := hreg_all.hm_modes
  have hm_e := hreg_all.hm_e
  have hm_qpsi := hreg_all.hm_qpsi
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have heP_tc : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_B * as) ≤ C_e * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
    have h1 := (hrpP32 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpB (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
      have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
      have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    have hβ12p : (y.β s) ^ (1 - 2 * pExp ρ) ≤ C_e * (M₀.coeff 0)⁻¹ * (y.state s).speedE ν ρ * Δs := by
      have hsp : (y.β s) ^ (1 - 2 * pExp ρ) = (y.β s) ^ (1 - pExp ρ) * (y.β s) ^ (-pExp ρ) := by rw [← Real.rpow_add hβs0]; congr 1; ring
      rw [hsp]; exact (mul_le_mul hβΔ hsc_s.2.2.2.2.2.2.2.1 (Real.rpow_nonneg hβs0.le _) (by have := M₀.pos_zero; positivity)).trans_eq (by ring)
    have hexp : Real.exp (c_B * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_B]; ring
    rw [hexp]
    have hP32_le : Ps ^ (3 / 2 : ℝ) ≤ Ps ^ 2 := by
      rw [← Real.rpow_natCast Ps 2]; exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    have hm := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hP32_le (NrpP32.eval_nonneg has0.le)))
      (h2.trans (mul_le_mul_of_nonneg_left hβ12p (NrpB.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (sq_nonneg Ps))
    linarith only [hm, show NrpP32.eval as * Ps ^ 2 * (NrpB.eval as * (C_e * (M₀.coeff 0)⁻¹ * (y.state s).speedE ν ρ * Δs)) =
      C_e * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs by ring]
  have hNfin_eq : Nfin.eval as = C_e * (M₀.coeff 0)⁻¹ * (Nout.eval as * NrpP32.eval as * NrpB.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  -- Reusable closure from `prepared_row_with_proj_bound` (raw part `.1`)
  have hclose : ∀ (Hu Hv : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry Hu) → Measurable (Function.uncurry Hv) →
      (∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2) →
      let f := rawRowKernel PF ρ y s₀ s hβs Hu Hv
      IntegrableOn f (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs ∧
      (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
    intro Hu Hv hHum hHvm hHbds
    have hres := (hpr y s₀ S Hu Hv hctx.toChartPathCtx
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
      hH1 hHum hHvm hHbds s hs hβs).1
    refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
    · refine hres.2.2.2.1.trans ?_
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
      have hrew : Nout.eval as * (C_e * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs) / Ps =
          Nfin.eval as * ((y.state s).speedE ν ρ * Ps * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right heP_tc hΔs0.le).trans
        (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
      linarith only [h1, h2]
    · refine hres.2.2.2.2.1.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
      have hrew : Nout.eval as * (C_e * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpB.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs) =
          Nfin.eval as * ((y.state s).speedE ν ρ * Ps * (Ps * Δs)) := by rw [hNfin_eq]; ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right heP_tc (mul_pos hPs0 hΔs0).le).trans
        (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
      linarith only [h1, h2]
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  -- Shared exponent helper at `t ∈ Icc s₀ S`: `e_t * Pt^(3/2) * Δt ≤ Ng * M₀ * NrpP32 * NrpB * exp (c_B * at')`
  have hscB_t : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t)
      (y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt) ≤
        Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at') * Real.exp (c_B * at') := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have h1 := (hrpP32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
    have h2 := (hrpB (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
    have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_B * at') := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_B]; ring
    have he_hi := (hH1 t ht).2.2.2.1
    simp only [state_a_eq] at he_hi
    have hrew : Ng.eval at' * (y.β t) ^ (-pExp ρ) * (Pt ^ (3 / 2 : ℝ) * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ))) =
        Ng.eval at' * M₀.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (1 - 2 * pExp ρ)) := by
      have hp : (y.β t) ^ (-pExp ρ) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by rw [← Real.rpow_add hβt0]; congr 1; ring
      rw [← hp]; ring
    have hA := mul_le_mul_of_nonneg_right he_hi (mul_nonneg (Real.rpow_nonneg hPt0.le (3 / 2 : ℝ)) (mul_nonneg (M₀.eval_nonneg hat0.le) (Real.rpow_nonneg hβt0.le (1 - pExp ρ))))
    have hB := mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)
    have hC := mul_le_mul_of_nonneg_left hB (mul_nonneg (Ng.eval_nonneg hat0.le) (M₀.eval_nonneg hat0.le))
    unfold deltaScale at hA ⊢; rw [hrew] at hA
    exact hA.trans (hC.trans_eq (by rw [← hexp]; ring))
  -- Construct `B1` and `B2`
  constructor
  · -- **Row B1 (`-e_t ∑_i ψ̇_i(R_t) φ_{i,t}`)**
    let Hu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiU i x) else 0 else 0
    let Hv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiV i x) else 0 else 0
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T ht) ((y.state p.1).remRv PF ρ χ F T ht) else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hu, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hm_qpsi i hi).2.comp measurable_fst).mul (hm_modes i hi).1)).neg
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T ht) ((y.state p.1).remRv PF ρ χ F T ht) else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hv, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hm_qpsi i hi).2.comp measurable_fst).mul (hm_modes i hi).2.1)).neg
    have hHbds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t); set St := PF.five (y.β t) hβt
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
        unfold cutPoint
        have hlogP8 : 8 ≤ Real.log Pt := by
          have h1' : Real.exp 8 ≤ Pt := by
            have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
          have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
      have hT := hTube t ht hβt
      simp only [state_a_eq, state_P_eq] at hT
      have hRu_m : Measurable ((y.state t).remRu PF ρ χ F T hβt) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using hm_Ru.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hRv_m : Measurable ((y.state t).remRv PF ρ χ F T hβt) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using hm_Rv.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hRu_mem : MemLp (fun x => ((y.state t).remRu PF ρ χ F T hβt x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRu_m fun x hx => by
          linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x),
            abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have hRv_mem : MemLp (fun x => ((y.state t).remRv PF ρ χ F T hβt x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRv_m fun x hx => by
          linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x),
            abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have hfa_t := hfa_bd (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have h34_t := h34_m (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      set c_i : ModeIdx → ℝ := fun i => -((y.state t).speedE ν ρ * psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt))
      set S_b : ℝ := (Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * (N34.eval at' * tp.Xstar.eval at') * Real.exp (c_B * at')
      have hSb_nn : 0 ≤ S_b := by
        have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
        have := NrpB.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := tp.Xstar.eval_nonneg hat0.le; positivity
      have hc_bd : ∀ i ∈ centralModes, |c_i i * √Pt| ≤ S_b := fun i hi => by
        dsimp only [c_i]; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg he_nn, abs_of_pos hsqPt0]
        have hpd := ((h34_t i hi).2.2.2.1 _ _ hRu_mem hRv_mem).trans
          (mul_le_mul_of_nonneg_left (hT.2.2.2.2.2.2.2) (N34.eval_nonneg hat0.le))
        have hP32 : Pt * √Pt = Pt ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPt0.le (by norm_num)]; norm_num
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpd he_nn) hsqPt0.le
        have hrew : (y.state t).speedE ν ρ * (N34.eval at' * (tp.Xstar.eval at' * Pt * Δt)) * √Pt =
            (N34.eval at' * tp.Xstar.eval at') * ((y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt)) := by rw [← hP32]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (hscB_t t ht) (mul_nonneg (N34.eval_nonneg hat0.le) (tp.Xstar.eval_nonneg hat0.le))).trans_eq (by dsimp only [S_b]; ring))
      have hfin_phi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right ((h34_t i hi).1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |c_i i * St.phiU i x| + |c_i i * St.phiV i x| ≤ S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).1 x hx) (abs_nonneg (c_i i))
        have hrew : |c_i i| * (N34.eval at' * √Pt * (1 + x) ^ 2) = |c_i i * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
          rw [abs_mul, abs_of_pos hsqPt0]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (hc_bd i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
      have hprep_mode : ∀ i ∈ centralModes, prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => c_i i * St.phiU i x) (fun x => c_i i * St.phiV i x) ≤ S_b * Nfa.eval at' := fun i hi => by
        have hU : (fun x => c_i i * St.phiU i x) = fun x => (c_i i * √Pt) * (St.phiU i x / √Pt) := by funext x; field_simp [hsqPt0.ne']
        have hV : (fun x => c_i i * St.phiV i x) = fun x => (c_i i * √Pt) * (St.phiV i x / √Pt) := by funext x; field_simp [hsqPt0.ne']
        rw [hU, hV]
        exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := c_i i * √Pt) hPt0.le hcut_nn (hfin_phi i hi)).trans
          (mul_le_mul (hc_bd i hi) (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hSb_nn)
      have hHu_eq : Hu t = fun x => c_i .weak * St.phiU .weak x + c_i .amp * St.phiU .amp x := by
        funext x; dsimp only [Hu, c_i, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hHv_eq : Hv t = fun x => c_i .weak * St.phiV .weak x + c_i .amp * St.phiV .amp x := by
        funext x; dsimp only [Hv, c_i, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hNin_ge : 4 * S_b * (Nfa.eval at' + N34.eval at') ≤ N_in.eval at' * Real.exp (c_B * at') := by
        dsimp only [N_in, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have hnn : 0 ≤ 4 * (Ng.eval at' * (M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * (tp.Qstar.eval at' * N34.eval at')) * Real.exp (c_B * at') := by
          have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
          have := NrpB.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; positivity
        linarith only [hnn]
      rw [hHu_eq, hHv_eq]
      constructor
      · have hmem_m : ∀ i ∈ centralModes, MemLp (fun x => ((c_i i * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
            MemLp (fun x => ((c_i i * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
          have hmU : Measurable (St.phiU i) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).1.comp ((measurable_const (a := t)).prodMk measurable_id)
          have hmV : Measurable (St.phiV i) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
          exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * St.phiV i x)],
            memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * St.phiU i x)]⟩
        have hfin_m : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => c_i i * St.phiU i x) (fun x => c_i i * St.phiV i x) := fun i hi =>
          isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          (hmem_m .weak hw_mem).1 (hmem_m .weak hw_mem).2 (hmem_m .amp ha_mem).1 (hmem_m .amp ha_mem).2
          (hfin_m .weak hw_mem) (hfin_m .amp ha_mem)
        have hnn := mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)
        linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hNin_ge, hnn]
      · intro x hx
        rw [Real.rpow_zero, mul_one]
        have htri := add_le_add
          (abs_add_le (c_i .weak * St.phiU .weak x) (c_i .amp * St.phiU .amp x))
          (abs_add_le (c_i .weak * St.phiV .weak x) (c_i .amp * St.phiV .amp x))
        have h1 : 4 * S_b * (Nfa.eval at' + N34.eval at') * (1 + x) ^ 2 ≤ N_in.eval at' * Real.exp (c_B * at') * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right hNin_ge (sq_nonneg _)
        have hnn1 := mul_nonneg (mul_nonneg hSb_nn (Nfa.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        have hnn2 := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, h1, hnn1, hnn2]
    have hres := hclose Hu Hv hHum hHvm hHbds
    have hcongr : Set.EqOn (rawRowKernel PF ρ y s₀ s hβs Hu Hv)
        (rawRowKernel PF ρ y s₀ s hβs
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiU i x) else 0)
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiV i x) else 0)) (Icc s₀ S) :=
      fun t ht => by
        unfold rawRowKernel
        have h1 : Hu t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) * (PF.five (y.β t) h).phiU i x) else 0 := by
          funext x; simp only [Hu, ite_eq_left ht]
        have h2 : Hv t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) * (PF.five (y.β t) h).phiV i x) else 0 := by
          funext x; simp only [Hv, ite_eq_left ht]
        simp only [h1, h2]
    refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
      hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
      hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]; exact hres.2.2.2.1
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]; exact hres.2.2.2.2
  · -- **Row B2 (`-e_t ∑_i q_{i,t} M_{i,t}`)**
    let Hu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0 else 0
    let Hv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0 else 0
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T ht i else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then projPhiDotU PF (y.β p.1) ht i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hu, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hm_qpsi i hi).1.comp measurable_fst).mul (hm_modes i hi).2.2.1)).neg
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T ht i else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then projPhiDotV PF (y.β p.1) ht i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hv, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hm_qpsi i hi).1.comp measurable_fst).mul (hm_modes i hi).2.2.2)).neg
    have hHbds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
        unfold cutPoint
        have hlogP8 : 8 ≤ Real.log Pt := by
          have h1' : Real.exp 8 ≤ Pt := by
            have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
          have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
      have hT := hTube t ht hβt
      simp only [state_a_eq, state_P_eq] at hT
      have h34_t := h34_m (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      set c_i : ModeIdx → ℝ := fun i => -((y.state t).speedE ν ρ * (y.state t).modeQ PF ρ χ F T hβt i)
      set S_b : ℝ := (Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * tp.Qstar.eval at' * Real.exp (c_B * at')
      have hSb_nn : 0 ≤ S_b := by
        have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
        have := NrpB.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; positivity
      have hc_bd : ∀ i ∈ centralModes, |c_i i * √Pt| ≤ S_b := fun i hi => by
        dsimp only [c_i]; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg he_nn, abs_of_pos hsqPt0]
        have hq_i : |(y.state t).modeQ PF ρ χ F T hβt i| ≤ tp.Qstar.eval at' * Pt * Δt := by
          simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · linarith only [hT.2.2.2.2.2.2.1, abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .amp)]
          · linarith only [hT.2.2.2.2.2.2.1, abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .weak)]
        have hP32 : Pt * √Pt = Pt ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPt0.le (by norm_num)]; norm_num
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_i he_nn) hsqPt0.le
        have hrew : (y.state t).speedE ν ρ * (tp.Qstar.eval at' * Pt * Δt) * √Pt =
            tp.Qstar.eval at' * ((y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt)) := by rw [← hP32]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (hscB_t t ht) (tp.Qstar.eval_nonneg hat0.le)).trans_eq (by dsimp only [S_b]; ring))
      have hfin_M : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => projPhiDotU PF (y.β t) hβt i x / √Pt)
          (fun x => projPhiDotV PF (y.β t) hβt i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right ((h34_t i hi).2.2.1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |c_i i * projPhiDotU PF (y.β t) hβt i x| + |c_i i * projPhiDotV PF (y.β t) hβt i x| ≤
          S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).2.2.1 x hx) (abs_nonneg (c_i i))
        have hrew : |c_i i| * (N34.eval at' * √Pt * (1 + x) ^ 2) = |c_i i * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
          rw [abs_mul, abs_of_pos hsqPt0]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (hc_bd i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
      have hprep_mode : ∀ i ∈ centralModes, prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x)
          (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) ≤ S_b * N34.eval at' := fun i hi => by
        have hU : (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x) = fun x => (c_i i * √Pt) * (projPhiDotU PF (y.β t) hβt i x / √Pt) := by
          funext x; field_simp [hsqPt0.ne']
        have hV : (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) = fun x => (c_i i * √Pt) * (projPhiDotV PF (y.β t) hβt i x / √Pt) := by
          funext x; field_simp [hsqPt0.ne']
        rw [hU, hV]
        exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := c_i i * √Pt) hPt0.le hcut_nn (hfin_M i hi)).trans
          (mul_le_mul (hc_bd i hi) (h34_t i hi).2.1 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hSb_nn)
      have hHu_eq : Hu t = fun x => c_i .weak * projPhiDotU PF (y.β t) hβt .weak x + c_i .amp * projPhiDotU PF (y.β t) hβt .amp x := by
        funext x; dsimp only [Hu, c_i]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hHv_eq : Hv t = fun x => c_i .weak * projPhiDotV PF (y.β t) hβt .weak x + c_i .amp * projPhiDotV PF (y.β t) hβt .amp x := by
        funext x; dsimp only [Hv, c_i]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hNin_ge : 4 * S_b * N34.eval at' ≤ N_in.eval at' * Real.exp (c_B * at') := by
        dsimp only [N_in, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have hnn : 0 ≤ 4 * (Ng.eval at' * (M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) *
            (N34.eval at' * tp.Xstar.eval at' * (Nfa.eval at' + N34.eval at'))) * Real.exp (c_B * at') := by
          have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
          have := NrpB.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := tp.Xstar.eval_nonneg hat0.le
          have := Nfa.eval_nonneg hat0.le; positivity
        linarith only [hnn]
      rw [hHu_eq, hHv_eq]
      constructor
      · have hmem_m : ∀ i ∈ centralModes, MemLp (fun x => ((c_i i * projPhiDotU PF (y.β t) hβt i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
            MemLp (fun x => ((c_i i * projPhiDotV PF (y.β t) hβt i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
          have hmU : Measurable (projPhiDotU PF (y.β t) hβt i) := by
            simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).2.2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
          have hmV : Measurable (projPhiDotV PF (y.β t) hβt i) := by
            simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).2.2.2.comp ((measurable_const (a := t)).prodMk measurable_id)
          exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * projPhiDotV PF (y.β t) hβt i x)],
            memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * projPhiDotU PF (y.β t) hβt i x)]⟩
        have hfin_m : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x)
            (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) := fun i hi =>
          isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          (hmem_m .weak hw_mem).1 (hmem_m .weak hw_mem).2 (hmem_m .amp ha_mem).1 (hmem_m .amp ha_mem).2
          (hfin_m .weak hw_mem) (hfin_m .amp ha_mem)
        linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hNin_ge]
      · intro x hx
        rw [Real.rpow_zero, mul_one]
        have htri := add_le_add
          (abs_add_le (c_i .weak * projPhiDotU PF (y.β t) hβt .weak x) (c_i .amp * projPhiDotU PF (y.β t) hβt .amp x))
          (abs_add_le (c_i .weak * projPhiDotV PF (y.β t) hβt .weak x) (c_i .amp * projPhiDotV PF (y.β t) hβt .amp x))
        have h1 : 4 * S_b * N34.eval at' * (1 + x) ^ 2 ≤ N_in.eval at' * Real.exp (c_B * at') * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right hNin_ge (sq_nonneg _)
        have hnn := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, h1, hnn]
    have hres := hclose Hu Hv hHum hHvm hHbds
    have hcongr : Set.EqOn (rawRowKernel PF ρ y s₀ s hβs Hu Hv)
        (rawRowKernel PF ρ y s₀ s hβs
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0)
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0)) (Icc s₀ S) :=
      fun t ht => by
        unfold rawRowKernel
        have h1 : Hu t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T h i * projPhiDotU PF (y.β t) h i x) else 0 := by
          funext x; simp only [Hu, ite_eq_left ht]
        have h2 : Hv t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T h i * projPhiDotV PF (y.β t) h i x) else 0 := by
          funext x; simp only [Hv, ite_eq_left ht]
        simp only [h1, h2]
    refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
      hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
      hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]; exact hres.2.2.2.1
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]; exact hres.2.2.2.2

end ThermoBlowup.Dyn.VIIA
