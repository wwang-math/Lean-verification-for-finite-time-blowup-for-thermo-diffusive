/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 4c): B2 Headline `uc8:outgoing` (`uc8_outgoing_final`, Theorem A target)

Adapts `DynVIIB3c3.uc8_outgoing_of` to consume all repaired Round 12 B1/B2 modules (`FinB1c`,
`FinB3a`, `FinB3b`, `FinB3c`, `FinB4a`, `FinB4b`), Tracks K, M, S, and Track A/D's literal
`fimiv7_unstableODE_statement' Φ.PF ρ C.R χ`, delivering the Theorem A target
`uc8_outgoing_statement' Φ.PF ρ C χ` in exact paper cut order (`6 ≤ H → ∃ K₀, K₀ ≤ C.Kin`).
-/
import ThermoBlowup.FinB1c
import ThermoBlowup.FinB3c
import ThermoBlowup.FinB4b
import ThermoBlowup.DynVIIB3c3

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section OutgoingFinal

/-- Right-derivatives of `Δ_♭(β(t))` and `P(β(t)) / Δ(β(t))` for `t ∈ [s₀, s₁)` along a `ChartCtx` trajectory. -/
private lemma hasDerivWithinAt_deltaFlat_and_P_div_delta {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) :
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ∀ t ∈ Ico s₀ s₁, β₁ ≤ y.β t →
          let yt := y.state t
          let a := yt.a ν
          let P := yt.P ν
          let e := yt.speedE ν ρ
          let Δ := deltaScale M₀ ρ a (y.β t)
          let Δb := deltaFlat ρ P Δ
          ∃ r_b r_f : ℝ,
            |r_b| ≤ 3 + 3 * (M₀.deg : ℝ) ∧
            |r_f| ≤ 4 + 3 * (M₀.deg : ℝ) ∧
            HasDerivWithinAt
              (fun τ => deltaFlat ρ ((y.state τ).P ν) (deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ)))
              (e * r_b * Δb) (Ici t) t ∧
            HasDerivWithinAt
              (fun τ => (y.state τ).P ν / deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ))
              (e * r_f * (P / Δ)) (Ici t) t := by
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  refine ⟨βsc, hβsc1, fun {F₀ T₀ τmax F T y s₀ s₁} hCtx t ht hβt => ?_⟩
  obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, ⟨a', ha', ha1, ha2, _⟩,
    ⟨P', hP', _, hPerr⟩⟩ := hsc (y.β t) hβt
  have hβpos : 0 < y.β t := lt_trans zero_lt_one (lt_of_lt_of_le hβsc1 hβt)
  have ha0 : 0 < refA ν (y.β t) := by linarith only [ha50]
  have hP0 : 0 < refP ν (y.β t) := by linarith only [hP8]
  have hM0pos : 0 < M₀.eval (refA ν (y.β t)) := M₀.eval_pos ha0.le
  have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
    mul_pos hM0pos (Real.rpow_pos_of_pos hβpos _)
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp2 : pExp ρ < 2 := by
    have hν0 : 0 < ν := by linarith only [hν1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
    linarith only [hpν, hνinv]
  have hω_nn : 0 ≤ omega0 ρ := by unfold omega0; linarith only [hp1]
  have hω_le : omega0 ρ ≤ 1 / 4 := by unfold omega0; linarith only [hp2]
  have hβ_Ici : HasDerivWithinAt y.β ((y.state t).phiBeta ν ρ) (Ici t) t :=
    hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc ht.1 ht.2 (hCtx.deriv_β t ⟨ht.1, ht.2.le⟩)
  -- Differentiate pure `β`-functions `Δ(β)`, `P(β)^{-ω₀}`, `Δ_♭(β)`, and `P(β) / Δ(β)`
  have hM0_d : HasDerivAt (fun β => M₀.eval (refA ν β)) (M₀.derivEval (refA ν (y.β t)) * a') (y.β t) :=
    (M₀.hasDerivAt_eval (refA ν (y.β t))).comp (y.β t) ha'
  have hrpow_d : HasDerivAt (fun β => β ^ (1 - pExp ρ))
      ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)) (y.β t) :=
    ((hasDerivAt_id (y.β t)).rpow_const (Or.inl hβpos.ne')).congr_deriv (by simp only [id_eq]; ring)
  have hΔ_d : HasDerivAt (fun β => deltaScale M₀ ρ (refA ν β) β)
      ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
        M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) (y.β t) :=
    hM0_d.mul hrpow_d
  have hPω_d : HasDerivAt (fun β => (refP ν β) ^ (-(omega0 ρ)))
      ((-(omega0 ρ)) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) * P') (y.β t) :=
    (hP'.rpow_const (Or.inl hP0.ne')).congr_deriv (by ring)
  have hΔb_d : HasDerivAt (fun β => deltaFlat ρ (refP ν β) (deltaScale M₀ ρ (refA ν β) β))
      (((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
          M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) *
        (refP ν (y.β t)) ^ (-(omega0 ρ)) +
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) *
          ((-(omega0 ρ)) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) * P')) (y.β t) :=
    hΔ_d.mul hPω_d
  have hPdivΔ_d : HasDerivAt (fun β => refP ν β / deltaScale M₀ ρ (refA ν β) β)
      ((P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
          refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) /
        (deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2) (y.β t) :=
    hP'.div hΔ_d hΔpos.ne'
  set d_Δ : ℝ := (1 - pExp ρ) + (y.β t * a') * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)))
  set d_P : ℝ := y.β t * P' / refP ν (y.β t)
  set r_b : ℝ := d_Δ - omega0 ρ * d_P
  set r_f : ℝ := d_P - d_Δ
  have hd_P_bd : |d_P| ≤ 2 := by
    have h1 : |d_P - 1| ≤ 4 * 10 ^ 4 / refA ν (y.β t) := hPerr
    have h2 : 4 * 10 ^ 4 / refA ν (y.β t) ≤ 1 := (div_le_one ha0).mpr (by linarith only [ha50])
    have h3 : |d_P| - 1 ≤ |d_P - 1| := by
      have := abs_sub_abs_le_abs_sub d_P 1; rw [abs_one] at this; exact this
    linarith only [h1, h2, h3]
  have hd_Δ_bd : |d_Δ| ≤ 2 + 3 * (M₀.deg : ℝ) := by
    have hMlog : M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)) ≤
        (M₀.deg : ℝ) / refA ν (y.β t) := M₀.derivEval_div_eval_le ha0
    have hMnn : 0 ≤ M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)) :=
      div_nonneg (M₀.derivEval_nonneg ha0.le) hM0pos.le
    have hba0 : 0 ≤ y.β t * a' := by linarith only [ha1]
    have h2 : |(y.β t * a') * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)))| ≤
        3 * (M₀.deg : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hba0 hMnn)]
      have hm1 : y.β t * a' * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t))) ≤
          (11 / 5) * ((M₀.deg : ℝ) / refA ν (y.β t)) := mul_le_mul ha2 hMlog hMnn (by norm_num)
      have hm2 : (M₀.deg : ℝ) / refA ν (y.β t) ≤ (M₀.deg : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by linarith only [ha50])
      have hdeg0 : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
      nlinarith only [hm1, hm2, hdeg0]
    have h1 : |1 - pExp ρ| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hp1, hp2]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hrb_bd : |r_b| ≤ 3 + 3 * (M₀.deg : ℝ) := by
    have h1 : |omega0 ρ * d_P| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hω_nn]
      have hm := mul_le_mul hω_le hd_P_bd (abs_nonneg _) (by norm_num)
      linarith only [hm]
    exact (abs_sub _ _).trans (by linarith only [hd_Δ_bd, h1])
  have hrf_bd : |r_f| ≤ 4 + 3 * (M₀.deg : ℝ) :=
    (abs_sub _ _).trans (by linarith only [hd_P_bd, hd_Δ_bd])
  have hrpow_β : y.β t * (y.β t) ^ (1 - pExp ρ - 1) = (y.β t) ^ (1 - pExp ρ) := by
    calc y.β t * (y.β t) ^ (1 - pExp ρ - 1)
        = (y.β t) ^ (1 : ℝ) * (y.β t) ^ (1 - pExp ρ - 1) := by rw [Real.rpow_one]
      _ = (y.β t) ^ (1 + (1 - pExp ρ - 1)) := (Real.rpow_add hβpos _ _).symm
      _ = (y.β t) ^ (1 - pExp ρ) := by congr 1; ring
  have hrpow_P : refP ν (y.β t) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) = (refP ν (y.β t)) ^ (-(omega0 ρ)) := by
    calc refP ν (y.β t) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1)
        = (refP ν (y.β t)) ^ (1 : ℝ) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) := by rw [Real.rpow_one]
      _ = (refP ν (y.β t)) ^ (1 + (-(omega0 ρ) - 1)) := (Real.rpow_add hP0 _ _).symm
      _ = (refP ν (y.β t)) ^ (-(omega0 ρ)) := by congr 1; ring
  have hΔ_alg : ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
      M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) * y.β t =
      d_Δ * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
    dsimp only [d_Δ, deltaScale]
    have hr1 : M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)) * y.β t =
        M₀.eval (refA ν (y.β t)) * (1 - pExp ρ) * (y.β t * (y.β t) ^ (1 - pExp ρ - 1)) := by ring
    rw [add_mul, hr1, hrpow_β]
    field_simp [hM0pos.ne']
    ring
  have hΔb_Ici : HasDerivWithinAt
      (fun τ => deltaFlat ρ ((y.state τ).P ν) (deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ)))
      ((y.state t).speedE ν ρ * r_b *
        deltaFlat ρ ((y.state t).P ν) (deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) (Ici t) t := by
    have hc := hΔb_d.comp_hasDerivWithinAt t hβ_Ici
    refine hc.congr_deriv ?_
    change _ * (y.β t * (y.state t).speedE ν ρ) = _
    have h1 : (((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
          M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) *
        (refP ν (y.β t)) ^ (-(omega0 ρ)) +
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) *
          ((-(omega0 ρ)) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) * P')) * (y.β t * (y.state t).speedE ν ρ) =
        (y.state t).speedE ν ρ *
          ((((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
              M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) * y.β t) *
            (refP ν (y.β t)) ^ (-(omega0 ρ)) -
            omega0 ρ * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) *
              (y.β t * P' * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1))) := by ring
    rw [h1, hΔ_alg]
    have hP_step : y.β t * P' * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1) =
        d_P * (refP ν (y.β t)) ^ (-(omega0 ρ)) := by
      dsimp only [d_P]
      calc y.β t * P' * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1)
          = (y.β t * P' / refP ν (y.β t)) * (refP ν (y.β t) * (refP ν (y.β t)) ^ (-(omega0 ρ) - 1)) := by
              field_simp [hP0.ne']
        _ = (y.β t * P' / refP ν (y.β t)) * (refP ν (y.β t)) ^ (-(omega0 ρ)) := by rw [hrpow_P]
    rw [hP_step]; dsimp only [r_b, deltaFlat, ChartState.P, ChartState.a, ChartTraj.state]; ring
  have hPdivΔ_Ici : HasDerivWithinAt
      (fun τ => (y.state τ).P ν / deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ))
      ((y.state t).speedE ν ρ * r_f *
        ((y.state t).P ν / deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) (Ici t) t := by
    have hc := hPdivΔ_d.comp_hasDerivWithinAt t hβ_Ici
    refine hc.congr_deriv ?_
    change _ * (y.β t * (y.state t).speedE ν ρ) = _
    have hnum : (P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
          refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) * y.β t =
        (d_P - d_Δ) * (refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := by
      have h1 : (P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
          refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) * y.β t =
          (y.β t * P') * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
          refP ν (y.β t) * (((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) * y.β t) := by ring
      rw [h1, hΔ_alg]
      dsimp only [d_P]; field_simp [hP0.ne']
    have h2 : (P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
          refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) /
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2 * (y.β t * (y.state t).speedE ν ρ) =
        (y.state t).speedE ν ρ *
          (((P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) -
            refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
              M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) * y.β t) /
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2) := by ring
    rw [h2, hnum]; dsimp only [r_f, ChartState.P, ChartState.a, ChartTraj.state]
    field_simp [hΔpos.ne']
  exact ⟨r_b, r_f, hrb_bd, hrf_bd, hΔb_Ici, hPdivΔ_Ici⟩

/-- Pure outgoing square-derivative criterion for frame coordinates `w = u / Δ_♭`. -/
private lemma outgoing_sq_deriv_frame {u Δb : ℝ → ℝ} {s lam ε κ Fval e rb epsj : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (he : 0 ≤ e) (hepsj : 0 < epsj) (hΔb0 : 0 < Δb s)
    (hu : HasDerivWithinAt u ((lam + ε + e * κ) * u s + Fval) (Ici s) s)
    (hΔ : HasDerivWithinAt Δb (e * rb * Δb s) (Ici s) s)
    (hbdy : |u s| = epsj * Δb s)
    (hdom : e * |κ| + e * |rb| + |Fval| / (epsj * Δb s) ≤ lam / 2) :
    ∃ d : ℝ, d ≥ lam * (u s / Δb s) ^ 2 ∧ 0 < d ∧
      HasDerivWithinAt (fun t => (u t / Δb t) ^ 2) d (Ici s) s := by
  have hq : HasDerivWithinAt (fun t => u t / Δb t)
      (((lam + ε + e * κ) * u s + Fval) / Δb s - (e * rb) * (u s / Δb s)) (Ici s) s := by
    refine (hu.div hΔ hΔb0.ne').congr_deriv ?_
    field_simp [hΔb0.ne']
  have hsq : HasDerivWithinAt (fun t => (u t / Δb t) ^ 2)
      (2 * (u s / Δb s) * (((lam + ε + e * κ) * u s + Fval) / Δb s - (e * rb) * (u s / Δb s)))
      (Ici s) s := by
    have h := hq.pow 2
    refine h.congr_deriv ?_; ring
  set d : ℝ := 2 * (u s / Δb s) * (((lam + ε + e * κ) * u s + Fval) / Δb s - (e * rb) * (u s / Δb s))
  set w : ℝ := u s / Δb s
  have hw_abs : |w| = epsj := by
    dsimp only [w]; rw [abs_div, abs_of_pos hΔb0, hbdy, mul_div_cancel_right₀ _ hΔb0.ne']
  have hw2_eq : w ^ 2 = epsj ^ 2 := by rw [← sq_abs, hw_abs]
  have hw2_pos : 0 < w ^ 2 := by rw [hw2_eq]; positivity
  have hd_eq : d = 2 * (lam + ε + e * κ - e * rb) * w ^ 2 + 2 * w * (Fval / Δb s) := by
    dsimp only [d, w]; field_simp [hΔb0.ne']; ring
  have hF_bd : -(2 * (|Fval| / (epsj * Δb s)) * w ^ 2) ≤ 2 * w * (Fval / Δb s) := by
    have h1 : |2 * w * (Fval / Δb s)| = 2 * (|Fval| / (epsj * Δb s)) * w ^ 2 := by
      rw [abs_mul, abs_mul, abs_two, hw_abs, abs_div, abs_of_pos hΔb0, hw2_eq]
      field_simp [hepsj.ne', hΔb0.ne']
    linarith only [(abs_le.mp (le_of_eq h1)).1]
  have hκ_bd : -(e * |κ|) ≤ e * κ := by
    have := neg_abs_le κ; nlinarith only [this, he]
  have hrb_bd : -(e * |rb|) ≤ -(e * rb) := by
    have := le_abs_self rb; nlinarith only [this, he]
  have hcoef : lam / 2 ≤ lam + ε + e * κ - e * rb - |Fval| / (epsj * Δb s) := by
    linarith only [hε, hκ_bd, hrb_bd, hdom]
  have hd_ge : d ≥ lam * w ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 * w ^ 2 by positivity)
    linarith only [hd_eq, hF_bd, hm]
  exact ⟨d, hd_ge, lt_of_lt_of_le (mul_pos hlam hw2_pos) hd_ge, hsq⟩

/-- Pure outgoing square-derivative criterion for the fast coordinate `w = g * u` with `g = P / Δ`. -/
private lemma outgoing_sq_deriv_fast {u g : ℝ → ℝ} {s lam ε γ Fval e rf epsf : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (he : 0 ≤ e) (hepsf : 0 < epsf) (hg0 : 0 < g s)
    (hu : HasDerivWithinAt u ((lam + ε - e * γ) * u s + Fval) (Ici s) s)
    (hg : HasDerivWithinAt g (e * rf * g s) (Ici s) s)
    (hbdy : |u s| = epsf / g s)
    (hdom : e * |γ| + e * |rf| + g s * |Fval| / epsf ≤ lam / 2) :
    ∃ d : ℝ, d ≥ lam * (g s * u s) ^ 2 ∧ 0 < d ∧
      HasDerivWithinAt (fun t => (g t * u t) ^ 2) d (Ici s) s := by
  have hp : HasDerivWithinAt (fun t => g t * u t)
      ((e * rf * g s) * u s + g s * ((lam + ε - e * γ) * u s + Fval)) (Ici s) s :=
    hg.mul hu
  have hsq : HasDerivWithinAt (fun t => (g t * u t) ^ 2)
      (2 * (g s * u s) * ((e * rf * g s) * u s + g s * ((lam + ε - e * γ) * u s + Fval)))
      (Ici s) s := by
    have h := hp.pow 2
    refine h.congr_deriv ?_; ring
  set d : ℝ := 2 * (g s * u s) * ((e * rf * g s) * u s + g s * ((lam + ε - e * γ) * u s + Fval))
  set w : ℝ := g s * u s
  have hw_abs : |w| = epsf := by
    dsimp only [w]; rw [abs_mul, abs_of_pos hg0, hbdy, mul_div_cancel₀ _ hg0.ne']
  have hw2_eq : w ^ 2 = epsf ^ 2 := by rw [← sq_abs, hw_abs]
  have hw2_pos : 0 < w ^ 2 := by rw [hw2_eq]; positivity
  have hd_eq : d = 2 * (lam + ε - e * γ + e * rf) * w ^ 2 + 2 * w * (g s * Fval) := by
    dsimp only [d, w]; ring
  have hF_bd : -(2 * (g s * |Fval| / epsf) * w ^ 2) ≤ 2 * w * (g s * Fval) := by
    have h1 : |2 * w * (g s * Fval)| = 2 * (g s * |Fval| / epsf) * w ^ 2 := by
      rw [abs_mul, abs_mul, abs_two, hw_abs, abs_mul, abs_of_pos hg0, hw2_eq]
      field_simp [hepsf.ne']
    linarith only [(abs_le.mp (le_of_eq h1)).1]
  have hγ_bd : -(e * |γ|) ≤ -(e * γ) := by
    have := le_abs_self γ; nlinarith only [this, he]
  have hrf_bd : -(e * |rf|) ≤ e * rf := by
    have := neg_abs_le rf; nlinarith only [this, he]
  have hcoef : lam / 2 ≤ lam + ε - e * γ + e * rf - g s * |Fval| / epsf := by
    linarith only [hε, hγ_bd, hrf_bd, hdom]
  have hd_ge : d ≥ lam * w ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 * w ^ 2 by positivity)
    linarith only [hd_eq, hF_bd, hm]
  exact ⟨d, hd_ge, lt_of_lt_of_le (mul_pos hlam hw2_pos) hd_ge, hsq⟩

/-! ### 2. Measurability, continuity, and polynomial envelope for `R(t)` and `e(t), ε(t)` on `[s₀, S]` -/

/-- On a compact chart subinterval `[s₀, S]` with `β(t) ≥ β₁`, the remainder `R(t) = (Ru_fn t, Rv_fn t)`
is measurable, pointwise continuous in `t`, and obeys a uniform `(1 + x)^4` envelope; moreover
`t ↦ e(t)` and `t ↦ ε(t)` are continuous on `[s₀, S]`. -/
private lemma remR_and_speed_cont_env {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    (hcent : M.centralgraphv4_rows_final PF) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        let Ru_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0
        let Rv_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0
        (∀ t ∈ Icc s₀ S, Measurable (Ru_fn t) ∧ Measurable (Rv_fn t)) ∧
        (∀ x ≥ 0, ContinuousOn (fun t => Ru_fn t x) (Icc s₀ S) ∧
          ContinuousOn (fun t => Rv_fn t x) (Icc s₀ S)) ∧
        (∃ M : ℝ, ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru_fn t x| + |Rv_fn t x| ≤ M * (1 + x) ^ 4) ∧
        ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) ∧
        ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) ∧
        (∀ i ∈ centralModes, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0) (Icc s₀ S)) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  obtain ⟨_, βrow, hβrow_min, _, _, _, hprof_reg⟩ := hcent hν23 hν1
  obtain ⟨βq, _, hq_cont_thm⟩ := modeQ_continuousOn_final PF hν23 hν1 hρ hχ hcent
  obtain ⟨βsc, _, hsc⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  let β₁ : ℝ := max (max (max βmin βrow) (max βq βsc)) (max (max βst βsh) 2)
  have hβ₁_min : βmin ≤ β₁ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨β₁, hβ₁_min, fun {F₀ T₀ τmax F T y s₀ S} hCtx hβall => ?_⟩
  have hβ_min_all : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβ₁_min.trans (hβall t ht)
  have hβ_row_all : ∀ t ∈ Icc s₀ S, βrow ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβall t ht)
  have hβ_q_all : ∀ t ∈ Icc s₀ S, βq ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβall t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ S, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβall t ht)
  have hβ_st_all : ∀ t ∈ Icc s₀ S, βst ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβall t ht)
  have hβ_sh_all : ∀ t ∈ Icc s₀ S, βsh ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβall t ht)
  have hβ_2_all : ∀ t ∈ Icc s₀ S, 2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβall t ht)
  let Ru_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0
  let Rv_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0
  let qw : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  let qa : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
  have hq_cont : ∀ i ∈ centralModes,
      ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0) (Icc s₀ S) :=
    fun i hi => hq_cont_thm hCtx hβ_q_all i hi
  have hqw_cont : ContinuousOn qw (Icc s₀ S) := hq_cont .weak (by simp [centralModes])
  have hqa_cont : ContinuousOn qa (Icc s₀ S) := hq_cont .amp (by simp [centralModes])
  have hne : (Icc s₀ S).Nonempty := nonempty_Icc.mpr hCtx.s₀_lt_s₁.le
  obtain ⟨t_βmin, ht_βmin, hβmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_β
  obtain ⟨t_βmax, ht_βmax, hβmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx.cont_β
  obtain ⟨t_Kmin, ht_Kmin, hKmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_K
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtx.cont_h
  obtain ⟨Mqa, hMqa⟩ := isCompact_Icc.exists_bound_of_continuousOn hqa_cont
  obtain ⟨Mqw, hMqw⟩ := isCompact_Icc.exists_bound_of_continuousOn hqw_cont
  set β_lo := y.β t_βmin
  set β_hi := y.β t_βmax
  have hβ_sub : ∀ t ∈ Icc s₀ S, y.β t ∈ Icc β_lo β_hi := fun t ht => ⟨hβmin_is ht, hβmax_is ht⟩
  obtain ⟨hprof_cont, Mprof, hMprof0, hMprof⟩ := hprof_reg β_lo β_hi (hβ_row_all t_βmin ht_βmin) (hβmax_is ht_βmin)
  set τ' : ℝ := y.τ S
  have hτ'_pos : 0 < τ' := lt_of_le_of_lt (hCtx.τ_mem s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩).1
    (hCtx.strictMonoOn_τ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩ ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩ hCtx.s₀_lt_s₁)
  have hτ'_lt : τ' < τmax := (hCtx.τ_mem S ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩).2
  obtain ⟨Mb, hMb⟩ := hCtx.sol.bounded τ' ⟨hτ'_pos.le, hτ'_lt⟩
  have hMb0 : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb τ' ⟨hτ'_pos.le, le_rfl⟩ 0).1
  have hKmin0 : 0 < y.K t_Kmin := hCtx.K_pos t_Kmin ht_Kmin
  have hβ_hi0 : 0 < β_hi := lt_trans zero_lt_one (hCtx.β_gt_one t_βmax ht_βmax)
  have hR_meas : ∀ t ∈ Icc s₀ S, Measurable (Ru_fn t) ∧ Measurable (Rv_fn t) := fun t ht => by
    have htβ := hβ_min_all t ht
    have hSP := hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩
    have hF_m : Measurable (F (y.τ t)) :=
      (hCtx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx.τ_mem t ht, mem_univ _⟩)).measurable
    have hT_m : Measurable (T (y.τ t)) :=
      (hCtx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx.τ_mem t ht, mem_univ _⟩)).measurable
    have hf_m : Measurable (profF ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
    have hw_m : Measurable (profW ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
    have hFaU_m : Measurable (refFaU ν (y.β t)) :=
      (measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt).measurable).neg
    have hFaV_m : Measurable (refFaV ν (y.β t)) :=
      ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2
    have hχ_m : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    have hphi_m : ∀ i : ModeIdx, Measurable ((PF.five (y.β t) htβ).phiU i) ∧ Measurable ((PF.five (y.β t) htβ).phiV i) := fun i => by
      have hdom := ((PF.five (y.β t) htβ).phi i).2
      constructor
      · unfold FiveModeData.phiU
        exact (Complex.continuous_re.comp ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.1⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)).measurable
      · unfold FiveModeData.phiV
        exact (Complex.continuous_re.comp ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.2⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)).measurable
    constructor
    · have heq : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
      rw [heq]; unfold ChartState.remRu ChartState.augUu ChartState.cutVu ChartState.rawZu
      exact (((hχ_m.mul (((hF_m.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_m)).add
        (hFaU_m.const_mul _)).sub ((hphi_m .weak).1.const_mul _)).sub ((hphi_m .amp).1.const_mul _)
    · have heq : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
      rw [heq]; unfold ChartState.remRv ChartState.augUv ChartState.cutVv ChartState.rawZv
      exact (((hχ_m.mul (((((hT_m.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_m).add_const _)).add
        (hFaV_m.const_mul _)).sub ((hphi_m .weak).2.const_mul _)).sub ((hphi_m .amp).2.const_mul _)
  have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
    unfold ChartState.B chartB
    exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
  have hR_cont : ∀ x ≥ 0, ContinuousOn (fun t => Ru_fn t x) (Icc s₀ S) ∧
      ContinuousOn (fun t => Rv_fn t x) (Icc s₀ S) := fun x hx => by
    have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) :=
      hCtx.cont_β.div hCtx.cont_K fun t ht => (hCtx.K_pos t ht).ne'
    have hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S) :=
      ((Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)).sub continuousOn_const).div_const 2
    have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := by
      unfold ChartState.Wh calW
      have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      exact ((hlogβ.const_mul 2).add ((hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne').const_mul 2)).add
        (hCtx.cont_h.const_mul 2)
    have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
      unfold ChartState.lam calW
      have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      have hloglog := hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne'
      exact Real.continuous_exp.comp_continuousOn
        ((((((hlogβ.const_mul 2).add (hloglog.const_mul 2)).sub hc_B).div_const 2).add hCtx.cont_h))
    have hc_Θ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
      unfold ChartState.Theta
      exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
    have hc_χ := hχ.1.continuous.comp_continuousOn (hc_lam.mul (continuousOn_const (c := x)))
    have hc_F := hCtx.sol.cont_F.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
      fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hc_T := hCtx.sol.cont_T.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
      fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hp := hprof_cont x hx
    have hc_phiU : ∀ i ∈ centralModes, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0) (Icc s₀ S) :=
      fun i hi => (hp.2.2.2.2.2.2.2.2 i hi).1.comp hCtx.cont_β hβ_sub
    have hc_phiV : ∀ i ∈ centralModes, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0) (Icc s₀ S) :=
      fun i hi => (hp.2.2.2.2.2.2.2.2 i hi).2.comp hCtx.cont_β hβ_sub
    constructor
    · refine ((((hc_χ.mul (((hc_q.mul (continuousOn_const (c := ν))).mul hc_F).sub (hp.1.comp hCtx.cont_β hβ_sub))).add
        (hc_b.mul (hp.2.2.1.comp hCtx.cont_β hβ_sub))).sub
        (hqw_cont.mul (hc_phiU .weak (by simp [centralModes])))).sub
        (hqa_cont.mul (hc_phiU .amp (by simp [centralModes])))).congr fun t ht => ?_
      have htβ := hβ_min_all t ht
      simp only [Ru_fn, qw, qa, htβ, ↓reduceDIte, ChartState.remRu, ChartState.augUu, ChartState.cutVu, ChartState.rawZu,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair]
      rfl
    · refine ((((hc_χ.mul (((hc_q.mul (hc_T.sub hc_Θ)).sub (hp.2.1.comp hCtx.cont_β hβ_sub)).add hc_Wh)).add
        (hc_b.mul (hp.2.2.2.1.comp hCtx.cont_β hβ_sub))).sub
        (hqw_cont.mul (hc_phiV .weak (by simp [centralModes])))).sub
        (hqa_cont.mul (hc_phiV .amp (by simp [centralModes])))).congr fun t ht => ?_
      have htβ := hβ_min_all t ht
      simp only [Rv_fn, qw, qa, htβ, ↓reduceDIte, ChartState.remRv, ChartState.augUv, ChartState.cutVv, ChartState.rawZv,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair]
      rfl
  have hR_env : ∃ M : ℝ, ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru_fn t x| + |Rv_fn t x| ≤ M * (1 + x) ^ 4 := by
    have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMh s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)
    have hMqa0 : 0 ≤ Mqa := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMqa s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)
    have hMqw0 : 0 ≤ Mqw := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMqw s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)
    set Mq : ℝ := β_hi / y.K t_Kmin
    set Mb_sc : ℝ := (Real.exp (2 * Mh) + 1) / 2
    set MΘ : ℝ := (β_hi / ((ρ : ℝ) * y.K t_Kmin)) ^ (1 / ((ρ : ℝ) - 1)) + 1
    set MWh : ℝ := 2 * Real.log (β_hi + 2) + 2 * Real.log (Real.log (β_hi + 2) + 2) + 2 * Mh + 10
    have hMq0 : 0 ≤ Mq := by positivity
    have hMb_sc0 : 0 ≤ Mb_sc := by positivity
    have hMΘ0 : 0 ≤ MΘ := by positivity
    have hMWh0 : 0 ≤ MWh := by
      have l1 : 0 ≤ Real.log (β_hi + 2) := Real.log_nonneg (by linarith only [hβ_hi0])
      have l2 : 0 ≤ Real.log (Real.log (β_hi + 2) + 2) := Real.log_nonneg (by linarith only [l1])
      linarith only [l1, l2, hMh0]
    refine ⟨Mq * ν * Mb + Mq * (Mb + MΘ) + MWh + (2 * (1 + Mb_sc) + Mqw + Mqa) * Mprof, fun t ht x hx => ?_⟩
    have htβ := hβ_min_all t ht
    have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith only [hx])
    have hχ1 : |χ ((y.state t).lam ρ * x)| ≤ 1 := by
      rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
    have hqt : 0 < (y.state t).q ∧ (y.state t).q ≤ Mq :=
      ⟨hCtx.q_pos ht, div_le_div₀ hβ_hi0.le (hβmax_is ht) hKmin0 (hKmin_is ht)⟩
    have hht : |y.h t| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh t ht
    have hbt : |(y.state t).b| ≤ Mb_sc := by
      unfold ChartState.b
      have hA := Real.exp_le_exp.mpr (show 2 * y.h t ≤ 2 * Mh by linarith only [(abs_le.mp hht).2])
      rw [abs_div, abs_two]
      change |Real.exp (2 * y.h t) - 1| / 2 ≤ (Real.exp (2 * Mh) + 1) / 2
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith only [hA])) two_pos.le
    have hΘt : 0 < (y.state t).Theta ρ ∧ (y.state t).Theta ρ ≤ MΘ := by
      refine ⟨hCtx.Theta_pos hρ ht, ?_⟩
      unfold ChartState.Theta
      have h1 := div_le_div₀ hβ_hi0.le (hβmax_is ht) (mul_pos hρ0 hKmin0) (mul_le_mul_of_nonneg_left (hKmin_is ht) hρ0.le)
      have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith only [hρ2]
      have h2 := Real.rpow_le_rpow (div_nonneg (by linarith only [hCtx.β_gt_one t ht]) (mul_pos hρ0 (hCtx.K_pos t ht)).le)
        h1 (show (0 : ℝ) ≤ 1 / ((ρ : ℝ) - 1) by positivity)
      change (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) ≤ _; linarith only [h2]
    have hWht : |(y.state t).Wh| ≤ MWh := by
      unfold ChartState.Wh calW
      have hβ2 : 2 ≤ y.β t := hβ_2_all t ht
      have hl1 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hβ2])
      have hβle_hi : y.β t ≤ β_hi := hβmax_is ht
      have hl2 : Real.log (y.β t) ≤ Real.log (β_hi + 2) :=
        Real.log_le_log (by linarith only [hβ2]) (by linarith only [hβle_hi])
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (y.β t) := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.exp_one_lt_d9; nlinarith only [hsq, this, Real.exp_pos (1 / 2 : ℝ)]
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hβ2); rwa [Real.log_exp] at this
      have hl3 : -1 ≤ Real.log (Real.log (y.β t)) := by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith only [Real.exp_one_gt_d9]
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hlog2); rwa [Real.log_exp] at this
      have hl4 : Real.log (Real.log (y.β t)) ≤ Real.log (Real.log (β_hi + 2) + 2) :=
        Real.log_le_log (by linarith only [hlog2]) (by linarith only [hl2])
      have hht' := abs_le.mp hht
      change |2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t| ≤ _
      rw [abs_le]; constructor <;> linarith only [hl1, hl2, hl3, hl4, hht'.1, hht'.2]
    have hFT := hMb (y.τ t) ⟨(hCtx.τ_mem t ht).1, hCtx.strictMonoOn_τ.monotoneOn ht ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩ ht.2⟩ ((y.state t).lam ρ * x)
    obtain ⟨hpr1, hpr2⟩ := hMprof (y.β t) (hβ_sub t ht) x hx
    have hphw := hpr2 htβ .weak (by simp [centralModes])
    have hpha := hpr2 htβ .amp (by simp [centralModes])
    have hqwt : |(y.state t).modeQ PF ρ χ F T htβ .weak| ≤ Mqw := by
      have := hMqw t ht; simp only [qw, htβ, ↓reduceDIte, Real.norm_eq_abs] at this; exact this
    have hqat : |(y.state t).modeQ PF ρ χ F T htβ .amp| ≤ Mqa := by
      have := hMqa t ht; simp only [qa, htβ, ↓reduceDIte, Real.norm_eq_abs] at this; exact this
    have hf : |profF ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith only [hpr1, abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hw : |profW ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith only [hpr1, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaU : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith only [hpr1, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaV : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith only [hpr1, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hRu_bd : |Ru_fn t x| ≤ (Mq * ν * Mb + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        Mqw * |(PF.five (y.β t) htβ).phiU .weak x| + Mqa * |(PF.five (y.β t) htβ).phiU .amp x| := by
      have hRu_eq : Ru_fn t x =
          χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
            (y.state t).b * refFaU ν (y.β t) x -
            (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x -
            (y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiU .amp x := by
        simp only [Ru_fn, htβ, ↓reduceDIte, ChartState.remRu, ChartState.augUu, ChartState.cutVu, ChartState.rawZu]; rfl
      rw [hRu_eq]
      have t1 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
        (y.state t).b * refFaU ν (y.β t) x - (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x)
        ((y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiU .amp x)
      have t2 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
        (y.state t).b * refFaU ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x)
      have t3 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x))
        ((y.state t).b * refFaU ν (y.β t) x)
      rw [abs_mul] at t1 t2; rw [abs_mul, abs_mul] at t3
      have h2 : |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤
          Mq * ν * Mb + Mprof * (1 + x) ^ 4 := by
        have s1 := abs_sub ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x)) (profF ν (y.β t) x)
        rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0] at s1
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le) hFT.1 (abs_nonneg _) (by positivity)
        linarith only [s1, hm, hf]
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaU (abs_nonneg _) hMb_sc0
      have h5 : Mq * ν * Mb ≤ Mq * ν * Mb * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h1x
      have h6 := mul_le_mul_of_nonneg_right hqwt (abs_nonneg ((PF.five (y.β t) htβ).phiU .weak x))
      have h7 := mul_le_mul_of_nonneg_right hqat (abs_nonneg ((PF.five (y.β t) htβ).phiU .amp x))
      have hd : Mq * ν * Mb * (1 + x) ^ 4 + Mprof * (1 + x) ^ 4 + Mb_sc * (Mprof * (1 + x) ^ 4) =
          (Mq * ν * Mb + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 := by ring
      linarith only [t1, t2, t3, h3, h4, h5, h6, h7, hd]
    have hRv_bd : |Rv_fn t x| ≤ (Mq * (Mb + MΘ) + MWh + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        Mqw * |(PF.five (y.β t) htβ).phiV .weak x| + Mqa * |(PF.five (y.β t) htβ).phiV .amp x| := by
      have hRv_eq : Rv_fn t x =
          χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
            (y.state t).b * refFaV ν (y.β t) x -
            (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x -
            (y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiV .amp x := by
        simp only [Rv_fn, htβ, ↓reduceDIte, ChartState.remRv, ChartState.augUv, ChartState.cutVv, ChartState.rawZv]; rfl
      rw [hRv_eq]
      have t1 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
        (y.state t).b * refFaV ν (y.β t) x - (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x)
        ((y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiV .amp x)
      have t2 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
        (y.state t).b * refFaV ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x)
      have t3 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh))
        ((y.state t).b * refFaV ν (y.β t) x)
      rw [abs_mul] at t1 t2; rw [abs_mul, abs_mul] at t3
      have h2 : |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤
          Mq * (Mb + MΘ) + MWh + Mprof * (1 + x) ^ 4 := by
        have s1 := abs_add_le ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x) (y.state t).Wh
        have s2 := abs_sub ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ)) (profW ν (y.β t) x)
        rw [abs_mul, abs_of_pos hqt.1] at s2
        have s3 := abs_sub (T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).Theta ρ)
        rw [abs_of_pos hΘt.1] at s3
        have hm := mul_le_mul hqt.2 (show |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ Mb + MΘ by linarith only [s3, hFT.2, hΘt.2]) (abs_nonneg _) hMq0
        linarith only [s1, s2, hm, hw, hWht]
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaV (abs_nonneg _) hMb_sc0
      have h5 : Mq * (Mb + MΘ) + MWh ≤ (Mq * (Mb + MΘ) + MWh) * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h1x
      have h6 := mul_le_mul_of_nonneg_right hqwt (abs_nonneg ((PF.five (y.β t) htβ).phiV .weak x))
      have h7 := mul_le_mul_of_nonneg_right hqat (abs_nonneg ((PF.five (y.β t) htβ).phiV .amp x))
      have hd : (Mq * (Mb + MΘ) + MWh) * (1 + x) ^ 4 + Mprof * (1 + x) ^ 4 + Mb_sc * (Mprof * (1 + x) ^ 4) =
          (Mq * (Mb + MΘ) + MWh + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 := by ring
      linarith only [t1, t2, t3, h3, h4, h5, h6, h7, hd]
    have hw_sum := mul_le_mul_of_nonneg_left hphw hMqw0
    have ha_sum := mul_le_mul_of_nonneg_left hpha hMqa0
    have hd_tot : (Mq * ν * Mb + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        (Mq * (Mb + MΘ) + MWh + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        Mqw * (Mprof * (1 + x) ^ 4) + Mqa * (Mprof * (1 + x) ^ 4) =
        (Mq * ν * Mb + Mq * (Mb + MΘ) + MWh + (2 * (1 + Mb_sc) + Mqw + Mqa) * Mprof) * (1 + x) ^ 4 := by ring
    linarith only [hRu_bd, hRv_bd, hw_sum, ha_sum, hd_tot]
  have hc_a : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
    exact ha'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ := hsharp (y.β t) (hβ_sh_all t ht) ν ⟨hν12, hν1.le⟩
    exact hμ'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ S) :=
    Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)
  have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
    unfold ChartState.speedE chartSpeed
    have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ S) := by
      unfold calWdot
      have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne')
    exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
      ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => (sub_pos.mpr (hCtx.denom_pos t ht)).ne'
  have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := hc_e.add (hc_A.mul hc_μ)
  exact ⟨hR_meas, hR_cont, hR_env, hc_e, hc_ε, hq_cont⟩

/-! ### 3. Right-derivatives of `frameA` and `fastZf` at every `s ∈ [s₀, s₁)` (including `s = s₀`) -/

/-- Exact right-derivative of `frameA j` (`j ∈ frameModes`) and `fastZf` on `Ici s` for every
`s ∈ [s₀, s₁)`, handling both interior points `s₀ < s` (directly from `uc8_exactODE_of`) and the
initial boundary `s = s₀` (via `hasDerivWithinAt_Ici_of_tendsto_Ioo`). -/
private lemma unstable_right_deriv_at {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hunstable : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : S.unstableparamv4_rows_at PF C)
    (hcent : M.centralgraphv4_rows_final PF)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        s₀ ≤ s → s < s₁ →
        β₁ ≤ y.β s → (∀ t ∈ Icc s₀ s, β₁ ≤ y.β t) →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let es := ys.speedE ν ρ
          let εs := ys.eps ν ρ
          let Ss := PF.five (y.β s) hβ
          (∀ j ∈ frameModes,
            HasDerivWithinAt
              (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
              ((Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * ys.frameA PF ρ χ F T hβ j +
                uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j) (Ici s) s) ∧
          HasDerivWithinAt
            (fun t => if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
            ((Ss.eig .fast + εs - es * modeGamma PF (y.β s) .fast) * ys.fastZf PF ρ χ F T hβ +
              uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ) (Ici s) s := by
  have hν23le : 2 / 3 ≤ ν := hν23.le
  obtain ⟨Np₀, _, _, _, _, _, _, _, _, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨_, β_ode, _, h_ode⟩ := uc8_exactODE_final_of PF ρ C χ hunstable hfive hfast hpair hprof hrows
    hν23 hν1 hρ hpν hχ Np₀
  obtain ⟨βrows, _, _, _, _, hrows_cont⟩ := hrows hν23 hν1
  obtain ⟨βrem, _, hrem_all⟩ := remR_and_speed_cont_env PF (C := C) hν23 hν1 hρ hχ hcent
  obtain ⟨βsrc, _, hsrc_all⟩ := sourceGU_cont_env_final PF (C := C) hν23 hν1 hρ hχ hcent
  let βbase : ℝ := max (max (max βmin βprofC) (max β_ode βrows)) (max βrem βsrc)
  have hβbase_min : βmin ≤ βbase := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨βbase + 1, by linarith only [hβbase_min], fun {F₀ T₀ F T τmax y s₀ s s₁} hCtx hF₀ hT₀ hs₀ hs₁ hβs_ge hβ_le hH3 hβ => ?_⟩
  -- Choose `δ > 0` with `s + δ ≤ s₁` so `βbase ≤ y.β t` on `[s, s + δ]` (and thus on `[s₀, s + δ]`)
  have hβ_cont_at : ContinuousWithinAt y.β (Icc s₀ s₁) s := hCtx.cont_β s ⟨hs₀, hs₁.le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousWithinAt_iff.mp hβ_cont_at 1 zero_lt_one
  let δ : ℝ := min ((s₁ - s) / 2) (δ₀ / 2)
  have hδ0 : 0 < δ := lt_min (by linarith only [hs₁]) (by linarith only [hδ₀_pos])
  have hsδ_le : s + δ ≤ s₁ := by linarith only [min_le_left ((s₁ - s) / 2) (δ₀ / 2), hs₁]
  have hsub_cc : Icc s₀ (s + δ) ⊆ Icc s₀ s₁ := fun t ht => ⟨ht.1, ht.2.trans hsδ_le⟩
  have hβ_base_all : ∀ t ∈ Icc s₀ (s + δ), βbase ≤ y.β t := fun t ht => by
    by_cases hts : t ≤ s
    · linarith only [hβ_le t ⟨ht.1, hts⟩]
    · push Not at hts
      have hdist : dist t s < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith only [hts])]
        linarith only [ht.2, min_le_right ((s₁ - s) / 2) (δ₀ / 2), hδ₀_pos]
      have h1 := hδ₀_ball (hsub_cc ht) hdist
      rw [Real.dist_eq] at h1
      linarith only [(abs_lt.mp h1).1, hβs_ge]
  have hCtx' : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ (s + δ) :=
    ⟨by linarith only [hs₀, hδ0], hCtx.sol, hCtx.even_F, hCtx.even_T, hCtx.nonneg_F, hCtx.nonneg_T,
     fun t ht => hCtx.τ_mem t (hsub_cc ht),
     fun t ht => hCtx.β_gt_one t (hsub_cc ht),
     fun t ht => hCtx.K_pos t (hsub_cc ht),
     fun t ht => hCtx.denom_pos t (hsub_cc ht),
     fun t ht => (hCtx.deriv_β t (hsub_cc ht)).mono hsub_cc,
     fun t ht => (hCtx.deriv_K t (hsub_cc ht)).mono hsub_cc,
     fun t ht => (hCtx.deriv_τ t (hsub_cc ht)).mono hsub_cc,
     hCtx.contDiff_h.mono hsub_cc⟩
  have hH3' : ExactGaugeH3On PF ρ χ F T y (Icc s₀ (s + δ)) s₀ (s + δ) :=
    ⟨fun t ht => hH3.1 t (hsub_cc ht), fun t ht hβt => hH3.2.1 t (hsub_cc ht) hβt,
     fun t ht hβt => (hH3.2.2.1 t (hsub_cc ht) hβt).mono hsub_cc, hH3.2.2.2⟩
  have hβ_min_all : ∀ t ∈ Icc s₀ (s + δ), βmin ≤ y.β t := fun t ht => hβbase_min.trans (hβ_base_all t ht)
  have hβ_profC_all : ∀ t ∈ Icc s₀ (s + δ), βprofC ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_ode_all : ∀ t ∈ Icc s₀ (s + δ), β_ode ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_rows_all : ∀ t ∈ Icc s₀ (s + δ), βrows ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_rem_all : ∀ t ∈ Icc s₀ (s + δ), βrem ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβ_base_all t ht)
  have hβ_src_all : ∀ t ∈ Icc s₀ (s + δ), βsrc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβ_base_all t ht)
  have hβ_ode_H1 : ∀ t ∈ Icc s₀ (s + δ), β_ode ≤ y.β t ∧
      (Np₀.eval (refA ν (y.β t)))⁻¹ ≤ refP ν (y.β t) * gw (refA ν (y.β t)) 1 := fun t ht =>
    ⟨hβ_ode_all t ht, (hprofC_all (y.β t) (hβ_min_all t ht) (hβ_profC_all t ht)).1.1.1⟩
  have hh'_eq : ∀ t ∈ Icc s₀ (s + δ),
      derivWithin y.h (Icc s₀ (s + δ)) t = derivWithin y.h (Icc s₀ s₁) t := fun t ht =>
    (hCtx.hasDerivWithinAt_h (hsub_cc ht) |>.mono hsub_cc).derivWithin (uniqueDiffOn_Icc (by linarith only [hs₀, hδ0]) t ht)
  have hcVel_eq : ∀ t ∈ Icc s₀ (s + δ),
      y.cVelOn ν (Icc s₀ (s + δ)) t = y.cVelOn ν (Icc s₀ s₁) t := fun t ht =>
    hCtx.cVelWithin_eq_of_subset le_rfl (by linarith only [hs₀, hδ0]) hsδ_le ht
  have hsrc_eq : ∀ t ∈ Icc s₀ (s + δ),
      y.sourceGU_u' ν ρ χ F T (Icc s₀ (s + δ)) t = y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t ∧
      y.sourceGU_v' ν ρ χ F T (Icc s₀ (s + δ)) t = y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t := fun t ht => by
    constructor
    · funext x; unfold ChartTraj.sourceGU_u' ChartTraj.cutResU'; dsimp only; rw [hh'_eq t ht, hcVel_eq t ht]
    · funext x; unfold ChartTraj.sourceGU_v' ChartTraj.cutResV'; dsimp only; rw [hh'_eq t ht, hcVel_eq t ht]
  have hFF_eq : ∀ j ∈ frameModes,
      uc8ForcingFrame PF ρ χ F T y (Icc s₀ (s + δ)) s hβ j =
      uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j := fun j _ => by
    unfold uc8ForcingFrame uc8PsiHNat
    rw [(hsrc_eq s ⟨hs₀, by linarith only [hδ0]⟩).1, (hsrc_eq s ⟨hs₀, by linarith only [hδ0]⟩).2]
  have hGF_eq : uc8ForcingFast PF ρ χ F T y (Icc s₀ (s + δ)) s hβ =
      uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ := by
    unfold uc8ForcingFast uc8PsiHNat
    rw [(hsrc_eq s ⟨hs₀, by linarith only [hδ0]⟩).1, (hsrc_eq s ⟨hs₀, by linarith only [hδ0]⟩).2]
  rcases lt_or_eq_of_le hs₀ with hs_gt | hs_eq
  · -- Interior case `s₀ < s`: `uc8_exactODE_of` directly gives `HasDerivAt` at `s`!
    have h_at := h_ode F₀ T₀ F T τmax y s₀ (s + δ) hCtx' hβ_ode_H1 hH3' s ⟨hs_gt, by linarith only [hδ0]⟩ hβ
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← hFF_eq j hj]; exact (h_at.1 j hj).hasDerivWithinAt
    · rw [← hGF_eq]; exact h_at.2.1.hasDerivWithinAt
  · -- Boundary case `s = s₀`: apply `hasDerivWithinAt_Ici_of_tendsto_Ioo` on `[s₀, s₀ + δ]`!
    subst hs_eq
    obtain ⟨hR_meas, hR_cont, ⟨MR, hMR⟩, hc_e, hc_ε, hq_cont⟩ := hrem_all hCtx' hβ_rem_all
    obtain ⟨hsrc_meas, hsrc_cont, ⟨Msrc, hMsrc⟩⟩ := hsrc_all hCtx' hF₀ hT₀ hβ_src_all
    obtain ⟨hcont_eig, hcont_kap, hcont_gam, hcont_pd, hcont_psi, hlim_src, hlim_Ldot⟩ :=
      hrows_cont s₀ (s₀ + δ) y.β hCtx'.s₀_lt_s₁ hCtx'.cont_β hβ_rows_all
    have hnhds_sub : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc s₀ (s₀ + δ)) →
        Tendsto g (𝓝[>] s₀) (𝓝 (g s₀)) := fun {g} hg => by
      have hmem : Icc s₀ (s₀ + δ) ∈ 𝓝[>] s₀ := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (s₀ + δ), isOpen_Iio, show s₀ < s₀ + δ by linarith only [hδ0], fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
      exact (hg s₀ ⟨le_rfl, by linarith only [hδ0]⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    let Ru_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0
    let Rv_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0
    let qw : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
    let qa : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
    have hqw_c := hq_cont .weak (by simp [centralModes])
    have hqa_c := hq_cont .amp (by simp [centralModes])
    have hsrc_lim : ∀ j ∈ unstableModes,
        Tendsto (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) else 0)
          (𝓝[>] s₀)
          (𝓝 ((PF.five (y.β s₀) hβ).psiFn j (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀))) := fun j hj =>
      hlim_src (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ))) (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)))
        hsrc_meas (fun x hx => ⟨hnhds_sub (hsrc_cont x hx).1, hnhds_sub (hsrc_cont x hx).2⟩)
        ⟨δ, Msrc, 4, hδ0, le_rfl, hMsrc⟩ hβ j hj
    have hLdot_lim : ∀ j ∈ unstableModes,
        Tendsto (fun t => if ht : βmin ≤ y.β t then modeLdotSjR PF (y.β t) ht j (Ru_fn t) (Rv_fn t) else 0)
          (𝓝[>] s₀) (𝓝 (modeLdotSjR PF (y.β s₀) hβ j (Ru_fn s₀) (Rv_fn s₀))) := fun j hj =>
      hlim_Ldot Ru_fn Rv_fn hR_meas hR_cont ⟨MR, 4, hMR⟩ hβ j hj
    have hRu0 : Ru_fn s₀ = (y.state s₀).remRu PF ρ χ F T hβ := funext fun x => by simp [Ru_fn, hβ]
    have hRv0 : Rv_fn s₀ = (y.state s₀).remRv PF ρ χ F T hβ := funext fun x => by simp [Rv_fn, hβ]
    constructor
    · intro j hj
      have hj_unst : j ∈ unstableModes := by
        simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        rcases hj with rfl | rfl <;> simp
      let aj : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0
      have haj_cont : ContinuousOn aj (Icc s₀ (s₀ + δ)) := by
        have hc := hcont_psi Ru_fn Rv_fn hR_meas hR_cont ⟨MR, 4, hMR⟩ j hj_unst
        refine hc.congr fun t ht => ?_
        have htβ := hβ_min_all t ht
        have hRu_t : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
        have hRv_t : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
        dsimp only [aj, ChartState.frameA]
        simp only [htβ, ↓reduceDIte, hRu_t, hRv_t]
        change (PF.five (y.β t) htβ).pinCoeff j * _ = _
        rw [pinCoeff_frame_eq_one (PF.five (y.β t) htβ) hj, one_mul]; rfl
      let aj' : ℝ → ℝ := fun t =>
        ((if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).eig j else 0) + (y.state t).eps ν ρ +
          (y.state t).speedE ν ρ * (if ht : βmin ≤ y.β t then uc8Kappa PF (y.β t) ht j else 0)) * aj t +
        ((if ht : βmin ≤ y.β t then
            (PF.five (y.β t) ht).psiFn j (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
              (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) else 0) -
          (y.state t).speedE ν ρ *
            (qw t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn j (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak) else 0) +
             qa t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn j (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp) else 0)) +
          (y.state t).speedE ν ρ * (if ht : βmin ≤ y.β t then modeLdotSjR PF (y.β t) ht j (Ru_fn t) (Rv_fn t) else 0))
      have haj'_lim : Tendsto aj' (𝓝[>] s₀)
          (𝓝 (((PF.five (y.β s₀) hβ).eig j + (y.state s₀).eps ν ρ +
              (y.state s₀).speedE ν ρ * uc8Kappa PF (y.β s₀) hβ j) * (y.state s₀).frameA PF ρ χ F T hβ j +
            uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s₀ hβ j)) := by
        have h1 := (((hnhds_sub (hcont_eig j hj_unst)).add (hnhds_sub hc_ε)).add
          ((hnhds_sub hc_e).mul (hnhds_sub (hcont_kap j hj)))).mul (hnhds_sub haj_cont)
        have h2 := ((hsrc_lim j hj_unst).sub ((hnhds_sub hc_e).mul
          (((hnhds_sub hqw_c).mul (hnhds_sub (hcont_pd j hj_unst .weak (by simp [centralModes])))).add
           ((hnhds_sub hqa_c).mul (hnhds_sub (hcont_pd j hj_unst .amp (by simp [centralModes]))))))).add
          ((hnhds_sub hc_e).mul (hLdot_lim j hj_unst))
        convert h1.add h2 using 2
        rw [← hFF_eq j hj]; unfold uc8ForcingFrame uc8PsiHNat centralModes
        dsimp only
        rw [pinCoeff_frame_eq_one (PF.five (y.β s₀) hβ) hj, one_mul, Finset.sum_pair (by decide)]
        simp only [aj, hβ, ↓reduceDIte, hRu0, hRv0]
      refine hasDerivWithinAt_Ici_of_tendsto_Ioo hCtx'.s₀_lt_s₁ haj_cont (fun t ht => ?_) haj'_lim
      have ht_cc := Ioo_subset_Icc_self ht
      have htβ := hβ_min_all t ht_cc
      have h_at := (h_ode F₀ T₀ F T τmax y s₀ (s₀ + δ) hCtx' hβ_ode_H1 hH3' t ht htβ).1 j hj
      refine h_at.congr_deriv ?_
      have hRu_t : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
      have hRv_t : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
      unfold uc8ForcingFrame uc8PsiHNat centralModes
      dsimp only
      rw [pinCoeff_frame_eq_one (PF.five (y.β t) htβ) hj, one_mul, Finset.sum_pair (by decide)]
      simp only [aj', aj, qw, qa, htβ, ↓reduceDIte, hRu_t, hRv_t]
    · -- Fast coordinate `fastZf`
      let zf : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0
      have hzf_cont : ContinuousOn zf (Icc s₀ (s₀ + δ)) := by
        have hc := hcont_psi Ru_fn Rv_fn hR_meas hR_cont ⟨MR, 4, hMR⟩ .fast (by simp [unstableModes])
        refine hc.congr fun t ht => ?_
        have htβ := hβ_min_all t ht
        have hRu_t : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
        have hRv_t : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
        dsimp only [zf, ChartState.fastZf]
        simp only [htβ, ↓reduceDIte, hRu_t, hRv_t]
        rfl
      let zf' : ℝ → ℝ := fun t =>
        ((if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).eig .fast else 0) + (y.state t).eps ν ρ -
          (y.state t).speedE ν ρ * modeGamma PF (y.β t) .fast) * zf t +
        ((if ht : βmin ≤ y.β t then
            (PF.five (y.β t) ht).psiFn .fast (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
              (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) else 0) -
          (y.state t).speedE ν ρ *
            (qw t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn .fast (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak) else 0) +
             qa t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn .fast (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp) else 0)) +
          (y.state t).speedE ν ρ * (if ht : βmin ≤ y.β t then modeLdotSjR PF (y.β t) ht .fast (Ru_fn t) (Rv_fn t) else 0))
      have hzf'_lim : Tendsto zf' (𝓝[>] s₀)
          (𝓝 (((PF.five (y.β s₀) hβ).eig .fast + (y.state s₀).eps ν ρ -
              (y.state s₀).speedE ν ρ * modeGamma PF (y.β s₀) .fast) * (y.state s₀).fastZf PF ρ χ F T hβ +
            uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s₀ hβ)) := by
        have h1 := (((hnhds_sub (hcont_eig .fast (by simp [unstableModes]))).add (hnhds_sub hc_ε)).sub
          ((hnhds_sub hc_e).mul (hnhds_sub hcont_gam))).mul (hnhds_sub hzf_cont)
        have h2 := ((hsrc_lim .fast (by simp [unstableModes])).sub ((hnhds_sub hc_e).mul
          (((hnhds_sub hqw_c).mul (hnhds_sub (hcont_pd .fast (by simp [unstableModes]) .weak (by simp [centralModes])))).add
           ((hnhds_sub hqa_c).mul (hnhds_sub (hcont_pd .fast (by simp [unstableModes]) .amp (by simp [centralModes]))))))).add
          ((hnhds_sub hc_e).mul (hLdot_lim .fast (by simp [unstableModes])))
        convert h1.add h2 using 2
        rw [← hGF_eq]; unfold uc8ForcingFast uc8PsiHNat centralModes
        dsimp only
        rw [Finset.sum_pair (by decide)]
        simp only [zf, hβ, ↓reduceDIte, hRu0, hRv0]
      refine hasDerivWithinAt_Ici_of_tendsto_Ioo hCtx'.s₀_lt_s₁ hzf_cont (fun t ht => ?_) hzf'_lim
      have ht_cc := Ioo_subset_Icc_self ht
      have htβ := hβ_min_all t ht_cc
      have h_at := (h_ode F₀ T₀ F T τmax y s₀ (s₀ + δ) hCtx' hβ_ode_H1 hH3' t ht htβ).2.1
      refine h_at.congr_deriv ?_
      have hRu_t : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
      have hRv_t : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
      unfold uc8ForcingFast uc8PsiHNat centralModes
      dsimp only
      rw [Finset.sum_pair (by decide)]
      simp only [zf', zf, qw, qa, htβ, ↓reduceDIte, hRu_t, hRv_t]

/-! ### 4. Proof of `#50 uc8:outgoing` (`uc8_outgoing_of`) [D4 PRIORITY] -/

/-- Pure algebraic domination lemma for the frame outgoing coordinates (`j ∈ frameModes`),
factoring all `PosPoly`/rpow arithmetic out of `uc8_outgoing_of` to keep kernel `whnf` tiny. -/
private lemma outgoing_frame_dom {ν : ℝ} {ρ : ℕ}
    {M₀ Np₀ Nkap Nforc : PosPoly} {sp : SharpTubeParams}
    {ce_hi cBlo cM0 c_eμ Crb eps_min : ℝ}
    (hp1 : 1 < pExp ρ) (hp32 : pExp ρ < 3 / 2)
    (hce_hi : 0 < ce_hi) (hcBlo_pos : 0 < cBlo) (hcM0_pos : 0 < cM0)
    (hc_eμ_pos : 0 < c_eμ) (hCrb_pos : 0 < Crb) (heps_min_pos : 0 < eps_min)
    {β a P μ e ε B Δ Δb calS lam kap rb Fval epsj : ℝ}
    (hβ1 : 1 ≤ β) (hβpos : 0 < β) (ha1 : 1 ≤ a) (ha0 : 0 < a)
    (hP0 : 0 < P) (hP_ub : P ≤ 2 * β * a)
    (hμ_ub : μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ))
    (he_nn : 0 ≤ e) (he_ub : e ≤ ce_hi * a * β ^ (-pExp ρ)) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 2 * (e + μ))
    (hc_eμ_eq : c_eμ = ce_hi + 1024)
    (hBlo : cBlo * β ^ pExp ρ ≤ B) (hBpos : 0 < B)
    (hΔpos : 0 < Δ) (hΔ_le1 : Δ ≤ 1) (hΔ_eq : Δ = M₀.eval a * β ^ (1 - pExp ρ))
    (hΔinv_le : Δ⁻¹ ≤ cM0 * β ^ (pExp ρ - 1))
    (hcalS_eq : calS = Δ + P * Δ ^ 2) (hΔb_pos : 0 < Δb)
    (hμ0 : 0 < μ) (heps_ge : eps_min ≤ epsj)
    (hlam_lo : 9 / 10 * a ≤ lam)
    (hkap_bd : |kap| ≤ Nkap.eval a * P) (hrb_bd : |rb| ≤ Crb)
    (hF_bd : |Fval| ≤ Nforc.eval a * frameVarpi ν β lam Np₀ * P ^ (omega0 ρ) *
      (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a * a * Δb)
    (hϖ_nn : 0 ≤ frameVarpi ν β lam Np₀)
    (hϖP_le : frameVarpi ν β lam Np₀ * P ^ (omega0 ρ) ≤
      2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)))
    (hkap_sm : (2 * ce_hi * ((1 + a) ^ 2 * Nkap.eval a) + ce_hi * Crb * (1 + a)) * β ^ (-(pExp ρ - 1)) ≤ 1 / 5)
    (hfr_sm : (2 * eps_min⁻¹ * (Nforc.eval a * (Np₀.eval a * ((1 + a) *
      ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
        2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * sp.frakC a))))) *
      β ^ (-((5 / 8 : ℝ) * (pExp ρ - 1))) ≤ 1 / 5) :
    e * |kap| + e * |rb| + |Fval| / (epsj * Δb) ≤ lam / 2 := by
  have _ := hp1
  have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hepsj : 0 < epsj := lt_of_lt_of_le heps_min_pos heps_ge
  have hβ_m1 : β ^ (-1 : ℝ) ≤ β ^ (-(pExp ρ - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp32])
  have hβ_m12 : β ^ (-(1 / 2 : ℝ)) ≤ β ^ (-(pExp ρ - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp32])
  have hβ_mp : β ^ (-pExp ρ) ≤ β ^ (-(pExp ρ - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
  have hA1 : a ≤ 1 + a := by linarith only
  have hA2 : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ ha0.le hA1 2
  have hA3 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha0.le hA1 3
  have heμ_ub : e + μ ≤ c_eμ * a ^ 3 * β ^ (-pExp ρ) := by
    have ha_le_a3 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
    have he' : e ≤ ce_hi * a ^ 3 * β ^ (-pExp ρ) :=
      he_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_a3 hce_hi.le) (Real.rpow_nonneg hβpos.le _))
    rw [hc_eμ_eq]; linarith only [he', hμ_ub]
  have hBΔ_inv : (B * Δ)⁻¹ ≤ cBlo⁻¹ * cM0 * β ^ (-(pExp ρ - 1)) := by
    have hBinv : B⁻¹ ≤ cBlo⁻¹ * β ^ (-pExp ρ) := by
      have h1 := inv_anti₀ (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβpos _)) hBlo
      rw [mul_inv, ← Real.rpow_neg hβpos.le] at h1; exact h1
    calc (B * Δ)⁻¹ = B⁻¹ * Δ⁻¹ := mul_inv B Δ
      _ ≤ (cBlo⁻¹ * β ^ (-pExp ρ)) * (cM0 * β ^ (pExp ρ - 1)) :=
          mul_le_mul hBinv hΔinv_le (inv_nonneg.mpr hΔpos.le) (by positivity)
      _ = cBlo⁻¹ * cM0 * (β ^ (-pExp ρ) * β ^ (pExp ρ - 1)) := by ring
      _ = cBlo⁻¹ * cM0 * β ^ (-1 : ℝ) := by rw [← Real.rpow_add hβpos]; congr 2; ring
      _ ≤ cBlo⁻¹ * cM0 * β ^ (-(pExp ρ - 1)) := mul_le_mul_of_nonneg_left hβ_m1 (by positivity)
  have hsqP_ub : √P ≤ 2 * a * β ^ (1 / 2 : ℝ) := by
    have hsq : P ≤ (2 * a * β ^ (1 / 2 : ℝ)) ^ 2 := by
      have h1 : (2 * a * β ^ (1 / 2 : ℝ)) ^ 2 = 4 * a ^ 2 * β := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (β ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβpos.le]
        norm_num
      have h2 : 2 * β * a ≤ 4 * a ^ 2 * β := by
        have h := mul_le_mul_of_nonneg_right (show 2 * a ≤ 4 * a ^ 2 by nlinarith only [ha1]) hβpos.le
        linarith only [h]
      rw [h1]; linarith only [hP_ub, h2]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  have hbr_fr : Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε ≤
      (M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
        2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * β ^ (-(pExp ρ - 1)) := by
    have ht1 : Δ = M₀.eval a * β ^ (-(pExp ρ - 1)) := by rw [hΔ_eq]; congr 2; ring
    have ht3 : (e + μ) * √P / Δ ≤ 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) * β ^ (-(pExp ρ - 1)) := by
      calc (e + μ) * √P / Δ = ((e + μ) * √P) * Δ⁻¹ := div_eq_mul_inv _ _
        _ ≤ ((c_eμ * a ^ 3 * β ^ (-pExp ρ)) * (2 * a * β ^ (1 / 2 : ℝ))) * (cM0 * β ^ (pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul heμ_ub hsqP_ub hsqP0.le (by positivity)) hΔinv_le
              (inv_nonneg.mpr hΔpos.le) (by positivity)
        _ = 2 * c_eμ * cM0 * (a * a ^ 3) * (β ^ (-pExp ρ) * β ^ (1 / 2 : ℝ) * β ^ (pExp ρ - 1)) := by ring
        _ = 2 * c_eμ * cM0 * (a * a ^ 3) * β ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 2; ring
        _ ≤ 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hA1 hA3 (by positivity) (by positivity)) (by positivity))
              hβ_m12 (Real.rpow_nonneg hβpos.le _) (by positivity)
    have ht4 : e * P ≤ 2 * ce_hi * (1 + a) ^ 2 * β ^ (-(pExp ρ - 1)) := by
      calc e * P ≤ (ce_hi * a * β ^ (-pExp ρ)) * (2 * β * a) := mul_le_mul he_ub hP_ub hP0.le (by positivity)
        _ = 2 * ce_hi * a ^ 2 * (β ^ (-pExp ρ) * β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * ce_hi * a ^ 2 * β ^ (-(pExp ρ - 1)) := by rw [← Real.rpow_add hβpos]; congr 2; ring
        _ ≤ 2 * ce_hi * (1 + a) ^ 2 * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by positivity)) (Real.rpow_nonneg hβpos.le _)
    have ht5 : e * calS / Δ ≤ 3 * ce_hi * (1 + a) ^ 2 * β ^ (-(pExp ρ - 1)) := by
      have hSΔ : calS / Δ ≤ 3 * β * a := by
        have heq : calS / Δ = 1 + P * Δ := by rw [hcalS_eq]; field_simp [hΔpos.ne']
        rw [heq]
        have hPΔ : P * Δ ≤ 2 * β * a := (mul_le_of_le_one_right hP0.le hΔ_le1).trans hP_ub
        have h1ba : 1 ≤ β * a := one_le_mul_of_one_le_of_one_le hβ1 ha1
        linarith only [hPΔ, h1ba]
      calc e * calS / Δ = e * (calS / Δ) := mul_div_assoc _ _ _
        _ ≤ (ce_hi * a * β ^ (-pExp ρ)) * (3 * β * a) :=
            mul_le_mul he_ub hSΔ (div_nonneg (by rw [hcalS_eq]; positivity) hΔpos.le) (by positivity)
        _ = 3 * ce_hi * a ^ 2 * (β ^ (-pExp ρ) * β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 3 * ce_hi * a ^ 2 * β ^ (-(pExp ρ - 1)) := by rw [← Real.rpow_add hβpos]; congr 2; ring
        _ ≤ 3 * ce_hi * (1 + a) ^ 2 * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by positivity)) (Real.rpow_nonneg hβpos.le _)
    have ht6 : ε ≤ 2 * c_eμ * (1 + a) ^ 3 * β ^ (-(pExp ρ - 1)) := by
      calc ε ≤ 2 * (e + μ) := hε_le
        _ ≤ 2 * (c_eμ * a ^ 3 * β ^ (-pExp ρ)) := mul_le_mul_of_nonneg_left heμ_ub two_pos.le
        _ = 2 * c_eμ * a ^ 3 * β ^ (-pExp ρ) := by ring
        _ ≤ 2 * c_eμ * (1 + a) ^ 3 * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA3 (by positivity)) hβ_mp (Real.rpow_nonneg hβpos.le _) (by positivity)
    linarith only [ht1, hBΔ_inv, ht3, ht4, ht5, ht6]
  have hkap_term : e * |kap| + e * |rb| ≤ (1 / 5) * a := by
    have hk2 : e * |kap| ≤ 2 * ce_hi * (1 + a) ^ 2 * Nkap.eval a * β ^ (-(pExp ρ - 1)) := by
      calc e * |kap| ≤ (ce_hi * a * β ^ (-pExp ρ)) * (Nkap.eval a * (2 * β * a)) :=
            mul_le_mul he_ub (hkap_bd.trans (mul_le_mul_of_nonneg_left hP_ub (Nkap.eval_nonneg ha0.le)))
              (abs_nonneg _) (by positivity)
        _ = 2 * ce_hi * a ^ 2 * Nkap.eval a * (β ^ (-pExp ρ) * β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * ce_hi * a ^ 2 * Nkap.eval a * β ^ (-(pExp ρ - 1)) := by rw [← Real.rpow_add hβpos]; congr 2; ring
        _ ≤ 2 * ce_hi * (1 + a) ^ 2 * Nkap.eval a * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA2 (by positivity)) (Nkap.eval_nonneg ha0.le))
              (Real.rpow_nonneg hβpos.le _)
    have hrb2 : e * |rb| ≤ ce_hi * Crb * (1 + a) * β ^ (-(pExp ρ - 1)) := by
      calc e * |rb| ≤ (ce_hi * a * β ^ (-pExp ρ)) * Crb := mul_le_mul he_ub hrb_bd (abs_nonneg _) (by positivity)
        _ = ce_hi * Crb * a * β ^ (-pExp ρ) := by ring
        _ ≤ ce_hi * Crb * (1 + a) * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by positivity)) hβ_mp (Real.rpow_nonneg hβpos.le _) (by positivity)
    have hsum : e * |kap| + e * |rb| ≤
        (2 * ce_hi * ((1 + a) ^ 2 * Nkap.eval a) + ce_hi * Crb * (1 + a)) * β ^ (-(pExp ρ - 1)) := by
      linarith only [hk2, hrb2]
    nlinarith only [hsum, hkap_sm, ha1]
  have hF_term : |Fval| / (epsj * Δb) ≤ (1 / 5) * a := by
    have hdiv : |Fval| / (epsj * Δb) ≤
        epsj⁻¹ * (Nforc.eval a * (frameVarpi ν β lam Np₀ * P ^ (omega0 ρ)) *
          (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a * a) := by
      rw [div_le_iff₀ (mul_pos hepsj hΔb_pos)]
      refine hF_bd.trans_eq ?_; field_simp [hepsj.ne', hΔb_pos.ne']
    have heps_inv : epsj⁻¹ ≤ eps_min⁻¹ := inv_anti₀ heps_min_pos heps_ge
    have hcalS_nn : 0 ≤ calS := by rw [hcalS_eq]; positivity
    have hbr_nn : 0 ≤ Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε := by positivity
    have hfrak_nn : 0 ≤ sp.frakC a := by
      unfold SharpTubeParams.frakC
      have := sp.CP.eval_nonneg ha0.le; have := sp.CG.eval_nonneg ha0.le
      have := sp.K1.eval_nonneg ha0.le; have := sp.Xstar.eval_nonneg ha0.le; positivity
    have hstep1 : Nforc.eval a * (frameVarpi ν β lam Np₀ * P ^ (omega0 ρ)) *
        (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) ≤
        Nforc.eval a * (2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1))) *
          ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
            2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * β ^ (-(pExp ρ - 1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hϖP_le (Nforc.eval_nonneg ha0.le)) hbr_fr hbr_nn
        (mul_nonneg (Nforc.eval_nonneg ha0.le) (by have := Np₀.eval_nonneg ha0.le; positivity))
    have hstep2 : epsj⁻¹ * (Nforc.eval a * (frameVarpi ν β lam Np₀ * P ^ (omega0 ρ)) *
        (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a * a) ≤
        ((2 * eps_min⁻¹ * (Nforc.eval a * (Np₀.eval a * ((1 + a) *
          ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
            2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * sp.frakC a))))) *
          β ^ (-((5 / 8 : ℝ) * (pExp ρ - 1)))) * a := by
      calc epsj⁻¹ * (Nforc.eval a * (frameVarpi ν β lam Np₀ * P ^ (omega0 ρ)) *
            (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a * a)
          ≤ eps_min⁻¹ * (Nforc.eval a * (2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1))) *
              ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
                2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * β ^ (-(pExp ρ - 1))) *
              sp.frakC a * a) :=
            mul_le_mul heps_inv (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 hfrak_nn) ha0.le)
              (by have := Nforc.eval_nonneg ha0.le; positivity) (inv_nonneg.mpr heps_min_pos.le)
        _ = (2 * eps_min⁻¹ * (Nforc.eval a * (Np₀.eval a * ((1 + a) *
              ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
                2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * sp.frakC a)))) *
              (β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) * β ^ (-(pExp ρ - 1)))) * a := by ring
        _ = _ := by rw [← Real.rpow_add hβpos]; congr 3; ring
    exact hdiv.trans (hstep2.trans (mul_le_mul_of_nonneg_right hfr_sm ha0.le))
  linarith only [hkap_term, hF_term, hlam_lo, ha0]

/-- Pure algebraic domination lemma for the fast outgoing coordinate. -/
private lemma outgoing_fast_dom {ρ : ℕ}
    {M₀ Nfast Nforc : PosPoly} {sp : SharpTubeParams}
    {Ω₁ ce_hi cBlo cM0 c_eμ Crf : ℝ}
    (hp1 : 1 < pExp ρ) (hp32 : pExp ρ < 3 / 2)
    (hΩ₁ : 0 < Ω₁) (hce_hi : 0 < ce_hi) (hcBlo_pos : 0 < cBlo) (hcM0_pos : 0 < cM0)
    (hc_eμ_pos : 0 < c_eμ) (hCrf_pos : 0 < Crf)
    {β a P μ e B Δ calS lam gam rf Fval : ℝ}
    (hβ1 : 1 ≤ β) (hβpos : 0 < β) (ha1 : 1 ≤ a) (ha0 : 0 < a)
    (hP1 : 1 ≤ P) (hP0 : 0 < P)
    (hμ_ub : μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ))
    (he_ub : e ≤ ce_hi * a * β ^ (-pExp ρ)) (hc_eμ_eq : c_eμ = ce_hi + 1024)
    (hBlo : cBlo * β ^ pExp ρ ≤ B)
    (hΔpos : 0 < Δ) (hΔ_le1 : Δ ≤ 1) (hΔ_eq : Δ = M₀.eval a * β ^ (1 - pExp ρ))
    (hΔinv_le : Δ⁻¹ ≤ cM0 * β ^ (pExp ρ - 1)) (hcalS_eq : calS = Δ + P * Δ ^ 2)
    (hlamf_lo : (Ω₁ / 2) * P ^ 2 ≤ lam)
    (hgam_bd : |gam| ≤ Nfast.eval a) (hrf_bd : |rf| ≤ Crf)
    (hF_bd : |Fval| ≤ Nforc.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * sp.frakC a * P * Δ)
    (hgam_sm : ce_hi * ((1 + a) * (Nfast.eval a + Crf)) * β ^ (-(pExp ρ - 1)) ≤ Ω₁ / 8)
    (hfa_sm : Nforc.eval a * ((M₀.eval a + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + a) ^ 3 +
      ce_hi * (1 + a) + 2 * ce_hi * (1 + a)) * (sp.frakC a * sp.Pf.eval a)) * β ^ (-(pExp ρ - 1)) ≤ Ω₁ / 8) :
    e * |gam| + e * |rf| + (P / Δ) * |Fval| / sp.Pf.recip a ≤ lam / 2 := by
  have _ := hp1
  have hβ_m1 : β ^ (-1 : ℝ) ≤ β ^ (-(pExp ρ - 1)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp32])
  have hβ_mp : β ^ (-pExp ρ) ≤ β ^ (-(pExp ρ - 1)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
  have hA1 : a ≤ 1 + a := by linarith only
  have hA3 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha0.le hA1 3
  have heμ_ub : e + μ ≤ c_eμ * a ^ 3 * β ^ (-pExp ρ) := by
    have ha_le_a3 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
    have he' : e ≤ ce_hi * a ^ 3 * β ^ (-pExp ρ) :=
      he_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_a3 hce_hi.le) (Real.rpow_nonneg hβpos.le _))
    rw [hc_eμ_eq]; linarith only [he', hμ_ub]
  have hBΔ_inv : (B * Δ)⁻¹ ≤ cBlo⁻¹ * cM0 * β ^ (-(pExp ρ - 1)) := by
    have hBinv : B⁻¹ ≤ cBlo⁻¹ * β ^ (-pExp ρ) := by
      have h1 := inv_anti₀ (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβpos _)) hBlo
      rw [mul_inv, ← Real.rpow_neg hβpos.le] at h1; exact h1
    calc (B * Δ)⁻¹ = B⁻¹ * Δ⁻¹ := mul_inv B Δ
      _ ≤ (cBlo⁻¹ * β ^ (-pExp ρ)) * (cM0 * β ^ (pExp ρ - 1)) :=
          mul_le_mul hBinv hΔinv_le (inv_nonneg.mpr hΔpos.le) (by positivity)
      _ = cBlo⁻¹ * cM0 * (β ^ (-pExp ρ) * β ^ (pExp ρ - 1)) := by ring
      _ = cBlo⁻¹ * cM0 * β ^ (-1 : ℝ) := by rw [← Real.rpow_add hβpos]; congr 2; ring
      _ ≤ cBlo⁻¹ * cM0 * β ^ (-(pExp ρ - 1)) := mul_le_mul_of_nonneg_left hβ_m1 (by positivity)
  have hbr_fa : Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ) ≤
      (M₀.eval a + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + a) ^ 3 + ce_hi * (1 + a) + 2 * ce_hi * (1 + a)) *
        β ^ (-(pExp ρ - 1)) := by
    have ht1 : Δ = M₀.eval a * β ^ (-(pExp ρ - 1)) := by rw [hΔ_eq]; congr 2; ring
    have ht3 : (e + μ) / Δ ≤ c_eμ * cM0 * (1 + a) ^ 3 * β ^ (-(pExp ρ - 1)) := by
      calc (e + μ) / Δ = (e + μ) * Δ⁻¹ := div_eq_mul_inv _ _
        _ ≤ (c_eμ * a ^ 3 * β ^ (-pExp ρ)) * (cM0 * β ^ (pExp ρ - 1)) :=
            mul_le_mul heμ_ub hΔinv_le (inv_nonneg.mpr hΔpos.le) (by positivity)
        _ = c_eμ * cM0 * a ^ 3 * (β ^ (-pExp ρ) * β ^ (pExp ρ - 1)) := by ring
        _ = c_eμ * cM0 * a ^ 3 * β ^ (-1 : ℝ) := by rw [← Real.rpow_add hβpos]; congr 2; ring
        _ ≤ c_eμ * cM0 * (1 + a) ^ 3 * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA3 (by positivity)) hβ_m1 (Real.rpow_nonneg hβpos.le _) (by positivity)
    have ht4 : e ≤ ce_hi * (1 + a) * β ^ (-(pExp ρ - 1)) :=
      he_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA1 hce_hi.le) hβ_mp (Real.rpow_nonneg hβpos.le _) (by positivity))
    have ht5 : e * calS / (P * Δ) ≤ 2 * ce_hi * (1 + a) * β ^ (-(pExp ρ - 1)) := by
      have hSPΔ : calS / (P * Δ) ≤ 2 := by
        have heq : calS / (P * Δ) = P⁻¹ + Δ := by rw [hcalS_eq]; field_simp [hP0.ne', hΔpos.ne']
        rw [heq]; linarith only [inv_le_one_of_one_le₀ hP1, hΔ_le1]
      calc e * calS / (P * Δ) = e * (calS / (P * Δ)) := mul_div_assoc _ _ _
        _ ≤ (ce_hi * (1 + a) * β ^ (-(pExp ρ - 1))) * 2 :=
            mul_le_mul ht4 hSPΔ (div_nonneg (by rw [hcalS_eq]; positivity) (mul_pos hP0 hΔpos).le) (by positivity)
        _ = 2 * ce_hi * (1 + a) * β ^ (-(pExp ρ - 1)) := by ring
    linarith only [ht1, hBΔ_inv, ht3, ht4, ht5]
  have hgam_term : e * |gam| + e * |rf| ≤ (Ω₁ / 8) * P ^ 2 := by
    have h1 : e * |gam| + e * |rf| ≤ ce_hi * ((1 + a) * (Nfast.eval a + Crf)) * β ^ (-(pExp ρ - 1)) := by
      calc e * |gam| + e * |rf| = e * (|gam| + |rf|) := by ring
        _ ≤ (ce_hi * a * β ^ (-pExp ρ)) * (Nfast.eval a + Crf) :=
            mul_le_mul he_ub (add_le_add hgam_bd hrf_bd) (by positivity) (by positivity)
        _ = ce_hi * (a * (Nfast.eval a + Crf)) * β ^ (-pExp ρ) := by ring
        _ ≤ ce_hi * ((1 + a) * (Nfast.eval a + Crf)) * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hA1 (add_nonneg (Nfast.eval_nonneg ha0.le) hCrf_pos.le)) hce_hi.le)
              hβ_mp (Real.rpow_nonneg hβpos.le _) (by have := Nfast.eval_nonneg ha0.le; positivity)
    have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    nlinarith only [h1, hgam_sm, hP2_1, hΩ₁]
  have hFf_term : (P / Δ) * |Fval| / sp.Pf.recip a ≤ (Ω₁ / 8) * P ^ 2 := by
    have hPf_pos : 0 < sp.Pf.eval a := sp.Pf.eval_pos ha0.le
    have hfrak_nn : 0 ≤ sp.frakC a := by
      unfold SharpTubeParams.frakC
      have := sp.CP.eval_nonneg ha0.le; have := sp.CG.eval_nonneg ha0.le
      have := sp.K1.eval_nonneg ha0.le; have := sp.Xstar.eval_nonneg ha0.le; positivity
    have hrecip_eq : (P / Δ) * |Fval| / sp.Pf.recip a = (P / Δ) * |Fval| * sp.Pf.eval a := by
      unfold PosPoly.recip; rw [div_inv_eq_mul]
    rw [hrecip_eq]
    calc (P / Δ) * |Fval| * sp.Pf.eval a
        ≤ (P / Δ) * ((Nforc.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) *
            sp.frakC a * P * Δ) * sp.Pf.eval a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_bd (div_nonneg hP0.le hΔpos.le)) hPf_pos.le
      _ ≤ (P / Δ) * ((Nforc.eval a * ((M₀.eval a + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + a) ^ 3 +
            ce_hi * (1 + a) + 2 * ce_hi * (1 + a)) * β ^ (-(pExp ρ - 1)))) * sp.frakC a * P * Δ) * sp.Pf.eval a := by
          have h1 := mul_le_mul_of_nonneg_left hbr_fa (Nforc.eval_nonneg ha0.le)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hfrak_nn) hP0.le) hΔpos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (div_nonneg hP0.le hΔpos.le)) hPf_pos.le
      _ = (Nforc.eval a * ((M₀.eval a + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + a) ^ 3 +
            ce_hi * (1 + a) + 2 * ce_hi * (1 + a)) * (sp.frakC a * sp.Pf.eval a)) * β ^ (-(pExp ρ - 1))) * P ^ 2 := by
          field_simp [hΔpos.ne']
      _ ≤ (Ω₁ / 8) * P ^ 2 := mul_le_mul_of_nonneg_right hfa_sm (sq_nonneg P)
  linarith only [hgam_term, hFf_term, hlamf_lo]

/-- Opaque smallness threshold lemma hiding all composite `PosPoly` constructions from `uc8_outgoing_of`. -/
private lemma outgoing_smallness_β {ν : ℝ} {ρ : ℕ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hp1 : 1 < pExp ρ)
    (M₀ Np₀ Nkap Nfast Nforc Nfive : PosPoly) (sp : SharpTubeParams)
    (Ω₁ ce_hi cBlo cM0 c_eμ Crb Crf eps_min ε_lam : ℝ)
    (hΩ₁ : 0 < Ω₁) (hce_hi : 0 < ce_hi) (hcBlo : 0 < cBlo) (hcM0 : 0 < cM0)
    (hc_eμ : 0 < c_eμ) (hCrb : 0 < Crb) (hCrf : 0 < Crf)
    (heps : 0 < eps_min) (hε_lam : 0 < ε_lam) :
    ∃ βsm : ℝ, ∀ β ≥ βsm,
      let a := refA ν β
      1024 * (1 + a) ^ 2 * β ^ (-pExp ρ) ≤ ε_lam ∧
      Nfive.eval a * β ^ (-1 : ℝ) ≤ Ω₁ / 2 ∧
      M₀.eval a * β ^ (-(pExp ρ - 1)) ≤ 1 ∧
      (2 * ce_hi * ((1 + a) ^ 2 * Nkap.eval a) + ce_hi * Crb * (1 + a)) * β ^ (-(pExp ρ - 1)) ≤ 1 / 5 ∧
      (2 * eps_min⁻¹ * (Nforc.eval a * (Np₀.eval a * ((1 + a) *
        ((M₀.eval a + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + a) * (1 + a) ^ 3) +
          2 * ce_hi * (1 + a) ^ 2 + 3 * ce_hi * (1 + a) ^ 2 + 2 * c_eμ * (1 + a) ^ 3) * sp.frakC a))))) *
        β ^ (-((5 / 8 : ℝ) * (pExp ρ - 1))) ≤ 1 / 5 ∧
      ce_hi * ((1 + a) * (Nfast.eval a + Crf)) * β ^ (-(pExp ρ - 1)) ≤ Ω₁ / 8 ∧
      Nforc.eval a * ((M₀.eval a + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + a) ^ 3 +
        ce_hi * (1 + a) + 2 * ce_hi * (1 + a)) * (sp.frakC a * sp.Pf.eval a)) * β ^ (-(pExp ρ - 1)) ≤ Ω₁ / 8 := by
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let A2 : PosPoly := A1.pow 2
  let A3 : PosPoly := A1.pow 3
  let Pfrak : PosPoly := PosPoly.add (PosPoly.const 1 one_pos)
    (PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.add sp.CP sp.CG) sp.K1) sp.Xstar)
      ((PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.const 1 one_pos) sp.CD) sp.CZ)
        (PosPoly.add sp.K (PosPoly.const 1 one_pos))).pow 2))
  let P_kap : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) (PosPoly.mul A2 Nkap))
    (PosPoly.mul (PosPoly.const (ce_hi * Crb) (by positivity)) A1)
  let P_br : PosPoly :=
    PosPoly.add M₀ (PosPoly.add
      (PosPoly.const (cBlo⁻¹ * cM0) (by positivity)) (PosPoly.add
      (PosPoly.mul (PosPoly.const (2 * c_eμ * cM0) (by positivity)) (PosPoly.mul A1 A3)) (PosPoly.add
      (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2) (PosPoly.add
      (PosPoly.mul (PosPoly.const (3 * ce_hi) (by positivity)) A2)
      (PosPoly.mul (PosPoly.const (2 * c_eμ) (by positivity)) A3)))))
  let P_fr_tot : PosPoly := PosPoly.mul (PosPoly.const (2 * eps_min⁻¹) (by positivity))
    (PosPoly.mul Nforc (PosPoly.mul Np₀ (PosPoly.mul A1 (PosPoly.mul P_br Pfrak))))
  let P_gam : PosPoly := PosPoly.mul (PosPoly.const ce_hi hce_hi)
    (PosPoly.mul A1 (PosPoly.add Nfast (PosPoly.const Crf hCrf)))
  let P_br_f : PosPoly :=
    PosPoly.add M₀ (PosPoly.add
      (PosPoly.const (cBlo⁻¹ * cM0) (by positivity)) (PosPoly.add
      (PosPoly.mul (PosPoly.const (c_eμ * cM0) (by positivity)) A3) (PosPoly.add
      (PosPoly.mul (PosPoly.const ce_hi hce_hi) A1)
      (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A1))))
  let P_fa_tot : PosPoly := PosPoly.mul Nforc (PosPoly.mul P_br_f (PosPoly.mul Pfrak sp.Pf))
  obtain ⟨β1, h1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ)
    hε_lam (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A2)
  obtain ⟨β2, h2⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one (show 0 < Ω₁ / 2 by positivity) Nfive
  obtain ⟨β3, h3⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) one_pos M₀
  obtain ⟨β4, h4⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 5) P_kap
  obtain ⟨β5, h5⟩ := eventually_poly_rpow_neg_le hν12 hν1 (show 0 < (5 / 8 : ℝ) * (pExp ρ - 1) by linarith only [hp1])
    (by norm_num : (0 : ℝ) < 1 / 5) P_fr_tot
  obtain ⟨β6, h6⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (show 0 < Ω₁ / 8 by positivity) P_gam
  obtain ⟨β7, h7⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (show 0 < Ω₁ / 8 by positivity) P_fa_tot
  refine ⟨max (max (max β1 β2) (max β3 β4)) (max β5 (max β6 β7)), fun β hβ => ?_⟩
  have hA1 : ∀ x, A1.eval x = 1 + x := fun x => by
    have := PosPoly.eval_linear 1 1 one_pos zero_le_one x; dsimp only [A1]; linarith only [this]
  have hA2 : ∀ x, A2.eval x = (1 + x) ^ 2 := fun x => by dsimp only [A2]; rw [PosPoly.eval_pow, hA1]
  have hA3 : ∀ x, A3.eval x = (1 + x) ^ 3 := fun x => by dsimp only [A3]; rw [PosPoly.eval_pow, hA1]
  have hPf : ∀ x, Pfrak.eval x = sp.frakC x := fun x => by
    dsimp only [Pfrak, SharpTubeParams.frakC]; simp only [PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; ring
  have hbL := (le_max_left _ _).trans hβ
  have hbR := (le_max_right _ _).trans hβ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PosPoly.eval_mul, PosPoly.eval_const, hA2] using h1 β ((le_max_left _ _).trans ((le_max_left _ _).trans hbL))
  · exact h2 β ((le_max_right _ _).trans ((le_max_left _ _).trans hbL))
  · exact h3 β ((le_max_left _ _).trans ((le_max_right _ _).trans hbL))
  · simpa only [P_kap, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, hA1, hA2] using
      h4 β ((le_max_right _ _).trans ((le_max_right _ _).trans hbL))
  · have := h5 β ((le_max_left _ _).trans hbR)
    have hev : P_fr_tot.eval (refA ν β) = 2 * eps_min⁻¹ * (Nforc.eval (refA ν β) * (Np₀.eval (refA ν β) *
        ((1 + refA ν β) * ((M₀.eval (refA ν β) + cBlo⁻¹ * cM0 + 2 * c_eμ * cM0 * ((1 + refA ν β) * (1 + refA ν β) ^ 3) +
          2 * ce_hi * (1 + refA ν β) ^ 2 + 3 * ce_hi * (1 + refA ν β) ^ 2 + 2 * c_eμ * (1 + refA ν β) ^ 3) *
          sp.frakC (refA ν β))))) := by
      dsimp only [P_fr_tot, P_br]
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, hA1, hA2, hA3, hPf]; ring
    rwa [hev] at this
  · simpa only [P_gam, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, hA1] using
      h6 β ((le_max_left _ _).trans ((le_max_right _ _).trans hbR))
  · have := h7 β ((le_max_right _ _).trans ((le_max_right _ _).trans hbR))
    have hev : P_fa_tot.eval (refA ν β) = Nforc.eval (refA ν β) *
        ((M₀.eval (refA ν β) + cBlo⁻¹ * cM0 + c_eμ * cM0 * (1 + refA ν β) ^ 3 +
          ce_hi * (1 + refA ν β) + 2 * ce_hi * (1 + refA ν β)) * (sp.frakC (refA ν β) * sp.Pf.eval (refA ν β))) := by
      dsimp only [P_fa_tot, P_br_f]
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, hA1, hA3, hPf]; ring
    rwa [hev] at this

set_option maxHeartbeats 800000 in
/-- **#50 Theorem `uc8:outgoing` (`DynStmtR5.uc8_outgoing_statement'`, paper line 27827) [D4 PRIORITY]**
chaining `uc8_exactODE_of`, `uc8_kappa_of`, `uc8_forcing_of`, `uc8_fast_of_continuous`,
`hasDerivWithinAt_deltaFlat_and_P_div_delta`, `unstable_right_deriv_at`, `outgoing_sq_deriv_frame`,
`outgoing_sq_deriv_fast`, and the literal Parts III–IV `Need.*` predicates. -/
theorem uc8_outgoing_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C', fimiv7_residues_final_statement PF C')
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hpinD : fimiv7_pinderivative_statement' ν wPin)
    (hpin6 : filteredprepv6_pinned_statement' PF C)
    (hunstable : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C', Need.artificialv4_fullkernel PF C')
    (hfast : ∀ M₀ > 0, fasttransferv4_contour_boundedM_final PF M₀)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : S.unstableparamv4_rows_at PF C)
    (hcent : M.centralgraphv4_rows_final PF) :
    uc8_outgoing_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp32 : pExp ρ < 3 / 2 := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hω_lt : omega0 ρ < 1 / 8 := by unfold omega0; linarith only [hp32]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  -- Chain `#48 uc8_kappa_of`, `#49 uc8_forcing_of`, `#46 uc8_fast_of_continuous`, and right-derivs
  obtain ⟨Kkap, _, hkap_K⟩ := uc8_kappa_final_of PF hspec hpinD hfive hkern hfk hfast
    hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  let C_kap : CutsData := enlargeCuts C Kkap
  obtain ⟨Nkap, βkap, _, hkap_all⟩ := hkap_K C_kap le_rfl (enlargeCuts_Kin_ge_star C Kkap)
  obtain ⟨βprofK, _, hprofK_all⟩ := hprof_C C_kap
  obtain ⟨Nforc, βforc, _, hforc_all⟩ := uc8_forcing_final_of PF ρ C χ hspec hres hP32 hpin6
    hfive hkern hfk hfast hpair hprof hrows hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np₀ Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨_, Nfast, βfast_u, _, _, hfast_u_all⟩ := uc8_fast_continuous_final_of PF C hfive (hfast 1 one_pos)
    hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨βrd, _, hrd_all⟩ := unstable_right_deriv_at PF ρ C χ hunstable hfive (hfast 1 one_pos) hpair hprof hrows hcent
    hν23 hν1 hρ hpν hχ
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨βrows, _, _, hlam1_lim, _, _⟩ := hrows hν23 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  let ce_lo : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (C.Kminus / 2)) ^ pExp ρ
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  obtain ⟨hce_lo_raw, hce_hi_raw, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  have hce_lo : 0 < ce_lo := hce_lo_raw
  have hce_hi : 0 < ce_hi := hce_hi_raw
  obtain ⟨β_d, _, hd_all⟩ := hasDerivWithinAt_deltaFlat_and_P_div_delta (M₀ := M₀) hν12 hν1 hρ hpν
  -- Thresholds for `λ₁/a → 1`, `2 / log P → 0`, `μ / a → 0`, `Nfive(a)/P ≤ Ω₁/2`
  have hε_lam : 0 < ν * omega0 ρ / 8 := by positivity
  obtain ⟨βlam1, hβlam1⟩ := (Metric.tendsto_atTop.mp hlam1_lim) (ν * omega0 ρ / 8) hε_lam
  let L_log : ℝ := 16 / (ν * omega0 ρ) + 10
  let βlog : ℝ := Real.exp L_log
  -- Smallness thresholds via opaque `outgoing_smallness_β` (zero `PosPoly` `let`s in `uc8_outgoing_of`!)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  let cBlo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcBlo_pos : 0 < cBlo := by unfold cBlo; positivity
  let Crb : ℝ := 3 + 3 * (M₀.deg : ℝ)
  have hCrb_pos : 0 < Crb := by dsimp only [Crb]; positivity
  let cM0 : ℝ := (M₀.coeff 0)⁻¹
  have hcM0_pos : 0 < cM0 := inv_pos.mpr M₀.pos_zero
  let c_eμ : ℝ := ce_hi + 1024
  have hc_eμ_pos : 0 < c_eμ := by positivity
  let eps_min : ℝ := min sp.eps1 sp.eps2
  have heps_min_pos : 0 < eps_min := lt_min sp.heps1 sp.heps2
  let Crf : ℝ := 4 + 3 * (M₀.deg : ℝ)
  have hCrf_pos : 0 < Crf := by dsimp only [Crf]; positivity
  obtain ⟨βsm, hβsm⟩ := outgoing_smallness_β hν12 hν1 hp1 M₀ Np₀ Nkap Nfast Nforc Nfive sp
    Ω₁ ce_hi cBlo cM0 c_eμ Crb Crf eps_min (ν * omega0 ρ / 8)
    hΩ₁ hce_hi hcBlo_pos hcM0_pos hc_eμ_pos hCrb_pos hCrf_pos heps_min_pos hε_lam
  -- Combine all β thresholds into an opaque existential so the kernel never unfolds `max` trees
  obtain ⟨βstar, hβstar_min, hβ_pack⟩ :
      ∃ βstar : ℝ, βmin ≤ βstar ∧ ∀ β ≥ βstar,
        βprofC ≤ β ∧ βprofK ≤ β ∧ βkap ≤ β ∧ βforc ≤ β ∧ βfast_u ≤ β ∧ βrd ≤ β ∧
        βfive ≤ β ∧ β_d ≤ β ∧ βsc ≤ β ∧ βreg ≤ β ∧ βsp ≤ β ∧
        βlam1 ≤ β ∧ βlog ≤ β ∧ βsm ≤ β := by
    refine ⟨max (max (max (max βmin (max βprofC βprofK)) (max βkap βforc))
        (max (max βfast_u βrd) (max βfive β_d)))
      (max (max βsc βreg) (max (max βsp βlam1) (max βlog βsm))),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
      fun β hβ => ?_⟩
    have hbL := le_trans (le_max_left _ _) hβ
    have hbR := le_trans (le_max_right _ _) hβ
    have hpCK : max βprofC βprofK ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hbL))
    exact ⟨(le_max_left _ _).trans hpCK, (le_max_right _ _).trans hpCK,
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hbL)),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hbL)),
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbL)),
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbL)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbL)),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbL)),
      (le_max_left _ _).trans ((le_max_left _ _).trans hbR),
      (le_max_right _ _).trans ((le_max_left _ _).trans hbR),
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbR)),
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbR)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbR)),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbR))⟩
  refine ⟨βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₀ hH3 hH1 hH2 hCut hST hβ => ?_⟩
  have hF₀_c1 : ContDiff ℝ 1 F₀ := hF₀.smooth.of_le (by simp)
  have hT₀_c1 : ContDiff ℝ 1 T₀ := hT₀.smooth.of_le (by simp)
  have hβ_mono : MonotoneOn y.β (Icc s₀ s) := beta_monoOn_of_chartGaugeH1 hCtx hs₁.le hH1
  have hβ_all_star : ∀ t ∈ Icc s₀ s, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (hβ_mono ⟨le_rfl, hs₀⟩ ht ht.1)
  have hβs_star : βstar ≤ y.β s := hβ_all_star s ⟨hs₀, le_rfl⟩
  obtain ⟨hβs_pC, hβs_pK, hβs_kap, hβs_forc, hβs_fu, _, hβs_five, hβs_d,
    hβs_sc, hβs_reg, hβs_sp, hβs_lam1, hβs_log, hβs_sm⟩ := hβ_pack (y.β s) hβs_star
  have hβ_rd_all : ∀ t ∈ Icc s₀ s, βrd ≤ y.β t := fun t ht => (hβ_pack _ (hβ_all_star t ht)).2.2.2.2.2.1
  have hβ₀_forc : βforc ≤ y.β s₀ := (hβ_pack _ hβ₀).2.2.2.1
  have hβ_pC_all : ∀ t ∈ Icc s₀ s, βprofC ≤ y.β t := fun t ht => (hβ_pack _ (hβ_all_star t ht)).1
  have hβ_min_all : ∀ t ∈ Icc s₀ s, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_all_star t ht)
  -- Local scale bindings at `s`
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set e := ys.speedE ν ρ
  set ε := ys.eps ν ρ
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set calS := ambientS P Δ
  set Δb := deltaFlat ρ P Δ
  set Ss := PF.five β hβ
  have hsc_s := hsc_all β hβs_sc
  have hreg_s := hreg_all β hβs_reg
  have hsp_s := hsp_all y (Icc s₀ s₁) s₀ s hH1 s ⟨hs₀, le_rfl⟩ hβs_sp
  have hfive_s := hfive_all β hβ hβs_five
  have hprof_s := hprofC_all β hβ hβs_pC
  have ha5 : 50000 ≤ a := hreg_s.1
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hreg_s.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hβpos : 0 < β := lt_trans zero_lt_one (hCtx.β_gt_one s ⟨hs₀, hs₁.le⟩)
  have hβ1 : 1 ≤ β := (hCtx.β_gt_one s ⟨hs₀, hs₁.le⟩).le
  have hβP : β ≤ P := hreg_s.2.2.1
  have hP_ub : P ≤ 2 * β * a := hsc_s.2.2.2.2.2.2.1
  have hμ0 : 0 < μ := hreg_s.2.2.2.2.2.2.1
  have he_nn : 0 ≤ e := (hH1 s ⟨hs₀, le_rfl⟩).2.2.1
  have he_ub : e ≤ ce_hi * a * β ^ (-pExp ρ) := hsp_s.2.2.2.2.2.2.1
  have hε_nn : 0 ≤ ε := add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ0.le)
  have hε_le : ε ≤ 2 * (e + μ) := by
    have hA2 : ys.A ≤ 2 := hsp_s.2.2.1
    change e + ys.A * μ ≤ 2 * (e + μ); nlinarith only [hA2, he_nn, hμ0]
  have hBpos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρ0 hKp)) _) hsp_s.2.2.2.1
  have hBlo : cBlo * β ^ pExp ρ ≤ B := by
    refine le_trans (le_of_eq ?_) hsp_s.2.2.2.1
    dsimp only [cBlo]
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
  obtain ⟨hsm_μ, hsm_Ω, hsm_Δ1, hkap_sm', hfr_sm', hgam_sm', hfa_sm'⟩ := hβsm β hβs_sm
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hΔ_le1 : Δ ≤ 1 := by
    rwa [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at hsm_Δ1
  have hΔb_pos : 0 < Δb := mul_pos hΔpos (Real.rpow_pos_of_pos hP0 _)
  have hM0_ge : M₀.coeff 0 ≤ M₀.eval a := by
    have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    unfold PosPoly.eval
    simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * a ^ k)
      (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg ha0.le k)) h0
  have hΔinv_le : Δ⁻¹ ≤ cM0 * β ^ (pExp ρ - 1) := by
    dsimp only [Δ, deltaScale, cM0]
    rw [mul_inv, ← Real.rpow_neg hβpos.le, show -(1 - pExp ρ) = pExp ρ - 1 by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ M₀.pos_zero hM0_ge) (Real.rpow_nonneg hβpos.le _)
  have hμ_ub : μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ) := by
    have h1 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc_s.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP_ge : β ^ (pExp ρ) ≤ P ^ (1 / ν) :=
      (Real.rpow_le_rpow hβpos.le hβP (by linarith only [hp1])).trans
        (Real.rpow_le_rpow_of_exponent_le hP1 (by rw [one_div]; exact hpν.le))
    have hμβ : μ * β ^ (pExp ρ) ≤ 1024 * a ^ 3 :=
      (mul_le_mul_of_nonneg_left hP_ge hμ0.le).trans h1
    rw [Real.rpow_neg hβpos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hβpos _)).mpr hμβ
  -- Obtain `#48`, `#49`, `#46`, right-derivatives of `Δ_♭`, `P / Δ`, `frameA`, `fastZf`
  have hprofK_s := hprofK_all β hβ hβs_pK
  have hkap_s : ∀ j ∈ frameModes, |uc8Kappa PF β hβ j| ≤ Nkap.eval a * P := fun j hj =>
    hkap_all β hβ hβs_kap hprofK_s.1 j hj (hprofK_s.2.2 j (by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp))
  have hNp_H1 : ∀ t ∈ Icc s₀ s, (Np₀.eval (refA ν (y.β t)))⁻¹ ≤ refP ν (y.β t) * gw (refA ν (y.β t)) 1 :=
    fun t ht => (hprofC_all (y.β t) (hβ_min_all t ht) (hβ_pC_all t ht)).1.1.1
  have hforc_s := hforc_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀_c1 hT₀_c1 hs₀ hs₁.le hβ₀_forc
    hNp_H1 hH1 hH2 hCut (⟨fun t ht => hH3.1 t ⟨ht.1, ht.2.trans hs₁.le⟩,
      fun t ht hβt => hH3.2.1 t ⟨ht.1, ht.2.trans hs₁.le⟩ hβt,
      fun t ht hβt => hH3.2.2.1 t ⟨ht.1, ht.2.trans hs₁.le⟩ hβt, hH3.2.2.2⟩) hST hβ
  have hfu_s := hfast_u_all β hβ hβs_fu hprof_s.1 hprof_s.2.1
  obtain ⟨r_b, r_f, hrb_bd, hrf_bd, hd_Δb, hd_PdivΔ⟩ := hd_all hCtx s ⟨hs₀, hs₁⟩ hβs_d
  obtain ⟨hrd_fr, hrd_fa⟩ := hrd_all hCtx hF₀ hT₀ hs₀ hs₁ (hβ_rd_all s ⟨hs₀, le_rfl⟩) hβ_rd_all hH3 hβ
  have hμ_le_a4 : μ ≤ a / 4 := hreg_s.2.2.2.2.2.2.2.1
  have hNp0_ge1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  -- Shared bound for `frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ)` for `j ∈ frameModes`
  have hϖP_le : ∀ j ∈ frameModes,
      frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ) ≤
        2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := fun j hj => by
    have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
    have hlogP_ge : L_log ≤ Real.log P := by
      have h1 : L_log ≤ Real.log β := by rw [← Real.log_exp L_log]; exact Real.log_le_log (Real.exp_pos _) hβs_log
      exact h1.trans (Real.log_le_log hβpos hβP)
    have h2log_le : 2 / Real.log P ≤ ν * omega0 ρ / 8 := by
      have h1 : 16 / (ν * omega0 ρ) ≤ Real.log P := by dsimp only [L_log] at hlogP_ge; linarith only [hlogP_ge]
      rw [div_le_iff₀ hlogP_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hε_lam.le
      have h3 : ν * omega0 ρ / 8 * (16 / (ν * omega0 ρ)) = 2 := by
        have hνω : ν * omega0 ρ ≠ 0 := (mul_pos hν0 hω0).ne'
        field_simp [hνω]; ring
      linarith only [h2, h3]
    have hμa_le : μ / a ≤ ν * omega0 ρ / 8 := by
      have h2 : μ / a ≤ 1024 * a ^ 2 * β ^ (-pExp ρ) := by
        rw [div_le_iff₀ ha0]
        calc μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ) := hμ_ub
          _ = 1024 * a ^ 2 * β ^ (-pExp ρ) * a := by ring
      have h3 : 1024 * a ^ 2 * β ^ (-pExp ρ) ≤ 1024 * (1 + a) ^ 2 * β ^ (-pExp ρ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only) 2) (by norm_num))
          (Real.rpow_nonneg hβpos.le _)
      exact h2.trans (h3.trans hsm_μ)
    have hmax_le : max 0 (1 - (Ss.eig j - μ) / a) ≤ ν * omega0 ρ / 4 := by
      refine max_le (by positivity) ?_
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · have hdist := hβlam1 β hβs_lam1
        simp only [hβ, ↓reduceDIte, Real.dist_eq] at hdist
        have hlam1_sub : 1 - Ss.eig .frame1 / a ≤ ν * omega0 ρ / 8 := by
          have := (abs_lt.mp hdist).1; linarith only [this]
        have hsplit : 1 - (Ss.eig .frame1 - μ) / a = (1 - Ss.eig .frame1 / a) + μ / a := by
          field_simp [ha0.ne']; ring
        rw [hsplit]; linarith only [hlam1_sub, hμa_le]
      · have hlam2 : 18 / 10 * a ≤ Ss.eig .frame2 := hfive_s.2.2.2.2.2.2.2.2.1
        have h1 : 1 ≤ (Ss.eig .frame2 - μ) / a := by
          rw [one_le_div ha0]; linarith only [hlam2, hμ_le_a4, ha0]
        linarith only [h1, mul_pos hν0 hω0]
    have hδ_le : ν⁻¹ * frameDelta ν β (Ss.eig j) ≤ omega0 ρ / 2 := by
      have hfd : frameDelta ν β (Ss.eig j) ≤ ν * omega0 ρ / 2 := by
        change max 0 (1 - (Ss.eig j - μ) / a) + 2 / Real.log P ≤ ν * omega0 ρ / 2
        linarith only [hmax_le, h2log_le, mul_pos hν0 hω0]
      have h1 := mul_le_mul_of_nonneg_left hfd (inv_nonneg.mpr hν0.le)
      have h2 : ν⁻¹ * (ν * omega0 ρ / 2) = omega0 ρ / 2 := by field_simp [hν0.ne']
      linarith only [h1, h2]
    have hbase1 : 1 ≤ Np₀.eval a * P := one_le_mul_of_one_le_of_one_le hNp0_ge1 hP1
    have hϖ_le : frameVarpi ν β (Ss.eig j) Np₀ ≤ (Np₀.eval a * P) ^ (omega0 ρ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hδ_le
    have h32ω_eq : (3 / 2 : ℝ) * omega0 ρ = (3 / 8 : ℝ) * (pExp ρ - 1) := by unfold omega0; ring
    have h32ω_nn : 0 ≤ (3 / 2 : ℝ) * omega0 ρ := by positivity
    have h32ω_le1 : (3 / 2 : ℝ) * omega0 ρ ≤ 1 := by linarith only [hω_lt]
    have h2a_ge1 : 1 ≤ 2 * a := by linarith only [ha1]
    calc frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ)
        ≤ (Np₀.eval a * P) ^ (omega0 ρ / 2) * P ^ (omega0 ρ) :=
          mul_le_mul_of_nonneg_right hϖ_le (Real.rpow_nonneg hP0.le _)
      _ = (Np₀.eval a) ^ (omega0 ρ / 2) * (P ^ (omega0 ρ / 2) * P ^ (omega0 ρ)) := by
          rw [Real.mul_rpow (by linarith only [hNp0_ge1]) hP0.le]; ring
      _ = (Np₀.eval a) ^ (omega0 ρ / 2) * P ^ ((3 / 2 : ℝ) * omega0 ρ) := by
          rw [← Real.rpow_add hP0]; congr 2; ring
      _ ≤ Np₀.eval a * (2 * β * a) ^ ((3 / 2 : ℝ) * omega0 ρ) := by
          have h1 : (Np₀.eval a) ^ (omega0 ρ / 2) ≤ Np₀.eval a := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNp0_ge1 (by linarith only [hω_lt] : omega0 ρ / 2 ≤ 1)
          have h2 : P ^ ((3 / 2 : ℝ) * omega0 ρ) ≤ (2 * β * a) ^ ((3 / 2 : ℝ) * omega0 ρ) :=
            Real.rpow_le_rpow hP0.le hP_ub h32ω_nn
          exact mul_le_mul h1 h2 (Real.rpow_nonneg hP0.le _) (by linarith only [hNp0_ge1])
      _ = Np₀.eval a * (2 * a) ^ ((3 / 2 : ℝ) * omega0 ρ) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
          rw [show 2 * β * a = (2 * a) * β by ring, Real.mul_rpow (by positivity) hβpos.le, h32ω_eq]; ring
      _ ≤ Np₀.eval a * (2 * a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
          have h1 : (2 * a) ^ ((3 / 2 : ℝ) * omega0 ρ) ≤ 2 * a := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2a_ge1 h32ω_le1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith only [hNp0_ge1]))
            (Real.rpow_nonneg hβpos.le _)
      _ ≤ 2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
          have h1 : Np₀.eval a * (2 * a) ≤ 2 * Np₀.eval a * (1 + a) := by nlinarith only [hNp0_ge1]
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le _)
  -- Explicit syntactic bridges between `(y.state s).a ν / P ν` and `a / P` so kernel `isDefEq` never unfolds `refA`!
  have ha_st : ys.a ν = a := by dsimp only [ChartState.a, ys, a, β, ChartTraj.state]
  have hP_st : ys.P ν = P := by dsimp only [ChartState.P, ys, P, β, ChartTraj.state]
  have hΔ_st : deltaScale M₀ ρ (ys.a ν) (y.β s) = Δ := by rw [ha_st]
  have hΔb_st : deltaFlat ρ (ys.P ν) (deltaScale M₀ ρ (ys.a ν) (y.β s)) = Δb := by rw [hP_st, hΔ_st]
  -- Shared frame domination helper for `j ∈ frameModes`
  have hframe_out : ∀ j ∈ frameModes, ∀ epsj : ℝ, eps_min ≤ epsj →
      |ys.frameA PF ρ χ F T hβ j| = epsj * Δb →
      ∃ d : ℝ, d ≥ Ss.eig j * (ys.frameA PF ρ χ F T hβ j / Δb) ^ 2 ∧ 0 < d ∧
        HasDerivWithinAt
          (fun t => if ht : βmin ≤ y.β t then
            ((y.state t).frameA PF ρ χ F T ht j /
              deltaFlat ρ ((y.state t).P ν) (deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) ^ 2
            else 0) d (Ici s) s := fun j hj epsj heps_ge hbdy => by
    have hepsj : 0 < epsj := lt_of_lt_of_le heps_min_pos heps_ge
    have hlam_lo : 9 / 10 * a ≤ Ss.eig j := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hfive_s.2.2.2.2.2.2.1
      · linarith only [hfive_s.2.2.2.2.2.2.2.2.1, ha0]
    have hlam_pos : 0 < Ss.eig j := by linarith only [hlam_lo, ha0]
    have hdom : e * |uc8Kappa PF β hβ j| + e * |r_b| +
        |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| / (epsj * Δb) ≤ Ss.eig j / 2 :=
      outgoing_frame_dom hp1 hp32 hce_hi hcBlo_pos hcM0_pos hc_eμ_pos hCrb_pos heps_min_pos
        hβ1 hβpos ha1 ha0 hP0 hP_ub hμ_ub he_nn he_ub hε_nn hε_le rfl
        hBlo hBpos hΔpos hΔ_le1 rfl hΔinv_le rfl hΔb_pos hμ0 heps_ge hlam_lo
        (hkap_s j hj) hrb_bd (hforc_s.1 j hj)
        (Real.rpow_nonneg (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le) _)
        (hϖP_le j hj) hkap_sm' hfr_sm'
    have hu_eq : (if ht : βmin ≤ y.β s then (y.state s).frameA PF ρ χ F T ht j else 0) =
        ys.frameA PF ρ χ F T hβ j := by simp only [show βmin ≤ y.β s from hβ, ↓reduceDIte]; rfl
    have hu_d : HasDerivWithinAt
        (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
        ((Ss.eig j + ε + e * uc8Kappa PF β hβ j) *
          (if ht : βmin ≤ y.β s then (y.state s).frameA PF ρ χ F T ht j else 0) +
          uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j) (Ici s) s := by
      rw [hu_eq]; exact hrd_fr j hj
    let wB : ℝ → ℝ := fun t => deltaFlat ρ ((y.state t).P ν) (deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
    have hwB_s : wB s = Δb := hΔb_st
    have hΔb_pos' : 0 < wB s := hwB_s.symm ▸ hΔb_pos
    have hbdy' : |(if ht : βmin ≤ y.β s then (y.state s).frameA PF ρ χ F T ht j else 0)| = epsj * wB s := by
      rw [hu_eq, hwB_s]; exact hbdy
    have hdom' : e * |uc8Kappa PF β hβ j| + e * |r_b| +
        |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| / (epsj * wB s) ≤ Ss.eig j / 2 := by
      rw [hwB_s]; exact hdom
    obtain ⟨d, hd_ge, hd_pos, hd_has⟩ := outgoing_sq_deriv_frame hlam_pos hε_nn he_nn hepsj hΔb_pos'
      hu_d hd_Δb hbdy' hdom'
    rw [hu_eq, hwB_s] at hd_ge
    refine ⟨d, hd_ge, hd_pos, ?_⟩
    have hfun : (fun t => if ht : βmin ≤ y.β t then
        ((y.state t).frameA PF ρ χ F T ht j / wB t) ^ 2 else 0) =
        (fun t => ((if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0) / wB t) ^ 2) := by
      funext t; split_ifs <;> simp
    rw [hfun]; exact hd_has
  -- Assemble all three outgoing coordinates: `.frame1`, `.frame2`, `.fast`
  dsimp only
  rw [hΔb_st, hΔ_st, ha_st, hP_st]
  refine ⟨hframe_out .frame1 (by simp [frameModes]) sp.eps1 (min_le_left _ _),
    hframe_out .frame2 (by simp [frameModes]) sp.eps2 (min_le_right _ _), fun hbdy_f => ?_⟩
  have hlamf_lo : (Ω₁ / 2) * P ^ 2 ≤ Ss.eig .fast := by
    have h1 := (abs_le.mp hfive_s.2.2.2.2.2.2.2.2.2.2.1).1
    have h2 : Nfive.eval a / P ≤ Ω₁ / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm_Ω
      exact (div_le_div_of_nonneg_left (Nfive.eval_nonneg ha0.le) hβpos hβP).trans hsm_Ω
    have h3 : Ω₁ / 2 ≤ Ss.eig .fast / P ^ 2 := by linarith only [h1, h2]
    exact (le_div_iff₀ (sq_pos_of_pos hP0)).mp h3
  have hlamf_pos : 0 < Ss.eig .fast := lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos hP0)) hlamf_lo
  have hdom_f : e * |modeGamma PF β .fast| + e * |r_f| +
      (P / Δ) * |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| / sp.Pf.recip a ≤ Ss.eig .fast / 2 :=
    outgoing_fast_dom hp1 hp32 hΩ₁ hce_hi hcBlo_pos hcM0_pos hc_eμ_pos hCrf_pos
      hβ1 hβpos ha1 ha0 hP1 hP0 hμ_ub he_ub rfl hBlo hΔpos hΔ_le1 rfl hΔinv_le rfl
      hlamf_lo hfu_s.2.2.2.1 hrf_bd hforc_s.2 hgam_sm' hfa_sm'
  have hz_eq : (if ht : βmin ≤ y.β s then (y.state s).fastZf PF ρ χ F T ht else 0) =
      ys.fastZf PF ρ χ F T hβ := by simp only [show βmin ≤ y.β s from hβ, ↓reduceDIte]; rfl
  have hz_d : HasDerivWithinAt
      (fun t => if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
      ((Ss.eig .fast + ε - e * modeGamma PF β .fast) *
        (if ht : βmin ≤ y.β s then (y.state s).fastZf PF ρ χ F T ht else 0) +
        uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ) (Ici s) s := by
    rw [hz_eq]; exact hrd_fa
  let gF : ℝ → ℝ := fun t => (y.state t).P ν / deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
  have hgF_s : gF s = P / Δ := by dsimp only [gF]; rw [hP_st, hΔ_st]
  have hgF_pos : 0 < gF s := hgF_s.symm ▸ div_pos hP0 hΔpos
  have hbdy_f' : |(if ht : βmin ≤ y.β s then (y.state s).fastZf PF ρ χ F T ht else 0)| =
      sp.Pf.recip a / gF s := by
    rw [hz_eq, hbdy_f, hgF_s]
    field_simp [hP0.ne', hΔpos.ne']
  have hdom_f' : e * |modeGamma PF β .fast| + e * |r_f| +
      gF s * |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| / sp.Pf.recip a ≤ Ss.eig .fast / 2 := by
    rw [hgF_s]; exact hdom_f
  obtain ⟨d, hd_ge, hd_pos, hd_has⟩ := outgoing_sq_deriv_fast hlamf_pos hε_nn he_nn
    (sp.Pf.recip_pos ha0.le) hgF_pos hz_d hd_PdivΔ hbdy_f' hdom_f'
  rw [hz_eq, hgF_s] at hd_ge
  have hge' : d ≥ Ss.eig .fast * (P * ys.fastZf PF ρ χ F T hβ / Δ) ^ 2 := by
    have heq : (P / Δ * ys.fastZf PF ρ χ F T hβ) ^ 2 = (P * ys.fastZf PF ρ χ F T hβ / Δ) ^ 2 := by
      rw [div_mul_eq_mul_div]
    rwa [heq] at hd_ge
  refine ⟨d, hge', hd_pos, ?_⟩
  have hfun : (fun t => if ht : βmin ≤ y.β t then
      ((y.state t).P ν * (y.state t).fastZf PF ρ χ F T ht /
        deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) ^ 2 else 0) =
      (fun t => (gF t * (if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)) ^ 2) := by
    funext t; dsimp only [gF]; split_ifs with ht
    · ring
    · simp
  rw [hfun]; exact hd_has

/-- Fixed-`C` instantiation of `uc8:outgoing` given `hker, hν, hP32, hpin6, hrows, hUnst`. -/
theorem uc8_outgoing_final_at {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hP32 : fimiv7_P32_statement' Φ.PF ρ C χ)
    (hpin6 : filteredprepv6_pinned_statement' Φ.PF C)
    (hrows : S.unstableparamv4_rows_at Φ.PF C)
    (hUnst : fimiv7_unstableODE_statement' Φ.PF ρ C.R χ) :
    uc8_outgoing_statement' Φ.PF ρ C χ :=
  uc8_outgoing_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (fun C' => K.fimiv7_residues_final Φ hker hν C')
    hP32
    (ThermoBlowup.Dyn.VIIA.fimiv7_pinderivative_proved ν wPin)
    hpin6 hUnst
    (K.frozenallv4_five_final Φ)
    (hker.frozenKer hν defaultCutsData)
    (fun C' => hker.artFullVIIB hν C')
    (fun _ hM₀ => fasttransferv4_contour_boundedM_final_proved Φ hM₀)
    (S.uc8_pairings_PF_final Φ C)
    (S.profile_H1_H9_Q_final Φ)
    hrows
    (M.centralgraphv4_rows_final_proved Φ)

/-- **B2 Headline (Theorem A target): Proposition `uc8:outgoing` (`uc8_outgoing_statement' Φ.PF ρ C χ`,
paper line 27848)** in exact paper cut order (`6 ≤ H → ∃ K₀, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → ...`),
discharged from any `hker : KernelWindow wPin ε` + `hν : ν⁻¹ < 1 + ε` and Track A/D's explicit
`fimiv7_unstableODE_statement' Φ.PF ρ C.R χ`. -/
theorem uc8_outgoing_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      fimiv7_unstableODE_statement' Φ.PF ρ C.R χ →
      uc8_outgoing_statement' Φ.PF ρ C χ := by
  obtain ⟨K_p32, _, hP32⟩ := K.fimiv7_P32_final Φ hH
  obtain ⟨K_pin, hpin6⟩ := K.filteredprepv6_pinned_exists_cut_final Φ H
  obtain ⟨K_rows, hrows⟩ := unstableparamv4_rows_at_final Φ hH
  refine ⟨max (max K_p32 K_pin) K_rows, fun ρ C χ hCH hKin hUnst => ?_⟩
  exact uc8_outgoing_final_at Φ hker hν ρ C χ
    (hP32 ρ C χ hCH (((le_max_left _ _).trans (le_max_left _ _)).trans hKin))
    (hpin6 C hCH (((le_max_right _ _).trans (le_max_left _ _)).trans hKin))
    (hrows C hCH ((le_max_right _ _).trans hKin))
    hUnst

/-- `uc8_outgoing_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_outgoing_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      fimiv7_unstableODE_statement' Φ.PF ρ C.R χ →
      uc8_outgoing_statement' Φ.PF ρ C χ :=
  uc8_outgoing_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end OutgoingFinal

end ThermoBlowup.Dyn.Final.B
