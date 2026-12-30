import ThermoBlowup.InitPhaseD

/-!
# Proposition `rc9:initialstate`: `𝔥⁰(y₀) = o(Δ₀)`
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- `300N⁴κ₀ ≤ ηΔ` with `κ₀ = Δ² + B⁻¹ + μ + P⁻¹ + PB⁻¹Δ`. -/
lemma ev_kappa {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {Kplus : ℝ}
    (hKp : 0 < Kplus) (M₀ N : PosPoly) (hN : 1 ≤ N.coeff 0) {η : ℝ} (hη : 0 < η) : ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus →
      0 < deltaScale M₀ ρ (refA ν β) β ∧ deltaScale M₀ ρ (refA ν β) β ≤ 1 ∧ 0 < chartB ρ β K ∧ (chartB ρ β K)⁻¹ ≤ 1 ∧
      0 ≤ refMu ν β ∧ refMu ν β ≤ 1 ∧
      300 * (N.eval (refA ν β)) ^ 4 * (deltaScale M₀ ρ (refA ν β) β ^ 2 + (chartB ρ β K)⁻¹ + refMu ν β + (Dyn.refP ν β)⁻¹ +
        Dyn.refP ν β * (chartB ρ β K)⁻¹ * deltaScale M₀ ρ (refA ν β) β) ≤ η * deltaScale M₀ ρ (refA ν β) β := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hp2 : pExp ρ < 2 := by
    refine hp.trans ?_
    rw [inv_lt_comm₀ hν0 two_pos]
    linarith [Φ.two_thirds_lt]
  have hθ : 0 < min η 1 / 5 := by positivity
  filter_upwards [ev_deltaScale hν hρ M₀ ((PosPoly.const 300 (by norm_num)).mul (N.pow 4)) hθ,
    ev_Binv hν hρ hKp M₀ ((PosPoly.const 300 (by norm_num)).mul (N.pow 4)) hθ,
    ev_mu_delta Φ hp M₀ ((PosPoly.const 300 (by norm_num)).mul (N.pow 4)) hθ,
    ev_Pinv_delta hν hp2 M₀ ((PosPoly.const 300 (by norm_num)).mul (N.pow 4)) hθ, ev_scales hν]
    with β ⟨d0, d1⟩ h2 ⟨m0, m1⟩ h4 ⟨s1, s2, s3, _, s5, _⟩ K hK0 hK
  obtain ⟨b0, b1, b2⟩ := h2 K hK0 hK
  have ha0 : 0 ≤ refA ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow] at d1 b1 b2 m1 h4
  obtain ⟨X, hX⟩ : ∃ X, X = 300 * (N.eval (refA ν β)) ^ 4 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    have h := one_le_pow₀ (n := 4) (hN.trans (N.eval_ge_const ha0))
    rw [hX]; linarith
  rw [← hX] at d1 b1 b2 m1 h4 ⊢
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β) β := ⟨_, rfl⟩
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = (chartB ρ β K)⁻¹ := ⟨_, rfl⟩
  have hBi0 : 0 < Bi := by rw [hBi]; exact inv_pos.mpr b0
  rw [← hΔ] at d0 d1 b1 m1 h4 ⊢
  rw [← hBi] at b1 b2 ⊢
  have hη1 : min η 1 / 5 ≤ η / 5 := by linarith [min_le_left η 1]
  have hη2 : min η 1 / 5 ≤ 1 := by linarith [min_le_right η 1]
  have hΔ1 : Δ ≤ 1 := by nlinarith only [d1, hX1, d0, hη2]
  have hPB : Dyn.refP ν β * Bi ≤ 1 := by
    have h := mul_nonneg hP0.le hBi0.le
    nlinarith only [b2, hX1, h, hη2]
  have hB1 : Bi ≤ 1 := (le_mul_of_one_le_left hBi0.le hP1).trans hPB
  have hμ1 : refMu ν β ≤ 1 := by
    have h1 : refMu ν β ≤ X * refMu ν β := le_mul_of_one_le_left m0 hX1
    have h2 : min η 1 / 5 * Δ ≤ 1 * 1 := mul_le_mul hη2 hΔ1 d0.le zero_le_one
    linarith
  refine ⟨d0, hΔ1, b0, hB1, m0, hμ1, ?_⟩
  have t1 : X * Δ ^ 2 ≤ min η 1 / 5 * Δ := by
    calc X * Δ ^ 2 = X * Δ * Δ := by ring
      _ ≤ min η 1 / 5 * Δ := mul_le_mul_of_nonneg_right d1 d0.le
  have t2 : X * (Dyn.refP ν β * Bi * Δ) ≤ min η 1 / 5 * Δ := by
    calc X * (Dyn.refP ν β * Bi * Δ) = X * (Dyn.refP ν β * Bi) * Δ := by ring
      _ ≤ min η 1 / 5 * Δ := mul_le_mul_of_nonneg_right b2 d0.le
  have t3 : min η 1 / 5 * Δ ≤ η / 5 * Δ := mul_le_mul_of_nonneg_right hη1 d0.le
  calc X * (Δ ^ 2 + Bi + refMu ν β + (Dyn.refP ν β)⁻¹ + Dyn.refP ν β * Bi * Δ) =
      X * Δ ^ 2 + X * Bi + X * refMu ν β + X * (Dyn.refP ν β)⁻¹ + X * (Dyn.refP ν β * Bi * Δ) := by ring
    _ ≤ η * Δ := by linarith

set_option maxHeartbeats 2000000 in
/-- **The right-hand side of the phase equation at the datum is `o(Δ₀)`.** -/
theorem datum_rhs {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      k = pinFnAt wPin ν β₀ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRu Φ.PF ρ χ F T hβ₀)
        ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRv Φ.PF ρ χ F T hβ₀) →
      ∀ hβ : Φ.β₁ ≤ y.β, |rhsSt Φ.PF ρ χ F T y hβ| ≤ η * deltaScale M₀ ρ (refA ν β₀) β₀ := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨N1, h1⟩ := sigma_bound Φ
  obtain ⟨N2, h2⟩ := datum_src Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp
  obtain ⟨N3, h3⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  obtain ⟨N4, h4⟩ := sigmaDot_bound Φ
  obtain ⟨NH, h5⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₅, h5⟩ := h5 C
  obtain ⟨Nb, Ninit, β₆, hβ₆, h6⟩ := hFam Φ.two_thirds_lt Φ.hν2 hρ hp hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨β₇, h7⟩ := refFa_memLp hν
  obtain ⟨N, hN⟩ : ∃ N, N = ((N1.add N2).add (N3.add N4)).add (NH.add (PosPoly.linear 1 1 one_pos zero_le_one)) := ⟨_, rfl⟩
  have hN0 : 1 ≤ N.coeff 0 := by
    have h : N.eval 0 = N.coeff 0 := by
      unfold PosPoly.eval
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hh; simp at hh
    rw [← h, hN]
    simp only [PosPoly.eval_add, PosPoly.eval_linear]
    have e1 := N1.eval_nonneg le_rfl
    have e2 := N2.eval_nonneg le_rfl
    have e3 := N3.eval_nonneg le_rfl
    have e4 := N4.eval_nonneg le_rfl
    have e5 := NH.eval_nonneg le_rfl
    linarith
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop β₅, eventually_ge_atTop β₆, eventually_gt_atTop β₇, ev_scales hν,
    ev_speed Φ hρ hp C.hKminus_pos C.hKmp, ev_central_eig Φ, ev_kappa Φ hρ hp hKp M₀ N hN0 hη]
    with β₀ q1 q2 q3 q4 q5 q6 q7 ⟨s1, s2, s3, _, s5, _⟩ q8 q9 q10 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT hk hβ
  obtain ⟨hψ, hσ⟩ := q1 hβ₀
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have hapos : 0 < refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  have hyK : y.K = K₀ := by rw [hy]; rfl
  obtain ⟨m, hm⟩ : ∃ m, m = N.eval (refA ν β₀) := ⟨_, rfl⟩
  have hm' : m = N1.eval (refA ν β₀) + N2.eval (refA ν β₀) + (N3.eval (refA ν β₀) + N4.eval (refA ν β₀)) +
      (NH.eval (refA ν β₀) + (1 + 1 * refA ν β₀)) := by
    rw [hm, hN]; simp only [PosPoly.eval_add, PosPoly.eval_linear]
  have e1 := N1.eval_nonneg ha0
  have e2 := N2.eval_nonneg ha0
  have e3 := N3.eval_nonneg ha0
  have e4 := N4.eval_nonneg ha0
  have e5 := NH.eval_nonneg ha0
  obtain ⟨kΔ, kΔ1, kB, kB1, kμ, kμ1, kfin⟩ := q10 K₀ hK0 hK2'
  obtain ⟨-, hh1, -, hb, -, ⟨v1, v2, v3⟩, ⟨w1, w2, w3⟩, ⟨z1, z2, z3⟩⟩ := q3 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hsrc := q2 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT m (by linarith)
  obtain ⟨sp1, sp2, sp3, sp4⟩ := q8 y hyβ (by rw [hyK]; exact hK1) (by rw [hyK]; exact hK2') hh1
  obtain ⟨eg1, eg2⟩ := q9 hβ₀
  have hyB : y.B ρ = chartB ρ β₀ K₀ := by unfold ChartState.B; rw [hyβ, hyK]
  rw [← hyB] at kB kB1 kfin
  have hPr : Dyn.refP ν β₀ ^ (-(1 : ℝ)) = (Dyn.refP ν β₀)⁻¹ := Real.rpow_neg_one _
  rw [hPr] at v3 w3 z3
  -- the modal coefficients
  obtain ⟨-, -, -, -, -, hbox, -⟩ := h6 β₀ K₀ hβ₀ q6 hK1 hK2'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ham, has⟩ := hbox α hα
  have hPH : Dyn.refP ν β₀ ^ (-C.H0) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith [C.hH0])
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = (Φ.PF.five β₀ hβ₀).psiFn .amp (y.augUu ν ρ χ F) (y.augUv ν ρ χ T) := ⟨_, rfl⟩
  obtain ⟨qw, hqw⟩ : ∃ qw, qw = (Φ.PF.five β₀ hβ₀).psiFn .weak (y.augUu ν ρ χ F) (y.augUv ν ρ χ T) := ⟨_, rfl⟩
  have hqa1 : |qa - α 3| ≤ 1 := by
    have h := ((le_add_of_nonneg_right (norm_nonneg _)).trans ham).trans hPH
    rw [hqa, hy, hF, hT]
    exact h
  have hqw1 : |qw| ≤ 1 := by
    have h := ((le_add_of_nonneg_right (norm_nonneg _)).trans has).trans hPH
    rw [hqw, hy, hF, hT]
    exact h
  have key : rhsSt Φ.PF ρ χ F T y hβ = 0 +
      (Φ.PF.five β₀ hβ₀).pinCoeff .weak * ((Φ.PF.five β₀ hβ₀).eig .weak + y.eps ν ρ) * qw +
      (Φ.PF.five β₀ hβ₀).pinCoeff .amp * ((Φ.PF.five β₀ hβ₀).eig .amp + y.eps ν ρ) * qa +
      2 * refA ν β₀ * y.b * ((Φ.PF.five β₀ hβ₀).sigmaFn (Dyn.dilOp (y.cutVu ν ρ χ F)) (Dyn.dilOp (y.cutVv ν ρ χ T)) -
        (Φ.PF.five β₀ hβ₀).sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x)
          (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x)) +
      (Φ.PF.five β₀ hβ₀).sigmaFn (srcU ν ρ χ F T y) (srcV ν ρ χ F T y) +
      y.b * y.speedE ν ρ * (Φ.PF.five β₀ hβ₀).sigmaFn (refFaDotU ν β₀) (refFaDotV ν β₀) -
      y.b * y.eps ν ρ * (Φ.PF.five β₀ hβ₀).sigmaFn (refFaU ν β₀) (refFaV ν β₀) +
      y.speedE ν ρ * sigmaDotFn Φ.PF β₀ (y.augUu ν ρ χ F) (y.augUv ν ρ χ T) := by
    rw [hqa, hqw]
    have hphi : y.phik Φ.PF ρ χ F T hβ = 0 := by
      have h0 : pinFnAt wPin ν y.β (y.remRu Φ.PF ρ χ F T hβ) (y.remRv Φ.PF ρ χ F T hβ) = y.k := by
        subst hy
        exact hk.symm
      unfold ChartState.phik
      rw [h0, sub_self, mul_zero]
    unfold rhsSt
    dsimp only
    rw [hphi]
    subst hy
    rfl
  rw [key]
  -- the profile norms
  obtain ⟨-, -, -, -, -, -, ⟨H7a, H7b, -⟩, -, -⟩ := h5 β₀ q5 ν hν
  have x1 := x2Norm_nonneg (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀)
  have x2 := x2Norm_nonneg (refA ν β₀) (refF0U ν β₀) (refF0V ν β₀)
  have x3 := x2Norm_nonneg (refA ν β₀) (refSdotU ν β₀) (refSdotV ν β₀)
  have x4 := x2Norm_nonneg (refA ν β₀) (Dyn.dilOp (refFaU ν β₀)) (Dyn.dilOp (refFaV ν β₀))
  have x5 := x2Norm_nonneg (refA ν β₀) (refFaDotU ν β₀) (refFaDotV ν β₀)
  have hNP : NH.eval (refA ν β₀) * Dyn.refP ν β₀ ≤ m * Dyn.refP ν β₀ := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have f1 : InL2 (refFaU ν β₀) := fun b hb => (h7 β₀ q7 b hb).1
  have f2 : InL2 (refFaV ν β₀) := fun b hb => (h7 β₀ q7 b hb).2.1
  have f3 : InL2 (refFaDotU ν β₀) := fun b hb => (h7 β₀ q7 b hb).2.2.1
  have f4 : InL2 (refFaDotV ν β₀) := fun b hb => (h7 β₀ q7 b hb).2.2.2
  have hPi0 : 0 ≤ (Dyn.refP ν β₀)⁻¹ := inv_nonneg.mpr hP0.le
  have hσ' : ∀ u v : ℝ → ℝ, ∀ M : ℝ, XB (refA ν β₀) u v M →
      |(Φ.PF.five β₀ hβ₀).sigmaFn u v| ≤ m * (Dyn.refP ν β₀)⁻¹ * M := by
    intro u v M h
    refine (hσ u v h.1 h.2.1).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hPi0) h.2.2 (x2Norm_nonneg _ _ _)
      (mul_nonneg (by linarith) hPi0)
  have hbm : |y.b| ≤ m * deltaScale M₀ ρ (refA ν β₀) β₀ := hb.trans (mul_le_mul_of_nonneg_right (by linarith) kΔ.le)
  have bFa : XB (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀) (m * Dyn.refP ν β₀) := ⟨f1 _ hapos, f2 _ hapos, by linarith⟩
  have bFd : XB (refA ν β₀) (refFaDotU ν β₀) (refFaDotV ν β₀) (m * Dyn.refP ν β₀) := ⟨f3 _ hapos, f4 _ hapos, by linarith⟩
  have bV : XB (refA ν β₀) (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T)
      (m * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹) := by
    refine ⟨v1 _ hapos, v2 _ hapos, v3.trans (add_le_add_left ?_ _)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0.le) kΔ.le
  have bD : XB (refA ν β₀) (Dyn.dilOp (y.cutVu ν ρ χ F)) (Dyn.dilOp (y.cutVv ν ρ χ T))
      (m * √(Dyn.refP ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹) := by
    refine ⟨w1 _ hapos, w2 _ hapos, w3.trans (add_le_add_left ?_ _)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) kΔ.le
  have bC : XB (refA ν β₀) (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x) (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x)
      (Dyn.refP ν β₀)⁻¹ := ⟨z1 _ hapos, z2 _ hapos, z3⟩
  have hU1 : InL2 (y.augUu ν ρ χ F) := by
    have h := v1.add_mul f1 y.b
    have e : y.augUu ν ρ χ F = fun x => y.cutVu ν ρ χ F x + y.b * refFaU ν β₀ x := by
      funext x; unfold ChartState.augUu; rw [hyβ]
    rw [e]; exact h
  have hU2 : InL2 (y.augUv ν ρ χ T) := by
    have h := v2.add_mul f2 y.b
    have e : y.augUv ν ρ χ T = fun x => y.cutVv ν ρ χ T x + y.b * refFaV ν β₀ x := by
      funext x; unfold ChartState.augUv; rw [hyβ]
    rw [e]; exact h
  have bU : XB (refA ν β₀) (y.augUu ν ρ χ F) (y.augUv ν ρ χ T)
      (m * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹ +
        m * deltaScale M₀ ρ (refA ν β₀) β₀ * (m * Dyn.refP ν β₀)) := by
    refine ((bV.add (bFa.smul y.b)).congr (u' := y.augUu ν ρ χ F) (v' := y.augUv ν ρ χ T) (fun x => ?_) fun x => ?_).mono ?_
    · unfold ChartState.augUu; rw [hyβ]
    · unfold ChartState.augUv; rw [hyβ]
    · have h := mul_le_mul_of_nonneg_right hbm (bFa.nonneg)
      linarith
  have hs7 : |sigmaDotFn Φ.PF β₀ (y.augUu ν ρ χ F) (y.augUv ν ρ χ T)| ≤
      m * (m * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹ +
        m * deltaScale M₀ ρ (refA ν β₀) β₀ * (m * Dyn.refP ν β₀)) :=
    (q4 hβ₀ _ _ hU1 hU2).trans (mul_le_mul (by linarith) bU.2.2 (x2Norm_nonneg _ _ _) (by linarith))
  -- the coefficients
  have hcw := (hψ .weak (by simp [centralModes])).2
  have hca := (hψ .amp (by simp [centralModes])).2
  rw [div_eq_mul_inv] at hcw hca
  have hNm : N1.eval (refA ν β₀) * (Dyn.refP ν β₀)⁻¹ ≤ m * (Dyn.refP ν β₀)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hPi0
  have hα3 : |α 3| ≤ 2 * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ := by
    refine hα.2.2.2.trans ?_
    have h := Pamp.recip_le_one hPamp ha0
    have h0 := mul_nonneg hP0.le kΔ.le
    have h1 := mul_le_mul_of_nonneg_right h h0
    unfold PosPoly.recip at h1 ⊢
    linarith
  have hqa2 : |qa| ≤ 2 * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + 1 := by
    have h : |qa| ≤ |qa - α 3| + |α 3| := by
      calc |qa| = |(qa - α 3) + α 3| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    linarith
  have hsqP : √(Dyn.refP ν β₀) ≤ Dyn.refP ν β₀ := Real.sqrt_le_iff.mpr ⟨hP0.le, by nlinarith only [hP1]⟩
  have hPPi : Dyn.refP ν β₀ * (Dyn.refP ν β₀)⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
  have ham1 : refA ν β₀ ≤ m := by linarith
  have hBi0 : 0 ≤ (y.B ρ)⁻¹ := inv_nonneg.mpr kB.le
  have hbase := rhs_arith (m := m) (P := Dyn.refP ν β₀) (Pi := (Dyn.refP ν β₀)⁻¹) (sP := √(Dyn.refP ν β₀))
    (Δ := deltaScale M₀ ρ (refA ν β₀) β₀) (Bi := (y.B ρ)⁻¹) (μ := refMu ν β₀) (e := y.speedE ν ρ) (ε := y.eps ν ρ)
    (a := refA ν β₀) (b := y.b) (by linarith) hP1 hPPi hPi0 (inv_le_one_of_one_le₀ hP1) (Real.sqrt_nonneg _) hsqP kΔ.le kΔ1
    hBi0 kB1 kμ kμ1 sp1 (sp2.trans (mul_le_mul_of_nonneg_right (by linarith) hBi0)) sp3
    (sp4.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) hBi0) _)) ha0 ham1 hbm (hcw.trans hNm)
    (eg2.trans ham1) hqw1 (hca.trans hNm) eg1 hqa2 (hσ' _ _ _ bD) (hσ' _ _ _ bC) (hσ' _ _ _ hsrc) (hσ' _ _ _ bFd)
    (hσ' _ _ _ bFa) hs7
  refine hbase.trans ?_
  rw [hm]
  exact kfin

end ThermoBlowup.Datum
