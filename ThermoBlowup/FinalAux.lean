import ThermoBlowup.FinalSmooth
import ThermoBlowup.FinalMainsec
import ThermoBlowup.FinalProfileHyp
import ThermoBlowup.TermStatic
import ThermoBlowup.DynCutSmall
import ThermoBlowup.HotFlatTheorem
import ThermoBlowup.DynVIIB2a

/-!
# Static facts on the final family

The auxiliary static inputs of `rc9:negl` and `rc9:admissible`: position of the frame eigenvalues, the frame factor `ϖ₁`,
the pin coefficient of the amplitude mode, monotonicity of the scales, the profile on compact sets and on `[Ξ, 2Ξ]`, the
spatial flattening.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Terminal

namespace ThermoBlowup.Dyn.Final

/-- The spatial flattening of `hotflatv5:theorem` exists. -/
theorem exists_hotFlattening {R : ℝ} (hR : 0 < R) : ∃ ell : ℝ → ℝ, IsHotFlattening R ell := by
  obtain ⟨-, C, -, -, h1, -, h2, h3, h4, -⟩ := hot_flat_theorem (ρ := 2) (R := R) (Fs := 1) (Cd := 1) (Cw := 1)
    le_rfl hR zero_le_one zero_le_one
  exact ⟨_, h1, fun X hX => h2 X hX.2, fun X hX => h3 X hX, fun X _ => ⟨(h4 X).1, (h4 X).2.1⟩, C, fun X _ => (h4 X).2.2⟩

section Eig

variable {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)

include Φ in
lemma hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩

/-- `λ₁/a → 1`, `λ₂/a → 2` for the final family. -/
theorem frame_eigs {ε : ℝ} (hε : 0 < ε) : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    |(Φ.PF.five β hβ).eig .frame1 / refA ν β - 1| ≤ ε ∧ |(Φ.PF.five β hβ).eig .frame2 / refA ν β - 2| ≤ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  filter_upwards [Metric.tendsto_nhds.mp h1 ε hε, Metric.tendsto_nhds.mp h2 ε hε] with β a1 a2 hβ
  rw [Real.dist_eq] at a1 a2
  rw [Φ.eig_eq, Φ.eig_eq]
  exact ⟨a1.le, a2.le⟩

/-- `μ ≤ ηa` for large `β`. -/
lemma ev_mu (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β in atTop, 0 < refMu ν β ∧ refMu ν β ≤ η * refA ν β := by
  obtain ⟨Np, h⟩ := profileHypH1_H9_unif
  obtain ⟨β₁, h1⟩ := h canonCutsData
  obtain ⟨β₂, h2⟩ := DynCold.ref_far_envelopes
  have hν0 : 0 < ν := by linarith [hν.1]
  filter_upwards [eventually_ge_atTop β₁, eventually_ge_atTop β₂, ev_poly hν Np (κ := 1) one_pos hη,
    ev_scales hν] with β b1 b2 h3 ⟨s1, s2, s3, s4, s5, _⟩
  obtain ⟨⟨-, -, -, e, -⟩, -⟩ := h1 β b1 ν hν
  have hP1 : 1 ≤ refP ν β := s1.le.trans s5
  have hP0 : 0 < refP ν β := by linarith
  have hβ0 : 0 < β := by linarith
  have hL : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν.2
  have hN0 : 0 ≤ Np.eval (refA ν β) := Np.eval_nonneg (by linarith)
  have e1 : refP ν β ^ (-ν⁻¹) ≤ β ^ (-(1 : ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hβ0 s5 (by norm_num))
  refine ⟨(h2 β b2 ν hν).1.1, e.trans ((mul_le_mul_of_nonneg_left e1 hN0).trans (h3.trans ?_))⟩
  have ha1 : 1 ≤ refA ν β := by linarith
  nlinarith

/-- `a + μ ≤ λ₂`. -/
theorem eig_frame2_ge : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    refA ν β + refMu ν β ≤ (Φ.PF.five β hβ).eig .frame2 := by
  filter_upwards [frame_eigs Φ (ε := 1 / 2) (by norm_num), ev_mu (hνI Φ) (η := 1 / 2) (by norm_num),
    ev_scales (hνI Φ)] with β h1 h2 ⟨_, s2, s3, _⟩ hβ
  have ha0 : 0 < refA ν β := by linarith
  have h3 := (abs_le.mp (h1 hβ).2).1
  have h4 : (3 / 2 : ℝ) ≤ (Φ.PF.five β hβ).eig .frame2 / refA ν β := by linarith
  have h5 := (le_div_iff₀ ha0).mp h4
  linarith [h2.2]

/-- `ϖ₁ = (N(a)P)^{Lδ₁} ≤ P^κ` for every `κ > 0` and all large `β`. -/
theorem frameVarpi_frame1_le (Np : PosPoly) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    frameVarpi ν β ((Φ.PF.five β hβ).eig .frame1) Np ≤ refP ν β ^ κ := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hlog : ∀ᶠ β : ℝ in atTop, 32 / κ ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [frame_eigs Φ (ε := κ / 16) (by positivity), ev_mu hν (η := κ / 16) (by positivity),
    ev_scales hν, ev_poly hν Np (κ := 1) one_pos one_pos, hlog] with β h1 h2 ⟨s1, s2, s3, s4, s5, _⟩ h3 h4 hβ
  have ha0 : 0 < refA ν β := by linarith
  have hβ0 : 0 < β := by linarith
  have hP1 : 1 ≤ refP ν β := s1.le.trans s5
  have hP0 : 0 < refP ν β := by linarith
  have hNP : Np.eval (refA ν β) ≤ refP ν β := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hβ0] at h3
    exact h3.trans s5
  have hN0 : 0 ≤ Np.eval (refA ν β) := Np.eval_nonneg ha0.le
  have hlP : 32 / κ ≤ Real.log (refP ν β) := h4.trans (Real.log_le_log hβ0 s5)
  have hlP0 : 0 < Real.log (refP ν β) := lt_of_lt_of_le (by positivity) hlP
  set l := (Φ.PF.five β hβ).eig .frame1
  have hd0 : 0 ≤ frameDelta ν β l := by unfold frameDelta; positivity
  have hd : frameDelta ν β l ≤ κ / 4 := by
    unfold frameDelta
    have e1 : 2 / Real.log (refP ν β) ≤ κ / 16 := by
      rw [div_le_iff₀ hlP0]
      have := mul_le_mul_of_nonneg_left hlP (by positivity : 0 ≤ κ / 16)
      have e : κ / 16 * (32 / κ) = 2 := by field_simp; norm_num
      linarith
    have e2 : 1 - (l - refMu ν β) / refA ν β ≤ κ / 8 := by
      have h5 := (abs_le.mp (h1 hβ).1).1
      have h6 : refMu ν β / refA ν β ≤ κ / 16 := by rw [div_le_iff₀ ha0]; exact h2.2
      rw [sub_div]
      linarith
    have e3 : max 0 (1 - (l - refMu ν β) / refA ν β) ≤ κ / 8 := max_le (by positivity) e2
    linarith
  have hL : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  have he0 : 0 ≤ ν⁻¹ * frameDelta ν β l := mul_nonneg (inv_nonneg.mpr hν0.le) hd0
  have he : 2 * (ν⁻¹ * frameDelta ν β l) ≤ κ := by
    have := mul_le_mul hL hd hd0 two_pos.le
    linarith
  unfold frameVarpi
  have hsq : Np.eval (refA ν β) * refP ν β ≤ refP ν β ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right hNP hP0.le
  refine (Real.rpow_le_rpow (mul_nonneg hN0 hP0.le) hsq he0).trans ?_
  rw [← Real.rpow_mul hP0.le]
  exact Real.rpow_le_rpow_of_exponent_le hP1 he

/-- `|c_amp| ≤ N(a)/P`, `|c_s| ≤ N(a)/P`. -/
theorem pinCoeff_central_le : ∃ N : PosPoly, ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β, ∀ i ∈ centralModes,
    |(Φ.PF.five β hβ).pinCoeff i| ≤ N.eval (refA ν β) / refP ν β := by
  obtain ⟨N, βc, h0, h1⟩ := final_mainsec Φ canonCutsData
  refine ⟨N, ?_⟩
  filter_upwards [eventually_ge_atTop βc, ev_scales (hνI Φ)] with β hb ⟨s1, s2, s3, s4, s5, _⟩ hβ i hi
  have hP0 : 0 < refP ν β := by linarith
  have h2 := ((h1 β hβ hb).2.2.2.2.2.2.1 i hi).2
  rw [le_div_iff₀ hP0]
  linarith

end Eig

section Profile

variable {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)

include hν

/-- The scales are increasing in `β`. -/
lemma ev_mono : ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ β ≥ β₀, refA ν β₀ ≤ refA ν β ∧ refP ν β₀ ≤ refP ν β := by
  obtain ⟨β₁, -, h⟩ := V.refA_log_lip
  obtain ⟨β₂, h2⟩ := eventually_atTop.mp (ev_scales hν)
  refine ⟨max β₁ β₂, fun β₀ h0 β hβ => ?_⟩
  obtain ⟨a1, a2⟩ := max_le_iff.mp h0
  have e1 : refA ν β₀ ≤ refA ν β := (h ν hν).1.monotoneOn a1 (a1.trans hβ) hβ
  obtain ⟨-, s2, s3, -⟩ := h2 β₀ a2
  exact ⟨e1, V.Pstar_mono_Ici (by linarith) e1⟩

/-- `|y_h(x)| ≤ 3P(1+x)` for `|h| ≤ 1`. -/
lemma yh_le (hν2 : ν < 1) : ∀ᶠ β in atTop, ∀ (K h k τ : ℝ), |h| ≤ 1 → ∀ x ≥ 0,
    |(ChartState.mk β K h k τ).yh ν x| ≤ 3 * refP ν β * (1 + x) := by
  obtain ⟨Cy, β₁, -, -, h⟩ := VIIB.yh_xNorm_le hν.1 hν2
  filter_upwards [eventually_ge_atTop β₁] with β hβ K h' k τ hh x hx
  exact (h β hβ h' hh).2.1 x hx

/-- The physical radius `Ξ = R/λ` is large, and on `[Ξ, 2Ξ]` the reference state is of size `(B+1)(1+x)`. -/
lemma annulus_envelope {ρ : ℕ} (hρ : 2 ≤ ρ) {R Kplus Xc : ℝ} (hR : 0 < R) (hK : 0 < Kplus) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → ∀ h : ℝ, |h| ≤ 1 →
      let y₀ : ChartState := ⟨β, K, h, 0, 0⟩
      Xc + 1 ≤ y₀.Xi ρ R ∧ ∀ x ≥ y₀.Xi ρ R,
        |profF ν β x| + |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x| ≤ (ρ + 65) * (y₀.B ρ + 1) * (1 + x) := by
  obtain ⟨β₂, h2⟩ := DynCold.ref_far_envelopes
  have hlog : ∀ᶠ β : ℝ in atTop, 2 * (|Real.log ((|Xc| + 3) / R)| + 1) ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop β₂, ev_scales hν, ev_B hν hρ hK 5, ev_logP hν, ev_logP3 hν 0, hlog] with β b2
    ⟨s1, s2, s3, s4, s5, _⟩ hB hW hW3 hl K hK0 hK1 h hh
  obtain ⟨B1, B2⟩ := hB K hK0 hK1
  have hβ0 : 0 < β := by linarith
  have hX3 : 0 < |Xc| + 3 := by positivity
  -- `λ ≤ R/(|X_c|+3)`
  have hlam : (ChartState.mk β K h 0 0).lam ρ ≤ R / (|Xc| + 3) := by
    unfold ChartState.lam
    have e1 : (calW β - chartB ρ β K) / 2 + h ≤ -Real.log ((|Xc| + 3) / R) := by
      have h1 := (abs_le.mp hh).2
      have h3 := le_abs_self (Real.log ((|Xc| + 3) / R))
      have h4 := hW.2
      linarith
    refine (Real.exp_le_exp.mpr e1).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hlam0 : 0 < (ChartState.mk β K h 0 0).lam ρ := Real.exp_pos _
  have hXi : |Xc| + 3 ≤ (ChartState.mk β K h 0 0).Xi ρ R := by
    unfold ChartState.Xi
    rw [le_div_iff₀ hlam0]
    have := mul_le_mul_of_nonneg_left hlam hX3.le
    rwa [mul_div_cancel₀ _ hX3.ne'] at this
  refine ⟨by linarith [le_abs_self Xc], fun x hx => ?_⟩
  have hx2 : 2 ≤ x := by linarith [abs_nonneg Xc]
  obtain ⟨⟨-, -, -, p1, -⟩, h3⟩ := h2 β b2 ν hν
  obtain ⟨f0, f1, -, -, -, -, w1, -⟩ := h3 x hx2
  have hB0 : 5 ≤ (ChartState.mk β K h 0 0).B ρ := B2
  have e1 : |profF ν β x| ≤ 1 + x := by
    rw [abs_of_pos f0]
    have q1 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + x := Real.rpow_one _
    have q2 : profF ν β x ≤ refP ν β * profF ν β x := le_mul_of_one_le_left f0.le p1
    linarith
  have e2 : |(ChartState.mk β K h 0 0).yh ν x| ≤ 64 * (1 + x) := by
    have : (ChartState.mk β K h 0 0).yh ν x = (profW ν β x - calW β) - 2 * h := by
      unfold ChartState.yh ChartState.Wh; dsimp only; ring
    rw [this]
    have q1 := abs_sub (profW ν β x - calW β) (2 * h)
    have q2 : |2 * h| ≤ 2 := by rw [abs_mul, abs_two]; linarith
    have q3 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have e3 : |(ρ : ℝ) * (ChartState.mk β K h 0 0).B ρ + (ChartState.mk β K h 0 0).yh ν x| ≤
      ρ * (ChartState.mk β K h 0 0).B ρ + 64 * (1 + x) := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) e2)
    exact mul_nonneg hρ0 (by linarith)
  set B := (ChartState.mk β K h 0 0).B ρ
  have h1x : 1 ≤ 1 + x := by linarith
  have e4 : (ρ : ℝ) * B ≤ ρ * (B + 1) * (1 + x) := by
    have q1 : (ρ : ℝ) * B ≤ ρ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hρ0
    have q2 : (ρ : ℝ) * (B + 1) ≤ ρ * (B + 1) * (1 + x) :=
      le_mul_of_one_le_right (mul_nonneg hρ0 (by linarith)) h1x
    exact q1.trans q2
  have e5 : 65 * (1 + x) ≤ 65 * (B + 1) * (1 + x) := by
    have : (65 : ℝ) ≤ 65 * (B + 1) := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have e6 : ((ρ : ℝ) + 65) * (B + 1) * (1 + x) = ρ * (B + 1) * (1 + x) + 65 * (B + 1) * (1 + x) := by ring
  rw [e6]
  linarith

/-- The fuel profile is nonnegative. -/
lemma ev_profF_nonneg (hν2 : ν < 1) : ∀ᶠ β in atTop, ∀ x : ℝ, 0 ≤ profF ν β x := by
  obtain ⟨β₁, h1, h⟩ := VIIB.profile_baseline_large hν.1 hν2
  filter_upwards [eventually_ge_atTop β₁] with β hβ x
  have h2 := (h β hβ).2.2.2.2.2.2.2.2.1 |x| (abs_nonneg x)
  have : profF ν β |x| = profF ν β x := by unfold profF; rw [abs_abs]
  rw [← this]; exact h2.1.le

end Profile

end ThermoBlowup.Dyn.Final
