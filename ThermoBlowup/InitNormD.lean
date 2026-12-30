import ThermoBlowup.InitNormC

/-!
# Proposition `rc9:initialstate`: negligible fields at their own scale
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- The strip lies in `[0, 2]`. -/
lemma ev_strip_le {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (M : ℝ) :
    ∀ᶠ β in atTop, ∀ x ∈ stripSet (Dyn.refP ν β) M, 0 ≤ x ∧ x ≤ 2 := by
  filter_upwards [ev_scales hν, ev_cut hν (k := max M 1) (le_max_right _ _)] with β ⟨s1, s2, s3, _, s5, _⟩ ⟨_, c2⟩ x hx
  obtain ⟨hx0, hxs⟩ := hx
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hlog : 0 ≤ Real.log (Dyn.refP ν β) := Real.log_nonneg hP1
  refine ⟨hx0, le_trans ?_ c2⟩
  have h1 := (abs_le.mp hxs).2
  have h2 : M * Real.log (Dyn.refP ν β) ≤ max M 1 * Real.log (Dyn.refP ν β) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
  unfold cutPoint
  unfold Dyn.etaCoord at h1
  have h3 : Dyn.refP ν β * (x - 1) ≤ max M 1 * Real.log (Dyn.refP ν β) - innerC0 := by linarith
  have h4 : x - 1 ≤ (max M 1 * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β := by
    rw [le_div_iff₀ hP0]; linarith
  linarith

lemma sqrtE_l2 {a P : ℝ} {E u : ℝ → ℝ} (hP : 0 < P) (hE : Continuous E)
    (hE1 : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ Real.exp 10 * P ^ 2) (hu : Continuous u) (h : L2a a u) :
    L2a a (fun x => √(E x) * u x) := by
  have hs : ∀ x, 0 ≤ x → √(E x) ≤ Real.exp 5 * P := by
    intro x hx
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (hE1 x hx).2.trans (le_of_eq ?_)⟩
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have hP5 : 0 ≤ Real.exp 5 * P := by positivity
  have h1 : L2a a fun x => Real.exp 5 * P * u x := l2_smul _ h
  refine MemLp.mono h1 ((Complex.continuous_ofReal.comp (hE.sqrt.mul hu)).aestronglyMeasurable) ?_
  have h2 : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    unfold ouMeasure
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [h2] with x hx
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hP5]
  exact mul_le_mul_of_nonneg_right (hs x hx.le) (abs_nonneg _)

/-- A negligible field at its own scale: `|ℓρ| ≤ P^{−H₀−1}` and `‖ρ‖_{X²} ≤ P^{−H₀}`. -/
lemma ev_negl {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    ∀ u v : ℝ → ℝ, IsNegligible Φ.PF C β u v →
      Dyn.refP ν β * |pinFnAt wPin ν β u v| ≤ Dyn.refP ν β ^ (-C.H0) ∧ x2Norm (refA ν β) u v ≤ Dyn.refP ν β ^ (-C.H0) := by
  have hν := hνI Φ
  filter_upwards [ev_scales hν] with β ⟨s1, s2, s3, _, s5, _⟩ hβ u v h
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨hdom, h4⟩ := h3 β hβ le_rfl
  have h5 := h4 (refA ν β) ⟨by linarith, by linarith⟩
  dsimp only at h5
  rw [div_self hP0.ne', Real.one_rpow, mul_one] at h5
  have hcut : 0 ≤ cutPoint C.Kout (Dyn.refP ν β) := by
    unfold cutPoint
    have h6 := C.hKout_eq
    have h7 := C.hKin_gt_K1
    have h8 : innerC0 ≤ C.Kout * Real.log (Dyn.refP ν β) := by
      have k1 : 1 ≤ Real.log (Dyn.refP ν β) := by
        have := Real.log_le_log (by linarith : 0 < β) s5
        linarith
      have k2 : |innerC0| ≤ C.Kout := by
        have k3 : 0 ≤ C.Kin := by linarith [C.hK0, C.hK01, C.hKf]
        have := abs_nonneg innerC0
        rw [h6]; linarith
      have k4 : 0 ≤ C.Kout := (abs_nonneg _).trans k2
      calc innerC0 ≤ |innerC0| := le_abs_self _
        _ ≤ C.Kout * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left k1 k4
    have h9 : 0 ≤ (C.Kout * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β := div_nonneg (by linarith) hP0.le
    linarith
  have hprep := VIIA.prepFnNorm_nonneg (a := refA ν β) (H := C.H) (J := C.Jsp) hP0.le hcut
    (fun x => (ouRep (Φ.PF.coupled β hβ).ha ((((refA ν β : ℝ) : ℂ) • ((R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
      R10.toLpOU (refA ν β) (fun x => (v x : ℂ))) : H2Space (refA ν β)) - (Φ.PF.five β hβ).artOp ⟨_, hdom⟩).1) |x|).re)
    (fun x => (ouRep (Φ.PF.coupled β hβ).ha ((((refA ν β : ℝ) : ℂ) • ((R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
      R10.toLpOU (refA ν β) (fun x => (v x : ℂ))) : H2Space (refA ν β)) - (Φ.PF.five β hβ).artOp ⟨_, hdom⟩).2) |x|).re)
  have hx := x2Norm_nonneg (refA ν β) u v
  have hsq : 1 ≤ √(Dyn.refP ν β) := Real.one_le_sqrt.mpr hP1
  have h10 : x2Norm (refA ν β) u v ≤ √(Dyn.refP ν β) * x2Norm (refA ν β) u v := le_mul_of_one_le_left hx hsq
  have h11 : 0 ≤ Dyn.refP ν β * |pinFnAt wPin ν β u v| := mul_nonneg hP0.le (abs_nonneg _)
  constructor <;> linarith

end ThermoBlowup.Datum
