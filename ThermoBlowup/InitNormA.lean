import ThermoBlowup.InitPhaseF
import ThermoBlowup.DynPF5
import ThermoBlowup.DynVIIA11

/-!
# Proposition `rc9:initialstate`: the observation norm `Y₀` for continuous pairs
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-! ### Calculus of the observation norm -/

/-- A continuous pair with `√E·u ∈ L²(e^{−ax²/2})` and `‖(u, v)‖_{Y₀} ≤ B`. -/
def YB (a P M : ℝ) (E u v : ℝ → ℝ) (B : ℝ) : Prop :=
  Continuous u ∧ Continuous v ∧ L2a a (fun x => √(E x) * u x) ∧ y0FnNorm a P M E u v ≤ B

section YBCalc

variable {a P M B B' : ℝ} {E u v u' v' : ℝ → ℝ}

lemma YB.bdd (hP : 0 < P) (hu : Continuous u) (hv : Continuous v) :
    BddAbove ((fun x => max |u x| |v x|) '' stripSet P M) :=
  (VI.isCompact_stripSet hP).bddAbove_image (hu.abs.max hv.abs).continuousOn

lemma l2_int (h : L2a a u) : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := VIIB.integrableOn_sq_of_memLp h

lemma YB.add (ha : 0 < a) (hP : 0 < P) (hE : Continuous E) (h : YB a P M E u v B) (h' : YB a P M E u' v' B') :
    YB a P M E (fun x => u x + u' x) (fun x => v x + v' x) (B + B') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨h1.add h1', h2.add h2', ?_, ?_⟩
  · have h5 := l2_add h3 h3'
    have e : (fun x => √(E x) * (u x + u' x)) = fun x => √(E x) * u x + √(E x) * u' x := by funext x; ring
    rw [e]; exact h5
  · refine (VI.y0FnNorm_add_le ha (YB.bdd hP h1 h2) (YB.bdd hP h1' h2') (l2_int h3) (l2_int h3')
      (hE.sqrt.mul h1).aestronglyMeasurable (hE.sqrt.mul h1').aestronglyMeasurable).trans (add_le_add h4 h4')

lemma YB.smul (c : ℝ) (h : YB a P M E u v B) : YB a P M E (fun x => c * u x) (fun x => c * v x) (|c| * B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨continuous_const.mul h1, continuous_const.mul h2, ?_, ?_⟩
  · have h5 := l2_smul c h3
    have e : (fun x => √(E x) * (c * u x)) = fun x => c * (√(E x) * u x) := by funext x; ring
    rw [e]; exact h5
  · rw [PF.y0FnNorm_const_mul]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

lemma YB.mono (h : YB a P M E u v B) (hB : B ≤ B') : YB a P M E u v B' := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hB⟩

/-- A pair which is small on the strip and in `X²` is small in `Y₀`. -/
lemma YB.of_strip {S X : ℝ} (ha : 1 ≤ a) (hP : 0 < P) (hS : 0 ≤ S) (hE : Continuous E)
    (hE1 : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ Real.exp 10 * P ^ 2) (hu : Continuous u) (hv : Continuous v)
    (hX : XB a u v X) (h : ∀ x ∈ stripSet P M, |u x| ≤ S ∧ |v x| ≤ S) :
    YB a P M E u v (S + Real.exp 5 * P * X) := by
  have ha0 : 0 < a := by linarith
  have hs : ∀ x, 0 ≤ x → √(E x) ≤ Real.exp 5 * P := by
    intro x hx
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (hE1 x hx).2.trans (le_of_eq ?_)⟩
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have hP5 : 0 ≤ Real.exp 5 * P := by positivity
  have hL : L2a a (fun x => √(E x) * u x) := by
    have h1 : L2a a fun x => Real.exp 5 * P * u x := l2_smul _ hX.1
    refine MemLp.mono h1 ((Complex.continuous_ofReal.comp (hE.sqrt.mul hu)).aestronglyMeasurable) ?_
    have h2 : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
      unfold ouMeasure
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [h2] with x hx
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hP5]
    exact mul_le_mul_of_nonneg_right (hs x hx.le) (abs_nonneg _)
  refine ⟨hu, hv, hL, ?_⟩
  unfold y0FnNorm
  have h1 : stripSupFn P M u v ≤ S := by
    unfold stripSupFn
    rcases (stripSet P M).eq_empty_or_nonempty with he | hne
    · rw [he, image_empty, Real.sSup_empty]; exact hS
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact max_le (h x hx).1 (h x hx).2
  have h2 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have h3 : xNorm a (fun x => √(E x) * u x) ≤ Real.exp 5 * P * X := by
    have k1 : xNorm a (fun x => √(E x) * u x) ≤ xNorm a (fun x => Real.exp 5 * P * u x) := by
      unfold xNorm
      refine Real.sqrt_le_sqrt (setIntegral_mono_on (l2_int hL) (l2_int (l2_smul _ hX.1)) measurableSet_Ioi fun x hx => ?_)
      refine mul_le_mul_of_nonneg_right ?_ (gw_pos _ _).le
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs x (le_of_lt hx)) 2) (sq_nonneg _)
    refine k1.trans ?_
    rw [V.xNorm_const_mul, abs_of_nonneg hP5]
    exact mul_le_mul_of_nonneg_left ((VIIB.xNorm_le_x2Norm_left (l2_int hX.1) (l2_int hX.2.1)).trans hX.2.2) hP5
  have h4 := mul_le_mul h2 h3 (xNorm_nonneg _ _) zero_le_one
  rw [one_mul] at h4
  exact add_le_add h1 h4

end YBCalc

end ThermoBlowup.Datum
