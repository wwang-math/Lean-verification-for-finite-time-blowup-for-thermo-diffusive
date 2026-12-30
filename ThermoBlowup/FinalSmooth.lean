import ThermoBlowup.DynVIIB3a
import ThermoBlowup.DynVIIC5
import ThermoBlowup.DynV1

/-!
# The columns are smooth on the whole line

The even extensions of the columns `φ_i`, `χ_i` solve a linear second-order system with smooth coefficients on all of `ℝ`,
hence they are `C^∞`. The four-parameter data `F₀(α)`, `T₀(α)` of `rc9:datum` are then jointly smooth in `(α, X)` as long as
`1 + 2b₀(α) > 0`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIC

namespace ThermoBlowup.Dyn.Final

/-- A solution of a linear second-order system with smooth coefficients is smooth. -/
lemma contDiff_of_linear_system {u u1 u2 v v1 v2 p q r s p' q' r' s' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u1 x) x) (hu1 : ∀ x, HasDerivAt u1 (u2 x) x) (hv : ∀ x, HasDerivAt v (v1 x) x)
    (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (e1 : ∀ x, u2 x = p x * u1 x + q x * u x + r x * v x + s x)
    (e2 : ∀ x, v2 x = p' x * v1 x + q' x * v x + r' x * u x + s' x)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s)
    (hp' : ContDiff ℝ ∞ p') (hq' : ContDiff ℝ ∞ q') (hr' : ContDiff ℝ ∞ r') (hs' : ContDiff ℝ ∞ s') :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v := by
  have du : deriv u = u1 := funext fun x => (hu x).deriv
  have du1 : deriv u1 = fun x => p x * u1 x + q x * u x + r x * v x + s x := funext fun x => by
    rw [(hu1 x).deriv, e1]
  have dv : deriv v = v1 := funext fun x => (hv x).deriv
  have dv1 : deriv v1 = fun x => p' x * v1 x + q' x * v x + r' x * u x + s' x := funext fun x => by
    rw [(hv1 x).deriv, e2]
  have Du : Differentiable ℝ u := fun x => (hu x).differentiableAt
  have Du1 : Differentiable ℝ u1 := fun x => (hu1 x).differentiableAt
  have Dv : Differentiable ℝ v := fun x => (hv x).differentiableAt
  have Dv1 : Differentiable ℝ v1 := fun x => (hv1 x).differentiableAt
  have key : ∀ n : ℕ, ContDiff ℝ n u ∧ ContDiff ℝ n v ∧ ContDiff ℝ n u1 ∧ ContDiff ℝ n v1 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, contDiff_zero]
      exact ⟨Du.continuous, Dv.continuous, Du1.continuous, Dv1.continuous⟩
    | succ n ih =>
      obtain ⟨a1, a2, a3, a4⟩ := ih
      have step : ∀ {g g' : ℝ → ℝ}, Differentiable ℝ g → deriv g = g' → ContDiff ℝ n g' →
          ContDiff ℝ (n + 1 : ℕ) g := fun hd he h => by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨hd, fun h => by simp at h, by rw [he]; exact h⟩
      have le : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ n g := fun h => h.of_le (by exact_mod_cast le_top)
      exact ⟨step Du du a3, step Dv dv a4,
        step Du1 du1 (((((le hp).mul a3).add ((le hq).mul a1)).add ((le hr).mul a2)).add (le hs)),
        step Dv1 dv1 (((((le hp').mul a4).add ((le hq').mul a2)).add ((le hr').mul a1)).add (le hs'))⟩
  exact ⟨contDiff_infty.mpr fun n => (key n).1, contDiff_infty.mpr fun n => (key n).2.1⟩

/-- The derivative of an even function is odd, its second derivative even. -/
lemma even_derivs {g g1 g2 : ℝ → ℝ} (he : ∀ x, g (-x) = g x) (h1 : ∀ x, HasDerivAt g (g1 x) x)
    (h2 : ∀ x, HasDerivAt g1 (g2 x) x) : (∀ x, g1 (-x) = -g1 x) ∧ ∀ x, g2 (-x) = g2 x := by
  have o1 : ∀ x, g1 (-x) = -g1 x := fun x => by
    have a := (h1 (-x)).comp x (hasDerivAt_neg x)
    have b : g ∘ Neg.neg = g := funext he
    rw [b] at a
    have := a.unique (h1 x)
    linarith
  refine ⟨o1, fun x => ?_⟩
  have a := (h2 (-x)).comp x (hasDerivAt_neg x)
  have b : g1 ∘ Neg.neg = fun y => -g1 y := funext o1
  rw [b] at a
  have := a.unique (h2 x).neg
  linarith

/-- **The columns are `C^∞` on `ℝ`** for every profile family and all large `β`. -/
theorem columns_contDiff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ContDiff ℝ ∞ (profF ν β) ∧ ContDiff ℝ ∞ (profW ν β) ∧
      ContDiff ℝ ∞ (profF' ν β) ∧ ContDiff ℝ ∞ (profW' ν β) ∧
      ∀ i : ModeIdx, ContDiff ℝ ∞ ((PF.five β hβ).phiU i) ∧ ContDiff ℝ ∞ ((PF.five β hβ).phiV i) ∧
        ContDiff ℝ ∞ ((PF.five β hβ).chiU i) ∧ ContDiff ℝ ∞ ((PF.five β hβ).chiV i) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₂, h2, hcl⟩ := VIIB.phi_classical_ode PF hν1 hν2
  obtain ⟨β₃, -, h3⟩ := V.prof_physODE_and_smooth
  refine ⟨max β₂ β₃, h2.trans (le_max_left _ _), fun β hβ hb => ?_⟩
  obtain ⟨b2, b3⟩ := max_le_iff.mp hb
  obtain ⟨hode, sF, sW⟩ := h3 ν ⟨hν1, hν2.le⟩ β b3
  have sF' : ContDiff ℝ ∞ (profF' ν β) := by
    have : deriv (profF ν β) = profF' ν β := funext fun x => (hode x).1.deriv
    rw [← this]; exact (contDiff_infty_iff_deriv.mp sF).2
  have sW' : ContDiff ℝ ∞ (profW' ν β) := by
    have : deriv (profW ν β) = profW' ν β := funext fun x => (hode x).2.2.1.deriv
    rw [← this]; exact (contDiff_infty_iff_deriv.mp sW).2
  have sE : ContDiff ℝ ∞ (profEvalE ν β) := sW.exp
  refine ⟨sF, sW, sF', sW', fun i => ?_⟩
  obtain ⟨u1, u2, v1, v2, hu, hu1, hv, hv1, -, -, -, -, -, -, -, hq⟩ := hcl β hβ b2 i
  set u := (PF.five β hβ).phiU i with hudef
  set v := (PF.five β hβ).phiV i with hvdef
  set l := (PF.five β hβ).eig i
  have eu : ∀ x, u (-x) = u x := fun x => by rw [hudef]; unfold FiveModeData.phiU; rw [abs_neg]
  have ev : ∀ x, v (-x) = v x := fun x => by rw [hvdef]; unfold FiveModeData.phiV; rw [abs_neg]
  have eE : ∀ x, profEvalE ν β (-x) = profEvalE ν β x := fun x => by unfold profEvalE profW; rw [abs_neg]
  have eF : ∀ x, profF ν β (-x) = profF ν β x := fun x => by unfold profF; rw [abs_neg]
  obtain ⟨ou, eu2⟩ := even_derivs eu hu hu1
  obtain ⟨ov, ev2⟩ := even_derivs ev hv hv1
  have q1 : ∀ x, l * u x - (ν * u2 x - refA ν β * x * u1 x) - refMu ν β * u x +
      profEvalE ν β x * (u x + profF ν β x * v x) = 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · exact (hq x hx).2.2.2.2.1
    · have h := (hq (-x) (by linarith)).2.2.2.2.1
      simp only [eu, ev, eE, eF, eu2, ou] at h
      linarith only [h]
  have q2 : ∀ x, l * v x - (v2 x - refA ν β * x * v1 x) -
      ν⁻¹ * profEvalE ν β x * (u x + profF ν β x * v x) = 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · exact (hq x hx).2.2.2.2.2
    · have h := (hq (-x) (by linarith)).2.2.2.2.2
      simp only [eu, ev, eE, eF, ev2, ov] at h
      linarith only [h]
  obtain ⟨su, sv⟩ := contDiff_of_linear_system hu hu1 hv hv1
    (p := fun x => ν⁻¹ * refA ν β * x) (q := fun x => ν⁻¹ * (l - refMu ν β + profEvalE ν β x))
    (r := fun x => ν⁻¹ * (profEvalE ν β x * profF ν β x)) (s := fun _ => 0)
    (p' := fun x => refA ν β * x) (q' := fun x => l - ν⁻¹ * (profEvalE ν β x * profF ν β x))
    (r' := fun x => -(ν⁻¹ * profEvalE ν β x)) (s' := fun _ => 0)
    (fun x => by
      have h := q1 x
      have : ν * u2 x = refA ν β * x * u1 x + (l - refMu ν β + profEvalE ν β x) * u x +
          profEvalE ν β x * profF ν β x * v x := by linarith only [h]
      calc u2 x = ν⁻¹ * (ν * u2 x) := by field_simp
        _ = _ := by rw [this]; ring)
    (fun x => by have h := q2 x; linarith only [h])
    (contDiff_const.mul contDiff_id) (contDiff_const.mul (contDiff_const.add sE))
    (contDiff_const.mul (sE.mul sF)) contDiff_const (contDiff_const.mul contDiff_id)
    (contDiff_const.sub (contDiff_const.mul (sE.mul sF))) (contDiff_const.mul sE).neg contDiff_const
  refine ⟨su, sv, ?_, ?_⟩
  · unfold FiveModeData.chiU
    exact su.sub (contDiff_const.mul (contDiff_id.mul sF').neg)
  · unfold FiveModeData.chiV
    exact sv.sub (contDiff_const.mul ((contDiff_id.mul sW').neg.sub contDiff_const))

end ThermoBlowup.Dyn.Final
