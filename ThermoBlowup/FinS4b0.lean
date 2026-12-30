/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 4b0): Central Mode Derivatives & `Canon.MS`/`Canon.MA` Bridge

Shared static helper module for `FinS4b.lean` (N11 parts 3_static & 4) and `FinS5.lean` (N3 part 2):
1. `modes_central_dot_bounds`: bounds `‖Φ.modes.psiDot i hβ‖`, `‖dom0Incl ha (Φ.modes.phiDot i hβ)‖`,
   `‖Φ.modes.gam i hβ‖ ≤ N.eval a` for `i ∈ centralModes` (handling the sup-product normalization
   `max ‖φ_u‖ ‖φ_v‖ = 1` of `.weak` in `Φ.PF` via a componentwise Fermat local-maximum argument
   with `ExactGaugeDeriv.weight_deriv`).
2. `hasDerivAt_psiFn_of_memLp_lt`: two-sided `HasDerivAt` of `t ↦ (Φ.PF.five t ht).psiFn i u v`
   whenever `u, v ∈ L²(ouMeasure a_lo)` with `0 < a_lo < refA ν β`.
3. `psiDotFn_bound_final`: `|psiDotFn Φ.PF β i u v| ≤ N.eval a * x2Norm a u v` for all
   `i ∈ centralModes` and `u, v ∈ L²(ouMeasure a)`.
4. `phiDot_ouRep_and_x2`: pointwise identification of `phiDotU/V` with `ouRep` of
   `dom0Incl ha (Φ.modes.phiDot i hβ)`, realness, `MemLp`, `toX2` identity, and `x2Norm` bound.
5. `projPhiDot_eq_canon_Q0`: exact pointwise identification of `projPhiDotU/V` for `.amp` and
   `.weak` with `ouRep` of the complementary canonical differentiated columns `Canon.MA` and
   `rS⁻¹ • Canon.MS` (`1 / 2 ≤ |rS| ≤ 1`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynStmtR4
import ThermoBlowup.ExactCentral
import ThermoBlowup.CentralSp6
import ThermoBlowup.FinS3b0

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Canon ThermoBlowup.Wave2 ThermoBlowup.CentralCol ThermoBlowup.FastCol
open ThermoBlowup.CentralSp

/-! ### 1. Componentwise Fermat local-max bound for `Φ.modes.gam .weak` and central dot bounds -/

/-- For a real `u, v : ℝ → ℝ`, `star (toX2 a u v) = toX2 a u v`. -/
private lemma star_toX2_real (a : ℝ) (u v : ℝ → ℝ) :
    star (toX2 a u v) = toX2 a u v := by
  have h1 : ∀ g : ℝ → ℝ, star (R10.toLpOU a (fun x => (g x : ℂ))) =
      R10.toLpOU a (fun x => (g x : ℂ)) := by
    intro g
    by_cases hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)
    · apply Lp.ext
      filter_upwards [Lp_star_ae (R10.toLpOU a (fun x => (g x : ℂ))),
        R10.toLpOU_coeFn_of_memLp hm] with x hs hcoe
      rw [hs, hcoe]
      exact Complex.conj_ofReal (g x)
    · have hz : R10.toLpOU a (fun x => (g x : ℂ)) = 0 := by
        unfold R10.toLpOU; exact dite_eq_right hm
      rw [hz]
      apply Lp.ext
      filter_upwards [Lp_star_ae (0 : HSpace a), Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x hs h0
      rw [hs, h0]; simp
  exact Prod.ext (h1 u) (h1 v)

/-- Realness of `Φ.modes.gam i hβ` (independent of normalization `g`, following
`ExactGaugeDeriv.lean:428-443`). -/
private lemma modes_gam_im_zero {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {β₀ : ℝ} (h₀ : Φ.β₁ ≤ β₀) (hb : Φ.modes.βs < β₀) (i : ModeIdx) :
    (Φ.modes.gam i h₀).im = 0 := by
  have ha₀ := (Φ.PF.coupled β₀ h₀).ha
  have hreal : ∀ᶠ β in 𝓝 β₀, (Φ.modes.psi i h₀ (dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β))).im = 0 := by
    filter_upwards [Φ.modes.Φ_rep i β₀ h₀ hb, lt_mem_nhds hb] with β q r
    have hβ : Φ.β₁ ≤ β := Φ.modes.hβs.trans (le_of_lt r)
    rw [q hβ, map_smul, Φ.modes.psi_eq i h₀ hb]
    unfold colIn
    rw [psi_toX2_real, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have d1 : HasDerivAt (fun β => Φ.modes.psi i h₀ (dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β)))
      (Φ.modes.psi i h₀ (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀))) β₀ :=
    hasDerivAt_clm_const (T := Φ.modes.psi i h₀)
      (hasDerivAt_clm_const (T := dom0Incl ha₀) (Φ.modes.hasDerivAt_Φ i h₀ hb))
  have d2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt β₀ d1
  have d3 : HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (Φ.modes.psi i h₀ (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀))).im β₀ :=
    d2.congr_of_eventuallyEq (hreal.mono fun β q => q.symm)
  have e1 := d3.unique (hasDerivAt_const β₀ (0 : ℝ))
  unfold SmoothModes.gam SmoothModes.phiDot
  rw [map_smul, map_smul, smul_eq_mul, Complex.im_ofReal_mul, e1, mul_zero]

set_option maxHeartbeats 1200000 in
/-- Componentwise Fermat local-max identity for `Φ.modes.phi .weak` (which satisfies the sup-product
normalization `max ‖φ_u‖ ‖φ_v‖ = 1` in `X²_β`): for the attaining component `k ∈ {1, 2}`,
`Re ⟨φ_k, φ̇_k⟩ = (ȧ / 4) * ∫ ouW a₀ x * (x^2 * f_k(β₀, x)^2)`. -/
private lemma weak_sup_norm_deriv {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β₀ (h₀ : Φ.β₁ ≤ β₀), β₁ < β₀ →
      (‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).1‖ = 1 ∧
        (inner ℂ (Φ.modes.phi .weak h₀).1 (dom0Incl (Φ.PF.coupled β₀ h₀).ha (Φ.modes.phiDot .weak h₀)).1).re =
          β₀ * deriv (refA ν) β₀ / 4 *
            ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * (Φ.PF.five β₀ h₀).phiU .weak x ^ 2)) ∨
      (‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).2‖ = 1 ∧
        (inner ℂ (Φ.modes.phi .weak h₀).2 (dom0Incl (Φ.PF.coupled β₀ h₀).ha (Φ.modes.phiDot .weak h₀)).2).re =
          β₀ * deriv (refA ν) β₀ / 4 *
            ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * (Φ.PF.five β₀ h₀).phiV .weak x ^ 2)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨Cb, n, β₁, hCb, h1⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₂, h2⟩ := Φ.isNamed.columns_transfer
  obtain ⟨β₃, ⟨hA, -, -⟩, h3⟩ := scale_locally_bounded hνI
  obtain ⟨β₄, h4⟩ := Φ.isNamed.columns_classical
  refine ⟨max Φ.modes.βs (max (max β₁ β₂) (max β₃ β₄)), le_max_left _ _, fun β₀ h₀ hβ₀ => ?_⟩
  have hb : Φ.modes.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  simp only [max_lt_iff] at hβ₀
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hβ₀
  have ha₀ := (Φ.PF.coupled β₀ h₀).ha
  have da : HasDerivAt (refA ν) (deriv (refA ν) β₀) β₀ :=
    ((hA.contDiffAt (Ici_mem_nhds b3)).differentiableAt one_ne_zero).hasDerivAt
  classical
  let fu : ℝ → ℝ → ℝ := fun β x => if hβ : Φ.β₁ ≤ β then (Φ.PF.five β hβ).phiU .weak x else 0
  let fv : ℝ → ℝ → ℝ := fun β x => if hβ : Φ.β₁ ≤ β then (Φ.PF.five β hβ).phiV .weak x else 0
  have eu : ∀ β (hβ : Φ.β₁ ≤ β) x, fu β x = (Φ.PF.five β hβ).phiU .weak x :=
    fun β hβ x => dite_eq_left hβ
  have ev : ∀ β (hβ : Φ.β₁ ≤ β) x, fv β x = (Φ.PF.five β hβ).phiV .weak x :=
    fun β hβ x => dite_eq_left hβ
  have hnear : ∀ᶠ β in 𝓝 β₀, Φ.β₁ ≤ β ∧ β₁ < β ∧ β₂ < β ∧ β₄ < β := by
    filter_upwards [lt_mem_nhds hb, lt_mem_nhds b1, lt_mem_nhds b2, lt_mem_nhds b4] with β q0 q1 q2 q4
    exact ⟨Φ.modes.hβs.trans (le_of_lt q0), q1, q2, q4⟩
  obtain ⟨A', hA'0, hA'⟩ := h3 β₀ b3 Cb n 1
  have henv : ∀ᶠ β in 𝓝 β₀, (ContinuousOn (fu β) (Ici 0) ∧ ∀ x, 0 < x → |fu β x| ≤ A' * (1 + x) ^ 1) ∧
      ContinuousOn (fv β) (Ici 0) ∧ ∀ x, 0 < x → |fv β x| ≤ A' * (1 + x) ^ 1 := by
    filter_upwards [hnear, hA'] with β ⟨q0, q1, _, q4⟩ r2
    obtain ⟨c1, c2⟩ := h4 β q0 q4.le .weak
    have hbd : ∀ x, 0 < x → |(Φ.PF.five β q0).phiU .weak x| ≤ A' * (1 + x) ^ 1 ∧
        |(Φ.PF.five β q0).phiV .weak x| ≤ A' * (1 + x) ^ 1 := fun x hx => by
      have h5 := (h1 β q0 q1.le .weak x hx.le).1
      rw [pow_one] at r2 ⊢
      have h6 : Cb * refA ν β ^ n * Dyn.refP ν β * (1 + x) ≤ A' * (1 + x) :=
        mul_le_mul_of_nonneg_right r2 (by linarith)
      have h7 := abs_nonneg ((Φ.PF.five β q0).phiU .weak x)
      have h8 := abs_nonneg ((Φ.PF.five β q0).phiV .weak x)
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, fun x hx => by rw [eu β q0]; exact (hbd x hx).1⟩,
      ?_, fun x hx => by rw [ev β q0]; exact (hbd x hx).2⟩
    · rw [show fu β = (Φ.PF.five β q0).phiU .weak from funext (eu β q0)]; exact c1.cont0
    · rw [show fv β = (Φ.PF.five β q0).phiV .weak from funext (ev β q0)]; exact c2.cont0
  let W : ℝ → H2Space (refA ν β₀) := fun β => dom0Incl ha₀ (Φ.modes.Φ .weak β₀ h₀ β)
  have hWe : ∀ᶠ β in 𝓝 β₀, W β = toX2 (refA ν β₀) (fu β) (fv β) := by
    filter_upwards [Φ.modes.Φ_rep .weak β₀ h₀ hb, hnear] with β q ⟨q0, _, _, _⟩
    show dom0Incl ha₀ (Φ.modes.Φ .weak β₀ h₀ β) = toX2 (refA ν β₀) (fu β) (fv β)
    rw [q q0, Φ.modes_g .weak β, Complex.ofReal_one, one_smul]
    unfold colIn
    rw [show fu β = (Φ.PF.five β q0).phiU .weak from funext (eu β q0),
      show fv β = (Φ.PF.five β q0).phiV .weak from funext (ev β q0)]
  have dW : HasDerivAt W (dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀)) β₀ :=
    hasDerivAt_clm_const (T := dom0Incl ha₀) (Φ.modes.hasDerivAt_Φ .weak h₀ hb)
  have hcW : ∀ x, 0 < x → ContinuousAt (fun β => fu β x) β₀ ∧ ContinuousAt (fun β => fv β x) β₀ := by
    intro x hx
    have cΦ : ContinuousAt (Φ.modes.Φ .weak β₀ h₀) β₀ := (Φ.modes.Φ_C1 .weak β₀ h₀ hb).continuousAt
    have key : ∀ᶠ β in 𝓝 β₀, fu β x = (dom0EvU ha₀ hx.le (Φ.modes.Φ .weak β₀ h₀ β)).re ∧
        fv β x = (dom0EvV ha₀ hx.le (Φ.modes.Φ .weak β₀ h₀ β)).re := by
      filter_upwards [Φ.modes.Φ_rep .weak β₀ h₀ hb, hnear] with β q ⟨q0, _, _, q4⟩
      obtain ⟨c1, c2⟩ := h4 β q0 q4.le .weak
      obtain ⟨r1, r2⟩ := ouRep_smul_colIn (Φ.PF.five β q0) .weak ha₀ c1 c2 (Φ.modes.g .weak β : ℂ) x hx.le
      rw [dom0EvU_apply, dom0EvV_apply, q q0, r1, r2, Φ.modes_g .weak β, Complex.ofReal_one,
        one_mul, one_mul, Complex.ofReal_re, Complex.ofReal_re, eu β q0, ev β q0]
      exact ⟨rfl, rfl⟩
    exact ⟨(Complex.continuous_re.continuousAt.comp
        ((dom0EvU ha₀ hx.le).continuous.continuousAt.comp cΦ)).congr (key.mono fun β hβ => hβ.1.symm),
      (Complex.continuous_re.continuousAt.comp
        ((dom0EvV ha₀ hx.le).continuous.continuousAt.comp cΦ)).congr (key.mono fun β hβ => hβ.2.symm)⟩
  have dW1 : HasDerivAt (fun β => (W β).1) (dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀)).1 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.fst ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))) dW
  have dW2 : HasDerivAt (fun β => (W β).2) (dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀)).2 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.snd ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))) dW
  have nsq : ∀ {w : ℝ → HSpace (refA ν β₀)} {w' : HSpace (refA ν β₀)}, HasDerivAt w w' β₀ →
      HasDerivAt (fun β => ‖w β‖ ^ 2) (2 * (inner ℂ (w β₀) w').re) β₀ := by
    intro w w' hw
    have h5 := HasDerivAt.inner ℂ hw hw
    have h6 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ h5
    have e1 : (fun β => ‖w β‖ ^ 2) = fun β => Complex.reCLM (inner ℂ (w β) (w β)) := by
      funext β
      show ‖w β‖ ^ 2 = (inner ℂ (w β) (w β)).re
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    rw [e1]
    refine h6.congr_deriv ?_
    show (inner ℂ (w β₀) w' + inner ℂ w' (w β₀)).re = _
    rw [Complex.add_re, ← inner_conj_symm w' (w β₀), Complex.conj_re]
    ring
  have g1 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.1) (fun x hx => (hcW x hx).1)
  have g2 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.2) (fun x hx => (hcW x hx).2)
  have hcomp_eq : ∀ᶠ β in 𝓝 β₀,
      (‖(W β).1‖ ^ 2 - ∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fu β x ^ 2) ≤ 1 ∧
      (‖(W β).2‖ ^ 2 - ∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fv β x ^ 2) ≤ 1 := by
    filter_upwards [hWe, henv, hnear] with β q1 ⟨⟨c1, r1⟩, c2, r2⟩ ⟨q0, _, _, _⟩
    have haβ := (Φ.PF.coupled β q0).ha
    obtain ⟨i1, n1⟩ := sq_int ha₀ c1 r1
    obtain ⟨i2, n2⟩ := sq_int ha₀ c2 r2
    obtain ⟨i3, n3⟩ := sq_int haβ c1 r1
    obtain ⟨i4, n4⟩ := sq_int haβ c2 r2
    have e1 : (W β).1 = R10.toLpOU (refA ν β₀) (fun x => (fu β x : ℂ)) := by rw [q1]; rfl
    have e2 : (W β).2 = R10.toLpOU (refA ν β₀) (fun x => (fv β x : ℂ)) := by rw [q1]; rfl
    have e3 := phi_eq_toX2 (Φ.PF.five β q0) .weak
    have hnw := (Φ.PF.five β q0).hnorm_weak
    have hn1 : ‖((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).1‖ ≤ 1 := hnw ▸ norm_fst_le _
    have hn2 : ‖((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).2‖ ≤ 1 := hnw ▸ norm_snd_le _
    have hsq1 : ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fu β x ^ 2 ≤ 1 := by
      rw [← n3, show (fun x => (fu β x : ℂ)) = fun x => ((Φ.PF.five β q0).phiU .weak x : ℂ) from
        funext fun x => by rw [eu β q0]]
      have : R10.toLpOU (refA ν β) (fun x => ((Φ.PF.five β q0).phiU .weak x : ℂ)) =
          ((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).1 := by rw [e3]; rfl
      rw [this]
      calc ‖((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).1‖ ^ 2
          ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
        _ = 1 := one_pow 2
    have hsq2 : ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fv β x ^ 2 ≤ 1 := by
      rw [← n4, show (fun x => (fv β x : ℂ)) = fun x => ((Φ.PF.five β q0).phiV .weak x : ℂ) from
        funext fun x => by rw [ev β q0]]
      have : R10.toLpOU (refA ν β) (fun x => ((Φ.PF.five β q0).phiV .weak x : ℂ)) =
          ((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).2 := by rw [e3]; rfl
      rw [this]
      calc ‖((Φ.PF.five β q0).phi .weak : H2Space (refA ν β)).2‖ ^ 2
          ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
        _ = 1 := one_pow 2
    have s1 : (∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fu β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * fu β x ^ 2) -
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fu β x ^ 2 := by
      rw [← integral_sub i1 i3]
      exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _; ring)
    have s2 : (∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fv β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * fv β x ^ 2) -
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fv β x ^ 2 := by
      rw [← integral_sub i2 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _; ring)
    rw [e1, e2, n1, n2, s1, s2]
    exact ⟨by linarith only [hsq1], by linarith only [hsq2]⟩
  have hW0 : W β₀ = ((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)) := by
    have h := Φ.modes.phi_eq .weak h₀ hb
    rw [Φ.modes_g .weak β₀, Complex.ofReal_one, one_smul] at h
    exact h
  have hnw0 := (Φ.PF.five β₀ h₀).hnorm_weak
  rw [Prod.norm_def] at hnw0
  have hφ' : dom0Incl ha₀ (Φ.modes.phiDot .weak h₀) =
      ((β₀ : ℝ) : ℂ) • dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀) := by
    unfold SmoothModes.phiDot; rw [map_smul]
  rcases max_choice ‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).1‖
      ‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).2‖ with hmax | hmax
  · left
    have h1eq : ‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).1‖ = 1 := by
      rw [← hmax]; exact hnw0
    refine ⟨h1eq, ?_⟩
    let F1 : ℝ → ℝ := fun β =>
      ‖(W β).1‖ ^ 2 - ∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fu β x ^ 2
    have hF1_0 : F1 β₀ = 1 := by
      simp only [F1, sub_self, zero_mul, integral_zero, sub_zero, hW0, h1eq, one_pow]
    have hloc : IsLocalMax F1 β₀ := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [hcomp_eq] with β hβ
      rw [hF1_0]; exact hβ.1
    have hdF1 : HasDerivAt F1
        (2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀)).1).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fu β₀ x ^ 2)) β₀ :=
      (nsq dW1).sub g1
    have hzero := hloc.hasDerivAt_eq_zero hdF1
    have hφ0 : (Φ.modes.phi .weak h₀).1 = (W β₀).1 := rfl
    rw [hφ0, hφ', Prod.smul_fst, inner_smul_right, Complex.re_ofReal_mul]
    have heq_int : (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * (Φ.PF.five β₀ h₀).phiU .weak x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fu β₀ x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [eu β₀ h₀]
    rw [heq_int]
    linear_combination (β₀ / 2) * hzero
  · right
    have h2eq : ‖((Φ.PF.five β₀ h₀).phi .weak : H2Space (refA ν β₀)).2‖ = 1 := by
      rw [← hmax]; exact hnw0
    refine ⟨h2eq, ?_⟩
    let F2 : ℝ → ℝ := fun β =>
      ‖(W β).2‖ ^ 2 - ∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fv β x ^ 2
    have hF2_0 : F2 β₀ = 1 := by
      simp only [F2, sub_self, zero_mul, integral_zero, sub_zero, hW0, h2eq, one_pow]
    have hloc : IsLocalMax F2 β₀ := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [hcomp_eq] with β hβ
      rw [hF2_0]; exact hβ.2
    have hdF2 : HasDerivAt F2
        (2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ .weak β₀ h₀) β₀)).2).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fv β₀ x ^ 2)) β₀ :=
      (nsq dW2).sub g2
    have hzero := hloc.hasDerivAt_eq_zero hdF2
    have hφ0 : (Φ.modes.phi .weak h₀).2 = (W β₀).2 := rfl
    rw [hφ0, hφ', Prod.smul_snd, inner_smul_right, Complex.re_ofReal_mul]
    have heq_int : (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * (Φ.PF.five β₀ h₀).phiV .weak x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fv β₀ x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ev β₀ h₀]
    rw [heq_int]
    linear_combination (β₀ / 2) * hzero

set_option maxHeartbeats 2400000 in
/-- **Uniform polynomial bounds on `Φ.modes.psiDot`, `Φ.modes.phiDot`, `Φ.modes.gam`** for
both central modes `i ∈ centralModes` in `Φ.PF` (where `Φ.modes_g = 1`). -/
theorem modes_central_dot_bounds {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧ Φ.modes.βs < β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let ha := (Φ.PF.coupled β hβ).ha
        ∀ i ∈ centralModes,
          ‖Φ.modes.psiDot i hβ‖ ≤ N.eval a ∧
          ‖dom0Incl ha (Φ.modes.phiDot i hβ)‖ ≤ N.eval a ∧
          ‖Φ.modes.gam i hβ‖ ≤ N.eval a := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨C₀, n₀, hC₀, β₁, h1⟩ := central_common Φ.isNamed
  obtain ⟨Cb, nb, β₂, hCb, h2⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₃, h3⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₄, hβ₄, h4⟩ := weak_sup_norm_deriv Φ
  obtain ⟨β₅, -, h5⟩ := SmoothModes.deriv_formulas Φ.isNamed Φ.modes
  obtain ⟨β₆, -, h6⟩ := Φ.modes.eig_dot
  obtain ⟨β₇, hβ₇, h7⟩ := SmoothModes.eval_phiDot_amp Φ.isNamed Φ.modes (fun β => Φ.modes_g .amp β)
  obtain ⟨β₈, h8⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos 2 x).le (sq_nonneg _)
  obtain ⟨Xc, hXc⟩ : ∃ Xc, Xc = 4 + 2 * Cb ^ 2 * Real.exp 4 * K₂ := ⟨_, rfl⟩
  have hXc0 : 4 ≤ Xc := by
    have : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
    rw [hXc]; linarith
  have hCX : 1 ≤ C₀ + Xc := by linarith
  let C_fin : ℝ := 20 * (C₀ + Xc) ^ 4
  let n_fin : ℕ := (n₀ + 2 * nb) * 4
  have hCfin0 : 0 < C_fin := by dsimp only [C_fin]; positivity
  let N : PosPoly := (PosPoly.const C_fin hCfin0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow n_fin)
  let β_cut : ℝ := max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈)) + 1
  refine ⟨N, max Φ.β₁ β_cut, le_max_left _ _, ?_, fun β hβ hβ0 => ?_⟩
  · have hβs_le : Φ.modes.βs ≤ β₇ := hβ₇
    have h7le : β₇ < β_cut := by
      dsimp only [β_cut]
      have : β₇ ≤ max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈)) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    exact lt_of_le_of_lt hβs_le (lt_of_lt_of_le h7le (le_max_right _ _))
  · have hβ_gt : max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈)) < β := by
      have : β_cut ≤ β := (le_max_right _ _).trans hβ0
      dsimp only [β_cut] at this; linarith
    simp only [max_lt_iff] at hβ_gt
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hβ_gt
    have hb : Φ.modes.βs < β := hβ₇.trans_lt b7
    have hfac := h8 β b8.le ν hνI
    have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
    have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
    have hP0 : 0 < Dyn.refP ν β := by linarith
    have hμ0 : 0 < refMu ν β := hfac.hmu
    have ha := (Φ.PF.coupled β hβ).ha
    obtain ⟨M, hM⟩ : ∃ M, M = C₀ * refA ν β ^ n₀ := ⟨_, rfl⟩
    obtain ⟨hM1, hμP, BS, BA, hdiag⟩ := h1 β hβ b1.le M hM
    have hM0 : 0 ≤ M := by linarith
    obtain ⟨T, hT⟩ : ∃ T, T = (C₀ + Xc) * refA ν β ^ (n₀ + 2 * nb) := ⟨_, rfl⟩
    have hMT : M ≤ T := by rw [hM, hT]; exact pow_dom ha1 (by linarith) (by linarith) (by omega)
    have hXT : Xc * refA ν β ^ (2 * nb) ≤ T := by
      rw [hT]; exact pow_dom ha1 (by linarith) (by linarith) (by omega)
    have hT1 : 1 ≤ T := hM1.trans hMT
    have hT0 : 0 ≤ T := by linarith
    have hNeval_ge : 20 * T ^ 4 ≤ N.eval (refA ν β) := by
      have hNeval : N.eval (refA ν β) = C_fin * (refA ν β + 1) ^ n_fin := by
        simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
        ring
      rw [hNeval, hT, mul_pow, ← pow_mul]
      dsimp only [C_fin, n_fin]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity))
        (by norm_num)
    have hM3 : M ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hM0 hMT 3
    have hT3 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    have hT4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
    have hda : |β * deriv (refA ν) β| ≤ 3 := by
      obtain ⟨a', h9, h10, h11⟩ := hfac.hda
      have e : deriv (refA ν) β = a' := h9.deriv
      rw [e, abs_le]; constructor <;> linarith
    have ps_eq : ∀ k U, Φ.modes.psi k hβ U = (Φ.PF.five β hβ).psi k U := fun k U => by
      rw [Φ.modes.psi_eq k hβ hb, Φ.modes_g k β, Complex.ofReal_one, inv_one, one_mul]
    have ph_eq : ∀ k, Φ.modes.phi k hβ = ((Φ.PF.five β hβ).phi k : H2Space (refA ν β)) := fun k => by
      rw [Φ.modes.phi_eq k hβ hb, Φ.modes_g k β, Complex.ofReal_one, one_smul]
    have phD_eq : ∀ k, Φ.modes.phiD k hβ = dom0OfDom ha ((Φ.PF.five β hβ).phi k) := fun k => by
      apply dom0Incl_injective ha; rw [dom0Incl_dom0OfDom]; exact ph_eq k
    have nψA : ‖Φ.modes.psi .amp hβ‖ ≤ M :=
      ContinuousLinearMap.opNorm_le_bound _ hM0 fun U => by
        rw [ps_eq]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right BA.psi_le (norm_nonneg _))
    have nψS : ‖Φ.modes.psi .weak hβ‖ ≤ M :=
      ContinuousLinearMap.opNorm_le_bound _ hM0 fun U => by
        rw [ps_eq]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right BS.psi_le (norm_nonneg _))
    -- Amplitude connection `‖γ_amp‖ ≤ M * (μ * P) ≤ M^2`
    have hγA : ‖Φ.modes.gam .amp hβ‖ ≤ M ^ 2 := by
      have e1 := (h6 β hβ b6 .amp).1
      rw [phD_eq .amp, ph_eq .amp] at e1
      have e3 := hdiag (Φ.modes.phiDot .amp hβ) _ e1 (h7 β hβ b7)
      have h1' : ‖Φ.modes.gam .amp hβ‖ ≤ M * (refMu ν β * Dyn.refP ν β) := by
        unfold SmoothModes.gam; rw [ps_eq]; exact e3
      calc ‖Φ.modes.gam .amp hβ‖ ≤ M * (refMu ν β * Dyn.refP ν β) := h1'
        _ ≤ M * M := mul_le_mul_of_nonneg_left hμP hM0
        _ = M ^ 2 := by ring
    -- Weak connection `‖γ_s‖ ≤ T + 3 * M^3` via componentwise Fermat local-max
    have hredS : ‖Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))‖ ≤ 3 * M ^ 3 := by
      rw [phD_eq .weak]; exact BS.red_dot Φ.isNamed Φ.modes hM1
    have hredA : ‖Φ.modes.redS .amp hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .amp hβ))‖ ≤ 3 * M ^ 3 := by
      rw [phD_eq .amp]; exact BA.red_dot Φ.isNamed Φ.modes hM1
    have hγS : ‖Φ.modes.gam .weak hβ‖ ≤ T + 3 * M ^ 3 := by
      have him := modes_gam_im_zero Φ hβ hb .weak
      have heq_norm : ‖Φ.modes.gam .weak hβ‖ = |(Φ.modes.gam .weak hβ).re| := by
        have : Φ.modes.gam .weak hβ = (((Φ.modes.gam .weak hβ).re : ℝ) : ℂ) :=
          Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact him)
        rw [this, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      obtain ⟨c1, c2⟩ := h3 β hβ b3.le .weak
      have hPe : Dyn.refP ν β ≤ Real.exp (refA ν β) := by
        have h9 : Real.log (Dyn.refP ν β) ≤ refA ν β := hfac.hlogP
        rwa [Real.log_le_iff_le_exp hP0] at h9
      have hval : ∀ x, 0 < x →
          |(Φ.PF.five β hβ).phiU .weak x| ≤ Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) ∧
          |(Φ.PF.five β hβ).phiV .weak x| ≤ Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) := by
        intro x hx
        have h9 := (h2 β hβ b2.le .weak x hx.le).1
        have p1 := abs_nonneg ((Φ.PF.five β hβ).phiU .weak x)
        have p2 := abs_nonneg ((Φ.PF.five β hβ).phiV .weak x)
        exact ⟨by linarith, by linarith⟩
      have hX_le : 4 + 2 * (Cb * refA ν β ^ nb) ^ 2 * Real.exp 4 *
          (∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2) ≤ T := by
        refine le_trans ?_ hXT
        rw [← hK₂, hXc, mul_pow, ← pow_mul, mul_comm nb 2]
        have h9 : (1 : ℝ) ≤ refA ν β ^ (2 * nb) := one_le_pow₀ ha1
        have h10 : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
        calc 4 + 2 * (Cb ^ 2 * refA ν β ^ (2 * nb)) * Real.exp 4 * K₂ ≤
            4 * refA ν β ^ (2 * nb) + 2 * (Cb ^ 2 * refA ν β ^ (2 * nb)) * Real.exp 4 * K₂ := by linarith
          _ = _ := by ring
      have hdf := (h5 β hβ b5 .weak).2
      have e_phi := phi_eq_toX2 (Φ.PF.five β hβ) .weak
      rcases h4 β hβ b4 with ⟨hn1, hd1⟩ | ⟨hn2, hd2⟩
      · have hsq1 : ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (Φ.PF.five β hβ).phiU .weak x ^ 2 = 1 := by
          obtain ⟨-, m1⟩ := sq_int ha c1.cont0 fun x hx => by rw [pow_one]; exact (hval x hx).1
          rw [← m1]
          have : R10.toLpOU (refA ν β) (fun x => ((Φ.PF.five β hβ).phiU .weak x : ℂ)) =
              ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).1 := by rw [e_phi]; rfl
          rw [this, hn1, one_pow]
        have hx := xnorm_bound (a := refA ν β) (C := Cb * refA ν β ^ nb) (P := Dyn.refP ν β)
          (f := (Φ.PF.five β hβ).phiU .weak) (g := fun _ => 0) (by linarith) hP0 hPe
          c1.cont0 continuousOn_const (fun x hx => (hval x hx).1)
          (fun x hx => by rw [abs_zero]; positivity) (by simp [hsq1])
        simp only [zero_pow two_ne_zero, add_zero] at hx
        rw [hdf, ph_eq .weak, Prod.fst_add, Prod.smul_fst, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hn1] at hd1
        simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.add_re] at hd1
        rw [heq_norm]
        have hre_eq : (Φ.modes.gam .weak hβ).re =
            β * deriv (refA ν) β / 4 *
              (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (x ^ 2 * (Φ.PF.five β hβ).phiU .weak x ^ 2)) -
            (inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).1
              (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).1).re := by
          linarith only [hd1]
        rw [hre_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_div, abs_of_nonneg hx.1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h13 : |(inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).1
            (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).1).re| ≤
            3 * M ^ 3 := by
          calc _ ≤ ‖inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).1
                (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).1‖ :=
                Complex.abs_re_le_norm _
            _ ≤ ‖((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ *
                ‖(Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).1‖ :=
                norm_inner_le_norm _ _
            _ ≤ 1 * (3 * M ^ 3) := by
                rw [hn1]; exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hredS) zero_le_one
            _ = 3 * M ^ 3 := one_mul _
        have h16 := mul_le_mul (by linarith : |β * deriv (refA ν) β| / 4 ≤ 1) (hx.2.trans hX_le) hx.1 zero_le_one
        linarith
      · have hsq2 : ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (Φ.PF.five β hβ).phiV .weak x ^ 2 = 1 := by
          obtain ⟨-, m2⟩ := sq_int ha c2.cont0 fun x hx => by rw [pow_one]; exact (hval x hx).2
          rw [← m2]
          have : R10.toLpOU (refA ν β) (fun x => ((Φ.PF.five β hβ).phiV .weak x : ℂ)) =
              ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).2 := by rw [e_phi]; rfl
          rw [this, hn2, one_pow]
        have hx := xnorm_bound (a := refA ν β) (C := Cb * refA ν β ^ nb) (P := Dyn.refP ν β)
          (f := (Φ.PF.five β hβ).phiV .weak) (g := fun _ => 0) (by linarith) hP0 hPe
          c2.cont0 continuousOn_const (fun x hx => (hval x hx).2)
          (fun x hx => by rw [abs_zero]; positivity) (by simp [hsq2])
        simp only [zero_pow two_ne_zero, add_zero] at hx
        rw [hdf, ph_eq .weak, Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hn2] at hd2
        simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.add_re] at hd2
        rw [heq_norm]
        have hre_eq : (Φ.modes.gam .weak hβ).re =
            β * deriv (refA ν) β / 4 *
              (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (x ^ 2 * (Φ.PF.five β hβ).phiV .weak x ^ 2)) -
            (inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).2
              (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).2).re := by
          linarith only [hd2]
        rw [hre_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_div, abs_of_nonneg hx.1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h13 : |(inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).2
            (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).2).re| ≤
            3 * M ^ 3 := by
          calc _ ≤ ‖inner ℂ ((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).2
                (Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).2‖ :=
                Complex.abs_re_le_norm _
            _ ≤ ‖((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖ *
                ‖(Φ.modes.redS .weak hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.phiD .weak hβ))).2‖ :=
                norm_inner_le_norm _ _
            _ ≤ 1 * (3 * M ^ 3) := by
                rw [hn2]; exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hredS) zero_le_one
            _ = 3 * M ^ 3 := one_mul _
        have h16 := mul_le_mul (by linarith : |β * deriv (refA ν) β| / 4 ≤ 1) (hx.2.trans hX_le) hx.1 zero_le_one
        linarith
    -- Differentiated rows and columns from `SmoothModes.deriv_formulas`
    have hdA : ‖Φ.modes.psiDot .amp hβ‖ ≤ 4 * M ^ 3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
      rw [(h5 β hβ b5 .amp).1 U]
      refine (norm_sub_le _ _).trans ?_
      rw [ps_eq, norm_mul]
      have q1 := BA.row_red Φ.isNamed Φ.modes hM1 U
      have q2 : ‖Φ.modes.gam .amp hβ‖ * ‖Φ.modes.psi .amp hβ U‖ ≤ M ^ 2 * (M * ‖U‖) :=
        mul_le_mul hγA ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right nψA (norm_nonneg _))) (norm_nonneg _) (by positivity)
      linarith [q1, q2]
    have hdS : ‖Φ.modes.psiDot .weak hβ‖ ≤ 3 * M ^ 3 + (T + 3 * M ^ 3) * M := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
      rw [(h5 β hβ b5 .weak).1 U]
      refine (norm_sub_le _ _).trans ?_
      rw [ps_eq, norm_mul]
      have q1 := BS.row_red Φ.isNamed Φ.modes hM1 U
      have q2 : ‖Φ.modes.gam .weak hβ‖ * ‖Φ.modes.psi .weak hβ U‖ ≤ (T + 3 * M ^ 3) * (M * ‖U‖) :=
        mul_le_mul hγS ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right nψS (norm_nonneg _))) (norm_nonneg _) (by positivity)
      linarith [q1, q2]
    have hφdotA : ‖dom0Incl ha (Φ.modes.phiDot .amp hβ)‖ ≤ 4 * M ^ 3 := by
      rw [(h5 β hβ b5 .amp).2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ph_eq .amp]
      have q2 : ‖Φ.modes.gam .amp hβ‖ * ‖((Φ.PF.five β hβ).phi .amp : H2Space (refA ν β))‖ ≤ M ^ 2 * M :=
        mul_le_mul hγA BA.phi_le (norm_nonneg _) (by positivity)
      linarith [hredA, q2]
    have hφdotS : ‖dom0Incl ha (Φ.modes.phiDot .weak hβ)‖ ≤ 3 * M ^ 3 + (T + 3 * M ^ 3) * M := by
      rw [(h5 β hβ b5 .weak).2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ph_eq .weak]
      have q2 : ‖Φ.modes.gam .weak hβ‖ * ‖((Φ.PF.five β hβ).phi .weak : H2Space (refA ν β))‖ ≤
          (T + 3 * M ^ 3) * M :=
        mul_le_mul hγS BS.phi_le (norm_nonneg _) (by positivity)
      linarith [hredS, q2]
    have hbd_tot : 3 * M ^ 3 + (T + 3 * M ^ 3) * M ≤ 20 * T ^ 4 := by
      have q1 : (T + 3 * M ^ 3) * M ≤ (T + 3 * T ^ 3) * T :=
        mul_le_mul (by linarith) hMT hM0 (by positivity)
      have q2 : (T + 3 * T ^ 3) * T = T ^ 2 + 3 * T ^ 4 := by ring
      linarith
    have h4M3 : 4 * M ^ 3 ≤ 20 * T ^ 4 := by linarith
    have hM2 : M ^ 2 ≤ 20 * T ^ 4 := by
      have : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
      linarith
    have hT3M3 : T + 3 * M ^ 3 ≤ 20 * T ^ 4 := by linarith
    dsimp only
    intro i hi
    have hcases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
    rcases hcases with rfl | rfl
    · exact ⟨hdS.trans (hbd_tot.trans hNeval_ge),
        hφdotS.trans (hbd_tot.trans hNeval_ge),
        hγS.trans (hT3M3.trans hNeval_ge)⟩
    · exact ⟨hdA.trans (h4M3.trans hNeval_ge),
        hφdotA.trans (h4M3.trans hNeval_ge),
        hγA.trans (hM2.trans hNeval_ge)⟩

/-! ### 2. `psiFn` differentiability & `psiDotFn` bound for central modes -/

/-- Two-sided `HasDerivAt` of `t ↦ (Φ.PF.five t ht).psiFn i u v` at `β` when `u, v ∈ L²(ouMeasure a_lo)`
for some `0 < a_lo < refA ν β`. -/
theorem hasDerivAt_psiFn_of_memLp_lt {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧ Φ.modes.βs < β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        ∀ i ∈ centralModes,
          ∀ (a_lo : ℝ) (u v : ℝ → ℝ),
            0 < a_lo → a_lo < refA ν β →
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a_lo) →
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a_lo) →
            HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).psiFn i u v else 0)
              ((deriv (Φ.modes.Ψ i β hβ) β
                (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
                 R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).re) β := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β_pc1, hpc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  have hA_pc1 := (hpc1 ν hνI).1
  let β₀ : ℝ := max (max Φ.β₁ (Φ.modes.βs + 1)) (β_pc1 + 1)
  refine ⟨β₀, (le_max_left _ _).trans (le_max_left _ _), by
    have : Φ.modes.βs + 1 ≤ β₀ := (le_max_right _ _).trans (le_max_left _ _); linarith,
    fun β hβ hβ0 i _ a_lo u v _ halo_lt hu_lo hv_lo => ?_⟩
  have hb : Φ.modes.βs < β := by
    have : Φ.modes.βs + 1 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
    linarith
  have hβ_pc1 : β_pc1 < β := by
    have : β_pc1 + 1 ≤ β := (le_max_right _ _).trans hβ0
    linarith
  have ha_cont : ContinuousAt (refA ν) β :=
    (hA_pc1.contDiffAt (Ici_mem_nhds hβ_pc1)).continuousAt
  have ha_ev : ∀ᶠ t in 𝓝 β, a_lo < refA ν t := ha_cont.eventually (Ioi_mem_nhds halo_lt)
  have hu_β : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_ouMeasure_mono halo_lt.le hu_lo
  have hv_β : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_ouMeasure_mono halo_lt.le hv_lo
  let U₀ : H2Space (refA ν β) :=
    (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))
  have hΨ_hd : HasDerivAt (fun t => (Φ.modes.Ψ i β hβ t U₀).re)
      ((deriv (Φ.modes.Ψ i β hβ) β U₀).re) β := by
    have h1 : HasDerivAt (fun t => Φ.modes.Ψ i β hβ t U₀) (deriv (Φ.modes.Ψ i β hβ) β U₀) β :=
      ((ContinuousLinearMap.apply ℂ ℂ U₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β
        (Φ.modes.hasDerivAt_Ψ i hβ hb)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt β h1
  have hev : (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).psiFn i u v else 0) =ᶠ[𝓝 β]
      fun t => (Φ.modes.Ψ i β hβ t U₀).re := by
    filter_upwards [Φ.modes.Ψ_rep i β hβ hb, Ioi_mem_nhds hb, ha_ev] with t hrep ht_gt ht_a
    have hbt : Φ.β₁ ≤ t := Φ.modes.hβs.trans ht_gt.le
    have hu_t : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν t)) :=
      memLp_ouMeasure_mono ht_a.le hu_lo
    have hv_t : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν t)) :=
      memLp_ouMeasure_mono ht_a.le hv_lo
    let U_t : H2Space (refA ν t) :=
      (R10.toLpOU (refA ν t) (fun x => (u x : ℂ)), R10.toLpOU (refA ν t) (fun x => (v x : ℂ)))
    have hSame : SameFn U₀ U_t := sameFn_toX2 hu_β hv_β hu_t hv_t
    have hval := hrep hbt U₀ U_t hSame
    rw [Φ.modes_g i t, Complex.ofReal_one, inv_one, one_mul] at hval
    rw [dite_eq_left hbt, hval]; rfl
  exact hΨ_hd.congr_of_eventuallyEq hev

/-- **Unconditional `psiDotFn` bound for central modes (`Need.interior_parts34` part (3), clause 4)**:
for all `β ≥ β₀`, `i ∈ centralModes`, and `u, v ∈ L²(ouMeasure a)`,
`|psiDotFn Φ.PF β i u v| ≤ N.eval a * x2Norm a u v`. -/
theorem psiDotFn_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (_hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        ∀ i ∈ centralModes, ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |psiDotFn Φ.PF β i u v| ≤ N.eval a * x2Norm a u v := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨N, β_md, hβ_md1, hβ_mds, hmd⟩ := modes_central_dot_bounds Φ
  obtain ⟨β_pc1, hpc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  have hA_pc1 := (hpc1 ν hνI).1
  have hA_vel_pc1 := (hpc1 ν hνI).2.2.2.2.2.2.2
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let β₀ : ℝ := max (max β_md (β_pc1 + 1)) (β_cf + 1)
  refine ⟨N, β₀, hβ_md1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun β hβ hβ0 => ?_⟩
  have hβ_md : β_md ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_pc11 : β_pc1 + 1 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_cf1 : β_cf + 1 ≤ β := (le_max_right _ _).trans hβ0
  have hb : Φ.modes.βs < β := lt_of_lt_of_le hβ_mds hβ_md
  have hCF := hcf β (by linarith only [hβ_cf1]) ν hνI
  have ha0 : 0 < refA ν β := by have h50 : (50000 : ℝ) ≤ refA ν β := hCF.ha; linarith only [h50]
  have hβ_pos : 0 < β := by linarith only [hCF.hβ]
  have ha_mono : ∀ t ≥ β, refA ν β ≤ refA ν t := by
    intro t ht
    have hmono : MonotoneOn (refA ν) (Icc β t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc β t) ?_ ?_ ?_
      · exact hA_pc1.continuousOn.mono fun s hs => by
          change β_pc1 ≤ s; linarith only [hs.1, hβ_pc11]
      · intro s hs
        rw [interior_Icc] at hs
        exact (hA_pc1.contDiffAt (Ici_mem_nhds (by linarith only [hs.1, hβ_pc11]))).differentiableAt
          one_ne_zero |>.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_pc1 : β_pc1 ≤ s := by linarith only [hs.1, hβ_pc11]
        have hs_pos : 0 < s := by linarith only [hs.1, hβ_pos]
        have h19 : 19 / 10 ≤ s * deriv (refA ν) s := (hA_vel_pc1 s hs_pc1).2.2.2.2.2.2.2.2.1.1
        exact nonneg_of_mul_nonneg_right (by linarith only [h19]) hs_pos
    exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only
  intro i hi u v hu hv
  have hψdot_bd : ‖Φ.modes.psiDot i hβ‖ ≤ N.eval (refA ν β) := (hmd β hβ hβ_md i hi).1
  let U₀ : H2Space (refA ν β) :=
    (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))
  let g_phys : ℝ → ℝ := fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).psiFn i u v else 0
  by_cases hd : DifferentiableAt ℝ g_phys β
  · have hΨ_hd : HasDerivAt (fun t => (Φ.modes.Ψ i β hβ t U₀).re)
        ((deriv (Φ.modes.Ψ i β hβ) β U₀).re) β := by
      have h1 : HasDerivAt (fun t => Φ.modes.Ψ i β hβ t U₀) (deriv (Φ.modes.Ψ i β hβ) β U₀) β :=
        ((ContinuousLinearMap.apply ℂ ℂ U₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β
          (Φ.modes.hasDerivAt_Ψ i hβ hb)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt β h1
    have hev_Ici : g_phys =ᶠ[𝓝[Ici β] β] fun t => (Φ.modes.Ψ i β hβ t U₀).re := by
      filter_upwards [nhdsWithin_le_nhds (Φ.modes.Ψ_rep i β hβ hb), self_mem_nhdsWithin] with t hrep ht
      have hbt : Φ.β₁ ≤ t := hβ.trans ht
      have hu_t : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν t)) :=
        memLp_ouMeasure_mono (ha_mono t ht) hu
      have hv_t : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν t)) :=
        memLp_ouMeasure_mono (ha_mono t ht) hv
      let U_t : H2Space (refA ν t) :=
        (R10.toLpOU (refA ν t) (fun x => (u x : ℂ)), R10.toLpOU (refA ν t) (fun x => (v x : ℂ)))
      have hval := hrep hbt U₀ U_t (sameFn_toX2 hu hv hu_t hv_t)
      rw [Φ.modes_g i t, Complex.ofReal_one, inv_one, one_mul] at hval
      dsimp only [g_phys]
      rw [dite_eq_left hbt, hval]; rfl
    have heq_β : g_phys β = (Φ.modes.Ψ i β hβ β U₀).re := by
      have hval := Φ.modes.psi_eq i hβ hb U₀
      rw [Φ.modes_g i β, Complex.ofReal_one, inv_one, one_mul] at hval
      dsimp only [g_phys]
      rw [dite_eq_left hβ]
      exact congrArg Complex.re hval.symm
    have hd_within : HasDerivWithinAt g_phys ((deriv (Φ.modes.Ψ i β hβ) β U₀).re) (Ici β) β :=
      hΨ_hd.hasDerivWithinAt.congr_of_eventuallyEq hev_Ici heq_β
    have hderiv_eq : deriv g_phys β = (deriv (Φ.modes.Ψ i β hβ) β U₀).re :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici β)).symm.trans
        (hd_within.derivWithin (uniqueDiffWithinAt_Ici β))
    have hpd_eq : psiDotFn Φ.PF β i u v = (Φ.modes.psiDot i hβ U₀).re := by
      unfold psiDotFn refDot SmoothModes.psiDot
      change β * deriv g_phys β = (((β : ℝ) : ℂ) * deriv (Φ.modes.Ψ i β hβ) β U₀).re
      rw [hderiv_eq, Complex.re_ofReal_mul]
    rw [hpd_eq]
    calc |(Φ.modes.psiDot i hβ U₀).re|
        ≤ ‖Φ.modes.psiDot i hβ U₀‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Φ.modes.psiDot i hβ‖ * ‖U₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N.eval (refA ν β) * x2Norm (refA ν β) u v :=
          mul_le_mul hψdot_bd (norm_toX2_le_x2Norm ha0 hu hv) (norm_nonneg _) (N.eval_nonneg ha0.le)
  · have hzero : psiDotFn Φ.PF β i u v = 0 := by
      unfold psiDotFn refDot
      change β * deriv g_phys β = 0
      rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
    rw [hzero, abs_zero]
    exact mul_nonneg (N.eval_nonneg ha0.le) (x2Norm_nonneg _ _ _)

/-! ### 3. Pointwise identification & `X²` norm bound for `phiDotU` / `phiDotV` -/

/-- `x2Norm a u v ≤ √2 * ‖toX2 a u v‖` for `u, v ∈ L²(ouMeasure a)`. -/
lemma x2Norm_le_sqrt2_norm_toX2 {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a u v ≤ √2 * ‖toX2 a u v‖ := by
  have hsq : ∀ (g : ℝ → ℝ) (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)),
      IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) ∧
      ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x := by
    intro g hg
    have hint_ou : Integrable (fun x => ‖(g x : ℂ)‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hint_real : Integrable (fun x => g x ^ 2) (ouMeasure a) :=
      hint_ou.congr (Eventually.of_forall fun x => by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hint_Ioi : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) :=
      (integrableOn_ouW_mul ha hint_real).congr_fun
        (fun x _ => by dsimp only; rw [ouW_eq_gw, mul_comm]) measurableSet_Ioi
    refine ⟨hint_Ioi, ?_⟩
    rw [norm_toLpOU_sq hg, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw, mul_comm]
  obtain ⟨hiu, hnu⟩ := hsq u hu
  obtain ⟨hiv, hnv⟩ := hsq v hv
  have hadd : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) =
      ‖(toX2 a u v).1‖ ^ 2 + ‖(toX2 a u v).2‖ ^ 2 := by
    have : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) =
        (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x := by
      rw [← integral_add hiu hiv]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [this, ← hnu, ← hnv]; rfl
  unfold x2Norm
  rw [hadd]
  have h1 : ‖(toX2 a u v).1‖ ^ 2 ≤ ‖toX2 a u v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
  have h2 : ‖(toX2 a u v).2‖ ^ 2 ≤ ‖toX2 a u v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
  calc √(‖(toX2 a u v).1‖ ^ 2 + ‖(toX2 a u v).2‖ ^ 2)
      ≤ √(2 * ‖toX2 a u v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = √2 * ‖toX2 a u v‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]

/-- **Pointwise `ouRep` identification, realness, `MemLp`, `toX2` identity, and `X²` norm bound
for `phiDotU` / `phiDotV`** (`i ∈ centralModes`). -/
theorem phiDot_ouRep_and_x2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let ha := (Φ.PF.coupled β hβ).ha
        ∀ i ∈ centralModes,
          let W := dom0Incl ha (Φ.modes.phiDot i hβ)
          star W = W ∧
          (∀ x : ℝ, phiDotU Φ.PF β i x = (ouRep ha W.1 |x|).re ∧
                    phiDotV Φ.PF β i x = (ouRep ha W.2 |x|).re) ∧
          MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure a) ∧
          x2Norm a (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) ≤ N.eval a ∧
          toX2 a (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) = W := by
  obtain ⟨N₀, β_md, hβ_md1, hβ_mds, hmd⟩ := modes_central_dot_bounds Φ
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  let N : PosPoly := (PosPoly.const 2 (by norm_num)).mul N₀
  let β₀ : ℝ := max β_md (β_cl + 1)
  refine ⟨N, β₀, hβ_md1.trans (le_max_left _ _), fun β hβ hβ0 => ?_⟩
  have hβ_md : β_md ≤ β := (le_max_left _ _).trans hβ0
  have hβ_cl : β_cl < β := by have := (le_max_right _ _).trans hβ0; linarith
  have hb : Φ.modes.βs < β := lt_of_lt_of_le hβ_mds hβ_md
  have ha := (Φ.PF.coupled β hβ).ha
  dsimp only
  intro i hi
  let W := dom0Incl ha (Φ.modes.phiDot i hβ)
  -- (1) Realness of `W`: `star W = W`
  have hstar : star W = W := by
    have hreal_ev : ∀ᶠ t in 𝓝 β, dom0StarL ha (Φ.modes.Φ i β hβ t) = Φ.modes.Φ i β hβ t := by
      filter_upwards [Φ.modes.Φ_rep i β hβ hb, Ioi_mem_nhds hb] with t hrep ht_gt
      have hbt : Φ.β₁ ≤ t := Φ.modes.hβs.trans ht_gt.le
      apply dom0Incl_injective ha
      rw [dom0Incl_dom0StarL, hrep hbt, Φ.modes_g i t, Complex.ofReal_one, one_smul]
      exact star_toX2_real _ _ _
    have hd1 : HasDerivAt (fun t => dom0StarL ha (Φ.modes.Φ i β hβ t))
        (dom0StarL ha (deriv (Φ.modes.Φ i β hβ) β)) β :=
      (dom0StarL ha).hasFDerivAt.comp_hasDerivAt β (Φ.modes.hasDerivAt_Φ i hβ hb)
    have hd2 : HasDerivAt (Φ.modes.Φ i β hβ) (deriv (Φ.modes.Φ i β hβ) β) β :=
      Φ.modes.hasDerivAt_Φ i hβ hb
    have hdeq : dom0StarL ha (deriv (Φ.modes.Φ i β hβ) β) = deriv (Φ.modes.Φ i β hβ) β :=
      (hd1.congr_of_eventuallyEq (hreal_ev.mono fun t ht => ht.symm)).unique hd2
    have hsm : dom0StarL ha (Φ.modes.phiDot i hβ) = Φ.modes.phiDot i hβ := by
      unfold SmoothModes.phiDot
      have hr : ((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β hβ) β = β • deriv (Φ.modes.Φ i β hβ) β :=
        (algebraMap_smul ℂ β (deriv (Φ.modes.Φ i β hβ) β)).symm
      rw [hr, map_smul, hdeq]
    have hinc := congrArg (dom0Incl ha) hsm
    rwa [dom0Incl_dom0StarL] at hinc
  -- (2) Pointwise identification `phiDotU/V` with `(ouRep ha W.{1,2} |x|).re`
  have hpt : ∀ x : ℝ, phiDotU Φ.PF β i x = (ouRep ha W.1 |x|).re ∧
      phiDotV Φ.PF β i x = (ouRep ha W.2 |x|).re := by
    intro x
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hev : ∀ᶠ t in 𝓝 β,
        (if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiU i x else 0) =
          (dom0EvU ha hx0 (Φ.modes.Φ i β hβ t)).re ∧
        (if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiV i x else 0) =
          (dom0EvV ha hx0 (Φ.modes.Φ i β hβ t)).re := by
      filter_upwards [Φ.modes.Φ_rep i β hβ hb, Ioi_mem_nhds hb, Ioi_mem_nhds hβ_cl] with t hrep ht1 ht2
      have hbt : Φ.β₁ ≤ t := Φ.modes.hβs.trans ht1.le
      obtain ⟨c1, c2⟩ := hcl t hbt ht2.le i
      obtain ⟨r1, r2⟩ := ouRep_smul_colIn (Φ.PF.five t hbt) i ha c1 c2 (Φ.modes.g i t : ℂ) |x| hx0
      rw [dite_eq_left hbt, dite_eq_left hbt, dom0EvU_apply, dom0EvV_apply, hrep hbt, r1, r2,
        Φ.modes_g i t, Complex.ofReal_one, one_mul, one_mul, Complex.ofReal_re, Complex.ofReal_re]
      have hevenU : (Φ.PF.five t hbt).phiU i |x| = (Φ.PF.five t hbt).phiU i x := by
        unfold FiveModeData.phiU; rw [abs_abs]
      have hevenV : (Φ.PF.five t hbt).phiV i |x| = (Φ.PF.five t hbt).phiV i x := by
        unfold FiveModeData.phiV; rw [abs_abs]
      exact ⟨hevenU.symm, hevenV.symm⟩
    have hdu : HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiU i x else 0)
        (dom0EvU ha hx0 (deriv (Φ.modes.Φ i β hβ) β)).re β :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β
        (hasDerivAt_clm_const (T := dom0EvU ha hx0) (Φ.modes.hasDerivAt_Φ i hβ hb))).congr_of_eventuallyEq
          (hev.mono fun t ht => ht.1)
    have hdv : HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiV i x else 0)
        (dom0EvV ha hx0 (deriv (Φ.modes.Φ i β hβ) β)).re β :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β
        (hasDerivAt_clm_const (T := dom0EvV ha hx0) (Φ.modes.hasDerivAt_Φ i hβ hb))).congr_of_eventuallyEq
          (hev.mono fun t ht => ht.2)
    constructor
    · unfold phiDotU refDot
      rw [hdu.deriv]
      have h1 : dom0EvU ha hx0 (Φ.modes.phiDot i hβ) =
          ((β : ℝ) : ℂ) * dom0EvU ha hx0 (deriv (Φ.modes.Φ i β hβ) β) := by
        unfold SmoothModes.phiDot; rw [map_smul, smul_eq_mul]
      have h2 := congrArg Complex.re h1
      rw [Complex.re_ofReal_mul] at h2
      exact h2.symm
    · unfold phiDotV refDot
      rw [hdv.deriv]
      have h1 : dom0EvV ha hx0 (Φ.modes.phiDot i hβ) =
          ((β : ℝ) : ℂ) * dom0EvV ha hx0 (deriv (Φ.modes.Φ i β hβ) β) := by
        unfold SmoothModes.phiDot; rw [map_smul, smul_eq_mul]
      have h2 := congrArg Complex.re h1
      rw [Complex.re_ofReal_mul] at h2
      exact h2.symm
  -- (3) `MemLp` and `toX2` identity via `ouRep_re_of_star` and `ouRep_spec`
  have hdom := (dom0ToDom ha (Φ.modes.phiDot i hβ)).2
  have hW1_dom : W.1 ∈ ouDomain ha := (Submodule.mem_prod.mp hdom).1
  have hW2_dom : W.2 ∈ ouDomain ha := (Submodule.mem_prod.mp hdom).2
  have hre1 := (ouRep_re_of_star ha ⟨W.1, hW1_dom⟩ (congrArg Prod.fst hstar)).1
  have hre2 := (ouRep_re_of_star ha ⟨W.2, hW2_dom⟩ (congrArg Prod.snd hstar)).1
  have hae1 : (fun x => (phiDotU Φ.PF β i x : ℂ)) =ᵐ[ouMeasure (refA ν β)] (W.1 : ℝ → ℂ) := by
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨W.1, hW1_dom⟩)).2.1,
      ae_ouMeasure_of_pos (b := refA ν β) fun x hx => hx] with x hx_rep hx_pos
    rw [(hpt x).1, abs_of_pos hx_pos, ← (hre1 x hx_pos.le).1, hx_rep]
  have hae2 : (fun x => (phiDotV Φ.PF β i x : ℂ)) =ᵐ[ouMeasure (refA ν β)] (W.2 : ℝ → ℂ) := by
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨W.2, hW2_dom⟩)).2.1,
      ae_ouMeasure_of_pos (b := refA ν β) fun x hx => hx] with x hx_rep hx_pos
    rw [(hpt x).2, abs_of_pos hx_pos, ← (hre2 x hx_pos.le).1, hx_rep]
  have hmem1 : MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    (Lp.memLp W.1).ae_eq hae1.symm
  have hmem2 : MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    (Lp.memLp W.2).ae_eq hae2.symm
  have htoX2 : toX2 (refA ν β) (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) = W := by
    apply Prod.ext
    · change R10.toLpOU (refA ν β) (fun x => (phiDotU Φ.PF β i x : ℂ)) = W.1
      rw [R10.toLpOU_eq_of_memLp hmem1]
      exact Lp.ext (hmem1.coeFn_toLp.trans hae1)
    · change R10.toLpOU (refA ν β) (fun x => (phiDotV Φ.PF β i x : ℂ)) = W.2
      rw [R10.toLpOU_eq_of_memLp hmem2]
      exact Lp.ext (hmem2.coeFn_toLp.trans hae2)
  have hx2_le : x2Norm (refA ν β) (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) ≤ N.eval (refA ν β) := by
    have h1 := x2Norm_le_sqrt2_norm_toX2 ha hmem1 hmem2
    rw [htoX2] at h1
    have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3 : ‖W‖ ≤ N₀.eval (refA ν β) := (hmd β hβ hβ_md i hi).2.1
    have hNeval : N.eval (refA ν β) = 2 * N₀.eval (refA ν β) := by
      simp only [N, PosPoly.eval_mul, PosPoly.eval_const]
    rw [hNeval]
    exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) zero_le_two)
  exact ⟨hstar, hpt, hmem1, hmem2, hx2_le, htoX2⟩

/-! ### 4. Pointwise identification of `projPhiDotU/V` with `Canon.MA` and `rS⁻¹ • Canon.MS` -/

/-- Local copy of rank-1 Riesz projection factorization (same 20-line proof as `FinS3b0`). -/
private lemma rieszDom_rank_one_eq_smul' {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a canonK canonK' ν β₀)
    {Pi : H2 (Canon.a canonK canonK' ν β₀) →L[ℂ] dom0Submodule ha₀}
    {φ : dom0Submodule ha₀} {ψ : H2 (Canon.a canonK canonK' ν β₀) →L[ℂ] ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hres : ∀ z ∈ sphere c r,
      (∀ g, z • dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) -
        Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) = g) ∧
      (∀ w, Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w) = w))
    (hPi_eq : Pi = Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t)
    (hint : CircleIntegrable (fun z => Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z) c r)
    (hin : dist (lam : ℂ) c < r)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp Pi) : H2 (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2 (Canon.a canonK canonK' ν β₀))) = 1)
    (hfix : ∀ w : dom0Submodule ha₀,
      Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w = (lam : ℂ) • dom0Incl ha₀ w →
        Pi (dom0Incl ha₀ w) = w)
    (hφ_eig : Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t φ = (lam : ℂ) • dom0Incl ha₀ φ)
    (hψ_eig : ∀ w : dom0Submodule ha₀,
      ψ (Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w) = (lam : ℂ) * ψ (dom0Incl ha₀ w))
    (hψ_1 : ψ (dom0Incl ha₀ φ) = 1) :
    ∀ g : H2 (Canon.a canonK canonK' ν β₀), Pi g = ψ g • φ := by
  let P := (dom0Incl ha₀).comp Pi
  let V := LinearMap.range (P : H2 (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2 (Canon.a canonK canonK' ν β₀))
  have hφ_V : dom0Incl ha₀ φ ∈ V := ⟨dom0Incl ha₀ φ, by
    change dom0Incl ha₀ (Pi (dom0Incl ha₀ φ)) = dom0Incl ha₀ φ
    rw [hfix φ hφ_eig]⟩
  have hφ_ne : dom0Incl ha₀ φ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hψ_1; exact zero_ne_one hψ_1
  have hneV : (⟨dom0Incl ha₀ φ, hφ_V⟩ : V) ≠ 0 := fun h0 => hφ_ne (congrArg Subtype.val h0)
  have hfac_raw : ∀ g, dom0Incl ha₀ (Pi g) = (ψ.comp P) g • dom0Incl ha₀ φ := by
    intro g
    have hg_V : dom0Incl ha₀ (Pi g) ∈ V := ⟨g, rfl⟩
    obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hrank ⟨_, hg_V⟩
    have hval : dom0Incl ha₀ (Pi g) = α • dom0Incl ha₀ φ := (congrArg Subtype.val hα).symm
    have hα_eq : (ψ.comp P) g = α := by
      change ψ (dom0Incl ha₀ (Pi g)) = α
      rw [hval, map_smul, hψ_1, smul_eq_mul, mul_one]
    rw [hα_eq, hval]
  have hdual : ψ.comp P = ψ :=
    dual_row_eq_of_eigenrow hν1 hν2 ha₀ hr hres hPi_eq hint hin hfac_raw hψ_eig hψ_1
  intro g
  apply dom0Incl_injective ha₀
  rw [map_smul, hfac_raw g, hdual]

set_option maxHeartbeats 2800000 in
/-- **Exact pointwise identification of `projPhiDotU/V` with the canonical complementary
differentiated columns `Canon.MA` and `rS⁻¹ • Canon.MS`** (`1 / 2 ≤ |rS| ≤ 1`). -/
theorem projPhiDot_eq_canon_Q0 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let ha : 0 < Canon.a canonK canonK' ν β := (Φ.PF.coupled β hβ).ha
        let a := Canon.a canonK canonK' ν β
        let WS : (ouDomain ha).prod (ouDomain ha) :=
          dom0ToDom ha (β • deriv (Canon.phiSdom canonK canonK' ν β Φ.hν1 Φ.hν2.le ha) β)
        let WA : (ouDomain ha).prod (ouDomain ha) :=
          dom0ToDom ha (β • deriv (Canon.phiAdom canonK canonK' ν pocketN0 β Φ.hν1 Φ.hν2.le ha) β)
        let MS : (ouDomain ha).prod (ouDomain ha) :=
          WS - Canon.psiS canonK canonK' ν β Φ.hν1 Φ.hν2.le ha (WS : H2 a) •
                 Canon.phiS canonK canonK' ν β Φ.hν1 Φ.hν2.le ha -
               Canon.psiA canonK canonK' ν β Φ.hν1 Φ.hν2.le ha (WS : H2 a) •
                 Canon.phiA canonK canonK' ν β Φ.hν1 Φ.hν2.le ha
        let MA : (ouDomain ha).prod (ouDomain ha) :=
          WA - Canon.psiS canonK canonK' ν β Φ.hν1 Φ.hν2.le ha (WA : H2 a) •
                 Canon.phiS canonK canonK' ν β Φ.hν1 Φ.hν2.le ha -
               Canon.psiA canonK canonK' ν β Φ.hν1 Φ.hν2.le ha (WA : H2 a) •
                 Canon.phiA canonK canonK' ν β Φ.hν1 Φ.hν2.le ha
        ∃ rS : ℝ, 1 / 2 ≤ |rS| ∧ |rS| ≤ 1 ∧
          (∀ x : ℝ,
            projPhiDotU Φ.PF β hβ .amp x = (ouRep ha (MA : H2 a).1 |x|).re ∧
            projPhiDotV Φ.PF β hβ .amp x = (ouRep ha (MA : H2 a).2 |x|).re) ∧
          (∀ x : ℝ,
            projPhiDotU Φ.PF β hβ .weak x = rS⁻¹ * (ouRep ha (MS : H2 a).1 |x|).re ∧
            projPhiDotV Φ.PF β hβ .weak x = rS⁻¹ * (ouRep ha (MS : H2 a).2 |x|).re) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_wg, hwg⟩ :=
    Canon.canon_weakgauge_bundle canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ :=
    Canon.canon_central_static_family canonColdFamily hν1 hν2
  obtain ⟨_, _, β_eig, _, heig_c⟩ := Φ.isNamed.named.central.eig
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨_, β_pd, hβ_pd1, hpd⟩ := phiDot_ouRep_and_x2 Φ
  let β_base : ℝ := max (max (max Φ.β₁ (Φ.modes.βs + 1)) (max β_wg β_pd))
    (max (max (β_st + 1) (β_eig + 1)) (max (β_cl + 1) (β_cf + 1)))
  refine ⟨β_base, (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ hβ₀ hβ_base => ?_⟩
  have hβs_lt : Φ.modes.βs < β₀ := by
    have h1 : Φ.modes.βs + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_base
    linarith only [h1]
  have hβ_wg : β_wg ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_base
  have hβ_pd : β_pd ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_base
  have hβ_st1 : β_st + 1 ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_eig1 : β_eig + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_cl1 : β_cl + 1 ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_cf1 : β_cf + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_base
  let D₀ := Φ.PF.coupled β₀ hβ₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let a₀ : ℝ := Canon.a canonK canonK' ν β₀
  obtain ⟨ha₀, δ_wg, WG⟩ := hwg β₀ hβ_wg
  let Pdom := WG.hproj.hdom
  obtain ⟨_, hst₀⟩ := hst β₀ (by linarith only [hβ_st1])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdistS₀, _, _, _, habsA₀, _, _, _, _,
    _, hφS_hilb₀, hφS_star₀, _, _, _, _, hφA_0₀, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hst₀ ha₀
  have hLdom_eq : ∀ t : ℝ, Exact.opDom D₀ t = Canon.Ldom canonK canonK' ν β₀ hν1 hν2.le ha₀ t := fun t =>
    (Canon.Ldom_eq_physOpDom hν1 hν2.le ha₀ D₀.hE_eq D₀.hμ_eq (fun x => congrFun D₀.hF_eq x) t).symm
  -- Eigenvalue identification on `ball β₀ 1` (identical to `FinS3b0.lean:276-332`)
  have hlam_eq : ∀ t ∈ ball β₀ 1,
      Canon.lamS canonK canonK' ν t = Φ.lam .weak t ∧
      Canon.lamA canonK canonK' ν t = Φ.lam .amp t := by
    intro t ht
    have hdist : |t - β₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    have ht_st : β_st ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_st1]
    have ht_eig : β_eig ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_eig1]
    have ht_cf : β_cf ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_cf1]
    have hCFt := hcf t ht_cf ν hνI
    have hat_50 : (50000 : ℝ) ≤ Canon.a canonK canonK' ν t := hCFt.ha
    have hat_pos : 0 < Canon.a canonK canonK' ν t := by linarith only [hat_50]
    obtain ⟨_, hst_t⟩ := hst t ht_st
    obtain ⟨hat800, _, _, _, _, _, _, _, _, _,
      hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, _,
      _, _, _, _, _, _, _, _, _, _,
      hφS_eig, hφS_hilb, _, _, _, _, hφA_eig, hφA_0, _,
      _, _, _, _, _, _, _, _, _, _, _⟩ := hst_t hat_pos
    obtain ⟨⟨Dt⟩, hlamS_nam_neg, hlamA_nam_pos, _, _, hspec_t⟩ := heig_c t ht_eig
    have hL_t : Dt.linOp = Canon.L canonK canonK' ν t hν1 hν2.le hat_pos :=
      coupledLin_eq_canonL hν1 hν2.le hat_pos Dt.hE_eq Dt.hμ_eq (fun x => congrFun Dt.hF_eq x)
    have hφS_ne : (Canon.phiS canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) ≠ 0 := by
      intro h0
      rw [h0] at hφS_hilb
      simp only [hilbNormSq, Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hφS_hilb
      norm_num at hφS_hilb
    have hφA_ne : (Canon.phiA canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) ≠ 0 := by
      intro h0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero hat_pos le_rfl] at hφA_0
      exact zero_ne_one hφA_0
    have hS_not : (Canon.lamS canonK canonK' ν t : ℂ) ∉ nonEig Dt.linOp := fun hmem =>
      hφS_ne (hmem _ (by rw [hL_t]; exact hφS_eig))
    have hA_not : (Canon.lamA canonK canonK' ν t : ℂ) ∉ nonEig Dt.linOp := fun hmem =>
      hφA_ne (hmem _ (by rw [hL_t]; exact hφA_eig))
    have hat800' : (800 : ℝ) ≤ refA ν t := hat800
    have hS_or := (hspec_t Dt).1 (Canon.lamS canonK canonK' ν t : ℂ)
      (by rw [Complex.ofReal_re]; linarith only [hlamS_le1, hat800']) |>.mp hS_not
    have hA_or := (hspec_t Dt).1 (Canon.lamA canonK canonK' ν t : ℂ)
      (by rw [Complex.ofReal_re]; linarith only [hlamA_le1, hat800']) |>.mp hA_not
    constructor
    · rcases hS_or with h | h
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h; linarith only [hlamS_neg, hlamA_nam_pos, this]
    · rcases hA_or with h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [hlamA_pos, hlamS_nam_neg, this]
      · exact Complex.ofReal_injective h
  have hnhds_wg : ball β₀ δ_wg ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self Pdom.hδ)
  have hdistS_ev : ∀ᶠ t in 𝓝 β₀,
      dist (Canon.lamS canonK canonK' ν t : ℂ) (pocketZ0 a₀ ν) < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
    have hc : ContinuousAt (fun t => dist (Canon.lamS canonK canonK' ν t : ℂ) (pocketZ0 a₀ ν)) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp (Pdom.hlamS_cd.continuousOn.continuousAt hnhds_wg)).dist
        continuousAt_const
    exact hc.eventually (isOpen_Iio.mem_nhds hdistS₀)
  have hdistA_ev : ∀ᶠ t in 𝓝 β₀,
      dist (Canon.lamA canonK canonK' ν t : ℂ) 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
    have hc : ContinuousAt (fun t => dist (Canon.lamA canonK canonK' ν t : ℂ) 0) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp (Pdom.hlamA_cd.continuousOn.continuousAt hnhds_wg)).dist
        continuousAt_const
    have h0 : dist (Canon.lamA canonK canonK' ν β₀ : ℂ) 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  have hrS_pos : 0 < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
    have hz_ne : pocketZ0 a₀ ν ≠ 0 := by
      intro h0; rw [h0, norm_zero, mul_zero] at hdistS₀
      exact not_lt_of_ge dist_nonneg hdistS₀
    positivity
  have hrA_pos : 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) :=
    div_pos (by have := four_le_pocketN0; positivity) (kumG_pos (half_pos ha₀))
  -- Uniformly typed abbreviations in `H2 a₀` / `dom0Submodule ha₀` (defeq to `refA ν β₀`)
  let Φ_w : ℝ → dom0Submodule ha₀ := Φ.modes.Φ .weak β₀ hβ₀
  let Φ_a : ℝ → dom0Submodule ha₀ := Φ.modes.Φ .amp β₀ hβ₀
  let Ψ_w : ℝ → H2 a₀ →L[ℂ] ℂ := Φ.modes.Ψ .weak β₀ hβ₀
  let Ψ_a : ℝ → H2 a₀ →L[ℂ] ℂ := Φ.modes.Ψ .amp β₀ hβ₀
  let φS_phys : H2 a₀ := (S₀.phi .weak : H2Space (refA ν β₀))
  let φA_phys : H2 a₀ := (S₀.phi .amp : H2Space (refA ν β₀))
  let ψS_phys : H2 a₀ →L[ℂ] ℂ := S₀.psi .weak
  let ψA_phys : H2 a₀ →L[ℂ] ℂ := S₀.psi .amp
  let dΦ_w : dom0Submodule ha₀ := Φ.modes.phiDot .weak hβ₀
  let dΦ_a : dom0Submodule ha₀ := Φ.modes.phiDot .amp hβ₀
  -- Factorization of `Canon.PiS t` and `Canon.PiA t` on `𝓝 β₀`
  have hPi_ev : ∀ᶠ t in 𝓝 β₀,
      (∀ U : H2 a₀, Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t U = Ψ_w t U • Φ_w t) ∧
      (∀ U : H2 a₀, Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t U = Ψ_a t U • Φ_a t) ∧
      t ∈ ball β₀ δ_wg ∧
      dom0EvalU0 ha₀ (Φ_a t) = 1 := by
    have hball_nhds : ball β₀ (min δ_wg 1) ∈ 𝓝 β₀ :=
      isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min Pdom.hδ one_pos))
    filter_upwards [hball_nhds, Ioi_mem_nhds hβs_lt, hdistS_ev, hdistA_ev,
      Φ.modes.Φ_rep .weak β₀ hβ₀ hβs_lt, Φ.modes.Φ_rep .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Ψ_rep .weak β₀ hβ₀ hβs_lt, Φ.modes.Ψ_rep .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Φ_eig .weak β₀ hβ₀ hβs_lt, Φ.modes.Φ_eig .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Ψ_eig .weak β₀ hβ₀ hβs_lt, Φ.modes.Ψ_eig .amp β₀ hβ₀ hβs_lt] with
      t ht_ball ht_gt hdistS_t hdistA_t hΦw_rep hΦa_rep hΨw_rep hΨa_rep
      hΦw_eig hΦa_eig hΨw_eig hΨa_eig
    have ht_wg : t ∈ ball β₀ δ_wg := Metric.ball_subset_ball (min_le_left _ _) ht_ball
    have ht_1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_right _ _) ht_ball
    have hbt : Φ.β₁ ≤ t := Φ.modes.hβs.trans ht_gt.le
    have hdist1 : |t - β₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht_1
    have ht_cl : β_cl ≤ t := by linarith only [(abs_lt.mp hdist1).1, hβ_cl1]
    obtain ⟨hlamS_eq, hlamA_eq⟩ := hlam_eq t ht_1
    let Dt := Φ.PF.coupled t hbt
    let St := Φ.PF.five t hbt
    obtain ⟨hcl_w1, hcl_w2⟩ := hcl t hbt ht_cl .weak
    obtain ⟨hcl_a1, hcl_a2⟩ := hcl t hbt ht_cl .amp
    have hΦw_eq : dom0Incl ha₀ (Φ_w t) = colIn St .weak a₀ := by
      have h1 : dom0Incl ha₀ (Φ_w t) = (Φ.modes.g .weak t : ℂ) • colIn St .weak a₀ := hΦw_rep hbt
      rw [h1, Φ.modes_g .weak t, Complex.ofReal_one, one_smul]
    have hΦa_eq : dom0Incl ha₀ (Φ_a t) = colIn St .amp a₀ := by
      have h1 : dom0Incl ha₀ (Φ_a t) = (Φ.modes.g .amp t : ℂ) • colIn St .amp a₀ := hΦa_rep hbt
      rw [h1, Φ.modes_g .amp t, Complex.ofReal_one, one_smul]
    have hSameCol : ∀ i : ModeIdx,
        ClassicalNeumann (St.phiU i) (phiU1 St i) (phiU2 St i) →
        ClassicalNeumann (St.phiV i) (phiV1 St i) (phiV2 St i) →
        SameFn (colIn St i a₀) (St.phi i : H2Space (refA ν t)) := by
      intro i hc1 hc2
      have hfd1 := mem_formDomain_of_ouDomain Dt.ha ⟨_, (Submodule.mem_prod.mp (St.phi i).2).1⟩
      have hfd2 := mem_formDomain_of_ouDomain Dt.ha ⟨_, (Submodule.mem_prod.mp (St.phi i).2).2⟩
      have hfd1₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom St i ha₀ hc1 hc2)).1⟩
      have hfd2₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom St i ha₀ hc1 hc2)).2⟩
      constructor
      · filter_upwards [(ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hfd1₀).2.1,
          (ouMeasure_ac (refA ν t)).ae_le (ouRep_spec Dt.ha hfd1).2.1,
          ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx
        rw [hx1, hx2, (ouRep_colIn St i ha₀ hc1 hc2 x (mem_Ioi.mp hx).le).1, (ouRep_phi St i (mem_Ioi.mp hx).le).1]
      · filter_upwards [(ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hfd2₀).2.1,
          (ouMeasure_ac (refA ν t)).ae_le (ouRep_spec Dt.ha hfd2).2.1,
          ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx
        rw [hx1, hx2, (ouRep_colIn St i ha₀ hc1 hc2 x (mem_Ioi.mp hx).le).2, (ouRep_phi St i (mem_Ioi.mp hx).le).2]
    have hΨw_1 : Ψ_w t (dom0Incl ha₀ (Φ_w t)) = 1 := by
      have h1 : Ψ_w t (colIn St .weak a₀) =
          (Φ.modes.g .weak t : ℂ)⁻¹ * St.psi .weak (St.phi .weak : H2Space (refA ν t)) :=
        hΨw_rep hbt _ _ (hSameCol .weak hcl_w1 hcl_w2)
      rw [hΦw_eq, h1, Φ.modes_g .weak t, Complex.ofReal_one, inv_one, one_mul]
      simpa using St.hbiorth .weak .weak
    have hΨa_1 : Ψ_a t (dom0Incl ha₀ (Φ_a t)) = 1 := by
      have h1 : Ψ_a t (colIn St .amp a₀) =
          (Φ.modes.g .amp t : ℂ)⁻¹ * St.psi .amp (St.phi .amp : H2Space (refA ν t)) :=
        hΨa_rep hbt _ _ (hSameCol .amp hcl_a1 hcl_a2)
      rw [hΦa_eq, h1, Φ.modes_g .amp t, Complex.ofReal_one, inv_one, one_mul]
      simpa using St.hbiorth .amp .amp
    obtain ⟨_, hintS, hintA, _, _, _, hfixS, hrankS, _, _, _, hfixA, hrankA, _⟩ := Pdom.hball_spec t ht_wg
    have hPiS := rieszDom_rank_one_eq_smul' hν1 hν2.le ha₀ hrS_pos
      (fun z hz => ⟨((Pdom.hRdom z (Or.inl (Or.inr hz))).2 t ht_wg).1,
        ((Pdom.hRdom z (Or.inl (Or.inr hz))).2 t ht_wg).2.1⟩)
      rfl hintS hdistS_t hrankS hfixS
      (by rw [← hLdom_eq t, hlamS_eq]; exact hΦw_eig)
      (fun w => by rw [← hLdom_eq t, hlamS_eq]; exact hΨw_eig w) hΨw_1
    have hPiA := rieszDom_rank_one_eq_smul' hν1 hν2.le ha₀ hrA_pos
      (fun z hz => ⟨((Pdom.hRdom z (Or.inr hz)).2 t ht_wg).1,
        ((Pdom.hRdom z (Or.inr hz)).2 t ht_wg).2.1⟩)
      rfl hintA hdistA_t hrankA hfixA
      (by rw [← hLdom_eq t, hlamA_eq]; exact hΦa_eig)
      (fun w => by rw [← hLdom_eq t, hlamA_eq]; exact hΨa_eig w) hΨa_1
    have hevA0 : dom0EvalU0 ha₀ (Φ_a t) = 1 := by
      show ouRep ha₀ (dom0Incl ha₀ (Φ_a t)).1 0 = 1
      rw [hΦa_eq, (ouRep_colIn St .amp ha₀ hcl_a1 hcl_a2 0 le_rfl).1]
      have h5 := St.hnorm_amp
      simpa [FiveModeData.phiU] using congrArg (fun r : ℝ => (r : ℂ)) h5
    exact ⟨hPiS, hPiA, ht_wg, hevA0⟩
  -- Deduce `Canon.phiAdom =ᶠ[𝓝 β₀] Φ_a` and `Canon.phiSdom t = r(t) • Φ_w t`
  have hphiA_ev : Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ =ᶠ[𝓝 β₀] Φ_a := by
    filter_upwards [hPi_ev] with t ⟨_, hPiA, ht_wg, hevA0⟩
    have hfix : Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t)) =
        Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t := by
      rw [(Pdom.hphiA_ball t ht_wg).2.2.1, (Pdom.hphiA_ball t ht_wg).2.2.2.1, one_smul]
    have hev1 := (Pdom.hphiA_ball t ht_wg).2.1
    have hmul : Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t =
        Ψ_a t (dom0Incl ha₀ (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t)) • Φ_a t :=
      hfix.symm.trans (hPiA _)
    have hc1 : Ψ_a t (dom0Incl ha₀ (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t)) = 1 := by
      have h1 := congrArg (dom0EvalU0 ha₀) hmul
      rw [hev1, map_smul, hevA0, smul_eq_mul, mul_one] at h1
      exact h1.symm
    rw [hmul, hc1, one_smul]
  let rFn : ℝ → ℂ := fun t =>
    Ψ_w t (dom0Incl ha₀ (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀ t))
  have hphiS_ev : ∀ᶠ t in 𝓝 β₀,
      Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀ t = rFn t • Φ_w t := by
    filter_upwards [hPi_ev] with t ⟨hPiS, _, ht_wg, _⟩
    have hfix := (WG.hball t ht_wg).2.2.1
    rw [← hfix, hPiS]
  -- Evaluate at `β₀`: `Canon.phiA = φA_phys`, `Canon.phiS = r₀ • φS_phys`, `r₀` real, `1/2 ≤ |r₀| ≤ 1`
  have hΦw0 : dom0Incl ha₀ (Φ_w β₀) = φS_phys := by
    have h := Φ.modes.phi_eq .weak hβ₀ hβs_lt
    rw [Φ.modes_g .weak β₀, Complex.ofReal_one, one_smul] at h; exact h
  have hΦa0 : dom0Incl ha₀ (Φ_a β₀) = φA_phys := by
    have h := Φ.modes.phi_eq .amp hβ₀ hβs_lt
    rw [Φ.modes_g .amp β₀, Complex.ofReal_one, one_smul] at h; exact h
  have hΨw0 : ∀ U : H2 a₀, Ψ_w β₀ U = ψS_phys U := fun U => by
    have h := Φ.modes.psi_eq .weak hβ₀ hβs_lt U
    rw [Φ.modes_g .weak β₀, Complex.ofReal_one, inv_one, one_mul] at h; exact h
  have hΨa0 : ∀ U : H2 a₀, Ψ_a β₀ U = ψA_phys U := fun U => by
    have h := Φ.modes.psi_eq .amp hβ₀ hβs_lt U
    rw [Φ.modes_g .amp β₀, Complex.ofReal_one, inv_one, one_mul] at h; exact h
  have hphiS0_eq : (Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) = rFn β₀ • φS_phys := by
    have h := congrArg (dom0Incl ha₀) hphiS_ev.self_of_nhds
    rw [WG.hphiS_0, dom0Incl_dom0OfDom, map_smul, hΦw0] at h
    exact h
  have hphiA0_eq : (Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) = φA_phys := by
    have h := congrArg (dom0Incl ha₀) hphiA_ev.self_of_nhds
    rw [Pdom.hphiA_0, dom0Incl_dom0OfDom, hΦa0] at h
    exact h
  -- `rFn β₀` is real (`rS : ℝ`), with `1/2 ≤ |rS| ≤ 1`
  have hr0_real : (rFn β₀).im = 0 := by
    have hstar_S₀ : star φS_phys = φS_phys := by
      have h : φS_phys = toX2 a₀ (S₀.phiU .weak) (S₀.phiV .weak) := phi_eq_toX2 S₀ .weak
      rw [h]; exact star_toX2_real _ _ _
    have hst := congrArg star hphiS0_eq
    rw [hφS_star₀, Prod_Lp_star_smul, hstar_S₀] at hst
    have hsub : ((starRingEnd ℂ (rFn β₀)) - rFn β₀) • φS_phys = 0 := by
      rw [sub_smul, ← hst, ← hphiS0_eq, sub_self]
    have hconj : starRingEnd ℂ (rFn β₀) = rFn β₀ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (phi_ne_zero S₀ .weak))
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him
    linarith
  let rS : ℝ := (rFn β₀).re
  have hrS_eq : (rS : ℂ) = rFn β₀ := Complex.ext rfl (by rw [Complex.ofReal_im, hr0_real])
  have hrS_sq : rS ^ 2 * (‖φS_phys.1‖ ^ 2 + ‖φS_phys.2‖ ^ 2) = 1 := by
    have h1 := hφS_hilb₀
    rw [hphiS0_eq, ← hrS_eq] at h1
    unfold hilbNormSq at h1
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, ← mul_add] at h1
    exact h1
  have hrS_bds : 1 / 2 ≤ |rS| ∧ |rS| ≤ 1 := by
    obtain ⟨g1, g2⟩ := weak_factor (φ := φS_phys) S₀.hnorm_weak hrS_sq
    have hne : rS ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at hrS_sq; norm_num at hrS_sq
    have habs_pos : 0 < |rS| := abs_pos.mpr hne
    have hlo : 1 / 2 ≤ |rS| := by
      rw [inv_le_comm₀ habs_pos two_pos] at g2; linarith
    exact ⟨hlo, g1⟩
  have hrS_ne : rS ≠ 0 := by intro h0; rw [h0, abs_zero] at hrS_bds; linarith
  -- Match the rank-1 projections at `β₀`
  have hPiS0_eq : ∀ U : H2 a₀,
      Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀ U •
        (Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) = ψS_phys U • φS_phys := by
    intro U
    have h1 := (WG.hball β₀ (Metric.mem_ball_self Pdom.hδ)).2.2.2.2.2.2.2 U
    rw [WG.hpsiS_0, WG.hphiS_0, dom0Incl_dom0OfDom] at h1
    have h2 := congrArg (dom0Incl ha₀) (hPi_ev.self_of_nhds.1 U)
    rw [map_smul, hΦw0, hΨw0 U] at h2
    exact h1.symm.trans h2
  have hPiA0_eq : ∀ U : H2 a₀,
      Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀ U •
        (Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) = ψA_phys U • φA_phys := by
    intro U
    have h1 := Pdom.hPiA_fac0 U
    have h2 := congrArg (dom0Incl ha₀) (hPi_ev.self_of_nhds.2.1 U)
    rw [map_smul, hΦa0, hΨa0 U] at h2
    exact h1.symm.trans h2
  -- Differentiate `hphiA_ev` and `hphiS_ev` at `β₀`!
  let WS : (ouDomain ha₀).prod (ouDomain ha₀) :=
    dom0ToDom ha₀ (β₀ • deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀)
  let WA : (ouDomain ha₀).prod (ouDomain ha₀) :=
    dom0ToDom ha₀ (β₀ • deriv (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀) β₀)
  let MS : (ouDomain ha₀).prod (ouDomain ha₀) :=
    WS - Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀ (WS : H2 a₀) •
           Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ -
         Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀ (WS : H2 a₀) •
           Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀
  let MA : (ouDomain ha₀).prod (ouDomain ha₀) :=
    WA - Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀ (WA : H2 a₀) •
           Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ -
         Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀ (WA : H2 a₀) •
           Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀
  have hWA_eq : (WA : H2 a₀) = dom0Incl ha₀ dΦ_a := by
    have hd_eq : deriv (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀) β₀ =
        deriv Φ_a β₀ := hphiA_ev.deriv_eq
    show dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀) β₀) =
      dom0Incl ha₀ (((β₀ : ℝ) : ℂ) • deriv Φ_a β₀)
    rw [hd_eq, ← algebraMap_smul ℂ β₀ (deriv Φ_a β₀)]
    rfl
  have hWS_eq : ∃ c : ℂ, (WS : H2 a₀) = (rS : ℂ) • dom0Incl ha₀ dΦ_w + c • φS_phys := by
    have hφS_hd : HasDerivAt (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀)
        (deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀) β₀ :=
      ((WG.hphiS_cd.contDiffAt hnhds_wg).differentiableAt one_ne_zero).hasDerivAt
    have hΨw_hd : HasDerivAt Ψ_w (deriv Ψ_w β₀) β₀ := Φ.modes.hasDerivAt_Ψ .weak hβ₀ hβs_lt
    have hΦw_hd : HasDerivAt Φ_w (deriv Φ_w β₀) β₀ := Φ.modes.hasDerivAt_Φ .weak hβ₀ hβs_lt
    have hr_hd : HasDerivAt rFn
        (deriv Ψ_w β₀ (dom0Incl ha₀ (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀ β₀)) +
          Ψ_w β₀ (dom0Incl ha₀ (deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀))) β₀ :=
      hasDerivAt_clm_apply hΨw_hd (hasDerivAt_clm_const (T := dom0Incl ha₀) hφS_hd)
    have hprod_hd := hr_hd.smul hΦw_hd
    have huniq := hφS_hd.unique (hprod_hd.congr_of_eventuallyEq hphiS_ev)
    refine ⟨((β₀ : ℝ) : ℂ) * (deriv Ψ_w β₀
        (dom0Incl ha₀ (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀ β₀)) +
      Ψ_w β₀ (dom0Incl ha₀ (deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀))), ?_⟩
    show dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀) = _
    have hβsm : β₀ • deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀ =
        ((β₀ : ℝ) : ℂ) • deriv (Canon.phiSdom canonK canonK' ν β₀ hν1 hν2.le ha₀) β₀ :=
      (algebraMap_smul ℂ β₀ _).symm
    conv_lhs => rw [hβsm, huniq]
    rw [smul_add, map_add, smul_smul, smul_smul, map_smul, map_smul, hrS_eq,
      mul_comm ((β₀ : ℝ) : ℂ) (rFn β₀), ← smul_smul, hΦw0]
    exact congrArg (· + _) (congrArg (rFn β₀ • ·) (map_smul (dom0Incl ha₀) ((β₀ : ℝ) : ℂ) (deriv Φ_w β₀)).symm)
  -- Project with `Q₀`: `MA = Q₀(dΦ_a)` and `MS = rS • Q₀(dΦ_w)`!
  let Q0 : H2 a₀ → H2 a₀ := fun U => U - ψS_phys U • φS_phys - ψA_phys U • φA_phys
  have hQ0_canon : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ((U - Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀ (U : H2 a₀) •
              Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ -
            Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀ (U : H2 a₀) •
              Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀ :
          (ouDomain ha₀).prod (ouDomain ha₀)) : H2 a₀) = Q0 (U : H2 a₀) := by
    intro U
    show (U : H2 a₀) - Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀ (U : H2 a₀) •
        (Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) -
      Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀ (U : H2 a₀) •
        (Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀ : H2 a₀) = _
    rw [hPiS0_eq, hPiA0_eq]
  have hMA_Q0 : (MA : H2 a₀) = Q0 (dom0Incl ha₀ dΦ_a) := by
    rw [hQ0_canon WA, hWA_eq]
  have hMS_Q0 : (MS : H2 a₀) = (rS : ℂ) • Q0 (dom0Incl ha₀ dΦ_w) := by
    obtain ⟨c, hc⟩ := hWS_eq
    have hb_ww : ψS_phys φS_phys = 1 := by
      change S₀.psi .weak (S₀.phi .weak : H2Space (refA ν β₀)) = 1
      simpa using S₀.hbiorth .weak .weak
    have hb_aw : ψA_phys φS_phys = 0 := by
      change S₀.psi .amp (S₀.phi .weak : H2Space (refA ν β₀)) = 0
      simpa using S₀.hbiorth .amp .weak
    rw [hQ0_canon WS, hc]
    dsimp only [Q0]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hb_ww, hb_aw]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, add_smul]
    module
  -- Relate `projPhiDotU/V` to `ouRep ha₀ (Q0 (dom0Incl ha₀ dΦ_i))`
  have hproj_Q0 : ∀ (i : ModeIdx) (hi : i ∈ centralModes) (dΦ : dom0Submodule ha₀),
      (dom0Incl ha₀ dΦ : H2 a₀) = (dom0Incl (Φ.PF.coupled β₀ hβ₀).ha (Φ.modes.phiDot i hβ₀) : H2Space (refA ν β₀)) →
      ∀ x : ℝ,
        projPhiDotU Φ.PF β₀ hβ₀ i x = (ouRep ha₀ (Q0 (dom0Incl ha₀ dΦ)).1 |x|).re ∧
        projPhiDotV Φ.PF β₀ hβ₀ i x = (ouRep ha₀ (Q0 (dom0Incl ha₀ dΦ)).2 |x|).re := by
    intro i hi dΦ hdΦ x
    obtain ⟨_, hpt, _, _, _, htoX2⟩ := hpd β₀ hβ₀ hβ_pd i hi
    let W : H2 a₀ := dom0Incl ha₀ dΦ
    have hW_toX2 : toX2 a₀ (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) = W :=
      htoX2.trans hdΦ.symm
    have hpt1 : phiDotU Φ.PF β₀ i x = (ouRep ha₀ W.1 |x|).re := by
      rw [(hpt x).1]
      exact congrArg Complex.re (congrArg (fun u => ouRep ha₀ u |x|) (congrArg Prod.fst hdΦ.symm))
    have hpt2 : phiDotV Φ.PF β₀ i x = (ouRep ha₀ W.2 |x|).re := by
      rw [(hpt x).2]
      exact congrArg Complex.re (congrArg (fun u => ouRep ha₀ u |x|) (congrArg Prod.snd hdΦ.symm))
    have hfdW1 : W.1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ dΦ).2).1⟩
    have hfdW2 : W.2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ dΦ).2).2⟩
    have hfdSw1 : φS_phys.1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (S₀.phi .weak).2).1⟩
    have hfdSw2 : φS_phys.2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (S₀.phi .weak).2).2⟩
    have hfdSa1 : φA_phys.1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (S₀.phi .amp).2).1⟩
    have hfdSa2 : φA_phys.2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (S₀.phi .amp).2).2⟩
    have hpsiS_real : ψS_phys W = ((S₀.psiFn .weak (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) : ℝ) : ℂ) := by
      rw [← hW_toX2]; exact psi_toX2_real S₀ .weak _ _
    have hpsiA_real : ψA_phys W = ((S₀.psiFn .amp (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) : ℝ) : ℂ) := by
      rw [← hW_toX2]; exact psi_toX2_real S₀ .amp _ _
    have hsum_cent : ∀ f : ModeIdx → ℝ, ∑ k ∈ centralModes, f k = f .weak + f .amp := by
      intro f; unfold centralModes; simp
    have hsub1 : ouRep ha₀ (Q0 W).1 |x| =
        ouRep ha₀ W.1 |x| - ψS_phys W * ouRep ha₀ φS_phys.1 |x| - ψA_phys W * ouRep ha₀ φA_phys.1 |x| := by
      have hsmw := smul_mem_formDomain ha₀ (ψS_phys W) hfdSw1
      have hsma := smul_mem_formDomain ha₀ (ψA_phys W) hfdSa1
      have hsub_w := sub_mem_formDomain ha₀ hfdW1 hsmw
      have hsub_a := sub_mem_formDomain ha₀ hsub_w hsma
      dsimp only [Q0]
      rw [Prod.fst_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst,
        ouRep_sub_of_mem ha₀ hsub_w hsma hsub_a (abs_nonneg x),
        ouRep_sub_of_mem ha₀ hfdW1 hsmw hsub_w (abs_nonneg x),
        ouRep_smul_of_mem ha₀ _ hfdSw1 hsmw (abs_nonneg x),
        ouRep_smul_of_mem ha₀ _ hfdSa1 hsma (abs_nonneg x)]
    have hsub2 : ouRep ha₀ (Q0 W).2 |x| =
        ouRep ha₀ W.2 |x| - ψS_phys W * ouRep ha₀ φS_phys.2 |x| - ψA_phys W * ouRep ha₀ φA_phys.2 |x| := by
      have hsmw := smul_mem_formDomain ha₀ (ψS_phys W) hfdSw2
      have hsma := smul_mem_formDomain ha₀ (ψA_phys W) hfdSa2
      have hsub_w := sub_mem_formDomain ha₀ hfdW2 hsmw
      have hsub_a := sub_mem_formDomain ha₀ hsub_w hsma
      dsimp only [Q0]
      rw [Prod.snd_sub, Prod.snd_sub, Prod.smul_snd, Prod.smul_snd,
        ouRep_sub_of_mem ha₀ hsub_w hsma hsub_a (abs_nonneg x),
        ouRep_sub_of_mem ha₀ hfdW2 hsmw hsub_w (abs_nonneg x),
        ouRep_smul_of_mem ha₀ _ hfdSw2 hsmw (abs_nonneg x),
        ouRep_smul_of_mem ha₀ _ hfdSa2 hsma (abs_nonneg x)]
    constructor
    · unfold projPhiDotU
      change phiDotU Φ.PF β₀ i x - ∑ k ∈ centralModes, S₀.psiFn k (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) * S₀.phiU k x = _
      rw [hsum_cent, hpt1, hsub1, hpsiS_real, hpsiA_real,
        Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      change _ - (_ * (ouRep ha₀ φS_phys.1 |x|).re + _ * (ouRep ha₀ φA_phys.1 |x|).re) = _
      ring
    · unfold projPhiDotV
      change phiDotV Φ.PF β₀ i x - ∑ k ∈ centralModes, S₀.psiFn k (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) * S₀.phiV k x = _
      rw [hsum_cent, hpt2, hsub2, hpsiS_real, hpsiA_real,
        Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      change _ - (_ * (ouRep ha₀ φS_phys.2 |x|).re + _ * (ouRep ha₀ φA_phys.2 |x|).re) = _
      ring
  refine ⟨rS, hrS_bds.1, hrS_bds.2, fun x => ?_, fun x => ?_⟩
  · have h := hproj_Q0 .amp (by simp [centralModes]) dΦ_a rfl x
    rw [hMA_Q0]; exact h
  · have h := hproj_Q0 .weak (by simp [centralModes]) dΦ_w rfl x
    have hfdQ1 : (Q0 (dom0Incl ha₀ dΦ_w)).1 ∈ formDomain ha₀ := by
      have h1 : (MS : H2 a₀).1 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp MS.2).1⟩
      have h2 : ((rS : ℂ)⁻¹ • (MS : H2 a₀).1) ∈ formDomain ha₀ :=
        smul_mem_formDomain ha₀ (rS : ℂ)⁻¹ h1
      have h3 : (rS : ℂ)⁻¹ • (MS : H2 a₀).1 = (Q0 (dom0Incl ha₀ dΦ_w)).1 := by
        rw [hMS_Q0, Prod.smul_fst, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hrS_ne)]
      rwa [← h3]
    have hfdQ2 : (Q0 (dom0Incl ha₀ dΦ_w)).2 ∈ formDomain ha₀ := by
      have h1 : (MS : H2 a₀).2 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp MS.2).2⟩
      have h2 : ((rS : ℂ)⁻¹ • (MS : H2 a₀).2) ∈ formDomain ha₀ :=
        smul_mem_formDomain ha₀ (rS : ℂ)⁻¹ h1
      have h3 : (rS : ℂ)⁻¹ • (MS : H2 a₀).2 = (Q0 (dom0Incl ha₀ dΦ_w)).2 := by
        rw [hMS_Q0, Prod.smul_snd, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hrS_ne)]
      rwa [← h3]
    have hMS_ou1 : ouRep ha₀ (MS : H2 a₀).1 |x| =
        (rS : ℂ) * ouRep ha₀ (Q0 (dom0Incl ha₀ dΦ_w)).1 |x| := by
      have h1 := ouRep_smul_of_mem ha₀ (rS : ℂ) hfdQ1 (by
        rw [← Prod.smul_fst, ← hMS_Q0]
        exact mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp MS.2).1⟩) (abs_nonneg x)
      rwa [← Prod.smul_fst, ← hMS_Q0] at h1
    have hMS_ou2 : ouRep ha₀ (MS : H2 a₀).2 |x| =
        (rS : ℂ) * ouRep ha₀ (Q0 (dom0Incl ha₀ dΦ_w)).2 |x| := by
      have h1 := ouRep_smul_of_mem ha₀ (rS : ℂ) hfdQ2 (by
        rw [← Prod.smul_snd, ← hMS_Q0]
        exact mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp MS.2).2⟩) (abs_nonneg x)
      rwa [← Prod.smul_snd, ← hMS_Q0] at h1
    constructor
    · rw [h.1, hMS_ou1, Complex.re_ofReal_mul, inv_mul_cancel_left₀ hrS_ne]
    · rw [h.2, hMS_ou2, Complex.re_ofReal_mul, inv_mul_cancel_left₀ hrS_ne]

end ThermoBlowup.Dyn.Final.S
