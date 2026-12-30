import ThermoBlowup.DynPF6
import ThermoBlowup.DynVIIA5
import ThermoBlowup.Canon5
import ThermoBlowup.Canon6
import ThermoBlowup.Canon6b
import ThermoBlowup.Canon7
import ThermoBlowup.ActualK5

/-!
# Round 11 — Track E0, Part (d.3): `DynVIIA5`, `DynVIIA3`, `DynVI_5` Kernel Discharges & Track R/A Bridges

Using the audited and coordinator-cleared modules `DynPF6`, `DynVIIA5`, `Canon5–7`,
`ActualK4`, and `ActualK5`, this file establishes:

1. **Section 1 (Ambient `X²` Fourier Identification & Sharp `WprepFull` Envelope)**:
   - `splitKernel_fst_eq_actual_of_fourier`: exact pointwise identification
     `(S.splitKernel t (g, 0)).1 = K_X t` on all of `ℝ` whenever `K_X` has angular-frequency
     inverse Fourier multiplier `Actual.WMXArt (iξ) g`.
   - `WprepFull_eq_and_norm_le`: exact operator subtraction identity
     `WprepFull t = UprepFull t - (pK ∘ KprepFull t).smulRight Fa` and pointwise norm bound
     `‖WprepFull t‖ ≤ ‖UprepFull t‖ + ‖KprepFull t‖ * ‖Fa‖`, yielding sharp `1 / (√P * a^q)`
     ambient `X²` moments for `WprepFull` when combined with `DynPF6.canon_norm_Fa_le_sqrtP`.
   - `splitKernel_prep_opnorm_bounds`, `splitKernel_burn_opnorm_bounds`,
     `splitKernel_ord_opnorm_bounds`: simultaneous `augYNorm` and ambient `X²` operator bounds
     for prepared (with `IsPrepFinite`), burning, and ordinary inputs.

2. **Section 2 (Literal Discharge of `DynVIIA5.Need.artificialv4_opnorm_kernel`)**:
   - `canonPF_artificialv4_opnorm_kernel`: **literal discharge of
     `ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel`** on `canonPF` (on `1 < ν⁻¹ < 1 + ε_all`).

3. **Section 3 (Repaired `DynVIIA3.Need.artificialv4_fullkernel` & `DynVI_5.Need.allpairv4_kernel`)**:
   - `canonPF_artificialv4_fullkernel_VIIA3_of_isPrepFinite`: proves `DynVIIA3.Need.artificialv4_fullkernel`
     with the missing `IsPrepFinite P C.Jsp C.Kout gu gv` hypothesis added to the prepared branch
     (the burning branch is 100% unconditional for all `h : HSpace a`), for ALL `q : ℕ` with both
     `fY` (`1 / (P a^q)`) and sharp ambient `fX` (`1 / (√P a^q)`).
   - `canonPF_allpairv4_kernel_VI5_of_isPrepFinite`: proves `DynVI_5.Need.allpairv4_kernel` with ONLY
     `IsPrepFinite Ps C.Jsp C.Kout gu gv` added to the prepared clause; all other clauses (burning via
     `KburnFull + WburnFull`, ordinary via `KordFull + KWFull`, `pairFormDomain`, all `q`-moments,
     and joint `(Gu, Gv)` measurability of both `augYNorm` and `‖(·).1‖`) are literally identical.

4. **Section 4 (Canonical `canonPF'` Bridges for Track R `Canon5–7` and Track A `ActualK5`)**:
   - `canonPF'_pinmodesv4_sigma`, `canonPF'_centralenvv4_prepared`, `canonPF'_mixedreactv4`,
     `canonPF'_driftsourcev4_fuel`, `canonPF'_artificialv4_impulse`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real Complex Metric
open scoped Real NNReal ENNReal

namespace ThermoBlowup.Dyn.PF

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### Section 1: Ambient `X²` Fourier Identification & Sharp `WprepFull` Operator Bound -/

section AmbientFourierHelpers

private lemma prepFnNorm_nonneg {a P H J Kc : ℝ} (hP : 0 ≤ P) (hxc : 0 < cutPoint Kc P)
    (gu gv : ℝ → ℝ) : 0 ≤ prepFnNorm a P H J Kc gu gv := by
  unfold prepFnNorm prepNorm
  have h1 : 0 ≤ √P * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ sSup ((fun x : ℝ => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun y ⟨x, _, hx⟩ => by rw [← hx]; positivity
  have h3 : 0 ≤ P ^ H * sSup ((fun x : ℝ => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (Kc * Real.log P - innerC0) / P)) := by
    refine mul_nonneg (Real.rpow_nonneg hP H) (Real.sSup_nonneg fun y ⟨x, hx, hxy⟩ => ?_)
    rw [← hxy]
    have hx0 : 0 ≤ 1 + x := by
      have : 1 + (Kc * Real.log P - innerC0) / P ≤ x := mem_Ici.mp hx
      unfold cutPoint at hxc
      linarith only [hxc, this]
    exact mul_nonneg (Real.rpow_nonneg hx0 _) (abs_nonneg _)
  exact add_nonneg (add_nonneg h1 h2) h3

/-- Exact pointwise identification `(S.splitKernel t (g, 0)).1 = K_X t` on ALL of `ℝ` whenever
`K_X : ℝ → Actual.X2Space (refA ν β)` is the canonical continuous-off-zero inverse Fourier kernel
of `ξ ↦ Actual.WMXArt canonK canonK' ν β M wPin (refP ν β) (i ξ) g`. -/
lemma splitKernel_fst_eq_actual_of_fourier {ν β M : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hFa_ell : S.ellCLM (refColAt ν β (refA ν β)) = 1)
    (hRart_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g)
    (hUobs_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β M z g =
          Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU)
    (hpinY0_eq : ∀ {U : H2Space (refA ν β)} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β M wPin
        (Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U)
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    {g : H2Space (refA ν β)} {K_X : ℝ → Actual.X2Space (refA ν β)}
    (hF_ifc : Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (g, 0))
      (fun t : ℝ => S.splitKernel t (g, 0)))
    (hKX_ifc : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β M wPin (refP ν β) ((ξ : ℂ) * I) g) K_X) :
    ∀ t : ℝ, (S.splitKernel t (g, 0)).1 = K_X t := by
  let a := refA ν β
  let P := refP ν β
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hF1 : Actual.IsInvFourierCont (fun ξ : ℝ => (S.resB ((ξ : ℂ) * I) (g, 0)).1)
      (fun t : ℝ => (S.splitKernel t (g, 0)).1) :=
    Actual.isInvFourierCont_comp_clm (ContinuousLinearMap.fst ℂ (H2Space a) ℂ) hF_ifc
  have hM_eq : (fun ξ : ℝ => (S.resB ((ξ : ℂ) * I) (g, 0)).1) =
      fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g := by
    funext ξ
    let z : ℂ := (ξ : ℂ) * I
    let Wz : H2Space a := (S.resB z (g, 0)).1
    let kz : ℂ := (S.resB z (g, 0)).2
    have hza : (ξ : ℂ) * I ≠ -(a : ℂ) := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith only [this, ha0]
    have hzP : z + (P : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith only [this, hP0]
    have hRA_eq : Wz + kz • refColAt ν β a = S.artResCLM z g :=
      ThermoBlowup.Dyn.VIIB.projR_resB_eq_artResCLM S (himagL ξ) (himagB ξ) hza g
    have hform := ThermoBlowup.Dyn.VIIA.fiveMode_resB_formula S hFa_ell (himagB ξ) hzP g
    obtain ⟨hRA_dom, hUobs_z⟩ := hUobs_eq ξ g
    have hpin_RA : Actual.pinMArt canonK canonK' ν β M wPin z g = S.ellCLM (S.artResCLM z g) := by
      change Actual.pinY0 canonK canonK' ν β M wPin (Actual.UobsArt canonK canonK' ν β M z g) = _
      rw [hUobs_z]; exact hpinY0_eq hRA_dom
    have hpinX_RA : R10.pinX D.ha wPin P (profW' ν β) (S.artResCLM z g) = S.ellCLM (S.artResCLM z g) :=
      R10.pinX_eq_pinCLM hP0 S.hwPin.1.continuous S.hwPin.2.1 hRA_dom.2
    have hkz_eq : Actual.kMArt canonK canonK' ν β M wPin P z g = kz := by
      have h1 := congrArg Prod.snd hform
      dsimp only at h1
      rw [hRA_eq] at h1
      unfold R10.filterK at h1
      rw [hpinX_RA] at h1
      change ((P : ℂ) / (z + (P : ℂ))) * Actual.pinMArt canonK canonK' ν β M wPin z g = kz
      rw [hpin_RA]; exact h1.symm
    have hWz_sub : Wz = S.artResCLM z g - kz • refColAt ν β a := by rw [← hRA_eq]; abel
    have hFa_eq : Actual.Fa canonK canonK' ν β = refColAt ν β a := (refColAt_eq_canonFa ν β).symm
    change Wz = Actual.Rart canonK canonK' ν β z g -
      Actual.kMArt canonK canonK' ν β M wPin P z g • Actual.Fa canonK canonK' ν β
    rw [hRart_eq ξ g, hkz_eq, hFa_eq, hWz_sub]; rfl
  rw [hM_eq] at hF1
  exact congrFun (Actual.isInvFourierCont_unique hF1 hKX_ifc)

set_option maxHeartbeats 600000 in
/-- Exact operator-level subtraction identity for the full artificial ambient filtered prepared
kernel `WprepFull`: `WprepFull t = UprepFull t - (pK ∘ KprepFull t).smulRight Fa` everywhere on `ℝ`,
together with the sharp pointwise operator norm bound `‖WprepFull t‖ ≤ ‖UprepFull t‖ + ‖KprepFull t‖ * ‖Fa‖`. -/
lemma WprepFull_eq_and_norm_le {ν β M H J Kg : ℝ} {wPin : ℝ → ℝ}
    (hUprep_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MrawPrepArt canonK canonK' ν β H J Kg ((η : ℂ) * I))
      (Actual.UprepFull canonK canonK' ν β H J Kg))
    (hKprep_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MprepArt canonK canonK' ν β M H J Kg wPin (refP ν β) ((η : ℂ) * I))
      (Actual.KprepFull canonK canonK' ν β M H J Kg wPin (refP ν β)))
    (hWprep_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MfiltPrepXArt canonK canonK' ν β M H J Kg wPin (refP ν β) ((η : ℂ) * I))
      (Actual.WprepFull canonK canonK' ν β M H J Kg wPin (refP ν β))) :
    let a := refA ν β
    let P := refP ν β
    let pK : Actual.YSpace a P M →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
    (∀ t : ℝ,
      Actual.WprepFull canonK canonK' ν β M H J Kg wPin P t =
        Actual.UprepFull canonK canonK' ν β H J Kg t -
          (pK.comp (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t)).smulRight
            (Actual.Fa canonK canonK' ν β)) ∧
    (∀ t : ℝ,
      ‖Actual.WprepFull canonK canonK' ν β M H J Kg wPin P t‖ ≤
        ‖Actual.UprepFull canonK canonK' ν β H J Kg t‖ +
          ‖Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t‖ *
            ‖Actual.Fa canonK canonK' ν β‖) := by
  intro a P pK
  have hcomp : Actual.IsInvFourierCont
      (fun η : ℝ => pK.comp (Actual.MprepArt canonK canonK' ν β M H J Kg wPin P ((η : ℂ) * I)))
      (fun t : ℝ => pK.comp (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t)) :=
    Actual.isInvFourierCont_comp_clm
      (ContinuousLinearMap.compL ℂ (Actual.GSpace a P H J Kg) (Actual.YSpace a P M) ℂ pK)
      hKprep_ifc
  have hsmul := Actual.isInvFourierCont_smulRight (Actual.Fa canonK canonK' ν β) hcomp
  have hsub := Actual.isInvFourierCont_sub hUprep_ifc hsmul
  have hMeq : (fun η : ℝ =>
        Actual.MrawPrepArt canonK canonK' ν β H J Kg ((η : ℂ) * I) -
          (pK.comp (Actual.MprepArt canonK canonK' ν β M H J Kg wPin P ((η : ℂ) * I))).smulRight
            (Actual.Fa canonK canonK' ν β)) =
      fun η : ℝ => Actual.MfiltPrepXArt canonK canonK' ν β M H J Kg wPin P ((η : ℂ) * I) := by
    funext η; apply ContinuousLinearMap.ext; intro v; rfl
  rw [hMeq] at hsub
  have hW_eq := congrFun (Actual.isInvFourierCont_unique hWprep_ifc hsub)
  refine ⟨hW_eq, fun t => ?_⟩
  have hpK_le1 : ‖pK‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hsmul_le : ‖(pK.comp (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t)).smulRight
        (Actual.Fa canonK canonK' ν β)‖ ≤
      ‖Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t‖ * ‖Actual.Fa canonK canonK' ν β‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖pK (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t v) •
        Actual.Fa canonK canonK' ν β‖ ≤ _
    rw [norm_smul]
    have h1 : ‖pK (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t v)‖ ≤
        ‖Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t‖ * ‖v‖ :=
      (pK.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hpK_le1 (norm_nonneg _)).trans
        (by rw [one_mul]; exact (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t).le_opNorm v))
    calc ‖pK (Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t v)‖ *
            ‖Actual.Fa canonK canonK' ν β‖
        ≤ (‖Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t‖ * ‖v‖) *
            ‖Actual.Fa canonK canonK' ν β‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖Actual.KprepFull canonK canonK' ν β M H J Kg wPin P t‖ *
            ‖Actual.Fa canonK canonK' ν β‖ * ‖v‖ := by ring
  rw [hW_eq t]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hsmul_le)

/-- Simultaneous pointwise `augYNorm` (`KprepFull`) and ambient `X²` (`WprepFull`) bounds for
`S.splitKernel t (g, 0)` on ANY prepared input `(g, gu, gv)` satisfying `IsPrepFinite`. -/
lemma splitKernel_prep_opnorm_bounds {ν β : ℝ} {wPin : ℝ → ℝ} (C : CutsData)
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP1 : 1 < refP ν β) (hci : innerC0 < refP ν β + C.M * Real.log (refP ν β))
    (hxc_pos : 0 < cutPoint C.Kout (refP ν β)) (hxc_le2 : cutPoint C.Kout (refP ν β) ≤ 2)
    (h5J : 5 ^ C.Jsp ≤ (refP ν β) ^ C.H)
    (hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E)
    (hFa_ell : S.ellCLM (refColAt ν β (refA ν β)) = 1)
    (hRart_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g)
    (hUobs_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β C.M z g =
          Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU)
    (hpinY0_eq : ∀ {U : H2Space (refA ν β)} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β C.M wPin
        (Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U)
    (hFaY0_eq : Actual.FaY0 canonK canonK' ν β C.M =
      Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (refColAt ν β (refA ν β))
        (R10.pairFormDomain.of_ouDomain S.hFa_dom))
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    (hfourier : ∀ g : H2Space (refA ν β),
      Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (g, 0))
        (fun t : ℝ => S.splitKernel t (g, 0)))
    (hKprep_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MprepArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin (refP ν β) ((η : ℂ) * I))
      (Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin (refP ν β)))
    (hWprep_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MfiltPrepXArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin (refP ν β) ((η : ℂ) * I))
      (Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin (refP ν β)))
    (t : ℝ) (g : H2Space (refA ν β)) (gu gv : ℝ → ℝ)
    (hfin : IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv)
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gu x : ℂ)))
    (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gv x : ℂ))) :
    let a := refA ν β
    let P := refP ν β
    let C_mol : ℝ := 2 + 2 ^ C.Jsp
    let ng : ℝ := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    S.augYNorm C.M (S.splitKernel t (g, 0)) ≤
      4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng ∧
    ‖(S.splitKernel t (g, 0)).1‖ ≤
      C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
  intro a P C_mol ng
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  have hng_nn : 0 ≤ ng := prepFnNorm_nonneg hP0.le hxc_pos gu gv
  by_cases ht : t = 0
  · subst ht
    have h0 : S.splitKernel 0 (g, 0) = 0 := by simp [FiveModeData.splitKernel]
    have haug0 : S.augYNorm C.M (0 : AugSpace a) = 0 := by
      have h0dom : R10.pairFormDomain D.ha (0 : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
      have hy00 : R10.y0Norm D.ha D.prof P C.M (0 : H2Space a) = 0 := by
        have h := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := D.prof) (hP0 := hP0) h0dom
        have hto0 : Actual.toY0 (M := C.M) D.ha D.prof hP0 (0 : H2Space a) h0dom = 0 := by
          simpa using Actual.toY0_smul (M := C.M) (Pr := D.prof) (hP0 := hP0) (0 : ℂ) h0dom
        rw [hto0, norm_zero, mul_zero] at h
        exact le_antisymm h (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) (0 : H2Space a))
      change R10.y0Norm D.ha D.prof P C.M (0 : H2Space a) + ‖(0 : ℂ)‖ +
        ‖(P : ℂ) * S.ellCLM (0 : H2Space a)‖ = 0
      rw [hy00, map_zero, mul_zero, norm_zero]; ring
    rw [h0, haug0, Prod.fst_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · -- Nonzero `t ≠ 0`: approximate `g` in `H2Space a` by `R10.PreparedLow` sources `gseq n`!
    obtain ⟨gseq, hg_lim, hg_prep⟩ := prepared_approx_of_isPrepFinite ha0 hP1.le hJsp_nn
      hxc_pos hxc_le2 h5J hgu_ae hgv_ae hfin
    have hbounds_n : ∀ n : ℕ,
        S.augYNorm C.M (S.splitKernel t (gseq n, 0)) ≤
          4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng ∧
        ‖(S.splitKernel t (gseq n, 0)).1‖ ≤
          C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
      intro n
      obtain ⟨vn, hvn_emb, hvn_norm⟩ :=
        BurnRows.ofPreparedLow hP0 (mul_nonneg hCmol_pos.le hng_nn) (hg_prep n)
      have hKY_n : Actual.IsInvFourierCont
          (fun ξ : ℝ => Actual.MprepArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn)
          (fun τ : ℝ => Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ vn) :=
        Actual.isInvFourierCont_comp_clm
          (ContinuousLinearMap.apply ℂ (Actual.YSpace a P C.M) vn) hKprep_ifc
      have hMY_eq : (fun ξ : ℝ =>
            Actual.MprepArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn) =
          fun ξ : ℝ => Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) (gseq n) := by
        funext ξ
        change Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)
            (Actual.embG canonK canonK' ν β C.H C.Jsp C.Kout vn) = _
        exact congrArg (Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)) hvn_emb
      rw [hMY_eq] at hKY_n
      have hstepY := splitKernel_obs_eq_actual_of_fourier S hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hUobs_eq hpinY0_eq hFaY0_eq himagB himagL (hfourier (gseq n)) hKY_n t ht
      have hY_n : S.augYNorm C.M (S.splitKernel t (gseq n, 0)) ≤
          4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
        have hop : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖ ≤
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng) :=
          ((Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t).le_opNorm vn).trans
            (mul_le_mul_of_nonneg_left hvn_norm (norm_nonneg _))
        calc S.augYNorm C.M (S.splitKernel t (gseq n, 0))
            ≤ 4 * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖ := hstepY
          _ ≤ 4 * (‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng)) :=
              mul_le_mul_of_nonneg_left hop (by norm_num)
          _ = 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by ring
      have hKX_n : Actual.IsInvFourierCont
          (fun ξ : ℝ => Actual.MfiltPrepXArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn)
          (fun τ : ℝ => Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ vn) :=
        Actual.isInvFourierCont_comp_clm
          (ContinuousLinearMap.apply ℂ (Actual.X2Space a) vn) hWprep_ifc
      have hMX_eq : (fun ξ : ℝ =>
            Actual.MfiltPrepXArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn) =
          fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) (gseq n) := by
        funext ξ
        change Actual.WMXArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)
            (Actual.embG canonK canonK' ν β C.H C.Jsp C.Kout vn) = _
        exact congrArg (Actual.WMXArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)) hvn_emb
      rw [hMX_eq] at hKX_n
      have hstepX := splitKernel_fst_eq_actual_of_fourier S hFa_ell hRart_eq hUobs_eq hpinY0_eq
        himagB himagL (hfourier (gseq n)) hKX_n t
      have hX_n : ‖(S.splitKernel t (gseq n, 0)).1‖ ≤
          C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
        have hnw : ‖(S.splitKernel t (gseq n, 0)).1‖ =
            ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖ :=
          congrArg norm hstepX
        have hop : ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖ ≤
            ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng) :=
          ((Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t).le_opNorm vn).trans
            (mul_le_mul_of_nonneg_left hvn_norm (norm_nonneg _))
        rw [hnw]
        calc ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖
            ≤ ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng) := hop
          _ = C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by ring
      exact ⟨hY_n, hX_n⟩
    -- Continuity of `x ↦ S.splitKernel t (x, 0)` on `H2Space a`
    have hsplit_cont : Continuous (fun x : H2Space a => S.splitKernel t (x, 0)) := by
      unfold FiveModeData.splitKernel
      by_cases hpos : 0 < t
      · simp only [hpos, ↓reduceIte]
        exact ((S.augSemigroup t).comp S.projStable).continuous.comp (continuous_id.prodMk continuous_const)
      · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
        simp only [hpos, hneg, ↓reduceIte]
        have hterm : ∀ j : ModeIdx, Continuous (fun x : H2Space a =>
            ((Real.exp (S.eig j * t) : ℝ) : ℂ) • (S.PsiAug j (x, 0) • S.PhiAug j)) := fun j =>
          (continuous_const (y := ((Real.exp (S.eig j * t) : ℝ) : ℂ))).smul
            (((S.PsiAug j).continuous.comp
              (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))).smul
              (continuous_const (y := S.PhiAug j)))
        have hsum_eq : (fun x : H2Space a => -(∑ j ∈ unstableModes,
              ((Real.exp (S.eig j * t) : ℝ) : ℂ) • (S.PsiAug j (x, 0) • S.PhiAug j))) =
            fun x : H2Space a =>
              -(((Real.exp (S.eig .frame1 * t) : ℝ) : ℂ) • (S.PsiAug .frame1 (x, 0) • S.PhiAug .frame1) +
                (((Real.exp (S.eig .frame2 * t) : ℝ) : ℂ) • (S.PsiAug .frame2 (x, 0) • S.PhiAug .frame2) +
                ((Real.exp (S.eig .fast * t) : ℝ) : ℂ) • (S.PsiAug .fast (x, 0) • S.PhiAug .fast))) := by
          funext x
          have h1 : unstableModes = ({.frame1, .frame2, .fast} : Finset ModeIdx) := rfl
          rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hsum_eq]
        exact ((hterm .frame1).add ((hterm .frame2).add (hterm .fast))).neg
    have hlim_out : Tendsto (fun n => S.splitKernel t (gseq n, 0)) atTop (𝓝 (S.splitKernel t (g, 0))) :=
      hsplit_cont.continuousAt.tendsto.comp hg_lim
    constructor
    · -- Pass `n → ∞` for `augYNorm` via `y0Norm_le_of_tendsto`
      have hlim_k : Tendsto (fun n => ‖(S.splitKernel t (gseq n, 0)).2‖) atTop
          (𝓝 ‖(S.splitKernel t (g, 0)).2‖) :=
        (continuous_snd.continuousAt.tendsto.comp hlim_out).norm
      have hlim_v : Tendsto (fun n => ‖(P : ℂ) * S.ellCLM (S.splitKernel t (gseq n, 0)).1‖) atTop
          (𝓝 ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) :=
        ((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).continuousAt.tendsto.comp hlim_out).norm
      set B_tot : ℝ := 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlim_kv : Tendsto (fun n => ‖(S.splitKernel t (gseq n, 0)).2‖ +
            ‖(P : ℂ) * S.ellCLM (S.splitKernel t (gseq n, 0)).1‖) atTop
          (𝓝 (‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖)) :=
        hlim_k.add hlim_v
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_kv) ε hε)
      have hy0_le : R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 ≤
          B_tot - (‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) + ε := by
        refine y0Norm_le_of_tendsto ha0 hP1 C.hM_pos hci
          ((continuous_fst.continuousAt.tendsto.comp hlim_out).comp (tendsto_add_atTop_nat N₀))
          (fun m => R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S ht (gseq (m + N₀))))
          (R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S ht g))
          (fun m => ?_)
        have hbn := (hbounds_n (m + N₀)).1
        change R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (gseq (m + N₀), 0)).1 +
          ‖(S.splitKernel t (gseq (m + N₀), 0)).2‖ +
          ‖(P : ℂ) * S.ellCLM (S.splitKernel t (gseq (m + N₀), 0)).1‖ ≤ B_tot at hbn
        have hcl := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
        rw [Real.dist_eq] at hcl
        dsimp only [Function.comp_apply]
        linarith only [hbn, (abs_lt.mp hcl).1]
      change R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
        ‖(S.splitKernel t (g, 0)).2‖ +
        ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖ ≤ B_tot + ε
      linarith only [hy0_le]
    · -- Pass `n → ∞` for `‖(·).1‖` directly by norm continuity!
      have hlim_X : Tendsto (fun n => ‖(S.splitKernel t (gseq n, 0)).1‖) atTop
          (𝓝 ‖(S.splitKernel t (g, 0)).1‖) :=
        (continuous_fst.continuousAt.tendsto.comp hlim_out).norm
      exact le_of_tendsto hlim_X (Eventually.of_forall fun n => (hbounds_n n).2)

/-- Helper: downgrade exponential decay rate `σ ≤ c` inside an integrable weighted moment. -/
lemma integrable_exp_mono_rate {a σ c : ℝ} (ha0 : 0 < a) (hσc : σ ≤ c) (q : ℕ) {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t)
    (h_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * f t) volume) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * f t) volume ∧
    (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * f t) ≤
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * f t := by
  have hrew : (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * f t) =
      fun t : ℝ => Real.exp ((σ - c) * a * |t|) *
        (|t| ^ q * Real.exp (c * a * |t|) * f t) := by
    funext t
    have he : Real.exp ((σ - c) * a * |t|) * Real.exp (c * a * |t|) = Real.exp (σ * a * |t|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |t| ^ q * Real.exp (σ * a * |t|) * f t
        = |t| ^ q * (Real.exp ((σ - c) * a * |t|) * Real.exp (c * a * |t|)) * f t := by rw [he]
      _ = Real.exp ((σ - c) * a * |t|) * (|t| ^ q * Real.exp (c * a * |t|) * f t) := by ring
  have haesm : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * f t) volume := by
    rw [hrew]
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul h_int.aestronglyMeasurable
  have hpt : ∀ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * f t ≤
      |t| ^ q * Real.exp (c * a * |t|) * f t := fun t => by
    have hexp : Real.exp (σ * a * |t|) ≤ Real.exp (c * a * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσc ha0.le) (abs_nonneg t))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg t) q)) (hf_nn t)
  have hint_σ : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * f t) volume := by
    refine h_int.mono' haesm (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le) (hf_nn t))]
    exact hpt t
  exact ⟨hint_σ, integral_mono hint_σ h_int hpt⟩

/-- Simultaneous pointwise `augYNorm` (`KburnFull`) and ambient `X²` (`WburnFull`) operator bounds
for `S.splitKernel t (src, 0)` on any burning source `src = Actual.burnOp ... h`. -/
lemma splitKernel_burn_opnorm_bounds {ν β M : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP1 : 1 < refP ν β) (hM0 : 0 < M) (hci : innerC0 < refP ν β + M * Real.log (refP ν β))
    (hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E)
    (hFa_ell : S.ellCLM (refColAt ν β (refA ν β)) = 1)
    (hRart_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g)
    (hUobs_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β M z g =
          Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU)
    (hpinY0_eq : ∀ {U : H2Space (refA ν β)} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β M wPin
        (Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U)
    (hFaY0_eq : Actual.FaY0 canonK canonK' ν β M =
      Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (refColAt ν β (refA ν β))
        (R10.pairFormDomain.of_ouDomain S.hFa_dom))
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    (hKburn_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MburnArt canonK canonK' ν β M wPin (refP ν β) ((η : ℂ) * I))
      (Actual.KburnFull canonK canonK' ν β M wPin (refP ν β)))
    (hWburn_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MfiltBurnXArt canonK canonK' ν β M wPin (refP ν β) ((η : ℂ) * I))
      (Actual.WburnFull canonK canonK' ν β M wPin (refP ν β)))
    {src : H2Space (refA ν β)} {h : HSpace (refA ν β)}
    (hsrc_act : src = Actual.burnOp canonK canonK' ν β h)
    (hF_src : Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (src, 0))
      (fun t : ℝ => S.splitKernel t (src, 0)))
    (t : ℝ) :
    S.augYNorm M (S.splitKernel t (src, 0)) ≤
      4 * ‖Actual.KburnFull canonK canonK' ν β M wPin (refP ν β) t‖ * ‖h‖ ∧
    ‖(S.splitKernel t (src, 0)).1‖ ≤
      ‖Actual.WburnFull canonK canonK' ν β M wPin (refP ν β) t‖ * ‖h‖ := by
  let a := refA ν β
  let P := refP ν β
  have hP0 : 0 < P := S.hP_pos
  have hKY_b : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src)
      (fun τ : ℝ => Actual.KburnFull canonK canonK' ν β M wPin P τ h) := by
    have h1 : Actual.IsInvFourierCont
        (fun ξ : ℝ => Actual.MburnArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) h)
        (fun τ : ℝ => Actual.KburnFull canonK canonK' ν β M wPin P τ h) :=
      Actual.isInvFourierCont_comp_clm
        (ContinuousLinearMap.apply ℂ (Actual.YSpace a P M) h) hKburn_ifc
    have hMeq : (fun ξ : ℝ => Actual.MburnArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) h) =
        fun ξ : ℝ => Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src := by
      funext ξ
      change Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I)
          (Actual.burnOp canonK canonK' ν β h) = _
      rw [← hsrc_act]
    rwa [hMeq] at h1
  have hKX_b : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src)
      (fun τ : ℝ => Actual.WburnFull canonK canonK' ν β M wPin P τ h) := by
    have h1 : Actual.IsInvFourierCont
        (fun ξ : ℝ => Actual.MfiltBurnXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) h)
        (fun τ : ℝ => Actual.WburnFull canonK canonK' ν β M wPin P τ h) :=
      Actual.isInvFourierCont_comp_clm
        (ContinuousLinearMap.apply ℂ (Actual.X2Space a) h) hWburn_ifc
    have hMeq : (fun ξ : ℝ => Actual.MfiltBurnXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) h) =
        fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src := by
      funext ξ
      change Actual.WMXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I)
          (Actual.burnOp canonK canonK' ν β h) = _
      rw [← hsrc_act]
    rwa [hMeq] at h1
  constructor
  · by_cases ht : t = 0
    · subst ht
      have h0 : S.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      have h0dom : R10.pairFormDomain D.ha (0 : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
      have hy00 : R10.y0Norm D.ha D.prof P M (0 : H2Space a) = 0 := by
        have h' := Actual.y0Norm_le_two_mul_norm_toY0 (M := M) (Pr := D.prof) (hP0 := hP0) h0dom
        have hto0 : Actual.toY0 (M := M) D.ha D.prof hP0 (0 : H2Space a) h0dom = 0 := by
          simpa using Actual.toY0_smul (M := M) (Pr := D.prof) (hP0 := hP0) (0 : ℂ) h0dom
        rw [hto0, norm_zero, mul_zero] at h'
        exact le_antisymm h' (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := M) (0 : H2Space a))
      rw [h0]
      change R10.y0Norm D.ha D.prof P M (0 : H2Space a) + ‖(0 : ℂ)‖ +
        ‖(P : ℂ) * S.ellCLM (0 : H2Space a)‖ ≤ _
      rw [hy00, map_zero, mul_zero, norm_zero]; simp only [add_zero]; positivity
    · have hstep := splitKernel_obs_eq_actual_of_fourier S hν1 hν2 hP1 hM0 hci hE_eq
        hFa_ell hUobs_eq hpinY0_eq hFaY0_eq himagB himagL hF_src hKY_b t ht
      have hop := (Actual.KburnFull canonK canonK' ν β M wPin P t).le_opNorm h
      calc S.augYNorm M (S.splitKernel t (src, 0))
          ≤ 4 * ‖Actual.KburnFull canonK canonK' ν β M wPin P t h‖ := hstep
        _ ≤ 4 * (‖Actual.KburnFull canonK canonK' ν β M wPin P t‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left hop (by norm_num)
        _ = 4 * ‖Actual.KburnFull canonK canonK' ν β M wPin P t‖ * ‖h‖ := by ring
  · have hstep := splitKernel_fst_eq_actual_of_fourier S hFa_ell hRart_eq hUobs_eq hpinY0_eq
      himagB himagL hF_src hKX_b t
    rw [congrArg norm hstep]
    exact (Actual.WburnFull canonK canonK' ν β M wPin P t).le_opNorm h

/-- Simultaneous pointwise `augYNorm` and ambient `X²` operator bounds for
`S.splitKernel t (src, 0)` on ANY ordinary source `src : H2Space (refA ν β)` and ANY continuous
inverse-Fourier kernels `(KordF, KWF)` of `(Actual.MordArt, Actual.WMXArt)`. -/
lemma splitKernel_ord_opnorm_bounds {ν β M : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP1 : 1 < refP ν β) (hM0 : 0 < M) (hci : innerC0 < refP ν β + M * Real.log (refP ν β))
    (hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E)
    (hFa_ell : S.ellCLM (refColAt ν β (refA ν β)) = 1)
    (hRart_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g)
    (hUobs_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β M z g =
          Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU)
    (hpinY0_eq : ∀ {U : H2Space (refA ν β)} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β M wPin
        (Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U)
    (hFaY0_eq : Actual.FaY0 canonK canonK' ν β M =
      Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (refColAt ν β (refA ν β))
        (R10.pairFormDomain.of_ouDomain S.hFa_dom))
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    {KordF : ℝ → Actual.X2Space (Actual.famA canonK canonK' ν β) →L[ℂ]
      Actual.YSpace (Actual.famA canonK canonK' ν β) (Actual.famP canonK canonK' ν β) M}
    {KWF : ℝ → Actual.X2Space (Actual.famA canonK canonK' ν β) →L[ℂ]
      Actual.X2Space (Actual.famA canonK canonK' ν β)}
    (hKord_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.MordArt canonK canonK' ν β M wPin (refP ν β) ((η : ℂ) * I)) KordF)
    (hKW_ifc : Actual.IsInvFourierCont
      (fun η : ℝ => Actual.WMXArt canonK canonK' ν β M wPin (refP ν β) ((η : ℂ) * I)) KWF)
    (src : H2Space (refA ν β))
    (hF_src : Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (src, 0))
      (fun t : ℝ => S.splitKernel t (src, 0)))
    (t : ℝ) :
    S.augYNorm M (S.splitKernel t (src, 0)) ≤ 4 * ‖KordF t‖ * ‖src‖ ∧
    ‖(S.splitKernel t (src, 0)).1‖ ≤ ‖KWF t‖ * ‖src‖ := by
  let a := refA ν β
  let P := refP ν β
  have hP0 : 0 < P := S.hP_pos
  have hKY_o : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src)
      (fun τ : ℝ => KordF τ src) :=
    Actual.isInvFourierCont_comp_clm
      (ContinuousLinearMap.apply ℂ (Actual.YSpace (Actual.famA canonK canonK' ν β)
        (Actual.famP canonK canonK' ν β) M) (src : Actual.X2Space (Actual.famA canonK canonK' ν β)))
      hKord_ifc
  have hKX_o : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.WMXArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) src)
      (fun τ : ℝ => KWF τ src) :=
    Actual.isInvFourierCont_comp_clm
      (ContinuousLinearMap.apply ℂ (Actual.X2Space (Actual.famA canonK canonK' ν β))
        (src : Actual.X2Space (Actual.famA canonK canonK' ν β)))
      hKW_ifc
  constructor
  · by_cases ht : t = 0
    · subst ht
      have h0 : S.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      have h0dom : R10.pairFormDomain D.ha (0 : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
      have hy00 : R10.y0Norm D.ha D.prof P M (0 : H2Space a) = 0 := by
        have h' := Actual.y0Norm_le_two_mul_norm_toY0 (M := M) (Pr := D.prof) (hP0 := hP0) h0dom
        have hto0 : Actual.toY0 (M := M) D.ha D.prof hP0 (0 : H2Space a) h0dom = 0 := by
          simpa using Actual.toY0_smul (M := M) (Pr := D.prof) (hP0 := hP0) (0 : ℂ) h0dom
        rw [hto0, norm_zero, mul_zero] at h'
        exact le_antisymm h' (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := M) (0 : H2Space a))
      rw [h0]
      change R10.y0Norm D.ha D.prof P M (0 : H2Space a) + ‖(0 : ℂ)‖ +
        ‖(P : ℂ) * S.ellCLM (0 : H2Space a)‖ ≤ _
      rw [hy00, map_zero, mul_zero, norm_zero]; simp only [add_zero]; positivity
    · have hstep := splitKernel_obs_eq_actual_of_fourier S hν1 hν2 hP1 hM0 hci hE_eq
        hFa_ell hUobs_eq hpinY0_eq hFaY0_eq himagB himagL hF_src hKY_o t ht
      have hop := (KordF t).le_opNorm src
      calc S.augYNorm M (S.splitKernel t (src, 0))
          ≤ 4 * ‖KordF t src‖ := hstep
        _ ≤ 4 * (‖KordF t‖ * ‖src‖) := mul_le_mul_of_nonneg_left hop (by norm_num)
        _ = 4 * ‖KordF t‖ * ‖src‖ := by ring
  · have hstep := splitKernel_fst_eq_actual_of_fourier S hFa_ell hRart_eq hUobs_eq hpinY0_eq
      himagB himagL hF_src hKX_o t
    rw [congrArg norm hstep]
    exact (KWF t).le_opNorm src

end AmbientFourierHelpers

/-! ### Section 2: Literal Discharge of `DynVIIA5.Need.artificialv4_opnorm_kernel` -/

section DynVIIA5Discharge

set_option maxHeartbeats 2000000 in
/-- **LITERAL discharge of `ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel`** on `canonPF`
(on the window `1 < ν⁻¹ < 1 + ε_all`), combining `ActualK2.artificialv4_fullkernel_actual`
(`KprepFull`), `ActualK4.ambientkernelv4_theorem_actual` (`UprepFull`, `WprepFull`),
`DynPF6.canon_norm_Fa_le_sqrtP` (`‖Actual.Fa‖ ≤ N_Fa(a) * √P`), and `splitKernel_prep_opnorm_bounds`. -/
theorem canonPF_artificialv4_opnorm_kernel {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) C := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨ε_act, hε_act, hact_all⟩ :=
    Actual.artificialv4_fullkernel_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_amb, hε_amb, hamb_all⟩ :=
    Actual.ambientkernelv4_theorem_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨N_Fa, β_Fa, _, hFa_bd⟩ := canon_norm_Fa_le_sqrtP
  let ε_all : ℝ := min (min ε_act ε_amb) canonEpsStar
  have hε_pos : 0 < ε_all := lt_min (lt_min hε_act hε_amb) canonEpsStar_pos
  have hε_le : ε_all ≤ canonEpsStar := min_le_right _ _
  refine ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  have hL2a : ν⁻¹ < 1 + ε_act := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_left _ _)))
  have hL2m : ν⁻¹ < 1 + ε_amb := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_right _ _)))
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨hν1, hν2, _, c_a, _, C_mom_a, D_N_a, β_act, hc_a, _, _, _, hCm_a, hact_fam⟩ :=
    hact_all hL1 hL2a
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    hamb_all hL1 hL2m
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let σ : ℝ := min c_a c_m
  have hσ_pos : 0 < σ := lt_min hc_a hc_m
  have hσ_le_ca : σ ≤ c_a := min_le_left _ _
  have hσ_le_cm : σ ≤ c_m := min_le_right _ _
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let NqFam : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      ((PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m).add
        ((PosPoly.oneAddPow (C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).mul N_Fa))
  let β₀ : ℝ := max (max β₁ β_br) (max (max β_act β_amb) β_Fa)
  refine ⟨σ, β₀, NqFam, hσ_pos, le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβ0 => ?_⟩
  have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβ0)
  have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβFa' : β_Fa ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ0)
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
  obtain ⟨hKprep_ifc, _, _, hK_mom_a⟩ := hϖ_a P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
  obtain ⟨_, hUprep_ifc, _, _, _, _, _, hWprep_ifc, _, _, _, hK_mom_m⟩ := hϖ_m P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  have hW_norm := (WprepFull_eq_and_norm_le hUprep_ifc hKprep_ifc hWprep_ifc).2
  have hFa_le : ‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa.eval a * √P := hFa_bd β hβFa' ν hν
  let kY : ℝ → ℝ := fun τ => 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖
  let kX : ℝ → ℝ := fun τ => C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖
  refine ⟨kY, kX, fun τ => ⟨by positivity, by positivity⟩, ?_, ?_⟩
  · -- Weighted `q`-moments for `kY` (`≤ Nq / (P a^q)`) and `kX` (`≤ Nq / (√P a^q)`)
    intro q
    have hK_a_int := (hK_mom_a q).1
    have hK_a_le := (hK_mom_a q).2.1
    have hU_m_int := (hK_mom_m q).2.1
    have hU_m_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.1
    have hW_m_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
    obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hK_a_int
    obtain ⟨hU_σ_int, hU_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hU_m_int
    obtain ⟨hW_σ_int, _⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hW_m_int
    have hkY_rew : (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) =
        fun τ : ℝ => (4 * C_mol) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
          ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
      funext τ; dsimp only [kY]; ring
    have hkX_rew : (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) =
        fun τ : ℝ => C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
          ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
      funext τ; dsimp only [kX]; ring
    have hkY_int : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) volume := by
      rw [hkY_rew]; exact hK_σ_int.const_mul (4 * C_mol)
    have hkX_int : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) volume := by
      rw [hkX_rew]; exact hW_σ_int.const_mul C_mol
    have hNq_eval : (NqFam q).eval a =
        4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a +
        (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
          C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a) := by
      dsimp only [NqFam]
      rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
        PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
    have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha0.le
    have hCma_pos : 0 < C_mom_a q := hCm_a q
    have hCmm_pos : 0 < C_mom_m q := hCm_m q
    have hkY_bd : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) ≤ (NqFam q).eval a / (P * a ^ q) := by
      rw [hkY_rew, integral_const_mul, hNq_eval]
      have h1 : 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
          4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q) := by
        calc 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
            ≤ 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
              mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
          _ ≤ 4 * C_mol * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hK_a_le (by positivity)
          _ = 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q) := by rw [add_comm a 1]; ring
      exact h1.trans (div_le_div_of_nonneg_right (by
        have hpos2 : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
            C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
        linarith only [hpos2]) (by positivity))
    have hkX_bd : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ≤ (NqFam q).eval a / (√P * a ^ q) := by
      -- Sharp pointwise bound: `kX τ ≤ C_mol * ‖UprepFull τ‖ + (C_mol * N_Fa(a) * √P) * ‖KprepFull τ‖`!
      have hdom_int : Integrable (fun τ : ℝ =>
          C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
          (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) volume :=
        (hU_σ_int.const_mul C_mol).add (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P)))
      have hpt_le : ∀ τ : ℝ,
          |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ ≤
            C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
            (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := fun τ => by
        dsimp only [kX]
        have h1 : ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ ≤
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖ +
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ * (N_Fa.eval a * √P) :=
          (hW_norm τ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFa_le (norm_nonneg _)))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |τ| ^ q * Real.exp (σ * a * |τ|) * C_mol by positivity)
        exact (by ring : |τ| ^ q * Real.exp (σ * a * |τ|) *
            (C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) =
            |τ| ^ q * Real.exp (σ * a * |τ|) * C_mol *
            ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖).trans_le
          (h2.trans_eq (by ring))
      have hint_le : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ≤
          C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
          (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
        calc (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ)
            ≤ ∫ τ : ℝ, (C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
              (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) :=
              integral_mono hkX_int hdom_int hpt_le
          _ = _ := by
              rw [integral_add (hU_σ_int.const_mul C_mol)
                (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P))),
                integral_const_mul, integral_const_mul]
      have hterm1 : C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) ≤
          C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q) := by
        calc C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖)
            ≤ C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_m * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) :=
              mul_le_mul_of_nonneg_left hU_σ_le hCmol_pos.le
          _ ≤ C_mol * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / (√P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hU_m_le hCmol_pos.le
          _ = C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q) := by rw [add_comm a 1]; ring
      have hterm2 : (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
          C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by
        have hsqP : √P * √P = P := Real.mul_self_sqrt hP0.le
        have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
        calc (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
            ≤ (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
              mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
          _ ≤ (C_mol * (N_Fa.eval a * √P)) * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hK_a_le (by positivity)
          _ = C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by
              rw [add_comm a 1]
              have hrat : √P / P = 1 / √P := by
                rw [div_eq_div_iff hP0.ne' hsqP0.ne', one_mul, hsqP]
              calc (C_mol * (N_Fa.eval a * √P)) * (C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q))
                  = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / a ^ q) * (√P / P) := by ring
                _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / a ^ q) * (1 / √P) := by rw [hrat]
                _ = C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by ring
      rw [hNq_eval]
      have hsum_le := (hint_le.trans (add_le_add hterm1 hterm2))
      rw [← add_div] at hsum_le
      exact hsum_le.trans (div_le_div_of_nonneg_right (by
        have hpos1 : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
        linarith only [hpos1]) (by positivity))
    exact ⟨hkY_int, hkX_int, hkY_bd, hkX_bd⟩
  · -- Operator norm bounds for all measurable prepared inputs with `IsPrepFinite`
    intro τ g gu gv _ _ hfin hgu_ae hgv_ae
    exact splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
      hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
      hKprep_ifc hWprep_ifc τ g gu gv hfin hgu_ae hgv_ae

end DynVIIA5Discharge

/-! ### Section 3: Repaired Discharges of `DynVIIA3.Need.artificialv4_fullkernel` & `DynVI_5.Need.allpairv4_kernel` -/

section RepairedKernelDischarges

set_option maxHeartbeats 2400000 in
/-- **Repaired discharge of `DynVIIA3.Need.artificialv4_fullkernel`** on `canonPF`:
exact copy of `ThermoBlowup.Dyn.VIIA.Need.artificialv4_fullkernel` with ONLY the missing
`IsPrepFinite P C.Jsp C.Kout gu gv` hypothesis added to the prepared branch (the burning branch is
100% unconditional for ALL `h : HSpace a`). Covers ALL `q : ℕ`, both `fY` and sharp ambient
`1 / (√P * a^q)` `fX`, plus pointwise `t = -τ < 0` bounds. -/
theorem canonPF_artificialv4_fullkernel_VIIA3_of_isPrepFinite {wPin : ℝ → ℝ}
    (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        let PF := canonPF_of_framePin_ne_zero hL1
          (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin
        ∃ (σ : ℝ) (Npt : PosPoly) (β₀ : ℝ), 0 < σ ∧ β₁ ≤ β₀ ∧
          ∃ NqFam : ℕ → PosPoly,
            ∀ β (hβ : β₁ ≤ β), β₀ ≤ β →
              let a := refA ν β
              let P := refP ν β
              let D := PF.coupled β hβ
              let S := PF.five β hβ
              (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
                Measurable gu → Measurable gv →
                IsPrepFinite P C.Jsp C.Kout gu gv →
                (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
                (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
                let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
                ∃ K : ℝ → AugSpace a,
                  Integrable K ∧
                  (∀ t ≠ 0, ContinuousAt K t) ∧
                  (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
                    S.resB ((ω' : ℂ) * Complex.I) (g, 0)) ∧
                  (∀ q : ℕ,
                    let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
                    let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
                    Integrable fY ∧ Integrable fX ∧
                    (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / (P * a ^ q) * ng ∧
                    (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / (√P * a ^ q) * ng) ∧
                  (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) * ng)) ∧
              (∀ (h : HSpace a),
                let src := R10.burnSource ν D.prof h
                ∃ K : ℝ → AugSpace a,
                  Integrable K ∧
                  (∀ t ≠ 0, ContinuousAt K t) ∧
                  (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
                    S.resB ((ω' : ℂ) * Complex.I) (src, 0)) ∧
                  (∀ q : ℕ,
                    let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
                    let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
                    Integrable fY ∧ Integrable fX ∧
                    (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / a ^ q * ‖h‖ ∧
                    (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / a ^ q * ‖h‖) ∧
                  (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖)) := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨ε_act, hε_act, hact_all⟩ :=
    Actual.artificialv4_fullkernel_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_amb, hε_amb, hamb_all⟩ :=
    Actual.ambientkernelv4_theorem_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨N_Fa, β_Fa, _, hFa_bd⟩ := canon_norm_Fa_le_sqrtP
  let ε_all : ℝ := min (min ε_act ε_amb) canonEpsStar
  have hε_pos : 0 < ε_all := lt_min (lt_min hε_act hε_amb) canonEpsStar_pos
  have hε_le : ε_all ≤ canonEpsStar := min_le_right _ _
  refine ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  have hL2a : ν⁻¹ < 1 + ε_act := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_left _ _)))
  have hL2m : ν⁻¹ < 1 + ε_amb := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_right _ _)))
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨hν1, hν2, b_a, c_a, C_pt_a, C_mom_a, D_N_a, β_act, hc_a, hcb_a, _, hCpt_a, hCm_a, hact_fam⟩ :=
    hact_all hL1 hL2a
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    hamb_all hL1 hL2m
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let σ : ℝ := min c_a c_m
  have hσ_pos : 0 < σ := lt_min hc_a hc_m
  have hσ_le_ca : σ ≤ c_a := min_le_left _ _
  have hσ_le_cm : σ ≤ c_m := min_le_right _ _
  have hσ_le_ba : σ ≤ b_a := hσ_le_ca.trans hcb_a.le
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let Npt : PosPoly := PosPoly.oneAddPow (4 * C_mol * C_pt_a) (by positivity) D_N_a
  let NqFam : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      ((PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m).add
        ((PosPoly.oneAddPow (C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).mul N_Fa))
  let β₀ : ℝ := max (max β₁ β_br) (max (max β_act β_amb) β_Fa)
  refine ⟨σ, Npt, β₀, hσ_pos, le_trans (le_max_left _ _) (le_max_left _ _), NqFam, fun β hβ hβ0 => ?_⟩
  have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβ0)
  have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβFa' : β_Fa ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ0)
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
  obtain ⟨hKprep_ifc, hKburn_ifc, hK_pt_a, hK_mom_a⟩ := hϖ_a P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
  obtain ⟨_, hUprep_ifc, _, _, _, _, _, hWprep_ifc, _, hWburn_ifc, _, hK_mom_m⟩ := hϖ_m P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  have hW_norm := (WprepFull_eq_and_norm_le hUprep_ifc hKprep_ifc hWprep_ifc).2
  have hFa_le : ‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa.eval a * √P := hFa_bd β hβFa' ν hν
  have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha0.le
  -- Measurability helper for `t ↦ S.augYNorm C.M (S.splitKernel t (src, 0))` on `ℝ`
  have haugY_asm : ∀ src : H2Space a,
      AEStronglyMeasurable (fun t : ℝ => S.augYNorm C.M (S.splitKernel t (src, 0))) volume := by
    intro src
    have hloc : ∀ n : ℕ, AEStronglyMeasurable
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0)))
        (volume.restrict (Icc (-(n : ℝ) - 1) ((n : ℝ) + 1))) := fun n =>
      (aestronglyMeasurable_augYNorm_splitKernel (D := D) S hP1 C.hM_pos hci
        (aestronglyMeasurable_const (b := src))).1
    have hcov : AEStronglyMeasurable
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0))) volume := by
      have hunion : (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) = univ := by
        ext t; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt |t|
        exact ⟨n, by linarith [(abs_le.mp hn.le).1], by linarith [(abs_le.mp hn.le).2]⟩
      have hvol : (volume : Measure ℝ) = volume.restrict (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) := by
        rw [hunion, Measure.restrict_univ]
      rw [hvol]
      exact aestronglyMeasurable_iUnion_iff.mpr hloc
    have hneg_eq : (fun t : ℝ => S.augYNorm C.M (S.splitKernel t (src, 0))) =
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0))) ∘ Neg.neg := by
      funext t; simp
    rw [hneg_eq]
    exact hcov.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hNq_eval : ∀ q : ℕ, (NqFam q).eval a =
      4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a +
      (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
        C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a) := fun q => by
    dsimp only [NqFam]
    rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
      PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
  constructor
  · -- (1) Prepared branch (with `IsPrepFinite`)
    intro g gu gv _ _ hfin hgu_ae hgv_ae
    let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    have hng_nn : 0 ≤ ng := prepFnNorm_nonneg hP0.le hxc_pos gu gv
    have hF_g := (hfourier g).1
    refine ⟨fun t => S.splitKernel t (g, 0), hF_g.1,
      fun t ht => hF_g.2.1.continuousAt (isOpen_compl_singleton.mem_nhds ht),
      hF_g.2.2.2, ?_, ?_⟩
    · intro q
      have hK_a_int := (hK_mom_a q).1
      have hK_a_le := (hK_mom_a q).2.1
      have hU_m_int := (hK_mom_m q).2.1
      have hU_m_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.1
      have hW_m_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
      obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hK_a_int
      obtain ⟨hU_σ_int, hU_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hU_m_int
      obtain ⟨hW_σ_int, _⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hW_m_int
      have hCma_pos : 0 < C_mom_a q := hCm_a q
      have hCmm_pos : 0 < C_mom_m q := hCm_m q
      have hpt_bd : ∀ t : ℝ,
          S.augYNorm C.M (S.splitKernel t (g, 0)) ≤
            4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng ∧
          ‖(S.splitKernel t (g, 0)).1‖ ≤
            C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng :=
        fun t => splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
          hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
          hKprep_ifc hWprep_ifc t g gu gv hfin hgu_ae hgv_ae
      have hwt_asm : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hfY_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          S.augYNorm C.M (S.splitKernel t (g, 0))) volume := by
        refine (hK_σ_int.const_mul (4 * C_mol * ng)).mono' (hwt_asm.mul (haugY_asm g))
          (Eventually.of_forall fun t => ?_)
        have hy_nn : 0 ≤ S.augYNorm C.M (S.splitKernel t (g, 0)) := by
          unfold FiveModeData.augYNorm R10.y0C2Norm
          exact add_nonneg (add_nonneg
            (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) _) (norm_nonneg _))
            (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q)
          (Real.exp_pos (σ * a * |t|)).le) hy_nn)]
        have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).1
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      have hfX_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          ‖(S.splitKernel t (g, 0)).1‖) volume := by
        have hX_asm : AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel t (g, 0)).1‖) volume :=
          (continuous_fst.comp_aestronglyMeasurable hF_g.1.aestronglyMeasurable).norm
        refine (hW_σ_int.const_mul (C_mol * ng)).mono' (hwt_asm.mul hX_asm)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).2
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      refine ⟨hfY_int, hfX_int, ?_, ?_⟩
      · have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) ≤
            ∫ t : ℝ, (4 * C_mol * ng) * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) :=
          integral_mono hfY_int (hK_σ_int.const_mul (4 * C_mol * ng)) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).1
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) ≤
            (4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q)) * ng := by
          calc 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖)
              ≤ 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (c_a * a * |t|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) :=
                mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
            _ ≤ 4 * C_mol * ng * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hK_a_le (by positivity)
            _ = (4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q)) * ng := by rw [add_comm a 1]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
                C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [this]) (by positivity)) hng_nn)
      · have hdom_int : Integrable (fun τ : ℝ =>
            (C_mol * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
            (C_mol * (N_Fa.eval a * √P) * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) volume :=
          (hU_σ_int.const_mul (C_mol * ng)).add (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P) * ng))
        have hle : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * ‖(S.splitKernel τ (g, 0)).1‖) ≤
            ∫ τ : ℝ, ((C_mol * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
              (C_mol * (N_Fa.eval a * √P) * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) :=
          integral_mono hfX_int hdom_int fun τ => by
            have h1 : ‖(S.splitKernel τ (g, 0)).1‖ ≤
                C_mol * (‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖ +
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ * (N_Fa.eval a * √P)) * ng :=
              (hpt_bd τ).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((hW_norm τ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFa_le (norm_nonneg _))))
                hCmol_pos.le) hng_nn)
            have h2 := mul_le_mul_of_nonneg_left h1
              (mul_nonneg (pow_nonneg (abs_nonneg τ) q) (Real.exp_pos (σ * a * |τ|)).le)
            exact h2.trans_eq (by ring)
        rw [integral_add (hU_σ_int.const_mul (C_mol * ng))
          (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P) * ng)),
          integral_const_mul, integral_const_mul] at hle
        have hterm1 : C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) ≤
            (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q)) * ng := by
          calc C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                  ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖)
              ≤ C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_m * a * |τ|) *
                  ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) :=
                mul_le_mul_of_nonneg_left hU_σ_le (by positivity)
            _ ≤ C_mol * ng * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / (√P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hU_m_le (by positivity)
            _ = (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q)) * ng := by rw [add_comm a 1]; ring
        have hterm2 : C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
            (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by
          have hsqP : √P * √P = P := Real.mul_self_sqrt hP0.le
          have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
          calc C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
              ≤ C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
                mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
            _ ≤ C_mol * (N_Fa.eval a * √P) * ng * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hK_a_le (by positivity)
            _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by
                rw [add_comm a 1]
                have hrat : √P / P = 1 / √P := by
                  rw [div_eq_div_iff hP0.ne' hsqP0.ne', one_mul, hsqP]
                calc C_mol * (N_Fa.eval a * √P) * ng * (C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q))
                    = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a * ng / a ^ q) * (√P / P) := by ring
                  _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a * ng / a ^ q) * (1 / √P) := by rw [hrat]
                  _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by ring
        refine (hle.trans (add_le_add hterm1 hterm2)).trans ?_
        rw [← add_mul, ← add_div, hNq_eval q]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
            linarith only [this]) (by positivity)) hng_nn
    · -- Pointwise `t = -τ < 0` bound for prepared input
      intro τ hτ
      have hne : -τ ≠ 0 := neg_ne_zero.mpr hτ.ne'
      have hbd := (splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
        hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
        hKprep_ifc hWprep_ifc (-τ) g gu gv hfin hgu_ae hgv_ae).1
      have hpt := (hK_pt_a (-τ) hne).1
      rw [abs_neg, abs_of_pos hτ] at hpt
      have hK_le : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
          C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ) := by
        have hexp_le : Real.exp (σ * a * τ) ≤ Real.exp (b_a * a * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le_ba ha0.le) hτ.le)
        have h1 : τ * Real.exp (σ * a * τ) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
            C_pt_a * (a + 1) ^ D_N_a / P :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hτ.le) (norm_nonneg _)).trans hpt
        have h2 : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
            (C_pt_a * (a + 1) ^ D_N_a / P) / (τ * Real.exp (σ * a * τ)) :=
          (le_div_iff₀ (show 0 < τ * Real.exp (σ * a * τ) by positivity)).mpr
            (by rw [mul_comm]; exact h1)
        refine h2.trans_eq ?_
        rw [Real.exp_neg]; field_simp [hP0.ne', hτ.ne', (Real.exp_pos (σ * a * τ)).ne']
      refine hbd.trans ?_
      dsimp only [Npt]; rw [PosPoly.eval_oneAddPow, add_comm 1 a]
      calc 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ * ng
          ≤ 4 * C_mol * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ)) * ng :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity)) hng_nn
        _ = 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ) * ng := by ring
  · -- (2) Burning branch (100% UNCONDITIONAL for ALL `h : HSpace a`!)
    intro h
    let src := R10.burnSource ν D.prof h
    have hsrc_act : src = Actual.burnOp canonK canonK' ν β h :=
      congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
    have hF_src := (hfourier src).1
    have hburn_pt : ∀ t : ℝ,
        S.augYNorm C.M (S.splitKernel t (src, 0)) ≤
          4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ ∧
        ‖(S.splitKernel t (src, 0)).1‖ ≤
          ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ := fun t =>
      splitKernel_burn_opnorm_bounds S hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKburn_ifc hWburn_ifc
        hsrc_act hF_src t
    have hY_pt := fun t => (hburn_pt t).1
    have hX_pt := fun t => (hburn_pt t).2
    refine ⟨fun t => S.splitKernel t (src, 0), hF_src.1,
      fun t ht => hF_src.2.1.continuousAt (isOpen_compl_singleton.mem_nhds ht),
      hF_src.2.2.2, ?_, ?_⟩
    · intro q
      have hKb_int := (hK_mom_a q).2.2.1
      have hKb_le := (hK_mom_a q).2.2.2
      have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
      have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
      have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨hKb_σ_int, hKb_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hKb_int
      obtain ⟨hWb_σ_int, hWb_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hWb_int
      have hCma_pos : 0 < C_mom_a q := hCm_a q
      have hCmm_pos : 0 < C_mom_m q := hCm_m q
      have hCmol_ge1 : 1 ≤ C_mol := by
        dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
      have hwt_asm : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hfY_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          S.augYNorm C.M (S.splitKernel t (src, 0))) volume := by
        refine (hKb_σ_int.const_mul (4 * ‖h‖)).mono' (hwt_asm.mul (haugY_asm src))
          (Eventually.of_forall fun t => ?_)
        have hy_nn : 0 ≤ S.augYNorm C.M (S.splitKernel t (src, 0)) := by
          unfold FiveModeData.augYNorm R10.y0C2Norm
          exact add_nonneg (add_nonneg
            (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) _) (norm_nonneg _))
            (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q)
          (Real.exp_pos (σ * a * |t|)).le) hy_nn)]
        have h1 := mul_le_mul_of_nonneg_left (hY_pt t)
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      have hfX_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          ‖(S.splitKernel t (src, 0)).1‖) volume := by
        have hX_asm : AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel t (src, 0)).1‖) volume :=
          (continuous_fst.comp_aestronglyMeasurable hF_src.1.aestronglyMeasurable).norm
        refine (hWb_σ_int.const_mul ‖h‖).mono' (hwt_asm.mul hX_asm)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left (hX_pt t)
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      refine ⟨hfY_int, hfX_int, ?_, ?_⟩
      · have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))) ≤
            ∫ t : ℝ, (4 * ‖h‖) * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) :=
          integral_mono hfY_int (hKb_σ_int.const_mul (4 * ‖h‖)) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hY_pt t)
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            (4 * C_mom_a q * (1 + a) ^ D_N_a / a ^ q) * ‖h‖ := by
          calc 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖)
              ≤ 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (c_a * a * |t|) *
                  ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) :=
                mul_le_mul_of_nonneg_left hKb_σ_le (by positivity)
            _ ≤ 4 * ‖h‖ * (C_mom_a q * (a + 1) ^ D_N_a / a ^ q) :=
                mul_le_mul_of_nonneg_left hKb_le (by positivity)
            _ = (4 * C_mom_a q * (1 + a) ^ D_N_a / a ^ q) * ‖h‖ := by rw [add_comm a 1]; ring
        have hcoef : 4 * C_mom_a q * (1 + a) ^ D_N_a ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by
          have := mul_le_mul_of_nonneg_left hCmol_ge1 (show 0 ≤ 4 * C_mom_a q * (1 + a) ^ D_N_a by positivity)
          linarith only [this]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
                C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [hcoef, this]) (by positivity)) (norm_nonneg h))
      · have hWb_le : (∫ t : ℝ, |t| ^ q * Real.exp (c_m * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            C_mom_m q * (KN_m * (a + 1) ^ DN_m) / a ^ q := by
          have hsum_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
              (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
               ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)) volume := by
            have hrew : (fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
                (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
                 ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)) =
                fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
                |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ := by funext t; ring
            rw [hrew]; exact hWp_int.add hWb_int
          refine (integral_mono hWb_int hsum_int fun t => ?_).trans hW_sum_le
          have h1 : ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ ≤
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖) ≤
            ∫ t : ℝ, ‖h‖ * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) :=
          integral_mono hfX_int (hWb_σ_int.const_mul ‖h‖) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hX_pt t)
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            (C_mom_m q * KN_m * (1 + a) ^ DN_m / a ^ q) * ‖h‖ := by
          calc ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)
              ≤ ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) :=
                mul_le_mul_of_nonneg_left hWb_σ_le (norm_nonneg h)
            _ ≤ ‖h‖ * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / a ^ q) :=
                mul_le_mul_of_nonneg_left hWb_le (norm_nonneg h)
            _ = (C_mom_m q * KN_m * (1 + a) ^ DN_m / a ^ q) * ‖h‖ := by rw [add_comm a 1]; ring
        have hcoef : C_mom_m q * KN_m * (1 + a) ^ DN_m ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m := by
          have := mul_le_mul_of_nonneg_left hCmol_ge1 (show 0 ≤ C_mom_m q * KN_m * (1 + a) ^ DN_m by positivity)
          linarith only [this]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
            have : 0 ≤ C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [hcoef, ‹0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a›,
              ‹0 ≤ C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a›]) (by positivity)) (norm_nonneg h))
    · -- Pointwise `t = -τ < 0` bound for burning input
      intro τ hτ
      have hne : -τ ≠ 0 := neg_ne_zero.mpr hτ.ne'
      have hpt := (hK_pt_a (-τ) hne).2
      rw [abs_neg, abs_of_pos hτ] at hpt
      have hK_le : ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
          C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by
        have hexp_le : Real.exp (σ * a * τ) ≤ Real.exp (b_a * a * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le_ba ha0.le) hτ.le)
        have h1 : τ * Real.exp (σ * a * τ) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
            C_pt_a * (a + 1) ^ D_N_a :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hτ.le) (norm_nonneg _)).trans hpt
        have h2 : ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
            (C_pt_a * (a + 1) ^ D_N_a) / (τ * Real.exp (σ * a * τ)) :=
          (le_div_iff₀ (show 0 < τ * Real.exp (σ * a * τ) by positivity)).mpr
            (by rw [mul_comm]; exact h1)
        refine h2.trans_eq ?_
        rw [Real.exp_neg]; field_simp [hτ.ne', (Real.exp_pos (σ * a * τ)).ne']
      have hCmol_ge1 : 1 ≤ C_mol := by
        dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
      refine (hY_pt (-τ)).trans ?_
      dsimp only [Npt]; rw [PosPoly.eval_oneAddPow, add_comm 1 a]
      have h1 : 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) ≤
          4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by
        have h' := mul_le_mul_of_nonneg_left hCmol_ge1
          (show 0 ≤ 4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ by positivity)
        calc 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ)
            = (4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * 1 := by ring
          _ ≤ (4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * C_mol := h'
          _ = 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by ring
      calc 4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ * ‖h‖
          ≤ 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (norm_nonneg h)
        _ ≤ 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ * ‖h‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

set_option maxHeartbeats 2800000 in
/-- **Repaired discharge of `DynVI_5.Need.allpairv4_kernel`** on `canonPF`:
exact copy of `ThermoBlowup.Dyn.VI.Need.allpairv4_kernel` with ONLY the missing
`IsPrepFinite Ps C.Jsp C.Kout gu gv` hypothesis added to the prepared clause (without `IsPrepFinite`,
an unbounded `L²` spike on `(0, 1/4)` collapses Lean's `Real.sSup` to `0`, making the unguarded
prepared clause false). ALL other clauses — burning (`KburnFull + WburnFull`), ordinary
(`KordFull + KWFull`), `pairFormDomain`, all `q`-moments, and joint `(Gu, Gv)` measurability of
both `augYNorm` and `‖(·).1‖` — are **100% literally identical** to `DynVI_5.Need.allpairv4_kernel`. -/
theorem canonPF_allpairv4_kernel_VI5_of_isPrepFinite {wPin : ℝ → ℝ}
    (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        let PF := canonPF_of_framePin_ne_zero hL1
          (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin
        ∃ (cKer βKer : ℝ) (Nprep Nburn Nord : ℕ → PosPoly),
          0 < cKer ∧ β₁ ≤ βKer ∧
          ∀ (β : ℝ) (hβ : β₁ ≤ β), βKer ≤ β →
            let as := refA ν β
            let Ps := refP ν β
            let Es := profEvalE ν β
            let Ds := PF.coupled β hβ
            let Ss := PF.five β hβ
            ∃ (KprepY KprepX Kburn Kord : ℝ → ℝ),
              (∀ T, 0 ≤ KprepY T ∧ 0 ≤ KprepX T ∧ 0 ≤ Kburn T ∧ 0 ≤ Kord T) ∧
              -- Prepared operator bounds (with `IsPrepFinite`)
              (∀ (T : ℝ) (gu gv : ℝ → ℝ),
                AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
                AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
                IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
                IsPrepFinite Ps C.Jsp C.Kout gu gv →
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
                Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
                  KprepY T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ∧
                ‖(Ss.splitKernel T (src, 0)).1‖ ≤
                  KprepX T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) ∧
              -- Burning operator bound (100% literal)
              (∀ (T : ℝ) (r : ℝ → ℝ),
                AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
                IntegrableOn (fun x => ((√(Es x))⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) →
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
                Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
                  Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x)) ∧
              -- Ordinary `X²` operator bound (100% literal)
              (∀ (T : ℝ) (gu gv : ℝ → ℝ),
                AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
                AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
                IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
                Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
                  Kord T * x2Norm as gu gv) ∧
              -- Form-domain regularity of split kernel outputs (100% literal)
              (∀ (T : ℝ) (src : H2Space as), R10.pairFormDomain Ds.ha (Ss.splitKernel T (src, 0)).1) ∧
              -- Weighted time moments (100% literal)
              (∀ q : ℕ,
                Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ∧
                (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ≤ (Nprep q).eval as / (Ps * as ^ q)) ∧
              (∀ q : ℕ,
                Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ∧
                (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ≤ (Nprep q).eval as / as ^ q) ∧
              (∀ q : ℕ,
                Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ∧
                (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤ (Nburn q).eval as / as ^ q) ∧
              (∀ q : ℕ,
                Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
                (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q) ∧
              -- Measurability of frozen-kernel norm integrands for jointly measurable `(Gu, Gv)` (100% literal)
              (∀ (s₀ s₁ s : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
                s₀ < s₁ → s ∈ Icc s₀ s₁ →
                Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu)) →
                Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv)) →
                (∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0)) →
                AEStronglyMeasurable (fun t =>
                  let src : H2Space as :=
                    (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                  Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0))) (volume.restrict (Icc s₀ s₁)) ∧
                AEStronglyMeasurable (fun t =>
                  let src : H2Space as :=
                    (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                  ‖(Ss.splitKernel (s - t) (src, 0)).1‖) (volume.restrict (Icc s₀ s₁))) := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨ε_act, hε_act, hact_all⟩ :=
    Actual.artificialv4_fullkernel_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_amb, hε_amb, hamb_all⟩ :=
    Actual.ambientkernelv4_theorem_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_ord, hε_ord, hord_all⟩ :=
    Actual.ordinarykernelv4_theorem_actual canonColdFamily (M := C.M) (c₁ := 1) (c₂ := 1)
      C.hM_pos one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_fld, hε_fld, hfld_all⟩ :=
    Actual.ordinarykernelv4_field_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  let ε_all : ℝ := min (min (min ε_act ε_amb) (min ε_ord ε_fld)) canonEpsStar
  have hε_pos : 0 < ε_all := lt_min (lt_min (lt_min hε_act hε_amb) (lt_min hε_ord hε_fld)) canonEpsStar_pos
  have hε_le : ε_all ≤ canonEpsStar := min_le_right _ _
  refine ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  have hL2a : ν⁻¹ < 1 + ε_act := lt_of_lt_of_le hL2
    (add_le_add le_rfl ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hL2m : ν⁻¹ < 1 + ε_amb := lt_of_lt_of_le hL2
    (add_le_add le_rfl ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hL2o : ν⁻¹ < 1 + ε_ord := lt_of_lt_of_le hL2
    (add_le_add le_rfl ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hL2f : ν⁻¹ < 1 + ε_fld := lt_of_lt_of_le hL2
    (add_le_add le_rfl ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨hν1, hν2, _, c_a, _, C_mom_a, D_N_a, β_act, hc_a, _, _, _, hCm_a, hact_fam⟩ :=
    hact_all hL1 hL2a
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    hamb_all hL1 hL2m
  obtain ⟨b_o, hb_o, _, hord_c⟩ := hord_all hL1 hL2o
  obtain ⟨b_f, hb_f, _, hfld_c⟩ := hfld_all hL1 hL2f
  let cKer : ℝ := min (min c_a c_m) (min (b_o / 2) (b_f / 2))
  have hcKer_pos : 0 < cKer := lt_min (lt_min hc_a hc_m) (lt_min (by positivity) (by positivity))
  have hcKer_le_ca : cKer ≤ c_a := (min_le_left _ _).trans (min_le_left _ _)
  have hcKer_le_cm : cKer ≤ c_m := (min_le_left _ _).trans (min_le_right _ _)
  have hcKer_lt_bo : cKer < b_o :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hb_o])
  have hcKer_lt_bf : cKer < b_f :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [hb_f])
  obtain ⟨KN_o, DN_o, _, C_mom_o, β_ord, hKNo1, _, hCm_o, hord_fam⟩ := hord_c hcKer_pos hcKer_lt_bo
  obtain ⟨KN_f, DN_f, C_mom_f, β_fld, hKNf1, hCm_f, hfld_fam⟩ := hfld_c hcKer_pos hcKer_lt_bf
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let Nprep : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      (PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m)
  let Nburn : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      (PosPoly.oneAddPow (C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m)
  let Nord : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mom_o q * KN_o) (by have := hCm_o q; positivity) DN_o).add
      (PosPoly.oneAddPow (C_mom_f q * KN_f) (by have := hCm_f q; positivity) DN_f)
  let βKer : ℝ := max (max β₁ β_br) (max (max β_act β_amb) (max β_ord β_fld))
  refine ⟨cKer, βKer, Nprep, Nburn, Nord, hcKer_pos,
    le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβKer => ?_⟩
  have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβKer)
  have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβKer))
  have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβKer))
  have hβord' : β_ord ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβKer))
  have hβfld' : β_fld ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβKer))
  let as := refA ν β
  let Ps := refP ν β
  let Es := profEvalE ν β
  let Ds := PF.coupled β hβ
  let Ss := PF.five β hβ
  have ha0 : 0 < as := Ds.ha
  have hP0 : 0 < Ps := Ss.hP_pos
  obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
  obtain ⟨hKprep_ifc, hKburn_ifc, _, hK_mom_a⟩ := hϖ_a Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
  obtain ⟨_, _, _, _, _, _, _, hWprep_ifc, _, hWburn_ifc, _, hK_mom_m⟩ := hϖ_m Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_o⟩ := hord_fam β hβord'
  obtain ⟨_, _, hKord_ifc, _, _, hK_mom_o⟩ := hϖ_o Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_f⟩ := hfld_fam β hβfld'
  obtain ⟨_, _, _, hKW_ifc, _, hK_mom_f⟩ := hϖ_f Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  let KprepY : ℝ → ℝ := fun T =>
    4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖
  let KprepX : ℝ → ℝ := fun T =>
    C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖
  let Kburn : ℝ → ℝ := fun T =>
    4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖ +
    ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖
  let Kord : ℝ → ℝ := fun T =>
    4 * ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖ +
    ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖
  have haugY_zero : Ss.augYNorm C.M (0 : AugSpace as) = 0 := by
    have h0dom : R10.pairFormDomain Ds.ha (0 : H2Space as) :=
      R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
    have hy00 : R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) = 0 := by
      have h := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := Ds.prof) (hP0 := hP0) h0dom
      have hto0 : Actual.toY0 (M := C.M) Ds.ha Ds.prof hP0 (0 : H2Space as) h0dom = 0 := by
        simpa using Actual.toY0_smul (M := C.M) (Pr := Ds.prof) (hP0 := hP0) (0 : ℂ) h0dom
      rw [hto0, norm_zero, mul_zero] at h
      exact le_antisymm h (R10.y0Norm_nonneg (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) (0 : H2Space as))
    change R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) + ‖(0 : ℂ)‖ +
      ‖(Ps : ℂ) * Ss.ellCLM (0 : H2Space as)‖ = 0
    rw [hy00, map_zero, mul_zero, norm_zero]; ring
  -- Reusable helper: `MemLp` + `‖src‖ ≤ x2Norm` for `(gu, gv)` with `(gu² + gv²) * gw` integrable
  have hmem_pair : ∀ (gu gv : ℝ → ℝ),
      AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
      MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure as) ∧
      ‖((R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ))) : H2Space as)‖ ≤
        x2Norm as gu gv := by
    intro gu gv hgu_m hgv_m hpair_int
    have hgu_sq_int : IntegrableOn (fun x => gu x ^ 2 * gw as x) (Ioi 0) :=
      hpair_int.mono' ((hgu_m.pow 2).mul (continuous_gw as).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos as x).le)
    have hgv_sq_int : IntegrableOn (fun x => gv x ^ 2 * gw as x) (Ioi 0) :=
      hpair_int.mono' ((hgv_m.pow 2).mul (continuous_gw as).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos as x).le)
    have hgu_asm : AEStronglyMeasurable (fun x : ℝ => (gu x : ℂ)) (ouMeasure as) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hgu_m).mono_ac
        (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
    have hgv_asm : AEStronglyMeasurable (fun x : ℝ => (gv x : ℂ)) (ouMeasure as) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hgv_m).mono_ac
        (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
    have hgu_mem : MemLp (fun x : ℝ => (gu x : ℂ)) 2 (ouMeasure as) := by
      rw [memLp_two_iff_integrable_sq_norm hgu_asm, ouMeasure,
        integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine IntegrableOn.congr_fun hgu_sq_int (fun x _ => ?_) measurableSet_Ioi
      have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
      rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hgv_mem : MemLp (fun x : ℝ => (gv x : ℂ)) 2 (ouMeasure as) := by
      rw [memLp_two_iff_integrable_sq_norm hgv_asm, ouMeasure,
        integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine IntegrableOn.congr_fun hgv_sq_int (fun x _ => ?_) measurableSet_Ioi
      have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
      rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine ⟨hgu_mem, hgv_mem, ?_⟩
    let src : H2Space as := (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
    have hsq1 : ‖src.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw as x := by
      rw [norm_sq_eq_integral src.1, integral_ouMeasure as]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hgu_mem))] with x hx hxi
      have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
      rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq2 : ‖src.2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw as x := by
      rw [norm_sq_eq_integral src.2, integral_ouMeasure as]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hgv_mem))] with x hx hxi
      have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
      rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum_sq : ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x := by
      rw [hsq1, hsq2, ← integral_add hgu_sq_int hgv_sq_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    unfold x2Norm; rw [← hsum_sq]
    have hmax_sq : ‖src‖ ^ 2 ≤ ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_cases ‖src.1‖ ‖src.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith only [sq_nonneg ‖src.2‖]
      · linarith only [sq_nonneg ‖src.1‖]
    exact Real.le_sqrt_of_sq_le hmax_sq
  refine ⟨KprepY, KprepX, Kburn, Kord,
    fun T => ⟨by positivity, by positivity, by positivity, by positivity⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Prepared operator bounds (with `IsPrepFinite`)
    intro T gu gv hgu_m hgv_m hpair_int hfin src
    obtain ⟨hgu_mem, hgv_mem, _⟩ := hmem_pair gu gv hgu_m hgv_m hpair_int
    exact splitKernel_prep_opnorm_bounds C Ss hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
      hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
      hKprep_ifc hWprep_ifc T src gu gv hfin
      (R10.toLpOU_coeFn_of_memLp hgu_mem) (R10.toLpOU_coeFn_of_memLp hgv_mem)
  · -- (2) Burning operator bound (`augYNorm + ‖(·).1‖ ≤ Kburn * xNorm`)
    intro T r hr_m hr_int src
    by_cases hT : T = 0
    · subst hT
      have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      rw [h0, haugY_zero, Prod.fst_zero, norm_zero, add_zero]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    · have hE_pos : ∀ x : ℝ, 0 < Es x := fun x => Real.exp_pos _
      have hE_eq_prof : ∀ x ∈ Ioi (0 : ℝ), Ds.prof.E x = Es x := fun x hx => by
        rw [Ds.hE_eq]; unfold Es profEvalE profW profE
        rw [abs_of_pos (mem_Ioi.mp hx), max_eq_left (mem_Ioi.mp hx).le]
      have hh_asm : AEStronglyMeasurable (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) (ouMeasure as) := by
        have h1 : AEStronglyMeasurable (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Ds.prof.hE.sqrt.inv).aestronglyMeasurable.mul hr_m)
        have h2 : (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
            (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) :=
          ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by dsimp only; rw [hE_eq_prof x hx]
        exact (h1.congr h2).mono_ac (withDensity_absolutelyContinuous _ _)
      have hh_mem : MemLp (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) 2 (ouMeasure as) := by
        rw [memLp_two_iff_integrable_sq_norm hh_asm, ouMeasure,
          integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine IntegrableOn.congr_fun hr_int (fun x _ => ?_) measurableSet_Ioi
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      let h : HSpace as := R10.toLpOU as (fun x => (((√(Es x))⁻¹ * r x : ℝ) : ℂ))
      have hh_norm : ‖h‖ = xNorm as (fun x => (√(Es x))⁻¹ * r x) := by
        have hsq : ‖h‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ((√(Es x))⁻¹ * r x) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral h, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
            (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hh_mem))] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        unfold xNorm; rw [← hsq, Real.sqrt_sq (norm_nonneg h)]
      have hSE_h : ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h : ℝ → ℂ) =ᵐ[ouMeasure as]
          fun x => (r x : ℂ) := by
        filter_upwards [Mult.op_ae Ds.prof.SE h, R10.toLpOU_coeFn_of_memLp hh_mem,
          (ae_pos_ouMeasure as).mono fun x hx => hE_eq_prof x hx] with x h1 h2 h3
        rw [h1, h2]
        change ((√(Ds.prof.E x) : ℝ) : ℂ) * (((√(Es x))⁻¹ * r x : ℝ) : ℂ) = (r x : ℂ)
        rw [h3, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hE_pos x)).ne', one_mul]
      have hsrc1_mem : MemLp (fun x : ℝ => (-(r x) : ℂ)) 2 (ouMeasure as) := by
        have hmem := Lp.memLp (-((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
        refine hmem.ae_eq ?_
        filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
        rw [h1, Pi.neg_apply, h2]
      have hsrc2_mem : MemLp (fun x : ℝ => (ν⁻¹ * r x : ℂ)) 2 (ouMeasure as) := by
        have hmem := Lp.memLp (((ν : ℂ)⁻¹) • ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
        refine hmem.ae_eq ?_
        filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]; push_cast; rfl
      have hburn_eq : R10.burnSource ν Ds.prof h = src := by
        apply Prod.ext
        · apply Lp.ext
          filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
            hSE_h, R10.toLpOU_coeFn_of_memLp hsrc1_mem] with x h1 h2 h3
          rw [R10.burnSource_fst, h1, Pi.neg_apply, h2, h3]
        · apply Lp.ext
          filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
            hSE_h, R10.toLpOU_coeFn_of_memLp hsrc2_mem] with x h1 h2 h3
          rw [R10.burnSource_snd, h1, Pi.smul_apply, smul_eq_mul, h2, h3]; push_cast; rfl
      have hsrc_act : src = Actual.burnOp canonK canonK' ν β h := by
        rw [← hburn_eq]
        change R10.burnSource ν Ds.prof h = R10.burnSource ν (Actual.prof canonK canonK' ν β) h
        exact congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
      obtain ⟨h1, h2⟩ := splitKernel_burn_opnorm_bounds Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKburn_ifc hWburn_ifc
        hsrc_act (hfourier src).1 T
      rw [← hh_norm]; dsimp only [Kburn]; linarith only [h1, h2]
  · -- (3) Ordinary `X²` operator bound (`augYNorm + ‖(·).1‖ ≤ Kord * x2Norm`)
    intro T gu gv hgu_m hgv_m hpair_int src
    obtain ⟨_, _, hsrc_norm⟩ := hmem_pair gu gv hgu_m hgv_m hpair_int
    obtain ⟨h1, h2⟩ := splitKernel_ord_opnorm_bounds Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
      hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKord_ifc hKW_ifc
      src (hfourier src).1 T
    calc Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖
        ≤ Kord T * ‖src‖ := by dsimp only [Kord]; linarith only [h1, h2]
      _ ≤ Kord T * x2Norm as gu gv := mul_le_mul_of_nonneg_left hsrc_norm (by positivity)
  · -- (4) Form-domain regularity of `Ss.splitKernel T (src, 0)` for ALL `T : ℝ`
    intro T src
    by_cases hT : T = 0
    · subst hT
      have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      rw [h0, Prod.fst_zero]
      exact R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
    · exact R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom Ss hT src)
  · -- (5) `KprepY` `q`-th time moment
    intro q
    obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_ca q (fun _ => norm_nonneg _) (hK_mom_a q).1
    have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) =
        fun T : ℝ => (4 * C_mol) * (|T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) := by
      funext T; dsimp only [KprepY]; ring
    refine ⟨by rw [hrew]; exact hK_σ_int.const_mul (4 * C_mol), ?_⟩
    rw [hrew, integral_const_mul]
    have hCma_pos : 0 < C_mom_a q := hCm_a q
    have hCmm_pos : 0 < C_mom_m q := hCm_m q
    have h1 : 4 * C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
        4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a / (Ps * as ^ q) := by
      calc _ ≤ 4 * C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (c_a * as * |T|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) :=
            mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
        _ ≤ 4 * C_mol * (C_mom_a q * (as + 1) ^ D_N_a / (Ps * as ^ q)) :=
            mul_le_mul_of_nonneg_left (hK_mom_a q).2.1 (by positivity)
        _ = 4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a / (Ps * as ^ q) := by rw [add_comm as 1]; ring
    dsimp only [Nprep]
    rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
    exact h1.trans (div_le_div_of_nonneg_right (by
      have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m := by positivity
      linarith only [this]) (by positivity))
  · -- (6) `KprepX` `q`-th time moment
    intro q
    have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
    have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
    have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hWp_σ_int, hWp_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_cm q (fun _ => norm_nonneg _) hWp_int
    have hWp_le : (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
          ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
        C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := by
      have hsum_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
          (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
           ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) volume := by
        have hrew : (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
            (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
             ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) =
            fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
            |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by funext T; ring
        rw [hrew]; exact hWp_int.add hWb_int
      refine (integral_mono hWp_int hsum_int fun T => ?_).trans hW_sum_le
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
    have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) =
        fun T : ℝ => C_mol * (|T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) := by
      funext T; dsimp only [KprepX]; ring
    refine ⟨by rw [hrew]; exact hWp_σ_int.const_mul C_mol, ?_⟩
    rw [hrew, integral_const_mul]
    have hCma_pos : 0 < C_mom_a q := hCm_a q
    have hCmm_pos : 0 < C_mom_m q := hCm_m q
    have h1 : C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
        C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by
      calc _ ≤ C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) :=
            mul_le_mul_of_nonneg_left hWp_σ_le hCmol_pos.le
        _ ≤ C_mol * (C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q) :=
            mul_le_mul_of_nonneg_left hWp_le hCmol_pos.le
        _ = C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by rw [add_comm as 1]; ring
    dsimp only [Nprep]
    rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
    exact h1.trans (div_le_div_of_nonneg_right (by
      have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a := by positivity
      linarith only [this]) (by positivity))
  · -- (7) `Kburn` `q`-th time moment
    intro q
    have hKb_int := (hK_mom_a q).2.2.1
    have hKb_le := (hK_mom_a q).2.2.2
    have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
    have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
    have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hKb_σ_int, hKb_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_ca q (fun _ => norm_nonneg _) hKb_int
    obtain ⟨hWb_σ_int, hWb_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_cm q (fun _ => norm_nonneg _) hWb_int
    have hWb_le : (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
          ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
        C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := by
      have hsum_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
          (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
           ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) volume := by
        have hrew : (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
            (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
             ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) =
            fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
            |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by funext T; ring
        rw [hrew]; exact hWp_int.add hWb_int
      refine (integral_mono hWb_int hsum_int fun T => ?_).trans hW_sum_le
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
    have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) =
        fun T : ℝ => 4 * (|T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) +
          |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by
      funext T; dsimp only [Kburn]; ring
    refine ⟨by rw [hrew]; exact (hKb_σ_int.const_mul 4).add hWb_σ_int, ?_⟩
    rw [hrew, integral_add (hKb_σ_int.const_mul 4) hWb_σ_int, integral_const_mul]
    dsimp only [Nburn]
    rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, add_div]
    have h1 : 4 * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
        4 * C_mom_a q * (1 + as) ^ D_N_a / as ^ q := by
      calc _ ≤ 4 * (∫ T : ℝ, |T| ^ q * Real.exp (c_a * as * |T|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) :=
            mul_le_mul_of_nonneg_left hKb_σ_le (by norm_num)
        _ ≤ 4 * (C_mom_a q * (as + 1) ^ D_N_a / as ^ q) :=
            mul_le_mul_of_nonneg_left hKb_le (by norm_num)
        _ = 4 * C_mom_a q * (1 + as) ^ D_N_a / as ^ q := by rw [add_comm as 1]; ring
    have h2 : (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
        C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by
      calc _ ≤ ∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := hWb_σ_le
        _ ≤ C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := hWb_le
        _ = C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by rw [add_comm as 1]; ring
    exact add_le_add h1 h2
  · -- (8) `Kord` `q`-th time moment
    intro q
    have hKo_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) *
        ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) volume := (hK_mom_o q).2.2.1
    have hKo_le := (hK_mom_o q).2.2.2.2.2.2.1
    have hKW_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) *
        ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖) volume := (hK_mom_f q).2.1
    have hKW_le := (hK_mom_f q).2.2.2.2.2.2.2.1
    have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) =
        fun T : ℝ => 4 * (|T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) +
          |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖ := by
      funext T; dsimp only [Kord]; ring
    refine ⟨by rw [hrew]; exact (hKo_int.const_mul 4).add hKW_int, ?_⟩
    rw [hrew, integral_add (hKo_int.const_mul 4) hKW_int, integral_const_mul]
    dsimp only [Nord]
    rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, add_mul, add_div]
    have h1 : 4 * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) ≤
        4 * C_mom_o q * KN_o * (1 + as) ^ DN_o * Ps / as ^ q := by
      calc _ ≤ 4 * (C_mom_o q * (KN_o * (as + 1) ^ DN_o) * Ps / as ^ q) :=
            mul_le_mul_of_nonneg_left hKo_le (by norm_num)
        _ = 4 * C_mom_o q * KN_o * (1 + as) ^ DN_o * Ps / as ^ q := by rw [add_comm as 1]; ring
    have h2 : (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖) ≤
        C_mom_f q * KN_f * (1 + as) ^ DN_f * Ps / as ^ q := by
      calc _ ≤ C_mom_f q * (KN_f * (as + 1) ^ DN_f) * Ps / as ^ q := hKW_le
        _ = C_mom_f q * KN_f * (1 + as) ^ DN_f * Ps / as ^ q := by rw [add_comm as 1]; ring
    exact add_le_add h1 h2
  · -- (9) Joint `(Gu, Gv)` measurability of BOTH `augYNorm` and `‖(·).1‖` (100% literal!)
    intro s₀ s₁ s Gu Gv _ _ hGu_m hGv_m hpair_int
    have hGu_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => Gu t x ^ 2 * gw as x) (Ioi 0) := fun t ht => by
      have hm_t : Measurable (fun x => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu) (t, x)) :=
        hGu_m.comp (measurable_const.prodMk measurable_id)
      have hae : AEStronglyMeasurable (Gu t) (volume.restrict (Ioi 0)) :=
        hm_t.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          dsimp only
          rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]; rfl)
      exact (hpair_int t ht).mono' ((hae.pow 2).mul (continuous_gw as).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos as x).le)
    have hGv_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => Gv t x ^ 2 * gw as x) (Ioi 0) := fun t ht => by
      have hm_t : Measurable (fun x => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv) (t, x)) :=
        hGv_m.comp (measurable_const.prodMk measurable_id)
      have hae : AEStronglyMeasurable (Gv t) (volume.restrict (Ioi 0)) :=
        hm_t.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          dsimp only
          rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]; rfl)
      exact (hpair_int t ht).mono' ((hae.pow 2).mul (continuous_gw as).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos as x).le)
    have hsrc_m : AEStronglyMeasurable (fun t : ℝ =>
        ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ s₁)) :=
      (aestronglyMeasurable_toLpOU_of_measurable ha0 hGu_m hGu_int).prodMk
        (aestronglyMeasurable_toLpOU_of_measurable ha0 hGv_m hGv_int)
    exact aestronglyMeasurable_augYNorm_splitKernel (D := Ds) Ss hP1 C.hM_pos hci hsrc_m

end RepairedKernelDischarges

/-! ### Section 4: Canonical `canonPF'` Bridges for Track R (`Canon5–7`) and Track A (`ActualK5`) -/

section CanonicalTrackRABridges

/-- Canonical `canonPF'` wrapper for Track R `Canon5.pinmodesv4_sigma_canon`:
exposes the exact `σ`, `σD`, `β₀ • deriv σ β₀` derivative and dilation extension bounds on the
canonical profile family `canonPF'` for any `IsPinWeight wPin`. -/
theorem canonPF'_pinmodesv4_sigma {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ (N_σ : PosPoly) (β_min : ℝ), canonBetaMin ν ≤ β_min ∧
      ∀ β₀ (hβ₀ : canonBetaMin ν ≤ β₀), β_min ≤ β₀ →
        let a₀ := refA ν β₀
        let P_b := refP ν β₀
        let D := (canonPF' hL1 hL2 hwPin).coupled β₀ hβ₀
        ∃ δ : ℝ, 0 < δ ∧
          let ψ_s := Canon.psiSdom canonK canonK' ν β₀ D.hν1 D.hν2 D.ha
          let ℓ_a := Canon.ellAdom canonK canonK' ν pocketN0 β₀ D.hν1 D.hν2 D.ha
          let c_s : ℝ → ℂ := fun t => Canon.cDom canonK canonK' wPin ν pocketN0 β₀ D.hν1 D.hν2 D.ha t 0
          let c_a : ℝ → ℂ := fun t => Canon.cDom canonK canonK' wPin ν pocketN0 β₀ D.hν1 D.hν2 D.ha t 1
          let σ := Canon.sigmaDom canonK canonK' wPin ν pocketN0 β₀ D.hν1 D.hν2 D.ha
          let σD := Canon.sigmaD canonK canonK' wPin ν pocketN0 β₀ D.hν1 D.hν2 D.ha
          (∀ t ∈ ball β₀ δ, σ t = c_s t • ψ_s t + c_a t • ℓ_a t) ∧
          DifferentiableAt ℝ σ β₀ ∧ ContinuousAt (deriv σ) β₀ ∧
          β₀ • deriv σ β₀ =
            (β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀) +
            (β₀ • deriv c_a β₀) • ℓ_a β₀ + c_a β₀ • (β₀ • deriv ℓ_a β₀) ∧
          (∀ U₁ U₂ : ouDomain D.ha,
            σ β₀ (-_root_.ThermoBlowup.dilOp D.ha U₁, -_root_.ThermoBlowup.dilOp D.ha U₂) =
              σD (U₁.1, U₂.1)) ∧
          ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ N_σ.eval a₀ / P_b := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hw' : Continuous (deriv wPin) := hwPin.1.continuous_deriv (by norm_num)
  have hwd : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η =>
    (hwPin.1.differentiable (by norm_num) η).hasDerivAt
  obtain ⟨C_σ, D_σ, hCσ0, β_pm, hpm⟩ :=
    Canon.pinmodesv4_sigma_canon canonColdFamily hν1 hν2 (le_refl pocketN0)
      hwPin.1.continuous hw' hwd hwPin.2.1 hwPin.2.2
  refine ⟨PosPoly.oneAddPow C_σ hCσ0 D_σ, max (canonBetaMin ν) β_pm, le_max_left _ _,
    fun β₀ hβ₀ hβ_ge => ?_⟩
  obtain ⟨ha₀, δ, hδ0, _, _, hsig_eq, hdiff, hcont, hderiv, hdil, hbd, _⟩ :=
    hpm β₀ ((le_max_right _ _).trans hβ_ge)
  refine ⟨δ, hδ0, hsig_eq, hdiff, hcont, hderiv, hdil, ?_⟩
  rw [PosPoly.eval_oneAddPow, add_comm 1 (refA ν β₀)]
  exact hbd

/-- Canonical `canonPF'` wrapper for Track R `Canon6.centralenvv4_prepared_canon`:
exposes the prepared-envelope, strip, pin, and hot-decay bounds for the complementary central
parameter derivatives `Canon.MS` and `Canon.MA` on `canonPF'`. -/
theorem canonPF'_centralenvv4_prepared {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (K_g : ℝ) (N_pr : PosPoly) (β_min : ℝ),
      C.M ≤ K_g ∧ 100 ≤ K_g ∧ canonBetaMin ν ≤ β_min ∧
      ∀ β₀ (hβ₀ : canonBetaMin ν ≤ β₀), β_min ≤ β₀ →
        let a := refA ν β₀
        let P_b := refP ν β₀
        let Ps := Canon.Ps canonK canonK' ν β₀
        let D := (canonPF' hL1 hL2 hwPin).coupled β₀ hβ₀
        let WS := Canon.WS canonK canonK' ν β₀ D.hν1 D.hν2 D.ha
        let WA := Canon.WA canonK canonK' ν pocketN0 β₀ D.hν1 D.hν2 D.ha
        let MS := Canon.MS canonK canonK' ν β₀ D.hν1 D.hν2 D.ha
        let MA := Canon.MA canonK canonK' ν pocketN0 β₀ D.hν1 D.hν2 D.ha
        R10.PreparedLow Ps C.H C.Jsp K_g (N_pr.eval a * Ps) (CentralSp.dilPair D.ha WS) ∧
        R10.PreparedLow Ps C.H C.Jsp K_g (N_pr.eval a * Ps) (CentralSp.dilPair D.ha MS) ∧
        ‖MS.1‖ ≤ N_pr.eval a ∧
        ‖Canon.pin canonK canonK' wPin ν β₀ MS.1‖ ≤ N_pr.eval a / P_b ∧
        R10.PreparedLow Ps C.H C.Jsp K_g (N_pr.eval a * Ps) (CentralSp.dilPair D.ha WA) ∧
        R10.PreparedLow Ps C.H C.Jsp K_g (N_pr.eval a * Ps) (CentralSp.dilPair D.ha MA) ∧
        ‖MA.1‖ ≤ N_pr.eval a ∧
        ‖Canon.pin canonK canonK' wPin ν β₀ MA.1‖ ≤ N_pr.eval a / P_b := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨K_g, C_pr, k_pr, hKgM, hKg100, hCpr0, β_ce, hce⟩ :=
    Canon.centralenvv4_prepared_canon canonColdFamily (K_strip := C.M) (H := C.H) (J := C.Jsp)
      hν1 hν2 (le_refl pocketN0) C.hM_pos.le C.hH (by linarith [C.hJsp])
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  refine ⟨K_g, PosPoly.oneAddPow (C_pr + 1) (by positivity) k_pr, max (canonBetaMin ν) β_ce,
    hKgM, hKg100, le_max_left _ _, fun β₀ hβ₀ hβ_ge => ?_⟩
  obtain ⟨ha₀, _, hPs100, _, _, _, _, _, _, hWS_pr, hMS_pr, hMS_n, _, _, hMS_pin, _, _,
    _, _, _, _, hWA_pr, hMA_pr, hMA_n, _, _, hMA_pin, _, _⟩ :=
    hce β₀ ((le_max_right _ _).trans hβ_ge)
  have hle : C_pr * (refA ν β₀ + 1) ^ k_pr ≤ (PosPoly.oneAddPow (C_pr + 1) (by positivity) k_pr).eval (refA ν β₀) := by
    rw [PosPoly.eval_oneAddPow, add_comm 1 (refA ν β₀)]
    exact mul_le_mul_of_nonneg_right (by linarith only) (pow_nonneg (by linarith [((canonPF' hL1 hL2 hwPin).coupled β₀ hβ₀).ha]) k_pr)
  have hP0 : 0 < refP ν β₀ := ((canonPF' hL1 hL2 hwPin).five β₀ hβ₀).hP_pos
  have hPs0 : 0 ≤ Canon.Ps canonK canonK' ν β₀ := by linarith only [hPs100]
  have hmono : ∀ {B₁ B₂ : ℝ} {g : H2Space (refA ν β₀)}, B₁ ≤ B₂ →
      R10.PreparedLow (Canon.Ps canonK canonK' ν β₀) C.H C.Jsp K_g B₁ g →
      R10.PreparedLow (Canon.Ps canonK canonK' ν β₀) C.H C.Jsp K_g B₂ g := by
    intro B₁ B₂ g h12 hg
    obtain ⟨gu, gv, hcu, hcv, hae1, hae2, hstrip, hhot⟩ := hg.exists_rep
    refine ⟨⟨gu, gv, hcu, hcv, hae1, hae2,
        fun x hx => ⟨(hstrip x hx).1.trans h12, (hstrip x hx).2.trans h12⟩,
        fun x hx0 hxg => (hhot x hx0 hxg).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (by positivity))
            (Real.rpow_nonneg (by linarith) _))⟩,
      hg.hnorm_fst.trans (div_le_div_of_nonneg_right h12 (Real.sqrt_nonneg _)),
      hg.hnorm_snd.trans (div_le_div_of_nonneg_right h12 (Real.sqrt_nonneg _))⟩
  exact ⟨hmono (mul_le_mul_of_nonneg_right hle hPs0) hWS_pr,
    hmono (mul_le_mul_of_nonneg_right hle hPs0) hMS_pr,
    hMS_n.trans hle,
    hMS_pin.trans (div_le_div_of_nonneg_right hle hP0.le),
    hmono (mul_le_mul_of_nonneg_right hle hPs0) hWA_pr,
    hmono (mul_le_mul_of_nonneg_right hle hPs0) hMA_pr,
    hMA_n.trans hle,
    hMA_pin.trans (div_le_div_of_nonneg_right hle hP0.le)⟩

set_option maxHeartbeats 1600000 in
/-- Canonical `canonPF'` wrapper for Track R `Canon6b.mixedreactv4_theorem_canon`:
exposes the exact mixed reaction factorization `L_t - L_s = (a_t - a_s)(-D) + (μ_t - μ_s) Π_u + C_{r,s} h`
and `‖h‖ ≤ N(a_s) |t - s|` for `Canon.MS_in_s` and `Canon.MA_in_s` on `canonPF'`. -/
theorem canonPF'_mixedreactv4 {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    ∃ (N_M N_n : PosPoly) (β_min : ℝ), canonBetaMin ν ≤ β_min ∧
      ∀ s t : ℝ, β_min ≤ Real.exp s → β_min ≤ Real.exp t →
        |Canon.a canonK canonK' ν (Real.exp t) - Canon.a canonK canonK' ν (Real.exp s)| ≤ 1 →
        let βs := Real.exp s
        let βt := Real.exp t
        let as := Canon.a canonK canonK' ν βs
        let at' := Canon.a canonK canonK' ν βt
        let Pr_s := Canon.prof canonK canonK' ν βs
        let Pr_t := Canon.prof canonK canonK' ν βt
        ∃ (ha_s : 0 < as) (ha_t : 0 < at') (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
          let MS_s := Canon.MS_in_s canonK canonK' ν s t hν1 hν2.le ha_s ha_t
          let MA_s := Canon.MA_in_s canonK canonK' ν pocketN0 s t hν1 hν2.le ha_s ha_t
          let hS := Canon.hMixedS canonK canonK' ν s t hν1 hν2.le ha_s ha_t
          let hA := Canon.hMixedA canonK canonK' ν pocketN0 s t hν1 hν2.le ha_s ha_t
          ‖hS‖ ≤ N_M.eval as * |t - s| ∧
          ‖MS_s.1‖ + ‖-dilProd ha_s MS_s‖ ≤ N_n.eval as ∧
          Wave2.coupledOpFixedSpace ha_s hν1 hν2.le Pr_t at' MS_s - Pr_s.L ha_s hν1 hν2.le MS_s =
            ((at' - as : ℝ) : ℂ) • (-dilProd ha_s MS_s) +
            ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (MS_s.1.1, (0 : Lp ℂ 2 (ouMeasure as))) +
            R10.burnSource (a := as) ν Pr_s hS ∧
          ‖hA‖ ≤ N_M.eval as * |t - s| ∧
          ‖MA_s.1‖ + ‖-dilProd ha_s MA_s‖ ≤ N_n.eval as ∧
          Wave2.coupledOpFixedSpace ha_s hν1 hν2.le Pr_t at' MA_s - Pr_s.L ha_s hν1 hν2.le MA_s =
            ((at' - as : ℝ) : ℂ) • (-dilProd ha_s MA_s) +
            ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (MA_s.1.1, (0 : Lp ℂ 2 (ouMeasure as))) +
            R10.burnSource (a := as) ν Pr_s hA := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨C, C_n, β₁, D_M, hC0, hCn0, _, hmr⟩ :=
    Canon.mixedreactv4_theorem_canon canonColdFamily hν1 hν2 (le_refl pocketN0) le_rfl
  refine ⟨PosPoly.oneAddPow C hC0 D_M, PosPoly.oneAddPow C_n hCn0 D_M, max (canonBetaMin ν) β₁,
    le_max_left _ _, fun s t hs ht hda => ?_⟩
  obtain ⟨ha_s, ha_t, _, _, _, hhS_bd, hfacS, hMS_n, _, _, _, hhA_bd, hfacA, hMA_n, _⟩ :=
    hmr s t ((le_max_right _ _).trans hs) ((le_max_right _ _).trans ht) hda
  refine ⟨ha_s, ha_t, hν1, hν2,
    by rw [PosPoly.eval_oneAddPow, add_comm 1 (Canon.a canonK canonK' ν (Real.exp s))]; exact hhS_bd,
    by rw [PosPoly.eval_oneAddPow, add_comm 1 (Canon.a canonK canonK' ν (Real.exp s))]; exact hMS_n,
    hfacS,
    by rw [PosPoly.eval_oneAddPow, add_comm 1 (Canon.a canonK canonK' ν (Real.exp s))]; exact hhA_bd,
    by rw [PosPoly.eval_oneAddPow, add_comm 1 (Canon.a canonK canonK' ν (Real.exp s))]; exact hMA_n,
    hfacA⟩

/-- Canonical `canonPF'` wrapper for Track R `Canon7.driftsourcev4_fuel_canon` on `canonPF'`. -/
theorem canonPF'_driftsourcev4_fuel {ν ρ M A : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ (Cout Dout β_min : ℝ), 0 ≤ Cout ∧ 0 ≤ Dout ∧ canonBetaMin ν ≤ β_min ∧
      ∀ β, canonBetaMin ν ≤ β → β_min ≤ β →
        ∃ (ha : 0 < refA ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
          let a := refA ν β
          let Ps := Canon.Ps canonK canonK' ν β
          let Pr := Canon.prof canonK canonK' ν β
          let Φ := Canon.fuelRes canonK canonK' ν β hν1 hν2.le ha
          let gS := Canon.dilUS canonK canonK' ν β hν1 hν2.le ha
          let gA := Canon.dilUA canonK canonK' ν β hν1 hν2.le ha
          ∀ z : ℂ, ‖z‖ = ρ * a →
            z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
            ‖Φ z gS‖ ≤ Cout * a ^ Dout ∧
            (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (Φ z gS) x‖ ≤ Cout * a ^ Dout / Ps) ∧
            (∀ x ≥ 2, ‖ouRep ha (Φ z gS) x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2) ∧
            ‖Φ z gA‖ ≤ Cout * a ^ Dout ∧
            (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (Φ z gA) x‖ ≤ Cout * a ^ Dout / Ps) ∧
            (∀ x ≥ 2, ‖ouRep ha (Φ z gA) x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨Cout, Dout, hC0, hD0, β_ds, hds⟩ :=
    Canon.driftsourcev4_fuel_canon canonColdFamily hν1 hν2 hρ0 hρ1 hM hA
  refine ⟨Cout, Dout, max (canonBetaMin ν) β_ds, hC0, hD0, le_max_left _ _, fun β _ hβ_ge => ?_⟩
  obtain ⟨ha, hspec⟩ := hds β ((le_max_right _ _).trans hβ_ge)
  obtain ⟨_, _, hres⟩ := hspec ha
  exact ⟨ha, hν1, hν2, fun z hz => by
    obtain ⟨h1, h2, h3, _, h5, h6, h7, _, h9⟩ := hres z hz
    exact ⟨h1, h2, h3, h5, h6, h7, h9⟩⟩

/-- Canonical `canonPF'` wrapper for Track A `ActualK5.artificialv4_impulse_actual`:
gives the exact artificial impulse bounds (`artificialv4:k`, `:W`, `:moment`, `:point`) at
frozen rate `ϖ = refP ν β` on both canonical central modes `Canon.phiS` and `Canon.phiA`. -/
theorem canonPF'_artificialv4_impulse {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (N : PosPoly) (β_min : ℝ), canonBetaMin ν ≤ β_min ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), β_min ≤ β →
        let a := Actual.famA canonK canonK' ν β
        let P := Actual.famP canonK canonK' ν β
        let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
        let ha : 0 < a := D.ha
        let hP0 : 0 < P := ((canonPF' hL1 hL2 hwPin).five β hβ).hP_pos
        let φ : Fin 2 → (ouDomain ha).prod (ouDomain ha) :=
          ![Canon.phiS canonK canonK' ν β D.hν1 D.hν2 ha,
            Canon.phiA canonK canonK' ν β D.hν1 D.hν2 ha]
        ∀ i : Fin 2,
          ∃ hφ_dom : R10.pairFormDomain ha (φ i).1,
            let φY := Actual.toY0 (M := C.M) ha (Actual.prof canonK canonK' ν β) hP0 (φ i).1 hφ_dom
            let c_φ := Actual.pinY0 canonK canonK' ν β C.M wPin φY
            let χ_φ := φY - c_φ • Actual.FaY0 canonK canonK' ν β C.M
            let W := Wave2.impulseW P a c_φ χ_φ (Actual.FaY0 canonK canonK' ν β C.M)
            let k := Wave2.impulseK P a c_φ
            let k' := Wave2.impulseK' P a c_φ
            Actual.Aart canonK canonK' ν β ha D.hν1 D.hν2 (φ i) = -(a : ℂ) • (φ i).1 ∧
            (∀ t : ℝ, 0 ≤ t →
              ‖W t‖ + ‖k t‖ + ‖k' t‖ ≤
                (9 * (1 + a) * (N.eval a) ^ 2 / P) * Real.exp (-(a * t)) +
                (8 * (N.eval a) ^ 2) * Real.exp (-(P * t))) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨KN, DN, β_imp, hKN1, himp⟩ :=
    Actual.artificialv4_impulse_actual canonColdFamily hν1 hν2 C.hM_pos
      (c₁ := 1) (c₂ := 1) one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  refine ⟨PosPoly.oneAddPow KN (by linarith only [hKN1]) DN, max (canonBetaMin ν) β_imp,
    le_max_left _ _, fun β hβ hβ_ge => ?_⟩
  obtain ⟨_, _, _, _, h2aP, hmode⟩ := himp β ((le_max_right _ _).trans hβ_ge)
  dsimp only
  intro i
  obtain ⟨hφ_dom, hAart, _, hϖ⟩ := hmode i
  obtain ⟨_, _, hpt, _, _⟩ := hϖ (Actual.famP canonK canonK' ν β) h2aP
    (by rw [one_mul]) (by rw [one_mul])
  refine ⟨hφ_dom, hAart, fun t ht => ?_⟩
  have h1 := hpt t ht
  rw [PosPoly.eval_oneAddPow, add_comm 1 (Actual.famA canonK canonK' ν β)]
  exact h1.trans_eq (by ring)

end CanonicalTrackRABridges

end ThermoBlowup.Dyn.PF
