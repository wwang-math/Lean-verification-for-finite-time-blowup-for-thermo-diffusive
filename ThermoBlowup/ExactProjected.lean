/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:projected`: the exact projected, filtered and divided equations

* `ChartOK.eps_cont`: the growth rate `ε = e + Aμ` is continuous on the closed chart interval;
* `pinFnAt_sub_mul`, `pinFnAt_Fa`: linearity of the pin and `ℓF_a = 1`;
* `artOp_of_central_zero`: `𝒜V = 𝓛V` if `ΠV = 0`;
* **`fimiv7_projected_family`**: Lemma `fimiv7:projected` for the constructed profile family along the chart
  of the physical solution.
-/
import ThermoBlowup.ExactModal

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- **The growth rate `ε = e + Aμ` is continuous on the chart interval.** -/
theorem chart_eps_cont {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) := by
  obtain ⟨β₁, ⟨hA, hM, -⟩, -⟩ := scale_locally_bounded hν
  refine ⟨max β₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H
  have hρ0 : (0 : ℝ) < ρ := by
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith
  have hb : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t ∧ 1 < y.β t ∧ 0 < y.β t := fun t ht => by
    have h1 := (H.largeI t ht).1
    have h2 := (le_max_right β₁ 2).trans_lt h1
    exact ⟨(le_max_left _ _).trans_lt h1, by linarith, by linarith⟩
  have cβ := H.ctx.cont_β
  have cK := H.ctx.cont_K
  have ch := H.ctx.cont_h
  have cA : ContinuousOn (fun s => (y.state s).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ch)
  have ca : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) :=
    hA.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cμ : ContinuousOn (fun s => refMu ν (y.β s)) (Icc s₀ s₁) :=
    hM.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cB : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ s₁) := by
    intro s hs
    have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 (H.largeI s hs).2.1
    show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ pExp ρ) (Icc s₀ s₁) s
    exact ((cβ s hs).div (continuousWithinAt_const.mul (cK s hs)) hρK.ne').rpow_const
      (Or.inl (div_pos (hb s hs).2.2 hρK).ne')
  have cW : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    exact continuousWithinAt_const.add (continuousWithinAt_const.div
      ((cβ s hs).log (hb s hs).2.2.ne') (Real.log_pos (hb s hs).2.1).ne')
  have hden : ∀ s ∈ Icc s₀ s₁, pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 := by
    intro s hs
    have h1 := (H.largeI s hs).2.2
    have h2 := calWdot_pos (hb s hs).2.1
    exact ne_of_gt (by show 0 < pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s); linarith)
  have cE : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) :=
    (cA.mul ((continuousOn_const.mul ca).sub ((continuousOn_const.mul cB).mul cμ))).div
      ((continuousOn_const.mul cB).sub cW) hden
  exact cE.add (cA.mul cμ)

/-! ### The pin -/

/-- **The pin is linear and `ℓF_a = 1`** on continuous functions near `x = 1`. -/
theorem pin_linear {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ β₁ : ℝ, ∀ β, β₁ < β →
      (∀ (c : ℝ) (u u' v v' : ℝ → ℝ), ContinuousOn v (Icc (1 / 2) 2) → ContinuousOn v' (Icc (1 / 2) 2) →
        pinFnAt ω ν β (fun x => u x + c * u' x) (fun x => v x + c * v' x) =
          pinFnAt ω ν β u v + c * pinFnAt ω ν β u' v') ∧
      pinFnAt ω ν β (refFaU ν β) (refFaV ν β) = 1 := by
  obtain ⟨β₁, L, -, h1, -, h2⟩ := pin_family_C1 hν hω
  refine ⟨β₁, fun β hβ => ⟨fun c u u' v v' hv hv' => ?_, ?_⟩⟩
  · have hs : ContinuousOn (fun x => v x + c * v' x) (Icc (1 / 2) 2) := hv.add (continuousOn_const.mul hv')
    rw [h2 β hβ _ _ hs, h2 β hβ _ _ hv, h2 β hβ _ _ hv']
    have e : resK (1 / 2) 2 (fun x => v x + c * v' x) = resK (1 / 2) 2 v + c • resK (1 / 2) 2 v' := by
      ext x
      rw [resK_apply hs]
      show _ = resK (1 / 2) 2 v x + c * resK (1 / 2) 2 v' x
      rw [resK_apply hv, resK_apply hv']
    rw [e, map_add, map_smul, smul_eq_mul]
  · exact div_self (h1 β hβ).2.1

/-! ### The artificial generator on the complementary range -/

/-- **`𝒜V = 𝓛V` whenever `ΠV = 0`.** -/
theorem artOp_of_central_zero {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (V : (ouDomain D.ha).prod (ouDomain D.ha)) (h0 : S.projCentral (V : H2Space a) = 0) :
    S.artOp V = D.linOp V := by
  have hRc := D.hres_diff.continuousOn.mono S.hcentralCirc
  obtain ⟨hPD, hPT⟩ := rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc hRc (V : H2Space a)
  have h1 : (⟨rieszP D.res 0 S.centralRad (V : H2Space a), hPD⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      0 := Subtype.ext h0
  rw [h1, map_zero] at hPT
  have e : S.artOp V = D.linOp V +
      artificialPerturb D.res 0 S.centralRad (a : ℂ) (V : H2Space a) := rfl
  rw [e]
  have h2 : artificialPerturb D.res 0 S.centralRad (a : ℂ) (V : H2Space a) = 0 := by
    unfold artificialPerturb
    show -(((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res (fun z => z) 0 S.centralRad) (V : H2Space a) +
      (a : ℂ) • rieszP D.res 0 S.centralRad (V : H2Space a)) = 0
    have h3 : rieszP D.res 0 S.centralRad (V : H2Space a) = 0 := h0
    rw [h3, smul_zero, add_zero]
    have h4 := hPT.symm
    simpa using h4
  rw [h2, add_zero]

/-! ### Continuity of the fields near `x = 1` -/

/-- The temperature components of `R` and `F_a` are continuous on `[1/2, 2]`. -/
theorem rem_contOn (h : IsNamed PF lam) : ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ}
    {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
    ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s),
      ContinuousOn ((y.state s).remRv PF ρ χ F T h₀) (Ici 0) ∧
        ContinuousOn (refFaV ν (y.β s)) (Ici 0) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := aug_classical
  obtain ⟨β₂, h2⟩ := h.columns_classical
  obtain ⟨β₃, h3⟩ := refFa_classical
  refine ⟨max βmin (max β₁ (max β₂ β₃)), le_max_left _ _, ?_⟩
  intro ρ R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀
  have hb := (H.large s hs).1
  simp only [max_lt_iff] at hb
  obtain ⟨-, b1, b2, b3⟩ := hb
  obtain ⟨-, v₁, v₂, c1⟩ := h1 ν hνI H.cut H.ctx s hs b1.le
  obtain ⟨-, w₁, w₂, c2⟩ := h3 (y.β s) b3.le ν hνI
  have d1 := (h2 (y.β s) h₀ b2.le .weak).2.cont0
  have d2 := (h2 (y.β s) h₀ b2.le .amp).2.cont0
  exact ⟨(c1.cont0.sub (continuousOn_const.mul d1)).sub (continuousOn_const.mul d2), c2.cont0⟩

set_option maxHeartbeats 1000000 in
/-- **Lemma `fimiv7:projected` (Exact projected evolution)** for the constructed profile family, along the
chart of the physical solution. In a `C¹` normalization `G` of the modes, with the parameter derivatives
`φ̇_i ∈ 𝒟₀`, `ψ̇_i ∈ (X²)^*`, `M_i = Qφ̇_i`, `𝒢_U` the source of `(fimiv7:Uequation)`,
`H^♮ = Q𝒢_U − eΣ_iφ_iψ̇_i(R) − eΣ_iq_iM_i` (`i ∈ {s, amp}`), `J(s₀) = 1`, `J'/J = ε`: at every interior time,
in `X²_{β(s)}`,

* `R' = (𝓛_β + ε)R + H^♮`, and `k' = P(ℓR − k) = PℓW`;
* `R̄' = 𝒜R̄ + J⁻¹H^♮` and `k̄' = PℓW̄ − εk̄` for `R̄ = R/J`, `k̄ = k/J`, `W̄ = W/J`. -/
theorem fimiv7_projected_family (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, HasDerivAt y.k ((y.state s).phik PF ρ χ F T hβ) s) →
      y.factorJ ν ρ s₀ s₀ = 1 ∧
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s) (Hn : H2Space (refA ν (y.β s))),
        Hn = G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
          (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) →
        HasDerivAt (y.factorJ ν ρ s₀) ((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s) s ∧
        0 < y.factorJ ν ρ s₀ s ∧
        (∃ hm : remCurve PF ρ χ F T y (refA ν (y.β s)) s ∈
            (ouDomain (PF.coupled (y.β s) h₀).ha).prod (ouDomain (PF.coupled (y.β s) h₀).ha),
          HasDerivAt (remCurve PF ρ χ F T y (refA ν (y.β s)))
            ((PF.coupled (y.β s) h₀).linOp ⟨_, hm⟩ +
              (((y.state s).eps ν ρ : ℝ) : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) s + Hn) s) ∧
        (HasDerivAt y.k (Dyn.refP ν (y.β s) * (pinFnAt ω ν (y.β s) ((y.state s).remRu PF ρ χ F T h₀)
            ((y.state s).remRv PF ρ χ F T h₀) - y.k s)) s ∧
          Dyn.refP ν (y.β s) * (pinFnAt ω ν (y.β s) ((y.state s).remRu PF ρ χ F T h₀)
              ((y.state s).remRv PF ρ χ F T h₀) - y.k s) =
            Dyn.refP ν (y.β s) * pinFnAt ω ν (y.β s) ((y.state s).filtWu PF ρ χ F T h₀)
              ((y.state s).filtWv PF ρ χ F T h₀)) ∧
        (∃ hm : ((y.factorJ ν ρ s₀ s)⁻¹ : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) s ∈
            (ouDomain (PF.coupled (y.β s) h₀).ha).prod (ouDomain (PF.coupled (y.β s) h₀).ha),
          HasDerivAt (fun t => ((y.factorJ ν ρ s₀ t)⁻¹ : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) t)
            ((PF.five (y.β s) h₀).artOp ⟨_, hm⟩ + ((y.factorJ ν ρ s₀ s)⁻¹ : ℂ) • Hn) s) ∧
        HasDerivAt (fun t => y.k t / y.factorJ ν ρ s₀ t)
          (Dyn.refP ν (y.β s) * pinFnAt ω ν (y.β s)
              (fun x => (y.state s).filtWu PF ρ χ F T h₀ x / y.factorJ ν ρ s₀ s)
              (fun x => (y.state s).filtWv PF ρ χ F T h₀ x / y.factorJ ν ρ s₀ s) -
            (y.state s).eps ν ρ * (y.k s / y.factorJ ν ρ s₀ s)) s := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.rem_evolution h G hρ
  obtain ⟨β₂, -, h2⟩ := chart_eps_cont hνI hρ
  obtain ⟨β₃, h3⟩ := pin_linear hνI PF.hwPin
  obtain ⟨β₄, -, h4⟩ := rem_contOn h
  refine ⟨max (max β₁ β₂) (max β₃ β₄), hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H Hk
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H2 := H.mono ((le_max_right β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H3 := H.mono ((le_max_left β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  have H4 := H.mono ((le_max_right β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  obtain ⟨j0, j1, -, j2⟩ := factorJ_spec (h2 H2)
  refine ⟨j0, fun s hs h₀ Hn hHn => ?_⟩
  have hb : G.βs < y.β s := hβ₁.trans_lt (H1.large s hs).1
  obtain ⟨hm, dR, hz, -⟩ := h1 H1 s hs h₀
  rw [← hHn] at dR
  have dJ := (j2 s hs).2
  have hJ := j1 s
  obtain ⟨J, hJe⟩ : ∃ J, J = y.factorJ ν ρ s₀ s := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (y.state s).eps ν ρ := ⟨_, rfl⟩
  have hJ' : J ≠ 0 := by rw [hJe]; exact hJ.ne'
  -- the pin
  obtain ⟨l1, l2⟩ := h3 (y.β s) (H3.large s hs).1
  obtain ⟨c1, c2⟩ := h4 H4 s hs h₀
  have sub : Icc (1 / 2 : ℝ) 2 ⊆ Ici 0 := fun x hx => le_trans (by norm_num) hx.1
  have eW : pinFnAt ω ν (y.β s) ((y.state s).filtWu PF ρ χ F T h₀) ((y.state s).filtWv PF ρ χ F T h₀) =
      pinFnAt ω ν (y.β s) ((y.state s).remRu PF ρ χ F T h₀) ((y.state s).remRv PF ρ χ F T h₀) - y.k s := by
    have e := l1 (-y.k s) ((y.state s).remRu PF ρ χ F T h₀) (refFaU ν (y.β s))
      ((y.state s).remRv PF ρ χ F T h₀) (refFaV ν (y.β s)) (c1.mono sub) (c2.mono sub)
    rw [l2, mul_one] at e
    have e2 : pinFnAt ω ν (y.β s) ((y.state s).filtWu PF ρ χ F T h₀) ((y.state s).filtWv PF ρ χ F T h₀) =
        pinFnAt ω ν (y.β s) (fun x => (y.state s).remRu PF ρ χ F T h₀ x + -y.k s * refFaU ν (y.β s) x)
          (fun x => (y.state s).remRv PF ρ χ F T h₀ x + -y.k s * refFaV ν (y.β s) x) := by
      congr 1
      · funext x
        show (y.state s).remRu PF ρ χ F T h₀ x - y.k s * refFaU ν (y.β s) x = _
        ring
      · funext x
        show (y.state s).remRv PF ρ χ F T h₀ x - y.k s * refFaV ν (y.β s) x = _
        ring
    rw [e2, e]; ring
  have cW : ContinuousOn ((y.state s).filtWv PF ρ χ F T h₀) (Icc (1 / 2) 2) :=
    (c1.mono sub).sub (continuousOn_const.mul (c2.mono sub))
  have dk : HasDerivAt y.k (Dyn.refP ν (y.β s) * (pinFnAt ω ν (y.β s) ((y.state s).remRu PF ρ χ F T h₀)
      ((y.state s).remRv PF ρ χ F T h₀) - y.k s)) s := Hk s hs h₀
  -- division by `J`
  have dJi : HasDerivAt (fun t => ((y.factorJ ν ρ s₀ t)⁻¹ : ℂ)) (-(ε : ℂ) * (J : ℂ)⁻¹) s := by
    have d1 : HasDerivAt (fun t => ((y.factorJ ν ρ s₀ t : ℝ) : ℂ)) ((ε * J : ℝ) : ℂ) s := by
      rw [hε, hJe]; exact dJ.ofReal_comp
    have hJc : ((y.factorJ ν ρ s₀ s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
    refine (d1.inv hJc).congr_deriv ?_
    rw [← hJe]
    have : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ'
    push_cast
    field_simp
  refine ⟨dJ, hJ, ⟨hm, dR⟩, ⟨dk, by rw [eW]⟩, ⟨Submodule.smul_mem _ _ hm, ?_⟩, ?_⟩
  · -- the divided field equation
    have d2 := dJi.smul dR
    refine d2.congr_deriv ?_
    have hcz : (PF.five (y.β s) h₀).projCentral (((J : ℂ)⁻¹) • remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
        0 := by
      have e1 := G.projComp_eq h₀ hb (remCurve PF ρ χ F T y (refA ν (y.β s)) s)
      have z1 := hz .weak (by simp [centralModes])
      have z2 := hz .amp (by simp [centralModes])
      rw [z1, z2, zero_smul, zero_smul, sub_zero, sub_zero] at e1
      have e2 : remCurve PF ρ χ F T y (refA ν (y.β s)) s -
          (PF.five (y.β s) h₀).projCentral (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
          remCurve PF ρ χ F T y (refA ν (y.β s)) s := e1
      rw [map_smul, sub_eq_self.mp e2, smul_zero]
    rw [← hJe]
    have e3 := artOp_of_central_zero (PF.five (y.β s) h₀)
      ⟨((J : ℂ)⁻¹) • remCurve PF ρ χ F T y (refA ν (y.β s)) s, Submodule.smul_mem _ _ hm⟩ hcz
    rw [e3]
    have e4 : (⟨((J : ℂ)⁻¹) • remCurve PF ρ χ F T y (refA ν (y.β s)) s, Submodule.smul_mem _ _ hm⟩ :
        (ouDomain (PF.coupled (y.β s) h₀).ha).prod (ouDomain (PF.coupled (y.β s) h₀).ha)) =
        ((J : ℂ)⁻¹) • ⟨remCurve PF ρ χ F T y (refA ν (y.β s)) s, hm⟩ := rfl
    rw [e4, map_smul, ← hε]
    module
  · -- the divided filter equation
    have d3 := dk.div dJ hJ.ne'
    refine d3.congr_deriv ?_
    rw [← hJe, ← hε]
    have e5 : pinFnAt ω ν (y.β s) (fun x => (y.state s).filtWu PF ρ χ F T h₀ x / J)
        (fun x => (y.state s).filtWv PF ρ χ F T h₀ x / J) =
        pinFnAt ω ν (y.β s) ((y.state s).filtWu PF ρ χ F T h₀) ((y.state s).filtWv PF ρ χ F T h₀) / J := by
      have e6 := l1 (J⁻¹ - 1) ((y.state s).filtWu PF ρ χ F T h₀) ((y.state s).filtWu PF ρ χ F T h₀)
        ((y.state s).filtWv PF ρ χ F T h₀) ((y.state s).filtWv PF ρ χ F T h₀) cW cW
      have e7 : ∀ t : ℝ, t + (J⁻¹ - 1) * t = t / J := fun t => by rw [div_eq_mul_inv]; ring
      simp only [e7] at e6
      exact e6
    rw [e5, eW]
    field_simp

end ThermoBlowup.Exact
