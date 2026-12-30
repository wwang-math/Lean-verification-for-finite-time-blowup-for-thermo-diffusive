/-
Copyright (c) 2026. All rights reserved.

# The exact modal equations and the projected evolution along the chart

* `SmoothModes.coef`: the coefficients `q_i = ψ_i(U)` of all five modes in a `C¹` normalization;
* **`SmoothModes.coef_deriv`**: `q_i' = (λ_i + ε)q_i + ψ_i(𝒢_U) + eψ̇_i(U)` along the chart;
* `remCurve`: `R = QU` read in a fixed Gaussian space;
* **`SmoothModes.rem_evolution`**: equation `(fimiv7:Req)`,
  `R' = (𝓛_β + ε)R + Q𝒢_U − eΣφ_iψ̇_i(R) − eΣq_iQφ̇_i`.
-/
import ThermoBlowup.ExactEvolution

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The real value of a functional on `X²` at a pair of real functions. -/
noncomputable def rv {a : ℝ} (f : H2Space a →L[ℂ] ℂ) (u v : ℝ → ℝ) : ℝ := (f (toX2 a u v)).re

open Classical in
/-- **The coefficient `q_i = ψ_i(U)` of the field `U = V + bF_a`** at time `t`, in the normalization `G`. -/
noncomputable def SmoothModes.coef (G : SmoothModes PF lam) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (i : ModeIdx) (t : ℝ) : ℝ :=
  if ht : βmin ≤ y.β t then (G.g i (y.β t))⁻¹ * (y.state t).modeQ PF ρ χ F T ht i else 0

/-- The augmented field lies in every Gaussian space. -/
lemma aug_memLp : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
    ∀ {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → ∀ b : ℝ, 0 < b →
      MemLp (fun x => (((y.state s).augUu ν ρ χ F x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => (((y.state s).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨β₁, h1⟩ := aug_classical
  refine ⟨β₁, fun ν hν R χ hχ ρ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ b hb => ?_⟩
  obtain ⟨⟨u₁, u₂, c1⟩, v₁, v₂, c2⟩ := h1 ν hν hχ hctx s hs hβ
  exact ⟨memLp_complex (c1.memLp0 hb), memLp_complex (c2.memLp0 hb)⟩

/-- The standing hypotheses on a chart interval `[s₀, s₁]`: the chart context of a physical solution, a
continuous phase velocity `h'` in the interior, and parameters past the threshold `β₁`, with `K > 0` and
`2𝒲̇ ≤ pB` (Section `rc9:local`). -/
structure ChartOK (ν : ℝ) (ρ : ℕ) (β₁ R : ℝ) (χ F₀ T₀ : ℝ → ℝ) (τmax : ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  cut : IsPhysCutoff R χ
  ctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁
  dh : ContinuousOn (deriv y.h) (Ioo s₀ s₁)
  largeI : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
    2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)

lemma ChartOK.large {ρ : ℕ} {β₁ R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (H : ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁) :
    ∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
      2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) :=
  fun t ht => H.largeI t (Ioo_subset_Icc_self ht)

lemma ChartOK.mono {ρ : ℕ} {β₁ β₂ R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (H : ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁) (h : β₂ ≤ β₁) :
    ChartOK ν ρ β₂ R χ F₀ T₀ τmax F T y s₀ s₁ :=
  ⟨H.cut, H.ctx, H.dh, fun t ht => ⟨h.trans_lt (H.largeI t ht).1, (H.largeI t ht).2⟩⟩

lemma ChartOK.contβ {ρ : ℕ} {β₁ R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (H : ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ}
    (hs : s ∈ Ioo s₀ s₁) : ContinuousAt y.β s := (H.ctx.dβ s hs).continuousAt

/-- Near an interior time the coefficient is the value of the moving functional on the fixed space. -/
theorem SmoothModes.coef_eq (G : SmoothModes PF lam) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s) (i : ModeIdx), ∀ᶠ t in 𝓝 s,
        ((G.coef ρ χ F T y i t : ℝ) : ℂ) = G.Ψ i (y.β s) h₀ (y.β t)
          (toX2 (refA ν (y.β s)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := aug_memLp
  refine ⟨max G.βs β₁, le_max_left _ _, ?_⟩
  intro ρ R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ i
  have hb : G.βs < y.β s := (le_max_left _ _).trans_lt (H.large s hs).1
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  filter_upwards [(H.contβ hs).eventually (G.Ψ_rep i (y.β s) h₀ hb), isOpen_Ioo.mem_nhds hs] with t q1 q2
  have hbt := (H.large t q2).1
  have ht : βmin ≤ y.β t := G.hβs.trans ((le_max_left _ _).trans hbt.le)
  have hat := (PF.coupled (y.β t) ht).ha
  have hm := h1 ν hνI H.cut H.ctx t q2 ((le_max_right _ _).trans hbt.le)
  obtain ⟨m1, m2⟩ := hm _ ha₀
  obtain ⟨m3, m4⟩ := hm _ hat
  rw [q1 ht _ _ (sameFn_toX2 m1 m2 m3 m4), psi_toX2_real]
  unfold SmoothModes.coef
  rw [dite_eq_left ht]
  push_cast
  rfl

/-- **The exact modal equations** along the chart of the physical solution, for all five modes:
`q_i' = (λ_i + ε)q_i + ψ_i(𝒢_U) + eψ̇_i(U)`, `q_i = ψ_i(U)`. -/
theorem SmoothModes.coef_deriv (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s) (i : ModeIdx),
        G.coef ρ χ F T y i s = rv (G.psi i h₀) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) ∧
        ((G.coef ρ χ F T y i s : ℝ) : ℂ) = G.psi i h₀ (toX2 (refA ν (y.β s))
          ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) ∧
        HasDerivAt (fun t => ((G.coef ρ χ F T y i t : ℝ) : ℂ))
          (((lam i (y.β s) + (y.state s).eps ν ρ : ℝ) : ℂ) * ((G.coef ρ χ F T y i s : ℝ) : ℂ) +
            G.psi i h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s)) +
            (((y.state s).speedE ν ρ : ℝ) : ℂ) * G.psiDot i h₀ (toX2 (refA ν (y.β s))
              ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T))) s ∧
        HasDerivAt (G.coef ρ χ F T y i)
          ((lam i (y.β s) + (y.state s).eps ν ρ) * G.coef ρ χ F T y i s +
            rv (G.psi i h₀) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
            (y.state s).speedE ν ρ * rv (G.psiDot i h₀) ((y.state s).augUu ν ρ χ F)
              ((y.state s).augUv ν ρ χ T)) s := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := G.coef_eq
  obtain ⟨β₂, -, h2⟩ := aug_field_evolution hνI hρ
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ i
  have H1 := H.mono (le_max_left β₁ β₂)
  have H2 := H.mono (le_max_right β₁ β₂)
  have hb : G.βs < y.β s := hβ₁.trans_lt (H1.large s hs).1
  have hev := h1 H1 s hs h₀ i
  obtain ⟨-, -, hm, dU⟩ := h2 H2.cut H2.ctx H2.dh H2.large s hs (PF.coupled (y.β s) h₀)
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  have hdom : (⟨_, hm⟩ : (ouDomain ha₀).prod (ouDomain ha₀)) =
      dom0ToDom ha₀ (dom0OfDom ha₀ ⟨_, hm⟩) := (dom0ToDom_dom0OfDom ha₀ _).symm
  have hval : ((G.coef ρ χ F T y i s : ℝ) : ℂ) = G.psi i h₀ (toX2 (refA ν (y.β s))
      ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) := hev.self_of_nhds
  -- the moving functional
  have dβ : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := H.ctx.dβ s hs
  have dΨ : HasDerivAt (fun t => G.Ψ i (y.β s) h₀ (y.β t))
      ((y.β s * (y.state s).speedE ν ρ) • deriv (G.Ψ i (y.β s) h₀) (y.β s)) s :=
    HasDerivAt.scomp s (G.hasDerivAt_Ψ i h₀ hb) dβ
  have d1 := (hasDerivAt_clm_apply dΨ dU).congr_of_eventuallyEq hev
  have e1 : ∀ V, ((y.β s * (y.state s).speedE ν ρ) • deriv (G.Ψ i (y.β s) h₀) (y.β s)) V =
      (((y.state s).speedE ν ρ : ℝ) : ℂ) * G.psiDot i h₀ V := by
    intro V
    unfold SmoothModes.psiDot
    show (y.β s * (y.state s).speedE ν ρ) • (deriv (G.Ψ i (y.β s) h₀) (y.β s) V) =
      (((y.state s).speedE ν ρ : ℝ) : ℂ) * (((y.β s : ℝ) : ℂ) * deriv (G.Ψ i (y.β s) h₀) (y.β s) V)
    rw [Complex.real_smul]; push_cast; ring
  have e2 : G.psi i h₀ ((PF.coupled (y.β s) h₀).linOp ⟨_, hm⟩) = (lam i (y.β s) : ℂ) *
      G.psi i h₀ (toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) := by
    rw [hdom, G.psi_op i h₀ hb]; rfl
  have d2 : HasDerivAt (fun t => ((G.coef ρ χ F T y i t : ℝ) : ℂ))
      (((lam i (y.β s) + (y.state s).eps ν ρ : ℝ) : ℂ) * ((G.coef ρ χ F T y i s : ℝ) : ℂ) +
        G.psi i h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s)) +
        (((y.state s).speedE ν ρ : ℝ) : ℂ) * G.psiDot i h₀ (toX2 (refA ν (y.β s))
          ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T))) s := by
    refine d1.congr_deriv ?_
    rw [e1]
    show _ + G.psi i h₀ (_ + _ + _) = _
    rw [map_add, map_add, e2, map_smul, smul_eq_mul, hval]
    push_cast; ring
  refine ⟨?_, hval, d2, ?_⟩
  · have := congrArg Complex.re hval
    rwa [Complex.ofReal_re] at this
  · have d3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s d2
    refine d3.congr_deriv ?_
    show (_ + _ + _ : ℂ).re = _
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    rfl

/-! ### The projected field -/

open Classical in
/-- **The projected field `R = QU = U − q_sφ_s − q_ampφ_amp`** at time `t`, read in the Gaussian space with
parameter `b`. -/
noncomputable def remCurve (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (b t : ℝ) : H2Space b :=
  if ht : βmin ≤ y.β t then toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
  else 0

/-- `Q = I − Π` in a `C¹` normalization: `QV = V − ψ_s(V)φ_s − ψ_amp(V)φ_amp`. -/
lemma SmoothModes.projComp_eq (G : SmoothModes PF lam) {β₀ : ℝ} (h₀ : βmin ≤ β₀) (hb : G.βs < β₀)
    (V : H2Space (refA ν β₀)) :
    (PF.five β₀ h₀).projComp V = V - G.psi .weak h₀ V • G.phi .weak h₀ -
      G.psi .amp h₀ V • G.phi .amp h₀ := by
  have hPi : ∀ i, (PF.five β₀ h₀).psi i V • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) =
      G.psi i h₀ V • G.phi i h₀ := by
    intro i
    have hgn : (G.g i β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne i β₀)
    rw [G.psi_eq i h₀ hb, G.phi_eq i h₀ hb, smul_smul]
    congr 1
    field_simp
  have h1 : (PF.five β₀ h₀).projCentral V = G.psi .weak h₀ V • G.phi .weak h₀ +
      G.psi .amp h₀ V • G.phi .amp h₀ := by
    unfold FiveModeData.projCentral
    rw [(PF.five β₀ h₀).hcentral_split]
    show rieszP _ _ _ V + rieszP _ _ _ V = _
    rw [(PF.five β₀ h₀).hpsi_riesz, (PF.five β₀ h₀).hpsi_riesz, hPi, hPi]
  show V - (PF.five β₀ h₀).projCentral V = _
  rw [h1, sub_add_eq_sub_sub]

/-- **The source `H^♮ = Q𝒢 − eΣ_iφ_iψ̇_i(R) − eΣ_iq_iQφ̇_i`** of the projected equation (`i` central). -/
noncomputable def SmoothModes.Hnat (G : SmoothModes PF lam) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (V R : H2Space (refA ν β₀)) (e qs qa : ℂ) : H2Space (refA ν β₀) :=
  (PF.five β₀ h₀).projComp V -
    e • (G.psiDot .weak h₀ R • G.phi .weak h₀ + G.psiDot .amp h₀ R • G.phi .amp h₀) -
    e • (qs • (PF.five β₀ h₀).projComp (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot .weak h₀)) +
      qa • (PF.five β₀ h₀).projComp (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot .amp h₀)))

/-- Near an interior time `R(t) = U(t) − q_s(t)φ_s(t) − q_amp(t)φ_amp(t)` in the fixed space. -/
theorem SmoothModes.rem_eq (h : IsNamed PF lam) (G : SmoothModes PF lam) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s), ∀ᶠ t in 𝓝 s,
        remCurve PF ρ χ F T y (refA ν (y.β s)) t =
          toX2 (refA ν (y.β s)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
            ((G.coef ρ χ F T y .weak t : ℝ) : ℂ) •
              dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ .weak (y.β s) h₀ (y.β t)) -
            ((G.coef ρ χ F T y .amp t : ℝ) : ℂ) •
              dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ .amp (y.β s) h₀ (y.β t)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := aug_memLp
  obtain ⟨β₂, h2⟩ := h.columns_transfer
  refine ⟨max G.βs (max β₁ β₂), le_max_left _ _, ?_⟩
  intro ρ R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀
  have hb : G.βs < y.β s := (le_max_left _ _).trans_lt (H.large s hs).1
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  filter_upwards [(H.contβ hs).eventually (G.Φ_rep .weak (y.β s) h₀ hb),
    (H.contβ hs).eventually (G.Φ_rep .amp (y.β s) h₀ hb), isOpen_Ioo.mem_nhds hs] with t q1 q2 q3
  have hbt := (H.large t q3).1
  simp only [max_lt_iff] at hbt
  have ht : βmin ≤ y.β t := G.hβs.trans hbt.1.le
  obtain ⟨m1, m2⟩ := h1 ν hνI H.cut H.ctx t q3 hbt.2.1.le _ ha₀
  obtain ⟨hcol, -⟩ := h2 (y.β t) ht hbt.2.2.le (refA ν (y.β s)) ha₀
  obtain ⟨n1, n2, -⟩ := hcol .weak
  obtain ⟨n3, n4, -⟩ := hcol .amp
  rw [q1 ht, q2 ht]
  obtain ⟨Qs, hQs⟩ : ∃ Q, Q = (y.state t).modeQ PF ρ χ F T ht .weak := ⟨_, rfl⟩
  obtain ⟨Qa, hQa⟩ : ∃ Q, Q = (y.state t).modeQ PF ρ χ F T ht .amp := ⟨_, rfl⟩
  have e1 : (G.coef ρ χ F T y .weak t) * G.g .weak (y.β t) = Qs := by
    unfold SmoothModes.coef
    rw [dite_eq_left ht, ← hQs, mul_comm, ← mul_assoc, mul_inv_cancel₀ (G.g_ne _ _), one_mul]
  have e2 : (G.coef ρ χ F T y .amp t) * G.g .amp (y.β t) = Qa := by
    unfold SmoothModes.coef
    rw [dite_eq_left ht, ← hQa, mul_comm, ← mul_assoc, mul_inv_cancel₀ (G.g_ne _ _), one_mul]
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e1, e2]
  have e3 := toX2_add_smul (-Qs) m1 m2 n1 n2
  have e4 := toX2_add_smul (-Qa) (memLp_add_mul (-Qs) m1 n1) (memLp_add_mul (-Qs) m2 n2) n3 n4
  unfold remCurve
  rw [dite_eq_left ht]
  have e5 : toX2 (refA ν (y.β s)) ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) =
      toX2 (refA ν (y.β s))
        (fun x => ((y.state t).augUu ν ρ χ F x + -Qs * (PF.five (y.β t) ht).phiU .weak x) +
          -Qa * (PF.five (y.β t) ht).phiU .amp x)
        (fun x => ((y.state t).augUv ν ρ χ T x + -Qs * (PF.five (y.β t) ht).phiV .weak x) +
          -Qa * (PF.five (y.β t) ht).phiV .amp x) := by
    congr 1
    · funext x
      show (y.state t).augUu ν ρ χ F x -
          (y.state t).modeQ PF ρ χ F T ht .weak * (PF.five (y.β t) ht).phiU .weak x -
        (y.state t).modeQ PF ρ χ F T ht .amp * (PF.five (y.β t) ht).phiU .amp x = _
      rw [← hQs, ← hQa]; ring
    · funext x
      show (y.state t).augUv ν ρ χ T x -
          (y.state t).modeQ PF ρ χ F T ht .weak * (PF.five (y.β t) ht).phiV .weak x -
        (y.state t).modeQ PF ρ χ F T ht .amp * (PF.five (y.β t) ht).phiV .amp x = _
      rw [← hQs, ← hQa]; ring
  rw [e5, e4, e3, Complex.ofReal_neg, Complex.ofReal_neg, neg_smul, neg_smul, ← sub_eq_add_neg,
    ← sub_eq_add_neg]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Lemma `fimiv7:projected`, equation `(fimiv7:Req)`** along the chart of the physical solution: at every
interior time `R(s)` lies in the domain of `𝓛_{β(s)}` and, in `X²_{β(s)}`,
`R' = (𝓛_β + ε)R + Q𝒢_U − eΣ_iφ_iψ̇_i(R) − eΣ_iq_iQφ̇_i` (`i` central); `ψ_s(R) = ψ_amp(R) = 0`. -/
theorem SmoothModes.rem_evolution (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s),
        ∃ hm : remCurve PF ρ χ F T y (refA ν (y.β s)) s ∈
            (ouDomain (PF.coupled (y.β s) h₀).ha).prod (ouDomain (PF.coupled (y.β s) h₀).ha),
          HasDerivAt (remCurve PF ρ χ F T y (refA ν (y.β s)))
            ((PF.coupled (y.β s) h₀).linOp ⟨_, hm⟩ +
              (((y.state s).eps ν ρ : ℝ) : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) s +
              G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
                (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
                ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ)) s ∧
          (∀ i ∈ centralModes, G.psi i h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) = 0) ∧
          ∀ i ∈ unstableModes, G.psi i h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
            ((G.coef ρ χ F T y i s : ℝ) : ℂ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.rem_eq h G
  obtain ⟨β₂, -, h2⟩ := aug_field_evolution hνI hρ
  obtain ⟨β₃, -, h3⟩ := G.coef_deriv hρ
  obtain ⟨β₄, -, h4⟩ := SmoothModes.biorth_dot h G
  refine ⟨max (max β₁ β₂) (max β₃ β₄), hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H2 := H.mono ((le_max_right β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H3 := H.mono ((le_max_left β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  have H4 := H.mono ((le_max_right β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  have hb : G.βs < y.β s := hβ₁.trans_lt (H1.large s hs).1
  have hb4 : β₄ < y.β s := (H4.large s hs).1
  have hev := h1 H1 s hs h₀
  obtain ⟨-, -, hm, dU⟩ := h2 H2.cut H2.ctx H2.dh H2.large s hs (PF.coupled (y.β s) h₀)
  obtain ⟨-, vs, ds, -⟩ := h3 H3 s hs h₀ .weak
  obtain ⟨-, va, da, -⟩ := h3 H3 s hs h₀ .amp
  have dβ : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := H.ctx.dβ s hs
  -- the moving columns
  have dφ : ∀ i, HasDerivAt (fun t => dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ i (y.β s) h₀ (y.β t)))
      ((((y.state s).speedE ν ρ : ℝ) : ℂ) • dom0Incl (PF.coupled (y.β s) h₀).ha (G.phiDot i h₀)) s := by
    intro i
    have d1 : HasDerivAt (fun t => G.Φ i (y.β s) h₀ (y.β t))
        ((y.β s * (y.state s).speedE ν ρ) • deriv (G.Φ i (y.β s) h₀) (y.β s)) s :=
      HasDerivAt.scomp s (G.hasDerivAt_Φ i h₀ hb) dβ
    refine (hasDerivAt_clm_const (T := dom0Incl (PF.coupled (y.β s) h₀).ha) d1).congr_deriv ?_
    unfold SmoothModes.phiDot
    have e1 : (y.β s * (y.state s).speedE ν ρ) • deriv (G.Φ i (y.β s) h₀) (y.β s) =
        ((y.β s * (y.state s).speedE ν ρ : ℝ) : ℂ) • deriv (G.Φ i (y.β s) h₀) (y.β s) := rfl
    rw [e1, map_smul, map_smul, smul_smul]
    congr 1
    push_cast; ring
  have dR := ((dU.sub (ds.smul (dφ .weak))).sub (da.smul (dφ .amp))).congr_of_eventuallyEq hev
  have hR := hev.self_of_nhds
  -- the vectors
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  obtain ⟨cs, hcs⟩ : ∃ c : ℂ, c = ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨ca, hca⟩ : ∃ c : ℂ, c = ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) := ⟨_, rfl⟩
  have hR' : remCurve PF ρ χ F T y (refA ν (y.β s)) s =
      toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) -
        cs • G.phi .weak h₀ - ca • G.phi .amp h₀ := by rw [hR, hcs, hca]; rfl
  -- the rows on `R`
  have pp := fun i j => G.psi_phi i h₀ hb j
  have rows : ∀ i, G.psi i h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
      G.psi i h₀ (toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) -
        cs * (if i = .weak then 1 else 0) - ca * (if i = .amp then 1 else 0) := by
    intro i
    rw [hR', map_sub, map_sub, map_smul, map_smul, pp, pp, smul_eq_mul, smul_eq_mul]
  -- the domain
  have hdw := (dom0ToDom ha₀ (G.phiD .weak h₀)).2
  have hda := (dom0ToDom ha₀ (G.phiD .amp h₀)).2
  have hmR : remCurve PF ρ χ F T y (refA ν (y.β s)) s ∈ (ouDomain ha₀).prod (ouDomain ha₀) := by
    rw [hR']
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hm (Submodule.smul_mem _ _ hdw))
      (Submodule.smul_mem _ _ hda)
  have hLR : (PF.coupled (y.β s) h₀).linOp ⟨_, hmR⟩ = (PF.coupled (y.β s) h₀).linOp ⟨_, hm⟩ -
      cs • ((lam .weak (y.β s) : ℂ) • G.phi .weak h₀) - ca • ((lam .amp (y.β s) : ℂ) • G.phi .amp h₀) := by
    have e : (⟨_, hmR⟩ : (ouDomain ha₀).prod (ouDomain ha₀)) = ⟨_, hm⟩ -
        cs • dom0ToDom ha₀ (G.phiD .weak h₀) - ca • dom0ToDom ha₀ (G.phiD .amp h₀) :=
      Subtype.ext hR'
    rw [e, map_sub, map_sub, map_smul, map_smul, G.op_phi .weak h₀ hb, G.op_phi .amp h₀ hb]
  refine ⟨hmR, dR.congr_deriv ?_, fun i hi => ?_, fun i hi => ?_⟩
  · -- the algebra
    have bww := h4 (y.β s) h₀ hb4 .weak .weak
    have bwa := h4 (y.β s) h₀ hb4 .weak .amp
    have baw := h4 (y.β s) h₀ hb4 .amp .weak
    have baa := h4 (y.β s) h₀ hb4 .amp .amp
    have dRw : G.psiDot .weak h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
        G.psiDot .weak h₀ (toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) +
          cs * G.psi .weak h₀ (dom0Incl ha₀ (G.phiDot .weak h₀)) +
          ca * G.psi .weak h₀ (dom0Incl ha₀ (G.phiDot .amp h₀)) := by
      rw [hR', map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (-cs) * bww - ca * bwa
    have dRa : G.psiDot .amp h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
        G.psiDot .amp h₀ (toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) +
          cs * G.psi .amp h₀ (dom0Incl ha₀ (G.phiDot .weak h₀)) +
          ca * G.psi .amp h₀ (dom0Incl ha₀ (G.phiDot .amp h₀)) := by
      rw [hR', map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (-cs) * baw - ca * baa
    rw [hLR]
    unfold SmoothModes.Hnat
    rw [G.projComp_eq h₀ hb, G.projComp_eq h₀ hb, G.projComp_eq h₀ hb, dRw, dRa, hR', ← hcs, ← hca]
    have f1 : dom0Incl ha₀ (G.Φ .weak (y.β s) h₀ (y.β s)) = G.phi .weak h₀ := rfl
    have f2 : dom0Incl ha₀ (G.Φ .amp (y.β s) h₀ (y.β s)) = G.phi .amp h₀ := rfl
    rw [f1, f2]
    push_cast
    module
  · rw [rows]
    have : i = .weak ∨ i = .amp := by
      unfold centralModes at hi
      simpa using hi
    rcases this with rfl | rfl
    · rw [← vs, ← hcs]; simp
    · rw [← va, ← hca]; simp
  · rw [rows]
    obtain ⟨-, vi, -, -⟩ := h3 H3 s hs h₀ i
    have hne : i ≠ .weak ∧ i ≠ .amp := by
      unfold unstableModes at hi
      constructor <;> rintro rfl <;> simp at hi
    rw [← vi, ite_eq_right hne.1, ite_eq_right hne.2, mul_zero, mul_zero, sub_zero, sub_zero]

end ThermoBlowup.Exact
