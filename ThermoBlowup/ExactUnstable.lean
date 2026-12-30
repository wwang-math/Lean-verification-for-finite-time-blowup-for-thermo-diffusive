/-
Copyright (c) 2026. All rights reserved.

# The exact equations of the unstable coordinates along the chart

* `SmoothModes.unst_deriv`: for `j ∈ {1, 2, f}`, `ψ_j(R)' = (λ_j + ε)ψ_j(R) + ψ_j(H^♮) + eψ̇_j(R)`;
* **`zeta_ode_family`**: equations `(fimiv7:zetaODE)`, `(fimiv7:rowderivative)` for `ζ_j = ψ_j(R̄)`;
* `opDot_apply`: `𝓛̇ = ȧD + μ̇E₁₁ + 𝖡̇` with the derivative of the reaction matrix;
* **`frame_ode_family`**, **`fast_ode_family`**: equations `(uc8:aODE)`, `(uc8:zODE)` for the coordinates
  `𝔞_j = ℓ(Π_jR)` and `𝔷_f = ψ_f(R)`.
-/
import ThermoBlowup.ExactProjected

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma unstable_ne_central {j : ModeIdx} (hj : j ∈ unstableModes) : j ≠ .weak ∧ j ≠ .amp := by
  unfold unstableModes at hj
  constructor <;> rintro rfl <;> simp at hj

/-- `ψ_j(H^♮) = ψ_j(𝒢) − eΣ_{i'}q_{i'}ψ_j(φ̇_{i'})` for the unstable rows. -/
lemma SmoothModes.psi_Hnat (G : SmoothModes PF lam) {β₀ : ℝ} (h₀ : βmin ≤ β₀) (hb : G.βs < β₀)
    {j : ModeIdx} (hj : j ∈ unstableModes) (V R : H2Space (refA ν β₀)) (e qs qa : ℂ) :
    G.psi j h₀ (G.Hnat h₀ V R e qs qa) = G.psi j h₀ V -
      e * (qs * G.psi j h₀ (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot .weak h₀)) +
        qa * G.psi j h₀ (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot .amp h₀))) := by
  obtain ⟨n1, n2⟩ := unstable_ne_central hj
  have z1 : G.psi j h₀ (G.phi .weak h₀) = 0 := by rw [G.psi_phi j h₀ hb, ite_eq_right n1]
  have z2 : G.psi j h₀ (G.phi .amp h₀) = 0 := by rw [G.psi_phi j h₀ hb, ite_eq_right n2]
  have pc : ∀ X, G.psi j h₀ ((PF.five β₀ h₀).projComp X) = G.psi j h₀ X := by
    intro X
    rw [G.projComp_eq h₀ hb, map_sub, map_sub, map_smul, map_smul, z1, z2, smul_zero, smul_zero,
      sub_zero, sub_zero]
  unfold SmoothModes.Hnat
  rw [map_sub, map_sub, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    pc, pc, pc, z1, z2]
  simp only [smul_eq_mul, mul_zero, add_zero, sub_zero]

/-- **The unstable coordinates of `R`**: `ψ_j(R)' = (λ_j + ε)ψ_j(R) + ψ_j(H^♮) + eψ̇_j(R)`, and
`ψ_j(R) = ψ_j(U)`. -/
theorem SmoothModes.unst_deriv (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s), ∀ j ∈ unstableModes, ∀ Hn : H2Space (refA ν (y.β s)),
        Hn = G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
          (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) →
        G.psi j h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) = ((G.coef ρ χ F T y j s : ℝ) : ℂ) ∧
        HasDerivAt (fun t => ((G.coef ρ χ F T y j t : ℝ) : ℂ))
          (((lam j (y.β s) + (y.state s).eps ν ρ : ℝ) : ℂ) * ((G.coef ρ χ F T y j s : ℝ) : ℂ) +
            G.psi j h₀ Hn + (((y.state s).speedE ν ρ : ℝ) : ℂ) *
              G.psiDot j h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s)) s := by
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.rem_evolution h G hρ
  obtain ⟨β₂, -, h2⟩ := G.coef_deriv hρ
  obtain ⟨β₃, -, h3⟩ := SmoothModes.rem_eq h G
  obtain ⟨β₄, -, h4⟩ := SmoothModes.biorth_dot h G
  refine ⟨max (max β₁ β₂) (max β₃ β₄), hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ j hj Hn hHn
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H2 := H.mono ((le_max_right β₁ β₂).trans (le_max_left _ (max β₃ β₄)))
  have H3 := H.mono ((le_max_left β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  have H4 := H.mono ((le_max_right β₃ β₄).trans (le_max_right (max β₁ β₂) _))
  have hb : G.βs < y.β s := hβ₁.trans_lt (H1.large s hs).1
  have hb4 : β₄ < y.β s := (H4.large s hs).1
  obtain ⟨-, -, -, hun⟩ := h1 H1 s hs h₀
  obtain ⟨-, -, dj, -⟩ := h2 H2 s hs h₀ j
  have hR := (h3 H3 s hs h₀).self_of_nhds
  refine ⟨hun j hj, dj.congr_deriv ?_⟩
  rw [hHn, G.psi_Hnat h₀ hb hj]
  have bw := h4 (y.β s) h₀ hb4 j .weak
  have ba := h4 (y.β s) h₀ hb4 j .amp
  have eD : G.psiDot j h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
      G.psiDot j h₀ (toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T)) +
        ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) *
          G.psi j h₀ (dom0Incl (PF.coupled (y.β s) h₀).ha (G.phiDot .weak h₀)) +
        ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) *
          G.psi j h₀ (dom0Incl (PF.coupled (y.β s) h₀).ha (G.phiDot .amp h₀)) := by
    have f1 : dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ .weak (y.β s) h₀ (y.β s)) = G.phi .weak h₀ := rfl
    have f2 : dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ .amp (y.β s) h₀ (y.β s)) = G.phi .amp h₀ := rfl
    rw [hR, f1, f2, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (-((G.coef ρ χ F T y .weak s : ℝ) : ℂ)) * bw -
      ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) * ba
  rw [eD]; ring

/-! ### The parameter derivative of the operator -/

/-- **`𝓛̇ = ȧD + μ̇E₁₁ + 𝖡̇`**: on the fixed domain `𝓛̇w = −ȧ(x∂_x)w + βM'w`, where `M'` is the bounded matrix
multiplier with entries `μ' − E'`, `−(Ef)'`, `LE'`, `L(Ef)'` (`' = ∂_β`). -/
lemma opDot_apply {β₀ : ℝ} (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (w : dom0Submodule D₀.ha) :
    opDot D₀ w = -((β₀ * deriv (refA ν) β₀ : ℝ) : ℂ) • dilProd D₀.ha (dom0ToDom D₀.ha w) +
      ((β₀ : ℝ) : ℂ) • physMultPertDeriv canonK canonK' ν D₀.ha β₀ (dom0Incl D₀.ha w) := by
  unfold opDot physOpDomDeriv
  show ((β₀ : ℝ) : ℂ) • ((-(deriv (ProfileC1.refA canonK canonK' ν) β₀)) • dom0Dil D₀.ha w +
    physMultPertDeriv canonK canonK' ν D₀.ha β₀ (dom0Incl D₀.ha w)) = _
  rw [smul_add, dom0Dil_apply]
  congr 1
  have e : (-(deriv (ProfileC1.refA canonK canonK' ν) β₀)) • dilProd D₀.ha (dom0ToDom D₀.ha w) =
      ((-(deriv (ProfileC1.refA canonK canonK' ν) β₀) : ℝ) : ℂ) • dilProd D₀.ha (dom0ToDom D₀.ha w) := rfl
  rw [e, smul_smul]
  congr 1
  have e2 : deriv (refA ν) β₀ = deriv (ProfileC1.refA canonK canonK' ν) β₀ := rfl
  rw [e2]; push_cast; ring

/-! ### The divided unstable coordinates -/

/-- **Proposition `fimiv7:unstableODE`, the equations `(fimiv7:zetaODE)` and `(fimiv7:rowderivative)`** for the
constructed family along the chart. For `j ∈ {1, 2, f}` the coordinate `ζ_j(t) = ψ_j^{(t)}(R̄_t)`,
`R̄ = R/J`, satisfies with `H = J⁻¹H^♮`, `γ_j = ψ_j(φ̇_j)` and the reduced resolvent `S_j`

* `ζ_j' = λ_jζ_j + ψ_j(H) + eψ̇_j(R̄)`;
* `ψ̇_j(R̄) = −γ_jζ_j + ψ_j(𝓛̇S_jR̄)`. -/
theorem zeta_ode_family (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s), ∀ j ∈ unstableModes,
        ∀ (Hn Rb : H2Space (refA ν (y.β s))),
        Hn = G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
          (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) →
        Rb = ((y.factorJ ν ρ s₀ s)⁻¹ : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) s →
        G.psi j h₀ Rb = ((G.coef ρ χ F T y j s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) ∧
        HasDerivAt (fun t => ((G.coef ρ χ F T y j t / y.factorJ ν ρ s₀ t : ℝ) : ℂ))
          ((lam j (y.β s) : ℂ) * ((G.coef ρ χ F T y j s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) +
            G.psi j h₀ (((y.factorJ ν ρ s₀ s)⁻¹ : ℂ) • Hn) +
            (((y.state s).speedE ν ρ : ℝ) : ℂ) * G.psiDot j h₀ Rb) s ∧
        G.psiDot j h₀ Rb = -G.gam j h₀ * ((G.coef ρ χ F T y j s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) +
          G.psi j h₀ (opDot (PF.coupled (y.β s) h₀) (G.redSD j h₀ Rb)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.unst_deriv h G hρ
  obtain ⟨β₂, -, h2⟩ := chart_eps_cont hνI hρ
  obtain ⟨β₃, -, h3⟩ := SmoothModes.deriv_formulas h G
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ j hj Hn Rb hHn hRb
  have H1 := H.mono (le_max_left β₁ (max β₂ β₃))
  have H2 := H.mono ((le_max_left β₂ β₃).trans (le_max_right β₁ _))
  have H3 := H.mono ((le_max_right β₂ β₃).trans (le_max_right β₁ _))
  obtain ⟨v, d⟩ := h1 H1 s hs h₀ j hj Hn hHn
  obtain ⟨-, j1, -, j2⟩ := factorJ_spec (h2 H2)
  have dJ := (j2 s hs).2
  obtain ⟨J, hJe⟩ : ∃ J, J = y.factorJ ν ρ s₀ s := ⟨_, rfl⟩
  have hJ' : (J : ℂ) ≠ 0 := by rw [hJe]; exact Complex.ofReal_ne_zero.mpr (j1 s).ne'
  have hv : G.psi j h₀ Rb = ((G.coef ρ χ F T y j s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) := by
    rw [hRb, map_smul, v, smul_eq_mul]; push_cast; ring
  refine ⟨hv, ?_, ?_⟩
  · have dJc : HasDerivAt (fun t => ((y.factorJ ν ρ s₀ t : ℝ) : ℂ))
        ((((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s : ℝ)) : ℂ) s := dJ.ofReal_comp
    have d2 := d.div dJc (by rw [← hJe]; exact hJ')
    have e1 : (fun t => ((G.coef ρ χ F T y j t / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) =
        fun t => ((G.coef ρ χ F T y j t : ℝ) : ℂ) / ((y.factorJ ν ρ s₀ t : ℝ) : ℂ) := by
      funext t; push_cast; rfl
    rw [e1]
    refine d2.congr_deriv ?_
    rw [hRb, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hJe]
    push_cast
    field_simp
    ring
  · rw [(h3 (y.β s) h₀ (H3.large s hs).1 j).1 Rb, hv]; ring

/-! ### The gauge-free coordinates -/

/-- **The parameter derivative `ℓ̇ = β∂_βℓ_β` of the pin** at `β₀`, as a functional on `X²_{β₀}`. -/
noncomputable def ellDot (ω : ℝ → ℝ) (ν β₀ : ℝ) : H2Space (refA ν β₀) →L[ℂ] ℂ :=
  ((β₀ : ℝ) : ℂ) • deriv (fun β => pinH ω ν β (refA ν β₀)) β₀

/-- **The connection coefficient `ϰ_j = [ℓ̇(φ_j) + ℓ(S_j𝓛̇φ_j)]/ℓ(φ_j)`** of a frame mode. -/
noncomputable def SmoothModes.kapConn (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) :
    ℂ :=
  (ellDot ω ν β₀ (G.phi j h₀) + pinH ω ν β₀ (refA ν β₀)
    (G.redS j h₀ (opDot (PF.coupled β₀ h₀) (G.phiD j h₀)))) / pinH ω ν β₀ (refA ν β₀) (G.phi j h₀)

/-- `ϰ_j` does not depend on the normalization of the frame column. -/
lemma SmoothModes.kapConn_indep (G G' : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (hb : G.βs < β₀) (hb' : G'.βs < β₀) : G.kapConn j h₀ = G'.kapConn j h₀ := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ G.phi j h₀ = c • G'.phi j h₀ := by
    refine ⟨(G.g j β₀ : ℂ) * (G'.g j β₀ : ℂ)⁻¹, mul_ne_zero (Complex.ofReal_ne_zero.mpr (G.g_ne j β₀))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (G'.g_ne j β₀))), ?_⟩
    rw [G.phi_eq j h₀ hb, G'.phi_eq j h₀ hb', smul_smul, mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (G'.g_ne j β₀)), mul_one]
  have hD : G.phiD j h₀ = c • G'.phiD j h₀ := dom0Incl_injective _ (by rw [map_smul]; exact hc)
  have hS : ∀ X, G.redS j h₀ X = G'.redS j h₀ X := fun X => rfl
  unfold SmoothModes.kapConn
  rw [hS, hD, hc, map_smul, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  rw [← mul_add, mul_div_mul_left _ _ hc0]

open Classical in
/-- The frame coordinate `𝔞_j(t) = ℓ(Π_jR) = c_jψ_j(R)` along the chart. -/
noncomputable def frameCoord (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (j : ModeIdx) (t : ℝ) : ℝ :=
  if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0

/-- The frame coordinate in a `C¹` normalization: `𝔞_j = c_jq_j`, `c_j = ℓφ_j`. -/
theorem frameCoord_eq (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s), ∀ j ∈ frameModes, ∀ᶠ t in 𝓝 s,
        ((frameCoord PF ρ χ F T y j t : ℝ) : ℂ) =
          pinH ω ν (y.β t) (refA ν (y.β s))
            (dom0Incl (PF.coupled (y.β s) h₀).ha (G.Φ j (y.β s) h₀ (y.β t))) *
          ((G.coef ρ χ F T y j t : ℝ) : ℂ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.unst_deriv h G hρ
  obtain ⟨β₂, h2⟩ := h.columns_classical
  obtain ⟨β₃, h3⟩ := pinH_C1 hνI PF.hwPin
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ j hj
  have H1 := H.mono (le_max_left β₁ (max β₂ β₃))
  have hb : G.βs < y.β s := hβ₁.trans_lt (H1.large s hs).1
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  have hj' : j = .frame1 ∨ j = .frame2 := by unfold frameModes at hj; simpa using hj
  have hju : j ∈ unstableModes := by
    rcases hj' with rfl | rfl <;> simp [unstableModes]
  filter_upwards [(H.contβ hs).eventually (G.Φ_rep j (y.β s) h₀ hb), isOpen_Ioo.mem_nhds hs] with t q1 q2
  have hbt := (H.large t q2).1
  simp only [max_lt_iff] at hbt
  have ht : βmin ≤ y.β t := G.hβs.trans (hβ₁.trans hbt.1.le)
  obtain ⟨c1, c2⟩ := h2 (y.β t) ht hbt.2.1.le j
  have hbt' : G.βs < y.β t := hβ₁.trans_lt hbt.1
  rw [q1 ht, map_smul, pinH_colIn (PF.five (y.β t) ht) hj' ha₀ c1 c2 (h3 (y.β t) hbt.2.2).1
    PF.hwPin.1.continuous PF.hwPin.2.1, smul_eq_mul, mul_one, ← Complex.ofReal_mul]
  congr 1
  -- `ψ_j(R) = ψ_j(U)` at time `t`
  obtain ⟨v, -⟩ := h1 H1 t q2 ht j hju _ rfl
  unfold frameCoord
  rw [dite_eq_left ht]
  have e1 : (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) =
      G.g j (y.β t) * G.coef ρ χ F T y j t := by
    have e2 : remCurve PF ρ χ F T y (refA ν (y.β t)) t = toX2 (refA ν (y.β t))
        ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) := by
      unfold remCurve; rw [dite_eq_left ht]
    rw [G.psi_eq j ht hbt', e2] at v
    have e3 := congrArg Complex.re v
    rw [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at e3
    rw [← e3, ← mul_assoc, mul_inv_cancel₀ (G.g_ne _ _), one_mul]
    rfl
  have e4 : (PF.five (y.β t) ht).pinCoeff j = 1 := by
    unfold FiveModeData.pinCoeff
    have := pin_frame (PF.five (y.β t) ht) hj'
    rw [this, Complex.one_re]
  show (PF.five (y.β t) ht).pinCoeff j * (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht)
    ((y.state t).remRv PF ρ χ F T ht) = _
  rw [e4, one_mul, e1]

/-- **Lemma `uc8:exactODE`, equation `(uc8:aODE)`** for the constructed family along the chart: for
`j ∈ {1, 2}`, `𝔞_j' = (λ_j + ε + eϰ_j)𝔞_j + 𝔣_j`, `𝔣_j = c_jψ_j(H^♮) + ec_jψ_j(𝓛̇S_jR)`. -/
theorem frame_ode_family (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s), ∀ j ∈ frameModes, ∀ (Hn : H2Space (refA ν (y.β s))) (c e : ℂ),
        Hn = G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
          (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) →
        c = pinH ω ν (y.β s) (refA ν (y.β s)) (G.phi j h₀) → e = (((y.state s).speedE ν ρ : ℝ) : ℂ) →
        c ≠ 0 ∧
        ((frameCoord PF ρ χ F T y j s : ℝ) : ℂ) =
          c * G.psi j h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) ∧
        HasDerivAt (fun t => ((frameCoord PF ρ χ F T y j t : ℝ) : ℂ))
          (((lam j (y.β s) + (y.state s).eps ν ρ : ℝ) + e * G.kapConn j h₀) *
              ((frameCoord PF ρ χ F T y j s : ℝ) : ℂ) +
            (c * G.psi j h₀ Hn + e * c * G.psi j h₀ (opDot (PF.coupled (y.β s) h₀)
              (G.redSD j h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s))))) s := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.unst_deriv h G hρ
  obtain ⟨β₂, -, h2⟩ := frameCoord_eq h G hρ
  obtain ⟨β₃, -, h3⟩ := SmoothModes.deriv_formulas h G
  obtain ⟨β₄, h4⟩ := pinH_C1 hνI PF.hwPin
  obtain ⟨β₅, h5⟩ := h.columns_classical
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ j hj Hn c e hHn hc he
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max β₃ (max β₄ β₅))))
  have H2 := H.mono ((le_max_right β₁ β₂).trans (le_max_left _ (max β₃ (max β₄ β₅))))
  have hbs := (H.large s hs).1
  simp only [max_lt_iff] at hbs
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hbs
  have hb : G.βs < y.β s := hβ₁.trans_lt b1
  have ha₀ := (PF.coupled (y.β s) h₀).ha
  have hj' : j = .frame1 ∨ j = .frame2 := by unfold frameModes at hj; simpa using hj
  have hju : j ∈ unstableModes := by
    rcases hj' with rfl | rfl <;> simp [unstableModes]
  obtain ⟨v, d⟩ := h1 H1 s hs h₀ j hju Hn hHn
  have hev := h2 H2 s hs h₀ j hj
  obtain ⟨f1, f2⟩ := h3 (y.β s) h₀ b3 j
  -- the pin of the moving column
  have dβ : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := H.ctx.dβ s hs
  have dℓ : HasDerivAt (fun t => pinH ω ν (y.β t) (refA ν (y.β s)))
      ((y.β s * (y.state s).speedE ν ρ) • deriv (fun β => pinH ω ν β (refA ν (y.β s))) (y.β s)) s :=
    HasDerivAt.scomp (g₁ := fun β => pinH ω ν β (refA ν (y.β s))) s
      (((h4 (y.β s) b4).2 _ ha₀).differentiableAt one_ne_zero).hasDerivAt dβ
  have dφ : HasDerivAt (fun t => dom0Incl ha₀ (G.Φ j (y.β s) h₀ (y.β t)))
      (e • dom0Incl ha₀ (G.phiDot j h₀)) s := by
    have d1 : HasDerivAt (fun t => G.Φ j (y.β s) h₀ (y.β t))
        ((y.β s * (y.state s).speedE ν ρ) • deriv (G.Φ j (y.β s) h₀) (y.β s)) s :=
      HasDerivAt.scomp s (G.hasDerivAt_Φ j h₀ hb) dβ
    refine (hasDerivAt_clm_const (T := dom0Incl ha₀) d1).congr_deriv ?_
    unfold SmoothModes.phiDot
    have e1 : (y.β s * (y.state s).speedE ν ρ) • deriv (G.Φ j (y.β s) h₀) (y.β s) =
        ((y.β s * (y.state s).speedE ν ρ : ℝ) : ℂ) • deriv (G.Φ j (y.β s) h₀) (y.β s) := rfl
    rw [e1, map_smul, map_smul, smul_smul, he]
    congr 1
    push_cast; ring
  have dc := hasDerivAt_clm_apply dℓ dφ
  have dA := (dc.mul d).congr_of_eventuallyEq hev
  have hval := hev.self_of_nhds
  have hφ0 : dom0Incl ha₀ (G.Φ j (y.β s) h₀ (y.β s)) = G.phi j h₀ := rfl
  rw [hφ0, ← hc] at hval
  -- `c ≠ 0`
  have hc0 : c ≠ 0 := by
    obtain ⟨c1, c2⟩ := h5 (y.β s) h₀ b5.le j
    have e1 : G.phi j h₀ = (G.g j (y.β s) : ℂ) • colIn (PF.five (y.β s) h₀) j (refA ν (y.β s)) := by
      rw [G.phi_eq j h₀ hb, phi_eq_toX2]; rfl
    rw [hc, e1, map_smul, pinH_colIn (PF.five (y.β s) h₀) hj' ha₀ c1 c2 (h4 (y.β s) b4).1
      PF.hwPin.1.continuous PF.hwPin.2.1, smul_eq_mul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (G.g_ne _ _)
  refine ⟨hc0, by rw [hval, v], dA.congr_deriv ?_⟩
  rw [hφ0, f1, v, map_smul, f2, map_add, map_smul, hval, ← hc, ← he]
  have e2 : ((y.β s * (y.state s).speedE ν ρ) • deriv (fun β => pinH ω ν β (refA ν (y.β s))) (y.β s))
      (G.phi j h₀) = e * ellDot ω ν (y.β s) (G.phi j h₀) := by
    unfold ellDot
    show (y.β s * (y.state s).speedE ν ρ) •
        (deriv (fun β => pinH ω ν β (refA ν (y.β s))) (y.β s) (G.phi j h₀)) =
      e * (((y.β s : ℝ) : ℂ) * deriv (fun β => pinH ω ν β (refA ν (y.β s))) (y.β s) (G.phi j h₀))
    rw [Complex.real_smul, he]; push_cast; ring
  rw [e2]
  unfold SmoothModes.kapConn
  rw [← hc]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- **Lemma `uc8:exactODE`, equation `(uc8:zODE)`** for the constructed family along the chart:
`𝔷_f = ψ_f(R)` satisfies `𝔷_f' = (λ_f + ε − eγ_f)𝔷_f + 𝔣_f`, `𝔣_f = ψ_f(H^♮) + eψ_f(𝓛̇S_fR)`. -/
theorem fast_ode_family (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s) (Hn : H2Space (refA ν (y.β s))) (e : ℂ),
        Hn = G.Hnat h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s))
          (remCurve PF ρ χ F T y (refA ν (y.β s)) s) (((y.state s).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) →
        e = (((y.state s).speedE ν ρ : ℝ) : ℂ) →
        G.psi .fast h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
          ((G.coef ρ χ F T y .fast s : ℝ) : ℂ) ∧
        HasDerivAt (fun t => ((G.coef ρ χ F T y .fast t : ℝ) : ℂ))
          (((lam .fast (y.β s) + (y.state s).eps ν ρ : ℝ) - e * G.gam .fast h₀) *
              ((G.coef ρ χ F T y .fast s : ℝ) : ℂ) +
            (G.psi .fast h₀ Hn + e * G.psi .fast h₀ (opDot (PF.coupled (y.β s) h₀)
              (G.redSD .fast h₀ (remCurve PF ρ χ F T y (refA ν (y.β s)) s))))) s := by
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.unst_deriv h G hρ
  obtain ⟨β₃, -, h3⟩ := SmoothModes.deriv_formulas h G
  refine ⟨max β₁ β₃, hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ Hn e hHn he
  have H1 := H.mono (le_max_left β₁ β₃)
  have H3 := H.mono (le_max_right β₁ β₃)
  obtain ⟨v, d⟩ := h1 H1 s hs h₀ .fast (by simp [unstableModes]) Hn hHn
  refine ⟨v, d.congr_deriv ?_⟩
  rw [(h3 (y.β s) h₀ (H3.large s hs).1 .fast).1, v, he]
  ring

end ThermoBlowup.Exact
