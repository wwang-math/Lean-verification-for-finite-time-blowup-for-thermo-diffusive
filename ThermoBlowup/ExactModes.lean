/-
Copyright (c) 2026. All rights reserved.

# The five modes as `C¹` functions of the parameter, with their parameter derivatives

* `opDom D₀ β`: the operator `𝓛_β ∈ ℬ(𝒟₀, 𝓗₀)` on the fixed domain of `β₀`; `opDom_C1`: it is `C¹` in `β`;
* **`SmoothModes PF lam`**: a `C¹` normalization of the five modes of a named profile family on the fixed
  spaces; `exists_smoothModes`: the normalization of the paper is one (`‖φ_s‖ = ‖φ_f‖ = 1`,
  `φ_{amp,u}(0) = 1`, `ℓφ_1 = ℓφ_2 = 1`);
* the parameter derivatives `φ̇_i ∈ 𝒟₀`, `ψ̇_i ∈ 𝓗₀^*`, `λ̇_i`, `𝓛̇`, the reduced resolvent `S_i`, and the
  relations `ψ̇_i(φ_j) + ψ_i(φ̇_j) = 0`, `ψ̇_i(𝓛 − λ_i) = λ̇_iψ_i − ψ_i𝓛̇`, `ψ̇_i = ψ_i𝓛̇S_i − γ_iψ_i`,
  `φ̇_i = S_i𝓛̇φ_i + γ_iφ_i`, `γ_i = ψ_i(φ̇_i)`.
-/
import ThermoBlowup.RegFamily

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg

/-! ### Calculus for `ℂ`-linear maps depending on a real parameter -/

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The product rule for the application of `ℂ`-linear maps. -/
lemma hasDerivAt_clm_apply {N : ℝ → E →L[ℂ] F} {N' : E →L[ℂ] F} {w : ℝ → E} {w' : E} {t : ℝ}
    (hN : HasDerivAt N N' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => N s (w s)) (N' (w t) + N t w') t := by
  have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := F)).hasFDerivAt
    (N t, w t)).restrictScalars ℝ
  have h2 : HasDerivAt (fun s => (N s, w s)) (N', w') t := hN.prodMk hw
  have h3 := h1.comp_hasDerivAt t h2
  refine h3.congr_deriv ?_
  show N t w' + N' (w t) = _
  rw [add_comm]

/-- Applying a fixed `ℂ`-linear map to a curve. -/
lemma hasDerivAt_clm_const {T : E →L[ℂ] F} {w : ℝ → E} {w' : E} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => T (w s)) (T w') t :=
  (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hw

/-- The product rule for complex scalars. -/
lemma hasDerivAt_ofReal_smul {r : ℝ → ℝ} {r' : ℝ} {w : ℝ → E} {w' : E} {t : ℝ}
    (hr : HasDerivAt r r' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => ((r s : ℝ) : ℂ) • w s) (((r t : ℝ) : ℂ) • w' + ((r' : ℝ) : ℂ) • w t) t := by
  have h1 : HasDerivAt (fun s => ((r s : ℝ) : ℂ)) ((r' : ℝ) : ℂ) t := hr.ofReal_comp
  exact h1.smul hw

end Calculus

/-! ### The operator on the fixed domain -/

section Op

variable {ν β₀ : ℝ}

/-- **`𝓛_β ∈ ℬ(𝒟₀, 𝓗₀)`** on the fixed domain of `β₀`. -/
noncomputable def opDom (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (β : ℝ) :
    dom0Submodule D₀.ha →L[ℂ] H2Space (refA ν β₀) :=
  physOpDom canonK canonK' β₀ D₀.ha D₀.hν1 D₀.hν2 D₀.prof.Vm D₀.prof.Bm
    (D₀.prof.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1))
    (D₀.prof.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1)) β

lemma opDom_apply (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (β : ℝ) (w : dom0Submodule D₀.ha) :
    opDom D₀ β w = fixedOp D₀ β (dom0ToDom D₀.ha w) :=
  physOpDom_apply_eq_driftFamily canonK canonK' β₀ D₀.ha D₀.hν1 D₀.hν2 _ _ _ _ β w

lemma opDom_self (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (w : dom0Submodule D₀.ha) :
    opDom D₀ β₀ w = D₀.linOp (dom0ToDom D₀.ha w) := by
  rw [opDom_apply, fixedOp_self]

/-- **`β ↦ 𝓛_β ∈ ℬ(𝒟₀, 𝓗₀)` is `C¹`** with derivative `physOpDomDeriv`. -/
theorem opDom_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀
    (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)), ContDiffOn ℝ 1 (opDom D₀) (Ioi β₁) ∧
      ∀ β, β₁ < β → HasDerivAt (opDom D₀) (physOpDomDeriv canonK canonK' ν D₀.ha β) β := by
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA, hMu, -, hE, hR, -⟩ := h1 ν hν
  refine ⟨β₁, fun β₀ D₀ => ?_⟩
  have h2 := physOpDom_C1 (K := canonK) (K' := canonK') (β₀ := β₀) D₀.ha D₀.hν1 D₀.hν2 D₀.prof.Vm
    D₀.prof.Bm (D₀.prof.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1))
    (D₀.prof.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1)) hA hMu hE hR
  exact ⟨h2.1, fun β hβ => h2.2 β hβ⟩

/-- **The parameter derivative `𝓛̇ = β∂_β𝓛_β ∈ ℬ(𝒟₀, 𝓗₀)`** at `β₀`. -/
noncomputable def opDot (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) :
    dom0Submodule D₀.ha →L[ℂ] H2Space (refA ν β₀) :=
  ((β₀ : ℝ) : ℂ) • physOpDomDeriv canonK canonK' ν D₀.ha β₀

end Op

/-! ### `C¹` normalizations of the five modes -/

section Modes

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ}

/-- **A `C¹` normalization of the five modes** of a profile family: real factors `g_i(β) ≠ 0` such that, near
every base parameter `β₀ > β_s` and on the fixed spaces `𝒟₀ ⊂ 𝓗₀ = X²_{β₀}`, the columns `g_iφ_{i,β}` (as
elements `Φ_β` of `𝒟₀`), the rows `g_i⁻¹ψ_{i,β}` (as functionals `Ψ_β` on `𝓗₀`) and the eigenvalues are `C¹`
in `β`, and `Φ_β`, `Ψ_β` are an eigenvector and an eigenrow of the realization of `𝓛_β`. -/
structure SmoothModes (PF : ProfileFamily ν ω βmin) (lam : ModeIdx → ℝ → ℝ) where
  βs : ℝ
  hβs : βmin ≤ βs
  g : ModeIdx → ℝ → ℝ
  g_ne : ∀ i β, g i β ≠ 0
  lam_C1 : ∀ i β₀, βs < β₀ → ContDiffAt ℝ 1 (lam i) β₀
  Φ : ModeIdx → ∀ β₀ (h₀ : βmin ≤ β₀), ℝ → dom0Submodule (PF.coupled β₀ h₀).ha
  Ψ : ModeIdx → ∀ β₀ (_ : βmin ≤ β₀), ℝ → H2Space (refA ν β₀) →L[ℂ] ℂ
  Φ_C1 : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ContDiffAt ℝ 1 (Φ i β₀ h₀) β₀
  Ψ_C1 : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ContDiffAt ℝ 1 (Ψ i β₀ h₀) β₀
  Φ_rep : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
    dom0Incl (PF.coupled β₀ h₀).ha (Φ i β₀ h₀ β) =
      (g i β : ℂ) • colIn (PF.five β hβ) i (refA ν β₀)
  Ψ_rep : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
    ∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
      Ψ i β₀ h₀ β U₀ = (g i β : ℂ)⁻¹ * (PF.five β hβ).psi i U
  Φ_eig : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ∀ᶠ β in 𝓝 β₀,
    opDom (PF.coupled β₀ h₀) β (Φ i β₀ h₀ β) =
      (lam i β : ℂ) • dom0Incl (PF.coupled β₀ h₀).ha (Φ i β₀ h₀ β)
  Ψ_eig : ∀ i β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ∀ᶠ β in 𝓝 β₀, ∀ w : dom0Submodule (PF.coupled β₀ h₀).ha,
    Ψ i β₀ h₀ β (opDom (PF.coupled β₀ h₀) β w) =
      (lam i β : ℂ) * Ψ i β₀ h₀ β (dom0Incl (PF.coupled β₀ h₀).ha w)
  g_bdd : ∀ i β₀, βs < β₀ → ∃ B : ℝ, ∀ᶠ β in 𝓝 β₀, |g i β| ≤ B

/-- **The normalization of the paper is `C¹`**: there is a `C¹` normalization with `g_i = 1` for `amp`
(`φ_u(0) = 1`) and the frames (`ℓφ_j = 1`), and with the Hilbert norm `‖g_iφ_i‖ = 1` in `X²_β` for the weak
and the fast mode. -/
theorem exists_smoothModes {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ} (h : IsNamed PF lam) :
    ∃ G : SmoothModes PF lam,
      (∀ i, (i = .amp ∨ i = .frame1 ∨ i = .frame2) → ∀ β, G.g i β = 1) ∧
      ∀ i, (i = .weak ∨ i = .fast) → ∀ β (hβ : βmin ≤ β), G.g i β ^ 2 *
        (‖((PF.five β hβ).phi i : H2Space (refA ν β)).1‖ ^ 2 +
          ‖((PF.five β hβ).phi i : H2Space (refA ν β)).2‖ ^ 2) = 1 := by
  classical
  obtain ⟨β₁, g, hβ₁, g1, g2, g3, h1⟩ := h.smooth_gauge
  choose hl Φ Ψ hΦ hΨ hrep heig hB using h1
  refine ⟨⟨β₁, hβ₁, g, g2, fun i β₀ hb => hl β₀ (hβ₁.trans hb.le) hb i,
    fun i β₀ h₀ => if hb : β₁ < β₀ then Φ β₀ h₀ hb i else 0,
    fun i β₀ h₀ => if hb : β₁ < β₀ then Ψ β₀ h₀ hb i else 0,
    fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_,
    fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_, fun i β₀ hb => hB β₀ (hβ₁.trans hb.le) hb i⟩, g1,
    fun i hi β hβ => ?_⟩
  · rw [dite_eq_left hb]; exact hΦ β₀ h₀ hb i
  · rw [dite_eq_left hb]; exact hΨ β₀ h₀ hb i
  · rw [dite_eq_left hb]; exact (hrep β₀ h₀ hb i).mono fun β q hβ => (q hβ).1
  · rw [dite_eq_left hb]; exact (hrep β₀ h₀ hb i).mono fun β q hβ => (q hβ).2
  · rw [dite_eq_left hb]
    filter_upwards [heig β₀ h₀ hb i, Ioi_mem_nhds hb] with β q1 q2
    rw [opDom_apply]
    exact (q1 (hβ₁.trans (le_of_lt q2))).1
  · rw [dite_eq_left hb]
    filter_upwards [heig β₀ h₀ hb i, Ioi_mem_nhds hb] with β q1 q2 w
    rw [opDom_apply]
    exact (q1 (hβ₁.trans (le_of_lt q2))).2.2 _
  · have := g3 i hi β
    unfold hilbSq at this
    rwa [dite_eq_left hβ] at this

namespace SmoothModes

variable {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ} (G : SmoothModes PF lam) (i : ModeIdx)
  {β₀ : ℝ} (h₀ : βmin ≤ β₀)

/-- The normalized column `φ_i` at `β₀`, as an element of `𝒟₀`. -/
noncomputable def phiD : dom0Submodule (PF.coupled β₀ h₀).ha := G.Φ i β₀ h₀ β₀

/-- The normalized column `φ_i` at `β₀`. -/
noncomputable def phi : H2Space (refA ν β₀) := dom0Incl (PF.coupled β₀ h₀).ha (G.phiD i h₀)

/-- The normalized row `ψ_i` at `β₀`. -/
noncomputable def psi : H2Space (refA ν β₀) →L[ℂ] ℂ := G.Ψ i β₀ h₀ β₀

/-- **The parameter derivative `φ̇_i = β∂_βφ_{i,β}`** at `β₀`, an element of the fixed domain. -/
noncomputable def phiDot : dom0Submodule (PF.coupled β₀ h₀).ha :=
  ((β₀ : ℝ) : ℂ) • deriv (G.Φ i β₀ h₀) β₀

/-- **The parameter derivative `ψ̇_i = β∂_βψ_{i,β}`** at `β₀`, a functional on the fixed space. -/
noncomputable def psiDot : H2Space (refA ν β₀) →L[ℂ] ℂ :=
  ((β₀ : ℝ) : ℂ) • deriv (G.Ψ i β₀ h₀) β₀

/-- The parameter derivative `λ̇_i = βλ_i'(β)` at `β₀`. -/
noncomputable def lamDot (_ : SmoothModes PF lam) (i : ModeIdx) (β₀ : ℝ) : ℝ := β₀ * deriv (lam i) β₀

/-- **The reduced resolvent `S_i = (λ_i − 𝓛)⁻¹(I − Π_i)`** at `β₀`. -/
noncomputable def redS (_ : SmoothModes PF lam) (i : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) :
    H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) :=
  cauchyRes (PF.coupled β₀ h₀).res ((PF.five β₀ h₀).eig i : ℂ) ((PF.five β₀ h₀).rad i)
    ((PF.five β₀ h₀).eig i : ℂ)

/-- The connection coefficient `γ_i = ψ_i(φ̇_i)`. -/
noncomputable def gam : ℂ := G.psi i h₀ (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀))

variable (hb : G.βs < β₀)

include hb in
lemma phi_eq : G.phi i h₀ = (G.g i β₀ : ℂ) • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := by
  have h1 := (G.Φ_rep i β₀ h₀ hb).self_of_nhds h₀
  exact h1.trans (congrArg _ (phi_eq_toX2 (PF.five β₀ h₀) i).symm)

include hb in
lemma psi_eq (U : H2Space (refA ν β₀)) :
    G.psi i h₀ U = (G.g i β₀ : ℂ)⁻¹ * (PF.five β₀ h₀).psi i U :=
  (G.Ψ_rep i β₀ h₀ hb).self_of_nhds h₀ U U (sameFn_refl U)

include hb in
/-- `ψ_i(φ_j) = δ_ij`. -/
lemma psi_phi (j : ModeIdx) : G.psi i h₀ (G.phi j h₀) = if i = j then 1 else 0 := by
  rw [G.phi_eq j h₀ hb, map_smul, G.psi_eq i h₀ hb, (PF.five β₀ h₀).hbiorth, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_one,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (G.g_ne i β₀))]
  · rw [ite_eq_right hij, mul_zero, mul_zero]

include hb in
lemma phi_ne_zero' : G.phi i h₀ ≠ 0 := by
  intro h0
  have h1 := G.psi_phi i h₀ hb i
  rw [h0, map_zero, ite_eq_left rfl] at h1
  exact zero_ne_one h1

include hb in
/-- `𝓛φ_i = λ_iφ_i`. -/
lemma op_phi : (PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha (G.phiD i h₀)) =
    (lam i β₀ : ℂ) • G.phi i h₀ := by
  rw [← opDom_self]
  exact (G.Φ_eig i β₀ h₀ hb).self_of_nhds

include hb in
/-- `ψ_i𝓛 = λ_iψ_i` on the domain. -/
lemma psi_op (w : dom0Submodule (PF.coupled β₀ h₀).ha) :
    G.psi i h₀ ((PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha w)) =
      (lam i β₀ : ℂ) * G.psi i h₀ (dom0Incl (PF.coupled β₀ h₀).ha w) := by
  rw [← opDom_self]
  exact (G.Ψ_eig i β₀ h₀ hb).self_of_nhds w

include hb in
lemma hasDerivAt_Φ : HasDerivAt (G.Φ i β₀ h₀) (deriv (G.Φ i β₀ h₀) β₀) β₀ :=
  ((G.Φ_C1 i β₀ h₀ hb).differentiableAt one_ne_zero).hasDerivAt

include hb in
lemma hasDerivAt_Ψ : HasDerivAt (G.Ψ i β₀ h₀) (deriv (G.Ψ i β₀ h₀) β₀) β₀ :=
  ((G.Ψ_C1 i β₀ h₀ hb).differentiableAt one_ne_zero).hasDerivAt

include hb in
lemma hasDerivAt_lam : HasDerivAt (lam i) (deriv (lam i) β₀) β₀ :=
  ((G.lam_C1 i β₀ hb).differentiableAt one_ne_zero).hasDerivAt

end SmoothModes

/-! ### The relations between the parameter derivatives -/

/-- **`ψ̇_i(φ_j) + ψ_i(φ̇_j) = 0`** (differentiation of `ψ_i(φ_j) = δ_ij`). -/
theorem SmoothModes.biorth_dot {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ} (h : IsNamed PF lam)
    (G : SmoothModes PF lam) : ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i j : ModeIdx,
      G.psiDot i h₀ (G.phi j h₀) + G.psi i h₀ (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot j h₀)) = 0 := by
  obtain ⟨β₂, h2⟩ := h.sameFn_colIn
  refine ⟨max G.βs β₂, le_max_left _ _, fun β₀ h₀ hβ₀ i j => ?_⟩
  have hb : G.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  have hb2 : β₂ < β₀ := (le_max_right _ _).trans_lt hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  have hc : (fun β => G.Ψ i β₀ h₀ β (dom0Incl ha₀ (G.Φ j β₀ h₀ β))) =ᶠ[𝓝 β₀]
      fun _ => (if i = j then (1 : ℂ) else 0) := by
    filter_upwards [G.Φ_rep j β₀ h₀ hb, G.Ψ_rep i β₀ h₀ hb, Ioi_mem_nhds hb, Ioi_mem_nhds hb2]
      with β q1 q2 q3 q4
    have hβ : βmin ≤ β := G.hβs.trans (le_of_lt q3)
    rw [q1 hβ, map_smul, q2 hβ _ _ (h2 β hβ (le_of_lt q4) j _ _ ha₀ (PF.coupled β hβ).ha)]
    have e1 : colIn (PF.five β hβ) j (refA ν β) = ((PF.five β hβ).phi j : H2Space (refA ν β)) :=
      (phi_eq_toX2 (PF.five β hβ) j).symm
    rw [e1, (PF.five β hβ).hbiorth, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, mul_one,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (G.g_ne i β))]
    · rw [ite_eq_right hij, mul_zero, mul_zero]
  have hd := hasDerivAt_clm_apply (G.hasDerivAt_Ψ i h₀ hb)
    (hasDerivAt_clm_const (T := dom0Incl ha₀) (G.hasDerivAt_Φ j h₀ hb))
  have hd0 := (hasDerivAt_const β₀ (if i = j then (1 : ℂ) else 0)).congr_of_eventuallyEq hc
  have he := hd.unique hd0
  have e1 : G.psiDot i h₀ (G.phi j h₀) = ((β₀ : ℝ) : ℂ) * (deriv (G.Ψ i β₀ h₀) β₀
      (dom0Incl ha₀ (G.Φ j β₀ h₀ β₀))) := rfl
  have e2 : G.psi i h₀ (dom0Incl ha₀ (G.phiDot j h₀)) = ((β₀ : ℝ) : ℂ) *
      G.Ψ i β₀ h₀ β₀ (dom0Incl ha₀ (deriv (G.Φ j β₀ h₀) β₀)) := by
    unfold SmoothModes.phiDot SmoothModes.psi
    rw [map_smul, map_smul, smul_eq_mul]
  rw [e1, e2, ← mul_add, he, mul_zero]

/-- **The differentiated eigenvalue equations** at every large `β₀`: `𝓛̇φ_i + 𝓛φ̇_i = λ̇_iφ_i + λ_iφ̇_i` and
`ψ̇_i𝓛 + ψ_i𝓛̇ = λ̇_iψ_i + λ_iψ̇_i` on the domain. -/
theorem SmoothModes.eig_dot {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}
    (G : SmoothModes PF lam) : ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i : ModeIdx,
      (opDot (PF.coupled β₀ h₀) (G.phiD i h₀) +
          (PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha (G.phiDot i h₀)) =
        (G.lamDot i β₀ : ℂ) • G.phi i h₀ +
          (lam i β₀ : ℂ) • dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀)) ∧
      ∀ w : dom0Submodule (PF.coupled β₀ h₀).ha,
        G.psiDot i h₀ ((PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha w)) +
            G.psi i h₀ (opDot (PF.coupled β₀ h₀) w) =
          (G.lamDot i β₀ : ℂ) * G.psi i h₀ (dom0Incl (PF.coupled β₀ h₀).ha w) +
            (lam i β₀ : ℂ) * G.psiDot i h₀ (dom0Incl (PF.coupled β₀ h₀).ha w) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₂, h2⟩ := opDom_C1 hνI
  refine ⟨max G.βs β₂, le_max_left _ _, fun β₀ h₀ hβ₀ i => ?_⟩
  have hb : G.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  have hb2 : β₂ < β₀ := (le_max_right _ _).trans_lt hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  have hL := (h2 β₀ (PF.coupled β₀ h₀)).2 β₀ hb2
  have hl : HasDerivAt (fun β => (lam i β : ℂ)) ((deriv (lam i) β₀ : ℝ) : ℂ) β₀ :=
    (G.hasDerivAt_lam i hb).ofReal_comp
  have hΦ := G.hasDerivAt_Φ i h₀ hb
  have hΨ := G.hasDerivAt_Ψ i h₀ hb
  constructor
  · have d1 := hasDerivAt_clm_apply hL hΦ
    have d2 : HasDerivAt (fun β => (lam i β : ℂ) • dom0Incl ha₀ (G.Φ i β₀ h₀ β))
        ((lam i β₀ : ℂ) • dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀) +
          ((deriv (lam i) β₀ : ℝ) : ℂ) • dom0Incl ha₀ (G.Φ i β₀ h₀ β₀)) β₀ :=
      hl.smul (hasDerivAt_clm_const (T := dom0Incl ha₀) hΦ)
    have he := d1.unique (d2.congr_of_eventuallyEq (G.Φ_eig i β₀ h₀ hb))
    have e1 : opDot (PF.coupled β₀ h₀) (G.phiD i h₀) = ((β₀ : ℝ) : ℂ) •
        physOpDomDeriv canonK canonK' ν ha₀ β₀ (G.Φ i β₀ h₀ β₀) := rfl
    have e2 : (PF.coupled β₀ h₀).linOp (dom0ToDom ha₀ (G.phiDot i h₀)) = ((β₀ : ℝ) : ℂ) •
        opDom (PF.coupled β₀ h₀) β₀ (deriv (G.Φ i β₀ h₀) β₀) := by
      rw [← opDom_self]; unfold SmoothModes.phiDot; rw [map_smul]
    have e3 : dom0Incl ha₀ (G.phiDot i h₀) = ((β₀ : ℝ) : ℂ) • dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀) := by
      unfold SmoothModes.phiDot; rw [map_smul]
    rw [e1, e2, e3, ← smul_add, he, smul_add]
    unfold SmoothModes.lamDot SmoothModes.phi SmoothModes.phiD
    rw [Complex.ofReal_mul, smul_smul, smul_smul, smul_smul, add_comm, mul_comm (lam i β₀ : ℂ)]
  · intro w
    have d1 := hasDerivAt_clm_apply hΨ (hasDerivAt_clm_apply hL (hasDerivAt_const β₀ w))
    have d2 : HasDerivAt (fun β => (lam i β : ℂ) * G.Ψ i β₀ h₀ β (dom0Incl ha₀ w))
        (((deriv (lam i) β₀ : ℝ) : ℂ) * G.Ψ i β₀ h₀ β₀ (dom0Incl ha₀ w) +
          (lam i β₀ : ℂ) * (deriv (G.Ψ i β₀ h₀) β₀ (dom0Incl ha₀ w) + G.Ψ i β₀ h₀ β₀ 0)) β₀ :=
      hl.mul (hasDerivAt_clm_apply hΨ (hasDerivAt_const β₀ (dom0Incl ha₀ w)))
    have he := d1.unique (d2.congr_of_eventuallyEq ((G.Ψ_eig i β₀ h₀ hb).mono fun β hβ => hβ w))
    rw [map_zero, map_zero, add_zero, add_zero] at he
    have e1 : G.psiDot i h₀ ((PF.coupled β₀ h₀).linOp (dom0ToDom ha₀ w)) = ((β₀ : ℝ) : ℂ) *
        deriv (G.Ψ i β₀ h₀) β₀ (opDom (PF.coupled β₀ h₀) β₀ w) := by
      rw [opDom_self]; rfl
    have e2 : G.psi i h₀ (opDot (PF.coupled β₀ h₀) w) = ((β₀ : ℝ) : ℂ) *
        G.Ψ i β₀ h₀ β₀ (physOpDomDeriv canonK canonK' ν ha₀ β₀ w) := by
      unfold opDot SmoothModes.psi
      show G.Ψ i β₀ h₀ β₀ (((β₀ : ℝ) : ℂ) • physOpDomDeriv canonK canonK' ν ha₀ β₀ w) = _
      rw [map_smul, smul_eq_mul]
    have e3 : G.psiDot i h₀ (dom0Incl ha₀ w) = ((β₀ : ℝ) : ℂ) *
        deriv (G.Ψ i β₀ h₀) β₀ (dom0Incl ha₀ w) := rfl
    rw [e1, e2, e3, ← mul_add, he]
    unfold SmoothModes.lamDot SmoothModes.psi
    rw [Complex.ofReal_mul]; ring

/-! ### The reduced resolvent and the derivative formulas -/

section Reduced

variable {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ} (G : SmoothModes PF lam) (i : ModeIdx)
  {β₀ : ℝ} (h₀ : βmin ≤ β₀)

/-- The closed discs of the package lie in the resolvent set except for the centres. -/
lemma disc_sub {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    ∀ z, dist z (S.eig i : ℂ) ≤ S.rad i → z ≠ (S.eig i : ℂ) → z ∈ nonEig D.linOp :=
  fun z hz hzn u hu => by
    rcases hz.eq_or_lt with h1 | h1
    · exact S.hcirc i (mem_sphere.mpr h1) u hu
    · by_contra h0
      have hS := S.hcirc i
      have h2 : rieszP D.res (S.eig i : ℂ) (S.rad i) (u : H2Space a) = u :=
        rieszP_eigen_in D.hres (S.hrad_pos i).le hS (D.hres_diff.continuousOn.mono hS) u hu h1
      rw [S.hpsi_riesz] at h2
      have h3 : u = S.psi i (u : H2Space a) • S.phi i := Subtype.ext h2.symm
      have h4 : D.linOp u = (S.eig i : ℂ) • (u : H2Space a) := by
        conv_lhs => rw [h3]
        rw [map_smul, S.hphi_eig, smul_comm]
        exact congrArg _ h2
      have h5 : (z - (S.eig i : ℂ)) • (u : H2Space a) = 0 := by
        rw [sub_smul, ← hu, h4, sub_self]
      rcases smul_eq_zero.mp h5 with h6 | h6
      · exact hzn (sub_eq_zero.mp h6)
      · exact h0 h6

lemma sphere_sub {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    sphere (S.eig i : ℂ) (S.rad i) ⊆ nonEig D.linOp := fun z hz =>
  disc_sub S i z (mem_sphere.mp hz).le (by
    rintro rfl
    rw [mem_sphere, dist_self] at hz
    exact absurd hz (S.hrad_pos i).ne)

/-- **`S_i` maps into the domain and `(λ_i − 𝓛)S_iU = U − Π_iU`.** -/
theorem redS_eq (U : H2Space (refA ν β₀)) :
    ∃ hm : G.redS i h₀ U ∈ (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha),
      ((PF.five β₀ h₀).eig i : ℂ) • G.redS i h₀ U - (PF.coupled β₀ h₀).linOp ⟨G.redS i h₀ U, hm⟩ =
        U - (PF.five β₀ h₀).psi i U • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := by
  have hS := sphere_sub (PF.five β₀ h₀) i
  obtain ⟨hm, h1⟩ := cauchyRes_T (PF.coupled β₀ h₀).hres ((PF.five β₀ h₀).hrad_pos i) hS
    ((PF.coupled β₀ h₀).hres_diff.continuousOn.mono hS)
    (z := ((PF.five β₀ h₀).eig i : ℂ)) (by rw [dist_self]; exact (PF.five β₀ h₀).hrad_pos i) U
  refine ⟨hm, h1.trans ?_⟩
  rw [(PF.five β₀ h₀).hpsi_riesz]

/-- `S_iU` as an element of the fixed domain. -/
noncomputable def SmoothModes.redSD (U : H2Space (refA ν β₀)) : dom0Submodule (PF.coupled β₀ h₀).ha :=
  dom0OfDom (PF.coupled β₀ h₀).ha ⟨G.redS i h₀ U, (redS_eq G i h₀ U).choose⟩

lemma redSD_incl (U : H2Space (refA ν β₀)) :
    dom0Incl (PF.coupled β₀ h₀).ha (G.redSD i h₀ U) = G.redS i h₀ U := rfl

/-- **`ψ_iS_i = 0` and `S_iφ_i = 0`.** -/
theorem redS_zero : (∀ U, (PF.five β₀ h₀).psi i (G.redS i h₀ U) = 0) ∧
    G.redS i h₀ ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) = 0 := by
  have hS := sphere_sub (PF.five β₀ h₀) i
  obtain ⟨h1, h2⟩ := cauchyRes_rieszP_zero (PF.coupled β₀ h₀).hres (PF.coupled β₀ h₀).hres_open
    (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt ((PF.five β₀ h₀).hrad_pos i) hS
    (disc_sub (PF.five β₀ h₀) i)
  have hP : ∀ U, rieszP (PF.coupled β₀ h₀).res ((PF.five β₀ h₀).eig i : ℂ) ((PF.five β₀ h₀).rad i) U =
      (PF.five β₀ h₀).psi i U • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) :=
    fun U => (PF.five β₀ h₀).hpsi_riesz i U
  constructor
  · intro U
    have h3 := congrArg (fun T : H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) => T U) h2
    have h4 : (PF.five β₀ h₀).psi i (G.redS i h₀ U) •
        ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) = 0 := by
      rw [← hP]; exact h3
    exact (smul_eq_zero.mp h4).resolve_right (phi_ne_zero _ i)
  · have h3 := congrArg (fun T : H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) =>
      T ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))) h1
    have h4 : G.redS i h₀ (rieszP (PF.coupled β₀ h₀).res ((PF.five β₀ h₀).eig i : ℂ)
        ((PF.five β₀ h₀).rad i) ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))) = 0 := h3
    rwa [hP, (PF.five β₀ h₀).hbiorth, ite_eq_left rfl, one_smul] at h4

/-- **The derivative formulas of simple eigenpairs**: with `γ_i = ψ_i(φ̇_i)`,
`ψ̇_i(U) = ψ_i(𝓛̇S_iU) − γ_iψ_i(U)` for every `U ∈ X²`, and `φ̇_i = S_i𝓛̇φ_i + γ_iφ_i`. -/
theorem SmoothModes.deriv_formulas (h : IsNamed PF lam) (G : SmoothModes PF lam) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i : ModeIdx,
      (∀ U, G.psiDot i h₀ U = G.psi i h₀ (opDot (PF.coupled β₀ h₀) (G.redSD i h₀ U)) -
        G.gam i h₀ * G.psi i h₀ U) ∧
      dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀) =
        G.redS i h₀ (opDot (PF.coupled β₀ h₀) (G.phiD i h₀)) + G.gam i h₀ • G.phi i h₀ := by
  obtain ⟨β₂, hβ₂, h2⟩ := SmoothModes.biorth_dot h G
  obtain ⟨β₃, -, h3⟩ := SmoothModes.eig_dot G
  refine ⟨max β₂ β₃, hβ₂.trans (le_max_left _ _), fun β₀ h₀ hβ₀ i => ?_⟩
  have hb2 : β₂ < β₀ := (le_max_left _ _).trans_lt hβ₀
  have hb3 : β₃ < β₀ := (le_max_right _ _).trans_lt hβ₀
  have hb : G.βs < β₀ := hβ₂.trans_lt hb2
  have hbi := h2 β₀ h₀ hb2 i i
  obtain ⟨hc, hr⟩ := h3 β₀ h₀ hb3 i
  obtain ⟨z1, z2⟩ := redS_zero G i h₀
  have hgn : (G.g i β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne i β₀)
  -- the projection in the normalized pair
  have hPi : ∀ U, (PF.five β₀ h₀).psi i U • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) =
      G.psi i h₀ U • G.phi i h₀ := by
    intro U
    rw [G.psi_eq i h₀ hb, G.phi_eq i h₀ hb, smul_smul]
    congr 1
    field_simp
  have hγ : G.psiDot i h₀ (G.phi i h₀) = -G.gam i h₀ := eq_neg_of_add_eq_zero_left hbi
  constructor
  · intro U
    obtain ⟨hm, h4⟩ := redS_eq G i h₀ U
    have h5 := hr (G.redSD i h₀ U)
    have e1 : dom0ToDom (PF.coupled β₀ h₀).ha (G.redSD i h₀ U) = ⟨G.redS i h₀ U, hm⟩ := Subtype.ext rfl
    have e2 : (PF.coupled β₀ h₀).linOp ⟨G.redS i h₀ U, hm⟩ =
        (lam i β₀ : ℂ) • G.redS i h₀ U - (U - G.psi i h₀ U • G.phi i h₀) := by
      rw [← hPi, ← h4, h.eig_eq]; abel
    have e3 : G.psi i h₀ (G.redS i h₀ U) = 0 := by rw [G.psi_eq i h₀ hb, z1, mul_zero]
    rw [e1, e2, redSD_incl, e3, mul_zero, zero_add, map_sub, map_smul, map_sub, map_smul, hγ,
      smul_eq_mul, smul_eq_mul] at h5
    linear_combination -h5
  · -- the column
    obtain ⟨W, hW⟩ : ∃ W, W = dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀) := ⟨_, rfl⟩
    have hRc : ContinuousOn (PF.coupled β₀ h₀).res
        (sphere ((PF.five β₀ h₀).eig i : ℂ) ((PF.five β₀ h₀).rad i)) :=
      (PF.coupled β₀ h₀).hres_diff.continuousOn.mono (sphere_sub (PF.five β₀ h₀) i)
    have h6 := cauchyRes_T_left (PF.coupled β₀ h₀).hres ((PF.five β₀ h₀).hrad_pos i)
      (sphere_sub (PF.five β₀ h₀) i) hRc (z := ((PF.five β₀ h₀).eig i : ℂ))
      (by rw [dist_self]; exact (PF.five β₀ h₀).hrad_pos i)
      (dom0ToDom (PF.coupled β₀ h₀).ha (G.phiDot i h₀))
    have h7 : G.redS i h₀ ((PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha (G.phiDot i h₀))) =
        (lam i β₀ : ℂ) • G.redS i h₀ W - W + G.gam i h₀ • G.phi i h₀ := by
      have e1 : ((dom0ToDom (PF.coupled β₀ h₀).ha (G.phiDot i h₀) :
          (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha)) :
            H2Space (refA ν β₀)) = W := hW.symm
      rw [e1, (PF.five β₀ h₀).hpsi_riesz, hPi] at h6
      have e2 : G.psi i h₀ W = G.gam i h₀ := by rw [hW]; rfl
      rw [e2] at h6
      rw [← h.eig_eq β₀ h₀]
      exact h6
    have h8 : (PF.coupled β₀ h₀).linOp (dom0ToDom (PF.coupled β₀ h₀).ha (G.phiDot i h₀)) =
        (G.lamDot i β₀ : ℂ) • G.phi i h₀ + (lam i β₀ : ℂ) • W -
          opDot (PF.coupled β₀ h₀) (G.phiD i h₀) := by
      rw [hW, ← hc]; abel
    have h9 : G.redS i h₀ (G.phi i h₀) = 0 := by rw [G.phi_eq i h₀ hb, map_smul, z2, smul_zero]
    rw [h8, map_sub, map_add, map_smul, map_smul, h9, smul_zero, zero_add] at h7
    rw [← hW]
    linear_combination (norm := module) h7

end Reduced

end Modes

end ThermoBlowup.Exact
