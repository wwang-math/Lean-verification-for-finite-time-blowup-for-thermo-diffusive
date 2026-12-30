import ThermoBlowup.ChartField
import ThermoBlowup.ExactProjected
import ThermoBlowup.DynVIIB3a

/-!
# The functionals of the chart as `C¹` functions of the chart variables

* `mode_C1`: `q_i = ψ_{i,β}(U)`; `pinU_C1`: `ℓ_β(U)`; `pinCoeff_C1`: `c_i = ℓφ_i`; `sigma_C1`: `σ(U) = Σ c_iq_i`;
  `pinR_C1`: `ℓ(R)`, `R = U − q_sφ_s − q_ampφ_amp`,

all for a parametric field on `|τ| < τ_max(θ)`, continuous in `(θ, p)` with their derivative in `p`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-! ### The pin on square-integrable functions -/

/-- **The pin functional on classes of functions**: it is the pin of the temperature function. -/
lemma pinH_toX2_memLp {ω : ℝ → ℝ} {ν β b : ℝ} (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β) {u v : ℝ → ℝ}
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) :
    pinH ω ν β b (toX2 b u v) = ((pinFnAt ω ν β u v : ℝ) : ℂ) := by
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP, hω.1.continuous, hω.2.1⟩
  unfold pinH
  rw [dite_eq_left hcond]
  unfold R10.pinCLM R10.pinRawCLM pinFnAt pinRaw
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
  have hsnd : ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure b)) (Lp ℂ 2 (ouMeasure b)) (toX2 b u v) =
      R10.toLpOU b (fun x => (v x : ℂ)) := rfl
  rw [hsnd, L2.inner_def]
  have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight b hcond.1 hcond.2.1 hcond.2.2).toLp
      (R10.pinWeight b ω (Dyn.refP ν β)) : Lp ℂ 2 (ouMeasure b)) x)
      ((R10.toLpOU b (fun x => (v x : ℂ)) : Lp ℂ 2 (ouMeasure b)) x)) =ᵐ[ouMeasure b]
      fun x => (starRingEnd ℂ) (R10.pinWeight b ω (Dyn.refP ν β) x) * (v x : ℂ) := by
    filter_upwards [(R10.memLp_pinWeight b hcond.1 hcond.2.1 hcond.2.2).coeFn_toLp,
      R10.toLpOU_coeFn_of_memLp hv] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure b]
  have h2 : ∫ x in Ioi 0, ouW b x • ((starRingEnd ℂ) (R10.pinWeight b ω (Dyn.refP ν β) x) * (v x : ℂ)) =
      ((∫ x in Ioi 0, ω (innerC0 + Dyn.refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
    have hne : (ouW b x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos b x).ne'
    push_cast
    field_simp
  rw [h2]
  push_cast
  ring

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}
  {Θ : Type} [TopologicalSpace Θ] [FirstCountableTopology Θ]

/-! ### Operator-valued functions of `β` -/

/-- A family of bounded functionals that is `C¹` near `β₀`, applied to a field with values in the space. -/
lemma sc1_functional {Ω : Set (Θ × PV)} (hs : SecOpen Ω) {a : ℝ} {L : ℝ → H2Space a →L[ℂ] ℂ} {β₀ : ℝ}
    (hL : ContDiffAt ℝ 1 L β₀) {u : Θ → PV → H2Space a} {u' : Θ → PV → PV →L[ℝ] H2Space a} (hu : SC1 Ω u u')
    {q₀ : Θ × PV} (hβ : q₀.2.1.1 = β₀) {N : Set ℝ} (hN : N ∈ 𝓝 β₀) :
    ∃ (U : Set (Θ × PV)) (g' : Θ → PV → PV →L[ℝ] ℝ), U ∈ 𝓝[Ω] q₀ ∧ (∀ q ∈ U, q.2.1.1 ∈ N) ∧ SecOpen (U ∩ Ω) ∧
      SC1 (U ∩ Ω) (fun θ p => (L p.1.1 (u θ p)).re) g' := by
  obtain ⟨M, hM, hLM⟩ := hL.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨W, hW, hWo, hβW⟩ := mem_nhds_iff.mp (inter_mem hN hM)
  have hcβ : Continuous fun q : Θ × PV => q.2.1.1 := by fun_prop
  have hV : IsOpen {p : PV | p.1.1 ∈ W} := hWo.preimage (by fun_prop : Continuous fun p : PV => p.1.1)
  have hLW : ContDiffOn ℝ 1 L W := by
    have h := hLM.mono (fun x hx => (hW hx).2 : W ⊆ M)
    exact h
  have h1 : ContDiffOn ℝ 1 (fun p : PV => (ContinuousLinearMap.restrictScalarsL ℂ (H2Space a) ℂ ℝ ℝ) (L p.1.1))
      {p : PV | p.1.1 ∈ W} :=
    (ContinuousLinearMap.contDiff _).comp_contDiffOn (hLW.comp cd_β.contDiffOn fun p hp => hp)
  refine ⟨{q | q.2.1.1 ∈ W}, _, mem_nhdsWithin_of_mem_nhds ((hWo.preimage hcβ).mem_nhds (by
    show q₀.2.1.1 ∈ W; rw [hβ]; exact hβW)), fun q hq => (hW hq).1, fun q hq => ?_,
    (((SC1.of_contDiffOn (Θ := Θ) (Ω := {q | q.2.1.1 ∈ W} ∩ Ω) hV h1 fun q hq => hq.1).clm_apply
      (hu.mono inter_subset_right)).clm Complex.reCLM)⟩
  have h2 : ∀ᶠ p in 𝓝 q.2, p.1.1 ∈ W := hV.mem_nhds hq.1
  filter_upwards [h2, hs q hq.2] with p a b using ⟨a, b⟩

/-- The localized field with values in `X²_b`. -/
lemma toX2_C1 {Ω : Set (Θ × PV)} (hs : SecOpen Ω) {gu gv : Θ → PV → ℝ → ℝ} {gu' gv' : Θ → PV → ℝ → PV →L[ℝ] ℝ}
    (hu : XC1 Ω gu gu') (lu : LocPoly Ω gu gu') (hv : XC1 Ω gv gv') (lv : LocPoly Ω gv gv') {b : ℝ} (hb : 0 < b) :
    ∃ D : Θ → PV → PV →L[ℝ] H2Space b, SC1 Ω (fun θ p => toX2 b (gu θ p) (gv θ p)) D ∧
      ∀ q ∈ Ω, ∀ e, D q.1 q.2 e = toX2 b (fun x => gu' q.1 q.2 x e) (fun x => gv' q.1 q.2 x e) := by
  obtain ⟨Du, h1, e1⟩ := hu.toLp hs lu hb
  obtain ⟨Dv, h2, e2⟩ := hv.toLp hs lv hb
  exact ⟨_, h1.prodMk h2, fun q hq e => Prod.ext (e1 q hq e) (e2 q hq e)⟩

section Rows

variable (h : IsNamed PF lam) (G : SmoothModes PF lam)

/-- **The modal coefficients `q_i = ψ_{i,β}(U)`** are `C¹` in the chart variables. -/
theorem mode_C1 (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β₂, β₁ ≤ β₂ → G.βs ≤ β₂ → ∀ {Θ : Type} [TopologicalSpace Θ] [FirstCountableTopology Θ]
      {τmax : Θ → EReal} {F Ft Fx T Tt Tx : Θ → ℝ → ℝ → ℝ}, FlowC1 τmax F Ft Fx → FlowC1 τmax T Tt Tx →
      ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ → ∀ i : ModeIdx, ∃ f' : Θ → PV → PV →L[ℝ] ℝ,
        SC1 (chartDom β₂ τmax) (fun θ p => if hβ : βmin ≤ p.1.1 then (st p).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) f' := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := field_C1 hν hρ
  refine ⟨β₁, hβ₁, fun β₂ hb₁ hbs Θ _ _ τmax F Ft Fx T Tt Tx hF hT R χ hχ i => ⟨_, SC1.of_local ?_⟩⟩
  obtain ⟨Vu, Vv, Uu, Uv, -, -, ⟨jU, lU⟩, ⟨jV, lV⟩, -⟩ := h1 hF hT hχ
  have hsub := chartDom_mono hb₁ τmax
  intro q₀ h₀
  have hb0 : G.βs < q₀.2.1.1 := lt_of_le_of_lt hbs h₀.1
  have hm0 : βmin ≤ q₀.2.1.1 := G.hβs.trans hb0.le
  have ha₀ := (PF.coupled q₀.2.1.1 hm0).ha
  obtain ⟨D, hD, -⟩ := toX2_C1 (secOpen_chartDom β₁ τmax) jU lU jV lV ha₀
  obtain ⟨U, g', hU, hUN, hUs, hg'⟩ := sc1_functional (secOpen_chartDom β₂ τmax) (G.Ψ_C1 i q₀.2.1.1 hm0 hb0)
    (hD.mono hsub) (q₀ := q₀) rfl (G.Ψ_rep i q₀.2.1.1 hm0 hb0)
  refine ⟨U, _, g', hU, hUs, hg', fun q hq => ?_⟩
  have hbq : βmin ≤ q.2.1.1 := G.hβs.trans (hbs.trans hq.2.1.le)
  have haq := (PF.coupled q.2.1.1 hbq).ha
  have hrep := hUN q hq.1 hbq _ _ (sameFn_toX2 (memLp_of_locPoly jU lU ha₀ (hsub hq.2)).1
    (memLp_of_locPoly jV lV ha₀ (hsub hq.2)).1 (memLp_of_locPoly jU lU haq (hsub hq.2)).1
    (memLp_of_locPoly jV lV haq (hsub hq.2)).1)
  rw [dite_eq_left hbq, hrep, hg, Complex.ofReal_one, inv_one, one_mul]
  rfl

include h in
/-- **The pin coefficients `c_i(β)`** are `C¹`. -/
theorem pinCoeff_C1 (hg : ∀ i β, G.g i β = 1) : ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β₂, β₁ ≤ β₂ → G.βs ≤ β₂ → ∀ i : ModeIdx,
    ContDiffOn ℝ 1 (fun β => if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff i else 0) (Ioi β₂) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := pinH_C1 hν PF.hwPin
  obtain ⟨β₃, h3⟩ := h.columns_classical
  refine ⟨max (max β₁ β₃) 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun β₂ hb₁ hbs i β₀ hβ₀ => ?_⟩
  simp only [max_le_iff] at hb₁
  have hb0 : G.βs < β₀ := lt_of_le_of_lt hbs hβ₀
  have hm0 : βmin ≤ β₀ := G.hβs.trans hb0.le
  have ha₀ := (PF.coupled β₀ hm0).ha
  have c1 : ContDiffAt ℝ 1 (fun β => ContinuousLinearMap.restrictScalarsL ℂ (H2Space (refA ν β₀)) ℂ ℝ ℝ
      (pinH ω ν β (refA ν β₀))) β₀ :=
    (ContinuousLinearMap.contDiff _).contDiffAt.comp β₀
      ((h1 β₀ (lt_of_le_of_lt hb₁.1.1 hβ₀)).2 (refA ν β₀) ha₀)
  have c2 : ContDiffAt ℝ 1 (fun β => dom0Incl (PF.coupled β₀ hm0).ha (G.Φ i β₀ hm0 β)) β₀ :=
    ((dom0Incl (PF.coupled β₀ hm0).ha).restrictScalars ℝ).contDiff.contDiffAt.comp β₀ (G.Φ_C1 i β₀ hm0 hb0)
  have c3 : ContDiffAt ℝ 1 (fun β => (pinH ω ν β (refA ν β₀)
      (dom0Incl (PF.coupled β₀ hm0).ha (G.Φ i β₀ hm0 β))).re) β₀ :=
    Complex.reCLM.contDiff.contDiffAt.comp β₀ (c1.clm_apply c2)
  refine (c3.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [G.Φ_rep i β₀ hm0 hb0, Ioi_mem_nhds hβ₀] with β q1 q2
  have hbq : βmin ≤ β := G.hβs.trans (hbs.trans (le_of_lt q2))
  obtain ⟨k1, k2⟩ := h3 β hbq (hb₁.1.2.trans (le_of_lt q2)) i
  rw [dite_eq_left hbq, q1 hbq, hg, Complex.ofReal_one, one_smul]
  have hP := (h1 β (lt_of_le_of_lt hb₁.1.1 q2)).1
  show _ = (pinH ω ν β (refA ν β₀) (toX2 (refA ν β₀) ((PF.five β hbq).phiU i) ((PF.five β hbq).phiV i))).re
  rw [pinH_toX2_memLp PF.hwPin hP (memLp_complex (k2.memLp0 ha₀)), Complex.ofReal_re,
    ← VIIB.pinCoeff_eq_pinFnAt]

/-- **The pin `ℓ_β(U)`** is `C¹` in the chart variables. -/
theorem pinU_C1 (hω : IsPinWeight ω) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {Θ : Type} [TopologicalSpace Θ] [FirstCountableTopology Θ]
      {τmax : Θ → EReal} {F Ft Fx T Tt Tx : Θ → ℝ → ℝ → ℝ}, FlowC1 τmax F Ft Fx → FlowC1 τmax T Tt Tx →
      ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ → ∃ f' : Θ → PV → PV →L[ℝ] ℝ,
        SC1 (chartDom β₁ τmax) (fun θ p => pinFnAt ω ν p.1.1 ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ))) f' := by
  obtain ⟨β₂, hβ₂, h1⟩ := field_C1 hν hρ
  obtain ⟨β₃, h3⟩ := pinH_C1 hν hω
  refine ⟨max β₂ β₃, lt_of_lt_of_le hβ₂ (le_max_left _ _), fun {Θ} _ _ {τmax F Ft Fx T Tt Tx} hF hT {R χ} hχ =>
    ⟨_, SC1.of_local ?_⟩⟩
  obtain ⟨Vu, Vv, Uu, Uv, -, -, ⟨jU, lU⟩, ⟨jV, lV⟩, -⟩ := h1 hF hT hχ
  have hsub := chartDom_mono (le_max_left β₂ β₃) τmax
  intro q₀ h₀
  have hb0 : β₃ < q₀.2.1.1 := (le_max_right _ _).trans_lt h₀.1
  obtain ⟨D, hD, -⟩ := toX2_C1 (secOpen_chartDom β₂ τmax) jU lU jV lV one_pos
  obtain ⟨U, g', hU, -, hUs, hg'⟩ := sc1_functional (secOpen_chartDom (max β₂ β₃) τmax) ((h3 _ hb0).2 1 one_pos)
    (hD.mono hsub) (q₀ := q₀) rfl univ_mem
  refine ⟨U, _, g', hU, hUs, hg', fun q hq => ?_⟩
  have hP := (h3 q.2.1.1 ((le_max_right _ _).trans_lt hq.2.1)).1
  rw [pinH_toX2_memLp hω hP (memLp_of_locPoly jV lV one_pos (hsub hq.2)).1, Complex.ofReal_re]

end Rows

end ThermoBlowup.ChartC1
