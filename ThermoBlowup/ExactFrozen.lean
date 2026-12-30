/-
Copyright (c) 2026. All rights reserved.

# The output-frozen equation along the chart

* `voc_bdd`: the variation of constants formula for a bounded forcing;
* `rem_classical`: the projected field `R` consists of classical Neumann functions;
* `rem_deriv_up`: the equation of `R` at time `t` read in the space `X_s²`, `a_t ≤ a_s`;
* **`frozen_equation`**: Lemma `fimiv7:defect` along the chart, `(W̄, k̄)' = B_s(W̄, k̄) + 𝔉_s(t)` in
  `X_s² × ℂ`.
-/
import ThermoBlowup.ExactEnvelope

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Variation of constants with a bounded forcing -/

section Voc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω θ M : ℝ}

/-- **Variation of constants for a bounded forcing.** No continuity of the forcing is assumed: the integrand
is a derivative, hence measurable. -/
theorem voc_bdd (hS : Sectorial.IsSectorial T U R ω θ M) (hD : Dense (D : Set E)) {u f : ℝ → E}
    {s₀ s K : ℝ} (hss : s₀ ≤ s) (huD : ∀ t ∈ Ioo s₀ s, u t ∈ D)
    (hu : ∀ t (ht : t ∈ Ioo s₀ s), HasDerivAt u (T ⟨u t, huD t ht⟩ + f t) t)
    (hucont : ContinuousOn u (Icc s₀ s)) (hf : ∀ t ∈ Ioo s₀ s, ‖f t‖ ≤ K) :
    IntervalIntegrable (fun t => Sectorial.semigroup R ω θ (s - t) (f t)) volume s₀ s ∧
      u s = Sectorial.semigroup R ω θ (s - s₀) (u s₀) +
        ∫ t in s₀..s, Sectorial.semigroup R ω θ (s - t) (f t) := by
  let Sr : ℝ → E →L[ℝ] E := fun τ => (Sectorial.semigroup R ω θ τ).restrictScalars ℝ
  obtain ⟨B, hB⟩ : ∃ B, B = Sectorial.semigroupBound θ M * Real.exp (max (ω * (s - s₀)) 0) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (Sectorial.semigroupBound_pos θ M).le (Real.exp_pos _).le
  have hMb : ∀ τ ∈ Icc (0 : ℝ) (s - s₀), ‖Sr τ‖ ≤ B := by
    intro τ hτ
    show ‖(Sectorial.semigroup R ω θ τ).restrictScalars ℝ‖ ≤ B
    rw [ContinuousLinearMap.norm_restrictScalars, hB]
    refine (Sectorial.norm_semigroup_le hS hτ.1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Sectorial.semigroupBound_pos θ M).le
    rcases le_or_gt 0 ω with hω0 | hω0
    · exact (mul_le_mul_of_nonneg_left hτ.2 hω0).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ.1).trans (le_max_right _ _)
  have hstrong : ∀ x : E, ContinuousOn (fun τ => Sr τ x) (Icc 0 (s - s₀)) := fun x =>
    (Sectorial.semigroup_continuousOn hS hD x).mono Icc_subset_Ici_self
  have hmaps : MapsTo (fun t => s - t) (Icc s₀ s) (Icc 0 (s - s₀)) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsc : Continuous (fun t : ℝ => s - t) := continuous_const.sub continuous_id
  have hMS : ∀ t ∈ Icc s₀ s, ‖Sr (s - t)‖ ≤ B := fun t ht => hMb _ (hmaps ht)
  have hcomp : ∀ x, ContinuousOn (fun t => Sr (s - t) x) (Icc s₀ s) := fun x =>
    (hstrong x).comp hsc.continuousOn hmaps
  have hgcont : ContinuousOn (fun t => Sr (s - t) (u t)) (Icc s₀ s) := fun t ht =>
    strong_continuousWithinAt (φ := fun t => s - t) hMS (hcomp (u t) t ht) (hucont t ht)
  have hgderiv : ∀ t ∈ Ioo s₀ s, HasDerivAt (fun t => Sr (s - t) (u t)) (Sr (s - t) (f t)) t := by
    intro t ht
    have hτ1 : 0 < s - t := by linarith [ht.2]
    have hτ2 : s - t < s - s₀ := by linarith [ht.1]
    have hnhds : Icc 0 (s - s₀) ∈ 𝓝 (s - t) := Icc_mem_nhds hτ1 hτ2
    have hMev : ∀ᶠ σ in 𝓝 (s - t), ‖Sr σ‖ ≤ B := Filter.mem_of_superset hnhds fun σ hσ => hMb σ hσ
    have hca : ContinuousAt (fun τ => Sr τ (T ⟨u t, huD t ht⟩ + f t)) (s - t) :=
      (hstrong _).continuousAt hnhds
    have hgen : HasDerivAt (fun τ => Sr τ (u t)) (Sr (s - t) (T ⟨u t, huD t ht⟩)) (s - t) :=
      Sectorial.semigroup_hasDerivAt_apply hS hτ1 ⟨u t, huD t ht⟩
    have h := strong_product_rule hMev hca hgen (hu t ht)
    refine h.congr_deriv ?_
    rw [map_add]; abel
  have hbd : ∀ t ∈ Ioo s₀ s, ‖Sr (s - t) (f t)‖ ≤ B * K := fun t ht =>
    ((Sr (s - t)).le_opNorm _).trans (mul_le_mul (hMS t (Ioo_subset_Icc_self ht)) (hf t ht)
      (norm_nonneg _) hB0)
  have hint : IntervalIntegrable (fun t => Sr (s - t) (f t)) volume s₀ s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hss]
    have hm : AEStronglyMeasurable (fun t => Sr (s - t) (f t)) (volume.restrict (Ioo s₀ s)) := by
      refine (stronglyMeasurable_deriv (fun t => Sr (s - t) (u t))).aestronglyMeasurable.congr ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      exact (hgderiv t ht).deriv
    refine Integrable.mono' (integrable_const (B * K)) hm ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact hbd t ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hss hgcont hgderiv hint
  refine ⟨hint, ?_⟩
  have e0 : Sr (s - s) (u s) = u s := by
    show Sectorial.semigroup R ω θ (s - s) (u s) = u s
    rw [sub_self, Sectorial.semigroup_zero]; rfl
  have e1 : ∫ t in s₀..s, Sectorial.semigroup R ω θ (s - t) (f t) =
      Sr (s - s) (u s) - Sr (s - s₀) (u s₀) := hFTC
  rw [e1, e0]
  show u s = Sr (s - s₀) (u s₀) + _
  abel

end Voc

/-! ### The projected field in larger Gaussian spaces -/

section Rem

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The inclusion of the class of a pair of functions. -/
lemma incl2_toX2 {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ} (m1 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (m2 : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) (m3 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b))
    (m4 : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) : incl2 hab (toX2 a u v) = toX2 b u v := by
  refine Prod.ext ?_ ?_
  · show inclCLM hab (R10.toLpOU a (fun x => (u x : ℂ))) = R10.toLpOU b (fun x => (u x : ℂ))
    rw [R10.toLpOU_eq_of_memLp m1, R10.toLpOU_eq_of_memLp m3]
    exact incl_toLp hab m1 m3
  · show inclCLM hab (R10.toLpOU a (fun x => (v x : ℂ))) = R10.toLpOU b (fun x => (v x : ℂ))
    rw [R10.toLpOU_eq_of_memLp m2, R10.toLpOU_eq_of_memLp m4]
    exact incl_toLp hab m2 m4

/-- The class of a pair of classical Neumann functions lies in the domain of every Gaussian space. -/
lemma toX2_mem_dom {b : ℝ} (hb : 0 < b) {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} (hu : ClassicalNeumann u u₁ u₂)
    (hv : ClassicalNeumann v v₁ v₂) : toX2 b u v ∈ (ouDomain hb).prod (ouDomain hb) := by
  have e1 : toX2 b u v = (hu.toH hb, hv.toH hb) :=
    Prod.ext (toLpOU_eq_toH hb hu fun x hx => rfl) (toLpOU_eq_toH hb hv fun x hx => rfl)
  rw [e1]
  exact Submodule.mem_prod.mpr ⟨hu.mem_ouDomain hb, hv.mem_ouDomain hb⟩

lemma incl2_toX2_classical {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂) :
    incl2 hab (toX2 a u v) = toX2 b u v :=
  incl2_toX2 hab (memLp_complex (hu.memLp0 ha)) (memLp_complex (hv.memLp0 ha))
    (memLp_complex (hu.memLp0 hb)) (memLp_complex (hv.memLp0 hb))

/-- **The pin on classical pairs**, in any Gaussian space, is the pin of the temperature function. -/
lemma pinH_toX2 {β b : ℝ} (hb : 0 < b) (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β)
    {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂) :
    pinH ω ν β b (toX2 b u v) = ((pinFnAt ω ν β u v : ℝ) : ℂ) := by
  have hm := toX2_mem_dom hb hu hv
  rw [pinH_eq_pinX hb hω hP hm]
  have e2 : (toX2 b u v).2 = hv.toH hb := toLpOU_eq_toH hb hv fun x hx => rfl
  have h1 : R10.pinRawX hb ω (Dyn.refP ν β) (toX2 b u v) = ((pinRaw ω (Dyn.refP ν β) v : ℝ) : ℂ) := by
    show R10.pinRawC ω (Dyn.refP ν β) (ouRep hb (toX2 b u v).2) = _
    rw [← R10.pinRawC_ofReal]
    refine pinRawC_congr fun x hx => ?_
    rw [e2]
    exact (classicalNeumann_ouRep_eq hb hv).1 x hx.le
  unfold R10.pinX
  rw [h1]
  unfold pinFnAt
  push_cast
  rfl

/-- **The projected field `R` consists of classical Neumann functions** at every interior time. -/
theorem rem_classical (h : IsNamed PF lam) : ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ}
    {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
    ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ t ∈ Ioo s₀ s₁, ∀ (ht : βmin ≤ y.β t),
      (∃ u₁ u₂, ClassicalNeumann ((y.state t).remRu PF ρ χ F T ht) u₁ u₂) ∧
        ∃ v₁ v₂, ClassicalNeumann ((y.state t).remRv PF ρ χ F T ht) v₁ v₂ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := aug_classical
  obtain ⟨β₂, h2⟩ := h.columns_classical
  refine ⟨max βmin (max β₁ β₂), le_max_left _ _, ?_⟩
  intro ρ R χ F₀ T₀ τmax F T y s₀ s₁ H t ht hβ
  have hb := (H.large t ht).1
  simp only [max_lt_iff] at hb
  obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h1 ν hνI H.cut H.ctx t ht hb.2.1.le
  obtain ⟨ws, ws'⟩ := h2 (y.β t) hβ hb.2.2.le .weak
  obtain ⟨wa, wa'⟩ := h2 (y.β t) hβ hb.2.2.le .amp
  obtain ⟨Qs, hQs⟩ : ∃ Q, Q = (y.state t).modeQ PF ρ χ F T hβ .weak := ⟨_, rfl⟩
  obtain ⟨Qa, hQa⟩ : ∃ Q, Q = (y.state t).modeQ PF ρ χ F T hβ .amp := ⟨_, rfl⟩
  refine ⟨⟨_, _, ClassicalNeumann.congr (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul cu ws (-Qs)) wa
    (-Qa)) fun x hx => ?_⟩, _, _, ClassicalNeumann.congr (ClassicalNeumann.add_mul
    (ClassicalNeumann.add_mul cv ws' (-Qs)) wa' (-Qa)) fun x hx => ?_⟩
  · show (y.state t).augUu ν ρ χ F x -
        (y.state t).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β t) hβ).phiU .weak x -
      (y.state t).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β t) hβ).phiU .amp x = _
    rw [← hQs, ← hQa]; ring
  · show (y.state t).augUv ν ρ χ T x -
        (y.state t).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β t) hβ).phiV .weak x -
      (y.state t).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β t) hβ).phiV .amp x = _
    rw [← hQs, ← hQa]; ring

/-- **The equation of `R` at time `t` read in a larger Gaussian space `X_s²`**, `a(β(t)) ≤ a(β(s))`:
`R'(t) = 𝓛_tR + ε_tR + H^♮_t`, with the realization of `𝓛_t = 𝓛_{β(t)}` on the domain of `X_s²`. -/
theorem rem_deriv_up (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ t ∈ Ioo s₀ s₁, ∀ (ht : βmin ≤ y.β t) {β : ℝ} (_ : β₁ < β) (hβ : βmin ≤ β)
        (hab : refA ν (y.β t) ≤ refA ν β),
        ∃ hm : remCurve PF ρ χ F T y (refA ν β) t ∈
            (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
          HasDerivAt (remCurve PF ρ χ F T y (refA ν β))
            (fixedOp (PF.coupled β hβ) (y.β t) ⟨_, hm⟩ +
              (((y.state t).eps ν ρ : ℝ) : ℂ) • remCurve PF ρ χ F T y (refA ν β) t +
              incl2 hab (G.Hnat ht (toX2 (refA ν (y.β t)) (sourceGUc_u ν ρ χ F T y t)
                (sourceGUc_v ν ρ χ F T y t)) (remCurve PF ρ χ F T y (refA ν (y.β t)) t)
                (((y.state t).speedE ν ρ : ℝ) : ℂ) ((G.coef ρ χ F T y .weak t : ℝ) : ℂ)
                ((G.coef ρ χ F T y .amp t : ℝ) : ℂ))) t := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.rem_evolution h G hρ
  obtain ⟨β₂, -, h2⟩ := rem_classical h
  obtain ⟨β₃, h3⟩ := fixedOp_down hνI
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H t ht hβt β hβ1 hβ hab
  have H1 := H.mono (le_max_left β₁ (max β₂ β₃))
  have H2 := H.mono ((le_max_left β₂ β₃).trans (le_max_right β₁ _))
  have hat := (PF.coupled (y.β t) hβt).ha
  have hb := (PF.coupled β hβ).ha
  simp only [max_lt_iff] at hβ1
  have hbt := (H.large t ht).1
  simp only [max_lt_iff] at hbt
  obtain ⟨hm, dR, -, -⟩ := h1 H1 t ht hβt
  -- the curve in the larger space
  have hev : ∀ᶠ r in 𝓝 t, incl2 hab (remCurve PF ρ χ F T y (refA ν (y.β t)) r) =
      remCurve PF ρ χ F T y (refA ν β) r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hβr : βmin ≤ y.β r := G.hβs.trans (hβ₁.trans (H1.large r hr).1.le)
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h2 H2 r hr hβr
    unfold remCurve
    rw [dite_eq_left hβr, dite_eq_left hβr]
    exact incl2_toX2_classical hat hb hab cu cv
  have e0 := hev.self_of_nhds
  obtain ⟨hm', hop⟩ := h3 β hβ1.2.2.le (y.β t) hbt.2.2.le (PF.coupled β hβ) (PF.coupled (y.β t) hβt) hab
    ⟨_, hm⟩
  have hmem : remCurve PF ρ χ F T y (refA ν β) t ∈
      (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by rw [← e0]; exact hm'
  refine ⟨hmem, ?_⟩
  have d1 := (hasDerivAt_clm_const (T := incl2 hab) dR).congr_of_eventuallyEq
    (hev.mono fun r hr => hr.symm)
  refine d1.congr_deriv ?_
  rw [map_add, map_add, map_smul, e0, ← hop]
  have e1 : (⟨incl2 hab (remCurve PF ρ χ F T y (refA ν (y.β t)) t), hm'⟩ :
      (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) = ⟨_, hmem⟩ := Subtype.ext e0
  rw [e1]

end Rem

/-! ### The frozen equation -/

section Frozen

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- `ran Π ⊂ D(𝓛)` for the central projection. -/
lemma projCentral_mem {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (V : H2Space a) :
    S.projCentral V ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
  (rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc (D.hres_diff.continuousOn.mono S.hcentralCirc)
    V).choose

/-- The finite-rank operator `(𝓛 + a)Π` on the central range. -/
noncomputable def cenOp {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (V : H2Space a) : H2Space a :=
  D.linOp ⟨S.projCentral V, projCentral_mem S V⟩ + (a : ℂ) • S.projCentral V

/-- `𝒜 = 𝓛 − (𝓛 + a)Π`. -/
lemma artOp_eq {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (u : (ouDomain D.ha).prod (ouDomain D.ha)) : S.artOp u = D.linOp u - cenOp S (u : H2Space a) := by
  have hPT := (rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc
    (D.hres_diff.continuousOn.mono S.hcentralCirc) (u : H2Space a)).choose_spec
  have e : S.artOp u = D.linOp u +
      artificialPerturb D.res 0 S.centralRad (a : ℂ) (u : H2Space a) := rfl
  rw [e, sub_eq_add_neg]
  congr 1
  unfold artificialPerturb cenOp
  show -(((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res (fun z => z) 0 S.centralRad) (u : H2Space a) +
    (a : ℂ) • rieszP D.res 0 S.centralRad (u : H2Space a)) = _
  rw [neg_inj]
  congr 1
  exact hPT.symm

/-- **The divided augmented state** `(W̄_t, k̄_t)`, `W̄ = J⁻¹(R − kF_a)`, `k̄ = J⁻¹k`, `J(s₀) = 1`, read in
`L²(e^{−bx²/2})² × ℂ`. -/
noncomputable def augCurve (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ b t : ℝ) : AugSpace b :=
  (((y.factorJ ν ρ s₀ t)⁻¹ : ℂ) • (remCurve PF ρ χ F T y b t -
    ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b), ((y.k t / y.factorJ ν ρ s₀ t : ℝ) : ℂ))

/-- **The scalar `E_st = (P_tℓ_t − P_sℓ_s)W̄_t − ε_tk̄_t`** of `(fimiv7:Est)`, at the state `X = (W̄_t, k̄_t)`. -/
noncomputable def frozenE (ω : ℝ → ℝ) (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (β t : ℝ)
    (X : AugSpace (refA ν β)) : ℂ :=
  ((Dyn.refP ν (y.β t) : ℂ) * pinH ω ν (y.β t) (refA ν β) X.1 -
    (Dyn.refP ν β : ℂ) * pinH ω ν β (refA ν β) X.1) - (((y.state t).eps ν ρ : ℝ) : ℂ) * X.2

open Classical in
/-- **The defect `J_st`** of `(fimiv7:J)` at the state `X = (W̄_t, k̄_t)`, with output parameter `β = β(s)`:
`J_st = (𝓛_t − 𝓛_s)W̄_t + k̄_t{2a_tF_t + 2μ_tF_t⁰ − 2a_sF_s − 2μ_sF_s⁰}
  + (𝓛_s + a_s)Π_s[R̄_t − k̄_t(F_t − F_s)] − k̄_te_tḞ_t − (F_t − F_s)k̄_t'`,
`R̄_t = W̄_t + k̄_tF_t`, `k̄_t' = P_tℓ_tW̄_t − ε_tk̄_t`. -/
noncomputable def frozenJ (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (y : ChartTraj) {β : ℝ} (hβ : βmin ≤ β)
    (t : ℝ) (X : AugSpace (refA ν β)) : H2Space (refA ν β) :=
  if hX : X.1 ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) then
    (fixedOp (PF.coupled β hβ) (y.β t) ⟨X.1, hX⟩ - (PF.coupled β hβ).linOp ⟨X.1, hX⟩) +
      X.2 • ((((2 * refA ν (y.β t) : ℝ) : ℂ) • refColAt ν (y.β t) (refA ν β) +
          ((2 * refMu ν (y.β t) : ℝ) : ℂ) • FimiTwo.refF0At ν (y.β t) (refA ν β)) -
        (((2 * refA ν β : ℝ) : ℂ) • refColAt ν β (refA ν β) +
          ((2 * refMu ν β : ℝ) : ℂ) • FimiTwo.refF0At ν β (refA ν β))) +
      cenOp (PF.five β hβ) ((X.1 + X.2 • refColAt ν (y.β t) (refA ν β)) -
        X.2 • (refColAt ν (y.β t) (refA ν β) - refColAt ν β (refA ν β))) -
      (X.2 * (((y.state t).speedE ν ρ : ℝ) : ℂ)) •
        toX2 (refA ν β) (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)) -
      ((Dyn.refP ν (y.β t) : ℂ) * pinH ω ν (y.β t) (refA ν β) X.1 -
        (((y.state t).eps ν ρ : ℝ) : ℂ) * X.2) •
        (refColAt ν (y.β t) (refA ν β) - refColAt ν β (refA ν β))
  else 0

/-- The derivative of `j(R − kF)`. -/
lemma curve_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {jf kf : ℝ → ℂ} {Rf Ff : ℝ → V}
    {j' k' j₀ k₀ : ℂ} {R' F' R₀ F₀ : V} {t : ℝ} (hj : HasDerivAt jf j' t) (hk : HasDerivAt kf k' t)
    (hR : HasDerivAt Rf R' t) (hF : HasDerivAt Ff F' t) (ej : jf t = j₀) (ek : kf t = k₀) (eR : Rf t = R₀)
    (eF : Ff t = F₀) : HasDerivAt (fun r => jf r • (Rf r - kf r • Ff r))
      (j₀ • (R' - (k₀ • F' + k' • F₀)) + j' • (R₀ - k₀ • F₀)) t := by
  subst ej ek eR eF
  exact hj.smul (hR.sub (hk.smul hF))

/-- The vector identity behind `(fimiv7:frozeneq)`. -/
lemma frozen_algebra {V : Type*} [AddCommGroup V] [Module ℂ V] {j k ε e Pt Ps lt ls k' κ : ℂ}
    {R Ft Fd Fs LR Gt Gs LsX C H : V} (hκ : κ = j * k) (hk' : j * k' = Pt * lt) :
    (-ε * j) • (R - k • Ft) + j • ((LR + ε • R + H) - (k' • Ft + k • (e • Fd))) =
      ((LsX + κ • Gs) - C - (Ps * ls) • Fs) +
        ((j • H + ((((j • LR - (j * k) • Gt) - LsX) + κ • (Gt - Gs) + C - (κ * e) • Fd) -
          (Pt * lt - ε * κ) • (Ft - Fs))) - (Pt * lt - Ps * ls - ε * κ) • Fs) := by
  rw [hκ, ← hk']
  module

/-- `F_a` at another parameter lies in the domain of every Gaussian space and is moved by the realization of
`𝓛_{β'}` as in its own space: `𝓛_{β'}F_{a'} = 2a'F_{a'} + 2μ'F₀'`. -/
theorem refCol_up {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β' ≥ β₁, ∀ β ≥ β₁,
    ∀ (_ : ProfileCoupledData ν β' (refA ν β')) (D : ProfileCoupledData ν β (refA ν β)),
      refA ν β' ≤ refA ν β →
      ∃ hm : refColAt ν β' (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        fixedOp D β' ⟨_, hm⟩ = ((2 * refA ν β' : ℝ) : ℂ) • refColAt ν β' (refA ν β) +
          ((2 * refMu ν β' : ℝ) : ℂ) • FimiTwo.refF0At ν β' (refA ν β) := by
  obtain ⟨β₁, h1⟩ := fixedOp_down hν
  obtain ⟨β₂, h2⟩ := FimiTwo.linOp_refCol
  obtain ⟨β₃, h3⟩ := refFa_classical
  obtain ⟨β₄, h4⟩ := steady_profile_family canonColdFamily
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β' hβ' β hβ D' D hab => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ' hβ
  obtain ⟨hm, hL⟩ := h2 β' hβ'.1.2 ν hν D'
  obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h3 β' hβ'.2.1 ν hν
  have e0 : incl2 hab (refColAt ν β' (refA ν β')) = refColAt ν β' (refA ν β) :=
    incl2_toX2_classical D'.ha D.ha hab cu cv
  obtain ⟨hm', hop⟩ := h1 β hβ.1.1 β' hβ'.1.1 D D' hab ⟨_, hm⟩
  -- `F₀`
  have hSt := h4 β' hβ'.2.2 ν hν
  have cf : ClassicalNeumann (refF0U ν β') _ _ := ClassicalNeumann.congr hSt.cnF fun x hx => by
    unfold refF0U Dyn.profF; rw [abs_of_nonneg hx]
  have e1 : incl2 hab (FimiTwo.refF0At ν β' (refA ν β')) = FimiTwo.refF0At ν β' (refA ν β) := by
    refine Prod.ext ?_ (map_zero (inclCLM hab))
    show inclCLM hab (R10.toLpOU (refA ν β') (fun x => (refF0U ν β' x : ℂ))) =
      R10.toLpOU (refA ν β) (fun x => (refF0U ν β' x : ℂ))
    rw [R10.toLpOU_eq_of_memLp (memLp_complex (cf.memLp0 D'.ha)),
      R10.toLpOU_eq_of_memLp (memLp_complex (cf.memLp0 D.ha))]
    exact incl_toLp hab _ _
  have hm2 : refColAt ν β' (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by rw [← e0]; exact hm'
  refine ⟨hm2, ?_⟩
  have e2 : (⟨incl2 hab (refColAt ν β' (refA ν β')), hm'⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨_, hm2⟩ := Subtype.ext e0
  rw [← e2, hop, hL, map_add, map_smul, map_smul, e0, e1]

/-- `J' = εJ` for `J(t) = exp ∫_c^t ε`, at every interior time and for every base time `c`. -/
lemma factorJ_deriv {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ c t : ℝ}
    (hε : ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ s₁)) (hc : c ∈ Icc s₀ s₁) (ht : t ∈ Ioo s₀ s₁) :
    HasDerivAt (y.factorJ ν ρ c) ((y.state t).eps ν ρ * y.factorJ ν ρ c t) t := by
  have hca : ContinuousAt (fun s => (y.state s).eps ν ρ) t := hε.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hsub : uIcc c t ⊆ Icc s₀ s₁ := uIcc_subset_Icc hc (Ioo_subset_Icc_self ht)
  have h1 : HasDerivAt (fun s => ∫ r in c..s, (y.state r).eps ν ρ) ((y.state t).eps ν ρ) t :=
    intervalIntegral.integral_hasDerivAt_right (hε.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hε.mono Ioo_subset_Icc_self) t ht) hca
  refine h1.exp.congr_deriv ?_
  rw [mul_comm]; rfl

/-- The pin functional of a five-mode package. -/
lemma ell_eq_pinH {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) :
    S.ellCLM = pinH ω ν β a := by
  unfold pinH
  rw [dite_eq_left ⟨S.hP_pos, S.hwPin.1.continuous, S.hwPin.2.1⟩]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:defect` along the chart, equation `(fimiv7:frozeneq)`**: for the output parameter
`β = β(s)` with `a(β(t)) ≤ a(β)`, the divided augmented state is differentiable in `X_β² × ℂ` and
`(W̄, k̄)'(t) = B_β(W̄_t, k̄_t) + (H_t + J_st, 0) + (−F_sE_st, E_st)`, `H_t = J(t)⁻¹H^♮_t`. -/
theorem frozen_equation (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, HasDerivAt y.k ((y.state s).phik PF ρ χ F T hβ) s) →
      ∀ t ∈ Ioo s₀ s₁, ∀ (ht : βmin ≤ y.β t) {β : ℝ} (_ : β₁ < β) (hβ : βmin ≤ β)
        (hab : refA ν (y.β t) ≤ refA ν β) (c : ℝ), c ∈ Icc s₀ s₁ →
        ∀ (Hn : H2Space (refA ν (y.β t))) (X : AugSpace (refA ν β)) (E : ℂ),
        Hn = G.Hnat ht (toX2 (refA ν (y.β t)) (sourceGUc_u ν ρ χ F T y t) (sourceGUc_v ν ρ χ F T y t))
          (remCurve PF ρ χ F T y (refA ν (y.β t)) t) (((y.state t).speedE ν ρ : ℝ) : ℂ)
          ((G.coef ρ χ F T y .weak t : ℝ) : ℂ) ((G.coef ρ χ F T y .amp t : ℝ) : ℂ) →
        X = augCurve PF ρ χ F T y c (refA ν β) t → E = frozenE ω ν ρ y β t X →
        ∃ hX : X ∈ augDom (PF.coupled β hβ).ha,
          HasDerivAt (augCurve PF ρ χ F T y c (refA ν β))
            ((PF.five β hβ).augLinOp ⟨X, hX⟩ +
              (((((y.factorJ ν ρ c t)⁻¹ : ℂ) • incl2 hab Hn + frozenJ PF ρ y hβ t X) -
                E • refColAt ν β (refA ν β)), E)) t := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨β₁, hβ₁, h1⟩ := rem_deriv_up h G hρ
  obtain ⟨β₂, h2⟩ := refCol_up hνI
  obtain ⟨CF, β₃, -, -, -, -, h3⟩ := scaling_column_C1 hνI
  obtain ⟨β₄, h4⟩ := pin_linear hνI hω
  obtain ⟨β₅, -, h5⟩ := rem_classical h
  obtain ⟨β₆, h6⟩ := refFa_classical
  obtain ⟨β₇, h7⟩ := pinH_C1 hνI hω
  obtain ⟨β₈, -, h8⟩ := chart_eps_cont hνI hρ
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ (max β₈ 0))),
    hβ₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H Hk t ht hβt β hβ1 hβ hab c hc Hn X E hHn hX hE
  have H1 := H.mono ((le_max_left β₁ β₂).trans ((le_max_left _ (max β₃ β₄)).trans
    (le_max_left _ (max (max β₅ β₆) (max β₇ (max β₈ 0))))))
  have H5 := H.mono ((le_max_left β₅ β₆).trans ((le_max_left _ (max β₇ (max β₈ 0))).trans
    (le_max_right (max (max β₁ β₂) (max β₃ β₄)) _)))
  have H8 := H.mono (((le_max_left β₈ 0).trans (le_max_right β₇ _)).trans ((le_max_right (max β₅ β₆) _).trans
    (le_max_right (max (max β₁ β₂) (max β₃ β₄)) _)))
  have hbt := (H.large t ht).1
  simp only [max_lt_iff] at hbt hβ1
  obtain ⟨⟨⟨t1, t2⟩, t3, t4⟩, ⟨t5, t6⟩, t7, t8, hβ0⟩ := hbt
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8, -⟩ := hβ1
  have hb := (PF.coupled β hβ).ha
  -- the scalars
  have dJ : HasDerivAt (y.factorJ ν ρ c) ((y.state t).eps ν ρ * y.factorJ ν ρ c t) t :=
    factorJ_deriv (h8 H8) hc ht
  have hJ0 : 0 < y.factorJ ν ρ c t := Real.exp_pos _
  obtain ⟨J, hJ⟩ : ∃ J, J = y.factorJ ν ρ c t := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (y.state t).eps ν ρ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (y.state t).speedE ν ρ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = y.k t := ⟨_, rfl⟩
  have hJ1 : 0 < J := by rw [hJ]; exact hJ0
  have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ1.ne'
  -- the field
  obtain ⟨hmR, dR⟩ := h1 H1 t ht hβt g1 hβ hab
  rw [← hHn] at dR
  obtain ⟨hmF, hLF⟩ := h2 (y.β t) t2.le β g2.le (PF.coupled (y.β t) hβt) (PF.coupled β hβ) hab
  obtain ⟨hmFs, hLFs⟩ := h2 β g2.le β g2.le (PF.coupled β hβ) (PF.coupled β hβ) le_rfl
  rw [fixedOp_self] at hLFs
  -- the scaling column
  have dβ : HasDerivAt y.β (y.β t * e) t := by rw [he]; exact H.ctx.dβ t ht
  have dF : HasDerivAt (fun r => refColAt ν (y.β r) (refA ν β))
      ((e : ℂ) • toX2 (refA ν β) (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))) t := by
    have d1 := HasDerivAt.scomp (g₁ := fun r => refColAt ν r (refA ν β)) t (h3 _ hb (y.β t) t3).1 dβ
    refine d1.congr_deriv ?_
    rw [smul_smul, show y.β t * e * (y.β t)⁻¹ = e by field_simp]
    exact (Complex.coe_smul e _).symm
  -- the pins
  obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h5 H5 t ht hβt
  obtain ⟨⟨fu₁, fu₂, cfu⟩, fv₁, fv₂, cfv⟩ := h6 (y.β t) t6.le ν hνI
  have hPt : 0 < Dyn.refP ν (y.β t) := (h7 (y.β t) t7).1
  have hRc : remCurve PF ρ χ F T y (refA ν β) t =
      toX2 (refA ν β) ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) := by
    unfold remCurve; rw [dite_eq_left hβt]
  have pR : pinH ω ν (y.β t) (refA ν β) (remCurve PF ρ χ F T y (refA ν β) t) =
      ((pinFnAt ω ν (y.β t) ((y.state t).remRu PF ρ χ F T hβt)
        ((y.state t).remRv PF ρ χ F T hβt) : ℝ) : ℂ) := by
    rw [hRc]; exact pinH_toX2 hb hω hPt cu cv
  have pF : pinH ω ν (y.β t) (refA ν β) (refColAt ν (y.β t) (refA ν β)) = 1 := by
    have h0 := pinH_toX2 (ν := ν) (β := y.β t) hb hω hPt cfu cfv
    rw [(h4 (y.β t) t4).2, Complex.ofReal_one] at h0
    exact h0
  have dk := Hk t ht hβt
  obtain ⟨k', hk'⟩ : ∃ k', k' = (y.state t).phik PF ρ χ F T hβt := ⟨_, rfl⟩
  rw [← hk'] at dk
  -- names of the vectors
  obtain ⟨Rv, hRv⟩ : ∃ V, V = remCurve PF ρ χ F T y (refA ν β) t := ⟨_, rfl⟩
  obtain ⟨Ft, hFt⟩ : ∃ V, V = refColAt ν (y.β t) (refA ν β) := ⟨_, rfl⟩
  obtain ⟨Fs, hFs⟩ : ∃ V, V = refColAt ν β (refA ν β) := ⟨_, rfl⟩
  obtain ⟨Fd, hFd⟩ : ∃ V, V = toX2 (refA ν β) (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)) := ⟨_, rfl⟩
  obtain ⟨lt, hlt⟩ : ∃ z, z = pinH ω ν (y.β t) (refA ν β) X.1 := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ z, z = pinH ω ν β (refA ν β) X.1 := ⟨_, rfl⟩
  have hX1 : X.1 = (J : ℂ)⁻¹ • (Rv - (k : ℂ) • Ft) := by rw [hX, hRv, hFt, hJ, hk]; rfl
  have hX2 : X.2 = (J : ℂ)⁻¹ * (k : ℂ) := by
    rw [hX, hJ, hk]
    show ((y.k t / y.factorJ ν ρ c t : ℝ) : ℂ) = _
    push_cast; ring
  have mR : Rv ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hRv]; exact hmR
  have mF : Ft ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hFt]; exact hmF
  have mFs : Fs ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hFs]; exact hmFs
  have mX : X.1 ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hX1]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ mR (Submodule.smul_mem _ _ mF))
  have hXm : X ∈ augDom (PF.coupled β hβ).ha := Submodule.mem_prod.mpr ⟨mX, Submodule.mem_top⟩
  refine ⟨hXm, ?_⟩
  obtain ⟨LR, hLR⟩ : ∃ V, V = fixedOp (PF.coupled β hβ) (y.β t) ⟨Rv, mR⟩ := ⟨_, rfl⟩
  obtain ⟨Gt, hGt⟩ : ∃ V, V = ((2 * refA ν (y.β t) : ℝ) : ℂ) • refColAt ν (y.β t) (refA ν β) +
      ((2 * refMu ν (y.β t) : ℝ) : ℂ) • FimiTwo.refF0At ν (y.β t) (refA ν β) := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ V, V = ((2 * refA ν β : ℝ) : ℂ) • refColAt ν β (refA ν β) +
      ((2 * refMu ν β : ℝ) : ℂ) • FimiTwo.refF0At ν β (refA ν β) := ⟨_, rfl⟩
  obtain ⟨LsX, hLsX⟩ : ∃ V, V = (PF.coupled β hβ).linOp ⟨X.1, mX⟩ := ⟨_, rfl⟩
  have hLFt : fixedOp (PF.coupled β hβ) (y.β t) ⟨Ft, mF⟩ = Gt := by
    have e1 : (⟨Ft, mF⟩ : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
      ⟨_, hmF⟩ := Subtype.ext hFt
    rw [e1, hLF, hGt]
  have hLFs' : (PF.coupled β hβ).linOp ⟨Fs, mFs⟩ = Gs := by
    have e1 : (⟨Fs, mFs⟩ : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
      ⟨_, hmFs⟩ := Subtype.ext hFs
    rw [e1, hLFs, hGs]
  have hLtX : fixedOp (PF.coupled β hβ) (y.β t) ⟨X.1, mX⟩ =
      (J : ℂ)⁻¹ • LR - ((J : ℂ)⁻¹ * (k : ℂ)) • Gt := by
    have e1 : (⟨X.1, mX⟩ : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
      (J : ℂ)⁻¹ • (⟨Rv, mR⟩ - (k : ℂ) • ⟨Ft, mF⟩) := Subtype.ext hX1
    rw [e1, map_smul, map_sub, map_smul, hLFt, ← hLR, smul_sub, smul_smul]
  -- the augmented operator
  have mρ : X.1 + X.2 • refColAt ν β (refA ν β) ∈
      (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [← hFs]; exact Submodule.add_mem _ mX (Submodule.smul_mem _ _ mFs)
  obtain ⟨C, hC⟩ : ∃ V, V = cenOp (PF.five β hβ) (X.1 + X.2 • Fs) := ⟨_, rfl⟩
  have hB : (PF.five β hβ).augLinOp ⟨X, hXm⟩ =
      (((LsX + X.2 • Gs) - C) - ((Dyn.refP ν β : ℂ) * ls) • Fs, (Dyn.refP ν β : ℂ) * ls) := by
    rw [augLinOp_apply (PF.five β hβ) ⟨X, hXm⟩ X.1 X.2 rfl rfl mρ, artOp_eq, ell_eq_pinH, ← hls]
    have e1 : (⟨X.1 + X.2 • refColAt ν β (refA ν β), mρ⟩ :
        (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
        ⟨X.1, mX⟩ + X.2 • ⟨Fs, mFs⟩ := Subtype.ext (congrArg (fun V => X.1 + X.2 • V) hFs.symm)
    have e2 : ((⟨X.1 + X.2 • refColAt ν β (refA ν β), mρ⟩ :
        (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) : H2Space (refA ν β)) =
        X.1 + X.2 • Fs := by rw [hFs]
    rw [e2, e1, map_add, map_smul, hLFs', ← hLsX, ← hC, ← hFs]
  -- the defect
  have hJd : frozenJ PF ρ y hβ t X = ((((J : ℂ)⁻¹ • LR - ((J : ℂ)⁻¹ * (k : ℂ)) • Gt) - LsX) +
      X.2 • (Gt - Gs) + C - (X.2 * (e : ℂ)) • Fd) -
        ((Dyn.refP ν (y.β t) : ℂ) * lt - (ε : ℂ) * X.2) • (Ft - Fs) := by
    unfold frozenJ
    rw [dite_eq_left mX, hLtX, ← hLsX, ← hGt, ← hGs, ← hFt, ← hFs, ← hFd, ← hlt, ← he, ← hε, hC]
    have e1 : X.1 + X.2 • Ft - X.2 • (Ft - Fs) = X.1 + X.2 • Fs := by module
    rw [e1]
  -- the derivative of the curve
  have dJi : HasDerivAt (fun r => ((y.factorJ ν ρ c r)⁻¹ : ℂ)) (-(ε : ℂ) * (J : ℂ)⁻¹) t := by
    have d1 : HasDerivAt (fun r => ((y.factorJ ν ρ c r : ℝ) : ℂ)) ((ε * J : ℝ) : ℂ) t := by
      rw [hε, hJ]; exact dJ.ofReal_comp
    refine (d1.inv (by rw [← hJ]; exact hJc)).congr_deriv ?_
    rw [← hJ]
    push_cast
    field_simp
  have hLR' : fixedOp (PF.coupled β hβ) (y.β t) ⟨_, hmR⟩ = LR := by
    rw [hLR]; congr 1; exact Subtype.ext hRv.symm
  have dR' : HasDerivAt (remCurve PF ρ χ F T y (refA ν β)) (LR + (ε : ℂ) • Rv + incl2 hab Hn) t := by
    refine dR.congr_deriv ?_
    rw [hLR', ← hε, ← hRv]
  have dF' : HasDerivAt (fun r => refColAt ν (y.β r) (refA ν β)) ((e : ℂ) • Fd) t := by
    refine dF.congr_deriv ?_
    rw [hFd]
  have dk' : HasDerivAt (fun r => ((y.k r : ℝ) : ℂ)) (k' : ℂ) t := dk.ofReal_comp
  have d1 := curve_deriv dJi dk' dR' dF' (j₀ := (J : ℂ)⁻¹) (k₀ := (k : ℂ)) (R₀ := Rv) (F₀ := Ft)
    (by rw [hJ]) (by rw [hk]) hRv.symm hFt.symm
  have d2 : HasDerivAt (fun r => ((y.k r / y.factorJ ν ρ c r : ℝ) : ℂ))
      (((k' * J - k * (ε * J)) / J ^ 2 : ℝ) : ℂ) t := by
    rw [hJ, hk, hε]
    exact (dk.div dJ hJ0.ne').ofReal_comp
  refine (d1.prodMk d2).congr_deriv ?_
  have hlt' : (J : ℂ)⁻¹ * (k' : ℂ) = (Dyn.refP ν (y.β t) : ℂ) * lt := by
    have e1 : lt = (J : ℂ)⁻¹ * (((pinFnAt ω ν (y.β t) ((y.state t).remRu PF ρ χ F T hβt)
        ((y.state t).remRv PF ρ χ F T hβt) : ℝ) : ℂ) - (k : ℂ)) := by
      rw [hlt, hX1, map_smul, map_sub, map_smul, hRv, hFt, pR, pF, smul_eq_mul, smul_eq_mul, mul_one]
    have e2 : k' = Dyn.refP ν (y.β t) * (pinFnAt ω ν (y.β t) ((y.state t).remRu PF ρ χ F T hβt)
        ((y.state t).remRv PF ρ χ F T hβt) - k) := by rw [hk', hk]; rfl
    rw [e1, e2]; push_cast; ring
  have hEe : E = (Dyn.refP ν (y.β t) : ℂ) * lt - (Dyn.refP ν β : ℂ) * ls - (ε : ℂ) * X.2 := by
    rw [hE, hlt, hls, hε]; rfl
  rw [hB, hJd, ← hFs, ← hJ]
  refine Prod.ext ?_ ?_
  · have key := frozen_algebra (j := (J : ℂ)⁻¹) (k := (k : ℂ)) (ε := (ε : ℂ)) (e := (e : ℂ))
      (Pt := (Dyn.refP ν (y.β t) : ℂ)) (Ps := (Dyn.refP ν β : ℂ)) (lt := lt) (ls := ls) (k' := (k' : ℂ))
      (κ := X.2) (R := Rv) (Ft := Ft) (Fd := Fd) (Fs := Fs) (LR := LR) (Gt := Gt) (Gs := Gs) (LsX := LsX)
      (C := C) (H := incl2 hab Hn) hX2 hlt'
    rw [hEe]
    refine Eq.trans ?_ key
    rw [add_comm ((k : ℂ) • ((e : ℂ) • Fd)), add_comm]
  · show (((k' * J - k * (ε * J)) / J ^ 2 : ℝ) : ℂ) = (Dyn.refP ν β : ℂ) * ls + E
    rw [hEe, hX2, ← hlt']
    push_cast
    field_simp
    ring

end Frozen

end ThermoBlowup.Exact
