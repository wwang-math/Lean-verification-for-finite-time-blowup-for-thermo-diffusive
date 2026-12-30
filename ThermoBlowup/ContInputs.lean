import ThermoBlowup.ContFields

/-!
# The inputs of Proposition `rc9:cont`

* `cont_transfer`: continuity in `(θ, s)` of a functional of the chart state from its continuity on the chart;
* `c1_along`: `C¹` dependence on `s` along a trajectory;
* **`cont_part2`**: clause (2) of `Need.ContInputs` for trajectories with `β > β_ch`, `β_ch` beyond a threshold;
* **`rc9_cont_restrict`**: Proposition `rc9:cont` for the restriction of a named smooth family to large parameters.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- The conclusions of clause (2) of `Need.ContInputs` for one parametric family of chart trajectories. -/
def ContPart2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (smax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ)
    (y : (Fin 4 → ℝ) → ChartTraj) : Prop :=
    let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).dPhaseG PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    (let Wu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ x else 0
     let Wv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWv PF ρ χ (F p.1) (T p.1) hβ x else 0
     let EWu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        √(profEvalE ν ((y p.1).β p.2) x) * Wu p x
     let Ru : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ x else 0
     let Rv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ x else 0
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wu q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wv q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => EWu q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Ru q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Rv q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     (∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (Cenv : ℝ) (m : ℕ), 0 ≤ Cenv ∧
       ∀ p ∈ U, ∀ x ≥ 0, |EWu p x| ≤ Cenv * (1 + x) ^ m ∧
         |Ru p x| + |Rv p x| ≤ Cenv * (1 + x) ^ m)) ∧
    (∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i
      else 0) Dset) ∧
    (∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        (PF.five ((y p.1).β p.2) hβ).psiFn j
          (((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ)
          (((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset) ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    (∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      ContDiffOn ℝ 1 (y θ).β J ∧
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then
          (PF.five ((y θ).β s) hβ).psiFn j
            (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβ)
            (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβ)
        else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J)

/-! ### Transfer from the chart to the trajectories -/

section Transfer

variable {Q : Set (Fin 4 → ℝ)} {D : Set ((Fin 4 → ℝ) × ℝ)} (hD : ∀ p ∈ D, p.1 ∈ Q) {path : (Fin 4 → ℝ) × ℝ → PV}
  (hp : ContinuousOn path D) {Ω : Set ({θ : Fin 4 → ℝ // θ ∈ Q} × PV)}
  (hm : ∀ p (h : p ∈ D), ((⟨p.1, hD p h⟩ : {θ : Fin 4 → ℝ // θ ∈ Q}), path p) ∈ Ω)

include hp in
lemma cont_map : Continuous fun d : D => ((⟨d.1.1, hD d.1 d.2⟩ : {θ : Fin 4 → ℝ // θ ∈ Q}), path d.1) :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuousOn_iff_continuous_restrict.mp hp)

include hp hm

/-- Continuity in `(θ, s)` from continuity on the chart. -/
lemma cont_transfer {X : Type*} [TopologicalSpace X] {g : {θ : Fin 4 → ℝ // θ ∈ Q} → PV → X}
    (hg : ContinuousOn (fun q : {θ : Fin 4 → ℝ // θ ∈ Q} × PV => g q.1 q.2) Ω) {f : (Fin 4 → ℝ) × ℝ → X}
    (hf : ∀ p (h : p ∈ D), f p = g ⟨p.1, hD p h⟩ (path p)) : ContinuousOn f D := by
  rw [continuousOn_iff_continuous_restrict]
  have h1 := hg.comp_continuous (cont_map hD hp) fun d => hm d.1 d.2
  refine h1.congr fun d => ?_
  exact (hf d.1 d.2).symm

/-- Joint continuity in `(θ, s, x)` from joint continuity on the chart. -/
lemma cont_transfer_x {g : {θ : Fin 4 → ℝ // θ ∈ Q} → PV → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ({θ : Fin 4 → ℝ // θ ∈ Q} × PV) × ℝ => g q.1.1 q.1.2 q.2) (Ω ×ˢ Ici 0))
    {f : (Fin 4 → ℝ) × ℝ → ℝ → ℝ} (hf : ∀ p (h : p ∈ D), ∀ x, 0 ≤ x → f p x = g ⟨p.1, hD p h⟩ (path p) x) :
    ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => f q.1 q.2) (D ×ˢ Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have c1 : Continuous fun d : (D ×ˢ Ici (0 : ℝ) : Set (((Fin 4 → ℝ) × ℝ) × ℝ)) => (⟨d.1.1, d.2.1⟩ : D) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have c2 := ((cont_map hD hp).comp c1).prodMk (continuous_snd.comp continuous_subtype_val)
  have h1 := hg.comp_continuous c2 fun d => ⟨hm d.1.1 d.2.1, d.2.2⟩
  refine h1.congr fun d => ?_
  exact (hf d.1.1 d.2.1 d.1.2 d.2.2).symm

/-- A property that holds near a point of the chart holds near the corresponding time. -/
lemma ev_transfer {P : {θ : Fin 4 → ℝ // θ ∈ Q} × PV → Prop} {p₀ : (Fin 4 → ℝ) × ℝ} (h₀ : p₀ ∈ D)
    (h : ∀ᶠ q in 𝓝[Ω] ((⟨p₀.1, hD p₀ h₀⟩ : {θ : Fin 4 → ℝ // θ ∈ Q}), path p₀), P q) :
    ∀ᶠ p in 𝓝[D] p₀, ∀ h : p ∈ D, P (⟨p.1, hD p h⟩, path p) := by
  have c1 := (cont_map hD hp).tendsto ⟨p₀, h₀⟩
  have c2 : Tendsto (fun d : D => ((⟨d.1.1, hD d.1 d.2⟩ : {θ : Fin 4 → ℝ // θ ∈ Q}), path d.1)) (𝓝 ⟨p₀, h₀⟩)
      (𝓝[Ω] (⟨p₀.1, hD p₀ h₀⟩, path p₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨c1, Eventually.of_forall fun d => hm d.1 d.2⟩
  have h1 := c2.eventually h
  have h2 := (mem_nhds_subtype_iff_nhdsWithin (s := D) (a := ⟨p₀, h₀⟩)).mp h1
  filter_upwards [h2] with p hp' h3
  obtain ⟨d, hd, e⟩ := hp'
  subst e
  exact hd

end Transfer

/-- **`C¹` dependence on `s` along a `C¹` path in the chart.** -/
lemma c1_along {Θ : Type*} [TopologicalSpace Θ] {Ω : Set (Θ × PV)} {g : Θ → PV → ℝ} {g' : Θ → PV → PV →L[ℝ] ℝ}
    (hg : SC1 Ω g g') {θ : Θ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {γ γ' : ℝ → PV}
    (hγ : ∀ s ∈ J, HasDerivWithinAt γ (γ' s) J s) (cγ : ContinuousOn γ' J) (hm : ∀ s ∈ J, (θ, γ s) ∈ Ω) :
    ContDiffOn ℝ 1 (fun s => g θ (γ s)) J := by
  have d : ∀ s ∈ J, HasDerivWithinAt (fun s => g θ (γ s)) (g' θ (γ s) (γ' s)) J s := fun s hs =>
    (hg.der (θ, γ s) (hm s hs)).comp_hasDerivWithinAt s (hγ s hs)
  rw [contDiffOn_one_iff_derivWithin hJ]
  refine ⟨fun s hs => (d s hs).differentiableWithinAt, ?_⟩
  have c0 : ContinuousOn (fun s => ((θ, γ s) : Θ × PV)) J := continuousOn_const.prodMk fun s hs => (hγ s hs).continuousWithinAt
  have c1 : ContinuousOn (fun s => g' θ (γ s)) J := hg.contD.comp c0 hm
  exact (c1.clm_apply cγ).congr fun s hs => (d s hs).derivWithin (hJ s hs)

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- `ψ_j(R) = ψ_j(U)` for the modes other than the central ones. -/
lemma psi_rem {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {z : ChartState} (hβ : βmin ≤ z.β)
    (hu : InL2 (z.augUu ν ρ χ F)) (hv : InL2 (z.augUv ν ρ χ T))
    (hcol : ∀ i, InL2 ((PF.five z.β hβ).phiU i) ∧ InL2 ((PF.five z.β hβ).phiV i)) {j : ModeIdx} (h1 : j ≠ .weak)
    (h2 : j ≠ .amp) : (PF.five z.β hβ).psiFn j (z.remRu PF ρ χ F T hβ) (z.remRv PF ρ χ F T hβ) =
      z.modeQ PF ρ χ F T hβ j := by
  obtain ⟨S, hS⟩ : ∃ S, S = PF.five z.β hβ := ⟨_, rfl⟩
  obtain ⟨qw, hqw⟩ : ∃ qw, qw = z.modeQ PF ρ χ F T hβ .weak := ⟨_, rfl⟩
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = z.modeQ PF ρ χ F T hβ .amp := ⟨_, rfl⟩
  have eu : z.remRu PF ρ χ F T hβ = fun x => (z.augUu ν ρ χ F x + (-qw) * S.phiU .weak x) + (-qa) * S.phiU .amp x := by
    funext x; unfold ChartState.remRu; rw [← hqw, ← hqa, hS]; ring
  have ev : z.remRv PF ρ χ F T hβ = fun x => (z.augUv ν ρ χ T x + (-qw) * S.phiV .weak x) + (-qa) * S.phiV .amp x := by
    funext x; unfold ChartState.remRv; rw [← hqw, ← hqa, hS]; ring
  rw [← hS] at hcol ⊢
  rw [eu, ev, psiFn_lin S j (hu.add_mul (hcol .weak).1 _) (hv.add_mul (hcol .weak).2 _) (hcol .amp).1 (hcol .amp).2,
    psiFn_lin S j hu hv (hcol .weak).1 (hcol .weak).2]
  have e : ∀ i, j ≠ i → S.psiFn j (S.phiU i) (S.phiV i) = 0 := by
    intro i hi
    rw [psiFn_eq, ← phi_eq_toX2, S.hbiorth, ite_eq_right hi, Complex.zero_re]
  rw [e _ h1, e _ h2, hS]
  unfold ChartState.modeQ
  ring

set_option maxHeartbeats 4000000 in
/-- **Clause (2) of the inputs of `rc9:cont`** for trajectories in `β > β_ch`, `β_ch` beyond a threshold. -/
theorem cont_part2 (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βc : ℝ, 1 < βc ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ → ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ) (τmax smax : (Fin 4 → ℝ) → EReal)
      (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj), βc ≤ βch → G.βs ≤ βch →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
      ∀ Dset : Set ((Fin 4 → ℝ) × ℝ), Dset = {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} →
      (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset →
      ContPart2 PF ρ χ smax F T y := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := chart_part2H h G hg hρ
  obtain ⟨β₂, hβ₂, h2⟩ := field_C1 hν hρ
  obtain ⟨β₃, hβ₃, h3⟩ := mode_C1 G hg hρ
  obtain ⟨β₄, hβ₄, h4⟩ := columns_joint h G hg
  obtain ⟨C₅, β₅, hC₅, b5, jU5, jV5, -⟩ := scaling_column_C1 hν
  obtain ⟨β₆, ⟨cA, cM, cP⟩, h6⟩ := scale_locally_bounded hν
  obtain ⟨β₇, h7⟩ := ref_far_envelopes
  obtain ⟨β₈, -, -, jw8, -⟩ := profile_joint hν
  obtain ⟨β₉, hβ₉, h9⟩ := VIIA.profEvalE_and_profF_global_upper
  obtain ⟨β₀', h10⟩ := h.columns_classical
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ β₈)) (max β₉ (max β₀' (Real.exp 2)))),
    lt_of_lt_of_le hβ₁ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ βch K₀ F₀ T₀ τmax smax F T y hb hbs hflow Dset hDset htraj hcβ hcK hch hck hcτ hcdh hcdk
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5', b6⟩, b7, b8⟩, b9, b10, be⟩ := hb
  have hβch1 : 1 < βch := hβ₁.trans_le b1
  have hmin : βmin ≤ βch := G.hβs.trans hbs
  have hP := pflow_of hflow
  -- the trajectories
  have hD : ∀ p ∈ Dset, p.1 ∈ cube 4 := fun p hp => by rw [hDset] at hp; exact hp.1
  have hDs : ∀ p ∈ Dset, 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1 := fun p hp => by rw [hDset] at hp; exact hp.2
  have dom : ∀ p ∈ Dset, ((y p.1).state p.2).memDomain βch K₀ (τmax p.1) := fun p hp =>
    (htraj p.1 (hD p hp)).1.1 p.2 (hDs p hp)
  obtain ⟨path, hpath⟩ : ∃ path : (Fin 4 → ℝ) × ℝ → PV, path = fun p =>
    (((y p.1).β p.2, (y p.1).K p.2, (y p.1).k p.2, (y p.1).τ p.2), (y p.1).h p.2) := ⟨_, rfl⟩
  have hst : ∀ p, st (path p) = (y p.1).state p.2 := fun p => by rw [hpath]; rfl
  have cpath : ContinuousOn path Dset := by
    rw [hpath]; exact (hcβ.prodMk (hcK.prodMk (hck.prodMk hcτ))).prodMk hch
  have pβ : ∀ p, (path p).1.1 = (y p.1).β p.2 := fun p => by rw [hpath]
  have hβb : ∀ p ∈ Dset, βch < (y p.1).β p.2 := fun p hp => (dom p hp).1
  have hβm : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 := fun p hp => hmin.trans (hβb p hp).le
  have hτ0 : ∀ p ∈ Dset, 0 ≤ (st (path p)).τ := fun p hp => by rw [hst]; exact (dom p hp).2.2.2.2.2.1
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ) := ⟨_, rfl⟩
  have hm : ∀ p (hp : p ∈ Dset), ((⟨p.1, hD p hp⟩ : {θ : Fin 4 → ℝ // θ ∈ cube 4}), path p) ∈ Ω := by
    intro p hp
    have q := dom p hp
    have hK4 : K₀ / 4 < (y p.1).K p.2 := q.2.1
    have hK2 : (y p.1).K p.2 < 2 * K₀ := q.2.2.1
    rw [hΩ, hpath]
    refine ⟨q.1, (by linarith : 0 < (y p.1).K p.2), ?_⟩
    show ((|(y p.1).τ p.2| : ℝ) : EReal) < τmax p.1
    rw [abs_of_nonneg (show 0 ≤ (y p.1).τ p.2 from q.2.2.2.2.2.1)]; exact q.2.2.2.2.2.2
  -- the fields and the coefficients on the chart
  obtain ⟨-, -, Uu, Uv, -, -, ⟨jU, lU⟩, ⟨jV, lV⟩, -⟩ := h2 hP.hF hP.hT hχ
  have hsub := chartDom_mono b2 (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ)
  rw [← hΩ] at hsub
  replace jU := XC1.mono jU hsub
  replace lU := LocPoly.mono lU hsub
  replace jV := XC1.mono jV hsub
  replace lV := LocPoly.mono lV hsub
  choose fm hfm using fun i => h3 βch b3 hbs hP.hF hP.hT hχ i
  rw [← hΩ] at hfm
  -- values along the trajectories
  have eU : ∀ p ∈ Dset, ((y p.1).state p.2).augUu ν ρ χ (F p.1) = (st (path p)).augUu ν ρ χ (reflT (F p.1)) ∧
      ((y p.1).state p.2).augUv ν ρ χ (T p.1) = (st (path p)).augUv ν ρ χ (reflT (T p.1)) := by
    intro p hp
    obtain ⟨e1, e2⟩ := refl_pos ν ρ χ (F p.1) (T p.1) (st (path p)) (hτ0 p hp)
    rw [e1, e2, hst]; exact ⟨rfl, rfl⟩
  have iU : ∀ p ∈ Dset, InL2 (((y p.1).state p.2).augUu ν ρ χ (F p.1)) ∧ InL2 (((y p.1).state p.2).augUv ν ρ χ (T p.1)) := by
    intro p hp
    rw [(eU p hp).1, (eU p hp).2]
    exact ⟨fun b hb => (memLp_of_locPoly jU lU hb (hm p hp)).1, fun b hb => (memLp_of_locPoly jV lV hb (hm p hp)).1⟩
  have qE : ∀ i, ∀ p (hp : p ∈ Dset), (if hβ : βmin ≤ (y p.1).β p.2 then
      ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i else 0) =
      (if hβ : βmin ≤ (path p).1.1 then (st (path p)).modeQ PF ρ χ (reflT (F p.1)) (reflT (T p.1)) hβ i else 0) := by
    intro i p hp
    have hβ' : βmin ≤ (path p).1.1 := by rw [pβ]; exact hβm p hp
    rw [dite_eq_left (hβm p hp), dite_eq_left hβ']
    obtain ⟨e1, e2⟩ := refl_pos ν ρ χ (F p.1) (T p.1) (st (path p)) (hτ0 p hp)
    unfold ChartState.modeQ
    rw [e1, e2]
    subst hpath
    rfl
  have icol : ∀ β (hβ : βmin ≤ β), βch < β → ∀ i, InL2 ((PF.five β hβ).phiU i) ∧ InL2 ((PF.five β hβ).phiV i) :=
    fun β hβ hb i => by
      obtain ⟨c1, c2⟩ := h10 β hβ (b10.trans hb.le) i
      exact ⟨InL2.of_classical c1, InL2.of_classical c2⟩
  -- the coefficients are continuous
  have cq : ∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => if hβ : βmin ≤ (y p.1).β p.2 then
      ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i else 0) Dset := fun i =>
    cont_transfer (g := modeE PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => reflT (F θ)) (fun θ => reflT (T θ)) i)
      hD cpath hm (hfm i).cont (qE i)
  -- the coefficients of the remainder
  have qR : ∀ j : ModeIdx, j ≠ .weak → j ≠ .amp → ∀ p (_ : p ∈ Dset), (if hβ : βmin ≤ (y p.1).β p.2 then
      (PF.five ((y p.1).β p.2) hβ).psiFn j (((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ)
        (((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ) else 0) =
      if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ j else 0 := by
    intro j hj1 hj2 p hp
    rw [dite_eq_left (hβm p hp), dite_eq_left (hβm p hp)]
    exact psi_rem (z := (y p.1).state p.2) (hβm p hp) (iU p hp).1 (iU p hp).2 (icol _ (hβm p hp) (hβb p hp)) hj1 hj2
  -- the fields are jointly continuous
  have cUu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).state q.1.2).augUu ν ρ χ (F q.1.1) q.2)
      (Dset ×ˢ Ici 0) :=
    cont_transfer_x (g := fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x)
      (f := fun p x => ((y p.1).state p.2).augUu ν ρ χ (F p.1) x) hD cpath hm jU.cont fun p hp x _ => by
      rw [(eU p hp).1]
  have cUv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).state q.1.2).augUv ν ρ χ (T q.1.1) q.2)
      (Dset ×ˢ Ici 0) :=
    cont_transfer_x (g := fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x)
      (f := fun p x => ((y p.1).state p.2).augUv ν ρ χ (T p.1) x) hD cpath hm jV.cont fun p hp x _ => by
      rw [(eU p hp).2]
  have mfst : MapsTo (Prod.fst : ((Fin 4 → ℝ) × ℝ) × ℝ → (Fin 4 → ℝ) × ℝ) (Dset ×ˢ Ici 0) Dset := fun q hq => hq.1
  have cβx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => (((y q.1.1).β q.1.2, q.2) : ℝ × ℝ)) (Dset ×ˢ Ici 0) :=
    (hcβ.comp continuousOn_fst mfst).prodMk continuousOn_snd
  have jc : ∀ {g : ℝ → ℝ → ℝ} {b : ℝ}, b ≤ βch → ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioi b ×ˢ Ici 0) →
      ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => g ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) := by
    intro g b hb hg
    exact hg.comp cβx fun q hq => ⟨lt_of_le_of_lt hb (hβb q.1 hq.1), hq.2⟩
  have hb4 : max β₄ G.βs ≤ βch := max_le b4 hbs
  have cφU : ∀ i, ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      (PF.five ((y q.1.1).β q.1.2) hβ).phiU i q.2 else 0) (Dset ×ˢ Ici 0) := fun i =>
    jc (g := fun β x => if hβ : βmin ≤ β then (PF.five β hβ).phiU i x else 0) hb4 (h4 i).1
  have cφV : ∀ i, ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      (PF.five ((y q.1.1).β q.1.2) hβ).phiV i q.2 else 0) (Dset ×ˢ Ici 0) := fun i =>
    jc (g := fun β x => if hβ : βmin ≤ β then (PF.five β hβ).phiV i x else 0) hb4 (h4 i).2.1
  have cq' : ∀ i : ModeIdx, ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      ((y q.1.1).state q.1.2).modeQ PF ρ χ (F q.1.1) (T q.1.1) hβ i else 0) (Dset ×ˢ Ici 0) := fun i =>
    (cq i).comp continuousOn_fst mfst
  have cRu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      ((y q.1.1).state q.1.2).remRu PF ρ χ (F q.1.1) (T q.1.1) hβ q.2 else 0) (Dset ×ˢ Ici 0) := by
    refine ((cUu.sub ((cq' .weak).mul (cφU .weak))).sub ((cq' .amp).mul (cφU .amp))).congr fun q hq => ?_
    have hβ := hβm q.1 hq.1
    simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβ]
    rfl
  have cRv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      ((y q.1.1).state q.1.2).remRv PF ρ χ (F q.1.1) (T q.1.1) hβ q.2 else 0) (Dset ×ˢ Ici 0) := by
    refine ((cUv.sub ((cq' .weak).mul (cφV .weak))).sub ((cq' .amp).mul (cφV .amp))).congr fun q hq => ?_
    have hβ := hβm q.1 hq.1
    simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβ]
    rfl
  have ckx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => (y q.1.1).k q.1.2) (Dset ×ˢ Ici 0) :=
    hck.comp continuousOn_fst mfst
  have cWu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      ((y q.1.1).state q.1.2).filtWu PF ρ χ (F q.1.1) (T q.1.1) hβ q.2 else 0) (Dset ×ˢ Ici 0) := by
    refine (cRu.sub (ckx.mul (jc b5' jU5.1))).congr fun q hq => ?_
    have hβ := hβm q.1 hq.1
    simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβ]
    rfl
  have cWv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => if hβ : βmin ≤ (y q.1.1).β q.1.2 then
      ((y q.1.1).state q.1.2).filtWv PF ρ χ (F q.1.1) (T q.1.1) hβ q.2 else 0) (Dset ×ˢ Ici 0) := by
    refine (cRv.sub (ckx.mul (jc b5' jV5.1))).congr fun q hq => ?_
    have hβ := hβm q.1 hq.1
    simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβ]
    rfl
  have cE : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => √(profEvalE ν ((y q.1.1).β q.1.2) q.2)) (Dset ×ˢ Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn (Real.continuous_exp.comp_continuousOn (jc b8 jw8.1))
  -- the velocity of a trajectory
  have cpt : ∀ θ ∈ cube 4, ContinuousOn (fun s => path (θ, s)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} := fun θ hθ =>
    cpath.comp (f := fun s : ℝ => ((θ, s) : (Fin 4 → ℝ) × ℝ)) (by fun_prop) fun s hs => by rw [hDset]; exact ⟨hθ, hs⟩
  have memD : ∀ θ ∈ cube 4, ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → ((θ, s) : (Fin 4 → ℝ) × ℝ) ∈ Dset := fun θ hθ s h0 h1 => by
    rw [hDset]; exact ⟨hθ, h0, h1⟩
  have hJo : ∀ θ, UniqueDiffOn ℝ {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} := by
    intro θ
    have ho : IsOpen {s : ℝ | (s : EReal) < smax θ} := isOpen_Iio.preimage continuous_coe_real_ereal
    exact (uniqueDiffOn_Ici (0 : ℝ)).inter ho
  have sgn : ∀ β, βch < β → 0 < refMu ν β ∧ 0 < 2 * refA ν β - calWdot β * refMu ν β := by
    intro β hβ
    obtain ⟨⟨m1, m2, -, -, m5⟩, -⟩ := h7 β (b7.trans hβ.le) ν hν
    refine ⟨m1, ?_⟩
    have hl : 2 ≤ Real.log β := by
      have h1 := Real.log_le_log (Real.exp_pos 2) (be.trans hβ.le)
      rwa [Real.log_exp] at h1
    have hW : calWdot β ≤ 3 := by
      have h2 : calWdot β = 2 + 2 / Real.log β := rfl
      rw [h2]
      have h3 : 2 / Real.log β ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
      linarith
    have h4 := mul_le_mul_of_nonneg_right hW m1.le
    linarith
  have c1 : ∀ θ (hθ : θ ∈ cube 4), ∀ {g : {θ : Fin 4 → ℝ // θ ∈ cube 4} → PV → ℝ}
      {g' : {θ : Fin 4 → ℝ // θ ∈ cube 4} → PV → PV →L[ℝ] ℝ}, SC1 Ω g g' →
      ContDiffOn ℝ 1 (fun s => g ⟨θ, hθ⟩ (path (θ, s))) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} := by
    intro θ hθ g g' hgs
    obtain ⟨⟨-, -, -, -, -, -, -, t8, t9, -, t11, t12, -, -⟩, tc⟩ := htraj θ hθ
    obtain ⟨J, hJ⟩ : ∃ J, J = {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} := ⟨_, rfl⟩
    have hmem : ∀ s ∈ J, ((θ, s) : (Fin 4 → ℝ) × ℝ) ∈ Dset := fun s hs => by rw [hJ] at hs; exact memD θ hθ s hs.1 hs.2
    have csec : ContinuousOn (fun s : ℝ => ((θ, s) : (Fin 4 → ℝ) × ℝ)) J := by fun_prop
    -- the scalars along the trajectory
    have c_β : ContinuousOn (y θ).β J := hcβ.comp csec hmem
    have c_K : ContinuousOn (y θ).K J := hcK.comp csec hmem
    have c_h : ContinuousOn (y θ).h J := hch.comp csec hmem
    have c_a : ContinuousOn (fun s => refA ν ((y θ).β s)) J :=
      cA.continuousOn.comp c_β fun s hs => b6.trans (hβb _ (hmem s hs)).le
    have c_μ : ContinuousOn (fun s => refMu ν ((y θ).β s)) J :=
      cM.continuousOn.comp c_β fun s hs => b6.trans (hβb _ (hmem s hs)).le
    have hK0 : ∀ s ∈ J, 0 < (y θ).K s := by
      intro s hs
      have q := dom _ (hmem s hs)
      have q1 : K₀ / 4 < (y θ).K s := q.2.1
      have q2 : (y θ).K s < 2 * K₀ := q.2.2.1
      linarith
    have hβ1 : ∀ s ∈ J, 1 < (y θ).β s := fun s hs => hβch1.trans (hβb _ (hmem s hs))
    have hV : ∀ s ∈ J, path (θ, s) ∈ V₀ := fun s hs => by
      rw [hpath]; exact ⟨hβ1 s hs, hK0 s hs⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := scalars_contDiffOn hρ
    have cp : ContinuousOn (fun s => path (θ, s)) J := by rw [hJ]; exact cpt θ hθ
    have c_B : ContinuousOn (fun s => chartB ρ ((y θ).β s) ((y θ).K s)) J := by
      refine (s6.continuousOn.comp cp hV).congr fun s _ => ?_
      show _ = (st (path (θ, s))).B ρ
      rw [hst]; rfl
    have c_A : ContinuousOn (fun s => Real.exp (2 * (y θ).h s)) J :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul c_h)
    have c_l : ContinuousOn (fun s => ((y θ).state s).lam ρ) J := by
      refine (s2.continuousOn.comp cp hV).congr fun s _ => ?_
      show _ = (st (path (θ, s))).lam ρ
      rw [hst]
    have c_W : ContinuousOn (fun s => calWdot ((y θ).β s)) J := by
      have q : ContinuousOn (fun s => 2 + 2 / Real.log ((y θ).β s)) J :=
        continuousOn_const.add (continuousOn_const.div (c_β.log fun s hs => by linarith [hβ1 s hs])
          fun s hs => (Real.log_pos (hβ1 s hs)).ne')
      exact q
    have hden := den_ne (ν := ν) hρ (smax := smax θ) (y := y θ)
      (fun s h0 h1 => hβ1 s (by rw [hJ]; exact ⟨h0, h1⟩)) (fun s h0 h1 => hK0 s (by rw [hJ]; exact ⟨h0, h1⟩))
      (fun s h0 h1 => (sgn _ (hβb _ (memD θ hθ s h0 h1))).1) (fun s h0 h1 => (sgn _ (hβb _ (memD θ hθ s h0 h1))).2)
      (by rw [← hJ]; exact c_a) (by rw [← hJ]; exact c_μ) (by rw [← hJ]; exact c_h)
      (fun s h0 h1 => t8 s ⟨h0, h1⟩) (fun s h0 h1 => t9 s ⟨h0, h1⟩)
    have v1 : ContinuousOn (fun s => ((y θ).state s).phiBeta ν ρ) J := by
      have q : ContinuousOn (fun s => (y θ).β s * (Real.exp (2 * (y θ).h s) * (2 * refA ν ((y θ).β s) -
          pExp ρ * chartB ρ ((y θ).β s) ((y θ).K s) * refMu ν ((y θ).β s)) /
          (pExp ρ * chartB ρ ((y θ).β s) ((y θ).K s) - calWdot ((y θ).β s)))) J :=
        c_β.mul ((c_A.mul ((continuousOn_const.mul c_a).sub ((continuousOn_const.mul c_B).mul c_μ))).div
          ((continuousOn_const.mul c_B).sub c_W) fun s hs => by rw [hJ] at hs; exact hden s hs.1 hs.2)
      exact q
    have v2 : ContinuousOn (fun s => ((y θ).state s).phiK ν) J := by
      have q : ContinuousOn (fun s => -(Real.exp (2 * (y θ).h s) * refMu ν ((y θ).β s) * (y θ).K s)) J :=
        ((c_A.mul c_μ).mul c_K).neg
      exact q
    have v4 : ContinuousOn (fun s => ((y θ).state s).phiTau ρ) J := c_l.pow 2
    have v3 : ContinuousOn (fun s => derivWithin (y θ).k (Ici 0) s) J := hcdk.comp csec hmem
    have v5 : ContinuousOn (fun s => derivWithin (y θ).h (Ici 0) s) J := hcdh.comp csec hmem
    rw [← hJ] at t8 t9 t11 t12 tc ⊢
    have hUD : UniqueDiffOn ℝ J := by rw [hJ]; exact hJo θ
    have eI : ∀ {f : ℝ → ℝ}, ∀ s ∈ J, derivWithin f J s = derivWithin f (Ici 0) s := by
      intro f s hs
      rw [hJ] at hs ⊢
      exact ChartTraj.derivWithin_chartDom_eq_Ici hs.1 hs.2
    refine c1_along hgs hUD (γ' := fun s => ((((y θ).state s).phiBeta ν ρ, ((y θ).state s).phiK ν,
      derivWithin (y θ).k (Ici 0) s, ((y θ).state s).phiTau ρ), derivWithin (y θ).h (Ici 0) s)) (fun s hs => ?_)
      ((v1.prodMk (v2.prodMk (v3.prodMk v4))).prodMk v5) fun s hs => hm _ (hmem s hs)
    have w3 : HasDerivWithinAt (y θ).k (derivWithin (y θ).k (Ici 0) s) J s := by
      have q := t11 s hs (hβm _ (hmem s hs))
      rw [← eI s hs]; exact q.differentiableWithinAt.hasDerivWithinAt
    have w5 : HasDerivWithinAt (y θ).h (derivWithin (y θ).h (Ici 0) s) J s := by
      rw [← eI s hs]; exact ((tc.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
    rw [hpath]
    exact ((t8 s hs).prodMk ((t9 s hs).prodMk (w3.prodMk (t12 s hs)))).prodMk w5
  have c1q : ∀ θ (hθ : θ ∈ cube 4) (i : ModeIdx), ContDiffOn ℝ 1 (fun s => if hβ : βmin ≤ (y θ).β s then
      ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} := by
    intro θ hθ i
    refine (c1 θ hθ (hfm i)).congr fun s hs => ?_
    exact qE i (θ, s) (memD θ hθ s hs.1 hs.2)
  unfold ContPart2
  dsimp only
  rw [← hDset]
  refine ⟨?_, ⟨cWu, cWv, cE.mul cWu, cRu, cRv, ?_⟩, cq, ?_, ?_, ?_⟩
  · -- the phase derivative of the constraint
    intro p₀ hp₀
    have hK₀ : 0 < K₀ := by
      have q := dom p₀ hp₀
      have q1 : K₀ / 4 < (y p₀.1).K p₀.2 := q.2.1
      have q2 : (y p₀.1).K p₀.2 < 2 * K₀ := q.2.2.1
      linarith
    obtain ⟨-, c2, -, -, -, -, c7, -⟩ := h1 hχ βch K₀ F₀ T₀ τmax F T b1 hbs hK₀ hflow
    obtain ⟨Ω₀, hΩ₀⟩ : ∃ Ω₀ : Set ({θ : Fin 4 → ℝ // θ ∈ cube 4} × PV), Ω₀ =
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
        (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1} := ⟨_, rfl⟩
    have hm0 : ∀ p (hp : p ∈ Dset), ((⟨p.1, hD p hp⟩ : {θ : Fin 4 → ℝ // θ ∈ cube 4}), path p) ∈ Ω₀ := by
      intro p hp
      have q := dom p hp
      rw [hΩ₀, hpath]
      refine ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, ?_⟩
      show ((|(y p.1).τ p.2| : ℝ) : EReal) < τmax p.1
      rw [abs_of_nonneg (show 0 ≤ (y p.1).τ p.2 from q.2.2.2.2.2.1)]; exact q.2.2.2.2.2.2
    have c2' : ContinuousOn (fun q : {θ : Fin 4 → ℝ // θ ∈ cube 4} × PV =>
        fderiv ℝ (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ)) q.1) q.2) Ω₀ := by
      rw [hΩ₀]; exact c2
    have c3 : ContinuousOn (fun q : {θ : Fin 4 → ℝ // θ ∈ cube 4} × PV => Real.exp (2 * q.2.2) -
        fderiv ℝ (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ)) q.1) q.2
          ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) Ω₀ := by
      have q1 : Continuous fun q : {θ : Fin 4 → ℝ // θ ∈ cube 4} × PV => Real.exp (2 * q.2.2) := by fun_prop
      exact q1.continuousOn.sub (c2'.clm_apply continuousOn_const)
    refine cont_transfer (g := fun θ p => Real.exp (2 * p.2) - fderiv ℝ (reflOf (sigRaw PF ρ χ
      (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ)) θ) p ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)))
      hD cpath hm0 c3 (fun p hp => ?_) p₀ hp₀
    have hβ := hβm p hp
    rw [dite_eq_left hβ]
    have hq := hm0 p hp
    have hβ' : βmin ≤ (path p).1.1 := by rw [pβ]; exact hβ
    rw [hΩ₀] at hq
    obtain ⟨e1, e2⟩ := c7 _ hq (hτ0 p hp) hβ'
    have e3 := e1.trans e2
    have e4 : fderiv ℝ (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ))
        ⟨p.1, hD p hp⟩) (path p) ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) = _ := e3
    rw [e4]
    subst hpath
    show ((y p.1).state p.2).A + _ - _ - _ = Real.exp (2 * (y p.1).h p.2) - (-_ + _ + _)
    have eA : ((y p.1).state p.2).A = Real.exp (2 * (y p.1).h p.2) := rfl
    rw [eA]
    have alg : ∀ A D b f g : ℝ, A + D - 2 * b * f - g = A - (-D + g + 2 * b * f) := by intros; ring
    exact alg _ _ _ _ _
  · -- the local envelopes
    intro p₀ hp₀
    have hb₀ := hβb p₀ hp₀
    have tβ : Tendsto (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) (𝓝[Dset] p₀) (𝓝 ((y p₀.1).β p₀.2)) := hcβ p₀ hp₀
    obtain ⟨A₁, k₁, hA₁, l1⟩ := lU _ (hm p₀ hp₀)
    obtain ⟨A₂, k₂, hA₂, l2⟩ := lV _ (hm p₀ hp₀)
    obtain ⟨Aw, hAw, lw⟩ := (h4 .weak).2.2 _ (lt_of_le_of_lt hb4 hb₀)
    obtain ⟨Aa, hAa, la⟩ := (h4 .amp).2.2 _ (lt_of_le_of_lt hb4 hb₀)
    obtain ⟨A₅, hA₅, l5⟩ := h6 _ (lt_of_le_of_lt b6 hb₀) C₅ 7 3
    obtain ⟨A₉, hA₉, l9⟩ := h6 _ (lt_of_le_of_lt b6 hb₀) (Real.exp 10) 0 2
    have near : ∀ {f : (Fin 4 → ℝ) × ℝ → ℝ}, ContinuousOn f Dset → ∀ᶠ p in 𝓝[Dset] p₀, |f p| ≤ |f p₀| + 1 := by
      intro f hf
      have q := (hf p₀ hp₀).abs.eventually (gt_mem_nhds (show |f p₀| < |f p₀| + 1 by linarith))
      exact q.mono fun p hp => le_of_lt hp
    obtain ⟨qw, hqw⟩ : ∃ qw : (Fin 4 → ℝ) × ℝ → ℝ, qw = fun p : (Fin 4 → ℝ) × ℝ => if hβ : βmin ≤ (y p.1).β p.2 then
      ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .weak else 0 := ⟨_, rfl⟩
    obtain ⟨qa, hqa⟩ : ∃ qa : (Fin 4 → ℝ) × ℝ → ℝ, qa = fun p : (Fin 4 → ℝ) × ℝ => if hβ : βmin ≤ (y p.1).β p.2 then
      ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .amp else 0 := ⟨_, rfl⟩
    have nw : ∀ᶠ p in 𝓝[Dset] p₀, |qw p| ≤ |qw p₀| + 1 := by rw [hqw]; exact near (cq .weak)
    have na : ∀ᶠ p in 𝓝[Dset] p₀, |qa p| ≤ |qa p₀| + 1 := by rw [hqa]; exact near (cq .amp)
    have nk := near hck
    obtain ⟨Mw, hMw⟩ : ∃ M, M = |qw p₀| + 1 := ⟨_, rfl⟩
    obtain ⟨Ma, hMa⟩ : ∃ M, M = |qa p₀| + 1 := ⟨_, rfl⟩
    obtain ⟨Mk, hMk⟩ : ∃ M, M = |(y p₀.1).k p₀.2| + 1 := ⟨_, rfl⟩
    rw [← hMw] at nw; rw [← hMa] at na; rw [← hMk] at nk
    have hMw0 : 0 ≤ Mw := by rw [hMw]; positivity
    have hMa0 : 0 ≤ Ma := by rw [hMa]; positivity
    have hMk0 : 0 ≤ Mk := by rw [hMk]; positivity
    have ev := (eventually_mem_nhdsWithin (a := p₀) (s := Dset)).and ((ev_transfer hD cpath hm hp₀ l1).and
      ((ev_transfer hD cpath hm hp₀ l2).and ((tβ.eventually lw).and ((tβ.eventually la).and
      ((tβ.eventually l5).and ((tβ.eventually l9).and (nw.and (na.and nk))))))))
    refine ⟨_, ev, (A₉ + 1) * (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅), k₁ + k₂ + 3, by positivity, ?_⟩
    rintro p ⟨hp, g1, g2, gw', ga, g5, g9, gqw, gqa, gk⟩ x hx
    have hβ := hβm p hp
    have hX : 1 ≤ 1 + x := by linarith
    obtain ⟨X, hXe⟩ : ∃ X, X = (1 + x) ^ (k₁ + k₂ + 3) := ⟨_, rfl⟩
    have p1 : (1 + x) ^ k₁ ≤ X := by rw [hXe]; exact pow_le_pow_right₀ hX (by omega)
    have p2 : (1 + x) ^ k₂ ≤ X := by rw [hXe]; exact pow_le_pow_right₀ hX (by omega)
    have p3 : (1 + x) ^ 3 ≤ X := by rw [hXe]; exact pow_le_pow_right₀ hX (by omega)
    have p4 : 1 + x ≤ X := by
      calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
        _ ≤ X := by rw [hXe]; exact pow_le_pow_right₀ hX (by omega)
    have hX0 : 0 ≤ X := by linarith
    have u1 : |((y p.1).state p.2).augUu ν ρ χ (F p.1) x| ≤ A₁ * X := by
      rw [(eU p hp).1]; exact ((g1 hp x hx).1).trans (mul_le_mul_of_nonneg_left p1 hA₁)
    have u2 : |((y p.1).state p.2).augUv ν ρ χ (T p.1) x| ≤ A₂ * X := by
      rw [(eU p hp).2]; exact ((g2 hp x hx).1).trans (mul_le_mul_of_nonneg_left p2 hA₂)
    have w1 := (gw' hβ x hx).trans (mul_le_mul_of_nonneg_left p4 hAw)
    have w2 := (ga hβ x hx).trans (mul_le_mul_of_nonneg_left p4 hAa)
    have eqw : qw p = ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .weak := by rw [hqw]; exact dite_eq_left hβ
    have eqa : qa p = ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .amp := by rw [hqa]; exact dite_eq_left hβ
    have tri : ∀ U q₁ φ₁ q₂ φ₂ A B₁ B₂ : ℝ, |U| ≤ A * X → |q₁| ≤ Mw → |φ₁| ≤ B₁ * X → |q₂| ≤ Ma → |φ₂| ≤ B₂ * X →
        |U - q₁ * φ₁ - q₂ * φ₂| ≤ (A + Mw * B₁ + Ma * B₂) * X := by
      intro U q₁ φ₁ q₂ φ₂ A B₁ B₂ i1 i2 i3 i4 i5
      have j1 := abs_sub (U - q₁ * φ₁) (q₂ * φ₂)
      have j2 := abs_sub U (q₁ * φ₁)
      have j3 : |q₁ * φ₁| ≤ Mw * (B₁ * X) := by rw [abs_mul]; exact mul_le_mul i2 i3 (abs_nonneg _) hMw0
      have j4 : |q₂ * φ₂| ≤ Ma * (B₂ * X) := by rw [abs_mul]; exact mul_le_mul i4 i5 (abs_nonneg _) hMa0
      have j5 : (A + Mw * B₁ + Ma * B₂) * X = A * X + Mw * (B₁ * X) + Ma * (B₂ * X) := by ring
      rw [j5]; linarith
    have r1 : |((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ x| ≤ (A₁ + Mw * Aw + Ma * Aa) * X := by
      unfold ChartState.remRu
      rw [← eqw, ← eqa]
      exact tri _ _ _ _ _ _ _ _ u1 gqw (le_trans (le_add_of_nonneg_right (abs_nonneg _)) w1) gqa
        (le_trans (le_add_of_nonneg_right (abs_nonneg _)) w2)
    have r2 : |((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ x| ≤ (A₂ + Mw * Aw + Ma * Aa) * X := by
      unfold ChartState.remRv
      rw [← eqw, ← eqa]
      exact tri _ _ _ _ _ _ _ _ u2 gqw (le_trans (le_add_of_nonneg_left (abs_nonneg _)) w1) gqa
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) w2)
    have f1 : |refFaU ν ((y p.1).β p.2) x| ≤ A₅ * X := by
      have q := b5 _ (lt_of_le_of_lt b5' (hβb p hp)) x hx
      have q1 := abs_nonneg (refFaV ν ((y p.1).β p.2) x)
      have q2 := abs_nonneg (refFaDotU ν ((y p.1).β p.2) x)
      have q3 := abs_nonneg (refFaDotV ν ((y p.1).β p.2) x)
      calc |refFaU ν ((y p.1).β p.2) x| ≤ C₅ * refA ν ((y p.1).β p.2) ^ 7 * Dyn.refP ν ((y p.1).β p.2) ^ 3 * (1 + x) ^ 3 := by
            linarith
        _ ≤ A₅ * X := mul_le_mul g5 p3 (by positivity) hA₅
    have e1 : √(profEvalE ν ((y p.1).β p.2) x) ≤ A₉ + 1 := by
      have q := (h9 ν hν _ (b9.trans (hβb p hp).le)).1 x hx
      rw [pow_zero, mul_one] at g9
      have q1 : profEvalE ν ((y p.1).β p.2) x ≤ (A₉ + 1) ^ 2 := by nlinarith [q.2]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, q1⟩
    have e0 := Real.sqrt_nonneg (profEvalE ν ((y p.1).β p.2) x)
    have S0 : 0 ≤ A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅ := by positivity
    rw [dite_eq_left hβ, dite_eq_left hβ, dite_eq_left hβ, ← hXe]
    constructor
    · have w3 : |((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ x| ≤
          (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅) * X := by
        unfold ChartState.filtWu
        have j1 := abs_sub (((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ x)
          ((y p.1).k p.2 * refFaU ν ((y p.1).β p.2) x)
        have j2 : |(y p.1).k p.2 * refFaU ν ((y p.1).β p.2) x| ≤ Mk * (A₅ * X) := by
          rw [abs_mul]; exact mul_le_mul gk f1 (abs_nonneg _) hMk0
        have j3 : (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅) * X = (A₁ + Mw * Aw + Ma * Aa) * X + Mk * (A₅ * X) +
            (A₂ * X + Mw * Aw * X + Ma * Aa * X) := by ring
        have j4 : 0 ≤ A₂ * X + Mw * Aw * X + Ma * Aa * X := by positivity
        rw [j3]
        exact j1.trans (by linarith)
      rw [abs_mul, abs_of_nonneg e0, mul_assoc]
      exact mul_le_mul e1 w3 (abs_nonneg _) (by linarith)
    · have j3 : (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅) * X = (A₁ + Mw * Aw + Ma * Aa) * X +
          (A₂ + Mw * Aw + Ma * Aa) * X + Mk * A₅ * X := by ring
      have j4 : 0 ≤ Mk * A₅ * X := by positivity
      have j5 : (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅) * X ≤
          (A₉ + 1) * (A₁ + A₂ + 2 * (Mw * Aw + Ma * Aa) + Mk * A₅) * X := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact le_mul_of_one_le_left S0 (by linarith)
      linarith
  · intro j hj
    have hj' : j ≠ .weak ∧ j ≠ .amp := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact ⟨by decide, by decide⟩
    exact (cq j).congr fun p hp => qR j hj'.1 hj'.2 p hp
  · exact (cq .fast).congr fun p hp => qR .fast (by decide) (by decide) p hp
  · intro θ hθ
    refine ⟨?_, fun i _ => c1q θ hθ i, fun j hj => ?_, ?_⟩
    · have hs : SC1 Ω (fun (_ : {θ : Fin 4 → ℝ // θ ∈ cube 4}) (p : PV) => p.1.1) _ :=
        SC1.of_contDiffOn isOpen_univ (cd_β (n := 1)).contDiffOn fun _ _ => mem_univ _
      refine (c1 θ hθ hs).congr fun s _ => ?_
      rw [pβ]
    · have hj' : j ≠ .weak ∧ j ≠ .amp := by
        simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact ⟨by decide, by decide⟩
      exact (c1q θ hθ j).congr fun s hs => qR j hj'.1 hj'.2 (θ, s) (memD θ hθ s hs.1 hs.2)
    · exact (c1q θ hθ .fast).congr fun s hs => qR .fast (by decide) (by decide) (θ, s) (memD θ hθ s hs.1 hs.2)

lemma dite_two {X : Type*} {P Q : Prop} [Decidable P] [Decidable Q] (hP : P) (hQ : Q) {f : P → X} {g : Q → X} {a b : X}
    (h : f hP = g hQ) : (if h : P then f h else a) = if h : Q then g h else b := by
  rw [dite_eq_left hP, dite_eq_left hQ, h]

/-- A trajectory for the restricted family is a trajectory for the family. -/
lemma traj_restrict {b : ℝ} (hb : βmin ≤ b) {ρ : ℕ} {χ : ℝ → ℝ} {βch K₀ : ℝ} {τmax : EReal} {F T : ℝ → ℝ → ℝ}
    {I : Set ℝ} {y : ChartTraj} (hbc : b ≤ βch) (h : y.IsChartTrajOn' (PF.restrict hb) ρ χ βch K₀ τmax F T 0 I) :
    y.IsChartTrajOn' PF ρ χ βch K₀ τmax F T 0 I := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩, tc⟩ := h
  have hb' : ∀ s ∈ I, b ≤ y.β s := fun s hs => hbc.trans (t1 s hs).1.le
  exact ⟨⟨t1, fun s hs => hb.trans (hb' s hs), t3, t4, t5, t6, t7, t8, t9, t10,
    fun s hs _ => t11 s hs (hb' s hs), t12, fun s hs _ => t13 s hs (hb' s hs), fun s hs _ => t14 s hs (hb' s hs)⟩, tc⟩

set_option maxHeartbeats 1000000 in
/-- **The inputs of `rc9:cont` for the restriction of a named smooth family to large parameters.** -/
theorem contInputs_restrict (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ}
    (hρ : 2 ≤ ρ) : ∃ βc : ℝ, ∀ b (hb : βmin ≤ b), βc ≤ b → ∀ (C : CutsData) (χ : ℝ → ℝ),
      VIIC.Need.ContInputs (PF.restrict hb) ρ C χ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := cont_part2 h G hg hρ
  obtain ⟨β₂, hβ₂, h2⟩ := pinCoeff_C1 h G hg
  obtain ⟨β₃, ⟨cA, cM, cP⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₄, h4⟩ := ref_far_envelopes
  obtain ⟨β₅, h5⟩ := eventually_atTop.mp (Terminal.ev_scales hν)
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max β₅ G.βs)), fun b hb hbc C χ => ?_⟩
  simp only [max_le_iff] at hbc
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, bs⟩ := hbc
  have hb1 : 1 < b := hβ₁.trans_le b1
  have emax : max b 1 = b := max_eq_left hb1.le
  intro _ _ _ _ hχ
  rw [emax]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact cA.continuousOn.mono fun β hβ => b3.trans (le_of_lt hβ)
  · exact cP.continuousOn.mono fun β hβ => b3.trans (le_of_lt hβ)
  · intro β hβ
    have hβ' : b < β := hβ
    obtain ⟨⟨-, -, -, p4, p5⟩, -⟩ := h4 β (b4.trans hβ'.le) ν hν
    obtain ⟨s1, s2, -, -, s5, -⟩ := h5 β (b5.trans hβ'.le)
    refine ⟨by linarith, p4, ?_⟩
    have hP0 : 0 < Dyn.refP ν β := by linarith
    have hl := Real.log_le_sub_one_of_pos (show 0 < β by linarith)
    have hP2 : 2 ≤ Dyn.refP ν β := by linarith
    have hM : 0 < C.M := C.hM_pos
    have h6 : 0 ≤ C.M * Real.log (Dyn.refP ν β) := mul_nonneg hM.le (Real.log_nonneg p4)
    have h7 := innerC0_bounds.2
    unfold cutPoint
    have h8 : -1 ≤ (C.M * Real.log (Dyn.refP ν β) - innerC0) / Dyn.refP ν β := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  · intro j _
    have h3 := h2 b b2 bs j
    have h3' : ContDiffOn ℝ 1 (fun β => if hβ : b ≤ β then ((PF.restrict hb).five β hβ).pinCoeff j else 0) (Ioi b) := by
      refine h3.congr fun β hβ => ?_
      have hβ' : b ≤ β := le_of_lt hβ
      rw [dite_eq_left hβ', dite_eq_left (hb.trans hβ')]
      rfl
    exact ⟨h3'.continuousOn, h3'⟩
  · intro βch K₀ F₀ T₀ τmax smax F T y hβch hflow
    dsimp only
    intro htraj hcβ hcK hch hck hcτ hcdh hcdk
    obtain ⟨D, hD⟩ : ∃ D : Set ((Fin 4 → ℝ) × ℝ), D = {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} := ⟨_, rfl⟩
    have hbl : b ≤ βch := le_of_lt hβch
    have hβb : ∀ p ∈ D, b ≤ (y p.1).β p.2 := fun p hp => by
      rw [hD] at hp
      exact hbl.trans ((htraj p.1 hp.1).1.1 p.2 hp.2).1.le
    have key := h1 hχ βch K₀ F₀ T₀ τmax smax F T y (b1.trans hbl) (bs.trans hbl) hflow D hD
      (fun θ hθ => traj_restrict hb hbl (htraj θ hθ)) (by rw [hD]; exact hcβ) (by rw [hD]; exact hcK) (by rw [hD]; exact hch)
      (by rw [hD]; exact hck) (by rw [hD]; exact hcτ) (by rw [hD]; exact hcdh) (by rw [hD]; exact hcdk)
    unfold ContPart2 at key
    dsimp only at key
    rw [← hD] at key ⊢
    obtain ⟨k1, ⟨k2, k3, k4, k5, k6, k7⟩, k8, k9, k10, k11⟩ := key
    have hx : ∀ q ∈ D ×ˢ Ici (0 : ℝ), b ≤ (y q.1.1).β q.1.2 := fun q hq => hβb q.1 hq.1
    have hJ : ∀ θ ∈ cube 4, ∀ s ∈ {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}, b ≤ (y θ).β s := fun θ hθ s hs =>
      hβb (θ, s) (by rw [hD]; exact ⟨hθ, hs⟩)
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun i => ?_, fun j hj => ?_, ?_, fun θ hθ => ?_⟩
    · refine k1.congr fun p hp => ?_
      exact dite_two (hβb p hp) (hb.trans (hβb p hp)) rfl
    · refine k2.congr fun q hq => ?_
      exact dite_two (hx q hq) (hb.trans (hx q hq)) rfl
    · refine k3.congr fun q hq => ?_
      exact dite_two (hx q hq) (hb.trans (hx q hq)) rfl
    · refine k4.congr fun q hq => ?_
      exact congrArg (fun t => √(profEvalE ν ((y q.1.1).β q.1.2) q.2) * t) (dite_two (hx q hq) (hb.trans (hx q hq)) rfl)
    · refine k5.congr fun q hq => ?_
      exact dite_two (hx q hq) (hb.trans (hx q hq)) rfl
    · refine k6.congr fun q hq => ?_
      exact dite_two (hx q hq) (hb.trans (hx q hq)) rfl
    · intro p₀ hp₀
      obtain ⟨U, hU, Ce, m, hCe, hbd⟩ := k7 p₀ hp₀
      refine ⟨U ∩ D, inter_mem hU self_mem_nhdsWithin, Ce, m, hCe, fun p hp x hx0 => ?_⟩
      have hq := hbd p hp.1 x hx0
      rw [dite_eq_left (hb.trans (hβb p hp.2)), dite_eq_left (hb.trans (hβb p hp.2)),
        dite_eq_left (hb.trans (hβb p hp.2))] at hq
      rw [dite_eq_left (hβb p hp.2), dite_eq_left (hβb p hp.2), dite_eq_left (hβb p hp.2)]
      exact hq
    · refine (k8 i).congr fun p hp => ?_
      exact dite_two (hβb p hp) (hb.trans (hβb p hp)) rfl
    · refine (k9 j hj).congr fun p hp => ?_
      exact dite_two (hβb p hp) (hb.trans (hβb p hp)) rfl
    · refine k10.congr fun p hp => ?_
      exact dite_two (hβb p hp) (hb.trans (hβb p hp)) rfl
    · obtain ⟨m1, m2, m3, m4⟩ := k11 θ hθ
      refine ⟨m1, fun i hi => ?_, fun j hj => ?_, ?_⟩
      · refine (m2 i hi).congr fun s hs => ?_
        exact dite_two (hJ θ hθ s hs) (hb.trans (hJ θ hθ s hs)) rfl
      · refine (m3 j hj).congr fun s hs => ?_
        exact dite_two (hJ θ hθ s hs) (hb.trans (hJ θ hθ s hs)) rfl
      · refine m4.congr fun s hs => ?_
        exact dite_two (hJ θ hθ s hs) (hb.trans (hJ θ hθ s hs)) rfl

/-- **Proposition `rc9:cont`** for the restriction of a named smooth family to large parameters. -/
theorem rc9_cont_restrict (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ}
    (hρ : 2 ≤ ρ) : ∃ βc : ℝ, ∀ b (hb : βmin ≤ b), βc ≤ b → ∀ (C : CutsData) (χ : ℝ → ℝ),
      rc9_cont_statement' (PF.restrict hb) ρ C χ := by
  obtain ⟨βc, h1⟩ := contInputs_restrict h G hg hρ
  exact ⟨βc, fun b hb hbc C χ => VIIC.rc9_cont_of _ ρ C χ (h1 b hb hbc C χ)⟩

set_option maxHeartbeats 1000000 in
/-- **The speed `e` and the phase offset `b` are continuous in `(θ, s)`** along the chart trajectories (part of
Proposition `rc9:cont`), for every profile family beyond a threshold. -/
theorem speed_cont (PF : ProfileFamily ν ω βmin) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βc : ℝ, 1 < βc ∧ ∀ {χ : ℝ → ℝ} (βch K₀ : ℝ) (τmax smax : (Fin 4 → ℝ) → EReal)
      (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj), βc ≤ βch →
      ∀ Dset : Set ((Fin 4 → ℝ) × ℝ), Dset = {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} →
      (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).b) Dset ∧
        ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).speedE ν ρ) Dset := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₆, ⟨cA, cM, -⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₇, h7⟩ := ref_far_envelopes
  refine ⟨max (max β₆ β₇) (Real.exp 2), lt_of_lt_of_le (Real.one_lt_exp_iff.mpr two_pos) (le_max_right _ _), ?_⟩
  intro χ βch K₀ τmax smax F T y hb Dset hDset htraj hcβ hcK hch
  simp only [max_le_iff] at hb
  obtain ⟨⟨b6, b7⟩, be⟩ := hb
  have hβch1 : 1 < βch := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr two_pos) be
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hDs : ∀ p ∈ Dset, p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1 := fun p hp => by rw [hDset] at hp; exact hp
  have dom : ∀ p ∈ Dset, ((y p.1).state p.2).memDomain βch K₀ (τmax p.1) := fun p hp =>
    (htraj p.1 (hDs p hp).1).1.1 p.2 (hDs p hp).2
  have hβb : ∀ p ∈ Dset, βch < (y p.1).β p.2 := fun p hp => (dom p hp).1
  have hβ1 : ∀ p ∈ Dset, 1 < (y p.1).β p.2 := fun p hp => hβch1.trans (hβb p hp)
  have hK0 : ∀ p ∈ Dset, 0 < (y p.1).K p.2 := by
    intro p hp
    have q := dom p hp
    have q1 : K₀ / 4 < (y p.1).K p.2 := q.2.1
    have q2 : (y p.1).K p.2 < 2 * K₀ := q.2.2.1
    linarith
  have sgn : ∀ β, βch < β → 0 < refMu ν β ∧ 0 < 2 * refA ν β - calWdot β * refMu ν β := by
    intro β hβ
    obtain ⟨⟨m1, m2, -, -, m5⟩, -⟩ := h7 β (b7.trans hβ.le) ν hν
    refine ⟨m1, ?_⟩
    have hl : 2 ≤ Real.log β := by
      have h1 := Real.log_le_log (Real.exp_pos 2) (be.trans hβ.le)
      rwa [Real.log_exp] at h1
    have hW : calWdot β ≤ 3 := by
      have h2 : calWdot β = 2 + 2 / Real.log β := rfl
      rw [h2]
      have h3 : 2 / Real.log β ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
      linarith
    have h4 := mul_le_mul_of_nonneg_right hW m1.le
    linarith
  have ca : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refA ν ((y p.1).β p.2)) Dset :=
    cA.continuousOn.comp hcβ fun p hp => b6.trans (hβb p hp).le
  have cμ : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refMu ν ((y p.1).β p.2)) Dset :=
    cM.continuousOn.comp hcβ fun p hp => b6.trans (hβb p hp).le
  have hden : ∀ p ∈ Dset, pExp ρ * chartB ρ ((y p.1).β p.2) ((y p.1).K p.2) - calWdot ((y p.1).β p.2) ≠ 0 := by
    intro p hp
    obtain ⟨hθ, h0, h1⟩ := hDs p hp
    obtain ⟨⟨-, -, -, -, -, -, -, t8, t9, -, -, -, -, -⟩, -⟩ := htraj p.1 hθ
    have mem : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax p.1 → ((p.1, s) : (Fin 4 → ℝ) × ℝ) ∈ Dset := fun s q0 q1 => by
      rw [hDset]; exact ⟨hθ, q0, q1⟩
    have csec : ContinuousOn (fun s : ℝ => ((p.1, s) : (Fin 4 → ℝ) × ℝ)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax p.1} := by
      fun_prop
    have r1 : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax p.1 → 1 < (y p.1).β s := fun s q0 q1 => hβ1 (p.1, s) (mem s q0 q1)
    have r2 : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax p.1 → 0 < (y p.1).K s := fun s q0 q1 => hK0 (p.1, s) (mem s q0 q1)
    have r3 : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax p.1 → βch < (y p.1).β s := fun s q0 q1 => hβb (p.1, s) (mem s q0 q1)
    have r4 : ContinuousOn (fun s => refA ν ((y p.1).β s)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax p.1} :=
      ca.comp (f := fun s : ℝ => ((p.1, s) : (Fin 4 → ℝ) × ℝ)) csec fun s hs => mem s hs.1 hs.2
    have r5 : ContinuousOn (fun s => refMu ν ((y p.1).β s)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax p.1} :=
      cμ.comp (f := fun s : ℝ => ((p.1, s) : (Fin 4 → ℝ) × ℝ)) csec fun s hs => mem s hs.1 hs.2
    have r6 : ContinuousOn (y p.1).h {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax p.1} :=
      hch.comp (f := fun s : ℝ => ((p.1, s) : (Fin 4 → ℝ) × ℝ)) csec fun s hs => mem s hs.1 hs.2
    exact den_ne (ν := ν) hρ (smax := smax p.1) (y := y p.1) r1 r2 (fun s q0 q1 => (sgn ((y p.1).β s) (r3 s q0 q1)).1)
      (fun s q0 q1 => (sgn ((y p.1).β s) (r3 s q0 q1)).2) r4 r5 r6 (fun s q0 q1 => t8 s ⟨q0, q1⟩)
      (fun s q0 q1 => t9 s ⟨q0, q1⟩) p.2 h0 h1
  have cB : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => chartB ρ ((y p.1).β p.2) ((y p.1).K p.2)) Dset := by
    have q0 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2 / ((ρ : ℝ) * (y p.1).K p.2)) Dset :=
      hcβ.div (continuousOn_const.mul hcK) fun p hp => (mul_pos hρ0 (hK0 p hp)).ne'
    have q1 : ∀ p ∈ Dset, (y p.1).β p.2 / ((ρ : ℝ) * (y p.1).K p.2) ≠ 0 := fun p hp =>
      ne_of_gt (div_pos (by linarith [hβ1 p hp]) (mul_pos hρ0 (hK0 p hp)))
    have q2 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).β p.2 / ((ρ : ℝ) * (y p.1).K p.2)) ^ pExp ρ) Dset :=
      q0.rpow_const fun p hp => Or.inl (q1 p hp)
    exact q2
  have cX : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Real.exp (2 * (y p.1).h p.2)) Dset :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)
  have cW : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => calWdot ((y p.1).β p.2)) Dset := by
    have q : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => 2 + 2 / Real.log ((y p.1).β p.2)) Dset :=
      continuousOn_const.add (continuousOn_const.div (hcβ.log fun p hp => by linarith [hβ1 p hp])
        fun p hp => (Real.log_pos (hβ1 p hp)).ne')
    exact q
  constructor
  · have q : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (Real.exp (2 * (y p.1).h p.2) - 1) / 2) Dset :=
      (cX.sub continuousOn_const).div_const 2
    exact q
  · have q : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Real.exp (2 * (y p.1).h p.2) * (2 * refA ν ((y p.1).β p.2) -
        pExp ρ * chartB ρ ((y p.1).β p.2) ((y p.1).K p.2) * refMu ν ((y p.1).β p.2)) /
        (pExp ρ * chartB ρ ((y p.1).β p.2) ((y p.1).K p.2) - calWdot ((y p.1).β p.2))) Dset :=
      (cX.mul ((continuousOn_const.mul ca).sub ((continuousOn_const.mul cB).mul cμ))).div
        ((continuousOn_const.mul cB).sub cW) hden
    exact q

end ThermoBlowup.ChartC1
