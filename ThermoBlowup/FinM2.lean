/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 2): M7 — Early Lemmas for Track G (`Need.ChartInputs` (2) & `Need.ContInputs` (1, 2))

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this file provides the complete M7 regularity package for
Track G, proved over opaque `SmoothPack` and wrapped cleanly for `FinalData`:
1. **General 5D Reflection Lemma (`refl_contDiff_of_half`)**: any function `g(θ, (β, K, k, τ), h)`
   that is `C¹` in `p = ((β, K, k, τ), h)` on the half-space `τ ≥ 0` with jointly continuous
   `(g, D_p g)` extends via `g_ext(z, τ, h) = 2 g(z, 0, h) - g(z, -τ, h)` (`τ < 0`) to a `C¹`
   function on the reflected open domain `Ω₀` with jointly continuous `(g_ext, fderiv ℝ (g_ext ·))`.
2. **Chart-field `C¹` regularity (`chart_fields_C1_final`)**: for `βM < βch`, `0 < K₀`, and any
   `IsParamPhysicalFlow`, proves ALL 6 clauses of `Need.ChartInputs` (2a) for `sigmaExt` and `pinExt`,
   AND simultaneously proves the exact same `C¹` + joint continuity of `(f, Df)` on `Ω₀` for the
   reflected modal projections `modeQExt i` (`∀ i : ModeIdx`) and `remPsiExt j` (`∀ j : ModeIdx`)!
3. **Exact `∂_h (σ(U))` identity (`chart_sigma_dPhase_final`)**: proves BOTH conjuncts of
   `Need.ChartInputs` (2b) verbatim on `τ ≥ 0` via `JC1.curve` in `h` + linearity of `S.sigmaFn`.
4. **`ContInputs` scalar and flow regularity (`cont_inputs_part1_final`, `cont_inputs_part2_final`)**:
   - Part (1): `refA`, `refP` continuous/positive/`≥ 1`, `0 ≤ cutPoint C.M (refP)`, and `pinCoeff j`
     continuous & `ContDiffOn ℝ 1` on `Ioi βM`.
   - Part (2a): `ContinuousOn dPhaseG Dset`.
   - Part (2b): joint `(p, x)` continuity on `Dset ×ˢ Ici 0` AND local polynomial envelopes for
     `Wu, Wv, √E Wu, Ru, Rv`.
   - Part (2c): continuity on `Dset` of `modeQ i` (`∀ i`), `psiFn j remR` (`∀ j ∈ frameModes`), `fastZf`,
     AND `ContDiffOn ℝ 1` in `s` on `J = {s | 0 ≤ s ∧ (s : EReal) < smax θ}` of `(y θ).β`, `modeQ i`,
     `psiFn j remR`, and `fastZf` (under the non-vanishing denominator condition `calWdot < pExp ρ * B`
     supplied by `rc9:chart`).
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynStmtR6
import ThermoBlowup.ChartDAE
import ThermoBlowup.ExactEnvelope
import ThermoBlowup.ExactFrozen

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol
open ThermoBlowup.Wave2 ThermoBlowup.DynCold

/-! ### 1. 5D Chart Coordinates and General Reflection Lemma -/

/-- The 4D chart coordinate space `E = (β, K, k, τ)` matching `Need.ChartInputs`. -/
abbrev ChartE := ℝ × ℝ × ℝ × ℝ
/-- The 5D chart state space `ChartP = ((β, K, k, τ), h)` matching `Need.ChartInputs`. -/
abbrev ChartP := ChartE × ℝ
/-- The compact parameter cube `Θ = {θ : Fin 4 → ℝ // θ ∈ cube 4}`. -/
abbrev ParamTheta := {θ : Fin 4 → ℝ // θ ∈ cube 4}

/-- Extract `ChartState` from `p = ((β, K, k, τ), h) : ChartP`. -/
def chartStOf (p : ChartP) : ChartState := ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩

/-- Extract the physical time coordinate `τ` from `p : ChartP`. -/
def chartTauOf (p : ChartP) : ℝ := p.1.2.2.2

/-- The nonnegative-time half-space `S = {p : ChartP | 0 ≤ τ}`. -/
def chartHalfSpace : Set ChartP := {p | 0 ≤ chartTauOf p}

/-- Reflection extension `g_ext(z, τ, h) = 2 g(z, 0, h) - g(z, -τ, h)` for `τ < 0`. -/
noncomputable def chartReflOf (g : ParamTheta → ChartP → ℝ) (θ : ParamTheta) (p : ChartP) : ℝ :=
  if 0 ≤ p.1.2.2.2 then g θ p
  else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
       g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)

/-- Linear projection `((β, K, k, τ), h) ↦ ((β, K, k, 0), h)`. -/
private noncomputable def proj0CLM : ChartP →L[ℝ] ChartP :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by simp }

/-- Linear reflection `((β, K, k, τ), h) ↦ ((β, K, k, -τ), h)`. -/
private noncomputable def flipTauCLM : ChartP →L[ℝ] ChartP :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp }

private lemma two_proj0_sub_flipTau :
    (2 : ℝ) • proj0CLM - flipTauCLM = ContinuousLinearMap.id ℝ ChartP := by
  apply ContinuousLinearMap.ext
  rintro ⟨⟨a, b, c, d⟩, e⟩
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, proj0CLM, flipTauCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk,
    Prod.mk_sub_mk, smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring

private lemma uniqueDiffOn_chartHalfSpace : UniqueDiffOn ℝ chartHalfSpace := by
  have heq : chartHalfSpace =
      ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)))) ×ˢ (univ : Set ℝ) := by
    ext ⟨⟨a, b, c, d⟩, e⟩
    simp [chartHalfSpace, chartTauOf]
  rw [heq]
  exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)))).prod uniqueDiffOn_univ)

/-- **General 5D Reflection Lemma**: if `g` is `C¹` on `Ω₀ ∩ (Θ × chartHalfSpace)` with jointly
continuous `(g, Dg)` and `Ω₀` is open and invariant under `proj0CLM` and `flipTauCLM`, then
`chartReflOf g` is `C¹` on `Ω₀` with jointly continuous `(gExt, fderiv ℝ (gExt ·))`. -/
lemma refl_contDiff_of_half {Ω₀ : Set (ParamTheta × ChartP)}
    (hΩ_open : IsOpen Ω₀)
    (hΩ_proj : ∀ q ∈ Ω₀, (q.1, proj0CLM q.2) ∈ Ω₀)
    (hΩ_flip : ∀ q ∈ Ω₀, (q.1, flipTauCLM q.2) ∈ Ω₀)
    {g : ParamTheta → ChartP → ℝ} {Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ)}
    (hg_cont : ContinuousOn (fun q : ParamTheta × ChartP => g q.1 q.2) {q ∈ Ω₀ | 0 ≤ chartTauOf q.2})
    (hDg_cont : ContinuousOn (fun q : ParamTheta × ChartP => Dg q.1 q.2) {q ∈ Ω₀ | 0 ≤ chartTauOf q.2})
    (hder : ∀ q ∈ Ω₀, 0 ≤ chartTauOf q.2 →
      HasFDerivWithinAt (g q.1) (Dg q.1 q.2) chartHalfSpace q.2) :
    let gExt := chartReflOf g
    ContinuousOn (fun q : ParamTheta × ChartP => gExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ (gExt q.1) q.2) Ω₀ ∧
    (∀ θ : ParamTheta, ContDiffOn ℝ 1 (gExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    (∀ q ∈ Ω₀, 0 ≤ chartTauOf q.2 → fderiv ℝ (gExt q.1) q.2 = Dg q.1 q.2) := by
  intro gExt
  let DgExt : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ) := fun θ p =>
    if 0 ≤ chartTauOf p then Dg θ p
    else (2 : ℝ) • ((Dg θ (proj0CLM p)).comp proj0CLM) - (Dg θ (flipTauCLM p)).comp flipTauCLM
  have htau_cont : Continuous (fun q : ParamTheta × ChartP => chartTauOf q.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
  have htauP_cont : Continuous chartTauOf :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  -- At every `q = (θ, p) ∈ Ω₀`, `HasFDerivAt (gExt θ) (DgExt θ p) p`!
  have hhasF : ∀ q ∈ Ω₀, HasFDerivAt (gExt q.1) (DgExt q.1 q.2) q.2 := by
    intro ⟨θ, p⟩ hq
    rcases lt_trichotomy (0 : ℝ) (chartTauOf p) with hpos | hzero | hneg
    · -- `τ > 0`: `gExt θ =ᶠ[𝓝 p] g θ`
      have hopen_pos : {p' : ChartP | 0 < chartTauOf p'} ∈ 𝓝 p :=
        (isOpen_lt continuous_const htauP_cont).mem_nhds hpos
      have hhalf_nhds : chartHalfSpace ∈ 𝓝 p :=
        Filter.mem_of_superset hopen_pos fun p' hp' => show 0 ≤ chartTauOf p' from le_of_lt hp'
      have hd_g : HasFDerivAt (g θ) (Dg θ p) p :=
        (hder (θ, p) hq hpos.le).hasFDerivAt hhalf_nhds
      have hev : gExt θ =ᶠ[𝓝 p] g θ := by
        filter_upwards [hopen_pos] with p' hp'
        unfold gExt chartReflOf
        exact ite_eq_left hp'.le
      have hDeq : DgExt θ p = Dg θ p := by dsimp only [DgExt]; exact ite_eq_left hpos.le
      rw [hDeq]
      exact hd_g.congr_of_eventuallyEq hev
    · -- `τ = 0`: split into `{τ ≥ 0} ∪ {τ ≤ 0}`
      have hτ0 : chartTauOf p = 0 := hzero.symm
      have hτ0_nn : 0 ≤ chartTauOf p := by rw [hτ0]
      have hproj_p : proj0CLM p = p := by
        rcases p with ⟨⟨a, b, c, d⟩, e⟩; simp only [chartTauOf] at hτ0; subst hτ0; rfl
      have hflip_p : flipTauCLM p = p := by
        rcases p with ⟨⟨a, b, c, d⟩, e⟩; simp only [chartTauOf] at hτ0; subst hτ0; simp [flipTauCLM]
      have hDeq : DgExt θ p = Dg θ p := by dsimp only [DgExt]; exact ite_eq_left hτ0_nn
      rw [hDeq]
      have hdg0 : HasFDerivWithinAt (g θ) (Dg θ p) chartHalfSpace p := hder (θ, p) hq hτ0_nn
      have hpos_d : HasFDerivWithinAt (gExt θ) (Dg θ p) chartHalfSpace p := by
        refine hdg0.congr (fun p' hp' => ?_) ?_
        · unfold gExt chartReflOf; exact ite_eq_left hp'
        · unfold gExt chartReflOf; exact ite_eq_left hτ0_nn
      have hneg_d : HasFDerivWithinAt (gExt θ) (Dg θ p) {p' : ChartP | chartTauOf p' ≤ 0} p := by
        have h1 : HasFDerivWithinAt (fun p' => g θ (proj0CLM p')) ((Dg θ p).comp proj0CLM)
            {p' | chartTauOf p' ≤ 0} p := by
          have hdg : HasFDerivWithinAt (g θ) (Dg θ p) chartHalfSpace (proj0CLM p) := by
            rw [hproj_p]; exact hdg0
          exact hdg.comp p proj0CLM.hasFDerivAt.hasFDerivWithinAt (fun p' _ => show (0 : ℝ) ≤ 0 from le_rfl)
        have h2 : HasFDerivWithinAt (fun p' => g θ (flipTauCLM p')) ((Dg θ p).comp flipTauCLM)
            {p' | chartTauOf p' ≤ 0} p := by
          have hdg : HasFDerivWithinAt (g θ) (Dg θ p) chartHalfSpace (flipTauCLM p) := by
            rw [hflip_p]; exact hdg0
          exact hdg.comp p flipTauCLM.hasFDerivAt.hasFDerivWithinAt
            (fun p' hp' => show 0 ≤ -chartTauOf p' by linarith [show chartTauOf p' ≤ 0 from hp'])
        have hcomb := (h1.const_mul (2 : ℝ)).sub h2
        have hcomb' : (2 : ℝ) • ((Dg θ p).comp proj0CLM) - (Dg θ p).comp flipTauCLM = Dg θ p := by
          apply ContinuousLinearMap.ext; intro v
          have hlin := congrArg (fun L : ChartP →L[ℝ] ChartP => Dg θ p (L v)) two_proj0_sub_flipTau
          simpa [sub_apply, smul_apply, map_sub, map_smul] using hlin
        rw [hcomb'] at hcomb
        refine hcomb.congr (fun p' hp' => ?_) ?_
        · unfold gExt chartReflOf
          by_cases h0 : 0 ≤ p'.1.2.2.2
          · have heq0 : p'.1.2.2.2 = 0 := le_antisymm hp' h0
            rw [ite_eq_left h0]
            have hp0 : proj0CLM p' = p' := by rcases p' with ⟨⟨_,_,_,_⟩,_⟩; dsimp only at heq0; subst heq0; rfl
            have hpf : flipTauCLM p' = p' := by rcases p' with ⟨⟨_,_,_,_⟩,_⟩; dsimp only at heq0; subst heq0; simp [flipTauCLM]
            simp only [Pi.sub_apply]; rw [hp0, hpf]; ring
          · rw [ite_eq_right h0]; rfl
        · unfold gExt chartReflOf
          have hτ0_nn' : 0 ≤ p.1.2.2.2 := hτ0_nn
          simp only [Pi.sub_apply]; rw [ite_eq_left hτ0_nn', hproj_p, hflip_p]; ring
      have hunion := hpos_d.union hneg_d
      have huniv : chartHalfSpace ∪ {p' : ChartP | chartTauOf p' ≤ 0} = univ := by
        ext p'; simp only [mem_union, chartHalfSpace, mem_ofPred_eq, mem_univ, iff_true]
        exact le_total 0 (chartTauOf p')
      rw [huniv, hasFDerivWithinAt_univ] at hunion
      exact hunion
    · -- `τ < 0`: `gExt θ =ᶠ[𝓝 p] 2 * g θ (proj0CLM ·) - g θ (flipTauCLM ·)`
      have hopen_neg : {p' : ChartP | chartTauOf p' < 0} ∈ 𝓝 p :=
        (isOpen_lt htauP_cont continuous_const).mem_nhds hneg
      have hDeq : DgExt θ p = (2 : ℝ) • ((Dg θ (proj0CLM p)).comp proj0CLM) -
          (Dg θ (flipTauCLM p)).comp flipTauCLM := by
        dsimp only [DgExt]; exact ite_eq_right (not_le.mpr hneg)
      rw [hDeq]
      have h1 : HasFDerivAt (fun p' => g θ (proj0CLM p')) ((Dg θ (proj0CLM p)).comp proj0CLM) p := by
        have hdg : HasFDerivWithinAt (g θ) (Dg θ (proj0CLM p)) chartHalfSpace (proj0CLM p) :=
          hder (θ, proj0CLM p) (hΩ_proj (θ, p) hq) (show (0 : ℝ) ≤ 0 from le_rfl)
        rw [← hasFDerivWithinAt_univ]
        exact hdg.comp p proj0CLM.hasFDerivAt.hasFDerivWithinAt (fun _ _ => show (0 : ℝ) ≤ 0 from le_rfl)
      have h2 : HasFDerivAt (fun p' => g θ (flipTauCLM p')) ((Dg θ (flipTauCLM p)).comp flipTauCLM) p := by
        have hfp_pos : 0 < chartTauOf (flipTauCLM p) := by change 0 < -chartTauOf p; linarith
        have hnhds : chartHalfSpace ∈ 𝓝 (flipTauCLM p) :=
          Filter.mem_of_superset ((isOpen_lt (continuous_const (y := (0 : ℝ))) htauP_cont).mem_nhds hfp_pos)
            fun p' hp' => show 0 ≤ chartTauOf p' from le_of_lt hp'
        have hdg : HasFDerivAt (g θ) (Dg θ (flipTauCLM p)) (flipTauCLM p) :=
          (hder (θ, flipTauCLM p) (hΩ_flip (θ, p) hq) hfp_pos.le).hasFDerivAt hnhds
        exact hdg.comp p flipTauCLM.hasFDerivAt
      have hev : gExt θ =ᶠ[𝓝 p] fun p' => 2 * g θ (proj0CLM p') - g θ (flipTauCLM p') := by
        filter_upwards [hopen_neg] with p' hp'
        unfold gExt chartReflOf
        have hnot : ¬ 0 ≤ p'.1.2.2.2 := not_le.mpr hp'
        rw [ite_eq_right hnot]; rfl
      exact ((h1.const_mul (2 : ℝ)).sub h2).congr_of_eventuallyEq hev
  -- Joint continuity of `gExt` and `DgExt` on `Ω₀` by closed union `{τ ≥ 0} ∪ {τ ≤ 0}`
  have hmap_proj : MapsTo (fun q : ParamTheta × ChartP => (q.1, proj0CLM q.2))
      {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} :=
    fun q hq => ⟨hΩ_proj q hq.1, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hmap_flip : MapsTo (fun q : ParamTheta × ChartP => (q.1, flipTauCLM q.2))
      {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} :=
    fun q hq => ⟨hΩ_flip q hq.1, by change 0 ≤ -chartTauOf q.2; linarith [hq.2]⟩
  have hc_proj : Continuous (fun q : ParamTheta × ChartP => (q.1, proj0CLM q.2)) :=
    continuous_fst.prodMk (proj0CLM.continuous.comp continuous_snd)
  have hc_flip : Continuous (fun q : ParamTheta × ChartP => (q.1, flipTauCLM q.2)) :=
    continuous_fst.prodMk (flipTauCLM.continuous.comp continuous_snd)
  have hgExt_cont : ContinuousOn (fun q : ParamTheta × ChartP => gExt q.1 q.2) Ω₀ := by
    have hsplit : Ω₀ = {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} ∪ {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} := by
      ext q; simp only [mem_union, mem_ofPred_eq]
      exact ⟨fun hq => (le_total 0 (chartTauOf q.2)).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hsplit]
    have h1 : ContinuousOn (fun q : ParamTheta × ChartP => gExt q.1 q.2) {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} :=
      hg_cont.congr fun q hq => by unfold gExt chartReflOf; exact ite_eq_left hq.2
    have h2 : ContinuousOn (fun q : ParamTheta × ChartP => gExt q.1 q.2) {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} := by
      have hp := hg_cont.comp hc_proj.continuousOn hmap_proj
      have hf := hg_cont.comp hc_flip.continuousOn hmap_flip
      refine (((continuousOn_const (c := (2 : ℝ))).mul hp).sub hf).congr fun ⟨θ, ⟨⟨a, b, c, d⟩, e⟩⟩ hq => ?_
      unfold gExt chartReflOf
      by_cases h0 : 0 ≤ d
      · have heq0 : d = 0 := le_antisymm hq.2 h0
        subst heq0
        rw [ite_eq_left h0]
        have hp0 : proj0CLM ((a, b, c, 0), e) = ((a, b, c, 0), e) := rfl
        have hpf : flipTauCLM ((a, b, c, 0), e) = ((a, b, c, 0), e) := by simp [flipTauCLM]
        simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
        rw [hp0, hpf]; ring
      · rw [ite_eq_right h0]; rfl
    -- Patch on relative closed subsets of `Ω₀`
    intro q hq
    rcases lt_trichotomy (0 : ℝ) (chartTauOf q.2) with hpos | hzero | hneg
    · have hmem : {q' ∈ Ω₀ | 0 ≤ chartTauOf q'.2} ∈ 𝓝[Ω₀] q := by
        have hop : IsOpen {q' : ParamTheta × ChartP | 0 < chartTauOf q'.2} :=
          isOpen_lt continuous_const htau_cont
        exact mem_nhdsWithin.mpr ⟨_, hop, hpos, fun q' ⟨h1', h2'⟩ => ⟨h2', le_of_lt h1'⟩⟩
      rw [← hsplit]
      exact (h1 q ⟨hq.elim And.left And.left, hpos.le⟩).mono_of_mem_nhdsWithin hmem
    · have hq0 : q ∈ Ω₀ := hq.elim And.left And.left
      exact (h1 q ⟨hq0, by linarith⟩).union (h2 q ⟨hq0, by linarith⟩)
    · have hmem : {q' ∈ Ω₀ | chartTauOf q'.2 ≤ 0} ∈ 𝓝[Ω₀] q := by
        have hop : IsOpen {q' : ParamTheta × ChartP | chartTauOf q'.2 < 0} :=
          isOpen_lt htau_cont continuous_const
        exact mem_nhdsWithin.mpr ⟨_, hop, hneg, fun q' ⟨h1', h2'⟩ => ⟨h2', le_of_lt h1'⟩⟩
      rw [← hsplit]
      exact (h2 q ⟨hq.elim And.left And.left, hneg.le⟩).mono_of_mem_nhdsWithin hmem
  have hDgExt_cont : ContinuousOn (fun q : ParamTheta × ChartP => DgExt q.1 q.2) Ω₀ := by
    have hsplit : Ω₀ = {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} ∪ {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} := by
      ext q; simp only [mem_union, mem_ofPred_eq]
      exact ⟨fun hq => (le_total 0 (chartTauOf q.2)).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hsplit]
    have h1 : ContinuousOn (fun q : ParamTheta × ChartP => DgExt q.1 q.2) {q ∈ Ω₀ | 0 ≤ chartTauOf q.2} :=
      hDg_cont.congr fun q hq => by dsimp only [DgExt]; exact ite_eq_left hq.2
    have hcomp_proj : Continuous (fun L : ChartP →L[ℝ] ℝ => L.comp proj0CLM) :=
      (ContinuousLinearMap.compL ℝ ChartP ChartP ℝ).flip proj0CLM |>.continuous
    have hcomp_flip : Continuous (fun L : ChartP →L[ℝ] ℝ => L.comp flipTauCLM) :=
      (ContinuousLinearMap.compL ℝ ChartP ChartP ℝ).flip flipTauCLM |>.continuous
    have h2 : ContinuousOn (fun q : ParamTheta × ChartP => DgExt q.1 q.2) {q ∈ Ω₀ | chartTauOf q.2 ≤ 0} := by
      have hp := hcomp_proj.comp_continuousOn (hDg_cont.comp hc_proj.continuousOn hmap_proj)
      have hf := hcomp_flip.comp_continuousOn (hDg_cont.comp hc_flip.continuousOn hmap_flip)
      refine (((continuousOn_const (c := (2 : ℝ))).smul hp).sub hf).congr fun ⟨θ, ⟨⟨a, b, c, d⟩, e⟩⟩ hq => ?_
      dsimp only [DgExt, Function.comp_apply]
      by_cases h0 : 0 ≤ chartTauOf ((a, b, c, d), e)
      · have heq0 : d = 0 := le_antisymm hq.2 h0
        rw [ite_eq_left h0]
        subst heq0
        have hp0 : proj0CLM ((a, b, c, 0), e) = ((a, b, c, 0), e) := rfl
        have hpf : flipTauCLM ((a, b, c, 0), e) = ((a, b, c, 0), e) := by simp [flipTauCLM]
        change Dg θ ((a, b, c, 0), e) =
          (2 : ℝ) • ((Dg θ (proj0CLM ((a, b, c, 0), e))).comp proj0CLM) -
            (Dg θ (flipTauCLM ((a, b, c, 0), e))).comp flipTauCLM
        rw [hp0, hpf]
        apply ContinuousLinearMap.ext; intro v
        have hlin := congrArg (fun L : ChartP →L[ℝ] ChartP => Dg θ ((a, b, c, 0), e) (L v)) two_proj0_sub_flipTau
        simpa [sub_apply, smul_apply, map_sub, map_smul] using hlin.symm
      · rw [ite_eq_right h0]; rfl
    intro q hq
    rcases lt_trichotomy (0 : ℝ) (chartTauOf q.2) with hpos | hzero | hneg
    · have hmem : {q' ∈ Ω₀ | 0 ≤ chartTauOf q'.2} ∈ 𝓝[Ω₀] q := by
        have hop : IsOpen {q' : ParamTheta × ChartP | 0 < chartTauOf q'.2} :=
          isOpen_lt continuous_const htau_cont
        exact mem_nhdsWithin.mpr ⟨_, hop, hpos, fun q' ⟨h1', h2'⟩ => ⟨h2', le_of_lt h1'⟩⟩
      rw [← hsplit]
      exact (h1 q ⟨hq.elim And.left And.left, hpos.le⟩).mono_of_mem_nhdsWithin hmem
    · have hq0 : q ∈ Ω₀ := hq.elim And.left And.left
      exact (h1 q ⟨hq0, by linarith⟩).union (h2 q ⟨hq0, by linarith⟩)
    · have hmem : {q' ∈ Ω₀ | chartTauOf q'.2 ≤ 0} ∈ 𝓝[Ω₀] q := by
        have hop : IsOpen {q' : ParamTheta × ChartP | chartTauOf q'.2 < 0} :=
          isOpen_lt htau_cont continuous_const
        exact mem_nhdsWithin.mpr ⟨_, hop, hneg, fun q' ⟨h1', h2'⟩ => ⟨h2', le_of_lt h1'⟩⟩
      rw [← hsplit]
      exact (h2 q ⟨hq.elim And.left And.left, hneg.le⟩).mono_of_mem_nhdsWithin hmem
  have hfderiv_eq : ∀ q ∈ Ω₀, fderiv ℝ (gExt q.1) q.2 = DgExt q.1 q.2 :=
    fun q hq => (hhasF q hq).fderiv
  refine ⟨hgExt_cont, hDgExt_cont.congr fun q hq => hfderiv_eq q hq, fun θ => ?_, fun q hq hτ => ?_⟩
  · -- `ContDiffOn ℝ 1 (gExt θ) {p | (θ, p) ∈ Ω₀}`
    have hUopen : IsOpen {p : ChartP | (θ, p) ∈ Ω₀} :=
      hΩ_open.preimage (continuous_const.prodMk continuous_id)
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      contDiffOn_succ_iff_fderivWithin hUopen.uniqueDiffOn]
    refine ⟨fun p hp => (hhasF (θ, p) hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hcθ : ContinuousOn (fun p : ChartP => DgExt θ p) {p | (θ, p) ∈ Ω₀} :=
      hDgExt_cont.comp (f := fun p : ChartP => (θ, p)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hp => hp)
    exact hcθ.congr fun p hp => by
      rw [fderivWithin_of_isOpen hUopen hp, hfderiv_eq (θ, p) hp]
  · rw [hfderiv_eq q hq]; dsimp only [DgExt]; exact ite_eq_left hτ

/-! ### 2. Compactly-Supported 5D Fréchet Differentiability in `HSpace a₀` -/

private def basisP1 : ChartP := ((1, 0, 0, 0), 0)
private def basisP2 : ChartP := ((0, 1, 0, 0), 0)
private def basisP3 : ChartP := ((0, 0, 1, 0), 0)
private def basisP4 : ChartP := ((0, 0, 0, 1), 0)
private def basisP5 : ChartP := ((0, 0, 0, 0), 1)

private def coordP1 : ChartP →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ChartE ℝ)
private def coordP2 : ChartP →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ChartE ℝ))
private def coordP3 : ChartP →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ChartE ℝ)))
private def coordP4 : ChartP →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ChartE ℝ)))
private def coordP5 : ChartP →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ChartE ℝ

private lemma chartP_decomp (v : ChartP) :
    v = coordP1 v • basisP1 + coordP2 v • basisP2 + coordP3 v • basisP3 +
      coordP4 v • basisP4 + coordP5 v • basisP5 := by
  rcases v with ⟨⟨a, b, c, d⟩, e⟩
  simp [basisP1, basisP2, basisP3, basisP4, basisP5, coordP1, coordP2, coordP3, coordP4, coordP5]

set_option maxHeartbeats 800000 in
/-- Compactly-supported 5D Fréchet differentiability into `HSpace a₀` via Heine-Cantor + MVT +
`Exact.norm_toLpOU_le_env`. Zero dominated convergence needed! -/
private lemma toLpOU_hasFDerivWithinAt_of_cptSupp {a₀ : ℝ} (ha₀ : 0 < a₀)
    {W : Set (ParamTheta × ChartP)} (hW : IsOpen W) {X₀ : ℝ} (_hX₀ : 0 ≤ X₀)
    {g : ParamTheta → ChartP → ℝ → ℝ} {Dg : ParamTheta → ChartP → ℝ → (ChartP →L[ℝ] ℝ)}
    (hg_c : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => g r.1.1 r.1.2 r.2)
      ({q ∈ W | 0 ≤ chartTauOf q.2} ×ˢ Ici 0))
    (hDg_c : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => Dg r.1.1 r.1.2 r.2)
      ({q ∈ W | 0 ≤ chartTauOf q.2} ×ˢ Ici 0))
    (hder : ∀ q ∈ W, 0 ≤ chartTauOf q.2 → ∀ x ≥ 0,
      HasFDerivWithinAt (fun p' => g q.1 p' x) (Dg q.1 q.2 x) chartHalfSpace q.2)
    (hsupp : ∀ q ∈ W, 0 ≤ chartTauOf q.2 → ∀ x > X₀, g q.1 q.2 x = 0 ∧ Dg q.1 q.2 x = 0) :
    let Wp : Set (ParamTheta × ChartP) := {q ∈ W | 0 ≤ chartTauOf q.2}
    let G : ParamTheta → ChartP → HSpace a₀ := fun θ p => R10.toLpOU a₀ (fun x => (g θ p x : ℂ))
    let DG : ParamTheta → ChartP → (ChartP →L[ℝ] HSpace a₀) := fun θ p =>
      coordP1.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP1 : ℂ))) +
      coordP2.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP2 : ℂ))) +
      coordP3.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP3 : ℂ))) +
      coordP4.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP4 : ℂ))) +
      coordP5.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP5 : ℂ)))
    (∀ q ∈ Wp, HasFDerivWithinAt (G q.1) (DG q.1 q.2) chartHalfSpace q.2) ∧
    ContinuousOn (fun q : ParamTheta × ChartP => G q.1 q.2) Wp ∧
    ContinuousOn (fun q : ParamTheta × ChartP => DG q.1 q.2) Wp ∧
    (∀ q ∈ Wp, MemLp (fun x => (g q.1 q.2 x : ℂ)) 2 (ouMeasure a₀)) := by
  intro Wp G DG
  obtain ⟨M₀, hM₀, hnorm_env⟩ := Exact.norm_toLpOU_le_env ha₀ 0
  have hM₀' : ∀ (C : ℝ) (f : ℝ → ℝ), 0 ≤ C → (∀ x, 0 < x → |f x| ≤ C) →
      ‖R10.toLpOU a₀ (fun x => (f x : ℂ))‖ ≤ C * M₀ := fun C f hC hf =>
    hnorm_env C f hC fun x hx => by simpa using hf x hx
  have hmem_slice : ∀ {f : ParamTheta → ChartP → ℝ → ℝ},
      ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => f r.1.1 r.1.2 r.2) (Wp ×ˢ Ici 0) →
      (∀ q ∈ Wp, ∀ x > X₀, f q.1 q.2 x = 0) →
      ∀ q ∈ Wp, MemLp (fun x => (f q.1 q.2 x : ℂ)) 2 (ouMeasure a₀) := by
    intro f hfc hfs q hq
    have hc : ContinuousOn (f q.1 q.2) (Ici 0) :=
      hfc.comp (f := fun x : ℝ => (q, x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨hq, hx⟩)
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X₀)).exists_bound_of_continuousOn
      (hc.mono fun x hx => hx.1)
    refine memLp_poly ha₀ (A := |A|) (k := 0) (Complex.continuous_ofReal.comp_continuousOn hc) fun x hx => ?_
    rw [Complex.norm_real, pow_zero, mul_one]
    rcases le_or_gt x X₀ with hle | hgt
    · exact (hA x ⟨hx.le, hle⟩).trans (le_abs_self A)
    · rw [hfs q hq x hgt, norm_zero]; exact abs_nonneg _
  have hmem_g : ∀ q ∈ Wp, MemLp (fun x => (g q.1 q.2 x : ℂ)) 2 (ouMeasure a₀) :=
    hmem_slice hg_c fun q hq x hx => (hsupp q hq.1 hq.2 x hx).1
  have hmem_Dg : ∀ (v : ChartP) (q : ParamTheta × ChartP), q ∈ Wp →
      MemLp (fun x => (Dg q.1 q.2 x v : ℂ)) 2 (ouMeasure a₀) := fun v q hq => by
    have hcv : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => Dg r.1.1 r.1.2 r.2 v) (Wp ×ˢ Ici 0) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hDg_c
    exact hmem_slice (f := fun θ p x => Dg θ p x v) hcv
      (fun q' hq' x hx => by rw [(hsupp q' hq'.1 hq'.2 x hx).2]; rfl) q hq
  -- Explicit formula `DG θ p v = R10.toLpOU a₀ (fun x => (Dg θ p x v : ℂ))`
  have hDG_apply : ∀ q ∈ Wp, ∀ v : ChartP,
      DG q.1 q.2 v = R10.toLpOU a₀ (fun x => (Dg q.1 q.2 x v : ℂ)) := by
    intro q hq v
    have hsm : ∀ (c : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
        c • R10.toLpOU a₀ (fun x => (f x : ℂ)) = R10.toLpOU a₀ (fun x => ((c * f x : ℝ) : ℂ)) := by
      intro c f hf
      have hcf : MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
        (hf.const_mul (c : ℂ)).ae_eq (ae_of_all _ fun x => by simp)
      rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hcf]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp, hcf.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, Complex.real_smul]; push_cast; rfl
    have hadd : ∀ {f₁ f₂ : ℝ → ℝ}, MemLp (fun x => (f₁ x : ℂ)) 2 (ouMeasure a₀) →
        MemLp (fun x => (f₂ x : ℂ)) 2 (ouMeasure a₀) →
        R10.toLpOU a₀ (fun x => (f₁ x : ℂ)) + R10.toLpOU a₀ (fun x => (f₂ x : ℂ)) =
          R10.toLpOU a₀ (fun x => ((f₁ x + f₂ x : ℝ) : ℂ)) := by
      intro f₁ f₂ h1 h2
      have h12 : MemLp (fun x => ((f₁ x + f₂ x : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
        (h1.add h2).ae_eq (ae_of_all _ fun x => by simp)
      rw [R10.toLpOU_eq_of_memLp h1, R10.toLpOU_eq_of_memLp h2, R10.toLpOU_eq_of_memLp h12]
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (h1.toLp _) (h2.toLp _), h1.coeFn_toLp, h2.coeFn_toLp, h12.coeFn_toLp]
        with x h1' h2' h3' h4'
      rw [h1', Pi.add_apply, h2', h3', h4']; push_cast; rfl
    have m1 := hmem_Dg basisP1 q hq
    have m2 := hmem_Dg basisP2 q hq
    have m3 := hmem_Dg basisP3 q hq
    have m4 := hmem_Dg basisP4 q hq
    have m5 := hmem_Dg basisP5 q hq
    have m1' : MemLp (fun x => ((coordP1 v * Dg q.1 q.2 x basisP1 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m1.const_mul (coordP1 v : ℂ)).ae_eq (ae_of_all _ fun _ => by simp)
    have m2' : MemLp (fun x => ((coordP2 v * Dg q.1 q.2 x basisP2 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m2.const_mul (coordP2 v : ℂ)).ae_eq (ae_of_all _ fun _ => by simp)
    have m3' : MemLp (fun x => ((coordP3 v * Dg q.1 q.2 x basisP3 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m3.const_mul (coordP3 v : ℂ)).ae_eq (ae_of_all _ fun _ => by simp)
    have m4' : MemLp (fun x => ((coordP4 v * Dg q.1 q.2 x basisP4 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m4.const_mul (coordP4 v : ℂ)).ae_eq (ae_of_all _ fun _ => by simp)
    have m5' : MemLp (fun x => ((coordP5 v * Dg q.1 q.2 x basisP5 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m5.const_mul (coordP5 v : ℂ)).ae_eq (ae_of_all _ fun _ => by simp)
    have m12 : MemLp (fun x => ((coordP1 v * Dg q.1 q.2 x basisP1 + coordP2 v * Dg q.1 q.2 x basisP2 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m1'.add m2').ae_eq (ae_of_all _ fun _ => by simp)
    have m123 : MemLp (fun x => ((coordP1 v * Dg q.1 q.2 x basisP1 + coordP2 v * Dg q.1 q.2 x basisP2 +
        coordP3 v * Dg q.1 q.2 x basisP3 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m12.add m3').ae_eq (ae_of_all _ fun _ => by simp)
    have m1234 : MemLp (fun x => ((coordP1 v * Dg q.1 q.2 x basisP1 + coordP2 v * Dg q.1 q.2 x basisP2 +
        coordP3 v * Dg q.1 q.2 x basisP3 + coordP4 v * Dg q.1 q.2 x basisP4 : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (m123.add m4').ae_eq (ae_of_all _ fun _ => by simp)
    dsimp only [DG]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply]
    rw [hsm _ _ m1, hsm _ _ m2, hsm _ _ m3, hsm _ _ m4, hsm _ _ m5,
      hadd m1' m2', hadd m12 m3', hadd m123 m4', hadd m1234 m5']
    congr 1; funext x; congr 1
    conv_rhs => rw [chartP_decomp v]
    simp only [map_add, map_smul, smul_eq_mul]
  -- Continuity helper for any `f : ParamTheta → ChartP → ℝ → ℝ` with compact support `x ≤ X₀`
  have hcont_of_cpt : ∀ {f : ParamTheta → ChartP → ℝ → ℝ},
      ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => f r.1.1 r.1.2 r.2) (Wp ×ˢ Ici 0) →
      (∀ q ∈ Wp, ∀ x > X₀, f q.1 q.2 x = 0) →
      ContinuousOn (fun q : ParamTheta × ChartP => R10.toLpOU a₀ (fun x => (f q.1 q.2 x : ℂ))) Wp := by
    intro f hfc hfs q₀ hq₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hW q₀ hq₀.1
    let r := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hK_sub : closedBall q₀ r ∩ {q : ParamTheta × ChartP | 0 ≤ chartTauOf q.2} ⊆ Wp := fun q hq =>
      ⟨hball (lt_of_le_of_lt (mem_closedBall.mp hq.1) (by dsimp only [r]; linarith)), hq.2⟩
    have hK_cpt : IsCompact (closedBall q₀ r ∩ {q : ParamTheta × ChartP | 0 ≤ chartTauOf q.2}) := by
      have : CompactSpace ParamTheta :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin 4 → ℝ) 1)
      have hcb_cpt : IsCompact (closedBall q₀ r) := by
        have h1 : IsCompact (closedBall q₀.1 r ×ˢ closedBall q₀.2 r) :=
          (CompactSpace.isCompact_univ.of_isClosed_subset isClosed_closedBall (subset_univ _)).prod
            (isCompact_closedBall q₀.2 r)
        have heq : closedBall q₀ r = closedBall q₀.1 r ×ˢ closedBall q₀.2 r := by
          ext q; simp [mem_closedBall, Prod.dist_eq, max_le_iff]
        rw [heq]; exact h1
      exact hcb_cpt.inter_right (isClosed_le continuous_const
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))))
    have hK_prod : IsCompact ((closedBall q₀ r ∩ {q : ParamTheta × ChartP | 0 ≤ chartTauOf q.2}) ×ˢ Icc 0 X₀) :=
      hK_cpt.prod isCompact_Icc
    have huc := hK_prod.uniformContinuousOn_of_continuous
      (hfc.mono (prod_mono hK_sub fun _ hx => hx.1))
    rw [Metric.uniformContinuousOn_iff] at huc
    let η := ε / (M₀ + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hδ_uc⟩ := huc η hη
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨min r δ, lt_min hr hδ, fun q ⟨hq_ball, hq_Wp⟩ => ?_⟩
    have hq_K : q ∈ closedBall q₀ r ∩ {q' : ParamTheta × ChartP | 0 ≤ chartTauOf q'.2} :=
      ⟨le_of_lt (lt_of_lt_of_le (mem_ball.mp hq_ball) (min_le_left _ _)), hq_Wp.2⟩
    have hq0_K : q₀ ∈ closedBall q₀ r ∩ {q' : ParamTheta × ChartP | 0 ≤ chartTauOf q'.2} :=
      ⟨mem_closedBall_self hr.le, hq₀.2⟩
    have hmf := hmem_slice hfc hfs q hq_Wp
    have hmf0 := hmem_slice hfc hfs q₀ hq₀
    have hdiff_eq : R10.toLpOU a₀ (fun x => (f q.1 q.2 x : ℂ)) - R10.toLpOU a₀ (fun x => (f q₀.1 q₀.2 x : ℂ)) =
        R10.toLpOU a₀ (fun x => ((f q.1 q.2 x - f q₀.1 q₀.2 x : ℝ) : ℂ)) := by
      have hm : MemLp (fun x => ((f q.1 q.2 x - f q₀.1 q₀.2 x : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
        (hmf.sub hmf0).ae_eq (ae_of_all _ fun _ => by simp)
      rw [R10.toLpOU_eq_of_memLp hmf, R10.toLpOU_eq_of_memLp hmf0, R10.toLpOU_eq_of_memLp hm]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hmf.toLp _) (hmf0.toLp _), hmf.coeFn_toLp, hmf0.coeFn_toLp, hm.coeFn_toLp]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]; push_cast; rfl
    change dist (R10.toLpOU a₀ (fun x => (f q.1 q.2 x : ℂ))) (R10.toLpOU a₀ (fun x => (f q₀.1 q₀.2 x : ℂ))) < ε
    rw [dist_eq_norm, hdiff_eq]
    have hpt_bd : ∀ x, 0 < x → |f q.1 q.2 x - f q₀.1 q₀.2 x| ≤ η := fun x hx => by
      rcases le_or_gt x X₀ with hle | hgt
      · have hdist : dist (q, x) (q₀, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le (mem_ball.mp hq_ball) (min_le_right _ _)
        exact (hδ_uc (q, x) ⟨hq_K, hx.le, hle⟩ (q₀, x) ⟨hq0_K, hx.le, hle⟩ hdist).le
      · rw [hfs q hq_Wp x hgt, hfs q₀ hq₀ x hgt, sub_self, abs_zero]; exact hη.le
    calc ‖R10.toLpOU a₀ (fun x => ((f q.1 q.2 x - f q₀.1 q₀.2 x : ℝ) : ℂ))‖
        ≤ η * M₀ := hM₀' η _ hη.le hpt_bd
      _ < η * (M₀ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ ε (by linarith)
  -- (2) Continuity of `G` and `DG` on `Wp`
  have hG_cont : ContinuousOn (fun q : ParamTheta × ChartP => G q.1 q.2) Wp :=
    hcont_of_cpt hg_c fun q hq x hx => (hsupp q hq.1 hq.2 x hx).1
  have hDG_cont : ContinuousOn (fun q : ParamTheta × ChartP => DG q.1 q.2) Wp := by
    have hcomp_k : ∀ (v : ChartP),
        ContinuousOn (fun q : ParamTheta × ChartP => R10.toLpOU a₀ (fun x => (Dg q.1 q.2 x v : ℂ))) Wp :=
      fun v => hcont_of_cpt (f := fun θ p x => Dg θ p x v)
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hDg_c)
        (fun q hq x hx => by rw [(hsupp q hq.1 hq.2 x hx).2]; rfl)
    have hsmR_cont : ∀ (pr : ChartP →L[ℝ] ℝ), Continuous (fun u : HSpace a₀ => pr.smulRight u) := fun pr => by
      rw [Metric.continuous_iff]
      intro u ε hε
      refine ⟨ε / (‖pr‖ + 1), div_pos hε (by positivity), fun w hw => ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hsub : pr.smulRight w - pr.smulRight u = pr.smulRight (w - u) := by
        apply ContinuousLinearMap.ext; intro v; simp [smul_sub]
      rw [hsub]
      have hbd : ‖pr.smulRight (w - u)‖ ≤ ‖pr‖ * ‖w - u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
          calc |pr v| * ‖w - u‖ ≤ (‖pr‖ * ‖v‖) * ‖w - u‖ :=
                mul_le_mul_of_nonneg_right (pr.le_opNorm v) (norm_nonneg _)
            _ = ‖pr‖ * ‖w - u‖ * ‖v‖ := by ring
      calc ‖pr.smulRight (w - u)‖ ≤ ‖pr‖ * ‖w - u‖ := hbd
        _ ≤ (‖pr‖ + 1) * ‖w - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖pr‖ + 1) * (ε / (‖pr‖ + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hsmR : ∀ (pr : ChartP →L[ℝ] ℝ) (v : ChartP),
        ContinuousOn (fun q : ParamTheta × ChartP =>
          pr.smulRight (R10.toLpOU a₀ (fun x => (Dg q.1 q.2 x v : ℂ)))) Wp := fun pr v =>
      (hsmR_cont pr).comp_continuousOn (hcomp_k v)
    exact ((((hsmR coordP1 basisP1).add (hsmR coordP2 basisP2)).add (hsmR coordP3 basisP3)).add
      (hsmR coordP4 basisP4)).add (hsmR coordP5 basisP5)
  -- (1) `HasFDerivWithinAt (G θ) (DG θ p) chartHalfSpace p` via Heine-Cantor + MVT!
  refine ⟨fun ⟨θ, p⟩ hq => ?_, hG_cont, hDG_cont, hmem_g⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hW (θ, p) hq.1
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hsub_K : ∀ p' ∈ closedBall p r ∩ chartHalfSpace, (θ, p') ∈ Wp := fun p' hp' => by
    refine ⟨hball ?_, hp'.2⟩
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_le_of_lt (mem_closedBall.mp hp'.1) (by dsimp only [r]; linarith)
  have hK_cpt : IsCompact ((closedBall p r ∩ chartHalfSpace) ×ˢ Icc 0 X₀) :=
    ((isCompact_closedBall p r).inter_right
      (isClosed_le continuous_const (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))).prod
      isCompact_Icc
  have hDg_θ_cont : ContinuousOn (fun z : ChartP × ℝ => Dg θ z.1 z.2)
      ((closedBall p r ∩ chartHalfSpace) ×ˢ Icc 0 X₀) :=
    hDg_c.comp (f := fun z : ChartP × ℝ => ((θ, z.1), z.2))
      (((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn)
      (fun z hz => ⟨hsub_K z.1 hz.1, hz.2.1⟩)
  have huc := hK_cpt.uniformContinuousOn_of_continuous hDg_θ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  let η := ε / (M₀ + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_uc⟩ := huc η hη
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min r δ, lt_min hr hδ, fun p' ⟨hp'_ball, hp'_S⟩ => ?_⟩
  have hp'_K : p' ∈ closedBall p r ∩ chartHalfSpace :=
    ⟨le_of_lt (lt_of_lt_of_le (mem_ball.mp hp'_ball) (min_le_left _ _)), hp'_S⟩
  have hp_K : p ∈ closedBall p r ∩ chartHalfSpace := ⟨mem_closedBall_self hr.le, hq.2⟩
  have hrem_eq : G θ p' - G θ p - DG θ p (p' - p) =
      R10.toLpOU a₀ (fun x => ((g θ p' x - g θ p x - Dg θ p x (p' - p) : ℝ) : ℂ)) := by
    rw [hDG_apply (θ, p) hq (p' - p)]
    have m1 := hmem_g (θ, p') (hsub_K p' hp'_K)
    have m2 := hmem_g (θ, p) hq
    have m3 := hmem_Dg (p' - p) (θ, p) hq
    have m123 : MemLp (fun x => ((g θ p' x - g θ p x - Dg θ p x (p' - p) : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      ((m1.sub m2).sub m3).ae_eq (ae_of_all _ fun _ => by simp)
    dsimp only [G]
    rw [R10.toLpOU_eq_of_memLp m1, R10.toLpOU_eq_of_memLp m2, R10.toLpOU_eq_of_memLp m3,
      R10.toLpOU_eq_of_memLp m123]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (m1.toLp _ - m2.toLp _) (m3.toLp _),
      Lp.coeFn_sub (m1.toLp _) (m2.toLp _), m1.coeFn_toLp, m2.coeFn_toLp, m3.coeFn_toLp,
      m123.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6]; push_cast; rfl
  change ‖G θ p' - G θ p - DG θ p (p' - p)‖ ≤ ε * ‖p' - p‖
  rw [hrem_eq]
  have hpt_mvt : ∀ x, 0 < x → |g θ p' x - g θ p x - Dg θ p x (p' - p)| ≤ η * ‖p' - p‖ := by
    intro x hx
    rcases le_or_gt x X₀ with hle | hgt
    · let seg : ℝ → ChartP := fun t => p + t • (p' - p)
      let φ : ℝ → ℝ := fun t => g θ (seg t) x - t * Dg θ p x (p' - p)
      have hseg_K : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ closedBall p r ∩ chartHalfSpace := fun t ht => by
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm]
          have : seg t - p = t • (p' - p) := by dsimp only [seg]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          calc t * ‖p' - p‖ ≤ 1 * ‖p' - p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ = dist p' p := by rw [one_mul, dist_eq_norm]
            _ ≤ r := le_of_lt (lt_of_lt_of_le (mem_ball.mp hp'_ball) (min_le_left _ _))
        · change 0 ≤ p.1.2.2.2 + t * (p'.1.2.2.2 - p.1.2.2.2)
          have h1 : p.1.2.2.2 + t * (p'.1.2.2.2 - p.1.2.2.2) = (1 - t) * p.1.2.2.2 + t * p'.1.2.2.2 := by ring
          rw [h1]
          exact add_nonneg (mul_nonneg (by linarith [ht.2]) hq.2) (mul_nonneg ht.1 hp'_S)
      have hφ_der : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt φ ((Dg θ (seg t) x - Dg θ p x) (p' - p)) (Icc 0 1) t := by
        intro t ht
        have hseg_d : HasDerivAt seg (p' - p) t :=
          (((hasDerivAt_id t).smul_const (p' - p)).const_add p).congr_deriv (one_smul ℝ (p' - p))
        have hcomp := (hder (θ, seg t) (hsub_K _ (hseg_K t ht)).1 (hseg_K t ht).2 x hx.le).comp_hasDerivWithinAt
          t hseg_d.hasDerivWithinAt (fun s hs => (hseg_K s hs).2)
        have hlin : HasDerivWithinAt (fun s => s * Dg θ p x (p' - p)) (Dg θ p x (p' - p)) (Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (Dg θ p x (p' - p))).hasDerivWithinAt
        exact (hcomp.sub hlin).congr_deriv (by simp)
      have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖(Dg θ (seg t) x - Dg θ p x) (p' - p)‖ ≤ η * ‖p' - p‖ := by
        intro t ht
        have hdist : dist (seg t, x) (p, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have : seg t - p = t • (p' - p) := by dsimp only [seg]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          calc t * ‖p' - p‖ ≤ 1 * ‖p' - p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ = dist p' p := by rw [one_mul, dist_eq_norm]
            _ < δ := lt_of_lt_of_le (mem_ball.mp hp'_ball) (min_le_right _ _)
        have hnorm_D : ‖Dg θ (seg t) x - Dg θ p x‖ ≤ η := by
          rw [← dist_eq_norm]
          exact (hδ_uc (seg t, x) ⟨hseg_K t ht, hx.le, hle⟩ (p, x) ⟨hp_K, hx.le, hle⟩ hdist).le
        exact ((Dg θ (seg t) x - Dg θ p x).le_opNorm (p' - p)).trans
          (mul_le_mul_of_nonneg_right hnorm_D (norm_nonneg _))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_der hφ_bd
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hφ1 : φ 1 = g θ p' x - Dg θ p x (p' - p) := by simp [φ, seg]
      have hφ0 : φ 0 = g θ p x := by simp [φ, seg]
      rw [hφ1, hφ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
      convert hmvt using 2; ring
    · rw [(hsupp (θ, p') (hsub_K p' hp'_K).1 hp'_S x hgt).1, (hsupp (θ, p) hq.1 hq.2 x hgt).1,
        (hsupp (θ, p) hq.1 hq.2 x hgt).2]
      simp only [zero_apply, sub_zero, abs_zero]
      exact mul_nonneg hη.le (norm_nonneg _)
  calc ‖R10.toLpOU a₀ (fun x => ((g θ p' x - g θ p x - Dg θ p x (p' - p) : ℝ) : ℂ))‖
      ≤ (η * ‖p' - p‖) * M₀ := hM₀' (η * ‖p' - p‖) _ (mul_nonneg hη.le (norm_nonneg _)) hpt_mvt
    _ = (η * M₀) * ‖p' - p‖ := by ring
    _ ≤ ε * ‖p' - p‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : η * M₀ ≤ η * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
        rwa [div_mul_cancel₀ ε (by linarith)] at this

/-! ### 3. Physical Flow & Chart Scalar Fréchet Derivatives on `Ω₀⁺` -/

/-- For any `IsFullPhysicalSol`, `Function.uncurry F` (and `T`) has `HasFDerivWithinAt` on
`dom = {r | 0 ≤ r.1 ∧ r.1 < τmax}` equal to `(dτ, dX) ↦ dTimeOn F τ X * dτ + dSpace F τ X * dX`. -/
private lemma fullPhysSol_hasFDerivWithinAt {F : ℝ → ℝ → ℝ} {τmax : EReal}
    (hC : ContDiffOn ℝ ∞ (Function.uncurry F) {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax})
    {τ X : ℝ} (hτ0 : 0 ≤ τ) (hτlt : (τ : EReal) < τmax) :
    HasFDerivWithinAt (Function.uncurry F)
      (dTimeOn F τ X • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dSpace F τ X • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax} (τ, X) := by
  let dom : Set (ℝ × ℝ) := {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax}
  have hmem : (τ, X) ∈ dom := ⟨hτ0, hτlt⟩
  have hd := (hC.differentiableOn (by simp) (τ, X) hmem).hasFDerivWithinAt
  set L := fderivWithin ℝ (Function.uncurry F) dom (τ, X)
  have hL10 : L (1, 0) = dTimeOn F τ X := by
    have hopen : IsOpen {t : ℝ | (t : EReal) < τmax} :=
      isOpen_Iio.preimage continuous_coe_real_ereal
    have hnhds : {t : ℝ | (t : EReal) < τmax} ∈ 𝓝 τ := hopen.mem_nhds hτlt
    have hline : HasDerivWithinAt (fun t : ℝ => (t, X)) (1, 0) (Ici 0 ∩ {t | (t : EReal) < τmax}) τ :=
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ X)).hasDerivWithinAt
    have hcomp := hd.comp_hasDerivWithinAt τ hline (fun t ht => show (t, X) ∈ dom from ⟨ht.1, ht.2⟩)
    have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ∩ {t | (t : EReal) < τmax}) τ :=
      (uniqueDiffOn_Ici 0 τ hτ0).inter hnhds
    have heq := hcomp.derivWithin huniq
    rw [derivWithin_inter hnhds] at heq
    exact heq.symm
  have hL01 : L (0, 1) = dSpace F τ X := by
    have hline : HasDerivAt (fun y : ℝ => (τ, y)) (0, 1) X :=
      (hasDerivAt_const X τ).prodMk (hasDerivAt_id X)
    have hcomp := hd.comp_hasDerivWithinAt X (hline.hasDerivWithinAt (s := univ))
      (fun y _ => show (τ, y) ∈ dom from ⟨hτ0, hτlt⟩)
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.deriv.symm
  have hLeq : L = dTimeOn F τ X • ContinuousLinearMap.fst ℝ ℝ ℝ +
      dSpace F τ X • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    have hv : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hL10, hL01]
    simp [smul_eq_mul, mul_comm]
  rwa [← hLeq]

/-- `Ω₀` is open in `ParamTheta × ChartP` and invariant under `proj0CLM` and `flipTauCLM`. -/
private lemma omega0_open_symm {ν : ℝ} {ρ : ℕ} {βch K₀ : ℝ}
    {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (hflow : IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T) :
    let Ω₀ : Set (ParamTheta × ChartP) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    IsOpen Ω₀ ∧ (∀ q ∈ Ω₀, (q.1, proj0CLM q.2) ∈ Ω₀) ∧ (∀ q ∈ Ω₀, (q.1, flipTauCLM q.2) ∈ Ω₀) := by
  intro Ω₀
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
  · have hopen_tau : IsOpen {q : ParamTheta × ChartP | ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1} := by
      rw [Metric.isOpen_iff]
      intro ⟨θ₀, p₀⟩ hτ₀
      obtain ⟨δ, hδ, hstep⟩ := hflow.2.1 θ₀.1 θ₀.2 |p₀.1.2.2.2| (abs_nonneg _) hτ₀ 1 one_pos
      refine ⟨δ, hδ, fun ⟨θ, p⟩ hdist => ?_⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hdist
      have hθ_dist : ∀ i, |θ.1 i - θ₀.1 i| < δ := fun i => by
        have h1 := dist_le_pi_dist θ.1 θ₀.1 i
        rw [Real.dist_eq] at h1
        exact lt_of_le_of_lt h1 hdist.1
      have hp_dist : |p.1.2.2.2 - p₀.1.2.2.2| < δ := by
        have h1 : dist p.1.2.2.2 p₀.1.2.2.2 ≤ dist p p₀ := by
          simp only [Prod.dist_eq]; exact le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        rw [Real.dist_eq] at h1
        exact lt_of_le_of_lt h1 hdist.2
      have habs_dist : abs (|p.1.2.2.2| - |p₀.1.2.2.2|) < δ :=
        lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hp_dist
      exact (hstep θ.1 θ.2 hθ_dist |p.1.2.2.2| (abs_nonneg _) habs_dist).1
    have hc1 : Continuous (fun q : ParamTheta × ChartP => q.2.1.1) := continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hc2 : Continuous (fun q : ParamTheta × ChartP => q.2.1.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hc5 : Continuous (fun q : ParamTheta × ChartP => q.2.2) := continuous_snd.comp continuous_snd
    dsimp only [Ω₀]
    exact (isOpen_lt (continuous_const (y := βch)) hc1).inter
      ((isOpen_lt (continuous_const (y := K₀ / 4)) hc2).inter
        ((isOpen_lt hc2 (continuous_const (y := 2 * K₀))).inter
          ((isOpen_lt (continuous_const (y := (-1 / 4 : ℝ))) hc5).inter
            ((isOpen_lt hc5 (continuous_const (y := (1 / 4 : ℝ)))).inter hopen_tau))))
  · refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, ?_⟩
    show ((|(0 : ℝ)| : ℝ) : EReal) < τmax q.1.1
    rw [abs_zero]
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (abs_nonneg q.2.1.2.2.2)) hq.2.2.2.2.2
  · refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, ?_⟩
    show ((|-q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1
    rw [abs_neg]; exact hq.2.2.2.2.2

/-- Local `C¹` of chart scalars `q, Θ, Wh, lam, b` on `U_sc = {p : ChartP | 1 < β ∧ 0 < K}`. -/
private lemma chart_scalars_C1_P {ρ : ℕ} (hρ : 2 ≤ ρ) :
    let U : Set ChartP := {p | 1 < p.1.1 ∧ 0 < p.1.2.1}
    ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).q) U ∧
    ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).Theta ρ) U ∧
    ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).Wh) U ∧
    ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).lam ρ) U ∧
    ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).b) U := by
  intro U
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by
    have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith
  have hcβ : ContDiffOn ℝ 1 (fun p : ChartP => p.1.1) U := (contDiff_fst.comp contDiff_fst).contDiffOn
  have hcK : ContDiffOn ℝ 1 (fun p : ChartP => p.1.2.1) U :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hch : ContDiffOn ℝ 1 (fun p : ChartP => p.2) U := contDiff_snd.contDiffOn
  have hq : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).q) U :=
    hcβ.div hcK fun p hp => hp.2.ne'
  have hdiv : ContDiffOn ℝ 1 (fun p : ChartP => p.1.1 / ((ρ : ℝ) * p.1.2.1)) U :=
    hcβ.div (contDiffOn_const.mul hcK) fun p hp => (mul_pos hρ0 hp.2).ne'
  have hdiv_ne : ∀ p ∈ U, p.1.1 / ((ρ : ℝ) * p.1.2.1) ≠ 0 := fun p hp =>
    (div_pos (lt_trans zero_lt_one hp.1) (mul_pos hρ0 hp.2)).ne'
  have hΘ : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).Theta ρ) U :=
    hdiv.rpow_const_of_ne hdiv_ne
  have hB : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).B ρ) U :=
    hdiv.rpow_const_of_ne hdiv_ne
  have hlog : ContDiffOn ℝ 1 (fun p : ChartP => Real.log p.1.1) U :=
    hcβ.log fun p hp => (lt_trans zero_lt_one hp.1).ne'
  have hW : ContDiffOn ℝ 1 (fun p : ChartP => calW p.1.1) U := by
    unfold calW
    exact (contDiffOn_const.mul hlog).add
      (contDiffOn_const.mul (hlog.log fun p hp => (Real.log_pos hp.1).ne'))
  have hWh : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).Wh) U :=
    hW.add (contDiffOn_const.mul hch)
  have hlam : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).lam ρ) U :=
    (((hW.sub hB).div_const 2).add hch).exp
  have hb : ContDiffOn ℝ 1 (fun p : ChartP => (chartStOf p).b) U :=
    (((contDiffOn_const.mul hch).exp).sub contDiffOn_const).div_const 2
  exact ⟨hq, hΘ, hWh, hlam, hb⟩

/-- At any `(θ, p)` with `0 ≤ τ < τmax θ` and `β ≥ β₁`, `cutVu/v`, `augUu/v`, and `remRu/v` are
`ClassicalNeumann` (including at `τ = 0`!). -/
private lemma rem_classical_of_fullSol {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ∃ β₁ : ℝ, max βmin 1 ≤ β₁ ∧
      ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : EReal} {F T : ℝ → ℝ → ℝ},
        IsPhysCutoff R χ → IsFullPhysicalSol ν ρ F₀ T₀ τmax F T →
        ∀ (y : ChartState) (hβ : βmin ≤ y.β), β₁ < y.β → 0 ≤ y.τ → (y.τ : EReal) < τmax →
          ((∃ u₁ u₂, ClassicalNeumann (y.augUu ν ρ χ F) u₁ u₂) ∧
           (∃ v₁ v₂, ClassicalNeumann (y.augUv ν ρ χ T) v₁ v₂)) ∧
          ((∃ u₁ u₂, ClassicalNeumann (y.remRu Φ.PF ρ χ F T hβ) u₁ u₂) ∧
           (∃ v₁ v₂, ClassicalNeumann (y.remRv Φ.PF ρ χ F T hβ) v₁ v₂)) := by
  obtain ⟨β₁, h1⟩ := Exact.prof_contDiff
  obtain ⟨β₂, h2⟩ := Exact.refFa_classical
  obtain ⟨β₃, h3⟩ := Φ.isNamed.columns_classical
  refine ⟨max (max βmin 1) (max β₁ (max β₂ β₃)), le_max_left _ _, ?_⟩
  intro ρ R χ F₀ T₀ τmax F T hχ hsol y hβ hβgt hτ0 hτlt
  simp only [max_lt_iff] at hβgt
  obtain ⟨⟨_, _⟩, b1, b2, b3⟩ := hβgt
  obtain ⟨cf, cw⟩ := h1 y.β b1.le ν (hνI Φ)
  obtain ⟨⟨u₁, u₂, d1⟩, v₁, v₂, d2⟩ := h2 y.β b2.le ν (hνI Φ)
  have hl0 : 0 < y.lam ρ := Real.exp_pos _
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have cl : ContDiff ℝ 2 (fun x : ℝ => y.lam ρ * x) := contDiff_const.mul contDiff_id
  have hline : ContDiff ℝ ∞ (fun x : ℝ => (y.τ, y.lam ρ * x)) :=
    contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  have cF_inf : ContDiff ℝ ∞ (fun x : ℝ => F y.τ (y.lam ρ * x)) := by
    rw [← contDiffOn_univ]
    exact hsol.2.2.2.1.comp hline.contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
  have cT_inf : ContDiff ℝ ∞ (fun x : ℝ => T y.τ (y.lam ρ * x)) := by
    rw [← contDiffOn_univ]
    exact hsol.2.2.2.2.1.comp hline.contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
  have cF : ContDiff ℝ 2 (fun x : ℝ => F y.τ (y.lam ρ * x)) := by
    exact_mod_cast contDiff_infty.mp cF_inf 2
  have cT : ContDiff ℝ 2 (fun x : ℝ => T y.τ (y.lam ρ * x)) := by
    exact_mod_cast contDiff_infty.mp cT_inf 2
  have ef : ∀ x, Dyn.profF ν y.β (-x) = Dyn.profF ν y.β x := fun x => by unfold Dyn.profF; rw [abs_neg]
  have ew : ∀ x, Dyn.profW ν y.β (-x) = Dyn.profW ν y.β x := fun x => by unfold Dyn.profW; rw [abs_neg]
  have heven := hsol.2.2.2.2.2.2.2.2.1 y.τ hτ0 hτlt
  have hfar : ∀ x, 2 * |R| / y.lam ρ < x → χ (y.lam ρ * x) = 0 := by
    intro x hx; rw [div_lt_iff₀ hl0] at hx; exact (cutoff_far hχ (by linarith)).1
  have c1 : ClassicalNeumann (y.cutVu ν ρ χ F) (deriv (y.cutVu ν ρ χ F)) (deriv (deriv (y.cutVu ν ρ χ F))) := by
    refine Exact.classicalNeumann_of_even (X₀ := 2 * |R| / y.lam ρ)
      ((cχ.comp cl).mul ((contDiff_const.mul cF).sub cf)) (fun x => ?_) fun x hx => ?_
    · show χ (y.lam ρ * -x) * (y.q * ν * F y.τ (y.lam ρ * -x) - Dyn.profF ν y.β (-x)) =
        χ (y.lam ρ * x) * (y.q * ν * F y.τ (y.lam ρ * x) - Dyn.profF ν y.β x)
      rw [mul_neg, hχ.2.1, (heven (y.lam ρ * x)).1, ef]
    · show χ (y.lam ρ * x) * _ = 0; rw [hfar x hx, zero_mul]
  have c2 : ClassicalNeumann (y.cutVv ν ρ χ T) (deriv (y.cutVv ν ρ χ T)) (deriv (deriv (y.cutVv ν ρ χ T))) := by
    refine Exact.classicalNeumann_of_even (X₀ := 2 * |R| / y.lam ρ)
      ((cχ.comp cl).mul (((contDiff_const.mul (cT.sub contDiff_const)).sub cw).add contDiff_const))
      (fun x => ?_) fun x hx => ?_
    · show χ (y.lam ρ * -x) * (y.q * (T y.τ (y.lam ρ * -x) - y.Theta ρ) - Dyn.profW ν y.β (-x) + y.Wh) =
        χ (y.lam ρ * x) * (y.q * (T y.τ (y.lam ρ * x) - y.Theta ρ) - Dyn.profW ν y.β x + y.Wh)
      rw [mul_neg, hχ.2.1, (heven (y.lam ρ * x)).2.1, ew]
    · show χ (y.lam ρ * x) * _ = 0; rw [hfar x hx, zero_mul]
  have haugU := ClassicalNeumann.add_mul c1 d1 y.b
  have haugV := ClassicalNeumann.add_mul c2 d2 y.b
  obtain ⟨cwu, cwv⟩ := h3 y.β hβ b3.le .weak
  obtain ⟨cau, cav⟩ := h3 y.β hβ b3.le .amp
  let qw := y.modeQ Φ.PF ρ χ F T hβ .weak
  let qa := y.modeQ Φ.PF ρ χ F T hβ .amp
  have hremU : ClassicalNeumann (y.remRu Φ.PF ρ χ F T hβ) _ _ :=
    Exact.ClassicalNeumann.congr
      (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul haugU cwu (-qw)) cau (-qa)) fun x _ => by
        unfold ChartState.remRu ChartState.augUu; dsimp only [qw, qa]; ring
  have hremV : ClassicalNeumann (y.remRv Φ.PF ρ χ F T hβ) _ _ :=
    Exact.ClassicalNeumann.congr
      (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul haugV cwv (-qw)) cav (-qa)) fun x _ => by
        unfold ChartState.remRv ChartState.augUv; dsimp only [qw, qa]; ring
  exact ⟨⟨⟨_, _, haugU⟩, _, _, haugV⟩, ⟨_, _, hremU⟩, _, _, hremV⟩

/-! ### 4. Headline M7.1: `C¹` and Joint Continuity of `sigmaExt`, `pinExt`, `modeQExt`, `remPsiExt` -/

/-- Helper: local `HasFDerivWithinAt` + joint continuity of `(g, Dg)` on `Ω₀⁺` implies global
`HasFDerivWithinAt` + joint continuity of `(g, fderivWithin ℝ (g ·) chartHalfSpace)` on `Ω₀⁺`. -/
private lemma global_fderivWithin_of_local {Ω₀ : Set (ParamTheta × ChartP)}
    {g : ParamTheta → ChartP → ℝ}
    (hloc : ∀ q₀ ∈ Ω₀, 0 ≤ chartTauOf q₀.2 →
      ∃ W : Set (ParamTheta × ChartP), IsOpen W ∧ q₀ ∈ W ∧ W ⊆ Ω₀ ∧
        ∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          ContinuousOn (fun q : ParamTheta × ChartP => g q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ContinuousOn (fun q : ParamTheta × ChartP => Dg q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ∀ q ∈ W, 0 ≤ chartTauOf q.2 → HasFDerivWithinAt (g q.1) (Dg q.1 q.2) chartHalfSpace q.2) :
    let Ω₀p : Set (ParamTheta × ChartP) := {q ∈ Ω₀ | 0 ≤ chartTauOf q.2}
    ContinuousOn (fun q : ParamTheta × ChartP => g q.1 q.2) Ω₀p ∧
    ContinuousOn (fun q : ParamTheta × ChartP => fderivWithin ℝ (g q.1) chartHalfSpace q.2) Ω₀p ∧
    (∀ q ∈ Ω₀p, HasFDerivWithinAt (g q.1) (fderivWithin ℝ (g q.1) chartHalfSpace q.2) chartHalfSpace q.2) := by
  intro Ω₀p
  have hhas : ∀ q ∈ Ω₀p, HasFDerivWithinAt (g q.1) (fderivWithin ℝ (g q.1) chartHalfSpace q.2) chartHalfSpace q.2 := by
    intro q hq
    obtain ⟨W, _, hqW, _, Dg, _, _, hd⟩ := hloc q hq.1 hq.2
    have h1 := hd q hqW hq.2
    rwa [h1.fderivWithin (uniqueDiffOn_chartHalfSpace q.2 hq.2)]
  refine ⟨fun q₀ hq₀ => ?_, fun q₀ hq₀ => ?_, hhas⟩
  · obtain ⟨W, hWo, hqW, _, _, hgc, _, _⟩ := hloc q₀ hq₀.1 hq₀.2
    have hmem : {q ∈ W | 0 ≤ chartTauOf q.2} ∈ 𝓝[Ω₀p] q₀ :=
      mem_nhdsWithin.mpr ⟨W, hWo, hqW, fun q ⟨h1, h2⟩ => ⟨h1, h2.2⟩⟩
    exact (hgc q₀ ⟨hqW, hq₀.2⟩).mono_of_mem_nhdsWithin hmem
  · obtain ⟨W, hWo, hqW, _, Dg, _, hDgc, hd⟩ := hloc q₀ hq₀.1 hq₀.2
    have hmem : {q ∈ W | 0 ≤ chartTauOf q.2} ∈ 𝓝[Ω₀p] q₀ :=
      mem_nhdsWithin.mpr ⟨W, hWo, hqW, fun q ⟨h1, h2⟩ => ⟨h1, h2.2⟩⟩
    have hcongr : ContinuousOn (fun q : ParamTheta × ChartP => fderivWithin ℝ (g q.1) chartHalfSpace q.2)
        {q ∈ W | 0 ≤ chartTauOf q.2} :=
      hDgc.congr fun q hq => (hd q hq.1 hq.2).fderivWithin (uniqueDiffOn_chartHalfSpace q.2 hq.2)
    exact (hcongr q₀ ⟨hqW, hq₀.2⟩).mono_of_mem_nhdsWithin hmem

/-- Specification of M7.1 (`Need.ChartInputs` 2a + modal projections `modeQExt i`, `remPsiExt j`). -/
def ChartFieldsC1Prop {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ βM : ℝ, max βmin 1 ≤ βM ∧
    ∀ {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {βch K₀ : ℝ}
      {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal}
      {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
      2 ≤ ρ → IsPhysCutoff R χ → βM < βch → 0 < K₀ →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
      let Ω₀ : Set (ParamTheta × ChartP) :=
        {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
             (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
      let sigmaRaw : ParamTheta → ChartP → ℝ := fun θ p =>
        if hβ : βmin ≤ p.1.1 then
          (PF.five p.1.1 hβ).sigmaFn
            ((chartStOf p).augUu ν ρ χ (F θ.1)) ((chartStOf p).augUv ν ρ χ (T θ.1))
        else 0
      let pinRawF : ParamTheta → ChartP → ℝ := fun θ p =>
        if hβ : βmin ≤ p.1.1 then
          pinFnAt wPin ν p.1.1
            ((chartStOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
            ((chartStOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
        else 0
      let modeQRaw : ModeIdx → ParamTheta → ChartP → ℝ := fun i θ p =>
        if hβ : βmin ≤ p.1.1 then
          (chartStOf p).modeQ PF ρ χ (F θ.1) (T θ.1) hβ i
        else 0
      let remPsiRaw : ModeIdx → ParamTheta → ChartP → ℝ := fun j θ p =>
        if hβ : βmin ≤ p.1.1 then
          (PF.five p.1.1 hβ).psiFn j
            ((chartStOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
            ((chartStOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
        else 0
      let sigmaExt := chartReflOf sigmaRaw
      let pinExt := chartReflOf pinRawF
      ContinuousOn (fun q : ParamTheta × ChartP => sigmaExt q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ (sigmaExt q.1) q.2) Ω₀ ∧
      (∀ θ : ParamTheta, ContDiffOn ℝ 1 (sigmaExt θ) {p | (θ, p) ∈ Ω₀}) ∧
      ContinuousOn (fun q : ParamTheta × ChartP => pinExt q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ (pinExt q.1) q.2) Ω₀ ∧
      (∀ θ : ParamTheta, ContDiffOn ℝ 1 (pinExt θ) {p | (θ, p) ∈ Ω₀}) ∧
      (∀ i : ModeIdx,
        let fExt := chartReflOf (modeQRaw i)
        ContinuousOn (fun q : ParamTheta × ChartP => fExt q.1 q.2) Ω₀ ∧
        ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ (fExt q.1) q.2) Ω₀ ∧
        ∀ θ : ParamTheta, ContDiffOn ℝ 1 (fExt θ) {p | (θ, p) ∈ Ω₀}) ∧
      (∀ j : ModeIdx,
        let fExt := chartReflOf (remPsiRaw j)
        ContinuousOn (fun q : ParamTheta × ChartP => fExt q.1 q.2) Ω₀ ∧
        ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ (fExt q.1) q.2) Ω₀ ∧
        ∀ θ : ParamTheta, ContDiffOn ℝ 1 (fExt θ) {p | (θ, p) ∈ Ω₀})

/-- Helper predicate for 5D `JC1`-like `(g, Dg)` on `Wp ×ˢ Ici 0`. -/
private def IsJ5 (Wp : Set (ParamTheta × ChartP))
    (g : ParamTheta → ChartP → ℝ → ℝ) (Dg : ParamTheta → ChartP → ℝ → (ChartP →L[ℝ] ℝ)) : Prop :=
  ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => g r.1.1 r.1.2 r.2) (Wp ×ˢ Ici 0) ∧
  ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => Dg r.1.1 r.1.2 r.2) (Wp ×ˢ Ici 0) ∧
  ∀ q ∈ Wp, ∀ x ≥ 0, HasFDerivWithinAt (fun p' => g q.1 p' x) (Dg q.1 q.2 x) chartHalfSpace q.2

/-- Helper predicate for 5D `C¹` on the half-space `Wp` into an `ℝ`-normed space `F`. -/
private def IsC1H (Wp : Set (ParamTheta × ChartP)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ParamTheta → ChartP → F) (Df : ParamTheta → ChartP → (ChartP →L[ℝ] F)) : Prop :=
  ContinuousOn (fun q : ParamTheta × ChartP => f q.1 q.2) Wp ∧
  ContinuousOn (fun q : ParamTheta × ChartP => Df q.1 q.2) Wp ∧
  ∀ q ∈ Wp, HasFDerivWithinAt (f q.1) (Df q.1 q.2) chartHalfSpace q.2

private lemma toLpOU_of_IsJ5 {a₀ : ℝ} (ha₀ : 0 < a₀) {W : Set (ParamTheta × ChartP)} (hW : IsOpen W)
    {X₀ : ℝ} (hX₀ : 0 ≤ X₀) {g : ParamTheta → ChartP → ℝ → ℝ}
    {Dg : ParamTheta → ChartP → ℝ → (ChartP →L[ℝ] ℝ)}
    (hj : IsJ5 {q ∈ W | 0 ≤ chartTauOf q.2} g Dg)
    (hsupp : ∀ q ∈ W, 0 ≤ chartTauOf q.2 → ∀ x > X₀, g q.1 q.2 x = 0 ∧ Dg q.1 q.2 x = 0) :
    (∃ DG : ParamTheta → ChartP → (ChartP →L[ℝ] HSpace a₀),
      IsC1H {q ∈ W | 0 ≤ chartTauOf q.2} (fun θ p => R10.toLpOU a₀ (fun x => (g θ p x : ℂ))) DG) ∧
    (∀ q ∈ {q ∈ W | 0 ≤ chartTauOf q.2}, MemLp (fun x => (g q.1 q.2 x : ℂ)) 2 (ouMeasure a₀)) := by
  have h := toLpOU_hasFDerivWithinAt_of_cptSupp ha₀ hW hX₀ hj.1 hj.2.1
    (fun q h1 h2 x hx => hj.2.2 q ⟨h1, h2⟩ x hx) hsupp
  let DG : ParamTheta → ChartP → (ChartP →L[ℝ] HSpace a₀) := fun θ p =>
    coordP1.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP1 : ℂ))) +
    coordP2.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP2 : ℂ))) +
    coordP3.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP3 : ℂ))) +
    coordP4.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP4 : ℂ))) +
    coordP5.smulRight (R10.toLpOU a₀ (fun x => (Dg θ p x basisP5 : ℂ)))
  exact ⟨⟨DG, h.2.1, h.2.2.1, h.1⟩, h.2.2.2⟩

set_option maxHeartbeats 2400000 in
/-- **M7.1 Core (`SmoothPack`)**: on the reflected open chart domain `Ω₀` (`βM < βch`, `0 < K₀`,
`IsParamPhysicalFlow`), ALL FOUR reflected functionals — `sigmaExt`, `pinExt`, `modeQExt i`
(`∀ i : ModeIdx`), and `remPsiExt j` (`∀ j : ModeIdx`) — are `C¹` in `p` with jointly continuous
`(f, fderiv ℝ (f ·))` on `Ω₀`, discharging ALL 6 clauses of `Need.ChartInputs` (2a)! -/
theorem chart_fields_C1_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ChartFieldsC1Prop Φ.PF := by
  obtain ⟨β₁, hf_j, -, hw_j, -⟩ := profile_joint (hνI Φ)
  obtain ⟨_, β₂, -, -, -, -, hFa_c1⟩ := scaling_column_C1 (hνI Φ)
  obtain ⟨β₃, hFa_m⟩ := Exact.refFa_memLp (hνI Φ)
  obtain ⟨β₄, hpinH⟩ := Reg.pinH_C1 (hνI Φ) Φ.PF.hwPin
  obtain ⟨β₅, hβ₅, hpinC⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₆, hβ₆, hrem_cl⟩ := rem_classical_of_fullSol Φ
  obtain ⟨β₇, hcol_cl⟩ := Φ.isNamed.columns_classical
  let βM := max (max (max βmin 1) Φ.modes.βs) (max (max β₁ β₂) (max (max β₃ β₄) (max (max β₅ β₆) β₇)))
  have hβM_ge : max βmin 1 ≤ βM := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨βM, hβM_ge, ?_⟩
  intro ρ R χ βch K₀ F₀ T₀ τmax F T hρ hχ hβch hK₀ hflow
    Ω₀ sigmaRaw pinRawF modeQRaw remPsiRaw sigmaExt pinExt
  obtain ⟨hΩ_open, hΩ_proj, hΩ_flip⟩ := omega0_open_symm (βch := βch) (K₀ := K₀) hflow
  have hβ_gt : ∀ p : ChartP, βch < p.1.1 →
      βmin ≤ p.1.1 ∧ 1 < p.1.1 ∧ Φ.modes.βs < p.1.1 ∧
      β₁ < p.1.1 ∧ β₂ < p.1.1 ∧ β₃ < p.1.1 ∧ β₄ < p.1.1 ∧ β₅ < p.1.1 ∧ β₆ < p.1.1 ∧ β₇ < p.1.1 := by
    intro p hp
    have hlt : βM < p.1.1 := hβch.trans hp
    simp only [βM, max_lt_iff] at hlt
    exact ⟨hlt.1.1.1.le, hlt.1.1.2, hlt.1.2, hlt.2.1.1, hlt.2.1.2, hlt.2.2.1.1, hlt.2.2.1.2,
      hlt.2.2.2.1.1, hlt.2.2.2.1.2, hlt.2.2.2.2⟩
  -- Core local builder around any `q₀ = (θ₀, p₀) ∈ Ω₀⁺`: build `W` open with `q₀ ∈ W ⊆ Ω₀` on which
  -- ALL four functions `modeQRaw i`, `sigmaRaw`, `remPsiRaw j`, `pinRawF` have continuous `HasFDerivWithinAt`!
  have hlocal_all : ∀ q₀ ∈ Ω₀, 0 ≤ chartTauOf q₀.2 →
      ∃ W : Set (ParamTheta × ChartP), IsOpen W ∧ q₀ ∈ W ∧ W ⊆ Ω₀ ∧
        (∀ i : ModeIdx, ∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          ContinuousOn (fun q => modeQRaw i q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ContinuousOn (fun q => Dg q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ∀ q ∈ W, 0 ≤ chartTauOf q.2 → HasFDerivWithinAt (modeQRaw i q.1) (Dg q.1 q.2) chartHalfSpace q.2) ∧
        (∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          ContinuousOn (fun q => sigmaRaw q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ContinuousOn (fun q => Dg q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ∀ q ∈ W, 0 ≤ chartTauOf q.2 → HasFDerivWithinAt (sigmaRaw q.1) (Dg q.1 q.2) chartHalfSpace q.2) ∧
        (∀ j : ModeIdx, ∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          ContinuousOn (fun q => remPsiRaw j q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ContinuousOn (fun q => Dg q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ∀ q ∈ W, 0 ≤ chartTauOf q.2 → HasFDerivWithinAt (remPsiRaw j q.1) (Dg q.1 q.2) chartHalfSpace q.2) ∧
        (∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          ContinuousOn (fun q => pinRawF q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ContinuousOn (fun q => Dg q.1 q.2) {q ∈ W | 0 ≤ chartTauOf q.2} ∧
          ∀ q ∈ W, 0 ≤ chartTauOf q.2 → HasFDerivWithinAt (pinRawF q.1) (Dg q.1 q.2) chartHalfSpace q.2) := by
    intro ⟨θ₀, p₀⟩ hq₀ hτ₀
    let β₀ := p₀.1.1
    have hgt₀ := hβ_gt p₀ hq₀.1
    have h₀ : βmin ≤ β₀ := hgt₀.1
    have hbs₀ : Φ.modes.βs < β₀ := hgt₀.2.2.1
    let a₀ := refA ν β₀
    have ha₀ : 0 < a₀ := (Φ.PF.coupled β₀ h₀).ha
    -- Choose open `W` containing `(θ₀, p₀)` with `W ⊆ Ω₀`, `lam > lam₀/2`, and all `Ψ_rep`, `Ψ_C1`, `Φ_rep`, `Φ_C1`, `pinH_C1` valid on `W`!
    have hsc := chart_scalars_C1_P hρ
    have hUsc_open : IsOpen {p : ChartP | 1 < p.1.1 ∧ 0 < p.1.2.1} :=
      (isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ)))
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have hp₀_Usc : p₀ ∈ {p : ChartP | 1 < p.1.1 ∧ 0 < p.1.2.1} :=
      ⟨hgt₀.2.1, lt_trans (by positivity) hq₀.2.1⟩
    have hlam₀_pos : 0 < (chartStOf p₀).lam ρ := Real.exp_pos _
    have hlam_contAt : ContinuousAt (fun p : ChartP => (chartStOf p).lam ρ) p₀ :=
      (hsc.2.2.2.1.contDiffAt (hUsc_open.mem_nhds hp₀_Usc)).continuousAt
    -- Collect open neighborhoods of `β₀` for all 5 modes (`Ψ_rep`, `Ψ_C1`, `Φ_rep`, `Φ_C1`) and `pinH_C1`
    have hβ_nhds : ∀ᶠ β in 𝓝 β₀,
        (∀ i : ModeIdx,
          (∀ hβ : βmin ≤ β, ∀ (U₀ : H2Space a₀) (U : H2Space (refA ν β)), SameFn U₀ U →
            Φ.modes.Ψ i β₀ h₀ β U₀ = (Φ.PF.five β hβ).psi i U) ∧
          ContDiffAt ℝ 1 (Φ.modes.Ψ i β₀ h₀) β ∧
          (∀ hβ : βmin ≤ β, dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β) = colIn (Φ.PF.five β hβ) i a₀) ∧
          ContDiffAt ℝ 1 (Φ.modes.Φ i β₀ h₀) β) ∧
        ContDiffAt ℝ 1 (fun b => pinH wPin ν b a₀) β := by
      have hmode : ∀ i : ModeIdx, ∀ᶠ β in 𝓝 β₀,
          (∀ hβ : βmin ≤ β, ∀ (U₀ : H2Space a₀) (U : H2Space (refA ν β)), SameFn U₀ U →
            Φ.modes.Ψ i β₀ h₀ β U₀ = (Φ.PF.five β hβ).psi i U) ∧
          ContDiffAt ℝ 1 (Φ.modes.Ψ i β₀ h₀) β ∧
          (∀ hβ : βmin ≤ β, dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β) = colIn (Φ.PF.five β hβ) i a₀) ∧
          ContDiffAt ℝ 1 (Φ.modes.Φ i β₀ h₀) β := fun i => by
        filter_upwards [Φ.modes.Ψ_rep i β₀ h₀ hbs₀, (Φ.modes.Ψ_C1 i β₀ h₀ hbs₀).eventually (by simp),
          Φ.modes.Φ_rep i β₀ h₀ hbs₀, (Φ.modes.Φ_C1 i β₀ h₀ hbs₀).eventually (by simp)]
          with β q1 q2 q3 q4
        refine ⟨fun hβ U₀ U hs => ?_, q2, fun hβ => ?_, q4⟩
        · have := q1 hβ U₀ U hs; rwa [Φ.modes_g i β, Complex.ofReal_one, inv_one, one_mul] at this
        · have := q3 hβ; rwa [Φ.modes_g i β, Complex.ofReal_one, one_smul] at this
      have hall : ∀ᶠ β in 𝓝 β₀, ∀ i : ModeIdx, _ := eventually_all.mpr hmode
      have hpin_ev : ∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 (fun b => pinH wPin ν b a₀) β :=
        ((hpinH β₀ hgt₀.2.2.2.2.2.2.1).2 a₀ ha₀).eventually (by simp)
      exact hall.and hpin_ev
    obtain ⟨Vβ, hVβ_sub, hVβ_open, hβ₀_Vβ⟩ := _root_.mem_nhds_iff.mp hβ_nhds
    let W : Set (ParamTheta × ChartP) :=
      Ω₀ ∩ {q | q.2.1.1 ∈ Vβ} ∩ {q | (chartStOf p₀).lam ρ / 2 < (chartStOf q.2).lam ρ}
    have hW_open : IsOpen W := by
      have hcβ : Continuous (fun q : ParamTheta × ChartP => q.2.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_snd)
      have hW1 : IsOpen (Ω₀ ∩ {q : ParamTheta × ChartP | q.2.1.1 ∈ Vβ}) :=
        hΩ_open.inter (hVβ_open.preimage hcβ)
      have hlam_cΩ : ContinuousOn (fun q : ParamTheta × ChartP => (chartStOf q.2).lam ρ) Ω₀ :=
        hsc.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun q hq =>
          ⟨(hβ_gt q.2 hq.1).2.1, lt_trans (by positivity) hq.2.1⟩
      -- `{q ∈ Ω₀ | lam₀/2 < lam q}` is open since `Ω₀` is open and `lam` is continuous on `Ω₀`!
      have hW2 : IsOpen (Ω₀ ∩ {q : ParamTheta × ChartP | (chartStOf p₀).lam ρ / 2 < (chartStOf q.2).lam ρ}) :=
        hlam_cΩ.isOpen_inter_preimage hΩ_open isOpen_Ioi
      have heq : W = (Ω₀ ∩ {q | (chartStOf p₀).lam ρ / 2 < (chartStOf q.2).lam ρ}) ∩ {q | q.2.1.1 ∈ Vβ} := by
        ext q; simp only [W, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq]; exact hW2.inter (hVβ_open.preimage hcβ)
    have hq₀_W : (θ₀, p₀) ∈ W := ⟨⟨hq₀, hβ₀_Vβ⟩, show (chartStOf p₀).lam ρ / 2 < (chartStOf p₀).lam ρ by linarith⟩
    have hW_sub : W ⊆ Ω₀ := fun _ h => h.1.1
    let Wp : Set (ParamTheta × ChartP) := {q ∈ W | 0 ≤ chartTauOf q.2}
    have hWp_Usc : ∀ q ∈ Wp, q.2 ∈ {p : ChartP | 1 < p.1.1 ∧ 0 < p.1.2.1} := fun q hq =>
      ⟨(hβ_gt q.2 (hW_sub hq.1).1).2.1, lt_trans (by positivity) (hW_sub hq.1).2.1⟩
    -- Step A: Build `HasFDerivWithinAt` + joint continuity for `cutVu` and `cutVv` on `Wp ×ˢ Ici 0` with `X₀ := 4 * |R| / lam₀`!
    let X₀ : ℝ := 4 * |R| / (chartStOf p₀).lam ρ
    have hX₀ : 0 ≤ X₀ := by positivity
    -- Continuous `fderiv` of scalar chart functions on `Wp`
    have hsc_fd : ∀ {f : ChartP → ℝ}, ContDiffOn ℝ 1 f {p | 1 < p.1.1 ∧ 0 < p.1.2.1} →
        (∀ q ∈ Wp, HasFDerivWithinAt f (fderiv ℝ f q.2) chartHalfSpace q.2) ∧
        ContinuousOn (fun q : ParamTheta × ChartP => f q.2) Wp ∧
        ContinuousOn (fun q : ParamTheta × ChartP => fderiv ℝ f q.2) Wp := by
      intro f hf
      refine ⟨fun q hq => ((hf.contDiffAt (hUsc_open.mem_nhds (hWp_Usc q hq))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt,
        hf.continuousOn.comp continuous_snd.continuousOn hWp_Usc,
        (hf.continuousOn_fderiv_of_isOpen hUsc_open le_rfl).comp continuous_snd.continuousOn hWp_Usc⟩
    obtain ⟨hdq, hcq, hcdq⟩ := hsc_fd hsc.1
    obtain ⟨hdΘ, hcΘ, hcdΘ⟩ := hsc_fd hsc.2.1
    obtain ⟨hdWh, hcWh, hcdWh⟩ := hsc_fd hsc.2.2.1
    obtain ⟨hdlam, hclam, hcdlam⟩ := hsc_fd hsc.2.2.2.1
    obtain ⟨hdb, hcb, hcdb⟩ := hsc_fd hsc.2.2.2.2
    -- Helper: product/sum/sub of 5D `JC1`-like `(g, Dg)` on `Wp ×ˢ Ici 0`
    have j5_add : ∀ {g₁ D₁ g₂ D₂}, IsJ5 Wp g₁ D₁ → IsJ5 Wp g₂ D₂ →
        IsJ5 Wp (fun θ p x => g₁ θ p x + g₂ θ p x) (fun θ p x => D₁ θ p x + D₂ θ p x) :=
      fun h1 h2 => ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun q hq x hx => (h1.2.2 q hq x hx).add (h2.2.2 q hq x hx)⟩
    have j5_sub : ∀ {g₁ D₁ g₂ D₂}, IsJ5 Wp g₁ D₁ → IsJ5 Wp g₂ D₂ →
        IsJ5 Wp (fun θ p x => g₁ θ p x - g₂ θ p x) (fun θ p x => D₁ θ p x - D₂ θ p x) :=
      fun h1 h2 => ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, fun q hq x hx => (h1.2.2 q hq x hx).sub (h2.2.2 q hq x hx)⟩
    have j5_mul : ∀ {g₁ D₁ g₂ D₂}, IsJ5 Wp g₁ D₁ → IsJ5 Wp g₂ D₂ →
        IsJ5 Wp (fun θ p x => g₁ θ p x * g₂ θ p x)
          (fun θ p x => g₁ θ p x • D₂ θ p x + g₂ θ p x • D₁ θ p x) :=
      fun h1 h2 => ⟨h1.1.mul h2.1, (h1.1.smul h2.2.1).add (h2.1.smul h1.2.1),
        fun q hq x hx => (h1.2.2 q hq x hx).mul (h2.2.2 q hq x hx)⟩
    have j5_scalar : ∀ {f : ChartP → ℝ}, ContDiffOn ℝ 1 f {p | 1 < p.1.1 ∧ 0 < p.1.2.1} →
        IsJ5 Wp (fun _ p _ => f p) (fun _ p _ => fderiv ℝ f p) := fun hf => by
      obtain ⟨hd, hc, hcd⟩ := hsc_fd hf
      exact ⟨hc.comp continuousOn_fst (fun r hr => hr.1), hcd.comp continuousOn_fst (fun r hr => hr.1),
        fun q hq _ _ => hd q hq⟩
    have j5_const : ∀ (c : ℝ), IsJ5 Wp (fun _ _ _ => c) (fun _ _ _ => 0) := fun c =>
      ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ => hasFDerivWithinAt_const c _ _⟩
    -- `χ(λ x)`
    have j5_chi : IsJ5 Wp (fun _ p x => χ ((chartStOf p).lam ρ * x))
        (fun _ p x => deriv χ ((chartStOf p).lam ρ * x) • (x • fderiv ℝ (fun p' => (chartStOf p').lam ρ) p)) := by
      have harg_c : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => (chartStOf r.1.2).lam ρ * r.2) (Wp ×ˢ Ici 0) :=
        (hclam.comp (continuousOn_fst (s := Wp ×ˢ Ici 0)) (fun _ hr => hr.1)).mul continuousOn_snd
      have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
      refine ⟨hχ1.continuous.comp_continuousOn harg_c,
        ((hχ1.continuous_deriv le_rfl).comp_continuousOn harg_c).smul
          (continuousOn_snd.smul (hcdlam.comp continuousOn_fst (fun _ hr => hr.1))),
        fun q hq x _ => ?_⟩
      have hd1 : HasDerivAt χ (deriv χ ((chartStOf q.2).lam ρ * x)) ((chartStOf q.2).lam ρ * x) :=
        (hχ1.differentiable one_ne_zero _).hasDerivAt
      have hd2 : HasFDerivWithinAt (fun p' => (chartStOf p').lam ρ * x)
          (x • fderiv ℝ (fun p' => (chartStOf p').lam ρ) q.2) chartHalfSpace q.2 := by
        simpa [mul_comm] using (hdlam q hq).mul_const x
      exact hd1.comp_hasFDerivWithinAt q.2 hd2
    -- `profF ν β x` and `profW ν β x`
    have j5_prof : ∀ {pf : ℝ → ℝ → ℝ}, JointC1 β₁ pf →
        IsJ5 Wp (fun _ p x => pf p.1.1 x) (fun _ p x => deriv (fun b => pf b x) p.1.1 • coordP1) := by
      intro pf hpf
      have hmap : MapsTo (fun r : (ParamTheta × ChartP) × ℝ => (r.1.2.1.1, r.2))
          (Wp ×ˢ Ici 0) (Ioi β₁ ×ˢ Ici 0) :=
        fun r hr => ⟨(hβ_gt r.1.2 (hW_sub hr.1.1).1).2.2.2.1, hr.2⟩
      have hc_arg : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ => (r.1.2.1.1, r.2)) (Wp ×ˢ Ici 0) :=
        ((continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousOn).prodMk
          continuousOn_snd
      have h1 := hpf.1.comp hc_arg hmap
      have h2 := hpf.2.2.comp hc_arg hmap
      refine ⟨h1, h2.smul continuousOn_const, fun q hq x hx => ?_⟩
      exact (hpf.2.1 q.2.1.1 (hβ_gt q.2 (hW_sub hq.1).1).2.2.2.1 x hx).comp_hasFDerivWithinAt q.2
        coordP1.hasFDerivAt.hasFDerivWithinAt
    -- Physical solution `F θ (τ p) (λ p * x)` and `T θ (τ p) (λ p * x)`
    have j5_phys : ∀ {U : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
        (∀ θ ∈ cube 4, ContDiffOn ℝ ∞ (Function.uncurry (U θ)) {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax θ}) →
        ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => U p.2.2 p.1 p.2.1)
          {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2} →
        ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dTimeOn (U p.2.2) p.1 p.2.1)
          {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2} →
        ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace (U p.2.2) p.1 p.2.1)
          {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2} →
        IsJ5 Wp (fun θ p x => U θ.1 p.1.2.2.2 ((chartStOf p).lam ρ * x))
          (fun θ p x => dTimeOn (U θ.1) p.1.2.2.2 ((chartStOf p).lam ρ * x) • coordP4 +
            dSpace (U θ.1) p.1.2.2.2 ((chartStOf p).lam ρ * x) •
              (x • fderiv ℝ (fun p' => (chartStOf p').lam ρ) p)) := by
      intro U hUC hcU hcUt hcUx
      have harg_c : ContinuousOn (fun r : (ParamTheta × ChartP) × ℝ =>
          (r.1.2.1.2.2.2, (chartStOf r.1.2).lam ρ * r.2, r.1.1.1)) (Wp ×ˢ Ici 0) :=
        (coordP4.continuous.comp (continuous_snd.comp continuous_fst)).continuousOn.prodMk
          (((hclam.comp (continuousOn_fst (s := Wp ×ˢ Ici 0)) (fun _ hr => hr.1)).mul continuousOn_snd).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousOn)
      have harg_m : MapsTo (fun r : (ParamTheta × ChartP) × ℝ =>
          (r.1.2.1.2.2.2, (chartStOf r.1.2).lam ρ * r.2, r.1.1.1)) (Wp ×ˢ Ici 0)
          {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2} := by
        intro r hr
        refine ⟨r.1.1.2, hr.1.2, ?_⟩
        have hlt := (hW_sub hr.1.1).2.2.2.2.2
        have hτnn : 0 ≤ r.1.2.1.2.2.2 := hr.1.2
        rwa [abs_of_nonneg hτnn] at hlt
      have h1 := hcU.comp harg_c harg_m
      have h2 := hcUt.comp harg_c harg_m
      have h3 := hcUx.comp harg_c harg_m
      refine ⟨h1, (h2.smul continuousOn_const).add
        (h3.smul (continuousOn_snd.smul (hcdlam.comp (continuousOn_fst (s := Wp ×ˢ Ici 0)) (fun _ hr => hr.1)))),
        fun q hq x _ => ?_⟩
      have hτnn : 0 ≤ q.2.1.2.2.2 := hq.2
      have hτlt_q : (q.2.1.2.2.2 : EReal) < τmax q.1.1 := by
        have hlt := (hW_sub hq.1).2.2.2.2.2
        rwa [abs_of_nonneg hτnn] at hlt
      have hdU := fullPhysSol_hasFDerivWithinAt (hUC q.1.1 q.1.2) hτnn hτlt_q
        (X := (chartStOf q.2).lam ρ * x)
      have hd_pair : HasFDerivWithinAt (fun p' : ChartP => (p'.1.2.2.2, (chartStOf p').lam ρ * x))
          (coordP4.prod (x • fderiv ℝ (fun p' => (chartStOf p').lam ρ) q.2)) chartHalfSpace q.2 :=
        coordP4.hasFDerivAt.hasFDerivWithinAt.prodMk (by simpa [mul_comm] using (hdlam q hq).mul_const x)
      -- Map `(p'.1.2.2.2, lam p' * x)` lands in `{r | 0 ≤ r.1 ∧ r.1 < τmax q.1.1}` on `chartHalfSpace` near `q.2`!
      have hopen_q : {p' : ChartP | (p'.1.2.2.2 : EReal) < τmax q.1.1} ∈ 𝓝 q.2 :=
        ((isOpen_Iio.preimage continuous_coe_real_ereal).preimage coordP4.continuous).mem_nhds hτlt_q
      have hcomp := hdU.comp q.2 (hd_pair.mono (inter_subset_left (t := {p' | (p'.1.2.2.2 : EReal) < τmax q.1.1})))
        (fun p' hp' => show 0 ≤ p'.1.2.2.2 ∧ (p'.1.2.2.2 : EReal) < τmax q.1.1 from ⟨hp'.1, hp'.2⟩)
      have hcomp' := (hasFDerivWithinAt_inter hopen_q).mp hcomp
      refine hcomp'.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp
    have j5_F := j5_phys (fun θ hθ => (hflow.1 θ hθ).2.2.2.1) hflow.2.2.1
      hflow.2.2.2.2.2.2.2.2.1 hflow.2.2.2.2.1
    have j5_T := j5_phys (fun θ hθ => (hflow.1 θ hθ).2.2.2.2.1) hflow.2.2.2.1
      hflow.2.2.2.2.2.2.2.2.2 hflow.2.2.2.2.2.1
    have j5_Vu := j5_mul j5_chi (j5_sub (j5_mul (j5_mul (j5_scalar hsc.1) (j5_const ν)) j5_F) (j5_prof hf_j))
    have j5_Vv := j5_mul j5_chi (j5_add (j5_sub (j5_mul (j5_scalar hsc.1) (j5_sub j5_T (j5_scalar hsc.2.1)))
      (j5_prof hw_j)) (j5_scalar hsc.2.2.1))
    -- Compact support of `cutVu/v` and their Fréchet derivatives for `x > X₀` on `Wp`
    have hfar_W : ∀ q ∈ Wp, ∀ x > X₀, χ ((chartStOf q.2).lam ρ * x) = 0 ∧
        deriv χ ((chartStOf q.2).lam ρ * x) = 0 := by
      intro q hq x hx
      have hlam_gt : (chartStOf p₀).lam ρ / 2 < (chartStOf q.2).lam ρ := hq.1.2
      have hx_pos : 0 < x := lt_of_le_of_lt hX₀ hx
      have h1 : 4 * |R| < x * (chartStOf p₀).lam ρ := (div_lt_iff₀ hlam₀_pos).mp hx
      have h2 : 2 * |R| < (chartStOf q.2).lam ρ * x := by nlinarith
      exact cutoff_far hχ h2
    -- Apply `toLpOU_of_IsJ5` to `cutVu` and `cutVv`!
    obtain ⟨⟨DVu, hVu_c1⟩, hVu_m⟩ := toLpOU_of_IsJ5 ha₀ hW_open hX₀ j5_Vu
      (fun q h1 h2 x hx => by
        obtain ⟨z1, z2⟩ := hfar_W q ⟨h1, h2⟩ x hx
        refine ⟨by rw [z1, zero_mul], ?_⟩
        apply ContinuousLinearMap.ext; intro v; simp [z1, z2])
    obtain ⟨⟨DVv, hVv_c1⟩, hVv_m⟩ := toLpOU_of_IsJ5 ha₀ hW_open hX₀ j5_Vv
      (fun q h1 h2 x hx => by
        obtain ⟨z1, z2⟩ := hfar_W q ⟨h1, h2⟩ x hx
        refine ⟨by rw [z1, zero_mul], ?_⟩
        apply ContinuousLinearMap.ext; intro v; simp [z1, z2])
    -- Step B: Add `b(p) • refColAt ν β a₀` to get `U(θ, p) = toX2 a₀ (augUu θ p) (augUv θ p)`!
    -- General `IsC1H` combinators on `Wp` for ℝ-normed spaces
    have c1h_of_beta : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F},
        (∀ q ∈ Wp, ContDiffAt ℝ 1 g q.2.1.1) →
        IsC1H Wp (fun _ p => g p.1.1) (fun _ p => (fderiv ℝ g p.1.1).comp coordP1) := by
      intro F _ _ g hg
      have hcβ : ContinuousOn (fun q : ParamTheta × ChartP => q.2.1.1) Wp :=
        (coordP1.continuous.comp continuous_snd).continuousOn
      have hcomp_c : Continuous (fun L : ℝ →L[ℝ] F => L.comp coordP1) :=
        ((ContinuousLinearMap.compL ℝ ChartP ℝ F).flip coordP1).continuous
      refine ⟨fun q hq => ((hg q hq).continuousAt).comp_continuousWithinAt
          (f := fun q : ParamTheta × ChartP => q.2.1.1) (hcβ q hq),
        fun q hq => ?_,
        fun q hq => ((hg q hq).differentiableAt one_ne_zero).hasFDerivAt.comp q.2
          coordP1.hasFDerivAt |>.hasFDerivWithinAt⟩
      have hfd_c : ContinuousAt (fderiv ℝ g) q.2.1.1 :=
        ((hg q hq).fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).continuousAt
      exact hcomp_c.continuousAt.comp_continuousWithinAt
        (hfd_c.comp_continuousWithinAt (f := fun q : ParamTheta × ChartP => q.2.1.1) (hcβ q hq))
    have c1h_add : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f₁ f₂ : ParamTheta → ChartP → F} {D₁ D₂ : ParamTheta → ChartP → (ChartP →L[ℝ] F)},
        IsC1H Wp f₁ D₁ → IsC1H Wp f₂ D₂ →
        IsC1H Wp (fun θ p => f₁ θ p + f₂ θ p) (fun θ p => D₁ θ p + D₂ θ p) :=
      fun h1 h2 => ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun q hq => (h1.2.2 q hq).add (h2.2.2 q hq)⟩
    have c1h_sub : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f₁ f₂ : ParamTheta → ChartP → F} {D₁ D₂ : ParamTheta → ChartP → (ChartP →L[ℝ] F)},
        IsC1H Wp f₁ D₁ → IsC1H Wp f₂ D₂ →
        IsC1H Wp (fun θ p => f₁ θ p - f₂ θ p) (fun θ p => D₁ θ p - D₂ θ p) :=
      fun h1 h2 => ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, fun q hq => (h1.2.2 q hq).sub (h2.2.2 q hq)⟩
    have c1h_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {r : ParamTheta → ChartP → ℝ} {Dr : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ)}
        {f : ParamTheta → ChartP → F} {Df : ParamTheta → ChartP → (ChartP →L[ℝ] F)},
        IsC1H Wp r Dr → IsC1H Wp f Df →
        IsC1H Wp (fun θ p => r θ p • f θ p)
          (fun θ p => r θ p • Df θ p + (Dr θ p).smulRight (f θ p)) := by
      intro F _ _ r Dr f Df hr hf
      have hsr_c : Continuous (fun z : (ChartP →L[ℝ] ℝ) × F => z.1.smulRight z.2) :=
        (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ChartP) (F := F)).continuous
      refine ⟨hr.1.smul hf.1, (hr.1.smul hf.2.1).add (hsr_c.comp_continuousOn (hr.2.1.prodMk hf.1)),
        fun q hq => (hr.2.2 q hq).smul (hf.2.2 q hq)⟩
    have hprod_cont : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G],
        Continuous (fun z : (ChartP →L[ℝ] F) × (ChartP →L[ℝ] G) => z.1.prod z.2) := by
      intro F G _ _ _ _
      rw [Metric.continuous_iff]
      intro z ε hε
      refine ⟨ε, hε, fun w hw => ?_⟩
      rw [dist_eq_norm]
      have hsub : w.1.prod w.2 - z.1.prod z.2 = (w.1 - z.1).prod (w.2 - z.2) := by
        apply ContinuousLinearMap.ext; intro v; rfl
      rw [hsub]
      have hle : ‖(w.1 - z.1).prod (w.2 - z.2)‖ ≤ dist w z :=
        ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun v => by
          rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact ⟨((w.1 - z.1).le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
            ((w.2 - z.2).le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
      exact lt_of_le_of_lt hle hw
    have c1h_clm_re : ∀ {L : ParamTheta → ChartP → (H2Space a₀ →L[ℂ] ℂ)}
        {DL : ParamTheta → ChartP → (ChartP →L[ℝ] (H2Space a₀ →L[ℂ] ℂ))}
        {v : ParamTheta → ChartP → H2Space a₀}
        {Dv : ParamTheta → ChartP → (ChartP →L[ℝ] H2Space a₀)},
        IsC1H Wp L DL → IsC1H Wp v Dv →
        ∃ Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ),
          IsC1H Wp (fun θ p => (L θ p (v θ p)).re) Dg := by
      intro L DL v Dv hL hv
      let B : (H2Space a₀ →L[ℂ] ℂ) × H2Space a₀ → ℝ := fun z => (z.1 z.2).re
      have hB_bilin : IsBoundedBilinearMap ℝ B :=
        { add_left := fun T₁ T₂ x => by dsimp only [B]; simp
          smul_left := fun c T x => by dsimp only [B]; simp [Complex.real_smul]
          add_right := fun T x₁ x₂ => by dsimp only [B]; simp
          smul_right := fun c T x => by dsimp only [B]; simp [Complex.real_smul]
          bound := ⟨1, zero_lt_one, fun T x => by
            dsimp only [B]
            rw [one_mul, Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm (T x)).trans (T.le_opNorm x)⟩ }
      have hB_der : ∀ z, HasFDerivAt B (hB_bilin.deriv z) z := fun z => hB_bilin.hasFDerivAt z
      have hB_dc : Continuous hB_bilin.deriv :=
        (hB_bilin.contDiff (n := (1 : ℕ))).continuous_fderiv one_ne_zero |>.congr fun z => (hB_der z).fderiv
      let Dg : ParamTheta → ChartP → (ChartP →L[ℝ] ℝ) := fun θ p =>
        (hB_bilin.deriv (L θ p, v θ p)).comp ((DL θ p).prod (Dv θ p))
      refine ⟨Dg, (hB_bilin.continuous.comp_continuousOn (hL.1.prodMk hv.1)).congr fun _ _ => rfl, ?_, fun q hq => ?_⟩
      · have h1 := hB_dc.comp_continuousOn (hL.1.prodMk hv.1)
        have h2 := hprod_cont.comp_continuousOn (hL.2.1.prodMk hv.2.1)
        have hcomp_c : Continuous (fun z : (((H2Space a₀ →L[ℂ] ℂ) × H2Space a₀) →L[ℝ] ℝ) ×
            (ChartP →L[ℝ] ((H2Space a₀ →L[ℂ] ℂ) × H2Space a₀)) => z.1.comp z.2) :=
          (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous
        exact (hcomp_c.comp_continuousOn (h1.prodMk h2)).congr fun _ _ => rfl
      · have hcomp := (hB_der (L q.1 q.2, v q.1 q.2)).comp_hasFDerivWithinAt q.2
          ((hL.2.2 q hq).prodMk (hv.2.2 q hq))
        exact hcomp
    -- Helper: `IsC1H` congruence on `Wp`
    have c1h_congr : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f₁ f₂ : ParamTheta → ChartP → F} {D : ParamTheta → ChartP → (ChartP →L[ℝ] F)},
        IsC1H Wp f₁ D → (∀ q ∈ Wp, f₂ q.1 q.2 = f₁ q.1 q.2) → IsC1H Wp f₂ D := by
      intro F _ _ f₁ f₂ D h1 heq
      refine ⟨h1.1.congr heq, h1.2.1, fun q hq => ?_⟩
      have hopen_q : {p' : ChartP | (q.1, p') ∈ W} ∈ 𝓝 q.2 :=
        (hW_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq.1
      have hsub_eq : EqOn (f₂ q.1) (f₁ q.1) (chartHalfSpace ∩ {p' | (q.1, p') ∈ W}) :=
        fun p' hp' => heq (q.1, p') ⟨hp'.2, hp'.1⟩
      have hd := ((h1.2.2 q hq).mono inter_subset_left).congr hsub_eq (heq q hq)
      exact (hasFDerivWithinAt_inter hopen_q).mp hd
    -- Build `V = toX2 a₀ cutVu cutVv` as `IsC1H`
    have c1h_prod : ∀ {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
        {f₁ : ParamTheta → ChartP → F₁} {D₁ : ParamTheta → ChartP → (ChartP →L[ℝ] F₁)}
        {f₂ : ParamTheta → ChartP → F₂} {D₂ : ParamTheta → ChartP → (ChartP →L[ℝ] F₂)},
        IsC1H Wp f₁ D₁ → IsC1H Wp f₂ D₂ →
        IsC1H Wp (fun θ p => (f₁ θ p, f₂ θ p)) (fun θ p => (D₁ θ p).prod (D₂ θ p)) :=
      fun h1 h2 => ⟨h1.1.prodMk h2.1,
        (hprod_cont.comp_continuousOn (h1.2.1.prodMk h2.2.1)).congr fun _ _ => rfl,
        fun q hq => (h1.2.2 q hq).prodMk (h2.2.2 q hq)⟩
    have hV_c1 : IsC1H Wp (fun θ p => toX2 a₀ ((chartStOf p).cutVu ν ρ χ (F θ.1))
        ((chartStOf p).cutVv ν ρ χ (T θ.1))) (fun θ p => (DVu θ p).prod (DVv θ p)) :=
      c1h_congr (c1h_prod hVu_c1 hVv_c1) fun _ _ => rfl
    -- Build `refColAt ν β a₀` as `ContDiffAt ℝ 1` for every `β > max β₂ 1`
    have hFa_cd : ∀ q ∈ Wp, ContDiffAt ℝ 1 (fun β => refColAt ν β a₀) q.2.1.1 := by
      intro q hq
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      have hnb : Ioi (max β₂ 1) ∈ 𝓝 q.2.1.1 := isOpen_Ioi.mem_nhds (max_lt hgtq.2.2.2.2.1 hgtq.2.1)
      have h1 : ∀ᶠ t in 𝓝 q.2.1.1, HasDerivAt (fun b => refColAt ν b a₀)
          (t⁻¹ • toX2 a₀ (refFaDotU ν t) (refFaDotV ν t)) t :=
        Filter.mem_of_superset hnb fun t ht => (hFa_c1 a₀ ha₀ t ((le_max_left _ _).trans_lt ht)).1
      have h2 : ∀ᶠ t in 𝓝 q.2.1.1, ContinuousAt (fun b => b⁻¹ • toX2 a₀ (refFaDotU ν b) (refFaDotV ν b)) t :=
        Filter.mem_of_superset hnb fun t ht => by
          have ht1 : (1 : ℝ) < t := (le_max_right _ _).trans_lt ht
          have htne : id t ≠ 0 := by show t ≠ 0; linarith
          exact (continuousAt_id.inv₀ htne).smul (hFa_c1 a₀ ha₀ t ((le_max_left _ _).trans_lt ht)).2
      exact contDiffAt_one_of_eventually h1 h2
    have hFa_c1 := c1h_of_beta hFa_cd
    have hb_c1 : IsC1H Wp (fun _ p => (chartStOf p).b) (fun _ p => fderiv ℝ (fun p' => (chartStOf p').b) p) :=
      ⟨hcb, hcdb, hdb⟩
    have hU_c1 := c1h_add hV_c1 (c1h_smul hb_c1 hFa_c1)
    -- Identify `V + b • refColAt = toX2 a₀ augUu augUv` on `Wp`
    have hU_eq : ∀ q ∈ Wp,
        toX2 a₀ ((chartStOf q.2).cutVu ν ρ χ (F q.1.1)) ((chartStOf q.2).cutVv ν ρ χ (T q.1.1)) +
          (chartStOf q.2).b • refColAt ν q.2.1.1 a₀ =
        toX2 a₀ ((chartStOf q.2).augUu ν ρ χ (F q.1.1)) ((chartStOf q.2).augUv ν ρ χ (T q.1.1)) := by
      intro q hq
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      obtain ⟨m1, m2, -, -⟩ := hFa_m q.2.1.1 hgtq.2.2.2.2.2.1 a₀ ha₀
      have h := Exact.toX2_add_smul (b := a₀) (chartStOf q.2).b (hVu_m q hq) (hVv_m q hq) m1 m2
      have hsm : (((chartStOf q.2).b : ℝ) : ℂ) • toX2 a₀ (refFaU ν q.2.1.1) (refFaV ν q.2.1.1) =
          (chartStOf q.2).b • refColAt ν q.2.1.1 a₀ :=
        Complex.coe_smul (chartStOf q.2).b (refColAt ν q.2.1.1 a₀)
      rw [hsm] at h
      exact h.symm
    have hU_c1' : ∃ DU, IsC1H Wp (fun θ p => toX2 a₀ ((chartStOf p).augUu ν ρ χ (F θ.1))
        ((chartStOf p).augUv ν ρ χ (T θ.1))) DU :=
      ⟨_, c1h_congr hU_c1 fun q hq => (hU_eq q hq).symm⟩
    obtain ⟨DU, hU⟩ := hU_c1'
    -- Step C: `modeQRaw i`, `sigmaRaw`, `remR`, `remPsiRaw j`, `pinRawF`!
    have hmodeQ_c1 : ∀ i : ModeIdx, ∃ Dq, IsC1H Wp (modeQRaw i) Dq := by
      intro i
      have hΨ_c1 := c1h_of_beta (g := Φ.modes.Ψ i β₀ h₀) fun q hq => ((hVβ_sub hq.1.1.2).1 i).2.1
      obtain ⟨Dq, hDq⟩ := c1h_clm_re hΨ_c1 hU
      refine ⟨Dq, c1h_congr hDq fun q hq => ?_⟩
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      have hβq : βmin ≤ q.2.1.1 := hgtq.1
      have hτnn : 0 ≤ q.2.1.2.2.2 := hq.2
      have hτlt : (q.2.1.2.2.2 : EReal) < τmax q.1.1 := by
        have hlt := (hW_sub hq.1).2.2.2.2.2; rwa [abs_of_nonneg hτnn] at hlt
      obtain ⟨⟨⟨_, _, hcu⟩, _, _, hcv⟩, _⟩ :=
        hrem_cl hχ (hflow.1 q.1.1 q.1.2) (chartStOf q.2) hβq hgtq.2.2.2.2.2.2.2.2.1 hτnn hτlt
      have haq : 0 < refA ν q.2.1.1 := (Φ.PF.coupled q.2.1.1 hβq).ha
      have hsf := sameFn_toX2 (memLp_complex (hcu.memLp0 ha₀)) (memLp_complex (hcv.memLp0 ha₀))
        (memLp_complex (hcu.memLp0 haq)) (memLp_complex (hcv.memLp0 haq))
      have hrep := ((hVβ_sub hq.1.1.2).1 i).1 hβq _ _ hsf
      dsimp only [modeQRaw]
      rw [dite_eq_left hβq]
      show ((Φ.PF.five q.2.1.1 hβq).psi i (toX2 (refA ν q.2.1.1)
        ((chartStOf q.2).augUu ν ρ χ (F q.1.1)) ((chartStOf q.2).augUv ν ρ χ (T q.1.1)))).re =
        (Φ.modes.Ψ i β₀ h₀ q.2.1.1 _).re
      rw [← hrep]
    choose DmodeQ hmodeQ using hmodeQ_c1
    -- `sigmaRaw = pinCoeff .weak * modeQRaw .weak + pinCoeff .amp * modeQRaw .amp`
    have hpinC_c1 : ∀ i : ModeIdx, ∃ Dc,
        IsC1H Wp (fun _ p => if hβ : βmin ≤ p.1.1 then (Φ.PF.five p.1.1 hβ).pinCoeff i else 0) Dc := fun i =>
      ⟨_, c1h_of_beta fun q hq => (hpinC i).contDiffAt (isOpen_Ioi.mem_nhds (hβ_gt q.2 (hW_sub hq.1).1).2.2.2.2.2.2.2.1)⟩
    obtain ⟨Dcw, hcw⟩ := hpinC_c1 .weak
    obtain ⟨Dca, hca⟩ := hpinC_c1 .amp
    have hsigma_c1 : ∃ Ds, IsC1H Wp sigmaRaw Ds := by
      have hcomb := c1h_add (c1h_smul hcw (hmodeQ .weak)) (c1h_smul hca (hmodeQ .amp))
      refine ⟨_, c1h_congr hcomb fun q hq => ?_⟩
      have hβq : βmin ≤ q.2.1.1 := (hβ_gt q.2 (hW_sub hq.1).1).1
      dsimp only [sigmaRaw, modeQRaw]
      rw [dite_eq_left hβq, dite_eq_left hβq, dite_eq_left hβq, dite_eq_left hβq, dite_eq_left hβq]
      rfl
    obtain ⟨Dsigma, hsigma⟩ := hsigma_c1
    -- `R(θ, p) = toX2 a₀ (remRu θ p) (remRv θ p) = U - q_w • Φ_w - q_a • Φ_a`
    have hΦ_c1 : ∀ i : ModeIdx,
        IsC1H Wp (fun _ p => dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ p.1.1))
          (fun _ p => (fderiv ℝ (fun b => dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ b)) p.1.1).comp coordP1) := fun i =>
      c1h_of_beta fun q hq =>
        ((dom0Incl ha₀).restrictScalars ℝ).contDiff.contDiffAt.comp q.2.1.1 ((hVβ_sub hq.1.1.2).1 i).2.2.2
    have hR_comb := c1h_sub (c1h_sub hU (c1h_smul (hmodeQ .weak) (hΦ_c1 .weak)))
      (c1h_smul (hmodeQ .amp) (hΦ_c1 .amp))
    have hR_eq : ∀ q ∈ Wp, ∀ hβq : βmin ≤ q.2.1.1,
        toX2 a₀ ((chartStOf q.2).remRu Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq)
          ((chartStOf q.2).remRv Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq) =
        toX2 a₀ ((chartStOf q.2).augUu ν ρ χ (F q.1.1)) ((chartStOf q.2).augUv ν ρ χ (T q.1.1)) -
          modeQRaw .weak q.1 q.2 • dom0Incl ha₀ (Φ.modes.Φ .weak β₀ h₀ q.2.1.1) -
          modeQRaw .amp q.1 q.2 • dom0Incl ha₀ (Φ.modes.Φ .amp β₀ h₀ q.2.1.1) := by
      intro q hq hβq
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      have hτnn : 0 ≤ q.2.1.2.2.2 := hq.2
      have hτlt : (q.2.1.2.2.2 : EReal) < τmax q.1.1 := by
        have hlt := (hW_sub hq.1).2.2.2.2.2; rwa [abs_of_nonneg hτnn] at hlt
      obtain ⟨⟨⟨_, _, hcu⟩, _, _, hcv⟩, _⟩ :=
        hrem_cl hχ (hflow.1 q.1.1 q.1.2) (chartStOf q.2) hβq hgtq.2.2.2.2.2.2.2.2.1 hτnn hτlt
      obtain ⟨cwu, cwv⟩ := hcol_cl q.2.1.1 hβq hgtq.2.2.2.2.2.2.2.2.2.le .weak
      obtain ⟨cau, cav⟩ := hcol_cl q.2.1.1 hβq hgtq.2.2.2.2.2.2.2.2.2.le .amp
      have hφw_eq : dom0Incl ha₀ (Φ.modes.Φ .weak β₀ h₀ q.2.1.1) =
          toX2 a₀ ((Φ.PF.five q.2.1.1 hβq).phiU .weak) ((Φ.PF.five q.2.1.1 hβq).phiV .weak) := by
        rw [((hVβ_sub hq.1.1.2).1 .weak).2.2.1 hβq]
        rfl
      have hφa_eq : dom0Incl ha₀ (Φ.modes.Φ .amp β₀ h₀ q.2.1.1) =
          toX2 a₀ ((Φ.PF.five q.2.1.1 hβq).phiU .amp) ((Φ.PF.five q.2.1.1 hβq).phiV .amp) := by
        rw [((hVβ_sub hq.1.1.2).1 .amp).2.2.1 hβq]
        rfl
      rw [hφw_eq, hφa_eq]
      dsimp only [modeQRaw]
      rw [dite_eq_left hβq, dite_eq_left hβq]
      let qw := (chartStOf q.2).modeQ Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq .weak
      let qa := (chartStOf q.2).modeQ Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq .amp
      have hu0 := memLp_complex (hcu.memLp0 ha₀)
      have hv0 := memLp_complex (hcv.memLp0 ha₀)
      have hwu := memLp_complex (cwu.memLp0 ha₀)
      have hwv := memLp_complex (cwv.memLp0 ha₀)
      have hau := memLp_complex (cau.memLp0 ha₀)
      have hav := memLp_complex (cav.memLp0 ha₀)
      have h1u := Exact.memLp_add_mul (-qw) hu0 hwu
      have h1v := Exact.memLp_add_mul (-qw) hv0 hwv
      have hru_rw : (chartStOf q.2).remRu Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq =
          fun x => ((chartStOf q.2).augUu ν ρ χ (F q.1.1) x + (-qw) * (Φ.PF.five q.2.1.1 hβq).phiU .weak x) +
            (-qa) * (Φ.PF.five q.2.1.1 hβq).phiU .amp x := by
        funext x; unfold ChartState.remRu; dsimp only [qw, qa, chartStOf]; ring
      have hrv_rw : (chartStOf q.2).remRv Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq =
          fun x => ((chartStOf q.2).augUv ν ρ χ (T q.1.1) x + (-qw) * (Φ.PF.five q.2.1.1 hβq).phiV .weak x) +
            (-qa) * (Φ.PF.five q.2.1.1 hβq).phiV .amp x := by
        funext x; unfold ChartState.remRv; dsimp only [qw, qa, chartStOf]; ring
      rw [hru_rw, hrv_rw, Exact.toX2_add_smul (-qa) h1u h1v hau hav,
        Exact.toX2_add_smul (-qw) hu0 hv0 hwu hwv]
      simp only [Complex.ofReal_neg, neg_smul, Complex.coe_smul, sub_eq_add_neg]
      rfl
    -- `remPsiRaw j` (`∀ j : ModeIdx`)
    have hremPsi_c1 : ∀ j : ModeIdx, ∃ Dp, IsC1H Wp (remPsiRaw j) Dp := by
      intro j
      have hΨ_c1 := c1h_of_beta (g := Φ.modes.Ψ j β₀ h₀) fun q hq => ((hVβ_sub hq.1.1.2).1 j).2.1
      obtain ⟨Dp, hDp⟩ := c1h_clm_re hΨ_c1 hR_comb
      refine ⟨Dp, c1h_congr hDp fun q hq => ?_⟩
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      have hβq : βmin ≤ q.2.1.1 := hgtq.1
      have hτnn : 0 ≤ q.2.1.2.2.2 := hq.2
      have hτlt : (q.2.1.2.2.2 : EReal) < τmax q.1.1 := by
        have hlt := (hW_sub hq.1).2.2.2.2.2; rwa [abs_of_nonneg hτnn] at hlt
      obtain ⟨_, ⟨_, _, hru⟩, _, _, hrv⟩ :=
        hrem_cl hχ (hflow.1 q.1.1 q.1.2) (chartStOf q.2) hβq hgtq.2.2.2.2.2.2.2.2.1 hτnn hτlt
      have haq : 0 < refA ν q.2.1.1 := (Φ.PF.coupled q.2.1.1 hβq).ha
      have hsf := sameFn_toX2 (memLp_complex (hru.memLp0 ha₀)) (memLp_complex (hrv.memLp0 ha₀))
        (memLp_complex (hru.memLp0 haq)) (memLp_complex (hrv.memLp0 haq))
      have hrep := ((hVβ_sub hq.1.1.2).1 j).1 hβq _ _ hsf
      dsimp only [remPsiRaw]
      rw [dite_eq_left hβq, ← hR_eq q hq hβq]
      show ((Φ.PF.five q.2.1.1 hβq).psi j (toX2 (refA ν q.2.1.1)
        ((chartStOf q.2).remRu Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq)
        ((chartStOf q.2).remRv Φ.PF ρ χ (F q.1.1) (T q.1.1) hβq))).re =
        (Φ.modes.Ψ j β₀ h₀ q.2.1.1 _).re
      rw [← hrep]
    choose DremPsi hremPsi using hremPsi_c1
    -- `pinRawF` via `Reg.pinH_C1` + `Exact.pinH_toX2`!
    have hpinRaw_c1 : ∃ Dp, IsC1H Wp pinRawF Dp := by
      have hpinH_c1 := c1h_of_beta (g := fun b => pinH wPin ν b a₀) fun q hq => (hVβ_sub hq.1.1.2).2
      obtain ⟨Dp, hDp⟩ := c1h_clm_re hpinH_c1 hR_comb
      refine ⟨Dp, c1h_congr hDp fun q hq => ?_⟩
      have hgtq := hβ_gt q.2 (hW_sub hq.1).1
      have hβq : βmin ≤ q.2.1.1 := hgtq.1
      have hτnn : 0 ≤ q.2.1.2.2.2 := hq.2
      have hτlt : (q.2.1.2.2.2 : EReal) < τmax q.1.1 := by
        have hlt := (hW_sub hq.1).2.2.2.2.2; rwa [abs_of_nonneg hτnn] at hlt
      obtain ⟨_, ⟨_, _, hru⟩, _, _, hrv⟩ :=
        hrem_cl hχ (hflow.1 q.1.1 q.1.2) (chartStOf q.2) hβq hgtq.2.2.2.2.2.2.2.2.1 hτnn hτlt
      have hPq : 0 < refP ν q.2.1.1 := (hpinH q.2.1.1 hgtq.2.2.2.2.2.2.1).1
      have hpin_eq := Exact.pinH_toX2 ha₀ Φ.PF.hwPin hPq hru hrv
      dsimp only [pinRawF]
      rw [dite_eq_left hβq, ← hR_eq q hq hβq, hpin_eq, Complex.ofReal_re]
    obtain ⟨Dpin, hpinRaw⟩ := hpinRaw_c1
    refine ⟨W, hW_open, hq₀_W, hW_sub,
      fun i => ⟨DmodeQ i, (hmodeQ i).1, (hmodeQ i).2.1, fun q h1 h2 => (hmodeQ i).2.2 q ⟨h1, h2⟩⟩,
      ⟨Dsigma, hsigma.1, hsigma.2.1, fun q h1 h2 => hsigma.2.2 q ⟨h1, h2⟩⟩,
      fun j => ⟨DremPsi j, (hremPsi j).1, (hremPsi j).2.1, fun q h1 h2 => (hremPsi j).2.2 q ⟨h1, h2⟩⟩,
      ⟨Dpin, hpinRaw.1, hpinRaw.2.1, fun q h1 h2 => hpinRaw.2.2 q ⟨h1, h2⟩⟩⟩
  -- Globalize on `Ω₀⁺` and reflect to `Ω₀` via `refl_contDiff_of_half`!
  have hsig_g := global_fderivWithin_of_local (g := sigmaRaw) fun q₀ hq₀ hτ₀ => by
    obtain ⟨W, hWo, hqW, hWs, _, ⟨D, h1, h2, h3⟩, _, _⟩ := hlocal_all q₀ hq₀ hτ₀
    exact ⟨W, hWo, hqW, hWs, D, h1, h2, h3⟩
  have hsig_r := refl_contDiff_of_half hΩ_open hΩ_proj hΩ_flip
    (Dg := fun θ p => fderivWithin ℝ (sigmaRaw θ) chartHalfSpace p)
    hsig_g.1 hsig_g.2.1 (fun q h1 h2 => hsig_g.2.2 q ⟨h1, h2⟩)
  have hpin_g := global_fderivWithin_of_local (g := pinRawF) fun q₀ hq₀ hτ₀ => by
    obtain ⟨W, hWo, hqW, hWs, _, _, _, ⟨D, h1, h2, h3⟩⟩ := hlocal_all q₀ hq₀ hτ₀
    exact ⟨W, hWo, hqW, hWs, D, h1, h2, h3⟩
  have hpin_r := refl_contDiff_of_half hΩ_open hΩ_proj hΩ_flip
    (Dg := fun θ p => fderivWithin ℝ (pinRawF θ) chartHalfSpace p)
    hpin_g.1 hpin_g.2.1 (fun q h1 h2 => hpin_g.2.2 q ⟨h1, h2⟩)
  refine ⟨hsig_r.1, hsig_r.2.1, hsig_r.2.2.1, hpin_r.1, hpin_r.2.1, hpin_r.2.2.1,
    fun i => ?_, fun j => ?_⟩
  · have hg := global_fderivWithin_of_local (g := modeQRaw i) fun q₀ hq₀ hτ₀ => by
      obtain ⟨W, hWo, hqW, hWs, hQ, _, _, _⟩ := hlocal_all q₀ hq₀ hτ₀
      obtain ⟨D, h1, h2, h3⟩ := hQ i
      exact ⟨W, hWo, hqW, hWs, D, h1, h2, h3⟩
    have hr := refl_contDiff_of_half hΩ_open hΩ_proj hΩ_flip
      (Dg := fun θ p => fderivWithin ℝ (modeQRaw i θ) chartHalfSpace p)
      hg.1 hg.2.1 (fun q h1 h2 => hg.2.2 q ⟨h1, h2⟩)
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
  · have hg := global_fderivWithin_of_local (g := remPsiRaw j) fun q₀ hq₀ hτ₀ => by
      obtain ⟨W, hWo, hqW, hWs, _, _, hP, _⟩ := hlocal_all q₀ hq₀ hτ₀
      obtain ⟨D, h1, h2, h3⟩ := hP j
      exact ⟨W, hWo, hqW, hWs, D, h1, h2, h3⟩
    have hr := refl_contDiff_of_half hΩ_open hΩ_proj hΩ_flip
      (Dg := fun θ p => fderivWithin ℝ (remPsiRaw j θ) chartHalfSpace p)
      hg.1 hg.2.1 (fun q h1 h2 => hg.2.2 q ⟨h1, h2⟩)
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

/-- **Headline M7.1 (`FinalData`)**: `C¹` and joint continuity of `(f, Df)` on `Ω₀` for
`sigmaExt`, `pinExt` (`Need.ChartInputs` 2a), `modeQExt i`, and `remPsiExt j`. -/
theorem chart_fields_C1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ChartFieldsC1Prop Φ.PF :=
  chart_fields_C1_pack (SmoothPack.ofFinal Φ)

/-! ### 5. Headline M7.2: Exact `∂_h (sigmaExt θ)` Identity (`Need.ChartInputs` 2b) -/

/-- Specification of M7.2 (`Need.ChartInputs` 2b). -/
def ChartSigmaDPhaseProp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ βM : ℝ, max βmin 1 ≤ βM ∧
    ∀ {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {βch K₀ : ℝ}
      {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal}
      {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
      2 ≤ ρ → IsPhysCutoff R χ → βM < βch → 0 < K₀ →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
      let Ω₀ : Set (ParamTheta × ChartP) :=
        {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
             (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
      let sigmaRaw : ParamTheta → ChartP → ℝ := fun θ p =>
        if hβ : βmin ≤ p.1.1 then
          (PF.five p.1.1 hβ).sigmaFn
            ((chartStOf p).augUu ν ρ χ (F θ.1)) ((chartStOf p).augUv ν ρ χ (T θ.1))
        else 0
      let sigmaExt := chartReflOf sigmaRaw
      ∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
        let ys := chartStOf q.2
        let S := PF.five q.2.1.1 hβ
        let DV := (dilOp (ys.cutVu ν ρ χ (F q.1.1)), dilOp (ys.cutVv ν ρ χ (T q.1.1)))
        let G1 := (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν q.2.1.1 x,
                   fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν q.2.1.1 x)
        let Fa := (refFaU ν q.2.1.1, refFaV ν q.2.1.1)
        dPhase (sigmaExt q.1) q.2 =
          S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                    (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) ∧
        S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                  (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) =
          -S.sigmaFn DV.1 DV.2 + S.sigmaFn G1.1 G1.2 + 2 * ys.b * S.sigmaFn Fa.1 Fa.2

set_option maxHeartbeats 1200000 in
/-- **M7.2 Core (`SmoothPack`)**: exact `∂_h (σ(U))` identity on `τ ≥ 0`, discharging BOTH
conjuncts of `Need.ChartInputs` (2b) verbatim. -/
theorem chart_sigma_dPhase_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ChartSigmaDPhaseProp Φ.PF := by
  obtain ⟨β₁, hβ₁, hC1⟩ := chart_fields_C1_pack Φ
  obtain ⟨β₂, hFa_m⟩ := Exact.refFa_memLp (hνI Φ)
  obtain ⟨β₃, hprof_d⟩ := profile_derivs
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _), ?_⟩
  intro ρ R χ βch K₀ F₀ T₀ τmax F T hρ hχ hβch hK₀ hflow Ω₀ sigmaRaw sigmaExt ⟨θ, p⟩ hq hτ0 hβ ys S DV G1 Fa
  have hβ₁_lt : β₁ < βch := (le_max_left _ _).trans_lt hβch
  have hβ₂_lt : β₂ < p.1.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hβch.trans hq.1)
  have hβ₃_lt : β₃ < p.1.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hβch.trans hq.1)
  have hC1_sig := (hC1 hρ hχ hβ₁_lt hK₀ hflow).2.2.1 θ
  obtain ⟨hΩ_open, _, _⟩ := omega0_open_symm (βch := βch) (K₀ := K₀) hflow
  have hUθ_open : IsOpen {p' : ChartP | (θ, p') ∈ Ω₀} :=
    hΩ_open.preimage (continuous_const.prodMk continuous_id)
  have hdiff_p : HasFDerivAt (sigmaExt θ) (fderiv ℝ (sigmaExt θ) p) p :=
    ((hC1_sig.contDiffAt (hUθ_open.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  -- Along the vertical phase line `t ↦ (p.1, p.2 + t)`, `deriv` at `0` equals `dPhase (sigmaExt θ) p`!
  have hline_d : HasDerivAt (fun t : ℝ => (p.1, p.2 + t)) ((0 : ChartE), (1 : ℝ)) 0 := by
    have := (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    simpa using this
  have hd_phase : HasDerivAt (fun t : ℝ => sigmaExt θ (p.1, p.2 + t)) (dPhase (sigmaExt θ) p) 0 := by
    have hdiff_p' : HasFDerivAt (sigmaExt θ) (fderiv ℝ (sigmaExt θ) p) (p.1, p.2 + 0) := by
      simpa only [add_zero] using hdiff_p
    exact hdiff_p'.comp_hasDerivAt (0 : ℝ) hline_d
  -- On `t : ℝ`, `sigmaExt θ (p.1, p.2 + t) = S.sigmaFn (augUu t) (augUv t)` with FIXED `β = p.1.1`!
  let a := refA ν p.1.1
  have ha : 0 < a := (Φ.PF.coupled p.1.1 hβ).ha
  let stT : ℝ → ChartState := fun t => chartStOf (p.1, p.2 + t)
  have hst0 : stT 0 = ys := by simp [stT, ys, chartStOf]
  have hτlt : (p.1.2.2.2 : EReal) < τmax θ.1 := by
    have hlt := hq.2.2.2.2.2; rwa [abs_of_nonneg hτ0] at hlt
  have hsol := hflow.1 θ.1 θ.2
  have hF_inf : ContDiff ℝ ∞ (F θ.1 p.1.2.2.2) := by
    rw [← contDiffOn_univ]
    exact hsol.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
  have hT_inf : ContDiff ℝ ∞ (T θ.1 p.1.2.2.2) := by
    rw [← contDiffOn_univ]
    exact hsol.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have hF1 : ContDiff ℝ 1 (F θ.1 p.1.2.2.2) := hF_inf.of_le (by exact_mod_cast le_top)
  have hT1 : ContDiff ℝ 1 (T θ.1 p.1.2.2.2) := hT_inf.of_le (by exact_mod_cast le_top)
  -- `λ(t) = exp((calW β - B)/2 + p.2 + t)` has `λ'(t) = λ(t)`
  have hd_lam : ∀ t : ℝ, HasDerivAt (fun r => (stT r).lam ρ) ((stT t).lam ρ) t := fun t => by
    have h1 : HasDerivAt (fun r => (calW p.1.1 - chartB ρ p.1.1 p.1.2.1) / 2 + (p.2 + r)) 1 t :=
      ((hasDerivAt_id t).const_add p.2).const_add ((calW p.1.1 - chartB ρ p.1.1 p.1.2.1) / 2)
    have h2 := h1.exp
    simpa only [stT, chartStOf, ChartState.lam, ChartState.B, mul_one] using h2
  have hc_lam : ContinuousOn (fun t => (stT t).lam ρ) (ball 0 1) :=
    fun t _ => (hd_lam t).continuousAt.continuousWithinAt
  have j_chi := JC1.cut hχ1 (I := ball 0 1) (fun t _ => hd_lam t) hc_lam
  have j_space : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g →
      JC1 (ball 0 1) (fun t x => g ((stT t).lam ρ * x))
        (fun t x => deriv g ((stT t).lam ρ * x) * ((stT t).lam ρ * x)) := fun hg =>
    JC1.cut hg (I := ball 0 1) (fun t _ => hd_lam t) hc_lam
  have j_F := j_space hF1
  have j_T := j_space hT1
  have j_q := JC1.time (I := ball 0 1) (r := fun _ => ys.q) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t ys.q) continuousOn_const
  have j_ν := JC1.time (I := ball 0 1) (r := fun _ => ν) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t ν) continuousOn_const
  have j_Θ := JC1.time (I := ball 0 1) (r := fun _ => ys.Theta ρ) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t (ys.Theta ρ)) continuousOn_const
  have j_Wh := JC1.time (I := ball 0 1) (r := fun t => (stT t).Wh) (r' := fun _ => 2)
    (fun t _ => by
      have h := (((hasDerivAt_id t).const_add p.2).const_mul 2).const_add (calW p.1.1)
      simpa [stT, chartStOf, ChartState.Wh] using h) continuousOn_const
  have j_profF : JC1 (ball 0 1) (fun _ x => profF ν p.1.1 x) (fun _ _ => 0) :=
    ⟨(continuous_iff_continuousAt.mpr fun x => (hprof_d p.1.1 hβ₃_lt.le ν (hνI Φ) x).1.continuousAt).comp_continuousOn continuousOn_snd,
      fun t _ x _ => hasDerivAt_const t _, continuousOn_const⟩
  have j_profW : JC1 (ball 0 1) (fun _ x => profW ν p.1.1 x) (fun _ _ => 0) :=
    ⟨(continuous_iff_continuousAt.mpr fun x => (hprof_d p.1.1 hβ₃_lt.le ν (hνI Φ) x).2.2.1.continuousAt).comp_continuousOn continuousOn_snd,
      fun t _ x _ => hasDerivAt_const t _, continuousOn_const⟩
  have j_pair : ∃ dVu dVv : ℝ → ℝ → ℝ,
      JC1 (ball 0 1) (fun t x => (stT t).cutVu ν ρ χ (F θ.1) x) dVu ∧
      JC1 (ball 0 1) (fun t x => (stT t).cutVv ν ρ χ (T θ.1) x) dVv ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 4 * |R| / ys.lam ρ < x →
        ((stT t).cutVu ν ρ χ (F θ.1) x = 0 ∧ dVu t x = 0) ∧
        ((stT t).cutVv ν ρ χ (T θ.1) x = 0 ∧ dVv t x = 0)) ∧
      (∀ x > 0, dVu 0 x = -DV.1 x - χ (ys.lam ρ * x) * Fa.1 x ∧
        dVv 0 x = -DV.2 x - χ (ys.lam ρ * x) * Fa.2 x) := by
    refine ⟨_, _, j_chi.mul (((j_q.mul j_ν).mul j_F).sub j_profF),
      j_chi.mul (((j_q.mul (j_T.sub j_Θ)).sub j_profW).add j_Wh), ?_, ?_⟩
    · have hl0 : 0 < ys.lam ρ := Real.exp_pos _
      filter_upwards [(hd_lam 0).continuousAt.eventually
        (lt_mem_nhds (show ys.lam ρ / 2 < (stT 0).lam ρ by rw [hst0]; linarith))]
        with t ht x hx
      have hx' : 2 * |R| < (stT t).lam ρ * x := by
        rw [div_lt_iff₀ hl0] at hx
        have hx0 : 0 < x := by
          by_contra h0; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le; linarith [abs_nonneg R]
        have := mul_lt_mul_of_pos_right ht hx0; linarith
      obtain ⟨z1, z2⟩ := cutoff_far hχ hx'
      exact ⟨⟨by show χ _ * _ = 0; rw [z1, zero_mul], by rw [z1, z2]; ring⟩,
        ⟨by show χ _ * _ = 0; rw [z1, zero_mul], by rw [z1, z2]; ring⟩⟩
    · intro x hx
      have hlam_d : HasDerivAt (fun y => ys.lam ρ * y) (ys.lam ρ) x := by
        simpa using (hasDerivAt_id x).const_mul (ys.lam ρ)
      have hχ_x : HasDerivAt (fun y => χ (ys.lam ρ * y)) (deriv χ (ys.lam ρ * x) * ys.lam ρ) x :=
        ((hχ1.differentiable one_ne_zero _).hasDerivAt).comp x hlam_d
      have hF_x : HasDerivAt (fun y => F θ.1 p.1.2.2.2 (ys.lam ρ * y))
          (deriv (F θ.1 p.1.2.2.2) (ys.lam ρ * x) * ys.lam ρ) x :=
        ((hF1.differentiable one_ne_zero _).hasDerivAt).comp x hlam_d
      have hT_x : HasDerivAt (fun y => T θ.1 p.1.2.2.2 (ys.lam ρ * y))
          (deriv (T θ.1 p.1.2.2.2) (ys.lam ρ * x) * ys.lam ρ) x :=
        ((hT1.differentiable one_ne_zero _).hasDerivAt).comp x hlam_d
      have hpf_x := (hprof_d p.1.1 hβ₃_lt.le ν (hνI Φ) x).1
      have hpw_x := (hprof_d p.1.1 hβ₃_lt.le ν (hνI Φ) x).2.2.1
      have hVu_x := hχ_x.mul (((hF_x.const_mul (ys.q * ν)).sub hpf_x))
      have hVv_x := hχ_x.mul (((((hT_x.sub_const (ys.Theta ρ)).const_mul ys.q).sub hpw_x).add_const ys.Wh))
      constructor
      · have hdv : DV.1 x = -(x * deriv (ys.cutVu ν ρ χ (F θ.1)) x) := rfl
        have hderiv : deriv (ys.cutVu ν ρ χ (F θ.1)) x =
            deriv χ (ys.lam ρ * x) * ys.lam ρ * (ys.q * ν * F θ.1 p.1.2.2.2 (ys.lam ρ * x) - profF ν p.1.1 x) +
            χ (ys.lam ρ * x) * (ys.q * ν * (deriv (F θ.1 p.1.2.2.2) (ys.lam ρ * x) * ys.lam ρ) - profF' ν p.1.1 x) :=
          hVu_x.deriv
        have hFa1 : Fa.1 x = -(x * profF' ν p.1.1 x) := by unfold Fa refFaU; rfl
        rw [hdv, hderiv, hFa1, hst0]
        dsimp only [ys, chartStOf, ChartState.rawZu]
        ring
      · have hdv : DV.2 x = -(x * deriv (ys.cutVv ν ρ χ (T θ.1)) x) := rfl
        have hderiv : deriv (ys.cutVv ν ρ χ (T θ.1)) x =
            deriv χ (ys.lam ρ * x) * ys.lam ρ * (ys.q * (T θ.1 p.1.2.2.2 (ys.lam ρ * x) - ys.Theta ρ) - profW ν p.1.1 x + ys.Wh) +
            χ (ys.lam ρ * x) * (ys.q * (deriv (T θ.1 p.1.2.2.2) (ys.lam ρ * x) * ys.lam ρ) - profW' ν p.1.1 x) := by
          have heq_f : (fun y => χ (ys.lam ρ * y) * (ys.q * (T θ.1 p.1.2.2.2 (ys.lam ρ * y) - ys.Theta ρ) - profW ν p.1.1 y + ys.Wh)) =
              ys.cutVv ν ρ χ (T θ.1) := by funext y; rfl
          have hd := (hVv_x.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq_f.symm)).deriv
          simpa only [Pi.sub_apply, sub_zero, add_zero] using hd
        have hFa2 : Fa.2 x = -(x * profW' ν p.1.1 x) - 2 := by unfold Fa refFaV; rfl
        rw [hdv, hderiv, hFa2, hst0]
        dsimp only [ys, chartStOf, ChartState.rawZv]
        ring
  obtain ⟨dVu, dVv, jVu, jVv, hsupp, hpt_d⟩ := j_pair
  have dV := Exact.hasDerivAt_toX2
    (jVu.curve isOpen_ball (mem_ball_self zero_lt_one) (hsupp.mono fun t ht x hx => (ht x hx).1) ha).1
    (jVv.curve isOpen_ball (mem_ball_self zero_lt_one) (hsupp.mono fun t ht x hx => (ht x hx).2) ha).1
  have hdb : HasDerivAt (fun t => (stT t).b) (1 + 2 * ys.b) 0 := by
    have h1 : HasDerivAt (fun t => 2 * (p.2 + t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2).const_mul 2
    refine ((h1.exp.sub_const 1).div_const 2).congr_deriv ?_
    change Real.exp (2 * (p.2 + 0)) * 2 / 2 = 1 + 2 * ((Real.exp (2 * p.2) - 1) / 2)
    ring
  have dU := dV.add (Exact.hasDerivAt_ofReal_smul hdb (hasDerivAt_const (0 : ℝ) (toX2 a Fa.1 Fa.2)))
  obtain ⟨mFa1, mFa2, -, -⟩ := hFa_m p.1.1 hβ₂_lt a ha
  -- Show `toX2 a (augUu t) (augUv t) = toX2 a (cutVu t) (cutVv t) + b(t) • toX2 a Fa.1 Fa.2` near `0`
  have hev_U : (fun t => toX2 a ((stT t).augUu ν ρ χ (F θ.1)) ((stT t).augUv ν ρ χ (T θ.1))) =ᶠ[𝓝 (0 : ℝ)]
      fun t => toX2 a ((stT t).cutVu ν ρ χ (F θ.1)) ((stT t).cutVv ν ρ χ (T θ.1)) +
        ((stT t).b : ℂ) • toX2 a Fa.1 Fa.2 := by
    filter_upwards [hsupp, ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht htb
    have m1 := (jVu.memLp htb (fun x hx => (ht x hx).1) ha).1
    have m2 := (jVv.memLp htb (fun x hx => (ht x hx).2) ha).1
    exact Exact.toX2_add_smul (stT t).b m1 m2 mFa1 mFa2
  -- Show `DV, G1, Fa` are `MemLp a` and identify the derivative `toX2 a (dVu 0) (dVv 0) + (1 + 2 b) • toX2 a Fa`
  have mdVu0 := (jVu.memLp (mem_ball_self zero_lt_one) (fun x hx => (hsupp.self_of_nhds x hx).1) ha).2
  have mdVv0 := (jVv.memLp (mem_ball_self zero_lt_one) (fun x hx => (hsupp.self_of_nhds x hx).2) ha).2
  have hχ_bdd : ∀ x, |χ (ys.lam ρ * x)| ≤ 1 := fun x => by
    have := hχ.2.2.1 (ys.lam ρ * x); rw [abs_le]; exact ⟨by linarith [this.1], this.2⟩
  have hχ_cont : Continuous (fun x => ((χ (ys.lam ρ * x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hχ1.continuous.comp (continuous_const.mul continuous_id))
  have hχFa1 : MemLp (fun x => ((χ (ys.lam ρ * x) * Fa.1 x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((χ (ys.lam ρ * x) * Fa.1 x : ℝ) : ℂ)) =
        fun x => ((χ (ys.lam ρ * x) : ℝ) : ℂ) * ((Fa.1 x : ℝ) : ℂ) := by funext x; push_cast; rfl
    rw [heq]
    have hm_norm : MemLp (fun x => ‖((Fa.1 x : ℝ) : ℂ)‖) 2 (ouMeasure a) := mFa1.norm
    refine hm_norm.mono' (hχ_cont.aestronglyMeasurable.mul mFa1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bdd x)
  have hχFa2 : MemLp (fun x => ((χ (ys.lam ρ * x) * Fa.2 x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((χ (ys.lam ρ * x) * Fa.2 x : ℝ) : ℂ)) =
        fun x => ((χ (ys.lam ρ * x) : ℝ) : ℂ) * ((Fa.2 x : ℝ) : ℂ) := by funext x; push_cast; rfl
    rw [heq]
    have hm_norm : MemLp (fun x => ‖((Fa.2 x : ℝ) : ℂ)‖) 2 (ouMeasure a) := mFa2.norm
    refine hm_norm.mono' (hχ_cont.aestronglyMeasurable.mul mFa2.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bdd x)
  have mG1_1 : MemLp (fun x => (G1.1 x : ℂ)) 2 (ouMeasure a) := by
    refine (Exact.memLp_add_mul (-1) mFa1 hχFa1).ae_eq (ae_of_all _ fun x => ?_)
    congr 1; dsimp only [G1]; ring
  have mG1_2 : MemLp (fun x => (G1.2 x : ℂ)) 2 (ouMeasure a) := by
    refine (Exact.memLp_add_mul (-1) mFa2 hχFa2).ae_eq (ae_of_all _ fun x => ?_)
    congr 1; dsimp only [G1]; ring
  have mDV1 : MemLp (fun x => (DV.1 x : ℂ)) 2 (ouMeasure a) := by
    refine ((Exact.memLp_add_mul 1 mdVu0 hχFa1).neg).ae_eq ((PF.ae_pos_ouMeasure a).mono fun x hx => ?_)
    rw [Pi.neg_apply, ← Complex.ofReal_neg]; congr 1; linarith [(hpt_d x hx).1]
  have mDV2 : MemLp (fun x => (DV.2 x : ℂ)) 2 (ouMeasure a) := by
    refine ((Exact.memLp_add_mul 1 mdVv0 hχFa2).neg).ae_eq ((PF.ae_pos_ouMeasure a).mono fun x hx => ?_)
    rw [Pi.neg_apply, ← Complex.ofReal_neg]; congr 1; linarith [(hpt_d x hx).2]
  -- Algebraic identity in `H2Space a`:
  -- `toX2 a (dVu 0) (dVv 0) + (1 + 2 b) • toX2 a Fa = toX2 a (-DV + G1 + 2 b Fa) = -toX2 a DV + toX2 a G1 + (2 b) • toX2 a Fa`
  have mnegDV1 : MemLp (fun x => ((-DV.1 x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    mDV1.neg.ae_eq (ae_of_all _ fun _ => by simp)
  have mnegDV2 : MemLp (fun x => ((-DV.2 x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    mDV2.neg.ae_eq (ae_of_all _ fun _ => by simp)
  have m_comb1 := Exact.memLp_add_mul 1 mnegDV1 mG1_1
  have m_comb2 := Exact.memLp_add_mul 1 mnegDV2 mG1_2
  have hX2_lin : toX2 a (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
      (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) =
      -toX2 a DV.1 DV.2 + toX2 a G1.1 G1.2 + ((2 * ys.b : ℝ) : ℂ) • toX2 a Fa.1 Fa.2 := by
    have h1 := Exact.toX2_add_smul (2 * ys.b) m_comb1 m_comb2 mFa1 mFa2
    have h2 := Exact.toX2_add_smul 1 mnegDV1 mnegDV2 mG1_1 mG1_2
    simp only [one_mul, Complex.ofReal_one, one_smul] at h1 h2
    have hneg : toX2 a (fun x => -DV.1 x) (fun x => -DV.2 x) = -toX2 a DV.1 DV.2 := by
      have h0 : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a) := MemLp.zero
      have h0' : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by convert h0 using 1
      have hs := Exact.toX2_add_smul (-1) h0' h0' mDV1 mDV2
      have hz : toX2 a (fun _ => 0) (fun _ => 0) = 0 :=
        Prod.ext (by show R10.toLpOU a (0 : ℝ → ℂ) = 0; rw [R10.toLpOU_eq_of_memLp h0]; exact MemLp.toLp_zero h0)
          (by show R10.toLpOU a (0 : ℝ → ℂ) = 0; rw [R10.toLpOU_eq_of_memLp h0]; exact MemLp.toLp_zero h0)
      rw [hz, zero_add] at hs
      simpa using hs
    rw [h1, h2, hneg]
  have hX2_eq_deriv : toX2 a (dVu 0) (dVv 0) +
      (((stT 0).b : ℂ) • (0 : H2Space a) + ((1 + 2 * ys.b : ℝ) : ℂ) • toX2 a Fa.1 Fa.2) =
      toX2 a (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
        (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) := by
    rw [smul_zero, zero_add]
    have h1 := Exact.toX2_add_smul (1 + 2 * ys.b) mdVu0 mdVv0 mFa1 mFa2
    rw [← h1]
    refine Prod.ext (FimiRed.toLpOU_congr ((PF.ae_pos_ouMeasure a).mono fun x hx => ?_))
      (FimiRed.toLpOU_congr ((PF.ae_pos_ouMeasure a).mono fun x hx => ?_))
    · dsimp only; congr 1; rw [(hpt_d x hx).1]; dsimp only [G1, Fa]; ring
    · dsimp only; congr 1; rw [(hpt_d x hx).2]; dsimp only [G1, Fa]; ring
  -- Apply fixed CLM `σCLM` to `dU` and match with `hd_phase`!
  let σCLM : H2Space a →L[ℂ] ℂ :=
    ((S.pinCoeff .weak : ℝ) : ℂ) • S.psi .weak + ((S.pinCoeff .amp : ℝ) : ℂ) • S.psi .amp
  have hσ_re : ∀ u v : ℝ → ℝ, (σCLM (toX2 a u v)).re = S.sigmaFn u v := fun u v => by
    dsimp only [σCLM]
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have hd_U_fin : HasDerivAt (fun t => toX2 a ((stT t).augUu ν ρ χ (F θ.1)) ((stT t).augUv ν ρ χ (T θ.1)))
      (toX2 a (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
        (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x)) 0 :=
    (dU.congr_of_eventuallyEq hev_U).congr_deriv hX2_eq_deriv
  have hd_sig_raw : HasDerivAt (fun t => sigmaExt θ (p.1, p.2 + t))
      (S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
        (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x)) 0 := by
    have h1 : HasDerivAt
        (fun t : ℝ => (σCLM (toX2 a ((stT t).augUu ν ρ χ (F θ.1)) ((stT t).augUv ν ρ χ (T θ.1)))).re)
        ((σCLM (toX2 a (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
          (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x))).re) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (Exact.hasDerivAt_clm_const (T := σCLM) hd_U_fin)
    have heq_fn : (fun t : ℝ => (σCLM (toX2 a ((stT t).augUu ν ρ χ (F θ.1)) ((stT t).augUv ν ρ χ (T θ.1)))).re) =
        fun t => sigmaExt θ (p.1, p.2 + t) := by
      funext t
      rw [hσ_re]
      unfold sigmaExt chartReflOf sigmaRaw
      rw [ite_eq_left hτ0, dite_eq_left hβ]
    rw [heq_fn, hσ_re] at h1
    exact h1
  refine ⟨hd_phase.unique hd_sig_raw, ?_⟩
  rw [← hσ_re, hX2_lin, map_add, map_add, map_neg, map_smul, Complex.add_re, Complex.add_re,
    Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul, hσ_re, hσ_re, hσ_re]

/-- **Headline M7.2 (`FinalData`)**: exact `∂_h (σ(U))` identity (`Need.ChartInputs` 2b). -/
theorem chart_sigma_dPhase_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ChartSigmaDPhaseProp Φ.PF :=
  chart_sigma_dPhase_pack (SmoothPack.ofFinal Φ)

/-! ### 6. Headline M7.3: `Need.ContInputs` Parts (1) and (2) -/

/-- Specification of M7.3 Part (1) (`Need.ContInputs` 1 on `Ioi βM`). -/
def ContInputsPart1Prop {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ βM : ℝ, max βmin 1 ≤ βM ∧
    ContinuousOn (refA ν) (Ioi βM) ∧
    ContinuousOn (refP ν) (Ioi βM) ∧
    (∀ (C : CutsData), ∀ β > βM, 0 < refA ν β ∧ 1 ≤ refP ν β ∧ 0 ≤ cutPoint C.M (refP ν β)) ∧
    (∀ j ∈ frameModes,
      ContinuousOn (fun β => if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff j else 0) (Ioi βM) ∧
      ContDiffOn ℝ 1 (fun β => if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff j else 0) (Ioi βM))

/-- **M7.3 Part (1) (`SmoothPack`)**: scalar profile & frame pin-coefficient regularity on `Ioi βM`. -/
theorem cont_inputs_part1_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ContInputsPart1Prop Φ.PF := by
  obtain ⟨β₁, hA_c1, -, hP_c1, -⟩ := scalars_C1 (hνI Φ)
  obtain ⟨β₂, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₃, _, hpinC⟩ := pinCoeff_contDiffOn Φ
  let βM := max (max βmin 1) (max (max β₁ β₂) (max β₃ (|innerC0| + 2)))
  have h1_le : β₁ ≤ βM := (le_max_left β₁ β₂).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2_le : β₂ ≤ βM := (le_max_right β₁ β₂).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h3_le : β₃ ≤ βM := (le_max_left β₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc_le : |innerC0| + 2 ≤ βM := (le_max_right β₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨βM, le_max_left _ _,
    hA_c1.continuousOn.mono fun β hβ => lt_of_le_of_lt h1_le hβ,
    hP_c1.continuousOn.mono fun β hβ => lt_of_le_of_lt h1_le hβ,
    fun C β hβ => ?_, fun j _ => ?_⟩
  · have hβ2 : β₂ < β := lt_of_le_of_lt h2_le hβ
    have hβc : |innerC0| + 2 < β := lt_of_le_of_lt hc_le hβ
    have hfac := hcf β hβ2.le ν (hνI Φ)
    have ha50 : (50000 : ℝ) ≤ refA ν β := hfac.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := hfac.hPb
    have hPgeβ : β ≤ refP ν β := hfac.hPβ
    have hβ0 : 0 < β := by linarith [abs_nonneg innerC0]
    have hPpos : 0 < refP ν β := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    unfold cutPoint
    have hlogP : 0 ≤ Real.log (refP ν β) := Real.log_nonneg (by linarith)
    have hCM : 0 ≤ C.M * Real.log (refP ν β) := mul_nonneg C.hM_pos.le hlogP
    have hic : innerC0 ≤ refP ν β := by linarith [le_abs_self innerC0]
    have hdiv : -1 ≤ (C.M * Real.log (refP ν β) - innerC0) / refP ν β := by
      rw [le_div_iff₀ hPpos]; linarith
    linarith
  · have hcd := (hpinC j).mono fun β (hβ : β ∈ Ioi βM) => lt_of_le_of_lt h3_le hβ
    exact ⟨hcd.continuousOn, hcd⟩

/-- **Headline M7.3 Part (1) (`FinalData`)**. -/
theorem cont_inputs_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ContInputsPart1Prop Φ.PF :=
  cont_inputs_part1_pack (SmoothPack.ofFinal Φ)

/-- Specification of M7.3 Part (2) (`Need.ContInputs` 2a, 2b, 2c). -/
def ContInputsPart2Prop {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ βM : ℝ, max βmin 1 ≤ βM ∧
    ∀ {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {βch K₀ : ℝ}
      {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax smax : (Fin 4 → ℝ) → EReal}
      {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ} {y : (Fin 4 → ℝ) → ChartTraj},
      2 ≤ ρ → IsPhysCutoff C.R χ → βM < βch → 0 < K₀ →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
      let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
        {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
      (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
      (∀ θ ∈ cube 4, ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ →
        calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ) →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset →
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

/-- Helper for M7.3 Part (2): `S.sigmaFn (u p) (v p)` is continuous on `Dset` whenever `(u, v)` are
jointly continuous on `Dset ×ˢ Ici 0` with local polynomial envelopes on `Dset`. -/
private theorem cont_inputs_part2_sigma_cont {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (Φ : SmoothPack ν wPin βmin) {β₅ : ℝ}
    (hpinC : ∀ i : ModeIdx,
      ContDiffOn ℝ 1 (fun β => if h : βmin ≤ β then (Φ.PF.five β h).pinCoeff i else 0) (Ioi β₅))
    {Dset : Set ((Fin 4 → ℝ) × ℝ)} {y : (Fin 4 → ℝ) → ChartTraj}
    (hcβ : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset)
    (hβ_gt : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 ∧ Φ.modes.βs < (y p.1).β p.2 ∧ β₅ < (y p.1).β p.2)
    (u v : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ)
    (hcu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => u q.1 q.2) (Dset ×ˢ Ici 0))
    (hcv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => v q.1 q.2) (Dset ×ˢ Ici 0))
    (hloc : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (M : ℝ) (k : ℕ), ∀ p ∈ U, ∀ x ≥ 0,
      |u p x| + |v p x| ≤ M * (1 + x) ^ k) :
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).sigmaFn (u p) (v p) else 0) Dset := by
  intro p₀ hp₀
  have hβ₀_gt := hβ_gt p₀ hp₀
  have h₀ : βmin ≤ (y p₀.1).β p₀.2 := hβ₀_gt.1
  have hbs₀ : Φ.modes.βs < (y p₀.1).β p₀.2 := hβ₀_gt.2.1
  let a₀ := refA ν ((y p₀.1).β p₀.2)
  have ha₀ : 0 < a₀ := (Φ.PF.coupled ((y p₀.1).β p₀.2) h₀).ha
  obtain ⟨U, hU_mem, M, k, hM⟩ := hloc p₀ hp₀
  have hmeas_U : ∀ p ∈ U ∩ Dset, Measurable (fun x => if 0 ≤ x then u p x else 0) ∧
      Measurable (fun x => if 0 ≤ x then v p x else 0) := fun p hp => by
    have hcu_p : ContinuousOn (u p) (Ici 0) :=
      hcu.comp (f := fun x : ℝ => (p, x)) (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hp.2, hx⟩
    have hcv_p : ContinuousOn (v p) (Ici 0) :=
      hcv.comp (f := fun x : ℝ => (p, x)) (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hp.2, hx⟩
    have hu_eq : (fun x : ℝ => if 0 ≤ x then u p x else 0) = fun x => if x ∈ Ici (0 : ℝ) then u p (max x 0) else 0 := by
      funext x; by_cases hx : 0 ≤ x <;> simp [hx]
    have hv_eq : (fun x : ℝ => if 0 ≤ x then v p x else 0) = fun x => if x ∈ Ici (0 : ℝ) then v p (max x 0) else 0 := by
      funext x; by_cases hx : 0 ≤ x <;> simp [hx]
    rw [hu_eq, hv_eq]
    exact ⟨((hcu_p.comp_continuous (continuous_id.max continuous_const) fun x => show 0 ≤ max x 0 from le_max_right _ _).measurable).ite
        measurableSet_Ici measurable_const,
      ((hcv_p.comp_continuous (continuous_id.max continuous_const) fun x => show 0 ≤ max x 0 from le_max_right _ _).measurable).ite
        measurableSet_Ici measurable_const⟩
  let u' : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ := fun p x => if 0 ≤ x then u p x else 0
  let v' : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ := fun p x => if 0 ≤ x then v p x else 0
  have hX2_lim : Tendsto (fun p => toX2 a₀ (u' p) (v' p)) (𝓝[Dset] p₀) (𝓝 (toX2 a₀ (u' p₀) (v' p₀))) := by
    refine toX2_tendsto_of_poly ha₀ k
      (Filter.mem_of_superset (Filter.inter_mem hU_mem self_mem_nhdsWithin) hmeas_U)
      (hmeas_U p₀ ⟨mem_of_mem_nhdsWithin hp₀ hU_mem, hp₀⟩)
      (fun x hx => by
        have h1 : Tendsto (fun p : (Fin 4 → ℝ) × ℝ => u p x) (𝓝[Dset] p₀) (𝓝 (u p₀ x)) :=
          (hcu.comp (f := fun p : (Fin 4 → ℝ) × ℝ => (p, x))
            (continuous_id.prodMk continuous_const).continuousOn fun p hp => ⟨hp, hx⟩) p₀ hp₀
        have h2 : Tendsto (fun p : (Fin 4 → ℝ) × ℝ => v p x) (𝓝[Dset] p₀) (𝓝 (v p₀ x)) :=
          (hcv.comp (f := fun p : (Fin 4 → ℝ) × ℝ => (p, x))
            (continuous_id.prodMk continuous_const).continuousOn fun p hp => ⟨hp, hx⟩) p₀ hp₀
        exact ⟨by dsimp only [u']; simpa only [ite_eq_left hx] using h1,
          by dsimp only [v']; simpa only [ite_eq_left hx] using h2⟩)
      (Filter.mem_of_superset hU_mem fun p hp x hx => by dsimp only [u', v']; rw [ite_eq_left hx, ite_eq_left hx]; exact hM p hp x hx)
      (fun x hx => by dsimp only [u', v']; rw [ite_eq_left hx, ite_eq_left hx]; exact hM p₀ (mem_of_mem_nhdsWithin hp₀ hU_mem) x hx)
  have hpsi_lim : ∀ i : ModeIdx, ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).psiFn i (u p) (v p) else 0) Dset p₀ := by
    intro i
    have hβ_lim : Tendsto (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) (𝓝[Dset] p₀) (𝓝 ((y p₀.1).β p₀.2)) :=
      hcβ p₀ hp₀
    have hΨ_lim := ((Φ.modes.Ψ_C1 i ((y p₀.1).β p₀.2) h₀ hbs₀).continuousAt.tendsto).comp hβ_lim
    have happ_lim := (Complex.continuous_re.tendsto _).comp
      (((isBoundedBilinearMap_apply (𝕜 := ℂ)).continuous.tendsto _).comp (hΨ_lim.prodMk_nhds hX2_lim))
    have heq_p : ∀ p ∈ U ∩ Dset, ∀ (hβp : βmin ≤ (y p.1).β p.2),
        (∀ (U₀ : H2Space a₀) (U' : H2Space (refA ν ((y p.1).β p.2))), SameFn U₀ U' →
          Φ.modes.Ψ i ((y p₀.1).β p₀.2) h₀ ((y p.1).β p.2) U₀ =
            ((Φ.modes.g i ((y p.1).β p.2) : ℂ)⁻¹) * (Φ.PF.five ((y p.1).β p.2) hβp).psi i U') →
        (Φ.PF.five ((y p.1).β p.2) hβp).psiFn i (u p) (v p) =
          (Φ.modes.Ψ i ((y p₀.1).β p₀.2) h₀ ((y p.1).β p.2) (toX2 a₀ (u' p) (v' p))).re := by
      intro p hp hβp hrep
      have hap : 0 < refA ν ((y p.1).β p.2) := (Φ.PF.coupled ((y p.1).β p.2) hβp).ha
      obtain ⟨hmu', hmv'⟩ := hmeas_U p hp
      have m0u := memLp_of_poly_meas ha₀ k hmu' fun x hx => by
        simpa [u', hx] using (le_add_of_nonneg_right (abs_nonneg _)).trans (hM p hp.1 x hx)
      have m0v := memLp_of_poly_meas ha₀ k hmv' fun x hx => by
        simpa [v', hx] using (le_add_of_nonneg_left (abs_nonneg _)).trans (hM p hp.1 x hx)
      have mpu := memLp_of_poly_meas hap k hmu' fun x hx => by
        simpa [u', hx] using (le_add_of_nonneg_right (abs_nonneg _)).trans (hM p hp.1 x hx)
      have mpv := memLp_of_poly_meas hap k hmv' fun x hx => by
        simpa [v', hx] using (le_add_of_nonneg_left (abs_nonneg _)).trans (hM p hp.1 x hx)
      have hrep' := hrep _ _ (sameFn_toX2 m0u m0v mpu mpv)
      rw [Φ.modes_g i _, Complex.ofReal_one, inv_one, one_mul] at hrep'
      have hcongr_toX2 : toX2 (refA ν ((y p.1).β p.2)) (u' p) (v' p) =
          toX2 (refA ν ((y p.1).β p.2)) (u p) (v p) :=
        Prod.ext (FimiRed.toLpOU_congr ((PF.ae_pos_ouMeasure _).mono fun x hx => by simp [u', hx.le]))
          (FimiRed.toLpOU_congr ((PF.ae_pos_ouMeasure _).mono fun x hx => by simp [v', hx.le]))
      rw [hcongr_toX2] at hrep'
      show ((Φ.PF.five ((y p.1).β p.2) hβp).psi i (toX2 (refA ν ((y p.1).β p.2)) (u p) (v p))).re = _
      rw [← hrep']
    have hself := heq_p p₀ ⟨mem_of_mem_nhdsWithin hp₀ hU_mem, hp₀⟩ h₀
      ((Φ.modes.Ψ_rep i ((y p₀.1).β p₀.2) h₀ hbs₀).self_of_nhds h₀)
    rw [ContinuousWithinAt, dite_eq_left h₀, hself]
    refine happ_lim.congr' ?_
    filter_upwards [hβ_lim.eventually (Φ.modes.Ψ_rep i ((y p₀.1).β p₀.2) h₀ hbs₀),
      hU_mem, self_mem_nhdsWithin] with p qrep hpU hpD
    have hβp := (hβ_gt p hpD).1
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hβp, heq_p p ⟨hpU, hpD⟩ hβp (qrep hβp)]
  have hcw : ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).pinCoeff .weak else 0) Dset p₀ :=
    ((hpinC .weak).continuousOn.comp hcβ fun p hp => (hβ_gt p hp).2.2) p₀ hp₀
  have hca : ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).pinCoeff .amp else 0) Dset p₀ :=
    ((hpinC .amp).continuousOn.comp hcβ fun p hp => (hβ_gt p hp).2.2) p₀ hp₀
  refine ((hcw.mul (hpsi_lim .weak)).add (hca.mul (hpsi_lim .amp))).congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun p hp => ?_) ?_
  · have hβp := (hβ_gt p hp).1
    simp only [Pi.add_apply, Pi.mul_apply, dite_eq_left hβp]; rfl
  · simp only [Pi.add_apply, Pi.mul_apply, dite_eq_left h₀]; rfl

/-- Helper for M7.3 Part (2c-C1): `ContDiffOn ℝ 1` in `s` on `J` for `(y θ).β`, `modeQ i`,
`psiFn j remR`, and `fastZf`. -/
private theorem cont_inputs_part2_C1_s {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {βch K₀ β₉ : ℝ} {τmax smax : (Fin 4 → ℝ) → EReal}
    {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ} {y : (Fin 4 → ℝ) → ChartTraj}
    (hρ : 2 ≤ ρ) (hK₀ : 0 < K₀)
    (hβ_split : ∀ β, βch < β → βmin ≤ β ∧ 1 < β ∧ β₉ < β)
    (hA_c1 : ContDiffOn ℝ 1 (refA ν) (Ioi β₉))
    (hμ_c1 : ContDiffOn ℝ 1 (refMu ν) (Ioi β₉))
    (hmodeQ_ext : ∀ i : ModeIdx, ∀ θ : ParamTheta,
      ContDiffOn ℝ 1
        (chartReflOf (fun θ' p => if hβ : βmin ≤ p.1.1 then
          (chartStOf p).modeQ PF ρ χ (F θ'.1) (T θ'.1) hβ i else 0) θ)
        {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧
             (-1 / 4 : ℝ) < p.2 ∧ p.2 < (1 / 4 : ℝ) ∧ ((|p.1.2.2.2| : ℝ) : EReal) < τmax θ.1})
    (hremPsi_ext : ∀ j : ModeIdx, ∀ θ : ParamTheta,
      ContDiffOn ℝ 1
        (chartReflOf (fun θ' p => if hβ : βmin ≤ p.1.1 then
          (PF.five p.1.1 hβ).psiFn j
            ((chartStOf p).remRu PF ρ χ (F θ'.1) (T θ'.1) hβ)
            ((chartStOf p).remRv PF ρ χ (F θ'.1) (T θ'.1) hβ) else 0) θ)
        {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧
             (-1 / 4 : ℝ) < p.2 ∧ p.2 < (1 / 4 : ℝ) ∧ ((|p.1.2.2.2| : ℝ) : EReal) < τmax θ.1})
    (htraj : ∀ θ ∈ cube 4,
      (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 {s | 0 ≤ s ∧ (s : EReal) < smax θ})
    (hdenom : ∀ θ ∈ cube 4, ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ →
      calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ)
    (hcdk : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2)
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}) :
    ∀ θ ∈ cube 4,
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
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J := by
  intro θ hθ J
  by_cases hJne : J.Nonempty
  · obtain ⟨s_ex, hs_ex0, hs_exlt⟩ := hJne
    have hJ_uniq : UniqueDiffOn ℝ J := fun s hs => by
      have heq : J = Ici (0 : ℝ) ∩ {t : ℝ | (t : EReal) < smax θ} := by ext t; simp [J]
      rw [heq]
      exact (uniqueDiffOn_Ici (0 : ℝ) s hs.1).inter
        ((isOpen_Iio.preimage continuous_coe_real_ereal).mem_nhds hs.2)
    obtain ⟨⟨hdomJ, _, hcβJ, hcKJ, hchJ, hckJ, hcτJ, hdβJ, hdKJ, _, hdkJ, hdτJ, _, _⟩, hcdhJ⟩ := htraj θ hθ
    have hρ0 : (0 : ℝ) < (ρ : ℝ) := by
      have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
      linarith
    have hβJ_gt : ∀ s ∈ J, βch < (y θ).β s := fun s hs => (hdomJ s hs).1
    have hKposJ : ∀ s ∈ J, 0 < (y θ).K s := fun s hs => lt_trans (by positivity) (hdomJ s hs).2.1
    have hA_J : ContinuousOn (fun s => refA ν ((y θ).β s)) J :=
      hA_c1.continuousOn.comp hcβJ fun s hs => (hβ_split _ (hβJ_gt s hs)).2.2
    have hμ_J : ContinuousOn (fun s => refMu ν ((y θ).β s)) J :=
      hμ_c1.continuousOn.comp hcβJ fun s hs => (hβ_split _ (hβJ_gt s hs)).2.2
    have hAexp_J : ContinuousOn (fun s => ((y θ).state s).A) J :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hchJ)
    have hBJ : ContinuousOn (fun s => ((y θ).state s).B ρ) J := by
      unfold ChartState.B chartB
      have hdiv : ContinuousOn (fun s => (y θ).β s / ((ρ : ℝ) * (y θ).K s)) J :=
        hcβJ.div (continuousOn_const.mul hcKJ) fun s hs => (mul_pos hρ0 (hKposJ s hs)).ne'
      refine hdiv.rpow_const fun s hs => Or.inl ?_
      exact (div_pos (lt_trans zero_lt_one (hβ_split _ (hβJ_gt s hs)).2.1) (mul_pos hρ0 (hKposJ s hs))).ne'
    have hlogβJ : ContinuousOn (fun s => Real.log ((y θ).β s)) J :=
      hcβJ.log fun s hs => (lt_trans zero_lt_one (hβ_split _ (hβJ_gt s hs)).2.1).ne'
    have hWdotJ : ContinuousOn (fun s => calWdot ((y θ).β s)) J := by
      unfold calWdot
      exact continuousOn_const.add (continuousOn_const.div hlogβJ fun s hs =>
        (Real.log_pos (hβ_split _ (hβJ_gt s hs)).2.1).ne')
    have hWJ : ContinuousOn (fun s => calW ((y θ).β s)) J := by
      unfold calW
      exact (continuousOn_const.mul hlogβJ).add
        (continuousOn_const.mul (hlogβJ.log fun s hs => (Real.log_pos (hβ_split _ (hβJ_gt s hs)).2.1).ne'))
    have hcdβJ : ContDiffOn ℝ 1 (y θ).β J := by
      rw [contDiffOn_one_iff_derivWithin hJ_uniq]
      refine ⟨fun s hs => (hdβJ s hs).differentiableWithinAt, ?_⟩
      have hphiβ_c : ContinuousOn (fun s => ((y θ).state s).phiBeta ν ρ) J := by
        unfold ChartState.phiBeta ChartState.speedE chartSpeed ChartState.a ChartState.mu
        refine hcβJ.mul ((hAexp_J.mul (((continuousOn_const (c := (2 : ℝ))).mul hA_J).sub
          (((continuousOn_const (c := pExp ρ)).mul hBJ).mul hμ_J))).div
          (((continuousOn_const (c := pExp ρ)).mul hBJ).sub hWdotJ) fun s hs => ?_)
        exact (sub_pos.mpr (hdenom θ hθ s hs.1 hs.2)).ne'
      exact hphiβ_c.congr fun s hs => (hdβJ s hs).derivWithin (hJ_uniq s hs)
    have hcdKJ : ContDiffOn ℝ 1 (y θ).K J := by
      rw [contDiffOn_one_iff_derivWithin hJ_uniq]
      refine ⟨fun s hs => (hdKJ s hs).differentiableWithinAt, ?_⟩
      have hphiK_c : ContinuousOn (fun s => ((y θ).state s).phiK ν) J :=
        ((hAexp_J.mul hμ_J).mul hcKJ).neg
      exact hphiK_c.congr fun s hs => (hdKJ s hs).derivWithin (hJ_uniq s hs)
    have hcdkJ : ContDiffOn ℝ 1 (y θ).k J := by
      rw [contDiffOn_one_iff_derivWithin hJ_uniq]
      refine ⟨fun s hs => (hdkJ s hs (hβ_split _ (hβJ_gt s hs)).1).differentiableWithinAt, ?_⟩
      have hslice : ContinuousOn (fun s => derivWithin (y θ).k (Ici 0) s) J :=
        hcdk.comp (f := fun s : ℝ => (θ, s)) (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨hθ, hs.1, hs.2⟩
      exact hslice.congr fun s hs => ChartTraj.derivWithin_chartDom_eq_Ici hs.1 hs.2
    have hcdτJ : ContDiffOn ℝ 1 (y θ).τ J := by
      rw [contDiffOn_one_iff_derivWithin hJ_uniq]
      refine ⟨fun s hs => (hdτJ s hs).differentiableWithinAt, ?_⟩
      have hphiτ_c : ContinuousOn (fun s => ((y θ).state s).phiTau ρ) J := by
        unfold ChartState.phiTau ChartState.lam
        exact (Real.continuous_exp.comp_continuousOn (((hWJ.sub hBJ).div_const 2).add hchJ)).pow 2
      exact hphiτ_c.congr fun s hs => (hdτJ s hs).derivWithin (hJ_uniq s hs)
    let curveP : ℝ → ChartP := fun s =>
      (((y θ).β s, (y θ).K s, (y θ).k s, (y θ).τ s), (y θ).h s)
    have hcurve_C1 : ContDiffOn ℝ 1 curveP J :=
      (hcdβJ.prodMk (hcdKJ.prodMk (hcdkJ.prodMk hcdτJ))).prodMk hcdhJ
    have hcurve_map : MapsTo curveP J
        {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧
             (-1 / 4 : ℝ) < p.2 ∧ p.2 < (1 / 4 : ℝ) ∧ ((|p.1.2.2.2| : ℝ) : EReal) < τmax θ} := by
      intro s hs
      have hd := hdomJ s hs
      refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, ?_⟩
      show ((|(y θ).τ s| : ℝ) : EReal) < τmax θ
      have hτ0 : 0 ≤ (y θ).τ s := hd.2.2.2.2.2.1
      rw [abs_of_nonneg hτ0]; exact hd.2.2.2.2.2.2
    refine ⟨hcdβJ, fun i _ => ?_, fun j _ => ?_, ?_⟩
    · have hcomp := (hmodeQ_ext i ⟨θ, hθ⟩).comp hcurve_C1 hcurve_map
      exact hcomp.congr fun s hs => by
        dsimp only [Function.comp_apply, chartReflOf, curveP]
        have hτ0 : 0 ≤ (y θ).τ s := (hdomJ s hs).2.2.2.2.2.1
        rw [ite_eq_left hτ0]; rfl
    · have hcomp := (hremPsi_ext j ⟨θ, hθ⟩).comp hcurve_C1 hcurve_map
      exact hcomp.congr fun s hs => by
        dsimp only [Function.comp_apply, chartReflOf, curveP]
        have hτ0 : 0 ≤ (y θ).τ s := (hdomJ s hs).2.2.2.2.2.1
        rw [ite_eq_left hτ0]; rfl
    · have hcomp := (hremPsi_ext .fast ⟨θ, hθ⟩).comp hcurve_C1 hcurve_map
      exact hcomp.congr fun s hs => by
        dsimp only [Function.comp_apply, chartReflOf, curveP]
        have hτ0 : 0 ≤ (y θ).τ s := (hdomJ s hs).2.2.2.2.2.1
        rw [ite_eq_left hτ0]; rfl
  · have hJemp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJne
    rw [hJemp]
    exact ⟨contDiffOn_empty, fun _ _ => contDiffOn_empty, fun _ _ => contDiffOn_empty, contDiffOn_empty⟩

set_option maxHeartbeats 1600000 in
/-- **M7.3 Part (2) (`SmoothPack`)**: along any continuous parametric `IsChartTrajOn'` flow on `Dset`
with `βM < βch`, `0 < K₀`, and non-vanishing denominator `calWdot < pExp ρ * B`, proves ALL clauses of
`Need.ContInputs` (2a, 2b, 2c). -/
theorem cont_inputs_part2_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ContInputsPart2Prop Φ.PF := by
  obtain ⟨β₁, hβ₁, hC1⟩ := chart_fields_C1_pack Φ
  obtain ⟨β₂, hf_j, hf'_j, hw_j, hw'_j⟩ := profile_joint (hνI Φ)
  obtain ⟨_, β₃, -, -, hFaU_j, hFaV_j, -⟩ := scaling_column_C1 (hνI Φ)
  obtain ⟨β₄, hβ₄, hcontM, -⟩ := modes_continuity Φ
  obtain ⟨β₅, hβ₅, hpinC⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₆, hprof_env⟩ := Exact.prof_env (hνI Φ)
  obtain ⟨β₇, hFa_env⟩ := Exact.Fa_env (hνI Φ)
  obtain ⟨Cb, nb, β₈, hCb, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₉, hA_c1, hμ_c1, hP_c1, -⟩ := scalars_C1 (hνI Φ)
  obtain ⟨β₁₀, hprof_d⟩ := profile_derivs
  let βM := max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ β₈)) (max β₉ β₁₀))
  have hβM_ge : max βmin 1 ≤ βM := hβ₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨βM, hβM_ge, ?_⟩
  intro ρ C χ βch K₀ F₀ T₀ τmax smax F T y hρ hχ hβch hK₀ hflow
    Dset htraj hdenom hcβ hcK hch hck hcτ hcdh hcdk
  have hβM_split : ∀ β, βch < β →
      βmin ≤ β ∧ 1 < β ∧ Φ.modes.βs < β ∧ β₁ < β ∧ β₂ < β ∧ β₃ < β ∧ β₄ < β ∧
      β₅ < β ∧ β₆ < β ∧ β₇ < β ∧ β₈ < β ∧ β₉ < β ∧ β₁₀ < β := by
    intro β hβ
    have hlt : βM < β := hβch.trans hβ
    simp only [βM, max_lt_iff] at hlt
    have h1 := hlt.1.1.1
    exact ⟨(le_max_left _ _).trans (hβ₁.trans h1.le), (le_max_right _ _).trans_lt (hβ₁.trans_lt h1),
      hβ₄.trans_lt hlt.1.2.2, h1, hlt.1.1.2, hlt.1.2.1, hlt.1.2.2,
      hlt.2.1.1.1, hlt.2.1.1.2, hlt.2.1.2.1, hlt.2.1.2.2, hlt.2.2.1, hlt.2.2.2⟩
  have hdom_D : ∀ p ∈ Dset, ((y p.1).state p.2).memDomain βch K₀ (τmax p.1) :=
    fun p hp => (htraj p.1 hp.1).1.1 p.2 ⟨hp.2.1, hp.2.2⟩
  have hβ_D : ∀ p ∈ Dset, βch < (y p.1).β p.2 := fun p hp => (hdom_D p hp).1
  have hβmin_D : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 := fun p hp => (hβM_split _ (hβ_D p hp)).1
  have hβ₁_lt : β₁ < βch := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hβch
  obtain ⟨_, _, _, _, _, _, hmodeQ_ext, hremPsi_ext⟩ := hC1 hρ hχ hβ₁_lt hK₀ hflow
  clear hC1
  -- Map `Dset → Ω₀` via `toTheta` and state extraction
  let _ : DecidablePred (· ∈ cube 4) := Classical.decPred _
  let toTheta : (Fin 4 → ℝ) → ParamTheta := fun θ =>
    if h : θ ∈ cube 4 then ⟨θ, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  have htoTheta_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => toTheta p.1) Dset := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
      (fun ⟨p, hp⟩ => hp.1)).congr fun ⟨p, hp⟩ => ?_
    apply Subtype.ext
    dsimp only [toTheta, Set.domRestrict_apply, Function.comp_apply]
    rw [dite_eq_left hp.1]
  let stateP : (Fin 4 → ℝ) × ℝ → ChartP := fun p =>
    (((y p.1).β p.2, (y p.1).K p.2, (y p.1).k p.2, (y p.1).τ p.2), (y p.1).h p.2)
  have hstateP_c : ContinuousOn stateP Dset :=
    (hcβ.prodMk (hcK.prodMk (hck.prodMk hcτ))).prodMk hch
  have htoΩ_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (toTheta p.1, stateP p)) Dset :=
    htoTheta_c.prodMk hstateP_c
  let Ω₀ : Set (ParamTheta × ChartP) :=
    {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
         (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
  have htoΩ_m : MapsTo (fun p : (Fin 4 → ℝ) × ℝ => (toTheta p.1, stateP p)) Dset Ω₀ := by
    intro p hp
    have hd := hdom_D p hp
    refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, ?_⟩
    show ((|(y p.1).τ p.2| : ℝ) : EReal) < τmax (toTheta p.1).1
    have hτ0 : 0 ≤ (y p.1).τ p.2 := hd.2.2.2.2.2.1
    rw [abs_of_nonneg hτ0]
    have hθeq : (toTheta p.1).1 = p.1 := by dsimp only [toTheta]; rw [dite_eq_left hp.1]
    rw [hθeq]
    exact hd.2.2.2.2.2.2
  -- (2c-cont) Continuity of `modeQ i`, `psiFn j remR`, `fastZf` on `Dset` directly from `chart_fields_C1_pack`!
  have hQ_cont : ∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβ i else 0) Dset := by
    intro i
    have hcomp := (hmodeQ_ext i).1.comp htoΩ_c htoΩ_m
    refine hcomp.congr fun p hp => ?_
    have hτ0 : 0 ≤ (y p.1).τ p.2 := (hdom_D p hp).2.2.2.2.2.1
    have hθeq : (toTheta p.1).1 = p.1 := by dsimp only [toTheta]; rw [dite_eq_left hp.1]
    dsimp only [Function.comp_apply, chartReflOf, stateP]
    rw [ite_eq_left hτ0, hθeq]
    rfl
  have hRemPsi_cont : ∀ j : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        (Φ.PF.five ((y p.1).β p.2) hβ).psiFn j
          (((y p.1).state p.2).remRu Φ.PF ρ χ (F p.1) (T p.1) hβ)
          (((y p.1).state p.2).remRv Φ.PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset := by
    intro j
    have hcomp := (hremPsi_ext j).1.comp htoΩ_c htoΩ_m
    refine hcomp.congr fun p hp => ?_
    have hτ0 : 0 ≤ (y p.1).τ p.2 := (hdom_D p hp).2.2.2.2.2.1
    have hθeq : (toTheta p.1).1 = p.1 := by dsimp only [toTheta]; rw [dite_eq_left hp.1]
    dsimp only [Function.comp_apply, chartReflOf, stateP]
    rw [ite_eq_left hτ0, hθeq]
    rfl
  -- Basic continuous chart scalars on `Dset`
  have hsc := chart_scalars_C1_P hρ
  have hstateP_Usc : MapsTo stateP Dset {p : ChartP | 1 < p.1.1 ∧ 0 < p.1.2.1} := fun p hp =>
    ⟨(hβM_split _ (hβ_D p hp)).2.1, lt_trans (by positivity) (hdom_D p hp).2.1⟩
  have hcq_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).q) Dset := by
    have h := hsc.1.continuousOn.comp hstateP_c hstateP_Usc
    exact h.congr fun _ _ => rfl
  have hcΘ_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).Theta ρ) Dset := by
    have h := hsc.2.1.continuousOn.comp hstateP_c hstateP_Usc
    exact h.congr fun _ _ => rfl
  have hcWh_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).Wh) Dset := by
    have h := hsc.2.2.1.continuousOn.comp hstateP_c hstateP_Usc
    exact h.congr fun _ _ => rfl
  have hclam_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).lam ρ) Dset := by
    have h := hsc.2.2.2.1.continuousOn.comp hstateP_c hstateP_Usc
    exact h.congr fun _ _ => rfl
  have hcb_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).b) Dset := by
    have h := hsc.2.2.2.2.continuousOn.comp hstateP_c hstateP_Usc
    exact h.congr fun _ _ => rfl
  have hcA_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => ((y p.1).state p.2).A) Dset := by
    have h := Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hch)
    exact h.congr fun _ _ => rfl
  -- Jointly continuous helper on `Dset ×ˢ Ici 0` for `profF/W/F'/W'`, `refFaU/V`, `F/T/dSpace F/T`
  have liftD : ∀ {f : (Fin 4 → ℝ) × ℝ → ℝ}, ContinuousOn f Dset →
      ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => f q.1) (Dset ×ˢ Ici 0) :=
    fun hf => hf.comp (continuousOn_fst (s := Dset ×ˢ Ici 0)) fun _ hq => hq.1
  have hβx_c : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).β q.1.2, q.2)) (Dset ×ˢ Ici 0) :=
    (liftD hcβ).prodMk continuousOn_snd
  have htx_c : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).τ q.1.2, ((y q.1.1).state q.1.2).lam ρ * q.2, q.1.1)) (Dset ×ˢ Ici 0) :=
    (liftD hcτ).prodMk
      (((liftD hclam_D).mul continuousOn_snd).prodMk
        (continuous_fst.comp continuous_fst).continuousOn)
  have htx_m : MapsTo (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).τ q.1.2, ((y q.1.1).state q.1.2).lam ρ * q.2, q.1.1)) (Dset ×ˢ Ici 0)
      {r | r.2.2 ∈ cube 4 ∧ 0 ≤ r.1 ∧ (r.1 : EReal) < τmax r.2.2} := fun q hq =>
    ⟨hq.1.1, (hdom_D q.1 hq.1).2.2.2.2.2.1, (hdom_D q.1 hq.1).2.2.2.2.2.2⟩
  have hcF_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      F q.1.1 ((y q.1.1).τ q.1.2) (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    (hflow.2.2.1.comp htx_c htx_m).congr fun _ _ => rfl
  have hcT_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      T q.1.1 ((y q.1.1).τ q.1.2) (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    (hflow.2.2.2.1.comp htx_c htx_m).congr fun _ _ => rfl
  have hcdF_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      dSpace (F q.1.1) ((y q.1.1).τ q.1.2) (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    (hflow.2.2.2.2.1.comp htx_c htx_m).congr fun _ _ => rfl
  have hcdT_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      dSpace (T q.1.1) ((y q.1.1).τ q.1.2) (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    (hflow.2.2.2.2.2.1.comp htx_c htx_m).congr fun _ _ => rfl
  have hmap_β2 : MapsTo (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).β q.1.2, q.2))
      (Dset ×ˢ Ici 0) (Ioi β₂ ×ˢ Ici 0) := fun q hq => ⟨(hβM_split _ (hβ_D q.1 hq.1)).2.2.2.2.1, hq.2⟩
  have hmap_β3 : MapsTo (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).β q.1.2, q.2))
      (Dset ×ˢ Ici 0) (Ioi β₃ ×ˢ Ici 0) := fun q hq => ⟨(hβM_split _ (hβ_D q.1 hq.1)).2.2.2.2.2.1, hq.2⟩
  have hmap_β4 : MapsTo (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).β q.1.2, q.2))
      (Dset ×ˢ Ici 0) (Ioi β₄ ×ˢ univ) := fun q hq => ⟨(hβM_split _ (hβ_D q.1 hq.1)).2.2.2.2.2.2.1, mem_univ _⟩
  have hcprofF : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => profF ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hf_j.1.comp hβx_c hmap_β2).congr fun _ _ => rfl
  have hcprofF' : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => profF' ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hf'_j.1.comp hβx_c hmap_β2).congr fun _ _ => rfl
  have hcprofW : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => profW ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hw_j.1.comp hβx_c hmap_β2).congr fun _ _ => rfl
  have hcprofW' : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => profW' ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hw'_j.1.comp hβx_c hmap_β2).congr fun _ _ => rfl
  have hcFaU : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => refFaU ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hFaU_j.1.comp hβx_c hmap_β3).congr fun _ _ => rfl
  have hcFaV : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => refFaV ν ((y q.1.1).β q.1.2) q.2) (Dset ×ˢ Ici 0) :=
    (hFaV_j.1.comp hβx_c hmap_β3).congr fun _ _ => rfl
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have harg_χ : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => ((y q.1.1).state q.1.2).lam ρ * q.2)
      (Dset ×ˢ Ici 0) := (liftD hclam_D).mul continuousOn_snd
  have hcχ_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      χ (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    (hχ1.continuous.comp_continuousOn harg_χ).congr fun _ _ => rfl
  have hcχ'_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      deriv χ (((y q.1.1).state q.1.2).lam ρ * q.2)) (Dset ×ˢ Ici 0) :=
    ((hχ1.continuous_deriv le_rfl).comp_continuousOn harg_χ).congr fun _ _ => rfl
  have hcVu_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).state q.1.2).cutVu ν ρ χ (F q.1.1) q.2) (Dset ×ˢ Ici 0) := by
    have h := hcχ_dx.mul ((((liftD hcq_D).mul (continuousOn_const (c := ν))).mul hcF_dx).sub hcprofF)
    exact h.congr fun _ _ => rfl
  have hcVv_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).state q.1.2).cutVv ν ρ χ (T q.1.1) q.2) (Dset ×ˢ Ici 0) := by
    have h := hcχ_dx.mul (((((liftD hcq_D).mul (hcT_dx.sub (liftD hcΘ_D))).sub hcprofW).add (liftD hcWh_D)))
    exact h.congr fun _ _ => rfl
  have hcUu_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).state q.1.2).augUu ν ρ χ (F q.1.1) q.2) (Dset ×ˢ Ici 0) := by
    have h := hcVu_dx.add ((liftD hcb_D).mul hcFaU)
    exact h.congr fun _ _ => rfl
  have hcUv_dx : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((y q.1.1).state q.1.2).augUv ν ρ χ (T q.1.1) q.2) (Dset ×ˢ Ici 0) := by
    have h := hcVv_dx.add ((liftD hcb_D).mul hcFaV)
    exact h.congr fun _ _ => rfl
  -- `phiU/V` joint continuity on `Dset ×ˢ Ici 0`
  have hcPhiU : ∀ i : ModeIdx, ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      if hβ : βmin ≤ (y q.1.1).β q.1.2 then (Φ.PF.five ((y q.1.1).β q.1.2) hβ).phiU i q.2 else 0)
      (Dset ×ˢ Ici 0) := fun i => ((hcontM i).2.2.1.comp hβx_c hmap_β4).congr fun _ _ => rfl
  have hcPhiV : ∀ i : ModeIdx, ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      if hβ : βmin ≤ (y q.1.1).β q.1.2 then (Φ.PF.five ((y q.1.1).β q.1.2) hβ).phiV i q.2 else 0)
      (Dset ×ˢ Ici 0) := fun i => ((hcontM i).2.2.2.1.comp hβx_c hmap_β4).congr fun _ _ => rfl
  -- Helper: `S.sigmaFn (u p) (v p)` is continuous on `Dset` via `cont_inputs_part2_sigma_cont`
  have hsigma_cont_of_poly : ∀ (u v : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ),
      ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => u q.1 q.2) (Dset ×ˢ Ici 0) →
      ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => v q.1 q.2) (Dset ×ˢ Ici 0) →
      (∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (M : ℝ) (k : ℕ), ∀ p ∈ U, ∀ x ≥ 0,
        |u p x| + |v p x| ≤ M * (1 + x) ^ k) →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        if hβ : βmin ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).sigmaFn (u p) (v p) else 0) Dset :=
    fun u v hcu hcv hloc => cont_inputs_part2_sigma_cont Φ hpinC hcβ
      (fun p hp => let h := hβM_split _ (hβ_D p hp); ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.2.1⟩) u v hcu hcv hloc
  -- Local envelope helper on `Dset`: around any `p₀ ∈ Dset`, build `U ∈ 𝓝[Dset] p₀` with uniform bounds
  -- on `lam > lam₀/2`, `prof_env`, `Fa_env`, `F, T, dSpace F, dSpace T`, scalars, and `modeQ`!
  have hloc_box : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (X₀ Cbox : ℝ), 0 ≤ X₀ ∧ 1 ≤ Cbox ∧
      ∀ p ∈ U,
        (∀ x > X₀, χ (((y p.1).state p.2).lam ρ * x) = 0 ∧ deriv χ (((y p.1).state p.2).lam ρ * x) = 0) ∧
        |((y p.1).state p.2).q| ≤ Cbox ∧ |((y p.1).state p.2).Theta ρ| ≤ Cbox ∧
        |((y p.1).state p.2).Wh| ≤ Cbox ∧ |((y p.1).state p.2).lam ρ| ≤ Cbox ∧
        |((y p.1).state p.2).b| ≤ Cbox ∧ |(y p.1).k p.2| ≤ Cbox ∧
        |if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβ .weak else 0| ≤ Cbox ∧
        |if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβ .amp else 0| ≤ Cbox ∧
        (∀ x ≥ 0,
          |profF ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 2 ∧
          |profF' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ∧
          |profW' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ∧
          Real.exp (profW ν ((y p.1).β p.2) x) ≤ Cbox ∧
          |refFaU ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 4 ∧
          |refFaV ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 4 ∧
          (∀ hβ : βmin ≤ (y p.1).β p.2, ∀ i : ModeIdx,
            |(Φ.PF.five ((y p.1).β p.2) hβ).phiU i x| + |(Φ.PF.five ((y p.1).β p.2) hβ).phiV i x| ≤ Cbox * (1 + x))) ∧
        (∀ x ∈ Icc 0 X₀, |profW ν ((y p.1).β p.2) x| ≤ Cbox) ∧
        (∀ X : ℝ, |F p.1 ((y p.1).τ p.2) X| ≤ Cbox ∧ |T p.1 ((y p.1).τ p.2) X| ≤ Cbox ∧
          |dSpace (F p.1) ((y p.1).τ p.2) X| ≤ Cbox ∧ |dSpace (T p.1) ((y p.1).τ p.2) X| ≤ Cbox) := by
    intro p₀ hp₀
    clear hmodeQ_ext hremPsi_ext htoTheta_c htoΩ_c htoΩ_m hsigma_cont_of_poly hRemPsi_cont
      hcF_dx hcT_dx hcdF_dx hcdT_dx hcprofF hcprofF' hcprofW hcprofW' hcFaU hcFaV hcχ_dx hcχ'_dx
      hcVu_dx hcVv_dx hcUu_dx hcUv_dx hcPhiU hcPhiV
    have hgt₀ := hβM_split _ (hβ_D p₀ hp₀)
    have hβ_lim := hcβ p₀ hp₀
    have hτ₀_nn : 0 ≤ (y p₀.1).τ p₀.2 := (hdom_D p₀ hp₀).2.2.2.2.2.1
    have hτ₀_lt : ((y p₀.1).τ p₀.2 : EReal) < τmax p₀.1 := (hdom_D p₀ hp₀).2.2.2.2.2.2
    -- Uniform bounds on `F, T, dSpace F, dSpace T` at `(p₀.1, τ₀)` from `IsFullPhysicalSol` (`n = 0, 1`) + `hflow.2.1`
    obtain ⟨M_ft0, hM_ft0⟩ := (hflow.1 p₀.1 hp₀.1).2.2.2.2.2.1 ((y p₀.1).τ p₀.2) hτ₀_nn hτ₀_lt 0
    obtain ⟨M_ft1, hM_ft1⟩ := (hflow.1 p₀.1 hp₀.1).2.2.2.2.2.1 ((y p₀.1).τ p₀.2) hτ₀_nn hτ₀_lt 1
    obtain ⟨δ_f, hδ_f, hstep_f⟩ := hflow.2.1 p₀.1 hp₀.1 ((y p₀.1).τ p₀.2) hτ₀_nn hτ₀_lt 1 one_pos
    have hFT_ev : ∀ᶠ p in 𝓝[Dset] p₀, ∀ X : ℝ,
        |F p.1 ((y p.1).τ p.2) X| ≤ |M_ft0| + 1 ∧ |T p.1 ((y p.1).τ p.2) X| ≤ |M_ft0| + 1 ∧
        |dSpace (F p.1) ((y p.1).τ p.2) X| ≤ |M_ft1| + 1 ∧ |dSpace (T p.1) ((y p.1).τ p.2) X| ≤ |M_ft1| + 1 := by
      have hθ_ev : ∀ᶠ p in 𝓝[Dset] p₀, ∀ i, |p.1 i - p₀.1 i| < δ_f := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ hδ_f)] with p hp i
        have h1 : dist p.1 p₀.1 < δ_f := lt_of_le_of_lt (le_max_left _ _) (mem_ball.mp hp)
        exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist p.1 p₀.1 i) h1
      have hτ_ev : ∀ᶠ p in 𝓝[Dset] p₀, |(y p.1).τ p.2 - (y p₀.1).τ p₀.2| < δ_f :=
        (hcτ p₀ hp₀).eventually (Metric.ball_mem_nhds _ hδ_f)
      filter_upwards [hθ_ev, hτ_ev, self_mem_nhdsWithin] with p hθ hτ hpD X
      have hτp_nn : 0 ≤ (y p.1).τ p.2 := (hdom_D p hpD).2.2.2.2.2.1
      obtain ⟨-, hstep_X⟩ := hstep_f p.1 hpD.1 hθ ((y p.1).τ p.2) hτp_nn hτ
      obtain ⟨h1, h2, h3, h4, -⟩ := hstep_X X
      have h0X := hM_ft0 ((y p₀.1).τ p₀.2) ⟨hτ₀_nn, le_rfl⟩ X
      have h1X := hM_ft1 ((y p₀.1).τ p₀.2) ⟨hτ₀_nn, le_rfl⟩ X
      have hF0 : |F p₀.1 ((y p₀.1).τ p₀.2) X| ≤ |M_ft0| := by
        have := h0X.1; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      have hT0 : |T p₀.1 ((y p₀.1).τ p₀.2) X| ≤ |M_ft0| := by
        have := h0X.2; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      have hdF0 : |dSpace (F p₀.1) ((y p₀.1).τ p₀.2) X| ≤ |M_ft1| := by
        have hd := fullPhysSol_hasFDerivWithinAt (hflow.1 p₀.1 hp₀.1).2.2.2.1 hτ₀_nn hτ₀_lt (X := X)
        let domF : Set (ℝ × ℝ) := {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax p₀.1}
        have hdom_uniq : UniqueDiffWithinAt ℝ domF ((y p₀.1).τ p₀.2, X) := by
          have heq : domF = (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ {r : ℝ × ℝ | (r.1 : EReal) < τmax p₀.1} := by
            ext r; simp [domF]
          rw [heq]
          exact (((uniqueDiffOn_Ici (0 : ℝ)).prod uniqueDiffOn_univ) ((y p₀.1).τ p₀.2, X) ⟨hτ₀_nn, mem_univ _⟩).inter
            (((isOpen_Iio.preimage continuous_coe_real_ereal).preimage continuous_fst).mem_nhds hτ₀_lt)
        have hfeq := hd.fderivWithin hdom_uniq
        have hnorm1 : ‖fderivWithin ℝ (Function.uncurry (F p₀.1)) domF ((y p₀.1).τ p₀.2, X)‖ ≤ M_ft1 := by
          have h := h1X.1
          rwa [norm_iteratedFDerivWithin_one] at h
        have hval := (fderivWithin ℝ (Function.uncurry (F p₀.1)) domF ((y p₀.1).τ p₀.2, X)).le_opNorm (0, 1)
        have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        have hval' : ‖(fderivWithin ℝ (Function.uncurry (F p₀.1)) domF ((y p₀.1).τ p₀.2, X)) (0, 1)‖ ≤ M_ft1 :=
          hval.trans (by rw [hnorm01, mul_one]; exact hnorm1)
        rw [hfeq] at hval'
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_zero, mul_one, zero_add, Real.norm_eq_abs] at hval'
        exact hval'.trans (le_abs_self _)
      have hdT0 : |dSpace (T p₀.1) ((y p₀.1).τ p₀.2) X| ≤ |M_ft1| := by
        have hd := fullPhysSol_hasFDerivWithinAt (hflow.1 p₀.1 hp₀.1).2.2.2.2.1 hτ₀_nn hτ₀_lt (X := X)
        let domT : Set (ℝ × ℝ) := {r : ℝ × ℝ | 0 ≤ r.1 ∧ (r.1 : EReal) < τmax p₀.1}
        have hdom_uniq : UniqueDiffWithinAt ℝ domT ((y p₀.1).τ p₀.2, X) := by
          have heq : domT = (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ {r : ℝ × ℝ | (r.1 : EReal) < τmax p₀.1} := by
            ext r; simp [domT]
          rw [heq]
          exact (((uniqueDiffOn_Ici (0 : ℝ)).prod uniqueDiffOn_univ) ((y p₀.1).τ p₀.2, X) ⟨hτ₀_nn, mem_univ _⟩).inter
            (((isOpen_Iio.preimage continuous_coe_real_ereal).preimage continuous_fst).mem_nhds hτ₀_lt)
        have hfeq := hd.fderivWithin hdom_uniq
        have hnorm1 : ‖fderivWithin ℝ (Function.uncurry (T p₀.1)) domT ((y p₀.1).τ p₀.2, X)‖ ≤ M_ft1 := by
          have h := h1X.2
          rwa [norm_iteratedFDerivWithin_one] at h
        have hval := (fderivWithin ℝ (Function.uncurry (T p₀.1)) domT ((y p₀.1).τ p₀.2, X)).le_opNorm (0, 1)
        have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        have hval' : ‖(fderivWithin ℝ (Function.uncurry (T p₀.1)) domT ((y p₀.1).τ p₀.2, X)) (0, 1)‖ ≤ M_ft1 :=
          hval.trans (by rw [hnorm01, mul_one]; exact hnorm1)
        rw [hfeq] at hval'
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_zero, mul_one, zero_add, Real.norm_eq_abs] at hval'
        exact hval'.trans (le_abs_self _)
      exact ⟨by linarith [abs_sub_abs_le_abs_sub (F p.1 ((y p.1).τ p.2) X) (F p₀.1 ((y p₀.1).τ p₀.2) X)],
        by linarith [abs_sub_abs_le_abs_sub (T p.1 ((y p.1).τ p.2) X) (T p₀.1 ((y p₀.1).τ p₀.2) X)],
        by linarith [abs_sub_abs_le_abs_sub (dSpace (F p.1) ((y p.1).τ p.2) X) (dSpace (F p₀.1) ((y p₀.1).τ p₀.2) X)],
        by linarith [abs_sub_abs_le_abs_sub (dSpace (T p.1) ((y p.1).τ p.2) X) (dSpace (T p₀.1) ((y p₀.1).τ p₀.2) X)]⟩
    -- Local cutoff support `X₀` + `prof_env` + `Fa_env` + compact `profW` bound on `Icc 0 X₀` + continuous scalars!
    let lam₀ := ((y p₀.1).state p₀.2).lam ρ
    have hlam₀ : 0 < lam₀ := Real.exp_pos _
    let X₀ := 4 * |C.R| / lam₀
    have hX₀ : 0 ≤ X₀ := by positivity
    obtain ⟨Cp, hCp, hCp_ev⟩ := hprof_env ((y p₀.1).β p₀.2) hgt₀.2.2.2.2.2.2.2.2.1
    obtain ⟨CFa, hCFa, hCFa_ev⟩ := hFa_env ((y p₀.1).β p₀.2) hgt₀.2.2.2.2.2.2.2.2.2.1
    -- Compact `profW` bound on `closedBall β₀ δw ×ˢ Icc 0 X₀`
    obtain ⟨δw, hδw, hδw_sub⟩ : ∃ δ > 0, closedBall ((y p₀.1).β p₀.2) δ ⊆ Ioi β₂ := by
      obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi (a := β₂)) ((y p₀.1).β p₀.2) hgt₀.2.2.2.2.1
      exact ⟨d / 2, half_pos hd, (closedBall_subset_ball (by linarith)).trans hsub⟩
    obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall ((y p₀.1).β p₀.2) δw).prod (isCompact_Icc (a := (0 : ℝ)) (b := X₀))).exists_bound_of_continuousOn
      (hw_j.1.mono (prod_mono hδw_sub fun _ hx => hx.1))
    -- Scalar bounds via `ContinuousWithinAt`
    have bdd_ev : ∀ {f : (Fin 4 → ℝ) × ℝ → ℝ}, ContinuousOn f Dset →
        ∀ᶠ p in 𝓝[Dset] p₀, |f p| ≤ |f p₀| + 1 := fun hf =>
      (hf p₀ hp₀).abs.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ h => h.le
    have hA_ev := bdd_ev (hA_c1.continuousOn.comp hcβ fun p hp => (hβM_split _ (hβ_D p hp)).2.2.2.2.2.2.2.2.2.2.2.1)
    have hP_ev := bdd_ev (hP_c1.continuousOn.comp hcβ fun p hp => (hβM_split _ (hβ_D p hp)).2.2.2.2.2.2.2.2.2.2.2.1)
    have hlam_ev : ∀ᶠ p in 𝓝[Dset] p₀, lam₀ / 2 < ((y p.1).state p.2).lam ρ :=
      (hclam_D p₀ hp₀).eventually (lt_mem_nhds (by linarith))
    let Msc := |((y p₀.1).state p₀.2).q| + |((y p₀.1).state p₀.2).Theta ρ| + |((y p₀.1).state p₀.2).Wh| +
      |((y p₀.1).state p₀.2).lam ρ| + |((y p₀.1).state p₀.2).b| + |(y p₀.1).k p₀.2| +
      |if hβ : βmin ≤ (y p₀.1).β p₀.2 then ((y p₀.1).state p₀.2).modeQ Φ.PF ρ χ (F p₀.1) (T p₀.1) hβ .weak else 0| +
      |if hβ : βmin ≤ (y p₀.1).β p₀.2 then ((y p₀.1).state p₀.2).modeQ Φ.PF ρ χ (F p₀.1) (T p₀.1) hβ .amp else 0| + 1
    let Mphi := |Cb| * (|refA ν ((y p₀.1).β p₀.2)| + 1) ^ nb * (|refP ν ((y p₀.1).β p₀.2)| + 1)
    let Cbox := max 1 (Msc + Cp + CFa + Mphi + |Mw| + |M_ft0| + |M_ft1| + 2)
    have hU_ev : ∀ᶠ (p : (Fin 4 → ℝ) × ℝ) in 𝓝[Dset] p₀,
        (∀ x > X₀, χ (((y p.1).state p.2).lam ρ * x) = 0 ∧ deriv χ (((y p.1).state p.2).lam ρ * x) = 0) ∧
        |((y p.1).state p.2).q| ≤ Cbox ∧ |((y p.1).state p.2).Theta ρ| ≤ Cbox ∧
        |((y p.1).state p.2).Wh| ≤ Cbox ∧ |((y p.1).state p.2).lam ρ| ≤ Cbox ∧
        |((y p.1).state p.2).b| ≤ Cbox ∧ |(y p.1).k p.2| ≤ Cbox ∧
        |if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβ .weak else 0| ≤ Cbox ∧
        |if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβ .amp else 0| ≤ Cbox ∧
        (∀ x ≥ 0,
          |profF ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 2 ∧
          |profF' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ∧
          |profW' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ∧
          Real.exp (profW ν ((y p.1).β p.2) x) ≤ Cbox ∧
          |refFaU ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 4 ∧
          |refFaV ν ((y p.1).β p.2) x| ≤ Cbox * (1 + x) ^ 4 ∧
          (∀ hβ : βmin ≤ (y p.1).β p.2, ∀ i : ModeIdx,
            |(Φ.PF.five ((y p.1).β p.2) hβ).phiU i x| + |(Φ.PF.five ((y p.1).β p.2) hβ).phiV i x| ≤ Cbox * (1 + x))) ∧
        (∀ x ∈ Icc 0 X₀, |profW ν ((y p.1).β p.2) x| ≤ Cbox) ∧
        (∀ X : ℝ, |F p.1 ((y p.1).τ p.2) X| ≤ Cbox ∧ |T p.1 ((y p.1).τ p.2) X| ≤ Cbox ∧
          |dSpace (F p.1) ((y p.1).τ p.2) X| ≤ Cbox ∧ |dSpace (T p.1) ((y p.1).τ p.2) X| ≤ Cbox) := by
      filter_upwards [hlam_ev, bdd_ev hcq_D, bdd_ev hcΘ_D, bdd_ev hcWh_D, bdd_ev hclam_D,
        bdd_ev hcb_D, bdd_ev hck, bdd_ev (hQ_cont .weak), bdd_ev (hQ_cont .amp),
        hβ_lim.eventually hCp_ev, hβ_lim.eventually hCFa_ev, hβ_lim.eventually (closedBall_mem_nhds _ hδw),
        hA_ev, hP_ev, hFT_ev, self_mem_nhdsWithin] with p hlam hq hΘ hWh hlamb hb hk hQw hQa hp_ev hfa_ev hbw hA hP hFT hpD
      have hC_ge : Msc + Cp + CFa + Mphi + |Mw| + |M_ft0| + |M_ft1| + 2 ≤ Cbox := le_max_right _ _
      have hpos_all : 0 ≤ Msc ∧ 0 ≤ Cp ∧ 0 ≤ CFa ∧ 0 ≤ Mphi ∧ 0 ≤ |Mw| ∧ 0 ≤ |M_ft0| ∧ 0 ≤ |M_ft1| :=
        ⟨by dsimp only [Msc]; positivity, by linarith, by linarith, by dsimp only [Mphi]; positivity,
          abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
      have hsc_le : ∀ z, z ≤ Msc → z ≤ Cbox := fun z hz => by
        linarith only [hz, hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hCp_le : Cp ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hCFa_le : CFa ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hMphi_le : Mphi ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hMw_le : |Mw| ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hFT0_le : |M_ft0| + 1 ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have hFT1_le : |M_ft1| + 1 ≤ Cbox := by
        linarith only [hC_ge, hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2]
      have ha1 := abs_nonneg ((y p₀.1).state p₀.2).q
      have ha2 := abs_nonneg (((y p₀.1).state p₀.2).Theta ρ)
      have ha3 := abs_nonneg ((y p₀.1).state p₀.2).Wh
      have ha4 := abs_nonneg (((y p₀.1).state p₀.2).lam ρ)
      have ha5 := abs_nonneg ((y p₀.1).state p₀.2).b
      have ha6 := abs_nonneg ((y p₀.1).k p₀.2)
      have ha7 := abs_nonneg (if hβ : βmin ≤ (y p₀.1).β p₀.2 then ((y p₀.1).state p₀.2).modeQ Φ.PF ρ χ (F p₀.1) (T p₀.1) hβ .weak else 0)
      have ha8 := abs_nonneg (if hβ : βmin ≤ (y p₀.1).β p₀.2 then ((y p₀.1).state p₀.2).modeQ Φ.PF ρ χ (F p₀.1) (T p₀.1) hβ .amp else 0)
      refine ⟨fun x hx => ?_,
        hsc_le _ (by dsimp only [Msc]; linarith only [hq, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hΘ, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hWh, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hlamb, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hb, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hk, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hQw, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        hsc_le _ (by dsimp only [Msc]; linarith only [hQa, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]),
        fun x hx => ?_, fun x hx => ?_, fun X => ?_⟩
      · have hx_pos : 0 < x := lt_of_le_of_lt hX₀ hx
        have h1 : 4 * |C.R| < x * lam₀ := (div_lt_iff₀ hlam₀).mp hx
        exact cutoff_far hχ (by nlinarith only [h1, hlam, hx_pos])
      · obtain ⟨-, -, hpe⟩ := hp_ev
        obtain ⟨_, _, _, _, -, -, hfa⟩ := hfa_ev
        obtain ⟨h1, h2, h3, h4⟩ := hpe x hx
        obtain ⟨⟨h5, -, -⟩, ⟨h6, -, -⟩, -⟩ := hfa x hx
        have hgtp := hβM_split _ (hβ_D p hpD)
        refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCp_le (by positivity)),
          h2.trans (mul_le_mul_of_nonneg_right hCp_le (by positivity)),
          h3.trans (mul_le_mul_of_nonneg_right hCp_le (by positivity)),
          h4.trans hCp_le,
          h5.trans (mul_le_mul_of_nonneg_right hCFa_le (by positivity)),
          h6.trans (mul_le_mul_of_nonneg_right hCFa_le (by positivity)),
          fun hβp i => ?_⟩
        have hmb_i := (hmb ((y p.1).β p.2) hβp hgtp.2.2.2.2.2.2.2.2.2.2.1.le i x hx).1
        have ha0 : 0 ≤ refA ν ((y p.1).β p.2) := (Φ.PF.coupled ((y p.1).β p.2) hβp).ha.le
        have hP0 : 0 ≤ refP ν ((y p.1).β p.2) := (Φ.PF.five ((y p.1).β p.2) hβp).hP_pos.le
        dsimp only [Function.comp_apply] at hA hP
        rw [abs_of_nonneg ha0] at hA; rw [abs_of_nonneg hP0] at hP
        have hpow : refA ν ((y p.1).β p.2) ^ nb ≤ (|refA ν ((y p₀.1).β p₀.2)| + 1) ^ nb :=
          pow_le_pow_left₀ ha0 hA nb
        have hmul : Cb * refA ν ((y p.1).β p.2) ^ nb * refP ν ((y p.1).β p.2) ≤ Mphi :=
          mul_le_mul (mul_le_mul (le_abs_self Cb) hpow (by positivity) (abs_nonneg _)) hP hP0 (by positivity)
        exact hmb_i.trans (mul_le_mul_of_nonneg_right (hmul.trans hMphi_le) (by positivity))
      · have hb := hMw (((y p.1).β p.2), x) ⟨hbw, hx⟩
        rw [Real.norm_eq_abs] at hb
        exact (hb.trans (le_abs_self Mw)).trans hMw_le
      · obtain ⟨f1, f2, f3, f4⟩ := hFT X
        exact ⟨f1.trans hFT0_le, f2.trans hFT0_le, f3.trans hFT1_le, f4.trans hFT1_le⟩
    exact ⟨_, hU_ev, X₀, Cbox, hX₀, le_max_left _ _, fun _ hp => hp⟩
  -- (2a) `ContinuousOn dPhaseG Dset`
  have hdPhaseG_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).dPhaseG Φ.PF ρ χ (F p.1) (T p.1) hβ else 0) Dset := by
    clear hmodeQ_ext hremPsi_ext htoTheta_c htoΩ_c htoΩ_m hRemPsi_cont hQ_cont hcUu_dx hcUv_dx hcPhiU hcPhiV
    -- Explicit pointwise expressions of `dilOp (cutVu)` and `dilOp (cutVv)` on `Dset ×ˢ Ici 0`
    have hdil_eq : ∀ p ∈ Dset, ∀ x ≥ 0,
        dilOp (((y p.1).state p.2).cutVu ν ρ χ (F p.1)) x =
          -(x * (deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                profF ν ((y p.1).β p.2) x) +
            χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * ν * (dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profF' ν ((y p.1).β p.2) x))) ∧
        dilOp (((y p.1).state p.2).cutVv ν ρ χ (T p.1)) x =
          -(x * (deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) x + ((y p.1).state p.2).Wh) +
            χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * (dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profW' ν ((y p.1).β p.2) x))) := by
      intro p hp x _
      have hgtp := hβM_split _ (hβ_D p hp)
      have hτ0 := (hdom_D p hp).2.2.2.2.2.1
      have hτlt := (hdom_D p hp).2.2.2.2.2.2
      have hsol := hflow.1 p.1 hp.1
      have hF1 : ContDiff ℝ 1 (F p.1 ((y p.1).τ p.2)) := by
        have hinf : ContDiff ℝ ∞ (F p.1 ((y p.1).τ p.2)) := by
          rw [← contDiffOn_univ]
          exact hsol.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
        exact hinf.of_le (by exact_mod_cast le_top)
      have hT1 : ContDiff ℝ 1 (T p.1 ((y p.1).τ p.2)) := by
        have hinf : ContDiff ℝ ∞ (T p.1 ((y p.1).τ p.2)) := by
          rw [← contDiffOn_univ]
          exact hsol.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨hτ0, hτlt⟩
        exact hinf.of_le (by exact_mod_cast le_top)
      have hl_d : HasDerivAt (fun z => ((y p.1).state p.2).lam ρ * z) (((y p.1).state p.2).lam ρ) x := by
        simpa using (hasDerivAt_id x).const_mul (((y p.1).state p.2).lam ρ)
      have hχ_x := ((hχ1.differentiable one_ne_zero _).hasDerivAt).comp x hl_d
      have hF_x := ((hF1.differentiable one_ne_zero _).hasDerivAt).comp x hl_d
      have hT_x := ((hT1.differentiable one_ne_zero _).hasDerivAt).comp x hl_d
      have hpf_x := (hprof_d ((y p.1).β p.2) hgtp.2.2.2.2.2.2.2.2.2.2.2.2.le ν (hνI Φ) x).1
      have hpw_x := (hprof_d ((y p.1).β p.2) hgtp.2.2.2.2.2.2.2.2.2.2.2.2.le ν (hνI Φ) x).2.2.1
      have hVu_x := hχ_x.mul ((hF_x.const_mul (((y p.1).state p.2).q * ν)).sub hpf_x)
      have hVv_x := hχ_x.mul ((((hT_x.sub_const (((y p.1).state p.2).Theta ρ)).const_mul
        ((y p.1).state p.2).q).sub hpw_x).add_const ((y p.1).state p.2).Wh)
      have heq_u : (fun z => χ (((y p.1).state p.2).lam ρ * z) *
          (((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * z) -
            profF ν ((y p.1).β p.2) z)) = ((y p.1).state p.2).cutVu ν ρ χ (F p.1) := by funext z; rfl
      have heq_v : (fun z => χ (((y p.1).state p.2).lam ρ * z) *
          (((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * z) -
            ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) z + ((y p.1).state p.2).Wh)) =
          ((y p.1).state p.2).cutVv ν ρ χ (T p.1) := by funext z; rfl
      have hdVu := (hVu_x.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq_u.symm)).deriv
      have hdVv := (hVv_x.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq_v.symm)).deriv
      constructor
      · unfold dilOp; rw [hdVu]; unfold dSpace; simp only [Pi.sub_apply, Function.comp_apply]
      · unfold dilOp; rw [hdVv]; unfold dSpace; simp only [Pi.sub_apply, Function.comp_apply]
    have hcDV_u : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
        dilOp (((y q.1.1).state q.1.2).cutVu ν ρ χ (F q.1.1)) q.2) (Dset ×ˢ Ici 0) := by
      have h1 := ((continuousOn_snd.mul
        (((hcχ'_dx.mul (liftD hclam_D)).mul
          ((((liftD hcq_D).mul (continuousOn_const (c := ν))).mul hcF_dx).sub hcprofF)).add
          (hcχ_dx.mul ((((liftD hcq_D).mul (continuousOn_const (c := ν))).mul
            (hcdF_dx.mul (liftD hclam_D))).sub hcprofF'))))).neg
      exact h1.congr fun q hq => (hdil_eq q.1 hq.1 q.2 hq.2).1
    have hcDV_v : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
        dilOp (((y q.1.1).state q.1.2).cutVv ν ρ χ (T q.1.1)) q.2) (Dset ×ˢ Ici 0) := by
      have h1 := ((continuousOn_snd.mul
        (((hcχ'_dx.mul (liftD hclam_D)).mul
          ((((liftD hcq_D).mul
            (hcT_dx.sub (liftD hcΘ_D))).sub hcprofW).add
            (liftD hcWh_D))).add
          (hcχ_dx.mul (((liftD hcq_D).mul
            (hcdT_dx.mul (liftD hclam_D))).sub hcprofW'))))).neg
      exact h1.congr fun q hq => (hdil_eq q.1 hq.1 q.2 hq.2).2
    have hDV_env : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (M : ℝ) (k : ℕ), ∀ p ∈ U, ∀ x ≥ 0,
        |dilOp (((y p.1).state p.2).cutVu ν ρ χ (F p.1)) x| +
          |dilOp (((y p.1).state p.2).cutVv ν ρ χ (T p.1)) x| ≤ M * (1 + x) ^ k := by
      intro p₀ hp₀
      obtain ⟨U, hU, X₀, Cbox, hX₀, hC1, hbd⟩ := hloc_box p₀ hp₀
      obtain ⟨Mχ', hMχ'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Cbox * X₀)).exists_bound_of_continuousOn
        (hχ1.continuous_deriv le_rfl).continuousOn
      let M := 16 * (|Mχ'| + 1) * Cbox ^ 3 * (1 + X₀) ^ 3
      refine ⟨U ∩ Dset, Filter.inter_mem hU self_mem_nhdsWithin, M, 0, fun p ⟨hpU, hpD⟩ x hx => ?_⟩
      rw [pow_zero, mul_one]
      obtain ⟨hfar, hq, hΘ, hWh, hlam, _, _, _, _, hprof, hpw, hFT⟩ := hbd p hpU
      rcases le_or_gt x X₀ with hle | hgt
      · have harg_mem : ((y p.1).state p.2).lam ρ * x ∈ Icc 0 (Cbox * X₀) := by
          refine ⟨mul_nonneg (Real.exp_pos _).le hx, ?_⟩
          have h1 : ((y p.1).state p.2).lam ρ ≤ Cbox := (abs_le.mp hlam).2
          exact mul_le_mul h1 hle hx (by linarith)
        have hχ'b : |deriv χ (((y p.1).state p.2).lam ρ * x)| ≤ |Mχ'| := by
          have := hMχ' _ harg_mem; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
        have hχb : |χ (((y p.1).state p.2).lam ρ * x)| ≤ 1 := by
          have := hχ.2.2.1 (((y p.1).state p.2).lam ρ * x); rw [abs_le]; exact ⟨by linarith only [this.1], this.2⟩
        obtain ⟨hf, hf', hw', -, -, -, -⟩ := hprof x hx
        have hwx := hpw x ⟨hx, hle⟩
        obtain ⟨hF, hT, hdF, hdT⟩ := hFT (((y p.1).state p.2).lam ρ * x)
        have hν_abs : |ν| ≤ 1 := by rw [abs_of_pos (hν0 Φ)]; exact (hνI Φ).2
        have hxX : 1 + x ≤ 1 + X₀ := by linarith only [hle]
        have hxX2 : (1 + x) ^ 2 ≤ (1 + X₀) ^ 2 := pow_le_pow_left₀ (by linarith only [hx]) hxX 2
        have hx_le : x ≤ 1 + X₀ := by linarith only [hle]
        have hC0 : 0 ≤ Cbox := by linarith only [hC1]
        have hC2 : Cbox ≤ Cbox ^ 2 := by nlinarith only [hC1]
        have hC3 : Cbox ^ 2 ≤ Cbox ^ 3 := by nlinarith only [hC1, hC2]
        have hX1 : 1 ≤ 1 + X₀ := by linarith only [hX₀]
        have hX2 : 1 + X₀ ≤ (1 + X₀) ^ 2 := by nlinarith only [hX1]
        have hX3 : (1 + X₀) ^ 2 ≤ (1 + X₀) ^ 3 := by nlinarith only [hX1, hX2]
        have hX2ge1 : 1 ≤ (1 + X₀) ^ 2 := by linarith only [hX1, hX2]
        have hb1 : |((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
            profF ν ((y p.1).β p.2) x| ≤ 2 * Cbox ^ 2 * (1 + X₀) ^ 2 := by
          have h1 : |((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x)| ≤ Cbox ^ 2 := by
            rw [abs_mul, abs_mul]
            have hqν : |((y p.1).state p.2).q| * |ν| ≤ Cbox :=
              (mul_le_mul hq hν_abs (abs_nonneg _) hC0).trans (by linarith only [])
            exact (mul_le_mul hqν hF (abs_nonneg _) hC0).trans (le_of_eq (by ring))
          have h2 : |profF ν ((y p.1).β p.2) x| ≤ Cbox * (1 + X₀) ^ 2 := hf.trans (mul_le_mul_of_nonneg_left hxX2 hC0)
          have h1' : Cbox ^ 2 ≤ Cbox ^ 2 * (1 + X₀) ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hX2ge1
          have h2' : Cbox * (1 + X₀) ^ 2 ≤ Cbox ^ 2 * (1 + X₀) ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
          exact (abs_sub _ _).trans (by linarith only [h1, h2, h1', h2'])
        have hb2 : |((y p.1).state p.2).q * ν * (dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
            ((y p.1).state p.2).lam ρ) - profF' ν ((y p.1).β p.2) x| ≤ 2 * Cbox ^ 3 * (1 + X₀) ^ 2 := by
          have h1 : |((y p.1).state p.2).q * ν * (dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
              ((y p.1).state p.2).lam ρ)| ≤ Cbox ^ 3 := by
            rw [abs_mul, abs_mul, abs_mul]
            have hqν : |((y p.1).state p.2).q| * |ν| ≤ Cbox :=
              (mul_le_mul hq hν_abs (abs_nonneg _) hC0).trans (by linarith only [])
            have hdl : |dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x)| *
                |((y p.1).state p.2).lam ρ| ≤ Cbox ^ 2 :=
              (mul_le_mul hdF hlam (abs_nonneg _) hC0).trans (le_of_eq (by ring))
            exact (mul_le_mul hqν hdl (by positivity) hC0).trans (le_of_eq (by ring))
          have h2 : |profF' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + X₀) := hf'.trans (mul_le_mul_of_nonneg_left hxX hC0)
          have h1' : Cbox ^ 3 ≤ Cbox ^ 3 * (1 + X₀) ^ 2 := le_mul_of_one_le_right (by positivity) hX2ge1
          have h2' : Cbox * (1 + X₀) ≤ Cbox ^ 3 * (1 + X₀) ^ 2 :=
            mul_le_mul (hC2.trans hC3) hX2 (by linarith only [hX1]) (by positivity)
          exact (abs_sub _ _).trans (by linarith only [h1, h2, h1', h2'])
        have hb3 : |((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
            ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) x + ((y p.1).state p.2).Wh| ≤
            4 * Cbox ^ 2 * (1 + X₀) ^ 2 := by
          have h1 : |((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
              ((y p.1).state p.2).Theta ρ)| ≤ 2 * Cbox ^ 2 := by
            rw [abs_mul]
            have hdT0 : |T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) - ((y p.1).state p.2).Theta ρ| ≤ 2 * Cbox :=
              (abs_sub _ _).trans (by linarith only [hT, hΘ])
            exact (mul_le_mul hq hdT0 (abs_nonneg _) hC0).trans (le_of_eq (by ring))
          have h2 := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 hwx)) hWh)
          have h4' : 4 * Cbox ^ 2 ≤ 4 * Cbox ^ 2 * (1 + X₀) ^ 2 := le_mul_of_one_le_right (by positivity) hX2ge1
          linarith only [h2, hC2, h4']
        have hb4 : |((y p.1).state p.2).q * (dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
            ((y p.1).state p.2).lam ρ) - profW' ν ((y p.1).β p.2) x| ≤ 2 * Cbox ^ 3 * (1 + X₀) ^ 2 := by
          have h1 : |((y p.1).state p.2).q * (dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
              ((y p.1).state p.2).lam ρ)| ≤ Cbox ^ 3 := by
            rw [abs_mul, abs_mul]
            have hdl : |dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x)| *
                |((y p.1).state p.2).lam ρ| ≤ Cbox ^ 2 :=
              (mul_le_mul hdT hlam (abs_nonneg _) hC0).trans (le_of_eq (by ring))
            exact (mul_le_mul hq hdl (by positivity) hC0).trans (le_of_eq (by ring))
          have h2 : |profW' ν ((y p.1).β p.2) x| ≤ Cbox * (1 + X₀) := hw'.trans (mul_le_mul_of_nonneg_left hxX hC0)
          have h1' : Cbox ^ 3 ≤ Cbox ^ 3 * (1 + X₀) ^ 2 := le_mul_of_one_le_right (by positivity) hX2ge1
          have h2' : Cbox * (1 + X₀) ≤ Cbox ^ 3 * (1 + X₀) ^ 2 :=
            mul_le_mul (hC2.trans hC3) hX2 (by linarith only [hX1]) (by positivity)
          exact (abs_sub _ _).trans (by linarith only [h1, h2, h1', h2'])
        rw [(hdil_eq p hpD x hx).1, (hdil_eq p hpD x hx).2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx]
        have hM1 : |deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ| ≤ |Mχ'| * Cbox := by
          rw [abs_mul]; exact mul_le_mul hχ'b hlam (abs_nonneg _) (abs_nonneg _)
        have hA_nn : 0 ≤ Cbox ^ 3 * (1 + X₀) ^ 2 := by positivity
        have htu : |deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                profF ν ((y p.1).β p.2) x) +
            χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * ν * (dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profF' ν ((y p.1).β p.2) x)| ≤
            4 * (|Mχ'| + 1) * Cbox ^ 3 * (1 + X₀) ^ 2 := by
          have t1 : |deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                profF ν ((y p.1).β p.2) x)| ≤ 2 * |Mχ'| * Cbox ^ 3 * (1 + X₀) ^ 2 := by
            rw [abs_mul]
            have := mul_le_mul hM1 hb1 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hC0)
            linarith only [this]
          have t2 : |χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * ν * (dSpace (F p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profF' ν ((y p.1).β p.2) x)| ≤ 2 * Cbox ^ 3 * (1 + X₀) ^ 2 := by
            rw [abs_mul]
            have := mul_le_mul hχb hb2 (abs_nonneg _) zero_le_one
            linarith only [this]
          have hpos_m : 0 ≤ |Mχ'| * (Cbox ^ 3 * (1 + X₀) ^ 2) := mul_nonneg (abs_nonneg _) hA_nn
          exact (abs_add_le _ _).trans (by linarith only [t1, t2, hA_nn, hpos_m])
        have htv : |deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) x + ((y p.1).state p.2).Wh) +
            χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * (dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profW' ν ((y p.1).β p.2) x)| ≤
            6 * (|Mχ'| + 1) * Cbox ^ 3 * (1 + X₀) ^ 2 := by
          have t1 : |deriv χ (((y p.1).state p.2).lam ρ * x) * ((y p.1).state p.2).lam ρ *
              (((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
                ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) x + ((y p.1).state p.2).Wh)| ≤
                4 * |Mχ'| * Cbox ^ 3 * (1 + X₀) ^ 2 := by
            rw [abs_mul]
            have := mul_le_mul hM1 hb3 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hC0)
            linarith only [this]
          have t2 : |χ (((y p.1).state p.2).lam ρ * x) *
              (((y p.1).state p.2).q * (dSpace (T p.1) ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) *
                ((y p.1).state p.2).lam ρ) - profW' ν ((y p.1).β p.2) x)| ≤ 2 * Cbox ^ 3 * (1 + X₀) ^ 2 := by
            rw [abs_mul]
            have := mul_le_mul hχb hb4 (abs_nonneg _) zero_le_one
            linarith only [this]
          have hpos_m : 0 ≤ |Mχ'| * (Cbox ^ 3 * (1 + X₀) ^ 2) := mul_nonneg (abs_nonneg _) hA_nn
          exact (abs_add_le _ _).trans (by linarith only [t1, t2, hA_nn, hpos_m])
        have hsu := mul_le_mul hx_le htu (abs_nonneg _) (by linarith only [hX1])
        have hsv := mul_le_mul hx_le htv (abs_nonneg _) (by linarith only [hX1])
        have htot_nn : 0 ≤ (|Mχ'| + 1) * Cbox ^ 3 * (1 + X₀) ^ 3 := by positivity
        dsimp only [M]
        linarith only [hsu, hsv, htot_nn]
      · obtain ⟨z1, z2⟩ := hfar x hgt
        rw [(hdil_eq p hpD x hx).1, (hdil_eq p hpD x hx).2, z1, z2]
        simp only [zero_mul, add_zero, mul_zero, neg_zero, abs_zero]
        dsimp only [M]; positivity
    have hFa_env_D : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (M : ℝ) (k : ℕ), ∀ p ∈ U, ∀ x ≥ 0,
        |refFaU ν ((y p.1).β p.2) x| + |refFaV ν ((y p.1).β p.2) x| ≤ M * (1 + x) ^ k := by
      intro p₀ hp₀
      obtain ⟨U, hU, _, Cbox, _, _, hbd⟩ := hloc_box p₀ hp₀
      refine ⟨U, hU, 2 * Cbox, 4, fun p hp x hx => ?_⟩
      obtain ⟨-, -, -, -, h1, h2, -⟩ := (hbd p hp).2.2.2.2.2.2.2.2.2.1 x hx
      linarith
    have hG1_env_D : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (M : ℝ) (k : ℕ), ∀ p ∈ U, ∀ x ≥ 0,
        |(1 - χ (((y p.1).state p.2).lam ρ * x)) * refFaU ν ((y p.1).β p.2) x| +
          |(1 - χ (((y p.1).state p.2).lam ρ * x)) * refFaV ν ((y p.1).β p.2) x| ≤ M * (1 + x) ^ k := by
      intro p₀ hp₀
      obtain ⟨U, hU, _, Cbox, _, _, hbd⟩ := hloc_box p₀ hp₀
      refine ⟨U, hU, 4 * Cbox, 4, fun p hp x hx => ?_⟩
      obtain ⟨-, -, -, -, h1, h2, -⟩ := (hbd p hp).2.2.2.2.2.2.2.2.2.1 x hx
      have h1χ : |1 - χ (((y p.1).state p.2).lam ρ * x)| ≤ 2 := by
        have := hχ.2.2.1 (((y p.1).state p.2).lam ρ * x); rw [abs_le]; constructor <;> linarith [this.1, this.2]
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul h1χ h1 (abs_nonneg _) zero_le_two
      have t2 := mul_le_mul h1χ h2 (abs_nonneg _) zero_le_two
      linarith
    have hc1 := hsigma_cont_of_poly
      (fun p x => dilOp (((y p.1).state p.2).cutVu ν ρ χ (F p.1)) x)
      (fun p x => dilOp (((y p.1).state p.2).cutVv ν ρ χ (T p.1)) x) hcDV_u hcDV_v hDV_env
    have hc2 := hsigma_cont_of_poly
      (fun p x => refFaU ν ((y p.1).β p.2) x)
      (fun p x => refFaV ν ((y p.1).β p.2) x) hcFaU hcFaV hFa_env_D
    have hc3 := hsigma_cont_of_poly
      (fun p x => (1 - χ (((y p.1).state p.2).lam ρ * x)) * refFaU ν ((y p.1).β p.2) x)
      (fun p x => (1 - χ (((y p.1).state p.2).lam ρ * x)) * refFaV ν ((y p.1).β p.2) x)
      (((continuousOn_const (c := (1 : ℝ))).sub hcχ_dx).mul hcFaU)
      (((continuousOn_const (c := (1 : ℝ))).sub hcχ_dx).mul hcFaV) hG1_env_D
    refine (((hcA_D.add hc1).sub (((continuousOn_const (c := (2 : ℝ))).mul hcb_D).mul hc2)).sub hc3).congr fun p hp => ?_
    have hβp := hβmin_D p hp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dite_eq_left hβp]; rfl
  -- (2b) Joint `(p, x)` continuity & local polynomial envelopes for `Wu, Wv, EWu, Ru, Rv`
  let Wu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWu Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Wv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWv Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let EWu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x => √(profEvalE ν ((y p.1).β p.2) x) * Wu p x
  let Ru : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRu Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Rv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRv Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  have hcRu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Ru q.1 q.2) (Dset ×ˢ Ici 0) := by
    have h1 := (hcUu_dx.sub ((liftD (hQ_cont .weak)).mul (hcPhiU .weak))).sub
      ((liftD (hQ_cont .amp)).mul (hcPhiU .amp))
    exact h1.congr fun q hq => by
      have hβp := hβmin_D q.1 hq.1
      dsimp only [Ru]; simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβp]; unfold ChartState.remRu; rfl
  have hcRv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Rv q.1 q.2) (Dset ×ˢ Ici 0) := by
    have h1 := (hcUv_dx.sub ((liftD (hQ_cont .weak)).mul (hcPhiV .weak))).sub
      ((liftD (hQ_cont .amp)).mul (hcPhiV .amp))
    exact h1.congr fun q hq => by
      have hβp := hβmin_D q.1 hq.1
      dsimp only [Rv]; simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβp]; unfold ChartState.remRv; rfl
  have hcWu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wu q.1 q.2) (Dset ×ˢ Ici 0) := by
    have h1 := hcRu.sub ((liftD hck).mul hcFaU)
    exact h1.congr fun q hq => by
      have hβp := hβmin_D q.1 hq.1
      dsimp only [Wu, Ru]; simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβp]; unfold ChartState.filtWu; rfl
  have hcWv : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wv q.1 q.2) (Dset ×ˢ Ici 0) := by
    have h1 := hcRv.sub ((liftD hck).mul hcFaV)
    exact h1.congr fun q hq => by
      have hβp := hβmin_D q.1 hq.1
      dsimp only [Wv, Rv]; simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left hβp]; unfold ChartState.filtWv; rfl
  have hcEWu : ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => EWu q.1 q.2) (Dset ×ˢ Ici 0) :=
    (Real.continuous_sqrt.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcprofW)).mul hcWu
  have hEnv_2b : ∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (Cenv : ℝ) (m : ℕ), 0 ≤ Cenv ∧
      ∀ p ∈ U, ∀ x ≥ 0, |EWu p x| ≤ Cenv * (1 + x) ^ m ∧ |Ru p x| + |Rv p x| ≤ Cenv * (1 + x) ^ m := by
    clear hmodeQ_ext hremPsi_ext htoTheta_c htoΩ_c htoΩ_m hRemPsi_cont hQ_cont hsigma_cont_of_poly
      hdPhaseG_cont hcRu hcRv hcWu hcWv hcEWu hcF_dx hcT_dx hcdF_dx hcdT_dx hcprofF hcprofF' hcprofW
      hcprofW' hcFaU hcFaV hcχ_dx hcχ'_dx hcVu_dx hcVv_dx hcUu_dx hcUv_dx hcPhiU hcPhiV
    intro p₀ hp₀
    obtain ⟨U, hU, X₀, Cbox, hX₀, hC1, hbd⟩ := hloc_box p₀ hp₀
    let Cenv := 20 * Cbox ^ 3
    refine ⟨U ∩ Dset, Filter.inter_mem hU self_mem_nhdsWithin, Cenv, 4, by dsimp only [Cenv]; positivity,
      fun p ⟨hpU, hpD⟩ x hx => ?_⟩
    have hβp := hβmin_D p hpD
    obtain ⟨hfar, hq, hΘ, hWh, _, hb, hk, hQw, hQa, hprof, hpw, hFT⟩ := hbd p hpU
    obtain ⟨hf, -, -, hE, hFaU, hFaV, hphi⟩ := hprof x hx
    obtain ⟨hF, hT, -, -⟩ := hFT (((y p.1).state p.2).lam ρ * x)
    have hx1 : 1 ≤ 1 + x := by linarith
    have hx14 : (1 + x) ≤ (1 + x) ^ 4 := by
      calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
        _ ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx04 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ hx1
    have hC0 : 0 ≤ Cbox := by linarith only [hC1]
    have hC2 : Cbox ≤ Cbox ^ 2 := by nlinarith only [hC1]
    have hC3 : Cbox ^ 2 ≤ Cbox ^ 3 := by nlinarith only [hC1, hC2]
    have hχb : |χ (((y p.1).state p.2).lam ρ * x)| ≤ 1 := by
      have := hχ.2.2.1 (((y p.1).state p.2).lam ρ * x); rw [abs_le]; exact ⟨by linarith only [this.1], this.2⟩
    have hν_abs : |ν| ≤ 1 := by rw [abs_of_pos (hν0 Φ)]; exact (hνI Φ).2
    have hVu_b : |((y p.1).state p.2).cutVu ν ρ χ (F p.1) x| ≤ 2 * Cbox ^ 2 * (1 + x) ^ 4 := by
      show |χ _ * (((y p.1).state p.2).q * ν * F _ _ _ - profF ν _ x)| ≤ _
      rw [abs_mul]
      have h1 : |((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x)| ≤ Cbox ^ 2 := by
        rw [abs_mul, abs_mul]
        have hqν : |((y p.1).state p.2).q| * |ν| ≤ Cbox :=
          (mul_le_mul hq hν_abs (abs_nonneg _) hC0).trans (by linarith only [])
        exact (mul_le_mul hqν hF (abs_nonneg _) hC0).trans (le_of_eq (by ring))
      have h1' : Cbox ^ 2 ≤ Cbox ^ 2 * (1 + x) ^ 4 := le_mul_of_one_le_right (sq_nonneg _) hx04
      have h2' : Cbox * (1 + x) ^ 2 ≤ Cbox ^ 2 * (1 + x) ^ 4 :=
        mul_le_mul hC2 hx24 (sq_nonneg _) (sq_nonneg _)
      have h2 : |((y p.1).state p.2).q * ν * F p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) - profF ν ((y p.1).β p.2) x| ≤
          2 * Cbox ^ 2 * (1 + x) ^ 4 :=
        (abs_sub _ _).trans (by linarith only [h1, hf, h1', h2'])
      exact (mul_le_mul hχb h2 (abs_nonneg _) zero_le_one).trans (by linarith only [])
    have hVv_b : |((y p.1).state p.2).cutVv ν ρ χ (T p.1) x| ≤ 4 * Cbox ^ 2 * (1 + x) ^ 4 := by
      rcases le_or_gt x X₀ with hle | hgt
      · show |χ _ * (((y p.1).state p.2).q * (T _ _ _ - _) - profW ν _ x + _)| ≤ _
        rw [abs_mul]
        have hwx := hpw x ⟨hx, hle⟩
        have h1 : |((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
            ((y p.1).state p.2).Theta ρ)| ≤ 2 * Cbox ^ 2 := by
          rw [abs_mul]
          have hTΘ : |T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) - ((y p.1).state p.2).Theta ρ| ≤ 2 * Cbox :=
            (abs_sub _ _).trans (by linarith only [hT, hΘ])
          exact (mul_le_mul hq hTΘ (abs_nonneg _) hC0).trans (le_of_eq (by ring))
        have h2 := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 hwx)) hWh)
        have h4' : 4 * Cbox ^ 2 ≤ 4 * Cbox ^ 2 * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) hx04
        have h2' : |((y p.1).state p.2).q * (T p.1 ((y p.1).τ p.2) (((y p.1).state p.2).lam ρ * x) -
            ((y p.1).state p.2).Theta ρ) - profW ν ((y p.1).β p.2) x + ((y p.1).state p.2).Wh| ≤
            4 * Cbox ^ 2 * (1 + x) ^ 4 := by linarith only [h2, hC2, h4']
        exact (mul_le_mul hχb h2' (abs_nonneg _) zero_le_one).trans (by linarith only [])
      · show |χ _ * _| ≤ _; rw [(hfar x hgt).1, zero_mul, abs_zero]; positivity
    have hQw' : |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak| ≤ Cbox := by
      simpa [dite_eq_left hβp] using hQw
    have hQa' : |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp| ≤ Cbox := by
      simpa [dite_eq_left hβp] using hQa
    have hphi_w := hphi hβp .weak
    have hphi_a := hphi hβp .amp
    have hR_sum : |Ru p x| + |Rv p x| ≤ 12 * Cbox ^ 2 * (1 + x) ^ 4 := by
      dsimp only [Ru, Rv]; simp only [dite_eq_left hβp]
      unfold ChartState.remRu ChartState.remRv ChartState.augUu ChartState.augUv
      change |((y p.1).state p.2).cutVu ν ρ χ (F p.1) x + ((y p.1).state p.2).b * refFaU ν ((y p.1).β p.2) x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .weak x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .amp x| +
        |((y p.1).state p.2).cutVv ν ρ χ (T p.1) x + ((y p.1).state p.2).b * refFaV ν ((y p.1).β p.2) x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .weak x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .amp x| ≤
        12 * Cbox ^ 2 * (1 + x) ^ 4
      have hbFaU : |((y p.1).state p.2).b * refFaU ν ((y p.1).β p.2) x| ≤ Cbox ^ 2 * (1 + x) ^ 4 := by
        rw [abs_mul]; exact (mul_le_mul hb hFaU (abs_nonneg _) hC0).trans (le_of_eq (by ring))
      have hbFaV : |((y p.1).state p.2).b * refFaV ν ((y p.1).β p.2) x| ≤ Cbox ^ 2 * (1 + x) ^ 4 := by
        rw [abs_mul]; exact (mul_le_mul hb hFaV (abs_nonneg _) hC0).trans (le_of_eq (by ring))
      have hU_sum : |((y p.1).state p.2).cutVu ν ρ χ (F p.1) x + ((y p.1).state p.2).b * refFaU ν ((y p.1).β p.2) x| +
          |((y p.1).state p.2).cutVv ν ρ χ (T p.1) x + ((y p.1).state p.2).b * refFaV ν ((y p.1).β p.2) x| ≤
          8 * Cbox ^ 2 * (1 + x) ^ 4 := by
        have t1 := abs_add_le (((y p.1).state p.2).cutVu ν ρ χ (F p.1) x) (((y p.1).state p.2).b * refFaU ν ((y p.1).β p.2) x)
        have t2 := abs_add_le (((y p.1).state p.2).cutVv ν ρ χ (T p.1) x) (((y p.1).state p.2).b * refFaV ν ((y p.1).β p.2) x)
        linarith only [t1, t2, hVu_b, hVv_b, hbFaU, hbFaV]
      have hpw_b : |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .weak x| +
          |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .weak x| ≤
          Cbox ^ 2 * (1 + x) ^ 4 := by
        rw [abs_mul, abs_mul, ← mul_add]
        have := mul_le_mul hQw' (hphi_w.trans (mul_le_mul_of_nonneg_left hx14 hC0)) (by positivity) hC0
        linarith only [this]
      have hpa_b : |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .amp x| +
          |((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .amp x| ≤
          Cbox ^ 2 * (1 + x) ^ 4 := by
        rw [abs_mul, abs_mul, ← mul_add]
        have := mul_le_mul hQa' (hphi_a.trans (mul_le_mul_of_nonneg_left hx14 hC0)) (by positivity) hC0
        linarith only [this]
      have htri1 := (abs_sub (((y p.1).state p.2).cutVu ν ρ χ (F p.1) x + ((y p.1).state p.2).b * refFaU ν ((y p.1).β p.2) x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .weak x)
          (((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiU .amp x)).trans
        (add_le_add (abs_sub _ _) le_rfl)
      have htri2 := (abs_sub (((y p.1).state p.2).cutVv ν ρ χ (T p.1) x + ((y p.1).state p.2).b * refFaV ν ((y p.1).β p.2) x -
          ((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .weak * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .weak x)
          (((y p.1).state p.2).modeQ Φ.PF ρ χ (F p.1) (T p.1) hβp .amp * (Φ.PF.five ((y p.1).β p.2) hβp).phiV .amp x)).trans
        (add_le_add (abs_sub _ _) le_rfl)
      have hCX4 : 0 ≤ Cbox ^ 2 * (1 + x) ^ 4 := by positivity
      linarith only [htri1, htri2, hU_sum, hpw_b, hpa_b, hCX4]
    have hWu_b : |Wu p x| ≤ 13 * Cbox ^ 2 * (1 + x) ^ 4 := by
      have h1 : Wu p x = Ru p x - (y p.1).k p.2 * refFaU ν ((y p.1).β p.2) x := by
        dsimp only [Wu, Ru]; simp only [dite_eq_left hβp]; unfold ChartState.filtWu; rfl
      rw [h1]
      have hkFa : |(y p.1).k p.2 * refFaU ν ((y p.1).β p.2) x| ≤ Cbox ^ 2 * (1 + x) ^ 4 := by
        rw [abs_mul]; exact (mul_le_mul hk hFaU (abs_nonneg _) hC0).trans (le_of_eq (by ring))
      exact (abs_sub _ _).trans (by linarith only [hR_sum, hkFa, abs_nonneg (Rv p x)])
    have hsqrtE : √(profEvalE ν ((y p.1).β p.2) x) ≤ Cbox := by
      have h1 : √(profEvalE ν ((y p.1).β p.2) x) ≤ √Cbox := Real.sqrt_le_sqrt hE
      have h2 : √Cbox ≤ Cbox := by
        rw [Real.sqrt_le_left hC0]; exact hC2
      exact h1.trans h2
    have hR_to_C : 12 * Cbox ^ 2 * (1 + x) ^ 4 ≤ Cenv * (1 + x) ^ 4 := by
      dsimp only [Cenv]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC3, sq_nonneg Cbox]) (by positivity)
    refine ⟨?_, hR_sum.trans hR_to_C⟩
    dsimp only [EWu]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmulE := mul_le_mul hsqrtE hWu_b (abs_nonneg _) hC0
    have h13 : 13 * Cbox ^ 3 * (1 + x) ^ 4 ≤ Cenv * (1 + x) ^ 4 := by
      dsimp only [Cenv]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC0, hC2, hC3]) (by positivity)
    linarith only [hmulE, h13]
  -- (2c-C1) `ContDiffOn ℝ 1` in `s` on `J` via `cont_inputs_part2_C1_s`!
  have hC1_s := cont_inputs_part2_C1_s Φ.PF hρ hK₀
    (fun β hβ => let h := hβM_split β hβ; ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    hA_c1 hμ_c1 (fun i θ => (hmodeQ_ext i).2.2 θ) (fun j θ => (hremPsi_ext j).2.2 θ)
    htraj hdenom hcdk
  exact ⟨hdPhaseG_cont, ⟨hcWu, hcWv, hcEWu, hcRu, hcRv, hEnv_2b⟩,
    hQ_cont, fun j _ => hRemPsi_cont j, hRemPsi_cont .fast, hC1_s⟩

/-- **Headline M7.3 Part (2) (`FinalData`)**. -/
theorem cont_inputs_part2_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ContInputsPart2Prop Φ.PF :=
  cont_inputs_part2_pack (SmoothPack.ofFinal Φ)

end ThermoBlowup.Dyn.Final.M


