import ThermoBlowup.ChartPart2
import ThermoBlowup.DatumPhase
import ThermoBlowup.FinalMainsec
import Batteries.Tactic.OpenPrivate

/-!
# Proposition `rc9:chart` for the final family

`rc9_chart_part_a_final`, `rc9_chart_of_repaired` are copies of `VIIC.rc9_chart_part_a_of`, `VIIC.rc9_chart_of` in which
the regularity input is asked only beyond a threshold in `β` and on boxes on which the chart velocity is defined
(`2𝒲̇ ≤ pB`), as in Section `rc9:local`. `rc9_chart_final` proves the proposition for the final family from
Theorem `rc9:admissible` for the same cuts.
-/

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn.VIIC ThermoBlowup.ChartC1

open private scalar_phi_C1_of_reg continuousOn_lift_subtype beta_ch_exists_of_mu K_bounds_of_chart_ode
  tau_sup_lt_tmax_of_bdd intervalToEReal mem_iff_lt_intervalToEReal chart_param_flow_open IsChartTrajOpen
  phase_hasDerivWithinAt_of_open
  from ThermoBlowup.DynVIIC9

/-- The inputs of Proposition `rc9:chart`, with the regularity clause beyond a threshold. -/
def ChartInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  -- (1) Part III profile asymptotics (`assemblev3:mu`, `prof:bounds`)
  (∃ (Nmu : PosPoly) (β_asy : ℝ), max βmin 1 < β_asy ∧
    ∀ β ≥ β_asy, 1 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
      0 ≤ refMu ν β ∧ refMu ν β ≤ Nmu.eval (refA ν β) * β ^ (-ν⁻¹)) ∧
  -- (2) Reflected `C¹` regularity of `(σ(U), ℓ(R))`, `∂_h (σ(U))`, and the evolution identity on `G = 0`
  (∃ βr : ℝ, ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ) (τmax : (Fin 4 → ℝ) → EReal)
    (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ), βr ≤ βch → 0 < K₀ →
    (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
    IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T → ChartPart2 PF ρ χ βch K₀ τmax F T) ∧
  -- (3) Initial transversality `1 / 2 ≤ ∂_h G(y₀(θ))` for large `β₀` (paper lines 30314–30320)
  (∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ βtrans : ℝ, max βmin 1 < βtrans ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βtrans ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
        let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
        let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
        let k₀ := pinFnAt wPin ν β₀
          (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
        let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
        1 / 2 ≤ y₀m.dPhaseG PF ρ χ Fconst Tconst hβ₀)

set_option maxHeartbeats 800000 in
/-- **Proposition `rc9:chart` (a)** with the regularity clause as a hypothesis. -/
theorem rc9_chart_part_a_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hReg : rc9_reg_statement' PF)
    {βch K₀ : ℝ} {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ}
    {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (hβch_reg : ∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (refA ν) β ∧ DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refP ν)) (Icc β₁ β₂))
    (hβch_gt : max βmin 1 < βch) (hK₀ : 0 < K₀)
    (hdenom : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), calWdot β < pExp ρ * chartB ρ β K)
    (hflow : IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T) (hP2 : ChartPart2 PF ρ χ βch K₀ τmax F T) :
    let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    let E := ℝ × ℝ × ℝ × ℝ
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    let Ω₀ : Set (Θ × (E × ℝ)) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    ∃ (Gext : Θ → E × ℝ → ℝ) (Φext : Θ → E × ℝ → E),
      IsOpen Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => Gext q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2) Ω₀ ∧
      (∀ θ : Θ, ContDiffOn ℝ 1 (Gext θ) {p | (θ, p) ∈ Ω₀}) ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => Φext q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2) Ω₀ ∧
      (∀ θ : Θ, ContDiffOn ℝ 1 (Φext θ) {p | (θ, p) ∈ Ω₀}) ∧
      (∀ q ∈ Ω₀, (Φext q.1 q.2).1 = (stOf q.2).phiBeta ν ρ ∧
        (Φext q.1 q.2).2.1 = (stOf q.2).phiK ν ∧
        (Φext q.1 q.2).2.2.2 = (stOf q.2).phiTau ρ) ∧
      (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
        let ys := stOf q.2
        Gext q.1 q.2 = ys.gaugeG PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
        dPhase (Gext q.1) q.2 = ys.dPhaseG PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
        Φext q.1 q.2 = (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F q.1.1) (T q.1.1) hβ,
          ys.phiTau ρ)) ∧
      (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
        y.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
          {s | 0 ≤ s ∧ (s : EReal) < smax} →
        ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
          let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F θ.1) (T θ.1) hβ,
            ys.phiTau ρ);
          -(fderiv ℝ (Gext θ) p (Φval, (0 : ℝ))) =
            chartPhaseRhsH0 PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ) := by
  have hβch1 : 1 < βch := lt_of_le_of_lt (le_max_right _ _) hβch_gt
  have hβch_min : βmin < βch := lt_of_le_of_lt (le_max_left _ _) hβch_gt
  obtain ⟨hsig_c, hdsig_c, hsig_1, hpin_c, hdpin_c, hpin_1, hdh_sig, hpde_in⟩ :=
    hP2
  obtain ⟨hc_phiB, hc_phiK, hc_phiT, hc_P⟩ :=
    scalar_phi_C1_of_reg PF ρ hν1 hν2 hρ hReg hβch_reg hβch1 hK₀ hdenom
  let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
  let E := ℝ × ℝ × ℝ × ℝ
  let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
  let U0 : Set (E × ℝ) :=
    {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧ -1 / 4 < p.2 ∧ p.2 < 1 / 4}
  let Ω₀ : Set (Θ × (E × ℝ)) :=
    {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
         (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
  have hU0_open : IsOpen U0 := by
    have hc1 : Continuous (fun p : E × ℝ => p.1.1) := continuous_fst.comp continuous_fst
    have hc2 : Continuous (fun p : E × ℝ => p.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hc3 : Continuous (fun p : E × ℝ => p.2) := continuous_snd
    have hEq : U0 = {p : E × ℝ | βch < p.1.1} ∩ ({p : E × ℝ | K₀ / 4 < p.1.2.1} ∩
        ({p : E × ℝ | p.1.2.1 < 2 * K₀} ∩ ({p : E × ℝ | -1 / 4 < p.2} ∩ {p : E × ℝ | p.2 < 1 / 4}))) := by
      ext p; simp [U0]
    rw [hEq]
    refine (isOpen_lt continuous_const hc1).inter ?_
    refine (isOpen_lt continuous_const hc2).inter ?_
    refine (isOpen_lt hc2 continuous_const).inter ?_
    exact (isOpen_lt continuous_const hc3).inter (isOpen_lt hc3 continuous_const)
  have hΩ₀_open : IsOpen Ω₀ := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hU_mem : Prod.snd ⁻¹' U0 ∈ 𝓝 q :=
      (hU0_open.preimage continuous_snd).mem_nhds ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩
    obtain ⟨δ, hδ, hδ_open⟩ := hflow.2.1 q.1.1 q.1.2 |q.2.1.2.2.2| (abs_nonneg _) hq.2.2.2.2.2 1 one_pos
    have hball_mem : {q' : Θ × (E × ℝ) |
        (∀ i : Fin 4, |q'.1.1 i - q.1.1 i| < δ) ∧ abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|) < δ} ∈ 𝓝 q := by
      have h1 : {q' : Θ × (E × ℝ) | dist q'.1.1 q.1.1 < δ} ∈ 𝓝 q :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst |>.dist continuous_const)
          continuous_const).mem_nhds (by simp [hδ])
      have h2 : {q' : Θ × (E × ℝ) | abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|) < δ} ∈ 𝓝 q := by
        have hc : Continuous (fun q' : Θ × (E × ℝ) => abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|)) :=
          ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp
            continuous_snd).abs.sub continuous_const |>.abs
        exact (isOpen_lt hc continuous_const).mem_nhds (by simp [hδ])
      refine Filter.mem_of_superset (inter_mem h1 h2) fun q' hq' => ⟨fun i => ?_, hq'.2⟩
      have hi : dist (q'.1.1 i) (q.1.1 i) ≤ dist q'.1.1 q.1.1 := dist_le_pi_dist q'.1.1 q.1.1 i
      rw [Real.dist_eq] at hi
      exact lt_of_le_of_lt hi hq'.1
    refine Filter.mem_of_superset (inter_mem hU_mem hball_mem) fun q' hq' => ?_
    have hτ' := (hδ_open q'.1.1 q'.1.2 hq'.2.1 |q'.2.1.2.2.2| (abs_nonneg _) hq'.2.2).1
    exact ⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2.1, hq'.1.2.2.2.1, hq'.1.2.2.2.2, hτ'⟩
  have hsub_U0 : ∀ θ : Θ, {p : E × ℝ | (θ, p) ∈ Ω₀} ⊆ U0 := fun _ _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hslice_open : ∀ θ : Θ, IsOpen {p : E × ℝ | (θ, p) ∈ Ω₀} := fun θ =>
    hΩ₀_open.preimage (continuous_const.prodMk continuous_id)
  let reflOf : (Θ → E × ℝ → ℝ) → (Θ → E × ℝ → ℝ) := fun g θ p =>
    if 0 ≤ p.1.2.2.2 then g θ p
    else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
         g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
  let sigmaExt : Θ → E × ℝ → ℝ := reflOf fun θ p =>
    if hβ : βmin ≤ p.1.1 then
      (PF.five p.1.1 hβ).sigmaFn ((stOf p).augUu ν ρ χ (F θ.1)) ((stOf p).augUv ν ρ χ (T θ.1))
    else 0
  let pinExt : Θ → E × ℝ → ℝ := reflOf fun θ p =>
    if hβ : βmin ≤ p.1.1 then
      pinFnAt wPin ν p.1.1
        ((stOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
        ((stOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
    else 0
  let Gext : Θ → E × ℝ → ℝ := fun θ p => (stOf p).b - p.1.2.2.1 - sigmaExt θ p
  let Φext : Θ → E × ℝ → E := fun θ p =>
    ((stOf p).phiBeta ν ρ, (stOf p).phiK ν,
      (stOf p).P ν * (pinExt θ p - p.1.2.2.1), (stOf p).phiTau ρ)
  -- `b - k` is `C¹` independent of `θ`
  have hbk_1 : ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) U0 := by
    unfold ChartState.b
    exact (((((contDiffOn_const.mul contDiffOn_snd).exp).sub contDiffOn_const).div_const 2).sub
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffOn)
  have hk_1 : ContDiffOn ℝ 1 (fun p : E × ℝ => p.1.2.2.1) U0 :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hG1 : ∀ θ : Θ, ContDiffOn ℝ 1 (Gext θ) {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hbk_1.mono (hsub_U0 θ)).sub (hsig_1 θ)
  have hΦk1 : ∀ θ : Θ, ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).P ν * (pinExt θ p - p.1.2.2.1))
      {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hc_P.mono (hsub_U0 θ)).mul ((hpin_1 θ).sub (hk_1.mono (hsub_U0 θ)))
  have hΦ1 : ∀ θ : Θ, ContDiffOn ℝ 1 (Φext θ) {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hc_phiB.mono (hsub_U0 θ)).prodMk ((hc_phiK.mono (hsub_U0 θ)).prodMk
      ((hΦk1 θ).prodMk (hc_phiT.mono (hsub_U0 θ))))
  -- Joint continuity of `Gext`, `fderiv Gext`, `Φext`, `fderiv Φext` on `Ω₀`
  have hGc : ContinuousOn (fun q : Θ × (E × ℝ) => Gext q.1 q.2) Ω₀ :=
    (hbk_1.continuousOn.comp continuousOn_snd fun q hq => hsub_U0 q.1 hq).sub hsig_c
  have hdGc : ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2) Ω₀ := by
    have heq : EqOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2)
        (fun q : Θ × (E × ℝ) => fderiv ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 -
          fderiv ℝ (sigmaExt q.1) q.2) Ω₀ := by
      intro q hq
      have h1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
        ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
          (by norm_num)
      have h2 : DifferentiableAt ℝ (sigmaExt q.1) q.2 :=
        ((hsig_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
      exact fderiv_sub h1 h2
    refine ((hbk_1.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd
      (fun q hq => hsub_U0 q.1 hq) |>.sub hdsig_c).congr heq
  have hΦc : ContinuousOn (fun q : Θ × (E × ℝ) => Φext q.1 q.2) Ω₀ := by
    have hmap : MapsTo (Prod.snd : Θ × (E × ℝ) → E × ℝ) Ω₀ U0 := fun q hq => hsub_U0 q.1 hq
    have hc1 := hc_phiB.continuousOn.comp continuousOn_snd hmap
    have hc2 := hc_phiK.continuousOn.comp continuousOn_snd hmap
    have hc3 := (hc_P.continuousOn.comp continuousOn_snd hmap).mul
      (hpin_c.sub (hk_1.continuousOn.comp continuousOn_snd hmap))
    have hc4 := hc_phiT.continuousOn.comp continuousOn_snd hmap
    exact hc1.prodMk (hc2.prodMk (hc3.prodMk hc4))
  have hdΦc : ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2) Ω₀ := by
    have hmap : MapsTo (Prod.snd : Θ × (E × ℝ) → E × ℝ) Ω₀ U0 := fun q hq => hsub_U0 q.1 hq
    have hd1 := (hc_phiB.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hd2 := (hc_phiK.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hd4 := (hc_phiT.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hdP := (hc_P.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hdk := (hk_1.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hcP := hc_P.continuousOn.comp continuousOn_snd hmap
    have hck := hk_1.continuousOn.comp continuousOn_snd hmap
    have hd3 : ContinuousOn (fun q : Θ × (E × ℝ) =>
        fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2) Ω₀ := by
      have heq : EqOn (fun q : Θ × (E × ℝ) =>
            fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2)
          (fun q : Θ × (E × ℝ) =>
            (stOf q.2).P ν • (fderiv ℝ (pinExt q.1) q.2 - fderiv ℝ (fun p : E × ℝ => p.1.2.2.1) q.2) +
            (pinExt q.1 q.2 - q.2.1.2.2.1) • fderiv ℝ (fun p : E × ℝ => (stOf p).P ν) q.2) Ω₀ := by
        intro q hq
        have hP_d : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).P ν) q.2 :=
          ((hc_P q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
            (by norm_num)
        have hp_d : DifferentiableAt ℝ (pinExt q.1) q.2 :=
          ((hpin_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt
            (by norm_num)
        have hk_d : DifferentiableAt ℝ (fun p : E × ℝ => p.1.2.2.1) q.2 :=
          ((hk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
            (by norm_num)
        have hmul : fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2 =
            (stOf q.2).P ν • fderiv ℝ (fun p : E × ℝ => pinExt q.1 p - p.1.2.2.1) q.2 +
            (pinExt q.1 q.2 - q.2.1.2.2.1) • fderiv ℝ (fun p : E × ℝ => (stOf p).P ν) q.2 :=
          fderiv_mul hP_d (hp_d.sub hk_d)
        have hsub' : fderiv ℝ (fun p : E × ℝ => pinExt q.1 p - p.1.2.2.1) q.2 =
            fderiv ℝ (pinExt q.1) q.2 - fderiv ℝ (fun p : E × ℝ => p.1.2.2.1) q.2 :=
          fderiv_sub hp_d hk_d
        exact hmul.trans (by rw [hsub'])
      exact ((hcP.smul (hdpin_c.sub hdk)).add ((hpin_c.sub hck).smul hdP)).congr heq
    have heqΦ : EqOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2)
        (fun q : Θ × (E × ℝ) =>
          (fderiv ℝ (fun p : E × ℝ => (stOf p).phiBeta ν ρ) q.2).prod
            ((fderiv ℝ (fun p : E × ℝ => (stOf p).phiK ν) q.2).prod
              ((fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2).prod
                (fderiv ℝ (fun p : E × ℝ => (stOf p).phiTau ρ) q.2)))) Ω₀ := by
      intro q hq
      have d1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiBeta ν ρ) q.2 :=
        ((hc_phiB q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      have d2 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiK ν) q.2 :=
        ((hc_phiK q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      have d3 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2 :=
        ((hΦk1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
      have d4 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiTau ρ) q.2 :=
        ((hc_phiT q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      exact (d1.hasFDerivAt.prodMk (d2.hasFDerivAt.prodMk (d3.hasFDerivAt.prodMk d4.hasFDerivAt))).fderiv
    have hprodCLM : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        {f : Θ × (E × ℝ) → (X →L[ℝ] Y)} {g : Θ × (E × ℝ) → (X →L[ℝ] Z)},
        ContinuousOn f Ω₀ → ContinuousOn g Ω₀ →
        ContinuousOn (fun q => (f q).prod (g q)) Ω₀ := by
      intro X Y Z _ _ _ _ _ _ f g hf hg q₀ hq₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hf q₀ hq₀) ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hg q₀ hq₀) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist => ?_⟩
      have hd1 : ‖f q - f q₀‖ < ε := by
        simpa [dist_eq_norm] using h1 hq (lt_of_lt_of_le hdist (min_le_left _ _))
      have hd2 : ‖g q - g q₀‖ < ε := by
        simpa [dist_eq_norm] using h2 hq (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [dist_eq_norm]
      have hle : ‖(f q).prod (g q) - (f q₀).prod (g q₀)‖ ≤ max ‖f q - f q₀‖ ‖g q - g q₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) (le_max_left _ _)) fun x => ?_
        have heq : ((f q).prod (g q) - (f q₀).prod (g q₀)) x = ((f q - f q₀) x, (g q - g q₀) x) := by
          ext <;> simp
        rw [heq, Prod.norm_def]
        exact max_le (le_trans ((f q - f q₀).le_opNorm x)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
          (le_trans ((g q - g q₀).le_opNorm x)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
      exact lt_of_le_of_lt hle (max_lt hd1 hd2)
    have hprod_all := hprodCLM hd1 (hprodCLM hd2 (hprodCLM hd3 hd4))
    exact hprod_all.congr heqΦ
  refine ⟨Gext, Φext, hΩ₀_open, hGc, hdGc, hG1, hΦc, hdΦc, hΦ1,
    fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hpde_in⟩
  intro q hq hτ_nn hβ
  have hsig_eq : sigmaExt q.1 q.2 =
      (PF.five q.2.1.1 hβ).sigmaFn ((stOf q.2).augUu ν ρ χ (F q.1.1))
        ((stOf q.2).augUv ν ρ χ (T q.1.1)) := by
    simp only [sigmaExt, reflOf, hτ_nn, ↓reduceIte, hβ, ↓reduceDIte]
  have hpin_eq : pinExt q.1 q.2 =
      pinFnAt wPin ν q.2.1.1 ((stOf q.2).remRu PF ρ χ (F q.1.1) (T q.1.1) hβ)
        ((stOf q.2).remRv PF ρ χ (F q.1.1) (T q.1.1) hβ) := by
    simp only [pinExt, reflOf, hτ_nn, ↓reduceIte, hβ, ↓reduceDIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold ChartState.gaugeG; dsimp only [Gext]; rw [hsig_eq]
  · -- Derive `dPhase (Gext q.1) q.2 = dPhaseG` via `dhG_formula` algebra
    have hdbk : dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 = (stOf q.2).A := by
      have hd1 : HasDerivAt (fun h : ℝ => (Real.exp (2 * h) - 1) / 2 - q.2.1.2.2.1)
          (Real.exp (2 * q.2.2)) q.2.2 := by
        have he : HasDerivAt (fun h : ℝ => Real.exp (2 * h)) (Real.exp (2 * q.2.2) * (2 * 1)) q.2.2 :=
          ((hasDerivAt_id q.2.2).const_mul (2 : ℝ)).exp
        exact (((he.sub_const 1).div_const 2).sub_const q.2.1.2.2.1).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun h : ℝ => (stOf (q.2.1, h)).b - q.2.1.2.2.1)
          (dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2) q.2.2 := by
        have hdiff : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
          ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
        exact hdiff.hasFDerivAt.comp_hasDerivAt q.2.2 ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact hd2.unique hd1
    have h1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
      ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (sigmaExt q.1) q.2 :=
      ((hsig_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
    have hdG_sub : dPhase (Gext q.1) q.2 =
        dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 - dPhase (sigmaExt q.1) q.2 := by
      unfold dPhase
      have hfd : fderiv ℝ (fun p : E × ℝ => ((stOf p).b - p.1.2.2.1) - sigmaExt q.1 p) q.2 =
          fderiv ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 - fderiv ℝ (sigmaExt q.1) q.2 :=
        fderiv_sub h1 h2
      change (fderiv ℝ (fun p : E × ℝ => ((stOf p).b - p.1.2.2.1) - sigmaExt q.1 p) q.2) ((0 : E), (1 : ℝ)) = _
      rw [hfd, FunLike.coe_sub, Pi.sub_apply]
    obtain ⟨hsig_d1, hsig_d2⟩ := hdh_sig q hq hτ_nn hβ
    rw [hdG_sub, hdbk, hsig_d1, hsig_d2]
    unfold ChartState.dPhaseG
    dsimp only [stOf]
    ring
  · unfold ChartState.phik; dsimp only [Φext]; rw [hpin_eq]

set_option maxHeartbeats 1600000 in
/-- **Proposition `rc9:chart`** from the repaired inputs. -/
theorem rc9_chart_of_repaired {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' PF ρ C χ)
    (hReg : rc9_reg_statement' PF)
    (hIn : ChartInputs PF ρ C χ) :
    rc9_chart_statement' PF ρ C χ := by
  classical
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨⟨Nmu, β_asy, hβ_asy_gt, hmu_asy⟩, ⟨βr, hRegIn⟩, hTrans⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  obtain ⟨βch0, hβch0_gt, hβch0_asy, hβch0_prop⟩ :=
    beta_ch_exists_of_mu (C := C) hν1 hν2 hρ hpL hβ_asy_gt hmu_asy
  obtain ⟨βreg, hβreg_min, hReg_on⟩ := hReg hν1.le hν2
  obtain ⟨_, Nadm, _, _, βadm, _, _, hAdm_on⟩ := hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βtrans, hβtrans_gt, hTrans_on⟩ := hTrans M₀ Pf Pamp hPf1 hPamp1
  -- Threshold `β_b0` ensuring `(Nadm(a₀) + 1) * Δ₀ < 1 / 8`, hence `|familyB0| < 1 / 8` and `|familyH0| < 1 / 4`
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  let Ppoly : PosPoly := PosPoly.mul (PosPoly.add Nadm (PosPoly.const 1 one_pos)) M₀
  have htb0 : Tendsto (fun β : ℝ => Ppoly.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Ppoly (sub_pos.mpr hp1)
  obtain ⟨β_b0, hβ_b0⟩ := eventually_atTop.mp (htb0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  set βch : ℝ := max (max (max βch0 βreg) (max βadm βtrans)) (max β_b0 βr)
  have hβch_0 : βch0 ≤ βch := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβch_reg_le : βreg ≤ βch := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβch_adm : βadm ≤ βch := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβch_trans : βtrans ≤ βch := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβch_b0 : β_b0 ≤ βch := (le_max_left _ _).trans (le_max_right _ _)
  have hβch_r : βr ≤ βch := (le_max_right _ _).trans (le_max_right _ _)
  have hβch_gt : max βmin 1 < βch := lt_of_lt_of_le hβch0_gt hβch_0
  have hβch1 : 1 < βch := lt_of_le_of_lt (le_max_right _ _) hβch_gt
  have hβch_min : βmin < βch := lt_of_le_of_lt (le_max_left _ _) hβch_gt
  refine ⟨βch, hβch_gt, fun β hβ K hK =>
    let p := hβch0_prop β (hβch_0.trans hβ) K hK; ⟨p.1, p.2.1⟩, ?_⟩
  intro β₀ K₀ hβ₀ hβ₀_gt hK₀_lo hK₀_hi αOf hα_cont hα_range τmax F T hflow
  let F₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  let T₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
  have hK_sub : ∀ K ∈ Icc (K₀ / 4) (2 * K₀), K ∈ Icc (C.Kminus / 4) (2 * C.Kplus) := fun K hK =>
    ⟨by linarith [hK.1, hK₀_lo], by linarith [hK.2, hK₀_hi]⟩
  have hβch_reg' : ∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (refA ν) β ∧ DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refP ν)) (Icc β₁ β₂) := by
    intro β₁ β₂ h1 h2
    have r := hReg_on β₁ β₂ (hβch_reg_le.trans h1.le) h2
    exact ⟨fun β hβ => let s := r.1 β hβ; ⟨s.1.choose_spec.2.differentiableAt, s.2.1, s.2.2⟩,
      r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩
  have hdenom : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), calWdot β < pExp ρ * chartB ρ β K := by
    intro β hβ K hK
    have hp := (hβch0_prop β (hβch_0.trans hβ.le) K (hK_sub K (Ioo_subset_Icc_self hK))).1
    have hWpos : 0 < calWdot β := by
      unfold calWdot; have := Real.log_pos (lt_trans hβch1 hβ); positivity
    linarith
  obtain ⟨Gext, Φext, hΩ₀_open, hGc0, hdGc0, hG10, hΦc0, hdΦc0, hΦ10, hscal0, hagree0, hpde0⟩ :=
    rc9_chart_part_a_final PF ρ χ hν1 hν2 hρ hReg hβch_reg' hβch_gt hK₀_pos
      hdenom hflow (hRegIn βch K₀ F₀ T₀ τmax F T hβch_r hK₀_pos (fun β hβ K hK =>
        (hβch0_prop β (hβch_0.trans hβ.le) K (hK_sub K (Ioo_subset_Icc_self hK))).1) hflow)
  let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
  let E := ℝ × ℝ × ℝ × ℝ
  let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
  let Ω₀ : Set (Θ × (E × ℝ)) :=
    {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
         (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
  let Ω : Set (Θ × (E × ℝ)) := {q ∈ Ω₀ | 0 < dPhase (Gext q.1) q.2}
  have hdPhase_cont : ContinuousOn (fun q : Θ × (E × ℝ) => dPhase (Gext q.1) q.2) Ω₀ := by
    unfold dPhase
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.comp_continuousOn hdGc0
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h1 : Ω₀ ∈ 𝓝 q := hΩ₀_open.mem_nhds hq.1
    have h2 : {q' : Θ × (E × ℝ) | 0 < dPhase (Gext q'.1) q'.2} ∈ 𝓝 q :=
      (hdPhase_cont.continuousAt h1) (isOpen_Ioi.mem_nhds (show dPhase (Gext q.1) q.2 ∈ Ioi (0 : ℝ) from hq.2))
    exact inter_mem h1 h2
  -- Initial data `(z₀ θ, h₀ θ)` on `Θ`
  let h₀ : Θ → ℝ := fun θ => familyH0 PF β₀ hβ₀ (αOf θ.1)
  let k₀ : Θ → ℝ := fun θ =>
    let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)
    pinFnAt wPin ν β₀
      (y₀.remRu PF ρ χ (F θ.1) (T θ.1) hβ₀)
      (y₀.remRv PF ρ χ (F θ.1) (T θ.1) hβ₀)
  let z₀ : Θ → E := fun θ => (β₀, K₀, k₀ θ, 0)
  have hF0_eq : ∀ θ : Θ, ∀ X, F θ.1 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1) X ∧
      T θ.1 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1) X := fun θ X =>
    (hflow.1 θ.1 θ.2).2.2.2.2.2.2.2.1 X
  have hinit_same_rem : ∀ θ : Θ, ∀ y : ChartState, y.τ = 0 →
      y.remRu PF ρ χ (F θ.1) (T θ.1) =
        y.remRu PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.remRv PF ρ χ (F θ.1) (T θ.1) =
        y.remRv PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.augUu ν ρ χ (F θ.1) =
        y.augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.augUv ν ρ χ (T θ.1) =
        y.augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
    intro θ y hyτ
    have hZ : y.rawZu ν ρ (F θ.1) = y.rawZu ν ρ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.rawZv ν ρ (T θ.1) = y.rawZv ν ρ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;>
        simp only [ChartState.rawZu, ChartState.rawZv, hyτ,
          (hF0_eq θ _).1, (hF0_eq θ _).2]
    have hV : y.cutVu ν ρ χ (F θ.1) = y.cutVu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.cutVv ν ρ χ (T θ.1) = y.cutVv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;> simp only [ChartState.cutVu, ChartState.cutVv, hZ.1, hZ.2]
    have hU : y.augUu ν ρ χ (F θ.1) = y.augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.augUv ν ρ χ (T θ.1) = y.augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;> simp only [ChartState.augUu, ChartState.augUv, hV.1, hV.2]
    refine ⟨?_, ?_, hU.1, hU.2⟩
    · funext hβ' x; simp only [ChartState.remRu, ChartState.modeQ, hU.1, hU.2]
    · funext hβ' x; simp only [ChartState.remRv, ChartState.modeQ, hU.1, hU.2]
  -- Unconditional `|familyB0| < 1 / 8` and `|familyH0| < 1 / 4` from `rc9_admissible` + `β_b0`
  have hb0_small : ∀ θ : Θ, |familyB0 PF β₀ hβ₀ (αOf θ.1)| < 1 / 8 ∧ |h₀ θ| < 1 / 4 := by
    intro θ
    have hadm := (hAdm_on β₀ K₀ hβ₀ (hβch_adm.trans hβ₀_gt.le) hK₀_lo hK₀_hi).2 (αOf θ.1)
      (hα_range θ.1 θ.2)
    have hb_bd : |familyB0 PF β₀ hβ₀ (αOf θ.1)| ≤
        (Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) + 1 / 4) *
          deltaScale M₀ ρ (refA ν β₀) β₀ := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmu0 := hmu_asy β₀ ((hβch0_asy.trans hβch_0).trans hβ₀_gt.le)
    have ha0_nn : 0 ≤ refA ν β₀ := by linarith [hmu0.1]
    have hPamp_ge1 : 1 ≤ Pamp.eval (refA ν β₀) := by
      have h0 : Pamp.coeff 0 * refA ν β₀ ^ 0 ≤ Pamp.eval (refA ν β₀) := by
        unfold PosPoly.eval
        exact Finset.single_le_sum (fun k _ => mul_nonneg (Pamp.nonneg k) (pow_nonneg ha0_nn k))
          (Finset.mem_range.mpr (Nat.succ_pos _))
      simp only [pow_zero, mul_one] at h0
      linarith
    have hPamp_rec : Pamp.recip (refA ν β₀) ≤ 1 := by
      unfold PosPoly.recip
      exact inv_le_one_of_one_le₀ hPamp_ge1
    have hβ₀_pos : 0 < β₀ := lt_trans (by linarith) hβ₀_gt
    have hN_le : Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) + 1 / 4 ≤
        Nadm.eval (refA ν β₀) + 1 := by
      have h1 : Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) ≤ Nadm.eval (refA ν β₀) :=
        mul_le_of_le_one_right (Nadm.eval_pos ha0_nn).le hPamp_rec
      linarith
    have hPpoly_bd : (Nadm.eval (refA ν β₀) + 1) * deltaScale M₀ ρ (refA ν β₀) β₀ < 1 / 8 := by
      unfold deltaScale
      have h1 : (Nadm.eval (refA ν β₀) + 1) * M₀.eval (refA ν β₀) = Ppoly.eval (refA ν β₀) := by
        simp [Ppoly, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have h2 : Ppoly.eval (refA ν β₀) ≤ Ppoly.eval (3 * Real.log β₀) :=
        Ppoly.eval_mono ha0_nn hmu0.2.1
      have h3 := hβ_b0 β₀ (hβch_b0.trans hβ₀_gt.le)
      have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
      rw [← mul_assoc, h1, hexp]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hβ₀_pos _).le) h3
    have hΔ0_nn : 0 ≤ deltaScale M₀ ρ (refA ν β₀) β₀ := by
      unfold deltaScale
      exact mul_nonneg (M₀.eval_pos ha0_nn).le (rpow_pos_of_pos hβ₀_pos _).le
    have hb_lt : |familyB0 PF β₀ hβ₀ (αOf θ.1)| < 1 / 8 :=
      lt_of_le_of_lt (hb_bd.trans (mul_le_mul_of_nonneg_right hN_le hΔ0_nn)) hPpoly_bd
    have h12b_lo : 3 / 4 < 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1) := by
      linarith [(abs_lt.mp hb_lt).1]
    have h12b_hi : 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1) < 5 / 4 := by
      linarith [(abs_lt.mp hb_lt).2]
    have hexp_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have hexp_neg : Real.exp (-(1 / 2 : ℝ)) < 3 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hlog_lo : -(1 / 2 : ℝ) < Real.log (1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) := by
      rw [← Real.log_exp (-(1 / 2 : ℝ))]
      exact Real.log_lt_log (Real.exp_pos _) (lt_trans hexp_neg h12b_lo)
    have hlog_hi : Real.log (1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) < 1 / 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (by linarith) (lt_of_lt_of_le h12b_hi (by linarith))
    refine ⟨hb_lt, ?_⟩
    unfold h₀ familyH0
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hy₀_mem : ∀ θ : Θ, (θ, (z₀ θ, h₀ θ)) ∈ Ω ∧ Gext θ (z₀ θ, h₀ θ) = 0 := by
    intro θ
    have htr := hTrans_on β₀ K₀ hβ₀ (αOf θ.1) (hβch_trans.trans hβ₀_gt.le) hK₀_lo hK₀_hi
      (hα_range θ.1 θ.2)
    have hh0_lt := (hb0_small θ).2
    have h0_mem_Ω₀ : (θ, (z₀ θ, h₀ θ)) ∈ Ω₀ := by
      refine ⟨hβ₀_gt, by linarith, by linarith, by linarith [(abs_lt.mp hh0_lt).1],
        (abs_lt.mp hh0_lt).2, ?_⟩
      simpa only [z₀, abs_zero, EReal.coe_zero] using (hflow.1 θ.1 θ.2).1
    have hag := hagree0 (θ, (z₀ θ, h₀ θ)) h0_mem_Ω₀ le_rfl hβ₀
    have hadm := (hAdm_on β₀ K₀ hβ₀ (hβch_adm.trans hβ₀_gt.le) hK₀_lo hK₀_hi).2 (αOf θ.1)
      (hα_range θ.1 θ.2)
    have hk₀_eq : k₀ θ =
        pinFnAt wPin ν β₀
          ((initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)).remRu PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀)
          ((initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)).remRv PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀) := by
      have hr := hinit_same_rem θ (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)) rfl
      simp only [k₀, hr.1, hr.2.1]
    have hG0 : Gext θ (z₀ θ, h₀ θ) = 0 := by
      rw [hag.1]
      have hr := hinit_same_rem θ (stOf (z₀ θ, h₀ θ)) rfl
      have hG_same : (stOf (z₀ θ, h₀ θ)).gaugeG PF ρ χ (F θ.1) (T θ.1) hβ₀ =
          (stOf (z₀ θ, h₀ θ)).gaugeG PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        unfold ChartState.gaugeG; rw [hr.2.2.1, hr.2.2.2]
      rw [hG_same]
      simpa only [stOf, z₀, h₀, hk₀_eq] using hadm.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdG_pos : 0 < dPhase (Gext θ) (z₀ θ, h₀ θ) := by
      rw [hag.2.1]
      have hdG_same : (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ (F θ.1) (T θ.1) hβ₀ =
          (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        have hV : (stOf (z₀ θ, h₀ θ)).cutVu ν ρ χ (F θ.1) =
              (stOf (z₀ θ, h₀ θ)).cutVu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
            (stOf (z₀ θ, h₀ θ)).cutVv ν ρ χ (T θ.1) =
              (stOf (z₀ θ, h₀ θ)).cutVv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
          constructor <;> funext x <;>
            simp only [ChartState.cutVu, ChartState.cutVv, ChartState.rawZu, ChartState.rawZv,
              stOf, z₀, (hF0_eq θ _).1, (hF0_eq θ _).2]
        unfold ChartState.dPhaseG; rw [hV.1, hV.2]
      rw [hdG_same]
      have htr' : 1 / 2 ≤ (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ
          (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        simpa only [stOf, z₀, h₀, hk₀_eq] using htr
      linarith
    exact ⟨⟨h0_mem_Ω₀, hdG_pos⟩, hG0⟩
  -- Continuity of `h₀` and `z₀` on `Θ`
  have hh₀_cont : Continuous h₀ := by
    have hαc : Continuous (fun θ : Θ => αOf θ.1) :=
      continuousOn_iff_continuous_domRestrict.mp hα_cont
    have hc_arg : Continuous (fun θ : Θ => 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) := by
      unfold familyB0
      have c0 := (continuous_apply (0 : Fin 4)).comp hαc
      have c1 := (continuous_apply (1 : Fin 4)).comp hαc
      have c2 := (continuous_apply (2 : Fin 4)).comp hαc
      have c3 := (continuous_apply (3 : Fin 4)).comp hαc
      exact continuous_const.add (continuous_const.mul
        ((((c0.mul continuous_const).add (c1.mul continuous_const)).add
          (c2.mul continuous_const)).add (c3.mul continuous_const)))
    unfold h₀ familyH0
    exact (hc_arg.log fun θ => by linarith [(abs_lt.mp (hb0_small θ).1).1]).div_const 2
  have hk₀_cont : Continuous k₀ := by
    -- `k₀ θ = (Φext θ (((β₀, K₀, 0, 0), h₀ θ))).2.2.1 / refP ν β₀`, continuous from `hΦc0` + `hagree0`!
    have hP0_pos : 0 < refP ν β₀ := (PF.five β₀ hβ₀).hP_pos
    have hmap_cont : Continuous (fun θ : Θ => (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ))) :=
      continuous_id.prodMk (continuous_const.prodMk hh₀_cont)
    have hmap_mem : ∀ θ : Θ, (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)) ∈ Ω₀ := fun θ =>
      ⟨hβ₀_gt, by linarith, by linarith, by linarith [(abs_lt.mp (hb0_small θ).2).1],
        (abs_lt.mp (hb0_small θ).2).2,
        by simpa only [abs_zero, EReal.coe_zero] using (hflow.1 θ.1 θ.2).1⟩
    have hcΦ : Continuous (fun θ : Θ => (Φext θ (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)).2.2.1 / refP ν β₀) :=
      (((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hΦc0).comp_continuous
        hmap_cont hmap_mem).div_const (refP ν β₀)
    refine hcΦ.congr fun θ => ?_
    have hag := hagree0 (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)) (hmap_mem θ) le_rfl hβ₀
    rw [hag.2.2]
    change (ChartState.phik PF ρ χ (F θ.1) (T θ.1) ⟨β₀, K₀, h₀ θ, 0, 0⟩ hβ₀) / refP ν β₀ = k₀ θ
    unfold ChartState.phik ChartState.P
    dsimp only [k₀, initStateOfAlpha, h₀]
    rw [sub_zero, mul_div_cancel_left₀ _ hP0_pos.ne']
  have hz₀_cont : Continuous z₀ :=
    continuous_const.prodMk (continuous_const.prodMk (hk₀_cont.prodMk continuous_const))
  -- Apply `chart_param_flow_open` on `Ω ⊆ Θ × (E × ℝ)`!
  obtain ⟨J, zsol, hsol, hper, hrel_open, hcont_zh⟩ :=
    chart_param_flow_open hΩ_open (hGc0.mono fun _ h => h.1)
      (fun θ => (hG10 θ).mono fun _ h => h.1) (fun _ h => h.2)
      (hΦc0.mono fun _ h => h.1) (fun θ => (hΦ10 θ).mono fun _ h => h.1)
      hz₀_cont hh₀_cont (fun θ => (hy₀_mem θ).1) (fun θ => (hy₀_mem θ).2) 0
  -- Package `smax` and `y` on all of `Fin 4 → ℝ`
  let smax : (Fin 4 → ℝ) → EReal := fun θ =>
    if hθ : θ ∈ cube 4 then intervalToEReal (J ⟨θ, hθ⟩) else 0
  let y : (Fin 4 → ℝ) → ChartTraj := fun θ =>
    if hθ : θ ∈ cube 4 then
      { β := fun s => (zsol ⟨θ, hθ⟩ s).1
        K := fun s => (zsol ⟨θ, hθ⟩ s).2.1
        h := fun s => hsol ⟨θ, hθ⟩ s
        k := fun s => (zsol ⟨θ, hθ⟩ s).2.2.1
        τ := fun s => (zsol ⟨θ, hθ⟩ s).2.2.2 }
    else ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have hmem_J_iff : ∀ (θ : Fin 4 → ℝ) (hθ : θ ∈ cube 4) (s : ℝ),
      (0 ≤ s ∧ (s : EReal) < smax θ) ↔ s ∈ J ⟨θ, hθ⟩ := by
    intro θ hθ s
    simp only [smax, hθ, ↓reduceDIte]
    have hp := hper ⟨θ, hθ⟩
    exact mem_iff_lt_intervalToEReal hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 s
  -- Helper: `τ ≥ 0` on `J θ` (since `τ 0 = 0` and `τ' = λ² > 0`)
  have hτ_nn_on : ∀ (θ : Θ) (s : ℝ), s ∈ J θ → 0 ≤ (zsol θ s).2.2.2 := by
    intro θ s hsJ
    have hp := hper θ
    have hs0 : 0 ≤ s := hp.2.1 s hsJ
    have htr := hp.2.2.2.2.2.2.1 s hsJ
    have hcont_τ : ContinuousOn (fun t => (zsol θ t).2.2.2) (Icc 0 s) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn
        (show ContinuousOn (zsol θ) (Icc 0 s) from fun r hr => (htr.2 r hr).2.2.continuousWithinAt)
    have hd_τ : ∀ t ∈ Ioo 0 s, HasDerivAt (fun r => (zsol θ r).2.2.2)
        ((Φext θ (zsol θ t, hsol θ t)).2.2.2) t ∧ 0 < (Φext θ (zsol θ t, hsol θ t)).2.2.2 := by
      intro t ht
      have hmt : t ∈ Icc 0 s := ⟨ht.1.le, ht.2.le⟩
      have hdz := (htr.2 t hmt).2.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hd4 : HasDerivAt (fun r => (zsol θ r).2.2.2) ((Φext θ (zsol θ t, hsol θ t)).2.2.2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt t hdz
      have hpos4 : 0 < (Φext θ (zsol θ t, hsol θ t)).2.2.2 := by
        rw [(hscal0 (θ, (zsol θ t, hsol θ t)) (htr.2 t hmt).1.1).2.2]
        unfold ChartState.phiTau ChartState.lam
        exact pow_pos (Real.exp_pos _) 2
      exact ⟨hd4, hpos4⟩
    have hmono : MonotoneOn (fun r => (zsol θ r).2.2.2) (Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont_τ
        (fun t ht => by rw [interior_Icc] at ht; exact (hd_τ t ht).1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; rw [(hd_τ t ht).1.deriv]; exact (hd_τ t ht).2.le)
    have h0 := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    have hz0τ : (zsol θ 0).2.2.2 = 0 := by rw [hp.2.2.2.2.1]
    dsimp only at h0
    rwa [hz0τ] at h0
  -- Continuous formula for `h'` on `Ω`
  let φh : Θ → E × ℝ → ℝ := fun θ p =>
    -(fderiv ℝ (Gext θ) p (Φext θ p, (0 : ℝ))) / dPhase (Gext θ) p
  have hφh_cont : ContinuousOn (fun q : Θ × (E × ℝ) => φh q.1 q.2) Ω := by
    have hnum : ContinuousOn (fun q : Θ × (E × ℝ) =>
        fderiv ℝ (Gext q.1) q.2 (Φext q.1 q.2, (0 : ℝ))) Ω :=
      (hdGc0.mono fun _ (h : _ ∈ Ω) => h.1).clm_apply
        ((hΦc0.mono fun _ (h : _ ∈ Ω) => h.1).prodMk continuousOn_const)
    exact hnum.neg.div (hdPhase_cont.mono fun _ (h : _ ∈ Ω) => h.1) (fun q hq => hq.2.ne')
  -- Per-`θ` trajectory properties: `IsChartTrajOn'`, `derivWithin h`, `derivWithin k`
  have hper_y : ∀ (θ : Fin 4 → ℝ) (hθ : θ ∈ cube 4),
      let θ' : Θ := ⟨θ, hθ⟩
      let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (0 : EReal) < smax θ ∧
      (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧
      (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) ∧ (y θ).τ 0 = 0 ∧
      (∀ hβ0' : βmin ≤ (y θ).β 0,
        (y θ).k 0 = pinFnAt wPin ν β₀
          (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
          (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0')) ∧
      (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 dom ∧
      (∀ s ∈ dom,
        derivWithin (y θ).h (Ici 0) s = φh θ' (zsol θ' s, hsol θ' s) ∧
        derivWithin (y θ).k (Ici 0) s = (Φext θ' (zsol θ' s, hsol θ' s)).2.2.1) := by
    intro θ hθ
    let θ' : Θ := ⟨θ, hθ⟩
    let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    have hp := hper θ'
    have hdom_eq : ∀ s, s ∈ dom ↔ s ∈ J θ' := fun s => hmem_J_iff θ hθ s
    have h0_dom : (0 : ℝ) ∈ dom := (hdom_eq 0).mpr hp.1
    have hsmax_pos : (0 : EReal) < smax θ := h0_dom.2
    have hy_eq : ∀ s, (y θ).β s = (zsol θ' s).1 ∧ (y θ).K s = (zsol θ' s).2.1 ∧
        (y θ).h s = hsol θ' s ∧ (y θ).k s = (zsol θ' s).2.2.1 ∧ (y θ).τ s = (zsol θ' s).2.2.2 := by
      intro s; simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hst_eq : ∀ s, (y θ).state s = stOf (zsol θ' s, hsol θ' s) := by
      intro s; simp only [ChartTraj.state, stOf, (hy_eq s).1, (hy_eq s).2.1, (hy_eq s).2.2.1,
        (hy_eq s).2.2.2.1, (hy_eq s).2.2.2.2]
    have hβ0_eq : (y θ).β 0 = β₀ := by rw [(hy_eq 0).1, hp.2.2.2.2.1]
    have hK0_eq : (y θ).K 0 = K₀ := by rw [(hy_eq 0).2.1, hp.2.2.2.2.1]
    have hh0_eq : (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) := by rw [(hy_eq 0).2.2.1, hp.2.2.2.2.2.1]
    have hτ0_eq : (y θ).τ 0 = 0 := by rw [(hy_eq 0).2.2.2.2, hp.2.2.2.2.1]
    have hk0_eq : ∀ hβ0' : βmin ≤ (y θ).β 0,
        (y θ).k 0 = pinFnAt wPin ν β₀
          (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
          (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0') := by
      intro hβ0'
      rw [(hy_eq 0).2.2.2.1, hp.2.2.2.2.1]
      -- `remRu` and `remRv` do not depend on the `k`-component of `ChartState`!
      have hrem_congr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
          s1.β = s2.β → s1.augUu ν ρ χ (F θ) = s2.augUu ν ρ χ (F θ) →
          s1.augUv ν ρ χ (T θ) = s2.augUv ν ρ χ (T θ) →
          s1.remRu PF ρ χ (F θ) (T θ) h1 = s2.remRu PF ρ χ (F θ) (T θ) h2 ∧
          s1.remRv PF ρ χ (F θ) (T θ) h1 = s2.remRv PF ρ χ (F θ) (T θ) h2 := by
        rintro ⟨β1, K1, h1, k1, τ1⟩ ⟨β2, K2, h2, k2, τ2⟩ hb1 hb2 rfl hu hv
        constructor <;> funext x <;> simp only [ChartState.remRu, ChartState.remRv, ChartState.modeQ, hu, hv]
      have hU : ((y θ).state 0).augUu ν ρ χ (F θ) =
          (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)).augUu ν ρ χ (F θ) ∧
        ((y θ).state 0).augUv ν ρ χ (T θ) =
          (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)).augUv ν ρ χ (T θ) := by
        constructor <;> funext x <;>
          simp only [ChartState.augUu, ChartState.augUv, ChartState.cutVu, ChartState.cutVv,
            ChartState.rawZu, ChartState.rawZv, ChartState.b, ChartState.lam,
            ChartState.Theta, ChartState.q, ChartState.Wh, ChartTraj.state, initStateOfAlpha,
            hβ0_eq, hK0_eq, hh0_eq, hτ0_eq]
      have hsame := hrem_congr ((y θ).state 0) (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ))
        hβ0' hβ₀ hβ0_eq hU.1 hU.2
      rw [hsame.1, hsame.2]
    -- Helper: at any `s ∈ dom`, pick `T_end ∈ dom` with `s < T_end` so `Icc 0 T_end` and `dom` and `Ici 0` share `𝓝[Ici 0] s`
    have hnhds_dom_Icc : ∀ s ∈ dom, ∃ T_end ∈ J θ', s < T_end ∧
        𝓝[dom] s = 𝓝[Icc 0 T_end] s ∧ 𝓝[Ici (0 : ℝ)] s = 𝓝[Icc 0 T_end] s := by
      intro s hs
      obtain ⟨T_end, hTJ, hsT⟩ := hp.2.2.2.1 s ((hdom_eq s).mp hs)
      refine ⟨T_end, hTJ, hsT, ?_, ?_⟩
      · have heq : Iio T_end ∩ dom = Iio T_end ∩ Icc 0 T_end := by
          ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc]
          constructor
          · rintro ⟨htT, ht⟩; exact ⟨htT, ht.1, htT.le⟩
          · rintro ⟨htT, ht0, _⟩; exact ⟨htT, (hdom_eq t).mpr (hp.2.2.1 T_end hTJ t ht0 htT.le)⟩
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT)), heq,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT))]
      · have heq : Iio T_end ∩ Ici (0 : ℝ) = Iio T_end ∩ Icc 0 T_end := by
          ext t; simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_Icc]
          exact ⟨fun ⟨h2, h1⟩ => ⟨h2, h1, h2.le⟩, fun ⟨h2, h1, _⟩ => ⟨h2, h1⟩⟩
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT)), heq,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT))]
    have hdom_mem : ∀ s ∈ dom, ((y θ).state s).memDomain βch K₀ (τmax θ) ∧ βmin ≤ (y θ).β s := by
      intro s hs
      have hsJ := (hdom_eq s).mp hs
      have htr := hp.2.2.2.2.2.2.1 s hsJ
      have hmem := (htr.2 s ⟨hs.1, le_rfl⟩).1.1
      have hτnn := hτ_nn_on θ' s hsJ
      have hτlt : ((y θ).τ s : EReal) < τmax θ := by
        rw [(hy_eq s).2.2.2.2]
        have h1 := hmem.2.2.2.2.2
        rwa [abs_of_nonneg hτnn] at h1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hτlt⟩, ?_⟩
      · rw [ChartTraj.state, (hy_eq s).1]; exact hmem.1
      · rw [ChartTraj.state, (hy_eq s).2.1]; exact hmem.2.1
      · rw [ChartTraj.state, (hy_eq s).2.1]; exact hmem.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.1]; exact hmem.2.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.1]; exact hmem.2.2.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.2.2]; exact hτnn
      · rw [(hy_eq s).1]; exact (lt_trans hβch_min hmem.1).le
    have hderiv_all : ∀ s ∈ dom,
        HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) dom s ∧
        HasDerivWithinAt (y θ).K (((y θ).state s).phiK ν) dom s ∧
        HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) dom s ∧
        HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) (Ici 0) s ∧
        (∀ hβ : βmin ≤ (y θ).β s,
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) dom s ∧
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) (Ici 0) s) ∧
        HasDerivWithinAt (y θ).τ (((y θ).state s).phiTau ρ) dom s ∧
        (∀ hβ : βmin ≤ (y θ).β s,
          ((y θ).state s).gaugeG PF ρ χ (F θ) (T θ) hβ = 0 ∧
          0 < ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ) := by
      intro s hs
      obtain ⟨T_end, hTJ, hsT, heq_dom, heq_Ici⟩ := hnhds_dom_Icc s hs
      have htr := hp.2.2.2.2.2.2.1 T_end hTJ
      have hsIcc : s ∈ Icc 0 T_end := ⟨hs.1, hsT.le⟩
      have hdz := (htr.2 s hsIcc).2.2
      have hmem := (htr.2 s hsIcc).1
      have hτnn := hτ_nn_on θ' s ((hdom_eq s).mp hs)
      have hβs : βmin ≤ (y θ).β s := (hdom_mem s hs).2
      have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn (by rwa [← (hy_eq s).1])
      have hdh_Icc : HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) (Icc 0 T_end) s := by
        have h1 := phase_hasDerivWithinAt_of_open (hΩ_open.preimage (continuous_const.prodMk continuous_id))
          ((hG10 θ').mono fun _ h => h.1) (fun _ h => h.2) htr hsIcc
        exact h1.congr_of_mem (fun t _ => (hy_eq t).2.2.1) hsIcc
      have hdβ_Icc : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Icc 0 T_end) s := by
        have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiBeta ν ρ (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiBeta ν ρ
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).1) hsIcc
      have hdK_Icc : HasDerivWithinAt (y θ).K (((y θ).state s).phiK ν) (Icc 0 T_end) s := by
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiK ν (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiK ν
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.1) hsIcc
      have hdk_Icc : ∀ hβ : βmin ≤ (y θ).β s,
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) (Icc 0 T_end) s := by
        intro hβ
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        have hβ_st : βmin ≤ (stOf (zsol θ' s, hsol θ' s)).β := by
          change βmin ≤ (zsol θ' s).1; rw [← (hy_eq s).1]; exact hβ
        have hag' := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn hβ_st
        rw [hag'.2.2] at h1
        have hphik_eq :
            (stOf (zsol θ' s, hsol θ' s)).phik PF ρ χ (F θ) (T θ) hβ_st =
              ((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ := by
          have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
              s1 = s2 → s1.phik PF ρ χ (F θ) (T θ) h1 = s2.phik PF ρ χ (F θ) (T θ) h2 := by
            rintro s1 _ h1 h2 rfl; rfl
          exact hcongr _ _ hβ_st hβ (hst_eq s).symm
        have h1' := h1.congr_deriv (by
          change (stOf (zsol θ' s, hsol θ' s)).phik PF ρ χ (F θ) (T θ) hβ_st = _
          exact hphik_eq)
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.2.2.1) hsIcc
      have hdτ_Icc : HasDerivWithinAt (y θ).τ (((y θ).state s).phiTau ρ) (Icc 0 T_end) s := by
        have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiTau ρ (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiTau ρ
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.2.2.2) hsIcc
      have hmem_dom : Icc 0 T_end ∈ 𝓝[dom] s := heq_dom.symm ▸ self_mem_nhdsWithin
      have hmem_Ici : Icc 0 T_end ∈ 𝓝[Ici (0 : ℝ)] s := heq_Ici.symm ▸ self_mem_nhdsWithin
      refine ⟨hdβ_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdK_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdh_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdh_Icc.mono_of_mem_nhdsWithin hmem_Ici,
        fun hβ => ⟨(hdk_Icc hβ).mono_of_mem_nhdsWithin hmem_dom,
          (hdk_Icc hβ).mono_of_mem_nhdsWithin hmem_Ici⟩,
        hdτ_Icc.mono_of_mem_nhdsWithin hmem_dom,
        fun hβ => by
          have hβ_st : βmin ≤ (stOf (zsol θ' s, hsol θ' s)).β := by
            change βmin ≤ (zsol θ' s).1; rw [← (hy_eq s).1]; exact hβ
          have hag' := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn hβ_st
          have hst_symm : stOf (zsol θ' s, hsol θ' s) = (y θ).state s := (hst_eq s).symm
          refine ⟨?_, ?_⟩
          · have hG0 : (stOf (zsol θ' s, hsol θ' s)).gaugeG PF ρ χ (F θ) (T θ) hβ_st = 0 := by
              rw [← hag'.1]; exact (htr.2 s hsIcc).2.1
            have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
                s1 = s2 → s1.gaugeG PF ρ χ (F θ) (T θ) h1 = s2.gaugeG PF ρ χ (F θ) (T θ) h2 := by
              rintro s1 _ h1 h2 rfl; rfl
            rw [← hcongr _ _ hβ_st hβ hst_symm]; exact hG0
          · have hdpos : 0 < (stOf (zsol θ' s, hsol θ' s)).dPhaseG PF ρ χ (F θ) (T θ) hβ_st := by
              rw [← hag'.2.1]; exact hmem.2
            have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
                s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
              rintro s1 _ h1 h2 rfl; rfl
            rw [← hcongr _ _ hβ_st hβ hst_symm]; exact hdpos⟩
    have hu_dom : UniqueDiffOn ℝ dom := by
      intro s hs
      have hopen : IsOpen {t : ℝ | (t : EReal) < smax θ} :=
        isOpen_Iio.preimage continuous_coe_real_ereal
      have heq_s : dom = Ici (0 : ℝ) ∩ {t : ℝ | (t : EReal) < smax θ} := by ext t; simp [dom]
      rw [heq_s]
      exact (uniqueDiffOn_Ici 0 s hs.1).inter (hopen.mem_nhds hs.2)
    have hdh_cont_dom : ContinuousOn (fun s => φh θ' (zsol θ' s, hsol θ' s)) dom := by
      have hpair : ContinuousOn (fun s => (θ', (zsol θ' s, hsol θ' s))) dom := by
        intro s hs
        have hc := hcont_zh (θ', s) ((hdom_eq s).mp hs)
        have h1 : ContinuousWithinAt (fun t : ℝ => (θ', t)) dom s :=
          (continuous_const.prodMk continuous_id).continuousWithinAt
        have h2 : ContinuousWithinAt (fun t : ℝ => (zsol θ' t, hsol θ' t)) dom s :=
          hc.comp h1 (fun t ht => (hdom_eq t).mp ht)
        exact continuousWithinAt_const.prodMk h2
      exact hφh_cont.comp (f := fun s => (θ', (zsol θ' s, hsol θ' s)))
        (g := fun q : Θ × (E × ℝ) => φh q.1 q.2) hpair fun s hs =>
          ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs.1, le_rfl⟩).1
    have hch_C1 : ContDiffOn ℝ 1 (y θ).h dom := by
      rw [contDiffOn_one_iff_derivWithin hu_dom]
      refine ⟨fun s hs => (hderiv_all s hs).2.2.1.differentiableWithinAt, ?_⟩
      refine hdh_cont_dom.congr fun s hs => (hderiv_all s hs).2.2.1.derivWithin (hu_dom s hs)
    have htraj_on' : (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 dom :=
      ⟨⟨fun s hs => (hdom_mem s hs).1, fun s hs => (hdom_mem s hs).2,
        fun s hs => (hderiv_all s hs).1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.2.1.continuousWithinAt,
        fun s hs => ((hderiv_all s hs).2.2.2.2.1 (hdom_mem s hs).2).1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.2.2.2.2.1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).1,
        fun s hs => (hderiv_all s hs).2.1,
        fun s hs => ⟨_, (hderiv_all s hs).2.2.1⟩,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.1 hβ).1,
        fun s hs => (hderiv_all s hs).2.2.2.2.2.1,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.2.2 hβ).1,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.2.2 hβ).2⟩, hch_C1⟩
    refine ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, htraj_on', fun s hs => ?_⟩
    have hu_Ici : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) s := uniqueDiffOn_Ici 0 s hs.1
    have hβs : βmin ≤ (y θ).β s := (hdom_mem s hs).2
    have hmem := ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs.1, le_rfl⟩).1
    have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 (hτ_nn_on θ' s ((hdom_eq s).mp hs))
      (by rwa [← (hy_eq s).1])
    refine ⟨(hderiv_all s hs).2.2.2.1.derivWithin hu_Ici, ?_⟩
    rw [((hderiv_all s hs).2.2.2.2.1 hβs).2.derivWithin hu_Ici, hag.2.2]
    have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
        s1 = s2 → s1.phik PF ρ χ (F θ) (T θ) h1 = s2.phik PF ρ χ (F θ) (T θ) h2 := by
      rintro s1 _ h1 h2 rfl; rfl
    exact hcongr _ _ _ _ (hst_eq s)
  have hcont_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hθ : p.1 ∈ cube 4 then (zsol ⟨p.1, hθ⟩ p.2, hsol ⟨p.1, hθ⟩ p.2) else ((0, 0, 0, 0), 0))
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} :=
    continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => (zsol θ s, hsol θ s)) hcont_zh ((0, 0, 0, 0), 0)
  -- Assemble all parts (b), (c), (d), (e) of `rc9_chart_statement'`
  refine ⟨smax, y, fun θ hθ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Per-`θ` parts (b), (c), (d)
    let θ' : Θ := ⟨θ, hθ⟩
    let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    obtain ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, htraj_on', hderiv_eq⟩ :=
      hper_y θ hθ
    have hp := hper θ'
    have hdom_eq : ∀ s, s ∈ dom ↔ s ∈ J θ' := fun s => hmem_J_iff θ hθ s
    have hβ_ge_β₀ : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → β₀ ≤ (y θ).β s := by
      intro s hs0 hs_lt
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rw [hβ0_eq]
      · obtain ⟨T_end, hTJ, hsT⟩ := hp.2.2.2.1 s ((hdom_eq s).mp ⟨hs0, hs_lt⟩)
        have hsub : Ico 0 T_end ⊆ dom := fun t ht => (hdom_eq t).mpr (hp.2.2.1 T_end hTJ t ht.1 ht.2.le)
        have hKbd := K_bounds_of_chart_ode hρ hν2 hpL hK₀_pos (lt_of_lt_of_le hs_pos hsT.le) hβch1
          (fun β hβ K hK => hβch0_prop β (hβch_0.trans hβ) K (hK_sub K hK))
          (fun β hβ => by linarith [(hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).1])
          (fun β hβ => (hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).2.2.1)
          rfl hK0_eq
          (fun t ht => let m := htraj_on'.1.1 t (hsub ht); ⟨m.1, m.2.1, m.2.2.1⟩)
          (htraj_on'.1.2.2.1.mono hsub) (htraj_on'.1.2.2.2.1.mono hsub)
          (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.1 t (hsub ht)).mono hsub)
          (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.2.1 t (hsub ht)).mono hsub)
          s ⟨hs0, hsT⟩
        rw [hβ0_eq] at hKbd
        exact hKbd.1
    have hphase_eq : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → ∀ hβ : βmin ≤ (y θ).β s,
        derivWithin (y θ).h (Ici 0) s * ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ =
          chartPhaseRhsH0 PF ρ χ (F θ) (T θ) (y θ) (Ici 0) s hβ := by
      intro s hs0 hs_lt hβ
      have hs : s ∈ dom := ⟨hs0, hs_lt⟩
      have hmem := ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs0, le_rfl⟩).1
      have hτnn := hτ_nn_on θ' s ((hdom_eq s).mp hs)
      have hy_eq : (y θ).β s = (zsol θ' s).1 ∧ (y θ).K s = (zsol θ' s).2.1 ∧
          (y θ).h s = hsol θ' s ∧ (y θ).k s = (zsol θ' s).2.2.1 ∧ (y θ).τ s = (zsol θ' s).2.2.2 := by
        simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hst_eq : (y θ).state s = stOf (zsol θ' s, hsol θ' s) := by
        simp only [ChartTraj.state, stOf, hy_eq.1, hy_eq.2.1, hy_eq.2.2.1, hy_eq.2.2.2.1, hy_eq.2.2.2.2]
      have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn (by rwa [← hy_eq.1])
      have hd_ne : dPhase (Gext θ') (zsol θ' s, hsol θ' s) ≠ 0 := hmem.2.ne'
      rw [(hderiv_eq s hs).1]
      dsimp only [φh]
      have hdG_eq : ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ =
          dPhase (Gext θ') (zsol θ' s, hsol θ' s) := by
        rw [hag.2.1]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
          rintro s1 _ h1 h2 rfl; rfl
        exact hcongr _ _ _ _ hst_eq
      rw [hdG_eq, div_mul_cancel₀ _ hd_ne]
      have hpde := hpde0 θ' (y θ) (smax θ) htraj_on' s hs0 hs_lt hβ
      have hpeq : ((y θ).β s, (y θ).K s, (y θ).k s, (y θ).τ s) = zsol θ' s :=
        Prod.ext hy_eq.1 (Prod.ext hy_eq.2.1 (Prod.ext hy_eq.2.2.2.1 hy_eq.2.2.2.2))
      have hΦeq : Φext θ' (zsol θ' s, hsol θ' s) =
          (((y θ).state s).phiBeta ν ρ, ((y θ).state s).phiK ν,
            ((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ, ((y θ).state s).phiTau ρ) := by
        rw [hag.2.2]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → (s1.phiBeta ν ρ, s1.phiK ν, s1.phik PF ρ χ (F θ) (T θ) h1, s1.phiTau ρ) =
              (s2.phiBeta ν ρ, s2.phiK ν, s2.phik PF ρ χ (F θ) (T θ) h2, s2.phiTau ρ) := by
          rintro s1 _ h1 h2 rfl; rfl
        exact hcongr _ _ _ _ hst_eq.symm
      rw [hΦeq, ← hpeq, ← hy_eq.2.2.1]
      exact hpde
    have huniq_y : ∀ (s₁ : ℝ) (y' : ChartTraj), 0 < s₁ →
        y'.β 0 = β₀ → y'.K 0 = K₀ →
        y'.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y'.τ 0 = 0 →
        y'.k 0 = (y θ).k 0 →
        y'.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 (Ico 0 s₁) →
        (s₁ : EReal) ≤ smax θ ∧
        ∀ s ∈ Ico 0 s₁,
          y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
          y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s := by
      intro s₁ y' hs₁ hβ' hK' hh' hτ' hk' htr'
      have hper_T : ∀ T_end ∈ Ico 0 s₁, T_end ∈ J θ' ∧
          ∀ s ∈ Icc 0 T_end,
            y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
            y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s := by
        intro T_end hT
        have hsub : Icc 0 T_end ⊆ Ico 0 s₁ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT.2⟩
        let z' : ℝ → E := fun s => (y'.β s, y'.K s, y'.k s, y'.τ s)
        have hopen_tr : IsChartTrajOpen (Φext θ') (Gext θ') {p | (θ', p) ∈ Ω} 0 T_end z' y'.h := by
          refine ⟨htr'.1.2.2.2.2.1.mono hsub, fun s hs => ?_⟩
          have hm := htr'.1.1 s (hsub hs)
          have hβs : βmin ≤ y'.β s := htr'.1.2.1 s (hsub hs)
          have hp_Ω₀ : (θ', (z' s, y'.h s)) ∈ Ω₀ :=
            ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, by
              dsimp only [z']; rw [abs_of_nonneg (show 0 ≤ y'.τ s from hm.2.2.2.2.2.1)]
              exact hm.2.2.2.2.2.2⟩
          have hag := hagree0 (θ', (z' s, y'.h s)) hp_Ω₀ hm.2.2.2.2.2.1 hβs
          have hdpos : 0 < dPhase (Gext θ') (z' s, y'.h s) := by
            rw [hag.2.1]; exact htr'.1.2.2.2.2.2.2.2.2.2.2.2.2.2 s (hsub hs) hβs
          have hG0 : Gext θ' (z' s, y'.h s) = 0 := by
            rw [hag.1]; exact htr'.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs) hβs
          have hdz : HasDerivWithinAt z' (Φext θ' (z' s, y'.h s)) (Icc 0 T_end) s := by
            rw [hag.2.2]
            exact ((htr'.1.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub).prodMk
              (((htr'.1.2.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub).prodMk
                (((htr'.1.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs) hβs).mono hsub).prodMk
                  ((htr'.1.2.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub)))
          exact ⟨⟨hp_Ω₀, hdpos⟩, hG0, hdz⟩
        have hz'0 : z' 0 = z₀ θ' := by
          have hk0y : (y θ).k 0 = k₀ θ' := by
            simp only [y, hθ, ↓reduceDIte]; rw [hp.2.2.2.2.1]
          simp only [z', z₀, hβ', hK', hk', hk0y, hτ']
        obtain ⟨hTJ, heqz, heqh⟩ := hp.2.2.2.2.2.2.2.1 T_end z' y'.h hT.1 hz'0 hh' hopen_tr
        refine ⟨hTJ, fun s hs => ?_⟩
        have hzs := heqz hs
        have hhs := heqh hs
        simp only [y, hθ, ↓reduceDIte]
        exact ⟨congrArg Prod.fst hzs, congrArg (fun p : E => p.2.1) hzs, hhs,
          congrArg (fun p : E => p.2.2.1) hzs, congrArg (fun p : E => p.2.2.2) hzs⟩
      refine ⟨?_, fun s hs => (hper_T s hs).2 s ⟨hs.1, le_rfl⟩⟩
      -- `(s₁ : EReal) ≤ smax θ` since every `t < s₁` has `(t : EReal) < smax θ`
      by_contra hlt
      push Not at hlt
      have hne_top : smax θ ≠ ⊤ := fun h => by rw [h] at hlt; exact not_lt_of_ge le_top hlt
      have hne_bot : smax θ ≠ ⊥ := fun h => by rw [h] at hsmax_pos; exact not_lt_of_ge bot_le hsmax_pos
      set sm : ℝ := (smax θ).toReal
      have hsm_eq : smax θ = (sm : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rw [hsm_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hsmax_pos
      rw [hsm_eq, EReal.coe_lt_coe_iff] at hlt
      have hsm_ico : sm ∈ Ico 0 s₁ := ⟨hsmax_pos.le, hlt⟩
      have hsm_lt := ((hdom_eq sm).mpr (hper_T sm hsm_ico).1).2
      rw [hsm_eq, EReal.coe_lt_coe_iff] at hsm_lt
      exact lt_irrefl sm hsm_lt
    have hcont_d : ∀ s₁ : ℝ, 0 < s₁ → (∀ t ∈ Ico 0 s₁, (t : EReal) < smax θ) →
        (∃ βbar : ℝ, ∀ t ∈ Ico 0 s₁, (y θ).β t ≤ βbar) →
        (∀ t ∈ Ico 0 s₁, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1) →
        (∀ t ∈ Ico 0 s₁, ∀ ht : βmin ≤ (y θ).β t,
          1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht) →
        (∃ M : ℝ, ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M) →
        (s₁ : EReal) < smax θ := by
      intro s₁ hs₁ hlt_smax ⟨βbar, hβbar⟩ hhk hdG ⟨M, hM⟩
      have hsub_dom : Ico 0 s₁ ⊆ dom := fun t ht => ⟨ht.1, hlt_smax t ht⟩
      have hKbd := K_bounds_of_chart_ode hρ hν2 hpL hK₀_pos hs₁ hβch1
        (fun β hβ K hK => hβch0_prop β (hβch_0.trans hβ) K (hK_sub K hK))
        (fun β hβ => by linarith [(hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).1])
        (fun β hβ => (hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).2.2.1)
        rfl hK0_eq
        (fun t ht => let m := htraj_on'.1.1 t (hsub_dom ht); ⟨m.1, m.2.1, m.2.2.1⟩)
        (htraj_on'.1.2.2.1.mono hsub_dom) (htraj_on'.1.2.2.2.1.mono hsub_dom)
        (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom)
        (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom)
      -- Upper bound on `τ' = λ²` on `[0, s₁)` using compact `β ∈ [β₀, βbar]`, `K ∈ [K₀/2, K₀]`, `|h| ≤ 1/8`
      have hτ_bdd : ∃ L ≥ 0, ∀ t ∈ Ico 0 s₁, ∀ v,
          HasDerivWithinAt (y θ).τ v (Ico 0 s₁) t → v ≤ L := by
        let Ksc : Set (ℝ × ℝ × ℝ) := Icc β₀ βbar ×ˢ Icc (K₀ / 2) K₀ ×ˢ Icc (-(1 / 8)) (1 / 8)
        have hKsc_cpt : IsCompact Ksc := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        have hlam2_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
            (ChartState.lam ρ ⟨p.1, p.2.1, p.2.2, 0, 0⟩) ^ 2) Ksc := by
          unfold ChartState.lam chartB calW
          have hβp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) Ksc := continuousOn_fst
          have hKp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) Ksc :=
            continuousOn_fst.comp continuousOn_snd fun _ h => h.2
          have hhp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) Ksc :=
            continuousOn_snd.comp continuousOn_snd fun _ h => h.2
          have hlog : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.log p.1) Ksc :=
            hβp.log fun p hp => (lt_trans (by linarith) (lt_of_lt_of_le hβ₀_gt hp.1.1)).ne'
          have hloglog : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.log (Real.log p.1)) Ksc :=
            hlog.log fun p hp => (Real.log_pos (lt_trans hβch1 (lt_of_lt_of_le hβ₀_gt hp.1.1))).ne'
          have hB : ContinuousOn (fun p : ℝ × ℝ × ℝ => (p.1 / ((ρ : ℝ) * p.2.1)) ^ pExp ρ) Ksc :=
            (hβp.div (continuousOn_const.mul hKp) fun p hp =>
              (mul_pos (by linarith : (0 : ℝ) < (ρ : ℝ)) (lt_of_lt_of_le (by positivity) hp.2.1.1)).ne').rpow_const
              fun p hp => Or.inl (div_pos (lt_trans (by linarith) (lt_of_lt_of_le hβ₀_gt hp.1.1))
                (mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hp.2.1.1))).ne'
          exact (Real.continuous_exp.comp_continuousOn
            ((((continuousOn_const.mul hlog).add (continuousOn_const.mul hloglog)).sub hB).div_const 2 |>.add hhp)).pow 2
        obtain ⟨L, hL⟩ := hKsc_cpt.exists_bound_of_continuousOn hlam2_cont
        refine ⟨max L 0, le_max_right _ _, fun t ht v hdv => ?_⟩
        have hd_t := (htraj_on'.1.2.2.2.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom
        have hv_eq : v = ((y θ).state t).phiTau ρ :=
          (hdv.derivWithin (uniqueDiffOn_Ico (0 : ℝ) s₁ t ht)).symm.trans
            (hd_t.derivWithin (uniqueDiffOn_Ico (0 : ℝ) s₁ t ht))
        rw [hv_eq]
        have hmem_Ksc : ((y θ).β t, (y θ).K t, (y θ).h t) ∈ Ksc :=
          ⟨⟨by rw [← hβ0_eq]; exact (hKbd t ht).1, hβbar t ht⟩,
            ⟨(hKbd t ht).2.1, (hKbd t ht).2.2⟩, abs_le.mp (hhk t ht).1⟩
        have hbd := hL _ hmem_Ksc
        rw [Real.norm_eq_abs] at hbd
        exact (le_abs_self _).trans (hbd.trans (le_max_left _ _))
      obtain ⟨τ₁, hτ₁_nn, hτ₁_lt, hτ_mem⟩ := tau_sup_lt_tmax_of_bdd (hflow.1 θ hθ) hs₁ hτ0_eq
        (fun t ht => (htraj_on'.1.1 t (hsub_dom ht)).2.2.2.2.2.2)
        (htraj_on'.1.2.2.2.2.2.2.1.mono hsub_dom)
        (fun t ht => ⟨((y θ).state t).phiTau ρ, pow_pos (Real.exp_pos _) 2,
          (htraj_on'.1.2.2.2.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom⟩)
        hτ_bdd hM
      -- Compact subset `Kcomp ⊆ {p | (θ', p) ∈ Ω}` containing `(zsol θ' t, hsol θ' t)` for `t ∈ [0, s₁)`
      let Kbox : Set (E × ℝ) :=
        (Icc β₀ βbar ×ˢ (Icc (K₀ / 2) K₀ ×ˢ (Icc (-1) 1 ×ˢ Icc 0 τ₁))) ×ˢ Icc (-(1 / 8)) (1 / 8)
      let Kcomp : Set (E × ℝ) := {p ∈ Kbox | 1 / 4 ≤ dPhase (Gext θ') p}
      have hKbox_sub_Ω₀ : ∀ p ∈ Kbox, (θ', p) ∈ Ω₀ := by
        rintro ⟨⟨β, K, k, τ⟩, h⟩ ⟨⟨hβb, hKb, _, hτb⟩, hhb⟩
        refine ⟨lt_of_lt_of_le hβ₀_gt hβb.1, by linarith [hKb.1], by linarith [hKb.2],
          by linarith [hhb.1], by linarith [hhb.2], ?_⟩
        rw [abs_of_nonneg hτb.1]
        exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hτb.2) hτ₁_lt
      have hKbox_cpt : IsCompact Kbox :=
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod isCompact_Icc
      have hKcomp_cpt : IsCompact Kcomp := by
        have hcont_d : ContinuousOn (fun p : E × ℝ => dPhase (Gext θ') p) Kbox :=
          hdPhase_cont.comp (f := fun p : E × ℝ => (θ', p))
            (g := fun q : Θ × (E × ℝ) => dPhase (Gext q.1) q.2)
            (continuousOn_const.prodMk continuousOn_id) hKbox_sub_Ω₀
        have hcl : IsClosed {p ∈ Kbox | 1 / 4 ≤ dPhase (Gext θ') p} :=
          hcont_d.preimage_isClosed_of_isClosed hKbox_cpt.isClosed isClosed_Ici
        exact hKbox_cpt.of_isClosed_subset hcl (fun _ hp => hp.1)
      have hKcomp_sub_Ω : Kcomp ⊆ {p | (θ', p) ∈ Ω} := fun p hp =>
        ⟨hKbox_sub_Ω₀ p hp.1, by linarith [hp.2]⟩
      have hmem_Kcomp : ∀ t ∈ Ico 0 s₁, (zsol θ' t, hsol θ' t) ∈ Kcomp := by
        intro t ht
        have hy_eq : (y θ).β t = (zsol θ' t).1 ∧ (y θ).K t = (zsol θ' t).2.1 ∧
            (y θ).h t = hsol θ' t ∧ (y θ).k t = (zsol θ' t).2.2.1 ∧ (y θ).τ t = (zsol θ' t).2.2.2 := by
          simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hbox_t : (zsol θ' t, hsol θ' t) ∈ Kbox :=
          ⟨⟨⟨by rw [← hy_eq.1, ← hβ0_eq]; exact (hKbd t ht).1, by rw [← hy_eq.1]; exact hβbar t ht⟩,
            ⟨⟨by rw [← hy_eq.2.1]; exact (hKbd t ht).2.1, by rw [← hy_eq.2.1]; exact (hKbd t ht).2.2⟩,
              ⟨abs_le.mp (by rw [← hy_eq.2.2.2.1]; exact (hhk t ht).2),
               by rw [← hy_eq.2.2.2.2]; exact hτ_mem t ht⟩⟩⟩,
           abs_le.mp (by rw [← hy_eq.2.2.1]; exact (hhk t ht).1)⟩
        have hβt : βmin ≤ (y θ).β t := htraj_on'.1.2.1 t (hsub_dom ht)
        have hτnn : 0 ≤ (zsol θ' t).2.2.2 := hτ_nn_on θ' t ((hdom_eq t).mp (hsub_dom ht))
        have hag := hagree0 (θ', (zsol θ' t, hsol θ' t)) (hKbox_sub_Ω₀ _ hbox_t) hτnn
          (by rwa [← hy_eq.1])
        have hst_eq : (y θ).state t = stOf (zsol θ' t, hsol θ' t) := by
          simp only [ChartTraj.state, stOf, hy_eq.1, hy_eq.2.1, hy_eq.2.2.1, hy_eq.2.2.2.1, hy_eq.2.2.2.2]
        refine ⟨hbox_t, ?_⟩
        rw [hag.2.1]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
          rintro s1 _ h1 h2 rfl; rfl
        rw [hcongr _ _ _ _ (hst_eq.symm)]
        exact hdG t ht hβt
      have hs₁J : s₁ ∈ J θ' :=
        hp.2.2.2.2.2.2.2.2 s₁ hs₁ (fun t ht => (hdom_eq t).mp (hsub_dom ht)) Kcomp hKcomp_cpt
          hKcomp_sub_Ω hmem_Kcomp
      exact ((hdom_eq s₁).mpr hs₁J).2
    exact ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, hβ_ge_β₀, htraj_on',
      hphase_eq, huniq_y, hcont_d⟩
  · -- Part (e): relative openness of `Dset`
    rintro ⟨θ, s⟩ hp hθ
    obtain ⟨N, hN, hNJ⟩ := hrel_open (⟨θ, hθ⟩, s) ((hmem_J_iff θ hθ s).mp ⟨hp.2.1, hp.2.2⟩)
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ball (θ, s) r, isOpen_ball.mem_nhds (mem_ball_self hr), fun q hq hq1 hq2 => ?_⟩
    have hq_mem : ((⟨q.1, hq1⟩ : Θ), q.2) ∈ N := hrN (by
      rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq]
      exact (Metric.mem_ball.mp hq))
    have hqJ := hNJ (⟨q.1, hq1⟩, q.2) hq_mem hq2
    exact ⟨hq1, (hmem_J_iff q.1 hq1 q.2).mpr hqJ⟩
  · -- Continuity of `β`, `K`, `h`, `k`, `τ`, `h'`, `k'` on `Dset`
    exact (continuous_fst.comp continuous_fst).comp_continuousOn hcont_D |>.congr fun p hp => by
      simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_fst.comp (continuous_snd.comp continuous_fst)).comp_continuousOn hcont_D
      |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact continuous_snd.comp_continuousOn hcont_D |>.congr fun p hp => by
      simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp_continuousOn
      hcont_D |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp_continuousOn
      hcont_D |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · -- Continuity of `derivWithin (y p.1).h (Ici 0) p.2` via `φh`
    have hcomp_Θ : ContinuousOn (fun p : Θ × ℝ => φh p.1 (zsol p.1 p.2, hsol p.1 p.2))
        {p | p.2 ∈ J p.1} :=
      hφh_cont.comp (f := fun p : Θ × ℝ => (p.1, (zsol p.1 p.2, hsol p.1 p.2)))
        (g := fun q : Θ × (E × ℝ) => φh q.1 q.2) (continuousOn_fst.prodMk hcont_zh) fun p hp' =>
        (((hper p.1).2.2.2.2.2.2.1 p.2 hp').2 p.2 ⟨(hper p.1).2.1 p.2 hp', le_rfl⟩).1
    have hlift := continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => φh θ (zsol θ s, hsol θ s)) hcomp_Θ 0
    refine hlift.congr fun p hp => ?_
    simp only [hp.1, ↓reduceDIte]
    exact ((hper_y p.1 hp.1).2.2.2.2.2.2.2 p.2 ⟨hp.2.1, hp.2.2⟩).1
  · -- Continuity of `derivWithin (y p.1).k (Ici 0) p.2` via `(Φext ...).2.2.1`
    have hcomp_Θ : ContinuousOn (fun p : Θ × ℝ => (Φext p.1 (zsol p.1 p.2, hsol p.1 p.2)).2.2.1)
        {p | p.2 ∈ J p.1} :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn
        ((hΦc0.mono fun _ (h : _ ∈ Ω) => h.1).comp
          (f := fun p : Θ × ℝ => (p.1, (zsol p.1 p.2, hsol p.1 p.2)))
          (g := fun q : Θ × (E × ℝ) => Φext q.1 q.2) (continuousOn_fst.prodMk hcont_zh) fun p hp' =>
          (((hper p.1).2.2.2.2.2.2.1 p.2 hp').2 p.2 ⟨(hper p.1).2.1 p.2 hp', le_rfl⟩).1)
    have hlift := continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => (Φext θ (zsol θ s, hsol θ s)).2.2.1) hcomp_Θ 0
    refine hlift.congr fun p hp => ?_
    simp only [hp.1, ↓reduceDIte]
    exact ((hper_y p.1 hp.1).2.2.2.2.2.2.2 p.2 ⟨hp.2.1, hp.2.2⟩).2

/-- **The inputs of Proposition `rc9:chart` for the final family**, from Theorem `rc9:admissible` for the same cuts. -/
theorem chartInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) : ChartInputs Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ hK2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, βc, h0, h1⟩ := final_mainsec Φ C
    refine ⟨N, max βc (max Φ.β₁ 1) + 1, by linarith [le_max_right βc (max Φ.β₁ 1)], fun β hβ => ?_⟩
    have hb : max βc (max Φ.β₁ 1) ≤ β := by linarith
    simp only [max_le_iff] at hb
    obtain ⟨p1, p2, p3, p4, -⟩ := h1 β hb.2.1 hb.1
    exact ⟨p1, p2, p3, p4⟩
  · obtain ⟨βr, -, h⟩ := chart_part2 Φ.isNamed Φ.modes Φ.modes_g hρ hχ
    exact ⟨max βr Φ.modes.βs, fun βch K₀ F₀ T₀ τmax F T hb => h βch K₀ F₀ T₀ τmax F T ((le_max_left _ _).trans hb)
      ((le_max_right _ _).trans hb)⟩
  · intro M₀ Pf Pamp hPf hPamp
    obtain ⟨β₂, h2⟩ := eventually_atTop.mp (Datum.datum_transversality Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp)
    refine ⟨max β₂ (max Φ.β₁ 1) + 1, by linarith [le_max_right β₂ (max Φ.β₁ 1)], ?_⟩
    intro β₀ K₀ hβ₀ α hb hK1 hK2' hα
    exact h2 β₀ (by linarith [le_max_left β₂ (max Φ.β₁ 1)]) hβ₀ K₀ hK1 hK2' α hα _

/-- **Proposition `rc9:chart` for the final family**, from Lemma `uc8:familylemma` for the same cuts. -/
theorem rc9_chart_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (ρ : ℕ) (C : CutsData)
    (χ : ℝ → ℝ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ) : rc9_chart_statement' Φ.PF ρ C χ :=
  have hAdm := rc9_admissible_final Φ hF ρ C χ hFam
  rc9_chart_of_repaired Φ.PF ρ C χ hAdm hF.reg (chartInputs_final Φ ρ C χ hAdm)

end ThermoBlowup.Dyn.Final
