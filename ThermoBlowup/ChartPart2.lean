import ThermoBlowup.ChartInput
import ThermoBlowup.DynVIIC9

/-!
# Clause (2) of the inputs of Proposition `rc9:chart`

`chart_part2`: for the parametric physical flow, beyond a threshold in `β` and on boxes where the chart velocity is
defined, `σ(U)` and `ℓ(R)`, extended to `τ < 0` by reflection, are `C¹` in the chart variables, jointly continuous with
their derivatives in the parameter; `∂_hσ(U) = σ(−DV + (1 − χ)F_a + 2bF_a)`; and `−∂_zG·Φ = 𝔥⁰` along the chart.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- The clause (2) of `Need.ChartInputs` for one parametric flow and one box. -/
def ChartPart2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (βch K₀ : ℝ) (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) : Prop :=
    let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    let E := ℝ × ℝ × ℝ × ℝ
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    let Ω₀ : Set (Θ × (E × ℝ)) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    let sigmaRaw : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        (PF.five p.1.1 hβ).sigmaFn
          ((stOf p).augUu ν ρ χ (F θ.1)) ((stOf p).augUv ν ρ χ (T θ.1))
      else 0
    let pinRawF : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        pinFnAt wPin ν p.1.1
          ((stOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
          ((stOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
      else 0
    let reflOf : (Θ → E × ℝ → ℝ) → (Θ → E × ℝ → ℝ) := fun g θ p =>
      if 0 ≤ p.1.2.2.2 then g θ p
      else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
           g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
    let sigmaExt := reflOf sigmaRaw
    let pinExt := reflOf pinRawF
    ContinuousOn (fun q : Θ × (E × ℝ) => sigmaExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (sigmaExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (sigmaExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => pinExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (pinExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (pinExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
      let ys := stOf q.2
      let S := PF.five q.2.1.1 hβ
      let DV := (Dyn.dilOp (ys.cutVu ν ρ χ (F q.1.1)), Dyn.dilOp (ys.cutVv ν ρ χ (T q.1.1)))
      let G1 := (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν q.2.1.1 x,
                 fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν q.2.1.1 x)
      let Fa := (refFaU ν q.2.1.1, refFaV ν q.2.1.1)
      dPhase (sigmaExt q.1) q.2 =
        S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                  (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) ∧
      S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) =
        -S.sigmaFn DV.1 DV.2 + S.sigmaFn G1.1 G1.2 + 2 * ys.b * S.sigmaFn Fa.1 Fa.2) ∧
    (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
      y.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax} →
      ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
        let Gext : E × ℝ → ℝ := fun q =>
          (stOf q).b - q.1.2.2.1 - sigmaExt θ q
        let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F θ.1) (T θ.1) hβ,
          ys.phiTau ρ);
        -(fderiv ℝ Gext p (Φval, (0 : ℝ))) =
          chartPhaseRhsH0 PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ)

/-- The clause (2) of `Need.ChartInputs`, with the condition on the box asked only for the evolution identity. -/
def ChartPart2H {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (βch K₀ : ℝ) (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) : Prop :=
    let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    let E := ℝ × ℝ × ℝ × ℝ
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    let Ω₀ : Set (Θ × (E × ℝ)) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    let sigmaRaw : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        (PF.five p.1.1 hβ).sigmaFn
          ((stOf p).augUu ν ρ χ (F θ.1)) ((stOf p).augUv ν ρ χ (T θ.1))
      else 0
    let pinRawF : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        pinFnAt wPin ν p.1.1
          ((stOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
          ((stOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
      else 0
    let reflOf : (Θ → E × ℝ → ℝ) → (Θ → E × ℝ → ℝ) := fun g θ p =>
      if 0 ≤ p.1.2.2.2 then g θ p
      else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
           g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
    let sigmaExt := reflOf sigmaRaw
    let pinExt := reflOf pinRawF
    ContinuousOn (fun q : Θ × (E × ℝ) => sigmaExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (sigmaExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (sigmaExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => pinExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (pinExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (pinExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
      let ys := stOf q.2
      let S := PF.five q.2.1.1 hβ
      let DV := (Dyn.dilOp (ys.cutVu ν ρ χ (F q.1.1)), Dyn.dilOp (ys.cutVv ν ρ χ (T q.1.1)))
      let G1 := (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν q.2.1.1 x,
                 fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν q.2.1.1 x)
      let Fa := (refFaU ν q.2.1.1, refFaV ν q.2.1.1)
      dPhase (sigmaExt q.1) q.2 =
        S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                  (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) ∧
      S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) =
        -S.sigmaFn DV.1 DV.2 + S.sigmaFn G1.1 G1.2 + 2 * ys.b * S.sigmaFn Fa.1 Fa.2) ∧
    ((∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
      ∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
      y.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax} →
      ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
        let Gext : E × ℝ → ℝ := fun q =>
          (stOf q).b - q.1.2.2.1 - sigmaExt θ q
        let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F θ.1) (T θ.1) hβ,
          ys.phiTau ρ);
        -(fderiv ℝ Gext p (Φval, (0 : ℝ))) =
          chartPhaseRhsH0 PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ)

lemma ChartPart2H.toPart2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {χ : ℝ → ℝ}
    {βch K₀ : ℝ} {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (h : ChartPart2H PF ρ χ βch K₀ τmax F T)
    (hden : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) :
    ChartPart2 PF ρ χ βch K₀ τmax F T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8 hden⟩

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-! ### The pieces of the source -/

/-- `(1 − χ(λx))g` is square integrable for a classical function `g`. -/
lemma inL2_cutoff {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) (l : ℝ) {g g₁ g₂ : ℝ → ℝ}
    (hg : ClassicalNeumann g g₁ g₂) : InL2 fun x => (1 - χ (l * x)) * g x := by
  have cχ : Continuous χ := hχ.1.continuous
  obtain ⟨C, k, hC⟩ := hg.growth
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ X, |1 - χ X| ≤ M := by
    refine ⟨1, fun X => ?_⟩
    have h := hχ.2.2.1 X
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine InL2.of_poly (C := M * C) (k := k)
    (((continuous_const.sub (cχ.comp (continuous_const.mul continuous_id))).continuousOn).mul hg.cont0) fun x hx => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hM _) (hC x hx).1 (abs_nonneg _) hM0

/-- Square integrable with respect to one Gaussian weight. -/
abbrev L2a (a : ℝ) (u : ℝ → ℝ) : Prop := MemLp (fun x => ((u x : ℝ) : ℂ)) 2 (ouMeasure a)

/-- The constraint functional is linear on `X²_a`. -/
lemma sigmaFn_lin' {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {u v u' v' : ℝ → ℝ}
    (hu : L2a a u) (hv : L2a a v) (hu' : L2a a u') (hv' : L2a a v') (c : ℝ) :
    S.sigmaFn (fun x => u x + c * u' x) (fun x => v x + c * v' x) = S.sigmaFn u v + c * S.sigmaFn u' v' := by
  have key : ∀ i, S.psiFn i (fun x => u x + c * u' x) (fun x => v x + c * v' x) =
      S.psiFn i u v + c * S.psiFn i u' v' := by
    intro i
    rw [psiFn_eq, toX2_add_smul c hu hv hu' hv', map_add, map_smul, Complex.add_re,
      smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  unfold FiveModeData.sigmaFn
  rw [key, key]
  ring

/-- **The constraint functional on the source `𝒢`.** -/
lemma sigma_src {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {DVu DVv bu bv Du Dv Fu Fv Gu Gv : ℝ → ℝ}
    (h1 : L2a a DVu) (h2 : L2a a DVv) (h3 : L2a a bu) (h4 : L2a a bv) (h5 : L2a a Du) (h6 : L2a a Dv) (h7 : L2a a Fu)
    (h8 : L2a a Fv) (h9 : L2a a Gu) (h10 : L2a a Gv) (c d f : ℝ) :
    S.sigmaFn (fun x => c * DVu x + bu x + d * Du x + f * Fu x - c * Gu x)
        (fun x => c * DVv x + bv x + d * Dv x + f * Fv x - c * Gv x) =
      c * S.sigmaFn DVu DVv + S.sigmaFn bu bv + d * S.sigmaFn Du Dv + f * S.sigmaFn Fu Fv - c * S.sigmaFn Gu Gv := by
  have a1 := memLp_add_mul c h3 h1
  have a2 := memLp_add_mul c h4 h2
  have a3 := memLp_add_mul d a1 h5
  have a4 := memLp_add_mul d a2 h6
  have a5 := memLp_add_mul f a3 h7
  have a6 := memLp_add_mul f a4 h8
  have k1 := sigmaFn_lin' S h3 h4 h1 h2 c
  have k2 := sigmaFn_lin' S a1 a2 h5 h6 d
  have k3 := sigmaFn_lin' S a3 a4 h7 h8 f
  have k4 := sigmaFn_lin' S a5 a6 h9 h10 (-c)
  have e1 : (fun x => c * DVu x + bu x + d * Du x + f * Fu x - c * Gu x) =
      fun x => bu x + c * DVu x + d * Du x + f * Fu x + -c * Gu x := by funext x; ring
  have e2 : (fun x => c * DVv x + bv x + d * Dv x + f * Fv x - c * Gv x) =
      fun x => bv x + c * DVv x + d * Dv x + f * Fv x + -c * Gv x := by funext x; ring
  rw [e1, e2, k4, k3, k2, k1]
  ring

set_option maxHeartbeats 2000000 in
/-- **Clause (2) of the inputs of `rc9:chart`** holds beyond a threshold in `β`; the evolution identity on every box on
which the denominator of the chart velocity is bounded below. -/
theorem chart_part2H (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βr : ℝ, 1 < βr ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ → ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ) (τmax : (Fin 4 → ℝ) → EReal)
      (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ), βr ≤ βch → G.βs ≤ βch → 0 < K₀ →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T → ChartPart2H PF ρ χ βch K₀ τmax F T := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := sigma_pin_C1 h G hg hρ
  obtain ⟨β₂, hβ₂, h2⟩ := field_C1 hν hρ
  obtain ⟨β₃, hβ₃, h3⟩ := aug_vec hν hρ
  obtain ⟨β₄, h4⟩ := aug_phase
  obtain ⟨β₅, h5⟩ := pin_linear hν PF.hwPin
  obtain ⟨β₆, h6⟩ := h.columns_classical
  obtain ⟨β₇, h7⟩ := refFa_memLp hν
  obtain ⟨β₈, h8⟩ := refFa_classical
  obtain ⟨β₉, h9⟩ := state_classical
  refine ⟨max (max β₁ (max β₂ β₃)) (max (max β₄ (max β₅ β₆)) (max β₇ (max β₈ β₉))),
    lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ βch K₀ F₀ T₀ τmax F T hb hbs hK₀ hflow
  simp only [max_le_iff] at hb
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7, b8, b9⟩ := hb
  have hmin : βmin ≤ βch := G.hβs.trans hbs
  have hβch1 : 1 < βch := hβ₁.trans_le b1
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have hP := pflow_of hflow
  obtain ⟨hcd, h1'⟩ := h1 βch b1 hbs
  obtain ⟨s', l', hs', hl'⟩ := h1' hP.hF hP.hT hχ
  obtain ⟨-, -, Uu, Uv, -, -, ⟨jU, lU⟩, ⟨jV, lV⟩, -⟩ := h2 hP.hF hP.hT hχ
  have hsub := chartDom_mono b2 (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ)
  replace jU := XC1.mono jU hsub
  replace lU := LocPoly.mono lU hsub
  replace jV := XC1.mono jV hsub
  replace lV := LocPoly.mono lV hsub
  have hSe := secOpen_chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ)
  have rs := reflOf_sig (PF := PF) hmin jU lU jV lV
  have rp := reflOf_pin (PF := PF) hmin (fun β hβ => (h5 β (lt_of_le_of_lt b5 hβ)).1)
    (fun β hβ hb i => (h6 β hβ (b6.trans hb.le) i).2.cont0) jU lU jV lV
  have Sσ := SC1.congr hSe hs' rs
  have Sℓ := SC1.congr hSe hl' rp
  obtain ⟨Ω₀, hΩ₀⟩ : ∃ Ω₀ : Set ({θ : Fin 4 → ℝ // θ ∈ cube 4} × PV), Ω₀ =
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
        (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1} := ⟨_, rfl⟩
  have hO : Ω₀ ⊆ chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ) := by
    intro q hq
    rw [hΩ₀] at hq
    exact ⟨hq.1, (by linarith [hq.2.1] : (0 : ℝ) < q.2.1.2.1), hq.2.2.2.2.2⟩
  have hOs : SecOpen Ω₀ := by
    intro q hq
    have hq' := hq
    rw [hΩ₀] at hq'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq'
    have o2 : IsOpen {p : PV | K₀ / 4 < p.1.2.1} := isOpen_lt continuous_const (by fun_prop)
    have o3 : IsOpen {p : PV | p.1.2.1 < 2 * K₀} := isOpen_lt (by fun_prop) continuous_const
    have o4 : IsOpen {p : PV | (-1 / 4 : ℝ) < p.2} := isOpen_lt continuous_const (by fun_prop)
    have o5 : IsOpen {p : PV | p.2 < (1 / 4 : ℝ)} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hSe q (hO hq), o2.mem_nhds q2, o3.mem_nhds q3, o4.mem_nhds q4, o5.mem_nhds q5]
      with p p1 p2 p3 p4 p5
    rw [hΩ₀]
    exact ⟨p1.1, p2, p3, p4, p5, p1.2.2⟩
  obtain ⟨cσ1, cσ2, cσ3⟩ := SC1.concl hOs (Sσ.mono hO)
  obtain ⟨cℓ1, cℓ2, cℓ3⟩ := SC1.concl hOs (Sℓ.mono hO)
  -- common facts at a state with `τ ≥ 0`
  have hΩs : ∀ q ∈ chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ), G.βs < q.2.1.1 :=
    fun q hq => lt_of_le_of_lt hbs hq.1
  have hcE : ∀ q ∈ chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ), ∀ i,
      DifferentiableAt ℝ (cE PF i) q.2.1.1 := fun q hq i => hcd _ hq.1 i
  have sl := sigma_line G hg hSe hΩs hcE jU lU jV lV
  -- the derivative of the extension along a line
  have ext_line : ∀ q ∈ Ω₀, ∀ (v : PV) (d : ℝ),
      HasDerivAt (fun t : ℝ => sigmaE PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => reflT (F θ))
        (fun θ => reflT (T θ)) q.1 (q.2 + t • v)) d 0 →
      fderiv ℝ (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ)) q.1) q.2 v = d := by
    intro q hq v d hd
    have l1 : HasDerivAt (fun t : ℝ => q.2 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2
    have e0 : q.2 + (0 : ℝ) • v = q.2 := by rw [zero_smul, add_zero]
    have h1 := Sσ.der q (hO hq)
    have h1' : HasFDerivAt (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ)
        (fun θ => T θ)) q.1) (s' q.1 q.2) (q.2 + (0 : ℝ) • v) := by rw [e0]; exact h1
    have h2 : HasDerivAt (fun t : ℝ => reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ)
        (fun θ => T θ)) q.1 (q.2 + t • v)) (s' q.1 q.2 v) 0 :=
      h1'.comp_hasDerivAt (f := fun t : ℝ => q.2 + t • v) (0 : ℝ) l1
    have h3 : (fun t : ℝ => reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ)
        (fun θ => T θ)) q.1 (q.2 + t • v)) =ᶠ[𝓝 0] fun t : ℝ => sigmaE PF ρ χ
          (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => reflT (F θ)) (fun θ => reflT (T θ)) q.1 (q.2 + t • v) := by
      have c1 : Tendsto (fun t : ℝ => q.2 + t • v) (𝓝 0) (𝓝 q.2) := by
        have h := l1.continuousAt.tendsto; rwa [e0] at h
      filter_upwards [c1.eventually (hSe q (hO hq))] with t ht using rs (q.1, q.2 + t • v) ht
    rw [h1.fderiv]
    exact h2.unique (hd.congr_of_eventuallyEq h3)
  -- the pointwise phase derivative and the membership of the pieces
  have ph : ∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ x, 0 < x →
      Uu q.1 q.2 x ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) = -Dyn.dilOp ((st q.2).cutVu ν ρ χ (F q.1)) x +
        (1 - χ ((st q.2).lam ρ * x)) * refFaU ν q.2.1.1 x + 2 * (st q.2).b * refFaU ν q.2.1.1 x ∧
      Uv q.1 q.2 x ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) = -Dyn.dilOp ((st q.2).cutVv ν ρ χ (T q.1)) x +
        (1 - χ ((st q.2).lam ρ * x)) * refFaV ν q.2.1.1 x + 2 * (st q.2).b * refFaV ν q.2.1.1 x := by
    intro q hq h0 x hx
    have hq1 := hO hq
    have hτ' : ((q.2.1.2.2.2 : ℝ) : EReal) < τmax q.1 := by
      have h := hq1.2.2; rwa [abs_of_nonneg h0] at h
    have eF : reflT (F q.1) (st q.2).τ = F q.1 (st q.2).τ := reflT_fun h0
    have eT : reflT (T q.1) (st q.2).τ = T q.1 (st q.2).τ := reflT_fun h0
    have a := h4 ν hν (ρ := ρ) cχ (F := reflT (F q.1)) (T := reflT (T q.1)) (st q.2) x (b4.trans hq1.1.le)
      (by rw [eF]; exact (hP.smF q.1 _ h0 hτ').differentiable two_ne_zero _)
      (by rw [eT]; exact (hP.smT q.1 _ h0 hτ').differentiable two_ne_zero _)
    have eVu : (st q.2).cutVu ν ρ χ (reflT (F q.1)) = (st q.2).cutVu ν ρ χ (F q.1) := by
      funext x; unfold ChartState.cutVu ChartState.rawZu; rw [eF]
    have eVv : (st q.2).cutVv ν ρ χ (reflT (T q.1)) = (st q.2).cutVv ν ρ χ (T q.1) := by
      funext x; unfold ChartState.cutVv ChartState.rawZv; rw [eT]
    rw [eVu, eVv] at a
    have est : ∀ t : ℝ, st (q.2 + t • ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) =
        ⟨(st q.2).β, (st q.2).K, (st q.2).h + t, (st q.2).k, (st q.2).τ⟩ := by
      intro t; unfold st; simp
    have line : ∀ {g : {θ : Fin 4 → ℝ // θ ∈ cube 4} → PV → ℝ → ℝ} {g' : {θ : Fin 4 → ℝ // θ ∈ cube 4} → PV → ℝ → PV →L[ℝ] ℝ},
        XC1 (chartDom βch (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => τmax θ)) g g' →
        HasDerivAt (fun t : ℝ => g q.1 (q.2 + t • ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) x)
          (g' q.1 q.2 x ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) 0 := by
      intro g g' hg
      have l1 : HasDerivAt (fun t : ℝ => q.2 + t • ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))).const_add q.2
      have l2 := hg.der q hq1 x hx.le
      have l3 : HasFDerivAt (fun p => g q.1 p x) (g' q.1 q.2 x) (q.2 + (0 : ℝ) • ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) := by
        rw [zero_smul, add_zero]; exact l2
      exact l3.comp_hasDerivAt (f := fun t : ℝ => q.2 + t • ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ))) (0 : ℝ) l1
    have kU := line jU
    have kV := line jV
    simp only [est] at kU kV
    exact ⟨kU.unique a.1, kV.unique a.2⟩
  have mem : ∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 →
      InL2 (Dyn.dilOp ((st q.2).cutVu ν ρ χ (F q.1))) ∧ InL2 (Dyn.dilOp ((st q.2).cutVv ν ρ χ (T q.1))) ∧
      InL2 (fun x => (1 - χ ((st q.2).lam ρ * x)) * refFaU ν q.2.1.1 x) ∧
      InL2 (fun x => (1 - χ ((st q.2).lam ρ * x)) * refFaV ν q.2.1.1 x) ∧
      InL2 (refFaU ν q.2.1.1) ∧ InL2 (refFaV ν q.2.1.1) := by
    intro q hq h0
    have hq1 := hO hq
    obtain ⟨⟨_, _, c1⟩, _, _, c2⟩ := h8 q.2.1.1 (b8.trans hq1.1.le) ν hν
    have m1 := InL2.of_classical c1
    have m2 := InL2.of_classical c2
    have g1 := inL2_cutoff hχ ((st q.2).lam ρ) c1
    have g2 := inL2_cutoff hχ ((st q.2).lam ρ) c2
    have u1 : InL2 fun x => Uu q.1 q.2 x ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) :=
      fun b hb => (memLp_of_locPoly jU lU hb hq1).2 _
    have u2 : InL2 fun x => Uv q.1 q.2 x ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) :=
      fun b hb => (memLp_of_locPoly jV lV hb hq1).2 _
    refine ⟨?_, ?_, g1, g2, m1, m2⟩
    · refine InL2.congr ((g1.add_mul m1 (2 * (st q.2).b)).add_mul u1 (-1)) fun x hx => ?_
      rw [(ph q hq h0 x hx).1]; ring
    · refine InL2.congr ((g2.add_mul m2 (2 * (st q.2).b)).add_mul u2 (-1)) fun x hx => ?_
      rw [(ph q hq h0 x hx).2]; ring
  unfold ChartPart2H
  dsimp only
  rw [← hΩ₀]
  refine ⟨cσ1, cσ2, cσ3, cℓ1, cℓ2, cℓ3, ?_, ?_⟩
  · -- the phase derivative
    intro q hq h0 hβ
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem q hq h0
    have hβ0 : 0 < q.2.1.1 := lt_trans (by linarith) (hO hq).1
    constructor
    · have d := sl q (hO hq) hβ hβ0 ((0 : ℝ × ℝ × ℝ × ℝ), (1 : ℝ)) 0 (by rw [mul_zero]; rfl)
      have e := ext_line q hq _ _ d
      refine Eq.trans e ?_
      rw [zero_mul, zero_add]
      exact sigmaFn_congr_pos _ (fun x hx => (ph q hq h0 x hx).1) fun x hx => (ph q hq h0 x hx).2
    · have k1 := sigmaFn_lin (PF.five q.2.1.1 hβ) m3 m4 m1 m2 (-1)
      have k2 := sigmaFn_lin (PF.five q.2.1.1 hβ) (m3.add_mul m1 (-1)) (m4.add_mul m2 (-1)) m5 m6 (2 * (st q.2).b)
      rw [k1] at k2
      have e : ∀ (D g f : ℝ → ℝ) (b : ℝ), (fun x => -D x + g x + 2 * b * f x) = fun x => g x + -1 * D x + 2 * b * f x := by
        intro D g f b; funext x; ring
      refine Eq.trans ?_ (k2.trans ?_)
      · exact congrArg₂ _ (e _ _ _ _) (e _ _ _ _)
      · have e3 : ∀ A B C b : ℝ, B + -1 * A + 2 * b * C = -A + B + 2 * b * C := by intros; ring
        exact e3 _ _ _ _
  · -- the evolution identity
    intro hden θ y smax hy s hs0 hs hβ
    obtain ⟨p, hp⟩ : ∃ p : PV, p = ((y.β s, y.K s, y.k s, y.τ s), y.h s) := ⟨_, rfl⟩
    have hst : st p = y.state s := by rw [hp]; rfl
    have hm := hy.1.1 s ⟨hs0, hs⟩
    have hpΩ : (θ, p) ∈ Ω₀ := by
      rw [hΩ₀, hp]
      refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, ?_⟩
      show ((|y.τ s| : ℝ) : EReal) < τmax θ
      rw [abs_of_nonneg (show 0 ≤ y.τ s from hm.2.2.2.2.2.1)]; exact hm.2.2.2.2.2.2
    have h0 : 0 ≤ p.1.2.2.2 := by rw [hp]; exact hm.2.2.2.2.2.1
    have hβp : βmin ≤ p.1.1 := by rw [hp]; exact hβ
    have hBW : 2 * calWdot p.1.1 ≤ pExp ρ * chartB ρ p.1.1 p.1.2.1 := by
      rw [hp]; exact hden _ hm.1 _ ⟨hm.2.1, hm.2.2.1⟩
    have hq1 := hO hpΩ
    have hβ0 : 0 < p.1.1 := lt_trans (by linarith) hq1.1
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem (θ, p) hpΩ h0
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (y.state s).phik PF ρ χ (F θ.1) (T θ.1) hβ := ⟨_, rfl⟩
    obtain ⟨g1, g2, hdom, hvec⟩ := h3 hP hχ (chartDom_mono b3 _) jU lU jV lV (θ, p) hq1 h0 hBW 0 κ
      (PF.coupled p.1.1 hβp)
    have d := sl (θ, p) hq1 hβp hβ0 (dirV ν ρ (st p) 0 κ) ((st p).speedE ν ρ) rfl
    have e := ext_line (θ, p) hpΩ _ _ d
    -- the evolution of the constraint functional
    obtain ⟨S, hS⟩ : ∃ S, S = PF.five p.1.1 hβp := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = st p := ⟨_, rfl⟩
    have zβ : z.β = p.1.1 := by rw [hz]; rfl
    have ha := (PF.coupled p.1.1 hβp).ha
    obtain ⟨rU, rV⟩ := refl_pos ν ρ χ (F θ) (T θ) (st p) h0
    obtain ⟨f1, f2, f3, f4⟩ := h7 p.1.1 (lt_of_le_of_lt b7 hq1.1) (refA ν p.1.1) ha
    dsimp only at g1 g2 hdom hvec d e m1 m2 m3 m4 m5 m6
    rw [rU, rV, ← hS] at d e
    have psis : ∀ i, S.psiFn i (fun x => Uu θ p x (dirV ν ρ (st p) 0 κ)) (fun x => Uv θ p x (dirV ν ρ (st p) 0 κ)) =
        (S.eig i + (st p).eps ν ρ) * S.psiFn i ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) +
          S.psiFn i (srcU ν ρ χ (F θ) (T θ) (st p) 0) (srcV ν ρ χ (F θ) (T θ) (st p) 0) := by
      intro i
      rw [psiFn_eq, hvec, map_add, map_add, psi_linOp S i, map_smul]
      simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
      rw [psiFn_eq, psiFn_eq]
      ring
    have brU2 : L2a (refA ν p.1.1) (brU ν ρ χ (F θ) (T θ) (st p)) := by
      have k := memLp_add_mul (2 * refA ν (st p).β * (st p).b - 0) (memLp_add_mul (-((st p).b * (2 * 0 - (st p).eps ν ρ)))
        (memLp_add_mul (-((st p).b * (st p).speedE ν ρ)) (memLp_add_mul (-(2 * refA ν (st p).β * (st p).b - 0)) g1
          (m1 _ ha)) f3) f1) (m3 _ ha)
      refine k.ae_eq (Eventually.of_forall fun x => ?_)
      congr 1
      unfold srcU
      show _ + _ + _ + _ + _ = _
      simp only [show (st p).β = p.1.1 from rfl]
      ring
    have brV2 : L2a (refA ν p.1.1) (brV ν ρ χ (F θ) (T θ) (st p)) := by
      have k := memLp_add_mul (2 * refA ν (st p).β * (st p).b - 0) (memLp_add_mul (-((st p).b * (2 * 0 - (st p).eps ν ρ)))
        (memLp_add_mul (-((st p).b * (st p).speedE ν ρ)) (memLp_add_mul (-(2 * refA ν (st p).β * (st p).b - 0)) g2
          (m2 _ ha)) f4) f2) (m4 _ ha)
      refine k.ae_eq (Eventually.of_forall fun x => ?_)
      congr 1
      unfold srcV
      simp only [show (st p).β = p.1.1 from rfl]
      ring
    have ssrc := sigma_src S (m1 _ ha) (m2 _ ha) brU2 brV2 f3 f4 f1 f2 (m3 _ ha) (m4 _ ha)
      (2 * refA ν (st p).β * (st p).b - 0) ((st p).b * (st p).speedE ν ρ) ((st p).b * (2 * 0 - (st p).eps ν ρ))
    have hsrc : S.sigmaFn (srcU ν ρ χ (F θ) (T θ) (st p) 0) (srcV ν ρ χ (F θ) (T θ) (st p) 0) =
        (2 * refA ν (st p).β * (st p).b - 0) * S.sigmaFn (Dyn.dilOp ((st p).cutVu ν ρ χ (F θ)))
          (Dyn.dilOp ((st p).cutVv ν ρ χ (T θ))) +
        S.sigmaFn (brU ν ρ χ (F θ) (T θ) (st p)) (brV ν ρ χ (F θ) (T θ) (st p)) +
        (st p).b * (st p).speedE ν ρ * S.sigmaFn (refFaDotU ν p.1.1) (refFaDotV ν p.1.1) +
        (st p).b * (2 * 0 - (st p).eps ν ρ) * S.sigmaFn (refFaU ν p.1.1) (refFaV ν p.1.1) -
        (2 * refA ν (st p).β * (st p).b - 0) * S.sigmaFn (fun x => (1 - χ ((st p).lam ρ * x)) * refFaU ν p.1.1 x)
          (fun x => (1 - χ ((st p).lam ρ * x)) * refFaV ν p.1.1 x) := ssrc
    -- the derivative of `b − k`
    have hGd : DifferentiableAt ℝ (fun q : PV => (st q).b - q.1.2.2.1) p := by
      unfold ChartState.b st; fun_prop
    have hGv : fderiv ℝ (fun q : PV => (st q).b - q.1.2.2.1) p (dirV ν ρ (st p) 0 κ) = -κ := by
      have l1 : HasDerivAt (fun t : ℝ => p + t • dirV ν ρ (st p) 0 κ) (dirV ν ρ (st p) 0 κ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirV ν ρ (st p) 0 κ)).const_add p
      have k1 : HasFDerivAt (fun q : PV => (st q).b - q.1.2.2.1) (fderiv ℝ (fun q : PV => (st q).b - q.1.2.2.1) p)
          (p + (0 : ℝ) • dirV ν ρ (st p) 0 κ) := by rw [zero_smul, add_zero]; exact hGd.hasFDerivAt
      have k2 := k1.comp_hasDerivAt (f := fun t : ℝ => p + t • dirV ν ρ (st p) 0 κ) (0 : ℝ) l1
      have k3 : ((fun q : PV => (st q).b - q.1.2.2.1) ∘ fun t : ℝ => p + t • dirV ν ρ (st p) 0 κ) =
          fun t : ℝ => (st p).b - (p.1.2.2.1 + t * κ) := by
        funext t
        have q1 : (st (p + t • dirV ν ρ (st p) 0 κ)).b = (st p).b := by
          show (Real.exp (2 * (p.2 + t * 0)) - 1) / 2 = (Real.exp (2 * p.2) - 1) / 2
          rw [mul_zero, add_zero]
        show (st (p + t • dirV ν ρ (st p) 0 κ)).b - (p.1.2.2.1 + t * κ) = _
        rw [q1]
      rw [k3] at k2
      have k4 : HasDerivAt (fun t : ℝ => (st p).b - (p.1.2.2.1 + t * κ)) (-κ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const κ).const_add p.1.2.2.1).const_sub (st p).b
      exact k2.unique k4
    have hEd : DifferentiableAt ℝ (reflOf (sigRaw PF ρ χ (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ)
        (fun θ => T θ)) θ) p := (Sσ.der (θ, p) hq1).differentiableAt
    have final : -(fderiv ℝ (fun q : PV => ((st q).b - q.1.2.2.1) - reflOf (sigRaw PF ρ χ
        (fun θ : {θ : Fin 4 → ℝ // θ ∈ cube 4} => F θ) (fun θ => T θ)) θ q) p (dirV ν ρ (st p) 0 κ)) =
        κ + S.pinCoeff .weak * (S.eig .weak + (st p).eps ν ρ) *
            S.psiFn .weak ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) +
          S.pinCoeff .amp * (S.eig .amp + (st p).eps ν ρ) *
            S.psiFn .amp ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) +
          2 * refA ν p.1.1 * (st p).b * (S.sigmaFn (Dyn.dilOp ((st p).cutVu ν ρ χ (F θ)))
              (Dyn.dilOp ((st p).cutVv ν ρ χ (T θ))) -
            S.sigmaFn (fun x => (1 - χ ((st p).lam ρ * x)) * refFaU ν p.1.1 x)
              (fun x => (1 - χ ((st p).lam ρ * x)) * refFaV ν p.1.1 x)) +
          S.sigmaFn (brU ν ρ χ (F θ) (T θ) (st p)) (brV ν ρ χ (F θ) (T θ) (st p)) +
          (st p).b * (st p).speedE ν ρ * S.sigmaFn (refFaDotU ν p.1.1) (refFaDotV ν p.1.1) -
          (st p).b * (st p).eps ν ρ * S.sigmaFn (refFaU ν p.1.1) (refFaV ν p.1.1) +
          (st p).speedE ν ρ * sigmaDotFn PF p.1.1 ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) := by
      rw [fderiv_fun_sub hGd hEd, sub_apply, hGv, e]
      have hs1 : S.sigmaFn (fun x => Uu θ p x (dirV ν ρ (st p) 0 κ)) (fun x => Uv θ p x (dirV ν ρ (st p) 0 κ)) =
          S.pinCoeff .weak * ((S.eig .weak + (st p).eps ν ρ) *
            S.psiFn .weak ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ))) +
          S.pinCoeff .amp * ((S.eig .amp + (st p).eps ν ρ) *
            S.psiFn .amp ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ))) +
          S.sigmaFn (srcU ν ρ χ (F θ) (T θ) (st p) 0) (srcV ν ρ χ (F θ) (T θ) (st p) 0) := by
        unfold FiveModeData.sigmaFn
        rw [psis, psis]; ring
      rw [hs1, hsrc, show (st p).β = p.1.1 from rfl]
      ring
    have bU : (fun x => nonlinExpOnlyU ν (y.β s) ((y.state s).cutVu ν ρ χ (F θ)) ((y.state s).cutVv ν ρ χ (T θ)) x +
        χ ((y.state s).lam ρ * x) * lawRemLhU ν ρ (y.state s) ((y.state s).cutVu ν ρ χ (F θ))
          ((y.state s).cutVv ν ρ χ (T θ)) x +
        (y.state s).speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
        (y.state s).mu ν * (y.state s).cutVu ν ρ χ (F θ) x + y.cutRes0U' ν ρ χ (F θ) (T θ) (Ici 0) s x) =
        brU ν ρ χ (F θ) (T θ) (y.state s) := by
      funext x
      rw [ChartTraj.cutRes0U'_eq]
      rfl
    have bV : (fun x => nonlinExpOnlyV ν (y.β s) ((y.state s).cutVu ν ρ χ (F θ)) ((y.state s).cutVv ν ρ χ (T θ)) x +
        χ ((y.state s).lam ρ * x) * lawRemLhV ν ρ (y.state s) ((y.state s).cutVu ν ρ χ (F θ))
          ((y.state s).cutVv ν ρ χ (T θ)) x +
        (y.state s).eps ν ρ * (y.state s).yh ν x - (y.state s).speedE ν ρ * refSdotV ν (y.β s) x +
        y.cutRes0V' ν ρ χ (F θ) (T θ) (Ici 0) s x) =
        brV ν ρ χ (F θ) (T θ) (y.state s) := by
      funext x
      rw [ChartTraj.cutRes0V'_eq]
      rfl
    subst hS hκ
    subst hp
    have final' := final
    refine Eq.trans final' ?_
    unfold chartPhaseRhsH0
    dsimp only
    rw [bU, bV]
    unfold FiveModeData.deltaG
    rw [sub_sub_cancel]
    rfl

/-- **Clause (2) of the inputs of `rc9:chart`** holds beyond a threshold in `β`, on every box on which the denominator of
the chart velocity is bounded below. -/
theorem chart_part2 (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} (hρ : 2 ≤ ρ)
    {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ βr : ℝ, 1 < βr ∧ ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ) (τmax : (Fin 4 → ℝ) → EReal)
      (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ), βr ≤ βch → G.βs ≤ βch → 0 < K₀ →
      (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
      IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T → ChartPart2 PF ρ χ βch K₀ τmax F T := by
  obtain ⟨βr, h1, h2⟩ := chart_part2H h G hg hρ
  exact ⟨βr, h1, fun βch K₀ F₀ T₀ τmax F T hb hbs hK hden hflow =>
    (h2 hχ βch K₀ F₀ T₀ τmax F T hb hbs hK hflow).toPart2 hden⟩

end ThermoBlowup.ChartC1
