/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.ChartSlow
import ThermoBlowup.HotStripTrace
import ThermoBlowup.HotStripRefInitStated

/-!
# The absorbing strip for the chart of the physical solution

Theorem `hotstripv5:comparison`, Corollary `hotstripv5:smalltrace` and Corollary `hotstripv5:referenceinitial` for the chart of the
physical solution. The general theorems (`hot_strip_comparison`, `hot_strip_smalltrace`, `hotstripv5_referenceinitial_stated`) take
the standing assumptions of the section as hypotheses on functions of `(s, x)`. Here these are derived for every chart trajectory of
an even nonnegative classical solution with the fuel cap `F ≤ C` which satisfies the gauge `(H1)`; the only assumption on the
temperature is `v ≥ −1` on the strip, `(hotstripv5:v)`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- The standing assumptions of Section `hotstripv5:section` on `[s₀, s₁]`, in the form used by the general theorems (with
`δ_strip = 1`). -/
structure StripInputs (ν CF cE kL kR Cl ρ P₀ s₀ s₁ : ℝ) (P Pd β e aeff ε I Bf : ℝ → ℝ) (Φ E v yh : ℝ → ℝ → ℝ) : Prop where
  Pc : ContinuousOn P (Icc s₀ s₁)
  Pge : ∀ t ∈ Icc s₀ s₁, P₀ ≤ P t
  dP : ∀ t ∈ Ioc s₀ s₁, HasDerivAt P (Pd t) t ∧ |Pd t / P t| ≤ Cl * e t
  βc : ContinuousOn β (Icc s₀ s₁)
  βpos : ∀ t ∈ Icc s₀ s₁, 0 < β t
  dβ : ∀ t ∈ Ioc s₀ s₁, HasDerivAt β (e t * β t) t
  Ic : ContinuousOn I (Icc s₀ s₁)
  I0 : I s₀ = 0
  dI : ∀ t ∈ Ioc s₀ s₁, HasDerivAt I (P t ^ 2) t
  slow : ∀ t ∈ Ioc s₀ s₁, 0 ≤ e t ∧ e t ≤ 1 ∧ |aeff t| ≤ 2 * √(P t) ∧ |ε t| ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ 0 < Bf t
  Φc : ContinuousOn (Function.uncurry Φ)
    {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut kL innerC0 (P p.1) ≤ p.2 ∧ p.2 ≤ stripCut kR innerC0 (P p.1)}
  pde : ∀ t ∈ Ioc s₀ s₁, ∀ x, stripCut kL innerC0 (P t) < x → x < stripCut kR innerC0 (P t) →
    DifferentiableAt ℝ (fun s => Φ s x) t ∧ DifferentiableAt ℝ (Φ t) x ∧ DifferentiableAt ℝ (deriv (Φ t)) x ∧
    deriv (fun s => Φ s x) t = ν * deriv (deriv (Φ t)) x - aeff t * x * deriv (Φ t) x +
      (ε t - E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))) * Φ t x ∧
    cE * P t ^ 2 ≤ E t x ∧ -(1 : ℝ) ≤ v t x ∧ 0 ≤ 1 + (yh t x + v t x) / (ρ * Bf t)
  cap : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut kL innerC0 (P t) ≤ x → x ≤ stripCut kR innerC0 (P t) → 0 ≤ Φ t x ∧ Φ t x ≤ CF * β t
  βP : ∀ t ∈ Icc s₀ s₁, 4 * (CF * β t) ≤ P t ^ 2

set_option maxHeartbeats 1600000 in
/-- **The standing assumptions of Section `hotstripv5:section` hold along the chart of the physical solution**, on `[s₀, s_e]` for
every `s_e < s₁`, with `c_E = 1/1000`, `C_F = 2C/K₋` and `C_l = 3 + p + …`. -/
theorem strip_inputs_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) {Cbd kL kR : ℝ} (hCbd : 0 < Cbd) (hkL : 0 < kL)
    (P₀ βmin : ℝ) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧ 5 ≤ βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
          -1 ≤ (y.state s).rawZv ν ρ T x) →
        (∀ s ∈ Icc s₀ s₁, SlowAt ν ρ Kplus 1 y s ∧ Real.exp 1 ≤ Dyn.refP ν (y.β s) ∧ βstar ≤ y.β s ∧
          4 * (2 * Cbd / Kminus * y.β s) ≤ Dyn.refP ν (y.β s) ^ 2) ∧
        ContinuousOn (fun t => Dyn.refP ν (y.β t)) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2) (Icc s₀ s₁) ∧
        ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} ∧
        (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ 2 * Cbd / Kminus * y.β s) ∧
        ∀ se ∈ Ico s₀ s₁, StripInputs ν (2 * Cbd / Kminus) (1 / 1000) kL kR
          (3 + 3 * ((PosPoly.const 1 one_pos).deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) (ρ : ℝ) P₀ s₀ se
          (fun t => Dyn.refP ν (y.β t)) (deriv fun t => Dyn.refP ν (y.β t)) y.β (fun t => (y.state t).speedE ν ρ)
          (y.aEff ν) (fun t => (y.state t).eps ν ρ) (fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2)
          (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => (y.state t).fullFuel ν ρ F x) (fun t x => profEvalE ν (y.β t) x)
          (fun t x => (y.state t).rawZv ν ρ T x) (fun t x => (y.state t).yh ν x) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hCF0 : 0 < 2 * Cbd / Kminus := by positivity
  obtain ⟨βE, -, hE⟩ := strip_E_lower hν1 hν2.le (kR := kR) hkL
  obtain ⟨βO, -, hO⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng (PosPoly.const 1 one_pos) one_pos
  obtain ⟨βJ, -, hJ⟩ := raw_continuousOn_all hρ
  obtain ⟨βR, -, hR⟩ := raw_equations_full hρ
  obtain ⟨βstar, hb, h5, hS⟩ := chart_slowAt hν1 hν2 hρ hKm hKmp M₀ Ng one_pos
    (max (max (max βE βO) (max βJ βR)) (max (max βmin P₀) (max (4 * (2 * Cbd / Kminus)) (Real.exp 1))))
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨bE, bO⟩, bJ, bR⟩, ⟨bm, bP⟩, bC, be⟩ := hb
  refine ⟨βstar, bm, h5, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hcap hv
  have hS' := hS hβs₀ hctx hH1
  have hsl := hO (bO.trans hβs₀) hctx hH1
  have hPe : ∀ s ∈ Icc s₀ s₁, Real.exp 1 ≤ Dyn.refP ν (y.β s) := fun s hs =>
    (be.trans (hS' s hs).1).trans (hS' s hs).2.Pβ
  have hPc : ContinuousOn (fun t => Dyn.refP ν (y.β t)) (Icc s₀ s₁) := hsl.Pc
  obtain ⟨-, hΦc, -⟩ := hJ ν hνI hctx (fun s hs => bJ.trans (hS' s hs).1) (fun s hs => (hS' s hs).2.K0)
  have hcapβ : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ (y.state s).fullFuel ν ρ F x ∧
      (y.state s).fullFuel ν ρ F x ≤ 2 * Cbd / Kminus * y.β s := by
    intro s hs x
    have h1 := hcap (y.τ s) (hctx.τ_mem s hs) ((y.state s).lam ρ * x)
    obtain ⟨h2, h3⟩ := fullFuel_cap (ρ := ρ) hν0 (hS' s hs).2.β0 (half_pos hKm) (hH1 s hs).1 h1.1 h1.2
    refine ⟨h2, h3.trans (mul_le_mul_of_nonneg_right ?_ (hS' s hs).2.β0.le)⟩
    rw [show Cbd * ν / (Kminus / 2) = 2 * Cbd / Kminus * ν by field_simp]
    exact mul_le_of_le_one_right hCF0.le hν2.le
  have hP2c : ContinuousOn (fun σ => Dyn.refP ν (y.β σ) ^ 2) (Icc s₀ s₁) := hPc.pow 2
  have hIc : ContinuousOn (fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2) (Icc s₀ s₁) := by
    rcases le_or_gt s₀ s₁ with h01 | h01
    · have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s₁)
        (by rw [uIcc_of_le h01]; exact hP2c.integrableOn_Icc)
      rwa [uIcc_of_le h01] at h1
    · rw [Icc_eq_empty (not_le.mpr h01)]; exact continuousOn_empty _
  have hβP : ∀ t ∈ Icc s₀ s₁, 4 * (2 * Cbd / Kminus * y.β t) ≤ Dyn.refP ν (y.β t) ^ 2 := by
    intro t ht
    obtain ⟨hβt, h⟩ := hS' t ht
    have h1 : 4 * (2 * Cbd / Kminus) ≤ y.β t := bC.trans hβt
    have h2 := h.Pβ
    have h3 := mul_le_mul_of_nonneg_right h1 h.β0.le
    have h4 : y.β t * y.β t ≤ Dyn.refP ν (y.β t) ^ 2 := by
      rw [sq]; exact mul_le_mul h2 h2 h.β0.le h.P0.le
    linarith
  refine ⟨fun s hs => ⟨(hS' s hs).2, hPe s hs, (hS' s hs).1, hβP s hs⟩, hPc, hIc, hΦc, hcapβ, fun se hse => ?_⟩
  have hsub : Icc s₀ se ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hse.2.le
  have hIoo : ∀ t ∈ Ioc s₀ se, t ∈ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hse.2⟩
  have hβd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := fun t ht => by
    have h := hctx.dβ t ht
    rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
  refine
    { Pc := hPc.mono hsub
      Pge := fun t ht => (bP.trans (hS' t (hsub ht)).1).trans (hS' t (hsub ht)).2.Pβ
      dP := fun t ht => ?_
      βc := hctx.cont_β.mono hsub
      βpos := fun t ht => (hS' t (hsub ht)).2.β0
      dβ := fun t ht => hβd t (hIoo t ht)
      Ic := hIc.mono hsub
      I0 := intervalIntegral.integral_same
      dI := fun t ht => ?_
      slow := fun t ht => ?_
      Φc := hΦc.mono fun p hp => hsub hp.1
      pde := fun t ht x hx1 hx2 => ?_
      cap := fun t ht x _ _ => hcapβ t (hsub ht) x
      βP := fun t ht => hβP t (hsub ht) }
  · obtain ⟨p, hp, hpb⟩ := hsl.Pd t (hIoo t ht)
    have hp' : HasDerivAt (fun t => Dyn.refP ν (y.β t)) p t := hp
    rw [hp'.deriv]
    exact ⟨hp', hpb⟩
  · have hts := hIoo t ht
    have hint : IntervalIntegrable (fun u => Dyn.refP ν (y.β u) ^ 2) volume s₀ t :=
      (hP2c.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right hts.2.le)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (hP2c.mono Ioo_subset_Icc_self) t hts)
      (hP2c.continuousAt (Icc_mem_nhds hts.1 hts.2))
  · have h := (hS' t (Ioo_subset_Icc_self (hIoo t ht))).2
    exact ⟨h.e0, h.e1, h.aeff_le le_rfl, by rw [abs_of_nonneg h.ε0]; exact h.ε1, zero_le_one, le_rfl, h.B0⟩
  · have hts := hIoo t ht
    have htI := Ioo_subset_Icc_self hts
    obtain ⟨hβt, h⟩ := hS' t htI
    have hxI : x ∈ Icc (cutPoint kL (Dyn.refP ν (y.β t))) (cutPoint kR (Dyn.refP ν (y.β t))) := ⟨hx1.le, hx2.le⟩
    obtain ⟨-, -, hEx⟩ := (hE (y.β t) (bE.trans hβt)).2 x hxI
    have hvx := hv t htI x hxI
    obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := (hR ν hνI hctx t hts (bR.trans hβt) h.K0
      (tau_pos hctx t ⟨hts.1, hts.2.le⟩) h.BW x).1
    have hd1 : deriv ((y.state t).fullFuel ν ρ F) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
    have hΦxx' := hΦxx.congr_of_eventuallyEq hd1
    have hΦx0 := hΦx.self_of_nhds
    refine ⟨hΦs.differentiableAt, hΦx0.differentiableAt, hΦxx'.differentiableAt, ?_, hEx, hvx, ?_⟩
    · have e1 : deriv (fun s => (y.state s).fullFuel ν ρ F x) t = _ := hΦs.deriv
      have e2 : deriv (deriv ((y.state t).fullFuel ν ρ F)) x = Φxx := hΦxx'.deriv
      have e3 : deriv ((y.state t).fullFuel ν ρ F) x = Φx x := hΦx0.deriv
      rw [e1]
      show _ = ν * deriv (deriv ((y.state t).fullFuel ν ρ F)) x - y.aEff ν t * x * deriv ((y.state t).fullFuel ν ρ F) x + _
      rw [e2, e3]
      have hyh : (y.state t).yh ν x = refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t := by
        show profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) = _
        rw [profW_eq]; ring
      show _ = _ + ((y.state t).eps ν ρ - profEvalE ν (y.β t) x * Real.exp ((y.state t).rawZv ν ρ T x +
        QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x))) * _
      rw [hyh]
      rfl
    · -- physical nonnegativity
      obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ h.β0 h.K0
      have hq0 : 0 < (y.state t).q := div_pos h.β0 h.K0
      have hqΘ : (y.state t).q * (y.state t).Theta ρ = (ρ : ℝ) * chartB ρ (y.β t) (y.K t) := by
        show y.β t / y.K t * (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) = _
        rw [hqΘ', mul_assoc, ← Real.rpow_add_one hΘ0.ne', sub_add_cancel, hΘB]
      have hYV : (y.state t).yh ν x + (y.state t).rawZv ν ρ T x =
          (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) := by
        unfold ChartState.rawZv ChartState.yh; dsimp only [ChartTraj.state]; ring
      have hρB : 0 < (ρ : ℝ) * chartB ρ (y.β t) (y.K t) := mul_pos hρ0 h.B0
      have e1 : 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) =
          (y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) := by
        rw [hYV, mul_sub, hqΘ, one_add_div hρB.ne']
        congr 1; ring
      show 0 ≤ 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t))
      rw [e1]
      exact div_nonneg (mul_nonneg hq0.le (hctx.nonneg_T _ (hctx.τ_mem t htI) _)) hρB.le

/-- The two-sided edge barrier `𝓑 = C_Fβ{e^{−σd_L} + e^{−σd_R}}` of the strip `x_{k_L} ≤ x ≤ x_{k_R}`, `d_L = P(x − x_{k_L})`,
`d_R = P(x_{k_R} − x)`. -/
noncomputable def edgeBar (CF σ kL kR β P x : ℝ) : ℝ :=
  CF * β * (Real.exp (-(σ * stripDL kL innerC0 P x)) + Real.exp (-(σ * stripDR kR innerC0 P x)))

lemma edgeBar_continuousOn {CF σ kL kR s₀ s₁ : ℝ} {β P : ℝ → ℝ} (hβ : ContinuousOn β (Icc s₀ s₁))
    (hP : ContinuousOn P (Icc s₀ s₁)) (hP0 : ∀ t ∈ Icc s₀ s₁, P t ≠ 0) :
    ContinuousOn (fun q : ℝ × ℝ => edgeBar CF σ kL kR (β q.1) (P q.1) q.2) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} := by
  have m : MapsTo Prod.fst {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} (Icc s₀ s₁) := fun q hq => hq
  have h1 : ContinuousOn (fun q : ℝ × ℝ => β q.1) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} := hβ.comp continuousOn_fst m
  have h2 : ContinuousOn (fun q : ℝ × ℝ => P q.1) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} := hP.comp continuousOn_fst m
  have h3 : ContinuousOn (fun q : ℝ × ℝ => Real.log (P q.1)) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} :=
    h2.log fun q hq => hP0 _ hq
  have h4 : ContinuousOn (fun q : ℝ × ℝ => P q.1 * (q.2 - 1)) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} :=
    h2.mul (continuousOn_snd.sub continuousOn_const)
  unfold edgeBar stripDL stripDR
  exact (continuousOn_const.mul h1).mul
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((h4.sub (continuousOn_const.mul h3)).add
        continuousOn_const)).neg).add
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (((continuousOn_const.mul h3).sub continuousOn_const).sub
        h4)).neg))

set_option maxHeartbeats 800000 in
/-- **Theorem `hotstripv5:comparison` for the chart of the physical solution.** Let `1/2 ≤ ν < 1`, `ρ ≥ 2`, `0 < k_L < k_R`, let the
physical fuel satisfy `0 ≤ F ≤ C`, and let `c_A = e^{−1}/1000` (Lemma `hotstripv5:absorption`), `νσ² ≤ c_A/8`, `γ = c_A/4`,
`C_F = 2C/K₋`. For every chart trajectory with large `β(s₀)` which satisfies the gauge `(H1)` and `v ≥ −1` on the moving strip
`I(s) = [x_{k_L}(s), x_{k_R}(s)]`, and every `A₀ ≥ 0` with `𝓕(s₀, x) ≤ 𝓑(s₀, x) + A₀` on `I(s₀)`:
`𝓕(s, x) ≤ 𝓑(s, x) + A₀e^{−γ𝓘(s, s₀)}` for `x ∈ I(s)`, `𝓘 = ∫_{s₀}^sP²`. The threshold does not depend on the length of the time
interval. -/
theorem hotstripv5_comparison_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) {Cbd kL kR σ : ℝ} (hCbd : 0 < Cbd) (hkL : 0 < kL)
    (hkLR : kL < kR) (hσ : 0 < σ) (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * (1 / 1000) / 8) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
          -1 ≤ (y.state s).rawZv ν ρ T x) →
        ∀ A₀ : ℝ, 0 ≤ A₀ →
          (∀ x ∈ Icc (cutPoint kL ((y.state s₀).P ν)) (cutPoint kR ((y.state s₀).P ν)),
            (y.state s₀).fullFuel ν ρ F x ≤ edgeBar (2 * Cbd / Kminus) σ kL kR (y.β s₀) ((y.state s₀).P ν) x + A₀) →
          ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
            (y.state s).fullFuel ν ρ F x ≤ edgeBar (2 * Cbd / Kminus) σ kL kR (y.β s) ((y.state s).P ν) x +
              A₀ * Real.exp (-(Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..s, (y.state σ).P ν ^ 2)) := by
  have hν0 : 0 < ν := by linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
  have hCl : (0 : ℝ) ≤ 3 + 3 * ((PosPoly.const 1 one_pos).deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by positivity
  obtain ⟨P₀, -, hcomp⟩ := hot_strip_comparison (ν := ν) (CF := 2 * Cbd / Kminus) (cE := 1 / 1000) (σ := σ) (kL := kL) (kR := kR)
    (c0 := innerC0) (ρ := (ρ : ℝ)) hν0 hν2.le (by positivity) (by norm_num) hσ hνσ hkL hkLR hCl hρ1
  obtain ⟨βstar, -, h5, hin⟩ := strip_inputs_chart hν1 hν2 hρ hKm hKmp M₀ Ng (kR := kR) hCbd hkL P₀ 0
  refine ⟨βstar, by linarith, fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hcap hv A₀ hA₀ hinit => ?_⟩
  obtain ⟨hS, hPc, hIc, hΦc, -, hstr⟩ := hin hβs₀ hctx hH1 hcap hv
  have hcore : ∀ se ∈ Ico s₀ s₁, ∀ x ∈ Icc (cutPoint kL (Dyn.refP ν (y.β se))) (cutPoint kR (Dyn.refP ν (y.β se))),
      (y.state se).fullFuel ν ρ F x ≤ edgeBar (2 * Cbd / Kminus) σ kL kR (y.β se) (Dyn.refP ν (y.β se)) x +
        A₀ * Real.exp (-(Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..se, Dyn.refP ν (y.β σ) ^ 2)) := by
    intro se hse x hx
    have h := hstr se hse
    exact hcomp hse.1 hA₀ h.Pc h.Pge h.dP h.βc h.βpos h.dβ h.Ic h.I0 h.dI h.slow h.Φc h.pde h.cap
      (fun x h1 h2 => hinit x ⟨h1, h2⟩) se ⟨hse.1, le_rfl⟩ x hx.1 hx.2
  intro s hs
  rcases hs.2.eq_or_lt with hs1 | hs1
  · rcases (hs.1.trans hs.2).eq_or_lt with h01 | h01
    · -- a single time
      have hss : s = s₀ := by linarith
      rw [hss]
      intro x hx
      rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hinit x hx
    · rw [hs1]
      refine strip_right_endpoint h01 hPc (fun t ht => (hS t ht).2.1) hΦc
        (g := fun t x => edgeBar (2 * Cbd / Kminus) σ kL kR (y.β t) (Dyn.refP ν (y.β t)) x +
          A₀ * Real.exp (-(Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2))) ?_ hcore
      have m : MapsTo Prod.fst {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} (Icc s₀ s₁) := fun q hq => hq
      exact (edgeBar_continuousOn hctx.cont_β hPc fun t ht => (hS t ht).1.P0.ne').add
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hIc.comp continuousOn_fst m)).neg))
  · exact hcore s ⟨hs.1, hs1⟩

lemma edgeBar_nonneg {CF σ kL kR β P x : ℝ} (h : 0 ≤ CF * β) : 0 ≤ edgeBar CF σ kL kR β P x :=
  mul_nonneg h (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

set_option maxHeartbeats 1600000 in
/-- **Corollary `hotstripv5:smalltrace` for the chart of the physical solution.** In the setting of `hotstripv5_comparison_chart` let
`J > 0` and `k_L < k₁ ≤ k₂ < k_R` with `σ min(k₁ − k_L, k_R − k₂) ≥ J + 2`; `γ = e^{−1}/4000`, `C_F = 2C/K₋`. For every `A₀ ≥ 0` with
`𝓕(s₀, ·) ≤ 𝓑(s₀, ·) + A₀` on `I(s₀)`: `𝓕 ≤ ½P^{−J} + A₀e^{−γ𝓘(s, s₀)}` for `x_{k₁} ≤ x ≤ x_{k₂}`, and if `A₀ ≤ ½P(s₀)^{−J}` then `𝓕 ≤ P^{−J}`
there from `s₀` on. With the fuel cap alone, `𝓕 ≤ P^{−J}` at every time with `γ𝓘 ≥ J log P + log(2C_Fβ(s₀))`, and this holds at every
time with `s − s₀ ≥ C_J log P(s₀)/P(s₀)²`, `C_J = 8(J + 1)/γ`. -/
theorem hotstripv5_smalltrace_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) {Cbd kL kR k₁ k₂ σ J : ℝ} (hCbd : 0 < Cbd) (hkL : 0 < kL)
    (hk1 : kL < k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ < kR) (hσ : 0 < σ) (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * (1 / 1000) / 8)
    (hJ : 0 < J) (hσd : J + 2 ≤ σ * min (k₁ - kL) (kR - k₂)) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
          -1 ≤ (y.state s).rawZv ν ρ T x) →
        (∀ A₀ : ℝ, 0 ≤ A₀ →
          (∀ x ∈ Icc (cutPoint kL ((y.state s₀).P ν)) (cutPoint kR ((y.state s₀).P ν)),
            (y.state s₀).fullFuel ν ρ F x ≤ edgeBar (2 * Cbd / Kminus) σ kL kR (y.β s₀) ((y.state s₀).P ν) x + A₀) →
          (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ ((y.state s).P ν)) (cutPoint k₂ ((y.state s).P ν)),
            (y.state s).fullFuel ν ρ F x ≤ 1 / 2 * (y.state s).P ν ^ (-J) +
              A₀ * Real.exp (-(Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..s, (y.state σ).P ν ^ 2))) ∧
          (A₀ ≤ 1 / 2 * (y.state s₀).P ν ^ (-J) →
            ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ ((y.state s).P ν)) (cutPoint k₂ ((y.state s).P ν)),
              (y.state s).fullFuel ν ρ F x ≤ (y.state s).P ν ^ (-J))) ∧
        (∀ s ∈ Icc s₀ s₁, J * Real.log ((y.state s).P ν) + Real.log (2 * (2 * Cbd / Kminus * y.β s₀)) ≤
            Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..s, (y.state σ).P ν ^ 2 →
          ∀ x ∈ Icc (cutPoint k₁ ((y.state s).P ν)) (cutPoint k₂ ((y.state s).P ν)),
            (y.state s).fullFuel ν ρ F x ≤ (y.state s).P ν ^ (-J)) ∧
        (∀ s ∈ Icc s₀ s₁, 8 * (J + 1) / (Real.exp (-1) * (1 / 1000) / 4) *
            (Real.log ((y.state s₀).P ν) / (y.state s₀).P ν ^ 2) ≤ s - s₀ →
          J * Real.log ((y.state s).P ν) + Real.log (2 * (2 * Cbd / Kminus * y.β s₀)) ≤
            Real.exp (-1) * (1 / 1000) / 4 * ∫ σ in s₀..s, (y.state σ).P ν ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
  obtain ⟨β₁, hβ₁, hcmp⟩ := hotstripv5_comparison_chart hν1 hν2 hρ hKm hKmp M₀ Ng hCbd hkL
    (by linarith : kL < kR) hσ hνσ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Real.exp (-1) * (1 / 1000) / 4 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨Cl, hCl⟩ : ∃ Cl, Cl = 3 + 3 * ((PosPoly.const 1 one_pos).deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := ⟨_, rfl⟩
  have hCl0 : 0 < Cl := by rw [hCl]; positivity
  obtain ⟨CF, hCF⟩ : ∃ CF, CF = 2 * Cbd / Kminus := ⟨_, rfl⟩
  have hCF0 : 0 < CF := by rw [hCF]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨βstar, hbm, h5, hin⟩ := strip_inputs_chart hν1 hν2 hρ hKm hKmp M₀ Ng (kR := kR) hCbd hkL 0
    (max β₁ (max (J * Cl / γ) (Cl * (8 * (J + 1) / γ) / Real.log 2)))
  refine ⟨βstar, by linarith, fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hcap hv => ?_⟩
  obtain ⟨hS, hPc, hIc, hΦc, hcapβ, hstr⟩ := hin hβs₀ hctx hH1 hcap hv
  have hcmp' := hcmp F₀ T₀ F T τmax y s₀ s₁ (((le_max_left _ _).trans hbm).trans hβs₀) hctx hH1 hcap hv
  rw [← hCl] at hstr
  rw [← hCF] at hcapβ hcmp' hS ⊢
  rw [← hγ] at hcmp' ⊢
  have hPpos : ∀ t ∈ Icc s₀ s₁, 0 < Dyn.refP ν (y.β t) := fun t ht => (hS t ht).1.P0
  have hP1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ Dyn.refP ν (y.β t) := fun t ht => le_trans (by norm_num) (hS t ht).1.P8
  have hbig : ∀ t ∈ Icc s₀ s₁, J * Cl / γ ≤ Dyn.refP ν (y.β t) ∧ Cl * (8 * (J + 1) / γ) / Real.log 2 ≤ Dyn.refP ν (y.β t) :=
    fun t ht => ⟨((((le_max_left _ _).trans (le_max_right _ _)).trans hbm).trans (hS t ht).2.2.1).trans (hS t ht).1.Pβ,
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hbm).trans (hS t ht).2.2.1).trans (hS t ht).1.Pβ⟩
  -- the derivative data at interior times
  have hd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun t => Dyn.refP ν (y.β t)) (deriv (fun t => Dyn.refP ν (y.β t)) t) t ∧
      |deriv (fun t => Dyn.refP ν (y.β t)) t / Dyn.refP ν (y.β t)| ≤ Cl ∧
      HasDerivAt (fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2) (Dyn.refP ν (y.β t) ^ 2) t ∧
      J * |deriv (fun t => Dyn.refP ν (y.β t)) t / Dyn.refP ν (y.β t)| ≤ γ * Dyn.refP ν (y.β t) ^ 2 := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have h := hstr t ⟨ht.1.le, ht.2⟩
    obtain ⟨h1, h2⟩ := h.dP t ⟨ht.1, le_rfl⟩
    have h3 : |deriv (fun t => Dyn.refP ν (y.β t)) t / Dyn.refP ν (y.β t)| ≤ Cl :=
      h2.trans (mul_le_of_le_one_right hCl0.le (hS t htI).1.e1)
    refine ⟨h1, h3, h.dI t ⟨ht.1, le_rfl⟩, ?_⟩
    have h4 := (div_le_iff₀ hγ0).mp (hbig t htI).1
    have h5' : Dyn.refP ν (y.β t) ≤ Dyn.refP ν (y.β t) ^ 2 := by nlinarith [hP1 t htI]
    calc J * |deriv (fun t => Dyn.refP ν (y.β t)) t / Dyn.refP ν (y.β t)| ≤ J * Cl := mul_le_mul_of_nonneg_left h3 hJ.le
      _ ≤ Dyn.refP ν (y.β t) * γ := h4
      _ ≤ γ * Dyn.refP ν (y.β t) ^ 2 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h5' hγ0.le
  -- the edge barrier between the interior cuts
  have hedge : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ (Dyn.refP ν (y.β s))) (cutPoint k₂ (Dyn.refP ν (y.β s))),
      edgeBar CF σ kL kR (y.β s) (Dyn.refP ν (y.β s)) x ≤ 1 / 2 * Dyn.refP ν (y.β s) ^ (-J) := by
    intro s hs x hx
    obtain ⟨d1, d2⟩ := interior_distances (kL := kL) (kR := kR) (hP1 s hs) hx.1 hx.2
    have hlog := Real.log_nonneg (hP1 s hs)
    refine interior_barrier_small (dstar := min (k₁ - kL) (kR - k₂)) (hP1 s hs) hσ.le (mul_nonneg hCF0.le (hS s hs).1.β0.le)
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hlog).trans d1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hlog).trans d2) hσd ?_
    rw [Real.rpow_two]; linarith [(hS s hs).2.2.2]
  have hin' : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ (Dyn.refP ν (y.β s))) (cutPoint k₂ (Dyn.refP ν (y.β s))),
      x ∈ Icc (cutPoint kL (Dyn.refP ν (y.β s))) (cutPoint kR (Dyn.refP ν (y.β s))) := fun s hs x hx =>
    ⟨(cutPoint_mono (hP1 s hs) hk1.le).trans hx.1, hx.2.trans (cutPoint_mono (hP1 s hs) hk2.le)⟩
  have hA : ∀ A₀ : ℝ, 0 ≤ A₀ →
      (∀ x ∈ Icc (cutPoint kL (Dyn.refP ν (y.β s₀))) (cutPoint kR (Dyn.refP ν (y.β s₀))),
        (y.state s₀).fullFuel ν ρ F x ≤ edgeBar CF σ kL kR (y.β s₀) (Dyn.refP ν (y.β s₀)) x + A₀) →
      ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ (Dyn.refP ν (y.β s))) (cutPoint k₂ (Dyn.refP ν (y.β s))),
        (y.state s).fullFuel ν ρ F x ≤ 1 / 2 * Dyn.refP ν (y.β s) ^ (-J) +
          A₀ * Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)) := fun A₀ hA₀ hinit s hs x hx =>
    (hcmp' A₀ hA₀ hinit s hs x (hin' s hs x hx)).trans (add_le_add (hedge s hs x hx) le_rfl)
  -- `P^J e^{−γ𝓘}` does not increase
  have hanti : AntitoneOn (fun s => Dyn.refP ν (y.β s) ^ J * Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)))
      (Icc s₀ s₁) := by
    have hp : ∀ t ∈ Ioo s₀ s₁, _ := fun t ht =>
      prepared_monotone (hd t ht).1 (hPpos t (Ioo_subset_Icc_self ht)) (hd t ht).2.2.1 hJ.le (hd t ht).2.2.2
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((hPc.rpow_const fun t ht => Or.inl (hPpos t ht).ne').mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hIc).neg)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hp t ht).1.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hp t ht).1.deriv]
      exact (hp t ht).2
  refine ⟨fun A₀ hA₀ hinit => ⟨hA A₀ hA₀ hinit, fun hA₁ s hs x hx => ?_⟩, fun s hs hw x hx => ?_, fun s hs hw => ?_⟩
  · -- prepared initial fuel
    have h0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
    have hP0 := hPpos s₀ h0
    have hPs := hPpos s hs
    have h1 := hanti h0 hs hs.1
    simp only [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : A₀ * Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)) ≤ 1 / 2 * Dyn.refP ν (y.β s) ^ (-J) := by
      have e1 : Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)) ≤ Dyn.refP ν (y.β s₀) ^ J * Dyn.refP ν (y.β s) ^ (-J) := by
        rw [Real.rpow_neg hPs.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPs _), mul_comm]
        exact h1
      have hA₁' : A₀ ≤ 1 / 2 * Dyn.refP ν (y.β s₀) ^ (-J) := hA₁
      have hq : 0 < Dyn.refP ν (y.β s₀) ^ J := Real.rpow_pos_of_pos hP0 _
      refine (mul_le_mul hA₁' e1 (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hP0.le _))).trans (le_of_eq ?_)
      rw [Real.rpow_neg hP0.le]
      field_simp
    have h3 := hA A₀ hA₀ hinit s hs x hx
    show _ ≤ Dyn.refP ν (y.β s) ^ (-J)
    linarith
  · -- the fuel cap and the waiting condition
    have h0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
    have hPs := hPpos s hs
    have hCβ : 0 < CF * y.β s₀ := mul_pos hCF0 (hS s₀ h0).1.β0
    have h3 := hA (CF * y.β s₀) hCβ.le (fun x _ => ((hcapβ s₀ h0 x).2).trans
      (le_add_of_nonneg_left (edgeBar_nonneg hCβ.le))) s hs x hx
    have h2 : CF * y.β s₀ * Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)) ≤ 1 / 2 * Dyn.refP ν (y.β s) ^ (-J) := by
      have e1 : Real.exp (-(γ * ∫ σ in s₀..s, Dyn.refP ν (y.β σ) ^ 2)) ≤
          Dyn.refP ν (y.β s) ^ (-J) * (2 * (CF * y.β s₀))⁻¹ := by
        have e2 : Dyn.refP ν (y.β s) ^ (-J) * (2 * (CF * y.β s₀))⁻¹ =
            Real.exp (-(J * Real.log (Dyn.refP ν (y.β s)) + Real.log (2 * (CF * y.β s₀)))) := by
          rw [neg_add, Real.exp_add, Real.rpow_def_of_pos hPs, Real.exp_neg (Real.log (2 * (CF * y.β s₀))),
            Real.exp_log (by positivity), mul_neg, mul_comm (Real.log _) J]
        rw [e2]
        exact Real.exp_le_exp.mpr (neg_le_neg hw)
      refine (mul_le_mul_of_nonneg_left e1 hCβ.le).trans (le_of_eq ?_)
      have hβ0 := (hS s₀ h0).1.β0.ne'
      field_simp
    show _ ≤ Dyn.refP ν (y.β s) ^ (-J)
    linarith
  · -- the waiting time
    have h0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
    have hP0 := hPpos s₀ h0
    have hP01 := hP1 s₀ h0
    obtain ⟨tw, htw⟩ : ∃ tw, tw = 8 * (J + 1) / γ * (Real.log (Dyn.refP ν (y.β s₀)) / Dyn.refP ν (y.β s₀) ^ 2) := ⟨_, rfl⟩
    have hw' : tw ≤ s - s₀ := by rw [htw]; exact hw
    have hlP1 : 1 ≤ Real.log (Dyn.refP ν (y.β s₀)) := by
      have h := Real.log_le_log (Real.exp_pos 1) (hS s₀ h0).2.1
      rwa [Real.log_exp] at h
    have htw0 : 0 ≤ tw := by rw [htw]; positivity
    have htsI : s₀ + tw ∈ Icc s₀ s₁ := ⟨by linarith, by linarith [hs.2]⟩
    have hsmall : Cl * (s₀ + tw - s₀) ≤ Real.log 2 := by
      have e1 : Real.log (Dyn.refP ν (y.β s₀)) / Dyn.refP ν (y.β s₀) ^ 2 ≤ 1 / Dyn.refP ν (y.β s₀) := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have := Real.log_le_self hP0.le
        nlinarith
      have e2 : Cl * tw ≤ Cl * (8 * (J + 1) / γ) * (1 / Dyn.refP ν (y.β s₀)) := by
        rw [htw, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left e1 (by positivity)
      have e3 := (div_le_iff₀ hl2).mp (hbig s₀ h0).2
      have e4 : Cl * (8 * (J + 1) / γ) * (1 / Dyn.refP ν (y.β s₀)) ≤ Real.log 2 := by
        rw [mul_one_div, div_le_iff₀ hP0]; linarith
      rw [add_sub_cancel_left]
      exact e2.trans e4
    have hsub : Icc s₀ (s₀ + tw) ⊆ Icc s₀ s₁ := Icc_subset_Icc_right htsI.2
    have hsubo : ∀ t ∈ Ioo s₀ (s₀ + tw), t ∈ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 htsI.2⟩
    have hwait : 4 * (J * Real.log (2 * Dyn.refP ν (y.β s₀)) + Real.log (2 * (CF * y.β s₀))) / (γ * Dyn.refP ν (y.β s₀) ^ 2) ≤
        s₀ + tw - s₀ := by
      have hCβ : 0 < CF * y.β s₀ := mul_pos hCF0 (hS s₀ h0).1.β0
      have e1 : Real.log (2 * Dyn.refP ν (y.β s₀)) ≤ 2 * Real.log (Dyn.refP ν (y.β s₀)) := by
        rw [Real.log_mul two_ne_zero hP0.ne']
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith
      have e2 : Real.log (2 * (CF * y.β s₀)) ≤ 2 * Real.log (Dyn.refP ν (y.β s₀)) := by
        have h1 : 2 * (CF * y.β s₀) ≤ Dyn.refP ν (y.β s₀) ^ 2 := by linarith [(hS s₀ h0).2.2.2]
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have e3 : 4 * (J * Real.log (2 * Dyn.refP ν (y.β s₀)) + Real.log (2 * (CF * y.β s₀))) ≤
          8 * (J + 1) * Real.log (Dyn.refP ν (y.β s₀)) := by nlinarith [mul_le_mul_of_nonneg_left e1 hJ.le]
      rw [add_sub_cancel_left, htw]
      refine (div_le_div_of_nonneg_right e3 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h1 := waiting_condition (P := fun t => Dyn.refP ν (y.β t)) (Pd := deriv fun t => Dyn.refP ν (y.β t))
      (I := fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2) (J := J) (K := Real.log (2 * (CF * y.β s₀))) htsI.1 hγ0 hJ.le
      (fun t ht => hPpos t (hsub ht)) (hPc.mono hsub) (fun t ht => (hd t (hsubo t ht)).1) (fun t ht => (hd t (hsubo t ht)).2.1)
      hsmall (hIc.mono hsub) intervalIntegral.integral_same (fun t ht => (hd t (hsubo t ht)).2.2.1) hwait
    have hsub2 : Icc (s₀ + tw) s₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_left htsI.1
    exact wait_persists (P := fun t => Dyn.refP ν (y.β t)) (Pd := deriv fun t => Dyn.refP ν (y.β t))
      (I := fun t => ∫ σ in s₀..t, Dyn.refP ν (y.β σ) ^ 2) (by linarith : s₀ + tw ≤ s) hs.2
      (fun t ht => hPpos t (hsub2 ht)) (hPc.mono hsub2) (hIc.mono hsub2)
      (fun t ht => (hd t ⟨lt_of_le_of_lt htsI.1 ht.1, ht.2⟩).1) (fun t ht => (hd t ⟨lt_of_le_of_lt htsI.1 ht.1, ht.2⟩).2.2.1)
      (fun t ht => (mul_le_mul_of_nonneg_left (le_abs_self _) hJ.le).trans
        (hd t ⟨lt_of_le_of_lt htsI.1 ht.1, ht.2⟩).2.2.2) h1

set_option maxHeartbeats 1600000 in
/-- **Corollary `hotstripv5:referenceinitial` for the chart of the physical solution.** In the setting of
`hotstripv5_smalltrace_chart` let `σ ≤ 1/100` and let `N_in` be a fixed polynomial. If `𝓕(s₀, x) ≤ N_in(a₀)f(s₀, x)` on the initial
strip, then `𝓕(s₀, x) ≤ 𝓑(s₀, x)` there (`A₀ = 0`), and `𝓕 ≤ P^{−J}` for `x_{k₁} ≤ x ≤ x_{k₂}` from `s₀` on. This applies when the initial
physical fuel is a nonnegative cutoff of the reference fuel (`N_in = 1`). -/
theorem hotstripv5_referenceinitial_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng Nin : PosPoly) {Cbd kL kR k₁ k₂ σ J : ℝ} (hCbd : 0 < Cbd) (hkL : 0 < kL)
    (hk1 : kL < k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ < kR) (hσ : 0 < σ) (hσc : σ ≤ 1 / 100)
    (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * (1 / 1000) / 8) (hJ : 0 < J) (hσd : J + 2 ≤ σ * min (k₁ - kL) (kR - k₂)) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ), s₀ < s₁ →
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint kL ((y.state s).P ν)) (cutPoint kR ((y.state s).P ν)),
          -1 ≤ (y.state s).rawZv ν ρ T x) →
        (∀ x ∈ Icc (cutPoint kL ((y.state s₀).P ν)) (cutPoint kR ((y.state s₀).P ν)),
          (y.state s₀).fullFuel ν ρ F x ≤ Nin.eval ((y.state s₀).a ν) * Dyn.profF ν (y.β s₀) x) →
        (∀ x ∈ Icc (cutPoint kL ((y.state s₀).P ν)) (cutPoint kR ((y.state s₀).P ν)),
          (y.state s₀).fullFuel ν ρ F x ≤ edgeBar (2 * Cbd / Kminus) σ kL kR (y.β s₀) ((y.state s₀).P ν) x) ∧
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ ((y.state s).P ν)) (cutPoint k₂ ((y.state s).P ν)),
          (y.state s).fullFuel ν ρ F x ≤ (y.state s).P ν ^ (-J) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
  have hCF0 : 0 < 2 * Cbd / Kminus := by positivity
  have hCl : (0 : ℝ) ≤ 3 + 3 * ((PosPoly.const 1 one_pos).deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by positivity
  obtain ⟨Sin, hSin⟩ : ∃ S, S = ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k := ⟨_, rfl⟩
  have hSin0 : 0 ≤ Sin := by rw [hSin]; exact posPoly_sum_nonneg Nin
  obtain ⟨P₀, β₁, -, href⟩ := hotstripv5_referenceinitial_stated (ν := ν) (CF := 2 * Cbd / Kminus) (cE := 1 / 1000) (σ := σ)
    (kL := kL) (kR := kR) (c0 := innerC0) (ρ := (ρ : ℝ)) (J := J) (k1 := k₁) (k2 := k₂) hν0 hν2.le hCF0 (by norm_num) hσ hνσ hσc hkL
    (by linarith) hCl hρ1 hJ hk1 hk12 hk2 hσd (Sin * 3 ^ Nin.deg) Nin.deg
  obtain ⟨β₂, hβ₂, htr⟩ := hotstripv5_smalltrace_chart hν1 hν2 hρ hKm hKmp M₀ Ng hCbd hkL hk1 hk12 hk2 hσ hνσ hJ hσd
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βRB, hRB⟩ := assembled_reference_bound canonColdFamily
  obtain ⟨βstar, hbm, h5, hin⟩ := strip_inputs_chart hν1 hν2 hρ hKm hKmp M₀ Ng (kR := kR) hCbd hkL P₀
    (max (max β₁ β₂) (max βZ βRB))
  simp only [max_le_iff] at hbm
  obtain ⟨⟨b1, b2⟩, bZ, bRB⟩ := hbm
  refine ⟨βstar, by linarith, fun F₀ T₀ F T τmax y s₀ s₁ h01 hβs₀ hctx hH1 hcap hv hinit => ?_⟩
  obtain ⟨hS, hPc, hIc, hΦc, hcapβ, hstr⟩ := hin hβs₀ hctx hH1 hcap hv
  have h0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01.le
  have h := hstr s₀ ⟨le_rfl, h01⟩
  have hS0 := (hS s₀ h0).1
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s₀) := by linarith [hS0.a5]
  have halog : refA ν (y.β s₀) ≤ 3 * Real.log (y.β s₀) := hS0.cold.halog
  have hN : Nin.eval (refA ν (y.β s₀)) ≤ Sin * 3 ^ Nin.deg * (Real.log (y.β s₀) + 1) ^ Nin.deg := by
    have e1 := posPoly_eval_le Nin ha1
    rw [← hSin] at e1
    refine e1.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hSin0
  have hfirst := (href le_rfl h.Pc h.Pge h.dP h.βc h.βpos h.dβ h.Ic h.I0 h.dI h.slow h.Φc h.pde h.cap
    (Nin := Nin.eval (refA ν (y.β s₀))) (f := Dyn.profF ν (y.β s₀))
    (fun x h1 h2 => ⟨(hcapβ s₀ h0 x).1, hinit x ⟨h1, h2⟩⟩)
    (fun x hx22 hx2 => by
      obtain ⟨hy, hG⟩ := hZ (y.β s₀) (bZ.trans hβs₀) ν hνI
      have hrb := (hRB (y.β s₀) (bRB.trans hβs₀) ν hνI _ hy hG).2 x hx22 hx2
      have hx0 : 0 ≤ x := by
        by_contra hneg
        push Not at hneg
        have hx22' : 22 ≤ Dyn.refP ν (y.β s₀) * (x - 1) := hx22
        nlinarith [hS0.P0]
      have hf_eq : Dyn.profF ν (y.β s₀) x = asmF canonK canonK' (y.β s₀) ν (mZero canonK canonK' (y.β s₀) ν) x := by
        rw [profF_eq, refF_eq_abs, abs_of_nonneg hx0]
      rw [hf_eq]; exact hrb)
    (Nin.eval_nonneg (by linarith)) hN (b1.trans hβs₀) h.βP).1
  refine ⟨fun x hx => hfirst x hx.1 hx.2, ?_⟩
  have h2 := (htr F₀ T₀ F T τmax y s₀ s₁ (b2.trans hβs₀) hctx hH1 hcap hv).1 0 le_rfl
    (fun x hx => by rw [add_zero]; exact hfirst x hx.1 hx.2)
  exact h2.2 (mul_nonneg (by norm_num) (Real.rpow_nonneg hS0.P0.le _))

end ThermoBlowup.DynCold
