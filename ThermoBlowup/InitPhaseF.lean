import ThermoBlowup.InitPhaseE
import ThermoBlowup.FinalChart
import ThermoBlowup.DynVIIC1

/-!
# Proposition `rc9:initialstate`: the phase equation at `s = 0` for an arbitrary chart trajectory of the datum
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

section Congr

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

/-- All quantities of a chart state depend on the fields only through their values at the time `τ` of the state, and
all of them except `k`-terms are independent of `k`. -/
lemma state_congr (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ} {β K h k₁ k₂ τ₁ τ₂ : ℝ}
    (hF : F₁ τ₁ = F₂ τ₂) (hT : T₁ τ₁ = T₂ τ₂) (hβ : βmin ≤ β) :
    (⟨β, K, h, k₁, τ₁⟩ : ChartState).remRu PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).remRu PF ρ χ F₂ T₂ hβ ∧
    (⟨β, K, h, k₁, τ₁⟩ : ChartState).remRv PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).remRv PF ρ χ F₂ T₂ hβ ∧
    (⟨β, K, h, k₁, τ₁⟩ : ChartState).dPhaseG PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).dPhaseG PF ρ χ F₂ T₂ hβ ∧
    (k₁ = k₂ → (⟨β, K, h, k₁, τ₁⟩ : ChartState).phik PF ρ χ F₁ T₁ hβ =
      (⟨β, K, h, k₂, τ₂⟩ : ChartState).phik PF ρ χ F₂ T₂ hβ) ∧
    (k₁ = k₂ → (⟨β, K, h, k₁, τ₁⟩ : ChartState).gaugeG PF ρ χ F₁ T₁ hβ =
      (⟨β, K, h, k₂, τ₂⟩ : ChartState).gaugeG PF ρ χ F₂ T₂ hβ) ∧
    (k₁ = k₂ → rhsSt PF ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) hβ =
      rhsSt PF ρ χ F₂ T₂ (⟨β, K, h, k₂, τ₂⟩ : ChartState) hβ) := by
  have eu : (⟨β, K, h, k₁, τ₁⟩ : ChartState).rawZu ν ρ F₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).rawZu ν ρ F₂ := by
    funext x
    show _ * F₁ τ₁ _ - _ = _ * F₂ τ₂ _ - _
    rw [hF]; rfl
  have ev : (⟨β, K, h, k₁, τ₁⟩ : ChartState).rawZv ν ρ T₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).rawZv ν ρ T₂ := by
    funext x
    show _ * (T₁ τ₁ _ - _) - _ + _ = _ * (T₂ τ₂ _ - _) - _ + _
    rw [hT]; rfl
  have cu : (⟨β, K, h, k₁, τ₁⟩ : ChartState).cutVu ν ρ χ F₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).cutVu ν ρ χ F₂ := by
    funext x; unfold ChartState.cutVu; rw [eu]; rfl
  have cv : (⟨β, K, h, k₁, τ₁⟩ : ChartState).cutVv ν ρ χ T₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).cutVv ν ρ χ T₂ := by
    funext x; unfold ChartState.cutVv; rw [ev]; rfl
  have au : (⟨β, K, h, k₁, τ₁⟩ : ChartState).augUu ν ρ χ F₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).augUu ν ρ χ F₂ := by
    funext x; unfold ChartState.augUu; rw [cu]; rfl
  have av : (⟨β, K, h, k₁, τ₁⟩ : ChartState).augUv ν ρ χ T₁ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).augUv ν ρ χ T₂ := by
    funext x; unfold ChartState.augUv; rw [cv]; rfl
  have mq : ∀ i, (⟨β, K, h, k₁, τ₁⟩ : ChartState).modeQ PF ρ χ F₁ T₁ hβ i =
      (⟨β, K, h, k₂, τ₂⟩ : ChartState).modeQ PF ρ χ F₂ T₂ hβ i := fun i => by
    unfold ChartState.modeQ; rw [au, av]
  have ru : (⟨β, K, h, k₁, τ₁⟩ : ChartState).remRu PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).remRu PF ρ χ F₂ T₂ hβ := by
    funext x; unfold ChartState.remRu; rw [au, mq, mq]
  have rv : (⟨β, K, h, k₁, τ₁⟩ : ChartState).remRv PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₂, τ₂⟩ : ChartState).remRv PF ρ χ F₂ T₂ hβ := by
    funext x; unfold ChartState.remRv; rw [av, mq, mq]
  refine ⟨ru, rv, ?_, ?_, ?_, ?_⟩
  · unfold ChartState.dPhaseG
    dsimp only
    rw [cu, cv]; rfl
  · rintro rfl
    unfold ChartState.phik
    rw [ru, rv]; rfl
  · rintro rfl
    unfold ChartState.gaugeG
    rw [au, av]; rfl
  · rintro rfl
    have pk : (⟨β, K, h, k₁, τ₁⟩ : ChartState).phik PF ρ χ F₁ T₁ hβ = (⟨β, K, h, k₁, τ₂⟩ : ChartState).phik PF ρ χ F₂ T₂ hβ := by
      unfold ChartState.phik
      rw [ru, rv]; rfl
    have bd : burnDensity ν ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) = burnDensity ν ρ χ F₂ T₂ (⟨β, K, h, k₁, τ₂⟩ : ChartState) := by
      funext x; unfold burnDensity; dsimp only; rw [eu, ev]; rfl
    have nu : nonlinExpU ν ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) = nonlinExpU ν ρ χ F₂ T₂ (⟨β, K, h, k₁, τ₂⟩ : ChartState) := by
      funext x; unfold nonlinExpU; dsimp only; rw [bd]
    have nv : nonlinExpV ν ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) = nonlinExpV ν ρ χ F₂ T₂ (⟨β, K, h, k₁, τ₂⟩ : ChartState) := by
      funext x; unfold nonlinExpV; dsimp only; rw [bd]
    have su : srcU ν ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) = srcU ν ρ χ F₂ T₂ (⟨β, K, h, k₁, τ₂⟩ : ChartState) := by
      funext x; unfold srcU; rw [nu, eu, cu]; rfl
    have sv : srcV ν ρ χ F₁ T₁ (⟨β, K, h, k₁, τ₁⟩ : ChartState) = srcV ν ρ χ F₂ T₂ (⟨β, K, h, k₁, τ₂⟩ : ChartState) := by
      funext x; unfold srcV; rw [nv, ev]; rfl
    unfold rhsSt
    dsimp only
    rw [pk, mq, mq, cu, cv, su, sv, au, av]
    rfl

end Congr

lemma st_subst {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    {s₁ s₂ : ChartState} (h : s₁ = s₂) (h₁ : βmin ≤ s₁.β) (h₂ : βmin ≤ s₂.β) :
    s₁.remRu PF ρ χ F T h₁ = s₂.remRu PF ρ χ F T h₂ ∧ s₁.remRv PF ρ χ F T h₁ = s₂.remRv PF ρ χ F T h₂ ∧
      s₁.dPhaseG PF ρ χ F T h₁ = s₂.dPhaseG PF ρ χ F T h₂ := by
  subst h; exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The phase equation at the initial time** for an arbitrary chart trajectory of the datum:
`h'(0)·∂_hG(y₀) = 𝔥⁰(y₀)`. -/
theorem phase_at_zero {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hFam : uc8_familylemma_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ β0 : ℝ, Φ.β₁ ≤ β0 ∧ ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀), β0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
      ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α →
      ∀ (Fc Tc : ℝ → ℝ → ℝ) (k₀ : ℝ), (Fc = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (Tc = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      k₀ = pinFnAt wPin ν β₀ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRu Φ.PF ρ χ Fc Tc hβ₀)
        ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRv Φ.PF ρ χ Fc Tc hβ₀) →
      ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
        Dyn.ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) τmax F T y 0 s₁ →
        y.IsChartTrajOn' Φ.PF ρ χ Φ.β₁ K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
        y.β 0 = β₀ → y.K 0 = K₀ → y.h 0 = familyH0 Φ.PF β₀ hβ₀ α → y.τ 0 = 0 → y.k 0 = k₀ →
        derivWithin y.h (Icc 0 s₁) 0 * (yD Φ.PF K₀ hβ₀ α k₀).dPhaseG Φ.PF ρ χ Fc Tc hβ₀ =
          rhsSt Φ.PF ρ χ Fc Tc (yD Φ.PF K₀ hβ₀ α k₀) hβ₀ := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hAdm := rc9_admissible_final Φ hF ρ C χ hFam
  obtain ⟨βch, hβch, -, hchart⟩ := rc9_chart_final Φ hF ρ C χ hFam Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  obtain ⟨Cbd, Na, Nin, Np, βa, -, hβa, hadm⟩ := hAdm Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  refine ⟨max (βch + 1) βa, hβa.trans (le_max_right _ _), ?_⟩
  intro β₀ K₀ hβ₀ hb hK1 hK2' α hα Fc Tc k₀ hFc hTc hk₀ F T τmax y s₁ hctx htr y1 y2 y3 y4 y5
  have hb1 : βch < β₀ := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hb)
  have hb2 : βa ≤ β₀ := (le_max_right _ _).trans hb
  obtain ⟨-, hadm'⟩ := hadm β₀ K₀ hβ₀ hb2 hK1 hK2'
  obtain ⟨ad1, ad2, -⟩ := hadm' α hα
  -- the constant family
  obtain ⟨τm, Fh, Th, hflow⟩ := (VIIC.rc9_physical_proved' ν ρ hν0 hρ).2
    (fun _ => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) (fun _ => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) (fun _ _ => ⟨ad1, ad2⟩)
    (fun _ _ ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by simp [hε]⟩)
  obtain ⟨smax, yh, hyh, -⟩ := hchart β₀ K₀ hβ₀ hb1 hK1 hK2' (fun _ => α) continuousOn_const (fun _ _ => hα) τm Fh Th hflow
  have hθ : (0 : Fin 4 → ℝ) ∈ cube 4 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9, g10, -⟩ := hyh _ hθ
  obtain ⟨f1, f2, f3, -, -, -, -, f8, -⟩ := hflow.1 _ hθ
  obtain ⟨Fθ, hFθ⟩ : ∃ Fθ, Fθ = Fh 0 := ⟨_, rfl⟩
  obtain ⟨Tθ, hTθ⟩ : ∃ Tθ, Tθ = Th 0 := ⟨_, rfl⟩
  obtain ⟨yθ, hyθ⟩ : ∃ yθ, yθ = yh 0 := ⟨_, rfl⟩
  rw [← hyθ] at g2 g3 g4 g5 g6 g8 g9 g10
  rw [← hFθ, ← hTθ] at g6 g8 g9 g10 f2 f3 f8
  -- the fields agree near `τ = 0`
  obtain ⟨r, r1, r2⟩ := EReal.lt_iff_exists_real_btwn.mp f1
  have hr0 : 0 < r := by exact_mod_cast r1
  have hτm := hctx.sol.pos_time
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = min r (τmax / 2) := ⟨_, rfl⟩
  have hτ0 : 0 < τ' := by rw [hτ']; exact lt_min hr0 (by linarith)
  have hτ1 : τ' ≤ τmax := by rw [hτ']; exact (min_le_right _ _).trans (by linarith)
  have hτ2 : (τ' : EReal) < τm 0 := lt_of_le_of_lt (by rw [hτ']; exact_mod_cast min_le_left _ _) r2
  have hu := f3 τ' F T hτ0 hτ2 (hctx.sol.mono hτ0 hτ1)
  have hs₁ := hctx.s₀_lt_s₁
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩, t15⟩ := htr
  have h0m : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, hs₁.le⟩
  have hev : ∀ᶠ s in 𝓝[Icc 0 s₁] 0, βch < y.β s ∧ y.τ s < τ' :=
    ((t3 0 h0m).eventually (lt_mem_nhds (by rw [y1]; exact hb1))).and
      ((t7 0 h0m).eventually (gt_mem_nhds (by rw [y4]; exact hτ0)))
  rw [nhdsWithin_Icc_eq_nhdsGE hs₁] at hev
  obtain ⟨s₂, hs₂, hsub⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hs₁).mp hev
  have hIco : Ico 0 s₂ ⊆ Icc 0 s₁ := fun s hs => ⟨hs.1, hs.2.le.trans hs₂.2⟩
  have hag : ∀ s ∈ Ico 0 s₂, F (y.τ s) = Fθ (y.τ s) ∧ T (y.τ s) = Tθ (y.τ s) := by
    intro s hs
    have h1 := hu (y.τ s) ⟨(t1 s (hIco hs)).2.2.2.2.2.1, (hsub hs).2⟩
    exact ⟨funext fun X => (h1 X).1, funext fun X => (h1 X).2⟩
  -- the trajectory for the parametric solution
  have hcg : ∀ s ∈ Ico 0 s₂, ∀ hβ : Φ.β₁ ≤ y.β s,
      (y.state s).dPhaseG Φ.PF ρ χ F T hβ = (y.state s).dPhaseG Φ.PF ρ χ Fθ Tθ hβ ∧
      (y.state s).phik Φ.PF ρ χ F T hβ = (y.state s).phik Φ.PF ρ χ Fθ Tθ hβ ∧
      (y.state s).gaugeG Φ.PF ρ χ F T hβ = (y.state s).gaugeG Φ.PF ρ χ Fθ Tθ hβ := by
    intro s hs hβ
    obtain ⟨h1, h2⟩ := hag s hs
    obtain ⟨-, -, c1, c2, c3, -⟩ := state_congr Φ.PF ρ χ (β := y.β s) (K := y.K s) (h := y.h s) (k₁ := y.k s) (k₂ := y.k s)
      (τ₁ := y.τ s) (τ₂ := y.τ s) h1 h2 hβ
    exact ⟨c1, c2 rfl, c3 rfl⟩
  have htr' : y.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τm 0) Fθ Tθ 0 (Ico 0 s₂) := by
    refine ⟨⟨?_, fun s hs => t2 s (hIco hs), t3.mono hIco, t4.mono hIco, t5.mono hIco, t6.mono hIco, t7.mono hIco,
      fun s hs => (t8 s (hIco hs)).mono hIco, fun s hs => (t9 s (hIco hs)).mono hIco, ?_, ?_,
      fun s hs => (t12 s (hIco hs)).mono hIco, ?_, ?_⟩, t15.mono hIco⟩
    · intro s hs
      obtain ⟨-, m2, m3, m4, m5, m6, -⟩ := t1 s (hIco hs)
      refine ⟨(hsub hs).1, m2, m3, m4, m5, m6, lt_trans ?_ hτ2⟩
      exact_mod_cast (hsub hs).2
    · intro s hs
      obtain ⟨h', hh'⟩ := t10 s (hIco hs)
      exact ⟨h', hh'.mono hIco⟩
    · intro s hs hβ
      rw [← (hcg s hs hβ).2.1]
      exact (t11 s (hIco hs) hβ).mono hIco
    · intro s hs hβ
      rw [← (hcg s hs hβ).2.2]
      exact t13 s (hIco hs) hβ
    · intro s hs hβ
      rw [← (hcg s hs hβ).1]
      exact t14 s (hIco hs) hβ
  -- the initial state of the parametric trajectory
  have hF0 : Fθ 0 = Fc 0 := by rw [hFc]; exact funext fun X => (f8 X).1
  have hT0 : Tθ 0 = Tc 0 := by rw [hTc]; exact funext fun X => (f8 X).2
  have est : yθ.state 0 = ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, yθ.k 0, 0⟩ := by
    unfold ChartTraj.state; rw [g2, g3, g4, g5]
  have hk0 : yθ.k 0 = k₀ := by
    have hb0 : Φ.β₁ ≤ yθ.β 0 := by rw [g2]; exact hβ₀
    have h1 := g6 hb0
    obtain ⟨e1, e2, -⟩ := st_subst Φ.PF ρ χ Fθ Tθ est hb0 hβ₀
    obtain ⟨c1, c2, -⟩ := state_congr Φ.PF ρ χ (β := β₀) (K := K₀) (h := familyH0 Φ.PF β₀ hβ₀ α) (k₁ := yθ.k 0) (k₂ := 0)
      (τ₁ := 0) (τ₂ := 0) hF0 hT0 hβ₀
    rw [h1, hk₀, e1, e2, c1, c2]
    rfl
  obtain ⟨-, huniq⟩ := g10 s₂ y hs₂.1 y1 y2 y3 y4 (by rw [y5, hk0]) htr'
  -- the derivative
  have hd : derivWithin y.h (Icc 0 s₁) 0 = derivWithin yθ.h (Ici 0) 0 := by
    have e1 : Icc 0 s₁ =ᶠ[𝓝 0] Ici (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs₁] with t ht
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt ht⟩⟩
    rw [derivWithin_congr_set e1]
    refine Filter.EventuallyEq.derivWithin_eq ?_ (huniq 0 ⟨le_rfl, hs₂.1⟩).2.2.1
    filter_upwards [Ico_mem_nhdsGE hs₂.1] with t ht using (huniq t ht).2.2.1
  have hb0 : Φ.β₁ ≤ yθ.β 0 := by rw [g2]; exact hβ₀
  have hph := g9 0 le_rfl (by exact_mod_cast g1) hb0
  rw [rhs_eq] at hph
  have est' : yθ.state 0 = ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩ := by rw [est, hk0]
  obtain ⟨-, -, e3⟩ := st_subst Φ.PF ρ χ Fθ Tθ est' hb0 hβ₀
  have e4 := rhsSt_congr Φ.PF ρ χ Fθ Tθ est' hb0 hβ₀
  obtain ⟨-, -, c3, -, -, c4⟩ := state_congr Φ.PF ρ χ (β := β₀) (K := K₀) (h := familyH0 Φ.PF β₀ hβ₀ α) (k₁ := k₀) (k₂ := k₀)
      (τ₁ := 0) (τ₂ := 0) hF0 hT0 hβ₀
  rw [e3, e4, c3, c4 rfl] at hph
  rw [hd]
  exact hph

end ThermoBlowup.Datum
