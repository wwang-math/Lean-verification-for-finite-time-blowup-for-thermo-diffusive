/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part a): Standing dynamic context `ChartCtx`, interval-aware chart derivatives,
and Lemma `coldtrajv5:raw` from `ChartCtx`

This file introduces the repaired dynamic foundation in `ThermoBlowup.Dyn`:
1. Interval-aware chart velocity `ChartTraj.cVelOn` / `cVelWithin` (`c = 2 a b - h_s` using
   `derivWithin` on the trajectory interval, eliminating junk two-sided derivatives at endpoints),
   together with `aEffOn`, `cutResUOn/VOn`, `cutRes0UOn/VOn`, `sourceGU_uOn/vOn`, and invariance
   lemmas under subinterval restriction and agreement with `ChartTraj.cVel` in the interior.
2. Interval-aware standing hypotheses and tubes (`ChartGaugeH1On`/`ChartGaugeH1'`,
   `ExactGaugeH3On`, `CoarseTubeOn`/`CoarseTube'`, `SharpTubeOn`/`SharpTube'`,
   `TubeInputsTIOn`/`TubeInputsTI'`, `shootingPhiOn`, `TubeP1_P5On`, `ChartTraj.IsChartTrajOn'`).
3. The standing dynamic context `ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁` packaging:
   - `s₀ < s₁` (nondegenerate chart interval, guaranteeing `UniqueDiffOn ℝ (Icc s₀ s₁)`),
   - `IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T` with evenness and nonnegativity of `F, T`,
   - `0 ≤ y.τ s < τmax`, `1 < y.β s`, `0 < y.K s`, and `calWdot (y.β s) < pExp ρ * (y.state s).B ρ`,
   - the chart ODEs for `β`, `K`, `τ` within `Icc s₀ s₁` (`phiBeta`, `phiK`, `phiTau`),
   - `ContDiffOn ℝ 1 y.h (Icc s₀ s₁)`.
4. Restriction of `ChartCtx` to subintervals (`ChartCtx.mono`), construction of `ChartCtx` from
   `IsChartTrajOn` / `IsChartTrajOn'` + classical solution (`ChartCtx.of_isChartTrajOn`,
   `ChartCtx.of_isChartTrajOn'`), and **the test**: full derivation of Lemma `coldtrajv5:raw`
   (`coldtrajv5:fullfuel`, `coldtrajv5:u`, `coldtrajv5:v`, and the fuel cap) from `ChartCtx`
   (`coldtraj_raw_of_chartCtx`).
-/
import ThermoBlowup.DynStmt6
import ThermoBlowup.ColdRawFamily

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Interval-aware chart velocities, residuals, and invariance lemmas -/

namespace ChartTraj

/-- Interval-aware phase velocity `c(s) = 2 a(β(s)) b(s) - h'_I(s)` using `derivWithin y.h I s`
(paper line 25303). Unlike `ChartTraj.cVel`, this has no junk boundary values when `I` is a
nondegenerate interval on which `y.h` is differentiable. -/
noncomputable def cVelOn (ν : ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) : ℝ :=
  2 * refA ν (y.β s) * (y.state s).b - derivWithin y.h I s

/-- Interval-aware effective drift `a_eff(s) = a(β(s)) + c_I(s)` (paper line 25303). -/
noncomputable def aEffOn (ν : ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) : ℝ :=
  refA ν (y.β s) + y.cVelOn ν I s

/-- Shorthand for `cVelOn` on a closed chart interval `[s₀, s₁]`. -/
noncomputable abbrev cVelWithin (ν : ℝ) (y : ChartTraj) (s₀ s₁ s : ℝ) : ℝ :=
  y.cVelOn ν (Icc s₀ s₁) s

/-- Shorthand for `aEffOn` on a closed chart interval `[s₀, s₁]`. -/
noncomputable abbrev aEffWithin (ν : ℝ) (y : ChartTraj) (s₀ s₁ s : ℝ) : ℝ :=
  y.aEffOn ν (Icc s₀ s₁) s

/-- Interval-aware cutoff residual `ℐ_cut` (`cutresv6:residual`, paper lines 24913–24930) using
`cVelOn ν I s` and `aEffOn ν I s`. -/
noncomputable def cutResUOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVelOn ν I s
  let aeff := y.aEffOn ν I s
  let Zu := ys.rawZu ν ρ F
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(ν * (lam ^ 2 * chi'' * Zu x + 2 * lam * chi' * deriv Zu x))) +
    c * x * lam * chi' * Zu x + (aeff - refA ν (y.β s)) * (1 - χ (lam * x)) * refFaU ν (y.β s) x -
    (1 - χ (lam * x)) * (ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) +
      2 * refMu ν (y.β s) * ys.b * refF0U ν (y.β s) x)

noncomputable def cutResVOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVelOn ν I s
  let aeff := y.aEffOn ν I s
  let Zv := ys.rawZv ν ρ T
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(lam ^ 2 * chi'' * Zv x + 2 * lam * chi' * deriv Zv x)) +
    c * x * lam * chi' * Zv x + (aeff - refA ν (y.β s)) * (1 - χ (lam * x)) * refFaV ν (y.β s) x -
    (1 - χ (lam * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x)

/-- Interval-aware `c`-free cutoff residual `ℐ^0_cut = ℐ_cut + c (1 - χ_s) F_a` (paper line 30280). -/
noncomputable def cutRes0UOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  y.cutResUOn ν ρ χ F I s x + y.cVelOn ν I s * (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x

noncomputable def cutRes0VOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  y.cutResVOn ν ρ χ T I s x + y.cVelOn ν I s * (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x

/-- Interval-aware full source `𝒢_U = (𝒢_{U,u}, 𝒢_{U,v})` (`fimiv7:Uequation`, paper line 25842). -/
noncomputable def sourceGU_uOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVelOn ν I s
  let hs := derivWithin y.h I s
  c * dilOp (ys.cutVu ν ρ χ F) x + nonlinExpU ν ρ χ F T ys x +
    ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
    refMu ν (y.β s) * ys.cutVu ν ρ χ F x +
    ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaU ν (y.β s) x +
    y.cutResUOn ν ρ χ F I s x

noncomputable def sourceGU_vOn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVelOn ν I s
  let hs := derivWithin y.h I s
  c * dilOp (ys.cutVv ν ρ χ T) x + nonlinExpV ν ρ χ F T ys x +
    ys.speedE ν ρ * (refF0V ν (y.β s) x - refSdotV ν (y.β s) x) +
    ys.eps ν ρ * ys.yh ν x +
    ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaV ν (y.β s) x +
    y.cutResVOn ν ρ χ T I s x

lemma derivWithin_eq_of_subset {f : ℝ → ℝ} {I J : Set ℝ} {s f' : ℝ}
    (hd : HasDerivWithinAt f f' J s) (hsub : I ⊆ J)
    (huI : UniqueDiffWithinAt ℝ I s) (huJ : UniqueDiffWithinAt ℝ J s) :
    derivWithin f I s = derivWithin f J s := by
  rw [(hd.mono hsub).derivWithin huI, hd.derivWithin huJ]

lemma cVelOn_eq_of_subset {ν : ℝ} {y : ChartTraj} {I J : Set ℝ} {s h' : ℝ}
    (hd : HasDerivWithinAt y.h h' J s) (hsub : I ⊆ J)
    (huI : UniqueDiffWithinAt ℝ I s) (huJ : UniqueDiffWithinAt ℝ J s) :
    y.cVelOn ν I s = y.cVelOn ν J s := by
  unfold cVelOn
  rw [derivWithin_eq_of_subset hd hsub huI huJ]

lemma cVelOn_eq_cVel_of_mem_nhds {ν : ℝ} {y : ChartTraj} {I : Set ℝ} {s : ℝ}
    (hI : I ∈ 𝓝 s) : y.cVelOn ν I s = y.cVel ν s := by
  unfold cVelOn cVel
  rw [derivWithin_of_mem_nhds hI]

lemma cVelWithin_eq_cVel {ν : ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.cVelWithin ν s₀ s₁ s = y.cVel ν s :=
  cVelOn_eq_cVel_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

lemma aEffWithin_eq_aEff {ν : ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.aEffWithin ν s₀ s₁ s = y.aEff ν s := by
  unfold aEffWithin aEffOn aEff
  rw [cVelOn_eq_cVel_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

lemma cutResUOn_eq_cutResU_of_mem_nhds {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {s x : ℝ} (hI : I ∈ 𝓝 s) :
    y.cutResUOn ν ρ χ F I s x = y.cutResU ν ρ χ F s x := by
  unfold cutResUOn cutResU aEffOn aEff
  rw [cVelOn_eq_cVel_of_mem_nhds hI]

lemma cutResVOn_eq_cutResV_of_mem_nhds {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {s x : ℝ} (hI : I ∈ 𝓝 s) :
    y.cutResVOn ν ρ χ T I s x = y.cutResV ν ρ χ T s x := by
  unfold cutResVOn cutResV aEffOn aEff
  rw [cVelOn_eq_cVel_of_mem_nhds hI]

lemma sourceGU_uOn_eq_of_mem_nhds {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {s x : ℝ} (hI : I ∈ 𝓝 s) :
    y.sourceGU_uOn ν ρ χ F T I s x = y.sourceGU_u ν ρ χ F T s x := by
  unfold sourceGU_uOn sourceGU_u
  rw [cVelOn_eq_cVel_of_mem_nhds hI, derivWithin_of_mem_nhds hI,
    cutResUOn_eq_cutResU_of_mem_nhds hI]

lemma sourceGU_vOn_eq_of_mem_nhds {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {s x : ℝ} (hI : I ∈ 𝓝 s) :
    y.sourceGU_vOn ν ρ χ F T I s x = y.sourceGU_v ν ρ χ F T s x := by
  unfold sourceGU_vOn sourceGU_v
  rw [cVelOn_eq_cVel_of_mem_nhds hI, derivWithin_of_mem_nhds hI,
    cutResVOn_eq_cutResV_of_mem_nhds hI]

/-- On `{t : ℝ | 0 ≤ t ∧ (t : EReal) < smax}`, `derivWithin` agrees with `derivWithin ... (Ici 0)`
at every point `s` of the set (since `{t | (t : EReal) < smax}` is open in `ℝ`). -/
lemma derivWithin_chartDom_eq_Ici {f : ℝ → ℝ} {smax : EReal} {s : ℝ}
    (_hs0 : 0 ≤ s) (hs : (s : EReal) < smax) :
    derivWithin f {t : ℝ | 0 ≤ t ∧ (t : EReal) < smax} s = derivWithin f (Ici 0) s := by
  have hopen : IsOpen {t : ℝ | (t : EReal) < smax} :=
    isOpen_Iio.preimage continuous_coe_real_ereal
  have hmem : {t : ℝ | (t : EReal) < smax} ∈ 𝓝 s := hopen.mem_nhds hs
  have heq : {t : ℝ | 0 ≤ t ∧ (t : EReal) < smax} = Ici (0 : ℝ) ∩ {t : ℝ | (t : EReal) < smax} := by
    ext t; simp [mem_Ici]
  rw [heq, derivWithin_inter hmem]

lemma cVelOn_chartDom_eq_Ici {ν : ℝ} {y : ChartTraj} {smax : EReal} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : (s : EReal) < smax) :
    y.cVelOn ν {t : ℝ | 0 ≤ t ∧ (t : EReal) < smax} s = y.cVelOn ν (Ici 0) s := by
  unfold cVelOn
  rw [derivWithin_chartDom_eq_Ici hs0 hs]

/-- Enhanced `IsChartTrajOn` requiring `ContDiffOn ℝ 1 y.h I` (so `h'` is continuous within `I`,
matching `rc9:chart` (e)). -/
def IsChartTrajOn' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (βch K₀ : ℝ) (τmax : EReal) (F T : ℝ → ℝ → ℝ)
    (s₀ : ℝ) (I : Set ℝ) (y : ChartTraj) : Prop :=
  y.IsChartTrajOn PF ρ χ βch K₀ τmax F T s₀ I ∧
  ContDiffOn ℝ 1 y.h I

lemma IsChartTrajOn'.toIsChartTrajOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {χ : ℝ → ℝ} {βch K₀ : ℝ} {τmax : EReal}
    {F T : ℝ → ℝ → ℝ} {s₀ : ℝ} {I : Set ℝ} {y : ChartTraj}
    (h : y.IsChartTrajOn' PF ρ χ βch K₀ τmax F T s₀ I) :
    y.IsChartTrajOn PF ρ χ βch K₀ τmax F T s₀ I := h.1

lemma IsChartTrajOn'.mono {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {χ : ℝ → ℝ} {βch βch' K₀ : ℝ} {τmax : EReal}
    {F T : ℝ → ℝ → ℝ} {s₀ s₀' : ℝ} {I I' : Set ℝ} {y : ChartTraj}
    (h : y.IsChartTrajOn' PF ρ χ βch K₀ τmax F T s₀ I)
    (hsub : I' ⊆ I) (hβ : βch' ≤ βch) :
    y.IsChartTrajOn' PF ρ χ βch' K₀ τmax F T s₀' I' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, hch⟩ := h
  refine ⟨⟨fun s hs => ?_, fun s hs => h2 s (hsub hs), h3.mono hsub, h4.mono hsub, h5.mono hsub,
    h6.mono hsub, h7.mono hsub, fun s hs => (h8 s (hsub hs)).mono hsub,
    fun s hs => (h9 s (hsub hs)).mono hsub,
    fun s hs => let ⟨h', hh'⟩ := h10 s (hsub hs); ⟨h', hh'.mono hsub⟩,
    fun s hs hβs => (h11 s (hsub hs) hβs).mono hsub,
    fun s hs => (h12 s (hsub hs)).mono hsub,
    fun s hs hβs => h13 s (hsub hs) hβs,
    fun s hs hβs => h14 s (hsub hs) hβs⟩, hch.mono hsub⟩
  have hm := h1 s (hsub hs)
  exact ⟨lt_of_le_of_lt hβ hm.1, hm.2⟩

end ChartTraj

/-! ### 2. Interval-aware standing hypotheses and tubes -/

/-- Interval-aware **(H1) Chart gauge** on `[s₀, S]` with ambient derivative domain `I`
(paper `coldtrajv5:gauge`, `fimiv7:standing`, lines 20968, 25353–25355). -/
def ChartGaugeH1On (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) (M₀ Ng : PosPoly)
    (y : ChartTraj) (I : Set ℝ) (s₀ S : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ S,
    let ys := y.state s
    let a := ys.a ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧
    0 ≤ ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ Ng.eval a * (y.β s) ^ (-pExp ρ) ∧
    |ys.b| + |y.h s| + |y.cVelOn ν I s| ≤ Ng.eval a * Δ

/-- Repaired **(H1) Chart gauge** on `[s₀, S]` using `cVelWithin` (`I = Icc s₀ S`). -/
abbrev ChartGaugeH1' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) (M₀ Ng : PosPoly)
    (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ S) s₀ S

/-- Interval-aware **(H3) Exact constraint gauge and scalar filter** on `[s₀, S]` with
derivative domain `I` (`fimiv7:standing`, paper lines 25361–25365). -/
def ExactGaugeH3On {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ S : ℝ) : Prop :=
  (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) ∧
  (∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s, (y.state s).gaugeG PF ρ χ F T hβ = 0) ∧
  (∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
    HasDerivWithinAt y.k ((y.state s).phik PF ρ χ F T hβ) I s) ∧
  (∀ hβ₀ : βmin ≤ y.β s₀,
    y.k s₀ = pinFnAt wPin ν (y.β s₀)
      ((y.state s₀).remRu PF ρ χ F T hβ₀) ((y.state s₀).remRv PF ρ χ F T hβ₀))

/-- Interval-aware **coarse tube (T1)–(T6)** on `[s₀, S]` using `derivWithin y.k I s`
(`fimiv7:tube`, paper lines 25370–25384). -/
def CoarseTubeOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (tp : CoarseTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ S : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    let DWu := dilOp Wu
    let DWv := dilOp Wv
    -- (T1)
    prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
      tp.CD.eval a ∧
    (∀ x ≥ 0, |DWu x| + |DWv x| ≤ tp.CD.eval a * P * Δ * (1 + x) ^ 4) ∧
    -- (T2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv ≤ tp.CZ.eval a * Δ ∧
    -- (T3)
    (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2) ∧
    -- (T4)
    |y.k s| ≤ tp.K.eval a * Δ ∧ |derivWithin y.k I s| ≤ tp.K1.eval a * Δ ∧
    -- (T5)
    |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤
      tp.Qstar.eval a * P * Δ ∧
    -- (T6)
    x2Norm a Ru Rv ≤ tp.Xstar.eval a * P * Δ

/-- Repaired **coarse tube (T1)–(T6)** on `[s₀, S]` (`I = Icc s₀ S`). -/
abbrev CoarseTube' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (tp : CoarseTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  CoarseTubeOn PF ρ C χ M₀ tp F T y (Icc s₀ S) s₀ S

/-- Interval-aware **sharpened tube `uc8:tube` + `(T9)`** on `[s₀, s₁]` using `derivWithin y.k I s`
(paper lines 27744–27754, 28005–28010). -/
def SharpTubeOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (sp : SharpTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s₁ : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let calS := ambientS P Δ
    let Δb := deltaFlat ρ P Δ
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    let DVu := dilOp (ys.cutVu ν ρ χ F)
    let DVv := dilOp (ys.cutVv ν ρ χ T)
    let DWu := dilOp Wu
    let DWv := dilOp Wv
    let xc := cutPoint (-C.K) P
    -- (T1)
    prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
      sp.CD.eval a ∧
    (∀ x ≥ 0, |DWu x| + |DWv x| ≤ sp.CD.eval a * P * Δ * (1 + x) ^ 4) ∧
    -- (T2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv ≤ sp.CZ.eval a * Δ ∧
    -- (T3)
    (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2) ∧
    -- (T3^+)
    (∀ x ≥ cutPoint C.Kin P,
      P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ sp.CP.eval a * P * Δ) ∧
    -- (T4)
    |y.k s| ≤ sp.K.eval a * Δ ∧ |derivWithin y.k I s| ≤ sp.K1.eval a * Δ ∧
    -- (T6) at scale `𝒮 = Δ + P Δ²`
    x2Norm a Ru Rv ≤ sp.Xstar.eval a * calS ∧
    -- (T7)
    |ys.modeQ PF ρ χ F T hβ .weak| ≤ sp.Ps.recip a * P * Δ ∧
    |ys.modeQ PF ρ χ F T hβ .amp| ≤ sp.Pamp.recip a * P * Δ ∧
    -- (T8)
    |ys.frameA PF ρ χ F T hβ .frame1| ≤ sp.eps1 * Δb ∧
    |ys.frameA PF ρ χ F T hβ .frame2| ≤ sp.eps2 * Δb ∧
    |ys.fastZf PF ρ χ F T hβ| ≤ sp.Pf.recip a * Δ / P ∧
    -- (T9)
    (∀ x ∈ Icc 0 xc,
      |DVu x| ≤ sp.CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
      |DVv x| ≤ sp.CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
    (∀ x ≥ xc, |DVu x| + |DVv x| ≤ sp.CG.eval a * P * Δ * (1 + x) ^ 4)

/-- Repaired **sharpened tube `uc8:tube` + `(T9)`** on `[s₀, s₁]` (`I = Icc s₀ s₁`). -/
abbrev SharpTube' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (sp : SharpTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop :=
  SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s₀ s₁

/-- Interval-aware **tube inputs (TI1)–(TI3)** for regional closure (`rc9:regional`). -/
def TubeInputsTIOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ Ng : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s₁ : ℝ) : Prop :=
  ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y I s₀ s₁ ∧
  ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    -- (TI2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ 2 * Δ ∧
    -- (TI3)
    ys.gaugeG PF ρ χ F T hβ = 0 ∧
    |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ

/-- Repaired **tube inputs (TI1)–(TI3)** on `[s₀, s₁]` (`I = Icc s₀ s₁`). -/
abbrev TubeInputsTI' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ Ng : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop :=
  TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s₁) s₀ s₁

/-- Interval-aware normalized tube functional `φ(s)` encoding `(P1)–(P4)` without junk endpoint
derivatives (paper lines 30488–30493). -/
noncomputable def shootingPhiOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s) : ℝ :=
  let ys := y.state s
  let a := ys.a ν
  let P := ys.P ν
  let Δ := deltaScale sc.M0 ρ a (y.β s)
  let calS := ambientS P Δ
  let Wu := ys.filtWu PF ρ χ F T hβ
  let Wv := ys.filtWv PF ρ χ F T hβ
  let Ru := ys.remRu PF ρ χ F T hβ
  let Rv := ys.remRv PF ρ χ F T hβ
  max (|y.cVelOn ν I s| / (sc.Nc.eval a * Δ))
    (max (y0FnNorm a P sc.cuts.M (profEvalE ν (y.β s)) Wu Wv / Δ)
      (max (|y.k s| / Δ)
        (max (|derivWithin y.k I s| / Δ)
          (max (x2Norm a Ru Rv / (sc.Xstar.eval a * calS))
            (sc.Ps.eval a * |ys.modeQ PF ρ χ F T hβ .weak| / (P * Δ))))))

lemma shootingPhiOn_le_one_iff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {sc : ShootingConstants} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {s : ℝ} (hβ : βmin ≤ y.β s)
    (ha : 0 ≤ (y.state s).a ν) (hP : 0 < (y.state s).P ν)
    (hΔ : 0 < deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s)) :
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale sc.M0 ρ a (y.β s)
    let calS := ambientS P Δ
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    shootingPhiOn PF ρ χ sc F T y I s hβ ≤ 1 ↔
      |y.cVelOn ν I s| ≤ sc.Nc.eval a * Δ ∧
      y0FnNorm a P sc.cuts.M (profEvalE ν (y.β s)) Wu Wv ≤ Δ ∧
      |y.k s| ≤ Δ ∧ |derivWithin y.k I s| ≤ Δ ∧
      x2Norm a Ru Rv ≤ sc.Xstar.eval a * calS ∧
      |ys.modeQ PF ρ χ F T hβ .weak| ≤ sc.Ps.recip a * P * Δ := by
  unfold shootingPhiOn
  dsimp only
  set ys := y.state s
  set a := ys.a ν
  set P := ys.P ν
  set Δ := deltaScale sc.M0 ρ a (y.β s)
  set calS := ambientS P Δ
  have hNc : 0 < sc.Nc.eval a * Δ := mul_pos (sc.Nc.eval_pos ha) hΔ
  have hS : 0 < calS := by unfold calS ambientS; positivity
  have hX : 0 < sc.Xstar.eval a * calS := mul_pos (sc.Xstar.eval_pos ha) hS
  have hPΔ : 0 < P * Δ := mul_pos hP hΔ
  have hPs : 0 < sc.Ps.eval a := sc.Ps.eval_pos ha
  simp only [max_le_iff, div_le_one hNc, div_le_one hΔ, div_le_one hX, div_le_one hPΔ]
  have hq : sc.Ps.eval a * |ys.modeQ PF ρ χ F T hβ .weak| ≤ P * Δ ↔
      |ys.modeQ PF ρ χ F T hβ .weak| ≤ sc.Ps.recip a * P * Δ := by
    unfold PosPoly.recip
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hPs]
  rw [hq]

/-- Interval-aware **tube conditions (P1)–(P5)** at time `s` (paper lines 30488–30493). -/
def TubeP1_P5On {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s) : Prop :=
  shootingY PF ρ χ sc F T (y.state s) hβ ∈ cube 4 ∧
  shootingPhiOn PF ρ χ sc F T y I s hβ ≤ 1

/-! ### 3. The standing dynamic context `ChartCtx` -/

/-- **Standing dynamic context `ChartCtx`** on a nondegenerate chart interval `[s₀, s₁]`
(`s₀ < s₁`). Packages the physical classical solution `(F, T)` (even and nonnegative on
`[0, τmax) × ℝ`) together with its chart trajectory `y = (β, K, h, k, τ)` solving the parameter
equations `β_s = β e`, `K_s = -A μ K`, `τ_s = λ²` within `[s₀, s₁]` and `h ∈ C¹([s₀, s₁])`,
with `0 ≤ τ(s) < τmax`, `1 < β(s)`, `0 < K(s)`, and `𝒲̇(β(s)) < p B(s)`. -/
structure ChartCtx (ν : ℝ) (ρ : ℕ) (F₀ T₀ : ℝ → ℝ) (τmax : ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  s₀_lt_s₁ : s₀ < s₁
  sol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T
  even_F : ∀ τ ∈ Ico 0 τmax, ∀ X, F τ (-X) = F τ X
  even_T : ∀ τ ∈ Ico 0 τmax, ∀ X, T τ (-X) = T τ X
  nonneg_F : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X
  nonneg_T : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ T τ X
  τ_mem : ∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax
  β_gt_one : ∀ s ∈ Icc s₀ s₁, 1 < y.β s
  K_pos : ∀ s ∈ Icc s₀ s₁, 0 < y.K s
  denom_pos : ∀ s ∈ Icc s₀ s₁, calWdot (y.β s) < pExp ρ * (y.state s).B ρ
  deriv_β : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt y.β ((y.state s).phiBeta ν ρ) (Icc s₀ s₁) s
  deriv_K : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt y.K ((y.state s).phiK ν) (Icc s₀ s₁) s
  deriv_τ : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt y.τ ((y.state s).phiTau ρ) (Icc s₀ s₁) s
  contDiff_h : ContDiffOn ℝ 1 y.h (Icc s₀ s₁)

namespace ChartCtx

variable {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
  {y : ChartTraj} {s₀ s₁ : ℝ}

lemma uniqueDiffOn (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    UniqueDiffOn ℝ (Icc s₀ s₁) :=
  uniqueDiffOn_Icc h.s₀_lt_s₁

lemma cont_β (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) : ContinuousOn y.β (Icc s₀ s₁) :=
  fun s hs => (h.deriv_β s hs).continuousWithinAt

lemma cont_K (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) : ContinuousOn y.K (Icc s₀ s₁) :=
  fun s hs => (h.deriv_K s hs).continuousWithinAt

lemma cont_τ (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) : ContinuousOn y.τ (Icc s₀ s₁) :=
  fun s hs => (h.deriv_τ s hs).continuousWithinAt

lemma cont_h (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) : ContinuousOn y.h (Icc s₀ s₁) :=
  h.contDiff_h.continuousOn

lemma hasDerivWithinAt_h (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    HasDerivWithinAt y.h (derivWithin y.h (Icc s₀ s₁) s) (Icc s₀ s₁) s :=
  (h.contDiff_h.differentiableOn one_ne_zero s hs).hasDerivWithinAt

lemma continuousOn_hDeriv (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁) :=
  (contDiffOn_one_iff_derivWithin h.uniqueDiffOn).mp h.contDiff_h |>.2

/-- **Restriction of `ChartCtx` to any nondegenerate subinterval `[a, b] ⊆ [s₀, s₁]`.** -/
theorem mono (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {a b : ℝ}
    (ha : s₀ ≤ a) (hab : a < b) (hb : b ≤ s₁) :
    ChartCtx ν ρ F₀ T₀ τmax F T y a b := by
  have hsub : Icc a b ⊆ Icc s₀ s₁ := Icc_subset_Icc ha hb
  exact
    { s₀_lt_s₁ := hab
      sol := h.sol
      even_F := h.even_F
      even_T := h.even_T
      nonneg_F := h.nonneg_F
      nonneg_T := h.nonneg_T
      τ_mem := fun s hs => h.τ_mem s (hsub hs)
      β_gt_one := fun s hs => h.β_gt_one s (hsub hs)
      K_pos := fun s hs => h.K_pos s (hsub hs)
      denom_pos := fun s hs => h.denom_pos s (hsub hs)
      deriv_β := fun s hs => (h.deriv_β s (hsub hs)).mono hsub
      deriv_K := fun s hs => (h.deriv_K s (hsub hs)).mono hsub
      deriv_τ := fun s hs => (h.deriv_τ s (hsub hs)).mono hsub
      contDiff_h := h.contDiff_h.mono hsub }

/-- `cVelWithin` is invariant under restriction to any nondegenerate subinterval `[a, b] ⊆ [s₀, s₁]`. -/
lemma cVelWithin_eq_of_subset (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {a b s : ℝ}
    (ha : s₀ ≤ a) (hab : a < b) (hb : b ≤ s₁) (hs : s ∈ Icc a b) :
    y.cVelWithin ν a b s = y.cVelWithin ν s₀ s₁ s := by
  have hsub : Icc a b ⊆ Icc s₀ s₁ := Icc_subset_Icc ha hb
  exact ChartTraj.cVelOn_eq_of_subset (h.hasDerivWithinAt_h (hsub hs)) hsub
    (uniqueDiffOn_Icc hab s hs) (h.uniqueDiffOn s (hsub hs))

/-- Along `ChartCtx`, `τ` is strictly increasing on `[s₀, s₁]`, so `0 < τ(s) < τmax` on `(s₀, s₁]`. -/
lemma strictMonoOn_τ (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    StrictMonoOn y.τ (Icc s₀ s₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁) h.cont_τ ?_
  intro s hs
  rw [interior_Icc] at hs
  have hmem : Icc s₀ s₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hd : HasDerivAt y.τ ((y.state s).phiTau ρ) s :=
    (h.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt hmem
  rw [hd.deriv]
  unfold ChartState.phiTau ChartState.lam
  exact sq_pos_of_pos (Real.exp_pos _)

lemma τ_mem_Ioo_of_Ioc (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioc s₀ s₁) :
    y.τ s ∈ Ioo 0 τmax := by
  have hs_cc : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
  have hlt : y.τ s₀ < y.τ s :=
    h.strictMonoOn_τ ⟨le_rfl, h.s₀_lt_s₁.le⟩ hs_cc hs.1
  exact ⟨lt_of_le_of_lt (h.τ_mem s₀ ⟨le_rfl, h.s₀_lt_s₁.le⟩).1 hlt, (h.τ_mem s hs_cc).2⟩

lemma τ_mem_Ioo (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.τ s ∈ Ioo 0 τmax :=
  h.τ_mem_Ioo_of_Ioc ⟨hs.1, hs.2.le⟩

/-- **Constructing `ChartCtx` from `ChartTraj.IsChartTrajOn`** on `Icc s₀ s₁`, together with the
physical solution properties, `C¹` continuity of `h'`, and chart domain positivity. -/
theorem of_isChartTrajOn {wPin : ℝ → ℝ} {βmin βch K₀ : ℝ} {τmaxE : EReal}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {s₀' : ℝ}
    (hs : s₀ < s₁)
    (htraj : y.IsChartTrajOn PF ρ χ βch K₀ τmaxE F T s₀' (Icc s₀ s₁))
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    (hevenF : ∀ τ ∈ Ico 0 τmax, ∀ X, F τ (-X) = F τ X)
    (hevenT : ∀ τ ∈ Ico 0 τmax, ∀ X, T τ (-X) = T τ X)
    (hnonnegF : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X)
    (hnonnegT : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ T τ X)
    (hτlt : ∀ s ∈ Icc s₀ s₁, y.τ s < τmax)
    (hβch : 1 ≤ βch) (hK₀ : 0 < K₀)
    (hdenom : ∀ s ∈ Icc s₀ s₁, calWdot (y.β s) < pExp ρ * (y.state s).B ρ)
    (hcont_h' : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁)) :
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ := by
  obtain ⟨hdom, _, _, _, _, _, _, hβ, hK, hh, _, hτ, _, _⟩ := htraj
  have hu : UniqueDiffOn ℝ (Icc s₀ s₁) := uniqueDiffOn_Icc hs
  have hdiff_h : DifferentiableOn ℝ y.h (Icc s₀ s₁) := fun s hs' => by
    obtain ⟨h', hh'⟩ := hh s hs'
    exact hh'.differentiableWithinAt
  exact
    { s₀_lt_s₁ := hs
      sol := hsol
      even_F := hevenF
      even_T := hevenT
      nonneg_F := hnonnegF
      nonneg_T := hnonnegT
      τ_mem := fun s hs' => ⟨(hdom s hs').2.2.2.2.2.1, hτlt s hs'⟩
      β_gt_one := fun s hs' => lt_of_le_of_lt hβch (hdom s hs').1
      K_pos := fun s hs' => lt_trans (by positivity) (hdom s hs').2.1
      denom_pos := hdenom
      deriv_β := hβ
      deriv_K := hK
      deriv_τ := hτ
      contDiff_h := (contDiffOn_one_iff_derivWithin hu).mpr ⟨hdiff_h, hcont_h'⟩ }

/-- **Constructing `ChartCtx` from `ChartTraj.IsChartTrajOn'`** on `Icc s₀ s₁` (where
`ContDiffOn ℝ 1 y.h (Icc s₀ s₁)` is already built into `IsChartTrajOn'`). -/
theorem of_isChartTrajOn' {wPin : ℝ → ℝ} {βmin βch K₀ : ℝ} {τmaxE : EReal}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {s₀' : ℝ}
    (hs : s₀ < s₁)
    (htraj : y.IsChartTrajOn' PF ρ χ βch K₀ τmaxE F T s₀' (Icc s₀ s₁))
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    (hevenF : ∀ τ ∈ Ico 0 τmax, ∀ X, F τ (-X) = F τ X)
    (hevenT : ∀ τ ∈ Ico 0 τmax, ∀ X, T τ (-X) = T τ X)
    (hnonnegF : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X)
    (hnonnegT : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ T τ X)
    (hτlt : ∀ s ∈ Icc s₀ s₁, y.τ s < τmax)
    (hβch : 1 ≤ βch) (hK₀ : 0 < K₀)
    (hdenom : ∀ s ∈ Icc s₀ s₁, calWdot (y.β s) < pExp ρ * (y.state s).B ρ) :
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ := by
  obtain ⟨⟨hdom, _, _, _, _, _, _, hβ, hK, _, _, hτ, _, _⟩, hch⟩ := htraj
  exact
    { s₀_lt_s₁ := hs
      sol := hsol
      even_F := hevenF
      even_T := hevenT
      nonneg_F := hnonnegF
      nonneg_T := hnonnegT
      τ_mem := fun s hs' => ⟨(hdom s hs').2.2.2.2.2.1, hτlt s hs'⟩
      β_gt_one := fun s hs' => lt_of_le_of_lt hβch (hdom s hs').1
      K_pos := fun s hs' => lt_trans (by positivity) (hdom s hs').2.1
      denom_pos := hdenom
      deriv_β := hβ
      deriv_K := hK
      deriv_τ := hτ
      contDiff_h := hch }

/-- Convenience lemma: if `y.τ` is continuous on `Icc s₀ s₁` (`s₀ ≤ s₁`) and `(y.τ s : EReal) < τmaxE`
for all `s ∈ Icc s₀ s₁`, then there exists a finite `τ' : ℝ` with `0 < τ'`, `(τ' : EReal) < τmaxE`,
and `y.τ s < τ'` for all `s ∈ Icc s₀ s₁`. -/
lemma exists_finite_tau_bound {τmaxE : EReal} (hs : s₀ ≤ s₁) (hcont : ContinuousOn y.τ (Icc s₀ s₁))
    (hτ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s) (hτlt : ∀ s ∈ Icc s₀ s₁, (y.τ s : EReal) < τmaxE) :
    ∃ τ' : ℝ, 0 < τ' ∧ (τ' : EReal) < τmaxE ∧ ∀ s ∈ Icc s₀ s₁, y.τ s < τ' := by
  obtain ⟨sm, hsm_mem, hsm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hcont
  have hsm_lt : (y.τ sm : EReal) < τmaxE := hτlt sm hsm_mem
  have hsm_nn : 0 ≤ y.τ sm := hτ0 sm hsm_mem
  cases hE : τmaxE with
  | bot =>
    rw [hE] at hsm_lt
    exact absurd hsm_lt not_lt_bot
  | top =>
    refine ⟨y.τ sm + 1, by linarith, EReal.coe_lt_top _, fun s hs' => ?_⟩
    have hle : y.τ s ≤ y.τ sm := hsm_max hs'
    linarith
  | coe r =>
    rw [hE, EReal.coe_lt_coe_iff] at hsm_lt
    refine ⟨(y.τ sm + r) / 2, by linarith, ?_, fun s hs' => ?_⟩
    · rw [EReal.coe_lt_coe_iff]; linarith
    · have hle : y.τ s ≤ y.τ sm := hsm_max hs'
      linarith

/-! ### 4. Chart scalar identities and derivatives from `ChartCtx` -/

lemma q_pos (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    0 < (y.state s).q :=
  div_pos (lt_trans zero_lt_one (h.β_gt_one s hs)) (h.K_pos s hs)

lemma Theta_pos (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    0 < (y.state s).Theta ρ := by
  unfold ChartState.Theta
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hβ0 : 0 < y.β s := lt_trans zero_lt_one (h.β_gt_one s hs)
  have hK0 : 0 < y.K s := h.K_pos s hs
  exact Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 hK0)) _

lemma q_eq_rho_Theta_rpow (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (y.state s).q = (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) := by
  unfold ChartState.q ChartState.Theta
  simp only [ChartTraj.state]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : (ρ : ℝ) - 1 ≠ 0 := by linarith
  have hbase : 0 ≤ y.β s / ((ρ : ℝ) * y.K s) :=
    div_nonneg (lt_trans zero_lt_one (h.β_gt_one s hs)).le (mul_pos hρ0 (h.K_pos s hs)).le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hρ1, Real.rpow_one]
  field_simp

lemma B_eq_Theta_rpow (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (y.state s).B ρ = (y.state s).Theta ρ ^ (ρ : ℝ) := by
  unfold ChartState.B chartB ChartState.Theta pExp
  simp only [ChartTraj.state]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hbase : 0 ≤ y.β s / ((ρ : ℝ) * y.K s) :=
    div_nonneg (lt_trans zero_lt_one (h.β_gt_one s hs)).le (mul_pos hρ0 (h.K_pos s hs)).le
  rw [← Real.rpow_mul hbase, one_div_mul_eq_div]

lemma lam_sq_eq (y : ChartState) (ρ : ℕ) :
    y.lam ρ ^ 2 = Real.exp (calW y.β - y.B ρ + 2 * y.h) := by
  unfold ChartState.lam ChartState.B
  rw [sq, ← Real.exp_add]
  congr 1
  ring

lemma A_eq_one_add_two_b (y : ChartState) : y.A = 1 + 2 * y.b := by
  unfold ChartState.A ChartState.b; ring

lemma hasDerivAt_β (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.β ((y.state s).speedE ν ρ * y.β s) s := by
  have hd := (h.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [ChartState.phiBeta, ChartTraj.state, mul_comm] using hd

lemma hasDerivAt_K (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.K (-((y.state s).A * (y.state s).mu ν * y.K s)) s :=
  (h.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

lemma hasDerivAt_τ (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.τ ((y.state s).lam ρ ^ 2) s :=
  (h.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

lemma hasDerivAt_h (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.h (derivWithin y.h (Icc s₀ s₁) s) s :=
  (h.hasDerivWithinAt_h (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Along `ChartCtx`, `q_s = ε q` at every interior point `s ∈ (s₀, s₁)`. -/
lemma hasDerivAt_q (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).q) ((y.state s).eps ν ρ * (y.state s).q) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hK0 : y.K s ≠ 0 := (h.K_pos s hs_cc).ne'
  have hd := (h.hasDerivAt_β hs).div (h.hasDerivAt_K hs) hK0
  refine hd.congr_deriv ?_
  unfold ChartState.eps ChartState.q
  simp only [ChartTraj.state]
  field_simp
  ring

/-- Along `ChartCtx`, `Θ_s = (ε / (ρ - 1)) Θ` at every interior point `s ∈ (s₀, s₁)`. -/
lemma hasDerivAt_Theta (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).Theta ρ)
      ((y.state s).eps ν ρ / ((ρ : ℝ) - 1) * (y.state s).Theta ρ) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hq0 : 0 < (y.state s).q := h.q_pos hs_cc
  have hbase : 0 < (y.state s).q / (ρ : ℝ) := div_pos hq0 hρ0
  have hdq : HasDerivAt (fun σ => (y.state σ).q / (ρ : ℝ))
      ((y.state s).eps ν ρ * (y.state s).q / (ρ : ℝ)) s :=
    (h.hasDerivAt_q hs).div_const (ρ : ℝ)
  have hdr := hdq.rpow_const (p := 1 / ((ρ : ℝ) - 1)) (Or.inl hbase.ne')
  have hfun : (fun σ => (y.state σ).Theta ρ) = fun σ => ((y.state σ).q / (ρ : ℝ)) ^ (1 / ((ρ : ℝ) - 1)) := by
    funext σ
    unfold ChartState.Theta ChartState.q
    simp only [ChartTraj.state]
    rw [div_div, mul_comm (y.K σ)]
  rw [hfun]
  refine hdr.congr_deriv ?_
  have hrpow : ((y.state s).q / (ρ : ℝ)) ^ (1 / ((ρ : ℝ) - 1) - 1) * ((y.state s).q / (ρ : ℝ)) =
      ((y.state s).q / (ρ : ℝ)) ^ (1 / ((ρ : ℝ) - 1)) := by
    rw [Real.rpow_sub_one hbase.ne']
    field_simp
  have hTh : (y.state s).Theta ρ = ((y.state s).q / (ρ : ℝ)) ^ (1 / ((ρ : ℝ) - 1)) := by
    simpa only using congrFun hfun s
  rw [hTh, ← hrpow]
  ring

/-- Along `ChartCtx`, `B_s = p ε B` at every interior point `s ∈ (s₀, s₁)`. -/
lemma hasDerivAt_B (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).B ρ)
      (pExp ρ * (y.state s).eps ν ρ * (y.state s).B ρ) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hbase : 0 < (y.state s).q / (ρ : ℝ) := div_pos (h.q_pos hs_cc) hρ0
  have hdq : HasDerivAt (fun σ => (y.state σ).q / (ρ : ℝ))
      ((y.state s).eps ν ρ * (y.state s).q / (ρ : ℝ)) s :=
    (h.hasDerivAt_q hs).div_const (ρ : ℝ)
  have hdr := hdq.rpow_const (p := pExp ρ) (Or.inl hbase.ne')
  have hfun : (fun σ => (y.state σ).B ρ) = fun σ => ((y.state σ).q / (ρ : ℝ)) ^ pExp ρ := by
    funext σ
    unfold ChartState.B chartB ChartState.q
    simp only [ChartTraj.state]
    rw [div_div, mul_comm (y.K σ)]
  rw [hfun]
  refine hdr.congr_deriv ?_
  have hq0 : (y.state s).q ≠ 0 := (h.q_pos hs_cc).ne'
  have hrpow : ((y.state s).q / (ρ : ℝ)) ^ (pExp ρ - 1) * ((y.state s).q / (ρ : ℝ)) =
      ((y.state s).q / (ρ : ℝ)) ^ pExp ρ := by
    rw [Real.rpow_sub_one hbase.ne']
    field_simp [hq0]
  have hB : (y.state s).B ρ = ((y.state s).q / (ρ : ℝ)) ^ pExp ρ := by
    simpa only using congrFun hfun s
  rw [hB, ← hrpow]
  ring

/-- Along `ChartCtx`, `(𝒲 ∘ β)_s = 𝒲̇(β) e` at every interior point `s ∈ (s₀, s₁)`. -/
lemma hasDerivAt_calW (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => calW (y.β σ)) (calWdot (y.β s) * (y.state s).speedE ν ρ) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hβ1 : 1 < y.β s := h.β_gt_one s hs_cc
  have hβ0 : y.β s ≠ 0 := by linarith
  have hd := ThermoBlowup.hasDerivAt_calW (h.hasDerivAt_β hs) hβ1
  refine hd.congr_deriv ?_
  field_simp

/-- Exact chart identity `B_s - 𝒲_s = 2 a A` derived from `ChartCtx` on `(s₀, s₁)`. -/
lemma hasDerivAt_B_sub_calW (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).B ρ - calW (y.β σ))
      (2 * (y.state s).a ν * (y.state s).A) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hd := (h.hasDerivAt_B hρ hs).sub (h.hasDerivAt_calW hs)
  refine hd.congr_deriv ?_
  have hden : pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 :=
    sub_ne_zero.mpr (h.denom_pos s hs_cc).ne'
  unfold ChartState.eps ChartState.speedE chartSpeed
  simp only [ChartTraj.state] at hden ⊢
  field_simp [hden]
  ring

/-- Exact scale rate `λ_s = -a_eff λ` derived from `ChartCtx` on `(s₀, s₁)`. -/
lemma hasDerivAt_lam (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).lam ρ)
      (-(y.aEffWithin ν s₀ s₁ s * (y.state s).lam ρ)) s := by
  have hexp : HasDerivAt (fun σ => (calW (y.β σ) - (y.state σ).B ρ) / 2 + y.h σ)
      ((-(2 * (y.state s).a ν * (y.state s).A)) / 2 + derivWithin y.h (Icc s₀ s₁) s) s := by
    have hsub := ((h.hasDerivAt_B_sub_calW hρ hs).neg).div_const 2
    have hadd := hsub.add (h.hasDerivAt_h hs)
    have hfun : (fun σ => (calW (y.β σ) - (y.state σ).B ρ) / 2 + y.h σ) =
        fun σ => (-(fun σ => (y.state σ).B ρ - calW (y.β σ)) σ) / 2 + y.h σ := by
      funext σ; ring
    rw [hfun]
    exact hadd
  have hd := hexp.exp
  have hlam : (fun σ => (y.state σ).lam ρ) =
      fun σ => Real.exp ((calW (y.β σ) - (y.state σ).B ρ) / 2 + y.h σ) := by
    funext σ; rfl
  rw [hlam]
  refine hd.congr_deriv ?_
  have hlam_s : Real.exp ((calW (y.β s) - (y.state s).B ρ) / 2 + y.h s) = (y.state s).lam ρ := rfl
  rw [hlam_s]
  unfold ChartTraj.aEffWithin ChartTraj.aEffOn ChartTraj.cVelOn ChartState.a ChartState.A ChartState.b
  simp only [ChartTraj.state]
  ring

end ChartCtx

/-! ### 5. The test: Lemma `coldtrajv5:raw` from `ChartCtx` -/

/-- Auxiliary: `expPow ρ` agrees with `fun t => Real.exp (t ^ (ρ : ℝ))`. -/
lemma expPow_eq_rpow (ρ : ℕ) : expPow ρ = fun t : ℝ => Real.exp (t ^ (ρ : ℝ)) := by
  funext t
  unfold expPow
  rw [Real.rpow_natCast]

/-- Auxiliary: `rawExp (ρ : ℝ) B yh v` agrees with `Real.exp (v + lawQB ρ B (yh + v))`. -/
lemma rawExp_eq_lawQB (ρ : ℕ) (B yh v : ℝ) :
    rawExp (ρ : ℝ) B yh v = Real.exp (v + lawQB ρ B (yh + v)) := by
  unfold rawExp lawQB
  rw [Real.rpow_natCast]

/-- **Lemma `coldtrajv5:raw` from `ChartCtx` (paper line 20983).**
On any chart context `ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁` with `ν ∈ [1/2, 1]` and `ρ ≥ 2`,
at every interior time `s ∈ (s₀, s₁)` with `β(s) ≥ β₁` and every rescaled point `x ∈ ℝ`, the
raw fields `fullFuel = f + u`, `rawZu = u`, and `rawZv = v` satisfy the exact PDEs
`(coldtrajv5:fullfuel)`, `(coldtrajv5:u)`, `(coldtrajv5:v)` and the fuel cap bound. -/
theorem coldtraj_raw_of_chartCtx :
    ∃ β₁ > 1, ∀ {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ},
      ν ∈ Icc (1 / 2 : ℝ) 1 → 2 ≤ ρ →
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → ∀ x : ℝ,
        let ys := y.state s
        let μ := ys.mu ν
        let e := ys.speedE ν ρ
        let b := ys.b
        let c := y.cVelWithin ν s₀ s₁ s
        let aeff := y.aEffWithin ν s₀ s₁ s
        let ε := ys.eps ν ρ
        let f := fun σ z => profF ν (y.β σ) z
        let u := fun σ z => (y.state σ).rawZu ν ρ F z
        let v := fun σ z => (y.state σ).rawZv ν ρ T z
        let Φ := fun σ z => (y.state σ).fullFuel ν ρ F z
        let E := profEvalE ν (y.β s) x
        let yh := ys.yh ν x
        let ℜ := rawReactRem ν ρ F T ys x
        -- (1) Exact full-fuel equation `(coldtrajv5:fullfuel)`
        (HasDerivAt (Φ s) (deriv (Φ s) x) x ∧
         HasDerivAt (deriv (Φ s)) (deriv (deriv (Φ s)) x) x ∧
         HasDerivAt (fun σ => Φ σ x)
           (ν * deriv (deriv (Φ s)) x - aeff * x * deriv (Φ s) x +
             (ε - E * Real.exp (v s x + lawQB ρ (ys.B ρ) (yh + v s x))) * Φ s x) s) ∧
        -- (2) Exact raw `u`-equation `(coldtrajv5:u)`
        (HasDerivAt (u s) (deriv (u s) x) x ∧
         HasDerivAt (deriv (u s)) (deriv (deriv (u s)) x) x ∧
         HasDerivAt (fun σ => u σ x)
           (ν * deriv (deriv (u s)) x - aeff * x * deriv (u s) x + ε * u s x +
             e * (f s x - refSdotU ν (y.β s) x) + 2 * μ * b * f s x +
             c * refFaU ν (y.β s) x - ℜ) s) ∧
        -- (3) Exact raw `v`-equation `(coldtrajv5:v)`
        (HasDerivAt (v s) (deriv (v s) x) x ∧
         HasDerivAt (deriv (v s)) (deriv (deriv (v s)) x) x ∧
         HasDerivAt (fun σ => v σ x)
           (deriv (deriv (v s)) x - aeff * x * deriv (v s) x + ε * v s x +
             c * refFaV ν (y.β s) x + ε * yh - e * refSdotV ν (y.β s) x +
             ν⁻¹ * ℜ) s) ∧
        -- (4) Physical fuel cap
        (∀ {Km Fstar : ℝ}, 0 < Km → Km ≤ y.K s → F (y.τ s) (ys.lam ρ * x) ≤ Fstar →
          0 ≤ Φ s x ∧ Φ s x ≤ Fstar / (ν⁻¹ * Km) * y.β s) := by
  obtain ⟨β₁, hβ₁_pos, hraw⟩ := coldtraj_raw_family canonColdFamily
  refine ⟨max β₁ 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro ν ρ F₀ T₀ τmax F T y s₀ s₁ hν hρ hctx s hs hβ_ge x
  have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hβ₁_le : β₁ ≤ y.β s := le_trans (le_max_left _ _) hβ_ge
  have hν_pos : 0 < ν := by linarith [hν.1]
  have hνL : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν_pos.ne'
  have hρ_pos : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hsol_rpow : IsClassicalSolution ν (fun t => Real.exp (t ^ (ρ : ℝ))) F₀ T₀ τmax F T := by
    rw [← expPow_eq_rpow]
    exact hctx.sol
  -- Clamp the chart trajectory outside `[s₀, s₁]` to its value at `s`, so the algebraic chart
  -- identities hold globally in `σ : ℝ` while all functions agree identically on `Ioo s₀ s₁ ∈ 𝓝 s`.
  let yc : ℝ → ChartState := fun σ => if σ ∈ Icc s₀ s₁ then y.state σ else y.state s
  have hyc_eq : yc =ᶠ[𝓝 s] y.state := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
    exact ite_eq_left_iff.mpr fun h => absurd hσ h
  have hyc_s : yc s = y.state s := ite_eq_left_iff.mpr fun h => absurd hs_cc h
  have hyc_mem : ∀ σ : ℝ, ∃ t ∈ Icc s₀ s₁, yc σ = y.state t := fun σ => by
    by_cases hσ : σ ∈ Icc s₀ s₁
    · exact ⟨σ, hσ, ite_eq_left_iff.mpr fun h => absurd hσ h⟩
    · exact ⟨s, hs_cc, ite_eq_right_iff.mpr fun h => absurd h hσ⟩
  let βc : ℝ → ℝ := fun σ => (yc σ).β
  let τc : ℝ → ℝ := fun σ => (yc σ).τ
  let lamc : ℝ → ℝ := fun σ => (yc σ).lam ρ
  let qc : ℝ → ℝ := fun σ => (yc σ).q
  let Θc : ℝ → ℝ := fun σ => (yc σ).Theta ρ
  let Wc : ℝ → ℝ := fun σ => calW (βc σ)
  let hc : ℝ → ℝ := fun σ => (yc σ).h
  let uc : ℝ → ℝ → ℝ := fun σ z => qc σ / ν⁻¹ * F (τc σ) (lamc σ * z) - refF canonK canonK' ν (βc σ) z
  let vc : ℝ → ℝ → ℝ := fun σ z =>
    qc σ * (T (τc σ) (lamc σ * z) - Θc σ) - refW canonK canonK' ν (βc σ) z + Wc σ + 2 * hc σ
  have hΘ0 : ∀ σ, 0 < Θc σ := fun σ => by
    obtain ⟨t, ht, hEq⟩ := hyc_mem σ
    show 0 < (yc σ).Theta ρ
    rw [hEq]
    exact hctx.Theta_pos hρ ht
  have hqdef : ∀ σ, qc σ = (ρ : ℝ) * Θc σ ^ ((ρ : ℝ) - 1) := fun σ => by
    obtain ⟨t, ht, hEq⟩ := hyc_mem σ
    show (yc σ).q = (ρ : ℝ) * (yc σ).Theta ρ ^ ((ρ : ℝ) - 1)
    rw [hEq]
    exact hctx.q_eq_rho_Theta_rpow hρ ht
  have hchart : ∀ σ, lamc σ ^ 2 = Real.exp (Wc σ - Θc σ ^ (ρ : ℝ) + 2 * hc σ) := fun σ => by
    obtain ⟨t, ht, hEq⟩ := hyc_mem σ
    show (yc σ).lam ρ ^ 2 = Real.exp (calW (yc σ).β - (yc σ).Theta ρ ^ (ρ : ℝ) + 2 * (yc σ).h)
    rw [hEq, ← hctx.B_eq_Theta_rpow hρ ht]
    exact ChartCtx.lam_sq_eq (y.state t) ρ
  have hlam0 : 0 < lamc s := by
    show 0 < (yc s).lam ρ; rw [hyc_s]; exact Real.exp_pos _
  have hβc_s : βc s = y.β s := by simp [βc, hyc_s, ChartTraj.state]
  have hτc_s : τc s = y.τ s := by simp [τc, hyc_s, ChartTraj.state]
  have hlamc_s : lamc s = (y.state s).lam ρ := by simp [lamc, hyc_s]
  have hqc_s : qc s = (y.state s).q := by simp [qc, hyc_s]
  have hΘc_s : Θc s = (y.state s).Theta ρ := by simp [Θc, hyc_s]
  have hWc_s : Wc s = calW (y.β s) := by simp [Wc, hβc_s]
  have hhc_s : hc s = y.h s := by simp [hc, hyc_s, ChartTraj.state]
  have hdβ : HasDerivAt βc ((y.state s).speedE ν ρ * βc s) s := by
    rw [hβc_s]
    exact (hctx.hasDerivAt_β hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [βc, hσ, ChartTraj.state])
  have hdτ : HasDerivAt τc (lamc s ^ 2) s := by
    rw [hlamc_s]
    exact (hctx.hasDerivAt_τ hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [τc, hσ, ChartTraj.state])
  have hdlam : HasDerivAt lamc (-(y.aEffWithin ν s₀ s₁ s * lamc s)) s := by
    rw [hlamc_s]
    exact (hctx.hasDerivAt_lam hρ hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [lamc, hσ])
  have hdq : HasDerivAt qc ((y.state s).eps ν ρ * qc s) s := by
    rw [hqc_s]
    exact (hctx.hasDerivAt_q hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [qc, hσ])
  have hdΘ : HasDerivAt Θc ((y.state s).eps ν ρ / ((ρ : ℝ) - 1) * Θc s) s := by
    rw [hΘc_s]
    exact (hctx.hasDerivAt_Theta hρ hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [Θc, hσ])
  have hdW : HasDerivAt Wc (calWdot (y.β s) * (y.state s).speedE ν ρ) s :=
    (hctx.hasDerivAt_calW hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [Wc, βc, hσ, ChartTraj.state])
  have hdh : HasDerivAt hc (derivWithin y.h (Icc s₀ s₁) s) s :=
    (hctx.hasDerivAt_h hs).congr_of_eventuallyEq (hyc_eq.mono fun σ hσ => by
      simp [hc, hσ, ChartTraj.state])
  have hτs : τc s ∈ Ioo 0 τmax := by rw [hτc_s]; exact hctx.τ_mem_Ioo hs
  have hT0 : 0 ≤ T (τc s) (lamc s * x) := hctx.nonneg_T (τc s) ⟨hτs.1.le, hτs.2⟩ _
  -- Apply `ColdRawFamily.coldtraj_raw_family`
  obtain ⟨hfull_raw, hu_raw, hv_raw, hcap_raw⟩ := hraw ν hν hsol_rpow hνL hρ_pos
    (β := βc) (τ := τc) (lam := lamc) (q := qc) (Θ := Θc) (W := Wc) (h := hc)
    (u := uc) (v := vc) (s := s) (x := x)
    (e := (y.state s).speedE ν ρ) (Θs := (y.state s).eps ν ρ / ((ρ : ℝ) - 1) * Θc s)
    (Ws := calWdot (y.β s) * (y.state s).speedE ν ρ) (hs := derivWithin y.h (Icc s₀ s₁) s)
    (aeff := y.aEffWithin ν s₀ s₁ s) (ε := (y.state s).eps ν ρ)
    (b := (y.state s).b) (c := y.cVelWithin ν s₀ s₁ s) (A := (y.state s).A)
    hΘ0 hqdef hchart hlam0 (by rwa [hβc_s]) hdβ hdτ hτs hdlam hdq hdΘ hdW hdh
    (by rw [hhc_s]; rfl) (ChartCtx.A_eq_one_add_two_b (y.state s))
    (by rw [hβc_s]; rfl) (by rw [hβc_s]; rfl) (by rw [hβc_s]; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hT0
  -- Identify `uc`, `vc`, `refF + uc` with `rawZu`, `rawZv`, `fullFuel` on `Icc s₀ s₁`
  have huc_eq : ∀ σ ∈ Icc s₀ s₁, ∀ z, uc σ z = (y.state σ).rawZu ν ρ F z := fun σ hσ z => by
    simp only [uc, qc, τc, lamc, βc, yc, hσ, ↓reduceIte, ChartState.rawZu, div_inv_eq_mul]
    rfl
  have hvc_eq : ∀ σ ∈ Icc s₀ s₁, ∀ z, vc σ z = (y.state σ).rawZv ν ρ T z := fun σ hσ z => by
    simp only [vc, qc, τc, lamc, Θc, βc, Wc, hc, yc, hσ, ↓reduceIte, ChartState.rawZv, ChartState.Wh]
    have hW : refW canonK canonK' ν (y.state σ).β z = profW ν (y.state σ).β z := rfl
    rw [hW]
    ring
  have hΦc_eq : ∀ σ ∈ Icc s₀ s₁, ∀ z,
      refF canonK canonK' ν (βc σ) z + uc σ z = (y.state σ).fullFuel ν ρ F z := fun σ hσ z => by
    simp only [uc, qc, τc, lamc, βc, yc, hσ, ↓reduceIte, ChartState.fullFuel, div_inv_eq_mul]
    ring
  have hB_s : Θc s ^ (ρ : ℝ) = (y.state s).B ρ := by
    rw [hΘc_s, ← hctx.B_eq_Theta_rpow hρ hs_cc]
  have hyh_s : refW canonK canonK' ν (βc s) x - Wc s - 2 * hc s = (y.state s).yh ν x := by
    rw [hβc_s, hWc_s, hhc_s]
    unfold ChartState.yh ChartState.Wh
    simp only [ChartTraj.state]
    have : refW canonK canonK' ν (y.β s) x = profW ν (y.β s) x := rfl
    rw [this]; ring
  have hrawExp_s :
      rawExp (ρ : ℝ) (Θc s ^ (ρ : ℝ)) (refW canonK canonK' ν (βc s) x - Wc s - 2 * hc s) (vc s x) =
        Real.exp ((y.state s).rawZv ν ρ T x +
          lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) := by
    rw [hB_s, hyh_s, hvc_eq s hs_cc x, rawExp_eq_lawQB]
  have hR_s :
      Real.exp (refW canonK canonK' ν (βc s) x) *
        ((refF canonK canonK' ν (βc s) x + uc s x) *
          rawExp (ρ : ℝ) (Θc s ^ (ρ : ℝ)) (refW canonK canonK' ν (βc s) x - Wc s - 2 * hc s)
            (vc s x) - refF canonK canonK' ν (βc s) x) =
      rawReactRem ν ρ F T (y.state s) x := by
    rw [hrawExp_s, hβc_s, huc_eq s hs_cc x]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Full-fuel equation `coldtrajv5:fullfuel`
    obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := hfull_raw
    have hΦ_s_eq : (fun z => refF canonK canonK' ν (βc s) z + uc s z) =
        fun z => (y.state s).fullFuel ν ρ F z := funext (hΦc_eq s hs_cc)
    have hΦx' : ∀ᶠ z in 𝓝 x, deriv (fun w => (y.state s).fullFuel ν ρ F w) z = Φx z :=
      hΦx.mono fun z hz => by rw [← hΦ_s_eq]; exact hz.deriv
    have h1 : HasDerivAt (fun w => (y.state s).fullFuel ν ρ F w)
        (deriv (fun w => (y.state s).fullFuel ν ρ F w) x) x := by
      rw [hΦx'.self_of_nhds, ← hΦ_s_eq]
      exact hΦx.self_of_nhds
    have h2 : HasDerivAt (deriv (fun w => (y.state s).fullFuel ν ρ F w))
        (deriv (deriv (fun w => (y.state s).fullFuel ν ρ F w)) x) x := by
      have hd := hΦxx.congr_of_eventuallyEq hΦx'
      rwa [hd.deriv]
    have h2_val : deriv (deriv (fun w => (y.state s).fullFuel ν ρ F w)) x = Φxx :=
      (hΦxx.congr_of_eventuallyEq hΦx').deriv
    have h1_val : deriv (fun w => (y.state s).fullFuel ν ρ F w) x = Φx x := hΦx'.self_of_nhds
    have h3 : HasDerivAt (fun σ => (y.state σ).fullFuel ν ρ F x)
        (ν * deriv (deriv (fun w => (y.state s).fullFuel ν ρ F w)) x -
          y.aEffWithin ν s₀ s₁ s * x * deriv (fun w => (y.state s).fullFuel ν ρ F w) x +
          ((y.state s).eps ν ρ - profEvalE ν (y.β s) x *
            Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x))) *
            (y.state s).fullFuel ν ρ F x) s := by
      have hev : (fun σ => (y.state σ).fullFuel ν ρ F x) =ᶠ[𝓝 s]
          fun σ => refF canonK canonK' ν (βc σ) x + uc σ x := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
        exact (hΦc_eq σ hσ x).symm
      have hd := hΦs.congr_of_eventuallyEq hev
      rw [h1_val, h2_val]
      convert hd using 1
      rw [hrawExp_s, hΦc_eq s hs_cc x, hβc_s]
      rfl
    exact ⟨h1, h2, h3⟩
  · -- (2) Raw `u`-equation `coldtrajv5:u`
    obtain ⟨ux, uxx, hux, huxx, hus⟩ := hu_raw
    have hu_s_eq : uc s = fun z => (y.state s).rawZu ν ρ F z := funext (huc_eq s hs_cc)
    have hux' : ∀ᶠ z in 𝓝 x, deriv (fun w => (y.state s).rawZu ν ρ F w) z = ux z :=
      hux.mono fun z hz => by rw [← hu_s_eq]; exact hz.deriv
    have h1 : HasDerivAt (fun w => (y.state s).rawZu ν ρ F w)
        (deriv (fun w => (y.state s).rawZu ν ρ F w) x) x := by
      rw [hux'.self_of_nhds, ← hu_s_eq]
      exact hux.self_of_nhds
    have h2 : HasDerivAt (deriv (fun w => (y.state s).rawZu ν ρ F w))
        (deriv (deriv (fun w => (y.state s).rawZu ν ρ F w)) x) x := by
      have hd := huxx.congr_of_eventuallyEq hux'
      rwa [hd.deriv]
    have h2_val : deriv (deriv (fun w => (y.state s).rawZu ν ρ F w)) x = uxx :=
      (huxx.congr_of_eventuallyEq hux').deriv
    have h1_val : deriv (fun w => (y.state s).rawZu ν ρ F w) x = ux x := hux'.self_of_nhds
    have h3 : HasDerivAt (fun σ => (y.state σ).rawZu ν ρ F x)
        (ν * deriv (deriv (fun w => (y.state s).rawZu ν ρ F w)) x -
          y.aEffWithin ν s₀ s₁ s * x * deriv (fun w => (y.state s).rawZu ν ρ F w) x +
          (y.state s).eps ν ρ * (y.state s).rawZu ν ρ F x +
          (y.state s).speedE ν ρ * (profF ν (y.β s) x - refSdotU ν (y.β s) x) +
          2 * (y.state s).mu ν * (y.state s).b * profF ν (y.β s) x +
          y.cVelWithin ν s₀ s₁ s * refFaU ν (y.β s) x -
          rawReactRem ν ρ F T (y.state s) x) s := by
      have hev : (fun σ => (y.state σ).rawZu ν ρ F x) =ᶠ[𝓝 s] fun σ => uc σ x := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
        exact (huc_eq σ hσ x).symm
      have hd := hus.congr_of_eventuallyEq hev
      rw [h1_val, h2_val]
      convert hd using 1
      rw [hR_s, hβc_s, huc_eq s hs_cc x]
      rfl
    exact ⟨h1, h2, h3⟩
  · -- (3) Raw `v`-equation `coldtrajv5:v`
    obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hv_raw
    have hv_s_eq : vc s = fun z => (y.state s).rawZv ν ρ T z := funext (hvc_eq s hs_cc)
    have hvx' : ∀ᶠ z in 𝓝 x, deriv (fun w => (y.state s).rawZv ν ρ T w) z = vx z :=
      hvx.mono fun z hz => by rw [← hv_s_eq]; exact hz.deriv
    have h1 : HasDerivAt (fun w => (y.state s).rawZv ν ρ T w)
        (deriv (fun w => (y.state s).rawZv ν ρ T w) x) x := by
      rw [hvx'.self_of_nhds, ← hv_s_eq]
      exact hvx.self_of_nhds
    have h2 : HasDerivAt (deriv (fun w => (y.state s).rawZv ν ρ T w))
        (deriv (deriv (fun w => (y.state s).rawZv ν ρ T w)) x) x := by
      have hd := hvxx.congr_of_eventuallyEq hvx'
      rwa [hd.deriv]
    have h2_val : deriv (deriv (fun w => (y.state s).rawZv ν ρ T w)) x = vxx :=
      (hvxx.congr_of_eventuallyEq hvx').deriv
    have h1_val : deriv (fun w => (y.state s).rawZv ν ρ T w) x = vx x := hvx'.self_of_nhds
    have h3 : HasDerivAt (fun σ => (y.state σ).rawZv ν ρ T x)
        (deriv (deriv (fun w => (y.state s).rawZv ν ρ T w)) x -
          y.aEffWithin ν s₀ s₁ s * x * deriv (fun w => (y.state s).rawZv ν ρ T w) x +
          (y.state s).eps ν ρ * (y.state s).rawZv ν ρ T x +
          y.cVelWithin ν s₀ s₁ s * refFaV ν (y.β s) x +
          (y.state s).eps ν ρ * (y.state s).yh ν x -
          (y.state s).speedE ν ρ * refSdotV ν (y.β s) x +
          ν⁻¹ * rawReactRem ν ρ F T (y.state s) x) s := by
      have hev : (fun σ => (y.state σ).rawZv ν ρ T x) =ᶠ[𝓝 s] fun σ => vc σ x := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
        exact (hvc_eq σ hσ x).symm
      have hd := hvs.congr_of_eventuallyEq hev
      rw [h1_val, h2_val]
      convert hd using 1
      rw [hR_s, hyh_s, hβc_s, hvc_eq s hs_cc x]
      rfl
    exact ⟨h1, h2, h3⟩
  · -- (4) Fuel cap
    intro Km Fstar hKm hKs hFcap
    have hβq : βc s = y.K s * qc s := by
      rw [hβc_s, hqc_s]
      unfold ChartState.q
      have hK0 : y.K s ≠ 0 := (hctx.K_pos s hs_cc).ne'
      simp only [ChartTraj.state]
      field_simp
    have hF0 : 0 ≤ F (τc s) (lamc s * x) := hctx.nonneg_F (τc s) ⟨hτs.1.le, hτs.2⟩ _
    have hFle : F (τc s) (lamc s * x) ≤ Fstar := by rw [hτc_s, hlamc_s]; exact hFcap
    have hcap := hcap_raw hβq hKm hKs hF0 hFle
    rw [hΦc_eq s hs_cc x, hβc_s] at hcap
    exact hcap

end ThermoBlowup.Dyn
