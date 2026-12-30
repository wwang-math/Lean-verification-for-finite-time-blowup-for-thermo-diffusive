/-
# Complete Lemma `zonev3:C1` (First derivatives across the reaction interval)

Proves the complete Lemma `zonev3:C1` (`paper.txt` lines 1829–1850) for both:
1. Any abstract `ContDiffOn ℝ 1` family of edge data `(a, μ, λ, s) ↦ (u_+, p_+)` on an open set
   `U` obeying `ZoneHyp` and the paper's derivative hypotheses (`zonev3_C1_abstract`), and
2. The concrete composed hot+middle family `zoneAt C₀ c₀ β ν` (`InputFamily.lean`) on `HotRegSet`
   and its open interior `HotRegInt` (`zonev3_C1`).

Key ingredients:
- `zoneODE_contDiffOn`: `C^∞` smoothness in `η` on `[-Z, Z]` for every `ZoneSol` (`0 < Z`).
- `zoneFlow_local_C1` / `zoneSol_contDiffOn`: applying the universal Banach-valued `C¹` ODE flow
  theorem `ode_flow_contDiffOn` (`ProfileC1_7.lean`) to the time-reversed augmented zone field
  `G_rev(t, Y) = -zoneAug ν c (Z - t) Y` on `[0, 2Z]` yields **joint `ContDiffOn ℝ 1`** of
  `r ↦ (η ↦ (f, f', d, d')(η, r))` into `Icc (-Z) Z →ᵇ (ℝ × ℝ × ℝ × ℝ)` (and pointwise at every
  `η ∈ [-Z, Z]`), together with local open `C¹` extensions around boundary points of `HotRegSet`.
- Exact differentiated zone ODEs (`zVarF`, `zVarD`) and terminal values are derived (not taken as
  inputs) via `zone_param_deriv`, and the sharp `W`-weighted bounds `zonev3:f-C1`, `zonev3:d-C1`,
  and the `r = μ` bounds follow from `zone_C1`, `zone_C1_mu`, `zoneAt_C1`, `zoneAt_C1_mu`, and
  `zoneAt_C1_gen`.
-/
import ThermoBlowup.ProfileC1_6
import ThermoBlowup.ProfileC1_7
import ThermoBlowup.ZoneC1Gen

open Real Set Filter Topology MeasureTheory Metric
open scoped BoundedContinuousFunction

namespace ThermoBlowup.ProfileC1

/-! ### Section 1: `C^∞` regularity in `η` for every `ZoneSol` -/

/-- Every `ZoneSol` on `Icc (-Z) Z` (`0 < Z`) is `C^∞` in `η` on `Icc (-Z) Z`. -/
theorem zoneODE_contDiffOn {ν a P μ c Z : ℝ} {f f' d d' : ℝ → ℝ} (hZ : 0 < Z)
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d') :
    ContDiffOn ℝ (⊤ : ℕ∞) f (Icc (-Z) Z) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f' (Icc (-Z) Z) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) d (Icc (-Z) Z) ∧ ContDiffOn ℝ (⊤ : ℕ∞) d' (Icc (-Z) Z) := by
  have hs : UniqueDiffOn ℝ (Icc (-Z) Z) := uniqueDiffOn_Icc (by linarith)
  have h1 : ∀ η ∈ Icc (-Z) Z, HasDerivAt f (f' η) η := fun η hη => (hsol η hη).1
  have h2 : ∀ η ∈ Icc (-Z) Z, HasDerivAt f' (zRhsF ν a P μ c η (f η) (f' η) (d η)) η :=
    fun η hη => (hsol η hη).2.1
  have h3 : ∀ η ∈ Icc (-Z) Z, HasDerivAt d (d' η) η := fun η hη => (hsol η hη).2.2.1
  have h4 : ∀ η ∈ Icc (-Z) Z, HasDerivAt d' (zRhsD ν a P μ c η (f η) (f' η) (d' η)) η :=
    fun η hη => (hsol η hη).2.2.2
  have dOn : ∀ {g g' : ℝ → ℝ}, (∀ η ∈ Icc (-Z) Z, HasDerivAt g (g' η) η) →
      DifferentiableOn ℝ g (Icc (-Z) Z) :=
    fun hg η hη => (hg η hη).differentiableAt.differentiableWithinAt
  have key_n : ∀ n : ℕ,
      ContDiffOn ℝ n f (Icc (-Z) Z) ∧ ContDiffOn ℝ n f' (Icc (-Z) Z) ∧
      ContDiffOn ℝ n d (Icc (-Z) Z) ∧ ContDiffOn ℝ n d' (Icc (-Z) Z) := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, contDiffOn_zero]
      exact ⟨fun η hη => (h1 η hη).continuousAt.continuousWithinAt,
        fun η hη => (h2 η hη).continuousAt.continuousWithinAt,
        fun η hη => (h3 η hη).continuousAt.continuousWithinAt,
        fun η hη => (h4 η hη).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      obtain ⟨c1, c2, c3, c4⟩ := ih
      have cid : ContDiffOn ℝ n (fun η : ℝ => η) (Icc (-Z) Z) := contDiffOn_id
      have hξ : ContDiffOn ℝ n (fun η => zXi P c η) (Icc (-Z) Z) :=
        contDiffOn_const.add ((cid.sub contDiffOn_const).div_const P)
      have hεN : ContDiffOn ℝ n (fun η => zEpsN ν a P c η) (Icc (-Z) Z) :=
        (contDiffOn_const.mul hξ).div_const (ν * P)
      have hε1 : ContDiffOn ℝ n (fun η => zEps1 a P c η) (Icc (-Z) Z) :=
        (contDiffOn_const.mul hξ).div_const P
      have r2 : ContDiffOn ℝ n (fun η => zRhsF ν a P μ c η (f η) (f' η) (d η)) (Icc (-Z) Z) := by
        show ContDiffOn ℝ n (fun η =>
          exp (d η - f η) / 2 * f η + zEpsN ν a P c η * f' η - zDel ν μ P * f η) (Icc (-Z) Z)
        exact ((((c3.sub c1).exp.div_const 2).mul c1).add (hεN.mul c2)).sub
          (contDiffOn_const.mul c1)
      have r4 : ContDiffOn ℝ n (fun η => zRhsD ν a P μ c η (f η) (f' η) (d' η)) (Icc (-Z) Z) := by
        show ContDiffOn ℝ n (fun η =>
          zEps1 a P c η * d' η + (zEpsN ν a P c η - zEps1 a P c η) * f' η -
            zDel ν μ P * f η + zGam a P) (Icc (-Z) Z)
        exact (((hε1.mul c4).add ((hεN.sub hε1).mul c2)).sub
          (contDiffOn_const.mul c1)).add contDiffOn_const
      have step : ∀ {g g' : ℝ → ℝ}, (∀ η ∈ Icc (-Z) Z, HasDerivAt g (g' η) η) →
          ContDiffOn ℝ n g' (Icc (-Z) Z) → ContDiffOn ℝ ((n : ℕ) + 1 : ℕ) g (Icc (-Z) Z) := by
        intro g g' hg hg'
        rw [show (((n : ℕ) + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin hs]
        refine ⟨dOn hg, fun h => absurd h (by simp), ?_⟩
        exact hg'.congr fun η hη => (hg η hη).hasDerivWithinAt.derivWithin (hs η hη)
      exact ⟨step h1 c2, step h2 r2, step h3 c4, step h4 r4⟩
  exact ⟨contDiffOn_infty.mpr fun n => (key_n n).1, contDiffOn_infty.mpr fun n => (key_n n).2.1,
    contDiffOn_infty.mpr fun n => (key_n n).2.2.1, contDiffOn_infty.mpr fun n => (key_n n).2.2.2⟩

/-! ### Section 2: Time-reversal CLM, `zoneBcf`, and `ContDiffOn ℝ 1` of the zone ODE flow -/

/-- State space of the 4-component reaction-zone solution `(f, f', d, d')`. -/
abbrev Zone4 := ℝ × ℝ × ℝ × ℝ

/-- Continuous linear map reversing time from `[0, 2Z]` (`t = Z - η`) to `[-Z, Z]` and projecting
out the 4-component zone state `(f, f', d, d')` from `ZState`. -/
noncomputable def bcfFlipZCLM (Z : ℝ) :
    (Icc (0 : ℝ) (2 * Z) →ᵇ ZState) →L[ℝ] (Icc (-Z) Z →ᵇ Zone4) :=
  LinearMap.mkContinuous
    { toFun := fun φ =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun η : Icc (-Z) Z =>
              (φ ⟨Z - (η : ℝ), ⟨by linarith [η.2.2], by linarith [η.2.1]⟩⟩).1,
            continuous_fst.comp
              (φ.continuous.comp
                ((continuous_const.sub continuous_subtype_val).subtype_mk fun η => by
                  show 0 ≤ Z - (η : ℝ) ∧ Z - (η : ℝ) ≤ 2 * Z
                  exact ⟨by linarith [η.2.2], by linarith [η.2.1]⟩))⟩
      map_add' := fun φ ψ => by ext η <;> rfl
      map_smul' := fun r φ => by ext η <;> rfl }
    1
    (fun φ => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun η => ?_
      exact (norm_fst_le _).trans (φ.norm_coe_le_norm _))

lemma bcfFlipZCLM_apply (Z : ℝ) (φ : Icc (0 : ℝ) (2 * Z) →ᵇ ZState) (η : Icc (-Z) Z) :
    bcfFlipZCLM Z φ η = (φ ⟨Z - (η : ℝ), ⟨by linarith [η.2.2], by linarith [η.2.1]⟩⟩).1 := rfl

open Classical in
/-- Package a 4-tuple of functions `X : Fun4` as an element of `Icc (-Z) Z →ᵇ Zone4` whenever
continuous on `Icc (-Z) Z`. -/
noncomputable def zoneBcf (Z : ℝ) (X : Fun4) : Icc (-Z) Z →ᵇ Zone4 :=
  if h : ContinuousOn (fun η => (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η)) (Icc (-Z) Z) then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun η : Icc (-Z) Z => (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η),
        continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

lemma zoneBcf_apply {Z : ℝ} {X : Fun4}
    (hX : ContinuousOn (fun η => (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η)) (Icc (-Z) Z))
    (η : Icc (-Z) Z) :
    zoneBcf Z X η = (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η) := by
  unfold zoneBcf; simp only [hX, ↓reduceDIte]; rfl

lemma zoneSol_continuousOn {ν a P μ c Z : ℝ} {X : Fun4}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) X.1 X.2.1 X.2.2.1 X.2.2.2) :
    ContinuousOn (fun η => (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η)) (Icc (-Z) Z) := fun η hη =>
  ((hsol η hη).1.continuousAt.prodMk
    ((hsol η hη).2.1.continuousAt.prodMk
      ((hsol η hη).2.2.1.continuousAt.prodMk (hsol η hη).2.2.2.continuousAt))).continuousWithinAt

/-- Local `ContDiffOn ℝ 1` flow of the reaction-zone IVP around ANY parameter point `r₀` where the
initial data `(a, P, μ, λ, s, u, p)` are `ContDiffAt ℝ 1` (`P r₀ ≠ 0`, `0 < λ r₀`) and a `ZoneSol`
exists at `r₀`. The local `C¹` map `Φ_loc : V → (Icc (-Z) Z →ᵇ Zone4)` agrees with `zoneBcf Z X`
for EVERY `ZoneSol` `X` matching the terminal data at any `r ∈ ball r₀ ρ`. -/
theorem zoneFlow_local_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ν c Z : ℝ} (hZ : 0 < Z)
    {a P μ lam s u p : V → ℝ} {r₀ : V}
    (ha : ContDiffAt ℝ 1 a r₀) (hP : ContDiffAt ℝ 1 P r₀) (hμ : ContDiffAt ℝ 1 μ r₀)
    (hlam : ContDiffAt ℝ 1 lam r₀) (hs : ContDiffAt ℝ 1 s r₀)
    (hu : ContDiffAt ℝ 1 u r₀) (hp : ContDiffAt ℝ 1 p r₀)
    (hP0 : P r₀ ≠ 0) (hlam0 : 0 < lam r₀)
    {X₀ : Fun4}
    (hsol₀ : ZoneSol ν (a r₀) (P r₀) (μ r₀) c (Icc (-Z) Z) X₀.1 X₀.2.1 X₀.2.2.1 X₀.2.2.2)
    (hX₀1 : X₀.1 Z = zA (lam r₀) Z (s r₀))
    (hX₀2 : X₀.2.1 Z = -(u r₀ * zA (lam r₀) Z (s r₀)))
    (hX₀3 : X₀.2.2.1 Z = 2 * log (lam r₀))
    (hX₀4 : X₀.2.2.2 Z = p r₀ - u r₀ * zA (lam r₀) Z (s r₀)) :
    ∃ ρ > 0, ∃ Φ_loc : V → (Icc (-Z) Z →ᵇ Zone4),
      ContDiffOn ℝ 1 Φ_loc (ball r₀ ρ) ∧
      Φ_loc r₀ = zoneBcf Z X₀ ∧
      (∀ r ∈ ball r₀ ρ, ∀ X : Fun4,
        ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) X.1 X.2.1 X.2.2.1 X.2.2.2 →
        X.1 Z = zA (lam r) Z (s r) →
        X.2.1 Z = -(u r * zA (lam r) Z (s r)) →
        X.2.2.1 Z = 2 * log (lam r) →
        X.2.2.2 Z = p r - u r * zA (lam r) Z (s r) →
        P r ≠ 0 →
        Φ_loc r = zoneBcf Z X) := by
  let G_rev : ℝ → ZState → ZState := fun t Y => -zoneAug ν c (Z - t) Y
  let DG_rev : ℝ → ZState → (ZState →L[ℝ] ZState) := fun t Y => -zoneD ν c (Z - t) Y
  have hGc : Continuous fun q : ℝ × ZState => G_rev q.1 q.2 := by
    show Continuous fun q : ℝ × ZState => -zoneAug ν c (Z - q.1) q.2
    exact ((contDiff_zoneAug ν c).continuous.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg
  have hDG : ∀ t Y, HasFDerivAt (G_rev t) (DG_rev t Y) Y := fun t Y =>
    (hasFDerivAt_zoneAug ν c (Z - t) Y).neg
  have hDGc : Continuous fun q : ℝ × ZState => DG_rev q.1 q.2 :=
    ((continuous_zoneD ν c).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg
  let y_rev : Fun4 → ℝ → ℝ → ℝ → ℝ → ZState := fun X a' P' μ' t =>
    ((X.1 (Z - t), X.2.1 (Z - t), X.2.2.1 (Z - t), X.2.2.2 (Z - t)), zPar a' P' μ')
  have hrev_sol : ∀ {X : Fun4} {a' P' μ' : ℝ}, P' ≠ 0 →
      ZoneSol ν a' P' μ' c (Icc (-Z) Z) X.1 X.2.1 X.2.2.1 X.2.2.2 →
      ContinuousOn (y_rev X a' P' μ') (Icc 0 (2 * Z)) ∧
      (∀ t ∈ Icc 0 (2 * Z),
        HasDerivAt (y_rev X a' P' μ') (G_rev t (y_rev X a' P' μ' t)) t) := by
    intro X a' P' μ' hP' hS
    have hd : ∀ t ∈ Icc 0 (2 * Z),
        HasDerivAt (y_rev X a' P' μ') (G_rev t (y_rev X a' P' μ' t)) t := by
      intro t ht
      have hη : Z - t ∈ Icc (-Z) Z := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨d1, d2, d3, d4⟩ := hS (Z - t) hη
      have hsub : HasDerivAt (fun s : ℝ => Z - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub Z
      have hstate : HasDerivAt (fun η => ((X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η), zPar a' P' μ'))
          (zoneAug ν c (Z - t) (y_rev X a' P' μ' t)) (Z - t) := by
        have hc : HasDerivAt (fun _ : ℝ => zPar a' P' μ') ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (Z - t) :=
          hasDerivAt_const _ _
        have hcomp := (d1.prodMk (d2.prodMk (d3.prodMk d4))).prodMk hc
        simpa only [y_rev, zoneAug_zPar hP'] using hcomp
      have hcomp := hstate.scomp t hsub
      simpa [G_rev, y_rev, Function.comp_def] using hcomp
    exact ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, hd⟩
  obtain ⟨hy₀c, hy₀d⟩ := hrev_sol hP0 hsol₀
  -- Initial data map `y0 : V → ZState` is `ContDiffAt ℝ 1` at `r₀`.
  let y0 : V → ZState := fun r =>
    ((zA (lam r) Z (s r), -(u r * zA (lam r) Z (s r)),
      2 * log (lam r), p r - u r * zA (lam r) Z (s r)), zPar (a r) (P r) (μ r))
  have hA_cd : ContDiffAt ℝ 1 (fun r => zA (lam r) Z (s r)) r₀ := by
    have harg : ContDiffAt ℝ 1 (fun r => lam r * (Z - s r)) r₀ :=
      hlam.mul (contDiffAt_const.sub hs)
    exact (contDiff_innerTheta.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp r₀ harg
  have hlog_cd : ContDiffAt ℝ 1 (fun r => 2 * log (lam r)) r₀ :=
    contDiffAt_const.mul (hlam.log hlam0.ne')
  have huA_cd : ContDiffAt ℝ 1 (fun r => u r * zA (lam r) Z (s r)) r₀ := hu.mul hA_cd
  have hpar_cd : ContDiffAt ℝ 1 (fun r => zPar (a r) (P r) (μ r)) r₀ :=
    (ha.div hP hP0).prodMk
      ((ha.div (hP.pow 2) (pow_ne_zero 2 hP0)).prodMk (hμ.div (hP.pow 2) (pow_ne_zero 2 hP0)))
  have hy0_cd : ContDiffAt ℝ 1 y0 r₀ :=
    (hA_cd.prodMk (huA_cd.neg.prodMk (hlog_cd.prodMk (hp.sub huA_cd)))).prodMk hpar_cd
  have hy0_eq : y0 r₀ = y_rev X₀ (a r₀) (P r₀) (μ r₀) 0 := by
    simp only [y0, y_rev, sub_zero, hX₀1, hX₀2, hX₀3, hX₀4]
  -- Apply `ode_flow_contDiffOn` on `[0, 2Z]`.
  obtain ⟨ρ, hρ, _, _, y, Φ, hy_sol, _, hΦ_eq, _, hΦ_cd, _⟩ :=
    ode_flow_contDiffOn (by linarith : (0 : ℝ) ≤ 2 * Z) hGc hDG hDGc hy₀c
      (fun t ht => (hy₀d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hy0_cd hy0_eq
  let flipL : (Icc (0 : ℝ) (2 * Z) →ᵇ ZState) →L[ℝ] (Icc (-Z) Z →ᵇ Zone4) := bcfFlipZCLM Z
  let Φ_loc : V → (Icc (-Z) Z →ᵇ Zone4) := fun r => flipL (Φ r)
  have hΦ_loc_cd : ContDiffOn ℝ 1 Φ_loc (ball r₀ ρ) :=
    (ContinuousLinearMap.contDiff flipL).comp_contDiffOn hΦ_cd
  -- Uniqueness on `[0, 2Z]` between `y · r` and any `y_rev X` with the same initial data.
  have huniq : ∀ r ∈ ball r₀ ρ, ∀ X : Fun4,
      ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) X.1 X.2.1 X.2.2.1 X.2.2.2 →
      X.1 Z = zA (lam r) Z (s r) →
      X.2.1 Z = -(u r * zA (lam r) Z (s r)) →
      X.2.2.1 Z = 2 * log (lam r) →
      X.2.2.2 Z = p r - u r * zA (lam r) Z (s r) →
      P r ≠ 0 →
      Φ_loc r = zoneBcf Z X := by
    intro r hr X hSX h1 h2 h3 h4 hPr
    obtain ⟨hyX_c, hyX_d⟩ := hrev_sol hPr hSX
    obtain ⟨hyr0, hyrc, hyrd⟩ := hy_sol r hr
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hyrc
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hyX_c
    set R : ℝ := max (|M₁|) (|M₂|) + 1
    set S : Set ZState := closedBall 0 R
    have hS_comp : IsCompact S := isCompact_closedBall 0 R
    have hS_conv : Convex ℝ S := convex_closedBall 0 R
    have hyr_S : ∀ t ∈ Icc (0 : ℝ) (2 * Z), y t r ∈ S := fun t ht => by
      rw [mem_closedBall_zero_iff]
      have := (hM₁ t ht).trans (le_abs_self M₁)
      have := le_max_left |M₁| |M₂|
      linarith
    have hyX_S : ∀ t ∈ Icc (0 : ℝ) (2 * Z), y_rev X (a r) (P r) (μ r) t ∈ S := fun t ht => by
      rw [mem_closedBall_zero_iff]
      have := (hM₂ t ht).trans (le_abs_self M₂)
      have := le_max_right |M₁| |M₂|
      linarith
    obtain ⟨L, hL⟩ := (isCompact_Icc.prod hS_comp).exists_bound_of_continuousOn hDGc.continuousOn
    set L' : NNReal := ⟨max L 0, le_max_right L 0⟩
    have hlip : ∀ t ∈ Ico (0 : ℝ) (2 * Z), LipschitzOnWith L' (G_rev t) S := by
      intro t ht
      refine hS_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun Y _ => (hDG t Y).hasFDerivWithinAt) fun Y hY => ?_
      change ‖DG_rev t Y‖ ≤ max L 0
      exact (hL (t, Y) ⟨Ico_subset_Icc_self ht, hY⟩).trans (le_max_left L 0)
    have h0eq : y 0 r = y_rev X (a r) (P r) (μ r) 0 := by
      rw [hyr0]; simp only [y0, y_rev, sub_zero, h1, h2, h3, h4]
    have hEq := ODE_solution_unique_of_mem_Icc_right hlip hyrc hyrd
      (fun t ht => hyr_S t (Ico_subset_Icc_self ht)) hyX_c
      (fun t ht => (hyX_d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hyX_S t (Ico_subset_Icc_self ht)) h0eq
    refine BoundedContinuousFunction.ext fun η => ?_
    rw [zoneBcf_apply (zoneSol_continuousOn hSX) η]
    show (Φ r ⟨Z - (η : ℝ), _⟩).1 = (X.1 η, X.2.1 η, X.2.2.1 η, X.2.2.2 η)
    have ht_mem : Z - (η : ℝ) ∈ Icc (0 : ℝ) (2 * Z) := ⟨by linarith [η.2.2], by linarith [η.2.1]⟩
    rw [hΦ_eq r hr ⟨Z - (η : ℝ), ht_mem⟩]
    dsimp only
    rw [show y (Z - (η : ℝ)) r = y_rev X (a r) (P r) (μ r) (Z - (η : ℝ)) from hEq ht_mem]
    simp only [y_rev, sub_sub_cancel]
  exact ⟨ρ, hρ, Φ_loc, hΦ_loc_cd, huniq r₀ (mem_ball_self hρ) X₀ hsol₀ hX₀1 hX₀2 hX₀3 hX₀4 hP0,
    huniq⟩

/-- **Global joint `ContDiffOn ℝ 1` of any reaction-zone family on an open parameter set `U`.**
Whenever `a, P, μ, λ, s, u, p : V → ℝ` are `ContDiffOn ℝ 1` on open `U` and obey `ZoneHyp` on `U`,
the canonical solution map `r ↦ zoneBcf Z (X r)` is **`ContDiffOn ℝ 1`** on `U` into
`Icc (-Z) Z →ᵇ Zone4` (and hence pointwise `ContDiffOn ℝ 1` at every `η ∈ [-Z, Z]`). -/
theorem zoneSol_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ν c Z C₀ : ℝ} {U : Set V} (hU : IsOpen U)
    {a P μ lam s u p : V → ℝ}
    (ha : ContDiffOn ℝ 1 a U) (hP : ContDiffOn ℝ 1 P U) (hμ : ContDiffOn ℝ 1 μ U)
    (hlam : ContDiffOn ℝ 1 lam U) (hs : ContDiffOn ℝ 1 s U)
    (hu : ContDiffOn ℝ 1 u U) (hp : ContDiffOn ℝ 1 p U)
    (hH : ∀ r ∈ U, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    {X : V → Fun4}
    (hsol : ∀ r ∈ U,
      ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (X r).1 (X r).2.1 (X r).2.2.1 (X r).2.2.2)
    (hX1 : ∀ r ∈ U, (X r).1 Z = zA (lam r) Z (s r))
    (hX2 : ∀ r ∈ U, (X r).2.1 Z = -(u r * zA (lam r) Z (s r)))
    (hX3 : ∀ r ∈ U, (X r).2.2.1 Z = 2 * log (lam r))
    (hX4 : ∀ r ∈ U, (X r).2.2.2 Z = p r - u r * zA (lam r) Z (s r)) :
    ContDiffOn ℝ 1 (fun r => zoneBcf Z (X r)) U ∧
    (∀ η ∈ Icc (-Z) Z,
      ContDiffOn ℝ 1 (fun r => (X r).1 η) U ∧ ContDiffOn ℝ 1 (fun r => (X r).2.1 η) U ∧
      ContDiffOn ℝ 1 (fun r => (X r).2.2.1 η) U ∧ ContDiffOn ℝ 1 (fun r => (X r).2.2.2 η) U) := by
  have hBcf : ContDiffOn ℝ 1 (fun r => zoneBcf Z (X r)) U := by
    intro r₀ hr₀
    have hnh : U ∈ 𝓝 r₀ := hU.mem_nhds hr₀
    have H₀ := hH r₀ hr₀
    obtain ⟨ρ, hρ, Φ_loc, hΦ_cd, _, huniq⟩ := zoneFlow_local_C1 H₀.Z_pos
      (ha.contDiffAt hnh) (hP.contDiffAt hnh) (hμ.contDiffAt hnh) (hlam.contDiffAt hnh)
      (hs.contDiffAt hnh) (hu.contDiffAt hnh) (hp.contDiffAt hnh) H₀.P_pos.ne' H₀.lam_pos
      (hsol r₀ hr₀) (hX1 r₀ hr₀) (hX2 r₀ hr₀) (hX3 r₀ hr₀) (hX4 r₀ hr₀)
    have hev : (fun r => zoneBcf Z (X r)) =ᶠ[𝓝 r₀] Φ_loc := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ), hnh] with r hrb hrU
      exact (huniq r hrb (X r) (hsol r hrU) (hX1 r hrU) (hX2 r hrU) (hX3 r hrU) (hX4 r hrU)
        (hH r hrU).P_pos.ne').symm
    exact ((hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).congr_of_eventuallyEq
      hev).contDiffWithinAt
  refine ⟨hBcf, fun η hη => ?_⟩
  let ev : (Icc (-Z) Z →ᵇ Zone4) →L[ℝ] Zone4 := BoundedContinuousFunction.evalCLM ℝ ⟨η, hη⟩
  have hev_cd : ContDiffOn ℝ 1 (fun r => zoneBcf Z (X r) ⟨η, hη⟩) U :=
    (ContinuousLinearMap.contDiff ev).comp_contDiffOn hBcf
  have hEq : ∀ r ∈ U, zoneBcf Z (X r) ⟨η, hη⟩ =
      ((X r).1 η, (X r).2.1 η, (X r).2.2.1 η, (X r).2.2.2 η) :=
    fun r hr => zoneBcf_apply (zoneSol_continuousOn (hsol r hr)) ⟨η, hη⟩
  exact ⟨(contDiffOn_fst.comp hev_cd (mapsTo_univ _ _)).congr fun r hr => by
      dsimp only [Function.comp_def]; rw [hEq r hr],
    ((contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).comp hev_cd (mapsTo_univ _ _)).congr
      fun r hr => by dsimp only [Function.comp_def]; rw [hEq r hr],
    ((contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
      (mapsTo_univ _ _)).comp hev_cd (mapsTo_univ _ _)).congr fun r hr => by
      dsimp only [Function.comp_def]; rw [hEq r hr],
    ((contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
      (mapsTo_univ _ _)).comp hev_cd (mapsTo_univ _ _)).congr fun r hr => by
      dsimp only [Function.comp_def]; rw [hEq r hr]⟩

/-! ### Section 3: Complete abstract Lemma `zonev3:C1` (`paper.txt` lines 1829–1850) -/

/-- Parameter tuple `(a, μ, λ, s)` of Lemma `zonev3:C1` (coinciding with `HotParam`). -/
abbrev ZoneParam := HotParam

/-- Helper: directional derivative of a `ContDiffAt ℝ 1` map `F : V → (Icc (-Z) Z →ᵇ Zone4)`
evaluated at `η ∈ [-Z, Z]` agrees with the curve derivative along `t ↦ r₀ + t • v`. -/
lemma hasDerivAt_zoneBcf_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : ℝ} {F : V → (Icc (-Z) Z →ᵇ Zone4)} {r₀ : V} (v : V)
    (hF : ContDiffAt ℝ 1 F r₀) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    HasDerivAt (fun t : ℝ => F (r₀ + t • v) ⟨η, hη⟩)
      (fderiv ℝ F r₀ v ⟨η, hη⟩) 0 := by
  let ev : (Icc (-Z) Z →ᵇ Zone4) →L[ℝ] Zone4 := BoundedContinuousFunction.evalCLM ℝ ⟨η, hη⟩
  have h1 : HasFDerivAt (fun r => ev (F r)) (ev.comp (fderiv ℝ F r₀)) (r₀ + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ev.hasFDerivAt.comp r₀ (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => r₀ + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add r₀
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hline
  simpa [ev, Function.comp_def] using h2

/-- Helper: line derivative of a scalar `ContDiffAt ℝ 1` map along `t ↦ q + t • v`. -/
lemma hasDerivAt_zoneParam_line {F : ZoneParam → ℝ} {q v : ZoneParam}
    (hF : ContDiffAt ℝ 1 F q) :
    HasDerivAt (fun t : ℝ => F (q + t • v)) (fderiv ℝ F q v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hfd : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt
  have h2 := hfd.comp_hasDerivAt (0 : ℝ) h1
  simpa [Function.comp_def] using h2

/-- Helper: extracting the 4 component derivatives from `HasDerivAt` into `Zone4`. -/
lemma hasDerivAt_zone4_comps {g : ℝ → Zone4} {g' : Zone4} {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => (g t).1) g'.1 t₀ ∧
    HasDerivAt (fun t => (g t).2.1) g'.2.1 t₀ ∧
    HasDerivAt (fun t => (g t).2.2.1) g'.2.2.1 t₀ ∧
    HasDerivAt (fun t => (g t).2.2.2) g'.2.2.2 t₀ :=
  ⟨hasDerivAt_fst' hg, hasDerivAt_fst' (hasDerivAt_snd' hg),
    hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' hg)),
    hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' hg))⟩

/-- **Complete abstract Lemma `zonev3:C1`** (`paper.txt` lines 1829–1850):
Given an open set `U ⊆ ZoneParam` of `(a, μ, λ, s)` and `ContDiffOn ℝ 1` functions
`P : ℝ → ℝ` and edge data `(u, p) : ZoneParam → ℝ` on `U` obeying `ZoneHyp`,
`5000(C₀ + 13)εZ³ ≤ 1`, `|P'(a)| ≤ C₀ P(a)`, and the paper's derivative hypotheses on `κ` and `p_+`
for `r ∈ {a, λ, s}` and `r = μ`, the reaction-zone solution map
`Φ(q) = zoneBcf Z (zoneSol ν a P(a) μ c Z s λ C₀ u(q) p(q))`:
1. Is **jointly `ContDiffOn ℝ 1`** on `U` into `Icc (-Z) Z →ᵇ Zone4` (all first parameter
   derivatives exist jointly and are jointly continuous, uniformly on `[-Z, Z]`);
2. Satisfies `ZoneOut` and is **`C^∞` in `η`** on `Icc (-Z) Z` at every `q ∈ U`;
3. For every `q ∈ U` and every coordinate direction `v ∈ {(1,0,0,0), (0,0,1,0), (0,0,0,1)}`
   (`r ∈ {a, λ, s}`), the directional derivative `D(η) = fderiv ℝ Φ q v η` solves the exact
   differentiated zone equations (`zVarF`, `zVarD`) on `[-Z, Z]` with the exact boundary values at
   `η = Z`, AND satisfies the uniform paper estimates `zonev3:f-C1` and `zonev3:d-C1`:
   `|∂_r f - ∂_r F₀| + |∂_r f' - ∂_r F₀'| ≤ 10⁴(C₀ + 13) ε Z⁴ W`,
   `|∂_r d - 2 ∂_r log λ| ≤ 20(C₀ + 13) ε Z`, `|∂_r d'| ≤ 10(C₀ + 13) ε`;
4. For `v = (0,1,0,0)` (`r = μ`), `D(η) = fderiv ℝ Φ q v η` solves the exact differentiated
   equations on `[-Z, Z]` with `∂_μ F₀ = ∂_μ log λ = 0`, AND satisfies
   `|∂_μ f| + |∂_μ f'| ≤ 1000(C₀ + 13) Z⁴ W / P`,
   `|∂_μ d| ≤ (C₀ + 13) Z⁴ / P`, `|∂_μ d'| ≤ (C₀ + 13) Z⁴ / P`. -/
theorem zonev3_C1_abstract {ν c Z C₀ : ℝ} {U : Set ZoneParam} (hU : IsOpen U)
    {P : ℝ → ℝ} {u p : ZoneParam → ℝ}
    (hP_cd : ContDiffOn ℝ 1 (fun q : ZoneParam => P q.1) U)
    (hu_cd : ContDiffOn ℝ 1 u U) (hp_cd : ContDiffOn ℝ 1 p U)
    (hH : ∀ q ∈ U, ZoneHyp ν q.1 (P q.1) q.2.1 c Z q.2.2.2 q.2.2.1 C₀ (u q) (p q))
    (hsm : ∀ q ∈ U, 5000 * (C₀ + 13) * zEps q.1 (P q.1) Z * Z ^ 3 ≤ 1)
    (hP_bd : ∀ q ∈ U, |fderiv ℝ (fun q' : ZoneParam => P q'.1) q (1, 0, 0, 0)| ≤ C₀ * P q.1)
    (hκ_als : ∀ q ∈ U, ∀ v : ZoneParam,
      v = (1, 0, 0, 0) ∨ v = (0, 0, 1, 0) ∨ v = (0, 0, 0, 1) →
      |fderiv ℝ (fun q' : ZoneParam =>
          u q' - q'.2.2.1 * √(innerF (zA q'.2.2.1 Z q'.2.2.2)) / zA q'.2.2.1 Z q'.2.2.2) q v| ≤
        C₀ * (Z * zA q.2.2.1 Z q.2.2.2 + q.1 / P q.1) ∧
      |fderiv ℝ p q v| ≤ C₀ / P q.1)
    (hκ_mu : ∀ q ∈ U,
      |fderiv ℝ (fun q' : ZoneParam =>
          u q' - q'.2.2.1 * √(innerF (zA q'.2.2.1 Z q'.2.2.2)) / zA q'.2.2.1 Z q'.2.2.2) q
          (0, 1, 0, 0)| +
      |fderiv ℝ p q (0, 1, 0, 0)| ≤ C₀ / P q.1) :
    let X : ZoneParam → Fun4 := fun q =>
      zoneSol ν q.1 (P q.1) q.2.1 c Z q.2.2.2 q.2.2.1 C₀ (u q) (p q)
    let Φ : ZoneParam → (Icc (-Z) Z →ᵇ Zone4) := fun q => zoneBcf Z (X q)
    ContDiffOn ℝ 1 Φ U ∧
    (∀ q ∈ U,
      ZoneOut ν q.1 (P q.1) q.2.1 c Z q.2.2.2 q.2.2.1 C₀ (u q) (p q) (X q) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (X q).1 (Icc (-Z) Z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (X q).2.1 (Icc (-Z) Z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (X q).2.2.1 (Icc (-Z) Z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (X q).2.2.2 (Icc (-Z) Z)) ∧
    -- Coordinate derivatives `r ∈ {a, λ, s}`: differentiated ODEs + sharp `zonev3:f-C1`, `zonev3:d-C1`
    (∀ q ∈ U, ∀ v : ZoneParam,
      v = (1, 0, 0, 0) ∨ v = (0, 0, 1, 0) ∨ v = (0, 0, 0, 1) →
      let P' := fderiv ℝ (fun q' : ZoneParam => P q'.1) q v
      let u' := fderiv ℝ u q v
      let p' := fderiv ℝ p q v
      let D : ℝ → Zone4 := fun η => if hη : η ∈ Icc (-Z) Z then fderiv ℝ Φ q v ⟨η, hη⟩ else 0
      (∀ η ∈ Icc (-Z) Z,
        HasDerivWithinAt (fun t => (D t).1) (D η).2.1 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.1)
          (zVarF ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.1 η)
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).1
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).2.1
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).2.2
            (D η).1 (D η).2.1 (D η).2.2.1) (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.1) (D η).2.2.2 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.2)
          (zVarD ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.2 η)
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).1
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).2.1
            (zParD q.1 (P q.1) q.2.1 v.1 P' 0).2.2
            (D η).1 (D η).2.1 (D η).2.2.2) (Icc (-Z) Z) η) ∧
      (D Z).1 = zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2 ∧
      (D Z).2.1 = -(u' * zA q.2.2.1 Z q.2.2.2 + u q * zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2) ∧
      (D Z).2.2.1 = 2 * (v.2.2.1 / q.2.2.1) ∧
      (D Z).2.2.2 = p' - (u' * zA q.2.2.1 Z q.2.2.2 + u q * zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2) ∧
      (∀ η ∈ Icc (-Z) Z,
        |(D η).1 - zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| +
          |(D η).2.1 - zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| ≤
          10000 * (C₀ + 13) * zEps q.1 (P q.1) Z * Z ^ 4 * thw (q.2.2.1 * (η - q.2.2.2)) ∧
        |(D η).2.2.1 - 2 * (v.2.2.1 / q.2.2.1)| ≤
          20 * (C₀ + 13) * zEps q.1 (P q.1) Z * Z ∧
        |(D η).2.2.2| ≤ 10 * (C₀ + 13) * zEps q.1 (P q.1) Z)) ∧
    -- `r = μ` derivative: differentiated ODEs + sharp `Z⁴/P` bounds
    (∀ q ∈ U,
      let v : ZoneParam := (0, 1, 0, 0)
      let u' := fderiv ℝ u q v
      let p' := fderiv ℝ p q v
      let D : ℝ → Zone4 := fun η => if hη : η ∈ Icc (-Z) Z then fderiv ℝ Φ q v ⟨η, hη⟩ else 0
      (∀ η ∈ Icc (-Z) Z,
        HasDerivWithinAt (fun t => (D t).1) (D η).2.1 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.1)
          (zVarF ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.1 η)
            0 0 (1 / P q.1 ^ 2) (D η).1 (D η).2.1 (D η).2.2.1) (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.1) (D η).2.2.2 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.2)
          (zVarD ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.2 η)
            0 0 (1 / P q.1 ^ 2) (D η).1 (D η).2.1 (D η).2.2.2) (Icc (-Z) Z) η) ∧
      (D Z).1 = 0 ∧ (D Z).2.1 = -(u' * zA q.2.2.1 Z q.2.2.2) ∧
      (D Z).2.2.1 = 0 ∧ (D Z).2.2.2 = p' - u' * zA q.2.2.1 Z q.2.2.2 ∧
      (∀ η ∈ Icc (-Z) Z,
        |(D η).1| + |(D η).2.1| ≤
          1000 * (C₀ + 13) * Z ^ 4 / P q.1 * thw (q.2.2.1 * (η - q.2.2.2)) ∧
        |(D η).2.2.1| ≤ (C₀ + 13) * Z ^ 4 / P q.1 ∧
        |(D η).2.2.2| ≤ (C₀ + 13) * Z ^ 4 / P q.1)) := by
  intro X Φ
  have ha_cd : ContDiffOn ℝ 1 (fun q : ZoneParam => q.1) U := contDiffOn_fst
  have hμ_cd : ContDiffOn ℝ 1 (fun q : ZoneParam => q.2.1) U :=
    contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)
  have hlam_cd : ContDiffOn ℝ 1 (fun q : ZoneParam => q.2.2.1) U :=
    contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hs_cd : ContDiffOn ℝ 1 (fun q : ZoneParam => q.2.2.2) U :=
    contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hspec : ∀ q ∈ U, ZoneOut ν q.1 (P q.1) q.2.1 c Z q.2.2.2 q.2.2.1 C₀ (u q) (p q) (X q) :=
    fun q hq => zoneSol_spec (hH q hq)
  have hΦ_cd : ContDiffOn ℝ 1 Φ U :=
    (zoneSol_contDiffOn hU ha_cd hP_cd hμ_cd hlam_cd hs_cd hu_cd hp_cd hH
      (fun q hq => (hspec q hq).1) (fun q hq => (hspec q hq).2.1)
      (fun q hq => (hspec q hq).2.2.1) (fun q hq => (hspec q hq).2.2.2.1)
      (fun q hq => (hspec q hq).2.2.2.2.1)).1
  -- Auxiliary: `κ` is `ContDiffOn ℝ 1` on `U`.
  let κ : ZoneParam → ℝ := fun q =>
    u q - q.2.2.1 * √(innerF (zA q.2.2.1 Z q.2.2.2)) / zA q.2.2.1 Z q.2.2.2
  have hκ_cd : ContDiffOn ℝ 1 κ U := by
    intro q hq
    have hnh := hU.mem_nhds hq
    have hA_cd : ContDiffAt ℝ 1 (fun q' : ZoneParam => zA q'.2.2.1 Z q'.2.2.2) q :=
      (contDiff_innerTheta.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp q
        ((hlam_cd.contDiffAt hnh).mul (contDiffAt_const.sub (hs_cd.contDiffAt hnh)))
    have hF_cd : ContDiffAt ℝ 1 (fun q' : ZoneParam => innerF (zA q'.2.2.1 Z q'.2.2.2)) q :=
      (contDiff_innerF.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp q hA_cd
    have hsq_cd : ContDiffAt ℝ 1 (fun q' : ZoneParam => √(innerF (zA q'.2.2.1 Z q'.2.2.2))) q :=
      hF_cd.sqrt (innerF_pos (innerTheta_pos _)).ne'
    exact ((hu_cd.contDiffAt hnh).sub
      (((hlam_cd.contDiffAt hnh).mul hsq_cd).div hA_cd (innerTheta_pos _).ne')).contDiffWithinAt
  -- Along any line `t ↦ q + t • v`, `D` satisfies the differentiated ODEs and boundary values.
  have hline_ode : ∀ {q v : ZoneParam}, q ∈ U →
      let P' := fderiv ℝ (fun q' : ZoneParam => P q'.1) q v
      let u' := fderiv ℝ u q v
      let p' := fderiv ℝ p q v
      let D : ℝ → Zone4 := fun η => if hη : η ∈ Icc (-Z) Z then fderiv ℝ Φ q v ⟨η, hη⟩ else 0
      (∀ η ∈ Icc (-Z) Z,
        HasDerivWithinAt (fun t => (D t).1) (D η).2.1 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.1)
          (zVarF ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.1 η)
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).1
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).2.1
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).2.2
            (D η).1 (D η).2.1 (D η).2.2.1) (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.1) (D η).2.2.2 (Icc (-Z) Z) η ∧
        HasDerivWithinAt (fun t => (D t).2.2.2)
          (zVarD ν q.1 (P q.1) q.2.1 c η ((X q).1 η) ((X q).2.1 η) ((X q).2.2.2 η)
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).1
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).2.1
            (zParD q.1 (P q.1) q.2.1 v.1 P' v.2.1).2.2
            (D η).1 (D η).2.1 (D η).2.2.2) (Icc (-Z) Z) η) ∧
      (D Z).1 = zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2 ∧
      (D Z).2.1 = -(u' * zA q.2.2.1 Z q.2.2.2 + u q * zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2) ∧
      (D Z).2.2.1 = 2 * (v.2.2.1 / q.2.2.1) ∧
      (D Z).2.2.2 = p' - (u' * zA q.2.2.1 Z q.2.2.2 + u q * zAD q.2.2.1 Z q.2.2.2 v.2.2.1 v.2.2.2) := by
    intro q v hq P' u' p' D
    have hnh := hU.mem_nhds hq
    have hcont : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ U := by
      have h0 : q + (0 : ℝ) • v ∈ U := by simpa using hq
      exact hcont.eventually (hU.mem_nhds h0)
    obtain ⟨ρ₀, hρ₀, hballU⟩ := Metric.eventually_nhds_iff.mp hevU
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add q.1
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) v.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add q.2.1
    have hd_lam : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) v.2.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) v.2.2.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add q.2.2.2
    have hd_P : HasDerivAt (fun t : ℝ => P (q + t • v).1) P' 0 :=
      hasDerivAt_zoneParam_line (hP_cd.contDiffAt hnh)
    have hd_u : HasDerivAt (fun t : ℝ => u (q + t • v)) u' 0 :=
      hasDerivAt_zoneParam_line (hu_cd.contDiffAt hnh)
    have hd_p : HasDerivAt (fun t : ℝ => p (q + t • v)) p' 0 :=
      hasDerivAt_zoneParam_line (hp_cd.contDiffAt hnh)
    obtain ⟨Φf, Φf₁, Θd, Θd₁, hder, hvar, hΦZ, hΦ₁Z, hΘZ, hΘ₁Z⟩ :=
      zone_param_deriv (r₀ := (0 : ℝ)) hρ₀
        (fun r hr => hH _ (hballU hr))
        (fun r hr => (hspec _ (hballU hr)).1)
        (fun r hr => (hspec _ (hballU hr)).2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.2.1)
        hd_a hd_P hd_μ hd_lam hd_s hd_u hd_p
    have hD_eq : ∀ η ∈ Icc (-Z) Z, D η = (Φf η, Φf₁ η, Θd η, Θd₁ η) := by
      intro η hη
      have hdΦ := hasDerivAt_zoneBcf_eval v (hΦ_cd.contDiffAt hnh) hη
      have hev_ev : (fun t : ℝ => Φ (q + t • v) ⟨η, hη⟩) =ᶠ[𝓝 (0 : ℝ)]
          fun t => ((X (q + t • v)).1 η, (X (q + t • v)).2.1 η,
            (X (q + t • v)).2.2.1 η, (X (q + t • v)).2.2.2 η) := by
        filter_upwards [hevU] with t ht
        exact zoneBcf_apply (zoneSol_continuousOn (hspec _ ht).1) ⟨η, hη⟩
      have hdΦ' := hdΦ.congr_of_eventuallyEq hev_ev.symm
      obtain ⟨e1, e2, e3, e4⟩ := hder η hη
      have heq := hdΦ'.unique (e1.prodMk (e2.prodMk (e3.prodMk e4)))
      simp only [D, hη, ↓reduceDIte]
      exact heq
    have hZ0 := (hH q hq).Z_pos
    have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
    have hq0 : q + (0 : ℝ) • v = q := by simp
    simp only [hq0] at hvar hΦZ hΦ₁Z hΘZ hΘ₁Z
    refine ⟨fun η hη => ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v1, v2, v3, v4⟩ := hvar η hη
      have e1 : EqOn (fun t => (D t).1) Φf (Icc (-Z) Z) := fun t ht => by dsimp only; rw [hD_eq t ht]
      have e2 : EqOn (fun t => (D t).2.1) Φf₁ (Icc (-Z) Z) := fun t ht => by dsimp only; rw [hD_eq t ht]
      have e3 : EqOn (fun t => (D t).2.2.1) Θd (Icc (-Z) Z) := fun t ht => by dsimp only; rw [hD_eq t ht]
      have e4 : EqOn (fun t => (D t).2.2.2) Θd₁ (Icc (-Z) Z) := fun t ht => by dsimp only; rw [hD_eq t ht]
      rw [hD_eq η hη]
      exact ⟨v1.hasDerivWithinAt.congr e1 (e1 hη), v2.hasDerivWithinAt.congr e2 (e2 hη),
        v3.hasDerivWithinAt.congr e3 (e3 hη), v4.hasDerivWithinAt.congr e4 (e4 hη)⟩
    · rw [hD_eq Z hZmem]; exact hΦZ
    · rw [hD_eq Z hZmem]; exact hΦ₁Z
    · rw [hD_eq Z hZmem]; exact hΘZ
    · rw [hD_eq Z hZmem]; exact hΘ₁Z
  -- Assemble all four conclusions of `zonev3_C1_abstract`.
  refine ⟨hΦ_cd, fun q hq => ?_, fun q hq v hv => ?_, fun q hq => ?_⟩
  · exact ⟨hspec q hq, zoneODE_contDiffOn (hH q hq).Z_pos (hspec q hq).1⟩
  · -- Coordinate directions `r ∈ {a, λ, s}`
    have hnh := hU.mem_nhds hq
    have hμ0 : v.2.1 = 0 := by rcases hv with rfl | rfl | rfl <;> rfl
    have hode := hline_ode hq (v := v)
    rw [hμ0] at hode
    refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2, fun η hη => ?_⟩
    have hcont : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ U := by
      have h0 : q + (0 : ℝ) • v ∈ U := by simpa using hq
      exact hcont.eventually (hU.mem_nhds h0)
    obtain ⟨ρ₀, hρ₀, hballU⟩ := Metric.eventually_nhds_iff.mp hevU
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add q.1
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) 0 0 := by
      simpa [hμ0] using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add q.2.1
    have hd_lam : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) v.2.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) v.2.2.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add q.2.2.2
    have hd_P : HasDerivAt (fun t : ℝ => P (q + t • v).1)
        (fderiv ℝ (fun q' : ZoneParam => P q'.1) q v) 0 :=
      hasDerivAt_zoneParam_line (hP_cd.contDiffAt hnh)
    have hd_κ : HasDerivAt (fun t : ℝ => κ (q + t • v)) (fderiv ℝ κ q v) 0 :=
      hasDerivAt_zoneParam_line (hκ_cd.contDiffAt hnh)
    have hd_p : HasDerivAt (fun t : ℝ => p (q + t • v)) (fderiv ℝ p q v) 0 :=
      hasDerivAt_zoneParam_line (hp_cd.contDiffAt hnh)
    have ha' : |v.1| ≤ 1 := by rcases hv with rfl | rfl | rfl <;> norm_num
    have hlam' : |v.2.2.1| ≤ 1 := by rcases hv with rfl | rfl | rfl <;> norm_num
    have hs' : |v.2.2.2| ≤ 1 := by rcases hv with rfl | rfl | rfl <;> norm_num
    have hP'_bd : |fderiv ℝ (fun q' : ZoneParam => P q'.1) q v| ≤ C₀ * P q.1 := by
      rcases hv with rfl | rfl | rfl
      · exact hP_bd q hq
      · have hconst : HasDerivAt (fun t : ℝ => P (q + t • ((0, 0, 1, 0) : ZoneParam)).1) 0 0 := by
          simpa using hasDerivAt_const (0 : ℝ) (P q.1)
        rw [hd_P.unique hconst, abs_zero]
        exact mul_nonneg (hH q hq).hC₀ (hH q hq).P_pos.le
      · have hconst : HasDerivAt (fun t : ℝ => P (q + t • ((0, 0, 0, 1) : ZoneParam)).1) 0 0 := by
          simpa using hasDerivAt_const (0 : ℝ) (P q.1)
        rw [hd_P.unique hconst, abs_zero]
        exact mul_nonneg (hH q hq).hC₀ (hH q hq).P_pos.le
    obtain ⟨hκb, hpb⟩ := hκ_als q hq v hv
    have hq0 : q + (0 : ℝ) • v = q := by simp
    obtain ⟨Φf, Φf₁, Θd, Θd₁, d1, d2, d3, d4, _, _, b1, b2, b3⟩ :=
      zone_C1 (r₀ := (0 : ℝ)) hρ₀
        (fun r hr => hH _ (hballU hr))
        (fun r hr => (hspec _ (hballU hr)).1)
        (fun r hr => (hspec _ (hballU hr)).2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.2.1)
        (by simpa [hq0] using hsm q hq) hd_a hd_P hd_μ hd_lam hd_s hd_κ hd_p
        ha' hlam' hs' (by simpa [hq0] using hP'_bd)
        (by simpa [hq0] using hκb) (by simpa [hq0] using hpb) η hη
    have hdΦ := hasDerivAt_zoneBcf_eval v (hΦ_cd.contDiffAt hnh) hη
    have hev_ev : (fun t : ℝ => Φ (q + t • v) ⟨η, hη⟩) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ((X (q + t • v)).1 η, (X (q + t • v)).2.1 η,
          (X (q + t • v)).2.2.1 η, (X (q + t • v)).2.2.2 η) := by
      filter_upwards [hevU] with t ht
      exact zoneBcf_apply (zoneSol_continuousOn (hspec _ ht).1) ⟨η, hη⟩
    have heq := (hdΦ.congr_of_eventuallyEq hev_ev.symm).unique
      (d1.prodMk (d2.prodMk (d3.prodMk d4)))
    simp only [hη, ↓reduceDIte, heq, hq0] at b1 b2 b3 ⊢
    exact ⟨b1, b2, b3⟩
  · -- `r = μ` direction: `v = (0, 1, 0, 0)`
    set v : ZoneParam := (0, 1, 0, 0)
    have hnh := hU.mem_nhds hq
    have hd_P : HasDerivAt (fun t : ℝ => P (q + t • v).1)
        (fderiv ℝ (fun q' : ZoneParam => P q'.1) q v) 0 :=
      hasDerivAt_zoneParam_line (hP_cd.contDiffAt hnh)
    have hP0' : fderiv ℝ (fun q' : ZoneParam => P q'.1) q v = 0 := by
      have hconst : HasDerivAt (fun t : ℝ => P (q + t • v).1) 0 0 := by
        simpa [v] using hasDerivAt_const (0 : ℝ) (P q.1)
      exact hd_P.unique hconst
    have hode := hline_ode hq (v := v)
    have hpar_eq : zParD q.1 (P q.1) q.2.1 0 0 1 = (0, 0, 1 / P q.1 ^ 2) := by
      have hPne : P q.1 ≠ 0 := (hH q hq).P_pos.ne'
      simp only [zParD, Prod.mk.injEq]
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hPne]; ring
    have hAD0 : zAD q.2.2.1 Z q.2.2.2 0 0 = 0 := by simp [zAD]
    have hode1 := hode.1
    simp only [v, hP0', hpar_eq] at hode1
    have hode21 := hode.2.1; simp only [v, hAD0] at hode21
    have hode22 := hode.2.2.1; simp only [v, hAD0, mul_zero, add_zero] at hode22
    have hode23 := hode.2.2.2.1; simp only [v, zero_div, mul_zero] at hode23
    have hode24 := hode.2.2.2.2; simp only [v, hAD0, mul_zero, add_zero] at hode24
    refine ⟨hode1, hode21, hode22, hode23, hode24, fun η hη => ?_⟩
    have hcont : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ U := by
      have h0 : q + (0 : ℝ) • v ∈ U := by simpa using hq
      exact hcont.eventually (hU.mem_nhds h0)
    obtain ⟨ρ₀, hρ₀, hballU⟩ := Metric.eventually_nhds_iff.mp hevU
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.1
    have hd_P0 : HasDerivAt (fun t : ℝ => P (q + t • v).1) 0 0 := by rwa [hP0'] at hd_P
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) 1 0 := by
      simpa [v] using (hasDerivAt_id' (0 : ℝ)).const_add q.2.1
    have hd_lam : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.2.2.2
    have hd_κ : HasDerivAt (fun t : ℝ => κ (q + t • v)) (fderiv ℝ κ q v) 0 :=
      hasDerivAt_zoneParam_line (hκ_cd.contDiffAt hnh)
    have hd_p : HasDerivAt (fun t : ℝ => p (q + t • v)) (fderiv ℝ p q v) 0 :=
      hasDerivAt_zoneParam_line (hp_cd.contDiffAt hnh)
    have hq0 : q + (0 : ℝ) • v = q := by simp
    obtain ⟨Φf, Φf₁, Θd, Θd₁, d1, d2, d3, d4, b1, b2, b3⟩ :=
      zone_C1_mu (r₀ := (0 : ℝ)) hρ₀
        (fun r hr => hH _ (hballU hr))
        (fun r hr => (hspec _ (hballU hr)).1)
        (fun r hr => (hspec _ (hballU hr)).2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.1)
        (fun r hr => (hspec _ (hballU hr)).2.2.2.2.1)
        (by simpa [hq0] using hsm q hq) hd_a hd_P0 hd_μ hd_lam hd_s hd_κ hd_p
        (by norm_num) (by simpa [hq0] using hκ_mu q hq) η hη
    have hdΦ := hasDerivAt_zoneBcf_eval v (hΦ_cd.contDiffAt hnh) hη
    have hev_ev : (fun t : ℝ => Φ (q + t • v) ⟨η, hη⟩) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ((X (q + t • v)).1 η, (X (q + t • v)).2.1 η,
          (X (q + t • v)).2.2.1 η, (X (q + t • v)).2.2.2 η) := by
      filter_upwards [hevU] with t ht
      exact zoneBcf_apply (zoneSol_continuousOn (hspec _ ht).1) ⟨η, hη⟩
    have heq := (hdΦ.congr_of_eventuallyEq hev_ev.symm).unique
      (d1.prodMk (d2.prodMk (d3.prodMk d4)))
    simp only [hη, ↓reduceDIte, heq, hq0] at b1 b2 b3 ⊢
    exact ⟨b1, b2, b3⟩

/-! ### Section 4: Concrete bridge to `hotSol`/`zoneAt` and complete concrete `zonev3:C1` -/

/-- Uniqueness of any two `HotRegionSol` solutions at the same parameters, including derivatives. -/
lemma hotRegionSol_unique_eq {ν a μ c₀ β lam s : ℝ} {f₁ f₁' w₁ w₁' f₂ f₂' w₂ w₂' : ℝ → ℝ}
    (hS₁ : HotRegionSol ν a μ c₀ β lam s f₁ f₁' w₁ w₁')
    (hS₂ : HotRegionSol ν a μ c₀ β lam s f₂ f₂' w₂ w₂') :
    ∀ x ≥ hotR c₀ β a, f₁ x = f₂ x ∧ f₁' x = f₂' x ∧ w₁ x = w₂ x ∧ w₁' x = w₂' x := by
  have huniq := hS₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2 f₁ f₁' w₁ w₁'
    hS₁.1 hS₁.2.1 hS₁.2.2.1 hS₁.2.2.2.2.2.2.2.1 hS₁.2.2.2.1 hS₁.2.2.2.2.1
  intro x hx
  have hf_eq : ∀ t ≥ hotR c₀ β a, f₁ t = f₂ t := fun t ht => (huniq t ht).1
  have hw_eq : ∀ t ≥ hotR c₀ β a, w₁ t = w₂ t := fun t ht => (huniq t ht).2
  have hf'_eq : f₁' x = f₂' x := by
    have h1 : HasDerivWithinAt f₁ (f₁' x) (Ici (hotR c₀ β a)) x := (hS₁.1 x hx).1.hasDerivWithinAt
    have h2 : HasDerivWithinAt f₁ (f₂' x) (Ici (hotR c₀ β a)) x :=
      (hS₂.1 x hx).1.hasDerivWithinAt.congr (fun t ht => hf_eq t (mem_Ici.mp ht)) (hf_eq x hx)
    rw [← h1.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx)),
      h2.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx))]
  have hw'_eq : w₁' x = w₂' x := by
    have h1 : HasDerivWithinAt w₁ (w₁' x) (Ici (hotR c₀ β a)) x :=
      (hS₁.1 x hx).2.2.1.hasDerivWithinAt
    have h2 : HasDerivWithinAt w₁ (w₂' x) (Ici (hotR c₀ β a)) x :=
      (hS₂.1 x hx).2.2.1.hasDerivWithinAt.congr (fun t ht => hw_eq t (mem_Ici.mp ht)) (hw_eq x hx)
    rw [← h1.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx)),
      h2.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx))]
  exact ⟨hf_eq x hx, hf'_eq, hw_eq x hx, hw'_eq⟩

/-- On `HotRegSet`, `hotSol` (`InputFamily.lean`) agrees with the canonical hot solution
`(hotCanF, hotCanF', hotCanW, hotCanW')` (`ProfileC1_6.lean`), and therefore `hotU = hotCanUPlus`
and `hotPp = hotCanPPlus`. -/
lemma hotSol_eq_hotCan {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ β ν) :
    (∀ x ≥ hotR c₀ β q.1,
      (hotSol C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).1 x = hotCanF C₀ c₀ β ν q x ∧
      (hotSol C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.1 x = hotCanF' C₀ c₀ β ν q x ∧
      (hotSol C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.1 x = hotCanW C₀ c₀ β ν q x ∧
      (hotSol C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2 x = hotCanW' C₀ c₀ β ν q x) ∧
    hotU C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2 = hotCanUPlus C₀ c₀ β ν q ∧
    hotPp C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2 = hotCanPPlus C₀ c₀ β ν q := by
  have heq := hotRegionSol_unique_eq (hotSol_spec hq) (hotCanSol_spec hq)
  obtain ⟨e1, e2, _, e4⟩ := heq (hotR c₀ β q.1) le_rfl
  refine ⟨heq, ?_, ?_⟩
  · unfold hotU hotCanUPlus; rw [e1, e2]
  · unfold hotPp hotCanPPlus; rw [e4]

/-- Local `ContDiffOn ℝ 1` extensions of both hot edge slopes `hotU` and `hotPp` around EVERY point
`q₀ ∈ HotRegSet C₀ c₀ β ν` (including boundary points). -/
lemma hotEdge_local_C1 {C₀ c₀ β ν : ℝ} {q₀ : HotParam} (hq₀ : q₀ ∈ HotRegSet C₀ c₀ β ν) :
    ∃ r > 0, ∃ u_loc p_loc : HotParam → ℝ,
      ContDiffOn ℝ 1 u_loc (ball q₀ r) ∧ ContDiffOn ℝ 1 p_loc (ball q₀ r) ∧
      (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
        u_loc q = hotU C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        p_loc q = hotPp C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨r₁, _, _, _, p_loc, uerr_loc, _, _, _, hr₁, _, _, _, hcd_p, hcd_uerr, _, _, hagree⟩ :=
    hotCan_local_C1 hq₀
  have hν0 : 0 < ν := by linarith [hq₀.2.1.1]
  have ha₀ : 0 < q₀.1 := by linarith [hq₀.facts.2.2.1]
  have hP₀ : 0 < Pstar q₀.1 := Pstar_pos ha₀
  have hlam₀ : 0 < q₀.2.2.1 := by linarith [(abs_le.mp hq₀.2.2.2.2.2.2.2.1).1]
  -- `u_+ = (u_+ - √q_+ + ε_+) + √q_+ - a * R / (2 * ν * P)`
  let u_loc : HotParam → ℝ := fun q =>
    uerr_loc q + √(hotq β q.2.2.1 q.2.2.2) - q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)
  have hq_cd_at : ContDiffAt ℝ 1 (fun q : HotParam => √(hotq β q.2.2.1 q.2.2.2)) q₀ := by
    have hA : ContDiffAt ℝ 1 (fun q : HotParam => hotA β q.2.2.1 q.2.2.2) q₀ :=
      (contDiff_innerTheta.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp q₀
        ((contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)).mul
          (contDiffAt_const.sub (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))))
    have hq_cd : ContDiffAt ℝ 1 (fun q : HotParam => hotq β q.2.2.1 q.2.2.2) q₀ :=
      (((contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)).pow 2).mul
        hA.neg.exp).div_const 2
    have hq_pos : 0 < hotq β q₀.2.2.1 q₀.2.2.2 := by
      unfold hotq; positivity
    exact hq_cd.sqrt hq_pos.ne'
  have hε_cd_at : ContDiffAt ℝ 1
      (fun q : HotParam => q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)) q₀ := by
    have hP_at : ContDiffAt ℝ 1 (fun q : HotParam => Pstar q.1) q₀ :=
      ((contDiffAt_Pstar ha₀).of_le (WithTop.coe_le_coe.mpr le_top)).comp q₀ contDiffAt_fst
    have hR_at : ContDiffAt ℝ 1 (fun q : HotParam => hotR c₀ β q.1) q₀ :=
      contDiffAt_const.add (contDiffAt_const.div hP_at hP₀.ne')
    exact (contDiffAt_fst.mul hR_at).div (contDiffAt_const.mul hP_at) (by positivity)
  have hu_at : ContDiffAt ℝ 1 u_loc q₀ :=
    ((hcd_uerr.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))).add hq_cd_at).sub hε_cd_at
  obtain ⟨U₀, hU₀_mem, hu_on⟩ := hu_at.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.mp hU₀_mem
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, hr, u_loc, p_loc, hu_on.mono ((ball_subset_ball (min_le_right _ _)).trans hr₂sub),
    hcd_p.mono (ball_subset_ball (min_le_left _ _)), fun q hq => ?_⟩
  have hqb1 : q ∈ ball q₀ r₁ := ball_subset_ball (min_le_left _ _) hq.1
  have hag := hagree q ⟨hqb1, hq.2⟩
  obtain ⟨-, hUeq, hPeq⟩ := hotSol_eq_hotCan hq.2
  refine ⟨?_, ?_⟩
  · show uerr_loc q + √(hotq β q.2.2.1 q.2.2.2) - q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1) =
      hotU C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [hag.2.2.2.2.1, hUeq, hotCanUPlusErr]
    ring
  · rw [hag.2.2.2.1, hPeq]

/-- Local `ContDiffOn ℝ 1` extension of `q ↦ zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2)`
to an open ball around EVERY point `q₀ ∈ HotRegSet C₀ c₀ β ν` (including boundary points). -/
theorem zoneAt_local_C1 {C₀ c₀ β ν : ℝ} {q₀ : HotParam} (hq₀ : q₀ ∈ HotRegSet C₀ c₀ β ν) :
    ∃ r > 0, ∃ Φ_loc : HotParam → (Icc (-cutZ β) (cutZ β) →ᵇ Zone4),
      ContDiffOn ℝ 1 Φ_loc (ball q₀ r) ∧
      ∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
        Φ_loc q = zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨r₁, hr₁, u_loc, p_loc, hcd_u, hcd_p, hagree_ep⟩ := hotEdge_local_C1 hq₀
  have H₀ := hq₀.zoneHyp
  have hX₀ := zoneAt_spec hq₀
  have ha₀ : 0 < q₀.1 := by linarith [hq₀.facts.2.2.1]
  have hP_at : ContDiffAt ℝ 1 (fun q : HotParam => Pstar q.1) q₀ :=
    ((contDiffAt_Pstar ha₀).of_le (WithTop.coe_le_coe.mpr le_top)).comp q₀ contDiffAt_fst
  have hnh₁ : ball q₀ r₁ ∈ 𝓝 q₀ := isOpen_ball.mem_nhds (mem_ball_self hr₁)
  have heq₀ := hagree_ep q₀ ⟨mem_ball_self hr₁, hq₀⟩
  obtain ⟨ρ, hρ, Φ_loc, hΦ_cd, _, huniq⟩ := zoneFlow_local_C1 (V := HotParam) H₀.Z_pos
    (a := fun q => q.1) (P := fun q => Pstar q.1) (μ := fun q => q.2.1)
    (lam := fun q => q.2.2.1) (s := fun q => q.2.2.2) (u := u_loc) (p := p_loc)
    contDiffAt_fst hP_at (contDiffAt_fst.comp q₀ contDiffAt_snd)
    (contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))
    (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))
    (hcd_u.contDiffAt hnh₁) (hcd_p.contDiffAt hnh₁) H₀.P_pos.ne' H₀.lam_pos
    hX₀.1 hX₀.2.1 (by rw [heq₀.1]; exact hX₀.2.2.1) hX₀.2.2.2.1
    (by rw [heq₀.1, heq₀.2]; exact hX₀.2.2.2.2.1)
  set r := min r₁ ρ
  have hr : 0 < r := lt_min hr₁ hρ
  refine ⟨r, hr, Φ_loc, hΦ_cd.mono (ball_subset_ball (min_le_right _ _)), fun q hq => ?_⟩
  have hqb1 : q ∈ ball q₀ r₁ := ball_subset_ball (min_le_left _ _) hq.1
  have hqb2 : q ∈ ball q₀ ρ := ball_subset_ball (min_le_right _ _) hq.1
  have heq := hagree_ep q ⟨hqb1, hq.2⟩
  have hXq := zoneAt_spec hq.2
  have Hq := hq.2.zoneHyp
  exact huniq q hqb2 (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2) hXq.1 hXq.2.1
    (by rw [heq.1]; exact hXq.2.2.1) hXq.2.2.2.1
    (by rw [heq.1, heq.2]; exact hXq.2.2.2.2.1) Hq.P_pos.ne'

/-- Global joint `ContDiffOn ℝ 1` of the composed middle solution `zoneAt` on ALL of `HotRegSet`
(and hence on open `HotRegInt`) into `Icc (-cutZ β) (cutZ β) →ᵇ Zone4`. -/
theorem zoneAt_contDiffOn (C₀ c₀ β ν : ℝ) :
    ContDiffOn ℝ 1
      (fun q : HotParam => zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2))
      (HotRegSet C₀ c₀ β ν) := by
  intro q₀ hq₀
  obtain ⟨r, hr, Φ_loc, hΦ_cd, hagree⟩ := zoneAt_local_C1 hq₀
  have hcd : ContDiffWithinAt ℝ 1 Φ_loc (HotRegSet C₀ c₀ β ν) q₀ :=
    (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt
  refine hcd.congr_of_eventuallyEq ?_ (hagree q₀ ⟨mem_ball_self hr, hq₀⟩).symm
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)), self_mem_nhdsWithin]
    with q hqb hqr
  exact (hagree q ⟨hqb, hqr⟩).symm

/-- Sharp Fréchet derivative bounds (and exact differentiated zone ODEs) for `zoneAt` at every
interior point `q ∈ HotRegInt C₀ c₀ β ν`, covering:
- `r ∈ {a, λ, s}` (any direction with `μ' = 0`, `|a'|, |λ'|, |s'| ≤ 1`),
- `r = μ` (any direction with `a' = λ' = s' = 0`, `|μ'| ≤ 1`), and
- general directions `|a'|, |μ'|, |λ'|, |s'| ≤ 1` when `μ ≤ 1/2`. -/
theorem zoneAt_fderiv_bounds_int {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegInt C₀ c₀ β ν) :
    let Φ : HotParam → (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) :=
      fun q' => zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)
    -- (a) `r ∈ {a, λ, s}` (and any direction with `v.2.1 = 0`, `|v.1|, |v.2.2.1|, |v.2.2.2| ≤ 1`)
    (∀ v : HotParam, |v.1| ≤ 1 → v.2.1 = 0 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
      ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
        let D := fderiv ℝ Φ q v ⟨η, hη⟩
        |D.1 - zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| +
          |D.2.1 - zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| ≤
          10000 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ^ 4 *
            thw (q.2.2.1 * (η - q.2.2.2)) ∧
        |D.2.2.1 - 2 * (v.2.2.1 / q.2.2.1)| ≤
          20 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ∧
        |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β)) ∧
    -- (b) `r = μ` (`v = (0, μ', 0, 0)` with `|μ'| ≤ 1`)
    (∀ μ' : ℝ, |μ'| ≤ 1 →
      ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
        let D := fderiv ℝ Φ q (0, μ', 0, 0) ⟨η, hη⟩
        |D.1| + |D.2.1| ≤
          1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1 * thw (q.2.2.1 * (η - q.2.2.2)) ∧
        |D.2.2.1| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1 ∧
        |D.2.2.2| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1) ∧
    -- (c) General direction `|a'|, |μ'|, |λ'|, |s'| ≤ 1` when `μ ≤ 1/2`
    (q.2.1 ≤ 1 / 2 → ∀ v : HotParam, |v.1| ≤ 1 → |v.2.1| ≤ 1 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
      ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
        let D := fderiv ℝ Φ q v ⟨η, hη⟩
        |D.1 - zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| +
          |D.2.1 - zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| ≤
          10000 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ^ 4 *
            thw (q.2.2.1 * (η - q.2.2.2)) ∧
        |D.2.2.1 - 2 * (v.2.2.1 / q.2.2.1)| ≤
          20 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ∧
        |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β)) := by
  intro Φ
  have hopen := isOpen_hotRegInt C₀ c₀ β ν
  have hsub := hotRegInt_subset_hotRegSet C₀ c₀ β ν
  have hΦ_at : ContDiffAt ℝ 1 Φ q :=
    ((zoneAt_contDiffOn C₀ c₀ β ν).mono hsub).contDiffAt (hopen.mem_nhds hq)
  -- Helper: along any line `t ↦ q + t • v`, the line stays in `HotRegSet` eventually, and
  -- `fderiv ℝ Φ q v ⟨η, hη⟩` equals the curve derivative at `0`.
  have hline_setup : ∀ v : HotParam,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HotReg C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2) ∧
      (∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
        HasDerivAt (fun t : ℝ =>
          ((zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).1 η,
           (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.1 η,
           (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.2.1 η,
           (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.2.2 η))
          (fderiv ℝ Φ q v ⟨η, hη⟩) 0) := by
    intro v
    have hcont : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have hevInt : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ HotRegInt C₀ c₀ β ν := by
      have h0 : q + (0 : ℝ) • v ∈ HotRegInt C₀ c₀ β ν := by simpa using hq
      exact hcont.eventually (hopen.mem_nhds h0)
    have hreg : ∀ᶠ t in 𝓝 (0 : ℝ),
        HotReg C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2 :=
      hevInt.mono fun t ht => hsub ht
    refine ⟨hreg, fun η hη => ?_⟩
    have hdΦ := hasDerivAt_zoneBcf_eval v hΦ_at hη
    have hev_ev : (fun t : ℝ => Φ (q + t • v) ⟨η, hη⟩) =ᶠ[𝓝 (0 : ℝ)] fun t =>
        ((zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).1 η,
         (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.1 η,
         (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.2.1 η,
         (zoneAt C₀ c₀ β ν (q + t • v).1 (q + t • v).2.1 (q + t • v).2.2.1 (q + t • v).2.2.2).2.2.2 η) := by
      filter_upwards [hreg] with t ht
      exact zoneBcf_apply (zoneSol_continuousOn (zoneAt_spec ht).1) ⟨η, hη⟩
    exact hdΦ.congr_of_eventuallyEq hev_ev.symm
  refine ⟨?_, ?_, ?_⟩
  · -- (a) `v.2.1 = 0`
    intro v ha' hμ0 hl' hs' η hη
    obtain ⟨hreg, hderΦ⟩ := hline_setup v
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add q.1
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) 0 0 := by
      simpa [hμ0] using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add q.2.1
    have hd_l : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) v.2.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) v.2.2.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add q.2.2.2
    obtain ⟨Φf, Φf₁, Θd, Θd₁, d1, d2, d3, d4, _, _, b1, b2, b3⟩ :=
      zoneAt_C1 hd_a hd_μ hd_l hd_s ha' hl' hs' hreg η hη
    have heq := (hderΦ η hη).unique (d1.prodMk (d2.prodMk (d3.prodMk d4)))
    have hq0 : q + (0 : ℝ) • v = q := by simp
    simp only [hq0] at b1 b2 b3
    simpa [heq] using And.intro b1 (And.intro b2 b3)
  · -- (b) `r = μ`
    intro μ' hμ' η hη
    set v : HotParam := (0, μ', 0, 0)
    obtain ⟨hreg, hderΦ⟩ := hline_setup v
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.1
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) μ' 0 := by
      simpa [v] using ((hasDerivAt_id' (0 : ℝ)).mul_const μ').const_add q.2.1
    have hd_l : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) 0 0 := by
      simpa [v] using hasDerivAt_const (0 : ℝ) q.2.2.2
    obtain ⟨Φf, Φf₁, Θd, Θd₁, d1, d2, d3, d4, b1, b2, b3⟩ :=
      zoneAt_C1_mu hd_a hd_μ hd_l hd_s hμ' hreg η hη
    have heq := (hderΦ η hη).unique (d1.prodMk (d2.prodMk (d3.prodMk d4)))
    have hq0 : q + (0 : ℝ) • v = q := by simp
    simp only [hq0] at b1 b2 b3
    simpa [v, heq] using And.intro b1 (And.intro b2 b3)
  · -- (c) General direction
    intro hμh v ha' hμ' hl' hs' η hη
    obtain ⟨hreg, hderΦ⟩ := hline_setup v
    have hd_a : HasDerivAt (fun t : ℝ => (q + t • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add q.1
    have hd_μ : HasDerivAt (fun t : ℝ => (q + t • v).2.1) v.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add q.2.1
    have hd_l : HasDerivAt (fun t : ℝ => (q + t • v).2.2.1) v.2.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add q.2.2.1
    have hd_s : HasDerivAt (fun t : ℝ => (q + t • v).2.2.2) v.2.2.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add q.2.2.2
    have hq0 : q + (0 : ℝ) • v = q := by simp
    obtain ⟨Φf, Φf₁, Θd, Θd₁, d1, d2, d3, d4, _, _, b1, b2, b3⟩ :=
      zoneAt_C1_gen hd_a hd_μ hd_l hd_s ha' hμ' hl' hs' (by simpa [hq0] using hμh) hreg η hη
    have heq := (hderΦ η hη).unique (d1.prodMk (d2.prodMk (d3.prodMk d4)))
    simp only [hq0] at b1 b2 b3
    simpa [heq] using And.intro b1 (And.intro b2 b3)

/-- Boundary-inclusive local `ContDiffOn ℝ 1` extension of `zoneAt` with sharp Fréchet derivative
bounds at EVERY point `q₀ ∈ HotRegSet C₀ c₀ β ν` (including boundary points, proved by density of
`HotRegInt` and continuity of `fderiv ℝ Φ_loc`). -/
theorem zoneAt_local_C1_with_bounds {C₀ c₀ β ν : ℝ} {q₀ : HotParam}
    (hq₀ : q₀ ∈ HotRegSet C₀ c₀ β ν) :
    ∃ r > 0, ∃ Φ_loc : HotParam → (Icc (-cutZ β) (cutZ β) →ᵇ Zone4),
      ContDiffOn ℝ 1 Φ_loc (ball q₀ r) ∧
      (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
        Φ_loc q = zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2)) ∧
      (∀ v : HotParam, |v.1| ≤ 1 → v.2.1 = 0 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
        ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
          let D := fderiv ℝ Φ_loc q₀ v ⟨η, hη⟩
          |D.1 - zPhi0 q₀.2.2.1 q₀.2.2.2 v.2.2.1 v.2.2.2 η| +
            |D.2.1 - zPhi01 q₀.2.2.1 q₀.2.2.2 v.2.2.1 v.2.2.2 η| ≤
            10000 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β) * cutZ β ^ 4 *
              thw (q₀.2.2.1 * (η - q₀.2.2.2)) ∧
          |D.2.2.1 - 2 * (v.2.2.1 / q₀.2.2.1)| ≤
            20 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β) * cutZ β ∧
          |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β)) ∧
      (∀ μ' : ℝ, |μ'| ≤ 1 →
        ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
          let D := fderiv ℝ Φ_loc q₀ (0, μ', 0, 0) ⟨η, hη⟩
          |D.1| + |D.2.1| ≤
            1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1 *
              thw (q₀.2.2.1 * (η - q₀.2.2.2)) ∧
          |D.2.2.1| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1 ∧
          |D.2.2.2| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1) := by
  obtain ⟨r, hr, Φ_loc, hΦ_cd, hagree⟩ := zoneAt_local_C1 hq₀
  refine ⟨r, hr, Φ_loc, hΦ_cd, hagree, ?_, ?_⟩
  · -- Transfer `r ∈ {a, λ, s}` bounds from `HotRegInt` by density + continuity of `fderiv ℝ Φ_loc`.
    intro v ha' hμ0 hl' hs' η hη
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      (hotRegSet_subset_closure_hotRegInt C₀ c₀ β ν hq₀)
    have hu_ball : ∀ᶠ n in atTop, u n ∈ ball q₀ r :=
      hu_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hopen := isOpen_hotRegInt C₀ c₀ β ν
    have hsub := hotRegInt_subset_hotRegSet C₀ c₀ β ν
    have hfd_cont : ContinuousAt (fderiv ℝ Φ_loc) q₀ :=
      (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt_fderiv one_ne_zero
    let ev : (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) →L[ℝ] Zone4 :=
      BoundedContinuousFunction.evalCLM ℝ ⟨η, hη⟩
    have hD_tend : Tendsto (fun n => fderiv ℝ Φ_loc (u n) v ⟨η, hη⟩) atTop
        (𝓝 (fderiv ℝ Φ_loc q₀ v ⟨η, hη⟩)) := by
      have hc : ContinuousAt (fun q => ev (fderiv ℝ Φ_loc q v)) q₀ :=
        ev.continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) v).continuous.continuousAt.comp
            hfd_cont)
      exact hc.tendsto.comp hu_tend
    have ha₀ : 0 < q₀.1 := by linarith [hq₀.facts.2.2.1]
    have hP₀ : 0 < Pstar q₀.1 := Pstar_pos ha₀
    have hl₀ : 0 < q₀.2.2.1 := by linarith [(abs_le.mp hq₀.2.2.2.2.2.2.2.1).1]
    have hc_a : ContinuousAt (fun q : HotParam => q.1) q₀ := continuousAt_fst
    have hc_l : ContinuousAt (fun q : HotParam => q.2.2.1) q₀ :=
      continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
    have hc_s : ContinuousAt (fun q : HotParam => q.2.2.2) q₀ :=
      continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
    have hc_P : ContinuousAt (fun q : HotParam => Pstar q.1) q₀ :=
      ((contDiffAt_Pstar ha₀).continuousAt).comp hc_a
    have hc_eps : ContinuousAt (fun q : HotParam => zEps q.1 (Pstar q.1) (cutZ β)) q₀ :=
      (hc_a.mul continuousAt_const).div hc_P hP₀.ne'
    have hc_thw : ContinuousAt (fun q : HotParam => thw (q.2.2.1 * (η - q.2.2.2))) q₀ := by
      have harg : ContinuousAt (fun q : HotParam => q.2.2.1 * (η - q.2.2.2)) q₀ :=
        hc_l.mul (continuousAt_const.sub hc_s)
      have hthw : Continuous thw :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_thw x).continuousAt
      exact hthw.continuousAt.comp harg
    have hc_th2 : ContinuousAt (fun q : HotParam => th2 (q.2.2.1 * (η - q.2.2.2))) q₀ := by
      have harg : ContinuousAt (fun q : HotParam => q.2.2.1 * (η - q.2.2.2)) q₀ :=
        hc_l.mul (continuousAt_const.sub hc_s)
      have hth2 : Continuous th2 :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_th2 x).continuousAt
      exact hth2.continuousAt.comp harg
    have hc_phi0 : ContinuousAt (fun q : HotParam => zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η) q₀ :=
      hc_thw.neg.mul ((continuousAt_const.mul (continuousAt_const.sub hc_s)).sub
        (hc_l.mul continuousAt_const))
    have hc_phi01 : ContinuousAt (fun q : HotParam => zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η) q₀ :=
      (continuousAt_const.mul hc_thw.neg).add
        ((hc_l.mul hc_th2).mul
          ((continuousAt_const.mul (continuousAt_const.sub hc_s)).sub (hc_l.mul continuousAt_const)))
    have hfd_eq : ∀ n, u n ∈ ball q₀ r →
        fderiv ℝ Φ_loc (u n) =
          fderiv ℝ (fun q' : HotParam =>
            zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)) (u n) := by
      intro n hnb
      have hnh : ball q₀ r ∩ HotRegInt C₀ c₀ β ν ∈ 𝓝 (u n) :=
        (isOpen_ball.inter hopen).mem_nhds ⟨hnb, hu_mem n⟩
      have hev : Φ_loc =ᶠ[𝓝 (u n)] (fun q' : HotParam =>
          zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)) :=
        Filter.mem_of_superset hnh fun q hq => hagree q ⟨hq.1, hsub hq.2⟩
      exact hev.fderiv_eq
    have hev_b : ∀ᶠ n in atTop,
        let D := fderiv ℝ Φ_loc (u n) v ⟨η, hη⟩
        |D.1 - zPhi0 (u n).2.2.1 (u n).2.2.2 v.2.2.1 v.2.2.2 η| +
          |D.2.1 - zPhi01 (u n).2.2.1 (u n).2.2.2 v.2.2.1 v.2.2.2 η| ≤
          10000 * (3 * 10 ^ 9 + 13) * zEps (u n).1 (Pstar (u n).1) (cutZ β) * cutZ β ^ 4 *
            thw ((u n).2.2.1 * (η - (u n).2.2.2)) ∧
        |D.2.2.1 - 2 * (v.2.2.1 / (u n).2.2.1)| ≤
          20 * (3 * 10 ^ 9 + 13) * zEps (u n).1 (Pstar (u n).1) (cutZ β) * cutZ β ∧
        |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps (u n).1 (Pstar (u n).1) (cutZ β) := by
      filter_upwards [hu_ball] with n hnb
      rw [hfd_eq n hnb]
      exact (zoneAt_fderiv_bounds_int (hu_mem n)).1 v ha' hμ0 hl' hs' η hη
    refine ⟨?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto
        ((((continuous_fst.continuousAt.tendsto.comp hD_tend).sub (hc_phi0.tendsto.comp hu_tend)).abs).add
          ((((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hD_tend).sub
            (hc_phi01.tendsto.comp hu_tend)).abs))
        (((tendsto_const_nhds.mul (hc_eps.tendsto.comp hu_tend)).mul tendsto_const_nhds).mul
          (hc_thw.tendsto.comp hu_tend))
        (hev_b.mono fun _ h => h.1)
    · exact le_of_tendsto_of_tendsto
        ((((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
          hD_tend).sub (tendsto_const_nhds.mul
            (tendsto_const_nhds.div (hc_l.tendsto.comp hu_tend) hl₀.ne'))).abs)
        ((tendsto_const_nhds.mul (hc_eps.tendsto.comp hu_tend)).mul tendsto_const_nhds)
        (hev_b.mono fun _ h => h.2.1)
    · exact le_of_tendsto_of_tendsto
        (((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
          hD_tend).abs)
        (tendsto_const_nhds.mul (hc_eps.tendsto.comp hu_tend))
        (hev_b.mono fun _ h => h.2.2)
  · -- Transfer `r = μ` bounds from `HotRegInt` by density + continuity of `fderiv ℝ Φ_loc`.
    intro μ' hμ' η hη
    set v : HotParam := (0, μ', 0, 0)
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      (hotRegSet_subset_closure_hotRegInt C₀ c₀ β ν hq₀)
    have hu_ball : ∀ᶠ n in atTop, u n ∈ ball q₀ r :=
      hu_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hopen := isOpen_hotRegInt C₀ c₀ β ν
    have hsub := hotRegInt_subset_hotRegSet C₀ c₀ β ν
    have hfd_cont : ContinuousAt (fderiv ℝ Φ_loc) q₀ :=
      (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt_fderiv one_ne_zero
    let ev : (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) →L[ℝ] Zone4 :=
      BoundedContinuousFunction.evalCLM ℝ ⟨η, hη⟩
    have hD_tend : Tendsto (fun n => fderiv ℝ Φ_loc (u n) v ⟨η, hη⟩) atTop
        (𝓝 (fderiv ℝ Φ_loc q₀ v ⟨η, hη⟩)) := by
      have hc : ContinuousAt (fun q => ev (fderiv ℝ Φ_loc q v)) q₀ :=
        ev.continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) v).continuous.continuousAt.comp
            hfd_cont)
      exact hc.tendsto.comp hu_tend
    have ha₀ : 0 < q₀.1 := by linarith [hq₀.facts.2.2.1]
    have hP₀ : 0 < Pstar q₀.1 := Pstar_pos ha₀
    have hc_a : ContinuousAt (fun q : HotParam => q.1) q₀ := continuousAt_fst
    have hc_l : ContinuousAt (fun q : HotParam => q.2.2.1) q₀ :=
      continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
    have hc_s : ContinuousAt (fun q : HotParam => q.2.2.2) q₀ :=
      continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
    have hc_P : ContinuousAt (fun q : HotParam => Pstar q.1) q₀ :=
      ((contDiffAt_Pstar ha₀).continuousAt).comp hc_a
    have hc_thw : ContinuousAt (fun q : HotParam => thw (q.2.2.1 * (η - q.2.2.2))) q₀ := by
      have harg : ContinuousAt (fun q : HotParam => q.2.2.1 * (η - q.2.2.2)) q₀ :=
        hc_l.mul (continuousAt_const.sub hc_s)
      have hthw : Continuous thw :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_thw x).continuousAt
      exact hthw.continuousAt.comp harg
    have hfd_eq : ∀ n, u n ∈ ball q₀ r →
        fderiv ℝ Φ_loc (u n) =
          fderiv ℝ (fun q' : HotParam =>
            zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)) (u n) := by
      intro n hnb
      have hnh : ball q₀ r ∩ HotRegInt C₀ c₀ β ν ∈ 𝓝 (u n) :=
        (isOpen_ball.inter hopen).mem_nhds ⟨hnb, hu_mem n⟩
      have hev : Φ_loc =ᶠ[𝓝 (u n)] (fun q' : HotParam =>
          zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)) :=
        Filter.mem_of_superset hnh fun q hq => hagree q ⟨hq.1, hsub hq.2⟩
      exact hev.fderiv_eq
    have hev_b : ∀ᶠ n in atTop,
        let D := fderiv ℝ Φ_loc (u n) v ⟨η, hη⟩
        |D.1| + |D.2.1| ≤
          1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (u n).1 *
            thw ((u n).2.2.1 * (η - (u n).2.2.2)) ∧
        |D.2.2.1| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (u n).1 ∧
        |D.2.2.2| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (u n).1 := by
      filter_upwards [hu_ball] with n hnb
      rw [hfd_eq n hnb]
      exact (zoneAt_fderiv_bounds_int (hu_mem n)).2.1 μ' hμ' η hη
    refine ⟨?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto
        (((continuous_fst.continuousAt.tendsto.comp hD_tend).abs).add
          (((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hD_tend).abs))
        ((tendsto_const_nhds.div (hc_P.tendsto.comp hu_tend) hP₀.ne').mul
          (hc_thw.tendsto.comp hu_tend))
        (hev_b.mono fun _ h => h.1)
    · exact le_of_tendsto_of_tendsto
        (((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
          hD_tend).abs)
        (tendsto_const_nhds.div (hc_P.tendsto.comp hu_tend) hP₀.ne')
        (hev_b.mono fun _ h => h.2.1)
    · exact le_of_tendsto_of_tendsto
        (((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
          hD_tend).abs)
        (tendsto_const_nhds.div (hc_P.tendsto.comp hu_tend) hP₀.ne')
        (hev_b.mono fun _ h => h.2.2)

/-- **Complete concrete Lemma `zonev3:C1` for the composed hot+middle family `zoneAt`**
(`paper.txt` lines 1829–1850, with zero differentiated-ODE hypotheses):
For every `C₀, c₀, β, ν`, the canonical reaction-zone solution map `zoneAt C₀ c₀ β ν` on
`HotRegSet C₀ c₀ β ν`:
1. Satisfies `ZoneOut` and is **`C^∞` in `η`** on `[-cutZ β, cutZ β]` at every `q ∈ HotRegSet`;
2. Is **globally jointly `ContDiffOn ℝ 1`** on `HotRegSet` (and on open `HotRegInt`) into
   `Icc (-cutZ β) (cutZ β) →ᵇ Zone4`;
3. At every interior point `q ∈ HotRegInt`, its Fréchet derivative satisfies ALL sharp
   `zonev3:f-C1`, `zonev3:d-C1`, `r = μ`, and general-direction bounds uniformly on `[-Z, Z]`;
4. At every point `q₀ ∈ HotRegSet` (including boundary points), it admits a local `ContDiffOn ℝ 1`
   extension `Φ_loc` on an open ball `ball q₀ r` obeying the same sharp Fréchet derivative bounds. -/
theorem zonev3_C1 (C₀ c₀ β ν : ℝ) :
    let Φ : HotParam → (Icc (-cutZ β) (cutZ β) →ᵇ Zone4) :=
      fun q => zoneBcf (cutZ β) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2)
    -- (1) Existence, `ZoneOut`, and `C^∞` in `η` on `[-Z, Z]`
    (∀ q ∈ HotRegSet C₀ c₀ β ν,
      ZoneOut ν q.1 (Pstar q.1) q.2.1 c₀ (cutZ β) q.2.2.2 q.2.2.1 (3 * 10 ^ 9)
        (hotU C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2)
        (hotPp C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2)
        (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).1 (Icc (-cutZ β) (cutZ β)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.1 (Icc (-cutZ β) (cutZ β)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.1 (Icc (-cutZ β) (cutZ β)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (zoneAt C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2 (Icc (-cutZ β) (cutZ β))) ∧
    -- (2) Global joint `ContDiffOn ℝ 1` on `HotRegSet` into `Icc (-Z) Z →ᵇ Zone4`
    ContDiffOn ℝ 1 Φ (HotRegSet C₀ c₀ β ν) ∧
    -- (3) Sharp Fréchet derivative bounds on open `HotRegInt`
    (∀ q ∈ HotRegInt C₀ c₀ β ν,
      (∀ v : HotParam, |v.1| ≤ 1 → v.2.1 = 0 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
        ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
          let D := fderiv ℝ Φ q v ⟨η, hη⟩
          |D.1 - zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| +
            |D.2.1 - zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| ≤
            10000 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ^ 4 *
              thw (q.2.2.1 * (η - q.2.2.2)) ∧
          |D.2.2.1 - 2 * (v.2.2.1 / q.2.2.1)| ≤
            20 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ∧
          |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β)) ∧
      (∀ μ' : ℝ, |μ'| ≤ 1 →
        ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
          let D := fderiv ℝ Φ q (0, μ', 0, 0) ⟨η, hη⟩
          |D.1| + |D.2.1| ≤
            1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1 * thw (q.2.2.1 * (η - q.2.2.2)) ∧
          |D.2.2.1| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1 ∧
          |D.2.2.2| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q.1) ∧
      (q.2.1 ≤ 1 / 2 → ∀ v : HotParam, |v.1| ≤ 1 → |v.2.1| ≤ 1 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
        ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
          let D := fderiv ℝ Φ q v ⟨η, hη⟩
          |D.1 - zPhi0 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| +
            |D.2.1 - zPhi01 q.2.2.1 q.2.2.2 v.2.2.1 v.2.2.2 η| ≤
            10000 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ^ 4 *
              thw (q.2.2.1 * (η - q.2.2.2)) ∧
          |D.2.2.1 - 2 * (v.2.2.1 / q.2.2.1)| ≤
            20 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β) * cutZ β ∧
          |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q.1 (Pstar q.1) (cutZ β))) ∧
    -- (4) Boundary-inclusive local `ContDiffOn ℝ 1` extension & sharp bounds at every `q₀ ∈ HotRegSet`
    (∀ q₀ ∈ HotRegSet C₀ c₀ β ν,
      ∃ r > 0, ∃ Φ_loc : HotParam → (Icc (-cutZ β) (cutZ β) →ᵇ Zone4),
        ContDiffOn ℝ 1 Φ_loc (ball q₀ r) ∧
        (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν, Φ_loc q = Φ q) ∧
        (∀ v : HotParam, |v.1| ≤ 1 → v.2.1 = 0 → |v.2.2.1| ≤ 1 → |v.2.2.2| ≤ 1 →
          ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
            let D := fderiv ℝ Φ_loc q₀ v ⟨η, hη⟩
            |D.1 - zPhi0 q₀.2.2.1 q₀.2.2.2 v.2.2.1 v.2.2.2 η| +
              |D.2.1 - zPhi01 q₀.2.2.1 q₀.2.2.2 v.2.2.1 v.2.2.2 η| ≤
              10000 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β) * cutZ β ^ 4 *
                thw (q₀.2.2.1 * (η - q₀.2.2.2)) ∧
            |D.2.2.1 - 2 * (v.2.2.1 / q₀.2.2.1)| ≤
              20 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β) * cutZ β ∧
            |D.2.2.2| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps q₀.1 (Pstar q₀.1) (cutZ β)) ∧
        (∀ μ' : ℝ, |μ'| ≤ 1 →
          ∀ η (hη : η ∈ Icc (-cutZ β) (cutZ β)),
            let D := fderiv ℝ Φ_loc q₀ (0, μ', 0, 0) ⟨η, hη⟩
            |D.1| + |D.2.1| ≤
              1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1 *
                thw (q₀.2.2.1 * (η - q₀.2.2.2)) ∧
            |D.2.2.1| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1 ∧
            |D.2.2.2| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar q₀.1)) := by
  refine ⟨fun q hq => ?_, zoneAt_contDiffOn C₀ c₀ β ν,
    fun q hq => zoneAt_fderiv_bounds_int hq, fun q₀ hq₀ => zoneAt_local_C1_with_bounds hq₀⟩
  exact ⟨zoneAt_spec hq, zoneODE_contDiffOn hq.zoneHyp.Z_pos (zoneAt_spec hq).1⟩

end ThermoBlowup.ProfileC1
