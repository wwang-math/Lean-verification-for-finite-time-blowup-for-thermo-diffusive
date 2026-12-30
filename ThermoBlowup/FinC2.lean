/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 2): **C2 (`fimiv7:cutprepared`, SEAMS S2 & S8)**

Unconditional proof of `fimiv7_cutprepared_final_statement ν ρ C χ` (`FinStmt1.lean`,
paper line 26535), combining:
1. `extendH_bridge`: global `C¹` affine extension of `y.h` outside `[s₀, S]` so `y'.cVel ν s`
   equals `y.cVelWithin ν s₀ S s` on ALL of `Icc s₀ S` (including endpoints `s₀` and `S`),
   hence `DynCold.cutResPaperU/V` of `y'` agrees identically with `y.cutResU'/V'` on `Icc s₀ S`.
2. `cutres_quartic_envelope_chart`: uniform quartic envelope
   `|cutResPaperU| + |cutResPaperV| ≤ Ncut.eval a * P^4 * (1 + x)^4` for `x ≥ 0`, extracted
   directly from `DynCutSmall.cutres_fixed_time` and `cutres_M_le`.
3. `fimiv7_cutprepared_final`: full proof of `fimiv7_cutprepared_final_statement` (producing
   `Ncut : PosPoly` and `CutResSmallOn'`: prepared smallness `≤ P^{-H'}`, `IsPrepFinite`, and
   uniform quartic envelope) using `DynCutPrepared.fimiv7_cutprepared_chart` with the enlarged
   scale `Nδ' = Nδ * (Nn + 1)` and `Cm = 1`.
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynStmtR8
import ThermoBlowup.DynCutPrepared

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-! ### 1. Global `C¹` affine extension of `y.h` outside `[s₀, s₁]` -/

private noncomputable def affineExtC (s₀ s₁ : ℝ) (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < s₀ then f s₀ + f' s₀ * (t - s₀)
  else if t ≤ s₁ then f t
  else f s₁ + f' s₁ * (t - s₁)

private lemma affineExtC_eq_on {s₀ s₁ : ℝ} {f f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    affineExtC s₀ s₁ f f' t = f t := by
  have hnot : ¬(t < s₀) := not_lt.mpr ht.1
  simp only [affineExtC, hnot, ht.2, ↓reduceIte]

private lemma affineExtC_hasDerivAt_on {s₀ s₁ : ℝ} {f : ℝ → ℝ} (hs : s₀ < s₁)
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁)) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    HasDerivAt (affineExtC s₀ s₁ f (derivWithin f (Icc s₀ s₁)))
      (derivWithin f (Icc s₀ s₁) t) t := by
  set f' := derivWithin f (Icc s₀ s₁)
  set g := affineExtC s₀ s₁ f f'
  have hfd : ∀ r ∈ Icc s₀ s₁, HasDerivWithinAt f (f' r) (Icc s₀ s₁) r := fun r hr =>
    (hf.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  rcases ht.1.eq_or_lt with rfl | hgt0
  · have hleft : HasDerivWithinAt g (f' s₀) (Iic s₀) s₀ := by
      have haff : HasDerivWithinAt (fun r => f s₀ + f' s₀ * (r - s₀)) (f' s₀) (Iic s₀) s₀ := by
        have h := ((((hasDerivAt_id' s₀).sub_const s₀).const_mul (f' s₀)).const_add (f s₀)).hasDerivWithinAt
          (s := Iic s₀)
        exact h.congr_deriv (by ring)
      refine haff.congr (fun r hr => ?_) (by simp [g, affineExtC, hs.le])
      have hr' : r ≤ s₀ := hr
      rcases hr'.eq_or_lt with rfl | hlt
      · simp [g, affineExtC, hs.le]
      · simp only [g, affineExtC, hlt, ↓reduceIte]
    have hright : HasDerivWithinAt g (f' s₀) (Ici s₀) s₀ := by
      have h1 : HasDerivWithinAt f (f' s₀) (Ici s₀) s₀ :=
        (hfd s₀ (left_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs)
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsGE hs) fun r hr => affineExtC_eq_on hr)
        (affineExtC_eq_on (left_mem_Icc.mpr hs.le))
    rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic s₀ ∪ Ici s₀ from Iic_union_Ici.symm]
    exact hleft.union hright
  · rcases ht.2.eq_or_lt with rfl | hlt1
    · have hleft : HasDerivWithinAt g (f' t) (Iic t) t := by
        have h1 : HasDerivWithinAt f (f' t) (Iic t) t :=
          (hfd t (right_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hs)
        exact h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhdsLE hs) fun r hr => affineExtC_eq_on hr)
          (affineExtC_eq_on (right_mem_Icc.mpr hs.le))
      have hright : HasDerivWithinAt g (f' t) (Ici t) t := by
        have haff : HasDerivWithinAt (fun r => f t + f' t * (r - t)) (f' t) (Ici t) t := by
          have h := ((((hasDerivAt_id' t).sub_const t).const_mul (f' t)).const_add (f t)).hasDerivWithinAt
            (s := Ici t)
          exact h.congr_deriv (by ring)
        refine haff.congr (fun r hr => ?_) (by simp [g, affineExtC, not_lt.mpr hs.le])
        have hr' : t ≤ r := hr
        rcases hr'.eq_or_lt with rfl | hgt
        · simp [g, affineExtC, not_lt.mpr hs.le]
        · have hnot0 : ¬(r < s₀) := not_lt.mpr (le_trans hs.le hr')
          have hnot1 : ¬(r ≤ t) := not_le.mpr hgt
          simp only [g, affineExtC, hnot0, hnot1, ↓reduceIte]
      rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic t ∪ Ici t from Iic_union_Ici.symm]
      exact hleft.union hright
    · have h1 : HasDerivAt f (f' t) t :=
        (hfd t ⟨hgt0.le, hlt1.le⟩).hasDerivAt (Icc_mem_nhds hgt0 hlt1)
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun r hr =>
          affineExtC_eq_on (Ioo_subset_Icc_self hr))

/-- Global `C¹` affine extension of `y.h` outside `[s₀, s₁]` (public helper matching
`DynStmtR8.ChartTraj.extendH`). -/
noncomputable def extendH (y : ChartTraj) (s₀ s₁ : ℝ) : ChartTraj where
  β := y.β
  K := y.K
  h := affineExtC s₀ s₁ y.h (derivWithin y.h (Icc s₀ s₁))
  k := y.k
  τ := y.τ

lemma extendH_state_eq {y : ChartTraj} {s₀ s₁ s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (extendH y s₀ s₁).state s = y.state s := by
  unfold ChartTraj.state extendH
  simp only [affineExtC_eq_on hs]

lemma extendH_cVel_eq {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (extendH y s₀ s₁).cVel ν s = y.cVelWithin ν s₀ s₁ s := by
  unfold ChartTraj.cVel ChartTraj.cVelWithin ChartTraj.cVelOn
  have hd : deriv (extendH y s₀ s₁).h s = derivWithin y.h (Icc s₀ s₁) s :=
    (affineExtC_hasDerivAt_on hctx.s₀_lt_s₁ hctx.contDiff_h hs).deriv
  rw [extendH_state_eq hs, hd]; rfl

lemma extendH_cutResU_eq {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) (x : ℝ) :
    y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x =
      DynCold.cutResPaperU ν ρ χ F T (extendH y s₀ s₁) s x := by
  have hc := extendH_cVel_eq hctx hs
  have hst := extendH_state_eq (y := y) hs
  unfold ChartTraj.cutResU' DynCold.cutResPaperU
  simp only [← hc, hst, nonlinExpOnlyU, DynCold.nexpU, lawRemLhU, DynCold.lawLhU,
    DynCold.rGeoU, ChartState.mu]
  have hβ1 : (y.state s).β = y.β s := rfl
  have hβ2 : (extendH y s₀ s₁).β s = y.β s := rfl
  rw [hβ1, hβ2]
  ring

lemma extendH_cutResV_eq {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) (x : ℝ) :
    y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x =
      DynCold.cutResPaperV ν ρ χ F T (extendH y s₀ s₁) s x := by
  have hc := extendH_cVel_eq hctx hs
  have hst := extendH_state_eq (y := y) hs
  unfold ChartTraj.cutResV' DynCold.cutResPaperV
  simp only [← hc, hst, nonlinExpOnlyV, DynCold.nexpV, lawRemLhV, DynCold.lawLhV,
    DynCold.rGeoV, refF0V, DynCold.yh_eq]
  have hβ1 : (y.state s).β = y.β s := rfl
  have hβ2 : (extendH y s₀ s₁).β s = y.β s := rfl
  have hh2 : (extendH y s₀ s₁).h s = y.h s := affineExtC_eq_on hs
  rw [hβ1, hβ2, hh2]
  ring

lemma extendH_toDynCold {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    DynCold.ChartCtx ν ρ F₀ T₀ τmax F T (extendH y s₀ s₁) s₀ s₁ where
  sol := hctx.sol
  even_F := hctx.even_F
  even_T := hctx.even_T
  nonneg_T := hctx.nonneg_T
  τ_mem := hctx.τ_mem
  cont_β := hctx.cont_β
  cont_K := hctx.cont_K
  cont_h := hctx.cont_h.congr (fun _ hs => affineExtC_eq_on hs)
  cont_τ := hctx.cont_τ
  dβ := fun s hs => by
    rw [extendH_state_eq (Ioo_subset_Icc_self hs)]
    exact (hctx.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dK := fun s hs => by
    rw [extendH_state_eq (Ioo_subset_Icc_self hs)]
    exact (hctx.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dτ := fun s hs => by
    rw [extendH_state_eq (Ioo_subset_Icc_self hs)]
    exact (hctx.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dh := fun _ hs =>
    (affineExtC_hasDerivAt_on hctx.s₀_lt_s₁ hctx.contDiff_h
      (Ioo_subset_Icc_self hs)).differentiableAt

lemma extendH_chartGaugeH1 {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hH1 : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁) :
    ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng (extendH y s₀ s₁) s₀ s₁ := by
  intro s hs
  have horig := hH1 s hs
  have hcvel := extendH_cVel_eq hctx hs
  have hst := extendH_state_eq (y := y) hs
  have hβ : (extendH y s₀ s₁).β s = y.β s := rfl
  have hh : (extendH y s₀ s₁).h s = y.h s := affineExtC_eq_on hs
  refine ⟨horig.1, horig.2.1,
    by simpa only [hst] using horig.2.2.1,
    by simpa only [hst, hβ] using horig.2.2.2.1,
    by simpa only [hst, hβ, hh, hcvel] using horig.2.2.2.2⟩

/-! ### 2. Uniform quartic envelope of `cutResPaperU/V` from `DynCutSmall` -/

set_option maxHeartbeats 4000000 in
/-- Uniform quartic polynomial envelope `|cutResPaperU| + |cutResPaperV| ≤ Ncut(a) P² (1 + x)⁴`
on `x ≥ 0` (matching the internal bound of `DynCold.cutresv6_small_chart`). -/
theorem cutres_quartic_envelope_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nhin Nfin : PosPoly)
    {R Cm Cst Jf Kh Kg : ℝ} (hR : 0 < R) (hCm : 0 ≤ Cm) (hCst : 0 < Cst) (hJf : 0 ≤ Jf)
    (hKh : 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) (hKg : Kh < Kg)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ (Nres : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
            √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
          (y.state s).rawZv ν ρ T x ≤
            Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
          (y.state s).fullFuel ν ρ F x ≤
            Cst * (y.state s).a ν *
              (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
              (y.state s).P ν ^ (-Jf) /
              (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
              √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
              (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Nhin.eval ((y.state s₀).a ν) *
              (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) *
              (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
              (Cst * (y.state s₀).a ν *
                (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 *
                (y.state s₀).P ν ^ (-Jf) /
                (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) *
                √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ≥ 0,
          |DynCold.cutResPaperU ν ρ χ F T y s x| + |DynCold.cutResPaperV ν ρ χ F T y s x| ≤
            Nres.eval ((y.state s).a ν) * (y.state s).P ν ^ 2 * (1 + x) ^ 4 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (show 1 < ρ by omega))
  have hKh66 : 66 + 20 * pExp ρ ≤ Kh := by linarith
  obtain ⟨Nt, _, βt, hβt1, htemp⟩ := DynCold.hottempgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin
    (R := R) (Kh := Kh) (Kg := Kg) (Cm := Cm) (CF := Cst) (J := Jf) (q := 0) hR hKh66 hKg hCm
    hCst.le hJf le_rfl
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := DynCold.hot_potential_chart_cut hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := 4 * R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨Nf, βf, hβf1, hfuelg⟩ := DynCold.hotfuelgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hCp0 hJf
  obtain ⟨βk, hβk1, hcore⟩ := DynCold.hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hJf 0
  obtain ⟨_, βb, hβb1, hbasic⟩ := DynCold.chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR
    (Kc := 21) le_rfl (192 * Kg)
  obtain ⟨βe, hfarenv⟩ := DynCold.ref_far_envelopes
  obtain ⟨βsm, hsmooth⟩ := refProfile_contDiff canonColdFamily
  obtain ⟨S₁, hS₁0, hSχ1⟩ := DynCold.physCutoff_deriv_bounded hχ
  obtain ⟨hχ2c, S₂, hS₂0, hSχ2⟩ := DynCold.physCutoff_deriv2_bounded hχ
  obtain ⟨Nres, hNres⟩ := DynCold.cutres_envelope Nf Nt (R := R) (S₁ := S₁) (S₂ := S₂) (Cst := Cst)
    (Cm := Cm) (Cp := Cp) hR.le hS₁0 hS₂0 hCm
  obtain ⟨βc, hβc1, hscal⟩ := DynCold.chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng
    (|βe| + |βsm| + 1)
  set βstar : ℝ := |βt| + |βp| + |βf| + |βk| + |βb| + |βc| + 18
  have hs_t : βt ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βt, abs_nonneg βp, abs_nonneg βf, abs_nonneg βk, abs_nonneg βb, abs_nonneg βc]
  have hs_p : βp ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βp, abs_nonneg βt, abs_nonneg βf, abs_nonneg βk, abs_nonneg βb, abs_nonneg βc]
  have hs_f : βf ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βf, abs_nonneg βt, abs_nonneg βp, abs_nonneg βk, abs_nonneg βb, abs_nonneg βc]
  have hs_k : βk ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βk, abs_nonneg βt, abs_nonneg βp, abs_nonneg βf, abs_nonneg βb, abs_nonneg βc]
  have hs_b : βb ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βb, abs_nonneg βt, abs_nonneg βp, abs_nonneg βf, abs_nonneg βk, abs_nonneg βc]
  have hs_c : βc ≤ βstar := by
    dsimp only [βstar]; linarith [le_abs_self βc, abs_nonneg βt, abs_nonneg βp, abs_nonneg βf, abs_nonneg βk, abs_nonneg βb]
  refine ⟨Nres, βstar, by
    dsimp only [βstar]; linarith [abs_nonneg βt, abs_nonneg βp, abs_nonneg βf, abs_nonneg βk, abs_nonneg βb, abs_nonneg βc], ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ _hs01 hβs₀ hctx hH1 htv hfv hhin1 hhin2 hfin
  have hΞe : ∀ t : ℝ, 4 * R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ R :=
    fun _ => mul_div_assoc _ _ _
  have hΞe2 : ∀ t : ℝ, 2 * R / (y.state t).lam ρ = 2 * (y.state t).Xi ρ R :=
    fun _ => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  have hscals := hscal F₀ T₀ F T τmax y s₀ s₁ (hs_c.trans hβs₀) hctx hH1
  have htempc := htemp F₀ T₀ F T τmax y s₀ s₁ (hs_t.trans hβs₀) hctx hH1 htv hfv hhin1 hhin2
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨Fc, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (htv t ht x hx).2
    have hδ1' : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := hδ1
    have hΔpos' : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := hΔpos
    have h50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hδ0 : 0 ≤ Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  have hpot1 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * R / (y.state t).lam ρ),
      profEvalE ν (y.β t) x * Real.exp ((y.state t).rawZv ν ρ T x +
        lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) ≤
        Cp * (y.state t).P ν ^ 2 := by
    intro t ht x hx
    have h := (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) 1 zero_le_one le_rfl).2
    rwa [one_mul] at h
  have hfuelc := hfuelg F₀ T₀ F T τmax y s₀ s₁ (hs_f.trans hβs₀) hctx hH1
    (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
    (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  obtain ⟨-, -, -, -, -, heps, -, -, -, hrefs, -, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ (hs_k.trans hβs₀) hctx hH1
      (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
      (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  intro s hs
  obtain ⟨Fc, hΔpos, _, hδ1, hlam0, hlam, hD, _, _⟩ := hbas s hs
  obtain ⟨hDβ, _, _, hh1, hb1, hc1, he0, _, _, _, _⟩ := hscals s hs
  have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := Fc.cf.ha
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have ha0 : (0 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := Fc.cf.hPb
  have hP1 : (1 : ℝ) ≤ (y.state s).P ν := by linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hlogP : Real.log ((y.state s).P ν) ≤ (y.state s).a ν := Fc.cf.hlogP
  have hP4 : ((y.state s).a ν) ^ 4 / 384 ≤ (y.state s).P ν := Pstar_ge_pow4 (a := (y.state s).a ν) ha1
  obtain ⟨-, -, hg2, haP⟩ := DynCold.cut_scalar_facts (Kc := 21) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
    (Real.log_nonneg hP1) (by norm_num) Fc.hbigK (by linarith) hKg.le hD
  have hδ1' : Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := hδ1
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
    mul_nonneg (Nδ.eval_nonneg ha0) hΔpos'.le
  have hΞdef : (y.state s).Xi ρ R = R / (y.state s).lam ρ := rfl
  have hΞ4 : 4 ≤ (y.state s).Xi ρ R := by rw [hΞdef, le_div_iff₀ hlam0]; linarith
  obtain ⟨-, -, -, hbh1, hbhg⟩ := hfacts s hs
  have hbh1' : 1 ≤ cutPoint Kh ((y.state s).P ν) := hbh1
  have hbhg' : cutPoint Kh ((y.state s).P ν) ≤ cutPoint Kg ((y.state s).P ν) := hbhg
  have hg2' : cutPoint Kg ((y.state s).P ν) ≤ 2 := hg2
  obtain ⟨-, ht_far, -⟩ := htempc s hs
  have hKf0 : 0 ≤ 50 * Cst * ((y.state s).a ν) := by positivity
  have hKu0 : 0 ≤ 2 * Nf.eval ((y.state s).a ν) := mul_nonneg (by norm_num) (Nf.eval_nonneg ha0)
  have hKw0 : 0 ≤ Nt.eval ((y.state s).a ν) := Nt.eval_nonneg ha0
  have hβe : βe ≤ y.β s := by linarith [le_abs_self βe, abs_nonneg βsm]
  have hβsm : βsm ≤ y.β s := by linarith [le_abs_self βsm, abs_nonneg βe]
  obtain ⟨⟨hμ0, hμa, -, -, -⟩, hfar_pt⟩ := hfarenv (y.β s) hβe ν hνI
  obtain ⟨cF, cF', cW, cW'⟩ := hsmooth (y.β s) hβsm ν hνI
  have hcF : Continuous (Dyn.profF ν (y.β s)) := cF.continuous
  have hcF' : Continuous (Dyn.profF' ν (y.β s)) := cF'.continuous
  have hcW : Continuous (Dyn.profW ν (y.β s)) := cW.continuous
  have hcW' : Continuous (Dyn.profW' ν (y.β s)) := cW'.continuous
  have hτm := hctx.τ_mem s hs
  have hFc : Continuous (fun X => F (y.τ s) X) :=
    hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id) (fun X => ⟨hτm, mem_univ _⟩)
  have hTc : Continuous (fun X => T (y.τ s) X) :=
    hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) (fun X => ⟨hτm, mem_univ _⟩)
  have hZuc : Continuous ((y.state s).rawZu ν ρ F) :=
    (continuous_const.mul (hFc.comp (continuous_const.mul continuous_id))).sub hcF
  have hZvc : Continuous ((y.state s).rawZv ν ρ T) :=
    ((continuous_const.mul ((hTc.comp (continuous_const.mul continuous_id)).sub continuous_const)).sub hcW).add
      continuous_const
  have mQ : Measurable (fun z : ℝ => lawQB ρ ((y.state s).B ρ) z) := by unfold lawQB; fun_prop
  have hSdU : ∃ S' : ℝ → ℝ, Measurable S' ∧ ∀ x, (y.state s).Xi ρ R ≤ x → S' x = refSdotU ν (y.β s) x :=
    DynCold.exists_measurable_param_deriv (g := fun β' x => Dyn.profF ν β' x) (β := y.β s)
      (fun n => (hsmooth (y.β s + 1 / ((n : ℝ) + 1)) (by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith) ν hνI).1.continuous) hcF
      (fun x hx => by obtain ⟨-, -, -, -, ⟨fd, hfd, -⟩, -, -, -⟩ := hfar_pt x (by linarith); exact ⟨fd, hfd⟩)
  have hSdV : ∃ S' : ℝ → ℝ, Measurable S' ∧ ∀ x, (y.state s).Xi ρ R ≤ x → S' x = refSdotV ν (y.β s) x :=
    DynCold.exists_measurable_param_deriv (g := fun β' x => Dyn.profW ν β' x) (β := y.β s)
      (fun n => (hsmooth (y.β s + 1 / ((n : ℝ) + 1)) (by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith) ν hνI).2.2.1.continuous) hcW
      (fun x hx => by obtain ⟨-, -, -, -, -, ⟨wd, hwd, -⟩, -, -⟩ := hfar_pt x (by linarith); exact ⟨wd, hwd⟩)
  have hεabs : |(y.state s).eps ν ρ| ≤ 1 := heps s hs
  have he1 : (y.state s).speedE ν ρ ≤ 1 := by
    have h1 : 0 ≤ Real.exp (2 * y.h s) * refMu ν (y.β s) := mul_nonneg (Real.exp_pos _).le hμ0.le
    have h2 : (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) ≤ 1 := (abs_le.mp hεabs).2
    linarith
  have hfu : ∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ R),
      |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤
        Nf.eval ((y.state s).a ν) *
          (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-Jf - 1) *
          (x ^ (5 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (7 / 2 : ℝ)) :=
    fun x hx => (hfuelc s hs x ⟨hx.1, hx.2.trans_eq (hΞe2 s).symm⟩).2.1
  have hann : ∀ x ∈ Icc ((y.state s).Xi ρ R) (2 * (y.state s).Xi ρ R),
      |(y.state s).rawZu ν ρ F x| ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      0 ≤ Dyn.profF ν (y.β s) x ∧
      Dyn.profF ν (y.β s) x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      0 ≤ Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ∧
      Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      (y.state s).rawZv ν ρ T x ≤ 2 ∧ |(y.state s).rawZv ν ρ T x| ≤ (Cm + 2) * (1 + x) ∧
      |deriv ((y.state s).rawZu ν ρ F) x| ≤ 2 * Nf.eval ((y.state s).a ν) * (1 + x) ^ 4 ∧
      |deriv ((y.state s).rawZv ν ρ T) x| ≤ Nt.eval ((y.state s).a ν) * (1 + x) ^ 4 ∧
      0 ≤ profEvalE ν (y.β s) x ∧ profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
        lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
        Cp * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp (χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x +
        lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x)) ≤
        Cp * (y.state s).P ν ^ 2 ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x) := by
    intro x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx.1
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hxh : cutPoint Kh ((y.state s).P ν) ≤ x := by linarith [hbhg', hg2', hx4]
    have hxg : cutPoint Kg ((y.state s).P ν) ≤ x := by linarith [hg2', hx4]
    have hx4Ξ : x ≤ 4 * (y.state s).Xi ρ R := by linarith [hx.2]
    have hmem4 : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R) := ⟨hxh, hx4Ξ⟩
    have hmem4' : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * R / (y.state s).lam ρ) :=
      ⟨hxh, hx4Ξ.trans_eq (hΞe s).symm⟩
    obtain ⟨hF0, hFb⟩ := hfv s hs x hmem4
    obtain ⟨hvlo, hvhi⟩ := htv s hs x hmem4
    have hv2x := hv2 s hs x hmem4
    have hpotθ := hpotc s hs x hmem4' hv2x
    have hQ0 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) := by
      have h := (hpotθ 0 le_rfl zero_le_one).1; rwa [zero_mul, add_zero] at h
    have hQ1 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) := by
      have h := (hpotθ 1 zero_le_one le_rfl).1; rwa [one_mul] at h
    obtain ⟨c0, c1⟩ := hχ.2.2.1 ((y.state s).lam ρ * x)
    obtain ⟨hQ2, hP2⟩ := hpotθ (χ ((y.state s).lam ρ * x)) c0 c1
    have e3 : 2 * (y.state s).Xi ρ R = 2 * R * (1 / (y.state s).lam ρ) := by rw [hΞdef]; ring
    obtain ⟨-, hf0, hfb, -, hE⟩ := hrefs s hs x hxg (hx.2.trans_eq e3)
    have hfb' : refF canonK canonK' ν (y.β s) x ≤
        Cst * (y.state s).a ν *
          (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-Jf) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
          √(cutPoint Kh ((y.state s).P ν) / x) :=
      hfb.trans_eq (hbar s hs x hx0)
    have hE' : 1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x := hE
    have hbarsq := DynCold.barrier_le_sq hCst.le ha0 hδ0 hδ1' hP1 hJf hQ0 hx0 hE' hxh
    have hf0' : 0 ≤ Dyn.profF ν (y.β s) x := hf0
    have hfb'' : Dyn.profF ν (y.β s) x ≤
        Cst * (y.state s).a ν *
          (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-Jf) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
          √(cutPoint Kh ((y.state s).P ν) / x) := hfb'
    have hsum : Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x = (y.state s).fullFuel ν ρ F x :=
      DynCold.fullFuel_eq ν ρ F y s x
    have hZuabs : |(y.state s).rawZu ν ρ F x| ≤
        Cst * (y.state s).a ν *
          (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-Jf) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
          √(cutPoint Kh ((y.state s).P ν) / x) := by
      rw [abs_le]; constructor <;> linarith
    obtain ⟨-, hvabs⟩ := DynCold.temp_value_abs hCm hδ0 hδ1' hbh1' hx0 hvlo hvhi
    have hdu := DynCold.fuel_grad_le_poly (Nf.eval_nonneg ha0) hδ0 hδ1' hP1 hJf ha0 haP hx1
      (hfu x ⟨hxg, hx.2⟩)
    have hca : cutPoint Kh ((y.state s).P ν) + 2 / ((y.state s).a ν) ≤ x := by
      have : 2 / ((y.state s).a ν) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith [hbhg', hg2', hx4]
    have hdv := DynCold.temp_grad_le_poly (Nt.eval_nonneg ha0) hδ1' hx1 (ht_far x ⟨hca, hx.2⟩)
    obtain ⟨-, -, -, -, -, -, -, hE6⟩ := hfar_pt x (by linarith)
    have hE6' : profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 :=
      hE6.trans (div_le_self (by positivity) (one_le_pow₀ hx1))
    exact ⟨hZuabs.trans hbarsq, hf0', hfb''.trans hbarsq, by rw [hsum]; exact hF0,
      by rw [hsum]; exact hFb.trans hbarsq, hv2x, hvabs, hdu, hdv, (Real.exp_pos _).le, hE6',
      hpot1 s hs x hmem4', hP2, hQ1, hQ2⟩
  have hfarx : ∀ x, (y.state s).Xi ρ R ≤ x →
      |y.cVel ν s * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * (y.state s).b *
          Dyn.profF ν (y.β s) x + ((y.state s).speedE ν ρ * Dyn.profF ν (y.β s) x -
          (y.state s).speedE ν ρ * refSdotU ν (y.β s) x)| ≤ 100010 * (1 + x) ^ 4 ∧
      |y.cVel ν s * refFaV ν (y.β s) x + ((y.state s).speedE ν ρ * refF0V ν (y.β s) x +
          (y.state s).eps ν ρ * (Dyn.profW ν (y.β s) x - calW (y.β s)) -
          (y.state s).speedE ν ρ * refSdotV ν (y.β s) x) -
          2 * (y.state s).eps ν ρ * y.h s| ≤ 600 * (1 + x) ^ 4 := by
    intro x hx
    obtain ⟨hfpos, hPf, hFaU, hFaV, ⟨fd, hfd, hfdb⟩, ⟨wd, hwd, hwdb⟩, hWc, -⟩ := hfar_pt x (by linarith)
    have hSU : refSdotU ν (y.β s) x = y.β s * fd := by
      show y.β s * deriv (fun β' => Dyn.profF ν β' x) (y.β s) = _; rw [hfd.deriv]
    have hSV : refSdotV ν (y.β s) x = y.β s * wd := by
      show y.β s * deriv (fun β' => Dyn.profW ν β' x) (y.β s) = _; rw [hwd.deriv]
    exact DynCold.far_reference_real (a := (y.state s).a ν) (P := (y.state s).P ν) (by linarith)
      hc1 hb1 hh1 he0 he1 hεabs hμ0.le hμa haP hP1 hfpos.le hPf hFaU hFaV
      (by rw [hSU]; exact hfdb) (by rw [hSV]; exact hwdb) hWc
  obtain ⟨-, -, hzero_pos, hbound⟩ := DynCold.cutres_fixed_time (ν := ν) (lam := (y.state s).lam ρ)
    (R := R) (L := R / 4) (Ξ := (y.state s).Xi ρ R) (P := (y.state s).P ν)
    (c := y.cVel ν s) (μ := refMu ν (y.β s)) (b := (y.state s).b)
    (e := (y.state s).speedE ν ρ) (ε := (y.state s).eps ν ρ) (h := y.h s)
    (S₁ := S₁) (S₂ := S₂) (Kf := 50 * Cst * ((y.state s).a ν)) (Kv := Cm + 2)
    (Ku := 2 * Nf.eval ((y.state s).a ν)) (Kw := Nt.eval ((y.state s).a ν)) (Cp := Cp)
    (Mu := 100010) (Mv := 600) (χ := χ) (χ1 := deriv χ) (χ2 := deriv (deriv χ))
    (Zu := (y.state s).rawZu ν ρ F) (Zv := (y.state s).rawZv ν ρ T)
    (DZu := deriv ((y.state s).rawZu ν ρ F)) (DZv := deriv ((y.state s).rawZv ν ρ T))
    (E := profEvalE ν (y.β s)) (f := Dyn.profF ν (y.β s)) (yh := (y.state s).yh ν)
    (Q := fun z => lawQB ρ ((y.state s).B ρ) z) (FaU := refFaU ν (y.β s)) (FaV := refFaV ν (y.β s))
    (F0V := refF0V ν (y.β s)) (SdU := refSdotU ν (y.β s)) (SdV := refSdotV ν (y.β s))
    (Wc := fun x => Dyn.profW ν (y.β s) x - calW (y.β s))
    hν1 hν2.le hR hlam0 hlam hΞdef hΞ4 hKf0 (by linarith) hKu0 hKw0 hCp0
    hχ.2.2.1 (fun X hX => DynCold.physCutoff_derivs_inner hχ hX)
    (fun X hX => DynCold.physCutoff_derivs_outer hχ hX) hSχ1 hSχ2
    hχ.1.continuous.measurable (hχ.1.continuous_deriv (by simp)).measurable hχ2c.measurable
    hZuc.measurable hZvc.measurable (measurable_deriv _) (measurable_deriv _)
    (Real.continuous_exp.comp hcW).measurable hcF.measurable
    (hcW.sub continuous_const).measurable mQ (continuous_id.mul hcF').neg.measurable
    ((continuous_id.mul hcW').neg.sub continuous_const).measurable measurable_const
    (hcW.sub continuous_const).measurable hSdU hSdV hann hfarx
  have hMle := DynCold.cutres_M_le (R := R) (S₁ := S₁) (S₂ := S₂) (Cst := Cst) (Cm := Cm) (Cp := Cp)
    (a := (y.state s).a ν) (nf := Nf.eval ((y.state s).a ν)) (nt := Nt.eval ((y.state s).a ν))
    (P := (y.state s).P ν) (N := Nres.eval ((y.state s).a ν))
    hR.le hS₁0 hS₂0 hCst.le hCm hCp0 ha0 (Nf.eval_nonneg ha0) (Nt.eval_nonneg ha0) hP1
    (hNres ((y.state s).a ν) ha1)
  intro x hx0
  rcases lt_or_ge x ((y.state s).Xi ρ R) with hxlt | hxge
  · have hin : |(y.state s).lam ρ * x| < R := by
      rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
      have h1 : (y.state s).lam ρ * x < (y.state s).lam ρ * (y.state s).Xi ρ R :=
        mul_lt_mul_of_pos_left hxlt hlam0
      have h2 : (y.state s).lam ρ * (y.state s).Xi ρ R = R := by
        rw [hΞdef]; field_simp [hlam0.ne']
      linarith
    obtain ⟨c1, c2, c3⟩ := DynCold.physCutoff_derivs_inner hχ hin
    have hzu : DynCold.cutResPaperU ν ρ χ F T y s x = 0 := by
      unfold DynCold.cutResPaperU DynCold.nexpU DynCold.lawLhU ChartState.cutVu ChartState.cutVv
      rw [c1, c2, c3]; ring
    have hzv : DynCold.cutResPaperV ν ρ χ F T y s x = 0 := by
      unfold DynCold.cutResPaperV DynCold.nexpV DynCold.lawLhV ChartState.cutVu ChartState.cutVv
      rw [c1, c2, c3]; ring
    rw [hzu, hzv, abs_zero, add_zero]
    exact mul_nonneg (mul_nonneg (Nres.eval_nonneg ha0) (sq_nonneg _)) (by positivity)
  · exact (hbound x hxge).trans (mul_le_mul_of_nonneg_right hMle (by positivity))

/-! ### 3. C2: Repaired Lemma `fimiv7:cutprepared` (SEAMS S2 & S8, paper line 26535) -/

set_option maxHeartbeats 1600000 in
/-- **C2 (`fimiv7:cutprepared`, SEAMS S2 & S8, paper line 26535)** — unconditional proof of
`fimiv7_cutprepared_final_statement ν ρ C χ` delivering `CutResSmallOn'` (prepared norm
`≤ P^{-H'}`, `IsPrepFinite`, and uniform quartic envelope `|cutResU'| + |cutResV'| ≤ Ncut(a) P^4 (1+x)^4`). -/
theorem fimiv7_cutprepared_final (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    fimiv7_cutprepared_final_statement ν ρ C χ := by
  intro hν1 hν2 hρ _hpL hKh hχ M₀ Ng Nδ Nn Ngi Cstar S0 Ccap H' hCstar _hS0 _hCcap hH'
  -- Enlarge `Nδ` to `Nδ' = Nδ * (Nn + 1)` so `Cm = 1` absorbs `Nn.eval a` cleanly!
  set Nδ' : PosPoly := Nδ.mul (Nn.add (PosPoly.const 1 one_pos))
  have hH_nn : 0 ≤ C.H := by linarith only [C.hH]
  have hKin_nn : 0 ≤ C.Kin := by
    have h1 : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
    linarith only [h1, C.hKhg, C.hKin_gt_Kg]
  have hJf_nn : 0 ≤ C.Jf := le_trans hH_nn C.hJf
  obtain ⟨β₁, hβ₁, hprep⟩ := DynCold.fimiv7_cutprepared_chart hν1 hν2 hρ C.hKminus_pos C.hKmp
    M₀ Ng Nδ' Ngi Ngi C.hR_pos zero_le_one hCstar hJf_nn hKh C.hKhg hχ hH_nn C.hJsp hKin_nn hH'.le
  obtain ⟨Ncut, β₂, hβ₂, henv⟩ := cutres_quartic_envelope_chart hν1 hν2 hρ C.hKminus_pos C.hKmp
    M₀ Ng Nδ' Ngi Ngi C.hR_pos zero_le_one hCstar hJf_nn hKh C.hKhg hχ
  obtain ⟨β₃, hβ₃⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, hS₄⟩ := steady_profile_family canonColdFamily
  set βstar : ℝ := max (max β₁ β₂) (max (max β₃ β₄) (|innerC0| + 2))
  have hβstar1 : 1 < βstar := lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Ncut, βstar, hβstar1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hG _hH2 hhot hinit
  have hβ1_le : β₁ ≤ y.β s₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ2_le : β₂ ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ3_le : β₃ ≤ y.β s₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀
  have hβ4_le : β₄ ≤ y.β s₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀
  have hβc0_le : |innerC0| + 2 ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀
  -- Build global `C¹` affine extension `y'` of `y.h`
  set y' : ChartTraj := extendH y s₀ S
  have hctx' : DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y' s₀ S := extendH_toDynCold hctx
  have hG' : ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y' s₀ S := extendH_chartGaugeH1 hctx hG
  have hst : ∀ s ∈ Icc s₀ S, y'.state s = y.state s := fun _ hs => extendH_state_eq hs
  have hy'β : ∀ s, y'.β s = y.β s := fun _ => rfl
  have hs0_mem : s₀ ∈ Icc s₀ S := left_mem_Icc.mpr hctx.s₀_lt_s₁.le
  have hmono' : ∀ s ∈ Icc s₀ S, y'.β s₀ ≤ y'.β s := by
    have hβ0_pos : 0 < y'.β s₀ := by rw [hy'β]; linarith only [hβstar1, hβ₀]
    exact DynCold.beta_mono hctx' hβ0_pos (fun s hs => (hG' s hs).2.2.1)
  have hmono : ∀ s ∈ Icc s₀ S, y.β s₀ ≤ y.β s := fun s hs => by
    simpa only [hy'β] using hmono' s hs
  have hCF : ∀ s ∈ Icc s₀ S, ColdFacts canonK canonK' ν 7 (y.β s) := fun s hs =>
    hβ₃ (y.β s) (hβ3_le.trans (hmono s hs)) ν ⟨hν1, hν2.le⟩
  -- Helper: `δ ≤ δ'` and `Nn(a) * δ ≤ δ'` at any `s ∈ [s₀, S]`
  have hδ_rel : ∀ s ∈ Icc s₀ S,
      let a := (y.state s).a ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      0 ≤ a ∧ 0 ≤ Δ ∧
      Nδ.eval a * Δ ≤ Nδ'.eval a * Δ ∧
      Nn.eval a * (Nδ.eval a * Δ) ≤ Nδ'.eval a * Δ := by
    intro s hs
    have ha0 : 0 ≤ (y.state s).a ν := by have h50 : (50000 : ℝ) ≤ (y.state s).a ν := (hCF s hs).ha; linarith only [h50]
    have hβpos : 0 < y.β s := by linarith only [(hCF s hs).hβ]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_pos_of_pos hβpos _).le
    have hNn0 : 0 ≤ Nn.eval ((y.state s).a ν) := Nn.eval_nonneg ha0
    have hNδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) := Nδ.eval_nonneg ha0
    have hNδ'_eq : Nδ'.eval ((y.state s).a ν) = Nδ.eval ((y.state s).a ν) * (Nn.eval ((y.state s).a ν) + 1) := by
      simp only [Nδ', PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    refine ⟨ha0, hΔ0, ?_, ?_⟩
    · rw [hNδ'_eq]
      have h1 : Nδ.eval ((y.state s).a ν) ≤ Nδ.eval ((y.state s).a ν) * (Nn.eval ((y.state s).a ν) + 1) :=
        le_mul_of_one_le_right hNδ0 (by linarith only [hNn0])
      exact mul_le_mul_of_nonneg_right h1 hΔ0
    · rw [hNδ'_eq]
      have h1 : Nn.eval ((y.state s).a ν) * Nδ.eval ((y.state s).a ν) ≤
          Nδ.eval ((y.state s).a ν) * (Nn.eval ((y.state s).a ν) + 1) := by nlinarith only [hNδ0]
      have h2 := mul_le_mul_of_nonneg_right h1 hΔ0
      linarith only [h2]
  -- Translate value and initial derivative hypotheses to `y'` with `Nδ'` and `Cm = 1`
  have htv' : ∀ s ∈ Icc s₀ S, ∀ x ∈ Icc (cutPoint C.Kh ((y'.state s).P ν)) (4 * (y'.state s).Xi ρ C.R),
      -(1 * (Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s)) *
        √(x / cutPoint C.Kh ((y'.state s).P ν))) ≤ (y'.state s).rawZv ν ρ T x ∧
      (y'.state s).rawZv ν ρ T x ≤
        Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s) *
          (2 - √(cutPoint C.Kh ((y'.state s).P ν) / x)) := by
    intro s hs x hx
    rw [hst s hs] at hx ⊢
    rw [hy'β s]
    obtain ⟨_, _, hδle, hNnδ⟩ := hδ_rel s hs
    obtain ⟨_, _, hlo, hhi⟩ := hhot s hs x hx
    have hbh_pos : 0 < cutPoint C.Kh ((y.state s).P ν) := by
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF s hs).hPb
      have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
      have hlogP : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg (by linarith only [hP8])
      have hKh0 : 0 ≤ C.Kh := by linarith only [C.hKh, C.hKf]
      have hc0 : |innerC0| < (y.state s).P ν := by
        have hPβ : y.β s ≤ (y.state s).P ν := (hCF s hs).hPβ; linarith only [hPβ, hmono s hs, hβc0_le]
      have h1 : -(y.state s).P ν < C.Kh * Real.log ((y.state s).P ν) - innerC0 := by
        have := mul_nonneg hKh0 hlogP; linarith only [this, hc0, le_abs_self innerC0]
      unfold cutPoint
      have h2 : -1 < (C.Kh * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν := by
        rw [lt_div_iff₀ hP0]; linarith only [h1]
      linarith only [h2]
    have hx_pos : 0 < x := lt_of_lt_of_le hbh_pos hx.1
    have h2sub : 0 ≤ 2 - √(cutPoint C.Kh ((y.state s).P ν) / x) := by
      have hdiv : cutPoint C.Kh ((y.state s).P ν) / x ≤ 1 := (div_le_one hx_pos).mpr hx.1
      have hsq : √(cutPoint C.Kh ((y.state s).P ν) / x) ≤ 1 := by
        calc √(cutPoint C.Kh ((y.state s).P ν) / x) ≤ √1 := Real.sqrt_le_sqrt hdiv
          _ = 1 := Real.sqrt_one
      linarith only [hsq]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hNnδ (Real.sqrt_nonneg (x / cutPoint C.Kh ((y.state s).P ν)))
      linarith only [hlo, h1]
    · exact hhi.trans (mul_le_mul_of_nonneg_right hδle h2sub)
  have hfv' : ∀ s ∈ Icc s₀ S, ∀ x ∈ Icc (cutPoint C.Kh ((y'.state s).P ν)) (4 * (y'.state s).Xi ρ C.R),
      0 ≤ (y'.state s).fullFuel ν ρ F x ∧
      (y'.state s).fullFuel ν ρ F x ≤
        Cstar * (y'.state s).a ν *
          (Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s)) ^ 2 *
          (y'.state s).P ν ^ (-C.Jf) /
          (profEvalE ν (y'.β s) x * Real.exp (lawQB ρ ((y'.state s).B ρ) ((y'.state s).yh ν x))) *
          √(cutPoint C.Kh ((y'.state s).P ν) / x) := by
    intro s hs x hx
    rw [hst s hs] at hx ⊢
    rw [hy'β s]
    obtain ⟨ha0, hΔ0, hδle, _⟩ := hδ_rel s hs
    obtain ⟨hf0, hfb, _, _⟩ := hhot s hs x hx
    refine ⟨hf0, hfb.trans ?_⟩
    have hsq : (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 ≤
        (Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0) hδle 2
    have hP0 : 0 < (y.state s).P ν := by have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF s hs).hPb; linarith only [hP8]
    have hE0_nn : 0 ≤ (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)))⁻¹ := by
      unfold profEvalE; positivity
    have h1 : Cstar * (y.state s).a ν *
          (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-C.Jf) *
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)))⁻¹ *
          √(cutPoint C.Kh ((y.state s).P ν) / x) ≤
        Cstar * (y.state s).a ν *
          (Nδ'.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
          (y.state s).P ν ^ (-C.Jf) *
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)))⁻¹ *
          √(cutPoint C.Kh ((y.state s).P ν) / x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (mul_nonneg hCstar.le ha0))
            (Real.rpow_nonneg hP0.le _))
          hE0_nn)
        (Real.sqrt_nonneg _)
    simpa only [div_eq_mul_inv] using h1
  -- Initial differentiability of `rawZv` and `fullFuel` at `s₀` from `hF₀, hT₀ : ContDiff ℝ 1` + `SteadyProfile`
  have hF0_diff : Differentiable ℝ (F (y.τ s₀)) := by
    have hτm := hctx.τ_mem s₀ hs0_mem
    rcases eq_or_lt_of_le hτm.1 with h0 | hpos
    · have heq : F (y.τ s₀) = F₀ := by rw [← h0]; funext X; exact hctx.sol.initial_F X
      rw [heq]; exact hF₀.differentiable one_ne_zero
    · exact (hctx.sol.contDiffSpace_F (y.τ s₀) ⟨hpos, hτm.2⟩).differentiable (by norm_num)
  have hT0_diff : Differentiable ℝ (T (y.τ s₀)) := by
    have hτm := hctx.τ_mem s₀ hs0_mem
    rcases eq_or_lt_of_le hτm.1 with h0 | hpos
    · have heq : T (y.τ s₀) = T₀ := by rw [← h0]; funext X; exact hctx.sol.initial_T X
      rw [heq]; exact hT₀.differentiable one_ne_zero
    · exact (hctx.sol.contDiffSpace_T (y.τ s₀) ⟨hpos, hτm.2⟩).differentiable (by norm_num)
  have hprofW0_diff : ∀ x > 0, DifferentiableAt ℝ (profW ν (y.β s₀)) x := by
    intro x _
    exact (steady_even (hS₄ (y.β s₀) hβ4_le ν ⟨hν1, hν2.le⟩) (by linarith only [hν1]) x).2.2.1.differentiableAt
  have hbh0_pos : 0 < cutPoint C.Kh ((y.state s₀).P ν) := by
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := (hCF s₀ hs0_mem).hPb
    have hP0 : 0 < (y.state s₀).P ν := by linarith only [hP8]
    have hlogP : 0 ≤ Real.log ((y.state s₀).P ν) := Real.log_nonneg (by linarith only [hP8])
    have hKh0 : 0 ≤ C.Kh := by linarith only [C.hKh, C.hKf]
    have hc0 : |innerC0| < (y.state s₀).P ν := by
      have hPβ : y.β s₀ ≤ (y.state s₀).P ν := (hCF s₀ hs0_mem).hPβ; linarith only [hPβ, hβc0_le]
    have h1 : -(y.state s₀).P ν < C.Kh * Real.log ((y.state s₀).P ν) - innerC0 := by
      have := mul_nonneg hKh0 hlogP; linarith only [this, hc0, le_abs_self innerC0]
    unfold cutPoint
    have h2 : -1 < (C.Kh * Real.log ((y.state s₀).P ν) - innerC0) / (y.state s₀).P ν := by
      rw [lt_div_iff₀ hP0]; linarith only [h1]
    linarith only [h2]
  have hhin1' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν))
        (cutPoint C.Kh ((y'.state s₀).P ν) + 3 / (y'.state s₀).a ν),
      DifferentiableAt ℝ ((y'.state s₀).rawZv ν ρ T) x ∧
      |deriv ((y'.state s₀).rawZv ν ρ T) x| ≤
        Ngi.eval ((y'.state s₀).a ν) * (y'.state s₀).P ν *
          (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) := by
    intro x hx
    rw [hst s₀ hs0_mem] at hx ⊢
    rw [hy'β s₀]
    obtain ⟨ha0, _, hδle, _⟩ := hδ_rel s₀ hs0_mem
    have hP0 : 0 < (y.state s₀).P ν := by have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := (hCF s₀ hs0_mem).hPb; linarith only [hP8]
    refine ⟨?_, (hinit.1 x hx).trans
      (mul_le_mul_of_nonneg_left hδle (mul_nonneg (Ngi.eval_nonneg ha0) hP0.le))⟩
    exact (((((hT0_diff _).comp x ((differentiableAt_id).const_mul _)).sub (differentiableAt_const _)).const_mul _).sub
      (hprofW0_diff x (lt_trans hbh0_pos hx.1))).add (differentiableAt_const _)
  have hhin2' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν) + 1 / (y'.state s₀).a ν)
        (4 * (y'.state s₀).Xi ρ C.R),
      DifferentiableAt ℝ ((y'.state s₀).rawZv ν ρ T) x ∧
      |deriv ((y'.state s₀).rawZv ν ρ T) x| ≤
        Ngi.eval ((y'.state s₀).a ν) *
          (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) *
          (1 + x) ^ (3 / 2 : ℝ) := by
    intro x hx
    rw [hst s₀ hs0_mem] at hx ⊢
    rw [hy'β s₀]
    obtain ⟨ha0, _, hδle, _⟩ := hδ_rel s₀ hs0_mem
    have ha_pos : 0 < (y.state s₀).a ν := by have h50 : (50000 : ℝ) ≤ (y.state s₀).a ν := (hCF s₀ hs0_mem).ha; linarith only [h50]
    have hx_pos : 0 < x := by linarith only [hbh0_pos, hx.1, div_pos one_pos ha_pos]
    refine ⟨?_, (hinit.2.1 x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle (Ngi.eval_nonneg ha0))
        (Real.rpow_nonneg (by linarith only [hx_pos]) _))⟩
    exact (((((hT0_diff _).comp x ((differentiableAt_id).const_mul _)).sub (differentiableAt_const _)).const_mul _).sub
      (hprofW0_diff x hx_pos)).add (differentiableAt_const _)
  have hfin' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν)) (4 * (y'.state s₀).Xi ρ C.R),
      DifferentiableAt ℝ ((y'.state s₀).fullFuel ν ρ F) x ∧
      |deriv ((y'.state s₀).fullFuel ν ρ F) x| ≤
        Ngi.eval ((y'.state s₀).a ν) * ((y'.state s₀).P ν + (y'.state s₀).a ν * x) *
          (Cstar * (y'.state s₀).a ν *
            (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) ^ 2 *
            (y'.state s₀).P ν ^ (-C.Jf) /
            (profEvalE ν (y'.β s₀) x * Real.exp (lawQB ρ ((y'.state s₀).B ρ) ((y'.state s₀).yh ν x))) *
            √(cutPoint C.Kh ((y'.state s₀).P ν) / x)) := by
    intro x hx
    rw [hst s₀ hs0_mem] at hx ⊢
    rw [hy'β s₀]
    obtain ⟨ha0, hΔ0, hδle, _⟩ := hδ_rel s₀ hs0_mem
    have hP0 : 0 < (y.state s₀).P ν := by have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := (hCF s₀ hs0_mem).hPb; linarith only [hP8]
    have hx_pos : 0 < x := lt_trans hbh0_pos hx.1
    have hsq : (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 ≤
        (Nδ'.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0) hδle 2
    have hE0_nn : 0 ≤ (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x)))⁻¹ := by
      unfold profEvalE; positivity
    refine ⟨((hF0_diff _).comp x ((differentiableAt_id).const_mul _)).const_mul _,
      (hinit.2.2 x hx).trans ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (mul_nonneg hCstar.le ha0))
            (Real.rpow_nonneg hP0.le (-C.Jf)))
          hE0_nn)
        (Real.sqrt_nonneg (cutPoint C.Kh ((y.state s₀).P ν) / x)))
      (mul_nonneg (Ngi.eval_nonneg ha0)
        (show 0 ≤ (y.state s₀).P ν + (y.state s₀).a ν * x by
          linarith only [hP0, mul_nonneg ha0 hx_pos.le]))
    simpa only [div_eq_mul_inv] using h1
  -- Invoke `fimiv7_cutprepared_chart` and `cutres_quartic_envelope_chart` on `y'`
  have hprep_out := hprep F₀ T₀ F T τmax y' s₀ S hctx.s₀_lt_s₁.le (by rw [hy'β]; exact hβ1_le) hctx' hG' htv' hfv' hhin1' hhin2' hfin'
  have henv_out := henv F₀ T₀ F T τmax y' s₀ S hctx.s₀_lt_s₁.le (by rw [hy'β]; exact hβ2_le) hctx' hG' htv' hfv' hhin1' hhin2' hfin'
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hU : y.cutResU' ν ρ χ F T (Icc s₀ S) s = DynCold.cutResPaperU ν ρ χ F T y' s :=
      funext (extendH_cutResU_eq hctx hs)
    have hV : y.cutResV' ν ρ χ F T (Icc s₀ S) s = DynCold.cutResPaperV ν ρ χ F T y' s :=
      funext (extendH_cutResV_eq hctx hs)
    rw [hU, hV]
    have hout := (hprep_out s hs).2.2.2.2.2
    simpa only [hst s hs, hy'β s] using hout
  · obtain ⟨_, _, hzero, hΞ4, htail, _⟩ := hprep_out s hs
    have hU : y.cutResU' ν ρ χ F T (Icc s₀ S) s = DynCold.cutResPaperU ν ρ χ F T y' s :=
      funext (extendH_cutResU_eq hctx hs)
    have hV : y.cutResV' ν ρ χ F T (Icc s₀ S) s = DynCold.cutResPaperV ν ρ χ F T y' s :=
      funext (extendH_cutResV_eq hctx hs)
    rw [hU, hV]
    rw [hst s hs] at hzero hΞ4 htail
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF s hs).hPb
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hP1 : 1 ≤ (y.state s).P ν := by linarith only [hP8]
    have ha0 : 0 ≤ (y.state s).a ν := by have h50 : (50000 : ℝ) ≤ (y.state s).a ν := (hCF s hs).ha; linarith only [h50]
    constructor
    · -- `IsPrepFinite`
      refine ⟨⟨0, fun x hx => ?_⟩, ⟨(y.state s).P ν ^ (-C.H - H') / 2, fun x hx => ?_⟩⟩
      · obtain ⟨hz1, hz2⟩ := hzero x hx.1 (lt_of_le_of_lt hx.2 (by linarith only [hΞ4]))
        rw [hz1, hz2, abs_zero, add_zero]
      · have hx0 : 0 ≤ x := by
          have hlogP : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg hP1
          have hc0 : |innerC0| < (y.state s).P ν := by
            have hPβ : y.β s ≤ (y.state s).P ν := (hCF s hs).hPβ; linarith only [hPβ, hmono s hs, hβc0_le]
          have h1 : -(y.state s).P ν < C.Kin * Real.log ((y.state s).P ν) - innerC0 := by
            have := mul_nonneg hKin_nn hlogP; linarith only [this, hc0, le_abs_self innerC0]
          have h2 : -1 < (C.Kin * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν := by
            rw [lt_div_iff₀ hP0]; linarith only [h1]
          have hcut0 : 0 ≤ 1 + (C.Kin * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν := by
            linarith only [h2]
          exact hcut0.trans hx
        have ht := htail x hx0
        have hPH : 0 < (y.state s).P ν ^ C.H := Real.rpow_pos_of_pos hP0 _
        have h1 : (1 + x) ^ (-C.Jsp) * |DynCold.cutResPaperU ν ρ χ F T y' s x| ≤
            ((y.state s).P ν ^ (-H') / 2) / (y.state s).P ν ^ C.H :=
          (le_div_iff₀' hPH).mpr ht
        refine h1.trans (le_of_eq ?_)
        rw [div_div, mul_comm 2, ← div_div, ← Real.rpow_sub hP0]
        congr 2; ring
    · -- Uniform quartic envelope `|cutResU'| + |cutResV'| ≤ Ncut(a) P^4 (1 + x)^4`
      intro x hx0
      have he := henv_out s hs x hx0
      rw [hst s hs] at he
      have hP2_le_P4 : (y.state s).P ν ^ 2 ≤ (y.state s).P ν ^ 4 :=
        pow_le_pow_right₀ hP1 (by norm_num)
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP2_le_P4 (Ncut.eval_nonneg ha0)) (by positivity))

end ThermoBlowup.Dyn.Final.C
