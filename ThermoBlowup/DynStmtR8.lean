/-
# Round 11 Track ES (v5 integration bridge): `DynCold` ↔ `DynStmtR1`–`R7`

Connects the Round 11 Track ES standing context and repaired cutoff residual/source
(`DynStmtR1`–`R3`) directly to the integration side's v5 modules (`DynColdDepth`,
`DynCutIdentity`, `DynScalarCut`, `DynHotFlat`, `DynChartGlue`), and discharges
Theorem `coldtrajv5:depth` (`coldtrajv5_depth_statement'`, row #1) unconditionally
from `DynCold.coldtrajv5_depth_chart`.

* `ChartCtx.toDynCold`: our `Dyn.ChartCtx` implies `DynCold.ChartCtx`.
* `cutResU'_eq_cutResPaperU`, `cutResV'_eq_cutResPaperV`, `sourceGU_u'_eq_sourceGUc_u`,
  `sourceGU_v'_eq_sourceGUc_v`: exact pointwise agreement on interior times `s ∈ (s₀, s₁)`
  between Track ES's repaired residual/source and `DynCold`'s machine-checked ones.
* `coldtrajv5_depth_proved'`: unconditional proof of `coldtrajv5_depth_statement'` (#1)
  via global `C¹` affine extension of `y.h` outside `[s₀, s₁]` and
  `DynCold.coldtrajv5_depth_chart`.
* `cutresv6_identity_from_dynCold`: direct bridge from `DynCold.cutresv6_identity_chart`
  to Track ES's `sourceGU_u'/v'`.
-/
import ThermoBlowup.DynStmtR7
import ThermoBlowup.DynColdDepth
import ThermoBlowup.DynCutIdentity
import ThermoBlowup.DynScalarCut
import ThermoBlowup.DynHotFlat
import ThermoBlowup.DynChartGlue

open Real Set Filter Topology

namespace ThermoBlowup.Dyn

/-! ### 1. Standing context bridge: `Dyn.ChartCtx` → `DynCold.ChartCtx` -/

/-- Track ES's `Dyn.ChartCtx` directly implies the integration side's `DynCold.ChartCtx`. -/
theorem ChartCtx.toDynCold {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ where
  sol := h.sol
  even_F := h.even_F
  even_T := h.even_T
  nonneg_T := h.nonneg_T
  τ_mem := h.τ_mem
  cont_β := h.cont_β
  cont_K := h.cont_K
  cont_h := h.cont_h
  cont_τ := h.cont_τ
  dβ := fun s hs => (h.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dK := fun s hs => (h.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dτ := fun s hs => (h.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dh := fun _ hs =>
    ((h.hasDerivWithinAt_h (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt

/-! ### 2. Exact pointwise agreement of Track ES and `DynCold` residuals and sources -/

lemma cVelOn_Icc_eq_cVel {ν : ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.cVelOn ν (Icc s₀ s₁) s = y.cVel ν s := by
  unfold ChartTraj.cVelOn ChartTraj.cVel
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

lemma cutResU'_eq_cutResPaperU {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s x : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x = DynCold.cutResPaperU ν ρ χ F T y s x := by
  unfold ChartTraj.cutResU' DynCold.cutResPaperU
  simp only [cVelOn_Icc_eq_cVel hs, nonlinExpOnlyU, DynCold.nexpU, lawRemLhU, DynCold.lawLhU,
    DynCold.rGeoU, ChartState.mu]
  have hβ : (y.state s).β = y.β s := rfl
  rw [hβ]
  ring

lemma cutResV'_eq_cutResPaperV {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s x : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x = DynCold.cutResPaperV ν ρ χ F T y s x := by
  unfold ChartTraj.cutResV' DynCold.cutResPaperV
  simp only [cVelOn_Icc_eq_cVel hs, nonlinExpOnlyV, DynCold.nexpV, lawRemLhV, DynCold.lawLhV,
    DynCold.rGeoV, refF0V, DynCold.yh_eq]
  have hβ : (y.state s).β = y.β s := rfl
  rw [hβ]
  ring

lemma sourceGU_u'_eq_sourceGUc_u {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s x : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x = DynCold.sourceGUc_u ν ρ χ F T y s x := by
  rw [y.sourceGU_u'_eq_nonlinExpU]
  unfold DynCold.sourceGUc_u DynCold.cutResUc
  simp only [cVelOn_Icc_eq_cVel hs, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
    ChartState.mu]
  have hβ : (y.state s).β = y.β s := rfl
  rw [hβ]
  ring

lemma sourceGU_v'_eq_sourceGUc_v {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s x : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x = DynCold.sourceGUc_v ν ρ χ F T y s x := by
  rw [y.sourceGU_v'_eq_nonlinExpV]
  unfold DynCold.sourceGUc_v DynCold.cutResVc
  simp only [cVelOn_Icc_eq_cVel hs, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), refF0V]
  ring

/-- Bridge transferring `DynCold.cutresv6_identity_chart` directly to Track ES's `sourceGU_u'/v'`
at every interior time where `2 𝒲̇ ≤ p B` (Track EVI's `DynVI_1.cutresv6_identity_proved` also
proves `cutresv6_identity_statement'` unconditionally under `ChartCtx.denom_pos` alone). -/
theorem cutresv6_identity_from_dynCold {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hχ : ContDiff ℝ 2 χ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s →
        2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
        ∀ x : ℝ,
          HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x)
            (linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
              (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
              y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x) s ∧
          HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x)
            (linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
              (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
              y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x) s := by
  obtain ⟨β₁, hβ₁, hid⟩ := DynCold.cutresv6_identity_chart hρ
  refine ⟨β₁, hβ₁, fun F₀ T₀ F T τmax y s₀ s₁ hctx s hs hβ hBW x => ?_⟩
  have hK0 : 0 < y.K s := hctx.K_pos s (Ioo_subset_Icc_self hs)
  obtain ⟨hu, hv⟩ := hid ν ⟨hν1, hν2.le⟩ hχ hctx.toDynCold s hs hβ hK0 hBW x
  exact ⟨hu.congr_deriv (by rw [sourceGU_u'_eq_sourceGUc_u hs]),
    hv.congr_deriv (by rw [sourceGU_v'_eq_sourceGUc_v hs])⟩

/-! ### 3. Global `C¹` affine extension of `y.h` outside `[s₀, s₁]` and discharge of #1 `coldtrajv5:depth` -/

private noncomputable def affineExt (s₀ s₁ : ℝ) (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < s₀ then f s₀ + f' s₀ * (t - s₀)
  else if t ≤ s₁ then f t
  else f s₁ + f' s₁ * (t - s₁)

private lemma affineExt_eq_on {s₀ s₁ : ℝ} {f f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    affineExt s₀ s₁ f f' t = f t := by
  have hnot : ¬(t < s₀) := not_lt.mpr ht.1
  simp only [affineExt, hnot, ht.2, ↓reduceIte]

private lemma affineExt_hasDerivAt_on {s₀ s₁ : ℝ} {f : ℝ → ℝ} (hs : s₀ < s₁)
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁)) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    HasDerivAt (affineExt s₀ s₁ f (derivWithin f (Icc s₀ s₁)))
      (derivWithin f (Icc s₀ s₁) t) t := by
  set f' := derivWithin f (Icc s₀ s₁)
  set g := affineExt s₀ s₁ f f'
  have hfd : ∀ r ∈ Icc s₀ s₁, HasDerivWithinAt f (f' r) (Icc s₀ s₁) r := fun r hr =>
    (hf.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  rcases ht.1.eq_or_lt with rfl | hgt0
  · have hleft : HasDerivWithinAt g (f' s₀) (Iic s₀) s₀ := by
      have haff : HasDerivWithinAt (fun r => f s₀ + f' s₀ * (r - s₀)) (f' s₀) (Iic s₀) s₀ := by
        have h := ((((hasDerivAt_id' s₀).sub_const s₀).const_mul (f' s₀)).const_add (f s₀)).hasDerivWithinAt
          (s := Iic s₀)
        exact h.congr_deriv (by ring)
      refine haff.congr (fun r hr => ?_) (by simp [g, affineExt, hs.le])
      have hr' : r ≤ s₀ := hr
      rcases hr'.eq_or_lt with rfl | hlt
      · simp [g, affineExt, hs.le]
      · simp only [g, affineExt, hlt, ↓reduceIte]
    have hright : HasDerivWithinAt g (f' s₀) (Ici s₀) s₀ := by
      have h1 : HasDerivWithinAt f (f' s₀) (Ici s₀) s₀ :=
        (hfd s₀ (left_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs)
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsGE hs) fun r hr => affineExt_eq_on hr)
        (affineExt_eq_on (left_mem_Icc.mpr hs.le))
    rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic s₀ ∪ Ici s₀ from Iic_union_Ici.symm]
    exact hleft.union hright
  · rcases ht.2.eq_or_lt with rfl | hlt1
    · have hleft : HasDerivWithinAt g (f' t) (Iic t) t := by
        have h1 : HasDerivWithinAt f (f' t) (Iic t) t :=
          (hfd t (right_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hs)
        exact h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhdsLE hs) fun r hr => affineExt_eq_on hr)
          (affineExt_eq_on (right_mem_Icc.mpr hs.le))
      have hright : HasDerivWithinAt g (f' t) (Ici t) t := by
        have haff : HasDerivWithinAt (fun r => f t + f' t * (r - t)) (f' t) (Ici t) t := by
          have h := ((((hasDerivAt_id' t).sub_const t).const_mul (f' t)).const_add (f t)).hasDerivWithinAt
            (s := Ici t)
          exact h.congr_deriv (by ring)
        refine haff.congr (fun r hr => ?_) (by simp [g, affineExt, not_lt.mpr hs.le])
        have hr' : t ≤ r := hr
        rcases hr'.eq_or_lt with rfl | hgt
        · simp [g, affineExt, not_lt.mpr hs.le]
        · have hnot0 : ¬(r < s₀) := not_lt.mpr (le_trans hs.le hr')
          have hnot1 : ¬(r ≤ t) := not_le.mpr hgt
          simp only [g, affineExt, hnot0, hnot1, ↓reduceIte]
      rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic t ∪ Ici t from Iic_union_Ici.symm]
      exact hleft.union hright
    · have h1 : HasDerivAt f (f' t) t :=
        (hfd t ⟨hgt0.le, hlt1.le⟩).hasDerivAt (Icc_mem_nhds hgt0 hlt1)
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun r hr =>
          affineExt_eq_on (Ioo_subset_Icc_self hr))

/-- Replacing `y.h` by its affine `C¹` extension outside `[s₀, s₁]` leaves `y.state s`
unchanged on `[s₀, s₁]` while turning `y.cVelWithin ν s₀ s₁ s` into two-sided `ỹ.cVel ν s`
on the entire closed interval `[s₀, s₁]`. -/
noncomputable def ChartTraj.extendH (y : ChartTraj) (s₀ s₁ : ℝ) : ChartTraj where
  β := y.β
  K := y.K
  h := affineExt s₀ s₁ y.h (derivWithin y.h (Icc s₀ s₁))
  k := y.k
  τ := y.τ

lemma ChartTraj.extendH_state_eq {y : ChartTraj} {s₀ s₁ s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (y.extendH s₀ s₁).state s = y.state s := by
  unfold ChartTraj.state ChartTraj.extendH
  simp only [affineExt_eq_on hs]

/-- **Theorem `coldtrajv5:depth` (row #1, unconditional)** discharged directly from the
integration side's `DynCold.coldtrajv5_depth_chart` (`DynColdDepth.lean`). -/
theorem coldtrajv5_depth_proved' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldtrajv5_depth_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hp hKm hKmp M₀ Ng Nbd Nin Cf J hCf hJ
  obtain ⟨Kc₀, hKc₀⟩ := DynCold.coldtrajv5_depth_chart hν1 hν2 hρ hp hKm hKmp M₀ Ng Nbd Nin hCf hJ
  refine ⟨max Kc₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun Kc hKc => ?_⟩
  obtain ⟨Ndep, hδ_all⟩ := hKc₀ Kc (le_trans (le_max_left _ _) hKc)
  refine ⟨Ndep, fun δ hδ => ?_⟩
  obtain ⟨βstar, hβstar, hrun⟩ := hδ_all (min δ 1) (lt_min hδ zero_lt_one)
  refine ⟨βstar, hβstar, fun F₀ T₀ F T τmax y s₀ s₁ hctx hβ₀ hH1 hfuel hbd hin => ?_⟩
  set y' : ChartTraj := y.extendH s₀ s₁
  have hst : ∀ s ∈ Icc s₀ s₁, y'.state s = y.state s := fun s hs => ChartTraj.extendH_state_eq hs
  have hyβ : ∀ r, y'.β r = y.β r := fun _ => rfl
  have hyK : ∀ r, y'.K r = y.K r := fun _ => rfl
  have hyh : ∀ r, y'.h r = affineExt s₀ s₁ y.h (derivWithin y.h (Icc s₀ s₁)) r := fun _ => rfl
  have hctx' : DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y' s₀ s₁ :=
    { sol := hctx.sol
      even_F := hctx.even_F
      even_T := hctx.even_T
      nonneg_T := hctx.nonneg_T
      τ_mem := hctx.τ_mem
      cont_β := hctx.cont_β
      cont_K := hctx.cont_K
      cont_h := hctx.cont_h.congr (fun s hs => affineExt_eq_on hs)
      cont_τ := hctx.cont_τ
      dβ := fun s hs => by
        rw [hst s (Ioo_subset_Icc_self hs)]
        exact (hctx.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      dK := fun s hs => by
        rw [hst s (Ioo_subset_Icc_self hs)]
        exact (hctx.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      dτ := fun s hs => by
        rw [hst s (Ioo_subset_Icc_self hs)]
        exact (hctx.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      dh := fun s hs =>
        (affineExt_hasDerivAt_on hctx.s₀_lt_s₁ hctx.contDiff_h
          (Ioo_subset_Icc_self hs)).differentiableAt }
  have hH1' : ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y' s₀ s₁ := by
    intro s hs
    have horig := hH1 s hs
    have hcvel : y'.cVel ν s = y.cVelWithin ν s₀ s₁ s := by
      unfold ChartTraj.cVel ChartTraj.cVelWithin ChartTraj.cVelOn
      have hd : deriv y'.h s = derivWithin y.h (Icc s₀ s₁) s := by
        change deriv (affineExt s₀ s₁ y.h (derivWithin y.h (Icc s₀ s₁))) s = _
        exact (affineExt_hasDerivAt_on hctx.s₀_lt_s₁ hctx.contDiff_h hs).deriv
      rw [hst s hs, hyβ s, hd]
    refine ⟨by simpa only [hyK] using horig.1,
      by simpa only [hyK] using horig.2.1,
      by simpa only [hst s hs] using horig.2.2.1,
      by simpa only [hst s hs, hyβ] using horig.2.2.2.1,
      by simpa only [hst s hs, hyβ, hyh, affineExt_eq_on hs, hcvel] using horig.2.2.2.2⟩
  have hres := hrun F₀ T₀ F T τmax y' s₀ s₁ hctx.s₀_lt_s₁.le hβ₀ hctx' hH1'
    (fun s hs x hx => by simpa only [hst s hs, hyβ] using hfuel s hs x hx)
    (fun s hs => by simpa only [hst s hs, hyβ] using hbd s hs)
    (fun x hx => by simpa only [hst s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le), hyβ] using hin x hx)
  intro s hs x hx
  obtain ⟨h1, h2, h3⟩ := hres s hs x (by simpa only [hst s hs] using hx)
  rw [hst s hs] at h1 h2 h3
  rw [hyβ s] at h1
  have hBpos : 0 ≤ (y.state s).B ρ := by
    change 0 ≤ (y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have hβ1 : 1 < y.β s := hctx.β_gt_one s hs
    have hK0 : 0 < y.K s := hctx.K_pos s hs
    exact Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _
  have h3δ : |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ δ * (y.state s).B ρ :=
    h3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hBpos)
  have h31 : |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ (y.state s).B ρ := by
    simpa only [one_mul] using h3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hBpos)
  exact ⟨h1, h2, h3δ, (abs_le.mp h31).1⟩

end ThermoBlowup.Dyn
