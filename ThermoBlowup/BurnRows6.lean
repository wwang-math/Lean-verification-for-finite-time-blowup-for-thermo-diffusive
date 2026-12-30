/-
Copyright (c) 2026. All rights reserved.

# Track B — Milestone 6 (Final Capstone): All-Frequency Frozen Filtered Source Kernels (`filteredkernelv4:theorem`)

Proves **Theorem `filteredkernelv4:theorem`** (paper lines 14486–14656) as a full family theorem
(`hF : ColdFamily K K'`), assembling all five frequency bands:
1. Compact low band (`BurnRows5.burncompactv4_rows_family` + `BurnRows6c.precompactv4_rows_family`),
2. Transition band (`BurnRows5b.burntransitionv4_rows_family` + `BurnRows6a.preinterv4_transition_family`),
3. Intermediate sector (`BurnRows4.burninterv4_theorem_family` + `BurnRows6a3.preinterv4_sector_family`),
4. Upper bridge (`BurnRows6b.upperbridgev4_rows_family`),
5. High-frequency band (`BurnRows6c.highv4_filtered_family`),

together with the five-root & reduced-strip holomorphy (`SpecChain10.frozenallv4_five_family`,
`SpecChain10.frozenallv4_strip_family`) and the dyadic Fourier inversion lemma
(`Dyadic.dyadic_inversion`, `Dyadic.bounded_of_decay`).

Main definitions & results:
* `Y0Space`, `Y0C2Space`, `obsMap`, `toY0C2`: Banach space realization of `Y₀ × ℂ²` with exact norm
  equivalence `‖toY0C2 (U, k, v)‖ ≤ R10.y0C2Norm (U, k, v) ≤ 4 * ‖toY0C2 (U, k, v)‖`.
* `GPrepDense`, `GPrep`, `embX`, `ofPreparedLow`: Banach space realization of the completed
  prepared source space `𝒢_β` (paper lines 14497–14511), with continuous embedding
  `embX : GPrep →L[ℂ] X²` obeying `‖embX v‖ ≤ ‖v‖ / √P` and isometric inclusion of every
  `R10.PreparedLow` source.
* `filteredkernelv4_theorem_family`: **Theorem `filteredkernelv4:theorem`** — constructs the
  holomorphic operator-valued multipliers `M_prep : ℂ → (𝒢_β →L[ℂ] Y₀ × ℂ²)`,
  `M_burn : ℂ → (X →L[ℂ] Y₀ × ℂ²)`, and `M_pin : ℂ → (X →L[ℂ] ℂ)` on `{|Re z| < a / 64}` and
  proves existence of integrable operator-valued inverse Fourier kernels `K_prep`, `K_burn`, and
  `K_{ℓ, burn}` satisfying all exponentially weighted `L¹` moment bounds
  (`filteredkernelv4:prepared-L1`, `filteredkernelv4:burning-L1`, raw burning pin) for every `q : ℕ`,
  and all pointwise `t ≠ 0` bounds (`filteredkernelv4:prepared-point`,
  `filteredkernelv4:burning-point`, raw burning pin).
-/
import ThermoBlowup.BurnRows6a
import ThermoBlowup.BurnRows6b
import ThermoBlowup.BurnRows6c
import ThermoBlowup.SpecChain10
import ThermoBlowup.DyadicInversion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

open MeasureTheory Set Filter Topology Complex Metric ThermoBlowup.AgmonScalar
open scoped Real ComplexConjugate InnerProductSpace ENNReal BoundedContinuousFunction

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Target Banach space `Y₀ × ℂ²` and completed prepared source space `𝒢_β` -/

section BanachSpaces

/-- Banach space `C_b(I_M; ℂ²)` of bounded continuous `ℂ²`-valued observations on the logarithmic
strip `I_M = obsStrip P M` (wrapped as a `def` to avoid any `TopologicalSpace` instance diamond
with operator norms). -/
noncomputable def ObsSpace (P M : ℝ) : Type :=
  BoundedContinuousFunction (R10.obsStrip P M) (ℂ × ℂ)

noncomputable instance instNormedAddCommGroupObsSpace (P M : ℝ) :
    NormedAddCommGroup (ObsSpace P M) :=
  BoundedContinuousFunction.instNormedAddCommGroup

noncomputable instance instNormedSpaceObsSpace (P M : ℝ) :
    NormedSpace ℂ (ObsSpace P M) :=
  BoundedContinuousFunction.instNormedSpace

noncomputable instance instCompleteSpaceObsSpace (P M : ℝ) :
    CompleteSpace (ObsSpace P M) :=
  BoundedContinuousFunction.instCompleteSpace

/-- Banach space realization of `Y₀ = C_b(I_M; ℂ²) × L²(m)` (with product `max` norm). -/
abbrev Y0Space (a P M : ℝ) := ObsSpace P M × Lp ℂ 2 (ouMeasure a)

/-- Banach space realization of `𝒴 = Y₀ × ℂ²` (with product `max` norm, equivalent within factor 4
to the sum norm `R10.y0C2Norm`). -/
abbrev Y0C2Space (a P M : ℝ) := Y0Space a P M × (ℂ × ℂ)

/-- Restriction of the continuous representatives `(ouRep U.1, ouRep U.2)` of `U ∈ pairFormDomain`
to the logarithmic observation strip `I_M = obsStrip P M` as an element of `ObsSpace P M`. -/
noncomputable def obsMap {a P M : ℝ} (ha : 0 < a) (hP0 : 0 < P)
    (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (hU : R10.pairFormDomain ha U) :
    ObsSpace P M :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : R10.obsStrip P M => (ouRep ha U.1 x.1, ouRep ha U.2 x.1))
    (((ouRep_spec ha hU.1).1.mono (R10.obsStrip_subset_Ici P M)).comp_continuous
      continuous_subtype_val (fun x => x.2) |>.prodMk
      (((ouRep_spec ha hU.2).1.mono (R10.obsStrip_subset_Ici P M)).comp_continuous
        continuous_subtype_val (fun x => x.2)))
    (R10.stripSup ha P M U)
    (fun x => R10.norm_pair_ouRep_le_stripSup hP0 hU x.2)

/-- Underlying bounded continuous function of an `ObsSpace P M` element. -/
noncomputable def ObsSpace.toBCF {P M : ℝ} (f : ObsSpace P M) :
    BoundedContinuousFunction (R10.obsStrip P M) (ℂ × ℂ) := f

lemma obsMap_apply {a P M : ℝ} {ha : 0 < a} {hP0 : 0 < P}
    {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hU : R10.pairFormDomain ha U)
    (x : R10.obsStrip P M) :
    (obsMap (M := M) ha hP0 U hU).toBCF x = (ouRep ha U.1 x.1, ouRep ha U.2 x.1) := rfl

lemma norm_obsMap {a P M : ℝ} {ha : 0 < a} {hP0 : 0 < P}
    {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hU : R10.pairFormDomain ha U) :
    ‖obsMap (M := M) ha hP0 U hU‖ = R10.stripSup ha P M U := by
  refine le_antisymm ?_ ?_
  · exact (BoundedContinuousFunction.norm_le (R10.stripSup_nonneg ha P M U)).mpr
      fun x => R10.norm_pair_ouRep_le_stripSup hP0 hU x.2
  · refine R10.stripSup_le (norm_nonneg _) fun x hx => ?_
    have h1 : ‖(obsMap (M := M) ha hP0 U hU).toBCF ⟨x, hx⟩‖ ≤ ‖obsMap (M := M) ha hP0 U hU‖ :=
      (obsMap (M := M) ha hP0 U hU).toBCF.norm_coe_le_norm ⟨x, hx⟩
    rw [obsMap_apply] at h1
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

lemma obsMap_add {a P M : ℝ} {ha : 0 < a} {hP0 : 0 < P}
    {U V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hU : R10.pairFormDomain ha U) (hV : R10.pairFormDomain ha V) :
    obsMap (M := M) ha hP0 (U + V) (hU.add hV) =
      obsMap (M := M) ha hP0 U hU + obsMap (M := M) ha hP0 V hV := by
  refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
  · show ouRep ha (U + V).1 x.1 = ouRep ha U.1 x.1 + ouRep ha V.1 x.1
    rw [Prod.fst_add]
    exact ouRep_add_of_mem ha hU.1 hV.1 (hU.add hV).1 x.2.1
  · show ouRep ha (U + V).2 x.1 = ouRep ha U.2 x.1 + ouRep ha V.2 x.1
    rw [Prod.snd_add]
    exact ouRep_add_of_mem ha hU.2 hV.2 (hU.add hV).2 x.2.1

lemma obsMap_smul {a P M : ℝ} {ha : 0 < a} {hP0 : 0 < P} (c : ℂ)
    {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hU : R10.pairFormDomain ha U) :
    obsMap (M := M) ha hP0 (c • U) (hU.smul c) = c • obsMap (M := M) ha hP0 U hU := by
  refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
  · show ouRep ha (c • U).1 x.1 = c * ouRep ha U.1 x.1
    rw [Prod.smul_fst]
    exact ouRep_smul_of_mem ha c hU.1 (hU.smul c).1 x.2.1
  · show ouRep ha (c • U).2 x.1 = c * ouRep ha U.2 x.1
    rw [Prod.smul_snd]
    exact ouRep_smul_of_mem ha c hU.2 (hU.smul c).2 x.2.1

lemma obsMap_sub {a P M : ℝ} {ha : 0 < a} {hP0 : 0 < P}
    {U V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hU : R10.pairFormDomain ha U) (hV : R10.pairFormDomain ha V) :
    obsMap (M := M) ha hP0 (U - V) (hU.sub hV) =
      obsMap (M := M) ha hP0 U hU - obsMap (M := M) ha hP0 V hV := by
  refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
  · show ouRep ha (U - V).1 x.1 = ouRep ha U.1 x.1 - ouRep ha V.1 x.1
    have h1 : (U - V).1 = U.1 + (-1 : ℂ) • V.1 := by rw [Prod.fst_sub, neg_one_smul, sub_eq_add_neg]
    have hneg : (-1 : ℂ) • V.1 ∈ formDomain ha := smul_mem_formDomain ha (-1 : ℂ) hV.1
    rw [h1, ouRep_add_of_mem ha hU.1 hneg (add_mem_formDomain ha hU.1 hneg) x.2.1,
      ouRep_smul_of_mem ha (-1 : ℂ) hV.1 hneg x.2.1]
    ring
  · show ouRep ha (U - V).2 x.1 = ouRep ha U.2 x.1 - ouRep ha V.2 x.1
    have h1 : (U - V).2 = U.2 + (-1 : ℂ) • V.2 := by rw [Prod.snd_sub, neg_one_smul, sub_eq_add_neg]
    have hneg : (-1 : ℂ) • V.2 ∈ formDomain ha := smul_mem_formDomain ha (-1 : ℂ) hV.2
    rw [h1, ouRep_add_of_mem ha hU.2 hneg (add_mem_formDomain ha hU.2 hneg) x.2.1,
      ouRep_smul_of_mem ha (-1 : ℂ) hV.2 hneg x.2.1]
    ring

/-- Canonical map sending a `pairFormDomain` triple `(U, k, v)` into `Y0C2Space a P M`. -/
noncomputable def toY0C2 {a P M : ℝ} (ha : 0 < a) (Pr : CoupledProfile) (hP0 : 0 < P)
    (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (hU : R10.pairFormDomain ha U)
    (k v : ℂ) : Y0C2Space a P M :=
  ((obsMap (M := M) ha hP0 U hU,
    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1), (k, v))

lemma norm_toY0C2_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hU : R10.pairFormDomain ha U)
    (k v : ℂ) :
    ‖toY0C2 (M := M) ha Pr hP0 U hU k v‖ ≤ R10.y0C2Norm ha Pr P M (U, k, v) := by
  unfold toY0C2 R10.y0C2Norm R10.y0Norm
  dsimp only
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_obsMap, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))]
  have h1 := R10.stripSup_nonneg ha P M U
  have h2 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖ := by positivity
  have h3 := norm_nonneg k
  have h4 := norm_nonneg v
  exact max_le (max_le (by linarith only [h2, h3, h4]) (by linarith only [h1, h3, h4]))
    (max_le (by linarith only [h1, h2, h4]) (by linarith only [h1, h2, h3]))

lemma y0C2Norm_le_four_mul_norm_toY0C2 {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    {hP0 : 0 < P} {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hU : R10.pairFormDomain ha U) (k v : ℂ) :
    R10.y0C2Norm ha Pr P M (U, k, v) ≤ 4 * ‖toY0C2 (M := M) ha Pr hP0 U hU k v‖ := by
  unfold toY0C2 R10.y0C2Norm R10.y0Norm
  dsimp only
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_obsMap, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))]
  have h1 : R10.stripSup ha P M U ≤
      max (max (R10.stripSup ha P M U)
        (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖))
        (max ‖k‖ ‖v‖) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h2 : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖ ≤
      max (max (R10.stripSup ha P M U)
        (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖))
        (max ‖k‖ ‖v‖) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h3 : ‖k‖ ≤
      max (max (R10.stripSup ha P M U)
        (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖))
        (max ‖k‖ ‖v‖) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h4 : ‖v‖ ≤
      max (max (R10.stripSup ha P M U)
        (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖))
        (max ‖k‖ ‖v‖) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h1, h2, h3, h4]

/-- Tail start point `max 0 (x(K_g log P))` for the prepared source norm (paper line 14504). -/
noncomputable def prepTailStart (P Kg : ℝ) : ℝ :=
  max 0 (xof P innerC0 (Kg * Real.log P))

/-- Ambient complete Banach space for the prepared source norm
`max (√P ‖g‖_{X²}, sup_{[0, 3]} |g|, P^H sup_{x ≥ max 0 x(K_g log P)} (1 + x)^{-J} |g_u(x)|)`
(equivalent within factor 3 to the sum norm on paper lines 14500–14506). -/
abbrev GAmbient (a P Kg : ℝ) :=
  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ×
    BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) ×
    BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ

/-- Dense submodule of `GAmbient a P Kg` consisting of compatible continuous prepared sources
`(√P • g, g|_{[0,3]}, (P^H (1+x)^{-J} g_u)|_{[x_g, ∞)})`. -/
noncomputable def GPrepDense (a P H J Kg : ℝ) : Submodule ℂ (GAmbient a P Kg) where
  carrier := {v | ∃ (gu gv : ℝ → ℂ),
    ContinuousOn gu (Ici 0) ∧
    ContinuousOn gv (Ici 0) ∧
    (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu ∧
    (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv ∧
    (∀ x : Icc (0 : ℝ) 3, v.2.1 x = (gu x.1, gv x.1)) ∧
    (∀ x : Ici (prepTailStart P Kg),
      v.2.2 x = ((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * gu x.1)}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_⟩
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (0 : GAmbient a P Kg).1).1 = 0 := by simp
      rw [h1]; exact Lp.coeFn_zero _ _ _
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (0 : GAmbient a P Kg).1).2 = 0 := by simp
      rw [h1]; exact Lp.coeFn_zero _ _ _
    · intro _; rfl
    · intro _; simp only [mul_zero]; rfl
  add_mem' := by
    rintro v₁ v₂ ⟨gu₁, gv₁, hcu₁, hcv₁, haeu₁, haev₁, hc₁, hb₁⟩
      ⟨gu₂, gv₂, hcu₂, hcv₂, haeu₂, haev₂, hc₂, hb₂⟩
    refine ⟨fun x => gu₁ x + gu₂ x, fun x => gv₁ x + gv₂ x, hcu₁.add hcu₂, hcv₁.add hcv₂,
      ?_, ?_, ?_, ?_⟩
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (v₁ + v₂).1).1 =
          ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₁.1).1 + ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₂.1).1 := by
        rw [Prod.fst_add, smul_add, Prod.fst_add]
      rw [h1]
      filter_upwards [Lp.coeFn_add ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₁.1).1
          ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₂.1).1, haeu₁, haeu₂] with x hadd h1x h2x
      simp only [Pi.add_apply] at hadd
      rw [hadd, h1x, h2x]
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (v₁ + v₂).1).2 =
          ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₁.1).2 + ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₂.1).2 := by
        rw [Prod.fst_add, smul_add, Prod.snd_add]
      rw [h1]
      filter_upwards [Lp.coeFn_add ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₁.1).2
          ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v₂.1).2, haev₁, haev₂] with x hadd h1x h2x
      simp only [Pi.add_apply] at hadd
      rw [hadd, h1x, h2x]
    · intro x
      show v₁.2.1 x + v₂.2.1 x = (gu₁ x.1 + gu₂ x.1, gv₁ x.1 + gv₂ x.1)
      rw [hc₁ x, hc₂ x]; rfl
    · intro x
      show v₁.2.2 x + v₂.2.2 x =
        ((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (gu₁ x.1 + gu₂ x.1)
      rw [hb₁ x, hb₂ x]; ring
  smul_mem' := by
    rintro c v ⟨gu, gv, hcu, hcv, haeu, haev, hc, hb⟩
    refine ⟨fun x => c * gu x, fun x => c * gv x, continuousOn_const.mul hcu,
      continuousOn_const.mul hcv, ?_, ?_, ?_, ?_⟩
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (c • v).1).1 =
          c • ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).1 := by
        show (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (c • v.1.1) =
          c • ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1.1)
        rw [smul_comm]
      rw [h1]
      filter_upwards [Lp.coeFn_smul c ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).1, haeu] with x hsm hx
      simp only [Pi.smul_apply] at hsm
      rw [hsm, hx, smul_eq_mul]
    · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (c • v).1).2 =
          c • ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).2 := by
        show (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (c • v.1.2) =
          c • ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1.2)
        rw [smul_comm]
      rw [h1]
      filter_upwards [Lp.coeFn_smul c ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1).2, haev] with x hsm hx
      simp only [Pi.smul_apply] at hsm
      rw [hsm, hx, smul_eq_mul]
    · intro x
      show c • v.2.1 x = (c * gu x.1, c * gv x.1)
      rw [hc x]; rfl
    · intro x
      show c * v.2.2 x = ((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (c * gu x.1)
      rw [hb x]; ring

/-- The completed prepared source Banach space `𝒢_β` (paper lines 14497–14511), defined as the
closure of `GPrepDense a P H J Kg` inside the complete Banach space `GAmbient a P Kg`. -/
noncomputable def GPrep (a P H J Kg : ℝ) : Type :=
  ↥(GPrepDense a P H J Kg).topologicalClosure

noncomputable instance instNormedAddCommGroupGPrep (a P H J Kg : ℝ) :
    NormedAddCommGroup (GPrep a P H J Kg) :=
  (GPrepDense a P H J Kg).topologicalClosure.normedAddCommGroup

noncomputable instance instNormedSpaceGPrep (a P H J Kg : ℝ) :
    NormedSpace ℂ (GPrep a P H J Kg) :=
  (GPrepDense a P H J Kg).topologicalClosure.normedSpace

noncomputable instance instCompleteSpaceGPrep (a P H J Kg : ℝ) : CompleteSpace (GPrep a P H J Kg) :=
  (GPrepDense a P H J Kg).isClosed_topologicalClosure.completeSpace_coe

/-- Canonical continuous linear inclusion `GPrep →L[ℂ] GAmbient`. -/
noncomputable def gPrepSubtype (a P H J Kg : ℝ) :
    GPrep a P H J Kg →L[ℂ] GAmbient a P Kg :=
  LinearMap.mkContinuous
    { toFun := fun v => v.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by show ‖v.1‖ ≤ 1 * ‖v‖; rw [one_mul]; rfl)

/-- Continuous linear embedding `𝒢_β →L[ℂ] X²` extracting the unique `X²` representative of a
prepared source (`g = P^{-1/2} (√P • g)`). -/
noncomputable def embX (a P H J Kg : ℝ) :
    GPrep a P H J Kg →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
  ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) •
    ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
      (BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) ×
        BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ)).comp
    (gPrepSubtype a P H J Kg)

lemma norm_embX_le {a P H J Kg : ℝ} (_hP0 : 0 < P) (v : GPrep a P H J Kg) :
    ‖embX a P H J Kg v‖ ≤ ‖v‖ / Real.sqrt P := by
  unfold embX gPrepSubtype
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_fst',
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg P))]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_fst_le v.1) (Real.sqrt_nonneg P)

/-- Every element `v ∈ GPrepDense` produces a source `embX v` belonging to the `R10.PreparedLow`
ball of radius `‖v‖`. -/
lemma preparedLow_of_mem_GPrepDense {a P H J Kg : ℝ} (hP0 : 0 < P)
    {v : GAmbient a P Kg} (hv : v ∈ GPrepDense a P H J Kg) :
    R10.PreparedLow P H J Kg ‖v‖ (embX a P H J Kg ⟨v, subset_closure hv⟩) := by
  have hnorm_g : ‖embX a P H J Kg ⟨v, subset_closure hv⟩‖ ≤ ‖v‖ / Real.sqrt P :=
    norm_embX_le hP0 ⟨v, subset_closure hv⟩
  obtain ⟨gu, gv, hcu, hcv, haeu, haev, hc, hb⟩ := hv
  refine ⟨⟨gu, gv, hcu, hcv, haeu, haev, ?_, ?_⟩,
    (norm_fst_le _).trans hnorm_g, (norm_snd_le _).trans hnorm_g⟩
  · intro x hx
    have h1 := v.2.1.norm_coe_le_norm ⟨x, hx⟩
    rw [hc ⟨x, hx⟩] at h1
    have h2 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
    have h3 : ‖(gu x, gv x)‖ ≤ ‖v‖ := h1.trans h2
    exact ⟨(norm_fst_le _).trans h3, (norm_snd_le _).trans h3⟩
  · intro x hx0 hxt
    have hx_mem : x ∈ Ici (prepTailStart P Kg) := max_le hx0 hxt
    have h1 := v.2.2.norm_coe_le_norm ⟨x, hx_mem⟩
    rw [hb ⟨x, hx_mem⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h1x : 0 < 1 + x := by linarith only [hx0]
    have hfac_pos : 0 < P ^ H * (1 + x) ^ (-J) :=
      mul_pos (Real.rpow_pos_of_pos hP0 H) (Real.rpow_pos_of_pos h1x (-J))
    rw [abs_of_pos hfac_pos] at h1
    have h2 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
    have h3 : P ^ H * (1 + x) ^ (-J) * ‖gu x‖ ≤ ‖v‖ := h1.trans h2
    have hinv : P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J)) = 1 := by
      have hp : P ^ (-H) * P ^ H = 1 := by rw [← Real.rpow_add hP0]; norm_num
      have hx' : (1 + x) ^ J * (1 + x) ^ (-J) = 1 := by rw [← Real.rpow_add h1x]; norm_num
      calc P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J))
          = (P ^ (-H) * P ^ H) * ((1 + x) ^ J * (1 + x) ^ (-J)) := by ring
        _ = 1 * 1 := by rw [hp, hx']
        _ = 1 := mul_one 1
    have hmul := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (Real.rpow_nonneg hP0.le (-H)) (Real.rpow_nonneg h1x.le J))
    calc ‖gu x‖ = (P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J))) * ‖gu x‖ := by
          rw [hinv, one_mul]
      _ = P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J) * ‖gu x‖) := by ring
      _ ≤ P ^ (-H) * (1 + x) ^ J * ‖v‖ := hmul
      _ = ‖v‖ * P ^ (-H) * (1 + x) ^ J := by ring

/-- Canonical inclusion of any `R10.PreparedLow P H J Kg N g` source into the completed Banach space
`GPrep a P H J Kg` with `embX v = g` and `‖v‖ ≤ N`. -/
lemma ofPreparedLow {a P H J Kg N : ℝ} (hP0 : 0 < P) (hN : 0 ≤ N)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : R10.PreparedLow P H J Kg N g) :
    ∃ v : GPrep a P H J Kg, embX a P H J Kg v = g ∧ ‖v‖ ≤ N := by
  obtain ⟨gu, gv, hcu, hcv, haeu, haev, hcompact, htail⟩ := hg.exists_rep
  let c : BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Icc (0 : ℝ) 3 => (gu x.1, gv x.1))
      ((hcu.mono (fun x (hx : x ∈ Icc (0 : ℝ) 3) => hx.1)).comp_continuous continuous_subtype_val
        (fun x => x.2) |>.prodMk
        ((hcv.mono (fun x (hx : x ∈ Icc (0 : ℝ) 3) => hx.1)).comp_continuous continuous_subtype_val
          (fun x => x.2)))
      N
      (fun x => by rw [Prod.norm_def]; exact max_le (hcompact x.1 x.2).1 (hcompact x.1 x.2).2)
  let b : BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici (prepTailStart P Kg) =>
        ((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * gu x.1)
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul
          (((continuous_const.add continuous_subtype_val).rpow_const fun x =>
            Or.inl (by
              show (1 : ℝ) + x.1 ≠ 0
              have hx0 : 0 ≤ x.1 := (le_max_left _ _).trans x.2
              linarith only [hx0]))))).mul
        ((hcu.mono (fun x (hx : x ∈ Ici (prepTailStart P Kg)) =>
          show (0 : ℝ) ≤ x from (le_max_left _ _).trans hx)).comp_continuous
          continuous_subtype_val (fun x => x.2)))
      N
      (fun x => by
        have hx0 : 0 ≤ x.1 := (le_max_left _ _).trans x.2
        have hxt : xof P innerC0 (Kg * Real.log P) ≤ x.1 := (le_max_right _ _).trans x.2
        have h1x : 0 < 1 + x.1 := by linarith only [hx0]
        have hfac : 0 ≤ P ^ H * (1 + x.1) ^ (-J) :=
          mul_nonneg (Real.rpow_nonneg hP0.le H) (Real.rpow_nonneg h1x.le (-J))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfac]
        have hgu := htail x.1 hx0 hxt
        have hinv : P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J) = 1 := by
          have hp : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0]; norm_num
          have hx' : (1 + x.1) ^ (-J) * (1 + x.1) ^ J = 1 := by rw [← Real.rpow_add h1x]; norm_num
          calc P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J)
              = (P ^ H * P ^ (-H)) * ((1 + x.1) ^ (-J) * (1 + x.1) ^ J) := by ring
            _ = 1 * 1 := by rw [hp, hx']
            _ = 1 := mul_one 1
        calc P ^ H * (1 + x.1) ^ (-J) * ‖gu x.1‖
            ≤ P ^ H * (1 + x.1) ^ (-J) * (N * P ^ (-H) * (1 + x.1) ^ J) :=
              mul_le_mul_of_nonneg_left hgu hfac
          _ = N * (P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J)) := by ring
          _ = N := by rw [hinv, mul_one])
  let v0 : GAmbient a P Kg := (((Real.sqrt P : ℝ) : ℂ) • g, c, b)
  have hsqP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hcancel : (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (((Real.sqrt P : ℝ) : ℂ) • g) = g := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqP0.ne', Complex.ofReal_one, one_smul]
  have hv0_mem : v0 ∈ GPrepDense a P H J Kg := by
    refine ⟨gu, gv, hcu, hcv, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · dsimp only [v0]; rw [hcancel]; exact haeu
    · dsimp only [v0]; rw [hcancel]; exact haev
  refine ⟨⟨v0, subset_closure hv0_mem⟩, ?_, ?_⟩
  · show (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v0.1 = g
    exact hcancel
  · change ‖v0‖ ≤ N
    rw [Prod.norm_def]
    refine max_le ?_ (by
      rw [Prod.norm_def]
      refine max_le ((BoundedContinuousFunction.norm_le hN).mpr fun x => ?_)
        ((BoundedContinuousFunction.norm_le hN).mpr fun x => ?_)
      · show ‖(gu x.1, gv x.1)‖ ≤ N
        rw [Prod.norm_def]; exact max_le (hcompact x.1 x.2).1 (hcompact x.1 x.2).2
      · show ‖((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * gu x.1‖ ≤ N
        have hx0 : 0 ≤ x.1 := (le_max_left _ _).trans x.2
        have hxt : xof P innerC0 (Kg * Real.log P) ≤ x.1 := (le_max_right _ _).trans x.2
        have h1x : 0 < 1 + x.1 := by linarith only [hx0]
        have hfac : 0 ≤ P ^ H * (1 + x.1) ^ (-J) :=
          mul_nonneg (Real.rpow_nonneg hP0.le H) (Real.rpow_nonneg h1x.le (-J))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfac]
        have hgu := htail x.1 hx0 hxt
        have hinv : P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J) = 1 := by
          have hp : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0]; norm_num
          have hx' : (1 + x.1) ^ (-J) * (1 + x.1) ^ J = 1 := by rw [← Real.rpow_add h1x]; norm_num
          calc P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J)
              = (P ^ H * P ^ (-H)) * ((1 + x.1) ^ (-J) * (1 + x.1) ^ J) := by ring
            _ = 1 * 1 := by rw [hp, hx']
            _ = 1 := mul_one 1
        calc P ^ H * (1 + x.1) ^ (-J) * ‖gu x.1‖
            ≤ P ^ H * (1 + x.1) ^ (-J) * (N * P ^ (-H) * (1 + x.1) ^ J) :=
              mul_le_mul_of_nonneg_left hgu hfac
          _ = N * (P ^ H * (1 + x.1) ^ (-J) * (P ^ (-H) * (1 + x.1) ^ J)) := by ring
          _ = N := by rw [hinv, mul_one])
    show ‖((Real.sqrt P : ℝ) : ℂ) • g‖ ≤ N
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqP0]
    calc Real.sqrt P * ‖g‖ ≤ Real.sqrt P * (N / Real.sqrt P) :=
          mul_le_mul_of_nonneg_left hg.norm_le hsqP0.le
      _ = N := mul_div_cancel₀ N hsqP0.ne'

/-- Operator-norm bound on `GPrep` from bounds on unit vectors of the dense submodule `GPrepDense`. -/
lemma opNorm_le_of_dense_unit {a P H J Kg B : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hB : 0 ≤ B) (T : GPrep a P H J Kg →L[ℂ] E)
    (hunit : ∀ v : GAmbient a P Kg, ∀ hv : v ∈ GPrepDense a P H J Kg, ‖v‖ = 1 →
      ‖T ⟨v, subset_closure hv⟩‖ ≤ B) :
    ‖T‖ ≤ B := by
  have hdense_le : ∀ v : GAmbient a P Kg, ∀ hv : v ∈ GPrepDense a P H J Kg,
      ‖T ⟨v, subset_closure hv⟩‖ ≤ B * ‖v‖ := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      have hzero : (⟨(0 : GAmbient a P Kg), subset_closure hv⟩ : GPrep a P H J Kg) =
          (0 : GPrep a P H J Kg) := rfl
      rw [hzero, T.map_zero, norm_zero, norm_zero, mul_zero]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : GAmbient a P Kg := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_mem : u ∈ GPrepDense a P H J Kg := (GPrepDense a P H J Kg).smul_mem _ hv
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
          inv_mul_cancel₀ hvn.ne']
      let u' : GPrep a P H J Kg := ⟨u, subset_closure hu_mem⟩
      have hvu : (⟨v, subset_closure hv⟩ : GPrep a P H J Kg) =
          ((‖v‖ : ℝ) : ℂ) • u' := by
        apply Subtype.ext
        show v = ((‖v‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne', Complex.ofReal_one, one_smul]
      rw [hvu, T.map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvn]
      calc ‖v‖ * ‖T u'‖ ≤ ‖v‖ * B :=
            mul_le_mul_of_nonneg_left (hunit u hu_mem hu_norm) hvn.le
        _ = B * ‖v‖ := mul_comm _ _
  refine ContinuousLinearMap.opNorm_le_bound T hB fun w => ?_
  have hw_mem : w.1 ∈ closure (GPrepDense a P H J Kg : Set (GAmbient a P Kg)) := w.2
  rw [Metric.mem_closure_iff] at hw_mem
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hT_cont := Metric.continuousAt_iff.mp (T.continuous.continuousAt (x := w)) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ_ball⟩ := hT_cont
  let δ' : ℝ := min δ (ε / (2 * (B + 1)))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨v, hv_mem, hdist⟩ := hw_mem δ' hδ'
  let v' : GPrep a P H J Kg := ⟨v, subset_closure hv_mem⟩
  have hdw : dist v' w < δ := by
    have : dist v' w = dist v w.1 := rfl
    rw [this, dist_comm]; exact hdist.trans_le (min_le_left _ _)
  have hTdiff : dist (T v') (T w) < ε / 2 := hδ_ball hdw
  have hTv_le : ‖T v'‖ ≤ B * ‖v'‖ := hdense_le v hv_mem
  have hndiff : ‖v'‖ ≤ ‖w‖ + δ' := by
    have h1 := norm_sub_norm_le v w.1
    have h2 : ‖v - w.1‖ < δ' := by rw [← dist_eq_norm, dist_comm]; exact hdist
    show ‖v‖ ≤ ‖w.1‖ + δ'
    linarith only [h1, h2]
  have hTw_le : ‖T w‖ ≤ ‖T v'‖ + ε / 2 := by
    have h1 := norm_sub_norm_le (T w) (T v')
    rw [dist_eq_norm, norm_sub_rev] at hTdiff
    linarith only [h1, hTdiff]
  have hBδ : B * δ' ≤ ε / 2 := by
    have h1 : δ' ≤ ε / (2 * (B + 1)) := min_le_right _ _
    calc B * δ' ≤ B * (ε / (2 * (B + 1))) := mul_le_mul_of_nonneg_left h1 hB
      _ = (B / (B + 1)) * (ε / 2) := by field_simp [show B + 1 ≠ 0 by linarith only [hB]]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith only [hB])).mpr (by linarith only [hB])) (by positivity)
      _ = ε / 2 := one_mul _
  nlinarith only [hTw_le, hTv_le, hndiff, hBδ, hB]

end BanachSpaces

/-! ### Section 2: Holomorphic filtered operator-valued multipliers on `{|Re z| < a / 64}` -/

section HoloMultipliers

/-- Algebraic first resolvent identity `R z₀ - R z = (z - z₀) • (R z₀ * R z)` from `IsResolventOn`. -/
lemma resolvent_id_alg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (HR : IsResolventOn T U R) {z₀ z : ℂ} (hz₀ : z₀ ∈ U) (hz : z ∈ U) :
    R z = R z₀ * (1 - (z - z₀) • R z) := by
  ext x
  have hmem : R z x ∈ D := HR.mem z hz x
  have hright : z • R z x - T ⟨R z x, hmem⟩ = x := HR.right z hz x
  have hleft : R z₀ (z₀ • R z x - T ⟨R z x, hmem⟩) = R z x := HR.left z₀ hz₀ ⟨R z x, hmem⟩
  have hlin : z₀ • R z x - T ⟨R z x, hmem⟩ = x - (z - z₀) • R z x := by
    rw [sub_smul]; linear_combination (norm := module) hright
  rw [hlin] at hleft
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
    one_apply_eq_self, smul_apply] using hleft.symm

/-- Global factorization `R_Q z = R z₀ * (Q_c - (z - z₀) • R_Q z)` throughout the open strip
`U_strip = {z : ℂ | |z.re| < s}`, obtained from the resolvent identity away from the two real
central eigenvalues `lamS, lamA` by continuity. -/
lemma reducedRes_factor_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R R_Q : ℂ → E →L[ℂ] E}
    {Q_c : E →L[ℂ] E} {s lamS lamA : ℝ} {z₀ : ℂ}
    (HR : IsResolventOn T U R) (hz₀ : z₀ ∈ U)
    (hRQ_diff : DifferentiableOn ℂ R_Q {z : ℂ | |z.re| < s})
    (hRQ_eq : ∀ z ∈ U, R_Q z = R z * Q_c)
    (hspec : ∀ z : ℂ, |z.re| < s → z ∉ U → z = (lamS : ℂ) ∨ z = (lamA : ℂ)) :
    ∀ z : ℂ, |z.re| < s → R_Q z = R z₀ * (Q_c - (z - z₀) • R_Q z) := by
  have hUopen : IsOpen {z : ℂ | |z.re| < s} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have h_on_U : ∀ w : ℂ, w ∈ U → R_Q w = R z₀ * (Q_c - (w - z₀) • R_Q w) := fun w hw => by
    have hid := resolvent_id_alg HR hz₀ hw
    have h1 : R_Q w = R w * Q_c := hRQ_eq w hw
    calc R_Q w = R w * Q_c := h1
      _ = (R z₀ * (1 - (w - z₀) • R w)) * Q_c := congrArg (· * Q_c) hid
      _ = R z₀ * ((1 - (w - z₀) • R w) * Q_c) := by rw [mul_assoc]
      _ = R z₀ * (Q_c - (w - z₀) • (R w * Q_c)) := by
            rw [sub_mul, one_mul, smul_mul_assoc]
      _ = R z₀ * (Q_c - (w - z₀) • R_Q w) := by rw [← h1]
  intro z hz
  by_cases hzU : z ∈ U
  · exact h_on_U z hzU
  · -- `z` is real (`lamS` or `lamA`), so `w_n = z + (1 / (n + 1)) I` lies in `{|Re| < s} ∩ U`
    have hzim : z.im = 0 := by
      rcases hspec z hz hzU with rfl | rfl <;> simp
    let w : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
    have hw_lim : Tendsto w atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
          (Complex.continuous_ofReal.tendsto 0 |>.comp hinv).mul_const I
      simpa only [w, add_zero] using tendsto_const_nhds.add h0
    have hw_U : ∀ n : ℕ, w n ∈ U := fun n => by
      have hre : |(w n).re| < s := by
        simpa only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hz
      by_contra hnot
      have him_pos : 0 < (w n).im := by
        simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hzim, zero_add]
        positivity
      rcases hspec (w n) hre hnot with h1 | h1
      · rw [h1, Complex.ofReal_im] at him_pos; exact lt_irrefl 0 him_pos
      · rw [h1, Complex.ofReal_im] at him_pos; exact lt_irrefl 0 him_pos
    have hf_cont : ContinuousAt R_Q z :=
      hRQ_diff.continuousOn.continuousAt (hUopen.mem_nhds hz)
    have hg_cont : ContinuousAt (fun ζ : ℂ => R z₀ * (Q_c - (ζ - z₀) • R_Q ζ)) z :=
      continuousAt_const.mul
        (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).smul hf_cont))
    have h_eq_n : (fun n => R_Q (w n)) = fun n => R z₀ * (Q_c - (w n - z₀) • R_Q (w n)) :=
      funext fun n => h_on_U (w n) (hw_U n)
    have ht1 : Tendsto (fun n => R_Q (w n)) atTop (𝓝 (R_Q z)) := hf_cont.tendsto.comp hw_lim
    have ht2 : Tendsto (fun n => R_Q (w n)) atTop (𝓝 (R z₀ * (Q_c - (z - z₀) • R_Q z))) := by
      rw [h_eq_n]; exact hg_cont.tendsto.comp hw_lim
    exact tendsto_nhds_unique ht1 ht2

/-- `iteratedDeriv` of `f - g` on an open set where both are holomorphic. -/
lemma iteratedDeriv_sub_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → E}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    ∀ (j : ℕ) (z : ℂ), z ∈ U →
      iteratedDeriv j (fun w => f w - g w) z = iteratedDeriv j f z - iteratedDeriv j g z := by
  intro j
  induction j with
  | zero => intro z _; simp only [iteratedDeriv_zero]
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun w => f w - g w) =ᶠ[𝓝 z]
        fun w => iteratedDeriv j f w - iteratedDeriv j g w := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact ih w hw
    rw [hev.deriv_eq]
    have h1 := (differentiableOn_iteratedDeriv hU hf j).differentiableAt (hU.mem_nhds hz)
    have h2 := (differentiableOn_iteratedDeriv hU hg j).differentiableAt (hU.mem_nhds hz)
    exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv

/-- `iteratedDeriv` of `w ↦ c w • v` (holomorphic scalar times fixed vector). -/
lemma iteratedDeriv_smul_const_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set ℂ} (hU : IsOpen U) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (v : E) :
    ∀ (j : ℕ) (z : ℂ), z ∈ U →
      iteratedDeriv j (fun w => c w • v) z = (iteratedDeriv j c z) • v := by
  intro j z hz
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
    clm_iteratedDeriv L hU hc j z hz

set_option maxHeartbeats 1000000 in
/-- Pointwise bound on `‖(iteratedDeriv j M_raw z) v‖` by the `R10.y0Norm + ‖k‖ + ‖v‖` sum of the
filtered derivatives, valid at EVERY point `z ∈ U_strip` and EVERY order `j : ℕ`. -/
lemma holo_filtered_multiplier_derivs {a P M : ℝ} {ω w' : ℝ → ℝ}
    (ha : 0 < a) (Pr : CoupledProfile) (hP0 : 0 < P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {R R_Q : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Q_c : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Fa : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    {s C_r0 : ℝ} {z₀ : ℂ}
    (_hC_r0 : 0 ≤ C_r0)
    (hR0_dom : ∀ v, R10.pairFormDomain ha (R z₀ v))
    (hR0_sup : ∀ v, R10.stripSup ha P M (R z₀ v) ≤ C_r0 * ‖v‖)
    (hFa_dom : R10.pairFormDomain ha Fa)
    (hsP : s < P)
    (hRQ_diff : DifferentiableOn ℂ R_Q {z : ℂ | |z.re| < s})
    (hRQ_fac : ∀ z : ℂ, |z.re| < s → R_Q z = R z₀ * (Q_c - (z - z₀) • R_Q z)) :
    let U_strip : Set ℂ := {z : ℂ | |z.re| < s}
    ∃ (M_raw : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M)
      (pinOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ),
      DifferentiableOn ℂ M_raw U_strip ∧
      DifferentiableOn ℂ pinOp U_strip ∧
      (∀ z ∈ U_strip, ∀ v,
        R10.pairFormDomain ha (R_Q z v) ∧
        pinOp z v = R10.pinX ha ω P w' (R_Q z v) ∧
        ∃ hW : R10.pairFormDomain ha (R10.filterW ha ω P w' Fa z (R_Q z v)),
          M_raw z v = toY0C2 (M := M) ha Pr hP0
            (R10.filterW ha ω P w' Fa z (R_Q z v)) hW
            (R10.filterK ha ω P w' z (R_Q z v))
            (R10.filterV ha ω P w' z (R_Q z v))) ∧
      (∀ z ∈ U_strip, ∀ j : ℕ, ∀ v,
        let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
          fun w => R10.filterW ha ω P w' Fa w (R_Q w v)
        let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (R_Q w v)
        let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (R_Q w v)
        R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
        ‖(iteratedDeriv j M_raw z) v‖ ≤
          R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
            ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ∧
        (iteratedDeriv j pinOp z) v =
          iteratedDeriv j (fun w => R10.pinX ha ω P w' (R_Q w v)) z) := by
  intro U_strip
  have hUopen : IsOpen U_strip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  -- Constant bounded linear observation map `evalR0 : X² →L[ℂ] ObsSpace P M` via `R z₀`
  let evalR0_lin : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ] ObsSpace P M :=
    { toFun := fun v => obsMap (M := M) ha hP0 (R z₀ v) (hR0_dom v)
      map_add' := fun u v => by
        refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
        · show ouRep ha (R z₀ (u + v)).1 x.1 = ouRep ha (R z₀ u).1 x.1 + ouRep ha (R z₀ v).1 x.1
          rw [map_add, Prod.fst_add]
          exact ouRep_add_of_mem ha (hR0_dom u).1 (hR0_dom v).1
            (add_mem_formDomain ha (hR0_dom u).1 (hR0_dom v).1) x.2.1
        · show ouRep ha (R z₀ (u + v)).2 x.1 = ouRep ha (R z₀ u).2 x.1 + ouRep ha (R z₀ v).2 x.1
          rw [map_add, Prod.snd_add]
          exact ouRep_add_of_mem ha (hR0_dom u).2 (hR0_dom v).2
            (add_mem_formDomain ha (hR0_dom u).2 (hR0_dom v).2) x.2.1
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
        · show ouRep ha (R z₀ (c • u)).1 x.1 = c * ouRep ha (R z₀ u).1 x.1
          rw [map_smul, Prod.smul_fst]
          exact ouRep_smul_of_mem ha c (hR0_dom u).1 (smul_mem_formDomain ha c (hR0_dom u).1) x.2.1
        · show ouRep ha (R z₀ (c • u)).2 x.1 = c * ouRep ha (R z₀ u).2 x.1
          rw [map_smul, Prod.smul_snd]
          exact ouRep_smul_of_mem ha c (hR0_dom u).2 (smul_mem_formDomain ha c (hR0_dom u).2) x.2.1 }
  let evalR0 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ObsSpace P M :=
    evalR0_lin.mkContinuous C_r0 fun v => by
      show ‖obsMap (M := M) ha hP0 (R z₀ v) (hR0_dom v)‖ ≤ C_r0 * ‖v‖
      rw [norm_obsMap]; exact hR0_sup v
  -- Constant bounded linear weighted fuel-energy map `evalSE : X² →L[ℂ] X`
  let evalSE : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).comp
      (ContinuousLinearMap.fst ℂ _ _)
  let pinL : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
    R10.pinCLM a ω P w' hP0 hω hωs
  let obsFa : ObsSpace P M := obsMap (M := M) ha hP0 Fa hFa_dom
  -- Factor `S w = Q_c - (w - z₀) • R_Q w`
  let S : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
    fun w => Q_c - (w - z₀) • R_Q w
  have hS_diff : DifferentiableOn ℂ S U_strip :=
    (differentiableOn_const Q_c).sub
      ((differentiableOn_id.sub (differentiableOn_const z₀)).smul hRQ_diff)
  have hPne : ∀ w ∈ U_strip, w + (P : ℂ) ≠ 0 := fun w hw => by
    intro h0
    have hre : w.re + P = 0 := by
      have := congrArg Complex.re h0
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] using this
    have h1 := (abs_lt.mp (show |w.re| < s from hw)).1
    linarith only [hre, h1, hsP]
  -- Operator-valued multiplier blocks on `U_strip`
  let obsRQ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ObsSpace P M :=
    fun w => evalR0.comp (S w)
  let seRQ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    fun w => evalSE.comp (R_Q w)
  let pinOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
    fun w => pinL.comp (R_Q w)
  let kOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
    fun w => ((P : ℂ) / (w + (P : ℂ))) • pinOp w
  let vOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
    fun w => w • kOp w
  let WobsOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ObsSpace P M :=
    fun w => obsRQ w - (kOp w).smulRight obsFa
  let WseOp : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    fun w => seRQ w - (kOp w).smulRight (evalSE Fa)
  let M_raw : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M :=
    fun w => ((WobsOp w).prod (WseOp w)).prod ((kOp w).prod (vOp w))
  -- Holomorphy of every block on `U_strip`
  let X2 := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let compEvalR0 : (X2 →L[ℂ] X2) →L[ℂ] (X2 →L[ℂ] ObsSpace P M) :=
    LinearMap.mkContinuous
      { toFun := fun T => evalR0.comp T
        map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by simp
        map_smul' := fun c T => ContinuousLinearMap.ext fun v => by simp }
      ‖evalR0‖ (fun T => ContinuousLinearMap.opNorm_comp_le evalR0 T)
  let compEvalSE : (X2 →L[ℂ] X2) →L[ℂ] (X2 →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    LinearMap.mkContinuous
      { toFun := fun T => evalSE.comp T
        map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by simp
        map_smul' := fun c T => ContinuousLinearMap.ext fun v => by simp }
      ‖evalSE‖ (fun T => ContinuousLinearMap.opNorm_comp_le evalSE T)
  let compPinL : (X2 →L[ℂ] X2) →L[ℂ] (X2 →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun T => pinL.comp T
        map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by simp
        map_smul' := fun c T => ContinuousLinearMap.ext fun v => by simp }
      ‖pinL‖ (fun T => ContinuousLinearMap.opNorm_comp_le pinL T)
  have hobsRQ_diff : DifferentiableOn ℂ obsRQ U_strip :=
    compEvalR0.differentiable.comp_differentiableOn hS_diff
  have hseRQ_diff : DifferentiableOn ℂ seRQ U_strip :=
    compEvalSE.differentiable.comp_differentiableOn hRQ_diff
  have hpinOp_diff : DifferentiableOn ℂ pinOp U_strip :=
    compPinL.differentiable.comp_differentiableOn hRQ_diff
  have hrat_diff : DifferentiableOn ℂ (fun w : ℂ => (P : ℂ) / (w + (P : ℂ))) U_strip :=
    (differentiableOn_const _).div (differentiableOn_id.add (differentiableOn_const _)) hPne
  have hkOp_diff : DifferentiableOn ℂ kOp U_strip := hrat_diff.smul hpinOp_diff
  have hvOp_diff : DifferentiableOn ℂ vOp U_strip := differentiableOn_id.smul hkOp_diff
  let smulRight_obs : (X2 →L[ℂ] ℂ) →L[ℂ] (X2 →L[ℂ] ObsSpace P M) :=
    LinearMap.mkContinuous
      { toFun := fun f => f.smulRight obsFa
        map_add' := fun f₁ f₂ => ContinuousLinearMap.ext fun v => by simp [add_smul]
        map_smul' := fun c f => ContinuousLinearMap.ext fun v => by simp [mul_smul] }
      ‖obsFa‖ (fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        show ‖f v • obsFa‖ ≤ ‖obsFa‖ * ‖f‖ * ‖v‖
        rw [norm_smul]
        calc ‖f v‖ * ‖obsFa‖ ≤ (‖f‖ * ‖v‖) * ‖obsFa‖ :=
              mul_le_mul_of_nonneg_right (f.le_opNorm v) (norm_nonneg _)
          _ = ‖obsFa‖ * ‖f‖ * ‖v‖ := by ring)
  let smulRight_se : (X2 →L[ℂ] ℂ) →L[ℂ] (X2 →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    LinearMap.mkContinuous
      { toFun := fun f => f.smulRight (evalSE Fa)
        map_add' := fun f₁ f₂ => ContinuousLinearMap.ext fun v => by simp [add_smul]
        map_smul' := fun c f => ContinuousLinearMap.ext fun v => by simp [mul_smul] }
      ‖evalSE Fa‖ (fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        show ‖f v • evalSE Fa‖ ≤ ‖evalSE Fa‖ * ‖f‖ * ‖v‖
        rw [norm_smul]
        calc ‖f v‖ * ‖evalSE Fa‖ ≤ (‖f‖ * ‖v‖) * ‖evalSE Fa‖ :=
              mul_le_mul_of_nonneg_right (f.le_opNorm v) (norm_nonneg _)
          _ = ‖evalSE Fa‖ * ‖f‖ * ‖v‖ := by ring)
  have hWobs_diff : DifferentiableOn ℂ WobsOp U_strip :=
    hobsRQ_diff.sub (smulRight_obs.differentiable.comp_differentiableOn hkOp_diff)
  have hWse_diff : DifferentiableOn ℂ WseOp U_strip :=
    hseRQ_diff.sub (smulRight_se.differentiable.comp_differentiableOn hkOp_diff)
  let prodCLM1 : ((X2 →L[ℂ] ObsSpace P M) × (X2 →L[ℂ] Lp ℂ 2 (ouMeasure a))) →L[ℂ]
      (X2 →L[ℂ] Y0Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun p q => ContinuousLinearMap.ext fun v => rfl
        map_smul' := fun c p => ContinuousLinearMap.ext fun v => rfl }
      1 (fun p => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
        show ‖(p.1 v, p.2 v)‖ ≤ ‖p‖ * ‖v‖
        rw [Prod.norm_def]
        exact max_le
          ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
          ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))
  let prodCLM2 : ((X2 →L[ℂ] ℂ) × (X2 →L[ℂ] ℂ)) →L[ℂ] (X2 →L[ℂ] (ℂ × ℂ)) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun p q => ContinuousLinearMap.ext fun v => rfl
        map_smul' := fun c p => ContinuousLinearMap.ext fun v => rfl }
      1 (fun p => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
        show ‖(p.1 v, p.2 v)‖ ≤ ‖p‖ * ‖v‖
        rw [Prod.norm_def]
        exact max_le
          ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
          ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))
  let prodCLM3 : ((X2 →L[ℂ] Y0Space a P M) × (X2 →L[ℂ] (ℂ × ℂ))) →L[ℂ]
      (X2 →L[ℂ] Y0C2Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun p q => ContinuousLinearMap.ext fun v => rfl
        map_smul' := fun c p => ContinuousLinearMap.ext fun v => rfl }
      1 (fun p => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
        show ‖(p.1 v, p.2 v)‖ ≤ ‖p‖ * ‖v‖
        rw [Prod.norm_def]
        exact max_le
          ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
          ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))
  have hMraw_diff : DifferentiableOn ℂ M_raw U_strip :=
    prodCLM3.differentiable.comp_differentiableOn
      ((prodCLM1.differentiable.comp_differentiableOn (hWobs_diff.prodMk hWse_diff)).prodMk
        (prodCLM2.differentiable.comp_differentiableOn (hkOp_diff.prodMk hvOp_diff)))
  -- Pointwise identities on `U_strip`
  have hRQ_dom : ∀ z ∈ U_strip, ∀ v, R10.pairFormDomain ha (R_Q z v) := fun z hz v => by
    have h1 : R_Q z v = R z₀ (S z v) := by
      have := congrArg (fun T => T v) (hRQ_fac z hz)
      simpa only [S, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this
    rw [h1]; exact hR0_dom (S z v)
  have hpin_eq : ∀ z ∈ U_strip, ∀ v, pinOp z v = R10.pinX ha ω P w' (R_Q z v) := fun z hz v =>
    (R10.pinX_eq_pinCLM hP0 hω hωs (hRQ_dom z hz v).2).symm
  have hk_eq : ∀ z ∈ U_strip, ∀ v, kOp z v = R10.filterK ha ω P w' z (R_Q z v) := fun z hz v => by
    show ((P : ℂ) / (z + (P : ℂ))) * pinOp z v = _
    rw [hpin_eq z hz v]; rfl
  have hv_eq : ∀ z ∈ U_strip, ∀ v, vOp z v = R10.filterV ha ω P w' z (R_Q z v) := fun z hz v => by
    show z * kOp z v = _
    rw [hk_eq z hz v]; rfl
  refine ⟨M_raw, pinOp, hMraw_diff, hpinOp_diff, ?_, ?_⟩
  · intro z hz v
    refine ⟨hRQ_dom z hz v, hpin_eq z hz v, (hRQ_dom z hz v).sub (hFa_dom.smul _), ?_⟩
    have h1 : R_Q z v = R z₀ (S z v) := by
      have := congrArg (fun T => T v) (hRQ_fac z hz)
      simpa only [S, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this
    have hWobs_at : WobsOp z v = obsMap (M := M) ha hP0
        (R10.filterW ha ω P w' Fa z (R_Q z v))
        ((hRQ_dom z hz v).sub (hFa_dom.smul _)) := by
      show evalR0 (S z v) - kOp z v • obsFa = _
      have hev : evalR0 (S z v) = obsMap (M := M) ha hP0 (R_Q z v) (hRQ_dom z hz v) := by
        refine BoundedContinuousFunction.ext fun x => ?_
        show (ouRep ha (R z₀ (S z v)).1 x.1, ouRep ha (R z₀ (S z v)).2 x.1) =
          (ouRep ha (R_Q z v).1 x.1, ouRep ha (R_Q z v).2 x.1)
        rw [← h1]
      rw [hev, hk_eq z hz v, ← obsMap_smul, ← obsMap_sub]; rfl
    have hWse_at : WseOp z v = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P w' Fa z (R_Q z v)).1 := by
      show evalSE (R_Q z v) - kOp z v • evalSE Fa = _
      rw [hk_eq z hz v, ← map_smul, ← map_sub]; rfl
    show ((WobsOp z v, WseOp z v), (kOp z v, vOp z v)) = _
    unfold toY0C2
    rw [hWobs_at, hWse_at, hk_eq z hz v, hv_eq z hz v]
  · intro z hz j v
    let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
      fun w => R10.filterW ha ω P w' Fa w (R_Q w v)
    let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (R_Q w v)
    let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (R_Q w v)
    have hSv_diff : DifferentiableOn ℂ (fun w => S w v) U_strip :=
      differentiableOn_resolvent_apply hS_diff v
    have hRQv_diff : DifferentiableOn ℂ (fun w => R_Q w v) U_strip :=
      differentiableOn_resolvent_apply hRQ_diff v
    have hkv_diff : DifferentiableOn ℂ (fun w => kOp w v) U_strip :=
      fun w hw => (ContinuousLinearMap.apply ℂ ℂ v).differentiableAt.comp_differentiableWithinAt w
        (hkOp_diff w hw)
    have hvv_diff : DifferentiableOn ℂ (fun w => vOp w v) U_strip :=
      fun w hw => (ContinuousLinearMap.apply ℂ ℂ v).differentiableAt.comp_differentiableWithinAt w
        (hvOp_diff w hw)
    have hWobsv_diff : DifferentiableOn ℂ (fun w => WobsOp w v) U_strip :=
      fun w hw => (ContinuousLinearMap.apply ℂ _ v).differentiableAt.comp_differentiableWithinAt w
        (hWobs_diff w hw)
    have hWsev_diff : DifferentiableOn ℂ (fun w => WseOp w v) U_strip :=
      fun w hw => (ContinuousLinearMap.apply ℂ _ v).differentiableAt.comp_differentiableWithinAt w
        (hWse_diff w hw)
    -- `Wf =ᶠ[𝓝 z] fun w => R z₀ (S w v) - kOp w v • Fa`
    have hWf_ev : Wf =ᶠ[𝓝 z] fun w => R z₀ (S w v) - kOp w v • Fa := by
      filter_upwards [hUopen.mem_nhds hz] with w hw
      have h1 : R_Q w v = R z₀ (S w v) := by
        have := congrArg (fun T => T v) (hRQ_fac w hw)
        simpa only [S, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this
      show R_Q w v - R10.filterK ha ω P w' w (R_Q w v) • Fa = _
      rw [← hk_eq w hw v, h1]
    have hkf_ev : kf =ᶠ[𝓝 z] fun w => kOp w v := by
      filter_upwards [hUopen.mem_nhds hz] with w hw; exact (hk_eq w hw v).symm
    have hvf_ev : vf =ᶠ[𝓝 z] fun w => vOp w v := by
      filter_upwards [hUopen.mem_nhds hz] with w hw; exact (hv_eq w hw v).symm
    have hpinf_ev : (fun w => R10.pinX ha ω P w' (R_Q w v)) =ᶠ[𝓝 z] fun w => pinOp w v := by
      filter_upwards [hUopen.mem_nhds hz] with w hw; exact (hpin_eq w hw v).symm
    have hR0Sv_diff : DifferentiableOn ℂ (fun w => R z₀ (S w v)) U_strip :=
      (R z₀).differentiable.comp_differentiableOn hSv_diff
    have hkFa_diff : DifferentiableOn ℂ (fun w => kOp w v • Fa) U_strip :=
      hkv_diff.smul (differentiableOn_const Fa)
    -- Compute `iteratedDeriv j Wf z` explicitly
    have hWf_der : iteratedDeriv j Wf z =
        R z₀ (iteratedDeriv j (fun w => S w v) z) - (iteratedDeriv j kf z) • Fa := by
      rw [hWf_ev.iteratedDeriv_eq, iteratedDeriv_sub_holo hUopen hR0Sv_diff hkFa_diff j z hz,
        clm_iteratedDeriv (R z₀) hUopen hSv_diff j z hz,
        iteratedDeriv_smul_const_holo hUopen hkv_diff Fa j z hz, hkf_ev.iteratedDeriv_eq]
    have hWdom : R10.pairFormDomain ha (iteratedDeriv j Wf z) := by
      rw [hWf_der]
      exact (hR0_dom _).sub (hFa_dom.smul _)
    -- Identify all 4 coordinates of `(iteratedDeriv j M_raw z) v`
    have hMv_eq : (iteratedDeriv j M_raw z) v =
        iteratedDeriv j (fun w => M_raw w v) z :=
      (clm_iteratedDeriv (ContinuousLinearMap.apply ℂ (Y0C2Space a P M) v) hUopen hMraw_diff j z hz).symm
    have hMv_diff : DifferentiableOn ℂ (fun w => M_raw w v) U_strip :=
      (ContinuousLinearMap.apply ℂ (Y0C2Space a P M) v).differentiable.comp_differentiableOn hMraw_diff
    have hfst_diff : DifferentiableOn ℂ (fun w => (M_raw w v).1) U_strip :=
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ)).differentiable.comp_differentiableOn hMv_diff
    have hsnd_diff : DifferentiableOn ℂ (fun w => (M_raw w v).2) U_strip :=
      (ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).differentiable.comp_differentiableOn hMv_diff
    have h11 : ((iteratedDeriv j M_raw z) v).1.1 =
        obsMap (M := M) ha hP0 (iteratedDeriv j Wf z) hWdom := by
      have hc1 := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ)) hUopen hMv_diff j z hz
      have hc2 := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a))) hUopen hfst_diff j z hz
      have h1 : ((iteratedDeriv j M_raw z) v).1.1 =
          iteratedDeriv j (fun w => ContinuousLinearMap.fst ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)) ((M_raw w v).1)) z := by
        calc ((iteratedDeriv j M_raw z) v).1.1
            = (ContinuousLinearMap.fst ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)))
                ((ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ)) (iteratedDeriv j (fun w => M_raw w v) z)) := by
              rw [← hMv_eq]; rfl
          _ = (ContinuousLinearMap.fst ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)))
                (iteratedDeriv j (fun w => (M_raw w v).1) z) := by rw [← hc1]; rfl
          _ = _ := hc2.symm
      rw [h1]
      have hWobs_fn : (fun w => ContinuousLinearMap.fst ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)) ((M_raw w v).1)) =
          fun w => evalR0 (S w v) - kOp w v • obsFa :=
        funext fun _ => rfl
      have h_obs1 : DifferentiableOn ℂ (fun w => evalR0 (S w v)) U_strip :=
        evalR0.differentiable.comp_differentiableOn hSv_diff
      have h_obs2 : DifferentiableOn ℂ (fun w => kOp w v • obsFa) U_strip :=
        hkv_diff.smul (differentiableOn_const obsFa)
      rw [hWobs_fn, iteratedDeriv_sub_holo hUopen h_obs1 h_obs2 j z hz,
        clm_iteratedDeriv evalR0 hUopen hSv_diff j z hz,
        iteratedDeriv_smul_const_holo hUopen hkv_diff obsFa j z hz, ← hkf_ev.iteratedDeriv_eq]
      have hsub := obsMap_sub (M := M) (hP0 := hP0)
        (hR0_dom (iteratedDeriv j (fun w => S w v) z))
        (hFa_dom.smul (iteratedDeriv j kf z))
      rw [obsMap_smul (hU := hFa_dom)] at hsub
      refine BoundedContinuousFunction.ext fun x => ?_
      have hx := congrArg (fun f : ObsSpace P M => f.toBCF x) hsub
      rw [obsMap_apply] at hx
      change (obsMap (M := M) ha hP0 (R z₀ (iteratedDeriv j (fun w => S w v) z)) (hR0_dom _) -
            iteratedDeriv j kf z • obsMap (M := M) ha hP0 Fa hFa_dom).toBCF x =
        (obsMap (M := M) ha hP0 (iteratedDeriv j Wf z) hWdom).toBCF x
      rw [← hx, obsMap_apply, hWf_der]
    have h12 : ((iteratedDeriv j M_raw z) v).1.2 =
        evalSE (iteratedDeriv j Wf z) := by
      have hc1 := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ)) hUopen hMv_diff j z hz
      have hc2 := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a))) hUopen hfst_diff j z hz
      have h1 : ((iteratedDeriv j M_raw z) v).1.2 =
          iteratedDeriv j (fun w => ContinuousLinearMap.snd ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)) ((M_raw w v).1)) z := by
        calc ((iteratedDeriv j M_raw z) v).1.2
            = (ContinuousLinearMap.snd ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)))
                ((ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ)) (iteratedDeriv j (fun w => M_raw w v) z)) := by
              rw [← hMv_eq]; rfl
          _ = (ContinuousLinearMap.snd ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)))
                (iteratedDeriv j (fun w => (M_raw w v).1) z) := by rw [← hc1]; rfl
          _ = _ := hc2.symm
      rw [h1]
      have hWse_ev : (fun w => ContinuousLinearMap.snd ℂ (ObsSpace P M) (Lp ℂ 2 (ouMeasure a)) ((M_raw w v).1)) =ᶠ[𝓝 z]
          fun w => evalSE (Wf w) := by
        filter_upwards [hUopen.mem_nhds hz] with w hw
        show evalSE (R_Q w v) - kOp w v • evalSE Fa = evalSE (R_Q w v - R10.filterK ha ω P w' w (R_Q w v) • Fa)
        rw [hk_eq w hw v, map_sub, map_smul]
      have hWf_diff : DifferentiableOn ℂ Wf U_strip := by
        intro w hw
        have hev : Wf =ᶠ[𝓝 w] fun ζ => R z₀ (S ζ v) - kOp ζ v • Fa := by
          filter_upwards [hUopen.mem_nhds hw] with ζ hζ
          have h1 : R_Q ζ v = R z₀ (S ζ v) := by
            have := congrArg (fun T => T v) (hRQ_fac ζ hζ)
            simpa only [S, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this
          show R_Q ζ v - R10.filterK ha ω P w' ζ (R_Q ζ v) • Fa = _
          rw [← hk_eq ζ hζ v, h1]
        exact (hev.differentiableAt_iff.mpr
          ((hR0Sv_diff.sub hkFa_diff).differentiableAt (hUopen.mem_nhds hw))).differentiableWithinAt
      rw [hWse_ev.iteratedDeriv_eq, clm_iteratedDeriv evalSE hUopen hWf_diff j z hz]
    have h21 : ((iteratedDeriv j M_raw z) v).2.1 = iteratedDeriv j kf z := by
      have hc1 := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)) hUopen hMv_diff j z hz
      have hc2 := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ ℂ ℂ) hUopen hsnd_diff j z hz
      have h1 : ((iteratedDeriv j M_raw z) v).2.1 = iteratedDeriv j (fun w => kOp w v) z := by
        calc ((iteratedDeriv j M_raw z) v).2.1
            = (ContinuousLinearMap.fst ℂ ℂ ℂ)
                ((ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)) (iteratedDeriv j (fun w => M_raw w v) z)) := by
              rw [← hMv_eq]; rfl
          _ = (ContinuousLinearMap.fst ℂ ℂ ℂ) (iteratedDeriv j (fun w => (M_raw w v).2) z) := by
              rw [← hc1]; rfl
          _ = _ := hc2.symm
      rw [h1]
      exact (hkf_ev.iteratedDeriv_eq (n := j)).symm
    have h22 : ((iteratedDeriv j M_raw z) v).2.2 = iteratedDeriv j vf z := by
      have hc1 := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)) hUopen hMv_diff j z hz
      have hc2 := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ ℂ ℂ) hUopen hsnd_diff j z hz
      have h1 : ((iteratedDeriv j M_raw z) v).2.2 = iteratedDeriv j (fun w => vOp w v) z := by
        calc ((iteratedDeriv j M_raw z) v).2.2
            = (ContinuousLinearMap.snd ℂ ℂ ℂ)
                ((ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)) (iteratedDeriv j (fun w => M_raw w v) z)) := by
              rw [← hMv_eq]; rfl
          _ = (ContinuousLinearMap.snd ℂ ℂ ℂ) (iteratedDeriv j (fun w => (M_raw w v).2) z) := by
              rw [← hc1]; rfl
          _ = _ := hc2.symm
      rw [h1]
      exact (hvf_ev.iteratedDeriv_eq (n := j)).symm
    refine ⟨hWdom, ?_, ?_⟩
    · have heq : (iteratedDeriv j M_raw z) v =
          toY0C2 (M := M) ha Pr hP0 (iteratedDeriv j Wf z) hWdom
            (iteratedDeriv j kf z) (iteratedDeriv j vf z) := by
        apply Prod.ext
        · apply Prod.ext
          · exact h11
          · exact h12
        · apply Prod.ext
          · exact h21
          · exact h22
      rw [heq]
      exact norm_toY0C2_le hWdom (iteratedDeriv j kf z) (iteratedDeriv j vf z)
    · have hcp := clm_iteratedDeriv (ContinuousLinearMap.apply ℂ ℂ v) hUopen hpinOp_diff j z hz
      change (ContinuousLinearMap.apply ℂ ℂ v) (iteratedDeriv j pinOp z) = _
      rw [← hcp]
      exact (hpinf_ev.iteratedDeriv_eq (n := j)).symm

end HoloMultipliers

/-! ### Section 3: Dyadic weight sum and 5-band-to-dyadic inversion helper -/

section DyadicGlue

/-- Dyadic amplitude weight `A(j) = 1` for `2^j a ≤ T_hi` and `(T_hi / (2^j a))^(3/4)` above. -/
noncomputable def highDyadicWeight (a T_hi : ℝ) (j : ℕ) : ℝ :=
  if Dyadic.rad a j ≤ T_hi then 1 else (T_hi / Dyadic.rad a j) ^ (3 / 4 : ℝ)

lemma highDyadicWeight_nonneg {a T_hi : ℝ} (ha : 0 < a) (hT : 0 ≤ T_hi) (j : ℕ) :
    0 ≤ highDyadicWeight a T_hi j := by
  unfold highDyadicWeight
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg (div_nonneg hT (Dyadic.rad_pos ha j).le) _

/-- Summability and `O(a)` total sum of the dyadic weights `highDyadicWeight a (16000 * P ^ 2)`
for `P = Pstar a` (`a ≥ 100`). -/
lemma highDyadicWeight_summable_and_tsum {a P : ℝ} (ha100 : 100 ≤ a) (hP1 : 1 ≤ P)
    (hP_up : P ≤ 4 * Real.sqrt a * Real.exp (a / 2)) :
    let T_hi : ℝ := 16000 * P ^ 2
    Summable (highDyadicWeight a T_hi) ∧
    ∑' j, highDyadicWeight a T_hi j ≤ 10 * a := by
  intro T_hi
  have ha : 0 < a := by linarith only [ha100]
  have ha1 : 1 ≤ a := by linarith only [ha100]
  have hP0 : 0 < P := by linarith only [hP1]
  have hT0 : 0 < T_hi := by dsimp only [T_hi]; positivity
  -- Threshold index `J₀` with `2^J₀ * a ≥ T_hi` and `J₀ ≤ 4 * a + 30`
  let J₀ : ℕ := Nat.ceil (max 0 (Real.logb 2 (T_hi / a))) + 1
  have h2J₀ : T_hi ≤ Dyadic.rad a J₀ := by
    have hlog_le : Real.logb 2 (T_hi / a) ≤ (J₀ : ℝ) := by
      have h0 : Real.logb 2 (T_hi / a) ≤ max 0 (Real.logb 2 (T_hi / a)) := le_max_right _ _
      have h1 : max 0 (Real.logb 2 (T_hi / a)) ≤ (Nat.ceil (max 0 (Real.logb 2 (T_hi / a))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 (Real.logb 2 (T_hi / a))) : ℝ) ≤ (J₀ : ℝ) := by
        dsimp only [J₀]; push_cast; linarith
      exact h0.trans (h1.trans h2)
    have hpow : T_hi / a ≤ (2 : ℝ) ^ J₀ := by
      have h1 : T_hi / a = (2 : ℝ) ^ (Real.logb 2 (T_hi / a)) :=
        (Real.rpow_logb two_pos (by norm_num) (div_pos hT0 ha)).symm
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    unfold Dyadic.rad
    exact (div_le_iff₀ ha).mp hpow
  -- Geometric majorant `r = 2 ^ (-3/4) < 1`
  let r : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have htail_le : ∀ k : ℕ, highDyadicWeight a T_hi (J₀ + k) ≤ r ^ k := fun k => by
    have hrad : Dyadic.rad a (J₀ + k) = (2 : ℝ) ^ k * Dyadic.rad a J₀ := by
      unfold Dyadic.rad; rw [pow_add]; ring
    have hge : (2 : ℝ) ^ k * T_hi ≤ Dyadic.rad a (J₀ + k) := by
      rw [hrad]; exact mul_le_mul_of_nonneg_left h2J₀ (by positivity)
    have hrk : r ^ k = (1 / (2 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by
      dsimp only [r]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 4 : ℝ))) k, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
      congr 1; ring
    have hratio : T_hi / Dyadic.rad a (J₀ + k) ≤ 1 / (2 : ℝ) ^ k := by
      rw [div_le_div_iff₀ (Dyadic.rad_pos ha _) (by positivity), one_mul]
      linarith only [hge]
    unfold highDyadicWeight
    split_ifs with hle
    · -- Only possible if `k = 0` and `Dyadic.rad a J₀ = T_hi`, in which case `r^0 = 1`!
      have hk0 : k = 0 := by
        by_contra hne
        have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
          have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) this
        have hlt : T_hi < Dyadic.rad a (J₀ + k) := by nlinarith only [hge, h2k, hT0]
        linarith only [hle, hlt]
      subst hk0; simp
    · rw [hrk]
      exact Real.rpow_le_rpow (div_nonneg hT0.le (Dyadic.rad_pos ha _).le) hratio (by norm_num)
  have hA_le_one : ∀ j : ℕ, highDyadicWeight a T_hi j ≤ 1 := fun j => by
    unfold highDyadicWeight
    split_ifs with hle
    · exact le_rfl
    · push Not at hle
      exact Real.rpow_le_one (div_nonneg hT0.le (Dyadic.rad_pos ha j).le)
        ((div_le_one (Dyadic.rad_pos ha j)).mpr hle.le) (by norm_num)
  have hsum_tail : Summable (fun k : ℕ => highDyadicWeight a T_hi (J₀ + k)) :=
    (summable_geometric_of_lt_one hr0.le hr1).of_nonneg_of_le
      (fun k => highDyadicWeight_nonneg ha hT0.le (J₀ + k)) htail_le
  have hsum : Summable (highDyadicWeight a T_hi) :=
    (summable_nat_add_iff J₀).mp (by simpa only [add_comm] using hsum_tail)
  refine ⟨hsum, ?_⟩
  have hsplit : ∑' j, highDyadicWeight a T_hi j =
      (∑ j ∈ Finset.range J₀, highDyadicWeight a T_hi j) +
      ∑' k, highDyadicWeight a T_hi (k + J₀) :=
    (hsum.sum_add_tsum_nat_add J₀).symm
  have hhead : ∑ j ∈ Finset.range J₀, highDyadicWeight a T_hi j ≤ (J₀ : ℝ) := by
    calc _ ≤ ∑ _j ∈ Finset.range J₀, (1 : ℝ) := Finset.sum_le_sum fun j _ => hA_le_one j
      _ = (J₀ : ℝ) := by simp
  have htail_sum : ∑' k, highDyadicWeight a T_hi (k + J₀) ≤ (1 - r)⁻¹ := by
    calc ∑' k, highDyadicWeight a T_hi (k + J₀)
        = ∑' k, highDyadicWeight a T_hi (J₀ + k) := by
          congr 1; ext k; rw [add_comm]
      _ ≤ ∑' k, r ^ k :=
          hsum_tail.tsum_le_tsum htail_le (summable_geometric_of_lt_one hr0.le hr1)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0.le hr1
  have hr_inv : (1 - r)⁻¹ ≤ 3 := by
    have hr_le : r ≤ 2 / 3 := by
      have h4 : r ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) h4
    rw [inv_le_iff_one_le_mul₀ (by linarith only [hr1])]
    linarith only [hr_le]
  -- Bound `J₀ ≤ 4 * a + 40` using `T_hi / a = 16000 * P^2 / a ≤ 256000 * exp a`
  have hJ0_le : (J₀ : ℝ) ≤ 4 * a + 40 := by
    have hTa : T_hi / a ≤ 256000 * Real.exp a := by
      have hP2 : P ^ 2 ≤ 16 * a * Real.exp a := by
        calc P ^ 2 ≤ (4 * Real.sqrt a * Real.exp (a / 2)) ^ 2 :=
              pow_le_pow_left₀ hP0.le hP_up 2
          _ = 16 * (Real.sqrt a) ^ 2 * (Real.exp (a / 2)) ^ 2 := by ring
          _ = 16 * a * Real.exp a := by
              rw [Real.sq_sqrt ha.le, ← Real.exp_nat_mul]; congr 2; ring
      dsimp only [T_hi]
      calc 16000 * P ^ 2 / a ≤ 16000 * (16 * a * Real.exp a) / a :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (by norm_num)) ha.le
        _ = 256000 * Real.exp a := by field_simp [ha.ne']; ring
    have hlog_le : Real.log (T_hi / a) ≤ Real.log 256000 + a := by
      have h1 := Real.log_le_log (div_pos hT0 ha) hTa
      rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp] at h1
      exact h1
    have hlog64 : Real.log 256000 ≤ 18 := by
      have h1 : (256000 : ℝ) ≤ Real.exp 18 := by
        have h2 := Real.pow_div_factorial_le_exp (18 : ℝ) (by norm_num) 9
        norm_num [Nat.factorial] at h2; linarith only [h2]
      exact (Real.log_le_log (by norm_num) h1).trans (le_of_eq (Real.log_exp 18))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h2 := Real.exp_one_lt_d9
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith only [h2]
        exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le_two hsq
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hlogb : Real.logb 2 (T_hi / a) ≤ 2 * (18 + a) := by
      unfold Real.logb
      have hnum : Real.log (T_hi / a) ≤ 18 + a := by linarith only [hlog_le, hlog64]
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [hnum, hlog2, ha]
    have hceil := Nat.ceil_lt_add_one (le_max_left 0 (Real.logb 2 (T_hi / a)))
    have hmax_le : max 0 (Real.logb 2 (T_hi / a)) ≤ 2 * (18 + a) :=
      max_le (by linarith only [ha]) hlogb
    dsimp only [J₀]; push_cast; linarith only [hceil, hmax_le, ha]
  linarith only [hsplit, hhead, htail_sum, hr_inv, hJ0_le, ha100]

/-- Convert five-band derivative bounds (`k ≤ 2`) on the closed vertical strip `|Re z| ≤ b a`
into an integrable inverse Fourier kernel with exponential pointwise and moment bounds via
`Dyadic.dyadic_inversion` and `Dyadic.bounded_of_decay`. -/
lemma dyadic_inversion_of_five_bands :
    ∃ C_dy : ℝ, 0 < C_dy ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {a P Ps b c B_max Astar D_base : ℝ} {M : ℂ → E},
        100 ≤ a → 1 ≤ P → a ≤ P →
        P ≤ 4 * Real.sqrt a * Real.exp (a / 2) →
        0 < c → c < b → b < 1 / 64 →
        2 ≤ B_max → 0 ≤ D_base →
        DifferentiableOn ℂ M {z : ℂ | |z.re| < a / 64} →
        (∀ z : ℂ, |z.re| ≤ b * a → |z.im| ≤ B_max * a → ∀ k : ℕ, k ≤ 2 →
          ‖iteratedDeriv k M z‖ ≤ D_base / a ^ k) →
        (∀ z : ℂ, |z.re| ≤ b * a → B_max * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 → ∀ k : ℕ, k ≤ 2 →
          ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k) →
        (∀ z : ℂ, |z.re| ≤ b * a → Astar * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
          ∀ k : ℕ, k ≤ 2 → ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k) →
        (∀ z : ℂ, |z.re| ≤ b * a → Ps ^ 2 / (2 * a ^ 12) ≤ ‖z‖ → |z.im| ≤ 8000 * P ^ 2 →
          ∀ k : ℕ, k ≤ 2 → ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k) →
        (∀ z : ℂ, |z.re| ≤ b * a → 8000 * P ^ 2 ≤ |z.im| → ∀ k : ℕ, k ≤ 2 →
          ‖iteratedDeriv k M z‖ ≤ D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) →
        let C_band : ℝ := max ((2 * B_max) ^ 2) 4
        ∃ K : ℝ → E, Integrable K ∧
          (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K t = M (ω * I)) ∧
          (∀ t : ℝ, t ≠ 0 →
            |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ 10 * C_dy * C_band * D_base * a) ∧
          ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
              10 * C_dy * C_band * ((q.factorial : ℝ) / (b - c) ^ q) * D_base * a / a ^ q := by
  obtain ⟨C_dy, hC_dy, hdy⟩ := Dyadic.dyadic_inversion.{0}
  refine ⟨C_dy, hC_dy, ?_⟩
  intro E _ _ _ a P Ps b c B_max Astar D_base M ha100 hP1 haP hP_up hc0 hcb hb64 hB2 hD0
    hM_diff hBand1 hBand2 hBand3 hBand4 hBand5
  dsimp only
  have ha : 0 < a := by linarith only [ha100]
  have hP0 : 0 < P := by linarith only [hP1]
  have hb0 : 0 < b := lt_trans hc0 hcb
  let T_hi : ℝ := 16000 * P ^ 2
  have hT0 : 0 < T_hi := by dsimp only [T_hi]; positivity
  let A : ℕ → ℝ := highDyadicWeight a T_hi
  obtain ⟨hA_sum, hA_tsum⟩ := highDyadicWeight_summable_and_tsum ha100 hP1 hP_up
  have hA_nn : ∀ j, 0 ≤ A j := fun j => highDyadicWeight_nonneg ha hT0.le j
  let C_band : ℝ := max ((2 * B_max) ^ 2) 4
  have hCband_ge4 : 4 ≤ C_band := le_max_right _ _
  have hCband_pos : 0 < C_band := by linarith only [hCband_ge4]
  let D_tot : ℝ := C_band * D_base
  have hDtot0 : 0 ≤ D_tot := mul_nonneg hCband_pos.le hD0
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  have hUopen : IsOpen U_strip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hsub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_strip := fun z hz => by
    show |z.re| < a / 64
    have : b * a < (1 / 64) * a := mul_lt_mul_of_pos_right hb64 ha
    linarith only [hz, this]
  -- Uniform boundedness on the closed strip via `Dyadic.bounded_of_decay`
  obtain ⟨Bd, hBd⟩ := Dyadic.bounded_of_decay hsub hM_diff (by
    let T_dec : ℝ := max (8000 * P ^ 2) ((D_base + 1) ^ (4 / 3 : ℝ) * P ^ 2)
    refine ⟨T_dec, fun z hre him => ?_⟩
    have h8000 : 8000 * P ^ 2 ≤ |z.im| := (le_max_left _ _).trans him
    have hD1 : (D_base + 1) ^ (4 / 3 : ℝ) * P ^ 2 ≤ |z.im| := (le_max_right _ _).trans him
    have hzi0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) h8000
    have h0 := hBand5 z hre h8000 0 (by norm_num)
    rw [iteratedDeriv_zero, pow_zero, div_one] at h0
    have hrat : P ^ 2 / |z.im| ≤ (D_base + 1) ^ (-(4 / 3 : ℝ)) := by
      have hD1_pos : 0 < (D_base + 1) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hD0]) _
      have hinv_eq : (D_base + 1) ^ (-(4 / 3 : ℝ)) * (D_base + 1) ^ (4 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by linarith only [hD0])]; norm_num
      rw [div_le_iff₀ hzi0]
      calc P ^ 2 = (D_base + 1) ^ (-(4 / 3 : ℝ)) * ((D_base + 1) ^ (4 / 3 : ℝ) * P ^ 2) := by
            rw [← mul_assoc, hinv_eq, one_mul]
        _ ≤ (D_base + 1) ^ (-(4 / 3 : ℝ)) * |z.im| :=
            mul_le_mul_of_nonneg_left hD1 (Real.rpow_nonneg (by linarith only [hD0]) _)
    have hrpow : (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) ≤ (D_base + 1)⁻¹ := by
      calc (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ)
          ≤ ((D_base + 1) ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hrat (by norm_num)
        _ = (D_base + 1) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_mul (by linarith only [hD0])]; norm_num
        _ = (D_base + 1)⁻¹ := Real.rpow_neg_one _
    calc ‖M z‖ ≤ D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) := h0
      _ ≤ D_base * (D_base + 1)⁻¹ := mul_le_mul_of_nonneg_left hrpow hD0
      _ = D_base / (D_base + 1) := by rw [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by linarith only [hD0])).mpr (by linarith only [hD0]))
  -- Check the dyadic band hypothesis for every `σ ∈ {-b a, b a}`, `j : ℕ`, `ω ∈ band a j`, `k ≤ 2`
  have hband_k : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ Dyadic.band a j,
      ∀ k : ℕ, k ≤ 2 →
        ‖iteratedDeriv k M ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ D_tot * A j / Dyadic.rad a j ^ k := by
    intro σ hσ j ω hω k hk
    let z : ℂ := (σ : ℂ) + (ω : ℂ) * I
    have hzre : z.re = σ := by simp [z]
    have hzim : z.im = ω := by simp [z]
    have hre : |z.re| ≤ b * a := by
      rw [hzre]
      rcases hσ with rfl | rfl
      · rw [abs_neg, abs_of_pos (mul_pos hb0 ha)]
      · rw [abs_of_pos (mul_pos hb0 ha)]
    have hrad0 : 0 < Dyadic.rad a j := Dyadic.rad_pos ha j
    cases j with
    | zero =>
      have hω2 : |z.im| ≤ 2 * a := by rw [hzim]; exact hω
      have hωB : |z.im| ≤ B_max * a := hω2.trans (mul_le_mul_of_nonneg_right hB2 ha.le)
      have hrad_eq : Dyadic.rad a 0 = a := Dyadic.rad_zero a
      have hA0 : A 0 = 1 := by
        dsimp only [A, highDyadicWeight, T_hi]; rw [hrad_eq]
        have hle : a ≤ 16000 * P ^ 2 := by nlinarith only [haP, hP1]
        simp [hle]
      rw [hA0, mul_one, hrad_eq]
      have h1 := hBand1 z hre hωB k hk
      have hD_le : D_base ≤ D_tot := by
        dsimp only [D_tot]; nlinarith only [hCband_ge4, hD0]
      exact h1.trans (div_le_div_of_nonneg_right hD_le (pow_nonneg ha.le k))
    | succ n =>
      have hrad_lo : Dyadic.rad a (n + 1) / 2 ≤ |z.im| := by
        rw [hzim, Dyadic.rad_succ]; linarith only [hω.1]
      have hrad_hi : |z.im| ≤ 2 * Dyadic.rad a (n + 1) := by rw [hzim]; exact hω.2
      have him_pos : 0 < |z.im| := lt_of_lt_of_le (by positivity) hrad_lo
      have him_le_norm : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le him_pos him_le_norm
      have hinv_im : 1 / |z.im| ^ k ≤ 4 / Dyadic.rad a (n + 1) ^ k := by
        have h2k : (2 : ℝ) ^ k ≤ 4 := by interval_cases k <;> norm_num
        have hpow : Dyadic.rad a (n + 1) ^ k / (2 : ℝ) ^ k ≤ |z.im| ^ k := by
          rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrad_lo k
        rw [div_le_div_iff₀ (pow_pos him_pos k) (pow_pos hrad0 k), one_mul]
        have h1 : Dyadic.rad a (n + 1) ^ k ≤ (2 : ℝ) ^ k * |z.im| ^ k := by
          rwa [div_le_iff₀ (by positivity), mul_comm] at hpow
        nlinarith only [h1, h2k, pow_pos him_pos k]
      have hinv_norm : 1 / ‖z‖ ^ k ≤ 4 / Dyadic.rad a (n + 1) ^ k := by
        calc 1 / ‖z‖ ^ k ≤ 1 / |z.im| ^ k :=
              one_div_le_one_div_of_le (pow_pos him_pos k) (pow_le_pow_left₀ him_pos.le him_le_norm k)
          _ ≤ 4 / Dyadic.rad a (n + 1) ^ k := hinv_im
      have h4_le_C : 4 ≤ C_band := hCband_ge4
      by_cases hhigh_rad : Dyadic.rad a (n + 1) ≤ T_hi
      · -- Band below high threshold: `A (n + 1) = 1`, dispatch across all 5 bands
        have hAj : A (n + 1) = 1 := by dsimp only [A, highDyadicWeight]; simp [hhigh_rad]
        rw [hAj, mul_one]
        by_cases h1 : |z.im| ≤ B_max * a
        · -- Case 1: Compact low band
          have hrad_B : Dyadic.rad a (n + 1) ≤ 2 * B_max * a := by linarith only [hrad_lo, h1]
          have hpow_a : Dyadic.rad a (n + 1) ^ k ≤ C_band * a ^ k := by
            have h1' : Dyadic.rad a (n + 1) ^ k ≤ (2 * B_max) ^ k * a ^ k := by
              rw [← mul_pow]; exact pow_le_pow_left₀ hrad0.le hrad_B k
            have hBk : (2 * B_max) ^ k ≤ C_band := by
              have hge1 : 1 ≤ 2 * B_max := by linarith only [hB2]
              calc (2 * B_max) ^ k ≤ (2 * B_max) ^ 2 := pow_le_pow_right₀ hge1 hk
                _ ≤ C_band := le_max_left _ _
            exact h1'.trans (mul_le_mul_of_nonneg_right hBk (pow_nonneg ha.le k))
          have hinv_a : 1 / a ^ k ≤ C_band / Dyadic.rad a (n + 1) ^ k := by
            rw [div_le_div_iff₀ (pow_pos ha k) (pow_pos hrad0 k), one_mul]; exact hpow_a
          calc ‖iteratedDeriv k M z‖ ≤ D_base / a ^ k := hBand1 z hre h1 k hk
            _ = D_base * (1 / a ^ k) := by ring
            _ ≤ D_base * (C_band / Dyadic.rad a (n + 1) ^ k) := mul_le_mul_of_nonneg_left hinv_a hD0
            _ = D_tot / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
        · push Not at h1
          have hB_le_z : B_max * a ≤ ‖z‖ := h1.le.trans him_le_norm
          by_cases h2 : ‖z‖ ≤ Astar * a ^ 2
          · -- Case 2: Transition band
            calc ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k := hBand2 z hre hB_le_z h2 k hk
              _ = D_base * (1 / ‖z‖ ^ k) := by ring
              _ ≤ D_base * (4 / Dyadic.rad a (n + 1) ^ k) := mul_le_mul_of_nonneg_left hinv_norm hD0
              _ ≤ D_base * (C_band / Dyadic.rad a (n + 1) ^ k) := by gcongr
              _ = D_tot / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
          · push Not at h2
            by_cases h3 : ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12)
            · -- Case 3: Sector band
              calc ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k := hBand3 z hre h2.le h3 k hk
                _ = D_base * (1 / ‖z‖ ^ k) := by ring
                _ ≤ D_base * (4 / Dyadic.rad a (n + 1) ^ k) := mul_le_mul_of_nonneg_left hinv_norm hD0
                _ ≤ D_base * (C_band / Dyadic.rad a (n + 1) ^ k) := by gcongr
                _ = D_tot / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
            · push Not at h3
              by_cases h4 : |z.im| ≤ 8000 * P ^ 2
              · -- Case 4: Upper bridge band
                calc ‖iteratedDeriv k M z‖ ≤ D_base / ‖z‖ ^ k := hBand4 z hre h3.le h4 k hk
                  _ = D_base * (1 / ‖z‖ ^ k) := by ring
                  _ ≤ D_base * (4 / Dyadic.rad a (n + 1) ^ k) := mul_le_mul_of_nonneg_left hinv_norm hD0
                  _ ≤ D_base * (C_band / Dyadic.rad a (n + 1) ^ k) := by gcongr
                  _ = D_tot / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
              · -- Case 5: High band (`8000 P² ≤ |z.im|`)
                push Not at h4
                have hfac1 : (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) ≤ 1 :=
                  Real.rpow_le_one (by positivity)
                    ((div_le_one him_pos).mpr (by nlinarith only [h4, sq_nonneg P])) (by norm_num)
                calc ‖iteratedDeriv k M z‖
                    ≤ D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := hBand5 z hre h4.le k hk
                  _ ≤ D_base * 1 / |z.im| ^ k := by gcongr
                  _ = D_base * (1 / |z.im| ^ k) := by ring
                  _ ≤ D_base * (4 / Dyadic.rad a (n + 1) ^ k) := mul_le_mul_of_nonneg_left hinv_im hD0
                  _ ≤ D_base * (C_band / Dyadic.rad a (n + 1) ^ k) := by gcongr
                  _ = D_tot / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
      · -- Band strictly above `T_hi = 16000 * P ^ 2`: automatically Case 5!
        push Not at hhigh_rad
        have hAj : A (n + 1) = (T_hi / Dyadic.rad a (n + 1)) ^ (3 / 4 : ℝ) := by
          dsimp only [A, highDyadicWeight]; simp [not_le.mpr hhigh_rad]
        have h8000 : 8000 * P ^ 2 ≤ |z.im| := by dsimp only [T_hi] at hhigh_rad; linarith only [hhigh_rad, hrad_lo]
        have hrat : P ^ 2 / |z.im| ≤ T_hi / Dyadic.rad a (n + 1) := by
          dsimp only [T_hi]
          rw [div_le_div_iff₀ him_pos hrad0]
          nlinarith only [hrad_lo, hrad0, sq_nonneg P]
        have hrpow : (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) ≤ A (n + 1) := by
          rw [hAj]; exact Real.rpow_le_rpow (by positivity) hrat (by norm_num)
        calc ‖iteratedDeriv k M z‖
            ≤ D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := hBand5 z hre h8000 k hk
          _ = D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * (1 / |z.im| ^ k) := by ring
          _ ≤ D_base * A (n + 1) * (4 / Dyadic.rad a (n + 1) ^ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow hD0) hinv_im (by positivity)
                (mul_nonneg hD0 (hA_nn (n + 1)))
          _ ≤ D_base * A (n + 1) * (C_band / Dyadic.rad a (n + 1) ^ k) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right h4_le_C (pow_nonneg hrad0.le k))
                (mul_nonneg hD0 (hA_nn (n + 1)))
          _ = D_tot * A (n + 1) / Dyadic.rad a (n + 1) ^ k := by dsimp only [D_tot]; ring
  have hband : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ Dyadic.band a j,
      ‖M ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ D_tot * A j ∧
      ‖deriv M ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ D_tot * A j / Dyadic.rad a j ∧
      ‖deriv (deriv M) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ D_tot * A j / Dyadic.rad a j ^ 2 := by
    intro σ hσ j ω hω
    have h0 := hband_k σ hσ j ω hω 0 (by norm_num)
    have h1 := hband_k σ hσ j ω hω 1 (by norm_num)
    have h2 := hband_k σ hσ j ω hω 2 (by norm_num)
    rw [iteratedDeriv_zero, pow_zero, div_one] at h0
    rw [iteratedDeriv_one, pow_one] at h1
    rw [show iteratedDeriv 2 M ((σ : ℂ) + (ω : ℂ) * I) =
        deriv (deriv M) ((σ : ℂ) + (ω : ℂ) * I) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h2
    exact ⟨h0, h1, h2⟩
  obtain ⟨K, hK_int, hK_ft, hK_pt, hK_mom⟩ :=
    hdy ha hc0 hcb hDtot0 hA_nn hA_sum hUopen hsub hM_diff hBd hband
  refine ⟨K, hK_int, hK_ft, fun t ht => ?_, fun q => ⟨(hK_mom q).1, ?_⟩⟩
  · calc |t| * Real.exp (b * a * |t|) * ‖K t‖
        ≤ C_dy * D_tot * ∑' j, A j := hK_pt t ht
      _ ≤ C_dy * D_tot * (10 * a) := mul_le_mul_of_nonneg_left hA_tsum (by positivity)
      _ = 10 * C_dy * C_band * D_base * a := by dsimp only [D_tot]; ring
  · have hbc_pos : 0 < b - c := by linarith only [hcb]
    calc ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖
        ≤ C_dy * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * D_tot * ∑' j, A j := (hK_mom q).2
      _ ≤ C_dy * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * D_tot * (10 * a) :=
          mul_le_mul_of_nonneg_left hA_tsum (by positivity)
      _ = 10 * C_dy * C_band * ((q.factorial : ℝ) / (b - c) ^ q) * D_base * a / a ^ q := by
          rw [mul_pow]; dsimp only [D_tot]; field_simp [ha.ne', hbc_pos.ne']

end DyadicGlue

/-! ### Section 4: Theorem `filteredkernelv4:theorem` (all-frequency frozen filtered source kernels) -/

section FilteredKernelTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque bundle of `β`-independent constants for `filteredkernelv4_theorem_family`. -/
private structure FKConsts where
  Astar : ℝ
  B_max : ℝ
  C_Q : ℝ
  D_Q : ℝ
  C_base : ℝ
  D_base : ℝ
  C_N : ℝ
  D_N : ℝ

set_option maxHeartbeats 4000000 in
/-- **Theorem `filteredkernelv4:theorem` (paper lines 14530–14656)** for the constructed family
(`hF : ColdFamily K K'`):

For fixed prepared parameters `H ≥ 6`, `J ≥ 0`, `Kg ≥ 0`, observation strip width `M > 0`, and
admissible pin weight `ω`, there exists `ε_* > 0` (the near-equality range of Theorem
`innercountv4:theorem`) such that for every fixed diffusivity `ν` with `1 < ν⁻¹ < 1 + ε_*`, there
exist fixed constants `0 < c < b < 1 / 1024`, polynomial parameters `C_N > 0`, `D_N ≥ 0`, and a
profile threshold `β₀` such that for all `β ≥ β₀`:

1. With `Q_c = 1 - Π_s - Π_amp` (`Π_s + Π_amp = rieszP R 0 (a / 32)`) and the reduced resolvent
   `R_Q = SpecChain.reducedRes R (a / 32)` holomorphic on `U_strip = {z : ℂ | |z.re| < a / 64}`
   (agreeing with `R z * Q_c` on `nonEig 𝓛`), the filtered operator-valued multipliers
   * `M_prep : ℂ → (GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)`,
   * `M_burn : ℂ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)`,
   * `M_pin : ℂ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)`
   are holomorphic on `U_strip` and compute `(W_z, k_z, v_z)` (via `toY0C2`) and the raw burning
   pin `ℓ (R_Q(z) C_r h)`.
2. There exist integrable operator-valued inverse Fourier kernels
   `K_prep : ℝ → (GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)`,
   `K_burn : ℝ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)`, and
   `K_pin : ℝ → (Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)` satisfying
   `∫ e^{-i ω t} K(t) dt = M(i ω)` for all `ω ∈ ℝ`,
3. (`filteredkernelv4:prepared-point`, `filteredkernelv4:burning-point`, raw burning pin pointwise)
   For every `t ≠ 0`:
   * `|t| e^{b a |t|} ‖K_prep(t)‖ ≤ C_N a^{D_N} / P`,
   * `|t| e^{b a |t|} ‖K_burn(t)‖ ≤ C_N a^{D_N}`,
   * `|t| e^{b a |t|} ‖K_pin(t)‖ ≤ C_N a^{D_N} / P`.
4. (`filteredkernelv4:prepared-L1`, `filteredkernelv4:burning-L1`, raw burning pin moments)
   For every `q : ℕ`, with `N_q(a) = (C_N q! / (b - c)^q) a^{D_N}`:
   * `∫ |t|^q e^{c a |t|} ‖K_prep(t)‖ dt ≤ N_q(a) / (P a^q)`,
   * `∫ |t|^q e^{c a |t|} ‖K_burn(t)‖ dt ≤ N_q(a) / a^q`,
   * `∫ |t|^q e^{c a |t|} ‖K_pin(t)‖ dt ≤ N_q(a) / (P a^q)`. -/
theorem filteredkernelv4_theorem_family (hF : ColdFamily K K')
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ b c C_N D_N β₀ : ℝ,
          0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_N ∧ 0 ≤ D_N ∧
          ∀ β ≥ β₀,
            let y := mZero K K' β ν
            let a := y.2.2.2.1
            let P := Pstar a
            let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
            let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
            ∃ (ha : 0 < a) (hP0 : 0 < P) (Pr : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
              (M_prep : ℂ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
              (M_burn : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
              (M_pin : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)
              (K_prep : ℝ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
              (K_burn : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
              (K_pin : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ),
              let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
              let P_cen := rieszP R 0 (a / 32)
              let Ps_p := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
              let Pa_p := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
              let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - P_cen
              let R_Q := SpecChain.reducedRes R (a / 32)
              let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
              Pr.E = profE K K' β ν y ∧
              Pr.μ = mMu K ν a y.2.2.1 ∧
              (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
              IsResolventOn 𝓛 (nonEig 𝓛) R ∧
              P_cen = Ps_p + Pa_p ∧
              (∀ z ∈ nonEig 𝓛, R_Q z = R z * Q_c) ∧
              DifferentiableOn ℂ R_Q U_strip ∧
              R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
              R10.pairFormDomain ha Fa ∧
              -- 1. Holomorphy & exact filtered formulas for `M_prep`, `M_burn`, `M_pin`
              DifferentiableOn ℂ M_prep U_strip ∧
              DifferentiableOn ℂ M_burn U_strip ∧
              DifferentiableOn ℂ M_pin U_strip ∧
              (∀ z ∈ U_strip, ∀ v : GPrep a P H J Kg,
                ∃ hW : R10.pairFormDomain ha
                    (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))),
                  M_prep z v = toY0C2 (M := M) ha Pr hP0
                    (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))) hW
                    (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))
                    (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))) ∧
              (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
                ∃ hW : R10.pairFormDomain ha
                    (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))),
                  M_burn z h = toY0C2 (M := M) ha Pr hP0
                    (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))) hW
                    (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))
                    (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))) ∧
              (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
                M_pin z h = R10.pinX ha ω P (asmW' K K' β ν y) (R_Q z (R10.burnSource ν Pr h))) ∧
              -- 2. Integrability & inverse Fourier transform identities
              Integrable K_prep ∧
              Integrable K_burn ∧
              Integrable K_pin ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_prep t = M_prep (ω_f * I)) ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_burn t = M_burn (ω_f * I)) ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_pin t = M_pin (ω_f * I)) ∧
              -- 3. Pointwise `t ≠ 0` bounds (`filteredkernelv4:prepared-point`, `burning-point`, pin)
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp (b * a * |t|) * ‖K_prep t‖ ≤ C_N * a ^ D_N / P ∧
                |t| * Real.exp (b * a * |t|) * ‖K_burn t‖ ≤ C_N * a ^ D_N ∧
                |t| * Real.exp (b * a * |t|) * ‖K_pin t‖ ≤ C_N * a ^ D_N / P) ∧
              -- 4. All moments `q : ℕ` (`filteredkernelv4:prepared-L1`, `burning-L1`, pin)
              (∀ q : ℕ,
                let N_q : ℝ := (C_N * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_N
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖ ≤ N_q / (P * a ^ q) ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖ ≤ N_q / a ^ q ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤ N_q / (P * a ^ q)) := by
  obtain ⟨C_dy, hC_dy, hdy_five⟩ := dyadic_inversion_of_five_bands
  obtain ⟨ε_five, hε_five, hfive_all⟩ := SpecChain.frozenallv4_five_family hF
  obtain ⟨ε_strip, hε_strip, hstrip_all⟩ := SpecChain.frozenallv4_strip_family hF
  obtain ⟨ε_ub, hε_ub, hub_all⟩ := upperbridgev4_rows_family hF
  refine ⟨min ε_five (min ε_strip ε_ub), lt_min hε_five (lt_min hε_strip hε_ub),
    fun {ν} hν_lo hν_hi => ?_⟩
  have hν_five : ν⁻¹ < 1 + ε_five := lt_of_lt_of_le hν_hi (by linarith only [min_le_left ε_five (min ε_strip ε_ub)])
  have hν_strip : ν⁻¹ < 1 + ε_strip :=
    lt_of_lt_of_le hν_hi (by linarith only [(min_le_right ε_five (min ε_strip ε_ub)).trans (min_le_left ε_strip ε_ub)])
  have hν_ub : ν⁻¹ < 1 + ε_ub :=
    lt_of_lt_of_le hν_hi (by linarith only [(min_le_right ε_five (min ε_strip ε_ub)).trans (min_le_right ε_strip ε_ub)])
  -- Five-root & reduced-strip upstream packages
  obtain ⟨hν1, hν2, _, _, _, _, K_proj, D_proj, β_five,
    _, _, _, _, _, hK_proj, _, _, lamS_fn, lamA_fn, lam1_fn, _, _, _, _, htend_1, _, hfive_fam⟩ :=
    hfive_all hν_lo hν_five
  obtain ⟨_, _, _, _, β_strip, _, hstrip_fam⟩ := hstrip_all hν_lo hν_strip
  -- Upper bridge (`Cstar = 64000`)
  obtain ⟨_, _, ε_cone, C_ub, β_ub, hε_cone, _, hCub0, hub_fam⟩ :=
    hub_all hν_lo hν_ub (Cstar := 64000) (by norm_num) hM0 hω hωs hd₀
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  -- Fixed geometric parameters (`ρ = 1/64, c_strip = 1/32, γ = 1/2048, b = 1/4096, c = 1/8192`)
  let ρ : ℝ := 1 / 64
  let c_strip : ℝ := 1 / 32
  let γ : ℝ := 1 / 2048
  let b : ℝ := 1 / 4096
  let c : ℝ := 1 / 8192
  have hρ0 : 0 < ρ := by dsimp only [ρ]; norm_num
  have hρ32 : ρ < 1 / 32 := by dsimp only [ρ]; norm_num
  have hcs0 : 0 < c_strip := by dsimp only [c_strip]; norm_num
  have hcs32 : c_strip ≤ 1 / 32 := by dsimp only [c_strip]; norm_num
  have hγ0 : 0 < γ := by dsimp only [γ]; norm_num
  have hγρ : γ < ρ / 16 := by dsimp only [γ, ρ]; norm_num
  have hc0 : 0 < c := by dsimp only [c]; norm_num
  have hcb : c < b := by dsimp only [c, b]; norm_num
  have hb1024 : b < 1 / 1024 := by dsimp only [b]; norm_num
  have hb64 : b < 1 / 64 := by dsimp only [b]; norm_num
  -- Band 3: Intermediate sector (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨A₀_b, C_bsec, D_bsec, C_db, β_bsec, hA0b2, hCbsec0, _, hCdb0, hbsec_fam⟩ :=
    burninterv4_theorem_family hF hν1 hν2 hρ0 hρ32.le hM0.le hω hωs hd₀
  obtain ⟨A₀_p, _, _, _, _, C_psec, D_psec, C_dp, β_psec, hA0p2, _, _, _, _, hCpsec0, _,
    hCdp0, hpsec_fam⟩ :=
    preinterv4_sector_family hF hν1 hν2 hρ0 hρ32 hM0.le hH6 hJ0 hKg0 zero_le_one le_rfl hω hωs hd₀
  let Astar : ℝ := 4 * max A₀_b A₀_p
  have hAstar_ge8 : 8 ≤ Astar := by
    dsimp only [Astar]; linarith only [hA0b2, le_max_left A₀_b A₀_p]
  have hAstar0 : 0 < Astar := by linarith only [hAstar_ge8]
  -- Band 2: Transition (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨B_btr, C_btr, D_btr, β_btr, _, _, _, hbtr_fam⟩ :=
    burntransitionv4_rows_family hF hν1 hν2 hcs0 hcs32 hAstar0 hρ0 hρ32.le hM0.le hω hωs hd₀
  obtain ⟨B_ptr, C_ptr, D_ptr, β_ptr, _, _, _, hptr_fam⟩ :=
    preinterv4_transition_family hF hν1 hν2 hAstar0 hcs0 hcs32 hρ0 hρ32 hM0.le hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  let B_max : ℝ := max (max B_btr B_ptr) 2 + 1
  have hBmax_ge3 : 3 ≤ B_max := by
    dsimp only [B_max]; linarith only [le_max_right (max B_btr B_ptr) 2]
  have hBmax1 : 1 < B_max := by linarith only [hBmax_ge3]
  have hBmax2 : 2 ≤ B_max := by linarith only [hBmax_ge3]
  -- Band 1: Compact low (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨C_bcmp, D_bcmp, β_bcmp, hCbcmp0, hDbcmp0, hbcmp_fam⟩ :=
    burncompactv4_rows_family hF hν1 hν2 hBmax1 hρ0 hρ32.le hγ0 hγρ hM0 hω hωs hd₀
  obtain ⟨C_pcmp, D_pcmp, β_pcmp, _, _, hpcmp_fam⟩ :=
    precompactv4_rows_family hF hν1 hν2 hBmax1 hρ0 hρ32 hγ0 hγρ hM0 hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  -- Band 5: High-frequency filtered + high-frequency inverse at `z₀ = 3600 P² I`
  obtain ⟨_, C_hi2, β_hi, _, _, hhi_fam⟩ :=
    highv4_filtered_family hF hν1 hν2.le hM0 (lt_trans hc0 hcb) hω hωs hd₀
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF (M := max M 1) (by positivity)
  -- Threshold for `lam1 / a ≥ 1 / 2` from `htend_1`
  obtain ⟨β_lam1, hlam1_lim⟩ := (Metric.tendsto_atTop.mp htend_1) (1 / 2) (by norm_num)
  -- Large `a` ensuring all geometric overlaps (`B_max a ≤ Astar a² ≤ Ps²/(2 a¹²)` etc.)
  let a_req : ℝ := max (8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100)) 1000
  obtain ⟨β_abig, habig_fam⟩ := family_a_mu_large hF a_req (μ₀ := 1) one_pos
  -- Bundle opaque β-independent constants
  let C_Q_val : ℝ := 1 + K_proj * (2 : ℝ) ^ D_proj
  let D_Q_val : ℝ := (D_proj : ℝ)
  let C_sec_b_val : ℝ := 2 * max 1 (C_db ^ 2) * C_bsec
  let C_sec_p_val : ℝ := 2 * max 1 (C_dp ^ 2) * C_psec
  let C_ub_val : ℝ := 20 * C_ub * C_Q_val
  let C_hi_val : ℝ := C_hi2 * C_Q_val
  let C_base_val : ℝ :=
    max (max (max C_bcmp C_pcmp) (max C_btr C_ptr))
        (max (max C_sec_b_val C_sec_p_val) (max C_ub_val C_hi_val)) + 1
  let D_base_val : ℝ :=
    max (max (max D_bcmp D_pcmp) (max D_btr D_ptr))
        (max (max D_bsec D_psec) (D_Q_val + 24))
  let C_band_val : ℝ := max ((2 * B_max) ^ 2) 4
  let C_N_val : ℝ := 10 * C_dy * C_band_val * C_base_val
  let D_N_val : ℝ := D_base_val + 1
  obtain ⟨cs, _, _, hCQ_eq, hDQ_eq, hCb_eq, hDb_eq, hCN_eq, hDN_eq⟩ : ∃ cs : FKConsts,
      cs.Astar = Astar ∧ cs.B_max = B_max ∧ cs.C_Q = C_Q_val ∧ cs.D_Q = D_Q_val ∧
      cs.C_base = C_base_val ∧ cs.D_base = D_base_val ∧ cs.C_N = C_N_val ∧ cs.D_N = D_N_val :=
    ⟨⟨Astar, B_max, C_Q_val, D_Q_val, C_base_val, D_base_val, C_N_val, D_N_val⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCQ_pos : 0 < cs.C_Q := by rw [hCQ_eq]; dsimp only [C_Q_val]; positivity
  have hCbase_pos : 0 < cs.C_base := by
    rw [hCb_eq]; dsimp only [C_base_val]
    have h1 : 0 ≤ C_bcmp := hCbcmp0
    have h2 : C_bcmp ≤ max (max (max C_bcmp C_pcmp) (max C_btr C_ptr))
        (max (max C_sec_b_val C_sec_p_val) (max C_ub_val C_hi_val)) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith only [h1, h2]
  have hDbase_nn : 0 ≤ cs.D_base := by
    rw [hDb_eq]; dsimp only [D_base_val]
    exact hDbcmp0.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hCband_pos : 0 < C_band_val := by
    dsimp only [C_band_val]; linarith only [le_max_right ((2 * B_max) ^ 2) 4]
  have hCN_pos : 0 < cs.C_N := by rw [hCN_eq]; dsimp only [C_N_val]; positivity
  have hDN_nn : 0 ≤ cs.D_N := by
    rw [hDN_eq]; dsimp only [D_N_val]; rw [hDb_eq] at hDbase_nn; linarith only [hDbase_nn]
  let β₀ : ℝ :=
    max (max (max β_five β_strip) (max β_ub β_lam1))
        (max (max (max β_bsec β_psec) (max β_btr β_ptr))
             (max (max β_bcmp β_pcmp) (max (max β_hi β_hinv) β_abig)))
  refine ⟨hν1, hν2, b, c, cs.C_N, cs.D_N, β₀, hc0, hcb, hb1024, hCN_pos, hDN_nn, fun β hβ => ?_⟩
  -- Unpack β ≥ each threshold
  have hβ_five : β_five ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_strip : β_strip ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_ub : β_ub ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_lam1 : β_lam1 ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_bsec : β_bsec ≤ β :=
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_psec : β_psec ≤ β :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_btr : β_btr ≤ β :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_ptr : β_ptr ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_bcmp : β_bcmp ≤ β :=
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_pcmp : β_pcmp ≤ β :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_hi : β_hi ≤ β :=
    (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hβ
  have hβ_hinv : β_hinv ≤ β :=
    (((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hβ
  have hβ_abig : β_abig ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  -- Instantiate ONLY the primary reduced-strip package at `β` in the outer context;
  -- all secondary upstream families are unpacked locally inside small `have` blocks so their
  -- large existential tuples never pollute the outer goal motive.
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, R_st, ha1, hPE, hPμ, hPF, HR_st, hPcen_split_st, _, hRQ_eq_st, hRQ_diff_st, _, _⟩ :=
    hstrip_fam β hβ_strip
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  let P_cen := rieszP R_st 0 (a / 32)
  let Ps_p := rieszP R_st (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
  let Pa_p := rieszP R_st 0 (2 * a * pocketN0 / kumG (a / 2))
  let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - P_cen
  let R_Q := SpecChain.reducedRes R_st (a / 32)
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  have ha_big : a_req ≤ a := (habig_fam β hβ_abig ν ⟨hν1, hν2.le⟩).1
  have hburn_eq : ∀ Pr' : CoupledProfile, Pr'.E = profE K K' β ν y →
      R10.burnSource (a := a) ν Pr' = R10.burnSource (a := a) ν Pr := fun Pr' hE' => by
    unfold R10.burnSource; rw [profile_SE_eq (hE'.trans hPE.symm)]
  have hy0_eq : ∀ Pr' : CoupledProfile, Pr'.E = profE K K' β ν y →
      ∀ U, R10.y0Norm ha Pr' P M U = R10.y0Norm ha Pr P M U := fun Pr' hE' U => by
    unfold R10.y0Norm; rw [profile_SE_eq (hE'.trans hPE.symm)]
  have hriesz_congr : ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} {c₀ : ℂ} {r₀ : ℝ},
      0 ≤ r₀ → sphere c₀ r₀ ⊆ nonEig 𝓛 → (∀ z ∈ nonEig 𝓛, R' z = R_st z) →
      rieszP R' c₀ r₀ = rieszP R_st c₀ r₀ := fun {R' c₀ r₀} hr₀ hS hReq => by
    unfold rieszP; congr 1
    exact circleIntegral.integral_congr hr₀ fun u hu => by simp only [hReq u (hS hu)]
  have hrS_nn : 0 ≤ 1 / 4 * ‖pocketZ0 a ν‖ := by positivity
  have hrA_nn : 0 ≤ 2 * a * pocketN0 / kumG (a / 2) := by
    have hN0 : 0 ≤ pocketN0 := le_trans (by norm_num) four_le_pocketN0
    have hG : 0 < kumG (a / 2) := kumG_pos (by positivity)
    positivity
  -- Extract five-root data (`hSpS_L`, `hSpA_L`, `hQc_norm`, `hspec_strip`) locally
  have hfive_data :
      sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig 𝓛 ∧
      sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig 𝓛 ∧
      ‖Q_c‖ ≤ cs.C_Q * a ^ cs.D_Q ∧
      (∀ z : ℂ, |z.re| < a / 64 → z ∉ nonEig 𝓛 →
        z = (lamS_fn β : ℂ) ∨ z = (lamA_fn β : ℂ)) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh_5,
      hSpS_5, _, _, _, hSpA_5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsum_5, _⟩ :=
      hfive_fam β hβ_five
    obtain ⟨h𝓛_5, hR_5⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_5.trans hPE.symm) (hPμ_5.trans hPμ.symm) (funext fun x => (hPF_5 x).trans (hPF x).symm) HR_5 HR_st
    have hSpS_L : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig 𝓛 := by rwa [h𝓛_5] at hSpS_5
    have hSpA_L : sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig 𝓛 := by rwa [h𝓛_5] at hSpA_5
    have hQc_norm : ‖Q_c‖ ≤ cs.C_Q * a ^ cs.D_Q := by
      have hPs_eq5 : rieszP R_5 (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) = Ps_p :=
        hriesz_congr hrS_nn hSpS_L hR_5
      have hPa_eq5 : rieszP R_5 0 (2 * a * pocketN0 / kumG (a / 2)) = Pa_p :=
        hriesz_congr hrA_nn hSpA_L hR_5
      rw [hPs_eq5, hPa_eq5] at hsum_5
      have hPcen_norm : ‖P_cen‖ ≤ K_proj * (a + 1) ^ D_proj := by
        have h1 : P_cen = Ps_p + Pa_p := hPcen_split_st
        rw [h1]
        have htri := norm_add_le Ps_p Pa_p
        have h3 := norm_nonneg (rieszP R_5 (a : ℂ) (a / 8))
        have h4 := norm_nonneg (rieszP R_5 (2 * (a : ℂ)) (a / 8))
        linarith only [htri, hsum_5, h3, h4]
      have h1norm : ‖(1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      have hQ1 : ‖Q_c‖ ≤ 1 + K_proj * (a + 1) ^ D_proj := by
        dsimp only [Q_c]
        exact (norm_sub_le _ _).trans (add_le_add h1norm hPcen_norm)
      have ha1_2a : (a + 1) ^ D_proj ≤ (2 : ℝ) ^ D_proj * a ^ D_proj := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only [ha1]) D_proj
      have haD_ge1 : (1 : ℝ) ≤ a ^ D_proj := one_le_pow₀ ha1
      rw [hCQ_eq, hDQ_eq]; dsimp only [C_Q_val, D_Q_val]
      rw [Real.rpow_natCast]
      have hK0 : 0 ≤ K_proj := by linarith only [hK_proj]
      calc ‖Q_c‖ ≤ 1 + K_proj * (a + 1) ^ D_proj := hQ1
        _ ≤ 1 * a ^ D_proj + K_proj * ((2 : ℝ) ^ D_proj * a ^ D_proj) :=
            add_le_add (by linarith only [haD_ge1]) (mul_le_mul_of_nonneg_left ha1_2a hK0)
        _ = (1 + K_proj * (2 : ℝ) ^ D_proj) * a ^ D_proj := by ring
    have hlam1_ge : a / 2 ≤ lam1_fn β := by
      have h1 := hlam1_lim β hβ_lam1
      rw [Real.dist_eq] at h1
      have h2 : 1 / 2 ≤ lam1_fn β / a := by linarith only [(abs_lt.mp h1).1]
      have h3 : (1 / 2 : ℝ) * a ≤ lam1_fn β := (le_div_iff₀ ha).mp h2
      linarith only [h3]
    have hspec_strip : ∀ z : ℂ, |z.re| < a / 64 → z ∉ nonEig 𝓛 →
        z = (lamS_fn β : ℂ) ∨ z = (lamA_fn β : ℂ) := by
      intro z hre hz_not
      have hre32 : -(a / 32) ≤ z.re := by linarith only [(abs_lt.mp hre).1, ha]
      have hz5 : z ∉ nonEig (coupledLin ha hν1 hν2.le Pr_5.Vm Pr_5.Bm (Pr_5.Cm hν0) (Pr_5.Rm hν0)) := by
        rwa [h𝓛_5]
      rcases (hexh_5 z hre32).mp hz5 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, ha]
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, h12, ha]
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, h12, h2F, ha]
    exact ⟨hSpS_L, hSpA_L, hQc_norm, hspec_strip⟩
  have hSpS_L := hfive_data.1
  have hSpA_L := hfive_data.2.1
  have hQc_norm := hfive_data.2.2.1
  have hspec_strip := hfive_data.2.2.2
  -- Extract `Ps` and `P ≤ 2 * Ps` locally from `hub_fam`
  have hPs_exists : ∃ Ps : ℝ, 0 < Ps ∧
      (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        Ps = asmP K K' β ν y ξm) ∧
      P ≤ 2 * Ps := by
    obtain ⟨_, _, _, Ps, hPs0, _, _, _, _, _, _, hmax_ub, _, hP_2Ps, _, _, _⟩ := hub_fam β hβ_ub
    exact ⟨Ps, hPs0, hmax_ub, hP_2Ps⟩
  obtain ⟨Ps, hPs0, hmax_ub, hP_2Ps⟩ := hPs_exists
  -- Basic quantitative bounds on `a, P, Ps`
  have ha1000 : 1000 ≤ a := (le_max_right _ _).trans ha_big
  have ha100 : 100 ≤ a := by linarith only [ha1000]
  have ha_req_lo : 8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100) ≤ a :=
    (le_max_left _ _).trans ha_big
  have hP_lo_up := Pstar_bounds ha1
  have hP_up : P ≤ 4 * Real.sqrt a * Real.exp (a / 2) := hP_lo_up.2
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    show Real.exp (a / 2) ≤ Pstar a
    nlinarith only [hP_lo_up.1, h1, Real.exp_pos (a / 2)]
  have hP1 : 1 ≤ P := (Real.one_le_exp (by positivity)).trans hP_exp
  have hP0 : 0 < P := by linarith only [hP1]
  have haP : a ≤ P := by
    have hsq := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
    norm_num [Nat.factorial] at hsq
    nlinarith only [hsq, hP_exp, ha100]
  have hPs_sq_lo : (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 ≤ Ps ^ 2 / 2 := by
    have h1 : Real.exp a ≤ 4 * Ps ^ 2 := by
      have h2 : Real.exp (a / 2) ≤ 2 * Ps := hP_exp.trans hP_2Ps
      have h3 : (Real.exp (a / 2)) ^ 2 ≤ (2 * Ps) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      rw [← Real.exp_nat_mul] at h3
      have h4 : (2 : ℕ) * (a / 2) = a := by push_cast; ring
      rw [h4] at h3; linarith only [h3, show (2 * Ps) ^ 2 = 4 * Ps ^ 2 by ring]
    have h15 := Real.pow_div_factorial_le_exp a ha.le 15
    have h15' : a ^ 15 ≤ 4 * (Nat.factorial 15 : ℝ) * Ps ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at h15
      have hf15 : (0 : ℝ) ≤ (Nat.factorial 15 : ℝ) := by positivity
      nlinarith only [h1, h15, hf15]
    have h14 : (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 ≤ a ^ 15 / (8 * (Nat.factorial 15 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow15 : a ^ 15 = a * a ^ 14 := by ring
      rw [hpow15]
      calc (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 * (8 * (Nat.factorial 15 : ℝ))
          = (8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100)) * a ^ 14 := by ring
        _ ≤ a * a ^ 14 := mul_le_mul_of_nonneg_right ha_req_lo (pow_nonneg ha.le 14)
    have hdiv : a ^ 15 / (8 * (Nat.factorial 15 : ℝ)) ≤ Ps ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith only [h15']
    exact h14.trans hdiv
  have hPs2_div : (Astar + 8 / ε_cone + B_max + 100) * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
    rw [le_div_iff₀ (by positivity)]
    have : (Astar + 8 / ε_cone + B_max + 100) * a ^ 2 * (2 * a ^ 12) =
        2 * ((Astar + 8 / ε_cone + B_max + 100) * a ^ 14) := by ring
    linarith only [this, hPs_sq_lo]
  -- Extract `hSph_ρ_L`, `hP_eq_Rst`, `hpin_nz`, `hFa_dom` locally from `hbcmp_fam`
  have hbcmp_setup :
      sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
      rieszP R_st 0 (ρ * a) = P_cen ∧
      R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
      R10.pairFormDomain ha Fa := by
    obtain ⟨_, Pr_bcmp, R_bcmp, _, _, hPE_bcmp, hPμ_bcmp, hPF_bcmp, HR_bcmp, hSph_ρ_bcmp,
      _, _, _, hP_split_bcmp, hpin_nz, hFa_dom, _, _, _⟩ := hbcmp_fam β hβ_bcmp
    obtain ⟨h𝓛_bcmp, hR_bcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bcmp.trans hPE.symm) (hPμ_bcmp.trans hPμ.symm)
      (funext fun x => (hPF_bcmp x).trans (hPF x).symm) HR_bcmp HR_st
    have hP_bcmp_eq : rieszP R_bcmp 0 (ρ * a) = P_cen := by
      rw [hP_split_bcmp, hriesz_congr hrS_nn hSpS_L hR_bcmp, hriesz_congr hrA_nn hSpA_L hR_bcmp]
      exact hPcen_split_st.symm
    have hSph_ρ_L : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := by rwa [h𝓛_bcmp] at hSph_ρ_bcmp
    have hP_eq_Rst : rieszP R_st 0 (ρ * a) = P_cen := by
      rw [← hP_bcmp_eq]; exact (hriesz_congr (by positivity) hSph_ρ_L hR_bcmp).symm
    exact ⟨hSph_ρ_L, hP_eq_Rst, hpin_nz, hFa_dom⟩
  have hSph_ρ_L := hbcmp_setup.1
  have hP_eq_Rst := hbcmp_setup.2.1
  have hpin_nz := hbcmp_setup.2.2.1
  have hFa_dom := hbcmp_setup.2.2.2
  -- Identify `SpecChain.reducedRes R' (ρ * a) = R_Q` on `compactBoxOpen γ B_max a`
  have hRQ_eq_compact : ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))},
      DifferentiableOn ℂ (SpecChain.reducedRes R' (ρ * a)) (compactBoxOpen γ B_max a) →
      (∀ w ∈ compactBoxOpen γ B_max a, w ∈ nonEig 𝓛 →
        SpecChain.reducedRes R' (ρ * a) w = R_st w * Q_c) →
      ∀ z ∈ compactBoxOpen γ B_max a, SpecChain.reducedRes R' (ρ * a) z = R_Q z := by
    intro R' hdiff' heq' z hz
    have hbox_sub : compactBoxOpen γ B_max a ⊆ U_strip := fun w hw => by
      show |w.re| < a / 64
      have h1 : |w.re| < 2 * γ * a := hw.1
      have h2 : 2 * γ * a < a / 64 := by dsimp only [γ]; linarith only [ha]
      exact h1.trans h2
    by_cases hzL : z ∈ nonEig 𝓛
    · exact (heq' z hz hzL).trans (hRQ_eq_st z hzL).symm
    · have hzim : z.im = 0 := by
        rcases hspec_strip z (hbox_sub hz) hzL with h | h <;> rw [h] <;> simp
      let w : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
      have hw_lim : Tendsto w atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa only [w, add_zero] using tendsto_const_nhds.add h0
      have hbox_open : IsOpen (compactBoxOpen γ B_max a) := isOpen_compactBoxOpen γ B_max a
      have hU_open : IsOpen U_strip := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
      have hw_ev : ∀ᶠ n in atTop, SpecChain.reducedRes R' (ρ * a) (w n) = R_Q (w n) := by
        filter_upwards [hw_lim.eventually (hbox_open.mem_nhds hz)] with n hn
        have hwnL : w n ∈ nonEig 𝓛 := by
          by_contra hnot
          have him_pos : 0 < (w n).im := by
            simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hzim, zero_add]
            positivity
          rcases hspec_strip (w n) (hbox_sub hn) hnot with h1 | h1 <;>
            (rw [h1, Complex.ofReal_im] at him_pos; exact lt_irrefl 0 him_pos)
        exact (heq' (w n) hn hwnL).trans (hRQ_eq_st (w n) hwnL).symm
      have ht1 : Tendsto (fun n => SpecChain.reducedRes R' (ρ * a) (w n)) atTop
          (𝓝 (SpecChain.reducedRes R' (ρ * a) z)) :=
        (hdiff'.continuousOn.continuousAt (hbox_open.mem_nhds hz)).tendsto.comp hw_lim
      have ht2 : Tendsto (fun n => R_Q (w n)) atTop (𝓝 (R_Q z)) :=
        (hRQ_diff_st.continuousOn.continuousAt (hU_open.mem_nhds (hbox_sub hz))).tendsto.comp hw_lim
      exact tendsto_nhds_unique ht1 (ht2.congr' (hw_ev.mono fun _ h => h.symm))
  -- Build the holomorphic multipliers `M_raw, pinOp` via `R_st z₀` at `z₀ = (3600 * P ^ 2 : ℂ) * I`
  let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
  let C_r0 : ℝ := 51 * Real.sqrt P * |z₀.im| ^ (-(3 / 4 : ℝ))
  have hhinv_data : z₀ ∈ nonEig 𝓛 ∧ ∀ v, R10.stripSup ha P M (R_st z₀ v) ≤ C_r0 * ‖v‖ := by
    obtain ⟨_, Pr_hinv, _, hPE_hinv, hPF_hinv, hPμ_hinv, _, R_hinv, HR_hinv, hhinv_at⟩ :=
      hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
    obtain ⟨h𝓛_hinv, hR_hinv⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_hinv.trans hPE.symm) (hPμ_hinv.trans hPμ.symm)
      (funext fun x => (hPF_hinv x).trans (hPF x).symm) HR_hinv HR_st
    have hz0_im : |z₀.im| = 3600 * P ^ 2 := by
      simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, abs_of_pos (by positivity : 0 < 3600 * P ^ 2)]
    have hz0_re : |z₀.re| = 0 := by
      have h0 : z₀.re = 0 := by
        simp only [z₀, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
      rw [h0, abs_zero]
    obtain ⟨hz0_hinv, _, hz0_vg⟩ := hhinv_at z₀ (by linarith only [hz0_im]) (by rw [hz0_re]; positivity)
    have hz0_L : z₀ ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_hinv]
    refine ⟨hz0_L, fun v => ?_⟩
    obtain ⟨_, _, hpt, _⟩ := hz0_vg v
    rw [hR_hinv z₀ hz0_L] at hpt
    refine R10.stripSup_le (by dsimp only [C_r0]; positivity) fun x hx => ?_
    have hx' : x ∈ R10.obsStrip P (max M 1) := R10.obsStrip_mono hP1 (le_max_left M 1) hx
    exact hpt x hx'.1 hx'.2
  have hz0_L := hhinv_data.1
  have hR0_sup := hhinv_data.2
  have hRQ_fac : ∀ z : ℂ, |z.re| < a / 64 → R_Q z = R_st z₀ * (Q_c - (z - z₀) • R_Q z) :=
    reducedRes_factor_strip HR_st hz0_L hRQ_diff_st hRQ_eq_st hspec_strip
  have hR0_dom : ∀ v, R10.pairFormDomain ha (R_st z₀ v) := fun v =>
    R10.pairFormDomain.of_ouDomain (HR_st.mem z₀ hz0_L v)
  have hsP : a / 64 < P := by linarith only [haP, ha]
  obtain ⟨M_raw, pinOp, hMraw_diff, hpinOp_diff, hMraw_pt, hMraw_der⟩ :=
    holo_filtered_multiplier_derivs (M := M) (w' := asmW' K K' β ν y) ha Pr hP0 hω hωs
      (by dsimp only [C_r0]; positivity) hR0_dom hR0_sup hFa_dom hsP hRQ_diff_st hRQ_fac
  -- Define the three target operator-valued multipliers `M_prep`, `M_burn`, `M_pin`
  let compEmbX : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M) →L[ℂ]
      (GPrep a P H J Kg →L[ℂ] Y0C2Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (embX a P H J Kg)
        map_add' := fun T₁ T₂ => by ext v <;> rfl
        map_smul' := fun c T => by ext v <;> rfl }
      ‖embX a P H J Kg‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (embX a P H J Kg)).trans (le_of_eq (mul_comm _ _)))
  let compBurnY : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (R10.burnSource ν Pr)
        map_add' := fun T₁ T₂ => by ext h <;> rfl
        map_smul' := fun c T => by ext h <;> rfl }
      ‖R10.burnSource ν Pr‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (R10.burnSource ν Pr)).trans (le_of_eq (mul_comm _ _)))
  let compBurnC : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (R10.burnSource ν Pr)
        map_add' := fun T₁ T₂ => by ext h; rfl
        map_smul' := fun c T => by ext h; rfl }
      ‖R10.burnSource ν Pr‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (R10.burnSource ν Pr)).trans (le_of_eq (mul_comm _ _)))
  let M_prep : ℂ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M :=
    fun w => compEmbX (M_raw w)
  let M_burn : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M :=
    fun w => compBurnY (M_raw w)
  let M_pin : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ :=
    fun w => compBurnC (pinOp w)
  have hMprep_diff : DifferentiableOn ℂ M_prep U_strip :=
    compEmbX.differentiable.comp_differentiableOn hMraw_diff
  have hMburn_diff : DifferentiableOn ℂ M_burn U_strip :=
    compBurnY.differentiable.comp_differentiableOn hMraw_diff
  have hMpin_diff : DifferentiableOn ℂ M_pin U_strip :=
    compBurnC.differentiable.comp_differentiableOn hpinOp_diff
  have hU_open : IsOpen U_strip := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  -- Helper: `(iteratedDeriv k M_prep z) v = (iteratedDeriv k M_raw z) (embX v)` and similarly for `M_burn, M_pin`
  have hMprep_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ v : GPrep a P H J Kg,
      (iteratedDeriv k M_prep z) v = (iteratedDeriv k M_raw z) (embX a P H J Kg v) := fun z hz k v => by
    have h1 := clm_iteratedDeriv compEmbX hU_open hMraw_diff k z hz
    exact congrArg (fun T => T v) h1
  have hMburn_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ h : Lp ℂ 2 (ouMeasure a),
      (iteratedDeriv k M_burn z) h = (iteratedDeriv k M_raw z) (R10.burnSource ν Pr h) := fun z hz k h => by
    have h1 := clm_iteratedDeriv compBurnY hU_open hMraw_diff k z hz
    exact congrArg (fun T => T h) h1
  have hMpin_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ h : Lp ℂ 2 (ouMeasure a),
      (iteratedDeriv k M_pin z) h = (iteratedDeriv k pinOp z) (R10.burnSource ν Pr h) := fun z hz k h => by
    have h1 := clm_iteratedDeriv compBurnC hU_open hpinOp_diff k z hz
    exact congrArg (fun T => T h) h1
  -- Common `a ^ D` monotonicity helper & `C_base` comparison helper
  let D_p : ℝ := cs.C_base * a ^ cs.D_base / P
  let D_b : ℝ := cs.C_base * a ^ cs.D_base
  have hDp0 : 0 ≤ D_p := by dsimp only [D_p]; positivity
  have hDb0 : 0 ≤ D_b := by dsimp only [D_b]; positivity
  have hstrip_mem : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_strip := fun z hz => by
    show |z.re| < a / 64; dsimp only [b] at hz; linarith only [hz, ha]
  -- Helper transferring `R_Q` derivative bounds from `R' w (Q' v)` whenever `z ∈ nonEig 𝓛` and `R' = R_st` on `nonEig 𝓛`
  have hfilt_ev_eq : ∀ {z : ℂ}, z ∈ U_strip → z ∈ nonEig 𝓛 →
      ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} {v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      (∀ w ∈ nonEig 𝓛, R' w = R_st w) →
      ∀ k : ℕ,
        iteratedDeriv k (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R' w (Q_c v))) z := by
    intro z _ hzL R' v hR' k
    have hRo_st : IsOpen (nonEig 𝓛) := by
      obtain ⟨_, _, _, hRo, _⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      exact hRo
    have hev : (fun w => R_Q w v) =ᶠ[𝓝 z] fun w => R' w (Q_c v) := by
      filter_upwards [hRo_st.mem_nhds hzL] with w hw
      have h1 := congrArg (fun T => T v) (hRQ_eq_st w hw)
      rw [← hR' w hw] at h1
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h1
    have hW : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hk : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hv : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hp : (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    exact ⟨hW.iteratedDeriv_eq k, hk.iteratedDeriv_eq k, hv.iteratedDeriv_eq k, hp.iteratedDeriv_eq k⟩
  -- Helper: `a ^ D ≤ a ^ cs.D_base` when `D ≤ cs.D_base`
  have hpow_le : ∀ {D : ℝ}, D ≤ cs.D_base → a ^ D ≤ a ^ cs.D_base := fun hD =>
    Real.rpow_le_rpow_of_exponent_le ha1 hD
  -- Check the 5 bands simultaneously for `M_prep`, `M_burn`, `M_pin`!
  -- Band 1 (Compact low): `|z.re| ≤ b * a`, `|z.im| ≤ B_max * a`, `k ≤ 2`
  have hB1 : ∀ z : ℂ, |z.re| ≤ b * a → |z.im| ≤ B_max * a → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p / a ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b / a ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p / a ^ k := by
    obtain ⟨_, Pr_bcmp, R_bcmp, _, _, hPE_bcmp, hPμ_bcmp, hPF_bcmp, HR_bcmp, _,
      _, _, _, _, _, _, hRQ_diff_bcmp, hRQ_eq_bcmp, hbcmp_pts⟩ := hbcmp_fam β hβ_bcmp
    obtain ⟨_, Pr_pcmp, R_pcmp, hPE_pcmp, hPμ_pcmp, hPF_pcmp, HR_pcmp, _, _, _,
      hRQ_diff_pcmp, hRQ_eq_pcmp, hpcmp_pts⟩ := hpcmp_fam β hβ_pcmp
    obtain ⟨h𝓛_bcmp, hR_bcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bcmp.trans hPE.symm) (hPμ_bcmp.trans hPμ.symm)
      (funext fun x => (hPF_bcmp x).trans (hPF x).symm) HR_bcmp HR_st
    obtain ⟨h𝓛_pcmp, hR_pcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_pcmp.trans hPE.symm) (hPμ_pcmp.trans hPμ.symm)
      (funext fun x => (hPF_pcmp x).trans (hPF x).symm) HR_pcmp HR_st
    have hP_bcmp_eq : rieszP R_bcmp 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_bcmp).trans hP_eq_Rst
    have hP_pcmp_eq : rieszP R_pcmp 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_pcmp).trans hP_eq_Rst
    have hRQ_bcmp_box : ∀ z ∈ compactBoxOpen γ B_max a,
        SpecChain.reducedRes R_bcmp (ρ * a) z = R_Q z :=
      hRQ_eq_compact hRQ_diff_bcmp fun w hw hwL => by
        have hwL' : w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_bcmp.Vm Pr_bcmp.Bm (Pr_bcmp.Cm hν0) (Pr_bcmp.Rm hν0)) := by
          rwa [h𝓛_bcmp]
        rw [hRQ_eq_bcmp w hw hwL', hR_bcmp w hwL, hP_bcmp_eq]
    have hRQ_pcmp_box : ∀ z ∈ compactBoxOpen γ B_max a,
        SpecChain.reducedRes R_pcmp (ρ * a) z = R_Q z :=
      hRQ_eq_compact hRQ_diff_pcmp fun w hw hwL => by
        have hwL' : w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_pcmp.Vm Pr_pcmp.Bm (Pr_pcmp.Cm hν0) (Pr_pcmp.Rm hν0)) := by
          rwa [h𝓛_pcmp]
        rw [hRQ_eq_pcmp w hw hwL', hR_pcmp w hwL, hP_pcmp_eq]
    intro z hre him k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hreγ : |z.re| ≤ γ * a := by dsimp only [b, γ] at hre ⊢; linarith only [hre, ha]
    have hz_box : z ∈ compactBoxOpen γ B_max a := by
      have hγa : 0 < γ * a := mul_pos hγ0 ha
      refine ⟨by linarith only [hreγ, hγa], ?_⟩
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : γ * a < a := by dsimp only [γ]; linarith only [ha]
      linarith only [h1, hreγ, him, h2]
    have hbox_open : IsOpen (compactBoxOpen γ B_max a) := isOpen_compactBoxOpen γ B_max a
    have ha_inv_k : a ^ (-(k : ℝ)) = 1 / a ^ k := by
      rw [Real.rpow_neg ha.le, Real.rpow_natCast, one_div]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 1
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg ha.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / a ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hpc := (hpcmp_pts z hreγ him k hk _ hg).2
      rw [hy0_eq Pr_pcmp hPE_pcmp] at hpc
      have hev : (fun w => R_Q w (embX a P H J Kg v')) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v') := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (embX a P H J Kg v')) (hRQ_pcmp_box w hw).symm
      have hW_eq : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hk_eq : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hv_eq : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      dsimp only at hder hpc
      rw [hW_eq.iteratedDeriv_eq, hk_eq.iteratedDeriv_eq, hv_eq.iteratedDeriv_eq] at hder
      have hC_le : C_pcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_pcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right C_bcmp C_pcmp |> fun _ => le_max_right D_bcmp D_pcmp).trans
          (le_max_left _ _)).trans (le_max_left _ _)
      refine hder.trans (hpc.trans ?_)
      rw [ha_inv_k]; dsimp only [D_p]
      calc C_pcmp * a ^ D_pcmp / P * (1 / a ^ k)
          = (C_pcmp * a ^ D_pcmp / P) / a ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / a ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
              (pow_nonneg ha.le k)
    · -- `M_burn` on Band 1
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg ha.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbc := (hbcmp_pts z hreγ him k hk h).2.2.2.2.2.2
      rw [hy0_eq Pr_bcmp hPE_bcmp, hburn_eq Pr_bcmp hPE_bcmp] at hbc
      have hev : (fun w => R_Q w (R10.burnSource ν Pr h)) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h) := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr h))
          (hRQ_bcmp_box w hw).symm
      have hW_eq : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hk_eq : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hv_eq : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      dsimp only at hder hbc
      rw [hW_eq.iteratedDeriv_eq, hk_eq.iteratedDeriv_eq, hv_eq.iteratedDeriv_eq] at hder
      have hC_le : C_bcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_bcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bcmp D_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)
      refine hder.trans (hbc.trans ?_)
      rw [ha_inv_k]; dsimp only [D_b]
      calc C_bcmp * a ^ D_bcmp * (1 / a ^ k) * ‖h‖
          = (C_bcmp * a ^ D_bcmp) / a ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / a ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                (pow_nonneg ha.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 1
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg ha.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbc_p := (hbcmp_pts z hreγ him k hk h).2.2.2.1
      have hbc_peq := (hbcmp_pts z hreγ him k hk h).2.2.2.2.1
      rw [hbc_peq, hburn_eq Pr_bcmp hPE_bcmp] at hbc_p
      have hev : (fun w => R_Q w (R10.burnSource ν Pr h)) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h) := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr h))
          (hRQ_bcmp_box w hw).symm
      have hp_eq : (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.pinX ha ω P (asmW' K K' β ν y) (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      rw [hp_eq.iteratedDeriv_eq]
      have hC_le : C_bcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_bcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bcmp D_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)
      refine hbc_p.trans ?_
      rw [ha_inv_k]; dsimp only [D_p]
      calc C_bcmp * a ^ D_bcmp / P * (1 / a ^ k) * ‖h‖
          = (C_bcmp * a ^ D_bcmp / P) / a ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / a ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
                (pow_nonneg ha.le k)) (norm_nonneg h)
  -- Band 2 (Transition): `|z.re| ≤ b * a`, `B_max * a ≤ ‖z‖ ≤ Astar * a ^ 2`, `k ≤ 2`
  have hB2 : ∀ z : ℂ, |z.re| ≤ b * a → B_max * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_btr, R_btr, _, _, _, _, hPE_btr, hPμ_btr, hPF_btr, HR_btr, _, _,
      _, _, _, _, _, _, _, _, _, _, hbtr_pts⟩ := hbtr_fam β hβ_btr
    obtain ⟨_, Pr_ptr, R_ptr, _, _, _, _, hPE_ptr, hPμ_ptr, hPF_ptr, HR_ptr,
      _, _, _, _, _, _, _, hptr_pts⟩ := hptr_fam β hβ_ptr
    obtain ⟨h𝓛_btr, hR_btr⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_btr.trans hPE.symm) (hPμ_btr.trans hPμ.symm)
      (funext fun x => (hPF_btr x).trans (hPF x).symm) HR_btr HR_st
    obtain ⟨_, hR_ptr⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_ptr.trans hPE.symm) (hPμ_ptr.trans hPμ.symm)
      (funext fun x => (hPF_ptr x).trans (hPF x).symm) HR_ptr HR_st
    have hP_btr_eq : rieszP R_btr 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_btr).trans hP_eq_Rst
    have hP_ptr_eq : rieszP R_ptr 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_ptr).trans hP_eq_Rst
    intro z hre hzlo hzhi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hre_cs : -(c_strip / 2 * a) ≤ z.re := by
      have h1 := (abs_le.mp hre).1; dsimp only [b, c_strip] at h1 ⊢; linarith only [h1, ha]
    have hz_btr : B_btr * a ≤ ‖z‖ := by
      have h1 : B_btr ≤ B_max := by
        dsimp only [B_max]; linarith only [(le_max_left B_btr B_ptr).trans (le_max_left _ 2)]
      nlinarith only [h1, hzlo, ha]
    have hz_ptr : B_ptr * a ≤ ‖z‖ := by
      have h1 : B_ptr ≤ B_max := by
        dsimp only [B_max]; linarith only [(le_max_right B_btr B_ptr).trans (le_max_left _ 2)]
      nlinarith only [h1, hzlo, ha]
    obtain ⟨hzL_btr, _, hbtr_at⟩ := hbtr_pts z hre_cs hz_btr hzhi
    obtain ⟨hzL_ptr, _, hptr_at⟩ := hptr_pts z hre_cs hz_ptr hzhi
    have hzL : z ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_btr]
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hBmax_ge3, hzlo, ha]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 2
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hpt := ((hptr_at _ hg).2.2 k hk).2
      rw [hy0_eq Pr_ptr hPE_ptr, hP_ptr_eq] at hpt
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_ptr k
      dsimp only at hder hpt
      rw [hWeq, hkeq, hveq] at hder
      have hC_le : C_ptr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_ptr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hder.trans (hpt.trans ?_)
      dsimp only [D_p]
      rw [← div_div]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
        (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 2
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbt := (hbtr_at k hk h).2.2.2
      rw [hy0_eq Pr_btr hPE_btr, hburn_eq Pr_btr hPE_btr, hP_btr_eq] at hbt
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_btr k
      dsimp only at hder hbt
      rw [hWeq, hkeq, hveq] at hder
      have hC_le : C_btr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_btr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hder.trans (hbt.trans ?_)
      dsimp only [D_b]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
          (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 2
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbt_p := (hbtr_at k hk h).2.1.2.2.2.1
      have hbt_peq := (hbtr_at k hk h).2.1.2.2.2.2
      rw [hbt_peq, hburn_eq Pr_btr hPE_btr, hP_btr_eq] at hbt_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_btr k
      rw [hpeq]
      have hC_le : C_btr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_btr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hbt_p.trans ?_
      dsimp only [D_p]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
          (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 3 (Intermediate sector): `|z.re| ≤ b * a`, `Astar * a ^ 2 ≤ ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12)`, `k ≤ 2`
  have hB3 : ∀ z : ℂ, |z.re| ≤ b * a → Astar * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
      ∀ k : ℕ, k ≤ 2 →
        ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_bsec, R_bsec, Ps_bsec, _, _, _, hPE_bsec, hPμ_bsec, hPF_bsec, HR_bsec, _, _,
      hmax_bsec, _, _, _, _, _, _, _, _, _, hbsec_wider, hbsec_der⟩ := hbsec_fam β hβ_bsec
    obtain ⟨_, Pr_psec, R_psec, Ps_psec, _, _, _, hPE_psec, hPμ_psec, hPF_psec, HR_psec,
      hmax_psec, _, _, _, _, _, _, _, hpsec_der⟩ := hpsec_fam β hβ_psec
    obtain ⟨h𝓛_bsec, hR_bsec⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bsec.trans hPE.symm) (hPμ_bsec.trans hPμ.symm)
      (funext fun x => (hPF_bsec x).trans (hPF x).symm) HR_bsec HR_st
    obtain ⟨_, hR_psec⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_psec.trans hPE.symm) (hPμ_psec.trans hPμ.symm)
      (funext fun x => (hPF_psec x).trans (hPF x).symm) HR_psec HR_st
    have hP_bsec_eq : rieszP R_bsec 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_bsec).trans hP_eq_Rst
    have hP_psec_eq : rieszP R_psec 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_psec).trans hP_eq_Rst
    have hPs_bsec_eq : Ps_bsec = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_bsec
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    have hPs_psec_eq : Ps_psec = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_psec
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    intro z hre hzlo hzhi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hAstar_ge8, hzlo, ha1]
    have hre384 : -(1 / 384 * ‖z‖) ≤ z.re := by
      have h1 := (abs_le.mp hre).1
      have h2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      dsimp only [b] at h1
      nlinarith only [h1, hzlo, hAstar_ge8, h2, ha]
    have h2A0b : 2 * A₀_b * a ^ 2 ≤ ‖z‖ := by
      have h1 : 2 * A₀_b ≤ Astar := by dsimp only [Astar]; linarith only [le_max_left A₀_b A₀_p, hA0b2]
      nlinarith only [h1, hzlo, sq_nonneg a]
    have h2A0p : 2 * A₀_p * a ^ 2 ≤ ‖z‖ := by
      have h1 : 2 * A₀_p ≤ Astar := by dsimp only [Astar]; linarith only [le_max_right A₀_b A₀_p, hA0p2]
      nlinarith only [h1, hzlo, sq_nonneg a]
    have hzhi_b : ‖z‖ ≤ Ps_bsec ^ 2 / (2 * a ^ 12) := by rwa [hPs_bsec_eq]
    have hzhi_p : ‖z‖ ≤ Ps_psec ^ 2 / (2 * a ^ 12) := by rwa [hPs_psec_eq]
    have hzL : z ∈ nonEig 𝓛 := by
      have hre192 : -(1 / 192 * ‖z‖) ≤ z.re := by linarith only [hre384, hz_pos]
      have hA0b_lo : A₀_b * a ^ 2 ≤ ‖z‖ := by nlinarith only [h2A0b, hA0b2, sq_nonneg a]
      have hzhi_w : ‖z‖ ≤ Ps_bsec ^ 2 / a ^ 12 := by
        have h1 : Ps_bsec ^ 2 / (2 * a ^ 12) ≤ Ps_bsec ^ 2 / a ^ 12 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [sq_nonneg Ps_bsec, pow_nonneg ha.le 12]
        exact hzhi_b.trans h1
      have h1 := (hbsec_wider z hre192 hA0b_lo hzhi_w).1
      dsimp only [𝓛]; rwa [← h𝓛_bsec]
    have hfac_k : (k.factorial : ℝ) ≤ 2 := by interval_cases k <;> norm_num [Nat.factorial]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 3
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hps := (hpsec_der z hre384 h2A0p hzhi_p _ hg k).2
      rw [hy0_eq Pr_psec hPE_psec, hP_psec_eq] at hps
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_psec k
      rw [hWeq, hkeq, hveq] at hder
      have hCk : (k.factorial : ℝ) * C_dp ^ k * C_psec ≤ cs.C_base := by
        have hCdp_k : C_dp ^ k ≤ max 1 (C_dp ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_dp ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_dp ≤ C_dp ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_dp ^ k * C_psec ≤ C_sec_p_val := by
          dsimp only [C_sec_p_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdp_k (pow_nonneg hCdp0.le k) zero_le_two) hCpsec0.le
        have h2 : C_sec_p_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_right C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_psec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hder.trans (hps.trans ?_)
      dsimp only [D_p]
      calc (k.factorial : ℝ) * C_dp ^ k * (C_psec * a ^ D_psec / P) / ‖z‖ ^ k
          = (((k.factorial : ℝ) * C_dp ^ k * C_psec) * a ^ D_psec / P) / ‖z‖ ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
              (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 3
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbs := (hbsec_der z hre384 h2A0b hzhi_b k h).2.2.2
      rw [hy0_eq Pr_bsec hPE_bsec, hburn_eq Pr_bsec hPE_bsec, hP_bsec_eq] at hbs
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_bsec k
      dsimp only at hder hbs
      rw [hWeq, hkeq, hveq] at hder
      have hCk : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ cs.C_base := by
        have hCdb_k : C_db ^ k ≤ max 1 (C_db ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_db ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_db ≤ C_db ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ C_sec_b_val := by
          dsimp only [C_sec_b_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdb_k (pow_nonneg hCdb0.le k) zero_le_two) hCbsec0.le
        have h2 : C_sec_b_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_left C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_bsec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hder.trans (hbs.trans ?_)
      dsimp only [D_b]
      calc (k.factorial : ℝ) * C_db ^ k * (C_bsec * a ^ D_bsec) / ‖z‖ ^ k * ‖h‖
          = (((k.factorial : ℝ) * C_db ^ k * C_bsec) * a ^ D_bsec) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 3
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbs_p := (hbsec_der z hre384 h2A0b hzhi_b k h).2.1.2.2.2.1
      have hbs_peq := (hbsec_der z hre384 h2A0b hzhi_b k h).2.1.2.2.2.2
      rw [hbs_peq, hburn_eq Pr_bsec hPE_bsec, hP_bsec_eq] at hbs_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_bsec k
      rw [hpeq]
      have hCk : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ cs.C_base := by
        have hCdb_k : C_db ^ k ≤ max 1 (C_db ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_db ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_db ≤ C_db ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ C_sec_b_val := by
          dsimp only [C_sec_b_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdb_k (pow_nonneg hCdb0.le k) zero_le_two) hCbsec0.le
        have h2 : C_sec_b_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_left C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_bsec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hbs_p.trans ?_
      dsimp only [D_p]
      calc (k.factorial : ℝ) * C_db ^ k * (C_bsec * a ^ D_bsec / P) / ‖z‖ ^ k * ‖h‖
          = (((k.factorial : ℝ) * C_db ^ k * C_bsec) * a ^ D_bsec / P) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 4 (Upper bridge): `|z.re| ≤ b * a`, `Ps ^ 2 / (2 * a ^ 12) ≤ ‖z‖`, `|z.im| ≤ 8000 * P ^ 2`, `k ≤ 2`
  have hB4 : ∀ z : ℂ, |z.re| ≤ b * a → Ps ^ 2 / (2 * a ^ 12) ≤ ‖z‖ → |z.im| ≤ 8000 * P ^ 2 →
      ∀ k : ℕ, k ≤ 2 →
        ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_ub, R_ub, Ps_ub, _, hPE_ub, hPμ_ub, hPF_ub, HR_ub, _, _, hmax_ub',
      _, _, _, _, hub_pts⟩ := hub_fam β hβ_ub
    obtain ⟨h𝓛_ub, hR_ub⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_ub.trans hPE.symm) (hPμ_ub.trans hPμ.symm)
      (funext fun x => (hPF_ub x).trans (hPF x).symm) HR_ub HR_st
    have hPs_ub_eq : Ps_ub = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_ub'
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    intro z hre hzlo him_hi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hPs_lo4 : Ps ^ 2 / (4 * a ^ 12) ≤ ‖z‖ := by
      have : Ps ^ 2 / (4 * a ^ 12) ≤ Ps ^ 2 / (2 * a ^ 12) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg Ps, pow_nonneg ha.le 12]
      exact this.trans hzlo
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hPs_lo4
    have hba_small : b * a ≤ Ps ^ 2 / (4 * a ^ 12) := by
      have h8e_pos : 0 < 8 / ε_cone := by positivity
      have h2 : 100 * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have : 100 ≤ Astar + 8 / ε_cone + B_max + 100 := by linarith only [hAstar0, h8e_pos, hBmax_ge3]
        nlinarith only [this, hPs2_div, sq_nonneg a]
      have h4 : 2 * b * a ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        dsimp only [b]; nlinarith only [h2, ha2, ha]
      linarith only [h4, show Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) by ring]
    have him_lo : Ps ^ 2 / (4 * a ^ 12) ≤ |z.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2eq : Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) := by ring
      have hzlo' : 2 * (Ps ^ 2 / (4 * a ^ 12)) ≤ ‖z‖ := by rwa [← h2eq]
      have hre4 : |z.re| ≤ Ps ^ 2 / (4 * a ^ 12) := hre.trans hba_small
      have hsum : 2 * (Ps ^ 2 / (4 * a ^ 12)) ≤ |z.re| + |z.im| := hzlo'.trans h1
      linarith only [hre4, hsum]
    have hre_cone : |z.re| ≤ ε_cone / 2 * |z.im| := by
      have h1 : (8 / ε_cone) * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have : 8 / ε_cone ≤ Astar + 8 / ε_cone + B_max + 100 := by linarith only [hAstar0, hBmax_ge3]
        nlinarith only [this, hPs2_div, sq_nonneg a]
      have h2 : (4 / ε_cone) * a ≤ Ps ^ 2 / (4 * a ^ 12) := by
        have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        have h2a : (4 / ε_cone) * a ≤ (4 / ε_cone) * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
        have hhalf : (4 / ε_cone) * a ^ 2 = ((8 / ε_cone) * a ^ 2) / 2 := by ring
        linarith only [h2a, hhalf, h1, show Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) by ring]
      have h3 : (4 / ε_cone) * a ≤ |z.im| := h2.trans him_lo
      have h4 : 2 * a ≤ ε_cone / 2 * |z.im| := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε_cone / 2)
        have heq : ε_cone / 2 * ((4 / ε_cone) * a) = 2 * a := by field_simp [hε_cone.ne']; ring
        linarith only [this, heq]
      have h5 : b * a ≤ 2 * a := by dsimp only [b]; linarith only [ha]
      linarith only [hre, h5, h4]
    have hz_hi64 : ‖z‖ ≤ 64000 * Ps ^ 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have hbaP2 : b * a ≤ 8000 * P ^ 2 := by
        dsimp only [b]; nlinarith only [haP, hP1]
      have hP2_4Ps2 : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hP_2Ps, hP0, hPs0]
      linarith only [h1, hre, him_hi, hbaP2, hP2_4Ps2]
    have hPs_lo4' : Ps_ub ^ 2 / (4 * a ^ 12) ≤ ‖z‖ := by rw [hPs_ub_eq]; exact hPs_lo4
    have hz_hi64' : ‖z‖ ≤ 64000 * Ps_ub ^ 2 := by rw [hPs_ub_eq]; exact hz_hi64
    obtain ⟨hzL_ub, hub_at⟩ := hub_pts z hre_cone hPs_lo4' hz_hi64'
    have hzL : z ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_ub]
    have hD_ub : cs.D_Q + 24 ≤ cs.D_base := by
      rw [hDb_eq, hDQ_eq]; dsimp only [D_base_val, D_Q_val]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hpow_ub : a ^ (24 : ℕ) * a ^ cs.D_Q ≤ a ^ cs.D_base := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha, add_comm]
      exact hpow_le hD_ub
    have hCub_le : C_ub * cs.C_Q ≤ cs.C_base := by
      have h1 : C_ub * cs.C_Q ≤ C_ub_val := by
        dsimp only [C_ub_val]; rw [hCQ_eq]; nlinarith only [hCub0, hCQ_pos, hCQ_eq]
      have h2 : C_ub_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      exact h1.trans h2
    have h20Cub_le : 20 * C_ub * cs.C_Q ≤ cs.C_base := by
      have h1 : 20 * C_ub * cs.C_Q = C_ub_val := by rw [hCQ_eq]
      have h2 : C_ub_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      linarith only [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 4
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg_n : ‖embX a P H J Kg v'‖ ≤ 1 / Real.sqrt P := by
        have h1 := norm_embX_le hP0 v'
        have hvn : ‖v'‖ = 1 := hv1
        rwa [hvn] at h1
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hub := ((hub_at k hk).2.1 Q_c (by positivity) zero_le_one hQc_norm
        (embX a P H J Kg v') hg_n).2
      rw [hy0_eq Pr_ub hPE_ub] at hub
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_ub k
      dsimp only at hder hub
      rw [hWeq, hkeq, hveq] at hder
      have hsqP1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
      refine hder.trans (hub.trans ?_)
      dsimp only [D_p]
      calc C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) * 1 / (P * Real.sqrt P) / ‖z‖ ^ k
          ≤ C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / (P * 1) / ‖z‖ ^ k := by
            rw [mul_one]
            exact div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hsqP1, hP0]))
              (pow_nonneg hz_pos.le k)
        _ = ((C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q) / P) / ‖z‖ ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCub_le hpow_ub (by positivity) hCbase_pos.le) hP0.le)
              (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 4
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hub := ((hub_at k hk).2.2 Q_c (by positivity) hQc_norm h).2.1
      rw [hy0_eq Pr_ub hPE_ub, hburn_eq Pr_ub hPE_ub] at hub
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_ub k
      dsimp only at hder hub
      rw [hWeq, hkeq, hveq] at hder
      refine hder.trans (hub.trans ?_)
      dsimp only [D_b]
      calc 20 * C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / ‖z‖ ^ k * ‖h‖
          = ((20 * C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q)) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul h20Cub_le hpow_ub (by positivity) hCbase_pos.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 4
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hub_p := ((hub_at k hk).2.2 Q_c (by positivity) hQc_norm h).2.2
      rw [hburn_eq Pr_ub hPE_ub] at hub_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_ub k
      rw [hpeq]
      refine hub_p.trans ?_
      dsimp only [D_p]
      calc 20 * C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / P / ‖z‖ ^ k * ‖h‖
          = ((20 * C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q) / P) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul h20Cub_le hpow_ub (by positivity) hCbase_pos.le) hP0.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 5 (High band): `|z.re| ≤ b * a`, `8000 * P ^ 2 ≤ |z.im|`, `k ≤ 2`
  have hB5 : ∀ z : ℂ, |z.re| ≤ b * a → 8000 * P ^ 2 ≤ |z.im| → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by
    obtain ⟨_, Pr_hi, R_hi, hPE_hi, hPμ_hi, hPF_hi, HR_hi, _, _, _, hhi_strip⟩ := hhi_fam β hβ_hi
    obtain ⟨_, hR_hi⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_hi.trans hPE.symm) (hPμ_hi.trans hPμ.symm)
      (funext fun x => (hPF_hi x).trans (hPF x).symm) HR_hi HR_st
    intro z hre him k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hzi0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) him
    have hzL : z ∈ nonEig 𝓛 := by
      by_contra hnot
      have him0 : z.im = 0 := by rcases hspec_strip z hzU hnot with h | h <;> rw [h] <;> simp
      rw [him0, abs_zero] at hzi0; exact lt_irrefl 0 hzi0
    have hD_hi : cs.D_Q ≤ cs.D_base := by
      rw [hDb_eq, hDQ_eq]; dsimp only [D_base_val, D_Q_val]
      exact le_trans (le_add_of_nonneg_right (by norm_num)) ((le_max_right _ _).trans (le_max_right _ _))
    have hChi_le : C_hi2 * cs.C_Q ≤ cs.C_base := by
      have h1 : C_hi2 * cs.C_Q = C_hi_val := by rw [hCQ_eq]
      have h2 : C_hi_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      linarith only [h1, h2]
    have hfac_nn : 0 ≤ (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by positivity
    obtain ⟨hhi_p, hhi_b⟩ := hhi_strip z hre him k hk Q_c (by positivity) hQc_norm
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 5
      refine opNorm_le_of_dense_unit (by positivity) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg_n : ‖embX a P H J Kg v'‖ ≤ 1 / Real.sqrt P := by
        have h1 := norm_embX_le hP0 v'
        have hvn : ‖v'‖ = 1 := hv1
        rwa [hvn] at h1
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hhi := (hhi_p zero_le_one (embX a P H J Kg v') hg_n).2
      rw [hy0_eq Pr_hi hPE_hi] at hhi
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_hi k
      dsimp only at hder hhi
      rw [hWeq, hkeq, hveq] at hder
      have hP32 : P ^ (-(3 / 2 : ℝ)) ≤ 1 / P := by
        calc P ^ (-(3 / 2 : ℝ)) ≤ P ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
          _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
      refine hder.trans (hhi.trans ?_)
      dsimp only [D_p]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) * 1 * P ^ (-(3 / 2 : ℝ)) *
              (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q * P ^ (-(3 / 2 : ℝ))) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base * (1 / P)) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                hP32 (Real.rpow_nonneg hP0.le _) (by positivity)) hfac_nn
        _ = cs.C_base * a ^ cs.D_base / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by ring
    · -- `M_burn` on Band 5
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hhi := (hhi_b h).2.1
      rw [hy0_eq Pr_hi hPE_hi, hburn_eq Pr_hi hPE_hi] at hhi
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_hi k
      dsimp only at hder hhi
      rw [hWeq, hkeq, hveq] at hder
      refine hder.trans (hhi.trans ?_)
      dsimp only [D_b]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                hfac_nn) (norm_nonneg h)
        _ = cs.C_base * a ^ cs.D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖ := by ring
    · -- `M_pin` on Band 5
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hhi := (hhi_b h).2.2
      rw [hburn_eq Pr_hi hPE_hi] at hhi
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_hi k
      rw [hpeq]
      refine hhi.trans ?_
      dsimp only [D_p]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q / P) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                  hP0.le)
                hfac_nn) (norm_nonneg h)
        _ = cs.C_base * a ^ cs.D_base / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖ := by ring
  -- Invoke `dyadic_inversion_of_five_bands` on all three multipliers!
  obtain ⟨K_prep, hKp_int, hKp_ft, hKp_pt, hKp_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDp0
      hMprep_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).1)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).1)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).1)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).1)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).1)
  obtain ⟨K_burn, hKb_int, hKb_ft, hKb_pt, hKb_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDb0
      hMburn_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).2.1)
  obtain ⟨K_pin, hKl_int, hKl_ft, hKl_pt, hKl_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDp0
      hMpin_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).2.2)
  -- Algebra: `10 * C_dy * C_band_val * (cs.C_base * a ^ cs.D_base) * a = cs.C_N * a ^ cs.D_N`
  have ha_DN : a ^ cs.D_base * a = a ^ cs.D_N := by
    rw [hDN_eq]; dsimp only [D_N_val]
    rw [← hDb_eq, Real.rpow_add ha, Real.rpow_one]
  -- Assemble the complete Theorem `filteredkernelv4:theorem` witness!
  refine ⟨ha, hP0, Pr, R_st, M_prep, M_burn, M_pin, K_prep, K_burn, K_pin,
    hPE, hPμ, hPF, HR_st, hPcen_split_st, hRQ_eq_st, hRQ_diff_st, hpin_nz, hFa_dom,
    hMprep_diff, hMburn_diff, hMpin_diff, ?_, ?_, ?_,
    hKp_int, hKb_int, hKl_int, hKp_ft, hKb_ft, hKl_ft, ?_, ?_⟩
  · intro z hz v
    exact (hMraw_pt z hz (embX a P H J Kg v)).2.2
  · intro z hz h
    exact (hMraw_pt z hz (R10.burnSource ν Pr h)).2.2
  · intro z hz h
    exact (hMraw_pt z hz (R10.burnSource ν Pr h)).2.1
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · refine (hKp_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base / P) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) / P := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N / P := by rw [ha_DN]
    · refine (hKb_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_b]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N := by rw [ha_DN]
    · refine (hKl_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base / P) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) / P := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N / P := by rw [ha_DN]
  · intro q
    refine ⟨(hKp_mom q).1, ?_, (hKb_mom q).1, ?_, (hKl_mom q).1, ?_⟩
    · refine (hKp_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base / P) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / (P * a ^ q) := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / (P * a ^ q) := by rw [ha_DN]
    · refine (hKb_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_b]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / a ^ q := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / a ^ q := by rw [ha_DN]
    · refine (hKl_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base / P) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / (P * a ^ q) := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / (P * a ^ q) := by rw [ha_DN]

end FilteredKernelTheorem

end ThermoBlowup.BurnRows


