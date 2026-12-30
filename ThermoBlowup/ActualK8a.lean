/-
Copyright (c) 2026. All rights reserved.

# Track A, File 8a: Geometric Physical Source Columns, Canonical `GSpace` Embedding, and Own Envelopes

Helper module for `ThermoBlowup.ActualK8` (`mixedsourcev4:theorem`, `:unnormalized`, `:Mkernel`),
providing:
- Real physical components `srcDFa_u/v`, `srcDG_u/v`, `srcFaDot_u/v` of the geometric columns
  `DF_a`, `DG`, `Ḟ_a`,
- Canonical prepared-space and Gaussian embeddings `gPrepOfReal`, `pairToX2`, and `gPrepOfReal_spec`,
- General measurability, tail-integral continuity, and `PreparedBound` monotonicity helpers,
- `geom_own_envelopes_family` (decomposed into pointwise ODE/continuity, global, hot-zone, and
  per-column `OwnSourceEnvelope` builders for low memory footprint and fast elaboration).
-/
import ThermoBlowup.ActualK0
import ThermoBlowup.GeomPrepFamily
import ThermoBlowup.Wave2_K3

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal

namespace ThermoBlowup.Actual

/-! ### Section 0a: Geometric Physical Source Columns & Canonical `GSpace` Embedding -/

section NamedGeomSources

variable (K K' : ℝ → ℝ → ℝ)

/-- Real physical components of `DF_a(β) = -x ∂_x (-x f', -x w' - 2)` on `[0, ∞)`. -/
noncomputable def srcDFa_u (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x * deriv (fun τ => τ * asmF' K K' β ν (mZero K K' β ν) τ) x else 0

noncomputable def srcDFa_v (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x * deriv (fun τ => τ * asmW' K K' β ν (mZero K K' β ν) τ + 2) x else 0

/-- Real physical components of `DG(β) = -x ∂_x (Ṡ + (ȧ/(2a)) F_a)` on `[0, ∞)`. -/
noncomputable def srcDG_u (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    -x * deriv (fun y =>
      β * deriv (fun β' => asmF K K' β' ν (mZero K K' β' ν) y) β +
      β * deriv (ThermoBlowup.famA K K' ν) β / (2 * ThermoBlowup.famA K K' ν β) *
        -(y * asmF' K K' β ν (mZero K K' β ν) y)) x
  else 0

noncomputable def srcDG_v (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    -x * deriv (fun y =>
      β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) y) β +
      β * deriv (ThermoBlowup.famA K K' ν) β / (2 * ThermoBlowup.famA K K' ν β) *
        (-(y * asmW' K K' β ν (mZero K K' β ν) y) - 2)) x
  else 0

/-- Real physical components of `Ḟ_a(β) = β ∂_β (-x f', -x w' - 2)` on `[0, ∞)`. -/
noncomputable def srcFaDot_u (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then -(x * (β * deriv (fun β' => asmF' K K' β' ν (mZero K K' β' ν) x) β)) else 0

noncomputable def srcFaDot_v (ν β : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then -(x * (β * deriv (fun β' => asmW' K K' β' ν (mZero K K' β' ν) x) β)) else 0

/-- Ambient tuple inside `GAmbient a P Kg` built from a real pair `(gu, gv)` obeying a
`PreparedBound`. Kept separate from `gPrepAmbient_mem` so unfolding `gPrepOfReal` never exposes
an unfolded `GPrepDense` proof term. -/
private noncomputable def gPrepAmbient (a P H J Kg : ℝ) (gu gv : ℝ → ℝ)
    (h : 0 < a ∧ 0 < P ∧ ContinuousOn gu (Ici 0) ∧ ContinuousOn gv (Ici 0) ∧
      ∃ N : ℝ, 0 ≤ N ∧ PreparedBound a P innerC0 H J Kg N gu gv) :
    GAmbient a P Kg :=
  let hu_c : ContinuousOn (fun x => (gu x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn h.2.2.1
  let hv_c : ContinuousOn (fun x => (gv x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn h.2.2.2.1
  let guL : XSpace a := R10.toLpOU a (fun x => (gu x : ℂ))
  let gvL : XSpace a := R10.toLpOU a (fun x => (gv x : ℂ))
  let fCpt : BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => ((gu x.1 : ℂ), (gv x.1 : ℂ)),
        (hu_c.mono (show Icc (0 : ℝ) 3 ⊆ Ici 0 from fun _ hx => hx.1)).comp_continuous
            continuous_subtype_val (fun x => x.2)
          |>.prodMk ((hv_c.mono (show Icc (0 : ℝ) 3 ⊆ Ici 0 from fun _ hx => hx.1)).comp_continuous
            continuous_subtype_val (fun x => x.2))⟩
  let N₀ : ℝ := h.2.2.2.2.choose
  let hN₀ : 0 ≤ N₀ ∧ PreparedBound a P innerC0 H J Kg N₀ gu gv := h.2.2.2.2.choose_spec
  let fTail : BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => ((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (gu x.1 : ℂ), by
        have hsub : Ici (prepTailStart P Kg) ⊆ Ici (0 : ℝ) :=
          Ici_subset_Ici.mpr (le_max_left 0 _)
        have h1 : Continuous (fun x : Ici (prepTailStart P Kg) => (gu x.1 : ℂ)) :=
          (hu_c.mono hsub).comp_continuous continuous_subtype_val (fun x => x.2)
        have h2 : Continuous (fun x : Ici (prepTailStart P Kg) => P ^ H * (1 + x.1) ^ (-J)) :=
          continuous_const.mul ((continuous_const.add continuous_subtype_val).rpow_const
            (fun x => Or.inl (by
              change 1 + x.1 ≠ 0
              have hx0 : 0 ≤ x.1 := le_trans (le_max_left 0 _) x.2
              linarith)))
        exact (Complex.continuous_ofReal.comp h2).mul h1⟩
      (2 * N₀)
      (fun x y => by
        rw [dist_eq_norm]
        have hbd : ∀ z : Ici (prepTailStart P Kg),
            ‖((P ^ H * (1 + z.1) ^ (-J) : ℝ) : ℂ) * (gu z.1 : ℂ)‖ ≤ N₀ := fun z => by
          have hz0 : 0 ≤ z.1 := le_trans (le_max_left 0 _) z.2
          have hzc : cutX innerC0 P Kg ≤ z.1 := le_trans (le_max_right 0 _) z.2
          have h1z : 0 < 1 + z.1 := by linarith
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h.2.1.le H) (Real.rpow_nonneg h1z.le (-J))),
            mul_assoc]
          exact hN₀.2.2.2.2 z.1 hz0 hzc
        calc ‖((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (gu x.1 : ℂ) -
                ((P ^ H * (1 + y.1) ^ (-J) : ℝ) : ℂ) * (gu y.1 : ℂ)‖
            ≤ ‖((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (gu x.1 : ℂ)‖ +
              ‖((P ^ H * (1 + y.1) ^ (-J) : ℝ) : ℂ) * (gu y.1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ N₀ + N₀ := add_le_add (hbd x) (hbd y)
          _ = 2 * N₀ := by ring)
  (((Real.sqrt P : ℝ) : ℂ) • (guL, gvL), (fCpt, fTail))

private lemma gPrepAmbient_mem {a P H J Kg : ℝ} {gu gv : ℝ → ℝ}
    (h : 0 < a ∧ 0 < P ∧ ContinuousOn gu (Ici 0) ∧ ContinuousOn gv (Ici 0) ∧
      ∃ N : ℝ, 0 ≤ N ∧ PreparedBound a P innerC0 H J Kg N gu gv) :
    gPrepAmbient a P H J Kg gu gv h ∈ (GPrepDense a P H J Kg).topologicalClosure := by
  have hv_mem : gPrepAmbient a P H J Kg gu gv h ∈ GPrepDense a P H J Kg := by
    let hu_c : ContinuousOn (fun x => (gu x : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn h.2.2.1
    let hv_c : ContinuousOn (fun x => (gv x : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn h.2.2.2.1
    let N₀ : ℝ := h.2.2.2.2.choose
    let hN₀ : 0 ≤ N₀ ∧ PreparedBound a P innerC0 H J Kg N₀ gu gv := h.2.2.2.2.choose_spec
    have hgu_int : IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) := by
      refine hN₀.2.1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
      · exact ((h.2.2.1.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self).pow 2).mul
          (continuous_gw a).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos a x).le
    have hgv_int : IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) := by
      refine hN₀.2.1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
      · exact ((h.2.2.2.1.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self).pow 2).mul
          (continuous_gw a).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gu x)]) (gw_pos a x).le
    have hmem_u : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) := by
      have hm : AEStronglyMeasurable (fun x => (gu x : ℂ)) (ouMeasure a) := by
        have h1 : AEStronglyMeasurable (fun x => (gu x : ℂ)) (volume.restrict (Ioi 0)) :=
          (hu_c.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
        exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
      rw [memLp_two_iff_integrable_sq_norm hm, ouMeasure,
        integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hgu_int.congr_fun (fun x _ => by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw,
          ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm]) measurableSet_Ioi
    have hmem_v : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) := by
      have hm : AEStronglyMeasurable (fun x => (gv x : ℂ)) (ouMeasure a) := by
        have h1 : AEStronglyMeasurable (fun x => (gv x : ℂ)) (volume.restrict (Ioi 0)) :=
          (hv_c.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
        exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
      rw [memLp_two_iff_integrable_sq_norm hm, ouMeasure,
        integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hgv_int.congr_fun (fun x _ => by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw,
          ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm]) measurableSet_Ioi
    have hcancel : (((Real.sqrt P)⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt P : ℝ) : ℂ) • (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))) =
        (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h.2.1).ne',
        Complex.ofReal_one, one_smul]
    refine ⟨fun x => (gu x : ℂ), fun x => (gv x : ℂ), hu_c, hv_c, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · change ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt P : ℝ) : ℂ) • (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))))).1 =ᵐ[ouMeasure a] _
      rw [hcancel, R10.toLpOU_eq_of_memLp hmem_u]; exact hmem_u.coeFn_toLp
    · change ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt P : ℝ) : ℂ) • (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))))).2 =ᵐ[ouMeasure a] _
      rw [hcancel, R10.toLpOU_eq_of_memLp hmem_v]; exact hmem_v.coeFn_toLp
  exact subset_closure hv_mem

/-- Canonical `GSpace a P H J Kg` element associated to a pair `(gu, gv)` of real functions
continuous on `[0, ∞)` and satisfying `PreparedBound a P innerC0 H J Kg N gu gv` (returning `0`
if the regularity/prepared-bound conditions fail). -/
noncomputable def gPrepOfReal (a P H J Kg : ℝ) (gu gv : ℝ → ℝ) : GSpace a P H J Kg := by
  classical
  exact if h : 0 < a ∧ 0 < P ∧ ContinuousOn gu (Ici 0) ∧ ContinuousOn gv (Ici 0) ∧
      ∃ N : ℝ, 0 ≤ N ∧ PreparedBound a P innerC0 H J Kg N gu gv then
    ⟨gPrepAmbient a P H J Kg gu gv h, gPrepAmbient_mem h⟩
  else 0

/-- Canonical `X2Space a` element associated to a pair `(gu, gv)` of real functions. -/
noncomputable def pairToX2 (a : ℝ) (gu gv : ℝ → ℝ) : X2Space a :=
  (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))

end NamedGeomSources

/-! ### Section 1: Measurability, Continuity, and `gPrepOfReal` Helpers -/

section Helpers

variable {K K' : ℝ → ℝ → ℝ}

/-- Any function continuous on `[0, ∞)` and zero on `(-∞, 0)` is Borel measurable on `ℝ`. -/
lemma measurable_ite_Ici_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Measurable (fun x : ℝ => if 0 ≤ x then f x else 0) := by
  have h1 : Measurable (fun x : ℝ => f (max x 0)) :=
    (hf.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0).measurable
  have heq : (fun x : ℝ => if 0 ≤ x then f x else 0) =
      fun x => if x ∈ Ici (0 : ℝ) then f (max x 0) else 0 := by
    ext x; by_cases hx : 0 ≤ x <;> simp [mem_Ici, hx]
  rw [heq]; exact Measurable.ite measurableSet_Ici h1 measurable_const

/-- Tail integral `x ↦ ∫ t in Ioi x, g t` of an `L¹(0, ∞)` function is continuous on `[0, ∞)`. -/
lemma continuousOn_tail_integral_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    ContinuousOn (fun x : ℝ => ∫ t in Ioi x, g t) (Ici 0) := by
  let g' : ℝ → ℝ := Set.indicator (Ioi 0) g
  have hg' : Integrable g' volume := hg.integrable_indicator measurableSet_Ioi
  have hprim : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, g' t) :=
    intervalIntegral.continuous_primitive (fun _ _ => hg'.intervalIntegrable) 0
  have heq : EqOn (fun x : ℝ => ∫ t in Ioi x, g t)
      (fun x : ℝ => (∫ t in Ioi (0 : ℝ), g t) - ∫ t in (0 : ℝ)..x, g' t) (Ici 0) := fun x hx => by
    have hx0 : 0 ≤ x := hx
    have h1 : IntegrableOn g (Ioc 0 x) := hg.mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn g (Ioi x) := hg.mono_set (Ioi_subset_Ioi hx0)
    have hunion : Ioc (0 : ℝ) x ∪ Ioi x = Ioi 0 := Ioc_union_Ioi_eq_Ioi hx0
    have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
    have hsplit : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc 0 x, g t) + ∫ t in Ioi x, g t := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2]
    have hprim_eq : ∫ t in (0 : ℝ)..x, g' t = ∫ t in Ioc 0 x, g t := by
      rw [intervalIntegral.integral_of_le hx0]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => Set.indicator_of_mem ht.1 g
    linarith
  exact (continuousOn_const.sub hprim.continuousOn).congr heq

/-- Monotonicity of `PreparedBound` in the hot cutoff `Kout` when `1 ≤ P`. -/
lemma preparedBound_mono_Kout {a P c₀ H J K₁ K₂ N : ℝ} {gu gv : ℝ → ℝ}
    (hP1 : 1 ≤ P) (hK : K₁ ≤ K₂) (hp : PreparedBound a P c₀ H J K₁ N gu gv) :
    PreparedBound a P c₀ H J K₂ N gu gv := by
  have hcut : cutX c₀ P K₁ ≤ cutX c₀ P K₂ := by
    unfold cutX
    have hP0 : 0 < P := by linarith
    have hlog : 0 ≤ Real.log P := Real.log_nonneg hP1
    have h1 : K₁ * Real.log P - c₀ ≤ K₂ * Real.log P - c₀ := by
      linarith [mul_le_mul_of_nonneg_right hK hlog]
    linarith [div_le_div_of_nonneg_right h1 hP0.le]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, fun x hx0 hxc => hp.2.2.2 x hx0 (hcut.trans hxc)⟩

/-- Monotonicity of `PreparedBound` in the norm constant `N`. -/
lemma preparedBound_mono_N {a P c₀ H J K N₁ N₂ : ℝ} {gu gv : ℝ → ℝ}
    (hN : N₁ ≤ N₂) (hp : PreparedBound a P c₀ H J K N₁ gu gv) :
    PreparedBound a P c₀ H J K N₂ gu gv :=
  ⟨hp.1, hp.2.1.trans hN, fun x hx => (hp.2.2.1 x hx).trans hN,
    fun x hx0 hxc => (hp.2.2.2 x hx0 hxc).trans hN⟩

/-- Norm and `embX` characterization of `gPrepOfReal`: whenever `gu, gv` are continuous on `[0, ∞)`
and satisfy `PreparedBound a P innerC0 H J Kg N gu gv`, `‖gPrepOfReal ...‖ ≤ N` and its `X²`
embedding agrees with `pairToX2 a gu gv` (and a.e. with `(gu, gv)`). -/
lemma gPrepOfReal_spec {a P H J Kg N : ℝ} {gu gv : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < P) (hN : 0 ≤ N)
    (hcu : ContinuousOn gu (Ici 0)) (hcv : ContinuousOn gv (Ici 0))
    (hpb : PreparedBound a P innerC0 H J Kg N gu gv) :
    ‖gPrepOfReal a P H J Kg gu gv‖ ≤ N ∧
    BurnRows.embX a P H J Kg (gPrepOfReal a P H J Kg gu gv) = pairToX2 a gu gv ∧
    ((BurnRows.embX a P H J Kg (gPrepOfReal a P H J Kg gu gv)).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => (gu x : ℂ)) ∧
    ((BurnRows.embX a P H J Kg (gPrepOfReal a P H J Kg gu gv)).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => (gv x : ℂ)) := by
  have hex : 0 < a ∧ 0 < P ∧ ContinuousOn gu (Ici 0) ∧ ContinuousOn gv (Ici 0) ∧
      ∃ N' : ℝ, 0 ≤ N' ∧ PreparedBound a P innerC0 H J Kg N' gu gv :=
    ⟨ha, hP, hcu, hcv, N, hN, hpb⟩
  have hgu_int : IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) := by
    refine hpb.1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
    · exact ((hcu.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self).pow 2).mul
        (continuous_gw a).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos a x).le
  have hgv_int : IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) := by
    refine hpb.1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
    · exact ((hcv.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self).pow 2).mul
        (continuous_gw a).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gu x)]) (gw_pos a x).le
  have hmem_u : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) := by
    have hm : AEStronglyMeasurable (fun x => (gu x : ℂ)) (ouMeasure a) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcu).aestronglyMeasurable measurableSet_Ici).mono_set
        Ioi_subset_Ici_self).mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm hm, ouMeasure,
      integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact hgu_int.congr_fun (fun x _ => by
      dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw,
        ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm]) measurableSet_Ioi
  have hmem_v : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) := by
    have hm : AEStronglyMeasurable (fun x => (gv x : ℂ)) (ouMeasure a) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcv).aestronglyMeasurable measurableSet_Ici).mono_set
        Ioi_subset_Ici_self).mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm hm, ouMeasure,
      integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact hgv_int.congr_fun (fun x _ => by
      dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw,
        ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm]) measurableSet_Ioi
  have hgu_ae : ((R10.toLpOU a (fun x => (gu x : ℂ)) : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (gu x : ℂ) := by
    rw [R10.toLpOU_eq_of_memLp hmem_u]; exact hmem_u.coeFn_toLp
  have hgv_ae : ((R10.toLpOU a (fun x => (gv x : ℂ)) : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (gv x : ℂ) := by
    rw [R10.toLpOU_eq_of_memLp hmem_v]; exact hmem_v.coeFn_toLp
  have hnorm_u : ‖R10.toLpOU a (fun x => (gu x : ℂ))‖ ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    have hsq : ‖R10.toLpOU a (fun x => (gu x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, gu x ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae (hgu_ae.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx),
        integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [smul_eq_mul, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    have hle : ∫ x in Ioi 0, gu x ^ 2 * gw a x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x :=
      setIntegral_mono_on hgu_int hpb.1 measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos a x).le
    calc ‖R10.toLpOU a (fun x => (gu x : ℂ))‖
        = √(‖R10.toLpOU a (fun x => (gu x : ℂ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := Real.sqrt_le_sqrt (hsq ▸ hle)
  have hnorm_v : ‖R10.toLpOU a (fun x => (gv x : ℂ))‖ ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    have hsq : ‖R10.toLpOU a (fun x => (gv x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, gv x ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae (hgv_ae.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx),
        integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [smul_eq_mul, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    have hle : ∫ x in Ioi 0, gv x ^ 2 * gw a x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x :=
      setIntegral_mono_on hgv_int hpb.1 measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gu x)]) (gw_pos a x).le
    calc ‖R10.toLpOU a (fun x => (gv x : ℂ))‖
        = √(‖R10.toLpOU a (fun x => (gv x : ℂ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := Real.sqrt_le_sqrt (hsq ▸ hle)
  have hg_val : (gPrepOfReal a P H J Kg gu gv).1 =
      gPrepAmbient a P H J Kg gu gv hex := by
    have h1 : gPrepOfReal a P H J Kg gu gv =
        (⟨gPrepAmbient a P H J Kg gu gv hex, gPrepAmbient_mem hex⟩ : GSpace a P H J Kg) := by
      unfold gPrepOfReal
      exact dite_eq_left hex
    exact congrArg Subtype.val h1
  have hemb : BurnRows.embX a P H J Kg (gPrepOfReal a P H J Kg gu gv) = pairToX2 a gu gv := by
    change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (gPrepOfReal a P H J Kg gu gv).1.1 = pairToX2 a gu gv
    rw [hg_val]
    change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (((Real.sqrt P : ℝ) : ℂ) • pairToX2 a gu gv) = pairToX2 a gu gv
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hP).ne',
      Complex.ofReal_one, one_smul]
  refine ⟨?_, hemb, by rw [hemb]; exact hgu_ae, by rw [hemb]; exact hgv_ae⟩
  change ‖(gPrepOfReal a P H J Kg gu gv).1‖ ≤ N
  rw [hg_val]
  change ‖(((Real.sqrt P : ℝ) : ℂ) • pairToX2 a gu gv, (_, _))‖ ≤ N
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖((Real.sqrt P : ℝ) : ℂ) • pairToX2 a gu gv‖ ≤ N
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P),
      Prod.norm_def]
    exact (mul_le_mul_of_nonneg_left (max_le hnorm_u hnorm_v) (Real.sqrt_nonneg P)).trans hpb.2.1
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine BoundedContinuousFunction.norm_le hN |>.mpr fun x => ?_
      change ‖((gu x.1 : ℂ), (gv x.1 : ℂ))‖ ≤ N
      rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le (abs_le_vec (gu x.1) (gv x.1)) (by
        rw [add_comm (gu x.1 ^ 2)]; exact abs_le_vec (gv x.1) (gu x.1))).trans (hpb.2.2.1 x.1 x.2)
    · refine BoundedContinuousFunction.norm_le hN |>.mpr fun x => ?_
      change ‖((P ^ H * (1 + x.1) ^ (-J) : ℝ) : ℂ) * (gu x.1 : ℂ)‖ ≤ N
      have hx0 : 0 ≤ x.1 := le_trans (le_max_left 0 _) x.2
      have hxc : cutX innerC0 P Kg ≤ x.1 := le_trans (le_max_right 0 _) x.2
      have h1x : 0 < 1 + x.1 := by linarith
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hP.le H) (Real.rpow_nonneg h1x.le (-J))),
        mul_assoc]
      exact hpb.2.2.2 x.1 hx0 hxc

end Helpers

/-! ### Section 2a: Own-Profile Physical Envelopes for the Geometric Columns -/

section GeomOwnEnvelopes

variable {K K' : ℝ → ℝ → ℝ}

private lemma geom_vec_le (u v : ℝ) : √(u ^ 2 + v ^ 2) ≤ |u| + |v| := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  nlinarith only [h1, h2, abs_nonneg u, abs_nonneg v]

/-- Step 1 of `geom_own_envelopes_family`: exact ODE formulas, linear relation `DG = Ḟ_a + c DF_a`,
and continuity on `[0, ∞)` for all three geometric source columns at a single `(β₀, ν)`. -/
private lemma geom_ode_and_cont_at {β₀ ν : ℝ}
    (F : AsmFacts K K' β₀ ν (mZero K K' β₀ ν))
    (hDwI : IntegrableOn (fun t => gw (ThermoBlowup.famA K K' ν β₀) t *
      (-(deriv (ThermoBlowup.famA K K' ν) β₀ * t ^ 2 / 2) *
          (2 * ThermoBlowup.famA K K' ν β₀ - profR K K' ν β₀ t) +
        (2 * deriv (ThermoBlowup.famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) (Ioi 0))
    (hDfI : IntegrableOn (fun t => gw (ThermoBlowup.famA K K' ν β₀ / ν) t *
      (-(deriv (ThermoBlowup.famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - ThermoBlowup.famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (ThermoBlowup.famMu K K' ν) β₀ * profF K K' ν β₀ t +
            ThermoBlowup.famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν))) (Ioi 0))
    (hform : ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmW' K K' β ν (mZero K K' β ν) x)
        (deriv (ThermoBlowup.famA K K' ν) β₀ * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x -
          Real.exp (ThermoBlowup.famA K K' ν β₀ * x ^ 2 / 2) *
            ∫ t in Ioi x, gw (ThermoBlowup.famA K K' ν β₀) t *
              (-(deriv (ThermoBlowup.famA K K' ν) β₀ * t ^ 2 / 2) *
                  (2 * ThermoBlowup.famA K K' ν β₀ - profR K K' ν β₀ t) +
                (2 * deriv (ThermoBlowup.famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) β₀ ∧
      HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) x)
        (deriv (ThermoBlowup.famA K K' ν) β₀ / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x -
          Real.exp (ThermoBlowup.famA K K' ν β₀ / ν * x ^ 2 / 2) *
            ∫ t in Ioi x, gw (ThermoBlowup.famA K K' ν β₀ / ν) t *
              (-(deriv (ThermoBlowup.famA K K' ν) β₀ / ν * t ^ 2 / 2) *
                  (profR K K' ν β₀ t - ThermoBlowup.famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
                (deriv (fun β => profR K K' ν β t) β₀ -
                  (deriv (ThermoBlowup.famMu K K' ν) β₀ * profF K K' ν β₀ t +
                    ThermoBlowup.famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν))) β₀)
    (hfx' : ∀ x, 0 < x →
      HasDerivAt (fun x => deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀)
        (deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀) x)
    (htx' : ∀ x, 0 < x →
      HasDerivAt (fun x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀)
        (deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀) x) :
    let y := mZero K K' β₀ ν
    let a := y.2.2.2.1
    let μ := mMu K ν a y.2.2.1
    let c := β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * a)
    (∀ x ≥ 0, srcDFa_u K K' ν β₀ x =
      x * (asmF' K K' β₀ ν y x + x * ((a * x * asmF' K K' β₀ ν y x -
        (μ - Real.exp (asmW K K' β₀ ν y x)) * asmF K K' β₀ ν y x) / ν))) ∧
    (∀ x ≥ 0, srcDFa_v K K' ν β₀ x =
      x * (asmW' K K' β₀ ν y x + x * (a * x * asmW' K K' β₀ ν y x -
        1 / ν * Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x + 2 * a))) ∧
    (∀ x ≥ 0, srcDG_u K K' ν β₀ x = srcFaDot_u K K' ν β₀ x + c * srcDFa_u K K' ν β₀ x) ∧
    (∀ x ≥ 0, srcDG_v K K' ν β₀ x = srcFaDot_v K K' ν β₀ x + c * srcDFa_v K K' ν β₀ x) ∧
    ContinuousOn (srcDFa_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDFa_v K K' ν β₀) (Ici 0) ∧
    ContinuousOn (srcDG_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDG_v K K' ν β₀) (Ici 0) ∧
    ContinuousOn (srcFaDot_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcFaDot_v K K' ν β₀) (Ici 0) := by
  intro y a μ c
  have hf_cont : ContinuousOn (asmF K K' β₀ ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).1.continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn (asmF' K K' β₀ ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.1.continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn (asmW K K' β₀ ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hw'_cont : ContinuousOn (asmW' K K' β₀ ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.2.2.continuousAt.continuousWithinAt
  have hDFu_eq : ∀ x ≥ 0, srcDFa_u K K' ν β₀ x =
      x * (asmF' K K' β₀ ν y x + x * ((a * x * asmF' K K' β₀ ν y x -
        (μ - Real.exp (asmW K K' β₀ ν y x)) * asmF K K' β₀ ν y x) / ν)) := fun x hx => by
    simp only [srcDFa_u, hx, ↓reduceIte]
    rw [((hasDerivAt_id' x).fun_mul (F.ode x hx).2.1).deriv]; ring
  have hDFv_eq : ∀ x ≥ 0, srcDFa_v K K' ν β₀ x =
      x * (asmW' K K' β₀ ν y x + x * (a * x * asmW' K K' β₀ ν y x -
        1 / ν * Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x + 2 * a)) := fun x hx => by
    simp only [srcDFa_v, hx, ↓reduceIte]
    rw [(((hasDerivAt_id' x).fun_mul (F.ode x hx).2.2.2).add_const 2).deriv]; ring
  have hDFu_cont : ContinuousOn (srcDFa_u K K' ν β₀) (Ici 0) :=
    (continuousOn_id.mul (hf'_cont.add (continuousOn_id.mul
      ((((continuousOn_const.mul continuousOn_id).mul hf'_cont).sub
        ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hw_cont)).mul hf_cont)).div_const ν)))).congr
      (fun x hx => hDFu_eq x hx)
  have hDFv_cont : ContinuousOn (srcDFa_v K K' ν β₀) (Ici 0) :=
    (continuousOn_id.mul (hw'_cont.add (continuousOn_id.mul
      (((((continuousOn_const.mul continuousOn_id).mul hw'_cont).sub
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hw_cont)).mul hf_cont)).add
          continuousOn_const))))).congr
      (fun x hx => hDFv_eq x hx)
  have hFdu_cont : ContinuousOn (srcFaDot_u K K' ν β₀) (Ici 0) := by
    have heq : EqOn (srcFaDot_u K K' ν β₀) (fun x =>
        -(x * (β₀ * (deriv (ThermoBlowup.famA K K' ν) β₀ / ν * x ^ 2 / 2 * asmF' K K' β₀ ν y x -
          Real.exp (a / ν * x ^ 2 / 2) * ∫ t in Ioi x,
            gw (a / ν) t * (-(deriv (ThermoBlowup.famA K K' ν) β₀ / ν * t ^ 2 / 2) *
              (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
              (deriv (fun β => profR K K' ν β t) β₀ -
                (deriv (ThermoBlowup.famMu K K' ν) β₀ * profF K K' ν β₀ t +
                  μ * deriv (fun β => profF K K' ν β t) β₀) / ν)))))) (Ici 0) := fun x hx => by
      dsimp only [srcFaDot_u]; rw [ite_eq_left (mem_Ici.mp hx), (hform x hx).2.deriv]; rfl
    refine (continuousOn_id.mul (continuousOn_const.mul
      (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2 |>.mul hf'_cont).sub
        ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2)).mul
          (continuousOn_tail_integral_Ioi hDfI))))).neg.congr heq
  have hFdv_cont : ContinuousOn (srcFaDot_v K K' ν β₀) (Ici 0) := by
    have heq : EqOn (srcFaDot_v K K' ν β₀) (fun x =>
        -(x * (β₀ * (deriv (ThermoBlowup.famA K K' ν) β₀ * x ^ 2 / 2 * asmW' K K' β₀ ν y x -
          Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
            gw a t * (-(deriv (ThermoBlowup.famA K K' ν) β₀ * t ^ 2 / 2) *
              (2 * a - profR K K' ν β₀ t) +
              (2 * deriv (ThermoBlowup.famA K K' ν) β₀ -
                deriv (fun β => profR K K' ν β t) β₀)))))) (Ici 0) := fun x hx => by
      dsimp only [srcFaDot_v]; rw [ite_eq_left (mem_Ici.mp hx), (hform x hx).1.deriv]; rfl
    refine (continuousOn_id.mul (continuousOn_const.mul
      (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2 |>.mul hw'_cont).sub
        ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2)).mul
          (continuousOn_tail_integral_Ioi hDwI))))).neg.congr heq
  have hDGu_eq : ∀ x ≥ 0, srcDG_u K K' ν β₀ x = srcFaDot_u K K' ν β₀ x + c * srcDFa_u K K' ν β₀ x := fun x hx => by
    rcases hx.lt_or_eq with hx0 | rfl
    · have hode := F.ode x hx
      have hxf : HasDerivAt (fun t => t * asmF' K K' β₀ ν y t)
          (deriv (fun t => t * asmF' K K' β₀ ν y t) x) x :=
        ((hasDerivAt_id' x).mul hode.2.1).differentiableAt.hasDerivAt
      have e1 : HasDerivAt
          (fun y_1 => β₀ * deriv (fun β' => asmF K K' β' ν (mZero K K' β' ν) y_1) β₀ +
            c * -(y_1 * asmF' K K' β₀ ν y y_1))
          (β₀ * deriv (fun β' => asmF' K K' β' ν (mZero K K' β' ν) x) β₀ +
            c * -(deriv (fun t => t * asmF' K K' β₀ ν y t) x)) x :=
        ((hfx' x hx0).const_mul β₀).fun_add ((hxf.fun_neg).const_mul c)
      simp only [srcDG_u, srcFaDot_u, srcDFa_u, hx0.le, ↓reduceIte]
      change -x * deriv (fun y_1 => β₀ * deriv (fun β' => asmF K K' β' ν (mZero K K' β' ν) y_1) β₀ +
        c * -(y_1 * asmF' K K' β₀ ν y y_1)) x = _
      rw [e1.deriv]; ring
    · simp [srcDG_u, srcFaDot_u, srcDFa_u]
  have hDGv_eq : ∀ x ≥ 0, srcDG_v K K' ν β₀ x = srcFaDot_v K K' ν β₀ x + c * srcDFa_v K K' ν β₀ x := fun x hx => by
    rcases hx.lt_or_eq with hx0 | rfl
    · have hode := F.ode x hx
      have hxw : HasDerivAt (fun t => t * asmW' K K' β₀ ν y t)
          (deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) x := by
        rw [deriv_add_const]; exact ((hasDerivAt_id' x).mul hode.2.2.2).differentiableAt.hasDerivAt
      have e2 : HasDerivAt
          (fun y_1 => β₀ * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) y_1) β₀ +
            c * (-(y_1 * asmW' K K' β₀ ν y y_1) - 2))
          (β₀ * deriv (fun β' => asmW' K K' β' ν (mZero K K' β' ν) x) β₀ +
            c * -(deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x)) x :=
        ((htx' x hx0).const_mul β₀).fun_add (((hxw.fun_neg).sub_const 2).const_mul c)
      simp only [srcDG_v, srcFaDot_v, srcDFa_v, hx0.le, ↓reduceIte]
      change -x * deriv (fun y_1 => β₀ * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) y_1) β₀ +
        c * (-(y_1 * asmW' K K' β₀ ν y y_1) - 2)) x = _
      rw [e2.deriv]; ring
    · simp [srcDG_v, srcFaDot_v, srcDFa_v]
  have hDGu_cont : ContinuousOn (srcDG_u K K' ν β₀) (Ici 0) :=
    (hFdu_cont.add (continuousOn_const.mul hDFu_cont)).congr (fun x hx => hDGu_eq x hx)
  have hDGv_cont : ContinuousOn (srcDG_v K K' ν β₀) (Ici 0) :=
    (hFdv_cont.add (continuousOn_const.mul hDFv_cont)).congr (fun x hx => hDGv_eq x hx)
  exact ⟨hDFu_eq, hDFv_eq, hDGu_eq, hDGv_eq, hDFu_cont, hDFv_cont, hDGu_cont, hDGv_cont, hFdu_cont, hFdv_cont⟩

/-- Step 2 of `geom_own_envelopes_family`: global `(1 + x)³` envelope for `DF_a` at `(β₀, ν)`. -/
private lemma geom_DF_glob_at {β₀ ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (F : AsmFacts K K' β₀ ν (mZero K K' β₀ ν))
    (hFpt : ∀ x, 0 ≤ x →
      |x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x| ≤ 30 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + x) ∧
      |x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2| ≤ 30 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + x))
    (hDFu_eq : ∀ x ≥ 0, srcDFa_u K K' ν β₀ x =
      x * (asmF' K K' β₀ ν (mZero K K' β₀ ν) x + x * (((mZero K K' β₀ ν).2.2.2.1 * x *
        asmF' K K' β₀ ν (mZero K K' β₀ ν) x -
        (mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 -
          Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x)) * asmF K K' β₀ ν (mZero K K' β₀ ν) x) / ν)))
    (hDFv_eq : ∀ x ≥ 0, srcDFa_v K K' ν β₀ x =
      x * (asmW' K K' β₀ ν (mZero K K' β₀ ν) x + x * ((mZero K K' β₀ ν).2.2.2.1 * x *
        asmW' K K' β₀ ν (mZero K K' β₀ ν) x -
        1 / ν * Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) x + 2 * (mZero K K' β₀ ν).2.2.2.1))) :
    let a := (mZero K K' β₀ ν).2.2.2.1
    let P := Pstar a
    ∀ x ≥ 0, |srcDFa_u K K' ν β₀ x| ≤ 200 * a * P ^ 2 * (1 + x) ^ 3 ∧
      |srcDFa_v K K' ν β₀ x| ≤ 200 * a * P ^ 2 * (1 + x) ^ 3 := by
  intro a P x hx
  set y := mZero K K' β₀ ν
  set μ := mMu K ν a y.2.2.1
  have hP1 : 1 ≤ P := by linarith only [F.hPb]
  have ha1 : 1 ≤ a := by linarith only [F.ha]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
  obtain ⟨hμ0, hμ4⟩ := F.hμ
  have hμa4 : μ ≤ a / 4 := by linarith only [hμ4]
  rw [hDFu_eq x hx, hDFv_eq x hx]
  obtain ⟨h1, h2⟩ := hFpt x hx
  have hEf := F.react_sup hx
  have hEf' : 1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x) ≤ 100 * P ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hν0]; linarith only [hEf]
  have hf_le : asmF K K' β₀ ν y x ≤ 4 * P * (1 + x) := by
    have hfe := F.f_envelope hx
    rcases le_total x 1 with h | h
    · have := hfe.1 h; nlinarith only [this, hx, hP1]
    · have h4 := hfe.2 h
      have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ 1 + x) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      nlinarith only [h4, h5, hP1, hx]
  have hxw : |x * asmW' K K' β₀ ν y x| ≤ 32 * P * (1 + x) := by
    have := abs_sub (x * asmW' K K' β₀ ν y x + 2) 2
    rw [show x * asmW' K K' β₀ ν y x + 2 - 2 = x * asmW' K K' β₀ ν y x by ring, abs_two] at this
    nlinarith only [this, h2, hP1, hx]
  have hx1 : x ≤ 1 + x := by linarith only
  have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx hx1 2
  have h1x_3 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
  have h2x_3 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
  have hx2_1x : x ^ 2 * (1 + x) ≤ (1 + x) ^ 3 := by
    calc x ^ 2 * (1 + x) ≤ (1 + x) ^ 2 * (1 + x) := mul_le_mul_of_nonneg_right hx2 (by linarith only [hx])
      _ = (1 + x) ^ 3 := by ring
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := F.Pb_pos
  constructor
  · have e1 : x * (asmF' K K' β₀ ν y x + x * ((a * x * asmF' K K' β₀ ν y x -
        (μ - Real.exp (asmW K K' β₀ ν y x)) * asmF K K' β₀ ν y x) / ν)) =
        (x * asmF' K K' β₀ ν y x) + (a * x ^ 2 * (1 / ν)) * (x * asmF' K K' β₀ ν y x) -
          (x ^ 2 * (1 / ν) * μ * asmF K K' β₀ ν y x) +
          x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x)) := by
      field_simp [hν0.ne']; ring
    rw [e1]
    have t1 : |x * asmF' K K' β₀ ν y x| ≤ 30 * a * P ^ 2 * (1 + x) ^ 3 := by
      calc |x * asmF' K K' β₀ ν y x| ≤ 30 * P * (1 + x) := h1
        _ ≤ 30 * (a * P ^ 2) * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hPP.trans (le_mul_of_one_le_left (by positivity) ha1)) (by norm_num))
              h1x_3 (by linarith only [hx]) (by positivity)
        _ = 30 * a * P ^ 2 * (1 + x) ^ 3 := by ring
    have t2 : |(a * x ^ 2 * (1 / ν)) * (x * asmF' K K' β₀ ν y x)| ≤ 60 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc a * x ^ 2 * (1 / ν) * |x * asmF' K K' β₀ ν y x|
          ≤ a * x ^ 2 * 2 * (30 * P * (1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hνi (by positivity)) h1 (abs_nonneg _) (by positivity)
        _ = 60 * a * P * (x ^ 2 * (1 + x)) := by ring
        _ ≤ 60 * a * P ^ 2 * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPP (by positivity)) hx2_1x (by positivity) (by positivity)
    have t3 : |x ^ 2 * (1 / ν) * μ * asmF K K' β₀ ν y x| ≤ 2 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (F.fpos x hx).le)]
      calc x ^ 2 * (1 / ν) * μ * asmF K K' β₀ ν y x
          ≤ x ^ 2 * 2 * (a / 4) * (4 * P * (1 + x)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hνi (sq_nonneg x)) hμa4 hμ0.le (by positivity))
              hf_le (F.fpos x hx).le (by positivity)
        _ = 2 * a * P * (x ^ 2 * (1 + x)) := by ring
        _ ≤ 2 * a * P ^ 2 * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPP (by positivity)) hx2_1x (by positivity) (by positivity)
    have t4 : |x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x))| ≤
        100 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (by have := (F.fpos x hx).le; positivity))]
      calc x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x))
          ≤ (1 + x) ^ 3 * (100 * P ^ 2) :=
            mul_le_mul (hx2.trans h2x_3) hEf' (by have := (F.fpos x hx).le; positivity) (by positivity)
        _ = 100 * P ^ 2 * (1 + x) ^ 3 := by ring
        _ ≤ 100 * (a * P ^ 2) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha1) (by norm_num)) (by positivity)
        _ = 100 * a * P ^ 2 * (1 + x) ^ 3 := by ring
    have htri1 := abs_add_le ((x * asmF' K K' β₀ ν y x) + (a * x ^ 2 * (1 / ν)) * (x * asmF' K K' β₀ ν y x) -
      (x ^ 2 * (1 / ν) * μ * asmF K K' β₀ ν y x))
      (x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x)))
    have htri2 := abs_sub ((x * asmF' K K' β₀ ν y x) + (a * x ^ 2 * (1 / ν)) * (x * asmF' K K' β₀ ν y x))
      (x ^ 2 * (1 / ν) * μ * asmF K K' β₀ ν y x)
    have htri3 := abs_add_le (x * asmF' K K' β₀ ν y x) ((a * x ^ 2 * (1 / ν)) * (x * asmF' K K' β₀ ν y x))
    have hnn : 0 ≤ a * P ^ 2 * (1 + x) ^ 3 := by positivity
    linarith only [htri1, htri2, htri3, t1, t2, t3, t4, hnn]
  · have e2 : x * (asmW' K K' β₀ ν y x + x * (a * x * asmW' K K' β₀ ν y x -
        1 / ν * Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x + 2 * a)) =
        (x * asmW' K K' β₀ ν y x) + (a * x ^ 2) * (x * asmW' K K' β₀ ν y x) -
          x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x)) + 2 * a * x ^ 2 := by ring
    rw [e2]
    have t1 : |x * asmW' K K' β₀ ν y x| ≤ 32 * a * P ^ 2 * (1 + x) ^ 3 := by
      calc |x * asmW' K K' β₀ ν y x| ≤ 32 * P * (1 + x) := hxw
        _ ≤ 32 * (a * P ^ 2) * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hPP.trans (le_mul_of_one_le_left (by positivity) ha1)) (by norm_num))
              h1x_3 (by linarith only [hx]) (by positivity)
        _ = 32 * a * P ^ 2 * (1 + x) ^ 3 := by ring
    have t2 : |(a * x ^ 2) * (x * asmW' K K' β₀ ν y x)| ≤ 32 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc a * x ^ 2 * |x * asmW' K K' β₀ ν y x|
          ≤ a * x ^ 2 * (32 * P * (1 + x)) := mul_le_mul_of_nonneg_left hxw (by positivity)
        _ = 32 * a * P * (x ^ 2 * (1 + x)) := by ring
        _ ≤ 32 * a * P ^ 2 * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPP (by positivity)) hx2_1x (by positivity) (by positivity)
    have t3 : |x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x))| ≤
        100 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (by have := (F.fpos x hx).le; positivity))]
      calc x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x))
          ≤ (1 + x) ^ 3 * (100 * P ^ 2) :=
            mul_le_mul (hx2.trans h2x_3) hEf' (by have := (F.fpos x hx).le; positivity) (by positivity)
        _ = 100 * P ^ 2 * (1 + x) ^ 3 := by ring
        _ ≤ 100 * (a * P ^ 2) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha1) (by norm_num)) (by positivity)
        _ = 100 * a * P ^ 2 * (1 + x) ^ 3 := by ring
    have t4 : |2 * a * x ^ 2| ≤ 2 * a * P ^ 2 * (1 + x) ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      calc 2 * a * x ^ 2 ≤ 2 * a * (P ^ 2 * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left ((hx2.trans h2x_3).trans (le_mul_of_one_le_left (by positivity) hP2_1)) (by positivity)
        _ = 2 * a * P ^ 2 * (1 + x) ^ 3 := by ring
    have htri1 := abs_add_le ((x * asmW' K K' β₀ ν y x) + (a * x ^ 2) * (x * asmW' K K' β₀ ν y x) -
      x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x))) (2 * a * x ^ 2)
    have htri2 := abs_sub ((x * asmW' K K' β₀ ν y x) + (a * x ^ 2) * (x * asmW' K K' β₀ ν y x))
      (x ^ 2 * (1 / ν * (Real.exp (asmW K K' β₀ ν y x) * asmF K K' β₀ ν y x)))
    have htri3 := abs_add_le (x * asmW' K K' β₀ ν y x) ((a * x ^ 2) * (x * asmW' K K' β₀ ν y x))
    have hnn : 0 ≤ a * P ^ 2 * (1 + x) ^ 3 := by positivity
    linarith only [htri1, htri2, htri3, t1, t2, t3, t4, hnn]

/-- Step 2b of `geom_own_envelopes_family`: hot-zone cubic bound for `srcFaDot_v`. -/
private lemma geom_Fd_hot_v_at {β₀ ν H Kin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hH : 6 ≤ H)
    (F : AsmFacts K K' β₀ ν (mZero K K' β₀ ν))
    (hA1 : 9 / 5 ≤ β₀ * deriv (ThermoBlowup.famA K K' ν) β₀)
    (hA2 : β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ ≤ 11 / 5)
    (hFpt : ∀ x, 0 ≤ x →
      |x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x| ≤ 30 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + x) ∧
      |x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2| ≤ 30 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + x))
    (hDwI : IntegrableOn (fun t => gw (ThermoBlowup.famA K K' ν β₀) t *
      (-(deriv (ThermoBlowup.famA K K' ν) β₀ * t ^ 2 / 2) *
          (2 * ThermoBlowup.famA K K' ν β₀ - profR K K' ν β₀ t) +
        (2 * deriv (ThermoBlowup.famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) (Ioi 0))
    (hformW : ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmW' K K' β ν (mZero K K' β ν) x)
        (deriv (ThermoBlowup.famA K K' ν) β₀ * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x -
          Real.exp (ThermoBlowup.famA K K' ν β₀ * x ^ 2 / 2) *
            ∫ t in Ioi x, gw (ThermoBlowup.famA K K' ν β₀) t *
              (-(deriv (ThermoBlowup.famA K K' ν) β₀ * t ^ 2 / 2) *
                  (2 * ThermoBlowup.famA K K' ν β₀ - profR K K' ν β₀ t) +
                (2 * deriv (ThermoBlowup.famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) β₀)
    (hpt : ∀ x ≥ aR β₀ (mZero K K' β₀ ν) + 20 * (H + 3) * Real.log (Pstar (mZero K K' β₀ ν).2.2.2.1) /
        Pstar (mZero K K' β₀ ν).2.2.2.1,
      asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-(H + 3)) *
        (1 + x) ^ (mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 / (mZero K K' β₀ ν).2.2.2.1) ∧
      |x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x| ≤ 5 * Pstar (mZero K K' β₀ ν).2.2.2.1 * asmF K K' β₀ ν (mZero K K' β₀ ν) x ∧
      |x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x| ≤ 3 ∧
      Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) ≤ 6 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 / x ^ 2)
    (h6 : ∀ ξ : ℝ, 1 ≤ ξ →
      ∃ rd : ℝ,
        HasDerivAt (fun β => 1 / ν * Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) *
          asmF K K' β ν (mZero K K' β ν) ξ) rd β₀ ∧
        |β₀ * rd| ≤ 30600 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + ξ) *
          (1 / ν * Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ))
    (hcut : ∀ x ≥ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin,
      x ≥ aR β₀ (mZero K K' β₀ ν) + 20 * (H + 3) * Real.log (Pstar (mZero K K' β₀ ν).2.2.2.1) /
        Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hcut_ge1 : 1 ≤ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin) :
    let P := Pstar (mZero K K' β₀ ν).2.2.2.1
    ∀ x ≥ cutX innerC0 P Kin, |srcFaDot_v K K' ν β₀ x| ≤ 1000000 * P ^ 2 * (1 + x) ^ 3 := by
  intro P x hx
  set y := mZero K K' β₀ ν
  set a := y.2.2.2.1
  set μ := mMu K ν a y.2.2.1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith only [F.hPb]
  have ha50 : 50000 ≤ a := F.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
  obtain ⟨_, hμ4⟩ := F.hμ
  have hQ_eq : P ^ (-(H + 3)) = P ^ (-H) / P ^ 3 := by
    have h3 : P ^ (3 : ℝ) = P ^ 3 := by exact_mod_cast Real.rpow_natCast P 3
    rw [show -(H + 3) = -H + -3 by ring, Real.rpow_add hP0, Real.rpow_neg hP0.le (3 : ℝ), h3, div_eq_mul_inv]
  have hPH_le1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH])
  have hx_xh := hcut x hx
  have hx1 : 1 ≤ x := le_trans hcut_ge1 hx
  have hx0 : 0 < x := by linarith only [hx1]
  dsimp only [srcFaDot_v]; rw [ite_eq_left hx0.le, abs_neg]
  rw [(hformW x hx0.le).deriv]
  set A' := deriv (ThermoBlowup.famA K K' ν) β₀
  let Ψw : ℝ → ℝ := fun t => β₀ * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
    (2 * A' - deriv (fun β => profR K K' ν β t) β₀))
  have hA_abs : |β₀ * A'| ≤ 11 / 5 := abs_le.mpr ⟨by linarith only [hA1], hA2⟩
  have h1_term : |x * (β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν y x))| ≤ 50 * P * (1 + x) ^ 3 := by
    have hxw : |x * asmW' K K' β₀ ν y x| ≤ 32 * P * (1 + x) := by
      have h2 := (hFpt x hx0.le).2
      have := abs_sub (x * asmW' K K' β₀ ν y x + 2) 2
      rw [show x * asmW' K K' β₀ ν y x + 2 - 2 = x * asmW' K K' β₀ ν y x by ring, abs_two] at this
      nlinarith only [this, h2, hP1, hx0]
    have e : x * (β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν y x)) =
        (β₀ * A') * (x ^ 2 / 2) * (x * asmW' K K' β₀ ν y x) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    calc |β₀ * A'| * (x ^ 2 / 2) * |x * asmW' K K' β₀ ν y x|
        ≤ (11 / 5) * ((1 + x) ^ 2 / 2) * (32 * P * (1 + x)) :=
          mul_le_mul (mul_le_mul hA_abs (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0.le (by linarith only : x ≤ 1 + x) 2) zero_le_two)
            (by positivity) (by norm_num)) hxw (abs_nonneg _) (by positivity)
      _ = (11 * 16 / 5) * P * (1 + x) ^ 3 := by ring
      _ ≤ 50 * P * (1 + x) ^ 3 := by
          have : 0 ≤ P * (1 + x) ^ 3 := by positivity
          linarith only [this]
  have hI_Ψw : IntegrableOn (fun t => gw a t * Ψw t) (Ioi x) :=
    IntegrableOn.congr_fun ((hDwI.mono_set (Ioi_subset_Ioi hx0.le)).const_mul β₀)
      (fun t _ => by
        change β₀ * (gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀))) = gw a t * Ψw t
        dsimp only [Ψw]; ring) measurableSet_Ioi
  have hΨw_bd : ∀ t, x < t → |Ψw t| ≤ (400025 * a) * (1 + t) ^ 3 := fun t ht => by
    have htx : aR β₀ y + 20 * (H + 3) * Real.log P / P ≤ t := hx_xh.trans ht.le
    have ht1 : 1 ≤ t := hx1.trans ht.le
    have ht0 : 0 ≤ t := by linarith only [ht1]
    obtain ⟨hft, -, -, hEt⟩ := hpt t htx
    obtain ⟨rd, hrd, hrb⟩ := h6 t ht1
    have hrd' : HasDerivAt (fun β => profR K K' ν β t) rd β₀ := hrd
    have hr0 : 0 ≤ profR K K' ν β₀ t := by
      show 0 ≤ 1 / ν * Real.exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t
      have := (F.fpos t ht0).le; positivity
    have hf_le : asmF K K' β₀ ν y t ≤ P ^ (-H) / P ^ 3 * (1 + t) := by
      have hα1 : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hμ4, ha0]
      have hpow : (1 + t) ^ (μ / a) ≤ 1 + t := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [ht0] : (1 : ℝ) ≤ 1 + t) hα1; rwa [Real.rpow_one] at this
      rw [← hQ_eq]
      exact hft.trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hP0 _).le)
    have hr_le : profR K K' ν β₀ t ≤ 12 * P ^ (-H) / P * (1 + t) := by
      have hE2 : t ^ 2 * Real.exp (asmW K K' β₀ ν y t) ≤ 6 * P ^ 2 := by
        have := mul_le_mul_of_nonneg_left hEt (sq_nonneg t)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have hEt' : Real.exp (asmW K K' β₀ ν y t) ≤ 6 * P ^ 2 := by
        have h1 : Real.exp (asmW K K' β₀ ν y t) ≤ t ^ 2 * Real.exp (asmW K K' β₀ ν y t) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith only [ht1])
        exact h1.trans hE2
      show 1 / ν * Real.exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t ≤ _
      calc 1 / ν * Real.exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t
          ≤ 2 * (6 * P ^ 2) * (P ^ (-H) / P ^ 3 * (1 + t)) :=
            mul_le_mul (mul_le_mul hνi hEt' (Real.exp_pos _).le (by norm_num)) hf_le (F.fpos t ht0).le (by positivity)
        _ = 12 * P ^ (-H) / P * (1 + t) := by field_simp [hP0.ne']; ring
    have hr_12 : profR K K' ν β₀ t ≤ 12 * (1 + t) := by
      have h1 : P ^ (-H) / P ≤ 1 := (div_le_one hP0).mpr (hPH_le1.trans hP1)
      calc profR K K' ν β₀ t ≤ 12 * P ^ (-H) / P * (1 + t) := hr_le
        _ = 12 * (P ^ (-H) / P) * (1 + t) := by ring
        _ ≤ 12 * 1 * (1 + t) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith only [ht0])
        _ = 12 * (1 + t) := by ring
    have hRd_bd : |β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤ 370000 * (1 + t) ^ 3 := by
      rw [hrd'.deriv]
      calc |β₀ * rd| ≤ 30600 * P * (1 + t) * profR K K' ν β₀ t := hrb
        _ ≤ 30600 * P * (1 + t) * (12 * P ^ (-H) / P * (1 + t)) := mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = 367200 * P ^ (-H) * (1 + t) ^ 2 := by field_simp [hP0.ne']; ring
        _ ≤ 367200 * 1 * (1 + t) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPH_le1 (by norm_num))
              (pow_le_pow_right₀ (by linarith only [ht0]) (by norm_num)) (by positivity) (by norm_num)
        _ ≤ 370000 * (1 + t) ^ 3 := by nlinarith only [pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 3]
    have he : Ψw t = -((β₀ * A') * (t ^ 2 / 2)) * (2 * a - profR K K' ν β₀ t) +
        (2 * (β₀ * A') - β₀ * deriv (fun β => profR K K' ν β t) β₀) := by dsimp only [Ψw]; ring
    rw [he]
    have ht2_1t : t ^ 2 * (1 + t) ≤ (1 + t) ^ 3 := by
      calc t ^ 2 * (1 + t) ≤ (1 + t) ^ 2 * (1 + t) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 (by linarith only : t ≤ 1 + t) 2) (by linarith only [ht0])
        _ = (1 + t) ^ 3 := by ring
    have ht2_3 : t ^ 2 ≤ (1 + t) ^ 3 :=
      (pow_le_pow_left₀ ht0 (by linarith only : t ≤ 1 + t) 2).trans (pow_le_pow_right₀ (by linarith only [ht0]) (by norm_num))
    have hT1 : |-((β₀ * A') * (t ^ 2 / 2)) * (2 * a - profR K K' ν β₀ t)| ≤ 20 * a * (1 + t) ^ 3 := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      have h2a_r : |2 * a - profR K K' ν β₀ t| ≤ 2 * a + 12 * (1 + t) :=
        (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (by positivity)]) (by rw [abs_of_nonneg hr0]; exact hr_12))
      calc |β₀ * A'| * (t ^ 2 / 2) * |2 * a - profR K K' ν β₀ t|
          ≤ (11 / 5) * (t ^ 2 / 2) * (2 * a + 12 * (1 + t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hA_abs (by positivity)) h2a_r (abs_nonneg _) (by positivity)
        _ = (11 / 5) * a * t ^ 2 + (66 / 5) * (t ^ 2 * (1 + t)) := by ring
        _ ≤ (11 / 5) * a * (1 + t) ^ 3 + (66 / 5) * a * (1 + t) ^ 3 := by
            have h1' := mul_le_mul_of_nonneg_left ht2_3 (by positivity : 0 ≤ (11 / 5 : ℝ) * a)
            have h2' : (66 / 5) * (t ^ 2 * (1 + t)) ≤ (66 / 5) * a * (1 + t) ^ 3 := by
              calc (66 / 5) * (t ^ 2 * (1 + t)) ≤ (66 / 5) * (1 + t) ^ 3 := mul_le_mul_of_nonneg_left ht2_1t (by norm_num)
                _ ≤ (66 / 5) * (a * (1 + t) ^ 3) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha1) (by norm_num)
                _ = (66 / 5) * a * (1 + t) ^ 3 := by ring
            linarith only [h1', h2']
        _ ≤ 20 * a * (1 + t) ^ 3 := by nlinarith only [ha0, pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 3]
    have hT2 : |2 * (β₀ * A') - β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤ 370005 * a * (1 + t) ^ 3 := by
      have h1' : |2 * (β₀ * A')| ≤ 5 * a * (1 + t) ^ 3 := by
        rw [abs_mul, abs_two]
        have : 1 ≤ a * (1 + t) ^ 3 := one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ (by linarith only [ht0]))
        linarith only [hA_abs, this]
      have h2' : |β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤ 370000 * a * (1 + t) ^ 3 :=
        hRd_bd.trans (by
          have := le_mul_of_one_le_left (pow_nonneg (by linarith only [ht0] : 0 ≤ 1 + t) 3) ha1
          nlinarith only [this])
      exact (abs_sub _ _).trans (by linarith only [h1', h2'])
    have h1t_pos := pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 3
    exact (abs_add_le _ _).trans (by nlinarith only [hT1, hT2, ha0, h1t_pos])
  have htail := tail_term_bound (M := 400025 * a) ha0 hx0 (by nlinarith only [ha50, hx1] : 6 ≤ a * x) hI_Ψw (by positivity) hΨw_bd
  have htail_eq : x * (Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x, gw a t * Ψw t) =
      x * (β₀ * (Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
        gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀)))) := by
    have hint_mul : ∫ t in Ioi x, gw a t * Ψw t = β₀ * ∫ t in Ioi x,
        gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀)) := by
      rw [← integral_const_mul]; congr 1; ext t; dsimp only [Ψw]; ring
    rw [hint_mul]; ring
  have htail_bd : |x * (β₀ * (Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
      gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
        (2 * A' - deriv (fun β => profR K K' ν β t) β₀))))| ≤ 800050 * (1 + x) ^ 3 := by
    rw [← htail_eq]
    exact htail.trans_eq (by field_simp [ha0.ne']; ring)
  have hsplit : x * (β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν y x -
      Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
        gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀)))) =
      x * (β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν y x)) -
      x * (β₀ * (Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
        gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀)))) := by ring
  change |x * (β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν y x -
      Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x,
        gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
          (2 * A' - deriv (fun β => profR K K' ν β t) β₀))))| ≤ _
  rw [hsplit]
  have hP2_ge : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have h1_P2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  exact (abs_sub _ _).trans (by
    have h3 : 50 * P * (1 + x) ^ 3 + 800050 * (1 + x) ^ 3 ≤ 1000000 * P ^ 2 * (1 + x) ^ 3 := by
      nlinarith only [hP2_ge, h1_P2, pow_pos (by linarith only [hx0] : (0 : ℝ) < 1 + x) 3]
    linarith only [h1_term, htail_bd, h3])

/-- Step 5a of `geom_own_envelopes_family`: `OwnSourceEnvelope` for `DF_a / P²`. -/
private lemma geom_build_DF_env {β₀ ν H J Kin CD K₀ : ℝ}
    (hJ : 3 ≤ J) (_hCD : 0 ≤ CD) (hCD_K : CD ≤ K₀) (h6000_K : 6000 ≤ K₀)
    (ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1) (hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hDFu_cont : ContinuousOn (srcDFa_u K K' ν β₀) (Ici 0))
    (hDFv_cont : ContinuousOn (srcDFa_v K K' ν β₀) (Ici 0))
    (hDFI : IntegrableOn (fun x => ((x * deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) ^ 2 +
      (x * deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0))
    (hDFX : √(∫ x in Ioi 0, ((x * deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) ^ 2 +
      (x * deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
      CD * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hDs : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x| +
      |x * deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x| ≤
        6000 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2)
    (hTDF : ∀ x ≥ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin,
      |srcDFa_u K K' ν β₀ x| ≤ 28 * (mZero K K' β₀ ν).2.2.2.1 *
        Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-H) * (1 + x) ^ 3)
    (hDF_glob : ∀ x ≥ 0,
      |srcDFa_u K K' ν β₀ x| ≤ 200 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3 ∧
      |srcDFa_v K K' ν β₀ x| ≤ 200 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3) :
    let a := (mZero K K' β₀ ν).2.2.2.1
    let P := Pstar a
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ 8
      (fun x => srcDFa_u K K' ν β₀ x / P ^ 2) (fun x => srcDFa_v K K' ν β₀ x / P ^ 2) := by
  intro a P
  set y := mZero K K' β₀ ν
  have ha0 : 0 < a := by linarith only [ha1]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hP2pos : 0 < P ^ 2 := by positivity
  have hK0 : 0 ≤ K₀ := by linarith only [h6000_K]
  have h1a8_a7 : a ^ 7 ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact (pow_le_pow_left₀ ha0.le (by linarith only : a ≤ 1 + a) 7).trans (pow_le_pow_right₀ h1a (by norm_num))
  have h1a8_a : a ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact (by linarith only : a ≤ 1 + a).trans (le_self_pow₀ h1a (by norm_num))
  have hJ_le : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (3 : ℕ) ≤ (1 + x) ^ J := fun x hx => by
    rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hJ
  have hP_neg1 : P ^ (-(1 : ℝ)) = P⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_one]
  have hDFu_m : Measurable (fun x => srcDFa_u K K' ν β₀ x / P ^ 2) := by
    have h1 : srcDFa_u K K' ν β₀ = fun x => if 0 ≤ x then srcDFa_u K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcDFa_u, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hDFu_cont).div_const _
  have hDFv_m : Measurable (fun x => srcDFa_v K K' ν β₀ x / P ^ 2) := by
    have h1 : srcDFa_v K K' ν β₀ = fun x => if 0 ≤ x then srcDFa_v K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcDFa_v, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hDFv_cont).div_const _
  have hint_eq : ∀ x ∈ Ioi (0 : ℝ),
      ((srcDFa_u K K' ν β₀ x / P ^ 2) ^ 2 + (srcDFa_v K K' ν β₀ x / P ^ 2) ^ 2) * gw a x =
      (((x * deriv (fun t => t * asmF' K K' β₀ ν y t) x) ^ 2 +
        (x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) ^ 2) * gw a x) / P ^ 4 := fun x hx => by
    dsimp only [srcDFa_u, srcDFa_v, y]
    rw [ite_eq_left (le_of_lt (mem_Ioi.mp hx)), ite_eq_left (le_of_lt (mem_Ioi.mp hx))]
    field_simp [hP0.ne']
  refine ⟨hDFu_m, hDFv_m, IntegrableOn.congr_fun (hDFI.div_const (P ^ 4))
      (fun x hx => (hint_eq x hx).symm) measurableSet_Ioi, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_div,
      Real.sqrt_div' _ (by positivity), show P ^ 4 = (P ^ 2) ^ 2 by ring, Real.sqrt_sq hP2pos.le]
    rw [hP_neg1, ← div_eq_mul_inv]
    calc √(∫ x in Ioi 0, ((x * deriv (fun t => t * asmF' K K' β₀ ν y t) x) ^ 2 +
            (x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) ^ 2) * gw a x) / P ^ 2
        ≤ (CD * a ^ 7 * P) / P ^ 2 := div_le_div_of_nonneg_right hDFX hP2pos.le
      _ = CD * a ^ 7 / P := by field_simp [hP0.ne']
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) / P := div_le_div_of_nonneg_right
          (mul_le_mul hCD_K h1a8_a7 (by positivity) hK0) hP0.le
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    dsimp only [srcDFa_u, srcDFa_v]; rw [ite_eq_left hx.1, ite_eq_left hx.1]
    calc |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x| +
          |x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x|
        ≤ 6000 * a * P ^ 2 := hDs x hx
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h6000_K h1a8_a ha0.le hK0) hP2pos.le
  · intro x hx0 hxc
    rw [abs_div, abs_of_pos hP2pos, div_le_iff₀ hP2pos]
    calc |srcDFa_u K K' ν β₀ x| ≤ 28 * a * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := hTDF x hxc
      _ = (28 * a) * P ^ (-H) * (1 + x) ^ 3 * P ^ 2 := by ring
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * P ^ (-H) * (1 + x) ^ J * P ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hP2pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [h6000_K]) h1a8_a ha0.le hK0) (Real.rpow_nonneg hP0.le _))
            (hJ_le x hx0) (by positivity) (by positivity)
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    obtain ⟨h1, h2⟩ := hDF_glob x hx
    have h1x3 : (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm
    rw [← h1x3]
    calc |srcDFa_u K K' ν β₀ x| + |srcDFa_v K K' ν β₀ x|
        ≤ 400 * a * P ^ 2 * (1 + x) ^ 3 := by linarith only [h1, h2]
      _ = 400 * a * (1 + x) ^ 3 * P ^ 2 := by ring
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * (1 + x) ^ 3 * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [h6000_K]) h1a8_a ha0.le hK0) (by positivity)) hP2pos.le

/-- Step 5b of `geom_own_envelopes_family`: `OwnSourceEnvelope` for `Ḟ_a / P²`. -/
private lemma geom_build_Fd_env {β₀ ν H J Kin C₇ K₀ : ℝ}
    (hJ : 3 ≤ J) (hC₇ : 0 ≤ C₇) (hK_ge : C₇ + 3000000 ≤ K₀)
    (ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1) (hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hFdu_cont : ContinuousOn (srcFaDot_u K K' ν β₀) (Ici 0))
    (hFdv_cont : ContinuousOn (srcFaDot_v K K' ν β₀) (Ici 0))
    (h7FI : IntegrableOn (fun x => ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
      (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0))
    (h7F : √(∫ x in Ioi 0, ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
      (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
      C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1)
    (h7s : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
      |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)| ≤
        C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hTFd : ∀ x ≥ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin,
      |srcFaDot_u K K' ν β₀ x| ≤ 2000000 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 *
        Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-H) * (1 + x) ^ 3)
    (hFd_glob : ∀ x ≥ 0, |srcFaDot_u K K' ν β₀ x| + |srcFaDot_v K K' ν β₀ x| ≤
      (C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 + 3000000) * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3) :
    let a := (mZero K K' β₀ ν).2.2.2.1
    let P := Pstar a
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ 8
      (fun x => srcFaDot_u K K' ν β₀ x / P ^ 2) (fun x => srcFaDot_v K K' ν β₀ x / P ^ 2) := by
  intro a P
  have ha0 : 0 < a := by linarith only [ha1]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hP2pos : 0 < P ^ 2 := by positivity
  have hK0 : 0 ≤ K₀ := by linarith only [hC₇, hK_ge]
  have h1a8_a7 : a ^ 7 ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact (pow_le_pow_left₀ ha0.le (by linarith only : a ≤ 1 + a) 7).trans (pow_le_pow_right₀ h1a (by norm_num))
  have h1a8_1 : 1 ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact one_le_pow₀ h1a
  have hJ_le : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (3 : ℕ) ≤ (1 + x) ^ J := fun x hx => by
    rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hJ
  have hP_neg1 : P ^ (-(1 : ℝ)) = P⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_one]
  have hFdu_m : Measurable (fun x => srcFaDot_u K K' ν β₀ x / P ^ 2) := by
    have h1 : srcFaDot_u K K' ν β₀ = fun x => if 0 ≤ x then srcFaDot_u K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcFaDot_u, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hFdu_cont).div_const _
  have hFdv_m : Measurable (fun x => srcFaDot_v K K' ν β₀ x / P ^ 2) := by
    have h1 : srcFaDot_v K K' ν β₀ = fun x => if 0 ≤ x then srcFaDot_v K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcFaDot_v, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hFdv_cont).div_const _
  have hint_eq : ∀ x ∈ Ioi (0 : ℝ),
      ((srcFaDot_u K K' ν β₀ x / P ^ 2) ^ 2 + (srcFaDot_v K K' ν β₀ x / P ^ 2) ^ 2) * gw a x =
      (((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
        (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) * gw a x) / P ^ 4 := fun x hx => by
    dsimp only [srcFaDot_u, srcFaDot_v]
    rw [ite_eq_left (le_of_lt (mem_Ioi.mp hx)), ite_eq_left (le_of_lt (mem_Ioi.mp hx))]
    field_simp [hP0.ne']
  refine ⟨hFdu_m, hFdv_m, IntegrableOn.congr_fun (h7FI.div_const (P ^ 4))
      (fun x hx => (hint_eq x hx).symm) measurableSet_Ioi, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_div,
      Real.sqrt_div' _ (by positivity), show P ^ 4 = (P ^ 2) ^ 2 by ring, Real.sqrt_sq hP2pos.le,
      hP_neg1, ← div_eq_mul_inv]
    calc √(∫ x in Ioi 0, ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
            (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) * gw a x) / P ^ 2
        ≤ (C₇ * a ^ 7 * P) / P ^ 2 := div_le_div_of_nonneg_right h7F hP2pos.le
      _ = C₇ * a ^ 7 / P := by field_simp [hP0.ne']
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) / P := div_le_div_of_nonneg_right
          (mul_le_mul (by linarith only [hK_ge]) h1a8_a7 (by positivity) hK0) hP0.le
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    dsimp only [srcFaDot_u, srcFaDot_v]; rw [ite_eq_left hx.1, ite_eq_left hx.1, abs_neg, abs_neg]
    calc |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
          |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)|
        ≤ C₇ * a ^ 7 * P := h7s x hx
      _ ≤ C₇ * a ^ 7 * P ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hP1 (by norm_num)) (by positivity)
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hK_ge]) h1a8_a7 (by positivity) hK0) hP2pos.le
  · intro x hx0 hxc
    rw [abs_div, abs_of_pos hP2pos, div_le_iff₀ hP2pos]
    calc |srcFaDot_u K K' ν β₀ x| ≤ 2000000 * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := hTFd x hxc
      _ = 2000000 * 1 * P ^ (-H) * (1 + x) ^ 3 * P ^ 2 := by ring
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * P ^ (-H) * (1 + x) ^ J * P ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hP2pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [hC₇, hK_ge]) h1a8_1 zero_le_one hK0) (Real.rpow_nonneg hP0.le _))
            (hJ_le x hx0) (by positivity) (by positivity)
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    have h1x3 : (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm
    rw [← h1x3]
    calc |srcFaDot_u K K' ν β₀ x| + |srcFaDot_v K K' ν β₀ x|
        ≤ (C₇ * a ^ 7 + 3000000) * P ^ 2 * (1 + x) ^ 3 := hFd_glob x hx
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * (1 + x) ^ 3 * P ^ 2 := by
          have hcoef : C₇ * a ^ 7 + 3000000 ≤ K₀ * (1 + a) ^ (8 : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left h1a8_a7 hC₇
            have h2 : 3000000 ≤ 3000000 * (1 + a) ^ (8 : ℝ) := le_mul_of_one_le_right (by norm_num) h1a8_1
            have h3 : (C₇ + 3000000) * (1 + a) ^ (8 : ℝ) ≤ K₀ * (1 + a) ^ (8 : ℝ) :=
              mul_le_mul_of_nonneg_right hK_ge (by positivity)
            linarith only [h1, h2, h3]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (1 + x) ^ 3)) hP2pos.le
          linarith only [this]

/-- Step 5c of `geom_own_envelopes_family`: `OwnSourceEnvelope` for `DG / P²`. -/
private lemma geom_build_DG_env {β₀ ν H J Kin C₇ K₀ : ℝ}
    (hJ : 3 ≤ J) (hC₇ : 0 ≤ C₇) (hK_ge : C₇ + 3000000 ≤ K₀)
    (ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1) (hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hc0 : 0 ≤ β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * (mZero K K' β₀ ν).2.2.2.1))
    (hc1 : β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * (mZero K K' β₀ ν).2.2.2.1) ≤ 1)
    (hDGu_eq : ∀ x ≥ 0, srcDG_u K K' ν β₀ x = srcFaDot_u K K' ν β₀ x +
      (β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * (mZero K K' β₀ ν).2.2.2.1)) * srcDFa_u K K' ν β₀ x)
    (hDGv_eq : ∀ x ≥ 0, srcDG_v K K' ν β₀ x = srcFaDot_v K K' ν β₀ x +
      (β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * (mZero K K' β₀ ν).2.2.2.1)) * srcDFa_v K K' ν β₀ x)
    (hDGu_cont : ContinuousOn (srcDG_u K K' ν β₀) (Ici 0))
    (hDGv_cont : ContinuousOn (srcDG_v K K' ν β₀) (Ici 0))
    (h7GI : IntegrableOn (fun x => ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
        β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
          -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x) ^ 2 +
      (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
        β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
          (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0))
    (h7G : √(∫ x in Ioi 0, ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
        β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
          -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x) ^ 2 +
      (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
        β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
          (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x) ^ 2) *
      gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
      C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1)
    (h7s : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
      |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)| ≤
        C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1)
    (hDs : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x| +
      |x * deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x| ≤
        6000 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2)
    (hTDF : ∀ x ≥ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin,
      |srcDFa_u K K' ν β₀ x| ≤ 28 * (mZero K K' β₀ ν).2.2.2.1 *
        Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-H) * (1 + x) ^ 3)
    (hTFd : ∀ x ≥ cutX innerC0 (Pstar (mZero K K' β₀ ν).2.2.2.1) Kin,
      |srcFaDot_u K K' ν β₀ x| ≤ 2000000 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 *
        Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-H) * (1 + x) ^ 3)
    (hDF_glob : ∀ x ≥ 0,
      |srcDFa_u K K' ν β₀ x| ≤ 200 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3 ∧
      |srcDFa_v K K' ν β₀ x| ≤ 200 * (mZero K K' β₀ ν).2.2.2.1 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3)
    (hFd_glob : ∀ x ≥ 0, |srcFaDot_u K K' ν β₀ x| + |srcFaDot_v K K' ν β₀ x| ≤
      (C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 + 3000000) * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 * (1 + x) ^ 3) :
    let a := (mZero K K' β₀ ν).2.2.2.1
    let P := Pstar a
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ 8
      (fun x => srcDG_u K K' ν β₀ x / P ^ 2) (fun x => srcDG_v K K' ν β₀ x / P ^ 2) := by
  intro a P
  set y := mZero K K' β₀ ν
  have ha0 : 0 < a := by linarith only [ha1]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hP2pos : 0 < P ^ 2 := by positivity
  have hK0 : 0 ≤ K₀ := by linarith only [hC₇, hK_ge]
  have h1a8_a7 : a ^ 7 ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact (pow_le_pow_left₀ ha0.le (by linarith only : a ≤ 1 + a) 7).trans (pow_le_pow_right₀ h1a (by norm_num))
  have h1a8_a : a ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact (by linarith only : a ≤ 1 + a).trans (le_self_pow₀ h1a (by norm_num))
  have h1a8_1 : 1 ≤ (1 + a) ^ (8 : ℝ) := by
    rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
    exact one_le_pow₀ h1a
  have hJ_le : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (3 : ℕ) ≤ (1 + x) ^ J := fun x hx => by
    rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hJ
  have hP_neg1 : P ^ (-(1 : ℝ)) = P⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_one]
  have hDGu_m : Measurable (fun x => srcDG_u K K' ν β₀ x / P ^ 2) := by
    have h1 : srcDG_u K K' ν β₀ = fun x => if 0 ≤ x then srcDG_u K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcDG_u, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hDGu_cont).div_const _
  have hDGv_m : Measurable (fun x => srcDG_v K K' ν β₀ x / P ^ 2) := by
    have h1 : srcDG_v K K' ν β₀ = fun x => if 0 ≤ x then srcDG_v K K' ν β₀ x else 0 := by
      ext x; by_cases hx : 0 ≤ x <;> simp [srcDG_v, hx]
    rw [h1]; exact (measurable_ite_Ici_of_continuousOn hDGv_cont).div_const _
  have hint_eq : ∀ x ∈ Ioi (0 : ℝ),
      ((srcDG_u K K' ν β₀ x / P ^ 2) ^ 2 + (srcDG_v K K' ν β₀ x / P ^ 2) ^ 2) * gw a x =
      (((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν y x)) x) ^ 2 +
        (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
            (-(x * asmW' K K' β₀ ν y x) - 2)) x) ^ 2) * gw a x) / P ^ 4 := fun x hx => by
    dsimp only [srcDG_u, srcDG_v, y]
    rw [ite_eq_left (le_of_lt (mem_Ioi.mp hx)), ite_eq_left (le_of_lt (mem_Ioi.mp hx))]
    have hdiv_sq : ∀ A B W : ℝ, ((A / P ^ 2) ^ 2 + (B / P ^ 2) ^ 2) * W = ((A ^ 2 + B ^ 2) * W) / P ^ 4 :=
      fun A B W => by ring
    exact hdiv_sq _ _ _
  have hDG_tri : ∀ x ≥ 0,
      |srcDG_u K K' ν β₀ x| ≤ |srcFaDot_u K K' ν β₀ x| + |srcDFa_u K K' ν β₀ x| ∧
      |srcDG_v K K' ν β₀ x| ≤ |srcFaDot_v K K' ν β₀ x| + |srcDFa_v K K' ν β₀ x| := fun x hx => by
    rw [hDGu_eq x hx, hDGv_eq x hx]
    constructor
    · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
    · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
  refine ⟨hDGu_m, hDGv_m, IntegrableOn.congr_fun (h7GI.div_const (P ^ 4))
      (fun x hx => (hint_eq x hx).symm) measurableSet_Ioi, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_div,
      Real.sqrt_div' _ (by positivity), show P ^ 4 = (P ^ 2) ^ 2 by ring, Real.sqrt_sq hP2pos.le,
      hP_neg1, ← div_eq_mul_inv]
    calc √(∫ x in Ioi 0, ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
              -(x * asmF' K K' β₀ ν y x)) x) ^ 2 +
          (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * ThermoBlowup.famA K K' ν β₀) *
              (-(x * asmW' K K' β₀ ν y x) - 2)) x) ^ 2) * gw a x) / P ^ 2
        ≤ (C₇ * a ^ 7 * P) / P ^ 2 := div_le_div_of_nonneg_right h7G hP2pos.le
      _ = C₇ * a ^ 7 / P := by field_simp [hP0.ne']
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) / P := div_le_div_of_nonneg_right
          (mul_le_mul (by linarith only [hK_ge]) h1a8_a7 (by positivity) hK0) hP0.le
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    obtain ⟨g1, g2⟩ := hDG_tri x hx.1
    have s1' : |srcFaDot_u K K' ν β₀ x| + |srcFaDot_v K K' ν β₀ x| ≤ C₇ * a ^ 7 * P := by
      dsimp only [srcFaDot_u, srcFaDot_v]
      rw [ite_eq_left hx.1, ite_eq_left hx.1, abs_neg, abs_neg]
      exact h7s x hx
    have s2' : |srcDFa_u K K' ν β₀ x| + |srcDFa_v K K' ν β₀ x| ≤ 6000 * a * P ^ 2 := by
      dsimp only [srcDFa_u, srcDFa_v]
      rw [ite_eq_left hx.1, ite_eq_left hx.1]
      exact hDs x hx
    have hP_P2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    have hcoef : C₇ * a ^ 7 + 6000 * a ≤ K₀ * (1 + a) ^ (8 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h1a8_a7 hC₇
      have h2 := mul_le_mul_of_nonneg_left h1a8_a (by norm_num : (0 : ℝ) ≤ 6000)
      have h3 : (C₇ + 6000) * (1 + a) ^ (8 : ℝ) ≤ K₀ * (1 + a) ^ (8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hK_ge]) (by positivity)
      linarith only [h1, h2, h3]
    have hsum : |srcDG_u K K' ν β₀ x| + |srcDG_v K K' ν β₀ x| ≤ (C₇ * a ^ 7 + 6000 * a) * P ^ 2 := by
      have : C₇ * a ^ 7 * P ≤ C₇ * a ^ 7 * P ^ 2 := mul_le_mul_of_nonneg_left hP_P2 (by positivity)
      linarith only [g1, g2, s1', s2', this]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef hP2pos.le)
  · intro x hx0 hxc
    rw [abs_div, abs_of_pos hP2pos, div_le_iff₀ hP2pos]
    have h1 := (hDG_tri x hx0).1
    have h2 := hTFd x hxc
    have h3 := hTDF x hxc
    have hcoef : 2000000 + 28 * a ≤ K₀ * (1 + a) ^ (8 : ℝ) := by
      have hA1 : 2000000 ≤ 2000000 * (1 + a) ^ (8 : ℝ) := le_mul_of_one_le_right (by norm_num) h1a8_1
      have hA2 := mul_le_mul_of_nonneg_left h1a8_a (by norm_num : (0 : ℝ) ≤ 28)
      have hA3 : (2000000 + 28) * (1 + a) ^ (8 : ℝ) ≤ K₀ * (1 + a) ^ (8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC₇, hK_ge]) (by positivity)
      linarith only [hA1, hA2, hA3]
    calc |srcDG_u K K' ν β₀ x|
        ≤ (2000000 + 28 * a) * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := by linarith only [h1, h2, h3]
      _ = (2000000 + 28 * a) * P ^ (-H) * (1 + x) ^ 3 * P ^ 2 := by ring
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * P ^ (-H) * (1 + x) ^ J * P ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hP2pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hP0.le _))
            (hJ_le x hx0) (by positivity) (by positivity)
  · intro x hx
    refine (geom_vec_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hP2pos, ← add_div, div_le_iff₀ hP2pos]
    obtain ⟨g1, g2⟩ := hDG_tri x hx
    obtain ⟨d1, d2⟩ := hDF_glob x hx
    have f12 := hFd_glob x hx
    have h1x3 : (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast (1 + x) 3).symm
    rw [← h1x3]
    have hcoef : C₇ * a ^ 7 + 3000000 + 400 * a ≤ K₀ * (1 + a) ^ (8 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h1a8_a7 hC₇
      have h2 : 3000000 + 400 * a ≤ 3000000 * (1 + a) ^ (8 : ℝ) := by
        have h2a : 3000000 + 400 * a ≤ 3000000 * (1 + a) := by linarith only [ha0]
        have h2b : 1 + a ≤ (1 + a) ^ (8 : ℝ) := by
          rw [show (1 + a) ^ (8 : ℝ) = (1 + a) ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast (1 + a) 8]
          exact le_self_pow₀ h1a (by norm_num)
        have h2c : 3000000 * (1 + a) ≤ 3000000 * (1 + a) ^ (8 : ℝ) :=
          mul_le_mul_of_nonneg_left h2b (by norm_num)
        linarith only [h2a, h2c]
      have h3 : (C₇ + 3000000) * (1 + a) ^ (8 : ℝ) ≤ K₀ * (1 + a) ^ (8 : ℝ) :=
        mul_le_mul_of_nonneg_right hK_ge (by positivity)
      linarith only [h1, h2, h3]
    calc |srcDG_u K K' ν β₀ x| + |srcDG_v K K' ν β₀ x|
        ≤ (C₇ * a ^ 7 + 3000000 + 400 * a) * P ^ 2 * (1 + x) ^ 3 := by linarith only [g1, g2, d1, d2, f12]
      _ = (C₇ * a ^ 7 + 3000000 + 400 * a) * (1 + x) ^ 3 * P ^ 2 := by ring
      _ ≤ K₀ * (1 + a) ^ (8 : ℝ) * (1 + x) ^ 3 * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hP2pos.le

/-- **Own-profile `OwnSourceEnvelope` (with `α = 1, q₀ = 3, Kin = 20(H + 3) + 6`) and
`ContinuousOn (Ici 0)` for ALL THREE normalized geometric columns `DF_a / P_b²`, `DG / P_b²`,
`Ḟ_a / P_b²`** on the constructed family `hF : ColdFamily K K'`. -/
lemma geom_own_envelopes_family (hF : ColdFamily K K') {H J : ℝ} (hH : 6 ≤ H) (hJ : 3 ≤ J) :
    let Kin : ℝ := 20 * (H + 3) + 6
    ∃ (K₀ m₀ β₁ : ℝ), 0 ≤ K₀ ∧ 0 ≤ m₀ ∧ 0 < β₁ ∧
      ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        let a := famA K K' ν β₀
        let P := famP K K' ν β₀
        ContinuousOn (srcDFa_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDFa_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDG_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDG_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcFaDot_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcFaDot_v K K' ν β₀) (Ici 0) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDFa_u K K' ν β₀ x / P ^ 2) (fun x => srcDFa_v K K' ν β₀ x / P ^ 2) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDG_u K K' ν β₀ x / P ^ 2) (fun x => srcDG_v K K' ν β₀ x / P ^ 2) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcFaDot_u K K' ν β₀ x / P ^ 2) (fun x => srcFaDot_v K K' ν β₀ x / P ^ 2) := by
  intro Kin
  have hB : (0 : ℝ) < H + 3 := by linarith only [hH]
  obtain ⟨CD, hCD, βD, hDF⟩ := DFa_family hF
  obtain ⟨C₇, hC₇, β7, -, hH7⟩ := H7_family hF
  obtain ⟨βq, hDq⟩ := DFa_pointwise_family hF hB
  obtain ⟨βf, hFd⟩ := fadot_hot_family hF hB
  obtain ⟨βh, hhot⟩ := hot_profile_family hF hB
  obtain ⟨β6, h6⟩ := profile_H6 hF
  obtain ⟨C₁, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βx, -, hfx⟩ := fuel_dot_xderiv hF
  obtain ⟨βt, -, htx⟩ := thermal_dot_xderiv hF
  obtain ⟨βp, -, hPt⟩ := fam_point hF
  obtain ⟨βfl, -, hFlux⟩ := flux_param_deriv_tail hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  let K₀ : ℝ := CD + 3 * C₇ + 3000000
  let β₁ : ℝ := max (max (max (max βD β7) (max βq βf)) (max (max βh β6) (max βF βx)))
    (max (max (max βt βp) (max βfl βZ)) (max βA (Real.exp (384 * Kin + 110))))
  refine ⟨K₀, 8, β₁, by positivity, by norm_num,
    lt_of_lt_of_le (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)), fun β₀ hβ₀ ν hν => ?_⟩
  have hL := (le_max_left _ _).trans hβ₀
  have hR := (le_max_right _ _).trans hβ₀
  have hLL := (le_max_left _ _).trans hL
  have hLR := (le_max_right _ _).trans hL
  have hRL := (le_max_left _ _).trans hR
  have hRR := (le_max_right _ _).trans hR
  have bD : βD ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hLL
  have b7 : β7 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hLL
  have bq : βq ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hLL
  have bf : βf ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hLL
  have bh : βh ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hLR
  have b6 : β6 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hLR
  have bF : βF ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hLR
  have bx : βx ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hLR
  have bt : βt ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRL
  have bp : βp ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRL
  have bfl : βfl ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hRL
  have bZ : βZ ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hRL
  have bA : βA ≤ β₀ := (le_max_left _ _).trans hRR
  have bCut : Real.exp (384 * Kin + 110) ≤ β₀ := (le_max_right _ _).trans hRR
  obtain ⟨hy, hy0⟩ := hZ β₀ bZ ν hν
  have F := hA β₀ bA ν hν _ hy hy0
  obtain ⟨hDFI, hDFX⟩ := hDF β₀ bD ν hν
  obtain ⟨h7s, h7FI, h7F, h7GI, h7G⟩ := hH7 β₀ b7 ν hν
  obtain ⟨hDs, hDh⟩ := hDq β₀ bq ν hν
  have hFdh := hFd β₀ bf ν hν
  obtain ⟨-, hpt⟩ := hhot β₀ bh ν hν
  obtain ⟨hFpt, -, -⟩ := hFa β₀ bF ν hν
  obtain ⟨-, -, -, hA1, hA2, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hPt β₀ bp ν hν
  obtain ⟨hDwI, hDfI, hform⟩ := hFlux β₀ bfl ν hν
  have hfx' := hfx β₀ bx ν hν
  have htx' := htx β₀ bt ν hν
  set y := mZero K K' β₀ ν
  set a := y.2.2.2.1
  set P := Pstar a
  set μ := mMu K ν a y.2.2.1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith only [F.hPb]
  have ha50 : 50000 ≤ a := F.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hβ0 : 0 < β₀ := F.hβ
  obtain ⟨_, hμ4⟩ := F.hμ
  have hc0 : 0 ≤ β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * a) :=
    div_nonneg (by linarith only [hA1]) (by positivity)
  have hc1 : β₀ * deriv (ThermoBlowup.famA K K' ν) β₀ / (2 * a) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hA2, ha50]
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hPβ : β₀ ≤ P := by have := (abs_le.mp F.hPβ).1; nlinarith only [this, hβ0, ha50]
  have hlogβP : Real.log β₀ ≤ Real.log P := Real.log_le_log hβ0 hPβ
  have hcut : ∀ x ≥ cutX innerC0 P Kin, x ≥ aR β₀ y + 20 * (H + 3) * Real.log P / P := by
    intro x hx
    have hRe : aR β₀ y = 1 + (cutZ β₀ - innerC0) / P := by have := F.hηR; field_simp; linarith only [this]
    have h1 : aR β₀ y + 20 * (H + 3) * Real.log P / P ≤ cutX innerC0 P Kin := by
      rw [hRe]; unfold cutX cutZ
      have h2 : (6 * Real.log β₀ - innerC0) / P + 20 * (H + 3) * Real.log P / P =
          (6 * Real.log β₀ - innerC0 + 20 * (H + 3) * Real.log P) / P := by ring
      have h3 : 6 * Real.log β₀ - innerC0 + 20 * (H + 3) * Real.log P ≤ Kin * Real.log P - innerC0 := by
        dsimp only [Kin]; nlinarith only [hlogβP, hlogP]
      linarith only [h2, div_le_div_of_nonneg_right h3 hP0.le]
    linarith only [h1, hx]
  have hcut_ge1 : 1 ≤ cutX innerC0 P Kin := by
    have h1 := hcut (cutX innerC0 P Kin) le_rfl
    have h2 : 1 ≤ aR β₀ y := F.hR1
    have h3 : 0 ≤ 20 * (H + 3) * Real.log P / P := by positivity
    linarith only [h1, h2, h3]
  have hKin0 : 0 < Kin := by dsimp only [Kin]; linarith only [hH]
  have hcut_le3 : cutX innerC0 P Kin ≤ 3 := by
    have hlogβ : 384 * Kin + 110 ≤ Real.log β₀ := by
      have := Real.log_le_log (Real.exp_pos _) bCut; rwa [Real.log_exp] at this
    have hloglog : Real.log (Real.log β₀) ≤ Real.log β₀ - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [F.hlog])
    have hab : -(Real.log (Real.log β₀) + 7) ≤ a - 2 * Real.log β₀ := (abs_le.mp F.haβ).1
    have ha_big : 384 * Kin + 100 ≤ a := by linarith only [hlogβ, hloglog, hab, F.hlog]
    have hlogP_le : Real.log P ≤ a := by
      rw [Real.log_le_iff_le_exp hP0]
      have h4sq : 4 * √a ≤ Real.exp (a / 2) := by
        have h1 : 4 * √a ≤ a / 2 := by
          rw [← Real.sqrt_sq (by linarith only [ha50] : 0 ≤ a / 2)]
          have h16 : 4 * √a = √(16 * a) := by
            rw [Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
              rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
          rw [h16]; exact Real.sqrt_le_sqrt (by nlinarith only [ha50])
        exact h1.trans ((by linarith only : a / 2 ≤ a / 2 + 1).trans (Real.add_one_le_exp (a / 2)))
      calc P ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha1).2
        _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
        _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
    have hP4 : a ^ 4 / 384 ≤ P := Pstar_ge_pow4 (by linarith only [ha50])
    have hstep : Kin * Real.log P / P ≤ 1 := by
      rw [div_le_one hP0]
      have h1 : Kin * Real.log P ≤ Kin * a := mul_le_mul_of_nonneg_left hlogP_le hKin0.le
      have h2 : 384 * Kin ≤ a ^ 3 := by
        have : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
        linarith only [ha_big, this]
      have h3 : Kin * a ≤ a ^ 4 / 384 := by
        have := mul_le_mul_of_nonneg_right h2 ha0.le
        linarith only [this]
      linarith only [h1, h3, hP4]
    have hc0_b := innerC0_bounds
    have hc0_div : -innerC0 / P ≤ 1 := by
      rw [div_le_one hP0]; linarith only [hc0_b.1, F.hPb]
    unfold cutX
    have heq : (Kin * Real.log P - innerC0) / P = Kin * Real.log P / P + -innerC0 / P := by ring
    linarith only [heq, hstep, hc0_div]
  obtain ⟨hDFu_eq, hDFv_eq, hDGu_eq, hDGv_eq, hDFu_cont, hDFv_cont, hDGu_cont, hDGv_cont, hFdu_cont, hFdv_cont⟩ :=
    geom_ode_and_cont_at F hDwI hDfI hform hfx' htx'
  have hDF_glob := geom_DF_glob_at hν.1 F hFpt hDFu_eq hDFv_eq
  have hFd_hot_v := geom_Fd_hot_v_at hν.1 hH F hA1 hA2 hFpt hDwI (fun x hx => (hform x hx).1) hpt
    (fun t ht1 => let ⟨_, _, rd, _, _, hrd, _, h1t, _⟩ := h6 β₀ b6 ν hν t (by linarith only [ht1]); ⟨rd, hrd, (h1t ht1).2⟩)
    hcut hcut_ge1
  have hQ_eq : P ^ (-(H + 3)) = P ^ (-H) / P ^ 3 := by
    have h3 : P ^ (3 : ℝ) = P ^ 3 := by exact_mod_cast Real.rpow_natCast P 3
    rw [show -(H + 3) = -H + -3 by ring, Real.rpow_add hP0, Real.rpow_neg hP0.le (3 : ℝ), h3, div_eq_mul_inv]
  have hPH_le1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH])
  have hfQ : ∀ x ≥ cutX innerC0 P Kin, asmF K K' β₀ ν y x ≤ P ^ (-H) / P ^ 3 * (1 + x) := fun x hx => by
    obtain ⟨hf, -, -, -⟩ := hpt x (hcut x hx)
    have hx1 : 1 ≤ x := le_trans hcut_ge1 hx
    have hα1 : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hμ4, ha0]
    have h3 : (1 + x) ^ (μ / a) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : (1 : ℝ) ≤ 1 + x) hα1; rwa [Real.rpow_one] at this
    rw [← hQ_eq]
    exact hf.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hP0 _).le)
  have hTDF : ∀ x ≥ cutX innerC0 P Kin,
      |srcDFa_u K K' ν β₀ x| ≤ 28 * a * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hcut_ge1, hx]
    dsimp only [srcDFa_u]; rw [ite_eq_left hx0]
    calc |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x|
        ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * asmF K K' β₀ ν y x := hDh x (hcut x hx)
      _ ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-H) / P ^ 3 * (1 + x)) :=
          mul_le_mul_of_nonneg_left (hfQ x hx) (by positivity)
      _ = 28 * a * P ^ 2 * (P ^ (-H) / P ^ 3) * (1 + x) ^ 3 := by ring
      _ ≤ 28 * a * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := by
          have : P ^ (-H) / P ^ 3 ≤ P ^ (-H) := div_le_self (Real.rpow_pos_of_pos hP0 _).le (one_le_pow₀ hP1)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
  have hTFd : ∀ x ≥ cutX innerC0 P Kin,
      |srcFaDot_u K K' ν β₀ x| ≤ 2000000 * P ^ 2 * P ^ (-H) * (1 + x) ^ 3 := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hcut_ge1, hx]
    dsimp only [srcFaDot_u]; rw [ite_eq_left hx0, abs_neg]
    have h1 := hFdh x (hcut x hx)
    rw [hQ_eq] at h1
    have h2 : 2000000 * P ^ 3 * (P ^ (-H) / P ^ 3) * (1 + x) ^ 3 = 2000000 * P ^ (-H) * (1 + x) ^ 3 := by
      field_simp [hP0.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hP1)) (Real.rpow_pos_of_pos hP0 _).le)
      (by positivity))
  have hFd_glob : ∀ x ≥ 0, |srcFaDot_u K K' ν β₀ x| + |srcFaDot_v K K' ν β₀ x| ≤
      (C₇ * a ^ 7 + 3000000) * P ^ 2 * (1 + x) ^ 3 := fun x hx => by
    rcases le_or_gt x 3 with hx3 | hx3
    · have h1 := h7s x ⟨hx, hx3⟩
      dsimp only [srcFaDot_u, srcFaDot_v]; rw [ite_eq_left hx, ite_eq_left hx, abs_neg, abs_neg]
      have hP_P2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
      have h1x3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx])
      calc |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
            |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)|
          ≤ C₇ * a ^ 7 * P := h1
        _ ≤ C₇ * a ^ 7 * P ^ 2 := mul_le_mul_of_nonneg_left hP_P2 (by positivity)
        _ ≤ (C₇ * a ^ 7 + 3000000) * P ^ 2 * (1 + x) ^ 3 := by
            have h2 : C₇ * a ^ 7 * P ^ 2 ≤ (C₇ * a ^ 7 + 3000000) * P ^ 2 := by nlinarith only [sq_nonneg P]
            exact h2.trans (le_mul_of_one_le_right (by positivity) h1x3)
    · have hxc : cutX innerC0 P Kin ≤ x := hcut_le3.trans hx3.le
      have hu : |srcFaDot_u K K' ν β₀ x| ≤ 2000000 * P ^ 2 * (1 + x) ^ 3 :=
        (hTFd x hxc).trans (by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPH_le1 (by positivity : 0 ≤ 2000000 * P ^ 2))
            (by positivity : 0 ≤ (1 + x) ^ 3)
          linarith only [h1])
      have hv := hFd_hot_v x hxc
      have hnn : 0 ≤ C₇ * a ^ 7 * P ^ 2 * (1 + x) ^ 3 := by positivity
      linarith only [hu, hv, hnn]
  have hCD_K : CD ≤ K₀ := by dsimp only [K₀]; linarith only [hC₇]
  have h6000_K : 6000 ≤ K₀ := by dsimp only [K₀]; linarith only [hCD, hC₇]
  have hC7_K : C₇ + 3000000 ≤ K₀ := by dsimp only [K₀]; linarith only [hCD, hC₇]
  have hDF_env := geom_build_DF_env hJ hCD hCD_K h6000_K ha1 hP1 hDFu_cont hDFv_cont hDFI hDFX hDs hTDF hDF_glob
  have hFd_env := geom_build_Fd_env hJ hC₇ hC7_K ha1 hP1 hFdu_cont hFdv_cont h7FI h7F h7s hTFd hFd_glob
  have hDG_env := geom_build_DG_env hJ hC₇ hC7_K ha1 hP1 hc0 hc1 hDGu_eq hDGv_eq hDGu_cont hDGv_cont h7GI h7G h7s hDs hTDF hTFd hDF_glob hFd_glob
  exact ⟨hDFu_cont, hDFv_cont, hDGu_cont, hDGv_cont, hFdu_cont, hFdv_cont, hDF_env, hDG_env, hFd_env⟩

end GeomOwnEnvelopes

end ThermoBlowup.Actual
