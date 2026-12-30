/-
Copyright (c) 2026. All rights reserved.

# Track A, File 8: Nearby Transfer & Direct Filtering of Actual Physical Sources
(`mixedsourcev4:theorem`, `mixedsourcev4:unnormalized`, `mixedsourcev4:Mkernel`)

Instantiates all three results of Section `mixedsourcev4` (`paper.txt` lines 19712–19943;
Track A Item 7) unconditionally on the constructed family `hF : ColdFamily K K'` for the literal
named physical source columns:
- modal columns `M_i(t) = Q_t φ̇_i(t)`, `DM_i(t)`, `Dφ̇_i(t)` (`Canon.MS`, `Canon.MA`, `Canon.WS`,
  `Canon.WA`) for both central indices `i ∈ {s, amp}` (defined and bounded in `ActualK8b`),
- geometric columns `DF_a(t)`, `DG(t)`, `Ḟ_a(t)` (`asmF`, `asmF'`, `asmW`, `asmW'`, defined and
  bounded in `ActualK8a`),
- canonical prepared-space embeddings `Actual.gPrepOfReal`, `Actual.MS_in_G`, `Actual.MA_in_G`
  into `Actual.GSpace = BurnRows.GPrep`, and
- canonical frozen prepared kernels `Actual.Kprep`, `Actual.KprepRate`, `Actual.KprepFull` into
  `Actual.YSpace = Y₀ × ℂ²`.

Every headline theorem obeys Rule 5 of `COMMON.md`: all existential binders are strictly constants
or proofs, with ZERO external hypotheses beyond the parameter ranges.
-/
import ThermoBlowup.ActualK8a
import ThermoBlowup.ActualK8c
import ThermoBlowup.ActualK9

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal

namespace ThermoBlowup.Actual

section ModalGPrepEmbeddings

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical embedding of the actual complementary modal derivative `M_s(β_t)` into the target
prepared space `GSpace (famA β_s) (famP β_s) H J Kout` at profile `β_s`. -/
noncomputable def MS_in_G (ν H J Kout βs βt : ℝ) :
    GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout :=
  gPrepOfReal (famA K K' ν βs) (famP K K' ν βs) H J Kout (srcMS_u K K' ν βt) (srcMS_v K K' ν βt)

/-- Canonical embedding of the actual complementary modal derivative `M_amp(β_t)` into the target
prepared space `GSpace (famA β_s) (famP β_s) H J Kout` at profile `β_s`. -/
noncomputable def MA_in_G (ν N₀ H J Kout βs βt : ℝ) :
    GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout :=
  gPrepOfReal (famA K K' ν βs) (famP K K' ν βs) H J Kout
    (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt)

end ModalGPrepEmbeddings

/-! ### Section 3: `Kg`-Uniform Prepared & Full Artificial Kernel Bounds -/

section UniformKgKernels

variable {K K' : ℝ → ℝ → ℝ}

/-- Real-valued bounded continuous multiplication operator on `XSpace a = Lp ℂ 2 (ouMeasure a)`. -/
private noncomputable def multRealOp (a : ℝ) (φ : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hφc : Continuous φ) (hφb : ∀ x, |φ x| ≤ B) :
    XSpace a →L[ℂ] XSpace a :=
  ({ f := φ, meas := hφc.measurable, K := B, K0 := hB, bound := hφb } : Mult).op

private lemma multRealOp_ae {a B : ℝ} {φ : ℝ → ℝ} (hB : 0 ≤ B) (hφc : Continuous φ)
    (hφb : ∀ x, |φ x| ≤ B) (u : XSpace a) :
    ((multRealOp a φ B hB hφc hφb u : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (φ x : ℂ) * u x :=
  Mult.op_ae _ u

private lemma norm_multRealOp_le {a B : ℝ} {φ : ℝ → ℝ} (hB : 0 ≤ B) (hφc : Continuous φ)
    (hφb : ∀ x, |φ x| ≤ B) :
    ‖multRealOp a φ B hB hφc hφb‖ ≤ B :=
  Mult.norm_op_le _

/-- Contraction case (`Kg ≤ 100`) of `gprep_split_to_100`. -/
private lemma gprep_split_le100 {ν β H J Kg : ℝ}
    (hP100 : 100 ≤ famP K K' ν β) (hKg_le : Kg ≤ 100) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    ∃ (T_prep : GSpace a P H J Kg →L[ℂ] GSpace a P H J 100)
      (T_burn : GSpace a P H J Kg →L[ℂ] XSpace a),
      ‖T_prep‖ ≤ 4 ∧ ‖T_burn‖ ≤ 60 / P ∧
      ∀ v : GSpace a P H J Kg,
        embG K K' ν β H J Kg v = embG K K' ν β H J 100 (T_prep v) + burnOp K K' ν β (T_burn v) := by
  intro a P
  have hP0 : 0 < P := by linarith only [hP100]
  have hP1 : 1 ≤ P := by linarith only [hP100]
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hts_le : prepTailStart P Kg ≤ prepTailStart P 100 := by
    unfold prepTailStart xof
    exact max_le_max le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hKg_le hlogP0) innerC0) hP0.le))
  let resTail : BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ →L[ℂ]
      BoundedContinuousFunction (Ici (prepTailStart P 100)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => BoundedContinuousFunction.mkOfBound
          ⟨fun x => f ⟨x.1, hts_le.trans x.2⟩,
            f.continuous.comp (continuous_subtype_val.subtype_mk fun x => hts_le.trans x.2)⟩
          (2 * ‖f‖) (fun x y => by
            rw [dist_eq_norm]
            have hx := f.norm_coe_le_norm ⟨x.1, hts_le.trans x.2⟩
            have hy := f.norm_coe_le_norm ⟨y.1, hts_le.trans y.2⟩
            change ‖f ⟨x.1, hts_le.trans x.2⟩ - f ⟨y.1, hts_le.trans y.2⟩‖ ≤ 2 * ‖f‖
            exact (norm_sub_le _ _).trans (by linarith only [hx, hy]))
        map_add' := fun f g => by ext x; rfl
        map_smul' := fun c f => by ext x; rfl }
      1 (fun f => by
        rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
        intro x; exact f.norm_coe_le_norm ⟨x.1, hts_le.trans x.2⟩)
  let T_amb : GAmbient a P Kg →L[ℂ] GAmbient a P 100 :=
    LinearMap.mkContinuous
      { toFun := fun v => (v.1, (v.2.1, resTail v.2.2))
        map_add' := fun v w => by ext <;> rfl
        map_smul' := fun c v => by ext <;> rfl }
      1 (fun v => by
        rw [one_mul]; simp only [Prod.norm_def]
        have h1 : ‖resTail v.2.2‖ ≤ ‖v.2.2‖ := by
          have hle := ContinuousLinearMap.le_opNorm resTail v.2.2
          have hn : ‖resTail‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
          nlinarith only [hle, hn, norm_nonneg v.2.2]
        exact max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
          (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hmaps : ∀ v ∈ (GPrepDense a P H J Kg).topologicalClosure,
      T_amb v ∈ (GPrepDense a P H J 100).topologicalClosure := fun v hv => by
    have hsub : T_amb '' (GPrepDense a P H J Kg : Set (GAmbient a P Kg)) ⊆
        (GPrepDense a P H J 100 : Set (GAmbient a P 100)) := by
      rintro _ ⟨w, ⟨gu, gv, h1, h2, h3, h4, h5, h6⟩, rfl⟩
      exact ⟨gu, gv, h1, h2, h3, h4, h5, fun x => h6 ⟨x.1, hts_le.trans x.2⟩⟩
    exact (closure_minimal (hsub.trans subset_closure) (GPrepDense a P H J 100).isClosed_topologicalClosure)
      (image_closure_subset_closure_image T_amb.continuous ⟨v, hv, rfl⟩)
  let T_prep : GSpace a P H J Kg →L[ℂ] GSpace a P H J 100 :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨T_amb v.1, hmaps v.1 v.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add T_amb _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul T_amb c _) }
      1 (fun v => by
        change ‖T_amb v.1‖ ≤ 1 * ‖v.1‖
        have hn : ‖T_amb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        exact (T_amb.le_opNorm v.1).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  refine ⟨T_prep, 0, (LinearMap.mkContinuous_norm_le _ zero_le_one _).trans (by norm_num),
    by rw [norm_zero]; positivity, fun v => ?_⟩
  simp only [zero_apply, map_zero, add_zero]
  rfl

set_option maxHeartbeats 800000 in
/-- Main cutoff case (`100 < Kg`) of `gprep_split_to_100`. -/
private lemma gprep_split_gt100 {ν β H J Kg : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hP100 : 100 ≤ famP K K' ν β) (hKg_gt : 100 < Kg)
    (hE_lo : ∀ x ∈ Icc (xof (famP K K' ν β) innerC0 (100 * Real.log (famP K K' ν β)) - 1 / famP K K' ν β)
        (xof (famP K K' ν β) innerC0 (Kg * Real.log (famP K K' ν β)) + 1 / famP K K' ν β),
      (famP K K' ν β) ^ 2 / 3200 ≤ (prof K K' ν β).E x)
    (hEc : Continuous (prof K K' ν β).E) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    ∃ (T_prep : GSpace a P H J Kg →L[ℂ] GSpace a P H J 100)
      (T_burn : GSpace a P H J Kg →L[ℂ] XSpace a),
      ‖T_prep‖ ≤ 4 ∧ ‖T_burn‖ ≤ 60 / P ∧
      ∀ v : GSpace a P H J Kg,
        embG K K' ν β H J Kg v = embG K K' ν β H J 100 (T_prep v) + burnOp K K' ν β (T_burn v) := by
  intro a P
  have hP0 : 0 < P := by linarith only [hP100]
  have hP1 : 1 ≤ P := by linarith only [hP100]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hlogP4 : 4 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 4).trans (by linarith only [hP100])
  have hc0_2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  let x_lo : ℝ := xof P innerC0 (100 * Real.log P)
  let x_hi : ℝ := xof P innerC0 (Kg * Real.log P)
  have hx_lo_ge1 : 1 ≤ x_lo := by
    unfold x_lo xof
    have hnum : 0 ≤ 100 * Real.log P - innerC0 := by linarith only [(abs_le.mp hc0_2).2, hlogP4]
    have : 0 ≤ (100 * Real.log P - innerC0) / P := div_nonneg hnum hP0.le
    linarith only [this]
  have hx_lo_lt_hi : x_lo < x_hi := by
    unfold x_lo x_hi xof
    have h1 : 100 * Real.log P < Kg * Real.log P := mul_lt_mul_of_pos_right hKg_gt (by linarith only [hlogP4])
    have h2 : (100 * Real.log P - innerC0) / P < (Kg * Real.log P - innerC0) / P :=
      div_lt_div_of_pos_right (by linarith only [h1]) hP0
    linarith only [h2]
  have hts100 : prepTailStart P 100 = x_lo := max_eq_right (by linarith only [hx_lo_ge1])
  have htsKg : prepTailStart P Kg = x_hi := max_eq_right (by linarith only [hx_lo_ge1, hx_lo_lt_hi])
  let χ : ℝ → ℝ := fun x => max 0 (min 1 (min (P * (x - (x_lo - 1 / P))) (P * ((x_hi + 1 / P) - x))))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x ∈ Icc x_lo x_hi, χ x = 1 := fun x hx => by
    have h1 : 1 ≤ P * (x - (x_lo - 1 / P)) := by
      have : 1 / P ≤ x - (x_lo - 1 / P) := by linarith only [hx.1]
      have := mul_le_mul_of_nonneg_left this hP0.le
      rwa [mul_one_div_cancel hP0.ne'] at this
    have h2 : 1 ≤ P * ((x_hi + 1 / P) - x) := by
      have : 1 / P ≤ (x_hi + 1 / P) - x := by linarith only [hx.2]
      have := mul_le_mul_of_nonneg_left this hP0.le
      rwa [mul_one_div_cancel hP0.ne'] at this
    dsimp only [χ]; rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hχ_zero_out : ∀ x, x ∉ Ioo (x_lo - 1 / P) (x_hi + 1 / P) → χ x = 0 := fun x hx => by
    simp only [mem_Ioo, not_and_or, not_lt] at hx
    dsimp only [χ]
    refine max_eq_left (min_le_of_right_le ?_)
    rcases hx with hle | hge
    · exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [hle]))
    · exact min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [hge]))
  have h1mχ_b : ∀ x, |1 - χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (by linarith only [(hχ_01 x).2])]; linarith only [(hχ_01 x).1]
  have hνχ_b : ∀ x, |ν⁻¹ * χ x| ≤ 2 := fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (hχ_01 x).1]
    exact (mul_le_mul hνinv (hχ_01 x).2 (hχ_01 x).1 zero_le_two).trans_eq (mul_one 2)
  let M1 : XSpace a →L[ℂ] XSpace a := multRealOp a (fun x => 1 - χ x) 1 zero_le_one (continuous_const.sub hχ_cont) h1mχ_b
  let M2 : XSpace a →L[ℂ] XSpace a := multRealOp a (fun x => ν⁻¹ * χ x) 2 zero_le_two (continuous_const.mul hχ_cont) hνχ_b
  have hM1_n : ‖M1‖ ≤ 1 := norm_multRealOp_le zero_le_one _ _
  have hM2_n : ‖M2‖ ≤ 2 := norm_multRealOp_le zero_le_two _ _
  have htail_cont : ∀ f : BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ,
      Continuous (fun x : Ici (prepTailStart P 100) =>
        if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * f ⟨x.1, h⟩ else 0) := fun f => by
    let g1 : Ici (prepTailStart P 100) → ℂ := fun x =>
      ((1 - χ x.1 : ℝ) : ℂ) * f ⟨max x.1 (prepTailStart P Kg), mem_Ici.mpr (le_max_right _ _)⟩
    have hg1_c : Continuous g1 :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub hχ_cont).comp continuous_subtype_val)).mul
        (f.continuous.comp ((continuous_subtype_val.max continuous_const).subtype_mk fun x => mem_Ici.mpr (le_max_right _ _)))
    refine hg1_c.congr fun x => ?_
    dsimp only [g1]
    split_ifs with h
    · congr 1; exact congrArg f (Subtype.ext (max_eq_left h))
    · have hx_in : x.1 ∈ Icc x_lo x_hi := ⟨hts100 ▸ x.2, le_of_lt (lt_of_not_ge (htsKg ▸ h))⟩
      rw [hχ_one x.1 hx_in]; simp
  let tailOp : BoundedContinuousFunction (Ici (prepTailStart P Kg)) ℂ →L[ℂ]
      BoundedContinuousFunction (Ici (prepTailStart P 100)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => BoundedContinuousFunction.mkOfBound
          ⟨fun x => if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * f ⟨x.1, h⟩ else 0,
            htail_cont f⟩
          (2 * ‖f‖) (fun x y => by
            have hpt : ∀ z : Ici (prepTailStart P 100),
                ‖if h : prepTailStart P Kg ≤ z.1 then ((1 - χ z.1 : ℝ) : ℂ) * f ⟨z.1, h⟩ else 0‖ ≤ ‖f‖ := fun z => by
              split_ifs with h
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact (mul_le_mul (h1mχ_b z.1) (f.norm_coe_le_norm ⟨z.1, h⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              · rw [norm_zero]; exact norm_nonneg f
            rw [dist_eq_norm]
            change ‖(if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * f ⟨x.1, h⟩ else 0) -
              (if h : prepTailStart P Kg ≤ y.1 then ((1 - χ y.1 : ℝ) : ℂ) * f ⟨y.1, h⟩ else 0)‖ ≤ 2 * ‖f‖
            exact (norm_sub_le _ _).trans (by linarith only [hpt x, hpt y]))
        map_add' := fun f g => by
          ext x
          change (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * (f ⟨x.1, h⟩ + g ⟨x.1, h⟩) else 0) =
            (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * f ⟨x.1, h⟩ else 0) +
            (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * g ⟨x.1, h⟩ else 0)
          split_ifs <;> ring
        map_smul' := fun c f => by
          ext x
          change (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * (c * f ⟨x.1, h⟩) else 0) =
            c * (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * f ⟨x.1, h⟩ else 0)
          split_ifs <;> ring }
      1 (fun f => by
        rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
        intro z
        change ‖if h : prepTailStart P Kg ≤ z.1 then ((1 - χ z.1 : ℝ) : ℂ) * f ⟨z.1, h⟩ else 0‖ ≤ ‖f‖
        split_ifs with h
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (h1mχ_b z.1) (f.norm_coe_le_norm ⟨z.1, h⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [norm_zero]; exact norm_nonneg f)
  have htail_n : ‖tailOp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let cptOp : BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) →L[ℂ]
      BoundedContinuousFunction (Icc (0 : ℝ) 3) (ℂ × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f => BoundedContinuousFunction.mkOfCompact
          ⟨fun x => (((1 - χ x.1 : ℝ) : ℂ) * (f x).1, (f x).2 + ((ν⁻¹ * χ x.1 : ℝ) : ℂ) * (f x).1),
            (((Complex.continuous_ofReal.comp ((continuous_const.sub hχ_cont).comp continuous_subtype_val)).mul
              (continuous_fst.comp f.continuous)).prodMk
              ((continuous_snd.comp f.continuous).add
                ((Complex.continuous_ofReal.comp ((continuous_const.mul hχ_cont).comp continuous_subtype_val)).mul
                  (continuous_fst.comp f.continuous))))⟩
        map_add' := fun f g => by
          ext x
          · simp [mul_add]
          · simp [mul_add]; ring
        map_smul' := fun c f => by ext x <;> simp [mul_add, mul_left_comm] }
      3 (fun f => by
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        intro x; dsimp only [Prod.norm_def]
        have h1 : ‖(f x).1‖ ≤ ‖f‖ := (norm_fst_le (f x)).trans (f.norm_coe_le_norm x)
        have h2 : ‖(f x).2‖ ≤ ‖f‖ := (norm_snd_le (f x)).trans (f.norm_coe_le_norm x)
        refine max_le ?_ ?_
        · change ‖((1 - χ x.1 : ℝ) : ℂ) * (f x).1‖ ≤ 3 * ‖f‖
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (h1mχ_b x.1) h1 (norm_nonneg _) zero_le_one).trans (by linarith only [norm_nonneg f])
        · change ‖(f x).2 + ((ν⁻¹ * χ x.1 : ℝ) : ℂ) * (f x).1‖ ≤ 3 * ‖f‖
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h3 := mul_le_mul (hνχ_b x.1) h1 (norm_nonneg _) zero_le_two
          linarith only [h2, h3])
  have hcpt_n : ‖cptOp‖ ≤ 3 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  let T_amb : GAmbient a P Kg →L[ℂ] GAmbient a P 100 :=
    LinearMap.mkContinuous
      { toFun := fun v => ((M1 v.1.1, v.1.2 + M2 v.1.1), (cptOp v.2.1, tailOp v.2.2))
        map_add' := fun v w => by
          refine Prod.ext (Prod.ext (map_add M1 _ _) ?_) (Prod.ext (map_add cptOp _ _) (map_add tailOp _ _))
          change v.1.2 + w.1.2 + M2 (v.1.1 + w.1.1) = (v.1.2 + M2 v.1.1) + (w.1.2 + M2 w.1.1)
          rw [map_add M2]; abel_nf
        map_smul' := fun c v => by
          refine Prod.ext (Prod.ext (map_smul M1 c _) ?_) (Prod.ext (map_smul cptOp c _) (map_smul tailOp c _))
          change c • v.1.2 + M2 (c • v.1.1) = c • (v.1.2 + M2 v.1.1)
          rw [map_smul M2, smul_add] }
      4 (fun v => by
        have hv11 : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
        have hv12 : ‖v.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1).trans (norm_fst_le v)
        have hv21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
        have hv22 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
        change max (max ‖M1 v.1.1‖ ‖v.1.2 + M2 v.1.1‖) (max ‖cptOp v.2.1‖ ‖tailOp v.2.2‖) ≤ 4 * ‖v‖
        refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
        · exact (M1.le_opNorm v.1.1).trans ((mul_le_mul hM1_n hv11 (norm_nonneg _) zero_le_one).trans (by linarith only [norm_nonneg v]))
        · exact (norm_add_le _ _).trans (add_le_add hv12 ((M2.le_opNorm v.1.1).trans
            (mul_le_mul hM2_n hv11 (norm_nonneg _) zero_le_two)) |>.trans (by linarith only [norm_nonneg v]))
        · exact (cptOp.le_opNorm v.2.1).trans ((mul_le_mul hcpt_n hv21 (norm_nonneg _) (by norm_num)).trans (by linarith only [norm_nonneg v]))
        · exact (tailOp.le_opNorm v.2.2).trans ((mul_le_mul htail_n hv22 (norm_nonneg _) zero_le_one).trans (by linarith only [norm_nonneg v])))
  have hmaps : ∀ v ∈ (GPrepDense a P H J Kg).topologicalClosure,
      T_amb v ∈ (GPrepDense a P H J 100).topologicalClosure := fun v hv => by
    have hsub : T_amb '' (GPrepDense a P H J Kg : Set (GAmbient a P Kg)) ⊆
        (GPrepDense a P H J 100 : Set (GAmbient a P 100)) := by
      rintro _ ⟨w, ⟨gu, gv, hcu, hcv, haeu, haev, hcpt, htail⟩, rfl⟩
      refine ⟨fun x => ((1 - χ x : ℝ) : ℂ) * gu x, fun x => gv x + ((ν⁻¹ * χ x : ℝ) : ℂ) * gu x,
        (Complex.continuous_ofReal.comp (continuous_const.sub hχ_cont)).continuousOn.mul hcu,
        hcv.add ((Complex.continuous_ofReal.comp (continuous_const.mul hχ_cont)).continuousOn.mul hcu),
        ?_, ?_, ?_, ?_⟩
      · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (T_amb w).1).1 = M1 (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1) := by
          change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • M1 w.1.1 = M1 ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1.1)
          rw [map_smul M1]
        rw [h1]
        have hm1 := multRealOp_ae (a := a) zero_le_one (continuous_const.sub hχ_cont) h1mχ_b
          (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1)
        change ((M1 (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1) : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] _ at hm1
        filter_upwards [hm1, haeu] with x hx1 hx2
        rw [hx1, hx2]; rfl
      · have h1 : ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (T_amb w).1).2 =
            ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).2 + M2 (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1) := by
          change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (w.1.2 + M2 w.1.1) =
            (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1.2 + M2 ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1.1)
          rw [smul_add, map_smul M2]
        rw [h1]
        have hm2 := multRealOp_ae (a := a) zero_le_two (continuous_const.mul hχ_cont) hνχ_b
          (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1)
        change ((M2 (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1) : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] _ at hm2
        filter_upwards [Lp.coeFn_add ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).2
            (M2 (((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • w.1).1)), hm2, haev, haeu] with x hadd hm hv hu
        simp only [Pi.add_apply] at hadd
        rw [hadd, hm, hv, hu]; rfl
      · intro x
        show (((1 - χ x.1 : ℝ) : ℂ) * (w.2.1 x).1, (w.2.1 x).2 + ((ν⁻¹ * χ x.1 : ℝ) : ℂ) * (w.2.1 x).1) = _
        rw [hcpt x]
      · intro x
        show (if h : prepTailStart P Kg ≤ x.1 then ((1 - χ x.1 : ℝ) : ℂ) * w.2.2 ⟨x.1, h⟩ else 0) = _
        split_ifs with h
        · rw [htail ⟨x.1, h⟩]; ring
        · have hx_in : x.1 ∈ Icc x_lo x_hi := ⟨hts100 ▸ x.2, le_of_lt (lt_of_not_ge (htsKg ▸ h))⟩
          dsimp only; rw [hχ_one x.1 hx_in]; simp
    exact (closure_minimal (hsub.trans subset_closure) (GPrepDense a P H J 100).isClosed_topologicalClosure)
      (image_closure_subset_closure_image T_amb.continuous ⟨v, hv, rfl⟩)
  let T_prep : GSpace a P H J Kg →L[ℂ] GSpace a P H J 100 :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨T_amb v.1, hmaps v.1 v.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add T_amb _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul T_amb c _) }
      4 (fun v => by
        change ‖T_amb v.1‖ ≤ 4 * ‖v.1‖
        have hn : ‖T_amb‖ ≤ 4 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
        exact (T_amb.le_opNorm v.1).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  let ψ : ℝ → ℝ := fun x => -(χ x) / Real.sqrt (max ((prof K K' ν β).E x) (P ^ 2 / 3200))
  have hdenom_pos : ∀ x, 0 < Real.sqrt (max ((prof K K' ν β).E x) (P ^ 2 / 3200)) := fun x =>
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hψ_cont : Continuous ψ :=
    hχ_cont.neg.div (Real.continuous_sqrt.comp (hEc.max continuous_const)) (fun x => (hdenom_pos x).ne')
  have hψ_bd : ∀ x, |ψ x| ≤ 60 / P := fun x => by
    dsimp only [ψ]
    rw [abs_div, abs_neg, abs_of_nonneg (hχ_01 x).1, abs_of_pos (hdenom_pos x)]
    have hden_ge : P / 60 ≤ Real.sqrt (max ((prof K K' ν β).E x) (P ^ 2 / 3200)) := by
      rw [Real.le_sqrt (by positivity) (le_trans (by positivity) (le_max_right _ _))]
      refine le_trans ?_ (le_max_right _ _)
      nlinarith only [sq_nonneg P]
    calc χ x / Real.sqrt (max ((prof K K' ν β).E x) (P ^ 2 / 3200))
        ≤ 1 / (P / 60) := div_le_div₀ zero_le_one (hχ_01 x).2 (by positivity) hden_ge
      _ = 60 / P := by field_simp [hP0.ne']
  let Mψ : XSpace a →L[ℂ] XSpace a := multRealOp a ψ (60 / P) (by positivity) hψ_cont hψ_bd
  have hMψ_n : ‖Mψ‖ ≤ 60 / P := norm_multRealOp_le (by positivity) _ _
  let proj1 : X2Space a →L[ℂ] XSpace a := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let T_burn : GSpace a P H J Kg →L[ℂ] XSpace a := Mψ.comp (proj1.comp (embG K K' ν β H J Kg))
  have hTburn_n : ‖T_burn‖ ≤ 60 / P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖Mψ (embX a P H J Kg v).1‖ ≤ 60 / P * ‖v‖
    have h1 : ‖(embX a P H J Kg v).1‖ ≤ ‖v‖ :=
      ((norm_fst_le _).trans (BurnRows.norm_embX_le hP0 v)).trans
        (div_le_self (norm_nonneg v) (Real.one_le_sqrt.mpr hP1))
    exact (Mψ.le_opNorm _).trans (mul_le_mul hMψ_n h1 (norm_nonneg _) (by positivity))
  refine ⟨T_prep, T_burn, LinearMap.mkContinuous_norm_le _ (by norm_num) _, hTburn_n, fun v => ?_⟩
  have hsqE_ψ : ∀ x, Real.sqrt ((prof K K' ν β).E x) * ψ x = -(χ x) := fun x => by
    by_cases hx : x ∈ Ioo (x_lo - 1 / P) (x_hi + 1 / P)
    · have hE := hE_lo x ⟨hx.1.le, hx.2.le⟩
      dsimp only [ψ]
      rw [max_eq_left hE]
      have hsq : Real.sqrt ((prof K K' ν β).E x) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hE)).ne'
      field_simp [hsq]
    · rw [hχ_zero_out x hx]; simp [ψ, hχ_zero_out x hx]
  have h1_eq : (embG K K' ν β H J 100 (T_prep v)).1 = M1 (embG K K' ν β H J Kg v).1 := by
    change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • M1 v.1.1.1 = M1 ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1.1.1)
    rw [map_smul M1]
  have h2_eq : (embG K K' ν β H J 100 (T_prep v)).2 =
      (embG K K' ν β H J Kg v).2 + M2 (embG K K' ν β H J Kg v).1 := by
    change (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (v.1.1.2 + M2 v.1.1.1) =
      (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1.1.2 + M2 ((((Real.sqrt P)⁻¹ : ℝ) : ℂ) • v.1.1.1)
    rw [smul_add, map_smul M2]
  have hM1_ae := multRealOp_ae (a := a) zero_le_one (continuous_const.sub hχ_cont) h1mχ_b
    (embG K K' ν β H J Kg v).1
  change ((M1 (embG K K' ν β H J Kg v).1 : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] _ at hM1_ae
  have hM2_ae := multRealOp_ae (a := a) zero_le_two (continuous_const.mul hχ_cont) hνχ_b
    (embG K K' ν β H J Kg v).1
  change ((M2 (embG K K' ν β H J Kg v).1 : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] _ at hM2_ae
  have hMψ_ae := multRealOp_ae (a := a) (by positivity) hψ_cont hψ_bd
    (embG K K' ν β H J Kg v).1
  change ((Mψ (embG K K' ν β H J Kg v).1 : XSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] _ at hMψ_ae
  apply Prod.ext
  · rw [Prod.fst_add, h1_eq]
    change (embG K K' ν β H J Kg v).1 = M1 (embG K K' ν β H J Kg v).1 +
      -((prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1))
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (M1 (embG K K' ν β H J Kg v).1) (-((prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1))),
      Lp.coeFn_neg ((prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1)),
      hM1_ae, (prof K K' ν β).SE.op_ae (Mψ (embG K K' ν β H J Kg v).1), hMψ_ae] with x hadd hneg hm1 hse hmψ
    simp only [Pi.add_apply, Pi.neg_apply] at hadd hneg
    rw [hadd, hneg, hm1, hse, hmψ]
    change ((embG K K' ν β H J Kg v).1 : ℝ → ℂ) x =
      ((1 - χ x : ℝ) : ℂ) * _ + -(((Real.sqrt ((prof K K' ν β).E x) : ℝ) : ℂ) * (((ψ x : ℝ) : ℂ) * _))
    rw [← mul_assoc, ← Complex.ofReal_mul, hsqE_ψ x]
    push_cast; ring
  · rw [Prod.snd_add, h2_eq]
    change (embG K K' ν β H J Kg v).2 = (embG K K' ν β H J Kg v).2 + M2 (embG K K' ν β H J Kg v).1 +
      ((ν : ℂ)⁻¹) • (prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((embG K K' ν β H J Kg v).2 + M2 (embG K K' ν β H J Kg v).1)
        (((ν : ℂ)⁻¹) • (prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1)),
      Lp.coeFn_add (embG K K' ν β H J Kg v).2 (M2 (embG K K' ν β H J Kg v).1),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) ((prof K K' ν β).SE.op (Mψ (embG K K' ν β H J Kg v).1)),
      hM2_ae, (prof K K' ν β).SE.op_ae (Mψ (embG K K' ν β H J Kg v).1), hMψ_ae] with x ha1 ha2 hsm hm2 hse hmψ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hsm
    rw [ha1, ha2, hsm, hm2, hse, hmψ]
    change ((embG K K' ν β H J Kg v).2 : ℝ → ℂ) x =
      _ + ((ν⁻¹ * χ x : ℝ) : ℂ) * _ +
      ((ν : ℂ)⁻¹) * (((Real.sqrt ((prof K K' ν β).E x) : ℝ) : ℂ) * (((ψ x : ℝ) : ℂ) * _))
    rw [← mul_assoc ((Real.sqrt ((prof K K' ν β).E x) : ℝ) : ℂ), ← Complex.ofReal_mul, hsqE_ψ x]
    push_cast; ring

/-- Splitting of any `GSpace a P H J Kg` (`Kg ≥ 0`) into `GSpace a P H J 100` plus a burning
input in `XSpace a` of norm `≤ 60 / P`, preserving `embX`. -/
private lemma gprep_split_to_100 {ν β H J Kg : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hP100 : 100 ≤ famP K K' ν β) (_hKg0 : 0 ≤ Kg)
    (_hx_hi_le2 : xof (famP K K' ν β) innerC0 (Kg * Real.log (famP K K' ν β)) + 1 / famP K K' ν β ≤ 2)
    (hE_lo : ∀ x ∈ Icc (xof (famP K K' ν β) innerC0 (100 * Real.log (famP K K' ν β)) - 1 / famP K K' ν β)
        (xof (famP K K' ν β) innerC0 (Kg * Real.log (famP K K' ν β)) + 1 / famP K K' ν β),
      (famP K K' ν β) ^ 2 / 3200 ≤ (prof K K' ν β).E x)
    (hEc : Continuous (prof K K' ν β).E) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    ∃ (T_prep : GSpace a P H J Kg →L[ℂ] GSpace a P H J 100)
      (T_burn : GSpace a P H J Kg →L[ℂ] XSpace a),
      ‖T_prep‖ ≤ 4 ∧ ‖T_burn‖ ≤ 60 / P ∧
      ∀ v : GSpace a P H J Kg,
        embG K K' ν β H J Kg v = embG K K' ν β H J 100 (T_prep v) + burnOp K K' ν β (T_burn v) := by
  rcases le_or_gt Kg 100 with hKg_le | hKg_gt
  · exact gprep_split_le100 hP100 hKg_le
  · exact gprep_split_gt100 hν1 hP100 hKg_gt hE_lo hEc

/-- Abstract Banach-space kernel-splitting transfer: avoids unfolding concrete `GSpace`/`YSpace`
types inside `family_prepared_and_full_uniform_Kg`. -/
private lemma split_kernel_transfer
    {G₁ G₂ X Y : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {a P b b1 c c1 Kpt1 : ℝ} {Kmom1 : ℕ → ℝ}
    (ha : 0 < a) (hP0 : 0 < P) (hb_le : b ≤ b1) (hc_le : c ≤ c1)
    (T_prep : G₁ →L[ℂ] G₂) (T_burn : G₁ →L[ℂ] X)
    (hTp : ‖T_prep‖ ≤ 4) (hTb : ‖T_burn‖ ≤ 60 / P)
    (M0 : ℝ → G₁ →L[ℂ] Y) (M1 : ℝ → G₂ →L[ℂ] Y) (M2 : ℝ → X →L[ℂ] Y)
    (K0 : ℝ → G₁ →L[ℂ] Y) (K1 : ℝ → G₂ →L[ℂ] Y) (K2 : ℝ → X →L[ℂ] Y)
    (hK0_def : K0 = invFourierCont M0)
    (hK1_def : K1 = invFourierCont M1)
    (hK2_def : K2 = invFourierCont M2)
    (hsplit : ∀ η v, M0 η v = M1 η (T_prep v) + M2 η (T_burn v))
    (hK1 : IsInvFourierCont M1 K1)
    (hK2 : IsInvFourierCont M2 K2)
    (hpt1 : ∀ τ ≠ 0, |τ| * Real.exp (b1 * a * |τ|) * ‖K1 τ‖ ≤ Kpt1 / P)
    (hpt2 : ∀ τ ≠ 0, |τ| * Real.exp (b1 * a * |τ|) * ‖K2 τ‖ ≤ Kpt1)
    (hmom1 : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖K1 τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖K1 τ‖ ≤ Kmom1 q / (P * a ^ q))
    (hmom2 : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖K2 τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖K2 τ‖ ≤ Kmom1 q / a ^ q) :
    IsInvFourierCont M0 K0 ∧
    (∀ τ ≠ 0, |τ| * Real.exp (b * a * |τ|) * ‖K0 τ‖ ≤ 64 * Kpt1 / P) ∧
    (∀ q : ℕ,
      Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * ‖K0 τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * ‖K0 τ‖ ≤ 64 * Kmom1 q / (P * a ^ q)) := by
  subst hK0_def hK1_def hK2_def
  let Rp : (G₂ →L[ℂ] Y) →L[ℂ] (G₁ →L[ℂ] Y) :=
    (ContinuousLinearMap.compL ℂ G₁ G₂ Y).flip T_prep
  let Rb : (X →L[ℂ] Y) →L[ℂ] (G₁ →L[ℂ] Y) :=
    (ContinuousLinearMap.compL ℂ G₁ X Y).flip T_burn
  have hM0_fun : M0 = fun η => Rp (M1 η) + Rb (M2 η) := by
    funext η; ext v; exact hsplit η v
  obtain ⟨hc1, he1⟩ := invFourierCont_comp_clm Rp ⟨_, hK1⟩
  obtain ⟨hc2, he2⟩ := invFourierCont_comp_clm Rb ⟨_, hK2⟩
  obtain ⟨hadd, hadd_eq⟩ := invFourierCont_add ⟨_, hc1⟩ ⟨_, hc2⟩
  rw [he1, he2] at hadd hadd_eq
  have hK0 : IsInvFourierCont M0 (invFourierCont M0) := by
    rw [hM0_fun]; exact hadd_eq ▸ hadd
  have hK0_eq : ∀ τ, invFourierCont M0 τ = Rp (invFourierCont M1 τ) + Rb (invFourierCont M2 τ) := by
    intro τ; rw [hM0_fun]; exact congrFun hadd_eq τ
  have hnorm_split : ∀ (A1 : G₂ →L[ℂ] Y) (A2 : X →L[ℂ] Y),
      ‖Rp A1 + Rb A2‖ ≤ 4 * ‖A1‖ + (60 / P) * ‖A2‖ := fun A1 A2 => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le A1 T_prep).trans
        ((mul_le_mul_of_nonneg_left hTp (norm_nonneg A1)).trans_eq (mul_comm _ _))
    · exact (ContinuousLinearMap.opNorm_comp_le A2 T_burn).trans
        ((mul_le_mul_of_nonneg_left hTb (norm_nonneg A2)).trans_eq (mul_comm _ _))
  refine ⟨hK0, ?_, ?_⟩
  · intro τ hτ
    have hexp_le : Real.exp (b * a * |τ|) ≤ Real.exp (b1 * a * |τ|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le ha.le) (abs_nonneg τ))
    rw [hK0_eq τ]
    calc |τ| * Real.exp (b * a * |τ|) * ‖Rp (invFourierCont M1 τ) + Rb (invFourierCont M2 τ)‖
        ≤ |τ| * Real.exp (b1 * a * |τ|) * (4 * ‖invFourierCont M1 τ‖ + (60 / P) * ‖invFourierCont M2 τ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg τ)) (hnorm_split _ _) (norm_nonneg _) (by positivity)
      _ = 4 * (|τ| * Real.exp (b1 * a * |τ|) * ‖invFourierCont M1 τ‖) +
          (60 / P) * (|τ| * Real.exp (b1 * a * |τ|) * ‖invFourierCont M2 τ‖) := by ring
      _ ≤ 4 * (Kpt1 / P) + (60 / P) * Kpt1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpt1 τ hτ) (by norm_num))
            (mul_le_mul_of_nonneg_left (hpt2 τ hτ) (by positivity))
      _ = 64 * Kpt1 / P := by ring
  · intro q
    have hexp_le : ∀ τ : ℝ, Real.exp (c * a * |τ|) ≤ Real.exp (c1 * a * |τ|) := fun τ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le ha.le) (abs_nonneg τ))
    have hi1 := (hmom1 q).1
    have hi2 := (hmom2 q).1
    have hdom : Integrable (fun τ => |τ| ^ q * Real.exp (c1 * a * |τ|) *
        (4 * ‖invFourierCont M1 τ‖ + (60 / P) * ‖invFourierCont M2 τ‖)) := by
      have heq : (fun τ => |τ| ^ q * Real.exp (c1 * a * |τ|) *
          (4 * ‖invFourierCont M1 τ‖ + (60 / P) * ‖invFourierCont M2 τ‖)) =
          fun τ => 4 * (|τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M1 τ‖) +
            (60 / P) * (|τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M2 τ‖) := by funext τ; ring
      rw [heq]; exact (hi1.const_mul 4).add (hi2.const_mul (60 / P))
    have hint : Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * ‖invFourierCont M0 τ‖) :=
      hdom.mono' (((continuous_abs.pow q).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.mul
        hK0.1.norm.aestronglyMeasurable) (Eventually.of_forall fun τ => by
        rw [Real.norm_of_nonneg (by positivity), hK0_eq τ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le τ) (by positivity))
          (hnorm_split _ _) (norm_nonneg _) (by positivity))
    refine ⟨hint, ?_⟩
    calc ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * ‖invFourierCont M0 τ‖
        ≤ ∫ τ, (4 * (|τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M1 τ‖) +
            (60 / P) * (|τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M2 τ‖)) := by
          refine integral_mono hint ((hi1.const_mul 4).add (hi2.const_mul (60 / P))) fun τ => ?_
          rw [hK0_eq τ]
          calc |τ| ^ q * Real.exp (c * a * |τ|) * ‖Rp (invFourierCont M1 τ) + Rb (invFourierCont M2 τ)‖
              ≤ |τ| ^ q * Real.exp (c1 * a * |τ|) * (4 * ‖invFourierCont M1 τ‖ + (60 / P) * ‖invFourierCont M2 τ‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le τ) (by positivity)) (hnorm_split _ _) (norm_nonneg _) (by positivity)
            _ = _ := by ring
      _ = 4 * (∫ τ, |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M1 τ‖) +
          (60 / P) * (∫ τ, |τ| ^ q * Real.exp (c1 * a * |τ|) * ‖invFourierCont M2 τ‖) := by
          rw [integral_add (hi1.const_mul 4) (hi2.const_mul (60 / P)), integral_const_mul, integral_const_mul]
      _ ≤ 4 * (Kmom1 q / (P * a ^ q)) + (60 / P) * (Kmom1 q / a ^ q) :=
          add_le_add (mul_le_mul_of_nonneg_left (hmom1 q).2 (by norm_num))
            (mul_le_mul_of_nonneg_left (hmom2 q).2 (by positivity))
      _ = 64 * Kmom1 q / (P * a ^ q) := by ring

private lemma Kprep_eq_invF (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) :
    Kprep K K' ν β M H J Kg ω =
      invFourierCont (fun η => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I)) := rfl

private lemma Kburn_eq_invF (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    Kburn K K' ν β M ω =
      invFourierCont (fun η => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I)) := rfl

private lemma KprepFull_eq_invF (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    KprepFull K K' ν β M H J Kg ω ϖ =
      invFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I)) := rfl

private lemma KburnFull_eq_invF (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    KburnFull K K' ν β M ω ϖ =
      invFourierCont (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I)) := rfl

private lemma Mprep_split_apply (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ)
    {T_prep : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] GSpace (famA K K' ν β) (famP K K' ν β) H J 100}
    {T_burn : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] XSpace (famA K K' ν β)}
    (hsplit : ∀ v, embG K K' ν β H J Kg v = embG K K' ν β H J 100 (T_prep v) + burnOp K K' ν β (T_burn v))
    (v : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg) :
    Mprep K K' ν β M H J Kg ω ϖ z v =
      Mprep K K' ν β M H J 100 ω ϖ z (T_prep v) + Mburn K K' ν β M ω ϖ z (T_burn v) := by
  simp only [Mprep, Mburn, ContinuousLinearMap.comp_apply, hsplit v, map_add]

private lemma MprepArt_split_apply (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ)
    {T_prep : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] GSpace (famA K K' ν β) (famP K K' ν β) H J 100}
    {T_burn : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] XSpace (famA K K' ν β)}
    (hsplit : ∀ v, embG K K' ν β H J Kg v = embG K K' ν β H J 100 (T_prep v) + burnOp K K' ν β (T_burn v))
    (v : GSpace (famA K K' ν β) (famP K K' ν β) H J Kg) :
    MprepArt K K' ν β M H J Kg ω ϖ z v =
      MprepArt K K' ν β M H J 100 ω ϖ z (T_prep v) + MburnArt K K' ν β M ω ϖ z (T_burn v) := by
  simp only [MprepArt, MburnArt, ContinuousLinearMap.comp_apply, hsplit v, map_add]

/-- Standalone hot-zone lower bound on `(prof K K' ν β).E` for `gprep_split_to_100`, kept
separate so `family_prepared_and_full_uniform_Kg` does not carry the 42-binder
`canon_centralenv_bundle` telescope into `split_kernel_transfer`. -/
private lemma family_E_lower_for_split (hF : ColdFamily K K') {ν H Kg : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hH6 : 6 ≤ H) (hKg0 : 0 ≤ Kg) :
    ∃ β_e : ℝ, ∀ β ≥ β_e,
      100 ≤ famP K K' ν β ∧
      xof (famP K K' ν β) innerC0 (Kg * Real.log (famP K K' ν β)) + 1 / famP K K' ν β ≤ 2 ∧
      Continuous (prof K K' ν β).E ∧
      ∀ x ∈ Icc (xof (famP K K' ν β) innerC0 (100 * Real.log (famP K K' ν β)) - 1 / famP K K' ν β)
          (xof (famP K K' ν β) innerC0 (Kg * Real.log (famP K K' ν β)) + 1 / famP K K' ν β),
        (famP K K' ν β) ^ 2 / 3200 ≤ (prof K K' ν β).E x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_bun, hbun⟩ :=
    Canon.canon_centralenv_bundle hF (N₀ := pocketN0) (K_strip := 0) (H := H)
      hν1 hν2 le_rfl le_rfl hH6
  obtain ⟨β_cut, hcut_big⟩ := family_a_mu_large hF (384 * Kg + 200) (μ₀ := 1) one_pos
  refine ⟨max β_bun β_cut, fun β hβ => ?_⟩
  obtain ⟨_, Ps_dir, E⟩ := hbun β ((le_max_left _ _).trans hβ)
  have ha_big : 384 * Kg + 200 ≤ famA K K' ν β :=
    (hcut_big β ((le_max_right _ _).trans hβ) ν ⟨hν1, hν2.le⟩).1
  set a := famA K K' ν β
  set P := famP K K' ν β
  have ha1 : 1 ≤ a := by linarith only [ha_big, hKg0]
  have hP0 : 0 < P := E.hPb0
  have hP100 : 100 ≤ P := by
    have h1 := (Pstar_bounds ha1).1
    have h2 : Real.exp (a / 2) ≤ P :=
      (mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr ha1) (Real.exp_pos _).le).trans_eq (by ring)
        |>.trans' (by linarith only [Real.exp_pos (a / 2)]) |>.trans h1
    have h3 : (100 : ℝ) ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h275 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
      have h100 : (100 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
      linarith only [h100, h275]
    exact h3.trans ((Real.exp_le_exp.mpr (by linarith only [ha_big, hKg0])).trans h2)
  have hlogP4 : 4 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 4).trans (by linarith only [hP100])
  have hx_hi_le2 : xof P innerC0 (Kg * Real.log P) + 1 / P ≤ 2 := by
    have hlogP_le : Real.log P ≤ a := log_Pstar_le (by linarith only [ha_big, hKg0])
    have hP4 : a ^ 4 / 384 ≤ P := Pstar_ge_pow4 ha1
    have hKg_step : Kg * Real.log P / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]
      have h1 : Kg * Real.log P ≤ Kg * a := mul_le_mul_of_nonneg_left hlogP_le hKg0
      have h2 : 768 * Kg ≤ a ^ 3 := by
        have ha200 : 200 ≤ a := by linarith only [ha_big, hKg0]
        have ha3_eq : a ^ 3 = a * a * a := by ring
        have h2a : 2 * a ≤ a * a * a := by nlinarith only [ha200]
        have h2b : 384 * Kg ≤ a := by linarith only [ha_big]
        linarith only [h2a, h2b, ha3_eq]
      have h3 : Kg * a ≤ a ^ 4 / 768 := by nlinarith only [h2, ha_big, hKg0]
      linarith only [h1, h3, hP4]
    have hc0 := innerC0_bounds
    have hrest : (-innerC0 + 1) / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith only [hc0.1, hP100]
    unfold xof
    have heq : 1 + (Kg * Real.log P - innerC0) / P + 1 / P = 1 + Kg * Real.log P / P + (-innerC0 + 1) / P := by ring
    linarith only [heq, hKg_step, hrest]
  have hE_eq : (prof K K' ν β).E = (Canon.prof K K' ν β).E := by
    have h1 := (prof_spec ⟨Canon.prof K K' ν β, E.hPr_canon.1, E.hPr_canon.2.1,
      fun x => congrFun E.hPr_canon.2.2 x⟩).1
    rw [h1, E.hPr_canon.1]
  refine ⟨hP100, hx_hi_le2, by rw [hE_eq]; exact E.hPEc, fun x hx => ?_⟩
  rw [hE_eq]
  have hP_le_2Ps : P ≤ 2 * Canon.Ps K K' ν β := E.hPb_le_2Ps
  have hPs_ge : P / 2 ≤ Ps_dir := by linarith only [hP_le_2Ps, E.hPs_le_dir]
  have hc0 := innerC0_bounds
  have hx_sub : (90 * Real.log P) / P ≤ x - 1 := by
    have h1 : xof P innerC0 (100 * Real.log P) - 1 / P ≤ x := hx.1
    unfold xof at h1
    have h2 : 90 * Real.log P ≤ 100 * Real.log P - innerC0 - 1 := by linarith only [hc0.2, hlogP4]
    have h3 : 90 * Real.log P / P ≤ (100 * Real.log P - innerC0 - 1) / P := div_le_div_of_nonneg_right h2 hP0.le
    have heq : (100 * Real.log P - innerC0) / P - 1 / P = (100 * Real.log P - innerC0 - 1) / P := by ring
    linarith only [h1, h3, heq]
  have h20 : 20 ≤ innerC0 + Ps_dir * (x - 1) := by
    have h1 : Ps_dir * (x - 1) ≥ (P / 2) * (90 * Real.log P / P) :=
      mul_le_mul hPs_ge hx_sub (by positivity) (by linarith only [hPs_ge, hP0])
    have h2 : (P / 2) * (90 * Real.log P / P) = 45 * Real.log P := by field_simp [hP0.ne']; ring
    linarith only [h1, h2, hc0.1, hlogP4]
  have hx2 : x ≤ 2 := hx.2.trans hx_hi_le2
  have hx0 : 0 ≤ x := by
    have hpos : 0 < 90 * Real.log P / P := by positivity
    linarith only [hx_sub, hpos]
  have h3i := E.hDir.hH3i x h20 hx2
  have hf0 := (E.hDir.henv x hx0).1
  have hE0 := (E.hDir.hE x hx0).1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps_dir := by linarith only [hPs_ge, hP0]
  have h1mf : 1 - asmF K K' β ν (mZero K K' β ν) x ≤ 1 := by linarith only [hf0]
  have hE_ge1 : (1 / 400 : ℝ) ≤ (Canon.prof K K' ν β).E x / (ν * Ps_dir ^ 2) :=
    h3i.trans (mul_le_of_le_one_right (div_nonneg hE0 (by positivity)) h1mf)
  have hE_ge2 : (1 / 400 : ℝ) * (ν * Ps_dir ^ 2) ≤ (Canon.prof K K' ν β).E x :=
    (le_div_iff₀ (by positivity)).mp hE_ge1
  have hPsq : P ^ 2 / 4 ≤ Ps_dir ^ 2 := by nlinarith only [hPs_ge, hP0]
  nlinarith only [hE_ge2, hPsq, hν1]

set_option maxHeartbeats 1200000 in
/-- **`Kg`-uniform prepared and full-artificial kernel bounds** under a SINGLE `Kg`-independent
diffusivity threshold `ε₀ > 0`: for every fixed `ν` with `1 < ν⁻¹ < 1 + ε₀` and EVERY `Kg ≥ 0`,
both the reduced frozen prepared kernel `Actual.Kprep` (rate `P_b`) and the full artificial
prepared kernel `Actual.KprepFull` (every admissible rate `ϖ ∈ [c₁ P, c₂ P]` with `2 a ≤ ϖ`)
satisfy `IsInvFourierCont`, pointwise `|τ| e^{b a |τ|} ‖K τ‖ ≤ C_pt (a + 1)^D / P`, and all
weighted moments `∫ |τ|^q e^{c a |τ|} ‖K τ‖ ≤ C_mom q (a + 1)^D / (P a^q)`. -/
theorem family_prepared_and_full_uniform_Kg (hF : ColdFamily K K')
    {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∀ {Kg : ℝ}, 0 ≤ Kg →
          ∃ b c C_pt : ℝ, ∃ C_mom : ℕ → ℝ, ∃ D : ℕ, ∃ β₀ : ℝ,
            0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧ 0 < β₀ ∧
            ∀ β ≥ β₀,
              ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
                let a := famA K K' ν β
                let P := famP K K' ν β
                2 * a ≤ P ∧
                IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
                  (Kprep K K' ν β M H J Kg ω) ∧
                (∀ τ : ℝ, τ ≠ 0 →
                  |τ| * Real.exp (b * a * |τ|) * ‖Kprep K K' ν β M H J Kg ω τ‖ ≤
                    C_pt * (a + 1) ^ D / P) ∧
                (∀ q : ℕ,
                  Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) *
                    ‖Kprep K K' ν β M H J Kg ω τ‖) ∧
                  ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) *
                    ‖Kprep K K' ν β M H J Kg ω τ‖ ≤
                    C_mom q * (a + 1) ^ D / (P * a ^ q)) ∧
                ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  IsInvFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                    (KprepFull K K' ν β M H J Kg ω ϖ) ∧
                  (∀ τ : ℝ, τ ≠ 0 →
                    |τ| * Real.exp (b * a * |τ|) * ‖KprepFull K K' ν β M H J Kg ω ϖ τ‖ ≤
                      C_pt * (a + 1) ^ D / P) ∧
                  (∀ q : ℕ,
                    Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) *
                      ‖KprepFull K K' ν β M H J Kg ω ϖ τ‖) ∧
                    ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) *
                      ‖KprepFull K K' ν β M H J Kg ω ϖ τ‖ ≤
                      C_mom q * (a + 1) ^ D / (P * a ^ q)) := by
  obtain ⟨ε_fk, hε_fk, hfk_100⟩ :=
    family_filtered_and_central_bounds hF (Kg := 100) hM0 hH6 hJ0 (by norm_num) hω hωs hd₀
  obtain ⟨ε_full, hε_full, hfull_100⟩ :=
    artificialv4_fullkernel_actual hF (Kg := 100) hM0 hH6 hJ0 (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨min ε_fk ε_full, lt_min hε_fk hε_full, fun {ν} hL1 hL2 => ?_⟩
  have hL2_fk : ν⁻¹ < 1 + ε_fk := hL2.trans_le (by linarith only [min_le_left ε_fk ε_full])
  have hL2_full : ν⁻¹ < 1 + ε_full := hL2.trans_le (by linarith only [min_le_right ε_fk ε_full])
  obtain ⟨hν1, hν2, b1, c1, KN1, DN1, β_fk, hc10, hcb1, hb1_1024, hKN1, hfk_fam⟩ := hfk_100 hL1 hL2_fk
  obtain ⟨_, _, b2, c2, Cpt2, Cmom2, DN2, β_full, hc20, hcb2, hb2_1024, hCpt2, hCmom2, hfull_fam⟩ :=
    hfull_100 hL1 hL2_full
  refine ⟨hν1, hν2, fun {Kg} hKg0 => ?_⟩
  obtain ⟨β_e, hE_fam⟩ := family_E_lower_for_split hF hν1 hν2 hH6 hKg0
  let b : ℝ := min b1 b2
  let c : ℝ := min (min c1 c2) (b / 2)
  have hb0 : 0 < b := lt_min (hc10.trans hcb1) (hc20.trans hcb2)
  have hc0 : 0 < c := lt_min (lt_min hc10 hc20) (by linarith only [hb0])
  have hcb : c < b := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hb0])
  have hb1024 : b < 1 / 1024 := lt_of_le_of_lt (min_le_left _ _) hb1_1024
  have hbc1 : 0 < b1 - c1 := by linarith only [hcb1]
  let C_pt : ℝ := 64 * max KN1 Cpt2
  let C_mom : ℕ → ℝ := fun q => 64 * max (KN1 * (q.factorial : ℝ) / (b1 - c1) ^ q) (Cmom2 q)
  let D : ℕ := max DN1 DN2
  let β₀ : ℝ := max (max β_fk β_full) (max β_e 1)
  have hCpt0 : 0 < C_pt := by dsimp only [C_pt]; have : 0 < max KN1 Cpt2 := lt_of_lt_of_le hCpt2 (le_max_right _ _); positivity
  have hCmom0 : ∀ q, 0 < C_mom q := fun q => by
    dsimp only [C_mom]; have : 0 < max (KN1 * (q.factorial : ℝ) / (b1 - c1) ^ q) (Cmom2 q) :=
      lt_of_lt_of_le (hCmom2 q) (le_max_right _ _); positivity
  refine ⟨b, c, C_pt, C_mom, D, β₀, hc0, hcb, hb1024, hCpt0, hCmom0,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, _, _, _, _, _, _, hKp100, hKb, _, hpt1, hmom1⟩ :=
    hfk_fam β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨_, _, _, _, _, _, hfull_rates⟩ :=
    hfull_fam β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨hP100, hx_hi_le2, hEc, hE_lo⟩ :=
    hE_fam β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  let a := famA K K' ν β
  let P := famP K K' ν β
  have ha1_pos : 1 ≤ a + 1 := by linarith only [ha1]
  obtain ⟨T_prep, T_burn, hTp_n, hTb_n, hsplit⟩ :=
    gprep_split_to_100 (H := H) (J := J) hν1 hP100 hKg0 hx_hi_le2 hE_lo hEc
  have hpow1 : (a + 1) ^ DN1 ≤ (a + 1) ^ D := pow_le_pow_right₀ ha1_pos (le_max_left _ _)
  have hpow2 : (a + 1) ^ DN2 ≤ (a + 1) ^ D := pow_le_pow_right₀ ha1_pos (le_max_right _ _)
  obtain ⟨hKp_ifc, hKp_pt, hKp_mom⟩ := split_kernel_transfer
    (G₁ := GSpace (famA K K' ν β) (famP K K' ν β) H J Kg)
    (G₂ := GSpace (famA K K' ν β) (famP K K' ν β) H J 100)
    (X := XSpace (famA K K' ν β))
    (Y := YSpace (famA K K' ν β) (famP K K' ν β) M)
    (b := b) (b1 := b1) (c := c) (c1 := c1)
    (Kpt1 := KN1 * (a + 1) ^ DN1)
    (Kmom1 := fun q => KN1 * (a + 1) ^ DN1 * (q.factorial : ℝ) / (b1 - c1) ^ q)
    ha hP0 (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
    T_prep T_burn hTp_n hTb_n
    (fun η => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I))
    (fun η => Mprep K K' ν β M H J 100 ω (famP K K' ν β) ((η : ℂ) * I))
    (fun η => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I))
    (Kprep K K' ν β M H J Kg ω)
    (Kprep K K' ν β M H J 100 ω)
    (Kburn K K' ν β M ω)
    (Kprep_eq_invF K K' ν β M H J Kg ω)
    (Kprep_eq_invF K K' ν β M H J 100 ω)
    (Kburn_eq_invF K K' ν β M ω)
    (fun η v => Mprep_split_apply K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I) hsplit v)
    hKp100 hKb
    (fun τ hτ => (hpt1 τ hτ).1) (fun τ hτ => (hpt1 τ hτ).2.1)
    (fun q => ⟨(hmom1 q).1, (hmom1 q).2.1⟩) (fun q => ⟨(hmom1 q).2.2.1, (hmom1 q).2.2.2.1⟩)
  refine ⟨ha, hP0, h2aP, hKp_ifc, ?_, ?_, ?_⟩
  · intro τ hτ
    refine (hKp_pt τ hτ).trans (div_le_div_of_nonneg_right ?_ hP0.le)
    calc 64 * (KN1 * (a + 1) ^ DN1) = (64 * KN1) * (a + 1) ^ DN1 := by ring
      _ ≤ C_pt * (a + 1) ^ D :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hpow1 (by positivity) hCpt0.le
  · intro q
    refine ⟨(hKp_mom q).1, (hKp_mom q).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    calc 64 * (KN1 * (a + 1) ^ DN1 * (q.factorial : ℝ) / (b1 - c1) ^ q)
        = (64 * (KN1 * (q.factorial : ℝ) / (b1 - c1) ^ q)) * (a + 1) ^ DN1 := by ring
      _ ≤ C_mom q * (a + 1) ^ D :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hpow1 (by positivity) (hCmom0 q).le
  · intro ϖ hϖa hϖ1 hϖ2
    obtain ⟨hKpf100, hKbf, hpt2, hmom2⟩ := hfull_rates ϖ hϖa hϖ1 hϖ2
    obtain ⟨hKpf_ifc, hKpf_pt, hKpf_mom⟩ := split_kernel_transfer
      (G₁ := GSpace (famA K K' ν β) (famP K K' ν β) H J Kg)
      (G₂ := GSpace (famA K K' ν β) (famP K K' ν β) H J 100)
      (X := XSpace (famA K K' ν β))
      (Y := YSpace (famA K K' ν β) (famP K K' ν β) M)
      (b := b) (b1 := b2) (c := c) (c1 := c2)
      (Kpt1 := Cpt2 * (a + 1) ^ DN2)
      (Kmom1 := fun q => Cmom2 q * (a + 1) ^ DN2)
      ha hP0 (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
      T_prep T_burn hTp_n hTb_n
      (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (fun η => MprepArt K K' ν β M H J 100 ω ϖ ((η : ℂ) * I))
      (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KprepFull K K' ν β M H J Kg ω ϖ)
      (KprepFull K K' ν β M H J 100 ω ϖ)
      (KburnFull K K' ν β M ω ϖ)
      (KprepFull_eq_invF K K' ν β M H J Kg ω ϖ)
      (KprepFull_eq_invF K K' ν β M H J 100 ω ϖ)
      (KburnFull_eq_invF K K' ν β M ω ϖ)
      (fun η v => MprepArt_split_apply K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) hsplit v)
      hKpf100 hKbf
      (fun τ hτ => (hpt2 τ hτ).1) (fun τ hτ => (hpt2 τ hτ).2)
      (fun q => ⟨(hmom2 q).1, (hmom2 q).2.1⟩) (fun q => ⟨(hmom2 q).2.2.1, (hmom2 q).2.2.2⟩)
    refine ⟨hKpf_ifc, ?_, ?_⟩
    · intro τ hτ
      refine (hKpf_pt τ hτ).trans (div_le_div_of_nonneg_right ?_ hP0.le)
      calc 64 * (Cpt2 * (a + 1) ^ DN2) = (64 * Cpt2) * (a + 1) ^ DN2 := by ring
        _ ≤ C_pt * (a + 1) ^ D :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hpow2 (by positivity) hCpt0.le
    · intro q
      refine ⟨(hKpf_mom q).1, (hKpf_mom q).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
      calc 64 * (Cmom2 q * (a + 1) ^ DN2) = (64 * Cmom2 q) * (a + 1) ^ DN2 := by ring
        _ ≤ C_mom q * (a + 1) ^ D :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hpow2 (by positivity) (hCmom0 q).le

end UniformKgKernels

/-! ### Section 4: Headline Theorems `mixedsourcev4:theorem`, `:unnormalized`, `:Mkernel` -/

section Headlines

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: combine geometric and modal own-profile envelopes under a single common `(Kin, K₀, m₀, β₁)`. -/
lemma all_own_envelopes_family (hF : ColdFamily K K') {ν N₀ H J K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hKstrip : 0 ≤ K_strip) :
    ∃ (Kin K₀ m₀ β₁ : ℝ), 0 < Kin ∧ 0 ≤ K₀ ∧ 0 ≤ m₀ ∧ 0 < β₁ ∧
      ∀ β₀ ≥ β₁,
        let a := famA K K' ν β₀
        let P := famP K K' ν β₀
        ContinuousOn (srcDFa_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDFa_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDG_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDG_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcFaDot_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcFaDot_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDMS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDMA_v K K' ν N₀ β₀) (Ici 0) ∧
        ContinuousOn (srcDWS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDWS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDWA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDWA_v K K' ν N₀ β₀) (Ici 0) ∧
        ContinuousOn (srcMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcMS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcMA_v K K' ν N₀ β₀) (Ici 0) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDFa_u K K' ν β₀ x / P ^ 2) (fun x => srcDFa_v K K' ν β₀ x / P ^ 2) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDG_u K K' ν β₀ x / P ^ 2) (fun x => srcDG_v K K' ν β₀ x / P ^ 2) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcFaDot_u K K' ν β₀ x / P ^ 2) (fun x => srcFaDot_v K K' ν β₀ x / P ^ 2) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDMS_u K K' ν β₀ x / P) (fun x => srcDMS_v K K' ν β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDMA_u K K' ν N₀ β₀ x / P) (fun x => srcDMA_v K K' ν N₀ β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDWS_u K K' ν β₀ x / P) (fun x => srcDWS_v K K' ν β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDWA_u K K' ν N₀ β₀ x / P) (fun x => srcDWA_v K K' ν N₀ β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K₀ m₀
          (fun x => srcMS_u K K' ν β₀ x / √P) (fun x => srcMS_v K K' ν β₀ x / √P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K₀ m₀
          (fun x => srcMA_u K K' ν N₀ β₀ x / √P) (fun x => srcMA_v K K' ν N₀ β₀ x / √P) ∧
        (∀ x ≥ 0, |etaCoord innerC0 P x| ≤ K_strip * Real.log P →
          |srcMS_u K K' ν β₀ x| + |srcMS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcMA_u K K' ν N₀ β₀ x| + |srcMA_v K K' ν N₀ β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcPhiS_u K K' ν β₀ x| + |srcPhiS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcPhiA_u K K' ν β₀ x| + |srcPhiA_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcWS_u K K' ν β₀ x| + |srcWS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcWA_u K K' ν N₀ β₀ x| + |srcWA_v K K' ν N₀ β₀ x| ≤ K₀ * (1 + a) ^ m₀) := by
  let Kin1 : ℝ := 20 * (H + 3) + 6
  have hKin1 : 0 < Kin1 := by dsimp only [Kin1]; linarith only [hH]
  obtain ⟨K01, m01, β1, hK01, hm01, hβ1, hG⟩ := geom_own_envelopes_family hF hH hJ
  obtain ⟨Kin2, K02, m02, β2, hKin2, hK02, hm02, hβ2, hM⟩ := modal_own_envelopes_family hF hν1 hν2 hN₀ hH hJ hKstrip
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF 10 (μ₀ := 1) one_pos
  let Kin := max Kin1 Kin2
  let K₀ := max K01 K02
  let m₀ := max m01 m02
  let β₁ := max (max β1 β2) (max β_lg 1)
  have hKin : 0 < Kin := lt_of_lt_of_le hKin1 (le_max_left _ _)
  have hK₀ : 0 ≤ K₀ := le_trans hK01 (le_max_left _ _)
  have hm₀ : 0 ≤ m₀ := le_trans hm01 (le_max_left _ _)
  refine ⟨Kin, K₀, m₀, β₁, hKin, hK₀, hm₀, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), fun β₀ hβ₀ => ?_⟩
  have h1 := hG β₀ ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)) ν ⟨hν1, hν2.le⟩
  have h2 := hM β₀ ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))
  have ha10 : 10 ≤ famA K K' ν β₀ := (hlg β₀ ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)) ν ⟨hν1, hν2.le⟩).1
  have hP1 : 1 ≤ famP K K' ν β₀ := (Pstar_bounds (by linarith only [ha10])).1.trans' (by
    have h1' : (1 : ℝ) ≤ √(famA K K' ν β₀) := Real.one_le_sqrt.mpr (by linarith only [ha10])
    have h2' : (1 : ℝ) ≤ Real.exp (famA K K' ν β₀ / 2) := Real.one_le_exp (by linarith only [ha10])
    nlinarith only [h1', h2'])
  have hP0 : 0 < famP K K' ν β₀ := by linarith only [hP1]
  have hmono : ∀ {Kin' K₀' m₀' α q₀ : ℝ} {gu gv : ℝ → ℝ},
      Kin' ≤ Kin → 0 ≤ K₀' → K₀' ≤ K₀ → m₀' ≤ m₀ →
      OwnSourceEnvelope (famA K K' ν β₀) (famP K K' ν β₀) innerC0 H J Kin' α q₀ K₀' m₀' gu gv →
      OwnSourceEnvelope (famA K K' ν β₀) (famP K K' ν β₀) innerC0 H J Kin α q₀ K₀ m₀ gu gv := by
    intro Kin' K₀' m₀' α q₀ gu gv hKi hK' hKle hmle he
    have hup : K₀' * (1 + famA K K' ν β₀) ^ m₀' ≤ K₀ * (1 + famA K K' ν β₀) ^ m₀ :=
      mul_le_mul hKle (Real.rpow_le_rpow_of_exponent_le (by linarith only [ha10]) hmle)
        (Real.rpow_nonneg (by linarith only [ha10]) _) (hK'.trans hKle)
    have hcut_le : cutX innerC0 (famP K K' ν β₀) Kin' ≤ cutX innerC0 (famP K K' ν β₀) Kin := by
      unfold cutX
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hKi (Real.log_nonneg hP1)) innerC0) hP0.le)
    exact ⟨he.hu, he.hv, he.hInt,
      he.hL2.trans (mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg hP0.le _)),
      fun x hx => (he.hcpt x hx).trans hup,
      fun x hx0 hxc => (he.hhot x hx0 (hcut_le.trans hxc)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg hP0.le _)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      fun x hx0 => (he.henv x hx0).trans (mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg (by linarith only [hx0]) _))⟩
  have hup2 : K02 * (1 + famA K K' ν β₀) ^ m02 ≤ K₀ * (1 + famA K K' ν β₀) ^ m₀ :=
    mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (by linarith only [ha10]) (le_max_right _ _))
      (Real.rpow_nonneg (by linarith only [ha10]) _) hK₀
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_left _ _) hK01 (le_max_left _ _) (le_max_left _ _) h1.2.2.2.2.2.2.1,
    hmono (le_max_left _ _) hK01 (le_max_left _ _) (le_max_left _ _) h1.2.2.2.2.2.2.2.1,
    hmono (le_max_left _ _) hK01 (le_max_left _ _) (le_max_left _ _) h1.2.2.2.2.2.2.2.2,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmono (le_max_right _ _) hK02 (le_max_right _ _) (le_max_right _ _) h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x hx0 hη =>
      let hs := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx0 hη
      ⟨hs.1.trans hup2, hs.2.1.trans hup2, hs.2.2.1.trans hup2, hs.2.2.2.1.trans hup2,
        hs.2.2.2.2.1.trans hup2, hs.2.2.2.2.2.trans hup2⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem `mixedsourcev4:theorem` (unconditional constructed-family headline theorem,
paper lines 19712–19851)**. Existential binders: constants (`Kin`, `C`, `m`, `β₁`) ONLY. -/
theorem mixedsourcev4_theorem_actual (hF : ColdFamily K K')
    {ν N₀ H J R q A : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hR : 1 ≤ R) (hq : 0 ≤ q) (hA : 0 ≤ A) :
    ∃ Kin : ℝ, 0 < Kin ∧
      ∀ {Kout : ℝ}, 4 * R * (Kin + |innerC0| + 1) ≤ Kout →
        ∃ C m β₁ : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ 0 < β₁ ∧
          ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
            let βs := Real.exp s
            let βt := Real.exp t
            let as := famA K K' ν βs
            let at' := famA K K' ν βt
            let Ps := famP K K' ν βs
            let Pt := famP K K' ν βt
            |as - at'| ≤ 1 → Ps / Pt ≤ R → Pt / Ps ≤ R →
            let Norm1Bound (gu gv : ℝ → ℝ) : Prop :=
              PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m) gu gv ∧
              ‖gPrepOfReal as Ps H J Kout gu gv‖ ≤ C * (1 + as) ^ m ∧
              IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m / Ps ∧
              √(∫ x in Ioi (transferRadius 0 A),
                  (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m * Ps ^ (-A)
            let NormMBound (gu gv : ℝ → ℝ) : Prop :=
              PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m) gu gv ∧
              ‖gPrepOfReal as Ps H J Kout gu gv‖ ≤ C * (1 + as) ^ m ∧
              IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m / √Ps ∧
              √(∫ x in Ioi (transferRadius 0 A),
                  (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m * Ps ^ (-A)
            Norm1Bound (fun x => srcDMS_u K K' ν βt x / Pt) (fun x => srcDMS_v K K' ν βt x / Pt) ∧
            Norm1Bound (fun x => srcDMA_u K K' ν N₀ βt x / Pt) (fun x => srcDMA_v K K' ν N₀ βt x / Pt) ∧
            Norm1Bound (fun x => srcDWS_u K K' ν βt x / Pt) (fun x => srcDWS_v K K' ν βt x / Pt) ∧
            Norm1Bound (fun x => srcDWA_u K K' ν N₀ βt x / Pt) (fun x => srcDWA_v K K' ν N₀ βt x / Pt) ∧
            Norm1Bound (fun x => srcDFa_u K K' ν βt x / Pt ^ 2) (fun x => srcDFa_v K K' ν βt x / Pt ^ 2) ∧
            Norm1Bound (fun x => srcDG_u K K' ν βt x / Pt ^ 2) (fun x => srcDG_v K K' ν βt x / Pt ^ 2) ∧
            Norm1Bound (fun x => srcFaDot_u K K' ν βt x / Pt ^ 2) (fun x => srcFaDot_v K K' ν βt x / Pt ^ 2) ∧
            NormMBound (fun x => srcMS_u K K' ν βt x / √Pt) (fun x => srcMS_v K K' ν βt x / √Pt) ∧
            NormMBound (fun x => srcMA_u K K' ν N₀ βt x / √Pt) (fun x => srcMA_v K K' ν N₀ βt x / √Pt) := by
  obtain ⟨Kin, K₀, m₀, β_env, hKin, hK₀, hm₀, hβ_env, henv⟩ :=
    all_own_envelopes_family hF (K_strip := 0) hν1 hν2 hN₀ hH hJ le_rfl
  obtain ⟨β_rat, hβ_rat, hrat⟩ := mixedsourcev4_ratio_four_family hF
  obtain ⟨β_log, hlog_big⟩ := family_a_mu_large hF (max (2 * Real.log R + 10) 10) (μ₀ := 1) one_pos
  refine ⟨Kin, hKin, fun {Kout} hKout => ?_⟩
  obtain ⟨C, m, hC, hm, hthm⟩ :=
    Wave2.mixedsourcev4_theorem (c₀ := innerC0) (cP := 4) hR hH hJ hKin hKout hq hA hK₀ hm₀ (by norm_num)
  let β₁ : ℝ := max (max β_env β_rat) (max β_log 1)
  refine ⟨C, m, β₁, hC, hm, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)),
    fun s t hs ht hdiff hr1 hr2 => ?_⟩
  let βs := Real.exp s
  let βt := Real.exp t
  have hs_rat : β_rat ≤ βs := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have ht_rat : β_rat ≤ βt := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_env : β_env ≤ βt := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have hs_log : β_log ≤ βs := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have ht_log : β_log ≤ βt := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  obtain ⟨has1, hat1, hPs1, hPt1, -, -, -, -, hPsc_s, hPsc_t, -⟩ :=
    hrat ν ⟨hν1, hν2.le⟩ βs βt hs_rat ht_rat hdiff
  change 1 ≤ famA K K' ν βs at has1
  change 1 ≤ famA K K' ν βt at hat1
  change 1 ≤ famP K K' ν βs at hPs1
  change 1 ≤ famP K K' ν βt at hPt1
  have hlog_ge : ∀ {β : ℝ}, β_log ≤ β → max 1 (Real.log R) ≤ Real.log (famP K K' ν β) := fun {β} hβ => by
    have ha_b : max (2 * Real.log R + 10) 10 ≤ famA K K' ν β := (hlog_big β hβ ν ⟨hν1, hν2.le⟩).1
    have ha1' : 1 ≤ famA K K' ν β := by linarith only [ha_b, le_max_right (2 * Real.log R + 10) 10]
    have hP0' : 0 < famP K K' ν β := lt_of_lt_of_le (by positivity) (Pstar_bounds ha1').1
    rw [Real.le_log_iff_exp_le hP0']
    have h1 : Real.exp (famA K K' ν β / 2) ≤ famP K K' ν β :=
      (by nlinarith only [Real.one_le_sqrt.mpr ha1', Real.exp_pos (famA K K' ν β / 2)] :
        Real.exp (famA K K' ν β / 2) ≤ √(famA K K' ν β) * Real.exp (famA K K' ν β / 2)).trans (Pstar_bounds ha1').1
    exact (Real.exp_le_exp.mpr (max_le (by linarith only [ha_b, le_max_right (2 * Real.log R + 10) 10])
      (by linarith only [ha_b, le_max_left (2 * Real.log R + 10) 10]))).trans h1
  obtain ⟨hT1, -, hTM, -⟩ := hthm has1 hat1 hdiff hPs1 hPt1 hr1 hr2 (hlog_ge hs_log) (hlog_ge ht_log) hPsc_s hPsc_t
  obtain ⟨cDFu, cDFv, cDGu, cDGv, cFdu, cFdv, cDMSu, cDMSv, cDMAu, cDMAv, cDWSu, cDWSv,
      cDWAu, cDWAv, cMSu, cMSv, cMAu, cMAv,
      eDF, eDG, eFd, eDMS, eDMA, eDWS, eDWA, eMS, eMA, -⟩ := henv βt ht_env
  have has0 : 0 < famA K K' ν βs := by linarith only [has1]
  have hPs0 : 0 < famP K K' ν βs := by linarith only [hPs1]
  have hN0 : 0 ≤ C * (1 + famA K K' ν βs) ^ m := by positivity
  have hpack1 : ∀ {gu gv : ℝ → ℝ}, ContinuousOn gu (Ici 0) → ContinuousOn gv (Ici 0) →
      OwnSourceEnvelope (famA K K' ν βt) (famP K K' ν βt) innerC0 H J Kin 1 3 K₀ m₀ gu gv →
      PreparedBound (famA K K' ν βs) (famP K K' ν βs) innerC0 H J Kout (C * (1 + famA K K' ν βs) ^ m) gu gv ∧
      ‖gPrepOfReal (famA K K' ν βs) (famP K K' ν βs) H J Kout gu gv‖ ≤ C * (1 + famA K K' ν βs) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) ≤
        C * (1 + famA K K' ν βs) ^ m / famP K K' ν βs ∧
      √(∫ x in Ioi (transferRadius 0 A),
          (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) ≤
        C * (1 + famA K K' ν βs) ^ m * famP K K' ν βs ^ (-A) := fun hcu hcv he => by
    obtain ⟨hpb, hi, hw, htl⟩ := hT1 _ _ he
    exact ⟨hpb, (gPrepOfReal_spec has0 hPs0 hN0 hcu hcv hpb).1, hi, hw, htl⟩
  have hpackM : ∀ {gu gv : ℝ → ℝ}, ContinuousOn gu (Ici 0) → ContinuousOn gv (Ici 0) →
      OwnSourceEnvelope (famA K K' ν βt) (famP K K' ν βt) innerC0 H J Kin (1 / 2) 2 K₀ m₀ gu gv →
      PreparedBound (famA K K' ν βs) (famP K K' ν βs) innerC0 H J Kout (C * (1 + famA K K' ν βs) ^ m) gu gv ∧
      ‖gPrepOfReal (famA K K' ν βs) (famP K K' ν βs) H J Kout gu gv‖ ≤ C * (1 + famA K K' ν βs) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) ≤
        C * (1 + famA K K' ν βs) ^ m / √(famP K K' ν βs) ∧
      √(∫ x in Ioi (transferRadius 0 A),
          (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) ≤
        C * (1 + famA K K' ν βs) ^ m * famP K K' ν βs ^ (-A) := fun hcu hcv he => by
    obtain ⟨hpb, hi, hw, htl⟩ := hTM _ _ he
    exact ⟨hpb, (gPrepOfReal_spec has0 hPs0 hN0 hcu hcv hpb).1, hi, hw, htl⟩
  exact ⟨hpack1 (cDMSu.div_const _) (cDMSv.div_const _) eDMS,
    hpack1 (cDMAu.div_const _) (cDMAv.div_const _) eDMA,
    hpack1 (cDWSu.div_const _) (cDWSv.div_const _) eDWS,
    hpack1 (cDWAu.div_const _) (cDWAv.div_const _) eDWA,
    hpack1 (cDFu.div_const _) (cDFv.div_const _) eDF,
    hpack1 (cDGu.div_const _) (cDGv.div_const _) eDG,
    hpack1 (cFdu.div_const _) (cFdv.div_const _) eFd,
    hpackM (cMSu.div_const _) (cMSv.div_const _) eMS,
    hpackM (cMAu.div_const _) (cMAv.div_const _) eMA⟩

set_option maxHeartbeats 1200000 in
/-- **Corollary `mixedsourcev4:unnormalized` (unconditional constructed-family headline theorem,
paper lines 19853–19902)**. Existential binders: constants (`Kin`, `C`, `m`, `β₁`) ONLY. -/
theorem mixedsourcev4_unnormalized_actual (hF : ColdFamily K K')
    {ν N₀ H J q Ks M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hq : 0 ≤ q) (hKs : 0 < Ks) (hM : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ Kin : ℝ, 0 < Kin ∧
      ∀ {Kout : ℝ}, 16 * (Kin + |innerC0| + 1) ≤ Kout →
        ∃ C m β₁ : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ 0 < β₁ ∧
          ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
            let βs := Real.exp s
            let βt := Real.exp t
            let as := famA K K' ν βs
            let at' := famA K K' ν βt
            let Ps := famP K K' ν βs
            let Pt := famP K K' ν βt
            let w's := asmW' K K' βs ν (mZero K K' βs ν)
            |as - at'| ≤ 1 →
            Ps / Pt ≤ 2 ∧ Pt / Ps ≤ 2 ∧
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDMS_u K K' ν βt x ^ 2 + srcDMS_v K K' ν βt x ^ 2) * gw as x) +
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDWS_u K K' ν βt x ^ 2 + srcDWS_v K K' ν βt x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m ∧
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDMA_u K K' ν N₀ βt x ^ 2 + srcDMA_v K K' ν N₀ βt x ^ 2) * gw as x) +
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDWA_u K K' ν N₀ βt x ^ 2 + srcDWA_v K K' ν N₀ βt x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m ∧
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDFa_u K K' ν βt x ^ 2 + srcDFa_v K K' ν βt x ^ 2) * gw as x) +
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcDG_u K K' ν βt x ^ 2 + srcDG_v K K' ν βt x ^ 2) * gw as x) +
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcFaDot_u K K' ν βt x ^ 2 + srcFaDot_v K K' ν βt x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m * Ps ∧
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcMS_u K K' ν βt x ^ 2 + srcMS_v K K' ν βt x ^ 2) * gw as x) ≤
              C * (1 + as) ^ m ∧
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (srcMA_u K K' ν N₀ βt x ^ 2 + srcMA_v K K' ν N₀ βt x ^ 2) * gw as x) ≤
              C * (1 + as) ^ m ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m * √Ps) (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m * √Ps) (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) ∧
            ‖MS_in_G K K' ν H J Kout βs βt‖ ≤ C * (1 + as) ^ m * √Ps ∧
            ‖MA_in_G K K' ν N₀ H J Kout βs βt‖ ≤ C * (1 + as) ^ m * √Ps ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m)
              (fun x => srcDMS_u K K' ν βt x / Ps) (fun x => srcDMS_v K K' ν βt x / Ps) ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m)
              (fun x => srcDMA_u K K' ν N₀ βt x / Ps) (fun x => srcDMA_v K K' ν N₀ βt x / Ps) ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m)
              (fun x => srcDFa_u K K' ν βt x / Ps ^ 2) (fun x => srcDFa_v K K' ν βt x / Ps ^ 2) ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m)
              (fun x => srcMS_u K K' ν βt x / √Ps) (fun x => srcMS_v K K' ν βt x / √Ps) ∧
            PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m)
              (fun x => srcMA_u K K' ν N₀ βt x / √Ps) (fun x => srcMA_v K K' ν N₀ βt x / √Ps) ∧
            (∀ x ≥ 0, |etaCoord innerC0 Ps x| ≤ Ks * Real.log Ps →
              |srcMS_u K K' ν βt x| + |srcMS_v K K' ν βt x| ≤ C * (1 + as) ^ m ∧
              |srcMA_u K K' ν N₀ βt x| + |srcMA_v K K' ν N₀ βt x| ≤ C * (1 + as) ^ m ∧
              |srcPhiS_u K K' ν βt x| + |srcPhiS_v K K' ν βt x| ≤ C * (1 + as) ^ m ∧
              |srcPhiA_u K K' ν βt x| + |srcPhiA_v K K' ν βt x| ≤ C * (1 + as) ^ m ∧
              |srcWS_u K K' ν βt x| + |srcWS_v K K' ν βt x| ≤ C * (1 + as) ^ m ∧
              |srcWA_u K K' ν N₀ βt x| + |srcWA_v K K' ν N₀ βt x| ≤ C * (1 + as) ^ m) ∧
            |pinRaw ω Ps (srcMS_v K K' ν βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps ∧
            |pinRaw ω Ps (srcMA_v K K' ν N₀ βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps ∧
            |pinRaw ω Ps (srcPhiS_v K K' ν βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps ∧
            |pinRaw ω Ps (srcPhiA_v K K' ν βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps ∧
            |pinRaw ω Ps (srcWS_v K K' ν βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps ∧
            |pinRaw ω Ps (srcWA_v K K' ν N₀ βt) / R10.pinNormDenom ω Ps w's| ≤ C * (1 + as) ^ m / Ps := by
  let K_in_strip : ℝ := 8 * max Ks M + 5 * |innerC0| + 1
  have hKst0 : 0 ≤ K_in_strip := by
    dsimp only [K_in_strip]
    have h1 : 0 ≤ max Ks M := le_trans hKs.le (le_max_left _ _)
    have h2 : 0 ≤ |innerC0| := abs_nonneg _
    linarith only [h1, h2]
  obtain ⟨Kin, K₀, m₀, β_env, hKin, hK₀, hm₀, hβ_env, henv⟩ :=
    all_own_envelopes_family hF (K_strip := K_in_strip) hν1 hν2 hN₀ hH hJ hKst0
  obtain ⟨β_rat, hβ_rat, hrat⟩ := mixedsourcev4_ratio_four_family hF
  obtain ⟨C_pin, hCpin0, β_pin, hβ_pin, hpin_fam⟩ :=
    mixedsourcev4_local_pin_family hF hω hωs hd₀ (R := 4) (M := M) (Ks := Ks) (by norm_num) hM hKs
  refine ⟨Kin, hKin, fun {Kout} hKout => ?_⟩
  obtain ⟨C0, m0, hC0, hm0, hun⟩ :=
    Wave2.mixedsourcev4_unnormalized (R := 4) (Rb := 1) (c₀ := innerC0) (Kout := Kout) (A := 0) (cP := 4)
      (by norm_num) le_rfl hH hJ hKin (by linarith only [hKout]) hq le_rfl hK₀ hm₀ (by norm_num)
  let C : ℝ := max C0 (max 1 C_pin * K₀ * (2 : ℝ) ^ m₀)
  let m : ℝ := max m0 m₀
  let β₁ : ℝ := max (max β_env β_rat) (max β_pin 1)
  have hC : 0 ≤ C := le_trans hC0 (le_max_left _ _)
  have hm : 0 ≤ m := le_trans hm0 (le_max_left _ _)
  refine ⟨C, m, β₁, hC, hm, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)),
    fun s t hs ht hdiff => ?_⟩
  let βs := Real.exp s
  let βt := Real.exp t
  have hs_rat : β_rat ≤ βs := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have ht_rat : β_rat ≤ βt := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_env : β_env ≤ βt := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have hs_pin : β_pin ≤ βs := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have ht_pin : β_pin ≤ βt := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  obtain ⟨has1, hat1, hPs1, hPt1, hr21, hr22, hls, hlt, hPsc_s, hPsc_t, -⟩ :=
    hrat ν ⟨hν1, hν2.le⟩ βs βt hs_rat ht_rat hdiff
  change 1 ≤ famA K K' ν βs at has1
  change 1 ≤ famA K K' ν βt at hat1
  change 1 ≤ famP K K' ν βs at hPs1
  change 1 ≤ famP K K' ν βt at hPt1
  have hr41 : famP K K' ν βs / famP K K' ν βt ≤ 4 := hr21.trans (by norm_num)
  have hr42 : famP K K' ν βt / famP K K' ν βs ≤ 4 := hr22.trans (by norm_num)
  have hPs0 : 0 < famP K K' ν βs := by linarith only [hPs1]
  have hPt0 : 0 < famP K K' ν βt := by linarith only [hPt1]
  have has0 : 0 < famA K K' ν βs := by linarith only [has1]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, cMSu, cMSv, cMAu, cMAv,
      eDF, eDG, eFd, eDMS, eDMA, eDWS, eDWA, eMS, eMA, hstr_t⟩ := henv βt ht_env
  have h1s : famP K K' ν βs / famP K K' ν βs ≤ 1 := by rw [div_self hPs0.ne']
  have h1t : famP K K' ν βt / famP K K' ν βt ≤ 1 := by rw [div_self hPt0.ne']
  obtain ⟨u1S, u2S, u3S, pMS, pDMS_s, pDF_s, pMS_s⟩ :=
    hun has1 hat1 hdiff hPs1 hPt1 hPs0 hPt0 hr41 hr42 h1t h1t h1s h1s hls hlt hPsc_s hPsc_t
      eDMS eDWS eDF eDG eFd eMS
  obtain ⟨u1A, _, u3A, pMA, pDMA_s, _, pMA_s⟩ :=
    hun has1 hat1 hdiff hPs1 hPt1 hPs0 hPt0 hr41 hr42 h1t h1t h1s h1s hls hlt hPsc_s hPsc_t
      eDMA eDWA eDF eDG eFd eMA
  have hup0 : C0 * (1 + famA K K' ν βs) ^ m0 ≤ C * (1 + famA K K' ν βs) ^ m :=
    mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (by linarith only [has1]) (le_max_left _ _))
      (Real.rpow_nonneg (by linarith only [has1]) _) hC
  have h1at_le : 1 + famA K K' ν βt ≤ 2 * (1 + famA K K' ν βs) := by
    linarith only [has1, (abs_le.mp hdiff).1]
  have hup_t : K₀ * (1 + famA K K' ν βt) ^ m₀ ≤ K₀ * (2 : ℝ) ^ m₀ * (1 + famA K K' ν βs) ^ m := by
    calc K₀ * (1 + famA K K' ν βt) ^ m₀
        ≤ K₀ * (2 * (1 + famA K K' ν βs)) ^ m₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hat1]) h1at_le hm₀) hK₀
      _ = K₀ * (2 : ℝ) ^ m₀ * (1 + famA K K' ν βs) ^ m₀ := by
          rw [Real.mul_rpow zero_le_two (by linarith only [has1])]; ring
      _ ≤ K₀ * (2 : ℝ) ^ m₀ * (1 + famA K K' ν βs) ^ m :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [has1]) (le_max_right _ _)) (by positivity)
  have hS_le_C : K₀ * (1 + famA K K' ν βt) ^ m₀ ≤ C * (1 + famA K K' ν βs) ^ m := by
    refine hup_t.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith only [has1]) _))
    calc K₀ * (2 : ℝ) ^ m₀ = 1 * K₀ * (2 : ℝ) ^ m₀ := by ring
      _ ≤ max 1 C_pin * K₀ * (2 : ℝ) ^ m₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK₀) (by positivity)
      _ ≤ C := le_max_right _ _
  have hCpinS_le_C : C_pin * (K₀ * (1 + famA K K' ν βt) ^ m₀) ≤ C * (1 + famA K K' ν βs) ^ m := by
    calc C_pin * (K₀ * (1 + famA K K' ν βt) ^ m₀)
        ≤ C_pin * (K₀ * (2 : ℝ) ^ m₀ * (1 + famA K K' ν βs) ^ m) := mul_le_mul_of_nonneg_left hup_t hCpin0.le
      _ = (C_pin * K₀ * (2 : ℝ) ^ m₀) * (1 + famA K K' ν βs) ^ m := by ring
      _ ≤ (max 1 C_pin * K₀ * (2 : ℝ) ^ m₀) * (1 + famA K K' ν βs) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hK₀) (by positivity)) (by positivity)
      _ ≤ C * (1 + famA K K' ν βs) ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have pMS' : PreparedBound (famA K K' ν βs) (famP K K' ν βs) innerC0 H J Kout
      (C * (1 + famA K K' ν βs) ^ m * √(famP K K' ν βs)) (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) :=
    preparedBound_mono_N (mul_le_mul_of_nonneg_right hup0 (Real.sqrt_nonneg _)) pMS
  have pMA' : PreparedBound (famA K K' ν βs) (famP K K' ν βs) innerC0 H J Kout
      (C * (1 + famA K K' ν βs) ^ m * √(famP K K' ν βs)) (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) :=
    preparedBound_mono_N (mul_le_mul_of_nonneg_right hup0 (Real.sqrt_nonneg _)) pMA
  obtain ⟨_, htr_str, htr_pin, -⟩ := hpin_fam ν ⟨hν1, hν2.le⟩ βs βt hs_pin ht_pin hr41 hr42
  have hKs_le_Kin : 2 * 4 * Ks + (4 + 1) * |innerC0| + 1 ≤ K_in_strip := by
    dsimp only [K_in_strip]; linarith only [le_max_left Ks M]
  have hKs'_eq : 2 * 4 * max Ks M + (4 + 1) * |innerC0| + 1 = K_in_strip := by dsimp only [K_in_strip]; ring
  have hlogPt0 : 0 ≤ Real.log (famP K K' ν βt) := Real.log_nonneg hPt1
  have hpin_of : ∀ (u v : ℝ → ℝ),
      (∀ x ≥ 0, |etaCoord innerC0 (famP K K' ν βt) x| ≤ K_in_strip * Real.log (famP K K' ν βt) →
        |u x| + |v x| ≤ K₀ * (1 + famA K K' ν βt) ^ m₀) →
      |pinRaw ω (famP K K' ν βs) v / R10.pinNormDenom ω (famP K K' ν βs)
          (asmW' K K' βs ν (mZero K K' βs ν))| ≤ C * (1 + famA K K' ν βs) ^ m / famP K K' ν βs := fun u v hbd => by
    refine (htr_pin v (K₀ * (1 + famA K K' ν βt) ^ m₀) fun x hx0 hη => ?_).trans
      (div_le_div_of_nonneg_right hCpinS_le_C hPs0.le)
    rw [hKs'_eq] at hη
    linarith only [hbd x hx0 hη, abs_nonneg (u x)]
  refine ⟨hr21, hr22, u1S.trans hup0, u1A.trans hup0,
    u2S.trans (mul_le_mul_of_nonneg_right hup0 hPs0.le),
    u3S.trans hup0, u3A.trans hup0, pMS', pMA',
    (gPrepOfReal_spec has0 hPs0 (by positivity) cMSu cMSv pMS').1,
    (gPrepOfReal_spec has0 hPs0 (by positivity) cMAu cMAv pMA').1,
    preparedBound_mono_N hup0 pDMS_s,
    preparedBound_mono_N hup0 pDMA_s,
    preparedBound_mono_N hup0 pDF_s,
    preparedBound_mono_N hup0 pMS_s,
    preparedBound_mono_N hup0 pMA_s,
    ?_,
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).1),
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).2.1),
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).2.2.1),
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).2.2.2.1),
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).2.2.2.2.1),
    hpin_of _ _ (fun x hx0 hη => (hstr_t x hx0 hη).2.2.2.2.2)⟩
  · intro x hx0 hη
    have htr_real : ∀ f : ℝ → ℝ,
        (∀ y ≥ 0, |etaCoord innerC0 (famP K K' ν βt) y| ≤ K_in_strip * Real.log (famP K K' ν βt) →
          |f y| ≤ K₀ * (1 + famA K K' ν βt) ^ m₀) →
        |f x| ≤ C * (1 + famA K K' ν βs) ^ m := fun f hf => by
      have h1 := htr_str f (K₀ * (1 + famA K K' ν βt) ^ m₀) (fun y hy0 hηy => by
        simpa only [Real.norm_eq_abs] using hf y hy0 (hηy.trans (mul_le_mul_of_nonneg_right hKs_le_Kin hlogPt0))) x hx0 hη
      simpa only [Real.norm_eq_abs] using h1.trans hS_le_C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := htr_real (fun y => |srcMS_u K K' ν βt y| + |srcMS_v K K' ν βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).1)
      rwa [abs_of_nonneg (by positivity)] at this
    · have := htr_real (fun y => |srcMA_u K K' ν N₀ βt y| + |srcMA_v K K' ν N₀ βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).2.1)
      rwa [abs_of_nonneg (by positivity)] at this
    · have := htr_real (fun y => |srcPhiS_u K K' ν βt y| + |srcPhiS_v K K' ν βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).2.2.1)
      rwa [abs_of_nonneg (by positivity)] at this
    · have := htr_real (fun y => |srcPhiA_u K K' ν βt y| + |srcPhiA_v K K' ν βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).2.2.2.1)
      rwa [abs_of_nonneg (by positivity)] at this
    · have := htr_real (fun y => |srcWS_u K K' ν βt y| + |srcWS_v K K' ν βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).2.2.2.2.1)
      rwa [abs_of_nonneg (by positivity)] at this
    · have := htr_real (fun y => |srcWA_u K K' ν N₀ βt y| + |srcWA_v K K' ν N₀ βt y|)
        (fun y hy0 hηy => by rw [abs_of_nonneg (by positivity)]; exact (hstr_t y hy0 hηy).2.2.2.2.2)
      rwa [abs_of_nonneg (by positivity)] at this

set_option maxHeartbeats 1200000 in
/-- **Corollary `mixedsourcev4:Mkernel` (unconditional constructed-family headline theorem,
paper lines 19904–19943)**. Existential binders: constants (`ε₀`, `Kin`, `b`, `c`, `C_pt`,
`C_mom`, `D`, `β₁`) and proofs (`hν1`, `hν2`) ONLY. -/
theorem mixedsourcev4_Mkernel_actual (hF : ColdFamily K K')
    {H J M c₁ c₂ N₀ : ℝ} {ω : ℝ → ℝ}
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hN₀ : pocketN0 ≤ N₀)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ Kin : ℝ, 0 < Kin ∧
          ∀ {Kout : ℝ}, 16 * (Kin + |innerC0| + 1) ≤ Kout →
            ∃ b c C_pt : ℝ, ∃ C_mom : ℕ → ℝ, ∃ D : ℕ, ∃ β₁ : ℝ,
              0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧ 0 < β₁ ∧
              ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
                let βs := Real.exp s
                let βt := Real.exp t
                let as := famA K K' ν βs
                let at' := famA K K' ν βt
                let Ps := famP K K' ν βs
                |as - at'| ≤ 1 →
                2 * as ≤ Ps ∧
                (∀ q : ℕ,
                  Integrable (fun τ => |τ| ^ q * Real.exp (c * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MS_in_G K K' ν H J Kout βs βt)‖) ∧
                  ∫ τ, |τ| ^ q * Real.exp (c * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MS_in_G K K' ν H J Kout βs βt)‖ ≤
                    C_mom q * (1 + as) ^ D / (√Ps * as ^ q) ∧
                  Integrable (fun τ => |τ| ^ q * Real.exp (c * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖) ∧
                  ∫ τ, |τ| ^ q * Real.exp (c * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖ ≤
                    C_mom q * (1 + as) ^ D / (√Ps * as ^ q)) ∧
                (∀ τ : ℝ, τ ≠ 0 →
                  |τ| * Real.exp (b * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MS_in_G K K' ν H J Kout βs βt)‖ ≤
                    C_pt * (1 + as) ^ D / √Ps ∧
                  |τ| * Real.exp (b * as * |τ|) *
                    ‖Kprep K K' ν βs M H J Kout ω τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖ ≤
                    C_pt * (1 + as) ^ D / √Ps) ∧
                ∀ ϖ : ℝ, 2 * as ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
                  (∀ q : ℕ,
                    Integrable (fun τ => |τ| ^ q * Real.exp (c * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MS_in_G K K' ν H J Kout βs βt)‖) ∧
                    ∫ τ, |τ| ^ q * Real.exp (c * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MS_in_G K K' ν H J Kout βs βt)‖ ≤
                      C_mom q * (1 + as) ^ D / (√Ps * as ^ q) ∧
                    Integrable (fun τ => |τ| ^ q * Real.exp (c * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖) ∧
                    ∫ τ, |τ| ^ q * Real.exp (c * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖ ≤
                      C_mom q * (1 + as) ^ D / (√Ps * as ^ q)) ∧
                  (∀ τ : ℝ, τ ≠ 0 →
                    |τ| * Real.exp (b * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MS_in_G K K' ν H J Kout βs βt)‖ ≤
                      C_pt * (1 + as) ^ D / √Ps ∧
                    |τ| * Real.exp (b * as * |τ|) *
                      ‖KprepFull K K' ν βs M H J Kout ω ϖ τ (MA_in_G K K' ν N₀ H J Kout βs βt)‖ ≤
                      C_pt * (1 + as) ^ D / √Ps) := by
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    family_prepared_and_full_uniform_Kg hF hM0 hH (by linarith only [hJ] : 0 ≤ J) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kin, hKin, hun_all⟩ :=
    mixedsourcev4_unnormalized_actual hF (q := 0) (Ks := 1) (M := M) hν1 hν2 hN₀ hH hJ le_rfl one_pos hM0 hω hωs hd₀
  refine ⟨hν1, hν2, Kin, hKin, fun {Kout} hKout => ?_⟩
  have hKout0 : 0 ≤ Kout := by have := abs_nonneg innerC0; linarith only [hKin, hKout, this]
  obtain ⟨b, c, C_pt0, C_mom0, D0, β_k, hc0, hcb, hb1024, hCpt0, hCmom0, hβk0, hker_fam⟩ :=
    hker_Kg hKout0
  obtain ⟨C_u, m_u, β_u, hCu0, hmu0, hβu0, hun_fam⟩ := hun_all hKout
  let C_src : ℝ := max C_u 1
  let D : ℕ := D0 + Nat.ceil m_u
  let C_pt : ℝ := C_pt0 * C_src
  let C_mom : ℕ → ℝ := fun q => C_mom0 q * C_src
  let β₁ : ℝ := max β_k β_u
  have hCsrc0 : 0 < C_src := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨b, c, C_pt, C_mom, D, β₁, hc0, hcb, hb1024, mul_pos hCpt0 hCsrc0,
    fun q => mul_pos (hCmom0 q) hCsrc0, lt_of_lt_of_le hβk0 (le_max_left _ _), fun s t hs ht hdiff => ?_⟩
  let βs := Real.exp s
  let βt := Real.exp t
  obtain ⟨ha, hP0, h2aP, hKp_ifc, hKp_pt, hKp_mom, hKfull_rates⟩ :=
    hker_fam βs ((le_max_left _ _).trans hs)
  have hun := hun_fam s t ((le_max_right _ _).trans hs) ((le_max_right _ _).trans ht) hdiff
  have hMS_n : ‖MS_in_G K K' ν H J Kout βs βt‖ ≤ C_src * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) * √(famP K K' ν βs) := by
    have h1 := hun.2.2.2.2.2.2.2.2.2.1
    have h1a : 1 ≤ 1 + famA K K' ν βs := by linarith only [ha]
    have hm_le : (1 + famA K K' ν βs) ^ m_u ≤ (1 + famA K K' ν βs) ^ (Nat.ceil m_u) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1a (Nat.le_ceil m_u)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hm_le (by positivity) hCsrc0.le) (Real.sqrt_nonneg _))
  have hMA_n : ‖MA_in_G K K' ν N₀ H J Kout βs βt‖ ≤ C_src * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) * √(famP K K' ν βs) := by
    have h1 := hun.2.2.2.2.2.2.2.2.2.2.1
    have h1a : 1 ≤ 1 + famA K K' ν βs := by linarith only [ha]
    have hm_le : (1 + famA K K' ν βs) ^ m_u ≤ (1 + famA K K' ν βs) ^ (Nat.ceil m_u) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1a (Nat.le_ceil m_u)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hm_le (by positivity) hCsrc0.le) (Real.sqrt_nonneg _))
  have hsq_div : ∀ X : ℝ, X / famP K K' ν βs * √(famP K K' ν βs) = X / √(famP K K' ν βs) := fun X => by
    have hsq : √(famP K K' ν βs) ^ 2 = famP K K' ν βs := Real.sq_sqrt hP0.le
    have hs0 : √(famP K K' ν βs) ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
    field_simp [hP0.ne', hs0]; rw [hsq]
  have hpow_comb : (famA K K' ν βs + 1) ^ D0 * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) =
      (1 + famA K K' ν βs) ^ D := by
    rw [add_comm (famA K K' ν βs) 1, ← pow_add]
  have happly : ∀ (K_op : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout →L[ℂ]
      YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      Integrable K_op volume →
      (∀ τ ≠ 0, |τ| * Real.exp (b * famA K K' ν βs * |τ|) * ‖K_op τ‖ ≤ C_pt0 * (famA K K' ν βs + 1) ^ D0 / famP K K' ν βs) →
      (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ‖) ∧
        ∫ τ, |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ‖ ≤
          C_mom0 q * (famA K K' ν βs + 1) ^ D0 / (famP K K' ν βs * famA K K' ν βs ^ q)) →
      ∀ v : GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout,
        ‖v‖ ≤ C_src * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) * √(famP K K' ν βs) →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ v‖) ∧
          ∫ τ, |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ v‖ ≤
            C_mom q * (1 + famA K K' ν βs) ^ D / (√(famP K K' ν βs) * famA K K' ν βs ^ q)) ∧
        (∀ τ ≠ 0, |τ| * Real.exp (b * famA K K' ν βs * |τ|) * ‖K_op τ v‖ ≤
          C_pt * (1 + famA K K' ν βs) ^ D / √(famP K K' ν βs)) := by
    intro K_op hKint hKpt hKmom v hv
    let ev : (GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout →L[ℂ]
        YSpace (famA K K' ν βs) (famP K K' ν βs) M) →L[ℂ]
        YSpace (famA K K' ν βs) (famP K K' ν βs) M :=
      ContinuousLinearMap.apply ℂ (YSpace (famA K K' ν βs) (famP K K' ν βs) M) v
    have hKv_m : AEStronglyMeasurable (fun τ => ‖K_op τ v‖) volume :=
      (ev.integrable_comp hKint).norm.aestronglyMeasurable
    constructor
    · intro q
      have hi_dom := (hKmom q).1.mul_const ‖v‖
      have hint : Integrable (fun τ => |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ v‖) :=
        hi_dom.mono' (((continuous_abs.pow q).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.mul hKv_m)
          (Eventually.of_forall fun τ => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left ((K_op τ).le_opNorm v) (by positivity)).trans_eq (by ring))
      refine ⟨hint, ?_⟩
      calc ∫ τ, |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ v‖
          ≤ ∫ τ, |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ‖ * ‖v‖ :=
            integral_mono hint hi_dom fun τ =>
              (mul_le_mul_of_nonneg_left ((K_op τ).le_opNorm v) (by positivity)).trans_eq (by ring)
        _ = (∫ τ, |τ| ^ q * Real.exp (c * famA K K' ν βs * |τ|) * ‖K_op τ‖) * ‖v‖ := integral_mul_const _ _
        _ ≤ (C_mom0 q * (famA K K' ν βs + 1) ^ D0 / (famP K K' ν βs * famA K K' ν βs ^ q)) *
              (C_src * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) * √(famP K K' ν βs)) := by
            have h1a0 : 0 ≤ famA K K' ν βs + 1 := by linarith only [ha]
            have hcm0 : 0 ≤ C_mom0 q := (hCmom0 q).le
            exact mul_le_mul (hKmom q).2 hv (norm_nonneg v) (by positivity)
        _ = (C_mom q * ((famA K K' ν βs + 1) ^ D0 * (1 + famA K K' ν βs) ^ (Nat.ceil m_u)) / famA K K' ν βs ^ q) /
              famP K K' ν βs * √(famP K K' ν βs) := by dsimp only [C_mom]; ring
        _ = C_mom q * (1 + famA K K' ν βs) ^ D / (√(famP K K' ν βs) * famA K K' ν βs ^ q) := by
            rw [hpow_comb, hsq_div]; ring
    · intro τ hτ
      calc |τ| * Real.exp (b * famA K K' ν βs * |τ|) * ‖K_op τ v‖
          ≤ (|τ| * Real.exp (b * famA K K' ν βs * |τ|) * ‖K_op τ‖) * ‖v‖ :=
            (mul_le_mul_of_nonneg_left ((K_op τ).le_opNorm v) (by positivity)).trans_eq (by ring)
        _ ≤ (C_pt0 * (famA K K' ν βs + 1) ^ D0 / famP K K' ν βs) *
              (C_src * (1 + famA K K' ν βs) ^ (Nat.ceil m_u) * √(famP K K' ν βs)) := by
            have h1a0 : 0 ≤ famA K K' ν βs + 1 := by linarith only [ha]
            exact mul_le_mul (hKpt τ hτ) hv (norm_nonneg v) (by positivity)
        _ = (C_pt * ((famA K K' ν βs + 1) ^ D0 * (1 + famA K K' ν βs) ^ (Nat.ceil m_u))) /
              famP K K' ν βs * √(famP K K' ν βs) := by dsimp only [C_pt]; ring
        _ = C_pt * (1 + famA K K' ν βs) ^ D / √(famP K K' ν βs) := by rw [hpow_comb, hsq_div]
  have h1S := happly _ hKp_ifc.1 hKp_pt hKp_mom _ hMS_n
  have h1A := happly _ hKp_ifc.1 hKp_pt hKp_mom _ hMA_n
  refine ⟨h2aP, fun q => ⟨(h1S.1 q).1, (h1S.1 q).2, (h1A.1 q).1, (h1A.1 q).2⟩,
    fun τ hτ => ⟨h1S.2 τ hτ, h1A.2 τ hτ⟩, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  obtain ⟨hKpf_ifc, hKpf_pt, hKpf_mom⟩ := hKfull_rates ϖ hϖa hϖ1 hϖ2
  have h2S := happly _ hKpf_ifc.1 hKpf_pt hKpf_mom _ hMS_n
  have h2A := happly _ hKpf_ifc.1 hKpf_pt hKpf_mom _ hMA_n
  exact ⟨fun q => ⟨(h2S.1 q).1, (h2S.1 q).2, (h2A.1 q).1, (h2A.1 q).2⟩,
    fun τ hτ => ⟨h2S.2 τ hτ, h2A.2 τ hτ⟩⟩

end Headlines

end ThermoBlowup.Actual
