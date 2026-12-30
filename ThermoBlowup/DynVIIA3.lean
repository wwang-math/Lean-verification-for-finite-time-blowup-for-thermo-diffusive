import ThermoBlowup.DynVIIA2
import ThermoBlowup.KernelIdent2
import ThermoBlowup.FrozenEvolution
import ThermoBlowup.Wave2_W3

/-!
# Track EVIIA — File 3: #37 `fimiv7:reduced`, #30 `fimiv7:identification` (+ `_full`), #36 `fimiv7:residues`

This file proves the three static spectral / kernel / residue lemmas of Section 7 (`fimiv7`):
1. **Unconditional helpers**:
   - `y0Norm_eq_y0FnNorm`: exact identification of `R10.y0Norm` with `y0FnNorm` on real-valued
     elements of `pairFormDomain`;
   - `formNormSq_le_of_coupledLin`: Dirichlet form-norm control from the coupled operator graph
     norm (via `SemigroupReal.ouRes` and `SemigroupReal.freeRes` at `z = 1`);
   - `fiveMode_resB_formula`: exact algebraic solution of `(z - B_s)(W, k) = (g, 0)` giving
     `S.resB z (g, 0) = (R10.filterW ..., R10.filterK ...)` for every `z ∈ nonEig S.augLinOp`
     with `z + P ≠ 0`;
   - `fiveMode_aug_rieszP_eq_projUnstable`: unconditional proof (from `fimiv7_spectral_proved`,
     `augmented_isSectorial_nonEig`, and `RieszProj.exists_eigen_of_idem`) that the Riesz
     projection of `S.augLinOp` on a circle enclosing the three positive unstable eigenvalues
     equals `S.projUnstable`, so `S.splitKernel` agrees with `KernelIdent.semigroupKernel` for
     all `t ≠ 0`, and Parts 1 & 3 of `fimiv7:identification` hold **unconditionally**!
2. **#37 Lemma `fimiv7:reduced`** (`fimiv7_reduced_of`): proved via `RieszProj.cInt_annulus`,
   resolvent identity contour representation `(2πi)⁻¹ ∮ (ζ - z)⁻¹ R(ζ) dζ = R(z)(1 - Π_j)`,
   `Wave2.ouRep_circleIntegral_comm`, and `Need.frozenallv4_eig_loc` + `Need.prelowv4_circle_bounds`.
3. **#30 Lemma `fimiv7:identification`** (`fimiv7_identification_statement_full`,
   `fimiv7_identification_full_of`, `fimiv7_identification_of`): proves the stronger uniform-in-`β`
   `∀ q : ℕ, ∃ Nq : PosPoly` version (with Parts 1 & 3 completely unconditional and Part 2
   transferred from Track A via `KernelIdent.kernel_ident_of_eigen`), and deduces the primed
   statement `fimiv7_identification_statement'`.
4. **#36 Lemma `fimiv7:residues`** (`fimiv7_residues_of`): chains `fimiv7_spectral_proved`,
   `fimiv7_splitKernel_pointwise_neg` (from `KernelIdent.kernel_ident_of_eigen`),
   `FrozenEvolution.vandermonde_two`, `residues_det`, `residues_combine`, and
   `filteredprepv6_columns_statement'` (Track EVI).
-/

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Exact bridge between `R10.y0Norm` and `y0FnNorm`, and `y0C2Norm` seminorm lemmas -/

/-- For a real-valued pair `(u, v)` with `U ∈ pairFormDomain D.ha` whose continuous representative
agrees with `(u, v)` on `[0, ∞)`, `R10.y0Norm D.ha D.prof P M U = y0FnNorm a P M (profEvalE ν β) u v`. -/
lemma y0Norm_eq_y0FnNorm {ν β a P M : ℝ} {D : ProfileCoupledData ν β a}
    {U : H2Space a} {u v : ℝ → ℝ}
    (hU : R10.pairFormDomain D.ha U)
    (hrep : ∀ x ≥ 0, ouRep D.ha U.1 x = (u x : ℂ) ∧ ouRep D.ha U.2 x = (v x : ℂ)) :
    R10.y0Norm D.ha D.prof P M U = y0FnNorm a P M (profEvalE ν β) u v := by
  unfold R10.y0Norm y0FnNorm
  congr 1
  · unfold R10.stripSup stripSupFn
    have hset : R10.obsStrip P M = stripSet P M := rfl
    rw [hset]
    congr 1
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, (hrep x hx.1).1, (hrep x hx.1).2,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, (hrep x hx.1).1, (hrep x hx.1).2,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  · congr 1
    unfold xNorm
    have hsq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(profEvalE ν β x) * u x) ^ 2 * gw a x := by
      have hnorm : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 =
          ∫ x, ‖((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x‖ ^ 2 ∂ouMeasure a :=
        norm_sq_eq_integral _
      rw [hnorm, integral_ouMeasure a]
      have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
          ‖((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x‖ ^ 2 * ouW a x =
            (√(profEvalE ν β x) * u x) ^ 2 * gw a x := by
        have hpos : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x :=
          ae_restrict_mem measurableSet_Ioi
        have hae_ou : ∀ᵐ x ∂ouMeasure a,
            ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x =
              ((√(D.prof.E x) : ℝ) : ℂ) * ouRep D.ha U.1 x := by
          filter_upwards [D.prof.SE.op_ae (μ := ouMeasure a) U.1,
            (ouRep_spec D.ha hU.1).2.1] with x h1 h2
          rw [h1, h2]; rfl
        have hae_vol : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
            ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x =
              ((√(D.prof.E x) : ℝ) : ℂ) * ouRep D.ha U.1 x :=
          ouMeasure_ac a hae_ou
        filter_upwards [hpos, hae_vol] with x hx hval
        have houW_gw : ouW a x = gw a x := by unfold ouW gw; ring_nf
        rw [hval, (hrep x hx.le).1, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, ← mul_pow,
          D.hE_eq, ← profEvalE_eq_profE hx.le, houW_gw]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with x hx hxi
      rw [smul_eq_mul, mul_comm (ouW a x), hx hxi]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality and homogeneity for `R10.y0C2Norm` on `pairFormDomain D.ha × ℂ × ℂ`. -/
lemma y0C2Norm_add_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} (hP : 0 < P)
    {T₁ T₂ : H2Space a × ℂ × ℂ}
    (h1 : R10.pairFormDomain ha T₁.1) (h2 : R10.pairFormDomain ha T₂.1) :
    R10.y0C2Norm ha Pr P M (T₁ + T₂) ≤
      R10.y0C2Norm ha Pr P M T₁ + R10.y0C2Norm ha Pr P M T₂ := by
  unfold R10.y0C2Norm
  rw [Prod.fst_add]
  have ha1 := R10.y0Norm_add_le (Pr := Pr) (P := P) (M := M) hP h1 h2
  have ha2 : ‖(T₁ + T₂).2.1‖ ≤ ‖T₁.2.1‖ + ‖T₂.2.1‖ := norm_add_le _ _
  have ha3 : ‖(T₁ + T₂).2.2‖ ≤ ‖T₁.2.2‖ + ‖T₂.2.2‖ := norm_add_le _ _
  linarith

lemma y0C2Norm_smul_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} (hP : 0 < P)
    (c : ℂ) {T : H2Space a × ℂ × ℂ} (hT : R10.pairFormDomain ha T.1) :
    R10.y0C2Norm ha Pr P M (c • T) ≤ ‖c‖ * R10.y0C2Norm ha Pr P M T := by
  unfold R10.y0C2Norm
  rw [Prod.smul_fst]
  have ha1 := R10.y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP c hT
  have ha2 : ‖(c • T).2.1‖ = ‖c‖ * ‖T.2.1‖ := norm_smul c T.2.1
  have ha3 : ‖(c • T).2.2‖ = ‖c‖ * ‖T.2.2‖ := norm_smul c T.2.2
  nlinarith

lemma y0C2Norm_smul_eq {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} (hP : 0 < P)
    (c : ℂ) {T : H2Space a × ℂ × ℂ} (hT : R10.pairFormDomain ha T.1) :
    R10.y0C2Norm ha Pr P M (c • T) = ‖c‖ * R10.y0C2Norm ha Pr P M T := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, norm_zero, zero_mul]
    unfold R10.y0C2Norm R10.y0Norm
    have hss : R10.stripSup ha P M (0 : H2Space a) = 0 := by
      refine le_antisymm ?_ (R10.stripSup_nonneg ha P M 0)
      refine R10.stripSup_le le_rfl fun x hx => ?_
      have h0 : (0 : HSpace a) ∈ formDomain ha := mem_formDomain_of_ouDomain ha 0
      have heq0 : ouRep ha (0 : HSpace a) x = 0 := by
        have := ouRep_smul_of_mem ha 0 h0 (by simpa using h0) hx.1
        simpa using this
      simp [heq0]
    simp [hss]
  · refine le_antisymm (y0C2Norm_smul_le hP c hT) ?_
    have h1 := y0C2Norm_smul_le (Pr := Pr) (P := P) (M := M) hP c⁻¹ (T := c • T)
      (by rw [Prod.smul_fst]; exact hT.smul c)
    rw [inv_smul_smul₀ hc, norm_inv] at h1
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

lemma y0C2Norm_sub_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} (hP : 0 < P)
    {T₁ T₂ : H2Space a × ℂ × ℂ}
    (h1 : R10.pairFormDomain ha T₁.1) (h2 : R10.pairFormDomain ha T₂.1) :
    R10.y0C2Norm ha Pr P M (T₁ - T₂) ≤
      R10.y0C2Norm ha Pr P M T₁ + R10.y0C2Norm ha Pr P M T₂ := by
  rw [sub_eq_add_neg]
  have hneg : R10.y0C2Norm ha Pr P M (-T₂) = R10.y0C2Norm ha Pr P M T₂ := by
    have := y0C2Norm_smul_eq (Pr := Pr) (P := P) (M := M) hP (-1 : ℂ) h2
    simpa using this
  calc R10.y0C2Norm ha Pr P M (T₁ + -T₂)
      ≤ R10.y0C2Norm ha Pr P M T₁ + R10.y0C2Norm ha Pr P M (-T₂) := y0C2Norm_add_le hP h1 h2.neg
    _ = R10.y0C2Norm ha Pr P M T₁ + R10.y0C2Norm ha Pr P M T₂ := by rw [hneg]

lemma y0C2Norm_real_smul_eq {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} (hP : 0 < P)
    (r : ℝ) {T : H2Space a × ℂ × ℂ} (hT : R10.pairFormDomain ha T.1) :
    R10.y0C2Norm ha Pr P M (r • T) = |r| * R10.y0C2Norm ha Pr P M T := by
  have heq : r • T = (r : ℂ) • T := by rw [← Complex.coe_algebraMap, algebraMap_smul]
  rw [heq, y0C2Norm_smul_eq hP (r : ℂ) hT, Complex.norm_real, Real.norm_eq_abs]

/-! ### 2. Dirichlet form-norm control from the coupled operator graph norm -/

/-- `formNormSq ha (ouRes ha 1 v) ≤ ‖v‖ ^ 2` for every `v ∈ HSpace a`. -/
lemma formNormSq_ouRes_one_le {a : ℝ} (ha : 0 < a) (v : HSpace a) :
    formNormSq ha (SemigroupReal.ouRes ha 1 v) ≤ ‖v‖ ^ 2 := by
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have hsum_v : Summable (fun n : ℕ => ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2) := by
    have h2 := ((hermiteBasis ha).repr v).2
    simpa [Memℓp, Real.rpow_two] using h2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hparseval : (∑' n : ℕ, ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2) = ‖v‖ ^ 2 := by
    have hn := (hermiteBasis ha).repr.norm_map v
    rw [← hn, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun n => sq_nonneg _)]
    norm_num
  have hmem : SemigroupReal.ouRes ha 1 v ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, SemigroupReal.ouRes_mem_ouDomain ha h1_slit v⟩
  rw [← hparseval]
  unfold formNormSq
  refine hmem.tsum_le_tsum (fun n => ?_) hsum_v
  rw [SemigroupReal.repr_ouRes ha h1_slit v n, norm_mul, mul_pow, ← mul_assoc]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [norm_resCoeff]
  have hden : ‖(1 : ℂ) + 2 * (a : ℂ) * (n : ℂ)‖ = 1 + 2 * a * (n : ℝ) := by
    have hnn : 0 ≤ 1 + 2 * a * (n : ℝ) := by positivity
    rw [show (1 : ℂ) + 2 * (a : ℂ) * (n : ℂ) = ((1 + 2 * a * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hden, inv_pow, mul_inv_le_iff₀ (by positivity)]
  have hnn : 0 ≤ 2 * a * (n : ℝ) := by positivity
  nlinarith

/-- Universal Dirichlet form-norm control on `(ouDomain D.ha).prod (ouDomain D.ha)` in terms of
`‖u‖` and `‖D.linOp u‖`. -/
lemma formNormSq_le_of_coupledLin {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    (u : (ouDomain D.ha).prod (ouDomain D.ha)) :
    formNormSq D.ha (u : H2Space a).1 ≤
      16 * (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ +
        (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖) ^ 2 ∧
    formNormSq D.ha (u : H2Space a).2 ≤
      (‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖ +
        ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).K +
          (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) * ‖(u : H2Space a)‖) ^ 2 := by
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have h1_sec : (1 : ℂ) ∈ Sectorial.sector 0 (3 * Real.pi / 4) := by
    have h1 := SemigroupReal.add_one_mem_sector (SemigroupReal.freeOpLin_isSectorial D.ha D.hν1 D.hν2)
    simpa using h1
  have h1_free : (1 : ℂ) ∈ SemigroupReal.freeOpen :=
    SemigroupReal.sector_three_pi_div_four_subset_freeOpen h1_sec
  let u1 : ouDomain D.ha := ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩
  let u2 : ouDomain D.ha := ⟨(u : H2Space a).2, (Submodule.mem_prod.mp u.2).2⟩
  constructor
  · -- First component: `u1 = freeRes 1 (1 • u1 - freeOp u1) = ouRes 1 (H (1 • u1 - freeOp u1))`
    set w1 : HSpace a := (1 : ℂ) • (u1 : HSpace a) - SemigroupReal.freeOpLin D.ha D.hν1 D.hν2 u1
    have hu1_eq : SemigroupReal.freeRes D.ha D.hν1 D.hν2 1 w1 = (u1 : HSpace a) :=
      (SemigroupReal.freeRes_isResolventOn D.ha D.hν1 D.hν2).left 1 h1_free u1
    have hfree_def : SemigroupReal.freeRes D.ha D.hν1 D.hν2 1 w1 =
        SemigroupReal.ouRes D.ha 1
          (hermOp D.ha (Ring.inverse (1 + SemigroupReal.freeShiftOp D.ha D.hν1 D.hν2 1)) w1) := by
      simp only [SemigroupReal.freeRes, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    have hinv_le : ‖hermOp D.ha (Ring.inverse (1 + SemigroupReal.freeShiftOp D.ha D.hν1 D.hν2 1))‖ ≤ 4 :=
      (norm_hermOp_le D.ha _).trans
        (SemigroupReal.norm_inverse_one_add_le_four
          (SemigroupReal.norm_freeShiftOp_le_sector D.ha D.hν1 D.hν2 h1_sec))
    have hform := formNormSq_ouRes_one_le D.ha
      (hermOp D.ha (Ring.inverse (1 + SemigroupReal.freeShiftOp D.ha D.hν1 D.hν2 1)) w1)
    rw [← hfree_def, hu1_eq] at hform
    have hw1_le : ‖w1‖ ≤ ‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ +
        (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖ := by
      have hfree_eq : SemigroupReal.freeOpLin D.ha D.hν1 D.hν2 u1 =
          (D.linOp u).1 - (D.prof.Vm.op (u : H2Space a).1 + D.prof.Bm.op (u : H2Space a).2) := by
        have hlin1 : (D.linOp u).1 =
            SemigroupReal.freeOpLin D.ha D.hν1 D.hν2 u1 +
              (D.prof.Vm.op (u : H2Space a).1 + D.prof.Bm.op (u : H2Space a).2) := by
          change (SemigroupReal.freeOpLin D.ha D.hν1 D.hν2 u1 + D.prof.Vm.op (u : H2Space a).1) +
              D.prof.Bm.op (u : H2Space a).2 = _
          abel
        rw [hlin1, add_sub_cancel_right]
      have hw1_eq : w1 = (u : H2Space a).1 - (D.linOp u).1 +
          (D.prof.Vm.op (u : H2Space a).1 + D.prof.Bm.op (u : H2Space a).2) := by
        dsimp only [w1]; rw [one_smul, hfree_eq]; abel
      rw [hw1_eq]
      have hV : ‖(D.prof.Vm.op : HSpace a →L[ℂ] HSpace a) (u : H2Space a).1‖ ≤
          D.prof.Vm.K * ‖(u : H2Space a)‖ :=
        ((D.prof.Vm.op : HSpace a →L[ℂ] HSpace a).le_opNorm _).trans
          (mul_le_mul (D.prof.Vm.norm_op_le (μ := ouMeasure a)) (norm_fst_le _) (norm_nonneg _) D.prof.Vm.K0)
      have hB : ‖(D.prof.Bm.op : HSpace a →L[ℂ] HSpace a) (u : H2Space a).2‖ ≤
          D.prof.Bm.K * ‖(u : H2Space a)‖ :=
        ((D.prof.Bm.op : HSpace a →L[ℂ] HSpace a).le_opNorm _).trans
          (mul_le_mul (D.prof.Bm.norm_op_le (μ := ouMeasure a)) (norm_snd_le _) (norm_nonneg _) D.prof.Bm.K0)
      calc ‖(u : H2Space a).1 - (D.linOp u).1 + (D.prof.Vm.op (u : H2Space a).1 + D.prof.Bm.op (u : H2Space a).2)‖
          ≤ ‖(u : H2Space a).1 - (D.linOp u).1‖ + ‖D.prof.Vm.op (u : H2Space a).1 + D.prof.Bm.op (u : H2Space a).2‖ :=
            norm_add_le _ _
        _ ≤ (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖) +
            (‖D.prof.Vm.op (u : H2Space a).1‖ + ‖D.prof.Bm.op (u : H2Space a).2‖) :=
            add_le_add (norm_sub_le _ _) (norm_add_le _ _)
        _ ≤ ‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖ := by
            linarith
    have hnorm_H : ‖hermOp D.ha (Ring.inverse (1 + SemigroupReal.freeShiftOp D.ha D.hν1 D.hν2 1)) w1‖ ≤
        4 * (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖) :=
      ((hermOp D.ha _).le_opNorm w1).trans (mul_le_mul hinv_le hw1_le (norm_nonneg _) (by norm_num))
    calc formNormSq D.ha (u : H2Space a).1
        ≤ ‖hermOp D.ha (Ring.inverse (1 + SemigroupReal.freeShiftOp D.ha D.hν1 D.hν2 1)) w1‖ ^ 2 := hform
      _ ≤ (4 * (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_H 2
      _ = 16 * (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖) ^ 2 := by
          ring
  · -- Second component: `u2 = ouRes 1 (1 • u2 - ouGen u2)`
    set Cm := D.prof.Cm (ν := ν) (by linarith [D.hν1])
    set Rm := D.prof.Rm (ν := ν) (by linarith [D.hν1])
    set w2 : HSpace a := (1 : ℂ) • (u2 : HSpace a) - ouGenLin D.ha u2
    have hu2_eq : SemigroupReal.ouRes D.ha 1 w2 = (u2 : HSpace a) :=
      (SemigroupReal.ouRes_isResolventOn D.ha).left 1 h1_slit u2
    have hform := formNormSq_ouRes_one_le D.ha w2
    rw [hu2_eq] at hform
    have hw2_le : ‖w2‖ ≤ ‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖ +
        (Cm.K + Rm.K) * ‖(u : H2Space a)‖ := by
      have hou_eq : ouGenLin D.ha u2 =
          (D.linOp u).2 - (Cm.op (u : H2Space a).1 + Rm.op (u : H2Space a).2) := by
        have hlin2 : (D.linOp u).2 =
            ouGenLin D.ha u2 + (Cm.op (u : H2Space a).1 + Rm.op (u : H2Space a).2) := rfl
        rw [hlin2, add_sub_cancel_right]
      have hw2_eq : w2 = (u : H2Space a).2 - (D.linOp u).2 +
          (Cm.op (u : H2Space a).1 + Rm.op (u : H2Space a).2) := by
        dsimp only [w2]; rw [one_smul, hou_eq]; abel
      rw [hw2_eq]
      have hC : ‖(Cm.op : HSpace a →L[ℂ] HSpace a) (u : H2Space a).1‖ ≤ Cm.K * ‖(u : H2Space a)‖ :=
        ((Cm.op : HSpace a →L[ℂ] HSpace a).le_opNorm _).trans
          (mul_le_mul (Cm.norm_op_le (μ := ouMeasure a)) (norm_fst_le _) (norm_nonneg _) Cm.K0)
      have hR : ‖(Rm.op : HSpace a →L[ℂ] HSpace a) (u : H2Space a).2‖ ≤ Rm.K * ‖(u : H2Space a)‖ :=
        ((Rm.op : HSpace a →L[ℂ] HSpace a).le_opNorm _).trans
          (mul_le_mul (Rm.norm_op_le (μ := ouMeasure a)) (norm_snd_le _) (norm_nonneg _) Rm.K0)
      calc ‖(u : H2Space a).2 - (D.linOp u).2 + (Cm.op (u : H2Space a).1 + Rm.op (u : H2Space a).2)‖
          ≤ ‖(u : H2Space a).2 - (D.linOp u).2‖ + ‖Cm.op (u : H2Space a).1 + Rm.op (u : H2Space a).2‖ :=
            norm_add_le _ _
        _ ≤ (‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖) +
            (‖Cm.op (u : H2Space a).1‖ + ‖Rm.op (u : H2Space a).2‖) :=
            add_le_add (norm_sub_le _ _) (norm_add_le _ _)
        _ ≤ ‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖ + (Cm.K + Rm.K) * ‖(u : H2Space a)‖ := by linarith
    exact hform.trans (pow_le_pow_left₀ (norm_nonneg _) hw2_le 2)

/-! ### 3. Unconditional augmented resolvent formula and unstable Riesz projection identity -/

/-- **Unconditional Fourier-multiplier formula** (`fimiv7:identification`, Part 1c):
whenever `S.ellCLM (refColAt ν β a) = 1`, `z ∈ nonEig S.augLinOp`, and `z + P ≠ 0`,
`S.resB z (g, 0) = (R10.filterW ... z RAg, R10.filterK ... z RAg)` where
`RAg = (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a`. -/
lemma fiveMode_resB_formula {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (hFa_ell : S.ellCLM (refColAt ν β a) = 1)
    {z : ℂ} (hz : z ∈ nonEig S.augLinOp) (hzP : z + (refP ν β : ℂ) ≠ 0) (g : H2Space a) :
    let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
    S.resB z (g, 0) =
      (R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) z RAg,
       R10.filterK D.ha wPin (refP ν β) (profW' ν β) z RAg) := by
  intro RAg
  set W : H2Space a := (S.resB z (g, 0)).1
  set k : ℂ := (S.resB z (g, 0)).2
  have hmem := S.hresB.resolvent.mem z hz (g, 0)
  have hright := S.hresB.resolvent.right z hz (g, 0)
  -- Second component of `z • (W, k) - S.augLinOp ⟨(W, k), hmem⟩ = (g, 0)` is `z * k - P * ℓ W = 0`
  have h2 : z * k - (refP ν β : ℂ) * S.ellCLM W = 0 := by
    have := congrArg Prod.snd hright
    simpa [W, k, FiveModeData.augLinOp, SemigroupReal.augOp, SemigroupReal.frozenBComplex_apply] using this
  have hW_mem : W ∈ (ouDomain D.ha).prod (ouDomain D.ha) := (Submodule.mem_prod.mp hmem).1
  have hRAg_mem : RAg ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.add_mem _ hW_mem (Submodule.smul_mem _ k S.hFa_dom)
  have hRAg_form : RAg.2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hRAg_mem).2⟩
  have hpin_eq : R10.pinX D.ha wPin (refP ν β) (profW' ν β) RAg = S.ellCLM RAg :=
    R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hRAg_form
  have hℓW : S.ellCLM W = S.ellCLM RAg - k := by
    have h1 : W = RAg - k • refColAt ν β a := by dsimp only [RAg, W, k]; abel
    rw [h1, map_sub, map_smul, hFa_ell, smul_eq_mul, mul_one]
  have hk_eq : k = R10.filterK D.ha wPin (refP ν β) (profW' ν β) z RAg := by
    unfold R10.filterK
    rw [hpin_eq]
    rw [hℓW] at h2
    have h3 : (z + (refP ν β : ℂ)) * k = (refP ν β : ℂ) * S.ellCLM RAg := by linear_combination h2
    rw [div_mul_eq_mul_div, eq_div_iff hzP, mul_comm k]
    exact h3
  have hW_eq : W = R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) z RAg := by
    unfold R10.filterW
    rw [← hk_eq]; dsimp only [RAg, W, k]; abel
  exact Prod.ext hW_eq hk_eq

set_option maxHeartbeats 1200000 in
/-- Abstract-`S` core for `fiveMode_aug_rieszP_eq_projUnstable`, keeping `D` and `S` opaque to
avoid `whnf` unfolding `PF.five`. -/
private lemma aug_rieszP_eq_projUnstable_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hspec_half : ∀ (u : SemigroupReal.augDom D.ha) (z : ℂ),
      (u : AugSpace a) ≠ 0 → S.augLinOp u = z • (u : AugSpace a) → -(a / 32) ≤ z.re →
        ∃ j ∈ unstableModes, z = (S.eig j : ℂ))
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (hℓFa : S.ellCLM (refColAt ν β a) = 1) :
    ∃ (c₁ : ℂ) (r₁ : ℝ), 0 < r₁ ∧
      sphere c₁ r₁ ⊆ nonEig S.augLinOp ∧
      (∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp) ∧
      (∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp) ∧
      rieszP S.resB c₁ r₁ = S.projUnstable ∧
      (∀ j ∈ unstableModes, dist (S.eig j : ℂ) c₁ < r₁) ∧
      (∀ (x : AugSpace a) (t : ℝ), t ≠ 0 →
        S.splitKernel t x =
          KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁
            (fun j : {j : ModeIdx // j ∈ unstableModes} => S.eig j.1)
            (fun j : {j : ModeIdx // j ∈ unstableModes} =>
              (S.PsiAug j.1).smulRight (S.PhiAug j.1)) x t) := by
  -- Build a circle `C(c₁, r₁)` in `{Re z > 0}` enclosing all 3 positive unstable eigenvalues
  set m : ℝ := min (S.eig .frame1) (min (S.eig .frame2) (S.eig .fast))
  set M : ℝ := max (S.eig .frame1) (max (S.eig .frame2) (S.eig .fast))
  have hm_pos : 0 < m :=
    lt_min (S.heig_pos .frame1 (by simp [unstableModes]))
      (lt_min (S.heig_pos .frame2 (by simp [unstableModes]))
        (S.heig_pos .fast (by simp [unstableModes])))
  have hm_le_M : m ≤ M :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  set c₁ : ℂ := (((m / 2 + (M + 1)) / 2 : ℝ) : ℂ)
  set r₁ : ℝ := (M + 1 - m / 2) / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hdist_in : ∀ j ∈ unstableModes, dist (S.eig j : ℂ) c₁ < r₁ := by
    intro j hj
    have hlo : m ≤ S.eig j := by
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hhi : S.eig j ≤ M := by
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [dist_eq_norm, show (S.eig j : ℂ) - c₁ = (((S.eig j - (m / 2 + (M + 1)) / 2 : ℝ) : ℂ)) by
      dsimp only [c₁]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    dsimp only [r₁]
    constructor <;> linarith
  have hre_closedBall : ∀ z ∈ closedBall c₁ r₁, m / 2 ≤ z.re := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : |z.re - c₁.re| ≤ r₁ := by
      have := Complex.abs_re_le_norm (z - c₁)
      simpa using this.trans hz
    have hc1 : c₁.re = (m / 2 + (M + 1)) / 2 := by simp [c₁]
    rw [hc1] at h1
    dsimp only [r₁] at h1
    linarith [(abs_le.mp h1).1]
  have hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp := fun z hz u hu => by
    by_contra hu0
    have hre : -(a / 32) ≤ z.re := by
      have h1 := hre_closedBall z (sphere_subset_closedBall hz)
      linarith [D.ha]
    obtain ⟨j, hj, rfl⟩ := hspec_half u z hu0 hu hre
    have h1 := hdist_in j hj
    rw [mem_sphere] at hz
    linarith
  have hspec_out : ∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp := by
    intro z hz hdist u hu
    by_contra hu0
    have hre : -(a / 32) ≤ z.re := by linarith [D.ha]
    obtain ⟨j, hj, rfl⟩ := hspec_half u z hu0 hu hre
    linarith [hdist_in j hj]
  have himag : ∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp := by
    intro ω' u hu
    by_contra hu0
    have hre : -(a / 32) ≤ ((ω' : ℂ) * Complex.I).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
      linarith [D.ha]
    obtain ⟨j, hj, heq⟩ := hspec_half u _ hu0 hu hre
    have hre' := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.ofReal_re] at hre'
    linarith [S.heig_pos j hj]
  -- Extract compactness + holomorphy of `S.resB` on `nonEig S.augLinOp` from `augmented_isSectorial_nonEig`
  obtain ⟨RB', _, _, _, hSB', hcB', hdB', hUB'⟩ :=
    SemigroupReal.augmented_isSectorial_nonEig D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
      D.hres_open D.hres D.hres_cpt 0 S.centralRad (a : ℂ) S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩
      (refP ν β : ℂ)
  have hresB_eq : ∀ z ∈ nonEig S.augLinOp, S.resB z = RB' z := fun z hz =>
    ContinuousLinearMap.ext fun x => by
      have h1 := S.hresB.resolvent.right z hz x
      have h2 := hSB'.resolvent.left z hz ⟨S.resB z x, S.hresB.resolvent.mem z hz x⟩
      change RB' z (z • S.resB z x - S.augLinOp ⟨S.resB z x, S.hresB.resolvent.mem z hz x⟩) = S.resB z x at h2
      rw [h1] at h2
      exact h2.symm
  have hresB_diff : DifferentiableOn ℂ S.resB (nonEig S.augLinOp) :=
    hdB'.congr hresB_eq
  have hresB_cpt : ∀ z ∈ nonEig S.augLinOp, IsCompactOperator (S.resB z) := fun z hz => by
    rw [hresB_eq z hz]; exact hcB' z
  have hRc : ContinuousOn S.resB (sphere c₁ r₁) := hresB_diff.continuousOn.mono hcirc
  -- Prove `rieszP S.resB c₁ r₁ = S.projUnstable` via `RieszProj.exists_eigen_of_idem` on `Q = PiB - Pu`
  set PiB : AugSpace a →L[ℂ] AugSpace a := rieszP S.resB c₁ r₁
  set Pu : AugSpace a →L[ℂ] AugSpace a := S.projUnstable
  have hPiB_idem : PiB * PiB = PiB :=
    rieszP_idem S.hresB.resolvent S.hresB.open_U hresB_diff hr₁_pos hcirc
  have hPiB_cpt : IsCompactOperator PiB :=
    rieszP_compact S.hresB.resolvent hr₁_pos.le hcirc hRc
      (hcirc (circleMap_mem_sphere c₁ hr₁_pos.le 0))
      (hresB_cpt _ (hcirc (circleMap_mem_sphere c₁ hr₁_pos.le 0)))
  have hPiB_mem : ∀ x, PiB x ∈ SemigroupReal.augDom D.ha := fun x =>
    (rieszP_mem_T S.hresB.resolvent hr₁_pos.le hcirc hRc x).1
  have hPiB_comm : ∀ u : SemigroupReal.augDom D.ha,
      S.augLinOp ⟨PiB u, hPiB_mem u⟩ = PiB (S.augLinOp u) := fun u =>
    (rieszP_T_comm S.hresB.resolvent hr₁_pos.le hcirc hRc u).choose_spec
  have hPsi_Phi : ∀ j ∈ unstableModes, ∀ k ∈ unstableModes,
      S.PsiAug j (S.PhiAug k) = if j = k then 1 else 0 := by
    intro j hj k _
    rw [(hspec_unst j hj).2.2.2.1]
    change S.psi j ((S.phi k : H2Space a) - (S.kMode k : ℂ) • refColAt ν β a) +
        (S.kMode k : ℂ) * S.psi j (refColAt ν β a) = _
    rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel, S.hbiorth j k]
  have hPu_idem : Pu * Pu = Pu := ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Pu,
      FiveModeData.projUnstable, sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcoef : S.PsiAug j (∑ i ∈ unstableModes, S.PsiAug i x • S.PhiAug i) = S.PsiAug j x := by
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp only [hPsi_Phi j hj j hj, ↓reduceIte, mul_one]
      · intro i hi hij
        simp only [hPsi_Phi j hj i hi, Ne.symm hij, ↓reduceIte, mul_zero]
      · intro hnj; exact absurd hj hnj
    rw [hcoef]
  have hPiB_Phi : ∀ j ∈ unstableModes, PiB (S.PhiAug j) = S.PhiAug j := fun j hj =>
    rieszP_eigen_in S.hresB.resolvent hr₁_pos.le hcirc hRc
      ⟨S.PhiAug j, (hspec_unst j hj).1.choose⟩ (hspec_unst j hj).1.choose_spec (hdist_in j hj)
  have hPiB_Pu : PiB * Pu = Pu := ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Pu,
      FiveModeData.projUnstable, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j hj => by rw [hPiB_Phi j hj]
  have hPsi_PiB : ∀ j ∈ unstableModes, ∀ x, S.PsiAug j (PiB x) = S.PsiAug j x := by
    intro j hj x
    have hPsi_res : ∀ z ∈ sphere c₁ r₁,
        S.PsiAug j (S.resB z x) = (z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x := by
      intro z hz
      have hmem := S.hresB.resolvent.mem z (hcirc hz) x
      have hright := S.hresB.resolvent.right z (hcirc hz) x
      have h1 := congrArg (S.PsiAug j) hright
      rw [map_sub, map_smul, (hspec_unst j hj).2.1 ⟨S.resB z x, hmem⟩, smul_eq_mul, ← sub_mul] at h1
      have hne : z - (S.eig j : ℂ) ≠ 0 := by
        intro h0
        have heq : z = (S.eig j : ℂ) := sub_eq_zero.mp h0
        rw [heq, mem_sphere] at hz
        linarith [hdist_in j hj]
      exact (eq_inv_mul_iff_mul_eq₀ hne).mpr h1
    have hci : CircleIntegrable (fun z => (1 : ℂ) • S.resB z) c₁ r₁ :=
      cInt_integrable hr₁_pos.le hRc continuousOn_const
    have hci_x : CircleIntegrable (fun z => (1 : ℂ) • S.resB z x) c₁ r₁ :=
      ((hRc.clm_apply continuousOn_const).const_smul (1 : ℂ)).circleIntegrable hr₁_pos.le
    dsimp only [PiB]; unfold rieszP
    rw [smul_apply, cInt_apply hci x, map_smul, ← clm_circleIntegral (S.PsiAug j) hci_x]
    have hcongr : ∀ z ∈ sphere c₁ r₁,
        S.PsiAug j ((1 : ℂ) • S.resB z x) = (z - (S.eig j : ℂ))⁻¹ • S.PsiAug j x := fun z hz => by
      rw [one_smul, smul_eq_mul, hPsi_res z hz]
    rw [circleIntegral.integral_congr hr₁_pos.le hcongr, circleIntegral.integral_smul_const,
      circleIntegral_sub_inv_in (hdist_in j hj), smul_smul,
      inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hPu_PiB : Pu * PiB = Pu := ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Pu,
      FiveModeData.projUnstable, sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun j hj => by rw [hPsi_PiB j hj x]
  have hPu_mem : ∀ x, Pu x ∈ SemigroupReal.augDom D.ha := fun x => by
    dsimp only [Pu, FiveModeData.projUnstable]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (hspec_unst j hj).1.choose
  have hPu_comm : ∀ u : SemigroupReal.augDom D.ha,
      S.augLinOp ⟨Pu u, hPu_mem u⟩ = Pu (S.augLinOp u) := fun u => by
    have heq' : (⟨Pu u, hPu_mem u⟩ : SemigroupReal.augDom D.ha) =
        ∑ j ∈ unstableModes.attach, S.PsiAug j.1 u • ⟨S.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Pu, FiveModeData.projUnstable,
        sum_apply, ContinuousLinearMap.smulRight_apply]
      exact (Finset.sum_attach unstableModes (fun j => S.PsiAug j u • S.PhiAug j)).symm
    rw [heq', map_sum]
    simp only [map_smul, Pu, FiveModeData.projUnstable, sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [← Finset.sum_attach unstableModes (fun j => S.PsiAug j (S.augLinOp u) • S.PhiAug j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hspec_unst j.1 j.2).1.choose_spec, (hspec_unst j.1 j.2).2.1 u, smul_smul, mul_comm]
  have hPiB_eq_Pu : PiB = Pu := by
    set Q := PiB - Pu
    have hQQ : Q * Q = Q := by
      dsimp only [Q]
      rw [mul_sub, sub_mul, sub_mul, hPiB_idem, hPiB_Pu, hPu_PiB, hPu_idem]
      abel
    have hQ_cpt : IsCompactOperator Q := by
      have hQ_eq : Q = PiB * Q := by
        dsimp only [Q]; rw [mul_sub, hPiB_idem, hPiB_Pu]
      rw [hQ_eq]
      exact SemigroupReal.isCompactOperator_mul_of_left hPiB_cpt
    have hQ_fin : FiniteDimensional ℂ (LinearMap.range (Q : AugSpace a →ₗ[ℂ] AugSpace a)) :=
      finiteDimensional_range_of_compact_idem hQ_cpt hQQ
    have hQ_mem : ∀ x, Q x ∈ SemigroupReal.augDom D.ha := fun x =>
      Submodule.sub_mem _ (hPiB_mem x) (hPu_mem x)
    have hQ_comm : ∀ u : SemigroupReal.augDom D.ha,
        S.augLinOp ⟨Q u, hQ_mem u⟩ = Q (S.augLinOp u) := fun u => by
      have hsub : (⟨Q u, hQ_mem u⟩ : SemigroupReal.augDom D.ha) =
          ⟨PiB u, hPiB_mem u⟩ - ⟨Pu u, hPu_mem u⟩ := Subtype.ext rfl
      rw [hsub, map_sub, hPiB_comm u, hPu_comm u]; rfl
    have hQ0 : Q = 0 := by
      by_contra hQne
      obtain ⟨v, μ, hv0, hQv, hveig⟩ :=
        exists_eigen_of_idem (T := S.augLinOp) (P := Q) hQQ hQ_fin hQ_mem hQ_comm hQne
      have hPiv : PiB v = v := by
        have h1 : PiB (Q v) = Q v := by
          change (PiB * Q) v = Q v
          have : PiB * Q = Q := by dsimp only [Q]; rw [mul_sub, hPiB_idem, hPiB_Pu]
          rw [this]
        rwa [hQv] at h1
      have hPuv : Pu v = 0 := by
        have h1 : Pu (Q v) = 0 := by
          change (Pu * Q) v = 0
          have : Pu * Q = 0 := by dsimp only [Q]; rw [mul_sub, hPu_PiB, hPu_idem, sub_self]
          rw [this]; rfl
        rwa [hQv] at h1
      have hμ_in : μ ∈ ball c₁ r₁ := by
        by_contra hout
        rw [mem_ball, not_lt] at hout
        rcases eq_or_lt_of_le hout with heq | hgt
        · exact hv0 (hcirc (mem_sphere.mpr heq.symm) v hveig)
        · have := rieszP_eigen_out S.hresB.resolvent hr₁_pos.le hcirc hRc v hveig hgt
          rw [hPiv] at this
          exact hv0 this
      have hre : -(a / 32) ≤ μ.re := by
        have := hre_closedBall μ (ball_subset_closedBall hμ_in)
        linarith [D.ha]
      obtain ⟨j, hj, rfl⟩ := hspec_half v μ hv0 hveig hre
      -- `Pu v = 0` implies `S.PsiAug j v = 0`
      have hPsiv0 : S.PsiAug j v = 0 := by
        have h1 := congrArg (S.PsiAug j) hPuv
        simp only [map_zero, Pu, FiveModeData.projUnstable, sum_apply,
          ContinuousLinearMap.smulRight_apply, map_sum, map_smul] at h1
        rw [Finset.sum_eq_single j] at h1
        · simp only [hPsi_Phi j hj j hj, ↓reduceIte, smul_eq_mul, mul_one] at h1; exact h1
        · intro k hk hkj
          simp only [hPsi_Phi j hj k hk, Ne.symm hkj, ↓reduceIte, smul_eq_mul, mul_zero]
        · intro hnj; exact absurd hj hnj
      -- Write `v = (W, k)` and `R = W + k F_a`; then `D.linOp R = λ_j R` and `S.psi j R = 0`!
      set W : H2Space a := (v : AugSpace a).1
      set k : ℂ := (v : AugSpace a).2
      have hW_dom : W ∈ (ouDomain D.ha).prod (ouDomain D.ha) := (Submodule.mem_prod.mp v.2).1
      have hR_dom : W + k • refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
        Submodule.add_mem _ hW_dom (Submodule.smul_mem _ k S.hFa_dom)
      let R : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨W + k • refColAt ν β a, hR_dom⟩
      have hveig_app : S.augLinOp v =
          (S.artOp R - ((refP ν β : ℂ) * S.ellCLM W) • refColAt ν β a,
           (refP ν β : ℂ) * S.ellCLM W) := by
        show SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (refP ν β : ℂ) v = _
        rw [SemigroupReal.frozenBComplex_apply]
        rfl
      have hveig1 : S.artOp R - ((refP ν β : ℂ) * S.ellCLM W) • refColAt ν β a =
          (S.eig j : ℂ) • W := by
        have h1 := congrArg Prod.fst (hveig_app.symm.trans hveig)
        simpa only [W, Prod.smul_fst] using h1
      have hveig2 : (refP ν β : ℂ) * S.ellCLM W = (S.eig j : ℂ) * k := by
        have h1 := congrArg Prod.snd (hveig_app.symm.trans hveig)
        simpa only [k, Prod.smul_snd, smul_eq_mul] using h1
      have hArtR : S.artOp R = (S.eig j : ℂ) • (R : H2Space a) := by
        rw [hveig2] at hveig1
        have h1 : S.artOp R = (S.eig j : ℂ) • W + ((S.eig j : ℂ) * k) • refColAt ν β a :=
          eq_add_of_sub_eq hveig1
        rw [h1, smul_add, smul_smul]
      -- `S.projCentral R = 0` since `S.artOp` equals `-a` on `Range S.projCentral` and `S.eig j > 0 > -a`
      obtain ⟨hQR, hArtR_app⟩ := SemigroupReal.artificialLin_apply (coupled_isSectorial D)
        S.hcentralRad_pos S.hcentralCirc (a : ℂ) R
      have hArtR_eq : S.artOp R =
          D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQR⟩ -
            (a : ℂ) • rieszP D.res 0 S.centralRad (R : H2Space a) := hArtR_app
      have hPcR : S.projCentral R = 0 := by
        have hPidem : S.projCentral * S.projCentral = S.projCentral :=
          rieszP_idem D.hres D.hres_open D.hres_diff S.hcentralRad_pos S.hcentralCirc
        have hPP : S.projCentral (S.projCentral R) = S.projCentral R := by
          change (S.projCentral * S.projCentral) R = S.projCentral R; rw [hPidem]
        have hPL0 : S.projCentral (D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQR⟩) = 0 := by
          obtain ⟨hmem_comm, hcomm⟩ := rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc
            (D.hres_diff.continuousOn.mono S.hcentralCirc)
            ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQR⟩
          change rieszP D.res 0 S.centralRad (D.linOp _) = 0
          rw [← hcomm]
          have h0 : rieszP D.res 0 S.centralRad ((1 - rieszP D.res 0 S.centralRad) (R : H2Space a)) = 0 := by
            simp only [sub_apply, one_apply_eq_self, map_sub]
            exact sub_eq_zero.mpr hPP.symm
          have hsub0 : (⟨rieszP D.res 0 S.centralRad ((1 - rieszP D.res 0 S.centralRad) (R : H2Space a)), hmem_comm⟩ :
              (ouDomain D.ha).prod (ouDomain D.ha)) = 0 := Subtype.ext h0
          rw [hsub0, map_zero]
        have h1 : S.projCentral (S.artOp R) = -(a : ℂ) • S.projCentral R := by
          rw [hArtR_eq, map_sub, map_smul, hPL0, zero_sub, neg_smul]
          change -((a : ℂ) • S.projCentral (S.projCentral R)) = -((a : ℂ) • S.projCentral R)
          rw [hPP]
        rw [hArtR, map_smul] at h1
        have h2 : ((S.eig j : ℂ) + (a : ℂ)) • S.projCentral R = 0 := by
          rw [add_smul, h1, neg_smul, neg_add_cancel]
        have hne : (S.eig j : ℂ) + (a : ℂ) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
          linarith [S.heig_pos j hj, D.ha]
        exact (smul_eq_zero.mp h2).resolve_left hne
      have hLinR : D.linOp R = (S.eig j : ℂ) • (R : H2Space a) := by
        have h1 : S.artOp R = D.linOp R := by
          have hPcR' : rieszP D.res 0 S.centralRad (R : H2Space a) = 0 := hPcR
          have hQR_eq : (⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQR⟩ :
              (ouDomain D.ha).prod (ouDomain D.ha)) = R :=
            Subtype.ext (by simp only [sub_apply, one_apply_eq_self, hPcR', sub_zero])
          rw [hArtR_eq, hQR_eq, hPcR', smul_zero, sub_zero]
        rw [← h1, hArtR]
      -- Hence `R = rieszP D.res (S.eig j) (S.rad j) R = S.psi j R • S.phi j = S.PsiAug j v • S.phi j = 0`!
      have hR0 : (R : H2Space a) = 0 := by
        have h1 := rieszP_eigen_in D.hres (S.hrad_pos j).le (S.hcirc j)
          (D.hres_diff.continuousOn.mono (S.hcirc j)) R hLinR (by simp [S.hrad_pos j])
        rw [S.hpsi_riesz j R] at h1
        have hpsiR : S.psi j R = 0 := by
          have := (hspec_unst j hj).2.2.2.1 W k
          rw [show (W, k) = (v : AugSpace a) from Prod.mk.eta, hPsiv0] at this
          have h2 : S.psi j R = S.psi j W + k * S.psi j (refColAt ν β a) := by
            change S.psi j (W + k • refColAt ν β a) = _
            rw [map_add, map_smul, smul_eq_mul]
          rw [h2, ← this]
        rw [hpsiR, zero_smul] at h1
        exact h1.symm
      have hk0 : k = 0 := by
        have hℓW : S.ellCLM W = -k := by
          have h1 : W = -(k • refColAt ν β a) := eq_neg_of_add_eq_zero_left hR0
          rw [h1, map_neg, map_smul, hℓFa, smul_eq_mul, mul_one]
        rw [hℓW] at hveig2
        have h1 : ((S.eig j : ℂ) + (refP ν β : ℂ)) * k = 0 := by linear_combination -hveig2
        have hne : (S.eig j : ℂ) + (refP ν β : ℂ) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
          linarith [S.heig_pos j hj, S.hP_pos]
        exact (mul_eq_zero.mp h1).resolve_left hne
      have hW0 : W = 0 := by
        have h1 : W + k • refColAt ν β a = 0 := hR0
        rw [hk0, zero_smul, add_zero] at h1; exact h1
      exact hv0 (Prod.ext hW0 hk0)
    exact sub_eq_zero.mp hQ0
  refine ⟨c₁, r₁, hr₁_pos, hcirc, hspec_out, himag, hPiB_eq_Pu, hdist_in, fun x t ht => ?_⟩
  unfold FiveModeData.splitKernel KernelIdent.semigroupKernel
  by_cases hpos : 0 < t
  · simp only [hpos, ↓reduceIte, KernelIdent.semigroupKernelOp_pos _ _ _ _ _ _ _ hpos,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
    change Sectorial.semigroup S.resB S.ωB S.θB t (x - Pu x) =
      Sectorial.semigroup S.resB S.ωB S.θB t (x - PiB x)
    rw [hPiB_eq_Pu]
  · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
    simp only [hpos, hneg, ↓reduceIte, KernelIdent.semigroupKernelOp_neg _ _ _ _ _ _ _ hneg,
      neg_apply, sum_apply]
    refine congrArg Neg.neg ?_
    rw [← Finset.sum_coe_sort unstableModes]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((Real.exp (S.eig j.1 * t) : ℝ) : ℂ) • (S.PsiAug j.1 x • S.PhiAug j.1) =
      Real.exp (S.eig j.1 * t) • (S.PsiAug j.1 x • S.PhiAug j.1)
    rw [← Complex.coe_algebraMap, algebraMap_smul]

/-- **Unconditional unstable Riesz projection identity** for `S.augLinOp`:
for every `β ≥ max βspec βFa` (from `fimiv7_spectral_proved` and `refColAt_ouRep_and_ell_eq_one`),
there is a circle `C(c₁, r₁)` in `{Re z > 0}` enclosing the three positive unstable eigenvalues
such that:
1. `sphere c₁ r₁ ⊆ nonEig S.augLinOp` and all eigenvalues outside `B(c₁, r₁)` have `Re μ ≤ -(a/64)`;
2. the imaginary axis `(ω' : ℂ) * I` lies in `nonEig S.augLinOp`;
3. `rieszP S.resB c₁ r₁ = S.projUnstable` (hence `1 - rieszP S.resB c₁ r₁ = S.projStable`);
4. `S.splitKernel t x = KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁ lam Pj x t` for all `t ≠ 0`. -/
theorem fiveMode_aug_rieszP_eq_projUnstable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let S := PF.five β hβ
        ∃ (c₁ : ℂ) (r₁ : ℝ), 0 < r₁ ∧
          sphere c₁ r₁ ⊆ nonEig S.augLinOp ∧
          (∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp) ∧
          (∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp) ∧
          rieszP S.resB c₁ r₁ = S.projUnstable ∧
          (∀ j ∈ unstableModes, dist (S.eig j : ℂ) c₁ < r₁) ∧
          (∀ (x : AugSpace a) (t : ℝ), t ≠ 0 →
            S.splitKernel t x =
              KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁
                (fun j : {j : ModeIdx // j ∈ unstableModes} => S.eig j.1)
                (fun j : {j : ModeIdx // j ∈ unstableModes} =>
                  (S.PsiAug j.1).smulRight (S.PhiAug j.1)) x t) := by
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  refine ⟨max βspec βFa, le_trans hβspec_ge (le_max_left _ _), fun β hβ hβs => ?_⟩
  obtain ⟨hspec_half, _, _, hspec_unst⟩ := hspec β hβ (le_trans (le_max_left _ _) hβs)
  exact aug_rieszP_eq_projUnstable_of (PF.five β hβ) hspec_half hspec_unst
    (hFa_ell (PF.five β hβ) (le_trans (le_max_right _ _) hβs)).2.2.2

/-! ### 4. Literal `Need.*` propositions for uncounted Parts III–IV theorems on `PF` -/

namespace Need

/-- **Eigenvalue locations of `PF.five` (`frozenallv4:five`, paper lines 8925–8975)**:
for large `β`, `λ_s, λ_amp ∈ [-a/64, a/64]`, `λ_1 ∈ [0.9 a, 1.1 a]`, `λ_2 ∈ [1.8 a, 2.2 a]`,
and `λ_f ∈ [Ω₁ P², 2 Ω₁ P²]` for a fixed constant `Ω₁ > 0`. -/
def frozenallv4_eig_loc {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (Ω₁ β₀ : ℝ), 0 < Ω₁ ∧ βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ;
      -(a / 64) ≤ S.eig .weak ∧
      |S.eig .amp| ≤ a / 64 ∧
      (9 / 10 : ℝ) * a ≤ S.eig .frame1 ∧ S.eig .frame1 ≤ (11 / 10 : ℝ) * a ∧
      (18 / 10 : ℝ) * a ≤ S.eig .frame2 ∧ S.eig .frame2 ≤ (22 / 10 : ℝ) * a ∧
      Ω₁ * P ^ 2 ≤ S.eig .fast ∧ S.eig .fast ≤ 2 * Ω₁ * P ^ 2

/-- **Circle resolvent bounds around `λ₁, λ₂` (`prelowv4:theorem` + `fixedlowv4:resolvent`,
paper lines 26801–26806)**: on fixed circles `|ζ - λ_j| = ε a` (`0 < ε ≤ 1/4`) around
`j ∈ {frame1, frame2}`, `‖D.res ζ‖ ≤ N₀(a)` and the observed prepared resolvent satisfies
`‖Q_p R(ζ) g‖_{Y₀} + |ℓ R(ζ) g| ≤ N₀(a) P⁻¹ ‖g‖_𝒢`. -/
def prelowv4_circle_bounds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (ε : ℝ) (N₀ : PosPoly) (β₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 4 ∧ βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ frameModes,
        sphere (S.eig j : ℂ) (ε * a) ⊆ nonEig D.linOp ∧
        ∀ ζ ∈ sphere (S.eig j : ℂ) (ε * a),
          ‖D.res ζ‖ ≤ N₀.eval a ∧
          ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            Measurable gu → Measurable gv →
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g)‖ ≤
              N₀.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout gu gv

/-- **Fourier-inverted artificial filtered kernel (`artificialv4:fullkernel` +
`ambientkernelv4:filtered/rawprep/rawburn/k`, paper lines 26168–26176, 26755–26776)**:
there exist `σ > 0`, `N_pt : PosPoly`, `β₀ ≥ βmin`, and `∀ q : ℕ, ∃ Nq : PosPoly` such that for
every `β ≥ β₀` and every prepared input `g` (resp. burning input `h`), there exists an integrable
kernel `K : ℝ → AugSpace a`, continuous on `t ≠ 0`, with angular-frequency Fourier transform
`∫ e^{-i ξ t} K(t) dt = S.resB (i ξ) (g, 0)` (resp. `(burnSource ν D.prof h, 0)`), satisfying
the weighted exponential time-moment bounds in `𝒴` and `X²` and the pointwise `t = -τ < 0`
observed bound. -/
def artificialv4_fullkernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (Npt : PosPoly) (β₀ : ℝ), 0 < σ ∧ βmin ≤ β₀ ∧
    ∃ NqFam : ℕ → PosPoly,
      ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          ∃ K : ℝ → AugSpace a,
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (g, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / (P * a ^ q) * ng ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / (√P * a ^ q) * ng) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) * ng)) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          ∃ K : ℝ → AugSpace a,
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (src, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / a ^ q * ‖h‖ ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / a ^ q * ‖h‖) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖))

end Need

/-! ### 5. #37 Lemma `fimiv7:reduced` (`fimiv7_reduced_statement'`) -/

set_option maxHeartbeats 2400000 in
/-- Abstract-`D, S` core for #37 Lemma `fimiv7:reduced`, keeping `D` and `S` opaque so `whnf` never
unfolds `PF.coupled` / `PF.five`. -/
private lemma reduced_core_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {ε Ω₁ : ℝ} {N₀ : PosPoly} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (_hΩ₁ : 0 < Ω₁)
    (hΩP2_ge : 3 * a ≤ Ω₁ * (refP ν β) ^ 2)
    (hlamw : -(a / 64) ≤ S.eig .weak)
    (hlama : |S.eig .amp| ≤ a / 64)
    (hlam1_lo : (9 / 10 : ℝ) * a ≤ S.eig .frame1)
    (hlam1_hi : S.eig .frame1 ≤ (11 / 10 : ℝ) * a)
    (hlam2_lo : (18 / 10 : ℝ) * a ≤ S.eig .frame2)
    (hlam2_hi : S.eig .frame2 ≤ (22 / 10 : ℝ) * a)
    (hlamf_lo : Ω₁ * (refP ν β) ^ 2 ≤ S.eig .fast)
    (j : ModeIdx) (hj : j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx))
    (hS_r : sphere (S.eig j : ℂ) (ε * a) ⊆ nonEig D.linOp)
    (hbd_r : ∀ ζ ∈ sphere (S.eig j : ℂ) (ε * a),
      ‖D.res ζ‖ ≤ N₀.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        R10.y0Norm D.ha D.prof (refP ν β) C.M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) (D.res ζ g)) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (D.res ζ g)‖ ≤
          N₀.eval a * (refP ν β)⁻¹ * prepFnNorm a (refP ν β) C.H C.Jsp C.Kout gu gv) :
    let P := refP ν β
    let N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
    let Pij := rieszP D.res (S.eig j : ℂ) (S.rad j)
    let Qj := ContinuousLinearMap.id ℂ (H2Space a) - Pij
    ‖S.reducedRes j‖ ≤ N.eval a ∧
    (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
      let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes j g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j g)‖ ≤ N.eval a * P⁻¹ * ng ∧
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Pij g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (Pij g)‖ ≤ N.eval a * P⁻¹ * ng) ∧
    ∀ (z : ℂ), ‖z - (S.eig j : ℂ)‖ ≤ ε * a / 2 →
      z ∈ nonEig D.linOp →
      let Rred := D.res z * Qj
      ‖Rred‖ ≤ N.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Rred g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Rred g)‖ ≤ N.eval a * P⁻¹ * ng := by
  dsimp only
  set P := refP ν β
  set N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  set lam : ℂ := (S.eig j : ℂ)
  set r : ℝ := ε * a
  have hr_pos : 0 < r := mul_pos hε_pos ha_pos
  have hN₀_pos : 0 < N₀.eval a := N₀.eval_pos ha_pos.le
  have hRc_r : ContinuousOn D.res (sphere lam r) := D.hres_diff.continuousOn.mono hS_r
  -- Punctured closed disc `closedBall lam (max r (S.rad j)) \ {lam} ⊆ nonEig D.linOp`
  have hlamj_bounds : (9 / 10 : ℝ) * a ≤ S.eig j ∧ S.eig j ≤ (22 / 10 : ℝ) * a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨hlam1_lo, by linarith⟩
    · exact ⟨by linarith, hlam2_hi⟩
  have hrad_lt_sep : ∀ k : ModeIdx, k ≠ j → S.rad j < |S.eig j - S.eig k| := fun k hk => by
    have := S.hdisj j k hk.symm
    linarith [S.hrad_pos k]
  have hdisc_neig : ∀ R : ℝ,
      (∀ k : ModeIdx, k ≠ j → R < |S.eig j - S.eig k|) →
      R < S.eig j + a / 32 →
      closedBall lam R \ {lam} ⊆ nonEig D.linOp := by
    intro R hRsep hRre z hz u hu
    by_contra hu0
    have hz_cb : z ∈ closedBall lam R := hz.1
    have hz_ne : z ≠ lam := hz.2
    have hre : -(a / 32) ≤ z.re := by
      rw [mem_closedBall, dist_eq_norm] at hz_cb
      have h1 : |z.re - S.eig j| ≤ R := by
        have := Complex.abs_re_le_norm (z - lam)
        simpa only [lam, Complex.sub_re, Complex.ofReal_re] using this.trans hz_cb
      linarith [(abs_le.mp h1).1]
    obtain ⟨k, rfl⟩ := S.hspec_only u z hu0 hu hre
    have hkj : k ≠ j := fun h => hz_ne (by subst h; rfl)
    have h1 := hRsep k hkj
    rw [mem_closedBall, dist_eq_norm, show (S.eig k : ℂ) - lam = ((S.eig k - S.eig j : ℝ) : ℂ) by
      dsimp only [lam]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hz_cb
    linarith
  have hr_sep : ∀ k : ModeIdx, k ≠ j → r < |S.eig j - S.eig k| := by
    intro k hkj
    have hr_le : r ≤ a / 4 := by dsimp only [r]; nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    cases k with
    | weak =>
      have h1 : S.eig .weak < 0 := S.heig_weak_neg
      rw [abs_of_pos (by linarith)]; linarith
    | amp =>
      have h1 : S.eig .amp ≤ a / 64 := (abs_le.mp hlama).2
      rw [abs_of_pos (by linarith)]; linarith
    | frame1 =>
      rcases hj with rfl | rfl
      · exact absurd rfl hkj
      · rw [abs_of_pos (by linarith)]; linarith
    | frame2 =>
      rcases hj with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · exact absurd rfl hkj
    | fast =>
      rw [abs_of_neg (by linarith)]; linarith
  have hr_re : r < S.eig j + a / 32 := by dsimp only [r]; nlinarith
  have hrad_re : S.rad j < S.eig j + a / 32 := by
    have h1 := hrad_lt_sep .weak (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> decide)
    rw [abs_of_pos (by linarith [S.heig_weak_neg])] at h1
    linarith
  have hmax_disc : closedBall lam (max r (S.rad j)) \ {lam} ⊆ nonEig D.linOp :=
    hdisc_neig (max r (S.rad j))
      (fun k hk => max_lt (hr_sep k hk) (hrad_lt_sep k hk))
      (max_lt hr_re hrad_re)
  -- Annulus invariance: `Pij` and `S.reducedRes j` agree on `C(lam, r)` and `C(lam, S.rad j)`!
  have hPij_eq : rieszP D.res lam (S.rad j) = rieszP D.res lam r := by
    unfold rieszP; congr 1
    rcases le_total r (S.rad j) with hle | hle
    · refine cInt_annulus hr_pos hle D.hres_open ?_ D.hres_diff (differentiableOn_const (1 : ℂ))
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_right _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self hr_pos)
    · refine (cInt_annulus (S.hrad_pos j) hle D.hres_open ?_ D.hres_diff (differentiableOn_const (1 : ℂ))).symm
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_left _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self (S.hrad_pos j))
  have hRed_eq : S.reducedRes j =
      (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - lam)⁻¹) lam r := by
    unfold FiveModeData.reducedRes; congr 1
    have hdiff_inv : DifferentiableOn ℂ (fun ζ => (ζ - lam)⁻¹) (nonEig D.linOp) := by
      refine (differentiableOn_id.sub (differentiableOn_const lam)).inv fun ζ hζ => ?_
      intro h0
      have hzl : ζ = lam := sub_eq_zero.mp h0
      rw [hzl] at hζ
      exact fiveMode_phi_ne_zero S j (hζ (S.phi j) (S.hphi_eig j))
    rcases le_total r (S.rad j) with hle | hle
    · refine cInt_annulus hr_pos hle D.hres_open ?_ D.hres_diff hdiff_inv
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_right _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self hr_pos)
    · refine (cInt_annulus (S.hrad_pos j) hle D.hres_open ?_ D.hres_diff hdiff_inv).symm
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_left _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self (S.hrad_pos j))
  -- Universal contour representation for `z ∈ closedBall lam (r / 2) ∩ nonEig D.linOp`:
  -- `D.res z * (1 - Pij) = (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r`!
  have hRred_contour : ∀ z : ℂ, ‖z - lam‖ ≤ r / 2 → z ∈ nonEig D.linOp →
      D.res z * (ContinuousLinearMap.id ℂ (H2Space a) - rieszP D.res lam (S.rad j)) =
        (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r := by
    intro z hz_le hz_neig
    have hz_in : dist z lam < r := by rw [dist_eq_norm]; linarith
    have hζ_ne : ∀ ζ ∈ sphere lam r, ζ - z ≠ 0 := fun ζ hζ => by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      have h2 : r / 2 ≤ ‖ζ - z‖ := by
        have := norm_sub_norm_le (ζ - lam) (z - lam)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
    have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere lam r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hζ_ne
    -- Resolvent identity: `(ζ - z)⁻¹ • D.res ζ = (ζ - z)⁻¹ • D.res z - D.res ζ * D.res z`
    have hpt : ∀ ζ ∈ sphere lam r,
        (ζ - z)⁻¹ • D.res ζ = (ζ - z)⁻¹ • D.res z - D.res ζ * D.res z := by
      intro ζ hζ
      have hid := D.hres.identity (hS_r hζ) hz_neig
      -- `D.res ζ - D.res z = (z - ζ) • (D.res ζ * D.res z)`
      have h1 : (ζ - z) • (D.res ζ * D.res z) = D.res z - D.res ζ := by
        have hneg : (ζ - z) • (D.res ζ * D.res z) = -((z - ζ) • (D.res ζ * D.res z)) := by
          rw [show ζ - z = -(z - ζ) by ring]; exact neg_smul (z - ζ) (D.res ζ * D.res z)
        rw [hneg, ← hid, neg_sub]
      have h2 := congrArg (fun A : H2Space a →L[ℂ] H2Space a => (ζ - z)⁻¹ • A) h1
      rw [smul_smul, inv_mul_cancel₀ (hζ_ne ζ hζ), one_smul, smul_sub] at h2
      exact eq_sub_of_add_eq (by rw [h2]; abel)
    have hi1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res z) lam r :=
      (hinv_c.smul continuousOn_const).circleIntegrable hr_pos.le
    have hi2 : CircleIntegrable (fun ζ => D.res ζ * D.res z) lam r :=
      ((ContinuousLinearMap.mul ℂ (H2Space a →L[ℂ] H2Space a)).flip (D.res z)).continuous.comp_continuousOn hRc_r
        |>.circleIntegrable hr_pos.le
    have hcint : cInt D.res (fun ζ => (ζ - z)⁻¹) lam r =
        (2 * Real.pi * Complex.I) • D.res z - cInt D.res (fun _ => 1) lam r * D.res z := by
      unfold cInt
      rw [circleIntegral.integral_congr hr_pos.le hpt, circleIntegral.integral_sub hi1 hi2,
        circleIntegral.integral_smul_const, circleIntegral_sub_inv_in hz_in]
      congr 1
      have hiR : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ) lam r :=
        cInt_integrable hr_pos.le hRc_r continuousOn_const
      have hcomm := clm_circleIntegral
        ((ContinuousLinearMap.mul ℂ (H2Space a →L[ℂ] H2Space a)).flip (D.res z)) hiR
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', one_smul] at hcomm
      simpa only [one_smul] using hcomm
    rw [hcint, smul_sub, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul, hPij_eq,
      mul_sub, ← smul_mul_assoc]
    have hmul_id : D.res z * ContinuousLinearMap.id ℂ (H2Space a) = D.res z := rfl
    rw [hmul_id]
    show D.res z - D.res z * rieszP D.res lam r = D.res z - rieszP D.res lam r * D.res z
    rw [rieszP_comm D.hres hr_pos.le hS_r hRc_r hz_neig]
  -- Helper: bound `y0Norm (Q_p U) + ‖pinX U‖` for ANY Cauchy integral `U = (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r g`
  -- with `‖z - lam‖ ≤ r / 2`!
  let QpCLM : H2Space a →L[ℂ] H2Space a :=
    ContinuousLinearMap.id ℂ (H2Space a) - S.ellCLM.smulRight (refColAt ν β a)
  have hQp_eq : ∀ U : H2Space a, U.2 ∈ formDomain D.ha →
      R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) U = QpCLM U := fun U hU2 => by
    unfold R10.pinProj
    rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hU2]
    rfl
  have hQp_form : ∀ U : H2Space a, U ∈ (ouDomain D.ha).prod (ouDomain D.ha) →
      QpCLM U ∈ (ouDomain D.ha).prod (ouDomain D.ha) := fun U hU =>
    Submodule.sub_mem _ hU (Submodule.smul_mem _ _ S.hFa_dom)
  -- Uniform `formNormSq` bound for `QpCLM (D.res ζ g)` on `sphere lam r`
  have hform_Qp : ∀ g : H2Space a, ∃ MD1 MD2 : ℝ, 0 ≤ MD1 ∧ 0 ≤ MD2 ∧
      ∀ ζ ∈ sphere lam r,
        (QpCLM (D.res ζ g)).1 ∈ formDomain D.ha ∧ formNormSq D.ha (QpCLM (D.res ζ g)).1 ≤ MD1 ^ 2 ∧
        (QpCLM (D.res ζ g)).2 ∈ formDomain D.ha ∧ formNormSq D.ha (QpCLM (D.res ζ g)).2 ≤ MD2 ^ 2 := by
    intro g
    set K1 := D.prof.Vm.K + D.prof.Bm.K
    set K2 := (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K
    set Mζ := ‖lam‖ + r
    set B_res := N₀.eval a * ‖g‖
    set B_L := Mζ * B_res + ‖g‖
    have hFa_f1 : (refColAt ν β a).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).1⟩
    have hFa_f2 : (refColAt ν β a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).2⟩
    set B_ell := ‖S.ellCLM‖ * B_res
    set M1_R := 4 * (B_res + B_L + K1 * B_res)
    set M2_R := B_res + B_L + K2 * B_res
    set MD1 := √2 * (M1_R + B_ell * √(formNormSq D.ha (refColAt ν β a).1))
    set MD2 := √2 * (M2_R + B_ell * √(formNormSq D.ha (refColAt ν β a).2))
    have hMD1_nn : 0 ≤ MD1 := by
      have : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0
      positivity
    have hMD2_nn : 0 ≤ MD2 := by
      have : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
        (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      positivity
    refine ⟨MD1, MD2, hMD1_nn, hMD2_nn, fun ζ hζ => ?_⟩
    have hmem := D.hres.mem ζ (hS_r hζ) g
    have hqmem := hQp_form (D.res ζ g) hmem
    have hdom1 : (QpCLM (D.res ζ g)).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hqmem).1⟩
    have hdom2 : (QpCLM (D.res ζ g)).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hqmem).2⟩
    have hres_n : ‖D.res ζ g‖ ≤ B_res :=
      ((D.res ζ).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hbd_r ζ hζ).1 (norm_nonneg _))
    have hζ_n : ‖ζ‖ ≤ Mζ := by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      calc ‖ζ‖ = ‖(ζ - lam) + lam‖ := by ring_nf
        _ ≤ ‖ζ - lam‖ + ‖lam‖ := norm_add_le _ _
        _ = Mζ := by rw [h1]; ring
    have hL_n : ‖D.linOp ⟨D.res ζ g, hmem⟩‖ ≤ B_L := by
      have hright := D.hres.right ζ (hS_r hζ) g
      have heq : D.linOp ⟨D.res ζ g, hmem⟩ = ζ • D.res ζ g - g := by
        linear_combination (norm := module) (-1 : ℂ) • hright
      rw [heq]
      calc ‖ζ • D.res ζ g - g‖ ≤ ‖ζ • D.res ζ g‖ + ‖g‖ := norm_sub_le _ _
        _ = ‖ζ‖ * ‖D.res ζ g‖ + ‖g‖ := by rw [norm_smul]
        _ ≤ Mζ * B_res + ‖g‖ := add_le_add_left (mul_le_mul hζ_n hres_n (norm_nonneg _) (by positivity)) _
    obtain ⟨hf1, hf2⟩ := formNormSq_le_of_coupledLin D ⟨D.res ζ g, hmem⟩
    have hform_sub : ∀ {u v : HSpace a} (hu : u ∈ formDomain D.ha) (hv : v ∈ formDomain D.ha),
        formNormSq D.ha (u - v) ≤ 2 * (formNormSq D.ha u + formNormSq D.ha v) := fun {u v} hu hv => by
      have hsub : u - v ∈ formDomain D.ha := by
        rw [show u - v = u + (-1 : ℂ) • v by rw [neg_one_smul, sub_eq_add_neg]]
        exact add_mem_formDomain D.ha hu (smul_mem_formDomain D.ha (-1) hv)
      unfold formNormSq
      rw [← hu.tsum_add hv, ← tsum_mul_left]
      refine hsub.tsum_le_tsum (fun n => ?_) ((hu.add hv).mul_left 2)
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
      have hsq : ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2 ≤
          2 * (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
            ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2) := by
        have htri := norm_sub_le (((hermiteBasis D.ha).repr u : ℕ → ℂ) n)
          (((hermiteBasis D.ha).repr v : ℕ → ℂ) n)
        nlinarith [sq_nonneg (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ -
          ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖),
          norm_nonneg (((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n),
          norm_nonneg (((hermiteBasis D.ha).repr u : ℕ → ℂ) n),
          norm_nonneg (((hermiteBasis D.ha).repr v : ℕ → ℂ) n)]
      have hnn : 0 ≤ 2 * a * (n : ℝ) := by positivity
      calc 2 * a * ↑n * ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2
          ≤ 2 * a * ↑n * (2 * (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
              ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = 2 * (2 * a * ↑n * ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
              2 * a * ↑n * ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2) := by ring
    have hform_smul : ∀ (c : ℂ) {v : HSpace a}, formNormSq D.ha (c • v) = ‖c‖ ^ 2 * formNormSq D.ha v := by
      intro c v; unfold formNormSq; rw [← tsum_mul_left]
      congr 1; funext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
    have hRf1 : (D.res ζ g).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).1⟩
    have hRf2 : (D.res ζ g).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
    have hℓ_n : ‖S.ellCLM (D.res ζ g)‖ ≤ B_ell :=
      (S.ellCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hres_n (norm_nonneg _))
    have hf1_le : formNormSq D.ha (D.res ζ g).1 ≤ M1_R ^ 2 := by
      have hK1 : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0
      have hbase : ‖(D.res ζ g).1‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).1‖ + K1 * ‖D.res ζ g‖ ≤
          B_res + B_L + K1 * B_res :=
        add_le_add (add_le_add ((norm_fst_le _).trans hres_n) ((norm_fst_le _).trans hL_n))
          (mul_le_mul_of_nonneg_left hres_n hK1)
      calc formNormSq D.ha (D.res ζ g).1
          ≤ 16 * (‖(D.res ζ g).1‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).1‖ + K1 * ‖D.res ζ g‖) ^ 2 := hf1
        _ ≤ 16 * (B_res + B_L + K1 * B_res) ^ 2 := by gcongr
        _ = M1_R ^ 2 := by dsimp only [M1_R]; ring
    have hf2_le : formNormSq D.ha (D.res ζ g).2 ≤ M2_R ^ 2 := by
      have hK2 : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
        (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      have hbase : ‖(D.res ζ g).2‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).2‖ + K2 * ‖D.res ζ g‖ ≤
          B_res + B_L + K2 * B_res :=
        add_le_add (add_le_add ((norm_snd_le _).trans hres_n) ((norm_snd_le _).trans hL_n))
          (mul_le_mul_of_nonneg_left hres_n hK2)
      calc formNormSq D.ha (D.res ζ g).2
          ≤ (‖(D.res ζ g).2‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).2‖ + K2 * ‖D.res ζ g‖) ^ 2 := hf2
        _ ≤ M2_R ^ 2 := by gcongr
    have hfn_nn : ∀ v : HSpace a, 0 ≤ formNormSq D.ha v := fun v =>
      tsum_nonneg fun n => by positivity
    refine ⟨hdom1, ?_, hdom2, ?_⟩
    · have h1 := hform_sub hRf1 (smul_mem_formDomain D.ha (S.ellCLM (D.res ζ g)) hFa_f1)
      rw [hform_smul] at h1
      have hM1_nn : 0 ≤ M1_R := by
        have : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0; positivity
      have h2 : ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).1 ≤
          (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hfn_nn _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hℓ_n 2) (hfn_nn _)
      calc formNormSq D.ha (QpCLM (D.res ζ g)).1
          ≤ 2 * (formNormSq D.ha (D.res ζ g).1 + ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).1) := h1
        _ ≤ 2 * (M1_R ^ 2 + (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2) := by linarith
        _ ≤ 2 * (M1_R + B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2 := by
            have : 0 ≤ M1_R * (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) := by positivity
            nlinarith
        _ = MD1 ^ 2 := by dsimp only [MD1]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    · have h1 := hform_sub hRf2 (smul_mem_formDomain D.ha (S.ellCLM (D.res ζ g)) hFa_f2)
      rw [hform_smul] at h1
      have hM2_nn : 0 ≤ M2_R := by
        have : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
          (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0; positivity
      have h2 : ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).2 ≤
          (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hfn_nn _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hℓ_n 2) (hfn_nn _)
      calc formNormSq D.ha (QpCLM (D.res ζ g)).2
          ≤ 2 * (formNormSq D.ha (D.res ζ g).2 + ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).2) := h1
        _ ≤ 2 * (M2_R ^ 2 + (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2) := by linarith
        _ ≤ 2 * (M2_R + B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2 := by
            have : 0 ≤ M2_R * (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) := by positivity
            nlinarith
        _ = MD2 ^ 2 := by dsimp only [MD2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  -- Master contour estimate for `H(z) := (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r` when `‖z - lam‖ ≤ r / 2`!
  have hCauchy_master : ∀ (z : ℂ), ‖z - lam‖ ≤ r / 2 →
      let Hz := (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r
      ‖Hz‖ ≤ 2 * N₀.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 6 * N₀.eval a * P⁻¹ * ng := by
    intro z hz_le Hz
    have hζ_ge : ∀ ζ ∈ sphere lam r, r / 2 ≤ ‖ζ - z‖ := fun ζ hζ => by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      have := norm_sub_norm_le (ζ - lam) (z - lam)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hζ_ne : ∀ ζ ∈ sphere lam r, ζ - z ≠ 0 := fun ζ hζ =>
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hζ_ge ζ hζ))
    have hinv_le : ∀ ζ ∈ sphere lam r, ‖(ζ - z)⁻¹‖ ≤ 2 / r := fun ζ hζ => by
      rw [norm_inv, show (2 : ℝ) / r = (r / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (hζ_ge ζ hζ)
    have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere lam r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hζ_ne
    have hci_op : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res ζ) lam r :=
      cInt_integrable hr_pos.le hRc_r hinv_c
    have hnorm2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    refine ⟨?_, fun g gu gv hgu hgv h1g h2g => ?_⟩
    · -- Operator norm bound `‖Hz‖ ≤ 2 * N₀.eval a`
      have h1 : ∀ ζ ∈ sphere lam r, ‖(ζ - z)⁻¹ • D.res ζ‖ ≤ (2 / r) * N₀.eval a := fun ζ hζ => by
        rw [norm_smul]
        exact mul_le_mul (hinv_le ζ hζ) (hbd_r ζ hζ).1 (norm_nonneg _) (by positivity)
      have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le h1
      dsimp only [Hz]; unfold cInt
      rw [norm_smul, hnorm2pi]
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), (ζ - z)⁻¹ • D.res ζ‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * N₀.eval a)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * N₀.eval a := by field_simp [Real.pi_ne_zero, hr_pos.ne']
    · -- Observed bound: split into `stripSup`, `a^{-1/4} ‖√E ·‖`, and `‖pinX ·‖` (each ≤ `2 * M_obs`)
      dsimp only
      set ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      have hng_nn : 0 ≤ ng := by
        have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
        have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv h1g h2g
        have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
          add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
        have hpos : 0 < N₀.eval a * P⁻¹ := mul_pos hN₀_pos (inv_pos.mpr hP_pos)
        exact nonneg_of_mul_nonneg_right (h0.trans hb0) hpos
      set M_obs := N₀.eval a * P⁻¹ * ng
      have hM_nn : 0 ≤ M_obs := mul_nonneg (mul_nonneg hN₀_pos.le (inv_nonneg.mpr hP_pos.le)) hng_nn
      have hHz_dom : Hz g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
        have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
        obtain ⟨hmem, _⟩ := cInt_mem_T D.hres hr_pos.le (hS_r hζ0) hS_r hRc_r hinv_c g
        exact Submodule.smul_mem _ _ hmem
      have hHz_f2 : (Hz g).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hHz_dom).2⟩
      have hci_g : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res ζ g) lam r :=
        (hinv_c.smul (hRc_r.clm_apply continuousOn_const)).circleIntegrable hr_pos.le
      -- (1) `‖pinX (Hz g)‖ ≤ 2 * M_obs`
      have hbd_ell : ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 2 * M_obs := by
        rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hHz_f2]
        change ‖S.ellCLM (Hz g)‖ ≤ 2 * M_obs
        dsimp only [Hz]
        rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral S.ellCLM hci_g,
          norm_smul, hnorm2pi]
        have hpt_ell : ∀ ζ ∈ sphere lam r, ‖S.ellCLM ((ζ - z)⁻¹ • D.res ζ g)‖ ≤ (2 / r) * M_obs := fun ζ hζ => by
          rw [map_smul, norm_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have h1 : ‖S.ellCLM (D.res ζ g)‖ ≤ M_obs := by
            have hpin := (R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hζ_f2).symm
            change S.ellCLM (D.res ζ g) = R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g) at hpin
            rw [hpin]
            have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv h1g h2g
            linarith [R10.y0Norm_nonneg D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))]
          exact mul_le_mul (hinv_le ζ hζ) h1 (norm_nonneg _) (by positivity)
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt_ell
        calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), S.ellCLM ((ζ - z)⁻¹ • D.res ζ g)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * M_obs)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * M_obs := by field_simp [Real.pi_ne_zero, hr_pos.ne']
      -- (2) `a^{-1/4} ‖SE.op (Qp (Hz g)).1‖ ≤ 2 * M_obs`
      have hbd_SE : a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)).1‖ ≤ 2 * M_obs := by
        rw [hQp_eq (Hz g) hHz_f2]
        let L_SE : H2Space a →L[ℂ] HSpace a :=
          (D.prof.SE.op : HSpace a →L[ℂ] HSpace a).comp
            ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM)
        change a ^ (-(1 / 4 : ℝ)) * ‖L_SE (Hz g)‖ ≤ 2 * M_obs
        dsimp only [Hz]
        rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L_SE hci_g,
          norm_smul, hnorm2pi]
        have hpt_SE : ∀ ζ ∈ sphere lam r,
            ‖L_SE ((ζ - z)⁻¹ • D.res ζ g)‖ ≤ (2 / r) * (a ^ (1 / 4 : ℝ) * M_obs) := fun ζ hζ => by
          rw [map_smul, norm_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv h1g h2g
          have h1 : a ^ (-(1 / 4 : ℝ)) * ‖L_SE (D.res ζ g)‖ ≤ M_obs := by
            have hle1 := R10.weightedFuel_le_y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))
            rw [hQp_eq (D.res ζ g) hζ_f2] at hle1 hb
            change a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (QpCLM (D.res ζ g)).1‖ ≤ M_obs
            linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g))]
          have h2 : ‖L_SE (D.res ζ g)‖ ≤ a ^ (1 / 4 : ℝ) * M_obs := by
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le (1 / 4 : ℝ))
            rw [← mul_assoc, ← Real.rpow_add ha_pos, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul] at hmul
            exact hmul
          exact mul_le_mul (hinv_le ζ hζ) h2 (norm_nonneg _) (by positivity)
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt_SE
        have hpow : a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add ha_pos]; simp
        calc a ^ (-(1 / 4 : ℝ)) * ((2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), L_SE ((ζ - z)⁻¹ • D.res ζ g)‖)
            ≤ a ^ (-(1 / 4 : ℝ)) * ((2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * (a ^ (1 / 4 : ℝ) * M_obs)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
                (Real.rpow_nonneg ha_pos.le _)
          _ = (a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ)) * (2 * M_obs) := by
              field_simp [Real.pi_ne_zero, hr_pos.ne']
          _ = 2 * M_obs := by rw [hpow, one_mul]
      -- (3) `stripSup (Qp (Hz g)) ≤ 2 * M_obs` via `Wave2.ouRep_circleIntegral_comm`!
      have hbd_strip : R10.stripSup D.ha P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) ≤ 2 * M_obs := by
        rw [hQp_eq (Hz g) hHz_f2]
        obtain ⟨MD1, MD2, hMD1, hMD2, hMD⟩ := hform_Qp g
        let F1 : ℂ → HSpace a := fun w => (QpCLM (D.res (w + lam) g)).1
        let F2 : ℂ → HSpace a := fun w => (QpCLM (D.res (w + lam) g)).2
        have hshift_mem : ∀ w ∈ sphere (0 : ℂ) r, w + lam ∈ sphere lam r := fun w hw => by
          rw [mem_sphere_zero_iff_norm] at hw
          rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]; exact hw
        have hFc_pair : ContinuousOn (fun w : ℂ => QpCLM (D.res (w + lam) g)) (sphere (0 : ℂ) r) :=
          QpCLM.continuous.comp_continuousOn
            ((hRc_r.clm_apply continuousOn_const).comp
              (continuousOn_id.add continuousOn_const) hshift_mem)
        have hF1c : ContinuousOn F1 (sphere (0 : ℂ) r) := continuous_fst.comp_continuousOn hFc_pair
        have hF2c : ContinuousOn F2 (sphere (0 : ℂ) r) := continuous_snd.comp_continuousOn hFc_pair
        have hF1dom : ∀ w ∈ sphere (0 : ℂ) r, F1 w ∈ formDomain D.ha ∧ formNormSq D.ha (F1 w) ≤ MD1 ^ 2 :=
          fun w hw => ⟨(hMD _ (hshift_mem w hw)).1, (hMD _ (hshift_mem w hw)).2.1⟩
        have hF2dom : ∀ w ∈ sphere (0 : ℂ) r, F2 w ∈ formDomain D.ha ∧ formNormSq D.ha (F2 w) ≤ MD2 ^ 2 :=
          fun w hw => ⟨(hMD _ (hshift_mem w hw)).2.2.1, (hMD _ (hshift_mem w hw)).2.2.2⟩
        obtain ⟨_, _, hcomm1⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos hMD1 hF1c hF1dom (z := z - lam) hz_le
        obtain ⟨_, _, hcomm2⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos hMD2 hF2c hF2dom (z := z - lam) hz_le
        -- Match `(QpCLM (Hz g)).k` with `(2πi)⁻¹ • ∮_{C(0, r)} (w - (z - lam))⁻¹ • Fk w`
        have hQp_int1 : (QpCLM (Hz g)).1 =
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - (z - lam))⁻¹ • F1 w := by
          let L1 : H2Space a →L[ℂ] HSpace a :=
            (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM
          change L1 (Hz g) = _
          dsimp only [Hz]
          rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L1 hci_g]
          congr 1
          unfold circleIntegral
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
          have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
            rw [deriv_circleMap, deriv_circleMap]
          have h3 : circleMap (0 : ℂ) r θ - (z - lam) = circleMap lam r θ - z := by
            rw [← h1]; ring
          dsimp only [F1, L1]
          rw [h2, map_smul, h3, h1]; rfl
        have hQp_int2 : (QpCLM (Hz g)).2 =
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - (z - lam))⁻¹ • F2 w := by
          let L2 : H2Space a →L[ℂ] HSpace a :=
            (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).comp QpCLM
          change L2 (Hz g) = _
          dsimp only [Hz]
          rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L2 hci_g]
          congr 1
          unfold circleIntegral
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
          have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
            rw [deriv_circleMap, deriv_circleMap]
          have h3 : circleMap (0 : ℂ) r θ - (z - lam) = circleMap lam r θ - z := by
            rw [← h1]; ring
          dsimp only [F2, L2]
          rw [h2, map_smul, h3, h1]; rfl
        refine R10.stripSup_le (by positivity) fun x hx => ?_
        have hpt_bd : ∀ w ∈ sphere (0 : ℂ) r,
            ‖ouRep D.ha (F1 w) x‖ ≤ M_obs ∧ ‖ouRep D.ha (F2 w) x‖ ≤ M_obs := fun w hw => by
          have hζ := hshift_mem w hw
          have hmem := D.hres.mem (w + lam) (hS_r hζ) g
          have hqdom : R10.pairFormDomain D.ha (QpCLM (D.res (w + lam) g)) :=
            R10.pairFormDomain.of_ouDomain (hQp_form _ hmem)
          have hζ_f2 : (D.res (w + lam) g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
          have hb := (hbd_r _ hζ).2 g gu gv hgu hgv h1g h2g
          have hss : R10.stripSup D.ha P C.M (QpCLM (D.res (w + lam) g)) ≤ M_obs := by
            rw [← hQp_eq _ hζ_f2]
            have hle := R10.stripSup_le_y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (w + lam) g))
            linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res (w + lam) g))]
          exact ⟨(R10.norm_ouRep_fst_le_stripSup hP_pos hqdom hx).trans hss,
            (R10.norm_ouRep_snd_le_stripSup hP_pos hqdom hx).trans hss⟩
        rw [hQp_int1, hQp_int2]
        exact ⟨hcomm1 hx.1 fun w hw => (hpt_bd w hw).1, hcomm2 hx.1 fun w hw => (hpt_bd w hw).2⟩
      have htot : R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 6 * M_obs := by
        unfold R10.y0Norm; linarith only [hbd_strip, hbd_SE, hbd_ell]
      exact htot.trans (by dsimp only [M_obs]; ring_nf; exact le_rfl)
  -- Also bound `Pij = rieszP D.res lam r` (`‖Pij g‖_obs ≤ 3 * r * M_obs`) via `Wave2.ouRep_circleIntegral_comm`!
  -- Notice `Pij g = (2πi)⁻¹ • ∮_{C(0, r)} w⁻¹ • (w • D.res (w + lam) g) dw`!
  have hPij_obs : ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
      let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam (S.rad j) g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam (S.rad j) g)‖ ≤
        4 * r * N₀.eval a * P⁻¹ * ng := by
    intro g gu gv hgu hgv h1g h2g
    dsimp only
    set ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    have hng_nn : 0 ≤ ng := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    set M_obs := N₀.eval a * P⁻¹ * ng
    have hM_nn : 0 ≤ M_obs := mul_nonneg (mul_nonneg hN₀_pos.le (inv_nonneg.mpr hP_pos.le)) hng_nn
    rw [hPij_eq]
    have hP_dom : rieszP D.res lam r g ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      (rieszP_mem_T D.hres hr_pos.le hS_r hRc_r g).1
    have hP_f2 : (rieszP D.res lam r g).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hP_dom).2⟩
    have hci_1 : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ) lam r :=
      cInt_integrable hr_pos.le hRc_r continuousOn_const
    have hci_g : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ g) lam r :=
      ((hRc_r.clm_apply continuousOn_const).const_smul (1 : ℂ)).circleIntegrable hr_pos.le
    -- (1) `‖pinX (Pij g)‖ ≤ r * M_obs`
    have hnorm2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    have hbd_ell : ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam r g)‖ ≤ r * M_obs := by
      rw [R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hP_f2]
      change ‖S.ellCLM (rieszP D.res lam r g)‖ ≤ r * M_obs
      unfold rieszP
      rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral S.ellCLM hci_g,
        norm_smul, hnorm2pi]
      have hpt : ∀ ζ ∈ sphere lam r, ‖S.ellCLM ((1 : ℂ) • D.res ζ g)‖ ≤ M_obs := fun ζ hζ => by
        rw [one_smul]
        have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
          mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
        have hpin := (R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hζ_f2).symm
        change S.ellCLM (D.res ζ g) = R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g) at hpin
        rw [hpin]
        have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv h1g h2g
        linarith only [hb, R10.y0Norm_nonneg D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))]
      have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), S.ellCLM ((1 : ℂ) • D.res ζ g)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * M_obs) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = r * M_obs := by field_simp [Real.pi_ne_zero]
    -- (2) `a^{-1/4} ‖SE.op (Qp (Pij g)).1‖ ≤ r * M_obs`
    have hbd_SE : a ^ (-(1 / 4 : ℝ)) *
        ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)).1‖ ≤ r * M_obs := by
      rw [hQp_eq _ hP_f2]
      let L_SE : H2Space a →L[ℂ] HSpace a :=
        (D.prof.SE.op : HSpace a →L[ℂ] HSpace a).comp
          ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM)
      change a ^ (-(1 / 4 : ℝ)) * ‖L_SE (rieszP D.res lam r g)‖ ≤ r * M_obs
      have h1 : ‖L_SE (rieszP D.res lam r g)‖ ≤ r * (a ^ (1 / 4 : ℝ) * M_obs) := by
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L_SE hci_g,
          norm_smul, hnorm2pi]
        have hpt : ∀ ζ ∈ sphere lam r,
            ‖L_SE ((1 : ℂ) • D.res ζ g)‖ ≤ a ^ (1 / 4 : ℝ) * M_obs := fun ζ hζ => by
          rw [one_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv h1g h2g
          have hle1 := R10.weightedFuel_le_y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))
          rw [hQp_eq (D.res ζ g) hζ_f2] at hle1 hb
          have hle2 : a ^ (-(1 / 4 : ℝ)) * ‖L_SE (D.res ζ g)‖ ≤ M_obs := by
            change a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (QpCLM (D.res ζ g)).1‖ ≤ M_obs
            linarith only [hb, hle1, norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g))]
          have hmul := mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg ha_pos.le (1 / 4 : ℝ))
          rw [← mul_assoc, ← Real.rpow_add ha_pos, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring,
            Real.rpow_zero, one_mul] at hmul
          exact hmul
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt
        calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), L_SE ((1 : ℂ) • D.res ζ g)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (a ^ (1 / 4 : ℝ) * M_obs)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = r * (a ^ (1 / 4 : ℝ) * M_obs) := by field_simp [Real.pi_ne_zero]
      have hpow : a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add ha_pos]; simp
      calc a ^ (-(1 / 4 : ℝ)) * ‖L_SE (rieszP D.res lam r g)‖
          ≤ a ^ (-(1 / 4 : ℝ)) * (r * (a ^ (1 / 4 : ℝ) * M_obs)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le _)
        _ = (a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ)) * (r * M_obs) := by ring
        _ = r * M_obs := by rw [hpow, one_mul]
    -- (3) `stripSup (Qp (Pij g)) ≤ 2 * r * M_obs` via `Wave2.ouRep_circleIntegral_comm` on `w ↦ w • QpCLM (D.res (w + lam) g)` at `z = 0`!
    have hbd_strip : R10.stripSup D.ha P C.M
        (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)) ≤ 2 * r * M_obs := by
      rw [hQp_eq _ hP_f2]
      obtain ⟨MD1, MD2, hMD1, hMD2, hMD⟩ := hform_Qp g
      let F1 : ℂ → HSpace a := fun w => w • (QpCLM (D.res (w + lam) g)).1
      let F2 : ℂ → HSpace a := fun w => w • (QpCLM (D.res (w + lam) g)).2
      have hshift_mem : ∀ w ∈ sphere (0 : ℂ) r, w + lam ∈ sphere lam r := fun w hw => by
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]; exact hw
      have hFc_pair : ContinuousOn (fun w : ℂ => QpCLM (D.res (w + lam) g)) (sphere (0 : ℂ) r) :=
        QpCLM.continuous.comp_continuousOn
          ((hRc_r.clm_apply continuousOn_const).comp
            (continuousOn_id.add continuousOn_const) hshift_mem)
      have hF1c : ContinuousOn F1 (sphere (0 : ℂ) r) :=
        continuousOn_id.smul (continuous_fst.comp_continuousOn hFc_pair)
      have hF2c : ContinuousOn F2 (sphere (0 : ℂ) r) :=
        continuousOn_id.smul (continuous_snd.comp_continuousOn hFc_pair)
      have hform_smul : ∀ (c : ℂ) {v : HSpace a}, formNormSq D.ha (c • v) = ‖c‖ ^ 2 * formNormSq D.ha v := by
        intro c v; unfold formNormSq; rw [← tsum_mul_left]
        congr 1; funext n
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
      have hF1dom : ∀ w ∈ sphere (0 : ℂ) r, F1 w ∈ formDomain D.ha ∧ formNormSq D.ha (F1 w) ≤ (r * MD1) ^ 2 := by
        intro w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        obtain ⟨hd1, hle1, _, _⟩ := hMD _ (hshift_mem w hw)
        refine ⟨smul_mem_formDomain D.ha w hd1, ?_⟩
        calc formNormSq D.ha (F1 w) = r ^ 2 * formNormSq D.ha (QpCLM (D.res (w + lam) g)).1 := by
              dsimp only [F1]; rw [hform_smul, hwn]
          _ ≤ r ^ 2 * MD1 ^ 2 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg r)
          _ = (r * MD1) ^ 2 := by ring
      have hF2dom : ∀ w ∈ sphere (0 : ℂ) r, F2 w ∈ formDomain D.ha ∧ formNormSq D.ha (F2 w) ≤ (r * MD2) ^ 2 := by
        intro w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        obtain ⟨_, _, hd2, hle2⟩ := hMD _ (hshift_mem w hw)
        refine ⟨smul_mem_formDomain D.ha w hd2, ?_⟩
        calc formNormSq D.ha (F2 w) = r ^ 2 * formNormSq D.ha (QpCLM (D.res (w + lam) g)).2 := by
              dsimp only [F2]; rw [hform_smul, hwn]
          _ ≤ r ^ 2 * MD2 ^ 2 := mul_le_mul_of_nonneg_left hle2 (sq_nonneg r)
          _ = (r * MD2) ^ 2 := by ring
      obtain ⟨_, _, hcomm1⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos (mul_nonneg hr_pos.le hMD1)
        hF1c hF1dom (z := 0) (by rw [norm_zero]; positivity)
      obtain ⟨_, _, hcomm2⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos (mul_nonneg hr_pos.le hMD2)
        hF2c hF2dom (z := 0) (by rw [norm_zero]; positivity)
      have hQp_int1 : (QpCLM (rieszP D.res lam r g)).1 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - 0)⁻¹ • F1 w := by
        let L1 : H2Space a →L[ℂ] HSpace a :=
          (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM
        change L1 (rieszP D.res lam r g) = _
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L1 hci_g]
        congr 1
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
        have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
          rw [deriv_circleMap, deriv_circleMap]
        have hne : circleMap (0 : ℂ) r θ ≠ 0 := by
          have := norm_circleMap_zero r θ
          intro h0; rw [h0, norm_zero] at this; linarith [abs_of_pos hr_pos]
        dsimp only [F1, L1]
        rw [h2, sub_zero, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, one_smul, h1]; rfl
      have hQp_int2 : (QpCLM (rieszP D.res lam r g)).2 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - 0)⁻¹ • F2 w := by
        let L2 : H2Space a →L[ℂ] HSpace a :=
          (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).comp QpCLM
        change L2 (rieszP D.res lam r g) = _
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L2 hci_g]
        congr 1
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
        have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
          rw [deriv_circleMap, deriv_circleMap]
        have hne : circleMap (0 : ℂ) r θ ≠ 0 := by
          have := norm_circleMap_zero r θ
          intro h0; rw [h0, norm_zero] at this; linarith [abs_of_pos hr_pos]
        dsimp only [F2, L2]
        rw [h2, sub_zero, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, one_smul, h1]; rfl
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hpt_bd : ∀ w ∈ sphere (0 : ℂ) r,
          ‖ouRep D.ha (F1 w) x‖ ≤ r * M_obs ∧ ‖ouRep D.ha (F2 w) x‖ ≤ r * M_obs := fun w hw => by
        have hζ := hshift_mem w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        have hmem := D.hres.mem (w + lam) (hS_r hζ) g
        have hqdom : R10.pairFormDomain D.ha (QpCLM (D.res (w + lam) g)) :=
          R10.pairFormDomain.of_ouDomain (hQp_form _ hmem)
        have hζ_f2 : (D.res (w + lam) g).2 ∈ formDomain D.ha :=
          mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
        have hb := (hbd_r _ hζ).2 g gu gv hgu hgv h1g h2g
        have hss : R10.stripSup D.ha P C.M (QpCLM (D.res (w + lam) g)) ≤ M_obs := by
          rw [← hQp_eq _ hζ_f2]
          have hle := R10.stripSup_le_y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (w + lam) g))
          linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res (w + lam) g))]
        dsimp only [F1, F2]
        rw [ouRep_smul_of_mem D.ha w hqdom.1 (smul_mem_formDomain D.ha w hqdom.1) hx.1,
          ouRep_smul_of_mem D.ha w hqdom.2 (smul_mem_formDomain D.ha w hqdom.2) hx.1,
          norm_mul, norm_mul, hwn]
        exact ⟨mul_le_mul_of_nonneg_left ((R10.norm_ouRep_fst_le_stripSup hP_pos hqdom hx).trans hss) hr_pos.le,
          mul_le_mul_of_nonneg_left ((R10.norm_ouRep_snd_le_stripSup hP_pos hqdom hx).trans hss) hr_pos.le⟩
      rw [hQp_int1, hQp_int2]
      have h1 := hcomm1 hx.1 fun w hw => (hpt_bd w hw).1
      have h2 := hcomm2 hx.1 fun w hw => (hpt_bd w hw).2
      exact ⟨by linarith, by linarith⟩
    unfold R10.y0Norm
    have htot : R10.stripSup D.ha P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)) +
        a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)).1‖ +
        ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam r g)‖ ≤
        4 * r * M_obs := by linarith only [hbd_strip, hbd_SE, hbd_ell]
    exact htot.trans (by dsimp only [M_obs]; ring_nf; exact le_rfl)
  -- Now assemble all three conclusions of `fimiv7_reduced_statement'`!
  have hN_ge_6 : 6 * N₀.eval a ≤ N.eval a := by
    dsimp only [N]
    rw [PosPoly.eval_mul, PosPoly.eval_linear]
    nlinarith only [hN₀_pos, mul_pos hε_pos ha_pos]
  have hN_ge_4r : 4 * r * N₀.eval a ≤ N.eval a := by
    dsimp only [N, r]
    rw [PosPoly.eval_mul, PosPoly.eval_linear]
    nlinarith only [hN₀_pos, mul_pos hε_pos ha_pos]
  obtain ⟨hRed_op, hRed_obs⟩ := hCauchy_master lam (by rw [sub_self, norm_zero]; positivity)
  refine ⟨?_, fun g gu gv hgu hgv h1g h2g => ?_, fun z hz_le hz_neig => ?_⟩
  · rw [hRed_eq]
    exact hRed_op.trans (by linarith only [hN_ge_6, hN₀_pos])
  · have hng_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    have h1 := hRed_obs g gu gv hgu hgv h1g h2g
    have h2 := hPij_obs g gu gv hgu hgv h1g h2g
    rw [hRed_eq]
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_6 (inv_nonneg.mpr hP_pos.le)) hng_nn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_4r (inv_nonneg.mpr hP_pos.le)) hng_nn
  · obtain ⟨hz_op, hz_obs⟩ := hCauchy_master z hz_le
    rw [hRred_contour z hz_le hz_neig]
    refine ⟨hz_op.trans (by linarith only [hN_ge_6, hN₀_pos]), fun g gu gv hgu hgv h1g h2g => ?_⟩
    have hng_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    exact (hz_obs g gu gv hgu hgv h1g h2g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_6 (inv_nonneg.mpr hP_pos.le)) hng_nn)

/-- **#37 Lemma `fimiv7:reduced` (Observed reduced resolvent at `λ₁, λ₂`, paper line 26785).**
Proved from `Need.frozenallv4_eig_loc` and `Need.prelowv4_circle_bounds` via `reduced_core_of`
(`RieszProj.cInt_annulus`, resolvent-identity contour formula, `formNormSq_le_of_coupledLin`, and
`Wave2.ouRep_circleIntegral_comm`). -/
theorem fimiv7_reduced_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (heig : Need.frozenallv4_eig_loc PF)
    (hcirc_bd : Need.prelowv4_circle_bounds PF C) :
    fimiv7_reduced_statement' PF C := by
  obtain ⟨Ω₁, βe, hΩ₁, hβe_ge, hloc⟩ := heig
  obtain ⟨ε, N₀, βc, hε_pos, hε_le, hβc_ge, hcbd⟩ := hcirc_bd
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  set β_fast : ℝ := max 2 (3 / Ω₁ + 1)
  set βstar : ℝ := max (max βe βc) (max βF β_fast)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβe_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  set N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
  refine ⟨ε, N, βstar, hε_pos, hβstar_ge, fun β hβ hβs => ?_⟩
  have hβ_e : βe ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβ_c : βc ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβ_F : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβ_fast : β_fast ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  have hFs := hF β hβ_F ν hν
  have ha_ge : 50000 ≤ refA ν β := hFs.1
  have hP_ge_β : β ≤ refP ν β := hFs.2.2.2.2.1
  have ha_le_P : refA ν β ≤ refP ν β := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h3 := lt_exp_half_of_ge (by linarith : 10 ≤ refA ν β)
    linarith
  have hΩP2_ge : 3 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 := by
    have hP_ge : 3 / Ω₁ + 1 ≤ refP ν β := le_trans (le_trans (le_max_right _ _) hβ_fast) hP_ge_β
    have hΩP : 3 ≤ Ω₁ * refP ν β := by
      have := mul_le_mul_of_nonneg_left hP_ge hΩ₁.le
      rw [mul_add, mul_div_cancel₀ _ hΩ₁.ne'] at this
      linarith
    nlinarith
  obtain ⟨hlamw, hlama, hlam1_lo, hlam1_hi, hlam2_lo, hlam2_hi, hlamf_lo, _⟩ := hloc β hβ hβ_e
  dsimp only
  intro j hj
  obtain ⟨hS_r, hbd_r⟩ := hcbd β hβ hβ_c j hj
  exact reduced_core_of (PF.five β hβ) C hε_pos hε_le hΩ₁ hΩP2_ge hlamw hlama
    hlam1_lo hlam1_hi hlam2_lo hlam2_hi hlamf_lo j hj hS_r hbd_r

/-! ### 6. #30 Lemma `fimiv7:identification` (uniform `_full` and primed `'`) -/

/-- **Uniform-in-`β` version of #30 Lemma `fimiv7:identification` (paper line 26165)**:
places `∀ q : ℕ, ∃ Nq : PosPoly` BEFORE `∀ β ≥ βstar`, matching the paper's uniform polynomial
quantification. -/
def fimiv7_identification_statement_full {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ (ξ : ℝ) (g : H2Space a),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
        S.resB z (g, 0) =
          (R10.filterW D.ha wPin P (profW' ν β) (refColAt ν β a) z RAg,
           R10.filterK D.ha wPin P (profW' ν β) z RAg)) ∧
      (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
        if 0 < t then (Real.exp (-(P * t)) : ℂ) • (-(refColAt ν β a), 1) else 0)) ∧
    (∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / (P * a ^ q) * ng ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / (√P * a ^ q) * ng) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / a ^ q * ‖h‖ ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / a ^ q * ‖h‖))

/-- Abstract-`S` core for Parts 1 & 3 of #30 (`fimiv7:identification`), keeping `D` and `S` opaque. -/
private lemma ident_parts13_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {c₁ : ℂ} {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp)
    (hspec_out : ∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp)
    (hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (hsplit_eq : ∀ (x : AugSpace a) (t : ℝ), t ≠ 0 →
      S.splitKernel t x =
        KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁
          (fun j : {j : ModeIdx // j ∈ unstableModes} => S.eig j.1)
          (fun j : {j : ModeIdx // j ∈ unstableModes} =>
            (S.PsiAug j.1).smulRight (S.PhiAug j.1)) x t)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), 1) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), 1), hdomF⟩ = -(refP ν β : ℂ) • (-(refColAt ν β a), 1))
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (hℓFa : S.ellCLM (refColAt ν β a) = 1) :
    (∀ (ξ : ℝ) (g : H2Space a),
      let z : ℂ := Complex.I * (ξ : ℂ)
      Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
      (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
      S.resB z (g, 0) =
        let RAg := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        (R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) z RAg,
         R10.filterK D.ha wPin (refP ν β) (profW' ν β) z RAg)) ∧
    (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
      if 0 < t then (Real.exp (-(refP ν β * t)) : ℂ) • (-(refColAt ν β a), 1) else 0) := by
  let ι := {j : ModeIdx // j ∈ unstableModes}
  let lam : ι → ℝ := fun j => S.eig j.1
  let Pj : ι → AugSpace a →L[ℂ] AugSpace a := fun j => (S.PsiAug j.1).smulRight (S.PhiAug j.1)
  have hlam_pos : ∀ j : ι, 0 < lam j := fun j => S.heig_pos j.1 j.2
  have hsum : rieszP S.resB c₁ r₁ = ∑ j : ι, Pj j := by
    rw [hPiB_eq]; unfold FiveModeData.projUnstable
    exact (Finset.sum_coe_sort unstableModes (fun j => (S.PsiAug j).smulRight (S.PhiAug j))).symm
  have heig_P : ∀ (j : ι) (y : AugSpace a), ∃ h : Pj j y ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨Pj j y, h⟩ = (lam j : ℂ) • Pj j y := fun j y => by
    have hdom := Submodule.smul_mem _ (S.PsiAug j.1 y) (hspec_unst j.1 j.2).1.choose
    refine ⟨hdom, ?_⟩
    have heq : (⟨Pj j y, hdom⟩ : SemigroupReal.augDom D.ha) =
        S.PsiAug j.1 y • ⟨S.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩ := Subtype.ext rfl
    rw [heq, map_smul, (hspec_unst j.1 j.2).1.choose_spec, smul_comm]; rfl
  constructor
  · intro ξ g
    set z : ℂ := Complex.I * (ξ : ℂ)
    have hz_eq : z = (ξ : ℂ) * Complex.I := mul_comm _ _
    have hz_neig : z ∈ nonEig S.augLinOp := by rw [hz_eq]; exact himag ξ
    have hzP : z + (refP ν β : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, zero_add, Complex.zero_re] at this
      linarith [S.hP_pos]
    have hint_sg := KernelIdent.integrable_semigroupKernel S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) hlam_pos Pj (g, 0)
    have hae_eq : (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) =ᵐ[volume]
        (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) •
          KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁ lam Pj (g, 0) t) := by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      rw [hsplit_eq (g, 0) t ht, hz_eq]
      congr 2; ring
    have hint_exp : Integrable (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) •
        KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁ lam Pj (g, 0) t) := by
      have hcont_exp : Continuous (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I))) :=
        Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
      refine hint_sg.norm.mono'
        (hcont_exp.aestronglyMeasurable.smul hint_sg.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]; simp
    have hres_P : ∀ j : ι, S.resB ((ξ : ℂ) * Complex.I) * Pj j =
        ((ξ : ℂ) * Complex.I - (lam j : ℂ))⁻¹ • Pj j := fun j => by
      refine KernelIdent.resolvent_comp_of_eigen S.hresB.resolvent (heig_P j) (himag ξ) ?_
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.ofReal_re] at this
      linarith [hlam_pos j]
    refine ⟨hint_exp.congr hae_eq.symm, ?_, fiveMode_resB_formula S hℓFa hz_neig hzP g⟩
    have hf := KernelIdent.fourier_semigroupKernel S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) hlam_pos hsum (himag ξ) hres_P (g, 0)
    exact (integral_congr_ae hae_eq).trans (hf.trans (by rw [← hz_eq]))
  · intro t
    have hPsi_zero : ∀ j ∈ unstableModes, S.PsiAug j (-(refColAt ν β a), 1) = 0 := fun j hj => by
      rw [(hspec_unst j hj).2.2.2.1, map_neg, one_mul, neg_add_cancel]
    have hPst : S.projStable (-(refColAt ν β a), 1) = (-(refColAt ν β a), 1) := by
      unfold FiveModeData.projStable FiveModeData.projUnstable
      simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      have hsum0 : ∑ j ∈ unstableModes, S.PsiAug j (-(refColAt ν β a), 1) • S.PhiAug j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hPsi_zero j hj, zero_smul]
      rw [hsum0, sub_zero]
    unfold FiveModeData.splitKernel
    by_cases hpos : 0 < t
    · simp only [hpos, ↓reduceIte, hPst]
      obtain ⟨hdomF, heigF⟩ := hFa_eig
      have hDense : Dense ((SemigroupReal.augDom D.ha : Submodule ℂ (AugSpace a)) : Set (AugSpace a)) :=
        SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
      have heigF' : S.augLinOp ⟨(-(refColAt ν β a), 1), hdomF⟩ = ((-refP ν β : ℝ) : ℂ) • (-(refColAt ν β a), 1) := by
        rw [Complex.ofReal_neg]; exact heigF
      have hsg := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense
        ⟨(-(refColAt ν β a), 1), hdomF⟩ hpos.le heigF'
      change Sectorial.semigroup S.resB S.ωB S.θB t (-(refColAt ν β a), 1) = _
      rw [hsg, ← Complex.coe_algebraMap, algebraMap_smul]
      congr 2; ring
    · simp only [hpos, ↓reduceIte]
      split_ifs
      · have hsum0 : ∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) •
            (S.PsiAug j (-(refColAt ν β a), 1) • S.PhiAug j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hPsi_zero j hj, zero_smul, smul_zero]
        rw [hsum0, neg_zero]
      · rfl

set_option maxHeartbeats 1200000 in
/-- **Pointwise `t = -τ < 0` kernel identification & bound** (shared core for #30 and #36):
uses `fiveMode_aug_rieszP_eq_projUnstable` and `KernelIdent.kernel_ident_of_eigen` to identify
the Track A Fourier kernel `K` of `Need.artificialv4_fullkernel` with `S.splitKernel` at EVERY
`t ≠ 0` (and a.e.), transferring both the weighted moment bounds and the pointwise `t < 0`
observed bound. -/
theorem fimiv7_identification_and_pointwise_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : Need.artificialv4_fullkernel PF C) :
    fimiv7_identification_statement_full PF C ∧
    ∃ (σ : ℝ) (Npt : PosPoly) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          ∀ τ > 0, S.augYNorm C.M (S.splitKernel (-τ) (g, 0)) ≤
            Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) *
              prepFnNorm a P C.H C.Jsp C.Kout gu gv) ∧
        (∀ (h : HSpace a) (τ : ℝ), 0 < τ →
          S.augYNorm C.M (S.splitKernel (-τ) (R10.burnSource ν D.prof h, 0)) ≤
            Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖) := by
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βrp, hβrp_ge, hrp⟩ := fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨σ, Npt, β₀, hσ_pos, hβ₀_ge, NqFam, hK_art⟩ := hArt
  set βstar : ℝ := max (max βspec βrp) (max βFa β₀)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβ₀_ge (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Common identification helper for any `β ≥ βstar` and `x : AugSpace a`
  have hident : ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (x : AugSpace a) (K : ℝ → AugSpace a),
        Integrable K →
        (∀ t ≠ 0, ContinuousAt K t) →
        (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
          S.resB ((ω' : ℂ) * Complex.I) x) →
        (∀ t ≠ 0, K t = S.splitKernel t x) ∧ K =ᵐ[volume] (fun t => S.splitKernel t x) := by
    intro β hβ hβs a D S x K hK hKcont hKF
    have hβ_spec : βspec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
    have hβ_rp : βrp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
    obtain ⟨_, _, _, hspec_unst⟩ := hspec β hβ hβ_spec
    obtain ⟨c₁, r₁, hr₁_pos, hcirc, hspec_out, himag, hPiB_eq, _, hsplit_eq⟩ := hrp β hβ hβ_rp
    let ι := {j : ModeIdx // j ∈ unstableModes}
    let lam : ι → ℝ := fun j => S.eig j.1
    let Pj : ι → AugSpace a →L[ℂ] AugSpace a := fun j => (S.PsiAug j.1).smulRight (S.PhiAug j.1)
    have hsum : rieszP S.resB c₁ r₁ = ∑ j : ι, Pj j := by
      rw [hPiB_eq]; unfold FiveModeData.projUnstable
      exact (Finset.sum_coe_sort unstableModes (fun j => (S.PsiAug j).smulRight (S.PhiAug j))).symm
    have heig_P : ∀ (j : ι) (y : AugSpace a), ∃ h : Pj j y ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨Pj j y, h⟩ = (lam j : ℂ) • Pj j y := fun j y => by
      have hdom := Submodule.smul_mem _ (S.PsiAug j.1 y) (hspec_unst j.1 j.2).1.choose
      refine ⟨hdom, ?_⟩
      have heq : (⟨Pj j y, hdom⟩ : SemigroupReal.augDom D.ha) =
          S.PsiAug j.1 y • ⟨S.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩ := Subtype.ext rfl
      rw [heq, map_smul, (hspec_unst j.1 j.2).1.choose_spec, smul_comm]; rfl
    obtain ⟨hae, hpos, hneg⟩ := KernelIdent.kernel_ident_of_eigen S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) himag (fun j => S.heig_pos j.1 j.2) hsum heig_P x hK hKF
    have hpt : ∀ t ≠ 0, K t = S.splitKernel t x := fun t ht => by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [hneg t hlt (hKcont t ht)]
        unfold FiveModeData.splitKernel
        simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
        refine congrArg Neg.neg ?_
        rw [← Finset.sum_coe_sort unstableModes]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Pj, lam]
        rw [ContinuousLinearMap.smulRight_apply]
        have hsm : (Real.exp (S.eig j.1 * t) : ℂ) • (S.PsiAug j.1 x • S.PhiAug j.1) =
            Real.exp (S.eig j.1 * t) • (S.PsiAug j.1 x • S.PhiAug j.1) := by
          rw [← Complex.coe_algebraMap, algebraMap_smul]
        exact hsm.symm
      · rw [hpos t hgt (hKcont t ht)]
        unfold FiveModeData.splitKernel FiveModeData.augSemigroup FiveModeData.projStable
        simp only [hgt, ↓reduceIte]
        rw [hPiB_eq]; rfl
    have hae_split : K =ᵐ[volume] (fun t => S.splitKernel t x) := by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      exact hpt t ht
    exact ⟨hpt, hae_split⟩
  refine ⟨⟨σ, βstar, hσ_pos, hβstar_ge, fun β hβ hβs => ?_, fun q => ⟨NqFam q, fun β hβ hβs => ?_⟩⟩,
    ⟨σ, Npt, βstar, hσ_pos, hβstar_ge, fun β hβ hβs => ?_⟩⟩
  · -- Parts 1 & 3 (100% unconditional via `ident_parts13_of`)
    have hβ_spec : βspec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
    have hβ_rp : βrp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
    have hβ_Fa : βFa ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
    obtain ⟨_, hFa_eig, _, hspec_unst⟩ := hspec β hβ hβ_spec
    obtain ⟨c₁, r₁, hr₁_pos, hcirc, hspec_out, himag, hPiB_eq, _, hsplit_eq⟩ := hrp β hβ hβ_rp
    exact ident_parts13_of (PF.five β hβ) hr₁_pos hcirc hspec_out himag hPiB_eq hsplit_eq
      hFa_eig hspec_unst (hFa_ell (PF.five β hβ) hβ_Fa).2.2.2
  · -- Part 2 (uniform `∀ q, ∃ Nq` moment bounds transferred via `hident`)
    have hβ_0 : β₀ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
    obtain ⟨hK_prep, hK_burn⟩ := hK_art β hβ hβ_0
    constructor
    · intro g gu gv hgu hgv h1g h2g
      obtain ⟨K, hK, hKcont, hKF, hKmom, _⟩ := hK_prep g gu gv hgu hgv h1g h2g
      obtain ⟨_, hae⟩ := hident β hβ hβs (g, 0) K hK hKcont hKF
      obtain ⟨hiY, hiX, hbY, hbX⟩ := hKmom q
      have haeY : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M (K t)) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M ((PF.five β hβ).splitKernel t (g, 0))) := by
        filter_upwards [hae] with t ht; rw [ht]
      have haeX : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) * ‖(K t).1‖) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            ‖((PF.five β hβ).splitKernel t (g, 0)).1‖) := by
        filter_upwards [hae] with t ht; rw [ht]
      exact ⟨hiY.congr haeY, hiX.congr haeX,
        by rwa [← integral_congr_ae haeY], by rwa [← integral_congr_ae haeX]⟩
    · intro h
      obtain ⟨K, hK, hKcont, hKF, hKmom, _⟩ := hK_burn h
      obtain ⟨_, hae⟩ := hident β hβ hβs (R10.burnSource ν (PF.coupled β hβ).prof h, 0) K hK hKcont hKF
      obtain ⟨hiY, hiX, hbY, hbX⟩ := hKmom q
      have haeY : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M (K t)) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M ((PF.five β hβ).splitKernel t
              (R10.burnSource ν (PF.coupled β hβ).prof h, 0))) := by
        filter_upwards [hae] with t ht; rw [ht]
      have haeX : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) * ‖(K t).1‖) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            ‖((PF.five β hβ).splitKernel t (R10.burnSource ν (PF.coupled β hβ).prof h, 0)).1‖) := by
        filter_upwards [hae] with t ht; rw [ht]
      exact ⟨hiY.congr haeY, hiX.congr haeX,
        by rwa [← integral_congr_ae haeY], by rwa [← integral_congr_ae haeX]⟩
  · -- Pointwise `t = -τ < 0` bound transferred at EVERY `τ > 0` via `hident`!
    have hβ_0 : β₀ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
    obtain ⟨hK_prep, hK_burn⟩ := hK_art β hβ hβ_0
    constructor
    · intro g gu gv hgu hgv h1g h2g τ hτ
      obtain ⟨K, hK, hKcont, hKF, _, hKpt⟩ := hK_prep g gu gv hgu hgv h1g h2g
      obtain ⟨hpt, _⟩ := hident β hβ hβs (g, 0) K hK hKcont hKF
      rw [← hpt (-τ) (neg_ne_zero.mpr hτ.ne')]
      exact hKpt τ hτ
    · intro h τ hτ
      obtain ⟨K, hK, hKcont, hKF, _, hKpt⟩ := hK_burn h
      obtain ⟨hpt, _⟩ := hident β hβ hβs (R10.burnSource ν (PF.coupled β hβ).prof h, 0) K hK hKcont hKF
      rw [← hpt (-τ) (neg_ne_zero.mpr hτ.ne')]
      exact hKpt τ hτ

/-- **#30 Lemma `fimiv7:identification` (uniform-in-`β` full version, paper line 26165).** -/
theorem fimiv7_identification_full_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : Need.artificialv4_fullkernel PF C) :
    fimiv7_identification_statement_full PF C :=
  (fimiv7_identification_and_pointwise_of PF C hArt).1

/-- **#30 Lemma `fimiv7:identification` (primed `DynStmtR4` version, paper line 26165).**
Immediate corollary of `fimiv7_identification_full_of`. -/
theorem fimiv7_identification_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : Need.artificialv4_fullkernel PF C) :
    fimiv7_identification_statement' PF C := by
  obtain ⟨σ, βstar, hσ, hβ, h13, h2⟩ := fimiv7_identification_full_of PF C hArt
  refine ⟨σ, βstar, hσ, hβ, fun β hβm hβs => ?_⟩
  exact ⟨(h13 β hβm hβs).1, fun q => let ⟨Nq, hq⟩ := h2 q; ⟨Nq, hq β hβm hβs⟩, (h13 β hβm hβs).2⟩

/-! ### 7. #36 Lemma `fimiv7:residues` (`fimiv7_residues_statement'`) -/

set_option maxHeartbeats 1200000 in
/-- Abstract-`S` Vandermonde + fast elimination core for #36 (`fimiv7:residues`), keeping `D` and
`S` opaque to prevent `whnf` unfolding `PF.five`. -/
private lemma residues_vandermonde_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {σ Ω₁ d y₀ C_v C_f : ℝ}
    (hσ_pos : 0 < σ) (hd_pos : 0 < d) (hy₀_pos : 0 < y₀)
    (hCv_pos : 0 < C_v) (hCf_pos : 0 < C_f)
    (hd_eq : d = Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8)))
    (hy₀_eq : y₀ = Real.exp (-(2 * Ω₁)))
    (hCv_eq : C_v = 2 / d) (hCf_eq : C_f = 1 / y₀)
    (hP_ge_1 : 1 ≤ refP ν β)
    (hlamf_hi : S.eig .fast ≤ 2 * Ω₁ * refP ν β ^ 2)
    (hx₁_lo : Real.exp (-1.1) ≤ Real.exp (-(S.eig .frame1 / a)))
    (hx₁_le1 : Real.exp (-(S.eig .frame1 / a)) ≤ 1)
    (hx₂_lo : Real.exp (-2.2) ≤ Real.exp (-(S.eig .frame2 / a)))
    (hx₂_hi : Real.exp (-(S.eig .frame2 / a)) ≤ Real.exp (-1.8))
    (hx₂_le1 : Real.exp (-(S.eig .frame2 / a)) ≤ 1)
    (hxf_small : Real.exp (-(S.eig .fast / a)) * refP ν β ^ 2 ≤ 1 / (4 * (C_v * C_f + C_v + 1)))
    (hxf_le1 : Real.exp (-(S.eig .fast / a)) ≤ 1)
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (w : H2Space a) (M_base : ℝ) (hM_nn : 0 ≤ M_base)
    (hpt_w : ∀ τ > 0, S.augYNorm C.M (S.splitKernel (-τ) (w, 0)) ≤
      M_base * Real.exp (-(σ * a * τ)) / τ) :
    (∀ j ∈ frameModes,
      S.augYNormWithDeriv C.M (S.PsiAug j (w, 0) • S.PhiAug j)
          ((S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ)) ≤
        (4 * C_v * a + 2 * C_f + 4) * M_base) ∧
    S.augYNormWithDeriv C.M (S.PsiAug .fast (w, 0) • S.PhiAug .fast)
        ((S.eig .fast : ℂ) * S.PsiAug .fast (w, 0) * (S.kMode .fast : ℂ)) ≤
      (C_f + 2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * refP ν β ^ 2 * M_base := by
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < refP ν β := S.hP_pos
  set P := refP ν β
  set x₁ : ℝ := Real.exp (-(S.eig .frame1 / a))
  set x₂ : ℝ := Real.exp (-(S.eig .frame2 / a))
  set xf : ℝ := Real.exp (-(S.eig .fast / a))
  have hxf_pos : 0 < xf := Real.exp_pos _
  have hreal : ∀ (r : ℝ) (v : H2Space a), r • v = (r : ℂ) • v := fun r v => by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hrealC : ∀ (r : ℝ) (v : ℂ), r • v = (r : ℂ) * v := fun r v => Complex.real_smul
  let A : ModeIdx → H2Space a × ℂ × ℂ := fun j =>
    (S.PsiAug j (w, 0) • (S.PhiAug j).1,
     S.PsiAug j (w, 0) * (S.kMode j : ℂ),
     (S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ))
  have hA_dom : ∀ j ∈ unstableModes, R10.pairFormDomain D.ha (A j).1 := fun j hj => by
    have hdom := (Submodule.mem_prod.mp (hspec_unst j hj).1.choose).1
    exact R10.pairFormDomain.of_ouDomain (Submodule.smul_mem _ _ hdom)
  have hnorm_sum : ∀ τ > 0,
      R10.y0C2Norm D.ha D.prof P C.M
        (Real.exp (-(S.eig .frame1 * τ)) • A .frame1 +
         Real.exp (-(S.eig .frame2 * τ)) • A .frame2 +
         Real.exp (-(S.eig .fast * τ)) • A .fast) ≤
        M_base / τ := by
    intro τ hτ
    have hsplit_eq : S.splitKernel (-τ) (w, 0) =
        -(Real.exp (-(S.eig .frame1 * τ)) • (S.PsiAug .frame1 (w, 0) • S.PhiAug .frame1) +
          Real.exp (-(S.eig .frame2 * τ)) • (S.PsiAug .frame2 (w, 0) • S.PhiAug .frame2) +
          Real.exp (-(S.eig .fast * τ)) • (S.PsiAug .fast (w, 0) • S.PhiAug .fast)) := by
      unfold FiveModeData.splitKernel
      simp only [not_lt.mpr (neg_nonpos.mpr hτ.le), neg_lt_zero.mpr hτ, ↓reduceIte]
      congr 1
      simp only [unstableModes, Finset.sum_insert (by decide : ModeIdx.frame1 ∉ ({ModeIdx.frame2, ModeIdx.fast} : Finset ModeIdx)),
        Finset.sum_pair (by decide : ModeIdx.frame2 ≠ ModeIdx.fast)]
      have hsm : ∀ (r : ℝ) (v : AugSpace a), (r : ℂ) • v = r • v := fun r v => by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
      simp only [hsm, mul_neg]
      abel
    have hell_eq : (P : ℂ) * S.ellCLM (S.splitKernel (-τ) (w, 0)).1 =
        -(Real.exp (-(S.eig .frame1 * τ)) • (A .frame1).2.2 +
          Real.exp (-(S.eig .frame2 * τ)) • (A .frame2).2.2 +
          Real.exp (-(S.eig .fast * τ)) • (A .fast).2.2) := by
      rw [hsplit_eq]
      have h1 : ∀ j ∈ unstableModes,
          (P : ℂ) * S.ellCLM ((Real.exp (-(S.eig j * τ)) • (S.PsiAug j (w, 0) • S.PhiAug j)).1) =
            Real.exp (-(S.eig j * τ)) • (A j).2.2 := fun j hj => by
        rw [Prod.smul_fst, Prod.smul_fst, hreal, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hPhi_ell := (hspec_unst j hj).2.2.2.2.2
        push_cast at hPhi_ell
        rw [hrealC]
        dsimp only [A]
        linear_combination (Real.exp (-(S.eig j * τ)) : ℂ) * S.PsiAug j (w, 0) * hPhi_ell
      simp only [Prod.fst_neg, Prod.fst_add, map_neg, map_add, mul_neg, mul_add]
      rw [h1 .frame1 (by simp [unstableModes]), h1 .frame2 (by simp [unstableModes]),
        h1 .fast (by simp [unstableModes])]
    have htriple : ((S.splitKernel (-τ) (w, 0)).1, (S.splitKernel (-τ) (w, 0)).2,
          (P : ℂ) * S.ellCLM (S.splitKernel (-τ) (w, 0)).1) =
        -(Real.exp (-(S.eig .frame1 * τ)) • A .frame1 +
          Real.exp (-(S.eig .frame2 * τ)) • A .frame2 +
          Real.exp (-(S.eig .fast * τ)) • A .fast) := by
      refine Prod.ext ?_ (Prod.ext ?_ hell_eq)
      · rw [hsplit_eq]; rfl
      · rw [hsplit_eq]; simp [A, FiveModeData.PhiAug, Complex.real_smul]
    have hsum_dom : R10.pairFormDomain D.ha
        (Real.exp (-(S.eig .frame1 * τ)) • A .frame1 +
         Real.exp (-(S.eig .frame2 * τ)) • A .frame2 +
         Real.exp (-(S.eig .fast * τ)) • A .fast).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, hreal]
      exact (((hA_dom .frame1 (by simp [unstableModes])).smul _).add
        ((hA_dom .frame2 (by simp [unstableModes])).smul _)).add
        ((hA_dom .fast (by simp [unstableModes])).smul _)
    have hneg_norm : R10.y0C2Norm D.ha D.prof P C.M
          (-(Real.exp (-(S.eig .frame1 * τ)) • A .frame1 +
            Real.exp (-(S.eig .frame2 * τ)) • A .frame2 +
            Real.exp (-(S.eig .fast * τ)) • A .fast)) =
        R10.y0C2Norm D.ha D.prof P C.M
          (Real.exp (-(S.eig .frame1 * τ)) • A .frame1 +
           Real.exp (-(S.eig .frame2 * τ)) • A .frame2 +
           Real.exp (-(S.eig .fast * τ)) • A .fast) := by
      have h1 := y0C2Norm_real_smul_eq (Pr := D.prof) (P := P) (M := C.M) hP_pos (-1 : ℝ) hsum_dom
      rw [neg_one_smul, abs_neg, abs_one, one_mul] at h1
      exact h1
    have h1 := hpt_w τ hτ
    unfold FiveModeData.augYNorm at h1
    rw [htriple, hneg_norm] at h1
    have hexp1 : Real.exp (-(σ * a * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ σ * a * τ := by positivity
      linarith)
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM_nn hexp1) hτ.le)
  set n1 := R10.y0C2Norm D.ha D.prof P C.M (A .frame1)
  set n2 := R10.y0C2Norm D.ha D.prof P C.M (A .frame2)
  set nf := R10.y0C2Norm D.ha D.prof P C.M (A .fast)
  have hn1_nn : 0 ≤ n1 := R10.y0C2Norm_nonneg _ _ _ _ _
  have hn2_nn : 0 ≤ n2 := R10.y0C2Norm_nonneg _ _ _ _ _
  have hnf_nn : 0 ≤ nf := R10.y0C2Norm_nonneg _ _ _ _ _
  set F1 := x₁ • A .frame1 + x₂ • A .frame2 + xf • A .fast
  set F2 := (x₁ ^ 2) • A .frame1 + (x₂ ^ 2) • A .frame2 + (xf ^ 2) • A .fast
  have hF1_bd : R10.y0C2Norm D.ha D.prof P C.M F1 ≤ M_base * a := by
    have h1 := hnorm_sum (1 / a) (by positivity)
    have heq : (Real.exp (-(S.eig .frame1 * (1 / a))) • A .frame1 +
        Real.exp (-(S.eig .frame2 * (1 / a))) • A .frame2 +
        Real.exp (-(S.eig .fast * (1 / a))) • A .fast) = F1 := by
      dsimp only [F1, x₁, x₂, xf]; simp only [mul_one_div]
    rw [heq] at h1; exact h1.trans_eq (by rw [one_div, div_inv_eq_mul])
  have hF2_bd : R10.y0C2Norm D.ha D.prof P C.M F2 ≤ M_base * a := by
    have h1 := hnorm_sum (2 / a) (by positivity)
    have hsq : ∀ r : ℝ, Real.exp (-(r * (2 / a))) = (Real.exp (-(r / a))) ^ 2 := fun r => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have heq : (Real.exp (-(S.eig .frame1 * (2 / a))) • A .frame1 +
        Real.exp (-(S.eig .frame2 * (2 / a))) • A .frame2 +
        Real.exp (-(S.eig .fast * (2 / a))) • A .fast) = F2 := by
      dsimp only [F2, x₁, x₂, xf]; rw [hsq, hsq, hsq]
    rw [heq] at h1
    have h2 : M_base / (2 / a) = M_base * a / 2 := by field_simp [ha_pos.ne']
    rw [h2] at h1
    linarith [mul_nonneg hM_nn ha_pos.le]
  set G1 := F1 - xf • A .fast
  set G2 := F2 - (xf ^ 2) • A .fast
  have hG1_eq : x₁ • A .frame1 + x₂ • A .frame2 = G1 := by dsimp only [G1, F1]; abel
  have hG2_eq : (x₁ ^ 2) • A .frame1 + (x₂ ^ 2) • A .frame2 = G2 := by dsimp only [G2, F2]; abel
  obtain ⟨hv1, hv2⟩ := vandermonde_two hG1_eq hG2_eq
  obtain ⟨_, hdet1, hdet2⟩ := residues_det hx₁_lo hx₂_lo hx₂_hi
  rw [← hd_eq] at hdet1 hdet2
  have hF1_dom : R10.pairFormDomain D.ha F1.1 := by
    dsimp only [F1]; simp only [Prod.fst_add, Prod.smul_fst, hreal]
    exact (((hA_dom .frame1 (by simp [unstableModes])).smul _).add
      ((hA_dom .frame2 (by simp [unstableModes])).smul _)).add
      ((hA_dom .fast (by simp [unstableModes])).smul _)
  have hF2_dom : R10.pairFormDomain D.ha F2.1 := by
    dsimp only [F2]; simp only [Prod.fst_add, Prod.smul_fst, hreal]
    exact (((hA_dom .frame1 (by simp [unstableModes])).smul _).add
      ((hA_dom .frame2 (by simp [unstableModes])).smul _)).add
      ((hA_dom .fast (by simp [unstableModes])).smul _)
  have hG1_dom : R10.pairFormDomain D.ha G1.1 := by
    dsimp only [G1]; simp only [Prod.fst_sub, Prod.smul_fst, hreal]
    exact hF1_dom.sub ((hA_dom .fast (by simp [unstableModes])).smul _)
  have hG2_dom : R10.pairFormDomain D.ha G2.1 := by
    dsimp only [G2]; simp only [Prod.fst_sub, Prod.smul_fst, hreal]
    exact hF2_dom.sub ((hA_dom .fast (by simp [unstableModes])).smul _)
  have hsmul_dom : ∀ (r : ℝ) {X : H2Space a × ℂ × ℂ},
      R10.pairFormDomain D.ha X.1 → R10.pairFormDomain D.ha (r • X).1 := fun r X hX => by
    rw [Prod.smul_fst, hreal]; exact hX.smul _
  have hG1_bd : R10.y0C2Norm D.ha D.prof P C.M G1 ≤ M_base * a + xf * nf := by
    have h1 := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hF1_dom
      (hsmul_dom xf (hA_dom .fast (by simp [unstableModes])))
    rw [y0C2Norm_real_smul_eq hP_pos xf (hA_dom .fast (by simp [unstableModes])),
      abs_of_pos hxf_pos] at h1
    linarith only [h1, hF1_bd]
  have hG2_bd : R10.y0C2Norm D.ha D.prof P C.M G2 ≤ M_base * a + xf * nf := by
    have h1 := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hF2_dom
      (hsmul_dom (xf ^ 2) (hA_dom .fast (by simp [unstableModes])))
    rw [y0C2Norm_real_smul_eq hP_pos (xf ^ 2) (hA_dom .fast (by simp [unstableModes])),
      abs_of_pos (sq_pos_of_pos hxf_pos)] at h1
    have hxf2 : xf ^ 2 ≤ xf := by nlinarith only [hxf_pos, hxf_le1]
    nlinarith only [h1, hF2_bd, hxf2, hnf_nn]
  have hS_bound : n1 + n2 ≤ 2 * C_v * a * M_base + 2 * C_v * xf * nf := by
    have hn1_le : d * n1 ≤ R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by
      have h1 : |x₁ * (x₂ - x₁)| * n1 = R10.y0C2Norm D.ha D.prof P C.M (x₂ • G1 - G2) := by
        rw [← hv1, y0C2Norm_real_smul_eq hP_pos _ (hA_dom .frame1 (by simp [unstableModes]))]
      have h2 : R10.y0C2Norm D.ha D.prof P C.M (x₂ • G1 - G2) ≤
          |x₂| * R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by
        have hs := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos
          (hsmul_dom x₂ hG1_dom) hG2_dom
        rwa [y0C2Norm_real_smul_eq hP_pos x₂ hG1_dom] at hs
      have hx2_abs : |x₂| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact hx₂_le1
      calc d * n1 ≤ |x₁ * (x₂ - x₁)| * n1 := mul_le_mul_of_nonneg_right hdet1 hn1_nn
        _ ≤ |x₂| * R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by linarith only [h1, h2]
        _ ≤ R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by
            nlinarith only [hx2_abs, R10.y0C2Norm_nonneg D.ha D.prof P C.M G1]
    have hn2_le : d * n2 ≤ R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by
      have h1 : |x₂ * (x₂ - x₁)| * n2 = R10.y0C2Norm D.ha D.prof P C.M (G2 - x₁ • G1) := by
        rw [← hv2, y0C2Norm_real_smul_eq hP_pos _ (hA_dom .frame2 (by simp [unstableModes]))]
      have h2 : R10.y0C2Norm D.ha D.prof P C.M (G2 - x₁ • G1) ≤
          R10.y0C2Norm D.ha D.prof P C.M G2 + |x₁| * R10.y0C2Norm D.ha D.prof P C.M G1 := by
        have hs := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hG2_dom
          (hsmul_dom x₁ hG1_dom)
        rwa [y0C2Norm_real_smul_eq hP_pos x₁ hG1_dom] at hs
      have hx1_abs : |x₁| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact hx₁_le1
      calc d * n2 ≤ |x₂ * (x₂ - x₁)| * n2 := mul_le_mul_of_nonneg_right hdet2 hn2_nn
        _ ≤ R10.y0C2Norm D.ha D.prof P C.M G2 + |x₁| * R10.y0C2Norm D.ha D.prof P C.M G1 := by linarith only [h1, h2]
        _ ≤ R10.y0C2Norm D.ha D.prof P C.M G1 + R10.y0C2Norm D.ha D.prof P C.M G2 := by
            nlinarith only [hx1_abs, R10.y0C2Norm_nonneg D.ha D.prof P C.M G1]
    have hsum_d : d * (n1 + n2) ≤ 4 * (M_base * a + xf * nf) := by linarith only [hn1_le, hn2_le, hG1_bd, hG2_bd]
    have hdiv := (le_div_iff₀' hd_pos).mpr hsum_d
    calc n1 + n2 ≤ 4 * (M_base * a + xf * nf) / d := hdiv
      _ = 2 * C_v * a * M_base + 2 * C_v * xf * nf := by rw [hCv_eq]; ring
  set y1 := Real.exp (-(S.eig .frame1 * (1 / P ^ 2)))
  set y2 := Real.exp (-(S.eig .frame2 * (1 / P ^ 2)))
  set yf := Real.exp (-(S.eig .fast * (1 / P ^ 2)))
  set F3 := y1 • A .frame1 + y2 • A .frame2 + yf • A .fast
  have hF3_bd : R10.y0C2Norm D.ha D.prof P C.M F3 ≤ M_base * P ^ 2 := by
    have h1 := hnorm_sum (1 / P ^ 2) (by positivity)
    exact h1.trans_eq (by rw [one_div, div_inv_eq_mul])
  have hyf_ge : y₀ ≤ yf := by
    rw [hy₀_eq]
    exact Real.exp_le_exp.mpr (by
      rw [neg_le_neg_iff, mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hlamf_hi])
  have hy1_le1 : y1 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
    have := S.heig_pos .frame1 (by simp [unstableModes]); positivity))
  have hy2_le1 : y2 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
    have := S.heig_pos .frame2 (by simp [unstableModes]); positivity))
  have hnf_bound : nf ≤ C_f * P ^ 2 * M_base + C_f * (n1 + n2) := by
    have heq : yf • A .fast = F3 - y1 • A .frame1 - y2 • A .frame2 := by dsimp only [F3]; abel
    have hF3_dom : R10.pairFormDomain D.ha F3.1 := by
      dsimp only [F3]; simp only [Prod.fst_add, Prod.smul_fst, hreal]
      exact (((hA_dom .frame1 (by simp [unstableModes])).smul _).add
        ((hA_dom .frame2 (by simp [unstableModes])).smul _)).add
        ((hA_dom .fast (by simp [unstableModes])).smul _)
    have hsub1_dom : R10.pairFormDomain D.ha (F3 - y1 • A .frame1).1 := by
      simp only [Prod.fst_sub, Prod.smul_fst, hreal]
      exact hF3_dom.sub ((hA_dom .frame1 (by simp [unstableModes])).smul _)
    have h1 : yf * nf ≤ R10.y0C2Norm D.ha D.prof P C.M F3 + y1 * n1 + y2 * n2 := by
      have hl : yf * nf = R10.y0C2Norm D.ha D.prof P C.M (yf • A .fast) := by
        rw [y0C2Norm_real_smul_eq hP_pos yf (hA_dom .fast (by simp [unstableModes])),
          abs_of_pos (Real.exp_pos _)]
      rw [hl, heq]
      have hs2 := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hsub1_dom
        (hsmul_dom y2 (hA_dom .frame2 (by simp [unstableModes])))
      have hs1 := y0C2Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hF3_dom
        (hsmul_dom y1 (hA_dom .frame1 (by simp [unstableModes])))
      rw [y0C2Norm_real_smul_eq hP_pos y1 (hA_dom .frame1 (by simp [unstableModes])),
        abs_of_pos (Real.exp_pos _)] at hs1
      rw [y0C2Norm_real_smul_eq hP_pos y2 (hA_dom .frame2 (by simp [unstableModes])),
        abs_of_pos (Real.exp_pos _)] at hs2
      linarith only [hs1, hs2]
    have h2 : y₀ * nf ≤ M_base * P ^ 2 + (n1 + n2) := by
      have h3 := mul_le_mul_of_nonneg_right hyf_ge hnf_nn
      nlinarith only [h1, h3, hF3_bd, hy1_le1, hy2_le1, hn1_nn, hn2_nn]
    have hdiv := (le_div_iff₀' hy₀_pos).mpr h2
    calc nf ≤ (M_base * P ^ 2 + (n1 + n2)) / y₀ := hdiv
      _ = C_f * P ^ 2 * M_base + C_f * (n1 + n2) := by rw [hCf_eq]; ring
  have hcc3 : (2 * C_v * xf) * C_f ≤ 1 / 2 := by
    have h1 : xf ≤ 1 / (4 * (C_v * C_f + C_v + 1)) := by
      have : xf * 1 ≤ 1 / (4 * (C_v * C_f + C_v + 1)) :=
        (mul_le_mul_of_nonneg_left (by nlinarith only [hP_ge_1] : (1 : ℝ) ≤ P ^ 2) hxf_pos.le).trans hxf_small
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_v * C_f)
    have h3 : 2 * C_v * C_f * (1 / (4 * (C_v * C_f + C_v + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith only [hCv_pos, hCf_pos]
    linarith only [h2, h3]
  obtain ⟨hS_fin, _⟩ := residues_combine (add_nonneg hn1_nn hn2_nn) (by positivity) hCf_pos.le
    hcc3 hS_bound hnf_bound
  have hcross : (2 * C_v * xf) * (C_f * P ^ 2 * M_base) ≤ C_f * M_base := by
    have h1 : 2 * C_v * (xf * P ^ 2) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hxf_small (by positivity : 0 ≤ 2 * C_v)
      have h3 : 2 * C_v * (1 / (4 * (C_v * C_f + C_v + 1))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        nlinarith only [hCv_pos, mul_pos hCv_pos hCf_pos]
      linarith only [h2, h3]
    calc (2 * C_v * xf) * (C_f * P ^ 2 * M_base)
        = (2 * C_v * (xf * P ^ 2)) * (C_f * M_base) := by ring
      _ ≤ 1 * (C_f * M_base) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C_f * M_base := one_mul _
  have hS_clean : n1 + n2 ≤ (4 * C_v * a + 2 * C_f + 4) * M_base := by
    nlinarith only [hS_fin, hcross, hM_nn]
  have hnf_clean : nf ≤ (C_f + 2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 * M_base := by
    have h1 : nf ≤ C_f * P ^ 2 * M_base + C_f * ((4 * C_v * a + 2 * C_f + 4) * M_base) := by
      have h2' := mul_le_mul_of_nonneg_left hS_clean hCf_pos.le
      linarith only [hnf_bound, h2']
    have hP2_ge1 : (1 : ℝ) ≤ P ^ 2 := by nlinarith only [hP_ge_1]
    have hfact : (1 : ℝ) ≤ 4 * C_v * a + 2 * C_f + 4 := by
      have := mul_pos hCv_pos ha_pos
      linarith only [this, hCf_pos]
    have h2 : C_f * P ^ 2 * M_base ≤ C_f * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 * M_base := by
      have hnn : 0 ≤ C_f * P ^ 2 * M_base := by positivity
      have := mul_le_mul_of_nonneg_left hfact hnn
      linarith only [this]
    have h3 : C_f * ((4 * C_v * a + 2 * C_f + 4) * M_base) ≤
        (2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 * M_base := by
      have hbase : 0 ≤ (4 * C_v * a + 2 * C_f + 4) * M_base := by positivity
      have hc : C_f ≤ 2 * C_f * (2 * C_f + 4) + 1 := by nlinarith only [hCf_pos]
      calc C_f * ((4 * C_v * a + 2 * C_f + 4) * M_base)
          ≤ (2 * C_f * (2 * C_f + 4) + 1) * ((4 * C_v * a + 2 * C_f + 4) * M_base) :=
            mul_le_mul_of_nonneg_right hc hbase
        _ ≤ (2 * C_f * (2 * C_f + 4) + 1) * ((4 * C_v * a + 2 * C_f + 4) * M_base) * P ^ 2 :=
            le_mul_of_one_le_right (by positivity) hP2_ge1
        _ = (2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 * M_base := by ring
    linarith only [h1, h2, h3]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · change n1 ≤ _; linarith only [hS_clean, hn2_nn]
    · change n2 ≤ _; linarith only [hS_clean, hn1_nn]
  · exact hnf_clean

set_option maxHeartbeats 800000 in
/-- Abstract-`D, S` helper for recovering `‖S.psi j w‖ * obsPhi` from `S.augYNormWithDeriv`,
keeping `D` and `S` opaque so `whnf` never unfolds `PF.five`. -/
private lemma residues_obs_recover_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {Ncol : PosPoly}
    (hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β a) ≤ Ncol.eval a * refP ν β)
    (hlam1_hi : S.eig .frame1 ≤ (11 / 10 : ℝ) * a)
    (hlam2_hi : S.eig .frame2 ≤ (22 / 10 : ℝ) * a)
    (hP_ge_3a : 3 * a ≤ refP ν β)
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (w : H2Space a) (j : ModeIdx) (hj : j ∈ frameModes) :
    ‖S.psi j w‖ * (R10.y0Norm D.ha D.prof (refP ν β) C.M (S.chiX2 j) +
        |S.pinCoeff j| + |S.eig j * S.kMode j|) ≤
      ((2 + 5 * a) * Ncol.eval a + 2) *
        S.augYNormWithDeriv C.M (S.PsiAug j (w, 0) • S.PhiAug j)
          ((S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ)) := by
  set P := refP ν β
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  have hj_u : j ∈ unstableModes := by
    simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl <;> simp
  have hPsi_eq : S.PsiAug j (w, 0) = S.psi j w := by
    rw [(hspec_unst j hj_u).2.2.2.1, zero_mul, add_zero]
  have hPhi_dom : R10.pairFormDomain D.ha (S.PhiAug j).1 :=
    R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mp (hspec_unst j hj_u).1.choose).1
  have hY_eq : S.augYNormWithDeriv C.M (S.PsiAug j (w, 0) • S.PhiAug j)
        ((S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ)) =
      ‖S.psi j w‖ * (R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 +
        |S.kMode j| + |S.eig j * S.kMode j|) := by
    unfold FiveModeData.augYNormWithDeriv
    have htr : ((S.PsiAug j (w, 0) • S.PhiAug j).1, (S.PsiAug j (w, 0) • S.PhiAug j).2,
          (S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ)) =
        S.psi j w • ((S.PhiAug j).1, (S.kMode j : ℂ), ((S.eig j * S.kMode j : ℝ) : ℂ)) := by
      rw [hPsi_eq]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [FiveModeData.PhiAug, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · simp only [Prod.smul_snd, smul_eq_mul]; push_cast; ring
    rw [htr, y0C2Norm_smul_eq (Pr := D.prof) (P := P) (M := C.M) hP_pos (S.psi j w)
      (T := ((S.PhiAug j).1, (S.kMode j : ℂ), ((S.eig j * S.kMode j : ℝ) : ℂ))) hPhi_dom]
    unfold R10.y0C2Norm
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hY_eq, ← mul_assoc, mul_comm ((2 + 5 * a) * Ncol.eval a + 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hlamj_pos : 0 < S.eig j := S.heig_pos j hj_u
  have hlamj_le : S.eig j ≤ (22 / 10 : ℝ) * a := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> linarith only [hlam1_hi, hlam2_hi, ha_pos]
  have hlamP_le : S.eig j ≤ P := by linarith only [hlamj_le, hP_ge_3a, ha_pos]
  have hc_le : |S.pinCoeff j| ≤ 2 * |S.kMode j| := by
    unfold FiveModeData.kMode
    rw [abs_div, abs_mul, abs_of_pos hP_pos, abs_of_pos (by linarith only [hlamj_pos, hP_pos] : 0 < S.eig j + P)]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hlamj_pos, hP_pos] : 0 < S.eig j + P)]
    nlinarith only [hlamP_le, abs_nonneg (S.pinCoeff j)]
  have hchi_eq : S.chiX2 j = (S.PhiAug j).1 -
      ((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a := by
    rw [(hspec_unst j hj_u).2.2.2.2.1]; abel
  have hchi_y0 : R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) ≤
      R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 + 5 * a * Ncol.eval a * |S.kMode j| := by
    have hFa_dom : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
    rw [hchi_eq, sub_eq_add_neg]
    have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hPhi_dom
      ((hFa_dom.smul (((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ))).neg)
    have h2 : R10.y0Norm D.ha D.prof P C.M
          (-(((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a)) ≤
        |S.eig j / (S.eig j + P) * S.pinCoeff j| * R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) := by
      have heq : -(((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a) =
          ((-(S.eig j / (S.eig j + P) * S.pinCoeff j) : ℝ) : ℂ) • refColAt ν β a := by
        push_cast; rw [neg_smul]
      rw [heq]
      have hs := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP_pos
        ((-(S.eig j / (S.eig j + P) * S.pinCoeff j) : ℝ) : ℂ) hFa_dom
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at hs
      exact hs
    have h3 : |S.eig j / (S.eig j + P) * S.pinCoeff j| * P ≤ 5 * a * |S.kMode j| := by
      rw [abs_mul, abs_div, abs_of_pos hlamj_pos,
        abs_of_pos (by linarith only [hlamj_pos, hP_pos] : 0 < S.eig j + P)]
      have hfrac : S.eig j / (S.eig j + P) * P ≤ S.eig j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hlamj_pos, hP_pos] : 0 < S.eig j + P)]
        nlinarith only [hlamj_pos, hP_pos]
      calc S.eig j / (S.eig j + P) * |S.pinCoeff j| * P
          = (S.eig j / (S.eig j + P) * P) * |S.pinCoeff j| := by ring
        _ ≤ S.eig j * (2 * |S.kMode j|) := mul_le_mul hfrac hc_le (abs_nonneg _) hlamj_pos.le
        _ ≤ 5 * a * |S.kMode j| := by nlinarith only [hlamj_le, ha_pos, abs_nonneg (S.kMode j)]
    calc R10.y0Norm D.ha D.prof P C.M ((S.PhiAug j).1 + -(((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a))
        ≤ R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 +
            |S.eig j / (S.eig j + P) * S.pinCoeff j| * R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) := by
            linarith only [h1, h2]
      _ ≤ R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 +
            |S.eig j / (S.eig j + P) * S.pinCoeff j| * (Ncol.eval a * P) := by
            gcongr
      _ = R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 +
            Ncol.eval a * (|S.eig j / (S.eig j + P) * S.pinCoeff j| * P) := by ring
      _ ≤ R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 + Ncol.eval a * (5 * a * |S.kMode j|) := by
            gcongr; exact Ncol.eval_nonneg ha_pos.le
      _ = R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 + 5 * a * Ncol.eval a * |S.kMode j| := by ring
  have hNcol_nn : 0 ≤ Ncol.eval a := Ncol.eval_nonneg ha_pos.le
  have hcoeff_ge1 : (1 : ℝ) ≤ (2 + 5 * a) * Ncol.eval a + 2 := by nlinarith only [hNcol_nn, ha_pos]
  have hcoeff_ge2 : 5 * a * Ncol.eval a + 2 ≤ (2 + 5 * a) * Ncol.eval a + 2 := by linarith only [hNcol_nn]
  have hy0_nn : 0 ≤ R10.y0Norm D.ha D.prof P C.M (S.PhiAug j).1 := R10.y0Norm_nonneg _ _ _ _ _
  nlinarith only [hchi_y0, hc_le, hcoeff_ge1, hcoeff_ge2, hy0_nn,
    abs_nonneg (S.kMode j), abs_nonneg (S.eig j * S.kMode j)]

/-- Abstract-`D, S` assembly for #36 `fimiv7:residues`, keeping `D` and `S` opaque so `whnf` never
unfolds `PF.five`. -/
lemma residues_assemble_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {σ Ω₁ d y₀ C_v C_f : ℝ} {Npt Ncol P_frame P_fast P_obs N : PosPoly}
    (hσ_pos : 0 < σ) (hd_pos : 0 < d) (hy₀_pos : 0 < y₀) (hCv_pos : 0 < C_v) (hCf_pos : 0 < C_f)
    (hd_eq : d = Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8)))
    (hy₀_eq : y₀ = Real.exp (-(2 * Ω₁)))
    (hCv_eq : C_v = 2 / d) (hCf_eq : C_f = 1 / y₀)
    (hPframe_eval : P_frame.eval a = (4 * C_v * a + 2 * C_f + 4) * Npt.eval a)
    (hPobs_eval : P_obs.eval a = ((2 + 5 * a) * Ncol.eval a + 2) * P_frame.eval a)
    (hPfast_eval : P_fast.eval a = (C_f + 2 * C_f * (2 * C_f + 4) + 1) * P_frame.eval a)
    (hPobs_le_N : P_obs.eval a ≤ N.eval a)
    (hPfast_le_N : P_fast.eval a ≤ N.eval a)
    (hP_ge_1 : 1 ≤ refP ν β) (hP_ge_3a : 3 * a ≤ refP ν β)
    (hlam1_hi : S.eig .frame1 ≤ (11 / 10 : ℝ) * a)
    (hlam2_hi : S.eig .frame2 ≤ (22 / 10 : ℝ) * a)
    (hlamf_hi : S.eig .fast ≤ 2 * Ω₁ * refP ν β ^ 2)
    (hx₁_lo : Real.exp (-1.1) ≤ Real.exp (-(S.eig .frame1 / a)))
    (hx₁_le1 : Real.exp (-(S.eig .frame1 / a)) ≤ 1)
    (hx₂_lo : Real.exp (-2.2) ≤ Real.exp (-(S.eig .frame2 / a)))
    (hx₂_hi : Real.exp (-(S.eig .frame2 / a)) ≤ Real.exp (-1.8))
    (hx₂_le1 : Real.exp (-(S.eig .frame2 / a)) ≤ 1)
    (hxf_small : Real.exp (-(S.eig .fast / a)) * refP ν β ^ 2 ≤ 1 / (4 * (C_v * C_f + C_v + 1)))
    (hxf_le1 : Real.exp (-(S.eig .fast / a)) ≤ 1)
    (hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β a) ≤ Ncol.eval a * refP ν β)
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (g : H2Space a) (gu gv : ℝ → ℝ) (h : HSpace a)
    (hpt_prep_g : ∀ τ > 0, S.augYNorm C.M (S.splitKernel (-τ) (g, 0)) ≤
      Npt.eval a * Real.exp (-(σ * a * τ)) / (refP ν β * τ) * prepFnNorm a (refP ν β) C.H C.Jsp C.Kout gu gv)
    (hpt_burn_h : ∀ τ > 0, S.augYNorm C.M (S.splitKernel (-τ) (R10.burnSource ν D.prof h, 0)) ≤
      Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖) :
    let P := refP ν β
    let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    let Crh := R10.burnSource ν D.prof h
    (∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
      let obsPhi := R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) +
        |S.pinCoeff j| + |S.eig j * S.kMode j|
      S.augYNormWithDeriv C.M (S.PsiAug j (g, 0) • S.PhiAug j)
          ((S.eig j : ℂ) * S.PsiAug j (g, 0) * (S.kMode j : ℂ)) ≤ N.eval a / P * ng ∧
      S.augYNormWithDeriv C.M (S.PsiAug j (Crh, 0) • S.PhiAug j)
          ((S.eig j : ℂ) * S.PsiAug j (Crh, 0) * (S.kMode j : ℂ)) ≤ N.eval a * ‖h‖ ∧
      ‖S.psi j g‖ * obsPhi ≤ N.eval a / P * ng ∧
      ‖S.psi j Crh‖ * obsPhi ≤ N.eval a * ‖h‖) ∧
    S.augYNormWithDeriv C.M (S.PsiAug .fast (g, 0) • S.PhiAug .fast)
        ((S.eig .fast : ℂ) * S.PsiAug .fast (g, 0) * (S.kMode .fast : ℂ)) ≤
      N.eval a * P * ng ∧
    S.augYNormWithDeriv C.M (S.PsiAug .fast (Crh, 0) • S.PhiAug .fast)
        ((S.eig .fast : ℂ) * S.PsiAug .fast (Crh, 0) * (S.kMode .fast : ℂ)) ≤
      N.eval a * P ^ 2 * ‖h‖ := by
  dsimp only
  set P := refP ν β
  set ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
  set Crh := R10.burnSource ν D.prof h
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  have hmaster := residues_vandermonde_of S C hσ_pos hd_pos hy₀_pos hCv_pos hCf_pos
    hd_eq hy₀_eq hCv_eq hCf_eq hP_ge_1 hlamf_hi hx₁_lo hx₁_le1 hx₂_lo hx₂_hi hx₂_le1 hxf_small hxf_le1 hspec_unst
  have hng_nn : 0 ≤ ng := by
    have h1 := hpt_prep_g 1 one_pos
    have h0 : 0 ≤ S.augYNorm C.M (S.splitKernel (-1) (g, 0)) := R10.y0C2Norm_nonneg _ _ _ _ _
    have hpos : 0 < Npt.eval a * Real.exp (-(σ * a * 1)) / (P * 1) :=
      div_pos (mul_pos (Npt.eval_pos ha_pos.le) (Real.exp_pos _)) (by positivity)
    exact nonneg_of_mul_nonneg_right (h0.trans h1) hpos
  obtain ⟨hfr_g, hfa_g⟩ := hmaster g (Npt.eval a / P * ng)
    (mul_nonneg (div_nonneg (Npt.eval_pos ha_pos.le).le hP_pos.le) hng_nn)
    (fun τ hτ => (hpt_prep_g τ hτ).trans_eq (by ring))
  obtain ⟨hfr_h, hfa_h⟩ := hmaster Crh (Npt.eval a * ‖h‖)
    (mul_nonneg (Npt.eval_pos ha_pos.le).le (norm_nonneg _))
    (fun τ hτ => (hpt_burn_h τ hτ).trans_eq (by ring))
  have hobs_recover : ∀ (w : H2Space a) (j : ModeIdx), j ∈ frameModes →
      ‖S.psi j w‖ * (R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) +
          |S.pinCoeff j| + |S.eig j * S.kMode j|) ≤
        ((2 + 5 * a) * Ncol.eval a + 2) *
          S.augYNormWithDeriv C.M (S.PsiAug j (w, 0) • S.PhiAug j)
            ((S.eig j : ℂ) * S.PsiAug j (w, 0) * (S.kMode j : ℂ)) :=
    fun w j hj => residues_obs_recover_of S C hFa_y0 hlam1_hi hlam2_hi hP_ge_3a hspec_unst w j hj
  have hPframe_le_N : P_frame.eval a ≤ N.eval a := by
    have h1 : P_frame.eval a ≤ P_obs.eval a := by
      rw [hPobs_eval]
      have hge1 : (1 : ℝ) ≤ (2 + 5 * a) * Ncol.eval a + 2 := by
        nlinarith only [Ncol.eval_nonneg ha_pos.le, ha_pos]
      exact le_mul_of_one_le_left (P_frame.eval_nonneg ha_pos.le) hge1
    exact h1.trans hPobs_le_N
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · have h1 := hfr_g j hj
    have h2 := hfr_h j hj
    have h1' : S.augYNormWithDeriv C.M (S.PsiAug j (g, 0) • S.PhiAug j)
        ((S.eig j : ℂ) * S.PsiAug j (g, 0) * (S.kMode j : ℂ)) ≤ P_frame.eval a / P * ng := by
      rw [hPframe_eval]; exact h1.trans_eq (by ring)
    have h2' : S.augYNormWithDeriv C.M (S.PsiAug j (Crh, 0) • S.PhiAug j)
        ((S.eig j : ℂ) * S.PsiAug j (Crh, 0) * (S.kMode j : ℂ)) ≤ P_frame.eval a * ‖h‖ := by
      rw [hPframe_eval]; exact h2.trans_eq (by ring)
    refine ⟨h1'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPframe_le_N hP_pos.le) hng_nn),
      h2'.trans (mul_le_mul_of_nonneg_right hPframe_le_N (norm_nonneg _)), ?_, ?_⟩
    · have ho := hobs_recover g j hj
      calc ‖S.psi j g‖ * (R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) + |S.pinCoeff j| + |S.eig j * S.kMode j|)
          ≤ ((2 + 5 * a) * Ncol.eval a + 2) * (P_frame.eval a / P * ng) :=
            ho.trans (mul_le_mul_of_nonneg_left h1' (by nlinarith only [Ncol.eval_nonneg ha_pos.le, ha_pos]))
        _ = P_obs.eval a / P * ng := by rw [hPobs_eval]; ring
        _ ≤ N.eval a / P * ng :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPobs_le_N hP_pos.le) hng_nn
    · have ho := hobs_recover Crh j hj
      calc ‖S.psi j Crh‖ * (R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) + |S.pinCoeff j| + |S.eig j * S.kMode j|)
          ≤ ((2 + 5 * a) * Ncol.eval a + 2) * (P_frame.eval a * ‖h‖) :=
            ho.trans (mul_le_mul_of_nonneg_left h2' (by nlinarith only [Ncol.eval_nonneg ha_pos.le, ha_pos]))
        _ = P_obs.eval a * ‖h‖ := by rw [hPobs_eval]; ring
        _ ≤ N.eval a * ‖h‖ := mul_le_mul_of_nonneg_right hPobs_le_N (norm_nonneg _)
  · calc S.augYNormWithDeriv C.M (S.PsiAug .fast (g, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (g, 0) * (S.kMode .fast : ℂ))
        ≤ (C_f + 2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 *
            (Npt.eval a / P * ng) := hfa_g
      _ = P_fast.eval a * P * ng := by
          rw [hPfast_eval, hPframe_eval]; field_simp [hP_pos.ne']
      _ ≤ N.eval a * P * ng :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPfast_le_N hP_pos.le) hng_nn
  · calc S.augYNormWithDeriv C.M (S.PsiAug .fast (Crh, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (Crh, 0) * (S.kMode .fast : ℂ))
        ≤ (C_f + 2 * C_f * (2 * C_f + 4) + 1) * (4 * C_v * a + 2 * C_f + 4) * P ^ 2 *
            (Npt.eval a * ‖h‖) := hfa_h
      _ = P_fast.eval a * P ^ 2 * ‖h‖ := by rw [hPfast_eval, hPframe_eval]; ring
      _ ≤ N.eval a * P ^ 2 * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPfast_le_N (sq_nonneg P)) (norm_nonneg _)

lemma refColAt_y0Norm_le_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {M : ℝ}
    (h1 : y0FnNorm a (refP ν β) C.M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤ M)
    (hrep : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ)) :
    R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β a) ≤ M := by
  have hdom : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
  rw [y0Norm_eq_y0FnNorm hdom hrep]
  exact h1

end ThermoBlowup.Dyn.VIIA
