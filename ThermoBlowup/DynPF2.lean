/-
Copyright (c) 2026. All rights reserved.

# Track E0 — Part (c): Uniqueness & `canonPF'`-Forms of Counted Parts III–IV Theorems

This file establishes:
1. **Uniqueness & identification lemmas** for BOTH `FiveModeData` and `FiveModeData'` (Section 1):
   - 1D eigenspaces (`eigenspace_dim_one`): any eigenvector `u` for `S.eig i` equals
     `S.psi i u • S.phi i`.
   - Real eigenvector uniqueness (`real_eigen_col_unique`, `real_eigen_unit_unique_sign`,
     `real_eigen_canon_unique`, `real_eigen_supnorm_unique`, `amp_eigen_unique`,
     `frame_eigen_unique`).
   - Dual row uniqueness from Riesz factorization (`dual_row_unique_of_riesz`) and from the
     eigenrow equation `ψ (L U) = λ ψ U` + `ψ φ_i = 1` (`dual_row_unique_of_eigenrow`).
   - Resolvent & Riesz projection invariance (`res_eq_of_isResolventOn`,
     `rieszP_eq_of_isResolventOn`, `cauchyRes_eq_of_isResolventOn`,
     `reducedRes_eq_of_isResolventOn`, `rieszP_eq_of_enclosing_only`,
     `rieszP_eq_of_rank_one_enclosing`, `projCentral_eq_of_radius`).
   - Profile & pin congruence lemmas (`coupledProfile_SE_op_congr`, `y0Norm_congr_E`,
     `y0C2Norm_congr_E`, `burnSource_congr_E`, `toY0C2_congr_E`,
     `pinProj_profW'_eq_asmW'`, `filterW_profW'_eq_asmW'`, `filterK_profW'_eq_asmW'`,
     `filterV_profW'_eq_asmW'`, `filterTriple_profW'_eq_asmW'`).
2. **`canonPF'`-forms (Rule 5 compliant — ZERO existential operators, profiles, resolvents,
   columns, rows, or projections)** of all counted Parts III–IV snapshot theorems cited by the
   dynamic tracks (Section 2):
   - `canonPF'_frozenall_five` (`SpecChain10.frozenallv4_five_family`)
   - `canonPF'_frozenall_strip` (`SpecChain10.frozenallv4_strip_family`)
   - `canonPF'_frozenall_kernel` (`SpecChain10.frozenallv4_kernel_family`)
   - `canonPF'_centralspace_local` (`CentralSp5.centralspacev4_local_family`)
   - `canonPF'_centralspace_hot` (`CentralSp6.centralspacev4_hot_family`)
   - `canonPF'_centralspace_variation` (`CentralSp7.centralspacev4_variation_family`)
   - `canonPF'_prelow` (`BurnRows3.prelowv4_theorem_family`)
   - `canonPF'_filteredkernel` (`BurnRows6.filteredkernelv4_theorem_family`)
   - `canonPF'_preinter_ambient` (`BurnRows6a2.preinterv4_ambient_family`)
   - `canonPF'_preinter_pin` (`BurnRows6a3.preinterv4_pin_family`)
   - `canonPF'_preinter_sector` (`BurnRows6a3.preinterv4_sector_family`)
   - `canonPF'_preinter_transition` (`BurnRows6a.preinterv4_transition_family`)
-/
import ThermoBlowup.DynPF1
import ThermoBlowup.CentralSp6
import ThermoBlowup.CentralSp7
import ThermoBlowup.BurnRows3
import ThermoBlowup.BurnRows6
import ThermoBlowup.BurnRows6a
import ThermoBlowup.BurnRows6a2
import ThermoBlowup.BurnRows6a3

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Dyn.PF

/-! ### Section 1: Uniqueness & Identification Lemmas for `FiveModeData` and `FiveModeData'` -/

section Uniqueness

/-- If `u ∈ formDomain ha` has `ouRep ha u x` real for all `x ≥ 0`, then `star u = u` in `L²(m_a)`. -/
lemma star_eq_of_ouRep_im_eq_zero {a : ℝ} (ha : 0 < a) {u : HSpace a} (hu : u ∈ formDomain ha)
    (him : ∀ x, 0 ≤ x → (ouRep ha u x).im = 0) : star u = u := by
  have hst := ouRep_spec ha (star_mem_formDomain ha hu)
  have h0 := ouRep_spec ha hu
  apply Lp.ext
  filter_upwards [hst.2.1, h0.2.1, ae_pos_ouMeasure a] with x hx1 hx2 hpos
  rw [hx1, hx2, ouRep_star ha hu hpos.le]
  exact Complex.conj_eq_iff_im.mpr (him x hpos.le)

/-- Pair version of `star_eq_of_ouRep_im_eq_zero`. -/
lemma pair_star_eq_of_ouRep_im_eq_zero {a : ℝ} (ha : 0 < a)
    {u : (ouDomain ha).prod (ouDomain ha)}
    (him : ∀ x, 0 ≤ x →
      (ouRep ha (u : H2Space a).1 x).im = 0 ∧ (ouRep ha (u : H2Space a).2 x).im = 0) :
    star (u : H2Space a) = (u : H2Space a) := by
  have h1 : (u : H2Space a).1 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩
  have h2 : (u : H2Space a).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨(u : H2Space a).2, (Submodule.mem_prod.mp u.2).2⟩
  exact Prod.ext
    (star_eq_of_ouRep_im_eq_zero ha h1 (fun x hx => (him x hx).1))
    (star_eq_of_ouRep_im_eq_zero ha h2 (fun x hx => (him x hx).2))

/-- If `star u = u` and `star φ = φ` with `φ ≠ 0` and `u = c • φ`, then `c.im = 0`. -/
lemma smul_im_eq_zero_of_star_eq {a : ℝ} {u φ : H2Space a} {c : ℂ}
    (hu : star u = u) (hφ : star φ = φ) (hφ0 : φ ≠ 0) (heq : u = c • φ) :
    c.im = 0 := by
  have h1 : star u = star c • star φ := by
    rw [heq, Prod_Lp_star_smul]; rfl
  rw [hu, hφ] at h1
  have h2 : (star c - c) • φ = 0 := by rw [sub_smul, ← h1, ← heq, sub_self]
  have h3 : star c = c := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hφ0)
  exact Complex.conj_eq_iff_im.mp h3

/-- For any `u : H2Space a`, `‖u‖ ≤ Canon.hilbNorm u ≤ √2 * ‖u‖` (comparing `Prod` sup-norm
against Euclidean Hilbert norm). -/
lemma norm_le_hilbNorm_and_le_sqrt_two {a : ℝ} (u : H2Space a) :
    ‖u‖ ≤ Canon.hilbNorm u ∧ Canon.hilbNorm u ≤ Real.sqrt 2 * ‖u‖ := by
  have h1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have h2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have hdef : ‖u‖ = max ‖u.1‖ ‖u.2‖ := Prod.norm_def u
  have hsq : Canon.hilbNormSq u = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := rfl
  constructor
  · rw [Canon.hilbNorm, Real.le_sqrt (norm_nonneg u) (Canon.hilbNormSq_nonneg u), hsq, hdef]
    rcases le_total ‖u.1‖ ‖u.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖u.1‖]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖u.2‖]
  · rw [Canon.hilbNorm, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    have hs1 : ‖u.1‖ ^ 2 ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    have hs2 : ‖u.2‖ ^ 2 ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h2
    linarith only [hs1, hs2]

/-- Two-sided resolvent uniqueness on `nonEig D.linOp`. -/
lemma res_eq_of_isResolventOn {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    {R : ℂ → H2Space a →L[ℂ] H2Space a}
    (HR : IsResolventOn D.linOp (nonEig D.linOp) R) {z : ℂ} (hz : z ∈ nonEig D.linOp) :
    R z = D.res z := by
  apply ContinuousLinearMap.ext; intro x
  let u : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨D.res z x, D.hres.mem z hz x⟩
  have hr : z • (u : H2Space a) - D.linOp u = x := D.hres.right z hz x
  have hl : R z (z • (u : H2Space a) - D.linOp u) = (u : H2Space a) := HR.left z hz u
  rw [hr] at hl
  exact hl

/-- Congruence of `rieszP` for any two-sided resolvent of `D.linOp`. -/
lemma rieszP_eq_of_isResolventOn {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    {R : ℂ → H2Space a →L[ℂ] H2Space a}
    (HR : IsResolventOn D.linOp (nonEig D.linOp) R)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hsph : sphere c r ⊆ nonEig D.linOp) :
    rieszP R c r = rieszP D.res c r := by
  unfold rieszP cInt circleIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [res_eq_of_isResolventOn D HR (hsph (circleMap_mem_sphere c hr θ))]

/-- Congruence of `cauchyRes` for any two-sided resolvent of `D.linOp`. -/
lemma cauchyRes_eq_of_isResolventOn {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    {R : ℂ → H2Space a →L[ℂ] H2Space a}
    (HR : IsResolventOn D.linOp (nonEig D.linOp) R)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hsph : sphere c r ⊆ nonEig D.linOp) (z : ℂ) :
    cauchyRes R c r z = cauchyRes D.res c r z := by
  unfold cauchyRes circleIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [res_eq_of_isResolventOn D HR (hsph (circleMap_mem_sphere c hr θ))]

/-- Congruence of `SpecChain.reducedRes` for any two-sided resolvent of `D.linOp`. -/
lemma reducedRes_eq_of_isResolventOn {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    {R : ℂ → H2Space a →L[ℂ] H2Space a}
    (HR : IsResolventOn D.linOp (nonEig D.linOp) R)
    {r : ℝ} (hr : 0 ≤ r) (hsph : sphere (0 : ℂ) r ⊆ nonEig D.linOp)
    {z : ℂ} (hz : z ∈ nonEig D.linOp ∨ ‖z‖ < r) :
    SpecChain.reducedRes R r z = SpecChain.reducedRes D.res r z := by
  unfold SpecChain.reducedRes
  split_ifs with hlt
  · exact cauchyRes_eq_of_isResolventOn D HR hr hsph z
  · have hze : z ∈ nonEig D.linOp := hz.resolve_right hlt
    rw [res_eq_of_isResolventOn D HR hze, rieszP_eq_of_isResolventOn D HR hr hsph]

/-- Two `CoupledProfile` values with the same `E` define the same `√E` multiplication operator. -/
lemma coupledProfile_SE_op_congr {a : ℝ} {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E) :
    (Pr₁.SE.op : HSpace a →L[ℂ] HSpace a) = Pr₂.SE.op := by
  apply ContinuousLinearMap.ext; intro f
  apply Lp.ext
  filter_upwards [Pr₁.SE.op_ae f, Pr₂.SE.op_ae f] with x h1 h2
  rw [h1, h2]
  change ((Real.sqrt (Pr₁.E x) : ℝ) : ℂ) * f x = ((Real.sqrt (Pr₂.E x) : ℝ) : ℂ) * f x
  rw [hE]

/-- Congruence of `R10.y0Norm` in the `CoupledProfile` argument when `E` agrees. -/
lemma y0Norm_congr_E {a P M : ℝ} (ha : 0 < a) {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E)
    (U : H2Space a) : R10.y0Norm ha Pr₁ P M U = R10.y0Norm ha Pr₂ P M U := by
  unfold R10.y0Norm
  rw [coupledProfile_SE_op_congr (a := a) hE]

/-- Congruence of `R10.y0C2Norm` in the `CoupledProfile` argument when `E` agrees. -/
lemma y0C2Norm_congr_E {a P M : ℝ} (ha : 0 < a) {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E)
    (T : H2Space a × ℂ × ℂ) : R10.y0C2Norm ha Pr₁ P M T = R10.y0C2Norm ha Pr₂ P M T := by
  unfold R10.y0C2Norm
  rw [y0Norm_congr_E ha hE]

/-- Congruence of `R10.burnSource` in the `CoupledProfile` argument when `E` agrees. -/
lemma burnSource_congr_E {a : ℝ} (ν : ℝ) {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E) :
    R10.burnSource (a := a) ν Pr₁ = R10.burnSource (a := a) ν Pr₂ := by
  unfold R10.burnSource
  rw [coupledProfile_SE_op_congr (a := a) hE]

/-- Congruence of `BurnRows.toY0C2` in the `CoupledProfile` argument when `E` agrees. -/
lemma toY0C2_congr_E {a P M : ℝ} (ha : 0 < a) {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E)
    (hP0 : 0 < P) (U : H2Space a) (hU : R10.pairFormDomain ha U) (k v : ℂ) :
    BurnRows.toY0C2 (M := M) ha Pr₁ hP0 U hU k v =
      BurnRows.toY0C2 (M := M) ha Pr₂ hP0 U hU k v := by
  unfold BurnRows.toY0C2
  rw [coupledProfile_SE_op_congr (a := a) hE]

/--- Congruence of `BurnRows.toY0C2` in `Pr.E`, `U`, `k`, and `v` (avoids dependent-motive `rw`). -/
lemma toY0C2_congr_full {a P M : ℝ} (ha : 0 < a) {Pr₁ Pr₂ : CoupledProfile} (hE : Pr₁.E = Pr₂.E)
    (hP0 : 0 < P) {U₁ U₂ : H2Space a} (hU : U₁ = U₂)
    (hU₁ : R10.pairFormDomain ha U₁) (hU₂ : R10.pairFormDomain ha U₂)
    {k₁ k₂ v₁ v₂ : ℂ} (hk : k₁ = k₂) (hv : v₁ = v₂) :
    BurnRows.toY0C2 (M := M) ha Pr₁ hP0 U₁ hU₁ k₁ v₁ =
      BurnRows.toY0C2 (M := M) ha Pr₂ hP0 U₂ hU₂ k₂ v₂ := by
  subst hU; subst hk; subst hv
  exact toY0C2_congr_E ha hE hP0 U₁ hU₁ k₁ v₁

/-- `pinNormDenom` with `profW'` equals `pinNormDenom` with `asmW'` at `refP ν β`. -/
lemma pinNormDenom_profW'_eq_asmW'_refP (wPin : ℝ → ℝ) (ν β : ℝ) :
    R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
  pinNormDenom_profW'_eq_asmW' wPin ν β

/-- `R10.pinX` with `profW'` equals `R10.pinX` with `asmW'` at `refP ν β`. -/
lemma pinX_profW'_eq_asmW'_refP {wPin : ℝ → ℝ} {ν β : ℝ} (ha : 0 < refA ν β)
    (U : H2Space (refA ν β)) :
    R10.pinX ha wPin (refP ν β) (profW' ν β) U =
      R10.pinX ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) U :=
  pinX_profW'_eq_asmW' ha U

/-- Congruence of `R10.pinProj` replacing `(asmW', R10.refCol)` with `(profW', refColAt)`. -/
lemma pinProj_profW'_eq_asmW' {ν β : ℝ} (ha : 0 < refA ν β) {wPin : ℝ → ℝ}
    (U : H2Space (refA ν β)) :
    R10.pinProj ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) U =
      R10.pinProj ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) U := by
  unfold R10.pinProj
  rw [pinX_profW'_eq_asmW'_refP ha U, refColAt_eq_canonFa ν β]
  rfl

lemma filterW_profW'_eq_asmW' {ν β : ℝ} (ha : 0 < refA ν β) {wPin : ℝ → ℝ}
    (z : ℂ) (U : H2Space (refA ν β)) :
    R10.filterW ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) z U =
      R10.filterW ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z U := by
  unfold R10.filterW R10.filterK
  rw [pinX_profW'_eq_asmW'_refP ha U, refColAt_eq_canonFa ν β]
  rfl

lemma filterK_profW'_eq_asmW' {ν β : ℝ} (ha : 0 < refA ν β) {wPin : ℝ → ℝ}
    (z : ℂ) (U : H2Space (refA ν β)) :
    R10.filterK ha wPin (refP ν β) (profW' ν β) z U =
      R10.filterK ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z U := by
  unfold R10.filterK
  rw [pinX_profW'_eq_asmW'_refP ha U]

lemma filterV_profW'_eq_asmW' {ν β : ℝ} (ha : 0 < refA ν β) {wPin : ℝ → ℝ}
    (z : ℂ) (U : H2Space (refA ν β)) :
    R10.filterV ha wPin (refP ν β) (profW' ν β) z U =
      R10.filterV ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z U := by
  unfold R10.filterV
  rw [filterK_profW'_eq_asmW' ha z U]

lemma filterTriple_profW'_eq_asmW' {ν β : ℝ} (ha : 0 < refA ν β) {wPin : ℝ → ℝ}
    (z : ℂ) (U : H2Space (refA ν β)) :
    R10.filterTriple ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) z U =
      R10.filterTriple ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z U := by
  unfold R10.filterTriple
  rw [filterW_profW'_eq_asmW' ha z U,
      filterK_profW'_eq_asmW' ha z U,
      filterV_profW'_eq_asmW' ha z U]

/-- Scaling identity for `ouRepD` of a scalar multiple of an `ouDomain` element on `(0, ∞)`. -/
lemma ouRepD_smul_of_ouDomain {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha)
    {x : ℝ} (hx : 0 < x) :
    ouRepD ha (c • (u : HSpace a)) x = c * ouRepD ha (u : HSpace a) x := by
  have hu := (ouRep_domain ha u).2.2.1 x hx
  have hcu := (ouRep_domain ha ⟨c • (u : HSpace a), Submodule.smul_mem _ c u.2⟩).2.2.1 x hx
  have hf := mem_formDomain_of_ouDomain ha u
  have hcf := smul_mem_formDomain ha c hf
  have hev : ouRep ha (c • (u : HSpace a)) =ᶠ[𝓝 x] fun t => c * ouRep ha (u : HSpace a) t := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact ouRep_smul_of_mem ha c hf hcf ht.le
  exact hcu.unique ((hu.const_mul c).congr_of_eventuallyEq hev)

/-- Scaling identity for `ouRepD` of a scalar multiple of an `ouDomain` element on `[0, ∞)`. -/
lemma ouRepD_smul_nonneg_of_ouDomain {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha)
    {x : ℝ} (hx : 0 ≤ x) :
    ouRepD ha (c • (u : HSpace a)) x = c * ouRepD ha (u : HSpace a) x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [(ouRep_domain ha ⟨c • (u : HSpace a), Submodule.smul_mem _ c u.2⟩).2.1,
      (ouRep_domain ha u).2.1, mul_zero]
  · exact ouRepD_smul_of_ouDomain ha c u hpos

/-- Scaling identity for `formNormSq` of a scalar multiple of an `ouDomain` element. -/
lemma formNormSq_smul_of_ouDomain {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha) :
    formNormSq ha (c • (u : HSpace a)) = ‖c‖ ^ 2 * formNormSq ha (u : HSpace a) := by
  unfold formNormSq
  rw [← tsum_mul_left]
  congr 1; ext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-! #### Uniqueness for `FiveModeData'` -/

section FiveModeData'Unique

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
  (S : FiveModeData' ν β a wPin D)

/-- Every eigenvector `u` for `S.eig i` lies in the 1D span of `S.phi i`, with exact coefficient
`S.psi i u`. -/
lemma FiveModeData'.eigenspace_dim_one (i : ModeIdx)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a)) :
    (u : H2Space a) = S.psi i (u : H2Space a) • (S.phi i : H2Space a) := by
  have hfix : rieszP D.res (S.eig i : ℂ) (S.rad i) (u : H2Space a) = (u : H2Space a) :=
    rieszP_eigen_in D.hres (S.hrad_pos i).le (S.hcirc i)
      (D.hres_diff.continuousOn.mono (S.hcirc i)) u heig
      (by rw [dist_self]; exact S.hrad_pos i)
  exact hfix.symm.trans (S.hpsi_riesz i (u : H2Space a))

/-- Rank-1 property of each mode's Riesz projection `rieszP D.res (S.eig i) (S.rad i)`. -/
lemma FiveModeData'.rank_one_riesz (i : ModeIdx) :
    Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
  have hrange : LinearMap.range
      (rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →ₗ[ℂ] H2Space a) =
      Submodule.span ℂ {(S.phi i : H2Space a)} := by
    apply le_antisymm
    · rintro _ ⟨U, rfl⟩
      change rieszP D.res (S.eig i : ℂ) (S.rad i) U ∈ Submodule.span ℂ {(S.phi i : H2Space a)}
      rw [S.hpsi_riesz i U]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(S.phi i : H2Space a), by
        change rieszP D.res (S.eig i : ℂ) (S.rad i) (S.phi i : H2Space a) = (S.phi i : H2Space a)
        rw [S.hpsi_riesz i, S.hbiorth i i]; simp only [ite_true, one_smul]⟩
  rw [hrange, finrank_span_singleton (S.phi_ne_zero i)]

/-- Any circle `sphere c r ⊆ nonEig D.linOp` enclosing `S.eig i` and NO other eigenvalue produces
the exact same Riesz projection `rieszP D.res (S.eig i) (S.rad i)`. -/
lemma FiveModeData'.rieszP_eq_of_enclosing_only (i : ModeIdx) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsph : sphere c r ⊆ nonEig D.linOp)
    (hdist : dist (S.eig i : ℂ) c < r)
    (honly : ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (μ : ℂ),
      (u : H2Space a) ≠ 0 → D.linOp u = μ • (u : H2Space a) →
      dist μ c < r → μ = (S.eig i : ℂ)) :
    rieszP D.res c r = rieszP D.res (S.eig i : ℂ) (S.rad i) := by
  set r₀ : ℝ := min (S.rad i / 2) ((r - dist (S.eig i : ℂ) c) / 2)
  have hr₀ : 0 < r₀ := lt_min (by linarith only [S.hrad_pos i]) (by linarith only [hdist])
  have hcb_S : closedBall (S.eig i : ℂ) r₀ ⊆ ball (S.eig i : ℂ) (S.rad i) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have h1 : r₀ ≤ S.rad i / 2 := min_le_left _ _
    linarith only [hz, h1, S.hrad_pos i]
  have hcb_c : closedBall (S.eig i : ℂ) r₀ ⊆ ball c r := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have h1 : r₀ ≤ (r - dist (S.eig i : ℂ) c) / 2 := min_le_right _ _
    linarith only [hz, h1, hdist, dist_triangle z (S.eig i : ℂ) c]
  have hsph₀ : sphere (S.eig i : ℂ) r₀ ⊆ nonEig D.linOp := fun z hz => by
    have hzd : dist z (S.eig i : ℂ) = r₀ := mem_sphere.mp hz
    have hzc : dist z c < r := hcb_c (mem_closedBall.mpr hzd.le)
    intro u hu
    by_contra hu0
    have heq := honly u z hu0 hu hzc
    rw [heq, dist_self] at hzd
    linarith only [hzd, hr₀]
  have h1 : rieszP D.res (S.eig i : ℂ) (S.rad i) = rieszP D.res (S.eig i : ℂ) r₀ :=
    rieszP_eq_of_ball_subset_no_eig D.hres D.hres_open D.hres_diff D.hres_cpt
      hr₀ (S.hrad_pos i) hsph₀ (S.hcirc i) hcb_S fun u μ hu0 hTu hd => by
        have hμ := eigenvalue_unique_of_rank_one_riesz D.hres D.hres_diff (S.hrad_pos i)
          (S.hcirc i) (S.rank_one_riesz i) (S.phi_ne_zero i) (S.hphi_eig i)
          (by rw [dist_self]; exact S.hrad_pos i) hu0 hTu hd
        rw [hμ, dist_self]; exact hr₀
  have h2 : rieszP D.res c r = rieszP D.res (S.eig i : ℂ) r₀ :=
    rieszP_eq_of_ball_subset_no_eig D.hres D.hres_open D.hres_diff D.hres_cpt
      hr₀ hr hsph₀ hsph hcb_c fun u μ hu0 hTu hd => by
        rw [honly u μ hu0 hTu hd, dist_self]; exact hr₀
  exact h2.trans h1.symm

/-- Any rank-1 Riesz projection `rieszP D.res c r` enclosing `S.eig i` equals
`rieszP D.res (S.eig i) (S.rad i)`. -/
lemma FiveModeData'.rieszP_eq_of_rank_one_enclosing (i : ModeIdx) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsph : sphere c r ⊆ nonEig D.linOp)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP D.res c r : H2Space a →ₗ[ℂ] H2Space a)) = 1)
    (hdist : dist (S.eig i : ℂ) c < r) :
    rieszP D.res c r = rieszP D.res (S.eig i : ℂ) (S.rad i) :=
  S.rieszP_eq_of_enclosing_only i hr hsph hdist fun _ _ hu0 hTu hd =>
    eigenvalue_unique_of_rank_one_riesz D.hres D.hres_diff hr hsph hrank
      (S.phi_ne_zero i) (S.hphi_eig i) hdist hu0 hTu hd

/-- Any real eigenvector `u` (`star u = u`) for `S.eig i` is a real scalar multiple of `S.phi i`. -/
lemma FiveModeData'.real_eigen_col_unique (i : ModeIdx)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a)) :
    (S.psi i (u : H2Space a)).im = 0 ∧
    (u : H2Space a) = ((S.psi i (u : H2Space a)).re : ℂ) • (S.phi i : H2Space a) := by
  have h1 := S.eigenspace_dim_one i u heig
  have him : (S.psi i (u : H2Space a)).im = 0 :=
    smul_im_eq_zero_of_star_eq hstar (S.hphi_star i) (S.phi_ne_zero i) h1
  have hre : S.psi i (u : H2Space a) = ((S.psi i (u : H2Space a)).re : ℂ) :=
    Complex.ext rfl (by simp [him])
  exact ⟨him, by rwa [hre] at h1⟩

/-- Any Hilbert-unit real eigenvector `u` for `S.eig i` (`i ≠ .amp`) agrees with `S.phi i` up to sign. -/
lemma FiveModeData'.real_eigen_unit_unique_sign (i : ModeIdx) (hi : i ≠ .amp)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a))
    (hunit : Canon.hilbNormSq (u : H2Space a) = 1) :
    (u : H2Space a) = (S.phi i : H2Space a) ∨ (u : H2Space a) = -(S.phi i : H2Space a) := by
  obtain ⟨_, hsc⟩ := S.real_eigen_col_unique i u heig hstar
  set c : ℝ := (S.psi i (u : H2Space a)).re
  have hns : c ^ 2 = 1 := by
    have h1 := congrArg Canon.hilbNormSq hsc
    rw [hunit, Canon.hilbNormSq_smul, S.hnorm_unit i hi, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  rcases sq_eq_one_iff.mp hns with hc | hc
  · left; rw [hsc, hc, Complex.ofReal_one, one_smul]
  · right; rw [hsc, hc, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- With the canonical sign convention `HasCanonSign`, any Hilbert-unit real eigenvector for
`S.eig i` (`i ≠ .amp`) equals `S.phi i` identically. -/
lemma FiveModeData'.real_eigen_canon_unique (i : ModeIdx) (hi : i ≠ .amp)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a))
    (hunit : Canon.hilbNormSq (u : H2Space a) = 1)
    (hsign : Canon.HasCanonSign D.ha (u : H2Space a)) :
    u = S.phi i := by
  rcases S.real_eigen_unit_unique_sign i hi u heig hstar hunit with h | h
  · exact Subtype.ext h
  · exact absurd (h ▸ hsign) (Canon.hasCanonSign_not_neg (S.hsign_canon i hi))

/-- Any real eigenvector `u` with Mathlib `Prod` sup-norm `‖u‖ = 1` (as produced by
`CentralSp5/6/7`) satisfies `(S.phi i : H2Space a) = ((s / hilbNorm u : ℝ) : ℂ) • u` with
`s ∈ {1, -1}` and `1 ≤ hilbNorm u ≤ √2` (hence scaling factor `|s / hilbNorm u| ≤ 1`). -/
lemma FiveModeData'.real_eigen_supnorm_unique (i : ModeIdx) (hi : i ≠ .amp)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a))
    (hnorm : ‖(u : H2Space a)‖ = 1) :
    ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧
      1 ≤ Canon.hilbNorm (u : H2Space a) ∧
      Canon.hilbNorm (u : H2Space a) ≤ Real.sqrt 2 ∧
      (S.phi i : H2Space a) =
        ((s / Canon.hilbNorm (u : H2Space a) : ℝ) : ℂ) • (u : H2Space a) ∧
      (u : H2Space a) =
        ((s * Canon.hilbNorm (u : H2Space a) : ℝ) : ℂ) • (S.phi i : H2Space a) := by
  have hb := norm_le_hilbNorm_and_le_sqrt_two (u : H2Space a)
  rw [hnorm, mul_one] at hb
  have hhn_pos : 0 < Canon.hilbNorm (u : H2Space a) := lt_of_lt_of_le one_pos hb.1
  obtain ⟨_, hsc⟩ := S.real_eigen_col_unique i u heig hstar
  set c : ℝ := (S.psi i (u : H2Space a)).re
  set h : ℝ := Canon.hilbNorm (u : H2Space a)
  change (u : H2Space a) = (c : ℂ) • (S.phi i : H2Space a) at hsc
  have hsq : c ^ 2 = Canon.hilbNormSq (u : H2Space a) := by
    have h1 := congrArg Canon.hilbNormSq hsc
    rw [Canon.hilbNormSq_smul, S.hnorm_unit i hi, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  have habs : |c| = h := by
    change |c| = Canon.hilbNorm (u : H2Space a)
    rw [Canon.hilbNorm, ← hsq, Real.sqrt_sq_eq_abs]
  rcases eq_or_eq_neg_of_abs_eq habs with hc | hc
  · refine ⟨1, Or.inl rfl, hb.1, hb.2, ?_, ?_⟩
    · rw [hsc, hc, smul_smul]
      have hmul : (((1 / h : ℝ) : ℂ) * (h : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel hhn_pos.ne', Complex.ofReal_one]
      rw [hmul, one_smul]
    · rw [hsc, hc, one_mul]
  · refine ⟨-1, Or.inr rfl, hb.1, hb.2, ?_, ?_⟩
    · rw [hsc, hc, smul_smul]
      have hmul : (((-1 / h : ℝ) : ℂ) * ((-h : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul]
        have : -1 / h * -h = 1 := by field_simp [hhn_pos.ne']
        rw [this, Complex.ofReal_one]
      rw [hmul, one_smul]
    · rw [hsc, hc]; congr 2; ring

/-- Exact `ouRep D.ha (S.phi .amp).1 0 = 1` (combining realness and `.re = 1`). -/
lemma FiveModeData'.ouRep_amp_zero :
    ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
  Complex.ext (S.hnorm_amp) ((S.hphi_real .amp 0 le_rfl).1)

/-- Any eigenvector `u` for `S.eig .amp` with `ouRep D.ha u.1 0 = 1` equals `S.phi .amp`. -/
lemma FiveModeData'.amp_eigen_unique (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig .amp : ℂ) • (u : H2Space a))
    (h0 : ouRep D.ha (u : H2Space a).1 0 = 1) :
    u = S.phi .amp := by
  have h1 := S.eigenspace_dim_one .amp u heig
  have huf := mem_formDomain_of_ouDomain D.ha ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩
  have hpf := mem_formDomain_of_ouDomain D.ha
    ⟨(S.phi .amp : H2Space a).1, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩
  have hrep : ouRep D.ha (u : H2Space a).1 0 =
      S.psi .amp (u : H2Space a) * ouRep D.ha (S.phi .amp : H2Space a).1 0 := by
    have hfst : (u : H2Space a).1 = S.psi .amp (u : H2Space a) • (S.phi .amp : H2Space a).1 :=
      congrArg Prod.fst h1
    rw [hfst]
    exact ouRep_smul_of_mem D.ha _ hpf (hfst ▸ huf) le_rfl
  rw [h0, S.ouRep_amp_zero, mul_one] at hrep
  apply Subtype.ext
  rw [h1, ← hrep, one_smul]

/-- Uniqueness of the dual row `S.psi i` from the Riesz projection factorization. -/
lemma FiveModeData'.dual_row_unique_of_riesz (i : ModeIdx) {ψ : H2Space a →L[ℂ] ℂ}
    (hψ : ∀ U, rieszP D.res (S.eig i : ℂ) (S.rad i) U = ψ U • (S.phi i : H2Space a)) :
    ψ = S.psi i := by
  apply ContinuousLinearMap.ext; intro U
  have h1 : (ψ U - S.psi i U) • (S.phi i : H2Space a) = 0 := by
    rw [sub_smul, ← hψ U, ← S.hpsi_riesz i U, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (S.phi_ne_zero i))

/-- Uniqueness of the dual row `S.psi i` from the eigenrow equation `ψ (L U) = λ_i ψ U` and
normalization `ψ φ_i = 1`. -/
lemma FiveModeData'.dual_row_unique_of_eigenrow (i : ModeIdx) {ψ : H2Space a →L[ℂ] ℂ}
    (h1 : ψ (S.phi i : H2Space a) = 1)
    (heig : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha), ψ (D.linOp U) = (S.eig i : ℂ) * ψ (U : H2Space a)) :
    ψ = S.psi i := by
  have hrank := S.rank_one_riesz i
  have honly : ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (μ : ℂ),
      (u : H2Space a) ≠ 0 → D.linOp u = μ • (u : H2Space a) →
      dist μ (S.eig i : ℂ) < S.rad i → μ = (S.eig i : ℂ) := fun u μ hu0 hTu hd =>
    eigenvalue_unique_of_rank_one_riesz D.hres D.hres_diff (S.hrad_pos i) (S.hcirc i) hrank
      (S.phi_ne_zero i) (S.hphi_eig i) (by rw [dist_self]; exact S.hrad_pos i) hu0 hTu hd
  obtain ⟨ψ₀, hψ₀_fac, _, _, hψ₀_uniq⟩ :=
    rank_one_eigenrow D.hres D.hres_open D.hres_diff D.hres_cpt
      (S.hrad_pos i) (S.hcirc i) hrank honly (by rw [dist_self]; exact S.hrad_pos i)
      (S.phi i) (S.phi_ne_zero i) (S.hphi_eig i)
  have hψ₀_eq : ψ₀ = S.psi i := S.dual_row_unique_of_riesz i hψ₀_fac
  have h := hψ₀_uniq ψ heig
  rw [h1, one_smul, hψ₀_eq] at h
  exact h

/-- Any circle `sphere 0 (ρ * a) ⊆ nonEig D.linOp` strictly inside `ball 0 S.centralRad` enclosing
both central eigenvalues yields the EXACT same central Riesz projection `S.projCentral`. -/
lemma FiveModeData'.projCentral_eq_of_radius {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ_lt : ρ * a < S.centralRad)
    (hcirc : sphere (0 : ℂ) (ρ * a) ⊆ nonEig D.linOp)
    (hS_in : |S.eig .weak| < ρ * a) (hA_in : |S.eig .amp| < ρ * a)
    (hc_le : S.centralRad ≤ a / 32) :
    rieszP D.res 0 (ρ * a) = S.projCentral := by
  have ha0 : 0 < a := D.ha
  have hcb : closedBall (0 : ℂ) (ρ * a) ⊆ ball (0 : ℂ) S.centralRad := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith only [hz, hρ_lt]
  exact (rieszP_eq_of_ball_subset_no_eig D.hres D.hres_open D.hres_diff D.hres_cpt
    (mul_pos hρ0 ha0) S.hcentralRad_pos hcirc S.hcentralCirc hcb fun u μ hu0 hTu hd => by
      rw [dist_zero_right] at hd ⊢
      have hre : -(a / 32) ≤ μ.re := by
        have h1 : -‖μ‖ ≤ μ.re :=
          neg_le_of_neg_le ((neg_re μ) ▸ (Complex.re_le_norm (-μ)).trans (by rw [norm_neg]))
        linarith only [hd, h1, hc_le]
      obtain ⟨i, rfl⟩ := S.hspec_only u μ hu0 hTu hre
      rw [Complex.norm_real, Real.norm_eq_abs] at hd ⊢
      cases i with
      | weak => exact hS_in
      | amp => exact hA_in
      | frame1 =>
        have h := S.hcentral_out .frame1 (by simp [unstableModes])
        linarith only [hd, h]
      | frame2 =>
        have h := S.hcentral_out .frame2 (by simp [unstableModes])
        linarith only [hd, h]
      | fast =>
        have h := S.hcentral_out .fast (by simp [unstableModes])
        linarith only [hd, h]).symm

end FiveModeData'Unique

/-! #### Uniqueness for `DynStmt2.FiveModeData` -/

section FiveModeDataUnique

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
  (S : FiveModeData ν β a wPin D)

lemma FiveModeData.phi_ne_zero (i : ModeIdx) : (S.phi i : H2Space a) ≠ 0 := by
  intro h0
  have h := S.hbiorth i i
  rw [h0, map_zero] at h
  simp only [ite_true] at h
  exact zero_ne_one h

lemma FiveModeData.phi_star (i : ModeIdx) :
    star (S.phi i : H2Space a) = (S.phi i : H2Space a) :=
  pair_star_eq_of_ouRep_im_eq_zero D.ha (S.hphi_real i)

lemma FiveModeData.eigenspace_dim_one (i : ModeIdx)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a)) :
    (u : H2Space a) = S.psi i (u : H2Space a) • (S.phi i : H2Space a) := by
  have hfix : rieszP D.res (S.eig i : ℂ) (S.rad i) (u : H2Space a) = (u : H2Space a) :=
    rieszP_eigen_in D.hres (S.hrad_pos i).le (S.hcirc i)
      (D.hres_diff.continuousOn.mono (S.hcirc i)) u heig
      (by rw [dist_self]; exact S.hrad_pos i)
  exact hfix.symm.trans (S.hpsi_riesz i (u : H2Space a))

lemma FiveModeData.real_eigen_col_unique (i : ModeIdx)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a)) :
    (S.psi i (u : H2Space a)).im = 0 ∧
    (u : H2Space a) = ((S.psi i (u : H2Space a)).re : ℂ) • (S.phi i : H2Space a) := by
  have h1 := FiveModeData.eigenspace_dim_one S i u heig
  have him : (S.psi i (u : H2Space a)).im = 0 :=
    smul_im_eq_zero_of_star_eq hstar (FiveModeData.phi_star S i) (FiveModeData.phi_ne_zero S i) h1
  have hre : S.psi i (u : H2Space a) = ((S.psi i (u : H2Space a)).re : ℂ) :=
    Complex.ext rfl (by simp [him])
  exact ⟨him, by rwa [hre] at h1⟩

lemma FiveModeData.real_eigen_supnorm_unique_sign (i : ModeIdx)
    (hi : i = .weak ∨ i = .fast)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hstar : star (u : H2Space a) = (u : H2Space a))
    (hnorm : ‖(u : H2Space a)‖ = 1) :
    (u : H2Space a) = (S.phi i : H2Space a) ∨ (u : H2Space a) = -(S.phi i : H2Space a) := by
  obtain ⟨_, hsc⟩ := FiveModeData.real_eigen_col_unique S i u heig hstar
  set c : ℝ := (S.psi i (u : H2Space a)).re
  change (u : H2Space a) = (c : ℂ) • (S.phi i : H2Space a) at hsc
  have hφ1 : ‖(S.phi i : H2Space a)‖ = 1 := by
    rcases hi with rfl | rfl
    · exact S.hnorm_weak
    · exact S.hnorm_fast
  have habs : |c| = 1 := by
    have h1 := congrArg norm hsc
    rw [hnorm, norm_smul, hφ1, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.symm
  rcases eq_or_eq_neg_of_abs_eq habs with hc | hc
  · left; rw [hsc, hc, Complex.ofReal_one, one_smul]
  · right; rw [hsc, hc, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

lemma FiveModeData.amp_eigen_unique (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig .amp : ℂ) • (u : H2Space a))
    (h0 : ouRep D.ha (u : H2Space a).1 0 = 1) :
    u = S.phi .amp := by
  have h1 := FiveModeData.eigenspace_dim_one S .amp u heig
  have huf := mem_formDomain_of_ouDomain D.ha ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩
  have hpf := mem_formDomain_of_ouDomain D.ha
    ⟨(S.phi .amp : H2Space a).1, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩
  have hp0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
    Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
  have hrep : ouRep D.ha (u : H2Space a).1 0 =
      S.psi .amp (u : H2Space a) * ouRep D.ha (S.phi .amp : H2Space a).1 0 := by
    have hfst : (u : H2Space a).1 = S.psi .amp (u : H2Space a) • (S.phi .amp : H2Space a).1 :=
      congrArg Prod.fst h1
    rw [hfst]
    exact ouRep_smul_of_mem D.ha _ hpf (hfst ▸ huf) le_rfl
  rw [h0, hp0, mul_one] at hrep
  apply Subtype.ext
  rw [h1, ← hrep, one_smul]

lemma FiveModeData.frame_eigen_unique (i : ModeIdx)
    (hi : i = .frame1 ∨ i = .frame2)
    (u : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp u = (S.eig i : ℂ) • (u : H2Space a))
    (hpin : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (u : H2Space a) = 1)
    (hpin_real_phi : (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a)).im = 0) :
    u = S.phi i := by
  have h1 := FiveModeData.eigenspace_dim_one S i u heig
  have hφ_pin : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a) = 1 := by
    apply Complex.ext
    · rcases hi with rfl | rfl
      · exact S.hnorm_frame1
      · exact S.hnorm_frame2
    · exact hpin_real_phi
  have hlin : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (u : H2Space a) =
      S.psi i (u : H2Space a) *
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a) := by
    have hu2 : (u : H2Space a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨(u : H2Space a).2, (Submodule.mem_prod.mp u.2).2⟩
    have hp2 : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    have hraw_u := R10.pinRawX_eq_pinRawCLM (ha := D.ha) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hu2
    have hraw_p := R10.pinRawX_eq_pinRawCLM (ha := D.ha) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hp2
    unfold R10.pinX
    rw [hraw_u, hraw_p]
    calc R10.pinRawCLM a wPin (refP ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (u : H2Space a) /
          (R10.pinNormDenom wPin (refP ν β) (profW' ν β) : ℂ)
        = R10.pinRawCLM a wPin (refP ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
            (S.psi i (u : H2Space a) • (S.phi i : H2Space a)) /
          (R10.pinNormDenom wPin (refP ν β) (profW' ν β) : ℂ) :=
            congrArg (fun v => R10.pinRawCLM a wPin (refP ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 v /
              (R10.pinNormDenom wPin (refP ν β) (profW' ν β) : ℂ)) h1
      _ = S.psi i (u : H2Space a) *
          (R10.pinRawCLM a wPin (refP ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (S.phi i : H2Space a) /
          (R10.pinNormDenom wPin (refP ν β) (profW' ν β) : ℂ)) := by
            rw [map_smul, smul_eq_mul, mul_div_assoc]
  rw [hpin, hφ_pin, mul_one] at hlin
  apply Subtype.ext
  rw [h1, ← hlin, one_smul]

lemma FiveModeData.dual_row_unique_of_riesz (i : ModeIdx) {ψ : H2Space a →L[ℂ] ℂ}
    (hψ : ∀ U, rieszP D.res (S.eig i : ℂ) (S.rad i) U = ψ U • (S.phi i : H2Space a)) :
    ψ = S.psi i := by
  apply ContinuousLinearMap.ext; intro U
  have h1 : (ψ U - S.psi i U) • (S.phi i : H2Space a) = 0 := by
    rw [sub_smul, ← hψ U, ← S.hpsi_riesz i U, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (FiveModeData.phi_ne_zero S i))

lemma FiveModeData.dual_row_unique_of_eigenrow (i : ModeIdx) {ψ : H2Space a →L[ℂ] ℂ}
    (h1 : ψ (S.phi i : H2Space a) = 1)
    (heig : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha), ψ (D.linOp U) = (S.eig i : ℂ) * ψ (U : H2Space a)) :
    ψ = S.psi i := by
  have hrank : Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
    have hrange : LinearMap.range
        (rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →ₗ[ℂ] H2Space a) =
        Submodule.span ℂ {(S.phi i : H2Space a)} := by
      apply le_antisymm
      · rintro _ ⟨U, rfl⟩
        change rieszP D.res (S.eig i : ℂ) (S.rad i) U ∈ Submodule.span ℂ {(S.phi i : H2Space a)}
        rw [S.hpsi_riesz i U]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨(S.phi i : H2Space a), by
          change rieszP D.res (S.eig i : ℂ) (S.rad i) (S.phi i : H2Space a) = (S.phi i : H2Space a)
          rw [S.hpsi_riesz i, S.hbiorth i i]; simp only [ite_true, one_smul]⟩
    rw [hrange, finrank_span_singleton (FiveModeData.phi_ne_zero S i)]
  have honly : ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (μ : ℂ),
      (u : H2Space a) ≠ 0 → D.linOp u = μ • (u : H2Space a) →
      dist μ (S.eig i : ℂ) < S.rad i → μ = (S.eig i : ℂ) := fun _ _ hu0 hTu hd =>
    eigenvalue_unique_of_rank_one_riesz D.hres D.hres_diff (S.hrad_pos i) (S.hcirc i) hrank
      (FiveModeData.phi_ne_zero S i) (S.hphi_eig i) (by rw [dist_self]; exact S.hrad_pos i) hu0 hTu hd
  obtain ⟨ψ₀, hψ₀_fac, _, _, hψ₀_uniq⟩ :=
    rank_one_eigenrow D.hres D.hres_open D.hres_diff D.hres_cpt
      (S.hrad_pos i) (S.hcirc i) hrank honly (by rw [dist_self]; exact S.hrad_pos i)
      (S.phi i) (FiveModeData.phi_ne_zero S i) (S.hphi_eig i)
  have hψ₀_eq : ψ₀ = S.psi i := FiveModeData.dual_row_unique_of_riesz S i hψ₀_fac
  have h := hψ₀_uniq ψ heig
  rw [h1, one_smul, hψ₀_eq] at h
  exact h

end FiveModeDataUnique

end Uniqueness

/-! ### Section 2: `canonPF'`-Forms of Counted Parts III–IV Snapshot Theorems -/

section CanonPFForms

/-- For any fixed `ν ∈ [1/2, 1]` and threshold `A : ℝ`, `refA ν β ≥ A` for all large `β`. -/
lemma refA_eventually_ge {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (A : ℝ) :
    ∃ β_A : ℝ, ∀ β ≥ β_A, A ≤ refA ν β := by
  obtain ⟨KN, _, hsc⟩ := family_scale_data canonColdFamily 1 one_pos
  obtain ⟨_, _, β_m, hm⟩ := hsc KN le_rfl
  refine ⟨max β_m (Real.exp A), fun β hβ => ?_⟩
  have hβm : β_m ≤ β := (le_max_left _ _).trans hβ
  have hβe : Real.exp A ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨_, _, _, _, _, _, _, _, _, ha_log, _, _, _, _, _, _⟩ := hm β hβm ν ⟨hν1, hν2⟩
  have hA : A ≤ Real.log β := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos A) hβe)).mpr hβe
  exact hA.trans ha_log

/-- For any `c > 0`, `k : ℕ`, and fixed `ν ∈ [1/2, 1]`, `c * (refA ν β)^k < Canon.Ps canonK canonK' ν β`
for all sufficiently large `β`. -/
lemma poly_lt_canonPs_eventually {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ β_c : ℝ, ∀ β ≥ β_c, c * refA ν β ^ k < Canon.Ps canonK canonK' ν β := by
  obtain ⟨A₁, hA₁⟩ := eventually_pow_le_exp_half k (c := 4 * c) (by positivity)
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2 (max A₁ 2)
  obtain ⟨KN, _, hsc⟩ := family_scale_data canonColdFamily 1 one_pos
  obtain ⟨_, _, β_m, hm⟩ := hsc KN le_rfl
  refine ⟨max β_A β_m, fun β hβ => ?_⟩
  have hβA : β_A ≤ β := le_trans (le_max_left _ _) hβ
  have hβm : β_m ≤ β := le_trans (le_max_right _ _) hβ
  have ha_ge : max A₁ 2 ≤ refA ν β := hβ_A β hβA
  have ha1 : 1 ≤ refA ν β := le_trans (by norm_num) (le_trans (le_max_right A₁ 2) ha_ge)
  obtain ⟨ξm, hξm, hmax, _, _, _, hPs0, _, _, _, _, hPs_rat, _, _, _, _, _⟩ :=
    hm β hβm ν ⟨hν1, hν2⟩
  have hPs_eq : Canon.Ps canonK canonK' ν β = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm :=
    Canon.Ps_eq_of_maximizer hξm hmax
  have hPs_ge_half : refP ν β / 2 ≤ Canon.Ps canonK canonK' ν β := by
    change refP ν β ≤ 2 * asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm at hPs_rat
    rw [hPs_eq]
    linarith only [hPs_rat]
  have hexp_le : Real.exp (refA ν β / 2) ≤ refP ν β := by
    have h1 : Real.sqrt (refA ν β) * Real.exp (refA ν β / 2) ≤ refP ν β := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt (refA ν β) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have he : 0 < Real.exp (refA ν β / 2) := Real.exp_pos _
    have h2 : Real.exp (refA ν β / 2) ≤ Real.sqrt (refA ν β) * Real.exp (refA ν β / 2) :=
      le_mul_of_one_le_left he.le hsq
    linarith only [h1, h2]
  have hA := hA₁ (refA ν β) (le_trans (le_max_left A₁ 2) ha_ge)
  have hpos : 0 < c * refA ν β ^ k := by positivity
  linarith only [hA, hexp_le, hPs_ge_half, hpos]

/-- Helper: 5 strictly increasing reals lying in a 5-element strictly increasing set are equal. -/
private lemma strictMono_five_eq_of_mem {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (ha : a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅)
    (hb : b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < b₄ ∧ b₄ < b₅)
    (m1 : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ ∨ a₁ = b₄ ∨ a₁ = b₅)
    (m2 : a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃ ∨ a₂ = b₄ ∨ a₂ = b₅)
    (m3 : a₃ = b₁ ∨ a₃ = b₂ ∨ a₃ = b₃ ∨ a₃ = b₄ ∨ a₃ = b₅)
    (m4 : a₄ = b₁ ∨ a₄ = b₂ ∨ a₄ = b₃ ∨ a₄ = b₄ ∨ a₄ = b₅)
    (m5 : a₅ = b₁ ∨ a₅ = b₂ ∨ a₅ = b₃ ∨ a₅ = b₄ ∨ a₅ = b₅) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ := by
  have ge1 : b₁ ≤ a₁ := by rcases m1 with h | h | h | h | h <;> linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, h]
  have ge2 : b₂ ≤ a₂ := by rcases m2 with h | h | h | h | h <;> linarith only [ha.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ge1, h]
  have ge3 : b₃ ≤ a₃ := by rcases m3 with h | h | h | h | h <;> linarith only [ha.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ge2, h]
  have ge4 : b₄ ≤ a₄ := by rcases m4 with h | h | h | h | h <;> linarith only [ha.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ge3, h]
  have ge5 : b₅ ≤ a₅ := by rcases m5 with h | h | h | h | h <;> linarith only [ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ge4, h]
  have le5 : a₅ ≤ b₅ := by rcases m5 with h | h | h | h | h <;> linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, h]
  have e5 : a₅ = b₅ := le_antisymm le5 ge5
  have le4 : a₄ ≤ b₄ := by rcases m4 with h | h | h | h | h <;> linarith only [ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, e5, h]
  have e4 : a₄ = b₄ := le_antisymm le4 ge4
  have le3 : a₃ ≤ b₃ := by rcases m3 with h | h | h | h | h <;> linarith only [ha.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, e4, h]
  have e3 : a₃ = b₃ := le_antisymm le3 ge3
  have le2 : a₂ ≤ b₂ := by rcases m2 with h | h | h | h | h <;> linarith only [ha.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, e3, h]
  have e2 : a₂ = b₂ := le_antisymm le2 ge2
  have le1 : a₁ ≤ b₁ := by rcases m1 with h | h | h | h | h <;> linarith only [ha.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, e2, h]
  have e1 : a₁ = b₁ := le_antisymm le1 ge1
  exact ⟨e1, e2, e3, e4, e5⟩

/-! #### 1. `canonPF'_frozenall_five` (`frozenallv4:five`, `SpecChain10.frozenallv4_five_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Theorem `frozenallv4:five`** (`SpecChain10.frozenallv4_five_family`):
all five eigenvalue asymptotics and Riesz projection operator-norm bounds stated directly for
`PF := canonPF' hL1 hL2 hwPin`, `D := PF.coupled β hβ`, `S := PF.five β hβ` (zero existential
operators, profiles, resolvents, or projections). -/
theorem canonPF'_frozenall_five {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (C_f CN_f KN : ℝ) (DN : ℕ) (βstar : ℝ),
      0 < Canon.innerOmega1 ν ∧ 0 < C_f ∧ 0 < CN_f ∧ 1 ≤ KN ∧ canonBetaMin ν ≤ βstar ∧
      Tendsto (fun β => Canon.lamS canonK canonK' ν β *
        ((1 - ν) * Canon.Ps canonK canonK' ν β / refA ν β ^ 4)) atTop (𝓝 (-1)) ∧
      Tendsto (fun β => Canon.lamA canonK canonK' ν β / refMu ν β) atTop (𝓝 ν⁻¹) ∧
      Tendsto (fun β => Canon.lam1 canonK canonK' ν β / refA ν β) atTop (𝓝 1) ∧
      Tendsto (fun β => Canon.lam2 canonK canonK' ν β / refA ν β) atTop (𝓝 2) ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        0 < Ps ∧
        S.eig .weak < 0 ∧ 0 < S.eig .amp ∧ S.eig .amp < S.eig .frame1 ∧
        S.eig .frame1 < S.eig .frame2 ∧ S.eig .frame2 < S.eig .fast ∧
        |S.eig .fast / Ps ^ 2 - Canon.innerOmega1 ν| ≤ CN_f * a ^ 44 / Ps ∧
        ‖rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)‖ +
          ‖rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)‖ +
          ‖rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)‖ +
          ‖rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)‖ ≤ KN * (a + 1) ^ DN ∧
        ‖rieszP D.res (S.eig .fast : ℂ) (S.rad .fast)‖ ≤ C_f := by
  obtain ⟨hν1, hν2, hL2'⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hfive_all := (SpecChain.frozenallv4_five_family canonColdFamily).choose_spec.2 hL1 hL2'
  obtain ⟨_, _, Ω₁, ρ_f, C_f, CN_f, KN, DN, β₀,
    hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, hKN, huniq_Ω,
    Ps_fn, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn,
    htS, htA, ht1, ht2, hfive⟩ := hfive_all
  have hΩ_eq : Canon.innerOmega1 ν = Ω₁ := Canon.innerOmega1_eq hΩ₁ huniq_Ω
  obtain ⟨β_a800, ha800_ev⟩ := refA_eventually_ge hν1 hν2.le 800
  obtain ⟨β_rf, hrf_ev⟩ := poly_lt_canonPs_eventually hν1 hν2.le 44 (c := CN_f / ρ_f) (by positivity)
  set βstar : ℝ := max (max β₀ (canonBetaMin ν)) (max β_a800 β_rf)
  have hβstar_ge : canonBetaMin ν ≤ βstar := le_trans (le_max_right _ _) (le_max_left _ _)
  have hid : ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
      let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
      let S := (canonPF' hL1 hL2 hwPin).five β hβ
      Ps_fn β = Canon.Ps canonK canonK' ν β ∧
      lamS_fn β = S.eig .weak ∧
      lamA_fn β = S.eig .amp ∧
      lam1_fn β = S.eig .frame1 ∧
      lam2_fn β = S.eig .frame2 ∧
      lamF_fn β = S.eig .fast ∧
      0 < Ps_fn β ∧
      |lamF_fn β / Ps_fn β ^ 2 - Ω₁| ≤ CN_f * refA ν β ^ 44 / Ps_fn β ∧
      ‖rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)‖ +
        ‖rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)‖ +
        ‖rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)‖ +
        ‖rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)‖ ≤ KN * (refA ν β + 1) ^ DN ∧
      ‖rieszP D.res (S.eig .fast : ℂ) (S.rad .fast)‖ ≤ C_f := by
    intro β hβ hβs
    have hβ0 : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
    have ha800 : 800 ≤ refA ν β := ha800_ev β (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs))
    have hrf_lt : (CN_f / ρ_f) * refA ν β ^ 44 < Canon.Ps canonK canonK' ν β :=
      hrf_ev β (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs))
    set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    set S := (canonPF' hL1 hL2 hwPin).five β hβ
    obtain ⟨ha, Pr, R, hPE, hPμ, hPF, HR, hPs0, ⟨ξm, hξm, hmax, hPs_eq⟩,
      hS_neg, hA_pos, hA1, h12, h2F, hexh,
      hSpS, hdS, _, _, hSpA, hdA, _, _, hSp1, hd1, _, _, hSp2, hd2, _, _,
      hSpF, hrF, _, hrankF, hN4, hNF⟩ := hfive β hβ0
    have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
      Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
    rw [hL_eq] at HR hexh hSpS hSpA hSp1 hSp2 hSpF
    have hPs_can : Ps_fn β = Canon.Ps canonK canonK' ν β := by
      rw [hPs_eq, ← Canon.Ps_eq_of_maximizer hξm hmax]
    have hS_not_nonEig : ∀ i : ModeIdx, (S.eig i : ℂ) ∉ nonEig D.linOp := fun i hne =>
      S.phi_ne_zero i (hne (S.phi i) (S.hphi_eig i))
    have hS_re : ∀ i : ModeIdx, -(refA ν β / 32) ≤ (S.eig i : ℂ).re := fun i => by
      rw [Complex.ofReal_re]
      have hst := S.heig_strict
      have hwc : |S.eig .weak| < (1 / 32 : ℝ) * refA ν β := S.hcentral_in .weak (by simp [centralModes])
      cases i with
      | weak => linarith only [(abs_lt.mp hwc).1]
      | amp => linarith only [hst.2.1, ha800]
      | frame1 => linarith only [hst.2.1, hst.2.2.1, ha800]
      | frame2 => linarith only [hst.2.1, hst.2.2.1, hst.2.2.2.1, ha800]
      | fast => linarith only [hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, ha800]
    have hmem_S : ∀ i : ModeIdx, S.eig i = lamS_fn β ∨ S.eig i = lamA_fn β ∨
        S.eig i = lam1_fn β ∨ S.eig i = lam2_fn β ∨ S.eig i = lamF_fn β := fun i => by
      have h := (hexh (S.eig i : ℂ) (hS_re i)).mp (hS_not_nonEig i)
      rcases h with h | h | h | h | h
      · exact Or.inl (Complex.ofReal_injective h)
      · exact Or.inr (Or.inl (Complex.ofReal_injective h))
      · exact Or.inr (Or.inr (Or.inl (Complex.ofReal_injective h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Complex.ofReal_injective h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Complex.ofReal_injective h))))
    have hfive_eq := strictMono_five_eq_of_mem
      ⟨by linarith only [S.heig_strict.1, S.heig_strict.2.1],
       S.heig_strict.2.2.1, S.heig_strict.2.2.2.1, S.heig_strict.2.2.2.2⟩
      ⟨by linarith only [hS_neg, hA_pos], hA1, h12, h2F⟩
      (hmem_S .weak) (hmem_S .amp) (hmem_S .frame1) (hmem_S .frame2) (hmem_S .fast)
    have hr_can := canonPF'_riesz_eq_canon hL1 hL2 hwPin β hβ
    have hRS : rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖) =
        rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) :=
      (rieszP_eq_of_isResolventOn D HR (by positivity) hSpS).trans hr_can.1.symm
    have hRA : rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2)) =
        rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) := by
      have hrA : 0 ≤ 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) :=
        le_trans (abs_nonneg _) hdA.le
      exact (rieszP_eq_of_isResolventOn D HR hrA hSpA).trans hr_can.2.1.symm
    have hR1 : rieszP R (refA ν β : ℂ) (refA ν β / 8) =
        rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1) :=
      (rieszP_eq_of_isResolventOn D HR (by change 0 ≤ refA ν β / 8; linarith only [ha800]) hSp1).trans hr_can.2.2.1.symm
    have hR2 : rieszP R (2 * (refA ν β : ℂ)) (refA ν β / 8) =
        rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2) :=
      (rieszP_eq_of_isResolventOn D HR (by change 0 ≤ refA ν β / 8; linarith only [ha800]) hSp2).trans hr_can.2.2.2.1.symm
    have hRF_eq : rieszP R (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps_fn β ^ 2) =
        rieszP D.res (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps_fn β ^ 2) :=
      rieszP_eq_of_isResolventOn D HR (by positivity) hSpF
    rw [hRF_eq] at hrankF hNF
    have hRF : rieszP D.res (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps_fn β ^ 2) =
        rieszP D.res (S.eig .fast : ℂ) (S.rad .fast) := by
      refine S.rieszP_eq_of_rank_one_enclosing .fast (mul_pos hρ_f (sq_pos_of_pos hPs0)) hSpF hrankF ?_
      rw [hfive_eq.2.2.2.2, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hPs2 : 0 < Ps_fn β ^ 2 := sq_pos_of_pos hPs0
      have h1 : CN_f * refA ν β ^ 44 / Ps_fn β < ρ_f := by
        rw [div_lt_iff₀ hPs0]
        rw [← hPs_can] at hrf_lt
        have := (div_mul_eq_mul_div CN_f ρ_f (refA ν β ^ 44)).symm ▸ hrf_lt
        have hmul := (div_lt_iff₀ hρ_f).mp this
        linarith only [hmul]
      have h2 : |lamF_fn β / Ps_fn β ^ 2 - Ω₁| < ρ_f := lt_of_le_of_lt hrF h1
      have h3 := mul_lt_mul_of_pos_right h2 hPs2
      have h4 : |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * Ps_fn β ^ 2 = |lamF_fn β - Ps_fn β ^ 2 * Ω₁| := by
        calc |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * Ps_fn β ^ 2
            = |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * |Ps_fn β ^ 2| := by rw [abs_of_pos hPs2]
          _ = |(lamF_fn β / Ps_fn β ^ 2 - Ω₁) * Ps_fn β ^ 2| := (abs_mul _ _).symm
          _ = |lamF_fn β - Ps_fn β ^ 2 * Ω₁| := by congr 1; field_simp [hPs2.ne']
      rwa [h4] at h3
    change ‖rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)‖ +
        ‖rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))‖ +
        ‖rieszP R (refA ν β : ℂ) (refA ν β / 8)‖ +
        ‖rieszP R (2 * (refA ν β : ℂ)) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN at hN4
    rw [hRS, hRA, hR1, hR2] at hN4
    rw [hRF] at hNF
    exact ⟨hPs_can, hfive_eq.1.symm, hfive_eq.2.1.symm, hfive_eq.2.2.1.symm,
      hfive_eq.2.2.2.1.symm, hfive_eq.2.2.2.2.symm, hPs0, hrF, hN4, hNF⟩
  refine ⟨C_f, CN_f, KN, DN, βstar, by rw [hΩ_eq]; exact hΩ₁, hCf, hCNf, hKN, hβstar_ge,
    ?_, ?_, ?_, ?_, fun β hβ hβs => ?_⟩
  · refine htS.congr' ?_
    filter_upwards [eventually_ge_atTop βstar] with β hβs
    have h := hid β (hβstar_ge.trans hβs) hβs
    change lamS_fn β * ((1 - ν) * Ps_fn β / refA ν β ^ 4) = _
    rw [h.1, h.2.1]; rfl
  · refine htA.congr' ?_
    filter_upwards [eventually_ge_atTop βstar] with β hβs
    have h := hid β (hβstar_ge.trans hβs) hβs
    change lamA_fn β / refMu ν β = _
    rw [h.2.2.1]; rfl
  · refine ht1.congr' ?_
    filter_upwards [eventually_ge_atTop βstar] with β hβs
    have h := hid β (hβstar_ge.trans hβs) hβs
    change lam1_fn β / refA ν β = _
    rw [h.2.2.2.1]; rfl
  · refine ht2.congr' ?_
    filter_upwards [eventually_ge_atTop βstar] with β hβs
    have h := hid β (hβstar_ge.trans hβs) hβs
    change lam2_fn β / refA ν β = _
    rw [h.2.2.2.2.1]; rfl
  · have h := hid β hβ hβs
    have hst := ((canonPF' hL1 hL2 hwPin).five β hβ).heig_strict
    refine ⟨by rw [← h.1]; exact h.2.2.2.2.2.2.1,
      hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, ?_, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
    rw [hΩ_eq, ← h.1, ← h.2.2.2.2.2.1]
    exact h.2.2.2.2.2.2.2.1

/-! #### 2. `canonPF'_frozenall_strip` (`frozenallv4:strip`, `SpecChain10.frozenallv4_strip_family`) -/

set_option maxHeartbeats 1200000 in
/-- **`canonPF'`-form of Proposition `frozenallv4:strip`** (`SpecChain10.frozenallv4_strip_family`):
holomorphy and `j = 0, 1, 2` strip bounds stated directly for
`R_Q := SpecChain.reducedRes D.res S.centralRad` of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_frozenall_strip :
    ∃ (ε_strip : ℝ) (_ : 0 < ε_strip) (hε_le : ε_strip ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_strip)
        {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin),
        have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
        let PF := canonPF' hL1 hL2c hwPin
        ∃ (KN : ℝ) (DN : ℕ) (βstar : ℝ), 1 ≤ KN ∧ canonBetaMin ν ≤ βstar ∧
          ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
            let a := refA ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            let R_Q := SpecChain.reducedRes D.res S.centralRad
            let N := KN * (a + 1) ^ DN
            1 ≤ a ∧
            (∀ z ∈ nonEig D.linOp, R_Q z = D.res z * S.projComp) ∧
            DifferentiableOn ℂ R_Q {z : ℂ | |z.re| < a / 64} ∧
            (∀ σ ∈ Icc (-(a / 128)) (a / 128), ∀ ω : ℝ,
              ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ N * (a + |ω|) ^ (-(3 / 4 : ℝ)) ∧
              ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) ∧
              ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
                2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ)) ∧
              ‖deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I)) ω‖ ≤
                N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) ∧
              ‖deriv (deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I))) ω‖ ≤
                2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ))) ∧
            (∀ ε : ℝ, 0 < ε → ∃ W : ℝ, 0 < W ∧
              ∀ σ ∈ Icc (-(a / 128)) (a / 128), ∀ ω : ℝ, W ≤ |ω| →
                ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ε) := by
  obtain ⟨ε₀, hε₀, hstrip_all⟩ := SpecChain.frozenallv4_strip_family canonColdFamily
  refine ⟨min ε₀ canonEpsStar, lt_min hε₀ canonEpsStar_pos, min_le_right _ _, ?_⟩
  intro ν hL1 hL2 wPin hwPin
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_right ε₀ canonEpsStar))
  have hL20 : ν⁻¹ < 1 + ε₀ := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_left ε₀ canonEpsStar))
  obtain ⟨_, _, KN, DN, β₀, hKN, hstrip⟩ := hstrip_all hL1 hL20
  refine ⟨KN, DN, max β₀ (canonBetaMin ν), hKN, le_max_right _ _, fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2c hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2c hwPin).five β hβ
  obtain ⟨ha, Pr, R, ha1, hPE, hPμ, hPF, HR, _, _, hRQ_mul, hRQ_diff, hRQ_bd, hRQ_dec⟩ :=
    hstrip β (le_trans (le_max_left _ _) hβs)
  change 1 ≤ refA ν β at ha1
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  rw [hL_eq] at HR hRQ_mul
  have hc_rad : S.centralRad = refA ν β / 32 := by
    change (1 / 32 : ℝ) * refA ν β = refA ν β / 32; ring
  have hsph : sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp := hc_rad ▸ S.hcentralCirc
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  have hRQ_eq : EqOn (SpecChain.reducedRes R' (refA ν β / 32))
      (SpecChain.reducedRes D.res S.centralRad) {z : ℂ | |z.re| < refA ν β / 64} := by
    intro z hz
    rw [hc_rad]
    by_cases hlt : ‖z‖ < refA ν β / 32
    · exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [ha1]) hsph (Or.inr hlt)
    · -- `z` has `|z.re| < a / 64` and `‖z‖ ≥ a / 32`: must be in `nonEig D.linOp`!
      have hne : z ∈ nonEig D.linOp := by
        intro u hu
        by_contra hu0
        have hre : -(refA ν β / 32) ≤ z.re := by
          have := (abs_lt.mp (show |z.re| < refA ν β / 64 from hz)).1; linarith only [this, ha1]
        obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu hre
        cases i with
        | weak =>
          have hi := S.hcentral_in .weak (by simp [centralModes])
          rw [hc_rad] at hi
          rw [Complex.norm_real, Real.norm_eq_abs] at hlt
          exact hlt hi
        | amp =>
          have hi := S.hcentral_in .amp (by simp [centralModes])
          rw [hc_rad] at hi
          rw [Complex.norm_real, Real.norm_eq_abs] at hlt
          exact hlt hi
        | frame1 =>
          have hi := S.hcentral_out .frame1 (by simp [unstableModes])
          rw [hc_rad] at hi
          have hpos : 0 < S.eig .frame1 := S.heig_pos .frame1 (by simp [unstableModes])
          rw [abs_of_pos hpos] at hi
          change |(S.eig .frame1 : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, ha1]
        | frame2 =>
          have hi := S.hcentral_out .frame2 (by simp [unstableModes])
          rw [hc_rad] at hi
          have hpos : 0 < S.eig .frame2 := S.heig_pos .frame2 (by simp [unstableModes])
          rw [abs_of_pos hpos] at hi
          change |(S.eig .frame2 : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, ha1]
        | fast =>
          have hi := S.hcentral_out .fast (by simp [unstableModes])
          rw [hc_rad] at hi
          have hpos : 0 < S.eig .fast := S.heig_pos .fast (by simp [unstableModes])
          rw [abs_of_pos hpos] at hi
          change |(S.eig .fast : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, ha1]
      exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [ha1]) hsph (Or.inl hne)
  have hopen_strip : IsOpen {z : ℂ | |z.re| < refA ν β / 64} :=
    isOpen_lt (Complex.continuous_re.abs) continuous_const
  have hderiv_eq : ∀ z ∈ {z : ℂ | |z.re| < refA ν β / 64},
      deriv (SpecChain.reducedRes D.res S.centralRad) z =
        deriv (SpecChain.reducedRes R' (refA ν β / 32)) z := fun z hz =>
    (Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (hopen_strip.mem_nhds hz) fun w hw => (hRQ_eq hw).symm))
  have hderiv2_eq : ∀ z ∈ {z : ℂ | |z.re| < refA ν β / 64},
      deriv (deriv (SpecChain.reducedRes D.res S.centralRad)) z =
        deriv (deriv (SpecChain.reducedRes R' (refA ν β / 32))) z := fun z hz =>
    (Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (hopen_strip.mem_nhds hz) fun w hw => hderiv_eq w hw))
  refine ⟨ha1, ?_, hRQ_diff.congr (fun z hz => (hRQ_eq hz).symm), ?_, ?_⟩
  · intro z hz
    have h1 : SpecChain.reducedRes R' (refA ν β / 32) z = R' z * (1 - rieszP R' 0 (refA ν β / 32)) :=
      hRQ_mul z hz
    rw [reducedRes_eq_of_isResolventOn D HR' (by linarith only [ha1]) hsph (Or.inl hz),
      res_eq_of_isResolventOn D HR' hz,
      rieszP_eq_of_isResolventOn D HR' (by linarith only [ha1]) hsph, ← hc_rad] at h1
    exact h1
  · intro σ hσ ω
    have hσ_mem : (σ : ℂ) + (ω : ℂ) * I ∈ {z : ℂ | |z.re| < refA ν β / 64} := by
      show |((σ : ℂ) + (ω : ℂ) * I).re| < refA ν β / 64
      have hre : ((σ : ℂ) + (ω : ℂ) * I).re = σ := by simp
      rw [hre, abs_lt]; constructor <;> linarith only [hσ.1, hσ.2, ha1]
    have hline_eq : (fun t : ℝ => SpecChain.reducedRes D.res S.centralRad ((σ : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => SpecChain.reducedRes R' (refA ν β / 32) ((σ : ℂ) + (t : ℂ) * I)) := by
      funext t
      have ht_mem : (σ : ℂ) + (t : ℂ) * I ∈ {z : ℂ | |z.re| < refA ν β / 64} := by
        show |((σ : ℂ) + (t : ℂ) * I).re| < refA ν β / 64
        have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
        rw [hre, abs_lt]; constructor <;> linarith only [hσ.1, hσ.2, ha1]
      exact (hRQ_eq ht_mem).symm
    obtain ⟨b0, b1, b2, bt1, bt2⟩ := hRQ_bd σ hσ ω
    change ‖SpecChain.reducedRes D.res S.centralRad ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ _ ∧
      ‖deriv (SpecChain.reducedRes D.res S.centralRad) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ _ ∧
      ‖deriv (deriv (SpecChain.reducedRes D.res S.centralRad)) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ _ ∧
      ‖deriv (fun t : ℝ => SpecChain.reducedRes D.res S.centralRad ((σ : ℂ) + (t : ℂ) * I)) ω‖ ≤ _ ∧
      ‖deriv (deriv (fun t : ℝ => SpecChain.reducedRes D.res S.centralRad ((σ : ℂ) + (t : ℂ) * I))) ω‖ ≤ _
    rw [← hRQ_eq hσ_mem, hderiv_eq _ hσ_mem, hderiv2_eq _ hσ_mem, hline_eq]
    exact ⟨b0, b1, b2, bt1, bt2⟩
  · intro ε hε
    obtain ⟨W, hW, hdec⟩ := hRQ_dec ε hε
    refine ⟨W, hW, fun σ hσ ω hω => ?_⟩
    have hσ_mem : (σ : ℂ) + (ω : ℂ) * I ∈ {z : ℂ | |z.re| < refA ν β / 64} := by
      show |((σ : ℂ) + (ω : ℂ) * I).re| < refA ν β / 64
      have hre : ((σ : ℂ) + (ω : ℂ) * I).re = σ := by simp
      rw [hre, abs_lt]; constructor <;> linarith only [hσ.1, hσ.2, ha1]
    change ‖SpecChain.reducedRes D.res S.centralRad ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ε
    rw [← hRQ_eq hσ_mem]
    exact hdec σ hσ ω hω

/-! #### 3. `canonPF'_frozenall_kernel` (`frozenallv4:kernel`, `SpecChain10.frozenallv4_kernel_family`) -/

set_option maxHeartbeats 1200000 in
/-- **`canonPF'`-form of Corollary `frozenallv4:kernel`** (`SpecChain10.frozenallv4_kernel_family`):
inverse Fourier kernel `K_Q` directly for `R_Q := SpecChain.reducedRes D.res S.centralRad` of
`PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_frozenall_kernel :
    ∃ (ε_kern : ℝ) (_ : 0 < ε_kern) (hε_le : ε_kern ≤ canonEpsStar),
      ∀ {ν c : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_kern)
        (hc0 : 0 < c) (hcb : c < 1 / 128)
        {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin),
        have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
        let PF := canonPF' hL1 hL2c hwPin
        ∃ (K_pt : ℝ) (D_pt : ℕ) (K_q : ℕ → ℝ) (βstar : ℝ),
          0 < K_pt ∧ (∀ q, 0 < K_q q) ∧ canonBetaMin ν ≤ βstar ∧
          ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
            let a := refA ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            let R_Q := SpecChain.reducedRes D.res S.centralRad
            ∃ K_Q : ℝ → H2Space a →L[ℂ] H2Space a,
              Integrable K_Q ∧
              (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K_Q t =
                R_Q ((ω : ℂ) * I)) ∧
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp ((1 / 128 : ℝ) * a * |t|) * ‖K_Q t‖ ≤ K_pt * (a + 1) ^ D_pt) ∧
              (∀ q : ℕ,
                Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_Q t‖) ∧
                ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_Q t‖ ≤
                  (K_q q * (a + 1) ^ D_pt) * a ^ (-(q : ℤ))) := by
  obtain ⟨ε₀, hε₀, hkern_all⟩ := SpecChain.frozenallv4_kernel_family canonColdFamily
  refine ⟨min ε₀ canonEpsStar, lt_min hε₀ canonEpsStar_pos, min_le_right _ _, ?_⟩
  intro ν c hL1 hL2 hc0 hcb wPin hwPin
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_right ε₀ canonEpsStar))
  have hL20 : ν⁻¹ < 1 + ε₀ := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_left ε₀ canonEpsStar))
  obtain ⟨_, _, K_pt, D_pt, K_q, β₀, hKpt, hKq, hkern⟩ := hkern_all hL1 hL20 hc0 hcb
  refine ⟨K_pt, D_pt, K_q, max β₀ (canonBetaMin ν), hKpt, hKq, le_max_right _ _, fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2c hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2c hwPin).five β hβ
  obtain ⟨ha, Pr, R, K_Q, hPE, hPμ, hPF, HR, hint, hFT, hpt, hmom⟩ :=
    hkern β (le_trans (le_max_left _ _) hβs)
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  rw [hL_eq] at HR
  have hc_rad : S.centralRad = refA ν β / 32 := by
    change (1 / 32 : ℝ) * refA ν β = refA ν β / 32; ring
  have hsph : sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp := hc_rad ▸ S.hcentralCirc
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  refine ⟨K_Q, hint, fun ω => (hFT ω).trans ?_, hpt, hmom⟩
  change SpecChain.reducedRes R' (refA ν β / 32) ((ω : ℂ) * I) =
    SpecChain.reducedRes D.res S.centralRad ((ω : ℂ) * I)
  rw [hc_rad]
  by_cases hlt : ‖(ω : ℂ) * I‖ < refA ν β / 32
  · exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph (Or.inr hlt)
  · have hne : (ω : ℂ) * I ∈ nonEig D.linOp := by
      intro u hu
      by_contra hu0
      have hre : -(refA ν β / 32) ≤ ((ω : ℂ) * I).re := by
        have : ((ω : ℂ) * I).re = 0 := by simp
        rw [this]; linarith only [D.ha]
      obtain ⟨i, hi⟩ := S.hspec_only u ((ω : ℂ) * I) hu0 hu hre
      have hre0 : S.eig i = 0 := by
        have := congrArg Complex.re hi
        simpa using this.symm
      cases i with
      | weak => linarith only [S.heig_strict.1, hre0]
      | amp => linarith only [S.heig_strict.2.1, hre0]
      | frame1 => linarith only [S.heig_strict.2.1, S.heig_strict.2.2.1, hre0]
      | frame2 => linarith only [S.heig_strict.2.1, S.heig_strict.2.2.1, S.heig_strict.2.2.2.1, hre0]
      | fast => linarith only [S.heig_strict.2.1, S.heig_strict.2.2.1, S.heig_strict.2.2.2.1, S.heig_strict.2.2.2.2, hre0]
    exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph (Or.inl hne)

/-! #### Helper: align `CentralSp5/6/7` central eigenpairs `(φS, φA, ψA)` with any `FiveModeData'` -/

set_option maxHeartbeats 1200000 in
/-- Aligns the central eigenpairs `(φS, φA, ψA)` from `CentralSp5/6/7` with any
`D : ProfileCoupledData ν β (refA ν β)` and `S : FiveModeData' ν β (refA ν β) wPin D` whose
profile and linear operator agree with `Canon.prof` / `Canon.L`. Parameterizing over `(D, S)`
avoids unfolding `canonPF'` inside the helper signature. -/
private lemma align_centralSp_modes {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData' ν β (refA ν β) wPin D)
    (hν2 : ν < 1)
    (hD_E : D.prof.E = (Canon.prof canonK canonK' ν β).E)
    (hD_L : D.linOp = Canon.L canonK canonK' ν β D.hν1 D.hν2 D.ha)
    (hc_rad : S.centralRad = (1 / 32 : ℝ) * refA ν β)
    {Pr : CoupledProfile}
    {R : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)}
    {Ps lamS lamA N₀ : ℝ}
    {φS φA : (ouDomain D.ha).prod (ouDomain D.ha)}
    {ψA : H2Space (refA ν β) →L[ℂ] ℂ}
    (hPE : Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν))
    (hPμ : Pr.μ = mMu canonK ν (refA ν β) (mZero canonK canonK' β ν).2.2.1)
    (hPF : ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
    (ha800 : 800 ≤ refA ν β) (hPs0 : 0 < Ps)
    (hN₀_a : 24 * N₀ * (1 - ν) < refA ν β ^ 2)
    (hN₀_P : 12 * N₀ * refA ν β ^ 2 / Ps < refA ν β / 32)
    (HR : IsResolventOn
      (coupledLin D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)))
      (nonEig (coupledLin D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)))) R)
    (hlamS_neg : lamS < 0) (hlamS_le1 : |lamS| ≤ 1)
    (hlamS_asymp : |lamS * ((1 - ν) * Ps / refA ν β ^ 4) + 1| ≤ 1 / 2)
    (hφS_eig : coupledOp D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) φS =
      (lamS : ℂ) • (φS : H2Space (refA ν β)))
    (hφS_norm : ‖(φS : H2Space (refA ν β))‖ = 1)
    (hφS_star : star (φS : H2Space (refA ν β)) = (φS : H2Space (refA ν β)))
    (hlamA_lt : |lamA| < 2 * refA ν β * N₀ / kumG (refA ν β / 2))
    (hrA_le : 2 * refA ν β * N₀ / kumG (refA ν β / 2) ≤ 12 * N₀ * refA ν β ^ 2 / Ps)
    (hφA_eig : coupledOp D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) φA =
      (lamA : ℂ) • (φA : H2Space (refA ν β)))
    (hφA_0 : ouRep D.ha (φA : H2Space (refA ν β)).1 0 = 1) :
    Pr.E = D.prof.E ∧
    (∀ z ∈ nonEig D.linOp, R z = D.res z) ∧
    lamS = S.eig .weak ∧
    lamA = S.eig .amp ∧
    φA = S.phi .amp ∧
    (∃ cS : ℝ, |cS| ≤ 1 ∧ (S.phi .weak : H2Space (refA ν β)) = (cS : ℂ) • (φS : H2Space (refA ν β))) ∧
    2 * refA ν β * N₀ / kumG (refA ν β / 2) < |S.eig .weak| ∧
    (sphere (0 : ℂ) (2 * refA ν β * N₀ / kumG (refA ν β / 2)) ⊆ nonEig D.linOp →
      (∀ g, rieszP R 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g =
          ψA g • (φA : H2Space (refA ν β))) →
      rieszP R 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) =
        rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) ∧
      ψA = S.psi .amp) := by
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hL_eq : coupledLin D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    (Canon.coupledLin_eq_canonL D.hν1 D.hν2 D.ha hPE hPμ hPF).trans hD_L.symm
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE, hD_E]
    exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R := by rwa [hL_eq] at HR
  have hR_eq : ∀ z ∈ nonEig D.linOp, R z = D.res z := fun z hz =>
    res_eq_of_isResolventOn D HR' hz
  have hφS_eig' : D.linOp φS = (lamS : ℂ) • (φS : H2Space (refA ν β)) := by
    change coupledLin D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm _ _ φS = _ at hφS_eig
    rwa [hL_eq] at hφS_eig
  have hφA_eig' : D.linOp φA = (lamA : ℂ) • (φA : H2Space (refA ν β)) := by
    change coupledLin D.ha D.hν1 D.hν2 Pr.Vm Pr.Bm _ _ φA = _ at hφA_eig
    rwa [hL_eq] at hφA_eig
  have hφS_ne : (φS : H2Space (refA ν β)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; norm_num at hφS_norm
  have hφA_ne : (φA : H2Space (refA ν β)) ≠ 0 := by
    intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hφA_0
    exact zero_ne_one hφA_0
  have hlamS_eq : lamS = S.eig .weak := by
    have hre : -(refA ν β / 32) ≤ (lamS : ℂ).re := by
      rw [Complex.ofReal_re]; linarith only [(abs_le.mp hlamS_le1).1, ha800]
    obtain ⟨i, hi⟩ := S.hspec_only φS (lamS : ℂ) hφS_ne hφS_eig' hre
    have hie := Complex.ofReal_injective hi
    have hst := S.heig_strict
    cases i with
    | weak => exact hie
    | amp => linarith only [hie, hlamS_neg, hst.2.1]
    | frame1 => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1]
    | frame2 => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1, hst.2.2.2.1]
    | fast => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2]
  have hlamS_abs_ge : refA ν β ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS| := by
    have h1 := (abs_le.mp hlamS_asymp).2
    have h2 : lamS * ((1 - ν) * Ps / refA ν β ^ 4) ≤ -(1 / 2 : ℝ) := by linarith only [h1]
    rw [abs_of_neg hlamS_neg]
    have hpos : 0 < (1 - ν) * Ps / refA ν β ^ 4 := by positivity
    have h3 : (1 / 2 : ℝ) ≤ -lamS * ((1 - ν) * Ps / refA ν β ^ 4) := by linarith only [h2]
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - ν) * Ps)]
    have h4 : (1 / 2 : ℝ) * refA ν β ^ 4 ≤ (-lamS) * ((1 - ν) * Ps) := by
      have hm := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ refA ν β ^ 4)
      have he : -lamS * ((1 - ν) * Ps / refA ν β ^ 4) * refA ν β ^ 4 = -lamS * ((1 - ν) * Ps) := by
        field_simp [(by positivity : refA ν β ^ 4 ≠ 0)]
      linarith only [hm, he]
    linarith only [h4]
  have hrA_lt_S : 2 * refA ν β * N₀ / kumG (refA ν β / 2) < |lamS| := by
    have h1 : 12 * N₀ * refA ν β ^ 2 / Ps < refA ν β ^ 4 / (2 * (1 - ν) * Ps) := by
      rw [div_lt_div_iff₀ hPs0 (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hN₀_a (by positivity : 0 < refA ν β ^ 2 * Ps)
      linarith only [hmul]
    exact lt_of_le_of_lt hrA_le (lt_of_lt_of_le h1 hlamS_abs_ge)
  have hlamA_eq : lamA = S.eig .amp := by
    have hre : -(refA ν β / 32) ≤ (lamA : ℂ).re := by
      rw [Complex.ofReal_re]
      have h1 := (abs_lt.mp hlamA_lt).1
      linarith only [h1, hrA_le, hN₀_P]
    obtain ⟨i, hi⟩ := S.hspec_only φA (lamA : ℂ) hφA_ne hφA_eig' hre
    have hie := Complex.ofReal_injective hi
    cases i with
    | weak =>
      rw [← hlamS_eq] at hie
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_lt_S]
    | amp => exact hie
    | frame1 =>
      have ho := S.hcentral_out .frame1 (by simp [unstableModes])
      rw [hc_rad] at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_le, hN₀_P, ho]
    | frame2 =>
      have ho := S.hcentral_out .frame2 (by simp [unstableModes])
      rw [hc_rad] at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_le, hN₀_P, ho]
    | fast =>
      have ho := S.hcentral_out .fast (by simp [unstableModes])
      rw [hc_rad] at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_le, hN₀_P, ho]
  have hφA_eq : φA = S.phi .amp := S.amp_eigen_unique φA (hlamA_eq ▸ hφA_eig') hφA_0
  obtain ⟨s, hs, hhn1, _, hφS_sc, _⟩ :=
    S.real_eigen_supnorm_unique .weak (by decide) φS (hlamS_eq ▸ hφS_eig') hφS_star hφS_norm
  have hcS_le1 : |s / Canon.hilbNorm (φS : H2Space (refA ν β))| ≤ 1 := by
    have hpos : 0 < Canon.hilbNorm (φS : H2Space (refA ν β)) := lt_of_lt_of_le one_pos hhn1
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    rcases hs with rfl | rfl <;> simp [hhn1]
  refine ⟨hE_eq, hR_eq, hlamS_eq, hlamA_eq, hφA_eq, ⟨_, hcS_le1, hφS_sc⟩,
    hlamS_eq ▸ hrA_lt_S, fun hSpA hψA_P => ?_⟩
  have hrA_pos : 0 < 2 * refA ν β * N₀ / kumG (refA ν β / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hPeq : rieszP R 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) =
      rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) := by
    rw [rieszP_eq_of_isResolventOn D HR' hrA_pos.le hSpA]
    refine S.rieszP_eq_of_enclosing_only .amp hrA_pos hSpA
      (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, ← hlamA_eq]; exact hlamA_lt) ?_
    intro u μ hu0 hTu hd
    rw [dist_zero_right] at hd
    have hre : -(refA ν β / 32) ≤ μ.re := by
      have h1 : -‖μ‖ ≤ μ.re :=
        neg_le_of_neg_le ((neg_re μ) ▸ (Complex.re_le_norm (-μ)).trans (by rw [norm_neg]))
      linarith only [hd, h1, hrA_le, hN₀_P]
    obtain ⟨i, rfl⟩ := S.hspec_only u μ hu0 hTu hre
    rw [Complex.norm_real, Real.norm_eq_abs] at hd
    cases i with
    | weak => rw [← hlamS_eq] at hd; linarith only [hd, hrA_lt_S]
    | amp => rfl
    | frame1 =>
      have ho := S.hcentral_out .frame1 (by simp [unstableModes])
      rw [hc_rad] at ho
      linarith only [hd, hrA_le, hN₀_P, ho]
    | frame2 =>
      have ho := S.hcentral_out .frame2 (by simp [unstableModes])
      rw [hc_rad] at ho
      linarith only [hd, hrA_le, hN₀_P, ho]
    | fast =>
      have ho := S.hcentral_out .fast (by simp [unstableModes])
      rw [hc_rad] at ho
      linarith only [hd, hrA_le, hN₀_P, ho]
  refine ⟨hPeq, S.dual_row_unique_of_riesz .amp fun U => ?_⟩
  rw [← hPeq, ← hφA_eq]
  exact hψA_P U

/-! #### 4. `canonPF'_centralspace_local` (`centralspacev4:local`, `CentralSp5.centralspacev4_local_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Lemma `centralspacev4:local`** (`CentralSp5.centralspacev4_local_family`):
local resolvent bounds on both shrinking contours, local & `formNormSq` bounds on `Π_s`, `Π_amp`,
`centralspacev4:localmodes`, and `formNormSq` bounds stated directly for `PF := canonPF' hL1 hL2 hwPin`,
`D := PF.coupled β hβ`, `S := PF.five β hβ` (`S.phi .weak`, `S.phi .amp`, `S.psi .amp`). -/
theorem canonPF'_centralspace_local {ν N₀ r K_strip : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hK_strip : 0 ≤ K_strip) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (K_loc K_D N_mode N_D KA KN βstar : ℝ),
      0 ≤ K_loc ∧ 0 ≤ K_D ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧
      canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        800 ≤ a ∧ 0 < Ps ∧
        1 / (12 * (a + 1)) ≤ ‖(S.phi .amp : H2Space a)‖ ∧
        ‖(S.phi .amp : H2Space a)‖ ≤ KN * (a + 1) ^ 2 ∧
        ‖S.psi .amp‖ ≤ KN * (a + 1) ^ 19 ∧
        (∀ i ∈ centralModes,
          (∀ g : H2Space a,
            let Pi := rieszP D.res (S.eig i : ℂ) (S.rad i)
            (Pi g).1 ∈ formDomain D.ha ∧ (Pi g).2 ∈ formDomain D.ha ∧
            formNormSq D.ha (Pi g).1 ≤ (max (r / (1 - r)) 1 * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            formNormSq D.ha (Pi g).2 ≤ (max (r / (1 - r)) 1 * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
              ‖ouRep D.ha (Pi g).1 (xof Ps innerC0 η)‖ ≤
                max (r / (1 - r)) 1 * K_loc * (a + 1) ^ 20 * ‖g‖ ∧
              ‖ouRep D.ha (Pi g).2 (xof Ps innerC0 η)‖ ≤
                max (r / (1 - r)) 1 * K_loc * (a + 1) ^ 20 * ‖g‖) ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps → 0 ≤ xof Ps innerC0 η →
            ‖ouRep D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η)‖ +
            ‖ouRep D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * (a + 1) ^ 22) ∧
          formNormSq D.ha (S.phi i : H2Space a).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
          formNormSq D.ha (S.phi i : H2Space a).2 ≤ (N_D * (a + 1) ^ 17) ^ 2) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨K_loc, K_D, N_mode, N_D, KA, KN, hKloc, hKD, hNmode, hND, hKA, hKN, β₀, hloc⟩ :=
    CentralSp.centralspacev4_local_family canonColdFamily hν1 hν2 hN₀ hr0 hr hK_strip
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le (Real.sqrt (24 * N₀ * (1 - ν)) + 1)
  obtain ⟨β_P, hβ_P⟩ := poly_lt_canonPs_eventually hν1 hν2.le 1 (c := 384 * N₀ + 1) (by positivity)
  set βstar : ℝ := max (max β₀ (canonBetaMin ν)) (max β_A β_P)
  refine ⟨K_loc, K_D, N_mode, N_D, KA, KN, βstar, hKloc, hKD, hNmode, hND, hKA, hKN,
    le_trans (le_max_right _ _) (le_max_left _ _), fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA,
    hPE, hPμ, hPF, _, _, ha800, hPs0, _, hPs_spec, HR,
    hlamS_neg, hlamS_le1, hlamS_as, hφS_eig, hφS_norm, hφS_star, hPis_φS,
    _, hlamA_lt, hrA_le, _, hφA_eig, hφA_0, hφA_lo, hφA_hi, _,
    _, hψA_P, hψA_bd, hSpS_all, hSpA_all, hPiS_all, hPiA_all,
    hlocS, hlocA, hfmS1, hfmS2, hfmA1, hfmA2⟩ := hloc β hβ0
  change 800 ≤ refA ν β at ha800
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  have hN₀_a : 24 * N₀ * (1 - ν) < refA ν β ^ 2 := by
    have h1 := hβ_A β (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs))
    have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hN₀_pos.le) (by linarith only [hν2]) : 0 ≤ 24 * N₀ * (1 - ν))
    have hsr : 0 ≤ Real.sqrt (24 * N₀ * (1 - ν)) := Real.sqrt_nonneg _
    nlinarith only [h1, hsq, hsr]
  have hN₀_P : 12 * N₀ * refA ν β ^ 2 / Ps < refA ν β / 32 := by
    have h1 := hβ_P β (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs))
    rw [← hPs_eq, pow_one] at h1
    rw [div_lt_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 32)]
    have ha0 : 0 < refA ν β := by linarith only [ha800]
    nlinarith only [h1, ha0]
  let φS' : (ouDomain D.ha).prod (ouDomain D.ha) := φS
  let φA' : (ouDomain D.ha).prod (ouDomain D.ha) := φA
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  obtain ⟨_, hR_eq, hlamS_eq, hlamA_eq, hφA_eq, ⟨cS, hcS1, hφS_sc⟩, hrA_lt_S, hA_proj⟩ :=
    align_centralSp_modes S hν2 rfl rfl rfl hPE hPμ hPF ha800 hPs0 hN₀_a hN₀_P
      (R := R') (φS := φS') (φA := φA') HR
      hlamS_neg hlamS_le1 hlamS_as hφS_eig hφS_norm hφS_star hlamA_lt hrA_le hφA_eig hφA_0
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := by rwa [hL_eq] at HR
  have hSpA : sphere (0 : ℂ) (2 * refA ν β * N₀ / kumG (refA ν β / 2)) ⊆ nonEig D.linOp := fun z hz => by
    have h := (hSpA_all z hz).1; rwa [hL_eq] at h
  obtain ⟨hPiA_eq, hψA_eq⟩ := hA_proj hSpA hψA_P
  -- Also identify `rieszP R' (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) = rieszP D.res (S.eig .weak) (S.rad .weak)`
  have hSpS : sphere (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) ⊆ nonEig D.linOp := fun z hz => by
    have h := (hSpS_all z hz).1; rwa [hL_eq] at h
  have hPiS_eq : rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) =
      rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) := by
    have hrS0 : 0 ≤ r * ‖pocketZ0 (refA ν β) ν‖ := by positivity
    rw [rieszP_eq_of_isResolventOn D HR' hrS0 hSpS]
    -- `φS'` is fixed by `rieszP R' (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖)`, so `dist lamS z0 < r * ‖z0‖`!
    have hPis_φS' : rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖)
        (φS' : H2Space (refA ν β)) = (φS' : H2Space (refA ν β)) := hPis_φS
    have hφS_norm' : ‖(φS' : H2Space (refA ν β))‖ = 1 := hφS_norm
    have hz0_pos : 0 < ‖pocketZ0 (refA ν β) ν‖ := by
      by_contra h0; push Not at h0
      have h0' : ‖pocketZ0 (refA ν β) ν‖ = 0 := le_antisymm h0 (norm_nonneg _)
      have hr0' : r * ‖pocketZ0 (refA ν β) ν‖ = 0 := by rw [h0', mul_zero]
      have hzero : rieszP R' (pocketZ0 (refA ν β) ν) 0 (φS' : H2Space (refA ν β)) = 0 := by
        unfold rieszP cInt
        simp
      rw [hr0', hzero] at hPis_φS'
      rw [← hPis_φS', norm_zero] at hφS_norm'; norm_num at hφS_norm'
    have hdS_in : dist (S.eig .weak : ℂ) (pocketZ0 (refA ν β) ν) < r * ‖pocketZ0 (refA ν β) ν‖ := by
      by_contra hnot; push Not at hnot
      have hφS_ne : (φS' : H2Space (refA ν β)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hφS_norm'; norm_num at hφS_norm'
      have hφS_e' : D.linOp φS' = (S.eig .weak : ℂ) • (φS' : H2Space (refA ν β)) := by
        change coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm _ _ φS = _ at hφS_eig
        rw [hL_eq, hlamS_eq] at hφS_eig; exact hφS_eig
      rcases eq_or_lt_of_le hnot with heq | hgt
      · exact hφS_ne (hSpS (mem_sphere.mpr heq.symm) φS' hφS_e')
      · have h0 := rieszP_eigen_out D.hres hrS0 hSpS
          (D.hres_diff.continuousOn.mono hSpS) φS' hφS_e' hgt
        rw [← rieszP_eq_of_isResolventOn D HR' hrS0 hSpS, hPis_φS'] at h0
        exact hφS_ne h0
    have hz0_lt : ‖pocketZ0 (refA ν β) ν‖ < 4 / 3 := by
      have htri : ‖pocketZ0 (refA ν β) ν‖ - ‖(S.eig .weak : ℂ)‖ ≤
          dist (S.eig .weak : ℂ) (pocketZ0 (refA ν β) ν) := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      have h1 : ‖(S.eig .weak : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, ← hlamS_eq]; exact hlamS_le1
      have h2 : r * ‖pocketZ0 (refA ν β) ν‖ ≤ (1 / 4 : ℝ) * ‖pocketZ0 (refA ν β) ν‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      linarith only [htri, h1, h2, hdS_in]
    refine S.rieszP_eq_of_enclosing_only .weak (mul_pos hr0 hz0_pos) hSpS hdS_in ?_
    intro u μ hu0 hTu hd
    have hμ_le : ‖μ‖ < 2 := by
      have htri : ‖μ‖ - ‖pocketZ0 (refA ν β) ν‖ ≤ dist μ (pocketZ0 (refA ν β) ν) := by
        rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      have h2 : r * ‖pocketZ0 (refA ν β) ν‖ ≤ (1 / 4 : ℝ) * ‖pocketZ0 (refA ν β) ν‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      linarith only [htri, h2, hd, hz0_lt]
    have hre : -(refA ν β / 32) ≤ μ.re := by
      have h1 : -‖μ‖ ≤ μ.re :=
        neg_le_of_neg_le ((neg_re μ) ▸ (Complex.re_le_norm (-μ)).trans (by rw [norm_neg]))
      linarith only [hμ_le, h1, ha800]
    obtain ⟨i, rfl⟩ := S.hspec_only u μ hu0 hTu hre
    cases i with
    | weak => rfl
    | amp =>
      exfalso
      have hA0 : 0 < S.eig .amp := S.heig_strict.2.1
      have hS0 : S.eig .weak < 0 := S.heig_strict.1
      have htri := dist_triangle (S.eig .amp : ℂ) (pocketZ0 (refA ν β) ν) (S.eig .weak : ℂ)
      rw [dist_comm (pocketZ0 (refA ν β) ν) (S.eig .weak : ℂ)] at htri
      have hdist_AS : dist (S.eig .amp : ℂ) (S.eig .weak : ℂ) = S.eig .amp - S.eig .weak := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith only [hA0, hS0])]
      have hS_ge : (3 / 4 : ℝ) * ‖pocketZ0 (refA ν β) ν‖ < -S.eig .weak := by
        have htri2 : ‖pocketZ0 (refA ν β) ν‖ - ‖(S.eig .weak : ℂ)‖ ≤
            dist (S.eig .weak : ℂ) (pocketZ0 (refA ν β) ν) := by
          rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hS0] at htri2
        have h2 : r * ‖pocketZ0 (refA ν β) ν‖ ≤ (1 / 4 : ℝ) * ‖pocketZ0 (refA ν β) ν‖ :=
          mul_le_mul_of_nonneg_right hr (norm_nonneg _)
        linarith only [htri2, hdS_in, h2]
      have h2 : r * ‖pocketZ0 (refA ν β) ν‖ ≤ (1 / 4 : ℝ) * ‖pocketZ0 (refA ν β) ν‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      linarith only [htri, hdist_AS, hd, hdS_in, h2, hS_ge, hA0, hz0_pos]
    | frame1 =>
      have ho := S.hcentral_out .frame1 (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .frame1| at ho
      rw [Complex.norm_real, Real.norm_eq_abs] at hμ_le
      linarith only [hμ_le, ho, ha800]
    | frame2 =>
      have ho := S.hcentral_out .frame2 (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .frame2| at ho
      rw [Complex.norm_real, Real.norm_eq_abs] at hμ_le
      linarith only [hμ_le, ho, ha800]
    | fast =>
      have ho := S.hcentral_out .fast (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .fast| at ho
      rw [Complex.norm_real, Real.norm_eq_abs] at hμ_le
      linarith only [hμ_le, ho, ha800]
  -- Now assemble all bounds for `S.phi .weak`, `S.phi .amp`, `S.psi .amp`, `Π_s`, `Π_amp`!
  refine ⟨ha800, hPs_eq ▸ hPs0, hφA_eq ▸ hφA_lo, hφA_eq ▸ hφA_hi, hψA_eq ▸ hψA_bd, fun i hi => ?_⟩
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  have hr_nn : 0 ≤ r / (1 - r) := div_nonneg hr0.le (by linarith only [hr])
  have hmax1 : 1 ≤ max (r / (1 - r)) 1 := le_max_right _ _
  have hmaxr : r / (1 - r) ≤ max (r / (1 - r)) 1 := le_max_left _ _
  rcases hi with rfl | rfl
  · -- `i = .weak`
    refine ⟨fun g => ?_, fun η hη hx0 => ?_, ?_, ?_⟩
    · obtain ⟨hfd1, hfd2, hf1, hf2, hrep⟩ := hPiS_all g
      change (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).1 ∈ formDomain D.ha at hfd1
      change (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).2 ∈ formDomain D.ha at hfd2
      change formNormSq D.ha (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).1 ≤
        (r / (1 - r) * K_D * (refA ν β + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 at hf1
      change formNormSq D.ha (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).2 ≤
        (r / (1 - r) * K_D * (refA ν β + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 at hf2
      change ∀ η, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep D.ha (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).1 (xof Ps innerC0 η)‖ ≤
          r / (1 - r) * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ ∧
        ‖ouRep D.ha (rieszP R' (pocketZ0 (refA ν β) ν) (r * ‖pocketZ0 (refA ν β) ν‖) g).2 (xof Ps innerC0 η)‖ ≤
          r / (1 - r) * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ at hrep
      rw [hPiS_eq] at hfd1 hfd2 hf1 hf2 hrep
      refine ⟨hfd1, hfd2, hf1.trans ?_, hf2.trans ?_, fun η hη => ?_⟩
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmaxr hKD) (by positivity)
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmaxr hKD) (by positivity)
      · rw [← hPs_eq] at hη ⊢
        obtain ⟨h1, h2⟩ := hrep η hη
        have hsc : r / (1 - r) * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ ≤
            max (r / (1 - r)) 1 * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmaxr hKloc) (by positivity))
            (norm_nonneg g)
        exact ⟨h1.trans hsc, h2.trans hsc⟩
    · rw [← hPs_eq] at hη hx0 ⊢
      have h1 : (S.phi .weak : H2Space (refA ν β)).1 = (cS : ℂ) • (φS' : H2Space (refA ν β)).1 :=
        congrArg Prod.fst hφS_sc
      have h2 : (S.phi .weak : H2Space (refA ν β)).2 = (cS : ℂ) • (φS' : H2Space (refA ν β)).2 :=
        congrArg Prod.snd hφS_sc
      let u1 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).1, (Submodule.mem_prod.mp φS'.2).1⟩
      let u2 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).2, (Submodule.mem_prod.mp φS'.2).2⟩
      have hf1 := mem_formDomain_of_ouDomain D.ha u1
      have hf2 := mem_formDomain_of_ouDomain D.ha u2
      have hS1 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi .weak : H2Space (refA ν β)).1, (Submodule.mem_prod.mp (S.phi .weak).2).1⟩
      have hS2 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi .weak : H2Space (refA ν β)).2, (Submodule.mem_prod.mp (S.phi .weak).2).2⟩
      rw [h1, h2,
        ouRep_smul_of_mem D.ha (cS : ℂ) hf1 (h1 ▸ hS1) hx0,
        ouRep_smul_of_mem D.ha (cS : ℂ) hf2 (h2 ▸ hS2) hx0,
        ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u1 hx0,
        ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u2 hx0,
        mul_div_assoc, mul_div_assoc, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hfac : |cS| * ‖ouRep D.ha u1 (xof Ps innerC0 η)‖ +
          |cS| * ‖ouRep D.ha u2 (xof Ps innerC0 η)‖ +
          |cS| * ‖ouRepD D.ha u1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
          |cS| * ‖ouRepD D.ha u2 (xof Ps innerC0 η) / (Ps : ℂ)‖ =
          |cS| * (‖ouRep D.ha u1 (xof Ps innerC0 η)‖ +
            ‖ouRep D.ha u2 (xof Ps innerC0 η)‖ +
            ‖ouRepD D.ha u1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD D.ha u2 (xof Ps innerC0 η) / (Ps : ℂ)‖) := by ring
      rw [hfac]
      exact (mul_le_of_le_one_left (by positivity) hcS1).trans (hlocS η hη)
    · have h1 : (S.phi .weak : H2Space (refA ν β)).1 = (cS : ℂ) • (φS' : H2Space (refA ν β)).1 :=
        congrArg Prod.fst hφS_sc
      let u1 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).1, (Submodule.mem_prod.mp φS'.2).1⟩
      rw [h1, formNormSq_smul_of_ouDomain D.ha (cS : ℂ) u1,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc2 : cS ^ 2 ≤ 1 := by nlinarith only [(abs_le.mp hcS1).1, (abs_le.mp hcS1).2]
      have hfn : 0 ≤ formNormSq D.ha u1 := tsum_nonneg fun n => by positivity
      exact (mul_le_of_le_one_left hfn hc2).trans hfmS1
    · have h2 : (S.phi .weak : H2Space (refA ν β)).2 = (cS : ℂ) • (φS' : H2Space (refA ν β)).2 :=
        congrArg Prod.snd hφS_sc
      let u2 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).2, (Submodule.mem_prod.mp φS'.2).2⟩
      rw [h2, formNormSq_smul_of_ouDomain D.ha (cS : ℂ) u2,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc2 : cS ^ 2 ≤ 1 := by nlinarith only [(abs_le.mp hcS1).1, (abs_le.mp hcS1).2]
      have hfn : 0 ≤ formNormSq D.ha u2 := tsum_nonneg fun n => by positivity
      exact (mul_le_of_le_one_left hfn hc2).trans hfmS2
  · -- `i = .amp`
    refine ⟨fun g => ?_, fun η hη _ => ?_, hφA_eq ▸ hfmA1, hφA_eq ▸ hfmA2⟩
    · obtain ⟨hfd1, hfd2, hf1, hf2, hrep⟩ := hPiA_all g
      change (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).1 ∈ formDomain D.ha at hfd1
      change (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).2 ∈ formDomain D.ha at hfd2
      change formNormSq D.ha (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).1 ≤
        (K_D * (refA ν β + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 at hf1
      change formNormSq D.ha (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).2 ≤
        (K_D * (refA ν β + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 at hf2
      change ∀ η, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep D.ha (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).1 (xof Ps innerC0 η)‖ ≤
          K_loc * (refA ν β + 1) ^ 20 * ‖g‖ ∧
        ‖ouRep D.ha (rieszP R' 0 (2 * refA ν β * N₀ / kumG (refA ν β / 2)) g).2 (xof Ps innerC0 η)‖ ≤
          K_loc * (refA ν β + 1) ^ 20 * ‖g‖ at hrep
      rw [hPiA_eq] at hfd1 hfd2 hf1 hf2 hrep
      refine ⟨hfd1, hfd2, hf1.trans ?_, hf2.trans ?_, fun η hη => ?_⟩
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        calc K_D * (refA ν β + 1) ^ 15 = 1 * K_D * (refA ν β + 1) ^ 15 := by ring
          _ ≤ max (r / (1 - r)) 1 * K_D * (refA ν β + 1) ^ 15 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax1 hKD) (by positivity)
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        calc K_D * (refA ν β + 1) ^ 15 = 1 * K_D * (refA ν β + 1) ^ 15 := by ring
          _ ≤ max (r / (1 - r)) 1 * K_D * (refA ν β + 1) ^ 15 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax1 hKD) (by positivity)
      · rw [← hPs_eq] at hη ⊢
        obtain ⟨h1, h2⟩ := hrep η hη
        have hsc : K_loc * (refA ν β + 1) ^ 20 * ‖g‖ ≤
            max (r / (1 - r)) 1 * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ := by
          calc K_loc * (refA ν β + 1) ^ 20 * ‖g‖ = 1 * K_loc * (refA ν β + 1) ^ 20 * ‖g‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax1 hKloc) (by positivity))
                (norm_nonneg g)
        exact ⟨h1.trans hsc, h2.trans hsc⟩
    · rw [← hPs_eq] at hη ⊢; rw [← hφA_eq]; exact hlocA η hη

/-- Elementary congruence of `iteratedDeriv j` on an open neighborhood. -/
private lemma iteratedDeriv_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    iteratedDeriv j f z = iteratedDeriv j g z := by
  induction j generalizing z with
  | zero => simpa using h.eq_of_nhds
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [h.eventually_nhds] with w hw
      exact ih hw)

/-- Helper: for any `N₀ ≥ pocketN0`, eventually `2 a N₀ / kumG(a/2) < |S.eig .weak|`,
`2 a N₀ / kumG(a/2) < a / 32`, `|S.eig .weak| ≤ 1`, and `|S.eig .amp| ≤ 1`. -/
private lemma canonPF'_amp_rad_lt_weak {ν N₀ : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_r : ℝ, canonBetaMin ν ≤ β_r ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), β_r ≤ β →
        2 * refA ν β * N₀ / kumG (refA ν β / 2) <
          |((canonPF' hL1 hL2 hwPin).five β hβ).eig .weak| ∧
        2 * refA ν β * N₀ / kumG (refA ν β / 2) < refA ν β / 32 ∧
        |((canonPF' hL1 hL2 hwPin).five β hβ).eig .weak| ≤ 1 ∧
        |((canonPF' hL1 hL2 hwPin).five β hβ).eig .amp| ≤ 1 := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β₀, hloc⟩ :=
    CentralSp.centralspacev4_local_family canonColdFamily hν1 hν2 hN₀ (r := 1 / 4)
      (by norm_num) (by norm_num) (K_strip := 0) le_rfl
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le (Real.sqrt (24 * N₀ * (1 - ν)) + 1)
  obtain ⟨β_P, hβ_P⟩ := poly_lt_canonPs_eventually hν1 hν2.le 1 (c := 384 * N₀ + 1) (by positivity)
  refine ⟨max (max β₀ (canonBetaMin ν)) (max β_A β_P),
    le_trans (le_max_right _ _) (le_max_left _ _), fun β hβ hβs => ?_⟩
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA,
    hPE, hPμ, hPF, _, _, ha800, hPs0, _, hPs_spec, HR,
    hlamS_neg, hlamS_le1, hlamS_as, hφS_eig, hφS_norm, hφS_star, _,
    _, hlamA_lt, hrA_le, hlamA_le1, hφA_eig, hφA_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hloc β (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs)
  change 800 ≤ refA ν β at ha800
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  have hN₀_a : 24 * N₀ * (1 - ν) < refA ν β ^ 2 := by
    have h1 := hβ_A β (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs))
    have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hN₀_pos.le) (by linarith only [hν2]) : 0 ≤ 24 * N₀ * (1 - ν))
    have hsr : 0 ≤ Real.sqrt (24 * N₀ * (1 - ν)) := Real.sqrt_nonneg _
    nlinarith only [h1, hsq, hsr]
  have hN₀_P : 12 * N₀ * refA ν β ^ 2 / Ps < refA ν β / 32 := by
    have h1 := hβ_P β (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs))
    rw [← hPs_eq, pow_one] at h1
    rw [div_lt_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 32)]
    have ha0 : 0 < refA ν β := by linarith only [ha800]
    nlinarith only [h1, ha0]
  let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  let φS' : (ouDomain D.ha).prod (ouDomain D.ha) := φS
  let φA' : (ouDomain D.ha).prod (ouDomain D.ha) := φA
  let ψA' : H2Space (refA ν β) →L[ℂ] ℂ := ψA
  obtain ⟨_, _, hlamS_eq, hlamA_eq, _, _, hrA_lt_S, _⟩ :=
    align_centralSp_modes S hν2 rfl rfl rfl hPE hPμ hPF ha800 hPs0 hN₀_a hN₀_P
      (R := R') (φS := φS') (φA := φA') (ψA := ψA') HR
      hlamS_neg hlamS_le1 hlamS_as hφS_eig hφS_norm hφS_star hlamA_lt hrA_le hφA_eig hφA_0
  exact ⟨hrA_lt_S, lt_of_le_of_lt hrA_le hN₀_P, hlamS_eq ▸ hlamS_le1, hlamA_eq ▸ hlamA_le1⟩

/-! #### 5. `canonPF'_centralspace_hot` (`centralspacev4:hot`, `CentralSp6.centralspacev4_hot_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Lemma `centralspacev4:hot`** (`CentralSp6.centralspacev4_hot_family`):
uniform hot pointwise, derivative, and order-`q` Gaussian moment bounds stated directly for
`S.phi .weak` and `S.phi .amp` and `D.prof` of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_centralspace_hot {ν N₀ r K_strip Hexp q : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hK_strip : 0 ≤ K_strip) (hHexp : 0 < Hexp) (hq : 0 ≤ q) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (K_h C_h βstar : ℝ),
      K_strip ≤ K_h ∧ 20 ≤ K_h ∧ 0 ≤ C_h ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        ∃ Ps : ℝ, 0 < Ps ∧
          Real.exp (a / 3) ≤ Ps ∧ Ps ≤ Real.exp a ∧
          1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
          xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
          let xh := xof Ps innerC0 (K_h * Real.log Ps)
          ∀ i ∈ centralModes,
            (∀ x ≥ xh,
              ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
              ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤
                C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
              ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
              ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ + ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                2 * C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
              ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤
                C_h * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ))) ∧
            (IntegrableOn (fun x => gw a x * (1 + x) ^ q *
                ‖ouRep D.ha (S.phi i : H2Space a).1 x‖) (Ioi xh) ∧
              ∫ x in Ioi xh, gw a x * (1 + x) ^ q * ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤
                3 ^ (q + 1) * C_h * (a + 1) ^ 22 * Ps ^ (-Hexp)) ∧
            (IntegrableOn (fun x => gw a x * (1 + x) ^ q *
                ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖) (Ioi xh) ∧
              ∫ x in Ioi xh, gw a x * (1 + x) ^ q * ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                3 ^ (q + 1) * C_h * (a + 1) ^ 22 * Ps ^ (-Hexp)) ∧
            (IntegrableOn (fun x => gw a x * (1 + x) ^ q *
                (D.prof.E x * ‖ouRep D.ha (S.phi i : H2Space a).1 x‖)) (Ioi xh) ∧
              ∫ x in Ioi xh, gw a x * (1 + x) ^ q *
                (D.prof.E x * ‖ouRep D.ha (S.phi i : H2Space a).1 x‖) ≤
                20 * 3 ^ (q + 1) * C_h * (a + 1) ^ 22 * Ps ^ (-Hexp)) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨K_h, C_h, _, _, _, _, _, hKh_s, hKh20, hCh0, _, _, _, _, _, β₀, hhot⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily hν1 hν2 hN₀ hr0 hr hK_strip hHexp hq
  obtain ⟨A_exp, hA_exp⟩ := eventually_pow_le_exp_half 1 (c := 600 * N₀) (by positivity)
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le
    (max (Real.sqrt (24 * N₀ * (1 - ν)) + 1) (max (3 * A_exp / 2) 10))
  set βstar : ℝ := max (max β₀ (canonBetaMin ν)) β_A
  refine ⟨K_h, C_h, βstar, hKh_s, hKh20, hCh0, le_trans (le_max_right _ _) (le_max_left _ _),
    fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA,
    hPE, hPμ, hPF, _, _, ha800, hPs0, hDir, HR,
    hlamS_neg, hlamS_le1, hlamS_as, hφS_eig, hφS_norm, hφS_star, _,
    _, hlamA_lt, hrA_le, _, hφA_eig, hφA_0, _, _, _, _, _, _,
    _, _, _, _, _, _, hxh1, hxh32, hptS, hptA,
    hmS1, hmS2, hmS3, _, hmA1, hmA2, hmA3, _⟩ := hhot β hβ0
  change 800 ≤ refA ν β at ha800
  have ha_ge := hβ_A β (le_trans (le_max_right _ _) hβs)
  have hN₀_a : 24 * N₀ * (1 - ν) < refA ν β ^ 2 := by
    have h1 := le_trans (le_max_left _ _) ha_ge
    have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hN₀_pos.le) (by linarith only [hν2]) : 0 ≤ 24 * N₀ * (1 - ν))
    have hsr : 0 ≤ Real.sqrt (24 * N₀ * (1 - ν)) := Real.sqrt_nonneg _
    nlinarith only [h1, hsq, hsr]
  have hN₀_P : 12 * N₀ * refA ν β ^ 2 / Ps < refA ν β / 32 := by
    have h1 : A_exp ≤ 2 * refA ν β / 3 := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ha_ge)
      linarith only [this]
    have h2 := hA_exp (2 * refA ν β / 3) h1
    rw [show (2 * refA ν β / 3) / 2 = refA ν β / 3 by ring, pow_one] at h2
    have h3 : 600 * N₀ * (2 * refA ν β / 3) ≤ Ps := h2.trans hDir.hPa.1
    have ha0 : 0 < refA ν β := by linarith only [ha800]
    have h4 : 384 * N₀ * refA ν β < Ps := by
      have hpos : 0 < 16 * N₀ * refA ν β := by positivity
      linarith only [h3, hpos]
    rw [div_lt_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 32)]
    nlinarith only [h4, ha0]
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  let φS' : (ouDomain D.ha).prod (ouDomain D.ha) := φS
  let φA' : (ouDomain D.ha).prod (ouDomain D.ha) := φA
  let ψA' : H2Space (refA ν β) →L[ℂ] ℂ := ψA
  obtain ⟨hE_eq, _, hlamS_eq, hlamA_eq, hφA_eq, ⟨cS, hcS1, hφS_sc⟩, _, _⟩ :=
    align_centralSp_modes S hν2 rfl rfl rfl hPE hPμ hPF ha800 hPs0 hN₀_a hN₀_P
      (R := R') (φS := φS') (φA := φA') (ψA := ψA') HR
      hlamS_neg hlamS_le1 hlamS_as hφS_eig hφS_norm hφS_star hlamA_lt hrA_le hφA_eig hφA_0
  refine ⟨Ps, hPs0, hDir.hPa.1, hDir.hPa.2, hxh1, hxh32, fun i hi => ?_⟩
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · -- `i = .weak`: scale `φS'` by `cS` with `|cS| ≤ 1`
    let u1 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).1, (Submodule.mem_prod.mp φS'.2).1⟩
    let u2 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).2, (Submodule.mem_prod.mp φS'.2).2⟩
    have h1 : (S.phi .weak : H2Space (refA ν β)).1 = (cS : ℂ) • (u1 : HSpace (refA ν β)) :=
      congrArg Prod.fst hφS_sc
    have h2 : (S.phi .weak : H2Space (refA ν β)).2 = (cS : ℂ) • (u2 : HSpace (refA ν β)) :=
      congrArg Prod.snd hφS_sc
    have hf1 := mem_formDomain_of_ouDomain D.ha u1
    have hf2 := mem_formDomain_of_ouDomain D.ha u2
    have hS1 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi .weak : H2Space (refA ν β)).1, (Submodule.mem_prod.mp (S.phi .weak).2).1⟩
    have hS2 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi .weak : H2Space (refA ν β)).2, (Submodule.mem_prod.mp (S.phi .weak).2).2⟩
    have hrep1 : ∀ x ≥ 0, ‖ouRep D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖ =
        |cS| * ‖ouRep D.ha (u1 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h1, ouRep_smul_of_mem D.ha (cS : ℂ) hf1 (h1 ▸ hS1) hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrep2 : ∀ x ≥ 0, ‖ouRep D.ha (S.phi .weak : H2Space (refA ν β)).2 x‖ =
        |cS| * ‖ouRep D.ha (u2 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h2, ouRep_smul_of_mem D.ha (cS : ℂ) hf2 (h2 ▸ hS2) hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrepD1 : ∀ x ≥ 0, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖ =
        |cS| * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h1, ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u1 hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrepD2 : ∀ x ≥ 0, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).2 x‖ =
        |cS| * ‖ouRepD D.ha (u2 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h2, ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u2 hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
    · have hx0 : 0 ≤ x := le_trans (by linarith only [hxh1]) hx
      obtain ⟨b1, b2, b3, b4, b5⟩ := hptS x hx
      rw [hrep2 x hx0, hrep1 x hx0, hrepD1 x hx0, hrepD2 x hx0, ← hlamS_eq]
      refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hcS1).trans b1,
        (mul_le_of_le_one_left (norm_nonneg _) hcS1).trans b2,
        (mul_le_of_le_one_left (norm_nonneg _) hcS1).trans b3, ?_,
        (mul_le_of_le_one_left (norm_nonneg _) hcS1).trans b5⟩
      rw [← mul_add]
      exact (mul_le_of_le_one_left (by positivity) hcS1).trans b4
    · have heq : EqOn (fun x => gw (refA ν β) x * (1 + x) ^ q * ‖ouRep D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖)
          (fun x => |cS| * (gw (refA ν β) x * (1 + x) ^ q * ‖ouRep D.ha (u1 : HSpace (refA ν β)) x‖))
          (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) := fun x hx => by
        dsimp only; rw [hrep1 x (le_trans (by linarith only [hxh1]) (mem_Ioi.mp hx).le)]; ring
      refine ⟨IntegrableOn.congr_fun (hmS1.1.const_mul |cS|) heq.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      have hnn : 0 ≤ ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
          gw (refA ν β) x * (1 + x) ^ q * ‖ouRep D.ha (u1 : HSpace (refA ν β)) x‖ :=
        setIntegral_nonneg measurableSet_Ioi fun x hx =>
          mul_nonneg (mul_nonneg (gw_pos _ _).le (Real.rpow_nonneg (by linarith only [hxh1, mem_Ioi.mp hx]) _))
            (norm_nonneg _)
      exact (mul_le_of_le_one_left hnn hcS1).trans hmS1.2
    · have heq : EqOn (fun x => gw (refA ν β) x * (1 + x) ^ q * ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖)
          (fun x => |cS| * (gw (refA ν β) x * (1 + x) ^ q * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖))
          (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) := fun x hx => by
        dsimp only; rw [hrepD1 x (le_trans (by linarith only [hxh1]) (mem_Ioi.mp hx).le)]; ring
      refine ⟨IntegrableOn.congr_fun (hmS2.1.const_mul |cS|) heq.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      have hnn : 0 ≤ ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
          gw (refA ν β) x * (1 + x) ^ q * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ :=
        setIntegral_nonneg measurableSet_Ioi fun x hx =>
          mul_nonneg (mul_nonneg (gw_pos _ _).le (Real.rpow_nonneg (by linarith only [hxh1, mem_Ioi.mp hx]) _))
            (norm_nonneg _)
      exact (mul_le_of_le_one_left hnn hcS1).trans hmS2.2
    · have heq : EqOn (fun x => gw (refA ν β) x * (1 + x) ^ q *
            (D.prof.E x * ‖ouRep D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖))
          (fun x => |cS| * (gw (refA ν β) x * (1 + x) ^ q *
            (Pr.E x * ‖ouRep D.ha (u1 : HSpace (refA ν β)) x‖)))
          (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) := fun x hx => by
        dsimp only; rw [hrep1 x (le_trans (by linarith only [hxh1]) (mem_Ioi.mp hx).le), hE_eq]; ring
      refine ⟨IntegrableOn.congr_fun (hmS3.1.const_mul |cS|) heq.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      have hnn : 0 ≤ ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
          gw (refA ν β) x * (1 + x) ^ q * (Pr.E x * ‖ouRep D.ha (u1 : HSpace (refA ν β)) x‖) :=
        setIntegral_nonneg measurableSet_Ioi fun x hx =>
          mul_nonneg (mul_nonneg (gw_pos _ _).le (Real.rpow_nonneg (by linarith only [hxh1, mem_Ioi.mp hx]) _))
            (mul_nonneg (Pr.hE0 x) (norm_nonneg _))
      exact (mul_le_of_le_one_left hnn hcS1).trans hmS3.2
  · -- `i = .amp`: direct identification `φA' = S.phi .amp`, `lamA = S.eig .amp`, `Pr.E = D.prof.E`
    rw [← hφA_eq, ← hlamA_eq, ← hE_eq]
    exact ⟨hptA, hmA1, hmA2, hmA3⟩

/-! #### 6. `canonPF'_centralspace_variation` (`centralspacev4:variation`, `CentralSp7.centralspacev4_variation_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Lemma `centralspacev4:variation`** (`CentralSp7.centralspacev4_variation_family`):
fuel total variation, weighted temperature variation, natural cold fuel derivative bound, and hot
fuel derivative tail stated directly for `S.phi .weak` and `S.phi .amp` of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_centralspace_variation {ν N₀ r R_end J Hexp q : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hRend : 0 < R_end) (hJ : 0 ≤ J) (hHexp : 0 < Hexp) (hq : 0 ≤ q) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (K_h C_h C_tv2 C_tvR C_vJ C_nat βstar : ℝ),
      100 ≤ K_h ∧ 0 ≤ C_h ∧ 0 ≤ C_tv2 ∧ 0 ≤ C_tvR ∧ 0 ≤ C_vJ ∧ 0 ≤ C_nat ∧
      canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        ∃ Ps : ℝ, 0 < Ps ∧
          Real.exp (a / 3) ≤ Ps ∧ Ps ≤ Real.exp a ∧
          1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
          xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
          ∀ i ∈ centralModes,
            (∫ x in (0 : ℝ)..2, ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖) ≤ C_tv2 * (a + 1) ^ 28 ∧
            (∫ x in (0 : ℝ)..R_end, ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖) ≤ C_tvR * (a + 1) ^ 28 ∧
            (IntegrableOn (fun x => (1 + x) ^ J * gw a x * |x| *
                ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖) (Ioi 0) ∧
              ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw a x * |x| *
                ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤ C_vJ * (a + 1) ^ 29 / Ps) ∧
            (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
              gw (a / ν) x * ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                C_nat * (a + 1) ^ 35 * refMu ν β) ∧
            (IntegrableOn (fun x => gw a x * (1 + x) ^ q *
                ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖)
                (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
              ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
                gw a x * (1 + x) ^ q * ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                3 ^ (q + 1) * C_h * (a + 1) ^ 22 * Ps ^ (-Hexp)) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨K_h, C_h, C_tv2, C_tvR, C_vJ, C_nat, _, _, _, hKh100, hCh0, hCtv2, hCtvR, hCvJ, hCnat,
    _, _, _, β₀, hvar⟩ :=
    CentralSp.centralspacev4_variation_family canonColdFamily hν1 hν2 hN₀ hr0 hr hRend hJ hHexp hq
  obtain ⟨β_r, hβ_r_ge, hamp_rad⟩ := canonPF'_amp_rad_lt_weak hL1 hL2 hwPin hN₀
  set βstar : ℝ := max β₀ β_r
  refine ⟨K_h, C_h, C_tv2, C_tvR, C_vJ, C_nat, βstar, hKh100, hCh0, hCtv2, hCtvR, hCvJ, hCnat,
    hβ_r_ge.trans (le_max_right _ _), fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) hβs
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA,
    hPE, hPμ, hPF, _, _, ha800, hPs0, hDir, HR,
    hlamS_neg, hlamS_le1, _, hφS_eig, hφS_norm, hφS_star,
    _, hlamA_lt, hφA_eig, hφA_0, _, _, _,
    hxh1, hxh32, htv2S, htvRS, htv2A, htvRA, hvJS, hvJA, hnatS, hnatA, htailS, htailA⟩ := hvar β hβ0
  change 800 ≤ refA ν β at ha800
  change |lamA| < 2 * refA ν β * N₀ / kumG (refA ν β / 2) at hlamA_lt
  obtain ⟨hrA_lt_S, hrA_lt_32, _, _⟩ := hamp_rad β hβ (le_trans (le_max_right _ _) hβs)
  let φS' : (ouDomain D.ha).prod (ouDomain D.ha) := φS
  let φA' : (ouDomain D.ha).prod (ouDomain D.ha) := φA
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hφS_eig' : D.linOp φS' = (lamS : ℂ) • (φS' : H2Space (refA ν β)) := by
    change coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm _ _ φS = _ at hφS_eig
    rwa [hL_eq] at hφS_eig
  have hφA_eig' : D.linOp φA' = (lamA : ℂ) • (φA' : H2Space (refA ν β)) := by
    change coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm _ _ φA = _ at hφA_eig
    rwa [hL_eq] at hφA_eig
  have hφS_norm' : ‖(φS' : H2Space (refA ν β))‖ = 1 := hφS_norm
  have hφS_star' : star (φS' : H2Space (refA ν β)) = (φS' : H2Space (refA ν β)) := hφS_star
  have hφA_0' : ouRep D.ha (φA' : H2Space (refA ν β)).1 0 = 1 := hφA_0
  have hφS_ne : (φS' : H2Space (refA ν β)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm'; norm_num at hφS_norm'
  have hφA_ne : (φA' : H2Space (refA ν β)) ≠ 0 := by
    intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hφA_0'
    exact zero_ne_one hφA_0'
  have hlamS_eq : lamS = S.eig .weak := by
    have hre : -(refA ν β / 32) ≤ (lamS : ℂ).re := by
      rw [Complex.ofReal_re]; linarith only [(abs_le.mp hlamS_le1).1, ha800]
    obtain ⟨i, hi⟩ := S.hspec_only φS' (lamS : ℂ) hφS_ne hφS_eig' hre
    have hie := Complex.ofReal_injective hi
    have hst := S.heig_strict
    cases i with
    | weak => exact hie
    | amp => linarith only [hie, hlamS_neg, hst.2.1]
    | frame1 => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1]
    | frame2 => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1, hst.2.2.2.1]
    | fast => linarith only [hie, hlamS_neg, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2]
  have hlamA_eq : lamA = S.eig .amp := by
    have hre : -(refA ν β / 32) ≤ (lamA : ℂ).re := by
      rw [Complex.ofReal_re]; linarith only [(abs_lt.mp hlamA_lt).1, hrA_lt_32]
    obtain ⟨i, hi⟩ := S.hspec_only φA' (lamA : ℂ) hφA_ne hφA_eig' hre
    have hie := Complex.ofReal_injective hi
    cases i with
    | weak => rw [hie] at hlamA_lt; linarith only [hlamA_lt, hrA_lt_S]
    | amp => exact hie
    | frame1 =>
      have ho := S.hcentral_out .frame1 (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .frame1| at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_lt_32, ho]
    | frame2 =>
      have ho := S.hcentral_out .frame2 (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .frame2| at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_lt_32, ho]
    | fast =>
      have ho := S.hcentral_out .fast (by simp [unstableModes])
      change (1 / 32 : ℝ) * refA ν β < |S.eig .fast| at ho
      rw [hie] at hlamA_lt
      linarith only [hlamA_lt, hrA_lt_32, ho]
  have hφA_eq : φA' = S.phi .amp := S.amp_eigen_unique φA' (hlamA_eq ▸ hφA_eig') hφA_0'
  obtain ⟨s, hs, hhn1, _, hφS_sc, _⟩ :=
    S.real_eigen_supnorm_unique .weak (by decide) φS' (hlamS_eq ▸ hφS_eig') hφS_star' hφS_norm'
  set cS : ℝ := s / Canon.hilbNorm (φS' : H2Space (refA ν β))
  have hcS1 : |cS| ≤ 1 := by
    have hpos : 0 < Canon.hilbNorm (φS' : H2Space (refA ν β)) := lt_of_lt_of_le one_pos hhn1
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    rcases hs with rfl | rfl <;> simp [hhn1]
  refine ⟨Ps, hPs0, hDir.hPa.1, hDir.hPa.2, hxh1, hxh32, fun i hi => ?_⟩
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · -- `i = .weak`
    let u1 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).1, (Submodule.mem_prod.mp φS'.2).1⟩
    let u2 : ouDomain D.ha := ⟨(φS' : H2Space (refA ν β)).2, (Submodule.mem_prod.mp φS'.2).2⟩
    have h1 : (S.phi .weak : H2Space (refA ν β)).1 = (cS : ℂ) • (u1 : HSpace (refA ν β)) :=
      congrArg Prod.fst hφS_sc
    have h2 : (S.phi .weak : H2Space (refA ν β)).2 = (cS : ℂ) • (u2 : HSpace (refA ν β)) :=
      congrArg Prod.snd hφS_sc
    have hrepD1 : ∀ x ≥ 0, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖ =
        |cS| * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h1, ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u1 hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrepD2 : ∀ x ≥ 0, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).2 x‖ =
        |cS| * ‖ouRepD D.ha (u2 : HSpace (refA ν β)) x‖ := fun x hx => by
      rw [h2, ouRepD_smul_nonneg_of_ouDomain D.ha (cS : ℂ) u2 hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩
    · have hcongr : ∫ x in (0 : ℝ)..2, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖ =
          |cS| * ∫ x in (0 : ℝ)..2, ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
        exact hrepD1 x hx.1
      rw [hcongr]
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..2, ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ => norm_nonneg _
      exact (mul_le_of_le_one_left hnn hcS1).trans htv2S
    · have hcongr : ∫ x in (0 : ℝ)..R_end, ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖ =
          |cS| * ∫ x in (0 : ℝ)..R_end, ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hRend.le] at hx
        exact hrepD1 x hx.1
      rw [hcongr]
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..R_end, ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ :=
        intervalIntegral.integral_nonneg hRend.le fun x _ => norm_nonneg _
      exact (mul_le_of_le_one_left hnn hcS1).trans htvRS
    · have heq : EqOn (fun x => (1 + x) ^ J * gw (refA ν β) x * |x| *
            ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).2 x‖)
          (fun x => |cS| * ((1 + x) ^ J * gw (refA ν β) x * |x| *
            ‖ouRepD D.ha (u2 : HSpace (refA ν β)) x‖)) (Ioi 0) := fun x hx => by
        dsimp only; rw [hrepD2 x (mem_Ioi.mp hx).le]; ring
      refine ⟨IntegrableOn.congr_fun (hvJS.1.const_mul |cS|) heq.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw (refA ν β) x * |x| *
          ‖ouRepD D.ha (u2 : HSpace (refA ν β)) x‖ :=
        setIntegral_nonneg measurableSet_Ioi fun x hx => by
          have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hx0]) _)
            (gw_pos _ _).le) (abs_nonneg _)) (norm_nonneg _)
      exact (mul_le_of_le_one_left hnn hcS1).trans hvJS.2
    · rw [hrepD1 x hx.1]
      have h := hnatS x hx
      rw [hPμ] at h
      have hre : gw (refA ν β / ν) x * (|cS| * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖) =
          |cS| * (gw (refA ν β / ν) x * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖) := by ring
      rw [hre]
      exact (mul_le_of_le_one_left (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) hcS1).trans h
    · have heq : EqOn (fun x => gw (refA ν β) x * (1 + x) ^ q *
            ‖ouRepD D.ha (S.phi .weak : H2Space (refA ν β)).1 x‖)
          (fun x => |cS| * (gw (refA ν β) x * (1 + x) ^ q *
            ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖))
          (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) := fun x hx => by
        dsimp only; rw [hrepD1 x (le_trans (by linarith only [hxh1]) (mem_Ioi.mp hx).le)]; ring
      refine ⟨IntegrableOn.congr_fun (htailS.1.const_mul |cS|) heq.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      have hnn : 0 ≤ ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
          gw (refA ν β) x * (1 + x) ^ q * ‖ouRepD D.ha (u1 : HSpace (refA ν β)) x‖ :=
        setIntegral_nonneg measurableSet_Ioi fun x hx =>
          mul_nonneg (mul_nonneg (gw_pos _ _).le (Real.rpow_nonneg (by linarith only [hxh1, mem_Ioi.mp hx]) _))
            (norm_nonneg _)
      exact (mul_le_of_le_one_left hnn hcS1).trans htailS.2
  · -- `i = .amp`
    rw [← hφA_eq]
    refine ⟨htv2A, htvRA, hvJA, fun x hx => ?_, htailA⟩
    have h := hnatA x hx; rwa [hPμ] at h

/-! #### 7. `canonPF'_prelow` (`prelowv4:theorem`, `BurnRows3.prelowv4_theorem_family`) -/

set_option maxHeartbeats 1200000 in
/-- **`canonPF'`-form of Theorem `prelowv4:theorem`** (`BurnRows3.prelowv4_theorem_family`):
low-band prepared gain, central pole removal, and filtered triple bounds stated directly for
`D := PF.coupled β hβ`, `S := PF.five β hβ` (`D.res`, `D.prof`, `S.projCentral`, `S.projComp`,
`refColAt ν β a`, `profW' ν β`). -/
theorem canonPF'_prelow {ν ρ M H J Kg C_N D_N : ℝ} {𝒵 : Set ℂ} {wPin : ℝ → ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (h𝒵_c : IsCompact 𝒵)
    (h𝒵_sub : ∀ ζ ∈ 𝒵, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (δ C_Q C_pin D_pin C_filt D_filt βstar : ℝ),
      0 < δ ∧ 0 ≤ C_Q ∧ 0 ≤ C_pin ∧ 0 ≤ D_pin ∧ 0 ≤ C_filt ∧ 0 ≤ D_filt ∧
      canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        let SQ := cauchyRes D.res 0 (ρ * a)
        sphere (0 : ℂ) (ρ * a) ⊆ nonEig D.linOp ∧
        rieszP D.res 0 (ρ * a) = S.projCentral ∧
        DifferentiableOn ℂ SQ (ball (0 : ℂ) (ρ * a)) ∧
        (∀ z ∈ ball (0 : ℂ) (ρ * a), z ∈ nonEig D.linOp → SQ z = D.res z * S.projComp) ∧
        R10.pinNormDenom wPin P (profW' ν β) ≠ 0 ∧
        R10.pairFormDomain D.ha Fa ∧
        (∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
          (∀ ζ ∈ Metric.thickening δ 𝒵,
            let z : ℂ := (a : ℂ) * ζ
            z ∈ nonEig D.linOp ∧
            R10.pairFormDomain D.ha (D.res z g) ∧
            R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa (D.res z g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (D.res z g)‖ ≤ (C_Q + C_pin) * a ^ D_pin / P) ∧
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
            R10.pairFormDomain D.ha (SQ z g) ∧
            R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa (SQ z g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (SQ z g)‖ ≤ 2 * (C_Q + C_pin) * a ^ D_pin / P) ∧
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
            R10.y0C2Norm D.ha D.prof P M
              (R10.filterTriple D.ha wPin P (profW' ν β) Fa z (SQ z g)) ≤
              C_filt * a ^ D_filt / P)) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨δ, C_Q, C_pin, D_pin, C_filt, D_filt, hδ, hCQ, hCpin, hDpin, hCfilt, hDfilt, β₀, hpre⟩ :=
    BurnRows.prelowv4_theorem_family canonColdFamily hν1 hν2 h𝒵_c h𝒵_sub hρ0 hρ32
      hM0 hH6 hJ0 hKg0 hCN0 hDN0 hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le (2 / ρ + 1)
  obtain ⟨β_r, hβ_r_ge, hamp_rad⟩ := canonPF'_amp_rad_lt_weak hL1 hL2 hwPin (le_refl pocketN0)
  set βstar : ℝ := max (max β₀ β_r) β_A
  refine ⟨δ, C_Q, C_pin, D_pin, C_filt, D_filt, βstar, hδ, hCQ, hCpin, hDpin, hCfilt, hDfilt,
    hβ_r_ge.trans (le_trans (le_max_right _ _) (le_max_left _ _)), fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβs)
  have hβA : β_A ≤ β := le_trans (le_max_right _ _) hβs
  have hβr : β_r ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)
  obtain ⟨_, _, hcen_S, hcen_A⟩ := hamp_rad β hβ hβr
  obtain ⟨ha, Pr, R, _, _, _, _, hPE, hPμ, hPF, HR, hsph, _, _, _, _, _, _,
    hSQ_diff, hSQ_eq, hden_ne, hFa_dom, hprep_all⟩ := hpre β hβ0
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  rw [hL_eq] at HR hsph hSQ_eq
  change sphere (0 : ℂ) (ρ * refA ν β) ⊆ nonEig D.linOp at hsph
  have hρa_gt2 : 2 < ρ * refA ν β := by
    have h1 := hβ_A β hβA
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    rw [mul_add, mul_div_cancel₀ _ hρ0.ne', mul_one] at h2
    linarith only [h2, hρ0]
  have hproj_eq : rieszP D.res 0 (ρ * refA ν β) = S.projCentral :=
    S.projCentral_eq_of_radius hρ0
      (by change ρ * refA ν β < (1 / 32 : ℝ) * refA ν β; exact mul_lt_mul_of_pos_right hρ32 D.ha)
      hsph (by linarith only [hcen_S, hρa_gt2]) (by linarith only [hcen_A, hρa_gt2])
      (by change (1 / 32 : ℝ) * refA ν β ≤ refA ν β / 32; ring_nf; exact le_rfl)
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  have hcauchy_eq : cauchyRes R' 0 (ρ * refA ν β) = cauchyRes D.res 0 (ρ * refA ν β) :=
    funext fun z => cauchyRes_eq_of_isResolventOn D HR' (by positivity) hsph z
  have hden_eq : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
    pinNormDenom_profW'_eq_asmW'_refP wPin ν β
  refine ⟨hsph, hproj_eq, hcauchy_eq ▸ hSQ_diff, fun z hz hze => ?_,
    hden_eq ▸ hden_ne, (refColAt_eq_canonFa ν β).symm ▸ hFa_dom, fun g hg => ?_⟩
  · have h : cauchyRes R' 0 (ρ * refA ν β) z = R' z * (1 - rieszP R' 0 (ρ * refA ν β)) :=
      hSQ_eq z hz hze
    rw [hcauchy_eq, res_eq_of_isResolventOn D HR' hze,
      rieszP_eq_of_isResolventOn D HR' (by positivity) hsph, hproj_eq] at h
    exact h
  · obtain ⟨h1, h2, h3⟩ := hprep_all g hg
    refine ⟨fun ζ hζ => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hz_ne, hdom, hbd⟩ := h1 ζ hζ
      rw [hL_eq] at hz_ne
      change (refA ν β : ℂ) * ζ ∈ nonEig D.linOp at hz_ne
      change R10.pairFormDomain D.ha (R' ((refA ν β : ℂ) * ζ) g) at hdom
      change R10.y0Norm D.ha Pr (refP ν β) M
          (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
            (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (R' ((refA ν β : ℂ) * ζ) g)) +
        ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R' ((refA ν β : ℂ) * ζ) g)‖ ≤ (C_Q + C_pin) * refA ν β ^ D_pin / refP ν β at hbd
      rw [res_eq_of_isResolventOn D HR' hz_ne] at hdom hbd
      rw [y0Norm_congr_E D.ha hE_eq, ← pinProj_profW'_eq_asmW' D.ha,
        ← pinX_profW'_eq_asmW'_refP D.ha] at hbd
      exact ⟨hz_ne, hdom, hbd⟩
    · obtain ⟨hdom, hbd⟩ := h2 z hz
      change R10.pairFormDomain D.ha (cauchyRes R' 0 (ρ * refA ν β) z g) at hdom
      change R10.y0Norm D.ha Pr (refP ν β) M
          (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
            (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (cauchyRes R' 0 (ρ * refA ν β) z g)) +
        ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (cauchyRes R' 0 (ρ * refA ν β) z g)‖ ≤ 2 * (C_Q + C_pin) * refA ν β ^ D_pin / refP ν β at hbd
      rw [hcauchy_eq] at hdom hbd
      rw [y0Norm_congr_E D.ha hE_eq, ← pinProj_profW'_eq_asmW' D.ha,
        ← pinX_profW'_eq_asmW'_refP D.ha] at hbd
      exact ⟨hdom, hbd⟩
    · have hbd : R10.y0C2Norm D.ha Pr (refP ν β) M
          (R10.filterTriple D.ha wPin (refP ν β)
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
            (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z
            (cauchyRes R' 0 (ρ * refA ν β) z g)) ≤ C_filt * refA ν β ^ D_filt / refP ν β := h3 z hz
      rw [hcauchy_eq, y0C2Norm_congr_E D.ha hE_eq,
        ← filterTriple_profW'_eq_asmW' D.ha] at hbd
      exact hbd

/-! #### 8. `canonPF'_filteredkernel` (`filteredkernelv4:theorem`, `BurnRows6.filteredkernelv4_theorem_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Theorem `filteredkernelv4:theorem`** (`BurnRows6.filteredkernelv4_theorem_family`):
holomorphic multipliers `M_prep, M_burn, M_pin` and inverse Fourier kernels `K_prep, K_burn, K_pin`
stated directly for `D := PF.coupled β hβ`, `S := PF.five β hβ` (`D.prof`, `D.res`, `S.projCentral`,
`S.projComp`, `R_Q := SpecChain.reducedRes D.res S.centralRad`, `refColAt ν β a`, `profW' ν β`). -/
theorem canonPF'_filteredkernel {M H J Kg : ℝ} {wPin : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg) (hwPin : IsPinWeight wPin) :
    ∃ (ε_fk : ℝ) (_ : 0 < ε_fk) (hε_le : ε_fk ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_fk),
        have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
        let PF := canonPF' hL1 hL2c hwPin
        ∃ (b c C_N D_N βstar : ℝ),
          0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_N ∧ 0 ≤ D_N ∧ canonBetaMin ν ≤ βstar ∧
          ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
            let a := refA ν β
            let P := refP ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            let Fa := refColAt ν β a
            let R_Q := SpecChain.reducedRes D.res S.centralRad
            let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
            ∃ (M_prep : ℂ → BurnRows.GPrep a P H J Kg →L[ℂ] BurnRows.Y0C2Space a P M)
              (M_burn : ℂ → HSpace a →L[ℂ] BurnRows.Y0C2Space a P M)
              (M_pin : ℂ → HSpace a →L[ℂ] ℂ)
              (K_prep : ℝ → BurnRows.GPrep a P H J Kg →L[ℂ] BurnRows.Y0C2Space a P M)
              (K_burn : ℝ → HSpace a →L[ℂ] BurnRows.Y0C2Space a P M)
              (K_pin : ℝ → HSpace a →L[ℂ] ℂ),
              (∀ z ∈ nonEig D.linOp, R_Q z = D.res z * S.projComp) ∧
              DifferentiableOn ℂ R_Q U_strip ∧
              R10.pinNormDenom wPin P (profW' ν β) ≠ 0 ∧
              R10.pairFormDomain D.ha Fa ∧
              DifferentiableOn ℂ M_prep U_strip ∧
              DifferentiableOn ℂ M_burn U_strip ∧
              DifferentiableOn ℂ M_pin U_strip ∧
              (∀ z ∈ U_strip, ∀ v : BurnRows.GPrep a P H J Kg,
                ∃ hW : R10.pairFormDomain D.ha
                    (R10.filterW D.ha wPin P (profW' ν β) Fa z (R_Q z (BurnRows.embX a P H J Kg v))),
                  M_prep z v = BurnRows.toY0C2 (M := M) D.ha D.prof S.hP_pos
                    (R10.filterW D.ha wPin P (profW' ν β) Fa z (R_Q z (BurnRows.embX a P H J Kg v))) hW
                    (R10.filterK D.ha wPin P (profW' ν β) z (R_Q z (BurnRows.embX a P H J Kg v)))
                    (R10.filterV D.ha wPin P (profW' ν β) z (R_Q z (BurnRows.embX a P H J Kg v)))) ∧
              (∀ z ∈ U_strip, ∀ h : HSpace a,
                ∃ hW : R10.pairFormDomain D.ha
                    (R10.filterW D.ha wPin P (profW' ν β) Fa z (R_Q z (R10.burnSource ν D.prof h))),
                  M_burn z h = BurnRows.toY0C2 (M := M) D.ha D.prof S.hP_pos
                    (R10.filterW D.ha wPin P (profW' ν β) Fa z (R_Q z (R10.burnSource ν D.prof h))) hW
                    (R10.filterK D.ha wPin P (profW' ν β) z (R_Q z (R10.burnSource ν D.prof h)))
                    (R10.filterV D.ha wPin P (profW' ν β) z (R_Q z (R10.burnSource ν D.prof h)))) ∧
              (∀ z ∈ U_strip, ∀ h : HSpace a,
                M_pin z h = R10.pinX D.ha wPin P (profW' ν β) (R_Q z (R10.burnSource ν D.prof h))) ∧
              Integrable K_prep ∧ Integrable K_burn ∧ Integrable K_pin ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_prep t = M_prep (ω_f * I)) ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_burn t = M_burn (ω_f * I)) ∧
              (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_pin t = M_pin (ω_f * I)) ∧
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp (b * a * |t|) * ‖K_prep t‖ ≤ C_N * a ^ D_N / P ∧
                |t| * Real.exp (b * a * |t|) * ‖K_burn t‖ ≤ C_N * a ^ D_N ∧
                |t| * Real.exp (b * a * |t|) * ‖K_pin t‖ ≤ C_N * a ^ D_N / P) ∧
              (∀ q : ℕ,
                let N_q : ℝ := (C_N * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_N
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖ ≤ N_q / (P * a ^ q) ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖ ≤ N_q / a ^ q ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤ N_q / (P * a ^ q)) := by
  obtain ⟨ε₀, hε₀, hfk_all⟩ :=
    BurnRows.filteredkernelv4_theorem_family canonColdFamily hM0 hH6 hJ0 hKg0
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  refine ⟨min ε₀ canonEpsStar, lt_min hε₀ canonEpsStar_pos, min_le_right _ _, ?_⟩
  intro ν hL1 hL2
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_right ε₀ canonEpsStar))
  have hL20 : ν⁻¹ < 1 + ε₀ := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_left ε₀ canonEpsStar))
  obtain ⟨_, _, b, c, C_N, D_N, β₀, hc0, hcb, hb, hCN, hDN, hfk⟩ := hfk_all hL1 hL20
  refine ⟨b, c, C_N, D_N, max β₀ (canonBetaMin ν), hc0, hcb, hb, hCN, hDN, le_max_right _ _,
    fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2c hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2c hwPin).five β hβ
  obtain ⟨ha, hP0, Pr, R, M_prep, M_burn, M_pin, K_prep, K_burn, K_pin,
    hPE, hPμ, hPF, HR, _, hRQ_mul, hRQ_diff, hden_ne, hFa_dom,
    hMp_d, hMb_d, hMpin_d, hMp_eq, hMb_eq, hMpin_eq,
    hKp_i, hKb_i, hKpin_i, hKp_FT, hKb_FT, hKpin_FT, hpt, hmom⟩ :=
    hfk β (le_trans (le_max_left _ _) hβs)
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  rw [hL_eq] at HR hRQ_mul
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  have hc_rad : S.centralRad = refA ν β / 32 := by
    change (1 / 32 : ℝ) * refA ν β = refA ν β / 32; ring
  have hsph : sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp := hc_rad ▸ S.hcentralCirc
  have hRQ_strip : EqOn (SpecChain.reducedRes R' (refA ν β / 32))
      (SpecChain.reducedRes D.res S.centralRad) {z : ℂ | |z.re| < refA ν β / 64} := by
    intro z hz
    rw [hc_rad]
    by_cases hlt : ‖z‖ < refA ν β / 32
    · exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph (Or.inr hlt)
    · have hne : z ∈ nonEig D.linOp := by
        intro u hu; by_contra hu0
        have hre : -(refA ν β / 32) ≤ z.re := by
          have := (abs_lt.mp (show |z.re| < refA ν β / 64 from hz)).1; linarith only [this, D.ha]
        obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu hre
        cases i with
        | weak =>
          have hi := S.hcentral_in .weak (by simp [centralModes])
          rw [hc_rad] at hi; rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact hlt hi
        | amp =>
          have hi := S.hcentral_in .amp (by simp [centralModes])
          rw [hc_rad] at hi; rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact hlt hi
        | frame1 =>
          have hi := S.hcentral_out .frame1 (by simp [unstableModes])
          have hpos := S.heig_pos .frame1 (by simp [unstableModes])
          rw [hc_rad, abs_of_pos hpos] at hi
          change |(S.eig .frame1 : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, D.ha]
        | frame2 =>
          have hi := S.hcentral_out .frame2 (by simp [unstableModes])
          have hpos := S.heig_pos .frame2 (by simp [unstableModes])
          rw [hc_rad, abs_of_pos hpos] at hi
          change |(S.eig .frame2 : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, D.ha]
        | fast =>
          have hi := S.hcentral_out .fast (by simp [unstableModes])
          have hpos := S.heig_pos .fast (by simp [unstableModes])
          rw [hc_rad, abs_of_pos hpos] at hi
          change |(S.eig .fast : ℂ).re| < refA ν β / 64 at hz
          rw [Complex.ofReal_re, abs_of_pos hpos] at hz
          linarith only [hi, hz, D.ha]
      exact reducedRes_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph (Or.inl hne)
  have hden_eq : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
    pinNormDenom_profW'_eq_asmW'_refP wPin ν β
  refine ⟨M_prep, M_burn, M_pin, K_prep, K_burn, K_pin, ?_,
    hRQ_diff.congr (fun z hz => (hRQ_strip hz).symm), hden_eq ▸ hden_ne,
    (refColAt_eq_canonFa ν β).symm ▸ hFa_dom, hMp_d, hMb_d, hMpin_d,
    ?_, ?_, ?_, hKp_i, hKb_i, hKpin_i, hKp_FT, hKb_FT, hKpin_FT, hpt, hmom⟩
  · intro z hz
    have h : SpecChain.reducedRes R' (refA ν β / 32) z =
        R' z * (1 - rieszP R' 0 (refA ν β / 32)) := hRQ_mul z hz
    rw [reducedRes_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph (Or.inl hz),
      res_eq_of_isResolventOn D HR' hz,
      rieszP_eq_of_isResolventOn D HR' (by linarith only [D.ha]) hsph, ← hc_rad] at h
    exact h
  · intro z hz v
    obtain ⟨hW, hM⟩ := hMp_eq z hz v
    have hU : R10.filterW D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) =
        R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) z
          (SpecChain.reducedRes D.res S.centralRad z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) := by
      rw [hRQ_strip hz, ← filterW_profW'_eq_asmW' D.ha]
    have hk : R10.filterK D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) =
        R10.filterK D.ha wPin (refP ν β) (profW' ν β) z
          (SpecChain.reducedRes D.res S.centralRad z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) := by
      rw [hRQ_strip hz, ← filterK_profW'_eq_asmW' D.ha]
    have hv : R10.filterV D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) =
        R10.filterV D.ha wPin (refP ν β) (profW' ν β) z
          (SpecChain.reducedRes D.res S.centralRad z (BurnRows.embX (refA ν β) (refP ν β) H J Kg v)) := by
      rw [hRQ_strip hz, ← filterV_profW'_eq_asmW' D.ha]
    have hW' : R10.pairFormDomain D.ha _ := hU ▸ hW
    exact ⟨hW', hM.trans (toY0C2_congr_full D.ha hE_eq S.hP_pos hU hW hW' hk hv)⟩
  · intro z hz h
    obtain ⟨hW, hM⟩ := hMb_eq z hz h
    have hU : R10.filterW D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (R10.burnSource ν Pr h)) =
        R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) z
          (SpecChain.reducedRes D.res S.centralRad z (R10.burnSource ν D.prof h)) := by
      rw [hRQ_strip hz, burnSource_congr_E ν hE_eq, ← filterW_profW'_eq_asmW' D.ha]
    have hk : R10.filterK D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (R10.burnSource ν Pr h)) =
        R10.filterK D.ha wPin (refP ν β) (profW' ν β) z
          (SpecChain.reducedRes D.res S.centralRad z (R10.burnSource ν D.prof h)) := by
      rw [hRQ_strip hz, burnSource_congr_E ν hE_eq, ← filterK_profW'_eq_asmW' D.ha]
    have hv : R10.filterV D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) z
          (SpecChain.reducedRes R' (refA ν β / 32) z (R10.burnSource ν Pr h)) =
        R10.filterV D.ha wPin (refP ν β) (profW' ν β) z
          (SpecChain.reducedRes D.res S.centralRad z (R10.burnSource ν D.prof h)) := by
      rw [hRQ_strip hz, burnSource_congr_E ν hE_eq, ← filterV_profW'_eq_asmW' D.ha]
    have hW' : R10.pairFormDomain D.ha _ := hU ▸ hW
    exact ⟨hW', hM.trans (toY0C2_congr_full D.ha hE_eq S.hP_pos hU hW hW' hk hv)⟩
  · intro z hz h
    have hM : M_pin z h = R10.pinX D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (SpecChain.reducedRes R' (refA ν β / 32) z (R10.burnSource ν Pr h)) := hMpin_eq z hz h
    rw [hRQ_strip hz, burnSource_congr_E ν hE_eq, ← pinX_profW'_eq_asmW'_refP D.ha] at hM
    exact hM

/-! #### 9. `canonPF'_preinter_ambient` (`preinterv4:ambient`, `BurnRows6a2.preinterv4_ambient_family`) -/

set_option maxHeartbeats 1200000 in
/-- **`canonPF'`-form of Lemma `preinterv4:ambient`** (`BurnRows6a2.preinterv4_ambient_family`):
ambient, local, phase, and `√E` sector bounds stated directly for `D.prof`, `D.res`, `Canon.Ps`,
and `R10.pinX ... (profW' ν β)` of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_preinter_ambient {ν K_w c_adj H J Kg C_N D_N : ℝ} {wPin : ℝ → ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (hKw0 : 0 ≤ K_w) (hcadj0 : 0 < c_adj) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (A₀ C_amb D_amb C_loc D_loc C_pin D_pin C_SE D_SE βstar : ℝ),
      2 ≤ A₀ ∧ 0 < C_amb ∧ 0 ≤ D_amb ∧ 0 < C_loc ∧ 0 ≤ D_loc ∧
      0 < C_pin ∧ 0 ≤ D_pin ∧ 0 < C_SE ∧ 0 ≤ D_SE ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        0 < Ps ∧
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
          ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
            z ∈ nonEig D.linOp ∧
            ∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
              R10.pairFormDomain D.ha (D.res z g) ∧
              ‖D.res z g‖ ≤ C_amb * a ^ D_amb / (‖z‖ * Real.sqrt P) ∧
              (∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (K_w * Real.log Ps) + c_adj / Real.sqrt ‖z‖),
                ‖ouRep D.ha (D.res z g).1 x‖ ≤ C_loc * a ^ D_loc / ‖z‖ ∧
                ‖ouRep D.ha (D.res z g).2 x‖ ≤ C_loc * a ^ D_loc / ‖z‖) ∧
              ‖R10.pinX D.ha wPin P (profW' ν β) (D.res z g)‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) ∧
              a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (D.res z g).1‖ ≤
                C_SE * a ^ D_SE / Real.sqrt (‖z‖ * P) + C_SE * a ^ D_SE / ‖z‖ := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨A₀, C_amb, D_amb, C_loc, D_loc, C_pin, D_pin, C_SE, D_SE, β₀,
    hA₀, hCamb, hDamb, hCloc, hDloc, hCpin, hDpin, hCSE, hDSE, hamb⟩ :=
    BurnRows.preinterv4_ambient_family canonColdFamily hν1 hν2 hKw0 hcadj0 hH6 hJ0 hKg0 hCN0 hDN0
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  refine ⟨A₀, C_amb, D_amb, C_loc, D_loc, C_pin, D_pin, C_SE, D_SE, max β₀ (canonBetaMin ν),
    hA₀, hCamb, hDamb, hCloc, hDloc, hCpin, hDpin, hCSE, hDSE, le_max_right _ _, fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  obtain ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, _, hPF, HR, hPs_spec, hpts⟩ :=
    hamb β (le_trans (le_max_left _ _) hβs)
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  rw [hL_eq] at HR
  refine ⟨hPs_eq ▸ hPs0, fun σ hσ0 hσ z hre hzlo hzhi => ?_⟩
  rw [← hPs_eq] at hzhi
  obtain ⟨hz_ne, hg_all⟩ := hpts σ hσ0 hσ z hre hzlo hzhi
  rw [hL_eq] at hz_ne
  refine ⟨hz_ne, fun g hg => ?_⟩
  obtain ⟨hdom, hn, hloc, hpin, hSE⟩ := hg_all g hg
  rw [res_eq_of_isResolventOn D HR hz_ne] at hdom hn hloc hpin hSE
  rw [← hPs_eq]
  change ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
    (D.res z g)‖ ≤ C_pin * refA ν β ^ D_pin / (refP ν β * ‖z‖) at hpin
  rw [← pinX_profW'_eq_asmW'_refP D.ha] at hpin
  change refA ν β ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (D.res z g).1‖ ≤
    C_SE * refA ν β ^ D_SE / Real.sqrt (‖z‖ * refP ν β) + C_SE * refA ν β ^ D_SE / ‖z‖ at hSE
  rw [coupledProfile_SE_op_congr (a := refA ν β) hE_eq] at hSE
  exact ⟨hdom, hn, hloc, hpin, hSE⟩

/-! #### 10. `canonPF'_preinter_pin` (`preinterv4:pin`, `BurnRows6a3.preinterv4_pin_family`) -/

set_option maxHeartbeats 1200000 in
/-- **`canonPF'`-form of Lemma `preinterv4:pin`** (`BurnRows6a3.preinterv4_pin_family`):
pinned `Y₀` gain below the preparation scale stated directly for `D.prof`, `D.res`, `Canon.Ps`,
`refColAt ν β a`, and `profW' ν β` of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_preinter_pin {ν M H J Kg C_N D_N : ℝ} {wPin : ℝ → ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (A₀ C_Q D_Q βstar : ℝ), 2 ≤ A₀ ∧ 0 < C_Q ∧ 0 ≤ D_Q ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        let Fa := refColAt ν β a
        0 < Ps ∧
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
          ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
            ‖z‖ ≤ P → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
            z ∈ nonEig D.linOp ∧
            ∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
              R10.pairFormDomain D.ha (D.res z g) ∧
              R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa (D.res z g)) ≤
                C_Q * a ^ D_Q / P := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨A₀, C_Q, D_Q, β₀, hA₀, hCQ, hDQ, hpin⟩ :=
    BurnRows.preinterv4_pin_family canonColdFamily hν1 hν2 hM0 hH6 hJ0 hKg0 hCN0 hDN0
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  refine ⟨A₀, C_Q, D_Q, max β₀ (canonBetaMin ν), hA₀, hCQ, hDQ, le_max_right _ _, fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  obtain ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPF, HR, hPs_spec, hpts⟩ :=
    hpin β (le_trans (le_max_left _ _) hβs)
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  rw [hL_eq] at HR
  refine ⟨hPs_eq ▸ hPs0, fun σ hσ0 hσ z hre hzlo hzP hzhi => ?_⟩
  rw [← hPs_eq] at hzhi
  obtain ⟨hz_ne, hg_all⟩ := hpts σ hσ0 hσ z hre hzlo hzP hzhi
  rw [hL_eq] at hz_ne
  refine ⟨hz_ne, fun g hg => ?_⟩
  obtain ⟨hdom, hbd⟩ := hg_all g hg
  rw [res_eq_of_isResolventOn D HR hz_ne] at hdom hbd
  change R10.y0Norm D.ha Pr (refP ν β) M
      (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (D.res z g)) ≤
    C_Q * refA ν β ^ D_Q / refP ν β at hbd
  rw [y0Norm_congr_E D.ha hE_eq, ← pinProj_profW'_eq_asmW' D.ha] at hbd
  exact ⟨hdom, hbd⟩

/-! #### 11. `canonPF'_preinter_sector` (`preinterv4:sector`, `BurnRows6a3.preinterv4_sector_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Theorem `preinterv4:sector`** (`BurnRows6a3.preinterv4_sector_family`):
prepared sector rows, filtered outputs, and all `j : ℕ` spectral derivatives stated directly for
`D.prof`, `D.res`, `S.projCentral`, `S.projComp`, `Canon.Ps`, `refColAt ν β a`, and `profW' ν β`
of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_preinter_sector {ν ρ M H J Kg C_N D_N : ℝ} {wPin : ℝ → ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (A₀ C_Q D_Q C_pin D_pin C_filt D_filt C_d βstar : ℝ),
      2 ≤ A₀ ∧ 0 < C_Q ∧ 0 ≤ D_Q ∧ 0 < C_pin ∧ 0 ≤ D_pin ∧
      0 < C_filt ∧ 0 ≤ D_filt ∧ 0 < C_d ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        0 < Ps ∧
        sphere (0 : ℂ) (ρ * a) ⊆ nonEig D.linOp ∧
        rieszP D.res 0 (ρ * a) = S.projCentral ∧
        R10.pinNormDenom wPin P (profW' ν β) ≠ 0 ∧
        R10.pairFormDomain D.ha Fa ∧
        (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
          ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
            z ∈ nonEig D.linOp ∧
            D.res z * S.projComp = D.res z + cauchyRes D.res 0 (ρ * a) z ∧
            ∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
              let U := D.res z g
              let UQ := D.res z (S.projComp g)
              R10.pairFormDomain D.ha U ∧
              R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa U) ≤ C_Q * a ^ D_Q / P ∧
              ‖R10.pinX D.ha wPin P (profW' ν β) U‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) ∧
              R10.pairFormDomain D.ha UQ ∧
              R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa UQ) ≤ C_Q * a ^ D_Q / P ∧
              ‖R10.pinX D.ha wPin P (profW' ν β) UQ‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) ∧
              R10.y0C2Norm D.ha D.prof P M (R10.filterTriple D.ha wPin P (profW' ν β) Fa z UQ) ≤
                C_filt * a ^ D_filt / P) ∧
        (∀ z : ℂ, -(1 / 384 * ‖z‖) ≤ z.re →
          2 * A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
            ∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
              let kf : ℂ → ℂ := fun w => R10.filterK D.ha wPin P (profW' ν β) w (D.res w (S.projComp g))
              let Wf : ℂ → H2Space a :=
                fun w => R10.filterW D.ha wPin P (profW' ν β) Fa w (D.res w (S.projComp g))
              let vf : ℂ → ℂ := fun w => R10.filterV D.ha wPin P (profW' ν β) w (D.res w (S.projComp g))
              ∀ j : ℕ,
                R10.pairFormDomain D.ha (iteratedDeriv j Wf z) ∧
                R10.y0Norm D.ha D.prof P M (iteratedDeriv j Wf z) +
                  ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                  (j.factorial : ℝ) * C_d ^ j * (C_filt * a ^ D_filt / P) / ‖z‖ ^ j) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨A₀, C_Q, D_Q, C_pin, D_pin, C_filt, D_filt, C_d, β₀,
    hA₀, hCQ, hDQ, hCpin, hDpin, hCfilt, hDfilt, hCd, hsec⟩ :=
    BurnRows.preinterv4_sector_family canonColdFamily hν1 hν2 hρ0 hρ32 hM0 hH6 hJ0 hKg0 hCN0 hDN0
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le (2 / ρ + 1)
  obtain ⟨β_r, hβ_r_ge, hamp_rad⟩ := canonPF'_amp_rad_lt_weak hL1 hL2 hwPin (le_refl pocketN0)
  set βstar : ℝ := max (max β₀ β_r) β_A
  refine ⟨A₀, C_Q, D_Q, C_pin, D_pin, C_filt, D_filt, C_d, βstar,
    hA₀, hCQ, hDQ, hCpin, hDpin, hCfilt, hDfilt, hCd,
    hβ_r_ge.trans (le_trans (le_max_right _ _) (le_max_left _ _)), fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβs)
  have hβA : β_A ≤ β := le_trans (le_max_right _ _) hβs
  have hβr : β_r ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)
  obtain ⟨_, _, hcen_S, hcen_A⟩ := hamp_rad β hβ hβr
  obtain ⟨ha, Pr, R, Ps, hPs0, _, _, hPE, hPμ, hPF, HR, hPs_spec, hsph, _, _, _,
    hden_ne, hFa_dom, hwide, hderivs⟩ := hsec β hβ0
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  rw [hL_eq] at HR hsph
  change sphere (0 : ℂ) (ρ * refA ν β) ⊆ nonEig D.linOp at hsph
  have hρa_gt2 : 2 < ρ * refA ν β := by
    have h1 := hβ_A β hβA
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    rw [mul_add, mul_div_cancel₀ _ hρ0.ne', mul_one] at h2
    linarith only [h2, hρ0]
  have hproj_eq : rieszP D.res 0 (ρ * refA ν β) = S.projCentral :=
    S.projCentral_eq_of_radius hρ0
      (by change ρ * refA ν β < (1 / 32 : ℝ) * refA ν β; exact mul_lt_mul_of_pos_right hρ32 D.ha)
      hsph (by linarith only [hcen_S, hρa_gt2]) (by linarith only [hcen_A, hρa_gt2])
      (by change (1 / 32 : ℝ) * refA ν β ≤ refA ν β / 32; ring_nf; exact le_rfl)
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  have hQc_eq : (1 : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)) - rieszP R' 0 (ρ * refA ν β) =
      S.projComp := by
    rw [rieszP_eq_of_isResolventOn D HR' (by positivity) hsph, hproj_eq]; rfl
  have hden_eq : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
    pinNormDenom_profW'_eq_asmW'_refP wPin ν β
  refine ⟨hPs_eq ▸ hPs0, hsph, hproj_eq, hden_eq ▸ hden_ne,
    (refColAt_eq_canonFa ν β).symm ▸ hFa_dom, ?_, ?_⟩
  · intro σ hσ0 hσ z hre hzlo hzhi
    rw [← hPs_eq] at hzhi
    obtain ⟨hz_ne, hmul_eq, hg_all⟩ := hwide σ hσ0 hσ z hre hzlo hzhi
    rw [hL_eq] at hz_ne
    change R' z * (1 - rieszP R' 0 (ρ * refA ν β)) = R' z + cauchyRes R' 0 (ρ * refA ν β) z at hmul_eq
    rw [res_eq_of_isResolventOn D HR' hz_ne, hQc_eq,
      cauchyRes_eq_of_isResolventOn D HR' (by positivity) hsph z] at hmul_eq
    refine ⟨hz_ne, hmul_eq, fun g hg => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg_all g hg
    change R10.pairFormDomain D.ha (R' z g) at h1
    change R10.y0Norm D.ha Pr (refP ν β) M
        (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (R' z g)) ≤
      C_Q * refA ν β ^ D_Q / refP ν β at h2
    change ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) (R' z g)‖ ≤
      C_pin * refA ν β ^ D_pin / (refP ν β * ‖z‖) at h3
    change R10.pairFormDomain D.ha (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g)) at h4
    change R10.y0Norm D.ha Pr (refP ν β) M
        (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
          (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g))) ≤ C_Q * refA ν β ^ D_Q / refP ν β at h5
    change ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g))‖ ≤ C_pin * refA ν β ^ D_pin / (refP ν β * ‖z‖) at h6
    change R10.y0C2Norm D.ha Pr (refP ν β) M
        (R10.filterTriple D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) z
          (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g))) ≤ C_filt * refA ν β ^ D_filt / refP ν β at h7
    rw [res_eq_of_isResolventOn D HR' hz_ne] at h1 h2 h3 h4 h5 h6 h7
    rw [hQc_eq] at h4 h5 h6 h7
    rw [y0Norm_congr_E D.ha hE_eq, ← pinProj_profW'_eq_asmW' D.ha] at h2 h5
    rw [← pinX_profW'_eq_asmW'_refP D.ha] at h3 h6
    rw [y0C2Norm_congr_E D.ha hE_eq, ← filterTriple_profW'_eq_asmW' D.ha] at h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro z hre hzlo hzhi g hg kf Wf vf j
    rw [← hPs_eq] at hzhi
    have hz_ne : z ∈ nonEig D.linOp := by
      have hlo' : A₀ * refA ν β ^ 2 ≤ ‖z‖ := by nlinarith only [hzlo, hA₀, sq_nonneg (refA ν β)]
      have hhi' : ‖z‖ ≤ Ps ^ 2 / refA ν β ^ 12 := by
        have hpos : 0 ≤ Ps ^ 2 / refA ν β ^ 12 := by positivity
        have hhalf : Ps ^ 2 / (2 * refA ν β ^ 12) = (Ps ^ 2 / refA ν β ^ 12) / 2 := by ring
        linarith only [hzhi, hhalf, hpos]
      have h := (hwide (1 / 384) (by norm_num) (by norm_num) z hre hlo' hhi').1
      rwa [hL_eq] at h
    have hnhds : nonEig D.linOp ∈ 𝓝 z := D.hres_open.mem_nhds hz_ne
    have hev_W : (fun w => R10.filterW D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z] Wf := by
      filter_upwards [hnhds] with w hw
      change R10.filterW D.ha wPin (refP ν β) _ _ w (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g)) =
        R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) w (D.res w (S.projComp g))
      rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterW_profW'_eq_asmW' D.ha]
    have hev_k : (fun w => R10.filterK D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z] kf := by
      filter_upwards [hnhds] with w hw
      change R10.filterK D.ha wPin (refP ν β) _ w (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g)) =
        R10.filterK D.ha wPin (refP ν β) (profW' ν β) w (D.res w (S.projComp g))
      rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterK_profW'_eq_asmW' D.ha]
    have hev_v : (fun w => R10.filterV D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z] vf := by
      filter_upwards [hnhds] with w hw
      change R10.filterV D.ha wPin (refP ν β) _ w (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g)) =
        R10.filterV D.ha wPin (refP ν β) (profW' ν β) w (D.res w (S.projComp g))
      rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterV_profW'_eq_asmW' D.ha]
    obtain ⟨hdom, hbd⟩ := hderivs z hre hzlo hzhi g hg j
    change R10.pairFormDomain D.ha (iteratedDeriv j (fun w => R10.filterW D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z) at hdom
    change R10.y0Norm D.ha Pr (refP ν β) M (iteratedDeriv j (fun w => R10.filterW D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
          (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z) +
        ‖iteratedDeriv j (fun w => R10.filterK D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z‖ +
        ‖iteratedDeriv j (fun w => R10.filterV D.ha wPin (refP ν β)
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
          (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z‖ ≤
      (j.factorial : ℝ) * C_d ^ j * (C_filt * refA ν β ^ D_filt / refP ν β) / ‖z‖ ^ j at hbd
    rw [iteratedDeriv_eq_of_eventuallyEq hev_W j] at hdom hbd
    rw [iteratedDeriv_eq_of_eventuallyEq hev_k j, iteratedDeriv_eq_of_eventuallyEq hev_v j,
      y0Norm_congr_E D.ha hE_eq] at hbd
    exact ⟨hdom, hbd⟩

/-! #### 12. `canonPF'_preinter_transition` (`preinterv4:transition`, `BurnRows6a.preinterv4_transition_family`) -/

set_option maxHeartbeats 1600000 in
/-- **`canonPF'`-form of Proposition `preinterv4:transition`** (`BurnRows6a.preinterv4_transition_family`):
prepared transition-band bounds and `j = 0, 1, 2` spectral derivatives stated directly for
`D.prof`, `D.res`, `S.projCentral`, `S.projComp`, `Canon.Ps`, `refColAt ν β a`, and `profW' ν β`
of `PF := canonPF' hL1 hL2 hwPin`. -/
theorem canonPF'_preinter_transition {ν Astar c_strip ρ M H J Kg C_N D_N : ℝ} {wPin : ℝ → ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (hAstar : 0 < Astar) (hc_pos : 0 < c_strip) (hc_le : c_strip ≤ 1 / 32)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (B C_out D_out βstar : ℝ), 1 ≤ B ∧ 0 < C_out ∧ 0 ≤ D_out ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let Ps := Canon.Ps canonK canonK' ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        0 < Ps ∧
        sphere (0 : ℂ) (ρ * a) ⊆ nonEig D.linOp ∧
        rieszP D.res 0 (ρ * a) = S.projCentral ∧
        R10.pinNormDenom wPin P (profW' ν β) ≠ 0 ∧
        R10.pairFormDomain D.ha Fa ∧
        ∀ z : ℂ, -(c_strip / 2 * a) ≤ z.re → B * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 →
          z ∈ nonEig D.linOp ∧
          D.res z * S.projComp = D.res z + cauchyRes D.res 0 (ρ * a) z ∧
          ∀ g : H2Space a, R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
            let fQ : ℂ → H2Space a := fun w => D.res w (S.projComp g)
            let Wf : ℂ → H2Space a := fun w => R10.filterW D.ha wPin P (profW' ν β) Fa w (fQ w)
            let kf : ℂ → ℂ := fun w => R10.filterK D.ha wPin P (profW' ν β) w (fQ w)
            let vf : ℂ → ℂ := fun w => R10.filterV D.ha wPin P (profW' ν β) w (fQ w)
            (R10.pairFormDomain D.ha (D.res z g) ∧
             R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa (D.res z g)) ≤
               C_out * a ^ D_out / P ∧
             ‖R10.pinX D.ha wPin P (profW' ν β) (D.res z g)‖ ≤ C_out * a ^ D_out / (P * ‖z‖)) ∧
            (R10.pairFormDomain D.ha (D.res z (S.projComp g)) ∧
             R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa (D.res z (S.projComp g))) ≤
               C_out * a ^ D_out / P ∧
             ‖R10.pinX D.ha wPin P (profW' ν β) (D.res z (S.projComp g))‖ ≤
               C_out * a ^ D_out / (P * ‖z‖)) ∧
            (∀ j : ℕ, j ≤ 2 →
              R10.pairFormDomain D.ha (iteratedDeriv j Wf z) ∧
              R10.y0Norm D.ha D.prof P M (iteratedDeriv j Wf z) +
                ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                C_out * a ^ D_out / (P * ‖z‖ ^ j)) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨B, C_out, D_out, β₀, hB1, hCout, hDout, htr⟩ :=
    BurnRows.preinterv4_transition_family canonColdFamily hν1 hν2 hAstar hc_pos hc_le hρ0 hρ32
      hM0 hH6 hJ0 hKg0 hCN0 hDN0 hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨β_A, hβ_A⟩ := refA_eventually_ge hν1 hν2.le (2 / ρ + 1)
  obtain ⟨β_r, hβ_r_ge, hamp_rad⟩ := canonPF'_amp_rad_lt_weak hL1 hL2 hwPin (le_refl pocketN0)
  set βstar : ℝ := max (max β₀ β_r) β_A
  refine ⟨B, C_out, D_out, βstar, hB1, hCout, hDout,
    hβ_r_ge.trans (le_trans (le_max_right _ _) (le_max_left _ _)), fun β hβ hβs => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβs)
  have hβA : β_A ≤ β := le_trans (le_max_right _ _) hβs
  have hβr : β_r ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)
  obtain ⟨_, _, hcen_S, hcen_A⟩ := hamp_rad β hβ hβr
  obtain ⟨ha, Pr, R, Ps, hPs0, _, _, hPE, hPμ, hPF, HR, hPs_spec, hsph, _, _, _,
    hden_ne, hFa_dom, hpts⟩ := htr β hβ0
  have hL_eq : coupledLin ha D.hν1 D.hν2 Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha hPE hPμ hPF
  have hE_eq : Pr.E = D.prof.E := by
    rw [hPE]; exact (Canon.isCanonProf_of_exists hPE hPμ hPF).1.symm
  have hPs_eq : Ps = Canon.Ps canonK canonK' ν β := by
    obtain ⟨ξm, hξm, hmax, rfl⟩ := hPs_spec
    exact (Canon.Ps_eq_of_maximizer hξm hmax).symm
  rw [hL_eq] at HR hsph
  change sphere (0 : ℂ) (ρ * refA ν β) ⊆ nonEig D.linOp at hsph
  have hρa_gt2 : 2 < ρ * refA ν β := by
    have h1 := hβ_A β hβA
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    rw [mul_add, mul_div_cancel₀ _ hρ0.ne', mul_one] at h2
    linarith only [h2, hρ0]
  have hproj_eq : rieszP D.res 0 (ρ * refA ν β) = S.projCentral :=
    S.projCentral_eq_of_radius hρ0
      (by change ρ * refA ν β < (1 / 32 : ℝ) * refA ν β; exact mul_lt_mul_of_pos_right hρ32 D.ha)
      hsph (by linarith only [hcen_S, hρa_gt2]) (by linarith only [hcen_A, hρa_gt2])
      (by change (1 / 32 : ℝ) * refA ν β ≤ refA ν β / 32; ring_nf; exact le_rfl)
  let R' : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) := R
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R' := HR
  have hQc_eq : (1 : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)) - rieszP R' 0 (ρ * refA ν β) =
      S.projComp := by
    rw [rieszP_eq_of_isResolventOn D HR' (by positivity) hsph, hproj_eq]; rfl
  have hden_eq : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) :=
    pinNormDenom_profW'_eq_asmW'_refP wPin ν β
  refine ⟨hPs_eq ▸ hPs0, hsph, hproj_eq, hden_eq ▸ hden_ne,
    (refColAt_eq_canonFa ν β).symm ▸ hFa_dom, fun z hre hzlo hzhi => ?_⟩
  obtain ⟨hz_ne, hmul_eq, hg_all⟩ := hpts z hre hzlo hzhi
  rw [hL_eq] at hz_ne
  change R' z * (1 - rieszP R' 0 (ρ * refA ν β)) = R' z + cauchyRes R' 0 (ρ * refA ν β) z at hmul_eq
  rw [res_eq_of_isResolventOn D HR' hz_ne, hQc_eq,
    cauchyRes_eq_of_isResolventOn D HR' (by positivity) hsph z] at hmul_eq
  refine ⟨hz_ne, hmul_eq, fun g hg => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := hg_all g hg
  change R10.pairFormDomain D.ha (R' z g) at h1
  change R10.y0Norm D.ha Pr (refP ν β) M
      (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (R' z g)) ≤
    C_out * refA ν β ^ D_out / refP ν β at h2
  change ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) (R' z g)‖ ≤
    C_out * refA ν β ^ D_out / (refP ν β * ‖z‖) at h3
  change R10.pairFormDomain D.ha (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g)) at h4
  change R10.y0Norm D.ha Pr (refP ν β) M
      (R10.pinProj D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
        (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g))) ≤ C_out * refA ν β ^ D_out / refP ν β at h5
  change ‖R10.pinX D.ha wPin (refP ν β) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
      (R' z ((1 - rieszP R' 0 (ρ * refA ν β)) g))‖ ≤ C_out * refA ν β ^ D_out / (refP ν β * ‖z‖) at h6
  rw [res_eq_of_isResolventOn D HR' hz_ne] at h1 h2 h3 h4 h5 h6
  rw [hQc_eq] at h4 h5 h6
  rw [y0Norm_congr_E D.ha hE_eq, ← pinProj_profW'_eq_asmW' D.ha] at h2 h5
  rw [← pinX_profW'_eq_asmW'_refP D.ha] at h3 h6
  have hnhds : nonEig D.linOp ∈ 𝓝 z := D.hres_open.mem_nhds hz_ne
  have hev_W : (fun w => R10.filterW D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z]
      (fun w => R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) w
        (D.res w (S.projComp g))) := by
    filter_upwards [hnhds] with w hw
    rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterW_profW'_eq_asmW' D.ha]
  have hev_k : (fun w => R10.filterK D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z]
      (fun w => R10.filterK D.ha wPin (refP ν β) (profW' ν β) w (D.res w (S.projComp g))) := by
    filter_upwards [hnhds] with w hw
    rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterK_profW'_eq_asmW' D.ha]
  have hev_v : (fun w => R10.filterV D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) =ᶠ[𝓝 z]
      (fun w => R10.filterV D.ha wPin (refP ν β) (profW' ν β) w (D.res w (S.projComp g))) := by
    filter_upwards [hnhds] with w hw
    rw [res_eq_of_isResolventOn D HR' hw, hQc_eq, ← filterV_profW'_eq_asmW' D.ha]
  refine ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, fun j hj => ?_⟩
  obtain ⟨hdom, hbd⟩ := h7 j hj
  change R10.pairFormDomain D.ha (iteratedDeriv j (fun w => R10.filterW D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z) at hdom
  change R10.y0Norm D.ha Pr (refP ν β) M (iteratedDeriv j (fun w => R10.filterW D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (R10.refCol (refA ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z) +
      ‖iteratedDeriv j (fun w => R10.filterK D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z‖ +
      ‖iteratedDeriv j (fun w => R10.filterV D.ha wPin (refP ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w
        (R' w ((1 - rieszP R' 0 (ρ * refA ν β)) g))) z‖ ≤
    C_out * refA ν β ^ D_out / (refP ν β * ‖z‖ ^ j) at hbd
  rw [iteratedDeriv_eq_of_eventuallyEq hev_W j] at hdom hbd
  rw [iteratedDeriv_eq_of_eventuallyEq hev_k j, iteratedDeriv_eq_of_eventuallyEq hev_v j,
    y0Norm_congr_E D.ha hE_eq] at hbd
  exact ⟨hdom, hbd⟩

end CanonPFForms

end ThermoBlowup.Dyn.PF

