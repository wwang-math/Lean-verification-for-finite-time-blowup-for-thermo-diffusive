import ThermoBlowup.EnergyL2
import ThermoBlowup.FinalCols1
import ThermoBlowup.FinalDom2
import ThermoBlowup.FinalKappa
import ThermoBlowup.LpStar
import ThermoBlowup.DynStmtR6

/-!
# Proposition `rc9:Qfree` for a named profile family

* `qualHypQ_named`: part (i), the linear growth of the eigenvectors and of their derivatives;
* `rc9_Qfree_final_statement`: the statement `rc9_Qfree_statement'` with the source `g = (λ − 𝓛)Y ∈ X²` given by its
  `L²` class. (`rc9_Qfree_statement'` evaluates the pointwise limit of the Hermite expansion of `g`, which is meaningful
  for `Y ∈ D(𝓛)` but not for a general `g ∈ X²`.)
* `qfree_at`: the estimates of part (ii) for a fixed profile. The proposition itself is in `FinalQfree`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact ThermoBlowup.EnergyDom
open ThermoBlowup.AgmonScalar

/-! ### Part (i) -/

section Growth

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- **Hypothesis (Q) holds** for every mode of a named family. -/
theorem qualHypQ_named (h : IsNamed PF lam) : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β → ∀ i : ModeIdx,
    QualHypQ (PF.five β hβ) i := by
  obtain ⟨C, n, β₁, hC, h1⟩ := h.mode_bounds
  obtain ⟨β₂, h2⟩ := refA_lt_refP
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨max β₁ β₂, fun β hβ hb i => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨ha5, haP⟩ := h2 β b2 ν hνI
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  refine ⟨C * refA ν β ^ n * Dyn.refP ν β + C * refA ν β ^ n * Dyn.refP ν β ^ 3, fun x hx => ?_⟩
  obtain ⟨k1, k2⟩ := h1 β hβ b1 i x hx
  have hd : |deriv ((PF.five β hβ).phiU i) x| + |deriv ((PF.five β hβ).phiV i) x| ≤
      C * refA ν β ^ n * Dyn.refP ν β ^ 3 * (1 + x) := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, deriv_even_zero fun x => (phi_even (PF.five β hβ) i x).1,
        deriv_even_zero fun x => (phi_even (PF.five β hβ) i x).2, abs_zero, add_zero]
      positivity
    · obtain ⟨d1, d2⟩ := ouRepD_phi (PF.five β hβ) i h0
      have e1 : phiU1 (PF.five β hβ) i x = deriv ((PF.five β hβ).phiU i) x := by
        unfold phiU1; rw [d1, Complex.ofReal_re]
      have e2 : phiV1 (PF.five β hβ) i x = deriv ((PF.five β hβ).phiV i) x := by
        unfold phiV1; rw [d2, Complex.ofReal_re]
      rw [← e1, ← e2]; exact k2
  linarith

end Growth

/-! ### The real part of an element of the domain -/

section Real

variable {ν β a : ℝ}

/-- `Re w ∈ D(𝓛)`. -/
noncomputable def reDom (ha : 0 < a) (w : (ouDomain ha).prod (ouDomain ha)) : (ouDomain ha).prod (ouDomain ha) :=
  (2⁻¹ : ℂ) • (w + starProdDom ha w)

lemma half_star_ae (U : HSpace a) : (((2⁻¹ : ℂ) • (U + star U) : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
    fun x => (((U : ℝ → ℂ) x).re : ℂ) := by
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (U + star U), Lp.coeFn_add U (star U), Lp_star_ae U] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Complex.add_conj, smul_eq_mul]
  push_cast; ring

lemma reDom_linOp (D : ProfileCoupledData ν β a) (w : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ) :
    (lam : ℂ) • (reDom D.ha w : H2Space a) - D.linOp (reDom D.ha w) =
      (2⁻¹ : ℂ) • (((lam : ℂ) • (w : H2Space a) - D.linOp w) + star ((lam : ℂ) • (w : H2Space a) - D.linOp w)) := by
  have hLstar : D.linOp (starProdDom D.ha w) = star (D.linOp w) :=
    coupledOp_star D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1])) w
  have h1 : D.linOp (reDom D.ha w) = (2⁻¹ : ℂ) • (D.linOp w + star (D.linOp w)) := by
    unfold reDom; rw [map_smul, map_add, hLstar]
  have h2 : (reDom D.ha w : H2Space a) = (2⁻¹ : ℂ) • ((w : H2Space a) + star (w : H2Space a)) := rfl
  have h3 : star ((lam : ℂ) • (w : H2Space a) - D.linOp w) =
      (lam : ℂ) • star (w : H2Space a) - star (D.linOp w) := by
    have e : (lam : ℂ) • (w : H2Space a) - D.linOp w = (lam : ℂ) • (w : H2Space a) + (-1 : ℂ) • D.linOp w := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [e, Prod_Lp_star_add, Prod_Lp_star_smul, Prod_Lp_star_smul, Complex.conj_ofReal, map_neg, map_one,
      neg_one_smul, sub_eq_add_neg]
  rw [h1, h2, h3]
  module

lemma reDom_rep (ha : 0 < a) (w : (ouDomain ha).prod (ouDomain ha)) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (cmp1 (reDom ha w) : HSpace a) x = ((ouRep ha (w : H2Space a).1 x).re : ℂ) ∧
      ouRep ha (cmp2 (reDom ha w) : HSpace a) x = ((ouRep ha (w : H2Space a).2 x).re : ℂ) := by
  have key : ∀ {U : HSpace a}, U ∈ ouDomain ha →
      ouRep ha ((2⁻¹ : ℂ) • (U + star U)) x = ((ouRep ha U x).re : ℂ) := by
    intro U hU
    have f1 := mem_formDomain_of_ouDomain ha ⟨U, hU⟩
    have f2 := star_mem_formDomain ha f1
    have f3 := add_mem_formDomain ha f1 f2
    have h1 : ouRep ha ((2⁻¹ : ℂ) • (U + star U)) x = 2⁻¹ * ouRep ha (U + star U) x :=
      ouRep_smul_of_mem ha (2⁻¹ : ℂ) f3 (smul_mem_formDomain ha _ f3) hx
    have h2 : ouRep ha (U + star U) x = ouRep ha U x + ouRep ha (star U) x := ouRep_add_of_mem ha f1 f2 f3 hx
    rw [h1, h2, ouRep_star ha f1 hx, Complex.add_conj]
    push_cast; ring
  exact ⟨key (Submodule.mem_prod.mp w.2).1, key (Submodule.mem_prod.mp w.2).2⟩

/-- The classes attached to the real functions `y(x) = Re ŵ(|x|)`. -/
lemma real_classes (ha : 0 < a) (U : ouDomain ha) {y : ℝ → ℝ} (hy : ∀ x, 0 ≤ x → ouRep ha (U : HSpace a) x = (y x : ℂ)) :
    ((U : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (y x : ℂ)) ∧
      (dLp ha U : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((deriv y x : ℝ) : ℂ)) ∧
      (EnergyDom.xLp ha U : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((x * y x : ℝ) : ℂ)) ∧
      (_root_.ThermoBlowup.dilOp ha U : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((x * deriv y x : ℝ) : ℂ)) := by
  have hd : ∀ x, 0 < x → ouRepD ha (U : HSpace a) x = ((deriv y x : ℝ) : ℂ) := by
    intro x hx
    have hd := (ouRep_domain ha U).2.2.1 x hx
    have h1 : HasDerivAt y (ouRepD ha (U : HSpace a) x).re x := by
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with t ht
      show y t = Complex.reCLM (ouRep ha (U : HSpace a) t)
      rw [hy t ht.le]; rfl
    have h2 : HasDerivAt (ouRep ha (U : HSpace a)) (((ouRepD ha (U : HSpace a) x).re : ℝ) : ℂ) x := by
      refine h1.ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with t ht using hy t ht.le
    rw [h1.deriv]
    exact hd.unique h2
  have s1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha U)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [s1, ae_pos_ouMeasure a] with x h1 hx
    rw [h1, hy x hx.le]
  · filter_upwards [dLp_ae ha U, ae_pos_ouMeasure a] with x h1 hx
    rw [h1, hd x hx]
  · filter_upwards [EnergyDom.xLp_ae ha U, ae_pos_ouMeasure a] with x h1 hx
    rw [h1, hy x hx.le]; push_cast; ring
  · filter_upwards [dilOp_ae ha U, ae_pos_ouMeasure a] with x h1 hx
    rw [h1, hd x hx]; push_cast; ring

lemma x2Norm_class {F G : HSpace a} {f g : ℝ → ℝ} (hF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (f x : ℂ))
    (hG : (G : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (g x : ℂ)) :
    x2Norm a f g = √(reSq F + reSq G) ∧ x2Norm a f g ^ 2 = reSq F + reSq G := by
  have h1 : ∫ x in Ioi (0 : ℝ), (f x ^ 2 + g x ^ 2) * gw a x = reSq F + reSq G := by
    rw [reSq_eq hF, reSq_eq hG, ← integral_add (reSq_int hF) (reSq_int hG)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Complex.ofReal_re]; ring
  unfold x2Norm
  rw [h1]
  exact ⟨rfl, Real.sq_sqrt (add_nonneg (reSq_nonneg _) (reSq_nonneg _))⟩

end Real

/-! ### Part (ii) -/

/-- **Proposition `rc9:Qfree` (paper line 29278).** The statement `rc9_Qfree_statement'` with the source
`g = (λ − 𝓛)Y ∈ X²` given by its `L²` class. -/
def rc9_Qfree_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ Mstar : ℝ, 0 < Mstar ∧
      ∀ (C : CutsData), Mstar ≤ C.M →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let E := profEvalE ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            -- (i) Qualitative polynomial growth `(Q)` holds unconditionally for unstable modes
            (∀ j ∈ unstableModes, QualHypQ S j) ∧
            -- (ii) Energy bounds `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` for `Y ∈ D(𝓛_β)`
            ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)),
              (9 / 10 : ℝ) * a ≤ lam →
              let g : H2Space a := (lam : ℂ) • (Y : H2Space a) - D.linOp Y
              let Yu := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
              let Yv := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
              let gu := fun x => ((g.1 : ℝ → ℂ) x).re
              let gv := fun x => ((g.2 : ℝ → ℂ) x).re
              IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
              let nY := x2Norm a Yu Yv
              let nY0 := y0FnNorm a P C.M E Yu Yv
              let nxY := x2Norm a (fun x => x * Yu x) (fun x => x * Yv x)
              let H1 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), E x * |Yu x| * |Yv x| * gw a x
              let Hx2 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x
              -- `(uc8:en1)`
              (lam / 4) * nY ^ 2 + ν * x2Norm a (deriv Yu) (deriv Yv) ^ 2 ≤
                x2Norm a gu gv * nY + N.eval a * nY0 ^ 2 + H1 ∧
              -- `(uc8:en2)`
              (lam / 4) * nxY ^ 2 + ν * x2Norm a (fun x => x * deriv Yu x) (fun x => x * deriv Yv x) ^ 2 ≤
                x2Norm a (fun x => x * gu x) (fun x => x * gv x) * nxY +
                  nY ^ 2 + N.eval a * nY0 ^ 2 + Hx2 ∧
              -- `(uc8:Dbound)`
              nxY + x2Norm a (dilOp Yu) (dilOp Yv) ≤
                N.eval a * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
                  nY + P * nY0)

/-- Moving the cut point: the mass of the reaction term between two cuts. -/
lemma cut_move {F : ℝ → ℝ} (h0 : ∀ x, 0 < x → 0 ≤ F x) (hF : IntegrableOn F (Ioi 0)) {ξ₁ ξ₂ B : ℝ} (h1 : 1 ≤ ξ₁)
    (h2 : 1 ≤ ξ₂) (hB0 : 0 ≤ B) (hB : ∀ x ∈ Ioc ξ₁ ξ₂, F x ≤ B) :
    ∫ x in Ioi ξ₁, F x ≤ (∫ x in Ioi ξ₂, F x) + B * (ξ₂ - 1) := by
  have hs : ∀ {ξ : ℝ}, 1 ≤ ξ → IntegrableOn F (Ioi ξ) := fun h => hF.mono_set (Ioi_subset_Ioi (by linarith))
  have hnn : ∀ {ξ : ℝ}, 1 ≤ ξ → 0 ≤ ∫ x in Ioi ξ, F x := fun h =>
    setIntegral_nonneg measurableSet_Ioi fun x hx => h0 x (by linarith [show (_ : ℝ) < x from hx])
  by_cases h : ξ₁ ≤ ξ₂
  · rw [← Ioc_union_Ioi_eq_Ioi h, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hs h1).mono_set Ioc_subset_Ioi_self) (hs h2)]
    have h3 : ‖∫ x in Ioc ξ₁ ξ₂, F x‖ ≤ B * volume.real (Ioc ξ₁ ξ₂) :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x (by linarith [hx.1]))]; exact hB x hx
    rw [Real.volume_real_Ioc_of_le h] at h3
    have h4 := (Real.le_norm_self _).trans h3
    have h5 : B * (ξ₂ - ξ₁) ≤ B * (ξ₂ - 1) := mul_le_mul_of_nonneg_left (by linarith) hB0
    linarith
  · push Not at h
    have h3 : ∫ x in Ioi ξ₁, F x ≤ ∫ x in Ioi ξ₂, F x := by
      refine setIntegral_mono_set (hs h2) ?_ (Filter.Eventually.of_forall (Ioi_subset_Ioi h.le))
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun x hx => h0 x (by linarith [show ξ₂ < x from hx])
    have h4 : 0 ≤ B * (ξ₂ - 1) := mul_nonneg hB0 (by linarith)
    linarith

section Named

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The values on the observation strip are bounded by the strip supremum. -/
lemma le_stripSup {P M : ℝ} (hP : 0 < P) {u v : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    {x : ℝ} (hx : x ∈ stripSet P M) : |u x| ≤ stripSupFn P M u v ∧ |v x| ≤ stripSupFn P M u v := by
  have hsub : stripSet P M ⊆ Icc 0 (1 + (M * Real.log P - innerC0) / P) := fun y hy => by
    refine ⟨hy.1, ?_⟩
    have h1 := (abs_le.mp hy.2).2
    unfold Dyn.etaCoord at h1
    have h2 : y - 1 ≤ (M * Real.log P - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  have hc : ContinuousOn (fun x => max |u x| |v x|) (Ici 0) :=
    continuous_max.comp_continuousOn (hu.abs.prodMk hv.abs)
  have hb : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M) :=
    ((isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)).bddAbove).mono (image_mono hsub)
  have h1 : max |u x| |v x| ≤ stripSupFn P M u v := le_csSup hb ⟨x, hx, rfl⟩
  exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩

/-- A real function with `∫f²m < ∞` is in `L²(m)`. -/
lemma memLp_of_int {a : ℝ} {f : ℝ → ℝ} (hm : AEStronglyMeasurable f (ouMeasure a))
    (hi : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)) : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  refine MemLp.ofReal ((memLp_two_iff_integrable_sq hm).mpr ?_)
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]
  rw [ouW_eq_gw]

set_option maxHeartbeats 4000000 in
/-- The estimates of part (ii) for a fixed profile. -/
theorem qfree_at {ν β a : ℝ} (D : ProfileCoupledData ν β a) (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1)
    (hEc : Continuous D.prof.E) (hFc : Continuous D.prof.F) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → D.prof.F x = D.prof.E x * f x) {P Pm M Npa : ℝ}
    (hU : UC8Energy 150 a ν D.prof.μ Pm D.prof.E f) {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig D.linOp) (ha5 : 50000 ≤ a)
    (hP8 : (10 : ℝ) ^ 8 ≤ P) (hlogP : a / 2 ≤ Real.log P) (hlogU : Real.log P ≤ a) (sc1 : P / 2 ≤ Pm) (sc2 : Pm ≤ 2 * P)
    (hM : 301 ≤ M) (hMP : M * a + 2 ≤ P) (hEP : ∀ x, 0 ≤ x → D.prof.E x ≤ Pm ^ 2 / 2) (hgw : P * gw a 1 ≤ Npa)
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → E x = D.prof.E x) {l : ℝ} (hl : 9 / 10 * a ≤ l)
    (Y : (ouDomain D.ha).prod (ouDomain D.ha)) {N : ℝ} (hN : 10 ^ 10 * a ^ 4 + 20 * Npa * (M * a + 2) ≤ N)
    {Yu Yv gu gv : ℝ → ℝ} (hYu : Yu = fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re)
    (hYv : Yv = fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re)
    (hgu : gu = fun x => ((((l : ℂ) • (Y : H2Space a) - D.linOp Y : H2Space a).1 : ℝ → ℂ) x).re)
    (hgv : gv = fun x => ((((l : ℂ) • (Y : H2Space a) - D.linOp Y : H2Space a).2 : ℝ → ℂ) x).re)
    (hint : IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)) :
    (l / 4 * x2Norm a Yu Yv ^ 2 + ν * x2Norm a (deriv Yu) (deriv Yv) ^ 2 ≤
      x2Norm a gu gv * x2Norm a Yu Yv + N * y0FnNorm a P M E Yu Yv ^ 2 +
        (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint M P), E x * |Yu x| * |Yv x| * gw a x) ∧
    (l / 4 * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ^ 2 +
        ν * x2Norm a (fun x => x * deriv Yu x) (fun x => x * deriv Yv x) ^ 2 ≤
      x2Norm a (fun x => x * gu x) (fun x => x * gv x) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) +
        x2Norm a Yu Yv ^ 2 + N * y0FnNorm a P M E Yu Yv ^ 2 +
        (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x) ∧
    x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) + x2Norm a (dilOp Yu) (dilOp Yv) ≤
      N * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) + x2Norm a Yu Yv +
        P * y0FnNorm a P M E Yu Yv) := by
  have ha := D.ha
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL2 : ν⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]; norm_num; linarith
  have hc0 := innerC0_bounds
  have hP0 : 0 < P := by linarith
  have hPm0 : 0 < Pm := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hgw0 : ∀ x, 0 < gw a x := fun x => gw_pos a x
  -- the real part
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = reDom D.ha Y := ⟨_, rfl⟩
  have rU : ∀ x, 0 ≤ x → ouRep D.ha (cmp1 Y' : HSpace a) x = (Yu x : ℂ) := fun x hx => by
    rw [hY', hYu, (reDom_rep D.ha Y hx).1]; dsimp only; rw [abs_of_nonneg hx]
  have rV : ∀ x, 0 ≤ x → ouRep D.ha (cmp2 Y' : HSpace a) x = (Yv x : ℂ) := fun x hx => by
    rw [hY', hYv, (reDom_rep D.ha Y hx).2]; dsimp only; rw [abs_of_nonneg hx]
  obtain ⟨u1, u2, u3, u4⟩ := real_classes D.ha (cmp1 Y') rU
  obtain ⟨v1, v2, v3, v4⟩ := real_classes D.ha (cmp2 Y') rV
  have cu : ContinuousOn Yu (Ici 0) := by
    have h1 := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha (cmp1 Y))).1
    refine (Complex.continuous_re.comp_continuousOn h1).congr fun x hx => ?_
    rw [hYu]; dsimp only; rw [abs_of_nonneg hx]; rfl
  have cv : ContinuousOn Yv (Ici 0) := by
    have h1 := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha (cmp2 Y))).1
    refine (Complex.continuous_re.comp_continuousOn h1).congr fun x hx => ?_
    rw [hYv]; dsimp only; rw [abs_of_nonneg hx]; rfl
  -- the source
  obtain ⟨g, hg⟩ : ∃ g : H2Space a, g = (l : ℂ) • (Y' : H2Space a) - D.linOp Y' := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g : H2Space a, g = (l : ℂ) • (Y : H2Space a) - D.linOp Y := ⟨_, rfl⟩
  have hgg : g = (2⁻¹ : ℂ) • (g₀ + star g₀) := by rw [hg, hY', hg₀]; exact reDom_linOp D Y l
  rw [← hg₀] at hgu hgv
  have G1 : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (gu x : ℂ) := by
    have e : g.1 = (2⁻¹ : ℂ) • (g₀.1 + star g₀.1) := by rw [hgg]; rfl
    rw [e, hgu]; exact half_star_ae _
  have G2 : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (gv x : ℂ) := by
    have e : g.2 = (2⁻¹ : ℂ) • (g₀.2 + star g₀.2) := by rw [hgg]; rfl
    rw [e, hgv]; exact half_star_ae _
  have mgu : AEStronglyMeasurable gu (ouMeasure a) := by
    rw [hgu]; exact Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have mgv : AEStronglyMeasurable gv (ouMeasure a) := by
    rw [hgv]; exact Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  -- the weighted source
  have cw : Continuous fun x : ℝ => 1 + x := continuous_const.add continuous_id
  have hac := ouMeasure_ac a
  have mW : ∀ {q : ℝ → ℝ}, AEStronglyMeasurable q (ouMeasure a) → (∀ x, q x ^ 2 ≤ gu x ^ 2 + gv x ^ 2) →
      MemLp (fun x => (((1 + x) * q x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    intro q hq hle
    refine memLp_of_int (cw.aestronglyMeasurable.mul hq) ?_
    refine Integrable.mono' hint ?_ ?_
    · exact (((cw.aestronglyMeasurable.mul (hq.mono_ac hac)).pow 2).mul (continuous_gw a).aestronglyMeasurable)
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgw0 x).le), mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _)) (hgw0 x).le
  have mWu := mW mgu fun x => le_add_of_nonneg_right (sq_nonneg _)
  have mWv := mW mgv fun x => le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨Wu, hWu⟩ : ∃ W : HSpace a, W = R10.toLpOU a (fun x => (((1 + x) * gu x : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Wv, hWv⟩ : ∃ W : HSpace a, W = R10.toLpOU a (fun x => (((1 + x) * gv x : ℝ) : ℂ)) := ⟨_, rfl⟩
  have W1 : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (((1 + x) * gu x : ℝ) : ℂ) := by rw [hWu]; exact toLpOU_ae mWu
  have W2 : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (((1 + x) * gv x : ℝ) : ℂ) := by rw [hWv]; exact toLpOU_ae mWv
  have W1' : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (gu x : ℂ) := by
    filter_upwards [W1] with x hx; rw [hx, Complex.ofReal_mul]
  have W2' : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (gv x : ℂ) := by
    filter_upwards [W2] with x hx; rw [hx, Complex.ofReal_mul]
  have W1'' : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.1 : ℝ → ℂ) x := by
    filter_upwards [W1', G1] with x h1 h2; rw [h1, h2]
  have W2'' : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.2 : ℝ → ℂ) x := by
    filter_upwards [W2', G2] with x h1 h2; rw [h1, h2]
  have X1 : ((ratMult.op : HSpace a →L[ℂ] HSpace a) Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((x * gu x : ℝ) : ℂ) := by
    filter_upwards [ratMult_ae W1'] with x hx; rw [hx, Complex.ofReal_mul]
  have X2 : ((ratMult.op : HSpace a →L[ℂ] HSpace a) Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((x * gv x : ℝ) : ℂ) := by
    filter_upwards [ratMult_ae W2'] with x hx; rw [hx, Complex.ofReal_mul]
  -- the strip
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = stripSupFn P M Yu Yv := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact stripSupFn_nonneg _ _ _ _
  have hstrip : ∀ x, x ∈ stripSet P M → |Yu x| ≤ σ ∧ |Yv x| ≤ σ := fun x hx => by
    rw [hσ]; exact le_stripSup hP0 cu cv hx
  have hlogP25 : 25000 ≤ Real.log P := by linarith
  have hYs : ∀ x, 0 ≤ x → |innerC0 + Pm * (x - 1)| ≤ 150 * Real.log Pm →
      |(ouRep D.ha (Y' : H2Space a).1 x).re| + |(ouRep D.ha (Y' : H2Space a).2 x).re| ≤ 2 * σ := by
    intro x hx0 hx
    have h9 := strip_transfer (K := 150) (by norm_num) (by linarith) sc1 sc2 (by linarith) hx
    have h10 : |innerC0 + P * (x - 1)| ≤ M * Real.log P :=
      h9.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    obtain ⟨q1, q2⟩ := hstrip x ⟨hx0, h10⟩
    have r1 : (ouRep D.ha (Y' : H2Space a).1 x).re = Yu x := by
      have := rU x hx0
      show (ouRep D.ha (cmp1 Y' : HSpace a) x).re = _
      rw [this, Complex.ofReal_re]
    have r2 : (ouRep D.ha (Y' : H2Space a).2 x).re = Yv x := by
      have := rV x hx0
      show (ouRep D.ha (cmp2 Y' : HSpace a) x).re = _
      rw [this, Complex.ofReal_re]
    rw [r1, r2]; linarith
  -- the cuts
  have hlogPm : 1 ≤ Real.log Pm := by
    have h1 : Real.log (P / 2) ≤ Real.log Pm := Real.log_le_log (by linarith) sc1
    rw [Real.log_div hP0.ne' two_ne_zero] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  obtain ⟨ξ₁, hξ₁⟩ : ∃ ξ, ξ = 1 + (150 * Real.log Pm - innerC0) / Pm := ⟨_, rfl⟩
  have hξ1 : 1 ≤ ξ₁ := by
    rw [hξ₁]
    have : 0 ≤ (150 * Real.log Pm - innerC0) / Pm := div_nonneg (by linarith [hc0.2]) hPm0.le
    linarith
  obtain ⟨ξ₂, hξ₂⟩ : ∃ ξ, ξ = cutPoint M P := ⟨_, rfl⟩
  have hξ2e : ξ₂ - 1 = (M * Real.log P - innerC0) / P := by rw [hξ₂]; unfold cutPoint; ring
  have hMl1 : 301 * 1 ≤ M * Real.log P := mul_le_mul hM (by linarith) (by norm_num) (by linarith)
  have hMlog : 0 ≤ M * Real.log P - innerC0 := by linarith [hc0.2]
  have hξ2 : 1 ≤ ξ₂ := by
    have : 0 ≤ ξ₂ - 1 := by rw [hξ2e]; exact div_nonneg hMlog hP0.le
    linarith
  have hξ2' : ξ₂ - 1 ≤ (M * a + 2) / P := by
    rw [hξ2e]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    have : M * Real.log P ≤ M * a := mul_le_mul_of_nonneg_left hlogU (by linarith)
    linarith [hc0.1]
  have hξ2'' : ξ₂ ≤ 2 := by
    have : (M * a + 2) / P ≤ 1 := (div_le_one hP0).mpr hMP
    linarith
  have main := dom_energy_L2 D hν2 hEc hFc hf hPm0 hU ha1 (by rw [← hξ₁]; linarith) hz₀ hl Y' (g := g) hg.symm W1'' W2'' hYs
  obtain ⟨mA, mB, mC⟩ := main
  have hξ₁0 : 0 ≤ 1 + (150 * Real.log Pm - innerC0) / Pm := by rw [← hξ₁]; linarith
  -- the fuel norm
  obtain ⟨e, he⟩ : ∃ e, e = a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * Yu x) := ⟨_, rfl⟩
  have hSE : √(reSq ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Y' : H2Space a).1)) =
      xNorm a (fun x => √(E x) * Yu x) := by
    have h1 : ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Y' : H2Space a).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((√(D.prof.E x) * Yu x : ℝ) : ℂ) := by
      filter_upwards [D.prof.SE.op_ae (Y' : H2Space a).1, u1] with x h1 h2
      rw [h1]
      have h3 : ((Y' : H2Space a).1 : ℝ → ℂ) x = (Yu x : ℂ) := h2
      rw [h3, Complex.ofReal_mul]; rfl
    rw [reSq_eq h1]
    unfold xNorm
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp only
    rw [Complex.ofReal_re, hE x (le_of_lt hx)]
  rw [hSE, ← he] at mA mB mC
  have hS : y0FnNorm a P M E Yu Yv = σ + e := by rw [hσ, he]; rfl
  have he0 : 0 ≤ e := by rw [he]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = σ + e := ⟨_, rfl⟩
  have hS00 : 0 ≤ S0 := by rw [hS0]; linarith
  have hσS : σ ≤ S0 := by rw [hS0]; linarith
  have hYt0 : 0 ≤ 2 * σ + e := by linarith
  have hYt : 2 * σ + e ≤ 2 * S0 := by rw [hS0]; linarith
  have hYt2 : (2 * σ + e) ^ 2 ≤ 4 * S0 ^ 2 := by
    calc (2 * σ + e) ^ 2 ≤ (2 * S0) ^ 2 := pow_le_pow_left₀ hYt0 hYt 2
      _ = _ := by ring
  have hσ2 : σ ^ 2 ≤ S0 ^ 2 := pow_le_pow_left₀ hσ0 hσS 2
  -- the reaction terms
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => D.prof.E x * ((|Yu x| * |Yv x|) * gw a x) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : ℝ → ℝ, F = fun x => D.prof.E x * ((|x * Yu x| * |x * Yv x|) * gw a x) := ⟨_, rfl⟩
  have hF0 : ∀ x, 0 < x → 0 ≤ F x := fun x _ => by
    rw [hF]; exact mul_nonneg (D.prof.hE0 x) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hgw0 x).le)
  have hF20 : ∀ x, 0 < x → 0 ≤ F2 x := fun x _ => by
    rw [hF2]; exact mul_nonneg (D.prof.hE0 x) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hgw0 x).le)
  have react_int : ∀ {y z : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn z (Ici 0) →
      IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) → IntegrableOn (fun x => z x ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => D.prof.E x * ((|y x| * |z x|) * gw a x)) (Ioi 0) := by
    intro y z cy cz iy iz
    refine int_dom ((iy.add iz).const_mul D.prof.KE) (hEc.continuousOn.mul ((cy.abs.mul cz.abs).mul
      (continuous_gw a).continuousOn)) fun x _ => ⟨mul_nonneg (D.prof.hE0 x) (mul_nonneg (mul_nonneg (abs_nonneg _)
        (abs_nonneg _)) (hgw0 x).le), ?_⟩
    simp only [Pi.add_apply]
    have h1 : |y x| * |z x| ≤ y x ^ 2 + z x ^ 2 := by
      nlinarith [sq_nonneg (|y x| - |z x|), sq_abs (y x), sq_abs (z x), sq_nonneg (y x), sq_nonneg (z x)]
    refine mul_le_mul (D.prof.hEb x) ?_ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hgw0 x).le)
      ((D.prof.hE0 x).trans (D.prof.hEb x))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h1 (hgw0 x).le
  have iu := reSq_int u1
  have iv := reSq_int v1
  have ixu := reSq_int u3
  have ixv := reSq_int v3
  simp only [Complex.ofReal_re] at iu iv ixu ixv
  have hFi : IntegrableOn F (Ioi 0) := by rw [hF]; exact react_int cu cv iu iv
  have hF2i : IntegrableOn F2 (Ioi 0) := by
    rw [hF2]; exact react_int (continuousOn_id.mul cu) (continuousOn_id.mul cv) ixu ixv
  have hR1 : reReact (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (150 * Real.log Pm - innerC0) / Pm))
      (cmp1 Y' : HSpace a) (cmp2 Y' : HSpace a) = ∫ x in Ioi ξ₁, F x := by
    rw [reReact_eq _ (cutMult_nonneg _ _ _) u1 v1, hξ₁, hF]
    simp only [Complex.ofReal_re, mul_assoc]
    rw [cutMult_int _ _ hξ₁0]
  have hR2 : reReact (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (150 * Real.log Pm - innerC0) / Pm))
      (EnergyDom.xLp D.ha (cmp1 Y')) (EnergyDom.xLp D.ha (cmp2 Y')) = ∫ x in Ioi ξ₁, F2 x := by
    rw [reReact_eq _ (cutMult_nonneg _ _ _) u3 v3, hξ₁, hF2]
    simp only [Complex.ofReal_re, mul_assoc]
    rw [cutMult_int _ _ hξ₁0]
  rw [hR1] at mA
  rw [hR2] at mB
  have hPm2 : Pm ^ 2 / 2 ≤ 2 * P ^ 2 := by nlinarith
  have hpt : ∀ x ∈ Ioc ξ₁ ξ₂, F x ≤ 2 * P ^ 2 * (σ ^ 2 * gw a 1) ∧ F2 x ≤ 4 * (2 * P ^ 2 * (σ ^ 2 * gw a 1)) := by
    intro x hx
    have hx1 : 1 ≤ x := hξ1.trans hx.1.le
    have hx0 : 0 ≤ x := by linarith
    have hx2 : x ≤ 2 := hx.2.trans hξ2''
    have hmem : x ∈ stripSet P M := by
      refine ⟨hx0, abs_le.mpr ⟨?_, ?_⟩⟩
      · unfold Dyn.etaCoord
        have : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith)
        linarith [hc0.1, hMl1]
      · unfold Dyn.etaCoord
        have h1 : x - 1 ≤ (M * Real.log P - innerC0) / P := by rw [← hξ2e]; linarith [hx.2]
        rw [le_div_iff₀ hP0] at h1
        linarith
    obtain ⟨q1, q2⟩ := hstrip x hmem
    have h1 : D.prof.E x ≤ 2 * P ^ 2 := (hEP x hx0).trans hPm2
    have h2 : |Yu x| * |Yv x| ≤ σ ^ 2 := by
      rw [sq]; exact mul_le_mul q1 q2 (abs_nonneg _) hσ0
    have h3 : gw a x ≤ gw a 1 := by
      unfold gw
      refine Real.exp_le_exp.mpr ?_
      have : a * 1 ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hx1 2) (by linarith)
      linarith
    have h4 : (|Yu x| * |Yv x|) * gw a x ≤ σ ^ 2 * gw a 1 := mul_le_mul h2 h3 (hgw0 x).le (sq_nonneg _)
    have h5 : F x ≤ 2 * P ^ 2 * (σ ^ 2 * gw a 1) := by
      rw [hF]
      exact mul_le_mul h1 h4 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hgw0 x).le) (by positivity)
    refine ⟨h5, ?_⟩
    have h6 : F2 x = x ^ 2 * F x := by
      rw [hF, hF2]; dsimp only; rw [abs_mul, abs_mul]
      calc D.prof.E x * (|x| * |Yu x| * (|x| * |Yv x|) * gw a x) =
            |x| ^ 2 * (D.prof.E x * (|Yu x| * |Yv x| * gw a x)) := by ring
        _ = _ := by rw [sq_abs]
    rw [h6]
    have h7 : x ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul h7 h5 (hF0 x (by linarith)) (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Npa * (M * a + 2) := ⟨_, rfl⟩
  have hMa : 0 ≤ M * a + 2 := by have : 0 ≤ M * a := mul_nonneg (by linarith) (by linarith); linarith
  have hNpa0 : 0 ≤ Npa := le_trans (mul_nonneg hP0.le (hgw0 1).le) hgw
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg hNpa0 hMa
  have hBκ : 2 * P ^ 2 * (σ ^ 2 * gw a 1) * (ξ₂ - 1) ≤ 2 * σ ^ 2 * κ := by
    have h1 : 2 * P ^ 2 * (σ ^ 2 * gw a 1) * (ξ₂ - 1) ≤ 2 * P ^ 2 * (σ ^ 2 * gw a 1) * ((M * a + 2) / P) :=
      mul_le_mul_of_nonneg_left hξ2' (by have := (hgw0 1).le; positivity)
    have h2 : 2 * P ^ 2 * (σ ^ 2 * gw a 1) * ((M * a + 2) / P) = 2 * σ ^ 2 * ((P * gw a 1) * (M * a + 2)) := by
      field_simp
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hκ]; exact mul_le_mul_of_nonneg_right hgw hMa
  have hB0 : 0 ≤ 2 * P ^ 2 * (σ ^ 2 * gw a 1) := by have := (hgw0 1).le; positivity
  have cm1 := cut_move hF0 hFi hξ1 hξ2 hB0 fun x hx => (hpt x hx).1
  have cm2 := cut_move hF20 hF2i hξ1 hξ2 (by linarith) fun x hx => (hpt x hx).2
  have hJ1 : ∫ x in Ioi ξ₂, F x = ∫ x in Ioi (cutPoint M P), E x * |Yu x| * |Yv x| * gw a x := by
    rw [hξ₂, hF]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := by have : ξ₂ < x := by rw [hξ₂]; exact hx
                           linarith
    rw [hE x hx0]; ring
  have hJ2 : ∫ x in Ioi ξ₂, F2 x = ∫ x in Ioi (cutPoint M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x := by
    rw [hξ₂, hF2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := by have : ξ₂ < x := by rw [hξ₂]; exact hx
                           linarith
    rw [hE x hx0, abs_mul, abs_mul, abs_of_nonneg hx0]; ring
  rw [hJ1] at cm1
  rw [hJ2] at cm2
  -- the norms
  obtain ⟨n1, n1'⟩ := x2Norm_class u1 v1
  obtain ⟨-, n2'⟩ := x2Norm_class u2 v2
  obtain ⟨n3, n3'⟩ := x2Norm_class u3 v3
  obtain ⟨n4, n4'⟩ := x2Norm_class u4 v4
  obtain ⟨n5, -⟩ := x2Norm_class G1 G2
  obtain ⟨n6, -⟩ := x2Norm_class X1 X2
  obtain ⟨n7, -⟩ := x2Norm_class W1 W2
  rw [← n1, ← n1', ← n2', ← n5] at mA
  rw [← n1', ← n3, ← n3', ← n4', ← n6] at mB
  rw [← n1, ← n3, ← n4, ← n7] at mC
  -- the constants
  have a4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
  have hN0 : energyN0 150 a ≤ 2 * 10 ^ 8 * a ^ 4 := by
    unfold energyN0
    have e1 : 2700 * 150 * a ^ 3 * (4 + 3 * 150 * a) = 1620000 * a ^ 3 + 182250000 * a ^ 4 := by ring
    have a3 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    rw [e1]; linarith
  have hN00 : 0 ≤ energyN0 150 a := by unfold energyN0; positivity
  have hr1 : 0 ≤ a ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hr2 : a ^ (1 / 4 : ℝ) ≤ a ^ 4 := by
    calc a ^ (1 / 4 : ℝ) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      _ = a := Real.rpow_one _
      _ ≤ a ^ 4 := le_self_pow₀ ha1 (by norm_num)
  have hN' : 10 ^ 10 * a ^ 4 + 20 * κ ≤ N := by rw [hκ]; linarith
  have hS2 : 0 ≤ S0 ^ 2 := sq_nonneg _
  have hE1 : energyN0 150 a * (2 * σ + e) ^ 2 ≤ 8 * 10 ^ 8 * a ^ 4 * S0 ^ 2 := by
    calc energyN0 150 a * (2 * σ + e) ^ 2 ≤ 2 * 10 ^ 8 * a ^ 4 * (4 * S0 ^ 2) :=
          mul_le_mul hN0 hYt2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hσκ : σ ^ 2 * κ ≤ S0 ^ 2 * κ := mul_le_mul_of_nonneg_right hσ2 hκ0
  have hσκ0 : 0 ≤ σ ^ 2 * κ := mul_nonneg (sq_nonneg _) hκ0
  have hLp0 : 0 ≤ ν⁻¹ + 1 := by linarith
  have hNS : (10 ^ 10 * a ^ 4 + 20 * κ) * S0 ^ 2 ≤ N * S0 ^ 2 := mul_le_mul_of_nonneg_right hN' hS2
  have haS : 0 ≤ a ^ 4 * S0 ^ 2 := by positivity
  have t1 : (ν⁻¹ + 1) * ∫ x in Ioi ξ₁, F x ≤
      (ν⁻¹ + 1) * (∫ x in Ioi (cutPoint M P), E x * |Yu x| * |Yv x| * gw a x) + 5 * (S0 ^ 2 * κ) := by
    have h1 := mul_le_mul_of_nonneg_left (cm1.trans (add_le_add le_rfl hBκ)) hLp0
    have h2 : (ν⁻¹ + 1) * (2 * σ ^ 2 * κ) ≤ 5 / 2 * (2 * σ ^ 2 * κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [mul_add] at h1
    linarith
  have t2 : (ν⁻¹ + 1) * ∫ x in Ioi ξ₁, F2 x ≤
      (ν⁻¹ + 1) * (∫ x in Ioi (cutPoint M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x) + 20 * (S0 ^ 2 * κ) := by
    have h0 : 4 * (2 * P ^ 2 * (σ ^ 2 * gw a 1)) * (ξ₂ - 1) ≤ 8 * σ ^ 2 * κ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (cm2.trans (add_le_add le_rfl h0)) hLp0
    have h2 : (ν⁻¹ + 1) * (8 * σ ^ 2 * κ) ≤ 5 / 2 * (8 * σ ^ 2 * κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [mul_add] at h1
    linarith
  rw [hS, ← hS0]
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : x2Norm a (dilOp Yu) (dilOp Yv) = x2Norm a (fun x => x * deriv Yu x) (fun x => x * deriv Yv x) := by
    unfold x2Norm dilOp
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only; rw [neg_sq, neg_sq]
  rw [e1]
  refine mC.trans ?_
  have w0 : 0 ≤ x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) := Real.sqrt_nonneg _
  have w1 : 0 ≤ x2Norm a Yu Yv := Real.sqrt_nonneg _
  have w2 : Pm * (2 * σ + e) ≤ 4 * (P * S0) := by
    calc Pm * (2 * σ + e) ≤ (2 * P) * (2 * S0) := mul_le_mul sc2 hYt hYt0 (by linarith)
      _ = _ := by ring
  have w3 : 0 ≤ P * S0 := mul_nonneg hP0.le hS00
  have w4 : 8 * (1 + (energyN0 150 a + 12 * a ^ (1 / 4 : ℝ))) ≤ 2 * 10 ^ 9 * a ^ 4 := by linarith
  have w5 : 0 ≤ 8 * (1 + (energyN0 150 a + 12 * a ^ (1 / 4 : ℝ))) := by positivity
  calc _ ≤ 2 * 10 ^ 9 * a ^ 4 * (4 * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
          x2Norm a Yu Yv + P * S0)) := mul_le_mul w4 (by linarith) (by positivity) (by positivity)
    _ = 8 * 10 ^ 9 * a ^ 4 * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
          x2Norm a Yu Yv + P * S0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end Named

end ThermoBlowup.Dyn.Final
