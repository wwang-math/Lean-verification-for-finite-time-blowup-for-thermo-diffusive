/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3b): Fast Eigenpair (`#46 uc8:fast`) and Shared Analytic Helpers

Delivers 1 of the 19 Part VIIB repaired statements from `DynStmtR5.lean`:
- `#46` `uc8_fast_of` (`uc8:fast`, `DynStmtR5.uc8_fast_statement'`)

together with the shared inhomogeneous weighted-energy, `uc8:hY`, frame `D`-derivative, and
`Need.fasttransferv4_contour PF` helpers imported by `DynVIIB3b2.lean` (`#45 uc8:E3frame`,
`#48 uc8:kappa`).
-/
import ThermoBlowup.DynVIIB2
import ThermoBlowup.DynVIIB3a2
import ThermoBlowup.PairImpulse
import ThermoBlowup.UnstableForcing
import ThermoBlowup.UC8Pinned
import ThermoBlowup.WeightedEnergy
import ThermoBlowup.ColdDepthFacts

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Constant-size dominating `PosPoly` builder (reusable across Parts 3b–4b) -/

/-- Flat constant-size `PosPoly` of degree `d` with leading and constant coefficients equal to `C > 0`.
Eliminates exponential kernel `whnf` blowup when combining polynomial bounds. -/
noncomputable def polyDom (C : ℝ) (hC : 0 < C) (d : ℕ) : PosPoly where
  deg := d
  coeff := fun k => if k = 0 ∨ k = d then C else 0
  nonneg := fun k => by split_ifs <;> linarith
  pos_zero := by simp [hC]
  vanish := fun k hk => by
    have h1 : k ≠ 0 := by omega
    have h2 : k ≠ d := by omega
    simp [h1, h2]

lemma polyDom_eval_ge {C : ℝ} (hC : 0 < C) (d : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    C * a ^ d ≤ (polyDom C hC d).eval a := by
  have ha0 : 0 ≤ a := by linarith
  unfold PosPoly.eval polyDom
  have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hterm : C * a ^ d = (if d = 0 ∨ d = d then C else 0) * a ^ d := by simp
  rw [hterm]
  exact Finset.single_le_sum (f := fun k => (if k = 0 ∨ k = d then C else 0) * a ^ k)
    (fun k _ => mul_nonneg (by split_ifs <;> linarith) (pow_nonneg ha0 k)) hmem

lemma polyDom_eval_le {C : ℝ} (hC : 0 < C) (d : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (polyDom C hC d).eval a ≤ 2 * C * a ^ d := by
  have ha0 : 0 ≤ a := by linarith
  unfold PosPoly.eval polyDom
  by_cases hd0 : d = 0
  · subst hd0; simp; linarith
  · have hmem0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have hmemd : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have hsum : (∑ k ∈ Finset.range (d + 1), (if k = 0 ∨ k = d then C else 0) * a ^ k) =
        C * a ^ 0 + C * a ^ d := by
      rw [← Finset.sum_subset (show ({0, d} : Finset ℕ) ⊆ Finset.range (d + 1) by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption)
        (fun k _ hkn => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkn
          simp [hkn.1, hkn.2])]
      rw [Finset.sum_pair (Ne.symm hd0)]; simp
    rw [hsum, pow_zero, mul_one]
    have h1 : 1 ≤ a ^ d := one_le_pow₀ ha
    nlinarith

/-! ### 2. Literal `Need.*` predicate for Parts III–IV fast contour & parameter differentiation -/

namespace Need

/-- **Parts III–IV fast-contour resolvent, profile parameter derivatives, and eigenpair
differentiation on `PF`** (`fasttransferv4:contour`, `assemblev3:parameter-scalars/functions`,
`ampparamv4:domain`, `centralpinv4:theorem`, `directv4:cor:239`, `filteredprepv6:Favalues`,
`geomprepv4:prepared`; `paper.txt` lines 27540–27736):
1. Fast contour resolvent bound `‖D.res ζ‖ ≤ Cfast * P⁻²` on `sphere λ_f r_f` (`fasttransferv4:contour`).
2. Parameter derivative bounds on `μ̇`, `Ė`, `(E f)̇` (`assemblev3:parameter-scalars/functions`).
3. Smoothness & real-preservation of unstable eigenpairs / profile columns, the `X`-gauge fast
   connection identity for `γ_f`, and the differentiated family identity `(uc8:LdotFa)` for
   `j ∈ frameModes` (`ampparamv4:domain`, `geomprepv4:prepared`).
4. Central row bounds, weighted profile norms, and `𝓛 F_a = 2 a F_a + 2 μ F_0` in `H2Space a`
   (`centralpinv4:theorem`, `directv4:cor:239`, `filteredprepv6:Favalues`). -/
def fasttransferv4_contour {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cfast Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cfast ∧ 0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      let F0dot := fun x => refDot (fun β' => refF0U ν β' x) β
      -- (1) `fasttransferv4:contour`
      (∀ ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast), ‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)) ∧
      -- (2) `assemblev3:parameter-scalars` & `assemblev3:parameter-functions`
      (|refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)) ∧
      -- (3) `ampparamv4:domain` & `geomprepv4:prepared`
      ((∀ j ∈ unstableModes, ContDiff ℝ ∞ (S.phiU j) ∧ ContDiff ℝ ∞ (S.phiV j)) ∧
        ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β) ∧
        (∀ j ∈ unstableModes, ∀ u v : ℝ → ℝ,
          (S.psi j (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0) ∧
        -- Fast `X`-gauge connection identity
        (let LdotPhiF : H2Space a :=
          (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
           R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
         let nSq : ℝ := ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
         2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
             inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
           modeGamma PF β .fast * nSq) =
           (refDot (refA ν) β / 2) *
             x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2) ∧
        -- Differentiated family identity `(uc8:LdotFa)` for frame modes
        (∀ j ∈ frameModes,
          S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
            (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
            (2 * a - S.eig j) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j F0dot (fun _ => 0)) ∧
        xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ Npar.eval a * P) ∧
      -- (4) `centralpinv4:theorem`, `directv4:cor:239`, `filteredprepv6:Favalues`
      ((∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
          ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖) ∧
        x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
          Npar.eval a * P ∧
        (∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2) ∧
        D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
          ((2 * a : ℝ) : ℂ) • refColAt ν β a +
            ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))

end Need

/-! ### 3. Shared Analytic Helpers: Contour Bound, Inhomogeneous Classical ODE, `uc8:hY`, Energy -/

section Helpers3b

/-- Direct contour norm bound for `S.reducedRes j` from a sphere bound on `D.res`. -/
lemma reducedRes_norm_le_of_sphere {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) {M : ℝ}
    (hsph : ∀ ζ ∈ Metric.sphere (S.eig j : ℂ) (S.rad j), ‖D.res ζ‖ ≤ M) :
    ‖S.reducedRes j‖ ≤ M := by
  have hr : 0 < S.rad j := S.hrad_pos j
  unfold FiveModeData.reducedRes cInt
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hint := circleIntegral.norm_integral_le_of_norm_le_const (c := (S.eig j : ℂ)) (R := S.rad j)
    (f := fun z : ℂ => (z - (S.eig j : ℂ))⁻¹ • D.res z) (C := (S.rad j)⁻¹ * M) hr.le fun z hz => by
    rw [norm_smul, norm_inv]
    have hdist : ‖z - (S.eig j : ℂ)‖ = S.rad j := by
      simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    rw [hdist]
    exact mul_le_mul_of_nonneg_left (hsph z hz) (inv_nonneg.mpr hr.le)
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C((S.eig j : ℂ), S.rad j), (z - (S.eig j : ℂ))⁻¹ • D.res z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * S.rad j * ((S.rad j)⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M := by field_simp [Real.pi_pos.ne', hr.ne']

/-- For any `Y ∈ (ouDomain D.ha).prod (ouDomain D.ha)`, the `x2Norm` of the real part of its
canonical representative is bounded by `√2 * ‖Y‖`. -/
lemma x2Norm_ouRep_re_le {ν β a : ℝ} {D : ProfileCoupledData ν β a}
    (Y : (ouDomain D.ha).prod (ouDomain D.ha)) :
    x2Norm a (fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re)
      (fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re) ≤ √2 * ‖(Y : H2Space a)‖ := by
  set Y1 : ouDomain D.ha := ⟨(Y : H2Space a).1, (Submodule.mem_prod.mp Y.2).1⟩
  set Y2 : ouDomain D.ha := ⟨(Y : H2Space a).2, (Submodule.mem_prod.mp Y.2).2⟩
  have mk_bound : ∀ (Z : ouDomain D.ha),
      IntegrableOn (fun x => (ouRep D.ha (Z : HSpace a) |x|).re ^ 2 * gw a x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (ouRep D.ha (Z : HSpace a) |x|).re ^ 2 * gw a x ≤ ‖(Z : HSpace a)‖ ^ 2 := by
    intro Z
    have hfZ := mem_formDomain_of_ouDomain D.ha Z
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (Z : HSpace a))
    have hae := (ouRep_spec D.ha hfZ).2.1
    have hcongr : Integrable (fun x => ‖ouRep D.ha (Z : HSpace a) x‖ ^ 2) (ouMeasure a) :=
      hmem.congr (hae.mono fun x hx => by
        change ‖((Z : HSpace a) : ℝ → ℂ) x‖ ^ 2 = ‖ouRep D.ha (Z : HSpace a) x‖ ^ 2; rw [hx])
    have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
    have hi_norm : IntegrableOn (fun x => ‖ouRep D.ha (Z : HSpace a) x‖ ^ 2 * gw a x) (Ioi 0) :=
      IntegrableOn.congr_fun hcongr' (fun x _ => by
        rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]) measurableSet_Ioi
    have hc_re : ContinuousOn (fun x => (ouRep D.ha (Z : HSpace a) |x|).re ^ 2 * gw a x) (Ioi 0) := by
      have h1 := (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfZ).1).mono Ioi_subset_Ici_self
      exact ((h1.congr fun x hx => by simp [abs_of_pos (mem_Ioi.mp hx)]).pow 2).mul
        (continuous_gw a).continuousOn
    have hi_re : IntegrableOn (fun x => (ouRep D.ha (Z : HSpace a) |x|).re ^ 2 * gw a x) (Ioi 0) :=
      hi_norm.mono' (hc_re.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le),
            abs_of_pos (mem_Ioi.mp hx)]
          exact mul_le_mul_of_nonneg_right (re_sq_le_norm_sq _) (gw_pos a x).le))
    refine ⟨hi_re, ?_⟩
    rw [norm_sq_eq_integral_ouRep D.ha hfZ, integral_ouMeasure a]
    have hmono := setIntegral_mono_on hi_re hi_norm measurableSet_Ioi fun x hx => by
      rw [abs_of_pos (mem_Ioi.mp hx)]
      exact mul_le_mul_of_nonneg_right (re_sq_le_norm_sq _) (gw_pos a x).le
    exact hmono.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [smul_eq_mul, ouW_eq_gw, mul_comm])
  obtain ⟨hi_re1, hsq1⟩ := mk_bound Y1
  obtain ⟨hi_re2, hsq2⟩ := mk_bound Y2
  have h1m : ‖(Y : H2Space a).1‖ ^ 2 ≤ ‖(Y : H2Space a)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h2m : ‖(Y : H2Space a).2‖ ^ 2 ≤ ‖(Y : H2Space a)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  unfold x2Norm
  have hsum : ∫ x in Ioi (0 : ℝ), ((ouRep D.ha (Y : H2Space a).1 |x|).re ^ 2 +
        (ouRep D.ha (Y : H2Space a).2 |x|).re ^ 2) * gw a x ≤ (√2 * ‖(Y : H2Space a)‖) ^ 2 := by
    have heq : (fun x => ((ouRep D.ha (Y : H2Space a).1 |x|).re ^ 2 +
          (ouRep D.ha (Y : H2Space a).2 |x|).re ^ 2) * gw a x) =
        fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re ^ 2 * gw a x +
          (ouRep D.ha (Y : H2Space a).2 |x|).re ^ 2 * gw a x := by funext x; ring
    rw [heq, integral_add hi_re1 hi_re2, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hsq1, hsq2, h1m, h2m]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

set_option maxHeartbeats 800000 in
/-- **Inhomogeneous classical `C²` ODE** for any `Y ∈ (ouDomain D.ha).prod (ouDomain D.ha)` solving
`(lam : ℂ) • Y - D.linOp Y = (toLpOU a gu, toLpOU a gv)` with continuous `gu, gv` of polynomial
growth, proved directly from `commonOp_classical_ae` and `ouGen_classical`. -/
lemma coupled_inhom_classical {ν β a : ℝ} {D : ProfileCoupledData ν β a}
    (hfc : ContinuousOn (profF ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hprofE_c : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF_c : Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
    (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (gu gv : ℝ → ℝ)
    (hgu_c : ContinuousOn gu (Ici 0)) (hgv_c : ContinuousOn gv (Ici 0))
    (hgu_lp : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a))
    (hgv_lp : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a))
    (heq : (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))) :
    let Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
    let Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
    ∃ u1 u2 v1 v2 : ℝ → ℝ,
      (∀ x, HasDerivAt Yu (u1 x) x) ∧ (∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x) ∧
      (∀ x, HasDerivAt Yv (v1 x) x) ∧ (∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x) ∧
      ContinuousOn u2 (Ici 0) ∧ ContinuousOn v2 (Ici 0) ∧
      u1 0 = 0 ∧ v1 0 = 0 ∧
      (∀ x ≥ 0, u1 x = (ouRepD D.ha (Y : H2Space a).1 x).re ∧
        v1 x = (ouRepD D.ha (Y : H2Space a).2 x).re) ∧
      (∀ x ∈ Ioi (0 : ℝ),
        lam * Yu x - (ν * u2 x - a * x * u1 x) - refMu ν β * Yu x +
          profEvalE ν β x * (Yu x + profF ν β x * Yv x) = gu x ∧
        lam * Yv x - (v2 x - a * x * v1 x) -
          ν⁻¹ * profEvalE ν β x * (Yu x + profF ν β x * Yv x) = gv x) := by
  have hν0 : 0 < ν := by linarith [D.hν1]
  set E := profEvalE ν β
  set f := profF ν β
  set μ := refMu ν β
  set Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
  set Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
  set Y1 : ouDomain D.ha := ⟨(Y : H2Space a).1, (Submodule.mem_prod.mp Y.2).1⟩
  set Y2 : ouDomain D.ha := ⟨(Y : H2Space a).2, (Submodule.mem_prod.mp Y.2).2⟩
  obtain ⟨hu1c, hu10, hud_pos, -⟩ := ouRep_domain D.ha Y1
  obtain ⟨hv1c, hv10, hvd_pos, -⟩ := ouRep_domain D.ha Y2
  have hf1 := mem_formDomain_of_ouDomain D.ha Y1
  have hf2 := mem_formDomain_of_ouDomain D.ha Y2
  have huc : ContinuousOn Yu (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hf1).1).congr fun x hx => by
      change (ouRep D.ha (Y : H2Space a).1 |x|).re = (ouRep D.ha (Y : H2Space a).1 x).re
      rw [abs_of_nonneg (mem_Ici.mp hx)]
  have hvc : ContinuousOn Yv (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hf2).1).congr fun x hx => by
      change (ouRep D.ha (Y : H2Space a).2 |x|).re = (ouRep D.ha (Y : H2Space a).2 x).re
      rw [abs_of_nonneg (mem_Ici.mp hx)]
  have hud_re : ∀ x, 0 < x → HasDerivAt Yu ((ouRepD D.ha (Y : H2Space a).1 x).re) x := fun x hx => by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hud_pos x hx)
    exact h1.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      change (ouRep D.ha (Y : H2Space a).1 |t|).re = (ouRep D.ha (Y : H2Space a).1 t).re
      rw [abs_of_pos (mem_Ioi.mp ht)])
  have hvd_re : ∀ x, 0 < x → HasDerivAt Yv ((ouRepD D.ha (Y : H2Space a).2 x).re) x := fun x hx => by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hvd_pos x hx)
    exact h1.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      change (ouRep D.ha (Y : H2Space a).2 |t|).re = (ouRep D.ha (Y : H2Space a).2 t).re
      rw [abs_of_pos (mem_Ioi.mp ht)])
  have hu10_re : (ouRepD D.ha (Y : H2Space a).1 0).re = 0 := by
    change (ouRepD D.ha (Y1 : HSpace a) 0).re = 0; rw [hu10]; rfl
  have hv10_re : (ouRepD D.ha (Y : H2Space a).2 0).re = 0 := by
    change (ouRepD D.ha (Y2 : HSpace a) 0).re = 0; rw [hv10]; rfl
  obtain ⟨hu_d, hu1_cont, hu1_zero⟩ := even_hasDerivAt_all
    (g := Yu) (g1 := fun x => (ouRepD D.ha (Y : H2Space a).1 x).re)
    (fun x => by simp [Yu]) huc (Complex.continuous_re.comp_continuousOn hu1c) hu10_re hud_re
  obtain ⟨hv_d, hv1_cont, hv1_zero⟩ := even_hasDerivAt_all
    (g := Yv) (g1 := fun x => (ouRepD D.ha (Y : H2Space a).2 x).re)
    (fun x => by simp [Yv]) hvc (Complex.continuous_re.comp_continuousOn hv1c) hv10_re hvd_re
  set u1 : ℝ → ℝ := fun x =>
    if 0 ≤ x then (ouRepD D.ha (Y : H2Space a).1 x).re
    else -(ouRepD D.ha (Y : H2Space a).1 (-x)).re
  set v1 : ℝ → ℝ := fun x =>
    if 0 ≤ x then (ouRepD D.ha (Y : H2Space a).2 x).re
    else -(ouRepD D.ha (Y : H2Space a).2 (-x)).re
  set u2 : ℝ → ℝ := fun x =>
    ν⁻¹ * (a * x * u1 x + (lam - μ + E x) * Yu x + E x * f x * Yv x - gu x)
  set v2 : ℝ → ℝ := fun x =>
    a * x * v1 x + lam * Yv x - ν⁻¹ * E x * (Yu x + f x * Yv x) - gv x
  have hu2_c : ContinuousOn u2 (Ici 0) :=
    continuousOn_const.mul (((((continuousOn_const.mul continuousOn_id).mul hu1_cont.continuousOn).add
      ((continuousOn_const.add hEc).mul huc)).add ((hEc.mul hfc).mul hvc)).sub hgu_c)
  have hv2_c : ContinuousOn v2 (Ici 0) :=
    ((((continuousOn_const.mul continuousOn_id).mul hv1_cont.continuousOn).add
      (continuousOn_const.mul hvc)).sub
      ((continuousOn_const.mul hEc).mul (huc.add (hfc.mul hvc)))).sub hgv_c
  have hVc : Continuous D.prof.Vm.f := by
    show Continuous (fun x => D.prof.μ - D.prof.E x); rw [D.hE_eq]; exact continuous_const.sub hprofE_c
  have hβc : Continuous D.prof.Bm.f := by
    show Continuous (fun x => -D.prof.F x); rw [D.hF_eq]; exact hprofF_c.neg
  have hγc : Continuous (D.prof.Cm (ν := ν) hν0).f := by
    show Continuous (fun x => ν⁻¹ * D.prof.E x); rw [D.hE_eq]; exact continuous_const.mul hprofE_c
  have hρc : Continuous (D.prof.Rm (ν := ν) hν0).f := by
    show Continuous (fun x => ν⁻¹ * D.prof.F x); rw [D.hF_eq]; exact continuous_const.mul hprofF_c
  have hlin : D.linOp Y = (lam : ℂ) • (Y : H2Space a) -
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) := by
    rw [← heq]; abel
  have h1 := congrArg Prod.fst hlin
  have h2 := congrArg Prod.snd hlin
  change commonOp D.ha D.hν1 D.hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound Y1 +
      D.prof.Bm.op (Y : H2Space a).2 =
      (lam : ℂ) • (Y : H2Space a).1 - R10.toLpOU a (fun x => (gu x : ℂ)) at h1
  change ouGen D.ha Y2 + ((D.prof.Cm (ν := ν) hν0).op (Y : H2Space a).1 +
      (D.prof.Rm (ν := ν) hν0).op (Y : H2Space a).2) =
      (lam : ℂ) • (Y : H2Space a).2 - R10.toLpOU a (fun x => (gv x : ℂ)) at h2
  have hT1 : commonOp D.ha D.hν1 D.hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound Y1 =
      (lam : ℂ) • (Y : H2Space a).1 - R10.toLpOU a (fun x => (gu x : ℂ)) - D.prof.Bm.op (Y : H2Space a).2 := by
    rw [← h1]; abel
  have hT2 : ouGen D.ha Y2 =
      (lam : ℂ) • (Y : H2Space a).2 - R10.toLpOU a (fun x => (gv x : ℂ)) -
        (D.prof.Cm (ν := ν) hν0).op (Y : H2Space a).1 - (D.prof.Rm (ν := ν) hν0).op (Y : H2Space a).2 := by
    rw [← h2]; abel
  have hae1 : (commonOp D.ha D.hν1 D.hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound Y1 : ℝ → ℂ)
      =ᵐ[ouMeasure a]
      fun t => (lam : ℂ) * ouRep D.ha (Y : H2Space a).1 t - (gu t : ℂ) -
        (D.prof.Bm.f t : ℂ) * ouRep D.ha (Y : H2Space a).2 t := by
    rw [hT1]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (Y : H2Space a).1 - R10.toLpOU a (fun x => (gu x : ℂ)))
        (D.prof.Bm.op (Y : H2Space a).2),
      Lp.coeFn_sub ((lam : ℂ) • (Y : H2Space a).1) (R10.toLpOU a (fun x => (gu x : ℂ))),
      Lp.coeFn_smul (lam : ℂ) (Y : H2Space a).1,
      R10.toLpOU_coeFn_of_memLp hgu_lp, D.prof.Bm.op_ae (Y : H2Space a).2,
      (ouRep_spec D.ha hf1).2.1, (ouRep_spec D.ha hf2).2.1] with t c1 c2 c3 c4 c5 c6 c7
    rw [c1, Pi.sub_apply, c2, Pi.sub_apply, c3, Pi.smul_apply, c4, c5, c6, c7, smul_eq_mul]
  have hae2 : (ouGen D.ha Y2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => (lam : ℂ) * ouRep D.ha (Y : H2Space a).2 t - (gv t : ℂ) -
        ((D.prof.Cm (ν := ν) hν0).f t : ℂ) * ouRep D.ha (Y : H2Space a).1 t -
        ((D.prof.Rm (ν := ν) hν0).f t : ℂ) * ouRep D.ha (Y : H2Space a).2 t := by
    rw [hT2]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (Y : H2Space a).2 - R10.toLpOU a (fun x => (gv x : ℂ)) -
        (D.prof.Cm (ν := ν) hν0).op (Y : H2Space a).1) ((D.prof.Rm (ν := ν) hν0).op (Y : H2Space a).2),
      Lp.coeFn_sub ((lam : ℂ) • (Y : H2Space a).2 - R10.toLpOU a (fun x => (gv x : ℂ)))
        ((D.prof.Cm (ν := ν) hν0).op (Y : H2Space a).1),
      Lp.coeFn_sub ((lam : ℂ) • (Y : H2Space a).2) (R10.toLpOU a (fun x => (gv x : ℂ))),
      Lp.coeFn_smul (lam : ℂ) (Y : H2Space a).2, R10.toLpOU_coeFn_of_memLp hgv_lp,
      (D.prof.Cm (ν := ν) hν0).op_ae (Y : H2Space a).1,
      (D.prof.Rm (ν := ν) hν0).op_ae (Y : H2Space a).2,
      (ouRep_spec D.ha hf1).2.1, (ouRep_spec D.ha hf2).2.1] with t c1 c2 c3 c4 c5 c6 c7 c8 c9
    rw [c1, Pi.sub_apply, c2, Pi.sub_apply, c3, Pi.sub_apply, c4, Pi.smul_apply, c5, c6, c7, c8, c9,
      smul_eq_mul]
  have hfc1 : ContinuousOn (fun t => (lam : ℂ) * ouRep D.ha (Y : H2Space a).1 t - (gu t : ℂ) -
      (D.prof.Bm.f t : ℂ) * ouRep D.ha (Y : H2Space a).2 t) (Ici 0) :=
    ((continuousOn_const.mul (ouRep_spec D.ha hf1).1).sub (Complex.continuous_ofReal.comp_continuousOn hgu_c)).sub
      ((Complex.continuous_ofReal.comp hβc).continuousOn.mul (ouRep_spec D.ha hf2).1)
  have hfc2 : ContinuousOn (fun t => (lam : ℂ) * ouRep D.ha (Y : H2Space a).2 t - (gv t : ℂ) -
      ((D.prof.Cm (ν := ν) hν0).f t : ℂ) * ouRep D.ha (Y : H2Space a).1 t -
      ((D.prof.Rm (ν := ν) hν0).f t : ℂ) * ouRep D.ha (Y : H2Space a).2 t) (Ici 0) :=
    (((continuousOn_const.mul (ouRep_spec D.ha hf2).1).sub (Complex.continuous_ofReal.comp_continuousOn hgv_c)).sub
      ((Complex.continuous_ofReal.comp hγc).continuousOn.mul (ouRep_spec D.ha hf1).1)).sub
      ((Complex.continuous_ofReal.comp hρc).continuousOn.mul (ouRep_spec D.ha hf2).1)
  have hu1_d_pos : ∀ x, 0 < x → HasDerivAt u1 (u2 x) x := fun x hx => by
    have hc := commonOp_classical_ae D.ha D.hν1 D.hν2 D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound hVc Y1 hfc1 hae1 hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hev : u1 =ᶠ[𝓝 x] fun t => (ouRepD D.ha (Y : H2Space a).1 t).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; simp [u1, (mem_Ioi.mp ht).le]
    refine (hre.congr_of_eventuallyEq hev).congr_deriv ?_
    have hE_at : D.prof.E x = E x := by rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
    have hF_at : D.prof.F x = E x * f x := by
      rw [D.hF_eq]; dsimp only; rw [← profEvalE_eq_profE hx.le, max_eq_left hx.le]
      unfold f profF; rw [abs_of_nonneg hx.le]
    have hVm_at : D.prof.Vm.f x = μ - E x := by show D.prof.μ - D.prof.E x = _; rw [D.hμ_eq, hE_at]
    have hBm_at : D.prof.Bm.f x = -(E x * f x) := by show -D.prof.F x = _; rw [hF_at]
    have hYu_at : (ouRep D.ha (Y : H2Space a).1 x).re = Yu x := by simp [Yu, abs_of_pos hx]
    have hYv_at : (ouRep D.ha (Y : H2Space a).2 x).re = Yv x := by simp [Yv, abs_of_pos hx]
    have hu1_at : (ouRepD D.ha (Y : H2Space a).1 x).re = u1 x := by simp [u1, hx.le]
    simp only [Complex.reCLM_apply, hVm_at, hBm_at]
    rw [show ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD D.ha (Y : H2Space a).1 x +
        ((lam : ℂ) * ouRep D.ha (Y : H2Space a).1 x - (gu x : ℂ) -
          ((-(E x * f x) : ℝ) : ℂ) * ouRep D.ha (Y : H2Space a).2 x) -
        ((μ - E x : ℝ) : ℂ) * ouRep D.ha (Y : H2Space a).1 x)).re =
      ν⁻¹ * (a * x * (ouRepD D.ha (Y : H2Space a).1 x).re +
        (lam * (ouRep D.ha (Y : H2Space a).1 x).re - gu x -
          (-(E x * f x)) * (ouRep D.ha (Y : H2Space a).2 x).re) -
        (μ - E x) * (ouRep D.ha (Y : H2Space a).1 x).re) by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]]
    rw [hYu_at, hYv_at, hu1_at]; unfold u2; ring
  have hv1_d_pos : ∀ x, 0 < x → HasDerivAt v1 (v2 x) x := fun x hx => by
    have hc := ouGen_classical D.ha Y2 hfc2 hae2 hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hev : v1 =ᶠ[𝓝 x] fun t => (ouRepD D.ha (Y : H2Space a).2 t).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; simp [v1, (mem_Ioi.mp ht).le]
    refine (hre.congr_of_eventuallyEq hev).congr_deriv ?_
    have hE_at : D.prof.E x = E x := by rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
    have hF_at : D.prof.F x = E x * f x := by
      rw [D.hF_eq]; dsimp only; rw [← profEvalE_eq_profE hx.le, max_eq_left hx.le]
      unfold f profF; rw [abs_of_nonneg hx.le]
    have hγ_at : (D.prof.Cm (ν := ν) hν0).f x = ν⁻¹ * E x := by show ν⁻¹ * D.prof.E x = _; rw [hE_at]
    have hρ_at : (D.prof.Rm (ν := ν) hν0).f x = ν⁻¹ * (E x * f x) := by show ν⁻¹ * D.prof.F x = _; rw [hF_at]
    have hYu_at : (ouRep D.ha (Y : H2Space a).1 x).re = Yu x := by simp [Yu, abs_of_pos hx]
    have hYv_at : (ouRep D.ha (Y : H2Space a).2 x).re = Yv x := by simp [Yv, abs_of_pos hx]
    have hv1_at : (ouRepD D.ha (Y : H2Space a).2 x).re = v1 x := by simp [v1, hx.le]
    simp only [Complex.reCLM_apply, hγ_at, hρ_at]
    rw [show (((a * x : ℝ) : ℂ) * ouRepD D.ha (Y : H2Space a).2 x +
        ((lam : ℂ) * ouRep D.ha (Y : H2Space a).2 x - (gv x : ℂ) -
          ((ν⁻¹ * E x : ℝ) : ℂ) * ouRep D.ha (Y : H2Space a).1 x -
          ((ν⁻¹ * (E x * f x) : ℝ) : ℂ) * ouRep D.ha (Y : H2Space a).2 x)).re =
      a * x * (ouRepD D.ha (Y : H2Space a).2 x).re +
        (lam * (ouRep D.ha (Y : H2Space a).2 x).re - gv x -
          (ν⁻¹ * E x) * (ouRep D.ha (Y : H2Space a).1 x).re -
          (ν⁻¹ * (E x * f x)) * (ouRep D.ha (Y : H2Space a).2 x).re) by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]]
    rw [hYu_at, hYv_at, hv1_at]; unfold v2; ring
  have hu1_d_all := odd_hasDerivAt_all (g1 := u1) (g2 := u2)
    (fun x => by
      dsimp only [u1]
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have h1 : (0 : ℝ) ≤ -x := by linarith only [hneg]
        have h2 : ¬ (0 : ℝ) ≤ x := not_le.mpr hneg
        simp only [h1, h2, ↓reduceIte, neg_neg]
      · simp [hu10_re]
      · have h1 : ¬ (0 : ℝ) ≤ -x := by linarith only [hpos]
        simp only [h1, hpos.le, ↓reduceIte, neg_neg])
    hu1_cont.continuousOn hu1_zero hu2_c hu1_d_pos
  have hv1_d_all := odd_hasDerivAt_all (g1 := v1) (g2 := v2)
    (fun x => by
      dsimp only [v1]
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have h1 : (0 : ℝ) ≤ -x := by linarith only [hneg]
        have h2 : ¬ (0 : ℝ) ≤ x := not_le.mpr hneg
        simp only [h1, h2, ↓reduceIte, neg_neg]
      · simp [hv10_re]
      · have h1 : ¬ (0 : ℝ) ≤ -x := by linarith only [hpos]
        simp only [h1, hpos.le, ↓reduceIte, neg_neg])
    hv1_cont.continuousOn hv1_zero hv2_c hv1_d_pos
  refine ⟨u1, u2, v1, v2, hu_d, fun x hx => ?_, hv_d, fun x hx => ?_,
    hu2_c, hv2_c, hu1_zero, hv1_zero, fun x hx => ⟨by simp [u1, hx], by simp [v1, hx]⟩,
    fun x _ => ⟨?_, ?_⟩⟩
  · simpa only [abs_of_nonneg (mem_Ici.mp hx)] using hu1_d_all.1 x
  · simpa only [abs_of_nonneg (mem_Ici.mp hx)] using hv1_d_all.1 x
  · unfold u2; field_simp [hν0.ne']; ring
  · unfold v2; ring

/-- Helper: `PolyGrowth` transfers across pointwise equality on `[0, ∞)`. -/
lemma polyGrowth_eqOn {f g : ℝ → ℝ} (hf : PolyGrowth f) (heq : ∀ x ≥ 0, f x = g x) :
    PolyGrowth g := by
  obtain ⟨C, k, h⟩ := hf; exact ⟨C, k, fun x hx => by rw [← heq x hx]; exact h x hx⟩

/-- Helper: `xNorm a (fun x => C * g x) ≤ |C| * xNorm a g` and `xNorm a (g1 + g2) ≤ xNorm a g1 + xNorm a g2`. -/
lemma xNorm_mono_pointwise {a : ℝ} {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0))
    (hle : ∀ x > 0, |f x| ≤ g x) :
    xNorm a f ≤ xNorm a g := by
  unfold xNorm
  apply Real.sqrt_le_sqrt
  have hfi : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) :=
    hg.mono' ((hf.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 := hle x hx
        have h2 : f x ^ 2 ≤ g x ^ 2 := by rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        exact mul_le_mul_of_nonneg_right h2 (gw_pos a x).le))
  exact setIntegral_mono_on hfi hg measurableSet_Ioi fun x hx => by
    have h1 := hle x hx
    have h2 : f x ^ 2 ≤ g x ^ 2 := by rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (gw_pos a x).le

/-- Helper: `x2Norm a (u1 + u2) (v1 + v2) ≤ x2Norm a u1 v1 + x2Norm a u2 v2` via `Lp`. -/
lemma x2Norm_add_le {a : ℝ} {u1 u2 v1 v2 : ℝ → ℝ}
    (hu1 : Measurable u1) (hu2 : Measurable u2) (hv1 : Measurable v1) (hv2 : Measurable v2)
    (hi1 : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0))
    (hi2 : IntegrableOn (fun x => (u2 x ^ 2 + v2 x ^ 2) * gw a x) (Ioi 0)) :
    x2Norm a (fun x => u1 x + u2 x) (fun x => v1 x + v2 x) ≤
      x2Norm a u1 v1 + x2Norm a u2 v2 := by
  have hi_u1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0) :=
    hi1.mono' (((hu1.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le))
  have hi_v1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0) :=
    hi1.mono' (((hv1.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le))
  have hi_u2 : IntegrableOn (fun x => u2 x ^ 2 * gw a x) (Ioi 0) :=
    hi2.mono' (((hu2.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le))
  have hi_v2 : IntegrableOn (fun x => v2 x ^ 2 * gw a x) (Ioi 0) :=
    hi2.mono' (((hv2.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le))
  have hiu : IntegrableOn (fun x => |u1 x * u2 x| * gw a x) (Ioi 0) := by
    refine (hi_u1.add hi_u2).mono' (((continuous_abs.measurable.comp (hu1.mul hu2)).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gw_pos a x).le)]
        have h1 : |u1 x * u2 x| ≤ u1 x ^ 2 + u2 x ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|u1 x| - |u2 x|), sq_abs (u1 x), sq_abs (u2 x)]
        change |u1 x * u2 x| * gw a x ≤ u1 x ^ 2 * gw a x + u2 x ^ 2 * gw a x
        exact (mul_le_mul_of_nonneg_right h1 (gw_pos a x).le).trans_eq (by ring)))
  have hiv : IntegrableOn (fun x => |v1 x * v2 x| * gw a x) (Ioi 0) := by
    refine (hi_v1.add hi_v2).mono' (((continuous_abs.measurable.comp (hv1.mul hv2)).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gw_pos a x).le)]
        have h1 : |v1 x * v2 x| ≤ v1 x ^ 2 + v2 x ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|v1 x| - |v2 x|), sq_abs (v1 x), sq_abs (v2 x)]
        change |v1 x * v2 x| * gw a x ≤ v1 x ^ 2 * gw a x + v2 x ^ 2 * gw a x
        exact (mul_le_mul_of_nonneg_right h1 (gw_pos a x).le).trans_eq (by ring)))
  have hcross : IntegrableOn (fun x => (u1 x * u2 x + v1 x * v2 x) * gw a x) (Ioi 0) :=
    (hiu.add hiv).mono' ((((hu1.mul hu2).add (hv1.mul hv2)).mul (continuous_gw a).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
        change |u1 x * u2 x + v1 x * v2 x| * gw a x ≤ |u1 x * u2 x| * gw a x + |v1 x * v2 x| * gw a x
        exact (mul_le_mul_of_nonneg_right (abs_add_le (u1 x * u2 x) (v1 x * v2 x)) (gw_pos a x).le).trans_eq (by ring)))
  have hcs := pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) hi1 hi2 hcross
  unfold x2Norm
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have heq : ∫ x in Ioi (0 : ℝ), ((u1 x + u2 x) ^ 2 + (v1 x + v2 x) ^ 2) * gw a x =
      (∫ x in Ioi (0 : ℝ), (u1 x ^ 2 + v1 x ^ 2) * gw a x) +
      2 * (∫ x in Ioi (0 : ℝ), (u1 x * u2 x + v1 x * v2 x) * gw a x) +
      (∫ x in Ioi (0 : ℝ), (u2 x ^ 2 + v2 x ^ 2) * gw a x) := by
    have hfun : (fun x => ((u1 x + u2 x) ^ 2 + (v1 x + v2 x) ^ 2) * gw a x) =
        fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x + 2 * ((u1 x * u2 x + v1 x * v2 x) * gw a x) +
          (u2 x ^ 2 + v2 x ^ 2) * gw a x := by funext x; ring
    have h1 : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x +
        2 * ((u1 x * u2 x + v1 x * v2 x) * gw a x)) (Ioi 0) := hi1.add (hcross.const_mul 2)
    rw [hfun, integral_add h1 hi2, integral_add hi1 (hcross.const_mul 2), integral_const_mul]
  rw [heq, add_sq, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
  linarith

/-- Helper: `x2Norm a (c * u) (c * v) = |c| * x2Norm a u v`. -/
lemma x2Norm_const_mul (a c : ℝ) (u v : ℝ → ℝ) :
    x2Norm a (fun x => c * u x) (fun x => c * v x) = |c| * x2Norm a u v := by
  unfold x2Norm
  have heq : (fun x => ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
      fun x => c ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x) := by funext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 800000 in
/-- **Fast weighted energy bound** (proof of `uc8:fast`, paper lines 27632–27646):
for `lam ≥ (1/2) Ω₁ P²` and a classical `C²` solution `Y = (u, v)` of `(lam - 𝓛) Y = g` with
polynomial growth and `u'(0) = v'(0) = 0`:
1. `ν ‖Y'‖² ≤ ‖g‖ ‖Y‖ + C₁ P² ‖Y‖²`
2. `(lam / 4) ‖x Y‖² + ν ‖x Y'‖² ≤ ‖x g‖ ‖x Y‖ + (1 + C₂ P²) ‖Y‖²`. -/
lemma fast_weighted_energy {ν a P μ lam Ω₁ cf : ℝ}
    {E f u u1 u2 v v1 v2 gu gv : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ a / 4) (hΩ₁ : 0 < Ω₁) (_hcf : 0 < cf)
    (hlam_lo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam)
    (ha_P2 : 8 * a ≤ Ω₁ * P ^ 2) (hexp_P : Real.exp (-(cf * P)) ≤ Ω₁ * P ^ 2 / 32)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hE_hot : ∀ x ≥ 2, E x ≤ 6 * P ^ 2 / x ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hEf_hot : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (hu10 : u1 0 = 0) (hv10 : v1 0 = 0)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x +
      E x * (u x + f x * v x) = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) -
      ν⁻¹ * E x * (u x + f x * v x) = gv x) :
    (ν * x2Norm a u1 v1 ^ 2 ≤ x2Norm a gu gv * x2Norm a u v + 40 * P ^ 2 * x2Norm a u v ^ 2) ∧
    ((lam / 4) * x2Norm a (fun x => x * u x) (fun x => x * v x) ^ 2 +
        ν * x2Norm a (fun x => x * u1 x) (fun x => x * v1 x) ^ 2 ≤
      x2Norm a (fun x => x * gu x) (fun x => x * gv x) *
        x2Norm a (fun x => x * u x) (fun x => x * v x) +
      (1 + 200 * P ^ 2) * x2Norm a u v ^ 2) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP0 : 0 < P := by linarith only [hP1e8]
  set Qu : ℝ → ℝ := fun x => E x * (u x + f x * v x)
  set Qv : ℝ → ℝ := fun x => -(ν⁻¹ * E x * (u x + f x * v x))
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have pE : PolyGrowth E := ⟨6 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
  have pEf : PolyGrowth (fun x => E x * f x) := ⟨10 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (mul_pos (hEf_pos x hx).2 (hEf_pos x hx).1)]; exact hEf_global x hx⟩
  have hcQu : ContinuousOn Qu (Ici 0) := hEc.mul (hcu.add (hfc.mul hcv))
  have hcQv : ContinuousOn Qv (Ici 0) := ((continuousOn_const.mul hEc).mul (hcu.add (hfc.mul hcv))).neg
  have pQu : PolyGrowth Qu := polyGrowth_eqOn ((pE.mul pu).add (pEf.mul pv)) fun x _ => by unfold Qu; ring
  have pQv : PolyGrowth Qv :=
    polyGrowth_eqOn (((pE.mul pu).add (pEf.mul pv)).const_mul (-ν⁻¹)) fun x _ => by unfold Qv; ring
  have hiuu : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((pu.pow 2).add (pv.pow 2)).integrableOn ha0 ((hcu.pow 2).add (hcv.pow 2))
  have hiuxx : IntegrableOn (fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul ((pu.pow 2).add (pv.pow 2))).integrableOn ha0
      ((continuousOn_id.pow 2).mul ((hcu.pow 2).add (hcv.pow 2)))
  have hiQ1 : IntegrableOn (fun x => (Qu x * u x + Qv x * v x) * gw a x) (Ioi 0) :=
    ((pQu.mul pu).add (pQv.mul pv)).integrableOn ha0 ((hcQu.mul hcu).add (hcQv.mul hcv))
  have hiQ2 : IntegrableOn (fun x => x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul ((pQu.mul pu).add (pQv.mul pv))).integrableOn ha0
      ((continuousOn_id.pow 2).mul ((hcQu.mul hcu).add (hcQv.mul hcv)))
  have hQ_pt : ∀ x ≥ 0, -(40 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ Qu x * u x + Qv x * v x := fun x hx => by
    have hE0 := (hEf_pos x hx).2
    have hEg := hE_global x hx
    have hEfg := hEf_global x hx
    have h1 : Qu x * u x + Qv x * v x =
        E x * u x ^ 2 + (E x * f x - ν⁻¹ * E x) * (u x * v x) - ν⁻¹ * (E x * f x) * v x ^ 2 := by
      unfold Qu Qv; ring
    rw [h1]
    have h2 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    have h3 : |E x * f x - ν⁻¹ * E x| ≤ 19 * P ^ 2 := by
      calc |E x * f x - ν⁻¹ * E x| ≤ |E x * f x| + |ν⁻¹ * E x| := abs_sub _ _
        _ = E x * f x + ν⁻¹ * E x := by
            rw [abs_of_pos (mul_pos hE0 (hEf_pos x hx).1), abs_of_pos (mul_pos (inv_pos.mpr hν0) hE0)]
        _ ≤ 10 * P ^ 2 + (3 / 2) * (6 * P ^ 2) :=
            add_le_add hEfg (mul_le_mul hνi hEg hE0.le (by norm_num))
        _ = 19 * P ^ 2 := by ring
    have h4 : -((19 * P ^ 2) * ((u x ^ 2 + v x ^ 2) / 2)) ≤ (E x * f x - ν⁻¹ * E x) * (u x * v x) := by
      have := (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)))).1
      linarith only [this]
    have h5 : ν⁻¹ * (E x * f x) * v x ^ 2 ≤ 15 * P ^ 2 * v x ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul hνi hEfg (mul_pos hE0 (hEf_pos x hx).1).le (by norm_num)).trans_eq (by ring))
        (sq_nonneg _)
    nlinarith only [h4, h5, mul_nonneg hE0.le (sq_nonneg (u x)), sq_nonneg (u x), sq_nonneg (v x), sq_nonneg P]
  have hQ2_pt : ∀ x ≥ 0, -((Ω₁ * P ^ 2 / 8) * (x ^ 2 * (u x ^ 2 + v x ^ 2)) +
      200 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ x ^ 2 * (Qu x * u x + Qv x * v x) := fun x hx => by
    by_cases hx2 : x ≤ 2
    · have h1 := mul_le_mul_of_nonneg_left (hQ_pt x hx) (sq_nonneg x)
      have hx4 : x ^ 2 ≤ 4 := by nlinarith only [hx, hx2]
      have h2 : x ^ 2 * (40 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ 200 * P ^ 2 * (u x ^ 2 + v x ^ 2) := by
        have hpos : 0 ≤ 40 * P ^ 2 * (u x ^ 2 + v x ^ 2) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hx4 hpos, hpos]
      have hnn : 0 ≤ (Ω₁ * P ^ 2 / 8) * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by positivity
      linarith only [h1, h2, hnn]
    · push Not at hx2
      have hE0 := (hEf_pos x hx).2
      have hEh := hE_hot x hx2.le
      have hEfh := hEf_hot x hx2.le
      have hx2E : x ^ 2 * E x ≤ 6 * P ^ 2 := by
        have hx2pos : 0 < x ^ 2 := by nlinarith only [hx2]
        have := (le_div_iff₀ hx2pos).mp hEh; linarith only [this]
      have hEf_exp : E x * f x ≤ Ω₁ * P ^ 2 / 32 := by
        have hinv : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx2])
        exact hEfh.trans ((mul_le_of_le_one_right (Real.exp_pos _).le hinv).trans hexp_P)
      have h1 : x ^ 2 * (Qu x * u x + Qv x * v x) =
          x ^ 2 * E x * u x ^ 2 + x ^ 2 * (E x * f x) * (u x * v x) -
            ν⁻¹ * (x ^ 2 * E x) * (u x * v x) - ν⁻¹ * (x ^ 2 * (E x * f x)) * v x ^ 2 := by
        unfold Qu Qv; ring
      rw [h1]
      have h2 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
      have h3 : -(Ω₁ * P ^ 2 / 32 * (x ^ 2 * (u x ^ 2 + v x ^ 2))) ≤ x ^ 2 * (E x * f x) * (u x * v x) := by
        have habs : |x ^ 2 * (E x * f x) * (u x * v x)| ≤ Ω₁ * P ^ 2 / 32 * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg x) (mul_pos hE0 (hEf_pos x hx).1).le)]
          have h3a : x ^ 2 * (E x * f x) * |u x * v x| ≤
              x ^ 2 * (Ω₁ * P ^ 2 / 32) * ((u x ^ 2 + v x ^ 2) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEf_exp (sq_nonneg x)) h2 (abs_nonneg _) (by positivity)
          nlinarith only [h3a, show 0 ≤ Ω₁ * P ^ 2 * (x ^ 2 * (u x ^ 2 + v x ^ 2)) by positivity]
        linarith only [(abs_le.mp habs).1]
      have h4 : -(9 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ -(ν⁻¹ * (x ^ 2 * E x) * (u x * v x)) := by
        have habs : |ν⁻¹ * (x ^ 2 * E x) * (u x * v x)| ≤ 9 * P ^ 2 * (u x ^ 2 + v x ^ 2) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (mul_nonneg (sq_nonneg x) hE0.le))]
          have h4a : ν⁻¹ * (x ^ 2 * E x) ≤ 9 * P ^ 2 :=
            (mul_le_mul hνi hx2E (mul_nonneg (sq_nonneg x) hE0.le) (by norm_num)).trans_eq (by ring)
          have h4b : ν⁻¹ * (x ^ 2 * E x) * |u x * v x| ≤ (9 * P ^ 2) * ((u x ^ 2 + v x ^ 2) / 2) :=
            mul_le_mul h4a h2 (abs_nonneg _) (by positivity)
          nlinarith only [h4b, sq_nonneg P, sq_nonneg (u x), sq_nonneg (v x)]
        linarith only [(abs_le.mp habs).2]
      have h5 : ν⁻¹ * (x ^ 2 * (E x * f x)) * v x ^ 2 ≤ (3 / 2) * (Ω₁ * P ^ 2 / 32) * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by
        have h5a : ν⁻¹ * (x ^ 2 * (E x * f x)) ≤ (3 / 2) * (x ^ 2 * (Ω₁ * P ^ 2 / 32)) :=
          mul_le_mul hνi (mul_le_mul_of_nonneg_left hEf_exp (sq_nonneg x))
            (mul_nonneg (sq_nonneg x) (mul_pos hE0 (hEf_pos x hx).1).le) (by norm_num)
        have h5b := mul_le_mul h5a (le_add_of_nonneg_left (sq_nonneg (u x))) (sq_nonneg (v x)) (by positivity)
        have e : (3 / 2) * (x ^ 2 * (Ω₁ * P ^ 2 / 32)) * (u x ^ 2 + v x ^ 2) =
            (3 / 2) * (Ω₁ * P ^ 2 / 32) * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by ring
        linarith only [h5b, e]
      have hnn1 : 0 ≤ x ^ 2 * E x * u x ^ 2 := by positivity
      have hnn2 : 0 ≤ Ω₁ * P ^ 2 * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by positivity
      have hnn3 : 0 ≤ P ^ 2 * (u x ^ 2 + v x ^ 2) := by positivity
      linarith only [h3, h4, h5, hnn1, hnn2, hnn3]
  have hmargin1 : (1 - ν) * (a / 2) + μ + 0 ≤ 3 / 4 * lam := by
    have h1 : (1 - ν) * (a / 2) ≤ (1 / 6) * a := by nlinarith only [hν23, ha5]
    nlinarith only [h1, ha5, hμ1, hlam_lo, ha_P2]
  have hmargin2 : 3 / 2 * (1 - ν) * a + μ + Ω₁ * P ^ 2 / 8 ≤ 3 / 4 * lam := by
    have h1 : 3 / 2 * (1 - ν) * a ≤ (1 / 2) * a := by nlinarith only [hν23, ha5]
    nlinarith only [h1, ha5, hμ1, hlam_lo, ha_P2]
  have hreact1 : -(0 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
      40 * P ^ 2 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x)) ≤
      ∫ x in Ioi 0, (Qu x * u x + Qv x * v x) * gw a x := by
    rw [zero_mul, zero_add, ← integral_const_mul, ← integral_neg]
    exact setIntegral_mono_on (hiuu.const_mul _).neg hiQ1 measurableSet_Ioi fun x hx => by
      have := mul_le_mul_of_nonneg_right (hQ_pt x hx.le) (gw_pos a x).le
      linarith only [this]
  have hreact2 : -((Ω₁ * P ^ 2 / 8) * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
      200 * P ^ 2 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x)) ≤
      ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiuxx.const_mul _) (hiuu.const_mul _),
      ← integral_neg]
    exact setIntegral_mono_on ((hiuxx.const_mul _).add (hiuu.const_mul _)).neg hiQ2 measurableSet_Ioi fun x hx => by
      have := mul_le_mul_of_nonneg_right (hQ2_pt x hx.le) (gw_pos a x).le
      linarith only [this]
  have he1 := energy_estimate_one (Qu := Qu) (Qv := Qv) (gu := gu) (gv := gv)
    ha0 hν1.le hμ0.le hmargin1 hu1 hu2 hv1 hv2 hcu2 hcv2 hcQu hcQv pu pu1 pu2 pv pv1 pv2 pQu pQv
    hu10 hv10 hequ (fun x hx => by unfold Qv; have := heqv x hx; linarith only [this]) hreact1
  have he2 := energy_estimate_sq (Qu := Qu) (Qv := Qv) (gu := gu) (gv := gv)
    ha0 hν0.le hν1.le hμ0.le hmargin2 hu1 hu2 hv1 hv2 hcu2 hcv2 hcQu hcQv pu pu1 pu2 pv pv1 pv2 pQu pQv
    hequ (fun x hx => by unfold Qv; have := heqv x hx; linarith only [this]) hreact2
  have hiu1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0) := (pu1.pow 2).integrableOn ha0 (hcu1.pow 2)
  have hiv1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0) := (pv1.pow 2).integrableOn ha0 (hcv1.pow 2)
  have hixu1 : IntegrableOn (fun x => x ^ 2 * u1 x ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul (pu1.pow 2)).integrableOn ha0 ((continuousOn_id.pow 2).mul (hcu1.pow 2))
  have hixv1 : IntegrableOn (fun x => x ^ 2 * v1 x ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul (pv1.pow 2)).integrableOn ha0 ((continuousOn_id.pow 2).mul (hcv1.pow 2))
  have hn_u : x2Norm a u v ^ 2 = ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x :=
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
  have hn_u1 : x2Norm a u1 v1 ^ 2 =
      (∫ x in Ioi 0, u1 x ^ 2 * gw a x) + (∫ x in Ioi 0, v1 x ^ 2 * gw a x) := by
    rw [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
      ← integral_add hiu1 hiv1]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hn_xu : x2Norm a (fun x => x * u x) (fun x => x * v x) ^ 2 =
      ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x := by
    rw [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hn_xu1 : x2Norm a (fun x => x * u1 x) (fun x => x * v1 x) ^ 2 =
      (∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + (∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) := by
    rw [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
      ← integral_add hixu1 hixv1]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hxg : x2Norm a (fun x => x * gu x) (fun x => x * gv x) =
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    unfold x2Norm; congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hxu_eq : x2Norm a (fun x => x * u x) (fun x => x * v x) =
      √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) := by
    unfold x2Norm; congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hv1_nn : 0 ≤ ∫ x in Ioi 0, v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hxv1_nn : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hnn_u : 0 ≤ ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  constructor
  · rw [hn_u1, hn_u]; unfold x2Norm at he1 ⊢
    nlinarith only [he1, hν1, hv1_nn, hlam_pos, hnn_u]
  · rw [hn_xu, hn_xu1, hn_u, hxg, hxu_eq]
    nlinarith only [he2, hν1, hxv1_nn]

/-- **Unconditional cold-side exponential bound** on `[0, cutPoint (-M) P]` for any `M ≥ 7`,
proved directly from `ColdDepthFacts.cold_facts canonColdFamily` (zero `Need.*`). -/
lemma cold_E_f_bound_M {ν M : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM : 7 ≤ M) :
    ∃ βcold : ℝ, 2 ≤ βcold ∧ ∀ β ≥ βcold,
      let P := refP ν β
      1 / 2 ≤ cutPoint (-M) P ∧ cutPoint (-M) P < 1 ∧
      ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P),
        profEvalE ν β x ≤ 2 * Real.exp (14 - innerC0) * P ^ (2 - M) ∧
        profF ν β x ≤ 2 * P := by
  obtain ⟨βc, hc⟩ := cold_facts canonColdFamily hM
  refine ⟨max βc 2, le_max_right _ _, fun β hβ => ?_⟩
  have hcf := hc β (le_trans (le_max_left _ _) hβ) ν ⟨hν1, hν2.le⟩
  set a := refA ν β
  set P := refP ν β
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hcf.ha
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hcf.hPb
  have hζ_eq : coldZeta M (famA canonK canonK' ν β) = cutPoint (-M) P := by
    unfold coldZeta cutPoint; change 1 - (M * Real.log P + innerC0) / P = 1 + (-M * Real.log P - innerC0) / P
    ring
  refine ⟨hζ_eq ▸ hcf.hζ0, hζ_eq ▸ hcf.hζ1, fun x hx => ?_⟩
  have hx_abs : |x| = x := abs_of_nonneg hx.1
  have hxζ : |x| ≤ coldZeta M (famA canonK canonK' ν β) := by rw [hx_abs, hζ_eq]; exact hx.2
  have hx1 : |x| ≤ 1 := hxζ.trans hcf.hζ1.le
  have hshape := (hcf.hshape x hx1).1
  have hanti : depth (famA canonK canonK' ν β) 1 (coldZeta M (famA canonK canonK' ν β)) ≤
      depth (famA canonK canonK' ν β) 1 x :=
    depth_one_anti ha0.le hx.1 (hζ_eq ▸ hx.2)
  have hedge := hcf.hedge.1
  have hw_le : profW ν β x ≤ refWmax canonK canonK' ν β - (M * Real.log P + innerC0 - 14) := by
    have h1 : refW canonK canonK' ν β x = profW ν β x := rfl
    rw [hx_abs, h1] at hshape
    change M * Real.log P + innerC0 - 1 ≤ depth (famA canonK canonK' ν β) 1 (coldZeta M (famA canonK canonK' ν β)) at hedge
    linarith only [hshape, hanti, hedge]
  have hE_le : profEvalE ν β x ≤ 2 * Real.exp (14 - innerC0) * P ^ (2 - M) := by
    unfold profEvalE
    calc Real.exp (profW ν β x)
        ≤ Real.exp (refWmax canonK canonK' ν β - (M * Real.log P + innerC0 - 14)) := Real.exp_le_exp.mpr hw_le
      _ = Real.exp (refWmax canonK canonK' ν β) * Real.exp (14 - innerC0) * Real.exp (-(M * Real.log P)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (2 * P ^ 2) * Real.exp (14 - innerC0) * Real.exp (-(M * Real.log P)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcf.hEmax (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 2 * Real.exp (14 - innerC0) * (P ^ 2 * P ^ (-M)) := by
          have : Real.exp (-(M * Real.log P)) = P ^ (-M) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
          rw [this]; ring
      _ = 2 * Real.exp (14 - innerC0) * P ^ (2 - M) := by
          rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0, show (2 : ℝ) + -M = 2 - M by ring]
  have hf_le : profF ν β x ≤ 2 * P := by
    have h1 : refF canonK canonK' ν β x = profF ν β x := rfl
    have h2 := (hcf.hf x hxζ).2
    rw [h1] at h2
    have hβP : β ≤ P := hcf.hPβ
    linarith only [h2, hβP]
  exact ⟨hE_le, hf_le⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional hot-tail `√E * f` decay** on `[2, ∞)`, proved directly from
`AssemblyFacts.rel_facts canonColdFamily` (zero `Need.*`). -/
lemma hot_f_sqrtE_bound {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ βhot : ℝ, 2 ≤ βhot ∧ ∀ β ≥ βhot,
      let P := refP ν β
      ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ 12 * P * Real.exp (-(P / 25)) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  refine ⟨max (max βZ βR) 2, le_max_right _ _, fun β hβ => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ2 : 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν ⟨hν1, hν2.le⟩
  obtain ⟨F, -⟩ := hR β hβR ν ⟨hν1, hν2.le⟩ _ hy hy0
  set y := mZero canonK canonK' β ν with hydef
  set a := refA ν β
  set P := refP ν β
  have ha_eq : a = y.2.2.2.1 := rfl
  have hP_eq : P = Pstar y.2.2.2.1 := rfl
  have ha50 : 50000 ≤ y.2.2.2.1 := F.ha
  have hP0 : 0 < P := hP_eq ▸ F.Pb_pos
  have hR2 : aR β y < 2 := F.hR2
  dsimp only
  intro x hx2
  have hx0 : 0 ≤ x := by linarith only [hx2]
  have hxR : aR β y ≤ x := by linarith only [hR2, hx2]
  have hE : profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2 := by
    unfold profEvalE profW; rw [abs_of_nonneg hx0, hP_eq]; exact (F.hotE x hxR).2
  have hsqrtE : √(profEvalE ν β x) ≤ 3 * P / x := by
    have h9 : 6 * P ^ 2 / x ^ 2 ≤ (3 * P / x) ^ 2 := by
      rw [div_pow, mul_pow]
      exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg P]) (sq_nonneg x)
    exact (Real.sqrt_le_sqrt (hE.trans h9)).trans_eq (Real.sqrt_sq (by positivity))
  have hf : profF ν β x ≤ 6 * Real.exp (-(P / 25)) * (x / 2) := by
    have h1 := F.hotf2 x hx2
    have hf_eq : profF ν β x = asmF canonK canonK' β ν y x := by
      unfold profF; rw [abs_of_nonneg hx0, ← hydef]
    rw [hf_eq]
    have hA6 : hotA β y.1 y.2.1 ≤ 6 := by
      have hβ3 : 1 ≤ β ^ 3 := one_le_pow₀ (by linarith only [hβ2])
      exact F.hA.2.trans (div_le_self (by norm_num) hβ3)
    have hμ4 : 4 * mMu canonK ν y.2.2.2.1 y.2.2.1 ≤ y.2.2.2.1 := F.hμ.2
    have hexp_le : (x / 2) ^ (mMu canonK ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ x / 2 := by
      have hrat : mMu canonK ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 := by
        rw [div_le_one (by linarith only [ha50])]; linarith only [hμ4, ha50]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2]) hrat).trans_eq (Real.rpow_one _)
    rw [hP_eq]
    calc asmF canonK canonK' β ν y x
        ≤ hotA β y.1 y.2.1 * Real.exp (-(Pstar y.2.2.2.1 / 25)) *
            (x / 2) ^ (mMu canonK ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) := h1
      _ ≤ 6 * Real.exp (-(Pstar y.2.2.2.1 / 25)) * (x / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA6 (Real.exp_pos _).le) hexp_le
            (Real.rpow_nonneg (by linarith only [hx2]) _) (by positivity)
  have hf_nn : 0 ≤ profF ν β x := by unfold profF; rw [abs_of_nonneg hx0, ← hydef]; exact (F.fpos x hx0).le
  change √(profEvalE ν β x) * profF ν β x ≤ 12 * P * Real.exp (-(P / 25))
  calc √(profEvalE ν β x) * profF ν β x
      ≤ (3 * P / x) * (6 * Real.exp (-(P / 25)) * (x / 2)) :=
        mul_le_mul hsqrtE hf hf_nn (by positivity)
    _ = 9 * P * Real.exp (-(P / 25)) := by field_simp [show x ≠ 0 by linarith only [hx2]]; ring
    _ ≤ 12 * P * Real.exp (-(P / 25)) := by
        have : 0 ≤ P * Real.exp (-(P / 25)) := by positivity
        linarith only [this]

/-- Identification `stripSet P M = Icc (cutPoint (-M) P) (cutPoint M P)` whenever `0 ≤ cutPoint (-M) P`. -/
lemma stripSet_eq_Icc {P M : ℝ} (hP0 : 0 < P) (hxMm0 : 0 ≤ cutPoint (-M) P) :
    stripSet P M = Icc (cutPoint (-M) P) (cutPoint M P) := by
  ext x; simp only [stripSet, Set.mem_ofPred_eq, mem_Icc, etaCoord, abs_le]
  constructor
  · rintro ⟨_, h1, h2⟩
    constructor
    · unfold cutPoint; rw [neg_mul]
      have h' : (-(M * Real.log P) - innerC0) / P ≤ x - 1 :=
        (div_le_iff₀ hP0).mpr (by linarith only [h1, show (x - 1) * P = P * (x - 1) by ring])
      linarith only [h']
    · unfold cutPoint
      have h' : x - 1 ≤ (M * Real.log P - innerC0) / P :=
        (le_div_iff₀ hP0).mpr (by linarith only [h2, show (x - 1) * P = P * (x - 1) by ring])
      linarith only [h']
  · rintro ⟨h1, h2⟩
    refine ⟨le_trans hxMm0 h1, ?_, ?_⟩
    · unfold cutPoint at h1; rw [neg_mul] at h1
      have h' : -(M * Real.log P) - innerC0 ≤ (x - 1) * P :=
        (div_le_iff₀ hP0).mp (by linarith only [h1])
      linarith only [h', show (x - 1) * P = P * (x - 1) by ring]
    · unfold cutPoint at h2
      have h' : (x - 1) * P ≤ M * Real.log P - innerC0 :=
        (le_div_iff₀ hP0).mp (by linarith only [h2])
      linarith only [h', show (x - 1) * P = P * (x - 1) by ring]

set_option maxHeartbeats 800000 in
/-- **Frame weighted energy / `(uc8:Dbound)`** (Lemma `uc8:energy`, paper lines 27138–27141):
for `lam ≥ (9/10) a` and a classical `C²` solution `Y = (u, v)` of `(lam - 𝓛) Y = g` with
polynomial growth:
`‖x Y‖ + ‖D Y‖ ≤ 20 * √a * (‖(1 + x) g‖ + ‖Y‖ + P * ‖Y‖_{Y₀})`. -/
lemma frame_D_bound {ν a P μ lam M Cf cf ηh : ℝ}
    {E f u u1 u2 v v1 v2 gu gv : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hM10 : 10 ≤ M)
    (hCf : 0 < Cf) (hcf : 0 < cf)
    (hlam_lo : (9 / 10) * a ≤ lam)
    (hlogP10 : 10 ≤ Real.log P)
    (hηh_logP : |ηh| ≤ Real.log P)
    (hM_cf : 20 / cf + 2 ≤ M)
    (hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hexp_dom : Real.exp (-(cf * P)) ≤ P ^ (-12 : ℝ))
    (hxM_lo : 1 / 2 ≤ cutPoint (-M) P) (hxMp_2 : cutPoint M P ≤ 2)
    (hcold_small : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P), E x * (1 + f x) ≤ 1 / 4)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hE_hot : ∀ x ≥ 2, E x ≤ 6 * P ^ 2 / x ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH3b : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x +
      E x * (u x + f x * v x) = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) -
      ν⁻¹ * E x * (u x + f x * v x) = gv x) :
    x2Norm a (fun x => x * u x) (fun x => x * v x) +
        x2Norm a (dilOp u) (dilOp v) ≤
      40 * √a * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
          x2Norm a u v + P * y0FnNorm a P M E u v) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  set xMm := cutPoint (-M) P
  set xMp := cutPoint M P
  set Y0 := y0FnNorm a P M E u v
  have hY0_nn : 0 ≤ Y0 := y0FnNorm_nonneg ha0 P M E u v
  set Qu : ℝ → ℝ := fun x => E x * (u x + f x * v x)
  set Qv : ℝ → ℝ := fun x => -(ν⁻¹ * E x * (u x + f x * v x))
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have pE : PolyGrowth E := ⟨6 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
  have pEf : PolyGrowth (fun x => E x * f x) := ⟨10 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (mul_pos (hEf_pos x hx).2 (hEf_pos x hx).1)]; exact hEf_global x hx⟩
  have hcQu : ContinuousOn Qu (Ici 0) := hEc.mul (hcu.add (hfc.mul hcv))
  have hcQv : ContinuousOn Qv (Ici 0) := ((continuousOn_const.mul hEc).mul (hcu.add (hfc.mul hcv))).neg
  have pQu : PolyGrowth Qu := polyGrowth_eqOn ((pE.mul pu).add (pEf.mul pv)) fun x _ => by unfold Qu; ring
  have pQv : PolyGrowth Qv :=
    polyGrowth_eqOn (((pE.mul pu).add (pEf.mul pv)).const_mul (-ν⁻¹)) fun x _ => by unfold Qv; ring
  -- `stripSet P M = Icc xMm xMp`
  have hstrip_eq : stripSet P M = Icc xMm xMp := stripSet_eq_Icc hP0 (by linarith only [hxM_lo])
  have hstrip_bdd : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M) := by
    rw [hstrip_eq]
    exact (isCompact_Icc.image_of_continuousOn
      ((hcu.abs.sup hcv.abs).mono fun x hx => by
        show (0 : ℝ) ≤ x; linarith only [hxM_lo, hx.1])).bddAbove
  have hstrip_le : ∀ x ∈ Icc xMm xMp, |u x| ≤ Y0 ∧ |v x| ≤ Y0 := fun x hx => by
    have hmx : max |u x| |v x| ≤ stripSupFn P M u v :=
      le_csSup hstrip_bdd ⟨x, hstrip_eq ▸ hx, rfl⟩
    have hnn : 0 ≤ a ^ (-(1 / 4 : ℝ)) * xNorm a (fun t => √(E t) * u t) :=
      mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.sqrt_nonneg _)
    have h1 : max |u x| |v x| ≤ Y0 := le_trans hmx (le_add_of_nonneg_right hnn)
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  -- `x^2 * E x ≤ 24 * P^2` everywhere on `[0, ∞)`
  have hx2E_all : ∀ x ≥ 0, x ^ 2 * E x ≤ 24 * P ^ 2 := fun x hx => by
    by_cases hx2 : x ≤ 2
    · have hx4 : x ^ 2 ≤ 4 := by nlinarith only [hx, hx2]
      calc x ^ 2 * E x ≤ 4 * (6 * P ^ 2) := mul_le_mul hx4 (hE_global x hx) (hEf_pos x hx).2.le (by norm_num)
        _ = 24 * P ^ 2 := by ring
    · push Not at hx2
      have h1 := (le_div_iff₀ (show 0 < x ^ 2 by nlinarith only [hx2])).mp (hE_hot x hx2.le)
      nlinarith only [h1, sq_nonneg P]
  -- Hot region `E x * f x ≤ 1 / 10` for `x ≥ xMp`
  have hhot_Ef : ∀ x ≥ xMp, E x * f x ≤ 1 / 10 := fun x hx => by
    have hx0 : 0 ≤ x := by
      have hle : xMm ≤ xMp := cutPoint_mono hP1 (by linarith only [hM10])
      linarith only [hxM_lo, hle, hx]
    by_cases hx2 : x ≤ 2
    · have hη_ge : M * Real.log P ≤ etaCoord P x := by
        unfold etaCoord
        have hx' : 1 + (M * Real.log P - innerC0) / P ≤ x := hx
        have h' : M * Real.log P - innerC0 ≤ (x - 1) * P :=
          (div_le_iff₀ hP0).mp (by linarith only [hx'])
        linarith only [h', show (x - 1) * P = P * (x - 1) by ring]
      have hηh_le : ηh ≤ etaCoord P x := by
        have h1 : 2 * Real.log P ≤ M * Real.log P :=
          mul_le_mul_of_nonneg_right (by linarith only [hM10]) hlogP0.le
        linarith only [le_abs_self ηh, hηh_logP, h1, hη_ge, hlogP0]
      have hf3 := hH3a x hx0 hηh_le hx2
      have hE6 := hE_global x hx0
      have hcf_exp : Real.exp (-(cf * (etaCoord P x - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-20 : ℝ) := by
        rw [Real.rpow_def_of_pos hP0, ← Real.exp_add, Real.exp_le_exp]
        have hcfM : 20 ≤ cf * M := by
          have := mul_le_mul_of_nonneg_left hM_cf hcf.le
          have e : cf * (20 / cf + 2) = 20 + 2 * cf := by field_simp [hcf.ne']
          linarith only [this, e, hcf]
        have h1 : 20 * Real.log P ≤ cf * etaCoord P x := by
          have h1a : 20 * Real.log P ≤ (cf * M) * Real.log P := mul_le_mul_of_nonneg_right hcfM hlogP0.le
          have h1b : cf * (M * Real.log P) ≤ cf * etaCoord P x := mul_le_mul_of_nonneg_left hη_ge hcf.le
          linarith only [h1a, h1b]
        have h2 : cf * ηh ≤ cf * |ηh| := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
        linarith only [h1, h2]
      calc E x * f x ≤ (6 * P ^ 2) * (Cf * Real.exp (-(cf * (etaCoord P x - ηh)))) :=
            mul_le_mul hE6 hf3 (hEf_pos x hx0).1.le (by positivity)
        _ ≤ (6 * P ^ 2) * (Cf * (Real.exp (cf * |ηh|) * P ^ (-20 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcf_exp hCf.le) (by positivity)
        _ = (6 * Cf * Real.exp (cf * |ηh|)) * P ^ (2 : ℝ) * P ^ (-20 : ℝ) := by
            rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; ring
        _ ≤ P ^ (1 / 4 : ℝ) * P ^ (2 : ℝ) * P ^ (-20 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCf_P14 (Real.rpow_nonneg hP0.le _))
              (Real.rpow_nonneg hP0.le _)
        _ = P ^ (-71 / 4 : ℝ) := by
            rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (1 / 4 : ℝ) + 2 + -20 = -71 / 4 by norm_num]
        _ ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ ≤ 1 / 10 := by rw [Real.rpow_neg_one, inv_le_comm₀ hP0 (by norm_num)]; linarith only [hP1e8]
    · push Not at hx2
      have h1 := hH3b x hx2.le
      have hinv : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx2])
      have hP12 : P ^ (-12 : ℝ) ≤ 1 / 10 := by
        have hle : P ^ (-12 : ℝ) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        rw [Real.rpow_neg_one] at hle
        have h10 : P⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hP0 (by norm_num)]; linarith only [hP1e8]
        linarith only [hle, h10]
      exact h1.trans ((mul_le_of_le_one_right (Real.exp_pos _).le hinv).trans (hexp_dom.trans hP12))
  -- Pointwise lower bound on `x^2 * (Qu x * u x + Qv x * v x)` for all `x > 0`
  have hQ_pt : ∀ x > 0,
      -(x ^ 2 * (u x ^ 2 + v x ^ 2) + 27 * P ^ 2 * (E x * u x ^ 2) +
        (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0)) ≤
      x ^ 2 * (Qu x * u x + Qv x * v x) := fun x hx => by
    have hE0 := (hEf_pos x hx.le).2
    have hf0 := (hEf_pos x hx.le).1
    have hquad : x ^ 2 * (Qu x * u x + Qv x * v x) =
        x ^ 2 * E x * u x ^ 2 + x ^ 2 * (E x * f x) * (u x * v x) -
          ν⁻¹ * (x ^ 2 * E x) * (u x * v x) - ν⁻¹ * (x ^ 2 * (E x * f x)) * v x ^ 2 := by
      unfold Qu Qv; ring
    have huv : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    by_cases hmem : x ∈ Icc xMm xMp
    · simp only [hmem, ↓reduceIte]
      obtain ⟨huY, hvY⟩ := hstrip_le x hmem
      have hx2 : x ^ 2 ≤ 4 := by
        have hx2' : x ≤ 2 := hmem.2.trans hxMp_2
        nlinarith only [hx, hx2']
      have hu2 : u x ^ 2 ≤ Y0 ^ 2 := by rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) huY 2
      have hv2 : v x ^ 2 ≤ Y0 ^ 2 := by rw [← sq_abs (v x)]; exact pow_le_pow_left₀ (abs_nonneg _) hvY 2
      have hEg := hE_global x hx.le
      have hEfg := hEf_global x hx.le
      have h3 : |E x * f x - ν⁻¹ * E x| ≤ 19 * P ^ 2 := by
        calc |E x * f x - ν⁻¹ * E x| ≤ |E x * f x| + |ν⁻¹ * E x| := abs_sub _ _
          _ = E x * f x + ν⁻¹ * E x := by rw [abs_of_pos (mul_pos hE0 hf0), abs_of_pos (mul_pos (inv_pos.mpr hν0) hE0)]
          _ ≤ 10 * P ^ 2 + (3 / 2) * (6 * P ^ 2) := add_le_add hEfg (mul_le_mul hνi hEg hE0.le (by norm_num))
          _ = 19 * P ^ 2 := by ring
      have h4 : -(19 * P ^ 2 * ((u x ^ 2 + v x ^ 2) / 2)) ≤ (E x * f x - ν⁻¹ * E x) * (u x * v x) :=
        (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul h3 huv (abs_nonneg _) (by positivity)))).1
      have h5 : ν⁻¹ * (E x * f x) * v x ^ 2 ≤ 15 * P ^ 2 * v x ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul hνi hEfg (mul_pos hE0 hf0).le (by norm_num)).trans_eq (by ring)) (sq_nonneg _)
      have h6 : -(40 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ Qu x * u x + Qv x * v x := by
        have : Qu x * u x + Qv x * v x =
            E x * u x ^ 2 + (E x * f x - ν⁻¹ * E x) * (u x * v x) - ν⁻¹ * (E x * f x) * v x ^ 2 := by
          unfold Qu Qv; ring
        rw [this]
        nlinarith only [h4, h5, mul_nonneg hE0.le (sq_nonneg (u x)), sq_nonneg (u x), sq_nonneg (v x), sq_nonneg P]
      have h7 : -(320 * P ^ 2 * Y0 ^ 2) ≤ x ^ 2 * (Qu x * u x + Qv x * v x) := by
        have h7a := mul_le_mul_of_nonneg_left h6 (sq_nonneg x)
        have h7b : x ^ 2 * (40 * P ^ 2 * (u x ^ 2 + v x ^ 2)) ≤ 320 * P ^ 2 * Y0 ^ 2 := by
          have hu2v2 : u x ^ 2 + v x ^ 2 ≤ 2 * Y0 ^ 2 := by linarith only [hu2, hv2]
          calc x ^ 2 * (40 * P ^ 2 * (u x ^ 2 + v x ^ 2))
              ≤ 4 * (40 * P ^ 2 * (2 * Y0 ^ 2)) :=
                mul_le_mul hx2 (mul_le_mul_of_nonneg_left hu2v2 (by positivity))
                  (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
            _ = 320 * P ^ 2 * Y0 ^ 2 := by ring
        linarith only [h7a, h7b]
      have hnn1 : 0 ≤ x ^ 2 * (u x ^ 2 + v x ^ 2) := by positivity
      have hnn2 : 0 ≤ 27 * P ^ 2 * (E x * u x ^ 2) := by positivity
      linarith only [h7, hnn1, hnn2]
    · simp only [hmem, ↓reduceIte, add_zero]
      by_cases hle : x ≤ xMm
      · have hc := hcold_small x ⟨hx.le, hle⟩
        have hE_le : E x ≤ 1 / 4 := by nlinarith only [hc, hE0, hf0]
        have hEf_le : E x * f x ≤ 1 / 4 := by nlinarith only [hc, hE0, hf0]
        have h3 : |E x * f x - ν⁻¹ * E x| ≤ 5 / 8 := by
          calc |E x * f x - ν⁻¹ * E x| ≤ |E x * f x| + |ν⁻¹ * E x| := abs_sub _ _
            _ = E x * f x + ν⁻¹ * E x := by rw [abs_of_pos (mul_pos hE0 hf0), abs_of_pos (mul_pos (inv_pos.mpr hν0) hE0)]
            _ ≤ 1 / 4 + (3 / 2) * (1 / 4) := add_le_add hEf_le (mul_le_mul hνi hE_le hE0.le (by norm_num))
            _ = 5 / 8 := by norm_num
        have h4 : -((5 / 8) * ((u x ^ 2 + v x ^ 2) / 2)) ≤ (E x * f x - ν⁻¹ * E x) * (u x * v x) :=
          (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul h3 huv (abs_nonneg _) (by positivity)))).1
        have h5 : ν⁻¹ * (E x * f x) * v x ^ 2 ≤ (3 / 8) * v x ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul hνi hEf_le (mul_pos hE0 hf0).le (by norm_num)).trans_eq (by norm_num)) (sq_nonneg _)
        have h6 : -(u x ^ 2 + v x ^ 2) ≤ Qu x * u x + Qv x * v x := by
          have : Qu x * u x + Qv x * v x =
              E x * u x ^ 2 + (E x * f x - ν⁻¹ * E x) * (u x * v x) - ν⁻¹ * (E x * f x) * v x ^ 2 := by
            unfold Qu Qv; ring
          rw [this]
          nlinarith only [h4, h5, mul_nonneg hE0.le (sq_nonneg (u x)), sq_nonneg (u x), sq_nonneg (v x)]
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg x)
        have hnn2 : 0 ≤ 27 * P ^ 2 * (E x * u x ^ 2) := by positivity
        linarith only [h7, hnn2]
      · push Not at hle
        have hge : xMp ≤ x := by
          by_contra hlt; push Not at hlt; exact hmem ⟨hle.le, hlt.le⟩
        have hEf := hhot_Ef x hge
        have hx2E := hx2E_all x hx.le
        rw [hquad]
        have h1 : -(1 / 20 * (x ^ 2 * (u x ^ 2 + v x ^ 2))) ≤ x ^ 2 * (E x * f x) * (u x * v x) := by
          have habs : |x ^ 2 * (E x * f x) * (u x * v x)| ≤ 1 / 20 * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg x) (mul_pos hE0 hf0).le)]
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left hEf (sq_nonneg x)) huv (abs_nonneg _) (by positivity)
            linarith only [ha]
          linarith only [(abs_le.mp habs).1]
        have h2 : ν⁻¹ * (x ^ 2 * (E x * f x)) * v x ^ 2 ≤ 3 / 20 * (x ^ 2 * (u x ^ 2 + v x ^ 2)) := by
          have ha : ν⁻¹ * (x ^ 2 * (E x * f x)) ≤ (3 / 2) * (x ^ 2 * (1 / 10)) :=
            mul_le_mul hνi (mul_le_mul_of_nonneg_left hEf (sq_nonneg x))
              (mul_nonneg (sq_nonneg x) (mul_pos hE0 hf0).le) (by norm_num)
          have hb := mul_le_mul ha (le_add_of_nonneg_left (sq_nonneg (u x))) (sq_nonneg (v x)) (by positivity)
          linarith only [hb]
        -- AM-GM on `-ν⁻¹ * x^2 * E x * u x * v x`:
        -- `|ν⁻¹ * x^2 * E x * u x * v x| ≤ (1/2) * x^2 * v x^2 + 27 * P^2 * (E x * u x^2)`
        have h3 : -(1 / 2 * (x ^ 2 * v x ^ 2) + 27 * P ^ 2 * (E x * u x ^ 2)) ≤
            -(ν⁻¹ * (x ^ 2 * E x) * (u x * v x)) := by
          have hsq : 0 ≤ (|x * v x| - 3 * √6 * P * (√(E x) * |u x|)) ^ 2 := sq_nonneg _
          have hs6 : (3 * √6 * P * (√(E x) * |u x|)) ^ 2 = 54 * P ^ 2 * (E x * u x ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt hE0.le, sq_abs]; ring
          have hxv2 : |x * v x| ^ 2 = x ^ 2 * v x ^ 2 := by rw [sq_abs]; ring
          have hamgm : 3 * √6 * P * (√(E x) * |u x|) * |x * v x| ≤
              1 / 2 * (x ^ 2 * v x ^ 2) + 27 * P ^ 2 * (E x * u x ^ 2) := by
            nlinarith only [hsq, hs6, hxv2]
          have hcoef : ν⁻¹ * (x * √(E x)) ≤ 3 * √6 * P := by
            have h1' : x * √(E x) ≤ 2 * √6 * P := by
              have hsq' : (x * √(E x)) ^ 2 ≤ (2 * √6 * P) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hE0.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
                linarith only [hx2E]
              have := Real.sqrt_le_sqrt hsq'
              rwa [Real.sqrt_sq (mul_nonneg hx.le (Real.sqrt_nonneg _)),
                Real.sqrt_sq (by positivity)] at this
            calc ν⁻¹ * (x * √(E x)) ≤ (3 / 2) * (2 * √6 * P) :=
                  mul_le_mul hνi h1' (mul_nonneg hx.le (Real.sqrt_nonneg _)) (by norm_num)
              _ = 3 * √6 * P := by ring
          have habs : |ν⁻¹ * (x ^ 2 * E x) * (u x * v x)| ≤
              3 * √6 * P * (√(E x) * |u x|) * |x * v x| := by
            have heq : |ν⁻¹ * (x ^ 2 * E x) * (u x * v x)| =
                (ν⁻¹ * (x * √(E x))) * (√(E x) * |u x|) * |x * v x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
                abs_of_nonneg (sq_nonneg x), abs_of_pos hE0, abs_of_pos hx]
              have hEsq : √(E x) * √(E x) = E x := Real.mul_self_sqrt hE0.le
              calc ν⁻¹ * (x ^ 2 * E x) * (|u x| * |v x|)
                  = ν⁻¹ * (x ^ 2 * (√(E x) * √(E x))) * (|u x| * |v x|) := by rw [hEsq]
                _ = ν⁻¹ * (x * √(E x)) * (√(E x) * |u x|) * (x * |v x|) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
              (abs_nonneg _)
          linarith only [(abs_le.mp (habs.trans hamgm)).2]
        have hnn1 : 0 ≤ x ^ 2 * E x * u x ^ 2 := by positivity
        have hnn2 : 0 ≤ x ^ 2 * u x ^ 2 := by positivity
        have hnn3 : 0 ≤ x ^ 2 * v x ^ 2 := by positivity
        linarith only [h1, h2, h3, hnn1, hnn2, hnn3]
  -- Integrate the lower bound over `Ioi 0`
  have hiuxx : IntegrableOn (fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul ((pu.pow 2).add (pv.pow 2))).integrableOn ha0
      ((continuousOn_id.pow 2).mul ((hcu.pow 2).add (hcv.pow 2)))
  have hiEu2 : IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0) :=
    (pE.mul (pu.pow 2)).integrableOn ha0 (hEc.mul (hcu.pow 2))
  have hiInd : IntegrableOn (fun x => (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x) (Ioi 0) := by
    have hconst : IntegrableOn (fun x => (320 * P ^ 2 * Y0 ^ 2) * gw a x) (Ioi 0) :=
      (PolyGrowth.const _).integrableOn ha0 continuousOn_const
    refine hconst.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> positivity) (gw_pos a x).le)]
      split_ifs
      · exact le_rfl
      · rw [zero_mul]; exact mul_nonneg (by positivity) (gw_pos a x).le))
    exact ((Measurable.ite measurableSet_Icc measurable_const measurable_const).mul
      (continuous_gw a).measurable).aestronglyMeasurable
  have hiQ2 : IntegrableOn (fun x => x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul ((pQu.mul pu).add (pQv.mul pv))).integrableOn ha0
      ((continuousOn_id.pow 2).mul ((hcQu.mul hcu).add (hcQv.mul hcv)))
  have hEu2_int : ∫ x in Ioi (0 : ℝ), E x * u x ^ 2 * gw a x ≤ √a * Y0 ^ 2 := by
    have hsq : ∫ x in Ioi (0 : ℝ), E x * u x ^ 2 * gw a x = xNorm a (fun x => √(E x) * u x) ^ 2 := by
      unfold xNorm
      rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [mul_pow, Real.sq_sqrt (hEf_pos x hx.le).2.le]
    rw [hsq]
    have hY0_ge : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * u x) ≤ Y0 := by
      unfold Y0 y0FnNorm
      have hsup_nn : 0 ≤ stripSupFn P M u v := by
        unfold stripSupFn
        have hne : (stripSet P M).Nonempty := by
          rw [hstrip_eq]; exact ⟨xMm, left_mem_Icc.mpr (cutPoint_mono hP1 (by linarith only [hM10]))⟩
        obtain ⟨x0, hx0⟩ := hne
        exact le_trans (le_trans (abs_nonneg (u x0)) (le_max_left _ _))
          (le_csSup hstrip_bdd ⟨x0, hx0, rfl⟩)
      linarith only [hsup_nn]
    have hxn : xNorm a (fun x => √(E x) * u x) ≤ a ^ (1 / 4 : ℝ) * Y0 := by
      have h1 := mul_le_mul_of_nonneg_left hY0_ge (Real.rpow_nonneg ha0.le (1 / 4 : ℝ))
      rwa [← mul_assoc, ← Real.rpow_add ha0, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by norm_num,
        Real.rpow_zero, one_mul] at h1
    calc xNorm a (fun x => √(E x) * u x) ^ 2
        ≤ (a ^ (1 / 4 : ℝ) * Y0) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hxn 2
      _ = (a ^ (1 / 4 : ℝ)) ^ 2 * Y0 ^ 2 := mul_pow _ _ _
      _ = √a * Y0 ^ 2 := by
          rw [← Real.rpow_natCast (a ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ha0.le,
            show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hInd_int : ∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x ≤
      640 * P ^ 2 * Y0 ^ 2 := by
    have hsub : Icc xMm xMp ⊆ Ioi (0 : ℝ) := fun x hx => by
      show (0 : ℝ) < x; linarith only [hxM_lo, hx.1]
    have h1 : ∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x ≤
        ∫ x in Icc xMm xMp, (320 * P ^ 2 * Y0 ^ 2 : ℝ) := by
      have hInd_eq : (fun x => (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x) =
          (Icc xMm xMp).indicator (fun x => (320 * P ^ 2 * Y0 ^ 2) * gw a x) := by
        funext x; by_cases h : x ∈ Icc xMm xMp <;> simp [h]
      rw [hInd_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ => ?_
      · exact ((continuousOn_const.mul (continuous_gw a).continuousOn).integrableOn_compact isCompact_Icc)
      · have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
        exact mul_le_of_le_one_right (by positivity) hgw1
    have hxle : xMm ≤ xMp := cutPoint_mono hP1 (by linarith only [hM10])
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxle), smul_eq_mul] at h1
    have hlen : xMp - xMm ≤ 2 := by linarith only [hxM_lo, hxMp_2]
    calc ∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x
        ≤ (xMp - xMm) * (320 * P ^ 2 * Y0 ^ 2) := h1
      _ ≤ 2 * (320 * P ^ 2 * Y0 ^ 2) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 640 * P ^ 2 * Y0 ^ 2 := by ring
  have hreact : -(1 * (∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
      (27 * √a + 640) * P ^ 2 * Y0 ^ 2) ≤
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x := by
    have hhi1 : IntegrableOn (fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x +
        27 * P ^ 2 * (E x * u x ^ 2 * gw a x)) (Ioi 0) := hiuxx.add (hiEu2.const_mul _)
    have h1 : ∫ x in Ioi (0 : ℝ), -(x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x +
        27 * P ^ 2 * (E x * u x ^ 2 * gw a x) +
        (if x ∈ Icc xMm xMp then 320 * P ^ 2 * Y0 ^ 2 else 0) * gw a x) ≤
        ∫ x in Ioi (0 : ℝ), x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x :=
      setIntegral_mono_on (hhi1.add hiInd).neg hiQ2 measurableSet_Ioi fun x hx => by
        have := mul_le_mul_of_nonneg_right (hQ_pt x hx) (gw_pos a x).le
        linarith only [this]
    rw [integral_neg, integral_add hhi1 hiInd, integral_add hiuxx (hiEu2.const_mul _), integral_const_mul] at h1
    have h2 : 27 * P ^ 2 * (∫ x in Ioi (0 : ℝ), E x * u x ^ 2 * gw a x) ≤ 27 * √a * P ^ 2 * Y0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hEu2_int (show 0 ≤ 27 * P ^ 2 by positivity)
      linarith only [this]
    linarith only [h1, h2, hInd_int]
  have hmargin : 3 / 2 * (1 - ν) * a + μ + 1 ≤ 3 / 4 * lam := by
    have h1 : 3 / 2 * (1 - ν) * a ≤ (1 / 2) * a := by nlinarith only [hν23, ha5]
    linarith only [h1, ha5, hμ1, hlam_lo]
  have he2 := energy_estimate_sq (Qu := Qu) (Qv := Qv) (gu := gu) (gv := gv)
    ha0 hν0.le hν1.le hμ0.le hmargin hu1 hu2 hv1 hv2 hcu2 hcv2 hcQu hcQv pu pu1 pu2 pv pv1 pv2 pQu pQv
    hequ (fun x hx => by unfold Qv; have := heqv x hx; linarith only [this]) hreact
  -- Convert integrals to `x2Norm` and conclude
  have hixu1 : IntegrableOn (fun x => x ^ 2 * u1 x ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul (pu1.pow 2)).integrableOn ha0 ((continuousOn_id.pow 2).mul (hcu1.pow 2))
  have hixv1 : IntegrableOn (fun x => x ^ 2 * v1 x ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.pow 2).mul (pv1.pow 2)).integrableOn ha0 ((continuousOn_id.pow 2).mul (hcv1.pow 2))
  have hn_xu : x2Norm a (fun x => x * u x) (fun x => x * v x) ^ 2 =
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x := by
    rw [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hn_D : x2Norm a (dilOp u) (dilOp v) ^ 2 =
      (∫ x in Ioi (0 : ℝ), x ^ 2 * u1 x ^ 2 * gw a x) +
      (∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x) := by
    rw [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
      ← integral_add hixu1 hixv1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hdu : deriv u x = u1 x := (hu1 x hx0).deriv
    have hdv : deriv v x = v1 x := (hv1 x hx0).deriv
    unfold dilOp; rw [hdu, hdv]; ring
  have hn_u : x2Norm a u v ^ 2 = ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x :=
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
  have hxg_le : √(∫ x in Ioi (0 : ℝ), x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤
      x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) := by
    unfold x2Norm; apply Real.sqrt_le_sqrt
    have pGu : PolyGrowth fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x :=
      ((((PolyGrowth.const lam).mul pu).sub (((PolyGrowth.const ν).mul pu2).sub
        (((PolyGrowth.const a).mul PolyGrowth.id').mul pu1))).sub ((PolyGrowth.const μ).mul pu)).add pQu
    have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x) (Ici 0) :=
      (((continuousOn_const.mul hcu).sub ((continuousOn_const.mul hcu2).sub
        ((continuousOn_const.mul continuousOn_id).mul hcu1))).sub (continuousOn_const.mul hcu)).add hcQu
    have pGv : PolyGrowth fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x :=
      (((PolyGrowth.const lam).mul pv).sub (pv2.sub (((PolyGrowth.const a).mul PolyGrowth.id').mul pv1))).add pQv
    have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x) (Ici 0) :=
      ((continuousOn_const.mul hcv).sub (hcv2.sub ((continuousOn_const.mul continuousOn_id).mul hcv1))).add hcQv
    have hi1 : IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) :=
      integrableOn_of_eqOn ha0 ((PolyGrowth.id'.pow 2).mul ((pGu.pow 2).add (pGv.pow 2)))
        ((continuousOn_id.pow 2).mul ((cGu.pow 2).add (cGv.pow 2))) fun x hx => by
          have h1 := hequ x hx; have h2 := heqv x hx; unfold Qu Qv; rw [← h1, show lam * v x - (v2 x - a * x * v1 x) + -(ν⁻¹ * E x * (u x + f x * v x)) = gv x by linarith only [h2]]
    have hi2 : IntegrableOn (fun x => (((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2) * gw a x) (Ioi 0) :=
      integrableOn_of_eqOn ha0 ((((PolyGrowth.const 1).add PolyGrowth.id').mul pGu).pow 2 |>.add
        ((((PolyGrowth.const 1).add PolyGrowth.id').mul pGv).pow 2))
        (((continuousOn_const.add continuousOn_id).mul cGu).pow 2 |>.add
          (((continuousOn_const.add continuousOn_id).mul cGv).pow 2)) fun x hx => by
          have h1 := hequ x hx; have h2 := heqv x hx; unfold Qu Qv; rw [← h1, show lam * v x - (v2 x - a * x * v1 x) + -(ν⁻¹ * E x * (u x + f x * v x)) = gv x by linarith only [h2]]
    exact setIntegral_mono_on hi1 hi2 measurableSet_Ioi fun x hx => by
      have hx0 : (0 : ℝ) < x := mem_Ioi.mp hx
      have h1 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      have h2 : x ^ 2 * (gu x ^ 2 + gv x ^ 2) ≤ ((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2 := by
        have e : ((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2 = (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right h2 (gw_pos a x).le
  set X := x2Norm a (fun x => x * u x) (fun x => x * v x)
  set D := x2Norm a (dilOp u) (dilOp v)
  set G := x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x)
  set U := x2Norm a u v
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hxv1_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hX_eq : √(∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) = X := by
    rw [← hn_xu, Real.sqrt_sq hX_nn]
  have hcomb : lam / 4 * X ^ 2 + ν * D ^ 2 ≤ G * X + U ^ 2 + (27 * √a + 640) * P ^ 2 * Y0 ^ 2 := by
    rw [hn_xu, hn_D, hn_u]; rw [hX_eq] at he2
    have hGX := mul_le_mul_of_nonneg_right hxg_le hX_nn
    nlinarith only [he2, hGX, hν1, hxv1_nn]
  have hamgm : G * X ≤ lam / 8 * X ^ 2 + 2 / lam * G ^ 2 := by
    have hlam0 : 0 < lam := by linarith only [ha5, hlam_lo]
    have hsq : 0 ≤ (√(lam / 8) * X - √(2 / lam) * G) ^ 2 := sq_nonneg _
    have h1 : √(lam / 8) * √(2 / lam) = 1 / 2 := by
      rw [← Real.sqrt_mul (by positivity), show lam / 8 * (2 / lam) = (1 / 2) ^ 2 by field_simp [hlam0.ne']; norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : (√(lam / 8) * X) ^ 2 = lam / 8 * X ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : (√(2 / lam) * G) ^ 2 = 2 / lam * G ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hsq, h1, h2, h3]
  have h2lam : 2 / lam ≤ 1 := by rw [div_le_one (by linarith only [ha5, hlam_lo])]; linarith only [ha5, hlam_lo]
  have hlam8 : 1 ≤ lam / 8 := by linarith only [ha5, hlam_lo]
  have h640 : 27 * √a + 640 ≤ 30 * a := by
    have hsa : √a ≤ a := by
      have h1 : √a ^ 2 ≤ a ^ 2 := by rw [Real.sq_sqrt ha0.le]; nlinarith only [ha5]
      nlinarith only [h1, Real.sqrt_nonneg a, ha5]
    linarith only [hsa, ha5]
  have hmain : X ^ 2 + (2 / 3) * D ^ 2 ≤ G ^ 2 + U ^ 2 + 30 * a * (P * Y0) ^ 2 := by
    have h1 : 1 * X ^ 2 ≤ lam / 8 * X ^ 2 := mul_le_mul_of_nonneg_right hlam8 (sq_nonneg X)
    have h2 : (2 / 3) * D ^ 2 ≤ ν * D ^ 2 := mul_le_mul_of_nonneg_right hν23 (sq_nonneg D)
    have h3 : 2 / lam * G ^ 2 ≤ 1 * G ^ 2 := mul_le_mul_of_nonneg_right h2lam (sq_nonneg G)
    have h4 : (27 * √a + 640) * P ^ 2 * Y0 ^ 2 ≤ 30 * a * (P * Y0) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h640 (show 0 ≤ P ^ 2 * Y0 ^ 2 by positivity)
      calc (27 * √a + 640) * P ^ 2 * Y0 ^ 2 = (27 * √a + 640) * (P ^ 2 * Y0 ^ 2) := by ring
        _ ≤ (30 * a) * (P ^ 2 * Y0 ^ 2) := this
        _ = 30 * a * (P * Y0) ^ 2 := by ring
    linarith only [hcomb, hamgm, h1, h2, h3, h4]
  have hsq_sum : (X + D) ^ 2 ≤ (40 * √a * (G + U + P * Y0)) ^ 2 := by
    have h1 : (X + D) ^ 2 ≤ 3 * (X ^ 2 + (2 / 3) * D ^ 2) := by nlinarith only [sq_nonneg (X - D)]
    have h2 : (40 * √a * (G + U + P * Y0)) ^ 2 = 1600 * a * (G + U + P * Y0) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha0.le]; ring
    rw [h2]
    have h3 : G ^ 2 + U ^ 2 + (P * Y0) ^ 2 ≤ (G + U + P * Y0) ^ 2 := by
      nlinarith only [mul_nonneg hG_nn hU_nn, mul_nonneg hG_nn (mul_nonneg hP0.le hY0_nn),
        mul_nonneg hU_nn (mul_nonneg hP0.le hY0_nn)]
    have h4 : G ^ 2 + U ^ 2 + 30 * a * (P * Y0) ^ 2 ≤ 30 * a * (G ^ 2 + U ^ 2 + (P * Y0) ^ 2) := by
      nlinarith only [ha5, sq_nonneg G, sq_nonneg U, sq_nonneg (P * Y0)]
    nlinarith only [h1, hmain, h3, h4, ha5, sq_nonneg (G + U + P * Y0)]
  have := Real.sqrt_le_sqrt hsq_sum
  rwa [Real.sqrt_sq (add_nonneg hX_nn hD_nn),
    Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg a))
      (add_nonneg (add_nonneg hG_nn hU_nn) (mul_nonneg hP0.le hY0_nn)))] at this

/-- Gaussian weight comparison across the strip: `gw a (cutPoint (-M) P) ≤ 3 * gw a 1` and
`gw a 1 ≤ 3 * gw a (cutPoint M P)` whenever `a * (M * Real.log P + |innerC0|) ≤ P / 2` and
`cutPoint M P ≤ 2`. -/
lemma gw_strip_equiv {a P M : ℝ} (ha0 : 0 < a) (hP0 : 0 < P) (hM0 : 0 ≤ M)
    (hlogP0 : 0 ≤ Real.log P)
    (hxMm0 : 0 ≤ cutPoint (-M) P) (hxMp2 : cutPoint M P ≤ 2)
    (hsmall : a * (M * Real.log P + |innerC0|) ≤ P / 2) :
    gw a (cutPoint (-M) P) ≤ 3 * gw a 1 ∧ gw a 1 ≤ 3 * gw a (cutPoint M P) := by
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hMlog : 0 ≤ M * Real.log P := mul_nonneg hM0 hlogP0
  have hcut_le : cutPoint (-M) P ≤ cutPoint M P := by
    unfold cutPoint
    have := div_le_div_of_nonneg_right (show -M * Real.log P - innerC0 ≤ M * Real.log P - innerC0 by linarith only [hMlog]) hP0.le
    linarith only [this]
  constructor
  · unfold gw
    have hr : Real.exp (-(a * cutPoint (-M) P ^ 2) / 2) =
        Real.exp (a * (1 - cutPoint (-M) P ^ 2) / 2) * Real.exp (-(a * 1 ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hr]
    refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans he3) (Real.exp_pos _).le
    have h1 : 1 - cutPoint (-M) P = (M * Real.log P + innerC0) / P := by unfold cutPoint; ring
    have h2 : 1 - cutPoint (-M) P ^ 2 = (1 + cutPoint (-M) P) * (1 - cutPoint (-M) P) := by ring
    have h3 : 1 + cutPoint (-M) P ≤ 3 := by linarith only [hcut_le, hxMp2]
    by_cases hneg : 1 - cutPoint (-M) P ≤ 0
    · have h4 : 1 - cutPoint (-M) P ^ 2 ≤ 0 := by
        rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hxMm0]) hneg
      nlinarith only [ha0, h4]
    · push Not at hneg
      have h4 : 1 - cutPoint (-M) P ≤ (M * Real.log P + |innerC0|) / P := by
        rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [le_abs_self innerC0]) hP0.le
      have h5 : 1 - cutPoint (-M) P ^ 2 ≤ 3 * ((M * Real.log P + |innerC0|) / P) := by
        rw [h2]; exact mul_le_mul h3 h4 hneg.le (by norm_num)
      have h6 : a * ((M * Real.log P + |innerC0|) / P) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hP0]; linarith only [hsmall]
      have h7 : a * (1 - cutPoint (-M) P ^ 2) / 2 ≤ 3 / 4 := by
        have := mul_le_mul_of_nonneg_left h5 ha0.le
        linarith only [this, h6]
      linarith only [h7]
  · unfold gw
    have hr : Real.exp (-(a * 1 ^ 2) / 2) =
        Real.exp (a * (cutPoint M P ^ 2 - 1) / 2) * Real.exp (-(a * cutPoint M P ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hr]
    refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans he3) (Real.exp_pos _).le
    have h1 : cutPoint M P - 1 = (M * Real.log P - innerC0) / P := by unfold cutPoint; ring
    have h2 : cutPoint M P ^ 2 - 1 = (cutPoint M P + 1) * (cutPoint M P - 1) := by ring
    by_cases hneg : cutPoint M P - 1 ≤ 0
    · have h0 : 0 ≤ cutPoint M P + 1 := by linarith only [hxMm0, hcut_le]
      have h4 : cutPoint M P ^ 2 - 1 ≤ 0 := by rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos h0 hneg
      nlinarith only [ha0, h4]
    · push Not at hneg
      have h3 : cutPoint M P + 1 ≤ 3 := by linarith only [hxMp2]
      have h4 : cutPoint M P - 1 ≤ (M * Real.log P + |innerC0|) / P := by
        rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [neg_le_abs innerC0]) hP0.le
      have h5 : cutPoint M P ^ 2 - 1 ≤ 3 * ((M * Real.log P + |innerC0|) / P) := by
        rw [h2]; exact mul_le_mul h3 h4 hneg.le (by norm_num)
      have h6 : a * ((M * Real.log P + |innerC0|) / P) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hP0]; linarith only [hsmall]
      have h7 : a * (cutPoint M P ^ 2 - 1) / 2 ≤ 3 / 4 := by
        have := mul_le_mul_of_nonneg_left h5 ha0.le
        linarith only [this, h6]
      linarith only [h7]

/-- **Lemma `uc8:hY` (paper line 27534)**: burning-density `X`-norm estimate
`‖h[Y]‖_X ≤ N_h * ‖Y‖_{Y₀} + P⁻³ ‖(1 + x) Y‖_{X²}` for `h[Y] = (Edot * u + Efdot * v) / √E`. -/
lemma uc8_hY_bound {a P M Cf cf ηh Np_val Npar_val : ℝ}
    {E f Edot Efdot u v : ℝ → ℝ}
    (ha1 : 1 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hM10 : 10 ≤ M)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hNp_pos : 0 < Np_val) (hNpar_pos : 0 < Npar_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hηh_logP : |ηh| ≤ Real.log P)
    (hM_cf : 20 / cf + 2 ≤ M)
    (hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hstrip_small : a * (M * Real.log P + |innerC0|) ≤ P / 2)
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hxMm_lo : 1 / 2 ≤ cutPoint (-M) P) (hxMp_2 : cutPoint M P ≤ 2)
    (hcold_sqrtE : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P), √(E x) ≤ P ^ (-6 : ℝ))
    (hhot_sqrtEf : ∀ x ≥ 2, √(E x) * f x ≤ P ^ (-6 : ℝ))
    (hNpar_P : 4 * Npar_val ≤ P)
    (hEc : ContinuousOn E (Ici 0)) (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hEdot_m : Measurable Edot) (hEfdot_m : Measurable Efdot)
    (hEdot_strip : ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
      |Edot x| ≤ Npar_val * (1 + M * Real.log P) * E x ∧
      |Efdot x| ≤ Npar_val * (1 + M * Real.log P) * E x)
    (hEdot_cold : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P),
      |Edot x| ≤ Npar_val * P * E x ∧ |Efdot x| ≤ Npar_val * P ^ 2 * E x)
    (hEdot_hot : ∀ x ≥ cutPoint M P,
      |Edot x| ≤ Npar_val * E x ∧ |Efdot x| ≤ Npar_val * P * (1 + x) * E x * f x)
    (hcu : ContinuousOn u (Ici 0)) (hcv : ContinuousOn v (Ici 0))
    (hi_xuv : IntegrableOn (fun x => (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x) (Ioi 0))
    (hi_Eu : IntegrableOn (fun x => (√(E x) * u x) ^ 2 * gw a x) (Ioi 0)) :
    xNorm a (fun x => (Edot x * u x + Efdot x * v x) / √(E x)) ≤
      4 * Npar_val * (1 + M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) *
          y0FnNorm a P M E u v +
        P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  set xMm := cutPoint (-M) P
  set xMp := cutPoint M P
  set Y0 := y0FnNorm a P M E u v
  have hY0_nn : 0 ≤ Y0 := y0FnNorm_nonneg ha0 P M E u v
  have hstrip_eq : stripSet P M = Icc xMm xMp := stripSet_eq_Icc hP0 (by linarith only [hxMm_lo])
  have hstrip_bdd : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M) := by
    rw [hstrip_eq]
    exact (isCompact_Icc.image_of_continuousOn
      ((hcu.abs.sup hcv.abs).mono fun x hx => by
        show (0 : ℝ) ≤ x; linarith only [hxMm_lo, hx.1])).bddAbove
  have hstrip_le : ∀ x ∈ Icc xMm xMp, |u x| ≤ Y0 ∧ |v x| ≤ Y0 := fun x hx => by
    have hmx : max |u x| |v x| ≤ stripSupFn P M u v := le_csSup hstrip_bdd ⟨x, hstrip_eq ▸ hx, rfl⟩
    have h1 : max |u x| |v x| ≤ Y0 :=
      le_trans hmx (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.sqrt_nonneg _)))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  have hEu_Y0 : xNorm a (fun x => √(E x) * u x) ≤ a ^ (1 / 4 : ℝ) * Y0 := by
    have hY0_ge : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * u x) ≤ Y0 := by
      unfold Y0 y0FnNorm
      have hsup_nn : 0 ≤ stripSupFn P M u v := by
        have hne : xMm ∈ stripSet P M := by
          rw [hstrip_eq]; exact left_mem_Icc.mpr (cutPoint_mono hP1 (by linarith only [hM10]))
        exact le_trans (le_trans (abs_nonneg (u xMm)) (le_max_left _ _))
          (le_csSup hstrip_bdd ⟨xMm, hne, rfl⟩)
      linarith only [hsup_nn]
    have h1 := mul_le_mul_of_nonneg_left hY0_ge (Real.rpow_nonneg ha0.le (1 / 4 : ℝ))
    rwa [← mul_assoc, ← Real.rpow_add ha0, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by norm_num,
      Real.rpow_zero, one_mul] at h1
  -- Integral of `E * gw a` over the strip `Icc xMm xMp`
  have hstrip_Eint : ∫ x in Icc xMm xMp, E x * gw a x ≤ 36 * M * a * Np_val := by
    have hgw_m := (gw_strip_equiv ha0 hP0 (by linarith only [hM10]) hlogP0.le (by linarith only [hxMm_lo]) hxMp_2 hstrip_small).1
    have hgw_le : ∀ x ∈ Icc xMm xMp, E x * gw a x ≤ 18 * P * Np_val := fun x hx => by
      have hgw_anti : gw a x ≤ gw a xMm := by
        unfold gw; apply Real.exp_le_exp.mpr
        have : xMm ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith only [hxMm_lo]) hx.1 2
        nlinarith only [ha0, this]
      have h1 : gw a x ≤ 3 * (Np_val / P) := by
        calc gw a x ≤ gw a xMm := hgw_anti
          _ ≤ 3 * gw a 1 := hgw_m
          _ ≤ 3 * (Np_val / P) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [le_div_iff₀ hP0]; linarith only [hH1_hi]
      calc E x * gw a x ≤ (6 * P ^ 2) * (3 * (Np_val / P)) :=
            mul_le_mul (hE_global x (by linarith only [hxMm_lo, hx.1])) h1 (gw_pos a x).le (by positivity)
        _ = 18 * P * Np_val := by field_simp [hP0.ne']; ring
    have hci : IntegrableOn (fun x => E x * gw a x) (Icc xMm xMp) :=
      ((hEc.mono fun x hx => by show (0 : ℝ) ≤ x; linarith only [hxMm_lo, hx.1]).mul
        (continuous_gw a).continuousOn).integrableOn_compact isCompact_Icc
    have h1 := setIntegral_mono_on hci (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hgw_le
    have hxle : xMm ≤ xMp := cutPoint_mono hP1 (by linarith only [hM10])
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxle), smul_eq_mul] at h1
    have hlen : xMp - xMm = 2 * M * Real.log P / P := by unfold xMp xMm cutPoint; ring
    rw [hlen] at h1
    have h2 : 2 * M * Real.log P / P * (18 * P * Np_val) = 36 * M * Real.log P * Np_val := by
      field_simp [hP0.ne']; ring
    have h3 : 36 * M * Real.log P * Np_val ≤ 36 * M * a * Np_val := by
      have := mul_le_mul_of_nonneg_left hlogPa (show 0 ≤ 36 * M by positivity)
      exact mul_le_mul_of_nonneg_right this hNp_pos.le
    linarith only [h1, h2, h3]
  -- Pointwise bound on `|(Edot u + Efdot v) / √E|` for all `x > 0`
  set C1 : ℝ := Npar_val * (1 + M * a)
  have hC1_pos : 0 < C1 := by positivity
  have hpt : ∀ x > 0, |(Edot x * u x + Efdot x * v x) / √(E x)| ≤
      C1 * (√(E x) * |u x|) +
      (if x ∈ Icc xMm xMp then C1 * Y0 * √(E x) else 0) +
      (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := fun x hx => by
    have hE0 := (hEf_pos x hx.le).2
    have hf0 := (hEf_pos x hx.le).1
    have hsE0 : 0 < √(E x) := Real.sqrt_pos.mpr hE0
    have hE_div : E x / √(E x) = √(E x) := by rw [div_eq_iff hsE0.ne', Real.mul_self_sqrt hE0.le]
    have htri : |(Edot x * u x + Efdot x * v x) / √(E x)| ≤
        |Edot x| / √(E x) * |u x| + |Efdot x| / √(E x) * |v x| := by
      rw [abs_div, abs_of_pos hsE0]
      calc |Edot x * u x + Efdot x * v x| / √(E x)
          ≤ (|Edot x| * |u x| + |Efdot x| * |v x|) / √(E x) :=
            div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) hsE0.le
        _ = |Edot x| / √(E x) * |u x| + |Efdot x| / √(E x) * |v x| := by ring
    by_cases hmem : x ∈ Icc xMm xMp
    · simp only [hmem, ↓reduceIte]
      have hη : |etaCoord P x| ≤ M * Real.log P := (hstrip_eq ▸ hmem).2
      obtain ⟨hEd, hEfd⟩ := hEdot_strip x hx.le hη
      have hMa : 1 + M * Real.log P ≤ 1 + M * a := by
        have := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hM10]); linarith only [this]
      have h1 : |Edot x| / √(E x) ≤ C1 * √(E x) := by
        calc |Edot x| / √(E x) ≤ (Npar_val * (1 + M * Real.log P) * E x) / √(E x) :=
              div_le_div_of_nonneg_right hEd hsE0.le
          _ = Npar_val * (1 + M * Real.log P) * √(E x) := by rw [mul_div_assoc, hE_div]
          _ ≤ C1 * √(E x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMa hNpar_pos.le) hsE0.le
      have h2 : |Efdot x| / √(E x) ≤ C1 * √(E x) := by
        calc |Efdot x| / √(E x) ≤ (Npar_val * (1 + M * Real.log P) * E x) / √(E x) :=
              div_le_div_of_nonneg_right hEfd hsE0.le
          _ = Npar_val * (1 + M * Real.log P) * √(E x) := by rw [mul_div_assoc, hE_div]
          _ ≤ C1 * √(E x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMa hNpar_pos.le) hsE0.le
      have hvY := (hstrip_le x hmem).2
      have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (u x))
      have h4 : |Efdot x| / √(E x) * |v x| ≤ C1 * Y0 * √(E x) := by
        have := mul_le_mul h2 hvY (abs_nonneg (v x)) (by positivity)
        linarith only [this]
      have hnn : 0 ≤ (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := by positivity
      linarith only [htri, h3, h4, hnn]
    · simp only [hmem, ↓reduceIte, add_zero]
      by_cases hle : x ≤ xMm
      · obtain ⟨hEd, hEfd⟩ := hEdot_cold x ⟨hx.le, hle⟩
        have hsE := hcold_sqrtE x ⟨hx.le, hle⟩
        have hNP : Npar_val * P ^ 2 * P ^ (-6 : ℝ) ≤ (1 / 2) * P ^ (-3 : ℝ) := by
          have h1 : Npar_val ≤ (1 / 2) * P := by linarith only [hNpar_P, hNpar_pos]
          calc Npar_val * P ^ 2 * P ^ (-6 : ℝ)
              ≤ ((1 / 2) * P) * P ^ (2 : ℝ) * P ^ (-6 : ℝ) := by
                rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg P)) (Real.rpow_nonneg hP0.le _)
            _ = (1 / 2) * (P ^ (1 : ℝ) * P ^ (2 : ℝ) * P ^ (-6 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = (1 / 2) * P ^ (-3 : ℝ) := by
                rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (1 : ℝ) + 2 + -6 = -3 by norm_num]
        have h1 : |Edot x| / √(E x) ≤ (1 / 2) * P ^ (-3 : ℝ) := by
          have hP12 : Npar_val * P ≤ Npar_val * P ^ 2 := by
            have hPsq : P ≤ P ^ 2 := by nlinarith only [hP1]
            exact mul_le_mul_of_nonneg_left hPsq hNpar_pos.le
          calc |Edot x| / √(E x) ≤ (Npar_val * P * E x) / √(E x) := div_le_div_of_nonneg_right hEd hsE0.le
            _ = Npar_val * P * √(E x) := by rw [mul_div_assoc, hE_div]
            _ ≤ Npar_val * P ^ 2 * P ^ (-6 : ℝ) := mul_le_mul hP12 hsE hsE0.le (by positivity)
            _ ≤ (1 / 2) * P ^ (-3 : ℝ) := hNP
        have h2 : |Efdot x| / √(E x) ≤ (1 / 2) * P ^ (-3 : ℝ) := by
          calc |Efdot x| / √(E x) ≤ (Npar_val * P ^ 2 * E x) / √(E x) := div_le_div_of_nonneg_right hEfd hsE0.le
            _ = Npar_val * P ^ 2 * √(E x) := by rw [mul_div_assoc, hE_div]
            _ ≤ Npar_val * P ^ 2 * P ^ (-6 : ℝ) := mul_le_mul_of_nonneg_left hsE (by positivity)
            _ ≤ (1 / 2) * P ^ (-3 : ℝ) := hNP
        have h3 : |Edot x| / √(E x) * |u x| + |Efdot x| / √(E x) * |v x| ≤
            (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := by
          have ha := mul_le_mul_of_nonneg_right h1 (abs_nonneg (u x))
          have hb := mul_le_mul_of_nonneg_right h2 (abs_nonneg (v x))
          have h1x : 1 ≤ 1 + x := by linarith only [hx]
          have hc : (1 / 2) * P ^ (-3 : ℝ) * (|u x| + |v x|) ≤
              (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := by
            have hnn3 : 0 ≤ (1 / 2) * P ^ (-3 : ℝ) * (|u x| + |v x|) := by positivity
            calc (1 / 2) * P ^ (-3 : ℝ) * (|u x| + |v x|)
                = 1 * ((1 / 2) * P ^ (-3 : ℝ) * (|u x| + |v x|)) := (one_mul _).symm
              _ ≤ (1 + x) * ((1 / 2) * P ^ (-3 : ℝ) * (|u x| + |v x|)) := mul_le_mul_of_nonneg_right h1x hnn3
              _ = (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := by ring
          linarith only [ha, hb, hc]
        have hnn : 0 ≤ C1 * (√(E x) * |u x|) := by positivity
        linarith only [htri, h3, hnn]
      · push Not at hle
        have hge : xMp ≤ x := by by_contra hlt; push Not at hlt; exact hmem ⟨hle.le, hlt.le⟩
        obtain ⟨hEd, hEfd⟩ := hEdot_hot x hge
        have h1 : |Edot x| / √(E x) * |u x| ≤ C1 * (√(E x) * |u x|) := by
          have h1a : |Edot x| / √(E x) ≤ Npar_val * √(E x) := by
            calc |Edot x| / √(E x) ≤ (Npar_val * E x) / √(E x) := div_le_div_of_nonneg_right hEd hsE0.le
              _ = Npar_val * √(E x) := by rw [mul_div_assoc, hE_div]
          have h1b : Npar_val ≤ C1 := by
            unfold C1; exact le_mul_of_one_le_right hNpar_pos.le (by nlinarith only [hM10, ha1])
          have h1c := mul_le_mul_of_nonneg_right (h1a.trans (mul_le_mul_of_nonneg_right h1b hsE0.le)) (abs_nonneg (u x))
          linarith only [h1c]
        have hsEf : √(E x) * f x ≤ P ^ (-6 : ℝ) := by
          by_cases hx2 : x ≤ 2
          · have hη_ge : M * Real.log P ≤ etaCoord P x := by
              unfold etaCoord
              have hge' : 1 + (M * Real.log P - innerC0) / P ≤ x := hge
              have h' : M * Real.log P - innerC0 ≤ (x - 1) * P :=
                (div_le_iff₀ hP0).mp (by linarith only [hge'])
              linarith only [h', show (x - 1) * P = P * (x - 1) by ring]
            have hηh_le : ηh ≤ etaCoord P x := by
              have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ M by linarith only [hM10]) hlogP0.le
              linarith only [le_abs_self ηh, hηh_logP, h1, hη_ge, hlogP0]
            have hf3 := hH3a x hx.le hηh_le hx2
            have hsE3 : √(E x) ≤ 3 * P := by
              have h1' : E x ≤ (3 * P) ^ 2 := by nlinarith only [hE_global x hx.le, sq_nonneg P]
              exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by positivity))
            have hcf_exp : Real.exp (-(cf * (etaCoord P x - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-20 : ℝ) := by
              rw [Real.rpow_def_of_pos hP0, ← Real.exp_add, Real.exp_le_exp]
              have hcfM : 20 ≤ cf * M := by
                have := mul_le_mul_of_nonneg_left hM_cf hcf.le
                have e : cf * (20 / cf + 2) = 20 + 2 * cf := by field_simp [hcf.ne']
                linarith only [this, e, hcf]
              have ha := mul_le_mul_of_nonneg_right hcfM hlogP0.le
              have hb := mul_le_mul_of_nonneg_left hη_ge hcf.le
              have hc := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
              nlinarith only [ha, hb, hc]
            calc √(E x) * f x ≤ (3 * P) * (Cf * (Real.exp (cf * |ηh|) * P ^ (-20 : ℝ))) :=
                  mul_le_mul hsE3 (hf3.trans (mul_le_mul_of_nonneg_left hcf_exp hCf.le)) hf0.le (by positivity)
              _ ≤ (6 * Cf * Real.exp (cf * |ηh|)) * P ^ (1 : ℝ) * P ^ (-20 : ℝ) := by
                  rw [Real.rpow_one]
                  have : 0 ≤ Cf * Real.exp (cf * |ηh|) * P * P ^ (-20 : ℝ) := by positivity
                  linarith only [this]
              _ ≤ P ^ (1 / 4 : ℝ) * P ^ (1 : ℝ) * P ^ (-20 : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hCf_P14 (Real.rpow_nonneg hP0.le _))
                    (Real.rpow_nonneg hP0.le _)
              _ = P ^ (-75 / 4 : ℝ) := by
                  rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (1 / 4 : ℝ) + 1 + -20 = -75 / 4 by norm_num]
              _ ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
          · push Not at hx2; exact hhot_sqrtEf x hx2.le
        have h2 : |Efdot x| / √(E x) * |v x| ≤ (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|) := by
          have h2a : |Efdot x| / √(E x) ≤ Npar_val * P * (1 + x) * (√(E x) * f x) := by
            calc |Efdot x| / √(E x) ≤ (Npar_val * P * (1 + x) * E x * f x) / √(E x) :=
                  div_le_div_of_nonneg_right hEfd hsE0.le
              _ = Npar_val * P * (1 + x) * ((E x / √(E x)) * f x) := by ring
              _ = Npar_val * P * (1 + x) * (√(E x) * f x) := by rw [hE_div]
          have h2b : Npar_val * P * P ^ (-6 : ℝ) ≤ (1 / 2) * P ^ (-3 : ℝ) := by
            have h1' : Npar_val ≤ (1 / 2) * P := by linarith only [hNpar_P, hNpar_pos]
            calc Npar_val * P * P ^ (-6 : ℝ)
                ≤ ((1 / 2) * P) * P * P ^ (-6 : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' hP0.le) (Real.rpow_nonneg hP0.le _)
              _ = (1 / 2) * (P ^ (1 : ℝ) * P ^ (1 : ℝ) * P ^ (-6 : ℝ)) := by rw [Real.rpow_one]; ring
              _ = (1 / 2) * P ^ (-4 : ℝ) := by
                  rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (1 : ℝ) + 1 + -6 = -4 by norm_num]
              _ ≤ (1 / 2) * P ^ (-3 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)) (by norm_num)
          have h2c : |Efdot x| / √(E x) ≤ (1 / 2) * P ^ (-3 : ℝ) * (1 + x) := by
            calc |Efdot x| / √(E x) ≤ Npar_val * P * (1 + x) * P ^ (-6 : ℝ) :=
                  h2a.trans (mul_le_mul_of_nonneg_left hsEf (by positivity))
              _ = (Npar_val * P * P ^ (-6 : ℝ)) * (1 + x) := by ring
              _ ≤ (1 / 2) * P ^ (-3 : ℝ) * (1 + x) := mul_le_mul_of_nonneg_right h2b (by linarith only [hx])
          have h2d := mul_le_mul h2c (le_add_of_nonneg_left (abs_nonneg (u x))) (abs_nonneg (v x)) (by positivity)
          linarith only [h2d]
        linarith only [htri, h1, h2]
  -- Square & integrate via `(A + B + D)^2 ≤ 4 A^2 + 4 B^2 + 2 D^2` (`2*(1/2)^2 * (|u|+|v|)^2 ≤ u^2 + v^2`)
  have hsq_pt : ∀ x > 0, ((Edot x * u x + Efdot x * v x) / √(E x)) ^ 2 ≤
      4 * C1 ^ 2 * (√(E x) * u x) ^ 2 +
      (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) +
      (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) := fun x hx => by
    have h1 := hpt x hx
    set A := C1 * (√(E x) * |u x|)
    set B := if x ∈ Icc xMm xMp then C1 * Y0 * √(E x) else 0
    set D := (1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|)
    have hsq1 : ((Edot x * u x + Efdot x * v x) / √(E x)) ^ 2 ≤ (A + B + D) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (A + B + D) ^ 2 ≤ 4 * A ^ 2 + 4 * B ^ 2 + 2 * D ^ 2 := by
      nlinarith only [sq_nonneg (A - B), sq_nonneg ((A + B) - D)]
    have hA : 4 * A ^ 2 = 4 * C1 ^ 2 * (√(E x) * u x) ^ 2 := by
      unfold A; rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have hB : 4 * B ^ 2 = if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0 := by
      unfold B; split_ifs
      · rw [mul_pow, mul_pow, Real.sq_sqrt (hEf_pos x hx.le).2.le]; ring
      · simp
    have hD : 2 * D ^ 2 ≤ (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) := by
      unfold D
      have h2uv : (|u x| + |v x|) ^ 2 ≤ 2 * (u x ^ 2 + v x ^ 2) := by
        nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
      have hpos : 0 ≤ (P ^ (-3 : ℝ)) ^ 2 * (1 + x) ^ 2 := by positivity
      have he : 2 * ((1 / 2) * P ^ (-3 : ℝ) * (1 + x) * (|u x| + |v x|)) ^ 2 =
          (1 / 2) * ((P ^ (-3 : ℝ)) ^ 2 * (1 + x) ^ 2) * (|u x| + |v x|) ^ 2 := by ring
      have he2 : (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) =
          ((P ^ (-3 : ℝ)) ^ 2 * (1 + x) ^ 2) * (u x ^ 2 + v x ^ 2) := by ring
      rw [he, he2]; nlinarith only [mul_le_mul_of_nonneg_left h2uv hpos]
    linarith only [hsq1, hsq2, hA, hB, hD]
  have hi_ind : IntegrableOn (fun x => (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x) (Ioi 0) := by
    have hconst : IntegrableOn (fun x => (4 * C1 ^ 2 * Y0 ^ 2 * (6 * P ^ 2)) * gw a x) (Ioi 0) :=
      (PolyGrowth.const _).integrableOn ha0 continuousOn_const
    have hmeas_E : AEStronglyMeasurable (fun x => E x) (volume.restrict (Ioi 0)) :=
      (hEc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    refine hconst.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have hnn_ite : 0 ≤ if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0 := by
        split_ifs
        · exact mul_nonneg (by positivity) (hEf_pos x hx0).2.le
        · exact le_rfl
      rw [Real.norm_of_nonneg (mul_nonneg hnn_ite (gw_pos a x).le)]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE_global x hx0) (by positivity)) (gw_pos a x).le
      · rw [zero_mul]; exact mul_nonneg (by positivity) (gw_pos a x).le))
    have h1 : AEStronglyMeasurable (fun x => if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) (volume.restrict (Ioi 0)) := by
      have : (fun x => if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) =
          (Icc xMm xMp).indicator (fun x => 4 * C1 ^ 2 * Y0 ^ 2 * E x) := by funext x; by_cases h : x ∈ Icc xMm xMp <;> simp [h]
      rw [this]; exact (hmeas_E.const_mul _).indicator measurableSet_Icc
    exact h1.mul (continuous_gw a).aestronglyMeasurable
  have hi_rhs : IntegrableOn (fun x => (4 * C1 ^ 2 * (√(E x) * u x) ^ 2 +
      (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) +
      (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2)) * gw a x) (Ioi 0) := by
    have heq : (fun x => (4 * C1 ^ 2 * (√(E x) * u x) ^ 2 +
        (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) +
        (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2)) * gw a x) =
      fun x => (4 * C1 ^ 2) * ((√(E x) * u x) ^ 2 * gw a x) +
        (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x +
        (P ^ (-3 : ℝ)) ^ 2 * ((((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x) := by funext x; ring
    rw [heq]; exact ((hi_Eu.const_mul _).add hi_ind).add (hi_xuv.const_mul _)
  have hi_lhs : IntegrableOn (fun x => ((Edot x * u x + Efdot x * v x) / √(E x)) ^ 2 * gw a x) (Ioi 0) := by
    have hmeas_u : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
      (hcu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hmeas_v : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
      (hcv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hmeas_sE_inv : AEStronglyMeasurable (fun x => (√(E x))⁻¹) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).inv₀ fun x hx =>
        (Real.sqrt_pos.mpr (hEf_pos x (mem_Ioi.mp hx).le).2).ne').aestronglyMeasurable measurableSet_Ioi
    refine hi_rhs.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      exact mul_le_mul_of_nonneg_right (hsq_pt x hx) (gw_pos a x).le))
    have hdiv_m : AEStronglyMeasurable (fun x => (Edot x * u x + Efdot x * v x) / √(E x)) (volume.restrict (Ioi 0)) := by
      simp_rw [div_eq_mul_inv]
      exact ((hEdot_m.aestronglyMeasurable.mul hmeas_u).add
        (hEfdot_m.aestronglyMeasurable.mul hmeas_v)).mul hmeas_sE_inv
    exact (hdiv_m.pow 2).mul (continuous_gw a).aestronglyMeasurable
  have hint := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi fun x hx =>
    mul_le_mul_of_nonneg_right (hsq_pt x hx) (gw_pos a x).le
  have hrhs_eq : ∫ x in Ioi (0 : ℝ), (4 * C1 ^ 2 * (√(E x) * u x) ^ 2 +
      (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) +
      (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2)) * gw a x =
      4 * C1 ^ 2 * (∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x) +
      (∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x) +
      (P ^ (-3 : ℝ)) ^ 2 * (∫ x in Ioi (0 : ℝ), (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x) := by
    have heq : (fun x => (4 * C1 ^ 2 * (√(E x) * u x) ^ 2 +
        (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) +
        (P ^ (-3 : ℝ)) ^ 2 * (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2)) * gw a x) =
      fun x => (4 * C1 ^ 2) * ((√(E x) * u x) ^ 2 * gw a x) +
        (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x +
        (P ^ (-3 : ℝ)) ^ 2 * ((((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x) := by funext x; ring
    have hhi_12 : IntegrableOn (fun x => (4 * C1 ^ 2) * ((√(E x) * u x) ^ 2 * gw a x) +
        (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x) (Ioi 0) :=
      (hi_Eu.const_mul _).add hi_ind
    rw [heq, integral_add hhi_12 (hi_xuv.const_mul _),
      integral_add (hi_Eu.const_mul _) hi_ind, integral_const_mul, integral_const_mul]
  rw [hrhs_eq] at hint
  have hind_le : ∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x ≤
      4 * C1 ^ 2 * Y0 ^ 2 * (36 * M * a * Np_val) := by
    have hsub : Icc xMm xMp ⊆ Ioi (0 : ℝ) := fun x hx => by
      show (0 : ℝ) < x; linarith only [hxMm_lo, hx.1]
    have heq : (fun x => (if x ∈ Icc xMm xMp then 4 * C1 ^ 2 * Y0 ^ 2 * E x else 0) * gw a x) =
        (Icc xMm xMp).indicator (fun x => (4 * C1 ^ 2 * Y0 ^ 2) * (E x * gw a x)) := by
      funext x; by_cases h : x ∈ Icc xMm xMp <;> simp [h, mul_assoc]
    rw [heq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hstrip_Eint (by positivity)
  have hEu_sq : ∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x ≤ (a ^ (1 / 4 : ℝ) * Y0) ^ 2 := by
    have h1 : ∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x = xNorm a (fun x => √(E x) * u x) ^ 2 := by
      unfold xNorm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    rw [h1]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hEu_Y0 2
  have hxuv_sq : ∫ x in Ioi (0 : ℝ), (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x =
      x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) ^ 2 := by
    unfold x2Norm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
  unfold xNorm
  set RHS := 4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0 +
    P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x)
  have hRHS_nn : 0 ≤ RHS := add_nonneg (by positivity)
    (mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.sqrt_nonneg _))
  have hRHS_eq : 4 * Npar_val * (1 + M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0 +
      P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) = RHS := by
    unfold RHS C1; ring
  rw [hRHS_eq, ← Real.sqrt_sq hRHS_nn]
  apply Real.sqrt_le_sqrt
  have hA1 : 4 * C1 ^ 2 * (a ^ (1 / 4 : ℝ) * Y0) ^ 2 + 4 * C1 ^ 2 * Y0 ^ 2 * (36 * M * a * Np_val) ≤
      (4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0) ^ 2 := by
    have hsq36 : (6 * √(M * a * Np_val)) ^ 2 = 36 * M * a * Np_val := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnn1 : 0 ≤ a ^ (1 / 4 : ℝ) := Real.rpow_nonneg ha0.le _
    have hnn2 : 0 ≤ 6 * √(M * a * Np_val) := by positivity
    have h1 : (a ^ (1 / 4 : ℝ)) ^ 2 + 36 * M * a * Np_val ≤ (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) ^ 2 := by
      nlinarith only [hsq36, mul_nonneg hnn1 hnn2]
    have h2 : 4 * C1 ^ 2 * (a ^ (1 / 4 : ℝ) * Y0) ^ 2 + 4 * C1 ^ 2 * Y0 ^ 2 * (36 * M * a * Np_val) =
        4 * C1 ^ 2 * Y0 ^ 2 * ((a ^ (1 / 4 : ℝ)) ^ 2 + 36 * M * a * Np_val) := by ring
    have h3 : (4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0) ^ 2 =
        16 * C1 ^ 2 * Y0 ^ 2 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) ^ 2 := by ring
    rw [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C1 ^ 2 * Y0 ^ 2 by positivity)
    nlinarith only [h4, show 0 ≤ C1 ^ 2 * Y0 ^ 2 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) ^ 2 by positivity]
  have htot : 4 * C1 ^ 2 * (a ^ (1 / 4 : ℝ) * Y0) ^ 2 + 4 * C1 ^ 2 * Y0 ^ 2 * (36 * M * a * Np_val) +
      (P ^ (-3 : ℝ)) ^ 2 * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) ^ 2 ≤ RHS ^ 2 := by
    have hnn_a : 0 ≤ 4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0 := by positivity
    have hnn_b : 0 ≤ P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.sqrt_nonneg _)
    have hsq_rhs : RHS ^ 2 = (4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0) ^ 2 +
        2 * (4 * C1 * (a ^ (1 / 4 : ℝ) + 6 * √(M * a * Np_val)) * Y0) *
          (P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x)) +
        (P ^ (-3 : ℝ)) ^ 2 * x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) ^ 2 := by
      unfold RHS; ring
    nlinarith only [hA1, hsq_rhs, mul_nonneg hnn_a hnn_b]
  have hstep := mul_le_mul_of_nonneg_left hEu_sq (show 0 ≤ 4 * C1 ^ 2 by positivity)
  rw [hxuv_sq] at hint
  linarith only [hint, hstep, hind_le, htot]

/-- **1D Sobolev strip bound** (for `#46 uc8:fast`): if `u` is `C¹` on `[0, ∞)` and `xMm ≤ xMp`,
then for every `x ∈ [xMm, xMp]`:
`u x ^ 2 ≤ (1 / ((xMp - xMm) * gw a xMp)) * xNorm a u ^ 2 + (2 / gw a xMp) * xNorm a u * xNorm a u1`. -/
lemma strip_sobolev_sq {a xMm xMp : ℝ} {u u1 : ℝ → ℝ}
    (ha0 : 0 < a) (hxMm0 : 0 < xMm) (hxl : xMm < xMp)
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x) (hcu1 : ContinuousOn u1 (Ici 0))
    (hi_u : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hi_u1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0)) :
    ∀ x ∈ Icc xMm xMp,
      u x ^ 2 ≤ (1 / ((xMp - xMm) * gw a xMp)) * xNorm a u ^ 2 +
        (2 / gw a xMp) * xNorm a u * xNorm a u1 := by
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hsub : Icc xMm xMp ⊆ Ioi (0 : ℝ) := fun t ht => by show (0 : ℝ) < t; linarith only [hxMm0, ht.1]
  have hsub' : Icc xMm xMp ⊆ Ici (0 : ℝ) := fun t ht => by show (0 : ℝ) ≤ t; linarith only [hxMm0, ht.1]
  have hgw_pos : 0 < gw a xMp := gw_pos a xMp
  have hgw_min : ∀ t ∈ Icc xMm xMp, gw a xMp ≤ gw a t := fun t ht => by
    unfold gw; apply Real.exp_le_exp.mpr
    have : t ^ 2 ≤ xMp ^ 2 := pow_le_pow_left₀ (by linarith only [hxMm0, ht.1]) ht.2 2
    nlinarith only [ha0, this]
  -- Integral of `|u| * |u1|` over `[xMm, xMp]`
  have hcs_strip : ∫ t in xMm..xMp, |u t * u1 t| ≤ (1 / gw a xMp) * xNorm a u * xNorm a u1 := by
    have hi_abs : IntegrableOn (fun t => |u t * u1 t| * gw a t) (Ioi 0) := by
      refine (hi_u.add hi_u1).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gw_pos a t).le)]
        have h1 : |u t * u1 t| ≤ u t ^ 2 + u1 t ^ 2 := by
          rw [abs_mul]; nlinarith only [sq_nonneg (|u t| - |u1 t|), sq_abs (u t), sq_abs (u1 t)]
        change |u t * u1 t| * gw a t ≤ u t ^ 2 * gw a t + u1 t ^ 2 * gw a t
        exact (mul_le_mul_of_nonneg_right h1 (gw_pos a t).le).trans_eq (by ring)))
      exact ((((hcu.mono Ioi_subset_Ici_self).mul (hcu1.mono Ioi_subset_Ici_self)).abs.mul
        (continuous_gw a).continuousOn).aestronglyMeasurable measurableSet_Ioi)
    have hcs_all : ∫ t in Ioi (0 : ℝ), |u t * u1 t| * gw a t ≤ xNorm a u * xNorm a u1 := by
      have hhi1 : IntegrableOn (fun t => (|u t| ^ 2 + (0 : ℝ) ^ 2) * gw a t) (Ioi 0) :=
        hi_u.congr_fun (fun t _ => by dsimp only; rw [sq_abs]; ring) measurableSet_Ioi
      have hhi2 : IntegrableOn (fun t => (|u1 t| ^ 2 + (0 : ℝ) ^ 2) * gw a t) (Ioi 0) :=
        hi_u1.congr_fun (fun t _ => by dsimp only; rw [sq_abs]; ring) measurableSet_Ioi
      have hhi12 : IntegrableOn (fun t => (|u t| * |u1 t| + 0 * 0) * gw a t) (Ioi 0) :=
        hi_abs.congr_fun (fun t _ => by dsimp only; rw [abs_mul]; ring) measurableSet_Ioi
      have hcs := pair_cs measurableSet_Ioi (fun t _ => (gw_pos a t).le) hhi1 hhi2 hhi12
      have e1 : ∫ t in Ioi (0 : ℝ), (|u t| * |u1 t| + 0 * 0) * gw a t =
          ∫ t in Ioi (0 : ℝ), |u t * u1 t| * gw a t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [abs_mul]; ring
      have e2 : ∫ t in Ioi (0 : ℝ), (|u t| ^ 2 + (0 : ℝ) ^ 2) * gw a t =
          ∫ t in Ioi (0 : ℝ), u t ^ 2 * gw a t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [sq_abs]; ring
      have e3 : ∫ t in Ioi (0 : ℝ), (|u1 t| ^ 2 + (0 : ℝ) ^ 2) * gw a t =
          ∫ t in Ioi (0 : ℝ), u1 t ^ 2 * gw a t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [sq_abs]; ring
      rw [e1, e2, e3] at hcs; unfold xNorm; exact hcs
    have h1 : gw a xMp * ∫ t in xMm..xMp, |u t * u1 t| ≤ ∫ t in Ioi (0 : ℝ), |u t * u1 t| * gw a t := by
      rw [intervalIntegral.integral_of_le hxl.le, ← integral_const_mul]
      have hsub_ioc : Ioc xMm xMp ⊆ Ioi (0 : ℝ) := fun t ht => by show (0 : ℝ) < t; linarith only [hxMm0, ht.1]
      have hi_ioc : IntegrableOn (fun t => gw a xMp * |u t * u1 t|) (Ioc xMm xMp) :=
        ((continuousOn_const.mul ((hcu.mul hcu1).abs.mono hsub')).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have h2 := setIntegral_mono_on hi_ioc (hi_abs.mono_set hsub_ioc) measurableSet_Ioc fun t ht => by
        have := mul_le_mul_of_nonneg_left (hgw_min t ⟨ht.1.le, ht.2⟩) (abs_nonneg (u t * u1 t))
        linarith only [this]
      exact h2.trans (setIntegral_mono_set hi_abs
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t _ => mul_nonneg (abs_nonneg _) (gw_pos a t).le))
        (Eventually.of_forall hsub_ioc))
    have h2 := h1.trans hcs_all
    rw [div_eq_mul_inv, one_mul, mul_assoc]; rwa [le_inv_mul_iff₀ hgw_pos]
  -- Integral of `u^2` over `[xMm, xMp]`
  have hu2_strip : ∫ t in xMm..xMp, u t ^ 2 ≤ (1 / gw a xMp) * xNorm a u ^ 2 := by
    have h1 : gw a xMp * ∫ t in xMm..xMp, u t ^ 2 ≤ ∫ t in Ioi (0 : ℝ), u t ^ 2 * gw a t := by
      rw [intervalIntegral.integral_of_le hxl.le, ← integral_const_mul]
      have hsub_ioc : Ioc xMm xMp ⊆ Ioi (0 : ℝ) := fun t ht => by show (0 : ℝ) < t; linarith only [hxMm0, ht.1]
      have hi_ioc : IntegrableOn (fun t => gw a xMp * u t ^ 2) (Ioc xMm xMp) :=
        ((continuousOn_const.mul ((hcu.pow 2).mono hsub')).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have h2 := setIntegral_mono_on hi_ioc (hi_u.mono_set hsub_ioc) measurableSet_Ioc fun t ht => by
        have := mul_le_mul_of_nonneg_left (hgw_min t ⟨ht.1.le, ht.2⟩) (sq_nonneg (u t))
        linarith only [this]
      exact h2.trans (setIntegral_mono_set hi_u
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t _ => mul_nonneg (sq_nonneg _) (gw_pos a t).le))
        (Eventually.of_forall hsub_ioc))
    have hsq : xNorm a u ^ 2 = ∫ t in Ioi (0 : ℝ), u t ^ 2 * gw a t := by
      unfold xNorm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (gw_pos a t).le)]
    rw [← hsq] at h1; rw [div_eq_mul_inv, one_mul]; rwa [le_inv_mul_iff₀ hgw_pos]
  -- Pointwise FTC from any `x0 ∈ [xMm, xMp]` to `x`, then integrate in `x0`
  intro x hx
  have hdiff : ∀ x0 ∈ Icc xMm xMp, u x ^ 2 ≤ u x0 ^ 2 + 2 * ∫ t in xMm..xMp, |u t * u1 t| := fun x0 hx0 => by
    have hftc : ∫ t in x0..x, 2 * u t * u1 t = u x ^ 2 - u x0 ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u t ^ 2) ?_ ?_
      · intro t ht
        have ht0 : 0 ≤ t := by
          rcases le_total x0 x with h | h
          · rw [uIcc_of_le h] at ht; linarith only [hxMm0, hx0.1, ht.1]
          · rw [uIcc_of_ge h] at ht; linarith only [hxMm0, hx.1, ht.1]
        convert (hu1 t ht0).pow 2 using 1; ring
      · apply ContinuousOn.intervalIntegrable
        refine ((continuousOn_const.mul hcu).mul hcu1).mono fun t ht => ?_
        show (0 : ℝ) ≤ t
        rcases le_total x0 x with h | h
        · rw [uIcc_of_le h] at ht; linarith only [hxMm0, hx0.1, ht.1]
        · rw [uIcc_of_ge h] at ht; linarith only [hxMm0, hx.1, ht.1]
    have habs : |u x ^ 2 - u x0 ^ 2| ≤ 2 * ∫ t in xMm..xMp, |u t * u1 t| := by
      rw [← hftc]
      have hc2 : ContinuousOn (fun t => |u t * u1 t|) (Icc xMm xMp) := ((hcu.mul hcu1).abs).mono hsub'
      rcases le_total x0 x with h | h
      · calc |∫ t in x0..x, 2 * u t * u1 t|
            ≤ ∫ t in x0..x, |2 * u t * u1 t| := intervalIntegral.abs_integral_le_integral_abs h
          _ = 2 * ∫ t in x0..x, |u t * u1 t| := by
              have e : (fun t => |2 * u t * u1 t|) = fun t => 2 * |u t * u1 t| := funext fun t => by
                rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              rw [e, intervalIntegral.integral_const_mul]
          _ ≤ 2 * ∫ t in xMm..xMp, |u t * u1 t| := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le hxl.le]
              exact setIntegral_mono_set (hc2.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
                (ae_of_all _ fun _ => abs_nonneg _)
                (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx0.1 ht.1, ht.2.trans hx.2⟩)
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ t in x..x0, 2 * u t * u1 t|
            ≤ ∫ t in x..x0, |2 * u t * u1 t| := intervalIntegral.abs_integral_le_integral_abs h
          _ = 2 * ∫ t in x..x0, |u t * u1 t| := by
              have e : (fun t => |2 * u t * u1 t|) = fun t => 2 * |u t * u1 t| := funext fun t => by
                rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              rw [e, intervalIntegral.integral_const_mul]
          _ ≤ 2 * ∫ t in xMm..xMp, |u t * u1 t| := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le hxl.le]
              exact setIntegral_mono_set (hc2.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
                (ae_of_all _ fun _ => abs_nonneg _)
                (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, ht.2.trans hx0.2⟩)
    linarith only [(abs_le.mp habs).2]
  have hint_x0 : (xMp - xMm) * u x ^ 2 ≤
      (∫ x0 in xMm..xMp, u x0 ^ 2) + (xMp - xMm) * (2 * ∫ t in xMm..xMp, |u t * u1 t|) := by
    have hiu2_int : IntervalIntegrable (fun x0 => u x0 ^ 2) volume xMm xMp :=
      ((hcu.pow 2).mono hsub').intervalIntegrable_of_Icc hxl.le
    have h1 := intervalIntegral.integral_mono_on hxl.le intervalIntegrable_const
      (hiu2_int.add intervalIntegrable_const) hdiff
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hiu2_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1
  have hlen_pos : 0 < xMp - xMm := sub_pos.mpr hxl
  have hdiv : u x ^ 2 ≤ ((∫ x0 in xMm..xMp, u x0 ^ 2) +
      (xMp - xMm) * (2 * ∫ t in xMm..xMp, |u t * u1 t|)) / (xMp - xMm) :=
    (le_div_iff₀' hlen_pos).mpr hint_x0
  have hdiv_eq : ((∫ x0 in xMm..xMp, u x0 ^ 2) + (xMp - xMm) * (2 * ∫ t in xMm..xMp, |u t * u1 t|)) / (xMp - xMm) =
      (∫ x0 in xMm..xMp, u x0 ^ 2) / (xMp - xMm) + 2 * ∫ t in xMm..xMp, |u t * u1 t| := by
    field_simp [hlen_pos.ne']
  rw [hdiv_eq] at hdiv
  have hA : (∫ x0 in xMm..xMp, u x0 ^ 2) / (xMp - xMm) ≤ (1 / ((xMp - xMm) * gw a xMp)) * xNorm a u ^ 2 := by
    calc (∫ x0 in xMm..xMp, u x0 ^ 2) / (xMp - xMm)
        ≤ ((1 / gw a xMp) * xNorm a u ^ 2) / (xMp - xMm) := div_le_div_of_nonneg_right hu2_strip hlen_pos.le
      _ = (1 / ((xMp - xMm) * gw a xMp)) * xNorm a u ^ 2 := by field_simp [hlen_pos.ne', hgw_pos.ne']
  have hB : 2 * ∫ t in xMm..xMp, |u t * u1 t| ≤ (2 / gw a xMp) * xNorm a u * xNorm a u1 := by
    calc 2 * ∫ t in xMm..xMp, |u t * u1 t|
        ≤ 2 * ((1 / gw a xMp) * xNorm a u * xNorm a u1) := mul_le_mul_of_nonneg_left hcs_strip (by norm_num)
      _ = (2 / gw a xMp) * xNorm a u * xNorm a u1 := by ring
  linarith only [hdiv, hA, hB]

set_option maxHeartbeats 800000 in
/-- **Observation norm of the reference scaling column `F_a`**: `‖F_a‖_{Y₀} ≤ N(a) * P`, proved
directly from `ProfileHypH1_H9` + `cold_E_f_bound_M` + `hot_f_sqrtE_bound` (zero `Need.*`). -/
lemma refFa_y0FnNorm_le {ν β a P M Cf cf ηh Np_val : ℝ}
    (ha1 : 1 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hM10 : 10 ≤ M)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hNp_pos : 0 < Np_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hηh_logP : |ηh| ≤ Real.log P) (hM_cf : 20 / cf + 2 ≤ M)
    (hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hstrip_small : a * (M * Real.log P + |innerC0|) ≤ P / 2)
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hxMm_lo : 1 / 2 ≤ cutPoint (-M) P) (hxMp_2 : cutPoint M P ≤ 2)
    (hcold_sqrtE : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P), √(profEvalE ν β x) ≤ P ^ (-6 : ℝ))
    (hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ P ^ (-6 : ℝ))
    (hhot_Fa : ∀ x ≥ cutPoint M P, |refFaU ν β x| ≤ 5 * P * profF ν β x)
    (hEc : ContinuousOn (profEvalE ν β) (Ici 0)) (hf'c : ContinuousOn (profF' ν β) (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_global : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → profF ν β x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH9_all : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ Np_val * P * (1 + x)) :
    y0FnNorm a P M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤
      (4 * Np_val + 20 * Np_val * √(M * a * Np_val) + 10) * P := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  set xMm := cutPoint (-M) P
  set xMp := cutPoint M P
  set E := profEvalE ν β
  have hstrip_eq : stripSet P M = Icc xMm xMp := stripSet_eq_Icc hP0 (by linarith only [hxMm_lo])
  -- Strip sup bound: `stripSupFn ≤ 3 * Np_val * P`
  have hsup_le : stripSupFn P M (refFaU ν β) (refFaV ν β) ≤ 3 * Np_val * P := by
    unfold stripSupFn
    have hne : ((fun x => max |refFaU ν β x| |refFaV ν β x|) '' stripSet P M).Nonempty := by
      rw [hstrip_eq]; exact ⟨_, ⟨xMm, left_mem_Icc.mpr (cutPoint_mono hP1 (by linarith only [hM10])), rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    rw [hstrip_eq] at hx
    have hx0 : 0 ≤ x := by linarith only [hxMm_lo, hx.1]
    have h1 := hH9_all x hx0
    have h1x : 1 + x ≤ 3 := by linarith only [hx.2, hxMp_2]
    have h2 : |refFaU ν β x| + |refFaV ν β x| ≤ 3 * Np_val * P := by
      have h3 := mul_le_mul_of_nonneg_left h1x (show 0 ≤ Np_val * P by positivity)
      linarith only [h1, h3]
    exact max_le (by linarith only [h2, abs_nonneg (refFaV ν β x)]) (by linarith only [h2, abs_nonneg (refFaU ν β x)])
  -- `xNorm a (√E * refFaU) ≤ (18 * Np_val * √(M * a * Np_val) + 10) * P`
  have hstrip_Eint : ∫ x in Icc xMm xMp, E x * gw a x ≤ 36 * M * a * Np_val := by
    have hgw_m := (gw_strip_equiv ha0 hP0 (by linarith only [hM10]) hlogP0.le (by linarith only [hxMm_lo]) hxMp_2 hstrip_small).1
    have hci : IntegrableOn (fun x => E x * gw a x) (Icc xMm xMp) :=
      ((hEc.mono fun x hx => by show (0 : ℝ) ≤ x; linarith only [hxMm_lo, hx.1]).mul
        (continuous_gw a).continuousOn).integrableOn_compact isCompact_Icc
    have hci_const : IntegrableOn (fun _ : ℝ => 18 * P * Np_val) (Icc xMm xMp) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h1 := setIntegral_mono_on hci hci_const measurableSet_Icc fun x hx => by
      have hgw_anti : gw a x ≤ gw a xMm := by
        unfold gw; apply Real.exp_le_exp.mpr
        have : xMm ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith only [hxMm_lo]) hx.1 2
        nlinarith only [ha0, this]
      have hgw_le : gw a x ≤ 3 * (Np_val / P) :=
        hgw_anti.trans (hgw_m.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hP0).mpr (by linarith only [hH1_hi])) (by norm_num)))
      calc E x * gw a x ≤ (6 * P ^ 2) * (3 * (Np_val / P)) :=
            mul_le_mul (hE_global x (by linarith only [hxMm_lo, hx.1])) hgw_le (gw_pos a x).le (by positivity)
        _ = 18 * P * Np_val := by field_simp [hP0.ne']; ring
    have hxle : xMm ≤ xMp := cutPoint_mono hP1 (by linarith only [hM10])
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxle), smul_eq_mul] at h1
    have hlen : xMp - xMm = 2 * M * Real.log P / P := by unfold xMp xMm cutPoint; ring
    rw [hlen] at h1
    have h2 : 2 * M * Real.log P / P * (18 * P * Np_val) = 36 * M * Real.log P * Np_val := by
      field_simp [hP0.ne']; ring
    have h3 : 36 * M * Real.log P * Np_val ≤ 36 * M * a * Np_val := by
      have := mul_le_mul_of_nonneg_left hlogPa (show 0 ≤ 36 * M by positivity)
      exact mul_le_mul_of_nonneg_right this hNp_pos.le
    linarith only [h1, h2, h3]
  have hpt : ∀ x > 0, (√(E x) * refFaU ν β x) ^ 2 ≤
      (if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) +
      (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)) ^ 2 := fun x hx => by
    have hE0 := (hEf_pos x hx.le).2
    have hf0 := (hEf_pos x hx.le).1
    by_cases hmem : x ∈ Icc xMm xMp
    · simp only [hmem, ↓reduceIte, mul_pow, Real.sq_sqrt hE0.le]
      have h1 := hH9_all x hx.le
      have h2 : |refFaU ν β x| ≤ 3 * Np_val * P := by
        have h1x : 1 + x ≤ 3 := by linarith only [hmem.2, hxMp_2]
        have h3 := mul_le_mul_of_nonneg_left h1x (show 0 ≤ Np_val * P by positivity)
        linarith only [h1, h3, abs_nonneg (refFaV ν β x)]
      have h3 : refFaU ν β x ^ 2 ≤ (3 * Np_val * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h4 := mul_le_mul_of_nonneg_left h3 hE0.le
      have hnn : 0 ≤ (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)) ^ 2 := sq_nonneg _
      linarith only [h4, hnn]
    · simp only [hmem, ↓reduceIte, zero_add]
      have habs : |√(E x) * refFaU ν β x| ≤ 2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        by_cases hle : x ≤ xMm
        · have hsE := hcold_sqrtE x ⟨hx.le, hle⟩
          have h1 := hH9_all x hx.le
          have h1x : 1 + x ≤ 2 := by
            have : xMm ≤ 1 := by
              have h1' : -M * Real.log P - innerC0 ≤ 0 := by
                have := innerC0_bounds; nlinarith only [hM10, hlogP10, this.1]
              unfold xMm cutPoint; linarith only [div_nonpos_of_nonpos_of_nonneg h1' hP0.le]
            linarith only [hle, this]
          have h2 : |refFaU ν β x| ≤ 2 * Np_val * P := by
            have h3 := mul_le_mul_of_nonneg_left h1x (show 0 ≤ Np_val * P by positivity)
            linarith only [h1, h3, abs_nonneg (refFaV ν β x)]
          calc √(E x) * |refFaU ν β x| ≤ P ^ (-6 : ℝ) * (2 * Np_val * P) :=
                mul_le_mul hsE h2 (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
            _ = 2 * Np_val * (P ^ (-6 : ℝ) * P ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * Np_val * P ^ (-5 : ℝ) := by
                rw [← Real.rpow_add hP0, show (-6 : ℝ) + 1 = -5 by norm_num]
            _ ≤ 2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ) := by
                have : 0 ≤ 5 * P ^ (-5 : ℝ) := by positivity
                linarith only [this]
        · push Not at hle
          have hge : xMp ≤ x := by by_contra hlt; push Not at hlt; exact hmem ⟨hle.le, hlt.le⟩
          have hFa := hhot_Fa x hge
          have hsEf : √(E x) * profF ν β x ≤ P ^ (-6 : ℝ) := by
            by_cases hx2 : x ≤ 2
            · have hη_ge : M * Real.log P ≤ etaCoord P x := by
                unfold etaCoord
                have hge' : 1 + (M * Real.log P - innerC0) / P ≤ x := hge
                have h' : M * Real.log P - innerC0 ≤ (x - 1) * P :=
                  (div_le_iff₀ hP0).mp (by linarith only [hge'])
                linarith only [h', show (x - 1) * P = P * (x - 1) by ring]
              have hηh_le : ηh ≤ etaCoord P x := by
                have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ M by linarith only [hM10]) hlogP0.le
                linarith only [le_abs_self ηh, hηh_logP, h1, hη_ge, hlogP0]
              have hf3 := hH3a x hx.le hηh_le hx2
              have hsE3 : √(E x) ≤ 3 * P := by
                have h1' : E x ≤ (3 * P) ^ 2 := by nlinarith only [hE_global x hx.le, sq_nonneg P]
                exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by positivity))
              have hcf_exp : Real.exp (-(cf * (etaCoord P x - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-20 : ℝ) := by
                rw [Real.rpow_def_of_pos hP0, ← Real.exp_add, Real.exp_le_exp]
                have hcfM : 20 ≤ cf * M := by
                  have := mul_le_mul_of_nonneg_left hM_cf hcf.le
                  have e : cf * (20 / cf + 2) = 20 + 2 * cf := by field_simp [hcf.ne']
                  linarith only [this, e, hcf]
                have ha := mul_le_mul_of_nonneg_right hcfM hlogP0.le
                have hb := mul_le_mul_of_nonneg_left hη_ge hcf.le
                have hc := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
                nlinarith only [ha, hb, hc]
              calc √(E x) * profF ν β x ≤ (3 * P) * (Cf * (Real.exp (cf * |ηh|) * P ^ (-20 : ℝ))) :=
                    mul_le_mul hsE3 (hf3.trans (mul_le_mul_of_nonneg_left hcf_exp hCf.le)) hf0.le (by positivity)
                _ ≤ (6 * Cf * Real.exp (cf * |ηh|)) * P ^ (1 : ℝ) * P ^ (-20 : ℝ) := by
                    rw [Real.rpow_one]
                    have : 0 ≤ Cf * Real.exp (cf * |ηh|) * P * P ^ (-20 : ℝ) := by positivity
                    linarith only [this]
                _ ≤ P ^ (1 / 4 : ℝ) * P ^ (1 : ℝ) * P ^ (-20 : ℝ) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hCf_P14 (Real.rpow_nonneg hP0.le _))
                      (Real.rpow_nonneg hP0.le _)
                _ = P ^ (-75 / 4 : ℝ) := by
                    rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (1 / 4 : ℝ) + 1 + -20 = -75 / 4 by norm_num]
                _ ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
            · push Not at hx2; exact hhot_sqrtEf x hx2.le
          calc √(E x) * |refFaU ν β x| ≤ √(E x) * (5 * P * profF ν β x) :=
                mul_le_mul_of_nonneg_left hFa (Real.sqrt_nonneg _)
            _ = 5 * P * (√(E x) * profF ν β x) := by ring
            _ ≤ 5 * P ^ (1 : ℝ) * P ^ (-6 : ℝ) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hsEf (by positivity)
            _ = 5 * P ^ (-5 : ℝ) := by
                rw [mul_assoc, ← Real.rpow_add hP0, show (1 : ℝ) + -6 = -5 by norm_num]
            _ ≤ 2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ) := by
                have : 0 ≤ 2 * Np_val * P ^ (-5 : ℝ) := by positivity
                linarith only [this]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hgw_int : ∫ x in Ioi (0 : ℝ), gw a x ≤ 4 := by
    have h1 := (PolyGrowth.const 1).integrableOn ha0 continuousOn_const
    have hle : ∫ x in Ioi (0 : ℝ), gw a x ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      refine setIntegral_mono_on (h1.congr_fun (fun _ _ => one_mul _) measurableSet_Ioi)
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn measurableSet_Ioi fun x _ => by
        unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [ha1, sq_nonneg x]
    have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤
        ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num)) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [integral_gaussian (1 / 2 : ℝ)] at h2
    have hsq : √(Real.pi / (1 / 2 : ℝ)) ≤ 4 := by
      have h1' : Real.pi / (1 / 2 : ℝ) ≤ 16 := by linarith only [Real.pi_lt_four]
      exact (Real.sqrt_le_sqrt h1').trans_eq (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    exact (hle.trans h2).trans hsq
  have hxn_le : xNorm a (fun x => √(E x) * refFaU ν β x) ≤
      (20 * Np_val * √(M * a * Np_val) + 10 + Np_val) * P := by
    have hi_ind : IntegrableOn (fun x => (if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) * gw a x) (Ioi 0) := by
      have hconst : IntegrableOn (fun x => ((3 * Np_val * P) ^ 2 * (6 * P ^ 2)) * gw a x) (Ioi 0) :=
        (PolyGrowth.const _).integrableOn ha0 continuousOn_const
      refine hconst.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have hnn_ite : 0 ≤ if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0 := by
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (hEf_pos x hx0).2.le
          · exact le_rfl
        rw [Real.norm_of_nonneg (mul_nonneg hnn_ite (gw_pos a x).le)]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE_global x hx0) (sq_nonneg _)) (gw_pos a x).le
        · rw [zero_mul]; exact mul_nonneg (by positivity) (gw_pos a x).le))
      have h1 : AEStronglyMeasurable (fun x => if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) (volume.restrict (Ioi 0)) := by
        have : (fun x => if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) =
            (Icc xMm xMp).indicator (fun x => (3 * Np_val * P) ^ 2 * E x) := by funext x; by_cases h : x ∈ Icc xMm xMp <;> simp [h]
        rw [this]; exact ((hEc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.const_mul _).indicator measurableSet_Icc
      exact h1.mul (continuous_gw a).aestronglyMeasurable
    have hi_c : IntegrableOn (fun x => (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)) ^ 2 * gw a x) (Ioi 0) :=
      (PolyGrowth.const _).integrableOn ha0 continuousOn_const
    have hi_lhs : IntegrableOn (fun x => (√(E x) * refFaU ν β x) ^ 2 * gw a x) (Ioi 0) := by
      have pFa : PolyGrowth (refFaU ν β) := ⟨Np_val * P, 1, fun x hx => by
        rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_all x hx)⟩
      have pE : PolyGrowth E := ⟨6 * P ^ 2, 0, fun x hx => by
        rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
      have hcFa : ContinuousOn (refFaU ν β) (Ici 0) := (continuousOn_id.mul hf'c).neg
      exact (pE.mul (pFa.pow 2)).integrableOn ha0 (hEc.mul (hcFa.pow 2)) |>.congr_fun (fun x hx => by
        rw [mul_pow, Real.sq_sqrt (hEf_pos x hx.le).2.le]) measurableSet_Ioi
    have hi_rhs : IntegrableOn (fun x => (if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) * gw a x +
        (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)) ^ 2 * gw a x) (Ioi 0) := hi_ind.add hi_c
    have hint := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi fun x hx => by
      have := mul_le_mul_of_nonneg_right (hpt x hx) (gw_pos a x).le
      linarith only [this]
    rw [integral_add hi_ind hi_c, integral_const_mul] at hint
    have hind_le : ∫ x in Ioi (0 : ℝ), (if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) * gw a x ≤
        (3 * Np_val * P) ^ 2 * (36 * M * a * Np_val) := by
      have hsub : Icc xMm xMp ⊆ Ioi (0 : ℝ) := fun x hx => by show (0 : ℝ) < x; linarith only [hxMm_lo, hx.1]
      have heq : (fun x => (if x ∈ Icc xMm xMp then (3 * Np_val * P) ^ 2 * E x else 0) * gw a x) =
          (Icc xMm xMp).indicator (fun x => (3 * Np_val * P) ^ 2 * (E x * gw a x)) := by
        funext x; by_cases h : x ∈ Icc xMm xMp <;> simp [h, mul_assoc]
      rw [heq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hstrip_Eint (sq_nonneg _)
    have hP5' : P ^ (-5 : ℝ) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_zero P)
    have hc_le : (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)) ^ 2 * ∫ x in Ioi (0 : ℝ), gw a x ≤
        ((Np_val + 10) * P) ^ 2 := by
      have h1 : 2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ) ≤ (1 / 2) * ((Np_val + 10) * P) := by
        have hP2 : 2 * Np_val * P ^ (-5 : ℝ) ≤ (1 / 2) * Np_val * P := by
          have : 2 * P ^ (-5 : ℝ) ≤ (1 / 2) * P := by linarith only [hP5', hP1e8]
          have := mul_le_mul_of_nonneg_right this hNp_pos.le; linarith only [this]
        have hP52 : 5 * P ^ (-5 : ℝ) ≤ 5 * P := by linarith only [hP5', hP1e8]
        linarith only [hP2, hP52]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 := mul_le_mul_of_nonneg_left hgw_int (sq_nonneg (2 * Np_val * P ^ (-5 : ℝ) + 5 * P ^ (-5 : ℝ)))
      nlinarith only [h2, h3, sq_nonneg ((Np_val + 10) * P)]
    unfold xNorm
    rw [← Real.sqrt_sq (show 0 ≤ (20 * Np_val * √(M * a * Np_val) + 10 + Np_val) * P by positivity)]
    apply Real.sqrt_le_sqrt
    have h18 : (3 * Np_val * P) ^ 2 * (36 * M * a * Np_val) ≤ (20 * Np_val * √(M * a * Np_val) * P) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h324 : (324 : ℝ) * (Np_val ^ 2 * P ^ 2 * (M * a * Np_val)) ≤
          400 * (Np_val ^ 2 * P ^ 2 * (M * a * Np_val)) := by
        have : 0 ≤ Np_val ^ 2 * P ^ 2 * (M * a * Np_val) := by positivity
        linarith only [this]
      linarith only [h324,
        show (3 * Np_val * P) ^ 2 * (36 * M * a * Np_val) = 324 * (Np_val ^ 2 * P ^ 2 * (M * a * Np_val)) by ring,
        show 20 ^ 2 * Np_val ^ 2 * (M * a * Np_val) * P ^ 2 = 400 * (Np_val ^ 2 * P ^ 2 * (M * a * Np_val)) by ring]
    have hnn1 : 0 ≤ 20 * Np_val * √(M * a * Np_val) * P := by positivity
    have hnn2 : 0 ≤ (Np_val + 10) * P := by positivity
    have hsq_add : (20 * Np_val * √(M * a * Np_val) * P) ^ 2 + ((Np_val + 10) * P) ^ 2 ≤
        ((20 * Np_val * √(M * a * Np_val) + 10 + Np_val) * P) ^ 2 := by
      have e : (20 * Np_val * √(M * a * Np_val) + 10 + Np_val) * P =
          20 * Np_val * √(M * a * Np_val) * P + (Np_val + 10) * P := by ring
      rw [e]; nlinarith only [mul_nonneg hnn1 hnn2]
    linarith only [hint, hind_le, hc_le, h18, hsq_add]
  unfold y0FnNorm
  have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_zero a)
  have h2 : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * refFaU ν β x) ≤
      1 * xNorm a (fun x => √(E x) * refFaU ν β x) :=
    mul_le_mul_of_nonneg_right ha14 (Real.sqrt_nonneg _)
  linarith only [hsup_le, h2, hxn_le]

/-- Monotonicity of `IsPrepFinite` and `prepFnNorm` in the hot cut `K₁ ≤ K₂`. -/
lemma isPrepFinite_mono_K {P J K₁ K₂ : ℝ} {gu gv : ℝ → ℝ}
    (hP1 : 1 ≤ P) (hK : K₁ ≤ K₂) (hf : IsPrepFinite P J K₁ gu gv) :
    IsPrepFinite P J K₂ gu gv :=
  ⟨hf.1, hf.2.imp fun _ hM x hx => hM x ((cutPoint_mono hP1 hK).trans hx)⟩

lemma prepFnNorm_mono_K {a P H J K₁ K₂ : ℝ} {gu gv : ℝ → ℝ}
    (hP0 : 0 < P) (hP1 : 1 ≤ P) (hK : K₁ ≤ K₂) (hf : IsPrepFinite P J K₁ gu gv) :
    prepFnNorm a P H J K₂ gu gv ≤ prepFnNorm a P H J K₁ gu gv := by
  unfold prepFnNorm prepNorm
  have hcut : cutPoint K₁ P ≤ cutPoint K₂ P := cutPoint_mono hP1 hK
  have hne : ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₂ P)).Nonempty :=
    ⟨_, ⟨cutPoint K₂ P, self_mem_Ici, rfl⟩⟩
  obtain ⟨M₂, hM₂⟩ := hf.2
  have hbdd : BddAbove ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₁ P)) :=
    ⟨M₂, by rintro _ ⟨x, hx, rfl⟩; exact hM₂ x hx⟩
  have hsup : sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₂ P)) ≤
      sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₁ P)) :=
    csSup_le_csSup hbdd hne (Set.image_mono (Ici_subset_Ici.mpr hcut))
  have hmul : P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₂ P)) ≤
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₁ P)) :=
    mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP0.le H)
  change _ + _ + P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₂ P)) ≤
    _ + _ + P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K₁ P))
  linarith only [hmul]

/-- Homogeneity of `S.augYNormWithDeriv C.M` under complex scalar multiplication when `U.1 ∈ pairFormDomain`. -/
lemma augYNormWithDeriv_smul {ν β a M : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hP0 : 0 < refP ν β)
    (hstrip_ne : (R10.obsStrip (refP ν β) M).Nonempty)
    (c : ℂ) (out : AugSpace a) (kDeriv : ℂ) (hfd : R10.pairFormDomain D.ha out.1) :
    S.augYNormWithDeriv M (c • out) (c * kDeriv) =
      ‖c‖ * S.augYNormWithDeriv M out kDeriv := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm R10.y0Norm
  have hfd_c : R10.pairFormDomain D.ha (c • out.1) :=
    ⟨smul_mem_formDomain D.ha c hfd.1, smul_mem_formDomain D.ha c hfd.2⟩
  have hsup : R10.stripSup D.ha (refP ν β) M (c • out.1) = ‖c‖ * R10.stripSup D.ha (refP ν β) M out.1 := by
    unfold R10.stripSup
    have himg : ((fun x => ‖(ouRep D.ha (c • out.1).1 x, ouRep D.ha (c • out.1).2 x)‖) ''
          R10.obsStrip (refP ν β) M) =
        (fun r => ‖c‖ * r) '' ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) ''
          R10.obsStrip (refP ν β) M) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
      · change ‖c‖ * ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖ =
            ‖(ouRep D.ha (c • out.1.1) x, ouRep D.ha (c • out.1.2) x)‖
        rw [ouRep_smul_of_mem D.ha c hfd.1 hfd_c.1 hx.1, ouRep_smul_of_mem D.ha c hfd.2 hfd_c.2 hx.1,
          Prod.norm_def, Prod.norm_def, norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg c)]
      · change ‖(ouRep D.ha (c • out.1.1) x, ouRep D.ha (c • out.1.2) x)‖ =
            ‖c‖ * ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖
        rw [ouRep_smul_of_mem D.ha c hfd.1 hfd_c.1 hx.1, ouRep_smul_of_mem D.ha c hfd.2 hfd_c.2 hx.1,
          Prod.norm_def, Prod.norm_def, norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg c)]
    rw [himg]
    have hne : ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) '' R10.obsStrip (refP ν β) M).Nonempty :=
      hstrip_ne.image _
    have hbdd : BddAbove ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) '' R10.obsStrip (refP ν β) M) := by
      have hsub : R10.obsStrip (refP ν β) M ⊆ Icc (max 0 (cutPoint (-M) (refP ν β))) (max 0 (cutPoint M (refP ν β))) := by
        intro x hx; simp only [R10.obsStrip, Set.mem_ofPred_eq, mem_Icc] at hx ⊢
        obtain ⟨h1, h2⟩ := abs_le.mp hx.2
        have hlo : cutPoint (-M) (refP ν β) ≤ x := by
          unfold cutPoint; rw [neg_mul]
          have h' : (-(M * Real.log (refP ν β)) - innerC0) / refP ν β ≤ x - 1 :=
            (div_le_iff₀ hP0).mpr (by linarith only [h1, show (x - 1) * refP ν β = refP ν β * (x - 1) by ring])
          linarith only [h']
        have hhi : x ≤ cutPoint M (refP ν β) := by
          unfold cutPoint
          have h' : x - 1 ≤ (M * Real.log (refP ν β) - innerC0) / refP ν β :=
            (le_div_iff₀ hP0).mpr (by linarith only [h2, show (x - 1) * refP ν β = refP ν β * (x - 1) by ring])
          linarith only [h']
        exact ⟨max_le hx.1 hlo, le_max_of_le_right hhi⟩
      have hc : ContinuousOn (fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) (Ici 0) :=
        ((ouRep_spec D.ha hfd.1).1.prodMk (ouRep_spec D.ha hfd.2).1).norm
      exact ((isCompact_Icc.image_of_continuousOn
        (hc.mono fun x hx => le_trans (le_max_left _ _) hx.1)).bddAbove).mono (Set.image_mono hsub)
    by_cases hc0 : c = 0
    · subst hc0; simp only [norm_zero, zero_mul]
      obtain ⟨r0, hr0⟩ := hne
      have h0 : (fun _ : ℝ => (0 : ℝ)) '' ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) ''
          R10.obsStrip (refP ν β) M) = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy => ⟨r0, hr0, hy.symm⟩⟩
      rw [h0, csSup_singleton]
    · exact ((OrderIso.mulLeft₀ ‖c‖ (norm_pos_iff.mpr hc0)).map_csSup' hne hbdd).symm
  have hSE : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (c • out.1).1‖ =
      ‖c‖ * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) out.1.1‖ := by
    change ‖D.prof.SE.op (c • out.1.1)‖ = _; rw [map_smul, norm_smul]
  change (R10.stripSup D.ha (refP ν β) M (c • out.1) +
      a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (c • out.1).1‖) +
      ‖c * out.2‖ + ‖c * kDeriv‖ = _
  rw [hsup, hSE, norm_mul, norm_mul]; ring

/-- Real-part comparison for `y0FnNorm`: for any `U ∈ pairFormDomain D.ha`, the real part of its
canonical representative satisfies `y0FnNorm a P M E (Re U.1) (Re U.2) ≤ R10.y0Norm D.ha D.prof P M U`. -/
lemma y0FnNorm_ouRep_re_le {ν β a P M : ℝ} {D : ProfileCoupledData ν β a}
    (hP0 : 0 < P) (hstrip_ne : (R10.obsStrip P M).Nonempty)
    {U : H2Space a} (hU : R10.pairFormDomain D.ha U) :
    y0FnNorm a P M (profEvalE ν β)
        (fun x => (ouRep D.ha U.1 |x|).re) (fun x => (ouRep D.ha U.2 |x|).re) ≤
      R10.y0Norm D.ha D.prof P M U := by
  unfold y0FnNorm R10.y0Norm
  have hsup : stripSupFn P M (fun x => (ouRep D.ha U.1 |x|).re) (fun x => (ouRep D.ha U.2 |x|).re) ≤
      R10.stripSup D.ha P M U := by
    unfold stripSupFn R10.stripSup
    have hbdd : BddAbove ((fun x => ‖(ouRep D.ha U.1 x, ouRep D.ha U.2 x)‖) '' R10.obsStrip P M) := by
      have hsub : R10.obsStrip P M ⊆ Icc (max 0 (cutPoint (-M) P)) (max 0 (cutPoint M P)) := by
        intro x hx; simp only [R10.obsStrip, Set.mem_ofPred_eq, mem_Icc] at hx ⊢
        obtain ⟨h1, h2⟩ := abs_le.mp hx.2
        have hlo : cutPoint (-M) P ≤ x := by
          unfold cutPoint; rw [neg_mul]
          have h' : (-(M * Real.log P) - innerC0) / P ≤ x - 1 :=
            (div_le_iff₀ hP0).mpr (by linarith only [h1, show (x - 1) * P = P * (x - 1) by ring])
          linarith only [h']
        have hhi : x ≤ cutPoint M P := by
          unfold cutPoint
          have h' : x - 1 ≤ (M * Real.log P - innerC0) / P :=
            (le_div_iff₀ hP0).mpr (by linarith only [h2, show (x - 1) * P = P * (x - 1) by ring])
          linarith only [h']
        exact ⟨max_le hx.1 hlo, le_max_of_le_right hhi⟩
      have hc : ContinuousOn (fun x => ‖(ouRep D.ha U.1 x, ouRep D.ha U.2 x)‖) (Ici 0) :=
        ((ouRep_spec D.ha hU.1).1.prodMk (ouRep_spec D.ha hU.2).1).norm
      exact ((isCompact_Icc.image_of_continuousOn
        (hc.mono fun x hx => le_trans (le_max_left _ _) hx.1)).bddAbove).mono (Set.image_mono hsub)
    have hne : ((fun x => max |(ouRep D.ha U.1 |x|).re| |(ouRep D.ha U.2 |x|).re|) '' stripSet P M).Nonempty := by
      obtain ⟨x, hx⟩ := hstrip_ne; exact ⟨_, ⟨x, hx, rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have hmem : x ∈ R10.obsStrip P M := hx
    have hle : max |(ouRep D.ha U.1 |x|).re| |(ouRep D.ha U.2 |x|).re| ≤
        ‖(ouRep D.ha U.1 x, ouRep D.ha U.2 x)‖ := by
      rw [abs_of_nonneg hx.1, Prod.norm_def]
      exact max_le_max (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    exact hle.trans (le_csSup hbdd ⟨x, hmem, rfl⟩)
  have hSE : xNorm a (fun x => √(profEvalE ν β x) * (ouRep D.ha U.1 |x|).re) ≤
      ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ := by
    have h1 := norm_sq_mulOp_ouRep D.ha D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound hU.1
    change ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 = _ at h1
    rw [integral_ouMeasure a] at h1
    have hi_norm : IntegrableOn (fun x => ouW a x • (√(D.prof.E x) ^ 2 * ‖ouRep D.ha U.1 x‖ ^ 2)) (Ioi 0) := by
      have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1))
      have hae1 := D.prof.SE.op_ae U.1
      have hae2 := (ouRep_spec D.ha hU.1).2.1
      have hcongr : Integrable (fun x => √(D.prof.E x) ^ 2 * ‖ouRep D.ha U.1 x‖ ^ 2) (ouMeasure a) :=
        hmem.congr ((hae1.and hae2).mono fun x ⟨h1', h2'⟩ => by
          change ‖((D.prof.SE.op U.1 : HSpace a) : ℝ → ℂ) x‖ ^ 2 = √(D.prof.E x) ^ 2 * ‖ouRep D.ha U.1 x‖ ^ 2
          rw [h1']; dsimp only; rw [h2', norm_mul, mul_pow]
          have hSEf : D.prof.SE.f x = √(D.prof.E x) := rfl
          rw [hSEf, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
      exact IntegrableOn.congr_fun hcongr' (fun x _ => by
        rw [ENNReal.toReal_ofReal (ouW_pos a x).le, smul_eq_mul, mul_comm]) measurableSet_Ioi
    have hmeas_re : AEStronglyMeasurable (fun x => (√(profEvalE ν β x) * (ouRep D.ha U.1 |x|).re) ^ 2 * gw a x)
        (volume.restrict (Ioi 0)) := by
      have hE_ae : AEStronglyMeasurable (fun x => √(profEvalE ν β x)) (volume.restrict (Ioi 0)) :=
        (D.prof.SE.meas.aestronglyMeasurable).congr ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun x hx => by
            show √(D.prof.E x) = √(profEvalE ν β x); rw [D.hE_eq, ← profEvalE_eq_profE hx.le]))
      have hre_c : ContinuousOn (fun x => (ouRep D.ha U.1 |x|).re) (Ioi 0) :=
        ((Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hU.1).1).mono Ioi_subset_Ici_self).congr
          fun x hx => by simp [abs_of_pos (mem_Ioi.mp hx)]
      exact (((hE_ae.mul (hre_c.aestronglyMeasurable measurableSet_Ioi)).pow 2).mul (continuous_gw a).aestronglyMeasurable)
    have hi_re : IntegrableOn (fun x => (√(profEvalE ν β x) * (ouRep D.ha U.1 |x|).re) ^ 2 * gw a x) (Ioi 0) :=
      hi_norm.mono' hmeas_re ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), abs_of_pos hx, smul_eq_mul, ouW_eq_gw]
        have hE : D.prof.E x = profEvalE ν β x := by rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
        rw [hE, mul_pow]
        have := mul_le_mul_of_nonneg_left (re_sq_le_norm_sq (ouRep D.ha U.1 x)) (sq_nonneg (√(profEvalE ν β x)))
        nlinarith only [mul_le_mul_of_nonneg_right this (gw_pos a x).le]))
    have hint : ∫ x in Ioi (0 : ℝ), (√(profEvalE ν β x) * (ouRep D.ha U.1 |x|).re) ^ 2 * gw a x ≤
        ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 := by
      rw [h1]
      exact setIntegral_mono_on hi_re hi_norm measurableSet_Ioi fun x hx => by
        rw [abs_of_pos hx, smul_eq_mul, ouW_eq_gw]
        change (√(profEvalE ν β x) * (ouRep D.ha U.1 x).re) ^ 2 * gw a x ≤
          gw a x * (√(D.prof.E x) ^ 2 * ‖ouRep D.ha U.1 x‖ ^ 2)
        have hE : D.prof.E x = profEvalE ν β x := by rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
        rw [hE, mul_pow]
        have := mul_le_mul_of_nonneg_left (re_sq_le_norm_sq (ouRep D.ha U.1 x)) (sq_nonneg (√(profEvalE ν β x)))
        nlinarith only [mul_le_mul_of_nonneg_right this (gw_pos a x).le]
    unfold xNorm
    exact (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact add_le_add hsup (mul_le_mul_of_nonneg_left hSE (Real.rpow_nonneg D.ha.le _))

/-- Action of `S.reducedRes j` on any other eigenmode `S.phi i` (`i ≠ j`):
`S.reducedRes j (S.phi i) = ((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ • (S.phi i)`. -/
lemma reducedRes_phi_of_ne {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j i : ModeIdx} (hji : j ≠ i) :
    S.reducedRes j (S.phi i : H2Space a) =
      (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • (S.phi i : H2Space a) := by
  have hrj : 0 < S.rad j := S.hrad_pos j
  have hri : 0 < S.rad i := S.hrad_pos i
  have hdisj := S.hdisj j i hji
  have hne_eig : (S.eig j : ℂ) - (S.eig i : ℂ) ≠ 0 := by
    intro h; have h0 : S.eig j - S.eig i = 0 := by exact_mod_cast h
    rw [h0, abs_zero] at hdisj; linarith only [hrj, hri, hdisj]
  have hout : S.rad j < ‖(S.eig i : ℂ) - (S.eig j : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith only [hri, hdisj]
  have hRc : ContinuousOn D.res (Metric.sphere (S.eig j : ℂ) (S.rad j)) :=
    D.hres_diff.continuousOn.mono (S.hcirc j)
  have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - (S.eig j : ℂ))⁻¹) (Metric.sphere (S.eig j : ℂ) (S.rad j)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ =>
      sub_ne_zero.mpr fun h => by
        dsimp only [id_eq] at h
        have h1 : dist ζ (S.eig j : ℂ) = S.rad j := Metric.mem_sphere.mp hζ
        rw [h, dist_self] at h1; linarith only [hrj, h1]
  have hpt : ∀ ζ ∈ Metric.sphere (S.eig j : ℂ) (S.rad j),
      (ζ - (S.eig j : ℂ))⁻¹ • D.res ζ (S.phi i : H2Space a) =
        (((S.eig j : ℂ) - (S.eig i : ℂ))⁻¹ * ((ζ - (S.eig j : ℂ))⁻¹ - (ζ - (S.eig i : ℂ))⁻¹)) •
          (S.phi i : H2Space a) := fun ζ hζ => by
    have hζi : ζ - (S.eig i : ℂ) ≠ 0 := by
      intro h; have heq : ζ = (S.eig i : ℂ) := sub_eq_zero.mp h
      rw [heq, Metric.mem_sphere, dist_eq_norm] at hζ
      linarith only [hout, hζ]
    have hζj : ζ - (S.eig j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h => by
        have h1 : dist ζ (S.eig j : ℂ) = S.rad j := Metric.mem_sphere.mp hζ
        rw [h, dist_self] at h1; linarith only [hrj, h1]
    have hl := D.hres.left ζ (S.hcirc j hζ) (S.phi i)
    rw [S.hphi_eig i, ← sub_smul, map_smul] at hl
    have hres_phi : D.res ζ (S.phi i : H2Space a) = (ζ - (S.eig i : ℂ))⁻¹ • (S.phi i : H2Space a) := by
      have := congrArg ((ζ - (S.eig i : ℂ))⁻¹ • ·) hl
      simpa [smul_smul, inv_mul_cancel₀ hζi] using this
    rw [hres_phi, smul_smul]
    congr 1; field_simp [hne_eig, hζj, hζi]; ring
  have hci_j : CircleIntegrable (fun ζ : ℂ => (ζ - (S.eig j : ℂ))⁻¹) (S.eig j : ℂ) (S.rad j) :=
    hinv_c.circleIntegrable hrj.le
  have hci_i : CircleIntegrable (fun ζ : ℂ => (ζ - (S.eig i : ℂ))⁻¹) (S.eig j : ℂ) (S.rad j) := by
    refine ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => ?_).circleIntegrable hrj.le
    intro h; have heq : ζ = (S.eig i : ℂ) := sub_eq_zero.mp h
    rw [heq, Metric.mem_sphere, dist_eq_norm] at hζ; linarith only [hout, hζ]
  unfold FiveModeData.reducedRes
  rw [smul_apply, cInt_apply (cInt_integrable hrj.le hRc hinv_c)]
  rw [circleIntegral.integral_congr hrj.le hpt, circleIntegral.integral_smul_const,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub hci_j hci_i,
    circleIntegral_sub_inv_in (by simpa only [dist_self] using hrj),
    circleIntegral_sub_inv_out hrj.le (by rwa [dist_eq_norm]), sub_zero, smul_smul]
  congr 1; rw [Complex.ofReal_sub]; field_simp [two_pi_I_ne, hne_eig]

/-- Decomposition `S.reducedRes j g = S.artRedInv' j g + ∑ i ∈ centralModes, ((λ_j - λ_i)⁻¹ - (λ_j + a)⁻¹) * ψ_i(g) • φ_i`. -/
lemma reducedRes_eq_artRedInv'_add_central {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ frameModes) (g : H2Space a) :
    S.reducedRes j g = S.artRedInv' j g +
      ∑ i ∈ centralModes,
        ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi i g) •
          (S.phi i : H2Space a) := by
  have hji_w : j ≠ .weak := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  have hji_a : j ≠ .amp := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  have hsplit : g = S.projComp g + S.projCentral g := by
    unfold FiveModeData.projComp; simp
  have hcent : S.projCentral g =
      S.psi .weak g • (S.phi .weak : H2Space a) + S.psi .amp g • (S.phi .amp : H2Space a) := by
    unfold FiveModeData.projCentral; rw [S.hcentral_split]
    simp only [add_apply, S.hpsi_riesz]
  have hSj_cent : S.reducedRes j (S.projCentral g) =
      (((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ * S.psi .weak g) • (S.phi .weak : H2Space a) +
      (((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ * S.psi .amp g) • (S.phi .amp : H2Space a) := by
    rw [hcent, map_add, map_smul, map_smul, reducedRes_phi_of_ne S hji_w, reducedRes_phi_of_ne S hji_a,
      smul_smul, smul_smul, mul_comm (S.psi .weak g), mul_comm (S.psi .amp g)]
  have hsum : (∑ i ∈ centralModes,
      ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi i g) •
        (S.phi i : H2Space a)) =
      ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) •
        (S.phi .weak : H2Space a) +
      ((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) •
        (S.phi .amp : H2Space a) := by
    unfold centralModes; rw [Finset.sum_pair (by decide)]
  conv_lhs => rw [hsplit]
  rw [map_add, hSj_cent, hsum]
  unfold FiveModeData.artRedInv'
  simp only [add_apply, mul_apply_eq_comp, smul_apply]
  rw [hcent, smul_add, smul_smul, smul_smul]
  simp only [sub_mul, sub_smul]
  abel

/-- Weighted `X²` norm of a frame eigenfunction `‖(1 + x) φ_j‖_{X²} ≤ N * √P * |c_j|` directly from
`(uc8:pin2)` and `(uc8:hotsharp)` (without needing `frame_D_bound` on `φ_j`). -/
lemma phi_frame_weighted_norm {a P H Npin ϖj cj : ℝ} {u v : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hP_ea : P ≤ Real.exp a)
    (hH1 : 1 ≤ H) (hNpin : 1 ≤ Npin) (hϖj : 1 ≤ ϖj) (hϖj_P : ϖj ≤ Npin * P)
    (hcu : ContinuousOn u (Ici 0)) (hcv : ContinuousOn v (Ici 0))
    (hpin2 : x2Norm a u v ≤ Npin * √P * |cj|)
    (hhot : ∀ x ≥ 2, |u x| ≤ P ^ (1 - H) * |cj| * (1 + x) ∧ |v x| ≤ Npin * ϖj * |cj| * (1 + x)) :
    x2Norm a (fun x => (1 + x) * u x) (fun x => (1 + x) * v x) ≤
      (3 * Npin + 40 * Npin ^ 2) * √P * |cj| := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP1H : P ^ (1 - H) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH1])).trans_eq (Real.rpow_zero P)
  have htail := gaussian_poly_tail_bound (a := a) (R := 2) (k := 4)
    (by norm_num; linarith only [ha5]) (by norm_num)
  have hexp_P2 : gw a 2 ≤ P ^ (-2 : ℝ) := by
    unfold gw
    rw [show -(a * (2 : ℝ) ^ 2) / 2 = -2 * a by ring, Real.rpow_def_of_pos hP0, Real.exp_le_exp]
    have hlogP : Real.log P ≤ a := by
      have := Real.log_le_log hP0 hP_ea; rwa [Real.log_exp] at this
    linarith only [hlogP]
  have htail_bd : ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw a x ≤ 512 * P ^ (-2 : ℝ) := by
    calc ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw a x
        ≤ 2 ^ (4 + 1) * (2 : ℝ) ^ 4 * gw a 2 := htail
      _ = 512 * gw a 2 := by norm_num
      _ ≤ 512 * P ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hexp_P2 (by norm_num)
  have hpt : ∀ x > 0, (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x ≤
      9 * ((u x ^ 2 + v x ^ 2) * gw a x) +
      (if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0) := fun x hx => by
    by_cases hx2 : x ≤ 2
    · have hnot : ¬ (2 : ℝ) < x := not_lt.mpr hx2
      simp only [hnot, ↓reduceIte, add_zero]
      have h1 : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx, hx2]
      have h2 : ((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2 = (1 + x) ^ 2 * (u x ^ 2 + v x ^ 2) := by ring
      rw [h2]; nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg (u x)) (sq_nonneg (v x)))) (gw_pos a x).le]
    · push Not at hx2; simp only [hx2, ↓reduceIte]
      obtain ⟨hu, hv⟩ := hhot x hx2.le
      have hu' : |u x| ≤ Npin * ϖj * |cj| * (1 + x) := by
        have h1 : P ^ (1 - H) ≤ Npin * ϖj := by nlinarith only [hP1H, hNpin, hϖj]
        exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg cj)) (by linarith only [hx2]))
      have hu2 : ((1 + x) * u x) ^ 2 ≤ (Npin * ϖj * |cj|) ^ 2 * (1 + x) ^ 4 := by
        have h1 : |(1 + x) * u x| ≤ Npin * ϖj * |cj| * (1 + x) ^ 2 := by
          rw [abs_mul, abs_of_pos (by linarith only [hx2])]
          have := mul_le_mul_of_nonneg_left hu' (by linarith only [hx2] : (0 : ℝ) ≤ 1 + x)
          linarith only [this, show (1 + x) * (Npin * ϖj * |cj| * (1 + x)) = Npin * ϖj * |cj| * (1 + x) ^ 2 by ring]
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
      have hv2 : ((1 + x) * v x) ^ 2 ≤ (Npin * ϖj * |cj|) ^ 2 * (1 + x) ^ 4 := by
        have h1 : |(1 + x) * v x| ≤ Npin * ϖj * |cj| * (1 + x) ^ 2 := by
          rw [abs_mul, abs_of_pos (by linarith only [hx2])]
          have := mul_le_mul_of_nonneg_left hv (by linarith only [hx2] : (0 : ℝ) ≤ 1 + x)
          linarith only [this, show (1 + x) * (Npin * ϖj * |cj| * (1 + x)) = Npin * ϖj * |cj| * (1 + x) ^ 2 by ring]
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
      have hnn : 0 ≤ 9 * ((u x ^ 2 + v x ^ 2) * gw a x) := mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
      have hsum := mul_le_mul_of_nonneg_right (add_le_add hu2 hv2) (gw_pos a x).le
      linarith only [hsum, hnn]
  have puv : PolyGrowth (fun x => u x ^ 2 + v x ^ 2) := by
    have hcont : ContinuousOn (fun x => |u x| + |v x|) (Icc 0 2) := (hcu.abs.add hcv.abs).mono fun _ h => h.1
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    set C0 := max (max M0 1) (Npin * ϖj * |cj| + 1)
    have pu : PolyGrowth u := ⟨C0, 1, fun x hx => by
      rw [pow_one]
      by_cases hx2 : x ≤ 2
      · have h1 : |u x| + |v x| ≤ M0 := hM0 ⟨x, ⟨hx, hx2⟩, rfl⟩
        have h2 : |u x| ≤ C0 := le_trans (by linarith only [h1, abs_nonneg (v x)]) (le_trans (le_max_left _ _) (le_max_left _ _))
        nlinarith only [h2, hx, show 0 ≤ C0 by positivity]
      · push Not at hx2
        have h1 := (hhot x hx2.le).1
        have h2 : P ^ (1 - H) * |cj| ≤ C0 := by
          have : P ^ (1 - H) ≤ Npin * ϖj := by nlinarith only [hP1H, hNpin, hϖj]
          exact (mul_le_mul_of_nonneg_right this (abs_nonneg cj)).trans (le_trans (by linarith) (le_max_right _ _))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hx]))⟩
    have pv : PolyGrowth v := ⟨C0, 1, fun x hx => by
      rw [pow_one]
      by_cases hx2 : x ≤ 2
      · have h1 : |u x| + |v x| ≤ M0 := hM0 ⟨x, ⟨hx, hx2⟩, rfl⟩
        have h2 : |v x| ≤ C0 := le_trans (by linarith only [h1, abs_nonneg (u x)]) (le_trans (le_max_left _ _) (le_max_left _ _))
        nlinarith only [h2, hx, show 0 ≤ C0 by positivity]
      · push Not at hx2
        have h1 := (hhot x hx2.le).2
        have h2 : Npin * ϖj * |cj| ≤ C0 := le_trans (by linarith) (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hx]))⟩
    exact (pu.pow 2).add (pv.pow 2)
  have hi_uv : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    puv.integrableOn ha0 ((hcu.pow 2).add (hcv.pow 2))
  have hi_tail : IntegrableOn (fun x => (if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0)) (Ioi 0) := by
    have hfull : IntegrableOn (fun x => 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
      (((PolyGrowth.const 1).add PolyGrowth.id').pow 4).integrableOn ha0 ((continuousOn_const.add continuousOn_id).pow 4) |>.const_mul _
    have heq : (fun x => if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0) =
        (Ioi 2).indicator (fun x => 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x)) := by
      funext x; by_cases h : (2 : ℝ) < x <;> simp [h]
    rw [heq]; exact hfull.indicator measurableSet_Ioi
  have hi_lhs : IntegrableOn (fun x => (((1 + x) * u x) ^ 2 + ((1 + x) * v x) ^ 2) * gw a x) (Ioi 0) :=
    (((PolyGrowth.const 1).add PolyGrowth.id').pow 2 |>.mul puv).integrableOn ha0
      (((continuousOn_const.add continuousOn_id).pow 2).mul ((hcu.pow 2).add (hcv.pow 2))) |>.congr_fun
      (fun x _ => by ring) measurableSet_Ioi
  have hi_rhs : IntegrableOn (fun x => 9 * ((u x ^ 2 + v x ^ 2) * gw a x) +
      (if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0)) (Ioi 0) :=
    (hi_uv.const_mul 9).add hi_tail
  have hint := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi fun x hx => hpt x hx
  rw [integral_add (hi_uv.const_mul 9) hi_tail, integral_const_mul] at hint
  have htail_eq : ∫ x in Ioi (0 : ℝ), (if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0) =
      2 * (Npin * ϖj * |cj|) ^ 2 * ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw a x := by
    have heq : (fun x => if 2 < x then 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x) else 0) =
        (Ioi 2).indicator (fun x => 2 * (Npin * ϖj * |cj|) ^ 2 * ((1 + x) ^ 4 * gw a x)) := by
      funext x; by_cases h : (2 : ℝ) < x <;> simp [h]
    rw [heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2)), integral_const_mul]
  rw [htail_eq] at hint
  have huv_sq : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ (Npin * √P * |cj|) ^ 2 := by
    have h1 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x = x2Norm a u v ^ 2 := by
      unfold x2Norm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    rw [h1]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hpin2 2
  have htail2 : 2 * (Npin * ϖj * |cj|) ^ 2 * ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw a x ≤
      1024 * (Npin ^ 2 * |cj|) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left htail_bd (show 0 ≤ 2 * (Npin * ϖj * |cj|) ^ 2 by positivity)
    have h2 : (Npin * ϖj * |cj|) ^ 2 * P ^ (-2 : ℝ) ≤ (Npin ^ 2 * |cj|) ^ 2 := by
      have h3 : Npin * ϖj * |cj| ≤ Npin ^ 2 * P * |cj| := by
        have := mul_le_mul_of_nonneg_left hϖj_P (by linarith only [hNpin])
        have := mul_le_mul_of_nonneg_right this (abs_nonneg cj)
        linarith only [this, show Npin * (Npin * P) * |cj| = Npin ^ 2 * P * |cj| by ring]
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 : (Npin ^ 2 * P * |cj|) ^ 2 * P ^ (-2 : ℝ) = (Npin ^ 2 * |cj|) ^ 2 := by
        rw [show (Npin ^ 2 * P * |cj|) ^ 2 = (Npin ^ 2 * |cj|) ^ 2 * P ^ (2 : ℝ) by
          rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; ring,
          mul_assoc, ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP0.le (-2 : ℝ))
      linarith only [h5, h6]
    have h3 : 2 * (Npin * ϖj * |cj|) ^ 2 * (512 * P ^ (-2 : ℝ)) = 1024 * ((Npin * ϖj * |cj|) ^ 2 * P ^ (-2 : ℝ)) := by ring
    linarith only [h1, h2, h3]
  have hsq_rt : 1 ≤ √P := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  unfold x2Norm
  rw [← Real.sqrt_sq (show 0 ≤ (3 * Npin + 40 * Npin ^ 2) * √P * |cj| by positivity)]
  apply Real.sqrt_le_sqrt
  have hA : 9 * (Npin * √P * |cj|) ^ 2 = (3 * Npin * √P * |cj|) ^ 2 := by ring
  have hB : 1024 * (Npin ^ 2 * |cj|) ^ 2 ≤ (40 * Npin ^ 2 * √P * |cj|) ^ 2 := by
    have h1 : Npin ^ 2 * |cj| ≤ Npin ^ 2 * √P * |cj| := by
      have := mul_le_mul_of_nonneg_left hsq_rt (show 0 ≤ Npin ^ 2 by positivity)
      have := mul_le_mul_of_nonneg_right this (abs_nonneg cj)
      linarith only [this]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, sq_nonneg (Npin ^ 2 * √P * |cj|)]
  have hnn1 : 0 ≤ 3 * Npin * √P * |cj| := by positivity
  have hnn2 : 0 ≤ 40 * Npin ^ 2 * √P * |cj| := by positivity
  have hcomb : (3 * Npin * √P * |cj|) ^ 2 + (40 * Npin ^ 2 * √P * |cj|) ^ 2 ≤
      ((3 * Npin + 40 * Npin ^ 2) * √P * |cj|) ^ 2 := by
    have e : (3 * Npin + 40 * Npin ^ 2) * √P * |cj| =
        3 * Npin * √P * |cj| + 40 * Npin ^ 2 * √P * |cj| := by ring
    rw [e]; nlinarith only [mul_nonneg hnn1 hnn2]
  linarith only [hint, mul_le_mul_of_nonneg_left huv_sq (by norm_num : (0 : ℝ) ≤ 9), htail2, hA, hB, hcomb]

/-- Subadditivity of `y0FnNorm` under `u₁ - c * u₂, v₁ - c * v₂` for continuous pairs on `[0, ∞)`. -/
lemma y0FnNorm_sub_smul_le {a P M c : ℝ} {E u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (ha0 : 0 < a) (hP1 : 1 ≤ P) (hM0 : 0 ≤ M) (hxMm0 : 0 ≤ cutPoint (-M) P)
    (hEc : ContinuousOn E (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (hv₁ : ContinuousOn v₁ (Ici 0))
    (hu₂ : ContinuousOn u₂ (Ici 0)) (hv₂ : ContinuousOn v₂ (Ici 0))
    (hi₁ : IntegrableOn (fun x => (√(E x) * u₁ x) ^ 2 * gw a x) (Ioi 0))
    (hi₂ : IntegrableOn (fun x => (√(E x) * u₂ x) ^ 2 * gw a x) (Ioi 0)) :
    y0FnNorm a P M E (fun x => u₁ x - c * u₂ x) (fun x => v₁ x - c * v₂ x) ≤
      y0FnNorm a P M E u₁ v₁ + |c| * y0FnNorm a P M E u₂ v₂ := by
  have hP0 : 0 < P := by linarith only [hP1]
  have hstrip_eq : stripSet P M = Icc (cutPoint (-M) P) (cutPoint M P) := stripSet_eq_Icc hP0 hxMm0
  have hcut_le : cutPoint (-M) P ≤ cutPoint M P := cutPoint_mono hP1 (by linarith only [hM0])
  have hsub0 : Icc (cutPoint (-M) P) (cutPoint M P) ⊆ Ici (0 : ℝ) := fun x hx => le_trans hxMm0 hx.1
  have hbdd1 : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) := by
    rw [hstrip_eq]; exact (isCompact_Icc.image_of_continuousOn ((hu₁.abs.sup hv₁.abs).mono hsub0)).bddAbove
  have hbdd2 : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) := by
    rw [hstrip_eq]; exact (isCompact_Icc.image_of_continuousOn ((hu₂.abs.sup hv₂.abs).mono hsub0)).bddAbove
  have hsup : stripSupFn P M (fun x => u₁ x - c * u₂ x) (fun x => v₁ x - c * v₂ x) ≤
      stripSupFn P M u₁ v₁ + |c| * stripSupFn P M u₂ v₂ := by
    unfold stripSupFn
    have hne : ((fun x => max |u₁ x - c * u₂ x| |v₁ x - c * v₂ x|) '' stripSet P M).Nonempty := by
      rw [hstrip_eq]; exact ⟨_, ⟨cutPoint (-M) P, left_mem_Icc.mpr hcut_le, rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have h1 : max |u₁ x| |v₁ x| ≤ sSup ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) :=
      le_csSup hbdd1 ⟨x, hx, rfl⟩
    have h2 : max |u₂ x| |v₂ x| ≤ sSup ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) :=
      le_csSup hbdd2 ⟨x, hx, rfl⟩
    have hu : |u₁ x - c * u₂ x| ≤ max |u₁ x| |v₁ x| + |c| * max |u₂ x| |v₂ x| := by
      calc |u₁ x - c * u₂ x| ≤ |u₁ x| + |c * u₂ x| := abs_sub _ _
        _ = |u₁ x| + |c| * |u₂ x| := by rw [abs_mul]
        _ ≤ max |u₁ x| |v₁ x| + |c| * max |u₂ x| |v₂ x| :=
            add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c))
    have hv : |v₁ x - c * v₂ x| ≤ max |u₁ x| |v₁ x| + |c| * max |u₂ x| |v₂ x| := by
      calc |v₁ x - c * v₂ x| ≤ |v₁ x| + |c * v₂ x| := abs_sub _ _
        _ = |v₁ x| + |c| * |v₂ x| := by rw [abs_mul]
        _ ≤ max |u₁ x| |v₁ x| + |c| * max |u₂ x| |v₂ x| :=
            add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c))
    exact (max_le hu hv).trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg c)))
  have hxn : xNorm a (fun x => √(E x) * (u₁ x - c * u₂ x)) ≤
      xNorm a (fun x => √(E x) * u₁ x) + |c| * xNorm a (fun x => √(E x) * u₂ x) := by
    have h1 : IntegrableOn (fun x => ((√(E x) * u₁ x) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) :=
      hi₁.congr_fun (fun x _ => by ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun x => ((|c| * (√(E x) * u₂ x)) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) :=
      IntegrableOn.congr_fun (hi₂.const_mul (|c| ^ 2)) (fun x _ => by ring) measurableSet_Ioi
    have h2neg : IntegrableOn (fun x => ((-(c * (√(E x) * u₂ x))) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) :=
      IntegrableOn.congr_fun (hi₂.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
    have hmeas1 : AEStronglyMeasurable (fun x => √(E x) * u₁ x) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hu₁.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    have hmeas2 : AEStronglyMeasurable (fun x => √(E x) * u₂ x) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hu₂.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    have hcross : IntegrableOn (fun x => ((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x) (Ioi 0) := by
      refine (hi₁.add (hi₂.const_mul (c ^ 2))).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
        change |(√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))| * gw a x ≤
          (√(E x) * u₁ x) ^ 2 * gw a x + c ^ 2 * ((√(E x) * u₂ x) ^ 2 * gw a x)
        have hab : |(√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))| ≤
            (√(E x) * u₁ x) ^ 2 + c ^ 2 * (√(E x) * u₂ x) ^ 2 := by
          set A := √(E x) * u₁ x
          set B := c * (√(E x) * u₂ x)
          rw [abs_mul, abs_neg]
          have h1' : |A| * |B| ≤ A ^ 2 + B ^ 2 := by
            nlinarith only [sq_nonneg (|A| - |B|), sq_abs A, sq_abs B]
          have hB2 : B ^ 2 = c ^ 2 * (√(E x) * u₂ x) ^ 2 := by unfold B; ring
          linarith only [h1', hB2]
        exact (mul_le_mul_of_nonneg_right hab (gw_pos a x).le).trans_eq (by ring)))
      exact ((hmeas1.mul (hmeas2.const_mul c).neg).mul (continuous_gw a).aestronglyMeasurable)
    have hcs := pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) h1 h2neg
      (hcross.congr_fun (fun x _ => by dsimp only; ring) measurableSet_Ioi)
    have e1 : ∫ x in Ioi (0 : ℝ), ((√(E x) * u₁ x) ^ 2 + (0 : ℝ) ^ 2) * gw a x = xNorm a (fun x => √(E x) * u₁ x) ^ 2 := by
      unfold xNorm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have e2 : ∫ x in Ioi (0 : ℝ), ((-(c * (√(E x) * u₂ x))) ^ 2 + (0 : ℝ) ^ 2) * gw a x =
        (|c| * xNorm a (fun x => √(E x) * u₂ x)) ^ 2 := by
      unfold xNorm
      rw [mul_pow, sq_abs, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le),
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have e3 : ∫ x in Ioi (0 : ℝ), ((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x))) + 0 * 0) * gw a x =
        ∫ x in Ioi (0 : ℝ), ((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [e1, e2, e3, Real.sqrt_sq (show 0 ≤ xNorm a (fun x => √(E x) * u₁ x) from Real.sqrt_nonneg _),
      Real.sqrt_sq (mul_nonneg (abs_nonneg c) (show 0 ≤ xNorm a (fun x => √(E x) * u₂ x) from Real.sqrt_nonneg _))] at hcs
    have hfun : (fun x => (√(E x) * (u₁ x - c * u₂ x)) ^ 2 * gw a x) =
        fun x => (√(E x) * u₁ x) ^ 2 * gw a x +
          2 * (((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x) +
          c ^ 2 * ((√(E x) * u₂ x) ^ 2 * gw a x) := by funext x; ring
    have hi12 : IntegrableOn (fun x => (√(E x) * u₁ x) ^ 2 * gw a x +
        2 * (((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x)) (Ioi 0) :=
      hi₁.add (hcross.const_mul 2)
    have hsq1 : ∫ x in Ioi (0 : ℝ), (√(E x) * u₁ x) ^ 2 * gw a x = xNorm a (fun x => √(E x) * u₁ x) ^ 2 := by
      unfold xNorm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have hsq2 : ∫ x in Ioi (0 : ℝ), (√(E x) * u₂ x) ^ 2 * gw a x = xNorm a (fun x => √(E x) * u₂ x) ^ 2 := by
      unfold xNorm; rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have hgoal_lhs : ∫ x in Ioi (0 : ℝ), (√(E x) * (u₁ x - c * u₂ x)) ^ 2 * gw a x =
        xNorm a (fun x => √(E x) * u₁ x) ^ 2 +
          2 * (∫ x in Ioi (0 : ℝ), ((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x) +
          (|c| * xNorm a (fun x => √(E x) * u₂ x)) ^ 2 := by
      rw [hfun, integral_add hi12 (hi₂.const_mul (c ^ 2)), integral_add hi₁ (hcross.const_mul 2),
        integral_const_mul, integral_const_mul, hsq1, hsq2, mul_pow, sq_abs]
    set A := xNorm a (fun x => √(E x) * u₁ x)
    set B := xNorm a (fun x => √(E x) * u₂ x)
    change √(∫ x in Ioi (0 : ℝ), (√(E x) * (u₁ x - c * u₂ x)) ^ 2 * gw a x) ≤ A + |c| * B
    have hAB_nn : 0 ≤ A + |c| * B := by
      unfold A B; exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hAB_nn]
    apply Real.sqrt_le_sqrt
    rw [hgoal_lhs]
    have hsq_exp : (A + |c| * B) ^ 2 = A ^ 2 + 2 * (A * (|c| * B)) + (|c| * B) ^ 2 := by ring
    change A ^ 2 + 2 * (∫ x in Ioi (0 : ℝ), ((√(E x) * u₁ x) * (-(c * (√(E x) * u₂ x)))) * gw a x) + (|c| * B) ^ 2 ≤ _
    rw [hsq_exp]; linarith only [hcs]
  unfold y0FnNorm
  have h1 := mul_le_mul_of_nonneg_left hxn (Real.rpow_nonneg ha0.le (-(1 / 4 : ℝ)))
  linarith only [hsup, h1]

/-- **Global `E ≤ 6 P²` and `E f ≤ 10 P²` on `[0, ∞)`** from `ProfileHypH1_H9` +
`profile_baseline_large` (valid for any fixed `C : CutsData` and large `β`). -/
lemma profile_E_Ef_global {ν β : ℝ} {C : CutsData} {Np : PosPoly} {ch Cf cf ηh : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha5 : 50000 ≤ refA ν β) (hP1e8 : 10 ^ 8 ≤ refP ν β)
    (hCf : 0 < Cf) (hcf : 0 < cf)
    (hH : ProfileHypH1_H9 ν β C Np ch Cf cf ηh)
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_hot : ∀ x ≥ cutPoint 7 (refP ν β), profEvalE ν β x ≤ 6 * refP ν β ^ 2 / x ^ 2)
    (hCfK : Cf * refP ν β ^ (1 - C.K) ≤ 1)
    (hH2_small : Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
      (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤ 1 / 4)
    (hcut7 : cutPoint 7 (refP ν β) ≤ cutPoint C.K (refP ν β))
    (hcut1 : 1 ≤ cutPoint C.K (refP ν β))
    (hηh_Z : ηh ≤ C.K * Real.log (refP ν β))
    (hCf_hot : Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1)
    (hexp_cf : Real.exp (-(cf * refP ν β)) ≤ 1) :
    (∀ x ≥ 0, profEvalE ν β x ≤ 6 * refP ν β ^ 2) ∧
    (∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * refP ν β ^ 2) := by
  set a := refA ν β
  set P := refP ν β
  set Z := C.K * Real.log P
  set E := profEvalE ν β
  set f := profF ν β
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hlogP0 : 0 < Real.log P := Real.log_pos (by linarith only [hP1e8])
  have hCK : 10 ≤ C.K := by
    have hH6 := C.hH; have hKin := C.hKin_gt_prof; have hKout := C.hKout_eq; have hK := C.hK_ge_out
    linarith only [hH6, hKin, hKout, hK, abs_nonneg innerC0]
  have hZ0 : 0 < Z := mul_pos (by linarith only [hCK]) hlogP0
  have hH1_f := hH.1.2.2.2.2
  have hH2 := hH.2.1
  have hH3a := hH.2.2.1.1
  have hH3b := hH.2.2.1.2
  have hH4 := hH.2.2.2.1
  have hboth : ∀ x ≥ 0, E x ≤ 6 * P ^ 2 ∧ E x * f x ≤ 10 * P ^ 2 := fun x hx => by
    have hE0 := (hEf_pos x hx).2
    have hf0 := (hEf_pos x hx).1
    by_cases hmid : |etaCoord P x| ≤ Z
    · have h2 := hH2 x hx hmid
      have herr_le : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤
          (1 / 4) / (10 + Z + |innerC0|) := by
        have hpow : (1 + |etaCoord P x|) ^ Np.deg ≤ (1 + Z) ^ Np.deg :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hmid]) _
        have hden : 0 < 10 + Z + |innerC0| := by linarith only [hZ0, abs_nonneg innerC0]
        rw [le_div_iff₀ hden]
        have h1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Np.eval_pos (by linarith only [ha5])).le (inv_nonneg.mpr hP0.le))
        exact (mul_le_mul_of_nonneg_right h1 hden.le).trans hH2_small
      have herr_14 : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤ 1 / 4 := by
        have hden1 : 1 ≤ 10 + Z + |innerC0| := by linarith only [hZ0, abs_nonneg innerC0]
        exact herr_le.trans (div_le_self (by norm_num) hden1)
      have hth_pos : 0 < innerTheta (etaCoord P x) := innerTheta_pos (etaCoord P x)
      have hexp_le1 : Real.exp (-(innerTheta (etaCoord P x))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hth_pos])
      have hq_le : E x / (ν * P ^ 2) ≤ Real.exp (-(innerTheta (etaCoord P x))) / 2 +
          Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg := by
        have := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h2)).2
        linarith only [this]
      have hE_le : E x ≤ 6 * P ^ 2 := by
        have h1 : E x / (ν * P ^ 2) ≤ 1 := by linarith only [hq_le, hexp_le1, herr_14]
        have h2 := (div_le_iff₀ (show 0 < ν * P ^ 2 by positivity)).mp h1
        nlinarith only [h2, hν2, sq_nonneg P]
      have hf_le : f x ≤ innerTheta (etaCoord P x) + 1 / 4 := by
        have := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2)).2
        linarith only [this, herr_14]
      have hth_le : innerTheta (etaCoord P x) ≤ 9 + Z + |innerC0| := by
        rcases le_total (etaCoord P x) 0 with hη0 | hη0
        · have h1 := two_add_innerTheta_le hη0
          have h2 : |etaCoord P x| ≤ Z := hmid
          linarith only [h1, h2, abs_nonneg (etaCoord P x), neg_le_abs (etaCoord P x), le_abs_self (etaCoord P x)]
        · have h1 : innerTheta (etaCoord P x) ≤ 1 := by
            simpa only [innerTheta_zero] using innerTheta_strictAnti.antitone hη0
          linarith only [h1, hZ0, abs_nonneg innerC0]
      have hfx_le : f x ≤ 10 + Z + |innerC0| := by linarith only [hf_le, hth_le]
      have hth_exp : Real.exp (-(innerTheta (etaCoord P x))) * innerTheta (etaCoord P x) ≤ 1 := by
        have h1 : innerTheta (etaCoord P x) ≤ Real.exp (innerTheta (etaCoord P x)) :=
          by linarith only [Real.add_one_le_exp (innerTheta (etaCoord P x))]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(innerTheta (etaCoord P x)))).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have hEf_le : E x * f x ≤ 10 * P ^ 2 := by
        have h1 : E x / (ν * P ^ 2) * f x ≤ 2 := by
          have ha := mul_le_mul_of_nonneg_right hq_le hf0.le
          have hb : (Real.exp (-(innerTheta (etaCoord P x))) / 2) * f x ≤ 1 := by
            have h1' := mul_le_mul_of_nonneg_left hf_le
              (div_nonneg (Real.exp_pos (-(innerTheta (etaCoord P x)))).le (by norm_num : (0 : ℝ) ≤ 2))
            linarith only [h1', hth_exp, hexp_le1]
          have hc : (Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg) * f x ≤ 1 / 4 := by
            have hden : 0 < 10 + Z + |innerC0| := by linarith only [hZ0, abs_nonneg innerC0]
            calc (Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg) * f x
                ≤ ((1 / 4) / (10 + Z + |innerC0|)) * (10 + Z + |innerC0|) :=
                  mul_le_mul herr_le hfx_le hf0.le (by positivity)
              _ = 1 / 4 := div_mul_cancel₀ _ hden.ne'
          linarith only [ha, hb, hc]
        have h2 : E x * f x / (ν * P ^ 2) ≤ 2 := by rwa [← mul_div_right_comm] at h1
        have h3 := (div_le_iff₀ (show 0 < ν * P ^ 2 by positivity)).mp h2
        nlinarith only [h3, hν2, sq_nonneg P]
      exact ⟨hE_le, hEf_le⟩
    · push Not at hmid
      rcases lt_or_ge (etaCoord P x) 0 with hηn | hηp
      · have hη_lt : etaCoord P x < -Z := by
          rw [abs_of_neg hηn] at hmid; linarith only [hmid]
        have hxc : x ≤ cutPoint (-C.K) P := by
          unfold cutPoint; unfold etaCoord at hη_lt; rw [neg_mul]
          have h1 : x - 1 ≤ (-(C.K * Real.log P) - innerC0) / P :=
            (le_div_iff₀ hP0).mpr (by linarith only [hη_lt, show (x - 1) * P = P * (x - 1) by ring])
          linarith only [h1]
        have hE4 := hH4 x ⟨hx, hxc⟩
        have hf1 := hH1_f x ⟨hx, hxc⟩
        have hExp : Real.exp (-Z) = P ^ (-C.K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; unfold Z; ring
        have hE_le : E x ≤ P ^ 2 := by
          rw [hExp] at hE4
          have hCfK0 : Cf * P ^ (-C.K) ≤ 1 := by
            have h1 : P ^ (-C.K) ≤ P ^ (1 - C.K) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
            exact (mul_le_mul_of_nonneg_left h1 hCf.le).trans hCfK
          calc E x ≤ Cf * P ^ 2 * P ^ (-C.K) := hE4
            _ = (Cf * P ^ (-C.K)) * P ^ 2 := by ring
            _ ≤ 1 * P ^ 2 := mul_le_mul_of_nonneg_right hCfK0 (sq_nonneg P)
            _ = P ^ 2 := one_mul _
        have hEf_le : E x * f x ≤ P ^ 2 := by
          rw [hExp] at hE4
          calc E x * f x ≤ (Cf * P ^ 2 * P ^ (-C.K)) * P :=
                mul_le_mul hE4 (hf1.2.1.trans hf1.2.2) hf0.le (by positivity)
            _ = (Cf * (P ^ (1 : ℝ) * P ^ (-C.K))) * P ^ 2 := by rw [Real.rpow_one]; ring
            _ = (Cf * P ^ (1 - C.K)) * P ^ 2 := by rw [← Real.rpow_add hP0, show (1 : ℝ) + -C.K = 1 - C.K by ring]
            _ ≤ 1 * P ^ 2 := mul_le_mul_of_nonneg_right hCfK (sq_nonneg P)
            _ = P ^ 2 := one_mul _
        exact ⟨by nlinarith only [hE_le, sq_nonneg P], by nlinarith only [hEf_le, sq_nonneg P]⟩
      · have hη_gt : Z < etaCoord P x := by
          rw [abs_of_nonneg hηp] at hmid; exact hmid
        have hxh : cutPoint C.K P ≤ x := by
          unfold cutPoint; unfold etaCoord at hη_gt
          have h1 : (C.K * Real.log P - innerC0) / P ≤ x - 1 :=
            (div_le_iff₀ hP0).mpr (by linarith only [hη_gt, show (x - 1) * P = P * (x - 1) by ring])
          linarith only [h1]
        have hx1 : 1 ≤ x := hcut1.trans hxh
        have hE_le : E x ≤ 6 * P ^ 2 := by
          have h1 := hE_hot x (hcut7.trans hxh)
          have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
          exact h1.trans (div_le_self (by positivity) hx2)
        have hEf_le : E x * f x ≤ 10 * P ^ 2 := by
          by_cases hx2 : x ≤ 2
          · have hf3 := (hH3a x hx (hηh_Z.trans hη_gt.le) hx2).2
            have hf1 : f x ≤ 1 := by
              calc f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))) := hf3
                _ ≤ Cf * Real.exp (-(cf * (Z - ηh))) := by
                    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hCf.le
                    nlinarith only [hcf, hη_gt]
                _ ≤ 1 := hCf_hot
            have h1 := mul_le_mul hE_le hf1 hf0.le (by positivity)
            nlinarith only [h1, sq_nonneg P]
          · push Not at hx2
            have h3 := (hH3b x hx2.le).2.2
            have hinv : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx2])
            have h1 : E x * f x ≤ 1 := h3.trans ((mul_le_of_le_one_right (Real.exp_pos _).le hinv).trans hexp_cf)
            nlinarith only [h1, hP1e8]
        exact ⟨hE_le, hEf_le⟩
  exact ⟨fun x hx => (hboth x hx).1, fun x hx => (hboth x hx).2⟩

/-- Real `ouRep` to `toLpOU` equality for any real-valued element of `pairFormDomain D.ha`. -/
lemma pair_eq_toLpOU_of_real {a : ℝ} (ha : 0 < a) {U : H2Space a}
    (hU : R10.pairFormDomain ha U)
    (hreal : ∀ x ≥ 0, (ouRep ha U.1 x).im = 0 ∧ (ouRep ha U.2 x).im = 0) :
    U = (R10.toLpOU a (fun x => ((ouRep ha U.1 |x|).re : ℂ)),
         R10.toLpOU a (fun x => ((ouRep ha U.2 |x|).re : ℂ))) := by
  have mk_eq : ∀ (Z : HSpace a) (hZ : Z ∈ formDomain ha) (hr : ∀ x ≥ 0, (ouRep ha Z x).im = 0),
      Z = R10.toLpOU a (fun x => ((ouRep ha Z |x|).re : ℂ)) := by
    intro Z hZ hr
    have hae := (ouRep_spec ha hZ).2.1
    have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
      unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
    have hae_re : (Z : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((ouRep ha Z |x|).re : ℂ) :=
      (hae.and hae_pos).mono fun x ⟨h1, hpos⟩ => by
        dsimp only; rw [h1, abs_of_pos hpos]; exact Complex.ext rfl (hr x hpos.le)
    have hmem : MemLp (fun x => ((ouRep ha Z |x|).re : ℂ)) 2 (ouMeasure a) :=
      (Lp.memLp Z).ae_eq hae_re
    rw [R10.toLpOU_eq_of_memLp hmem]
    apply Lp.ext
    exact hae_re.trans (MeasureTheory.MemLp.coeFn_toLp hmem).symm
  exact Prod.ext (mk_eq U.1 hU.1 fun x hx => (hreal x hx).1) (mk_eq U.2 hU.2 fun x hx => (hreal x hx).2)

/-- `R10.burnSource ν D.prof (toLpOU a h) = (toLpOU a (-√E * h), toLpOU a (ν⁻¹ * √E * h))`
whenever `h` and `√E * h` lie in `L²(ouMeasure a)`. -/
lemma burnSource_toLpOU_eq {ν β a : ℝ} {D : ProfileCoupledData ν β a}
    {h : ℝ → ℝ} (hh : MemLp (fun x => (h x : ℂ)) 2 (ouMeasure a))
    (hsh : MemLp (fun x => ((√(profEvalE ν β x) * h x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    R10.burnSource ν D.prof (R10.toLpOU a (fun x => (h x : ℂ))) =
      (R10.toLpOU a (fun x => ((-(√(profEvalE ν β x) * h x) : ℝ) : ℂ)),
       R10.toLpOU a (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * h x) : ℝ) : ℂ))) := by
  have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
    unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
  set Hc := R10.toLpOU a (fun x => (h x : ℂ))
  have hae_SE : ((D.prof.SE.op Hc : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((√(profEvalE ν β x) * h x : ℝ) : ℂ) := by
    filter_upwards [D.prof.SE.op_ae Hc, R10.toLpOU_coeFn_of_memLp hh, hae_pos] with x h1 h2 hx
    rw [h1, h2]
    have hE : D.prof.E x = profEvalE ν β x := by rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
    change ((√(D.prof.E x) : ℝ) : ℂ) * (h x : ℂ) = _
    rw [hE, Complex.ofReal_mul]
  have hSE_eq : (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) Hc =
      R10.toLpOU a (fun x => ((√(profEvalE ν β x) * h x : ℝ) : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hsh]
    exact Lp.ext (hae_SE.trans (MeasureTheory.MemLp.coeFn_toLp hsh).symm)
  rw [R10.burnSource_apply, hSE_eq]
  apply Prod.ext
  · have hneg : MemLp (fun x => ((-(√(profEvalE ν β x) * h x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have h1 : (fun x => ((-(√(profEvalE ν β x) * h x) : ℝ) : ℂ)) = -(fun x => ((√(profEvalE ν β x) * h x : ℝ) : ℂ)) := by
        funext x; simp [Complex.ofReal_neg]
      rw [h1]; exact hsh.neg
    rw [R10.toLpOU_eq_of_memLp hsh, R10.toLpOU_eq_of_memLp hneg]
    exact Lp.ext ((Lp.coeFn_neg _).trans ((MeasureTheory.MemLp.coeFn_toLp hsh).neg.trans
      ((MeasureTheory.MemLp.coeFn_toLp hneg).symm.mono fun x hx => by
        simp only [Pi.neg_apply, Complex.ofReal_neg] at hx ⊢; exact hx)))
  · have hsm : MemLp (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * h x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have h1 : (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * h x) : ℝ) : ℂ)) =
          ((ν⁻¹ : ℝ) : ℂ) • (fun x => ((√(profEvalE ν β x) * h x : ℝ) : ℂ)) := by
        funext x; simp [Complex.ofReal_mul]
      rw [h1]; exact hsh.const_smul ((ν⁻¹ : ℝ) : ℂ)
    rw [R10.toLpOU_eq_of_memLp hsh, R10.toLpOU_eq_of_memLp hsm]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (hsh.toLp _),
      MeasureTheory.MemLp.coeFn_toLp hsh, MeasureTheory.MemLp.coeFn_toLp hsm] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]

/-- Domain membership and exact algebraic identity for `S.reducedRes j g`. -/
lemma reducedRes_dom_and_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) (g : H2Space a) :
    ∃ hdom : S.reducedRes j g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      (S.eig j : ℂ) • S.reducedRes j g - D.linOp ⟨S.reducedRes j g, hdom⟩ =
        g - S.psi j g • (S.phi j : H2Space a) := by
  have hr := S.hrad_pos j
  have hRc : ContinuousOn D.res (Metric.sphere (S.eig j : ℂ) (S.rad j)) :=
    D.hres_diff.continuousOn.mono (S.hcirc j)
  have hdist : dist (S.eig j : ℂ) (S.eig j : ℂ) < S.rad j := by simpa only [dist_self] using hr
  obtain ⟨hdom, heq⟩ := cauchyRes_T D.hres hr (S.hcirc j) hRc hdist g
  have hcr : cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ) g = S.reducedRes j g := rfl
  refine ⟨by rwa [← hcr], ?_⟩
  rw [S.hpsi_riesz j g] at heq
  exact heq

/-- `MemLp` of a measurable real function whose squared Gaussian integral is finite (with `xNorm` equality). -/
lemma memLp_of_integrableOn_sq_gw {a : ℝ} {u : ℝ → ℝ}
    (hm : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
    ‖R10.toLpOU a (fun x => (u x : ℂ))‖ = xNorm a u := by
  have hmeas_c : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mono_ac (withDensity_absolutelyContinuous _ _)
  have hsq_int : Integrable (fun x => ‖(u x : ℂ)‖ ^ 2) (ouMeasure a) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]
  have hmem : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm hmeas_c).mpr hsq_int
  exact ⟨hmem, norm_toLpOU_eq_xNorm hmem⟩

/-- `MemLp` and exact `L²` norm for a continuous real function of polynomial growth. -/
lemma memLp_of_polyGrowth {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ}
    (hc : ContinuousOn u (Ici 0)) (pu : PolyGrowth u) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
    ‖R10.toLpOU a (fun x => (u x : ℂ))‖ = xNorm a u :=
  memLp_of_integrableOn_sq_gw ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((pu.pow 2).integrableOn ha (hc.pow 2))

/-- Continuous-source qualitative polynomial-growth hypothesis `(Q')` (generalizing `QualHypQ'`
from `ContDiff ℝ ∞` to `Continuous` sources; no source derivatives are used in the ODE asymptotic). -/
def QualHypQ'_cont {ν β a : ℝ} (D : ProfileCoupledData ν β a) : Prop :=
  ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (gu gv : ℝ → ℝ),
    a / 8 ≤ lam → Continuous gu → Continuous gv →
    (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg) →
    (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) →
    ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
      ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
        CY * (1 + x) ^ kY

lemma QualHypQ'_cont.toQualHypQ' {ν β a : ℝ} {D : ProfileCoupledData ν β a}
    (h : QualHypQ'_cont D) : QualHypQ' D :=
  fun lam Y gu gv hlam hgu hgv => h lam Y gu gv hlam hgu.continuous hgv.continuous

/-- Extract `PolyGrowth` for `Yu, u1, u2, Yv, v1, v2` directly from a polynomial bound on `ouRep Y`
and `deriv (ouRep Y)` together with the inhomogeneous ODE. -/
lemma polyGrowth_of_ouRep_bound {ν β a P : ℝ} (D : ProfileCoupledData ν β a)
    (hν0 : 0 < ν) (_ha0 : 0 < a) (_hP0 : 0 < P)
    (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (gu gv : ℝ → ℝ)
    (hCY_ex : ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
      ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
        CY * (1 + x) ^ kY)
    (hguv_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg)
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_global : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * P ^ 2)
    {u1 u2 v1 v2 : ℝ → ℝ}
    (_hu2c : ContinuousOn u2 (Ici 0)) (_hv2c : ContinuousOn v2 (Ici 0))
    (hu10 : u1 0 = 0) (hv10 : v1 0 = 0)
    (hre_d : ∀ x ≥ 0, u1 x = (ouRepD D.ha (Y : H2Space a).1 x).re ∧
      v1 x = (ouRepD D.ha (Y : H2Space a).2 x).re)
    (hode : ∀ x ∈ Ioi (0 : ℝ),
      lam * (ouRep D.ha (Y : H2Space a).1 |x|).re - (ν * u2 x - a * x * u1 x) -
        refMu ν β * (ouRep D.ha (Y : H2Space a).1 |x|).re +
        profEvalE ν β x * ((ouRep D.ha (Y : H2Space a).1 |x|).re +
          profF ν β x * (ouRep D.ha (Y : H2Space a).2 |x|).re) = gu x ∧
      lam * (ouRep D.ha (Y : H2Space a).2 |x|).re - (v2 x - a * x * v1 x) -
        ν⁻¹ * profEvalE ν β x * ((ouRep D.ha (Y : H2Space a).1 |x|).re +
          profF ν β x * (ouRep D.ha (Y : H2Space a).2 |x|).re) = gv x) :
    let Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
    let Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
    PolyGrowth Yu ∧ PolyGrowth u1 ∧ PolyGrowth u2 ∧
    PolyGrowth Yv ∧ PolyGrowth v1 ∧ PolyGrowth v2 := by
  obtain ⟨CY, kY, hCY⟩ := hCY_ex
  have hCY_nn : 0 ≤ CY := by
    have h0 := hCY 0 le_rfl
    have hnn : 0 ≤ ‖ouRep D.ha (Y : H2Space a).1 0‖ + ‖ouRep D.ha (Y : H2Space a).2 0‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).1) 0‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) 0‖ := by positivity
    simp only [add_zero, one_pow, mul_one] at h0; linarith only [h0, hnn]
  set Y1 : ouDomain D.ha := ⟨(Y : H2Space a).1, (Submodule.mem_prod.mp Y.2).1⟩
  set Y2 : ouDomain D.ha := ⟨(Y : H2Space a).2, (Submodule.mem_prod.mp Y.2).2⟩
  obtain ⟨_, _, hud_pos, _⟩ := ouRep_domain D.ha Y1
  obtain ⟨_, _, hvd_pos, _⟩ := ouRep_domain D.ha Y2
  have pYu : PolyGrowth (fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re) := ⟨CY, kY, fun x hx => by
    dsimp only; rw [abs_of_nonneg hx]
    have h1 := Complex.abs_re_le_norm (ouRep D.ha (Y : H2Space a).1 x)
    have h2 := hCY x hx
    have hnn : 0 ≤ ‖ouRep D.ha (Y : H2Space a).2 x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ := by positivity
    linarith only [h1, h2, hnn]⟩
  have pYv : PolyGrowth (fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re) := ⟨CY, kY, fun x hx => by
    dsimp only; rw [abs_of_nonneg hx]
    have h1 := Complex.abs_re_le_norm (ouRep D.ha (Y : H2Space a).2 x)
    have h2 := hCY x hx
    have hnn : 0 ≤ ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ := by positivity
    linarith only [h1, h2, hnn]⟩
  have pu1 : PolyGrowth u1 := ⟨CY, kY, fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [hu10, abs_zero, add_zero, one_pow, mul_one]; exact hCY_nn
    · rw [(hre_d x hx).1, ← (hud_pos x hxpos).deriv]
      have h1 := Complex.abs_re_le_norm (deriv (ouRep D.ha (Y : H2Space a).1) x)
      have h2 := hCY x hx
      have hnn : 0 ≤ ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
          ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ := by positivity
      linarith only [h1, h2, hnn]⟩
  have pv1 : PolyGrowth v1 := ⟨CY, kY, fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [hv10, abs_zero, add_zero, one_pow, mul_one]; exact hCY_nn
    · rw [(hre_d x hx).2, ← (hvd_pos x hxpos).deriv]
      have h1 := Complex.abs_re_le_norm (deriv (ouRep D.ha (Y : H2Space a).2) x)
      have h2 := hCY x hx
      have hnn : 0 ≤ ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
          ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ := by positivity
      linarith only [h1, h2, hnn]⟩
  obtain ⟨Cg, kg, hCg⟩ := hguv_poly
  have pgu : PolyGrowth gu := ⟨Cg, kg, fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hCg x hx)⟩
  have pgv : PolyGrowth gv := ⟨Cg, kg, fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hCg x hx)⟩
  have pE : PolyGrowth (profEvalE ν β) := ⟨6 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
  have pEf : PolyGrowth (fun x => profEvalE ν β x * profF ν β x) := ⟨10 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (mul_pos (hEf_pos x hx).2 (hEf_pos x hx).1)]; exact hEf_global x hx⟩
  have pu2_rhs : PolyGrowth (fun x => ν⁻¹ * (a * x * u1 x + (lam - refMu ν β) * (ouRep D.ha (Y : H2Space a).1 |x|).re +
      profEvalE ν β x * (ouRep D.ha (Y : H2Space a).1 |x|).re +
      (profEvalE ν β x * profF ν β x) * (ouRep D.ha (Y : H2Space a).2 |x|).re - gu x)) :=
    ((((PolyGrowth.id'.const_mul a |>.mul pu1).add (pYu.const_mul (lam - refMu ν β))).add
      (pE.mul pYu)).add (pEf.mul pYv)).sub pgu |>.const_mul ν⁻¹
  have pv2_rhs : PolyGrowth (fun x => a * x * v1 x + lam * (ouRep D.ha (Y : H2Space a).2 |x|).re -
      ν⁻¹ * (profEvalE ν β x * (ouRep D.ha (Y : H2Space a).1 |x|).re +
        (profEvalE ν β x * profF ν β x) * (ouRep D.ha (Y : H2Space a).2 |x|).re) - gv x) :=
    (((PolyGrowth.id'.const_mul a |>.mul pv1).add (pYv.const_mul lam)).sub
      (((pE.mul pYu).add (pEf.mul pYv)).const_mul ν⁻¹)).sub pgv
  obtain ⟨Cu2, ku2, hCu2⟩ := pu2_rhs
  obtain ⟨Cv2, kv2, hCv2⟩ := pv2_rhs
  have pu2 : PolyGrowth u2 := ⟨max Cu2 |u2 0|, ku2, fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [add_zero, one_pow, mul_one]; exact le_max_right _ _
    · have h1 := (hode x hxpos).1
      have hu2_eq : u2 x = ν⁻¹ * (a * x * u1 x + (lam - refMu ν β) * (ouRep D.ha (Y : H2Space a).1 |x|).re +
          profEvalE ν β x * (ouRep D.ha (Y : H2Space a).1 |x|).re +
          (profEvalE ν β x * profF ν β x) * (ouRep D.ha (Y : H2Space a).2 |x|).re - gu x) := by
        field_simp [hν0.ne']; linarith only [h1]
      rw [hu2_eq]
      exact (hCu2 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have pv2 : PolyGrowth v2 := ⟨max Cv2 |v2 0|, kv2, fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [add_zero, one_pow, mul_one]; exact le_max_right _ _
    · have h1 := (hode x hxpos).2
      have hv2_eq : v2 x = a * x * v1 x + lam * (ouRep D.ha (Y : H2Space a).2 |x|).re -
          ν⁻¹ * (profEvalE ν β x * (ouRep D.ha (Y : H2Space a).1 |x|).re +
            (profEvalE ν β x * profF ν β x) * (ouRep D.ha (Y : H2Space a).2 |x|).re) - gv x := by
        linarith only [h1]
      rw [hv2_eq]
      exact (hCv2 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  exact ⟨pYu, pu1, pu2, pYv, pv1, pv2⟩

/-- Extract `PolyGrowth` for `Yu, u1, u2, Yv, v1, v2` from `QualHypQ' D` and the inhomogeneous ODE. -/
lemma polyGrowth_of_qualHypQ' {ν β a P : ℝ} {D : ProfileCoupledData ν β a}
    (hν0 : 0 < ν) (ha0 : 0 < a) (hP0 : 0 < P)
    (hQ' : QualHypQ' D) (lam : ℝ) (hlam : a / 8 ≤ lam)
    (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (gu gv : ℝ → ℝ)
    (hgu_sm : ContDiff ℝ ∞ gu) (hgv_sm : ContDiff ℝ ∞ gv)
    (hguv_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg)
    (heq : (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_global : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * P ^ 2)
    {u1 u2 v1 v2 : ℝ → ℝ}
    (hu2c : ContinuousOn u2 (Ici 0)) (hv2c : ContinuousOn v2 (Ici 0))
    (hu10 : u1 0 = 0) (hv10 : v1 0 = 0)
    (hre_d : ∀ x ≥ 0, u1 x = (ouRepD D.ha (Y : H2Space a).1 x).re ∧
      v1 x = (ouRepD D.ha (Y : H2Space a).2 x).re)
    (hode : ∀ x ∈ Ioi (0 : ℝ),
      lam * (ouRep D.ha (Y : H2Space a).1 |x|).re - (ν * u2 x - a * x * u1 x) -
        refMu ν β * (ouRep D.ha (Y : H2Space a).1 |x|).re +
        profEvalE ν β x * ((ouRep D.ha (Y : H2Space a).1 |x|).re +
          profF ν β x * (ouRep D.ha (Y : H2Space a).2 |x|).re) = gu x ∧
      lam * (ouRep D.ha (Y : H2Space a).2 |x|).re - (v2 x - a * x * v1 x) -
        ν⁻¹ * profEvalE ν β x * ((ouRep D.ha (Y : H2Space a).1 |x|).re +
          profF ν β x * (ouRep D.ha (Y : H2Space a).2 |x|).re) = gv x) :
    let Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
    let Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
    PolyGrowth Yu ∧ PolyGrowth u1 ∧ PolyGrowth u2 ∧
    PolyGrowth Yv ∧ PolyGrowth v1 ∧ PolyGrowth v2 :=
  polyGrowth_of_ouRep_bound D hν0 ha0 hP0 lam Y gu gv
    (hQ' lam Y gu gv hlam hgu_sm hgv_sm hguv_poly heq)
    hguv_poly hEf_pos hE_global hEf_global hu2c hv2c hu10 hv10 hre_d hode

/-- Bounds `1 ≤ frameVarpi ν β lam Np ≤ Np.eval a * P` whenever `9/10 * a ≤ lam`, `0 < μ ≤ a/4`,
`10 ≤ log P`, `1 ≤ Np.eval a * P`, and `2/3 ≤ ν`. -/
lemma frameVarpi_bounds {ν β lam : ℝ} {Np : PosPoly}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ refA ν β) (_hP1e8 : 10 ^ 8 ≤ refP ν β)
    (_hμ0 : 0 < refMu ν β) (hμ1 : refMu ν β ≤ refA ν β / 10)
    (hlam : (9 / 10) * refA ν β ≤ lam) (hlogP10 : 10 ≤ Real.log (refP ν β))
    (hNp1 : 1 ≤ Np.eval (refA ν β) * refP ν β) :
    1 ≤ frameVarpi ν β lam Np ∧ frameVarpi ν β lam Np ≤ Np.eval (refA ν β) * refP ν β := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have ha0 : 0 < refA ν β := by linarith only [ha5]
  have hδ0 : 0 ≤ frameDelta ν β lam := by
    unfold frameDelta; exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith only [hlogP10]))
  have hδ1 : frameDelta ν β lam ≤ 2 / 5 := by
    unfold frameDelta
    have h1 : 1 - (lam - refMu ν β) / refA ν β ≤ 1 / 5 := by
      have h2 : (8 / 10) * refA ν β ≤ lam - refMu ν β := by linarith only [hlam, hμ1]
      have h3 : (8 / 10 : ℝ) ≤ (lam - refMu ν β) / refA ν β :=
        (le_div_iff₀ ha0).mpr (by linarith only [h2])
      linarith only [h3]
    have h2 : 2 / Real.log (refP ν β) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by linarith only [hlogP10])]; linarith only [hlogP10]
    linarith only [max_le (by norm_num : (0 : ℝ) ≤ 1 / 5) h1, h2]
  have hexp0 : 0 ≤ ν⁻¹ * frameDelta ν β lam := mul_nonneg (inv_nonneg.mpr hν0.le) hδ0
  have hexp1 : ν⁻¹ * frameDelta ν β lam ≤ 1 := by
    calc ν⁻¹ * frameDelta ν β lam ≤ (3 / 2) * (2 / 5) := mul_le_mul hνi hδ1 hδ0 (by norm_num)
      _ ≤ 1 := by norm_num
  unfold frameVarpi
  refine ⟨?_, ?_⟩
  · exact (Real.rpow_zero _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hNp1 hexp0)
  · exact (Real.rpow_le_rpow_of_exponent_le hNp1 hexp1).trans_eq (Real.rpow_one _)

/-- Monotonicity of `prepFnNorm` when zeroing the second component. -/
lemma prepFnNorm_zero_snd_le {a P H J K : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hiu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hiv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0)) :
    prepFnNorm a P H J K u (fun _ => 0) ≤ prepFnNorm a P H J K u v := by
  have h1 : x2Norm a u (fun _ => 0) ≤ x2Norm a u v := by
    unfold x2Norm; apply Real.sqrt_le_sqrt
    refine setIntegral_mono_on (IntegrableOn.congr_fun hiu (fun x _ => by ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun (hiu.add hiv) (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi)
      measurableSet_Ioi fun x _ => mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (v x)]) (gw_pos a x).le
  have h2 : sSup ((fun x => |u x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) ≤
      sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) := by
    have hbdd : BddAbove ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) :=
      (isCompact_Icc.image_of_continuousOn
        ((hu.abs.add hv.abs).mono fun x hx => hx.1)).bddAbove
    have hne : ((fun x => |u x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3).Nonempty :=
      ⟨_, ⟨0, left_mem_Icc.mpr (by norm_num), rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    refine le_trans ?_ (le_csSup hbdd ⟨x, hx, rfl⟩)
    simp only [abs_zero, add_zero]; linarith [abs_nonneg (v x)]
  unfold prepFnNorm prepNorm
  have h1' := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg P)
  change √P * x2Norm a u (fun _ => 0) + sSup ((fun x => |u x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (cutPoint K P)) ≤
    √P * x2Norm a u v + sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (cutPoint K P))
  exact add_le_add (add_le_add h1' h2) le_rfl

/-- `IsPrepFinite` from quadratic polynomial growth when `2 ≤ J`. -/
lemma isPrepFinite_of_quad {P J K C : ℝ} {gu gv : ℝ → ℝ}
    (hJ : 2 ≤ J) (hcut0 : 0 ≤ cutPoint K P) (hC : 0 ≤ C)
    (hbd : ∀ x ≥ 0, |gu x| + |gv x| ≤ C * (1 + x) ^ 2) :
    IsPrepFinite P J K gu gv := by
  refine ⟨⟨16 * C, fun x hx => (hbd x hx.1).trans (by
      have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
      nlinarith only [h16, hC])⟩,
    ⟨C, fun x hx => ?_⟩⟩
  have hx0 : 0 ≤ x := hcut0.trans hx
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have hpow : (1 + x) ^ (-J) * (1 + x) ^ (2 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (by linarith only [hx0])]
    exact (Real.rpow_le_rpow_of_exponent_le h1x (by linarith only [hJ])).trans_eq (Real.rpow_zero _)
  have hgu : |gu x| ≤ C * (1 + x) ^ 2 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hbd x hx0)
  calc (1 + x) ^ (-J) * |gu x| ≤ (1 + x) ^ (-J) * (C * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left hgu (Real.rpow_nonneg (by linarith only [hx0]) _)
    _ = C * ((1 + x) ^ (-J) * (1 + x) ^ (2 : ℝ)) := by rw [show (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 by norm_cast]; ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow hC
    _ = C := mul_one C

/-- `xNorm` triangle inequality for `AEStronglyMeasurable` functions with finite `L²(gw)` integral. -/
lemma xNorm_add_le_of_ae {a : ℝ} {p q : ℝ → ℝ}
    (hmp : AEStronglyMeasurable p (volume.restrict (Ioi 0)))
    (hmq : AEStronglyMeasurable q (volume.restrict (Ioi 0)))
    (hip : IntegrableOn (fun x => p x ^ 2 * gw a x) (Ioi 0))
    (hiq : IntegrableOn (fun x => q x ^ 2 * gw a x) (Ioi 0)) :
    xNorm a (fun x => p x + q x) ≤ xNorm a p + xNorm a q := by
  have ⟨hpm, hpn⟩ := memLp_of_integrableOn_sq_gw hmp hip
  have ⟨hqm, hqn⟩ := memLp_of_integrableOn_sq_gw hmq hiq
  have hpqm : MemLp (fun x => ((p x + q x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((p x + q x : ℝ) : ℂ)) = (fun x => (p x : ℂ)) + (fun x => (q x : ℂ)) := by
      funext x; simp [Complex.ofReal_add]
    rw [heq]; exact hpm.add hqm
  have hto : R10.toLpOU a (fun x => ((p x + q x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (p x : ℂ)) + R10.toLpOU a (fun x => (q x : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hpqm, R10.toLpOU_eq_of_memLp hpm, R10.toLpOU_eq_of_memLp hqm]
    refine Lp.ext ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hpqm, Lp.coeFn_add (hpm.toLp _) (hqm.toLp _),
      MeasureTheory.MemLp.coeFn_toLp hpm, MeasureTheory.MemLp.coeFn_toLp hqm] with x c1 c2 c3 c4
    rw [c1, c2, Pi.add_apply, c3, c4, Complex.ofReal_add]
  rw [← norm_toLpOU_eq_xNorm hpqm, hto, ← hpn, ← hqn]
  exact norm_add_le _ _

/-- Norm bound for `𝓛̇_β(u, v)` in `H2Space a` in terms of `‖x (u', v')‖_{X²}` and `‖(u, v)‖_{X²}`. -/
lemma linOpDotPt_norm_le {ν β a P Cpar Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha0 : 0 < a) (hP0 : 0 < P) (hCpar : 0 < Cpar) (hNpar_pos : 0 < Npar_val)
    (hμa : refMu ν β ≤ a / 4)
    (hadot_bd : |refDot (refA ν) β| ≤ 3)
    (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2)
    {u v u1 v1 : ℝ → ℝ}
    (huv_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u1 x) x ∧ HasDerivAt v (v1 x) x)
    (huc : ContinuousOn u (Ici 0)) (hvc : ContinuousOn v (Ici 0))
    (hu1c : ContinuousOn u1 (Ici 0)) (hv1c : ContinuousOn v1 (Ici 0))
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1) :
    ‖((R10.toLpOU a (fun x => (linOpDotPtU ν β u v x : ℂ)),
       R10.toLpOU a (fun x => (linOpDotPtV ν β u v x : ℂ))) : H2Space a)‖ ≤
      3 * x2Norm a (fun x => x * u1 x) (fun x => x * v1 x) +
      (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a u v := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hdu : ∀ x ∈ Ioi (0 : ℝ), dilOp u x = -(x * u1 x) := fun x hx => by
    unfold dilOp; rw [(huv_d x hx).1.deriv]
  have hdv : ∀ x ∈ Ioi (0 : ℝ), dilOp v x = -(x * v1 x) := fun x hx => by
    unfold dilOp; rw [(huv_d x hx).2.deriv]
  have hmu_d : AEStronglyMeasurable (dilOp u) (volume.restrict (Ioi 0)) :=
    ((((continuousOn_id.mul hu1c).neg).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => (hdu x hx).symm))
  have hmv_d : AEStronglyMeasurable (dilOp v) (volume.restrict (Ioi 0)) :=
    ((((continuousOn_id.mul hv1c).neg).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => (hdv x hx).symm))
  have hmu : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (huc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmv : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
    (hvc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmLU : AEStronglyMeasurable (linOpDotPtU ν β u v) (volume.restrict (Ioi 0)) :=
    (((hmu_d.const_mul _).add (hmu.const_mul _)).sub (hEdot_m.aestronglyMeasurable.mul hmu)).sub
      (hEfdot_m.aestronglyMeasurable.mul hmv)
  have hmLV : AEStronglyMeasurable (linOpDotPtV ν β u v) (volume.restrict (Ioi 0)) :=
    (hmv_d.const_mul _).add (((hEdot_m.aestronglyMeasurable.mul hmu).add
      (hEfdot_m.aestronglyMeasurable.mul hmv)).const_mul _)
  have hiu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := (pu.pow 2).integrableOn ha0 (huc.pow 2)
  have hiv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) := (pv.pow 2).integrableOn ha0 (hvc.pow 2)
  have huv_int : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    IntegrableOn.congr_fun (hiu.add hiv) (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hixu1 : IntegrableOn (fun x => (x * u1 x) ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.mul pu1).pow 2).integrableOn ha0 ((continuousOn_id.mul hu1c).pow 2)
  have hixv1 : IntegrableOn (fun x => (x * v1 x) ^ 2 * gw a x) (Ioi 0) :=
    ((PolyGrowth.id'.mul pv1).pow 2).integrableOn ha0 ((continuousOn_id.mul hv1c).pow 2)
  set B := Cpar * a + (3 / 2) * Npar_val * P ^ 2
  have hB_pos : 0 < B := by positivity
  have hptU : ∀ x ∈ Ioi (0 : ℝ), |linOpDotPtU ν β u v x| ≤ 3 * |x * u1 x| + B * (|u x| + |v x|) := fun x hx => by
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    unfold linOpDotPtU; rw [hdu x hx]
    have h1 : |refDot (refA ν) β * -(x * u1 x)| ≤ 3 * |x * u1 x| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hadot_bd (abs_nonneg _)
    have h2 : |refDot (refMu ν) β * u x| ≤ Cpar * a * |u x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hμdot_bd.trans (by nlinarith only [hCpar, hμa, ha0])) (abs_nonneg _)
    have h3 : |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * P ^ 2 :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hEdot_glob x hx0)
    have h4 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2 :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hEdot_glob x hx0)
    have h5 : |refDot (fun β' => profEvalE ν β' x) β * u x| ≤ Npar_val * P ^ 2 * |u x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h6 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x| ≤ Npar_val * P ^ 2 * |v x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    have htri1 := abs_sub (refDot (refA ν) β * -(x * u1 x) + refDot (refMu ν) β * u x -
      refDot (fun β' => profEvalE ν β' x) β * u x) (refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x)
    have htri2 := abs_sub (refDot (refA ν) β * -(x * u1 x) + refDot (refMu ν) β * u x)
      (refDot (fun β' => profEvalE ν β' x) β * u x)
    have htri3 := abs_add_le (refDot (refA ν) β * -(x * u1 x)) (refDot (refMu ν) β * u x)
    have hB_u : Cpar * a + Npar_val * P ^ 2 ≤ B := by
      unfold B; nlinarith only [hNpar_pos, sq_nonneg P]
    have hB_v : Npar_val * P ^ 2 ≤ B := by
      unfold B; nlinarith only [hCpar, ha0, hNpar_pos, sq_nonneg P]
    have hBu := mul_le_mul_of_nonneg_right hB_u (abs_nonneg (u x))
    have hBv := mul_le_mul_of_nonneg_right hB_v (abs_nonneg (v x))
    linarith only [htri1, htri2, htri3, h1, h2, h5, h6, hBu, hBv]
  have hptV : ∀ x ∈ Ioi (0 : ℝ), |linOpDotPtV ν β u v x| ≤ 3 * |x * v1 x| + B * (|u x| + |v x|) := fun x hx => by
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    unfold linOpDotPtV; rw [hdv x hx]
    have h1 : |refDot (refA ν) β * -(x * v1 x)| ≤ 3 * |x * v1 x| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hadot_bd (abs_nonneg _)
    have h3 : |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * P ^ 2 :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hEdot_glob x hx0)
    have h4 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2 :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hEdot_glob x hx0)
    have h5 : |ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * u x +
        refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x)| ≤ (3 / 2) * Npar_val * P ^ 2 * (|u x| + |v x|) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have ha' : |refDot (fun β' => profEvalE ν β' x) β * u x +
          refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x| ≤
          Npar_val * P ^ 2 * (|u x| + |v x|) := by
        have ht := abs_add_le (refDot (fun β' => profEvalE ν β' x) β * u x)
          (refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x)
        rw [abs_mul, abs_mul] at ht
        have := mul_le_mul_of_nonneg_right h3 (abs_nonneg (u x))
        have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (v x))
        linarith
      calc ν⁻¹ * |refDot (fun β' => profEvalE ν β' x) β * u x +
            refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x|
          ≤ (3 / 2) * (Npar_val * P ^ 2 * (|u x| + |v x|)) :=
            mul_le_mul hνi ha' (abs_nonneg _) (by norm_num)
        _ = (3 / 2) * Npar_val * P ^ 2 * (|u x| + |v x|) := by ring
    have htri := abs_add_le (refDot (refA ν) β * -(x * v1 x))
      (ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * u x + refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x))
    have hB_le : (3 / 2) * Npar_val * P ^ 2 ≤ B := by unfold B; linarith [mul_pos hCpar ha0]
    have hBuv := mul_le_mul_of_nonneg_right hB_le (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)))
    linarith only [htri, h1, h5, hBuv]
  have hsq_dom : ∀ {t : ℝ} {x : ℝ},
      (3 * |t| + B * (|u x| + |v x|)) ^ 2 ≤ 18 * t ^ 2 + 4 * B ^ 2 * (u x ^ 2 + v x ^ 2) := fun {t x} => by
    set s1 := 3 * |t|
    set s2 := B * (|u x| + |v x|)
    have h1 : (s1 + s2) ^ 2 ≤ 2 * s1 ^ 2 + 2 * s2 ^ 2 := by nlinarith only [sq_nonneg (s1 - s2)]
    have h2 : s1 ^ 2 = 9 * t ^ 2 := by unfold s1; rw [mul_pow, sq_abs]; norm_num
    have h3 : (|u x| + |v x|) ^ 2 ≤ 2 * (u x ^ 2 + v x ^ 2) := by
      have := sq_nonneg (|u x| - |v x|); nlinarith only [this, sq_abs (u x), sq_abs (v x)]
    have h4 : s2 ^ 2 ≤ 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) := by
      unfold s2; rw [mul_pow]
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg B)
      linarith only [this, show B ^ 2 * (2 * (u x ^ 2 + v x ^ 2)) = 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) by ring]
    linarith only [h1, h2, h4]
  have hhiU : IntegrableOn (fun x => linOpDotPtU ν β u v x ^ 2 * gw a x) (Ioi 0) :=
    ((hixu1.const_mul 18).add (huv_int.const_mul (4 * B ^ 2))).mono'
      ((hmLU.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hptU x hx) 2
        rw [sq_abs] at h1
        exact (mul_le_mul_of_nonneg_right (h1.trans hsq_dom) (gw_pos a x).le).trans_eq
          (by dsimp only [Pi.add_apply]; ring)))
  have hhiV : IntegrableOn (fun x => linOpDotPtV ν β u v x ^ 2 * gw a x) (Ioi 0) :=
    ((hixv1.const_mul 18).add (huv_int.const_mul (4 * B ^ 2))).mono'
      ((hmLV.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hptV x hx) 2
        rw [sq_abs] at h1
        exact (mul_le_mul_of_nonneg_right (h1.trans hsq_dom) (gw_pos a x).le).trans_eq
          (by dsimp only [Pi.add_apply]; ring)))
  have hnormU := (memLp_of_integrableOn_sq_gw hmLU hhiU).2
  have hnormV := (memLp_of_integrableOn_sq_gw hmLV hhiV).2
  have hbdd_part : ∀ (f g : ℝ → ℝ),
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) →
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
      (∀ x ∈ Ioi (0 : ℝ), |f x| ≤ 3 * |g x| + B * (|u x| + |v x|)) →
      xNorm a f ≤ 3 * xNorm a g + √2 * B * x2Norm a u v := by
    intro f g hmf hif hig hmg hpt
    have h1 : xNorm a f ≤ xNorm a (fun x => 3 * |g x| + B * (|u x| + |v x|)) := by
      unfold xNorm; apply Real.sqrt_le_sqrt
      have hdom : IntegrableOn (fun x => (3 * |g x| + B * (|u x| + |v x|)) ^ 2 * gw a x) (Ioi 0) :=
        ((hig.const_mul 18).add (huv_int.const_mul (4 * B ^ 2))).mono'
          (((((hmg.norm.const_mul 3).add ((hmu.norm.add hmv.norm).const_mul B)).pow 2).mul
            (continuous_gw a).aestronglyMeasurable))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
            exact (mul_le_mul_of_nonneg_right hsq_dom (gw_pos a x).le).trans_eq
              (by dsimp only [Pi.add_apply]; ring)))
      refine setIntegral_mono_on hif hdom measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
    have hhiB : IntegrableOn (fun x => (B * (|u x| + |v x|)) ^ 2 * gw a x) (Ioi 0) :=
      (huv_int.const_mul (2 * B ^ 2)).mono'
        ((((hmu.norm.add hmv.norm).const_mul B).pow 2).mul (continuous_gw a).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
          have e2 := sq_nonneg (|u x| - |v x|)
          have h2' : (B * (|u x| + |v x|)) ^ 2 ≤ 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) := by
            rw [mul_pow]; have : (|u x| + |v x|) ^ 2 ≤ 2 * (u x ^ 2 + v x ^ 2) := by
              nlinarith only [e2, sq_abs (u x), sq_abs (v x)]
            have := mul_le_mul_of_nonneg_left this (sq_nonneg B)
            linarith only [this, show B ^ 2 * (2 * (u x ^ 2 + v x ^ 2)) = 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) by ring]
          exact (mul_le_mul_of_nonneg_right h2' (gw_pos a x).le).trans_eq (by ring)))
    have h2 : xNorm a (fun x => 3 * |g x| + B * (|u x| + |v x|)) ≤
        xNorm a (fun x => 3 * |g x|) + xNorm a (fun x => B * (|u x| + |v x|)) :=
      xNorm_add_le_of_ae (p := fun x => 3 * |g x|) (q := fun x => B * (|u x| + |v x|))
        (hmg.norm.const_mul 3) ((hmu.norm.add hmv.norm).const_mul B)
        (IntegrableOn.congr_fun (hig.const_mul 9) (fun x _ => by rw [mul_pow, sq_abs]; ring) measurableSet_Ioi)
        hhiB
    have h3 : xNorm a (fun x => 3 * |g x|) = 3 * xNorm a g := by
      unfold xNorm
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      rw [← Real.sqrt_mul (by norm_num), ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        show (3 * |g x|) ^ 2 * gw a x = 3 ^ 2 * (g x ^ 2 * gw a x); rw [mul_pow, sq_abs]; ring
    have h4 : xNorm a (fun x => B * (|u x| + |v x|)) ≤ √2 * B * x2Norm a u v := by
      unfold xNorm x2Norm
      rw [← Real.sqrt_sq (show 0 ≤ √2 * B by positivity), ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
      apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on hhiB (huv_int.const_mul ((√2 * B) ^ 2)) measurableSet_Ioi fun x _ => ?_
      change (B * (|u x| + |v x|)) ^ 2 * gw a x ≤ (√2 * B) ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x)
      have hrh : (√2 * B) ^ 2 = 2 * B ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hrh]
      have e2 := sq_nonneg (|u x| - |v x|)
      have h2' : (B * (|u x| + |v x|)) ^ 2 ≤ 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) := by
        rw [mul_pow]; have : (|u x| + |v x|) ^ 2 ≤ 2 * (u x ^ 2 + v x ^ 2) := by
          nlinarith only [e2, sq_abs (u x), sq_abs (v x)]
        have := mul_le_mul_of_nonneg_left this (sq_nonneg B)
        linarith only [this, show B ^ 2 * (2 * (u x ^ 2 + v x ^ 2)) = 2 * B ^ 2 * (u x ^ 2 + v x ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_right h2' (gw_pos a x).le).trans_eq (by ring)
    linarith only [h1, h2, h3, h4]
  have hU := hbdd_part (linOpDotPtU ν β u v) (fun x => x * u1 x) hmLU hhiU hixu1
    (((continuousOn_id.mul hu1c).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hptU
  have hV := hbdd_part (linOpDotPtV ν β u v) (fun x => x * v1 x) hmLV hhiV hixv1
    (((continuousOn_id.mul hv1c).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hptV
  have hxU := xNorm_le_x2Norm_left hixu1 hixv1
  have hxV := xNorm_le_x2Norm_right hixu1 hixv1
  have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB_le : √2 * B ≤ 2 * Cpar * a + 5 * Npar_val * P ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hsq2 hB_pos.le
    unfold B at h1 ⊢
    nlinarith only [h1, hCpar, ha0, hNpar_pos, sq_nonneg P]
  have hU2 : xNorm a (linOpDotPtU ν β u v) ≤
      3 * x2Norm a (fun x => x * u1 x) (fun x => x * v1 x) +
      (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a u v := by
    have hm := mul_le_mul_of_nonneg_right hB_le (x2Norm_nonneg a u v)
    linarith only [hU, hxU, hm]
  have hV2 : xNorm a (linOpDotPtV ν β u v) ≤
      3 * x2Norm a (fun x => x * u1 x) (fun x => x * v1 x) +
      (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a u v := by
    have hm := mul_le_mul_of_nonneg_right hB_le (x2Norm_nonneg a u v)
    linarith only [hV, hxV, hm]
  rw [Prod.norm_def, hnormU, hnormV]; exact max_le hU2 hV2

end Helpers3b

/-! ### 4. `#46 uc8:fast` (`uc8_fast_of`) -/

/-- Asymptotic `β`-threshold package for `uc8_fast_of`. -/
private lemma uc8_fast_thresholds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (C : CutsData)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (Np Nfive Npar : PosPoly)
    (Cf cf ηh Ω₁ βfive βfast βreg βsc : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hΩ₁ : 0 < Ω₁)
    (hreg_all : ∀ β ≥ βreg, β ≤ refP ν β)
    (hsc_all : ∀ β ≥ βsc,
      50000 ≤ refA ν β ∧ Real.log β ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧
      Real.exp (refA ν β / 2) ≤ refP ν β ∧ Real.log (refP ν β) ≤ refA ν β) :
    ∃ β0 : ℝ, βmin ≤ β0 ∧ ∀ β ≥ β0,
      βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧
      10 ≤ Real.log (refP ν β) ∧
      Cf * (refP ν β) ^ (1 - C.K) ≤ 1 ∧
      ηh ≤ C.K * Real.log (refP ν β) ∧
      Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 ∧
      Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) ∧
      4 * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β ∧
      refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2 ∧
      8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      4 * (|innerC0| + 1) ≤ refP ν β ∧
      4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval (refA ν β) * (∫ η, |wPin η|) ≤ refP ν β ∧
      Np.eval (refA ν β) ≤ refP ν β ∧
      Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
        (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤ 1 / 4 ∧
      (7 * Real.log (refP ν β) - innerC0) ≤ (C.K * Real.log (refP ν β) - innerC0) ∧
      0 ≤ C.K * Real.log (refP ν β) - innerC0 := by
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hCK10 : 10 ≤ C.K := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
    linarith [abs_nonneg innerC0]
  set d0 := |∫ η, wPin η * deriv innerTheta η|
  set W1 := ∫ η, |wPin η|
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  have hNfive1 : 0 < Nfive.eval 1 := Nfive.eval_pos zero_le_one
  have hlim_a : Tendsto (refA ν) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨βsc, fun β hβ => (hsc_all β hβ).2.1⟩) Real.tendsto_log_atTop
  have hlim_P : Tendsto (refP ν) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨βreg, hreg_all⟩) tendsto_id
  set D_dom : ℕ := max (2 * Np.deg + 4) (max (Nfive.deg + 4) (Npar.deg + 4))
  set M1_dom : ℝ := 4 * d0⁻¹ * Np.eval 1 * W1 + 4 * Np.eval 1 + 4 * Nfive.eval 1 / Ω₁ + 100
  set M2_dom : ℝ := 4 * (C.M + C.K + |innerC0| + |ηh| + 10) * (1 + Np.eval 1) * (1 + C.K) ^ Np.deg
  set M3_dom : ℝ := 4 * Cf * Real.exp (cf * |ηh|) + 64 / Ω₁ + 100
  set M_dom : ℝ := max (max M1_dom M2_dom) M3_dom
  have hM_dom_pos : 0 < M_dom :=
    lt_of_lt_of_le (show 0 < M3_dom by unfold M3_dom; positivity) (le_max_right _ _)
  obtain ⟨A0, _, hA0_all⟩ := exists_A0_dom (M := M_dom) hM_dom_pos D_dom (cf := min cf (1 / 4))
    (H := C.K + 4) (by positivity) (by linarith only [hCK10])
  have hP_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ refP ν β := fun R =>
    hlim_P.eventually (Filter.eventually_ge_atTop R)
  have ha_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ refA ν β := fun R =>
    hlim_a.eventually (Filter.eventually_ge_atTop R)
  have hlogP_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ Real.log (refP ν β) := fun R =>
    (Real.tendsto_log_atTop.comp hlim_P).eventually (Filter.eventually_ge_atTop R)
  have h1 : ∀ᶠ β in atTop, Cf * (refP ν β) ^ (1 - C.K) ≤ 1 := by
    have ht : Tendsto (fun P : ℝ => Cf * P ^ (1 - C.K)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show (0 : ℝ) < C.K - 1 by linarith only [hCK10])).const_mul Cf
          |>.congr (fun P => by congr 2; ring)
    exact (ht.comp hlim_P).eventually (Iic_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ β in atTop, Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ => Cf * Real.exp (-(cf * (C.K * x - ηh)))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => -(cf * (C.K * x - ηh))) atTop atBot := by
        have h1' : Tendsto (fun x : ℝ => C.K * x - ηh) atTop atTop :=
          (tendsto_id.const_mul_atTop (by linarith only [hCK10])).atTop_add tendsto_const_nhds
        exact tendsto_neg_atTop_atBot.comp (h1'.const_mul_atTop hcf)
      have hcomp : Tendsto (fun x : ℝ => Real.exp (-(cf * (C.K * x - ηh)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using hcomp.const_mul Cf
    exact (ht.comp (Real.tendsto_log_atTop.comp hlim_P)).eventually (Iic_mem_nhds zero_lt_one)
  have h3 : ∀ᶠ β in atTop, Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) := by
    filter_upwards [hP_large (max 1 (√(32 / Ω₁))), hlogP_large 0] with β hP _
    have hP1 : 1 ≤ refP ν β := le_trans (le_max_left _ _) hP
    have hΩ : 1 ≤ Ω₁ * (refP ν β) ^ 2 / 32 := by
      have hs : √(32 / Ω₁) ≤ refP ν β := le_trans (le_max_right _ _) hP
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32), one_mul, ← div_le_iff₀' hΩ₁]; exact hsq
    rw [min_eq_left hΩ]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [hcf, hP1])
  have hev : ∀ᶠ β in atTop,
      βmin ≤ β ∧ βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧
      10 ≤ Real.log (refP ν β) ∧
      Cf * (refP ν β) ^ (1 - C.K) ≤ 1 ∧
      ηh ≤ C.K * Real.log (refP ν β) ∧
      Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 ∧
      Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) ∧
      4 * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β ∧
      refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2 ∧
      8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      4 * (|innerC0| + 1) ≤ refP ν β ∧
      4 * d0⁻¹ * Np.eval (refA ν β) * W1 ≤ refP ν β ∧
      Np.eval (refA ν β) ≤ refP ν β ∧
      Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
        (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤ 1 / 4 ∧
      (7 * Real.log (refP ν β) - innerC0) ≤ (C.K * Real.log (refP ν β) - innerC0) ∧
      0 ≤ C.K * Real.log (refP ν β) - innerC0 := by
    filter_upwards [Filter.eventually_ge_atTop (max (max βmin βfive) (max βfast (max βreg βsc))),
      ha_large (max A0 50000), hlogP_large (max 10 (max (|ηh| + 1) (|innerC0| + 1))),
      h1, h2, h3, hP_large (max (4 * (|innerC0| + 1)) 10)] with β hβ_ge ha_ge hlogP_ge h1b h2b h3b hP_ge
    have hβmin' : βmin ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_ge
    have hβfive' : βfive ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_ge
    have hβfast' : βfast ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_ge
    have hβreg' : βreg ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
    have hβsc' : βsc ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
    have haA0 : A0 ≤ refA ν β := le_trans (le_max_left _ _) ha_ge
    have hsc := hsc_all β hβsc'
    have ha5 : 50000 ≤ refA ν β := hsc.1
    have ha1 : 1 ≤ refA ν β := by linarith only [ha5]
    have hP8 : 10 ^ 8 ≤ refP ν β := hsc.2.2.1
    have hP0 : 0 < refP ν β := by linarith only [hP8]
    have hPea2 : Real.exp (refA ν β / 2) ≤ refP ν β := hsc.2.2.2.1
    have hlogPa : Real.log (refP ν β) ≤ refA ν β := hsc.2.2.2.2
    have hlogP10 : 10 ≤ Real.log (refP ν β) := le_trans (le_max_left _ _) hlogP_ge
    have hlogP_η : |ηh| + 1 ≤ Real.log (refP ν β) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogP_ge
    have hlogP_c0 : |innerC0| + 1 ≤ Real.log (refP ν β) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogP_ge
    have hM_le_exp : M_dom * (refA ν β) ^ D_dom ≤ Real.exp (refA ν β / 12) := (hA0_all (refA ν β) haA0).1
    have hExp_le_P : Real.exp (refA ν β / 12) ≤ refP ν β :=
      (Real.exp_le_exp.mpr (by linarith only [ha5])).trans hPea2
    have hM1_le_P : M1_dom * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have hM2_le_P : M2_dom * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have hM3_le_P : (64 / Ω₁ + 100) * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (show 64 / Ω₁ + 100 ≤ M3_dom by unfold M3_dom; linarith [mul_nonneg hCf.le (Real.exp_pos (cf * |ηh|)).le]) (le_max_right _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have ha_pow : ∀ k ≤ D_dom, (refA ν β) ^ k ≤ (refA ν β) ^ D_dom := fun k hk => pow_le_pow_right₀ ha1 hk
    have hNp_a : Np.eval (refA ν β) ≤ Np.eval 1 * (refA ν β) ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have hNfive_a : Nfive.eval (refA ν β) ≤ Nfive.eval 1 * (refA ν β) ^ Nfive.deg := PosPoly.eval_le_eval_one_mul_pow Nfive ha1
    refine ⟨hβmin', hβfive', hβfast', hβreg', hβsc', hlogP10, h1b, ?_, h2b, h3b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := le_abs_self ηh; nlinarith only [this, abs_nonneg ηh, hlogP_η, hCK10]
    · have h1' : C.M * Real.log (refP ν β) + |innerC0| ≤ (C.M + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCM10, abs_nonneg innerC0]
      have h2' : 4 * (C.M + |innerC0|) * refA ν β ≤ refP ν β := by
        have hp1 : refA ν β ≤ (refA ν β) ^ D_dom := by simpa only [pow_one] using ha_pow 1 (by omega)
        have hck : 1 ≤ (1 + C.K) ^ Np.deg := one_le_pow₀ (by linarith only [hCK10])
        have hc : 4 * (C.M + |innerC0|) ≤ M2_dom := by
          unfold M2_dom
          have h1'' : 1 ≤ (1 + Np.eval 1) * (1 + C.K) ^ Np.deg := by nlinarith only [hNp1, hck]
          nlinarith only [h1'', hCM10, hCK10, abs_nonneg innerC0, abs_nonneg ηh]
        exact (mul_le_mul hc hp1 (by linarith only [ha5]) (by positivity)).trans hM2_le_P
      linarith only [h1', h2']
    · have h1a' : C.M * Real.log (refP ν β) + |innerC0| ≤ (C.M + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCM10, abs_nonneg innerC0]
      have h1' : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ (C.M + |innerC0|) * (refA ν β) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h1a' (by linarith only [ha5] : 0 ≤ refA ν β)
        linarith only [hm, show refA ν β * ((C.M + |innerC0|) * refA ν β) = (C.M + |innerC0|) * (refA ν β) ^ 2 by ring]
      have h2' : 2 * (C.M + |innerC0|) * (refA ν β) ^ 2 ≤ refP ν β := by
        have hp2 : (refA ν β) ^ 2 ≤ (refA ν β) ^ D_dom := ha_pow 2 (by omega)
        have hck : 1 ≤ (1 + C.K) ^ Np.deg := one_le_pow₀ (by linarith only [hCK10])
        have hc : 2 * (C.M + |innerC0|) ≤ M2_dom := by
          unfold M2_dom
          have h1'' : 1 ≤ (1 + Np.eval 1) * (1 + C.K) ^ Np.deg := by nlinarith only [hNp1, hck]
          nlinarith only [h1'', hCM10, hCK10, abs_nonneg innerC0, abs_nonneg ηh]
        exact (mul_le_mul hc hp2 (sq_nonneg _) (by positivity)).trans hM2_le_P
      linarith only [h1', h2']
    · have hp1 : refA ν β ≤ (refA ν β) ^ D_dom := by simpa only [pow_one] using ha_pow 1 (by omega)
      have hc : 8 / Ω₁ ≤ 64 / Ω₁ + 100 := by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith [inv_pos.mpr hΩ₁]
      have h1' : (8 / Ω₁) * refA ν β ≤ refP ν β :=
        (mul_le_mul hc hp1 (by linarith only [ha5]) (by positivity)).trans hM3_le_P
      have h2' : 8 * refA ν β ≤ Ω₁ * refP ν β := by
        have := mul_le_mul_of_nonneg_left h1' hΩ₁.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hΩ₁.ne'] at this
      have hP_le_sq : refP ν β ≤ (refP ν β) ^ 2 := by nlinarith only [hP8]
      nlinarith only [h2', hΩ₁, hP_le_sq]
    · rw [div_le_iff₀ hP0]
      have hp : (refA ν β) ^ Nfive.deg ≤ (refA ν β) ^ D_dom := ha_pow Nfive.deg (by omega)
      have hc : 2 * Nfive.eval 1 / Ω₁ ≤ M1_dom := by
        unfold M1_dom
        have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
        have hd0nn : 0 ≤ 4 * d0⁻¹ * Np.eval 1 * W1 := by positivity
        rw [div_eq_mul_inv, div_eq_mul_inv]
        nlinarith only [hd0nn, hNp1, hNfive1, inv_pos.mpr hΩ₁]
      have h1' : (2 * Nfive.eval 1 / Ω₁) * (refA ν β) ^ Nfive.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      have h2' : 2 * (Nfive.eval 1 * (refA ν β) ^ Nfive.deg) ≤ Ω₁ * refP ν β := by
        have := mul_le_mul_of_nonneg_left h1' hΩ₁.le
        have hr : Ω₁ * (2 * Nfive.eval 1 / Ω₁ * (refA ν β) ^ Nfive.deg) = 2 * (Nfive.eval 1 * (refA ν β) ^ Nfive.deg) := by
          field_simp [hΩ₁.ne']
        linarith only [this, hr]
      linarith only [h2', hNfive_a]
    · exact le_trans (le_max_left _ _) hP_ge
    · have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
      have hp : (refA ν β) ^ Np.deg ≤ (refA ν β) ^ D_dom := ha_pow Np.deg (by omega)
      have hc : 4 * d0⁻¹ * Np.eval 1 * W1 ≤ M1_dom := by
        unfold M1_dom; linarith [hNp1, show 0 < 4 * Nfive.eval 1 / Ω₁ by positivity]
      have h1' : (4 * d0⁻¹ * Np.eval 1 * W1) * (refA ν β) ^ Np.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      have h2' : 4 * d0⁻¹ * Np.eval (refA ν β) * W1 ≤ 4 * d0⁻¹ * (Np.eval 1 * (refA ν β) ^ Np.deg) * W1 := by
        have := mul_le_mul_of_nonneg_left hNp_a (show 0 ≤ 4 * d0⁻¹ by positivity)
        exact mul_le_mul_of_nonneg_right this hW1
      linarith only [h1', h2', show 4 * d0⁻¹ * (Np.eval 1 * (refA ν β) ^ Np.deg) * W1 =
        (4 * d0⁻¹ * Np.eval 1 * W1) * (refA ν β) ^ Np.deg by ring]
    · have hp : (refA ν β) ^ Np.deg ≤ (refA ν β) ^ D_dom := ha_pow Np.deg (by omega)
      have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
      have hc : Np.eval 1 ≤ M1_dom := by
        unfold M1_dom; linarith [hNp1, show 0 ≤ 4 * d0⁻¹ * Np.eval 1 * W1 by positivity,
          show 0 < 4 * Nfive.eval 1 / Ω₁ by positivity]
      have h1' : Np.eval 1 * (refA ν β) ^ Np.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      exact hNp_a.trans h1'
    · have h1' : 1 + C.K * Real.log (refP ν β) ≤ (1 + C.K) * refA ν β := by nlinarith only [hlogPa, ha1, hCK10]
      have hpow1 : (1 + C.K * Real.log (refP ν β)) ^ Np.deg ≤ (1 + C.K) ^ Np.deg * (refA ν β) ^ Np.deg := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1' Np.deg
      have h2' : 10 + C.K * Real.log (refP ν β) + |innerC0| ≤ (10 + C.K + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCK10, abs_nonneg innerC0]
      have hp : (refA ν β) ^ (2 * Np.deg + 1) ≤ (refA ν β) ^ D_dom := ha_pow (2 * Np.deg + 1) (by omega)
      have h4_le : 4 * (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
          (10 + C.K * Real.log (refP ν β) + |innerC0|)) ≤ refP ν β := by
        have hstep1 : Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤
            ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (refA ν β) ^ (2 * Np.deg + 1) := by
          have ha_p : (refA ν β) ^ Np.deg * (refA ν β) ^ Np.deg * refA ν β = (refA ν β) ^ (2 * Np.deg + 1) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          have hm1 := mul_le_mul hNp_a hpow1 (by positivity) (by positivity)
          have hm2 := mul_le_mul hm1 h2' (by positivity) (by positivity)
          calc Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
                (10 + C.K * Real.log (refP ν β) + |innerC0|)
              ≤ Np.eval 1 * (refA ν β) ^ Np.deg * ((1 + C.K) ^ Np.deg * (refA ν β) ^ Np.deg) *
                ((10 + C.K + |innerC0|) * refA ν β) := hm2
            _ = ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) *
                ((refA ν β) ^ Np.deg * (refA ν β) ^ Np.deg * refA ν β) := by ring
            _ = ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (refA ν β) ^ (2 * Np.deg + 1) := by rw [ha_p]
        have hc : 4 * ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) ≤ M2_dom := by
          unfold M2_dom
          have hck : 0 ≤ (1 + C.K) ^ Np.deg := by positivity
          have h1'' : (10 + C.K + |innerC0|) * Np.eval 1 ≤ (C.M + C.K + |innerC0| + |ηh| + 10) * (1 + Np.eval 1) := by
            nlinarith only [hCM10, hCK10, hNp1, abs_nonneg innerC0, abs_nonneg ηh]
          nlinarith only [mul_le_mul_of_nonneg_right h1'' hck]
        calc 4 * (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
              (10 + C.K * Real.log (refP ν β) + |innerC0|))
            ≤ (4 * ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg)) * (refA ν β) ^ (2 * Np.deg + 1) := by
              nlinarith only [hstep1]
          _ ≤ M2_dom * (refA ν β) ^ D_dom := mul_le_mul hc hp (by positivity) (by positivity)
          _ ≤ refP ν β := hM2_le_P
      rw [show Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|) =
          (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|)) / refP ν β by ring, div_le_iff₀ hP0]
      linarith only [h4_le]
    · nlinarith only [hCK10, hlogP10]
    · nlinarith only [hCK10, hlogP_c0, le_abs_self innerC0, abs_nonneg innerC0]
  obtain ⟨β0, hβ0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max β0 βmin, le_max_right _ _, fun β hβ => (hβ0 β (le_trans (le_max_left _ _) hβ)).2⟩

/-- Fast augmented column norm bound (`uc8:fast`, conclusion 3) in terms of explicit constants. -/
private lemma uc8_fast_aug_part {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (hβ : βmin ≤ β)
    {Np : PosPoly} {ch Cf cf ηh Ω₁ Cpin : ℝ}
    (hΩ₁ : 0 < Ω₁) (hCpin : 0 < Cpin)
    (hH : ProfileHypH1_H9 ν β C Np ch Cf cf ηh)
    (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hCM10 : 10 ≤ C.M) (hCM_le_CK : C.M ≤ C.K)
    (hlogP10 : 10 ≤ Real.log (refP ν β))
    (hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) (refP ν β)) (hcutMp_2 : cutPoint C.M (refP ν β) ≤ 2)
    (haM_half : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2)
    (h4c0 : 4 * (|innerC0| + 1) ≤ refP ν β)
    (h4d0 : 4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval (refA ν β) * (∫ η, |wPin η|) ≤ refP ν β)
    (hNp_P : Np.eval (refA ν β) ≤ refP ν β)
    (hlam_lo : (1 / 2) * Ω₁ * (refP ν β) ^ 2 ≤ (PF.five β hβ).eig .fast)
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hf'c : ContinuousOn (profF' ν β) (Ici 0)) (hw'c : ContinuousOn (profW' ν β) (Ici 0))
    (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hpin_all : ∀ {β' P' a' Z' : ℝ},
      0 < a' → 0 < P' → 1 ≤ Z' →
      ContinuousOn (profW' ν β') (Ici 0) →
      4 * (|innerC0| + 1) ≤ P' →
      4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval a' * (∫ η, |wPin η|) ≤ P' →
      (∀ x ≥ 0, |etaCoord P' x| ≤ Z' →
        |refFaU ν β' x / P' - (-(deriv innerTheta (etaCoord P' x)))| +
          |refFaV ν β' x / P' - deriv innerTheta (etaCoord P' x)| ≤ Np.eval a' / P') →
      1 / 2 ≤ R10.pinNormDenom wPin P' (profW' ν β') ∧
      ∀ (_u v : ℝ → ℝ) (S : ℝ),
        (∀ x ≥ 0, |etaCoord P' x| ≤ 1 → |v x| ≤ S) →
        |pinRaw wPin P' v / R10.pinNormDenom wPin P' (profW' ν β')| ≤ Cpin / P' * S)
    {φu1 φv1 : ℝ → ℝ}
    (hφu_d : ∀ x, HasDerivAt ((PF.five β hβ).phiU .fast) (φu1 x) x)
    (hφv_d : ∀ x, HasDerivAt ((PF.five β hβ).phiV .fast) (φv1 x) x)
    (hφu1_c : ContinuousOn φu1 (Ici 0)) (hφv1_c : ContinuousOn φv1 (Ici 0))
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast)) (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (pφu1 : PolyGrowth φu1) (pφv1 : PolyGrowth φv1)
    (hφ_x2 : x2Norm (refA ν β) ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) ≤ √2)
    (hφd_norm : x2Norm (refA ν β) φu1 φv1 ≤ 12 * refP ν β) :
    let a := refA ν β
    let P := refP ν β
    let S := PF.five β hβ
    S.augYNormWithDeriv C.M (S.PhiAug .fast) (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤
      (16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
        (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)) * P := by
  set a := refA ν β
  set P := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E := profEvalE ν β
  set φu := S.phiU .fast
  set φv := S.phiV .fast
  set lam := S.eig .fast
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hlam_pos : 0 < lam := by nlinarith only [hlam_lo, hΩ₁, sq_pos_of_pos hP0]
  have hφu_c : ContinuousOn φu (Ici 0) := fun x _ => (hφu_d x).continuousAt.continuousWithinAt
  have hφv_c : ContinuousOn φv (Ici 0) := fun x _ => (hφv_d x).continuousAt.continuousWithinAt
  have hgw_eq := gw_strip_equiv ha0 hP0 (by linarith only [hCM10]) hlogP0.le (by linarith only [hcutM_lo]) hcutMp_2 haM_half
  have hH1_lo : (Np.eval a)⁻¹ ≤ P * gw a 1 := hH.1.1
  have hgw_inv : (gw a (cutPoint C.M P))⁻¹ ≤ 3 * Np.eval a * P := by
    have hNp_pos := Np.eval_pos ha0.le
    have h1 : (3 * Np.eval a * P)⁻¹ ≤ gw a (cutPoint C.M P) := by
      have h2 : (Np.eval a * P)⁻¹ ≤ gw a 1 := by
        calc (Np.eval a * P)⁻¹ = (Np.eval a)⁻¹ / P := by rw [mul_inv, div_eq_mul_inv]
          _ ≤ (P * gw a 1) / P := div_le_div_of_nonneg_right hH1_lo hP0.le
          _ = gw a 1 := mul_div_cancel_left₀ _ hP0.ne'
      have h3 : (3 * Np.eval a * P)⁻¹ ≤ gw a 1 / 3 := by
        rw [mul_assoc, mul_inv, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith only [h3, hgw_eq.2]
    rw [inv_le_comm₀ (gw_pos a _) (mul_pos (mul_pos (by norm_num) hNp_pos) hP0)]
    exact h1
  have hlen : 20 / P ≤ cutPoint C.M P - cutPoint (-C.M) P := by
    unfold cutPoint; rw [neg_mul]
    have heq : 1 + (C.M * Real.log P - innerC0) / P - (1 + (-(C.M * Real.log P) - innerC0) / P) =
        2 * C.M * Real.log P / P := by ring
    rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith only [hCM10, hlogP10]) hP0.le
  have hlen_pos : 0 < cutPoint C.M P - cutPoint (-C.M) P := lt_of_lt_of_le (by positivity) hlen
  have hsob_u := strip_sobolev_sq (xMm := cutPoint (-C.M) P) (xMp := cutPoint C.M P) ha0
    (by linarith only [hcutM_lo]) (by linarith only [hlen_pos])
    (fun x _ => hφu_d x) hφu1_c ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2))
    ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2))
  have hsob_v := strip_sobolev_sq (xMm := cutPoint (-C.M) P) (xMp := cutPoint C.M P) ha0
    (by linarith only [hcutM_lo]) (by linarith only [hlen_pos])
    (fun x _ => hφv_d x) hφv1_c ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))
    ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))
  have hxNu : xNorm a φu ≤ √2 :=
    (xNorm_le_x2Norm_left ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))).trans hφ_x2
  have hxNv : xNorm a φv ≤ √2 :=
    (xNorm_le_x2Norm_right ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))).trans hφ_x2
  have hxNu1 : xNorm a φu1 ≤ 12 * P :=
    (xNorm_le_x2Norm_left ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2)) ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))).trans hφd_norm
  have hxNv1 : xNorm a φv1 ≤ 12 * P :=
    (xNorm_le_x2Norm_right ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2)) ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))).trans hφd_norm
  have hNpa : 0 < Np.eval a := Np.eval_pos ha0.le
  have hgwM_pos : 0 < gw a (cutPoint C.M P) := gw_pos a _
  have hstrip_φ_pt : ∀ x ∈ Icc (cutPoint (-C.M) P) (cutPoint C.M P),
      max |φu x| |φv x| ≤ 12 * (1 + Np.eval a) * P := fun x hx => by
    have hlen_inv : (cutPoint C.M P - cutPoint (-C.M) P)⁻¹ ≤ P / 20 := by
      rw [inv_le_comm₀ hlen_pos (by positivity), inv_div]; exact hlen
    have hterm1 : (1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P))) * 2 ≤
        (3 / 10) * Np.eval a * P ^ 2 := by
      rw [one_div, mul_inv]
      have hm := mul_le_mul hlen_inv hgw_inv (inv_nonneg.mpr (gw_pos a _).le) (by positivity)
      nlinarith only [hm, Np.eval_pos ha0.le, sq_nonneg P]
    have hterm2 : (2 / gw a (cutPoint C.M P)) * √2 * (12 * P) ≤ 108 * Np.eval a * P ^ 2 := by
      rw [div_eq_mul_inv]
      have hsq2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hm1 : 2 * (gw a (cutPoint C.M P))⁻¹ ≤ 6 * Np.eval a * P := by linarith only [hgw_inv]
      have hm2 := mul_le_mul hm1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ 12 * P by positivity)
      nlinarith only [hm3, Np.eval_pos ha0.le, sq_nonneg P]
    have h144 : (3 / 10) * Np.eval a * P ^ 2 + 108 * Np.eval a * P ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
      nlinarith only [Np.eval_pos ha0.le, sq_nonneg (Np.eval a), sq_nonneg P]
    have hbu : |φu x| ≤ 12 * (1 + Np.eval a) * P := by
      have hs := hsob_u x hx
      have h1 : xNorm a φu ^ 2 ≤ 2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hxNu 2).trans_eq (Real.sq_sqrt (by norm_num))
      have h2 : xNorm a φu * xNorm a φu1 ≤ √2 * (12 * P) := mul_le_mul hxNu hxNu1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : φu x ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
        have ha' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P)) by positivity)
        have hb' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / gw a (cutPoint C.M P) by positivity)
        linarith only [hs, ha', hb', hterm1, hterm2, h144,
          show 2 / gw a (cutPoint C.M P) * xNorm a φu * xNorm a φu1 =
            2 / gw a (cutPoint C.M P) * (xNorm a φu * xNorm a φu1) by ring,
          show 2 / gw a (cutPoint C.M P) * (√2 * (12 * P)) =
            2 / gw a (cutPoint C.M P) * √2 * (12 * P) by ring]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    have hbv : |φv x| ≤ 12 * (1 + Np.eval a) * P := by
      have hs := hsob_v x hx
      have h1 : xNorm a φv ^ 2 ≤ 2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hxNv 2).trans_eq (Real.sq_sqrt (by norm_num))
      have h2 : xNorm a φv * xNorm a φv1 ≤ √2 * (12 * P) := mul_le_mul hxNv hxNv1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : φv x ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
        have ha' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P)) by positivity)
        have hb' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / gw a (cutPoint C.M P) by positivity)
        linarith only [hs, ha', hb', hterm1, hterm2, h144,
          show 2 / gw a (cutPoint C.M P) * xNorm a φv * xNorm a φv1 =
            2 / gw a (cutPoint C.M P) * (xNorm a φv * xNorm a φv1) by ring,
          show 2 / gw a (cutPoint C.M P) * (√2 * (12 * P)) =
            2 / gw a (cutPoint C.M P) * √2 * (12 * P) by ring]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    exact max_le hbu hbv
  have hstrip_eq : stripSet P C.M = Icc (cutPoint (-C.M) P) (cutPoint C.M P) :=
    stripSet_eq_Icc hP0 (by linarith only [hcutM_lo])
  have hstrip_ne : (stripSet P C.M).Nonempty := by
    rw [hstrip_eq]; exact ⟨cutPoint (-C.M) P, left_mem_Icc.mpr (by linarith only [hlen_pos])⟩
  have hsup_φ : stripSupFn P C.M φu φv ≤ 12 * (1 + Np.eval a) * P := by
    unfold stripSupFn; apply csSup_le (hstrip_ne.image _)
    rintro _ ⟨x, hx, rfl⟩; exact hstrip_φ_pt x (hstrip_eq ▸ hx)
  have hi_Eφu : IntegrableOn (fun x => (√(E x) * φu x) ^ 2 * gw a x) (Ioi 0) :=
    (((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)).const_mul (6 * P ^ 2)).mono'
      ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hφu_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
          Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (φu x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this))
  have hburn_φ : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * φu x) ≤ 4 * P := by
    have ha_rpow : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_zero _)
    have hxn : xNorm a (fun x => √(E x) * φu x) ≤ 4 * P := by
      have h1 : xNorm a (fun x => √(E x) * φu x) ≤ √6 * P * xNorm a φu := by
        unfold xNorm
        conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ √6 * P by positivity)]
        rw [← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
        apply Real.sqrt_le_sqrt
        refine setIntegral_mono_on hi_Eφu (((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)).const_mul _) measurableSet_Ioi fun x hx => ?_
        change (√(E x) * φu x) ^ 2 * gw a x ≤ (√6 * P) ^ 2 * (φu x ^ 2 * gw a x)
        rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (φu x)) (gw_pos a x).le)
        linarith only [this, show 6 * P ^ 2 * (φu x ^ 2 * gw a x) = 6 * P ^ 2 * φu x ^ 2 * gw a x by ring]
      have hsq12 : √6 * √2 ≤ 4 := by rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num
      calc xNorm a (fun x => √(E x) * φu x) ≤ √6 * P * √2 := h1.trans (mul_le_mul_of_nonneg_left hxNu (by positivity))
        _ = (√6 * √2) * P := by ring
        _ ≤ 4 * P := mul_le_mul_of_nonneg_right hsq12 hP0.le
    exact (mul_le_mul ha_rpow hxn (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hy0_φ : y0FnNorm a P C.M E φu φv ≤ 16 * (1 + Np.eval a) * P := by
    unfold y0FnNorm; nlinarith only [hsup_φ, hburn_φ, hNpa, hP0]
  have hpin := hpin_all ha0 hP0 (by nlinarith only [hCM10, hCM_le_CK, hlogP10]) hw'c h4c0 h4d0 hH.2.2.2.2.1
  have hcf_bd : |S.pinCoeff .fast| ≤ 12 * Cpin * (1 + Np.eval a) := by
    rw [pinCoeff_eq_pinFnAt S .fast]
    have h1 := hpin.2 φu φv (12 * (1 + Np.eval a) * P) fun x hx hη => by
      have hmem : x ∈ stripSet P C.M := ⟨hx, hη.trans (by nlinarith only [hCM10, hlogP10])⟩
      exact (le_max_right _ _).trans (hstrip_φ_pt x (hstrip_eq ▸ hmem))
    calc |pinFnAt wPin ν β φu φv| ≤ Cpin / P * (12 * (1 + Np.eval a) * P) := h1
      _ = 12 * Cpin * (1 + Np.eval a) := by field_simp [hP0.ne']
  have hkf_bd : |S.kMode .fast| ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) / P := by
    change |P * S.pinCoeff .fast / (lam + P)| ≤ _
    have hlamP : 0 < lam + P := by linarith only [hlam_pos, hP0]
    rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hlamP]
    have hden : (1 / 2) * Ω₁ * P ^ 2 ≤ lam + P := by linarith only [hlam_lo, hP0]
    calc P * |S.pinCoeff .fast| / (lam + P)
        ≤ P * (12 * Cpin * (1 + Np.eval a)) / ((1 / 2) * Ω₁ * P ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcf_bd hP0.le) (by positivity) hden
      _ = (24 * Cpin / Ω₁) * (1 + Np.eval a) / P := by field_simp [hP0.ne', hΩ₁.ne']; ring
  have hlamkf_bd : |lam * S.kMode .fast| ≤ 12 * Cpin * (1 + Np.eval a) * P := by
    unfold FiveModeData.kMode
    rw [show lam * (P * S.pinCoeff .fast / (lam + P)) = (lam / (lam + P)) * (P * S.pinCoeff .fast) by ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hlam_pos (by linarith only [hlam_pos, hP0])), abs_of_pos hP0]
    have hfrac : lam / (lam + P) ≤ 1 := (div_le_one (by linarith only [hlam_pos, hP0])).mpr (by linarith only [hP0])
    calc lam / (lam + P) * (P * |S.pinCoeff .fast|) ≤ 1 * (P * (12 * Cpin * (1 + Np.eval a))) :=
          mul_le_mul hfrac (mul_le_mul_of_nonneg_left hcf_bd hP0.le) (by positivity) zero_le_one
      _ = 12 * Cpin * (1 + Np.eval a) * P := by ring
  have hFa_u_c : ContinuousOn (refFaU ν β) (Ici 0) := (continuousOn_id.mul hf'c).neg
  have hFa_v_c : ContinuousOn (refFaV ν β) (Ici 0) := ((continuousOn_id.mul hw'c).neg).sub continuousOn_const
  have hFa_sup : stripSupFn P C.M (refFaU ν β) (refFaV ν β) ≤ 2 * P := by
    unfold stripSupFn; apply csSup_le (hstrip_ne.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hηZ : |etaCoord P x| ≤ C.K * Real.log P := hx.2.trans (mul_le_mul_of_nonneg_right hCM_le_CK hlogP0.le)
    have h5 := hH.2.2.2.2.1 x hx.1 hηZ
    have hdth : |deriv innerTheta (etaCoord P x)| ≤ 1 := by
      rw [(hasDerivAt_innerTheta _).deriv, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos _)))]
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (innerF_lt_one (by linarith [innerTheta_pos (etaCoord P x)])).le
    have hu5 : |refFaU ν β x| ≤ 2 * P := by
      have h1 : |refFaU ν β x / P| ≤ 1 + Np.eval a / P := by
        have := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h5
        have htri := abs_sub_abs_le_abs_sub (refFaU ν β x / P) (-(deriv innerTheta (etaCoord P x)))
        rw [abs_neg] at htri; linarith only [this, htri, hdth]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at h1
      have hr : (1 + Np.eval a / P) * P = P + Np.eval a := by field_simp [hP0.ne']
      linarith only [h1, hr, hNp_P]
    have hv5 : |refFaV ν β x| ≤ 2 * P := by
      have h1 : |refFaV ν β x / P| ≤ 1 + Np.eval a / P := by
        have := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
        have htri := abs_sub_abs_le_abs_sub (refFaV ν β x / P) (deriv innerTheta (etaCoord P x))
        linarith only [this, htri, hdth]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at h1
      have hr : (1 + Np.eval a / P) * P = P + Np.eval a := by field_simp [hP0.ne']
      linarith only [h1, hr, hNp_P]
    exact max_le hu5 hv5
  have hFa_x2_bd : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Np.eval a * P := by
    have h7 : x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
        x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Np.eval a * P := hH.2.2.2.2.2.2.1.1
    linarith only [h7, x2Norm_nonneg a (refF0U ν β) (refF0V ν β), x2Norm_nonneg a (refSdotU ν β) (refSdotV ν β)]
  have hFa_fd : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hrep_Fa := ouRep_refColAt_eq S hf'c hw'c ⟨Np.eval a * P, hH.2.2.2.2.2.2.2.2.2⟩
  have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
    unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
  have hi_Fau : IntegrableOn (fun x => refFaU ν β x ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (refColAt ν β a).1)
    have hcongr : Integrable (fun x => refFaU ν β x ^ 2) (ouMeasure a) :=
      hmem.congr (((ouRep_spec D.ha hFa_fd.1).2.1.and hae_pos).mono fun x ⟨h1, hpos⟩ => by
        change ‖((refColAt ν β a).1 : ℝ → ℂ) x‖ ^ 2 = refFaU ν β x ^ 2
        rw [h1, (hrep_Fa x hpos.le).1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
    exact IntegrableOn.congr_fun hcongr' (fun x _ => by rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]) measurableSet_Ioi
  have hi_Fav : IntegrableOn (fun x => refFaV ν β x ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (refColAt ν β a).2)
    have hcongr : Integrable (fun x => refFaV ν β x ^ 2) (ouMeasure a) :=
      hmem.congr (((ouRep_spec D.ha hFa_fd.2).2.1.and hae_pos).mono fun x ⟨h1, hpos⟩ => by
        change ‖((refColAt ν β a).2 : ℝ → ℂ) x‖ ^ 2 = refFaV ν β x ^ 2
        rw [h1, (hrep_Fa x hpos.le).2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
    exact IntegrableOn.congr_fun hcongr' (fun x _ => by rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]) measurableSet_Ioi
  have hi_EFau : IntegrableOn (fun x => (√(E x) * refFaU ν β x) ^ 2 * gw a x) (Ioi 0) :=
    (hi_Fau.const_mul (6 * P ^ 2)).mono'
      ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hFa_u_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
          Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (refFaU ν β x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this))
  have hFa_y0 : y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤ (2 + 3 * Np.eval a) * P ^ 2 := by
    have ha_rpow : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_zero _)
    have hxn : xNorm a (fun x => √(E x) * refFaU ν β x) ≤ 3 * Np.eval a * P ^ 2 := by
      have h1 : xNorm a (fun x => √(E x) * refFaU ν β x) ≤ √6 * P * xNorm a (refFaU ν β) := by
        unfold xNorm
        conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ √6 * P by positivity)]
        rw [← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
        apply Real.sqrt_le_sqrt
        refine setIntegral_mono_on hi_EFau (hi_Fau.const_mul _) measurableSet_Ioi fun x hx => ?_
        change (√(E x) * refFaU ν β x) ^ 2 * gw a x ≤ (√6 * P) ^ 2 * (refFaU ν β x ^ 2 * gw a x)
        rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (refFaU ν β x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this
      have h2 : xNorm a (refFaU ν β) ≤ Np.eval a * P := (xNorm_le_x2Norm_left hi_Fau hi_Fav).trans hFa_x2_bd
      have hsq6 : √6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc xNorm a (fun x => √(E x) * refFaU ν β x) ≤ √6 * P * (Np.eval a * P) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 3 * P * (Np.eval a * P) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq6 hP0.le) (by positivity)
        _ = 3 * Np.eval a * P ^ 2 := by ring
    unfold y0FnNorm
    have hb : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * refFaU ν β x) ≤ 3 * Np.eval a * P ^ 2 :=
      (mul_le_mul ha_rpow hxn (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    nlinarith only [hFa_sup, hb, hP1]
  have hφ_fd : R10.pairFormDomain D.ha (S.phi .fast : H2Space a) := R10.pairFormDomain.of_ouDomain (S.phi .fast).2
  have hrep_φ : ∀ x ≥ 0, ouRep D.ha (S.phi .fast : H2Space a).1 x = (φu x : ℂ) ∧
      ouRep D.ha (S.phi .fast : H2Space a).2 x = (φv x : ℂ) := fun x hx => by
    have hr := S.hphi_real .fast x hx
    refine ⟨Complex.ext (by simp [φu, FiveModeData.phiU, abs_of_nonneg hx]) (by simp [hr.1]),
      Complex.ext (by simp [φv, FiveModeData.phiV, abs_of_nonneg hx]) (by simp [hr.2])⟩
  have hy0_Phi : R10.y0Norm D.ha D.prof P C.M (S.PhiAug .fast).1 ≤
      y0FnNorm a P C.M E φu φv + |S.kMode .fast| * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) := by
    have hsub : (S.PhiAug .fast).1 = (S.phi .fast : H2Space a) + (-(S.kMode .fast : ℂ)) • refColAt ν β a := by
      change (S.phi .fast : H2Space a) - (S.kMode .fast : ℂ) • refColAt ν β a = _
      rw [neg_smul, sub_eq_add_neg]
    rw [hsub]
    have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := P) (M := C.M) hP0 hφ_fd (hFa_fd.smul (-(S.kMode .fast : ℂ)))
    have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0 (-(S.kMode .fast : ℂ)) hFa_fd
    rw [y0Norm_eq_y0FnNorm_of_real hφ_fd (fun x hx => (hrep_φ x hx).1) (fun x hx => (hrep_φ x hx).2)] at h1
    rw [y0Norm_eq_y0FnNorm_of_real hFa_fd (fun x hx => (hrep_Fa x hx).1) (fun x hx => (hrep_Fa x hx).2),
      norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith only [h1, h2]
  have hprod_kf : |S.kMode .fast| * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
      (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P := by
    have hm := mul_le_mul hkf_bd hFa_y0 (y0FnNorm_nonneg ha0 P C.M E _ _) (by positivity)
    have h1 : (24 * Cpin / Ω₁) * (1 + Np.eval a) / P * ((2 + 3 * Np.eval a) * P ^ 2) =
        (24 * Cpin / Ω₁) * (1 + Np.eval a) * (2 + 3 * Np.eval a) * P := by field_simp [hP0.ne']
    have h2 : 2 + 3 * Np.eval a ≤ 3 * (1 + Np.eval a) := by linarith only [hNpa]
    have h3 : (24 * Cpin / Ω₁) * (1 + Np.eval a) * (2 + 3 * Np.eval a) * P ≤
        (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) by positivity)
      have := mul_le_mul_of_nonneg_right this hP0.le
      linarith only [this, show (24 * Cpin / Ω₁) * (1 + Np.eval a) * (3 * (1 + Np.eval a)) * P =
        (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P by ring]
    linarith only [hm, h1, h3]
  have hkf_P : |S.kMode .fast| ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) * P :=
    hkf_bd.trans (div_le_self (by positivity) hP1 |>.trans (le_mul_of_one_le_right (by positivity) hP1))
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  change R10.y0Norm D.ha D.prof P C.M (S.PhiAug .fast).1 + ‖(S.kMode .fast : ℂ)‖ +
      ‖(((lam * S.kMode .fast : ℝ) : ℂ))‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  linarith only [hy0_Phi, hy0_φ, hprod_kf, hkf_P, hlamkf_bd]

/-- Fast row-derivative bound (`uc8:fast`, conclusion 5) in terms of explicit constants. -/
private lemma uc8_fast_row_part {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hβ : βmin ≤ β)
    {Ω₁ cf Cfive Cfast Cpar Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hμ0 : 0 < refMu ν β) (hμa : refMu ν β ≤ refA ν β / 4)
    (hΩ₁ : 0 < Ω₁) (hcf : 0 < cf) (hCfive : 0 < Cfive) (hCfast : 0 < Cfast)
    (hCpar : 0 < Cpar) (hNpar_pos : 0 < Npar_val)
    (hlam_lo : (1 / 2) * Ω₁ * (refP ν β) ^ 2 ≤ (PF.five β hβ).eig .fast)
    (h8a : 8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2)
    (hexp_P : Real.exp (-(cf * refP ν β)) ≤ Ω₁ * (refP ν β) ^ 2 / 32)
    (hfc : ContinuousOn (profF ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hprofE_c : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF_c : Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hE_hot2 : ∀ x ≥ 2, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2 / x ^ 2)
    (hEf_glob : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * (refP ν β) ^ 2)
    (hEf_hot2 : ∀ x ≥ 2, profEvalE ν β x * profF ν β x ≤ Real.exp (-(cf * refP ν β)) * (1 + x)⁻¹)
    (hadot_bd : |refDot (refA ν) β| ≤ 3)
    (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * (refP ν β) ^ 2)
    (hpsi_f : ‖(PF.five β hβ).psi .fast‖ ≤ Cfive)
    (hSf_fast : ‖(PF.five β hβ).reducedRes .fast‖ ≤ Cfast * (refP ν β) ^ (-2 : ℝ))
    (hphi_sm : ContDiff ℝ ∞ ((PF.five β hβ).phiU .fast) ∧ ContDiff ℝ ∞ ((PF.five β hβ).phiV .fast))
    (hpsi_real : ∀ u v : ℝ → ℝ,
      ((PF.five β hβ).psi .fast (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
        R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast)) (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (hφ_x_norm : x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x)
      (fun x => x * (PF.five β hβ).phiV .fast x) ≤ 60 * √(Ω₁⁻¹))
    {Ru Rv : ℝ → ℝ} (hRu : Continuous Ru) (hRv : Continuous Rv)
    (pRu : PolyGrowth Ru) (pRv : PolyGrowth Rv)
    (hQ_inst : ∀ (Y : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) (α : ℝ),
      (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0,
        |Ru x - α * (PF.five β hβ).phiU .fast x| + |Rv x - α * (PF.five β hβ).phiV .fast x| ≤ Cg * (1 + x) ^ kg) →
      ((PF.five β hβ).eig .fast : ℂ) • (Y : H2Space (refA ν β)) - (PF.coupled β hβ).linOp Y =
        (R10.toLpOU (refA ν β) (fun x => ((Ru x - α * (PF.five β hβ).phiU .fast x : ℝ) : ℂ)),
         R10.toLpOU (refA ν β) (fun x => ((Rv x - α * (PF.five β hβ).phiV .fast x : ℝ) : ℂ))) →
      ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 x‖ +
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1) x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2) x‖ ≤ CY * (1 + x) ^ kY) :
    let a := refA ν β
    |modeLdotSjR PF β hβ .fast Ru Rv| ≤
      Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar_val) * Cfast) *
      x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  set a := refA ν β
  set P := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set φu := S.phiU .fast
  set φv := S.phiV .fast
  set lam := S.eig .fast
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlam_pos : 0 < lam := by
    have hlo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := hlam_lo
    nlinarith only [hlo, hΩ₁, sq_pos_of_pos hP0]
  have hlam_ge_a8 : a / 8 ≤ lam := by
    have hlo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := hlam_lo
    have h8 : 8 * a ≤ Ω₁ * P ^ 2 := h8a
    linarith only [hlo, h8, ha0]
  have hφu_c : ContinuousOn φu (Ici 0) := hphi_sm.1.continuous.continuousOn
  have hφv_c : ContinuousOn φv (Ici 0) := hphi_sm.2.continuous.continuousOn
  have hRu_c : ContinuousOn Ru (Ici 0) := hRu.continuousOn
  have hRv_c : ContinuousOn Rv (Ici 0) := hRv.continuousOn
  set RX : H2Space a := (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
  set NR := x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x)
  have hNR_nn : 0 ≤ NR := Real.sqrt_nonneg _
  have hRX_norm : ‖RX‖ ≤ NR := by
    have h1 := norm_pair_toLpOU_le_x2Norm
      (memLp_of_polyGrowth ha0 hRu_c pRu).1 (memLp_of_polyGrowth ha0 hRv_c pRv).1
    have h2 : x2Norm a Ru Rv ≤ NR := by
      unfold NR x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on (((pRu.pow 2).add (pRv.pow 2)).integrableOn ha0 ((hRu_c.pow 2).add (hRv_c.pow 2)))
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2)))
        measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      nlinarith only [h1x, sq_nonneg (Ru x), sq_nonneg (Rv x)]
    exact h1.trans h2
  set αf : ℝ := (S.psi .fast RX).re
  have hψR_eq : S.psi .fast RX = (αf : ℂ) := Complex.ext rfl (hpsi_real Ru Rv)
  have hαf_bd : |αf| ≤ Cfive * NR :=
    (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hpsi_f hRX_norm (norm_nonneg _) hCfive.le))
  obtain ⟨hYdom, hYeq⟩ := reducedRes_dom_and_eq S .fast RX
  set Y : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨S.reducedRes .fast RX, hYdom⟩
  set gu : ℝ → ℝ := fun x => Ru x - αf * φu x
  set gv : ℝ → ℝ := fun x => Rv x - αf * φv x
  have hgu_c : Continuous gu := hRu.sub (continuous_const.mul hphi_sm.1.continuous)
  have hgv_c : Continuous gv := hRv.sub (continuous_const.mul hphi_sm.2.continuous)
  have pgu : PolyGrowth gu := pRu.sub (pφu.const_mul αf)
  have pgv : PolyGrowth gv := pRv.sub (pφv.const_mul αf)
  have hguv_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg := by
    obtain ⟨C1, k1, hC1⟩ := pgu; obtain ⟨C2, k2, hC2⟩ := pgv
    refine ⟨max C1 0 + max C2 0, max k1 k2, fun x hx => ?_⟩
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1 : |gu x| ≤ max C1 0 * (1 + x) ^ max k1 k2 :=
      (hC1 x hx).trans (mul_le_mul (le_max_left C1 0) (pow_le_pow_right₀ h1x (le_max_left k1 k2)) (by positivity) (le_max_right C1 0))
    have h2 : |gv x| ≤ max C2 0 * (1 + x) ^ max k1 k2 :=
      (hC2 x hx).trans (mul_le_mul (le_max_left C2 0) (pow_le_pow_right₀ h1x (le_max_right k1 k2)) (by positivity) (le_max_right C2 0))
    linarith only [h1, h2]
  have hgu_mem := (memLp_of_polyGrowth ha0 hgu_c.continuousOn pgu).1
  have hgv_mem := (memLp_of_polyGrowth ha0 hgv_c.continuousOn pgv).1
  have hφ_toLp : (S.phi .fast : H2Space a) =
      (R10.toLpOU a (fun x => (φu x : ℂ)), R10.toLpOU a (fun x => (φv x : ℂ))) :=
    pair_eq_toLpOU_of_real D.ha
      ⟨mem_formDomain_of_ouDomain D.ha ⟨(S.phi .fast : H2Space a).1, (Submodule.mem_prod.mp (S.phi .fast).2).1⟩,
       mem_formDomain_of_ouDomain D.ha ⟨(S.phi .fast : H2Space a).2, (Submodule.mem_prod.mp (S.phi .fast).2).2⟩⟩
      (S.hphi_real .fast)
  have hYeq_g : (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) := by
    rw [hYeq, hψR_eq, hφ_toLp]
    have hRu_m := (memLp_of_polyGrowth ha0 hRu_c pRu).1
    have hRv_m := (memLp_of_polyGrowth ha0 hRv_c pRv).1
    have hφu_m := (memLp_of_polyGrowth ha0 hφu_c pφu).1
    have hφv_m := (memLp_of_polyGrowth ha0 hφv_c pφv).1
    apply Prod.ext
    · change R10.toLpOU a (fun x => (Ru x : ℂ)) - (αf : ℂ) • R10.toLpOU a (fun x => (φu x : ℂ)) =
        R10.toLpOU a (fun x => (gu x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hφu_m, R10.toLpOU_eq_of_memLp hgu_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hRu_m.toLp _) ((αf : ℂ) • hφu_m.toLp _),
        Lp.coeFn_smul (αf : ℂ) (hφu_m.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRu_m, MeasureTheory.MemLp.coeFn_toLp hφu_m,
        MeasureTheory.MemLp.coeFn_toLp hgu_mem] with x c1 c2 c3 c4 c5
      rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, c4, c5]
      simp [gu, Complex.ofReal_sub, Complex.ofReal_mul]
    · change R10.toLpOU a (fun x => (Rv x : ℂ)) - (αf : ℂ) • R10.toLpOU a (fun x => (φv x : ℂ)) =
        R10.toLpOU a (fun x => (gv x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hφv_m, R10.toLpOU_eq_of_memLp hgv_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hRv_m.toLp _) ((αf : ℂ) • hφv_m.toLp _),
        Lp.coeFn_smul (αf : ℂ) (hφv_m.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRv_m, MeasureTheory.MemLp.coeFn_toLp hφv_m,
        MeasureTheory.MemLp.coeFn_toLp hgv_mem] with x c1 c2 c3 c4 c5
      rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, c4, c5]
      simp [gv, Complex.ofReal_sub, Complex.ofReal_mul]
  obtain ⟨Yu1, Yu2, Yv1, Yv2, hYu_d, hYu1_d, hYv_d, hYv1_d, hYu2_c, hYv2_c, hYu10, hYv10, hYre_d, hYode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c lam Y gu gv
      hgu_c.continuousOn hgv_c.continuousOn hgu_mem hgv_mem hYeq_g
  obtain ⟨pYu, pYu1, pYu2, pYv, pYv1, pYv2⟩ := polyGrowth_of_ouRep_bound D hν0 ha0 hP0 lam Y gu gv
    (hQ_inst Y αf hguv_poly hYeq_g) hguv_poly hEf_pos hE_glob hEf_glob hYu2_c hYv2_c hYu10 hYv10 hYre_d hYode
  set Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
  set Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
  have hYu_c : ContinuousOn Yu (Ici 0) := fun x _ => (hYu_d x).continuousAt.continuousWithinAt
  have hYv_c : ContinuousOn Yv (Ici 0) := fun x _ => (hYv_d x).continuousAt.continuousWithinAt
  have hYu1_c : ContinuousOn Yu1 (Ici 0) := fun x hx => (hYu1_d x hx).continuousAt.continuousWithinAt
  have hYv1_c : ContinuousOn Yv1 (Ici 0) := fun x hx => (hYv1_d x hx).continuousAt.continuousWithinAt
  have ⟨_, hY_en2⟩ := fast_weighted_energy hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hlam_lo h8a hexp_P
    hEc hfc hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    (fun x _ => hYu_d x) hYu1_d (fun x _ => hYv_d x) hYv1_d hYu2_c hYv2_c
    pYu pYu1 pYu2 pYv pYv1 pYv2 hYu10 hYv10 (fun x hx => (hYode x hx).1) (fun x hx => (hYode x hx).2)
  have hY_x2 : x2Norm a Yu Yv ≤ √2 * Cfast * P ^ (-2 : ℝ) * NR := by
    have h1 := x2Norm_ouRep_re_le (D := D) Y
    have h2 : ‖(Y : H2Space a)‖ ≤ Cfast * P ^ (-2 : ℝ) * NR :=
      (ContinuousLinearMap.le_opNorm (S.reducedRes .fast) RX).trans
        (mul_le_mul hSf_fast hRX_norm (norm_nonneg _) (by positivity))
    calc x2Norm a Yu Yv ≤ √2 * ‖(Y : H2Space a)‖ := h1
      _ ≤ √2 * (Cfast * P ^ (-2 : ℝ) * NR) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = √2 * Cfast * P ^ (-2 : ℝ) * NR := by ring
  have hxg_bd : x2Norm a (fun x => x * gu x) (fun x => x * gv x) ≤ (1 + 60 * Cfive * √(Ω₁⁻¹)) * NR := by
    have htri := x2Norm_add_le (a := a) (u1 := fun x => x * Ru x) (u2 := fun x => (-αf) * (x * φu x))
      (v1 := fun x => x * Rv x) (v2 := fun x => (-αf) * (x * φv x))
      (continuous_id.mul hRu).measurable
      (continuous_const.mul (continuous_id.mul hphi_sm.1.continuous)).measurable
      (continuous_id.mul hRv).measurable
      (continuous_const.mul (continuous_id.mul hphi_sm.2.continuous)).measurable
      ((((PolyGrowth.id'.mul pRu).pow 2).add ((PolyGrowth.id'.mul pRv).pow 2)).integrableOn ha0
        (((continuousOn_id.mul hRu_c).pow 2).add ((continuousOn_id.mul hRv_c).pow 2)))
      ((((((PolyGrowth.id'.mul pφu).const_mul (-αf)).pow 2).add
        (((PolyGrowth.id'.mul pφv).const_mul (-αf)).pow 2)).integrableOn ha0
        (((continuousOn_const.mul (continuousOn_id.mul hφu_c)).pow 2).add
          ((continuousOn_const.mul (continuousOn_id.mul hφv_c)).pow 2))))
    have heq_g : (fun x => x * gu x) = (fun x => x * Ru x + (-αf) * (x * φu x)) ∧
        (fun x => x * gv x) = (fun x => x * Rv x + (-αf) * (x * φv x)) :=
      ⟨funext fun x => by unfold gu; ring, funext fun x => by unfold gv; ring⟩
    rw [heq_g.1, heq_g.2]
    rw [x2Norm_const_mul, abs_neg] at htri
    have hxR : x2Norm a (fun x => x * Ru x) (fun x => x * Rv x) ≤ NR := by
      unfold NR x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on ((((PolyGrowth.id'.mul pRu).pow 2).add ((PolyGrowth.id'.mul pRv).pow 2)).integrableOn ha0
          (((continuousOn_id.mul hRu_c).pow 2).add ((continuousOn_id.mul hRv_c).pow 2)))
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2)))
        measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have h1 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      nlinarith only [h1, sq_nonneg (Ru x), sq_nonneg (Rv x)]
    have h2 : |αf| * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ≤ 60 * Cfive * √(Ω₁⁻¹) * NR := by
      have hm := mul_le_mul hαf_bd hφ_x_norm (Real.sqrt_nonneg _) (by positivity)
      linarith only [hm, show Cfive * NR * (60 * √(Ω₁⁻¹)) = 60 * Cfive * √(Ω₁⁻¹) * NR by ring]
    linarith only [htri, hxR, h2]
  have hY_xd : x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ≤
      (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR := by
    have hamgm : x2Norm a (fun x => x * gu x) (fun x => x * gv x) *
          x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ≤
        (lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ^ 2 +
          lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 := by
      have hsq := sq_nonneg (√(lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) -
          √(lam⁻¹) * x2Norm a (fun x => x * gu x) (fun x => x * gv x))
      have hrt : √(lam / 4) * √(lam⁻¹) = 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity), show lam / 4 * lam⁻¹ = (1 / 2) ^ 2 by field_simp [hlam_pos.ne']; ring,
          Real.sqrt_sq (by norm_num)]
      have hsq1 : (√(lam / 4)) ^ 2 = lam / 4 := Real.sq_sqrt (by positivity)
      have hsq2 : (√(lam⁻¹)) ^ 2 = lam⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hlam_pos.le)
      have hexp : (√(lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) -
            √(lam⁻¹) * x2Norm a (fun x => x * gu x) (fun x => x * gv x)) ^ 2 =
          (√(lam / 4)) ^ 2 * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ^ 2 -
          2 * (√(lam / 4) * √(lam⁻¹)) * (x2Norm a (fun x => x * gu x) (fun x => x * gv x) *
            x2Norm a (fun x => x * Yu x) (fun x => x * Yv x)) +
          (√(lam⁻¹)) ^ 2 * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 := by ring
      rw [hsq1, hsq2, hrt] at hexp
      linarith only [hsq, hexp]
    have hνY : (2 / 3) * x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2 ≤
        lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 +
          (1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2 := by
      have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x)))
      linarith only [ha', hY_en2, hamgm]
    have hlam_inv : lam⁻¹ ≤ 2 * Ω₁⁻¹ * P ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast,
        show 2 * Ω₁⁻¹ * (P ^ 2)⁻¹ = ((1 / 2) * Ω₁ * P ^ 2)⁻¹ by field_simp [hΩ₁.ne', hP0.ne']]
      exact inv_anti₀ (by positivity) hlam_lo
    have hPinv2 : P ^ (-2 : ℝ) = (P⁻¹) ^ 2 := by
      rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast, inv_pow]
    have hterm1 : (3 / 2) * (lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2) ≤
        (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 := by
      have h1 := pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hxg_bd 2
      have h2 := mul_le_mul hlam_inv h1 (sq_nonneg _) (by positivity)
      rw [hPinv2] at h2
      have h3 : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 =
          4 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)]; ring
      have h4 : 0 ≤ Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2 := by positivity
      have h2' : (3 / 2) * (lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2) ≤
          3 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) := by
        linarith only [h2, show 2 * Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2 =
          2 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) by ring]
      rw [h3]; linarith only [h2', h4]
    have hterm2 : (3 / 2) * ((1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2) ≤ (25 * Cfast * P⁻¹ * NR) ^ 2 := by
      have h1 := pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hY_x2 2
      have h2 : (√2 * Cfast * P ^ (-2 : ℝ) * NR) ^ 2 = 2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hPinv2, ← pow_mul]
      rw [h2] at h1
      have h3 : (1 + 200 * P ^ 2) * (2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2) ≤ 402 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by
        have hP24 : P ^ 2 * (P⁻¹) ^ 4 = (P⁻¹) ^ 2 := by field_simp [hP0.ne']
        have hP14 : (P⁻¹) ^ 4 ≤ (P⁻¹) ^ 2 := by
          have : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
          have : (P⁻¹) ^ 2 ≤ 1 := by nlinarith only [this, inv_pos.mpr hP0]
          nlinarith only [this, sq_nonneg (P⁻¹ ^ 2)]
        have h4 : (1 + 200 * P ^ 2) * (P⁻¹) ^ 4 ≤ 201 * (P⁻¹) ^ 2 := by
          have e : (1 + 200 * P ^ 2) * (P⁻¹) ^ 4 = (P⁻¹) ^ 4 + 200 * (P ^ 2 * (P⁻¹) ^ 4) := by ring
          rw [e, hP24]; linarith only [hP14]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Cfast ^ 2 * NR ^ 2 by positivity)
        linarith only [h5, show (1 + 200 * P ^ 2) * (2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2) =
          2 * Cfast ^ 2 * NR ^ 2 * ((1 + 200 * P ^ 2) * (P⁻¹) ^ 4) by ring,
          show 2 * Cfast ^ 2 * NR ^ 2 * (201 * (P⁻¹) ^ 2) = 402 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 by ring]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 200 * P ^ 2 by positivity)
      have h5 : (3 / 2) * ((1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2) ≤ 603 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by
        linarith only [h3, h4]
      have h6 : (25 * Cfast * P⁻¹ * NR) ^ 2 = 625 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by ring
      rw [h6]; nlinarith only [h5, sq_nonneg Cfast, sq_nonneg P⁻¹, sq_nonneg NR]
    have hsq_all : x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2 ≤
        ((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2 := by
      have hA : 0 ≤ 2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR := by positivity
      have hB : 0 ≤ 25 * Cfast * P⁻¹ * NR := by positivity
      have hcomb : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 + (25 * Cfast * P⁻¹ * NR) ^ 2 ≤
          ((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2 := by
        have e : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR =
            2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR + 25 * Cfast * P⁻¹ * NR := by ring
        rw [e]; nlinarith only [mul_nonneg hA hB]
      linarith only [hνY, hterm1, hterm2, hcomb]
    calc x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x)
        = √(x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ √(((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2) := Real.sqrt_le_sqrt hsq_all
      _ = (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR := Real.sqrt_sq (by positivity)
  have hLdot_Y := linOpDotPt_norm_le hν23 ha0 hP0 hCpar hNpar_pos hμa hadot_bd hμdot_bd
    hEdot_m hEfdot_m hEdot_glob (fun x _ => ⟨hYu_d x, hYv_d x⟩) hYu_c hYv_c hYu1_c hYv1_c
    pYu pYv pYu1 pYv1
  unfold modeLdotSjR FiveModeData.psiFn
  have h1 : |(S.psi .fast (R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ)))).re| ≤
      Cfive * ‖((R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ))) : H2Space a)‖ :=
    (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hpsi_f (norm_nonneg _)))
  have hPinv1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hP2_inv : P ^ (-2 : ℝ) * P ^ 2 = 1 := by
    rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  have hP2_1 : P ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast]
    exact inv_le_one_of_one_le₀ (by nlinarith only [hP1])
  have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht1 : 3 * x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ≤
      3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * NR := by
    have hm := mul_le_mul_of_nonneg_left hY_xd (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPinv1
      (show 0 ≤ 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) by positivity)) hNR_nn
    linarith only [hm, h2, mul_one (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast))]
  have ht2 : (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a Yu Yv ≤
      (4 * Cpar * a + 10 * Npar_val) * Cfast * NR := by
    have h2 : x2Norm a Yu Yv ≤ 2 * Cfast * P ^ (-2 : ℝ) * NR := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hCfast.le)
        (mul_nonneg (Real.rpow_nonneg hP0.le (-2 : ℝ)) hNR_nn)
      linarith only [hY_x2, this]
    have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Cpar * a + 5 * Npar_val * P ^ 2 by positivity)
    have hA : 2 * Cpar * a * (2 * Cfast * P ^ (-2 : ℝ) * NR) ≤ 4 * Cpar * a * Cfast * NR := by
      have := mul_le_mul_of_nonneg_left hP2_1 (show 0 ≤ 4 * Cpar * a * Cfast * NR by positivity)
      linarith only [this]
    have hB : 5 * Npar_val * P ^ 2 * (2 * Cfast * P ^ (-2 : ℝ) * NR) = 10 * Npar_val * Cfast * NR := by
      have e : 5 * Npar_val * P ^ 2 * (2 * Cfast * P ^ (-2 : ℝ) * NR) =
          (10 * Npar_val * Cfast * NR) * (P ^ (-2 : ℝ) * P ^ 2) := by ring
      rw [e, hP2_inv, mul_one]
    linarith only [hm, hA, hB]
  have hcomb := h1.trans (mul_le_mul_of_nonneg_left (hLdot_Y.trans (add_le_add ht1 ht2)) hCfive.le)
  linarith only [hcomb, show Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * NR +
      (4 * Cpar * a + 10 * Npar_val) * Cfast * NR) =
      Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar_val) * Cfast) * NR by ring]

/-- Fast connection coefficient bound (`uc8:fast`, conclusion 4) in terms of explicit constants. -/
private lemma uc8_fast_gamma_part {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hβ : βmin ≤ β)
    {Ω₁ Cfast Cpar Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha0 : 0 < refA ν β) (hP1 : 1 ≤ refP ν β)
    (hμa : refMu ν β ≤ refA ν β / 4)
    (hΩ₁ : 0 < Ω₁) (hCfast : 0 < Cfast) (hCpar : 0 < Cpar) (hNpar_pos : 0 < Npar_val)
    (hadot_bd : |refDot (refA ν) β| ≤ 3)
    (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * (refP ν β) ^ 2)
    (hSf_fast : ‖(PF.five β hβ).reducedRes .fast‖ ≤ Cfast * (refP ν β) ^ (-2 : ℝ))
    {φu1 φv1 : ℝ → ℝ}
    (hφu_d : ∀ x : ℝ, HasDerivAt ((PF.five β hβ).phiU .fast) (φu1 x) x)
    (hφv_d : ∀ x : ℝ, HasDerivAt ((PF.five β hβ).phiV .fast) (φv1 x) x)
    (hφu1_c : ContinuousOn φu1 (Ici 0)) (hφv1_c : ContinuousOn φv1 (Ici 0))
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast)) (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (pφu1 : PolyGrowth φu1) (pφv1 : PolyGrowth φv1)
    (hφ_x2 : x2Norm (refA ν β) ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) ≤ √2)
    (hφ_x_norm : x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x)
      (fun x => x * (PF.five β hβ).phiV .fast x) ≤ 60 * √(Ω₁⁻¹))
    (hφ_xd_norm : x2Norm (refA ν β) (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 25 * refP ν β)
    (hgamma_id :
      2 * (modeGamma PF β .fast *
        (‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
          ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ^ 2) +
        (inner ℂ ((PF.five β hβ).phi .fast : H2Space (refA ν β)).1
          ((PF.five β hβ).reducedRes .fast
            (R10.toLpOU (refA ν β) (fun x => (linOpDotPtU ν β ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) x : ℂ)),
             R10.toLpOU (refA ν β) (fun x => (linOpDotPtV ν β ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) x : ℂ)))).1 +
         inner ℂ ((PF.five β hβ).phi .fast : H2Space (refA ν β)).2
          ((PF.five β hβ).reducedRes .fast
            (R10.toLpOU (refA ν β) (fun x => (linOpDotPtU ν β ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) x : ℂ)),
             R10.toLpOU (refA ν β) (fun x => (linOpDotPtV ν β ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) x : ℂ)))).2).re) =
        (refDot (refA ν) β / 2) *
          x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x) (fun x => x * (PF.five β hβ).phiV .fast x) ^ 2) :
    |modeGamma PF β .fast| ≤
      2 * Cfast * (75 + 4 * Cpar * refA ν β + 10 * Npar_val) + 2700 * Ω₁⁻¹ := by
  let a := refA ν β
  let P := refP ν β
  let S := PF.five β hβ
  let φu := S.phiU .fast
  let φv := S.phiV .fast
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hφu_c : ContinuousOn φu (Ici 0) := fun x _ => (hφu_d x).continuousAt.continuousWithinAt
  have hφv_c : ContinuousOn φv (Ici 0) := fun x _ => (hφv_d x).continuousAt.continuousWithinAt
  let LdotPhiF : H2Space a :=
    (R10.toLpOU a (fun x => (linOpDotPtU ν β φu φv x : ℂ)),
     R10.toLpOU a (fun x => (linOpDotPtV ν β φu φv x : ℂ)))
  let nSq : ℝ := ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
  have hnSq_ge : 1 ≤ nSq := by
    have h1 : ‖(S.phi .fast : H2Space a)‖ = 1 := S.hnorm_fast
    rw [Prod.norm_def] at h1
    rcases max_cases ‖(S.phi .fast : H2Space a).1‖ ‖(S.phi .fast : H2Space a).2‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h1; show 1 ≤ ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
      rw [h1]; nlinarith only [sq_nonneg ‖(S.phi .fast : H2Space a).2‖]
    · rw [hm] at h1; show 1 ≤ ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
      rw [h1]; nlinarith only [sq_nonneg ‖(S.phi .fast : H2Space a).1‖]
  have hLdot_φ := linOpDotPt_norm_le hν23 ha0 hP0 hCpar hNpar_pos hμa hadot_bd hμdot_bd
    hEdot_m hEfdot_m hEdot_glob (fun x _ => ⟨hφu_d x, hφv_d x⟩) hφu_c hφv_c hφu1_c hφv1_c
    pφu pφv pφu1 pφv1
  have hLdot_φ_bd : ‖LdotPhiF‖ ≤ (75 + 4 * Cpar * a + 10 * Npar_val) * P ^ 2 := by
    have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 : 3 * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 75 * P ^ 2 := by
      nlinarith only [hφ_xd_norm, hP1]
    have h2 : (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a φu φv ≤
        (4 * Cpar * a + 10 * Npar_val) * P ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left (hφ_x2.trans hsq2) (show 0 ≤ 2 * Cpar * a + 5 * Npar_val * P ^ 2 by positivity)
      have hP2 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
      have h4 : 4 * Cpar * a ≤ 4 * Cpar * a * P ^ 2 := le_mul_of_one_le_right (by positivity) hP2
      linarith only [h3, h4]
    linarith only [hLdot_φ, h1, h2]
  have hSf_Ldot : ‖S.reducedRes .fast LdotPhiF‖ ≤ Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) := by
    have h1 := (ContinuousLinearMap.le_opNorm (S.reducedRes .fast) LdotPhiF).trans
      (mul_le_mul hSf_fast hLdot_φ_bd (norm_nonneg _) (by positivity))
    have hP2 : P ^ (-2 : ℝ) * P ^ 2 = 1 := by
      rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
    have h2 : Cfast * P ^ (-2 : ℝ) * ((75 + 4 * Cpar * a + 10 * Npar_val) * P ^ 2) =
        Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) * (P ^ (-2 : ℝ) * P ^ 2) := by ring
    rw [h2, hP2, mul_one] at h1; exact h1
  have hinner_bd : |(inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
      inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re| ≤
      2 * ‖S.reducedRes .fast LdotPhiF‖ := by
    have h1 : ‖(S.phi .fast : H2Space a).1‖ ≤ 1 := by rw [← S.hnorm_fast]; exact le_max_left _ _
    have h2 : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := by rw [← S.hnorm_fast]; exact le_max_right _ _
    have h3 : ‖(S.reducedRes .fast LdotPhiF).1‖ ≤ ‖S.reducedRes .fast LdotPhiF‖ := le_max_left _ _
    have h4 : ‖(S.reducedRes .fast LdotPhiF).2‖ ≤ ‖S.reducedRes .fast LdotPhiF‖ := le_max_right _ _
    calc |(inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
            inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re|
        ≤ ‖inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
            inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2‖ := Complex.abs_re_le_norm _
      _ ≤ ‖inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1‖ +
            ‖inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2‖ := norm_add_le _ _
      _ ≤ ‖(S.phi .fast : H2Space a).1‖ * ‖(S.reducedRes .fast LdotPhiF).1‖ +
            ‖(S.phi .fast : H2Space a).2‖ * ‖(S.reducedRes .fast LdotPhiF).2‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ 1 * ‖S.reducedRes .fast LdotPhiF‖ + 1 * ‖S.reducedRes .fast LdotPhiF‖ :=
          add_le_add (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one) (mul_le_mul h2 h4 (norm_nonneg _) zero_le_one)
      _ = 2 * ‖S.reducedRes .fast LdotPhiF‖ := by ring
  have hrhs_bd : |(refDot (refA ν) β / 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2| ≤
      5400 * Ω₁⁻¹ := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (x2Norm a (fun x => x * φu x) (fun x => x * φv x)))]
    have hsq : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 3600 * Ω₁⁻¹ := by
      calc x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2
          ≤ (60 * √(Ω₁⁻¹)) ^ 2 := pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hφ_x_norm 2
        _ = 3600 * Ω₁⁻¹ := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)]; norm_num
    have h1 : |refDot (refA ν) β| / 2 ≤ 3 / 2 := by linarith only [hadot_bd]
    calc |refDot (refA ν) β| / 2 * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2
        ≤ (3 / 2) * (3600 * Ω₁⁻¹) := mul_le_mul h1 hsq (sq_nonneg _) (by norm_num)
      _ = 5400 * Ω₁⁻¹ := by ring
  have hmul : 2 * nSq * |modeGamma PF β .fast| ≤
      2 * |(inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
          inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re| +
      |(refDot (refA ν) β / 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2| := by
    have hre : 2 * (modeGamma PF β .fast * nSq) =
        (refDot (refA ν) β / 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 -
          2 * (inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
            inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re := by
      linarith only [hgamma_id]
    have habs : |2 * (modeGamma PF β .fast * nSq)| = 2 * nSq * |modeGamma PF β .fast| := by
      rw [show 2 * (modeGamma PF β .fast * nSq) = (2 * nSq) * modeGamma PF β .fast by ring,
        abs_mul, abs_of_pos (by linarith only [hnSq_ge])]
    rw [← habs, hre]
    have h1 := abs_sub ((refDot (refA ν) β / 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2)
      (2 * (inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
        inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re)
    rw [abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith only [h1]
  have h2 : 2 * |modeGamma PF β .fast| ≤ 2 * nSq * |modeGamma PF β .fast| := by
    nlinarith only [hnSq_ge, abs_nonneg (modeGamma PF β .fast)]
  linarith only [h2, hmul, hinner_bd, hSf_Ldot, hrhs_bd]

set_option maxHeartbeats 600000 in
/-- Polynomial dominance helper bundling the 3 `N.eval a` bounds in `uc8_fast_of`. -/
private lemma uc8_fast_poly_dom {a Cfive Cfast Cpin Cpar Ω₁ : ℝ} {Np Npar : PosPoly}
    (ha1 : 1 ≤ a) (hCfive : 0 < Cfive) (hCfast : 0 < Cfast) (hCpin : 0 < Cpin)
    (hCpar : 0 < Cpar) (hΩ₁ : 0 < Ω₁) :
    let C0 : ℝ := max Cfive Cfast + 1
    let Dmax : ℕ := max (2 * Np.deg + 2) (Npar.deg + 2)
    let K_coef : ℝ :=
      (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
        (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) * 5000
    have hK_pos : 0 < K_coef := by
      have _hC0 : 0 < C0 := by positivity
      have _hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
      have _hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
      positivity
    let N : PosPoly := polyDom K_coef hK_pos Dmax
    (16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
      (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)) ≤ N.eval a ∧
    2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ ≤ N.eval a ∧
    Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
      (4 * Cpar * a + 10 * Npar.eval a) * Cfast) ≤ N.eval a := by
  intro C0 Dmax K_coef hK_pos N
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hC0 : 0 < C0 := by positivity
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  have hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
  have hNpa : 0 < Np.eval a := Np.eval_pos ha0.le
  have hCfive_C0 : Cfive ≤ 1 + C0 := by linarith only [le_max_left Cfive Cfast]
  have hCfast_C0 : Cfast ≤ 1 + C0 := by linarith only [le_max_right Cfive Cfast]
  have hNp_dom : 1 + Np.eval a ≤ (1 + Np.eval 1) * a ^ Np.deg := by
    have h1 : Np.eval a ≤ Np.eval 1 * a ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h2 : (1 : ℝ) ≤ 1 * a ^ Np.deg := by rw [one_mul]; exact one_le_pow₀ ha1
    linarith only [h1, h2]
  have hNpar_dom : Npar.eval a ≤ Npar.eval 1 * a ^ Npar.deg := PosPoly.eval_le_eval_one_mul_pow Npar ha1
  have haD1 : a ≤ a ^ Dmax := by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ Dmax by omega)
  have haDp : a ^ Npar.deg ≤ a ^ Dmax := pow_le_pow_right₀ ha1 (by omega)
  have haD2p : a ^ (2 * Np.deg) ≤ a ^ Dmax := pow_le_pow_right₀ ha1 (by omega)
  have h1a : (1 : ℝ) ≤ a ^ Dmax := one_le_pow₀ ha1
  have hA : 1 ≤ 1 + C0 := by linarith only [hC0]
  have hB : 1 ≤ 1 + Cpin := by linarith only [hCpin]
  have hC : 1 ≤ 1 + Cpar := by linarith only [hCpar]
  have hD : 1 ≤ 1 + Ω₁⁻¹ := by linarith only [inv_pos.mpr hΩ₁]
  have hE : 1 ≤ 1 + √(Ω₁⁻¹) := by linarith only [Real.sqrt_nonneg (Ω₁⁻¹)]
  have hF : 1 ≤ (1 + Np.eval 1) ^ 2 := by nlinarith only [hNp1]
  have hG : 1 ≤ 1 + Npar.eval 1 := by linarith only [hNpar1]
  let P1 : ℝ := (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
      (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)
  have hK_eq : K_coef = P1 * 5000 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hsq : (1 + Np.eval a) ^ 2 ≤ (1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg) := by
      calc (1 + Np.eval a) ^ 2 ≤ ((1 + Np.eval 1) * a ^ Np.deg) ^ 2 := pow_le_pow_left₀ (by positivity) hNp_dom 2
        _ = (1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg) := by rw [mul_pow, ← pow_mul, mul_comm Np.deg 2]
    have h1le : 1 + Np.eval a ≤ (1 + Np.eval a) ^ 2 := by nlinarith only [hNpa]
    have hcoef : (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval 1) ^ 2 ≤ K_coef := by
      have hc1 : 16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin ≤ 200 * (1 + Cpin) * (1 + Ω₁⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith only [hCpin, inv_pos.mpr hΩ₁]
      have hf1 : 1 ≤ (1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by nlinarith only [hA]) hC) hE) hG
      have hstep := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (1 + Np.eval 1))
      have hstep2 : 200 * (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 ≤ K_coef := by
        have h1' : (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 200 ≤
            ((1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1)) *
              ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 5000) := by
          have hp : 0 ≤ (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 := by positivity
          nlinarith only [hf1, hp]
        linarith only [h1', show ((1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1)) *
            ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 5000) = K_coef by unfold K_coef; ring]
      linarith only [hstep, hstep2]
    calc 16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
          (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)
        ≤ (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval a) ^ 2 := by
          have hc : 0 ≤ Cpin / Ω₁ := by positivity
          have he : 16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
              (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a) =
              (16 + 24 * (Cpin / Ω₁) + 12 * Cpin) * (1 + Np.eval a) +
              (72 * (Cpin / Ω₁)) * (1 + Np.eval a) ^ 2 := by ring
          have hf : (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval a) ^ 2 =
              (16 + 24 * (Cpin / Ω₁) + 12 * Cpin) * (1 + Np.eval a) ^ 2 +
              (72 * (Cpin / Ω₁)) * (1 + Np.eval a) ^ 2 := by ring
          rw [he, hf]
          have hm := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 16 + 24 * (Cpin / Ω₁) + 12 * Cpin by positivity)
          linarith only [hm]
      _ ≤ (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * ((1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval 1) ^ 2) * a ^ (2 * Np.deg) := by ring
      _ ≤ K_coef * a ^ Dmax := mul_le_mul hcoef haD2p (by positivity) hK_pos.le
      _ ≤ N.eval a := polyDom_eval_ge hK_pos Dmax ha1
  · have h1 : 2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ ≤
        (150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹) * a ^ Dmax := by
      have ht1 : 150 * Cfast ≤ 150 * (1 + C0) * a ^ Dmax := by
        calc 150 * Cfast ≤ 150 * (1 + C0) := by linarith only [hCfast_C0]
          _ ≤ 150 * (1 + C0) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht2 : 8 * Cfast * Cpar * a ≤ 8 * (1 + C0) * Cpar * a ^ Dmax := by
        calc 8 * Cfast * Cpar * a = 8 * Cpar * (Cfast * a) := by ring
          _ ≤ 8 * Cpar * ((1 + C0) * a ^ Dmax) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 haD1 ha0.le (by positivity)) (by positivity)
          _ = 8 * (1 + C0) * Cpar * a ^ Dmax := by ring
      have ht3 : 20 * Cfast * Npar.eval a ≤ 20 * (1 + C0) * Npar.eval 1 * a ^ Dmax := by
        have hNp_le : Npar.eval a ≤ Npar.eval 1 * a ^ Dmax :=
          hNpar_dom.trans (mul_le_mul_of_nonneg_left haDp hNpar1.le)
        calc 20 * Cfast * Npar.eval a = 20 * (Cfast * Npar.eval a) := by ring
          _ ≤ 20 * ((1 + C0) * (Npar.eval 1 * a ^ Dmax)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 hNp_le (Npar.eval_pos ha0.le).le (by positivity)) (by norm_num)
          _ = 20 * (1 + C0) * Npar.eval 1 * a ^ Dmax := by ring
      have ht4 : 2700 * Ω₁⁻¹ ≤ 2700 * Ω₁⁻¹ * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      linarith only [ht1, ht2, ht3, ht4,
        show 2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ =
          150 * Cfast + 8 * Cfast * Cpar * a + 20 * Cfast * Npar.eval a + 2700 * Ω₁⁻¹ by ring,
        show (150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹) * a ^ Dmax =
          150 * (1 + C0) * a ^ Dmax + 8 * (1 + C0) * Cpar * a ^ Dmax +
          20 * (1 + C0) * Npar.eval 1 * a ^ Dmax + 2700 * Ω₁⁻¹ * a ^ Dmax by ring]
    have h2 : 150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹ ≤ K_coef := by
      have h1' : 1 ≤ (1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hE) hF
      have hBCD : 1 ≤ (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hD) hG
      have hCD : 1 ≤ (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := one_le_mul_of_one_le_of_one_le hD hG
      have hAB : 1 + C0 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        rw [mul_assoc, mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hA]) (by rwa [← mul_assoc])
      have hAC : (1 + C0) * Cpar ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        calc (1 + C0) * Cpar ≤ (1 + C0) * (1 + Cpar) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + Cpar) * ((1 + Ω₁⁻¹) * (1 + Npar.eval 1)) := le_mul_of_one_le_right (by positivity) hCD
          _ = _ := by ring
      have hAD : (1 + C0) * Npar.eval 1 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        have hBC : 1 ≤ (1 + Cpar) * (1 + Ω₁⁻¹) := one_le_mul_of_one_le_of_one_le hC hD
        calc (1 + C0) * Npar.eval 1 ≤ (1 + C0) * (1 + Npar.eval 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + Npar.eval 1) * ((1 + Cpar) * (1 + Ω₁⁻¹)) := le_mul_of_one_le_right (by positivity) hBC
          _ = _ := by ring
      have hAE : Ω₁⁻¹ ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        have hABD : 1 ≤ (1 + C0) * (1 + Cpar) * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hC) hG
        calc Ω₁⁻¹ ≤ 1 + Ω₁⁻¹ := by linarith
          _ ≤ (1 + Ω₁⁻¹) * ((1 + C0) * (1 + Cpar) * (1 + Npar.eval 1)) := le_mul_of_one_le_right (by linarith only [hD]) hABD
          _ = _ := by ring
      have h2' : 150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹ ≤
          (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000 := by
        have hnn : 0 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by positivity
        linarith only [hAB, hAC, hAD, hAE, hnn,
          show 8 * (1 + C0) * Cpar = 8 * ((1 + C0) * Cpar) by ring,
          show 20 * (1 + C0) * Npar.eval 1 = 20 * ((1 + C0) * Npar.eval 1) by ring]
      have h3' : (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000 ≤
          ((1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) *
            ((1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000) :=
        le_mul_of_one_le_left (by positivity) h1'
      linarith only [h2', h3', show ((1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) *
          ((1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000) = K_coef by unfold K_coef; ring]
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans (polyDom_eval_ge hK_pos Dmax ha1)
  · have hsqrt_sq : √(Ω₁⁻¹) * √(Ω₁⁻¹) = Ω₁⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hΩ₁.le)
    have hNpara : 0 ≤ Npar.eval a := (Npar.eval_pos ha0.le).le
    have hbr : 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar.eval a) * Cfast ≤
        (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax := by
      have h1 : 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) =
          6 * √(Ω₁⁻¹) + 360 * Cfive * (√(Ω₁⁻¹) * √(Ω₁⁻¹)) + 75 * Cfast := by ring
      rw [h1, hsqrt_sq]
      have ht1 : 6 * √(Ω₁⁻¹) ≤ 6 * √(Ω₁⁻¹) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht2 : 360 * Cfive * Ω₁⁻¹ ≤ 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax := by
        calc 360 * Cfive * Ω₁⁻¹ ≤ 360 * (1 + C0) * Ω₁⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith only [hCfive_C0]) (inv_nonneg.mpr hΩ₁.le)
          _ ≤ 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht3 : 75 * Cfast ≤ 75 * (1 + C0) * a ^ Dmax := by
        calc 75 * Cfast ≤ 75 * (1 + C0) := by linarith only [hCfast_C0]
          _ ≤ 75 * (1 + C0) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht4 : 4 * Cpar * a * Cfast ≤ 4 * Cpar * (1 + C0) * a ^ Dmax := by
        calc 4 * Cpar * a * Cfast = 4 * Cpar * (Cfast * a) := by ring
          _ ≤ 4 * Cpar * ((1 + C0) * a ^ Dmax) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 haD1 ha0.le (by positivity)) (by positivity)
          _ = 4 * Cpar * (1 + C0) * a ^ Dmax := by ring
      have ht5 : 10 * Npar.eval a * Cfast ≤ 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax := by
        have hNp_le : Npar.eval a ≤ Npar.eval 1 * a ^ Dmax :=
          hNpar_dom.trans (mul_le_mul_of_nonneg_left haDp hNpar1.le)
        calc 10 * Npar.eval a * Cfast = 10 * (Cfast * Npar.eval a) := by ring
          _ ≤ 10 * ((1 + C0) * (Npar.eval 1 * a ^ Dmax)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 hNp_le hNpara (by positivity)) (by norm_num)
          _ = 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax := by ring
      linarith only [ht1, ht2, ht3, ht4, ht5,
        show (4 * Cpar * a + 10 * Npar.eval a) * Cfast = 4 * Cpar * a * Cfast + 10 * Npar.eval a * Cfast by ring,
        show (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax =
          6 * √(Ω₁⁻¹) * a ^ Dmax + 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax + 75 * (1 + C0) * a ^ Dmax +
          4 * Cpar * (1 + C0) * a ^ Dmax + 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax by ring]
    have hbr2 : (1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
        10 * Npar.eval 1 * (1 + C0)) ≤ K_coef := by
      have hrest : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hB hC) hD) hE) hF) hG
      have h1 : (1 + C0) * √(Ω₁⁻¹) ≤ P1 := by
        have h1' : 1 ≤ (1 + C0) * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hA hB) hC) hD) hF) hG
        calc (1 + C0) * √(Ω₁⁻¹) ≤ (1 + C0) * (1 + √(Ω₁⁻¹)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + √(Ω₁⁻¹)) * ((1 + C0) * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h1'
          _ = P1 := by ring
      have h2 : (1 + C0) ^ 2 * Ω₁⁻¹ ≤ P1 := by
        have h2' : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC) hE) hF) hG
        calc (1 + C0) ^ 2 * Ω₁⁻¹ ≤ (1 + C0) ^ 2 * (1 + Ω₁⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Ω₁⁻¹) * ((1 + Cpin) * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h2'
          _ = P1 := by ring
      have h3 : (1 + C0) ^ 2 ≤ P1 := by
        calc (1 + C0) ^ 2 ≤ (1 + C0) ^ 2 * ((1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (sq_nonneg _) hrest
          _ = P1 := by ring
      have h4 : (1 + C0) ^ 2 * Cpar ≤ P1 := by
        have h4' : 1 ≤ (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hD) hE) hF) hG
        calc (1 + C0) ^ 2 * Cpar ≤ (1 + C0) ^ 2 * (1 + Cpar) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Cpar) * ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h4'
          _ = P1 := by ring
      have h5 : (1 + C0) ^ 2 * Npar.eval 1 ≤ P1 := by
        have h5' : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC) hD) hE) hF
        calc (1 + C0) ^ 2 * Npar.eval 1 ≤ (1 + C0) ^ 2 * (1 + Npar.eval 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Npar.eval 1) * ((1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) :=
              le_mul_of_one_le_right (by positivity) h5'
          _ = P1 := by ring
      have hexp : (1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) =
          6 * ((1 + C0) * √(Ω₁⁻¹)) + 360 * ((1 + C0) ^ 2 * Ω₁⁻¹) + 75 * ((1 + C0) ^ 2) +
          4 * ((1 + C0) ^ 2 * Cpar) + 10 * ((1 + C0) ^ 2 * Npar.eval 1) := by ring
      have hP1_nn : 0 ≤ P1 := by positivity
      rw [hexp, hK_eq]; linarith only [h1, h2, h3, h4, h5, hP1_nn]
    have hmul := mul_le_mul hCfive_C0 hbr (by positivity) (by positivity)
    calc Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
            (4 * Cpar * a + 10 * Npar.eval a) * Cfast)
        ≤ (1 + C0) * ((6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
            10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax) := hmul
      _ = ((1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
            10 * Npar.eval 1 * (1 + C0))) * a ^ Dmax := by ring
      _ ≤ K_coef * a ^ Dmax := mul_le_mul_of_nonneg_right hbr2 (by positivity)
      _ ≤ N.eval a := polyDom_eval_ge hK_pos Dmax ha1

private lemma uc8_fast_of_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh : ℝ) (_hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ' D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
          (∀ (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (α : ℝ),
            (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0,
              |Ru x - α * S.phiU .fast x| + |Rv x - α * S.phiV .fast x| ≤ Cg * (1 + x) ^ kg) →
            (S.eig .fast : ℂ) • (Y : H2Space a) - D.linOp Y =
              (R10.toLpOU a (fun x => ((Ru x - α * S.phiU .fast x : ℝ) : ℂ)),
               R10.toLpOU a (fun x => ((Rv x - α * S.phiV .fast x : ℝ) : ℂ))) →
            ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
              ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
              ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
                CY * (1 + x) ^ kY) →
          |modeLdotSjR PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨Ω₁, Cfive, Nfive, βfive, hΩ₁, hCfive, _, hfive_all⟩ := hfive
  obtain ⟨Cfast, Cpar, Npar, βfast, hCfast, hCpar, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨Cpin, hCpin, hpin_all⟩ := pin_bounds_of_H5 PF.hwPin Np
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hCM_le_CK : C.M ≤ C.K := by
    have := C.hK_ge_M; linarith [abs_nonneg innerC0, hCM10]
  let C0 : ℝ := max Cfive Cfast + 1
  have hC0_pos : 0 < C0 := by positivity
  let Dmax : ℕ := max (2 * Np.deg + 2) (Npar.deg + 2)
  let K_coef : ℝ :=
    (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
      (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) * 5000
  have hK_pos : 0 < K_coef := by
    have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
    have hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
    positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  obtain ⟨β0, hβ0_min, hβ0⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive Npar Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, β0, hC0_pos, hβ0_min, fun β hβ hβs hH hQ' => ?_⟩
  obtain ⟨hβfive, hβfast, hβreg, hβsc, hlogP10, hCfK, hηh_Z, hCf_hot, hexp_min,
    h4M, haM_half, h8a, hNfive_Ω, h4c0, h4d0, hNp_P, hH2_sm, hcut7K, hCK_c0⟩ := hβ0 β hβs
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let E := profEvalE ν β
  let f := profF ν β
  let φu := S.phiU .fast
  let φv := S.phiV .fast
  let lam := S.eig .fast
  have hfive_b := hfive_all β hβ hβfive
  have hfast_b := hfast_all β hβ hβfast
  obtain ⟨ha5, hP8, _, _, _, _, hμ0, hμa, hEf_pos, hfc, hf'c, hwc, hw'c, hEc, hprofE_c, hprofF_c, hhot_reg⟩ :=
    hreg_all β hβreg
  have hsc_b := hsc_all β hβsc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  obtain ⟨a', ha'd, ha'_lo, ha'_hi, -⟩ := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadot_bd : |refDot (refA ν) β| ≤ 3 := by
    unfold refDot; rw [ha'd.deriv, abs_le]; constructor <;> linarith only [ha'_lo, ha'_hi]
  have hlam_lo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := by
    have h1 := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2 : Ω₁ / 2 ≤ lam / P ^ 2 := by linarith only [h1, hNfive_Ω]
    linarith only [(le_div_iff₀ (sq_pos_of_pos hP0)).mp h2]
  have hlam_ge_a8 : a / 8 ≤ lam := by
    have h8 : 8 * a ≤ Ω₁ * P ^ 2 := h8a; linarith only [hlam_lo, h8, ha0]
  have hcut7_le_K : cutPoint 7 P ≤ cutPoint C.K P := by
    unfold cutPoint; linarith only [div_le_div_of_nonneg_right hcut7K hP0.le]
  have hcut1_le_K : 1 ≤ cutPoint C.K P := by
    unfold cutPoint; linarith only [div_nonneg hCK_c0 hP0.le]
  have ⟨hE_glob, hEf_glob⟩ := profile_E_Ef_global hν12 hν1 ha5 hP8 hCf hcf hH hEf_pos
    (fun x hx => (hhot_reg x hx).2.2) hCfK hH2_sm hcut7_le_K hcut1_le_K hηh_Z hCf_hot
    (le_trans hexp_min (min_le_left _ _))
  have hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) P := by
    unfold cutPoint; rw [neg_mul]
    have h1 : -(P / 4) ≤ -(C.M * Real.log P) - innerC0 := by
      have := le_abs_self innerC0; linarith only [h4M, this]
    have h2 : -(1 / 4 : ℝ) ≤ (-(C.M * Real.log P) - innerC0) / P :=
      (le_div_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcutMp_2 : cutPoint C.M P ≤ 2 := by
    unfold cutPoint
    have h1 : C.M * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4M, this]
    have h2 : (C.M * Real.log P - innerC0) / P ≤ 1 / 4 :=
      (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcut7_2 : cutPoint 7 P ≤ 2 := by
    have h1 : cutPoint 7 P ≤ cutPoint C.M P := cutPoint_mono hP1 (by linarith only [hCM10])
    linarith only [h1, hcutMp_2]
  have hE_hot2 : ∀ x ≥ 2, E x ≤ 6 * P ^ 2 / x ^ 2 := fun x hx => (hhot_reg x (hcut7_2.trans hx)).2.2
  have hEf_hot2 : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹ := fun x hx => (hH.2.2.1.2 x hx).2.2
  have hriesz_f : ‖rieszP D.res (lam : ℂ) (S.rad .fast)‖ ≤ Cfive := hfive_b.2.2.2.2.2.2.2.2.2.2.2.2
  have hpsi_f : ‖S.psi .fast‖ ≤ Cfive := by
    apply ContinuousLinearMap.opNorm_le_bound _ hCfive.le; intro U
    have h1 : ‖S.psi .fast U‖ = ‖rieszP D.res (lam : ℂ) (S.rad .fast) U‖ := by
      rw [S.hpsi_riesz .fast U, norm_smul, S.hnorm_fast, mul_one]
    rw [h1]; exact (ContinuousLinearMap.le_opNorm _ U).trans (mul_le_mul_of_nonneg_right hriesz_f (norm_nonneg U))
  have hpsi_f_C0 : ‖S.psi .fast‖ ≤ C0 := hpsi_f.trans (by linarith only [le_max_left Cfive Cfast])
  have hSf_fast : ‖S.reducedRes .fast‖ ≤ Cfast * P ^ (-2 : ℝ) := reducedRes_norm_le_of_sphere S .fast hfast_b.1
  have hSf_C0 : ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) :=
    hSf_fast.trans (mul_le_mul_of_nonneg_right (by linarith only [le_max_right Cfive Cfast]) (Real.rpow_nonneg hP0.le _))
  have hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * μ := hfast_b.2.1.1
  have hEdot_m := hfast_b.2.1.2.1
  have hEfdot_m := hfast_b.2.1.2.2.1
  have hEdot_glob := hfast_b.2.1.2.2.2.1
  obtain ⟨hphi_sm_all, _, _, _, hpsi_real_all, hgamma_id, _, _⟩ := hfast_b.2.2.1
  have hphi_sm := hphi_sm_all .fast (by simp [unstableModes])
  have hpsi_real := hpsi_real_all .fast (by simp [unstableModes])
  have hphi_eq : (lam : ℂ) • (S.phi .fast : H2Space a) - D.linOp (S.phi .fast) =
      (R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)), R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ))) := by
    rw [S.hphi_eig .fast, sub_self]
    have h0 : R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
      have hm : MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure a) := MemLp.zero
      rw [Complex.ofReal_zero, R10.toLpOU_eq_of_memLp hm]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (Lp.coeFn_zero _ _ _).symm)
    rw [h0]; rfl
  have h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
    rw [show (fun _ : ℝ => ((0 : ℝ) : ℂ)) = (0 : ℝ → ℂ) from funext fun _ => Complex.ofReal_zero]
    exact MemLp.zero
  obtain ⟨φu1, φu2, φv1, φv2, hφu_d, hφu1_d, hφv_d, hφv1_d, hφu2_c, hφv2_c, hφu10, hφv10, hφre_d, hφode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c lam (S.phi .fast) (fun _ => 0) (fun _ => 0)
      continuousOn_const continuousOn_const h0_mem h0_mem hphi_eq
  obtain ⟨pφu, pφu1, pφu2, pφv, pφv1, pφv2⟩ := polyGrowth_of_qualHypQ' hν0 ha0 hP0 hQ' lam hlam_ge_a8
    (S.phi .fast) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    ⟨0, 0, fun _ _ => by simp⟩ hphi_eq hEf_pos hE_glob hEf_glob hφu2_c hφv2_c hφu10 hφv10 hφre_d hφode
  have ⟨hφ_en1, hφ_en2⟩ := fast_weighted_energy hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hlam_lo h8a
    (le_trans hexp_min (min_le_right _ _)) hEc hfc hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    (fun x _ => hφu_d x) hφu1_d (fun x _ => hφv_d x) hφv1_d hφu2_c hφv2_c
    pφu pφu1 pφu2 pφv pφv1 pφv2 hφu10 hφv10 (fun x hx => (hφode x hx).1) (fun x hx => (hφode x hx).2)
  have hφ_x2 : x2Norm a φu φv ≤ √2 := by
    have h1 := x2Norm_ouRep_re_le (D := D) (S.phi .fast)
    rwa [S.hnorm_fast, mul_one] at h1
  have hφ_x2_sq : x2Norm a φu φv ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hφ_x2 2).trans_eq (Real.sq_sqrt (by norm_num))
  have h0_x2 : x2Norm a (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = 0 := by unfold x2Norm; simp
  have h0x_x2 : x2Norm a (fun x => x * (0 : ℝ)) (fun x => x * (0 : ℝ)) = 0 := by unfold x2Norm; simp
  rw [h0_x2, zero_mul, zero_add] at hφ_en1
  rw [h0x_x2, zero_mul, zero_add] at hφ_en2
  change ν * x2Norm a φu1 φv1 ^ 2 ≤ 40 * P ^ 2 * x2Norm a φu φv ^ 2 at hφ_en1
  change lam / 4 * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 +
      ν * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤
    (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 at hφ_en2
  have hφd_norm : x2Norm a φu1 φv1 ≤ 12 * P := by
    have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a φu1 φv1))
    have h1 : (2 / 3) * x2Norm a φu1 φv1 ^ 2 ≤ 80 * P ^ 2 := by nlinarith only [ha', hφ_en1, hφ_x2_sq, sq_nonneg P]
    have h2 : x2Norm a φu1 φv1 ^ 2 ≤ (12 * P) ^ 2 := by nlinarith only [h1, sq_nonneg P]
    calc x2Norm a φu1 φv1 = √(x2Norm a φu1 φv1 ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((12 * P) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 12 * P := Real.sqrt_sq (by positivity)
  have hφ_x_norm : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ≤ 60 * √(Ω₁⁻¹) := by
    have h1 : (lam / 4) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 * P ^ 2 := by
      have hnn : 0 ≤ ν * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 := by positivity
      have h12 : (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 ≤ 402 * P ^ 2 := by nlinarith only [hφ_x2_sq, hP8]
      linarith only [hφ_en2, hnn, h12]
    have h2 : ((1 / 8) * Ω₁ * P ^ 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 * P ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (1 / 8) * Ω₁ * P ^ 2 ≤ lam / 4 by linarith only [hlam_lo])
        (sq_nonneg (x2Norm a (fun x => x * φu x) (fun x => x * φv x)))
      linarith only [this, h1]
    have h3 : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ (60 * √(Ω₁⁻¹)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)]
      have h4 : (1 / 8) * Ω₁ * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 := by
        nlinarith only [h2, sq_pos_of_pos hP0]
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hΩ₁.le)
      have h6 : Ω₁⁻¹ * (1 / 8 * Ω₁ * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2) =
          (1 / 8) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 := by field_simp [hΩ₁.ne']
      linarith only [h5, h6, inv_pos.mpr hΩ₁]
    calc x2Norm a (fun x => x * φu x) (fun x => x * φv x)
        = √(x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((60 * √(Ω₁⁻¹)) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 60 * √(Ω₁⁻¹) := Real.sqrt_sq (by positivity)
  have hφ_xd_norm : x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 25 * P := by
    have hnn : 0 ≤ (lam / 4) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 := by
      have hlam_pos : 0 < lam := by nlinarith only [hlam_lo, hΩ₁, sq_pos_of_pos hP0]
      positivity
    have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x)))
    have h12 : (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 ≤ 402 * P ^ 2 := by nlinarith only [hφ_x2_sq, hP8]
    have h1 : (2 / 3) * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤ 402 * P ^ 2 := by
      linarith only [hφ_en2, hnn, ha', h12]
    have h2 : x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤ (25 * P) ^ 2 := by nlinarith only [h1, sq_nonneg P]
    calc x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x)
        = √(x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((25 * P) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 25 * P := Real.sqrt_sq (by positivity)
  have hφu1_c : ContinuousOn φu1 (Ici 0) := fun x hx => (hφu1_d x hx).continuousAt.continuousWithinAt
  have hφv1_c : ContinuousOn φv1 (Ici 0) := fun x hx => (hφv1_d x hx).continuousAt.continuousWithinAt
  obtain ⟨hdom3, hdom4, hdom5⟩ := uc8_fast_poly_dom (Np := Np) (Npar := Npar) ha1 hCfive hCfast hCpin hCpar hΩ₁
  have h3_aug : S.augYNormWithDeriv C.M (S.PhiAug .fast) (((lam * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P :=
    (uc8_fast_aug_part PF C hβ hΩ₁ hCpin hH ha5 hP8 hCM10 hCM_le_CK hlogP10
      hcutM_lo hcutMp_2 haM_half h4c0 h4d0 hNp_P hlam_lo hEf_pos hE_glob hf'c hw'c hEc
      (fun {_ _ _ _} => hpin_all) hφu_d hφv_d hφu1_c hφv1_c pφu pφv pφu1 pφv1 hφ_x2 hφd_norm).trans
      (mul_le_mul_of_nonneg_right hdom3 hP0.le)
  have h4_gamma : |modeGamma PF β .fast| ≤ N.eval a :=
    (uc8_fast_gamma_part PF hβ hν23 ha0 hP1 hμa hΩ₁ hCfast hCpar (Npar.eval_pos ha0.le)
      hadot_bd hμdot_bd hEdot_m hEfdot_m hEdot_glob hSf_fast hφu_d hφv_d hφu1_c hφv1_c
      pφu pφv pφu1 pφv1 hφ_x2 hφ_x_norm hφ_xd_norm (by linarith only [hgamma_id])).trans hdom4
  refine ⟨hpsi_f_C0, hSf_C0, h3_aug, h4_gamma, fun Ru Rv hRu hRv pRu pRv hQ_inst => ?_⟩
  exact (uc8_fast_row_part PF hβ hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hCfive hCfast hCpar
    (Npar.eval_pos ha0.le) hlam_lo h8a (le_trans hexp_min (min_le_right _ _))
    hfc hEc hprofE_c hprofF_c hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    hadot_bd hμdot_bd hEdot_m hEfdot_m hEdot_glob hpsi_f hSf_fast hphi_sm hpsi_real
    pφu pφv hφ_x_norm hRu hRv pRu pRv hQ_inst).trans
    (mul_le_mul_of_nonneg_right hdom5 (x2Norm_nonneg _ _ _))

/-- **Proof of Lemma `uc8:fast` (`DynStmtR5.uc8_fast_statement'`)** from
`Need.frozenallv4_five PF` and `Need.fasttransferv4_contour PF`. -/
theorem uc8_fast_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF) :
    uc8_fast_statement' PF C := by
  intro hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨C0, N, βstar, hC0, hβmin, hcore⟩ := uc8_fast_of_core PF C hfive hfast hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  obtain ⟨βt, hβt_min, hβt⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive (PosPoly.const 1 one_pos) Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, max βstar βt, hC0, le_trans hβmin (le_max_left _ _), fun β hβ hβs hH hQ' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQ'
  have hbt := hβt β (le_trans (le_max_right _ _) hβs)
  have hfive_b := hfive_all β hβ hbt.1
  have hfast_b := hfast_all β hβ hbt.2.1
  have hreg_b := hreg_all β hbt.2.2.1
  have hP0 : 0 < refP ν β := by linarith only [hreg_b.2.1]
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig .fast := by
    have h1' := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2' : Ω₁ / 2 ≤ (PF.five β hβ).eig .fast / (refP ν β) ^ 2 := by linarith only [h1', hbt.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h3' := (le_div_iff₀ (sq_pos_of_pos hP0)).mp h2'
    linarith only [h3', hbt.2.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 .fast (by simp [unstableModes])
  refine ⟨h1, h2, h3, h4, fun Ru Rv hRu hRv hRpoly => ?_⟩
  obtain ⟨CR, kR, hCR⟩ := hRpoly
  have pRu : PolyGrowth Ru := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Rv x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  have pRv : PolyGrowth Rv := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Ru x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  exact h5 Ru Rv hRu.continuous hRv.continuous pRu pRv fun Y α hg heq =>
    hQ' _ Y _ _ hlam_ge (hRu.sub (contDiff_const.mul hphi_sm.1)) (hRv.sub (contDiff_const.mul hphi_sm.2)) hg heq

/-- Continuous-input version of `uc8_fast_of` (requiring only `Continuous Ru, Continuous Rv` and
`QualHypQ'_cont`, for classical solutions with `ContDiff ℝ 1` initial data). -/
theorem uc8_fast_of_continuous {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh : ℝ) (_hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ'_cont D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
          |modeLdotSjR PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  obtain ⟨C0, N, βstar, hC0, hβmin, hcore⟩ := uc8_fast_of_core PF C hfive hfast hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  obtain ⟨βt, hβt_min, hβt⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive (PosPoly.const 1 one_pos) Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, max βstar βt, hC0, le_trans hβmin (le_max_left _ _), fun β hβ hβs hH hQc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQc.toQualHypQ'
  have hbt := hβt β (le_trans (le_max_right _ _) hβs)
  have hfive_b := hfive_all β hβ hbt.1
  have hfast_b := hfast_all β hβ hbt.2.1
  have hreg_b := hreg_all β hbt.2.2.1
  have hP0 : 0 < refP ν β := by linarith only [hreg_b.2.1]
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig .fast := by
    have h1' := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2' : Ω₁ / 2 ≤ (PF.five β hβ).eig .fast / (refP ν β) ^ 2 := by linarith only [h1', hbt.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h3' := (le_div_iff₀ (sq_pos_of_pos hP0)).mp h2'
    linarith only [h3', hbt.2.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 .fast (by simp [unstableModes])
  refine ⟨h1, h2, h3, h4, fun Ru Rv hRu hRv pRu pRv =>
    h5 Ru Rv hRu hRv pRu pRv fun Y α hg heq =>
      hQc _ Y _ _ hlam_ge (hRu.sub (continuous_const.mul hphi_sm.1.continuous))
        (hRv.sub (continuous_const.mul hphi_sm.2.continuous)) hg heq⟩

end ThermoBlowup.Dyn.VIIB
