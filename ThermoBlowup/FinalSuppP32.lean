import ThermoBlowup.FinA4
import ThermoBlowup.FinA5a
import ThermoBlowup.FinK5
import ThermoBlowup.FinK9
import ThermoBlowup.FinA3c
import ThermoBlowup.FinS3b
import ThermoBlowup.FinA1
import ThermoBlowup.DynVIIB2a

/-!
# Lemma `fimiv7:P32`: the cost of a scalar multiplier

The consequence of `(fimiv7:P32profiles)` and `(fimiv7:P32fields)`: a scalar multiplier `|γ_t| ≤ γ_*` times any of these
fields has observed cost `Nγ_*√P·(amplitude)` and filtered ambient cost `Nγ_*P^{3/2}·(amplitude)` (supplement to
`FinK5.lean`).
-/

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-- A scalar multiplier `|γ_t| ≤ γ_*` in front of a row costs the factor `γ_*`. -/
theorem scalar_mul_row {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (M : ℝ)
    {f : ℝ → AugSpace a} {E : Set ℝ} (hE : MeasurableSet E)
    (hdom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain D.ha (f t).1)
    (h1 : IntegrableOn (fun t => S.augYNorm M (f t)) E) (h2 : IntegrableOn (fun t => ‖(f t).1‖) E)
    {γ : ℝ → ℝ} (hγm : Measurable γ) {γstar : ℝ} (hγ : ∀ t ∈ E, |γ t| ≤ γstar) (h0 : 0 ≤ γstar) :
    IntegrableOn (fun t => S.augYNorm M (((γ t : ℝ) : ℂ) • f t)) E ∧
    IntegrableOn (fun t => ‖(((γ t : ℝ) : ℂ) • f t).1‖) E ∧
    (∫ t in E, S.augYNorm M (((γ t : ℝ) : ℂ) • f t)) ≤ γstar * ∫ t in E, S.augYNorm M (f t) ∧
    (∫ t in E, ‖(((γ t : ℝ) : ℂ) • f t).1‖) ≤ γstar * ∫ t in E, ‖(f t).1‖ := by
  have hsmul : ∀ (c : ℂ) (x : AugSpace a), R10.pairFormDomain D.ha x.1 → S.augYNorm M (c • x) = ‖c‖ * S.augYNorm M x := by
    intro c x hx
    refine le_antisymm (VIIA.augYNorm_smul_le_of S M c hx) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]; exact VIIA.augYNorm_nonneg_of S M _
    · have hcx : R10.pairFormDomain D.ha (c • x).1 := hx.smul c
      have h := VIIA.augYNorm_smul_le_of S M c⁻¹ hcx
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
      have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc ‖c‖ * S.augYNorm M x ≤ ‖c‖ * (‖c‖⁻¹ * S.augYNorm M (c • x)) := mul_le_mul_of_nonneg_left h hn.le
        _ = S.augYNorm M (c • x) := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have habs : Measurable fun t => |γ t| := continuous_abs.measurable.comp hγm
  have e1 : ∀ᵐ t ∂(volume.restrict E), |γ t| * S.augYNorm M (f t) = S.augYNorm M (((γ t : ℝ) : ℂ) • f t) := by
    filter_upwards [hdom] with t ht
    rw [hsmul _ _ ht, Complex.norm_real, Real.norm_eq_abs]
  have e2 : ∀ t, |γ t| * ‖(f t).1‖ = ‖(((γ t : ℝ) : ℂ) • f t).1‖ := fun t => by
    rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have b1 : ∀ᵐ t ∂(volume.restrict E), |γ t| * S.augYNorm M (f t) ≤ γstar * S.augYNorm M (f t) := by
    filter_upwards [ae_restrict_mem hE] with t ht
    exact mul_le_mul_of_nonneg_right (hγ t ht) (VIIA.augYNorm_nonneg_of S M _)
  have b2 : ∀ᵐ t ∂(volume.restrict E), |γ t| * ‖(f t).1‖ ≤ γstar * ‖(f t).1‖ := by
    filter_upwards [ae_restrict_mem hE] with t ht
    exact mul_le_mul_of_nonneg_right (hγ t ht) (norm_nonneg _)
  have i1 : IntegrableOn (fun t => |γ t| * S.augYNorm M (f t)) E :=
    (h1.const_mul γstar).mono' (habs.aestronglyMeasurable.mul h1.aestronglyMeasurable) (b1.mono fun t ht => by
      rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (VIIA.augYNorm_nonneg_of S M _))])
  have i2 : IntegrableOn (fun t => |γ t| * ‖(f t).1‖) E :=
    (h2.const_mul γstar).mono' (habs.aestronglyMeasurable.mul h2.aestronglyMeasurable) (b2.mono fun t ht => by
      rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))])
  refine ⟨i1.congr e1, i2.congr (Eventually.of_forall e2), ?_, ?_⟩
  · rw [← integral_congr_ae e1, ← integral_const_mul]
    exact integral_mono_ae i1 (h1.const_mul γstar) b1
  · rw [← integral_congr_ae (Eventually.of_forall e2), ← integral_const_mul]
    exact integral_mono_ae i2 (h2.const_mul γstar) b2

set_option maxHeartbeats 1600000 in
/-- **The cost of a scalar multiplier in front of a `P^{3/2}`-prepared field.** If `‖G_t‖_𝒢 ≤ N₁(a)P^{3/2}β^r` and
`|G_t| ≤ N₁(a)P²β^r(1 + x)²` along the chart, then `γ_tG_t`, `|γ_t| ≤ γ_*`, has observed cost `Nγ_*√P_sβ_s^r` and ambient
cost `Nγ_*P_s^{3/2}β_s^r`. -/
theorem scalar_prepared_cost {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hCR : M.central_row_bounds_static PF)
    (hFaR : VIIA.Need.centralspacev4_Fa_rows PF C)
    (hP34 : VIIA.Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (M₀ Ng N₁ : PosPoly) (r : ℝ) :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then Gu t x else 0) →
        Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then Gv t x else 0) →
        (∀ t ∈ Icc s₀ S,
          let at' := refA ν (y.β t)
          let Pt := refP ν (y.β t)
          prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N₁.eval at' * Pt ^ (3 / 2 : ℝ) * y.β t ^ r ∧
          ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N₁.eval at' * Pt ^ 2 * y.β t ^ r * (1 + x) ^ 2) →
        ∀ (γ : ℝ → ℝ) (γstar : ℝ), Measurable γ → (∀ t ∈ Icc s₀ S, |γ t| ≤ γstar) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let src : ℝ → H2Space as := fun t =>
            (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
          let f : ℝ → AugSpace as := fun t =>
            ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (((γ t : ℝ) : ℂ) • src t, 0)
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * γstar * √Ps * y.β s ^ r ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * γstar * Ps ^ (3 / 2 : ℝ) * y.β s ^ r := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨NP, βP, _, hNP⟩ := VIIA.rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨Nr, βr, _, hNr⟩ := VIIA.rpow_comparable_exp_a PF.hν1 PF.hν2 r
  obtain ⟨βF, _, hF⟩ := VIIA.refA_facts_eventually
  set c : ℝ := 3 / 4 + r / 2
  let Nin : PosPoly := N₁.mul (NP.mul Nr)
  obtain ⟨Nout, βpr, hβpr, hpr⟩ := A.prepared_row_with_proj_bound_final_le4 PF C hThm hCR hFaR hP34 hρ hpν M₀ Ng Nin
    c (1 / 2) 1 2 (by norm_num) one_pos (by norm_num)
  refine ⟨Nout.mul (NP.mul Nr), max (max βpr βP) (max (max βr βF) 16), hβpr.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun y s₀ S Gu Gv hctx hβ₀ hH1 hmu hmv hG γ γstar hγm hγ s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, max (max βpr βP) (max (max βr βF) 16) ≤ y.β t := fun t ht =>
    hβ₀.trans (VIIA.chartPathCtx_beta_ge_init hctx hH1 ht)
  have hβP : ∀ t ∈ Icc s₀ S, βP ≤ y.β t := fun t ht => ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ_ge t ht)
  have hβr : ∀ t ∈ Icc s₀ S, βr ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (hβ_ge t ht)
  have hβF : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (hβ_ge t ht)
  have hβ0 : ∀ t ∈ Icc s₀ S, 0 < y.β t := fun t ht => by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans (hβ_ge t ht); linarith only [this]
  have hγ0 : 0 ≤ γstar := (abs_nonneg _).trans (hγ s hs)
  have hexp : ∀ b : ℝ, Real.exp ((3 / 2 / 2 : ℝ) * b) * Real.exp ((r / 2) * b) = Real.exp (c * b) := fun b => by
    rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
  have hb : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => if t ∈ Icc s₀ S then Gu t x else 0)
          (fun x => if t ∈ Icc s₀ S then Gv t x else 0) ≤ Nin.eval at' * Real.exp (c * at') ∧
      ∀ x ≥ 0, |if t ∈ Icc s₀ S then Gu t x else 0| + |if t ∈ Icc s₀ S then Gv t x else 0| ≤
        Nin.eval at' * Real.exp (c * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
    intro t ht
    simp only [ite_eq_left ht]
    obtain ⟨g1, g2⟩ := hG t ht
    have hFt := hF (y.β t) (hβF t ht) ν hν
    have ha0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hbr : 0 ≤ y.β t ^ r := Real.rpow_nonneg (hβ0 t ht).le _
    have k1 := (hNP (y.β t) (hβP t ht)).2.2.1
    have k2 := (hNr (y.β t) (hβr t ht)).1
    have k3 : refP ν (y.β t) ^ (3 / 2 : ℝ) * y.β t ^ r ≤
        NP.eval (refA ν (y.β t)) * Nr.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) := by
      refine (mul_le_mul k1 k2 hbr (mul_nonneg (NP.eval_nonneg ha0.le) (Real.exp_pos _).le)).trans_eq ?_
      rw [← hexp]; ring
    have hNin : Nin.eval (refA ν (y.β t)) =
        N₁.eval (refA ν (y.β t)) * (NP.eval (refA ν (y.β t)) * Nr.eval (refA ν (y.β t))) := by
      simp only [Nin, PosPoly.eval_mul]
    have hN1 := N₁.eval_nonneg ha0.le
    refine ⟨g1.trans ?_, fun x hx => (g2 x hx).trans ?_⟩
    · rw [hNin]
      calc N₁.eval (refA ν (y.β t)) * refP ν (y.β t) ^ (3 / 2 : ℝ) * y.β t ^ r
          = N₁.eval (refA ν (y.β t)) * (refP ν (y.β t) ^ (3 / 2 : ℝ) * y.β t ^ r) := by ring
        _ ≤ N₁.eval (refA ν (y.β t)) * (NP.eval (refA ν (y.β t)) * Nr.eval (refA ν (y.β t)) *
              Real.exp (c * refA ν (y.β t))) := mul_le_mul_of_nonneg_left k3 hN1
        _ = _ := by ring
    · have hP2 : refP ν (y.β t) ^ 2 = refP ν (y.β t) ^ (3 / 2 : ℝ) * refP ν (y.β t) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hPt0]; norm_num
      have hph : 0 ≤ refP ν (y.β t) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hPt0.le _
      rw [hNin, hP2]
      calc N₁.eval (refA ν (y.β t)) * (refP ν (y.β t) ^ (3 / 2 : ℝ) * refP ν (y.β t) ^ (1 / 2 : ℝ)) * y.β t ^ r * (1 + x) ^ 2
          = N₁.eval (refA ν (y.β t)) * refP ν (y.β t) ^ (1 / 2 : ℝ) * (1 + x) ^ 2 *
              (refP ν (y.β t) ^ (3 / 2 : ℝ) * y.β t ^ r) := by ring
        _ ≤ N₁.eval (refA ν (y.β t)) * refP ν (y.β t) ^ (1 / 2 : ℝ) * (1 + x) ^ 2 *
              (NP.eval (refA ν (y.β t)) * Nr.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t))) :=
            mul_le_mul_of_nonneg_left k3 (by positivity)
        _ = _ := by ring
  have hres := (hpr y s₀ S (fun t x => if t ∈ Icc s₀ S then Gu t x else 0) (fun t x => if t ∈ Icc s₀ S then Gv t x else 0)
    hctx (((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀) hH1 hmu hmv hb s hs hβs).1
  have hFs := hF (y.β s) (hβF s hs) ν hν
  have has0 : 0 < refA ν (y.β s) := by linarith only [hFs.1]
  have hPs0 : 0 < refP ν (y.β s) := by linarith only [hFs.2.2.2.1]
  have k1 := (hNP (y.β s) (hβP s hs)).2.2.2
  have k2 := (hNr (y.β s) (hβr s hs)).2.1
  dsimp only at hres ⊢
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set D := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set src : ℝ → H2Space as := fun t =>
    (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
  set Jr : ℝ → ℝ := fun t => y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t
  set f₁ : ℝ → AugSpace as := fun t => ((Jr t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src t, 0)
  have hcongr : ∀ t ∈ Icc s₀ S, ((Jr t : ℝ) : ℂ) • Ss.splitKernel (s - t)
      ((R10.toLpOU as (fun x => ((if t ∈ Icc s₀ S then Gu t x else 0 : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((if t ∈ Icc s₀ S then Gv t x else 0 : ℝ) : ℂ))), 0) = f₁ t := fun t ht => by
    simp only [ite_eq_left ht, f₁, src]
  have h1 : IntegrableOn (fun t => Ss.augYNorm C.M (f₁ t)) (Icc s₀ S) :=
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr t ht)) measurableSet_Icc
  have h2 : IntegrableOn (fun t => ‖(f₁ t).1‖) (Icc s₀ S) :=
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr t ht)) measurableSet_Icc
  have b1 : (∫ t in Icc s₀ S, Ss.augYNorm C.M (f₁ t)) ≤ Nout.eval as * Real.exp (c * as) / Ps :=
    (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t ht =>
      (congrArg (Ss.augYNorm C.M) (hcongr t ht)).symm)).trans hres.2.2.2.1
  have b2 : (∫ t in Icc s₀ S, ‖(f₁ t).1‖) ≤ Nout.eval as * Real.exp (c * as) :=
    (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t ht =>
      (congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr t ht)).symm)).trans hres.2.2.2.2.1
  have hPhi : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom D.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have h0 : ∀ᵐ t : ℝ, t ≠ s := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h0] with t ht hst
    exact ht (sub_eq_zero.mp hst).symm
  have hdom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain D.ha (f₁ t).1 := by
    filter_upwards [hne] with t ht
    exact (VIIA.splitKernel_mem_pairFormDomain Ss hPhi ht (src t, 0)).smul _
  obtain ⟨r1, r2, r3, r4⟩ := scalar_mul_row Ss C.M measurableSet_Icc hdom h1 h2 hγm hγ hγ0
  have hfeq : ∀ t, ((γ t : ℝ) : ℂ) • f₁ t =
      ((Jr t : ℝ) : ℂ) • Ss.splitKernel (s - t) (((γ t : ℝ) : ℂ) • src t, 0) := fun t => by
    have e0 : ((((γ t : ℝ) : ℂ) • src t, (0 : ℂ)) : AugSpace as) = ((γ t : ℝ) : ℂ) • (src t, 0) :=
      Prod.ext rfl (smul_zero _).symm
    rw [e0, VIIA.splitKernel_smul]
    exact smul_comm _ _ _
  have hE : Real.exp (c * as) ≤ NP.eval as * Nr.eval as * (Ps ^ (3 / 2 : ℝ) * y.β s ^ r) := by
    rw [← hexp]
    refine (mul_le_mul k1 k2 (Real.exp_pos _).le (mul_nonneg (NP.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))).trans_eq ?_
    ring
  have hNt : (Nout.mul (NP.mul Nr)).eval as = Nout.eval as * (NP.eval as * Nr.eval as) := by
    simp only [PosPoly.eval_mul]
  have hNo := Nout.eval_nonneg has0.le
  have hsq : Ps ^ (3 / 2 : ℝ) = Ps * √Ps := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hPs0, Real.rpow_one, Real.sqrt_eq_rpow]
  refine ⟨r1.congr_fun (fun t _ => congrArg (Ss.augYNorm C.M) (hfeq t)) measurableSet_Icc,
    r2.congr_fun (fun t _ => congrArg (fun v : AugSpace as => ‖v.1‖) (hfeq t)) measurableSet_Icc,
    (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t _ =>
      congrArg (Ss.augYNorm C.M) (hfeq t).symm)).trans (r3.trans ?_),
    (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t _ =>
      congrArg (fun v : AugSpace as => ‖v.1‖) (hfeq t).symm)).trans (r4.trans ?_)⟩
  · calc γstar * ∫ t in Icc s₀ S, Ss.augYNorm C.M (f₁ t)
        ≤ γstar * (Nout.eval as * (NP.eval as * Nr.eval as * (Ps ^ (3 / 2 : ℝ) * y.β s ^ r)) / Ps) :=
          mul_le_mul_of_nonneg_left (b1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hNo) hPs0.le)) hγ0
      _ = _ := by rw [hNt, hsq]; field_simp
  · calc γstar * ∫ t in Icc s₀ S, ‖(f₁ t).1‖
        ≤ γstar * (Nout.eval as * (NP.eval as * Nr.eval as * (Ps ^ (3 / 2 : ℝ) * y.β s ^ r))) :=
          mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left hE hNo)) hγ0
      _ = _ := by rw [hNt]; ring

/-- The fields of Lemma `fimiv7:P32`: `V`, `E₁₁V = (V_u, 0)`, `W`, `R`, and the profile fields `F_0`, `Ṡ`, `(0, y_h)`. -/
inductive P32Field
  | V | E11V | W | R | F0 | Sdot | yh

namespace P32Field

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

/-- Fuel component of the field at time `t`. -/
noncomputable def fst (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) :
    P32Field → ℝ → ℝ → ℝ
  | .V, t, x => (y.state t).cutVu ν ρ χ F x
  | .E11V, t, x => (y.state t).cutVu ν ρ χ F x
  | .W, t, x => if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0
  | .R, t, x => if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0
  | .F0, t, x => refF0U ν (y.β t) x
  | .Sdot, t, x => refSdotU ν (y.β t) x
  | .yh, _, _ => 0

/-- Temperature component of the field at time `t`. -/
noncomputable def snd (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) :
    P32Field → ℝ → ℝ → ℝ
  | .V, t, x => (y.state t).cutVv ν ρ χ T x
  | .E11V, _, _ => 0
  | .W, t, x => if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0
  | .R, t, x => if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0
  | .F0, _, _ => 0
  | .Sdot, t, x => refSdotV ν (y.β t) x
  | .yh, t, x => (y.state t).yh ν x

/-- The amplitude: `Δ` for the four chart fields and `1` for the three profile fields. -/
noncomputable def amp (M₀ : PosPoly) (ρ : ℕ) (a β : ℝ) : P32Field → ℝ
  | .V | .E11V | .W | .R => deltaScale M₀ ρ a β
  | .F0 | .Sdot | .yh => 1

end P32Field

/-- The costs of `γ_t𝒳_t`, `|γ_t| ≤ γ_*`, for a field `𝒳` of Lemma `fimiv7:P32`: at most `Nγ_*√P · amplitude` in `𝒴_s` and
`Nγ_*P^{3/2} · amplitude` in `X_s²`. -/
def P32Cost {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (M₀ : PosPoly) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ) (i : P32Field) (N : PosPoly) : Prop :=
  ∀ (γ : ℝ → ℝ) (γstar : ℝ), Measurable γ → (∀ t ∈ Icc s₀ S, |γ t| ≤ γstar) →
    ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
      let as := refA ν (y.β s)
      let Ps := refP ν (y.β s)
      let Ss := PF.five (y.β s) hβs
      let src : ℝ → H2Space as := fun t =>
        (R10.toLpOU as (fun x => (i.fst PF ρ χ F T y t x : ℂ)), R10.toLpOU as (fun x => (i.snd PF ρ χ F T y t x : ℂ)))
      let f : ℝ → AugSpace as := fun t =>
        ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (((γ t : ℝ) : ℂ) • src t, 0)
      IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * γstar * √Ps * i.amp M₀ ρ as (y.β s) ∧
      (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * γstar * Ps ^ (3 / 2 : ℝ) * i.amp M₀ ρ as (y.β s)

/-- `prepFnNorm` of a rescaled pair. -/
theorem prepFnNorm_of_div {a P H J Kc sc : ℝ} (hsc : 0 < sc) (u v : ℝ → ℝ) :
    prepFnNorm a P H J Kc u v = sc * prepFnNorm a P H J Kc (fun x => u x / sc) (fun x => v x / sc) := by
  rw [← K.prepFnNorm_const_mul hsc]
  congr 1 <;> funext x <;> field_simp

set_option maxHeartbeats 3200000 in
/-- **Lemma `fimiv7:P32`, the consequence for scalar multipliers.** -/
theorem fimiv7_P32_cost_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
        ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams),
          0 < Cstar → 4 ≤ S0 → 0 < Ccap →
          ∃ (N : PosPoly) (βstar : ℝ), Φ.β₁ ≤ βstar ∧
            ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
              ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
              ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
              βstar ≤ y.β s₀ →
              ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
              RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
              ExactGaugeH3 Φ.PF ρ χ F T y s₀ S →
              CoarseTube' Φ.PF ρ C χ M₀ tp F T y s₀ S →
              ∀ i : P32Field, P32Cost Φ.PF ρ C χ M₀ F T y s₀ S i N := by
  have hker := K.kernelWindow_at_kernelEpsStar Φ.hwPin
  obtain ⟨K₁, hK₁, hP32⟩ := K.fimiv7_P32_final Φ hH
  obtain ⟨K₂, hFaR⟩ := A.centralspacev4_Fa_rows_final Φ (by linarith only [hH] : 0 ≤ H)
  obtain ⟨K₃, hP34⟩ := A.interior_parts34_final Φ hH
  refine ⟨max K₁ (max K₂ K₃), hK₁.trans (le_max_left _ _),
    fun ρ C χ hCH hKin hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap tp hCs hS0 hCc => ?_⟩
  have hK1 := (le_max_left _ _).trans hKin
  have hK2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hKin
  have hK3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hKin
  have hF' := hFaR C hCH hK2
  have hP' := hP34 C hCH hK3
  have hThm := K.trajsourcev6_theorem_final Φ hker hν ρ C
  have hCR := S.central_row_bounds_static_final Φ
  obtain ⟨Nprof, β0, hβ0, hprof, hfields⟩ := hP32 ρ C χ hCH hK1 hχ
  obtain ⟨Nfld, βfld, hβfld, hfld⟩ := hfields M₀ Ng Nδ Nn Cstar S0 Ccap tp hCs hS0 hCc
  obtain ⟨βreg, hβreg, _, hreg⟩ := VIIA.interior_regularity_and_meas Φ.PF C hχ hP'
    (K.filteredprepv6_columns_final Φ C) (K.filteredprepv6_rawreserve_final Φ ρ C χ) M₀ Ng Nδ Nn Cstar S0 Ccap tp hCs hS0 hCc
  have hp1 : 1 < pExp ρ := VIIB.pExp_gt_one hρ
  obtain ⟨βsm, hsm⟩ := VIIB.eventually_poly_rpow_neg_le Φ.hν1 Φ.hν2 (sub_pos.mpr hp1) one_pos (Ng.mul M₀)
  obtain ⟨βsc, _, hsc⟩ := VIIB.ref_profile_scales Φ.hν1 Φ.hν2
  -- the two instances of the scalar cost
  let NQ : PosPoly := (PosPoly.const 1 one_pos).add (tp.Qstar.add tp.K)
  obtain ⟨Nc, βc, hβc, hcost⟩ := scalar_prepared_cost Φ.PF C hThm hCR hF' hP' hρ hpν M₀ Ng ((Nfld.mul NQ).mul M₀) (1 - pExp ρ)
  obtain ⟨Np, βp, hβp, hcostp⟩ := scalar_prepared_cost Φ.PF C hThm hCR hF' hP' hρ hpν M₀ Ng Nprof 0
  have hm0 : 0 < (M₀.coeff 0)⁻¹ := inv_pos.mpr M₀.pos_zero
  refine ⟨(Nc.mul (PosPoly.const _ hm0)).add Np, max (max (max β0 βfld) (max βreg βsm)) (max (max βsc βc) βp),
    hβ0.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hT i => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, max (max (max β0 βfld) (max βreg βsm)) (max (max βsc βc) βp) ≤ y.β t := fun t ht =>
    hβ₀.trans (VIIA.chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ0' : ∀ t ∈ Icc s₀ S, β0 ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hβ_ge t ht)
  have hβmin : ∀ t ∈ Icc s₀ S, Φ.β₁ ≤ y.β t := fun t ht => hβ0.trans (hβ0' t ht)
  have hβfld' : βfld ≤ y.β s₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ₀
  have hβreg' : ∀ t ∈ Icc s₀ S, βreg ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hβ_ge t ht)
  have hβsm' : ∀ t ∈ Icc s₀ S, βsm ≤ y.β t := fun t ht =>
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hβ_ge t ht)
  have hβsc' : ∀ t ∈ Icc s₀ S, βsc ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (hβ_ge t ht)
  have hβc' : βc ≤ y.β s₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ₀
  have hβp' : βp ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀
  have hR := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβreg' hH1 hH2 hH3 hT
  have hfl := hfld F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβfld' hβmin hH1 hH2 hH3 hT
  have hzero : Measurable (Function.uncurry fun t (_ : ℝ) => if t ∈ Icc s₀ S then (0 : ℝ) else 0) := by
    have : (Function.uncurry fun t (_ : ℝ) => if t ∈ Icc s₀ S then (0 : ℝ) else 0) = fun _ => 0 := by
      funext p; simp [Function.uncurry]
    rw [this]; exact measurable_const
  -- measurability of every field
  have hmeas : ∀ i : P32Field,
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then i.fst Φ.PF ρ χ F T y t x else 0) ∧
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then i.snd Φ.PF ρ χ F T y t x else 0) := by
    intro i
    cases i
    · exact ⟨hR.hm_Vu, hR.hm_Vv⟩
    · exact ⟨hR.hm_Vu, hzero⟩
    · exact ⟨hR.hm_Wu, hR.hm_Wv⟩
    · exact ⟨hR.hm_Ru, hR.hm_Rv⟩
    · exact ⟨hR.hm_F0U, hzero⟩
    · exact ⟨hR.hm_SdotU, hR.hm_SdotV⟩
    · exact ⟨hzero, hR.hm_yh⟩
  -- scale facts along the chart
  have hfac : ∀ t ∈ Icc s₀ S, 1 ≤ refA ν (y.β t) ∧ 10 ^ 8 ≤ refP ν (y.β t) ∧ 0 < y.β t ∧
      0 ≤ cutPoint C.Kin (refP ν (y.β t)) := fun t ht => by
    have h := hsc (y.β t) (hβsc' t ht)
    have hP8 : 10 ^ 8 ≤ refP ν (y.β t) := h.2.2.2.2.1
    refine ⟨by linarith only [h.1], hP8, lt_trans zero_lt_one (hctx.β_gt_one t ht), ?_⟩
    have hK1 : 1 ≤ C.Kin := by linarith only [C.hKin_gt_prof, C.hH]
    have hP0 : 0 < refP ν (y.β t) := by linarith only [hP8]
    have hlogP8 : 8 ≤ Real.log (refP ν (y.β t)) := by
      have h1' : Real.exp 8 ≤ refP ν (y.β t) := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hP8]
      have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
    unfold cutPoint
    linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hK1, hlogP8] :
      0 ≤ C.Kin * Real.log (refP ν (y.β t)) - innerC0) hP0.le]
  have hNtot : ∀ b : ℝ, ((Nc.mul (PosPoly.const _ hm0)).add Np).eval b = Nc.eval b * (M₀.coeff 0)⁻¹ + Np.eval b := fun b => by
    simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  -- chart fields
  have hchart : ∀ i : P32Field, (∀ a β : ℝ, i.amp M₀ ρ a β = deltaScale M₀ ρ a β) →
      (∀ t ∈ Icc s₀ S, ∀ hβ : Φ.β₁ ≤ y.β t,
        prepFnNorm (refA ν (y.β t)) (refP ν (y.β t)) C.H C.Jsp C.Kin
          (fun x => i.fst Φ.PF ρ χ F T y t x / (refP ν (y.β t) ^ (3 / 2 : ℝ) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)))
          (fun x => i.snd Φ.PF ρ χ F T y t x / (refP ν (y.β t) ^ (3 / 2 : ℝ) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) ≤
          Nfld.eval (refA ν (y.β t)) * (1 + tp.Qstar.eval (refA ν (y.β t)) + tp.K.eval (refA ν (y.β t))) ∧
        ∀ x ≥ 0, |i.fst Φ.PF ρ χ F T y t x| + |i.snd Φ.PF ρ χ F T y t x| ≤
          Nfld.eval (refA ν (y.β t)) * (1 + tp.Qstar.eval (refA ν (y.β t)) + tp.K.eval (refA ν (y.β t))) *
            refP ν (y.β t) ^ 2 * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2) →
      P32Cost Φ.PF ρ C χ M₀ F T y s₀ S i ((Nc.mul (PosPoly.const _ hm0)).add Np) := by
    intro i hamp hbd γ γstar hγm hγ s hs hβs
    have hγ0 : 0 ≤ γstar := (abs_nonneg _).trans (hγ s hs)
    have hres := hcost y s₀ S (i.fst Φ.PF ρ χ F T y) (i.snd Φ.PF ρ χ F T y) hctx.toChartPathCtx hβc' hH1 (hmeas i).1 (hmeas i).2
      (fun t ht => by
        obtain ⟨ha1, hP8, hβt0, _⟩ := hfac t ht
        obtain ⟨b1, b2⟩ := hbd t ht (hβmin t ht)
        have ha0 : 0 < refA ν (y.β t) := by linarith only [ha1]
        have hP0 : 0 < refP ν (y.β t) := by linarith only [hP8]
        have hΔ0 : 0 < deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
          mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβt0 _)
        have hscp : 0 < refP ν (y.β t) ^ (3 / 2 : ℝ) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
          mul_pos (Real.rpow_pos_of_pos hP0 _) hΔ0
        have hNe : ((Nfld.mul NQ).mul M₀).eval (refA ν (y.β t)) =
            Nfld.eval (refA ν (y.β t)) * (1 + tp.Qstar.eval (refA ν (y.β t)) + tp.K.eval (refA ν (y.β t))) *
              M₀.eval (refA ν (y.β t)) := by
          simp only [NQ, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
        dsimp only
        rw [hNe]
        refine ⟨?_, fun x hx => (b2 x hx).trans (le_of_eq ?_)⟩
        · rw [prepFnNorm_of_div hscp]
          refine (mul_le_mul_of_nonneg_left b1 hscp.le).trans (le_of_eq ?_)
          unfold deltaScale; ring
        · unfold deltaScale; ring) γ γstar hγm hγ s hs hβs
    obtain ⟨ha1, hP8, hβs0, _⟩ := hfac s hs
    have ha0 : 0 < refA ν (y.β s) := by linarith only [ha1]
    have hP0 : 0 < refP ν (y.β s) := by linarith only [hP8]
    have hNc := Nc.eval_nonneg ha0.le
    have hNp := Np.eval_nonneg ha0.le
    have hbr : 0 ≤ y.β s ^ (1 - pExp ρ) := Real.rpow_nonneg hβs0.le _
    have hβΔ : y.β s ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
      unfold deltaScale
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hbr ?_
      rw [inv_mul_eq_div, one_le_div M₀.pos_zero]
      exact M₀.eval_ge_const ha0.le
    have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0.le) hbr
    refine ⟨hres.1, hres.2.1, hres.2.2.1.trans ?_, hres.2.2.2.trans ?_⟩
    · rw [hamp, hNtot]
      have h1 := mul_le_mul_of_nonneg_left hβΔ (show 0 ≤ Nc.eval (refA ν (y.β s)) * γstar * √(refP ν (y.β s)) by positivity)
      have h2 : 0 ≤ Np.eval (refA ν (y.β s)) * γstar * √(refP ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
        positivity
      linarith only [h1, h2]
    · rw [hamp, hNtot]
      have h1 := mul_le_mul_of_nonneg_left hβΔ
        (show 0 ≤ Nc.eval (refA ν (y.β s)) * γstar * refP ν (y.β s) ^ (3 / 2 : ℝ) by positivity)
      have h2 : 0 ≤ Np.eval (refA ν (y.β s)) * γstar * refP ν (y.β s) ^ (3 / 2 : ℝ) *
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by positivity
      linarith only [h1, h2]
  -- profile fields
  have hstat : ∀ i : P32Field, (∀ a β : ℝ, i.amp M₀ ρ a β = 1) →
      (∀ t ∈ Icc s₀ S,
        prepFnNorm (refA ν (y.β t)) (refP ν (y.β t)) C.H C.Jsp C.Kin
          (fun x => i.fst Φ.PF ρ χ F T y t x / refP ν (y.β t) ^ (3 / 2 : ℝ))
          (fun x => i.snd Φ.PF ρ χ F T y t x / refP ν (y.β t) ^ (3 / 2 : ℝ)) ≤ Nprof.eval (refA ν (y.β t)) ∧
        ∀ x ≥ 0, |i.fst Φ.PF ρ χ F T y t x| + |i.snd Φ.PF ρ χ F T y t x| ≤
          Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2 * (1 + x) ^ 2) →
      P32Cost Φ.PF ρ C χ M₀ F T y s₀ S i ((Nc.mul (PosPoly.const _ hm0)).add Np) := by
    intro i hamp hbd γ γstar hγm hγ s hs hβs
    have hγ0 : 0 ≤ γstar := (abs_nonneg _).trans (hγ s hs)
    have hres := hcostp y s₀ S (i.fst Φ.PF ρ χ F T y) (i.snd Φ.PF ρ χ F T y) hctx.toChartPathCtx hβp' hH1 (hmeas i).1 (hmeas i).2
      (fun t ht => by
        obtain ⟨ha1, hP8, hβt0, _⟩ := hfac t ht
        obtain ⟨b1, b2⟩ := hbd t ht
        have hP0 : 0 < refP ν (y.β t) := by linarith only [hP8]
        have hscp : 0 < refP ν (y.β t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
        dsimp only
        rw [Real.rpow_zero, mul_one, mul_one]
        refine ⟨?_, fun x hx => b2 x hx⟩
        rw [prepFnNorm_of_div hscp, mul_comm]
        exact mul_le_mul_of_nonneg_right b1 hscp.le) γ γstar hγm hγ s hs hβs
    obtain ⟨ha1, hP8, hβs0, _⟩ := hfac s hs
    have ha0 : 0 < refA ν (y.β s) := by linarith only [ha1]
    have hP0 : 0 < refP ν (y.β s) := by linarith only [hP8]
    have hNc := Nc.eval_nonneg ha0.le
    have hNp := Np.eval_nonneg ha0.le
    refine ⟨hres.1, hres.2.1, hres.2.2.1.trans ?_, hres.2.2.2.trans ?_⟩
    · rw [hamp, hNtot, Real.rpow_zero, mul_one, mul_one]
      have h2 : 0 ≤ Nc.eval (refA ν (y.β s)) * (M₀.coeff 0)⁻¹ * γstar * √(refP ν (y.β s)) := by positivity
      linarith only [h2]
    · rw [hamp, hNtot, Real.rpow_zero, mul_one, mul_one]
      have h2 : 0 ≤ Nc.eval (refA ν (y.β s)) * (M₀.coeff 0)⁻¹ * γstar * refP ν (y.β s) ^ (3 / 2 : ℝ) := by positivity
      linarith only [h2]
  -- nonnegativity of the summands
  have hnn : ∀ t ∈ Icc s₀ S, ∀ u v : ℝ → ℝ, 0 ≤ prepFnNorm (refA ν (y.β t)) (refP ν (y.β t)) C.H C.Jsp C.Kin u v :=
    fun t ht u v => VIIA.prepFnNorm_nonneg (by linarith only [(hfac t ht).2.1]) (hfac t ht).2.2.2 u v
  have hh1 : ∀ t ∈ Icc s₀ S, |y.h t| ≤ 1 := fun t ht => by
    have h1 := (hH1 t ht).2.2.2.2
    have h2 := hsm (y.β t) (hβsm' t ht)
    have h3 : Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := by
      refine le_trans (le_of_eq ?_) h2
      unfold deltaScale
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    have h4 : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ S t| ≤ 1 := le_trans h1 h3
    linarith only [h4, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ S t)]
  cases i
  · refine hchart .V (fun _ _ => rfl) fun t ht hβ => ?_
    obtain ⟨g1, g2⟩ := hfl t ht hβ
    have n1 := hnn t ht; try dsimp only at g1 g2
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (n1 _ _)) (n1 _ _)) (n1 _ _)
    · change |(y.state t).cutVu ν ρ χ F x| + |(y.state t).cutVv ν ρ χ T x| ≤ _
      linarith only [abs_nonneg ((y.state t).filtWu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).filtWv Φ.PF ρ χ F T hβ x),
        abs_nonneg ((y.state t).remRu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).remRv Φ.PF ρ χ F T hβ x)]
  · refine hchart .E11V (fun _ _ => rfl) fun t ht hβ => ?_
    obtain ⟨g1, g2⟩ := hfl t ht hβ
    have n1 := hnn t ht; try dsimp only at g1 g2
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · simp only [P32Field.fst, P32Field.snd, zero_div]
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (n1 _ _) le_rfl) (n1 _ _)) (n1 _ _)
    · change |(y.state t).cutVu ν ρ χ F x| + |(0 : ℝ)| ≤ _
      rw [abs_zero, add_zero]
      linarith only [abs_nonneg ((y.state t).cutVv ν ρ χ T x), abs_nonneg ((y.state t).filtWu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).filtWv Φ.PF ρ χ F T hβ x),
        abs_nonneg ((y.state t).remRu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).remRv Φ.PF ρ χ F T hβ x)]
  · refine hchart .W (fun _ _ => rfl) fun t ht hβ => ?_
    obtain ⟨g1, g2⟩ := hfl t ht hβ
    have n1 := hnn t ht; try dsimp only at g1 g2
    simp only [P32Field.fst, P32Field.snd, hβ, ↓reduceDIte]
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg (n1 _ _) (n1 _ _)) le_rfl) (n1 _ _)
    · linarith only [abs_nonneg ((y.state t).cutVu ν ρ χ F x), abs_nonneg ((y.state t).cutVv ν ρ χ T x),
        abs_nonneg ((y.state t).remRu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).remRv Φ.PF ρ χ F T hβ x)]
  · refine hchart .R (fun _ _ => rfl) fun t ht hβ => ?_
    obtain ⟨g1, g2⟩ := hfl t ht hβ
    have n1 := hnn t ht; try dsimp only at g1 g2
    simp only [P32Field.fst, P32Field.snd, hβ, ↓reduceDIte]
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (n1 _ _) (n1 _ _)) (n1 _ _)) le_rfl
    · linarith only [abs_nonneg ((y.state t).cutVu ν ρ χ F x), abs_nonneg ((y.state t).cutVv ν ρ χ T x),
        abs_nonneg ((y.state t).filtWu Φ.PF ρ χ F T hβ x), abs_nonneg ((y.state t).filtWv Φ.PF ρ χ F T hβ x)]
  · refine hstat .F0 (fun _ _ => rfl) fun t ht => ?_
    obtain ⟨g1, g2⟩ := hprof (y.β t) (hβ0' t ht) (y.h t) (hh1 t ht)
    have n1 := hnn t ht; try dsimp only at g1 g2
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · simp only [P32Field.fst, P32Field.snd, zero_div]
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (n1 _ _)) (n1 _ _)
    · change |refF0U ν (y.β t) x| + |(0 : ℝ)| ≤ _
      rw [abs_zero, add_zero]
      linarith only [abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
        abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))]
  · refine hstat .Sdot (fun _ _ => rfl) fun t ht => ?_
    obtain ⟨g1, g2⟩ := hprof (y.β t) (hβ0' t ht) (y.h t) (hh1 t ht)
    have n1 := hnn t ht; try dsimp only at g1 g2
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (n1 _ _) le_rfl) (n1 _ _)
    · change |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ _
      linarith only [abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))]
  · refine hstat .yh (fun _ _ => rfl) fun t ht => ?_
    obtain ⟨g1, g2⟩ := hprof (y.β t) (hβ0' t ht) (y.h t) (hh1 t ht)
    have n1 := hnn t ht; try dsimp only at g1 g2
    refine ⟨le_trans ?_ g1, fun x hx => le_trans ?_ (g2 x hx)⟩
    · simp only [P32Field.fst, P32Field.snd, zero_div]
      exact le_add_of_nonneg_of_le (add_nonneg (n1 _ _) (n1 _ _)) le_rfl
    · change |(0 : ℝ)| + |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ _
      rw [abs_zero, zero_add]
      linarith only [abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]

end ThermoBlowup.Dyn.Final
