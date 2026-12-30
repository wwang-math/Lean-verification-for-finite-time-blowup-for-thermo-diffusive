/-
Copyright (c) 2026. All rights reserved.

# The fast column: from an eigenvector of the realized operator to the column equations

* `colODE_of_eigen`: for an eigenvector `(u, v)` of the realized `𝓛` with a real eigenvalue, the
  real and imaginary parts of the representatives, evenly extended, solve the column equations
  `ColODE` of `FastColReal.lean`: the classical equations, `u'(0) = v'(0) = 0`, boundedness
  (Lemma `outerrowsv4:C1`) and the flux formulas at infinity (Proposition `rc9:Qfree`), so the
  qualitative assumption (Q) of the paper is not needed;
* `fast_energy`, `fast_values`: the energy step of Lemma `uc8:fastcol`: `‖φ'‖² ≤ 5C_MP²` and
  `|φ| ≤ 8C_MP` on `[0, 1 + 1/a]` for an eigenvector with components of norm at most one,
  `0 ≤ λ ≤ C_MP²`, `E, Ef ≤ C_MP²`.
-/
import ThermoBlowup.FastColReal
import ThermoBlowup.DomainFlux
import ThermoBlowup.OuterEigen
import ThermoBlowup.BurnRows3a
import ThermoBlowup.BurnRows3c
import ThermoBlowup.BurnLowEnergy

open MeasureTheory Set Filter Topology
open scoped Real

namespace ThermoBlowup.FastCol

section Operator

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma gmL_eq_ouW (a ν x : ℝ) : gmL a (1 / ν) x = ouW (a / ν) x := by
  unfold gmL ouW
  congr 1
  ring

lemma evenExt_of_nonneg {g : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) : evenExt g y = g y := by
  unfold evenExt; rw [abs_of_nonneg hy]

/-- A bounded continuous function on `[0, ∞)` is integrable against the Gaussian weight. -/
lemma integrableOn_ouW_of_bdd {b : ℝ} (hb : 0 < b) {G : ℝ → ℂ} (hG : ContinuousOn G (Ici 0))
    {C : ℝ} (hC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => (ouW b t : ℂ) * G t) (Ioi x) := by
  have := isFiniteMeasure_ouMeasure hb
  have h1 : Integrable G (ouMeasure b) := by
    refine Integrable.mono' (integrable_const C) ?_ ?_
    · exact ((hG.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
        (ouMeasure_ac' b)
    · exact ae_ouMeasure_of_pos (b := b) fun t ht => hC t ht.le
  exact (integrableOn_ouW_smul hb h1).mono_set (Ioi_subset_Ioi hx)

/-- Passing a flux formula to a real functional. -/
lemma flux_comp {b : ℝ} (hb : 0 < b) {G : ℝ → ℂ} {g : ℝ → ℝ} {w : ℂ} {c x C : ℝ}
    (hG : ContinuousOn G (Ici 0)) (hC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C) (hx : 0 ≤ x) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (hg : ∀ t, 0 ≤ t → L (G t) = g t)
    (h : (c : ℂ) * ((ouW b x : ℂ) * w) = -∫ t in Ioi x, (ouW b t : ℂ) * G t) :
    c * ouW b x * L w = -∫ t in Ioi x, ouW b t * g t := by
  have h1 := congrArg L h
  rw [hL, hL, map_neg, ← ContinuousLinearMap.integral_comp_comm L
    (integrableOn_ouW_of_bdd hb hG hC hx)] at h1
  rw [mul_assoc, h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  show L ((ouW b t : ℂ) * G t) = _
  rw [hL, hg t (hx.trans (mem_Ioi.mp ht).le)]

set_option maxHeartbeats 1600000 in
/-- **An eigenvector of the realized `𝓛` solves the column equations**: the real and imaginary parts
of its representatives, evenly extended, satisfy `ColODE`. -/
theorem colODE_of_eigen (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν0 : 0 < ν) (hEc : Continuous Pr.E) (hFc : Continuous Pr.F) {hb : 0 < a / ν}
    {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ Fn)
    (U : (ouDomain ha).prod (ouDomain ha)) {lam : ℝ}
    (hU : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U =
      (lam : ℂ) • (U : 𝓗 × 𝓗))
    {R₀ : ℝ} (hR : 0 < R₀) (hRa : 4 ≤ a * R₀ ^ 2) (hlam : 1000 ≤ lam) (hμ : Pr.μ ≤ 1)
    (hrow : ∀ x, R₀ < x → Pr.E x ≤ 1 ∧ Pr.F x ≤ 1)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (hL1 : ∀ z, |L z| ≤ ‖z‖) :
    ColODE a ν lam Pr.μ (evenExt Pr.E) (evenExt Pr.F)
      (evenExt fun x => L (ouRep ha (U : 𝓗 × 𝓗).1 x))
      (oddExt fun x => L (ouRepD ha (U : 𝓗 × 𝓗).1 x))
      (evenExt fun x => L (ouRep ha (U : 𝓗 × 𝓗).2 x))
      (oddExt fun x => L (ouRepD ha (U : 𝓗 × 𝓗).2 x)) := by
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩ with hU1
  set U2 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩ with hU2
  have hf1 := mem_formDomain_of_ouDomain ha U1
  have hf2 := mem_formDomain_of_ouDomain ha U2
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  -- the classical equations
  obtain ⟨c1, c2, c3, c4⟩ := BurnRows.coupled_res_classical Pr ha hν1 hν2 hν0 hEc hFc U
    (z := (lam : ℂ)) (g := 0) (by rw [hU, sub_self]) (gu := fun _ => 0) (gv := fun _ => 0)
    continuousOn_const continuousOn_const (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)
  set u := ouRep ha (U : 𝓗 × 𝓗).1 with hudef
  set u' := ouRepD ha (U : 𝓗 × 𝓗).1 with hu'def
  set v := ouRep ha (U : 𝓗 × 𝓗).2 with hvdef
  set v' := ouRepD ha (U : 𝓗 × 𝓗).2 with hv'def
  have cu : ContinuousOn u (Ici 0) := (ouRep_spec ha hf1).1
  have cv : ContinuousOn v (Ici 0) := (ouRep_spec ha hf2).1
  have cu' : ContinuousOn u' (Ici 0) := (ouRep_domain ha U1).1
  have cv' : ContinuousOn v' (Ici 0) := (ouRep_domain ha U2).1
  have u'0 : u' 0 = 0 := (ouRep_domain ha U1).2.1
  have v'0 : v' 0 = 0 := (ouRep_domain ha U2).2.1
  have cLu := L.continuous.comp_continuousOn cu
  have cLv := L.continuous.comp_continuousOn cv
  have cLu' := L.continuous.comp_continuousOn cu'
  have cLv' := L.continuous.comp_continuousOn cv'
  -- the bound
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ x, 0 ≤ x → ‖u x‖ ≤ A ∧ ‖v x‖ ≤ A := by
    obtain ⟨A₁, hA₁⟩ := coupled_eigen_bounded ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      (continuous_const.sub hEc) hFc.neg (continuous_const.mul hEc) (continuous_const.mul hFc) U
      lam hU hR hRa
      (fun x hx => by
        show |-Pr.F x| < lam - (Pr.μ - Pr.E x)
        rw [abs_neg, abs_of_nonneg (Pr.hF0 x)]
        linarith [(hrow x hx).2, Pr.hE0 x])
      (fun x hx => by
        show |ν⁻¹ * Pr.E x| < lam - ν⁻¹ * Pr.F x
        obtain ⟨h1, h2⟩ := hrow x hx
        have e1 := Pr.hE0 x
        have e2 := Pr.hF0 x
        rw [abs_of_nonneg (mul_nonneg hLi.le e1)]
        have h3 : ν⁻¹ * Pr.E x ≤ 2 * 1 := mul_le_mul hL2 h1 e1 (by norm_num)
        have h4 : ν⁻¹ * Pr.F x ≤ 2 * 1 := mul_le_mul hL2 h2 e2 (by norm_num)
        linarith)
    obtain ⟨A₂, hA₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₀)).exists_bound_of_continuousOn
      (cu.mono Icc_subset_Ici_self)
    obtain ⟨A₃, hA₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₀)).exists_bound_of_continuousOn
      (cv.mono Icc_subset_Ici_self)
    refine ⟨max A₁ (max A₂ A₃), fun x hx => ?_⟩
    rcases le_total x R₀ with h | h
    · exact ⟨(hA₂ x ⟨hx, h⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hA₃ x ⟨hx, h⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · obtain ⟨h1, h2⟩ := hA₁ x h
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 le_rfl).1
  -- the coefficients through `L`
  have eU : ∀ t : ℝ, L (((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t + (Pr.F t : ℂ) * v t) =
      (lam - Pr.μ + Pr.E t) * L (u t) + Pr.F t * L (v t) := fun t => by
    rw [map_add, hL, hL]
  have eV : ∀ t : ℝ, L ((lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
      ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) =
      lam * L (v t) - ν⁻¹ * Pr.E t * L (u t) - ν⁻¹ * Pr.F t * L (v t) := fun t => by
    rw [map_sub, map_sub, hL, hL, hL]
  -- continuity of the right-hand sides
  have cGU : ContinuousOn (fun t => ((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t +
      (Pr.F t : ℂ) * v t) (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add hEc)).continuousOn.mul cu).add
      ((Complex.continuous_ofReal.comp hFc).continuousOn.mul cv)
  have cGV : ContinuousOn (fun t => (lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
      ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) (Ici 0) :=
    ((continuousOn_const.mul cv).sub ((Complex.continuous_ofReal.comp
      (continuous_const.mul hEc)).continuousOn.mul cu)).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul hFc)).continuousOn.mul cv)
  -- bounds of the right-hand sides
  have bGU : ∀ t, 0 ≤ t → ‖((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t + (Pr.F t : ℂ) * v t‖ ≤
      (|lam| + |Pr.μ| + Pr.KE) * A + Pr.KF * A := by
    intro t ht
    obtain ⟨h1, h2⟩ := hA t ht
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ h1 (norm_nonneg _) (by have := Pr.KE0; positivity)
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_of_nonneg (Pr.hE0 t)]; exact Pr.hEb t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 t)]
      exact mul_le_mul (Pr.hFb t) h2 (norm_nonneg _) Pr.KF0
  have bGV : ∀ t, 0 ≤ t → ‖(lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
      ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t‖ ≤ |lam| * A + ν⁻¹ * Pr.KE * A + ν⁻¹ * Pr.KF * A := by
    intro t ht
    obtain ⟨h1, h2⟩ := hA t ht
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (Pr.hE0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Pr.hEb t) hLi.le) h1 (norm_nonneg _)
        (mul_nonneg hLi.le Pr.KE0)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (Pr.hF0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Pr.hFb t) hLi.le) h2 (norm_nonneg _)
        (mul_nonneg hLi.le Pr.KF0)
  -- the generators almost everywhere
  have h1 := congrArg Prod.fst hU
  have h2 := congrArg Prod.snd hU
  simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add] at h1 h2
  have hT1 : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 =
      (lam : ℂ) • (U1 : 𝓗) - Pr.Bm.op (U2 : 𝓗) := by rw [← h1]; abel
  have hT2 : ouGen ha U2 =
      (lam : ℂ) • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗) - (Pr.Rm hν0).op (U2 : 𝓗) := by
    rw [← h2]; abel
  have ae1 : ∀ᵐ t ∂(ouMeasure a),
      ((commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 : 𝓗) : ℝ → ℂ) t -
        (Pr.Vm.f t : ℂ) * ((U1 : 𝓗) : ℝ → ℂ) t =
      ((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t + (Pr.F t : ℂ) * v t := by
    rw [hT1]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (U1 : 𝓗)) (Pr.Bm.op (U2 : 𝓗)),
      Lp.coeFn_smul (lam : ℂ) (U1 : 𝓗), Pr.Bm.op_ae (U2 : 𝓗), (ouRep_spec ha hf1).2.1,
      (ouRep_spec ha hf2).2.1] with t e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, e5, smul_eq_mul]
    show (lam : ℂ) * u t - ((-Pr.F t : ℝ) : ℂ) * v t - ((Pr.μ - Pr.E t : ℝ) : ℂ) * u t = _
    push_cast; ring
  have ae2 : ∀ᵐ t ∂(ouMeasure a), ((ouGen ha U2 : 𝓗) : ℝ → ℂ) t =
      (lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t - ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t := by
    rw [hT2]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗))
        ((Pr.Rm hν0).op (U2 : 𝓗)),
      Lp.coeFn_sub ((lam : ℂ) • (U2 : 𝓗)) ((Pr.Cm hν0).op (U1 : 𝓗)),
      Lp.coeFn_smul (lam : ℂ) (U2 : 𝓗), (Pr.Cm hν0).op_ae (U1 : 𝓗), (Pr.Rm hν0).op_ae (U2 : 𝓗),
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with t e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, e7, smul_eq_mul]
    rfl
  have aeIoi : ∀ {p : ℝ → Prop} {x : ℝ}, 0 ≤ x → (∀ᵐ t ∂(ouMeasure a), p t) →
      ∀ᵐ t ∂(volume.restrict (Ioi x)), p t := fun hx h =>
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx) ((ouMeasure_ac a).ae_le h)
  refine
    { du := evenExt_hasDerivAt' (fun t ht => comp_hasDerivAt L (c1 t ht)) cLu cLu'
        (by show L (u' 0) = 0; rw [u'0, map_zero])
      dv := evenExt_hasDerivAt' (fun t ht => comp_hasDerivAt L (c2 t ht)) cLv cLv'
        (by show L (v' 0) = 0; rw [v'0, map_zero])
      du' := fun x => ?_
      dv' := fun x => ?_
      u'0 := by rw [oddExt_of_nonneg le_rfl]; show L (u' 0) = 0; rw [u'0, map_zero]
      v'0 := by rw [oddExt_of_nonneg le_rfl]; show L (v' 0) = 0; rw [v'0, map_zero]
      bdd := ⟨A, fun x hx => ?_⟩
      contE := (hEc.comp continuous_abs).continuousOn
      contF := (hFc.comp continuous_abs).continuousOn
      fluxU := fun x hx => ?_
      fluxV := fun x hx => ?_ }
  · have h := oddExt_hasDerivAt' (g' := fun x => L (u' x))
      (g'' := fun x => ν⁻¹ * (a * x * L (u' x) + (lam - Pr.μ + Pr.E x) * L (u x) +
        Pr.F x * L (v x)))
      (fun t ht => (comp_hasDerivAt L (c3 t ht)).congr_deriv (by
        have e : (ν : ℂ)⁻¹ * (((a * t : ℝ) : ℂ) * u' t + ((lam : ℂ) - (Pr.μ : ℂ) + (Pr.E t : ℂ)) *
            u t + (Pr.F t : ℂ) * v t - 0) = ((ν⁻¹ : ℝ) : ℂ) * (((a * t : ℝ) : ℂ) * u' t +
            (((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t + (Pr.F t : ℂ) * v t)) := by
          push_cast; ring
        rw [e, hL, map_add, hL, eU]
        ring))
      cLu' (continuousOn_const.mul ((((continuous_const.mul continuous_id).continuousOn.mul
        cLu').add ((continuous_const.add hEc).continuousOn.mul cLu)).add
        (hFc.continuousOn.mul cLv))) (by show L (u' 0) = 0; rw [u'0, map_zero]) x
    refine h.congr_deriv ?_
    have e := mul_oddExt (fun x => L (u' x)) x
    show ν⁻¹ * (a * |x| * L (u' |x|) + (lam - Pr.μ + Pr.E |x|) * L (u |x|) +
      Pr.F |x| * L (v |x|)) = ν⁻¹ * (a * x * oddExt (fun x => L (u' x)) x +
        (lam - Pr.μ + Pr.E |x|) * L (u |x|) + Pr.F |x| * L (v |x|))
    rw [mul_assoc a x, e]
    ring
  · have h := oddExt_hasDerivAt' (g' := fun x => L (v' x))
      (g'' := fun x => a * x * L (v' x) + lam * L (v x) - ν⁻¹ * Pr.E x * L (u x) -
        ν⁻¹ * Pr.F x * L (v x))
      (fun t ht => (comp_hasDerivAt L (c4 t ht)).congr_deriv (by
        have e : ((a * t : ℝ) : ℂ) * v' t + (lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
            ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t - 0 = ((a * t : ℝ) : ℂ) * v' t +
            ((lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t - ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) := by
          ring
        rw [e, map_add, hL, eV]
        ring))
      cLv' (((((continuous_const.mul continuous_id).continuousOn.mul cLv').add
        (continuousOn_const.mul cLv)).sub ((continuous_const.mul hEc).continuousOn.mul cLu)).sub
        ((continuous_const.mul hFc).continuousOn.mul cLv))
      (by show L (v' 0) = 0; rw [v'0, map_zero]) x
    refine h.congr_deriv ?_
    have e := mul_oddExt (fun x => L (v' x)) x
    show a * |x| * L (v' |x|) + lam * L (v |x|) - ν⁻¹ * Pr.E |x| * L (u |x|) -
      ν⁻¹ * Pr.F |x| * L (v |x|) = a * x * oddExt (fun x => L (v' x)) x + lam * L (v |x|) -
        ν⁻¹ * Pr.E |x| * L (u |x|) - ν⁻¹ * Pr.F |x| * L (v |x|)
    rw [mul_assoc a x, e]
    ring
  · rw [evenExt_of_nonneg hx, evenExt_of_nonneg hx]
    exact ⟨(hL1 _).trans (hA x hx).1, (hL1 _).trans (hA x hx).2⟩
  · have hfl := common_fuel_flux ha hν1 hν2.le Hn U1 hx
    rw [show (∫ t in Ioi x, (ouW (a / ν) t : ℂ) *
        (((commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 : 𝓗) : ℝ → ℂ) t -
          (Pr.Vm.f t : ℂ) * ((U1 : 𝓗) : ℝ → ℂ) t)) =
        ∫ t in Ioi x, (ouW (a / ν) t : ℂ) * (((lam - Pr.μ + Pr.E t : ℝ) : ℂ) * u t +
          (Pr.F t : ℂ) * v t) from integral_congr_ae (by
        filter_upwards [aeIoi hx ae1] with t ht
        rw [ht])] at hfl
    have h := flux_comp hb (g := fun t => (lam - Pr.μ + Pr.E t) * L (u t) + Pr.F t * L (v t))
      cGU bGU hx L hL (fun t _ => eU t) hfl
    rw [oddExt_of_nonneg hx, gmL_eq_ouW, h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := hx.trans (mem_Ioi.mp ht).le
    simp only [evenExt_of_nonneg ht0, gmL_eq_ouW]
  · have hfl := ouRep_backward_flux ha U2 hx
    rw [show (∫ t in Ioi x, (ouW a t : ℂ) * ((ouGen ha U2 : 𝓗) : ℝ → ℂ) t) =
        ∫ t in Ioi x, (ouW a t : ℂ) * ((lam : ℂ) * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
          ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) from integral_congr_ae (by
        filter_upwards [aeIoi hx ae2] with t ht
        rw [ht])] at hfl
    have h := flux_comp (c := 1) ha (g := fun t => lam * L (v t) - ν⁻¹ * Pr.E t * L (u t) -
      ν⁻¹ * Pr.F t * L (v t)) cGV bGV hx L hL (fun t _ => eV t)
      (by rw [Complex.ofReal_one, one_mul]; exact hfl)
    have e1 : ∀ t, gmL a (1 / 1) t = ouW a t := fun t => by rw [gmL_eq_ouW, div_one]
    rw [oddExt_of_nonneg hx, e1, h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := hx.trans (mem_Ioi.mp ht).le
    show _ = gmL a (1 / 1) t * _
    rw [e1]
    simp only [evenExt_of_nonneg ht0]

/-- **The energy step of Lemma `uc8:fastcol`**: for `𝓛φ = λφ`, `0 ≤ λ ≤ C_MP²`, `E, F ≤ C_MP²`,
and components of norm at most one, `‖φ'‖² ≤ 5C_MP²` for both components. -/
theorem fast_energy (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) (hμ1 : Pr.μ ≤ 1) {P CM lam : ℝ}
    (haP : a ≤ P) (hP4 : 4 ≤ P) (hCM : 1 ≤ CM) (hE : ∀ x > 0, Pr.E x ≤ CM * P ^ 2)
    (hF : ∀ x > 0, Pr.F x ≤ CM * P ^ 2) (hlam0 : 0 ≤ lam) (hlam : lam ≤ CM * P ^ 2)
    (U : (ouDomain ha).prod (ouDomain ha))
    (hU : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = (lam : ℂ) • (U : 𝓗 × 𝓗))
    (hn1 : ‖(U : 𝓗 × 𝓗).1‖ ≤ 1) (hn2 : ‖(U : 𝓗 × 𝓗).2‖ ≤ 1) :
    formNormSq ha (U : 𝓗 × 𝓗).1 ≤ 5 * (CM * P ^ 2) ∧
      formNormSq ha (U : 𝓗 × 𝓗).2 ≤ 5 * (CM * P ^ 2) := by
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩ with hU1
  set U2 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩ with hU2
  have hf1 := mem_formDomain_of_ouDomain ha U1
  have hf2 := mem_formDomain_of_ouDomain ha U2
  have hP0 : 0 < P := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hCP : 0 ≤ CM * P ^ 2 := by positivity
  have hP2 : P ^ 2 ≤ CM * P ^ 2 := le_mul_of_one_le_left (by positivity) hCM
  have hPP : 4 * P ≤ P ^ 2 := by nlinarith
  have h1 := congrArg Prod.fst hU
  have h2 := congrArg Prod.snd hU
  simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add] at h1 h2
  have hT1 : commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 =
      (lam : ℂ) • (U1 : 𝓗) - Pr.Bm.op (U2 : 𝓗) := by rw [← h1]; abel
  have hT2 : ouGen ha U2 =
      (lam : ℂ) • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗) - (Pr.Rm hν0).op (U2 : 𝓗) := by
    rw [← h2]; abel
  have hn1' : ‖(U1 : 𝓗)‖ ≤ 1 := hn1
  have hn2' : ‖(U2 : 𝓗)‖ ≤ 1 := hn2
  -- the multipliers
  have bB : ‖(Pr.Bm.op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ ≤ CM * P ^ 2 := by
    refine (BurnRows.norm_mult_op_le_of_bound hCP Pr.Bm (fun x hx => ?_) _).trans
      (mul_le_of_le_one_right hCP hn2')
    show |-Pr.F x| ≤ _
    rw [abs_neg, abs_of_nonneg (Pr.hF0 x)]; exact hF x hx
  have bC : ‖((Pr.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) (U1 : 𝓗)‖ ≤ 2 * (CM * P ^ 2) := by
    refine (BurnRows.norm_mult_op_le_of_bound (by positivity) (Pr.Cm hν0) (fun x hx => ?_)
      _).trans (mul_le_of_le_one_right (by positivity) hn1')
    show |ν⁻¹ * Pr.E x| ≤ _
    rw [abs_of_nonneg (mul_nonneg hLi.le (Pr.hE0 x))]
    exact mul_le_mul hL2 (hE x hx) (Pr.hE0 x) (by norm_num)
  have bR : ‖((Pr.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ ≤ 2 * (CM * P ^ 2) := by
    refine (BurnRows.norm_mult_op_le_of_bound (by positivity) (Pr.Rm hν0) (fun x hx => ?_)
      _).trans (mul_le_of_le_one_right (by positivity) hn2')
    show |ν⁻¹ * Pr.F x| ≤ _
    rw [abs_of_nonneg (mul_nonneg hLi.le (Pr.hF0 x))]
    exact mul_le_mul hL2 (hF x hx) (Pr.hF0 x) (by norm_num)
  -- the forms
  have D1 : formNormSq ha (U1 : 𝓗) ≤ 5 * (CM * P ^ 2) := by
    have hin : (inner ℂ (U1 : 𝓗)
        (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1))).re ≤ CM * P ^ 2 := by
      rw [hT1, neg_sub, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
        inner_self_eq_norm_sq_to_K]
      have e : ((((‖(U1 : 𝓗)‖ : ℝ) : ℂ)) ^ 2).re = ‖(U1 : 𝓗)‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h3 : (inner ℂ (U1 : 𝓗) ((Pr.Bm.op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗))).re ≤ CM * P ^ 2 := by
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        calc ‖(U1 : 𝓗)‖ * ‖(Pr.Bm.op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ ≤ 1 * (CM * P ^ 2) :=
              mul_le_mul hn1' bB (norm_nonneg _) zero_le_one
          _ = CM * P ^ 2 := one_mul _
      have h4 : 0 ≤ lam * ‖(U1 : 𝓗)‖ ^ 2 := by positivity
      have h5 : (((‖(U1 : 𝓗)‖ : ℝ) : ℂ) ^ 2).re = ‖(U1 : 𝓗)‖ ^ 2 := e
      have h6 : lam * (((‖(U1 : 𝓗)‖ : ℝ) : ℂ) ^ 2).re = lam * ‖(U1 : 𝓗)‖ ^ 2 := by rw [h5]
      refine le_trans (sub_le_sub_left (le_of_eq h6.symm) _) ?_
      linarith
    have h3 := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ U1 hin
    have h4 : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (U1 : 𝓗) x‖ ^ 2 ∂(ouMeasure a) := by
      refine integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _)
      show 0 ≤ Pr.μ - (Pr.μ - Pr.E x)
      linarith [Pr.hE0 x]
    have h5 : ‖(U1 : 𝓗)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn1'
    have h6 : ((1 - ν) * a / 2 + Pr.μ) * ‖(U1 : 𝓗)‖ ^ 2 ≤ a / 4 + 1 := by
      have h7 : (1 - ν) * a / 2 + Pr.μ ≤ a / 4 + 1 := by nlinarith
      have h8 : 0 ≤ ‖(U1 : 𝓗)‖ ^ 2 := sq_nonneg _
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      have h10 : (a / 4 + 1) * ‖(U1 : 𝓗)‖ ^ 2 ≤ (a / 4 + 1) * 1 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    have h7 := formNormSq_nonneg' ha (U1 : 𝓗)
    have h8 : 1 / 2 * formNormSq ha (U1 : 𝓗) ≤ ν * formNormSq ha (U1 : 𝓗) :=
      mul_le_mul_of_nonneg_right hν1 h7
    linarith
  have D2 : formNormSq ha (U2 : 𝓗) ≤ 5 * (CM * P ^ 2) := by
    have h3 : formNormSq ha (U2 : 𝓗) = -(inner ℂ (U2 : 𝓗) (ouGen ha U2)).re :=
      (re_inner_ouGen ha U2).symm
    have h4 : ‖ouGen ha U2‖ ≤ 5 * (CM * P ^ 2) := by
      rw [hT2]
      refine (norm_sub_le _ _).trans ?_
      have h5 := norm_sub_le ((lam : ℂ) • (U2 : 𝓗)) ((Pr.Cm hν0).op (U1 : 𝓗))
      have h6 : ‖(lam : ℂ) • (U2 : 𝓗)‖ ≤ CM * P ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0]
        calc lam * ‖(U2 : 𝓗)‖ ≤ CM * P ^ 2 * 1 := mul_le_mul hlam hn2' (norm_nonneg _) hCP
          _ = CM * P ^ 2 := mul_one _
      linarith
    rw [h3]
    have h5 : -(inner ℂ (U2 : 𝓗) (ouGen ha U2)).re ≤ ‖inner ℂ (U2 : 𝓗) (ouGen ha U2)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    refine h5.trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖(U2 : 𝓗)‖ * ‖ouGen ha U2‖ ≤ 1 * (5 * (CM * P ^ 2)) :=
          mul_le_mul hn2' h4 (norm_nonneg _) zero_le_one
      _ = 5 * (CM * P ^ 2) := one_mul _
  exact ⟨D1, D2⟩

/-- **The values of Lemma `uc8:fastcol` near the strip**: under the hypotheses of `fast_energy` and
`e^{a/2} ≤ P`, `|φ| ≤ 8C_MP` on `[0, 1 + 1/a]`. -/
theorem fast_values (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) (hμ1 : Pr.μ ≤ 1) {P CM lam : ℝ} (hPe : Real.exp (a / 2) ≤ P)
    (haP : a ≤ P) (hP4 : 4 ≤ P) (hCM : 1 ≤ CM) (hE : ∀ x > 0, Pr.E x ≤ CM * P ^ 2)
    (hF : ∀ x > 0, Pr.F x ≤ CM * P ^ 2) (hlam0 : 0 ≤ lam) (hlam : lam ≤ CM * P ^ 2)
    (U : (ouDomain ha).prod (ouDomain ha))
    (hU : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = (lam : ℂ) • (U : 𝓗 × 𝓗))
    (hn1 : ‖(U : 𝓗 × 𝓗).1‖ ≤ 1) (hn2 : ‖(U : 𝓗 × 𝓗).2‖ ≤ 1) :
    ∀ x ∈ Icc 0 (1 + 1 / a), ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ 8 * CM * P ∧
      ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ 8 * CM * P := by
  obtain ⟨D1, D2⟩ := fast_energy Pr ha hν1 hν2 hν0 hμ1 haP hP4 hCM hE hF hlam0 hlam U hU hn1 hn2
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩ with hU1
  set U2 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩ with hU2
  have hP0 : 0 < P := by linarith
  have hP2 : P ^ 2 ≤ CM * P ^ 2 := le_mul_of_one_le_left (by positivity) hCM
  have hPP : 4 * P ≤ P ^ 2 := by nlinarith
  have hn1' : ‖(U1 : 𝓗)‖ ≤ 1 := hn1
  have hn2' : ‖(U2 : 𝓗)‖ ≤ 1 := hn2
  -- the point values
  have key : ∀ (w : ouDomain ha), ‖(w : 𝓗)‖ ≤ 1 → formNormSq ha (w : 𝓗) ≤ 5 * (CM * P ^ 2) →
      ∀ x ∈ Icc 0 (1 + 1 / a), ‖ouRep ha (w : 𝓗) x‖ ≤ 8 * CM * P := by
    intro w hw hD x hx
    have h3 := conjRep_pow_four_le_form ha (mem_formDomain_of_ouDomain ha w) hx.1
    have h4 : ‖conjRep ha (w : 𝓗) x‖ ^ 4 ≤ 24 * (CM * P ^ 2) := by
      refine h3.trans ?_
      have h5 : ‖(w : 𝓗)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
      have h6 : 0 ≤ ‖(w : 𝓗)‖ ^ 2 := sq_nonneg _
      have h7 : formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2 ≤ 6 * (CM * P ^ 2) := by
        have : a / 2 * ‖(w : 𝓗)‖ ^ 2 ≤ a / 2 * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
        linarith
      have h8 : 0 ≤ formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2 := by
        have := formNormSq_nonneg' ha (w : 𝓗); positivity
      calc 4 * ‖(w : 𝓗)‖ ^ 2 * (formNormSq ha (w : 𝓗) + a / 2 * ‖(w : 𝓗)‖ ^ 2) ≤
          4 * 1 * (6 * (CM * P ^ 2)) := mul_le_mul (by linarith) h7 h8 (by norm_num)
        _ = 24 * (CM * P ^ 2) := by ring
    rw [BurnRows.norm_ouRep_eq_exp_mul_conjRep ha]
    have h5 := BurnRows.exp_quarter_le_on_phys (c := 1) ha1 zero_le_one hx.1 hx.2
    have h6 : Real.exp (a * x ^ 2 / 4) ^ 4 ≤ 27 * P ^ 2 := by
      calc Real.exp (a * x ^ 2 / 4) ^ 4 ≤
          (Real.exp (1 / 2 + 1 ^ 2 / 4) * Real.exp (a / 4)) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h5 4
        _ = Real.exp 1 ^ 3 * Real.exp (a / 2) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
              ← Real.exp_nat_mul]
            congr 2 <;> (push_cast; ring)
        _ ≤ 27 * P ^ 2 := by
            have h7 : Real.exp 1 ^ 3 ≤ 3 ^ 3 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
            have h8 := pow_le_pow_left₀ (Real.exp_pos _).le hPe 2
            calc Real.exp 1 ^ 3 * Real.exp (a / 2) ^ 2 ≤ 3 ^ 3 * P ^ 2 :=
                  mul_le_mul h7 h8 (by positivity) (by norm_num)
              _ = 27 * P ^ 2 := by norm_num
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [mul_pow]
    calc Real.exp (a * x ^ 2 / 4) ^ 4 * ‖conjRep ha (w : 𝓗) x‖ ^ 4 ≤
        (27 * P ^ 2) * (24 * (CM * P ^ 2)) := mul_le_mul h6 h4 (by positivity) (by positivity)
      _ = 648 * CM * P ^ 4 := by ring
      _ ≤ 4096 * CM ^ 4 * P ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h7 : CM ≤ CM ^ 4 := le_self_pow₀ hCM (by norm_num)
          linarith
      _ = (8 * CM * P) ^ 4 := by ring
  intro x hx
  exact ⟨key U1 hn1' D1 x hx, key U2 hn2' D2 x hx⟩

end Operator

end ThermoBlowup.FastCol
