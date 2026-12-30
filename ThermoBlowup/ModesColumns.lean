/-
Copyright (c) 2026. All rights reserved.

# The columns of the profile family as classical functions, and Lemma `uc8:trick`

* `eigen_deriv_poly`, `eigen_classical`: an eigenvector of the realized `𝓛_β` with polynomially bounded
  representatives consists of classical Neumann functions that solve the eigenvalue equation pointwise and
  grow at most polynomially together with two derivatives;
* `phiU1`, `phiU2`, `phiV1`, `phiV2`, **`IsNamed.columns_classical`**: this holds for the five columns of a
  named profile family;
* `readIn`, **`IsNamed.columns_transfer`**: the columns of a large profile, read in the Gaussian space of any
  other parameter, lie in the operator domain there;
* **`IsNamed.uc8_trick_column`**: the column formula `(uc8:trickcolumn)` of Lemma `uc8:trick`.
-/
import ThermoBlowup.ModesFrozen

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Modes

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.CentralCol

/-! ### Eigenvectors as classical functions -/

/-- A flux integral against a polynomially bounded function. -/
lemma flux_poly_bound {b : ℝ} (hb : 0 < b) (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (C : ℝ) (G : ℝ → ℂ), 0 ≤ C → (∀ t, 0 < t → ‖G t‖ ≤ C * (1 + t) ^ k) → ∀ x, 0 ≤ x →
      ‖∫ t in Ioi x, (ouW b t : ℂ) * G t‖ ≤ ouW b x * (C * M * (1 + x) ^ k) := by
  have := isFiniteMeasure_ouMeasure hb
  have hI : IntegrableOn (fun s => ouW b s * (1 + s) ^ k) (Ioi 0) := by
    have hm : MemLp (fun s : ℝ => (1 + s) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := 1) (k := k) fun s hs => by
        rw [one_mul, abs_of_nonneg (by positivity)]
    exact integrableOn_ouW_mul hb (hm.integrable one_le_two)
  refine ⟨∫ s in Ioi 0, ouW b s * (1 + s) ^ k,
    setIntegral_nonneg measurableSet_Ioi fun s hs => by
      have h0 : (0 : ℝ) < s := hs
      have := ouW_pos b s
      positivity, fun C G hC hG x hx => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∫ t in Ioi x, ‖(ouW b t : ℂ) * G t‖ ≤ ∫ t in Ioi x, C * (ouW b t * (1 + t) ^ k) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      ((hI.mono_set (Ioi_subset_Ioi hx)).const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt hx ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos b t)]
    calc ouW b t * ‖G t‖ ≤ ouW b t * (C * (1 + t) ^ k) :=
          mul_le_mul_of_nonneg_left (hG t ht0) (ouW_pos b t).le
      _ = C * (ouW b t * (1 + t) ^ k) := by ring
  refine h1.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (gauss_poly_tail hb k hx) hC).trans (le_of_eq (by ring))

section Eigen

variable {ν β : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The derivatives of an eigenvector grow at most polynomially**: if the representatives of an
eigenvector of `𝓛_β` (real eigenvalue) are bounded by `A(1 + x)^k`, then so are their derivatives, by the
flux formulas at infinity (Proposition `rc9:Qfree`). -/
theorem eigen_deriv_poly {a : ℝ} (D : ProfileCoupledData ν β a) (hν2 : ν < 1)
    {hb : 0 < a / ν} {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn)
    (φ : (ouDomain D.ha).prod (ouDomain D.ha)) {lam : ℝ}
    (hφ : D.linOp φ = (lam : ℂ) • (φ : H2Space a)) {A : ℝ} {k : ℕ}
    (hA : ∀ x, 0 ≤ x → ‖ouRep D.ha (φ : H2Space a).1 x‖ ≤ A * (1 + x) ^ k ∧
      ‖ouRep D.ha (φ : H2Space a).2 x‖ ≤ A * (1 + x) ^ k) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ x, 0 ≤ x → ‖ouRepD D.ha (φ : H2Space a).1 x‖ ≤ A' * (1 + x) ^ k ∧
      ‖ouRepD D.ha (φ : H2Space a).2 x‖ ≤ A' * (1 + x) ^ k := by
  have ha := D.ha
  have hν1 := D.hν1
  have hν0 : 0 < ν := by linarith
  obtain ⟨U1, hU1⟩ : ∃ U1 : ouDomain ha, U1 = ⟨(φ : H2Space a).1, (Submodule.mem_prod.mp φ.2).1⟩ :=
    ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ouDomain ha, U2 = ⟨(φ : H2Space a).2, (Submodule.mem_prod.mp φ.2).2⟩ :=
    ⟨_, rfl⟩
  have c1 : (U1 : Lp ℂ 2 (ouMeasure a)) = (φ : H2Space a).1 := by rw [hU1]
  have c2 : (U2 : Lp ℂ 2 (ouMeasure a)) = (φ : H2Space a).2 := by rw [hU2]
  have hf1 := mem_formDomain_of_ouDomain ha U1
  have hf2 := mem_formDomain_of_ouDomain ha U2
  rw [← c1, ← c2] at hA ⊢
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hA 0 le_rfl).1
    simpa using this
  -- the generators almost everywhere
  have h1 := congrArg Prod.fst hφ
  have h2 := congrArg Prod.snd hφ
  have h1' : commonOp ha hν1 hν2.le D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound U1 +
      D.prof.Bm.op (U2 : Lp ℂ 2 (ouMeasure a)) = (lam : ℂ) • (U1 : Lp ℂ 2 (ouMeasure a)) := by
    rw [hU1, hU2]; exact h1
  have h2' : ouGen ha U2 + ((D.prof.Cm hν0).op (U1 : Lp ℂ 2 (ouMeasure a)) +
      (D.prof.Rm hν0).op (U2 : Lp ℂ 2 (ouMeasure a))) = (lam : ℂ) • (U2 : Lp ℂ 2 (ouMeasure a)) := by
    rw [hU1, hU2]; exact h2
  have hT1 := eq_sub_of_add_eq h1'
  have hT2 := eq_sub_of_add_eq h2'
  have ae1 : ∀ᵐ t ∂(ouMeasure a),
      ((commonOp ha hν1 hν2.le D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound U1 :
          Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t -
        (D.prof.Vm.f t : ℂ) * ((U1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t =
      ((lam - D.prof.μ + D.prof.E t : ℝ) : ℂ) * ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t +
        (D.prof.F t : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t := by
    rw [hT1]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (U1 : Lp ℂ 2 (ouMeasure a)))
        (D.prof.Bm.op (U2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (lam : ℂ) (U1 : Lp ℂ 2 (ouMeasure a)),
      D.prof.Bm.op_ae (U2 : Lp ℂ 2 (ouMeasure a)), (ouRep_spec ha hf1).2.1,
      (ouRep_spec ha hf2).2.1] with t e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, e5, smul_eq_mul]
    show (lam : ℂ) * _ - ((-D.prof.F t : ℝ) : ℂ) * _ - ((D.prof.μ - D.prof.E t : ℝ) : ℂ) * _ = _
    push_cast; ring
  have ae2 : ∀ᵐ t ∂(ouMeasure a), ((ouGen ha U2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t =
      (lam : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t -
        (((ν⁻¹ * D.prof.E t : ℝ) : ℂ) * ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t +
          ((ν⁻¹ * D.prof.F t : ℝ) : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t) := by
    rw [hT2]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (U2 : Lp ℂ 2 (ouMeasure a)))
        ((D.prof.Cm hν0).op (U1 : Lp ℂ 2 (ouMeasure a)) +
          (D.prof.Rm hν0).op (U2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_add ((D.prof.Cm hν0).op (U1 : Lp ℂ 2 (ouMeasure a)))
        ((D.prof.Rm hν0).op (U2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (lam : ℂ) (U2 : Lp ℂ 2 (ouMeasure a)),
      (D.prof.Cm hν0).op_ae (U1 : Lp ℂ 2 (ouMeasure a)),
      (D.prof.Rm hν0).op_ae (U2 : Lp ℂ 2 (ouMeasure a)),
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with t e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.sub_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5, e6, e7, smul_eq_mul]
    rfl
  have aeIoi : ∀ {p : ℝ → Prop} {x : ℝ}, 0 ≤ x → (∀ᵐ t ∂(ouMeasure a), p t) →
      ∀ᵐ t ∂(volume.restrict (Ioi x)), p t := fun hx h =>
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx) ((ouMeasure_ac a).ae_le h)
  -- the bounds
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hKE := D.prof.KE0
  have hKF := D.prof.KF0
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (|lam| + |D.prof.μ| + D.prof.KE) * A + D.prof.KF * A := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = |lam| * A + (ν⁻¹ * D.prof.KE * A + ν⁻¹ * D.prof.KF * A) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have bGU : ∀ t, 0 < t → ‖((lam - D.prof.μ + D.prof.E t : ℝ) : ℂ) *
      ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t + (D.prof.F t : ℂ) *
      ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t‖ ≤ C₁ * (1 + t) ^ k := by
    intro t ht
    obtain ⟨h3, h4⟩ := hA t ht.le
    have e : C₁ * (1 + t) ^ k = (|lam| + |D.prof.μ| + D.prof.KE) * (A * (1 + t) ^ k) +
        D.prof.KF * (A * (1 + t) ^ k) := by rw [hC₁]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_of_nonneg (D.prof.hE0 t)]; exact D.prof.hEb t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.prof.hF0 t)]
      exact mul_le_mul (D.prof.hFb t) h4 (norm_nonneg _) hKF
  have bGV : ∀ t, 0 < t → ‖(lam : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t -
      (((ν⁻¹ * D.prof.E t : ℝ) : ℂ) * ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t +
        ((ν⁻¹ * D.prof.F t : ℝ) : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t)‖ ≤
      C₂ * (1 + t) ^ k := by
    intro t ht
    obtain ⟨h3, h4⟩ := hA t ht.le
    have e : C₂ * (1 + t) ^ k = |lam| * (A * (1 + t) ^ k) + (ν⁻¹ * D.prof.KE * (A * (1 + t) ^ k) +
        ν⁻¹ * D.prof.KF * (A * (1 + t) ^ k)) := by rw [hC₂]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (D.prof.hE0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.prof.hEb t) hLi.le) h3 (norm_nonneg _)
        (mul_nonneg hLi.le hKE)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (D.prof.hF0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.prof.hFb t) hLi.le) h4 (norm_nonneg _)
        (mul_nonneg hLi.le hKF)
  obtain ⟨M₁, hM₁, k1⟩ := flux_poly_bound hb k
  obtain ⟨M₂, hM₂, k2⟩ := flux_poly_bound ha k
  refine ⟨ν⁻¹ * (C₁ * M₁) + C₂ * M₂, by positivity, fun x hx => ?_⟩
  have hx1 : 0 ≤ (1 + x) ^ k := by positivity
  constructor
  · have f1 := common_fuel_flux ha hν1 hν2.le Hn U1 hx
    rw [integral_congr_ae ((aeIoi hx ae1).mono fun t ht => by rw [ht])] at f1
    have f2 := k1 C₁ _ hC₁0 bGU x hx
    have f3 := congrArg norm f1
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hν0, abs_of_pos (ouW_pos _ _)] at f3
    rw [← f3] at f2
    have hw := ouW_pos (a / ν) x
    have f4 : ouW (a / ν) x * (ν * ‖ouRepD ha (U1 : Lp ℂ 2 (ouMeasure a)) x‖) ≤
        ouW (a / ν) x * (C₁ * M₁ * (1 + x) ^ k) := by
      refine le_trans (le_of_eq (by ring)) f2
    have f5 := le_of_mul_le_mul_left f4 hw
    have f6 := mul_le_mul_of_nonneg_left f5 hLi.le
    rw [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at f6
    refine f6.trans ?_
    have : 0 ≤ C₂ * M₂ * (1 + x) ^ k := by positivity
    linarith
  · have f1 := ouRep_backward_flux ha U2 hx
    rw [integral_congr_ae ((aeIoi hx ae2).mono fun t ht => by rw [ht])] at f1
    have f2 := k2 C₂ _ hC₂0 bGV x hx
    have f3 := congrArg norm f1
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos _ _)] at f3
    rw [← f3] at f2
    have f5 := le_of_mul_le_mul_left f2 (ouW_pos a x)
    refine f5.trans ?_
    have : 0 ≤ ν⁻¹ * (C₁ * M₁) * (1 + x) ^ k := by positivity
    linarith

set_option maxHeartbeats 1000000 in
/-- **The real parts of an eigenvector are classical Neumann functions**: with `u, v` the real parts of
the representatives of an eigenvector of `𝓛_β` (real eigenvalue `λ`, polynomial growth) and `u', v'` those
of their derivatives, `u` and `v` are `C²` on `[0, ∞)` with the second derivatives
`u'' = ν⁻¹(axu' + (λ − μ + E)u + Efv)`, `v'' = axv' + λv − ν⁻¹E(u + fv)`, `u'(0) = v'(0) = 0`, and all
three derivatives grow at most polynomially. -/
theorem eigen_classical {a : ℝ} (D : ProfileCoupledData ν β a) (hν2 : ν < 1)
    (hEc : Continuous D.prof.E)
    (hFc : Continuous D.prof.F) {hb : 0 < a / ν} {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn)
    (φ : (ouDomain D.ha).prod (ouDomain D.ha)) {lam : ℝ}
    (hφ : D.linOp φ = (lam : ℂ) • (φ : H2Space a)) {A : ℝ} {k : ℕ}
    (hA : ∀ x, 0 ≤ x → ‖ouRep D.ha (φ : H2Space a).1 x‖ ≤ A * (1 + x) ^ k ∧
      ‖ouRep D.ha (φ : H2Space a).2 x‖ ≤ A * (1 + x) ^ k)
    {u u' v v' : ℝ → ℝ} (hu : u = fun x => (ouRep D.ha (φ : H2Space a).1 x).re)
    (hu' : u' = fun x => (ouRepD D.ha (φ : H2Space a).1 x).re)
    (hv : v = fun x => (ouRep D.ha (φ : H2Space a).2 x).re)
    (hv' : v' = fun x => (ouRepD D.ha (φ : H2Space a).2 x).re) :
    ClassicalNeumann u u' (fun x => ν⁻¹ * (a * x * u' x + (lam - D.prof.μ + D.prof.E x) * u x +
        D.prof.F x * v x)) ∧
      ClassicalNeumann v v' (fun x => a * x * v' x + lam * v x - ν⁻¹ * D.prof.E x * u x -
        ν⁻¹ * D.prof.F x * v x) := by
  have ha := D.ha
  have hν1 := D.hν1
  have hν0 : 0 < ν := by linarith
  obtain ⟨A', hA'0, hA'⟩ := eigen_deriv_poly D hν2 Hn φ hφ hA
  obtain ⟨c1, c2, c3, c4⟩ := BurnRows.coupled_res_classical D.prof ha hν1 hν2 hν0 hEc hFc φ
    (z := (lam : ℂ)) (g := 0) (by
      have : coupledOp ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
        (lam : ℂ) • (φ : H2Space a) := hφ
      rw [this, sub_self]) (gu := fun _ => 0) (gv := fun _ => 0)
    continuousOn_const continuousOn_const (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)
  have p1 := (Submodule.mem_prod.mp φ.2).1
  have p2 := (Submodule.mem_prod.mp φ.2).2
  have o1 := ouRep_domain ha ⟨_, p1⟩
  have o2 := ouRep_domain ha ⟨_, p2⟩
  have s1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p1⟩)).1
  have s2 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p2⟩)).1
  have hre : ∀ {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}, HasDerivAt g g' x →
      HasDerivAt (fun t => (g t).re) g'.re x := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have cu : ContinuousOn u (Ici 0) := by rw [hu]; exact Complex.continuous_re.comp_continuousOn s1
  have cv : ContinuousOn v (Ici 0) := by rw [hv]; exact Complex.continuous_re.comp_continuousOn s2
  have cu' : ContinuousOn u' (Ici 0) := by
    rw [hu']; exact Complex.continuous_re.comp_continuousOn o1.1
  have cv' : ContinuousOn v' (Ici 0) := by
    rw [hv']; exact Complex.continuous_re.comp_continuousOn o2.1
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hA 0 le_rfl).1
    simpa using this
  -- the pointwise bounds
  have bu : ∀ x, 0 ≤ x → |u x| ≤ A * (1 + x) ^ k := fun x hx => by
    rw [hu]; exact (Complex.abs_re_le_norm _).trans (hA x hx).1
  have bv : ∀ x, 0 ≤ x → |v x| ≤ A * (1 + x) ^ k := fun x hx => by
    rw [hv]; exact (Complex.abs_re_le_norm _).trans (hA x hx).2
  have bu' : ∀ x, 0 ≤ x → |u' x| ≤ A' * (1 + x) ^ k := fun x hx => by
    rw [hu']; exact (Complex.abs_re_le_norm _).trans (hA' x hx).1
  have bv' : ∀ x, 0 ≤ x → |v' x| ≤ A' * (1 + x) ^ k := fun x hx => by
    rw [hv']; exact (Complex.abs_re_le_norm _).trans (hA' x hx).2
  have hLi : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hKE := D.prof.KE0
  have hKF := D.prof.KF0
  have up : ∀ {x : ℝ}, 0 < x → ∀ {t B : ℝ}, 0 ≤ B → t ≤ B * (1 + x) ^ k →
      t ≤ B * (1 + x) ^ (k + 1) := fun hx t B hB h =>
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) hB)
  have b2u : ∀ x, 0 < x → |ν⁻¹ * (a * x * u' x + (lam - D.prof.μ + D.prof.E x) * u x +
      D.prof.F x * v x)| ≤
      ν⁻¹ * (a * A' + (|lam| + |D.prof.μ| + D.prof.KE) * A + D.prof.KF * A) * (1 + x) ^ (k + 1) := by
    intro x hx
    rw [abs_mul, abs_of_pos hLi, mul_assoc ν⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ hLi.le
    have t1 : |a * x * u' x| ≤ a * A' * (1 + x) ^ (k + 1) := by
      rw [abs_mul, abs_of_pos (mul_pos ha hx)]
      calc a * x * |u' x| ≤ a * (1 + x) * (A' * (1 + x) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha.le) (bu' x hx.le) (abs_nonneg _)
              (by positivity)
        _ = a * A' * (1 + x) ^ (k + 1) := by ring
    have t2 : |(lam - D.prof.μ + D.prof.E x) * u x| ≤
        (|lam| + |D.prof.μ| + D.prof.KE) * A * (1 + x) ^ (k + 1) := by
      refine up hx (by positivity) ?_
      rw [abs_mul, mul_assoc]
      refine mul_le_mul ?_ (bu x hx.le) (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_of_nonneg (D.prof.hE0 x)]; exact D.prof.hEb x
    have t3 : |D.prof.F x * v x| ≤ D.prof.KF * A * (1 + x) ^ (k + 1) := by
      refine up hx (by positivity) ?_
      rw [abs_mul, mul_assoc, abs_of_nonneg (D.prof.hF0 x)]
      exact mul_le_mul (D.prof.hFb x) (bv x hx.le) (abs_nonneg _) hKF
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans
      (le_of_eq (by ring)))
  have b2v : ∀ x, 0 < x → |a * x * v' x + lam * v x - ν⁻¹ * D.prof.E x * u x -
      ν⁻¹ * D.prof.F x * v x| ≤
      (a * A' + |lam| * A + ν⁻¹ * D.prof.KE * A + ν⁻¹ * D.prof.KF * A) * (1 + x) ^ (k + 1) := by
    intro x hx
    have t1 : |a * x * v' x| ≤ a * A' * (1 + x) ^ (k + 1) := by
      rw [abs_mul, abs_of_pos (mul_pos ha hx)]
      calc a * x * |v' x| ≤ a * (1 + x) * (A' * (1 + x) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha.le) (bv' x hx.le) (abs_nonneg _)
              (by positivity)
        _ = a * A' * (1 + x) ^ (k + 1) := by ring
    have t2 : |lam * v x| ≤ |lam| * A * (1 + x) ^ (k + 1) := by
      refine up hx (by positivity) ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bv x hx.le) (abs_nonneg _)
    have t3 : |ν⁻¹ * D.prof.E x * u x| ≤ ν⁻¹ * D.prof.KE * A * (1 + x) ^ (k + 1) := by
      refine up hx (by positivity) ?_
      rw [abs_mul, mul_assoc (ν⁻¹ * D.prof.KE), abs_of_nonneg (mul_nonneg hLi.le (D.prof.hE0 x))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.prof.hEb x) hLi.le) (bu x hx.le) (abs_nonneg _)
        (mul_nonneg hLi.le hKE)
    have t4 : |ν⁻¹ * D.prof.F x * v x| ≤ ν⁻¹ * D.prof.KF * A * (1 + x) ^ (k + 1) := by
      refine up hx (by positivity) ?_
      rw [abs_mul, mul_assoc (ν⁻¹ * D.prof.KF), abs_of_nonneg (mul_nonneg hLi.le (D.prof.hF0 x))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.prof.hFb x) hLi.le) (bv x hx.le) (abs_nonneg _)
        (mul_nonneg hLi.le hKF)
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4).trans (le_of_eq (by ring)))
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, cu, cu', ?_, ?_, ?_⟩,
    ⟨fun x hx => ?_, fun x hx => ?_, cv, cv', ?_, ?_, ?_⟩⟩
  · rw [hu, hu']; exact hre (c1 x hx)
  · have h := hre (c3 x hx)
    rw [hu', hu, hv]
    refine h.congr_deriv ?_
    have e : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (φ : H2Space a).1 x +
        ((lam : ℂ) - (D.prof.μ : ℂ) + (D.prof.E x : ℂ)) * ouRep ha (φ : H2Space a).1 x +
        (D.prof.F x : ℂ) * ouRep ha (φ : H2Space a).2 x - 0) =
        ((ν⁻¹ : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) * ouRepD ha (φ : H2Space a).1 x +
          ((lam - D.prof.μ + D.prof.E x : ℝ) : ℂ) * ouRep ha (φ : H2Space a).1 x +
          ((D.prof.F x : ℝ) : ℂ) * ouRep ha (φ : H2Space a).2 x) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  · exact continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).mul cu').add
      ((continuous_const.add hEc).continuousOn.mul cu)).add (hFc.continuousOn.mul cv))
  · have h0 : ouRepD ha (φ : H2Space a).1 0 = 0 := o1.2.1
    rw [hu']; beta_reduce; rw [h0, Complex.zero_re]
  · obtain ⟨B, hB⟩ : ∃ B, B = max (max A A')
      (ν⁻¹ * (a * A' + (|lam| + |D.prof.μ| + D.prof.KE) * A + D.prof.KF * A)) := ⟨_, rfl⟩
    have h1 : A ≤ B := by rw [hB]; exact (le_max_left _ _).trans (le_max_left _ _)
    have h2 : A' ≤ B := by rw [hB]; exact (le_max_right _ _).trans (le_max_left _ _)
    have h3 := (le_max_right (max A A')
      (ν⁻¹ * (a * A' + (|lam| + |D.prof.μ| + D.prof.KE) * A + D.prof.KF * A)))
    rw [← hB] at h3
    refine ⟨B, k + 1, fun x hx => ⟨?_, ?_, ?_⟩⟩
    · exact (up hx hA0 (bu x hx.le)).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    · exact (up hx hA'0 (bu' x hx.le)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · exact (b2u x hx).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · rw [hv, hv']; exact hre (c2 x hx)
  · have h := hre (c4 x hx)
    rw [hv', hu, hv]
    refine h.congr_deriv ?_
    rw [sub_zero, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  · exact (((((continuousOn_const.mul continuousOn_id).mul cv').add (continuousOn_const.mul cv)).sub
      ((continuous_const.mul hEc).continuousOn.mul cu)).sub
      ((continuous_const.mul hFc).continuousOn.mul cv))
  · have h0 : ouRepD ha (φ : H2Space a).2 0 = 0 := o2.2.1
    rw [hv']; beta_reduce; rw [h0, Complex.zero_re]
  · obtain ⟨B, hB⟩ : ∃ B, B = max (max A A')
      (a * A' + |lam| * A + ν⁻¹ * D.prof.KE * A + ν⁻¹ * D.prof.KF * A) := ⟨_, rfl⟩
    have h1 : A ≤ B := by rw [hB]; exact (le_max_left _ _).trans (le_max_left _ _)
    have h2 : A' ≤ B := by rw [hB]; exact (le_max_right _ _).trans (le_max_left _ _)
    have h3 := (le_max_right (max A A')
      (a * A' + |lam| * A + ν⁻¹ * D.prof.KE * A + ν⁻¹ * D.prof.KF * A))
    rw [← hB] at h3
    refine ⟨B, k + 1, fun x hx => ⟨?_, ?_, ?_⟩⟩
    · exact (up hx hA0 (bv x hx.le)).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    · exact (up hx hA'0 (bv' x hx.le)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · exact (b2v x hx).trans (mul_le_mul_of_nonneg_right h3 (by positivity))

end Eigen

/-! ### The columns of a named profile family as classical functions -/

section Columns

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- `φ_{i,u}'` on `[0, ∞)`. -/
noncomputable def phiU1 (S : FiveModeData ν β a ω D) (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRepD D.ha (S.phi i : H2Space a).1 x).re

/-- `φ_{i,v}'` on `[0, ∞)`. -/
noncomputable def phiV1 (S : FiveModeData ν β a ω D) (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRepD D.ha (S.phi i : H2Space a).2 x).re

/-- `φ_{i,u}'' = ν⁻¹(axφ_u' + (λ_i − μ + E)φ_u + Efφ_v)`, from the eigenvalue equation. -/
noncomputable def phiU2 (S : FiveModeData ν β a ω D) (i : ModeIdx) (x : ℝ) : ℝ :=
  ν⁻¹ * (a * x * phiU1 S i x + (S.eig i - D.prof.μ + D.prof.E x) * S.phiU i x +
    D.prof.F x * S.phiV i x)

/-- `φ_{i,v}'' = axφ_v' + λ_iφ_v − ν⁻¹E(φ_u + fφ_v)`, from the eigenvalue equation. -/
noncomputable def phiV2 (S : FiveModeData ν β a ω D) (i : ModeIdx) (x : ℝ) : ℝ :=
  a * x * phiV1 S i x + S.eig i * S.phiV i x - ν⁻¹ * D.prof.E x * S.phiU i x -
    ν⁻¹ * D.prof.F x * S.phiV i x

/-- A classical Neumann function only depends on its values on `[0, ∞)`. -/
lemma classicalNeumann_congr {φ φ₁ φ₂ ψ ψ₂ : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂)
    (e0 : ∀ x, 0 ≤ x → ψ x = φ x) (e2 : ∀ x, 0 ≤ x → ψ₂ x = φ₂ x) : ClassicalNeumann ψ φ₁ ψ₂ where
  deriv1 := fun x hx => (h.deriv1 x hx).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun t ht => e0 t ht.le)
  deriv2 := fun x hx => by rw [e2 x hx.le]; exact h.deriv2 x hx
  cont0 := h.cont0.congr fun x hx => e0 x hx
  cont1 := h.cont1
  cont2 := h.cont2.congr fun x hx => e2 x hx
  neumann := h.neumann
  growth := by
    obtain ⟨C, k, hC⟩ := h.growth
    exact ⟨C, k, fun x hx => by rw [e0 x hx.le, e2 x hx.le]; exact hC x hx⟩

lemma phiU_of_nonneg (S : FiveModeData ν β a ω D) (i : ModeIdx) {x : ℝ} (hx : 0 ≤ x) :
    S.phiU i x = (ouRep D.ha (S.phi i : H2Space a).1 x).re := by
  unfold FiveModeData.phiU; rw [abs_of_nonneg hx]

lemma phiV_of_nonneg (S : FiveModeData ν β a ω D) (i : ModeIdx) {x : ℝ} (hx : 0 ≤ x) :
    S.phiV i x = (ouRep D.ha (S.phi i : H2Space a).2 x).re := by
  unfold FiveModeData.phiV; rw [abs_of_nonneg hx]

/-- The representatives of the columns are the real functions `φ_{i,u}`, `φ_{i,v}`. -/
lemma ouRep_phi (S : FiveModeData ν β a ω D) (i : ModeIdx) {x : ℝ} (hx : 0 ≤ x) :
    ouRep D.ha (S.phi i : H2Space a).1 x = (S.phiU i x : ℂ) ∧
      ouRep D.ha (S.phi i : H2Space a).2 x = (S.phiV i x : ℂ) := by
  obtain ⟨h1, h2⟩ := S.hphi_real i x hx
  rw [phiU_of_nonneg S i hx, phiV_of_nonneg S i hx]
  exact ⟨Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact h1),
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact h2)⟩

/-- The columns of a five-mode package are classical once their values are bounded by a polynomial. -/
theorem column_classical (S : FiveModeData ν β a ω D) (hν2 : ν < 1) (hEc : Continuous D.prof.E)
    (hFc : Continuous D.prof.F) {hb : 0 < a / ν} {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn)
    (i : ModeIdx) {A : ℝ} {k : ℕ}
    (hA : ∀ x, 0 ≤ x → ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤ A * (1 + x) ^ k ∧
      ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ≤ A * (1 + x) ^ k) :
    ClassicalNeumann (S.phiU i) (phiU1 S i) (phiU2 S i) ∧
      ClassicalNeumann (S.phiV i) (phiV1 S i) (phiV2 S i) := by
  obtain ⟨h1, h2⟩ := eigen_classical D hν2 hEc hFc Hn (S.phi i) (S.hphi_eig i) hA rfl rfl rfl rfl
  constructor
  · refine classicalNeumann_congr h1 (fun x hx => phiU_of_nonneg S i hx) fun x hx => ?_
    unfold phiU2; rw [phiU_of_nonneg S i hx, phiV_of_nonneg S i hx]; rfl
  · refine classicalNeumann_congr h2 (fun x hx => phiV_of_nonneg S i hx) fun x hx => ?_
    unfold phiV2; rw [phiU_of_nonneg S i hx, phiV_of_nonneg S i hx]; rfl

/-- The columns as elements of `X²`. -/
lemma phi_eq_toX2 (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    (S.phi i : H2Space a) = toX2 a (S.phiU i) (S.phiV i) := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have e1 := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩)).2.1
  have e2 := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩)).2.1
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x := ae_pos_ouMeasure a
  have key : ∀ (w : Lp ℂ 2 (ouMeasure a)) (g : ℝ → ℝ),
      (w : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (g x : ℂ)) → w = R10.toLpOU a (fun x => (g x : ℂ)) := by
    intro w g h
    have hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := (memLp_congr_ae h).mp (Lp.memLp w)
    rw [R10.toLpOU_eq_of_memLp hm]
    exact Lp.ext (h.trans hm.coeFn_toLp.symm)
  refine Prod.ext (key _ _ ?_) (key _ _ ?_)
  · filter_upwards [e1, hpos] with x h1 h2
    exact h1.trans (ouRep_phi S i h2.le).1
  · filter_upwards [e2, hpos] with x h1 h2
    exact h1.trans (ouRep_phi S i h2.le).2

end Columns

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The five columns of a named profile family are classical**: for all large `β` and every mode `i` the
components of `φ_i` are `C²` on `[0, ∞)`, satisfy the Neumann condition, grow at most polynomially together
with their first two derivatives, and solve the eigenvalue equation pointwise. -/
theorem IsNamed.columns_classical (h : IsNamed PF lam) :
    ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β → ∀ i : ModeIdx,
      ClassicalNeumann ((PF.five β hβ).phiU i) (phiU1 (PF.five β hβ) i) (phiU2 (PF.five β hβ) i) ∧
        ClassicalNeumann ((PF.five β hβ).phiV i) (phiV1 (PF.five β hβ) i)
          (phiV2 (PF.five β hβ) i) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨K₀, hK₀, hcore⟩ := central_core_family hν1 hν2 h.named.central hω.1.continuous hω.2.1 hω.2.2
    (le_refl (0 : ℝ))
  obtain ⟨KZ, Cr, C, n, -, -, hC, β₁, h1⟩ := hcore K₀ le_rfl
  obtain ⟨β₂, h2⟩ := h.named.five
  obtain ⟨β₃, h3⟩ := fuelHyp_family
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β hβ hb i => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h1 β b1
  have hS := (h2 β b2).2 (PF.coupled β hβ)
  obtain ⟨hEc, hFc, hbν, Fn, Hn⟩ := h3 β b3 ν hνI (PF.coupled β hβ)
  have F0 := h4 β b4 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hpoly : ∃ (A : ℝ) (k : ℕ), ∀ x, 0 ≤ x →
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
        A * (1 + x) ^ k ∧
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
        A * (1 + x) ^ k := by
    have he := h.eig_eq β hβ i
    have hφ := (PF.five β hβ).hphi_eig i
    have hcen : (i = .weak ∨ i = .amp) → ∃ (A : ℝ) (k : ℕ), ∀ x, 0 ≤ x →
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
          A * (1 + x) ^ k ∧
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
          A * (1 + x) ^ k := by
      intro hi
      have hT0 : 0 ≤ C * refA ν β ^ n := by positivity
      have B := (hcol (PF.coupled β hβ) _ ((PF.five β hβ).phi i) hφ (by
        have hn := (h.centralPair β hβ)
        rcases hi with hi | hi
        · subst hi; exact Or.inl ⟨he, hn.normS⟩
        · subst hi; exact Or.inr ⟨he, hn.normA⟩) _ rfl).2.2.2
      refine ⟨C * refA ν β ^ n, 1, fun x hx => ?_⟩
      obtain ⟨g1, g2⟩ := B.val x hx
      have g3 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 1 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have g4 := mul_le_mul_of_nonneg_left g3 hT0
      exact ⟨g1.trans g4, g2.trans g4⟩
    have hout : 1000 ≤ (PF.five β hβ).eig i → ∃ (A : ℝ) (k : ℕ), ∀ x, 0 ≤ x →
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
          A * (1 + x) ^ k ∧
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
          A * (1 + x) ^ k := by
      intro hl
      have R := eigen_cplxCol hν1 hν2 hν0 F (PF.coupled β hβ) hEc hFc Hn ((PF.five β hβ).phi i) hφ hl
      obtain ⟨A₁, hA₁⟩ := R.re.bdd
      obtain ⟨A₂, hA₂⟩ := R.im.bdd
      refine ⟨A₁ + A₂, 0, fun x hx => ?_⟩
      have q1 := hA₁ x hx
      have q2 := hA₂ x hx
      rw [evenExt_of_nonneg hx, evenExt_of_nonneg hx] at q1 q2
      rw [pow_zero, mul_one]
      exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add q1.1 q2.1),
        (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add q1.2 q2.2)⟩
    have f1 := hS.frame1_gt
    have f2 := hS.frame12
    have f3 := hS.frame2_fast
    cases i
    · exact hcen (Or.inl rfl)
    · exact hcen (Or.inr rfl)
    · exact hout (by rw [he]; linarith)
    · exact hout (by rw [he]; linarith)
    · exact hout (by rw [he]; linarith)
  obtain ⟨A, k, hA⟩ := hpoly
  exact column_classical (PF.five β hβ) hν2 hEc hFc Hn i hA

end Family

/-! ### Reading a field of one profile in the Gaussian space of another -/

/-- A field `U ∈ X²_{a₀}` read in `X²_a` through its continuous representatives. -/
noncomputable def readIn {a₀ : ℝ} (ha₀ : 0 < a₀) (a : ℝ) (U : H2Space a₀) : H2Space a :=
  (R10.toLpOU a (ouRep ha₀ U.1), R10.toLpOU a (ouRep ha₀ U.2))

/-- Functions that agree on `(0, ∞)` have the same class. -/
lemma toLpOU_eq_of_pos {a : ℝ} {f g : ℝ → ℂ} (h : ∀ x, 0 < x → f x = g x) :
    R10.toLpOU a f = R10.toLpOU a g :=
  FimiRed.toLpOU_congr ((ae_pos_ouMeasure a).mono fun x hx => h x hx)

/-- `[f − cg] = [f] − c[g]`. -/
lemma toLpOU_sub_smul {a : ℝ} {f g : ℝ → ℂ} (c : ℂ) (hf : MemLp f 2 (ouMeasure a))
    (hg : MemLp g 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => f x - c * g x) = R10.toLpOU a f - c • R10.toLpOU a g := by
  have h1 : MemLp (fun x => c * g x) 2 (ouMeasure a) := hg.const_smul c
  have h : MemLp (fun x => f x - c * g x) 2 (ouMeasure a) := hf.sub h1
  rw [R10.toLpOU_eq_of_memLp h, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  have e1 : h.toLp (fun x => f x - c * g x) = hf.toLp f - h1.toLp (fun x => c * g x) :=
    MemLp.toLp_sub hf h1
  have e2 : h1.toLp (fun x => c * g x) = c • hg.toLp g := MemLp.toLp_const_smul c hg
  rw [e1, e2]

/-- `[cg] = c[g]`. -/
lemma toLpOU_smul' {a : ℝ} {g : ℝ → ℂ} (c : ℂ) (hg : MemLp g 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => c * g x) = c • R10.toLpOU a g := by
  have h1 : MemLp (fun x => c * g x) 2 (ouMeasure a) := hg.const_smul c
  rw [R10.toLpOU_eq_of_memLp h1, R10.toLpOU_eq_of_memLp hg]
  exact MemLp.toLp_const_smul c hg

/-- Reading in another Gaussian space is linear on the domain. -/
lemma readIn_sub_smul {a₀ : ℝ} (ha₀ : 0 < a₀) (b : ℝ) {U V : H2Space a₀}
    (hU : U ∈ (ouDomain ha₀).prod (ouDomain ha₀)) (hV : V ∈ (ouDomain ha₀).prod (ouDomain ha₀)) (c : ℂ)
    (u1 : MemLp (ouRep ha₀ U.1) 2 (ouMeasure b)) (u2 : MemLp (ouRep ha₀ U.2) 2 (ouMeasure b))
    (v1 : MemLp (ouRep ha₀ V.1) 2 (ouMeasure b)) (v2 : MemLp (ouRep ha₀ V.2) 2 (ouMeasure b)) :
    readIn ha₀ b (U - c • V) = readIn ha₀ b U - c • readIn ha₀ b V ∧
      readIn ha₀ b (c • V) = c • readIn ha₀ b V ∧
      MemLp (ouRep ha₀ (U - c • V).1) 2 (ouMeasure b) ∧
      MemLp (ouRep ha₀ (U - c • V).2) 2 (ouMeasure b) := by
  have hcV := Submodule.smul_mem _ c hV
  have hUV := Submodule.sub_mem _ hU hcV
  have key : ∀ {x : ℝ}, 0 < x →
      (ouRep ha₀ (c • V).1 x = c * ouRep ha₀ V.1 x ∧ ouRep ha₀ (c • V).2 x = c * ouRep ha₀ V.2 x) ∧
      ouRep ha₀ (U - c • V).1 x = ouRep ha₀ U.1 x - c * ouRep ha₀ V.1 x ∧
      ouRep ha₀ (U - c • V).2 x = ouRep ha₀ U.2 x - c * ouRep ha₀ V.2 x := by
    intro x hx
    obtain ⟨k1, k2⟩ := ouRep_smul_dom ha₀ c ⟨V, hV⟩ hx.le
    refine ⟨⟨k1, k2⟩, ?_, ?_⟩
    · rw [← k1]
      exact ouRep_sub_of_mem' ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hU).1⟩)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hcV).1⟩)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hUV).1⟩) hx.le
    · rw [← k2]
      exact ouRep_sub_of_mem' ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hU).2⟩)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hcV).2⟩)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp hUV).2⟩) hx.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · exact (toLpOU_eq_of_pos fun x hx => (key hx).2.1).trans (toLpOU_sub_smul c u1 v1)
    · exact (toLpOU_eq_of_pos fun x hx => (key hx).2.2).trans (toLpOU_sub_smul c u2 v2)
  · refine Prod.ext ?_ ?_
    · exact (toLpOU_eq_of_pos fun x hx => (key hx).1.1).trans (toLpOU_smul' c v1)
    · exact (toLpOU_eq_of_pos fun x hx => (key hx).1.2).trans (toLpOU_smul' c v2)
  · refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr
      (u1.sub (v1.const_smul c))
    exact (key hx).2.1
  · refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr
      (u2.sub (v2.const_smul c))
    exact (key hx).2.2

/-- On the unstable modes the artificial operator acts like `𝓛`: `𝒜φ_j = λ_jφ_j`. -/
lemma artOp_phi {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    {j : ModeIdx} (hj : j ∈ unstableModes) :
    S.artOp (S.phi j) = (S.eig j : ℂ) • (S.phi j : H2Space a) :=
  art_eigen_out D.hres S.hcentralRad_pos.le S.hcentralCirc
    (D.hres_diff.continuousOn.mono S.hcentralCirc) a (S.hphi_eig j) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact S.hcentral_out j hj)

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The columns of a large profile lie in the operator domain of every other large profile**: for
`β₀, β` large the column `φ_i^{(β₀)}` and the scaling column `F_a^{(β₀)}`, read in the Gaussian space
`X²_a` of `β`, lie in the domain of `𝓛_β`. -/
theorem IsNamed.columns_transfer (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, ∀ β₀ (h₀ : βmin ≤ β₀), β₁ ≤ β₀ → ∀ b : ℝ, ∀ hb : 0 < b,
      (∀ i : ModeIdx,
        MemLp (fun x => ((PF.five β₀ h₀).phiU i x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((PF.five β₀ h₀).phiV i x : ℂ)) 2 (ouMeasure b) ∧
        readIn (PF.coupled β₀ h₀).ha b ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) =
          toX2 b ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i) ∧
        readIn (PF.coupled β₀ h₀).ha b ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) ∈
          (ouDomain hb).prod (ouDomain hb)) ∧
      MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure b) ∧
      readIn (PF.coupled β₀ h₀).ha b (refColAt ν β₀ (refA ν β₀)) = refColAt ν β₀ b ∧
      refColAt ν β₀ b ∈ (ouDomain hb).prod (ouDomain hb) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := h.columns_classical
  obtain ⟨β₂, h2⟩ := steady_profile_family canonColdFamily
  obtain ⟨β₃, h3⟩ := refColAt_facts PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2
  refine ⟨max β₁ (max β₂ β₃), fun β₀ h₀ hb₀ b hb => ?_⟩
  simp only [max_le_iff] at hb₀
  obtain ⟨b1, b2, b3⟩ := hb₀
  have hSt := h2 β₀ b2 ν hνI
  have hf' : ∀ x, 0 < x → profF' ν β₀ x =
      asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
    intro x hx; unfold profF'; simp only [hx.le, ↓reduceIte]
  have hw' : ∀ x, 0 < x → profW' ν β₀ x =
      asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have e1 : (refColAt ν β₀ b).1 = hSt.cnFaU.toH hb :=
    toLpOU_eq_toH hb hSt.cnFaU fun x hx => by rw [hf' x hx]
  have e2 : (refColAt ν β₀ b).2 = hSt.cnFaV.toH hb :=
    toLpOU_eq_toH hb hSt.cnFaV fun x hx => by rw [hw' x hx]
  have m1 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure b) := by
    refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr
      (memLp_complex (hSt.cnFaU.memLp0 hb))
    show (refFaU ν β₀ x : ℂ) = _
    unfold refFaU; rw [hf' x hx]
  have m2 : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure b) := by
    refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr
      (memLp_complex (hSt.cnFaV.memLp0 hb))
    show (refFaV ν β₀ x : ℂ) = _
    unfold refFaV; rw [hw' x hx]
  obtain ⟨-, hrep, -⟩ := h3 β₀ b3 ν hνI (PF.coupled β₀ h₀).ha
  refine ⟨fun i => ?_, m1, m2, ?_, Submodule.mem_prod.mpr
    ⟨by rw [e1]; exact hSt.cnFaU.mem_ouDomain hb, by rw [e2]; exact hSt.cnFaV.mem_ouDomain hb⟩⟩
  · obtain ⟨c1, c2⟩ := h1 β₀ h₀ b1 i
    have e3 : readIn (PF.coupled β₀ h₀).ha b ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) =
        toX2 b ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i) :=
      Prod.ext (toLpOU_eq_of_pos fun x hx => (ouRep_phi _ i hx.le).1)
        (toLpOU_eq_of_pos fun x hx => (ouRep_phi _ i hx.le).2)
    refine ⟨memLp_complex (c1.memLp0 hb), memLp_complex (c2.memLp0 hb), e3, ?_⟩
    rw [e3]
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · show R10.toLpOU b (fun x => ((PF.five β₀ h₀).phiU i x : ℂ)) ∈ _
      rw [toLpOU_eq_toH hb c1 fun x _ => rfl]; exact c1.mem_ouDomain hb
    · show R10.toLpOU b (fun x => ((PF.five β₀ h₀).phiV i x : ℂ)) ∈ _
      rw [toLpOU_eq_toH hb c2 fun x _ => rfl]; exact c2.mem_ouDomain hb
  · exact Prod.ext (toLpOU_eq_of_pos fun x hx => (hrep x hx.le).1)
      (toLpOU_eq_of_pos fun x hx => (hrep x hx.le).2)

set_option maxHeartbeats 2000000 in
/-- **Lemma `uc8:trick`, the column formula `(uc8:trickcolumn)`.** Let `β₀` (the earlier profile `s₀`) and
`β` (the output profile `s`) be large, `j ∈ {1, 2, f}`, `λ_* = λ_j(β₀)`, `k = k_j^{(β₀)}`, and read the
fields of `β₀` in the Gaussian space `X²_s` of `β`: `φ = φ_j^{(β₀)}`, `F₀ = F_a^{(β₀)}`, `F = F_a^{(β)}`.
Then `Φ_j^{(β₀)} = (φ_j − kF₀, k)` satisfies `B_{s₀}Φ_j = λ_*Φ_j`; the vector `r = (w, k)`,
`w = φ − kF₀`, lies in the domain of `B_s` and, with `ρ = w + kF`,
`(λ_* − B_s)r = −(B_s − B_{s₀})r`,
`(λ_* − 𝒜_s)ρ = −(𝒜_s − 𝒜_{s₀})φ − k(𝒜_s − λ_*)(F − F₀)`,
`j = λ_*k − P_sℓ_sw = −(P_sℓ_s − P_{s₀}ℓ_{s₀})(φ_j − kF₀)`, and
`e^{tB_s}P_s^−r = ∫_0^∞ e^{−λ_*σ}e^{(t+σ)B_s}P_s^−[((λ_* − 𝒜_s)ρ, 0) + (−Fj, j)]dσ` for `t ≥ 0`. -/
theorem IsNamed.uc8_trick_column (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, ∀ β₀ (h₀ : βmin ≤ β₀), β₁ ≤ β₀ → ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ j ∈ unstableModes, ∀ (lamStar : ℝ) (k : ℂ) (φ F₀ F w : H2Space (refA ν β)),
        lamStar = (PF.five β₀ h₀).eig j → k = ((PF.five β₀ h₀).kMode j : ℂ) →
        φ = readIn (PF.coupled β₀ h₀).ha (refA ν β)
          ((PF.five β₀ h₀).phi j : H2Space (refA ν β₀)) →
        F₀ = readIn (PF.coupled β₀ h₀).ha (refA ν β) (refColAt ν β₀ (refA ν β₀)) →
        F = refColAt ν β (refA ν β) → w = φ - k • F₀ →
        0 < lamStar ∧ F₀ = refColAt ν β₀ (refA ν β) ∧
        w = readIn (PF.coupled β₀ h₀).ha (refA ν β) ((PF.five β₀ h₀).PhiAug j).1 ∧
        (∃ hΦ : (PF.five β₀ h₀).PhiAug j ∈ augDom (PF.coupled β₀ h₀).ha,
          (PF.five β₀ h₀).augLinOp ⟨(PF.five β₀ h₀).PhiAug j, hΦ⟩ =
            (lamStar : ℂ) • (PF.five β₀ h₀).PhiAug j) ∧
        ∃ (hφ : φ ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha))
          (hdF : F - F₀ ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha))
          (hρ : w + k • F ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha))
          (hr : (w, k) ∈ augDom (PF.coupled β hβ).ha),
          -- `(λ_* − B_s)r = −(B_s − B_{s₀})r`
          (lamStar : ℂ) • ((w, k) : AugSpace (refA ν β)) - (PF.five β hβ).augLinOp ⟨(w, k), hr⟩ =
            -((PF.five β hβ).augLinOp ⟨(w, k), hr⟩ -
              (readIn (PF.coupled β₀ h₀).ha (refA ν β)
                ((lamStar : ℂ) • (PF.five β₀ h₀).PhiAug j).1,
                ((lamStar : ℂ) • (PF.five β₀ h₀).PhiAug j).2)) ∧
          -- `(uc8:trickcolumn)`
          (lamStar : ℂ) • (w + k • F) - (PF.five β hβ).artOp ⟨w + k • F, hρ⟩ =
            -((PF.five β hβ).artOp ⟨φ, hφ⟩ - readIn (PF.coupled β₀ h₀).ha (refA ν β)
                ((PF.five β₀ h₀).artOp ((PF.five β₀ h₀).phi j))) -
              k • ((PF.five β hβ).artOp ⟨F - F₀, hdF⟩ - (lamStar : ℂ) • (F - F₀)) ∧
          (lamStar : ℂ) * k - (Dyn.refP ν β : ℂ) * (PF.five β hβ).ellCLM w =
            -((Dyn.refP ν β : ℂ) * (PF.five β hβ).ellCLM w -
              (Dyn.refP ν β₀ : ℂ) * (PF.five β₀ h₀).ellCLM (((PF.five β₀ h₀).phi j :
                H2Space (refA ν β₀)) - k • refColAt ν β₀ (refA ν β₀))) ∧
          -- `(uc8:trickformula)`
          ∀ t : ℝ, 0 ≤ t → ∀ jj : ℂ,
            jj = (lamStar : ℂ) * k - (Dyn.refP ν β : ℂ) * (PF.five β hβ).ellCLM w →
            (PF.five β hβ).augSemigroup t ((PF.five β hβ).projStable (w, k)) =
              ∫ σ in Ioi (0 : ℝ), Real.exp (-(lamStar * σ)) •
                (PF.five β hβ).augSemigroup (t + σ) ((PF.five β hβ).projStable
                  ((lamStar : ℂ) • (w + k • F) - (PF.five β hβ).artOp ⟨w + k • F, hρ⟩ -
                    jj • F, jj)) := by
  obtain ⟨β₁, h1⟩ := h.columns_transfer
  obtain ⟨β₂, h2⟩ := h.frozen
  obtain ⟨β₃, h3⟩ := h.unstable_riesz
  obtain ⟨β₄, hR⟩ := refColAt_facts PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β₀ h₀ hb₀ β hβ hb j hj lamStar k φ F₀ F w hl hk hφe hF₀
    hF hw => ?_⟩
  simp only [max_le_iff] at hb₀ hb
  obtain ⟨⟨a1, a2⟩, -, a5⟩ := hb₀
  obtain ⟨-, b3, -⟩ := hb
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have haa : 0 < refA ν β := (PF.coupled β hβ).ha
  -- the earlier profile
  obtain ⟨-, haP, hℓ, -⟩ := h2 β₀ h₀ a2
  obtain ⟨⟨hΦ, eΦ⟩, -⟩ := (five_spectral (PF.five β₀ h₀) haP hℓ).2.2.2 j hj
  have hlam0 : 0 < lamStar := by rw [hl]; exact (PF.five β₀ h₀).heig_pos j hj
  obtain ⟨hcol, m3, m4, eF, dF⟩ := h1 β₀ h₀ a1 (refA ν β) haa
  obtain ⟨m1, m2, -, dφ⟩ := hcol j
  obtain ⟨-, hrep, -⟩ := hR β₀ a5 ν hνI (PF.coupled β₀ h₀).ha
  have hpos : ∀ᵐ x ∂(ouMeasure (refA ν β)), 0 < x := ae_pos_ouMeasure _
  have u1 : MemLp (ouRep (PF.coupled β₀ h₀).ha ((PF.five β₀ h₀).phi j : H2Space (refA ν β₀)).1) 2
      (ouMeasure (refA ν β)) := (memLp_congr_ae (hpos.mono fun x hx =>
        (ouRep_phi (PF.five β₀ h₀) j hx.le).1)).mpr m1
  have u2 : MemLp (ouRep (PF.coupled β₀ h₀).ha ((PF.five β₀ h₀).phi j : H2Space (refA ν β₀)).2) 2
      (ouMeasure (refA ν β)) := (memLp_congr_ae (hpos.mono fun x hx =>
        (ouRep_phi (PF.five β₀ h₀) j hx.le).2)).mpr m2
  have v1 : MemLp (ouRep (PF.coupled β₀ h₀).ha (refColAt ν β₀ (refA ν β₀)).1) 2
      (ouMeasure (refA ν β)) := (memLp_congr_ae (hpos.mono fun x hx => (hrep x hx.le).1)).mpr m3
  have v2 : MemLp (ouRep (PF.coupled β₀ h₀).ha (refColAt ν β₀ (refA ν β₀)).2) 2
      (ouMeasure (refA ν β)) := (memLp_congr_ae (hpos.mono fun x hx => (hrep x hx.le).2)).mpr m4
  have dF₀ := (PF.five β₀ h₀).hFa_dom
  have dφ₀ := ((PF.five β₀ h₀).phi j).2
  have eF₀ : F₀ = refColAt ν β₀ (refA ν β) := hF₀.trans eF
  -- the vector `r`
  have ew : w = readIn (PF.coupled β₀ h₀).ha (refA ν β) ((PF.five β₀ h₀).PhiAug j).1 := by
    rw [hw, hφe, hF₀, hk]
    exact (readIn_sub_smul (PF.coupled β₀ h₀).ha (refA ν β) dφ₀ dF₀ _ u1 u2 v1 v2).1.symm
  have hφ : φ ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hφe]; exact dφ
  have hF₀d : F₀ ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [eF₀]; exact dF
  have hFd : F ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hF]; exact (PF.five β hβ).hFa_dom
  have hdF : F - F₀ ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) :=
    Submodule.sub_mem _ hFd hF₀d
  have hwd : w ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := by
    rw [hw]; exact Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ hF₀d)
  have hρ : w + k • F ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) :=
    Submodule.add_mem _ hwd (Submodule.smul_mem _ _ hFd)
  have hr : (w, k) ∈ augDom (PF.coupled β hβ).ha :=
    Submodule.mem_prod.mpr ⟨hwd, Submodule.mem_top⟩
  -- `P_{s₀}ℓ_{s₀}(φ_j − kF₀) = λ_*k`
  have e2 : (Dyn.refP ν β₀ : ℂ) * (PF.five β₀ h₀).ellCLM (((PF.five β₀ h₀).phi j :
      H2Space (refA ν β₀)) - k • refColAt ν β₀ (refA ν β₀)) = (lamStar : ℂ) * k := by
    have h5 := eΦ
    rw [augLinOp_apply (PF.five β₀ h₀) ⟨(PF.five β₀ h₀).PhiAug j, hΦ⟩ _ _ rfl rfl
      (Submodule.add_mem _ (Submodule.mem_prod.mp hΦ).1 (Submodule.smul_mem _ _ dF₀))] at h5
    have h6 := congrArg Prod.snd h5
    rw [hk, hl]
    exact h6
  refine ⟨hlam0, eF₀, ew, ⟨hΦ, by rw [hl]; exact eΦ⟩, hφ, hdF, hρ, hr, ?_, ?_, ?_, ?_⟩
  · -- `(λ_* − B_s)r = −(B_s − B_{s₀})r`
    have e3 : (readIn (PF.coupled β₀ h₀).ha (refA ν β)
        ((lamStar : ℂ) • (PF.five β₀ h₀).PhiAug j).1, ((lamStar : ℂ) • (PF.five β₀ h₀).PhiAug j).2) =
        (lamStar : ℂ) • ((w, k) : AugSpace (refA ν β)) := by
      refine Prod.ext ?_ ?_
      · show readIn (PF.coupled β₀ h₀).ha (refA ν β) ((lamStar : ℂ) • ((PF.five β₀ h₀).PhiAug j).1) =
          (lamStar : ℂ) • w
        have dΦ := (Submodule.mem_prod.mp hΦ).1
        obtain ⟨-, -, w1, w2⟩ := readIn_sub_smul (PF.coupled β₀ h₀).ha (refA ν β) dφ₀ dF₀
          ((PF.five β₀ h₀).kMode j : ℂ) u1 u2 v1 v2
        rw [ew]
        exact (readIn_sub_smul (PF.coupled β₀ h₀).ha (refA ν β) dφ₀ dΦ (lamStar : ℂ) u1 u2 w1 w2).2.1
      · show (lamStar : ℂ) • ((PF.five β₀ h₀).PhiAug j).2 = (lamStar : ℂ) • k
        rw [hk]; rfl
    rw [e3, neg_sub]
  · -- `(uc8:trickcolumn)`, the field
    have e4 : readIn (PF.coupled β₀ h₀).ha (refA ν β)
        ((PF.five β₀ h₀).artOp ((PF.five β₀ h₀).phi j)) = (lamStar : ℂ) • φ := by
      rw [artOp_phi (PF.five β₀ h₀) hj, ← hl, hφe]
      exact (readIn_sub_smul (PF.coupled β₀ h₀).ha (refA ν β) dF₀ dφ₀ (lamStar : ℂ) v1 v2 u1 u2).2.1
    have e5 : (⟨w + k • F, hρ⟩ : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
        ⟨φ, hφ⟩ + k • ⟨F - F₀, hdF⟩ := by
      refine Subtype.ext ?_
      show w + k • F = φ + k • (F - F₀)
      rw [hw, smul_sub]; abel
    have e6 : w + k • F = φ + k • (F - F₀) := congrArg Subtype.val e5
    rw [e4, e5, map_add, map_smul, e6, smul_add, smul_comm (lamStar : ℂ) k, smul_sub k]
    have h4 : ∀ x y z t : H2Space (refA ν β), x + y - (z + t) = -(z - x) - (t - y) :=
      fun x y z t => by abel
    exact h4 _ _ _ _
  · rw [e2, neg_sub]
  · intro t ht jj hjj
    obtain ⟨hf0, hS, hP, hU⟩ := h3 β hβ b3
    subst hF
    exact trick_five (PF.five β hβ) hf0 hS hP hU ⟨(w, k), hr⟩ lamStar t hlam0 ht w k rfl rfl hρ jj hjj

end Family

end ThermoBlowup.Modes
