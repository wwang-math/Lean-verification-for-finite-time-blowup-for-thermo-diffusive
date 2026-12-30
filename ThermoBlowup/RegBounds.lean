/-
Copyright (c) 2026. All rights reserved.

# Uniform linear bounds for the columns of the named family

* `flux_poly_bound_unif`, `eigen_deriv_unif`: the derivative bounds of eigenvectors of `𝓛_β` with constants
  that are explicit in the eigenvalue, the reaction bounds and the values;
* **`IsNamed.mode_bounds`**: for all large `β` and every mode, `|φ_i| + |φ_i'| ≤ Ca^nP³(1 + x)` on `[0, ∞)`.
-/
import ThermoBlowup.RegProjections

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- A flux integral against a polynomially bounded function, with one constant for all weights
`e^{−bx²/2}`, `b ≥ 1`. -/
lemma flux_poly_bound_unif (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b : ℝ, 1 ≤ b →
    ∀ (C : ℝ) (G : ℝ → ℂ), 0 ≤ C → (∀ t, 0 < t → ‖G t‖ ≤ C * (1 + t) ^ k) → ∀ x, 0 ≤ x →
      ‖∫ t in Ioi x, (ouW b t : ℂ) * G t‖ ≤ ouW b x * (C * M * (1 + x) ^ k) := by
  have hint : ∀ b : ℝ, 0 < b → IntegrableOn (fun s => ouW b s * (1 + s) ^ k) (Ioi 0) := by
    intro b hb
    have := isFiniteMeasure_ouMeasure hb
    have hm : MemLp (fun s : ℝ => (1 + s) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := 1) (k := k) fun s hs => by
        rw [one_mul, abs_of_nonneg (by positivity)]
    exact integrableOn_ouW_mul hb (hm.integrable one_le_two)
  refine ⟨∫ s in Ioi 0, ouW 1 s * (1 + s) ^ k,
    setIntegral_nonneg measurableSet_Ioi fun s hs => by
      have h0 : (0 : ℝ) < s := hs
      have := ouW_pos 1 s
      positivity, fun b hb1 C G hC hG x hx => ?_⟩
  have hb : 0 < b := by linarith
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∫ t in Ioi x, ‖(ouW b t : ℂ) * G t‖ ≤ ∫ t in Ioi x, C * (ouW b t * (1 + t) ^ k) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      (((hint b hb).mono_set (Ioi_subset_Ioi hx)).const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt hx ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos b t)]
    calc ouW b t * ‖G t‖ ≤ ouW b t * (C * (1 + t) ^ k) :=
          mul_le_mul_of_nonneg_left (hG t ht0) (ouW_pos b t).le
      _ = C * (ouW b t * (1 + t) ^ k) := by ring
  refine h1.trans ?_
  rw [integral_const_mul]
  have h2 : ∫ s in Ioi 0, ouW b s * (1 + s) ^ k ≤ ∫ s in Ioi 0, ouW 1 s * (1 + s) ^ k := by
    refine setIntegral_mono_on (hint b hb) (hint 1 one_pos) measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold ouW
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hb1 (sq_nonneg s)])
  have h3 := (gauss_poly_tail hb k hx).trans
    (mul_le_mul_of_nonneg_left h2 (by have := ouW_pos b x; positivity))
  exact (mul_le_mul_of_nonneg_left h3 hC).trans (le_of_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- **The derivatives of an eigenvector, with explicit constants**: if the representatives of an
eigenvector of `𝓛_β` (real eigenvalue `λ`) are bounded by `A(1 + x)^k`, `E ≤ K_E`, `Ef ≤ K_F`, then its
derivatives are bounded by `8(|λ| + |μ| + K_E + K_F)AM(1 + x)^k`. -/
theorem eigen_deriv_unif {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hflux : ∀ b : ℝ, 1 ≤ b → ∀ (C : ℝ) (G : ℝ → ℂ), 0 ≤ C →
      (∀ t, 0 < t → ‖G t‖ ≤ C * (1 + t) ^ k) → ∀ x, 0 ≤ x →
        ‖∫ t in Ioi x, (ouW b t : ℂ) * G t‖ ≤ ouW b x * (C * M * (1 + x) ^ k))
    {ν β a : ℝ} (D : ProfileCoupledData ν β a) (hν2 : ν < 1) (ha1 : 1 ≤ a)
    {hb : 0 < a / ν} {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn)
    (φ : (ouDomain D.ha).prod (ouDomain D.ha)) {lam : ℝ}
    (hφ : D.linOp φ = (lam : ℂ) • (φ : H2Space a)) {A : ℝ}
    (hA : ∀ x, 0 ≤ x → ‖ouRep D.ha (φ : H2Space a).1 x‖ ≤ A * (1 + x) ^ k ∧
      ‖ouRep D.ha (φ : H2Space a).2 x‖ ≤ A * (1 + x) ^ k)
    {KE KF : ℝ} (hKE : 0 ≤ KE) (hKF : 0 ≤ KF) (hEb : ∀ t, 0 < t → D.prof.E t ≤ KE)
    (hFb : ∀ t, 0 < t → D.prof.F t ≤ KF) :
    ∀ x, 0 ≤ x →
      ‖ouRepD D.ha (φ : H2Space a).1 x‖ ≤
        8 * (|lam| + |D.prof.μ| + KE + KF) * A * M * (1 + x) ^ k ∧
      ‖ouRepD D.ha (φ : H2Space a).2 x‖ ≤
        8 * (|lam| + |D.prof.μ| + KE + KF) * A * M * (1 + x) ^ k := by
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
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (|lam| + |D.prof.μ| + KE) * A + KF * A := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = |lam| * A + (ν⁻¹ * KE * A + ν⁻¹ * KF * A) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have bGU : ∀ t, 0 < t → ‖((lam - D.prof.μ + D.prof.E t : ℝ) : ℂ) *
      ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t + (D.prof.F t : ℂ) *
      ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t‖ ≤ C₁ * (1 + t) ^ k := by
    intro t ht
    obtain ⟨h3, h4⟩ := hA t ht.le
    have e : C₁ * (1 + t) ^ k = (|lam| + |D.prof.μ| + KE) * (A * (1 + t) ^ k) +
        KF * (A * (1 + t) ^ k) := by rw [hC₁]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_of_nonneg (D.prof.hE0 t)]; exact hEb t ht
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.prof.hF0 t)]
      exact mul_le_mul (hFb t ht) h4 (norm_nonneg _) hKF
  have bGV : ∀ t, 0 < t → ‖(lam : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t -
      (((ν⁻¹ * D.prof.E t : ℝ) : ℂ) * ouRep ha (U1 : Lp ℂ 2 (ouMeasure a)) t +
        ((ν⁻¹ * D.prof.F t : ℝ) : ℂ) * ouRep ha (U2 : Lp ℂ 2 (ouMeasure a)) t)‖ ≤
      C₂ * (1 + t) ^ k := by
    intro t ht
    obtain ⟨h3, h4⟩ := hA t ht.le
    have e : C₂ * (1 + t) ^ k = |lam| * (A * (1 + t) ^ k) + (ν⁻¹ * KE * (A * (1 + t) ^ k) +
        ν⁻¹ * KF * (A * (1 + t) ^ k)) := by rw [hC₂]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (D.prof.hE0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hEb t ht) hLi.le) h3 (norm_nonneg _)
        (mul_nonneg hLi.le hKE)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hLi.le (D.prof.hF0 t))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFb t ht) hLi.le) h4 (norm_nonneg _)
        (mul_nonneg hLi.le hKF)
  have hb1 : 1 ≤ a / ν := by
    rw [le_div_iff₀ hν0]; linarith
  have k1 := hflux (a / ν) hb1
  have k2 := hflux a ha1
  have hν' : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hS : 0 ≤ |lam| + |D.prof.μ| + KE + KF := by positivity
  have hconst : ν⁻¹ * (C₁ * M) + C₂ * M ≤ 8 * (|lam| + |D.prof.μ| + KE + KF) * A * M := by
    have q1 : C₁ ≤ (|lam| + |D.prof.μ| + KE + KF) * A := by rw [hC₁]; exact le_of_eq (by ring)
    have q2 : C₂ ≤ 5 * ((|lam| + |D.prof.μ| + KE + KF) * A) := by
      have q3 : ν⁻¹ * KE * A ≤ 2 * KE * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν' hKE) hA0
      have q4 : ν⁻¹ * KF * A ≤ 2 * KF * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν' hKF) hA0
      have q5 : 0 ≤ |lam| * A := by positivity
      have q6 : 0 ≤ |D.prof.μ| * A := by positivity
      have q7 : 0 ≤ KE * A := by positivity
      have q8 : 0 ≤ KF * A := by positivity
      rw [hC₂]
      have e : 5 * ((|lam| + |D.prof.μ| + KE + KF) * A) = 5 * (|lam| * A) + 5 * (|D.prof.μ| * A) +
          5 * (KE * A) + 5 * (KF * A) := by ring
      have e1 : 2 * KE * A = 2 * (KE * A) := by ring
      have e2 : 2 * KF * A = 2 * (KF * A) := by ring
      rw [e]; rw [e1] at q3; rw [e2] at q4
      linarith
    have q9 : ν⁻¹ * (C₁ * M) ≤ 2 * ((|lam| + |D.prof.μ| + KE + KF) * A * M) := by
      have : C₁ * M ≤ (|lam| + |D.prof.μ| + KE + KF) * A * M := mul_le_mul_of_nonneg_right q1 hM
      exact mul_le_mul hν' this (mul_nonneg hC₁0 hM) two_pos.le
    have q10 : C₂ * M ≤ 5 * ((|lam| + |D.prof.μ| + KE + KF) * A) * M :=
      mul_le_mul_of_nonneg_right q2 hM
    have q11 : 0 ≤ (|lam| + |D.prof.μ| + KE + KF) * A * M := by positivity
    have e1 : 5 * ((|lam| + |D.prof.μ| + KE + KF) * A) * M =
        5 * ((|lam| + |D.prof.μ| + KE + KF) * A * M) := by ring
    have e2 : 8 * (|lam| + |D.prof.μ| + KE + KF) * A * M =
        8 * ((|lam| + |D.prof.μ| + KE + KF) * A * M) := by ring
    rw [e1] at q10; rw [e2]
    linarith
  intro x hx
  have hup : ∀ {t : ℝ}, t ≤ (ν⁻¹ * (C₁ * M) + C₂ * M) * (1 + x) ^ k →
      t ≤ 8 * (|lam| + |D.prof.μ| + KE + KF) * A * M * (1 + x) ^ k := fun h =>
    h.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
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
        ouW (a / ν) x * (C₁ * M * (1 + x) ^ k) := by
      refine le_trans (le_of_eq (by ring)) f2
    have f5 := le_of_mul_le_mul_left f4 hw
    have f6 := mul_le_mul_of_nonneg_left f5 hLi.le
    rw [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at f6
    refine hup (f6.trans ?_)
    have : 0 ≤ C₂ * M * (1 + x) ^ k := by positivity
    linarith
  · have f1 := ouRep_backward_flux ha U2 hx
    rw [integral_congr_ae ((aeIoi hx ae2).mono fun t ht => by rw [ht])] at f1
    have f2 := k2 C₂ _ hC₂0 bGV x hx
    have f3 := congrArg norm f1
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos _ _)] at f3
    rw [← f3] at f2
    have f5 := le_of_mul_le_mul_left f2 (ouW_pos a x)
    refine hup (f5.trans ?_)
    have : 0 ≤ ν⁻¹ * (C₁ * M) * (1 + x) ^ k := by positivity
    linarith


/-- `ℓφ_j = 1` for the frame columns. -/
lemma pin_frame {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    {j : ModeIdx} (hj : j = .frame1 ∨ j = .frame2) :
    R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a) = 1 := by
  rw [pinX_real D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a)
    fun x hx => (S.hphi_real j x hx).2]
  have h : (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a)).re = 1 := by
    rcases hj with hj | hj
    · subst hj; exact S.2.2.2.hnorm_frame1
    · subst hj; exact S.2.2.2.hnorm_frame2
  rw [h, Complex.ofReal_one]

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Uniform linear bounds for the columns**: for all large `β` and every mode `i`,
`|φ_{i,u}| + |φ_{i,v}| ≤ Ca^nP(1 + x)` and `|φ_{i,u}'| + |φ_{i,v}'| ≤ Ca^nP³(1 + x)` on `[0, ∞)`
(`P = P_b`). -/
theorem _root_.ThermoBlowup.Modes.IsNamed.mode_bounds (h : IsNamed PF lam) :
    ∃ (C : ℝ) (n : ℕ) (β₁ : ℝ), 1 ≤ C ∧ ∀ β (hβ : βmin ≤ β), β₁ ≤ β → ∀ i x, 0 ≤ x →
      |(PF.five β hβ).phiU i x| + |(PF.five β hβ).phiV i x| ≤
        C * refA ν β ^ n * Dyn.refP ν β * (1 + x) ∧
      |phiU1 (PF.five β hβ) i x| + |phiV1 (PF.five β hβ) i x| ≤
        C * refA ν β ^ n * Dyn.refP ν β ^ 3 * (1 + x) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨K₀, -, hcore⟩ := central_core_family hν1 hν2 h.named.central hω.1.continuous hω.2.1 hω.2.2
    (le_refl (0 : ℝ))
  obtain ⟨KZc, Crc, Cc, nc, -, -, hCc, β₁, h1⟩ := hcore K₀ le_rfl
  obtain ⟨KZ, Cr, Nf, h₁, -, -, hNf, -, β₂, h2⟩ := frame_core_family hω.1.continuous hω.2.1 hω.2.2
    (le_refl (0 : ℝ)) (le_refl (190 * 0 + 2500 : ℝ))
  obtain ⟨Ω₁, hfast⟩ := h.named.fast
  obtain ⟨hcL0, β₃, h3⟩ := hfast.bounds hνI
  obtain ⟨Cf, hCf, h4⟩ := fastcol_bounds_family hcL0 (min_le_right _ _) (le_max_right (2 * Ω₁) 100)
  obtain ⟨Kf, -, h4'⟩ := h4 0 le_rfl
  obtain ⟨β₄, h5⟩ := h4' Kf le_rfl
  obtain ⟨Ml, β₅, hMl, h6⟩ := eig_bounds h.named ⟨hν1, hν2⟩
  obtain ⟨β₆, h7⟩ := h.named.five
  obtain ⟨β₇, h8⟩ := fuelHyp_family
  obtain ⟨β₈, h9⟩ := h.columns_classical
  -- `9a/10 ≤ λ_j ≤ 3a` for the frame modes
  have hfr := h.named.frame.asymp
  have hfr1 : Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) := by
    have := hfr 1 (by simp)
    rw [Nat.cast_one] at this
    refine this.congr fun β => ?_
    show frameLam lam 1 β / _ = _
    rw [frameLam, ite_eq_left rfl]
  have hfr2 : Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) := by
    have := hfr 2 (by simp)
    push_cast at this
    refine this.congr fun β => ?_
    show frameLam lam 2 β / _ = _
    rw [frameLam, ite_eq_right (by norm_num)]
  obtain ⟨β₉, h10⟩ := eventually_atTop.mp
    ((((hfr1.eventually (lt_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num))).and
      (hfr1.eventually (gt_mem_nhds (show (1 : ℝ) < 3 by norm_num)))).and
      ((hfr2.eventually (lt_mem_nhds (show (9 / 10 : ℝ) < 2 by norm_num))).and
        (hfr2.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num))))))
  obtain ⟨M, hM, hflux⟩ := flux_poly_bound_unif 1
  -- the constants
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = Cc + (11 + Nf) + Cf := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨2 * C₀ * (1 + 8 * (Ml + 105) * M), nc + 9,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ (max β₈ β₉))), ?_, ?_⟩
  · have : 0 ≤ 8 * (Ml + 105) * M := by positivity
    have := mul_le_mul hC₀1 (by linarith : (1 : ℝ) ≤ 1 + 8 * (Ml + 105) * M) zero_le_one (by linarith)
    linarith
  intro β hβ hb i
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8, b9⟩ := hb
  obtain ⟨xc, s, xh, Z, F, hcen⟩ := h1 β b1
  obtain ⟨xc', s', xh', Z', F', hfrm⟩ := h2 β b2 ν hν1 hν2
  obtain ⟨-, hP, hlb⟩ := h6 β b5
  obtain ⟨hEc, hFc, hbν, Fn, Hn⟩ := h8 β b7 ν hνI (PF.coupled β hβ)
  have ha : 50000 ≤ refA ν β := F.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := le_trans (by norm_num) F.hP12
  have hP2 : 1 ≤ Dyn.refP ν β ^ 2 := one_le_pow₀ hP1
  obtain ⟨A, hA⟩ : ∃ A, A = C₀ * refA ν β ^ (nc + 9) * Dyn.refP ν β := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have an1 : (1 : ℝ) ≤ refA ν β ^ (nc + 9) := one_le_pow₀ ha1
  -- values of the columns
  have hval : ∀ x, 0 ≤ x →
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
        A * (1 + x) ^ 1 ∧
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
        A * (1 + x) ^ 1 := by
    have he := h.eig_eq β hβ i
    have hφ := (PF.five β hβ).hphi_eig i
    have hup : ∀ {B x : ℝ}, 0 ≤ x → B ≤ A → ∀ {t : ℝ}, t ≤ B * (1 + x) → t ≤ A * (1 + x) ^ 1 := by
      intro B x hx hB t ht
      rw [pow_one]; exact ht.trans (mul_le_mul_of_nonneg_right hB (by linarith))
    have hcenA : Cc * refA ν β ^ nc ≤ A := by
      have q1 : refA ν β ^ nc ≤ refA ν β ^ (nc + 9) := pow_le_pow_right₀ ha1 (by omega)
      rw [hA]
      calc Cc * refA ν β ^ nc ≤ C₀ * refA ν β ^ (nc + 9) :=
            mul_le_mul (by rw [hC₀]; linarith) q1 (by positivity) (by linarith)
        _ = C₀ * refA ν β ^ (nc + 9) * 1 := (mul_one _).symm
        _ ≤ C₀ * refA ν β ^ (nc + 9) * Dyn.refP ν β :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
    have hfrA1 : 11 * Dyn.refP ν β ≤ A := by
      rw [hA]
      refine mul_le_mul_of_nonneg_right ?_ hP.le
      calc (11 : ℝ) = 11 * 1 := by norm_num
        _ ≤ C₀ * refA ν β ^ (nc + 9) := mul_le_mul (by rw [hC₀]; linarith) an1 zero_le_one (by linarith)
    have hfrA2 : Nf * refA ν β ^ 9 ≤ A := by
      have q1 : refA ν β ^ 9 ≤ refA ν β ^ (nc + 9) := pow_le_pow_right₀ ha1 (by omega)
      rw [hA]
      calc Nf * refA ν β ^ 9 ≤ C₀ * refA ν β ^ (nc + 9) :=
            mul_le_mul (by rw [hC₀]; linarith) q1 (by positivity) (by linarith)
        _ = C₀ * refA ν β ^ (nc + 9) * 1 := (mul_one _).symm
        _ ≤ C₀ * refA ν β ^ (nc + 9) * Dyn.refP ν β :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
    have hfsA : Cf * Dyn.refP ν β ≤ A := by
      rw [hA]
      refine mul_le_mul_of_nonneg_right ?_ hP.le
      calc Cf = Cf * 1 := (mul_one _).symm
        _ ≤ C₀ * refA ν β ^ (nc + 9) := mul_le_mul (by rw [hC₀]; linarith) an1 zero_le_one (by linarith)
    have hcenV : (i = .weak ∨ i = .amp) → ∀ x, 0 ≤ x →
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
          A * (1 + x) ^ 1 ∧
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
          A * (1 + x) ^ 1 := by
      intro hi x hx
      have hT0 : 0 ≤ Cc * refA ν β ^ nc := by positivity
      have B := (hcen (PF.coupled β hβ) _ ((PF.five β hβ).phi i) hφ (by
        have hn := (h.centralPair β hβ)
        rcases hi with hi | hi
        · subst hi; exact Or.inl ⟨he, hn.normS⟩
        · subst hi; exact Or.inr ⟨he, hn.normA⟩) _ rfl).2.2.2
      obtain ⟨g1, g2⟩ := B.val x hx
      have g3 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 + x := Real.rpow_one _
      have g4 := mul_le_mul_of_nonneg_left g3 hT0
      exact ⟨hup hx hcenA (g1.trans g4), hup hx hcenA (g2.trans g4)⟩
    have hfrV : (i = .frame1 ∨ i = .frame2) → 9 / 10 * refA ν β ≤ lam i β → lam i β ≤ 3 * refA ν β →
        ∀ x, 0 ≤ x →
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
          A * (1 + x) ^ 1 ∧
        ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
          A * (1 + x) ^ 1 := by
      intro hi hl1 hl2 x hx
      have B := hfrm (PF.coupled β hβ) ((PF.five β hβ).phi i) (lam i β) (by rw [← he]; exact hφ)
        (phi_ne_zero _ i) hl1 hl2
      rw [pin_frame (PF.five β hβ) hi] at B
      have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
      have mid : ∀ {t : ℝ}, t ≤ 11 * Dyn.refP ν β → t ≤ A * (1 + x) ^ 1 := by
        intro t ht
        refine hup hx hfrA1 (ht.trans ?_)
        calc 11 * Dyn.refP ν β = 11 * Dyn.refP ν β * 1 := (mul_one _).symm
          _ ≤ 11 * Dyn.refP ν β * (1 + x) := mul_le_mul_of_nonneg_left hx1 (by positivity)
      rcases le_or_gt x xc' with hx2 | hx2
      · obtain ⟨⟨g1, g2⟩, -⟩ := B.cold x ⟨hx, hx2⟩
        rw [norm_one, mul_one] at g1 g2
        exact ⟨mid g1, mid g2⟩
      · rcases le_or_gt x xh' with hx3 | hx3
        · obtain ⟨g1, g2⟩ := B.stripB x ⟨hx2.le, hx3⟩
          rw [norm_one, mul_one] at g1 g2
          have : 13 / 5 * Dyn.refP ν β ≤ 11 * Dyn.refP ν β := by linarith
          exact ⟨mid (g1.trans this), mid (g2.trans this)⟩
        · obtain ⟨g1, -, g2, -⟩ := B.hot x (F'.hxhK.trans hx3.le)
          rw [norm_one, mul_one] at g1 g2
          refine ⟨hup (B := 1) hx ?_ (g1.trans ?_), hup hx hfrA2 g2⟩
          · calc (1 : ℝ) ≤ 11 * Dyn.refP ν β := by linarith
              _ ≤ A := hfrA1
          · refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [neg_zero, Real.rpow_zero, div_le_one (by positivity)]
            exact one_le_pow₀ hP1
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := h10 β b9
    rw [lt_div_iff₀ ha0] at f1 f3
    rw [div_lt_iff₀ ha0] at f2 f4
    cases i
    · exact hcenV (Or.inl rfl)
    · exact hcenV (Or.inr rfl)
    · exact hfrV (Or.inl rfl) f1.le f2.le
    · exact hfrV (Or.inr rfl) f3.le f4.le
    · intro x hx
      obtain ⟨l1, l2⟩ := h3 β b3
      have hn : ‖((PF.five β hβ).phi .fast : H2Space (refA ν β))‖ = 1 := (PF.five β hβ).2.2.2.hnorm_fast
      rw [Prod.norm_def] at hn
      obtain ⟨g1, -⟩ := h5 β b4 ν hν1 hν2 (PF.coupled β hβ) ((PF.five β hβ).phi .fast) (lam .fast β)
        (by rw [← he]; exact hφ) l1 l2 ((le_max_left _ _).trans hn.le) ((le_max_right _ _).trans hn.le)
        _ _ _ _ _ rfl rfl rfl rfl rfl
      have g2 := g1 x hx
      have n1 := norm_nonneg (ouRep (PF.coupled β hβ).ha
        ((PF.five β hβ).phi .fast : H2Space (refA ν β)).1 x)
      have n2 := norm_nonneg (ouRep (PF.coupled β hβ).ha
        ((PF.five β hβ).phi .fast : H2Space (refA ν β)).2 x)
      exact ⟨hup hx hfsA (by linarith), hup hx hfsA (by linarith)⟩
  -- the derivatives
  have hEb : ∀ t, 0 < t → (PF.coupled β hβ).prof.E t ≤ 2 * Dyn.refP ν β ^ 2 := fun t ht => by
    rw [(PF.coupled β hβ).hE_eq]; exact (F.hE t ht.le).2
  have hFb : ∀ t, 0 < t → (PF.coupled β hβ).prof.F t ≤ 100 * Dyn.refP ν β ^ 2 := fun t ht => by
    rw [(PF.coupled β hβ).hF_eq]; exact (F.hF t ht.le).2
  have hder := eigen_deriv_unif hM hflux (PF.coupled β hβ) hν2 ha1 Hn ((PF.five β hβ).phi i)
    (lam := (PF.five β hβ).eig i) ((PF.five β hβ).hphi_eig i) hval (KE := 2 * Dyn.refP ν β ^ 2)
    (KF := 100 * Dyn.refP ν β ^ 2) (by positivity) (by positivity) hEb hFb
  have hlam : |(PF.five β hβ).eig i| + |(PF.coupled β hβ).prof.μ| + 2 * Dyn.refP ν β ^ 2 +
      100 * Dyn.refP ν β ^ 2 ≤ (Ml + 105) * Dyn.refP ν β ^ 2 := by
    have q1 : |(PF.five β hβ).eig i| ≤ (1 + Ml) * Dyn.refP ν β ^ 2 := by
      obtain ⟨g1, g2⟩ := hlb i
      rw [h.eig_eq, abs_le]
      have : 0 ≤ Ml * Dyn.refP ν β ^ 2 := by positivity
      constructor <;> linarith
    have q2 : |(PF.coupled β hβ).prof.μ| ≤ Dyn.refP ν β ^ 2 := by
      rw [(PF.coupled β hβ).hμ_eq, abs_of_pos F.hμ0]; linarith [F.hμ1]
    have e : (Ml + 105) * Dyn.refP ν β ^ 2 = (1 + Ml) * Dyn.refP ν β ^ 2 + Dyn.refP ν β ^ 2 +
      2 * Dyn.refP ν β ^ 2 + 100 * Dyn.refP ν β ^ 2 + Dyn.refP ν β ^ 2 := by ring
    rw [e]; linarith
  intro x hx
  obtain ⟨v1, v2⟩ := hval x hx
  obtain ⟨d1, d2⟩ := hder x hx
  obtain ⟨r1, r2⟩ := ouRep_phi (PF.five β hβ) i hx
  obtain ⟨c1, c2⟩ := h9 β hβ b8 i
  obtain ⟨r3, r4⟩ := rep_columns (PF.five β hβ) i c1 c2 x hx
  rw [r1, Complex.norm_real, Real.norm_eq_abs] at v1
  rw [r2, Complex.norm_real, Real.norm_eq_abs] at v2
  rw [r3, Complex.norm_real, Real.norm_eq_abs] at d1
  rw [r4, Complex.norm_real, Real.norm_eq_abs] at d2
  rw [pow_one] at v1 v2 d1 d2
  have hx1 : 0 ≤ 1 + x := by linarith
  have hZ : 0 ≤ 8 * (Ml + 105) * M := by positivity
  constructor
  · have q1 : 2 * A ≤ 2 * C₀ * (1 + 8 * (Ml + 105) * M) * refA ν β ^ (nc + 9) * Dyn.refP ν β := by
      have : 2 * C₀ * (1 + 8 * (Ml + 105) * M) * refA ν β ^ (nc + 9) * Dyn.refP ν β =
          2 * A + 8 * (Ml + 105) * M * (2 * A) := by rw [hA]; ring
      rw [this]
      have : 0 ≤ 8 * (Ml + 105) * M * (2 * A) := by positivity
      linarith
    have q2 := mul_le_mul_of_nonneg_right q1 hx1
    linarith
  · have q0 : 8 * (|(PF.five β hβ).eig i| + |(PF.coupled β hβ).prof.μ| + 2 * Dyn.refP ν β ^ 2 +
        100 * Dyn.refP ν β ^ 2) * A * M ≤ 8 * ((Ml + 105) * Dyn.refP ν β ^ 2) * A * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam (by norm_num)) hA0) hM
    have q1 : 2 * (8 * ((Ml + 105) * Dyn.refP ν β ^ 2) * A * M) ≤
        2 * C₀ * (1 + 8 * (Ml + 105) * M) * refA ν β ^ (nc + 9) * Dyn.refP ν β ^ 3 := by
      have : 2 * C₀ * (1 + 8 * (Ml + 105) * M) * refA ν β ^ (nc + 9) * Dyn.refP ν β ^ 3 =
          2 * (8 * ((Ml + 105) * Dyn.refP ν β ^ 2) * A * M) + 2 * A * Dyn.refP ν β ^ 2 := by
        rw [hA]; ring
      rw [this]
      have : 0 ≤ 2 * A * Dyn.refP ν β ^ 2 := by positivity
      linarith
    have q2 := mul_le_mul_of_nonneg_right q1 hx1
    have q3 := mul_le_mul_of_nonneg_right q0 hx1
    linarith

end Family

end ThermoBlowup.Reg
