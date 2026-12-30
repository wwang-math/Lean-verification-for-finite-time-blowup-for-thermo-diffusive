import ThermoBlowup.FinalCols1
import ThermoBlowup.FramePinned

/-!
# The columns of a named profile family: `uc8:fastcol` and `uc8:pinned`

* `x2Norm_le_of_rep`, `prep_of_low`, `y0Fn_eq`: the function norms `x2Norm`, `prepFnNorm`, `y0FnNorm` of real functions
  from the Hilbert-space norms of complex representatives;
* **`uc8_fastcol_named`**, **`uc8_pinned_named`**: the statements `uc8_fastcol_statement'`, `uc8_pinned_statement'` for every
  profile family with the named eigenvalues.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

section Norms

variable {a : ℝ}

/-- The `X²` norm of real functions dominated by complex representatives. -/
lemma x2Norm_le_of_rep (ha : 0 < a) {gu gv : ℝ → ℝ} {Gu Gv : ℝ → ℂ} {r A : ℝ} (hr : 0 ≤ r)
    (mu : MemLp Gu 2 (ouMeasure a)) (mv : MemLp Gv 2 (ouMeasure a)) (hu : ∀ x, 0 < x → |gu x| ≤ r * ‖Gu x‖)
    (hv : ∀ x, 0 < x → |gv x| ≤ r * ‖Gv x‖) (hA1 : ‖R10.toLpOU a Gu‖ ≤ A) (hA2 : ‖R10.toLpOU a Gv‖ ≤ A) :
    x2Norm a gu gv ≤ 2 * r * A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA1
  have iu : Integrable (fun x => ‖Gu x‖ ^ 2) (ouMeasure a) := mu.integrable_norm_pow (by norm_num)
  have iv : Integrable (fun x => ‖Gv x‖ ^ 2) (ouMeasure a) := mv.integrable_norm_pow (by norm_num)
  have ju := integrableOn_ouW_mul ha iu
  have jv := integrableOn_ouW_mul ha iv
  have eu : ‖R10.toLpOU a Gu‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ouW a x * ‖Gu x‖ ^ 2 := by
    rw [norm_toLpOU_sq mu, integral_ouMeasure_real]
  have ev : ‖R10.toLpOU a Gv‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ouW a x * ‖Gv x‖ ^ 2 := by
    rw [norm_toLpOU_sq mv, integral_ouMeasure_real]
  unfold x2Norm
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x ≤
      ∫ x in Ioi (0 : ℝ), r ^ 2 * (ouW a x * ‖Gu x‖ ^ 2 + ouW a x * ‖Gv x‖ ^ 2) := by
    refine integral_mono_of_nonneg ?_ ((ju.add jv).const_mul _) ?_
    · exact Eventually.of_forall fun x => mul_nonneg (by positivity) (gw_nonneg' a x)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hu x hx) 2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hv x hx) 2
      rw [sq_abs, mul_pow] at h2 h3
      have h4 : gw a x = ouW a x := (ouW_eq_gw a x).symm
      have h5 := mul_le_mul_of_nonneg_right (add_le_add h2 h3) (Real.exp_pos (-(a * x ^ 2 / 2))).le
      show (gu x ^ 2 + gv x ^ 2) * gw a x ≤ r ^ 2 * (ouW a x * ‖Gu x‖ ^ 2 + ouW a x * ‖Gv x‖ ^ 2)
      rw [h4]
      refine h5.trans (le_of_eq ?_)
      show (r ^ 2 * ‖Gu x‖ ^ 2 + r ^ 2 * ‖Gv x‖ ^ 2) * ouW a x = _
      ring
  refine h1.trans ?_
  rw [integral_const_mul, integral_add ju jv, ← eu, ← ev]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hA1 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hA2 2
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (sq_nonneg r)
  have h5 : 0 ≤ r ^ 2 * A ^ 2 := by positivity
  calc _ ≤ r ^ 2 * (A ^ 2 + A ^ 2) := h4
    _ ≤ (2 * r * A) ^ 2 := by linarith

/-- The prepared norm of real functions from the prepared bound of complex representatives. -/
lemma prep_of_low (ha : 0 < a) {P H J K N H' J' r : ℝ} (hP1 : 1 ≤ P) (hK : 0 ≤ cutPoint K P) {Gu Gv : ℝ → ℂ}
    (cu : ContinuousOn Gu (Ici 0)) (cv : ContinuousOn Gv (Ici 0)) (mu : MemLp Gu 2 (ouMeasure a))
    (mv : MemLp Gv 2 (ouMeasure a)) {g : H2Space a} (hg : g = (R10.toLpOU a Gu, R10.toLpOU a Gv))
    (h : R10.PreparedLow P H J K N g)
    {gu gv : ℝ → ℝ} (hr : 0 ≤ r) (hu : ∀ x, 0 ≤ x → |gu x| ≤ r * ‖Gu x‖)
    (hv : ∀ x, 0 ≤ x → |gv x| ≤ r * ‖Gv x‖) (hH : H' ≤ H) (hJ : J ≤ J') :
    prepFnNorm a P H' J' K gu gv ≤ 5 * r * N := by
  subst hg
  have hP0 : 0 < P := by linarith
  have hs : 0 < √P := Real.sqrt_pos.mpr hP0
  obtain ⟨⟨fu, fv, c1, c2, e1, e2, b1, b2⟩, n1, n2⟩ := h
  have hN : 0 ≤ N := (norm_nonneg _).trans (b1 0 ⟨le_rfl, by norm_num⟩).1
  have q1 : EqOn Gu fu (Ici 0) := Wave2.eqOn_Ici_of_ae_ouMeasure cu c1 ((R10.toLpOU_coeFn_of_memLp mu).symm.trans e1)
  have q2 : EqOn Gv fv (Ici 0) := Wave2.eqOn_Ici_of_ae_ouMeasure cv c2 ((R10.toLpOU_coeFn_of_memLp mv).symm.trans e2)
  have hX := x2Norm_le_of_rep ha hr mu mv (fun x hx => hu x hx.le) (fun x hx => hv x hx.le) n1 n2
  have hS : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ 2 * r * N := by
    intro x hx
    obtain ⟨t1, t2⟩ := b1 x hx
    rw [← q1 hx.1] at t1
    rw [← q2 hx.1] at t2
    have h1 := (hu x hx.1).trans (mul_le_mul_of_nonneg_left t1 hr)
    have h2 := (hv x hx.1).trans (mul_le_mul_of_nonneg_left t2 hr)
    linarith
  have hT : ∀ x ≥ 1 + (K * Real.log P - innerC0) / P, (1 + x) ^ (-J') * |gu x| ≤ r * N * P ^ (-H) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hK hx
    have hx1 : 1 ≤ 1 + x := by linarith
    have t := b2 x hx0 hx
    rw [← q1 hx0] at t
    have h1 := (hu x hx0).trans (mul_le_mul_of_nonneg_left t hr)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) (-J'))
    refine h2.trans ?_
    have h3 : (1 + x) ^ (-J') * (1 + x) ^ J ≤ 1 := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h4 : 0 ≤ r * N * P ^ (-H) := by positivity
    calc (1 + x) ^ (-J') * (r * (N * P ^ (-H) * (1 + x) ^ J)) =
          r * N * P ^ (-H) * ((1 + x) ^ (-J') * (1 + x) ^ J) := by ring
      _ ≤ r * N * P ^ (-H) * 1 := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := mul_one _
  refine (prepNorm_le hP0.le hX hS hT).trans ?_
  have h1 : √P * (2 * r * (N / √P)) = 2 * r * N := by field_simp
  have h2 : P ^ H' * (r * N * P ^ (-H)) ≤ r * N := by
    have h3 : P ^ H' * P ^ (-H) ≤ 1 := by
      rw [← Real.rpow_add hP0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
    calc P ^ H' * (r * N * P ^ (-H)) = r * N * (P ^ H' * P ^ (-H)) := by ring
      _ ≤ r * N * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := mul_one _
  rw [h1]; linarith

/-- The observation norm of real functions is the operator-level observation norm. -/
lemma y0Fn_eq {ν β : ℝ} (D : ProfileCoupledData ν β a) {P M : ℝ} {U : H2Space a}
    (hU : R10.pairFormDomain D.ha U) {u v : ℝ → ℝ}
    (hrep : ∀ x, 0 ≤ x → ouRep D.ha U.1 x = (u x : ℂ) ∧ ouRep D.ha U.2 x = (v x : ℂ)) :
    y0FnNorm a P M (profEvalE ν β) u v = R10.y0Norm D.ha D.prof P M U := by
  unfold y0FnNorm R10.y0Norm
  congr 1
  · unfold stripSupFn R10.stripSup
    congr 1; ext y
    simp only [Set.mem_image]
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
    have hae : (fun x => ‖((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x‖ ^ 2)
        =ᵐ[ouMeasure a] fun x => (√(profEvalE ν β x) * u x) ^ 2 := by
      filter_upwards [D.prof.SE.op_ae U.1, (ouRep_spec D.ha hU.1).2.1, ae_pos_ouMeasure a]
        with x h1 h2 hx
      rw [h1, h2, (hrep x hx.le).1, norm_mul, mul_pow]
      change ‖((√(D.prof.E x) : ℝ) : ℂ)‖ ^ 2 * ‖(u x : ℂ)‖ ^ 2 = _
      rw [D.hE_eq, ← profEvalE_eq_profE hx.le, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hsq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(profEvalE ν β x) * u x) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have he : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
      rw [he, smul_eq_mul, mul_comm]
    unfold xNorm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end Norms

section Named

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- The dilation of a real column is dominated by the complex dilation `xφ'`. -/
lemma dil_rep {g : ℝ → ℝ} {G' : ℝ → ℂ} (h : ∀ x, 0 ≤ x → |deriv g x| ≤ ‖G' x‖) (x : ℝ) (hx : 0 ≤ x) :
    |dilOp g x| ≤ 1 * ‖-((x : ℂ) * G' x)‖ := by
  unfold dilOp
  rw [abs_neg, abs_mul, one_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

/-- Values and derivatives of a column. -/
lemma phi_facts (S : FiveModeData ν β a ω D) (i : ModeIdx) : ∀ x, 0 ≤ x →
    (|S.phiU i x| = ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ∧
      |deriv (S.phiU i) x| ≤ ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖) ∧
    (|S.phiV i x| = ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ∧
      |deriv (S.phiV i) x| ≤ ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖) := by
  have RU := rep_facts zero_le_one (fun x => (phi_even S i x).1)
    (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact (ouRep_phi S i hx).1) fun x hx => (phi_deriv S i x hx).1
  have RV := rep_facts zero_le_one (fun x => (phi_even S i x).2)
    (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact (ouRep_phi S i hx).2) fun x hx => (phi_deriv S i x hx).2
  simp only [one_mul] at RU RV
  exact fun x hx => ⟨RU x hx, RV x hx⟩

/-- The complex dilation of a column is continuous on `[0, ∞)`. -/
lemma dil_cont (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    ContinuousOn (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (S.phi i : H2Space a).1 x)) (Ici 0) ∧
      ContinuousOn (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (S.phi i : H2Space a).2 x)) (Ici 0) := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  exact ⟨(Complex.continuous_ofReal.continuousOn.mul (ouRep_domain D.ha ⟨_, p1⟩).1).neg,
    (Complex.continuous_ofReal.continuousOn.mul (ouRep_domain D.ha ⟨_, p2⟩).1).neg⟩

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:fastcol`** for every profile family with the named eigenvalues. -/
theorem uc8_fastcol_named {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin}
    {lam : ModeIdx → ℝ → ℝ} (h : IsNamed PF lam) : uc8_fastcol_statement' PF := by
  intro _ _ Np ch Cf cf ηh Ht _ _ _ hHt
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨Ω, hF⟩ := h.named.fast
  obtain ⟨hcL0, β₁, h1⟩ := hF.bounds hνI
  have hcL1 : min (Ω / 2) 1 ≤ 1 := min_le_right _ _
  have hCΛ1 : 100 ≤ max (2 * Ω) 100 := le_max_right _ _
  generalize min (Ω / 2) 1 = cL at hcL0 h1 hcL1
  generalize max (2 * Ω) 100 = CΛ at h1 hCΛ1
  obtain ⟨C₁, hC₁, g1⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ1
  obtain ⟨C₂, hC₂, g2⟩ := fastcol_norms_family hcL0 hcL1 hCΛ1 hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨K₁, hK₁, g1⟩ := g1 (Ht + 1) (by linarith)
  obtain ⟨K₂, hK₂, g3⟩ := g2 (Ht + 1) 2 0 (by linarith) le_rfl le_rfl
  refine ⟨max K₁ K₂, 1, lt_max_of_lt_left hK₁, one_pos, fun C hCH hKf _ => ?_⟩
  obtain ⟨K₃, hK₃, g4⟩ := g2 0 2 C.M le_rfl le_rfl C.hM_pos.le
  obtain ⟨β₂, g1⟩ := g1 (max K₁ K₂) (le_max_left _ _)
  obtain ⟨β₃, g3⟩ := g3 C.Kin ((le_max_right _ _).trans hKf)
  obtain ⟨β₄, g4⟩ := g4 K₃ le_rfl
  obtain ⟨β₅, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨N, hN⟩ := exists_posPoly_ge (C₁ + 5 * C₂) 1
  refine ⟨N, max βmin (max (max β₁ β₂) (max β₃ (max β₄ β₅))), le_max_left _ _, fun β hβ hb _ _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, b3, b4, b5⟩ := hb
  have F0 := h6 β b5 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hNa := hN (refA ν β) (by linarith)
  rw [pow_one] at hNa
  obtain ⟨l1, l2⟩ := h1 β b1
  have hφ := (PF.five β hβ).hphi_eig .fast
  have he := h.eig_eq β hβ .fast
  rw [he] at hφ
  have hn := (PF.five β hβ).hnorm_fast
  have n1 : ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ≤ 1 := (norm_fst_le _).trans hn.le
  have n2 : ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ≤ 1 := (norm_snd_le _).trans hn.le
  obtain ⟨a1, a2, a3, a4, -, -⟩ := g1 β b2 ν hν1 hν2 (PF.coupled β hβ) _ _ hφ l1 l2 n1 n2 _ _ _ _ _ rfl rfl rfl
    rfl rfl
  obtain ⟨m1, m2, p1, -, -, -⟩ := g3 β b3 ν hν1 hν2 (PF.coupled β hβ) _ _ hφ l1 l2 n1 n2 _ _ _ rfl rfl rfl
  obtain ⟨-, -, -, y1, c1, c2⟩ := g4 β b4 ν hν1 hν2 (PF.coupled β hβ) _ _ hφ l1 l2 n1 n2 _ _ _ rfl rfl rfl
  have R := phi_facts (PF.five β hβ) .fast
  have hNC1 : C₁ ≤ N.eval (refA ν β) := by nlinarith
  have hNC2 : 5 * C₂ * refA ν β ≤ N.eval (refA ν β) := by nlinarith
  have hNC3 : C₂ ≤ N.eval (refA ν β) := by nlinarith
  have hKin : 0 ≤ cutPoint C.Kin (Dyn.refP ν β) := by
    have h8 : (0 : ℝ) ≤ C.Kin := by have := C.hKin_gt_prof; have := C.hH; linarith
    have h9 := cutPoint_mono (P := Dyn.refP ν β) hP1 h8
    refine le_trans ?_ h9
    unfold cutPoint
    rw [zero_mul, zero_sub]
    have h10 : innerC0 / Dyn.refP ν β ≤ 1 := by
      rw [div_le_one hP0]
      have := innerC0_bounds.2; linarith
    rw [neg_div]; linarith
  have hKf0 : 0 ≤ cutPoint (max K₁ K₂) (Dyn.refP ν β) := by
    have h8 : (0 : ℝ) ≤ max K₁ K₂ := hK₁.le.trans (le_max_left _ _)
    have h9 := cutPoint_mono (P := Dyn.refP ν β) hP1 h8
    refine le_trans ?_ h9
    unfold cutPoint
    rw [zero_mul, zero_sub]
    have h10 : innerC0 / Dyn.refP ν β ≤ 1 := by
      rw [div_le_one hP0]
      have := innerC0_bounds.2; linarith
    rw [neg_div]; linarith
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨u1, -⟩, v1, -⟩ := R x hx
    rw [u1, v1]
    refine (a1 x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC1 hP0.le) (by linarith)
  · obtain ⟨⟨-, u2⟩, -, v2⟩ := R x hx
    refine ((add_le_add u2 v2).trans (a3 x hx)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC1 (by positivity)) (by linarith)
  · obtain ⟨⟨-, u2⟩, -, v2⟩ := R x hx.1
    exact ((add_le_add u2 v2).trans (a2 x hx)).trans (mul_le_mul_of_nonneg_right hNC1 (by positivity))
  · have hx0 : 0 ≤ x := hKf0.trans hx
    obtain ⟨⟨u1, u2⟩, -, -⟩ := R x hx0
    rw [u1]
    refine ((add_le_add_right u2 _).trans (a4 x hx)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  · obtain ⟨d1, d2⟩ := dil_cont (PF.five β hβ) .fast
    have h8 := prep_of_low (H' := C.H) (J' := C.Jsp) (PF.coupled β hβ).ha hP1 hKin d1 d2 m1 m2 rfl p1 zero_le_one
      (dil_rep fun x hx => (R x hx).1.2) (dil_rep fun x hx => (R x hx).2.2) (by linarith)
      (by linarith [C.hJsp])
    refine h8.trans ?_
    have := mul_le_mul_of_nonneg_right hNC2 (sq_nonneg (Dyn.refP ν β))
    linarith
  · rw [y0Fn_eq (PF.coupled β hβ) (R10.pairFormDomain.of_ouDomain ((PF.five β hβ).phi .fast).2)
      fun x hx => ouRep_phi (PF.five β hβ) .fast hx]
    exact y1.trans (mul_le_mul_of_nonneg_right hNC3 hP0.le)
  · rw [pinCoeff_eq, Complex.norm_real, Real.norm_eq_abs] at c1
    exact c1.trans hNC3
  · have e1 : ((PF.five β hβ).kMode .fast : ℂ) = (Dyn.refP ν β : ℂ) / ((lam .fast β : ℂ) + (Dyn.refP ν β : ℂ)) *
        R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
          ((PF.five β hβ).phi .fast : H2Space (refA ν β)) := by
      rw [pinCoeff_eq]
      unfold FiveModeData.kMode
      rw [he]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]
    exact c2.trans (div_le_div_of_nonneg_right hNC3 hP0.le)

end Named

section Pinned

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma cutPoint_nonneg {K P : ℝ} (hK : 0 ≤ K) (hP : 1 ≤ P) : 0 ≤ cutPoint K P := by
  have hP0 : 0 < P := by linarith
  have h9 := cutPoint_mono (P := P) hP hK
  refine le_trans ?_ h9
  unfold cutPoint
  rw [zero_mul, zero_sub]
  have h10 : innerC0 / P ≤ 1 := by
    rw [div_le_one hP0]
    have := innerC0_bounds.2; linarith
  rw [neg_div]; linarith

/-- The continuous representatives of a column. -/
lemma phi_class (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    (ContinuousOn (ouRep D.ha (S.phi i : H2Space a).1) (Ici 0) ∧
      ContinuousOn (ouRep D.ha (S.phi i : H2Space a).2) (Ici 0)) ∧
    (MemLp (ouRep D.ha (S.phi i : H2Space a).1) 2 (ouMeasure a) ∧
      MemLp (ouRep D.ha (S.phi i : H2Space a).2) 2 (ouMeasure a)) ∧
    (S.phi i : H2Space a) = (R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).1),
      R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).2)) := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have s1 := ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩)
  have s2 := ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩)
  have mu : MemLp (ouRep D.ha (S.phi i : H2Space a).1) 2 (ouMeasure a) := (memLp_congr_ae s1.2.1).mp (Lp.memLp _)
  have mv : MemLp (ouRep D.ha (S.phi i : H2Space a).2) 2 (ouMeasure a) := (memLp_congr_ae s2.2.1).mp (Lp.memLp _)
  have e1 : R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).1) = (S.phi i : H2Space a).1 := by
    rw [R10.toLpOU_eq_of_memLp mu]; exact Lp.ext (mu.coeFn_toLp.trans s1.2.1.symm)
  have e2 : R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).2) = (S.phi i : H2Space a).2 := by
    rw [R10.toLpOU_eq_of_memLp mv]; exact Lp.ext (mv.coeFn_toLp.trans s2.2.1.symm)
  exact ⟨⟨s1.1, s2.1⟩, ⟨mu, mv⟩, Prod.ext e1.symm e2.symm⟩

lemma cutPoint_le_of_eta {K P x : ℝ} (hP : 0 < P) (h : K * Real.log P ≤ etaCoord P x) : cutPoint K P ≤ x := by
  unfold etaCoord at h
  unfold cutPoint
  have h1 : (K * Real.log P - innerC0) / P ≤ x - 1 := by rw [div_le_iff₀ hP]; linarith
  linarith

/-- The `X²` function norm of a column and its sup-product norm. -/
lemma x2Norm_col (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    ‖(S.phi i : H2Space a)‖ ≤ x2Norm a (S.phiU i) (S.phiV i) ∧
      x2Norm a (S.phiU i) (S.phiV i) ≤ 2 * ‖(S.phi i : H2Space a)‖ := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have s1 := ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩)
  have s2 := ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩)
  have mu : MemLp (ouRep D.ha (S.phi i : H2Space a).1) 2 (ouMeasure a) := (memLp_congr_ae s1.2.1).mp (Lp.memLp _)
  have mv : MemLp (ouRep D.ha (S.phi i : H2Space a).2) 2 (ouMeasure a) := (memLp_congr_ae s2.2.1).mp (Lp.memLp _)
  have e1 : R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).1) = (S.phi i : H2Space a).1 := by
    rw [R10.toLpOU_eq_of_memLp mu]; exact Lp.ext (mu.coeFn_toLp.trans s1.2.1.symm)
  have e2 : R10.toLpOU a (ouRep D.ha (S.phi i : H2Space a).2) = (S.phi i : H2Space a).2 := by
    rw [R10.toLpOU_eq_of_memLp mv]; exact Lp.ext (mv.coeFn_toLp.trans s2.2.1.symm)
  have R := phi_facts S i
  constructor
  · have iu : Integrable (fun x => ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ^ 2) (ouMeasure a) :=
      mu.integrable_norm_pow (by norm_num)
    have iv : Integrable (fun x => ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ^ 2) (ouMeasure a) :=
      mv.integrable_norm_pow (by norm_num)
    have ju := integrableOn_ouW_mul D.ha iu
    have jv := integrableOn_ouW_mul D.ha iv
    have h1 : ∫ x in Ioi (0 : ℝ), (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x =
        ‖(S.phi i : H2Space a).1‖ ^ 2 + ‖(S.phi i : H2Space a).2‖ ^ 2 := by
      rw [← e1, ← e2, norm_toLpOU_sq mu, norm_toLpOU_sq mv, integral_ouMeasure_real, integral_ouMeasure_real,
        ← integral_add ju jv]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      obtain ⟨⟨u1, -⟩, v1, -⟩ := R x (le_of_lt hx)
      show (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x = ouW a x * _ ^ 2 + ouW a x * _ ^ 2
      rw [← u1, ← v1, sq_abs, sq_abs, ← ouW_eq_gw]
      ring
    unfold x2Norm
    rw [h1]
    refine Real.le_sqrt_of_sq_le ?_
    rw [Prod.norm_def]
    rcases max_choice ‖(S.phi i : H2Space a).1‖ ‖(S.phi i : H2Space a).2‖ with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg ‖(S.phi i : H2Space a).1‖, sq_nonneg ‖(S.phi i : H2Space a).2‖]
  · have h1 := x2Norm_le_of_rep D.ha (gu := S.phiU i) (gv := S.phiV i) (A := ‖(S.phi i : H2Space a)‖) zero_le_one
      mu mv (fun x hx => by rw [one_mul]; exact (R x hx.le).1.1.le)
      (fun x hx => by rw [one_mul]; exact (R x hx.le).2.1.le) (by rw [e1]; exact norm_fst_le _)
      (by rw [e2]; exact norm_snd_le _)
    linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem `uc8:pinned`** for every profile family with the named eigenvalues. -/
theorem uc8_pinned_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      uc8_pinned_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := uc8_pinned_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ Np ch Cf cf ηh Ht _ _ _ hHt => ?_⟩
  obtain ⟨l, hl, h2⟩ := h1 hL1 hL2
  have hω := PF.hwPin
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K₀, h3⟩ := h2 hω Np Ht 1 0 hHt le_rfl le_rfl
  refine ⟨max (max K₀ 2900) 1, lt_max_of_lt_right one_pos, fun C hCH hK => ?_⟩
  simp only [max_le_iff] at hK
  obtain ⟨⟨hK1, hK2⟩, -⟩ := hK
  have hKK : C.Kin ≤ C.K := by
    have := C.Kin_le_Kout; have := C.hK_ge_out; linarith
  have hKM : C.M ≤ C.K := by
    have := C.hK_ge_M; have := C.hM_pos; have := abs_nonneg innerC0; linarith
  obtain ⟨C₁, n₁, hC₁, β₁, g1⟩ := h3 C.Kin hK1
  obtain ⟨C₂, n₂, hC₂, β₂, g2⟩ := h3 C.K (hK1.trans hKK)
  obtain ⟨C₃, hC₃, β₃, g3⟩ := frame_norms_family hω.1.continuous hω.2.1 hω.2.2 (H := 0) (J := 1) (Mo := C.M)
    (K := C.K) le_rfl le_rfl (by linarith) hKM
  obtain ⟨β₄, h5⟩ := h.named.eq_frame hl
  obtain ⟨β₅, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, h7⟩ := hl.range hνI
  obtain ⟨β₇, h8⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨N₁, hN₁⟩ := exists_posPoly_ge (10 * C₁) n₁
  obtain ⟨N₂, hN₂⟩ := exists_posPoly_ge (10 * C₂) n₂
  obtain ⟨N₃, hN₃⟩ := exists_posPoly_ge (10 * C₃) 12
  refine ⟨((PosPoly.const 1 one_pos).add N₁).mul (((PosPoly.const 1 one_pos).add N₂).mul
    ((PosPoly.const 1 one_pos).add N₃)), max βmin (max (max β₁ β₂) (max (max β₃ β₄) (max β₅ (max β₆ β₇)))), le_max_left _ _,
    fun β hβ hb _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hb
  have F0 := h6 β b5 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have ha0 : 0 < refA ν β := by linarith
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  -- the polynomial
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = C₁ * refA ν β ^ n₁ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = C₂ * refA ν β ^ n₂ := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M, M = C₃ * refA ν β ^ 11 := ⟨_, rfl⟩
  have ha1 : 1 ≤ refA ν β := by linarith
  have o1 : 1 ≤ M₁ := by rw [hM₁]; exact one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)
  have o2 : 1 ≤ M₂ := by rw [hM₂]; exact one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ ha1)
  have o3 : 1 ≤ M₃ := by rw [hM₃]; exact one_le_mul_of_one_le_of_one_le hC₃ (one_le_pow₀ ha1)
  have q1 : 10 * M₁ ≤ N₁.eval (refA ν β) := by
    have := hN₁ _ ha0.le; rw [hM₁]; linarith
  have q2 : 10 * M₂ ≤ N₂.eval (refA ν β) := by
    have := hN₂ _ ha0.le; rw [hM₂]; linarith
  have q3 : 10 * (refA ν β * M₃) ≤ N₃.eval (refA ν β) := by
    have := hN₃ _ ha0.le; rw [hM₃]
    refine le_trans (le_of_eq (by ring)) this
  have hNe : ((((PosPoly.const 1 one_pos).add N₁).mul (((PosPoly.const 1 one_pos).add N₂).mul
      ((PosPoly.const 1 one_pos).add N₃))).eval (refA ν β)) =
      (1 + N₁.eval (refA ν β)) * ((1 + N₂.eval (refA ν β)) * (1 + N₃.eval (refA ν β))) := by
    simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + N₁.eval (refA ν β)) * ((1 + N₂.eval (refA ν β)) * (1 + N₃.eval (refA ν β))) :=
    ⟨_, rfl⟩
  have haM : M₃ ≤ refA ν β * M₃ := le_mul_of_one_le_left (by linarith) ha1
  have hN12 : 100 * (M₁ * M₂) ≤ N ∧ 100 * (M₁ * (refA ν β * M₃)) ≤ N ∧ 10 * M₁ ≤ N ∧ 10 * M₂ ≤ N ∧
      10 * (refA ν β * M₃) ≤ N := by
    have w1 : 0 ≤ 10 * M₁ := by linarith
    have w2 : 0 ≤ 10 * M₂ := by linarith
    have w3 : 0 ≤ 10 * (refA ν β * M₃) := by linarith
    obtain ⟨x, hx⟩ : ∃ x, x = N₁.eval (refA ν β) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ x, x = N₂.eval (refA ν β) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ x, x = N₃.eval (refA ν β) := ⟨_, rfl⟩
    rw [← hx, ← hy, ← hz] at hN
    rw [← hx] at q1; rw [← hy] at q2; rw [← hz] at q3
    have x0 : 0 ≤ x := w1.trans q1
    have y0 : 0 ≤ y := w2.trans q2
    have z0 : 0 ≤ z := w3.trans q3
    have e : N = 1 + x + y + z + x * y + x * z + y * z + x * y * z := by rw [hN]; ring
    have hxy : 0 ≤ x * y := mul_nonneg x0 y0
    have hxz : 0 ≤ x * z := mul_nonneg x0 z0
    have hyz : 0 ≤ y * z := mul_nonneg y0 z0
    have hxyz : 0 ≤ x * y * z := mul_nonneg hxy z0
    have k1 := mul_le_mul q1 q2 w2 x0
    have k2 := mul_le_mul q1 q3 w3 x0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨r12, r23, r1, r2, r3⟩ := hN12
  have hN1 : 1 ≤ N := by linarith
  have hKin0 : 0 ≤ C.Kin := by linarith
  have cKin := cutPoint_nonneg hKin0 hP1
  have cK := cutPoint_nonneg (hKin0.trans hKK) hP1
  obtain ⟨hFa, g3⟩ := g3 β b3 ν hν1 hν2 (PF.coupled β hβ)
  dsimp only
  rw [hNe, ← hN]
  intro j hj _
  obtain ⟨k, hk, hk'⟩ := frame_index hj (h5 β b4)
  have he : (PF.five β hβ).eig j = l k β := (h.eig_eq β hβ j).trans hk'
  have hφ := (PF.five β hβ).hphi_eig j
  rw [he] at hφ
  have hφ0 := phi_ne_zero' (PF.five β hβ) j
  obtain ⟨l1, l2⟩ := h7 β b6 k hk
  have hc1 := pinCoeff_frame (PF.five β hβ) hj
  have hpc := pinCoeff_eq (PF.five β hβ) j
  rw [hc1, Complex.ofReal_one] at hpc
  obtain ⟨hϖ, g1⟩ := g1 β b1 (PF.coupled β hβ) k hk
  obtain ⟨-, g2⟩ := g2 β b2 (PF.coupled β hβ) k hk
  obtain ⟨-, ⟨-, -⟩, ⟨t1, t2, m1, m2, t3⟩, ⟨p1, p2⟩, s1, s2, -, -, s4⟩ := g1 ((PF.five β hβ).phi j) hφ hφ0 _ _ 1 _
    _ _ _ _ _ _ _ rfl rfl rfl hpc.symm rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨-, ⟨v1, -⟩, -, -, v2, -⟩ := g2 ((PF.five β hβ).phi j) hφ hφ0 _ _ 1 _
    _ _ _ _ _ _ _ rfl rfl rfl hpc.symm rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨-, -, -, -, -, y1, -, -⟩ := g3 ((PF.five β hβ).phi j) _ hφ hφ0 l1 l2 _ _ 1 _ _ rfl hpc.symm rfl rfl rfl
  obtain ⟨hdom, hrep, -⟩ := h8 β b7 ν hνI (PF.coupled β hβ).ha
  have R := phi_facts (PF.five β hβ) j
  obtain ⟨⟨c1, c2⟩, ⟨mu, mv⟩, hcl⟩ := phi_class (PF.five β hβ) j
  obtain ⟨n1, n2⟩ := x2Norm_col (PF.five β hβ) j
  simp only [norm_one, mul_one] at t1 t2 t3 p1 p2 s1 s2 s4 v1 v2 y1
  rw [← hM₁] at t1 t2 t3 p1 p2 s1 s4
  rw [← hM₂] at v2
  rw [← hM₃] at y1 hFa
  rw [hc1, abs_one, he]
  simp only [mul_one]
  have hsP : 0 < √(Dyn.refP ν β) := Real.sqrt_pos.mpr hP0
  have hNϖ : N ≤ N * frameVarpi ν β (l k β) Np := le_mul_of_one_le_right (by linarith) hϖ
  have hPH : Dyn.refP ν β ^ (1 - Ht) ≤ Dyn.refP ν β ^ (1 - C.H) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  refine ⟨one_ne_zero, fun x hx hη => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hη => ?_, ?_⟩
  · obtain ⟨⟨u1, -⟩, w1, -⟩ := R x hx
    have := v1 x hx hη
    rw [u1, w1]
    exact max_le (by linarith [norm_nonneg (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi j : H2Space (refA ν β)).2 x)])
      (by linarith [norm_nonneg (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi j : H2Space (refA ν β)).1 x)])
  · -- the observation norm of the remainder
    obtain ⟨⟨o1, o2⟩, hχr⟩ := sub_smul_rep (PF.coupled β hβ).ha ((PF.five β hβ).phi j).2 hdom
      (χ := ((PF.five β hβ).phi j : H2Space (refA ν β)) - (1 : ℂ) • refColAt ν β (refA ν β)) rfl
    rw [y0Fn_eq (PF.coupled β hβ) (R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mpr ⟨o1, o2⟩))
      fun x hx => by
        obtain ⟨r1, r2⟩ := chi_rep (PF.five β hβ) j hx
        rw [(hχr x hx).1, (hχr x hx).2, (hrep x hx).1, (hrep x hx).2, ← r1, ← r2, hpc]
        exact ⟨rfl, rfl⟩]
    exact y1.trans (by linarith)
  · refine le_trans ?_ (t1.trans n1)
    refine mul_le_mul_of_nonneg_right ?_ hsP.le
    exact inv_anti₀ (by linarith) (by linarith)
  · refine n2.trans ?_
    have := mul_le_mul_of_nonneg_right (show 2 * M₁ ≤ N by linarith) hsP.le
    linarith
  · have h9 := x2Norm_le_of_rep (PF.coupled β hβ).ha zero_le_one m1 m2
      (fun x hx => dil_rep (fun x hx => (R x hx).1.2) x hx.le) (fun x hx => dil_rep (fun x hx => (R x hx).2.2) x hx.le)
      ((norm_fst_le _).trans t3) ((norm_snd_le _).trans t3)
    refine h9.trans ?_
    have := mul_le_mul_of_nonneg_right (show 2 * M₁ ≤ N by linarith) hP0.le
    linarith
  · have h9 := prep_of_low (H' := C.H) (J' := C.Jsp) (PF.coupled β hβ).ha hP1 cKin c1 c2 mu mv hcl p1 zero_le_one
      (gu := (PF.five β hβ).phiU j) (gv := (PF.five β hβ).phiV j)
      (fun x hx => by rw [one_mul]; exact (R x hx).1.1.le) (fun x hx => by rw [one_mul]; exact (R x hx).2.1.le) hCH
      (by linarith [C.hJsp])
    refine h9.trans ?_
    have := mul_le_mul_of_nonneg_right (show 5 * M₁ ≤ N by linarith) hP0.le
    linarith
  · obtain ⟨d1, d2⟩ := dil_cont (PF.five β hβ) j
    have h9 := prep_of_low (H' := C.H) (J' := C.Jsp) (PF.coupled β hβ).ha hP1 cKin d1 d2 m1 m2 rfl p2 zero_le_one
      (dil_rep fun x hx => (R x hx).1.2) (dil_rep fun x hx => (R x hx).2.2) hCH (by linarith [C.hJsp])
    refine h9.trans ?_
    have := mul_le_mul_of_nonneg_right (show 5 * M₁ ≤ N by linarith) (sq_nonneg (Dyn.refP ν β))
    linarith
  · obtain ⟨⟨u1, u2⟩, w1, w2⟩ := R x hx
    obtain ⟨z1, z2, z3⟩ := v2 x (cutPoint_le_of_eta hP0 hη)
    have hx1 : 0 ≤ 1 + x := by linarith
    refine ⟨?_, w2.trans (z2.trans ?_), ?_⟩
    · rw [u1, abs_mul, abs_of_nonneg hx]
      have := mul_le_mul_of_nonneg_left u2 hx
      have h9 := mul_le_mul_of_nonneg_right hPH hx1
      linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0.le) hx1
    · rw [w1]
      exact z3.trans (mul_le_mul_of_nonneg_right (by linarith) hx1)
  · -- the augmented column
    have hψ : ‖(PF.five β hβ).psi j‖ ≤ 2 * M₁ / √(Dyn.refP ν β) := by
      have h9 := s4 ((PF.five β hβ).psi j) (fun w => by rw [psi_linOp, he])
        (by rw [(PF.five β hβ).hbiorth, ite_eq_left rfl])
      have h10 := mul_le_mul_of_nonneg_right s2 (norm_nonneg ((PF.five β hβ).psi j))
      have h11 := h10.trans h9
      rw [mul_div_assoc]; linarith
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (PF.five β hβ).kMode j := ⟨_, rfl⟩
    have hκe : κ * (l k β + Dyn.refP ν β) = Dyn.refP ν β := by
      rw [hκ]; unfold FiveModeData.kMode
      rw [hc1, he]
      have : l k β + Dyn.refP ν β ≠ 0 := by linarith
      field_simp
    have hl0 : 0 < l k β := by linarith
    have ha3P : 3 * refA ν β ≤ Dyn.refP ν β := by
      have h9 : refA ν β ≤ 3 * Real.log β := F0.halog
      have h10 : Real.log β ≤ Real.log (Dyn.refP ν β) :=
        Real.log_le_log (by linarith [F0.hβ]) F0.hPβ
      have h11 := Real.add_one_le_exp (Real.log (Dyn.refP ν β) / 2)
      have h12 : Real.exp (refA ν β / 2) ≤ Dyn.refP ν β := F0.hexpP
      have h13 := Real.quadratic_le_exp_of_nonneg (x := refA ν β / 2) (by linarith)
      nlinarith
    have hκ1 : κ ≤ 1 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc (show 0 < l k β + Dyn.refP ν β by linarith)
      linarith
    have hκ2 : 1 / 2 ≤ κ := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc (show 0 < l k β + Dyn.refP ν β by linarith)
      linarith
    have hκ3 : 1 - κ ≤ 3 * refA ν β / Dyn.refP ν β := by
      rw [le_div_iff₀ hP0]
      have : (1 - κ) * Dyn.refP ν β = κ * l k β := by linarith
      rw [this]
      have := mul_le_mul_of_nonneg_right hκ1 hl0.le
      linarith
    have hκ4 : 0 ≤ l k β * κ ∧ l k β * κ ≤ 3 * refA ν β := by
      have h9 := mul_le_mul_of_nonneg_left hκ1 hl0.le
      exact ⟨mul_nonneg hl0.le (by linarith), by linarith⟩
    -- the norm of the augmented column
    have hdφ := ((PF.five β hβ).phi j).2
    have hsub : ((PF.five β hβ).phi j : H2Space (refA ν β)) - (κ : ℂ) • refColAt ν β (refA ν β) =
        (((PF.five β hβ).phi j : H2Space (refA ν β)) - (1 : ℂ) • refColAt ν β (refA ν β)) +
          ((1 - κ : ℝ) : ℂ) • refColAt ν β (refA ν β) := by push_cast; module
    have hy : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) C.M
        (((PF.five β hβ).phi j : H2Space (refA ν β)) - (κ : ℂ) • refColAt ν β (refA ν β)) ≤
          M₃ + 3 * refA ν β * M₃ := by
      rw [hsub]
      have d1 : R10.pairFormDomain (PF.coupled β hβ).ha
          (((PF.five β hβ).phi j : H2Space (refA ν β)) - (1 : ℂ) • refColAt ν β (refA ν β)) :=
        R10.pairFormDomain.of_ouDomain (Submodule.sub_mem _ hdφ (Submodule.smul_mem _ _ hdom))
      have d2 : R10.pairFormDomain (PF.coupled β hβ).ha (refColAt ν β (refA ν β)) :=
        R10.pairFormDomain.of_ouDomain hdom
      refine (R10.y0Norm_add_le hP0 d1 (d2.smul _)).trans (add_le_add y1 ?_)
      refine (R10.y0Norm_smul_le hP0 _ d2).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h9 := mul_le_mul hκ3 hFa (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
      refine h9.trans (le_of_eq ?_)
      field_simp
    have hn : (PF.five β hβ).augYNormWithDeriv C.M ((PF.five β hβ).PhiAug j)
        ((l k β * (PF.five β hβ).kMode j : ℝ) : ℂ) =
        R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) C.M
          (((PF.five β hβ).phi j : H2Space (refA ν β)) - (κ : ℂ) • refColAt ν β (refA ν β)) + κ + l k β * κ := by
      have e1 : (PF.five β hβ).augYNormWithDeriv C.M ((PF.five β hβ).PhiAug j)
          ((l k β * (PF.five β hβ).kMode j : ℝ) : ℂ) =
          R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) C.M
            (((PF.five β hβ).phi j : H2Space (refA ν β)) - ((PF.five β hβ).kMode j : ℂ) •
              refColAt ν β (refA ν β)) + ‖((PF.five β hβ).kMode j : ℂ)‖ +
            ‖((l k β * (PF.five β hβ).kMode j : ℝ) : ℂ)‖ := rfl
      rw [e1, ← hκ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg hκ4.1]
    have hy0 := R10.y0Norm_nonneg (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) C.M
      (((PF.five β hβ).phi j : H2Space (refA ν β)) - (κ : ℂ) • refColAt ν β (refA ν β))
    have haM1 : refA ν β ≤ refA ν β * M₃ := le_mul_of_one_le_right ha0.le o3
    have hup : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) C.M
          (((PF.five β hβ).phi j : H2Space (refA ν β)) - (κ : ℂ) • refColAt ν β (refA ν β)) + κ + l k β * κ ≤
        8 * (refA ν β * M₃) := by linarith [hκ4.2]
    have hNa : N ≤ N * frameVarpi ν β (l k β) Np * refA ν β :=
      hNϖ.trans (le_mul_of_one_le_right (by linarith) ha1)
    rw [hn]
    refine ⟨by linarith [hκ4.1], by linarith, ?_⟩
    have h9 := mul_le_mul hup hψ (norm_nonneg _) (by positivity)
    refine h9.trans ?_
    have h10 : 8 * (refA ν β * M₃) * (2 * M₁ / √(Dyn.refP ν β)) =
        16 * (M₁ * (refA ν β * M₃)) / √(Dyn.refP ν β) := by ring
    rw [h10]
    refine div_le_div_of_nonneg_right ?_ hsP.le
    have : 0 ≤ M₁ * (refA ν β * M₃) := by positivity
    linarith

end Pinned

end ThermoBlowup.Dyn.Final
