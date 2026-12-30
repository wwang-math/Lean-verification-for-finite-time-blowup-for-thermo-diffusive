import ThermoBlowup.FinalCols1
import ThermoBlowup.RegFamily

/-!
# Lemma `rc9:reg` for a named profile family in the form `rc9_reg_statement'`
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

lemma hermFun_neg (a : ℝ) (n : ℕ) (x : ℝ) : hermFun a n (-x) = hermFun a n x := by
  unfold hermFun
  congr 1
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [mul_neg, hk.neg_pow]
  · rw [Polynomial.coeff_hermite_of_odd_add (by
      rw [Nat.odd_add]; exact iff_of_false (by simp) (by simpa using hk))]
    simp

/-- The continuous representative is an even function. -/
lemma ouRep_even {a : ℝ} (ha : 0 < a) (u : HSpace a) (x : ℝ) : ouRep ha u (-x) = ouRep ha u x := by
  have h1 : ∀ c : ℕ → ℝ, hLim a c (-x) = hLim a c x := by
    intro c
    unfold hLim
    congr 1
    funext N
    unfold hSum
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact hermFun_neg a k x
  unfold ouRep
  rw [h1, h1]

/-- The two components of the same functions have the same continuous representatives. -/
lemma sameFn_ouRep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {U : H2Space a} {V : H2Space b} (h : SameFn U V)
    (hU : R10.pairFormDomain ha U) (hV : R10.pairFormDomain hb V) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha U.1 x = ouRep hb V.1 x ∧ ouRep ha U.2 x = ouRep hb V.2 x := by
  have s1 := ouRep_spec ha hU.1
  have s2 := ouRep_spec ha hU.2
  have t1 := ouRep_spec hb hV.1
  have t2 := ouRep_spec hb hV.2
  have key : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Ici 0) → ContinuousOn g (Ici 0) →
      f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g → ∀ x, 0 ≤ x → f x = g x := by
    intro f g hf hg hfg x hx
    exact Wave2.eqOn_Ici_of_ae_ouMeasure (b := 1) hf hg ((ouMeasure_ac' 1).ae_le hfg) x hx
  have r1 : (U.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ouRep ha U.1 := (ouMeasure_ac a).ae_le s1.2.1
  have r2 : (U.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ouRep ha U.2 := (ouMeasure_ac a).ae_le s2.2.1
  have r3 : (V.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ouRep hb V.1 := (ouMeasure_ac b).ae_le t1.2.1
  have r4 : (V.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ouRep hb V.2 := (ouMeasure_ac b).ae_le t2.2.1
  exact ⟨key s1.1 t1.1 ((r1.symm.trans h.1).trans r3) x hx, key s2.1 t2.1 ((r2.symm.trans h.2).trans r4) x hx⟩

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma contDiffAt_comp_left {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : Y →L[ℂ] Z) {f : ℝ → X →L[ℂ] Y} {t : ℝ}
    (hf : ContDiffAt ℝ 1 f t) : ContDiffAt ℝ 1 (fun s => A.comp (f s)) t := by
  have h := eventually_of_contDiffAt_one hf
  exact contDiffAt_one_of_eventually (h.mono fun s hs => hasDerivAt_comp_left_clm A hs.1)
    (h.mono fun s hs => continuousAt_comp_left_clm A hs.2)

set_option maxHeartbeats 2000000 in
/-- **Lemma `rc9:reg`** for every profile family with the named eigenvalues. -/
theorem rc9_reg_named (h : IsNamed PF lam) : rc9_reg_statement' PF := by
  intro _ _
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βs, hβs, ⟨a1, a2, a3, a4⟩, ⟨j1, j2, j3, j4⟩, b2, -, ⟨e1, e2⟩, c, -, d⟩ := h.rc9_reg_family
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨max (βs + 1) (max βS 1), le_max_of_le_left (by linarith), fun β₁ β₂ hβ₁ h12 => ?_⟩
  simp only [max_le_iff] at hβ₁
  obtain ⟨k1, k2, k3⟩ := hβ₁
  have hsub : Icc β₁ β₂ ⊆ Ioi βs := fun β hβ => by
    have : βs < β := by linarith [hβ.1]
    exact this
  have hprod : Icc β₁ β₂ ×ˢ Ici (0 : ℝ) ⊆ Ioi βs ×ˢ Ici (0 : ℝ) := prod_mono hsub Subset.rfl
  have D : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Ioi βs) → (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ g β) ∧
      ContinuousOn g (Icc β₁ β₂) ∧ ContinuousOn (deriv g) (Icc β₁ β₂) := by
    intro g hg
    exact ⟨fun β hβ => (hg.differentiableOn one_ne_zero β (hsub hβ)).differentiableAt
        (Ioi_mem_nhds (hsub hβ)), hg.continuousOn.mono hsub,
      (hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub⟩
  obtain ⟨A1, A2, A3⟩ := D a1
  obtain ⟨M1, M2, M3⟩ := D a2
  obtain ⟨P1, P2, P3⟩ := D a3
  obtain ⟨CI, hCI⟩ := b2 β₁ β₂ (by linarith)
  -- the derivative of the profile
  have hder : ∀ β ∈ Icc β₁ β₂, ∀ x, deriv (Dyn.profF ν β) x = Dyn.profF' ν β x := by
    intro β hβ x
    exact (steady_even (hS β (k2.trans hβ.1) ν hνI) hν0 x).1.deriv
  -- the heat source
  have hE : ∀ β, βs < β → ∀ x, 0 ≤ x →
      HasDerivAt (fun t => profEvalE ν t x) (deriv (refELinf ν) β ⟨|x|, abs_nonneg x⟩) β := by
    intro β hβ x hx
    have h1 : HasDerivAt (refELinf ν) (deriv (refELinf ν) β) β :=
      ((e1.contDiffAt (Ioi_mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
    have h2 := (BoundedContinuousFunction.evalCLM ℝ (⟨|x|, abs_nonneg x⟩ : Ici (0 : ℝ))).hasFDerivAt.comp_hasDerivAt β h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hβ] with t ht
    show profEvalE ν t x = refELinf ν t ⟨|x|, abs_nonneg x⟩
    rw [e2 t ht]
    unfold profEvalE Dyn.profW
    simp only [abs_abs]
  have hEv : ∀ β, βs < β → ∀ x, 0 ≤ x → profEvalE ν β x = refELinf ν β ⟨|x|, abs_nonneg x⟩ := by
    intro β hβ x hx
    rw [e2 β hβ]
    unfold profEvalE Dyn.profW
    simp only [abs_abs]
  -- the eigenvalues
  have hlamI : ∀ i : ModeIdx, ∀ β, βs < β → (fun β' => if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0) =ᶠ[𝓝 β]
      lam i := by
    intro i β hβ
    filter_upwards [Ioi_mem_nhds hβ] with t ht
    have ht' : βmin ≤ t := hβs.trans (le_of_lt ht)
    show (if hβ' : βmin ≤ t then (PF.five t hβ').eig i else 0) = _
    rw [dite_eq_left ht', h.eig_eq]
  have hlamC : ∀ i : ModeIdx, ∀ β, βs < β → ContDiffAt ℝ 1
      (fun β' => if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0) β := fun i β hβ =>
    ((c β (hβs.trans hβ.le) hβ i).1).congr_of_eventuallyEq (hlamI i β hβ)
  refine ⟨fun β hβ => ⟨⟨_, a4 β (hsub hβ), (A1 β hβ).hasDerivAt⟩, M1 β hβ, P1 β hβ⟩, A2, A3, M2, M3, P2, P3,
    j1.1.mono hprod, ?_, j3.1.mono hprod, j4.1.mono hprod, ?_, ?_, ?_, ⟨CI, fun β hβ x hx => hCI β hβ x hx⟩,
    fun i => ⟨fun β hβ => (hlamC i β (hsub hβ)).differentiableAt one_ne_zero, fun β hβ =>
      (hlamC i β (hsub hβ)).continuousAt.continuousWithinAt, fun β hβ =>
      (eventually_of_contDiffAt_one (hlamC i β (hsub hβ))).self_of_nhds.2.continuousWithinAt⟩, ?_,
    fun Yu Yv hY => ⟨(D (d Yu Yv hY)).1, (D (d Yu Yv hY)).2.2⟩⟩
  · refine (j2.1.mono hprod).congr fun p hp => ?_
    exact hder p.1 hp.1 p.2
  · exact (continuous_fst.continuousOn.mul (j1.2.2.mono hprod))
  · exact (continuous_fst.continuousOn.mul (j3.2.2.mono hprod))
  · -- the heat source is `C¹` in the sup norm
    intro β₀ hβ₀ ε hε
    have h0 := eventually_of_contDiffAt_one (e1.contDiffAt (Ioi_mem_nhds (hsub hβ₀)))
    have c1 : ContinuousAt (refELinf ν) β₀ := (h0.self_of_nhds.1).continuousAt
    have c2 : ContinuousAt (fun β => β • deriv (refELinf ν) β) β₀ := continuousAt_id.smul h0.self_of_nhds.2
    obtain ⟨δ₁, hδ₁, g1⟩ := Metric.continuousAt_iff.mp c1 ε hε
    obtain ⟨δ₂, hδ₂, g2⟩ := Metric.continuousAt_iff.mp c2 ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ hd x hx => ⟨?_, ?_⟩⟩
    · rw [hEv β (hsub hβ) x hx, hEv β₀ (hsub hβ₀) x hx, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt
        (g1 (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)))
    · unfold refDot
      rw [(hE β (hsub hβ) x hx).deriv, (hE β₀ (hsub hβ₀) x hx).deriv, ← Real.dist_eq]
      have := (BoundedContinuousFunction.dist_coe_le_dist (f := β • deriv (refELinf ν) β)
        (g := β₀ • deriv (refELinf ν) β₀) (⟨|x|, abs_nonneg x⟩ : Ici (0 : ℝ))).trans_lt
        (g2 (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _)))
      exact this
  · -- the projections
    intro β₀ hβ₀ hb₀ _ _ _ i
    have hbs : βs < β₀ := hsub hb₀
    obtain ⟨-, P, hP, Cg, hev⟩ := c β₀ hβ₀ hbs i
    have ha₀ := (PF.coupled β₀ hβ₀).ha
    have hPe : ∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 (fun β => (dom0Incl ha₀).comp (P β)) β :=
      (hP.eventually (by simp)).mono fun β hβ => contDiffAt_comp_left _ hβ
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hPe.and hev)
    have hIoo : ∀ β, β ∈ Ioo (β₀ - δ) (β₀ + δ) → β ∈ ball β₀ δ := fun β hβ => by
      rw [Real.ball_eq_Ioo]; exact hβ
    refine ⟨δ, fun β => (dom0Incl ha₀).comp (P β), 2 * |Cg| + 1, hδ, by positivity,
      fun β hβ => (hball β (hIoo β hβ)).1.contDiffWithinAt, fun β hβ hβI => ?_⟩
    obtain ⟨g1, g2⟩ := (hball β (hIoo β hβI)).2 hβ
    have hdom : ∀ w : dom0Submodule ha₀, (dom0Incl ha₀ w) ∈ (ouDomain ha₀).prod (ouDomain ha₀) := fun w =>
      (dom0ToDom ha₀ w).2
    refine ⟨fun u => Submodule.mem_prod.mp (hdom (P β u)), fun gu gv m1 m2 m3 m4 => ?_, ?_⟩
    · intro u₀ uβ x hx
      have hs : SameFn u₀ uβ := by
        have r1 : (u₀.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => (gu x : ℂ) :=
          (ouMeasure_ac _).ae_le (R10.toLpOU_coeFn_of_memLp m1)
        have r2 : (u₀.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => (gv x : ℂ) :=
          (ouMeasure_ac _).ae_le (R10.toLpOU_coeFn_of_memLp m2)
        have r3 : (uβ.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => (gu x : ℂ) :=
          (ouMeasure_ac _).ae_le (R10.toLpOU_coeFn_of_memLp m3)
        have r4 : (uβ.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => (gv x : ℂ) :=
          (ouMeasure_ac _).ae_le (R10.toLpOU_coeFn_of_memLp m4)
        exact ⟨r1.trans r3.symm, r2.trans r4.symm⟩
      refine sameFn_ouRep ha₀ (PF.coupled β hβ).ha (g1 u₀ uβ hs) (R10.pairFormDomain.of_ouDomain (hdom _)) ?_ hx
      rw [(PF.five β hβ).hpsi_riesz]
      exact R10.pairFormDomain.of_ouDomain (Submodule.smul_mem _ _ ((PF.five β hβ).phi i).2)
    · intro phiImg x hx
      obtain ⟨o1, o2⟩ := Submodule.mem_prod.mp (hdom (P β ((PF.five β₀ hβ₀).phi i : H2Space (refA ν β₀))))
      have hv : ∀ y, 0 < y → ‖ouRep ha₀ phiImg.1 y‖ + ‖ouRep ha₀ phiImg.2 y‖ ≤ Cg * (1 + y) ∧
          ‖ouRepD ha₀ phiImg.1 y‖ + ‖ouRepD ha₀ phiImg.2 y‖ ≤ Cg * (1 + y) := fun y hy =>
        g2 y hy phiImg rfl
      have s1 := ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, o1⟩)
      have s2 := ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, o2⟩)
      -- the values, also at `0`
      have hv0 : ‖ouRep ha₀ phiImg.1 x‖ + ‖ouRep ha₀ phiImg.2 x‖ ≤ Cg * (1 + x) := by
        rcases hx.eq_or_lt with h0 | h0
        · have t1 : Tendsto (fun y => ‖ouRep ha₀ phiImg.1 y‖ + ‖ouRep ha₀ phiImg.2 y‖) (𝓝[>] 0)
              (𝓝 (‖ouRep ha₀ phiImg.1 0‖ + ‖ouRep ha₀ phiImg.2 0‖)) :=
            ((s1.1.norm.add s2.1.norm) 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
          have t2 : Tendsto (fun y : ℝ => Cg * (1 + y)) (𝓝[>] 0) (𝓝 (Cg * (1 + 0))) :=
            ((continuous_const.mul (continuous_const.add continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
          rw [← h0]
          exact le_of_tendsto_of_tendsto t1 t2 (eventually_mem_nhdsWithin.mono fun y hy => (hv y hy).1)
        · exact (hv x h0).1
      -- the derivatives
      have hd : ‖deriv (ouRep ha₀ phiImg.1) x‖ + ‖deriv (ouRep ha₀ phiImg.2) x‖ ≤ |Cg| * (1 + x) := by
        rcases hx.eq_or_lt with h0 | h0
        · have z : ∀ u : HSpace (refA ν β₀), deriv (ouRep ha₀ u) 0 = 0 := by
            intro u
            have h1 : (fun y => ouRep ha₀ u (-y)) = ouRep ha₀ u := funext (ouRep_even ha₀ u)
            have h2 := deriv_comp_neg (ouRep ha₀ u) 0
            rw [h1, neg_zero] at h2
            exact self_eq_neg.mp h2
          rw [← h0, z, z, norm_zero, add_zero]; positivity
        · have r1 : deriv (ouRep ha₀ phiImg.1) x = ouRepD ha₀ phiImg.1 x :=
            ((ouRep_domain ha₀ ⟨_, o1⟩).2.2.1 x h0).deriv
          have r2 : deriv (ouRep ha₀ phiImg.2) x = ouRepD ha₀ phiImg.2 x :=
            ((ouRep_domain ha₀ ⟨_, o2⟩).2.2.1 x h0).deriv
          rw [r1, r2]
          exact (hv x h0).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      have hx1 : 0 ≤ 1 + x := by linarith
      have := mul_le_mul_of_nonneg_right (le_abs_self Cg) hx1
      show ‖ouRep ha₀ phiImg.1 x‖ + ‖ouRep ha₀ phiImg.2 x‖ + ‖deriv (ouRep ha₀ phiImg.1) x‖ +
        ‖deriv (ouRep ha₀ phiImg.2) x‖ ≤ (2 * |Cg| + 1) * (1 + x)
      linarith

end Family

end ThermoBlowup.Dyn.Final
