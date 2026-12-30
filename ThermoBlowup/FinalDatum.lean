import ThermoBlowup.FinalSmooth
import ThermoBlowup.ZoneTransfer

/-!
# The four-parameter data are jointly smooth

`(α, X) ↦ F₀(α; X)`, `(α, X) ↦ T₀(α; X)` of `rc9:datum` are `C^∞` on `{1 + 2b₀(α) > 0} × ℝ`; hence every `X`-derivative is
jointly continuous there. Outside this open set the initial phase `h₀(α) = ½ log(1 + 2b₀(α))` has no meaning, so no statement
is possible for a parameter box that is not known to lie in it.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final

/-- The iterated derivatives in the last variable of a jointly smooth function are jointly smooth. -/
lemma contDiffOn_iteratedDeriv_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {G : E × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => iteratedDeriv k (fun X => G (p.1, X)) p.2) (U ×ˢ univ) := by
  have hS : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hG
  | succ k ih =>
    set H : E × ℝ → ℝ := fun p => iteratedDeriv k (fun X => G (p.1, X)) p.2 with hH
    have h1 : ContDiffOn ℝ ∞ (fun p : E × ℝ => fderiv ℝ H p ((0 : E), (1 : ℝ))) (U ×ˢ univ) :=
      (ih.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply contDiffOn_const
    refine h1.congr fun p hp => ?_
    have h2 : HasFDerivAt H (fderiv ℝ H p) p :=
      ((ih.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hp)).hasFDerivAt
    have h3 : HasDerivAt (fun X : ℝ => (p.1, X)) ((0 : E), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h4 : HasDerivAt (H ∘ fun X : ℝ => (p.1, X)) (fderiv ℝ H p ((0 : E), (1 : ℝ))) p.2 :=
      HasFDerivAt.comp_hasDerivAt (l := H) (l' := fderiv ℝ H p) p.2 h2 h3
    rw [iteratedDeriv_succ]
    exact h4.deriv

/-- A function of `|x|` that is constant near `0` is smooth. -/
lemma contDiff_abs_cut {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {δ c : ℝ} (hδ : 0 < δ) (h : ∀ x, |x| < δ → g |x| = c) :
    ContDiff ℝ ∞ fun x => g |x| := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have : (fun x => g |x|) =ᶠ[𝓝 0] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact h y hy
    exact contDiffAt_const.congr_of_eventuallyEq this
  · refine (hg.contDiffAt).comp x ?_
    rcases lt_or_gt_of_ne hx with h0 | h0
    · refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h0] with y hy
      exact abs_of_neg hy
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h0] with y hy
      exact abs_of_pos hy

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν wPin βmin}

/-- **Joint smoothness of the four-parameter data.** -/
theorem family_contDiffOn {β₀ : ℝ} (hβ₀ : βmin ≤ β₀) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (K₀ : ℝ)
    (hP : 4 ≤ refP ν β₀) (sF : ContDiff ℝ ∞ (profF ν β₀)) (sW : ContDiff ℝ ∞ (profW ν β₀))
    (sχ : ∀ i : ModeIdx, ContDiff ℝ ∞ ((PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ ∞ ((PF.five β₀ hβ₀).chiV i)) :
    IsOpen {α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ∧
    ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1 p.2)
      ({α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1 p.2)
      ({α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) := by
  have happ' : ∀ i : Fin 4, ContDiff ℝ ∞ fun α : Fin 4 → ℝ => α i := fun i => contDiff_pi.mp contDiff_id i
  have happ : ∀ i : Fin 4, ContDiff ℝ ∞ fun p : (Fin 4 → ℝ) × ℝ => p.1 i := fun i =>
    contDiff_pi.mp contDiff_fst i
  have hb' : ContDiff ℝ ∞ fun α : Fin 4 → ℝ => familyB0 PF β₀ hβ₀ α := by
    unfold familyB0
    exact ((((happ' 0).mul contDiff_const).add ((happ' 1).mul contDiff_const)).add
      ((happ' 2).mul contDiff_const)).add ((happ' 3).mul contDiff_const)
  have hO : IsOpen {α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul hb'.continuous))
  set U := {α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} with hU
  have hh : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyH0 PF β₀ hβ₀ p.1) (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => 1 + 2 * familyB0 PF β₀ hβ₀ p.1) (U ×ˢ univ) :=
      (contDiff_const.add (contDiff_const.mul (hb'.comp contDiff_fst))).contDiffOn
    have h2 : ∀ p ∈ U ×ˢ (univ : Set ℝ), 1 + 2 * familyB0 PF β₀ hβ₀ p.1 ≠ 0 := fun p hp => ne_of_gt hp.1
    unfold familyH0
    exact (h1.log h2).div_const 2
  -- the scaled variable
  obtain ⟨lf, hlf⟩ : ∃ lf : (Fin 4 → ℝ) → ℝ, lf = fun α => (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ := ⟨_, rfl⟩
  have hlam0 : ∀ α, 0 < lf α := fun α => by rw [hlf]; exact Real.exp_pos _
  have hlam : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => lf p.1) (U ×ˢ univ) := by
    have e : (fun p : (Fin 4 → ℝ) × ℝ => lf p.1) =
        fun p => Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + familyH0 PF β₀ hβ₀ p.1) := by rw [hlf]; rfl
    rw [e]
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => (calW β₀ - chartB ρ β₀ K₀) / 2 +
        familyH0 PF β₀ hβ₀ p.1) (U ×ˢ univ) := contDiffOn_const.add hh
    exact h1.exp
  obtain ⟨r, hr⟩ : ∃ r : (Fin 4 → ℝ) × ℝ → ℝ, r = fun p => p.2 / lf p.1 := ⟨_, rfl⟩
  have hrs : ContDiffOn ℝ ∞ r (U ×ˢ univ) := by
    rw [hr]
    exact contDiff_snd.contDiffOn.div hlam fun p _ => (hlam0 p.1).ne'
  have habs : ∀ p : (Fin 4 → ℝ) × ℝ, |p.2| / (initStateOfAlpha PF β₀ K₀ hβ₀ p.1).lam ρ = |r p| := fun p => by
    have : (initStateOfAlpha PF β₀ K₀ hβ₀ p.1).lam ρ = lf p.1 := by rw [hlf]
    rw [this, hr, abs_div, abs_of_pos (hlam0 p.1)]
  have comp : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ (fun p => g (r p)) (U ×ˢ univ) := fun hg =>
    hg.comp_contDiffOn hrs
  -- the cutoffs as functions of `|x|`
  have hP0 : 0 < refP ν β₀ := by linarith
  have hc0 := innerC0_bounds
  have hXc := C.five_lt_Xc
  have hZ : 0 ≤ C.Kf * Real.log (refP ν β₀) := mul_nonneg C.hKf.le (Real.log_nonneg (by linarith))
  have k1 : ContDiff ℝ ∞ fun x : ℝ => kappa1Cutoff C.Xc |x| := by
    refine contDiff_abs_cut (g := kappa1Cutoff C.Xc) ((smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.sub contDiff_id)) one_pos (c := 1) fun x hx => ?_
    exact smoothTransition.one_of_one_le (by linarith)
  have k2 : ContDiff ℝ ∞ fun x : ℝ =>
      kappa2Cutoff (C.Kf * Real.log (refP ν β₀)) (innerC0 + refP ν β₀ * (|x| - 1)) := by
    refine contDiff_abs_cut (g := fun x => kappa2Cutoff (C.Kf * Real.log (refP ν β₀)) (innerC0 + refP ν β₀ * (x - 1)))
      ((smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_const.add (contDiff_const.mul
        (contDiff_id.sub contDiff_const))))) (δ := 1 / 2) (by norm_num) (c := 1) fun x hx => ?_
    refine smoothTransition.one_of_one_le ?_
    have : refP ν β₀ * (|x| - 1) ≤ refP ν β₀ * (-(1 / 2)) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
    linarith
  have eU : ∀ i (x : ℝ), (PF.five β₀ hβ₀).chiU i |x| = (PF.five β₀ hβ₀).chiU i x := fun i x => by
    rcases abs_choice x with h | h <;> rw [h]
    unfold FiveModeData.chiU FiveModeData.phiU refFaU profF'
    rw [abs_neg]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · by_cases h0 : 0 ≤ x
      · have : ¬ 0 ≤ -x := by
          have := lt_of_le_of_ne h0 hx.symm
          linarith
        rw [ite_eq_right this, ite_eq_left h0, neg_neg]; ring
      · rw [ite_eq_right h0, ite_eq_left (by linarith [not_le.mp h0])]; ring
  have eV : ∀ i (x : ℝ), (PF.five β₀ hβ₀).chiV i |x| = (PF.five β₀ hβ₀).chiV i x := fun i x => by
    rcases abs_choice x with h | h <;> rw [h]
    unfold FiveModeData.chiV FiveModeData.phiV refFaV profW'
    rw [abs_neg]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · by_cases h0 : 0 ≤ x
      · have : ¬ 0 ≤ -x := by
          have := lt_of_le_of_ne h0 hx.symm
          linarith
        rw [ite_eq_right this, ite_eq_left h0, neg_neg]; ring
      · rw [ite_eq_right h0, ite_eq_left (by linarith [not_le.mp h0])]; ring
  have eF : ∀ x : ℝ, profF ν β₀ |x| = profF ν β₀ x := fun x => by unfold profF; rw [abs_abs]
  have eW : ∀ x : ℝ, profW ν β₀ |x| = profW ν β₀ x := fun x => by unfold profW; rw [abs_abs]
  have sX : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => χ p.2) (U ×ˢ univ) := (hχ.comp contDiff_snd).contDiffOn
  refine ⟨hO, ?_, ?_⟩
  · have hsum : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => (ν⁻¹ / (β₀ / K₀)) * χ p.2 * (profF ν β₀ (r p) +
        kappa1Cutoff C.Xc |r p| * kappa2Cutoff (C.Kf * Real.log (refP ν β₀)) (innerC0 + refP ν β₀ * (|r p| - 1)) *
        (p.1 0 * (PF.five β₀ hβ₀).chiU .frame1 (r p) + p.1 1 * (PF.five β₀ hβ₀).chiU .frame2 (r p) +
          p.1 2 * (PF.five β₀ hβ₀).chiU .fast (r p) + p.1 3 * (PF.five β₀ hβ₀).chiU .amp (r p)))) (U ×ˢ univ) := by
      refine (contDiffOn_const.mul sX).mul ((comp sF).add (((comp k1).mul (comp k2)).mul ?_))
      exact ((((happ 0).contDiffOn.mul (comp (sχ .frame1).1)).add ((happ 1).contDiffOn.mul (comp (sχ .frame2).1))).add
        ((happ 2).contDiffOn.mul (comp (sχ .fast).1))).add ((happ 3).contDiffOn.mul (comp (sχ .amp).1))
    refine hsum.congr fun p _ => ?_
    unfold familyF0 familyZ truncOp
    dsimp only
    rw [habs, eF, eU, eU, eU, eU]
    rfl
  · have hsum : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => χ p.2 *
        ((initStateOfAlpha PF β₀ K₀ hβ₀ 0).Theta ρ + ((profW ν β₀ (r p) - (calW β₀ + 2 * familyH0 PF β₀ hβ₀ p.1)) +
        kappa1Cutoff C.Xc |r p| *
        (p.1 0 * (PF.five β₀ hβ₀).chiV .frame1 (r p) + p.1 1 * (PF.five β₀ hβ₀).chiV .frame2 (r p) +
          p.1 2 * (PF.five β₀ hβ₀).chiV .fast (r p) + p.1 3 * (PF.five β₀ hβ₀).chiV .amp (r p))) / (β₀ / K₀)))
        (U ×ˢ univ) := by
      refine sX.mul (contDiffOn_const.add (ContDiffOn.div_const (((comp sW).sub
        (contDiffOn_const.add (contDiffOn_const.mul hh))).add ((comp k1).mul ?_)) _))
      exact ((((happ 0).contDiffOn.mul (comp (sχ .frame1).2)).add ((happ 1).contDiffOn.mul (comp (sχ .frame2).2))).add
        ((happ 2).contDiffOn.mul (comp (sχ .fast).2))).add ((happ 3).contDiffOn.mul (comp (sχ .amp).2))
    refine hsum.congr fun p _ => ?_
    unfold familyT0 familyZ truncOp
    dsimp only
    rw [habs, eV, eV, eV, eV]
    unfold ChartState.yh
    rw [show profW ν (initStateOfAlpha PF β₀ K₀ hβ₀ p.1).β |r p| = profW ν β₀ (r p) from eW _]
    rfl

/-- Smoothness in `X` for each parameter and joint continuity of all `X`-derivatives. -/
theorem family_smooth {β₀ : ℝ} (hβ₀ : βmin ≤ β₀) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (K₀ : ℝ)
    (hP : 4 ≤ refP ν β₀) (sF : ContDiff ℝ ∞ (profF ν β₀)) (sW : ContDiff ℝ ∞ (profW ν β₀))
    (sχ : ∀ i : ModeIdx, ContDiff ℝ ∞ ((PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ ∞ ((PF.five β₀ hβ₀).chiV i)) :
    (∀ α, 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α → ContDiff ℝ ∞ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) ∧
      ContDiff ℝ ∞ (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)) ∧
    ∀ k : ℕ, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
        ({α | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) ∧
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
        ({α | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) := by
  obtain ⟨hO, h1, h2⟩ := family_contDiffOn (PF := PF) hβ₀ ρ C hχ K₀ hP sF sW sχ
  have sec : ∀ {G : (Fin 4 → ℝ) × ℝ → ℝ}, ContDiffOn ℝ ∞ G ({α | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) →
      ∀ α, 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α → ContDiff ℝ ∞ fun X => G (α, X) := fun h α hα =>
    contDiffOn_univ.mp (h.comp (contDiff_prodMk_right α).contDiffOn fun X _ => ⟨hα, mem_univ X⟩)
  exact ⟨fun α hα => ⟨sec h1 α hα, sec h2 α hα⟩, fun k =>
    ⟨(contDiffOn_iteratedDeriv_right hO h1 k).continuousOn, (contDiffOn_iteratedDeriv_right hO h2 k).continuousOn⟩⟩

end ThermoBlowup.Dyn.Final
