/-
Copyright (c) 2026. All rights reserved.

# The burning resolvent about the frame eigenvalues

* `burn_frontier_family`: on the boundary of the half disc `{|z| ≤ Ba, Re z ≥ 0}` the reduced resolvent satisfies
  `‖R_Q(z)C_rh‖ + ‖R_Q(z)C_rh‖_{Y₀} ≤ N(a)‖h‖`, `|ℓR_Q(z)C_rh| ≤ N(a)P⁻¹‖h‖`;
* `obs_principle`, `obs_halfDisc`, `obs_contour`: from functionals to the observation norms; the maximum
  principle and the contour estimate for the ambient norm, the prepared norm and the pin;
* `frame_poles_family`: `λ_1, λ_2` are simple poles isolated by the closed discs of radius `a/8`;
* **`burn_circle_family`**: the burning bounds on the circles `|z − λ_j| = a/8`, `j ∈ {1, 2}`.
-/
import ThermoBlowup.HalfDisc
import ThermoBlowup.BurnRows5
import ThermoBlowup.BurnRows5b
import ThermoBlowup.Wave2_W9
import ThermoBlowup.ModesFamily

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.HalfDisc

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.FimiRed

/-- The burning source depends on the profile only through `E`. -/
lemma burnSource_congr_profile {a : ℝ} (ν : ℝ) {Pr Pr' : CoupledProfile} (h : Pr.E = Pr'.E) :
    (R10.burnSource (a := a) ν Pr) = R10.burnSource ν Pr' := by
  have h1 : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr'.SE.op :=
    BurnRows.mult_op_eq_of_eq Pr.SE Pr'.SE fun x => by
      show Real.sqrt (Pr.E x) = Real.sqrt (Pr'.E x); rw [h]
  unfold R10.burnSource
  rw [h1]

/-- The reduced resolvent does not depend on the choice of the resolvent. -/
lemma reducedRes_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E} (H₁ : IsResolventOn T U R₁)
    (H₂ : IsResolventOn T U R₂) {r₀ : ℝ} (hr₀ : 0 < r₀) (hS : sphere (0 : ℂ) r₀ ⊆ U) {z : ℂ}
    (hz : ‖z‖ < r₀ ∨ z ∈ U) : SpecChain.reducedRes R₁ r₀ z = SpecChain.reducedRes R₂ r₀ z := by
  have e1 : ∀ w, cauchyRes R₁ 0 r₀ w = cauchyRes R₂ 0 r₀ w := fun w =>
    cauchyRes_congr_res H₁ H₂ hr₀.le hS w
  have e2 : rieszP R₁ 0 r₀ = rieszP R₂ 0 r₀ := rieszP_congr hr₀.le fun w hw => H₁.eq_of_isResolventOn H₂ (hS hw)
  unfold SpecChain.reducedRes
  by_cases h : ‖z‖ < r₀
  · rw [ite_eq_left h, ite_eq_left h, e1]
  · have hzU : z ∈ U := hz.resolve_left h
    rw [ite_eq_right h, ite_eq_right h, e2, H₁.eq_of_isResolventOn H₂ hzU]

/-- The prepared norm is monotone in the width of the strip. -/
lemma y0Norm_mono_width {a P M M' : ℝ} (ha : 0 < a) (Pr : CoupledProfile) (hP : 1 ≤ P) (hM : M ≤ M')
    {V : H2Space a} (hV : R10.pairFormDomain ha V) : R10.y0Norm ha Pr P M V ≤ R10.y0Norm ha Pr P M' V := by
  have hP0 : 0 < P := by linarith
  have hsub : R10.obsStrip P M ⊆ R10.obsStrip P M' := by
    intro x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hM (Real.log_nonneg hP)
  unfold R10.y0Norm
  refine add_le_add ?_ le_rfl
  refine R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx => ⟨?_, ?_⟩
  · exact R10.norm_ouRep_fst_le_stripSup hP0 hV (hsub hx)
  · exact R10.norm_ouRep_snd_le_stripSup hP0 hV (hsub hx)

set_option maxHeartbeats 4000000 in
/-- **The burning resolvent on the boundary of the half disc.** -/
theorem burn_frontier_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {lam : ModeIdx → ℝ → ℝ} (hn : NamedEigenvalues ν lam) {M : ℝ} (hM : 0 ≤ M) : ∃ B C d β₀ : ℝ, 3 ≤ B ∧ 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀,
      ∀ D : ProfileCoupledData ν β (refA ν β),
        sphere (0 : ℂ) (1 / 32 * refA ν β) ⊆ nonEig D.linOp ∧
        (∀ z : ℂ, z.re = 0 → ‖z‖ ≤ B * refA ν β → ‖z‖ < 1 / 32 * refA ν β ∨ z ∈ nonEig D.linOp) ∧
        (∀ z : ℂ, 0 ≤ z.re → ‖z‖ = B * refA ν β → z ∈ nonEig D.linOp) ∧
        ∀ z : ℂ, ((‖z‖ = B * refA ν β ∧ 0 ≤ z.re) ∨ (‖z‖ ≤ B * refA ν β ∧ z.re = 0)) →
          ∀ h : HSpace (refA ν β),
            ‖SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h)‖ ≤
              C * refA ν β ^ d * ‖h‖ ∧
            R10.pairFormDomain D.ha
              (SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h)) ∧
            R10.y0Norm D.ha D.prof (Dyn.refP ν β) M
              (SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h)) ≤
              C * refA ν β ^ d * ‖h‖ ∧
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β)
              (SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h))‖ ≤
              C * refA ν β ^ d / Dyn.refP ν β * ‖h‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨B₁, C₁, d₁, β₁, hB₁, hC₁, hd₁, h1⟩ := burntransitionv4_rows_family canonColdFamily (ν := ν)
    (c_strip := 1 / 32) (Astar := 1) (ρ := 1 / 32) (M := M) (ω := ω) hν1 hν2 (by norm_num) le_rfl one_pos
    (by norm_num) le_rfl hM hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨B, hBdef⟩ : ∃ B, B = max 3 B₁ := ⟨_, rfl⟩
  have hB3 : 3 ≤ B := by rw [hBdef]; exact le_max_left _ _
  have hB1 : B₁ ≤ B := by rw [hBdef]; exact le_max_right _ _
  obtain ⟨C₂, d₂, β₂, hC₂, hd₂, h2⟩ := burncompactv4_rows_family canonColdFamily (ν := ν) (ρ := 1 / 32) (B := B)
    (γ := 1 / 1024) (M := M + 1) (ω := ω) hν1 hν2 (by linarith) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by linarith) hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₃, h3⟩ := hn.five
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have t5 : ∀ᶠ β in atTop, B ≤ refA ν β := by
    obtain ⟨β₅, h5⟩ := family_a_mu_large canonColdFamily B (μ₀ := 1) one_pos
    exact eventually_atTop.mpr ⟨β₅, fun β hβ => (h5 β hβ ν hνI).1⟩
  obtain ⟨β₅, h5⟩ := eventually_atTop.mp t5
  refine ⟨B, C₁ + C₂, max d₁ d₂, max (max β₁ β₂) (max β₃ (max β₄ β₅)), hB3, by linarith,
    le_max_of_le_left hd₁, fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have hfac := h4 β b4 ν hνI
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by
    have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
    linarith
  have hBa : B ≤ refA ν β := h5 β b5
  have hB0 : 0 < B := by linarith
  have hSp := (h3 β b3).2 D
  have hline : ∀ z : ℂ, z.re = 0 → z ∈ nonEig D.linOp := by
    intro z hz
    by_contra h6
    obtain ⟨i, hi⟩ := (hSp.spec z (by rw [hz]; linarith)).mp h6
    have h7 : lam i β = 0 := by rw [hi, Complex.ofReal_re] at hz; exact hz
    have := hSp.weak_neg; have := hSp.amp_pos; have := hSp.frame1_gt; have := hSp.frame12
    have := hSp.frame2_fast
    cases i <;> linarith
  obtain ⟨ha, Pr, R, Ps, hPs, projS, projA, hE, hμ, hF, HR, -, -, -, -, -, hS, -, -, -, -, -, -, hT⟩ := h1 β b1
  obtain ⟨ha', Pr', R', lS, lA, hE', hμ', hF', HR', hS', -, -, -, -, -, -, -, -, hC⟩ := h2 β b2
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  have hop' : D.linOp = coupledLin ha' hν1 hν2.le Pr'.Vm Pr'.Bm (Pr'.Cm hν0) (Pr'.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha' Pr' hE' hμ' hF' D
  have HR1 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hop]; exact HR
  have HR2 : IsResolventOn D.linOp (nonEig D.linOp) R' := by rw [hop']; exact HR'
  have hS1 : sphere (0 : ℂ) (1 / 32 * refA ν β) ⊆ nonEig D.linOp := by rw [hop]; exact hS
  have hr0 : 0 < 1 / 32 * refA ν β := by linarith
  have hbs : R10.burnSource (a := refA ν β) ν D.prof = R10.burnSource ν Pr :=
    burnSource_congr_profile ν (D.hE_eq.trans hE.symm)
  have hbs' : R10.burnSource (a := refA ν β) ν D.prof = R10.burnSource ν Pr' :=
    burnSource_congr_profile ν (D.hE_eq.trans hE'.symm)
  have hw' : ∀ x, 0 < x → profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have harc : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ = B * refA ν β → z ∈ nonEig D.linOp := by
    intro z hz0 hz
    have h6 := (hT z (by
      have : 0 ≤ 1 / 32 / 2 * refA ν β := by positivity
      show -(1 / 32 / 2 * refA ν β) ≤ z.re
      linarith) (by rw [hz]; exact mul_le_mul_of_nonneg_right hB1 ha0.le)
      (by
        rw [hz]
        show B * refA ν β ≤ 1 * refA ν β ^ 2
        rw [one_mul, sq]; exact mul_le_mul_of_nonneg_right hBa ha0.le)).1
    rw [hop]; exact h6
  refine ⟨hS1, fun z hz _ => Or.inr (hline z hz), harc, fun z hz h => ?_⟩
  -- the constants
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  have hpow1 : refA ν β ^ d₁ ≤ refA ν β ^ max d₁ d₂ := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
  have hpow2 : refA ν β ^ d₂ ≤ refA ν β ^ max d₁ d₂ := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  have p0 : 0 ≤ refA ν β ^ max d₁ d₂ := Real.rpow_nonneg ha0.le _
  have k1 : C₁ * refA ν β ^ d₁ ≤ (C₁ + C₂) * refA ν β ^ max d₁ d₂ :=
    mul_le_mul (by linarith) hpow1 (Real.rpow_nonneg ha0.le _) (by linarith)
  have k2 : C₂ * refA ν β ^ d₂ ≤ (C₁ + C₂) * refA ν β ^ max d₁ d₂ :=
    mul_le_mul (by linarith) hpow2 (Real.rpow_nonneg ha0.le _) (by linarith)
  have hP1 : 1 ≤ Dyn.refP ν β := by
    have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
    linarith
  rcases hz with ⟨hz, hz0⟩ | ⟨hz, hz0⟩
  · -- the arc
    have hzU := harc z hz0 hz
    have hz1 : 1 ≤ ‖z‖ := by rw [hz]; nlinarith
    obtain ⟨-, -, h7⟩ := hT z (by
      have : 0 ≤ 1 / 32 / 2 * refA ν β := by positivity
      show -(1 / 32 / 2 * refA ν β) ≤ z.re
      linarith) (by rw [hz]; exact mul_le_mul_of_nonneg_right hB1 ha0.le)
      (by
        rw [hz]
        show B * refA ν β ≤ 1 * refA ν β ^ 2
        rw [one_mul, sq]; exact mul_le_mul_of_nonneg_right hBa ha0.le)
    obtain ⟨-, ⟨g1, g2, g3, g4, -⟩, -⟩ := h7 0 (by norm_num) h
    have hval : SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h) =
        R z ((1 - rieszP R 0 (1 / 32 * refA ν β)) (R10.burnSource ν Pr h)) := by
      rw [reducedRes_congr D.hres HR1 hr0 hS1 (Or.inr hzU), hbs,
        SpecChain.reducedRes_eq_mul_Q HR1 hr0 hS1 ?_ hzU]
      · rfl
      · have hd : DifferentiableOn ℂ D.res (nonEig D.linOp) := D.hres_diff
        exact (hd.continuousOn.mono hS1).congr fun w hw => (D.hres.eq_of_isResolventOn HR1 (hS1 hw)).symm
    simp only [iteratedDeriv_zero, pow_zero, div_one] at g1 g2 g3 g4
    rw [hval]
    have hzr : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
    refine ⟨?_, g2, ?_, ?_⟩
    · refine le_trans (b := C₁ * refA ν β ^ d₁ * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) g1 ?_
      refine mul_le_mul_of_nonneg_right (le_trans ?_ k1) hh0
      exact mul_le_of_le_one_right (mul_nonneg hC₁.le (Real.rpow_nonneg ha0.le _)) hzr
    · refine (y0Norm_congr_profile D.ha (D.hE_eq.trans hE.symm) (Dyn.refP ν β) M _).trans_le ?_
      exact le_trans (b := C₁ * refA ν β ^ d₁ * ‖h‖) g3 (mul_le_mul_of_nonneg_right k1 hh0)
    · refine (le_of_eq (congrArg norm (pinX_congr D.ha ω (Dyn.refP ν β) hw' _))).trans ?_
      exact le_trans (b := C₁ * refA ν β ^ d₁ / Dyn.refP ν β * ‖h‖) g4
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right k1 hP0.le) hh0)
  · -- the segment
    have hzU := hline z hz0
    have hre : |z.re| ≤ 1 / 1024 * refA ν β := by rw [hz0, abs_zero]; linarith
    have h7 := hC z hre ((Complex.abs_im_le_norm z).trans hz) 0 (by norm_num) h
    obtain ⟨g1, g2, g3, g4, -⟩ := h7
    have hval : SpecChain.reducedRes D.res (1 / 32 * refA ν β) z (R10.burnSource ν D.prof h) =
        SpecChain.reducedRes R' (1 / 32 * refA ν β) z (R10.burnSource ν Pr' h) := by
      rw [reducedRes_congr D.hres HR2 hr0 hS1 (Or.inr hzU), hbs']
      rfl
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zero_sub, Real.rpow_zero, mul_one] at g1 g2 g3 g4
    rw [hval]
    have hzr : refA ν β ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    refine ⟨?_, g2, ?_, ?_⟩
    · refine le_trans (b := C₂ * refA ν β ^ d₂ * refA ν β ^ (-(1 / 2 : ℝ)) * ‖h‖) g1 ?_
      refine mul_le_mul_of_nonneg_right (le_trans ?_ k2) hh0
      exact mul_le_of_le_one_right (mul_nonneg hC₂ (Real.rpow_nonneg ha0.le _)) hzr
    · refine (y0Norm_congr_profile D.ha (D.hE_eq.trans hE'.symm) (Dyn.refP ν β) M _).trans_le ?_
      refine (y0Norm_mono_width D.ha Pr' hP1 (by linarith : M ≤ M + 1) g2).trans ?_
      exact le_trans (b := C₂ * refA ν β ^ d₂ * ‖h‖) g3 (mul_le_mul_of_nonneg_right k2 hh0)
    · refine (le_of_eq (congrArg norm (pinX_congr D.ha ω (Dyn.refP ν β) hw' _))).trans ?_
      exact le_trans (b := C₂ * refA ν β ^ d₂ / Dyn.refP ν β * ‖h‖) g4
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right k2 hP0.le) hh0)

/-- The reduced resolvent maps into the domain. -/
lemma reducedRes_mem {ν β a : ℝ} (D : ProfileCoupledData ν β a) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : sphere (0 : ℂ) r₀ ⊆ nonEig D.linOp) {z : ℂ} (hz : ‖z‖ < r₀ ∨ z ∈ nonEig D.linOp) (g : H2Space a) :
    SpecChain.reducedRes D.res r₀ z g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
  have hRc := D.hres_diff.continuousOn.mono hS
  by_cases h : ‖z‖ < r₀
  · obtain ⟨hY, -⟩ := cauchyRes_T D.hres hr₀ hS hRc (z := z) (by rw [dist_zero_right]; exact h) g
    unfold SpecChain.reducedRes; rw [ite_eq_left h]; exact hY
  · have hzU := hz.resolve_left h
    rw [SpecChain.reducedRes_eq_mul_Q D.hres hr₀ hS hRc hzU]
    exact D.hres.mem z hzU _

set_option maxHeartbeats 1600000 in
/-- **From functionals to the observation norms.** If every functional `Λ` which is bounded on
`ran (w₀ − 𝓛)⁻¹` and satisfies `|Λ(W(w))| ≤ K` for `w ∈ F` satisfies `c|Λ(V)| ≤ κK`, then the norm, the prepared
norm and the pin of `V` are controlled by those of `W(w)`, `w ∈ F`. -/
theorem obs_principle {ν β a : ℝ} (D : ProfileCoupledData ν β a) {ω : ℝ → ℝ} (hω : IsPinWeight ω) {w' : ℝ → ℝ}
    {P M c κ KN KY KP : ℝ} (hP : 0 < P) (hc : 0 ≤ c) (hκ : 0 ≤ κ) {w₀ : ℂ} (hw₀ : w₀ ∈ nonEig D.linOp)
    {F : Set ℂ} (hF : F.Nonempty) {W : ℂ → H2Space a} {V : H2Space a} (hV : R10.pairFormDomain D.ha V)
    (hK : ∀ z ∈ F, ‖W z‖ ≤ KN ∧ R10.pairFormDomain D.ha (W z) ∧ R10.y0Norm D.ha D.prof P M (W z) ≤ KY ∧
      ‖R10.pinX D.ha ω P w' (W z)‖ ≤ KP)
    (key : ∀ {Λ : H2Space a → ℂ} {ev : H2Space a →L[ℂ] ℂ} {K : ℝ}, (∀ h, Λ (D.res w₀ h) = ev h) →
      (∀ z ∈ F, ‖Λ (W z)‖ ≤ K) → c * ‖Λ V‖ ≤ κ * K) :
    c * ‖V‖ ≤ κ * KN ∧ c * R10.y0Norm D.ha D.prof P M V ≤ 2 * (κ * KY) ∧
      c * ‖R10.pinX D.ha ω P w' V‖ ≤ κ * KP := by
  have ha := D.ha
  have hν0 : 0 < ν := by linarith [D.hν1]
  obtain ⟨z₀, hz₀⟩ := hF
  have hKY0 : 0 ≤ KY := (R10.y0Norm_nonneg D.ha D.prof P M _).trans (hK _ hz₀).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- the norm
    obtain ⟨f, hf1, hf2⟩ := exists_dual_vector'' ℂ V
    have h1 := key (Λ := fun U => f U) (ev := f.comp (D.res w₀)) (K := KN) (fun h => rfl) (fun w hw => by
      refine (f.le_opNorm _).trans ?_
      calc ‖f‖ * ‖W w‖ ≤ 1 * ‖W w‖ := mul_le_mul_of_nonneg_right hf1 (norm_nonneg _)
        _ ≤ KN := by rw [one_mul]; exact (hK w hw).1)
    have h2 : ‖f V‖ = ‖V‖ := by rw [hf2]; simp
    beta_reduce at h1
    rwa [h2] at h1
  · -- the prepared norm: the strip supremum
    have hstrip : ∀ x ∈ R10.obsStrip P M, c * ‖ouRep D.ha V.1 x‖ ≤ κ * KY ∧
        c * ‖ouRep D.ha V.2 x‖ ≤ κ * KY := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      constructor
      · refine key (Λ := fun U => ouRep D.ha U.1 x)
          (ev := BurnRows.resEvalFst D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) D.hres
            hw₀ hx0) (fun h => rfl) (fun w hw => ?_)
        obtain ⟨-, k2, k3, -⟩ := hK w hw
        exact ((R10.norm_ouRep_fst_le_stripSup hP k2 hx).trans (R10.stripSup_le_y0Norm _ _ _ _ _)).trans k3
      · refine key (Λ := fun U => ouRep D.ha U.2 x)
          (ev := BurnRows.resEvalSnd D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) D.hres
            hw₀ hx0) (fun h => rfl) (fun w hw => ?_)
        obtain ⟨-, k2, k3, -⟩ := hK w hw
        exact ((R10.norm_ouRep_snd_le_stripSup hP k2 hx).trans (R10.stripSup_le_y0Norm _ _ _ _ _)).trans k3
    have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
    -- the weighted fuel norm
    have hfuel : c * (a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) V.1‖) ≤ κ * KY := by
      obtain ⟨L, hL⟩ : ∃ L : H2Space a →L[ℂ] HSpace a, L = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a).comp (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))) :=
        ⟨_, rfl⟩
      have hLn : ∀ U : H2Space a, ‖L U‖ = a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ := by
        intro U
        have e : L U = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 := by
          rw [hL]; rfl
        rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha4]
      obtain ⟨f, hf1, hf2⟩ := exists_dual_vector'' ℂ (L V)
      have h1 := key (Λ := fun U => f (L U)) (ev := (f.comp L).comp (D.res w₀)) (K := KY) (fun h => rfl)
        (fun w hw => by
          refine (f.le_opNorm _).trans ?_
          calc ‖f‖ * ‖L (W w)‖ ≤ 1 * ‖L (W w)‖ := mul_le_mul_of_nonneg_right hf1 (norm_nonneg _)
            _ ≤ KY := by
                rw [one_mul, hLn]
                exact (R10.weightedFuel_le_y0Norm D.ha D.prof P M _).trans (hK w hw).2.2.1)
      beta_reduce at h1
      have h2 : ‖f (L V)‖ = ‖L V‖ := by rw [hf2]; simp
      rw [h2, hLn] at h1
      exact h1
    -- assembly
    rcases hc.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · have h3 : R10.stripSup D.ha P M V ≤ κ * KY / c := by
        refine R10.stripSup_le (div_nonneg (mul_nonneg hκ hKY0) h0.le) fun x hx => ?_
        obtain ⟨s1, s2⟩ := hstrip x hx
        exact ⟨(le_div_iff₀' h0).mpr s1, (le_div_iff₀' h0).mpr s2⟩
      have h4 := (le_div_iff₀' h0).mp h3
      unfold R10.y0Norm
      rw [mul_add, two_mul]
      exact add_le_add h4 hfuel
  · -- the pin
    obtain ⟨Lp, hLp⟩ : ∃ Lp : H2Space a →L[ℂ] ℂ, Lp = R10.pinCLM a ω P w' hP hω.1.continuous hω.2.1 := ⟨_, rfl⟩
    have hpinL : ∀ {U : H2Space a}, R10.pairFormDomain D.ha U → R10.pinX D.ha ω P w' U = Lp U := by
      intro U hU
      rw [hLp]
      exact R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 hU.2
    have h1 := key (Λ := fun U => Lp U) (ev := Lp.comp (D.res w₀)) (K := KP) (fun h => rfl) (fun w hw => by
      obtain ⟨-, k2, -, k4⟩ := hK w hw
      show ‖Lp (W w)‖ ≤ KP
      rw [← hpinL k2]; exact k4)
    beta_reduce at h1
    rw [hpinL hV]; exact h1

/-- **The maximum principle for the observations of the reduced resolvent** on the half disc
`{|z| ≤ r, Re z ≥ 0}`. -/
theorem obs_halfDisc {ν β a : ℝ} (D : ProfileCoupledData ν β a) {ω : ℝ → ℝ} (hω : IsPinWeight ω) {w' : ℝ → ℝ}
    {P M r₀ r KN KY KP : ℝ} (hP : 0 < P) (hr₀ : 0 < r₀) (hr : 0 < r)
    (hS : sphere (0 : ℂ) r₀ ⊆ nonEig D.linOp) {p q : ℂ} (hpq : p ≠ q) (hp : p ∈ hd r) (hq : q ∈ hd r)
    {ρ₁ ρ₂ : ℝ} (hp' : SimplePole (nonEig D.linOp) D.res p ρ₁) (hq' : SimplePole (nonEig D.linOp) D.res q ρ₂)
    (hspec : ∀ z, ‖z‖ ≤ r → 0 ≤ z.re → z ≠ p → z ≠ q → ‖z‖ < r₀ ∨ z ∈ nonEig D.linOp) (g : H2Space a)
    (hK : ∀ z, ((‖z‖ = r ∧ 0 ≤ z.re) ∨ (‖z‖ ≤ r ∧ z.re = 0)) →
      ‖SpecChain.reducedRes D.res r₀ z g‖ ≤ KN ∧
      R10.pairFormDomain D.ha (SpecChain.reducedRes D.res r₀ z g) ∧
      R10.y0Norm D.ha D.prof P M (SpecChain.reducedRes D.res r₀ z g) ≤ KY ∧
      ‖R10.pinX D.ha ω P w' (SpecChain.reducedRes D.res r₀ z g)‖ ≤ KP)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hz0 : 0 ≤ z.re) (hzp : z ≠ p) (hzq : z ≠ q) :
    ‖z - p‖ * ‖z - q‖ * ‖SpecChain.reducedRes D.res r₀ z g‖ ≤ (2 * r) ^ 2 * KN ∧
    R10.pairFormDomain D.ha (SpecChain.reducedRes D.res r₀ z g) ∧
    ‖z - p‖ * ‖z - q‖ * R10.y0Norm D.ha D.prof P M (SpecChain.reducedRes D.res r₀ z g) ≤
      2 * ((2 * r) ^ 2 * KY) ∧
    ‖z - p‖ * ‖z - q‖ * ‖R10.pinX D.ha ω P w' (SpecChain.reducedRes D.res r₀ z g)‖ ≤ (2 * r) ^ 2 * KP := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∈ nonEig D.linOp := ⟨_, hS (circleMap_mem_sphere 0 hr₀.le 0)⟩
  have hV : R10.pairFormDomain D.ha (SpecChain.reducedRes D.res r₀ z g) :=
    R10.pairFormDomain.of_ouDomain (reducedRes_mem D hr₀ hS (hspec z hz hz0 hzp hzq) g)
  have hF : ({w : ℂ | (‖w‖ = r ∧ 0 ≤ w.re) ∨ (‖w‖ ≤ r ∧ w.re = 0)}).Nonempty :=
    ⟨((r : ℝ) : ℂ), Or.inl ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr], by
      rw [Complex.ofReal_re]; exact hr.le⟩⟩
  obtain ⟨h1, h2, h3⟩ := obs_principle D hω (w' := w') (M := M) (c := ‖z - p‖ * ‖z - q‖) (κ := (2 * r) ^ 2) hP
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _) hw₀ hF
    (W := fun w => SpecChain.reducedRes D.res r₀ w g) hV hK (fun {Λ ev K} hev hb =>
      reducedRes_halfDisc D.hres D.hres_open D.hres_diff D.hres_cpt hr₀ hr hS hpq hp hq hp' hq' hspec hw₀ hev g
        (fun w h1 h2 => hb w (Or.inl ⟨h1, h2⟩)) (fun w h1 h2 => hb w (Or.inr ⟨h1, h2⟩)) hz hz0 hzp hzq)
  exact ⟨h1, hV, h2, h3⟩

/-- **The observations of a contour integral of the resolvent.** -/
theorem obs_contour {ν β a : ℝ} (D : ProfileCoupledData ν β a) {ω : ℝ → ℝ} (hω : IsPinWeight ω) {w' : ℝ → ℝ}
    {P M r Φ KN KY KP : ℝ} (hP : 0 < P) (hr : 0 < r) {c : ℂ} (hS : sphere c r ⊆ nonEig D.linOp) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (sphere c r)) (hΦ : ∀ w ∈ sphere c r, ‖φ w‖ ≤ Φ) (g : H2Space a)
    (hK : ∀ z ∈ sphere c r, ‖D.res z g‖ ≤ KN ∧ R10.pairFormDomain D.ha (D.res z g) ∧
      R10.y0Norm D.ha D.prof P M (D.res z g) ≤ KY ∧ ‖R10.pinX D.ha ω P w' (D.res z g)‖ ≤ KP) :
    ‖((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ c r) g‖ ≤ r * Φ * KN ∧
    R10.pairFormDomain D.ha (((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ c r) g) ∧
    R10.y0Norm D.ha D.prof P M (((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ c r) g) ≤ 2 * (r * Φ * KY) ∧
    ‖R10.pinX D.ha ω P w' (((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ c r) g)‖ ≤ r * Φ * KP := by
  have hw₀s : circleMap c r 0 ∈ sphere c r := circleMap_mem_sphere c hr.le 0
  have hw₀ := hS hw₀s
  have hRc : ContinuousOn D.res (sphere c r) := D.hres_diff.continuousOn.mono hS
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ _ hw₀s)
  have hV : R10.pairFormDomain D.ha (((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ c r) g) := by
    rw [smul_apply]
    exact (R10.pairFormDomain.of_ouDomain (cInt_mem_T D.hres hr.le hw₀ hS hRc hφ g).1).smul _
  obtain ⟨h1, h2, h3⟩ := obs_principle D hω (w' := w') (M := M) (c := 1) (κ := r * Φ) hP zero_le_one
    (mul_nonneg hr.le hΦ0) hw₀ ⟨_, hw₀s⟩ (W := fun w => D.res w g) hV hK (fun {Λ ev K} hev hb => by
      have h := contour_observation_bound D.hres hr.le hS hRc hφ hw₀ Λ ev (fun h => (hev h).symm) g hb hΦ
      exact (one_mul _).trans_le (h.trans_eq (mul_assoc _ _ _).symm))
  rw [one_mul] at h1 h2 h3
  exact ⟨h1, hV, h2, h3⟩

/-! ### The frame eigenvalues as simple poles -/

/-- A simple eigenvalue (some circle about it carries a rank-one projection) which is isolated by the closed
disc of radius `ρ` is a simple pole with radius `ρ`. -/
lemma simplePole_of_circ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T (nonEig T) R)
    (hU : IsOpen (nonEig T)) (hRd : DifferentiableOn ℂ R (nonEig T)) (hcpt : ∀ z, IsCompactOperator (R z))
    {lam c : ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hdisc : ∀ z, dist z lam ≤ ρ → z ≠ lam → z ∈ nonEig T)
    (hn : lam ∉ nonEig T) (hr : 0 < r) (hS : sphere c r ⊆ nonEig T) (hd : dist lam c < r)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) :
    SimplePole (nonEig T) R lam ρ := by
  refine ⟨hρ, hdisc, ?_⟩
  have h1 := hn
  simp only [nonEig, mem_ofPred_eq, not_forall] at h1
  obtain ⟨u, hu, hu0⟩ := h1
  obtain ⟨ψ, h2, h3, -, h5, -⟩ := FimiSpec.exists_row_of_rank_one H hU hRd hcpt hr hS hd hrank hu0 hu
  have hS' : sphere lam ρ ⊆ nonEig T := fun w hw => hdisc w (mem_sphere.mp hw).le (by
    rintro rfl
    rw [mem_sphere, dist_self] at hw
    exact absurd hw hρ.ne)
  have h := finrank_rieszP_of_simple H hU hRd hcpt hρ hS' ({()} : Finset Unit) (lam := fun _ => lam)
    (fun _ _ _ _ _ => rfl) (fun _ _ => by rw [dist_self]; exact hρ)
    (fun v μ hv0 hv hμ => ⟨(), Finset.mem_singleton_self _, by
      by_contra hne'
      exact hv0 (hdisc μ hμ.le hne' v hv)⟩)
    (Φ := fun _ => u) (fun _ _ => hu) (fun _ _ v hv => ⟨ψ v, h5 v hv⟩)
    (Ψ := fun _ => ψ) (fun _ _ => h3) (fun _ _ => h2)
  rw [h, Finset.card_singleton]

/-- **The frame eigenvalues**: `|λ_j − ja| ≤ a/64`, `λ_f ≥ Ba`, and `λ_1, λ_2` are simple poles isolated by the
closed discs of radius `a/8`. -/
theorem frame_poles_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {lam : ModeIdx → ℝ → ℝ}
    (hn : NamedEigenvalues ν lam) (B : ℝ) : ∃ β₀ : ℝ, ∀ β ≥ β₀, 0 < refA ν β ∧
      |lam .frame1 β - refA ν β| ≤ refA ν β / 64 ∧ |lam .frame2 β - 2 * refA ν β| ≤ refA ν β / 64 ∧
      B * refA ν β ≤ lam .fast β ∧
      ∀ D : ProfileCoupledData ν β (refA ν β), SpectrumAt D (fun i => lam i β) ∧
        ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
          SimplePole (nonEig D.linOp) D.res (lam j β : ℂ) (refA ν β / 8) := by
  obtain ⟨Ω₁, hF⟩ := hn.fast
  obtain ⟨β₁, h1⟩ := hn.five
  have ht1 : Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) := by
    have := hn.frame.asymp 1 (by simp)
    simpa only [frameLam, ↓reduceIte, Nat.cast_one] using this
  have ht2 : Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) := by
    have := hn.frame.asymp 2 (by simp)
    have e : (2 : ℕ) ≠ 1 := by norm_num
    simpa only [frameLam, e, ↓reduceIte, Nat.cast_ofNat] using this
  obtain ⟨β₂, hβ₂⟩ := Metric.tendsto_atTop.mp ht1 (1 / 64) (by norm_num)
  obtain ⟨β₃, hβ₃⟩ := Metric.tendsto_atTop.mp ht2 (1 / 64) (by norm_num)
  obtain ⟨β₄, hβ₄⟩ := Metric.tendsto_atTop.mp hF.asymp (Ω₁ / 2) (by have := hF.pos; positivity)
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = max B 4 := ⟨_, rfl⟩
  have hBm4 : 4 ≤ Bm := by rw [hBm]; exact le_max_right _ _
  have hBmB : B ≤ Bm := by rw [hBm]; exact le_max_left _ _
  have hΩ := hF.pos
  obtain ⟨β₅, hβ₅⟩ := Metric.tendsto_atTop.mp (pow_div_scale hν 1) (Ω₁ / (2 * Bm)) (by positivity)
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ βa), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba ν hν
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have r1 : |lam .frame1 β - refA ν β| ≤ refA ν β / 64 := by
    have q := hβ₂ β b2
    rw [Real.dist_eq] at q
    have e : lam .frame1 β - refA ν β = (lam .frame1 β / refA ν β - 1) * refA ν β := by field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    calc _ ≤ 1 / 64 * refA ν β := mul_le_mul_of_nonneg_right q.le ha0.le
      _ = refA ν β / 64 := by ring
  have r2 : |lam .frame2 β - 2 * refA ν β| ≤ refA ν β / 64 := by
    have q := hβ₃ β b3
    rw [Real.dist_eq] at q
    have e : lam .frame2 β - 2 * refA ν β = (lam .frame2 β / refA ν β - 2) * refA ν β := by field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    calc _ ≤ 1 / 64 * refA ν β := mul_le_mul_of_nonneg_right q.le ha0.le
      _ = refA ν β / 64 := by ring
  have r3 : Bm * refA ν β ≤ lam .fast β := by
    have q := hβ₄ β b4
    rw [Real.dist_eq] at q
    have q2 := hβ₅ β b5
    rw [Real.dist_eq, sub_zero, pow_one, abs_of_pos (div_pos ha0 hP0)] at q2
    have q3 : Ω₁ / 2 ≤ lam .fast β / Dyn.refP ν β ^ 2 := by linarith [(abs_lt.mp q).1]
    have hP2 : 0 < Dyn.refP ν β ^ 2 := pow_pos hP0 2
    rw [le_div_iff₀ hP2] at q3
    rw [div_lt_iff₀ hP0] at q2
    have q4 : Bm * refA ν β ≤ Bm * (Ω₁ / (2 * Bm) * Dyn.refP ν β) :=
      mul_le_mul_of_nonneg_left q2.le (by linarith)
    have q5 : Bm * (Ω₁ / (2 * Bm) * Dyn.refP ν β) = Ω₁ / 2 * Dyn.refP ν β := by
      have : Bm ≠ 0 := by linarith
      field_simp
    have q6 : Ω₁ / 2 * Dyn.refP ν β ≤ Ω₁ / 2 * Dyn.refP ν β ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq]; exact le_mul_of_one_le_left hP0.le hP1
    linarith
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  refine ⟨ha0, r1, r2, (mul_le_mul_of_nonneg_right hBmB ha0.le).trans r3, fun D => ?_⟩
  have hSp := (h1 β b1).2 D
  refine ⟨hSp, fun j hj => ?_⟩
  have o1 := hSp.weak_neg
  have o2 := hSp.amp_pos
  have o3 := hSp.amp_lt
  have o4 := abs_lt.mp hSp.weak_lt
  have hf4 : 4 * refA ν β ≤ lam .fast β := (mul_le_mul_of_nonneg_right hBm4 ha0.le).trans r3
  have hljlo : 63 / 64 * refA ν β ≤ lam j β := by
    rcases hj with rfl | rfl <;> linarith [r1'.1, r2'.1]
  have hdr : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := fun x y => by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdisc : ∀ z, dist z (lam j β : ℂ) ≤ refA ν β / 8 → z ≠ (lam j β : ℂ) → z ∈ nonEig D.linOp := by
    intro z hz hzl
    by_contra hzn
    have hre : -(refA ν β / 32) ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z - (lam j β : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      rw [dist_eq_norm] at hz
      linarith [(abs_le.mp (h1.trans hz)).1]
    obtain ⟨i, hi⟩ := (hSp.spec z hre).mp hzn
    rw [hi, hdr] at hz
    have h2 := abs_le.mp hz
    have h3 : i ≠ j := fun h => hzl (by rw [hi, h])
    rcases hj with rfl | rfl
    · cases i <;> first | exact h3 rfl | linarith [h2.1, h2.2, r1'.1, r1'.2, r2'.1, r2'.2]
    · cases i <;> first | exact h3 rfl | linarith [h2.1, h2.2, r1'.1, r1'.2, r2'.1, r2'.2]
  obtain ⟨c, r, hr, hS, hd, hrank⟩ := hSp.circ j
  have hneg : (lam j β : ℂ) ∉ nonEig D.linOp :=
    (hSp.spec _ (by rw [Complex.ofReal_re]; linarith)).mpr ⟨j, rfl⟩
  exact simplePole_of_circ D.hres D.hres_open D.hres_diff D.hres_cpt (by positivity) hdisc hneg hr hS hd hrank

set_option maxHeartbeats 1600000 in
/-- **The burning resolvent on the circles about the frame eigenvalues**: for `|z − λ_j| = a/8`,
`V = (z − 𝓛)⁻¹(1 − Π)C_rh` satisfies `‖V‖_{X²} + ‖V‖_{Y₀} ≤ N(a)‖h‖_X`, `|ℓV| ≤ N(a)P⁻¹‖h‖_X`. -/
theorem burn_circle_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {lam : ModeIdx → ℝ → ℝ} (hn : NamedEigenvalues ν lam) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp ∧
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ z ∈ sphere (lam j β : ℂ) (refA ν β / 8),
        z ∈ nonEig D.linOp ∧ ∀ (h : HSpace (refA ν β)) (V : H2Space (refA ν β)),
          V = D.res z ((1 - rieszP D.res 0 (refA ν β / 32)) (R10.burnSource ν D.prof h)) →
          ‖V‖ ≤ C * refA ν β ^ d * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ C * refA ν β ^ d * ‖h‖ ∧
          ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤ C * refA ν β ^ d / Dyn.refP ν β * ‖h‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨B, C, d, β₁, hB, hC, hd, h1⟩ := burn_frontier_family hω hν1 hν2 hn hM
  obtain ⟨β₂, h2⟩ := frame_poles_family hνI hn (B + 1)
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨128 * B ^ 2 * C, d, max (max β₁ β₂) βa, by positivity, hd, fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨hS0, hline, harc, hfr⟩ := h1 β b1 D
  obtain ⟨ha0, r1, r2, r3, h3⟩ := h2 β b2
  obtain ⟨hSp, hpole⟩ := h3 D
  have hrad : 1 / 32 * refA ν β = refA ν β / 32 := by ring
  rw [hrad] at hS0 hline hfr
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have hr0 : 0 < refA ν β / 32 := by positivity
  have hBa : 0 < B * refA ν β := mul_pos (by linarith) ha0
  have hB3 : 3 * refA ν β ≤ B * refA ν β := mul_le_mul_of_nonneg_right hB ha0.le
  refine ⟨hS0, fun j hj z hz => ?_⟩
  have hzU : z ∈ nonEig D.linOp := (hpole j hj).sphere_sub hz
  refine ⟨hzU, fun h V hV => ?_⟩
  -- the half disc
  have hnr : ∀ x : ℝ, 0 < x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have l1 : 0 < lam .frame1 β := by linarith [r1'.1]
  have l2 : 0 < lam .frame2 β := by linarith [r2'.1]
  have hp : (lam .frame1 β : ℂ) ∈ HalfDisc.hd (B * refA ν β) := ⟨by rw [hnr _ l1]; linarith [r1'.2], by
    rw [Complex.ofReal_re]; exact l1⟩
  have hq : (lam .frame2 β : ℂ) ∈ HalfDisc.hd (B * refA ν β) := ⟨by rw [hnr _ l2]; linarith [r2'.2], by
    rw [Complex.ofReal_re]; exact l2⟩
  have hpq : (lam .frame1 β : ℂ) ≠ (lam .frame2 β : ℂ) := fun h => by
    have := Complex.ofReal_injective h; linarith [r1'.2, r2'.1]
  have hspec : ∀ w : ℂ, ‖w‖ ≤ B * refA ν β → 0 ≤ w.re → w ≠ (lam .frame1 β : ℂ) → w ≠ (lam .frame2 β : ℂ) →
      ‖w‖ < refA ν β / 32 ∨ w ∈ nonEig D.linOp := by
    intro w hw hw0 hw1 hw2
    by_cases hwn : w ∈ nonEig D.linOp
    · exact Or.inr hwn
    · left
      obtain ⟨i, hi⟩ := (hSp.spec w (by linarith)).mp hwn
      have o1 := hSp.weak_neg
      have o2 := hSp.amp_pos
      have o3 := hSp.amp_lt
      cases i
      · exfalso; rw [hi, Complex.ofReal_re] at hw0; linarith
      · rw [hi, hnr _ o2]; exact o3
      · exact absurd hi hw1
      · exact absurd hi hw2
      · exfalso
        have hf : 0 < lam .fast β := lt_of_lt_of_le (by nlinarith) r3
        rw [hi, hnr _ hf] at hw
        nlinarith
  -- the position of `z`
  have hzl : ‖z - (lam j β : ℂ)‖ = refA ν β / 8 := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have hre := Complex.abs_re_le_norm (z - (lam j β : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re, hzl] at hre
  have hre' := abs_le.mp hre
  have hljb : 63 / 64 * refA ν β ≤ lam j β ∧ lam j β ≤ 129 / 64 * refA ν β := by
    rcases hj with rfl | rfl <;> constructor <;> linarith [r1'.1, r1'.2, r2'.1, r2'.2]
  have hz0 : 0 ≤ z.re := by linarith [hre'.1, hljb.1]
  have hzB : ‖z‖ ≤ B * refA ν β := by
    have h4 := norm_add_le (z - (lam j β : ℂ)) (lam j β : ℂ)
    rw [sub_add_cancel, hzl, hnr _ (by linarith [hljb.1])] at h4
    linarith [hljb.2]
  have hsep : refA ν β ^ 2 / 16 ≤ ‖z - (lam .frame1 β : ℂ)‖ * ‖z - (lam .frame2 β : ℂ)‖ := by
    have h12 : ‖(lam .frame1 β : ℂ) - (lam .frame2 β : ℂ)‖ = lam .frame2 β - lam .frame1 β := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos]
      linarith [r1'.2, r2'.1]
    rcases hj with rfl | rfl
    · have h4 := norm_sub_norm_le ((lam .frame1 β : ℂ) - (lam .frame2 β : ℂ)) ((lam .frame1 β : ℂ) - z)
      have e : ((lam .frame1 β : ℂ) - (lam .frame2 β : ℂ)) - ((lam .frame1 β : ℂ) - z) = z - (lam .frame2 β : ℂ) := by
        ring
      rw [e, h12, norm_sub_rev (lam .frame1 β : ℂ) z, hzl] at h4
      rw [hzl]
      have h5 : refA ν β / 2 ≤ ‖z - (lam .frame2 β : ℂ)‖ := by linarith [r1'.2, r2'.1]
      calc refA ν β ^ 2 / 16 = refA ν β / 8 * (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
    · have h4 := norm_sub_norm_le ((lam .frame1 β : ℂ) - (lam .frame2 β : ℂ)) (z - (lam .frame2 β : ℂ))
      have e : ((lam .frame1 β : ℂ) - (lam .frame2 β : ℂ)) - (z - (lam .frame2 β : ℂ)) = (lam .frame1 β : ℂ) - z := by
        ring
      rw [e, h12, norm_sub_rev (lam .frame1 β : ℂ) z, hzl] at h4
      rw [hzl]
      have h5 : refA ν β / 2 ≤ ‖z - (lam .frame1 β : ℂ)‖ := by linarith [r1'.2, r2'.1]
      calc refA ν β ^ 2 / 16 = refA ν β / 2 * (refA ν β / 8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
  have hne : ∀ i : ModeIdx, (i = .frame1 ∨ i = .frame2) → z ≠ (lam i β : ℂ) := by
    intro i hi h
    obtain ⟨u, hu⟩ : ∃ u, u = ‖z - (lam .frame1 β : ℂ)‖ * ‖z - (lam .frame2 β : ℂ)‖ := ⟨_, rfl⟩
    have h0 : ‖z - (lam .frame1 β : ℂ)‖ * ‖z - (lam .frame2 β : ℂ)‖ = 0 := by
      rcases hi with rfl | rfl <;> rw [h, sub_self, norm_zero] <;> ring
    rw [h0] at hsep
    have : 0 < refA ν β ^ 2 / 16 := by positivity
    linarith
  obtain ⟨k1, k2, k3, k4⟩ := obs_halfDisc D hω (w' := profW' ν β) (P := Dyn.refP ν β) (M := M) hP0 hr0 hBa hS0 hpq
    hp hq (hpole _ (Or.inl rfl)) (hpole _ (Or.inr rfl)) hspec (R10.burnSource ν D.prof h)
    (fun w hw => hfr w hw h) hzB hz0 (hne _ (Or.inl rfl)) (hne _ (Or.inr rfl))
  have hVe : SpecChain.reducedRes D.res (refA ν β / 32) z (R10.burnSource ν D.prof h) = V := by
    rw [SpecChain.reducedRes_eq_mul_Q D.hres hr0 hS0 (D.hres_diff.continuousOn.mono hS0) hzU, hV]; rfl
  rw [hVe] at k1 k2 k3 k4
  -- division by the separation
  have hdiv : ∀ {x K : ℝ}, 0 ≤ x → ‖z - (lam .frame1 β : ℂ)‖ * ‖z - (lam .frame2 β : ℂ)‖ * x ≤
      2 * ((2 * (B * refA ν β)) ^ 2 * K) → x ≤ 128 * B ^ 2 * K := by
    intro x K hx h4
    have h5 : refA ν β ^ 2 / 16 * x ≤ 2 * ((2 * (B * refA ν β)) ^ 2 * K) :=
      (mul_le_mul_of_nonneg_right hsep hx).trans h4
    have h6 : 2 * ((2 * (B * refA ν β)) ^ 2 * K) = refA ν β ^ 2 / 16 * (128 * B ^ 2 * K) := by ring
    rw [h6] at h5
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hw : ∀ {y : ℝ}, 0 ≤ y → y ≤ 2 * y := fun hy => by linarith
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  have hq2 : 0 ≤ (2 * (B * refA ν β)) ^ 2 := sq_nonneg _
  have had : 0 ≤ refA ν β ^ d := Real.rpow_nonneg ha0.le _
  refine ⟨?_, k2, ?_, ?_⟩
  · refine (hdiv (norm_nonneg V) (k1.trans (hw ?_))).trans (le_of_eq (by ring))
    exact mul_nonneg hq2 (mul_nonneg (mul_nonneg hC had) hh0)
  · exact (hdiv (R10.y0Norm_nonneg _ _ _ _ _) k3).trans (le_of_eq (by ring))
  · refine (hdiv (norm_nonneg _) (k4.trans (hw ?_))).trans (le_of_eq (by ring))
    exact mul_nonneg hq2 (mul_nonneg (div_nonneg (mul_nonneg hC had) hP0.le) hh0)

end ThermoBlowup.HalfDisc
