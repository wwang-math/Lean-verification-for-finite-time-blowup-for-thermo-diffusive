/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `coldgradv5:strip` along the chart of the physical solution

The chart-level form of Lemma `coldgradv5:strip` ("the derivative trace follows from wider strip
values"): for an even nonnegative classical solution `(F, T)` and a chart trajectory of it
(`DynCold.ChartCtx`) satisfying the gauge `(H1)`, bounds `|u| + |v| ≤ N(a)Δ` for the raw
perturbations `u = rawZu`, `v = rawZv` on an outer logarithmic strip and
`|u_x| + |v_x| ≤ N(a₀)P₀Δ₀` there at the initial time give `|u_x| + |v_x| ≤ N(a)P_bΔ` on every
inner strip, uniformly down to the initial time (`coldgradv5_strip_chart`).

It is `coldgradv5_strip_family` (`ColdGradStrip.lean`) applied to the raw perturbations, whose
equations are `raw_equations_full` (`DynColdDepth.lean`).  The new ingredient is the joint
continuity of the raw perturbations on `[s₀, s₁] × [−2, 2]`, a region that contains every
logarithmic strip (`rawZ_continuousOn_strip`): the reference profile is jointly continuous in
`(β, x)` there because `w₀` is Lipschitz in `β` uniformly in `x` and `log f` is Lipschitz in `β`
uniformly on `|x| ≤ 2` (`refW_lipschitz_param_all`, `refF_log_lipschitz_param`, from (H6)).
-/
import ThermoBlowup.DynColdDepth
import ThermoBlowup.ColdGradStrip

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Joint continuity of the reference profile in `(β, x)` beyond the cold interval -/

/-- A family `g(b, x)` that is continuous in `x` and Lipschitz in the parameter `b` (uniformly
for `x ∈ S` and `b` in bounded sets) is jointly continuous along a continuous parameter curve. -/
lemma joint_continuousOn_of_param_lipschitz {g : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {s₀ s₁ β₂ : ℝ}
    {S : Set ℝ} {Lc : ℝ → ℝ} (hβc : ContinuousOn β (Icc s₀ s₁))
    (hβge : ∀ s ∈ Icc s₀ s₁, β₂ ≤ β s) (hx : ∀ b, β₂ ≤ b → Continuous (g b))
    (hLip : ∀ βhi : ℝ, ∀ b₁ ∈ Icc β₂ βhi, ∀ b₂ ∈ Icc β₂ βhi, ∀ x ∈ S,
      |g b₂ x - g b₁ x| ≤ Lc βhi * |b₂ - b₁|) :
    ContinuousOn (fun q : ℝ × ℝ => g (β q.1) q.2)
      {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ q.2 ∈ S} := by
  obtain ⟨βhi, hβhi⟩ : ∃ βhi, ∀ s ∈ Icc s₀ s₁, β s ≤ βhi := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hβc).bddAbove
    exact ⟨M, fun s hs => hM (mem_image_of_mem β hs)⟩
  rintro ⟨sp, xp⟩ ⟨hsp, hxp⟩
  set R : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ q.2 ∈ S} with hR
  have hxc : ContinuousWithinAt (fun q : ℝ × ℝ => g (β sp) q.2) R (sp, xp) :=
    ((hx (β sp) (hβge sp hsp)).comp continuous_snd).continuousWithinAt
  have hβt : Tendsto (fun q : ℝ × ℝ => β q.1) (𝓝[R] (sp, xp)) (𝓝 (β sp)) := by
    have h1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[R] (sp, xp)) (𝓝[Icc s₀ s₁] sp) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun q hq => hq.1)
    exact (hβc sp hsp).tendsto.comp h1
  have hbound : Tendsto (fun q : ℝ × ℝ => Lc βhi * |β q.1 - β sp|)
      (𝓝[R] (sp, xp)) (𝓝 0) := by
    have := ((hβt.sub_const (β sp)).abs).const_mul (Lc βhi)
    simpa using this
  have hz : Tendsto (fun q : ℝ × ℝ => g (β q.1) q.2 - g (β sp) q.2)
      (𝓝[R] (sp, xp)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    refine eventually_nhdsWithin_of_forall fun q hq => ?_
    rw [Real.norm_eq_abs]
    exact hLip βhi (β sp) ⟨hβge sp hsp, hβhi sp hsp⟩ (β q.1) ⟨hβge q.1 hq.1, hβhi q.1 hq.1⟩
      q.2 hq.2
  have hdiff : ContinuousWithinAt (fun q : ℝ × ℝ => g (β q.1) q.2 - g (β sp) q.2) R
      (sp, xp) := by
    show Tendsto _ _ _
    simpa using hz
  have := hdiff.add hxc
  exact this.congr (fun q _ => by simp) (by simp)

/-- The reference thermal profile is Lipschitz in the parameter `β`, uniformly in `x ∈ ℝ`. -/
lemma refW_lipschitz_param_all :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βhi : ℝ,
      ∀ b₁ ∈ Icc β₂ βhi, ∀ b₂ ∈ Icc β₂ βhi, ∀ x : ℝ,
      |refW canonK canonK' ν b₂ x - refW canonK canonK' ν b₁ x| ≤
        3900 * Real.log βhi * |b₂ - b₁| := by
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, hH6⟩ := profile_H6 canonColdFamily
  refine ⟨max (max β₂ β₆) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun ν hν βhi b₁ hb₁ b₂ hb₂ x => ?_⟩
  have key : ∀ b ∈ Icc (max (max β₂ β₆) 2) βhi,
      HasDerivWithinAt (fun β' => refW canonK canonK' ν β' x)
        (deriv (fun β' => refW canonK canonK' ν β' x) b) (Icc (max (max β₂ β₆) 2) βhi) b ∧
      ‖deriv (fun β' => refW canonK canonK' ν β' x) b‖ ≤ 3900 * Real.log βhi := by
    intro b hb
    have hb2 : β₂ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb.1
    have hb6 : β₆ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb.1
    have hCF := hfacts b hb2 ν hν
    obtain ⟨wd, fd, rd, d1, d2, d3, b1, bhot, bcold, b4⟩ := hH6 b hb6 ν hν |x| (abs_nonneg x)
    have hwd : HasDerivAt (fun β' => refW canonK canonK' ν β' x) wd b := d1
    have hb0 : 0 < b := by linarith [hCF.hβ]
    have hPb : (10 : ℝ) ^ 8 ≤ Pstar (famA canonK canonK' ν b) := hCF.hPb
    have hbw : |b * wd| ≤ 650 * Pstar (famA canonK canonK' ν b) := by
      rcases le_total |x| 1 with h | h
      · obtain ⟨c1, -⟩ := bcold h
        have hE : 0 < Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|) :=
          Real.exp_pos _
        have e : b * (Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|) * wd)
            = Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|) * (b * wd) := by
          ring
        rw [e, abs_mul, abs_of_pos hE] at c1
        have c2 : Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|) * |b * wd|
            ≤ Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|)
              * (650 * Pstar (famA canonK canonK' ν b)) := by
          have : 650 * Pstar (mZero canonK canonK' b ν).2.2.2.1
              * Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|)
              = Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|)
                * (650 * Pstar (famA canonK canonK' ν b)) := by
            show _ = _ * (650 * Pstar (mZero canonK canonK' b ν).2.2.2.1)
            ring
          linarith
        exact le_of_mul_le_mul_left c2 hE
      · obtain ⟨c1, -⟩ := bhot h
        linarith
    refine ⟨by rw [hwd.deriv]; exact hwd.hasDerivWithinAt, ?_⟩
    rw [hwd.deriv, Real.norm_eq_abs]
    have h1 : |b * wd| ≤ 650 * (2 * b * famA canonK canonK' ν b) :=
      hbw.trans (by linarith [hCF.hPβa])
    have h2 : famA canonK canonK' ν b ≤ 3 * Real.log βhi := by
      have := Real.log_le_log hb0 hb.2
      linarith [hCF.halog]
    rw [abs_mul, abs_of_pos hb0] at h1
    have h4 : b * famA canonK canonK' ν b ≤ b * (3 * Real.log βhi) :=
      mul_le_mul_of_nonneg_left h2 hb0.le
    have h3 : b * |wd| ≤ b * (3900 * Real.log βhi) := by linarith
    exact le_of_mul_le_mul_left h3 hb0
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun b hb => (key b hb).1)
    (fun b hb => (key b hb).2) (convex_Icc _ _) hb₁ hb₂
  simpa [Real.norm_eq_abs] using this

/-- The logarithm of the reference fuel profile is Lipschitz in the parameter `β`, uniformly on
`|x| ≤ 2`; the profile is positive. -/
lemma refF_log_lipschitz_param :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ b ≥ β₂, ∀ x : ℝ, 0 < refF canonK canonK' ν b x) ∧
      ∀ βhi : ℝ, ∀ b₁ ∈ Icc β₂ βhi, ∀ b₂ ∈ Icc β₂ βhi, ∀ x : ℝ, |x| ≤ 2 →
      |Real.log (refF canonK canonK' ν b₂ x) - Real.log (refF canonK canonK' ν b₁ x)| ≤
        10000 * (3 + 12 * Real.log βhi) * |b₂ - b₁| := by
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  have hpos : ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ b ≥ max (max β₂ β₆) (max (max βZ βA) 2), ∀ x : ℝ,
      0 < refF canonK canonK' ν b x := by
    intro ν hν b hb x
    have hbZ : βZ ≤ b :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hb
    have hbA : βA ≤ b :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hb
    obtain ⟨hy, hy0⟩ := hZ b hbZ ν hν
    exact (hA b hbA ν hν _ hy hy0).fpos |x| (abs_nonneg x)
  refine ⟨max (max β₂ β₆) (max (max βZ βA) 2),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun ν hν => ⟨hpos ν hν, fun βhi b₁ hb₁ b₂ hb₂ x hx => ?_⟩⟩
  have key : ∀ b ∈ Icc (max (max β₂ β₆) (max (max βZ βA) 2)) βhi,
      HasDerivWithinAt (fun β' => Real.log (refF canonK canonK' ν β' x))
        (deriv (fun β' => Real.log (refF canonK canonK' ν β' x)) b)
        (Icc (max (max β₂ β₆) (max (max βZ βA) 2)) βhi) b ∧
      ‖deriv (fun β' => Real.log (refF canonK canonK' ν β' x)) b‖
        ≤ 10000 * (3 + 12 * Real.log βhi) := by
    intro b hb
    have hb2 : β₂ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb.1
    have hb6 : β₆ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb.1
    have hCF := hfacts b hb2 ν hν
    obtain ⟨wd, fd, rd, d1, d2, d3, b1, bhot, bcold, b4⟩ := hH6 b hb6 ν hν |x| (abs_nonneg x)
    have hfd : HasDerivAt (fun β' => refF canonK canonK' ν β' x) fd b := d2
    have hf0 : 0 < refF canonK canonK' ν b x := hpos ν hν b hb.1 x
    have hlog := hfd.log hf0.ne'
    have hb1 : 1 < b := hCF.hβ
    have hb0 : 0 < b := by linarith
    refine ⟨by rw [hlog.deriv]; exact hlog.hasDerivWithinAt, ?_⟩
    rw [hlog.deriv, Real.norm_eq_abs, abs_div, abs_of_pos hf0, div_le_iff₀ hf0]
    -- the sharp bound
    have b4' : |b * fd| ≤ 10000 * (1 + cutZ (b * Real.exp (1 / 24)) +
        max 0 (innerC0 + Pstar (famA canonK canonK' ν b) * (|x| - 1))) *
          refF canonK canonK' ν b x := b4
    have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb1.le
    have hlogbhi : Real.log b ≤ Real.log βhi := Real.log_le_log hb0 hb.2
    have hcz : cutZ (b * Real.exp (1 / 24)) = 6 * Real.log b + 1 / 4 := by
      unfold cutZ
      rw [Real.log_mul hb0.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hc0 := innerC0_bounds
    have hPb0 : (0 : ℝ) ≤ Pstar (famA canonK canonK' ν b) := by linarith [hCF.hPb]
    have hmx : max 0 (innerC0 + Pstar (famA canonK canonK' ν b) * (|x| - 1))
        ≤ 1 + 6 * (b * Real.log b) := by
      apply max_le (by positivity)
      have h1 : Pstar (famA canonK canonK' ν b) * (|x| - 1)
          ≤ Pstar (famA canonK canonK' ν b) * 1 := mul_le_mul_of_nonneg_left (by linarith) hPb0
      have h2 : Pstar (famA canonK canonK' ν b) ≤ 2 * b * famA canonK canonK' ν b := hCF.hPβa
      have h3 : b * famA canonK canonK' ν b ≤ b * (3 * Real.log b) :=
        mul_le_mul_of_nonneg_left hCF.halog hb0.le
      linarith [hc0.2]
    rw [hcz] at b4'
    rw [abs_mul, abs_of_pos hb0] at b4'
    have h5 : b * |fd| ≤ b * (10000 * (3 + 12 * Real.log βhi) * refF canonK canonK' ν b x) := by
      refine b4'.trans ?_
      have h6 : 1 + (6 * Real.log b + 1 / 4) +
          max 0 (innerC0 + Pstar (famA canonK canonK' ν b) * (|x| - 1))
          ≤ b * (3 + 12 * Real.log βhi) := by
        have h7 : (3 : ℝ) ≤ b * 3 := by linarith
        have h8 : 6 * Real.log b ≤ b * (6 * Real.log βhi) := by
          have h9 : 1 * (6 * Real.log b) ≤ b * (6 * Real.log βhi) :=
            mul_le_mul hb1.le (by linarith) (by positivity) hb0.le
          linarith
        have h10 : 6 * (b * Real.log b) ≤ b * (6 * Real.log βhi) := by
          have := mul_le_mul_of_nonneg_left hlogbhi hb0.le
          linarith
        linarith
      have h11 := mul_le_mul_of_nonneg_right h6 hf0.le
      have h12 : 10000 * (1 + (6 * Real.log b + 1 / 4) +
          max 0 (innerC0 + Pstar (famA canonK canonK' ν b) * (|x| - 1))) *
            refF canonK canonK' ν b x
          = 10000 * ((1 + (6 * Real.log b + 1 / 4) +
            max 0 (innerC0 + Pstar (famA canonK canonK' ν b) * (|x| - 1))) *
              refF canonK canonK' ν b x) := by ring
      rw [h12]
      have h13 : b * (10000 * (3 + 12 * Real.log βhi) * refF canonK canonK' ν b x)
          = 10000 * (b * (3 + 12 * Real.log βhi) * refF canonK canonK' ν b x) := by ring
      rw [h13]
      linarith
    exact le_of_mul_le_mul_left h5 hb0
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun b hb => (key b hb).1)
    (fun b hb => (key b hb).2) (convex_Icc _ _) hb₁ hb₂
  simpa [Real.norm_eq_abs] using this

/-- Joint continuity of `(s, x) ↦ w_{0,β(s)}(x)` and `(s, x) ↦ f_{β(s)}(x)` on
`[s₀, s₁] × [−2, 2]` for a continuous `β ≥ β₂`. -/
lemma refWF_joint_continuousOn :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (β : ℝ → ℝ) (s₀ s₁ : ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₂ ≤ β s) →
      ContinuousOn (fun q : ℝ × ℝ => refW canonK canonK' ν (β q.1) q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} ∧
      ContinuousOn (fun q : ℝ × ℝ => refF canonK canonK' ν (β q.1) q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} := by
  obtain ⟨βL, hβL1, hLipW⟩ := refW_lipschitz_param_all
  obtain ⟨βF, hβF1, hLipF⟩ := refF_log_lipschitz_param
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨max (max βL βF) βS, lt_of_lt_of_le hβL1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν β s₀ s₁ hβc hβge => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hposF, hLipF'⟩ := hLipF ν hν
  have hbL : ∀ b, max (max βL βF) βS ≤ b → βL ≤ b := fun b hb =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbF : ∀ b, max (max βL βF) βS ≤ b → βF ≤ b := fun b hb =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbS : ∀ b, max (max βL βF) βS ≤ b → βS ≤ b := fun b hb => le_trans (le_max_right _ _) hb
  have hcW : ∀ b, max (max βL βF) βS ≤ b → Continuous (refW canonK canonK' ν b) := fun b hb =>
    continuous_iff_continuousAt.mpr fun z =>
      ((steady_even (hS b (hbS b hb) ν hν) hν0 z).2.2.1).continuousAt
  have hcF : ∀ b, max (max βL βF) βS ≤ b → Continuous (refF canonK canonK' ν b) := fun b hb =>
    continuous_iff_continuousAt.mpr fun z =>
      ((steady_even (hS b (hbS b hb) ν hν) hν0 z).1).continuousAt
  constructor
  · have h := joint_continuousOn_of_param_lipschitz (g := fun b x => refW canonK canonK' ν b x)
      (S := {x : ℝ | |x| ≤ 2}) (Lc := fun βhi => 3900 * Real.log βhi) hβc hβge hcW
      (fun βhi b₁ hb₁ b₂ hb₂ x _ => hLipW ν hν βhi b₁ ⟨hbL b₁ hb₁.1, hb₁.2⟩ b₂
        ⟨hbL b₂ hb₂.1, hb₂.2⟩ x)
    exact h
  · have h := joint_continuousOn_of_param_lipschitz
      (g := fun b x => Real.log (refF canonK canonK' ν b x))
      (S := {x : ℝ | |x| ≤ 2}) (Lc := fun βhi => 10000 * (3 + 12 * Real.log βhi)) hβc hβge
      (fun b hb => (hcF b hb).log fun x => (hposF b (hbF b hb) x).ne')
      (fun βhi b₁ hb₁ b₂ hb₂ x hx => hLipF' βhi b₁ ⟨hbF b₁ hb₁.1, hb₁.2⟩ b₂
        ⟨hbF b₂ hb₂.1, hb₂.2⟩ x hx)
    have h2 := h.rexp
    refine h2.congr fun q hq => ?_
    exact (Real.exp_log (hposF (β q.1) (hbF _ (hβge q.1 hq.1)) q.2)).symm

/-- **Joint continuity of the raw perturbations** of a chart trajectory on
`[s₀, s₁] × [−2, 2]` (a region containing every logarithmic strip), from the continuity of the
solution, of the chart parameters and of the reference profile in `(β, x)`. -/
lemma rawZ_continuousOn_strip {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s) → (∀ s ∈ Icc s₀ s₁, 0 < y.K s) →
      ContinuousOn (Function.uncurry fun s x => (y.state s).rawZu ν ρ F x)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} ∧
      ContinuousOn (Function.uncurry fun s x => (y.state s).rawZv ν ρ T x)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} := by
  obtain ⟨β₂, hβ₂1, hWF⟩ := refWF_joint_continuousOn
  refine ⟨β₂, hβ₂1, fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx hβge hK0 => ?_⟩
  set R : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} with hR
  have hfst : MapsTo (fun q : ℝ × ℝ => q.1) R (Icc s₀ s₁) := fun q hq => hq.1
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 < y.β s := fun s hs => lt_of_lt_of_le hβ₂1 (hβge s hs)
  have cβ : ContinuousOn (fun q : ℝ × ℝ => y.β q.1) R :=
    hctx.cont_β.comp continuous_fst.continuousOn hfst
  have cK : ContinuousOn (fun q : ℝ × ℝ => y.K q.1) R :=
    hctx.cont_K.comp continuous_fst.continuousOn hfst
  have ch : ContinuousOn (fun q : ℝ × ℝ => y.h q.1) R :=
    hctx.cont_h.comp continuous_fst.continuousOn hfst
  have cτ : ContinuousOn (fun q : ℝ × ℝ => y.τ q.1) R :=
    hctx.cont_τ.comp continuous_fst.continuousOn hfst
  have hratio0 : ∀ q ∈ R, 0 < y.β q.1 / ((ρ : ℝ) * y.K q.1) := fun q hq => by
    have h1 := hK0 q.1 hq.1
    have h2 := hβ1 q.1 hq.1
    have h3 : (0 : ℝ) < ρ := by linarith
    have h4 : 0 < y.β q.1 := by linarith
    positivity
  have cq : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / y.K q.1) R :=
    cβ.div cK fun q hq => (hK0 q.1 hq.1).ne'
  have cratio : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / ((ρ : ℝ) * y.K q.1)) R :=
    cβ.div (continuousOn_const.mul cK) fun q hq => by
      have h1 := hK0 q.1 hq.1
      have h3 : (0 : ℝ) < ρ := by linarith
      positivity
  have cΘ : ContinuousOn
      (fun q : ℝ × ℝ => (y.β q.1 / ((ρ : ℝ) * y.K q.1)) ^ (1 / ((ρ : ℝ) - 1))) R :=
    cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have cB : ContinuousOn (fun q : ℝ × ℝ => chartB ρ (y.β q.1) (y.K q.1)) R := by
    unfold chartB
    exact cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have clog : ContinuousOn (fun q : ℝ × ℝ => Real.log (y.β q.1)) R :=
    cβ.log fun q hq => by
      have := hβ1 q.1 hq.1
      linarith
  have cW : ContinuousOn (fun q : ℝ × ℝ => calW (y.β q.1)) R := by
    unfold calW
    exact (continuousOn_const.mul clog).add (continuousOn_const.mul (clog.log fun q hq =>
      (Real.log_pos (hβ1 q.1 hq.1)).ne'))
  have clam : ContinuousOn (fun q : ℝ × ℝ =>
      Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1)) R :=
    (((cW.sub cB).div_const 2).add ch).rexp
  have hpair : ContinuousOn (fun q : ℝ × ℝ => (y.τ q.1,
      Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    cτ.prodMk (clam.mul continuous_snd.continuousOn)
  have cT : ContinuousOn (fun q : ℝ × ℝ => T (y.τ q.1)
      (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    hctx.sol.cont_T.comp hpair fun q hq => ⟨hctx.τ_mem q.1 hq.1, mem_univ _⟩
  have cF : ContinuousOn (fun q : ℝ × ℝ => F (y.τ q.1)
      (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    hctx.sol.cont_F.comp hpair fun q hq => ⟨hctx.τ_mem q.1 hq.1, mem_univ _⟩
  obtain ⟨cprofW, cprofF⟩ := hWF ν hν y.β s₀ s₁ hctx.cont_β hβge
  have c2h : ContinuousOn (fun q : ℝ × ℝ => 2 * y.h q.1) R := continuousOn_const.mul ch
  constructor
  · have cqν : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / y.K q.1 * ν) R :=
      cq.mul continuousOn_const
    have hall := (cqν.mul cF).sub cprofF
    refine hall.congr fun q _ => ?_
    show (y.state q.1).rawZu ν ρ F q.2 = _
    rfl
  · have hall := ((cq.mul (cT.sub cΘ)).sub cprofW).add (cW.add c2h)
    refine hall.congr fun q _ => ?_
    show (y.state q.1).rawZv ν ρ T q.2 = _
    rfl

/-! ### Lemma `coldgradv5:strip` along the chart -/

set_option maxHeartbeats 3200000 in
/-- **Lemma `coldgradv5:strip` for the chart of the physical solution.** Let `(F, T)` be an even
nonnegative classical solution and `y` a chart trajectory of it on `[s₀, s₁]` (`ChartCtx`) which
satisfies the gauge `(H1)`, and let `0 < K_in < K_out`. If the raw perturbations satisfy
`|u| + |v| ≤ N_val(a)Δ` on the outer logarithmic strip `I_{K_out}(s)` for `s ∈ [s₀, s₁]` and
are differentiable on `I_{K_out}(s₀)` with `|u_x| + |v_x| ≤ N_init(a₀)P₀Δ₀` there, then
`|u_x| + |v_x| ≤ N_grad(a)P_bΔ` on the inner strip `I_{K_in}(s)` for all `s ∈ [s₀, s₁]`, with a
polynomial `N_grad` and a threshold `β_*` independent of the solution, of the trajectory and
of `s₀`, `s₁`. -/
theorem coldgradv5_strip_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nval Ninit : PosPoly) {Kin Kout : ℝ} (hKin : 0 < Kin) (hKK : Kin < Kout) :
    ∃ (Ngrad : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kout,
          |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
            Nval.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) Kout,
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ninit.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kin,
          |deriv ((y.state s).rawZu ν ρ F) x| + |deriv ((y.state s).rawZv ν ρ T) x| ≤
            Ngrad.eval ((y.state s).a ν) * (y.state s).P ν *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  set Cg := ∑ k ∈ Finset.range (Ng.deg + 1), Ng.coeff k with hCg
  set Cv := ∑ k ∈ Finset.range (Nval.deg + 1), Nval.coeff k with hCv
  set Ci := ∑ k ∈ Finset.range (Ninit.deg + 1), Ninit.coeff k with hCi
  set CM := ∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k with hCM
  have hM₀ : ∀ a : ℝ, 1 ≤ a → M₀.coeff 0 ≤ M₀.eval a ∧ M₀.eval a ≤ CM * a ^ M₀.deg :=
    fun a ha => ⟨M₀.eval_ge_const (by linarith), posPoly_eval_le M₀ ha⟩
  obtain ⟨C, hC0, D, β₀, hmain⟩ := coldgradv5_strip_family canonColdFamily hρ hν1 hν2.le
    (L := ν⁻¹) (mul_inv_cancel₀ hν0.ne') (Km := Kminus / 2) (Kp := Kplus) (by positivity)
    (by linarith) (Cg := Cg) (posPoly_sum_nonneg Ng) Ng.deg (M₀ := M₀.eval) (aM := 1)
    (cM := M₀.coeff 0) (CM := CM) M₀.pos_zero M₀.deg hM₀ hKin hKK (Cv := Cv)
    (posPoly_sum_nonneg Nval) Nval.deg (Ci := Ci) (posPoly_sum_nonneg Ninit) Ninit.deg
  obtain ⟨Ngrad, hNgrad⟩ := exists_posPoly_ge C D
  obtain ⟨β₁, hβ₁1, hraw⟩ := raw_equations_full hρ
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := max Kout 7) (le_max_right _ _)
  obtain ⟨βc, hβc1, hcont⟩ := rawZ_continuousOn_strip hρ
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  set β₃ := max (Real.exp 1) (8 * (ρ : ℝ) * Kplus) with hβ₃
  refine ⟨Ngrad, max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)), ?_, ?_⟩
  · exact lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 hval hinit
  -- the gauge, unpacked
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by
    have : (1 : ℝ) < max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)) :=
      lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)) ≤ y.β s :=
    fun s hs => hβs₀.trans (hmono s hs)
  have hβ0' : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβge s hs)
  have hβ1' : ∀ s ∈ Icc s₀ s₁, β₁ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβge s hs)
  have hβ2' : ∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβ3' : ∀ s ∈ Icc s₀ s₁, β₃ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβc' : ∀ s ∈ Icc s₀ s₁, βc ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβS' : ∀ s ∈ Icc s₀ s₁, βS ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβpos : ∀ s ∈ Icc s₀ s₁, 0 < y.β s := fun s hs => lt_of_lt_of_le hβ₀pos (hmono s hs)
  have hCF : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν (max Kout 7) (y.β s) :=
    fun s hs => hfacts (y.β s) (hβ2' s hs) ν hνI
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y.β s) := fun s hs => by
    have := (hCF s hs).ha
    show 1 ≤ famA canonK canonK' ν (y.β s)
    linarith
  have hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y.K s := fun s hs => by
    have := (hH s hs).1
    linarith
  have hP0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ Pstar (famA canonK canonK' ν (y.β s)) := fun s hs => by
    have := (hCF s hs).hPb
    linarith
  have hΔ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) :=
    fun s hs => mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s hs)))
      (Real.rpow_nonneg (hβpos s hs).le _)
  -- `2𝒲̇ ≤ pB`
  have hBW : ∀ s ∈ Icc s₀ s₁, 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) := by
    intro s hs
    have h3 := hβ3' s hs
    have he1 : Real.exp 1 ≤ y.β s := le_trans (le_max_left _ _) h3
    have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β s := le_trans (le_max_right _ _) h3
    have hβpos' : 0 < y.β s := lt_of_lt_of_le (Real.exp_pos 1) he1
    have hlog : 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    have hWd : calWdot (y.β s) ≤ 4 := by
      unfold calWdot
      have : 2 / Real.log (y.β s) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hKs := hK0 s hs
    have hKp := (hH s hs).2.1
    have hρKpos : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 hKs
    have hρK8 : 8 * ((ρ : ℝ) * y.K s) ≤ y.β s := by
      have := mul_le_mul_of_nonneg_left hKp hρ0.le
      linarith
    have hx8 : 8 ≤ y.β s / ((ρ : ℝ) * y.K s) := by
      rw [le_div_iff₀ hρKpos]; exact hρK8
    have hBge : y.β s / ((ρ : ℝ) * y.K s) ≤ chartB ρ (y.β s) (y.K s) := by
      unfold chartB
      exact Real.self_le_rpow_of_one_le (by linarith) hp1.le
    have hB8 : 8 ≤ chartB ρ (y.β s) (y.K s) := hx8.trans hBge
    nlinarith
  -- points of the outer strip have `|x| ≤ 2`
  have hstrip2 : ∀ s ∈ Icc s₀ s₁, ∀ x : ℝ, 0 ≤ x →
      |innerC0 + Pstar (famA canonK canonK' ν (y.β s)) * (x - 1)|
        ≤ Kout * Real.log (Pstar (famA canonK canonK' ν (y.β s))) → |x| ≤ 2 := by
    intro s hs x hx0 hx
    have cf := hCF s hs
    have hc0 := innerC0_bounds
    have h1 := cf.hζ0
    unfold coldZeta at h1
    have hP8 := cf.hPb
    have hlogP : 0 ≤ Real.log (Pstar (famA canonK canonK' ν (y.β s))) :=
      Real.log_nonneg (by linarith)
    have h2 : (max Kout 7 * Real.log (Pstar (famA canonK canonK' ν (y.β s))) + innerC0)
        / Pstar (famA canonK canonK' ν (y.β s)) ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h2
    have h3 : Kout * Real.log (Pstar (famA canonK canonK' ν (y.β s)))
        ≤ max Kout 7 * Real.log (Pstar (famA canonK canonK' ν (y.β s))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlogP
    have h4 := strip_x_near_one (c₀ := innerC0) (by rw [abs_le]; constructor <;> linarith) hP8
      (by linarith) hx
    rw [abs_of_nonneg hx0]
    have := (abs_le.mp h4).2
    linarith
  -- spatial differentiability at positive physical times
  have hdiffx : ∀ s ∈ Ioc s₀ s₁, ∀ x : ℝ,
      DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x := by
    intro s hs x
    have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    have hτ0 : 0 < y.τ s := tau_pos hctx s hs
    have hτ : y.τ s ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem s hsI).2⟩
    have hSP := hS (y.β s) (hβS' s hsI) ν hνI
    have hF2 : Differentiable ℝ (F (y.τ s)) :=
      (hctx.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
    have hT2 : Differentiable ℝ (T (y.τ s)) :=
      (hctx.sol.contDiffSpace_T _ hτ).differentiable (by norm_num)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state s).lam ρ * z) x :=
      differentiableAt_id.const_mul _
    constructor
    · have h1 : DifferentiableAt ℝ
          (fun z => (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * z)) x :=
        ((hF2 _).comp x hlin).const_mul _
      have h2 : DifferentiableAt ℝ (fun z => Dyn.profF ν (y.β s) z) x :=
        (steady_even hSP hν0 x).1.differentiableAt
      exact h1.sub h2
    · have h1 : DifferentiableAt ℝ
          (fun z => (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * z) - (y.state s).Theta ρ))
          x := (((hT2 _).comp x hlin).sub_const _).const_mul _
      have h2 : DifferentiableAt ℝ (fun z => profW ν (y.β s) z) x :=
        (steady_even hSP hν0 x).2.2.1.differentiableAt
      exact (h1.sub h2).add_const _
  obtain ⟨hcu, hcv⟩ := hcont ν hνI hctx hβc' hK0
  have hres := hmain s₀ s₁ y.β y.K y.h (fun s => (y.state s).b) (y.cVel ν)
    (fun s => (y.state s).speedE ν ρ) (fun s => (y.state s).rawZu ν ρ F)
    (fun s => (y.state s).rawZv ν ρ T) hs01 hctx.cont_β hβ0'
    (fun s hs => by
      have := hctx.dβ s hs
      rwa [show (y.state s).phiBeta ν ρ = (y.state s).speedE ν ρ * y.β s from mul_comm _ _]
        at this)
    (fun s hs => ⟨(hH s hs).1, (hH s hs).2.1⟩)
    (fun s hs => by
      refine ⟨(hH s hs).2.2.1, (hH s hs).2.2.2.1.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs))
        (Real.rpow_nonneg (hβpos s hs).le _))
    (fun s hs => by
      refine (hH s hs).2.2.2.2.trans ?_
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs)) (hΔ0 s hs))
    (hcu.mono fun q hq => ⟨hq.1, hstrip2 q.1 hq.1 q.2 hq.2.1 hq.2.2⟩)
    (hcv.mono fun q hq => ⟨hq.1, hstrip2 q.1 hq.1 q.2 hq.2.1 hq.2.2⟩)
    (fun s hs x hx0 hxs => by
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h
        obtain ⟨d1, d2, -⟩ := hinit x ⟨hx0, hxs⟩
        exact ⟨d1, d2⟩
      · exact hdiffx s ⟨h, hs.2⟩ x)
    (fun s hs x hx0 hxs => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨-, ⟨ux, uxx, hux, huxx, hus⟩, -⟩ := hraw ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI)
        hτ0 (hBW s hsI) x
      have hd1 : deriv ((y.state s).rawZu ν ρ F) =ᶠ[𝓝 x] ux := hux.mono fun z hz => hz.deriv
      have huxx' : HasDerivAt (deriv ((y.state s).rawZu ν ρ F)) uxx x :=
        huxx.congr_of_eventuallyEq hd1
      have hux0 : HasDerivAt ((y.state s).rawZu ν ρ F) (ux x) x := hux.self_of_nhds
      refine ⟨hus.differentiableAt, huxx'.differentiableAt, ?_⟩
      rw [hus.deriv, huxx'.deriv, hux0.deriv]
      have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
        show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
        ring
      have heps : (y.state s).eps ν ρ =
          (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * famMu canonK canonK' ν (y.β s) := by
        show (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) = _
        rw [hA]; rfl
      rw [heps]
      simp only [refA, refMu])
    (fun s hs x hx0 hxs => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨-, -, ⟨vx, vxx, hvx, hvxx, hvs⟩⟩ := hraw ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI)
        hτ0 (hBW s hsI) x
      have hd1 : deriv ((y.state s).rawZv ν ρ T) =ᶠ[𝓝 x] vx := hvx.mono fun z hz => hz.deriv
      have hvxx' : HasDerivAt (deriv ((y.state s).rawZv ν ρ T)) vxx x :=
        hvxx.congr_of_eventuallyEq hd1
      have hvx0 : HasDerivAt ((y.state s).rawZv ν ρ T) (vx x) x := hvx.self_of_nhds
      refine ⟨hvs.differentiableAt, hvxx'.differentiableAt, ?_⟩
      rw [hvs.deriv, hvxx'.deriv, hvx0.deriv]
      have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
        show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
        ring
      have heps : (y.state s).eps ν ρ =
          (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * famMu canonK canonK' ν (y.β s) := by
        show (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) = _
        rw [hA]; rfl
      rw [heps]
      simp only [refA])
    (fun s hs x hx0 hxs => by
      refine (hval s hs x ⟨hx0, hxs⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Nval (ha1 s hs)) (hΔ0 s hs))
    (fun x hx0 hxs => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      refine (hinit x ⟨hx0, hxs⟩).2.2.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (posPoly_eval_le Ninit (ha1 s₀ hs0)) (hP0 s₀ hs0))
        (hΔ0 s₀ hs0))
  -- conclusion
  intro s hs x hx
  refine (hres s hs x hx.1 hx.2).trans ?_
  have ha0 : (0 : ℝ) ≤ famA canonK canonK' ν (y.β s) := le_trans zero_le_one (ha1 s hs)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hNgrad _ ha0) (hP0 s hs)) (hΔ0 s hs)

end ThermoBlowup.DynCold
