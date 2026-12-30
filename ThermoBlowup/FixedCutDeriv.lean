/-
# Corollary `cutv3:global-C1`, I: differentiability of the fixed-cut matching zero

* `matchF_line`: the exact matching map of the cut `Ẑ = 6 log βh` is differentiable along every
  line `r ↦ (β₀ + r, y₀ + r v)` through an interior point of its box (all regional data are
  differentiable along curves: the cold data with the physical `β` moving, the middle and hot
  data along general curves of `(a, μ, λ, s)`, `Λ` jointly).
-/
import ThermoBlowup.MatchFLine
import ThermoBlowup.MatchParameter

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 64000000 in
/-- **The matching map of a fixed cut is differentiable along lines in `(β, y)`** through
interior points of its box. -/
theorem matchF_line (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y₀ : V5, |y₀.1 - 1| < 1 / 10 → |y₀.2.1| < 1 →
      |y₀.2.2.1 - innerC0| < 1 → |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1 →
      |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| < 1 →
      ∀ v : V5, ∃ D : V5,
        HasDerivAt (fun r => (matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • v)) D 0 := by
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨βC, hC⟩ := coldF_curve hF (2 * 10 ^ 4)
  obtain ⟨AΛ, hAΛ, hΛc⟩ := LambdaM_curve hF
  obtain ⟨Aμ, hAμ, hμc⟩ := ColdFamily.mu_curve hF
  refine ⟨max (max βI βH) (max βC (exp (AΛ + Aμ))), ?_⟩
  intro β₀ hβ₀ βh hβh hlogh ν hν y₀ hy1 hy2 hy3 hy4 hy5 v
  have hβI : βI ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβH : βH ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have hβC : βC ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβE : exp (AΛ + Aμ) ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have I := hI β₀ hβI βh hβh hlogh ν hν
  have H := hH β₀ hβH βh hβh hlogh ν hν
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hlogβ : AΛ + Aμ ≤ log β₀ := by
    rw [← log_exp (AΛ + Aμ)]; exact log_le_log (exp_pos _) hβE
  have hZh := S.Z_pos
  -- the line and its coordinates
  set yl : ℝ → V5 := fun r => y₀ + r • v with hyl
  have hyd : HasDerivAt yl v 0 := hasDerivAt_line y₀ v
  obtain ⟨d1, d2, d3, d4, d5⟩ := hasDerivAt_comp5 hyd
  have hyl0 : yl 0 = y₀ := by simp [hyl]
  -- the box at `r = 0`
  have hbox0 : y₀ ∈ (matchDataF K K' β₀ βh ν).box := by
    refine ⟨hy1.le, hy2.le, hy3.le, hy4.le, ?_⟩
    show |y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh| ≤ 1 / cutZ βh
    have e : y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh =
        (cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν) / cutZ βh := by field_simp
    rw [e, abs_div, abs_of_pos hZh]
    exact div_le_div_of_nonneg_right hy5.le hZh.le
  -- windows near `r = 0`
  have cont : ∀ (f : V5 → ℝ), Continuous f → ContinuousAt (fun r => f (yl r)) 0 := fun f hf =>
    hf.continuousAt.comp hyd.continuousAt
  have ev1 : ∀ᶠ r in 𝓝 (0 : ℝ), |(yl r).1 - 1| < 1 / 10 := by
    have := (cont (fun y => |y.1 - 1|) (by fun_prop)).eventually (eventually_lt_nhds
      (show |(yl 0).1 - 1| < 1 / 10 by rw [hyl0]; exact hy1))
    exact this
  have ev2 : ∀ᶠ r in 𝓝 (0 : ℝ), |(yl r).2.1| < 1 :=
    (cont (fun y => |y.2.1|) (by fun_prop)).eventually (eventually_lt_nhds
      (show |(yl 0).2.1| < 1 by rw [hyl0]; exact hy2))
  have ev3 : ∀ᶠ r in 𝓝 (0 : ℝ), |(yl r).2.2.1 - innerC0| < 1 :=
    (cont (fun y => |y.2.2.1 - innerC0|) (by fun_prop)).eventually (eventually_lt_nhds
      (show |(yl 0).2.2.1 - innerC0| < 1 by rw [hyl0]; exact hy3))
  have ev4 : ∀ᶠ r in 𝓝 (0 : ℝ), |(yl r).2.2.2.1 - mAc K K' β₀ ν| < 1 :=
    (cont (fun y => |y.2.2.2.1 - mAc K K' β₀ ν|) (by fun_prop)).eventually (eventually_lt_nhds
      (show |(yl 0).2.2.2.1 - mAc K K' β₀ ν| < 1 by rw [hyl0]; exact hy4))
  -- the hot parameters along the line
  set a : ℝ → ℝ := fun r => (yl r).2.2.2.1 with ha
  set z : ℝ → ℝ := fun r => (yl r).2.2.1 with hz
  set lam : ℝ → ℝ := fun r => (yl r).1 with hlam
  set s : ℝ → ℝ := fun r => (yl r).2.1 with hs
  set μ : ℝ → ℝ := fun r => mMu K ν (a r) (z r) with hμ
  have ha0 : y₀.2.2.2.1 ∈ Icc (mAc K K' β₀ ν - 1) (mAc K K' β₀ ν + 1) :=
    ⟨by linarith [(abs_lt.mp hy4).1], by linarith [(abs_lt.mp hy4).2]⟩
  have hac1 := S.hac₁
  have haΛ : AΛ ≤ a 0 := by
    show AΛ ≤ (yl 0).2.2.2.1
    rw [hyl0]; linarith [ha0.1, show 0 ≤ Aμ by linarith]
  have haμ : Aμ ≤ a 0 := by
    show Aμ ≤ (yl 0).2.2.2.1
    rw [hyl0]; linarith [ha0.1, show 0 ≤ AΛ by linarith]
  have hz01 : |z 0 - innerC0| ≤ 1 := by
    show |(yl 0).2.2.1 - innerC0| ≤ 1
    rw [hyl0]; exact hy3.le
  obtain ⟨μ', hμd, -⟩ := hμc ν hν innerC0 d4 d3 haμ hz01
  have hreg : ∀ᶠ r in 𝓝 (0 : ℝ), HotReg 1000 innerC0 βh ν (a r) (μ r) (lam r) (s r) := by
    filter_upwards [ev1, ev2, ev3, ev4] with r h1 h2 h3 h4
    have hawin : a r ∈ Icc (mAc K K' β₀ ν - 1) (mAc K K' β₀ ν + 1) :=
      ⟨by linarith [(abs_lt.mp h4).1], by linarith [(abs_lt.mp h4).2]⟩
    have hzwin : z r ∈ Icc (innerC0 - 1) (innerC0 + 1) :=
      ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h3).2]⟩
    have hmu := I.hμ _ hawin _ hzwin
    exact I.hotBox.reg hawin hmu.1 hmu.2
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩
  -- the middle data at `-Ẑ`
  obtain ⟨Φ, Φ₁, Θ, Θ₁, u1, u2, u3, u4, -⟩ := zoneAt_uderiv d4 hμd d1 d2 hreg
  have hmZ : -cutZ βh ∈ Icc (-cutZ βh) (cutZ βh) := ⟨le_rfl, by linarith⟩
  have z1 := (u1.hasDerivAt hmZ).differentiableAt
  have z2 := (u2.hasDerivAt hmZ).differentiableAt
  have z3 := (u3.hasDerivAt hmZ).differentiableAt
  have z4 := (u4.hasDerivAt hmZ).differentiableAt
  have hlam0 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < lam r := by
    filter_upwards [ev1] with r h; show 0 < (yl r).1; linarith [(abs_lt.mp h).1]
  have dlam := d1.differentiableAt
  have dlam0 : lam 0 ≠ 0 := (hlam0.self_of_nhds).ne'
  -- the cold data
  have hq0 : coldQ ν (a 0) (cutZ βh * (yl 0).2.2.2.2) < 2 * 10 ^ 4 / β₀ ^ 6 := by
    have h1 : coldQ ν (a 0) (cutZ βh * (yl 0).2.2.2.2) ≤ 10 ^ 4 / β₀ ^ 6 := by
      show coldQ ν (yl 0).2.2.2.1 (cutZ βh * (yl 0).2.2.2.2) ≤ _
      rw [hyl0]
      exact S.hq _ ha0 _ hy5.le
    have h2 : (10 : ℝ) ^ 4 / β₀ ^ 6 < 2 * 10 ^ 4 / β₀ ^ 6 :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hb0 6)
    linarith
  have hcut : |cutZ βh - cutZ (β₀ + 0)| < 1 := by
    rw [add_zero]
    have := S.cut_close
    linarith
  have hθd : HasDerivAt (fun r => cutZ βh * (yl r).2.2.2.2) (cutZ βh * v.2.2.2.2) 0 :=
    d5.const_mul _
  have hβd : HasDerivAt (fun r : ℝ => β₀ + r) 1 0 := (hasDerivAt_id 0).const_add β₀
  obtain ⟨⟨D₁, hD₁, -⟩, ⟨D₂, hD₂, -⟩, ⟨D₃, hD₃, -⟩, ⟨DG, hDG, -⟩⟩ :=
    hC βh ν hν (β := fun r => β₀ + r) (a := a) (z := z)
      (θ := fun r => cutZ βh * (yl r).2.2.2.2) hβd d4 d3 hθd (by simpa using hβC)
      hcut (by simpa [ha, hyl0] using hy4) (by simpa [hz, hyl0] using hy3)
      (by simpa using hq0)
  -- the centroid pieces at the cut `Ẑ`
  obtain ⟨DM, hDM⟩ := zMid_curve d4 hμd d1 d2 hreg
  obtain ⟨DH, hDH, -⟩ := hot_centroid_C1 d4 hμd d1 d2 hreg (hotSol_eventually hreg)
  -- `Λ` and `w_*`
  have hΛd := hΛc ν hν innerC0 hβd d4 d3 (by simpa using hb0) haΛ hz01
  have ha00 : 0 < a 0 := by linarith [hac1, S.hlog]
  have hwsd : DifferentiableAt ℝ (fun r => log (ν * Pstar (a r) ^ 2 / 2)) 0 := by
    have hP := (hasDerivAt_Pstar_curve d4 ha00).differentiableAt
    have hν0 : 0 < ν := by linarith [hν.1]
    exact ((hP.pow 2).const_mul ν |>.div_const 2).log
      (div_pos (mul_pos hν0 (pow_pos (Pstar_pos ha00) 2)) two_pos).ne'
  -- positivity at `r = 0` (from the matching hypotheses on the box)
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hbox0
  obtain ⟨hhh, -⟩ := H.hh_bounds hbox0
  obtain ⟨hf0, -⟩ := H.f0_bounds hbox0
  have hC0a := H.hC0a y₀ hbox0
  have hC0b := H.hC0b y₀ hbox0
  have hκ := H.κZ2
  have hκ0 := H.κ_nonneg
  have hZ := H.hZ
  set M₀ := matchDataF K K' β₀ βh ν with hM₀
  have hsm1 : M₀.C * M₀.ε ≤ 1 / 100 := by
    have : M₀.C * M₀.ε ≤ M₀.C * M₀.ε * M₀.Z ^ 2 := le_mul_of_one_le_right hκ0
      (one_le_pow₀ (by linarith))
    linarith
  have hsm2 : M₀.C * M₀.ε * M₀.Z ≤ 1 / 100 := by
    have : M₀.C * M₀.ε * M₀.Z ≤ M₀.C * M₀.ε * M₀.Z ^ 2 := by
      have h1 : M₀.Z ≤ M₀.Z ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left h1 hκ0
    linarith
  have he1 : |M₀.e1 y₀| ≤ 1 / 100 := by
    have := abs_nonneg (M₀.de y₀); have := abs_nonneg (M₀.R5 y₀); linarith
  have he2 : |M₀.e2 y₀| ≤ 1 / 100 := by
    have := abs_nonneg (M₀.l1 y₀); have := abs_nonneg (M₀.l2 y₀); have := abs_nonneg (M₀.l3 y₀)
    have := abs_nonneg (M₀.dEta y₀); linarith
  have hl2' : |M₀.l2 y₀| ≤ 1 / 100 := by
    have := abs_nonneg (M₀.l1 y₀); have := abs_nonneg (M₀.e2 y₀); have := abs_nonneg (M₀.l3 y₀)
    have := abs_nonneg (M₀.dEta y₀); linarith
  have hfzo : 0 < M₀.fzo y₀ := by
    show 0 < M₀.f0 y₀ + M₀.e1 y₀
    have := (abs_le.mp he1).1; linarith
  have huzo : 0 < M₀.uzo y₀ := by
    show 0 < -M₀.fzoEta y₀ / M₀.fzo y₀
    apply div_pos _ hfzo
    show 0 < -(-(y₀.1 * (1 + M₀.e2 y₀)))
    have := (abs_le.mp he2).1
    rw [neg_neg]; apply mul_pos (by linarith); linarith
  have hupo : 0 < M₀.upo y₀ := by
    show 0 < (1 + M₀.l2 y₀) / M₀.hh y₀
    apply div_pos _ (by linarith)
    have := (abs_le.mp hl2').1; linarith
  -- assemble
  have hdiff : DifferentiableAt ℝ (fun r => (matchDataF K K' (β₀ + r) βh ν).Gt (yl r)) 0 := by
    refine MatchInputs.Gt_differentiableAt (M := fun r => matchDataF K K' (β₀ + r) βh ν)
      (fun r => rfl) (fun r => rfl) hyd.differentiableAt
      hD₁.differentiableAt hD₂.differentiableAt hD₃.differentiableAt ?_ ?_ ?_ z4 ?_
      hΛd.differentiableAt hwsd ?_ ?_ ?_ ?_ ?_
    · -- `e₁`
      exact z1.sub ((differentiableAt_const _).add (dlam.mul ((differentiableAt_const _).add
        d2.differentiableAt)))
    · -- `e₂`
      exact (z2.neg.div dlam dlam0).sub_const 1
    · -- `d_e`
      exact z3.sub ((dlam.log dlam0).const_mul 2)
    · -- `R₅`
      have h1 := (hDG.differentiableAt.add hDM.differentiableAt).add hDH.differentiableAt
      exact h1.sub ((dlam.mul (d2.differentiableAt.sub_const _)).add_const _)
    · rw [hyl0]; linarith
    · rw [hyl0]; exact (by linarith : (0 : ℝ) < M₀.hh y₀)
    · rw [hyl0]; exact hfzo
    · rw [hyl0]; exact huzo
    · rw [hyl0]; simp only [add_zero]; exact hupo
  exact ⟨_, hdiff.hasDerivAt⟩

end ThermoBlowup
