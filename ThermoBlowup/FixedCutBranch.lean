/-
# Corollary `cutv3:global-C1`, II: the fixed-cut branch of matching zeros is differentiable

Fix a large `β₀` and the cut `Ẑ = 6 log βh`, `βh = β₀e^{1/24}` (so `Ẑ = 6 log β₀ + 1/4`). For
`β` near `β₀` the recut `ŷ(β)` of the matching zero of the standard cut is the matching zero of the
cut `Ẑ` at the physical `β` (`recut_zero`). The maps `G̃_β` of the cut `Ẑ` are uniformly
injective and Lipschitz on their boxes, which contain a fixed ball around `ŷ(β₀)`, and they are
differentiable along every line through `(β₀, ŷ(β₀))` (`matchF_line`); hence `β ↦ ŷ(β)` is
differentiable at `β₀` (`branch_hasDerivAt_of_lines`), and its velocity `v` makes the line
derivative of `G̃` vanish (`fixedCut_branch`).
-/
import ThermoBlowup.FixedCutDeriv

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The matching zero of the standard cut** (the unique zero in the box, for large `β`). -/
noncomputable def mZero (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : V5 := by
  classical
  exact if h : ∃ y, y ∈ (matchData K K' β ν).box ∧ (matchData K K' β ν).Gt y = 0 then
    Classical.choose h else 0

lemma mZero_spec (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      mZero K K' β ν ∈ (matchData K K' β ν).box ∧ (matchData K K' β ν).Gt (mZero K K' β ν) = 0 := by
  obtain ⟨βM, hM⟩ := input_matching hF
  refine ⟨βM, fun β hβ ν hν => ?_⟩
  obtain ⟨⟨y, hy, -⟩, -⟩ := hM β hβ ν hν
  have h : ∃ y, y ∈ (matchData K K' β ν).box ∧ (matchData K K' β ν).Gt y = 0 := ⟨y, hy⟩
  unfold mZero
  rw [dif_pos h]
  exact Classical.choose_spec h

set_option maxHeartbeats 16000000 in
/-- **The margins of the recut parameters** in the box of the cut `Ẑ`. -/
theorem recut_margins (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, β < βh → log βh ≤ log β + 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      |(rcY K K' β βh ν y).1 - 1| ≤ 1 / (10 * cutZ βh) ∧ |(rcY K K' β βh ν y).2.1| ≤ 1 / 4 ∧
      |(rcY K K' β βh ν y).2.2.1 - innerC0| ≤ 1 / 100 ∧
      |(rcY K K' β βh ν y).2.2.2.1 - mAc K K' β ν| ≤ 1 / 100 ∧
      |cutZ βh * (rcY K K' β βh ν y).2.2.2.2 - mThcF K K' β βh ν| ≤
        cutZ βh - cutZ β + 1 / 50 := by
  obtain ⟨βR, hRF⟩ := rel_facts hF
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  refine ⟨max (max βR βM) (max βI βE), ?_⟩
  intro β hβ βh hββh hlog ν hν y hy hG
  have hβR : βR ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨F, G⟩ := hRF β hβR ν hν y hy hG
  have I := hI β hβI ν hν
  have hb := F.hβ
  have hlogβ : log β < log βh := Real.log_lt_log hb hββh
  have hd0 : 0 < cutZ βh - cutZ β := by unfold cutZ; linarith
  have hd1 : cutZ βh - cutZ β ≤ 1 / 2 := by unfold cutZ; linarith
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  obtain ⟨-, haw, hzw, hq, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hC, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
  obtain ⟨-, hest, -, -⟩ := hM β hβM ν hν
  have hest' : |y.1 - 1| + |y.2.2.2.1 - mAc K K' β ν| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) :=
    (hest y hy hG).1
  have hθ' : |y.2.1| + |y.2.2.1 - innerC0| + |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤
      30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := (hest y hy hG).2
  have hθ : |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
    have := abs_nonneg y.2.1; have := abs_nonneg (y.2.2.1 - innerC0); linarith
  obtain ⟨-, -, hlamZ⟩ := F.recut_lam G hd0 hd1
  have hs := F.recut_s G hd0 hd1
  obtain ⟨-, hθ2, -⟩ := F.recut_theta hC hθ hd0 hd1
  have ht := F.eps_tiny
  have hε0 := F.hε0
  have hZh : 0 < cutZ βh := by linarith [F.Z_ge]
  refine ⟨?_, hs, ?_, ?_, ?_⟩
  · show |rcLam K K' β βh ν y - 1| ≤ 1 / (10 * cutZ βh)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · show |y.2.2.1 - innerC0| ≤ 1 / 100
    have := abs_nonneg y.2.1
    have := abs_nonneg (cutZ β * y.2.2.2.2 - mThc K K' β ν)
    linarith
  · show |y.2.2.2.1 - mAc K K' β ν| ≤ 1 / 100
    have := abs_nonneg (y.1 - 1)
    linarith
  · have e : cutZ βh * (rcY K K' β βh ν y).2.2.2.2 = asmW K K' β ν y (rcEll βh y) := by
      show cutZ βh * (asmW K K' β ν y (rcEll βh y) / cutZ βh) = _
      field_simp
    rw [e]
    exact hθ2

/-- **The velocity of the branch is controlled by line derivatives**: if `G_β` is
`c`-injective near the branch, then for every direction `v`, `‖ẏ(β₀) - v‖ ≤ c‖D(v)‖`, where
`D(v)` is the derivative of `G` along the line `r ↦ (β₀ + r, y(β₀) + rv)`. -/
theorem branch_velocity_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} {yb : ℝ → E} {S : ℝ → Set E} {β₀ ρ c : ℝ} {vs v D : E}
    (hρ : 0 < ρ)
    (hzero : ∀ᶠ β in 𝓝 β₀, G β (yb β) = 0)
    (hS : ∀ᶠ β in 𝓝 β₀, yb β ∈ S β ∧ closedBall (yb β₀) ρ ⊆ S β)
    (hinj : ∀ᶠ β in 𝓝 β₀, ∀ y ∈ S β, ∀ y' ∈ S β, dist y y' ≤ c * dist (G β y) (G β y'))
    (hyb : HasDerivAt yb vs β₀)
    (hD : HasDerivAt (fun r => G (β₀ + r) (yb β₀ + r • v)) D 0) :
    ‖vs - v‖ ≤ c * ‖D‖ := by
  have ht : Tendsto (fun r : ℝ => β₀ + r) (𝓝 0) (𝓝 β₀) :=
    (show Continuous (fun r : ℝ => β₀ + r) by fun_prop).tendsto' 0 β₀ (by simp)
  have hall := ht.eventually (hzero.and (hS.and hinj))
  have hball : ∀ᶠ r in 𝓝 (0 : ℝ), yb β₀ + r • v ∈ closedBall (yb β₀) ρ := by
    have h : Tendsto (fun r : ℝ => yb β₀ + r • v) (𝓝 0) (𝓝 (yb β₀)) :=
      (show Continuous (fun r : ℝ => yb β₀ + r • v) by fun_prop).tendsto' 0 (yb β₀) (by simp)
    exact h.eventually (closedBall_mem_nhds _ hρ)
  have key : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ‖r⁻¹ • (yb (β₀ + r) - yb β₀) - v‖ ≤ c * ‖r⁻¹ • G (β₀ + r) (yb β₀ + r • v)‖ := by
    filter_upwards [nhdsWithin_le_nhds (hall.and hball), self_mem_nhdsWithin] with r hr hr0
    obtain ⟨⟨h0, ⟨hyS, hBS⟩, hinj'⟩, hb⟩ := hr
    have hr0' : r ≠ 0 := hr0
    have hmem : yb β₀ + r • v ∈ S (β₀ + r) := hBS hb
    have e1 : r⁻¹ • (yb (β₀ + r) - yb β₀) - v = r⁻¹ • (yb (β₀ + r) - (yb β₀ + r • v)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr0', one_smul]
      abel
    have hn : ∀ x : E, ‖r⁻¹ • x‖ = |r|⁻¹ * ‖x‖ := fun x => by
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hpos : 0 < |r|⁻¹ := inv_pos.mpr (abs_pos.mpr hr0')
    have d1 := hinj' _ hyS _ hmem
    rw [h0, dist_zero_left] at d1
    rw [e1, hn, hn, ← dist_eq_norm]
    calc |r|⁻¹ * dist (yb (β₀ + r)) (yb β₀ + r • v)
        ≤ |r|⁻¹ * (c * ‖G (β₀ + r) (yb β₀ + r • v)‖) := mul_le_mul_of_nonneg_left d1 hpos.le
      _ = c * (|r|⁻¹ * ‖G (β₀ + r) (yb β₀ + r • v)‖) := by ring
  have hG0 : G (β₀ + 0) (yb β₀ + (0 : ℝ) • v) = 0 := by simpa using hzero.self_of_nhds
  have hslope : Tendsto (fun r => r⁻¹ • G (β₀ + r) (yb β₀ + r • v)) (𝓝[≠] 0) (𝓝 D) := by
    have h' := hasDerivAt_iff_tendsto_slope_zero.mp hD
    simp only [zero_add, hG0, sub_zero] at h'
    simpa using h'
  have hq : Tendsto (fun r : ℝ => r⁻¹ • (yb (β₀ + r) - yb β₀)) (𝓝[≠] 0) (𝓝 vs) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hyb
  exact le_of_tendsto_of_tendsto ((hq.sub_const v).norm) (hslope.norm.const_mul c) key

/-- `log (β e^{1/24}) = log β + 1/24`. -/
lemma log_shift24 {β : ℝ} (hb : 0 < β) : log (β * exp (1 / 24)) = log β + 1 / 24 := by
  rw [Real.log_mul hb.ne' (exp_pos _).ne', Real.log_exp]

/-- `log (β e^κ) = log β + κ`. -/
lemma log_shiftK {β κ : ℝ} (hb : 0 < β) : log (β * exp κ) = log β + κ := by
  rw [Real.log_mul hb.ne' (exp_pos _).ne', Real.log_exp]

set_option maxHeartbeats 16000000 in
/-- **The fixed-cut branch is differentiable** (the core of Corollary `cutv3:global-C1`). For
`β₀` large and the cut `Ẑ = 6 log βh`, `βh = β₀e^κ`, `κ ∈ [1/48, 1/24]`, the recut matching zero
`β ↦ ŷ(β) = rcY(β, βh, ν, y(β))` is differentiable at `β₀`, and its velocity `v` annihilates the
line derivative of the matching map of the cut `Ẑ` at `(β₀, ŷ(β₀))`. -/
theorem fixedCut_branchK (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ κc ∈ Icc (1 / 48 : ℝ) (1 / 24), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ v : V5,
      HasDerivAt (fun β => rcY K K' β (β₀ * exp κc) ν (mZero K K' β ν)) v β₀ ∧
      HasDerivAt (fun r => (matchDataF K K' (β₀ + r) (β₀ * exp κc) ν).Gt
        (rcY K K' β₀ (β₀ * exp κc) ν (mZero K K' β₀ ν) + r • v)) 0 0 ∧
      ∀ u D : V5, HasDerivAt (fun r => (matchDataF K K' (β₀ + r) (β₀ * exp κc) ν).Gt
        (rcY K K' β₀ (β₀ * exp κc) ν (mZero K K' β₀ ν) + r • u)) D 0 →
        ‖v - u‖ ≤ 10 * ‖D‖ := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := recut_zero hF
  obtain ⟨βG, hG⟩ := recut_margins hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨βL, hL⟩ := matchF_line hF
  obtain ⟨βA, hA100, hA1, hroot⟩ := hF.coldA_spec
  set B := max (max (max βZ βR) (max βG βH)) (max βL βA) with hB
  refine ⟨B + 3, fun β₀ hβ₀ κc hκc ν hν => ?_⟩
  have hκ1 : 1 / 48 ≤ κc := hκc.1
  have hκ2 : κc ≤ 1 / 24 := hκc.2
  have hm1 := le_max_left (max (max βZ βR) (max βG βH)) (max βL βA)
  have hm2 := le_max_right (max (max βZ βR) (max βG βH)) (max βL βA)
  have hZ' : βZ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have hR' : βR ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have hG' : βG ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hH' : βH ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have hL' : βL ≤ B := le_trans (le_max_left _ _) hm2
  have hA' : βA ≤ B := le_trans (le_max_right _ _) hm2
  have hb0 : 0 < β₀ := by linarith
  set βh := β₀ * exp κc with hβh
  have hβh0 : 0 < βh := mul_pos hb0 (exp_pos _)
  have hlogh : log βh = log β₀ + κc := log_shiftK hb0
  have hlt : β₀ < βh := by
    have : (1 : ℝ) < exp κc := by
      have := Real.add_one_le_exp κc; linarith
    rw [hβh]; nlinarith
  set βl := β₀ * exp (-(1 / 24)) with hβl
  have hβl0 : 0 < βl := mul_pos hb0 (exp_pos _)
  have hlogl : log βl = log β₀ - 1 / 24 := by
    rw [hβl, Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]; ring
  have hlt' : βl < β₀ := by
    have : exp (-(1 / 24)) < (1 : ℝ) := by
      have := Real.exp_lt_exp.mpr (show (-(1 / 24) : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    rw [hβl]; nlinarith
  -- the neighbourhood of `β₀`
  have ev : ∀ᶠ β in 𝓝 β₀, β₀ - 1 < β ∧ β < βh ∧ βl < β :=
    (eventually_gt_nhds (by linarith : β₀ - 1 < β₀)).and
      ((eventually_lt_nhds hlt).and (eventually_gt_nhds hlt'))
  have hcond : ∀ β, β₀ - 1 < β → β < βh → βl < β →
      B ≤ β ∧ 0 < β ∧ log βh ≤ log β + 1 / 12 ∧ |log βh - log β| ≤ 1 / 12 := by
    intro β h1 h2 h3
    have hb : 0 < β := by linarith
    have hl1 : log βl < log β := Real.log_lt_log hβl0 h3
    have hl2 : log β < log βh := Real.log_lt_log hb h2
    refine ⟨by linarith, hb, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- the zero and its recut, for `β` near `β₀`
  have hzspec : ∀ β, B ≤ β → mZero K K' β ν ∈ (matchData K K' β ν).box ∧
      (matchData K K' β ν).Gt (mZero K K' β ν) = 0 := fun β hβ => hZ β (hZ'.trans hβ) ν hν
  have hrc : ∀ β, β₀ - 1 < β → β < βh → βl < β →
      rcY K K' β βh ν (mZero K K' β ν) ∈ (matchDataF K K' β βh ν).box ∧
      (matchDataF K K' β βh ν).Gt (rcY K K' β βh ν (mZero K K' β ν)) = 0 := by
    intro β h1 h2 h3
    obtain ⟨hBβ, -, hlog, -⟩ := hcond β h1 h2 h3
    obtain ⟨hy, hy0⟩ := hzspec β hBβ
    obtain ⟨r1, r2, -⟩ := hR β (hR'.trans hBβ) βh h2 hlog ν hν _ hy hy0
    exact ⟨r1, r2⟩
  -- the margins at `β₀`
  set y₀ := rcY K K' β₀ βh ν (mZero K K' β₀ ν) with hy₀
  have hB0 : B ≤ β₀ := by linarith
  obtain ⟨hy, hy0⟩ := hzspec β₀ hB0
  have hlog0 : log βh ≤ log β₀ + 1 / 12 := by linarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG β₀ (hG'.trans hB0) βh hlt hlog0 ν hν _ hy hy0
  have hZd : cutZ βh - cutZ β₀ ≤ 1 / 4 := by unfold cutZ; rw [hlogh]; linarith
  have hZh : 3 ≤ cutZ βh := by
    have h1 : 1 / 2 < log β₀ := by
      have : exp (1 / 2 : ℝ) < β₀ := by
        have := Real.exp_one_lt_d9
        have h2 : exp (1 / 2 : ℝ) < exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        have h3 : (4 : ℝ) < β₀ := by linarith [hA1]
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (exp_pos _) this
    unfold cutZ; rw [hlogh]; linarith
  have hZh0 : 0 < cutZ βh := by linarith
  replace g5 := g5.trans (show cutZ βh - cutZ β₀ + 1 / 50 ≤ 1 / 4 + 1 / 50 by linarith)
  -- continuity of `a_c` and `θ_c` in `β`
  obtain ⟨-, hacr, -, -, -, ⟨D, hD, -⟩, -⟩ := hroot ν hν innerC0 β₀ (by linarith)
  have cac : ContinuousAt (fun β => mAc K K' β ν) β₀ := hD.continuousAt
  have hac0 : 0 < mAc K K' β₀ ν := by
    have : mAc K K' β₀ ν = acRoot K K' ν innerC0 (coldA K K') β₀ := rfl
    linarith
  have hP0 : 0 < Pstar (mAc K K' β₀ ν) := Pstar_pos hac0
  have hν0 : 0 < ν := by linarith [hν.1]
  have cP : ContinuousAt (fun β => Pstar (mAc K K' β ν)) β₀ :=
    ContinuousAt.comp (g := Pstar) (hasDerivAt_Pstar hac0).continuousAt cac
  have cT : ContinuousAt (fun β => mThcF K K' β βh ν) β₀ := by
    unfold mThcF
    refine (((continuousAt_const.mul (cP.pow 2)).div_const 2).log ?_).sub continuousAt_const
      |>.sub continuousAt_const
    exact (div_pos (mul_pos hν0 (pow_pos hP0 2)) two_pos).ne'
  have evA : ∀ᶠ β in 𝓝 β₀, mAc K K' β ν ∈ ball (mAc K K' β₀ ν) (1 / 2) :=
    cac.eventually (ball_mem_nhds (mAc K K' β₀ ν) (by norm_num : (0 : ℝ) < 1 / 2))
  have evT : ∀ᶠ β in 𝓝 β₀, mThcF K K' β βh ν ∈ ball (mThcF K K' β₀ βh ν) (1 / 2) :=
    cT.eventually (ball_mem_nhds (mThcF K K' β₀ βh ν) (by norm_num : (0 : ℝ) < 1 / 2))
  -- the abstract branch lemma
  have hρ : 0 < 1 / (5 * cutZ βh) := by positivity
  have hline' : ∀ v : V5, ∃ D : V5, HasDerivAt (fun r => (fun β y => (matchDataF K K' β βh ν).Gt y)
      (β₀ + r) ((fun β => rcY K K' β βh ν (mZero K K' β ν)) β₀ + r • v)) D 0 := ?_
  have hlip' : ∀ᶠ β in 𝓝 β₀, ∀ y ∈ (fun β => (matchDataF K K' β βh ν).box) β,
      ∀ y' ∈ (fun β => (matchDataF K K' β βh ν).box) β,
      dist ((fun β y => (matchDataF K K' β βh ν).Gt y) β y)
        ((fun β y => (matchDataF K K' β βh ν).Gt y) β y') ≤ 10 * dist y y' := ?_
  have hinj' : ∀ᶠ β in 𝓝 β₀, ∀ y ∈ (fun β => (matchDataF K K' β βh ν).box) β,
      ∀ y' ∈ (fun β => (matchDataF K K' β βh ν).box) β,
      dist y y' ≤ 10 * dist ((fun β y => (matchDataF K K' β βh ν).Gt y) β y)
        ((fun β y => (matchDataF K K' β βh ν).Gt y) β y') := ?_
  have hS' : ∀ᶠ β in 𝓝 β₀, (fun β => rcY K K' β βh ν (mZero K K' β ν)) β ∈
      (fun β => (matchDataF K K' β βh ν).box) β ∧
      closedBall ((fun β => rcY K K' β βh ν (mZero K K' β ν)) β₀) (1 / (5 * cutZ βh)) ⊆
        (fun β => (matchDataF K K' β βh ν).box) β := ?_
  have hzero' : ∀ᶠ β in 𝓝 β₀, (fun β y => (matchDataF K K' β βh ν).Gt y) β
      ((fun β => rcY K K' β βh ν (mZero K K' β ν)) β) = 0 := ?_
  · obtain ⟨v, hv, hD0⟩ := branch_hasDerivAt_of_lines hρ (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (0 : ℝ) ≤ 10) hzero' hS' hinj' hlip' hline'
    exact ⟨v, hv, hD0, fun u D hD => branch_velocity_le hρ hzero' hS' hinj' hv hD⟩
  · filter_upwards [ev] with β ⟨h1, h2, h3⟩
    exact (hrc β h1 h2 h3).2
  · filter_upwards [ev, evA, evT] with β ⟨h1, h2, h3⟩ hA hT
    refine ⟨(hrc β h1 h2 h3).1, ?_⟩
    intro y hyb
    rw [mem_closedBall] at hyb
    rw [mem_ball, Real.dist_eq] at hA hT
    obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 y y₀
    have hρ' : dist y y₀ ≤ 1 / (5 * cutZ βh) := hyb
    have hρ1 : 1 / (5 * cutZ βh) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hρZ : cutZ βh * (1 / (5 * cutZ βh)) = 1 / 5 := by field_simp
    have hl1 : 1 / (10 * cutZ βh) ≤ 1 / 30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show |y.1 - 1| ≤ 1 / 10
      have := abs_sub_le y.1 y₀.1 1
      linarith
    · show |y.2.1| ≤ 1
      have := abs_sub_le y.2.1 y₀.2.1 0
      simp only [sub_zero] at this
      linarith
    · show |y.2.2.1 - innerC0| ≤ 1
      have := abs_sub_le y.2.2.1 y₀.2.2.1 innerC0
      linarith
    · show |y.2.2.2.1 - mAc K K' β ν| ≤ 1
      have h1 := abs_sub_le y.2.2.2.1 y₀.2.2.2.1 (mAc K K' β₀ ν)
      have h2 := abs_sub_le y.2.2.2.1 (mAc K K' β₀ ν) (mAc K K' β ν)
      rw [abs_sub_comm (mAc K K' β₀ ν)] at h2
      linarith
    · show |y.2.2.2.2 - mThcF K K' β βh ν / cutZ βh| ≤ 1 / cutZ βh
      have e : y.2.2.2.2 - mThcF K K' β βh ν / cutZ βh =
          (cutZ βh * y.2.2.2.2 - mThcF K K' β βh ν) / cutZ βh := by field_simp
      rw [e, abs_div, abs_of_pos hZh0]
      refine div_le_div_of_nonneg_right ?_ hZh0.le
      have h5 : |cutZ βh * y.2.2.2.2 - cutZ βh * y₀.2.2.2.2| ≤ 1 / 5 := by
        rw [← mul_sub, abs_mul, abs_of_pos hZh0, ← hρZ]
        exact mul_le_mul_of_nonneg_left (c5.trans hρ') hZh0.le
      have h1 := abs_sub_le (cutZ βh * y.2.2.2.2) (cutZ βh * y₀.2.2.2.2) (mThcF K K' β₀ βh ν)
      have h2 := abs_sub_le (cutZ βh * y.2.2.2.2) (mThcF K K' β₀ βh ν) (mThcF K K' β βh ν)
      rw [abs_sub_comm (mThcF K K' β₀ βh ν)] at h2
      linarith
  · filter_upwards [ev] with β ⟨h1, h2, h3⟩
    obtain ⟨hBβ, -, -, habs⟩ := hcond β h1 h2 h3
    exact fun y hy y' hy' => (hH β (hH'.trans hBβ) βh hβh0 habs ν hν).injective_bound hy hy'
  · filter_upwards [ev] with β ⟨h1, h2, h3⟩
    obtain ⟨hBβ, -, -, habs⟩ := hcond β h1 h2 h3
    exact fun y hy y' hy' => (hH β (hH'.trans hBβ) βh hβh0 habs ν hν).Gt_lip hy hy'
  · intro v
    have habs0 : |log βh - log β₀| ≤ 1 / 12 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl1 : 1 / (10 * cutZ βh) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hL β₀ (hL'.trans hB0) βh hβh0 habs0 ν hν y₀ (lt_of_le_of_lt g1 hl1)
      (lt_of_le_of_lt g2 (by norm_num)) (lt_of_le_of_lt g3 (by norm_num))
      (lt_of_le_of_lt g4 (by norm_num)) (lt_of_le_of_lt g5 (by norm_num)) v


/-- The fixed-cut branch at the cut `βh = β₀e^{1/24}`. -/
theorem fixedCut_branch (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ v : V5,
      HasDerivAt (fun β => rcY K K' β (β₀ * exp (1 / 24)) ν (mZero K K' β ν)) v β₀ ∧
      HasDerivAt (fun r => (matchDataF K K' (β₀ + r) (β₀ * exp (1 / 24)) ν).Gt
        (rcY K K' β₀ (β₀ * exp (1 / 24)) ν (mZero K K' β₀ ν) + r • v)) 0 0 ∧
      ∀ u D : V5, HasDerivAt (fun r => (matchDataF K K' (β₀ + r) (β₀ * exp (1 / 24)) ν).Gt
        (rcY K K' β₀ (β₀ * exp (1 / 24)) ν (mZero K K' β₀ ν) + r • u)) D 0 →
        ‖v - u‖ ≤ 10 * ‖D‖ := by
  obtain ⟨β₁, h⟩ := fixedCut_branchK hF
  exact ⟨β₁, fun β₀ hβ₀ ν hν => h β₀ hβ₀ (1 / 24) ⟨by norm_num, le_rfl⟩ ν hν⟩

end ThermoBlowup
