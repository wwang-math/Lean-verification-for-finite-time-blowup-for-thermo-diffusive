/-
# Corollary `cutv3:global-C1`, III: the velocity of the fixed-cut branch

* `coldF_beta_lip`: at a fixed cut the cold edge data move with the physical `β` at rate
  `≤ 10¹²q`, `q ≤ 10⁴/β⁶` (the β-derivative bound `cutv3:explicit-beta` of the cold data, from
  `coldF_curve` and the mean value theorem).
* `closedBall_sub_boxF`: the boxes of the cut `Ẑ` near `β₀` contain a fixed ball around the
  recut zero.
* `fixedCut_velocity`: the velocity `v` of the branch `β ↦ ŷ(β)` is within `10‖D(v_a)‖` of the
  explicit approximate velocity `v_a = (0, 0, 0, -1/(βΛ_a), -w_*'/(βΛ_aẐ))`, whose line
  derivative consists of the error terms only (`D = Ĝ₀' + E'`, `Ĝ₀'(v_a) = 0`): hence
  `|βλ̇| + |βṡ| + |βη̇_z| ≲ 10⁻¹`, `βȧ = -1/Λ_a + O(10⁻¹)`.
* `fixedCut_C1`: Corollary `cutv3:global-C1` for the constructed family: `a(β)`, `η_z(β)`,
  `μ(β) = μ_K(a, η_z)`, `P_b(β) = P_*(a)` of the matching zero are differentiable at every large
  `β`, with `9/5 ≤ βa' ≤ 11/5`, `|βη_z'| ≤ 1/8`, `|βμ'| ≤ 5μ`, `|βP_b'| ≤ 3P_b`.
-/
import ThermoBlowup.FixedCutBranch

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- A vector of `V5` is bounded by the bounds of its components. -/
lemma norm5_le {x : V5} {C : ℝ} (h1 : |x.1| ≤ C) (h2 : |x.2.1| ≤ C) (h3 : |x.2.2.1| ≤ C)
    (h4 : |x.2.2.2.1| ≤ C) (h5 : |x.2.2.2.2| ≤ C) : ‖x‖ ≤ C := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

set_option maxHeartbeats 16000000 in
/-- **The cold data at a fixed cut are Lipschitz in the physical `β`** with constant
`10¹²/β₀⁶` (`ℓ₁, ℓ₂, ℓ₃`) and `10¹²P_*(a)/β₀⁶` (the cold centroid), near `β₀`, uniformly in the
cold window. -/
theorem coldF_beta_lip (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ δ > 0, ∀ a z θ : ℝ, |a - mAc K K' β₀ ν| ≤ 1 / 2 →
        |z - innerC0| ≤ 1 / 2 → |θ - mThcF K K' β₀ βh ν| ≤ 1 → ∀ r : ℝ, |r| < δ →
        |cL1F K K' ν (β₀ + r) βh a z θ - cL1F K K' ν β₀ βh a z θ| ≤ 10 ^ 12 / β₀ ^ 6 * |r| ∧
        |cL2F K K' ν (β₀ + r) βh a z θ - cL2F K K' ν β₀ βh a z θ| ≤ 10 ^ 12 / β₀ ^ 6 * |r| ∧
        |cL3F K K' ν (β₀ + r) βh a z θ - cL3F K K' ν β₀ βh a z θ| ≤ 10 ^ 12 / β₀ ^ 6 * |r| ∧
        |cGF K K' ν (β₀ + r) βh a z θ - cGF K K' ν β₀ βh a z θ| ≤
          10 ^ 12 * Pstar a / β₀ ^ 6 * |r| := by
  obtain ⟨βC, hC⟩ := coldF_curve hF (2 * 10 ^ 4)
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βA, hA100, hA1, hroot⟩ := hF.coldA_spec
  refine ⟨max (max βC βI) βA + 2, ?_⟩
  intro β₀ hβ₀ βh hβh hlog ν hν
  have hm1 := le_max_left (max βC βI) βA
  have hm2 := le_max_right (max βC βI) βA
  have hm3 := le_max_left βC βI
  have hm4 := le_max_right βC βI
  have I := hI β₀ (by linarith) βh hβh hlog ν hν
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hb1 : 1 ≤ β₀ := S.hβ
  -- continuity of `a_c`
  obtain ⟨-, -, -, -, -, ⟨D, hD, -⟩, -⟩ := hroot ν hν innerC0 β₀ (by linarith)
  have cac : ContinuousAt (fun β => mAc K K' β ν) β₀ := hD.continuousAt
  obtain ⟨δA, hδA, hδA'⟩ := Metric.continuousAt_iff.mp cac (1 / 2) (by norm_num)
  refine ⟨min (min δA (β₀ / 100)) 1, by positivity, ?_⟩
  intro a z θ ha hz hθ r hr
  have hr1 : |r| < δA := lt_of_lt_of_le hr ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : |r| < β₀ / 100 := lt_of_lt_of_le hr ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : |r| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
  have hra := abs_le.mp (le_of_lt hr2)
  -- the window `[β₀ - |r|, β₀ + |r|]`
  have hwin : ∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|), βC ≤ t ∧ 0 < t ∧ t ≤ 101 / 100 * β₀ ∧
      99 / 100 * β₀ ≤ t ∧ |cutZ βh - cutZ t| < 1 ∧ |a - mAc K K' t ν| < 1 ∧
      coldQ ν a θ < 2 * 10 ^ 4 / t ^ 6 := by
    intro t ht
    have ht1 : β₀ - β₀ / 100 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ β₀ + β₀ / 100 := by linarith [ht.2]
    have ht0 : 0 < t := by linarith
    refine ⟨by linarith [ht.1], ht0, by linarith, by linarith, ?_, ?_, ?_⟩
    · have l1 : log t - log β₀ ≤ 1 / 50 := by
        rw [← Real.log_div ht0.ne' hb0.ne']
        have := Real.log_le_sub_one_of_pos (div_pos ht0 hb0)
        have h2 : t / β₀ ≤ 101 / 100 := by rw [div_le_iff₀ hb0]; linarith
        linarith
      have l2 : log β₀ - log t ≤ 1 / 50 := by
        rw [← Real.log_div hb0.ne' ht0.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hb0 ht0)
        have h2 : β₀ / t ≤ 100 / 99 := by rw [div_le_iff₀ ht0]; linarith
        linarith
      have hl := abs_le.mp hlog
      unfold cutZ
      rw [abs_lt]; constructor <;> linarith
    · have hdist : dist t β₀ < δA := by
        rw [Real.dist_eq]
        have : |t - β₀| ≤ |r| := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      have h := hδA' hdist
      rw [Real.dist_eq] at h
      have h' := abs_sub_le a (mAc K K' β₀ ν) (mAc K K' t ν)
      rw [abs_sub_comm (mAc K K' β₀ ν)] at h'
      linarith
    · have hq : coldQ ν a θ ≤ 10 ^ 4 / β₀ ^ 6 := by
        refine S.hq a ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩ θ ?_
        exact hθ
      have h6 : t ^ 6 < 2 * β₀ ^ 6 := by
        have h1 : t ^ 6 ≤ (101 / 100 * β₀) ^ 6 := pow_le_pow_left₀ ht0.le (by linarith) 6
        have h2 : (101 / 100 * β₀) ^ 6 = (101 / 100) ^ 6 * β₀ ^ 6 := by ring
        have h3 : (0 : ℝ) < β₀ ^ 6 := pow_pos hb0 6
        nlinarith
      have h7 : 10 ^ 4 / β₀ ^ 6 < 2 * 10 ^ 4 / t ^ 6 := by
        rw [div_lt_div_iff₀ (pow_pos hb0 6) (pow_pos ht0 6)]
        nlinarith
      linarith
  have hq0 : coldQ ν a θ ≤ 10 ^ 4 / β₀ ^ 6 :=
    S.hq a ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩ θ hθ
  have hqn : 0 ≤ coldQ ν a θ := by
    unfold coldQ
    have hν0 : 0 < ν := by linarith [hν.1]
    positivity
  have hzc : |z - innerC0| < 1 := by linarith
  -- the derivatives along the `β`-direction
  have curve := fun t (ht : t ∈ Icc (β₀ - |r|) (β₀ + |r|)) =>
    hC βh ν hν (β := fun s => s) (a := fun _ => a) (z := fun _ => z) (θ := fun _ => θ)
      (t₀ := t) (hasDerivAt_id t) (hasDerivAt_const t a) (hasDerivAt_const t z)
      (hasDerivAt_const t θ) (hwin t ht).1 (hwin t ht).2.2.2.2.1 (hwin t ht).2.2.2.2.2.1 hzc
      (hwin t ht).2.2.2.2.2.2
  have mvt : ∀ (φ : ℝ → ℝ) (Kb : ℝ),
      (∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|), ∃ D, HasDerivAt φ D t ∧ |D| ≤ Kb) →
      |φ (β₀ + r) - φ β₀| ≤ Kb * |r| := by
    intro φ Kb h
    have h1 : ∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|), HasDerivAt φ (deriv φ t) t := fun t ht => by
      obtain ⟨D, hD, -⟩ := h t ht; rw [hD.deriv]; exact hD
    have h2 : ∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|), |deriv φ t| ≤ Kb := fun t ht => by
      obtain ⟨D, hD, hb⟩ := h t ht; rw [hD.deriv]; exact hb
    have hmem0 : β₀ ∈ Icc (β₀ - |r|) (β₀ + |r|) :=
      ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg r]⟩
    have hmem1 : β₀ + r ∈ Icc (β₀ - |r|) (β₀ + |r|) :=
      ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
    have := abs_sub_le_of_deriv_Icc h1 h2 hmem0 hmem1
    rwa [add_sub_cancel_left] at this
  have bL : ∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|),
      10 ^ 8 * (a * cutZ t / Pstar a * (|(0 : ℝ)| + |(0 : ℝ)|) +
        t * coldQ ν a θ * (|(0 : ℝ)| + |(1 : ℝ)| / t)) ≤ 10 ^ 12 / β₀ ^ 6 := by
    intro t ht
    have ht0 := (hwin t ht).2.1
    rw [abs_zero, abs_one, add_zero, mul_zero, zero_add, zero_add,
      show t * coldQ ν a θ * (1 / t) = coldQ ν a θ by field_simp]
    have : (10 : ℝ) ^ 8 * (10 ^ 4 / β₀ ^ 6) = 10 ^ 12 / β₀ ^ 6 := by ring
    nlinarith
  have bG : ∀ t ∈ Icc (β₀ - |r|) (β₀ + |r|),
      10 ^ 8 * (a * cutZ t * (|(0 : ℝ)| + |(0 : ℝ)|) + |(0 : ℝ)| + |(1 : ℝ)| / t) *
        (t * Pstar a * coldQ ν a θ) ≤ 10 ^ 12 * Pstar a / β₀ ^ 6 := by
    intro t ht
    have ht0 := (hwin t ht).2.1
    have hP0 : 0 ≤ Pstar a := by
      have := S.hPwin a ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
      have := S.hPc₁
      have := S.hac₁
      have := S.hlog
      have : 0 < β₀ * mAc K K' β₀ ν / 2 := by
        have : 0 < mAc K K' β₀ ν := by linarith
        positivity
      linarith
    have e : 10 ^ 8 * (a * cutZ t * (|(0 : ℝ)| + |(0 : ℝ)|) + |(0 : ℝ)| + |(1 : ℝ)| / t) *
        (t * Pstar a * coldQ ν a θ) = 10 ^ 8 * (Pstar a * coldQ ν a θ) := by
      rw [abs_zero, abs_one]
      have ht0' : t ≠ 0 := ht0.ne'
      field_simp <;> ring
    rw [e]
    have h1 : Pstar a * coldQ ν a θ ≤ Pstar a * (10 ^ 4 / β₀ ^ 6) :=
      mul_le_mul_of_nonneg_left hq0 hP0
    have : (10 : ℝ) ^ 8 * (Pstar a * (10 ^ 4 / β₀ ^ 6)) = 10 ^ 12 * Pstar a / β₀ ^ 6 := by ring
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mvt (fun t => cL1F K K' ν t βh a z θ) _ (fun t ht => ?_)
    obtain ⟨⟨D, hD, hDb⟩, -⟩ := curve t ht
    exact ⟨D, hD, hDb.trans (bL t ht)⟩
  · refine mvt (fun t => cL2F K K' ν t βh a z θ) _ (fun t ht => ?_)
    obtain ⟨-, ⟨D, hD, hDb⟩, -⟩ := curve t ht
    exact ⟨D, hD, hDb.trans (bL t ht)⟩
  · refine mvt (fun t => cL3F K K' ν t βh a z θ) _ (fun t ht => ?_)
    obtain ⟨-, -, ⟨D, hD, hDb⟩, -⟩ := curve t ht
    exact ⟨D, hD, hDb.trans (bL t ht)⟩
  · refine mvt (fun t => cGF K K' ν t βh a z θ) _ (fun t ht => ?_)
    obtain ⟨-, -, -, ⟨D, hD, hDb⟩⟩ := curve t ht
    exact ⟨D, hD, hDb.trans (bG t ht)⟩

/-- **The boxes of the cut `Ẑ` near `β₀` contain a fixed ball** around a point with the margins
of the recut zero. -/
lemma closedBall_sub_boxF {β₀ β βh ν : ℝ} {y₀ : V5} (hZh : 3 ≤ cutZ βh)
    (g1 : |y₀.1 - 1| ≤ 1 / (10 * cutZ βh)) (g2 : |y₀.2.1| ≤ 1 / 4)
    (g3 : |y₀.2.2.1 - innerC0| ≤ 1 / 100) (g4 : |y₀.2.2.2.1 - mAc K K' β₀ ν| ≤ 1 / 100)
    (g5 : |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| ≤ 1 / 4 + 1 / 50)
    (hA : |mAc K K' β ν - mAc K K' β₀ ν| < 1 / 2)
    (hT : |mThcF K K' β βh ν - mThcF K K' β₀ βh ν| < 1 / 2) :
    closedBall y₀ (1 / (5 * cutZ βh)) ⊆ (matchDataF K K' β βh ν).box := by
  intro y hyb
  have hZh0 : 0 < cutZ βh := by linarith
  rw [mem_closedBall] at hyb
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

/-! ### The approximate velocity and the error -/

/-- The recut zero of the cut `β₀e^κ`. -/
noncomputable def fcYK (K K' : ℝ → ℝ → ℝ) (β₀ κc ν : ℝ) : V5 :=
  rcY K K' β₀ (β₀ * exp κc) ν (mZero K K' β₀ ν)

/-- `Λ_a` at the recut zero of the cut `β₀e^κ`. -/
noncomputable def fcAK (K K' : ℝ → ℝ → ℝ) (β₀ κc ν : ℝ) : ℝ :=
  (matchDataF K K' β₀ (β₀ * exp κc) ν).Λa (fcYK K K' β₀ κc ν).2.2.2.1 (fcYK K K' β₀ κc ν).2.2.1

/-- `w_*'(a)` at the recut zero of the cut `β₀e^κ`. -/
noncomputable def fcWK (K K' : ℝ → ℝ → ℝ) (β₀ κc ν : ℝ) : ℝ :=
  (matchDataF K K' β₀ (β₀ * exp κc) ν).ws' (fcYK K K' β₀ κc ν).2.2.2.1

/-- **The approximate velocity** `v_a = (0, 0, 0, -1/(β₀Λ_a), -w_*'/(β₀Λ_aẐ))` of the cut
`β₀e^κ`: the leading part of the line derivative of the matching map vanishes in this
direction. -/
noncomputable def fcVaK (K K' : ℝ → ℝ → ℝ) (β₀ κc ν : ℝ) : V5 :=
  (0, 0, 0, -1 / (β₀ * fcAK K K' β₀ κc ν),
    -(fcWK K K' β₀ κc ν / (β₀ * fcAK K K' β₀ κc ν)) / cutZ (β₀ * exp κc))

/-- **The velocity error** `10(5CεẐ⁵ · (21/10)/β₀ + 16·10¹²(P_c + Ẑ)/β₀⁶)` of the cut `β₀e^κ`. -/
noncomputable def fcErrK (K K' : ℝ → ℝ → ℝ) (β₀ κc ν : ℝ) : ℝ :=
  10 * (5 * ((matchDataF K K' β₀ (β₀ * exp κc) ν).C *
      (matchDataF K K' β₀ (β₀ * exp κc) ν).ε *
      (matchDataF K K' β₀ (β₀ * exp κc) ν).Z ^ 4 *
      (matchDataF K K' β₀ (β₀ * exp κc) ν).Z) * (21 / 10) / β₀ +
    16 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp κc)) / β₀ ^ 6)

/-- The recut zero of the cut `β₀e^{1/24}`. -/
noncomputable def fcY (K K' : ℝ → ℝ → ℝ) (β₀ ν : ℝ) : V5 := fcYK K K' β₀ (1 / 24) ν

/-- `Λ_a` at the recut zero. -/
noncomputable def fcA (K K' : ℝ → ℝ → ℝ) (β₀ ν : ℝ) : ℝ := fcAK K K' β₀ (1 / 24) ν

/-- `w_*'(a)` at the recut zero. -/
noncomputable def fcW (K K' : ℝ → ℝ → ℝ) (β₀ ν : ℝ) : ℝ := fcWK K K' β₀ (1 / 24) ν

/-- The approximate velocity of the cut `β₀e^{1/24}`. -/
noncomputable def fcVa (K K' : ℝ → ℝ → ℝ) (β₀ ν : ℝ) : V5 := fcVaK K K' β₀ (1 / 24) ν

/-- The velocity error of the cut `β₀e^{1/24}`. -/
noncomputable def fcErr (K K' : ℝ → ℝ → ℝ) (β₀ ν : ℝ) : ℝ := fcErrK K K' β₀ (1 / 24) ν

lemma matchDataF_E_diff (β β' βh ν : ℝ) (y : V5) :
    (matchDataF K K' β βh ν).E1 y - (matchDataF K K' β' βh ν).E1 y =
      -(cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cL3F K K' ν β' βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)) ∧
    (matchDataF K K' β βh ν).E2 y - (matchDataF K K' β' βh ν).E2 y =
      cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cGF K K' ν β' βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) ∧
    (matchDataF K K' β βh ν).E3 y - (matchDataF K K' β' βh ν).E3 y =
      -(cutZ βh * (log (1 + cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)) -
        log (1 + cL2F K K' ν β' βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)))) ∧
    (matchDataF K K' β βh ν).E4 y - (matchDataF K K' β' βh ν).E4 y =
      -(log (1 + cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)) -
        log (1 + cL2F K K' ν β' βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2))) -
      (cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cL1F K K' ν β' βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)) ∧
    (matchDataF K K' β βh ν).E5 y - (matchDataF K K' β' βh ν).E5 y = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [MatchInputs.E1, MatchInputs.E2, MatchInputs.E3, MatchInputs.E4, MatchInputs.E5,
      MatchInputs.f0, matchDataF, mG5F] <;> ring

/-- The leading fifth component at a fixed cut does not see `a_c`. -/
lemma matchDataF_lead5 (β βh ν : ℝ) (y : V5) :
    y.2.2.2.2 - (matchDataF K K' β βh ν).thc / (matchDataF K K' β βh ν).Z -
        ((matchDataF K K' β βh ν).ws y.2.2.2.1 -
          (matchDataF K K' β βh ν).ws (matchDataF K K' β βh ν).ac) / (matchDataF K K' β βh ν).Z +
        (y.1 - 1) + y.1 * y.2.1 / (matchDataF K K' β βh ν).Z -
        2 * log y.1 / (matchDataF K K' β βh ν).Z =
      y.2.2.2.2 - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - innerC0 - cutZ βh) / cutZ βh +
        (y.1 - 1) + y.1 * y.2.1 / cutZ βh - 2 * log y.1 / cutZ βh := by
  simp only [MatchInputs.thc, matchDataF]
  ring

set_option maxHeartbeats 64000000 in
/-- **The velocity of the fixed-cut branch**: `ŷ` is differentiable at `β₀` and its velocity is
within `fcErr` of the approximate velocity `v_a`, with `β₀ · fcErr ≤ 1/8`. -/
theorem fixedCut_velocityK (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ κc ∈ Icc (1 / 48 : ℝ) (1 / 24), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ v : V5,
      HasDerivAt (fun β => rcY K K' β (β₀ * exp κc) ν (mZero K K' β ν)) v β₀ ∧
      ‖v - fcVaK K K' β₀ κc ν‖ ≤ fcErrK K K' β₀ κc ν ∧ β₀ * fcErrK K K' β₀ κc ν ≤ 1 / 8 ∧
      |fcAK K K' β₀ κc ν + 1 / 2| ≤ 1 / 100 ∧ |fcWK K K' β₀ κc ν| ≤ 2 ∧
      100 ≤ cutZ (β₀ * exp κc) := by
  obtain ⟨βB, hB⟩ := fixedCut_branchK hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βG, hG⟩ := recut_margins hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βP, hP⟩ := coldF_beta_lip hF
  obtain ⟨AΛ, hAΛ, hΛc⟩ := LambdaM_curve hF
  obtain ⟨βA, hA100, hA1, hroot⟩ := hF.coldA_spec
  obtain ⟨βL, hL⟩ := matchF_line hF
  set B := max (max (max βB βH) (max βI βG)) (max (max βZ βP) (max (max βA βL) (exp AΛ)))
    with hBdef
  refine ⟨B + 3, fun β₀ hβ₀ κc hκc ν hν => ?_⟩
  have hκ1 : 1 / 48 ≤ κc := hκc.1
  have hκ2 : κc ≤ 1 / 24 := hκc.2
  have hm1 := le_max_left (max (max βB βH) (max βI βG))
    (max (max βZ βP) (max (max βA βL) (exp AΛ)))
  have hm2 := le_max_right (max (max βB βH) (max βI βG))
    (max (max βZ βP) (max (max βA βL) (exp AΛ)))
  have hBB : βB ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have hBH : βH ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have hBI : βI ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hBG : βG ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have hBZ : βZ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have hBP : βP ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have hBA : βA ≤ B :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hm2
  have hBL : βL ≤ B :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hm2
  have hBE : exp AΛ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2
  have hB0 : B ≤ β₀ := by linarith
  have hb0 : 0 < β₀ := by linarith [exp_pos AΛ]
  set βh := β₀ * exp κc with hβh
  have hβh0 : 0 < βh := mul_pos hb0 (exp_pos _)
  have hlogh : log βh = log β₀ + κc := log_shiftK hb0
  have hlt : β₀ < βh := by
    have : (1 : ℝ) < exp κc := by
      have := Real.add_one_le_exp κc; linarith
    rw [hβh]; nlinarith
  have habs0 : |log βh - log β₀| ≤ 1 / 12 := abs_le.mpr ⟨by linarith, by linarith⟩
  -- the branch
  obtain ⟨v, hv, -, hcmp⟩ := hB β₀ (by linarith) κc hκc ν hν
  -- the facts at `β₀`
  have H₀ := hH β₀ (by linarith) βh hβh0 habs0 ν hν
  have I₀ := hI β₀ (by linarith) βh hβh0 habs0 ν hν
  have S₀ := I₀.S
  have hZge := S₀.Z_ge
  obtain ⟨hy, hy0⟩ := hZ β₀ (by linarith) ν hν
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG β₀ (by linarith) βh hlt (by linarith) ν hν _ hy hy0
  have hZd : cutZ βh - cutZ β₀ ≤ 1 / 4 := by unfold cutZ; rw [hlogh]; linarith
  set y₀ := fcYK K K' β₀ κc ν with hy₀
  replace g1 : |y₀.1 - 1| ≤ 1 / (10 * cutZ βh) := g1
  replace g2 : |y₀.2.1| ≤ 1 / 4 := g2
  replace g3 : |y₀.2.2.1 - innerC0| ≤ 1 / 100 := g3
  replace g4 : |y₀.2.2.2.1 - mAc K K' β₀ ν| ≤ 1 / 100 := g4
  replace g5 : |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| ≤ 1 / 4 + 1 / 50 :=
    g5.trans (by linarith)
  have hZh3 : 3 ≤ cutZ βh := by linarith
  have hZh0 : 0 < cutZ βh := by linarith
  have hball0 : closedBall y₀ (1 / (5 * cutZ βh)) ⊆ (matchDataF K K' β₀ βh ν).box :=
    closedBall_sub_boxF hZh3 g1 g2 g3 g4 g5 (by simp) (by simp)
  have hy₀b : y₀ ∈ (matchDataF K K' β₀ βh ν).box :=
    hball0 (mem_closedBall_self (by positivity))
  have ha₀ := H₀.a_mem hy₀b
  have hη₀ := H₀.eta_mem hy₀b
  -- `Λ_a` and `w_*'`
  have hAb : |fcAK K K' β₀ κc ν + 1 / 2| ≤ 1 / 100 := (H₀.hΛa_b _ ha₀ _ hη₀).trans H₀.hδa
  have hWb : |fcWK K K' β₀ κc ν| ≤ 2 := H₀.hw_b _ ha₀
  have hZ100 : 100 ≤ cutZ βh := by linarith
  refine ⟨v, hv, ?_, ?_, hAb, hWb, hZ100⟩
  rotate_left
  · -- `β₀ · fcErr ≤ 1/8`
    have hsm := H₀.hsmall
    have hκ0 := H₀.κ_nonneg
    have hlog6 := S₀.hlog
    have hβ6 : (10 : ℝ) ^ 6 ≤ β₀ := hlog6.trans (Real.log_le_self hb0.le)
    have hP2 := S₀.hPc₂
    have hac2 := S₀.hac₂
    have hβhβ := S₀.hβhβ
    have hlh : log βh ≤ βh := Real.log_le_self hβh0.le
    have hX : Pstar (mAc K K' β₀ ν) + cutZ βh ≤ 40 * β₀ ^ 2 := by
      have hac0 : 0 < mAc K K' β₀ ν := by linarith [S₀.hac₁]
      have h1 : Pstar (mAc K K' β₀ ν) ≤ 2 * β₀ * (3 * log βh) :=
        hP2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h2 : cutZ βh = 6 * log βh := rfl
      have hlb : log βh ≤ 12 / 11 * β₀ := by linarith
      have k1 : β₀ * log βh ≤ β₀ * (12 / 11 * β₀) := mul_le_mul_of_nonneg_left hlb hb0.le
      have hβ1 : 1 ≤ β₀ := S₀.hβ
      have k2 : β₀ ≤ β₀ ^ 2 := by nlinarith
      nlinarith
    have hX0 : 0 ≤ Pstar (mAc K K' β₀ ν) + cutZ βh := by
      have := Pstar_pos (show 0 < mAc K K' β₀ ν by linarith [S₀.hac₁]); linarith
    have e1 : β₀ * fcErrK K K' β₀ κc ν = 105 * ((matchDataF K K' β₀ βh ν).C *
        (matchDataF K K' β₀ βh ν).ε * (matchDataF K K' β₀ βh ν).Z ^ 5) +
        160 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ βh) / β₀ ^ 5 := by
      simp only [fcErrK, ← hβh]
      field_simp
      ring
    rw [e1]
    have h3 : (10 : ℝ) ^ 18 ≤ β₀ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hβ6 3
      norm_num at this ⊢; linarith
    have h4 : 160 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ βh) / β₀ ^ 5 ≤ 1 / 100 := by
      rw [div_le_iff₀ (pow_pos hb0 5)]
      have e5 : β₀ ^ 5 = β₀ ^ 2 * β₀ ^ 3 := by ring
      rw [e5]
      have h6 : β₀ ^ 2 * 10 ^ 18 ≤ β₀ ^ 2 * β₀ ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 0 ≤ β₀ ^ 2 := by positivity
      nlinarith
    have h8 : (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε *
        (matchDataF K K' β₀ βh ν).Z ^ 5 ≤ 1 / 1000 := hsm
    linarith
  -- the approximate velocity
  set A := fcAK K K' β₀ κc ν with hAdef
  set W := fcWK K K' β₀ κc ν with hWdef
  set va := fcVaK K K' β₀ κc ν with hva
  have hA0 : A < 0 := by linarith [(abs_le.mp hAb).2]
  have hAne : A ≠ 0 := hA0.ne
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hAb).2]
  have hva1 : va.1 = 0 := rfl
  have hva2 : va.2.1 = 0 := rfl
  have hva3 : va.2.2.1 = 0 := rfl
  have hva4 : va.2.2.2.1 = -1 / (β₀ * A) := rfl
  have hva5 : va.2.2.2.2 = -(W / (β₀ * A)) / cutZ βh := rfl
  have hα : |va.2.2.2.1| ≤ 21 / 10 / β₀ := by
    rw [hva4, abs_div, abs_neg, abs_one, abs_mul, abs_of_pos hb0, abs_of_neg hA0,
      div_le_div_iff₀ (by nlinarith) hb0]
    nlinarith
  have hγ : |va.2.2.2.2| ≤ 21 / 10 / β₀ := by
    have hpos : 0 < β₀ * -A * cutZ βh := mul_pos (mul_pos hb0 (by linarith)) hZh0
    have e : |va.2.2.2.2| = |W| / (β₀ * -A * cutZ βh) := by
      rw [hva5, abs_div, abs_neg, abs_div, abs_mul, abs_of_pos hb0, abs_of_neg hA0,
        abs_of_pos hZh0, div_div]
    rw [e, div_le_div_iff₀ hpos hb0]
    have h1 : |W| * β₀ ≤ 2 * β₀ := mul_le_mul_of_nonneg_right hWb hb0.le
    have h2 : 49 / 100 * 3 ≤ -A * cutZ βh := by nlinarith
    have h3 : 21 / 10 * (β₀ * -A * cutZ βh) = 21 / 10 * β₀ * (-A * cutZ βh) := by ring
    nlinarith
  have hvan : ‖va‖ ≤ 21 / 10 / β₀ := by
    have h0 : (0 : ℝ) ≤ 21 / 10 / β₀ := by positivity
    refine norm5_le ?_ ?_ ?_ hα hγ
    · rw [hva1, abs_zero]; exact h0
    · rw [hva2, abs_zero]; exact h0
    · rw [hva3, abs_zero]; exact h0
  -- the line through `y₀` in the direction `v_a`
  have hc1 : ∀ r : ℝ, (y₀ + r • va).1 = y₀.1 := fun r => by
    simp [hva1]
  have hc2 : ∀ r : ℝ, (y₀ + r • va).2.1 = y₀.2.1 := fun r => by
    simp [hva2]
  have hc3 : ∀ r : ℝ, (y₀ + r • va).2.2.1 = y₀.2.2.1 := fun r => by
    simp [hva3]
  have hc4 : ∀ r : ℝ, (y₀ + r • va).2.2.2.1 = y₀.2.2.2.1 + r * va.2.2.2.1 := fun r => by
    simp
  have hc5 : ∀ r : ℝ, (y₀ + r • va).2.2.2.2 = y₀.2.2.2.2 + r * va.2.2.2.2 := fun r => by
    simp
  -- the line derivative `D(v_a)`
  obtain ⟨D, hD⟩ := hL β₀ (by linarith) βh hβh0 habs0 ν hν y₀
    (lt_of_le_of_lt g1 (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith))
    (lt_of_le_of_lt g2 (by norm_num)) (lt_of_le_of_lt g3 (by norm_num))
    (lt_of_le_of_lt g4 (by norm_num)) (lt_of_le_of_lt g5 (by norm_num)) va
  have hvD := hcmp va D hD
  obtain ⟨d1, d2, d3, d4, d5⟩ := hasDerivAt_comp5 hD
  -- the good neighbourhood of `r = 0`
  obtain ⟨δ, hδ, hlipc⟩ := hP β₀ (by linarith) βh hβh0 habs0 ν hν
  have ht : Tendsto (fun r : ℝ => β₀ + r) (𝓝 0) (𝓝 β₀) :=
    (show Continuous (fun r : ℝ => β₀ + r) by fun_prop).tendsto' 0 β₀ (by simp)
  obtain ⟨-, -, -, -, -, ⟨Dc, hDc, -⟩, -⟩ := hroot ν hν innerC0 β₀ (by linarith)
  have cac : ContinuousAt (fun β => mAc K K' β ν) β₀ := hDc.continuousAt
  have hac0 : 0 < mAc K K' β₀ ν := by linarith [S₀.hac₁, S₀.hlog]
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
  have evH : ∀ᶠ β in 𝓝 β₀, B ≤ β ∧ |log βh - log β| ≤ 1 / 12 := by
    have hβl : β₀ * exp (-(1 / 24)) < β₀ := by
      have : exp (-(1 / 24)) < (1 : ℝ) := by
        have := Real.exp_lt_exp.mpr (show (-(1 / 24) : ℝ) < 0 by norm_num)
        rwa [Real.exp_zero] at this
      nlinarith
    filter_upwards [eventually_gt_nhds (by linarith : β₀ - 1 < β₀), eventually_lt_nhds hlt,
      eventually_gt_nhds hβl] with β h1 h2 h3
    have hb : 0 < β := by linarith
    have hl0 : 0 < β₀ * exp (-(1 / 24)) := mul_pos hb0 (exp_pos _)
    have hl1 : log (β₀ * exp (-(1 / 24))) < log β := Real.log_lt_log hl0 h3
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at hl1
    have hl2 : log β < log βh := Real.log_lt_log hb h2
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hball : ∀ᶠ r in 𝓝 (0 : ℝ), y₀ + r • va ∈ closedBall y₀ (1 / (5 * cutZ βh)) := by
    have h : Tendsto (fun r : ℝ => y₀ + r • va) (𝓝 0) (𝓝 y₀) :=
      (show Continuous (fun r : ℝ => y₀ + r • va) by fun_prop).tendsto' 0 y₀ (by simp)
    exact h.eventually (closedBall_mem_nhds _ (by positivity))
  have hsmallr : ∀ᶠ r in 𝓝 (0 : ℝ), |r| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    rwa [mem_ball, Real.dist_eq, sub_zero] at hr
  have good := (ht.eventually (evA.and (evT.and evH))).and (hball.and hsmallr)
  -- the error terms along the line
  set κ := (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε *
    (matchDataF K K' β₀ βh ν).Z ^ 4 * (matchDataF K K' β₀ βh ν).Z with hκ
  set ρ := 16 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ βh) / β₀ ^ 6 with hρ
  have hκ0 : 0 ≤ κ := by have := H₀.κ_nonneg; have := H₀.Z_pos; positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hq6 : (0 : ℝ) < 10 ^ 12 / β₀ ^ 6 := by positivity
  have hρ1 : 10 ^ 12 / β₀ ^ 6 ≤ ρ := by
    rw [hρ]; exact div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 6).le
  have hρ3 : 2 * cutZ βh * (10 ^ 12 / β₀ ^ 6) ≤ ρ := by
    rw [hρ, show 2 * cutZ βh * (10 ^ 12 / β₀ ^ 6) = 2 * 10 ^ 12 * cutZ βh / β₀ ^ 6 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 6).le
  have hρ4 : 3 * (10 ^ 12 / β₀ ^ 6) ≤ ρ := by
    rw [hρ, show 3 * (10 ^ 12 / β₀ ^ 6) = 3 * 10 ^ 12 / β₀ ^ 6 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 6).le
  -- the pointwise facts at a good `r`
  have pt : ∀ r : ℝ, ((mAc K K' (β₀ + r) ν ∈ ball (mAc K K' β₀ ν) (1 / 2) ∧
      mThcF K K' (β₀ + r) βh ν ∈ ball (mThcF K K' β₀ βh ν) (1 / 2) ∧
      B ≤ β₀ + r ∧ |log βh - log (β₀ + r)| ≤ 1 / 12) ∧
      y₀ + r • va ∈ closedBall y₀ (1 / (5 * cutZ βh)) ∧ |r| < δ) →
      ∃ Hr : MatchHyp (matchDataF K K' (β₀ + r) βh ν),
        y₀ + r • va ∈ (matchDataF K K' (β₀ + r) βh ν).box ∧
        y₀ + r • va ∈ (matchDataF K K' β₀ βh ν).box ∧
        dist (y₀ + r • va) y₀ = |r| * ‖va‖ ∧
        |(matchDataF K K' (β₀ + r) βh ν).E1 (y₀ + r • va) -
          (matchDataF K K' β₀ βh ν).E1 (y₀ + r • va)| ≤ ρ * |r| ∧
        |(matchDataF K K' (β₀ + r) βh ν).E2 (y₀ + r • va) -
          (matchDataF K K' β₀ βh ν).E2 (y₀ + r • va)| ≤ ρ * |r| ∧
        |(matchDataF K K' (β₀ + r) βh ν).E3 (y₀ + r • va) -
          (matchDataF K K' β₀ βh ν).E3 (y₀ + r • va)| ≤ ρ * |r| ∧
        |(matchDataF K K' (β₀ + r) βh ν).E4 (y₀ + r • va) -
          (matchDataF K K' β₀ βh ν).E4 (y₀ + r • va)| ≤ ρ * |r| ∧
        |(matchDataF K K' (β₀ + r) βh ν).E5 (y₀ + r • va) -
          (matchDataF K K' β₀ βh ν).E5 (y₀ + r • va)| ≤ ρ * |r| := by
    rintro r ⟨⟨hAr, hTr, hBr, hlr⟩, hbr, hδr⟩
    rw [mem_ball, Real.dist_eq] at hAr hTr
    have Hr := hH (β₀ + r) (by linarith) βh hβh0 hlr ν hν
    have hbox_r := closedBall_sub_boxF hZh3 g1 g2 g3 g4 g5 hAr hTr hbr
    have hbox_0 := hball0 hbr
    refine ⟨Hr, hbox_r, hbox_0, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    -- the cold window at `y₀ + r v_a`
    set yr := y₀ + r • va with hyr
    obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 yr y₀
    have hbr' : dist yr y₀ ≤ 1 / (5 * cutZ βh) := hbr
    have hρ1' : 1 / (5 * cutZ βh) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hρZ : cutZ βh * (1 / (5 * cutZ βh)) = 1 / 5 := by field_simp
    have wa : |yr.2.2.2.1 - mAc K K' β₀ ν| ≤ 1 / 2 := by
      have := abs_sub_le yr.2.2.2.1 y₀.2.2.2.1 (mAc K K' β₀ ν); linarith
    have wz : |yr.2.2.1 - innerC0| ≤ 1 / 2 := by
      have := abs_sub_le yr.2.2.1 y₀.2.2.1 innerC0; linarith
    have wθ : |cutZ βh * yr.2.2.2.2 - mThcF K K' β₀ βh ν| ≤ 1 := by
      have h5 : |cutZ βh * yr.2.2.2.2 - cutZ βh * y₀.2.2.2.2| ≤ 1 / 5 := by
        rw [← mul_sub, abs_mul, abs_of_pos hZh0, ← hρZ]
        exact mul_le_mul_of_nonneg_left (c5.trans hbr') hZh0.le
      have := abs_sub_le (cutZ βh * yr.2.2.2.2) (cutZ βh * y₀.2.2.2.2) (mThcF K K' β₀ βh ν)
      linarith
    obtain ⟨l1, l2, l3, lG⟩ := hlipc _ _ _ wa wz wθ r hδr
    obtain ⟨e1, e2, e3, e4, e5⟩ := matchDataF_E_diff (K := K) (K' := K') (β₀ + r) β₀ βh ν yr
    -- `|ℓ₂| ≤ 1/2` at both values of `β`
    have hl2r : -(1 / 2) ≤ cL2F K K' ν (β₀ + r) βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2) := by
      have h := Hr.hC0a yr hbox_r
      have h' : |(matchDataF K K' (β₀ + r) βh ν).l2 yr| ≤
          (matchDataF K K' (β₀ + r) βh ν).C * (matchDataF K K' (β₀ + r) βh ν).ε := by
        have := abs_nonneg ((matchDataF K K' (β₀ + r) βh ν).l1 yr)
        have := abs_nonneg ((matchDataF K K' (β₀ + r) βh ν).l3 yr)
        have := abs_nonneg ((matchDataF K K' (β₀ + r) βh ν).e2 yr)
        have := abs_nonneg ((matchDataF K K' (β₀ + r) βh ν).dEta yr)
        linarith
      have hk := Hr.κZ2
      have hk1 := Hr.κ_le_κZ
      have hk2 := Hr.κZ_le_κZ2
      have := (abs_le.mp h').1
      have e : (matchDataF K K' (β₀ + r) βh ν).l2 yr =
          cL2F K K' ν (β₀ + r) βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2) := rfl
      rw [e] at this
      linarith
    have hl20 : -(1 / 2) ≤ cL2F K K' ν β₀ βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2) := by
      have h := H₀.hC0a yr hbox_0
      have h' : |(matchDataF K K' β₀ βh ν).l2 yr| ≤
          (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε := by
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).l1 yr)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).l3 yr)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).e2 yr)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).dEta yr)
        linarith
      have hk := H₀.κZ2
      have hk1 := H₀.κ_le_κZ
      have hk2 := H₀.κZ_le_κZ2
      have := (abs_le.mp h').1
      have e : (matchDataF K K' β₀ βh ν).l2 yr =
          cL2F K K' ν β₀ βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2) := rfl
      rw [e] at this
      linarith
    have hlog2 := abs_log_one_add_sub_le hl2r hl20
    have hr0 := abs_nonneg r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, abs_neg]
      exact l3.trans (mul_le_mul_of_nonneg_right hρ1 hr0)
    · rw [e2]
      refine lG.trans (mul_le_mul_of_nonneg_right ?_ hr0)
      have hPw := (S₀.hPwin yr.2.2.2.1 ⟨by linarith [(abs_le.mp wa).1],
        by linarith [(abs_le.mp wa).2]⟩).2
      rw [hρ]; exact div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 6).le
    · rw [e3, abs_neg, abs_mul, abs_of_pos hZh0]
      calc cutZ βh * |log (1 + cL2F K K' ν (β₀ + r) βh yr.2.2.2.1 yr.2.2.1
              (cutZ βh * yr.2.2.2.2)) -
            log (1 + cL2F K K' ν β₀ βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2))|
          ≤ cutZ βh * (2 * (10 ^ 12 / β₀ ^ 6 * |r|)) :=
            mul_le_mul_of_nonneg_left (hlog2.trans (by linarith)) hZh0.le
        _ = 2 * cutZ βh * (10 ^ 12 / β₀ ^ 6) * |r| := by ring
        _ ≤ ρ * |r| := mul_le_mul_of_nonneg_right hρ3 hr0
    · rw [e4]
      have t := abs_sub (-(log (1 + cL2F K K' ν (β₀ + r) βh yr.2.2.2.1 yr.2.2.1
          (cutZ βh * yr.2.2.2.2)) -
          log (1 + cL2F K K' ν β₀ βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2))))
        (cL1F K K' ν (β₀ + r) βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2) -
          cL1F K K' ν β₀ βh yr.2.2.2.1 yr.2.2.1 (cutZ βh * yr.2.2.2.2))
      rw [abs_neg] at t
      have : 3 * (10 ^ 12 / β₀ ^ 6) * |r| ≤ ρ * |r| := mul_le_mul_of_nonneg_right hρ4 hr0
      linarith
    · rw [e5, abs_zero]; positivity
  -- each component of `D` is an error derivative
  have hK0 : 0 ≤ 5 * κ * ‖va‖ + ρ := by positivity
  have hgood0 := good.self_of_nhds
  have e00 : y₀ + (0 : ℝ) • va = y₀ := by simp
  have eb0 : β₀ + 0 = β₀ := add_zero β₀
  -- the leading parts
  have hyl : HasDerivAt (fun r : ℝ => y₀ + r • va) va 0 := hasDerivAt_line y₀ va
  -- common estimate
  have est : ∀ (φ ψ : ℝ → ℝ) (Ei : MatchInputs → V5 → ℝ) (b : ℝ),
      HasDerivAt φ b 0 → HasDerivAt ψ 0 0 →
      (∀ r, (mAc K K' (β₀ + r) ν ∈ ball (mAc K K' β₀ ν) (1 / 2) ∧
        mThcF K K' (β₀ + r) βh ν ∈ ball (mThcF K K' β₀ βh ν) (1 / 2) ∧
        B ≤ β₀ + r ∧ |log βh - log (β₀ + r)| ≤ 1 / 12) ∧
        y₀ + r • va ∈ closedBall y₀ (1 / (5 * cutZ βh)) ∧ |r| < δ →
        φ r - ψ r = Ei (matchDataF K K' (β₀ + r) βh ν) (y₀ + r • va)) →
      (∀ r, (mAc K K' (β₀ + r) ν ∈ ball (mAc K K' β₀ ν) (1 / 2) ∧
        mThcF K K' (β₀ + r) βh ν ∈ ball (mThcF K K' β₀ βh ν) (1 / 2) ∧
        B ≤ β₀ + r ∧ |log βh - log (β₀ + r)| ≤ 1 / 12) ∧
        y₀ + r • va ∈ closedBall y₀ (1 / (5 * cutZ βh)) ∧ |r| < δ →
        |Ei (matchDataF K K' (β₀ + r) βh ν) (y₀ + r • va) -
          Ei (matchDataF K K' β₀ βh ν) (y₀ + r • va)| ≤ ρ * |r| ∧
        |Ei (matchDataF K K' β₀ βh ν) (y₀ + r • va) - Ei (matchDataF K K' β₀ βh ν) y₀| ≤
          5 * κ * (|r| * ‖va‖)) →
      |b| ≤ 5 * κ * ‖va‖ + ρ := by
    intro φ ψ Ei b hφ hψ heq hbd
    have := MatchHyp.abs_deriv_sub_le hφ hψ hK0 (by
      filter_upwards [good] with r hr
      have h0 := heq 0 hgood0
      have hr' := heq r hr
      rw [hr', h0]
      simp only [add_zero, zero_smul]
      obtain ⟨b1, b2⟩ := hbd r hr
      calc |Ei (matchDataF K K' (β₀ + r) βh ν) (y₀ + r • va) - Ei (matchDataF K K' β₀ βh ν) y₀|
          ≤ |Ei (matchDataF K K' (β₀ + r) βh ν) (y₀ + r • va) -
              Ei (matchDataF K K' β₀ βh ν) (y₀ + r • va)| +
            |Ei (matchDataF K K' β₀ βh ν) (y₀ + r • va) - Ei (matchDataF K K' β₀ βh ν) y₀| :=
            abs_sub_le _ _ _
        _ ≤ ρ * |r| + 5 * κ * (|r| * ‖va‖) := add_le_add b1 b2
        _ = (5 * κ * ‖va‖ + ρ) * |r| := by ring)
    simpa using this
  -- the E-Lipschitz bounds at `β₀`
  have hElip : ∀ r, (mAc K K' (β₀ + r) ν ∈ ball (mAc K K' β₀ ν) (1 / 2) ∧
      mThcF K K' (β₀ + r) βh ν ∈ ball (mThcF K K' β₀ βh ν) (1 / 2) ∧
      B ≤ β₀ + r ∧ |log βh - log (β₀ + r)| ≤ 1 / 12) ∧
      y₀ + r • va ∈ closedBall y₀ (1 / (5 * cutZ βh)) ∧ |r| < δ →
      |(matchDataF K K' β₀ βh ν).E1 (y₀ + r • va) - (matchDataF K K' β₀ βh ν).E1 y₀| ≤
          5 * κ * (|r| * ‖va‖) ∧
      |(matchDataF K K' β₀ βh ν).E2 (y₀ + r • va) - (matchDataF K K' β₀ βh ν).E2 y₀| ≤
          5 * κ * (|r| * ‖va‖) ∧
      |(matchDataF K K' β₀ βh ν).E3 (y₀ + r • va) - (matchDataF K K' β₀ βh ν).E3 y₀| ≤
          5 * κ * (|r| * ‖va‖) ∧
      |(matchDataF K K' β₀ βh ν).E4 (y₀ + r • va) - (matchDataF K K' β₀ βh ν).E4 y₀| ≤
          5 * κ * (|r| * ‖va‖) ∧
      |(matchDataF K K' β₀ βh ν).E5 (y₀ + r • va) - (matchDataF K K' β₀ βh ν).E5 y₀| ≤
          5 * κ * (|r| * ‖va‖) := by
    intro r hr
    obtain ⟨-, -, hb0', hdist, -⟩ := pt r hr
    have := H₀.E_lip hb0' hy₀b
    rw [hdist] at this
    exact this
  -- the five components
  have hD1 : |D.1| ≤ 5 * κ * ‖va‖ + ρ := by
    refine est (fun r => ((matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • va)).1)
      (fun _ => y₀.1 - 1) (fun M y => M.E1 y) D.1 d1 (hasDerivAt_const _ _) ?_ ?_
    · intro r hr
      obtain ⟨Hr, hbr, -⟩ := pt r hr
      obtain ⟨q1, -⟩ := Hr.Gt_eq hbr
      beta_reduce
      rw [q1, hc1]; ring
    · intro r hr
      obtain ⟨-, -, -, -, b1, -⟩ := pt r hr
      exact ⟨b1, (hElip r hr).1⟩
  have hD2 : |D.2.1| ≤ 5 * κ * ‖va‖ + ρ := by
    refine est (fun r => ((matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • va)).2.1)
      (fun _ => y₀.1 * (y₀.2.1 - innerC0) + innerC0) (fun M y => M.E2 y) D.2.1 d2
      (hasDerivAt_const _ _) ?_ ?_
    · intro r hr
      obtain ⟨Hr, hbr, -⟩ := pt r hr
      obtain ⟨-, q2, -⟩ := Hr.Gt_eq hbr
      beta_reduce
      have hc0 : (matchDataF K K' (β₀ + r) βh ν).c₀ = innerC0 := rfl
      rw [q2, hc1, hc2, hc0]; ring
    · intro r hr
      obtain ⟨-, -, -, -, -, b2, -⟩ := pt r hr
      exact ⟨b2, (hElip r hr).2.1⟩
  have hD3 : |D.2.2.1| ≤ 5 * κ * ‖va‖ + ρ := by
    refine est (fun r => ((matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • va)).2.2.1)
      (fun _ => cutZ βh * (log (y₀.2.2.1 + cutZ βh) - log (innerC0 / y₀.1 + cutZ βh + y₀.2.1)))
      (fun M y => M.E3 y) D.2.2.1 d3 (hasDerivAt_const _ _) ?_ ?_
    · intro r hr
      obtain ⟨Hr, hbr, -⟩ := pt r hr
      obtain ⟨-, -, q3, -⟩ := Hr.Gt_eq hbr
      beta_reduce
      have hh : (matchDataF K K' (β₀ + r) βh ν).hh (y₀ + r • va) = y₀.2.2.1 + cutZ βh := by
        simp only [MatchInputs.hh]; rw [hc3]; rfl
      have hm : (matchDataF K K' (β₀ + r) βh ν).mm (y₀ + r • va) =
          innerC0 / y₀.1 + cutZ βh + y₀.2.1 := by
        simp only [MatchInputs.mm]; rw [hc1, hc2]; rfl
      have hZr : (matchDataF K K' (β₀ + r) βh ν).Z = cutZ βh := rfl
      rw [q3, hh, hm, hZr]; ring
    · intro r hr
      obtain ⟨-, -, -, -, -, -, b3, -⟩ := pt r hr
      exact ⟨b3, (hElip r hr).2.2.1⟩
  -- the fourth component: the `β`-dependence of `Λ`
  have hlogA : AΛ ≤ log β₀ := by
    rw [← Real.log_exp AΛ]; exact Real.log_le_log (exp_pos _) (by linarith)
  have hβc : HasDerivAt (fun r : ℝ => β₀ + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add β₀
  have hac : HasDerivAt (fun r : ℝ => y₀.2.2.2.1 + r * va.2.2.2.1) va.2.2.2.1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const va.2.2.2.1).const_add y₀.2.2.2.1
    simpa using this
  have hΛd := hΛc ν hν innerC0 hβc hac (hasDerivAt_const (0 : ℝ) y₀.2.2.1)
    (show 0 < β₀ + 0 by linarith)
    (show AΛ ≤ y₀.2.2.2.1 + 0 * va.2.2.2.1 by
      rw [zero_mul, add_zero]; linarith [(abs_le.mp g4).1, S₀.hac₁])
    (show |y₀.2.2.1 - innerC0| ≤ 1 by linarith [g3])
  have hψ4 : HasDerivAt (fun r => log y₀.1 -
      LambdaM K K' (β₀ + r) ν innerC0 (y₀.2.2.2.1 + r * va.2.2.2.1) y₀.2.2.1) 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (log y₀.1)).fun_sub hΛd
    convert h using 1
    simp only [add_zero, zero_mul, mul_zero]
    have hAe : deriv (fun x => LambdaM K K' β₀ ν innerC0 x y₀.2.2.1) y₀.2.2.2.1 = A := rfl
    rw [hAe, hva4]
    field_simp
    ring
  have hD4 : |D.2.2.2.1| ≤ 5 * κ * ‖va‖ + ρ := by
    refine est (fun r => ((matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • va)).2.2.2.1)
      (fun r => log y₀.1 -
        LambdaM K K' (β₀ + r) ν innerC0 (y₀.2.2.2.1 + r * va.2.2.2.1) y₀.2.2.1)
      (fun M y => M.E4 y) D.2.2.2.1 d4 hψ4 ?_ ?_
    · intro r hr
      obtain ⟨Hr, hbr, -⟩ := pt r hr
      obtain ⟨-, -, -, q4, -⟩ := Hr.Gt_eq hbr
      beta_reduce
      have hΛr : (matchDataF K K' (β₀ + r) βh ν).Λ (y₀.2.2.2.1 + r * va.2.2.2.1) y₀.2.2.1 =
          LambdaM K K' (β₀ + r) ν innerC0 (y₀.2.2.2.1 + r * va.2.2.2.1) y₀.2.2.1 := rfl
      rw [q4, hc1, hc4, hc3, hΛr]; ring
    · intro r hr
      obtain ⟨-, -, -, -, -, -, -, b4, -⟩ := pt r hr
      exact ⟨b4, (hElip r hr).2.2.2.1⟩
  -- the fifth component: `w_*`
  have hws : HasDerivAt (fun a => log (ν * Pstar a ^ 2 / 2)) W y₀.2.2.2.1 := H₀.hw _ ha₀
  have hws' : HasDerivAt (fun a => log (ν * Pstar a ^ 2 / 2)) W
      (y₀.2.2.2.1 + 0 * va.2.2.2.1) := by
    rw [zero_mul, add_zero]; exact hws
  have hcomp0 := hws'.comp (0 : ℝ) hac
  have hcomp : HasDerivAt (fun r => log (ν * Pstar (y₀.2.2.2.1 + r * va.2.2.2.1) ^ 2 / 2))
      (W * va.2.2.2.1) 0 := hcomp0
  have h5a : HasDerivAt (fun r : ℝ => y₀.2.2.2.2 + r * va.2.2.2.2) va.2.2.2.2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const va.2.2.2.2).const_add y₀.2.2.2.2
    simpa using this
  set C5 := (innerC0 + cutZ βh) / cutZ βh + (y₀.1 - 1) + y₀.1 * y₀.2.1 / cutZ βh -
    2 * log y₀.1 / cutZ βh with hC5
  have hψ5 : HasDerivAt (fun r => (y₀.2.2.2.2 + r * va.2.2.2.2) -
      log (ν * Pstar (y₀.2.2.2.1 + r * va.2.2.2.1) ^ 2 / 2) / cutZ βh + C5) 0 0 := by
    have h := (h5a.fun_sub (hcomp.div_const (cutZ βh))).add_const C5
    convert h using 1
    rw [hva5, hva4]
    ring
  have hD5 : |D.2.2.2.2| ≤ 5 * κ * ‖va‖ + ρ := by
    refine est (fun r => ((matchDataF K K' (β₀ + r) βh ν).Gt (y₀ + r • va)).2.2.2.2)
      (fun r => (y₀.2.2.2.2 + r * va.2.2.2.2) -
        log (ν * Pstar (y₀.2.2.2.1 + r * va.2.2.2.1) ^ 2 / 2) / cutZ βh + C5)
      (fun M y => M.E5 y) D.2.2.2.2 d5 hψ5 ?_ ?_
    · intro r hr
      obtain ⟨Hr, hbr, -⟩ := pt r hr
      obtain ⟨-, -, -, -, q5⟩ := Hr.Gt_eq hbr
      beta_reduce
      rw [q5, matchDataF_lead5, hc1, hc2, hc4, hc5, hC5]
      ring
    · intro r hr
      obtain ⟨-, -, -, -, -, -, -, -, b5⟩ := pt r hr
      exact ⟨b5, (hElip r hr).2.2.2.2⟩
  -- conclusion
  have hDn : ‖D‖ ≤ 5 * κ * ‖va‖ + ρ := norm5_le hD1 hD2 hD3 hD4 hD5
  have hfin : fcErrK K K' β₀ κc ν = 10 * (5 * κ * (21 / 10) / β₀ + ρ) := rfl
  rw [hfin]
  have k1 : 5 * κ * ‖va‖ ≤ 5 * κ * (21 / 10 / β₀) :=
    mul_le_mul_of_nonneg_left hvan (by positivity)
  have k2 : 5 * κ * (21 / 10 / β₀) = 5 * κ * (21 / 10) / β₀ := by ring
  calc ‖v - va‖ ≤ 10 * ‖D‖ := hvD
    _ ≤ 10 * (5 * κ * ‖va‖ + ρ) := by linarith
    _ ≤ 10 * (5 * κ * (21 / 10) / β₀ + ρ) := by linarith


/-- The velocity of the fixed-cut branch at the cut `β₀e^{1/24}`. -/
theorem fixedCut_velocity (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ v : V5,
      HasDerivAt (fun β => rcY K K' β (β₀ * exp (1 / 24)) ν (mZero K K' β ν)) v β₀ ∧
      ‖v - fcVa K K' β₀ ν‖ ≤ fcErr K K' β₀ ν ∧ β₀ * fcErr K K' β₀ ν ≤ 1 / 8 ∧
      |fcA K K' β₀ ν + 1 / 2| ≤ 1 / 100 ∧ |fcW K K' β₀ ν| ≤ 2 ∧
      100 ≤ cutZ (β₀ * exp (1 / 24)) := by
  obtain ⟨β₁, h⟩ := fixedCut_velocityK hF
  exact ⟨β₁, fun β₀ hβ₀ ν hν => h β₀ hβ₀ (1 / 24) ⟨by norm_num, le_rfl⟩ ν hν⟩

set_option maxHeartbeats 16000000 in
/-- **Corollary `cutv3:global-C1` for the constructed family, pointwise.** At every sufficiently
large `β₀`, uniformly in `ν ∈ [1/2, 1]`, the parameters `a(β)`, `η_z(β)` of the matching zero,
the coefficient `μ(β) = μ_K(a(β), η_z(β))` and the scale `P_b(β) = P_*(a(β))` are differentiable
at `β₀`, with `9/5 ≤ β₀a' ≤ 11/5`, `|β₀η_z'| ≤ 1/8`, `|β₀μ'| ≤ 5μ`, `|β₀P_b'| ≤ 3P_b`. -/
theorem fixedCut_C1 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ a' z' μ' P' : ℝ,
      HasDerivAt (fun β => (mZero K K' β ν).2.2.2.1) a' β₀ ∧ 9 / 5 ≤ β₀ * a' ∧
        β₀ * a' ≤ 11 / 5 ∧
      HasDerivAt (fun β => (mZero K K' β ν).2.2.1) z' β₀ ∧ |β₀ * z'| ≤ 1 / 8 ∧
      HasDerivAt (fun β => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) μ' β₀ ∧
        |β₀ * μ'| ≤ 5 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 ∧
        0 < mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 ∧
      HasDerivAt (fun β => Pstar (mZero K K' β ν).2.2.2.1) P' β₀ ∧
        |β₀ * P'| ≤ 3 * Pstar (mZero K K' β₀ ν).2.2.2.1 ∧
        0 < Pstar (mZero K K' β₀ ν).2.2.2.1 := by
  obtain ⟨βV, hV⟩ := fixedCut_velocity hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  refine ⟨max (max βV βZ) (max βI (exp Aμ)), fun β₀ hβ₀ ν hν => ?_⟩
  have hm1 := le_max_left (max βV βZ) (max βI (exp Aμ))
  have hm2 := le_max_right (max βV βZ) (max βI (exp Aμ))
  have hV' : βV ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm1) hβ₀
  have hZ' : βZ ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm1) hβ₀
  have hI' : βI ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm2) hβ₀
  have hE' : exp Aμ ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm2) hβ₀
  have hb0 : 0 < β₀ := lt_of_lt_of_le (exp_pos _) hE'
  obtain ⟨v, hv, hvb, hEr, hAb, hWb, hZ100⟩ := hV β₀ hV' ν hν
  have I := hI β₀ hI' β₀ hb0 (by simp) ν hν
  have S := I.S
  obtain ⟨hy, -⟩ := hZ β₀ hZ' ν hν
  have hya : |(mZero K K' β₀ ν).2.2.2.1 - mAc K K' β₀ ν| ≤ 1 := hy.2.2.2.1
  have hyz : |(mZero K K' β₀ ν).2.2.1 - innerC0| ≤ 1 := hy.2.2.1
  have hawin : (mZero K K' β₀ ν).2.2.2.1 ∈ Icc (mAc K K' β₀ ν - 1) (mAc K K' β₀ ν + 1) :=
    ⟨by linarith [(abs_le.mp hya).1], by linarith [(abs_le.mp hya).2]⟩
  have hzwin : (mZero K K' β₀ ν).2.2.1 ∈ Icc (innerC0 - 1) (innerC0 + 1) :=
    ⟨by linarith [(abs_le.mp hyz).1], by linarith [(abs_le.mp hyz).2]⟩
  have hlogμ : Aμ ≤ log β₀ := by
    rw [← Real.log_exp Aμ]; exact Real.log_le_log (exp_pos _) hE'
  have ha_ge : log β₀ ≤ (mZero K K' β₀ ν).2.2.2.1 := by linarith [S.hac₁, hawin.1]
  have hlog6 := S.hlog
  -- the derivatives of `a` and `η_z`
  obtain ⟨-, -, d3, d4, -⟩ := hasDerivAt_comp5 hv
  have da : HasDerivAt (fun β => (mZero K K' β ν).2.2.2.1) v.2.2.2.1 β₀ := d4
  have dz : HasDerivAt (fun β => (mZero K K' β ν).2.2.1) v.2.2.1 β₀ := d3
  obtain ⟨-, -, c3, c4, -⟩ := le_dist5 v (fcVa K K' β₀ ν)
  rw [dist_eq_norm] at c3 c4
  have hva3 : (fcVa K K' β₀ ν).2.2.1 = 0 := rfl
  have hva4 : (fcVa K K' β₀ ν).2.2.2.1 = -1 / (β₀ * fcA K K' β₀ ν) := rfl
  set A := fcA K K' β₀ ν with hAdef
  have hA0 : A < 0 := by linarith [(abs_le.mp hAb).2]
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hAb).2]
  have hA51 : -A ≤ 51 / 100 := by linarith [(abs_le.mp hAb).1]
  have hAne : A ≠ 0 := hA0.ne
  have e4 : β₀ * (-1 / (β₀ * A)) = 1 / -A := by
    field_simp <;> ring
  have hinv1 : 100 / 51 ≤ 1 / -A := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hinv2 : 1 / -A ≤ 100 / 49 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hd4 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ 1 / 8 := by
    rw [← e4, ← hva4, ← mul_sub, abs_mul, abs_of_pos hb0]
    exact (mul_le_mul_of_nonneg_left (c4.trans hvb) hb0.le).trans hEr
  have hd3 : |β₀ * v.2.2.1| ≤ 1 / 8 := by
    have : v.2.2.1 = v.2.2.1 - (fcVa K K' β₀ ν).2.2.1 := by rw [hva3, sub_zero]
    rw [this, abs_mul, abs_of_pos hb0]
    exact (mul_le_mul_of_nonneg_left (c3.trans hvb) hb0.le).trans hEr
  have ha1 : 9 / 5 ≤ β₀ * v.2.2.2.1 := by linarith [(abs_le.mp hd4).1]
  have ha2 : β₀ * v.2.2.2.1 ≤ 11 / 5 := by linarith [(abs_le.mp hd4).2]
  -- `μ`
  obtain ⟨μ', hμd, hμb⟩ := hμc ν hν innerC0 da dz (by linarith) hyz
  have hμpos := (I.hμ _ hawin _ hzwin).1
  -- `P_b`
  have ha0 : 0 < (mZero K K' β₀ ν).2.2.2.1 := by linarith
  have hPd0 := (hasDerivAt_Pstar ha0).comp β₀ da
  have hPd : HasDerivAt (fun β => Pstar (mZero K K' β ν).2.2.2.1)
      ((Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) *
        v.2.2.2.1) β₀ := hPd0
  have hPpos : 0 < Pstar (mZero K K' β₀ ν).2.2.2.1 := Pstar_pos ha0
  refine ⟨v.2.2.2.1, v.2.2.1, μ', (Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) *
    v.2.2.2.1, da, ha1, ha2, dz, hd3, hμd, ?_, hμpos, hPd, ?_, hPpos⟩
  · -- `|β₀μ'| ≤ 5μ`
    have h1 : |β₀ * μ'| ≤ 2 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 *
        (|β₀ * v.2.2.2.1| + |β₀ * v.2.2.1|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb0]
      have := mul_le_mul_of_nonneg_left hμb hb0.le
      have e : β₀ * (2 * muK K ν innerC0 (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 * (|v.2.2.2.1| + |v.2.2.1|)) =
          2 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 * (β₀ * |v.2.2.2.1| + β₀ * |v.2.2.1|) := by
        simp only [mMu]; ring
      linarith
    have h2 : |β₀ * v.2.2.2.1| ≤ 11 / 5 := abs_le.mpr ⟨by linarith, ha2⟩
    have h3 : 2 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 * (|β₀ * v.2.2.2.1| + |β₀ * v.2.2.1|) ≤
        2 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 * (11 / 5 + 1 / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · -- `|β₀P_b'| ≤ 3P_b`
    have hP10 : 10 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by
      have h1 := (S.hPwin _ hawin).1
      have h2 := S.hPc₁
      have hac := S.hac₁
      have hβ1 : 1 ≤ β₀ := S.hβ
      have : 320 ≤ β₀ * mAc K K' β₀ ν := by nlinarith
      linarith
    have hfrac : 1 / (2 * (mZero K K' β₀ ν).2.2.2.1) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hfrac0 : 0 ≤ 1 / (2 * (mZero K K' β₀ ν).2.2.2.1) := by positivity
    have hpos : 0 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1 := by positivity
    rw [show β₀ * ((Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) * v.2.2.2.1) =
        (Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) * (β₀ * v.2.2.2.1) by ring,
      abs_mul, abs_of_nonneg hpos, abs_of_pos (by linarith)]
    have h1 : (Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) * (β₀ * v.2.2.2.1) ≤
        (Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) + 1) * (11 / 5) :=
      mul_le_mul_of_nonneg_left ha2 hpos
    have h2 : Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / (2 * (mZero K K' β₀ ν).2.2.2.1)) ≤
        Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 / 2 + 1 / 200) :=
      mul_le_mul_of_nonneg_left (by linarith) hPpos.le
    nlinarith

/-- Lipschitz bound from local derivatives with a uniform bound on an interval. -/
lemma lip_of_local_deriv {g : ℝ → ℝ} {lo hi C x y : ℝ}
    (h : ∀ t ∈ Icc lo hi, ∃ D, HasDerivAt g D t ∧ |D| ≤ C) (hx : x ∈ Icc lo hi)
    (hy : y ∈ Icc lo hi) : |g y - g x| ≤ C * |y - x| := by
  have h1 : ∀ t ∈ Icc lo hi, HasDerivAt g (deriv g t) t := fun t ht => by
    obtain ⟨D, hD, -⟩ := h t ht; rw [hD.deriv]; exact hD
  have h2 : ∀ t ∈ Icc lo hi, |deriv g t| ≤ C := fun t ht => by
    obtain ⟨D, hD, hb⟩ := h t ht; rw [hD.deriv]; exact hb
  exact abs_sub_le_of_deriv_Icc h1 h2 hx hy

set_option maxHeartbeats 8000000 in
/-- **Corollary `cutv3:global-C1` for the constructed family, global form.** For all large `β`,
uniformly in `ν ∈ [1/2, 1]`: `a(β)` is strictly increasing, and `log μ(β)`, `log P_b(β)` are
Lipschitz in `log β` with constants `5` and `3`. -/
theorem fixedCut_global (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      StrictMonoOn (fun β => (mZero K K' β ν).2.2.2.1) (Ici β₁) ∧
      ∀ β β' : ℝ, β₁ ≤ β → β₁ ≤ β' →
        |log (mMu K ν (mZero K K' β' ν).2.2.2.1 (mZero K K' β' ν).2.2.1) -
            log (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)| ≤
          5 * |log β' - log β| ∧
        |log (Pstar (mZero K K' β' ν).2.2.2.1) - log (Pstar (mZero K K' β ν).2.2.2.1)| ≤
          3 * |log β' - log β| := by
  obtain ⟨β₀, h⟩ := fixedCut_C1 hF
  refine ⟨max β₀ 1, lt_max_of_lt_right one_pos, fun ν hν => ⟨?_, ?_⟩⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      obtain ⟨a', -, -, -, ha, -⟩ := h x (le_trans (le_max_left _ _) hx) ν hν
      exact ha.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : max β₀ 1 ≤ x := le_of_lt hx
      obtain ⟨a', -, -, -, ha, ha1, -⟩ := h x (le_trans (le_max_left _ _) hx') ν hν
      rw [ha.deriv]
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx')
      by_contra hneg
      push_neg at hneg
      have : x * a' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le hneg
      linarith
  · intro β β' hβ hβ'
    have hb : 0 < β := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hβ)
    have hb' : 0 < β' := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hβ')
    set lo := min (log β) (log β') with hlo
    set hi := max (log β) (log β') with hhi
    have hlo1 : log (max β₀ 1) ≤ lo :=
      le_min (Real.log_le_log (by positivity) hβ) (Real.log_le_log (by positivity) hβ')
    have hexp : ∀ t ∈ Icc lo hi, max β₀ 1 ≤ exp t := by
      intro t ht
      have := Real.exp_le_exp.mpr (hlo1.trans ht.1)
      rwa [Real.exp_log (by positivity)] at this
    have hxm : log β ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hym : log β' ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
    constructor
    · have hl := lip_of_local_deriv (g := fun s => log (mMu K ν (mZero K K' (exp s) ν).2.2.2.1
        (mZero K K' (exp s) ν).2.2.1)) (C := 5) (fun t ht => ?_) hxm hym
      · simp only [Real.exp_log hb, Real.exp_log hb'] at hl
        exact hl
      · have het := hexp t ht
        obtain ⟨a', z', μ', P', -, -, -, -, -, hμd, hμb, hμ0, -⟩ :=
          h (exp t) (le_trans (le_max_left _ _) het) ν hν
        have hcomp0 := (hμd.comp t (Real.hasDerivAt_exp t)).log hμ0.ne'
        have hcomp : HasDerivAt (fun s => log (mMu K ν (mZero K K' (exp s) ν).2.2.2.1
            (mZero K K' (exp s) ν).2.2.1)) (μ' * exp t / mMu K ν (mZero K K' (exp t) ν).2.2.2.1
            (mZero K K' (exp t) ν).2.2.1) t := hcomp0
        refine ⟨_, hcomp, ?_⟩
        rw [abs_div, abs_of_pos hμ0, div_le_iff₀ hμ0, mul_comm μ' (exp t)]
        exact hμb
    · have hl := lip_of_local_deriv (g := fun s => log (Pstar (mZero K K' (exp s) ν).2.2.2.1))
        (C := 3) (fun t ht => ?_) hxm hym
      · simp only [Real.exp_log hb, Real.exp_log hb'] at hl
        exact hl
      · have het := hexp t ht
        obtain ⟨a', z', μ', P', -, -, -, -, -, -, -, -, hPd, hPb, hP0⟩ :=
          h (exp t) (le_trans (le_max_left _ _) het) ν hν
        have hcomp0 := (hPd.comp t (Real.hasDerivAt_exp t)).log hP0.ne'
        have hcomp : HasDerivAt (fun s => log (Pstar (mZero K K' (exp s) ν).2.2.2.1))
            (P' * exp t / Pstar (mZero K K' (exp t) ν).2.2.2.1) t := hcomp0
        refine ⟨_, hcomp, ?_⟩
        rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0, mul_comm P' (exp t)]
        exact hPb

end ThermoBlowup
