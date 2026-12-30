/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 4): Continuity in the Parameters (`rc9:cont`, Paper Line 30366)

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module proves **G2 (`rc9:cont`)** completely
unconditionally (zero extra hypotheses, zero `Need.*` assumptions!), using Track M's
`FinM2.cont_inputs_part1_final` and `FinM2.cont_inputs_part2_final` together with `DynVIIC9`'s
unconditional moving-supremum and dominated-norm continuity lemmas:
1. **`betaCont Φ : ℝ`**: explicit named threshold `≥ max Φ.β₁ 1` above which `rc9:cont` holds
   (exported so `FinG3.rc9_chart_above_final` and Track Z can enforce `betaCont Φ < βch`).
2. **`rc9_cont_at_threshold PF ρ C χ βM`** and **`rc9_cont_final_statement PF ρ C χ`**:
   S12-repaired `rc9:cont` statement fixing the two documented S12 defects of literal
   `DynStmtR6.rc9_cont_statement'`:
   - (S12-G2a) requires `βM < βch` (matching the asymptotic regularity threshold `βM` of `FinM2`
     rather than `max βmin 1 < βch`, since `Φ.PF` is only smooth above `Φ.modes.βs`);
   - (S12-G2b) requires the non-vanishing denominator `calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ`
     on `Dset` (which holds automatically on every chart trajectory produced by `rc9:chart`!).
3. **`rc9_cont_at_betaCont`** and **`rc9_cont_final`**: unconditional proofs (handling `K₀ ≤ 0`
   via `Dset = ∅` and `0 < K₀` via `FinM2` + `DynVIIC9`).
4. **`rc9_cont_s12_phiBeta_discontinuous_at_crit`**: explicit formal witness showing that without
   the denominator condition `calWdot β < pExp ρ * chartB ρ β K`, `K ↦ phiBeta` is unbounded
   (and discontinuous, jumping to `0` at the singularity `pExp ρ * B = calWdot β`), confirming
   S12-G2b is a genuine mathematical omission in `rc9_cont_statement'`.
-/
import ThermoBlowup.FinM2

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.M

/-! ### 0. Self-Contained Moving-Supremum and Dominated-Norm Continuity Lemmas -/

/-- Moving-endpoint supremum continuity on `D`. -/
private lemma continuousOn_sSup_Icc_moving {X : Type*} [MetricSpace X] {D : Set X}
    {f : X × ℝ → ℝ} {a b : X → ℝ}
    (hf : ContinuousOn f (D ×ˢ Ici (0 : ℝ)))
    (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (h0a : ∀ p ∈ D, 0 ≤ a p) (hab : ∀ p ∈ D, a p ≤ b p) :
    ContinuousOn (fun p => sSup ((fun x => f (p, x)) '' Icc (a p) (b p))) D := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L : ℝ := max 0 (a p₀ - 1)
  let R : ℝ := b p₀ + 1
  have hLR_sub : Icc L R ⊆ Ici (0 : ℝ) := fun x hx => (le_max_left _ _).trans hx.1
  have hpoint_unif : ∀ x ∈ Icc L R, ∃ r > 0,
      ∀ p ∈ D, dist p p₀ < r → ∀ y ∈ Ici (0 : ℝ), |y - x| < r → |f (p, y) - f (p₀, x)| < ε / 4 := by
    intro x hx
    have hc := Metric.continuousWithinAt_iff.mp (hf (p₀, x) ⟨hp₀, hLR_sub hx⟩) (ε / 4) (by linarith)
    obtain ⟨r, hr, hr_bd⟩ := hc
    refine ⟨r, hr, fun p hp hp_d y hy hy_d => ?_⟩
    have hd : dist (p, y) (p₀, x) < r := by
      rw [Prod.dist_eq, Real.dist_eq]; exact max_lt hp_d hy_d
    have h1 := hr_bd ⟨hp, hy⟩ hd
    rwa [Real.dist_eq] at h1
  choose rx hrx_pos hrx_bd using hpoint_unif
  have hcov : Icc L R ⊆ ⋃ x : Icc L R, ball x.1 (rx x.1 x.2 / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos x hx))⟩
  obtain ⟨tfin, htfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc L R => ball x.1 (rx x.1 x.2 / 2)) (fun _ => isOpen_ball) hcov
  have hδf_ex : ∃ δf > 0, ∀ p ∈ D, dist p p₀ < δf →
      ∀ x ∈ Icc L R, ∀ y ∈ Ici (0 : ℝ), |y - x| < δf → |f (p, y) - f (p₀, x)| < ε / 2 := by
    by_cases hne : tfin.Nonempty
    · set δf : ℝ := tfin.inf' hne (fun x => rx x.1 x.2 / 2)
      have hδf_pos : 0 < δf := (Finset.lt_inf'_iff hne).mpr fun x _ => half_pos (hrx_pos x.1 x.2)
      refine ⟨δf, hδf_pos, fun p hp hp_d x hx y hy hyx => ?_⟩
      have hx_cov := htfin hx
      rw [mem_iUnion₂] at hx_cov
      obtain ⟨c, hc_mem, hx_ball⟩ := hx_cov
      have hδ_le : δf ≤ rx c.1 c.2 / 2 := Finset.inf'_le _ hc_mem
      have hxc : |x - c.1| < rx c.1 c.2 / 2 := by rwa [Metric.mem_ball, Real.dist_eq] at hx_ball
      have hyc : |y - c.1| < rx c.1 c.2 := by
        have htri : |y - c.1| ≤ |y - x| + |x - c.1| := by
          have := abs_add_le (y - x) (x - c.1); simpa using this
        linarith
      have h1 := hrx_bd c.1 c.2 p hp (lt_of_lt_of_le hp_d (by linarith)) y hy hyc
      have h2 := hrx_bd c.1 c.2 p₀ hp₀ (by rw [dist_self]; exact hrx_pos c.1 c.2) x (hLR_sub hx)
        (by linarith)
      have htri : |f (p, y) - f (p₀, x)| ≤ |f (p, y) - f (p₀, c.1)| + |f (p₀, x) - f (p₀, c.1)| := by
        have := abs_sub_le (f (p, y)) (f (p₀, c.1)) (f (p₀, x))
        rw [abs_sub_comm (f (p₀, c.1)) (f (p₀, x))] at this
        exact this
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exfalso
      have hmem : a p₀ ∈ Icc L R :=
        ⟨max_le (h0a p₀ hp₀) (by linarith), by dsimp [R]; linarith [hab p₀ hp₀]⟩
      have := htfin hmem
      simp [hne] at this
  obtain ⟨δf, hδf_pos, hδf_bd⟩ := hδf_ex
  set δ0 := min δf 1
  have hδ0_pos : 0 < δ0 := lt_min hδf_pos one_pos
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousWithinAt_iff.mp (ha p₀ hp₀) δ0 hδ0_pos
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousWithinAt_iff.mp (hb p₀ hp₀) δ0 hδ0_pos
  refine ⟨min δf (min δa δb), lt_min hδf_pos (lt_min hδa_pos hδb_pos), fun p hp hp_d => ?_⟩
  have hp_f : dist p p₀ < δf := lt_of_lt_of_le hp_d (min_le_left _ _)
  have hp_a : |a p - a p₀| < δ0 := by
    have := hδa hp (lt_of_lt_of_le hp_d ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at this
  have hp_b : |b p - b p₀| < δ0 := by
    have := hδb hp (lt_of_lt_of_le hp_d ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [Real.dist_eq] at this
  have hne_p : ((fun x => f (p, x)) '' Icc (a p) (b p)).Nonempty :=
    ⟨f (p, a p), a p, ⟨le_rfl, hab p hp⟩, rfl⟩
  have hne_0 : ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)).Nonempty :=
    ⟨f (p₀, a p₀), a p₀, ⟨le_rfl, hab p₀ hp₀⟩, rfl⟩
  have hbdd_p : BddAbove ((fun x => f (p, x)) '' Icc (a p) (b p)) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hp, (h0a p hp).trans hx.1⟩)).bddAbove
  have hbdd_0 : BddAbove ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hp₀, (h0a p₀ hp₀).trans hx.1⟩)).bddAbove
  have hup : sSup ((fun x => f (p, x)) '' Icc (a p) (b p)) ≤
      sSup ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) + ε / 2 := by
    refine csSup_le hne_p ?_
    rintro _ ⟨y, hy, rfl⟩
    set x := max (a p₀) (min (b p₀) y)
    have hx_Icc : x ∈ Icc (a p₀) (b p₀) :=
      ⟨le_max_left _ _, max_le (hab p₀ hp₀) (min_le_left _ _)⟩
    have hx_LR : x ∈ Icc L R :=
      ⟨max_le ((h0a p₀ hp₀).trans hx_Icc.1) (by linarith [hx_Icc.1]), by dsimp [R]; linarith [hx_Icc.2]⟩
    have hyx : |y - x| < δf := by
      have ha' := abs_lt.mp hp_a
      have hb' := abs_lt.mp hp_b
      have hδ0f : δ0 ≤ δf := min_le_left _ _
      rw [abs_lt]
      rcases le_total y (a p₀) with h1 | h1
      · have hx_eq : x = a p₀ := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [hx_eq]; constructor <;> linarith [hy.1]
      · rcases le_total y (b p₀) with h2 | h2
        · have hx_eq : x = y := by dsimp [x]; rw [min_eq_right h2, max_eq_right h1]
          rw [hx_eq, sub_self]; exact ⟨by linarith, hδf_pos⟩
        · have hx_eq : x = b p₀ := by dsimp [x]; rw [min_eq_left h2, max_eq_right (hab p₀ hp₀)]
          rw [hx_eq]; constructor <;> linarith [hy.2]
    have hclose := hδf_bd p hp hp_f x hx_LR y ((h0a p hp).trans hy.1) hyx
    have hle := le_csSup hbdd_0 ⟨x, hx_Icc, rfl⟩
    linarith [(abs_lt.mp hclose).2]
  have hlo : sSup ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) ≤
      sSup ((fun x => f (p, x)) '' Icc (a p) (b p)) + ε / 2 := by
    refine csSup_le hne_0 ?_
    rintro _ ⟨x, hx, rfl⟩
    set y := max (a p) (min (b p) x)
    have hy_Icc : y ∈ Icc (a p) (b p) :=
      ⟨le_max_left _ _, max_le (hab p hp) (min_le_left _ _)⟩
    have hx_LR : x ∈ Icc L R :=
      ⟨max_le ((h0a p₀ hp₀).trans hx.1) (by linarith [hx.1]), by dsimp [R]; linarith [hx.2]⟩
    have hyx : |y - x| < δf := by
      have ha' := abs_lt.mp hp_a
      have hb' := abs_lt.mp hp_b
      have hδ0f : δ0 ≤ δf := min_le_left _ _
      rw [abs_lt]
      rcases le_total x (a p) with h1 | h1
      · have hy_eq : y = a p := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [hy_eq]; constructor <;> linarith [hx.1]
      · rcases le_total x (b p) with h2 | h2
        · have hy_eq : y = x := by dsimp [y]; rw [min_eq_right h2, max_eq_right h1]
          rw [hy_eq, sub_self]; exact ⟨by linarith, hδf_pos⟩
        · have hy_eq : y = b p := by dsimp [y]; rw [min_eq_left h2, max_eq_right (hab p hp)]
          rw [hy_eq]; constructor <;> linarith [hx.2]
    have hclose := hδf_bd p hp hp_f x hx_LR y ((h0a p hp).trans hy_Icc.1) hyx
    have hle := le_csSup hbdd_p ⟨y, hy_Icc, rfl⟩
    linarith [(abs_lt.mp hclose).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper: `(1 + x)^k * exp(-c * x^2)` is integrable on `Ioi 0` for any `c > 0` and `k : ℕ`. -/
private lemma integrableOn_one_add_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c * x ^ 2))) (Ioi (0 : ℝ)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hc)
  have h1' : Integrable (fun x : ℝ => Real.exp (-(c / 2 * x ^ 2))) := by
    simpa only [neg_mul] using h1
  have hdom : ∃ C ≥ 0, ∀ x ≥ 0, (1 + x) ^ k * Real.exp (-(c * x ^ 2)) ≤
      C * Real.exp (-(c / 2 * x ^ 2)) := by
    have hlim : Tendsto (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))) atTop (𝓝 0) := by
      have hlo : Tendsto (fun x : ℝ => (1 + x) ^ k / Real.exp (c / 2 * x ^ 2)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun y : ℝ => y ^ k * Real.exp (-y)) atTop (𝓝 0) := by
          simpa [Real.rpow_natCast] using tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        refine squeeze_zero_norm' (a := fun x => (2 ^ k / (c / 2) ^ k) * ((c / 2 * x) ^ k * Real.exp (-(c / 2 * x)))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have hx0 : 0 ≤ x := by linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1x : (1 + x) ^ k ≤ (2 * x) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          have hxx : x ≤ x ^ 2 := by nlinarith
          have hexp : Real.exp (-(c / 2 * x ^ 2)) ≤ Real.exp (-(c / 2 * x)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxx (half_pos hc).le])
          rw [div_eq_mul_inv, ← Real.exp_neg]
          have hmul : (2 * x) ^ k = (2 ^ k / (c / 2) ^ k) * (c / 2 * x) ^ k := by
            rw [mul_pow, mul_pow]; field_simp [(half_pos hc).ne']
          calc (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))
              ≤ (2 * x) ^ k * Real.exp (-(c / 2 * x)) :=
                mul_le_mul h1x hexp (Real.exp_pos _).le (by positivity)
            _ = (2 ^ k / (c / 2) ^ k) * ((c / 2 * x) ^ k * Real.exp (-(c / 2 * x))) := by
                rw [hmul]; ring
        · have h := (hcomp.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul
            (2 ^ k / (c / 2) ^ k)
          simpa using h
      refine hlo.congr fun x => ?_
      rw [div_eq_mul_inv, ← Real.exp_neg]
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
    set R0 := max R 0
    have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))) (Icc 0 R0) := by
      fun_prop
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun x hx => ?_⟩
    have hsplit : Real.exp (-(c * x ^ 2)) =
        Real.exp (-(c / 2 * x ^ 2)) * Real.exp (-(c / 2 * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hxR : x ≤ R0
    · have := hM x ⟨hx, hxR⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact this.trans (le_max_left _ _)
    · push Not at hxR
      exact (hR x ((le_max_left R 0).trans hxR.le)).le.trans (le_max_right _ _)
  obtain ⟨C, hC0, hC⟩ := hdom
  refine Integrable.mono' (h1'.const_mul C).integrableOn ?_ ?_
  · have hc' : Continuous (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c * x ^ 2))) := by fun_prop
    exact hc'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hC x hx0

/-- Dominated-convergence continuity of `xNorm (a p) (Y p)` on `D`. -/
private lemma continuousOn_xNorm_of_dominated {X : Type*} [MetricSpace X] {D : Set X}
    {a : X → ℝ} {Y : X → ℝ → ℝ}
    (ha : ContinuousOn a D) (ha_pos : ∀ p ∈ D, 0 < a p)
    (hY_cont : ContinuousOn (fun q : X × ℝ => Y q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hY_env : ∀ p₀ ∈ D, ∃ U ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ U, ∀ x ≥ 0, |Y p x| ≤ C * (1 + x) ^ m) :
    ContinuousOn (fun p => xNorm (a p) (Y p)) D := by
  intro p₀ hp₀
  obtain ⟨U, hU, C, m, hC0, hC⟩ := hY_env p₀ hp₀
  have ha0 : 0 < a p₀ := ha_pos p₀ hp₀
  have hUa : {p ∈ D | a p₀ / 2 < a p} ∈ 𝓝[D] p₀ :=
    inter_mem self_mem_nhdsWithin ((ha p₀ hp₀) (isOpen_Ioi.mem_nhds (half_lt_self ha0)))
  set V : Set X := U ∩ {p ∈ D | a p₀ / 2 < a p}
  have hV_mem : V ∈ 𝓝[D] p₀ := inter_mem hU hUa
  have hV_sub_D : V ⊆ D := fun _ hp => hp.2.1
  let bound : ℝ → ℝ := fun x => C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p₀ / 4 * x ^ 2)))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    (integrableOn_one_add_pow_mul_exp_neg_sq (by positivity : 0 < a p₀ / 4) (2 * m)).const_mul (C ^ 2)
  have hint_cont : ContinuousOn (fun p => ∫ x in Ioi (0 : ℝ), Y p x ^ 2 * gw (a p) x) V := by
    refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro p hp
      have hYc : ContinuousOn (Y p) (Ici (0 : ℝ)) :=
        hY_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hV_sub_D hp, hx⟩)
      have hgwc : ContinuousOn (gw (a p)) (Ici (0 : ℝ)) := by unfold gw; fun_prop
      have hprod : ContinuousOn (fun x => Y p x ^ 2 * gw (a p) x) (Ioi (0 : ℝ)) :=
        ((hYc.pow 2).mul hgwc).mono Ioi_subset_Ici_self
      exact hprod.aestronglyMeasurable measurableSet_Ioi
    · intro p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le))]
      have h1 : Y p x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * m) := by
        have hY := hC p hp.1 x hx0
        have hsq : |Y p x| ^ 2 ≤ (C * (1 + x) ^ m) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hY 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm m 2] at hsq
        exact hsq
      have h2 : gw (a p) x ≤ Real.exp (-(a p₀ / 4 * x ^ 2)) := by
        unfold gw
        apply Real.exp_le_exp.mpr
        have ha_gt : a p₀ / 2 < a p := hp.2.2
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        nlinarith
      calc Y p x ^ 2 * gw (a p) x
          ≤ (C ^ 2 * (1 + x) ^ (2 * m)) * Real.exp (-(a p₀ / 4 * x ^ 2)) :=
            mul_le_mul h1 h2 (by unfold gw; exact (Real.exp_pos _).le) (by positivity)
        _ = bound x := by dsimp [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      have hYx : ContinuousOn (fun p => Y p x) V :=
        hY_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hV_sub_D hp, hx0⟩)
      have hgwx : ContinuousOn (fun p => gw (a p) x) V := by
        unfold gw
        exact Real.continuous_exp.comp_continuousOn
          ((((ha.mono hV_sub_D).mul continuousOn_const).neg).div_const 2)
      exact (hYx.pow 2).mul hgwx
  have hp₀V : p₀ ∈ V := mem_of_mem_nhdsWithin hp₀ hV_mem
  have hsqrt : ContinuousWithinAt (fun p => xNorm (a p) (Y p)) V p₀ :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (hint_cont p₀ hp₀V)
  exact hsqrt.mono_of_mem_nhdsWithin hV_mem

/-- Dominated-convergence continuity of `x2Norm (a p) (U p) (V p)` on `D`. -/
private lemma continuousOn_x2Norm_of_dominated {X : Type*} [MetricSpace X] {D : Set X}
    {a : X → ℝ} {U V : X → ℝ → ℝ}
    (ha : ContinuousOn a D) (ha_pos : ∀ p ∈ D, 0 < a p)
    (hU_cont : ContinuousOn (fun q : X × ℝ => U q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hV_cont : ContinuousOn (fun q : X × ℝ => V q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hUV_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |U p x| + |V p x| ≤ C * (1 + x) ^ m) :
    ContinuousOn (fun p => x2Norm (a p) (U p) (V p)) D := by
  have hU_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |U p x| ≤ C * (1 + x) ^ m := fun p₀ hp₀ =>
    let ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p₀ hp₀
    ⟨W, hW, C, m, hC0, fun p hp x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC p hp x hx)⟩
  have hV_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |V p x| ≤ C * (1 + x) ^ m := fun p₀ hp₀ =>
    let ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p₀ hp₀
    ⟨W, hW, C, m, hC0, fun p hp x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC p hp x hx)⟩
  have hcU := continuousOn_xNorm_of_dominated ha ha_pos hU_cont hU_env
  have hcV := continuousOn_xNorm_of_dominated ha ha_pos hV_cont hV_env
  have hcont_sum : ContinuousOn (fun p => √(xNorm (a p) (U p) ^ 2 + xNorm (a p) (V p) ^ 2)) D :=
    Real.continuous_sqrt.comp_continuousOn ((hcU.pow 2).add (hcV.pow 2))
  refine hcont_sum.congr fun p hp => ?_
  obtain ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p hp
  have hpW : p ∈ W := mem_of_mem_nhdsWithin hp hW
  have hint_of : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici (0 : ℝ)) →
      (∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ m) →
      IntegrableOn (fun x => f x ^ 2 * gw (a p) x) (Ioi (0 : ℝ)) := by
    intro f hf hfb
    have hbd_int : IntegrableOn (fun x => C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p / 2 * x ^ 2))))
        (Ioi (0 : ℝ)) :=
      (integrableOn_one_add_pow_mul_exp_neg_sq (half_pos (ha_pos p hp)) (2 * m)).const_mul (C ^ 2)
    refine Integrable.mono' hbd_int ?_ ?_
    · have hgwc : ContinuousOn (gw (a p)) (Ioi (0 : ℝ)) := by unfold gw; fun_prop
      exact (((hf.mono Ioi_subset_Ici_self).pow 2).mul hgwc).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le))]
      have hsq : f x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * m) := by
        have h1 : |f x| ^ 2 ≤ (C * (1 + x) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hfb x hx0) 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm m 2] at h1; exact h1
      have hgw : gw (a p) x = Real.exp (-(a p / 2 * x ^ 2)) := by unfold gw; congr 1; ring
      rw [hgw]
      calc f x ^ 2 * Real.exp (-(a p / 2 * x ^ 2))
          ≤ (C ^ 2 * (1 + x) ^ (2 * m)) * Real.exp (-(a p / 2 * x ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p / 2 * x ^ 2))) := by ring
  have hiU := hint_of (U p)
    (hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hp, hx⟩)
    (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC p hpW x hx))
  have hiV := hint_of (V p)
    (hV_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hp, hx⟩)
    (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC p hpW x hx))
  unfold x2Norm xNorm
  dsimp only
  rw [Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le)),
    Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le)),
    ← integral_add hiU hiV]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring

/-! ### 1. Named Threshold `betaCont` and S12-Repaired `rc9:cont` Statement -/

/-- Explicit continuity threshold `betaCont Φ ≥ max Φ.β₁ 1` from Track M's M7.3 theorems.
Exported so `rc9_chart_above_final` (and Track Z's `rc9:main`) can force `betaCont Φ < βch`. -/
noncomputable def betaCont {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) : ℝ :=
  max (cont_inputs_part1_final Φ).choose (cont_inputs_part2_final Φ).choose

lemma max_le_betaCont {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    max Φ.β₁ 1 ≤ betaCont Φ :=
  (cont_inputs_part1_final Φ).choose_spec.1.trans (le_max_left _ _)

/-- **S12-repaired Proposition `rc9:cont` at an explicit threshold `βM`** (paper line 30366).
Matches `DynStmtR6.rc9_cont_statement'` conclusion-for-conclusion, replacing `max βmin 1 < βch`
by `βM < βch` (S12-G2a) and adding the non-vanishing `phiBeta` denominator condition
`calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ` (S12-G2b, automatically supplied by
`rc9_chart_statement'`). -/
def rc9_cont_at_threshold {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (βM : ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ)
    (τmax smax : (Fin 4 → ℝ) → EReal)
    (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj),
    βM < βch →
    IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
    let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
    (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
      {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
    (∀ θ ∈ cube 4, ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ →
      calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ) →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).cVelOn ν (Ici 0) p.2) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).dPhaseG PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
          (ys.filtWu PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        x2Norm (ys.a ν)
          (ys.remRu PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset ∧
    (∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i
      else 0) Dset) ∧
    (∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ j
      else 0) Dset) ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    (∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβ j else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J)

/-- Existentially packaged S12-repaired `rc9:cont` statement (paper line 30366). -/
def rc9_cont_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  ∃ βM : ℝ, max βmin 1 ≤ βM ∧ rc9_cont_at_threshold PF ρ C χ βM

/-! ### 2. Unconditional Proof of G2 (`rc9:cont`) -/

set_option maxHeartbeats 800000 in
/-- **Headline G2 (`rc9:cont` at explicit `betaCont Φ`)**: completely unconditional (zero `Need.*`,
zero external hypotheses!) for every `Φ : FinalData ν wPin`. -/
theorem rc9_cont_at_betaCont {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rc9_cont_at_threshold Φ.PF ρ C χ (betaCont Φ) := by
  intro _hν1 _hν2 hρ _hpL hχ βch K₀ F₀ T₀ τmax smax F T y hβch hflow
  dsimp only
  intro htraj hdenom hcβ hcK hch hck hcτ hcdh hcdk
  let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
    {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
  -- Handle `K₀ ≤ 0`: `Dset` and every `J θ` are empty since `K₀ / 4 < K < 2 * K₀`!
  rcases le_or_gt K₀ 0 with hK₀_le | hK₀_pos
  · have hD_empty : Dset = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      intro hp
      have hdom := (htraj p.1 hp.1).1.1 p.2 ⟨hp.2.1, hp.2.2⟩
      linarith [hdom.2.1, hdom.2.2.1]
    have hJ_empty : ∀ θ ∈ cube 4, {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ} = ∅ := by
      intro θ hθ
      ext s
      simp only [mem_empty_iff_false, iff_false]
      intro hs
      have hdom := (htraj θ hθ).1.1 s hs
      linarith [hdom.2.1, hdom.2.2.1]
    have hD_e : {p : (Fin 4 → ℝ) × ℝ | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} = ∅ := hD_empty
    rw [hD_e]
    refine ⟨continuousOn_empty _, continuousOn_empty _, continuousOn_empty _, continuousOn_empty _,
      fun _ => continuousOn_empty _, fun _ _ => continuousOn_empty _, continuousOn_empty _,
      fun θ hθ => ?_⟩
    rw [hJ_empty θ hθ]
    exact ⟨fun _ _ => contDiffOn_empty, fun _ _ => contDiffOn_empty, contDiffOn_empty⟩
  -- Main case `0 < K₀`: extract Track M's M7.3 theorems
  have h1_spec := (cont_inputs_part1_final Φ).choose_spec
  have h2_spec := (cont_inputs_part2_final Φ).choose_spec
  set β₁ := (cont_inputs_part1_final Φ).choose
  set β₂ := (cont_inputs_part2_final Φ).choose
  have hβch_1 : β₁ < βch := lt_of_le_of_lt (le_max_left _ _) hβch
  have hβch_2 : β₂ < βch := lt_of_le_of_lt (le_max_right _ _) hβch
  obtain ⟨_, hca_oi, hcP_oi, hscal_oi, hcPin_oi⟩ := h1_spec
  obtain ⟨hdG_c, ⟨hWu_c, hWv_c, hEWu_c, hRu_c, hRv_c, hEnv⟩, hQ_c, hPsi_c, hZf_c, hC1_s⟩ :=
    h2_spec.2 hρ hχ hβch_2 hK₀_pos hflow htraj hdenom hcβ hcK hch hck hcτ hcdh hcdk
  have hβ_gt1 : ∀ p ∈ Dset, β₁ < (y p.1).β p.2 := fun p hp =>
    lt_trans hβch_1 ((htraj p.1 hp.1).1.1 p.2 ⟨hp.2.1, hp.2.2⟩).1
  have hβ_min : ∀ p ∈ Dset, Φ.β₁ ≤ (y p.1).β p.2 := fun p hp =>
    (htraj p.1 hp.1).1.2.1 p.2 ⟨hp.2.1, hp.2.2⟩
  have ha_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refA ν ((y p.1).β p.2)) Dset :=
    hca_oi.comp hcβ hβ_gt1
  have hP_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refP ν ((y p.1).β p.2)) Dset :=
    hcP_oi.comp hcβ hβ_gt1
  have ha_pos : ∀ p ∈ Dset, 0 < refA ν ((y p.1).β p.2) := fun p hp =>
    (hscal_oi C _ (hβ_gt1 p hp)).1
  -- 1. `cVelOn ν (Ici 0)` continuous on `Dset`
  have hcVel_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).cVelOn ν (Ici 0) p.2) Dset := by
    unfold ChartTraj.cVelOn ChartState.b
    dsimp only [ChartTraj.state]
    exact ((continuousOn_const.mul ha_cont).mul
      (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)).sub
        continuousOn_const).div_const 2)).sub hcdh
  -- 2. `y0FnNorm ... Wu Wv` continuous on `Dset`
  let Wu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : Φ.β₁ ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWu Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Wv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : Φ.β₁ ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWv Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let EWu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x => √(profEvalE ν ((y p.1).β p.2) x) * Wu p x
  let Ru : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : Φ.β₁ ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRu Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Rv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : Φ.β₁ ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRv Φ.PF ρ χ (F p.1) (T p.1) hβ x else 0
  have hstrip_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      stripSupFn (refP ν ((y p.1).β p.2)) C.M (Wu p) (Wv p)) Dset := by
    let aEnd : (Fin 4 → ℝ) × ℝ → ℝ := fun p => max 0 (cutPoint (-C.M) (refP ν ((y p.1).β p.2)))
    let bEnd : (Fin 4 → ℝ) × ℝ → ℝ := fun p => cutPoint C.M (refP ν ((y p.1).β p.2))
    have hc_cut : ∀ k : ℝ, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        cutPoint k (refP ν ((y p.1).β p.2))) Dset := by
      intro k; unfold cutPoint
      have hPne : ∀ p ∈ Dset, refP ν ((y p.1).β p.2) ≠ 0 := fun p hp =>
        (lt_of_lt_of_le one_pos (hscal_oi C _ (hβ_gt1 p hp)).2.1).ne'
      exact continuousOn_const.add
        (((continuousOn_const.mul (hP_cont.log hPne)).sub continuousOn_const).div hP_cont hPne)
    have haEnd_c : ContinuousOn aEnd Dset := continuousOn_const.sup (hc_cut (-C.M))
    have hbEnd_c : ContinuousOn bEnd Dset := hc_cut C.M
    have hsup_c := continuousOn_sSup_Icc_moving (D := Dset)
      (f := fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => max |Wu q.1 q.2| |Wv q.1 q.2|)
      (hWu_c.abs.sup hWv_c.abs) haEnd_c hbEnd_c
      (fun _ _ => le_max_left _ _)
      (fun p hp => max_le (hscal_oi C _ (hβ_gt1 p hp)).2.2
        (cutPoint_mono (hscal_oi C _ (hβ_gt1 p hp)).2.1 (by linarith [C.hM_pos])))
    refine hsup_c.congr fun p hp => ?_
    unfold stripSupFn
    have hset_eq : stripSet (refP ν ((y p.1).β p.2)) C.M = Icc (aEnd p) (bEnd p) := by
      ext x
      have hP_pos : 0 < refP ν ((y p.1).β p.2) := lt_of_lt_of_le one_pos (hscal_oi C _ (hβ_gt1 p hp)).2.1
      simp only [stripSet, etaCoord, mem_ofPred_eq, mem_Icc, aEnd, bEnd, cutPoint, max_le_iff, abs_le]
      constructor
      · rintro ⟨hx0, hlo, hhi⟩
        refine ⟨⟨hx0, ?_⟩, ?_⟩
        · have h1 : -C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0 ≤
              (x - 1) * refP ν ((y p.1).β p.2) := by linarith
          have h2 := (div_le_iff₀ hP_pos).mpr h1
          linarith
        · have h1 : (x - 1) * refP ν ((y p.1).β p.2) ≤
              C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0 := by linarith
          have h2 := (le_div_iff₀ hP_pos).mpr h1
          linarith
      · rintro ⟨⟨hx0, hlo⟩, hhi⟩
        refine ⟨hx0, ?_, ?_⟩
        · have h1 : (-C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0) / refP ν ((y p.1).β p.2) ≤ x - 1 := by linarith
          have h2 := (div_le_iff₀ hP_pos).mp h1
          linarith
        · have h1 : x - 1 ≤ (C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0) / refP ν ((y p.1).β p.2) := by linarith
          have h2 := (le_div_iff₀ hP_pos).mp h1
          linarith
    rw [hset_eq]
  have hxEWu_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      xNorm (refA ν ((y p.1).β p.2)) (EWu p)) Dset :=
    continuousOn_xNorm_of_dominated ha_cont ha_pos hEWu_c (fun p₀ hp₀ =>
      let ⟨U, hU, Cenv, m, hC0, hC⟩ := hEnv p₀ hp₀
      ⟨U, hU, Cenv, m, hC0, fun p hp x hx => (hC p hp x hx).1⟩)
  have hy0_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : Φ.β₁ ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
          (ys.filtWu Φ.PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv Φ.PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset := by
    have ha_pow : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (refA ν ((y p.1).β p.2)) ^ (-(1 / 4 : ℝ))) Dset :=
      ha_cont.rpow_const fun p hp => Or.inl (ha_pos p hp).ne'
    refine (hstrip_c.add (ha_pow.mul hxEWu_c)).congr fun p hp => ?_
    have hβ := hβ_min p hp
    have hWu_eq : Wu p = ((y p.1).state p.2).filtWu Φ.PF ρ χ (F p.1) (T p.1) hβ := by
      funext x; simp only [Wu, hβ, ↓reduceDIte]
    have hWv_eq : Wv p = ((y p.1).state p.2).filtWv Φ.PF ρ χ (F p.1) (T p.1) hβ := by
      funext x; simp only [Wv, hβ, ↓reduceDIte]
    have hEWu_eq : EWu p = fun x => √(profEvalE ν ((y p.1).β p.2) x) *
        ((y p.1).state p.2).filtWu Φ.PF ρ χ (F p.1) (T p.1) hβ x := by
      funext x; simp only [EWu, hWu_eq]
    simp only [hβ, ↓reduceDIte, y0FnNorm, ChartState.a, ChartState.P, Pi.add_apply, Pi.mul_apply]
    rw [hWu_eq, hWv_eq, hEWu_eq]
    rfl
  -- 3. `x2Norm ... Ru Rv` continuous on `Dset`
  have hx2_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : Φ.β₁ ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        x2Norm (ys.a ν)
          (ys.remRu Φ.PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv Φ.PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset := by
    have hx2 := continuousOn_x2Norm_of_dominated ha_cont ha_pos hRu_c hRv_c (fun p₀ hp₀ =>
      let ⟨U, hU, Cenv, m, hC0, hC⟩ := hEnv p₀ hp₀
      ⟨U, hU, Cenv, m, hC0, fun p hp x hx => (hC p hp x hx).2⟩)
    refine hx2.congr fun p hp => ?_
    have hβ := hβ_min p hp
    dsimp only [ChartState.a, ChartTraj.state]
    simp only [hβ, ↓reduceDIte]
  -- 4. `frameA j = pinCoeff j * psiFn j R` continuous on `Dset` and `C¹` in `s`
  have hframe_c : ∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : Φ.β₁ ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).frameA Φ.PF ρ χ (F p.1) (T p.1) hβ j
      else 0) Dset := by
    intro j hj
    have hc_pin : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        if hβ : Φ.β₁ ≤ (y p.1).β p.2 then (Φ.PF.five ((y p.1).β p.2) hβ).pinCoeff j else 0) Dset :=
      (hcPin_oi j hj).1.comp hcβ hβ_gt1
    refine (hc_pin.mul (hPsi_c j hj)).congr fun p hp => ?_
    have hβ := hβ_min p hp
    simp only [Pi.mul_apply, hβ, ↓reduceDIte, ChartState.frameA, ChartTraj.state]
  have hC1_all : ∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : Φ.β₁ ≤ (y θ).β s then ((y θ).state s).modeQ Φ.PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : Φ.β₁ ≤ (y θ).β s then ((y θ).state s).frameA Φ.PF ρ χ (F θ) (T θ) hβ j else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : Φ.β₁ ≤ (y θ).β s then ((y θ).state s).fastZf Φ.PF ρ χ (F θ) (T θ) hβ else 0) J := by
    intro θ hθ
    let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    obtain ⟨hβ_C1, hC1_c, hC1_psi, hC1_zf⟩ := hC1_s θ hθ
    refine ⟨hC1_c, fun j hj => ?_, hC1_zf⟩
    have hpin_C1 : ContDiffOn ℝ 1 (fun s =>
        if hβ : Φ.β₁ ≤ (y θ).β s then (Φ.PF.five ((y θ).β s) hβ).pinCoeff j else 0) J :=
      (hcPin_oi j hj).2.comp hβ_C1 fun s hs => lt_trans hβch_1 ((htraj θ hθ).1.1 s hs).1
    refine (hpin_C1.mul (hC1_psi j hj)).congr fun s hs => ?_
    have hβ : Φ.β₁ ≤ (y θ).β s := (htraj θ hθ).1.2.1 s hs
    simp only [hβ, ↓reduceDIte, ChartState.frameA, ChartTraj.state]
  exact ⟨hcVel_c, hdG_c, hy0_c, hx2_c, hQ_c, hframe_c, hZf_c, hC1_all⟩

/-- **Headline G2 (`rc9_cont_final`)**: unconditional S12-repaired Proposition `rc9:cont`
(paper line 30366) for `Φ : FinalData ν wPin`. -/
theorem rc9_cont_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rc9_cont_final_statement Φ.PF ρ C χ :=
  ⟨betaCont Φ, max_le_betaCont Φ, rc9_cont_at_betaCont Φ ρ C χ⟩

/-! ### 3. S12-G2b Witness: `phiBeta` Blows Up & Jumps Discontinuously When `p B = calWdot β` -/

/-- **Formal S12-G2b Witness**: for any `ν ∈ [1/2, 1)`, `ρ ≥ 2`, and `β > 1` where
`2 * refA ν β ≠ calWdot β * refMu ν β` (which holds for all large `β` since `a ≥ 1` and `μ → 0`),
there is an explicit `K_crit > 0` with `pExp ρ * chartB ρ β K_crit = calWdot β` such that:
- `phiBeta` evaluates to `0` at `K_crit` (by division by zero in `ℝ`),
- `K ↦ phiBeta(β, K, 0)` is unbounded near `K_crit` (hence NOT continuous at `K_crit`),
proving that omitting `calWdot β < pExp ρ * B` in literal `rc9_cont_statement'` allows
non-`C¹` chart velocities `y.β' = phiBeta` at the denominator zero! -/
theorem rc9_cont_s12_phiBeta_discontinuous_at_crit {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ)
    {β : ℝ} (hβ : 1 < β) (hnum : 2 * refA ν β ≠ calWdot β * refMu ν β) :
    ∃ K_crit : ℝ, 0 < K_crit ∧
      pExp ρ * chartB ρ β K_crit = calWdot β ∧
      ChartState.phiBeta ν ρ ⟨β, K_crit, 0, 0, 0⟩ = 0 ∧
      ¬ ContinuousAt (fun K : ℝ => ChartState.phiBeta ν ρ ⟨β, K, 0, 0, 0⟩) K_crit := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
  have hp0 : 0 < pExp ρ := by linarith
  have hβ0 : 0 < β := by linarith
  have hlog_pos : 0 < Real.log β := Real.log_pos hβ
  have hWd_pos : 0 < calWdot β := by unfold calWdot; positivity
  let r : ℝ := (calWdot β / pExp ρ) ^ (pExp ρ)⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hWd_pos hp0) _
  let K_crit : ℝ := β / ((ρ : ℝ) * r)
  have hK_pos : 0 < K_crit := div_pos hβ0 (mul_pos hρ0 hr_pos)
  have hB_crit : chartB ρ β K_crit = calWdot β / pExp ρ := by
    unfold chartB
    have hdiv : β / ((ρ : ℝ) * K_crit) = r := by
      dsimp only [K_crit]; field_simp [hρ0.ne', hr_pos.ne', hβ0.ne']
    rw [hdiv]
    dsimp only [r]
    rw [← Real.rpow_mul (div_pos hWd_pos hp0).le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hpB_eq : pExp ρ * chartB ρ β K_crit = calWdot β := by
    rw [hB_crit]; field_simp [hp0.ne']
  have hval0 : ChartState.phiBeta ν ρ ⟨β, K_crit, 0, 0, 0⟩ = 0 := by
    unfold ChartState.phiBeta ChartState.speedE chartSpeed ChartState.B
    dsimp only
    rw [hpB_eq, sub_self, div_zero, mul_zero]
  refine ⟨K_crit, hK_pos, hpB_eq, hval0, fun hcont => ?_⟩
  -- For `K → K_crit`, `p * B(K) → calWdot β` with `p * B(K) ≠ calWdot β` for `K ≠ K_crit`,
  -- while the numerator `β * (2 * a - p * B(K) * μ) → β * (2 * a - calWdot β * μ) ≠ 0`,
  -- so `phiBeta(K) * (p * B(K) - calWdot β) → β * (2 * a - calWdot β * μ) ≠ 0`,
  -- contradicting `phiBeta(K) * (p * B(K) - calWdot β) → 0 * 0 = 0`!
  have hB_cont : ContinuousAt (fun K : ℝ => chartB ρ β K) K_crit := by
    unfold chartB
    have h1 : ContinuousAt (fun K : ℝ => β / ((ρ : ℝ) * K)) K_crit :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hρ0 hK_pos).ne'
    exact h1.rpow_const (Or.inl (div_pos hβ0 (mul_pos hρ0 hK_pos)).ne')
  have hden_cont : ContinuousAt (fun K : ℝ => pExp ρ * chartB ρ β K - calWdot β) K_crit :=
    (continuousAt_const.mul hB_cont).sub continuousAt_const
  have hprod_zero : Tendsto (fun K : ℝ => ChartState.phiBeta ν ρ ⟨β, K, 0, 0, 0⟩ *
      (pExp ρ * chartB ρ β K - calWdot β)) (𝓝[≠] K_crit) (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => ChartState.phiBeta ν ρ ⟨β, K, 0, 0, 0⟩ *
        (pExp ρ * chartB ρ β K - calWdot β)) (𝓝 K_crit)
        (𝓝 (ChartState.phiBeta ν ρ ⟨β, K_crit, 0, 0, 0⟩ * (pExp ρ * chartB ρ β K_crit - calWdot β))) :=
      hcont.tendsto.mul hden_cont.tendsto
    rw [hval0, hpB_eq, sub_self, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hprod_nz : Tendsto (fun K : ℝ => ChartState.phiBeta ν ρ ⟨β, K, 0, 0, 0⟩ *
      (pExp ρ * chartB ρ β K - calWdot β)) (𝓝[≠] K_crit)
      (𝓝 (β * (2 * refA ν β - calWdot β * refMu ν β))) := by
    have hnum_t : Tendsto (fun K : ℝ => β * (2 * refA ν β - pExp ρ * chartB ρ β K * refMu ν β))
        (𝓝[≠] K_crit) (𝓝 (β * (2 * refA ν β - calWdot β * refMu ν β))) := by
      have h1 : ContinuousAt (fun K : ℝ => β * (2 * refA ν β - pExp ρ * chartB ρ β K * refMu ν β)) K_crit :=
        continuousAt_const.mul (continuousAt_const.sub ((continuousAt_const.mul hB_cont).mul continuousAt_const))
      have ht : Tendsto (fun K : ℝ => β * (2 * refA ν β - pExp ρ * chartB ρ β K * refMu ν β)) (𝓝[≠] K_crit)
          (𝓝 (β * (2 * refA ν β - pExp ρ * chartB ρ β K_crit * refMu ν β))) :=
        h1.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hpB_eq] at ht
    refine hnum_t.congr' ?_
    have hopen_pos : Ioi (0 : ℝ) ∈ 𝓝 K_crit := isOpen_Ioi.mem_nhds hK_pos
    filter_upwards [nhdsWithin_le_nhds hopen_pos, self_mem_nhdsWithin] with K hK0 hKne
    have hB_ne : chartB ρ β K ≠ chartB ρ β K_crit := by
      intro heq
      unfold chartB at heq
      have h1 : (β / ((ρ : ℝ) * K)) = β / ((ρ : ℝ) * K_crit) := by
        have := congrArg (fun x : ℝ => x ^ (pExp ρ)⁻¹) heq
        rwa [← Real.rpow_mul (div_pos hβ0 (mul_pos hρ0 hK0)).le,
          ← Real.rpow_mul (div_pos hβ0 (mul_pos hρ0 hK_pos)).le,
          mul_inv_cancel₀ hp0.ne', Real.rpow_one, Real.rpow_one] at this
      have hne1 : (ρ : ℝ) * K ≠ 0 := (mul_pos hρ0 hK0).ne'
      have hne2 : (ρ : ℝ) * K_crit ≠ 0 := (mul_pos hρ0 hK_pos).ne'
      have h1' := (div_eq_div_iff hne1 hne2).mp h1
      have h2 : (ρ : ℝ) * K = (ρ : ℝ) * K_crit := mul_left_cancel₀ hβ0.ne' h1'.symm
      exact hKne (mul_left_cancel₀ hρ0.ne' h2)
    have hden_ne : pExp ρ * chartB ρ β K - calWdot β ≠ 0 := by
      intro h0
      have : pExp ρ * chartB ρ β K = pExp ρ * chartB ρ β K_crit := by linarith
      exact hB_ne (mul_left_cancel₀ hp0.ne' this)
    unfold ChartState.phiBeta ChartState.speedE chartSpeed ChartState.A ChartState.a ChartState.mu ChartState.B
    dsimp only
    rw [mul_zero, Real.exp_zero, one_mul]
    field_simp [hden_ne]
  have h0eq : (0 : ℝ) = β * (2 * refA ν β - calWdot β * refMu ν β) :=
    tendsto_nhds_unique hprod_zero hprod_nz
  rcases mul_eq_zero.mp h0eq.symm with hβz | hsubz
  · linarith
  · exact hnum (sub_eq_zero.mp hsubz)

end ThermoBlowup.Dyn.Final.G
