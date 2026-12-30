/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 6): D2 Part 2 — Closed-Interval Norm Continuity & `ouRep` Identification

Proves Part 2 of `trajsourcev6_sharpX_final` (`FinStmt2.lean`, `DynVIIB4b1.lean`) under bare
`ChartCtx` + `ExactGaugeH3` (with ZERO external cross-track hypotheses for `Φ : FinalData ν wPin`):
1. `continuousOn_sSup_Icc_moving` and `stripSet_eq_Icc_of_cutPoint_nonneg`:
   continuity of moving-endpoint strip suprema `stripSupFn (P s) M (Wu s) (Wv s)` on `Icc s₀ s₁`.
2. `continuousOn_integral_gw_of_joint_cont`:
   dominated-convergence continuity of `s ↦ ∫_{Ioi 0} g s x * gw (a s) x dx` on `Icc s₀ s₁`
   from joint continuity and locally uniform polynomial envelopes.
3. `trajsourcev6_sharpX_part2_gen` (abstract `PF`, `IsNamed`, `SmoothModes`) and
   `trajsourcev6_sharpX_part2_proved` (for `Φ : FinalData ν wPin`):
   - On `s ∈ Ioo s₀ s₁`: `ContinuousOn Wu (Ici 0)`, `ContinuousOn Wv (Ici 0)`,
     `R10.pairFormDomain Ds.ha WX`, and `∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ)`.
   - On `Icc s₀ s₁`: `ContinuousOn` of `y0FnNorm(Wu, Wv)`, `x2Norm(Wu, Wv)`, `x2Norm(Ru, Rv)`,
     and `derivWithin y.k (Icc s₀ s₁)`.
-/
import ThermoBlowup.FinD3

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

/-! ### Section 1: Moving-endpoint supremum & Gaussian-integral continuity helpers -/

section ContHelpers

/-- For `P ≥ 1`, `M ≥ 0`, and `0 ≤ cutPoint (-M) P`, the logarithmic strip `stripSet P M`
equals the compact closed interval `Icc (cutPoint (-M) P) (cutPoint M P)`. -/
lemma stripSet_eq_Icc_of_cutPoint_nonneg {P M : ℝ} (hP : 1 ≤ P) (_hM : 0 ≤ M)
    (hlo : 0 ≤ cutPoint (-M) P) :
    stripSet P M = Icc (cutPoint (-M) P) (cutPoint M P) := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  ext x
  simp only [stripSet, mem_ofPred_eq, mem_Icc, etaCoord, cutPoint, abs_le]
  constructor
  · rintro ⟨_, h1, h2⟩
    constructor
    · rw [show -(M * Real.log P) = (-M) * Real.log P by ring] at h1
      have hdiv : (-M * Real.log P - innerC0) / P ≤ x - 1 := by
        rw [div_le_iff₀ hP0]; linarith
      linarith
    · have hdiv : x - 1 ≤ (M * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hlo.trans h1, ?_, ?_⟩
    · have hmul : (-M) * Real.log P - innerC0 ≤ P * (x - 1) := by
        have := mul_le_mul_of_nonneg_left (show (-M * Real.log P - innerC0) / P ≤ x - 1 by linarith) hP0.le
        rwa [mul_div_cancel₀ _ hP0.ne'] at this
      linarith
    · have hmul : P * (x - 1) ≤ M * Real.log P - innerC0 := by
        have := mul_le_mul_of_nonneg_left (show x - 1 ≤ (M * Real.log P - innerC0) / P by linarith) hP0.le
        rwa [mul_div_cancel₀ _ hP0.ne'] at this
      linarith

/-- For `P ≥ (2 * max M 0 + |innerC0| + 2) ^ 2` (and `P ≥ 1`), `0 ≤ cutPoint (-M) P`. -/
lemma cutPoint_neg_nonneg_of_large_P {P M : ℝ} (hP1 : 1 ≤ P)
    (hPlarge : (2 * max M 0 + |innerC0| + 2) ^ 2 ≤ P) :
    0 ≤ cutPoint (-M) P := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hsq_pos : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsq_ge : 2 * max M 0 + |innerC0| + 2 ≤ √P := by
    have hnn : 0 ≤ 2 * max M 0 + |innerC0| + 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hPlarge
  have hlog : Real.log P ≤ 2 * √P := by
    have h1 : Real.log (√P) ≤ √P := (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
    have h2 : Real.log P = 2 * Real.log (√P) := by
      conv_lhs => rw [← Real.sq_sqrt hP0.le]
      rw [Real.log_pow]; norm_num
    linarith
  have hM_le : M ≤ max M 0 := le_max_left M 0
  have hlog_nn : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hMlog : M * Real.log P ≤ max M 0 * (2 * √P) :=
    (mul_le_mul_of_nonneg_right hM_le hlog_nn).trans (mul_le_mul_of_nonneg_left hlog (le_max_right M 0))
  have hc0 : innerC0 ≤ |innerC0| := le_abs_self innerC0
  have h1sq : 1 ≤ √P := by linarith [le_max_right M 0, abs_nonneg innerC0]
  have hP_ge : (2 * max M 0 + |innerC0| + 2) * √P ≤ P := by
    calc (2 * max M 0 + |innerC0| + 2) * √P
        ≤ √P * √P := mul_le_mul_of_nonneg_right hsq_ge hsq_pos.le
      _ = P := Real.mul_self_sqrt hP0.le
  have hnum : 0 ≤ P + (-M * Real.log P - innerC0) := by
    have haux : |innerC0| ≤ |innerC0| * √P := le_mul_of_one_le_right (abs_nonneg _) h1sq
    linarith
  unfold cutPoint
  have hrew : 1 + (-M * Real.log P - innerC0) / P = (P + (-M * Real.log P - innerC0)) / P := by
    field_simp [hP0.ne']
  rw [hrew]
  exact div_nonneg hnum hP0.le

/-- Continuity of `t ↦ sSup ((f t) '' Icc (lo t) (hi t))` on `Icc s₀ s₁` when `f` is jointly
continuous on `Icc s₀ s₁ ×ˢ Ici 0` and `0 ≤ lo t ≤ hi t` are continuous on `Icc s₀ s₁`. -/
lemma continuousOn_sSup_Icc_moving {s₀ s₁ : ℝ} (_hss : s₀ ≤ s₁)
    {f : ℝ → ℝ → ℝ} {lo hi : ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0))
    (hlo_c : ContinuousOn lo (Icc s₀ s₁)) (hhi_c : ContinuousOn hi (Icc s₀ s₁))
    (hlo_nn : ∀ t ∈ Icc s₀ s₁, 0 ≤ lo t) (hlo_le : ∀ t ∈ Icc s₀ s₁, lo t ≤ hi t) :
    ContinuousOn (fun t => sSup ((f t) '' Icc (lo t) (hi t))) (Icc s₀ s₁) := by
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hhi_c
  set R : ℝ := max 0 R₀
  have hhi_le_R : ∀ t ∈ Icc s₀ s₁, hi t ≤ R := fun t ht =>
    ((le_abs_self (hi t)).trans (by simpa [Real.norm_eq_abs] using hR₀ t ht)).trans (le_max_right 0 R₀)
  have hK_sub : Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R ⊆ Icc s₀ s₁ ×ˢ Ici (0 : ℝ) :=
    prod_mono Subset.rfl fun _ hx => hx.1
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δf, hδf_pos, hδf⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨δlo, hδlo_pos, hδlo⟩ := Metric.continuousWithinAt_iff.mp (hlo_c t₀ ht₀) δf hδf_pos
  obtain ⟨δhi, hδhi_pos, hδhi⟩ := Metric.continuousWithinAt_iff.mp (hhi_c t₀ ht₀) δf hδf_pos
  refine ⟨min δf (min δlo δhi), lt_min hδf_pos (lt_min hδlo_pos hδhi_pos), fun t ht hdist => ?_⟩
  have hdt : dist t t₀ < δf := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd_lo : dist (lo t) (lo t₀) < δf := hδlo ht (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_hi : dist (hi t) (hi t₀) < δf := hδhi ht (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at hd_lo hd_hi
  have hbdd : ∀ r ∈ Icc s₀ s₁, BddAbove ((f r) '' Icc (lo r) (hi r)) := fun r hr =>
    (isCompact_Icc.image_of_continuousOn
      ((hf.comp ((continuousOn_const (c := r)).prodMk continuousOn_id)
        fun x hx => ⟨hr, (hlo_nn r hr).trans hx.1⟩))).bddAbove
  have hclamp : ∀ a b a' b' x : ℝ, a ≤ b → a' ≤ b' → a ≤ x → x ≤ b →
      |a - a'| < δf → |b - b'| < δf →
      let y := max a' (min b' x)
      y ∈ Icc a' b' ∧ |x - y| < δf := by
    intro a b a' b' x hab ha'b' hax hxb ha hb
    refine ⟨⟨le_max_left _ _, max_le ha'b' (min_le_left _ _)⟩, ?_⟩
    rcases lt_or_ge x a' with h1 | h1
    · have hmin : min b' x = x := min_eq_right (le_trans h1.le ha'b')
      have hmax : max a' (min b' x) = a' := by rw [hmin]; exact max_eq_left h1.le
      rw [hmax, abs_of_neg (sub_neg.mpr h1)]
      linarith [(abs_lt.mp ha).1]
    · rcases le_or_gt x b' with h2 | h2
      · have hmin : min b' x = x := min_eq_right h2
        have hmax : max a' (min b' x) = x := by rw [hmin]; exact max_eq_right h1
        rw [hmax, sub_self, abs_zero]; exact hδf_pos
      · have hmin : min b' x = b' := min_eq_left h2.le
        have hmax : max a' (min b' x) = b' := by rw [hmin]; exact max_eq_right ha'b'
        rw [hmax, abs_of_pos (sub_pos.mpr h2)]
        linarith [(abs_lt.mp hb).2]
  have hle1 : sSup ((f t) '' Icc (lo t) (hi t)) ≤ sSup ((f t₀) '' Icc (lo t₀) (hi t₀)) + ε / 2 := by
    refine csSup_le ((nonempty_Icc.mpr (hlo_le t ht)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hy, hxy⟩ := hclamp (lo t) (hi t) (lo t₀) (hi t₀) x (hlo_le t ht) (hlo_le t₀ ht₀) hx.1 hx.2 hd_lo hd_hi
    set y := max (lo t₀) (min (hi t₀) x)
    have hp1 : (t, x) ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R := ⟨ht, (hlo_nn t ht).trans hx.1, hx.2.trans (hhi_le_R t ht)⟩
    have hp2 : (t₀, y) ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R := ⟨ht₀, (hlo_nn t₀ ht₀).trans hy.1, hy.2.trans (hhi_le_R t₀ ht₀)⟩
    have hpd : dist (t, x) (t₀, y) < δf := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdt, by rwa [Real.dist_eq]⟩
    have hfdiff := hδf (t, x) hp1 (t₀, y) hp2 hpd
    rw [Real.dist_eq] at hfdiff
    have hsup : f t₀ y ≤ sSup ((f t₀) '' Icc (lo t₀) (hi t₀)) := le_csSup (hbdd t₀ ht₀) ⟨y, hy, rfl⟩
    linarith [(abs_lt.mp hfdiff).2]
  have hle2 : sSup ((f t₀) '' Icc (lo t₀) (hi t₀)) ≤ sSup ((f t) '' Icc (lo t) (hi t)) + ε / 2 := by
    refine csSup_le ((nonempty_Icc.mpr (hlo_le t₀ ht₀)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hd_lo' : |lo t₀ - lo t| < δf := by rwa [abs_sub_comm]
    have hd_hi' : |hi t₀ - hi t| < δf := by rwa [abs_sub_comm]
    obtain ⟨hy, hxy⟩ := hclamp (lo t₀) (hi t₀) (lo t) (hi t) x (hlo_le t₀ ht₀) (hlo_le t ht) hx.1 hx.2 hd_lo' hd_hi'
    set y := max (lo t) (min (hi t) x)
    have hp1 : (t₀, x) ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R := ⟨ht₀, (hlo_nn t₀ ht₀).trans hx.1, hx.2.trans (hhi_le_R t₀ ht₀)⟩
    have hp2 : (t, y) ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) R := ⟨ht, (hlo_nn t ht).trans hy.1, hy.2.trans (hhi_le_R t ht)⟩
    have hpd : dist (t₀, x) (t, y) < δf := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rwa [dist_comm], by rwa [Real.dist_eq]⟩
    have hfdiff := hδf (t₀, x) hp1 (t, y) hp2 hpd
    rw [Real.dist_eq] at hfdiff
    have hsup : f t y ≤ sSup ((f t) '' Icc (lo t) (hi t)) := le_csSup (hbdd t ht) ⟨y, hy, rfl⟩
    linarith [(abs_lt.mp hfdiff).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Dominated-convergence continuity of `t ↦ ∫ x in Ioi 0, g t x * gw (a t) x` on `Icc s₀ s₁`
from joint continuity of `g` on `Icc s₀ s₁ ×ˢ Ici 0`, continuity of `a > 0` on `Icc s₀ s₁`, and a
locally uniform polynomial envelope for `g`. -/
lemma continuousOn_integral_gw_of_joint_cont {s₀ s₁ : ℝ}
    {a : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (ha_c : ContinuousOn a (Icc s₀ s₁)) (ha_pos : ∀ t ∈ Icc s₀ s₁, 0 < a t)
    (hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0))
    (hg_env : ∀ t₀ ∈ Icc s₀ s₁, ∃ U ∈ 𝓝[Icc s₀ s₁] t₀, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ U, ∀ x ≥ 0, |g t x| ≤ C * (1 + x) ^ k) :
    ContinuousOn (fun t => ∫ x in Ioi (0 : ℝ), g t x * gw (a t) x) (Icc s₀ s₁) := by
  intro t₀ ht₀
  obtain ⟨U, hU, C, k, hC0, hU_bd⟩ := hg_env t₀ ht₀
  have ha0 : 0 < a t₀ := ha_pos t₀ ht₀
  have ha_ev : ∀ᶠ t in 𝓝[Icc s₀ s₁] t₀, a t₀ / 2 < a t :=
    (ha_c t₀ ht₀).eventually (Ioi_mem_nhds (half_lt_self ha0))
  have hdom_int : IntegrableOn (fun x : ℝ => C * (1 + x) ^ k * gw (a t₀ / 2) x) (Ioi 0) := by
    have hpg : PolyGrowth (fun x : ℝ => C * (1 + x) ^ k) :=
      ⟨C, k, fun x hx => by rw [abs_of_nonneg (by positivity)]⟩
    exact hpg.integrableOn (half_pos ha0)
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow k))
  refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun x : ℝ => C * (1 + x) ^ k * gw (a t₀ / 2) x) ?_ ?_ hdom_int ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hct : ContinuousOn (fun x => g t x * gw (a t) x) (Ioi 0) :=
      (hg_c.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
        fun x hx => ⟨ht, (mem_Ioi.mp hx).le⟩).mul
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn)
    exact hct.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hU, ha_ev] with t htU hta
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos (a t) x)]
    have hgw : gw (a t) x ≤ gw (a t₀ / 2) x := by
      unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [hta, sq_nonneg x])
    exact mul_le_mul (hU_bd t htU x hx0) hgw (gw_pos (a t) x).le (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hgt : ContinuousWithinAt (fun t => g t x) (Icc s₀ s₁) t₀ :=
      (hg_c (t₀, x) ⟨ht₀, hx0⟩).comp (f := fun t => (t, x))
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        fun t ht => ⟨ht, hx0⟩
    have hgwt : ContinuousWithinAt (fun t => gw (a t) x) (Icc s₀ s₁) t₀ := by
      unfold gw
      exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (((ha_c t₀ ht₀).mul continuousWithinAt_const).neg.div_const 2))
    exact hgt.mul hgwt

end ContHelpers

/-! ### Section 2: D2 Part 2 over abstract `PF` and wrapper for `Φ : FinalData ν wPin` -/

section SharpXPart2

private lemma continuousOn_comp_fst_map {F : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {s₀ s₁ β₁ : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi β₁ ×ˢ Ici 0))
    (hβ : ContinuousOn β (Icc s₀ s₁)) (hgt : ∀ t ∈ Icc s₀ s₁, β₁ < β t) :
    ContinuousOn (fun p : ℝ × ℝ => F (β p.1) p.2) (Icc s₀ s₁ ×ˢ Ici 0) :=
  hF.comp ((hβ.comp (continuousOn_fst (s := Icc s₀ s₁ ×ˢ Ici (0 : ℝ))) fun _ hp => hp.1).prodMk continuousOn_snd)
    fun p hp => ⟨hgt p.1 hp.1, hp.2⟩

set_option maxHeartbeats 2000000 in
/-- **D2 Part 2 over abstract `PF`**: `ouRep` / `pairFormDomain` identification of `Wu, Wv` on
`Ioo s₀ s₁`, and closed-interval continuity of `y0FnNorm(Wu, Wv)`, `x2Norm(Wu, Wv)`,
`x2Norm(Ru, Rv)`, and `derivWithin y.k (Icc s₀ s₁)` on `Icc s₀ s₁`, under bare `ChartCtx` +
`ExactGaugeH3` (ZERO tube or cross-track hypotheses!). -/
theorem trajsourcev6_sharpX_part2_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (M : ℝ) (hM : 0 ≤ M) {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (β_mQ : ℝ) (hβ_mQ_ge : max βmin G.βs ≤ β_mQ)
    (hmodeQ : ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β_mQ < y.β t) →
      ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0) (Icc s₀ s₁))
    (β_phi : ℝ) (hβ_phi_ge : max βmin G.βs ≤ β_phi)
    (hphiC1 : ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), β_phi < β →
      ContinuousAt (fun t => if ht : βmin ≤ t then colIn (PF.five t ht) i b else 0) β)
    (β_pJ : ℝ) (_hβ_pJ_ge : max βmin G.βs ≤ β_pJ)
    (hphi_joint : ∀ i : ModeIdx,
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (PF.five p.1 h).phiU i p.2 else 0) (Ioi β_pJ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (PF.five p.1 h).phiV i p.2 else 0) (Ioi β_pJ ×ˢ Ici 0))
    (β_pe : ℝ) (_hβ_pe_ge : max βmin G.βs ≤ β_pe)
    (hphi_env : ∀ β₀, β_pe < β₀ → ∃ U ∈ 𝓝 β₀, ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
      ∀ β ∈ U, ∀ (hβ : βmin ≤ β) (i : ModeIdx) (x : ℝ), 0 ≤ x →
        |(PF.five β hβ).phiU i x| ≤ C * (1 + x) ^ k ∧ |(PF.five β hβ).phiV i x| ≤ C * (1 + x) ^ k) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁, βstar < y.β t) →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := refA ν (y.β s)
          let Ds := PF.coupled (y.β s) hβs
          let Wu := ys.filtWu PF ρ χ F T hβs
          let Wv := ys.filtWv PF ρ χ F T hβs
          let WX : H2Space as :=
            (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
          ContinuousOn Wu (Ici 0) ∧ ContinuousOn Wv (Ici 0) ∧
          R10.pairFormDomain Ds.ha WX ∧
          (∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ))) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) M (profEvalE ν (y.β s))
            ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ)
            ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ)
            ((y.state s).remRv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_rc, hβ_rc_ge, hβ_rc1, h_rc⟩ :=
    remR_filtW_dk_continuousOn_Icc_gen hν1 hν2 PF lamFn hNamed G hρ hR hχ
      β_mQ hβ_mQ_ge hmodeQ β_phi hβ_phi_ge hphiC1
  obtain ⟨β_cut, _, h_cut⟩ := cutV_continuousOn_Icc hνI hρ
  obtain ⟨β_sc, _, h_sc⟩ := chart_scalars_of_chartCtx hνI hρ
  obtain ⟨β_aug, h_aug_cl⟩ := Exact.aug_classical
  obtain ⟨β_col, h_col_cl⟩ := hNamed.columns_classical
  obtain ⟨β_fa_cl, h_fa_cl⟩ := Exact.refFa_classical
  obtain ⟨_, β_fa_j, _, _, h_fa_jU, h_fa_jV, _⟩ := scaling_column_C1 hνI
  obtain ⟨β_fa_e, h_fa_e⟩ := Exact.Fa_env hνI
  obtain ⟨β_pr_j, _, _, h_prW_j, _⟩ := profile_joint hνI
  obtain ⟨β_pr_e, h_pr_e⟩ := Exact.prof_env hνI
  obtain ⟨β_F, _, hF⟩ := Dyn.VIIA.refA_facts_eventually
  set Pcut : ℝ := (2 * max M 0 + |innerC0| + 2) ^ 2
  set β₁ : ℝ := max (max (max β_rc β_mQ) (max β_pJ β_pe)) (max (max β_cut β_sc) (max β_aug β_col))
  set β₂ : ℝ := max (max (max β_fa_cl β_fa_j) (max β_fa_e β_pr_j)) (max (max β_pr_e β_F) (max Pcut 4))
  set βstar : ℝ := max β₁ β₂
  have hβstar_min : βmin ≤ βstar :=
    ((le_max_left _ _).trans hβ_rc_ge).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hβstar_gt1 : 1 < βstar :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4)
      ((le_max_right Pcut 4).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨βstar, hβstar_min, hβstar_gt1, fun {F₀ T₀ τmax F T y s₀ s₁} hctx Hβ hH3 => ?_⟩
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (Hβ t ht).le
  have H_rc : ∀ t ∈ Icc s₀ s₁, β_rc < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_mQ : ∀ t ∈ Icc s₀ s₁, β_mQ < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_pJ : ∀ t ∈ Icc s₀ s₁, β_pJ < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_pe : ∀ t ∈ Icc s₀ s₁, β_pe < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_cut : ∀ t ∈ Icc s₀ s₁, β_cut < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_sc : ∀ t ∈ Icc s₀ s₁, β_sc < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_aug : ∀ t ∈ Icc s₀ s₁, β_aug ≤ y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (Hβ t ht).le
  have H_col : ∀ t ∈ Icc s₀ s₁, β_col ≤ y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (Hβ t ht).le
  have H_fa_cl : ∀ t ∈ Icc s₀ s₁, β_fa_cl ≤ y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (Hβ t ht).le
  have H_fa_j : ∀ t ∈ Icc s₀ s₁, β_fa_j < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H_fa_e : ∀ t ∈ Icc s₀ s₁, β_fa_e < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H_pr_j : ∀ t ∈ Icc s₀ s₁, β_pr_j < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H_pr_e : ∀ t ∈ Icc s₀ s₁, β_pr_e < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H_F : ∀ t ∈ Icc s₀ s₁, β_F ≤ y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (Hβ t ht).le
  have H_Pcut : ∀ t ∈ Icc s₀ s₁, Pcut ≤ y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (Hβ t ht).le
  -- Reuse `remR_filtW_dk_continuousOn_Icc_gen` for `derivWithin y.k` continuity
  have hrc_all := h_rc hctx H_rc hH3
  have hdk_cont : ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁) := hrc_all.2
  -- Scalars continuity on `Icc s₀ s₁`
  have hsc_all := h_sc hctx H_sc
  have ha_cont : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := hsc_all.2.2.2.2.1
  have hP_cont : ContinuousOn (fun s => refP ν (y.β s)) (Icc s₀ s₁) := hsc_all.2.2.2.2.2.2.1
  have hb_cont : ContinuousOn (fun s => (y.state s).b) (Icc s₀ s₁) := hsc_all.2.2.2.2.2.2.2.2.2.1
  have hk_cont : ContinuousOn y.k (Icc s₀ s₁) := fun t ht => (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
  have hqw_cont : ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) (Icc s₀ s₁) :=
    hmodeQ hctx H_mQ .weak
  have hqa_cont : ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) (Icc s₀ s₁) :=
    hmodeQ hctx H_mQ .amp
  have ha_pos : ∀ t ∈ Icc s₀ s₁, 0 < refA ν (y.β t) := fun t ht => by
    linarith only [(hF (y.β t) (H_F t ht) ν hνI).1]
  have hP_ge1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ refP ν (y.β t) := fun t ht => by
    linarith only [(hF (y.β t) (H_F t ht) ν hνI).2.2.2.1]
  have hP_pos : ∀ t ∈ Icc s₀ s₁, 0 < refP ν (y.β t) := fun t ht => lt_of_lt_of_le one_pos (hP_ge1 t ht)
  -- (A) Interior `ouRep` / `pairFormDomain` / `ContinuousOn` for `Wu, Wv` on `Ioo s₀ s₁`
  have h_ouRep : ∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
      let ys := y.state s
      let as := refA ν (y.β s)
      let Ds := PF.coupled (y.β s) hβs
      let Wu := ys.filtWu PF ρ χ F T hβs
      let Wv := ys.filtWv PF ρ χ F T hβs
      let WX : H2Space as :=
        (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
      ContinuousOn Wu (Ici 0) ∧ ContinuousOn Wv (Ici 0) ∧
      R10.pairFormDomain Ds.ha WX ∧
      (∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ)) := by
    intro s hs hβs
    have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
    set Ds := PF.coupled (y.β s) hβs
    set Wu := (y.state s).filtWu PF ρ χ F T hβs
    set Wv := (y.state s).filtWv PF ρ χ F T hβs
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) s hs (H_aug s hs_cc)
    obtain ⟨cw1, cw2⟩ := h_col_cl (y.β s) hβs (H_col s hs_cc) .weak
    obtain ⟨ca1, ca2⟩ := h_col_cl (y.β s) hβs (H_col s hs_cc) .amp
    obtain ⟨⟨fu₁, fu₂, cfu⟩, fv₁, fv₂, cfv⟩ := h_fa_cl (y.β s) (H_fa_cl s hs_cc) ν hνI
    let qw := (y.state s).modeQ PF ρ χ F T hβs .weak
    let qa := (y.state s).modeQ PF ρ χ F T hβs .amp
    let ks := y.k s
    have cWu0 := ClassicalNeumann.add_mul (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul cu cw1 (-qw)) ca1 (-qa)) cfu (-ks)
    have cWv0 := ClassicalNeumann.add_mul (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul cv cw2 (-qw)) ca2 (-qa)) cfv (-ks)
    have cWu : ClassicalNeumann Wu _ _ := ClassicalNeumann.congr cWu0 fun x _ => by
      dsimp only [Wu, ChartState.filtWu, ChartState.remRu, ChartTraj.state, qw, qa, ks]; ring
    have cWv : ClassicalNeumann Wv _ _ := ClassicalNeumann.congr cWv0 fun x _ => by
      dsimp only [Wv, ChartState.filtWv, ChartState.remRv, ChartTraj.state, qw, qa, ks]; ring
    have hWu_eq : R10.toLpOU (refA ν (y.β s)) (fun x => (Wu x : ℂ)) = cWu.toH Ds.ha := by
      have hm := memLp_complex (cWu.memLp0 Ds.ha)
      rw [R10.toLpOU_eq_of_memLp hm]
      exact MemLp.toLp_congr hm (memLp_complex (cWu.memLp0 Ds.ha)) EventuallyEq.rfl
    have hWv_eq : R10.toLpOU (refA ν (y.β s)) (fun x => (Wv x : ℂ)) = cWv.toH Ds.ha := by
      have hm := memLp_complex (cWv.memLp0 Ds.ha)
      rw [R10.toLpOU_eq_of_memLp hm]
      exact MemLp.toLp_congr hm (memLp_complex (cWv.memLp0 Ds.ha)) EventuallyEq.rfl
    have hdom : R10.pairFormDomain Ds.ha
        (R10.toLpOU (refA ν (y.β s)) (fun x => (Wu x : ℂ)), R10.toLpOU (refA ν (y.β s)) (fun x => (Wv x : ℂ))) := by
      rw [hWu_eq, hWv_eq]
      exact ⟨mem_formDomain_of_ouDomain Ds.ha ⟨cWu.toH Ds.ha, cWu.mem_ouDomain Ds.ha⟩,
        mem_formDomain_of_ouDomain Ds.ha ⟨cWv.toH Ds.ha, cWv.mem_ouDomain Ds.ha⟩⟩
    have hr1 := (classicalNeumann_ouRep_eq Ds.ha cWu).1
    have hr2 := (classicalNeumann_ouRep_eq Ds.ha cWv).1
    refine ⟨cWu.cont0, cWv.cont0, hdom, fun x hx => ?_⟩
    rw [hWu_eq, hWv_eq]
    exact ⟨hr1 x hx, hr2 x hx⟩
  -- (B) Joint continuity & locally uniform polynomial envelopes of `Ru, Rv, Wu, Wv` on `Icc s₀ s₁ ×ˢ Ici 0`
  obtain ⟨hcVu, hcVv, ⟨_, M_cut, _, hM_cut0, _, hcut_env⟩, _⟩ := h_cut hχ hctx H_cut
  have hfst_map : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc s₀ s₁ ×ˢ Ici (0 : ℝ)) (Icc s₀ s₁) :=
    fun _ hp => hp.1
  have hFaU_j : ContinuousOn (fun p : ℝ × ℝ => refFaU ν (y.β p.1) p.2) (Icc s₀ s₁ ×ˢ Ici 0) :=
    continuousOn_comp_fst_map h_fa_jU.1 hctx.cont_β H_fa_j
  have hFaV_j : ContinuousOn (fun p : ℝ × ℝ => refFaV ν (y.β p.1) p.2) (Icc s₀ s₁ ×ˢ Ici 0) :=
    continuousOn_comp_fst_map h_fa_jV.1 hctx.cont_β H_fa_j
  have hφU_j : ∀ i : ModeIdx, ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU i p.2 else 0)
      (Icc s₀ s₁ ×ˢ Ici 0) := fun i =>
    continuousOn_comp_fst_map (F := fun t x => if h : βmin ≤ t then (PF.five t h).phiU i x else 0)
      (hphi_joint i).1 hctx.cont_β H_pJ
  have hφV_j : ∀ i : ModeIdx, ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV i p.2 else 0)
      (Icc s₀ s₁ ×ˢ Ici 0) := fun i =>
    continuousOn_comp_fst_map (F := fun t x => if h : βmin ≤ t then (PF.five t h).phiV i x else 0)
      (hphi_joint i).2 hctx.cont_β H_pJ
  have hprofE_j : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2) (Icc s₀ s₁ ×ˢ Ici 0) :=
    fun p hp => Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousOn_comp_fst_map h_prW_j.1 hctx.cont_β H_pr_j p hp)
  let RuFn : ℝ → ℝ → ℝ := fun t x => if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0
  let RvFn : ℝ → ℝ → ℝ := fun t x => if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0
  let WuFn : ℝ → ℝ → ℝ := fun t x => if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0
  let WvFn : ℝ → ℝ → ℝ := fun t x => if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0
  have hRu_j : ContinuousOn (fun p : ℝ × ℝ => RuFn p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        ((y.state p.1).cutVu ν ρ χ F p.2 + (y.state p.1).b * refFaU ν (y.β p.1) p.2) -
        (if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .weak else 0) *
          (if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU .weak p.2 else 0) -
        (if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .amp else 0) *
          (if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU .amp p.2 else 0))
        (Icc s₀ s₁ ×ˢ Ici 0) :=
      ((hcVu.add ((hb_cont.comp continuousOn_fst hfst_map).mul hFaU_j)).sub
        ((hqw_cont.comp continuousOn_fst hfst_map).mul (hφU_j .weak))).sub
        ((hqa_cont.comp continuousOn_fst hfst_map).mul (hφU_j .amp))
    exact hc.congr fun ⟨t, x⟩ hp => by
      have ht := hβ_min t hp.1
      dsimp only [RuFn]
      rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht, dite_eq_left ht, dite_eq_left ht]
      unfold ChartState.remRu ChartState.augUu; dsimp only [ChartTraj.state]
  have hRv_j : ContinuousOn (fun p : ℝ × ℝ => RvFn p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        ((y.state p.1).cutVv ν ρ χ T p.2 + (y.state p.1).b * refFaV ν (y.β p.1) p.2) -
        (if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .weak else 0) *
          (if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV .weak p.2 else 0) -
        (if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h .amp else 0) *
          (if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV .amp p.2 else 0))
        (Icc s₀ s₁ ×ˢ Ici 0) :=
      ((hcVv.add ((hb_cont.comp continuousOn_fst hfst_map).mul hFaV_j)).sub
        ((hqw_cont.comp continuousOn_fst hfst_map).mul (hφV_j .weak))).sub
        ((hqa_cont.comp continuousOn_fst hfst_map).mul (hφV_j .amp))
    exact hc.congr fun ⟨t, x⟩ hp => by
      have ht := hβ_min t hp.1
      dsimp only [RvFn]
      rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht, dite_eq_left ht, dite_eq_left ht]
      unfold ChartState.remRv ChartState.augUv; dsimp only [ChartTraj.state]
  have hWu_j : ContinuousOn (fun p : ℝ × ℝ => WuFn p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => RuFn p.1 p.2 - y.k p.1 * refFaU ν (y.β p.1) p.2)
        (Icc s₀ s₁ ×ˢ Ici 0) :=
      hRu_j.sub ((hk_cont.comp continuousOn_fst hfst_map).mul hFaU_j)
    exact hc.congr fun ⟨t, x⟩ hp => by
      have ht := hβ_min t hp.1
      dsimp only [WuFn, RuFn]
      rw [dite_eq_left ht, dite_eq_left ht]
      unfold ChartState.filtWu; dsimp only [ChartTraj.state]
  have hWv_j : ContinuousOn (fun p : ℝ × ℝ => WvFn p.1 p.2) (Icc s₀ s₁ ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => RvFn p.1 p.2 - y.k p.1 * refFaV ν (y.β p.1) p.2)
        (Icc s₀ s₁ ×ˢ Ici 0) :=
      hRv_j.sub ((hk_cont.comp continuousOn_fst hfst_map).mul hFaV_j)
    exact hc.congr fun ⟨t, x⟩ hp => by
      have ht := hβ_min t hp.1
      dsimp only [WvFn, RvFn]
      rw [dite_eq_left ht, dite_eq_left ht]
      unfold ChartState.filtWv; dsimp only [ChartTraj.state]
  -- Locally uniform polynomial envelope for `(Ru, Rv, Wu, Wv, profEvalE)` at every `t₀ ∈ Icc s₀ s₁`
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
  obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_cont
  obtain ⟨Mqw, hMqw⟩ := isCompact_Icc.exists_bound_of_continuousOn hqw_cont
  obtain ⟨Mqa, hMqa⟩ := isCompact_Icc.exists_bound_of_continuousOn hqa_cont
  set Msc : ℝ := max 0 (max Mb (max Mk (max Mqw Mqa)))
  have hMsc0 : 0 ≤ Msc := le_max_left _ _
  have hsc_bd : ∀ t ∈ Icc s₀ s₁, ∀ ht : βmin ≤ y.β t,
      |(y.state t).b| ≤ Msc ∧ |y.k t| ≤ Msc ∧
      |(y.state t).modeQ PF ρ χ F T ht .weak| ≤ Msc ∧ |(y.state t).modeQ PF ρ χ F T ht .amp| ≤ Msc := fun t ht htm => by
    have hb1 : |(y.state t).b| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb t ht
    have hk1 : |y.k t| ≤ Mk := by simpa [Real.norm_eq_abs] using hMk t ht
    have hqw1 : |(y.state t).modeQ PF ρ χ F T htm .weak| ≤ Mqw := by
      have := hMqw t ht; rw [dite_eq_left htm, Real.norm_eq_abs] at this; exact this
    have hqa1 : |(y.state t).modeQ PF ρ χ F T htm .amp| ≤ Mqa := by
      have := hMqa t ht; rw [dite_eq_left htm, Real.norm_eq_abs] at this; exact this
    exact ⟨hb1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hk1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      hqw1.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)),
      hqa1.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  have hlocal_env : ∀ t₀ ∈ Icc s₀ s₁, ∃ U ∈ 𝓝[Icc s₀ s₁] t₀, ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
      ∀ t ∈ U, ∀ x ≥ 0,
        |RuFn t x| ≤ C * (1 + x) ^ k ∧ |RvFn t x| ≤ C * (1 + x) ^ k ∧
        |WuFn t x| ≤ C * (1 + x) ^ k ∧ |WvFn t x| ≤ C * (1 + x) ^ k ∧
        profEvalE ν (y.β t) x ≤ C := by
    intro t₀ ht₀
    obtain ⟨CFa, hCFa1, hFa_ev⟩ := h_fa_e (y.β t₀) (H_fa_e t₀ ht₀)
    obtain ⟨Uφ, hUφ, Cφ, kφ, hCφ1, hφ_bd⟩ := hphi_env (y.β t₀) (H_pe t₀ ht₀)
    obtain ⟨Cpr, hCpr1, hpr_ev⟩ := h_pr_e (y.β t₀) (H_pr_e t₀ ht₀)
    have h_ev : ∀ᶠ t in 𝓝[Icc s₀ s₁] t₀,
        t ∈ Icc s₀ s₁ ∧
        (∀ x ≥ 0, |refFaU ν (y.β t) x| ≤ CFa * (1 + x) ^ 4 ∧ |refFaV ν (y.β t) x| ≤ CFa * (1 + x) ^ 4) ∧
        (∀ (hβ : βmin ≤ y.β t) (i : ModeIdx) (x : ℝ), 0 ≤ x →
          |(PF.five (y.β t) hβ).phiU i x| ≤ Cφ * (1 + x) ^ kφ ∧ |(PF.five (y.β t) hβ).phiV i x| ≤ Cφ * (1 + x) ^ kφ) ∧
        (∀ x ≥ 0, profEvalE ν (y.β t) x ≤ Cpr) := by
      filter_upwards [self_mem_nhdsWithin, (hctx.cont_β t₀ ht₀).eventually hFa_ev,
        (hctx.cont_β t₀ ht₀).eventually hUφ, (hctx.cont_β t₀ ht₀).eventually hpr_ev] with t ht h1 h2 h3
      obtain ⟨_, _, _, _, _, _, hFa_pt⟩ := h1
      exact ⟨ht, fun x hx => ⟨(hFa_pt x hx).1.1, (hFa_pt x hx).2.1.1⟩, hφ_bd (y.β t) h2,
        fun x hx => (h3.2.2 x hx).2.2.2⟩
    set C : ℝ := 1 + M_cut + 2 * Msc * CFa + 2 * Msc * Cφ + Cpr
    set k : ℕ := max 4 kφ
    have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith [hM_cut0, hMsc0, hCFa1, hCφ1, hCpr1]
    refine ⟨_, h_ev, C, k, hC1, fun t ⟨ht, hFa_t, hφ_t, hE_t⟩ x hx => ?_⟩
    have htm := hβ_min t ht
    have h1x : 1 ≤ 1 + x := by linarith
    have hp0k : (1 : ℝ) ≤ (1 + x) ^ k := one_le_pow₀ h1x
    have hp4k : (1 + x) ^ 4 ≤ (1 + x) ^ k := pow_le_pow_right₀ h1x (le_max_left 4 kφ)
    have hpφk : (1 + x) ^ kφ ≤ (1 + x) ^ k := pow_le_pow_right₀ h1x (le_max_right 4 kφ)
    have hcu : |(y.state t).cutVu ν ρ χ F x| ≤ M_cut * (1 + x) ^ k :=
      (hcut_env t ht x hx).1.trans (le_mul_of_one_le_right hM_cut0 hp0k)
    have hcv : |(y.state t).cutVv ν ρ χ T x| ≤ M_cut * (1 + x) ^ k :=
      (hcut_env t ht x hx).2.trans (le_mul_of_one_le_right hM_cut0 hp0k)
    have hFaU_k : |refFaU ν (y.β t) x| ≤ CFa * (1 + x) ^ k :=
      (hFa_t x hx).1.trans (mul_le_mul_of_nonneg_left hp4k (by linarith))
    have hFaV_k : |refFaV ν (y.β t) x| ≤ CFa * (1 + x) ^ k :=
      (hFa_t x hx).2.trans (mul_le_mul_of_nonneg_left hp4k (by linarith))
    obtain ⟨hb_le, hk_le, hqw_le, hqa_le⟩ := hsc_bd t ht htm
    have hRu_le : |RuFn t x| ≤ (M_cut + Msc * CFa + 2 * Msc * Cφ) * (1 + x) ^ k := by
      have heq : RuFn t x = (y.state t).cutVu ν ρ χ F x + (y.state t).b * refFaU ν (y.β t) x -
          (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x -
          (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x := by
        dsimp only [RuFn]; rw [dite_eq_left htm]; rfl
      rw [heq]
      have t1 := abs_sub ((y.state t).cutVu ν ρ χ F x + (y.state t).b * refFaU ν (y.β t) x -
          (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x)
        ((y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x)
      have t2 := abs_sub ((y.state t).cutVu ν ρ χ F x + (y.state t).b * refFaU ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x)
      have t3 := abs_add_le ((y.state t).cutVu ν ρ χ F x) ((y.state t).b * refFaU ν (y.β t) x)
      rw [abs_mul] at t1; rw [abs_mul] at t2; rw [abs_mul] at t3
      have mb := mul_le_mul hb_le hFaU_k (abs_nonneg _) hMsc0
      have mw := mul_le_mul hqw_le ((hφ_t htm .weak x hx).1.trans (mul_le_mul_of_nonneg_left hpφk (by linarith only [hCφ1]))) (abs_nonneg _) hMsc0
      have ma := mul_le_mul hqa_le ((hφ_t htm .amp x hx).1.trans (mul_le_mul_of_nonneg_left hpφk (by linarith only [hCφ1]))) (abs_nonneg _) hMsc0
      linarith only [t1, t2, t3, hcu, mb, mw, ma]
    have hRv_le : |RvFn t x| ≤ (M_cut + Msc * CFa + 2 * Msc * Cφ) * (1 + x) ^ k := by
      have heq : RvFn t x = (y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x -
          (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x -
          (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x := by
        dsimp only [RvFn]; rw [dite_eq_left htm]; rfl
      rw [heq]
      have t1 := abs_sub ((y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x -
          (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x)
        ((y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x)
      have t2 := abs_sub ((y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x)
      have t3 := abs_add_le ((y.state t).cutVv ν ρ χ T x) ((y.state t).b * refFaV ν (y.β t) x)
      rw [abs_mul] at t1; rw [abs_mul] at t2; rw [abs_mul] at t3
      have mb := mul_le_mul hb_le hFaV_k (abs_nonneg _) hMsc0
      have mw := mul_le_mul hqw_le ((hφ_t htm .weak x hx).2.trans (mul_le_mul_of_nonneg_left hpφk (by linarith only [hCφ1]))) (abs_nonneg _) hMsc0
      have ma := mul_le_mul hqa_le ((hφ_t htm .amp x hx).2.trans (mul_le_mul_of_nonneg_left hpφk (by linarith only [hCφ1]))) (abs_nonneg _) hMsc0
      linarith only [t1, t2, t3, hcv, mb, mw, ma]
    have hWu_le : |WuFn t x| ≤ C * (1 + x) ^ k := by
      have heq : WuFn t x = RuFn t x - y.k t * refFaU ν (y.β t) x := by
        dsimp only [WuFn, RuFn]; rw [dite_eq_left htm, dite_eq_left htm]; rfl
      rw [heq]
      have t1 := abs_sub (RuFn t x) (y.k t * refFaU ν (y.β t) x)
      rw [abs_mul] at t1
      have mk := mul_le_mul hk_le hFaU_k (abs_nonneg _) hMsc0
      have hnn : 0 ≤ (1 + Cpr) * (1 + x) ^ k := by positivity
      dsimp only [C]; linarith only [t1, hRu_le, mk, hnn]
    have hWv_le : |WvFn t x| ≤ C * (1 + x) ^ k := by
      have heq : WvFn t x = RvFn t x - y.k t * refFaV ν (y.β t) x := by
        dsimp only [WvFn, RvFn]; rw [dite_eq_left htm, dite_eq_left htm]; rfl
      rw [heq]
      have t1 := abs_sub (RvFn t x) (y.k t * refFaV ν (y.β t) x)
      rw [abs_mul] at t1
      have mk := mul_le_mul hk_le hFaV_k (abs_nonneg _) hMsc0
      have hnn : 0 ≤ (1 + Cpr) * (1 + x) ^ k := by positivity
      dsimp only [C]; linarith only [t1, hRv_le, mk, hnn]
    have hnnR : 0 ≤ (1 + Msc * CFa + Cpr) * (1 + x) ^ k := by positivity
    refine ⟨?_, ?_, hWu_le, hWv_le, (hE_t x hx).trans (by dsimp only [C]; nlinarith only [hM_cut0, hMsc0, hCFa1, hCφ1])⟩
    · dsimp only [C]; linarith only [hRu_le, hnnR]
    · dsimp only [C]; linarith only [hRv_le, hnnR]
  -- (C) Continuity of `x2Norm(Wu, Wv)`, `x2Norm(Ru, Rv)`, and `y0FnNorm(Wu, Wv)` on `Icc s₀ s₁`
  have hx2W_cont : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0)
      (Icc s₀ s₁) := by
    have hint := continuousOn_integral_gw_of_joint_cont ha_cont ha_pos
      (g := fun t x => WuFn t x ^ 2 + WvFn t x ^ 2)
      ((hWu_j.pow 2).add (hWv_j.pow 2)) fun t₀ ht₀ => by
        obtain ⟨U, hU, C, k, hC1, hbd⟩ := hlocal_env t₀ ht₀
        refine ⟨U, hU, 2 * C ^ 2, 2 * k, by positivity, fun t ht x hx => ?_⟩
        rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : WuFn t x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * k) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x hx).2.2.1 2).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm k 2])
        have h2 : WvFn t x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * k) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x hx).2.2.2.1 2).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm k 2])
        linarith only [h1, h2]
    refine hint.sqrt.congr fun s hs => ?_
    have hsm := hβ_min s hs
    rw [dite_eq_left hsm]
    unfold x2Norm; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      dsimp only [ChartState.a, ChartTraj.state, WuFn, WvFn]; rw [dite_eq_left hsm, dite_eq_left hsm]
  have hx2R_cont : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ) else 0)
      (Icc s₀ s₁) := by
    have hint := continuousOn_integral_gw_of_joint_cont ha_cont ha_pos
      (g := fun t x => RuFn t x ^ 2 + RvFn t x ^ 2)
      ((hRu_j.pow 2).add (hRv_j.pow 2)) fun t₀ ht₀ => by
        obtain ⟨U, hU, C, k, hC1, hbd⟩ := hlocal_env t₀ ht₀
        refine ⟨U, hU, 2 * C ^ 2, 2 * k, by positivity, fun t ht x hx => ?_⟩
        rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : RuFn t x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * k) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x hx).1 2).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm k 2])
        have h2 : RvFn t x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * k) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x hx).2.1 2).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm k 2])
        linarith only [h1, h2]
    refine hint.sqrt.congr fun s hs => ?_
    have hsm := hβ_min s hs
    rw [dite_eq_left hsm]
    unfold x2Norm; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      dsimp only [ChartState.a, ChartTraj.state, RuFn, RvFn]; rw [dite_eq_left hsm, dite_eq_left hsm]
  have hy0W_cont : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      y0FnNorm ((y.state s).a ν) ((y.state s).P ν) M (profEvalE ν (y.β s))
        ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0)
      (Icc s₀ s₁) := by
    have hlo_c : ContinuousOn (fun t => cutPoint (-M) (refP ν (y.β t))) (Icc s₀ s₁) := by
      unfold cutPoint
      exact continuousOn_const.add
        (((continuousOn_const.mul (hP_cont.log fun t ht => (hP_pos t ht).ne')).sub continuousOn_const).div
          hP_cont fun t ht => (hP_pos t ht).ne')
    have hhi_c : ContinuousOn (fun t => cutPoint M (refP ν (y.β t))) (Icc s₀ s₁) := by
      unfold cutPoint
      exact continuousOn_const.add
        (((continuousOn_const.mul (hP_cont.log fun t ht => (hP_pos t ht).ne')).sub continuousOn_const).div
          hP_cont fun t ht => (hP_pos t ht).ne')
    have hlo_nn : ∀ t ∈ Icc s₀ s₁, 0 ≤ cutPoint (-M) (refP ν (y.β t)) := fun t ht => by
      have hPgeβ : y.β t ≤ refP ν (y.β t) := (hF (y.β t) (H_F t ht) ν hνI).2.2.2.2.1
      exact cutPoint_neg_nonneg_of_large_P (hP_ge1 t ht) ((H_Pcut t ht).trans hPgeβ)
    have hlo_le : ∀ t ∈ Icc s₀ s₁, cutPoint (-M) (refP ν (y.β t)) ≤ cutPoint M (refP ν (y.β t)) := fun t ht =>
      cutPoint_mono (hP_ge1 t ht) (by linarith only [hM])
    have hstrip_c : ContinuousOn (fun t => sSup ((fun x => max |WuFn t x| |WvFn t x|) ''
        Icc (cutPoint (-M) (refP ν (y.β t))) (cutPoint M (refP ν (y.β t))))) (Icc s₀ s₁) :=
      continuousOn_sSup_Icc_moving hctx.s₀_lt_s₁.le (ContinuousOn.sup hWu_j.abs hWv_j.abs) hlo_c hhi_c hlo_nn hlo_le
    have hxE_c : ContinuousOn (fun t => √(∫ x in Ioi (0 : ℝ), (√(profEvalE ν (y.β t) x) * WuFn t x) ^ 2 * gw (refA ν (y.β t)) x))
        (Icc s₀ s₁) := by
      have hgE : ContinuousOn (fun p : ℝ × ℝ => (√(profEvalE ν (y.β p.1) p.2) * WuFn p.1 p.2) ^ 2)
          (Icc s₀ s₁ ×ˢ Ici 0) :=
        ((ContinuousOn.sqrt hprofE_j).mul hWu_j).pow 2
      have hint := continuousOn_integral_gw_of_joint_cont ha_cont ha_pos
        (g := fun t x => (√(profEvalE ν (y.β t) x) * WuFn t x) ^ 2)
        hgE fun t₀ ht₀ => by
          obtain ⟨U, hU, C, k, hC1, hbd⟩ := hlocal_env t₀ ht₀
          refine ⟨U, hU, C ^ 3, 2 * k, by positivity, fun t ht x hx => ?_⟩
          have hE_nn : 0 ≤ profEvalE ν (y.β t) x := (Real.exp_pos _).le
          rw [abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt hE_nn]
          have h1 : WuFn t x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * k) := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x hx).2.2.1 2).trans_eq
              (by rw [mul_pow, ← pow_mul, mul_comm k 2])
          exact (mul_le_mul (hbd t ht x hx).2.2.2.2 h1 (sq_nonneg _) (by positivity)).trans_eq (by ring)
      exact hint.sqrt
    have ha_pow_c : ContinuousOn (fun t => (refA ν (y.β t)) ^ (-(1 / 4 : ℝ))) (Icc s₀ s₁) :=
      ha_cont.rpow_const fun t ht => Or.inl (ha_pos t ht).ne'
    refine (hstrip_c.add (ha_pow_c.mul hxE_c)).congr fun s hs => ?_
    have hsm := hβ_min s hs
    rw [dite_eq_left hsm]
    have hWu_eq : WuFn s = (y.state s).filtWu PF ρ χ F T hsm := by
      funext x; dsimp only [WuFn]; rw [dite_eq_left hsm]
    have hWv_eq : WvFn s = (y.state s).filtWv PF ρ χ F T hsm := by
      funext x; dsimp only [WvFn]; rw [dite_eq_left hsm]
    change sSup ((fun x => max |(y.state s).filtWu PF ρ χ F T hsm x| |(y.state s).filtWv PF ρ χ F T hsm x|) ''
        stripSet (refP ν (y.β s)) M) +
      (refA ν (y.β s)) ^ (-(1 / 4 : ℝ)) *
        √(∫ x in Ioi (0 : ℝ), (√(profEvalE ν (y.β s) x) * (y.state s).filtWu PF ρ χ F T hsm x) ^ 2 *
          gw (refA ν (y.β s)) x) =
      sSup ((fun x => max |WuFn s x| |WvFn s x|) ''
        Icc (cutPoint (-M) (refP ν (y.β s))) (cutPoint M (refP ν (y.β s)))) +
      (refA ν (y.β s)) ^ (-(1 / 4 : ℝ)) *
        √(∫ x in Ioi (0 : ℝ), (√(profEvalE ν (y.β s) x) * WuFn s x) ^ 2 * gw (refA ν (y.β s)) x)
    rw [stripSet_eq_Icc_of_cutPoint_nonneg (hP_ge1 s hs) hM (hlo_nn s hs), hWu_eq, hWv_eq]
  exact ⟨h_ouRep, hy0W_cont, hx2W_cont, hx2R_cont, hdk_cont⟩

/-- Locally uniform polynomial envelope for `phiU / phiV` over abstract `PF` via MVT from
`phi_pointwise_C1_and_poly_env` and `IsNamed.columns_classical`. -/
private lemma phi_local_poly_env_of_C1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ) (hNamed : IsNamed PF lamFn)
    (β_pe : ℝ) (hβ_pe1 : 1 < β_pe) (hβ_pemin : βmin ≤ β_pe)
    (hpe : ∀ (β₀ : ℝ) (_ : βmin ≤ β₀), β_pe < β₀ → ∀ i : ModeIdx,
      ∃ (δ : ℝ) (k : ℕ) (A : ℝ), 0 < δ ∧ 0 ≤ A ∧
        (∀ β ∈ ball β₀ δ, βmin ≤ β ∧ β_pe < β) ∧
        (∀ β ∈ ball β₀ δ,
          (∀ x ≥ 0, |phiDotU PF β i x| ≤ A * (1 + x) ^ k ∧ |phiDotV PF β i x| ≤ A * (1 + x) ^ k) ∧
          (∀ x ≥ 0,
            HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiU i x else 0)
              (β⁻¹ * phiDotU PF β i x) β ∧
            HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiV i x else 0)
              (β⁻¹ * phiDotV PF β i x) β))) :
    ∃ βstar : ℝ, β_pe ≤ βstar ∧
      ∀ β₀, βstar < β₀ → ∃ U ∈ 𝓝 β₀, ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
        ∀ β ∈ U, ∀ (hβ : βmin ≤ β) (i : ModeIdx) (x : ℝ), 0 ≤ x →
          |(PF.five β hβ).phiU i x| ≤ C * (1 + x) ^ k ∧ |(PF.five β hβ).phiV i x| ≤ C * (1 + x) ^ k := by
  obtain ⟨βcl, hcl⟩ := hNamed.columns_classical
  refine ⟨max β_pe βcl, le_max_left _ _, fun β₀ hβ₀ => ?_⟩
  have h0_pe : β_pe < β₀ := lt_of_le_of_lt (le_max_left _ _) hβ₀
  have h0_cl : βcl ≤ β₀ := (le_max_right _ _).trans hβ₀.le
  have h0_min : βmin ≤ β₀ := hβ_pemin.trans h0_pe.le
  have hmode : ∀ i : ModeIdx, ∃ (δ : ℝ) (C : ℝ) (k : ℕ), 0 < δ ∧ 1 ≤ C ∧
      ∀ β ∈ ball β₀ δ, ∀ (hβ : βmin ≤ β) (x : ℝ), 0 ≤ x →
        |(PF.five β hβ).phiU i x| ≤ C * (1 + x) ^ k ∧ |(PF.five β hβ).phiV i x| ≤ C * (1 + x) ^ k := by
    intro i
    obtain ⟨δ, k, A, hδ0, hA0, hball, hdot⟩ := hpe β₀ h0_min h0_pe i
    obtain ⟨cu, cv⟩ := hcl β₀ h0_min h0_cl i
    obtain ⟨Au, ku, hAu⟩ := cu.growth
    obtain ⟨Av, kv, hAv⟩ := cv.growth
    set C : ℝ := 1 + max 0 Au + max 0 Av + |(PF.five β₀ h0_min).phiU i 0| + |(PF.five β₀ h0_min).phiV i 0| + δ * A
    set K : ℕ := max (max ku kv) k
    have hC1_i : 1 ≤ C := by
      dsimp only [C]
      have := le_max_left (0 : ℝ) Au; have := le_max_left (0 : ℝ) Av
      have := abs_nonneg ((PF.five β₀ h0_min).phiU i 0); have := abs_nonneg ((PF.five β₀ h0_min).phiV i 0)
      nlinarith
    refine ⟨δ, C, K, hδ0, hC1_i, fun β hβb hβm x hx => ?_⟩
    have h1x : 1 ≤ 1 + x := by linarith
    have hdiff_bd : ∀ (f g : ℝ → ℝ),
        (∀ t ∈ ball β₀ δ, HasDerivAt f (t⁻¹ * g t) t ∧ |g t| ≤ A * (1 + x) ^ k) →
        |f β - f β₀| ≤ δ * A * (1 + x) ^ k := by
      intro f g hfg
      have hconv : Convex ℝ (ball β₀ δ) := convex_ball β₀ δ
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := A * (1 + x) ^ k)
        (fun t ht => (hfg t ht).1.hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          have ht1 : 1 < t := hβ_pe1.trans (hball t ht).2
          have hti : |t⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ ht1.le
          exact (mul_le_mul hti (hfg t ht).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        hconv (mem_ball_self hδ0) hβb
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hdb : |β - β₀| ≤ δ := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hβb : |β - β₀| < δ).le
      exact hmvt.trans ((mul_le_mul_of_nonneg_left hdb (by positivity)).trans_eq (by ring))
    have hdu := hdiff_bd (fun t => if ht : βmin ≤ t then (PF.five t ht).phiU i x else 0) (fun t => phiDotU PF t i x)
      fun t ht => ⟨((hdot t ht).2 x hx).1, ((hdot t ht).1 x hx).1⟩
    have hdv := hdiff_bd (fun t => if ht : βmin ≤ t then (PF.five t ht).phiV i x else 0) (fun t => phiDotV PF t i x)
      fun t ht => ⟨((hdot t ht).2 x hx).2, ((hdot t ht).1 x hx).2⟩
    rw [dite_eq_left hβm, dite_eq_left h0_min] at hdu hdv
    have hu0 : |(PF.five β₀ h0_min).phiU i x| ≤ (max 0 Au + |(PF.five β₀ h0_min).phiU i 0|) * (1 + x) ^ K := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp only [add_zero, one_pow, mul_one]; linarith [le_max_left (0 : ℝ) Au]
      · have h1 : |(PF.five β₀ h0_min).phiU i x| ≤ max 0 Au * (1 + x) ^ K :=
          (hAu x hxpos).1.trans (mul_le_mul (le_max_right 0 Au)
            (pow_le_pow_right₀ h1x ((le_max_left ku kv).trans (le_max_left _ k)))
            (by positivity) (le_max_left 0 Au))
        have hnn : 0 ≤ |(PF.five β₀ h0_min).phiU i 0| * (1 + x) ^ K := by positivity
        linarith
    have hv0 : |(PF.five β₀ h0_min).phiV i x| ≤ (max 0 Av + |(PF.five β₀ h0_min).phiV i 0|) * (1 + x) ^ K := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp only [add_zero, one_pow, mul_one]; linarith [le_max_left (0 : ℝ) Av]
      · have h1 : |(PF.five β₀ h0_min).phiV i x| ≤ max 0 Av * (1 + x) ^ K :=
          (hAv x hxpos).1.trans (mul_le_mul (le_max_right 0 Av)
            (pow_le_pow_right₀ h1x ((le_max_right ku kv).trans (le_max_left _ k)))
            (by positivity) (le_max_left 0 Av))
        have hnn : 0 ≤ |(PF.five β₀ h0_min).phiV i 0| * (1 + x) ^ K := by positivity
        linarith
    have hpk : (1 + x) ^ k ≤ (1 + x) ^ K := pow_le_pow_right₀ h1x (le_max_right _ _)
    have hdu' : |(PF.five β hβm).phiU i x - (PF.five β₀ h0_min).phiU i x| ≤ δ * A * (1 + x) ^ K :=
      hdu.trans (mul_le_mul_of_nonneg_left hpk (by positivity))
    have hdv' : |(PF.five β hβm).phiV i x - (PF.five β₀ h0_min).phiV i x| ≤ δ * A * (1 + x) ^ K :=
      hdv.trans (mul_le_mul_of_nonneg_left hpk (by positivity))
    have htriU := abs_sub_abs_le_abs_sub ((PF.five β hβm).phiU i x) ((PF.five β₀ h0_min).phiU i x)
    have htriV := abs_sub_abs_le_abs_sub ((PF.five β hβm).phiV i x) ((PF.five β₀ h0_min).phiV i x)
    have hnn1 : 0 ≤ (1 + max 0 Av + |(PF.five β₀ h0_min).phiV i 0|) * (1 + x) ^ K := by
      have := le_max_left (0 : ℝ) Av; positivity
    have hnn2 : 0 ≤ (1 + max 0 Au + |(PF.five β₀ h0_min).phiU i 0|) * (1 + x) ^ K := by
      have := le_max_left (0 : ℝ) Au; positivity
    exact ⟨by dsimp only [C]; linarith, by dsimp only [C]; linarith⟩
  obtain ⟨δw, Cw, kw, hδw, hCw, hw⟩ := hmode .weak
  obtain ⟨δa, Ca, ka, hδa, hCa, ha⟩ := hmode .amp
  obtain ⟨δ1, C1, k1, hδ1, hC1, h1⟩ := hmode .frame1
  obtain ⟨δ2, C2, k2, hδ2, hC2, h2⟩ := hmode .frame2
  obtain ⟨δf, Cf, kf, hδf, hCf, hf⟩ := hmode .fast
  set δ := min (min δw δa) (min (min δ1 δ2) δf)
  set C := max (max Cw Ca) (max (max C1 C2) Cf)
  set K := max (max kw ka) (max (max k1 k2) kf)
  have hδ0 : 0 < δ := lt_min (lt_min hδw hδa) (lt_min (lt_min hδ1 hδ2) hδf)
  have hC1' : 1 ≤ C := hCw.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨ball β₀ δ, ball_mem_nhds β₀ hδ0, C, K, hC1', fun β hβb hβm i x hx => ?_⟩
  have h1x : 1 ≤ 1 + x := by linarith
  have hmem : ∀ {r : ℝ}, δ ≤ r → β ∈ ball β₀ r := fun hr => Metric.ball_subset_ball hr hβb
  have hup : ∀ {Ci : ℝ} {ki : ℕ}, 1 ≤ Ci → Ci ≤ C → ki ≤ K →
      ∀ {u v : ℝ}, |u| ≤ Ci * (1 + x) ^ ki → |v| ≤ Ci * (1 + x) ^ ki →
      |u| ≤ C * (1 + x) ^ K ∧ |v| ≤ C * (1 + x) ^ K := fun {_} {_} hCi hle hk {_} {_} hu hv =>
    ⟨hu.trans (mul_le_mul hle (pow_le_pow_right₀ h1x hk) (by positivity) (by linarith)),
     hv.trans (mul_le_mul hle (pow_le_pow_right₀ h1x hk) (by positivity) (by linarith))⟩
  match i with
  | .weak =>
    have hb := hw β (hmem ((min_le_left _ _).trans (min_le_left _ _))) hβm x hx
    exact hup hCw ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) hb.1 hb.2
  | .amp =>
    have hb := ha β (hmem ((min_le_left _ _).trans (min_le_right _ _))) hβm x hx
    exact hup hCa ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) hb.1 hb.2
  | .frame1 =>
    have hb := h1 β (hmem (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))) hβm x hx
    exact hup hC1 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hb.1 hb.2
  | .frame2 =>
    have hb := h2 β (hmem (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))) hβm x hx
    exact hup hC2 (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hb.1 hb.2
  | .fast =>
    have hb := hf β (hmem ((min_le_right _ _).trans (min_le_right _ _))) hβm x hx
    exact hup hCf ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hb.1 hb.2

set_option maxHeartbeats 400000 in
/-- **D2 Part 2 for `Φ : FinalData ν wPin`** (ZERO external hypotheses!). -/
theorem trajsourcev6_sharpX_part2_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (M : ℝ) (hM : 0 ≤ M) {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁, βstar < y.β t) →
        ExactGaugeH3On Φ.PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβs : Φ.β₁ ≤ y.β s,
          let ys := y.state s
          let as := refA ν (y.β s)
          let Ds := Φ.PF.coupled (y.β s) hβs
          let Wu := ys.filtWu Φ.PF ρ χ F T hβs
          let Wv := ys.filtWv Φ.PF ρ χ F T hβs
          let WX : H2Space as :=
            (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
          ContinuousOn Wu (Ici 0) ∧ ContinuousOn Wv (Ici 0) ∧
          R10.pairFormDomain Ds.ha WX ∧
          (∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ))) ∧
        ContinuousOn (fun s => if hβ : Φ.β₁ ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) M (profEvalE ν (y.β s))
            ((y.state s).filtWu Φ.PF ρ χ F T hβ) ((y.state s).filtWv Φ.PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : Φ.β₁ ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu Φ.PF ρ χ F T hβ)
            ((y.state s).filtWv Φ.PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : Φ.β₁ ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu Φ.PF ρ χ F T hβ)
            ((y.state s).remRv Φ.PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁) := by
  obtain ⟨β_mQ, hβ_mQ_ge, -, hmQ⟩ := modeQ_C1_of_chartCtx Φ hρ hR hχ
  obtain ⟨β_phi, hβ_phi_ge, -, hphi⟩ := phi_toX2_C1 Φ
  obtain ⟨β_pJ, hβ_pJ_ge, -, hpJ⟩ := phi_and_deriv_joint_continuousOn Φ
  obtain ⟨β_pe0, hβ_pe0_ge, hβ_pe0_1, hpe0⟩ := phi_pointwise_C1_and_poly_env Φ
  obtain ⟨β_pe, hβ_pe_le, hpe⟩ := phi_local_poly_env_of_C1 Φ.PF Φ.lam Φ.isNamed β_pe0 hβ_pe0_1
    ((le_max_left _ _).trans hβ_pe0_ge) fun β₀ h₀ hβ₀ i => by
      obtain ⟨δ, k, A, hδ0, hA0, hball, hdot, -⟩ := hpe0 β₀ h₀ hβ₀ i
      exact ⟨δ, k, A, hδ0, hA0, hball, fun β hβ => ⟨(hdot β hβ).2.2.1, (hdot β hβ).2.2.2.1⟩⟩
  exact trajsourcev6_sharpX_part2_gen Φ.hν1 Φ.hν2 Φ.PF Φ.lam Φ.isNamed Φ.modes hρ M hM hR hχ
    β_mQ hβ_mQ_ge (fun hctx Hβ i => ((hmQ hctx Hβ).2 i).1)
    β_phi hβ_phi_ge (fun b hb i β hβ => (hphi b hb i β hβ).1.continuousAt)
    β_pJ hβ_pJ_ge (fun i => ⟨(hpJ i).1, (hpJ i).2.1⟩)
    β_pe (hβ_pe0_ge.trans hβ_pe_le) hpe

end SharpXPart2

end ThermoBlowup.Dyn.Final.D
