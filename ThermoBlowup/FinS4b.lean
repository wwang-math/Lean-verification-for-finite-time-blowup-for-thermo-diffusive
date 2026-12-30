/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 4b): Prepared & Global Bounds for `projPhiDotU`/`projPhiDotV`

Exports `projPhiDot_bounds_final`: for fixed `H ≥ 6`, there exists `K₀ ≥ 100` such that for
every `C : CutsData` with `C.H = H` and `K₀ ≤ C.Kin`, all large `β`, and `i ∈ centralModes`:
- `Continuous (projPhiDotU Φ.PF β hβ i)` and `Continuous (projPhiDotV Φ.PF β hβ i)`,
- `prepFnNorm a P C.H C.Jsp C.Kin (projPhiDotU / √P) (projPhiDotV / √P) ≤ N.eval a`,
- `∀ x ≥ 0, |projPhiDotU| + |projPhiDotV| ≤ N.eval a * √P * (1 + x) ^ 2`,
- `∀ x ≥ cutPoint C.Kin P, (1 + x) ^ (-C.Jsp) * |projPhiDotU| ≤ N.eval a * P ^ (-C.H)`.

Reused by both `FinS4c.lean` (N11 part 3_static) and `FinS5.lean` (N3 part 2).
-/
import ThermoBlowup.FinS4b0
import ThermoBlowup.Canon6
import ThermoBlowup.PreparedFamily

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.Canon ThermoBlowup.CentralSp ThermoBlowup.Wave2

/-! ### 1. Helper lemmas for `Canon.MS` / `Canon.MA` pointwise, continuity, and `X²` estimates -/

/-- `preparedNorm P H J K_g g gu gv` is nonneg and dominates its `[0, 3]` supremum term
whenever `0 ≤ P` and `1 ≤ xof P innerC0 (K_g * log P)`. -/
private lemma preparedNorm_nonneg_and_comp {a P H J K_g : ℝ} (hP : 0 ≤ P)
    (hxg : 1 ≤ xof P innerC0 (K_g * Real.log P))
    (g : H2 a) (gu gv : ℝ → ℂ) :
    0 ≤ preparedNorm P H J K_g g gu gv ∧
    sSup ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) ≤ preparedNorm P H J K_g g gu gv := by
  have h1 : 0 ≤ √P * ‖g‖ := mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg g)
  have h2 : 0 ≤ sSup ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) := by
    apply Real.sSup_nonneg
    rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _
  have h3 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) ''
      Ici (xof P innerC0 (K_g * Real.log P))) := by
    refine mul_nonneg (Real.rpow_nonneg hP H) (Real.sSup_nonneg ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ 1 + x := by have : xof P innerC0 (K_g * Real.log P) ≤ x := hx; linarith
    exact mul_nonneg (Real.rpow_nonneg hx0 (-J)) (norm_nonneg _)
  unfold preparedNorm
  exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h3]⟩

/-- Even reflection of `(ouRep ha u ·).re` is continuous on `ℝ` for every `u ∈ formDomain ha`. -/
private lemma continuous_ouRep_re_abs {a : ℝ} (ha : 0 < a) {u : HSpace a} (hu : u ∈ formDomain ha) :
    Continuous (fun x : ℝ => (ouRep ha u |x|).re) := by
  have hc : ContinuousOn (fun x : ℝ => (ouRep ha u x).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha hu).1
  exact hc.comp_continuous continuous_abs (fun x => abs_nonneg x)

/-- `x2Norm` of the real even representative `(ouRep ha M.{1,2} |x|).re / √P` of a self-conjugate
domain element `M` is at most `√2 * ‖M‖ / √P`. -/
private lemma x2Norm_ouRep_div_sqrtP {a P : ℝ} (ha : 0 < a) (hP0 : 0 < P)
    (M : (ouDomain ha).prod (ouDomain ha)) (hstar : star (M : H2 a) = M) :
    x2Norm a (fun x => (ouRep ha (M : H2 a).1 |x|).re / √P)
      (fun x => (ouRep ha (M : H2 a).2 |x|).re / √P) ≤ √2 * ‖(M : H2 a)‖ / √P := by
  have hM1 : (M : H2 a).1 ∈ ouDomain ha := (Submodule.mem_prod.mp M.2).1
  have hM2 : (M : H2 a).2 ∈ ouDomain ha := (Submodule.mem_prod.mp M.2).2
  have hre1 := (ouRep_re_of_star ha ⟨_, hM1⟩ (congrArg Prod.fst hstar)).1
  have hre2 := (ouRep_re_of_star ha ⟨_, hM2⟩ (congrArg Prod.snd hstar)).1
  have hae1 : (fun x => ((ouRep ha (M : H2 a).1 |x|).re : ℂ)) =ᵐ[ouMeasure a] ((M : H2 a).1 : ℝ → ℂ) := by
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, hM1⟩)).2.1,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx_rep hx_pos
    rw [abs_of_pos hx_pos, ← (hre1 x hx_pos.le).1, hx_rep]
  have hae2 : (fun x => ((ouRep ha (M : H2 a).2 |x|).re : ℂ)) =ᵐ[ouMeasure a] ((M : H2 a).2 : ℝ → ℂ) := by
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, hM2⟩)).2.1,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx_rep hx_pos
    rw [abs_of_pos hx_pos, ← (hre2 x hx_pos.le).1, hx_rep]
  have hm1 : MemLp (fun x => ((ouRep ha (M : H2 a).1 |x|).re : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (M : H2 a).1).ae_eq hae1.symm
  have hm2 : MemLp (fun x => ((ouRep ha (M : H2 a).2 |x|).re : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (M : H2 a).2).ae_eq hae2.symm
  have hto : toX2 a (fun x => (ouRep ha (M : H2 a).1 |x|).re)
      (fun x => (ouRep ha (M : H2 a).2 |x|).re) = (M : H2 a) := by
    apply Prod.ext
    · change R10.toLpOU a (fun x => ((ouRep ha (M : H2 a).1 |x|).re : ℂ)) = (M : H2 a).1
      rw [R10.toLpOU_eq_of_memLp hm1]; exact Lp.ext (hm1.coeFn_toLp.trans hae1)
    · change R10.toLpOU a (fun x => ((ouRep ha (M : H2 a).2 |x|).re : ℂ)) = (M : H2 a).2
      rw [R10.toLpOU_eq_of_memLp hm2]; exact Lp.ext (hm2.coeFn_toLp.trans hae2)
  have hsc : x2Norm a (fun x => (ouRep ha (M : H2 a).1 |x|).re / √P)
      (fun x => (ouRep ha (M : H2 a).2 |x|).re / √P) =
      x2Norm a (fun x => (ouRep ha (M : H2 a).1 |x|).re)
        (fun x => (ouRep ha (M : H2 a).2 |x|).re) / √P := by
    unfold x2Norm
    have hsqP : (√P) ^ 2 = P := Real.sq_sqrt hP0.le
    have hrew : (∫ x in Ioi (0 : ℝ),
        (((ouRep ha (M : H2 a).1 |x|).re / √P) ^ 2 + ((ouRep ha (M : H2 a).2 |x|).re / √P) ^ 2) * gw a x) =
        P⁻¹ * ∫ x in Ioi (0 : ℝ),
          ((ouRep ha (M : H2 a).1 |x|).re ^ 2 + (ouRep ha (M : H2 a).2 |x|).re ^ 2) * gw a x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [div_pow, div_pow, hsqP]; ring
    rw [hrew, Real.sqrt_mul (inv_nonneg.mpr hP0.le), Real.sqrt_inv, inv_mul_eq_div]
  rw [hsc]
  have hle := x2Norm_le_sqrt2_norm_toX2 ha hm1 hm2
  rw [hto] at hle
  exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg P)

/-- Pointwise bound on `[0, 3]` and global quadratic envelope on `[0, ∞)` for a self-conjugate
complementary column `M = W - ψS(W) φS - ψA(W) φA` from `centralenvv4_prepared_canon`,
`centralenvv4_spatial_canon`, `canon_weakgauge_bundle`, and `central_core_family`. -/
private lemma canon_M_pointwise_pack {a P Ps H K_g B_pr B_0 : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hP1 : 1 ≤ P) (hPs100 : 100 ≤ Ps)
    (hPs_le_2P : Ps ≤ 2 * P) (hlogP_le : Real.log P ≤ a) (hH0 : 0 ≤ H)
    (hKg100 : 100 ≤ K_g) (hBpr0 : 0 ≤ B_pr) (hB0 : 0 ≤ B_0)
    (hxg1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (hxg32 : xof Ps innerC0 (K_g * Real.log Ps) ≤ 3 / 2)
    (M : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (M : H2 a) = M)
    (h01 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖ouRep ha (M : H2 a).1 x‖ + ‖ouRep ha (M : H2 a).2 x‖ ≤ B_0 * √P)
    (hcomp_sup : sSup ((fun x : ℝ => ‖((x : ℂ) * ouRepD ha (M : H2 a).1 x,
        (x : ℂ) * ouRepD ha (M : H2 a).2 x)‖) '' Icc (0 : ℝ) 3) ≤ B_pr * Ps)
    (hhot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (M : H2 a).1 x‖ ≤ B_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (M : H2 a).2 x‖ ≤ B_pr * (1 + x)) :
    let B_tot := B_0 + (4 * K_g + 40) * B_pr * (a + 1)
    (∀ x ∈ Icc (0 : ℝ) 3,
      |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re| ≤ B_tot * √P) ∧
    (∀ x ≥ 0,
      |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re| ≤ B_tot * √P * (1 + x) ^ 2) := by
  intro B_tot
  have hP0 : 0 < P := by linarith
  have hsP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hPs0 : 0 < Ps := by linarith
  have hPsH1 : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hM1 : (M : H2 a).1 ∈ ouDomain ha := (Submodule.mem_prod.mp M.2).1
  have hM2 : (M : H2 a).2 ∈ ouDomain ha := (Submodule.mem_prod.mp M.2).2
  let x_g := xof Ps innerC0 (K_g * Real.log Ps)
  -- Derivative bound on `[1, x_g] ⊆ [0, 3]` from `hcomp_sup`
  have hD_bdd : ∀ t ∈ Icc (1 : ℝ) x_g,
      |(ouRepD ha (M : H2 a).1 t).re| ≤ B_pr * Ps ∧
      |(ouRepD ha (M : H2 a).2 t).re| ≤ B_pr * Ps := by
    have hcont : ContinuousOn (fun x : ℝ => ‖((x : ℂ) * ouRepD ha (M : H2 a).1 x,
        (x : ℂ) * ouRepD ha (M : H2 a).2 x)‖) (Icc (0 : ℝ) 3) := by
      have hc1 : ContinuousOn (ouRepD ha (M : H2 a).1) (Icc (0 : ℝ) 3) :=
        (ouRep_domain ha ⟨_, hM1⟩).1.mono (fun _ hx => hx.1)
      have hc2 : ContinuousOn (ouRepD ha (M : H2 a).2) (Icc (0 : ℝ) 3) :=
        (ouRep_domain ha ⟨_, hM2⟩).1.mono (fun _ hx => hx.1)
      exact ((Complex.continuous_ofReal.continuousOn.mul hc1).prodMk
        (Complex.continuous_ofReal.continuousOn.mul hc2)).norm
    have hbdd : BddAbove ((fun x : ℝ => ‖((x : ℂ) * ouRepD ha (M : H2 a).1 x,
        (x : ℂ) * ouRepD ha (M : H2 a).2 x)‖) '' Icc (0 : ℝ) 3) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    intro t ht
    have ht03 : t ∈ Icc (0 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2, hxg32]⟩
    have hsup := (le_csSup hbdd ⟨t, ht03, rfl⟩).trans hcomp_sup
    have ht1 : 1 ≤ t := ht.1
    have ht_abs : |t| = t := abs_of_nonneg (by linarith)
    constructor
    · calc |(ouRepD ha (M : H2 a).1 t).re|
          ≤ ‖ouRepD ha (M : H2 a).1 t‖ := Complex.abs_re_le_norm _
        _ ≤ t * ‖ouRepD ha (M : H2 a).1 t‖ := le_mul_of_one_le_left (norm_nonneg _) ht1
        _ = ‖(t : ℂ) * ouRepD ha (M : H2 a).1 t‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ht_abs]
        _ ≤ ‖((t : ℂ) * ouRepD ha (M : H2 a).1 t, (t : ℂ) * ouRepD ha (M : H2 a).2 t)‖ :=
            norm_fst_le ((t : ℂ) * ouRepD ha (M : H2 a).1 t, (t : ℂ) * ouRepD ha (M : H2 a).2 t)
        _ ≤ B_pr * Ps := hsup
    · calc |(ouRepD ha (M : H2 a).2 t).re|
          ≤ ‖ouRepD ha (M : H2 a).2 t‖ := Complex.abs_re_le_norm _
        _ ≤ t * ‖ouRepD ha (M : H2 a).2 t‖ := le_mul_of_one_le_left (norm_nonneg _) ht1
        _ = ‖(t : ℂ) * ouRepD ha (M : H2 a).2 t‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ht_abs]
        _ ≤ ‖((t : ℂ) * ouRepD ha (M : H2 a).1 t, (t : ℂ) * ouRepD ha (M : H2 a).2 t)‖ :=
            norm_snd_le ((t : ℂ) * ouRepD ha (M : H2 a).1 t, (t : ℂ) * ouRepD ha (M : H2 a).2 t)
        _ ≤ B_pr * Ps := hsup
  -- Length bound `Ps * (x_g - 1) ≤ (2 * K_g + 2) * (a + 1)`
  have hlen : Ps * (x_g - 1) ≤ (2 * K_g + 2) * (a + 1) := by
    have hlogPs_le : Real.log Ps ≤ a + 1 := by
      have h1 : Real.log Ps ≤ Real.log (2 * P) := Real.log_le_log hPs0 hPs_le_2P
      rw [Real.log_mul two_ne_zero hP0.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith only [h1, hlog2, hlogP_le]
    have hmul : Ps * (x_g - 1) = K_g * Real.log Ps - innerC0 := by
      dsimp only [x_g]; unfold xof; field_simp [hPs0.ne']; ring
    rw [hmul]
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.1]
    have h1 : K_g * Real.log Ps ≤ K_g * (a + 1) := mul_le_mul_of_nonneg_left hlogPs_le (by linarith)
    nlinarith only [h1, hc0, ha1, hKg100]
  -- Bound on `[1, x_g]` via MVT from `x` to `x_g`
  have h1_xg : ∀ x ∈ Icc (1 : ℝ) x_g,
      |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re| ≤
        (4 * K_g + 40) * B_pr * (a + 1) := by
    intro x hx
    have hre1_d := (ouRep_re_of_star ha ⟨_, hM1⟩ (congrArg Prod.fst hstar)).2
    have hre2_d := (ouRep_re_of_star ha ⟨_, hM2⟩ (congrArg Prod.snd hstar)).2
    have hmvt1 : |(ouRep ha (M : H2 a).1 x).re - (ouRep ha (M : H2 a).1 x_g).re| ≤
        B_pr * Ps * (x_g - 1) := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => (ouRep ha (M : H2 a).1 t).re)
        (f' := fun t => (ouRepD ha (M : H2 a).1 t).re) (C := B_pr * Ps)
        (fun t ht => (hre1_d t (by linarith [ht.1])).1.hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact (hD_bdd t ht).1)
        (convex_Icc 1 x_g) ⟨hxg1, le_rfl⟩ hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      have hdx : |x - x_g| ≤ x_g - 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
      exact h.trans (mul_le_mul_of_nonneg_left hdx (by positivity))
    have hmvt2 : |(ouRep ha (M : H2 a).2 x).re - (ouRep ha (M : H2 a).2 x_g).re| ≤
        B_pr * Ps * (x_g - 1) := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => (ouRep ha (M : H2 a).2 t).re)
        (f' := fun t => (ouRepD ha (M : H2 a).2 t).re) (C := B_pr * Ps)
        (fun t ht => (hre2_d t (by linarith [ht.1])).1.hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact (hD_bdd t ht).2)
        (convex_Icc 1 x_g) ⟨hxg1, le_rfl⟩ hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      have hdx : |x - x_g| ≤ x_g - 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
      exact h.trans (mul_le_mul_of_nonneg_left hdx (by positivity))
    obtain ⟨hxg_u, hxg_v⟩ := hhot x_g le_rfl
    have h1xg : (1 + x_g) ^ (5 / 4 : ℝ) ≤ 16 := by
      calc (1 + x_g) ^ (5 / 4 : ℝ) ≤ (1 + x_g) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hxg1]) (by norm_num)
        _ = (1 + x_g) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        _ ≤ 16 := by nlinarith only [hxg1, hxg32]
    have hu_xg : |(ouRep ha (M : H2 a).1 x_g).re| ≤ 16 * B_pr := by
      calc |(ouRep ha (M : H2 a).1 x_g).re|
          ≤ ‖ouRep ha (M : H2 a).1 x_g‖ := Complex.abs_re_le_norm _
        _ ≤ B_pr * Ps ^ (-H) * (1 + x_g) ^ (5 / 4 : ℝ) := hxg_u
        _ ≤ B_pr * 1 * 16 := mul_le_mul (mul_le_mul_of_nonneg_left hPsH1 hBpr0) h1xg
            (Real.rpow_nonneg (by linarith [hxg1]) _) (by positivity)
        _ = 16 * B_pr := by ring
    have hv_xg : |(ouRep ha (M : H2 a).2 x_g).re| ≤ 4 * B_pr := by
      calc |(ouRep ha (M : H2 a).2 x_g).re|
          ≤ ‖ouRep ha (M : H2 a).2 x_g‖ := Complex.abs_re_le_norm _
        _ ≤ B_pr * (1 + x_g) := hxg_v
        _ ≤ B_pr * 4 := mul_le_mul_of_nonneg_left (by linarith [hxg32]) hBpr0
        _ = 4 * B_pr := by ring
    have htri1 : |(ouRep ha (M : H2 a).1 x).re| ≤ |(ouRep ha (M : H2 a).1 x_g).re| + B_pr * Ps * (x_g - 1) := by
      have := abs_sub_abs_le_abs_sub (ouRep ha (M : H2 a).1 x).re (ouRep ha (M : H2 a).1 x_g).re
      linarith only [this, hmvt1]
    have htri2 : |(ouRep ha (M : H2 a).2 x).re| ≤ |(ouRep ha (M : H2 a).2 x_g).re| + B_pr * Ps * (x_g - 1) := by
      have := abs_sub_abs_le_abs_sub (ouRep ha (M : H2 a).2 x).re (ouRep ha (M : H2 a).2 x_g).re
      linarith only [this, hmvt2]
    have hstep : B_pr * Ps * (x_g - 1) ≤ (2 * K_g + 2) * B_pr * (a + 1) := by
      calc B_pr * Ps * (x_g - 1) = B_pr * (Ps * (x_g - 1)) := by ring
        _ ≤ B_pr * ((2 * K_g + 2) * (a + 1)) := mul_le_mul_of_nonneg_left hlen hBpr0
        _ = (2 * K_g + 2) * B_pr * (a + 1) := by ring
    have h20 : 20 * B_pr ≤ 36 * B_pr * (a + 1) := by nlinarith only [hBpr0, ha1]
    linarith only [htri1, htri2, hu_xg, hv_xg, hstep, h20]
  -- Combine `[0, 1]`, `[1, x_g]`, and `[x_g, ∞)`
  have hBtot_ge1 : (4 * K_g + 40) * B_pr * (a + 1) ≤ B_tot := by
    dsimp only [B_tot]; linarith only [hB0]
  have hBtot_ge0 : B_0 ≤ B_tot := by
    dsimp only [B_tot]; have : 0 ≤ (4 * K_g + 40) * B_pr * (a + 1) := by positivity
    linarith only [this]
  have hBtot0 : 0 ≤ B_tot := le_trans hB0 hBtot_ge0
  constructor
  · intro x hx
    rcases le_total x 1 with hx1 | hx1
    · have h := h01 x ⟨hx.1, hx1⟩
      have hre : |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re| ≤ B_0 * √P := by
        linarith only [h, Complex.abs_re_le_norm (ouRep ha (M : H2 a).1 x),
          Complex.abs_re_le_norm (ouRep ha (M : H2 a).2 x)]
      exact hre.trans (mul_le_mul_of_nonneg_right hBtot_ge0 (Real.sqrt_nonneg P))
    · rcases le_total x x_g with hxxg | hxxg
      · exact (h1_xg x ⟨hx1, hxxg⟩).trans (hBtot_ge1.trans (le_mul_of_one_le_right hBtot0 hsP1))
      · obtain ⟨hu, hv⟩ := hhot x hxxg
        have h1x : (1 + x) ^ (5 / 4 : ℝ) ≤ 16 := by
          calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by norm_num)
            _ = (1 + x) ^ (2 : ℕ) := Real.rpow_natCast _ 2
            _ ≤ 16 := by nlinarith only [hx.1, hx.2]
        have hu' : |(ouRep ha (M : H2 a).1 x).re| ≤ 16 * B_pr := by
          calc |(ouRep ha (M : H2 a).1 x).re| ≤ ‖ouRep ha (M : H2 a).1 x‖ := Complex.abs_re_le_norm _
            _ ≤ B_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := hu
            _ ≤ B_pr * 1 * 16 := mul_le_mul (mul_le_mul_of_nonneg_left hPsH1 hBpr0) h1x
                (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity)
            _ = 16 * B_pr := by ring
        have hv' : |(ouRep ha (M : H2 a).2 x).re| ≤ 4 * B_pr := by
          calc |(ouRep ha (M : H2 a).2 x).re| ≤ ‖ouRep ha (M : H2 a).2 x‖ := Complex.abs_re_le_norm _
            _ ≤ B_pr * (1 + x) := hv
            _ ≤ B_pr * 4 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hBpr0
            _ = 4 * B_pr := by ring
        have h20 : 20 * B_pr ≤ (4 * K_g + 40) * B_pr * (a + 1) := by
          have hc : 20 ≤ (4 * K_g + 40) * (a + 1) := by nlinarith only [ha1, hKg100]
          calc 20 * B_pr ≤ ((4 * K_g + 40) * (a + 1)) * B_pr := mul_le_mul_of_nonneg_right hc hBpr0
            _ = (4 * K_g + 40) * B_pr * (a + 1) := by ring
        calc |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re|
            ≤ 20 * B_pr := by linarith only [hu', hv']
          _ ≤ B_tot := h20.trans hBtot_ge1
          _ ≤ B_tot * √P := le_mul_of_one_le_right hBtot0 hsP1
  · intro x hx
    have h1x_sq : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    rcases le_total x 1 with hx1 | hx1
    · have h := h01 x ⟨hx, hx1⟩
      have hre : |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re| ≤ B_0 * √P := by
        linarith only [h, Complex.abs_re_le_norm (ouRep ha (M : H2 a).1 x),
          Complex.abs_re_le_norm (ouRep ha (M : H2 a).2 x)]
      exact hre.trans ((mul_le_mul_of_nonneg_right hBtot_ge0 (Real.sqrt_nonneg P)).trans
        (le_mul_of_one_le_right (by positivity) h1x_sq))
    · rcases le_total x x_g with hxxg | hxxg
      · exact (h1_xg x ⟨hx1, hxxg⟩).trans ((hBtot_ge1.trans (le_mul_of_one_le_right hBtot0 hsP1)).trans
          (le_mul_of_one_le_right (by positivity) h1x_sq))
      · obtain ⟨hu, hv⟩ := hhot x hxxg
        have h54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
          calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (1 + x) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        have h12 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
        have hu' : |(ouRep ha (M : H2 a).1 x).re| ≤ B_pr * (1 + x) ^ 2 := by
          calc |(ouRep ha (M : H2 a).1 x).re| ≤ ‖ouRep ha (M : H2 a).1 x‖ := Complex.abs_re_le_norm _
            _ ≤ B_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := hu
            _ ≤ B_pr * 1 * (1 + x) ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left hPsH1 hBpr0) h54
                (Real.rpow_nonneg (by linarith) _) (by positivity)
            _ = B_pr * (1 + x) ^ 2 := by ring
        have hv' : |(ouRep ha (M : H2 a).2 x).re| ≤ B_pr * (1 + x) ^ 2 := by
          calc |(ouRep ha (M : H2 a).2 x).re| ≤ ‖ouRep ha (M : H2 a).2 x‖ := Complex.abs_re_le_norm _
            _ ≤ B_pr * (1 + x) := hv
            _ ≤ B_pr * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h12 hBpr0
        have h2B : 2 * B_pr ≤ B_tot := by
          have hc : 2 ≤ (4 * K_g + 40) * (a + 1) := by nlinarith only [ha1, hKg100]
          have : 2 * B_pr ≤ (4 * K_g + 40) * B_pr * (a + 1) := by
            calc 2 * B_pr ≤ ((4 * K_g + 40) * (a + 1)) * B_pr := mul_le_mul_of_nonneg_right hc hBpr0
              _ = (4 * K_g + 40) * B_pr * (a + 1) := by ring
          exact this.trans hBtot_ge1
        calc |(ouRep ha (M : H2 a).1 x).re| + |(ouRep ha (M : H2 a).2 x).re|
            ≤ (2 * B_pr) * (1 + x) ^ 2 := by linarith only [hu', hv']
          _ ≤ (B_tot * √P) * (1 + x) ^ 2 :=
              mul_le_mul_of_nonneg_right (h2B.trans (le_mul_of_one_le_right hBtot0 hsP1)) (sq_nonneg _)

/-! ### 2. Main theorem: `projPhiDot_bounds_final` -/

set_option maxHeartbeats 2800000 in
/-- **Uniform prepared-norm, continuity, global quadratic envelope, and hot-tail bounds for
`projPhiDotU`/`projPhiDotV`** (`i ∈ centralModes`) in exact cut order `C.H = H → K₀ ≤ C.Kin`. -/
theorem projPhiDot_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH6 : 6 ≤ H) :
    ∃ K₀ : ℝ, 100 ≤ K₀ ∧ ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin →
      ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧ 4 < β₀ ∧
        ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
          let a := refA ν β
          let P := refP ν β
          ∀ i ∈ centralModes,
            Continuous (projPhiDotU Φ.PF β hβ i) ∧
            Continuous (projPhiDotV Φ.PF β hβ i) ∧
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => projPhiDotU Φ.PF β hβ i x / √P)
              (fun x => projPhiDotV Φ.PF β hβ i x / √P) ≤ N.eval a ∧
            (∀ x ≥ 0, |projPhiDotU Φ.PF β hβ i x| + |projPhiDotV Φ.PF β hβ i x| ≤
              N.eval a * √P * (1 + x) ^ 2) ∧
            (∀ x ≥ cutPoint C.Kin P,
              (1 + x) ^ (-C.Jsp) * |projPhiDotU Φ.PF β hβ i x| ≤ N.eval a * P ^ (-C.H)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- Upstream canonical theorems (depend ONLY on `H`, NOT on `C`!)
  obtain ⟨K_g, C_pr, k_pr, _, hKg100, hCpr0, β_pr, hpr⟩ :=
    Canon.centralenvv4_prepared_canon canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (K_strip := 0) le_rfl (H := H) hH6 (J := 4) (by norm_num) hω hωs hd₀
  obtain ⟨_, C_sp, k_sp, _, _, hCsp0, β_sp, hsp⟩ :=
    Canon.centralenvv4_spatial_canon canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (K_strip := 0) le_rfl
  obtain ⟨_, _, C_proj, C_wg, C_col, _, _, k_proj, k_wg, k_col, _, _, hCproj0, hCwg0, hCcol0, β_wg, hwg⟩ :=
    Canon.canon_weakgauge_bundle canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨_, _, N_D, _, _, hND0, β_st, hst⟩ :=
    Canon.canon_central_static_family canonColdFamily hν1 hν2
  obtain ⟨K_cc, _, hcc_all⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, hCcc1, β_cc, hcc⟩ := hcc_all K_cc le_rfl
  obtain ⟨_, _, β_eig, _, heig_c⟩ := Φ.isNamed.named.central.eig
  obtain ⟨β_q0, hβ_q01, hq0⟩ := projPhiDot_eq_canon_Q0 Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Choose `K₀ := 4 * K_g + 100` (depends ONLY on `H` and `ν`!)
  refine ⟨4 * K_g + 100, by linarith, fun C hCH hCKin => ?_⟩
  -- Opaque combined polynomial constants
  obtain ⟨C_W, hCW_eq⟩ : ∃ x, x = max C_wg C_col := ⟨_, rfl⟩
  obtain ⟨k_W, hkW_eq⟩ : ∃ k, k = max k_wg k_col := ⟨_, rfl⟩
  have hCW0 : 0 ≤ C_W := by rw [hCW_eq]; exact le_trans hCwg0 (le_max_left _ _)
  obtain ⟨C_0, hC0_eq⟩ : ∃ x, x = (4 * C_W + 4 * C_sp) +
      2 * C_proj * C_W * (4 + 4 * N_D + 4 * C_cc) := ⟨_, rfl⟩
  obtain ⟨k_0, hk0_eq⟩ : ∃ k, k = max (max (k_W + 1) k_sp) (k_proj + k_W + max 17 n_cc) := ⟨_, rfl⟩
  have hC0_nn : 0 ≤ C_0 := by rw [hC0_eq]; positivity
  obtain ⟨C_tot, hCtot_eq⟩ : ∃ x, x = C_0 + (4 * K_g + 40) * C_pr := ⟨_, rfl⟩
  obtain ⟨k_tot, hktot_eq⟩ : ∃ k, k = max k_0 (k_pr + 1) := ⟨_, rfl⟩
  have hCtot0 : 0 ≤ C_tot := by rw [hCtot_eq]; positivity
  obtain ⟨C_fin, hCfin_eq⟩ : ∃ x, x = 2 * (2 * C_pr + C_tot + (2 : ℝ) ^ H * C_pr) + 1 := ⟨_, rfl⟩
  have hCfin0 : 0 < C_fin := by rw [hCfin_eq]; positivity
  let N : PosPoly := (PosPoly.const C_fin hCfin0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow k_tot)
  let β_base : ℝ := max (max (max (max Φ.β₁ 5) β_pr) (max β_sp β_wg))
    (max (max β_st β_cc) (max (max β_eig β_q0) β_cf))
  refine ⟨N, β_base,
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5)
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ hβ₀ hβ_base => ?_⟩
  simp only [β_base, max_le_iff] at hβ_base
  obtain ⟨⟨⟨⟨_, _⟩, hβ_pr⟩, hβ_sp, hβ_wg⟩, ⟨hβ_st, hβ_cc⟩, ⟨hβ_eig, hβ_q0⟩, hβ_cf⟩ := hβ_base
  -- Unpack all upstream bounds at `β₀`
  obtain ⟨ha₀, ha800, hPs100, hxg1, hxg32,
    _, _, hMS_star, hMS_prep, _, _, hMS_n, _, _, _, _, hMS_hot,
    _, _, hMA_star, hMA_prep, _, _, hMA_n, _, _, _, _, hMA_hot⟩ := hpr β₀ hβ_pr
  obtain ⟨_, _, _, _, _, hSpS1, _, _, hSpA1, _, _⟩ := hsp β₀ hβ_sp
  obtain ⟨_, _, WG⟩ := hwg β₀ hβ_wg
  obtain ⟨_, hst₀⟩ := hst β₀ hβ_st
  obtain ⟨_, _, _, _, _, _, _, _, hPs_le_2P, hP_le_2Ps,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, _, _, _, _, _, _, _, _, _, _, _,
    _, hφS_hilb, _, _, hφS_f1, hφS_f2, hφA_eig, hφA_0, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hst₀ ha₀
  obtain ⟨_, _, _, _, _, hcc₀⟩ := hcc β₀ hβ_cc
  obtain ⟨⟨Dt⟩, hlamS_nam_neg, hlamA_nam_pos, _, _, hspec_t⟩ := heig_c β₀ hβ_eig
  obtain ⟨rS, hrS_lo, hrS_hi, hprojA, hprojS⟩ := hq0 β₀ hβ₀ hβ_q0
  have hCF₀ := hcf β₀ hβ_cf ν hνI
  let a₀ : ℝ := Canon.a canonK canonK' ν β₀
  let P₀ : ℝ := Canon.Pb canonK canonK' ν β₀
  let Ps : ℝ := Canon.Ps canonK canonK' ν β₀
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF₀.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha50]
  have ha1p : 1 ≤ a₀ + 1 := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF₀.hPb
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hsP0 : 0 < √P₀ := Real.sqrt_pos.mpr hP0
  have hexp_sP : Real.exp (a₀ / 4) ≤ √P₀ := by
    have h1 : Real.exp (a₀ / 2) ≤ P₀ := hCF₀.hexpP
    have h2 : Real.exp (a₀ / 4) ^ 2 = Real.exp (a₀ / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [Real.le_sqrt (Real.exp_pos _).le hP0.le, h2]; exact h1
  have hlogP_le : Real.log P₀ ≤ a₀ := hCF₀.hlogP
  -- Cut comparison: `xof Ps innerC0 (K_g * log Ps) ≤ cutPoint C.Kin P₀`
  have hxg_le_Kin : xof Ps innerC0 (K_g * Real.log Ps) ≤ cutPoint C.Kin P₀ := by
    unfold xof cutPoint
    have hlogP4 : 4 ≤ Real.log P₀ := by
      rw [Real.le_log_iff_exp_le hP0]
      have h1 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
      linarith only [h1, h2, hP8]
    have hlogPs_le : Real.log Ps ≤ 2 * Real.log P₀ := by
      have h1 : Real.log Ps ≤ Real.log (2 * P₀) := Real.log_le_log hPs0 hPs_le_2P
      rw [Real.log_mul two_ne_zero hP0.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith only [h1, hlog2, hlogP4]
    have hc0_lo : -innerC0 ≤ Real.log P₀ := by linarith only [innerC0_bounds.1, hlogP4]
    have hc0_hi : innerC0 ≤ Real.log P₀ := by linarith only [innerC0_bounds.2, hlogP4]
    have hnum_le : K_g * Real.log Ps - innerC0 ≤ (2 * K_g + 1) * Real.log P₀ := by
      nlinarith only [hlogPs_le, hc0_lo, hKg100]
    have hPs_ge : P₀ / 2 ≤ Ps := by linarith only [hP_le_2Ps]
    have hdiv_le : (K_g * Real.log Ps - innerC0) / Ps ≤ (4 * K_g + 2) * Real.log P₀ / P₀ := by
      calc (K_g * Real.log Ps - innerC0) / Ps
          ≤ ((2 * K_g + 1) * Real.log P₀) / Ps := div_le_div_of_nonneg_right hnum_le hPs0.le
        _ ≤ ((2 * K_g + 1) * Real.log P₀) / (P₀ / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPs_ge
        _ = (4 * K_g + 2) * Real.log P₀ / P₀ := by ring
    have hrhs_ge : (C.Kin - 1) * Real.log P₀ / P₀ ≤ (C.Kin * Real.log P₀ - innerC0) / P₀ :=
      div_le_div_of_nonneg_right (by linarith only [hc0_hi]) hP0.le
    have hK_ineq : (4 * K_g + 2) * Real.log P₀ / P₀ ≤ (C.Kin - 1) * Real.log P₀ / P₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCKin]) (by linarith only [hlogP4])) hP0.le
    linarith only [hdiv_le, hrhs_ge, hK_ineq]
  -- `[0, 1]` pointwise bounds for `Canon.phiS`, `Canon.phiA`, `Canon.WS`, `Canon.WA`
  let φS := Canon.phiS canonK canonK' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA canonK canonK' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS canonK canonK' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA canonK canonK' ν β₀ hν1 hν2.le ha₀
  let WS := Canon.WS canonK canonK' ν β₀ hν1 hν2.le ha₀
  let WA := Canon.WA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀
  let MS := Canon.MS canonK canonK' ν β₀ hν1 hν2.le ha₀
  let MA := Canon.MA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀
  have hexp_x : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (a₀ * x ^ 2 / 4) ≤ √P₀ := fun x hx => by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2]
    calc Real.exp (a₀ * x ^ 2 / 4) ≤ Real.exp (a₀ / 4) := Real.exp_le_exp.mpr (by nlinarith only [ha1, hx2])
      _ ≤ √P₀ := hexp_sP
  -- `φS` on `[0, 1]` via `norm_ouRep_le_of_norm_form`
  have hφS_01 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖ouRep ha₀ (φS : H2 a₀).1 x‖ + ‖ouRep ha₀ (φS : H2 a₀).2 x‖ ≤
        (4 + 4 * N_D) * (a₀ + 1) ^ 17 * √P₀ := by
    intro x hx
    have hn1 : ‖(φS : H2 a₀).1‖ ≤ 1 := by
      have hsq : ‖(φS : H2 a₀).1‖ ^ 2 ≤ 1 := by
        have h1 : ‖(φS : H2 a₀).1‖ ^ 2 + ‖(φS : H2 a₀).2‖ ^ 2 = 1 := hφS_hilb
        have h2 : 0 ≤ ‖(φS : H2 a₀).2‖ ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have h0 : 0 ≤ ‖(φS : H2 a₀).1‖ := norm_nonneg _
      nlinarith only [hsq, h0]
    have hn2 : ‖(φS : H2 a₀).2‖ ≤ 1 := by
      have hsq : ‖(φS : H2 a₀).2‖ ^ 2 ≤ 1 := by
        have h1 : ‖(φS : H2 a₀).1‖ ^ 2 + ‖(φS : H2 a₀).2‖ ^ 2 = 1 := hφS_hilb
        have h2 : 0 ≤ ‖(φS : H2 a₀).1‖ ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have h0 : 0 ≤ ‖(φS : H2 a₀).2‖ := norm_nonneg _
      nlinarith only [hsq, h0]
    have h1 := norm_ouRep_le_of_norm_form ha₀
      (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).1⟩) hx.1 hn1 hφS_f1
    have h2 := norm_ouRep_le_of_norm_form ha₀
      (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).2⟩) hx.1 hn2 hφS_f2
    rw [Real.sqrt_sq (by positivity : 0 ≤ N_D * (a₀ + 1) ^ 17)] at h1 h2
    have hpa1 : a₀ + 1 ≤ (a₀ + 1) ^ 17 := le_self_pow₀ ha1p (by norm_num)
    have hbr : 2 * 1 * (a₀ + 1) + 2 * (N_D * (a₀ + 1) ^ 17) ≤ (2 + 2 * N_D) * (a₀ + 1) ^ 17 := by
      nlinarith only [hpa1, hND0]
    have h1' : ‖ouRep ha₀ (φS : H2 a₀).1 x‖ ≤ (2 + 2 * N_D) * (a₀ + 1) ^ 17 * √P₀ := by
      calc _ ≤ Real.exp (a₀ * x ^ 2 / 4) * ((2 + 2 * N_D) * (a₀ + 1) ^ 17) :=
              h1.trans (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
        _ ≤ √P₀ * ((2 + 2 * N_D) * (a₀ + 1) ^ 17) :=
            mul_le_mul_of_nonneg_right (hexp_x x hx) (by positivity)
        _ = _ := by ring
    have h2' : ‖ouRep ha₀ (φS : H2 a₀).2 x‖ ≤ (2 + 2 * N_D) * (a₀ + 1) ^ 17 * √P₀ := by
      calc _ ≤ Real.exp (a₀ * x ^ 2 / 4) * ((2 + 2 * N_D) * (a₀ + 1) ^ 17) :=
              h2.trans (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
        _ ≤ √P₀ * ((2 + 2 * N_D) * (a₀ + 1) ^ 17) :=
            mul_le_mul_of_nonneg_right (hexp_x x hx) (by positivity)
        _ = _ := by ring
    linarith only [h1', h2']
  -- `φA` on `[0, 1]` via `CentralCore.central_core_family`
  have hφA_01 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖ouRep ha₀ (φA : H2 a₀).1 x‖ + ‖ouRep ha₀ (φA : H2 a₀).2 x‖ ≤
        4 * C_cc * (a₀ + 1) ^ n_cc * √P₀ := by
    have hL_eq : Dt.linOp = Canon.L canonK canonK' ν β₀ hν1 hν2.le ha₀ :=
      coupledLin_eq_canonL hν1 hν2.le ha₀ Dt.hE_eq Dt.hμ_eq (fun x => congrFun Dt.hF_eq x)
    have hφA_ne : (φA : H2 a₀) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at hφA_0
      exact zero_ne_one hφA_0
    have hlamA_eq : Canon.lamA canonK canonK' ν β₀ = Φ.lam .amp β₀ := by
      have hA_not : (Canon.lamA canonK canonK' ν β₀ : ℂ) ∉ nonEig Dt.linOp := fun hmem =>
        hφA_ne (hmem _ (by rw [hL_eq]; exact hφA_eig))
      have hA_or := (hspec_t Dt).1 (Canon.lamA canonK canonK' ν β₀ : ℂ)
        (by rw [Complex.ofReal_re]; change |Canon.lamA canonK canonK' ν β₀| ≤ a₀ / 32; linarith only [hlamA_le1, ha800]) |>.mp hA_not
      rcases hA_or with h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [hlamA_pos, hlamS_nam_neg, this]
      · exact Complex.ofReal_injective h
    have hcb := (hcc₀ Dt (Canon.lamA canonK canonK' ν β₀) φA (by rw [hL_eq]; exact hφA_eig)
      (Or.inr ⟨hlamA_eq, hφA_0⟩) _ rfl).2.2.2
    intro x hx
    obtain ⟨hu, hv⟩ := hcb.val x hx.1
    have hsq2 : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
        _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpa : a₀ ^ n_cc ≤ (a₀ + 1) ^ n_cc := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hsP1 : 1 ≤ √P₀ := Real.one_le_sqrt.mpr hP1
    have hu' : ‖ouRep ha₀ (φA : H2 a₀).1 x‖ ≤ 2 * C_cc * (a₀ + 1) ^ n_cc * √P₀ := by
      calc ‖ouRep ha₀ (φA : H2 a₀).1 x‖ ≤ C_cc * a₀ ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) := hu
        _ ≤ C_cc * (a₀ + 1) ^ n_cc * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpa (by linarith)) hsq2 (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity)
        _ = 2 * C_cc * (a₀ + 1) ^ n_cc := by ring
        _ ≤ 2 * C_cc * (a₀ + 1) ^ n_cc * √P₀ := le_mul_of_one_le_right (by positivity) hsP1
    have hv' : ‖ouRep ha₀ (φA : H2 a₀).2 x‖ ≤ 2 * C_cc * (a₀ + 1) ^ n_cc * √P₀ := by
      calc ‖ouRep ha₀ (φA : H2 a₀).2 x‖ ≤ C_cc * a₀ ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) := hv
        _ ≤ C_cc * (a₀ + 1) ^ n_cc * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpa (by linarith)) hsq2 (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity)
        _ = 2 * C_cc * (a₀ + 1) ^ n_cc := by ring
        _ ≤ 2 * C_cc * (a₀ + 1) ^ n_cc * √P₀ := le_mul_of_one_le_right (by positivity) hsP1
    linarith only [hu', hv']
  -- Common `[0, 1]` bound for `M = W - ψS W • φS - ψA W • φA` when `‖W‖ ≤ C_W (a₀+1)^k_W` and `√formNormSq W.{1,2} ≤ C_sp (a₀+1)^k_sp`
  have hM_01_of : ∀ (W : (ouDomain ha₀).prod (ouDomain ha₀)),
      ‖(W : H2 a₀)‖ ≤ C_W * (a₀ + 1) ^ k_W →
      √(formNormSq ha₀ (W : H2 a₀).1) ≤ C_sp * (a₀ + 1) ^ k_sp →
      √(formNormSq ha₀ (W : H2 a₀).2) ≤ C_sp * (a₀ + 1) ^ k_sp →
      let M := W - ψS (W : H2 a₀) • φS - ψA (W : H2 a₀) • φA
      ∀ x ∈ Icc (0 : ℝ) 1,
        ‖ouRep ha₀ (M : H2 a₀).1 x‖ + ‖ouRep ha₀ (M : H2 a₀).2 x‖ ≤ C_0 * (a₀ + 1) ^ k_0 * √P₀ := by
    intro W hWn hWf1 hWf2 M x hx
    have hfdW1 : (W : H2 a₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp W.2).1⟩
    have hfdW2 : (W : H2 a₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp W.2).2⟩
    have hfdS1 : (φS : H2 a₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).1⟩
    have hfdS2 : (φS : H2 a₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).2⟩
    have hfdA1 : (φA : H2 a₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φA.2).1⟩
    have hfdA2 : (φA : H2 a₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φA.2).2⟩
    have hW1_01 : ‖ouRep ha₀ (W : H2 a₀).1 x‖ ≤ (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) * √P₀ := by
      have h1 := norm_ouRep_le_of_norm_form ha₀ hfdW1 hx.1 ((norm_fst_le _).trans hWn) (le_refl (formNormSq ha₀ (W : H2 a₀).1))
      have hbr : 2 * (C_W * (a₀ + 1) ^ k_W) * (a₀ + 1) + 2 * √(formNormSq ha₀ (W : H2 a₀).1) ≤
          2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp := by
        rw [pow_succ]; linarith only [hWf1]
      calc ‖ouRep ha₀ (W : H2 a₀).1 x‖
          ≤ Real.exp (a₀ * x ^ 2 / 4) * (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) :=
            h1.trans (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
        _ ≤ √P₀ * (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) :=
            mul_le_mul_of_nonneg_right (hexp_x x hx) (by positivity)
        _ = _ := by ring
    have hW2_01 : ‖ouRep ha₀ (W : H2 a₀).2 x‖ ≤ (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) * √P₀ := by
      have h1 := norm_ouRep_le_of_norm_form ha₀ hfdW2 hx.1 ((norm_snd_le _).trans hWn) (le_refl (formNormSq ha₀ (W : H2 a₀).2))
      have hbr : 2 * (C_W * (a₀ + 1) ^ k_W) * (a₀ + 1) + 2 * √(formNormSq ha₀ (W : H2 a₀).2) ≤
          2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp := by
        rw [pow_succ]; linarith only [hWf2]
      calc ‖ouRep ha₀ (W : H2 a₀).2 x‖
          ≤ Real.exp (a₀ * x ^ 2 / 4) * (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) :=
            h1.trans (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
        _ ≤ √P₀ * (2 * C_W * (a₀ + 1) ^ (k_W + 1) + 2 * C_sp * (a₀ + 1) ^ k_sp) :=
            mul_le_mul_of_nonneg_right (hexp_x x hx) (by positivity)
        _ = _ := by ring
    have hψSW : ‖ψS (W : H2 a₀)‖ ≤ C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W) := by
      calc ‖ψS (W : H2 a₀)‖ ≤ ‖ψS‖ * ‖(W : H2 a₀)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_W * (a₀ + 1) ^ k_W) :=
            mul_le_mul WG.hproj.hpsiS_n hWn (norm_nonneg _) (by positivity)
        _ = C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W) := by rw [pow_add]; ring
    have hψAW : ‖ψA (W : H2 a₀)‖ ≤ C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W) := by
      calc ‖ψA (W : H2 a₀)‖ ≤ ‖ψA‖ * ‖(W : H2 a₀)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_W * (a₀ + 1) ^ k_W) :=
            mul_le_mul WG.hproj.hpsiA_n hWn (norm_nonneg _) (by positivity)
        _ = C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W) := by rw [pow_add]; ring
    have htri1 : ‖ouRep ha₀ (M : H2 a₀).1 x‖ ≤ ‖ouRep ha₀ (W : H2 a₀).1 x‖ +
        ‖ψS (W : H2 a₀)‖ * ‖ouRep ha₀ (φS : H2 a₀).1 x‖ + ‖ψA (W : H2 a₀)‖ * ‖ouRep ha₀ (φA : H2 a₀).1 x‖ := by
      have hsmS := smul_mem_formDomain ha₀ (ψS (W : H2 a₀)) hfdS1
      have hsmA := smul_mem_formDomain ha₀ (ψA (W : H2 a₀)) hfdA1
      have hsub1 := sub_mem_formDomain ha₀ hfdW1 hsmS
      have hsub2 := sub_mem_formDomain ha₀ hsub1 hsmA
      have heq : ouRep ha₀ (M : H2 a₀).1 x = ouRep ha₀ (W : H2 a₀).1 x -
          ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).1 x - ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).1 x := by
        show ouRep ha₀ ((W : H2 a₀).1 - ψS (W : H2 a₀) • (φS : H2 a₀).1 - ψA (W : H2 a₀) • (φA : H2 a₀).1) x = _
        rw [ouRep_sub_of_mem ha₀ hsub1 hsmA hsub2 hx.1,
          ouRep_sub_of_mem ha₀ hfdW1 hsmS hsub1 hx.1,
          ouRep_smul_of_mem ha₀ _ hfdS1 hsmS hx.1,
          ouRep_smul_of_mem ha₀ _ hfdA1 hsmA hx.1]
      rw [heq]
      calc _ ≤ ‖ouRep ha₀ (W : H2 a₀).1 x - ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).1 x‖ +
              ‖ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).1 x‖ := norm_sub_le _ _
        _ ≤ ‖ouRep ha₀ (W : H2 a₀).1 x‖ + ‖ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).1 x‖ +
              ‖ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).1 x‖ := by
            linarith only [norm_sub_le (ouRep ha₀ (W : H2 a₀).1 x) (ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).1 x)]
        _ = _ := by rw [norm_mul, norm_mul]
    have htri2 : ‖ouRep ha₀ (M : H2 a₀).2 x‖ ≤ ‖ouRep ha₀ (W : H2 a₀).2 x‖ +
        ‖ψS (W : H2 a₀)‖ * ‖ouRep ha₀ (φS : H2 a₀).2 x‖ + ‖ψA (W : H2 a₀)‖ * ‖ouRep ha₀ (φA : H2 a₀).2 x‖ := by
      have hsmS := smul_mem_formDomain ha₀ (ψS (W : H2 a₀)) hfdS2
      have hsmA := smul_mem_formDomain ha₀ (ψA (W : H2 a₀)) hfdA2
      have hsub1 := sub_mem_formDomain ha₀ hfdW2 hsmS
      have hsub2 := sub_mem_formDomain ha₀ hsub1 hsmA
      have heq : ouRep ha₀ (M : H2 a₀).2 x = ouRep ha₀ (W : H2 a₀).2 x -
          ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).2 x - ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).2 x := by
        show ouRep ha₀ ((W : H2 a₀).2 - ψS (W : H2 a₀) • (φS : H2 a₀).2 - ψA (W : H2 a₀) • (φA : H2 a₀).2) x = _
        rw [ouRep_sub_of_mem ha₀ hsub1 hsmA hsub2 hx.1,
          ouRep_sub_of_mem ha₀ hfdW2 hsmS hsub1 hx.1,
          ouRep_smul_of_mem ha₀ _ hfdS2 hsmS hx.1,
          ouRep_smul_of_mem ha₀ _ hfdA2 hsmA hx.1]
      rw [heq]
      calc _ ≤ ‖ouRep ha₀ (W : H2 a₀).2 x - ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).2 x‖ +
              ‖ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).2 x‖ := norm_sub_le _ _
        _ ≤ ‖ouRep ha₀ (W : H2 a₀).2 x‖ + ‖ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).2 x‖ +
              ‖ψA (W : H2 a₀) * ouRep ha₀ (φA : H2 a₀).2 x‖ := by
            linarith only [norm_sub_le (ouRep ha₀ (W : H2 a₀).2 x) (ψS (W : H2 a₀) * ouRep ha₀ (φS : H2 a₀).2 x)]
        _ = _ := by rw [norm_mul, norm_mul]
    have hp1 : (a₀ + 1) ^ (k_W + 1) ≤ (a₀ + 1) ^ k_0 := pow_le_pow_right₀ ha1p (by rw [hk0_eq]; omega)
    have hp2 : (a₀ + 1) ^ k_sp ≤ (a₀ + 1) ^ k_0 := pow_le_pow_right₀ ha1p (by rw [hk0_eq]; omega)
    have hp3 : (a₀ + 1) ^ (k_proj + k_W + 17) ≤ (a₀ + 1) ^ k_0 := pow_le_pow_right₀ ha1p (by rw [hk0_eq]; omega)
    have hp4 : (a₀ + 1) ^ (k_proj + k_W + n_cc) ≤ (a₀ + 1) ^ k_0 := pow_le_pow_right₀ ha1p (by rw [hk0_eq]; omega)
    have hsumW : ‖ouRep ha₀ (W : H2 a₀).1 x‖ + ‖ouRep ha₀ (W : H2 a₀).2 x‖ ≤
        (4 * C_W + 4 * C_sp) * (a₀ + 1) ^ k_0 * √P₀ := by
      have h1 : 4 * C_W * (a₀ + 1) ^ (k_W + 1) + 4 * C_sp * (a₀ + 1) ^ k_sp ≤
          (4 * C_W + 4 * C_sp) * (a₀ + 1) ^ k_0 := by
        have q1 := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 4 * C_W)
        have q2 := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ 4 * C_sp)
        linarith only [q1, q2]
      calc ‖ouRep ha₀ (W : H2 a₀).1 x‖ + ‖ouRep ha₀ (W : H2 a₀).2 x‖
          ≤ (4 * C_W * (a₀ + 1) ^ (k_W + 1) + 4 * C_sp * (a₀ + 1) ^ k_sp) * √P₀ := by linarith only [hW1_01, hW2_01]
        _ ≤ (4 * C_W + 4 * C_sp) * (a₀ + 1) ^ k_0 * √P₀ := mul_le_mul_of_nonneg_right h1 hsP0.le
    have hsumS : ‖ψS (W : H2 a₀)‖ * (‖ouRep ha₀ (φS : H2 a₀).1 x‖ + ‖ouRep ha₀ (φS : H2 a₀).2 x‖) ≤
        C_proj * C_W * (4 + 4 * N_D) * (a₀ + 1) ^ k_0 * √P₀ := by
      calc _ ≤ (C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W)) * ((4 + 4 * N_D) * (a₀ + 1) ^ 17 * √P₀) :=
              mul_le_mul hψSW (hφS_01 x hx) (by positivity) (by positivity)
        _ = C_proj * C_W * (4 + 4 * N_D) * ((a₀ + 1) ^ (k_proj + k_W) * (a₀ + 1) ^ 17) * √P₀ := by ring
        _ = C_proj * C_W * (4 + 4 * N_D) * (a₀ + 1) ^ (k_proj + k_W + 17) * √P₀ := by rw [← pow_add]
        _ ≤ C_proj * C_W * (4 + 4 * N_D) * (a₀ + 1) ^ k_0 * √P₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by positivity)) hsP0.le
    have hsumA : ‖ψA (W : H2 a₀)‖ * (‖ouRep ha₀ (φA : H2 a₀).1 x‖ + ‖ouRep ha₀ (φA : H2 a₀).2 x‖) ≤
        C_proj * C_W * (4 * C_cc) * (a₀ + 1) ^ k_0 * √P₀ := by
      calc _ ≤ (C_proj * C_W * (a₀ + 1) ^ (k_proj + k_W)) * (4 * C_cc * (a₀ + 1) ^ n_cc * √P₀) :=
              mul_le_mul hψAW (hφA_01 x hx) (by positivity) (by positivity)
        _ = C_proj * C_W * (4 * C_cc) * ((a₀ + 1) ^ (k_proj + k_W) * (a₀ + 1) ^ n_cc) * √P₀ := by ring
        _ = C_proj * C_W * (4 * C_cc) * (a₀ + 1) ^ (k_proj + k_W + n_cc) * √P₀ := by rw [← pow_add]
        _ ≤ C_proj * C_W * (4 * C_cc) * (a₀ + 1) ^ k_0 * √P₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 (by positivity)) hsP0.le
    have hcomb : (4 * C_W + 4 * C_sp) + C_proj * C_W * (4 + 4 * N_D) + C_proj * C_W * (4 * C_cc) ≤ C_0 := by
      have hprod : 0 ≤ C_proj * C_W * (4 + 4 * N_D + 4 * C_cc) := by positivity
      rw [hC0_eq]; linarith only [hprod]
    have htot := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcomb (pow_nonneg (by linarith only [ha1] : 0 ≤ a₀ + 1) k_0)) hsP0.le
    linarith only [htri1, htri2, hsumW, hsumS, hsumA, htot]
  -- Extract norms and `formNormSq` for `WS` and `WA`
  have hWS_n : ‖(WS : H2 a₀)‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    have h1 : ‖(WS : H2 a₀)‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
      rw [WS_coe]
      exact le_trans (le_trans (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_right (norm_nonneg _))) WG.hwg_bd
    exact h1.trans (mul_le_mul (by rw [hCW_eq]; exact le_max_left _ _)
      (pow_le_pow_right₀ ha1p (by rw [hkW_eq]; exact le_max_left _ _)) (by positivity) hCW0)
  have hWA_n : ‖(WA : H2 a₀)‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    have h1 : ‖(WA : H2 a₀)‖ ≤ C_col * (a₀ + 1) ^ k_col := by rw [WA_coe]; exact WG.hcol_A_bd
    exact h1.trans (mul_le_mul (by rw [hCW_eq]; exact le_max_right _ _)
      (pow_le_pow_right₀ ha1p (by rw [hkW_eq]; exact le_max_right _ _)) (by positivity) hCW0)
  have hWS_f1 : √(formNormSq ha₀ (WS : H2 a₀).1) ≤ C_sp * (a₀ + 1) ^ k_sp := by
    linarith only [hSpS1, Real.sqrt_nonneg (formNormSq ha₀ (WS : H2 a₀).2),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WS : H2 a₀).1, (Submodule.mem_prod.mp WS.2).1⟩),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WS : H2 a₀).2, (Submodule.mem_prod.mp WS.2).2⟩),
      norm_nonneg ((Canon.prof canonK canonK' ν β₀).SE.op (WS : H2 a₀).1)]
  have hWS_f2 : √(formNormSq ha₀ (WS : H2 a₀).2) ≤ C_sp * (a₀ + 1) ^ k_sp := by
    linarith only [hSpS1, Real.sqrt_nonneg (formNormSq ha₀ (WS : H2 a₀).1),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WS : H2 a₀).1, (Submodule.mem_prod.mp WS.2).1⟩),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WS : H2 a₀).2, (Submodule.mem_prod.mp WS.2).2⟩),
      norm_nonneg ((Canon.prof canonK canonK' ν β₀).SE.op (WS : H2 a₀).1)]
  have hWA_f1 : √(formNormSq ha₀ (WA : H2 a₀).1) ≤ C_sp * (a₀ + 1) ^ k_sp := by
    linarith only [hSpA1, Real.sqrt_nonneg (formNormSq ha₀ (WA : H2 a₀).2),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WA : H2 a₀).1, (Submodule.mem_prod.mp WA.2).1⟩),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WA : H2 a₀).2, (Submodule.mem_prod.mp WA.2).2⟩),
      norm_nonneg ((Canon.prof canonK canonK' ν β₀).SE.op (WA : H2 a₀).1)]
  have hWA_f2 : √(formNormSq ha₀ (WA : H2 a₀).2) ≤ C_sp * (a₀ + 1) ^ k_sp := by
    linarith only [hSpA1, Real.sqrt_nonneg (formNormSq ha₀ (WA : H2 a₀).1),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WA : H2 a₀).1, (Submodule.mem_prod.mp WA.2).1⟩),
      norm_nonneg (ThermoBlowup.dilOp ha₀ ⟨(WA : H2 a₀).2, (Submodule.mem_prod.mp WA.2).2⟩),
      norm_nonneg ((Canon.prof canonK canonK' ν β₀).SE.op (WA : H2 a₀).1)]
  -- Extract `[0, 3]` sup bounds for `dilPair MS` and `dilPair MA`
  have hMS_comp : sSup ((fun x : ℝ => ‖((x : ℂ) * ouRepD ha₀ (MS : H2 a₀).1 x,
      (x : ℂ) * ouRepD ha₀ (MS : H2 a₀).2 x)‖) '' Icc (0 : ℝ) 3) ≤ C_pr * (a₀ + 1) ^ k_pr * Ps := by
    have hWnn := (preparedNorm_nonneg_and_comp (H := H) (J := 4) hPs0.le hxg1 (dilPair ha₀ WS)
      (fun x => (x : ℂ) * ouRepD ha₀ (WS : H2 a₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (WS : H2 a₀).2 x)).1
    have hMle := (preparedNorm_nonneg_and_comp (H := H) (J := 4) hPs0.le hxg1 (dilPair ha₀ MS)
      (fun x => (x : ℂ) * ouRepD ha₀ (MS : H2 a₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (MS : H2 a₀).2 x)).2
    linarith only [hWnn, hMle, hMS_prep]
  have hMA_comp : sSup ((fun x : ℝ => ‖((x : ℂ) * ouRepD ha₀ (MA : H2 a₀).1 x,
      (x : ℂ) * ouRepD ha₀ (MA : H2 a₀).2 x)‖) '' Icc (0 : ℝ) 3) ≤ C_pr * (a₀ + 1) ^ k_pr * Ps := by
    have hWnn := (preparedNorm_nonneg_and_comp (H := H) (J := 4) hPs0.le hxg1 (dilPair ha₀ WA)
      (fun x => (x : ℂ) * ouRepD ha₀ (WA : H2 a₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (WA : H2 a₀).2 x)).1
    have hMle := (preparedNorm_nonneg_and_comp (H := H) (J := 4) hPs0.le hxg1 (dilPair ha₀ MA)
      (fun x => (x : ℂ) * ouRepD ha₀ (MA : H2 a₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (MA : H2 a₀).2 x)).2
    linarith only [hWnn, hMle, hMA_prep]
  -- Apply `canon_M_pointwise_pack` to `MS` and `MA`
  obtain ⟨hMS_03, hMS_quad⟩ := canon_M_pointwise_pack ha₀ ha1 hP1 hPs100 hPs_le_2P hlogP_le
    (by linarith only [hH6]) hKg100 (by positivity) (by positivity) hxg1 hxg32 MS hMS_star
    (hM_01_of WS hWS_n hWS_f1 hWS_f2) hMS_comp (fun x hx => ⟨by
      have h := (hMS_hot x hx).1; linarith only [h, norm_nonneg ((x : ℂ) * ouRepD ha₀ (MS : H2 a₀).1 x)],
      (hMS_hot x hx).2.1⟩)
  obtain ⟨hMA_03, hMA_quad⟩ := canon_M_pointwise_pack ha₀ ha1 hP1 hPs100 hPs_le_2P hlogP_le
    (by linarith only [hH6]) hKg100 (by positivity) (by positivity) hxg1 hxg32 MA hMA_star
    (hM_01_of WA hWA_n hWA_f1 hWA_f2) hMA_comp (fun x hx => ⟨by
      have h := (hMA_hot x hx).1; linarith only [h, norm_nonneg ((x : ℂ) * ouRepD ha₀ (MA : H2 a₀).1 x)],
      (hMA_hot x hx).2.1⟩)
  -- Helper packaging all 5 conclusions for `κ • M` with `0 < |κ| ≤ 2`
  have hNeval : N.eval a₀ = C_fin * (a₀ + 1) ^ k_tot := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  have hBtot_le : C_0 * (a₀ + 1) ^ k_0 + (4 * K_g + 40) * (C_pr * (a₀ + 1) ^ k_pr) * (a₀ + 1) ≤
      C_tot * (a₀ + 1) ^ k_tot := by
    have hp0 : (a₀ + 1) ^ k_0 ≤ (a₀ + 1) ^ k_tot := pow_le_pow_right₀ ha1p (by rw [hktot_eq]; exact le_max_left _ _)
    have hp1 : (a₀ + 1) ^ (k_pr + 1) ≤ (a₀ + 1) ^ k_tot := pow_le_pow_right₀ ha1p (by rw [hktot_eq]; exact le_max_right _ _)
    rw [hCtot_eq, add_mul]
    have h1 := mul_le_mul_of_nonneg_left hp0 hC0_nn
    have h2 : (4 * K_g + 40) * (C_pr * (a₀ + 1) ^ k_pr) * (a₀ + 1) ≤ (4 * K_g + 40) * C_pr * (a₀ + 1) ^ k_tot := by
      rw [show (4 * K_g + 40) * (C_pr * (a₀ + 1) ^ k_pr) * (a₀ + 1) =
          (4 * K_g + 40) * C_pr * (a₀ + 1) ^ (k_pr + 1) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left hp1 (by positivity)
    linarith only [h1, h2]
  have hp_pr : (a₀ + 1) ^ k_pr ≤ (a₀ + 1) ^ k_tot :=
    pow_le_pow_right₀ ha1p (by rw [hktot_eq]; exact (Nat.le_succ k_pr).trans (le_max_right _ _))
  have hPsH_to_PH : Ps ^ (-H) ≤ (2 : ℝ) ^ H * P₀ ^ (-H) := by
    have h1 : P₀ / 2 ≤ Ps := by linarith only [hP_le_2Ps]
    calc Ps ^ (-H) ≤ (P₀ / 2) ^ (-H) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith only [hH6])
      _ = P₀ ^ (-H) / (2 : ℝ) ^ (-H) := Real.div_rpow hP0.le zero_le_two (-H)
      _ = (2 : ℝ) ^ H * P₀ ^ (-H) := by rw [Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hpack : ∀ (M : (ouDomain ha₀).prod (ouDomain ha₀)) (κ : ℝ) (u v : ℝ → ℝ),
      |κ| ≤ 2 →
      star (M : H2 a₀) = M →
      ‖(M : H2 a₀)‖ ≤ C_pr * (a₀ + 1) ^ k_pr →
      (∀ x ∈ Icc (0 : ℝ) 3,
        |(ouRep ha₀ (M : H2 a₀).1 x).re| + |(ouRep ha₀ (M : H2 a₀).2 x).re| ≤
          C_tot * (a₀ + 1) ^ k_tot * √P₀) →
      (∀ x ≥ 0,
        |(ouRep ha₀ (M : H2 a₀).1 x).re| + |(ouRep ha₀ (M : H2 a₀).2 x).re| ≤
          C_tot * (a₀ + 1) ^ k_tot * √P₀ * (1 + x) ^ 2) →
      (∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
        ‖ouRep ha₀ (M : H2 a₀).1 x‖ ≤ C_pr * (a₀ + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) →
      (∀ x : ℝ, u x = κ * (ouRep ha₀ (M : H2 a₀).1 |x|).re ∧
                v x = κ * (ouRep ha₀ (M : H2 a₀).2 |x|).re) →
      Continuous u ∧ Continuous v ∧
      prepFnNorm a₀ P₀ C.H C.Jsp C.Kin (fun x => u x / √P₀) (fun x => v x / √P₀) ≤ N.eval a₀ ∧
      (∀ x ≥ 0, |u x| + |v x| ≤ N.eval a₀ * √P₀ * (1 + x) ^ 2) ∧
      (∀ x ≥ cutPoint C.Kin P₀, (1 + x) ^ (-C.Jsp) * |u x| ≤ N.eval a₀ * P₀ ^ (-C.H)) := by
    intro M κ u v hκ hstM hMn hM03 hMqd hMht huv
    have hu_eq : u = fun x => κ * (ouRep ha₀ (M : H2 a₀).1 |x|).re := funext fun x => (huv x).1
    have hv_eq : v = fun x => κ * (ouRep ha₀ (M : H2 a₀).2 |x|).re := funext fun x => (huv x).2
    have hc1 : Continuous u := by
      rw [hu_eq]; exact continuous_const.mul (continuous_ouRep_re_abs ha₀
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp M.2).1⟩))
    have hc2 : Continuous v := by
      rw [hv_eq]; exact continuous_const.mul (continuous_ouRep_re_abs ha₀
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp M.2).2⟩))
    have hx2_bd : x2Norm a₀ (fun x => u x / √P₀) (fun x => v x / √P₀) ≤
        4 * C_pr * (a₀ + 1) ^ k_tot / √P₀ := by
      have hsc : x2Norm a₀ (fun x => u x / √P₀) (fun x => v x / √P₀) =
          |κ| * x2Norm a₀ (fun x => (ouRep ha₀ (M : H2 a₀).1 |x|).re / √P₀)
            (fun x => (ouRep ha₀ (M : H2 a₀).2 |x|).re / √P₀) := by
        unfold x2Norm
        have hrew : (∫ x in Ioi (0 : ℝ), ((u x / √P₀) ^ 2 + (v x / √P₀) ^ 2) * gw a₀ x) =
            κ ^ 2 * ∫ x in Ioi (0 : ℝ),
              (((ouRep ha₀ (M : H2 a₀).1 |x|).re / √P₀) ^ 2 +
               ((ouRep ha₀ (M : H2 a₀).2 |x|).re / √P₀) ^ 2) * gw a₀ x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          rw [(huv x).1, (huv x).2]; ring
        rw [hrew, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq_eq_abs]
      rw [hsc]
      have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 := x2Norm_ouRep_div_sqrtP ha₀ hP0 M hstM
      calc |κ| * x2Norm a₀ _ _
          ≤ 2 * (√2 * ‖(M : H2 a₀)‖ / √P₀) :=
            mul_le_mul hκ h1 (x2Norm_nonneg _ _ _) zero_le_two
        _ ≤ 2 * (2 * (C_pr * (a₀ + 1) ^ k_pr) / √P₀) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul hsq2 hMn (norm_nonneg _) zero_le_two) hsP0.le) zero_le_two
        _ = 4 * C_pr * (a₀ + 1) ^ k_pr / √P₀ := by ring
        _ ≤ 4 * C_pr * (a₀ + 1) ^ k_tot / √P₀ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_pr (by positivity)) hsP0.le
    have h03_div : ∀ x ∈ Icc (0 : ℝ) 3, |u x / √P₀| + |v x / √P₀| ≤ 2 * C_tot * (a₀ + 1) ^ k_tot := by
      intro x hx
      rw [abs_div, abs_div, abs_of_pos hsP0, (huv x).1, (huv x).2, abs_mul, abs_mul, abs_of_nonneg hx.1,
        ← add_div, ← mul_add]
      rw [div_le_iff₀ hsP0]
      calc |κ| * (|(ouRep ha₀ (M : H2 a₀).1 x).re| + |(ouRep ha₀ (M : H2 a₀).2 x).re|)
          ≤ 2 * (C_tot * (a₀ + 1) ^ k_tot * √P₀) := mul_le_mul hκ (hM03 x hx) (by positivity) zero_le_two
        _ = 2 * C_tot * (a₀ + 1) ^ k_tot * √P₀ := by ring
    have hhot_u : ∀ x ≥ cutPoint C.Kin P₀,
        (1 + x) ^ (-C.Jsp) * |u x| ≤ 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) := by
      intro x hx
      have hxxg : xof Ps innerC0 (K_g * Real.log Ps) ≤ x := hxg_le_Kin.trans hx
      have hx0 : 0 ≤ x := by linarith only [hxg1, hxxg]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have hJ54 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (5 / 4 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [C.hJsp])
      have hu_le : |u x| ≤ 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) * (1 + x) ^ (5 / 4 : ℝ) := by
        rw [(huv x).1, abs_mul, abs_of_nonneg hx0, hCH]
        calc |κ| * |(ouRep ha₀ (M : H2 a₀).1 x).re|
            ≤ 2 * ‖ouRep ha₀ (M : H2 a₀).1 x‖ :=
              mul_le_mul hκ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_two
          _ ≤ 2 * (C_pr * (a₀ + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hMht x hxxg) zero_le_two
          _ ≤ 2 * (C_pr * (a₀ + 1) ^ k_tot * ((2 : ℝ) ^ H * P₀ ^ (-H)) * (1 + x) ^ (5 / 4 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith only [hx0]) _)) zero_le_two
              exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pr hCpr0) hPsH_to_PH (Real.rpow_nonneg hPs0.le _) (by positivity)
          _ = 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by ring
      calc (1 + x) ^ (-C.Jsp) * |u x|
          ≤ (1 + x) ^ (-C.Jsp) * (2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) * (1 + x) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (5 / 4 : ℝ)) := by ring
        _ ≤ 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) * 1 :=
            mul_le_mul_of_nonneg_left hJ54 (by positivity)
        _ = _ := mul_one _
    have hhot_div : ∀ x ≥ 1 + (C.Kin * Real.log P₀ - innerC0) / P₀,
        (1 + x) ^ (-C.Jsp) * |u x / √P₀| ≤ 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H) := by
      intro x hx
      have h1 := hhot_u x hx
      have hsP1 : 1 ≤ √P₀ := Real.one_le_sqrt.mpr hP1
      rw [abs_div, abs_of_pos hsP0]
      exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hsP1)
        (Real.rpow_nonneg (by have : xof Ps innerC0 (K_g * Real.log Ps) ≤ x := hxg_le_Kin.trans hx; linarith only [hxg1, this]) _)).trans h1
    have hprep := prepNorm_le (H := C.H) hP0.le hx2_bd h03_div hhot_div
    have hcan : P₀ ^ C.H * P₀ ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have hcoeff : 4 * C_pr + 2 * C_tot + 2 * (2 : ℝ) ^ H * C_pr ≤ C_fin := by
      rw [hCfin_eq]; linarith only [hCpr0, hCtot0]
    refine ⟨hc1, hc2, ?_, ?_, ?_⟩
    · refine hprep.trans ?_
      rw [mul_div_cancel₀ _ hsP0.ne', hNeval]
      have ht3 : P₀ ^ C.H * (2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H)) =
          2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot := by
        rw [show P₀ ^ C.H * (2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot * P₀ ^ (-C.H)) =
            (P₀ ^ C.H * P₀ ^ (-C.H)) * (2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot) by ring, hcan, one_mul]
      rw [ht3]
      calc 4 * C_pr * (a₀ + 1) ^ k_tot + 2 * C_tot * (a₀ + 1) ^ k_tot + 2 * (2 : ℝ) ^ H * C_pr * (a₀ + 1) ^ k_tot
          = (4 * C_pr + 2 * C_tot + 2 * (2 : ℝ) ^ H * C_pr) * (a₀ + 1) ^ k_tot := by ring
        _ ≤ C_fin * (a₀ + 1) ^ k_tot := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    · intro x hx
      rw [(huv x).1, (huv x).2, abs_mul, abs_mul, abs_of_nonneg hx, ← mul_add, hNeval]
      have h2C : 2 * C_tot ≤ C_fin := by
        have h1 : 0 ≤ (2 : ℝ) ^ H := by positivity
        rw [hCfin_eq]; nlinarith only [hCpr0, hCtot0, h1]
      calc |κ| * (|(ouRep ha₀ (M : H2 a₀).1 x).re| + |(ouRep ha₀ (M : H2 a₀).2 x).re|)
          ≤ 2 * (C_tot * (a₀ + 1) ^ k_tot * √P₀ * (1 + x) ^ 2) :=
            mul_le_mul hκ (hMqd x hx) (by positivity) zero_le_two
        _ = (2 * C_tot) * (a₀ + 1) ^ k_tot * √P₀ * (1 + x) ^ 2 := by ring
        _ ≤ C_fin * (a₀ + 1) ^ k_tot * √P₀ * (1 + x) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2C (by positivity)) hsP0.le) (sq_nonneg _)
    · intro x hx
      have h2H : 2 * (2 : ℝ) ^ H * C_pr ≤ C_fin := by
        have h1 : 0 ≤ (2 : ℝ) ^ H := by positivity
        rw [hCfin_eq]; nlinarith only [hCpr0, hCtot0, h1]
      rw [hNeval]
      exact (hhot_u x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2H (by positivity)) (Real.rpow_nonneg hP0.le _))
  -- Dispatch `i ∈ centralModes` (`.weak` vs `.amp`)
  dsimp only
  intro i hi
  have hcases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
  rcases hcases with rfl | rfl
  · have hinv : |rS⁻¹| ≤ 2 := by
      rw [abs_inv, inv_le_comm₀ (by linarith only [hrS_lo] : 0 < |rS|) two_pos]; linarith only [hrS_lo]
    exact hpack MS rS⁻¹ (projPhiDotU Φ.PF β₀ hβ₀ .weak) (projPhiDotV Φ.PF β₀ hβ₀ .weak)
      hinv hMS_star hMS_n
      (fun x hx => (hMS_03 x hx).trans (mul_le_mul_of_nonneg_right hBtot_le hsP0.le))
      (fun x hx => (hMS_quad x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBtot_le hsP0.le) (sq_nonneg _)))
      (fun x hx => by have h := (hMS_hot x hx).1; linarith only [h, norm_nonneg ((x : ℂ) * ouRepD ha₀ (MS : H2 a₀).1 x)])
      hprojS
  · exact hpack MA 1 (projPhiDotU Φ.PF β₀ hβ₀ .amp) (projPhiDotV Φ.PF β₀ hβ₀ .amp)
      (by norm_num) hMA_star hMA_n
      (fun x hx => (hMA_03 x hx).trans (mul_le_mul_of_nonneg_right hBtot_le hsP0.le))
      (fun x hx => (hMA_quad x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBtot_le hsP0.le) (sq_nonneg _)))
      (fun x hx => by have h := (hMA_hot x hx).1; linarith only [h, norm_nonneg ((x : ℂ) * ouRepD ha₀ (MA : H2 a₀).1 x)])
      (fun x => by rw [one_mul, one_mul]; exact hprojA x)

end ThermoBlowup.Dyn.Final.S
