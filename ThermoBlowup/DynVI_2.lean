/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track EVI — Part 2: Central-mode identification, Lemma `filteredprepv6:columns` (#14),
and Proposition `filteredprepv6:compatibility` (#18)

This file delivers:
1. Shared literal hypothesis `Need.centralpinv4_theorem PF M` (uncounted Part IV Theorem
   `centralpinv4:theorem`, paper line 11175). No central eigenvalue ordering hypothesis is needed:
   `AmpF0.amp_F0_family` already proves `0 < lamA` with `lamA ~ ν⁻¹ μ < r_a`, which together with
   `CentralSp5`/`CentralSp6` and `FiveModeData.hspec_only`/`hcentral_in/out` unconditionally
   identifies `S.eig .amp = lamA > 0`, `S.eig .weak = lamS < 0`, `S.phi .amp = φA`,
   `S.psi .amp = ψA`, `S.phi .weak = ± φS`, and `S.psi .weak = ± ψW`.
2. Shared `fiveMode_identify_central` and `fiveMode_central_cold_bounds` lemmas (used here and
   reused in `DynVI_3.lean` for `#13`, `#15`, `#16`).
3. **#14 Lemma `filteredprepv6:columns`** (`filteredprepv6_columns_of`):
   `Need.centralpinv4_theorem PF C.M → filteredprepv6_columns_statement' PF C`.
4. **#18 Proposition `filteredprepv6:compatibility`**:
   - Repaired statement `filteredprepv6_compatibility_statement''` (adding `MemLp` of `Vu, Vv` in
     `L²(ouMeasure a)` so `R10.toLpOU` is genuinely linear and `pinFnAt` is integrable, plus
     `BddAbove` inside the `stripSupFn` clause so `sSup` is genuine).
   - Full proof `filteredprepv6_compatibility_of`:
     `Need.centralpinv4_theorem PF C.M → filteredprepv6_compatibility_statement'' PF ρ C χ`.
-/
import ThermoBlowup.DynVI_1
import ThermoBlowup.CentralSp7
import ThermoBlowup.Wave2_W1
import ThermoBlowup.PinPair
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.GramCompatibility
import ThermoBlowup.RieszRow

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Dyn.VI

/-! ### 1. Literal Part IV hypothesis (`Need.centralpinv4_theorem`) -/

namespace Need

/-- Uncounted Part IV Theorem `centralpinv4:theorem` (paper line 11175) on strip width `M > 0`:
for both central modes `i ∈ {s, amp}`, the pin coefficient `c_i = ℓ φ_i` and pinned column
`χ_i = φ_i - c_i F_a` obey `|c_i| ≤ N(a) / P` and `‖χ_i‖_{Y₀(M)} ≤ N(a) / P`. -/
def centralpinv4_theorem {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (M : ℝ) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let E := profEvalE ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        |S.pinCoeff i| ≤ N.eval a / P ∧
        y0FnNorm a P M E (S.chiU i) (S.chiV i) ≤ N.eval a / P

end Need

/-! ### 2. General Gaussian `L²` / `X̃` / `ouMeasure` / `toLpOU` / `pinFnAt` helpers -/

lemma gwHalf_eq_gw (a x : ℝ) : gwHalf a x = gw (a / 2) x := by
  unfold gwHalf gw
  congr 1
  ring

lemma gwHalf_le_gwHalf_one {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    gwHalf a x ≤ gwHalf 1 x := by
  unfold gwHalf
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  linarith

lemma gw_le_gwHalf {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : gw a x ≤ gwHalf a x := by
  unfold gw gwHalf
  apply Real.exp_le_exp.mpr
  have : 0 ≤ a * x ^ 2 := mul_nonneg ha (sq_nonneg x)
  linarith

lemma gwHalf_pos (a x : ℝ) : 0 < gwHalf a x := Real.exp_pos _

lemma continuous_gwHalf (a : ℝ) : Continuous (gwHalf a) := by
  unfold gwHalf; fun_prop

/-- From a pointwise polynomial envelope `|u x| + |v x| ≤ M * (1 + x)^r` on `[0, ∞)` (with `r ≥ 0`,
`a ≥ 1`) and a.e. strong measurability on `(0, ∞)`, bound `√(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2)`
and `x2Norm a u v` by `M * √(∫_{Ioi 0} (1 + x)^(2r) * gw (1/2) x)`. -/
lemma xTildeNorm_sq_add_le_of_envelope {a M r : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) (hr : 0 ≤ r)
    {u v : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hpt : ∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ r) :
    IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0) ∧
    IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0) ∧
    √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) ≤
      M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) ∧
    x2Norm a u v ≤
      M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) := by
  have hbase : IntegrableOn (fun x => (1 + x) ^ (2 * r) * gw (1 / 2) x) (Ioi 0) :=
    integrableOn_poly_gw' (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  have hdom_u : ∀ x ∈ Ioi (0 : ℝ),
      ‖u x ^ 2 * gwHalf a x‖ ≤ M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos a x).le)]
    have hu_le : |u x| ≤ M * (1 + x) ^ r := le_trans (by linarith [abs_nonneg (v x)]) (hpt x hx0)
    have hu2 : u x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * r) := by
      rw [← sq_abs (u x)]
      calc |u x| ^ 2 ≤ (M * (1 + x) ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_le 2
        _ = M ^ 2 * ((1 + x) ^ r) ^ 2 := mul_pow _ _ 2
        _ = M ^ 2 * (1 + x) ^ (2 * r) := by
          rw [← Real.rpow_natCast ((1 + x) ^ r) 2, ← Real.rpow_mul (by linarith)]; congr 2; push_cast; ring
    have hg : gwHalf a x ≤ gw (1 / 2) x := by
      simpa [gwHalf_eq_gw] using gwHalf_le_gwHalf_one ha x
    calc u x ^ 2 * gwHalf a x ≤ (M ^ 2 * (1 + x) ^ (2 * r)) * gw (1 / 2) x :=
          mul_le_mul hu2 hg (gwHalf_pos a x).le (by positivity)
      _ = M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by ring
  have hdom_v : ∀ x ∈ Ioi (0 : ℝ),
      ‖v x ^ 2 * gwHalf a x‖ ≤ M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos a x).le)]
    have hv_le : |v x| ≤ M * (1 + x) ^ r := le_trans (by linarith [abs_nonneg (u x)]) (hpt x hx0)
    have hv2 : v x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * r) := by
      rw [← sq_abs (v x)]
      calc |v x| ^ 2 ≤ (M * (1 + x) ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
        _ = M ^ 2 * ((1 + x) ^ r) ^ 2 := mul_pow _ _ 2
        _ = M ^ 2 * (1 + x) ^ (2 * r) := by
          rw [← Real.rpow_natCast ((1 + x) ^ r) 2, ← Real.rpow_mul (by linarith)]; congr 2; push_cast; ring
    have hg : gwHalf a x ≤ gw (1 / 2) x := by
      simpa [gwHalf_eq_gw] using gwHalf_le_gwHalf_one ha x
    calc v x ^ 2 * gwHalf a x ≤ (M ^ 2 * (1 + x) ^ (2 * r)) * gw (1 / 2) x :=
          mul_le_mul hv2 hg (gwHalf_pos a x).le (by positivity)
      _ = M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by ring
  have hIu : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0) :=
    (hbase.const_mul (M ^ 2)).mono'
      ((hu.pow 2).mul (continuous_gwHalf a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom_u))
  have hIv : IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0) :=
    (hbase.const_mul (M ^ 2)).mono'
      ((hv.pow 2).mul (continuous_gwHalf a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom_v))
  have hsum_dom : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gwHalf a x ≤ M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hsq : u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := by
      have : u x ^ 2 = |u x| ^ 2 := (sq_abs (u x)).symm
      have : v x ^ 2 = |v x| ^ 2 := (sq_abs (v x)).symm
      nlinarith [abs_nonneg (u x), abs_nonneg (v x)]
    have hsq2 : u x ^ 2 + v x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * r) := by
      calc u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := hsq
        _ ≤ (M * (1 + x) ^ r) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hpt x hx0) 2
        _ = M ^ 2 * ((1 + x) ^ r) ^ 2 := mul_pow _ _ 2
        _ = M ^ 2 * (1 + x) ^ (2 * r) := by
            rw [← Real.rpow_natCast ((1 + x) ^ r) 2, ← Real.rpow_mul (by linarith)]; congr 2; push_cast; ring
    have hg : gwHalf a x ≤ gw (1 / 2) x := by
      simpa [gwHalf_eq_gw] using gwHalf_le_gwHalf_one ha x
    calc (u x ^ 2 + v x ^ 2) * gwHalf a x
        ≤ (M ^ 2 * (1 + x) ^ (2 * r)) * gw (1 / 2) x :=
          mul_le_mul hsq2 hg (gwHalf_pos a x).le (by positivity)
      _ = M ^ 2 * ((1 + x) ^ (2 * r) * gw (1 / 2) x) := by ring
  have hIuv_half : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gwHalf a x) (Ioi 0) :=
    (hIu.add hIv).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hIuv_gw : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    hIuv_half.mono'
      (((hu.pow 2).add (hv.pow 2)).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_left (gw_le_gwHalf (by linarith) x) (by positivity)))
  have hJu : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos a x).le
  have hJv : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos a x).le
  have htilde_sq : xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2 ≤
      M ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x := by
    unfold xTildeNorm
    rw [Real.sq_sqrt hJu, Real.sq_sqrt hJv, ← integral_add hIu hIv, ← integral_const_mul]
    have hcongr : ∫ x in Ioi (0 : ℝ), (u x ^ 2 * gwHalf a x + v x ^ 2 * gwHalf a x) =
        ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gwHalf a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hcongr]
    exact setIntegral_mono_on hIuv_half (hbase.const_mul (M ^ 2)) measurableSet_Ioi hsum_dom
  have htilde : √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) ≤
      M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) := by
    calc √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2)
        ≤ √(M ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) :=
          Real.sqrt_le_sqrt htilde_sq
      _ = √(M ^ 2) * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) :=
          Real.sqrt_mul (sq_nonneg M) _
      _ = M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) := by
          rw [Real.sqrt_sq hM]
  have hx2 : x2Norm a u v ≤ M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) := by
    unfold x2Norm
    have hle : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤
        ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gwHalf a x :=
      setIntegral_mono_on hIuv_gw hIuv_half measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_left (gw_le_gwHalf (by linarith) x) (by positivity)
    have hle2 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gwHalf a x ≤
        M ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hIuv_half (hbase.const_mul (M ^ 2)) measurableSet_Ioi hsum_dom
    calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
        ≤ √(M ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) :=
          Real.sqrt_le_sqrt (hle.trans hle2)
      _ = M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * r) * gw (1 / 2) x) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  exact ⟨hIu, hIv, htilde, hx2⟩

/-- Real-valued function `u` with `MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)` has
`‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, u x ^ 2 * gw a x`. -/
lemma norm_toLpOU_ofReal_sq {a : ℝ} {u : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x := by
  have h1 : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 =
      ∫ x, ‖(R10.toLpOU a (fun x => (u x : ℂ)) : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) :=
    norm_sq_eq_integral _
  rw [h1]
  have hae : (fun x => ‖(R10.toLpOU a (fun x => (u x : ℂ)) : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
      fun x => u x ^ 2 :=
    (R10.toLpOU_coeFn_of_memLp hu).mono fun x hx => by
      simp only [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, integral_ouMeasure a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
  simp only [smul_eq_mul, hgw, mul_comm]

/-- For real functions `(u, v)` in `L²(ouMeasure a)`, the `H2Space a` product norm of
`(toLpOU u, toLpOU v)` is bounded by `x2Norm a u v`. -/
lemma norm_prod_toLpOU_le_x2Norm {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    ‖(R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ ≤ x2Norm a u v := by
  have hIu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, hgw]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hIv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, hgw]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hIuv : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    (hIu.add hIv).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_toLpOU_ofReal_sq hu]
    apply Real.sqrt_le_sqrt
    exact setIntegral_mono_on hIu hIuv measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (v x)]) (gw_pos a x).le
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_toLpOU_ofReal_sq hv]
    apply Real.sqrt_le_sqrt
    exact setIntegral_mono_on hIv hIuv measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (u x)]) (gw_pos a x).le

/-- Any `MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)` function is integrable against the compactly
supported pin weight `x ↦ wPin (innerC0 + P * (x - 1))` on `Ioi 0`. -/
lemma integrableOn_pin_of_memLp {a P : ℝ} {wPin v : ℝ → ℝ}
    (hP : 0 < P) (hw : Continuous wPin) (hws : ∀ η, 1 ≤ |η| → wPin η = 0)
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * v x) (Ioi 0) := by
  have hw_lp : MemLp (R10.pinWeight a wPin P) 2 (ouMeasure a) :=
    R10.memLp_pinWeight a hP hw hws
  have hmul : Integrable (fun x => R10.pinWeight a wPin P x * (v x : ℂ)) (ouMeasure a) :=
    hw_lp.integrable_mul hv
  have hmul_re : Integrable (fun x => (R10.pinWeight a wPin P x * (v x : ℂ)).re) (ouMeasure a) :=
    Complex.reCLM.integrable_comp hmul
  unfold ouMeasure at hmul_re
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hmul_re
  refine hmul_re.congr (ae_of_all _ fun x => ?_)
  simp only [R10.pinWeight, ENNReal.toReal_ofReal (ouW_pos a x).le]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hne : ouW a x ≠ 0 := (ouW_pos a x).ne'
  field_simp [hne]

/-- `R10.toLpOU` linearity on `MemLp` functions for `u + b * f`. -/
lemma toLpOU_add_smul {a : ℝ} {u f : ℝ → ℝ} (b : ℝ)
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((u x + b * f x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (u x : ℂ)) + (b : ℂ) • R10.toLpOU a (fun x => (f x : ℂ)) := by
  have hsum : MemLp (fun x => ((u x + b * f x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have h1 : MemLp (fun x => (u x : ℂ) + (b : ℂ) • (f x : ℂ)) 2 (ouMeasure a) :=
      hu.add (hf.const_smul (b : ℂ))
    refine h1.ae_eq (Eventually.of_forall fun x => ?_)
    simp [smul_eq_mul]
  apply Lp.ext
  filter_upwards [R10.toLpOU_coeFn_of_memLp hsum,
    Lp.coeFn_add (R10.toLpOU a (fun x => (u x : ℂ))) ((b : ℂ) • R10.toLpOU a (fun x => (f x : ℂ))),
    Lp.coeFn_smul (b : ℂ) (R10.toLpOU a (fun x => (f x : ℂ))),
    R10.toLpOU_coeFn_of_memLp hu, R10.toLpOU_coeFn_of_memLp hf] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  push_cast
  ring

/-- `pinRaw` is additive on functions integrable against the pin weight. -/
lemma pinRaw_add {wPin : ℝ → ℝ} {P : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * u x) (Ioi 0))
    (hv : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * v x) (Ioi 0)) :
    pinRaw wPin P (fun x => u x + v x) = pinRaw wPin P u + pinRaw wPin P v := by
  unfold pinRaw
  have hcongr : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * (u x + v x) =
      ∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) * u x +
        wPin (innerC0 + P * (x - 1)) * v x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [hcongr, integral_add hu hv, mul_add]

/-- `pinRaw` scales by constants. -/
lemma pinRaw_const_mul {wPin : ℝ → ℝ} {P c : ℝ} (v : ℝ → ℝ) :
    pinRaw wPin P (fun x => c * v x) = c * pinRaw wPin P v := by
  unfold pinRaw
  have hcongr : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * (c * v x) =
      ∫ x in Ioi (0 : ℝ), c * (wPin (innerC0 + P * (x - 1)) * v x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [hcongr, integral_const_mul]
  ring

/-- `pinRaw` subtracts on functions integrable against the pin weight. -/
lemma pinRaw_sub {wPin : ℝ → ℝ} {P : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * u x) (Ioi 0))
    (hv : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * v x) (Ioi 0)) :
    pinRaw wPin P (fun x => u x - v x) = pinRaw wPin P u - pinRaw wPin P v := by
  unfold pinRaw
  have hcongr : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * (u x - v x) =
      ∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) * u x -
        wPin (innerC0 + P * (x - 1)) * v x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [hcongr, integral_sub hu hv, mul_sub]

/-- `x > 0` holds almost everywhere for `ouMeasure a`. -/
lemma ae_ouMeasure_pos (a : ℝ) : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
  (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- `S.pinCoeff i` equals `pinFnAt wPin ν β (S.phiU i) (S.phiV i)`. -/
lemma pinCoeff_eq_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    S.pinCoeff i = pinFnAt wPin ν β (S.phiU i) (S.phiV i) := by
  unfold FiveModeData.pinCoeff R10.pinX R10.pinRawX pinFnAt
  have heq : R10.pinRawC wPin (refP ν β) (ouRep D.ha (S.phi i : H2Space a).2) =
      (pinRaw wPin (refP ν β) (S.phiV i) : ℂ) := by
    rw [← R10.pinRawC_ofReal]
    unfold R10.pinRawC
    apply congrArg (_ * ·)
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    apply congrArg (_ * ·)
    apply Complex.ext
    · simp only [FiveModeData.phiV, Complex.ofReal_re, abs_of_pos hx0]
    · simp only [Complex.ofReal_im, (S.hphi_real i x hx0.le).2]
  rw [heq, ← Complex.ofReal_div, Complex.ofReal_re]

/-- `S.phiU i`, `S.phiV i` are `MemLp 2 (ouMeasure a)`. -/
lemma memLp_phiUV {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) := by
  have h1 : ((S.phi i : H2Space a).1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (S.phiU i x : ℂ) := by
    have hmem := mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
    filter_upwards [(ouRep_spec D.ha hmem).2.1, ae_ouMeasure_pos a] with x hrep hx
    rw [hrep]
    apply Complex.ext
    · simp [FiveModeData.phiU, abs_of_pos hx]
    · simp [(S.hphi_real i x hx.le).1]
  have h2 : ((S.phi i : H2Space a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (S.phiV i x : ℂ) := by
    have hmem := mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    filter_upwards [(ouRep_spec D.ha hmem).2.1, ae_ouMeasure_pos a] with x hrep hx
    rw [hrep]
    apply Complex.ext
    · simp [FiveModeData.phiV, abs_of_pos hx]
    · simp [(S.hphi_real i x hx.le).2]
  exact ⟨(Lp.memLp _).ae_eq h1, (Lp.memLp _).ae_eq h2⟩

/-- `S.phi i` is `star`-invariant in `H2Space a` from `S.hphi_real i`. -/
lemma star_phi_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    star (S.phi i : H2Space a) = (S.phi i : H2Space a) := by
  have hmem1 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
  have hmem2 := mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [Lp_star_ae (S.phi i : H2Space a).1, (ouRep_spec D.ha hmem1).2.1,
      ae_ouMeasure_pos a] with x hst hrep hx
    simp only [Prod.fst_star]
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hx.le).1
  · filter_upwards [Lp_star_ae (S.phi i : H2Space a).2, (ouRep_spec D.ha hmem2).2.1,
      ae_ouMeasure_pos a] with x hst hrep hx
    simp only [Prod.snd_star]
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hx.le).2

/-- `refFaU ν β` and `refFaV ν β` agree a.e. on `ouMeasure a` with `hS.cnFaU.toH` and `hS.cnFaV.toH`,
hence are `MemLp 2 (ouMeasure a)` and `(hS.cnFaU.toH ha, hS.cnFaV.toH ha) = refColAt ν β a`. -/
lemma refColAt_eq_steady {ν β a : ℝ} (ha : 0 < a) (hS : SteadyProfile (refA ν β) (refMu ν β) ν
    (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
    (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
    (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
    (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (ha_eq : a = refA ν β) :
    MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) ∧
    refColAt ν β a = (hS.cnFaU.toH (ha_eq ▸ ha), hS.cnFaV.toH (ha_eq ▸ ha)) := by
  subst ha_eq
  have hmU0 : MemLp (fun x => ((-(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) : ℝ) : ℂ))
      2 (ouMeasure (refA ν β)) := memLp_complex (hS.cnFaU.memLp0 ha)
  have hmV0 : MemLp (fun x => ((-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 : ℝ) : ℂ))
      2 (ouMeasure (refA ν β)) := memLp_complex (hS.cnFaV.memLp0 ha)
  have haeU : (fun x => ((-(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) : ℝ) : ℂ))
      =ᵐ[ouMeasure (refA ν β)] fun x => (refFaU ν β x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos (refA ν β)] with x hx
    simp [refFaU, profF', hx.le]
  have haeV : (fun x => ((-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 : ℝ) : ℂ))
      =ᵐ[ouMeasure (refA ν β)] fun x => (refFaV ν β x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos (refA ν β)] with x hx
    simp [refFaV, profW', hx.le]
  have hmU : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (refA ν β)) := hmU0.ae_eq haeU
  have hmV : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (refA ν β)) := hmV0.ae_eq haeV
  refine ⟨hmU, hmV, ?_⟩
  unfold refColAt R10.refCol
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [R10.toLpOU_coeFn_of_memLp hmU, hmU0.coeFn_toLp, haeU] with x h1 h2 h3
    change (R10.toLpOU (refA ν β) (fun x => (refFaU ν β x : ℂ)) : ℝ → ℂ) x =
      (hmU0.toLp _ : ℝ → ℂ) x
    rw [h1, h2, h3]
  · filter_upwards [R10.toLpOU_coeFn_of_memLp hmV, hmV0.coeFn_toLp, haeV] with x h1 h2 h3
    change (R10.toLpOU (refA ν β) (fun x => (refFaV ν β x : ℂ)) : ℝ → ℂ) x =
      (hmV0.toLp _ : ℝ → ℂ) x
    rw [h1, h2, h3]

/-! ### 3. Unconditional `FiveModeData` central-mode identification -/

/-- Scale comparison: any `Ps > 0` satisfying `DirectHyp ... Ps` for the canonical profile at large
`β` obeys `|Ps / Pstar a - 1| ≤ 1 / 20`. -/
lemma directHyp_Ps_close_Pstar {ν Cq : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hCq : 0 < Cq) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (Ps : ℝ),
      DirectHyp (refA ν β) ν (refMu ν β) Ps innerC0 Cq
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) →
      |Ps / refP ν β - 1| ≤ 1 / 20 := by
  have hν0 : 0 < ν := by linarith
  have hQ_lim : Tendsto innerQ atTop (𝓝 (1 / 2)) := by
    unfold innerQ
    have h1 := (Real.continuous_exp.tendsto 0).comp tendsto_innerTheta_nhds_zero.neg
    simp only [Real.exp_zero] at h1
    simpa using h1.div_const 2
  obtain ⟨η₀, hη₀_ge⟩ := eventually_atTop.mp
    ((tendsto_order.1 hQ_lim).1 (99 / 200) (by norm_num))
  set η₁ : ℝ := max η₀ 1
  have hη₁_pos : 1 ≤ η₁ := le_max_right _ _
  have hQη₁ : 99 / 200 ≤ innerQ η₁ := (hη₀_ge η₁ (le_max_left _ _)).le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_loc, hloc⟩ :=
    CentralSp.centralspacev4_local_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (r := 1 / 4) (by norm_num) le_rfl (K_strip := 0) le_rfl
  obtain ⟨β_se, hse⟩ := scale_error_eventually (δ := 1 / 1000) (by norm_num)
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (1000 * Cq * (1 + η₁)) (1 / 3) 6 (by norm_num))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily ⟨hν1, hν2.le⟩).eventually_ge_atTop
      (max (max a₀ (3 * η₁)) 800))
  refine ⟨max (max β_loc β_se) β_a, fun β hβ Ps H => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ_loc, hβ_se⟩, hβ_a⟩ := hβ
  obtain ⟨_, _, _, Ps_t, _, _, _, _, _, _, _, _, _, _, _, hPst0, hrat_t, hξm, _⟩ := hloc β hβ_loc
  obtain ⟨ξm, hξm0, hξmax, hPst_eq⟩ := hξm
  have hrat_t' : |Ps_t / refP ν β - 1| ≤ 1 / 1000 := hrat_t.trans (hse β hβ_se)
  have ha_ge : max (max a₀ (3 * η₁)) 800 ≤ refA ν β := hβa β hβ_a
  have ha800 : 800 ≤ refA ν β := le_trans (le_max_right _ _) ha_ge
  have ha_a0 : a₀ ≤ refA ν β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha_ge)
  have ha_η : 3 * η₁ ≤ refA ν β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_ge)
  have hPsl : 160801 ≤ Ps := P_large H.ha H.hPa.1
  have hPs0 : 0 < Ps := by linarith
  have hP0 : 0 < refP ν β := Pstar_pos (by linarith)
  have hE_eq_t : profE canonK canonK' β ν (mZero canonK canonK' β ν) ξm = ν * Ps_t ^ 2 / 2 := by
    rw [hPst_eq]
    unfold asmP profE
    rw [max_eq_left hξm0, Real.sq_sqrt (by positivity)]
    field_simp [hν0.ne']
  have hE_le_t : ∀ x ≥ 0, profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ ν * Ps_t ^ 2 / 2 := by
    intro x hx
    rw [← hE_eq_t]
    unfold profE
    rw [max_eq_left hx, max_eq_left hξm0]
    exact Real.exp_le_exp.mpr (hξmax x hx)
  have hPst_le_Ps : Ps_t ≤ Ps := by
    have h1 := (H.hE ξm hξm0).2
    rw [hE_eq_t] at h1
    have hsq : Ps_t ^ 2 ≤ Ps ^ 2 := by nlinarith only [h1, hν0]
    exact (sq_le_sq₀ hPst0.le hPs0.le).mp hsq
  have hlogPs_ge : refA ν β / 3 ≤ Real.log Ps := by
    have := Real.log_le_log (Real.exp_pos _) H.hPa.1
    rwa [Real.log_exp] at this
  have hη₁_in : |η₁| ≤ 100 * Real.log Ps := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hx₀_nn : 0 ≤ 1 + (η₁ - innerC0) / Ps :=
    xi_nonneg_of_cut hPsl (by linarith [hη₁_in])
  have hH2 := H.hH2 η₁ hη₁_in
  have hCq_small : Cq * refA ν β ^ 6 / Ps * (1 + |η₁|) ≤ 1 / 1000 := by
    have h1 := ha₀ (refA ν β) ha_a0
    have h2 : refA ν β ^ 6 ≤ (refA ν β + 1) ^ 6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 6
    have h3 : 1000 * Cq * (1 + η₁) * refA ν β ^ 6 ≤ Ps := by
      have : 1 / 3 * refA ν β = refA ν β / 3 := by ring
      rw [this] at h1
      calc 1000 * Cq * (1 + η₁) * refA ν β ^ 6
          ≤ 1000 * Cq * (1 + η₁) * (refA ν β + 1) ^ 6 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ Real.exp (refA ν β / 3) := h1
        _ ≤ Ps := H.hPa.1
    rw [abs_of_pos (by linarith)]
    have : Cq * refA ν β ^ 6 / Ps * (1 + η₁) = (Cq * (1 + η₁) * refA ν β ^ 6) / Ps := by ring
    rw [this, div_le_iff₀ hPs0]
    linarith
  have hE_lo : 49 / 100 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν)
      (1 + (η₁ - innerC0) / Ps) / (ν * Ps ^ 2) := by
    have h1 := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hH2)).1
    linarith only [h1, hQη₁, hCq_small]
  have hE_hi : profE canonK canonK' β ν (mZero canonK canonK' β ν)
      (1 + (η₁ - innerC0) / Ps) / (ν * Ps ^ 2) ≤ (Ps_t / Ps) ^ 2 / 2 := by
    have h1 := hE_le_t _ hx₀_nn
    rw [div_le_iff₀ (by positivity)]
    have h2 : (Ps_t / Ps) ^ 2 / 2 * (ν * Ps ^ 2) = ν * Ps_t ^ 2 / 2 := by
      field_simp [hPs0.ne']
    linarith only [h1, h2]
  have hratio_sq : (98 / 100 : ℝ) ^ 2 ≤ (Ps_t / Ps) ^ 2 := by nlinarith only [hE_lo, hE_hi]
  have hratio_ge : 98 / 100 ≤ Ps_t / Ps :=
    (sq_le_sq₀ (by norm_num) (div_nonneg hPst0.le hPs0.le)).mp hratio_sq
  have hPs_le : Ps ≤ (100 / 98) * Ps_t := by
    rw [le_div_iff₀ hPs0] at hratio_ge; linarith only [hratio_ge]
  have hlo_t := (abs_le.mp hrat_t').1
  have hhi_t := (abs_le.mp hrat_t').2
  have hPs_P_lo : Ps_t / refP ν β ≤ Ps / refP ν β :=
    div_le_div_of_nonneg_right hPst_le_Ps hP0.le
  have hPs_P_hi : Ps / refP ν β ≤ (100 / 98) * (Ps_t / refP ν β) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hPs_le hP0.le
  rw [abs_le]
  constructor <;> linarith only [hlo_t, hhi_t, hPs_P_lo, hPs_P_hi]

/-- Two real unit vectors in `H2Space a` that are complex scalar multiples of each other differ
only by a sign `±1`. -/
lemma unit_real_sign_of_smul {a : ℝ} (ha : 0 < a) {u v : (ouDomain ha).prod (ouDomain ha)}
    {c : ℂ} (huv : (u : H2Space a) = c • (v : H2Space a))
    (hu_norm : ‖(u : H2Space a)‖ = 1) (hv_norm : ‖(v : H2Space a)‖ = 1)
    (hu_star : star (u : H2Space a) = (u : H2Space a))
    (hv_star : star (v : H2Space a) = (v : H2Space a)) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ (u : H2Space a) = (sgn : ℂ) • (v : H2Space a) := by
  have hc_norm : ‖c‖ = 1 := by
    have h1 := congrArg norm huv
    rw [hu_norm, norm_smul, hv_norm, mul_one] at h1
    exact h1.symm
  have hc_star : star c = c := by
    have h1 := congrArg star huv
    rw [hu_star, Prod_Lp_star_smul, hv_star] at h1
    have h2 : (star c - c) • (v : H2Space a) = 0 := by
      rw [sub_smul, Complex.star_def, h1.symm, ← huv, sub_self]
    have hv_ne : (v : H2Space a) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hv_ne
  have hc_im : c.im = 0 := Complex.conj_eq_iff_im.mp hc_star
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_im])
  have habs : |c.re| = 1 := by
    rw [hc_eq, Complex.norm_real, Real.norm_eq_abs] at hc_norm
    exact hc_norm
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
  · exact ⟨1, Or.inl rfl, by rw [huv, hc_eq, h1]⟩
  · exact ⟨-1, Or.inr rfl, by rw [huv, hc_eq, h1]⟩

/-- Helper: `c • φ` preserves `‖ouRep ...‖`, `‖ouRepD ...‖`, and `formNormSq` when `|sgn| = 1`. -/
lemma ouRep_sign_norm {a : ℝ} (ha : 0 < a) {u v : (ouDomain ha).prod (ouDomain ha)} {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (huv : (u : H2Space a) = (sgn : ℂ) • (v : H2Space a)) :
    (∀ x ≥ 0,
      ‖ouRep ha (u : H2Space a).1 x‖ = ‖ouRep ha (v : H2Space a).1 x‖ ∧
      ‖ouRep ha (u : H2Space a).2 x‖ = ‖ouRep ha (v : H2Space a).2 x‖) ∧
    (∀ x ≥ 0,
      ‖ouRepD ha (u : H2Space a).1 x‖ = ‖ouRepD ha (v : H2Space a).1 x‖ ∧
      ‖ouRepD ha (u : H2Space a).2 x‖ = ‖ouRepD ha (v : H2Space a).2 x‖) ∧
    formNormSq ha (u : H2Space a).1 = formNormSq ha (v : H2Space a).1 ∧
    formNormSq ha (u : H2Space a).2 = formNormSq ha (v : H2Space a).2 := by
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hsgn with rfl | rfl <;> norm_num
  have hu1 : (u : H2Space a).1 = (sgn : ℂ) • (v : H2Space a).1 := congrArg Prod.fst huv
  have hu2 : (u : H2Space a).2 = (sgn : ℂ) • (v : H2Space a).2 := congrArg Prod.snd huv
  have hm_v1 := mem_formDomain_of_ouDomain ha ⟨(v : H2Space a).1, (Submodule.mem_prod.mp v.2).1⟩
  have hm_v2 := mem_formDomain_of_ouDomain ha ⟨(v : H2Space a).2, (Submodule.mem_prod.mp v.2).2⟩
  have hrep1 : ∀ x ≥ 0, ouRep ha (u : H2Space a).1 x = (sgn : ℂ) * ouRep ha (v : H2Space a).1 x :=
    fun x hx => by
      have hm_s := smul_mem_formDomain ha (sgn : ℂ) hm_v1
      rw [hu1, ouRep_smul_of_mem ha (sgn : ℂ) hm_v1 hm_s hx]
  have hrep2 : ∀ x ≥ 0, ouRep ha (u : H2Space a).2 x = (sgn : ℂ) * ouRep ha (v : H2Space a).2 x :=
    fun x hx => by
      have hm_s := smul_mem_formDomain ha (sgn : ℂ) hm_v2
      rw [hu2, ouRep_smul_of_mem ha (sgn : ℂ) hm_v2 hm_s hx]
  have hD1 : ∀ x ≥ 0,
      ouRepD ha (u : H2Space a).1 x = (sgn : ℂ) * ouRepD ha (v : H2Space a).1 x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [(ouRep_domain ha ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩).2.1,
        (ouRep_domain ha ⟨(v : H2Space a).1, (Submodule.mem_prod.mp v.2).1⟩).2.1, mul_zero]
    · have hdu := (ouRep_domain ha ⟨(u : H2Space a).1, (Submodule.mem_prod.mp u.2).1⟩).2.2.1 x hxpos
      have hdv := ((ouRep_domain ha ⟨(v : H2Space a).1, (Submodule.mem_prod.mp v.2).1⟩).2.2.1 x hxpos).const_mul (sgn : ℂ)
      have hev : ouRep ha (u : H2Space a).1 =ᶠ[𝓝 x] fun t => (sgn : ℂ) * ouRep ha (v : H2Space a).1 t := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht using hrep1 t ht.le
      exact hdu.unique (hdv.congr_of_eventuallyEq hev)
  have hD2 : ∀ x ≥ 0,
      ouRepD ha (u : H2Space a).2 x = (sgn : ℂ) * ouRepD ha (v : H2Space a).2 x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [(ouRep_domain ha ⟨(u : H2Space a).2, (Submodule.mem_prod.mp u.2).2⟩).2.1,
        (ouRep_domain ha ⟨(v : H2Space a).2, (Submodule.mem_prod.mp v.2).2⟩).2.1, mul_zero]
    · have hdu := (ouRep_domain ha ⟨(u : H2Space a).2, (Submodule.mem_prod.mp u.2).2⟩).2.2.1 x hxpos
      have hdv := ((ouRep_domain ha ⟨(v : H2Space a).2, (Submodule.mem_prod.mp v.2).2⟩).2.2.1 x hxpos).const_mul (sgn : ℂ)
      have hev : ouRep ha (u : H2Space a).2 =ᶠ[𝓝 x] fun t => (sgn : ℂ) * ouRep ha (v : H2Space a).2 t := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht using hrep2 t ht.le
      exact hdu.unique (hdv.congr_of_eventuallyEq hev)
  have hfn : ∀ (w : Lp ℂ 2 (ouMeasure a)), formNormSq ha ((sgn : ℂ) • w) = formNormSq ha w := by
    intro w
    unfold formNormSq
    congr 1
    funext k
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hsgn_norm, one_mul]
  refine ⟨fun x hx => ⟨by rw [hrep1 x hx, norm_mul, hsgn_norm, one_mul],
      by rw [hrep2 x hx, norm_mul, hsgn_norm, one_mul]⟩,
    fun x hx => ⟨by rw [hD1 x hx, norm_mul, hsgn_norm, one_mul],
      by rw [hD2 x hx, norm_mul, hsgn_norm, one_mul]⟩,
    by rw [hu1, hfn], by rw [hu2, hfn]⟩

private lemma mem_unstableModes_of_ne {i : ModeIdx} (h1 : i ≠ .weak) (h2 : i ≠ .amp) :
    i ∈ unstableModes := by
  cases i <;> simp_all [unstableModes]

set_option maxHeartbeats 4000000 in
/-- **Unconditional central-mode identification for `ProfileFamily`** (NO `Need.*` hypotheses!):
identifies `S.eig .amp = lamA > 0`, `S.eig .weak = lamS < 0`, `S.phi .amp = φA`, `S.psi .amp = ψA`,
`S.phi .weak = ± φS`, `S.psi .weak = ± ψW`, transfers all `CentralSp6`/`PinPair` bounds directly
onto `S = PF.five β hβ`, and proves `|Ps / refP ν β - 1| ≤ 1 / 20`. -/
theorem fiveMode_identify_central {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    {K_strip Hexp q : ℝ} (hK_strip : 0 ≤ K_strip) (hHexp : 0 < Hexp) (hq : 0 ≤ q) :
    ∃ (K_h C_h N_mode N_D KA KN Kw Cq K_pin : ℝ),
      K_strip ≤ K_h ∧ 20 + 200 * (Hexp + 10) ≤ K_h ∧
      0 ≤ C_h ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ Kw ∧ 0 < Cq ∧ 0 ≤ K_pin ∧
      ∃ βstar : ℝ, βmin ≤ βstar ∧
        ∀ β (hβ : βmin ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let D := PF.coupled β hβ
          let S := PF.five β hβ
          ∃ (Ps : ℝ),
            800 ≤ a ∧ 0 < P ∧ 0 < Ps ∧ |Ps / P - 1| ≤ 1 / 20 ∧ 0 < μ ∧ μ ≤ 1 ∧ 4 * μ ≤ a ∧
            Continuous D.prof.E ∧ Continuous D.prof.F ∧
            DirectHyp a ν μ Ps innerC0 Cq D.prof.E D.prof.F
              (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) ∧
            -- Eigenvalues
            S.eig .weak < 0 ∧ |S.eig .weak| ≤ 1 ∧ |S.eig .weak| ≤ a / 16 ∧
            |S.eig .weak * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2 ∧
            0 < S.eig .amp ∧ |S.eig .amp| ≤ KA * (a + 1) ^ 21 * μ ∧
            |S.eig .amp| ≤ 1 ∧ |S.eig .amp| ≤ a / 16 ∧
            |S.eig .amp| ≤ 12 * pocketN0 * a ^ 2 / Ps ∧
            -- Dual rows & `F_a` pairings
            ‖S.psi .weak‖ ≤ Kw * (a + 1) ^ 18 ∧
            ‖S.psi .amp‖ ≤ KN * (a + 1) ^ 19 ∧
            (∀ i ∈ centralModes,
              (∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
                S.psi i (D.linOp U) = (S.eig i : ℂ) * S.psi i (U : H2Space a)) ∧
              ‖S.psi i (refColAt ν β a)‖ ≤ K_pin * (a + 1) ^ 20 * μ * P) ∧
            -- Eigenvector norms, `formNormSq`, `strip`, and `hot` bounds
            1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
            xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
            (∀ i ∈ centralModes,
              star (S.phi i : H2Space a) = (S.phi i : H2Space a) ∧
              ‖(S.phi i : H2Space a)‖ ≤ max KN 1 * (a + 1) ^ 2 ∧
              formNormSq D.ha (S.phi i : H2Space a).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
              formNormSq D.ha (S.phi i : H2Space a).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
              (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
                ‖ouRep D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η)‖ +
                ‖ouRep D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η)‖ +
                ‖ouRepD D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
                ‖ouRepD D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ N_mode * (a + 1) ^ 22) ∧
              (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
                ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
                ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤
                  C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
                ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                  C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
                ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤
                  C_h * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ)))) := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set K_req : ℝ := max K_strip (20 + 200 * (Hexp + 10))
  have hKreq0 : 0 ≤ K_req := le_trans hK_strip (le_max_left _ _)
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_req, _, hCh0, hNmode0, hND0, hKA0, hKN0, hCq0,
    β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (r := 1 / 4) (by norm_num) le_rfl hKreq0 hHexp hq
  obtain ⟨_, _, β_f0, hf0⟩ :=
    amp_F0_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨Kw, hKw0, β_wk, hwk⟩ :=
    weakRowData_exists canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨β_se_wk, hse_wk⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  obtain ⟨β_row, hrow⟩ := row_Fa_family canonColdFamily hν1 hν2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_loc, hloc⟩ :=
    CentralSp.centralspacev4_local_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (r := 1 / 4) (by norm_num) le_rfl (K_strip := 0) le_rfl
  obtain ⟨β_ps, hps_close⟩ := directHyp_Ps_close_Pstar hν1 hν2 hCq0
  obtain ⟨β_core, hcore⟩ := core_facts canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_asm, hasm⟩ := asm_facts canonColdFamily
  obtain ⟨a_mu, ha_mu⟩ := eventually_atTop.mp
    ((eventually_poly_le_exp (10 ^ 6) ((1 / ν - 1) / 3) 6
      (by
        have h1 : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
        linarith)).and
      (eventually_poly_le_exp (6 / (1 - ν)) (1 / 2) 4 (by norm_num)))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max a_mu 800))
  set K_pin : ℝ := 240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * max Kw KN
  have hKpin0 : 0 ≤ K_pin := by positivity
  set βstar : ℝ := max (max (max βmin β_hot) (max β_f0 (max β_wk β_se_wk)))
    (max (max β_row β_loc) (max (max β_ps β_core) (max (max β_Z β_asm) β_a)))
  refine ⟨K_h, C_h, N_mode, N_D, KA, KN, Kw, Cq, K_pin,
    le_trans (le_max_left _ _) hKh_req, le_trans (le_max_right _ _) hKh_req,
    hCh0, hNmode0, hND0, hKA0, hKN0, hKw0, hCq0, hKpin0, βstar,
    by simp only [βstar]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβm hβs => ?_⟩
  have hβ_hot : β_hot ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_f0 : β_f0 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_wk : β_wk ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
  have hβ_se_wk : β_se_wk ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
  have hβ_row : β_row ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_loc : β_loc ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_ps : β_ps ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
  have hβ_core : β_core ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
  have hβ_Z : β_Z ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβs
  have hβ_asm : β_asm ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβs
  have hβ_a : β_a ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  obtain ⟨ha_hot, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPrE, hPrμ, hPrF, hPrEc, hPrFc, ha800, hPs0,
    hDir, HR, hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, _,
    hlamA_μ, hlamA_lt, hra_Ps, hlamA_le1, hφA_eig, hφA0, _, hφA_hi, hφA_star, hψA1, hψAP, hψAn,
    hφS_modes, hφA_modes, hφS_f1, hφS_f2, hφA_f1, hφA_f2, hxh1, hxh2, hS_pt, hA_pt, _⟩ :=
    hhot β hβ_hot
  obtain ⟨_, Pr_l, _, _, _, _, _, _, _, hPrlE, hPrlμ, hPrlF, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hSa_loc, _⟩ := hloc β hβ_loc
  obtain ⟨_, Pr_f0, lamA', φA', ψA', _, _, hD_f0, _, hratio_f0, hlamA'_pos, _, _⟩ := hf0 β hβ_f0
  obtain ⟨_, Pr_wk, lamS', φS', ψW, _, _, Ps_wk, hD_wk, hψW_n, hlamS'_neg, hPswk_pos, hPswk_rat,
    hlamS'_bd⟩ := hwk β hβ_wk
  obtain ⟨hSteady, _, hrow_all⟩ := hrow β hβ_row
  obtain ⟨-, -, -, -, hP_lo_core, -, hμpos, hμle, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨hyZ, hyG⟩ := hZ β hβ_Z ν hνI
  have hAsm := hasm β hβ_asm ν hνI _ hyZ hyG
  have ha_a_ge : max a_mu 800 ≤ a := hβa β hβ_a
  have ha800' : 800 ≤ a := ha800
  have ha_pos : 0 < a := by linarith only [ha800']
  have hP0 : 0 < P := Pstar_pos ha_pos
  have hμ0 : 0 < μ := hμpos
  have hμa4 : 4 * μ ≤ a := hAsm.hμ.2
  have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
  have hμ1 : μ ≤ 1 := by
    have h4 : a / 2 ≤ a / (2 * ν) :=
      div_le_div_of_nonneg_left ha_pos.le (by positivity) (by linarith only [hν2])
    have h3 : (a / 2) ^ 3 / 6 ≤ Real.exp (a / 2) := by
      have h := Real.pow_div_factorial_le_exp (x := a / 2) (by linarith only [ha_pos]) 3
      norm_num [Nat.factorial] at h ⊢; linarith only [h]
    have hexp : (a / 2) ^ 3 / 6 ≤ Real.exp (a / (2 * ν)) := h3.trans (Real.exp_le_exp.mpr h4)
    have hsa : √a ≤ a := by rw [Real.sqrt_le_left ha_pos.le]; nlinarith only [ha800']
    have hE : Real.exp (-(a / (2 * ν))) ≤ 1 / ((a / 2) ^ 3 / 6) := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hexp
    have h5 : 12 * a * √a * Real.exp (-(a / (2 * ν))) ≤ 12 * a * a * (1 / ((a / 2) ^ 3 / 6)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsa (by positivity)) hE (Real.exp_pos _).le (by positivity)
    have h6 : 12 * a * a * (1 / ((a / 2) ^ 3 / 6)) = 576 / a := by
      field_simp [ha_pos.ne']; ring
    have h7 : 576 / a ≤ 1 := by rw [div_le_one ha_pos]; linarith only [ha800']
    exact (hμle.trans h5).trans (by rw [h6]; exact h7)
  have hDE_eq : D.prof.E = Pr.E := D.hE_eq.trans hPrE.symm
  have hDF_eq : D.prof.F = Pr.F := by funext x; rw [D.hF_eq, hPrF x]
  have hDμ_eq : D.prof.μ = Pr.μ := D.hμ_eq.trans hPrμ.symm
  have hDEc : Continuous D.prof.E := hDE_eq ▸ hPrEc
  have hDFc : Continuous D.prof.F := hDF_eq ▸ hPrFc
  have hDirD : DirectHyp a ν μ Ps innerC0 Cq D.prof.E D.prof.F
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
    have hDir' := hDir
    rw [← hDE_eq, ← hDF_eq, ← hDμ_eq, D.hμ_eq] at hDir'
    exact hDir'
  have hPs_close : |Ps / P - 1| ≤ 1 / 20 := by
    apply hps_close β hβ_ps Ps
    have hDir'' := hDir
    rw [hPrE, hPrμ] at hDir''
    have hF_fun : Pr.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext hPrF
    rw [hF_fun] at hDir''
    exact hDir''
  have hD_op_Pr : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp U = coupledOp D.ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu D.ha hν1 hν2.le hDE_eq (fun x => congrFun hDF_eq x) hDμ_eq U
  have hD_op_l : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp U = coupledOp D.ha hν1 hν2.le Pr_l.Vm Pr_l.Bm (Pr_l.Cm (ν := ν) (by linarith))
        (Pr_l.Rm (ν := ν) (by linarith)) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu D.ha hν1 hν2.le (D.hE_eq.trans hPrlE.symm)
      (fun x => by rw [D.hF_eq, hPrlF x]) (D.hμ_eq.trans hPrlμ.symm) U
  have hD_op_f0 : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp U = coupledOp D.ha hν1 hν2.le Pr_f0.Vm Pr_f0.Bm (Pr_f0.Cm (ν := ν) (by linarith))
        (Pr_f0.Rm (ν := ν) (by linarith)) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu D.ha hν1 hν2.le (D.hE_eq.trans hD_f0.hPE.symm)
      (fun x => by rw [D.hF_eq, hD_f0.hPF x]) (D.hμ_eq.trans hD_f0.hPμ.symm) U
  have hD_op_wk : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp U = coupledOp D.ha hν1 hν2.le Pr_wk.Vm Pr_wk.Bm (Pr_wk.Cm (ν := ν) (by linarith))
        (Pr_wk.Rm (ν := ν) (by linarith)) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu D.ha hν1 hν2.le (D.hE_eq.trans hD_wk.hPE.symm)
      (fun x => by rw [D.hF_eq, hD_wk.hPF x]) (D.hμ_eq.trans hD_wk.hPμ.symm) U
  have hlin_eq_Pr : D.linOp = coupledLin ha_hot hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith only [hν0]))
      (Pr.Rm (ν := ν) (by linarith only [hν0])) := LinearMap.ext hD_op_Pr
  have hHR_D : IsResolventOn D.linOp (nonEig D.linOp) R := by rwa [← hlin_eq_Pr] at HR
  set ra : ℝ := 2 * a * pocketN0 / kumG (a / 2)
  have hra_pos : 0 < ra := lt_of_le_of_lt (abs_nonneg lamA) hlamA_lt
  have hSa_D : Metric.sphere (0 : ℂ) ra ⊆ nonEig D.linOp := by
    intro z hz U hU
    apply (hSa_loc z hz).1 U
    change coupledOp D.ha hν1 hν2.le Pr_l.Vm Pr_l.Bm (Pr_l.Cm (ν := ν) (by linarith only [hν0]))
      (Pr_l.Rm (ν := ν) (by linarith only [hν0])) U = z • U.1
    rw [← hD_op_l U]; exact hU
  have hriesz_ra : ∀ g : H2Space a, rieszP D.res 0 ra g = ψA g • φA.1 := by
    intro g
    rw [rieszP_congr_res D.hres hHR_D hra_pos.le hSa_D]
    exact hψAP g
  have hlamA'_lt_ra : |lamA'| < ra := by
    have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have hlam3 : lamA' ≤ 3 * μ := by
      have h1 : lamA' / μ - ν⁻¹ ≤ 1 / 2 := (abs_le.mp hratio_f0).2
      have h2 : lamA' / μ ≤ 3 := by linarith only [h1, hL2]
      rwa [div_le_iff₀ hμ0] at h2
    have hasym := kumG_asymp (s := a / 2) (by linarith only [ha800'])
    have hφ_pos : 0 < √π * Real.exp (a / 2) / √(a / 2) := by
      have := Real.sqrt_pos.mpr Real.pi_pos; positivity
    have hkum_hi : kumG (a / 2) ≤ 2 * (√π * Real.exp (a / 2) / √(a / 2)) := by
      have hs2 : (200 : ℝ) ≤ a / 2 := by linarith only [ha800']
      have he6 : Real.exp 6 ≤ 405 := by
        have h1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc Real.exp 1 ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h1 6
          _ ≤ 405 := by norm_num
      have hs3 : (8000000 : ℝ) ≤ (a / 2) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hs2 3
        norm_num at h; linarith only [h]
      have herr : (7 * (672 * Real.exp 6 + 12) + 12) / (a / 2) ^ 3 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [he6, hs3]
      have hT : 1 + 1 / (2 * (a / 2)) + 3 / (4 * (a / 2) ^ 2) ≤ 5 / 4 := by
        have h1 : 1 / (2 * (a / 2)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs2]
        have h2 : 3 / (4 * (a / 2) ^ 2) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs2]
        linarith only [h1, h2]
      have h1 := (abs_le.mp hasym).2
      have h2 : kumG (a / 2) / (√π * Real.exp (a / 2) / √(a / 2)) ≤ 2 := by linarith only [h1, herr, hT]
      rwa [div_le_iff₀ hφ_pos] at h2
    have hkum_4 : kumG (a / 2) ≤ 4 * Real.exp (a / 2) := by
      have hpi : √π ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
      have hsa2 : 1 ≤ √(a / 2) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [ha800'])
      have hdiv : √π * Real.exp (a / 2) / √(a / 2) ≤ 2 * Real.exp (a / 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc √π * Real.exp (a / 2) ≤ 2 * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
          _ ≤ 2 * Real.exp (a / 2) * √(a / 2) := le_mul_of_one_le_right (by positivity) hsa2
      linarith only [hkum_hi, hdiv]
    have hea : Real.exp (a / 2) ≤ 120 * Ps := by
      have h1 := mul_le_mul_of_nonneg_right hDirD.hm1.1 (Real.exp_pos (a / 2)).le
      have e : Ps * Real.exp (-(a / 2)) * Real.exp (a / 2) = Ps := by rw [mul_assoc, ← Real.exp_add]; simp
      rw [e] at h1; linarith only [h1]
    have hkum_Ps : kumG (a / 2) ≤ 480 * Ps := by linarith only [hkum_4, hea]
    have hkum_pos : 0 < kumG (a / 2) := by
      by_contra h; push Not at h
      have hN4 : (0 : ℝ) < pocketN0 := lt_of_lt_of_le (by norm_num) four_le_pocketN0
      have h0 : ra ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith only [hra_pos, h0]
    have hra_lo : 1 / Ps ≤ ra := by
      unfold ra
      rw [div_le_div_iff₀ hPs0 hkum_pos]
      have hN4 : (4 : ℝ) ≤ pocketN0 := four_le_pocketN0
      have h8 : 480 ≤ 2 * a * pocketN0 := by nlinarith only [ha800', hN4]
      nlinarith only [hkum_Ps, h8, hPs0]
    have h3μ_lt : 3 * μ < 1 / Ps := by
      have h1 : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := hDirD.hμ.2
      have hL1 : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith only [hν2]
      have h2 := (ha_mu a (le_trans (le_max_left _ _) ha_a_ge)).1
      have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha_pos.le (by linarith only [ha_pos]) 6
      have hlogPs : a / 3 ≤ Real.log Ps := by
        have h := Real.log_le_log (Real.exp_pos _) hDirD.hPa.1; rwa [Real.log_exp] at h
      have hexp_le : Real.exp ((1 / ν - 1) / 3 * a) ≤ Ps ^ (1 / ν - 1) := by
        rw [Real.rpow_def_of_pos hPs0]
        apply Real.exp_le_exp.mpr
        have : (1 / ν - 1) / 3 * a = (a / 3) * (1 / ν - 1) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hlogPs (by linarith only [hL1])
      have hlt : 3 * 10 ^ 5 * a ^ 6 < Ps ^ (1 / ν - 1) := by
        have h6p : 0 < (a + 1) ^ 6 := by positivity
        have hlt1 : 3 * 10 ^ 5 * a ^ 6 < 10 ^ 6 * (a + 1) ^ 6 := by nlinarith only [ha6, h6p]
        exact lt_of_lt_of_le hlt1 (h2.trans hexp_le)
      have hmul : 3 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) < 1 / Ps := by
        have heq : Ps ^ (-(1 / ν)) = (1 / Ps) / Ps ^ (1 / ν - 1) := by
          rw [show (1 / Ps) / Ps ^ (1 / ν - 1) = Ps ^ (-1 : ℝ) * Ps ^ (-(1 / ν - 1)) by
            rw [Real.rpow_neg_one, Real.rpow_neg hPs0.le, one_div, div_eq_mul_inv],
            ← Real.rpow_add hPs0]
          congr 1; ring
        rw [heq]
        calc 3 * (10 ^ 5 * a ^ 6 * ((1 / Ps) / Ps ^ (1 / ν - 1)))
            = (3 * 10 ^ 5 * a ^ 6 / Ps ^ (1 / ν - 1)) * (1 / Ps) := by ring
          _ < 1 * (1 / Ps) := mul_lt_mul_of_pos_right ((div_lt_one (Real.rpow_pos_of_pos hPs0 _)).mpr hlt) (by positivity)
          _ = 1 / Ps := one_mul _
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by norm_num)) hmul
    rw [abs_of_pos hlamA'_pos]
    exact lt_of_le_of_lt hlam3 (lt_of_lt_of_le h3μ_lt hra_lo)
  have hφA'_eig_D : D.linOp φA' = (lamA' : ℂ) • φA'.1 :=
    (hD_op_f0 φA').trans hD_f0.hφe
  have hφA_eig_D : D.linOp φA = (lamA : ℂ) • φA.1 :=
    (hD_op_Pr φA).trans hφA_eig
  have hφS_eig_D : D.linOp φS = (lamS : ℂ) • φS.1 :=
    (hD_op_Pr φS).trans hφS_eig
  have hφS'_eig_D : D.linOp φS' = (lamS' : ℂ) • φS'.1 :=
    (hD_op_wk φS').trans hD_wk.hφe
  set ψA_H : H2Space a →L[ℂ] ℂ := ψA
  set ψA'_H : H2Space a →L[ℂ] ℂ := ψA'
  set ψW_H : H2Space a →L[ℂ] ℂ := ψW
  have hφA'_in : rieszP D.res 0 ra φA'.1 = φA'.1 :=
    rieszP_eigen_in D.hres hra_pos.le hSa_D (D.hres_diff.continuousOn.mono hSa_D) φA' hφA'_eig_D
      (by simpa [Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs] using hlamA'_lt_ra)
  have hφA0_D : ouRep D.ha (φA.1 : H2Space a).1 0 = 1 := hφA0
  have hφA'0_D : ouRep D.ha (φA'.1 : H2Space a).1 0 = 1 := hD_f0.hφ0
  have hmA : (φA.1 : H2Space a).1 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨φA.1.1, (Submodule.mem_prod.mp φA.2).1⟩
  have hφA'_eq : (φA'.1 : H2Space a) = φA.1 := by
    have hsc : (φA'.1 : H2Space a) = ψA_H φA'.1 • φA.1 :=
      hφA'_in.symm.trans (hriesz_ra _)
    have h1 := congrArg (fun U : H2Space a => ouRep D.ha U.1 0) hsc
    have hsm : ouRep D.ha (ψA_H φA'.1 • φA.1).1 0 = ψA_H φA'.1 * ouRep D.ha (φA.1 : H2Space a).1 0 :=
      ouRep_smul_of_mem D.ha (ψA_H φA'.1) hmA (smul_mem_formDomain D.ha _ hmA) le_rfl
    have hψ_one : ψA_H φA'.1 = 1 := by
      have h2 : (1 : ℂ) = ψA_H φA'.1 * 1 := hφA'0_D.symm.trans (h1.trans (hsm.trans (by rw [hφA0_D])))
      simpa using h2.symm
    rw [hsc, hψ_one, one_smul]
  have hφA_ne : (φA.1 : H2Space a) ≠ 0 := by
    intro h0
    have h01 : (φA.1 : H2Space a).1 = (0 : ℂ) • (φA.1 : H2Space a).1 := by
      rw [h0, zero_smul]; rfl
    have h1 := congrArg (fun u => ouRep D.ha u 0) h01
    have hsm : ouRep D.ha ((0 : ℂ) • (φA.1 : H2Space a).1) 0 =
        (0 : ℂ) * ouRep D.ha (φA.1 : H2Space a).1 0 :=
      ouRep_smul_of_mem D.ha (0 : ℂ) hmA (smul_mem_formDomain D.ha _ hmA) le_rfl
    have h2 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = ouRep D.ha (φA.1 : H2Space a).1 0 := hφA0_D.symm
        _ = ouRep D.ha ((0 : ℂ) • (φA.1 : H2Space a).1) 0 := h1
        _ = (0 : ℂ) * ouRep D.ha (φA.1 : H2Space a).1 0 := hsm
        _ = 0 := zero_mul _
    exact one_ne_zero h2
  have hlamA'_eq_lamA : lamA' = lamA := by
    have h1 : (lamA' : ℂ) • (φA.1 : H2Space a) = (lamA : ℂ) • φA.1 := by
      have hsub : (⟨φA'.1, φA'.2⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨φA.1, φA.2⟩ :=
        Subtype.ext hφA'_eq
      rw [← hφA_eig_D]
      have hL : D.linOp ⟨φA'.1, φA'.2⟩ = D.linOp ⟨φA.1, φA.2⟩ := congrArg D.linOp hsub
      exact (hφA'_eig_D.symm.trans hL).symm.trans (by rw [hφA'_eq]) |>.symm
    have h2 : ((lamA' : ℂ) - (lamA : ℂ)) • (φA.1 : H2Space a) = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact Complex.ofReal_injective (sub_eq_zero.mp h3)
    · exact absurd h3 hφA_ne
  have hlamA_pos : 0 < lamA := hlamA'_eq_lamA ▸ hlamA'_pos
  have hψA_eigenrow : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      ψA_H (D.linOp U) = (lamA : ℂ) * ψA_H U.1 := by
    have hψA'_eq : ψA'_H = ψA_H := by
      refine ContinuousLinearMap.ext fun g => ?_
      have hfix := (functional_rieszP D.hres hra_pos.le hSa_D (D.hres_diff.continuousOn.mono hSa_D)
        ψA'_H (fun U => (congrArg ψA'_H (hD_op_f0 U)).trans (hD_f0.hψe U)) g).1
        (by simpa [Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs] using hlamA'_lt_ra)
      have hrg : rieszP D.res 0 ra g = ψA_H g • (φA.1 : H2Space a) := hriesz_ra g
      have hms : ψA'_H (ψA_H g • (φA.1 : H2Space a)) = ψA_H g * ψA'_H (φA.1 : H2Space a) :=
        ψA'_H.map_smul (ψA_H g) (φA.1 : H2Space a)
      have hψ1 : ψA'_H (φA'.1 : H2Space a) = 1 := hD_f0.hψ1
      have hfix2 : ψA_H g * ψA'_H (φA.1 : H2Space a) = ψA'_H g :=
        hms.symm.trans ((congrArg ψA'_H hrg).symm.trans hfix)
      rw [← hφA'_eq, hψ1, mul_one] at hfix2
      exact hfix2.symm
    intro U
    rw [← hψA'_eq, ← hlamA'_eq_lamA, hD_op_f0]
    exact hD_f0.hψe U
  have hS_eig_amp : S.eig .amp = lamA := by
    have hre : -(a / 32) ≤ (lamA : ℂ).re := by simp; linarith only [hlamA_pos, ha_pos]
    obtain ⟨i, hi⟩ := S.hspec_only φA (lamA : ℂ) hφA_ne hφA_eig_D hre
    have hi' : lamA = S.eig i := Complex.ofReal_injective hi
    by_cases hiw : i = .weak
    · subst hiw; linarith only [S.heig_weak_neg, hi', hlamA_pos]
    by_cases hia : i = .amp
    · subst hia; exact hi'.symm
    have hi_un : i ∈ unstableModes := mem_unstableModes_of_ne hiw hia
    exfalso
    have h_in := S.hcentral_in .amp (by simp [centralModes])
    have h_out : S.centralRad < |S.eig i| := S.hcentral_out i hi_un
    have hlt_ra : |S.eig .amp| < ra := by
      have habs : |lamA| = lamA := abs_of_pos hlamA_pos
      rw [← hi', habs] at h_out
      have : |S.eig .amp| < lamA := lt_trans h_in h_out
      exact lt_trans this (by rwa [← habs])
    have hPamp : rieszP D.res 0 ra (S.phi .amp : H2Space a) = (S.phi .amp : H2Space a) :=
      rieszP_eigen_in D.hres hra_pos.le hSa_D (D.hres_diff.continuousOn.mono hSa_D)
        (S.phi .amp) (S.hphi_eig .amp)
        (by simpa [Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs] using hlt_ra)
    have hsc : (S.phi .amp : H2Space a) = ψA_H (S.phi .amp : H2Space a) • φA.1 :=
      hPamp.symm.trans (hriesz_ra _)
    have hne_amp : (S.phi .amp : H2Space a) ≠ 0 := by
      intro h0
      have hb := S.hbiorth .amp .amp
      rw [h0, map_zero] at hb; simp at hb
    let φA_D : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨φA.1, φA.2⟩
    have hsc_D : (S.phi .amp : H2Space a) = ψA_H (S.phi .amp : H2Space a) • φA_D.1 := hsc
    have hsub_amp : S.phi .amp = ψA_H (S.phi .amp : H2Space a) • φA_D := Subtype.ext hsc_D
    have hL1 := S.hphi_eig .amp
    have hφA_D_eig : D.linOp φA_D = (lamA : ℂ) • φA_D.1 := hφA_eig_D
    rw [hsub_amp, map_smul, hφA_D_eig] at hL1
    have hL1' : (S.eig .amp : ℂ) • (ψA_H (S.phi .amp : H2Space a) • φA_D.1) =
        (lamA : ℂ) • (ψA_H (S.phi .amp : H2Space a) • φA_D.1) :=
      hL1.symm.trans (smul_comm _ _ _)
    have hL2 : ((S.eig .amp : ℂ) - (lamA : ℂ)) • (ψA_H (S.phi .amp : H2Space a) • φA_D.1) = 0 := by
      rw [sub_smul, hL1', sub_self]
    rcases smul_eq_zero.mp hL2 with h3 | h3
    · have heq : S.eig .amp = lamA := Complex.ofReal_injective (sub_eq_zero.mp h3)
      rw [heq, abs_of_pos hlamA_pos] at h_in
      rw [← hi', abs_of_pos hlamA_pos] at h_out
      linarith only [h_in, h_out]
    · exact hne_amp (hsc_D.trans h3)
  have hS_eig_weak : S.eig .weak = lamS := by
    have hφS_ne : (φS.1 : H2Space a) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
    have hre : -(a / 32) ≤ (lamS : ℂ).re := by
      simp; have h1 := (abs_le.mp hlamS_le1).1; linarith only [h1, ha800']
    obtain ⟨i, hi⟩ := S.hspec_only φS (lamS : ℂ) hφS_ne hφS_eig_D hre
    have hi' : lamS = S.eig i := Complex.ofReal_injective hi
    by_cases hiw : i = .weak
    · subst hiw; exact hi'.symm
    by_cases hia : i = .amp
    · subst hia; linarith only [hS_eig_amp, hlamA_pos, hlamS_neg, hi']
    have hi_un : i ∈ unstableModes := mem_unstableModes_of_ne hiw hia
    have hpos := S.heig_pos i hi_un
    linarith only [hpos, hlamS_neg, hi']
  have hlamS'_le1 : |lamS'| ≤ 1 := by
    have hse1 : |Ps_wk / P - 1| ≤ 1 / 2 := hPswk_rat.trans (hse_wk β hβ_se_wk)
    have hPswk_ge : P / 2 ≤ Ps_wk := by
      have h1 : 1 / 2 ≤ Ps_wk / P := by linarith only [(abs_le.mp hse1).1]
      rw [le_div_iff₀ hP0] at h1; linarith only [h1]
    have hP_ge_exp : Real.exp (a / 2) ≤ P := by
      have hsqa : (1 : ℝ) ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [ha800'])
      calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
        _ ≤ √a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hsqa (Real.exp_pos _).le
        _ ≤ P := hP_lo_core
    have h2_wk := (ha_mu a (le_trans (le_max_left _ _) ha_a_ge)).2
    have h1mν : 0 < 1 - ν := by linarith only [hν2]
    have ha4_le : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha_pos.le (by linarith only [ha_pos]) 4
    have hbd1 : 3 * a ^ 4 ≤ (1 - ν) * Ps_wk := by
      have hstep : 6 / (1 - ν) * a ^ 4 ≤ Real.exp (a / 2) := by
        calc 6 / (1 - ν) * a ^ 4 ≤ 6 / (1 - ν) * (a + 1) ^ 4 :=
              mul_le_mul_of_nonneg_left ha4_le (by positivity)
          _ ≤ Real.exp (1 / 2 * a) := h2_wk
          _ = Real.exp (a / 2) := by congr 1; ring
      have hstep2 : 6 / (1 - ν) * a ^ 4 ≤ P := hstep.trans hP_ge_exp
      have hstep3 : 3 * a ^ 4 ≤ (1 - ν) * (P / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hstep2 h1mν.le
        have he : (1 - ν) * (6 / (1 - ν) * a ^ 4) = 6 * a ^ 4 := by field_simp [h1mν.ne']
        rw [he] at hmul; linarith only [hmul]
      exact hstep3.trans (mul_le_mul_of_nonneg_left hPswk_ge h1mν.le)
    have hbd_lam : |lamS'| ≤ 3 * a ^ 4 / ((1 - ν) * Ps_wk) := hlamS'_bd
    exact hbd_lam.trans ((div_le_one (by positivity)).mpr hbd1)
  have hlamS'_eq_lamS : lamS' = lamS := by
    have hφS'_ne : (φS'.1 : H2Space a) ≠ 0 := by
      intro h0; have hfn := hD_wk.hφn; rw [h0, norm_zero] at hfn; exact zero_ne_one hfn
    have hre : -(a / 32) ≤ (lamS' : ℂ).re := by
      simp; have h1 := (abs_le.mp hlamS'_le1).1; linarith only [h1, ha800']
    obtain ⟨i, hi⟩ := S.hspec_only φS' (lamS' : ℂ) hφS'_ne hφS'_eig_D hre
    have hi' : lamS' = S.eig i := Complex.ofReal_injective hi
    by_cases hiw : i = .weak
    · subst hiw; rw [hi', hS_eig_weak]
    by_cases hia : i = .amp
    · subst hia; linarith only [hS_eig_amp, hlamA_pos, hlamS'_neg, hi']
    have hi_un : i ∈ unstableModes := mem_unstableModes_of_ne hiw hia
    have hpos := S.heig_pos i hi_un
    linarith only [hpos, hlamS'_neg, hi']
  have hlamA_lt_ra : |lamA| < ra := hlamA_lt
  have hS_phi_amp : (S.phi .amp : H2Space a) = φA.1 := by
    have hPamp : rieszP D.res 0 ra (S.phi .amp : H2Space a) = (S.phi .amp : H2Space a) :=
      rieszP_eigen_in D.hres hra_pos.le hSa_D (D.hres_diff.continuousOn.mono hSa_D)
        (S.phi .amp) (S.hphi_eig .amp)
        (by simpa [Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs, hS_eig_amp] using hlamA_lt_ra)
    have hsc : (S.phi .amp : H2Space a) = ψA_H (S.phi .amp : H2Space a) • φA.1 :=
      hPamp.symm.trans (hriesz_ra _)
    have h1 := congrArg (fun U : H2Space a => ouRep D.ha U.1 0) hsc
    have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 := by
      apply Complex.ext
      · simpa using S.hnorm_amp
      · simpa using (S.hphi_real .amp 0 le_rfl).1
    have hsm : ouRep D.ha (ψA_H (S.phi .amp : H2Space a) • φA.1).1 0 =
        ψA_H (S.phi .amp : H2Space a) * ouRep D.ha (φA.1 : H2Space a).1 0 :=
      ouRep_smul_of_mem D.ha (ψA_H (S.phi .amp : H2Space a)) hmA (smul_mem_formDomain D.ha _ hmA) le_rfl
    have hψ_one : ψA_H (S.phi .amp : H2Space a) = 1 := by
      have h2 : (1 : ℂ) = ψA_H (S.phi .amp : H2Space a) * 1 :=
        hS0.symm.trans (h1.trans (hsm.trans (by rw [hφA0_D])))
      simpa using h2.symm
    rw [hsc, hψ_one, one_smul]
  have hS_psi_amp : S.psi .amp = ψA_H := by
    refine ContinuousLinearMap.ext fun g => ?_
    have hfix := (functional_rieszP D.hres (S.hrad_pos .amp).le (S.hcirc .amp)
      (D.hres_diff.continuousOn.mono (S.hcirc .amp)) ψA_H hψA_eigenrow g).1
      (by rw [hS_eig_amp]; simpa using S.hrad_pos .amp)
    have hψ1 : ψA_H φA.1 = 1 := hψA1
    rw [S.hpsi_riesz .amp g, ψA_H.map_smul, smul_eq_mul, hS_phi_amp, hψ1, mul_one] at hfix
    exact hfix
  obtain ⟨sgnS, hsgnS, hS_phi_weak⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (S.phi .weak : H2Space a) = (sgn : ℂ) • φS.1 := by
    have hPwk : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) φS.1 = φS.1 :=
      rieszP_eigen_in D.hres (S.hrad_pos .weak).le (S.hcirc .weak)
        (D.hres_diff.continuousOn.mono (S.hcirc .weak)) φS hφS_eig_D
        (by rw [hS_eig_weak]; simpa using S.hrad_pos .weak)
    have hsc : (φS.1 : H2Space a) = S.psi .weak φS.1 • (S.phi .weak : H2Space a) :=
      hPwk.symm.trans (S.hpsi_riesz .weak _)
    obtain ⟨sgn, hsgn, heq⟩ := unit_real_sign_of_smul D.ha hsc hφS_norm S.hnorm_weak hφS_star
      (star_phi_eq S .weak)
    refine ⟨sgn, hsgn, ?_⟩
    rcases hsgn with rfl | rfl
    · simp only [Complex.ofReal_one, one_smul] at heq ⊢; exact heq.symm
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at heq ⊢
      exact (neg_neg (S.phi .weak : H2Space a)).symm.trans (congrArg Neg.neg heq.symm)
  obtain ⟨sgnW, hsgnW, hS_psi_weak⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      S.psi .weak = (sgn : ℂ) • ψW_H := by
    have hPwk' : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) φS'.1 = φS'.1 :=
      rieszP_eigen_in D.hres (S.hrad_pos .weak).le (S.hcirc .weak)
        (D.hres_diff.continuousOn.mono (S.hcirc .weak)) φS' hφS'_eig_D
        (by rw [hS_eig_weak, hlamS'_eq_lamS]; simpa using S.hrad_pos .weak)
    have hsc' : (φS'.1 : H2Space a) = S.psi .weak φS'.1 • (S.phi .weak : H2Space a) :=
      hPwk'.symm.trans (S.hpsi_riesz .weak _)
    obtain ⟨sgn, hsgn, heq⟩ := unit_real_sign_of_smul D.ha hsc' hD_wk.hφn S.hnorm_weak hD_wk.hφr
      (star_phi_eq S .weak)
    have hS_phi_wk' : (S.phi .weak : H2Space a) = (sgn : ℂ) • φS'.1 := by
      rcases hsgn with rfl | rfl
      · simp only [Complex.ofReal_one, one_smul] at heq ⊢; exact heq.symm
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at heq ⊢
        exact (neg_neg (S.phi .weak : H2Space a)).symm.trans (congrArg Neg.neg heq.symm)
    have hψW_eig : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
        ψW_H (D.linOp U) = (lamS' : ℂ) * ψW_H U.1 := fun U =>
      (congrArg ψW_H (hD_op_wk U)).trans (hD_wk.hψe U)
    refine ⟨sgn, hsgn, ?_⟩
    refine ContinuousLinearMap.ext fun g => ?_
    have hfix := (functional_rieszP D.hres (S.hrad_pos .weak).le (S.hcirc .weak)
      (D.hres_diff.continuousOn.mono (S.hcirc .weak)) ψW_H hψW_eig g).1
      (by rw [hS_eig_weak, hlamS'_eq_lamS]; simpa using S.hrad_pos .weak)
    have hψ1 : ψW_H (φS'.1 : H2Space a) = 1 := hD_wk.hψ1
    have hrg : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) g =
        S.psi .weak g • (S.phi .weak : H2Space a) := S.hpsi_riesz .weak g
    have hms1 : ψW_H (S.psi .weak g • (S.phi .weak : H2Space a)) =
        S.psi .weak g * ψW_H (S.phi .weak : H2Space a) :=
      ψW_H.map_smul _ _
    have hms2 : ψW_H ((sgn : ℂ) • (φS'.1 : H2Space a)) =
        (sgn : ℂ) * ψW_H (φS'.1 : H2Space a) :=
      ψW_H.map_smul _ _
    have hfix2 : S.psi .weak g * (sgn : ℂ) = ψW_H g := by
      calc S.psi .weak g * (sgn : ℂ)
          = S.psi .weak g * ((sgn : ℂ) * ψW_H (φS'.1 : H2Space a)) := by rw [hψ1, mul_one]
        _ = S.psi .weak g * ψW_H ((sgn : ℂ) • (φS'.1 : H2Space a)) := by rw [hms2]
        _ = S.psi .weak g * ψW_H (S.phi .weak : H2Space a) := by rw [← hS_phi_wk']
        _ = ψW_H (S.psi .weak g • (S.phi .weak : H2Space a)) := hms1.symm
        _ = ψW_H (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) g) := congrArg ψW_H hrg.symm
        _ = ψW_H g := hfix
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hfix2]
    rcases hsgn with rfl | rfl
    · simp
    · simp
  have hS_psi_wk_norm : ‖S.psi .weak‖ ≤ Kw * (a + 1) ^ 18 := by
    rw [hS_psi_weak, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hs1 : |sgnW| = 1 := by rcases hsgnW with rfl | rfl <;> norm_num
    rw [hs1, one_mul]; exact hψW_n
  have hS_psi_amp_norm : ‖S.psi .amp‖ ≤ KN * (a + 1) ^ 19 := by
    rw [hS_psi_amp]; exact hψAn
  have hS_psi_row : ∀ i ∈ centralModes,
      (∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
        S.psi i (D.linOp U) = (S.eig i : ℂ) * S.psi i (U : H2Space a)) ∧
      ‖S.psi i (refColAt ν β a)‖ ≤ K_pin * (a + 1) ^ 20 * μ * P := by
    intro i hi
    have heig_i : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
        S.psi i (D.linOp U) = (S.eig i : ℂ) * S.psi i (U : H2Space a) := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · intro U
        have h_op : ψW_H (D.linOp U) = (lamS' : ℂ) * ψW_H U.1 :=
          (congrArg ψW_H (hD_op_wk U)).trans (hD_wk.hψe U)
        rw [hS_psi_weak, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, h_op, hS_eig_weak, hlamS'_eq_lamS]
        ring
      · intro U
        rw [hS_psi_amp, hS_eig_amp]
        exact hψA_eigenrow U
    refine ⟨heig_i, ?_⟩
    have hlam_small : |S.eig i| ≤ a / 16 := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [hS_eig_weak]; linarith
      · rw [hS_eig_amp]; linarith
    obtain ⟨_, _, hFa_bd⟩ := hrow_all D.ha D.prof (S.eig i) (S.psi i) D.hE_eq
      (fun x => by rw [D.hF_eq]) D.hμ_eq heig_i hlam_small
    have hcol_eq := (refColAt_eq_steady D.ha hSteady rfl).2.2
    rw [hcol_eq]
    have hpsi_n : ‖S.psi i‖ ≤ max Kw KN * (a + 1) ^ 19 := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hp : (a + 1) ^ 18 ≤ (a + 1) ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
        exact hS_psi_wk_norm.trans (mul_le_mul (le_max_left _ _) hp (by positivity) (by positivity))
      · exact hS_psi_amp_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine hFa_bd.trans ?_
    have ha_le : a ≤ a + 1 := by linarith
    calc 240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * a * ‖S.psi i‖ * (μ * P)
        ≤ 240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (a + 1) * (max Kw KN * (a + 1) ^ 19) * (μ * P) := by
          gcongr
      _ = K_pin * (a + 1) ^ 20 * μ * P := by simp only [K_pin]; ring
  have hS_phi_bounds : ∀ i ∈ centralModes,
      star (S.phi i : H2Space a) = (S.phi i : H2Space a) ∧
      ‖(S.phi i : H2Space a)‖ ≤ max KN 1 * (a + 1) ^ 2 ∧
      formNormSq D.ha (S.phi i : H2Space a).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq D.ha (S.phi i : H2Space a).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
        ‖ouRep D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η)‖ +
        ‖ouRep D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η)‖ +
        ‖ouRepD D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖ouRepD D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ N_mode * (a + 1) ^ 22) ∧
      (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
        ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤
          C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
          C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤
          C_h * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ))) := by
    intro i hi
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · obtain ⟨hrep, hD, hf1, hf2⟩ := ouRep_sign_norm D.ha hsgnS hS_phi_weak
      refine ⟨star_phi_eq S .weak, ?_, by rw [hf1]; exact hφS_f1, by rw [hf2]; exact hφS_f2, ?_, ?_⟩
      · rw [S.hnorm_weak]
        have h1 : (1 : ℝ) ≤ max KN 1 := le_max_right _ _
        have h2 : (1 : ℝ) ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith only [ha800'])
        nlinarith only [h1, h2]
      · intro η hη
        have hx0 : 0 ≤ xof Ps innerC0 η := by
          unfold xof
          have hKh_P : K_h * Real.log Ps - innerC0 ≤ Ps / 2 := by
            have h1 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 := hxh2
            unfold xof at h1
            have h2 : (K_h * Real.log Ps - innerC0) / Ps ≤ 1 / 2 := by linarith only [h1]
            rw [div_le_iff₀ hPs0] at h2
            linarith only [h2]
          have h1 : -Ps ≤ η - innerC0 := by
            have hlo := (abs_le.mp hη).1
            have hc := innerC0_bounds
            linarith
          have h2 : -1 ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith
          linarith
        rw [(hrep _ hx0).1, (hrep _ hx0).2, norm_div, norm_div, (hD _ hx0).1, (hD _ hx0).2,
          ← norm_div, ← norm_div]
        exact hφS_modes η hη
      · intro x hx
        have hx0 : 0 ≤ x := by linarith
        obtain ⟨p1, p2, p3, _, p5⟩ := hS_pt x hx
        rw [(hrep x hx0).1, (hrep x hx0).2, (hD x hx0).1, (hD x hx0).2, hS_eig_weak]
        exact ⟨p1, p2, p3, p5⟩
    · have hS_phi_amp_sub : S.phi .amp = φA := Subtype.ext hS_phi_amp
      refine ⟨star_phi_eq S .amp, ?_, by rw [hS_phi_amp]; exact hφA_f1,
        by rw [hS_phi_amp]; exact hφA_f2, ?_, ?_⟩
      · rw [hS_phi_amp]
        exact hφA_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · intro η hη
        rw [hS_phi_amp_sub]
        exact hφA_modes η hη
      · intro x hx
        obtain ⟨p1, p2, p3, _, p5⟩ := hA_pt x hx
        rw [hS_phi_amp_sub, hS_eig_amp]
        exact ⟨p1, p2, p3, p5⟩
  refine ⟨Ps, ha800, hP0, hPs0, hPs_close, hμ0, hμ1, hμa4, hDEc, hDFc, hDirD,
    by rw [hS_eig_weak]; exact hlamS_neg,
    by rw [hS_eig_weak]; exact hlamS_le1,
    by rw [hS_eig_weak]; linarith,
    by rw [hS_eig_weak]; exact hlamS_asymp,
    by rw [hS_eig_amp]; exact hlamA_pos,
    by rw [hS_eig_amp]; exact (by rwa [hPrμ] at hlamA_μ : |lamA| ≤ KA * (a + 1) ^ 21 * μ),
    by rw [hS_eig_amp]; exact hlamA_le1,
    by rw [hS_eig_amp]; linarith,
    by rw [hS_eig_amp]; exact le_trans hlamA_lt.le hra_Ps,
    hS_psi_wk_norm, hS_psi_amp_norm, hS_psi_row, hxh1, hxh2, hS_phi_bounds⟩

/-- Cold thermal Neumann flux bound: for any real eigenpair `(w, lam)` of `coupledOp` obeying
`DirectHyp`, `formNormSq`, `‖w‖`, and `|lam| ≤ C_lam * (a+1)^4 / Ps`, we have
`gw a x * ‖ouRepD w.2 x‖ ≤ (C_lam + 1) * (2 * N_col + 2 * N_D) * (a+1)^21 / Ps`
for all `x ∈ [0, stripX Ps (-(100 * log Ps))]`. -/
lemma cold_thermal_flux_of_eigenpair {a ν μ Ps Cq lam N_col N_D C_lam : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (H : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hCq0 : 0 ≤ Cq)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hNcol : 0 ≤ N_col) (hND : 0 ≤ N_D) (hClam : 0 ≤ C_lam)
    (hlam_P : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (hP_Ec : 4 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha))
    (hw_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w = (lam : ℂ) • (w : H2Space a))
    (hw_star : star (w : H2Space a) = (w : H2Space a))
    (hw_norm : ‖(w : H2Space a)‖ ≤ N_col * (a + 1) ^ 2)
    (hw_f1 : formNormSq ha (w : H2Space a).1 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hw_f2 : formNormSq ha (w : H2Space a).2 ≤ (N_D * (a + 1) ^ 17) ^ 2) :
    ∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
      gw a x * ‖ouRepD ha (w : H2Space a).2 x‖ ≤
        (C_lam + 1) * (2 * N_col + 2 * N_D) * (a + 1) ^ 21 / Ps := by
  have hν0 : 0 < ν := by linarith
  have hPl : 160801 ≤ Ps := P_large H.ha H.hPa.1
  have hPs0 : 0 < Ps := by linarith
  have hPs1 : 1 ≤ Ps := by linarith
  have ha1 : 1 ≤ a + 1 := by linarith
  set x_c := stripX Ps (-(100 * Real.log Ps))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts H).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one H).1
  set w1 : ouDomain ha := ⟨(w : H2Space a).1, (Submodule.mem_prod.mp w.2).1⟩
  set w2 : ouDomain ha := ⟨(w : H2Space a).2, (Submodule.mem_prod.mp w.2).2⟩
  obtain ⟨h1_0, _⟩ := CentralSp.ouRep_re_of_star ha w1 (congrArg Prod.fst hw_star)
  obtain ⟨h2_0, h2_d⟩ := CentralSp.ouRep_re_of_star ha w2 (congrArg Prod.snd hw_star)
  obtain ⟨_, hode_v⟩ := CentralSp.real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc w hw_star hw_eig
  set u : ℝ → ℝ := fun x => (ouRep ha (w : H2Space a).1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (w : H2Space a).2 x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha w2 x).re
  have hu_cont : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w1)).1
  have hv_cont : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w2)).1
  have hv'_dom := ouRep_domain ha w2
  have hv'_cont : ContinuousOn v' (Ici 0) := Complex.continuous_re.comp_continuousOn hv'_dom.1
  have hv'_0 : v' 0 = 0 := by
    change (ouRepD ha w2 0).re = 0
    rw [hv'_dom.2.1, Complex.zero_re]
  set Cp : ℝ := (2 * N_col + 2 * N_D) * (a + 1) ^ 17
  have hCp0 : 0 ≤ Cp := by positivity
  have h1_norm : ‖(w1 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_left _ _).trans hw_norm
  have h2_norm : ‖(w2 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_right _ _).trans hw_norm
  have huv_bd : ∀ t ∈ Icc 0 x_c, gw a t * |u t| ≤ Cp ∧ gw a t * |v t| ≤ Cp := by
    intro t ht
    have hpow : (a + 1) ^ 3 ≤ (a + 1) ^ 17 := pow_le_pow_right₀ ha1 (by norm_num)
    have hcoeff : 2 * (N_col * (a + 1) ^ 2) * (a + 1) + 2 * Real.sqrt ((N_D * (a + 1) ^ 17) ^ 2) ≤ Cp := by
      rw [Real.sqrt_sq (by positivity)]
      have h1 : 2 * (N_col * (a + 1) ^ 2) * (a + 1) = 2 * N_col * (a + 1) ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 2 * N_col)
      have h3 : 2 * N_col * (a + 1) ^ 17 + 2 * (N_D * (a + 1) ^ 17) = Cp := by simp only [Cp]; ring
      linarith
    have hge1 : gw a t * Real.exp (a * t ^ 2 / 4) ≤ 1 := by
      unfold gw; rw [← Real.exp_add, Real.exp_le_one_iff]
      have : 0 ≤ a * t ^ 2 := by positivity
      linarith
    have hb1 := CentralSp.norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w1) ht.1 h1_norm hw_f1
    have hb2 := CentralSp.norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w2) ht.1 h2_norm hw_f2
    rw [(h1_0 t ht.1).2] at hb1; rw [(h2_0 t ht.1).2] at hb2
    have hbu : |u t| ≤ Cp * Real.exp (a * t ^ 2 / 4) :=
      hb1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    have hbv : |v t| ≤ Cp * Real.exp (a * t ^ 2 / 4) :=
      hb2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    exact ⟨(mul_le_mul_of_nonneg_left hbu (gw_pos _ _).le).trans
        (by rw [← mul_assoc, mul_comm (gw a t) Cp, mul_assoc]; exact mul_le_of_le_one_right hCp0 hge1),
      (mul_le_mul_of_nonneg_left hbv (gw_pos _ _).le).trans
        (by rw [← mul_assoc, mul_comm (gw a t) Cp, mul_assoc]; exact mul_le_of_le_one_right hCp0 hge1)⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [hv'_dom.2.1, norm_zero, mul_zero]; positivity
  rw [(h2_d x hxpos).2.2]
  have hsub : Icc 0 x ⊆ Icc 0 x_c := Icc_subset_Icc_right hx.2
  have hsub0 : Icc 0 x ⊆ Ici 0 := fun _ ht => ht.1
  set rhs : ℝ → ℝ := fun t => (lam - ν⁻¹ * Pr.F t) * v t - ν⁻¹ * Pr.E t * u t
  have hrhs_c : ContinuousOn rhs (Icc 0 x) :=
    ((continuousOn_const.sub (continuousOn_const.mul hPFc.continuousOn)).mul (hv_cont.mono hsub0)).sub
      ((continuousOn_const.mul hPEc.continuousOn).mul (hu_cont.mono hsub0))
  have hcF : ContinuousOn (fun t => gw a t * v' t) (Icc 0 x) :=
    (continuous_gw a).continuousOn.mul (hv'_cont.mono hsub0)
  have hdF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => gw a t * v' t) (gw a t * rhs t) t := by
    intro t ht
    refine ((hasDerivAt_gw a t).mul (hode_v t ht.1).2).congr_deriv ?_
    simp only [rhs]; ring
  have hint : IntervalIntegrable (fun t => gw a t * rhs t) volume 0 x :=
    ((continuous_gw a).continuousOn.mul hrhs_c).intervalIntegrable_of_Icc hxpos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxpos.le hcF hdF hint
  rw [hv'_0, mul_zero, sub_zero] at hftc
  have hpt : ∀ t ∈ uIoc 0 x, ‖gw a t * rhs t‖ ≤
      (C_lam * (a + 1) ^ 4 + 1) * Cp / Ps := by
    intro t ht
    rw [uIoc_of_le hxpos.le] at ht
    have htm : t ∈ Icc 0 x_c := hsub ⟨ht.1.le, ht.2⟩
    obtain ⟨hut, hvt⟩ := huv_bd t htm
    have hE0 := (H.hE t htm.1).1
    have hEs : Pr.E t ≤ Cq * Ps ^ (-(98 : ℝ)) := by
      have h1 := H.hH4 t htm
      have he : Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) = Ps ^ (-(98 : ℝ)) := by
        rw [Real.rpow_def_of_pos hPs0, show (Ps ^ 2 : ℝ) = Real.exp (2 * Real.log Ps) by
          rw [show (2 : ℝ) * Real.log Ps = Real.log Ps + Real.log Ps by ring, Real.exp_add,
            Real.exp_log hPs0]; ring, ← Real.exp_add]
        congr 1; ring
      calc Pr.E t ≤ Cq * (Ps ^ 2 * Real.exp (-(100 * Real.log Ps))) := by linarith
        _ = Cq * Ps ^ (-(98 : ℝ)) := by rw [he]
    have hfs : f t ≤ Ps := (H.hfcold t htm).trans H.hf0
    have hf0 := (H.henv t htm.1).1.le
    have hFs : Pr.F t = Pr.E t * f t := H.hF t htm.1
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hE_sum : ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t ≤ 1 / Ps := by
      have hP96 : Ps ^ (-(98 : ℝ)) * (1 + Ps) ≤ 2 * Ps ^ (-(97 : ℝ)) := by
        have he : Ps ^ (-(98 : ℝ)) * Ps = Ps ^ (-(97 : ℝ)) := by
          rw [← Real.rpow_add_one hPs0.ne']; congr 1; ring
        calc Ps ^ (-(98 : ℝ)) * (1 + Ps) ≤ Ps ^ (-(98 : ℝ)) * (2 * Ps) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hPs0.le _)
          _ = 2 * Ps ^ (-(97 : ℝ)) := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, he]
      have hP97_eq : Ps ^ (-(97 : ℝ)) = Ps ^ (-(96 : ℝ)) / Ps := by
        rw [eq_div_iff hPs0.ne', ← Real.rpow_add_one hPs0.ne']; congr 1; ring
      calc ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t = ν⁻¹ * Pr.E t * (f t + 1) := by rw [hFs]; ring
        _ ≤ 2 * (Cq * Ps ^ (-(98 : ℝ))) * (1 + Ps) :=
            mul_le_mul (mul_le_mul hνi hEs hE0 (by norm_num)) (by linarith)
              (by positivity) (by positivity)
        _ = 2 * Cq * (Ps ^ (-(98 : ℝ)) * (1 + Ps)) := by ring
        _ ≤ 2 * Cq * (2 * Ps ^ (-(97 : ℝ))) := mul_le_mul_of_nonneg_left hP96 (by positivity)
        _ = (4 * Cq * Ps ^ (-(96 : ℝ))) / Ps := by rw [hP97_eq]; ring
        _ ≤ 1 / Ps := div_le_div_of_nonneg_right hP_Ec hPs0.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
    have htri : |rhs t| ≤ |lam| * |v t| + ν⁻¹ * Pr.F t * |v t| + ν⁻¹ * Pr.E t * |u t| := by
      have h1 : rhs t = lam * v t - (ν⁻¹ * Pr.F t) * v t - (ν⁻¹ * Pr.E t) * u t := by
        simp only [rhs]; ring
      rw [h1]
      have a1 := abs_sub (lam * v t - ν⁻¹ * Pr.F t * v t) (ν⁻¹ * Pr.E t * u t)
      have a2 := abs_sub (lam * v t) (ν⁻¹ * Pr.F t * v t)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν⁻¹ * Pr.E t)] at a1
      rw [abs_mul, abs_mul, abs_of_nonneg (by rw [hFs]; positivity : 0 ≤ ν⁻¹ * Pr.F t)] at a2
      linarith
    calc gw a t * |rhs t|
        ≤ |lam| * (gw a t * |v t|) + (ν⁻¹ * Pr.F t) * (gw a t * |v t|) +
            (ν⁻¹ * Pr.E t) * (gw a t * |u t|) := by
          have := mul_le_mul_of_nonneg_left htri (gw_pos a t).le
          linarith
      _ ≤ |lam| * Cp + (ν⁻¹ * Pr.F t) * Cp + (ν⁻¹ * Pr.E t) * Cp :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvt (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hvt (by rw [hFs]; positivity)))
            (mul_le_mul_of_nonneg_left hut (by positivity))
      _ = (|lam| + (ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t)) * Cp := by ring
      _ ≤ (C_lam * (a + 1) ^ 4 / Ps + 1 / Ps) * Cp :=
          mul_le_mul_of_nonneg_right (add_le_add hlam_P hE_sum) hCp0
      _ = (C_lam * (a + 1) ^ 4 + 1) * Cp / Ps := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hftc, Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _), sub_zero, abs_of_pos hxpos] at hnorm
  have hstep1 : gw a x * |v' x| ≤ (C_lam * (a + 1) ^ 4 + 1) * Cp / Ps :=
    hnorm.trans (mul_le_of_le_one_right (by positivity) (hx.2.trans hxc1))
  refine hstep1.trans (div_le_div_of_nonneg_right ?_ hPs0.le)
  have h1a4 : (1 : ℝ) ≤ (a + 1) ^ 4 := one_le_pow₀ ha1
  have hcle : C_lam * (a + 1) ^ 4 + 1 ≤ (C_lam + 1) * (a + 1) ^ 4 := by linarith
  calc (C_lam * (a + 1) ^ 4 + 1) * Cp
      ≤ ((C_lam + 1) * (a + 1) ^ 4) * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) :=
        mul_le_mul_of_nonneg_right hcle hCp0
    _ = (C_lam + 1) * (2 * N_col + 2 * N_D) * (a + 1) ^ 21 := by ring

set_option maxHeartbeats 4000000 in
/-- **Cold derivative & global pointwise envelope bounds for central columns `S.phi i` (`i ∈ centralModes`)**:
proves:
1. `gw (a / ν) x * ‖ouRepD (S.phi i).1 x‖ ≤ C_nat * (a + 1)^35 * μ` on `[0, stripX Ps (-200 log Ps)]`,
2. `gw a x * ‖ouRepD (S.phi i).2 x‖ ≤ C_vflux * (a + 1)^21 / Ps` on `[0, stripX Ps (-100 log Ps)]`,
3. `|S.phiU i x| + |S.phiV i x| ≤ C_env * (a + 1)^28 * √(1 + x)` for ALL `x ≥ 0`. -/
theorem fiveMode_central_cold_bounds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    {K_strip Hexp : ℝ} (hK_strip : 0 ≤ K_strip) (hHexp : 0 < Hexp) :
    ∃ (K_h C_h N_mode N_D KA KN Kw Cq K_pin C_env C_nat C_vflux : ℝ),
      K_strip ≤ K_h ∧ 20 + 200 * (Hexp + 10) ≤ K_h ∧ 200 ≤ K_h ∧
      0 ≤ C_h ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ Kw ∧ 0 < Cq ∧ 0 ≤ K_pin ∧
      0 ≤ C_env ∧ 0 ≤ C_nat ∧ 0 ≤ C_vflux ∧
      ∃ βstar : ℝ, βmin ≤ βstar ∧
        ∀ β (hβ : βmin ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let D := PF.coupled β hβ
          let S := PF.five β hβ
          ∃ (Ps : ℝ),
            800 ≤ a ∧ 0 < P ∧ 0 < Ps ∧ |Ps / P - 1| ≤ 1 / 20 ∧ 0 < μ ∧ μ ≤ 1 ∧ 4 * μ ≤ a ∧
            Continuous D.prof.E ∧ Continuous D.prof.F ∧
            DirectHyp a ν μ Ps innerC0 Cq D.prof.E D.prof.F
              (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) ∧
            1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
            xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
            ∀ i ∈ centralModes,
              |S.eig i| ≤ 1 ∧
              ‖S.psi i (refColAt ν β a)‖ ≤ K_pin * (a + 1) ^ 20 * μ * P ∧
              (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ C_env * (a + 1) ^ 28 * √(1 + x)) ∧
              (∀ x ∈ Icc 0 (stripX Ps (-(200 * Real.log Ps))),
                gw (a / ν) x * ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤ C_nat * (a + 1) ^ 35 * μ) ∧
              (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
                gw a x * ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤ C_vflux * (a + 1) ^ 21 / Ps) ∧
              (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
                ‖ouRep D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η)‖ +
                ‖ouRep D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η)‖ +
                ‖ouRepD D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
                ‖ouRepD D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ N_mode * (a + 1) ^ 22) ∧
              (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
                ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
                ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ ≤
                  C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
                ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
                  C_h * (a + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
                ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤
                  C_h * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ))) := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Kw, Cq, K_pin, hKh_s, hKh_h, hCh0, hNmode0, hND0,
    hKA0, hKN0, hKw0, hCq0, hKpin0, β₁, hβ₁m, hid⟩ :=
    fiveMode_identify_central PF (K_strip := max K_strip 200) (le_trans hK_strip (le_max_left _ _))
      hHexp (q := 0) le_rfl
  obtain ⟨_, _, C_tv2, _, _, C_nat, KA_v, _, Cq_v, _, _, hCtv20, _, _, hCnat0, hKAv0, _, hCqv0, β_var, hvar⟩ :=
    CentralSp.centralspacev4_variation_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (r := 1 / 4) (by norm_num) le_rfl (R_end := 2) two_pos (J := 0) le_rfl
      (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨β_psv, hpsv⟩ := directHyp_Ps_close_Pstar hν1 hν2 hCqv0
  obtain ⟨a_ec, ha_ec⟩ := eventually_atTop.mp
    ((eventually_poly_le_exp (4 * Cq) (96 / 3) 0 (by norm_num)).and
      (eventually_poly_le_exp (4 * (KA_v + 1) * 10 ^ 5) ((1 / ν - 1) / 3) 27
        (by
          have h1 : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
          linarith)))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a_ec 800))
  set C_lam : ℝ := 2 / (1 - ν) + 12 * pocketN0
  have hClam0 : 0 ≤ C_lam := by have := four_le_pocketN0; positivity
  set N_col : ℝ := max KN 1
  have hNcol0 : 0 ≤ N_col := by positivity
  set C_vflux : ℝ := (C_lam + 1) * (2 * N_col + 2 * N_D)
  have hCvflux0 : 0 ≤ C_vflux := by positivity
  set C_env : ℝ := 2 * N_mode + C_tv2 + 120 * C_vflux + 2 * C_h
  have hCenv0 : 0 ≤ C_env := by positivity
  set βstar : ℝ := max (max β₁ β_var) (max β_psv β_a)
  refine ⟨K_h, C_h, N_mode, N_D, KA, KN, Kw, Cq, K_pin, C_env, C_nat, C_vflux,
    le_trans (le_max_left _ _) hKh_s, hKh_h, le_trans (le_max_right _ _) hKh_s,
    hCh0, hNmode0, hND0, hKA0, hKN0, hKw0, hCq0, hKpin0, hCenv0, hCnat0, hCvflux0,
    βstar, le_trans hβ₁m (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβm hβs => ?_⟩
  have hβ₁ : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβ_var : β_var ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβ_psv : β_psv ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβ_a : β_a ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  obtain ⟨Ps, ha800, hP0, hPs0, hPs_close, hμ0, hμ1, hμa4, hDEc, hDFc, hDirD,
    hSwk_neg, hSwk_le1, _, hSwk_asymp, hSamp_pos, _, hSamp_le1, _, hSamp_P,
    _, _, hS_psi_row, hxh1, hxh2, hS_phi⟩ := hid β hβm hβ₁
  obtain ⟨_, Pr_v, _, Ps_v, lamS_v, lamA_v, φS_v, φA_v, _, hPrvE, hPrvμ, hPrvF, _, _, _, hPsv0,
    hDir_v, _, hlamSv_neg, hlamSv_le1, _, hφSv_eig, hφSv_norm, hφSv_star, hlamAv_μ, _,
    hφAv_eig, hφAv0, hφAv_star, _, _, _, _, hSv_tv2, _, hAv_tv2, _, _, _, hSv_nat, hAv_nat, _, _⟩ :=
    hvar β hβ_var
  have hPsv_close : |Ps_v / P - 1| ≤ 1 / 20 := by
    apply hpsv β hβ_psv Ps_v
    have hDir'' := hDir_v
    rw [hPrvE, hPrvμ] at hDir''
    have hF_fun : Pr_v.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext hPrvF
    rw [hF_fun] at hDir''
    exact hDir''
  have ha_ge : max a_ec 800 ≤ a := hβa β hβ_a
  obtain ⟨hec_1, hec_2⟩ := ha_ec a (le_trans (le_max_left _ _) ha_ge)
  have hPsl : 160801 ≤ Ps := P_large hDirD.ha hDirD.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith
  have hPsvl : 160801 ≤ Ps_v := P_large hDir_v.ha hDir_v.hPa.1
  have hPsv1 : 1 ≤ Ps_v := by linarith
  have ha1 : 1 ≤ a + 1 := by linarith
  -- `4 * Cq * Ps ^ (-96) ≤ 1`
  have hP_Ec : 4 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1 := by
    have h1 : 4 * Cq ≤ Real.exp (96 / 3 * a) := by simpa using hec_1
    have h2 : Real.exp (96 / 3 * a) ≤ Ps ^ (96 : ℝ) := by
      rw [Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have hlog : a / 3 ≤ Real.log Ps := by
        have := Real.log_le_log (Real.exp_pos _) hDirD.hPa.1; rwa [Real.log_exp] at this
      linarith
    rw [Real.rpow_neg hPs0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hPs0 _)]
    exact h1.trans h2
  -- Align `φS_v`, `φA_v` with `S.phi .weak`, `S.phi .amp`
  have hD_op_v : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp U = coupledOp D.ha hν1 hν2.le Pr_v.Vm Pr_v.Bm (Pr_v.Cm (ν := ν) (by linarith only [hν0]))
        (Pr_v.Rm (ν := ν) (by linarith only [hν0])) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu D.ha hν1 hν2.le (D.hE_eq.trans hPrvE.symm)
      (fun x => by rw [D.hF_eq, hPrvF x]) (D.hμ_eq.trans hPrvμ.symm) U
  have hφSv_eig_D : D.linOp φS_v = (lamS_v : ℂ) • φS_v.1 :=
    (hD_op_v φS_v).trans hφSv_eig
  have hφAv_eig_D : D.linOp φA_v = (lamA_v : ℂ) • φA_v.1 :=
    (hD_op_v φA_v).trans hφAv_eig
  have hlamSv_eq : lamS_v = S.eig .weak := by
    have hne : (φS_v.1 : H2Space a) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφSv_norm; exact zero_ne_one hφSv_norm
    have hre : -(a / 32) ≤ (lamS_v : ℂ).re := by
      simp; have h1 := (abs_le.mp hlamSv_le1).1; linarith only [h1, ha800]
    obtain ⟨j, hj⟩ := S.hspec_only φS_v (lamS_v : ℂ) hne hφSv_eig_D hre
    have hj' : lamS_v = S.eig j := Complex.ofReal_injective hj
    by_cases hjw : j = .weak
    · subst hjw; exact hj'
    by_cases hja : j = .amp
    · subst hja; linarith only [hSamp_pos, hlamSv_neg, hj']
    have hj_un : j ∈ unstableModes := mem_unstableModes_of_ne hjw hja
    have hpos := S.heig_pos j hj_un
    linarith only [hpos, hlamSv_neg, hj']
  have hS_phi_wk_v : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (S.phi .weak : H2Space a) = (sgn : ℂ) • φS_v.1 := by
    have hP : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) φS_v.1 = φS_v.1 :=
      rieszP_eigen_in D.hres (S.hrad_pos .weak).le (S.hcirc .weak)
        (D.hres_diff.continuousOn.mono (S.hcirc .weak)) φS_v hφSv_eig_D
        (by rw [hlamSv_eq]; simpa using S.hrad_pos .weak)
    have hsc : (φS_v.1 : H2Space a) = S.psi .weak φS_v.1 • (S.phi .weak : H2Space a) :=
      hP.symm.trans (S.hpsi_riesz .weak _)
    obtain ⟨sgn, hsgn, heq⟩ := unit_real_sign_of_smul D.ha hsc hφSv_norm S.hnorm_weak hφSv_star
      (star_phi_eq S .weak)
    refine ⟨sgn, hsgn, ?_⟩
    rcases hsgn with rfl | rfl
    · simp only [Complex.ofReal_one, one_smul] at heq ⊢; exact heq.symm
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at heq ⊢
      exact (neg_neg (S.phi .weak : H2Space a)).symm.trans (congrArg Neg.neg heq.symm)
  have hS_phi_amp_v : (S.phi .amp : H2Space a) = φA_v.1 := by
    have hφAv0_D : ouRep D.ha (φA_v.1 : H2Space a).1 0 = 1 := hφAv0
    have hmAv : (φA_v.1 : H2Space a).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨φA_v.1.1, (Submodule.mem_prod.mp φA_v.2).1⟩
    have hne : (φA_v.1 : H2Space a) ≠ 0 := by
      intro h0
      have h01 : (φA_v.1 : H2Space a).1 = (0 : ℂ) • (φA_v.1 : H2Space a).1 := by
        rw [h0, zero_smul]; rfl
      have h1 := congrArg (fun u => ouRep D.ha u 0) h01
      have hsm : ouRep D.ha ((0 : ℂ) • (φA_v.1 : H2Space a).1) 0 =
          (0 : ℂ) * ouRep D.ha (φA_v.1 : H2Space a).1 0 :=
        ouRep_smul_of_mem D.ha (0 : ℂ) hmAv (smul_mem_formDomain D.ha _ hmAv) le_rfl
      have h2 : (1 : ℂ) = 0 := by
        calc (1 : ℂ) = ouRep D.ha (φA_v.1 : H2Space a).1 0 := hφAv0_D.symm
          _ = ouRep D.ha ((0 : ℂ) • (φA_v.1 : H2Space a).1) 0 := h1
          _ = (0 : ℂ) * ouRep D.ha (φA_v.1 : H2Space a).1 0 := hsm
          _ = 0 := zero_mul _
      exact one_ne_zero h2
    -- Show `|lamA_v| < |S.eig .weak|`, which forces `lamA_v = S.eig .amp` via `hcentral_in`/`hcentral_out`!
    have hSwk_lo : a ^ 4 / (2 * Ps) ≤ |S.eig .weak| := by
      have h1 := (abs_le.mp hSwk_asymp).2
      have h2 : (1 / 2 : ℝ) ≤ -S.eig .weak * ((1 - ν) * Ps / a ^ 4) := by linarith only [h1]
      rw [abs_of_neg hSwk_neg]
      have h3 : (1 - ν) * Ps / a ^ 4 ≤ Ps / a ^ 4 :=
        div_le_div_of_nonneg_right (by nlinarith only [hPs0, hν0]) (by positivity)
      have h4 : 1 / 2 ≤ (-S.eig .weak) * (Ps / a ^ 4) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith only [hSwk_neg]))
      rw [div_le_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 * a ^ 4)
      have he : (-S.eig .weak) * (Ps / a ^ 4) * (2 * a ^ 4) = (-S.eig .weak) * (2 * Ps) := by
        field_simp [(by linarith only [ha800] : a ≠ 0)]
      rw [he] at h5; linarith only [h5]
    have hlamAv_lt_wk : |lamA_v| < |S.eig .weak| := by
      have hμ_bd : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := hDirD.hμ.2
      have h1 : |lamA_v| ≤ KA_v * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) := by
        rw [hPrvμ] at hlamAv_μ
        exact hlamAv_μ.trans (mul_le_mul_of_nonneg_left hμ_bd (by positivity))
      have hL1 : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith only [hν2]
      have hlogPs : a / 3 ≤ Real.log Ps := by
        have h := Real.log_le_log (Real.exp_pos _) hDirD.hPa.1; rwa [Real.log_exp] at h
      have hexp_le : Real.exp ((1 / ν - 1) / 3 * a) ≤ Ps ^ (1 / ν - 1) := by
        rw [Real.rpow_def_of_pos hPs0]
        apply Real.exp_le_exp.mpr
        have : (1 / ν - 1) / 3 * a = (a / 3) * (1 / ν - 1) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hlogPs (by linarith only [hL1])
      have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith only [ha800]) (by linarith only [ha800]) 6
      have hpow27 : (a + 1) ^ 21 * a ^ 6 ≤ (a + 1) ^ 27 := by
        calc (a + 1) ^ 21 * a ^ 6 ≤ (a + 1) ^ 21 * (a + 1) ^ 6 :=
              mul_le_mul_of_nonneg_left ha6 (by positivity)
          _ = (a + 1) ^ 27 := by rw [← pow_add]
      have hlt : 2 * KA_v * 10 ^ 5 * ((a + 1) ^ 21 * a ^ 6) < Ps ^ (1 / ν - 1) := by
        have hlt1 : 2 * KA_v * 10 ^ 5 * ((a + 1) ^ 21 * a ^ 6) <
            4 * (KA_v + 1) * 10 ^ 5 * (a + 1) ^ 27 := by
          have hp27 : 0 < (a + 1) ^ 27 := by positivity
          have hstep : 2 * KA_v * 10 ^ 5 * ((a + 1) ^ 21 * a ^ 6) ≤
              2 * KA_v * 10 ^ 5 * (a + 1) ^ 27 :=
            mul_le_mul_of_nonneg_left hpow27 (by positivity)
          nlinarith only [hp27, hstep, hKAv0]
        exact lt_of_lt_of_le hlt1 (hec_2.trans hexp_le)
      have ha4_ge1 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ (by linarith only [ha800])
      have hlt2 : KA_v * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) < 1 / (2 * Ps) := by
        have heq : Ps ^ (-(1 / ν)) = (1 / Ps) / Ps ^ (1 / ν - 1) := by
          rw [show (1 / Ps) / Ps ^ (1 / ν - 1) = Ps ^ (-1 : ℝ) * Ps ^ (-(1 / ν - 1)) by
            rw [Real.rpow_neg_one, Real.rpow_neg hPs0.le, one_div, div_eq_mul_inv],
            ← Real.rpow_add hPs0]
          congr 1; ring
        rw [heq]
        have hstep : (2 * KA_v * 10 ^ 5 * ((a + 1) ^ 21 * a ^ 6) / Ps ^ (1 / ν - 1)) * (1 / (2 * Ps)) <
            1 * (1 / (2 * Ps)) :=
          mul_lt_mul_of_pos_right ((div_lt_one (Real.rpow_pos_of_pos hPs0 _)).mpr hlt) (by positivity)
        have heq2 : KA_v * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * ((1 / Ps) / Ps ^ (1 / ν - 1))) =
            (2 * KA_v * 10 ^ 5 * ((a + 1) ^ 21 * a ^ 6) / Ps ^ (1 / ν - 1)) * (1 / (2 * Ps)) := by
          field_simp [hPs0.ne', (Real.rpow_pos_of_pos hPs0 _).ne']
        rw [heq2, one_mul] at *
        exact hstep
      have h12 : 1 / (2 * Ps) ≤ a ^ 4 / (2 * Ps) :=
        div_le_div_of_nonneg_right ha4_ge1 (by positivity)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt2 (h12.trans hSwk_lo))
    have hlamAv_eq : lamA_v = S.eig .amp := by
      have hre : -(a / 32) ≤ (lamA_v : ℂ).re := by
        simp; have h1 := (abs_le.mp (hlamAv_lt_wk.le.trans hSwk_le1)).1; linarith only [h1, ha800]
      obtain ⟨j, hj⟩ := S.hspec_only φA_v (lamA_v : ℂ) hne hφAv_eig_D hre
      have hj' : lamA_v = S.eig j := Complex.ofReal_injective hj
      by_cases hja : j = .amp
      · subst hja; exact hj'
      by_cases hjw : j = .weak
      · subst hjw; rw [hj'] at hlamAv_lt_wk; exact absurd hlamAv_lt_wk (lt_irrefl _)
      have hj_un : j ∈ unstableModes := mem_unstableModes_of_ne hjw hja
      have h_in := S.hcentral_in .weak (by simp [centralModes])
      have h_out : S.centralRad < |S.eig j| := S.hcentral_out j hj_un
      rw [hj'] at hlamAv_lt_wk
      linarith only [h_in, h_out, hlamAv_lt_wk]
    have hP : rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) φA_v.1 = φA_v.1 :=
      rieszP_eigen_in D.hres (S.hrad_pos .amp).le (S.hcirc .amp)
        (D.hres_diff.continuousOn.mono (S.hcirc .amp)) φA_v hφAv_eig_D
        (by rw [hlamAv_eq]; simpa using S.hrad_pos .amp)
    have hsc : (φA_v.1 : H2Space a) = S.psi .amp φA_v.1 • (S.phi .amp : H2Space a) :=
      hP.symm.trans (S.hpsi_riesz .amp _)
    have h1 := congrArg (fun U : H2Space a => ouRep D.ha U.1 0) hsc
    have hmS : (S.phi .amp : H2Space a).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨(S.phi .amp : H2Space a).1, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩
    have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 := by
      apply Complex.ext
      · simpa using S.hnorm_amp
      · simpa using (S.hphi_real .amp 0 le_rfl).1
    have hsm : ouRep D.ha (S.psi .amp φA_v.1 • (S.phi .amp : H2Space a)).1 0 =
        S.psi .amp φA_v.1 * ouRep D.ha (S.phi .amp : H2Space a).1 0 :=
      ouRep_smul_of_mem D.ha (S.psi .amp φA_v.1) hmS (smul_mem_formDomain D.ha _ hmS) le_rfl
    have hψ_one : S.psi .amp φA_v.1 = 1 := by
      have h2 : (1 : ℂ) = S.psi .amp φA_v.1 * 1 :=
        hφAv0_D.symm.trans (h1.trans (hsm.trans (by rw [hS0])))
      simpa using h2.symm
    rw [hsc, hψ_one, one_smul]
  -- Compare `stripX Ps (-200 log Ps) ≤ stripX Ps_v (-100 log Ps_v)` using `|Ps/P - 1|, |Ps_v/P - 1| ≤ 1/20`
  have hcut_cmp : stripX Ps (-(200 * Real.log Ps)) ≤ stripX Ps_v (-(100 * Real.log Ps_v)) := by
    unfold stripX
    have hPs_lo : 19 / 20 * P ≤ Ps := by
      have h : 19 / 20 ≤ Ps / P := by linarith only [(abs_le.mp hPs_close).1]
      rw [le_div_iff₀ hP0] at h; linarith only [h]
    have hPs_hi : Ps ≤ 21 / 20 * P := by
      have h : Ps / P ≤ 21 / 20 := by linarith only [(abs_le.mp hPs_close).2]
      rw [div_le_iff₀ hP0] at h; linarith only [h]
    have hPsv_lo : 19 / 20 * P ≤ Ps_v := by
      have h : 19 / 20 ≤ Ps_v / P := by linarith only [(abs_le.mp hPsv_close).1]
      rw [le_div_iff₀ hP0] at h; linarith only [h]
    have hPsv_hi : Ps_v ≤ 21 / 20 * P := by
      have h : Ps_v / P ≤ 21 / 20 := by linarith only [(abs_le.mp hPsv_close).2]
      rw [div_le_iff₀ hP0] at h; linarith only [h]
    have hlog_ge : 10 ≤ Real.log Ps := by
      have h1 : Real.exp 10 ≤ 160801 := by
        have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; calc Real.exp 1 ^ 10 ≤ (2.72 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le he 10
          _ ≤ 160801 := by norm_num
      have h := Real.log_le_log (Real.exp_pos 10) (h1.trans hPsl)
      rwa [Real.log_exp] at h
    have hlog_cmp : Real.log Ps_v ≤ Real.log Ps + 1 := by
      rw [← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
      refine Real.log_le_log hPsv0 ?_
      have he := Real.exp_one_gt_d9
      nlinarith only [hPs_lo, hPsv_hi, hP0, he]
    have hc0 := innerC0_bounds
    -- Equivalently `(100 * log Ps_v + innerC0) / Ps_v ≤ (200 * log Ps + innerC0) / Ps`
    have hdiv : (100 * Real.log Ps_v + innerC0) / Ps_v ≤ (200 * Real.log Ps + innerC0) / Ps := by
      rw [div_le_div_iff₀ hPsv0 hPs0]
      nlinarith only [hPs_lo, hPs_hi, hPsv_lo, hPsv_hi, hP0, hlog_ge, hlog_cmp, hc0]
    linarith only [hdiv,
      show (-(200 * Real.log Ps) - innerC0) / Ps = -((200 * Real.log Ps + innerC0) / Ps) by ring,
      show (-(100 * Real.log Ps_v) - innerC0) / Ps_v = -((100 * Real.log Ps_v + innerC0) / Ps_v) by ring]
  -- Eigenvalue `|S.eig i| ≤ C_lam * (a + 1)^4 / Ps` for both central modes
  have hS_lam_P : ∀ i ∈ centralModes, |S.eig i| ≤ C_lam * (a + 1) ^ 4 / Ps := by
    intro i hi
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h1 : |S.eig .weak * ((1 - ν) * Ps / a ^ 4)| ≤ 3 / 2 := by
        have ht := norm_sub_norm_le (S.eig .weak * ((1 - ν) * Ps / a ^ 4)) (-1 : ℝ)
        simp only [sub_neg_eq_add, Real.norm_eq_abs, abs_neg, abs_one] at ht
        linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - ν) * Ps / a ^ 4)] at h1
      have ha4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h2 : |S.eig .weak| ≤ (3 / 2) / (1 - ν) * a ^ 4 / Ps := by
        rw [le_div_iff₀ hPs0]
        have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a ^ 4 / (1 - ν) by positivity)
        have he : |S.eig .weak| * ((1 - ν) * Ps / a ^ 4) * (a ^ 4 / (1 - ν)) = |S.eig .weak| * Ps := by
          field_simp [h1mν.ne', (by linarith : a ≠ 0)]
        rw [he] at h3; exact h3.trans_eq (by ring)
      have h3 : (3 / 2) / (1 - ν) ≤ C_lam := by
        simp only [C_lam]
        have : (3 / 2) / (1 - ν) ≤ 2 / (1 - ν) := div_le_div_of_nonneg_right (by norm_num) h1mν.le
        have := four_le_pocketN0; linarith
      exact h2.trans (div_le_div_of_nonneg_right (mul_le_mul h3 ha4 (by positivity) hClam0) hPs0.le)
    · refine hSamp_P.trans (div_le_div_of_nonneg_right ?_ hPs0.le)
      have ha24 : a ^ 2 ≤ (a + 1) ^ 4 :=
        (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
      have h3 : 12 * pocketN0 ≤ C_lam := by
        simp only [C_lam]; linarith only [div_pos (by norm_num : (0 : ℝ) < 2) h1mν]
      exact mul_le_mul h3 ha24 (by positivity) hClam0
  -- Assemble all bounds for each `i ∈ centralModes`
  refine ⟨Ps, ha800, hP0, hPs0, hPs_close, hμ0, hμ1, hμa4, hDEc, hDFc, hDirD, hxh1, hxh2,
    fun i hi => ?_⟩
  obtain ⟨hstar_i, hnorm_i, hf1_i, hf2_i, hmodes_i, hhot_i⟩ := hS_phi i hi
  have hlam1_i : |S.eig i| ≤ 1 := by
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  -- Cold thermal flux bound on `[0, stripX Ps (-100 log Ps)]`
  have hvflux_i : ∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
      gw a x * ‖ouRepD D.ha (S.phi i : H2Space a).2 x‖ ≤
        C_vflux * (a + 1) ^ 21 / Ps :=
    cold_thermal_flux_of_eigenpair D.ha ha800 hν1 hν2 hDirD hCq0.le hDEc hDFc hNcol0 hND0 hClam0
      (hS_lam_P i hi) hP_Ec (S.phi i) (S.hphi_eig i) hstar_i hnorm_i hf1_i hf2_i
  -- Cold fuel natural derivative & `[0, 2]` fuel TV from `hvar`
  have htv2_nat_i : (∫ x in (0 : ℝ)..2, ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖) ≤
      C_tv2 * (a + 1) ^ 28 ∧
    ∀ x ∈ Icc 0 (stripX Ps (-(200 * Real.log Ps))),
      gw (a / ν) x * ‖ouRepD D.ha (S.phi i : H2Space a).1 x‖ ≤
        C_nat * (a + 1) ^ 35 * μ := by
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · obtain ⟨sgn, hsgn, heq⟩ := hS_phi_wk_v
      obtain ⟨_, hD, _, _⟩ := ouRep_sign_norm D.ha hsgn heq
      constructor
      · have hcongr : EqOn (fun x => ‖ouRepD D.ha (S.phi .weak : H2Space a).1 x‖)
            (fun x => ‖ouRepD D.ha φS_v.1.1 x‖)
            (uIcc 0 2) := fun x hx => by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx; exact (hD x hx.1).1
        rw [intervalIntegral.integral_congr hcongr]; exact hSv_tv2
      · intro x hx
        have hmu_v : Pr_v.μ = μ := hPrvμ
        rw [(hD x hx.1).1, ← hmu_v]
        exact hSv_nat x ⟨hx.1, hx.2.trans hcut_cmp⟩
    · have hsub : S.phi .amp = ⟨φA_v.1, φA_v.2⟩ := Subtype.ext hS_phi_amp_v
      rw [hsub]
      refine ⟨hAv_tv2, fun x hx => ?_⟩
      have hmu_v : Pr_v.μ = μ := hPrvμ
      rw [← hmu_v]
      exact hAv_nat x ⟨hx.1, hx.2.trans hcut_cmp⟩
  -- Global pointwise envelope `|S.phiU i x| + |S.phiV i x| ≤ C_env * (a + 1)^28 * √(1 + x)`
  have henv_i : ∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ C_env * (a + 1) ^ 28 * √(1 + x) := by
    intro x hx
    have hre1 := (CentralSp.ouRep_re_of_star D.ha
      ⟨(S.phi i : H2Space a).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩ (congrArg Prod.fst hstar_i)).1
    have hre2 := (CentralSp.ouRep_re_of_star D.ha
      ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩ (congrArg Prod.snd hstar_i)).1
    have hU_eq : ∀ t ≥ 0, |S.phiU i t| = ‖ouRep D.ha (S.phi i : H2Space a).1 t‖ := fun t ht => by
      simp only [FiveModeData.phiU, abs_of_nonneg ht]; exact (hre1 t ht).2.symm
    have hV_eq : ∀ t ≥ 0, |S.phiV i t| = ‖ouRep D.ha (S.phi i : H2Space a).2 t‖ := fun t ht => by
      simp only [FiveModeData.phiV, abs_of_nonneg ht]; exact (hre2 t ht).2.symm
    have hsq1 : (1 : ℝ) ≤ √(1 + x) := Real.one_le_sqrt.mpr (by linarith only [hx])
    have hpow22 : (a + 1) ^ 22 ≤ (a + 1) ^ 28 := pow_le_pow_right₀ ha1 (by norm_num)
    have hpow21 : (a + 1) ^ 21 ≤ (a + 1) ^ 28 := pow_le_pow_right₀ ha1 (by norm_num)
    set x_c := stripX Ps (-(100 * Real.log Ps))
    set x_h := xof Ps innerC0 (K_h * Real.log Ps)
    have hxc0 : 0 ≤ x_c := (xi_minus_facts hDirD).1
    have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDirD).1
    by_cases hxh : x_h ≤ x
    · -- Hot region `x ≥ x_h`
      obtain ⟨hv_h, hu_h, _, _⟩ := hhot_i x hxh
      have hP_mH : Ps ^ (-Hexp) ≤ 1 := by
        have := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith : -Hexp ≤ 0)
        rwa [Real.rpow_zero] at this
      have h14_12 : (1 + x) ^ (1 / 4 : ℝ) ≤ √(1 + x) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hu_le : |S.phiU i x| ≤ C_h * (a + 1) ^ 22 * √(1 + x) := by
        rw [hU_eq x hx, Real.sqrt_eq_rpow]
        exact hu_h.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hP_mH) (Real.rpow_nonneg (by linarith) _))
      have hv_le : |S.phiV i x| ≤ C_h * (a + 1) ^ 22 * √(1 + x) := by
        rw [hV_eq x hx]
        exact hv_h.trans (mul_le_mul_of_nonneg_left h14_12 (by positivity))
      calc |S.phiU i x| + |S.phiV i x| ≤ 2 * C_h * (a + 1) ^ 22 * √(1 + x) := by linarith
        _ ≤ 2 * C_h * (a + 1) ^ 28 * √(1 + x) := by gcongr
        _ ≤ C_env * (a + 1) ^ 28 * √(1 + x) := by
          have : 2 * C_h ≤ C_env := by simp only [C_env]; linarith
          gcongr
    · push Not at hxh
      by_cases hxc : x_c ≤ x
      · -- Strip `[x_c, x_h)`
        set η := innerC0 + Ps * (x - 1)
        have hxη : x = xof Ps innerC0 η := by unfold xof; simp only [η]; field_simp [hPs0.ne']; ring
        have hη_le : |η| ≤ K_h * Real.log Ps := by
          have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
          have hlo : -(100 * Real.log Ps) ≤ η := by
            have h1 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by
              unfold x_c stripX at hxc; linarith
            rw [div_le_iff₀ hPs0] at h1; simp only [η]; linarith
          have hhi : η ≤ K_h * Real.log Ps := by
            have h1 : x - 1 ≤ (K_h * Real.log Ps - innerC0) / Ps := by
              unfold x_h xof at hxh; linarith
            rw [le_div_iff₀ hPs0] at h1; simp only [η]; linarith
          have hKh100 : 100 ≤ K_h := le_trans (by norm_num) (le_trans (le_max_right _ _) hKh_s)
          exact abs_le.mpr ⟨by nlinarith only [hlo, hKh100, hlog0], hhi⟩
        have hm := hmodes_i η hη_le
        rw [← hxη] at hm
        have hsum : |S.phiU i x| + |S.phiV i x| ≤ N_mode * (a + 1) ^ 22 := by
          rw [hU_eq x hx, hV_eq x hx]
          linarith [norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).1 x / (Ps : ℂ)),
            norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).2 x / (Ps : ℂ))]
        calc |S.phiU i x| + |S.phiV i x| ≤ N_mode * (a + 1) ^ 22 := hsum
          _ ≤ N_mode * (a + 1) ^ 28 * √(1 + x) := by
            calc N_mode * (a + 1) ^ 22 ≤ N_mode * (a + 1) ^ 28 := by gcongr
              _ ≤ N_mode * (a + 1) ^ 28 * √(1 + x) := le_mul_of_one_le_right (by positivity) hsq1
          _ ≤ C_env * (a + 1) ^ 28 * √(1 + x) := by
            have : N_mode ≤ C_env := by simp only [C_env]; linarith
            gcongr
      · -- Cold region `[0, x_c)`: integrate `u'` and `v'` from `x` to `x_c`!
        push Not at hxc
        have hηc_le : |-(100 * Real.log Ps)| ≤ K_h * Real.log Ps := by
          have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
          rw [abs_neg, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_trans (le_max_right _ _) hKh_s)) hlog0
        have hmc := hmodes_i (-(100 * Real.log Ps)) hηc_le
        have hxc_bd : |S.phiU i x_c| + |S.phiV i x_c| ≤ N_mode * (a + 1) ^ 22 := by
          rw [hU_eq x_c hxc0, hV_eq x_c hxc0]
          change ‖ouRep D.ha (S.phi i : H2Space a).1 (xof Ps innerC0 (-(100 * Real.log Ps)))‖ +
            ‖ouRep D.ha (S.phi i : H2Space a).2 (xof Ps innerC0 (-(100 * Real.log Ps)))‖ ≤ _
          linarith [norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).1
              (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ)),
            norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).2
              (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ))]
        -- FTC on `[x, x_c]` for `u`
        set w1 : ouDomain D.ha := ⟨(S.phi i : H2Space a).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
        set w2 : ouDomain D.ha := ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
        have hd1 := (CentralSp.ouRep_re_of_star D.ha w1 (congrArg Prod.fst hstar_i)).2
        have hd2 := (CentralSp.ouRep_re_of_star D.ha w2 (congrArg Prod.snd hstar_i)).2
        have hftc_u : (ouRep D.ha (S.phi i : H2Space a).1 x_c).re -
            (ouRep D.ha (S.phi i : H2Space a).1 x).re =
            ∫ t in x..x_c, (ouRepD D.ha w1 t).re := by
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => (ouRep D.ha (S.phi i : H2Space a).1 t).re)
            (f' := fun t => (ouRepD D.ha w1 t).re) hxc.le ?_ ?_ ?_).symm
          · exact (Complex.continuous_re.comp_continuousOn
              (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w1)).1).mono (t := Icc x x_c)
              fun t ht => hx.trans ht.1
          · intro t ht; exact (hd1 t (lt_of_le_of_lt hx ht.1)).1
          · exact ((Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha w1).1).mono
              (t := Icc x x_c) fun t ht => hx.trans ht.1).intervalIntegrable_of_Icc hxc.le
        have hu_diff : |S.phiU i x| ≤ |S.phiU i x_c| + C_tv2 * (a + 1) ^ 28 := by
          have h1 : |∫ t in x..x_c, (ouRepD D.ha w1 t).re| ≤
              ∫ t in x..x_c, ‖ouRepD D.ha w1 t‖ := by
            calc |∫ t in x..x_c, (ouRepD D.ha w1 t).re|
                ≤ ∫ t in x..x_c, |(ouRepD D.ha w1 t).re| :=
                  intervalIntegral.abs_integral_le_integral_abs hxc.le
              _ ≤ ∫ t in x..x_c, ‖ouRepD D.ha w1 t‖ := by
                  refine intervalIntegral.integral_mono_on hxc.le ?_ ?_ fun t _ => Complex.abs_re_le_norm _
                  · exact ((continuous_abs.comp_continuousOn (Complex.continuous_re.comp_continuousOn
                      (ouRep_domain D.ha w1).1)).mono (t := Icc x x_c) fun t ht => hx.trans ht.1).intervalIntegrable_of_Icc hxc.le
                  · exact (((ouRep_domain D.ha w1).1.norm).mono (t := Icc x x_c) fun t ht =>
                      hx.trans ht.1).intervalIntegrable_of_Icc hxc.le
          have h2 : ∫ t in x..x_c, ‖ouRepD D.ha w1 t‖ ≤ ∫ t in (0 : ℝ)..2, ‖ouRepD D.ha w1 t‖ := by
            rw [intervalIntegral.integral_of_le hxc.le, intervalIntegral.integral_of_le (by norm_num)]
            have hI2 : IntegrableOn (fun t => ‖ouRepD D.ha w1 t‖) (Ioc 0 2) :=
              (((ouRep_domain D.ha w1).1.norm).mono (t := Icc 0 2) fun t ht => ht.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
            exact setIntegral_mono_set hI2
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => norm_nonneg _))
              (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx ht.1, ht.2.trans (by linarith only [hxc1])⟩)
          have h3 : S.phiU i x = S.phiU i x_c - ∫ t in x..x_c, (ouRepD D.ha w1 t).re := by
            simp only [FiveModeData.phiU, abs_of_nonneg hx, abs_of_nonneg hxc0]; linarith only [hftc_u]
          rw [h3]
          calc |S.phiU i x_c - ∫ t in x..x_c, (ouRepD D.ha w1 t).re|
              ≤ |S.phiU i x_c| + |∫ t in x..x_c, (ouRepD D.ha w1 t).re| := abs_sub _ _
            _ ≤ |S.phiU i x_c| + C_tv2 * (a + 1) ^ 28 := by linarith only [h1, h2, htv2_nat_i.1]
        -- FTC on `[x, x_c]` for `v` using `hvflux_i` and `(gw a t)⁻¹ ≤ 120 * Ps`
        have hftc_v : (ouRep D.ha (S.phi i : H2Space a).2 x_c).re -
            (ouRep D.ha (S.phi i : H2Space a).2 x).re =
            ∫ t in x..x_c, (ouRepD D.ha w2 t).re := by
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => (ouRep D.ha (S.phi i : H2Space a).2 t).re)
            (f' := fun t => (ouRepD D.ha w2 t).re) hxc.le ?_ ?_ ?_).symm
          · exact (Complex.continuous_re.comp_continuousOn
              (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1).mono (t := Icc x x_c)
              fun t ht => hx.trans ht.1
          · intro t ht; exact (hd2 t (lt_of_le_of_lt hx ht.1)).1
          · exact ((Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha w2).1).mono
              (t := Icc x x_c) fun t ht => hx.trans ht.1).intervalIntegrable_of_Icc hxc.le
        have hv_diff : |S.phiV i x| ≤ |S.phiV i x_c| + 120 * C_vflux * (a + 1) ^ 21 := by
          have hea : Real.exp (a / 2) ≤ 120 * Ps := by
            have := mul_le_mul_of_nonneg_right hDirD.hm1.1 (Real.exp_pos (a / 2)).le
            have e : Ps * Real.exp (-(a / 2)) * Real.exp (a / 2) = Ps := by rw [mul_assoc, ← Real.exp_add]; simp
            rw [e] at this; linarith only [this]
          have hpt_v' : ∀ t ∈ uIoc x x_c, ‖(ouRepD D.ha w2 t).re‖ ≤ 120 * C_vflux * (a + 1) ^ 21 := by
            intro t ht
            rw [uIoc_of_le hxc.le] at ht
            have htm : t ∈ Icc 0 x_c := ⟨hx.trans ht.1.le, ht.2⟩
            have hfl := hvflux_i t htm
            have hgw_lo : Real.exp (-(a / 2)) ≤ gw a t := by
              unfold gw; apply Real.exp_le_exp.mpr
              have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ htm.1 (htm.2.trans hxc1)
              nlinarith only [ht2, ha800]
            have hgw_inv : (gw a t)⁻¹ ≤ 120 * Ps := by
              calc (gw a t)⁻¹ ≤ (Real.exp (-(a / 2)))⁻¹ :=
                    inv_anti₀ (Real.exp_pos _) hgw_lo
                _ = Real.exp (a / 2) := by rw [Real.exp_neg, inv_inv]
                _ ≤ 120 * Ps := hea
            rw [Real.norm_eq_abs]
            calc |(ouRepD D.ha w2 t).re| ≤ ‖ouRepD D.ha w2 t‖ := Complex.abs_re_le_norm _
              _ = (gw a t)⁻¹ * (gw a t * ‖ouRepD D.ha w2 t‖) := by
                  field_simp [(gw_pos a t).ne']
              _ ≤ (120 * Ps) * (C_vflux * (a + 1) ^ 21 / Ps) :=
                  mul_le_mul hgw_inv hfl (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (by positivity)
              _ = 120 * C_vflux * (a + 1) ^ 21 := by field_simp [hPs0.ne']
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_v'
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxc.le)] at hnorm
          have hlen : x_c - x ≤ 1 := by linarith
          have h3 : S.phiV i x = S.phiV i x_c - ∫ t in x..x_c, (ouRepD D.ha w2 t).re := by
            simp only [FiveModeData.phiV, abs_of_nonneg hx, abs_of_nonneg hxc0]; linarith
          rw [h3]
          calc |S.phiV i x_c - ∫ t in x..x_c, (ouRepD D.ha w2 t).re|
              ≤ |S.phiV i x_c| + |∫ t in x..x_c, (ouRepD D.ha w2 t).re| := abs_sub _ _
            _ ≤ |S.phiV i x_c| + 120 * C_vflux * (a + 1) ^ 21 * (x_c - x) := by linarith
            _ ≤ |S.phiV i x_c| + 120 * C_vflux * (a + 1) ^ 21 := by
                linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 120 * C_vflux * (a + 1) ^ 21) hlen]
        have hsum : |S.phiU i x| + |S.phiV i x| ≤
            (N_mode + C_tv2 + 120 * C_vflux) * (a + 1) ^ 28 := by
          have h1 : N_mode * (a + 1) ^ 22 ≤ N_mode * (a + 1) ^ 28 := by gcongr
          have h2 : 120 * C_vflux * (a + 1) ^ 21 ≤ 120 * C_vflux * (a + 1) ^ 28 := by gcongr
          linarith
        calc |S.phiU i x| + |S.phiV i x|
            ≤ (N_mode + C_tv2 + 120 * C_vflux) * (a + 1) ^ 28 := hsum
          _ ≤ C_env * (a + 1) ^ 28 := by
            have : N_mode + C_tv2 + 120 * C_vflux ≤ C_env := by simp only [C_env]; linarith
            gcongr
          _ ≤ C_env * (a + 1) ^ 28 * √(1 + x) := le_mul_of_one_le_right (by positivity) hsq1
  exact ⟨hlam1_i, (hS_psi_row i hi).2, henv_i, htv2_nat_i.2, hvflux_i, hmodes_i, hhot_i⟩

/-! ### 4. #14 Lemma `filteredprepv6:columns` (`filteredprepv6_columns_statement'`) -/

set_option maxHeartbeats 2400000 in
/-- **#14 Lemma `filteredprepv6:columns` (paper line 24566)**:
proved verbatim from `Need.centralpinv4_theorem PF C.M` and the counted snapshot families
(`CentralSp6`, `CentralSp7`, `FaFamily`, `HotProfileFamily`, `HighCoeffStated`). -/
theorem filteredprepv6_columns_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hpin : Need.centralpinv4_theorem PF C.M) :
    filteredprepv6_columns_statement' PF C := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Npin, β_pin, hβpin_m, hpin_bd⟩ := hpin
  obtain ⟨_, _, _, _, _, _, _, _, _, C_env, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCenv0, _, _, β_cb, hβcb_m, hcb⟩ :=
    fiveMode_central_cold_bounds PF (K_strip := 0) le_rfl (Hexp := 1) one_pos
  obtain ⟨_, _, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨C_hc, hChc0, hhc_eps⟩ := highv4_coefficients_family canonColdFamily
    PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2 C.hM_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_asm, hasm⟩ := asm_facts canonColdFamily
  -- Moment constants for `X̃` norms
  set M1 : ℝ := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * (1 / 2 : ℝ)) * gw (1 / 2) x)
  set M2 : ℝ := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * (1 : ℝ)) * gw (1 / 2) x)
  have hM10 : 0 ≤ M1 := Real.sqrt_nonneg _
  have hM20 : 0 ≤ M2 := Real.sqrt_nonneg _
  -- Build a single `PosPoly` dominating all six bounds simultaneously
  set c_env : ℝ := C_env + 1
  have hcenv_pos : 0 < c_env := by positivity
  set P_env : PosPoly := PosPoly.oneAddPow c_env hcenv_pos 28
  set c_scale : ℝ := max (M1 + 1) (max (60 * (M2 + 1)) (2 * C_hc + 1))
  have hcscale_pos : 0 < c_scale := by positivity
  set N_tot : PosPoly :=
    ((P_env.add (Npin.smulPos 150 (by norm_num))).smulPos c_scale hcscale_pos).add
      (PosPoly.const c_scale hcscale_pos)
  set βstar : ℝ := max (max (max β_pin β_cb) (max β_Fa β_hp)) (max β_hc (max β_Z β_asm))
  refine ⟨N_tot, βstar,
    le_trans hβpin_m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun β hβm hβs => ?_⟩
  have hβ_pin : β_pin ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_cb : β_cb ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_Fa : β_Fa ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_hp : β_hp ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_hc : β_hc ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβ_Z : β_Z ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs
  have hβ_asm : β_asm ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set E := profEvalE ν β
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  obtain ⟨Ps, ha800, hP0, _, _, _, _, _, _, _, _, _, _, hcb_i⟩ := hcb β hβm hβ_cb
  obtain ⟨hFa_pt, _, _⟩ := hFa β hβ_Fa ν hνI
  obtain ⟨hμa_14, hhp_pt⟩ := hhp β hβ_hp ν hνI
  obtain ⟨_, _, _, _, _, _, hhc_sup, _, hhc_wt⟩ := hhc β hβ_hc ν hνI
  obtain ⟨hyZ, hyG⟩ := hZ β hβ_Z ν hνI
  have hAsm := hasm β hβ_asm ν hνI _ hyZ hyG
  have ha0 : 0 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hAsm.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβ0 : 0 < β := hAsm.hβ
  have hPβ : β ≤ P := by
    have h1 : -(4 * β) ≤ P - β * a := (abs_le.mp hAsm.hPβ).1
    nlinarith only [h1, ha800, hβ0]
  -- Pointwise bound `|refFaU| + |refFaV| ≤ 60 * P * (1 + x)`
  have hFa_sum : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ 60 * P * (1 + x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hFa_pt x hx
    have hu : |refFaU ν β x| ≤ 30 * P * (1 + x) := by
      unfold refFaU profF'; simp only [hx, ↓reduceIte, abs_neg]; exact h1
    have hv : |refFaV ν β x| ≤ 30 * P * (1 + x) := by
      unfold refFaV profW'; simp only [hx, ↓reduceIte]
      have : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [this, abs_neg]; exact h2
    linarith only [hu, hv]
  -- Measurability of `refFaU`, `refFaV` on `Ioi 0`
  have hFaU_meas : AEStronglyMeasurable (refFaU ν β) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun x => -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) (Ioi 0) :=
      (continuousOn_id.mul (fun x hx => (hAsm.ode x (le_of_lt hx)).2.1.continuousAt.continuousWithinAt)).neg
    refine (hc.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp [refFaU, profF', hx0]
  have hFaV_meas : AEStronglyMeasurable (refFaV ν β) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) (Ioi 0) :=
      ((continuousOn_id.mul (fun x hx => (hAsm.ode x (le_of_lt hx)).2.2.2.continuousAt.continuousWithinAt)).neg).sub
        continuousOn_const
    refine (hc.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp [refFaV, profW', hx0]
  -- Useful lower bounds on `N_tot.eval a`
  have hNtot_ge_c : c_scale ≤ N_tot.eval a := by
    simp only [N_tot, PosPoly.eval_add, PosPoly.eval_const]
    linarith [(PosPoly.smulPos c_scale hcscale_pos (P_env.add (Npin.smulPos 150 (by norm_num)))).eval_nonneg ha0]
  have hM10 : 0 ≤ M1 := Real.sqrt_nonneg _
  have hnp0 : 0 ≤ Npin.eval a := Npin.eval_nonneg ha0
  have hNtot_ge_main : (C_env * (a + 1) ^ 28 + 150 * Npin.eval a) * (M1 + 1) ≤ N_tot.eval a := by
    simp only [N_tot, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
    have hPenv_eq : P_env.eval a = (C_env + 1) * (1 + a) ^ 28 := PosPoly.eval_oneAddPow _ _ 28 a
    have hPenv_ge : C_env * (a + 1) ^ 28 ≤ P_env.eval a := by
      rw [hPenv_eq, add_comm 1 a]
      have h28 : (0 : ℝ) ≤ (a + 1) ^ 28 := by positivity
      nlinarith only [h28]
    have hM1_le : M1 + 1 ≤ c_scale := le_max_left _ _
    have h1 : (C_env * (a + 1) ^ 28 + 150 * Npin.eval a) * (M1 + 1) ≤
        c_scale * (P_env.eval a + 150 * Npin.eval a) := by
      rw [mul_comm c_scale]
      exact mul_le_mul (by linarith only [hPenv_ge]) hM1_le (by linarith only [hM10])
        (add_nonneg (P_env.eval_nonneg ha0) (mul_nonneg (by norm_num) hnp0))
    linarith only [h1, hcscale_pos]
  have hNtot_ge_pin : Npin.eval a ≤ N_tot.eval a := by
    have h1 : Npin.eval a ≤ (C_env * (a + 1) ^ 28 + 150 * Npin.eval a) * (M1 + 1) := by
      have h28 : 0 ≤ (a + 1) ^ 28 := by positivity
      have hC28 : 0 ≤ C_env * (a + 1) ^ 28 := mul_nonneg hCenv0 h28
      nlinarith only [hM10, hnp0, hC28]
    exact h1.trans hNtot_ge_main
  -- Hot cut `x_hot = aR β + 20 * log P / P ≤ 3 / 2`
  set x_hot : ℝ := aR β (mZero canonK canonK' β ν) + 20 * Real.log P / P
  have hxhot_le : x_hot ≤ 3 / 2 := by
    have hlogβ : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hPβ
    have hcz : cutZ β ≤ 6 * Real.log P := by unfold cutZ; linarith
    have hc0 := innerC0_bounds
    have hlog_sm : 100 * Real.log P + 2 ≤ P / 2 := log_cut_small (by linarith)
    show 1 + (cutZ β - innerC0) / P + 20 * Real.log P / P ≤ 3 / 2
    have hnum : cutZ β - innerC0 + 20 * Real.log P ≤ P / 2 := by linarith
    have hdiv : (cutZ β - innerC0 + 20 * Real.log P) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith
    linarith [show (cutZ β - innerC0) / P + 20 * Real.log P / P =
      (cutZ β - innerC0 + 20 * Real.log P) / P by ring]
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · -- `(filteredprepv6:chivalues)` for `i ∈ centralModes`
    obtain ⟨hpin_c, hpin_y0⟩ := hpin_bd β hβm hβ_pin i hi
    obtain ⟨_, _, hphi_env, _, _, _, _⟩ := hcb_i i hi
    have hchi_env : ∀ x ≥ 0, |S.chiU i x| + |S.chiV i x| ≤
        (C_env * (a + 1) ^ 28 + 150 * Npin.eval a) * √(1 + x) := by
      intro x hx
      have hsq1 : (1 : ℝ) ≤ √(1 + x) := Real.one_le_sqrt.mpr (by linarith only [hx])
      have htri : |S.chiU i x| + |S.chiV i x| ≤
          (|S.phiU i x| + |S.phiV i x|) + |S.pinCoeff i| * (|refFaU ν β x| + |refFaV ν β x|) := by
        unfold FiveModeData.chiU FiveModeData.chiV
        have h1 := abs_sub (S.phiU i x) (S.pinCoeff i * refFaU ν β x)
        have h2 := abs_sub (S.phiV i x) (S.pinCoeff i * refFaV ν β x)
        rw [abs_mul] at h1 h2; linarith only [h1, h2]
      have hcFa : |S.pinCoeff i| * (|refFaU ν β x| + |refFaV ν β x|) ≤
          150 * Npin.eval a * √(1 + x) := by
        by_cases hxh : x_hot ≤ x
        · have hxh' : x ≥ aR β (mZero canonK canonK' β ν) +
              20 * 1 * Real.log (Pstar (mZero canonK canonK' β ν).2.2.2.1) /
                Pstar (mZero canonK canonK' β ν).2.2.2.1 := by
            rw [mul_one]; exact hxh
          obtain ⟨hf_h, hxf_h, hxw_h, _⟩ := hhp_pt x hxh'
          have hμa0 : 0 ≤ refMu ν β / a := div_nonneg hAsm.hμ.1.le (by linarith only [ha800])
          have hpow : (1 + x) ^ (refMu ν β / a) ≤ √(1 + x) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (hμa_14.trans (by norm_num))
          have hu_h : |refFaU ν β x| ≤ 5 * √(1 + x) := by
            unfold refFaU profF'; simp only [hx, ↓reduceIte, abs_neg]
            have h1 : 5 * P * (P ^ (-(1 : ℝ)) * (1 + x) ^ (refMu ν β / a)) =
                5 * (1 + x) ^ (refMu ν β / a) := by
              rw [Real.rpow_neg_one]; field_simp [hP0.ne']
            calc |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x|
                ≤ 5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := hxf_h
              _ ≤ 5 * P * (P ^ (-(1 : ℝ)) * (1 + x) ^ (refMu ν β / a)) :=
                  mul_le_mul_of_nonneg_left hf_h (by positivity)
              _ = 5 * (1 + x) ^ (refMu ν β / a) := h1
              _ ≤ 5 * √(1 + x) := by gcongr
          have hv_h : |refFaV ν β x| ≤ 5 * √(1 + x) := by
            unfold refFaV profW'; simp only [hx, ↓reduceIte]
            have hsub2 : |-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2| ≤
                |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| + 2 := by
              have h1 := abs_sub (-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)) 2
              rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; exact h1
            calc |-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2|
                ≤ 5 := by linarith only [hsub2, hxw_h]
              _ ≤ 5 * √(1 + x) := le_mul_of_one_le_right (by norm_num) hsq1
          have hc_le : |S.pinCoeff i| ≤ Npin.eval a :=
            hpin_c.trans (div_le_self (Npin.eval_nonneg ha0) hP1)
          calc |S.pinCoeff i| * (|refFaU ν β x| + |refFaV ν β x|)
              ≤ Npin.eval a * (10 * √(1 + x)) :=
                mul_le_mul hc_le (by linarith) (by positivity) (Npin.eval_nonneg ha0)
            _ ≤ 150 * Npin.eval a * √(1 + x) := by
                have : 0 ≤ Npin.eval a * √(1 + x) := mul_nonneg (Npin.eval_nonneg ha0) (Real.sqrt_nonneg _)
                linarith
        · push Not at hxh
          have hx32 : x ≤ 3 / 2 := hxh.le.trans hxhot_le
          have hFa_150 : |refFaU ν β x| + |refFaV ν β x| ≤ 150 * P := by
            have := hFa_sum x hx; nlinarith
          calc |S.pinCoeff i| * (|refFaU ν β x| + |refFaV ν β x|)
              ≤ (Npin.eval a / P) * (150 * P) :=
                mul_le_mul hpin_c hFa_150 (by positivity) (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
            _ = 150 * Npin.eval a := by field_simp [hP0.ne']
            _ ≤ 150 * Npin.eval a * √(1 + x) :=
                le_mul_of_one_le_right (by positivity) hsq1
      have hphi := hphi_env x hx
      linarith
    have hchiU_m : AEStronglyMeasurable (S.chiU i) (volume.restrict (Ioi 0)) := by
      have hc : ContinuousOn (S.phiU i) (Ioi 0) := by
        have h1 : ContinuousOn (fun x => (ouRep D.ha (S.phi i : H2Space a).1 x).re) (Ioi 0) :=
          (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha
            (mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).1,
              (Submodule.mem_prod.mp (S.phi i).2).1⟩)).1).mono Ioi_subset_Ici_self
        exact h1.congr fun x hx => by simp [FiveModeData.phiU, abs_of_pos (mem_Ioi.mp hx)]
      exact (hc.aestronglyMeasurable measurableSet_Ioi).sub (hFaU_meas.const_mul _)
    have hchiV_m : AEStronglyMeasurable (S.chiV i) (volume.restrict (Ioi 0)) := by
      have hc : ContinuousOn (S.phiV i) (Ioi 0) := by
        have h1 : ContinuousOn (fun x => (ouRep D.ha (S.phi i : H2Space a).2 x).re) (Ioi 0) :=
          (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha
            (mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).2,
              (Submodule.mem_prod.mp (S.phi i).2).2⟩)).1).mono Ioi_subset_Ici_self
        exact h1.congr fun x hx => by simp [FiveModeData.phiV, abs_of_pos (mem_Ioi.mp hx)]
      exact (hc.aestronglyMeasurable measurableSet_Ioi).sub (hFaV_meas.const_mul _)
    have htilde_chi := (xTildeNorm_sq_add_le_of_envelope (r := 1 / 2) ha1
      (by positivity : 0 ≤ C_env * (a + 1) ^ 28 + 150 * Npin.eval a) (by norm_num)
      hchiU_m hchiV_m (fun x hx => by simpa [Real.sqrt_eq_rpow] using hchi_env x hx)).2.2.1
    refine ⟨fun x hx => (hchi_env x hx).trans ?_, htilde_chi.trans ?_,
      hpin_y0.trans (div_le_div_of_nonneg_right hNtot_ge_pin hP0.le)⟩
    · have h1 : C_env * (a + 1) ^ 28 + 150 * Npin.eval a ≤ N_tot.eval a := by
        have hM1 : (1 : ℝ) ≤ M1 + 1 := by linarith
        exact (le_mul_of_one_le_right (by positivity) hM1).trans hNtot_ge_main
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    · exact (mul_le_mul_of_nonneg_left (by linarith : M1 ≤ M1 + 1) (by positivity)).trans hNtot_ge_main
  · -- Pointwise `|F_a| ≤ N(a) * P * (1 + x)`
    intro x hx
    have h60 : 60 ≤ N_tot.eval a := by
      have h1 : 60 ≤ 60 * (M2 + 1) := by nlinarith
      exact h1.trans ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNtot_ge_c)
    exact (hFa_sum x hx).trans (by gcongr)
  · -- `X̃` norm of `F_a`
    have htilde_Fa := (xTildeNorm_sq_add_le_of_envelope (r := 1) ha1
      (by positivity : 0 ≤ 60 * P) zero_le_one hFaU_meas hFaV_meas
      (fun x hx => by simpa [Real.rpow_one] using hFa_sum x hx)).2.2.1
    refine htilde_Fa.trans ?_
    have h60M : 60 * M2 ≤ N_tot.eval a := by
      have h1 : 60 * M2 ≤ 60 * (M2 + 1) := by linarith
      exact h1.trans ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNtot_ge_c)
    calc 60 * P * M2 = (60 * M2) * P := by ring
      _ ≤ N_tot.eval a * P := mul_le_mul_of_nonneg_right h60M hP0.le
  · -- `Y₀` norm of `F_a` from `HighCoeffStated.highv4_coefficients_family`
    unfold y0FnNorm
    have hsup_le : stripSupFn P C.M (refFaU ν β) (refFaV ν β) ≤ C_hc * P := by
      unfold stripSupFn
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hu, hv⟩ := hhc_sup x hx.1 hx.2
      exact max_le (by unfold refFaU profF'; simp only [hx.1, ↓reduceIte]; exact hu)
        (by unfold refFaV profW'; simp only [hx.1, ↓reduceIte]; exact hv)
    have hwt_le : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * refFaU ν β x) ≤ C_hc * P := by
      unfold xNorm
      have hcongr : ∫ x in Ioi (0 : ℝ), (√(E x) * refFaU ν β x) ^ 2 * gw a x =
          ∫ x in Ioi (0 : ℝ), (√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
            -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) ^ 2 * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          have hx0 : 0 < x := hx
          simp [E, profEvalE, profW, refFaU, profF', abs_of_pos hx0, hx0.le]
      rw [hcongr]
      exact hhc_wt
    have h2Chc : 2 * C_hc ≤ N_tot.eval a := by
      have h1 : 2 * C_hc ≤ 2 * C_hc + 1 := by linarith
      exact h1.trans ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hNtot_ge_c)
    calc stripSupFn P C.M (refFaU ν β) (refFaV ν β) +
          a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * refFaU ν β x)
        ≤ C_hc * P + C_hc * P := add_le_add hsup_le hwt_le
      _ = (2 * C_hc) * P := by ring
      _ ≤ N_tot.eval a * P := mul_le_mul_of_nonneg_right h2Chc hP0.le

/-! ### 5. #18 Proposition `filteredprepv6:compatibility` (`filteredprepv6_compatibility_statement''`) -/

/-- **Repaired Proposition `filteredprepv6:compatibility` (paper line 24813, instantaneous).**
Repairs `filteredprepv6_compatibility_statement'` by adding the minimal regularity hypotheses
`MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a)` and `MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a)`
(so `R10.toLpOU` is genuinely linear on `V + b F_a` and `pinFnAt` is genuinely integrable on the
pin support — without `MemLp`, `R10.toLpOU` returns junk `0` and `q_i = ψ_i(V) + b d_i` is
provably false!), plus `BddAbove ((fun x => max |Vu x| |Vv x|) '' stripSet P C.M)` inside the
`stripSupFn` clause (so `sSup` is a genuine upper bound). -/
def filteredprepv6_compatibility_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      |S.deltaG - 1| ≤ N.eval a * μ ∧
      |S.deltaG|⁻¹ ≤ 2 ∧
      ∀ (y : ChartState) (F T : ℝ → ℝ → ℝ) (hβy : βmin ≤ y.β),
        y.β = β →
        let Vu := y.cutVu ν ρ χ F
        let Vv := y.cutVv ν ρ χ T
        let Sy := PF.five y.β hβy
        MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) →
        (y.gaugeG PF ρ χ F T hβy = 0 ↔
          y.b = (y.k + Sy.sigmaFn Vu Vv) / Sy.deltaG) ∧
        (∀ i ∈ centralModes,
          y.modeQ PF ρ χ F T hβy i =
            Sy.psiFn i Vu Vv + y.b * Sy.psiFn i (refFaU ν y.β) (refFaV ν y.β)) ∧
        (∀ (M₀ Nr : PosPoly),
          x2Norm a Vu Vv ≤ Nr.eval a * P * deltaScale M₀ ρ a β →
          y.gaugeG PF ρ χ F T hβy = 0 →
          |y.b| ≤ 2 * (|y.k| + N.eval a * Nr.eval a * deltaScale M₀ ρ a β) ∧
          |y.k| ≤ |y.b| + N.eval a * (Nr.eval a + μ * |y.b|) * deltaScale M₀ ρ a β +
            N.eval a * μ * |y.b|) ∧
        (y.gaugeG PF ρ χ F T hβy = 0 →
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β (y.filtWu PF ρ χ F T hβy)
            (y.filtWv PF ρ χ F T hβy) ∧
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β Vu Vv ∧
          (∀ (Δ : ℝ), BddAbove ((fun x => max |Vu x| |Vv x|) '' stripSet P C.M) →
            stripSupFn P C.M Vu Vv ≤ Δ →
            |y.phik PF ρ χ F T hβy| ≤ N.eval a * Δ) ∧
          (y.k = pinFnAt wPin ν β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) ↔
            pinFnAt wPin ν β Vu Vv = 0))

set_option maxHeartbeats 2400000 in
/-- **#18 Proposition `filteredprepv6:compatibility` (paper line 24813)**:
proved from `Need.centralpinv4_theorem PF C.M` + `fiveMode_identify_central` +
`HighCoeffStated.highv4_coefficients_family` + `GramCompatibility`. -/
theorem filteredprepv6_compatibility_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hpin : Need.centralpinv4_theorem PF C.M) :
    filteredprepv6_compatibility_statement'' PF ρ C χ := by
  intro _hχ
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Npin, β_pin, hβpin_m, hpin_bd⟩ := hpin
  obtain ⟨_, _, _, _, _, KN, Kw, _, K_pin, _, _, _, _, _, _, hKN0, hKw0, _, hKpin0, β_id, hβid_m, hid⟩ :=
    fiveMode_identify_central PF (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨C_hc, hChc0, hhc_eps⟩ := highv4_coefficients_family canonColdFamily
    PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2 C.hM_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨β_st, hst⟩ := steady_profile_family canonColdFamily
  -- Build a single `PosPoly` `N_tot` dominating all compatibility constants
  set c_delta : ℝ := 2 * K_pin + 1
  have hcd_pos : 0 < c_delta := by positivity
  set c_sig : ℝ := Kw + KN + 1
  have hcs_pos : 0 < c_sig := by positivity
  set N_delta : PosPoly := Npin.mul (PosPoly.oneAddPow c_delta hcd_pos 20)
  set N_sig : PosPoly := Npin.mul (PosPoly.oneAddPow c_sig hcs_pos 19)
  set N_tot : PosPoly := (N_delta.add N_sig).add (PosPoly.const (C_hc + 1) (by positivity))
  -- Threshold ensuring `N_delta.eval a * μ ≤ 1 / 2`
  set cN : ℝ := (∑ k ∈ Finset.range (N_delta.deg + 1), N_delta.coeff k) + 1
  have hcN_pos : 0 < cN := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (N_delta.deg + 1), N_delta.coeff k :=
      Finset.sum_nonneg fun k _ => N_delta.nonneg k
    linarith
  have hN_le : ∀ x : ℝ, 0 ≤ x → N_delta.eval x ≤ cN * (1 + x) ^ N_delta.deg := fun x hx => by
    unfold PosPoly.eval
    calc ∑ k ∈ Finset.range (N_delta.deg + 1), N_delta.coeff k * x ^ k
        ≤ ∑ k ∈ Finset.range (N_delta.deg + 1), N_delta.coeff k * (1 + x) ^ N_delta.deg :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ hx (by linarith) k).trans
              (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
            (N_delta.nonneg k)
      _ = (∑ k ∈ Finset.range (N_delta.deg + 1), N_delta.coeff k) * (1 + x) ^ N_delta.deg :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ cN * (1 + x) ^ N_delta.deg :=
          mul_le_mul_of_nonneg_right (by simp only [cN]; linarith) (pow_nonneg (by linarith) _)
  obtain ⟨a_sm, ha_sm⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (2 * cN * 10 ^ 5) (1 / 3) (N_delta.deg + 6) (by norm_num))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max a_sm 800))
  set βstar : ℝ := max (max (max β_pin β_id) (max β_hc β_st)) β_a
  refine ⟨N_tot, βstar,
    le_trans hβpin_m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun β hβm hβs => ?_⟩
  have hβ_pin : β_pin ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_id : β_id ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_hc : β_hc ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_st : β_st ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_a : β_a ≤ β := le_trans (le_max_right _ _) hβs
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  obtain ⟨Ps, ha800, hP0, hPs0, _, hμ0, _, _, _, _, hDirD,
    _, _, _, _, _, _, _, _, _, hψwk_n, hψamp_n, hS_psi_row, _, _, _⟩ := hid β hβm hβ_id
  obtain ⟨_, _, _, hden_ne, _, hpin_bd_hc, _, _, _⟩ := hhc β hβ_hc ν hνI
  have hSteady := hst β hβ_st ν hνI
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a + 1 := by linarith
  have hβ1 : 1 < β := lt_of_lt_of_le PF.hβmin hβm
  -- Step 1: `|S.deltaG - 1| ≤ N_delta.eval a * μ ≤ 1 / 2` and `|S.deltaG|⁻¹ ≤ 2`
  have hcd_sum : |S.pinCoeff .weak| * |S.psiFn .weak (refFaU ν β) (refFaV ν β)| +
      |S.pinCoeff .amp| * |S.psiFn .amp (refFaU ν β) (refFaV ν β)| ≤ N_delta.eval a * μ := by
    have hterm : ∀ i ∈ centralModes,
        |S.pinCoeff i| * |S.psiFn i (refFaU ν β) (refFaV ν β)| ≤
          Npin.eval a * K_pin * (a + 1) ^ 20 * μ := by
      intro i hi
      have hc := (hpin_bd β hβm hβ_pin i hi).1
      have hd : |S.psiFn i (refFaU ν β) (refFaV ν β)| ≤ K_pin * (a + 1) ^ 20 * μ * P := by
        have h1 : |S.psiFn i (refFaU ν β) (refFaV ν β)| ≤ ‖S.psi i (refColAt ν β a)‖ :=
          Complex.abs_re_le_norm _
        exact h1.trans (hS_psi_row i hi).2
      calc |S.pinCoeff i| * |S.psiFn i (refFaU ν β) (refFaV ν β)|
          ≤ (Npin.eval a / P) * (K_pin * (a + 1) ^ 20 * μ * P) :=
            mul_le_mul hc hd (abs_nonneg _) (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
        _ = Npin.eval a * K_pin * (a + 1) ^ 20 * μ := by
            rw [div_mul_eq_mul_div, show Npin.eval a * (K_pin * (a + 1) ^ 20 * μ * P) =
              (Npin.eval a * K_pin * (a + 1) ^ 20 * μ) * P by ring, mul_div_cancel_right₀ _ hP0.ne']
    have h1 := hterm .weak (by simp [centralModes])
    have h2 := hterm .amp (by simp [centralModes])
    have hNd_eq : N_delta.eval a = Npin.eval a * ((2 * K_pin + 1) * (1 + a) ^ 20) := by
      simp only [N_delta, PosPoly.eval_mul, PosPoly.eval_oneAddPow, c_delta]
    rw [hNd_eq, add_comm 1 a]
    have : 0 ≤ Npin.eval a * (a + 1) ^ 20 * μ := by positivity [Npin.eval_nonneg ha0]
    linarith
  have hNd_small : N_delta.eval a * μ ≤ 1 / 2 := by
    have ha_ge : max a_sm 800 ≤ a := hβa β hβ_a
    have h1 := ha_sm a (le_trans (le_max_left _ _) ha_ge)
    have hN1 := hN_le a ha0
    have hμ_bd : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := hDirD.hμ.2
    have hPsl : 160801 ≤ Ps := P_large hDirD.ha hDirD.hPa.1
    have hPs1 : 1 ≤ Ps := by linarith
    have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
    have hPs_neg : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith)
    have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
    have hprod : 2 * N_delta.eval a * (10 ^ 5 * a ^ 6) ≤ Ps := by
      calc 2 * N_delta.eval a * (10 ^ 5 * a ^ 6)
          ≤ 2 * (cN * (1 + a) ^ N_delta.deg) * (10 ^ 5 * (1 + a) ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN1 (by norm_num))
              (mul_le_mul_of_nonneg_left ha6 (by norm_num)) (by positivity) (by positivity)
        _ = 2 * cN * 10 ^ 5 * (1 + a) ^ (N_delta.deg + 6) := by rw [pow_add]; ring
        _ = 2 * cN * 10 ^ 5 * (a + 1) ^ (N_delta.deg + 6) := by rw [add_comm 1 a]
        _ ≤ Real.exp (1 / 3 * a) := h1
        _ = Real.exp (a / 3) := by congr 1; ring
        _ ≤ Ps := hDirD.hPa.1
    have h2 : N_delta.eval a * μ ≤ N_delta.eval a * (10 ^ 5 * a ^ 6 * Ps⁻¹) :=
      mul_le_mul_of_nonneg_left (hμ_bd.trans (mul_le_mul_of_nonneg_left hPs_neg (by positivity)))
        (N_delta.eval_nonneg ha0)
    have h3 : N_delta.eval a * (10 ^ 5 * a ^ 6 * Ps⁻¹) ≤ 1 / 2 := by
      rw [show N_delta.eval a * (10 ^ 5 * a ^ 6 * Ps⁻¹) = N_delta.eval a * (10 ^ 5 * a ^ 6) / Ps by ring,
        div_le_iff₀ hPs0]
      linarith
    exact h2.trans h3
  have hdelta_compat : |S.deltaG - 1| ≤ N_delta.eval a * μ ∧ |S.deltaG|⁻¹ ≤ 2 := by
    have h := compat_delta centralModes S.pinCoeff (fun i => S.psiFn i (refFaU ν β) (refFaV ν β))
      (ε := N_delta.eval a * μ)
      (by
        have hsum_eq : ∑ i ∈ centralModes, |S.pinCoeff i| * |S.psiFn i (refFaU ν β) (refFaV ν β)| =
            |S.pinCoeff .weak| * |S.psiFn .weak (refFaU ν β) (refFaV ν β)| +
            |S.pinCoeff .amp| * |S.psiFn .amp (refFaU ν β) (refFaV ν β)| := by
          simp [centralModes]
        rw [hsum_eq]; exact hcd_sum) hNd_small
    have hEq : S.deltaG = 1 - ∑ i ∈ centralModes, S.pinCoeff i * S.psiFn i (refFaU ν β) (refFaV ν β) := by
      unfold FiveModeData.deltaG FiveModeData.sigmaFn
      simp [centralModes]
    rw [hEq]; exact h
  have hdelta_ne : S.deltaG ≠ 0 := by
    intro h0
    have h1 := hdelta_compat.1
    rw [h0, zero_sub, abs_neg, abs_one] at h1
    linarith
  have hNd_le_Ntot : N_delta.eval a ≤ N_tot.eval a := by
    simp only [N_tot, PosPoly.eval_add, PosPoly.eval_const]
    linarith [N_sig.eval_nonneg ha0, hChc0]
  have hNs_le_Ntot : N_sig.eval a ≤ N_tot.eval a := by
    simp only [N_tot, PosPoly.eval_add, PosPoly.eval_const]
    linarith [N_delta.eval_nonneg ha0, hChc0]
  have hChc_le_Ntot : C_hc ≤ N_tot.eval a := by
    simp only [N_tot, PosPoly.eval_add, PosPoly.eval_const]
    linarith [N_delta.eval_nonneg ha0, N_sig.eval_nonneg ha0]
  -- `MemLp` of `refFaU`, `refFaV` and `pinNormDenom ≠ 0`
  obtain ⟨hFaU_lp, hFaV_lp, _⟩ := refColAt_eq_steady D.ha hSteady rfl
  have hden_ne' : R10.pinNormDenom wPin P (profW' ν β) ≠ 0 := by
    have heq : R10.pinNormDenom wPin P (profW' ν β) =
        pinRaw wPin P (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
      unfold R10.pinNormDenom pinRaw
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      simp [profW', hx0.le]
    rw [heq]; exact hden_ne
  have hpin_Fa_one : pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) = 1 := by
    unfold pinFnAt R10.pinNormDenom refFaV
    exact div_self hden_ne'
  refine ⟨hdelta_compat.1.trans (mul_le_mul_of_nonneg_right hNd_le_Ntot hμ0.le),
    hdelta_compat.2, fun y F T hβy hyβ => ?_⟩
  subst hyβ
  intro hVu_lp hVv_lp
  set Vu := y.cutVu ν ρ χ F
  set Vv := y.cutVv ν ρ χ T
  -- Step 2: Exact row identity `q_i = ψ_i(V) + b d_i` via `toLpOU_add_smul`
  have hmodeQ_eq : ∀ i ∈ centralModes,
      y.modeQ PF ρ χ F T hβy i = S.psiFn i Vu Vv + y.b * S.psiFn i (refFaU ν y.β) (refFaV ν y.β) := by
    intro i _
    unfold ChartState.modeQ FiveModeData.psiFn ChartState.augUu ChartState.augUv
    rw [toLpOU_add_smul y.b hVu_lp hFaU_lp, toLpOU_add_smul y.b hVv_lp hFaV_lp]
    have hpair : (R10.toLpOU a (fun x => (Vu x : ℂ)) + (y.b : ℂ) • R10.toLpOU a (fun x => (refFaU ν y.β x : ℂ)),
        R10.toLpOU a (fun x => (Vv x : ℂ)) + (y.b : ℂ) • R10.toLpOU a (fun x => (refFaV ν y.β x : ℂ))) =
        (R10.toLpOU a (fun x => (Vu x : ℂ)), R10.toLpOU a (fun x => (Vv x : ℂ))) +
        (y.b : ℂ) • (R10.toLpOU a (fun x => (refFaU ν y.β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν y.β x : ℂ))) := rfl
    rw [hpair, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Exact `sigmaFn` additivity on `U = V + b F_a`
  have hsigmaU : S.sigmaFn (y.augUu ν ρ χ F) (y.augUv ν ρ χ T) =
      S.sigmaFn Vu Vv + y.b * S.sigmaFn (refFaU ν y.β) (refFaV ν y.β) := by
    unfold FiveModeData.sigmaFn
    have hw := hmodeQ_eq .weak (by simp [centralModes])
    have ha' := hmodeQ_eq .amp (by simp [centralModes])
    unfold ChartState.modeQ at hw ha'
    rw [hw, ha']
    ring
  -- Step 3: Exact Gram equivalence `G(y) = 0 ↔ b = (k + σ V) / δ_G`
  have hgram_iff : y.gaugeG PF ρ χ F T hβy = 0 ↔ y.b = (y.k + S.sigmaFn Vu Vv) / S.deltaG := by
    unfold ChartState.gaugeG
    rw [hsigmaU, eq_div_iff hdelta_ne]
    unfold FiveModeData.deltaG
    constructor <;> intro h <;> linarith
  -- Step 4: Two-way `(b, k)` bounds under `x2Norm a Vu Vv ≤ Nr(a) P Δ`
  have hbk_bounds : ∀ (M₀ Nr : PosPoly),
      x2Norm a Vu Vv ≤ Nr.eval a * P * deltaScale M₀ ρ a y.β →
      y.gaugeG PF ρ χ F T hβy = 0 →
      |y.b| ≤ 2 * (|y.k| + N_tot.eval a * Nr.eval a * deltaScale M₀ ρ a y.β) ∧
      |y.k| ≤ |y.b| + N_tot.eval a * (Nr.eval a + μ * |y.b|) * deltaScale M₀ ρ a y.β +
        N_tot.eval a * μ * |y.b| := by
    intro M₀ Nr hx2 hg0
    have hΔ0 : 0 ≤ deltaScale M₀ ρ a y.β := by
      unfold deltaScale
      exact mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg (by linarith) _)
    have hσV : |S.sigmaFn Vu Vv| ≤ N_sig.eval a * Nr.eval a * deltaScale M₀ ρ a y.β := by
      have hV_norm : ‖(R10.toLpOU a (fun x => (Vu x : ℂ)), R10.toLpOU a (fun x => (Vv x : ℂ)))‖ ≤
          x2Norm a Vu Vv := norm_prod_toLpOU_le_x2Norm hVu_lp hVv_lp
      have hψ_w : |S.psiFn .weak Vu Vv| ≤ Kw * (a + 1) ^ 19 * x2Norm a Vu Vv := by
        have h1 : |S.psiFn .weak Vu Vv| ≤ ‖S.psi .weak‖ * x2Norm a Vu Vv :=
          (Complex.abs_re_le_norm _).trans
            (((S.psi .weak).le_opNorm _).trans (mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _)))
        have hp : (a + 1) ^ 18 ≤ (a + 1) ^ 19 := pow_le_pow_right₀ ha1 (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (hψwk_n.trans (mul_le_mul_of_nonneg_left hp hKw0)) (x2Norm_nonneg _ _ _))
      have hψ_a : |S.psiFn .amp Vu Vv| ≤ KN * (a + 1) ^ 19 * x2Norm a Vu Vv := by
        have h1 : |S.psiFn .amp Vu Vv| ≤ ‖S.psi .amp‖ * x2Norm a Vu Vv :=
          (Complex.abs_re_le_norm _).trans
            (((S.psi .amp).le_opNorm _).trans (mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _)))
        exact h1.trans (mul_le_mul_of_nonneg_right hψamp_n (x2Norm_nonneg _ _ _))
      have hcw := (hpin_bd y.β hβm hβ_pin .weak (by simp [centralModes])).1
      have hca := (hpin_bd y.β hβm hβ_pin .amp (by simp [centralModes])).1
      have htri : |S.sigmaFn Vu Vv| ≤
          |S.pinCoeff .weak| * |S.psiFn .weak Vu Vv| + |S.pinCoeff .amp| * |S.psiFn .amp Vu Vv| := by
        unfold FiveModeData.sigmaFn
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have h1 : |S.sigmaFn Vu Vv| ≤ (Npin.eval a / P) * ((Kw + KN) * (a + 1) ^ 19 * x2Norm a Vu Vv) := by
        have h1w := mul_le_mul hcw hψ_w (abs_nonneg _) (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
        have h1a := mul_le_mul hca hψ_a (abs_nonneg _) (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
        linarith
      have h2 : (Npin.eval a / P) * ((Kw + KN) * (a + 1) ^ 19 * x2Norm a Vu Vv) ≤
          (Npin.eval a / P) * ((Kw + KN) * (a + 1) ^ 19 * (Nr.eval a * P * deltaScale M₀ ρ a y.β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (by positivity))
          (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
      have h3 : (Npin.eval a / P) * ((Kw + KN) * (a + 1) ^ 19 * (Nr.eval a * P * deltaScale M₀ ρ a y.β)) =
          Npin.eval a * ((Kw + KN) * (a + 1) ^ 19) * Nr.eval a * deltaScale M₀ ρ a y.β := by
        rw [div_mul_eq_mul_div, show Npin.eval a * ((Kw + KN) * (a + 1) ^ 19 * (Nr.eval a * P * deltaScale M₀ ρ a y.β)) =
          (Npin.eval a * ((Kw + KN) * (a + 1) ^ 19) * Nr.eval a * deltaScale M₀ ρ a y.β) * P by ring,
          mul_div_cancel_right₀ _ hP0.ne']
      have h4 : Npin.eval a * ((Kw + KN) * (a + 1) ^ 19) ≤ N_sig.eval a := by
        simp only [N_sig, PosPoly.eval_mul, PosPoly.eval_oneAddPow, c_sig]
        rw [add_comm 1 a]
        have : 0 ≤ Npin.eval a := Npin.eval_nonneg ha0
        have : 0 ≤ (a + 1) ^ 19 := by positivity
        nlinarith
      exact (h1.trans (h2.trans_eq h3)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Nr.eval_nonneg ha0)) hΔ0)
    have hσV_tot : |S.sigmaFn Vu Vv| ≤ N_tot.eval a * Nr.eval a * deltaScale M₀ ρ a y.β :=
      hσV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNs_le_Ntot (Nr.eval_nonneg ha0)) hΔ0)
    refine ⟨?_, ?_⟩
    · have hb := compat_b_bound (hgram_iff.mp hg0) hdelta_compat.2
      linarith
    · have hk_eq : y.k = y.b - S.sigmaFn Vu Vv - y.b * (1 - S.deltaG) := by
        unfold ChartState.gaugeG at hg0
        rw [hsigmaU] at hg0
        unfold FiveModeData.deltaG
        linarith
      have h1 : |y.k| ≤ |y.b| + |S.sigmaFn Vu Vv| + |y.b| * |S.deltaG - 1| := by
        rw [hk_eq]
        have a1 := abs_sub (y.b - S.sigmaFn Vu Vv) (y.b * (1 - S.deltaG))
        have a2 := abs_sub y.b (S.sigmaFn Vu Vv)
        rw [abs_mul, abs_sub_comm 1 S.deltaG] at a1
        linarith
      have h2 : |y.b| * |S.deltaG - 1| ≤ N_tot.eval a * μ * |y.b| := by
        have := mul_le_mul_of_nonneg_left
          (hdelta_compat.1.trans (mul_le_mul_of_nonneg_right hNd_le_Ntot hμ0.le)) (abs_nonneg y.b)
        linarith
      have h3 : 0 ≤ N_tot.eval a * (μ * |y.b|) * deltaScale M₀ ρ a y.β :=
        mul_nonneg (mul_nonneg (N_tot.eval_nonneg ha0) (mul_nonneg hμ0.le (abs_nonneg _))) hΔ0
      linarith
  -- Step 5: Exact filter identities under `G(y) = 0`
  have hfilter : y.gaugeG PF ρ χ F T hβy = 0 →
      y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν y.β (y.filtWu PF ρ χ F T hβy)
        (y.filtWv PF ρ χ F T hβy) ∧
      y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν y.β Vu Vv ∧
      (∀ (Δ : ℝ), BddAbove ((fun x => max |Vu x| |Vv x|) '' stripSet P C.M) →
        stripSupFn P C.M Vu Vv ≤ Δ →
        |y.phik PF ρ χ F T hβy| ≤ N_tot.eval a * Δ) ∧
      (y.k = pinFnAt wPin ν y.β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) ↔
        pinFnAt wPin ν y.β Vu Vv = 0) := by
    intro hg0
    -- Integrability of `Vv`, `refFaV`, `phiV .weak`, `phiV .amp` against the pin weight
    have hi_Vv := integrableOn_pin_of_memLp hP0 PF.hwPin.1.continuous PF.hwPin.2.1 hVv_lp
    have hi_Fa := integrableOn_pin_of_memLp hP0 PF.hwPin.1.continuous PF.hwPin.2.1 hFaV_lp
    have hi_wk := integrableOn_pin_of_memLp hP0 PF.hwPin.1.continuous PF.hwPin.2.1 (memLp_phiUV S .weak).2
    have hi_amp := integrableOn_pin_of_memLp hP0 PF.hwPin.1.continuous PF.hwPin.2.1 (memLp_phiUV S .amp).2
    -- Compute `pinFnAt (remRu) (remRv)` and `pinFnAt (filtWu) (filtWv)` directly
    set qw := y.modeQ PF ρ χ F T hβy .weak
    set qa := y.modeQ PF ρ χ F T hβy .amp
    have hbk_eq : y.b - qw * S.pinCoeff .weak - qa * S.pinCoeff .amp = y.k := by
      unfold ChartState.gaugeG FiveModeData.sigmaFn at hg0
      change y.b - y.k - (S.pinCoeff .weak * qw + S.pinCoeff .amp * qa) = 0 at hg0
      linarith
    have hpin_rem : pinFnAt wPin ν y.β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) =
        pinFnAt wPin ν y.β Vu Vv + y.k := by
      unfold pinFnAt ChartState.remRv ChartState.augUv
      have h1 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * (Vv x + y.b * refFaV ν y.β x)) (Ioi 0) :=
        (hi_Vv.add (hi_Fa.const_mul y.b)).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
      have h2 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * (qw * S.phiV .weak x)) (Ioi 0) :=
        (hi_wk.const_mul qw).congr (ae_of_all _ fun x => by ring)
      have h3 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * (qa * S.phiV .amp x)) (Ioi 0) :=
        (hi_amp.const_mul qa).congr (ae_of_all _ fun x => by ring)
      have h4 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) *
          (Vv x + y.b * refFaV ν y.β x - qw * S.phiV .weak x)) (Ioi 0) :=
        (h1.sub h2).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
      have hraw : pinRaw wPin P (fun x => Vv x + y.b * refFaV ν y.β x -
          qw * S.phiV .weak x - qa * S.phiV .amp x) =
          pinRaw wPin P Vv + y.b * pinRaw wPin P (refFaV ν y.β) -
            qw * pinRaw wPin P (S.phiV .weak) - qa * pinRaw wPin P (S.phiV .amp) := by
        rw [pinRaw_sub h4 h3, pinRaw_sub h1 h2,
          pinRaw_add hi_Vv ((hi_Fa.const_mul y.b).congr (ae_of_all _ fun x => by ring)),
          pinRaw_const_mul, pinRaw_const_mul, pinRaw_const_mul]
      change pinRaw wPin P (fun x => Vv x + y.b * refFaV ν y.β x -
        qw * S.phiV .weak x - qa * S.phiV .amp x) / R10.pinNormDenom wPin P (profW' ν y.β) =
        pinRaw wPin P Vv / R10.pinNormDenom wPin P (profW' ν y.β) + y.k
      rw [hraw]
      have hc_w : pinRaw wPin P (S.phiV .weak) / R10.pinNormDenom wPin P (profW' ν y.β) = S.pinCoeff .weak :=
        (pinCoeff_eq_pinFnAt S .weak).symm
      have hc_a : pinRaw wPin P (S.phiV .amp) / R10.pinNormDenom wPin P (profW' ν y.β) = S.pinCoeff .amp :=
        (pinCoeff_eq_pinFnAt S .amp).symm
      have hFa1 : pinRaw wPin P (refFaV ν y.β) / R10.pinNormDenom wPin P (profW' ν y.β) = 1 :=
        hpin_Fa_one
      calc (pinRaw wPin P Vv + y.b * pinRaw wPin P (refFaV ν y.β) -
              qw * pinRaw wPin P (S.phiV .weak) - qa * pinRaw wPin P (S.phiV .amp)) /
            R10.pinNormDenom wPin P (profW' ν y.β)
          = pinRaw wPin P Vv / R10.pinNormDenom wPin P (profW' ν y.β) +
              y.b * (pinRaw wPin P (refFaV ν y.β) / R10.pinNormDenom wPin P (profW' ν y.β)) -
              qw * (pinRaw wPin P (S.phiV .weak) / R10.pinNormDenom wPin P (profW' ν y.β)) -
              qa * (pinRaw wPin P (S.phiV .amp) / R10.pinNormDenom wPin P (profW' ν y.β)) := by ring
        _ = pinRaw wPin P Vv / R10.pinNormDenom wPin P (profW' ν y.β) +
              (y.b - qw * S.pinCoeff .weak - qa * S.pinCoeff .amp) := by rw [hFa1, hc_w, hc_a]; ring
        _ = pinRaw wPin P Vv / R10.pinNormDenom wPin P (profW' ν y.β) + y.k := by rw [hbk_eq]
    have hpin_filt : pinFnAt wPin ν y.β (y.filtWu PF ρ χ F T hβy) (y.filtWv PF ρ χ F T hβy) =
        pinFnAt wPin ν y.β Vu Vv := by
      unfold ChartState.filtWv
      have hi_rem : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * y.remRv PF ρ χ F T hβy x) (Ioi 0) := by
        unfold ChartState.remRv ChartState.augUv
        exact (((hi_Vv.add (hi_Fa.const_mul y.b)).sub (hi_wk.const_mul qw)).sub (hi_amp.const_mul qa)).congr
          (ae_of_all _ fun x => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hi_kFa : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * (y.k * refFaV ν y.β x)) (Ioi 0) :=
        (hi_Fa.const_mul y.k).congr (ae_of_all _ fun x => by ring)
      unfold pinFnAt
      rw [pinRaw_sub hi_rem hi_kFa, pinRaw_const_mul]
      calc (pinRaw wPin P (y.remRv PF ρ χ F T hβy) - y.k * pinRaw wPin P (refFaV ν y.β)) /
            R10.pinNormDenom wPin P (profW' ν y.β)
          = pinFnAt wPin ν y.β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) -
              y.k * pinFnAt wPin ν y.β (refFaU ν y.β) (refFaV ν y.β) := by
            unfold pinFnAt; ring
        _ = pinFnAt wPin ν y.β Vu Vv + y.k - y.k * 1 := by rw [hpin_rem, hpin_Fa_one]
        _ = pinFnAt wPin ν y.β Vu Vv := by ring
    have hphik_V : y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν y.β Vu Vv := by
      unfold ChartState.phik
      rw [hpin_rem]
      change P * (pinFnAt wPin ν y.β Vu Vv + y.k - y.k) = _
      ring
    refine ⟨by rw [hphik_V, hpin_filt], hphik_V, ?_, ?_⟩
    · intro Δ hbdd hsup
      rw [hphik_V, abs_mul, abs_of_pos hP0]
      have hVv_le : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ C.M * Real.log P → |Vv x| ≤ Δ := by
        intro x hx0 hη
        have hmem : x ∈ stripSet P C.M := ⟨hx0, hη⟩
        have hle : max |Vu x| |Vv x| ≤ stripSupFn P C.M Vu Vv :=
          le_csSup hbdd ⟨x, hmem, rfl⟩
        exact le_trans (le_max_right _ _) (hle.trans hsup)
      have hbd := hpin_bd_hc Vv Δ hVv_le
      have hpin_eq : pinFnAt wPin ν y.β Vu Vv =
          pinRaw wPin P Vv / pinRaw wPin P (fun x => -(x * asmW' canonK canonK' y.β ν
            (mZero canonK canonK' y.β ν) x) - 2) := by
        unfold pinFnAt R10.pinNormDenom
        congr 1; unfold pinRaw; congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          have hx0 : 0 < x := hx
          simp only [P, profW', hx0.le, ↓reduceIte]
      rw [hpin_eq]
      have hΔ0 : 0 ≤ Δ := (stripSupFn_nonneg P C.M Vu Vv).trans hsup
      calc P * |pinRaw wPin P Vv / pinRaw wPin P (fun x =>
              -(x * asmW' canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x) - 2)|
          ≤ P * (C_hc * Δ / P) := mul_le_mul_of_nonneg_left hbd hP0.le
        _ = C_hc * Δ := by rw [← mul_div_assoc, mul_comm P, mul_div_cancel_right₀ _ hP0.ne']
        _ ≤ N_tot.eval a * Δ := mul_le_mul_of_nonneg_right hChc_le_Ntot hΔ0
    · rw [hpin_rem]
      constructor <;> intro h <;> linarith
  exact ⟨hgram_iff, hmodeQ_eq, hbk_bounds, hfilter⟩

end ThermoBlowup.Dyn.VI

