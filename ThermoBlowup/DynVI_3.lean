/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track EVI — Part 3: Lemma `filteredprepv6:pinned` (#13),
Lemma `filteredprepv6:rawreserve` (#15), and Theorem `filteredprepv6:theorem` (#16)

This file delivers in namespace `ThermoBlowup.Dyn.VI`:
1. **#13 Lemma `filteredprepv6:pinned`**:
   - Literal Part IV hypothesis `Need.centralpinv4_theorem_all PF` (`∀ M ≥ 1, centralpinv4_theorem PF M`,
     matching paper Theorem `centralpinv4:theorem` line 17359: "For each fixed `M`").
   - Repaired statement `filteredprepv6_pinned_statement'' PF C`: adds the explicit hot-cut width
     compatibility `22 + 220 * (C.H + 10) ≤ C.Kin` (matching paper line 24436: "For a sufficiently
     wide fixed hot cut `K`").
   - Proof `filteredprepv6_pinned_of : Need.centralpinv4_theorem_all PF → filteredprepv6_pinned_statement'' PF C`,
     and existential-cut corollary `filteredprepv6_pinned_exists_cut`.
2. **#15 Lemma `filteredprepv6:rawreserve`**:
   - Proved **verbatim** for `filteredprepv6_rawreserve_statement' PF ρ C χ` with ZERO `Need.*`
     and ZERO cross-track hypotheses (`filteredprepv6_rawreserve_of`), observing that
     `ChartCtx.denom_pos` + `calWdot_pos` automatically forces `2 ≤ ρ`.
3. **#16 Theorem `filteredprepv6:theorem`**:
   - Repaired statement `filteredprepv6_theorem_statement'' PF ρ C χ`: adds `pExp ρ < ν⁻¹`
     (required by `rawprepv5_theorem_statement'`) and `22 + 220 * (C.H + 10) ≤ C.Kin` (from `#13`).
   - Proof `filteredprepv6_theorem_of` chaining `#13` (`filteredprepv6_pinned_of`), `#14`
     (`filteredprepv6_columns_of`), `#15` (`filteredprepv6_rawreserve_of`), `#17`
     (`filteredprepv6_nearby_proved`), `GeomPrepFamily.geomprep_family`, `DFa_family`, and
     `rawprepv5_theorem_statement'` (EV).
-/
import ThermoBlowup.DynVI_2
import ThermoBlowup.FilteredPrep
import ThermoBlowup.WeakGauge
import ThermoBlowup.GeomPrepFamily
import ThermoBlowup.HotFlatFamily

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff ComplexConjugate Pointwise

namespace ThermoBlowup.Dyn.VI

/-! ### Part 0: General reusable helpers -/

namespace Need

/-- Full Part IV Theorem `centralpinv4:theorem` (paper line 17358: "For each fixed `M`"). -/
def centralpinv4_theorem_all {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∀ M : ℝ, 1 ≤ M → centralpinv4_theorem PF M

end Need

lemma memLp_of_envelope {a M r : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) (hr : 0 ≤ r) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hpt : ∀ x ≥ 0, |u x| ≤ M * (1 + x) ^ r) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := by
  have h1 := xTildeNorm_sq_add_le_of_envelope (u := u) (v := fun _ => 0) ha hM hr hu
    aestronglyMeasurable_const (fun x hx => by simp only [abs_zero, add_zero]; exact hpt x hx)
  have hIu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    h1.1.mono' ((hu.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_left (gw_le_gwHalf (by linarith) x) (sq_nonneg _)))
  have hmeas : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure a) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hu.mono_ac (ouMeasure_ac' a))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hIu.congr (ae_of_all _ fun x => ?_)
  have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
  simp only [hgw, ENNReal.toReal_ofReal (gw_pos a x).le, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `ChartCtx.denom_pos` and `calWdot_pos` automatically imply `2 ≤ ρ`. -/
lemma two_le_rho_of_chartCtx {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    2 ≤ ρ := by
  have hs₀ : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
  have hWd : 0 < calWdot (y.β s₀) := calWdot_pos (hctx.β_gt_one s₀ hs₀)
  have hden := hctx.denom_pos s₀ hs₀
  by_contra hlt
  have h01 : ρ = 0 ∨ ρ = 1 := by omega
  rcases h01 with rfl | rfl
  · simp [pExp] at hden; linarith
  · simp [pExp] at hden; linarith

/-- Along `ChartCtx` and `ChartGaugeH1'`, `y.β` is nondecreasing on `[s₀, s₁]`. -/
lemma beta_mono_of_chartCtx_gauge {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hG : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁) :
    ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
  have hmono : MonotoneOn y.β (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hctx.cont_β ?_ ?_
    · intro s hs
      exact (hctx.hasDerivAt_β (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo s₀ s₁ := by simpa [interior_Icc] using hs
      have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs'
      rw [(hctx.hasDerivAt_β hs').deriv]
      exact mul_nonneg (hG s hs_cc).2.2.1 (lt_trans zero_lt_one (hctx.β_gt_one s hs_cc)).le
  intro s hs
  exact hmono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hs hs.1

/-- Under `ChartCtx` and `ContDiff ℝ 1 F₀`, `ContDiff ℝ 1 T₀`, the spatial slices `F (y.τ s)` and
`T (y.τ s)` are `C¹` on all of `ℝ` for every `s ∈ [s₀, s₁]`. -/
lemma contDiff_one_FT_of_chartCtx {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hF₀ : ContDiff ℝ 1 F₀) (hT₀ : ContDiff ℝ 1 T₀) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    ContDiff ℝ 1 (F (y.τ s)) ∧ ContDiff ℝ 1 (T (y.τ s)) := by
  obtain ⟨hτ0, hτlt⟩ := hctx.τ_mem s hs
  rcases eq_or_lt_of_le hτ0 with h0 | hpos
  · rw [← h0]
    have hFeq : F 0 = F₀ := funext hctx.sol.initial_F
    have hTeq : T 0 = T₀ := funext hctx.sol.initial_T
    rw [hFeq, hTeq]; exact ⟨hF₀, hT₀⟩
  · exact ⟨(hctx.sol.contDiffSpace_F (y.τ s) ⟨hpos, hτlt⟩).of_le (by norm_num),
      (hctx.sol.contDiffSpace_T (y.τ s) ⟨hpos, hτlt⟩).of_le (by norm_num)⟩

/-- Bernoulli nonnegativity of the law remainder `lawQB ρ B z ≥ 0` for `ρ ≥ 2`, `B > 0`,
and `z ≥ -ρ B`. -/
lemma lawQB_nonneg_of_ge_neg_rho_mul {ρ : ℕ} {B z : ℝ} (hρ : 2 ≤ ρ) (hB : 0 < B)
    (hz : -((ρ : ℝ) * B) ≤ z) : 0 ≤ lawQB ρ B z := by
  unfold lawQB
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hρB : 0 < (ρ : ℝ) * B := mul_pos hρ0 hB
  have h1 : (-2 : ℝ) ≤ z / ((ρ : ℝ) * B) := by
    rw [le_div_iff₀ hρB]; linarith
  have hbern := one_add_mul_le_pow h1 ρ
  have h2 : (ρ : ℝ) * (z / ((ρ : ℝ) * B)) ≤ (1 + z / ((ρ : ℝ) * B)) ^ ρ - 1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hB.le
  have he : B * ((ρ : ℝ) * (z / ((ρ : ℝ) * B))) = z := by field_simp [hρ0.ne', hB.ne']
  linarith

/-- Triangle inequality for `xNorm` on square-integrable functions. -/
lemma xNorm_add_le {a : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => u₁ x ^ 2 * gw a x) (Ioi 0))
    (h2 : IntegrableOn (fun x => u₂ x ^ 2 * gw a x) (Ioi 0))
    (hm1 : AEStronglyMeasurable u₁ (volume.restrict (Ioi 0)))
    (hm2 : AEStronglyMeasurable u₂ (volume.restrict (Ioi 0))) :
    xNorm a (fun x => u₁ x + u₂ x) ≤ xNorm a u₁ + xNorm a u₂ := by
  have hml : ∀ {u : ℝ → ℝ}, IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) →
      AEStronglyMeasurable u (volume.restrict (Ioi 0)) →
      MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := by
    intro u hu hmu
    have hcm : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure a) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (hmu.mono_ac (ouMeasure_ac' a))
    rw [memLp_two_iff_integrable_sq_norm hcm]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hu.congr (ae_of_all _ fun x => ?_)
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    simp only [hgw, ENNReal.toReal_ofReal (gw_pos a x).le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp1 := hml h1 hm1
  have hp2 := hml h2 hm2
  have hsum : MemLp (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (hp1.add hp2).ae_eq (Eventually.of_forall fun x => by simp)
  have heq : R10.toLpOU a (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (u₁ x : ℂ)) + R10.toLpOU a (fun x => (u₂ x : ℂ)) := by
    have h := toLpOU_add_smul (a := a) 1 hp1 hp2
    simpa only [one_mul, Complex.ofReal_one, one_smul] using h
  have hn : ∀ {u : ℝ → ℝ} (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)),
      xNorm a u = ‖R10.toLpOU a (fun x => (u x : ℂ))‖ := by
    intro u hu
    unfold xNorm
    rw [← norm_toLpOU_ofReal_sq hu, Real.sqrt_sq (norm_nonneg _)]
  rw [hn hsum, hn hp1, hn hp2, heq]
  exact norm_add_le _ _

/-- Scaling for `xNorm`. -/
lemma xNorm_const_mul (a c : ℝ) (u : ℝ → ℝ) :
    xNorm a (fun x => c * u x) = |c| * xNorm a u := by
  unfold xNorm
  have he : (fun x => (c * u x) ^ 2 * gw a x) = fun x => c ^ 2 * (u x ^ 2 * gw a x) := by
    funext x; ring
  rw [he, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `x2Norm` on square-integrable pairs. -/
lemma x2Norm_add_le {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu1 : IntegrableOn (fun x => u₁ x ^ 2 * gw a x) (Ioi 0))
    (hv1 : IntegrableOn (fun x => v₁ x ^ 2 * gw a x) (Ioi 0))
    (hu2 : IntegrableOn (fun x => u₂ x ^ 2 * gw a x) (Ioi 0))
    (hv2 : IntegrableOn (fun x => v₂ x ^ 2 * gw a x) (Ioi 0))
    (hmu1 : AEStronglyMeasurable u₁ (volume.restrict (Ioi 0)))
    (hmv1 : AEStronglyMeasurable v₁ (volume.restrict (Ioi 0)))
    (hmu2 : AEStronglyMeasurable u₂ (volume.restrict (Ioi 0)))
    (hmv2 : AEStronglyMeasurable v₂ (volume.restrict (Ioi 0))) :
    x2Norm a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      x2Norm a u₁ v₁ + x2Norm a u₂ v₂ := by
  have h1 := xNorm_add_le hu1 hu2 hmu1 hmu2
  have h2 := xNorm_add_le hv1 hv2 hmv1 hmv2
  have hx2_sq : ∀ {u v : ℝ → ℝ},
      IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) →
      x2Norm a u v ^ 2 = xNorm a u ^ 2 + xNorm a v ^ 2 := by
    intro u v hu hv
    have hIu : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    have hIv : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    unfold x2Norm xNorm
    rw [Real.sq_sqrt hIu, Real.sq_sqrt hIv, ← integral_add hu hv]
    have hcongr : ∫ x in Ioi (0 : ℝ), (u x ^ 2 * gw a x + v x ^ 2 * gw a x) =
        ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hcongr, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (by positivity) (gw_pos a x).le)]
  have hu12 : IntegrableOn (fun x => (u₁ x + u₂ x) ^ 2 * gw a x) (Ioi 0) :=
    ((hu1.add hu2).const_mul 2).mono'
      (((hmu1.add hmu2).pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        simp only [Pi.add_apply]
        have hsq : (u₁ x + u₂ x) ^ 2 ≤ 2 * (u₁ x ^ 2 + u₂ x ^ 2) := by nlinarith [sq_nonneg (u₁ x - u₂ x)]
        have := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
        linarith))
  have hv12 : IntegrableOn (fun x => (v₁ x + v₂ x) ^ 2 * gw a x) (Ioi 0) :=
    ((hv1.add hv2).const_mul 2).mono'
      (((hmv1.add hmv2).pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        simp only [Pi.add_apply]
        have hsq : (v₁ x + v₂ x) ^ 2 ≤ 2 * (v₁ x ^ 2 + v₂ x ^ 2) := by nlinarith [sq_nonneg (v₁ x - v₂ x)]
        have := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
        linarith))
  refine le_of_sq_le_sq ?_ (add_nonneg (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _))
  rw [hx2_sq hu12 hv12]
  have hs1 := hx2_sq hu1 hv1
  have hs2 := hx2_sq hu2 hv2
  have hcs : (xNorm a u₁ * xNorm a u₂ + xNorm a v₁ * xNorm a v₂) ^ 2 ≤
      (xNorm a u₁ ^ 2 + xNorm a v₁ ^ 2) * (xNorm a u₂ ^ 2 + xNorm a v₂ ^ 2) := by
    nlinarith [sq_nonneg (xNorm a u₁ * xNorm a v₂ - xNorm a v₁ * xNorm a u₂)]
  have hcs' : xNorm a u₁ * xNorm a u₂ + xNorm a v₁ * xNorm a v₂ ≤ x2Norm a u₁ v₁ * x2Norm a u₂ v₂ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _))
    rw [mul_pow, hs1, hs2]; exact hcs
  have h1sq : xNorm a (fun x => u₁ x + u₂ x) ^ 2 ≤ (xNorm a u₁ + xNorm a u₂) ^ 2 :=
    pow_le_pow_left₀ (xNorm_nonneg _ _) h1 2
  have h2sq : xNorm a (fun x => v₁ x + v₂ x) ^ 2 ≤ (xNorm a v₁ + xNorm a v₂) ^ 2 :=
    pow_le_pow_left₀ (xNorm_nonneg _ _) h2 2
  nlinarith [hs1, hs2, hcs', h1sq, h2sq]

/-- Scaling for `x2Norm`. -/
lemma x2Norm_const_mul (a c : ℝ) (u v : ℝ → ℝ) :
    x2Norm a (fun x => c * u x) (fun x => c * v x) = |c| * x2Norm a u v := by
  unfold x2Norm
  have he : (fun x => ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
      fun x => c ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x) := by funext x; ring
  rw [he, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `xTildeNorm a u = xNorm (a / 2) u`. -/
lemma xTildeNorm_eq_xNorm (a : ℝ) (u : ℝ → ℝ) : xTildeNorm a u = xNorm (a / 2) u := by
  unfold xTildeNorm xNorm
  exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw])

/-- `xNuNorm a ν u = xNorm (a / ν) u`. -/
lemma xNuNorm_eq_xNorm (a ν : ℝ) (u : ℝ → ℝ) : xNuNorm a ν u = xNorm (a / ν) u := by
  unfold xNuNorm xNorm gwNu gw; rfl

/-- Triangle inequality for `xNuMass`. -/
lemma xNuMass_add_le {a ν : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => |u₁ x| * gwNu a ν x) (Ioi 0))
    (h2 : IntegrableOn (fun x => |u₂ x| * gwNu a ν x) (Ioi 0))
    (hm1 : AEStronglyMeasurable u₁ (volume.restrict (Ioi 0)))
    (hm2 : AEStronglyMeasurable u₂ (volume.restrict (Ioi 0))) :
    xNuMass a ν (fun x => u₁ x + u₂ x) ≤ xNuMass a ν u₁ + xNuMass a ν u₂ := by
  unfold xNuMass
  have hgm : Measurable (gwNu a ν) := by unfold gwNu; fun_prop
  have hsum : IntegrableOn (fun x => |u₁ x + u₂ x| * gwNu a ν x) (Ioi 0) :=
    (h1.add h2).mono' ((hm1.add hm2).norm.mul hgm.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        have hg : 0 ≤ gwNu a ν x := Real.exp_pos _ |>.le
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hg)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_right (abs_add_le (u₁ x) (u₂ x)) hg
        linarith))
  rw [← integral_add h1 h2]
  refine setIntegral_mono_on hsum (h1.add h2) measurableSet_Ioi fun x _ => ?_
  have hg : 0 ≤ gwNu a ν x := Real.exp_pos _ |>.le
  have := mul_le_mul_of_nonneg_right (abs_add_le (u₁ x) (u₂ x)) hg
  linarith

/-- Scaling for `xNuMass`. -/
lemma xNuMass_const_mul (a ν c : ℝ) (u : ℝ → ℝ) :
    xNuMass a ν (fun x => c * u x) = |c| * xNuMass a ν u := by
  unfold xNuMass
  have he : (fun x => |c * u x| * gwNu a ν x) = fun x => |c| * (|u x| * gwNu a ν x) := by
    funext x; rw [abs_mul]; ring
  rw [he, integral_const_mul]

/-- Triangle inequality for `stripSupFn` when the two summands are bounded above on `stripSet P M`. -/
lemma stripSupFn_add_le {P M : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M))
    (h2 : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M)) :
    stripSupFn P M (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      stripSupFn P M u₁ v₁ + stripSupFn P M u₂ v₂ := by
  unfold stripSupFn
  by_cases hne : (stripSet P M).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hl1 : max |u₁ x| |v₁ x| ≤ sSup ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) :=
      le_csSup h1 ⟨x, hx, rfl⟩
    have hl2 : max |u₂ x| |v₂ x| ≤ sSup ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) :=
      le_csSup h2 ⟨x, hx, rfl⟩
    exact max_le
      ((abs_add_le _ _).trans (add_le_add (le_trans (le_max_left _ _) hl1) (le_trans (le_max_left _ _) hl2)))
      ((abs_add_le _ _).trans (add_le_add (le_trans (le_max_right _ _) hl1) (le_trans (le_max_right _ _) hl2)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
    exact add_nonneg (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ le_max_of_le_left (abs_nonneg _))
      (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ le_max_of_le_left (abs_nonneg _))

/-- Scaling for `stripSupFn`. -/
lemma stripSupFn_const_mul (P M c : ℝ) (u v : ℝ → ℝ) :
    stripSupFn P M (fun x => c * u x) (fun x => c * v x) = |c| * stripSupFn P M u v := by
  unfold stripSupFn
  by_cases hne : (stripSet P M).Nonempty
  · have himg : (fun x => max |c * u x| |c * v x|) '' stripSet P M =
        |c| • ((fun x => max |u x| |v x|) '' stripSet P M) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨max |u x| |v x|, ⟨x, hx, rfl⟩, by rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, image_empty, Real.sSup_empty, mul_zero]

/-- Compactness of `stripSet P M` for `P > 0`. -/
lemma isCompact_stripSet {P M : ℝ} (hP : 0 < P) : IsCompact (stripSet P M) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := 1 + (|M * Real.log P| + |innerC0|) / P))
    ?_ ?_
  · have h1 : IsClosed {x : ℝ | 0 ≤ x} := isClosed_Ici
    have h2 : IsClosed {x : ℝ | |etaCoord P x| ≤ M * Real.log P} :=
      isClosed_le (continuous_abs.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))))
        continuous_const
    exact h1.inter h2
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have hη : innerC0 + P * (x - 1) ≤ |M * Real.log P| :=
      (le_abs_self _).trans (hx.2.trans (le_abs_self _))
    have hPx : P * (x - 1) ≤ |M * Real.log P| + |innerC0| := by
      have := neg_abs_le innerC0; linarith
    have hx1 : x - 1 ≤ (|M * Real.log P| + |innerC0|) / P := (le_div_iff₀ hP).mpr (by linarith)
    linarith

/-- Triangle inequality for `y0FnNorm`. -/
lemma y0FnNorm_add_le {a P M : ℝ} (ha : 0 < a) {E u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hb1 : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M))
    (hb2 : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M))
    (hi1 : IntegrableOn (fun x => (√(E x) * u₁ x) ^ 2 * gw a x) (Ioi 0))
    (hi2 : IntegrableOn (fun x => (√(E x) * u₂ x) ^ 2 * gw a x) (Ioi 0))
    (hm1 : AEStronglyMeasurable (fun x => √(E x) * u₁ x) (volume.restrict (Ioi 0)))
    (hm2 : AEStronglyMeasurable (fun x => √(E x) * u₂ x) (volume.restrict (Ioi 0))) :
    y0FnNorm a P M E (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      y0FnNorm a P M E u₁ v₁ + y0FnNorm a P M E u₂ v₂ := by
  unfold y0FnNorm
  have hs := stripSupFn_add_le hb1 hb2
  have hn := xNorm_add_le hi1 hi2 hm1 hm2
  have he : (fun x => √(E x) * (u₁ x + u₂ x)) = fun x => √(E x) * u₁ x + √(E x) * u₂ x := by
    funext x; ring
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
  linarith

/-- Scaling for `y0FnNorm`. -/
lemma y0FnNorm_const_mul {a : ℝ} (_ha : 0 < a) (P M c : ℝ) (E u v : ℝ → ℝ) :
    y0FnNorm a P M E (fun x => c * u x) (fun x => c * v x) = |c| * y0FnNorm a P M E u v := by
  unfold y0FnNorm
  rw [stripSupFn_const_mul]
  have he : (fun x => √(E x) * (c * u x)) = fun x => c * (√(E x) * u x) := by funext x; ring
  rw [he, xNorm_const_mul]; ring

/-- Triangle inequality for `prepFnNorm`. -/
lemma prepFnNorm_add_le {a P H J K : ℝ} (hP : 0 ≤ P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu1 : IntegrableOn (fun x => u₁ x ^ 2 * gw a x) (Ioi 0))
    (hv1 : IntegrableOn (fun x => v₁ x ^ 2 * gw a x) (Ioi 0))
    (hu2 : IntegrableOn (fun x => u₂ x ^ 2 * gw a x) (Ioi 0))
    (hv2 : IntegrableOn (fun x => v₂ x ^ 2 * gw a x) (Ioi 0))
    (hmu1 : AEStronglyMeasurable u₁ (volume.restrict (Ioi 0)))
    (hmv1 : AEStronglyMeasurable v₁ (volume.restrict (Ioi 0)))
    (hmu2 : AEStronglyMeasurable u₂ (volume.restrict (Ioi 0)))
    (hmv2 : AEStronglyMeasurable v₂ (volume.restrict (Ioi 0)))
    (hS1 : BddAbove ((fun x => |u₁ x| + |v₁ x|) '' Icc 0 3))
    (hS2 : BddAbove ((fun x => |u₂ x| + |v₂ x|) '' Icc 0 3))
    (hT1 : BddAbove ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)))
    (hT2 : BddAbove ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)))
    (hcut0 : 0 ≤ 1 + (K * Real.log P - innerC0) / P) :
    prepFnNorm a P H J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      prepFnNorm a P H J K u₁ v₁ + prepFnNorm a P H J K u₂ v₂ := by
  unfold prepFnNorm prepNorm
  have hX := x2Norm_add_le hu1 hv1 hu2 hv2 hmu1 hmv1 hmu2 hmv2
  unfold x2Norm at hX
  have h1 := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg P)
  have h2 : sSup ((fun x => |u₁ x + u₂ x| + |v₁ x + v₂ x|) '' Icc 0 3) ≤
      sSup ((fun x => |u₁ x| + |v₁ x|) '' Icc 0 3) +
      sSup ((fun x => |u₂ x| + |v₂ x|) '' Icc 0 3) := by
    refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have a1 : |u₁ x| + |v₁ x| ≤ sSup ((fun x => |u₁ x| + |v₁ x|) '' Icc 0 3) :=
      le_csSup hS1 ⟨x, hx, rfl⟩
    have a2 : |u₂ x| + |v₂ x| ≤ sSup ((fun x => |u₂ x| + |v₂ x|) '' Icc 0 3) :=
      le_csSup hS2 ⟨x, hx, rfl⟩
    linarith [abs_add_le (u₁ x) (u₂ x), abs_add_le (v₁ x) (v₂ x)]
  have h3 : sSup ((fun x => (1 + x) ^ (-J) * |u₁ x + u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
      sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) +
      sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hcut0.trans hx
    have hw0 : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith) _
    have a1 : (1 + x) ^ (-J) * |u₁ x| ≤
        sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
      le_csSup hT1 ⟨x, hx, rfl⟩
    have a2 : (1 + x) ^ (-J) * |u₂ x| ≤
        sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
      le_csSup hT2 ⟨x, hx, rfl⟩
    calc (1 + x) ^ (-J) * |u₁ x + u₂ x|
        ≤ (1 + x) ^ (-J) * (|u₁ x| + |u₂ x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw0
      _ = (1 + x) ^ (-J) * |u₁ x| + (1 + x) ^ (-J) * |u₂ x| := by ring
      _ ≤ _ := add_le_add a1 a2
  have h3' := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hP H)
  linarith

/-- Scaling for `prepFnNorm`. -/
lemma prepFnNorm_const_mul {a P H J K c : ℝ} (_hP : 0 ≤ P) (u v : ℝ → ℝ) :
    prepFnNorm a P H J K (fun x => c * u x) (fun x => c * v x) =
      |c| * prepFnNorm a P H J K u v := by
  unfold prepFnNorm prepNorm
  have hX := x2Norm_const_mul a c u v
  unfold x2Norm at hX
  rw [hX]
  have hS : sSup ((fun x => |c * u x| + |c * v x|) '' Icc 0 3) =
      |c| * sSup ((fun x => |u x| + |v x|) '' Icc 0 3) := by
    have himg : (fun x => |c * u x| + |c * v x|) '' Icc 0 3 =
        |c| • ((fun x => |u x| + |v x|) '' Icc 0 3) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨|u x| + |v x|, ⟨x, hx, rfl⟩, by rw [abs_mul, abs_mul]; ring⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [abs_mul, abs_mul]; ring⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  have hT : sSup ((fun x => (1 + x) ^ (-J) * |c * u x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) =
      |c| * sSup ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    have himg : (fun x => (1 + x) ^ (-J) * |c * u x|) '' Ici (1 + (K * Real.log P - innerC0) / P) =
        |c| • ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨(1 + x) ^ (-J) * |u x|, ⟨x, hx, rfl⟩, by rw [abs_mul]; ring⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [abs_mul]; ring⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  rw [hS, hT]; ring

/-! ### Part 1: Geometric column `D F_a` bounds and #13 Lemma `filteredprepv6:pinned` -/

/-- Exact agreement between `dilOp (refFaU/V ν β)` and the positive-axis `DF_a` derivatives on `x ≥ 0`. -/
lemma dilOp_refFa_eq {ν β : ℝ} (hν : 0 < ν)
    (hS : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    {x : ℝ} (hx : 0 ≤ x) :
    dilOp (refFaU ν β) x = x * deriv (fun t => t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) x ∧
    dilOp (refFaV ν β) x = x * deriv (fun t => t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [dilOp]
  · have hFa := refFa_linOpPt_eq hν hS x
    have hF_ev : refFaU ν β =ᶠ[𝓝 x] fun t => -(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) := by
      filter_upwards [eventually_gt_nhds hxpos] with t ht
      unfold refFaU profF'; simp [ht.le]
    have hW_ev : refFaV ν β =ᶠ[𝓝 x] fun t => -(t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) := by
      filter_upwards [eventually_gt_nhds hxpos] with t ht
      unfold refFaV profW'; simp [ht.le]; ring
    have hdF_neg : deriv (fun t => t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) x =
        -deriv (refFaU ν β) x := by
      have h1 : HasDerivAt (fun t => t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t)
          (-deriv (refFaU ν β) x) x :=
        ((hFa.1.congr_of_eventuallyEq hF_ev.symm).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp only [Pi.neg_apply, neg_neg])
      exact h1.deriv
    have hdW_neg : deriv (fun t => t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) x =
        -deriv (refFaV ν β) x := by
      have h1 : HasDerivAt (fun t => t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2)
          (-deriv (refFaV ν β) x) x :=
        ((hFa.2.2.1.congr_of_eventuallyEq hW_ev.symm).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp only [Pi.neg_apply, neg_neg])
      exact h1.deriv
    unfold dilOp
    rw [hdF_neg, hdW_neg]
    constructor <;> ring

/-- Cold flux bounds for `dilOp (refFaU ν β)` and `dilOp (refFaV ν β)` on `[0, x_c]`,
derived directly from `FluxFamily.flux_rep_f` and `FluxFamily.flux_rep_w`. -/
lemma cold_DFa_bounds {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {Cq : ℝ} (hCq : 0 < Cq) :
    ∃ β₁ > 1, ∀ β ≥ β₁, ∀ Ps > 0,
      let a := refA ν β
      let _P := refP ν β
      let μ := refMu ν β
      DirectHyp a ν μ Ps innerC0 Cq
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) →
      ∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
        gwNu a ν x * |dilOp (refFaU ν β) x| ≤ 16 * a * μ * Ps ∧
        gw a x * |dilOp (refFaV ν β) x| ≤ 10 * a ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βN, hN⟩ := mZero_neumann canonColdFamily
  obtain ⟨βS, hSt⟩ := steady_profile_family canonColdFamily
  obtain ⟨a_ec, ha_ec⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (10 ^ 6 * Cq) (95 / 3) 0 (by norm_num))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max a_ec 800))
  refine ⟨max (max (max βA βZ) (max βN βS)) (max β_a 2),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ Ps hPs hDir x hx => ?_⟩
  have h1 := le_trans (le_max_left _ _) hβ
  have h2 := le_trans (le_max_right _ _) hβ
  have bA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1
  have bZ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1
  have bN := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
  have bS := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1
  have ba := le_trans (le_max_left _ _) h2
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hνI
  have F := hA β bA ν hνI _ hy hy0
  obtain ⟨hf0, hw0⟩ := hN β bN ν hνI
  have hSteady := hSt β bS ν hνI
  have ha_ge : max a_ec 800 ≤ refA ν β := hβa β ba
  set y := mZero canonK canonK' β ν
  set a := refA ν β
  set μ := refMu ν β
  have ha800 : 800 ≤ a := le_trans (le_max_right _ _) ha_ge
  have ha_pos : 0 < a := by linarith only [ha800]
  have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
  have hμ_lo : Ps ^ (-(1 / ν)) / 10 ^ 5 ≤ μ := hDir.hμ.1
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lo
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hxc1 : stripX Ps (-(100 * Real.log Ps)) ≤ 1 := by
    unfold stripX; have hc0 := innerC0_bounds
    have hlog : 10 ≤ Real.log Ps := by
      have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rw [Real.log_exp] at this; linarith only [this, ha800]
    have : -(100 * Real.log Ps) - innerC0 ≤ 0 := by linarith only [hc0.1, hlog]
    linarith only [div_nonpos_of_nonpos_of_nonneg this hPs.le]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans hxc1
  -- `Cq * Ps^{-98} ≤ μ / 10` (and `Cq * Ps^{-97} ≤ 1`)
  have hlogPs : a / 3 ≤ Real.log Ps := by
    have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rwa [Real.log_exp] at this
  have hPs95 : 10 ^ 6 * Cq ≤ Ps ^ (95 : ℝ) := by
    have h1 := ha_ec a (le_trans (le_max_left _ _) ha_ge)
    have h2 : Real.exp (95 / 3 * a) ≤ Ps ^ (95 : ℝ) := by
      rw [Real.rpow_def_of_pos hPs]; apply Real.exp_le_exp.mpr
      have : 95 / 3 * a = (a / 3) * 95 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hlogPs (by norm_num)
    simpa only [pow_zero, mul_one] using h1.trans h2
  have hE_cold : ∀ t ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
      Real.exp (asmW canonK canonK' β ν y t) ≤ Cq * Ps ^ (-(98 : ℝ)) := by
    intro t ht
    have h4 := hDir.hH4 t ht
    have hpe : profE canonK canonK' β ν y t = Real.exp (asmW canonK canonK' β ν y t) := by
      unfold profE; rw [max_eq_left ht.1]
    rw [hpe] at h4
    have he : Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) = Ps ^ (-(98 : ℝ)) := by
      rw [Real.rpow_def_of_pos hPs, show (Ps ^ 2 : ℝ) = Real.exp (2 * Real.log Ps) by
        rw [show (2 : ℝ) * Real.log Ps = Real.log Ps + Real.log Ps by ring, Real.exp_add,
          Real.exp_log hPs]; ring, ← Real.exp_add]
      congr 1; ring
    rw [mul_assoc, he] at h4
    exact h4
  have hCq_μ : Cq * Ps ^ (-(98 : ℝ)) ≤ μ / 10 := by
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
    have hr1 : Ps ^ (-(98 : ℝ)) ≤ Ps ^ (-(95 : ℝ)) * Ps ^ (-(1 / ν)) := by
      rw [← Real.rpow_add hPs]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hL2])
    have hr2 : Cq * Ps ^ (-(95 : ℝ)) ≤ 1 / 10 ^ 6 := by
      rw [Real.rpow_neg hPs.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hPs _) (by norm_num)]
      linarith only [hPs95]
    have h3 : Cq * Ps ^ (-(98 : ℝ)) ≤ Ps ^ (-(1 / ν)) / 10 ^ 6 := by
      calc Cq * Ps ^ (-(98 : ℝ)) ≤ Cq * (Ps ^ (-(95 : ℝ)) * Ps ^ (-(1 / ν))) :=
            mul_le_mul_of_nonneg_left hr1 hCq.le
        _ = (Cq * Ps ^ (-(95 : ℝ))) * Ps ^ (-(1 / ν)) := by ring
        _ ≤ (1 / 10 ^ 6) * Ps ^ (-(1 / ν)) := mul_le_mul_of_nonneg_right hr2 (Real.rpow_nonneg hPs.le _)
        _ = Ps ^ (-(1 / ν)) / 10 ^ 6 := by ring
    linarith only [h3, hμ_lo]
  have hCq_1 : Cq * Ps ^ (-(98 : ℝ)) * Ps ≤ 1 / 10 := by
    have hr1 : Ps ^ (-(98 : ℝ)) * Ps = Ps ^ (-(97 : ℝ)) := by
      rw [← Real.rpow_add_one hPs.ne']; congr 1; ring
    have hr2 : Ps ^ (-(97 : ℝ)) ≤ Ps ^ (-(95 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    have hr3 : Cq * Ps ^ (-(95 : ℝ)) ≤ 1 / 10 ^ 6 := by
      rw [Real.rpow_neg hPs.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hPs _) (by norm_num)]
      linarith only [hPs95]
    have : Cq * Ps ^ (-(98 : ℝ)) * Ps = Cq * Ps ^ (-(97 : ℝ)) := by rw [mul_assoc, hr1]
    rw [this]
    exact (mul_le_mul_of_nonneg_left hr2 hCq.le).trans (hr3.trans (by norm_num))
  -- Fuel flux bound: `gw (a/ν) x * |f' x| ≤ 3 * μ * Ps`
  have hf'_fl : gw (a / ν) x * |asmF' canonK canonK' β ν y x| ≤ 3 * μ * Ps := by
    have hrep := flux_rep_f (fun ξ hξ => F.ode ξ hξ) hf0 hx0
    have hpt : ∀ t ∈ uIoc 0 x,
        ‖gw (a / ν) t * (1 / ν * Real.exp (asmW canonK canonK' β ν y t) *
          asmF canonK canonK' β ν y t - μ * asmF canonK canonK' β ν y t / ν)‖ ≤ 3 * μ * Ps := by
      intro t ht
      rw [uIoc_of_le hx0] at ht
      have htm : t ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))) := ⟨ht.1.le, ht.2.trans hx.2⟩
      have hgw1 : gw (a / ν) t ≤ 1 := by
        unfold gw; rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
      have hEt := hE_cold t htm
      have hft0 := (F.fpos t htm.1).le
      have hft : asmF canonK canonK' β ν y t ≤ Ps := (hDir.hfcold t htm).trans hDir.hf0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
      have htri : |1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t -
          μ * asmF canonK canonK' β ν y t / ν| ≤
          2 * (μ / 10) * Ps + 2 * μ * Ps := by
        have hsub := abs_sub (1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t)
          (μ * asmF canonK canonK' β ν y t / ν)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hft0),
          abs_of_nonneg (div_nonneg (mul_nonneg hμ0.le hft0) hν0.le)] at hsub
        have ht1 : 1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t ≤
            2 * (μ / 10) * Ps := by
          have h1 : 1 / ν * Real.exp (asmW canonK canonK' β ν y t) ≤ 2 * (μ / 10) :=
            mul_le_mul (by rwa [one_div]) (hEt.trans hCq_μ) (Real.exp_pos _).le (by norm_num)
          exact mul_le_mul h1 hft hft0 (by positivity)
        have ht2 : μ * asmF canonK canonK' β ν y t / ν ≤ 2 * μ * Ps := by
          rw [div_eq_mul_inv]
          have h1 : μ * asmF canonK canonK' β ν y t ≤ μ * Ps := mul_le_mul_of_nonneg_left hft hμ0.le
          have h2 := mul_le_mul h1 hνi (inv_nonneg.mpr hν0.le) (by positivity)
          linarith only [h2]
        linarith only [hsub, ht1, ht2]
      calc gw (a / ν) t * |1 / ν * Real.exp (asmW canonK canonK' β ν y t) *
              asmF canonK canonK' β ν y t - μ * asmF canonK canonK' β ν y t / ν|
          ≤ 1 * (2 * (μ / 10) * Ps + 2 * μ * Ps) :=
            mul_le_mul hgw1 htri (abs_nonneg _) zero_le_one
        _ ≤ 3 * μ * Ps := by nlinarith only [hμ0, hPs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hrep' : ∫ t in (0 : ℝ)..x, gw (a / ν) t * (1 / ν * Real.exp (asmW canonK canonK' β ν y t) *
        asmF canonK canonK' β ν y t - μ * asmF canonK canonK' β ν y t / ν) =
        gw (a / ν) x * asmF' canonK canonK' β ν y x := hrep.symm
    rw [hrep', Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _), sub_zero, abs_of_nonneg hx0] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) hx1)
  -- Thermal flux bound: `gw a x * |w' x| ≤ 3 * a`
  have hw'_fl : gw a x * |asmW' canonK canonK' β ν y x| ≤ 3 * a := by
    have hrep := flux_rep_w (fun ξ hξ => F.ode ξ hξ) hw0 hx0
    have hpt : ∀ t ∈ uIoc 0 x,
        ‖gw a t * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y t) *
          asmF canonK canonK' β ν y t)‖ ≤ 3 * a := by
      intro t ht
      rw [uIoc_of_le hx0] at ht
      have htm : t ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))) := ⟨ht.1.le, ht.2.trans hx.2⟩
      have hgw1 : gw a t ≤ 1 := by
        unfold gw; rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
      have hEt := hE_cold t htm
      have hft0 := (F.fpos t htm.1).le
      have hft : asmF canonK canonK' β ν y t ≤ Ps := (hDir.hfcold t htm).trans hDir.hf0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
      have htri : |2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t| ≤ 3 * a := by
        have hsub := abs_sub (2 * a) (1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t)
        rw [abs_of_pos (mul_pos two_pos ha_pos),
          abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hft0)] at hsub
        have ht1 : 1 / ν * Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t ≤ 2 * (1 / 10) := by
          have h1 : Real.exp (asmW canonK canonK' β ν y t) * asmF canonK canonK' β ν y t ≤ 1 / 10 :=
            (mul_le_mul hEt hft hft0 (by positivity)).trans hCq_1
          rw [mul_assoc]
          exact mul_le_mul (by rwa [one_div]) h1 (by positivity) (by norm_num)
        linarith only [hsub, ht1, ha800]
      exact (mul_le_mul hgw1 htri (abs_nonneg _) zero_le_one).trans (by linarith only [ha800])
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hrep' : ∫ t in (0 : ℝ)..x, gw a t * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y t) *
        asmF canonK canonK' β ν y t) = gw a x * asmW' canonK canonK' β ν y x := hrep.symm
    rw [hrep', Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _), sub_zero, abs_of_nonneg hx0] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) hx1)
  -- Now plug the ODE formulas for `D(F_a)_u` and `D(F_a)_v`!
  obtain ⟨hDu_eq, hDv_eq⟩ := dilOp_refFa_eq hν0 hSteady hx0
  have hode := F.ode x hx0
  have hdf : deriv (fun t => t * asmF' canonK canonK' β ν y t) x =
      asmF' canonK canonK' β ν y x +
        x * ((a * x * asmF' canonK canonK' β ν y x -
          (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x) / ν) := deriv_xfp hode
  have hdw : deriv (fun t => t * asmW' canonK canonK' β ν y t + 2) x =
      asmW' canonK canonK' β ν y x +
        x * (a * x * asmW' canonK canonK' β ν y x -
          1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x + 2 * a) := deriv_xwp hode
  have hEx := hE_cold x hx
  have hfx0 := (F.fpos x hx0).le
  have hfx : asmF canonK canonK' β ν y x ≤ Ps := (hDir.hfcold x hx).trans hDir.hf0
  have hgwNu_eq : gwNu a ν x = gw (a / ν) x := rfl
  have hgwNu1 : gw (a / ν) x ≤ 1 := by
    unfold gw; rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hgw1 : gw a x ≤ 1 := by
    unfold gw; rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  constructor
  · rw [hDu_eq, hdf, hgwNu_eq]
    have hrew : x * (asmF' canonK canonK' β ν y x +
        x * ((a * x * asmF' canonK canonK' β ν y x -
          (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x) / ν)) =
        (x + a / ν * x ^ 3) * asmF' canonK canonK' β ν y x -
          x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x := by
      field_simp [hν0.ne']; ring
    rw [hrew]
    have ha1 : |x + a / ν * x ^ 3| ≤ 3 * a := by
      rw [abs_of_nonneg (by positivity)]
      have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
      have h1 : a / ν ≤ 2 * a := by rw [div_eq_mul_inv]; nlinarith only [hνi, ha_pos]
      have h2 : a / ν * x ^ 3 ≤ 2 * a := (mul_le_of_le_one_right (by positivity) hx3).trans h1
      linarith only [hx1, h2, ha800]
    have ha2 : |x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x| ≤
        3 * μ * Ps := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hfx0]
      have h1 : x ^ 2 / ν ≤ 2 := by rw [div_eq_mul_inv]; nlinarith only [hx2, hνi]
      have h2 : |μ - Real.exp (asmW canonK canonK' β ν y x)| ≤ μ + μ / 10 := by
        have := abs_sub μ (Real.exp (asmW canonK canonK' β ν y x))
        rw [abs_of_pos hμ0, abs_of_pos (Real.exp_pos _)] at this
        linarith only [this, hEx, hCq_μ]
      have h3 : x ^ 2 / ν * |μ - Real.exp (asmW canonK canonK' β ν y x)| ≤ 2 * (μ + μ / 10) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      have h4 := mul_le_mul h3 hfx hfx0 (by positivity)
      nlinarith only [h4, hμ0, hPs]
    have htri := abs_sub ((x + a / ν * x ^ 3) * asmF' canonK canonK' β ν y x)
      (x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x)
    rw [abs_mul] at htri
    have hg0 := (gw_pos (a / ν) x).le
    calc gw (a / ν) x * |(x + a / ν * x ^ 3) * asmF' canonK canonK' β ν y x -
            x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x|
        ≤ gw (a / ν) x * (|x + a / ν * x ^ 3| * |asmF' canonK canonK' β ν y x| +
            |x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) * asmF canonK canonK' β ν y x|) :=
          mul_le_mul_of_nonneg_left htri hg0
      _ = |x + a / ν * x ^ 3| * (gw (a / ν) x * |asmF' canonK canonK' β ν y x|) +
            gw (a / ν) x * |x ^ 2 / ν * (μ - Real.exp (asmW canonK canonK' β ν y x)) *
              asmF canonK canonK' β ν y x| := by ring
      _ ≤ (3 * a) * (3 * μ * Ps) + 1 * (3 * μ * Ps) :=
          add_le_add (mul_le_mul ha1 hf'_fl (by positivity) (by positivity))
            (mul_le_mul hgwNu1 ha2 (abs_nonneg _) zero_le_one)
      _ ≤ 16 * a * μ * Ps := by
          have hμPs : 0 ≤ μ * Ps := mul_nonneg hμ0.le hPs.le
          nlinarith only [ha800, hμPs]
  · rw [hDv_eq, hdw]
    have hrew : x * (asmW' canonK canonK' β ν y x +
        x * (a * x * asmW' canonK canonK' β ν y x -
          1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x + 2 * a)) =
        (x + a * x ^ 3) * asmW' canonK canonK' β ν y x +
          x ^ 2 * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x) := by
      ring
    rw [hrew]
    have ha1 : |x + a * x ^ 3| ≤ 2 * a := by
      rw [abs_of_nonneg (by positivity)]
      have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
      have : a * x ^ 3 ≤ a := mul_le_of_le_one_right ha_pos.le hx3
      linarith only [hx1, this, ha800]
    have ha2 : |x ^ 2 * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x)| ≤
        3 * a := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      have hsub := abs_sub (2 * a) (1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x)
      rw [abs_of_pos (mul_pos two_pos ha_pos),
        abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hfx0)] at hsub
      have ht1 : 1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x ≤ 2 * (1 / 10) := by
        have h1 : Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x ≤ 1 / 10 :=
          (mul_le_mul hEx hfx hfx0 (by positivity)).trans hCq_1
        rw [mul_assoc]
        exact mul_le_mul (by rwa [one_div]) h1 (by positivity) (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) hx2).trans (by linarith only [hsub, ht1, ha800])
    have htri := abs_add_le ((x + a * x ^ 3) * asmW' canonK canonK' β ν y x)
      (x ^ 2 * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x))
    rw [abs_mul] at htri
    calc gw a x * |(x + a * x ^ 3) * asmW' canonK canonK' β ν y x +
            x ^ 2 * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x)|
        ≤ |x + a * x ^ 3| * (gw a x * |asmW' canonK canonK' β ν y x|) +
            gw a x * |x ^ 2 * (2 * a - 1 / ν * Real.exp (asmW canonK canonK' β ν y x) *
              asmF canonK canonK' β ν y x)| := by
          have := mul_le_mul_of_nonneg_left htri (gw_pos a x).le; linarith only [this]
      _ ≤ (2 * a) * (3 * a) + 1 * (3 * a) :=
          add_le_add (mul_le_mul ha1 hw'_fl (mul_nonneg (gw_pos a x).le (abs_nonneg _)) (by positivity))
            (mul_le_mul hgw1 ha2 (abs_nonneg _) zero_le_one)
      _ ≤ 10 * a ^ 2 := by nlinarith only [ha800]

set_option maxHeartbeats 1600000 in
/-- Interior strip derivative bound for a pinned central column `χ_i = φ_i - c_i F_a` on `[x_c, x_h]`,
using `WeakGauge.inner_temp_interior` and the exact pinned ODE `(𝓛 - λ_i) χ_i = c_i (λ_i - 2a) F_a - 2 μ c_i F_0`. -/
lemma pinned_strip_deriv_bound {a ν μ P Ps lam c M_chi M_Fa : ℝ}
    {Pr : CoupledProfile} {f _w : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1)
    (hP : 0 < P) (hPs : 0 < Ps) (hPsP : |Ps / P - 1| ≤ 1 / 20)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : |lam| ≤ 1)
    (hPa : 16 * a ≤ Ps)
    (hMchi : 0 ≤ M_chi) (hMFa : 0 ≤ M_Fa) (hc : |c| ≤ M_chi / P)
    (u u' v v' FaU FaU' FaV FaV' : ℝ → ℝ)
    (hode_u : ∀ x > 0, HasDerivAt u (u' x) x ∧
      HasDerivAt u' ((a * x * u' x + (Pr.E x + lam - μ) * u x + Pr.F x * v x) / ν) x)
    (hode_v : ∀ x > 0, HasDerivAt v (v' x) x ∧
      HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x) x)
    (hode_FaU : ∀ x > 0, HasDerivAt FaU (FaU' x) x ∧
      HasDerivAt FaU' ((a * x * FaU' x + (Pr.E x + 2 * a - μ) * FaU x + Pr.F x * FaV x + 2 * μ * f x) / ν) x)
    (hode_FaV : ∀ x > 0, HasDerivAt FaV (FaV' x) x ∧
      HasDerivAt FaV' (a * x * FaV' x + (2 * a - ν⁻¹ * Pr.F x) * FaV x - ν⁻¹ * Pr.E x * FaU x) x)
    {x₀ : ℝ} (hx0_lo : 1 / 4 ≤ x₀) (hx0_hi : x₀ ≤ 2) (hPs_rad : 4 ≤ Ps / 8)
    (hE_bd : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps), |Pr.E x| ≤ P ^ 2)
    (hF_bd : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps), |Pr.F x| ≤ 100 * P ^ 2)
    (hf_bd : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps), |f x| ≤ 4 * P)
    (hFa_bd : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps), |FaU x| + |FaV x| ≤ M_Fa * P)
    (hchi_bd : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps),
      |u x - c * FaU x| ≤ M_chi / P ∧ |v x - c * FaV x| ≤ M_chi / P) :
    |u' x₀ - c * FaU' x₀| ≤ Real.exp 2 * (1220 * M_chi + 24 * a * M_chi * M_Fa) ∧
    |v' x₀ - c * FaV' x₀| ≤ Real.exp 2 * (1220 * M_chi + 24 * a * M_chi * M_Fa) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hPs_lo : 19 / 20 * P ≤ Ps := by
    have h1 := (abs_le.mp hPsP).1; rw [le_sub_iff_add_le, le_div_iff₀ hP] at h1; linarith only [h1]
  have hPs_hi : Ps ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP] at h1; linarith only [h1]
  have hPP : P / Ps ≤ 2 := by rw [div_le_iff₀ hPs]; linarith only [hPs_lo, hP]
  have hPPs2 : P ^ 2 / Ps ^ 2 ≤ 2 := by
    have h1 : (P / Ps) ^ 2 ≤ (20 / 19 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hPs]; linarith only [hPs_lo]
    rw [div_pow] at h1; linarith only [h1]
  have h2Ps : 2 / Ps ≤ 1 / 16 := by rw [div_le_iff₀ hPs]; linarith only [hPs_rad]
  have hx_pos : ∀ η ∈ Icc (-2 : ℝ) 2, 0 < x₀ + η / Ps ∧ x₀ + η / Ps ≤ 3 ∧
      x₀ + η / Ps ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps) := by
    intro η hη
    have h1 : -(2 / Ps) ≤ η / Ps := by rw [← neg_div]; exact div_le_div_of_nonneg_right hη.1 hPs.le
    have h2 : η / Ps ≤ 2 / Ps := div_le_div_of_nonneg_right hη.2 hPs.le
    exact ⟨by linarith only [hx0_lo, h1, h2Ps], by linarith only [hx0_hi, h2, h2Ps],
      ⟨by linarith only [h1], by linarith only [h2]⟩⟩
  set χu : ℝ → ℝ := fun x => u x - c * FaU x
  set χv : ℝ → ℝ := fun x => v x - c * FaV x
  set χu' : ℝ → ℝ := fun x => u' x - c * FaU' x
  set χv' : ℝ → ℝ := fun x => v' x - c * FaV' x
  have hlin : ∀ η : ℝ, HasDerivAt (fun t => x₀ + t / Ps) (1 / Ps) η := fun η => by
    have h := ((hasDerivAt_id' η).div_const Ps).const_add x₀
    simpa only [one_div] using h
  -- Rescaled functions `hu(η) = χu (x₀ + η / Ps)` and `hv(η) = χv (x₀ + η / Ps)` on `[-2, 2]`
  set hu : ℝ → ℝ := fun η => χu (x₀ + η / Ps)
  set hu' : ℝ → ℝ := fun η => χu' (x₀ + η / Ps) / Ps
  set bu : ℝ → ℝ := fun η => a / (ν * Ps) * (x₀ + η / Ps)
  set gu : ℝ → ℝ := fun η =>
    let x := x₀ + η / Ps
    ((Pr.E x + lam - μ) * χu x + Pr.F x * χv x +
      c * (lam - 2 * a) * FaU x - 2 * μ * c * f x) / (ν * Ps ^ 2)
  set hv : ℝ → ℝ := fun η => χv (x₀ + η / Ps)
  set hv' : ℝ → ℝ := fun η => χv' (x₀ + η / Ps) / Ps
  set bv : ℝ → ℝ := fun η => a / Ps * (x₀ + η / Ps)
  set gv : ℝ → ℝ := fun η =>
    let x := x₀ + η / Ps
    ((lam - ν⁻¹ * Pr.F x) * χv x - ν⁻¹ * Pr.E x * χu x +
      c * (lam - 2 * a) * FaV x) / Ps ^ 2
  have hbu_c : Continuous bu := by unfold bu; fun_prop
  have hbv_c : Continuous bv := by unfold bv; fun_prop
  have hbu_bd : ∀ η ∈ Icc (-2 : ℝ) 2, |bu η| ≤ 1 := by
    intro η hη
    obtain ⟨hx1, hx3, _⟩ := hx_pos η hη
    unfold bu
    rw [abs_of_nonneg (by positivity)]
    have h1 : a / (ν * Ps) ≤ 2 * a / Ps := by
      rw [div_le_div_iff₀ (by positivity) hPs]
      have haPs : 0 < a * Ps := mul_pos ha hPs
      nlinarith only [hν1, haPs]
    have h2 : a / (ν * Ps) * (x₀ + η / Ps) ≤ (2 * a / Ps) * 3 :=
      mul_le_mul h1 hx3 hx1.le (by positivity)
    have h3 : (2 * a / Ps) * 3 ≤ 1 := by rw [mul_comm, ← mul_div_assoc, div_le_one hPs]; linarith only [hPa, ha800]
    exact h2.trans h3
  have hbv_bd : ∀ η ∈ Icc (-2 : ℝ) 2, |bv η| ≤ 1 := by
    intro η hη
    obtain ⟨hx1, hx3, _⟩ := hx_pos η hη
    unfold bv; rw [abs_of_nonneg (by positivity)]
    have h2 : a / Ps * (x₀ + η / Ps) ≤ (a / Ps) * 3 := mul_le_mul_of_nonneg_left hx3 (by positivity)
    have h3 : (a / Ps) * 3 ≤ 1 := by rw [mul_comm, ← mul_div_assoc, div_le_one hPs]; linarith only [hPa, ha800]
    exact h2.trans h3
  have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPa, ha800]
  have hgu_bd' : ∀ η ∈ Icc (-2 : ℝ) 2,
      |gu η| ≤ (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P := by
    intro η hη
    obtain ⟨_, _, hxm⟩ := hx_pos η hη
    set x := x₀ + η / Ps
    have hEx := hE_bd x hxm; have hFx := hF_bd x hxm; have hfx := hf_bd x hxm; have hFax := hFa_bd x hxm
    obtain ⟨hcu, hcv⟩ := hchi_bd x hxm
    have hFaU_le : |FaU x| ≤ M_Fa * P := le_trans (by linarith only [abs_nonneg (FaV x)]) hFax
    have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    have hE_lam : |Pr.E x + lam - μ| ≤ 3 * P ^ 2 := by
      have t1 := abs_sub (Pr.E x + lam) μ; have t2 := abs_add_le (Pr.E x) lam
      rw [abs_of_nonneg hμ0] at t1; linarith only [t1, t2, hEx, hlam, hμ1, hP2_1]
    have hl2a : |lam - 2 * a| ≤ 3 * a := by
      have t1 := abs_sub lam (2 * a); rw [abs_of_pos (mul_pos two_pos ha)] at t1; linarith only [t1, hlam, ha800]
    have hnum : |(Pr.E x + lam - μ) * χu x + Pr.F x * χv x +
        c * (lam - 2 * a) * FaU x - 2 * μ * c * f x| ≤
        (103 * M_chi + 3 * a * M_chi * M_Fa + 8 * M_chi) * P := by
      have t1 := abs_sub ((Pr.E x + lam - μ) * χu x + Pr.F x * χv x + c * (lam - 2 * a) * FaU x) (2 * μ * c * f x)
      have t2 := abs_add_le ((Pr.E x + lam - μ) * χu x + Pr.F x * χv x) (c * (lam - 2 * a) * FaU x)
      have t3 := abs_add_le ((Pr.E x + lam - μ) * χu x) (Pr.F x * χv x)
      have hb1 : |(Pr.E x + lam - μ) * χu x| ≤ 3 * M_chi * P := by
        rw [abs_mul]
        calc |Pr.E x + lam - μ| * |χu x| ≤ (3 * P ^ 2) * (M_chi / P) :=
              mul_le_mul hE_lam hcu (abs_nonneg _) (by positivity)
          _ = 3 * M_chi * P := by field_simp [hP.ne']
      have hb2 : |Pr.F x * χv x| ≤ 100 * M_chi * P := by
        rw [abs_mul]
        calc |Pr.F x| * |χv x| ≤ (100 * P ^ 2) * (M_chi / P) :=
              mul_le_mul hFx hcv (abs_nonneg _) (by positivity)
          _ = 100 * M_chi * P := by field_simp [hP.ne']
      have hb3 : |c * (lam - 2 * a) * FaU x| ≤ 3 * a * M_chi * M_Fa * P := by
        rw [abs_mul, abs_mul]
        have h1 : |c| * |lam - 2 * a| * |FaU x| ≤ 3 * a * M_chi * M_Fa := by
          calc |c| * |lam - 2 * a| * |FaU x| ≤ (M_chi / P) * (3 * a) * (M_Fa * P) :=
                mul_le_mul (mul_le_mul hc hl2a (abs_nonneg _) (by positivity)) hFaU_le (abs_nonneg _) (by positivity)
            _ = 3 * a * M_chi * M_Fa := by field_simp [hP.ne']
        exact h1.trans (le_mul_of_one_le_right (by positivity) hP1)
      have hb4 : |2 * μ * c * f x| ≤ 8 * M_chi * P := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ0]
        have h1 : 2 * μ * |c| * |f x| ≤ 8 * M_chi := by
          calc 2 * μ * |c| * |f x| ≤ 2 * 1 * (M_chi / P) * (4 * P) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hμ1 (by norm_num)) hc (abs_nonneg _) (by norm_num))
                  hfx (abs_nonneg _) (by positivity)
            _ = 8 * M_chi := by field_simp [hP.ne']; ring
        exact h1.trans (le_mul_of_one_le_right (by positivity) hP1)
      linarith only [t1, t2, t3, hb1, hb2, hb3, hb4]
    unfold gu; dsimp only
    rw [abs_div, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
    have hdiv_le : P / (ν * Ps ^ 2) ≤ 4 / P := by
      have e : P / (ν * Ps ^ 2) = ν⁻¹ * (P ^ 2 / Ps ^ 2) / P := by field_simp [hν0.ne', hPs.ne', hP.ne']
      have hsq0 : 0 ≤ P ^ 2 / Ps ^ 2 := div_nonneg (sq_nonneg P) (sq_nonneg Ps)
      rw [e]; exact div_le_div_of_nonneg_right (by nlinarith only [hνi, hPPs2, hν0, hsq0]) hP.le
    calc |(Pr.E x + lam - μ) * χu x + Pr.F x * χv x + c * (lam - 2 * a) * FaU x - 2 * μ * c * f x| /
            (ν * Ps ^ 2)
        ≤ ((103 * M_chi + 3 * a * M_chi * M_Fa + 8 * M_chi) * P) / (ν * Ps ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (103 * M_chi + 3 * a * M_chi * M_Fa + 8 * M_chi) * (P / (ν * Ps ^ 2)) := by ring
      _ ≤ (103 * M_chi + 3 * a * M_chi * M_Fa + 8 * M_chi) * (4 / P) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ ≤ _ := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hP]
          have hMM : 0 ≤ M_chi * M_Fa := mul_nonneg hMchi hMFa
          nlinarith only [ha800, hMchi, hMM]
  have hgv_bd : ∀ η ∈ Icc (-2 : ℝ) 2,
      |gv η| ≤ (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P := by
    intro η hη
    obtain ⟨_, _, hxm⟩ := hx_pos η hη
    set x := x₀ + η / Ps
    have hEx := hE_bd x hxm; have hFx := hF_bd x hxm; have hFax := hFa_bd x hxm
    obtain ⟨hcu, hcv⟩ := hchi_bd x hxm
    have hFaV_le : |FaV x| ≤ M_Fa * P := le_trans (by linarith only [abs_nonneg (FaU x)]) hFax
    have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    have hl2a : |lam - 2 * a| ≤ 3 * a := by
      have t1 := abs_sub lam (2 * a); rw [abs_of_pos (mul_pos two_pos ha)] at t1; linarith only [t1, hlam, ha800]
    have hnum : |(lam - ν⁻¹ * Pr.F x) * χv x - ν⁻¹ * Pr.E x * χu x + c * (lam - 2 * a) * FaV x| ≤
        (203 * M_chi + 3 * a * M_chi * M_Fa) * P := by
      have t1 := abs_add_le ((lam - ν⁻¹ * Pr.F x) * χv x - ν⁻¹ * Pr.E x * χu x) (c * (lam - 2 * a) * FaV x)
      have t2 := abs_sub ((lam - ν⁻¹ * Pr.F x) * χv x) (ν⁻¹ * Pr.E x * χu x)
      have hb1 : |(lam - ν⁻¹ * Pr.F x) * χv x| ≤ 201 * M_chi * P := by
        rw [abs_mul]
        have hlamF : |lam - ν⁻¹ * Pr.F x| ≤ 201 * P ^ 2 := by
          have ts := abs_sub lam (ν⁻¹ * Pr.F x)
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)] at ts
          have h1 : ν⁻¹ * |Pr.F x| ≤ 2 * (100 * P ^ 2) := mul_le_mul hνi hFx (abs_nonneg _) (by norm_num)
          linarith only [ts, h1, hlam, hP2_1]
        calc |lam - ν⁻¹ * Pr.F x| * |χv x| ≤ (201 * P ^ 2) * (M_chi / P) :=
              mul_le_mul hlamF hcv (abs_nonneg _) (by positivity)
          _ = 201 * M_chi * P := by field_simp [hP.ne']
      have hb2 : |ν⁻¹ * Pr.E x * χu x| ≤ 2 * M_chi * P := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        calc ν⁻¹ * |Pr.E x| * |χu x| ≤ (2 * P ^ 2) * (M_chi / P) :=
              mul_le_mul (mul_le_mul hνi hEx (abs_nonneg _) (by norm_num)) hcu (abs_nonneg _) (by positivity)
          _ = 2 * M_chi * P := by field_simp [hP.ne']
      have hb3 : |c * (lam - 2 * a) * FaV x| ≤ 3 * a * M_chi * M_Fa * P := by
        rw [abs_mul, abs_mul]
        have h1 : |c| * |lam - 2 * a| * |FaV x| ≤ 3 * a * M_chi * M_Fa := by
          calc |c| * |lam - 2 * a| * |FaV x| ≤ (M_chi / P) * (3 * a) * (M_Fa * P) :=
                mul_le_mul (mul_le_mul hc hl2a (abs_nonneg _) (by positivity)) hFaV_le (abs_nonneg _) (by positivity)
            _ = 3 * a * M_chi * M_Fa := by field_simp [hP.ne']
        exact h1.trans (le_mul_of_one_le_right (by positivity) hP1)
      linarith only [t1, t2, hb1, hb2, hb3]
    unfold gv; dsimp only
    rw [abs_div, abs_of_pos (sq_pos_of_pos hPs)]
    have hdiv_le : P / Ps ^ 2 ≤ 2 / P := by
      have e : P / Ps ^ 2 = (P ^ 2 / Ps ^ 2) / P := by field_simp [hPs.ne', hP.ne']
      rw [e]; exact div_le_div_of_nonneg_right hPPs2 hP.le
    calc |(lam - ν⁻¹ * Pr.F x) * χv x - ν⁻¹ * Pr.E x * χu x + c * (lam - 2 * a) * FaV x| / Ps ^ 2
        ≤ ((203 * M_chi + 3 * a * M_chi * M_Fa) * P) / Ps ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (203 * M_chi + 3 * a * M_chi * M_Fa) * (P / Ps ^ 2) := by ring
      _ ≤ (203 * M_chi + 3 * a * M_chi * M_Fa) * (2 / P) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ ≤ _ := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hP]
          have hMM : 0 ≤ M_chi * M_Fa := mul_nonneg hMchi hMFa
          nlinarith only [ha800, hMchi, hMM]
  -- Check `hu, hu'` and `hv, hv'` satisfy the 2nd-order ODE on `[-2, 2]`
  have hdu : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt hu (hu' η) η := by
    intro η hη
    obtain ⟨hx1, _, _⟩ := hx_pos η hη
    have hd : HasDerivAt χu (χu' (x₀ + η / Ps)) (x₀ + η / Ps) :=
      (hode_u _ hx1).1.sub ((hode_FaU _ hx1).1.const_mul c)
    refine (hd.comp η (hlin η)).congr_deriv ?_
    dsimp only [hu']; ring
  have hdu' : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt hu' (bu η * hu' η + gu η) η := by
    intro η hη
    obtain ⟨hx1, _, _⟩ := hx_pos η hη
    have hd : HasDerivAt χu' _ (x₀ + η / Ps) :=
      (hode_u _ hx1).2.sub ((hode_FaU _ hx1).2.const_mul c)
    refine ((hd.comp η (hlin η)).div_const Ps).congr_deriv ?_
    dsimp only [bu, hu', gu, χu, χv, χu']
    field_simp [hν0.ne', hPs.ne']
    ring
  have hdv : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt hv (hv' η) η := by
    intro η hη
    obtain ⟨hx1, _, _⟩ := hx_pos η hη
    have hd : HasDerivAt χv (χv' (x₀ + η / Ps)) (x₀ + η / Ps) :=
      (hode_v _ hx1).1.sub ((hode_FaV _ hx1).1.const_mul c)
    refine (hd.comp η (hlin η)).congr_deriv ?_
    dsimp only [hv']; ring
  have hdv' : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt hv' (bv η * hv' η + gv η) η := by
    intro η hη
    obtain ⟨hx1, _, _⟩ := hx_pos η hη
    have hd : HasDerivAt χv' _ (x₀ + η / Ps) :=
      (hode_v _ hx1).2.sub ((hode_FaV _ hx1).2.const_mul c)
    refine ((hd.comp η (hlin η)).div_const Ps).congr_deriv ?_
    dsimp only [bv, hv', gv, χu, χv, χv']
    field_simp [hPs.ne']
    ring
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint_u := inner_temp_interior (C := 1) (M := M_chi / P)
    (G := (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P)
    hbu_c h0_mem hbu_bd (fun η hη => (hdu η hη).continuousAt.continuousWithinAt)
    hdu hdu' (fun _ _ => rfl) (fun η hη => (hchi_bd _ (hx_pos η hη).2.2).1) hgu_bd'
  have hint_v := inner_temp_interior (C := 1) (M := M_chi / P)
    (G := (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P)
    hbv_c h0_mem hbv_bd (fun η hη => (hdv η hη).continuousAt.continuousWithinAt)
    hdv hdv' (fun _ _ => rfl) (fun η hη => (hchi_bd _ (hx_pos η hη).2.2).2) hgv_bd
  simp only [hu', hv', zero_div, add_zero, mul_one] at hint_u hint_v
  have hPs_P2 : Ps / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith only [hPs_hi, hP]
  have hconvert : ∀ z : ℝ, |z / Ps| ≤ Real.exp 2 * (2 * (M_chi / P) +
        (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P) →
      |z| ≤ Real.exp 2 * (1220 * M_chi + 24 * a * M_chi * M_Fa) := by
    intro z hz
    rw [abs_div, abs_of_pos hPs, div_le_iff₀ hPs] at hz
    have hmul : Real.exp 2 * (2 * (M_chi / P) + (600 * M_chi + 12 * a * M_chi * M_Fa + 8 * M_chi) / P) * Ps =
        Real.exp 2 * ((610 * M_chi + 12 * a * M_chi * M_Fa) * (Ps / P)) := by
      field_simp [hP.ne']; ring
    rw [hmul] at hz
    have hRHS : (610 * M_chi + 12 * a * M_chi * M_Fa) * (Ps / P) ≤
        1220 * M_chi + 24 * a * M_chi * M_Fa := by
      have h1 := mul_le_mul_of_nonneg_left hPs_P2 (by positivity : 0 ≤ 610 * M_chi + 12 * a * M_chi * M_Fa)
      linarith only [h1]
    exact hz.trans (mul_le_mul_of_nonneg_left hRHS (Real.exp_pos 2).le)
  exact ⟨hconvert _ hint_u, hconvert _ hint_v⟩

set_option maxHeartbeats 1600000 in
/-- Elementary 3-region norm assembly for a pair `(du, dv)` on `(0, ∞)` split at `0 < x_c ≤ x_h ≤ 3/2`.
Produces all Gaussian moments `x2Norm ((1+x)^q du) ((1+x)^q dv) ≤ ... / √P`, `xNuMass ≤ ... * μ`,
and `xNuNorm ≤ ... * √μ`. -/
lemma three_region_pinned_norms {a ν μ P Ps x_c x_h H Mc Ms Mh : ℝ} {du dv : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP1 : 1 ≤ P) (hPs1 : 1 ≤ Ps) (hPsP : |Ps / P - 1| ≤ 1 / 20)
    (hμ_lo : Ps ^ (-(1 / ν)) / 10 ^ 5 ≤ μ) (hμ_hi : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)))
    (hm1_lo : 1 / 120 ≤ Ps * Real.exp (-(a / 2)))
    (hm1_hi : Ps * Real.exp (-(a / 2)) ≤ 120 * a ^ 2)
    (hH1 : 1 ≤ H) (hMc : 0 ≤ Mc) (hMs : 0 ≤ Ms) (hMh : 0 ≤ Mh)
    (hxc0 : 0 < x_c) (hxc1 : x_c ≤ 1) (hxch : x_c ≤ x_h) (hxh_lo : 1 ≤ x_h) (hxh_hi : x_h ≤ 3 / 2)
    (haxc : a * (1 - x_c ^ 2) ≤ 2)
    (hdu_m : AEStronglyMeasurable du (volume.restrict (Ioi 0)))
    (hdv_m : AEStronglyMeasurable dv (volume.restrict (Ioi 0)))
    (hcold : ∀ x ∈ Icc 0 x_c, gwNu a ν x * |du x| ≤ Mc * μ ∧ gw a x * |dv x| ≤ Mc / P)
    (hstrip : ∀ x ∈ Icc x_c x_h, |du x| + |dv x| ≤ Ms)
    (hhot : ∀ x ≥ x_h, |du x| ≤ Mh * P ^ (-H) * (1 + x) ^ 3 ∧ |dv x| ≤ Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3) :
    (∀ q : ℕ,
      let Mq := ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * q + 6) * gw 1 x
      IntegrableOn (fun x => ((1 + x) ^ q * du x) ^ 2 * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => ((1 + x) ^ q * dv x) ^ 2 * gw a x) (Ioi 0) ∧
      x2Norm a (fun x => (1 + x) ^ q * du x) (fun x => (1 + x) ^ q * dv x) ≤
        √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 +
          3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 +
          2 * Mh ^ 2 * Mq) / √P) ∧
    (IntegrableOn (fun x => |du x| * gwNu a ν x) (Ioi 0) ∧
      xNuMass a ν du ≤
        (Mc + (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms + Mh * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x)) * μ) ∧
    (IntegrableOn (fun x => du x ^ 2 * gwNu a ν x) (Ioi 0) ∧
      xNuNorm a ν du ≤
        √(120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 +
          (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms ^ 2 + Mh ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x)) * √μ) := by
  have ha0 : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lo
  have hPs_lo : 19 / 20 * P ≤ Ps := by
    have h1 := (abs_le.mp hPsP).1; rw [le_sub_iff_add_le, le_div_iff₀ hP0] at h1; linarith only [h1]
  have hPs_hi : Ps ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
  have hL_ge : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
  have hL_le : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
  have hea_hi : Real.exp (a / 2) ≤ 120 * Ps := by
    have h1 := mul_le_mul_of_nonneg_right hm1_lo (Real.exp_pos (a / 2)).le
    have e : Ps * Real.exp (-(a / 2)) * Real.exp (a / 2) = Ps := by rw [mul_assoc, ← Real.exp_add]; simp
    rw [e] at h1; linarith only [h1]
  -- Cold weight lower bounds for `x ∈ [0, x_c] ⊆ [0, 1]`
  have hgw_inv_cold : ∀ x ∈ Icc 0 x_c, (gw a x)⁻¹ ≤ 120 * Ps := by
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 (hx.2.trans hxc1)
    have h1 : Real.exp (-(a / 2)) ≤ gw a x := by
      unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [hx2, ha800]
    calc (gw a x)⁻¹ ≤ (Real.exp (-(a / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
      _ = Real.exp (a / 2) := by rw [Real.exp_neg, inv_inv]
      _ ≤ 120 * Ps := hea_hi
  have hgwNu_inv_cold : ∀ x ∈ Icc 0 x_c, (gwNu a ν x)⁻¹ ≤ 120 ^ 2 * Ps ^ (1 / ν) := by
    intro x hx
    have hgw_eq : gwNu a ν x = gw a x ^ (1 / ν) := by
      unfold gwNu gw; rw [← Real.exp_mul]; congr 1; ring
    rw [hgw_eq, ← Real.inv_rpow (gw_pos a x).le]
    have h1 : (gw a x)⁻¹ ^ (1 / ν) ≤ (120 * Ps) ^ (1 / ν) :=
      Real.rpow_le_rpow (inv_nonneg.mpr (gw_pos a x).le) (hgw_inv_cold x hx) (by positivity)
    rw [Real.mul_rpow (by norm_num) hPs0.le] at h1
    have h120 : (120 : ℝ) ^ (1 / ν) ≤ 120 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hL_le
    rw [show (120 : ℝ) ^ (2 : ℝ) = 120 ^ 2 by norm_num] at h120
    exact h1.trans (mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hPs0.le _))
  -- Strip weight upper bounds for `x ≥ x_c`: `gw a x ≤ 400 * a^2 / Ps` and `gwNu a ν x ≤ (400 a^2)^2 * 10^5 * μ`
  have hgw_xc : gw a x_c ≤ 400 * a ^ 2 / Ps := by
    have h1 : gw a x_c = Real.exp (a * (1 - x_c ^ 2) / 2) * Real.exp (-(a / 2)) := by
      unfold gw; rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (a * (1 - x_c ^ 2) / 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith only [haxc])).trans Real.exp_one_lt_d9.le |>.trans (by norm_num)
    have h2 : Real.exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := (le_div_iff₀ hPs0).mpr (by linarith only [hm1_hi])
    rw [h1]
    calc Real.exp (a * (1 - x_c ^ 2) / 2) * Real.exp (-(a / 2))
        ≤ 3 * (120 * a ^ 2 / Ps) := mul_le_mul he1 h2 (Real.exp_pos _).le (by norm_num)
      _ ≤ 400 * a ^ 2 / Ps := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hPs0]; nlinarith only [ha800]
  have hgw_ge_xc : ∀ x ≥ x_c, gw a x ≤ 400 * a ^ 2 / Ps := by
    intro x hx
    have h1 : gw a x ≤ gw a x_c := by
      unfold gw; apply Real.exp_le_exp.mpr
      have hsq : x_c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc0.le hx 2
      nlinarith only [hsq, ha0]
    exact h1.trans hgw_xc
  have hgwNu_ge_xc : ∀ x ≥ x_c, gwNu a ν x ≤ (400 * a ^ 2) ^ 2 * 10 ^ 5 * μ := by
    intro x hx
    have hgw_eq : gwNu a ν x = gw a x ^ (1 / ν) := by
      unfold gwNu gw; rw [← Real.exp_mul]; congr 1; ring
    rw [hgw_eq]
    have h1 : gw a x ^ (1 / ν) ≤ (400 * a ^ 2 / Ps) ^ (1 / ν) :=
      Real.rpow_le_rpow (gw_pos a x).le (hgw_ge_xc x hx) (by positivity)
    rw [Real.div_rpow (by positivity) hPs0.le, div_eq_mul_inv ((400 * a ^ 2) ^ _), ← Real.rpow_neg hPs0.le] at h1
    have ha400 : 1 ≤ 400 * a ^ 2 := by nlinarith only [ha800]
    have h2 : (400 * a ^ 2) ^ (1 / ν) ≤ (400 * a ^ 2) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha400 hL_le
    rw [show (400 * a ^ 2) ^ (2 : ℝ) = (400 * a ^ 2) ^ 2 by norm_num] at h2
    have h3 : Ps ^ (-(1 / ν)) ≤ 10 ^ 5 * μ := by linarith only [hμ_lo]
    calc gw a x ^ (1 / ν) ≤ (400 * a ^ 2) ^ (1 / ν) * Ps ^ (-(1 / ν)) := h1
      _ ≤ (400 * a ^ 2) ^ 2 * (10 ^ 5 * μ) := mul_le_mul h2 h3 (Real.rpow_nonneg hPs0.le _) (by positivity)
      _ = (400 * a ^ 2) ^ 2 * 10 ^ 5 * μ := by ring
  -- Also on `x ≥ x_h ≥ 1`: `gwNu a ν x ≤ (400 * a^2)^2 * 10^5 * μ * gw 1 x` (actually even better: `exp(1/2)` factor!)
  have hgwNu_hot : ∀ x ≥ x_h, gwNu a ν x ≤ (400 * a ^ 2) ^ 2 * 10 ^ 5 * μ * gw 1 x := by
    intro x hx
    have hx1 : 1 ≤ x := hxh_lo.trans hx
    -- `gwNu a ν x = exp(-(a/ν - 1) x² / 2) * gw 1 x ≤ exp(-(a/ν - 1) / 2) * gw 1 x = e^{1/2} * gwNu a ν 1 * gw 1 x`
    -- Even better: `gwNu a ν 1 = exp(-a/(2ν)) = (exp(-a/2))^{1/ν} ≤ (120 a² / Ps)^{1/ν} ≤ (120 a²)² * 10^5 * μ`,
    -- and `e^{1/2} * 120² ≤ 2 * 14400 = 28800 ≤ 400² = 160000`!
    have hsplit : gwNu a ν x = Real.exp (-((a / ν - 1) * x ^ 2) / 2) * gw 1 x := by
      unfold gwNu gw; rw [← Real.exp_add]; congr 1; ring
    have ha_nu : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha800, hν2]
    have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    have hdec : Real.exp (-((a / ν - 1) * x ^ 2) / 2) ≤ Real.exp (1 / 2) * gwNu a ν 1 := by
      have e : Real.exp (1 / 2) * gwNu a ν 1 = Real.exp (-((a / ν - 1) * 1) / 2) := by
        unfold gwNu; rw [← Real.exp_add]; congr 1; ring
      rw [e]; apply Real.exp_le_exp.mpr
      have : (a / ν - 1) * 1 ≤ (a / ν - 1) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hx2 (by linarith only [ha_nu])
      linarith only [this]
    have h120_nu : gwNu a ν 1 ≤ (120 * a ^ 2) ^ 2 * 10 ^ 5 * μ := by
      have he : gwNu a ν 1 = (Real.exp (-(a / 2))) ^ (1 / ν) := by
        unfold gwNu; rw [← Real.exp_mul]; congr 1; ring
      rw [he]
      have h1 : Real.exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := (le_div_iff₀ hPs0).mpr (by linarith only [hm1_hi])
      have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by positivity : 0 ≤ 1 / ν)
      rw [Real.div_rpow (by positivity) hPs0.le, div_eq_mul_inv ((120 * a ^ 2) ^ _), ← Real.rpow_neg hPs0.le] at h2
      have h3 : (120 * a ^ 2) ^ (1 / ν) ≤ (120 * a ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith only [ha800]) hL_le
      rw [show (120 * a ^ 2) ^ (2 : ℝ) = (120 * a ^ 2) ^ 2 by norm_num] at h3
      have h4 : Ps ^ (-(1 / ν)) ≤ 10 ^ 5 * μ := by linarith only [hμ_lo]
      calc Real.exp (-(a / 2)) ^ (1 / ν)
          ≤ (120 * a ^ 2) ^ (1 / ν) * Ps ^ (-(1 / ν)) := h2
        _ ≤ (120 * a ^ 2) ^ 2 * (10 ^ 5 * μ) := mul_le_mul h3 h4 (Real.rpow_nonneg hPs0.le _) (by positivity)
        _ = (120 * a ^ 2) ^ 2 * 10 ^ 5 * μ := by ring
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := exp_half_lt_two.le
    have hcoef : Real.exp (1 / 2) * ((120 * a ^ 2) ^ 2 * 10 ^ 5 * μ) ≤ (400 * a ^ 2) ^ 2 * 10 ^ 5 * μ := by
      have h1 : Real.exp (1 / 2) * (120 * a ^ 2) ^ 2 ≤ 2 * (120 * a ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right he12 (sq_nonneg _)
      have h2 : 2 * (120 * a ^ 2) ^ 2 ≤ (400 * a ^ 2) ^ 2 := by nlinarith only [sq_nonneg (a ^ 2)]
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity : 0 ≤ 10 ^ 5 * μ)
      linarith only [h3]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hdec.trans ((mul_le_mul_of_nonneg_left h120_nu (Real.exp_pos _).le).trans hcoef))
      (gw_pos 1 x).le
  -- Pointwise bounds on `du^2 * gw a`, `dv^2 * gw a`, `|du| * gwNu`, `du^2 * gwNu` on the 3 intervals
  have hcold_u2 : ∀ x ∈ Icc 0 x_c, du x ^ 2 * gw a x ≤ 2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 * Mc ^ 2 / P := by
    intro x hx
    have h1 := (hcold x hx).1
    have hgwNu_pos : 0 < gwNu a ν x := Real.exp_pos _
    have hdu_sq : du x ^ 2 ≤ (Mc * μ) ^ 2 * (gwNu a ν x)⁻¹ ^ 2 := by
      have hle : |du x| ≤ Mc * μ * (gwNu a ν x)⁻¹ := by
        rw [mul_comm (gwNu a ν x) _] at h1; exact (le_mul_inv_iff₀ hgwNu_pos).mpr h1
      rw [← sq_abs (du x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (by rw [mul_pow])
    have hrat : (gwNu a ν x)⁻¹ ^ 2 * gw a x = (gw a x)⁻¹ ^ (2 / ν - 1) := by
      have hg0 := (gw_pos a x)
      have hgw_eq : gwNu a ν x = gw a x ^ (1 / ν) := by unfold gwNu gw; rw [← Real.exp_mul]; congr 1; ring
      rw [hgw_eq, ← Real.inv_rpow hg0.le, ← Real.rpow_natCast ((gw a x)⁻¹ ^ (1 / ν)) 2,
        ← Real.rpow_mul (inv_nonneg.mpr hg0.le), show (1 / ν) * (2 : ℕ) = 2 / ν by push_cast; ring]
      conv_lhs => rhs; rw [show gw a x = ((gw a x)⁻¹) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_inv]]
      rw [← Real.rpow_add (inv_pos.mpr hg0), ← sub_eq_add_neg]
    have h2ν : 2 / ν = 2 * (1 / ν) := by ring
    have h2ν1_nn : 0 ≤ 2 / ν - 1 := by linarith only [hL_ge, h2ν]
    have h2ν1_le : 2 / ν - 1 ≤ 3 := by linarith only [hL_le, h2ν]
    have hrat_bd : (gwNu a ν x)⁻¹ ^ 2 * gw a x ≤ 120 ^ 3 * Ps ^ (2 / ν) / Ps := by
      rw [hrat]
      have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (gw_pos a x).le) (hgw_inv_cold x hx) h2ν1_nn
      rw [Real.mul_rpow (by norm_num) hPs0.le] at h1
      have h120 : (120 : ℝ) ^ (2 / ν - 1) ≤ 120 ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2ν1_le
      rw [show (120 : ℝ) ^ (3 : ℝ) = 120 ^ 3 by norm_num] at h120
      have hPs_eq : Ps ^ (2 / ν - 1) = Ps ^ (2 / ν) / Ps := by
        rw [Real.rpow_sub hPs0, Real.rpow_one]
      rw [hPs_eq] at h1
      refine h1.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hPs0.le _)) hPs0.le
    have hμ2_Ps : μ ^ 2 * Ps ^ (2 / ν) ≤ (10 ^ 5 * a ^ 6) ^ 2 := by
      have h1 : μ ^ 2 ≤ (10 ^ 5 * a ^ 6) ^ 2 * (Ps ^ (-(1 / ν))) ^ 2 := by
        calc μ ^ 2 ≤ (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) ^ 2 := pow_le_pow_left₀ hμ0.le hμ_hi 2
          _ = (10 ^ 5 * a ^ 6) ^ 2 * (Ps ^ (-(1 / ν))) ^ 2 := mul_pow _ _ 2
      have he : (Ps ^ (-(1 / ν))) ^ 2 * Ps ^ (2 / ν) = 1 := by
        rw [← Real.rpow_natCast (Ps ^ (-(1 / ν))) 2, ← Real.rpow_mul hPs0.le, ← Real.rpow_add hPs0]
        convert Real.rpow_zero Ps using 2; push_cast; ring
      calc μ ^ 2 * Ps ^ (2 / ν)
          ≤ ((10 ^ 5 * a ^ 6) ^ 2 * (Ps ^ (-(1 / ν))) ^ 2) * Ps ^ (2 / ν) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hPs0.le _)
        _ = (10 ^ 5 * a ^ 6) ^ 2 * ((Ps ^ (-(1 / ν))) ^ 2 * Ps ^ (2 / ν)) := by ring
        _ = (10 ^ 5 * a ^ 6) ^ 2 := by rw [he, mul_one]
    have hPP : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hPs_lo, hP0]
    calc du x ^ 2 * gw a x
        ≤ ((Mc * μ) ^ 2 * (gwNu a ν x)⁻¹ ^ 2) * gw a x := mul_le_mul_of_nonneg_right hdu_sq (gw_pos a x).le
      _ = Mc ^ 2 * μ ^ 2 * ((gwNu a ν x)⁻¹ ^ 2 * gw a x) := by ring
      _ ≤ Mc ^ 2 * μ ^ 2 * (120 ^ 3 * Ps ^ (2 / ν) / Ps) := mul_le_mul_of_nonneg_left hrat_bd (by positivity)
      _ = 120 ^ 3 * Mc ^ 2 * (μ ^ 2 * Ps ^ (2 / ν)) / Ps := by ring
      _ ≤ 120 ^ 3 * Mc ^ 2 * (10 ^ 5 * a ^ 6) ^ 2 / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2_Ps (by positivity)) hPs0.le
      _ = (120 ^ 3 * 10 ^ 10 * a ^ 12 * Mc ^ 2) * (1 / Ps) := by ring
      _ ≤ (120 ^ 3 * 10 ^ 10 * a ^ 12 * Mc ^ 2) * (2 / P) := mul_le_mul_of_nonneg_left hPP (by positivity)
      _ = 2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 * Mc ^ 2 / P := by ring
  have hcold_v2 : ∀ x ∈ Icc 0 x_c, dv x ^ 2 * gw a x ≤ 240 * Mc ^ 2 / P := by
    intro x hx
    have h1 := (hcold x hx).2
    have hdv_sq : dv x ^ 2 ≤ (Mc / P) ^ 2 * (gw a x)⁻¹ ^ 2 := by
      have hle : |dv x| ≤ Mc / P * (gw a x)⁻¹ := by
        rw [mul_comm (gw a x) _] at h1; exact (le_mul_inv_iff₀ (gw_pos a x)).mpr h1
      rw [← sq_abs (dv x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (by rw [mul_pow])
    have he : (gw a x)⁻¹ ^ 2 * gw a x = (gw a x)⁻¹ := by field_simp [(gw_pos a x).ne']
    have hPsP2 : Ps / P ≤ 2 := by rw [div_le_iff₀ hP0]; linarith only [hPs_hi, hP0]
    calc dv x ^ 2 * gw a x
        ≤ ((Mc / P) ^ 2 * (gw a x)⁻¹ ^ 2) * gw a x := mul_le_mul_of_nonneg_right hdv_sq (gw_pos a x).le
      _ = (Mc / P) ^ 2 * (gw a x)⁻¹ := by rw [mul_assoc, he]
      _ ≤ (Mc / P) ^ 2 * (120 * Ps) := mul_le_mul_of_nonneg_left (hgw_inv_cold x hx) (sq_nonneg _)
      _ = 120 * Mc ^ 2 * (Ps / P) / P := by field_simp [hP0.ne']
      _ ≤ 120 * Mc ^ 2 * 2 / P := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPsP2 (by positivity)) hP0.le
      _ = 240 * Mc ^ 2 / P := by ring
  have hcold_u2_nu : ∀ x ∈ Icc 0 x_c, du x ^ 2 * gwNu a ν x ≤ 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 * μ := by
    intro x hx
    have h1 := (hcold x hx).1
    have hgwNu_pos : 0 < gwNu a ν x := Real.exp_pos _
    have hdu_sq : du x ^ 2 ≤ (Mc * μ) ^ 2 * (gwNu a ν x)⁻¹ ^ 2 := by
      have hle : |du x| ≤ Mc * μ * (gwNu a ν x)⁻¹ := by
        rw [mul_comm (gwNu a ν x) _] at h1; exact (le_mul_inv_iff₀ hgwNu_pos).mpr h1
      rw [← sq_abs (du x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (by rw [mul_pow])
    have he : (gwNu a ν x)⁻¹ ^ 2 * gwNu a ν x = (gwNu a ν x)⁻¹ := by field_simp [hgwNu_pos.ne']
    have hμPs : μ * Ps ^ (1 / ν) ≤ 10 ^ 5 * a ^ 6 := by
      have hcancel : Ps ^ (-(1 / ν)) * Ps ^ (1 / ν) = 1 := by
        rw [← Real.rpow_add hPs0]; simp
      calc μ * Ps ^ (1 / ν) ≤ (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) * Ps ^ (1 / ν) :=
            mul_le_mul_of_nonneg_right hμ_hi (Real.rpow_nonneg hPs0.le _)
        _ = 10 ^ 5 * a ^ 6 * (Ps ^ (-(1 / ν)) * Ps ^ (1 / ν)) := by ring
        _ = 10 ^ 5 * a ^ 6 := by rw [hcancel, mul_one]
    calc du x ^ 2 * gwNu a ν x
        ≤ ((Mc * μ) ^ 2 * (gwNu a ν x)⁻¹ ^ 2) * gwNu a ν x := mul_le_mul_of_nonneg_right hdu_sq hgwNu_pos.le
      _ = Mc ^ 2 * μ * (μ * (gwNu a ν x)⁻¹) := by rw [mul_assoc, he]; ring
      _ ≤ Mc ^ 2 * μ * (μ * (120 ^ 2 * Ps ^ (1 / ν))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgwNu_inv_cold x hx) hμ0.le) (by positivity)
      _ = 120 ^ 2 * Mc ^ 2 * μ * (μ * Ps ^ (1 / ν)) := by ring
      _ ≤ 120 ^ 2 * Mc ^ 2 * μ * (10 ^ 5 * a ^ 6) :=
          mul_le_mul_of_nonneg_left hμPs (by positivity)
      _ = 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 * μ := by ring
  have hsplit_int : ∀ {F : ℝ → ℝ}, (∀ x > 0, 0 ≤ F x) →
      IntegrableOn F (Ioc 0 x_c) → IntegrableOn F (Ioc x_c x_h) → IntegrableOn F (Ioi x_h) →
      IntegrableOn F (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), F x =
        (∫ x in Ioc 0 x_c, F x) + (∫ x in Ioc x_c x_h, F x) + (∫ x in Ioi x_h, F x) := by
    intro F _ h1 h2 h3
    have hu12 : Ioc 0 x_c ∪ Ioc x_c x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxc0.le hxch
    have hd12 : Disjoint (Ioc 0 x_c) (Ioc x_c x_h) := Ioc_disjoint_Ioc_of_le le_rfl
    have h12 : IntegrableOn F (Ioc 0 x_h) := hu12 ▸ h1.union h2
    have hu123 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (hxc0.le.trans hxch)
    have hd123 : Disjoint (Ioc 0 x_h) (Ioi x_h) := Ioc_disjoint_Ioi_same
    have hall : IntegrableOn F (Ioi 0) := hu123 ▸ h12.union h3
    refine ⟨hall, ?_⟩
    rw [← hu123, setIntegral_union hd123 measurableSet_Ioi h12 h3,
      ← hu12, setIntegral_union hd12 measurableSet_Ioc h1 h2]
  have hP_H_le : P ^ (-H) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH1])
  have hP_H_le1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH1])
  have hgw_le1 : ∀ x : ℝ, gw a x ≤ gw 1 x := fun x => by
    unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, ha800]
  have hPP2 : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hPs_lo, hP0]
  have hxc_xh_len : x_h - x_c ≤ 2 := by linarith only [hxc0, hxh_hi]
  have hgwNu_nn : ∀ y : ℝ, 0 ≤ gwNu a ν y := fun y => (Real.exp_pos _).le
  refine ⟨fun q => ?_, ?_, ?_⟩
  · -- Part 1: weighted `X²` norm of order `q`
    set Mq := ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * q + 6) * gw 1 x
    have hMq_int : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q + 6) * gw 1 x) (Ioi 0) := by
      let n : ℕ := 2 * q + 6
      have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
      exact h.congr_fun (fun x _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
    have hmeas_u : AEStronglyMeasurable (fun x => ((1 + x) ^ q * du x) ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
      (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable.mul hdu_m).pow 2).mul
        (continuous_gw a).aestronglyMeasurable
    have hmeas_v : AEStronglyMeasurable (fun x => ((1 + x) ^ q * dv x) ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
      (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable.mul hdv_m).pow 2).mul
        (continuous_gw a).aestronglyMeasurable
    have hmeas_sum : AEStronglyMeasurable
        (fun x => (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x) (volume.restrict (Ioi 0)) :=
      ((((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable.mul hdu_m).pow 2).add
        (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable.mul hdv_m).pow 2)).mul
        (continuous_gw a).aestronglyMeasurable
    have hdom_cold : ∀ x ∈ Ioc 0 x_c,
        (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
          2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P := by
      intro x hx
      have hxm : x ∈ Icc 0 x_c := ⟨hx.1.le, hx.2⟩
      have h1x : (1 + x) ^ (2 * q) ≤ 2 ^ (2 * q) :=
        pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2, hxc1]) (2 * q)
      have heq : (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x =
          (1 + x) ^ (2 * q) * (du x ^ 2 * gw a x + dv x ^ 2 * gw a x) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm q 2]; ring
      rw [heq]
      have hsum : du x ^ 2 * gw a x + dv x ^ 2 * gw a x ≤
          (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P := by
        calc du x ^ 2 * gw a x + dv x ^ 2 * gw a x
            ≤ 2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 * Mc ^ 2 / P + 240 * Mc ^ 2 / P :=
              add_le_add (hcold_u2 x hxm) (hcold_v2 x hxm)
          _ = (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P := by ring
      calc (1 + x) ^ (2 * q) * (du x ^ 2 * gw a x + dv x ^ 2 * gw a x)
          ≤ 2 ^ (2 * q) * ((2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P) :=
            mul_le_mul h1x hsum (add_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)
              (mul_nonneg (sq_nonneg _) (gw_pos a x).le)) (by positivity)
        _ = 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P := by ring
    have hdom_strip : ∀ x ∈ Ioc x_c x_h,
        (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
          3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P := by
      intro x hx
      have hxm : x ∈ Icc x_c x_h := ⟨hx.1.le, hx.2⟩
      have h1x : (1 + x) ^ (2 * q) ≤ 3 ^ (2 * q) :=
        pow_le_pow_left₀ (by linarith only [hxc0, hx.1]) (by linarith only [hx.2, hxh_hi]) (2 * q)
      have hsq : du x ^ 2 + dv x ^ 2 ≤ Ms ^ 2 := by
        have hs := hstrip x hxm
        have h1 : du x ^ 2 + dv x ^ 2 ≤ (|du x| + |dv x|) ^ 2 := by
          have : du x ^ 2 = |du x| ^ 2 := (sq_abs _).symm
          have : dv x ^ 2 = |dv x| ^ 2 := (sq_abs _).symm
          nlinarith only [this, ‹du x ^ 2 = |du x| ^ 2›, abs_nonneg (du x), abs_nonneg (dv x)]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hs 2)
      have hgw : gw a x ≤ 800 * a ^ 2 / P := by
        calc gw a x ≤ 400 * a ^ 2 / Ps := hgw_ge_xc x hxm.1
          _ = 400 * a ^ 2 * (1 / Ps) := by ring
          _ ≤ 400 * a ^ 2 * (2 / P) := mul_le_mul_of_nonneg_left hPP2 (by positivity)
          _ = 800 * a ^ 2 / P := by ring
      have heq : (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x =
          (1 + x) ^ (2 * q) * (du x ^ 2 + dv x ^ 2) * gw a x := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm q 2]; ring
      rw [heq]
      calc (1 + x) ^ (2 * q) * (du x ^ 2 + dv x ^ 2) * gw a x
          ≤ (3 ^ (2 * q) * Ms ^ 2) * (800 * a ^ 2 / P) :=
            mul_le_mul (mul_le_mul h1x hsq (by positivity) (by positivity)) hgw (gw_pos a x).le (by positivity)
        _ = 3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P := by ring
    have hdom_hot : ∀ x ∈ Ioi x_h,
        (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
          (2 * Mh ^ 2 / P) * ((1 + x) ^ (2 * q + 6) * gw 1 x) := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith only [hxh_lo, mem_Ioi.mp hx]
      obtain ⟨hhu, hhv⟩ := hhot x (le_of_lt hx)
      have hdu_le : |du x| ≤ Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3 :=
        hhu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H_le hMh) (by positivity))
      have hP2_le : (P ^ (-1 : ℝ)) ^ 2 ≤ 1 / P := by
        rw [Real.rpow_neg_one, inv_pow, one_div]
        exact inv_anti₀ hP0 (by nlinarith only [hP1])
      have hsq_u : du x ^ 2 ≤ Mh ^ 2 / P * (1 + x) ^ 6 := by
        rw [← sq_abs (du x)]
        calc |du x| ^ 2 ≤ (Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdu_le 2
          _ = Mh ^ 2 * (P ^ (-1 : ℝ)) ^ 2 * (1 + x) ^ 6 := by ring
          _ ≤ Mh ^ 2 * (1 / P) * (1 + x) ^ 6 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2_le (sq_nonneg _)) (by positivity)
          _ = Mh ^ 2 / P * (1 + x) ^ 6 := by ring
      have hsq_v : dv x ^ 2 ≤ Mh ^ 2 / P * (1 + x) ^ 6 := by
        rw [← sq_abs (dv x)]
        calc |dv x| ^ 2 ≤ (Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhv 2
          _ = Mh ^ 2 * (P ^ (-1 : ℝ)) ^ 2 * (1 + x) ^ 6 := by ring
          _ ≤ Mh ^ 2 * (1 / P) * (1 + x) ^ 6 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2_le (sq_nonneg _)) (by positivity)
          _ = Mh ^ 2 / P * (1 + x) ^ 6 := by ring
      have heq : (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x =
          (1 + x) ^ (2 * q) * (du x ^ 2 + dv x ^ 2) * gw a x := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm q 2]; ring
      rw [heq]
      have hpow : (1 + x) ^ (2 * q) * (1 + x) ^ 6 = (1 + x) ^ (2 * q + 6) := by rw [pow_add]
      calc (1 + x) ^ (2 * q) * (du x ^ 2 + dv x ^ 2) * gw a x
          ≤ (1 + x) ^ (2 * q) * (2 * (Mh ^ 2 / P) * (1 + x) ^ 6) * gw 1 x :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hsq_u, hsq_v]) (by positivity))
              (hgw_le1 x) (gw_pos a x).le (by positivity)
        _ = (2 * Mh ^ 2 / P) * ((1 + x) ^ (2 * q) * (1 + x) ^ 6 * gw 1 x) := by ring
        _ = (2 * Mh ^ 2 / P) * ((1 + x) ^ (2 * q + 6) * gw 1 x) := by rw [hpow]
    have hi_cold : IntegrableOn (fun x => (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x) (Ioc 0 x_c) :=
      (integrableOn_const (C := 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P) (by simp)).mono'
        (hmeas_sum.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]; exact hdom_cold x hx))
    have hi_strip : IntegrableOn (fun x => (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x) (Ioc x_c x_h) :=
      (integrableOn_const (C := 3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P) (by simp)).mono'
        (hmeas_sum.mono_set (fun _ ht => lt_of_lt_of_le hxc0 ht.1.le))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]; exact hdom_strip x hx))
    have hi_hot : IntegrableOn (fun x => (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x) (Ioi x_h) :=
      ((hMq_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul (2 * Mh ^ 2 / P)).mono'
        (hmeas_sum.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo])))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]; exact hdom_hot x hx))
    obtain ⟨hi_all, hsum_eq⟩ := hsplit_int (fun x _ => mul_nonneg (by positivity) (gw_pos a x).le)
      hi_cold hi_strip hi_hot
    have hi_u : IntegrableOn (fun x => ((1 + x) ^ q * du x) ^ 2 * gw a x) (Ioi 0) :=
      hi_all.mono' hmeas_u ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg ((1 + x) ^ q * dv x)]) (gw_pos a x).le))
    have hi_v : IntegrableOn (fun x => ((1 + x) ^ q * dv x) ^ 2 * gw a x) (Ioi 0) :=
      hi_all.mono' hmeas_v ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg ((1 + x) ^ q * du x)]) (gw_pos a x).le))
    refine ⟨hi_u, hi_v, ?_⟩
    have hb1 : ∫ x in Ioc 0 x_c, (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
        2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P := by
      have hle := setIntegral_mono_on hi_cold (integrableOn_const (by simp)) measurableSet_Ioc hdom_cold
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0.le, sub_zero] at hle
      exact hle.trans (mul_le_of_le_one_left (by positivity) hxc1)
    have hb2 : ∫ x in Ioc x_c x_h, (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
        3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 / P := by
      have hle := setIntegral_mono_on hi_strip (integrableOn_const (by simp)) measurableSet_Ioc hdom_strip
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxch] at hle
      have hmul : (x_h - x_c) * (3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P) ≤
          2 * (3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P) :=
        mul_le_mul_of_nonneg_right hxc_xh_len (by positivity)
      have he : 2 * (3 ^ (2 * q) * 800 * a ^ 2 * Ms ^ 2 / P) = 3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 / P := by ring
      linarith only [hle, hmul, he]
    have hb3 : ∫ x in Ioi x_h, (((1 + x) ^ q * du x) ^ 2 + ((1 + x) ^ q * dv x) ^ 2) * gw a x ≤
        2 * Mh ^ 2 * Mq / P := by
      have hle := setIntegral_mono_on hi_hot
        ((hMq_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul (2 * Mh ^ 2 / P))
        measurableSet_Ioi hdom_hot
      rw [integral_const_mul] at hle
      have hsub : ∫ x in Ioi x_h, (1 + x) ^ (2 * q + 6) * gw 1 x ≤ Mq :=
        setIntegral_mono_set hMq_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
            mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le))
          (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [hxh_lo])))
      calc _ ≤ (2 * Mh ^ 2 / P) * Mq := hle.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = 2 * Mh ^ 2 * Mq / P := by ring
    unfold x2Norm
    rw [hsum_eq, ← Real.sqrt_div' _ hP0.le]
    apply Real.sqrt_le_sqrt
    have hdiv_add : (2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 +
        3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 + 2 * Mh ^ 2 * Mq) / P =
        2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 / P +
        3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 / P + 2 * Mh ^ 2 * Mq / P := by ring
    rw [hdiv_add]; linarith only [hb1, hb2, hb3]
  · -- Part 2: `xNuMass a ν du`
    have hM3_int : IntegrableOn (fun x : ℝ => (1 + x) ^ 3 * gw 1 x) (Ioi 0) := by
      let n : ℕ := 3
      have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
      exact h.congr_fun (fun x _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun x => |du x| * gwNu a ν x) (volume.restrict (Ioi 0)) :=
      hdu_m.norm.mul (by unfold gwNu; fun_prop : Continuous (gwNu a ν)).aestronglyMeasurable
    have hd1 : ∀ x ∈ Ioc 0 x_c, |du x| * gwNu a ν x ≤ Mc * μ := fun x hx => by
      rw [mul_comm]; exact (hcold x ⟨hx.1.le, hx.2⟩).1
    have hd2 : ∀ x ∈ Ioc x_c x_h, |du x| * gwNu a ν x ≤ (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms * μ := fun x hx => by
      have h1 : |du x| ≤ Ms := le_trans (by linarith only [abs_nonneg (dv x)]) (hstrip x ⟨hx.1.le, hx.2⟩)
      have h2 := hgwNu_ge_xc x hx.1.le
      calc |du x| * gwNu a ν x ≤ Ms * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * μ) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le hMs
        _ = (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms * μ := by ring
    have hd3 : ∀ x ∈ Ioi x_h, |du x| * gwNu a ν x ≤
        ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh * μ) * ((1 + x) ^ 3 * gw 1 x) := fun x hx => by
      have hx0 : 0 ≤ x := by linarith only [hxh_lo, mem_Ioi.mp hx]
      have h1 : |du x| ≤ Mh * (1 + x) ^ 3 :=
        (hhot x (le_of_lt hx)).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hMh hP_H_le1) (by positivity))
      have h2 := hgwNu_hot x (le_of_lt hx)
      calc |du x| * gwNu a ν x ≤ (Mh * (1 + x) ^ 3) * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * μ * gw 1 x) :=
            mul_le_mul h1 h2 (hgwNu_nn x) (by positivity)
        _ = ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh * μ) * ((1 + x) ^ 3 * gw 1 x) := by ring
    have hi1 : IntegrableOn (fun x => |du x| * gwNu a ν x) (Ioc 0 x_c) :=
      (integrableOn_const (C := Mc * μ) (by simp)).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgwNu_nn x))]; exact hd1 x hx))
    have hi2 : IntegrableOn (fun x => |du x| * gwNu a ν x) (Ioc x_c x_h) :=
      (integrableOn_const (C := (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms * μ) (by simp)).mono'
        (hmeas.mono_set (fun _ ht => lt_of_lt_of_le hxc0 ht.1.le))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgwNu_nn x))]; exact hd2 x hx))
    have hi3 : IntegrableOn (fun x => |du x| * gwNu a ν x) (Ioi x_h) :=
      ((hM3_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul _).mono'
        (hmeas.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo])))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgwNu_nn x))]; exact hd3 x hx))
    obtain ⟨hi_all, hsum_eq⟩ := hsplit_int (fun x _ => mul_nonneg (abs_nonneg _) (hgwNu_nn x)) hi1 hi2 hi3
    refine ⟨hi_all, ?_⟩
    have hb1 : ∫ x in Ioc 0 x_c, |du x| * gwNu a ν x ≤ Mc * μ := by
      have hle := setIntegral_mono_on hi1 (integrableOn_const (by simp)) measurableSet_Ioc hd1
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0.le, sub_zero] at hle
      exact hle.trans (mul_le_of_le_one_left (by positivity) hxc1)
    have hb2 : ∫ x in Ioc x_c x_h, |du x| * gwNu a ν x ≤ 2 * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms * μ) := by
      have hle := setIntegral_mono_on hi2 (integrableOn_const (by simp)) measurableSet_Ioc hd2
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxch] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hxc_xh_len (by positivity))
    have hb3 : ∫ x in Ioi x_h, |du x| * gwNu a ν x ≤
        ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh * μ) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x := by
      have hle := setIntegral_mono_on hi3
        ((hM3_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul _) measurableSet_Ioi hd3
      rw [integral_const_mul] at hle
      have hsub := setIntegral_mono_set hM3_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
          mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le))
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [hxh_lo])))
      exact hle.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    unfold xNuMass; rw [hsum_eq]; linarith only [hb1, hb2, hb3]
  · -- Part 3: `xNuNorm a ν du`
    have hM6_int : IntegrableOn (fun x : ℝ => (1 + x) ^ 6 * gw 1 x) (Ioi 0) := by
      let n : ℕ := 6
      have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
      exact h.congr_fun (fun x _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun x => du x ^ 2 * gwNu a ν x) (volume.restrict (Ioi 0)) :=
      (hdu_m.pow 2).mul (by unfold gwNu; fun_prop : Continuous (gwNu a ν)).aestronglyMeasurable
    have hd1 : ∀ x ∈ Ioc 0 x_c, du x ^ 2 * gwNu a ν x ≤ 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 * μ :=
      fun x hx => hcold_u2_nu x ⟨hx.1.le, hx.2⟩
    have hd2 : ∀ x ∈ Ioc x_c x_h, du x ^ 2 * gwNu a ν x ≤ (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms ^ 2 * μ := fun x hx => by
      have h1 : du x ^ 2 ≤ Ms ^ 2 := by
        rw [← sq_abs (du x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (by linarith only [abs_nonneg (dv x)]) (hstrip x ⟨hx.1.le, hx.2⟩)) 2
      have h2 := hgwNu_ge_xc x hx.1.le
      calc du x ^ 2 * gwNu a ν x ≤ Ms ^ 2 * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * μ) :=
            mul_le_mul h1 h2 (hgwNu_nn x) (sq_nonneg _)
        _ = (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms ^ 2 * μ := by ring
    have hd3 : ∀ x ∈ Ioi x_h, du x ^ 2 * gwNu a ν x ≤
        ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh ^ 2 * μ) * ((1 + x) ^ 6 * gw 1 x) := fun x hx => by
      have hx0 : 0 ≤ x := by linarith only [hxh_lo, mem_Ioi.mp hx]
      have h1 : du x ^ 2 ≤ Mh ^ 2 * (1 + x) ^ 6 := by
        have hle : |du x| ≤ Mh * (1 + x) ^ 3 :=
          (hhot x (le_of_lt hx)).1.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hMh hP_H_le1) (by positivity))
        rw [← sq_abs (du x)]
        calc |du x| ^ 2 ≤ (Mh * (1 + x) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = Mh ^ 2 * (1 + x) ^ 6 := by ring
      have h2 := hgwNu_hot x (le_of_lt hx)
      calc du x ^ 2 * gwNu a ν x ≤ (Mh ^ 2 * (1 + x) ^ 6) * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * μ * gw 1 x) :=
            mul_le_mul h1 h2 (hgwNu_nn x) (by positivity)
        _ = ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh ^ 2 * μ) * ((1 + x) ^ 6 * gw 1 x) := by ring
    have hi1 : IntegrableOn (fun x => du x ^ 2 * gwNu a ν x) (Ioc 0 x_c) :=
      (integrableOn_const (C := 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 * μ) (by simp)).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hgwNu_nn x))]; exact hd1 x hx))
    have hi2 : IntegrableOn (fun x => du x ^ 2 * gwNu a ν x) (Ioc x_c x_h) :=
      (integrableOn_const (C := (400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms ^ 2 * μ) (by simp)).mono'
        (hmeas.mono_set (fun _ ht => lt_of_lt_of_le hxc0 ht.1.le))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hgwNu_nn x))]; exact hd2 x hx))
    have hi3 : IntegrableOn (fun x => du x ^ 2 * gwNu a ν x) (Ioi x_h) :=
      ((hM6_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul _).mono'
        (hmeas.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo])))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hgwNu_nn x))]; exact hd3 x hx))
    obtain ⟨hi_all, hsum_eq⟩ := hsplit_int (fun x _ => mul_nonneg (sq_nonneg _) (hgwNu_nn x)) hi1 hi2 hi3
    refine ⟨hi_all, ?_⟩
    have hb1 : ∫ x in Ioc 0 x_c, du x ^ 2 * gwNu a ν x ≤ 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 * μ := by
      have hle := setIntegral_mono_on hi1 (integrableOn_const (by simp)) measurableSet_Ioc hd1
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0.le, sub_zero] at hle
      exact hle.trans (mul_le_of_le_one_left (by positivity) hxc1)
    have hb2 : ∫ x in Ioc x_c x_h, du x ^ 2 * gwNu a ν x ≤ 2 * ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Ms ^ 2 * μ) := by
      have hle := setIntegral_mono_on hi2 (integrableOn_const (by simp)) measurableSet_Ioc hd2
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxch] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hxc_xh_len (by positivity))
    have hb3 : ∫ x in Ioi x_h, du x ^ 2 * gwNu a ν x ≤
        ((400 * a ^ 2) ^ 2 * 10 ^ 5 * Mh ^ 2 * μ) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x := by
      have hle := setIntegral_mono_on hi3
        ((hM6_int.mono_set (Ioi_subset_Ioi (by linarith only [hxh_lo]))).const_mul _) measurableSet_Ioi hd3
      rw [integral_const_mul] at hle
      have hsub := setIntegral_mono_set hM6_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
          mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le))
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [hxh_lo])))
      exact hle.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hM60 : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le
    unfold xNuNorm
    rw [hsum_eq, ← Real.sqrt_mul (by positivity : 0 ≤ 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 +
      (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms ^ 2 + Mh ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x))]
    apply Real.sqrt_le_sqrt
    linarith only [hb1, hb2, hb3]

set_option maxHeartbeats 4000000 in
/-- **Global prepared, envelope, moment, and natural-weight bounds for `D F_a`** (used by `#16`). -/
lemma DFa_global_bounds {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData)
    (hKin : 20 * (C.H + 3) + 6 ≤ C.Kin) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ β ≥ βstar,
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let Du := dilOp (refFaU ν β)
          let Dv := dilOp (refFaV ν β)
          Continuous Du ∧ Continuous Dv ∧
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => Du x / P ^ 2) (fun x => Dv x / P ^ 2) ≤ N.eval a ∧
          x2Norm a (fun x => (1 + x) ^ q * (Du x / P ^ 2)) (fun x => (1 + x) ^ q * (Dv x / P ^ 2)) ≤
            Nq.eval a / √P ∧
          (∀ x ≥ 0, |Du x / P ^ 2| + |Dv x / P ^ 2| ≤ N.eval a * (1 + x) ^ 3) ∧
          IntegrableOn (fun x => |Du x| * gwNu a ν x) (Ioi 0) ∧
          IntegrableOn (fun x => Du x ^ 2 * gwNu a ν x) (Ioi 0) ∧
          xNuMass a ν Du ≤ N.eval a * μ * P ^ 2 ∧
          xNuNorm a ν Du ≤ N.eval a * √μ * P ^ 2 := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Cg, hCg0, βg, hg⟩ := geomprep_family canonColdFamily (H := C.H) (J := C.Jsp) (Kc := C.Kin)
    (by linarith only [C.hH]) (by linarith only [C.hJsp]) hKin
  obtain ⟨βdp, hdp⟩ := DFa_pointwise_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨βhp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨βhf, hhf⟩ := hot_flat_reference_family canonColdFamily
  obtain ⟨βS, hSt⟩ := steady_profile_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨_, _, _, _, _, _, Cq, _, _, _, _, _, _, _, hCq0, βdir, hdir⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
      (r := 1 / 4) (by norm_num) le_rfl (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨βps, hps⟩ := directHyp_Ps_close_Pstar hν1 hν2 hCq0
  obtain ⟨βcd, _, hcd⟩ := cold_DFa_bounds hν1 hν2 hCq0
  obtain ⟨a_cut, ha_cut⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (4 * (20 * (C.H + 1) + 400)) (1 / 3) 2 (by norm_num))
  obtain ⟨βa, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max a_cut 800))
  set M3 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x
  set M6 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x
  have hM30 : 0 ≤ M3 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le
  have hM60 : 0 ≤ M6 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le
  set K_base : ℝ := max (Cg + 6000 + 200)
    (32 + (400 : ℝ) ^ 2 * 10 ^ 5 * (12000 + 28 * M3) +
      √(120 ^ 2 * 10 ^ 5 * 32 ^ 2 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)))
  have hKb0 : 0 < K_base := lt_of_lt_of_le (by linarith only [hCg0]) (le_max_left _ _)
  set N0 : PosPoly := PosPoly.oneAddPow K_base hKb0 8
  obtain ⟨_, βnb, hβnb1, hnb_q, _⟩ := filteredprepv6_nearby_proved ν C hν1 hν2 1 N0 le_rfl
  set βstar : ℝ := max (max (max βg βdp) (max βhp βhf))
    (max (max (max βS βZ) (max βA βdir)) (max (max βps βcd) (max βa βnb)))
  have hβ1 : 1 < βstar := lt_of_lt_of_le hβnb1
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨N0, βstar, hβ1, fun q => ?_⟩
  obtain ⟨Nq, hq_nb⟩ := hnb_q q
  refine ⟨Nq, fun β hβ => ?_⟩
  have hL := le_trans (le_max_left _ _) hβ
  have hR := le_trans (le_max_right _ _) hβ
  have bg := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have bdp := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have bhp := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have bhf := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hRL := le_trans (le_max_left _ _) hR
  have hRR := le_trans (le_max_right _ _) hR
  have bS := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
  have bZ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
  have bA := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
  have bdir := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
  have bps := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
  have bcd := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
  have ba := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRR
  have bnb := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRR
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set y := mZero canonK canonK' β ν
  have hSteady := hSt β bS ν hνI
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hνI
  have F := hA β bA ν hνI _ hy hy0
  obtain ⟨_, Pr, _, Ps, _, _, _, _, _, hPrE, hPrμ, hPrF, _, _, _, hPs_pos, hDir_raw, _⟩ := hdir β bdir
  have hDir : DirectHyp a ν μ Ps innerC0 Cq
      (profE canonK canonK' β ν y)
      (fun x => profE canonK canonK' β ν y x * asmF canonK canonK' β ν y (max x 0))
      (asmF canonK canonK' β ν y) (asmF' canonK canonK' β ν y) := by
    have hF_fun : Pr.F = fun x => profE canonK canonK' β ν y x * asmF canonK canonK' β ν y (max x 0) :=
      funext hPrF
    rw [hPrE, hPrμ, hF_fun] at hDir_raw
    exact hDir_raw
  have hPs_close : |Ps / P - 1| ≤ 1 / 20 := hps β bps Ps hDir
  obtain ⟨hdp_03, hdp_hot⟩ := hdp β bdp ν hνI
  obtain ⟨hμa_14, hhp_pt⟩ := hhp β bhp ν hνI
  have hhf_pt := hhf β bhf ν hνI
  have hgp_DFa := (hg β bg ν hνI).1
  have ha_ge : max a_cut 800 ≤ a := hβa β ba
  have ha800 : 800 ≤ a := le_trans (le_max_right _ _) ha_ge
  have ha0 : 0 < a := by linarith only [ha800]
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
  have hPs_lo : 19 / 20 * P ≤ Ps := by
    have h1 := (abs_le.mp hPs_close).1; rw [le_sub_iff_add_le, le_div_iff₀ hP0] at h1; linarith only [h1]
  have hPs_hi : Ps ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPs_close).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
  have hDu_cont : Continuous (dilOp (refFaU ν β)) := by
    unfold dilOp
    have hd : Continuous (deriv (refFaU ν β)) := continuous_iff_continuousAt.mpr fun x =>
      (refFa_linOpPt_eq hν0 hSteady x).2.1.continuousAt
    exact (continuous_id.mul hd).neg
  have hDv_cont : Continuous (dilOp (refFaV ν β)) := by
    unfold dilOp
    have hd : Continuous (deriv (refFaV ν β)) := continuous_iff_continuousAt.mpr fun x =>
      (refFa_linOpPt_eq hν0 hSteady x).2.2.2.1.continuousAt
    exact (continuous_id.mul hd).neg
  have hEq : ∀ x ≥ 0,
      dilOp (refFaU ν β) x = x * deriv (fun t => t * asmF' canonK canonK' β ν y t) x ∧
      dilOp (refFaV ν β) x = x * deriv (fun t => t * asmW' canonK canonK' β ν y t + 2) x :=
    fun x hx => dilOp_refFa_eq hν0 hSteady hx
  have hprep : prepFnNorm a P C.H C.Jsp C.Kin (fun x => dilOp (refFaU ν β) x / P ^ 2)
      (fun x => dilOp (refFaV ν β) x / P ^ 2) ≤ N0.eval a := by
    have hsame : prepFnNorm a P C.H C.Jsp C.Kin (fun x => dilOp (refFaU ν β) x / P ^ 2)
        (fun x => dilOp (refFaV ν β) x / P ^ 2) =
        prepNorm a P C.H C.Jsp C.Kin
          (fun x => x * deriv (fun t => t * asmF' canonK canonK' β ν y t) x / P ^ 2)
          (fun x => x * deriv (fun t => t * asmW' canonK canonK' β ν y t + 2) x / P ^ 2) := by
      unfold prepFnNorm prepNorm
      congr 1
      · congr 1
        · congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            obtain ⟨e1, e2⟩ := hEq x (le_of_lt hx); dsimp only; rw [e1, e2]
        · congr 1; ext z; simp only [mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩; obtain ⟨e1, e2⟩ := hEq x hx.1; exact ⟨x, hx, by rw [e1, e2]⟩
          · rintro ⟨x, hx, rfl⟩; obtain ⟨e1, e2⟩ := hEq x hx.1; exact ⟨x, hx, by rw [e1, e2]⟩
      · congr 2; ext z; simp only [mem_image]
        have hcut0 : 0 ≤ 1 + (C.Kin * Real.log P - innerC0) / P := by
          have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
          have hKin0 : 0 < C.Kin := by linarith only [hKin, C.hH]
          have hc0 := innerC0_bounds
          have h1 : (-2) / P ≤ (C.Kin * Real.log P - innerC0) / P :=
            div_le_div_of_nonneg_right (by nlinarith only [hKin0, hlog0, hc0.2]) hP0.le
          have h2 : (-1 : ℝ) ≤ (-2 : ℝ) / P := by rw [le_div_iff₀ hP0]; linarith only [hP8]
          linarith only [h1, h2]
        constructor
        · rintro ⟨x, hx, rfl⟩; obtain ⟨e1, _⟩ := hEq x (hcut0.trans hx); exact ⟨x, hx, by rw [e1]⟩
        · rintro ⟨x, hx, rfl⟩; obtain ⟨e1, _⟩ := hEq x (hcut0.trans hx); exact ⟨x, hx, by rw [e1]⟩
    rw [hsame, PosPoly.eval_oneAddPow]
    have ha8 : a ^ 8 ≤ (1 + a) ^ 8 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 8
    have hKb_ge : Cg ≤ K_base := le_trans (by linarith only [hCg0]) (le_max_left _ _)
    exact hgp_DFa.trans (mul_le_mul hKb_ge ha8 (by positivity) hKb0.le)
  -- Scale inequality `(20*(C.H+1) + 400) * (a + 1)^2 ≤ Ps` (and `≤ 2 * P`)
  have hscale_big : 4 * (20 * (C.H + 1) + 400) * (a + 1) ^ 2 ≤ Ps := by
    have h1 := ha_cut a (le_trans (le_max_left _ _) ha_ge)
    have h2 : Real.exp (1 / 3 * a) ≤ Ps := by rw [show (1 / 3 : ℝ) * a = a / 3 by ring]; exact hDir.hPa.1
    exact h1.trans h2
  have hlogPs_le : Real.log Ps ≤ a := by
    have := Real.log_le_log hPs_pos hDir.hPa.2; rwa [Real.log_exp] at this
  have hlogP_le : Real.log P ≤ a + 1 := by
    have h1 : P ≤ 2 * Ps := by linarith only [hPs_lo, hP0]
    have h2 : Real.log P ≤ Real.log 2 + Real.log Ps := by
      rw [← Real.log_mul two_ne_zero hPs_pos.ne']; exact Real.log_le_log hP0 h1
    have h3 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
    linarith only [h2, h3, hlogPs_le]
  have hlogβP : Real.log β ≤ Real.log P := by
    have hPβ : β ≤ P := by
      have h1 := (abs_le.mp F.hPβ).1
      change -(4 * β) ≤ P - β * a at h1
      nlinarith only [h1, ha800, F.hβ]
    exact Real.log_le_log F.hβ hPβ
  -- Hot cut `x_h0 := max (aR β y + 20 * (C.H + 1) * log P / P) (aR β y + 80 * log P / P)` lies in `[1, 3/2]`
  set x_h0 : ℝ := aR β y + 20 * (C.H + 1) * Real.log P / P
  have hxh0_lo : 1 ≤ x_h0 := by
    have h1 := F.hR1; have hlog0 := Real.log_nonneg hP1; have hH6 := C.hH
    have : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by positivity
    linarith only [h1, this]
  have hxh0_ge_hf : aR β y + 20 * (1 + 3) * Real.log P / P ≤ x_h0 := by
    have hlog0 := Real.log_nonneg hP1; have hH6 := C.hH
    have : 20 * (1 + 3) * Real.log P ≤ 20 * (C.H + 1) * Real.log P := by nlinarith only [hH6, hlog0]
    linarith only [div_le_div_of_nonneg_right this hP0.le]
  have hxh0_hi : x_h0 ≤ 3 / 2 := by
    have hR : aR β y = 1 + (6 * Real.log β - innerC0) / P := by
      have h := F.hηR; unfold cutZ at h
      change innerC0 + P * (aR β y - 1) = 6 * Real.log β at h
      field_simp [hP0.ne']; linarith only [h]
    have hc0 := innerC0_bounds
    have hlog0 := Real.log_nonneg hP1
    have h1 : (20 * (C.H + 1) + 6) * Real.log P - innerC0 ≤ P / 2 := by
      have ha12 : Real.log P + 1 ≤ (a + 1) ^ 2 := by nlinarith only [hlogP_le, ha800]
      have hH0 : 0 ≤ 20 * (C.H + 1) + 6 := by linarith only [C.hH]
      have h2 : (20 * (C.H + 1) + 6) * Real.log P - innerC0 ≤ (20 * (C.H + 1) + 6) * (a + 1) ^ 2 := by
        nlinarith only [ha12, hH0, hc0.1, hlog0, C.hH]
      have h3 : 4 * (20 * (C.H + 1) + 6) * (a + 1) ^ 2 ≤ Ps :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [C.hH]) (sq_nonneg _)) hscale_big
      linarith only [h2, h3, hPs_hi, hP0]
    unfold x_h0; rw [hR]
    have hnum : 6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P ≤ P / 2 := by
      nlinarith only [hlogβP, h1]
    have hdiv : (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith only [hnum]
    have e : (6 * Real.log β - innerC0) / P + 20 * (C.H + 1) * Real.log P / P =
        (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) / P := by ring
    linarith only [hdiv, e]
  -- Pointwise hot bounds for `D(F_a)_u` and `D(F_a)_v` on `x ≥ x_h0`
  have hhot_DFa : ∀ x ≥ x_h0,
      |dilOp (refFaU ν β) x| ≤ 28 * a * P ^ 2 * P ^ (-(C.H + 1)) * (1 + x) ^ 3 ∧
      |dilOp (refFaV ν β) x| ≤ 6 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh0_lo.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    obtain ⟨e1, e2⟩ := hEq x hx0
    constructor
    · rw [e1]
      have h1 := hdp_hot x hx
      have h2 := (hhp_pt x hx).1
      have hμa_le1 : μ / a ≤ 1 := by
        change μ / a ≤ 1 / 4 at hμa_14; linarith only [hμa_14]
      have hpow : (1 + x) ^ (μ / a) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x) hμa_le1
        rwa [Real.rpow_one] at this
      calc |x * deriv (fun t => t * asmF' canonK canonK' β ν y t) x|
          ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * asmF canonK canonK' β ν y x := h1
        _ ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-(C.H + 1)) * (1 + x) ^ (μ / a)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-(C.H + 1)) * (1 + x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP0.le _)) (by positivity)
        _ = 28 * a * P ^ 2 * P ^ (-(C.H + 1)) * (1 + x) ^ 3 := by ring
    · rw [e2]
      obtain ⟨_, ⟨w'', hw'', hw''_bd⟩, _, _⟩ := hhf_pt x (hxh0_ge_hf.trans hx)
      have hd : HasDerivAt (fun t => t * asmW' canonK canonK' β ν y t + 2)
          (asmW' canonK canonK' β ν y x + x * w'') x :=
        (((hasDerivAt_id' x).mul hw'').add_const 2).congr_deriv (by ring)
      rw [hd.deriv, abs_mul, abs_of_pos (by linarith only [hx1] : 0 < x)]
      have htri : |asmW' canonK canonK' β ν y x + x * w''| ≤ 6 / x := by
        have h1 := abs_add_le (asmW' canonK canonK' β ν y x) (x * w'')
        rw [abs_mul (a := x) (b := w''), abs_of_pos (by linarith only [hx1] : 0 < x)] at h1
        linarith only [h1, hw''_bd]
      calc x * |asmW' canonK canonK' β ν y x + x * w''| ≤ x * (6 / x) :=
            mul_le_mul_of_nonneg_left htri hx0
        _ = 6 := mul_div_cancel₀ 6 (by linarith only [hx1])
  -- Global envelope `|Du/P^2| + |Dv/P^2| ≤ N0.eval a * (1 + x)^3`
  have henv : ∀ x ≥ 0, |dilOp (refFaU ν β) x / P ^ 2| + |dilOp (refFaV ν β) x / P ^ 2| ≤
      N0.eval a * (1 + x) ^ 3 := by
    intro x hx
    have hP20 : 0 < P ^ 2 := sq_pos_of_pos hP0
    rw [abs_div, abs_div, abs_of_pos hP20, ← add_div, div_le_iff₀ hP20]
    have h1x3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx])
    have ha18 : a ≤ (1 + a) ^ 8 := (by linarith only [ha0] : a ≤ 1 + a).trans (le_self_pow₀ (by linarith only [ha0]) (by norm_num))
    have hN0_ge : 6000 * a ≤ N0.eval a := by
      rw [PosPoly.eval_oneAddPow]
      have hK : 6000 ≤ K_base := le_trans (by linarith only [hCg0]) (le_max_left _ _)
      exact mul_le_mul hK ha18 ha0.le hKb0.le
    rcases le_or_gt x 3 with hx3 | hx3
    · obtain ⟨e1, e2⟩ := hEq x hx
      rw [e1, e2]
      have h1 := hdp_03 x ⟨hx, hx3⟩
      calc |x * deriv (fun t => t * asmF' canonK canonK' β ν y t) x| +
            |x * deriv (fun t => t * asmW' canonK canonK' β ν y t + 2) x|
          ≤ 6000 * a * P ^ 2 := h1
        _ ≤ N0.eval a * 1 * P ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hN0_ge]) hP20.le
        _ ≤ N0.eval a * (1 + x) ^ 3 * P ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x3 (N0.eval_nonneg ha0.le)) hP20.le
    · obtain ⟨hu, hv⟩ := hhot_DFa x (hxh0_hi.trans (by linarith only [hx3]))
      have hPH1 : P ^ (-(C.H + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH])
      have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      have hu' : |dilOp (refFaU ν β) x| ≤ 28 * a * P ^ 2 * (1 + x) ^ 3 := by
        have h1 : 28 * a * P ^ 2 * P ^ (-(C.H + 1)) ≤ 28 * a * P ^ 2 :=
          mul_le_of_le_one_right (by positivity) hPH1
        exact hu.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      have hv' : |dilOp (refFaV ν β) x| ≤ 6 * P ^ 2 * (1 + x) ^ 3 := by
        have : 6 ≤ 6 * P ^ 2 * (1 + x) ^ 3 := by nlinarith only [hP2_1, h1x3]
        exact hv.trans this
      have hsum : 28 * a * P ^ 2 * (1 + x) ^ 3 + 6 * P ^ 2 * (1 + x) ^ 3 ≤
          6000 * a * (1 + x) ^ 3 * P ^ 2 := by
        have h1 : 28 * a + 6 ≤ 6000 * a := by linarith only [ha800]
        have hP1x : 0 ≤ P ^ 2 * (1 + x) ^ 3 := by positivity
        nlinarith only [h1, hP1x]
      calc |dilOp (refFaU ν β) x| + |dilOp (refFaV ν β) x|
          ≤ 6000 * a * (1 + x) ^ 3 * P ^ 2 := by linarith only [hu', hv', hsum]
        _ ≤ N0.eval a * (1 + x) ^ 3 * P ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN0_ge (by positivity)) hP20.le
  -- Weighted `q`-moment via `filteredprepv6_nearby_proved` at `βs = βt = β`!
  have hmom_q : x2Norm a (fun x => (1 + x) ^ q * (dilOp (refFaU ν β) x / P ^ 2))
      (fun x => (1 + x) ^ q * (dilOp (refFaV ν β) x / P ^ 2)) ≤ Nq.eval a / √P := by
    have hnb := hq_nb β β bnb bnb (by simp) (by rw [div_self hP0.ne']; norm_num)
      (by rw [div_self hP0.ne']) (fun x => dilOp (refFaU ν β) x / P ^ 2)
      (fun x => dilOp (refFaV ν β) x / P ^ 2)
      (hDu_cont.div_const _).measurable (hDv_cont.div_const _).measurable hprep
      (fun x hx => (henv x hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : 3 ≤ 4)) (N0.eval_nonneg ha0.le)))
    exact hnb.2
  -- Natural mass & `L²(m_ν)` norm of `Du = dilOp (refFaU ν β)` via `three_region_pinned_norms` on `Du / P^2`!
  set x_c : ℝ := stripX Ps (-(100 * Real.log Ps))
  have hxc_pos : 0 < x_c := by
    unfold x_c stripX; have hc0 := innerC0_bounds
    have h1 : 100 * Real.log Ps + innerC0 ≤ Ps / 2 := by
      have h2 : 4 * (20 * (C.H + 1) + 400) * (a + 1) ^ 2 ≤ Ps := hscale_big
      nlinarith only [h2, hlogPs_le, hc0.2, ha800, C.hH]
    have h2 : (-(100 * Real.log Ps) - innerC0) / Ps ≥ -(1 / 2) := by
      rw [ge_iff_le, le_div_iff₀ hPs_pos]; linarith only [h1]
    linarith only [h2]
  have hxc1 : x_c ≤ 1 := by
    unfold x_c stripX; have hc0 := innerC0_bounds
    have hlog : 10 ≤ Real.log Ps := by
      have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rw [Real.log_exp] at this; linarith only [this, ha800]
    have : -(100 * Real.log Ps) - innerC0 ≤ 0 := by linarith only [hc0.1, hlog]
    linarith only [div_nonpos_of_nonpos_of_nonneg this hPs_pos.le]
  have haxc : a * (1 - x_c ^ 2) ≤ 2 := by
    have h1m : 1 - x_c = (100 * Real.log Ps + innerC0) / Ps := by unfold x_c stripX; ring
    have hsq : 1 - x_c ^ 2 = (1 - x_c) * (1 + x_c) := by ring
    have h1x : 1 + x_c ≤ 2 := by linarith only [hxc1]
    have hnum : a * (100 * Real.log Ps + innerC0) ≤ Ps := by
      have hc0 := innerC0_bounds
      have h2 : 4 * (20 * (C.H + 1) + 400) * (a + 1) ^ 2 ≤ Ps := hscale_big
      nlinarith only [h2, hlogPs_le, hc0.2, ha800, C.hH]
    rw [hsq, h1m]
    have hdiv : a * ((100 * Real.log Ps + innerC0) / Ps) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hPs_pos]; exact hnum
    have h0 : 0 ≤ a * ((100 * Real.log Ps + innerC0) / Ps) := by
      rw [← h1m]; exact mul_nonneg ha0.le (by linarith only [hxc1])
    nlinarith only [hdiv, h1x, h0]
  have h3 := three_region_pinned_norms (a := a) (ν := ν) (μ := μ) (P := P) (Ps := Ps)
    (x_c := x_c) (x_h := x_h0) (H := C.H + 1) (Mc := 32 * a) (Ms := 6000 * a) (Mh := 28 * a)
    (du := fun x => dilOp (refFaU ν β) x / P ^ 2) (dv := fun x => dilOp (refFaV ν β) x / P ^ 2)
    ha800 hν1 hν2 hP1 hPs1 hPs_close hDir.hμ.1 hDir.hμ.2 hDir.hm1.1 hDir.hm1.2
    (by linarith only [C.hH]) (by positivity) (by positivity) (by positivity)
    hxc_pos hxc1 (hxc1.trans hxh0_lo) hxh0_lo hxh0_hi haxc
    (hDu_cont.div_const _).aestronglyMeasurable (hDv_cont.div_const _).aestronglyMeasurable
    (fun x hx => by
      obtain ⟨hu, hv⟩ := hcd β bcd Ps hPs_pos hDir x hx
      have hP20 : 0 < P ^ 2 := sq_pos_of_pos hP0
      rw [abs_div, abs_div, abs_of_pos hP20]
      have hμ0 : 0 < μ := F.hμ.1
      constructor
      · have hPsP2 : Ps / P ^ 2 ≤ 2 := by
          rw [div_le_iff₀ hP20]; nlinarith only [hPs_hi, hP1]
        calc gwNu a ν x * (|dilOp (refFaU ν β) x| / P ^ 2)
            = (gwNu a ν x * |dilOp (refFaU ν β) x|) / P ^ 2 := by ring
          _ ≤ (16 * a * μ * Ps) / P ^ 2 := div_le_div_of_nonneg_right hu hP20.le
          _ = 16 * a * μ * (Ps / P ^ 2) := by ring
          _ ≤ 16 * a * μ * 2 := mul_le_mul_of_nonneg_left hPsP2 (by positivity)
          _ = 32 * a * μ := by ring
      · have haP : 10 * a ^ 2 / P ≤ 32 * a := by
          rw [div_le_iff₀ hP0]
          have h1 : 4 * (20 * (C.H + 1) + 400) * (a + 1) ^ 2 ≤ Ps := hscale_big
          have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 2
          nlinarith only [h1, hPs_hi, ha2, ha800, C.hH, hP0]
        calc gw a x * (|dilOp (refFaV ν β) x| / P ^ 2)
            = (gw a x * |dilOp (refFaV ν β) x|) / P ^ 2 := by ring
          _ ≤ (10 * a ^ 2) / P ^ 2 := div_le_div_of_nonneg_right hv hP20.le
          _ = (10 * a ^ 2 / P) / P := by ring
          _ ≤ 32 * a / P := div_le_div_of_nonneg_right haP hP0.le)
    (fun x hx => by
      have hP20 : 0 < P ^ 2 := sq_pos_of_pos hP0
      rw [abs_div, abs_div, abs_of_pos hP20, ← add_div, div_le_iff₀ hP20]
      have hx3 : x ∈ Icc 0 3 := ⟨by linarith only [hxc_pos, hx.1], by linarith only [hxh0_hi, hx.2]⟩
      obtain ⟨e1, e2⟩ := hEq x hx3.1; rw [e1, e2]; exact hdp_03 x hx3)
    (fun x hx => by
      have hP20 : 0 < P ^ 2 := sq_pos_of_pos hP0
      obtain ⟨hu, hv⟩ := hhot_DFa x hx
      rw [abs_div, abs_div, abs_of_pos hP20]
      constructor
      · rw [div_le_iff₀ hP20]; linarith only [hu]
      · rw [div_le_iff₀ hP20, Real.rpow_neg_one]
        have h1x3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hxh0_lo, hx])
        have hsimp : 28 * a * P⁻¹ * (1 + x) ^ 3 * P ^ 2 = 28 * a * P * (1 + x) ^ 3 := by
          field_simp [hP0.ne']
        rw [hsimp]
        have hP1x : 1 ≤ P * (1 + x) ^ 3 := one_le_mul_of_one_le_of_one_le hP1 h1x3
        have : 6 ≤ 28 * a * P * (1 + x) ^ 3 := by nlinarith only [ha800, hP1x]
        exact hv.trans this)
  obtain ⟨_, ⟨hi_m, hmass_div⟩, ⟨hi_n, hnorm_div⟩⟩ := h3
  have hP20 : 0 < P ^ 2 := sq_pos_of_pos hP0
  have hDu_eq : dilOp (refFaU ν β) = fun x => P ^ 2 * (dilOp (refFaU ν β) x / P ^ 2) := by
    funext x; field_simp [hP20.ne']
  have hi_mass : IntegrableOn (fun x => |dilOp (refFaU ν β) x| * gwNu a ν x) (Ioi 0) :=
    IntegrableOn.congr_fun (hi_m.const_mul (P ^ 2)) (fun x _ => by
      rw [abs_div, abs_of_pos hP20]; field_simp [hP20.ne']) measurableSet_Ioi
  have hi_norm : IntegrableOn (fun x => dilOp (refFaU ν β) x ^ 2 * gwNu a ν x) (Ioi 0) :=
    IntegrableOn.congr_fun (hi_n.const_mul (P ^ 4)) (fun x _ => by
      field_simp [hP20.ne']) measurableSet_Ioi
  have hmass : xNuMass a ν (dilOp (refFaU ν β)) ≤ N0.eval a * μ * P ^ 2 := by
    conv_lhs => rw [hDu_eq]
    rw [xNuMass_const_mul, abs_of_pos hP20]
    have hcoef : 32 * a + (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) + 28 * a * M3) ≤ N0.eval a := by
      rw [PosPoly.eval_oneAddPow]
      have ha5 : a ^ 5 ≤ (1 + a) ^ 8 := by
        have h1 : a ^ 5 ≤ (1 + a) ^ 5 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 5
        exact h1.trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
      have ha1 : a ≤ a ^ 5 := le_self_pow₀ (by linarith only [ha800]) (by norm_num)
      have hK : 32 + (400 : ℝ) ^ 2 * 10 ^ 5 * (12000 + 28 * M3) ≤ K_base :=
        le_trans (by linarith only [Real.sqrt_nonneg (120 ^ 2 * 10 ^ 5 * 32 ^ 2 +
          (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6))]) (le_max_right _ _)
      have hfactor : 32 * a + (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) + 28 * a * M3) ≤
          (32 + (400 : ℝ) ^ 2 * 10 ^ 5 * (12000 + 28 * M3)) * a ^ 5 := by
        have e : (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) + 28 * a * M3) =
            (400 : ℝ) ^ 2 * 10 ^ 5 * (12000 + 28 * M3) * a ^ 5 := by ring
        rw [e]; nlinarith only [ha1]
      exact hfactor.trans (mul_le_mul hK ha5 (by positivity) hKb0.le)
    have hμ0 : 0 ≤ μ := F.hμ.1.le
    calc P ^ 2 * xNuMass a ν (fun x => dilOp (refFaU ν β) x / P ^ 2)
        ≤ P ^ 2 * ((32 * a + (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) + 28 * a * M3)) * μ) :=
          mul_le_mul_of_nonneg_left hmass_div hP20.le
      _ ≤ P ^ 2 * (N0.eval a * μ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hμ0) hP20.le
      _ = N0.eval a * μ * P ^ 2 := by ring
  have hnorm : xNuNorm a ν (dilOp (refFaU ν β)) ≤ N0.eval a * √μ * P ^ 2 := by
    conv_lhs => rw [hDu_eq]
    rw [xNuNorm_eq_xNorm, xNorm_const_mul, ← xNuNorm_eq_xNorm, abs_of_pos hP20]
    have hcoef : √(120 ^ 2 * 10 ^ 5 * a ^ 6 * (32 * a) ^ 2 +
        (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) ^ 2 + (28 * a) ^ 2 * M6)) ≤ N0.eval a := by
      have ha4 : a ^ 4 ≤ (1 + a) ^ 8 := by
        have h1 : a ^ 4 ≤ (1 + a) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 4
        exact h1.trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
      have ha68 : a ^ 6 ≤ a ^ 8 := pow_le_pow_right₀ (by linarith only [ha800]) (by norm_num)
      have hsq_in : 120 ^ 2 * 10 ^ 5 * a ^ 6 * (32 * a) ^ 2 +
          (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) ^ 2 + (28 * a) ^ 2 * M6) ≤
          (120 ^ 2 * 10 ^ 5 * 32 ^ 2 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)) * (a ^ 4) ^ 2 := by
        have e1 : 120 ^ 2 * 10 ^ 5 * a ^ 6 * (32 * a) ^ 2 = (120 ^ 2 * 10 ^ 5 * 32 ^ 2) * (a ^ 4) ^ 2 := by ring
        have e2 : (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) ^ 2 + (28 * a) ^ 2 * M6) =
            ((400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)) * a ^ 6 := by ring
        have e3 : (a ^ 4) ^ 2 = a ^ 8 := by ring
        rw [e1, e2, e3]
        have hpos_c : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6) := by positivity
        nlinarith only [ha68, hpos_c]
      have hK : √(120 ^ 2 * 10 ^ 5 * 32 ^ 2 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)) ≤ K_base :=
        le_trans (by linarith only [hM30]) (le_max_right _ _)
      rw [PosPoly.eval_oneAddPow]
      calc √(120 ^ 2 * 10 ^ 5 * a ^ 6 * (32 * a) ^ 2 +
              (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) ^ 2 + (28 * a) ^ 2 * M6))
          ≤ √((120 ^ 2 * 10 ^ 5 * 32 ^ 2 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)) * (a ^ 4) ^ 2) :=
            Real.sqrt_le_sqrt hsq_in
        _ = √(120 ^ 2 * 10 ^ 5 * 32 ^ 2 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 * 6000 ^ 2 + 28 ^ 2 * M6)) * a ^ 4 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ ≤ K_base * (1 + a) ^ 8 := mul_le_mul hK ha4 (by positivity) hKb0.le
    calc P ^ 2 * xNuNorm a ν (fun x => dilOp (refFaU ν β) x / P ^ 2)
        ≤ P ^ 2 * (√(120 ^ 2 * 10 ^ 5 * a ^ 6 * (32 * a) ^ 2 +
            (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * (6000 * a) ^ 2 + (28 * a) ^ 2 * M6)) * √μ) :=
          mul_le_mul_of_nonneg_left hnorm_div hP20.le
      _ ≤ P ^ 2 * (N0.eval a * √μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hP20.le
      _ = N0.eval a * √μ * P ^ 2 := by ring
  exact ⟨hDu_cont, hDv_cont, hprep, hmom_q, henv, hi_mass, hi_norm, hmass, hnorm⟩


/-- Pointwise bounds `0 ≤ E ≤ P²`, `0 ≤ F ≤ 100 P²` on `[0, ∞)` and `0 ≤ f ≤ 4 P` on `[0, 3]`
from `DirectHyp` at `Ps` with `|Ps / P - 1| ≤ 1/20`. -/
lemma directHyp_EF_bounds {a ν μ P Ps Cq : ℝ} {E F f f' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP0 : 0 < P) (hPs0 : 0 < Ps) (hPsP : |Ps / P - 1| ≤ 1 / 20)
    (hCq0 : 0 ≤ Cq)
    (hH : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hP_small : Cq * a ^ 6 * (1 + 100 * Real.log Ps) * (100 * Real.log Ps + 310 + 40 * |innerC0|) ≤ Ps)
    (hP_cold : Cq * Ps ^ (-(97 : ℝ)) ≤ 1) :
    (∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ P ^ 2) ∧
    (∀ x ≥ 0, 0 ≤ F x ∧ F x ≤ 100 * P ^ 2) ∧
    (∀ x ∈ Icc (0 : ℝ) 3, 0 ≤ f x ∧ f x ≤ 4 * P) := by
  have hPsl : 160801 ≤ Ps := P_large hH.ha hH.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
  have hPs_hi : Ps ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
  have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPsl]
  have hP2_ge1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hE_all : ∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ P ^ 2 := by
    intro x hx
    obtain ⟨h0, hhi⟩ := hH.hE x hx
    refine ⟨h0, hhi.trans ?_⟩
    have hsq : Ps ^ 2 ≤ (21 / 20 * P) ^ 2 := pow_le_pow_left₀ hPs0.le hPs_hi 2
    have hνPs : ν * Ps ^ 2 / 2 ≤ Ps ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hν2.le) (by norm_num)
    nlinarith only [hνPs, hsq, sq_nonneg P]
  have hf_03 : ∀ x ∈ Icc (0 : ℝ) 3, 0 ≤ f x ∧ f x ≤ 4 * P := by
    intro x hx
    obtain ⟨h0, hhi⟩ := hH.henv x hx.1
    refine ⟨h0.le, hhi.trans ?_⟩
    have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2]) (by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h1, h16]
    have h2 : f 0 * (1 + x) ^ (1 / 4 : ℝ) ≤ Ps * 2 :=
      mul_le_mul hH.hf0 h1x (Real.rpow_nonneg (by linarith only [hx.1]) _) hPs0.le
    linarith only [h2, hPs_hi, hP0]
  have hF_all : ∀ x ≥ 0, 0 ≤ F x ∧ F x ≤ 100 * P ^ 2 := by
    intro x hx
    rw [hH.hF x hx]
    have hE0 := (hE_all x hx).1
    have hEhi := (hE_all x hx).2
    have hf0 := (hH.henv x hx).1.le
    refine ⟨mul_nonneg hE0 hf0, ?_⟩
    by_cases hx2 : 2 ≤ x
    · have h1 := hH.hH3iv x hx2
      have he1 : Real.exp (-(Ps / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hPs0])
      have hdiv : Real.exp (-(Ps / 50)) / (1 + x) ≤ 1 := by
        rw [div_le_one (by linarith only [hx])]; linarith only [he1, hx]
      linarith only [h1, hdiv, hP2_ge1]
    · push Not at hx2
      set η := innerC0 + Ps * (x - 1)
      have hlogPs : 10 ≤ Real.log Ps := by
        have := Real.log_le_log (Real.exp_pos _) hH.hPa.1; rw [Real.log_exp] at this; linarith only [this, ha800]
      by_cases hη_lo : η ≤ -(100 * Real.log Ps)
      · have hx_cold : x ∈ Icc 0 (1 + (-(100 * Real.log Ps) - innerC0) / Ps) := by
          refine ⟨hx, ?_⟩
          have h1 : Ps * (x - 1) ≤ -(100 * Real.log Ps) - innerC0 := by linarith only [hη_lo]
          have h2 : x - 1 ≤ (-(100 * Real.log Ps) - innerC0) / Ps := (le_div_iff₀ hPs0).mpr (by linarith only [h1])
          linarith only [h2]
        have hEc := hH.hH4 x hx_cold
        have hfc := (hH.hfcold x hx_cold).trans hH.hf0
        have heq : Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) * Ps = Ps ^ (-(97 : ℝ)) := by
          rw [Real.rpow_def_of_pos hPs0,
            show Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) * Ps =
              Real.exp (3 * Real.log Ps) * Real.exp (-(100 * Real.log Ps)) by
                rw [show (3 : ℝ) * Real.log Ps = Real.log Ps + Real.log Ps + Real.log Ps by ring,
                  Real.exp_add, Real.exp_add, Real.exp_log hPs0]; ring,
            ← Real.exp_add]
          congr 1; ring
        have hprod : E x * f x ≤ Cq * Ps ^ (-(97 : ℝ)) := by
          calc E x * f x ≤ (Cq * Ps ^ 2 * Real.exp (-(100 * Real.log Ps))) * Ps :=
                mul_le_mul hEc hfc hf0 (by positivity)
            _ = Cq * (Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) * Ps) := by ring
            _ = Cq * Ps ^ (-(97 : ℝ)) := by rw [heq]
        linarith only [hprod, hP_cold, hP2_ge1]
      · push Not at hη_lo
        by_cases hη_hi : 20 ≤ η
        · have hf23 : f x ≤ 23 := by
            have h1 := hH.hH3iii x hη_hi hx2.le
            have he1 : Real.exp (-((η - 20) / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hη_hi])
            nlinarith only [h1, he1]
          calc E x * f x ≤ P ^ 2 * 23 := mul_le_mul hEhi hf23 hf0 (sq_nonneg _)
            _ ≤ 100 * P ^ 2 := by nlinarith only [sq_nonneg P]
        · push Not at hη_hi
          have hη_abs : |η| ≤ 100 * Real.log Ps := abs_le.mpr ⟨hη_lo.le, by linarith only [hη_hi, hlogPs]⟩
          have hx_eq : 1 + (η - innerC0) / Ps = x := by simp only [η]; field_simp [hPs0.ne']; ring
          have h2 := hH.hH2 η hη_abs
          rw [hx_eq] at h2
          set ε : ℝ := Cq * a ^ 6 / Ps * (1 + |η|)
          have hε0 : 0 ≤ ε := by positivity
          have hE_u : E x / (ν * Ps ^ 2) ≤ innerQ η + ε := by
            have h1 : |E x / (ν * Ps ^ 2) - innerQ η| ≤ ε :=
              le_trans (by linarith only [abs_nonneg (f x - innerTheta η)]) h2
            linarith only [(abs_le.mp h1).2]
          have hf_u : f x ≤ innerTheta η + ε := by
            have h1 : |f x - innerTheta η| ≤ ε :=
              le_trans (by linarith only [abs_nonneg (E x / (ν * Ps ^ 2) - innerQ η)]) h2
            linarith only [(abs_le.mp h1).2]
          have hθ_pos : 0 < innerTheta η := innerTheta_pos η
          have hθ_hi : innerTheta η ≤ 100 * Real.log Ps + 300 + 40 * |innerC0| := by
            rcases le_or_gt η 0 with hη0 | hη0
            · have ha := innerTheta_asymp_atBot hη0
              have he1 : Real.exp η ≤ 1 := Real.exp_le_one_iff.mpr hη0
              have hη_exp : |η| * Real.exp η ≤ 1 := by
                rw [abs_of_nonpos hη0]
                have h1 := Real.add_one_le_exp (-η)
                rw [Real.exp_neg] at h1
                exact (mul_le_mul_of_nonneg_right (by linarith only [h1] : -η ≤ (Real.exp η)⁻¹) (Real.exp_pos η).le).trans_eq
                  (inv_mul_cancel₀ (Real.exp_pos η).ne')
              have h1ηe : (1 + |η|) * Real.exp η ≤ 2 := by nlinarith only [he1, hη_exp]
              have hec : Real.exp (-innerC0) ≤ 9 := by
                have hc_lo := innerC0_bounds.1
                have h1 : Real.exp (-innerC0) ≤ Real.exp (2 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hc_lo])
                have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
                have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
                rw [h2] at h1; nlinarith only [h1, h3, Real.exp_pos 1]
              have hba : 2 * (6 + |innerC0|) * Real.exp (-innerC0) * ((1 + |η|) * Real.exp η) ≤
                  36 * (6 + |innerC0|) := by
                have h1 : Real.exp (-innerC0) * ((1 + |η|) * Real.exp η) ≤ 9 * 2 :=
                  mul_le_mul hec h1ηe (by positivity) (by norm_num)
                have h2 : 0 ≤ 2 * (6 + |innerC0|) := by positivity
                nlinarith only [h1, h2]
              have hup := (abs_le.mp ha).2
              have hη_le : -η ≤ 100 * Real.log Ps := by
                have := (abs_le.mp hη_abs).1; linarith only [this]
              have hc_abs : innerC0 ≤ |innerC0| := le_abs_self _
              linarith only [hup, hba, hη_le, hc_abs, abs_nonneg innerC0]
            · have h1 := innerTheta_le_one hη0.le
              have hc0 : 0 ≤ |innerC0| := abs_nonneg _
              linarith only [h1, hlogPs, hc0]
          have hε_big : ε * (100 * Real.log Ps + 310 + 40 * |innerC0|) ≤ 1 := by
            have h1 : 1 + |η| ≤ 1 + 100 * Real.log Ps := by linarith only [hη_abs]
            have h2 : Cq * a ^ 6 * (1 + |η|) * (100 * Real.log Ps + 310 + 40 * |innerC0|) ≤ Ps :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)).trans hP_small
            unfold ε; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hPs0]; exact h2
          have hε1 : ε ≤ 1 := by
            have h50 : 1 ≤ 100 * Real.log Ps + 310 + 40 * |innerC0| := by
              have : 0 ≤ |innerC0| := abs_nonneg _; linarith only [hlogPs, this]
            nlinarith only [hε_big, h50, hε0]
          have hεθ : ε * innerTheta η ≤ 1 := by
            have h1 : innerTheta η ≤ 100 * Real.log Ps + 310 + 40 * |innerC0| := by linarith only [hθ_hi]
            exact (mul_le_mul_of_nonneg_left h1 hε0).trans hε_big
          have hqθ : innerQ η * innerTheta η ≤ 1 / 2 := by
            unfold innerQ
            have h1 : innerTheta η ≤ Real.exp (innerTheta η) := by linarith only [Real.add_one_le_exp (innerTheta η)]
            have h2 : Real.exp (-innerTheta η) * innerTheta η ≤ 1 := by
              rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact h1
            linarith only [h2]
          have hq0 : 0 ≤ innerQ η := by unfold innerQ; positivity
          have hq1 : innerQ η ≤ 1 / 2 := by
            unfold innerQ
            have : Real.exp (-innerTheta η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ_pos])
            linarith only [this]
          have hprod : (innerQ η + ε) * (innerTheta η + ε) ≤ 4 := by
            have hε2 : ε * ε ≤ 1 := by nlinarith only [hε0, hε1]
            have hqε : innerQ η * ε ≤ 1 / 2 := by nlinarith only [hq1, hε0, hε1]
            nlinarith only [hqθ, hqε, hεθ, hε2]
          have hνPs : ν * Ps ^ 2 ≤ 2 * P ^ 2 := by
            have hsq : Ps ^ 2 ≤ (21 / 20 * P) ^ 2 := pow_le_pow_left₀ hPs0.le hPs_hi 2
            have h1 : ν * Ps ^ 2 ≤ Ps ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hν2.le
            nlinarith only [h1, hsq, sq_nonneg P]
          have hν0 : 0 < ν := by linarith only [hν1]
          have hE_u' : E x ≤ ν * Ps ^ 2 * (innerQ η + ε) := by
            have h := (div_le_iff₀ (by positivity : 0 < ν * Ps ^ 2)).mp hE_u; linarith only [h]
          calc E x * f x ≤ (ν * Ps ^ 2 * (innerQ η + ε)) * (innerTheta η + ε) :=
                mul_le_mul hE_u' hf_u hf0 (mul_nonneg (by positivity) (add_nonneg hq0 hε0))
            _ = ν * Ps ^ 2 * ((innerQ η + ε) * (innerTheta η + ε)) := by ring
            _ ≤ (2 * P ^ 2) * 4 := mul_le_mul hνPs hprod (mul_nonneg (add_nonneg hq0 hε0) (add_nonneg hθ_pos.le hε0)) (by positivity)
            _ ≤ 100 * P ^ 2 := by nlinarith only [sq_nonneg P]
  exact ⟨hE_all, hF_all, hf_03⟩

/-- `profF ν β` and `profW ν β` are globally `C¹` on `ℝ` with derivatives `profF' ν β` and
`profW' ν β` (from `AsmFacts.ode` + `mZero_neumann`). -/
lemma profF_profW_hasDerivAt {ν β : ℝ}
    (hode : ∀ ξ ≥ 0, PhysODE (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) ξ)
    (hf'0 : asmF' canonK canonK' β ν (mZero canonK canonK' β ν) 0 = 0)
    (hw'0 : asmW' canonK canonK' β ν (mZero canonK canonK' β ν) 0 = 0) :
    (∀ x : ℝ, HasDerivAt (profF ν β) (profF' ν β x) x) ∧
    Continuous (profF' ν β) ∧
    (∀ x : ℝ, HasDerivAt (profW ν β) (profW' ν β x) x) ∧
    Continuous (profW' ν β) := by
  set y := mZero canonK canonK' β ν
  have heven : ∀ (g g' : ℝ → ℝ),
      (∀ ξ ≥ 0, HasDerivAt g (g' ξ) ξ) →
      (∀ ξ ≥ 0, DifferentiableAt ℝ g' ξ) →
      g' 0 = 0 →
      (∀ x : ℝ, HasDerivAt (fun t => g |t|) (if 0 ≤ x then g' x else -g' (-x)) x) ∧
      Continuous (fun x => if 0 ≤ x then g' x else -g' (-x)) := by
    intro g g' hdg hdg' hg'0
    refine ⟨fun x => ?_, ?_⟩
    · rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hnot : ¬ (0 ≤ x) := not_le.mpr hx
        simp only [hnot, ↓reduceIte]
        have hcomp := (hdg (-x) (by linarith only [hx])).comp x (hasDerivAt_neg x)
        have hev : (fun t => g |t|) =ᶠ[𝓝 x] fun t => g (-t) := by
          filter_upwards [Iio_mem_nhds hx] with t ht using by rw [abs_of_neg ht]
        exact (hcomp.congr_of_eventuallyEq hev).congr_deriv (by ring)
      · simp only [le_refl, ↓reduceIte, hg'0]
        have hR : HasDerivWithinAt (fun t => g |t|) 0 (Ici 0) 0 := by
          have h1 := (hdg 0 le_rfl).hasDerivWithinAt (s := Ici 0)
          rw [hg'0] at h1
          exact h1.congr (fun t ht => by rw [abs_of_nonneg ht]) (by rw [abs_zero])
        have hL : HasDerivWithinAt (fun t => g |t|) 0 (Iic 0) 0 := by
          have h1 := ((hdg 0 le_rfl).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).hasDerivWithinAt (s := Iic 0)
          rw [hg'0, zero_mul] at h1
          exact h1.congr
            (fun t ht => by dsimp only [Function.comp_apply]; rw [abs_of_nonpos (Set.mem_Iic.mp ht)])
            (by dsimp only [Function.comp_apply]; rw [abs_zero, neg_zero])
        have hU := hL.union hR
        rw [Iic_union_Ici] at hU
        exact hasDerivWithinAt_univ.mp hU
      · simp only [hx.le, ↓reduceIte]
        have hev : (fun t => g |t|) =ᶠ[𝓝 x] g := by
          filter_upwards [Ioi_mem_nhds hx] with t ht using by rw [abs_of_pos ht]
        exact (hdg x hx.le).congr_of_eventuallyEq hev
    · have hc_g' : ContinuousOn g' (Ici 0) := fun x hx => (hdg' x hx).continuousAt.continuousWithinAt
      have hcR : ContinuousOn (fun x => if 0 ≤ x then g' x else -g' (-x)) (Ici 0) :=
        hc_g'.congr fun x hx => by simp only [Set.mem_Ici.mp hx, ↓reduceIte]
      have hcL : ContinuousOn (fun x => if 0 ≤ x then g' x else -g' (-x)) (Iic 0) := by
        have hneg : ContinuousOn (fun x : ℝ => -g' (-x)) (Iic 0) :=
          (hc_g'.comp continuous_neg.continuousOn (fun x hx => by
            simp only [Set.mem_Iic, Set.mem_Ici] at hx ⊢; linarith only [hx])).neg
        refine hneg.congr fun x hx => ?_
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
        · simp [hg'0]
        · simp [not_le.mpr hlt]
      have hU := hcL.union_of_isClosed hcR isClosed_Iic isClosed_Ici
      rw [Iic_union_Ici] at hU
      exact continuousOn_univ.mp hU
  have hF := heven (asmF canonK canonK' β ν y) (asmF' canonK canonK' β ν y)
    (fun ξ hξ => (hode ξ hξ).1) (fun ξ hξ => (hode ξ hξ).2.1.differentiableAt) hf'0
  have hW := heven (asmW canonK canonK' β ν y) (asmW' canonK canonK' β ν y)
    (fun ξ hξ => (hode ξ hξ).2.2.1) (fun ξ hξ => (hode ξ hξ).2.2.2.differentiableAt) hw'0
  exact ⟨hF.1, hF.2, hW.1, hW.2⟩

private noncomputable def pinnedM (k : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x

private lemma pinnedM_nonneg (k : ℕ) : 0 ≤ pinnedM k :=
  setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) _) (gw_pos 1 x).le

private noncomputable def pinnedKnorm0 : ℝ :=
  √(2 * 120 ^ 3 * 10 ^ 10 + 240) + √1600 + √(2 * pinnedM 6) + 1

private noncomputable def pinnedKmass : ℝ :=
  1 + (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3)

private noncomputable def pinnedKnunorm : ℝ :=
  √(120 ^ 2 * 10 ^ 5) + √((400 : ℝ) ^ 2 * 10 ^ 5 * 2) +
    √((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) + 1

private noncomputable def pinnedKcold : ℝ :=
  120 ^ 2 * 10 ^ 5 + 240

private noncomputable def pinnedKtot : ℝ :=
  pinnedKnorm0 + pinnedKmass + pinnedKnunorm + 65 * pinnedKcold + 65

private lemma pinnedKtot_pos : 0 < pinnedKtot := by
  unfold pinnedKtot pinnedKnorm0 pinnedKmass pinnedKnunorm pinnedKcold
  have h1 := pinnedM_nonneg 3
  have h2 := pinnedM_nonneg 6
  positivity

private noncomputable def pinnedKq (q : ℕ) : ℝ :=
  √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240)) + √(3 ^ (2 * q) * 1600) +
    √(2 * pinnedM (2 * q + 6)) + 1

private lemma pinnedKq_pos (q : ℕ) : 0 < pinnedKq q := by
  unfold pinnedKq
  have h1 := pinnedM_nonneg (2 * q + 6)
  positivity

set_option maxHeartbeats 1600000 in
/-- Pure algebraic/analytic assembly of the 11 norm bounds of **#13 Lemma `filteredprepv6:pinned`**
from the three regional bounds `(hcold, hstrip, hhot)` via `three_region_pinned_norms`. -/
private lemma filteredprepv6_pinned_assemble {a ν μ P Ps x_c x_h H Jsp Kin Mc Ms Mh : ℝ} {q : ℕ}
    {Dcu Dcv : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP1 : 1 ≤ P) (hPs1 : 1 ≤ Ps) (hPsP : |Ps / P - 1| ≤ 1 / 20)
    (hμ_lo : Ps ^ (-(1 / ν)) / 10 ^ 5 ≤ μ) (hμ_hi : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)))
    (hm1_lo : 1 / 120 ≤ Ps * Real.exp (-(a / 2)))
    (hm1_hi : Ps * Real.exp (-(a / 2)) ≤ 120 * a ^ 2)
    (hH6 : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hMc0 : 0 ≤ Mc) (hMs0 : 0 ≤ Ms) (hMh0 : 0 ≤ Mh)
    (hxc_pos : 0 < x_c) (hxc1 : x_c ≤ 1) (hxh_lo : 1 ≤ x_h) (hxh_hi : x_h ≤ 3 / 2)
    (haxc : a * (1 - x_c ^ 2) ≤ 2) (hxh_le_Kin : x_h ≤ cutPoint Kin P)
    (hDcu_m : AEStronglyMeasurable Dcu (volume.restrict (Ioi 0)))
    (hDcv_m : AEStronglyMeasurable Dcv (volume.restrict (Ioi 0)))
    (hcold : ∀ x ∈ Icc 0 x_c, gwNu a ν x * |Dcu x| ≤ Mc * μ ∧ gw a x * |Dcv x| ≤ Mc / P)
    (hstrip : ∀ x ∈ Icc x_c x_h, |Dcu x| + |Dcv x| ≤ Ms)
    (hhot : ∀ x ≥ x_h, |Dcu x| ≤ Mh * P ^ (-H) * (1 + x) ^ 3 ∧ |Dcv x| ≤ Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3) :
    let S_M := Mc + Ms + Mh
    let N_val := pinnedKtot * (1 + a) ^ 6 * S_M
    let Nq_val := pinnedKq q * (1 + a) ^ 6 * S_M
    IntegrableOn (fun x => ((1 + x) ^ q * Dcu x) ^ 2 * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => ((1 + x) ^ q * Dcv x) ^ 2 * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => |Dcu x| * gwNu a ν x) (Ioi 0) ∧
    IntegrableOn (fun x => Dcu x ^ 2 * gwNu a ν x) (Ioi 0) ∧
    prepFnNorm a P H Jsp Kin Dcu Dcv ≤ N_val ∧
    x2Norm a (fun x => (1 + x) ^ q * Dcu x) (fun x => (1 + x) ^ q * Dcv x) ≤ Nq_val / √P ∧
    (∀ x ≥ 0, |Dcu x| + |Dcv x| ≤ N_val * (1 + x) ^ 3) ∧
    (∀ x ∈ Icc 0 3, |Dcu x| + |Dcv x| ≤ N_val) ∧
    (∀ x ≥ cutPoint Kin P, |Dcu x| ≤ N_val * P ^ (-H) * (1 + x) ^ 3) ∧
    xNuMass a ν Dcu ≤ N_val * μ ∧
    xNuNorm a ν Dcu ≤ N_val * √μ := by
  dsimp only
  have ha0 : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hμ0 : 0 < μ := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hPs0 _) (by norm_num)) hμ_lo
  have hPs_hi : Ps ≤ 2 * P := by
    have h1 := (abs_le.mp hPsP).2
    rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1
    linarith only [h1, hP0]
  have hM30 : 0 ≤ pinnedM 3 := pinnedM_nonneg 3
  have hM60 : 0 ≤ pinnedM 6 := pinnedM_nonneg 6
  have hMq0 : 0 ≤ pinnedM (2 * q + 6) := pinnedM_nonneg (2 * q + 6)
  have h3 := three_region_pinned_norms (a := a) (ν := ν) (μ := μ) (P := P) (Ps := Ps)
    (x_c := x_c) (x_h := x_h) (H := H) (Mc := Mc) (Ms := Ms) (Mh := Mh)
    ha800 hν1 hν2 hP1 hPs1 hPsP hμ_lo hμ_hi hm1_lo hm1_hi
    (by linarith only [hH6]) hMc0 hMs0 hMh0 hxc_pos hxc1 (hxc1.trans hxh_lo) hxh_lo hxh_hi haxc
    hDcu_m hDcv_m hcold hstrip hhot
  obtain ⟨hmom_all, ⟨hi_mass, hmass_bd⟩, ⟨hi_norm, hnorm_bd⟩⟩ := h3
  obtain ⟨hi_u0, hi_v0, hmom0_bd⟩ := hmom_all 0
  obtain ⟨hi_uq, hi_vq, hmomq_bd⟩ := hmom_all q
  set S_M : ℝ := Mc + Ms + Mh
  have hMc_le : Mc ≤ S_M := by simp only [S_M]; linarith only [hMs0, hMh0]
  have hMs_le : Ms ≤ S_M := by simp only [S_M]; linarith only [hMc0, hMh0]
  have hMh_le : Mh ≤ S_M := by simp only [S_M]; linarith only [hMc0, hMs0]
  have hSM0 : 0 ≤ S_M := by simp only [S_M]; linarith only [hMc0, hMs0, hMh0]
  have ha6_le : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 6
  have ha1_6 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha0])
  have ha4_6 : a ^ 4 ≤ (1 + a) ^ 6 :=
    (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 4).trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
  have ha1_le6 : a ≤ (1 + a) ^ 6 := (by linarith only [ha0] : a ≤ 1 + a).trans (le_self_pow₀ (by linarith only [ha0]) (by norm_num))
  have hpt_all : ∀ x ≥ 0, |Dcu x| + |Dcv x| ≤ (pinnedKcold * (1 + a) ^ 6 * S_M) * (1 + x) ^ 3 := by
    intro x hx
    have h1x3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx])
    have hKcold_ge2 : 2 ≤ pinnedKcold := by unfold pinnedKcold; norm_num
    rcases le_or_gt x x_c with hle | hgt
    · obtain ⟨hu_c, hv_c⟩ := hcold x ⟨hx, hle⟩
      have hea_hi : Real.exp (a / 2) ≤ 120 * Ps := by
        have h1 := mul_le_mul_of_nonneg_right hm1_lo (Real.exp_pos (a / 2)).le
        have e : Ps * Real.exp (-(a / 2)) * Real.exp (a / 2) = Ps := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [e] at h1; linarith only [h1]
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx (hle.trans hxc1)
      have hgw_inv : (gw a x)⁻¹ ≤ 120 * Ps := by
        have h1 : Real.exp (-(a / 2)) ≤ gw a x := by
          unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [hx2, ha800]
        calc (gw a x)⁻¹ ≤ (Real.exp (-(a / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
          _ = Real.exp (a / 2) := by rw [Real.exp_neg, inv_inv]
          _ ≤ 120 * Ps := hea_hi
      have hgwNu_inv : (gwNu a ν x)⁻¹ ≤ 120 ^ 2 * Ps ^ (1 / ν) := by
        have hgw_eq : gwNu a ν x = gw a x ^ (1 / ν) := by unfold gwNu gw; rw [← Real.exp_mul]; congr 1; ring
        rw [hgw_eq, ← Real.inv_rpow (gw_pos a x).le]
        have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
        have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (gw_pos a x).le) hgw_inv (by positivity : 0 ≤ 1 / ν)
        rw [Real.mul_rpow (by norm_num) hPs0.le] at h1
        have h120 : (120 : ℝ) ^ (1 / ν) ≤ 120 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
        rw [show (120 : ℝ) ^ (2 : ℝ) = 120 ^ 2 by norm_num] at h120
        exact h1.trans (mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hPs0.le _))
      have hμPs : μ * Ps ^ (1 / ν) ≤ 10 ^ 5 * a ^ 6 := by
        have hcancel : Ps ^ (-(1 / ν)) * Ps ^ (1 / ν) = 1 := by
          rw [← Real.rpow_add hPs0, neg_add_cancel, Real.rpow_zero]
        calc μ * Ps ^ (1 / ν) ≤ (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) * Ps ^ (1 / ν) :=
              mul_le_mul_of_nonneg_right hμ_hi (Real.rpow_nonneg hPs0.le _)
          _ = 10 ^ 5 * a ^ 6 * (Ps ^ (-(1 / ν)) * Ps ^ (1 / ν)) := by ring
          _ = 10 ^ 5 * a ^ 6 := by rw [hcancel, mul_one]
      have hu_pt : |Dcu x| ≤ 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc := by
        have hle1 : |Dcu x| ≤ Mc * μ * (gwNu a ν x)⁻¹ := by
          rw [mul_comm (gwNu a ν x)] at hu_c; exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr hu_c
        calc |Dcu x| ≤ Mc * μ * (120 ^ 2 * Ps ^ (1 / ν)) :=
              hle1.trans (mul_le_mul_of_nonneg_left hgwNu_inv (mul_nonneg hMc0 hμ0.le))
          _ = 120 ^ 2 * Mc * (μ * Ps ^ (1 / ν)) := by ring
          _ ≤ 120 ^ 2 * Mc * (10 ^ 5 * a ^ 6) := mul_le_mul_of_nonneg_left hμPs (mul_nonneg (by norm_num) hMc0)
          _ = 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc := by ring
      have hv_pt : |Dcv x| ≤ 240 * Mc := by
        have hle1 : |Dcv x| ≤ Mc / P * (gw a x)⁻¹ := by
          rw [mul_comm (gw a x)] at hv_c; exact (le_mul_inv_iff₀ (gw_pos a x)).mpr hv_c
        have hPsP2 : Ps / P ≤ 2 := by rw [div_le_iff₀ hP0]; linarith only [hPs_hi, hP0]
        calc |Dcv x| ≤ Mc / P * (120 * Ps) := hle1.trans (mul_le_mul_of_nonneg_left hgw_inv (div_nonneg hMc0 hP0.le))
          _ = 120 * Mc * (Ps / P) := by ring
          _ ≤ 120 * Mc * 2 := mul_le_mul_of_nonneg_left hPsP2 (mul_nonneg (by norm_num) hMc0)
          _ = 240 * Mc := by ring
      have htot : 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc + 240 * Mc ≤ pinnedKcold * (1 + a) ^ 6 * S_M := by
        have h1 : 120 ^ 2 * 10 ^ 5 * a ^ 6 + 240 ≤ pinnedKcold * (1 + a) ^ 6 := by
          unfold pinnedKcold; nlinarith only [ha6_le, ha1_6]
        calc 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc + 240 * Mc = (120 ^ 2 * 10 ^ 5 * a ^ 6 + 240) * Mc := by ring
          _ ≤ (pinnedKcold * (1 + a) ^ 6) * S_M :=
              mul_le_mul h1 hMc_le hMc0 (mul_nonneg (by linarith only [hKcold_ge2]) (by linarith only [ha1_6]))
      exact (add_le_add hu_pt hv_pt).trans (htot.trans (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by linarith only [hKcold_ge2]) (by linarith only [ha1_6])) hSM0) h1x3))
    · rcases le_or_gt x x_h with hle2 | hgt2
      · have h1 := hstrip x ⟨hgt.le, hle2⟩
        have h2 : Ms ≤ pinnedKcold * (1 + a) ^ 6 * S_M := by
          have : 1 ≤ pinnedKcold * (1 + a) ^ 6 := by nlinarith only [hKcold_ge2, ha1_6]
          calc Ms ≤ 1 * S_M := by linarith only [hMs_le]
            _ ≤ (pinnedKcold * (1 + a) ^ 6) * S_M := mul_le_mul_of_nonneg_right this hSM0
        exact h1.trans (h2.trans (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by linarith only [hKcold_ge2]) (by linarith only [ha1_6])) hSM0) h1x3))
      · obtain ⟨hu_h, hv_h⟩ := hhot x hgt2.le
        have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH6])
        have hP11 : P ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        have h1 : |Dcu x| + |Dcv x| ≤ 2 * Mh * (1 + x) ^ 3 := by
          have a1 := hu_h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hMh0 hPH1) (pow_nonneg (by linarith only [hx]) 3))
          have a2 := hv_h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hMh0 hP11) (pow_nonneg (by linarith only [hx]) 3))
          linarith only [a1, a2]
        have h2 : 2 * Mh ≤ pinnedKcold * (1 + a) ^ 6 * S_M := by
          have : 2 ≤ pinnedKcold * (1 + a) ^ 6 := by nlinarith only [hKcold_ge2, ha1_6]
          exact mul_le_mul this hMh_le hMh0 (mul_nonneg (by linarith only [hKcold_ge2]) (by linarith only [ha1_6]))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith only [hx]) 3))
  have hsqrt2 : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun {u v} hu hv => by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
    apply Real.sqrt_le_sqrt
    have hsu := Real.sq_sqrt hu
    have hsv := Real.sq_sqrt hv
    have hpu := Real.sqrt_nonneg u
    have hpv := Real.sqrt_nonneg v
    nlinarith only [hsu, hsv, hpu, hpv]
  have hsqrt3 : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → √(x + y + z) ≤ √x + √y + √z := fun hx hy hz =>
    (hsqrt2 (add_nonneg hx hy) hz).trans (add_le_add (hsqrt2 hx hy) le_rfl)
  have hmom_q_final : x2Norm a (fun x => (1 + x) ^ q * Dcu x) (fun x => (1 + x) ^ q * Dcv x) ≤
      pinnedKq q * (1 + a) ^ 6 * S_M / √P := by
    refine hmomq_bd.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := hsqrt3 (x := 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2)
      (y := 3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2) (z := 2 * Mh ^ 2 * pinnedM (2 * q + 6))
      (by positivity) (by positivity) (by positivity)
    have hA : √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2) ≤
        √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240)) * (1 + a) ^ 6 * S_M := by
      have ha12 : (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) ≤ (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6) ^ 2 := by
        have h12 : a ^ 12 ≤ ((1 + a) ^ 6) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 12
        have h1_12 : (1 : ℝ) ≤ ((1 + a) ^ 6) ^ 2 := one_le_pow₀ ha1_6
        nlinarith only [h12, h1_12]
      have hsq : 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 ≤
          2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have hmc : Mc ^ 2 ≤ S_M ^ 2 := pow_le_pow_left₀ hMc0 hMc_le 2
        calc 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2
            ≤ 2 ^ (2 * q) * ((2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6) ^ 2) * S_M ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha12 (by positivity)) hmc (sq_nonneg _) (by positivity)
          _ = 2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2 := by ring
      calc _ ≤ √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(2 ^ (2 * q) * (2 * 120 ^ 3 * 10 ^ 10 + 240)) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hB : √(3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2) ≤ √(3 ^ (2 * q) * 1600) * (1 + a) ^ 6 * S_M := by
      have hsq : 3 ^ (2 * q) * 1600 * a ^ 2 * Ms ^ 2 ≤ 3 ^ (2 * q) * 1600 * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : a ^ 2 * Ms ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ ha0.le ha1_le6 2) (pow_le_pow_left₀ hMs0 hMs_le 2) (sq_nonneg _) (sq_nonneg _)
        have h30 : (0 : ℝ) ≤ 3 ^ (2 * q) * 1600 := by positivity
        have := mul_le_mul_of_nonneg_left h1 h30
        linarith only [this]
      calc _ ≤ √(3 ^ (2 * q) * 1600 * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(3 ^ (2 * q) * 1600) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hC : √(2 * Mh ^ 2 * pinnedM (2 * q + 6)) ≤ √(2 * pinnedM (2 * q + 6)) * (1 + a) ^ 6 * S_M := by
      have hsq : 2 * Mh ^ 2 * pinnedM (2 * q + 6) ≤ (2 * pinnedM (2 * q + 6)) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : Mh ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 :=
          pow_le_pow_left₀ hMh0 (hMh_le.trans (le_mul_of_one_le_left hSM0 ha1_6)) 2
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMq0)
        linarith only [this]
      calc _ ≤ √((2 * pinnedM (2 * q + 6)) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(2 * pinnedM (2 * q + 6)) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMq0), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hMq_eq : (∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * q + 6) * gw 1 x) = pinnedM (2 * q + 6) := rfl
    rw [hMq_eq]
    unfold pinnedKq
    nlinarith only [h1, hA, hB, hC, ha1_6, hSM0]
  have hnorm0_final : √P * x2Norm a Dcu Dcv ≤ pinnedKnorm0 * (1 + a) ^ 6 * S_M := by
    have heq : x2Norm a (fun x => (1 + x) ^ 0 * Dcu x) (fun x => (1 + x) ^ 0 * Dcv x) = x2Norm a Dcu Dcv := by
      simp only [pow_zero, one_mul]
    rw [heq] at hmom0_bd
    have h1 := hsqrt3 (x := 2 ^ (2 * 0) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2)
      (y := 3 ^ (2 * 0) * 1600 * a ^ 2 * Ms ^ 2) (z := 2 * Mh ^ 2 * pinnedM 6)
      (by positivity) (by positivity) (by positivity)
    have hA : √(2 ^ (2 * 0) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2) ≤
        √(2 * 120 ^ 3 * 10 ^ 10 + 240) * (1 + a) ^ 6 * S_M := by
      simp only [mul_zero, pow_zero, one_mul]
      have ha12 : (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) ≤ (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6) ^ 2 := by
        have h12 : a ^ 12 ≤ ((1 + a) ^ 6) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 12
        have h1_12 : (1 : ℝ) ≤ ((1 + a) ^ 6) ^ 2 := one_le_pow₀ ha1_6
        nlinarith only [h12, h1_12]
      have hsq : (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 ≤
          (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        calc (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2
            ≤ ((2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6) ^ 2) * S_M ^ 2 :=
              mul_le_mul ha12 (pow_le_pow_left₀ hMc0 hMc_le 2) (sq_nonneg _) (by positivity)
          _ = (2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2 := by ring
      calc _ ≤ √((2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(2 * 120 ^ 3 * 10 ^ 10 + 240) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hB : √(3 ^ (2 * 0) * 1600 * a ^ 2 * Ms ^ 2) ≤ √1600 * (1 + a) ^ 6 * S_M := by
      simp only [mul_zero, pow_zero, one_mul]
      have hsq : 1600 * a ^ 2 * Ms ^ 2 ≤ 1600 * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : a ^ 2 * Ms ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ ha0.le ha1_le6 2) (pow_le_pow_left₀ hMs0 hMs_le 2) (sq_nonneg _) (sq_nonneg _)
        linarith only [h1]
      calc _ ≤ √(1600 * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √1600 * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hC : √(2 * Mh ^ 2 * pinnedM 6) ≤ √(2 * pinnedM 6) * (1 + a) ^ 6 * S_M := by
      have hsq : 2 * Mh ^ 2 * pinnedM 6 ≤ (2 * pinnedM 6) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : Mh ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 :=
          pow_le_pow_left₀ hMh0 (hMh_le.trans (le_mul_of_one_le_left hSM0 ha1_6)) 2
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM60)
        linarith only [this]
      calc _ ≤ √((2 * pinnedM 6) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(2 * pinnedM 6) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM60), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hmul : √P * x2Norm a Dcu Dcv ≤
        √(2 ^ (2 * 0) * (2 * 120 ^ 3 * 10 ^ 10 * a ^ 12 + 240) * Mc ^ 2 +
          3 ^ (2 * 0) * 1600 * a ^ 2 * Ms ^ 2 + 2 * Mh ^ 2 * pinnedM 6) := by
      have := mul_le_mul_of_nonneg_left hmom0_bd (Real.sqrt_nonneg P)
      rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP0).ne'] at this
    unfold pinnedKnorm0; nlinarith only [hmul, h1, hA, hB, hC, ha1_6, hSM0]
  have hprep_final : prepFnNorm a P H Jsp Kin Dcu Dcv ≤ pinnedKtot * (1 + a) ^ 6 * S_M := by
    unfold prepFnNorm prepNorm
    have hS_bd : sSup ((fun x => |Dcu x| + |Dcv x|) '' Icc 0 3) ≤ 64 * (pinnedKcold * (1 + a) ^ 6 * S_M) := by
      refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1x : (1 + x) ^ 3 ≤ 64 := by
        have : (1 + x) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 3
        norm_num at this; exact this
      have h0 : 0 ≤ pinnedKcold * (1 + a) ^ 6 * S_M :=
        mul_nonneg (mul_nonneg (by unfold pinnedKcold; norm_num) (by linarith only [ha1_6])) hSM0
      exact (hpt_all x hx.1).trans (by nlinarith only [h1x, h0])
    have hT_bd : P ^ H * sSup ((fun x => (1 + x) ^ (-Jsp) * |Dcu x|) '' Ici (1 + (Kin * Real.log P - innerC0) / P)) ≤
        S_M := by
      have hsup : sSup ((fun x => (1 + x) ^ (-Jsp) * |Dcu x|) '' Ici (1 + (Kin * Real.log P - innerC0) / P)) ≤
          Mh * P ^ (-H) := by
        refine csSup_le (nonempty_Ici.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_xh : x_h ≤ x := hxh_le_Kin.trans hx
        have hx0 : 0 ≤ x := by linarith only [hxh_lo, hx_xh]
        have hu_h := (hhot x hx_xh).1
        have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ 3 ≤ 1 := by
          rw [← Real.rpow_natCast (1 + x) 3, ← Real.rpow_add (by linarith only [hx0])]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by push_cast; linarith only [hJsp])
        calc (1 + x) ^ (-Jsp) * |Dcu x|
            ≤ (1 + x) ^ (-Jsp) * (Mh * P ^ (-H) * (1 + x) ^ 3) :=
              mul_le_mul_of_nonneg_left hu_h (Real.rpow_nonneg (by linarith only [hx0]) _)
          _ = Mh * P ^ (-H) * ((1 + x) ^ (-Jsp) * (1 + x) ^ 3) := by ring
          _ ≤ Mh * P ^ (-H) * 1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hMh0 (Real.rpow_nonneg hP0.le _))
          _ = Mh * P ^ (-H) := mul_one _
      have hcancel : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
      calc P ^ H * sSup ((fun x => (1 + x) ^ (-Jsp) * |Dcu x|) '' Ici (1 + (Kin * Real.log P - innerC0) / P))
          ≤ P ^ H * (Mh * P ^ (-H)) := mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP0.le _)
        _ = Mh * (P ^ H * P ^ (-H)) := by ring
        _ = Mh := by rw [hcancel, mul_one]
        _ ≤ S_M := hMh_le
    have hX2_eq : √(∫ x in Ioi (0 : ℝ), (Dcu x ^ 2 + Dcv x ^ 2) * gw a x) = x2Norm a Dcu Dcv := rfl
    rw [hX2_eq]
    have hSM_le : S_M ≤ (1 + a) ^ 6 * S_M := le_mul_of_one_le_left hSM0 ha1_6
    have hK64 : pinnedKnorm0 + 64 * pinnedKcold + 1 ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKcold pinnedKmass pinnedKnunorm
      have h1 : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3) := mul_nonneg (by norm_num) (by linarith only [hM30])
      have h2 : 0 ≤ √(120 ^ 2 * 10 ^ 5) + √((400 : ℝ) ^ 2 * 10 ^ 5 * 2) + √((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) := by positivity
      linarith only [h1, h2]
    nlinarith only [hnorm0_final, hS_bd, hT_bd, hSM_le, hK64, ha1_6, hSM0]
  have hpt_final : ∀ x ≥ 0, |Dcu x| + |Dcv x| ≤ pinnedKtot * (1 + a) ^ 6 * S_M * (1 + x) ^ 3 := fun x hx => by
    refine (hpt_all x hx).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith only [hx]) 3))
    have hK : pinnedKcold ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKnorm0 pinnedKmass pinnedKnunorm pinnedKcold
      have h1 : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3) := mul_nonneg (by norm_num) (by linarith only [hM30])
      linarith only [h1,
        Real.sqrt_nonneg (2 * 120 ^ 3 * 10 ^ 10 + 240), Real.sqrt_nonneg (1600 : ℝ),
        Real.sqrt_nonneg (2 * pinnedM 6), Real.sqrt_nonneg (120 ^ 2 * 10 ^ 5),
        Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * 2), Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith only [ha1_6])) hSM0
  have h03_final : ∀ x ∈ Icc (0 : ℝ) 3, |Dcu x| + |Dcv x| ≤ pinnedKtot * (1 + a) ^ 6 * S_M := fun x hx => by
    have h1x : (1 + x) ^ 3 ≤ 64 := by
      have : (1 + x) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 3
      norm_num at this; exact this
    refine (hpt_all x hx.1).trans ?_
    have hK : 64 * pinnedKcold ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKnorm0 pinnedKmass pinnedKnunorm pinnedKcold
      have h1 : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3) := mul_nonneg (by norm_num) (by linarith only [hM30])
      linarith only [h1,
        Real.sqrt_nonneg (2 * 120 ^ 3 * 10 ^ 10 + 240), Real.sqrt_nonneg (1600 : ℝ),
        Real.sqrt_nonneg (2 * pinnedM 6), Real.sqrt_nonneg (120 ^ 2 * 10 ^ 5),
        Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * 2), Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6)]
    have hKcold0 : (0 : ℝ) ≤ pinnedKcold := by unfold pinnedKcold; norm_num
    have h1 := mul_le_mul_of_nonneg_left h1x
      (mul_nonneg (mul_nonneg hKcold0 (by linarith only [ha1_6] : (0 : ℝ) ≤ (1 + a) ^ 6)) hSM0)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith only [ha1_6] : (0 : ℝ) ≤ (1 + a) ^ 6)) hSM0
    linarith only [h1, h2]
  have htail_final : ∀ x ≥ cutPoint Kin P, |Dcu x| ≤ pinnedKtot * (1 + a) ^ 6 * S_M * P ^ (-H) * (1 + x) ^ 3 := fun x hx => by
    have hx_xh : x_h ≤ x := hxh_le_Kin.trans hx
    have hx0 : 0 ≤ x := by linarith only [hxh_lo, hx_xh]
    have hu_h := (hhot x hx_xh).1
    refine hu_h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le _)) (pow_nonneg (by linarith only [hx0]) 3))
    have hK1 : 1 ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKnorm0 pinnedKmass pinnedKnunorm pinnedKcold
      have h1 : (0 : ℝ) ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3) := mul_nonneg (by norm_num) (by linarith only [hM30])
      linarith only [h1,
        Real.sqrt_nonneg (2 * 120 ^ 3 * 10 ^ 10 + 240), Real.sqrt_nonneg (1600 : ℝ),
        Real.sqrt_nonneg (2 * pinnedM 6), Real.sqrt_nonneg (120 ^ 2 * 10 ^ 5),
        Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * 2), Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6)]
    have h1 : 1 ≤ pinnedKtot * (1 + a) ^ 6 := by nlinarith only [hK1, ha1_6]
    calc Mh ≤ 1 * S_M := by linarith only [hMh_le]
      _ ≤ (pinnedKtot * (1 + a) ^ 6) * S_M := mul_le_mul_of_nonneg_right h1 hSM0
  have hmass_final : xNuMass a ν Dcu ≤ pinnedKtot * (1 + a) ^ 6 * S_M * μ := by
    have hM3_eq : (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x) = pinnedM 3 := rfl
    rw [hM3_eq] at hmass_bd
    refine hmass_bd.trans (mul_le_mul_of_nonneg_right ?_ hμ0.le)
    have h1 : Mc + (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms + Mh * pinnedM 3) ≤ pinnedKmass * (1 + a) ^ 6 * S_M := by
      have hms_h : 2 * Ms + Mh * pinnedM 3 ≤ (2 + pinnedM 3) * S_M := by
        have a1 := mul_le_mul_of_nonneg_left hMs_le (by norm_num : (0 : ℝ) ≤ 2)
        have a2 := mul_le_mul_of_nonneg_right hMh_le hM30
        linarith only [a1, a2]
      have hsec : (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms + Mh * pinnedM 3) ≤
          ((400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3)) * (1 + a) ^ 6 * S_M := by
        have e : (400 * a ^ 2) ^ 2 * 10 ^ 5 = ((400 : ℝ) ^ 2 * 10 ^ 5) * a ^ 4 := by ring
        rw [e]
        have := mul_le_mul (mul_le_mul_of_nonneg_left ha4_6 (by norm_num : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5))
          hms_h (add_nonneg (mul_nonneg (by norm_num) hMs0) (mul_nonneg hMh0 hM30))
          (mul_nonneg (by norm_num) (by linarith only [ha1_6]))
        linarith only [this]
      have hmc' : Mc ≤ 1 * (1 + a) ^ 6 * S_M := by nlinarith only [hMc_le, ha1_6, hSM0]
      unfold pinnedKmass; linarith only [hmc', hsec]
    have hK : pinnedKmass ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKnorm0 pinnedKnunorm pinnedKcold
      linarith only [Real.sqrt_nonneg (2 * 120 ^ 3 * 10 ^ 10 + 240), Real.sqrt_nonneg (1600 : ℝ),
        Real.sqrt_nonneg (2 * pinnedM 6), Real.sqrt_nonneg (120 ^ 2 * 10 ^ 5),
        Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * 2), Real.sqrt_nonneg ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6)]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith only [ha1_6])) hSM0)
  have hnorm_final : xNuNorm a ν Dcu ≤ pinnedKtot * (1 + a) ^ 6 * S_M * √μ := by
    have hM6_eq : (∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x) = pinnedM 6 := rfl
    rw [hM6_eq] at hnorm_bd
    refine hnorm_bd.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hsplit : 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 +
        (400 * a ^ 2) ^ 2 * 10 ^ 5 * (2 * Ms ^ 2 + Mh ^ 2 * pinnedM 6) =
        120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 + (400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2 +
        (400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2 := by ring
    rw [hsplit]
    have h1 := hsqrt3 (x := 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2)
      (y := (400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2)
      (z := (400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2) (by positivity) (by positivity) (by positivity)
    have hA : √(120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2) ≤ √(120 ^ 2 * 10 ^ 5) * (1 + a) ^ 6 * S_M := by
      have hsq : 120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2 ≤ (120 ^ 2 * 10 ^ 5) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : a ^ 6 * Mc ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have ha612 : a ^ 6 ≤ (1 + a) ^ 12 :=
            ha6_le.trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
          exact mul_le_mul ha612 (pow_le_pow_left₀ hMc0 hMc_le 2) (sq_nonneg _) (pow_nonneg (by linarith only [ha0]) 12)
        have := mul_le_mul_of_nonneg_left h1 (by norm_num : 0 ≤ (120 : ℝ) ^ 2 * 10 ^ 5)
        linarith only [this]
      calc _ ≤ √((120 ^ 2 * 10 ^ 5) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(120 ^ 2 * 10 ^ 5) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hB : √((400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2) ≤
        √((400 : ℝ) ^ 2 * 10 ^ 5 * 2) * (1 + a) ^ 6 * S_M := by
      have hsq : (400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2 ≤
          ((400 : ℝ) ^ 2 * 10 ^ 5 * 2) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : a ^ 4 * Ms ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have ha412 : a ^ 4 ≤ (1 + a) ^ 12 :=
            ha4_6.trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
          exact mul_le_mul ha412 (pow_le_pow_left₀ hMs0 hMs_le 2) (sq_nonneg _) (pow_nonneg (by linarith only [ha0]) 12)
        have e : (400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2 = ((400 : ℝ) ^ 2 * 10 ^ 5 * 2) * (a ^ 4 * Ms ^ 2) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      calc _ ≤ √(((400 : ℝ) ^ 2 * 10 ^ 5 * 2) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √((400 : ℝ) ^ 2 * 10 ^ 5 * 2) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hC : √((400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2) ≤
        √((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) * (1 + a) ^ 6 * S_M := by
      have hsq : (400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2 ≤
          ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) * ((1 + a) ^ 6 * S_M) ^ 2 := by
        have h1 : a ^ 4 * Mh ^ 2 ≤ ((1 + a) ^ 6 * S_M) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have ha412 : a ^ 4 ≤ (1 + a) ^ 12 :=
            ha4_6.trans (pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num))
          exact mul_le_mul ha412 (pow_le_pow_left₀ hMh0 hMh_le 2) (sq_nonneg _) (pow_nonneg (by linarith only [ha0]) 12)
        have e : (400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2 = ((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) * (a ^ 4 * Mh ^ 2) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hM60)
      calc _ ≤ √(((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) * ((1 + a) ^ 6 * S_M) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √((400 : ℝ) ^ 2 * 10 ^ 5 * pinnedM 6) * ((1 + a) ^ 6 * S_M) := by
            rw [Real.sqrt_mul (mul_nonneg (by norm_num) hM60), Real.sqrt_sq (mul_nonneg (by linarith only [ha1_6]) hSM0)]
        _ = _ := by ring
    have hK : pinnedKnunorm ≤ pinnedKtot := by
      unfold pinnedKtot pinnedKnorm0 pinnedKmass pinnedKcold
      have h1 : 0 ≤ (400 : ℝ) ^ 2 * 10 ^ 5 * (2 + pinnedM 3) := mul_nonneg (by norm_num) (by linarith only [hM30])
      linarith only [h1, Real.sqrt_nonneg (2 * 120 ^ 3 * 10 ^ 10 + 240), Real.sqrt_nonneg (1600 : ℝ),
        Real.sqrt_nonneg (2 * pinnedM 6)]
    have hnu1 : √(120 ^ 2 * 10 ^ 5 * a ^ 6 * Mc ^ 2) +
        √((400 * a ^ 2) ^ 2 * 10 ^ 5 * 2 * Ms ^ 2) +
        √((400 * a ^ 2) ^ 2 * 10 ^ 5 * pinnedM 6 * Mh ^ 2) ≤ pinnedKnunorm * (1 + a) ^ 6 * S_M := by
      unfold pinnedKnunorm; nlinarith only [hA, hB, hC, ha1_6, hSM0]
    exact (h1.trans hnu1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith only [ha1_6])) hSM0)
  exact ⟨hi_uq, hi_vq, hi_mass, hi_norm, hprep_final, hmom_q_final,
    hpt_final, h03_final, htail_final, hmass_final, hnorm_final⟩

/-- Repaired statement of **#13 Lemma `filteredprepv6:pinned`** (paper line 24435):
adds the explicit hot-cut width compatibility `22 + 220 * (C.H + 10) ≤ C.Kin` (matching paper
line 24436: "For a sufficiently wide fixed hot cut `K`"). -/
def filteredprepv6_pinned_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  22 + 220 * (C.H + 10) ≤ C.Kin → filteredprepv6_pinned_statement' PF C

set_option maxHeartbeats 4000000 in
/-- Core version of **#13 Lemma `filteredprepv6:pinned`** returning continuity on `(0, ∞)` and
all `IntegrableOn` witnesses in addition to the verbatim conclusions of `filteredprepv6_pinned_statement'`
(used by both `#13` and `#16`). -/
lemma filteredprepv6_pinned_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hpin : Need.centralpinv4_theorem_all PF)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin) :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ β (hβ : βmin ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let S := PF.five β hβ
          ∀ i ∈ centralModes,
            let Dcu := dilOp (S.chiU i)
            let Dcv := dilOp (S.chiV i)
            ContinuousOn Dcu (Ioi 0) ∧ ContinuousOn Dcv (Ioi 0) ∧
            IntegrableOn (fun x => ((1 + x) ^ q * Dcu x) ^ 2 * gw a x) (Ioi 0) ∧
            IntegrableOn (fun x => ((1 + x) ^ q * Dcv x) ^ 2 * gw a x) (Ioi 0) ∧
            IntegrableOn (fun x => |Dcu x| * gwNu a ν x) (Ioi 0) ∧
            IntegrableOn (fun x => Dcu x ^ 2 * gwNu a ν x) (Ioi 0) ∧
            prepFnNorm a P C.H C.Jsp C.Kin Dcu Dcv ≤ N.eval a ∧
            x2Norm a (fun x => (1 + x) ^ q * Dcu x) (fun x => (1 + x) ^ q * Dcv x) ≤
              Nq.eval a / √P ∧
            (∀ x ≥ 0, |Dcu x| + |Dcv x| ≤ N.eval a * (1 + x) ^ 3) ∧
            (∀ x ∈ Icc 0 3, |Dcu x| + |Dcv x| ≤ N.eval a) ∧
            (∀ x ≥ cutPoint C.Kin P, |Dcu x| ≤ N.eval a * P ^ (-C.H) * (1 + x) ^ 3) ∧
            xNuMass a ν Dcu ≤ N.eval a * μ ∧
            xNuNorm a ν Dcu ≤ N.eval a * √μ := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hH6 : 6 ≤ C.H := C.hH
  have hHpos : 0 < C.H := by linarith only [hH6]
  set K_h_ex : ℝ := 20 + 200 * (C.H + 10)
  have hKh_ex_pos : 0 < K_h_ex := by positivity
  have hKh_ex_ge200 : 200 ≤ K_h_ex := by simp only [K_h_ex]; linarith only [hH6]
  set M_wide : ℝ := 2 * K_h_ex + 10
  have hMwide1 : 1 ≤ M_wide := by simp only [M_wide]; linarith only [hKh_ex_ge200]
  -- Gather all needed families
  obtain ⟨Npin, β_pin, hβpin_m, hpin_bd⟩ := hpin M_wide hMwide1
  obtain ⟨K_h_big, _, N_mode, N_D, _, KN, _, Cq, _, hKh_big_ge, _, _, hNmode0, hND0, _, hKN0, _,
    hCq0, _, β_id, hβid_m, hid⟩ :=
    fiveMode_identify_central PF (K_strip := K_h_ex) hKh_ex_pos.le hHpos (q := 0) le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, C_nat, C_vflux, _, _, _, _, _, _, _, _, _, _, _, _,
    hCnat0, hCvflux0, β_cb, hβcb_m, hcb⟩ :=
    fiveMode_central_cold_bounds PF (K_strip := K_h_ex) hKh_ex_pos.le hHpos
  obtain ⟨β_cd, _, hcd⟩ := cold_DFa_bounds hν1 hν2 hCq0
  obtain ⟨β_dp, hdp⟩ := DFa_pointwise_family canonColdFamily (B := C.H + 1) (by linarith only [hH6])
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith only [hH6])
  obtain ⟨β_hf, hhf⟩ := hot_flat_reference_family canonColdFamily
  obtain ⟨_, _, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨β_S, hSt⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_finf, hfinf⟩ := CentralSp.hot_f_eventually_ge_one canonColdFamily hν1 hν2
  set N_col : ℝ := max KN 1
  have hNcol0 : 0 ≤ N_col := by positivity
  set B_hot : ℝ := 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)) +
    200 * (2 * N_mode + 1))
  have hBhot0 : 0 ≤ B_hot := by positivity
  obtain ⟨A_hot, hA_hot⟩ := CentralSp.hot_scale_thresholds
    (C₁ := 2 * K_h_ex) (C₂ := 400 * (C.H + 10)) (B := B_hot)
    (by positivity) (by positivity) hBhot0
  -- Extra `a` thresholds for `x_c`, `x_h`, `directHyp_EF_bounds`, `x_DFa ≤ x_h ≤ cutPoint C.Kin P`
  set C_a_poly : ℝ := 4 * (K_h_ex + 400 + |innerC0|) + Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) + 100
  obtain ⟨a_cut, ha_cut⟩ := eventually_atTop.mp
    ((eventually_poly_le_exp C_a_poly (1 / 3) 9 (by norm_num)).and
      (eventually_poly_le_exp Cq (97 / 3) 0 (by norm_num)))
  set A_req : ℝ := max (max A_hot a_cut) (max 800 (40 * (K_h_ex + |innerC0| + 10)))
  obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop A_req)
  -- Polynomial envelopes for `Mc`, `Ms`, `Mh`, and global `N`
  set K_Nh : ℝ := 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) + 400 * N_mode + 400
  have hKNh0 : 0 ≤ K_Nh := by positivity
  set C_eig : ℝ := 4 / (1 - ν) + 24 * pocketN0 + 2 ^ C.H
  have hCeig0 : 0 ≤ C_eig := by have := four_le_pocketN0; positivity
  set P_pin : PosPoly := Npin.add (PosPoly.oneAddPow 1 one_pos 1)
  set P_Mc : PosPoly := (PosPoly.oneAddPow (C_nat + 2 * C_vflux + 1) (by positivity) 35).add
    ((PosPoly.oneAddPow 42 (by norm_num) 2).mul P_pin)
  set P_Ms : PosPoly := (PosPoly.oneAddPow (3 * Real.exp 2 * (1220 + 24 * 240)) (by positivity) 1).mul P_pin
  set P_Mh : PosPoly := (PosPoly.oneAddPow (K_Nh * (2 ^ C.H + C_eig) + 1) (by positivity) 26).add
    ((PosPoly.oneAddPow 34 (by norm_num) 1).mul P_pin)
  set N_all : PosPoly :=
    ((PosPoly.oneAddPow pinnedKtot pinnedKtot_pos 6).mul (P_Mc.add (P_Ms.add P_Mh)))
  set βstar : ℝ := max (max (max β_pin β_id) (max β_cb β_cd))
    (max (max (max β_dp β_hp) (max β_hf β_Fa)) (max (max β_S β_Z) (max (max β_A β_finf) β_a)))
  have hβstar_m : βmin ≤ βstar :=
    le_trans hβpin_m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N_all, βstar, hβstar_m, fun q => ?_⟩
  set Nq : PosPoly := (PosPoly.oneAddPow (pinnedKq q) (pinnedKq_pos q) 6).mul (P_Mc.add (P_Ms.add P_Mh))
  refine ⟨Nq, fun β hβm hβs => ?_⟩
  -- Unpack all `β` thresholds
  have hL := le_trans (le_max_left _ _) hβs
  have hR := le_trans (le_max_right _ _) hβs
  have b_pin : β_pin ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have b_id : β_id ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have b_cb : β_cb ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have b_cd : β_cd ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hRL := le_trans (le_max_left _ _) hR
  have hRR := le_trans (le_max_right _ _) hR
  have b_dp : β_dp ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
  have b_hp : β_hp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
  have b_hf : β_hf ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
  have b_Fa : β_Fa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
  have b_S : β_S ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
  have b_Z : β_Z ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
  have b_A : β_A ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hRR
  have b_finf : β_finf ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hRR
  have b_a : β_a ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRR
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  set y := mZero canonK canonK' β ν
  obtain ⟨Ps, ha800, hP0, hPs0, hPsP, hμ0, hμ1, hμa4, hDEc, hDFc, hDir,
    hSwk_neg, hSwk_le1, _, hSwk_asymp, hSamp_pos, _, hSamp_le1, _, hSamp_P,
    _, _, _, _, _, hS_phi⟩ := hid β hβm b_id
  obtain ⟨Ps_cb, _, _, hPscb0, hPscb_close, _, _, _, _, _, hDir_cb, _, _, hcb_all⟩ :=
    hcb β hβm b_cb
  have hSteady := hSt β b_S ν hνI
  obtain ⟨hyZ, hyG⟩ := hZ β b_Z ν hνI
  have F := hA β b_A ν hνI _ hyZ hyG
  obtain ⟨hdp_03, hdp_hot⟩ := hdp β b_dp ν hνI
  obtain ⟨_, hhp_pt⟩ := hhp β b_hp ν hνI
  have hhf_pt := hhf β b_hf ν hνI
  obtain ⟨hFa_pt, _, _⟩ := hFa β b_Fa ν hνI
  have hf_inf := hfinf β b_finf
  have ha_req : A_req ≤ a := hβa β b_a
  have ha0 : 0 < a := by linarith only [ha800]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
  have hPs_lo : 19 / 20 * P ≤ Ps := by
    have h1 := (abs_le.mp hPsP).1; rw [le_sub_iff_add_le, le_div_iff₀ hP0] at h1; linarith only [h1]
  have hPs_hi : Ps ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
  have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPsl]
  have hlogPs_lo : a / 3 ≤ Real.log Ps := by
    have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rwa [Real.log_exp] at this
  have hlogPs_hi : Real.log Ps ≤ a := by
    have := Real.log_le_log hPs0 hDir.hPa.2; rwa [Real.log_exp] at this
  have hlogP_hi : Real.log P ≤ a + 1 := by
    have h1 : P ≤ 2 * Ps := by linarith only [hPs_lo, hP0]
    have h2 : Real.log P ≤ Real.log 2 + Real.log Ps := by
      rw [← Real.log_mul two_ne_zero hPs0.ne']; exact Real.log_le_log hP0 h1
    have h3 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
    linarith only [h2, h3, hlogPs_hi]
  have hlogPs_P : Real.log Ps ≤ Real.log P + 1 := by
    have h1 : Ps ≤ 2 * P := by linarith only [hPs_hi, hP0]
    have h2 : Real.log Ps ≤ Real.log 2 + Real.log P := by
      rw [← Real.log_mul two_ne_zero hP0.ne']; exact Real.log_le_log hPs0 h1
    have h3 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
    linarith only [h2, h3]
  have hlogP_Ps : Real.log P ≤ Real.log Ps + 1 := by
    have h1 : P ≤ 2 * Ps := by linarith only [hPs_lo, hP0]
    have h2 : Real.log P ≤ Real.log 2 + Real.log Ps := by
      rw [← Real.log_mul two_ne_zero hPs0.ne']; exact Real.log_le_log hP0 h1
    have h3 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
    linarith only [h2, h3]
  have hlogP_lo : 4 * (K_h_ex + |innerC0| + 10) ≤ Real.log P := by
    have ha40 : 40 * (K_h_ex + |innerC0| + 10) ≤ a :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_req
    linarith only [ha40, hlogPs_lo, hlogPs_P, hKh_ex_pos, abs_nonneg innerC0]
  have hlogβP : Real.log β ≤ Real.log P := by
    have hPβ : β ≤ P := by
      have h := (abs_le.mp F.hPβ).1
      change -(4 * β) ≤ P - β * a at h
      nlinarith only [h, ha800, F.hβ]
    exact Real.log_le_log F.hβ hPβ
  -- Scale thresholds from `a_cut` and `A_hot`
  obtain ⟨hca1, hca2⟩ := ha_cut a (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha_req)
  have hC_a_Ps : C_a_poly * a ^ 9 ≤ Ps := by
    have h1 : C_a_poly * a ^ 9 ≤ C_a_poly * (a + 1) ^ 9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 9) (by positivity)
    have h2 : Real.exp (1 / 3 * a) ≤ Ps := by
      rw [show (1 / 3 : ℝ) * a = a / 3 by ring]; exact hDir.hPa.1
    exact (h1.trans hca1).trans h2
  have hPs97 : Cq * Ps ^ (-(97 : ℝ)) ≤ 1 := by
    have h1 : Cq ≤ Real.exp (97 / 3 * a) := by simpa only [pow_zero, mul_one] using hca2
    have h2 : Real.exp (97 / 3 * a) ≤ Ps ^ (97 : ℝ) := by
      rw [Real.rpow_def_of_pos hPs0]; apply Real.exp_le_exp.mpr
      have : 97 / 3 * a = (a / 3) * 97 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hlogPs_lo (by norm_num)
    rw [Real.rpow_neg hPs0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hPs0 _)]
    exact h1.trans h2
  have hP_EF_small : Cq * a ^ 6 * (1 + 100 * Real.log Ps) * (100 * Real.log Ps + 310 + 40 * |innerC0|) ≤ Ps := by
    have hlogPs0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    have h1 : 1 + 100 * Real.log Ps ≤ 101 * a := by linarith only [hlogPs_hi, ha800]
    have h2 : 100 * Real.log Ps + 310 + 40 * |innerC0| ≤ (100 + 310 + 40 * |innerC0| + 1) * a := by
      have : 0 ≤ |innerC0| := abs_nonneg _; nlinarith only [hlogPs_hi, ha800, this]
    have h3 : Cq * a ^ 6 * (1 + 100 * Real.log Ps) * (100 * Real.log Ps + 310 + 40 * |innerC0|) ≤
        Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) * a ^ 8 := by
      have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ Cq * a ^ 6)
      linarith only [this]
    have ha89 : a ^ 8 ≤ a ^ 9 := pow_le_pow_right₀ (by linarith only [ha800]) (by norm_num)
    have hcoef : Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) ≤ C_a_poly * a := by
      have h0 : 0 ≤ Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) := by positivity
      have hC_ge : Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) ≤ C_a_poly := by
        simp only [C_a_poly]; linarith only [hKh_ex_pos, abs_nonneg innerC0]
      nlinarith only [hC_ge, ha800, h0]
    calc Cq * a ^ 6 * (1 + 100 * Real.log Ps) * (100 * Real.log Ps + 310 + 40 * |innerC0|)
        ≤ Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) * a ^ 8 := h3
      _ ≤ (C_a_poly * a) * a ^ 8 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = C_a_poly * a ^ 9 := by ring
      _ ≤ Ps := hC_a_Ps
  obtain ⟨hE_all, hF_all, hf_03⟩ := directHyp_EF_bounds ha800 hν1 hν2 hP0 hPs0 hPsP hCq0.le hDir hP_EF_small hPs97
  obtain ⟨hP_log, hP_exp, hP_a, hP_Bhot⟩ := hA_hot a
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha_req) Ps hDir.hPa.1 hDir.hPa.2
  -- Cold cut `x_c := min (stripX Ps (-200 log Ps)) (stripX Ps_cb (-200 log Ps_cb))`? Even simpler:
  -- since `|Ps / P - 1| ≤ 1/20` and `|Ps_cb / P - 1| ≤ 1/20`, set `x_c := stripX Ps (-300 log Ps)`!
  -- Wait: `x_c ≤ stripX Ps (-200 log Ps)` AND `x_c ≤ stripX Ps_cb (-200 log Ps_cb)`!
  set x_c : ℝ := stripX Ps (-(300 * Real.log Ps))
  set x_h : ℝ := xof Ps innerC0 (K_h_ex * Real.log Ps)
  have hPscb_lo : 19 / 20 * P ≤ Ps_cb := by
    have h1 := (abs_le.mp hPscb_close).1; rw [le_sub_iff_add_le, le_div_iff₀ hP0] at h1; linarith only [h1]
  have hPscb_hi : Ps_cb ≤ 21 / 20 * P := by
    have h1 := (abs_le.mp hPscb_close).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
  have hxc_le_Ps : x_c ≤ stripX Ps (-(200 * Real.log Ps)) := by
    unfold x_c stripX
    have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    linarith only [div_le_div_of_nonneg_right (by linarith only [hlog0] : -(300 * Real.log Ps) - innerC0 ≤ -(200 * Real.log Ps) - innerC0) hPs0.le]
  have hxc_le_100 : x_c ≤ stripX Ps (-(100 * Real.log Ps)) := by
    unfold x_c stripX
    have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    linarith only [div_le_div_of_nonneg_right (by linarith only [hlog0] : -(300 * Real.log Ps) - innerC0 ≤ -(100 * Real.log Ps) - innerC0) hPs0.le]
  have hxc_le_Pscb : x_c ≤ stripX Ps_cb (-(200 * Real.log Ps_cb)) := by
    unfold x_c stripX
    have h1 : (200 * Real.log Ps_cb + innerC0) / Ps_cb ≤ (300 * Real.log Ps + innerC0) / Ps := by
      have hlog_cb : Real.log Ps_cb ≤ Real.log Ps + 1 := by
        have hle : Ps_cb ≤ 2 * Ps := by linarith only [hPscb_hi, hPs_lo, hP0]
        have h2 := Real.log_le_log hPscb0 hle
        rw [Real.log_mul two_ne_zero hPs0.ne'] at h2
        linarith only [h2, Real.log_le_sub_one_of_pos two_pos]
      rw [div_le_div_iff₀ hPscb0 hPs0]
      have hrat : Ps ≤ 21 / 19 * Ps_cb := by linarith only [hPs_hi, hPscb_lo, hP0]
      have hlogPs_10 : 40 ≤ Real.log Ps := by linarith only [hlogP_lo, hlogP_Ps, hKh_ex_ge200, abs_nonneg innerC0]
      have hnum : (200 * (Real.log Ps + 1) + innerC0) * (21 / 19) ≤ 300 * Real.log Ps + innerC0 := by
        have hc := innerC0_bounds; linarith only [hlogPs_10, hc.1, hc.2]
      have h200 : 0 ≤ 200 * Real.log Ps_cb + innerC0 := by
        have hc := innerC0_bounds
        have hlp : 1 ≤ Real.log Ps_cb := by
          have he : Real.exp 1 ≤ Ps_cb := by
            have := Real.exp_one_lt_d9.le
            linarith only [this, hPscb_lo, hPs_hi, hPsl]
          have := Real.log_le_log (Real.exp_pos 1) he; rwa [Real.log_exp] at this
        linarith only [hc.1, hlp]
      calc (200 * Real.log Ps_cb + innerC0) * Ps
          ≤ (200 * (Real.log Ps + 1) + innerC0) * (21 / 19 * Ps_cb) :=
            mul_le_mul (by linarith only [hlog_cb]) hrat hPs0.le (by linarith only [h200, hlog_cb])
        _ = ((200 * (Real.log Ps + 1) + innerC0) * (21 / 19)) * Ps_cb := by ring
        _ ≤ (300 * Real.log Ps + innerC0) * Ps_cb := mul_le_mul_of_nonneg_right hnum hPscb0.le
    have e1 : (-(300 * Real.log Ps) - innerC0) / Ps = -((300 * Real.log Ps + innerC0) / Ps) := by ring
    have e2 : (-(200 * Real.log Ps_cb) - innerC0) / Ps_cb = -((200 * Real.log Ps_cb + innerC0) / Ps_cb) := by ring
    linarith only [h1, e1, e2]
  have hxc_le_Pscb100 : x_c ≤ stripX Ps_cb (-(100 * Real.log Ps_cb)) := by
    refine hxc_le_Pscb.trans ?_
    unfold stripX
    have hlog0 : 0 ≤ Real.log Ps_cb := Real.log_nonneg (by linarith only [hPscb_lo, hPs_hi, hPsl])
    linarith only [div_le_div_of_nonneg_right (by linarith only [hlog0] : -(200 * Real.log Ps_cb) - innerC0 ≤ -(100 * Real.log Ps_cb) - innerC0) hPscb0.le]
  have hxc_lo : 1 / 2 ≤ x_c := by
    unfold x_c stripX
    have hc := innerC0_bounds
    have h1 : 300 * Real.log Ps + innerC0 ≤ Ps / 2 := by
      have hCq_nn : 0 ≤ Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) := by positivity
      have hC400 : 4 * 400 * a ^ 9 ≤ Ps :=
        (mul_le_mul_of_nonneg_right (by simp only [C_a_poly]; linarith only [hKh_ex_pos, abs_nonneg innerC0, hCq_nn]) (by positivity)).trans hC_a_Ps
      have ha19 : a ≤ a ^ 9 := le_self_pow₀ (by linarith only [ha800]) (by norm_num)
      nlinarith only [hC400, ha19, hlogPs_hi, hc.2, ha800]
    have h2 : (-(300 * Real.log Ps) - innerC0) / Ps ≥ -(1 / 2) := by
      rw [ge_iff_le, le_div_iff₀ hPs0]; linarith only [h1]
    linarith only [h2]
  have hxc_pos : 0 < x_c := by linarith only [hxc_lo]
  have hxc1 : x_c ≤ 1 := by
    unfold x_c stripX; have hc := innerC0_bounds
    have hlog10 : 10 ≤ Real.log Ps := by linarith only [hlogPs_lo, ha800]
    linarith only [div_nonpos_of_nonpos_of_nonneg (by linarith only [hc.1, hlog10] : -(300 * Real.log Ps) - innerC0 ≤ 0) hPs0.le]
  have haxc : a * (1 - x_c ^ 2) ≤ 2 := by
    have h1m : 1 - x_c = (300 * Real.log Ps + innerC0) / Ps := by unfold x_c stripX; ring
    have hsq : 1 - x_c ^ 2 = (1 - x_c) * (1 + x_c) := by ring
    have hc := innerC0_bounds
    have hnum : a * (300 * Real.log Ps + innerC0) ≤ Ps := by
      have hCq_nn : 0 ≤ Cq * (101 * (100 + 310 + 40 * |innerC0| + 1)) := by positivity
      have hC400 : 4 * 400 * a ^ 9 ≤ Ps :=
        (mul_le_mul_of_nonneg_right (by simp only [C_a_poly]; linarith only [hKh_ex_pos, abs_nonneg innerC0, hCq_nn]) (by positivity)).trans hC_a_Ps
      have ha29 : a ^ 2 ≤ a ^ 9 := pow_le_pow_right₀ (by linarith only [ha800]) (by norm_num)
      nlinarith only [hC400, ha29, hlogPs_hi, hc.2, ha800]
    rw [hsq, h1m]
    have hdiv : a * ((300 * Real.log Ps + innerC0) / Ps) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hPs0]; exact hnum
    have h0 : 0 ≤ a * ((300 * Real.log Ps + innerC0) / Ps) := by
      rw [← h1m]; exact mul_nonneg ha0.le (by linarith only [hxc1])
    nlinarith only [hdiv, hxc1, h0]
  -- Ordering `aR + 20*(C.H+1)*log P/P ≤ x_h ≤ cutPoint C.Kin P`
  have hxh_ge_DFa : aR β y + 20 * (C.H + 1) * Real.log P / P ≤ x_h := by
    have hR : aR β y = 1 + (6 * Real.log β - innerC0) / P := by
      have h := F.hηR; unfold cutZ at h
      change innerC0 + P * (aR β y - 1) = 6 * Real.log β at h
      field_simp [hP0.ne']; linarith only [h]
    rw [hR]; unfold x_h xof
    have h1 : (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) / P ≤
        (K_h_ex * Real.log Ps - innerC0) / Ps := by
      rw [div_le_div_iff₀ hP0 hPs0]
      have h2 : (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) * Ps ≤
          ((20 * (C.H + 1) + 6) * Real.log P - innerC0) * (21 / 20 * P) := by
        have hl : 6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P ≤ (20 * (C.H + 1) + 6) * Real.log P - innerC0 := by
          linarith only [hlogβP]
        have hnn : 0 ≤ (20 * (C.H + 1) + 6) * Real.log P - innerC0 := by
          have hc := innerC0_bounds; nlinarith only [hlogP_lo, hH6, hc.2, hKh_ex_pos, abs_nonneg innerC0]
        exact mul_le_mul hl hPs_hi hPs0.le hnn
      have h3 : ((20 * (C.H + 1) + 6) * Real.log P - innerC0) * (21 / 20) ≤
          K_h_ex * Real.log Ps - innerC0 := by
        have hc := innerC0_bounds
        have hK : K_h_ex = 200 * C.H + 2020 := by simp only [K_h_ex]; ring
        rw [hK]
        nlinarith only [hlogP_Ps, hlogP_lo, hH6, hc.1, hc.2, hKh_ex_pos, abs_nonneg innerC0]
      calc (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) * Ps
          ≤ ((20 * (C.H + 1) + 6) * Real.log P - innerC0) * (21 / 20 * P) := h2
        _ = (((20 * (C.H + 1) + 6) * Real.log P - innerC0) * (21 / 20)) * P := by ring
        _ ≤ (K_h_ex * Real.log Ps - innerC0) * P := mul_le_mul_of_nonneg_right h3 hP0.le
    have e : (6 * Real.log β - innerC0) / P + 20 * (C.H + 1) * Real.log P / P =
        (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) / P := by ring
    linarith only [h1, e]
  have hxh_ge_hf : aR β y + 20 * (1 + 3) * Real.log P / P ≤ x_h := by
    have hlog0 := Real.log_nonneg hP1
    have h1 : 20 * (1 + 3) * Real.log P ≤ 20 * (C.H + 1) * Real.log P := by nlinarith only [hH6, hlog0]
    linarith only [hxh_ge_DFa, div_le_div_of_nonneg_right h1 hP0.le]
  have hxh_le_Kin : x_h ≤ cutPoint C.Kin P := by
    unfold x_h xof cutPoint
    have h1 : (K_h_ex * Real.log Ps - innerC0) / Ps ≤ (C.Kin * Real.log P - innerC0) / P := by
      rw [div_le_div_iff₀ hPs0 hP0]
      have hnum : K_h_ex * Real.log Ps - innerC0 ≤ (19 / 20) * (C.Kin * Real.log P - innerC0) := by
        have hK11 : 11 / 10 * K_h_ex ≤ C.Kin := by simp only [K_h_ex]; linarith only [hKin]
        have hc := innerC0_bounds
        have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
        have hKin_log : 11 / 10 * K_h_ex * Real.log P ≤ C.Kin * Real.log P :=
          mul_le_mul_of_nonneg_right hK11 hlog0
        nlinarith only [hKin_log, hlogPs_P, hlogP_lo, hKh_ex_ge200, hc.1, hc.2, abs_nonneg innerC0]
      have hnn : 0 ≤ C.Kin * Real.log P - innerC0 := by
        have hc := innerC0_bounds; nlinarith only [hKin, hH6, hlogP_lo, hc.2, hKh_ex_pos, abs_nonneg innerC0]
      calc (K_h_ex * Real.log Ps - innerC0) * P
          ≤ (19 / 20 * (C.Kin * Real.log P - innerC0)) * P := mul_le_mul_of_nonneg_right hnum hP0.le
        _ = (C.Kin * Real.log P - innerC0) * (19 / 20 * P) := by ring
        _ ≤ (C.Kin * Real.log P - innerC0) * Ps := mul_le_mul_of_nonneg_left hPs_lo hnn
    linarith only [h1]
  have hcut_nonneg : 0 ≤ 1 + (C.Kin * Real.log P - innerC0) / P := by
    have h1 : 1 ≤ x_h := by
      unfold x_h xof; have hc := innerC0_bounds
      have hlogPs_ge : 10 ≤ Real.log Ps := by linarith only [hlogPs_lo, ha800]
      have : 0 ≤ K_h_ex * Real.log Ps - innerC0 := by nlinarith only [hKh_ex_ge200, hlogPs_ge, hc.2]
      linarith only [div_nonneg this hPs0.le]
    have h2 : cutPoint C.Kin P = 1 + (C.Kin * Real.log P - innerC0) / P := rfl
    linarith only [h1, hxh_le_Kin, h2]
  -- Now prove the assertions for each central mode `i ∈ centralModes`
  intro i hi
  obtain ⟨hi_star, hi_norm, hi_f1, hi_f2, hi_strip, _⟩ := hS_phi i hi
  obtain ⟨_, _, _, hi_cold_u, hi_cold_v, _, _⟩ := hcb_all i hi
  obtain ⟨hc_bd, hy0_bd⟩ := hpin_bd β hβm b_pin i hi
  have hlam_le1 : |S.eig i| ≤ 1 := by
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl; exact hSwk_le1; exact hSamp_le1
  have hlam_P : |S.eig i| ≤ (4 / (1 - ν) + 24 * pocketN0) * (a + 1) ^ 4 / P := by
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h1 := (abs_le.mp hSwk_asymp).1
      have h2 : -S.eig .weak * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by linarith only [h1]
      rw [abs_of_neg hSwk_neg]
      have hpos : 0 < (1 - ν) * Ps / a ^ 4 := by positivity
      have h3 : -S.eig .weak ≤ 3 / 2 * a ^ 4 / ((1 - ν) * Ps) := by
        rw [le_div_iff₀ (by positivity : 0 < (1 - ν) * Ps)]
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a ^ 4)
        have e : -S.eig .weak * ((1 - ν) * Ps / a ^ 4) * a ^ 4 = -S.eig .weak * ((1 - ν) * Ps) := by
          field_simp [ha0.ne']
        linarith only [this, e]
      have h4 : 3 / 2 * a ^ 4 / ((1 - ν) * Ps) ≤ 4 / (1 - ν) * (a + 1) ^ 4 / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have ha4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 4
        have hP_Ps : 3 / 2 * P ≤ 4 * Ps := by linarith only [hPs_lo, hP0]
        have he : 4 / (1 - ν) * (a + 1) ^ 4 * ((1 - ν) * Ps) = 4 * Ps * (a + 1) ^ 4 := by
          field_simp [h1mν.ne']
        rw [he]
        calc 3 / 2 * a ^ 4 * P = (3 / 2 * P) * a ^ 4 := by ring
          _ ≤ (4 * Ps) * (a + 1) ^ 4 := mul_le_mul hP_Ps ha4 (by positivity) (by positivity)
      have h5 : 4 / (1 - ν) ≤ 4 / (1 - ν) + 24 * pocketN0 := by have := four_le_pocketN0; linarith only [this]
      exact h3.trans (h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity)) hP0.le))
    · have h1 : 12 * pocketN0 * a ^ 2 / Ps ≤ 24 * pocketN0 * (a + 1) ^ 4 / P := by
        rw [div_le_div_iff₀ hPs0 hP0]
        have ha24 : a ^ 2 ≤ (a + 1) ^ 4 :=
          (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
        have hP_Ps : 12 * P ≤ 24 * Ps := by linarith only [hPs_lo, hP0]
        have hp0 : 0 ≤ pocketN0 := by have := four_le_pocketN0; linarith only [this]
        calc 12 * pocketN0 * a ^ 2 * P = pocketN0 * ((12 * P) * a ^ 2) := by ring
          _ ≤ pocketN0 * ((24 * Ps) * (a + 1) ^ 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hP_Ps ha24 (by positivity) (by positivity)) hp0
          _ = 24 * pocketN0 * (a + 1) ^ 4 * Ps := by ring
      have h2 : 24 * pocketN0 ≤ 4 / (1 - ν) + 24 * pocketN0 := by
        have : 0 ≤ 4 / (1 - ν) := by positivity
        linarith only [this]
      exact hSamp_P.trans (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hP0.le))
  -- Apply `CentralSp.centralspacev4_hot_column_at` at EXPLICIT `K_h := K_h_ex`, `Hexp := C.H`, `q := 0`
  have hP_small_col : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17) +
      200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * Ps ^ (-(C.H + 2)) < a := by
    have hP_H2 : Ps ^ (-(C.H + 2)) ≤ Ps ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH6])
    have ha17 : (a + 1) ^ 17 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have ha0_22 : (1 : ℝ) ≤ (a + 1) ^ 22 := one_le_pow₀ ha1
    have hcoeff : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17) +
        200 * (2 * N_mode * (a + 1) ^ 22 + 1)) ≤ B_hot * (a + 1) ^ 22 := by
      have h1 : 2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17) ≤
          2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)) * (a + 1) ^ 22 := by
        have := mul_le_mul_of_nonneg_left ha17 (by positivity : 0 ≤ 2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)))
        linarith only [this]
      have h2 : 200 * (2 * N_mode * (a + 1) ^ 22 + 1) ≤ 200 * (2 * N_mode + 1) * (a + 1) ^ 22 := by
        nlinarith only [ha0_22, hNmode0]
      simp only [B_hot]; linarith only [h1, h2]
    exact lt_of_le_of_lt (mul_le_mul hcoeff hP_H2 (Real.rpow_nonneg hPs0.le _) (by positivity)) hP_Bhot
  have hw_xh : ‖ouRep D.ha (S.phi i : H2Space a).2 x_h‖ ≤ N_mode * (a + 1) ^ 22 := by
    have h1 := hi_strip (K_h_ex * Real.log Ps) (by
      rw [abs_of_nonneg (mul_nonneg hKh_ex_pos.le (Real.log_nonneg hPs1))]
      exact mul_le_mul_of_nonneg_right hKh_big_ge (Real.log_nonneg hPs1))
    have hnn1 := norm_nonneg (ouRep D.ha (S.phi i : H2Space a).1 x_h)
    have hnn3 := norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).1 x_h / (Ps : ℂ))
    have hnn4 := norm_nonneg (ouRepD D.ha (S.phi i : H2Space a).2 x_h / (Ps : ℂ))
    linarith only [h1, hnn1, hnn3, hnn4]
  have hhot_col := CentralSp.centralspacev4_hot_column_at D.ha ha800 hν1 hν2 hDir D.hμ_eq hDEc hDFc
    hμ0 hμ1 hμa4 hlam_le1 hNcol0 hND0 hNmode0 hHpos.le (q := 0) le_rfl (by linarith only [ha800])
    (le_refl K_h_ex) hP_log hP_exp hP_a hP_small_col hf_inf (S.phi i) (S.hphi_eig i) hi_star
    hi_norm hi_f1 hi_f2 hw_xh
  obtain ⟨hxh_lo, hxh_hi, hhot_phi, _⟩ := hhot_col
  -- Real ODEs & exact formula for `Dcu = dilOp (S.chiU i)` and `Dcv = dilOp (S.chiV i)` on `x > 0`
  set u : ℝ → ℝ := fun x => (ouRep D.ha (S.phi i : H2Space a).1 x).re
  set u' : ℝ → ℝ := fun x => (ouRepD D.ha (S.phi i : H2Space a).1 x).re
  set v : ℝ → ℝ := fun x => (ouRep D.ha (S.phi i : H2Space a).2 x).re
  set v' : ℝ → ℝ := fun x => (ouRepD D.ha (S.phi i : H2Space a).2 x).re
  obtain ⟨hode_u, hode_v⟩ := CentralSp.real_coupled_ode D.prof D.ha hν1 hν2.le hDEc hDFc
    (S.phi i) hi_star (S.hphi_eig i)
  rw [D.hμ_eq] at hode_u
  set w1 : ouDomain D.ha := ⟨(S.phi i : H2Space a).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
  set w2 : ouDomain D.ha := ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  obtain ⟨h1_0, h1_d⟩ := CentralSp.ouRep_re_of_star D.ha w1 (congrArg Prod.fst hi_star)
  obtain ⟨h2_0, h2_d⟩ := CentralSp.ouRep_re_of_star D.ha w2 (congrArg Prod.snd hi_star)
  set FaU : ℝ → ℝ := fun x => -(x * asmF' canonK canonK' β ν y x)
  set FaV : ℝ → ℝ := fun x => -(x * asmW' canonK canonK' β ν y x) - 2
  set FaU' : ℝ → ℝ := fun x => deriv FaU x
  set FaV' : ℝ → ℝ := fun x => deriv FaV x
  have hFa_ode : ∀ x > 0,
      (HasDerivAt FaU (FaU' x) x ∧
        HasDerivAt FaU' ((a * x * FaU' x + (D.prof.E x + 2 * a - μ) * FaU x +
          D.prof.F x * FaV x + 2 * μ * asmF canonK canonK' β ν y x) / ν) x) ∧
      (HasDerivAt FaV (FaV' x) x ∧
        HasDerivAt FaV' (a * x * FaV' x + (2 * a - ν⁻¹ * D.prof.F x) * FaV x -
          ν⁻¹ * D.prof.E x * FaU x) x) := by
    intro x hx
    obtain ⟨hdU, hdU', hdV, hdV', hLU, hLV⟩ := refFa_linOpPt_eq hν0 hSteady x
    have hy_def : y = mZero canonK canonK' β ν := rfl
    have hEF_E : D.prof.E x = Real.exp (asmW canonK canonK' β ν y x) := by
      rw [D.hE_eq]; unfold profE; rw [max_eq_left hx.le, hy_def]
    have hEF_F : D.prof.F x = Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x := by
      rw [D.hF_eq]; dsimp only; rw [← D.hE_eq, hEF_E, max_eq_left hx.le, hy_def]
    have hU_ev : FaU =ᶠ[𝓝 x] refFaU ν β := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold FaU refFaU profF'; simp only [(mem_Ioi.mp ht).le, ↓reduceIte, hy_def]
    have hV_ev : FaV =ᶠ[𝓝 x] refFaV ν β := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold FaV refFaV profW'; simp only [(mem_Ioi.mp ht).le, ↓reduceIte, hy_def]
    have hU'_ev : FaU' =ᶠ[𝓝 x] deriv (refFaU ν β) := hU_ev.deriv
    have hV'_ev : FaV' =ᶠ[𝓝 x] deriv (refFaV ν β) := hV_ev.deriv
    have hU_d : HasDerivAt FaU (FaU' x) x := (hdU.congr_of_eventuallyEq hU_ev).congr_deriv hU'_ev.self_of_nhds.symm
    have hV_d : HasDerivAt FaV (FaV' x) x := (hdV.congr_of_eventuallyEq hV_ev).congr_deriv hV'_ev.self_of_nhds.symm
    have hU'_d : HasDerivAt FaU'
        ((a * x * FaU' x + (D.prof.E x + 2 * a - μ) * FaU x +
          D.prof.F x * FaV x + 2 * μ * asmF canonK canonK' β ν y x) / ν) x := by
      refine (hdU'.congr_of_eventuallyEq hU'_ev).congr_deriv ?_
      rw [hEF_E, hEF_F, hU_ev.self_of_nhds, hV_ev.self_of_nhds, hU'_ev.self_of_nhds]
      have h1 : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν y x) := by
        rw [profEvalE_eq_profE hx.le]; unfold profE; rw [max_eq_left hx.le, hy_def]
      have h2 : profF ν β x = asmF canonK canonK' β ν y x := by unfold profF; rw [abs_of_nonneg hx.le, hy_def]
      unfold linOpPtU refF0U at hLU
      rw [h1, h2] at hLU
      have hsolve : deriv (deriv (refFaU ν β)) x =
          (a * x * deriv (refFaU ν β) x + (Real.exp (asmW canonK canonK' β ν y x) + 2 * a - μ) * refFaU ν β x +
            Real.exp (asmW canonK canonK' β ν y x) * asmF canonK canonK' β ν y x * refFaV ν β x +
            2 * μ * asmF canonK canonK' β ν y x) / ν := by
        rw [eq_div_iff hν0.ne']; linarith only [hLU]
      exact hsolve
    have hV'_d : HasDerivAt FaV'
        (a * x * FaV' x + (2 * a - ν⁻¹ * D.prof.F x) * FaV x - ν⁻¹ * D.prof.E x * FaU x) x := by
      refine (hdV'.congr_of_eventuallyEq hV'_ev).congr_deriv ?_
      rw [hEF_E, hEF_F, hU_ev.self_of_nhds, hV_ev.self_of_nhds, hV'_ev.self_of_nhds]
      have h1 : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν y x) := by
        rw [profEvalE_eq_profE hx.le]; unfold profE; rw [max_eq_left hx.le, hy_def]
      have h2 : profF ν β x = asmF canonK canonK' β ν y x := by unfold profF; rw [abs_of_nonneg hx.le, hy_def]
      unfold linOpPtV at hLV
      rw [h1, h2] at hLV
      linarith only [hLV]
    exact ⟨⟨hU_d, hU'_d⟩, ⟨hV_d, hV'_d⟩⟩
  set c := S.pinCoeff i
  set Dcu := dilOp (S.chiU i)
  set Dcv := dilOp (S.chiV i)
  have hDc_eq : ∀ x > 0,
      Dcu x = -(x * (u' x - c * FaU' x)) ∧
      Dcv x = -(x * (v' x - c * FaV' x)) ∧
      Dcu x = -(x * u' x) - c * dilOp (refFaU ν β) x ∧
      Dcv x = -(x * v' x) - c * dilOp (refFaV ν β) x := by
    intro x hx
    have hphiU_ev : S.phiU i =ᶠ[𝓝 x] u := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiU u; rw [abs_of_pos ht]
    have hphiV_ev : S.phiV i =ᶠ[𝓝 x] v := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiV v; rw [abs_of_pos ht]
    have hy_def : y = mZero canonK canonK' β ν := rfl
    have hFaU_ev : refFaU ν β =ᶠ[𝓝 x] FaU := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold refFaU FaU profF'; simp only [(mem_Ioi.mp ht).le, ↓reduceIte, hy_def]
    have hFaV_ev : refFaV ν β =ᶠ[𝓝 x] FaV := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold refFaV FaV profW'; simp only [(mem_Ioi.mp ht).le, ↓reduceIte, hy_def]
    have hd_phiU : HasDerivAt (S.phiU i) (u' x) x := (hode_u x hx).1.congr_of_eventuallyEq hphiU_ev
    have hd_phiV : HasDerivAt (S.phiV i) (v' x) x := (hode_v x hx).1.congr_of_eventuallyEq hphiV_ev
    have hd_FaU : HasDerivAt (refFaU ν β) (FaU' x) x := (hFa_ode x hx).1.1.congr_of_eventuallyEq hFaU_ev
    have hd_FaV : HasDerivAt (refFaV ν β) (FaV' x) x := (hFa_ode x hx).2.1.congr_of_eventuallyEq hFaV_ev
    have hd_chiU : HasDerivAt (S.chiU i) (u' x - c * FaU' x) x := hd_phiU.sub (hd_FaU.const_mul c)
    have hd_chiV : HasDerivAt (S.chiV i) (v' x - c * FaV' x) x := hd_phiV.sub (hd_FaV.const_mul c)
    have e1 : Dcu x = -(x * (u' x - c * FaU' x)) := by unfold Dcu dilOp; rw [hd_chiU.deriv]
    have e2 : Dcv x = -(x * (v' x - c * FaV' x)) := by unfold Dcv dilOp; rw [hd_chiV.deriv]
    have e3 : dilOp (refFaU ν β) x = -(x * FaU' x) := by unfold dilOp; rw [hd_FaU.deriv]
    have e4 : dilOp (refFaV ν β) x = -(x * FaV' x) := by unfold dilOp; rw [hd_FaV.deriv]
    exact ⟨e1, e2, by rw [e1, e3]; ring, by rw [e2, e4]; ring⟩
  have hDcu_cont : ContinuousOn Dcu (Ioi 0) := by
    have hu'_c : ContinuousOn u' (Ioi 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha w1).1).mono Ioi_subset_Ici_self
    have hFaU'_c : ContinuousOn FaU' (Ioi 0) := fun x hx => (hFa_ode x hx).1.2.continuousAt.continuousWithinAt
    exact (continuousOn_id.mul (hu'_c.sub (continuousOn_const.mul hFaU'_c))).neg.congr
      fun x hx => (hDc_eq x hx).1
  have hDcv_cont : ContinuousOn Dcv (Ioi 0) := by
    have hv'_c : ContinuousOn v' (Ioi 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha w2).1).mono Ioi_subset_Ici_self
    have hFaV'_c : ContinuousOn FaV' (Ioi 0) := fun x hx => (hFa_ode x hx).2.2.continuousAt.continuousWithinAt
    exact (continuousOn_id.mul (hv'_c.sub (continuousOn_const.mul hFaV'_c))).neg.congr
      fun x hx => (hDc_eq x hx).2.1
  have hDcu_m : AEStronglyMeasurable Dcu (volume.restrict (Ioi 0)) :=
    hDcu_cont.aestronglyMeasurable measurableSet_Ioi
  have hDcv_m : AEStronglyMeasurable Dcv (volume.restrict (Ioi 0)) :=
    hDcv_cont.aestronglyMeasurable measurableSet_Ioi
  have hNpin_le : Npin.eval a ≤ P_pin.eval a := by
    simp only [P_pin, PosPoly.eval_add]; linarith only [(PosPoly.oneAddPow 1 one_pos 1).eval_nonneg ha0.le]
  -- Region 1: Cold bounds on `[0, x_c]`
  set Mc : ℝ := P_Mc.eval a
  have hMc0 : 0 ≤ Mc := P_Mc.eval_nonneg ha0.le
  have hcold : ∀ x ∈ Icc 0 x_c, gwNu a ν x * |Dcu x| ≤ Mc * μ ∧ gw a x * |Dcv x| ≤ Mc / P := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp only [Dcu, Dcv, dilOp, zero_mul, neg_zero, abs_zero, mul_zero]
      exact ⟨mul_nonneg hMc0 hμ0.le, div_nonneg hMc0 hP0.le⟩
    obtain ⟨_, _, eqU, eqV⟩ := hDc_eq x hxpos
    have hy_def : y = mZero canonK canonK' β ν := rfl
    have hDir_cd := hDir
    rw [D.hE_eq, D.hF_eq] at hDir_cd
    simp only [← hy_def] at hDir_cd
    obtain ⟨hcdU, hcdV⟩ := hcd β b_cd Ps hPs0 hDir_cd x ⟨hx.1, hx.2.trans hxc_le_100⟩
    have hcu_phi := hi_cold_u x ⟨hx.1, hx.2.trans hxc_le_Pscb⟩
    have hcv_phi := hi_cold_v x ⟨hx.1, hx.2.trans hxc_le_Pscb100⟩
    rw [(h1_d x hxpos).2.2] at hcu_phi
    rw [(h2_d x hxpos).2.2] at hcv_phi
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    have hgwNu_eq : gwNu a ν x = gw (a / ν) x := rfl
    have hPsP2 : Ps / P ≤ 2 := by rw [div_le_iff₀ hP0]; linarith only [hPs_hi, hP0]
    have hP_Pscb : 1 / Ps_cb ≤ 2 / P := by rw [div_le_div_iff₀ hPscb0 hP0]; linarith only [hPscb_lo, hP0]
    have hNpin0 : 0 ≤ Npin.eval a := Npin.eval_nonneg ha0.le
    constructor
    · rw [eqU]
      have htri : |-(x * u' x) - c * dilOp (refFaU ν β) x| ≤ |u' x| + |c| * |dilOp (refFaU ν β) x| := by
        have t1 := abs_sub (-(x * u' x)) (c * dilOp (refFaU ν β) x)
        rw [abs_neg, abs_mul, abs_of_pos hxpos, abs_mul] at t1
        have hxu : x * |u' x| ≤ |u' x| := mul_le_of_le_one_left (abs_nonneg _) hx1
        linarith only [t1, hxu]
      have h1 : gwNu a ν x * |u' x| ≤ C_nat * (a + 1) ^ 35 * μ := by rw [hgwNu_eq]; exact hcu_phi
      have h2 : gwNu a ν x * (|c| * |dilOp (refFaU ν β) x|) ≤ 32 * a * Npin.eval a * μ := by
        have hm := mul_le_mul hc_bd hcdU (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (div_nonneg hNpin0 hP0.le)
        have he1 : |c| * (gwNu a ν x * |dilOp (refFaU ν β) x|) = gwNu a ν x * (|c| * |dilOp (refFaU ν β) x|) := by ring
        have he2 : Npin.eval a / P * (16 * a * μ * Ps) = 16 * a * Npin.eval a * μ * (Ps / P) := by ring
        rw [he1, he2] at hm
        exact hm.trans (by
          have := mul_le_mul_of_nonneg_left hPsP2 (by positivity : 0 ≤ 16 * a * Npin.eval a * μ)
          linarith only [this])
      have hsum : C_nat * (a + 1) ^ 35 + 32 * a * Npin.eval a ≤ Mc := by
        simp only [Mc, P_Mc, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
        rw [add_comm 1 a]
        have ha12 : a ≤ (a + 1) ^ 2 := by nlinarith only [ha800]
        have h1 : C_nat * (a + 1) ^ 35 ≤ (C_nat + 2 * C_vflux + 1) * (a + 1) ^ 35 :=
          mul_le_mul_of_nonneg_right (by linarith only [hCvflux0]) (by positivity)
        have h2 : 32 * a * Npin.eval a ≤ 42 * (a + 1) ^ 2 * P_pin.eval a := by
          have := mul_le_mul (by nlinarith only [ha12, ha0] : 32 * a ≤ 42 * (a + 1) ^ 2) hNpin_le hNpin0 (by positivity)
          linarith only [this]
        linarith only [h1, h2]
      calc gwNu a ν x * |-(x * u' x) - c * dilOp (refFaU ν β) x|
          ≤ gwNu a ν x * |u' x| + gwNu a ν x * (|c| * |dilOp (refFaU ν β) x|) := by
            have hgw_nn : 0 ≤ gwNu a ν x := (Real.exp_pos _).le
            have := mul_le_mul_of_nonneg_left htri hgw_nn; linarith only [this]
        _ ≤ (C_nat * (a + 1) ^ 35 + 32 * a * Npin.eval a) * μ := by linarith only [h1, h2]
        _ ≤ Mc * μ := mul_le_mul_of_nonneg_right hsum hμ0.le
    · rw [eqV]
      have htri : |-(x * v' x) - c * dilOp (refFaV ν β) x| ≤ |v' x| + |c| * |dilOp (refFaV ν β) x| := by
        have t1 := abs_sub (-(x * v' x)) (c * dilOp (refFaV ν β) x)
        rw [abs_neg, abs_mul, abs_of_pos hxpos, abs_mul] at t1
        have hxv : x * |v' x| ≤ |v' x| := mul_le_of_le_one_left (abs_nonneg _) hx1
        linarith only [t1, hxv]
      have h1 : gw a x * |v' x| ≤ 2 * C_vflux * (a + 1) ^ 21 / P := by
        calc gw a x * |v' x| ≤ C_vflux * (a + 1) ^ 21 * (1 / Ps_cb) := by
              rw [mul_one_div]; exact hcv_phi
          _ ≤ C_vflux * (a + 1) ^ 21 * (2 / P) := mul_le_mul_of_nonneg_left hP_Pscb (by positivity)
          _ = 2 * C_vflux * (a + 1) ^ 21 / P := by ring
      have h2 : gw a x * (|c| * |dilOp (refFaV ν β) x|) ≤ 10 * a ^ 2 * Npin.eval a / P := by
        have hm := mul_le_mul hc_bd hcdV (mul_nonneg (gw_pos a x).le (abs_nonneg _)) (div_nonneg hNpin0 hP0.le)
        have he1 : |c| * (gw a x * |dilOp (refFaV ν β) x|) = gw a x * (|c| * |dilOp (refFaV ν β) x|) := by ring
        have he2 : Npin.eval a / P * (10 * a ^ 2) = 10 * a ^ 2 * Npin.eval a / P := by ring
        rwa [he1, he2] at hm
      have hsum : 2 * C_vflux * (a + 1) ^ 21 + 10 * a ^ 2 * Npin.eval a ≤ Mc := by
        simp only [Mc, P_Mc, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
        rw [add_comm 1 a]
        have hp21 : (a + 1) ^ 21 ≤ (a + 1) ^ 35 := pow_le_pow_right₀ ha1 (by norm_num)
        have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 2
        have h1 : 2 * C_vflux * (a + 1) ^ 21 ≤ (C_nat + 2 * C_vflux + 1) * (a + 1) ^ 35 :=
          mul_le_mul (by linarith only [hCnat0]) hp21 (by positivity) (by positivity)
        have h2 : 10 * a ^ 2 * Npin.eval a ≤ 42 * (a + 1) ^ 2 * P_pin.eval a := by
          have := mul_le_mul (by nlinarith only [ha2] : 10 * a ^ 2 ≤ 42 * (a + 1) ^ 2) hNpin_le (Npin.eval_nonneg ha0.le) (by positivity)
          linarith only [this]
        linarith only [h1, h2]
      calc gw a x * |-(x * v' x) - c * dilOp (refFaV ν β) x|
          ≤ gw a x * |v' x| + gw a x * (|c| * |dilOp (refFaV ν β) x|) := by
            have := mul_le_mul_of_nonneg_left htri (gw_pos a x).le; linarith only [this]
        _ ≤ (2 * C_vflux * (a + 1) ^ 21 + 10 * a ^ 2 * Npin.eval a) / P := by
            rw [add_div]; linarith only [h1, h2]
        _ ≤ Mc / P := div_le_div_of_nonneg_right hsum hP0.le
  -- Region 2: Strip bounds on `[x_c, x_h]` via `pinned_strip_deriv_bound`
  set Ms : ℝ := P_Ms.eval a
  have hMs0 : 0 ≤ Ms := P_Ms.eval_nonneg ha0.le
  have hchi_strip_bd : ∀ x ∈ stripSet P M_wide, |S.chiU i x| ≤ Npin.eval a / P ∧ |S.chiV i x| ≤ Npin.eval a / P := by
    have hcontU : ContinuousOn (S.chiU i) (stripSet P M_wide) := by
      have h1 : ContinuousOn (S.phiU i) (Ici 0) :=
        (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w1)).1).congr
          fun x hx => by unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; rfl
      have h2 : ContinuousOn (refFaU ν β) (Ici 0) := by
        have hy_def : y = mZero canonK canonK' β ν := rfl
        have hF'c : ContinuousOn (asmF' canonK canonK' β ν y) (Ici 0) :=
          fun x hx => (F.ode x hx).2.1.differentiableAt.continuousAt.continuousWithinAt
        exact (continuousOn_id.mul hF'c).neg.congr fun x hx => by
          unfold refFaU profF'; simp only [Set.mem_Ici.mp hx, ↓reduceIte, hy_def]; rfl
      exact (h1.sub (continuousOn_const.mul h2)).mono fun x hx => hx.1
    have hcontV : ContinuousOn (S.chiV i) (stripSet P M_wide) := by
      have h1 : ContinuousOn (S.phiV i) (Ici 0) :=
        (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1).congr
          fun x hx => by unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; rfl
      have h2 : ContinuousOn (refFaV ν β) (Ici 0) := by
        have hy_def : y = mZero canonK canonK' β ν := rfl
        have hW'c : ContinuousOn (asmW' canonK canonK' β ν y) (Ici 0) :=
          fun x hx => (F.ode x hx).2.2.2.differentiableAt.continuousAt.continuousWithinAt
        exact ((continuousOn_id.mul hW'c).neg.sub continuousOn_const).congr fun x hx => by
          unfold refFaV profW'; simp only [Set.mem_Ici.mp hx, ↓reduceIte, hy_def]; rfl
      exact (h1.sub (continuousOn_const.mul h2)).mono fun x hx => hx.1
    have hbdd : BddAbove ((fun x => max |S.chiU i x| |S.chiV i x|) '' stripSet P M_wide) :=
      ((isCompact_stripSet hP0).image_of_continuousOn
        (continuous_sup.comp_continuousOn (hcontU.abs.prodMk hcontV.abs))).bddAbove
    intro x hx
    have hsup_le : stripSupFn P M_wide (S.chiU i) (S.chiV i) ≤ Npin.eval a / P := by
      unfold y0FnNorm at hy0_bd
      have hnn : 0 ≤ a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(profEvalE ν β x) * S.chiU i x) :=
        mul_nonneg (Real.rpow_nonneg ha0.le _) (xNorm_nonneg _ _)
      linarith only [hy0_bd, hnn]
    have hle := (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsup_le
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  have hstrip : ∀ x₀ ∈ Icc x_c x_h, |Dcu x₀| + |Dcv x₀| ≤ Ms := by
    intro x₀ hx₀
    have hx0_pos : 0 < x₀ := lt_of_lt_of_le hxc_pos hx₀.1
    have hx0_lo : 1 / 4 ≤ x₀ := by linarith only [hxc_lo, hx₀.1]
    have hx0_hi : x₀ ≤ 2 := by linarith only [hxh_hi, hx₀.2]
    have hball_sub : ∀ x ∈ Icc (x₀ - 2 / Ps) (x₀ + 2 / Ps), x ∈ stripSet P M_wide ∧ x ∈ Icc (0 : ℝ) 3 := by
      intro x hx
      have h2Ps : 2 / Ps ≤ 1 / 16 := by rw [div_le_iff₀ hPs0]; linarith only [hPsl]
      have hx0 : 0 ≤ x := by linarith only [hx0_lo, hx.1, h2Ps]
      have hx3 : x ≤ 3 := by linarith only [hx0_hi, hx.2, h2Ps]
      refine ⟨⟨hx0, ?_⟩, ⟨hx0, hx3⟩⟩
      -- `|Ps * (x - 1) + innerC0| ≤ K_h_ex * log Ps + 2` (since `300 ≤ K_h_ex`)
      have hKh300 : 300 ≤ K_h_ex := by simp only [K_h_ex]; linarith only [hH6]
      have hηs_lo : -(K_h_ex * Real.log Ps) - 2 ≤ innerC0 + Ps * (x - 1) := by
        have h1 : -(300 * Real.log Ps) ≤ innerC0 + Ps * (x₀ - 1) := by
          have h := hx₀.1; unfold x_c stripX at h
          have : -(300 * Real.log Ps) - innerC0 ≤ (x₀ - 1) * Ps := (div_le_iff₀ hPs0).mp (by linarith only [h])
          linarith only [this]
        have h2 : -2 ≤ Ps * (x - x₀) := by
          have : -2 ≤ (x - x₀) * Ps := (div_le_iff₀ hPs0).mp (by rw [neg_div]; linarith only [hx.1])
          linarith only [this]
        have h3 : -(K_h_ex * Real.log Ps) ≤ -(300 * Real.log Ps) := by
          have := mul_le_mul_of_nonneg_right hKh300 (Real.log_nonneg hPs1); linarith only [this]
        linarith only [h1, h2, h3]
      have hηs_hi : innerC0 + Ps * (x - 1) ≤ K_h_ex * Real.log Ps + 2 := by
        have h1 : innerC0 + Ps * (x₀ - 1) ≤ K_h_ex * Real.log Ps := by
          have h := hx₀.2; unfold x_h xof at h
          have : (x₀ - 1) * Ps ≤ K_h_ex * Real.log Ps - innerC0 := (le_div_iff₀ hPs0).mp (by linarith only [h])
          linarith only [this]
        have h2 : Ps * (x - x₀) ≤ 2 := by
          have := (le_div_iff₀ hPs0).mp (by linarith only [hx.2] : x - x₀ ≤ 2 / Ps); linarith only [this]
        linarith only [h1, h2]
      have hηs_abs : |innerC0 + Ps * (x - 1)| ≤ K_h_ex * Real.log Ps + 2 :=
        abs_le.mpr ⟨by linarith only [hηs_lo], hηs_hi⟩
      have hrel : etaCoord P x = (P / Ps) * (innerC0 + Ps * (x - 1)) + (1 - P / Ps) * innerC0 := by
        unfold etaCoord; field_simp [hPs0.ne']; ring
      rw [hrel]
      have hPPs_le : P / Ps ≤ 20 / 19 := by rw [div_le_iff₀ hPs0]; linarith only [hPs_lo]
      have hPPs_ge : 20 / 21 ≤ P / Ps := by rw [le_div_iff₀ hPs0]; linarith only [hPs_hi]
      have h1m : |1 - P / Ps| ≤ 1 := abs_le.mpr ⟨by linarith only [hPPs_le], by linarith only [hPPs_ge]⟩
      have htri := abs_add_le ((P / Ps) * (innerC0 + Ps * (x - 1))) ((1 - P / Ps) * innerC0)
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hP0 hPs0)] at htri
      have h1 : P / Ps * |innerC0 + Ps * (x - 1)| ≤ 20 / 19 * (K_h_ex * Real.log Ps + 2) :=
        mul_le_mul hPPs_le hηs_abs (abs_nonneg _) (by norm_num)
      have h2 : |1 - P / Ps| * |innerC0| ≤ |innerC0| := mul_le_of_le_one_left (abs_nonneg _) h1m
      have h3 : 20 / 19 * (K_h_ex * (Real.log P + 1) + 2) + |innerC0| ≤ M_wide * Real.log P := by
        simp only [M_wide]
        nlinarith only [hlogP_lo, hKh_ex_ge200, abs_nonneg innerC0]
      nlinarith only [htri, h1, h2, h3, hlogPs_P, hKh_ex_pos]
    have hps_bd := pinned_strip_deriv_bound (_w := asmW canonK canonK' β ν y) (Pr := D.prof)
      (f := asmF canonK canonK' β ν y) (M_chi := Npin.eval a) (M_Fa := 240)
      ha0 ha800 hν1 hν2 hP0 hPs0 hPsP hμ0.le hμ1 hlam_le1
      (by linarith only [hP_a, ha800]) (Npin.eval_nonneg ha0.le) (by norm_num) hc_bd
      u u' v v' FaU FaU' FaV FaV' hode_u hode_v
      (fun x hx => (hFa_ode x hx).1) (fun x hx => (hFa_ode x hx).2)
      hx0_lo hx0_hi (by linarith only [hPsl])
      (fun x hx => by
        have h0 := (hball_sub x hx).2.1
        rw [abs_of_nonneg (hE_all x h0).1]; exact (hE_all x h0).2)
      (fun x hx => by
        have h0 := (hball_sub x hx).2.1
        rw [abs_of_nonneg (hF_all x h0).1]; exact (hF_all x h0).2)
      (fun x hx => by
        have hm := (hball_sub x hx).2
        rw [abs_of_nonneg (hf_03 x hm).1]; exact (hf_03 x hm).2)
      (fun x hx => by
        have hm := (hball_sub x hx).2
        obtain ⟨hu, hv⟩ := hFa_pt x hm.1
        change |x * asmF' canonK canonK' β ν y x| ≤ 30 * P * (1 + x) at hu
        change |x * asmW' canonK canonK' β ν y x + 2| ≤ 30 * P * (1 + x) at hv
        have h1x : 1 + x ≤ 4 := by linarith only [hm.2]
        have hU : |FaU x| ≤ 120 * P := by
          unfold FaU; rw [abs_neg]; nlinarith only [hu, h1x, hP0]
        have hV : |FaV x| ≤ 120 * P := by
          unfold FaV; rw [show -(x * asmW' canonK canonK' β ν y x) - 2 =
            -(x * asmW' canonK canonK' β ν y x + 2) by ring, abs_neg]
          nlinarith only [hv, h1x, hP0]
        linarith only [hU, hV])
      (fun x hx => by
        have hm := (hball_sub x hx).1
        have hx0 := (hball_sub x hx).2.1
        obtain ⟨hu, hv⟩ := hchi_strip_bd x hm
        have hy_def : y = mZero canonK canonK' β ν := rfl
        have eu : S.chiU i x = u x - c * FaU x := by
          unfold FiveModeData.chiU FiveModeData.phiU u refFaU FaU profF'
          rw [abs_of_nonneg hx0]; simp only [hx0, ↓reduceIte, hy_def, c]
        have ev : S.chiV i x = v x - c * FaV x := by
          unfold FiveModeData.chiV FiveModeData.phiV v refFaV FaV profW'
          rw [abs_of_nonneg hx0]; simp only [hx0, ↓reduceIte, hy_def, c]
        exact ⟨by rwa [← eu], by rwa [← ev]⟩)
    obtain ⟨eqU, eqV, _, _⟩ := hDc_eq x₀ hx0_pos
    rw [eqU, eqV, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hx0_pos]
    have hx0_32 : x₀ ≤ 3 / 2 := hx₀.2.trans hxh_hi
    have hsum : x₀ * |u' x₀ - c * FaU' x₀| + x₀ * |v' x₀ - c * FaV' x₀| ≤
        3 * Real.exp 2 * (1220 * Npin.eval a + 24 * a * Npin.eval a * 240) := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hps_bd.1 hps_bd.2) hx0_pos.le
      have h2 := mul_le_mul_of_nonneg_right hx0_32
        (by have := Npin.eval_nonneg ha0.le; positivity :
          0 ≤ Real.exp 2 * (1220 * Npin.eval a + 24 * a * Npin.eval a * 240) + Real.exp 2 * (1220 * Npin.eval a + 24 * a * Npin.eval a * 240))
      linarith only [h1, h2]
    refine hsum.trans ?_
    simp only [Ms, P_Ms, PosPoly.eval_mul, PosPoly.eval_oneAddPow, pow_one]
    have hfac : 3 * Real.exp 2 * (1220 * Npin.eval a + 24 * a * Npin.eval a * 240) ≤
        3 * Real.exp 2 * (1220 + 24 * 240) * (1 + a) * Npin.eval a := by
      have : 1220 * Npin.eval a + 24 * a * Npin.eval a * 240 ≤ (1220 + 24 * 240) * (1 + a) * Npin.eval a := by
        nlinarith only [ha800, Npin.eval_nonneg ha0.le]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * Real.exp 2)
      linarith only [this]
    exact hfac.trans (mul_le_mul_of_nonneg_left hNpin_le (by positivity))
  -- Region 3: Hot bounds on `x ≥ x_h`
  set Mh : ℝ := P_Mh.eval a
  have hMh0 : 0 ≤ Mh := P_Mh.eval_nonneg ha0.le
  have hhot : ∀ x ≥ x_h, |Dcu x| ≤ Mh * P ^ (-C.H) * (1 + x) ^ 3 ∧ |Dcv x| ≤ Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh_lo.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    obtain ⟨_, _, eqU, eqV⟩ := hDc_eq x hx0
    obtain ⟨_, _, hphiU', _, hphiV'⟩ := hhot_phi x hx
    rw [(h1_d x hx0).2.2] at hphiU'
    rw [(h2_d x hx0).2.2] at hphiV'
    have hPs_H : Ps ^ (-C.H) ≤ 2 ^ C.H * P ^ (-C.H) := by
      have h1 : P / 2 ≤ Ps := by linarith only [hPs_lo, hP0]
      have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hP0 two_pos) h1 (by linarith only [hH6] : -C.H ≤ 0)
      rw [Real.div_rpow hP0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg] at h2
      linarith only [h2]
    have hx_half : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ 3 := by
      have h1 : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx1]) (by norm_num)
      have h2 : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ x := mul_le_of_le_one_right hx0.le h1
      have h3 : x ≤ (1 + x) ^ 3 := (by linarith only [hx1] : x ≤ 1 + x).trans (le_self_pow₀ (by linarith only [hx1]) (by norm_num))
      exact h2.trans h3
    obtain ⟨eFaU, eFaV⟩ := dilOp_refFa_eq hν0 hSteady hx0.le
    constructor
    · rw [eqU]
      have htri : |-(x * u' x) - c * dilOp (refFaU ν β) x| ≤ x * |u' x| + |c| * |dilOp (refFaU ν β) x| := by
        have t1 := abs_sub (-(x * u' x)) (c * dilOp (refFaU ν β) x)
        rw [abs_neg, abs_mul, abs_of_pos hx0, abs_mul] at t1; linarith only [t1]
      have h1 : x * |u' x| ≤ K_Nh * 2 ^ C.H * (a + 1) ^ 22 * P ^ (-C.H) * (1 + x) ^ 3 := by
        calc x * |u' x| ≤ x * (K_Nh * (a + 1) ^ 22 * Ps ^ (-C.H) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hphiU' hx0.le
          _ = K_Nh * (a + 1) ^ 22 * Ps ^ (-C.H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ K_Nh * (a + 1) ^ 22 * (2 ^ C.H * P ^ (-C.H)) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPs_H (by positivity)) hx_half (by positivity) (by positivity)
          _ = K_Nh * 2 ^ C.H * (a + 1) ^ 22 * P ^ (-C.H) * (1 + x) ^ 3 := by ring
      have hDFaU : |dilOp (refFaU ν β) x| ≤ 28 * a * P ^ 2 * P ^ (-(C.H + 1)) * (1 + x) ^ 3 := by
        rw [eFaU]
        have hd1 := hdp_hot x (hxh_ge_DFa.trans hx)
        have hd2 := (hhp_pt x (hxh_ge_DFa.trans hx)).1
        have hpow : (1 + x) ^ (μ / a) ≤ 1 + x := by
          have hμa_le : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hμa4, hμ0]
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx1]) hμa_le
          rwa [Real.rpow_one] at this
        have hy_def : y = mZero canonK canonK' β ν := rfl
        have h28_nn : 0 ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0.le) (sq_nonneg P)) (sq_nonneg (1 + x))
        rw [← hy_def] at hd1 hd2
        calc |x * deriv (fun t => t * asmF' canonK canonK' β ν y t) x|
            ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * asmF canonK canonK' β ν y x := hd1
          _ ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-(C.H + 1)) * (1 + x) ^ (μ / a)) :=
              mul_le_mul_of_nonneg_left hd2 h28_nn
          _ ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-(C.H + 1)) * (1 + x)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP0.le _)) h28_nn
          _ = 28 * a * P ^ 2 * P ^ (-(C.H + 1)) * (1 + x) ^ 3 := by ring
      have h2 : |c| * |dilOp (refFaU ν β) x| ≤ 28 * a * Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3 := by
        have hPcancel : P ^ 2 * P ^ (-(C.H + 1)) / P = P ^ (-C.H) := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0, div_eq_iff hP0.ne',
            ← Real.rpow_add_one hP0.ne']
          congr 1; push_cast; ring
        calc |c| * |dilOp (refFaU ν β) x|
            ≤ (Npin.eval a / P) * (28 * a * P ^ 2 * P ^ (-(C.H + 1)) * (1 + x) ^ 3) :=
              mul_le_mul hc_bd hDFaU (abs_nonneg _) (div_nonneg (Npin.eval_nonneg ha0.le) hP0.le)
          _ = 28 * a * Npin.eval a * (P ^ 2 * P ^ (-(C.H + 1)) / P) * (1 + x) ^ 3 := by ring
          _ = 28 * a * Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3 := by rw [hPcancel]
      have hsum : K_Nh * 2 ^ C.H * (a + 1) ^ 22 + 28 * a * Npin.eval a ≤ Mh := by
        simp only [Mh, P_Mh, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, pow_one]
        rw [add_comm 1 a]
        have hp22 : (a + 1) ^ 22 ≤ (a + 1) ^ 26 := pow_le_pow_right₀ ha1 (by norm_num)
        have h1' : K_Nh * 2 ^ C.H * (a + 1) ^ 22 ≤ (K_Nh * (2 ^ C.H + C_eig) + 1) * (a + 1) ^ 26 :=
          mul_le_mul (by nlinarith only [hKNh0, hCeig0]) hp22 (by positivity) (by positivity)
        have h2' : 28 * a * Npin.eval a ≤ 34 * (a + 1) * P_pin.eval a :=
          mul_le_mul (by linarith only [ha800]) hNpin_le (Npin.eval_nonneg ha0.le) (by positivity)
        linarith only [h1', h2']
      calc |-(x * u' x) - c * dilOp (refFaU ν β) x|
          ≤ (K_Nh * 2 ^ C.H * (a + 1) ^ 22 + 28 * a * Npin.eval a) * P ^ (-C.H) * (1 + x) ^ 3 := by
            linarith only [htri, h1, h2]
        _ ≤ Mh * P ^ (-C.H) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hP0.le _)) (pow_nonneg (by linarith only [hx1]) 3)
    · rw [eqV]
      have htri : |-(x * v' x) - c * dilOp (refFaV ν β) x| ≤ x * |v' x| + |c| * |dilOp (refFaV ν β) x| := by
        have t1 := abs_sub (-(x * v' x)) (c * dilOp (refFaV ν β) x)
        rw [abs_neg, abs_mul, abs_of_pos hx0, abs_mul] at t1; linarith only [t1]
      have hlam_Ps : |S.eig i| + Ps ^ (-C.H) ≤ C_eig * (a + 1) ^ 4 * P ^ (-1 : ℝ) := by
        have hPH1 : P ^ (-C.H) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
        have ha4_1 : (1 : ℝ) ≤ (a + 1) ^ 4 := one_le_pow₀ ha1
        have hPs1' : Ps ^ (-C.H) ≤ 2 ^ C.H * (a + 1) ^ 4 * P ^ (-1 : ℝ) := by
          calc Ps ^ (-C.H) ≤ 2 ^ C.H * P ^ (-C.H) := hPs_H
            _ ≤ 2 ^ C.H * P ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hPH1 (by positivity)
            _ = 2 ^ C.H * 1 * P ^ (-1 : ℝ) := by ring
            _ ≤ 2 ^ C.H * (a + 1) ^ 4 * P ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4_1 (by positivity)) (Real.rpow_nonneg hP0.le _)
        have hlam' : |S.eig i| ≤ (4 / (1 - ν) + 24 * pocketN0) * (a + 1) ^ 4 * P ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]; exact hlam_P
        simp only [C_eig]; linarith only [hlam', hPs1']
      have h1 : x * |v' x| ≤ K_Nh * C_eig * (a + 1) ^ 26 * P ^ (-1 : ℝ) * (1 + x) ^ 3 := by
        calc x * |v' x| ≤ x * (K_Nh * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-C.H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hphiV' hx0.le
          _ = K_Nh * (a + 1) ^ 22 * (|S.eig i| + Ps ^ (-C.H)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ K_Nh * (a + 1) ^ 22 * (C_eig * (a + 1) ^ 4 * P ^ (-1 : ℝ)) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlam_Ps (mul_nonneg hKNh0 (pow_nonneg (by linarith only [ha1] : 0 ≤ a + 1) 22))) hx_half
                (mul_nonneg hx0.le (Real.rpow_nonneg (by linarith only [hx1]) _))
                (mul_nonneg (mul_nonneg hKNh0 (pow_nonneg (by linarith only [ha1] : 0 ≤ a + 1) 22))
                  (mul_nonneg (mul_nonneg hCeig0 (pow_nonneg (by linarith only [ha1] : 0 ≤ a + 1) 4)) (Real.rpow_nonneg hP0.le _)))
          _ = K_Nh * C_eig * (a + 1) ^ 26 * P ^ (-1 : ℝ) * (1 + x) ^ 3 := by ring
      have hDFaV : |dilOp (refFaV ν β) x| ≤ 6 := by
        rw [eFaV]
        obtain ⟨_, ⟨w'', hw'', hw''_bd⟩, _, _⟩ := hhf_pt x (hxh_ge_hf.trans hx)
        have hd : HasDerivAt (fun t => t * asmW' canonK canonK' β ν y t + 2)
            (asmW' canonK canonK' β ν y x + x * w'') x :=
          (((hasDerivAt_id' x).mul hw'').add_const 2).congr_deriv (by ring)
        rw [hd.deriv, abs_mul, abs_of_pos hx0]
        have htri' : |asmW' canonK canonK' β ν y x + x * w''| ≤ 6 / x := by
          have := abs_add_le (asmW' canonK canonK' β ν y x) (x * w'')
          rw [abs_mul, abs_of_pos hx0] at this; linarith only [this, hw''_bd]
        calc x * |asmW' canonK canonK' β ν y x + x * w''| ≤ x * (6 / x) := mul_le_mul_of_nonneg_left htri' hx0.le
          _ = 6 := mul_div_cancel₀ 6 hx0.ne'
      have h2 : |c| * |dilOp (refFaV ν β) x| ≤ 6 * Npin.eval a * P ^ (-1 : ℝ) * (1 + x) ^ 3 := by
        have h1x3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx1])
        have hNpin0 := Npin.eval_nonneg ha0.le
        calc |c| * |dilOp (refFaV ν β) x| ≤ (Npin.eval a / P) * 6 :=
              mul_le_mul hc_bd hDFaV (abs_nonneg _) (div_nonneg hNpin0 hP0.le)
          _ = 6 * Npin.eval a * P ^ (-1 : ℝ) * 1 := by rw [Real.rpow_neg_one]; ring
          _ ≤ 6 * Npin.eval a * P ^ (-1 : ℝ) * (1 + x) ^ 3 :=
              mul_le_mul_of_nonneg_left h1x3 (mul_nonneg (mul_nonneg (by norm_num) hNpin0) (Real.rpow_nonneg hP0.le _))
      have hsum : K_Nh * C_eig * (a + 1) ^ 26 + 6 * Npin.eval a ≤ Mh := by
        simp only [Mh, P_Mh, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, pow_one]
        rw [add_comm 1 a]
        have h1' : K_Nh * C_eig * (a + 1) ^ 26 ≤ (K_Nh * (2 ^ C.H + C_eig) + 1) * (a + 1) ^ 26 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hKNh0, Real.rpow_pos_of_pos two_pos C.H]) (by positivity)
        have h2' : 6 * Npin.eval a ≤ 34 * (a + 1) * P_pin.eval a := by
          have := mul_le_mul (by linarith only [ha800] : (6 : ℝ) ≤ 34 * (a + 1)) hNpin_le (Npin.eval_nonneg ha0.le) (by positivity)
          linarith only [this]
        linarith only [h1', h2']
      calc |-(x * v' x) - c * dilOp (refFaV ν β) x|
          ≤ (K_Nh * C_eig * (a + 1) ^ 26 + 6 * Npin.eval a) * P ^ (-1 : ℝ) * (1 + x) ^ 3 := by
            linarith only [htri, h1, h2]
        _ ≤ Mh * P ^ (-1 : ℝ) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hP0.le _)) (pow_nonneg (by linarith only [hx1]) 3)
  -- Assemble all 11 norm bounds via standalone `filteredprepv6_pinned_assemble`
  have hNall_eq : N_all.eval a = pinnedKtot * (1 + a) ^ 6 * (Mc + Ms + Mh) := by
    simp only [N_all, Mc, Ms, Mh, PosPoly.eval_mul, PosPoly.eval_oneAddPow, PosPoly.eval_add]; ring
  have hNq_eq : Nq.eval a = pinnedKq q * (1 + a) ^ 6 * (Mc + Ms + Mh) := by
    simp only [Nq, Mc, Ms, Mh, PosPoly.eval_mul, PosPoly.eval_oneAddPow, PosPoly.eval_add]; ring
  have hasm := filteredprepv6_pinned_assemble (a := a) (ν := ν) (μ := μ) (P := P) (Ps := Ps)
    (x_c := x_c) (x_h := x_h) (H := C.H) (Jsp := C.Jsp) (Kin := C.Kin) (Mc := Mc) (Ms := Ms) (Mh := Mh)
    (q := q) (Dcu := Dcu) (Dcv := Dcv)
    ha800 hν1 hν2 hP1 hPs1 hPsP hDir.hμ.1 hDir.hμ.2 hDir.hm1.1 hDir.hm1.2
    hH6 C.hJsp hMc0 hMs0 hMh0 hxc_pos hxc1 hxh_lo hxh_hi haxc hxh_le_Kin
    hDcu_m hDcv_m hcold hstrip hhot
  rw [hNall_eq, hNq_eq]
  exact ⟨hDcu_cont, hDcv_cont, hasm⟩

/-- **#13 Lemma `filteredprepv6:pinned` (paper line 24435)**:
proved from `Need.centralpinv4_theorem_all PF` under `22 + 220 * (C.H + 10) ≤ C.Kin`. -/
theorem filteredprepv6_pinned_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hpin : Need.centralpinv4_theorem_all PF) :
    filteredprepv6_pinned_statement'' PF C := by
  intro hKin
  obtain ⟨N, βstar, hβm, hq⟩ := filteredprepv6_pinned_core PF C hpin hKin
  refine ⟨N, βstar, hβm, fun q => ?_⟩
  obtain ⟨Nq, hbody⟩ := hq q
  refine ⟨Nq, fun β hβ hβs i hi => ?_⟩
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := hbody β hβ hβs i hi
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Existential-cut form of **#13 Lemma `filteredprepv6:pinned`** matching paper line 24436
("For a sufficiently wide fixed hot cut `K`"). -/
theorem filteredprepv6_pinned_exists_cut {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hpin : Need.centralpinv4_theorem_all PF)
    (H : ℝ) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin → filteredprepv6_pinned_statement' PF C :=
  ⟨22 + 220 * (H + 10), fun C hH hK => filteredprepv6_pinned_of PF C hpin (hH ▸ hK)⟩


/-! ### Part 2: #15 Lemma `filteredprepv6:rawreserve` (paper line 24615) -/

/-- Helper: for any `c > 0`, `C0 ≥ 0`, `k : ℕ`, eventually for large `β`,
`C0 * (1 + 4 * log β)^k * β^(-c) ≤ 1`. -/
private lemma eventually_log_poly_mul_rpow_neg_le_one {C0 c : ℝ} (hC0 : 0 ≤ C0) (hc : 0 < c) (k : ℕ) :
    ∃ β₀ ≥ (2 : ℝ), ∀ β ≥ β₀, C0 * (1 + 4 * Real.log β) ^ k * β ^ (-c) ≤ 1 := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_poly_le_exp (C0 * 5 ^ k) c k hc)
  refine ⟨Real.exp (max X₀ 1), by
    have h1 : (1 : ℝ) ≤ max X₀ 1 := le_max_right _ _
    have h2 := Real.exp_le_exp.mpr h1
    linarith only [h2, Real.add_one_le_exp (1 : ℝ)], fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ
  have hx_ge : max X₀ 1 ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos _) hβ; rwa [Real.log_exp] at this
  have hx1 : 1 ≤ Real.log β := le_trans (le_max_right _ _) hx_ge
  have hx0 : X₀ ≤ Real.log β := le_trans (le_max_left _ _) hx_ge
  have h1 : C0 * 5 ^ k * (Real.log β + 1) ^ k ≤ Real.exp (c * Real.log β) := hX₀ (Real.log β) hx0
  have h14 : (1 + 4 * Real.log β) ^ k ≤ (5 * (Real.log β + 1)) ^ k :=
    pow_le_pow_left₀ (by linarith only [hx1]) (by linarith only [hx1]) k
  have hβc : Real.exp (c * Real.log β) = β ^ c := by rw [Real.rpow_def_of_pos hβ0, mul_comm]
  rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hβ0 _), ← hβc]
  calc C0 * (1 + 4 * Real.log β) ^ k ≤ C0 * (5 * (Real.log β + 1)) ^ k := mul_le_mul_of_nonneg_left h14 hC0
    _ = C0 * 5 ^ k * (Real.log β + 1) ^ k := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * Real.log β) := h1

set_option maxHeartbeats 4000000 in
/-- **#15 Lemma `filteredprepv6:rawreserve` (paper line 24615)**:
proved **verbatim** for `filteredprepv6_rawreserve_statement' PF ρ C χ` with ZERO `Need.*`
and ZERO cross-track hypotheses. -/
theorem filteredprepv6_rawreserve_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    filteredprepv6_rawreserve_statement' PF ρ C χ := by
  intro hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar _hS0 _hCcap
  by_cases hρ2 : 2 ≤ ρ
  · have hν1 : 1 / 2 ≤ ν := PF.hν1
    have hν2 : ν < 1 := PF.hν2
    have hν0 : 0 < ν := by linarith only [hν1]
    have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
    have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hρ2)
    have hp_gt1 : 1 < pExp ρ := by
      unfold pExp
      rw [one_lt_div (by linarith only [hρ_gt1])]
      linarith only [hρ_gt1]
    have hp_sub : 0 < pExp ρ - 1 := by linarith only [hp_gt1]
    -- Gather profile & modal families
    obtain ⟨_, _, _, _, _, KN, Kw, Cq, K_pin, _, _, _, _, _, _, hKN0, hKw0, hCq0, hKpin0,
      β_id, hβid_m, hid⟩ :=
      fiveMode_identify_central PF (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
    obtain ⟨β_S, hSt⟩ := steady_profile_family canonColdFamily
    obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
    obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
    obtain ⟨β_N, hN⟩ := mZero_neumann canonColdFamily
    -- Polynomial majorant for `a * Nδ(a)^2 * M₀(a) + Ng(a) * M₀(a)` in powers of `(1 + a)`
    set P_del : PosPoly := (PosPoly.oneAddPow 1 one_pos 1).mul ((Nδ.mul Nδ).mul M₀) |>.add (Ng.mul M₀)
    set C_del : ℝ := ∑ k ∈ Finset.range (P_del.deg + 1), P_del.coeff k
    set d_del : ℕ := P_del.deg
    have hCdel0 : 0 ≤ C_del := Finset.sum_nonneg fun k _ => P_del.nonneg k
    have hPdel_le : ∀ {x : ℝ}, 0 ≤ x → P_del.eval x ≤ C_del * (1 + x) ^ d_del := fun {x} hx => by
      simpa only [C_del, d_del, add_comm 1 x, Real.rpow_natCast] using PosPoly.eval_le_sum_mul_oneAddPow P_del hx
    obtain ⟨β_del, _, hβdel⟩ := eventually_log_poly_mul_rpow_neg_le_one hCdel0 hp_sub d_del
    -- Thresholds for `β ≥ β_B` giving `B ≥ β`, `λ ≤ C.R`, `P ≥ 100 * (C.R + 1)`, `1/2 ≤ ζ ≤ 1 ≤ bh`, `20 ≤ innerC0 + Ps*(bh - 1)`
    set C_K : ℝ := (ρ : ℝ) * C.Kplus
    have hCK_pos : 0 < C_K := mul_pos (by linarith only [hρ_gt1]) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
    set β_B1 : ℝ := max (C_K ^ (pExp ρ / (pExp ρ - 1)) + 1) (max (Real.exp 8) (100 * (C.R + 1) + 4 * |Real.log C.R| + 200))
    obtain ⟨a_cut, ha_cut⟩ := eventually_atTop.mp
      (eventually_poly_le_exp (4 * (C.Kc + |innerC0| + 10)) (1 / 3) 2 (by norm_num))
    obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
      ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop
        (max a_cut (max (max 800 (10 / C.Kc + 10)) (400 + 20 * |innerC0|))))
    -- Construct the output `PosPoly`
    set M4 := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * (2 : ℝ)) * gw (1 / 2) x)
    have hM40 : 0 ≤ M4 := Real.sqrt_nonneg _
    set P_pt : PosPoly :=
      ((PosPoly.oneAddPow (120 ^ 2 * 10 ^ 5 + 2) (by norm_num) 6).mul Nn).add
        ((Nn.mul (Nn.add (PosPoly.const 1 one_pos))).add
          (((Nn.add (PosPoly.const 2 (by norm_num))).mul Nδ).add
            (PosPoly.const (1000 * Cstar + 1) (by positivity))))
    set P_x2 : PosPoly := P_pt.smulPos (2 * M4 + 1) (by positivity)
    set P_mode : PosPoly :=
      ((PosPoly.oneAddPow (2 * max Kw KN + 1) (by positivity) 19).mul P_x2).add
        ((PosPoly.oneAddPow (2 * K_pin + 1) (by positivity) 20).mul Ng)
    set N_tot : PosPoly := P_pt.add (P_x2.add P_mode)
    set βstar : ℝ := max (max (max β_id β_S) (max β_Z β_A)) (max (max β_N β_del) (max β_B1 β_a))
    refine ⟨N_tot, βstar,
      le_trans hβid_m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
    intro F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hβm_all hG hH2 s hs hβm
    have hβ_ge : βstar ≤ y.β s := hβ₀.trans (beta_mono_of_chartCtx_gauge hctx hG s hs)
    have hL := le_trans (le_max_left _ _) hβ_ge
    have hR := le_trans (le_max_right _ _) hβ_ge
    have b_id : β_id ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    have b_S : β_S ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have b_Z : β_Z ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have b_A : β_A ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have b_N : β_N ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have b_del : β_del ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have b_B1 : β_B1 ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have b_a : β_a ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    dsimp only
    set ys := y.state s
    set β := y.β s
    set a := refA ν β
    set P := refP ν β
    set μ := refMu ν β
    set B := ys.B ρ
    set Δ := deltaScale M₀ ρ a β
    set δ := Nδ.eval a * Δ
    set Vu := ys.cutVu ν ρ χ F
    set Vv := ys.cutVv ν ρ χ T
    set u := ys.rawZu ν ρ F
    set v := ys.rawZv ν ρ T
    set D := PF.coupled β hβm
    set S := PF.five β hβm
    obtain ⟨Ps, ha800, hP0, hPs0, hPsP, hμ0, hμ1, _, _, _, hDir,
      _, _, _, _, _, _, _, _, _, hψwk_n, hψamp_n, hS_psi_row, _, _, _⟩ := hid β hβm b_id
    have hSteady := hSt β b_S ν hνI
    obtain ⟨hyZ, hyG⟩ := hZ β b_Z ν hνI
    have F_asm := hA β b_A ν hνI _ hyZ hyG
    obtain ⟨hf'0, hw'0⟩ := hN β b_N ν hνI
    have ha_ge := hβa β b_a
    have ha0 : 0 < a := by linarith only [ha800]
    have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
    have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
    have hPs1 : 1 ≤ Ps := by linarith only [hPsl]
    have hPs_lo : 19 / 20 * P ≤ Ps := by
      have h1 := (abs_le.mp hPsP).1; rw [le_sub_iff_add_le, le_div_iff₀ hP0] at h1; linarith only [h1]
    have hPs_hi : Ps ≤ 21 / 20 * P := by
      have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
    have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPsl]
    have hβ_pos : 0 < β := F_asm.hβ
    have hlogβ_ge8 : 8 ≤ Real.log β := by
      have h1 : Real.exp 8 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) b_B1
      have h2 := Real.log_le_log (Real.exp_pos 8) h1
      rwa [Real.log_exp] at h2
    have hP_ge_β : β ≤ P := by
      have h := (abs_le.mp F_asm.hPβ).1
      change -(4 * β) ≤ P - β * a at h
      nlinarith only [h, ha800, hβ_pos]
    have ha_le_4log : a ≤ 4 * Real.log β := by
      have h1 := (abs_le.mp F_asm.haβ).2
      change a - 2 * Real.log β ≤ Real.log (Real.log β) + 7 at h1
      have h2 : Real.log (Real.log β) ≤ Real.log β - 1 :=
        Real.log_le_sub_one_of_pos (by linarith only [hlogβ_ge8])
      linarith only [h1, h2, hlogβ_ge8]
    have hΔ0 : 0 ≤ Δ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ_pos.le _)
    have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0.le) hΔ0
    -- Key smallness from `b_del`: `a * δ ^ 2 ≤ Δ` AND `Ng.eval a * Δ ≤ 1`
    have hPdel_small : P_del.eval a * β ^ (1 - pExp ρ) ≤ 1 := by
      have h1 : P_del.eval a ≤ C_del * (1 + a) ^ d_del := hPdel_le ha0.le
      have h2 : (1 + a) ^ d_del ≤ (1 + 4 * Real.log β) ^ d_del :=
        pow_le_pow_left₀ (by linarith only [ha0]) (by linarith only [ha_le_4log]) d_del
      have h3 := hβdel β b_del
      have he : 1 - pExp ρ = -(pExp ρ - 1) := by ring
      rw [he]
      calc P_del.eval a * β ^ (-(pExp ρ - 1))
          ≤ (C_del * (1 + 4 * Real.log β) ^ d_del) * β ^ (-(pExp ρ - 1)) :=
            mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hCdel0)) (Real.rpow_nonneg hβ_pos.le _)
        _ ≤ 1 := h3
    have haδ2_le_Δ : a * δ ^ 2 ≤ Δ := by
      have hcoef : a * Nδ.eval a ^ 2 * M₀.eval a ≤ P_del.eval a := by
        simp only [P_del, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, pow_one]
        have h1 : 0 ≤ Ng.eval a * M₀.eval a := mul_nonneg (Ng.eval_nonneg ha0.le) (M₀.eval_nonneg ha0.le)
        have h2 : a ≤ 1 + a := by linarith only [ha0]
        have h3 : 0 ≤ Nδ.eval a ^ 2 * M₀.eval a := mul_nonneg (sq_nonneg _) (M₀.eval_nonneg ha0.le)
        nlinarith only [h1, h2, h3]
      have hfac : a * Nδ.eval a ^ 2 * M₀.eval a * β ^ (1 - pExp ρ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)).trans hPdel_small
      have heq : a * δ ^ 2 = (a * Nδ.eval a ^ 2 * M₀.eval a * β ^ (1 - pExp ρ)) * Δ := by
        simp only [δ, Δ, deltaScale]; ring
      rw [heq]; exact mul_le_of_le_one_left hΔ0 hfac
    have hNgΔ_le1 : Ng.eval a * Δ ≤ 1 := by
      have hcoef : Ng.eval a * M₀.eval a ≤ P_del.eval a := by
        simp only [P_del, PosPoly.eval_add, PosPoly.eval_mul]
        have : 0 ≤ (PosPoly.oneAddPow 1 one_pos 1).eval a * (Nδ.eval a * Nδ.eval a * M₀.eval a) := by
          have := (PosPoly.oneAddPow 1 one_pos 1).eval_nonneg ha0.le
          have := Nδ.eval_nonneg ha0.le
          have := M₀.eval_nonneg ha0.le
          positivity
        linarith only [this]
      have heq : Ng.eval a * Δ = (Ng.eval a * M₀.eval a) * β ^ (1 - pExp ρ) := by
        simp only [Δ, deltaScale]; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)).trans hPdel_small
    -- Unpack `ChartGaugeH1'` and `NonlinearInputsN1_N5` at `s`
    obtain ⟨hK_lo, hK_hi, _, _, hgauge_bhc⟩ := hG s hs
    change |ys.b| + |y.h s| + |y.cVelWithin ν s₀ s₁ s| ≤ Ng.eval a * Δ at hgauge_bhc
    obtain ⟨⟨_, hN1⟩, hN2, hN3, _, _⟩ := (hH2 s hs).1
    have hK_pos : 0 < y.K s := lt_of_lt_of_le (by linarith only [C.hKminus_pos]) hK_lo
    have hB_ge_β : β ≤ B := by
      unfold B ChartState.B chartB
      have h1 : β / C_K ≤ β / ((ρ : ℝ) * y.K s) :=
        div_le_div_of_nonneg_left hβ_pos.le (mul_pos (by linarith only [hρ_gt1]) hK_pos)
          (mul_le_mul_of_nonneg_left hK_hi (by linarith only [hρ_gt1]))
      have h2 : (β / C_K) ^ pExp ρ ≤ (β / ((ρ : ℝ) * y.K s)) ^ pExp ρ :=
        Real.rpow_le_rpow (div_nonneg hβ_pos.le hCK_pos.le) h1 (by linarith only [hp_gt1])
      refine le_trans ?_ h2
      rw [Real.div_rpow hβ_pos.le hCK_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hCK_pos _)]
      have hβ_C : C_K ^ (pExp ρ / (pExp ρ - 1)) ≤ β :=
        le_trans (le_trans (by linarith : C_K ^ (pExp ρ / (pExp ρ - 1)) ≤ C_K ^ (pExp ρ / (pExp ρ - 1)) + 1) (le_max_left _ _)) b_B1
      have h3 : C_K ^ pExp ρ ≤ β ^ (pExp ρ - 1) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hCK_pos.le _) hβ_C hp_sub.le
        rw [← Real.rpow_mul hCK_pos.le, div_mul_cancel₀ _ hp_sub.ne'] at hpow
        exact hpow
      have h4 : β * β ^ (pExp ρ - 1) = β ^ pExp ρ := by
        rw [← Real.rpow_one_add' hβ_pos.le (by linarith only [hp_gt1])]; congr 1; ring
      nlinarith only [h3, h4, hβ_pos]
    have hB_pos : 0 < B := lt_of_lt_of_le hβ_pos hB_ge_β
    have hh_le1 : |y.h s| ≤ 1 := by
      have h1 : |y.h s| ≤ Ng.eval a * Δ := by
        linarith only [hgauge_bhc, abs_nonneg ys.b, abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
      exact h1.trans hNgΔ_le1
    have hlam_le_R : ys.lam ρ ≤ C.R := by
      unfold ChartState.lam
      rw [← Real.exp_log C.hR_pos]
      apply Real.exp_le_exp.mpr
      have hcalW : calW β ≤ 4 * Real.log β := by
        unfold calW
        have h1 : Real.log (Real.log β) ≤ Real.log β := by
          linarith only [Real.log_le_sub_one_of_pos (by linarith only [F_asm.hlog] : 0 < Real.log β)]
        linarith only [h1]
      have hlogβ_le : 4 * Real.log β ≤ β / 2 := by
        have h1 : Real.log β = 2 * Real.log √β := by
          rw [← Real.log_rpow (Real.sqrt_pos.mpr hβ_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.sq_sqrt hβ_pos.le]
        have h2 : Real.log √β ≤ √β - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβ_pos)
        have hsq : √β * √β = β := Real.mul_self_sqrt hβ_pos.le
        have hs16 : 16 ≤ √β := by
          have hβ256 : 256 ≤ β := by
            have hB1R : 100 * (C.R + 1) + 4 * |Real.log C.R| + 200 ≤ β :=
              le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) b_B1
            have hR0 : 0 ≤ C.R := C.hR_pos.le
            have hlR0 : 0 ≤ |Real.log C.R| := abs_nonneg _
            linarith only [hB1R, hR0, hlR0]
          rw [show (16 : ℝ) = √(16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num; linarith only [hβ256])
        nlinarith only [h1, h2, hsq, hs16]
      have hβ_R : 4 * |Real.log C.R| + 200 ≤ β := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) b_B1
        linarith only [this, C.hR_pos]
      have hlogR_lo : -|Real.log C.R| ≤ Real.log C.R := neg_abs_le _
      have hh_hi : y.h s ≤ 1 := (abs_le.mp hh_le1).2
      change (calW β - B) / 2 + y.h s ≤ Real.log C.R
      linarith only [hcalW, hlogβ_le, hB_ge_β, hβ_R, hlogR_lo, hh_hi]
    -- Cut locations `0 < ζ ≤ 1 ≤ bh`
    set ζ := cutPoint (-C.Kc) P
    set bh := cutPoint C.Kh P
    have hlogPs_lo : a / 3 ≤ Real.log Ps := by
      have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rwa [Real.log_exp] at this
    have hlogPs_hi : Real.log Ps ≤ a := by
      have := Real.log_le_log hPs0 hDir.hPa.2; rwa [Real.log_exp] at this
    have hlogP_hi : Real.log P ≤ a + 1 := by
      have h1 : P ≤ 2 * Ps := by linarith only [hPs_lo, hP0]
      have h2 := Real.log_le_log hP0 h1
      rw [Real.log_mul two_ne_zero hPs0.ne'] at h2
      linarith only [h2, Real.log_le_sub_one_of_pos two_pos, hlogPs_hi]
    have hlogP_lo : a / 3 - 1 ≤ Real.log P := by
      have h1 : Ps ≤ 2 * P := by linarith only [hPs_hi, hP0]
      have h2 := Real.log_le_log hPs0 h1
      rw [Real.log_mul two_ne_zero hP0.ne'] at h2
      linarith only [h2, Real.log_le_sub_one_of_pos two_pos, hlogPs_lo]
    have hζ_lo : 1 / 2 ≤ ζ := by
      unfold ζ cutPoint
      have hcut_P : 4 * (C.Kc + |innerC0| + 10) * a ^ 2 ≤ Ps := by
        have h1 : 4 * (C.Kc + |innerC0| + 10) * a ^ 2 ≤ 4 * (C.Kc + |innerC0| + 10) * (a + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 2) (by have := C.hKc; positivity)
        have h2 := ha_cut a (le_trans (le_max_left _ _) ha_ge)
        have h3 : Real.exp (1 / 3 * a) ≤ Ps := by rw [show (1 / 3 : ℝ) * a = a / 3 by ring]; exact hDir.hPa.1
        exact (h1.trans h2).trans h3
      have h1 : C.Kc * Real.log P + innerC0 ≤ P / 2 := by
        have hc := innerC0_bounds
        have ha2 : Real.log P + 1 ≤ a ^ 2 := by nlinarith only [hlogP_hi, ha800]
        have hKc0 := C.hKc
        nlinarith only [hcut_P, hPs_hi, ha2, hc.2, ha800, hKc0, abs_nonneg innerC0]
      have h2 : (-(C.Kc * Real.log P) - innerC0) / P ≥ -(1 / 2) := by
        rw [ge_iff_le, le_div_iff₀ hP0]; linarith only [h1]
      rw [neg_mul]; linarith only [h2]
    have hζ_le1 : ζ ≤ 1 := by
      unfold ζ cutPoint; have hc := innerC0_bounds
      have haKc : 10 / C.Kc + 10 ≤ a :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) ha_ge
      have hKc_log : 2 ≤ C.Kc * Real.log P := by
        have h1 : 10 / C.Kc ≤ a - 10 := by linarith only [haKc]
        have h2 : 10 ≤ (a - 10) * C.Kc := (div_le_iff₀ C.hKc).mp h1
        nlinarith only [h2, hlogP_lo, C.hKc, ha800]
      have hneg : -(C.Kc * Real.log P) - innerC0 ≤ 0 := by linarith only [hKc_log, hc.1]
      rw [neg_mul]; linarith only [div_nonpos_of_nonpos_of_nonneg hneg hP0.le]
    have hbh_ge1 : 1 ≤ bh := by
      unfold bh cutPoint; have hc := innerC0_bounds
      have hKh2 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have ha400 : 400 + 20 * |innerC0| ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_ge
      have h1 : 0 ≤ C.Kh * Real.log P - innerC0 := by
        nlinarith only [hKh2, hlogP_lo, ha400, hc.2, abs_nonneg innerC0]
      linarith only [div_nonneg h1 hP0.le]
    -- `u` and `v` are `C¹` on `ℝ` (hence `Vu, Vv` are continuous on `ℝ`)
    obtain ⟨hF_c1, hT_c1⟩ := contDiff_one_FT_of_chartCtx hctx hF₀ hT₀ hs
    obtain ⟨hprofF_d, hprofF'_c, hprofW_d, hprofW'_c⟩ := profF_profW_hasDerivAt F_asm.ode hf'0 hw'0
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (deriv u t) t := by
      intro t
      have h1 : HasDerivAt (fun x => ys.q * ν * F (y.τ s) (ys.lam ρ * x))
          (ys.q * ν * (deriv (F (y.τ s)) (ys.lam ρ * t) * ys.lam ρ)) t :=
        (((hF_c1.differentiable one_ne_zero (ys.lam ρ * t)).hasDerivAt.comp t
          ((hasDerivAt_id' t).const_mul (ys.lam ρ))).const_mul (ys.q * ν)).congr_deriv (by ring)
      exact (h1.sub (hprofF_d t)).differentiableAt.hasDerivAt
    have hu'_cont : Continuous (deriv u) := by
      have heq : deriv u = fun t => ys.q * ν * (deriv (F (y.τ s)) (ys.lam ρ * t) * ys.lam ρ) - profF' ν β t := by
        funext t
        have h1 : HasDerivAt (fun x => ys.q * ν * F (y.τ s) (ys.lam ρ * x))
            (ys.q * ν * (deriv (F (y.τ s)) (ys.lam ρ * t) * ys.lam ρ)) t :=
          (((hF_c1.differentiable one_ne_zero (ys.lam ρ * t)).hasDerivAt.comp t
            ((hasDerivAt_id' t).const_mul (ys.lam ρ))).const_mul (ys.q * ν)).congr_deriv (by ring)
        exact (h1.sub (hprofF_d t)).deriv
      rw [heq]
      have hFc : Continuous (deriv (F (y.τ s))) := hF_c1.continuous_deriv le_rfl
      exact (continuous_const.mul ((hFc.comp (continuous_const.mul continuous_id)).mul continuous_const)).sub hprofF'_c
    have hVu_cont : Continuous Vu :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul
        (((hF_c1.continuous.comp (continuous_const.mul continuous_id)).const_mul _).sub
          (continuous_iff_continuousAt.mpr fun t => (hprofF_d t).continuousAt))
    have hVv_cont : Continuous Vv :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul
        ((((hT_c1.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).const_mul _).sub
          (continuous_iff_continuousAt.mpr fun t => (hprofW_d t).continuousAt) |>.add continuous_const)
    -- Step 1: Global pointwise envelope `|Vu x| + |Vv x| ≤ P_pt.eval a * P * Δ * (1 + x)^2`
    have hpt_VuVv : ∀ x ≥ 0, |Vu x| + |Vv x| ≤ P_pt.eval a * P * Δ * (1 + x) ^ 2 := by
      intro x hx
      by_cases hfar : 2 * ys.Xi ρ C.R < x
      · have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
        have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
          rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx)]
          unfold ChartState.Xi at hfar
          have hlt : 2 * C.R / ys.lam ρ < x := by
            rw [mul_div_assoc]; exact hfar
          have := (div_lt_iff₀ hlam_pos).mp hlt
          linarith only [this]
        have hχ0 : χ (ys.lam ρ * x) = 0 := hχ.2.2.2.2 _ h2R
        simp only [Vu, Vv, ChartState.cutVu, ChartState.cutVv, hχ0, zero_mul, abs_zero, add_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (P_pt.eval_nonneg ha0.le) hP0.le) hΔ0) (sq_nonneg _)
      · push Not at hfar
        have hχ_bd : |χ (ys.lam ρ * x)| ≤ 1 := by
          rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
        have hcut_le : |Vu x| + |Vv x| ≤ |u x| + |v x| := by
          unfold Vu Vv ChartState.cutVu ChartState.cutVv
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hχ_bd)
            (mul_le_of_le_one_left (abs_nonneg _) hχ_bd)
        refine hcut_le.trans ?_
        have h1x2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx])
        rcases le_or_gt x ζ with hxζ | hxζ
        · -- Cold region `[0, ζ]`
          obtain ⟨hv_c, hd_c, _, _⟩ := hN1 x ⟨hx, hxζ⟩
          change sSup (profW ν β '' Ici 0) - profW ν β x ≤ Nn.eval a * P at hd_c
          have hv_bd : |v x| ≤ Nn.eval a * (Nn.eval a + 1) * P * Δ := by
            have h1d : 1 + (sSup (profW ν β '' Ici 0) - profW ν β x) ≤ (Nn.eval a + 1) * P := by
              nlinarith only [hd_c, hP1, Nn.eval_nonneg ha0.le]
            calc |v x| ≤ Nn.eval a * Δ * (1 + (sSup (profW ν β '' Ici 0) - profW ν β x)) := hv_c
              _ ≤ Nn.eval a * Δ * ((Nn.eval a + 1) * P) :=
                  mul_le_mul_of_nonneg_left h1d (mul_nonneg (Nn.eval_nonneg ha0.le) hΔ0)
              _ = Nn.eval a * (Nn.eval a + 1) * P * Δ := by ring
          -- Fuel bound via `integrate_weighted_derivative` on `[x, ζ]`
          have hu_int := integrate_weighted_derivative (u := u) (u' := deriv u) (m := gwNu a ν)
            (K := Nn.eval a * μ * P * Δ) hxζ hu_deriv hu'_cont
            (by unfold gwNu; fun_prop) (fun t => Real.exp_pos _)
            (fun t ht => by
              have htm : t ∈ Icc 0 ζ := ⟨hx.trans ht.1, ht.2⟩
              have h1 := (hN1 t htm).2.2.1
              change gwNu a ν t * |deriv u t| ≤ Nn.eval a * μ * P * Δ at h1
              have hgw_pos : 0 < gwNu a ν t := Real.exp_pos _
              rw [le_div_iff₀ hgw_pos, mul_comm]; exact h1)
          have huζ : |u ζ| ≤ Nn.eval a * Δ :=
            le_trans (by linarith only [abs_nonneg (v ζ)]) (hN2 ζ ⟨le_rfl, hζ_le1.trans hbh_ge1⟩).1
          -- Upper bound `(gwNu a ν t)⁻¹ ≤ 120^2 * Ps^(1/ν)` on `[x, ζ] ⊆ [0, 1]`
          have hea_hi : Real.exp (a / 2) ≤ 120 * Ps := by
            have h1 := mul_le_mul_of_nonneg_right hDir.hm1.1 (Real.exp_pos (a / 2)).le
            have e : Ps * Real.exp (-(a / 2)) * Real.exp (a / 2) = Ps := by rw [mul_assoc, ← Real.exp_add]; simp
            rw [e] at h1; linarith only [h1]
          have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
          have hgwNu_inv : ∀ t ∈ Icc x ζ, (gwNu a ν t)⁻¹ ≤ 120 ^ 2 * Ps ^ (1 / ν) := by
            intro t ht
            have ht0 : 0 ≤ t := hx.trans ht.1
            have ht1 : t ≤ 1 := ht.2.trans hζ_le1
            have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
            have h1 : Real.exp (-(a / 2)) ≤ gw a t := by
              unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [ht2, ha800]
            have hgw_inv : (gw a t)⁻¹ ≤ 120 * Ps := by
              calc (gw a t)⁻¹ ≤ (Real.exp (-(a / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
                _ = Real.exp (a / 2) := by rw [Real.exp_neg, inv_inv]
                _ ≤ 120 * Ps := hea_hi
            have hgw_eq : gwNu a ν t = gw a t ^ (1 / ν) := by unfold gwNu gw; rw [← Real.exp_mul]; congr 1; ring
            rw [hgw_eq, ← Real.inv_rpow (gw_pos a t).le]
            have h2 := Real.rpow_le_rpow (inv_nonneg.mpr (gw_pos a t).le) hgw_inv (by positivity : 0 ≤ 1 / ν)
            rw [Real.mul_rpow (by norm_num) hPs0.le] at h2
            have h120 : (120 : ℝ) ^ (1 / ν) ≤ 120 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
            rw [show (120 : ℝ) ^ (2 : ℝ) = 120 ^ 2 by norm_num] at h120
            exact h2.trans (mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hPs0.le _))
          have hint_le : ∫ t in x..ζ, (gwNu a ν t)⁻¹ ≤ 120 ^ 2 * Ps ^ (1 / ν) := by
            have hmono := intervalIntegral.integral_mono_on hxζ
              (((by unfold gwNu; fun_prop : Continuous (gwNu a ν)).inv₀ fun t => (Real.exp_pos _).ne').intervalIntegrable _ _)
              (intervalIntegrable_const (μ := volume)) hgwNu_inv
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            exact hmono.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hx, hζ_le1]))
          have hμPs : μ * Ps ^ (1 / ν) ≤ 10 ^ 5 * a ^ 6 := by
            have hcancel : Ps ^ (-(1 / ν)) * Ps ^ (1 / ν) = 1 := by rw [← Real.rpow_add hPs0]; simp
            calc μ * Ps ^ (1 / ν) ≤ (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) * Ps ^ (1 / ν) :=
                  mul_le_mul_of_nonneg_right hDir.hμ.2 (Real.rpow_nonneg hPs0.le _)
              _ = 10 ^ 5 * a ^ 6 * (Ps ^ (-(1 / ν)) * Ps ^ (1 / ν)) := by ring
              _ = 10 ^ 5 * a ^ 6 := by rw [hcancel, mul_one]
          have hu_bd : |u x| ≤ (1 + 120 ^ 2 * 10 ^ 5 * a ^ 6) * Nn.eval a * P * Δ := by
            have hterm : Nn.eval a * μ * P * Δ * ∫ t in x..ζ, (gwNu a ν t)⁻¹ ≤
                120 ^ 2 * 10 ^ 5 * a ^ 6 * Nn.eval a * P * Δ := by
              have hNn0 := Nn.eval_nonneg ha0.le
              calc Nn.eval a * μ * P * Δ * ∫ t in x..ζ, (gwNu a ν t)⁻¹
                  ≤ Nn.eval a * μ * P * Δ * (120 ^ 2 * Ps ^ (1 / ν)) :=
                    mul_le_mul_of_nonneg_left hint_le (by positivity)
                _ = 120 ^ 2 * (μ * Ps ^ (1 / ν)) * Nn.eval a * P * Δ := by ring
                _ ≤ 120 ^ 2 * (10 ^ 5 * a ^ 6) * Nn.eval a * P * Δ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμPs (by positivity)) hNn0)
                        hP0.le)
                      hΔ0
                _ = 120 ^ 2 * 10 ^ 5 * a ^ 6 * Nn.eval a * P * Δ := by ring
            have huζP : |u ζ| ≤ Nn.eval a * P * Δ := by
              have := mul_le_mul_of_nonneg_left hP1 (Nn.eval_nonneg ha0.le)
              have := mul_le_mul_of_nonneg_right this hΔ0
              linarith only [huζ, this]
            linarith only [hu_int, huζP, hterm]
          have hcoef : (1 + 120 ^ 2 * 10 ^ 5 * a ^ 6) * Nn.eval a + Nn.eval a * (Nn.eval a + 1) ≤ P_pt.eval a := by
            simp only [P_pt, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, PosPoly.eval_const]
            have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 6
            have h16 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha0])
            have h1 : 1 + 120 ^ 2 * 10 ^ 5 * a ^ 6 ≤ (120 ^ 2 * 10 ^ 5 + 2) * (1 + a) ^ 6 := by
              nlinarith only [ha6, h16]
            have h2 := mul_le_mul_of_nonneg_right h1 (Nn.eval_nonneg ha0.le)
            have h3 : 0 ≤ (Nn.eval a + 2) * Nδ.eval a + (1000 * Cstar + 1) := by
              have := Nn.eval_nonneg ha0.le; have := Nδ.eval_nonneg ha0.le; positivity
            linarith only [h2, h3]
          calc |u x| + |v x| ≤ ((1 + 120 ^ 2 * 10 ^ 5 * a ^ 6) * Nn.eval a + Nn.eval a * (Nn.eval a + 1)) * P * Δ := by
                linarith only [hu_bd, hv_bd]
            _ ≤ P_pt.eval a * P * Δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP0.le) hΔ0
            _ ≤ P_pt.eval a * P * Δ * (1 + x) ^ 2 :=
                le_mul_of_one_le_right (mul_nonneg (mul_nonneg (P_pt.eval_nonneg ha0.le) hP0.le) hΔ0) h1x2
        · rcases le_or_gt x bh with hxbh | hxbh
          · -- Strip region `[ζ, bh]`
            have hs_bd := (hN2 x ⟨hxζ.le, hxbh⟩).1
            have hcoef : Nn.eval a ≤ P_pt.eval a := by
              simp only [P_pt, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, PosPoly.eval_const]
              have h16 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha0])
              have h1 : Nn.eval a ≤ (120 ^ 2 * 10 ^ 5 + 2) * (1 + a) ^ 6 * Nn.eval a := by
                nlinarith only [h16, Nn.eval_nonneg ha0.le]
              have h2 : 0 ≤ Nn.eval a * (Nn.eval a + 1) + ((Nn.eval a + 2) * Nδ.eval a + (1000 * Cstar + 1)) := by
                have := Nn.eval_nonneg ha0.le; have := Nδ.eval_nonneg ha0.le; positivity
              linarith only [h1, h2]
            have hP_ge : Nn.eval a * Δ ≤ P_pt.eval a * P * Δ := by
              have := mul_le_mul hcoef hP1 zero_le_one (P_pt.eval_nonneg ha0.le)
              have := mul_le_mul_of_nonneg_right this hΔ0
              linarith only [this]
            exact (hs_bd.trans hP_ge).trans
              (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (P_pt.eval_nonneg ha0.le) hP0.le) hΔ0) h1x2)
          · -- Hot region `[bh, 2 Ξ]`
            obtain ⟨hF0, hF_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x ⟨hxbh.le, hfar⟩
            -- Lower bound `profEvalE ν β x ≥ P^2 / (1000 * (1 + x)^2)` from `hDir.hH3i / hH3ii`
            have hEx_lo : P ^ 2 / (1000 * (1 + x) ^ 2) ≤ profEvalE ν β x := by
              have hE_eq : profEvalE ν β x = D.prof.E x := by rw [profEvalE_eq_profE hx, D.hE_eq]
              rw [hE_eq]
              rcases le_or_gt x 2 with hx2 | hx2
              · have hη20 : 20 ≤ innerC0 + Ps * (x - 1) := by
                  have hx_bh : (C.Kh * Real.log P - innerC0) / P ≤ x - 1 := by
                    have h := hxbh.le; unfold bh cutPoint at h; linarith only [h]
                  have h1 : Ps * ((C.Kh * Real.log P - innerC0) / P) ≤ Ps * (x - 1) :=
                    mul_le_mul_of_nonneg_left hx_bh hPs0.le
                  have h2 : 19 / 20 * (C.Kh * Real.log P - innerC0) ≤ Ps * ((C.Kh * Real.log P - innerC0) / P) := by
                    have hKh2 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
                    have ha400 : 400 + 20 * |innerC0| ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_ge
                    have hnn : 0 ≤ C.Kh * Real.log P - innerC0 := by
                      have hc := innerC0_bounds; nlinarith only [hKh2, hlogP_lo, ha400, hc.2, abs_nonneg innerC0]
                    have h19 : 19 / 20 ≤ Ps / P := by rw [le_div_iff₀ hP0]; linarith only [hPs_lo]
                    calc 19 / 20 * (C.Kh * Real.log P - innerC0)
                        ≤ (Ps / P) * (C.Kh * Real.log P - innerC0) := mul_le_mul_of_nonneg_right h19 hnn
                      _ = Ps * ((C.Kh * Real.log P - innerC0) / P) := by ring
                  have hKh2 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
                  have ha400 : 400 + 20 * |innerC0| ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_ge
                  have hc := innerC0_bounds
                  nlinarith only [h1, h2, hKh2, hlogP_lo, ha400, hc.1, hc.2, abs_nonneg innerC0]
                have h3i := hDir.hH3i x hη20 hx2
                have hf_pos := (hDir.henv x hx).1
                have hE0 := (hDir.hE x hx).1
                have h1mf : 1 - asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 1 := by linarith only [hf_pos]
                have hstep : 1 / 400 ≤ D.prof.E x / (ν * Ps ^ 2) := by
                  have hmul := mul_le_mul_of_nonneg_left h1mf (div_nonneg hE0 (by positivity : 0 ≤ ν * Ps ^ 2))
                  linarith only [h3i, hmul]
                have hE_Ps : ν * Ps ^ 2 / 400 ≤ D.prof.E x := by
                  have := (le_div_iff₀ (by positivity : 0 < ν * Ps ^ 2)).mp hstep; linarith only [this]
                have hP_Ps : (19 / 20 * P) ^ 2 ≤ Ps ^ 2 := pow_le_pow_left₀ (by positivity) hPs_lo 2
                have h1000 : P ^ 2 / (1000 * (1 + x) ^ 2) ≤ P ^ 2 / 1000 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith only [h1x2])
                have hnu_ge : (1 / 2 : ℝ) * (19 / 20 * P) ^ 2 / 400 ≤ ν * Ps ^ 2 / 400 := by
                  have h1 : (1 / 2 : ℝ) * (19 / 20 * P) ^ 2 ≤ ν * Ps ^ 2 :=
                    mul_le_mul hν1 hP_Ps (sq_nonneg _) (by positivity)
                  linarith only [h1]
                nlinarith only [h1000, hnu_ge, hE_Ps, sq_nonneg P]
              · have h3ii := (hDir.hH3ii x hx2.le).1
                have hP_Ps : (19 / 20 * P) ^ 2 ≤ Ps ^ 2 := pow_le_pow_left₀ (by positivity) hPs_lo 2
                have hnum : P ^ 2 / 1000 ≤ Ps ^ 2 / 400 := by nlinarith only [hP_Ps, sq_nonneg P]
                calc P ^ 2 / (1000 * (1 + x) ^ 2) = (P ^ 2 / 1000) / (1 + x) ^ 2 := by rw [div_div]
                  _ ≤ (Ps ^ 2 / 400) / (1 + x) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
                  _ = Ps ^ 2 / (400 * (1 + x) ^ 2) := by rw [div_div]
                  _ ≤ D.prof.E x := h3ii
            -- Show `-B ≤ ys.yh ν x`, hence `0 ≤ lawQB ρ B (ys.yh ν x)`, hence `E0 ≥ P^2 / (1000 * (1 + x)^2)`
            have hyh_ge : -B ≤ ys.yh ν x := by
              have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
              have hlogE : Real.log (P ^ 2 / (1000 * (1 + x) ^ 2)) ≤ profW ν β x := by
                have := Real.log_le_log (by positivity) hEx_lo
                rwa [profEvalE, Real.log_exp] at this
              have hlogE_exp : Real.log (P ^ 2 / (1000 * (1 + x) ^ 2)) =
                  2 * Real.log P - Real.log 1000 - 2 * Real.log (1 + x) := by
                rw [Real.log_div (sq_pos_of_pos hP0).ne' (by positivity),
                  Real.log_mul (by norm_num) (by positivity),
                  Real.log_pow, Real.log_pow]; push_cast; ring
              rw [hlogE_exp] at hlogE
              have h1x_le : 1 + x ≤ 3 * C.R / ys.lam ρ := by
                have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
                have h1 : 1 ≤ C.R / ys.lam ρ := (one_le_div hlam0).mpr hlam_le_R
                unfold ChartState.Xi at hfar
                have he : 3 * C.R / ys.lam ρ = C.R / ys.lam ρ + 2 * (C.R / ys.lam ρ) := by ring
                linarith only [h1, hfar, he]
              have hlog1x : Real.log (1 + x) ≤ Real.log (3 * C.R) - ((calW β - B) / 2 + y.h s) := by
                have h1 := Real.log_le_log (by linarith only [hx]) h1x_le
                unfold ChartState.lam at h1
                rw [Real.log_div (by have := C.hR_pos; positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
                exact h1
              have hP_R : 100 * C.R ≤ P := by
                have hβR : 100 * (C.R + 1) ≤ β := by
                  have hB1R : 100 * (C.R + 1) + 4 * |Real.log C.R| + 200 ≤ β :=
                    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) b_B1
                  have hlR0 : 0 ≤ |Real.log C.R| := abs_nonneg _
                  linarith only [hB1R, hlR0]
                linarith only [hβR, hP_ge_β]
              have hlogP_R : Real.log 1000 + 2 * Real.log (3 * C.R) ≤ 2 * Real.log P := by
                have h3R : 0 < 3 * C.R := mul_pos (by norm_num) C.hR_pos
                have hsq0 : 0 < 1000 * (3 * C.R) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos h3R)
                have hsq : 1000 * (3 * C.R) ^ 2 ≤ P ^ 2 := by nlinarith only [hP_R, C.hR_pos]
                have h1 := Real.log_le_log hsq0 hsq
                rw [Real.log_mul (by norm_num) (sq_pos_of_pos h3R).ne', Real.log_pow, Real.log_pow] at h1
                push_cast at h1; exact h1
              unfold ChartState.yh ChartState.Wh
              change -B ≤ profW ν β x - (calW β + 2 * y.h s)
              linarith only [hlogE, hlog1x, hlogP_R]
            have hQB_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
              apply lawQB_nonneg_of_ge_neg_rho_mul hρ2 hB_pos
              have : B ≤ (ρ : ℝ) * B := le_mul_of_one_le_left hB_pos.le (by linarith only [hρ_gt1])
              linarith only [hyh_ge, this]
            set E0 := profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x))
            have hE0_lo : P ^ 2 / (1000 * (1 + x) ^ 2) ≤ E0 :=
              hEx_lo.trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hQB_nn))
            have hE0_inv : E0⁻¹ ≤ 1000 * (1 + x) ^ 2 / P ^ 2 := by
              have h1 := inv_anti₀ (by positivity : 0 < P ^ 2 / (1000 * (1 + x) ^ 2)) hE0_lo
              rwa [inv_div] at h1
            have hPJf : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hJf, C.hH])
            have hbhx : √(bh / x) ≤ 1 := by
              rw [Real.sqrt_le_one, div_le_one (lt_of_lt_of_le (by linarith only [hbh_ge1]) hxbh.le)]
              exact hxbh.le
            set Fbar := Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)
            have hFbar_le : Fbar ≤ 1000 * Cstar * P * Δ * (1 + x) ^ 2 := by
              have h1 : Fbar ≤ Cstar * Δ * 1 * (1000 * (1 + x) ^ 2 / P ^ 2) * 1 := by
                have haδ : Cstar * a * δ ^ 2 ≤ Cstar * Δ := by
                  have := mul_le_mul_of_nonneg_left haδ2_le_Δ hCstar.le; linarith only [this]
                have hstep1 : Cstar * a * δ ^ 2 * P ^ (-C.Jf) ≤ Cstar * Δ * 1 :=
                  mul_le_mul haδ hPJf (Real.rpow_nonneg hP0.le _) (by positivity)
                have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
                have hstep2 : Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ ≤
                    Cstar * Δ * 1 * (1000 * (1 + x) ^ 2 / P ^ 2) :=
                  mul_le_mul hstep1 hE0_inv (inv_nonneg.mpr hE0_pos.le) (by positivity)
                exact mul_le_mul hstep2 hbhx (Real.sqrt_nonneg _) (by positivity)
              have hPinv : 1 / P ^ 2 ≤ P := by
                rw [div_le_iff₀ (sq_pos_of_pos hP0)]; nlinarith only [hP1]
              have h1' : Fbar ≤ (1000 * Cstar * Δ * (1 + x) ^ 2) * (1 / P ^ 2) := by
                have he : Cstar * Δ * 1 * (1000 * (1 + x) ^ 2 / P ^ 2) * 1 =
                    (1000 * Cstar * Δ * (1 + x) ^ 2) * (1 / P ^ 2) := by ring
                linarith only [h1, he]
              calc Fbar ≤ (1000 * Cstar * Δ * (1 + x) ^ 2) * (1 / P ^ 2) := h1'
                _ ≤ (1000 * Cstar * Δ * (1 + x) ^ 2) * P := mul_le_mul_of_nonneg_left hPinv (by positivity)
                _ = 1000 * Cstar * P * Δ * (1 + x) ^ 2 := by ring
            have hu_bd : |u x| ≤ 1000 * Cstar * P * Δ * (1 + x) ^ 2 := by
              have hu_eq : u x = ys.fullFuel ν ρ F x - profF ν β x := rfl
              have hf0 : 0 ≤ profF ν β x := by
                unfold profF; rw [abs_of_nonneg hx]; exact (F_asm.fpos x hx).le
              have hF_le' : ys.fullFuel ν ρ F x ≤ Fbar := hF_le
              have hf_le' : profF ν β x ≤ Fbar := hf_le
              rw [hu_eq]
              have habs : |ys.fullFuel ν ρ F x - profF ν β x| ≤ Fbar :=
                abs_le.mpr ⟨by linarith only [hF0, hf_le'], by linarith only [hF_le', hf0]⟩
              exact habs.trans hFbar_le
            have hv_bd : |v x| ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ * (1 + x) ^ 2 := by
              have hsq : √(x / bh) ≤ (1 + x) ^ 2 := by
                have h1 : x / bh ≤ (1 + x) ^ 4 := by
                  have hdiv : x / bh ≤ x := div_le_self hx hbh_ge1
                  have h4 : x ≤ (1 + x) ^ 4 := (by linarith only [hx] : x ≤ 1 + x).trans (le_self_pow₀ (by linarith only [hx]) (by norm_num))
                  exact hdiv.trans h4
                calc √(x / bh) ≤ √((1 + x) ^ 4) := Real.sqrt_le_sqrt h1
                  _ = √(((1 + x) ^ 2) ^ 2) := by ring_nf
                  _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
              have hNn0 := Nn.eval_nonneg ha0.le
              have hNδ0 := Nδ.eval_nonneg ha0.le
              have hlo : -((Nn.eval a + 2) * Nδ.eval a * P * Δ * (1 + x) ^ 2) ≤ v x := by
                have h1 : Nn.eval a * δ * √(x / bh) ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ * (1 + x) ^ 2 := by
                  have hnn : Nn.eval a * δ ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ := by
                    have h1' : Nn.eval a * Nδ.eval a ≤ (Nn.eval a + 2) * Nδ.eval a * P := by
                      have hP1' : Nn.eval a * Nδ.eval a ≤ Nn.eval a * Nδ.eval a * P :=
                        le_mul_of_one_le_right (mul_nonneg hNn0 hNδ0) hP1
                      nlinarith only [hP1', hP0, hNn0, hNδ0]
                    simp only [δ]; nlinarith only [h1', hΔ0]
                  exact mul_le_mul hnn hsq (Real.sqrt_nonneg _) (by positivity)
                have hv_lo' : -(Nn.eval a * δ * √(x / bh)) ≤ v x := hv_lo
                linarith only [hv_lo', h1]
              have hhi : v x ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ * (1 + x) ^ 2 := by
                have h1 : 2 * δ ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ * (1 + x) ^ 2 := by
                  have h2 : 2 * Nδ.eval a ≤ (Nn.eval a + 2) * Nδ.eval a * P := by
                    have hP1' : 2 * Nδ.eval a ≤ 2 * Nδ.eval a * P := le_mul_of_one_le_right (by positivity) hP1
                    have hnn2 : 0 ≤ Nn.eval a * Nδ.eval a * P := by positivity
                    linarith only [hP1', hnn2]
                  have h3 : 2 * δ ≤ (Nn.eval a + 2) * Nδ.eval a * P * Δ := by
                    simp only [δ]; nlinarith only [h2, hΔ0]
                  exact h3.trans (le_mul_of_one_le_right (by positivity) h1x2)
                exact hv_hi.trans h1
              exact abs_le.mpr ⟨hlo, hhi⟩
            have hcoef : 1000 * Cstar + (Nn.eval a + 2) * Nδ.eval a ≤ P_pt.eval a := by
              simp only [P_pt, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, PosPoly.eval_const]
              have : 0 ≤ (120 ^ 2 * 10 ^ 5 + 2) * (1 + a) ^ 6 * Nn.eval a + Nn.eval a * (Nn.eval a + 1) := by
                have := Nn.eval_nonneg ha0.le; positivity
              linarith only [this]
            calc |u x| + |v x| ≤ (1000 * Cstar + (Nn.eval a + 2) * Nδ.eval a) * P * Δ * (1 + x) ^ 2 := by
                  linarith only [hu_bd, hv_bd]
              _ ≤ P_pt.eval a * P * Δ * (1 + x) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP0.le) hΔ0) (sq_nonneg _)
    -- Step 2: `x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ P_x2.eval a * P * Δ`
    have hPpt0 := P_pt.eval_nonneg ha0.le
    have hxt := xTildeNorm_sq_add_le_of_envelope (a := a) (M := P_pt.eval a * P * Δ) (r := 2)
      (by linarith only [ha800]) (by positivity) (by norm_num)
      hVu_cont.aestronglyMeasurable hVv_cont.aestronglyMeasurable
      (fun x hx => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hpt_VuVv x hx)
    obtain ⟨hIu_half, hIv_half, hxt_bd, _⟩ := hxt
    have hx2_le_xt : x2Norm a Vu Vv ≤ √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) := by
      have hIu_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Vu x ^ 2 * gwHalf a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hIv_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Vv x ^ 2 * gwHalf a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hsum_half : IntegrableOn (fun x => (Vu x ^ 2 + Vv x ^ 2) * gwHalf a x) (Ioi 0) :=
        (hIu_half.add hIv_half).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hsum_gw : IntegrableOn (fun x => (Vu x ^ 2 + Vv x ^ 2) * gw a x) (Ioi 0) :=
        hsum_half.mono' (((hVu_cont.pow 2).add (hVv_cont.pow 2)).mul (continuous_gw a)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
            exact mul_le_mul_of_nonneg_left (gw_le_gwHalf ha0.le x) (by positivity)))
      unfold x2Norm xTildeNorm
      rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn, ← integral_add hIu_half hIv_half]
      apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on hsum_gw (hIu_half.add hIv_half) measurableSet_Ioi fun x _ => ?_
      have hle := mul_le_mul_of_nonneg_left (gw_le_gwHalf ha0.le x) (by positivity : 0 ≤ Vu x ^ 2 + Vv x ^ 2)
      linarith only [hle]
    have hx2_tot : x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ P_x2.eval a * P * Δ := by
      change √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ P_pt.eval a * P * Δ * M4 at hxt_bd
      have h1 : x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤
          2 * (P_pt.eval a * P * Δ * M4) := by linarith only [hx2_le_xt, hxt_bd]
      refine h1.trans ?_
      simp only [P_x2, PosPoly.eval_smulPos]
      have hnn : 0 ≤ P_pt.eval a * P * Δ := by positivity
      nlinarith only [hM40, hnn]
    -- Step 3: Modal budget `|modeQ .weak| + |modeQ .amp| ≤ P_mode.eval a * P * Δ`
    have hVu_lp : MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) :=
      memLp_of_envelope (M := P_pt.eval a * P * Δ) (by linarith only [ha800]) (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        hVu_cont.aestronglyMeasurable (fun x hx => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (by linarith only [abs_nonneg (Vv x)]) (hpt_VuVv x hx))
    have hVv_lp : MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) :=
      memLp_of_envelope (M := P_pt.eval a * P * Δ) (by linarith only [ha800]) (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        hVv_cont.aestronglyMeasurable (fun x hx => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (by linarith only [abs_nonneg (Vu x)]) (hpt_VuVv x hx))
    obtain ⟨hFaU_lp, hFaV_lp, _⟩ := refColAt_eq_steady D.ha hSteady rfl
    have hmode_i : ∀ i ∈ centralModes,
        |ys.modeQ PF ρ χ F T hβm i| ≤
          (max Kw KN * (a + 1) ^ 19 * P_x2.eval a + K_pin * (a + 1) ^ 20 * Ng.eval a) * P * Δ := by
      intro i hi
      have hq_eq : ys.modeQ PF ρ χ F T hβm i =
          S.psiFn i Vu Vv + ys.b * (S.psi i (refColAt ν β a)).re := by
        unfold ChartState.modeQ FiveModeData.psiFn ChartState.augUu ChartState.augUv
        change ((S.psi i) (R10.toLpOU a (fun x => ((Vu x + ys.b * refFaU ν β x : ℝ) : ℂ)),
          R10.toLpOU a (fun x => ((Vv x + ys.b * refFaV ν β x : ℝ) : ℂ)))).re = _
        rw [toLpOU_add_smul ys.b hVu_lp hFaU_lp, toLpOU_add_smul ys.b hVv_lp hFaV_lp]
        have hpair : (R10.toLpOU a (fun x => (Vu x : ℂ)) + (ys.b : ℂ) • R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
            R10.toLpOU a (fun x => (Vv x : ℂ)) + (ys.b : ℂ) • R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) =
            (R10.toLpOU a (fun x => (Vu x : ℂ)), R10.toLpOU a (fun x => (Vv x : ℂ))) +
            (ys.b : ℂ) • refColAt ν β a := rfl
        rw [hpair, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hq_eq]
      have hpsi_n : ‖S.psi i‖ ≤ max Kw KN * (a + 1) ^ 19 := by
        simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have hp : (a + 1) ^ 18 ≤ (a + 1) ^ 19 := pow_le_pow_right₀ ha1 (by norm_num)
          exact hψwk_n.trans (mul_le_mul (le_max_left _ _) hp (by positivity) (by positivity))
        · exact hψamp_n.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hx2_le : x2Norm a Vu Vv ≤ P_x2.eval a * P * Δ := by
        linarith only [hx2_tot, Real.sqrt_nonneg (xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2)]
      have hterm1 : |S.psiFn i Vu Vv| ≤ max Kw KN * (a + 1) ^ 19 * (P_x2.eval a * P * Δ) := by
        have hV_n := norm_prod_toLpOU_le_x2Norm hVu_lp hVv_lp
        have h1 : |S.psiFn i Vu Vv| ≤ ‖S.psi i‖ * x2Norm a Vu Vv :=
          (Complex.abs_re_le_norm _).trans (((S.psi i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hV_n (norm_nonneg _)))
        exact h1.trans (mul_le_mul hpsi_n hx2_le (x2Norm_nonneg _ _ _) (by positivity))
      have hb_le : |ys.b| ≤ Ng.eval a * Δ := by
        linarith only [hgauge_bhc, abs_nonneg (y.h s), abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
      have hFa_i := (hS_psi_row i hi).2
      have hterm2 : |ys.b * (S.psi i (refColAt ν β a)).re| ≤ K_pin * (a + 1) ^ 20 * Ng.eval a * P * Δ := by
        rw [abs_mul]
        have hre := (Complex.abs_re_le_norm _).trans hFa_i
        have hμP : K_pin * (a + 1) ^ 20 * μ * P ≤ K_pin * (a + 1) ^ 20 * P := by
          have := mul_le_mul_of_nonneg_left hμ1 (by positivity : 0 ≤ K_pin * (a + 1) ^ 20)
          have := mul_le_mul_of_nonneg_right this hP0.le
          linarith only [this]
        have hNg0 := Ng.eval_nonneg ha0.le
        calc |ys.b| * |(S.psi i (refColAt ν β a)).re|
            ≤ (Ng.eval a * Δ) * (K_pin * (a + 1) ^ 20 * P) :=
              mul_le_mul hb_le (hre.trans hμP) (abs_nonneg _) (by positivity)
          _ = K_pin * (a + 1) ^ 20 * Ng.eval a * P * Δ := by ring
      calc |S.psiFn i Vu Vv + ys.b * (S.psi i (refColAt ν β a)).re|
          ≤ |S.psiFn i Vu Vv| + |ys.b * (S.psi i (refColAt ν β a)).re| := abs_add_le _ _
        _ ≤ _ := by linarith only [hterm1, hterm2]
    have hmode_tot : |ys.modeQ PF ρ χ F T hβm .weak| + |ys.modeQ PF ρ χ F T hβm .amp| ≤
        P_mode.eval a * P * Δ := by
      have hw := hmode_i .weak (by simp [centralModes])
      have ha' := hmode_i .amp (by simp [centralModes])
      have hsum : 2 * (max Kw KN * (a + 1) ^ 19 * P_x2.eval a + K_pin * (a + 1) ^ 20 * Ng.eval a) ≤
          P_mode.eval a := by
        simp only [P_mode, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
        rw [add_comm 1 a]
        have h1 : 0 ≤ (a + 1) ^ 19 * P_x2.eval a := mul_nonneg (by positivity) (P_x2.eval_nonneg ha0.le)
        have h2 : 0 ≤ (a + 1) ^ 20 * Ng.eval a := mul_nonneg (by positivity) (Ng.eval_nonneg ha0.le)
        nlinarith only [h1, h2]
      calc |ys.modeQ PF ρ χ F T hβm .weak| + |ys.modeQ PF ρ χ F T hβm .amp|
          ≤ 2 * (max Kw KN * (a + 1) ^ 19 * P_x2.eval a + K_pin * (a + 1) ^ 20 * Ng.eval a) * P * Δ := by
            linarith only [hw, ha']
        _ ≤ P_mode.eval a * P * Δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hP0.le) hΔ0
    -- Upgrade all three from `P_pt, P_x2, P_mode` to `N_tot`
    have hle1 : P_pt.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [P_x2.eval_nonneg ha0.le, P_mode.eval_nonneg ha0.le]
    have hle2 : P_x2.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [P_pt.eval_nonneg ha0.le, P_mode.eval_nonneg ha0.le]
    have hle3 : P_mode.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [P_pt.eval_nonneg ha0.le, P_x2.eval_nonneg ha0.le]
    exact ⟨fun x hx => (hpt_VuVv x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle1 hP0.le) hΔ0) (sq_nonneg _)),
      hx2_tot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 hP0.le) hΔ0),
      hmode_tot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle3 hP0.le) hΔ0)⟩
  · -- Vacuous case `ρ < 2`: `ChartCtx` already implies `2 ≤ ρ`!
    refine ⟨PosPoly.const 1 one_pos, βmin, le_rfl, fun F₀ T₀ F T τmax y s₀ s₁ hctx => ?_⟩
    exact absurd (two_le_rho_of_chartCtx hctx) hρ2


/-! ### Part 3: #16 Theorem `filteredprepv6:theorem` (paper line 24679) -/

/-- Repaired statement of **#16 Theorem `filteredprepv6:theorem`** (paper line 24679):
adds `pExp ρ < ν⁻¹` (required by `rawprepv5_theorem_statement'`) and `22 + 220 * (C.H + 10) ≤ C.Kin`
(from `#13 Lemma filteredprepv6:pinned`). -/
def filteredprepv6_theorem_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  pExp ρ < ν⁻¹ → 22 + 220 * (C.H + 10) ≤ C.Kin → filteredprepv6_theorem_statement' PF ρ C χ

/-- Helper: `√(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) = x2Norm (a / 2) u v` when square-integrable
against `gwHalf a`. -/
private lemma sqrt_xTildeNorm_sq_add_eq {a : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0)) :
    √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) = x2Norm (a / 2) u v := by
  have hIu : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hIv : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  unfold xTildeNorm x2Norm
  rw [Real.sq_sqrt hIu, Real.sq_sqrt hIv, ← integral_add hu hv]
  exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw]; ring)

/-- Helper: integrability of `(1 + x)^k * |u x| * gw b x` and `((1 + x)^k * u x)^2 * gw b x` from a
polynomial envelope `|u x| ≤ M * (1 + x)^r` and `b ≥ 1`. -/
private lemma integrableOn_poly_sq_of_envelope {b M : ℝ} {r k : ℕ} (hb : 1 ≤ b) (_hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hpt : ∀ x ≥ 0, |u x| ≤ M * (1 + x) ^ r) :
    IntegrableOn (fun x => ((1 + x) ^ k * u x) ^ 2 * gw b x) (Ioi 0) := by
  have hdom_int : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ (2 * k + 2 * r) * gw 1 x)) (Ioi 0) := by
    let n : ℕ := 2 * k + 2 * r
    have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
    exact (h.congr_fun (fun x _ => by dsimp only [n]; rw [Real.rpow_natCast]) measurableSet_Ioi).const_mul (M ^ 2)
  refine hdom_int.mono'
    ((((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k).aestronglyMeasurable.mul hu).pow 2).mul
      (continuous_gw b).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
  have hgw : gw b x ≤ gw 1 x := by
    unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, hb]
  have hu2 : u x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * r) := by
    rw [← sq_abs (u x)]
    calc |u x| ^ 2 ≤ (M * (1 + x) ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hpt x hx0) 2
      _ = M ^ 2 * (1 + x) ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  have heq : ((1 + x) ^ k * u x) ^ 2 = (1 + x) ^ (2 * k) * u x ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  rw [heq]
  calc (1 + x) ^ (2 * k) * u x ^ 2 * gw b x
      ≤ (1 + x) ^ (2 * k) * (M ^ 2 * (1 + x) ^ (2 * r)) * gw 1 x :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by positivity)) hgw (gw_pos b x).le (by positivity)
    _ = M ^ 2 * ((1 + x) ^ (2 * k + 2 * r) * gw 1 x) := by rw [pow_add]; ring

/-- Differentiability on `(0, ∞)` and continuity on `[0, ∞)` of pinned central columns `S.chiU/V i`. -/
private lemma fiveMode_chi_diff_cont {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {β : ℝ} (hβm : βmin ≤ β)
    (hSteady : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF'_c : Continuous (profF' ν β)) (hprofW'_c : Continuous (profW' ν β)) :
    let S := PF.five β hβm
    (∀ i : ModeIdx, ∀ x > 0,
      DifferentiableAt ℝ (S.chiU i) x ∧ DifferentiableAt ℝ (S.chiV i) x ∧
      DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x) ∧
    (∀ i : ModeIdx, ContinuousOn (S.chiU i) (Ici 0) ∧ ContinuousOn (S.chiV i) (Ici 0)) := by
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  constructor
  · intro i x hx
    obtain ⟨hdU, _, hdV, _, _, _⟩ := refFa_linOpPt_eq hν0 hSteady x
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).1, hmem.1⟩
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).2, hmem.2⟩
    have hd_p1 : DifferentiableAt ℝ (S.phiU i) x := by
      have h1 : HasDerivAt (fun t => (ouRep D.ha w1 t).re) (ouRepD D.ha w1 x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w1).2.2.1 x hx)
      have hev : S.phiU i =ᶠ[𝓝 x] fun t => (ouRep D.ha w1 t).re := by
        filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiU; rw [abs_of_pos ht]
      exact (h1.congr_of_eventuallyEq hev).differentiableAt
    have hd_p2 : DifferentiableAt ℝ (S.phiV i) x := by
      have h1 : HasDerivAt (fun t => (ouRep D.ha w2 t).re) (ouRepD D.ha w2 x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w2).2.2.1 x hx)
      have hev : S.phiV i =ᶠ[𝓝 x] fun t => (ouRep D.ha w2 t).re := by
        filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiV; rw [abs_of_pos ht]
      exact (h1.congr_of_eventuallyEq hev).differentiableAt
    exact ⟨hd_p1.sub (hdU.differentiableAt.const_mul _), hd_p2.sub (hdV.differentiableAt.const_mul _),
      hdU.differentiableAt, hdV.differentiableAt⟩
  · intro i
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).1, hmem.1⟩
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).2, hmem.2⟩
    have hpU : ContinuousOn (S.phiU i) (Ici 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w1)).1).congr
        fun x hx => by unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; rfl
    have hpV : ContinuousOn (S.phiV i) (Ici 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1).congr
        fun x hx => by unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; rfl
    have hFaU_c : Continuous (refFaU ν β) := (continuous_id.mul hprofF'_c).neg
    have hFaV_c : Continuous (refFaV ν β) := (continuous_id.mul hprofW'_c).neg.sub continuous_const
    exact ⟨hpU.sub (continuousOn_const.mul hFaU_c.continuousOn), hpV.sub (continuousOn_const.mul hFaV_c.continuousOn)⟩

/-- Helper: integrability of `(f1 + f2)^2 * gw b` from integrability of `f1^2 * gw b` and `f2^2 * gw b`. -/
private lemma integrableOn_add_sq_gw {b : ℝ} {f1 f2 : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => f1 x ^ 2 * gw b x) (Ioi 0))
    (h2 : IntegrableOn (fun x => f2 x ^ 2 * gw b x) (Ioi 0))
    (m1 : AEStronglyMeasurable f1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable f2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x => (f1 x + f2 x) ^ 2 * gw b x) (Ioi 0) :=
  ((h1.add h2).const_mul 2).mono' (((m1.add m2).pow 2).mul (continuous_gw b).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
      simp only [Pi.add_apply]
      have hsq : (f1 x + f2 x) ^ 2 ≤ 2 * (f1 x ^ 2 + f2 x ^ 2) := by nlinarith [sq_nonneg (f1 x - f2 x)]
      have := mul_le_mul_of_nonneg_right hsq (gw_pos b x).le; linarith only [this]))

/-- Helper: integrability of `(c * f)^2 * gw b` from integrability of `f^2 * gw b`. -/
private lemma integrableOn_mul_sq_gw {b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2 * gw b x) (Ioi 0)) :
    IntegrableOn (fun x => (c * f x) ^ 2 * gw b x) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi

/-- 4-term triangle inequality for `x2Norm`. -/
private lemma x2Norm_linComb4_le {b c2 c3 c4 : ℝ} {u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (iu1 : IntegrableOn (fun x => u1 x ^ 2 * gw b x) (Ioi 0))
    (iv1 : IntegrableOn (fun x => v1 x ^ 2 * gw b x) (Ioi 0))
    (iu2 : IntegrableOn (fun x => u2 x ^ 2 * gw b x) (Ioi 0))
    (iv2 : IntegrableOn (fun x => v2 x ^ 2 * gw b x) (Ioi 0))
    (iu3 : IntegrableOn (fun x => u3 x ^ 2 * gw b x) (Ioi 0))
    (iv3 : IntegrableOn (fun x => v3 x ^ 2 * gw b x) (Ioi 0))
    (iu4 : IntegrableOn (fun x => u4 x ^ 2 * gw b x) (Ioi 0))
    (iv4 : IntegrableOn (fun x => v4 x ^ 2 * gw b x) (Ioi 0))
    (mu1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (mv1 : AEStronglyMeasurable v1 (volume.restrict (Ioi 0)))
    (mu2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (mv2 : AEStronglyMeasurable v2 (volume.restrict (Ioi 0)))
    (mu3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (mv3 : AEStronglyMeasurable v3 (volume.restrict (Ioi 0)))
    (mu4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0)))
    (mv4 : AEStronglyMeasurable v4 (volume.restrict (Ioi 0))) :
    x2Norm b (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    x2Norm b u1 v1 + |c2| * x2Norm b u2 v2 + |c3| * x2Norm b u3 v3 + |c4| * x2Norm b u4 v4 := by
  have i12u := integrableOn_add_sq_gw iu1 (integrableOn_mul_sq_gw c2 iu2) mu1 (mu2.const_mul c2)
  have i12v := integrableOn_add_sq_gw iv1 (integrableOn_mul_sq_gw c2 iv2) mv1 (mv2.const_mul c2)
  have i123u := integrableOn_add_sq_gw i12u (integrableOn_mul_sq_gw c3 iu3) (mu1.add (mu2.const_mul c2)) (mu3.const_mul c3)
  have i123v := integrableOn_add_sq_gw i12v (integrableOn_mul_sq_gw c3 iv3) (mv1.add (mv2.const_mul c2)) (mv3.const_mul c3)
  have s3 := x2Norm_add_le i123u i123v (integrableOn_mul_sq_gw c4 iu4) (integrableOn_mul_sq_gw c4 iv4)
    ((mu1.add (mu2.const_mul c2)).add (mu3.const_mul c3))
    ((mv1.add (mv2.const_mul c2)).add (mv3.const_mul c3)) (mu4.const_mul c4) (mv4.const_mul c4)
  have s2 := x2Norm_add_le i12u i12v (integrableOn_mul_sq_gw c3 iu3) (integrableOn_mul_sq_gw c3 iv3)
    (mu1.add (mu2.const_mul c2)) (mv1.add (mv2.const_mul c2)) (mu3.const_mul c3) (mv3.const_mul c3)
  have s1 := x2Norm_add_le iu1 iv1 (integrableOn_mul_sq_gw c2 iu2) (integrableOn_mul_sq_gw c2 iv2)
    mu1 mv1 (mu2.const_mul c2) (mv2.const_mul c2)
  rw [x2Norm_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

/-- 4-term triangle inequality for `prepFnNorm` under polynomial `(1 + x)^4` envelopes. -/
private lemma prepFnNorm_linComb4_le {a P H Jsp K c2 c3 c4 M1 M2 M3 M4 : ℝ}
    (hP0 : 0 ≤ P) (hJsp : 4 ≤ Jsp) (hcut : 0 ≤ 1 + (K * Real.log P - innerC0) / P)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4)
    {u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (iu1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0))
    (iv1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0))
    (iu2 : IntegrableOn (fun x => u2 x ^ 2 * gw a x) (Ioi 0))
    (iv2 : IntegrableOn (fun x => v2 x ^ 2 * gw a x) (Ioi 0))
    (iu3 : IntegrableOn (fun x => u3 x ^ 2 * gw a x) (Ioi 0))
    (iv3 : IntegrableOn (fun x => v3 x ^ 2 * gw a x) (Ioi 0))
    (iu4 : IntegrableOn (fun x => u4 x ^ 2 * gw a x) (Ioi 0))
    (iv4 : IntegrableOn (fun x => v4 x ^ 2 * gw a x) (Ioi 0))
    (mu1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (mv1 : AEStronglyMeasurable v1 (volume.restrict (Ioi 0)))
    (mu2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (mv2 : AEStronglyMeasurable v2 (volume.restrict (Ioi 0)))
    (mu3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (mv3 : AEStronglyMeasurable v3 (volume.restrict (Ioi 0)))
    (mu4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0)))
    (mv4 : AEStronglyMeasurable v4 (volume.restrict (Ioi 0)))
    (e1 : ∀ x ≥ 0, |u1 x| + |v1 x| ≤ M1 * (1 + x) ^ 4)
    (e2 : ∀ x ≥ 0, |u2 x| + |v2 x| ≤ M2 * (1 + x) ^ 4)
    (e3 : ∀ x ≥ 0, |u3 x| + |v3 x| ≤ M3 * (1 + x) ^ 4)
    (e4 : ∀ x ≥ 0, |u4 x| + |v4 x| ≤ M4 * (1 + x) ^ 4) :
    prepFnNorm a P H Jsp K (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    prepFnNorm a P H Jsp K u1 v1 + |c2| * prepFnNorm a P H Jsp K u2 v2 +
      |c3| * prepFnNorm a P H Jsp K u3 v3 + |c4| * prepFnNorm a P H Jsp K u4 v4 := by
  have hbdd : ∀ {f1 f2 : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ x ≥ 0, |f1 x| + |f2 x| ≤ M * (1 + x) ^ 4) →
      BddAbove ((fun x => |f1 x| + |f2 x|) '' Icc 0 3) ∧
      BddAbove ((fun x => (1 + x) ^ (-Jsp) * |f1 x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    intro f1 f2 M hM hpt
    refine ⟨⟨M * 4 ^ 4, ?_⟩, ⟨M, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hpt x hx.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 4) hM)
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hcut.trans hx
      have hf1 : |f1 x| ≤ M * (1 + x) ^ 4 := le_trans (by linarith only [abs_nonneg (f2 x)]) (hpt x hx0)
      have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ 4 ≤ 1 := by
        rw [← Real.rpow_natCast (1 + x) 4, ← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by push_cast; linarith only [hJsp])
      calc (1 + x) ^ (-Jsp) * |f1 x| ≤ (1 + x) ^ (-Jsp) * (M * (1 + x) ^ 4) :=
            mul_le_mul_of_nonneg_left hf1 (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = M * ((1 + x) ^ (-Jsp) * (1 + x) ^ 4) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow hM
        _ = M := mul_one _
  have i12u := integrableOn_add_sq_gw iu1 (integrableOn_mul_sq_gw c2 iu2) mu1 (mu2.const_mul c2)
  have i12v := integrableOn_add_sq_gw iv1 (integrableOn_mul_sq_gw c2 iv2) mv1 (mv2.const_mul c2)
  have i123u := integrableOn_add_sq_gw i12u (integrableOn_mul_sq_gw c3 iu3) (mu1.add (mu2.const_mul c2)) (mu3.const_mul c3)
  have i123v := integrableOn_add_sq_gw i12v (integrableOn_mul_sq_gw c3 iv3) (mv1.add (mv2.const_mul c2)) (mv3.const_mul c3)
  have b1 := hbdd (f1 := u1) (f2 := v1) hM1 e1
  have b2 := hbdd (f1 := fun x => c2 * u2 x) (f2 := fun x => c2 * v2 x) (mul_nonneg (abs_nonneg c2) hM2) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2)).trans_eq (by ring)
  have b3 := hbdd (f1 := fun x => c3 * u3 x) (f2 := fun x => c3 * v3 x) (mul_nonneg (abs_nonneg c3) hM3) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e3 x hx) (abs_nonneg c3)).trans_eq (by ring)
  have b4 := hbdd (f1 := fun x => c4 * u4 x) (f2 := fun x => c4 * v4 x) (mul_nonneg (abs_nonneg c4) hM4) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e4 x hx) (abs_nonneg c4)).trans_eq (by ring)
  have b12 := hbdd (f1 := fun x => u1 x + c2 * u2 x) (f2 := fun x => v1 x + c2 * v2 x)
    (add_nonneg hM1 (mul_nonneg (abs_nonneg c2) hM2)) fun x hx => by
    have t1 := abs_add_le (u1 x) (c2 * u2 x); have t2 := abs_add_le (v1 x) (c2 * v2 x)
    rw [abs_mul] at t1 t2
    have := add_le_add (e1 x hx) (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2))
    linarith only [t1, t2, this]
  have b123 := hbdd (f1 := fun x => u1 x + c2 * u2 x + c3 * u3 x) (f2 := fun x => v1 x + c2 * v2 x + c3 * v3 x)
    (add_nonneg (add_nonneg hM1 (mul_nonneg (abs_nonneg c2) hM2)) (mul_nonneg (abs_nonneg c3) hM3)) fun x hx => by
    have t1 := abs_add_le (u1 x + c2 * u2 x) (c3 * u3 x); have t2 := abs_add_le (u1 x) (c2 * u2 x)
    have s1 := abs_add_le (v1 x + c2 * v2 x) (c3 * v3 x); have s2 := abs_add_le (v1 x) (c2 * v2 x)
    rw [abs_mul] at t1 t2 s1 s2
    have := add_le_add (add_le_add (e1 x hx) (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2)))
      (mul_le_mul_of_nonneg_left (e3 x hx) (abs_nonneg c3))
    linarith only [t1, t2, s1, s2, this]
  have s3 := prepFnNorm_add_le (H := H) hP0 i123u i123v (integrableOn_mul_sq_gw c4 iu4) (integrableOn_mul_sq_gw c4 iv4)
    ((mu1.add (mu2.const_mul c2)).add (mu3.const_mul c3))
    ((mv1.add (mv2.const_mul c2)).add (mv3.const_mul c3)) (mu4.const_mul c4) (mv4.const_mul c4)
    b123.1 b4.1 b123.2 b4.2 hcut
  have s2 := prepFnNorm_add_le (H := H) hP0 i12u i12v (integrableOn_mul_sq_gw c3 iu3) (integrableOn_mul_sq_gw c3 iv3)
    (mu1.add (mu2.const_mul c2)) (mv1.add (mv2.const_mul c2)) (mu3.const_mul c3) (mv3.const_mul c3)
    b12.1 b3.1 b12.2 b3.2 hcut
  have s1 := prepFnNorm_add_le (H := H) hP0 iu1 iv1 (integrableOn_mul_sq_gw c2 iu2) (integrableOn_mul_sq_gw c2 iv2)
    mu1 mv1 (mu2.const_mul c2) (mv2.const_mul c2) b1.1 b2.1 b1.2 b2.2 hcut
  rw [prepFnNorm_const_mul hP0] at s1 s2 s3
  linarith only [s1, s2, s3]

/-- 4-term triangle inequality for `y0FnNorm` with continuous components on `Ici 0`. -/
private lemma y0FnNorm_linComb4_le {a P M c2 c3 c4 : ℝ} {E u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (ha0 : 0 < a) (hP0 : 0 < P)
    (cu1 : ContinuousOn u1 (Ici 0)) (cv1 : ContinuousOn v1 (Ici 0))
    (cu2 : ContinuousOn u2 (Ici 0)) (cv2 : ContinuousOn v2 (Ici 0))
    (cu3 : ContinuousOn u3 (Ici 0)) (cv3 : ContinuousOn v3 (Ici 0))
    (cu4 : ContinuousOn u4 (Ici 0)) (cv4 : ContinuousOn v4 (Ici 0))
    (ie1 : IntegrableOn (fun x => (√(E x) * u1 x) ^ 2 * gw a x) (Ioi 0))
    (ie2 : IntegrableOn (fun x => (√(E x) * u2 x) ^ 2 * gw a x) (Ioi 0))
    (ie3 : IntegrableOn (fun x => (√(E x) * u3 x) ^ 2 * gw a x) (Ioi 0))
    (ie4 : IntegrableOn (fun x => (√(E x) * u4 x) ^ 2 * gw a x) (Ioi 0))
    (me1 : AEStronglyMeasurable (fun x => √(E x) * u1 x) (volume.restrict (Ioi 0)))
    (me2 : AEStronglyMeasurable (fun x => √(E x) * u2 x) (volume.restrict (Ioi 0)))
    (me3 : AEStronglyMeasurable (fun x => √(E x) * u3 x) (volume.restrict (Ioi 0)))
    (me4 : AEStronglyMeasurable (fun x => √(E x) * u4 x) (volume.restrict (Ioi 0))) :
    y0FnNorm a P M E (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    y0FnNorm a P M E u1 v1 + |c2| * y0FnNorm a P M E u2 v2 +
      |c3| * y0FnNorm a P M E u3 v3 + |c4| * y0FnNorm a P M E u4 v4 := by
  have hbdd : ∀ {f1 f2 : ℝ → ℝ}, ContinuousOn f1 (Ici 0) → ContinuousOn f2 (Ici 0) →
      BddAbove ((fun x => max |f1 x| |f2 x|) '' stripSet P M) := fun h1 h2 =>
    ((isCompact_stripSet hP0).image_of_continuousOn
      (continuous_sup.comp_continuousOn ((h1.mono (fun x (hx : x ∈ stripSet P M) => hx.1)).abs.prodMk
        (h2.mono (fun x (hx : x ∈ stripSet P M) => hx.1)).abs))).bddAbove
  have iE_mul : ∀ (c : ℝ) {f : ℝ → ℝ},
      IntegrableOn (fun x => (√(E x) * f x) ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (√(E x) * (c * f x)) ^ 2 * gw a x) (Ioi 0) := by
    intro c f hf
    exact IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
  have iE_add : ∀ {f1 f2 : ℝ → ℝ},
      IntegrableOn (fun x => (√(E x) * f1 x) ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (√(E x) * f2 x) ^ 2 * gw a x) (Ioi 0) →
      AEStronglyMeasurable (fun x => √(E x) * f1 x) (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable (fun x => √(E x) * f2 x) (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => (√(E x) * (f1 x + f2 x)) ^ 2 * gw a x) (Ioi 0) := fun h1 h2 m1 m2 =>
    (integrableOn_add_sq_gw h1 h2 m1 m2).congr_fun (fun x _ => by ring) measurableSet_Ioi
  have me2s : AEStronglyMeasurable (fun x => √(E x) * (c2 * u2 x)) (volume.restrict (Ioi 0)) :=
    (me2.const_mul c2).congr (ae_of_all _ fun x => by ring)
  have me3s : AEStronglyMeasurable (fun x => √(E x) * (c3 * u3 x)) (volume.restrict (Ioi 0)) :=
    (me3.const_mul c3).congr (ae_of_all _ fun x => by ring)
  have me4s : AEStronglyMeasurable (fun x => √(E x) * (c4 * u4 x)) (volume.restrict (Ioi 0)) :=
    (me4.const_mul c4).congr (ae_of_all _ fun x => by ring)
  have me12 : AEStronglyMeasurable (fun x => √(E x) * (u1 x + c2 * u2 x)) (volume.restrict (Ioi 0)) :=
    (me1.add me2s).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have me123 : AEStronglyMeasurable (fun x => √(E x) * (u1 x + c2 * u2 x + c3 * u3 x)) (volume.restrict (Ioi 0)) :=
    (me12.add me3s).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have ie12 := iE_add ie1 (iE_mul c2 ie2) me1 me2s
  have ie123 := iE_add ie12 (iE_mul c3 ie3) me12 me3s
  have s3 := y0FnNorm_add_le (u₁ := fun x => u1 x + c2 * u2 x + c3 * u3 x) (v₁ := fun x => v1 x + c2 * v2 x + c3 * v3 x)
    (u₂ := fun x => c4 * u4 x) (v₂ := fun x => c4 * v4 x) ha0
    (hbdd ((cu1.add (continuousOn_const.mul cu2)).add (continuousOn_const.mul cu3))
      ((cv1.add (continuousOn_const.mul cv2)).add (continuousOn_const.mul cv3)))
    (hbdd (continuousOn_const.mul cu4) (continuousOn_const.mul cv4))
    ie123 (iE_mul c4 ie4) me123 me4s
  have s2 := y0FnNorm_add_le (u₁ := fun x => u1 x + c2 * u2 x) (v₁ := fun x => v1 x + c2 * v2 x)
    (u₂ := fun x => c3 * u3 x) (v₂ := fun x => c3 * v3 x) ha0
    (hbdd (cu1.add (continuousOn_const.mul cu2)) (cv1.add (continuousOn_const.mul cv2)))
    (hbdd (continuousOn_const.mul cu3) (continuousOn_const.mul cv3))
    ie12 (iE_mul c3 ie3) me12 me3s
  have s1 := y0FnNorm_add_le (u₁ := u1) (v₁ := v1)
    (u₂ := fun x => c2 * u2 x) (v₂ := fun x => c2 * v2 x) ha0
    (hbdd cu1 cv1) (hbdd (continuousOn_const.mul cu2) (continuousOn_const.mul cv2))
    ie1 (iE_mul c2 ie2) me1 me2s
  rw [y0FnNorm_const_mul ha0] at s1 s2 s3
  linarith only [s1, s2, s3]

/-- 4-term triangle inequality for `xNuMass`. -/
private lemma xNuMass_linComb4_le {a ν c2 c3 c4 : ℝ} {u1 u2 u3 u4 : ℝ → ℝ}
    (i1 : IntegrableOn (fun x => |u1 x| * gwNu a ν x) (Ioi 0))
    (i2 : IntegrableOn (fun x => |u2 x| * gwNu a ν x) (Ioi 0))
    (i3 : IntegrableOn (fun x => |u3 x| * gwNu a ν x) (Ioi 0))
    (i4 : IntegrableOn (fun x => |u4 x| * gwNu a ν x) (Ioi 0))
    (m1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (m3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (m4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0))) :
    xNuMass a ν (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x) ≤
    xNuMass a ν u1 + |c2| * xNuMass a ν u2 + |c3| * xNuMass a ν u3 + |c4| * xNuMass a ν u4 := by
  have hmul : ∀ (c : ℝ) {f : ℝ → ℝ}, IntegrableOn (fun x => |f x| * gwNu a ν x) (Ioi 0) →
      IntegrableOn (fun x => |c * f x| * gwNu a ν x) (Ioi 0) := by
    intro c f hf
    exact IntegrableOn.congr_fun (hf.const_mul |c|) (fun x _ => by rw [abs_mul]; ring) measurableSet_Ioi
  have hadd : ∀ {f1 f2 : ℝ → ℝ}, IntegrableOn (fun x => |f1 x| * gwNu a ν x) (Ioi 0) →
      IntegrableOn (fun x => |f2 x| * gwNu a ν x) (Ioi 0) →
      AEStronglyMeasurable f1 (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable f2 (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => |f1 x + f2 x| * gwNu a ν x) (Ioi 0) := fun {f1 f2} h1 h2 mf1 mf2 =>
    (h1.add h2).mono' ((mf1.add mf2).norm.mul (by unfold gwNu; fun_prop : Continuous (gwNu a ν)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        have hgw : 0 < gwNu a ν x := Real.exp_pos _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hgw.le)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_right (abs_add_le (f1 x) (f2 x)) hgw.le; linarith only [this]))
  have i12 := hadd i1 (hmul c2 i2) m1 (m2.const_mul c2)
  have i123 := hadd i12 (hmul c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s3 := xNuMass_add_le i123 (hmul c4 i4) ((m1.add (m2.const_mul c2)).add (m3.const_mul c3)) (m4.const_mul c4)
  have s2 := xNuMass_add_le i12 (hmul c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s1 := xNuMass_add_le i1 (hmul c2 i2) m1 (m2.const_mul c2)
  rw [xNuMass_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

/-- 4-term triangle inequality for `xNorm`. -/
private lemma xNorm_linComb4_le {b c2 c3 c4 : ℝ} {u1 u2 u3 u4 : ℝ → ℝ}
    (i1 : IntegrableOn (fun x => u1 x ^ 2 * gw b x) (Ioi 0))
    (i2 : IntegrableOn (fun x => u2 x ^ 2 * gw b x) (Ioi 0))
    (i3 : IntegrableOn (fun x => u3 x ^ 2 * gw b x) (Ioi 0))
    (i4 : IntegrableOn (fun x => u4 x ^ 2 * gw b x) (Ioi 0))
    (m1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (m3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (m4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0))) :
    xNorm b (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x) ≤
    xNorm b u1 + |c2| * xNorm b u2 + |c3| * xNorm b u3 + |c4| * xNorm b u4 := by
  have i12 := integrableOn_add_sq_gw i1 (integrableOn_mul_sq_gw c2 i2) m1 (m2.const_mul c2)
  have i123 := integrableOn_add_sq_gw i12 (integrableOn_mul_sq_gw c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s3 := xNorm_add_le i123 (integrableOn_mul_sq_gw c4 i4) ((m1.add (m2.const_mul c2)).add (m3.const_mul c3)) (m4.const_mul c4)
  have s2 := xNorm_add_le i12 (integrableOn_mul_sq_gw c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s1 := xNorm_add_le i1 (integrableOn_mul_sq_gw c2 i2) m1 (m2.const_mul c2)
  rw [xNorm_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

set_option maxHeartbeats 4000000 in
/-- **#16 Theorem `filteredprepv6:theorem` (paper line 24679)**:
chains `#13` (`filteredprepv6_pinned_core`), `#14` (`filteredprepv6_columns_of`), `#15`
(`filteredprepv6_rawreserve_of`), `DFa_global_bounds`, and `rawprepv5_theorem_statement'` (EV). -/
theorem filteredprepv6_theorem_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hpin : Need.centralpinv4_theorem_all PF)
    (hraw : rawprepv5_theorem_statement' ν ρ C χ) :
    filteredprepv6_theorem_statement'' PF ρ C χ := by
  intro hpν hKin hχ M₀ Ng Nδ Nn Ngi Nd Cstar CF S0 Ccap hCstar hCF hS0 hCcap
  by_cases hρ2 : 2 ≤ ρ
  · have hν1 : 1 / 2 ≤ ν := PF.hν1
    have hν2 : ν < 1 := PF.hν2
    have hν0 : 0 < ν := by linarith only [hν1]
    have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
    have hKin_DFa : 20 * (C.H + 3) + 6 ≤ C.Kin := by linarith only [C.hH, hKin]
    -- Gather all five upstream bundles
    obtain ⟨N_raw, β_raw, _, hraw_q⟩ := hraw hν1 hν2 hρ2 hpν hχ M₀ Ng Nδ Nn Ngi Cstar CF S0 Ccap hCstar hCF hS0 hCcap
    obtain ⟨N_pin, β_pin, hβpin_m, hpin_q⟩ := filteredprepv6_pinned_core PF C hpin hKin
    obtain ⟨N_col, β_col, hβcol_m, hcol_bd⟩ := filteredprepv6_columns_of PF C (hpin C.M (by
      have h1 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have h2 : C.Kh < C.Kin := lt_trans C.hKhg C.hKin_gt_Kg
      linarith only [h1, h2, C.hM_gt_Kin]))
    obtain ⟨N_res, β_res, hβres_m, hres_bd⟩ := filteredprepv6_rawreserve_of PF ρ C χ hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
    obtain ⟨N_Fa, β_Fa, _, hFa_q⟩ := DFa_global_bounds hν1 hν2 C hKin_DFa
    obtain ⟨β_S, hSt⟩ := steady_profile_family canonColdFamily
    obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
    obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
    obtain ⟨β_N, hN⟩ := mZero_neumann canonColdFamily
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_dir, _, hdir⟩ :=
      fiveMode_identify_central PF (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
    obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
      ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max 800 (40 + 10 * |innerC0|)))
    -- Build unified `PosPoly` `N_tot`
    set N_base : PosPoly := N_raw.add (N_pin.add (N_col.add (N_res.add N_Fa)))
    set N_nu : PosPoly := N_raw.add ((N_res.mul N_pin).add (Nd.mul N_Fa))
    set N_tot : PosPoly := N_base.add N_nu
    set βstar : ℝ := max (max (max β_raw β_pin) (max β_col β_res))
      (max (max (max β_Fa β_S) (max β_Z β_A)) (max (max β_N β_dir) β_a))
    have hβstar_m : βmin ≤ βstar :=
      le_trans hβpin_m (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    refine ⟨N_tot, βstar, hβstar_m, fun q => ?_⟩
    obtain ⟨Nq_raw, hraw_body⟩ := hraw_q q
    obtain ⟨Nq_pin, hpin_body⟩ := hpin_q q
    obtain ⟨Nq_Fa, hFa_body⟩ := hFa_q q
    set Nq_tot : PosPoly := Nq_raw.add (Nq_pin.add Nq_Fa)
    refine ⟨Nq_tot, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hβm_all hG hH2 hwide hinit_c hinit_s hinit_h s hs hβm => ?_⟩
    -- Unpack `β` thresholds at `s`
    have hβ_ge : βstar ≤ y.β s := hβ₀.trans (beta_mono_of_chartCtx_gauge hctx hG s hs)
    have hL := le_trans (le_max_left _ _) hβ_ge
    have hR := le_trans (le_max_right _ _) hβ_ge
    have b_raw0 : β_raw ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hβ₀)
    have b_pin : β_pin ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have b_col : β_col ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have b_res0 : β_res ≤ y.β s₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ₀)
    have hRL := le_trans (le_max_left _ _) hR
    have hRR := le_trans (le_max_right _ _) hR
    have b_Fa : β_Fa ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
    have b_S : β_S ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
    have b_Z : β_Z ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
    have b_A : β_A ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
    have b_N : β_N ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
    have b_dir : β_dir ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
    have b_a : β_a ≤ y.β s := le_trans (le_max_right _ _) hRR
    dsimp only
    set ys := y.state s
    set β := y.β s
    set a := refA ν β
    set P := refP ν β
    set μ := refMu ν β
    set Δ := deltaScale M₀ ρ a β
    set qw := ys.modeQ PF ρ χ F T hβm .weak
    set qa := ys.modeQ PF ρ χ F T hβm .amp
    set Qcoef := |qw| + |qa|
    set d := ys.gaugeG PF ρ χ F T hβm
    set frakB := 1 + Qcoef / (P * Δ) + P * |d| / Δ
    set Vu := ys.cutVu ν ρ χ F
    set Vv := ys.cutVv ν ρ χ T
    set Wu := ys.filtWu PF ρ χ F T hβm
    set Wv := ys.filtWv PF ρ χ F T hβm
    set DVu := dilOp Vu
    set DVv := dilOp Vv
    set DWu := dilOp Wu
    set DWv := dilOp Wv
    set gu := fun x => DWu x / (P * Δ)
    set gv := fun x => DWv x / (P * Δ)
    set gVu := fun x => DVu x / (P * Δ)
    set gVv := fun x => DVv x / (P * Δ)
    set D := PF.coupled β hβm
    set S := PF.five β hβm
    -- Instantiate the five upstream results at `s`
    obtain ⟨hraw_prep, _, _, hraw_mass, hraw_norm, hraw_env, hraw_momq⟩ :=
      hraw_body F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ b_raw0 hG hH2 hwide hinit_c hinit_s hinit_h s hs
    obtain ⟨hDw_cU, hDw_cV, hDw_iu, hDw_iv, hDw_im, hDw_in, hDw_prep, hDw_momq, hDw_env, _, _, hDw_mass, hDw_norm⟩ :=
      hpin_body β hβm b_pin .weak (by simp [centralModes])
    obtain ⟨hDa_cU, hDa_cV, hDa_iu, hDa_iv, hDa_im, hDa_in, hDa_prep, hDa_momq, hDa_env, _, _, hDa_mass, hDa_norm⟩ :=
      hpin_body β hβm b_pin .amp (by simp [centralModes])
    obtain ⟨hcol_chi, hcol_Fa_env, hcol_Fa_xt, hcol_Fa_y0⟩ := hcol_bd β hβm b_col
    obtain ⟨hcol_wk_env, hcol_wk_xt, hcol_wk_y0⟩ := hcol_chi .weak (by simp [centralModes])
    obtain ⟨hcol_amp_env, hcol_amp_xt, hcol_amp_y0⟩ := hcol_chi .amp (by simp [centralModes])
    obtain ⟨hres_env, hres_x2xt, hres_Q⟩ := hres_bd F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ b_res0 hβm_all hG hH2 s hs hβm
    obtain ⟨hDFa_cU, hDFa_cV, hDFa_prep, hDFa_momq, hDFa_env, hDFa_im, hDFa_in, hDFa_mass, hDFa_norm⟩ :=
      hFa_body β b_Fa
    -- Profile facts at `β`
    have hSteady := hSt β b_S ν hνI
    obtain ⟨hyZ, hyG⟩ := hZ β b_Z ν hνI
    have F_asm := hA β b_A ν hνI _ hyZ hyG
    obtain ⟨hf'0, hw'0⟩ := hN β b_N ν hνI
    obtain ⟨Ps, _, _, hPs0, hPsP, _, _, _, _, _, hDir, _⟩ := hdir β hβm b_dir
    have ha_ge := hβa β b_a
    have ha800 : 800 ≤ a := le_trans (le_max_left _ _) ha_ge
    have ha0 : 0 < a := by linarith only [ha800]
    have hP0 : 0 < P := Pstar_pos ha0
    have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
    have hPs_hi : Ps ≤ 21 / 20 * P := by
      have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
    have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPsl]
    have hP2_pos : 0 < P ^ 2 := sq_pos_of_pos hP0
    have hβ_pos : 0 < β := F_asm.hβ
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ_pos _)
    have hPΔ_pos : 0 < P * Δ := mul_pos hP0 hΔ_pos
    have hμ0 : 0 < μ := F_asm.hμ.1
    have hQ0 : 0 ≤ Qcoef := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcut_nonneg : 0 ≤ 1 + (C.Kin * Real.log P - innerC0) / P := by
      have hlogPs_lo : a / 3 ≤ Real.log Ps := by
        have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rwa [Real.log_exp] at this
      have hlogP_lo : a / 3 - 1 ≤ Real.log P := by
        have h1 : Ps ≤ 2 * P := by linarith only [hPs_hi, hP0]
        have h2 := Real.log_le_log hPs0 h1
        rw [Real.log_mul two_ne_zero hP0.ne'] at h2
        linarith only [h2, Real.log_le_sub_one_of_pos two_pos, hlogPs_lo]
      have ha40 : 40 + 10 * |innerC0| ≤ a := le_trans (le_max_right _ _) ha_ge
      have h1 : 0 ≤ C.Kin * Real.log P - innerC0 := by
        have hc := innerC0_bounds
        have hK1 : 1 ≤ C.Kin := by linarith only [hKin, C.hH]
        nlinarith only [hK1, hlogP_lo, ha40, hc.2, abs_nonneg innerC0]
      linarith only [div_nonneg h1 hP0.le]
    -- `Vu, Vv` are `C¹` on `ℝ`, hence `DVu, DVv` are continuous on `ℝ`
    obtain ⟨hF_c1, hT_c1⟩ := contDiff_one_FT_of_chartCtx hctx hF₀ hT₀ hs
    obtain ⟨hprofF_d, hprofF'_c, hprofW_d, hprofW'_c⟩ := profF_profW_hasDerivAt F_asm.ode hf'0 hw'0
    have hVu_d : ∀ x : ℝ, DifferentiableAt ℝ Vu x := by
      intro x
      have h1 : DifferentiableAt ℝ (fun t => χ (ys.lam ρ * t)) x :=
        (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_id).const_mul _)
      have h2 : DifferentiableAt ℝ (ys.rawZu ν ρ F) x :=
        (((hF_c1.differentiable one_ne_zero _).comp x ((differentiableAt_id).const_mul _)).const_mul _).sub
          (hprofF_d x).differentiableAt
      exact h1.mul h2
    have hVv_d : ∀ x : ℝ, DifferentiableAt ℝ Vv x := by
      intro x
      have h1 : DifferentiableAt ℝ (fun t => χ (ys.lam ρ * t)) x :=
        (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_id).const_mul _)
      have h2 : DifferentiableAt ℝ (ys.rawZv ν ρ T) x :=
        ((((((hT_c1.differentiable one_ne_zero _).comp x ((differentiableAt_id).const_mul _)).sub
          (differentiableAt_const _)).const_mul _).sub (hprofW_d x).differentiableAt).add (differentiableAt_const _))
      exact h1.mul h2
    have hVu_c1 : ContDiff ℝ 1 Vu := by
      have hF_sc : ContDiff ℝ 1 (fun t => ys.q * ν * F (y.τ s) (ys.lam ρ * t)) :=
        contDiff_const.mul (hF_c1.comp (contDiff_const.mul contDiff_id))
      have hpf : ContDiff ℝ 1 (profF ν β) :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (hprofF_d x).differentiableAt,
          by convert hprofF'_c using 1; funext x; exact (hprofF_d x).deriv⟩
      exact ((hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.mul contDiff_id)).mul (hF_sc.sub hpf)
    have hVv_c1 : ContDiff ℝ 1 Vv := by
      have hT_sc : ContDiff ℝ 1 (fun t => ys.q * (T (y.τ s) (ys.lam ρ * t) - ys.Theta ρ)) :=
        contDiff_const.mul ((hT_c1.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
      have hpw : ContDiff ℝ 1 (profW ν β) :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (hprofW_d x).differentiableAt,
          by convert hprofW'_c using 1; funext x; exact (hprofW_d x).deriv⟩
      exact ((hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.mul contDiff_id)).mul
        ((hT_sc.sub hpw).add contDiff_const)
    have hDVu_cont : Continuous DVu := (continuous_id.mul (hVu_c1.continuous_deriv le_rfl)).neg
    have hDVv_cont : Continuous DVv := (continuous_id.mul (hVv_c1.continuous_deriv le_rfl)).neg
    -- Exact pointwise linear combination identities for `W = V - qw χ_w - qa χ_a + d F_a` and `DW`
    have hWu_eq : ∀ x : ℝ, Wu x = Vu x + (-qw) * S.chiU .weak x + (-qa) * S.chiU .amp x + d * refFaU ν β x := by
      intro x
      have hW_def : Wu x = Vu x + ys.b * refFaU ν β x -
          qw * S.phiU .weak x - qa * S.phiU .amp x - ys.k * refFaU ν β x := rfl
      have hcw_def : S.chiU .weak x = S.phiU .weak x - S.pinCoeff .weak * refFaU ν β x := rfl
      have hca_def : S.chiU .amp x = S.phiU .amp x - S.pinCoeff .amp * refFaU ν β x := rfl
      have hd_eq : d = ys.b - ys.k - (S.pinCoeff .weak * qw + S.pinCoeff .amp * qa) := rfl
      rw [hW_def, hcw_def, hca_def, hd_eq]; ring
    have hWv_eq : ∀ x : ℝ, Wv x = Vv x + (-qw) * S.chiV .weak x + (-qa) * S.chiV .amp x + d * refFaV ν β x := by
      intro x
      have hW_def : Wv x = Vv x + ys.b * refFaV ν β x -
          qw * S.phiV .weak x - qa * S.phiV .amp x - ys.k * refFaV ν β x := rfl
      have hcw_def : S.chiV .weak x = S.phiV .weak x - S.pinCoeff .weak * refFaV ν β x := rfl
      have hca_def : S.chiV .amp x = S.phiV .amp x - S.pinCoeff .amp * refFaV ν β x := rfl
      have hd_eq : d = ys.b - ys.k - (S.pinCoeff .weak * qw + S.pinCoeff .amp * qa) := rfl
      rw [hW_def, hcw_def, hca_def, hd_eq]; ring
    obtain ⟨hchi_diff_all, hchi_cont_all⟩ := fiveMode_chi_diff_cont PF hβm hSteady hprofF'_c hprofW'_c
    have hchi_diff : ∀ i ∈ centralModes, ∀ x > 0,
        DifferentiableAt ℝ (S.chiU i) x ∧ DifferentiableAt ℝ (S.chiV i) x ∧
        DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x :=
      fun i _ x hx => hchi_diff_all i x hx
    have hDW_eq : ∀ x ≥ 0,
        DWu x = DVu x + (-qw) * dilOp (S.chiU .weak) x + (-qa) * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x ∧
        DWv x = DVv x + (-qw) * dilOp (S.chiV .weak) x + (-qa) * dilOp (S.chiV .amp) x + d * dilOp (refFaV ν β) x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [DWu, DWv, DVu, DVv, dilOp]
      · obtain ⟨hcwU, hcwV, hFaU_d, hFaV_d⟩ := hchi_diff .weak (by simp [centralModes]) x hxpos
        obtain ⟨hcaU, hcaV, _, _⟩ := hchi_diff .amp (by simp [centralModes]) x hxpos
        have hWu_fun : Wu = fun t => Vu t + (-qw) * S.chiU .weak t + (-qa) * S.chiU .amp t + d * refFaU ν β t :=
          funext hWu_eq
        have hWv_fun : Wv = fun t => Vv t + (-qw) * S.chiV .weak t + (-qa) * S.chiV .amp t + d * refFaV ν β t :=
          funext hWv_eq
        have hdU : HasDerivAt Wu (deriv Vu x + (-qw) * deriv (S.chiU .weak) x +
            (-qa) * deriv (S.chiU .amp) x + d * deriv (refFaU ν β) x) x := by
          rw [hWu_fun]
          exact (((hVu_d x).hasDerivAt.add (hcwU.hasDerivAt.const_mul (-qw))).add
            (hcaU.hasDerivAt.const_mul (-qa))).add (hFaU_d.hasDerivAt.const_mul d)
        have hdV : HasDerivAt Wv (deriv Vv x + (-qw) * deriv (S.chiV .weak) x +
            (-qa) * deriv (S.chiV .amp) x + d * deriv (refFaV ν β) x) x := by
          rw [hWv_fun]
          exact (((hVv_d x).hasDerivAt.add (hcwV.hasDerivAt.const_mul (-qw))).add
            (hcaV.hasDerivAt.const_mul (-qa))).add (hFaV_d.hasDerivAt.const_mul d)
        constructor
        · unfold DWu DVu dilOp; rw [hdU.deriv]; ring
        · unfold DWv DVv dilOp; rw [hdV.deriv]; ring
    -- Scaled 4-term decomposition of `(gu, gv)` on `x ≥ 0`
    set cw := -qw / (P * Δ)
    set ca := -qa / (P * Δ)
    set cd := P * d / Δ
    set g_sumU : ℝ → ℝ := fun x => gVu x + cw * dilOp (S.chiU .weak) x + ca * dilOp (S.chiU .amp) x +
      cd * (dilOp (refFaU ν β) x / P ^ 2)
    set g_sumV : ℝ → ℝ := fun x => gVv x + cw * dilOp (S.chiV .weak) x + ca * dilOp (S.chiV .amp) x +
      cd * (dilOp (refFaV ν β) x / P ^ 2)
    have hgu_eq : ∀ x ≥ 0, gu x = g_sumU x ∧ gv x = g_sumV x := by
      intro x hx
      obtain ⟨eU, eV⟩ := hDW_eq x hx
      constructor
      · unfold gu g_sumU gVu cw ca cd; rw [eU]; field_simp [hP0.ne', hΔ_pos.ne']
      · unfold gv g_sumV gVv cw ca cd; rw [eV]; field_simp [hP0.ne', hΔ_pos.ne']
    have hcw_abs : |cw| = |qw| / (P * Δ) := by unfold cw; rw [abs_div, abs_neg, abs_of_pos hPΔ_pos]
    have hca_abs : |ca| = |qa| / (P * Δ) := by unfold ca; rw [abs_div, abs_neg, abs_of_pos hPΔ_pos]
    have hcd_abs : |cd| = P * |d| / Δ := by
      unfold cd; rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hΔ_pos]
    have hNbase_le : N_base.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [N_nu.eval_nonneg ha0.le]
    have hNnu_le : N_nu.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [N_base.eval_nonneg ha0.le]
    have hNraw_le : N_raw.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNpin_le : N_pin.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNcol_le : N_col.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNres_le : N_res.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNFa_le : N_Fa.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le]
    -- Normalize upstream hypotheses to use `a, P, μ, Δ, gVu, gVv`
    change prepFnNorm a P C.H C.Jsp C.Kin gVu gVv ≤ N_raw.eval a at hraw_prep
    change xNuMass a ν DVu ≤ N_raw.eval a * μ * P * Δ at hraw_mass
    change xNuNorm a ν DVu ≤ N_raw.eval a * √μ * P * Δ at hraw_norm
    change ∀ x ≥ 0, |gVu x| + |gVv x| ≤ N_raw.eval a * (1 + x) ^ 4 at hraw_env
    change x2Norm a (fun x => (1 + x) ^ q * gVu x) (fun x => (1 + x) ^ q * gVv x) ≤ Nq_raw.eval a / √P at hraw_momq
    change ∀ x ≥ 0, |Vu x| + |Vv x| ≤ N_res.eval a * P * Δ * (1 + x) ^ 2 at hres_env
    change x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N_res.eval a * P * Δ at hres_x2xt
    change Qcoef ≤ N_res.eval a * P * Δ at hres_Q
    -- Helper: integrability & boundedness for `gVu, gVv`, `Dcu/v`, `DFa / P^2`
    have hgVu_m : AEStronglyMeasurable gVu (volume.restrict (Ioi 0)) := (hDVu_cont.div_const _).aestronglyMeasurable
    have hgVv_m : AEStronglyMeasurable gVv (volume.restrict (Ioi 0)) := (hDVv_cont.div_const _).aestronglyMeasurable
    have hDw_mU : AEStronglyMeasurable (dilOp (S.chiU .weak)) (volume.restrict (Ioi 0)) := hDw_cU.aestronglyMeasurable measurableSet_Ioi
    have hDw_mV : AEStronglyMeasurable (dilOp (S.chiV .weak)) (volume.restrict (Ioi 0)) := hDw_cV.aestronglyMeasurable measurableSet_Ioi
    have hDa_mU : AEStronglyMeasurable (dilOp (S.chiU .amp)) (volume.restrict (Ioi 0)) := hDa_cU.aestronglyMeasurable measurableSet_Ioi
    have hDa_mV : AEStronglyMeasurable (dilOp (S.chiV .amp)) (volume.restrict (Ioi 0)) := hDa_cV.aestronglyMeasurable measurableSet_Ioi
    have hDFa_mU : AEStronglyMeasurable (fun x => dilOp (refFaU ν β) x / P ^ 2) (volume.restrict (Ioi 0)) :=
      (hDFa_cU.div_const _).aestronglyMeasurable
    have hDFa_mV : AEStronglyMeasurable (fun x => dilOp (refFaV ν β) x / P ^ 2) (volume.restrict (Ioi 0)) :=
      (hDFa_cV.div_const _).aestronglyMeasurable
    -- Integrability of `((1+x)^k * f)^2 * gw a` for all four summands (at `k = 0` and `k = q`)
    have hi_gV : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * gVu x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * gVv x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_raw.eval_nonneg ha0.le) hgVu_m
          (fun x hx => le_trans (by linarith only [abs_nonneg (gVv x)]) (hraw_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_raw.eval_nonneg ha0.le) hgVv_m
          (fun x hx => le_trans (by linarith only [abs_nonneg (gVu x)]) (hraw_env x hx))⟩
    have hi_Dw : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiU .weak) x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiV .weak) x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDw_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiV .weak) x)]) (hDw_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDw_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiU .weak) x)]) (hDw_env x hx))⟩
    have hi_Da : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiU .amp) x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiV .amp) x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDa_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiV .amp) x)]) (hDa_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDa_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiU .amp) x)]) (hDa_env x hx))⟩
    have hi_DFa : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * (dilOp (refFaU ν β) x / P ^ 2)) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * (dilOp (refFaV ν β) x / P ^ 2)) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_Fa.eval_nonneg ha0.le) hDFa_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (refFaV ν β) x / P ^ 2)]) (hDFa_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_Fa.eval_nonneg ha0.le) hDFa_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (refFaU ν β) x / P ^ 2)]) (hDFa_env x hx))⟩
    -- Upgrade `^3` envelopes to `^4`
    have hDw_env4 : ∀ x ≥ 0, |dilOp (S.chiU .weak) x| + |dilOp (S.chiV .weak) x| ≤ N_pin.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDw_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_pin.eval_nonneg ha0.le))
    have hDa_env4 : ∀ x ≥ 0, |dilOp (S.chiU .amp) x| + |dilOp (S.chiV .amp) x| ≤ N_pin.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDa_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_pin.eval_nonneg ha0.le))
    have hDFa_env4 : ∀ x ≥ 0, |dilOp (refFaU ν β) x / P ^ 2| + |dilOp (refFaV ν β) x / P ^ 2| ≤ N_Fa.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDFa_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_Fa.eval_nonneg ha0.le))
    -- Assertion 3 (global envelope `(1 + x)^4` for `gu, gv`) — proved first so we can reuse it!
    have h3_env : ∀ x ≥ 0, |gu x| + |gv x| ≤ N_base.eval a * frakB * (1 + x) ^ 4 := by
      intro x hx
      obtain ⟨eU, eV⟩ := hgu_eq x hx
      rw [eU, eV]
      have h1 : |g_sumU x| + |g_sumV x| ≤ (|gVu x| + |gVv x|) +
          |cw| * (|dilOp (S.chiU .weak) x| + |dilOp (S.chiV .weak) x|) +
          |ca| * (|dilOp (S.chiU .amp) x| + |dilOp (S.chiV .amp) x|) +
          |cd| * (|dilOp (refFaU ν β) x / P ^ 2| + |dilOp (refFaV ν β) x / P ^ 2|) := by
        unfold g_sumU g_sumV
        have u1 := abs_add_le (gVu x + cw * dilOp (S.chiU .weak) x + ca * dilOp (S.chiU .amp) x) (cd * (dilOp (refFaU ν β) x / P ^ 2))
        have u2 := abs_add_le (gVu x + cw * dilOp (S.chiU .weak) x) (ca * dilOp (S.chiU .amp) x)
        have u3 := abs_add_le (gVu x) (cw * dilOp (S.chiU .weak) x)
        have v1 := abs_add_le (gVv x + cw * dilOp (S.chiV .weak) x + ca * dilOp (S.chiV .amp) x) (cd * (dilOp (refFaV ν β) x / P ^ 2))
        have v2 := abs_add_le (gVv x + cw * dilOp (S.chiV .weak) x) (ca * dilOp (S.chiV .amp) x)
        have v3 := abs_add_le (gVv x) (cw * dilOp (S.chiV .weak) x)
        rw [abs_mul] at u1 u2 u3 v1 v2 v3
        linarith only [u1, u2, u3, v1, v2, v3]
      have h2 := add_le_add (add_le_add (add_le_add (hraw_env x hx)
        (mul_le_mul_of_nonneg_left (hDw_env4 x hx) (abs_nonneg cw)))
        (mul_le_mul_of_nonneg_left (hDa_env4 x hx) (abs_nonneg ca)))
        (mul_le_mul_of_nonneg_left (hDFa_env4 x hx) (abs_nonneg cd))
      have h3 : N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a ≤ N_base.eval a * frakB := by
        rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
        exact transfer_norm_chain hP0 hΔ_pos hQ0 hNraw_le hNpin_le hNFa_le
      calc |g_sumU x| + |g_sumV x|
          ≤ (N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a) * (1 + x) ^ 4 := by
            linarith only [h1, h2]
        _ ≤ N_base.eval a * frakB * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    -- Helper: `prepFnNorm` agrees when functions agree on `x ≥ 0`
    have hprep_congr : prepFnNorm a P C.H C.Jsp C.Kin gu gv = prepFnNorm a P C.H C.Jsp C.Kin g_sumU g_sumV := by
      unfold prepFnNorm prepNorm
      have hI : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x =
          ∫ x in Ioi (0 : ℝ), (g_sumU x ^ 2 + g_sumV x ^ 2) * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          obtain ⟨e1, e2⟩ := hgu_eq x (mem_Ioi.mp hx).le; rw [e1, e2]
      have hS : (fun x => |gu x| + |gv x|) '' Icc 0 3 = (fun x => |g_sumU x| + |g_sumV x|) '' Icc 0 3 := by
        ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by dsimp only; obtain ⟨e1, e2⟩ := hgu_eq x hx.1; rw [e1, e2]⟩
      have hT : (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kin * Real.log P - innerC0) / P) =
          (fun x => (1 + x) ^ (-C.Jsp) * |g_sumU x|) '' Ici (1 + (C.Kin * Real.log P - innerC0) / P) := by
        ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by dsimp only; obtain ⟨e1, _⟩ := hgu_eq x (hcut_nonneg.trans hx); rw [e1]⟩
      rw [hI, hS, hT]
    -- Assertion 1: `prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N_base.eval a * frakB`
    have h1_prep : prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N_base.eval a * frakB := by
      rw [hprep_congr]
      have hi0_V := hi_gV 0; simp only [pow_zero, one_mul] at hi0_V
      have hi0_w := hi_Dw 0; simp only [pow_zero, one_mul] at hi0_w
      have hi0_a := hi_Da 0; simp only [pow_zero, one_mul] at hi0_a
      have hi0_F := hi_DFa 0; simp only [pow_zero, one_mul] at hi0_F
      have htri := prepFnNorm_linComb4_le (H := C.H) hP0.le C.hJsp hcut_nonneg
        (N_raw.eval_nonneg ha0.le) (N_pin.eval_nonneg ha0.le) (N_pin.eval_nonneg ha0.le) (N_Fa.eval_nonneg ha0.le)
        hi0_V.1 hi0_V.2 hi0_w.1 hi0_w.2 hi0_a.1 hi0_a.2 hi0_F.1 hi0_F.2
        hgVu_m hgVv_m hDw_mU hDw_mV hDa_mU hDa_mV hDFa_mU hDFa_mV
        hraw_env hDw_env4 hDa_env4 hDFa_env4 (c2 := cw) (c3 := ca) (c4 := cd)
      have hcomb : prepFnNorm a P C.H C.Jsp C.Kin g_sumU g_sumV ≤
          N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a := by
        have m1 := mul_le_mul_of_nonneg_left hDw_prep (abs_nonneg cw)
        have m2 := mul_le_mul_of_nonneg_left hDa_prep (abs_nonneg ca)
        have m3 := mul_le_mul_of_nonneg_left hDFa_prep (abs_nonneg cd)
        linarith only [htri, hraw_prep, m1, m2, m3]
      refine hcomb.trans ?_
      rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
      exact transfer_norm_chain hP0 hΔ_pos hQ0 hNraw_le hNpin_le hNFa_le
    -- Assertion 2: `x2Norm a ((1+x)^q * gu) ((1+x)^q * gv) ≤ Nq_tot.eval a * frakB / √P`
    have h2_momq : x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
        Nq_tot.eval a * frakB / √P := by
      have hcongr : x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) =
          x2Norm a (fun x => (1 + x) ^ q * gVu x + cw * ((1 + x) ^ q * dilOp (S.chiU .weak) x) +
              ca * ((1 + x) ^ q * dilOp (S.chiU .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaU ν β) x / P ^ 2)))
            (fun x => (1 + x) ^ q * gVv x + cw * ((1 + x) ^ q * dilOp (S.chiV .weak) x) +
              ca * ((1 + x) ^ q * dilOp (S.chiV .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaV ν β) x / P ^ 2))) := by
        unfold x2Norm
        exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          obtain ⟨e1, e2⟩ := hgu_eq x (mem_Ioi.mp hx).le
          dsimp only; rw [e1, e2]; unfold g_sumU g_sumV; ring)
      rw [hcongr]
      have hm_poly : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ q) (volume.restrict (Ioi 0)) :=
        (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable
      have hiq_V := hi_gV q; have hiq_w := hi_Dw q; have hiq_a := hi_Da q; have hiq_F := hi_DFa q
      have htri := x2Norm_linComb4_le hiq_V.1 hiq_V.2 hiq_w.1 hiq_w.2 hiq_a.1 hiq_a.2 hiq_F.1 hiq_F.2
        (hm_poly.mul hgVu_m) (hm_poly.mul hgVv_m) (hm_poly.mul hDw_mU) (hm_poly.mul hDw_mV)
        (hm_poly.mul hDa_mU) (hm_poly.mul hDa_mV) (hm_poly.mul hDFa_mU) (hm_poly.mul hDFa_mV)
        (c2 := cw) (c3 := ca) (c4 := cd)
      have hcomb : x2Norm a (fun x => (1 + x) ^ q * gVu x + cw * ((1 + x) ^ q * dilOp (S.chiU .weak) x) +
            ca * ((1 + x) ^ q * dilOp (S.chiU .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaU ν β) x / P ^ 2)))
          (fun x => (1 + x) ^ q * gVv x + cw * ((1 + x) ^ q * dilOp (S.chiV .weak) x) +
            ca * ((1 + x) ^ q * dilOp (S.chiV .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaV ν β) x / P ^ 2))) ≤
          (Nq_raw.eval a + (|cw| + |ca|) * Nq_pin.eval a + |cd| * Nq_Fa.eval a) / √P := by
        have m1 := mul_le_mul_of_nonneg_left hDw_momq (abs_nonneg cw)
        have m2 := mul_le_mul_of_nonneg_left hDa_momq (abs_nonneg ca)
        have m3 := mul_le_mul_of_nonneg_left hDFa_momq (abs_nonneg cd)
        have hdiv : (Nq_raw.eval a + (|cw| + |ca|) * Nq_pin.eval a + |cd| * Nq_Fa.eval a) / √P =
            Nq_raw.eval a / √P + |cw| * (Nq_pin.eval a / √P) + |ca| * (Nq_pin.eval a / √P) +
              |cd| * (Nq_Fa.eval a / √P) := by ring
        linarith only [htri, hraw_momq, m1, m2, m3, hdiv]
      refine hcomb.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
      have hl1 : Nq_raw.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_pin.eval_nonneg ha0.le, Nq_Fa.eval_nonneg ha0.le]
      have hl2 : Nq_pin.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_raw.eval_nonneg ha0.le, Nq_Fa.eval_nonneg ha0.le]
      have hl3 : Nq_Fa.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_raw.eval_nonneg ha0.le, Nq_pin.eval_nonneg ha0.le]
      exact transfer_norm_chain hP0 hΔ_pos hQ0 hl1 hl2 hl3
    -- Continuity / measurability of `Vu, Vv`, `S.chiU/V`, `refFaU/V` on `Ici 0`
    have hchi_cont : ∀ i ∈ centralModes, ContinuousOn (S.chiU i) (Ici 0) ∧ ContinuousOn (S.chiV i) (Ici 0) :=
      fun i _ => hchi_cont_all i
    have hFaU_cont : Continuous (refFaU ν β) := (continuous_id.mul hprofF'_c).neg
    have hFaV_cont : Continuous (refFaV ν β) := (continuous_id.mul hprofW'_c).neg.sub continuous_const
    have hVu_cont : Continuous Vu := hVu_c1.continuous
    have hVv_cont : Continuous Vv := hVv_c1.continuous
    -- Assertion 5: `|Wu x| + |Wv x| ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) * (1 + x)^2`
    have h5_env : ∀ x ≥ 0, |Wu x| + |Wv x| ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) * (1 + x) ^ 2 := by
      intro x hx
      rw [hWu_eq x, hWv_eq x]
      have h1x_le : √(1 + x) ≤ (1 + x) ^ 2 := by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by
          have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx])
          nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have htri : |Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x| +
          |Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x| ≤
          (|Vu x| + |Vv x|) + |qw| * (|S.chiU .weak x| + |S.chiV .weak x|) +
          |qa| * (|S.chiU .amp x| + |S.chiV .amp x|) + |d| * (|refFaU ν β x| + |refFaV ν β x|) := by
        have u1 := abs_add_le (Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x) (d * refFaU ν β x)
        have u2 := abs_add_le (Vu x + -qw * S.chiU .weak x) (-qa * S.chiU .amp x)
        have u3 := abs_add_le (Vu x) (-qw * S.chiU .weak x)
        have v1 := abs_add_le (Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x) (d * refFaV ν β x)
        have v2 := abs_add_le (Vv x + -qw * S.chiV .weak x) (-qa * S.chiV .amp x)
        have v3 := abs_add_le (Vv x) (-qw * S.chiV .weak x)
        rw [abs_mul, abs_neg] at u2 u3 v2 v3; rw [abs_mul] at u1 v1
        linarith only [u1, u2, u3, v1, v2, v3]
      have hw_e : |S.chiU .weak x| + |S.chiV .weak x| ≤ N_col.eval a * (1 + x) ^ 2 :=
        (hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left h1x_le (N_col.eval_nonneg ha0.le))
      have ha_e : |S.chiU .amp x| + |S.chiV .amp x| ≤ N_col.eval a * (1 + x) ^ 2 :=
        (hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left h1x_le (N_col.eval_nonneg ha0.le))
      have hFa_e : |refFaU ν β x| + |refFaV ν β x| ≤ N_col.eval a * P * (1 + x) ^ 2 :=
        (hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left h1x1_le (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))
      have hcomb := add_le_add (add_le_add (add_le_add (hres_env x hx)
        (mul_le_mul_of_nonneg_left hw_e (abs_nonneg qw)))
        (mul_le_mul_of_nonneg_left ha_e (abs_nonneg qa)))
        (mul_le_mul_of_nonneg_left hFa_e (abs_nonneg d))
      have hcoef : N_res.eval a * P * Δ + Qcoef * N_col.eval a + |d| * (N_col.eval a * P) ≤
          N_base.eval a * (P * Δ + Qcoef + P * |d|) := by
        have a1 := mul_le_mul_of_nonneg_right hNres_le hPΔ_pos.le
        have a2 := mul_le_mul_of_nonneg_left hNcol_le hQ0
        have a3 := mul_le_mul_of_nonneg_left hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
        linarith only [a1, a2, a3]
      exact (htri.trans hcomb).trans (by
        have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1 + x))
        linarith only [this])
    -- Assertion 4: `√(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2) ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|)`
    have h4_xt : √(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2) ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) := by
      have ha2 : 1 ≤ a / 2 := by linarith only [ha800]
      have hI_half : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
          (∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ 2) → IntegrableOn (fun x => f x ^ 2 * gw (a / 2) x) (Ioi 0) :=
        fun hM hm hpt => by
          have h := integrableOn_poly_sq_of_envelope ha2 hM (k := 0) hm hpt
          simpa only [pow_zero, one_mul] using h
      have hI_gwH : ∀ {f : ℝ → ℝ}, IntegrableOn (fun x => f x ^ 2 * gw (a / 2) x) (Ioi 0) →
          IntegrableOn (fun x => f x ^ 2 * gwHalf a x) (Ioi 0) := fun hf =>
        hf.congr_fun (fun x _ => by rw [gwHalf_eq_gw]) measurableSet_Ioi
      have h1x_le : ∀ x ≥ 0, √(1 + x) ≤ (1 + x) ^ 2 := fun x hx => by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx]); nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ (1 + x) ^ 2 := fun x hx => le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have mVu : AEStronglyMeasurable Vu (volume.restrict (Ioi 0)) := hVu_cont.aestronglyMeasurable
      have mVv : AEStronglyMeasurable Vv (volume.restrict (Ioi 0)) := hVv_cont.aestronglyMeasurable
      have mwu : AEStronglyMeasurable (S.chiU .weak) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .weak (by simp [centralModes])).1.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mwv : AEStronglyMeasurable (S.chiV .weak) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .weak (by simp [centralModes])).2.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mau : AEStronglyMeasurable (S.chiU .amp) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .amp (by simp [centralModes])).1.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mav : AEStronglyMeasurable (S.chiV .amp) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .amp (by simp [centralModes])).2.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mFu : AEStronglyMeasurable (refFaU ν β) (volume.restrict (Ioi 0)) := hFaU_cont.aestronglyMeasurable
      have mFv : AEStronglyMeasurable (refFaV ν β) (volume.restrict (Ioi 0)) := hFaV_cont.aestronglyMeasurable
      have iVu := hI_half (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVu
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vv x)]) (hres_env x hx))
      have iVv := hI_half (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVv
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vu x)]) (hres_env x hx))
      have iwu := hI_half (N_col.eval_nonneg ha0.le) mwu (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iwv := hI_half (N_col.eval_nonneg ha0.le) mwv (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiU .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iau := hI_half (N_col.eval_nonneg ha0.le) mau (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iav := hI_half (N_col.eval_nonneg ha0.le) mav (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiU .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iFu := hI_half (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFu (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaV ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have iFv := hI_half (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFv (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaU ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have hWu_m : AEStronglyMeasurable Wu (volume.restrict (Ioi 0)) := by
        have : Wu = fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x := funext hWu_eq
        rw [this]; exact ((mVu.add (mwu.const_mul _)).add (mau.const_mul _)).add (mFu.const_mul _)
      have hWv_m : AEStronglyMeasurable Wv (volume.restrict (Ioi 0)) := by
        have : Wv = fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x := funext hWv_eq
        rw [this]; exact ((mVv.add (mwv.const_mul _)).add (mav.const_mul _)).add (mFv.const_mul _)
      have iWu := hI_half (mul_nonneg (N_base.eval_nonneg ha0.le)
          (add_nonneg (add_nonneg hPΔ_pos.le hQ0) (mul_nonneg hP0.le (abs_nonneg d)))) hWu_m
        (fun x hx => le_trans (by linarith only [abs_nonneg (Wv x)]) (h5_env x hx))
      have iWv := hI_half (mul_nonneg (N_base.eval_nonneg ha0.le)
          (add_nonneg (add_nonneg hPΔ_pos.le hQ0) (mul_nonneg hP0.le (abs_nonneg d)))) hWv_m
        (fun x hx => le_trans (by linarith only [abs_nonneg (Wu x)]) (h5_env x hx))
      rw [sqrt_xTildeNorm_sq_add_eq (hI_gwH iWu) (hI_gwH iWv)]
      have hW_fun : x2Norm (a / 2) Wu Wv =
          x2Norm (a / 2) (fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x)
            (fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x) := by
        rw [show Wu = _ from funext hWu_eq, show Wv = _ from funext hWv_eq]
      rw [hW_fun]
      have htri := x2Norm_linComb4_le iVu iVv iwu iwv iau iav iFu iFv mVu mVv mwu mwv mau mav mFu mFv
        (c2 := -qw) (c3 := -qa) (c4 := d)
      rw [abs_neg, abs_neg,
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iVu) (hI_gwH iVv),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iwu) (hI_gwH iwv),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iau) (hI_gwH iav),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iFu) (hI_gwH iFv)] at htri
      have hres_xt : √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N_res.eval a * P * Δ := by
        linarith only [hres_x2xt, x2Norm_nonneg a Vu Vv]
      have m1 := mul_le_mul_of_nonneg_left hcol_wk_xt (abs_nonneg qw)
      have m2 := mul_le_mul_of_nonneg_left hcol_amp_xt (abs_nonneg qa)
      have m3 := mul_le_mul_of_nonneg_left hcol_Fa_xt (abs_nonneg d)
      have a1 := mul_le_mul_of_nonneg_right hNres_le hPΔ_pos.le
      have a2 := mul_le_mul_of_nonneg_left hNcol_le hQ0
      have a3 := mul_le_mul_of_nonneg_left hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
      linarith only [htri, hres_xt, m1, m2, m3, a1, a2, a3]
    -- Assertion 6: `y0FnNorm a P C.M E Wu Wv ≤ y0FnNorm a P C.M E Vu Vv + N_base.eval a * Qcoef / P + N_base.eval a * P * |d|`
    have h6_y0 : y0FnNorm a P C.M (profEvalE ν β) Wu Wv ≤
        y0FnNorm a P C.M (profEvalE ν β) Vu Vv + N_base.eval a * Qcoef / P + N_base.eval a * P * |d| := by
      have hE_le : ∀ x ≥ 0, 0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ P ^ 2 := by
        intro x hx
        rw [profEvalE_eq_profE hx, ← D.hE_eq]
        obtain ⟨h0, hhi⟩ := hDir.hE x hx
        refine ⟨h0, hhi.trans ?_⟩
        have hsq : Ps ^ 2 ≤ (21 / 20 * P) ^ 2 := pow_le_pow_left₀ hPs0.le hPs_hi 2
        have hνPs : ν * Ps ^ 2 / 2 ≤ Ps ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hν2.le) (by norm_num)
        nlinarith only [hνPs, hsq, sq_nonneg P]
      have hE_cont : Continuous (fun x => √(profEvalE ν β x)) :=
        Real.continuous_sqrt.comp (Real.continuous_exp.comp
          (continuous_iff_continuousAt.mpr fun t => (hprofW_d t).continuousAt))
      have hI_E : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
          (∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ 2) →
          IntegrableOn (fun x => (√(profEvalE ν β x) * f x) ^ 2 * gw a x) (Ioi 0) ∧
          AEStronglyMeasurable (fun x => √(profEvalE ν β x) * f x) (volume.restrict (Ioi 0)) := by
        intro f M hM hm hpt
        have hmf : AEStronglyMeasurable (fun x => √(profEvalE ν β x) * f x) (volume.restrict (Ioi 0)) :=
          hE_cont.aestronglyMeasurable.mul hm
        refine ⟨?_, hmf⟩
        have h := integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (mul_nonneg hP0.le hM) (k := 0) hmf
          (fun x hx => by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsE : √(profEvalE ν β x) ≤ P := by
              rw [← Real.sqrt_sq hP0.le]; exact Real.sqrt_le_sqrt (hE_le x hx).2
            calc √(profEvalE ν β x) * |f x| ≤ P * (M * (1 + x) ^ 2) := mul_le_mul hsE (hpt x hx) (abs_nonneg _) hP0.le
              _ = P * M * (1 + x) ^ 2 := by ring)
        simpa only [pow_zero, one_mul] using h
      have h1x_le : ∀ x ≥ 0, √(1 + x) ≤ (1 + x) ^ 2 := fun x hx => by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx]); nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ (1 + x) ^ 2 := fun x hx => le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have mVu : AEStronglyMeasurable Vu (volume.restrict (Ioi 0)) := hVu_cont.aestronglyMeasurable
      have cwu := (hchi_cont .weak (by simp [centralModes])).1; have cwv := (hchi_cont .weak (by simp [centralModes])).2
      have cau := (hchi_cont .amp (by simp [centralModes])).1; have cav := (hchi_cont .amp (by simp [centralModes])).2
      have mwu : AEStronglyMeasurable (S.chiU .weak) (volume.restrict (Ioi 0)) :=
        (cwu.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mau : AEStronglyMeasurable (S.chiU .amp) (volume.restrict (Ioi 0)) :=
        (cau.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mFu : AEStronglyMeasurable (refFaU ν β) (volume.restrict (Ioi 0)) := hFaU_cont.aestronglyMeasurable
      have iEV := hI_E (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVu
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vv x)]) (hres_env x hx))
      have iEw := hI_E (N_col.eval_nonneg ha0.le) mwu (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iEa := hI_E (N_col.eval_nonneg ha0.le) mau (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iEF := hI_E (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFu (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaV ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have hW_fun : y0FnNorm a P C.M (profEvalE ν β) Wu Wv =
          y0FnNorm a P C.M (profEvalE ν β)
            (fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x)
            (fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x) := by
        rw [show Wu = _ from funext hWu_eq, show Wv = _ from funext hWv_eq]
      rw [hW_fun]
      have htri := y0FnNorm_linComb4_le (M := C.M) ha0 hP0 hVu_cont.continuousOn hVv_cont.continuousOn
        cwu cwv cau cav hFaU_cont.continuousOn hFaV_cont.continuousOn
        iEV.1 iEw.1 iEa.1 iEF.1 iEV.2 iEw.2 iEa.2 iEF.2 (c2 := -qw) (c3 := -qa) (c4 := d)
      rw [abs_neg, abs_neg] at htri
      have m1 := mul_le_mul_of_nonneg_left hcol_wk_y0 (abs_nonneg qw)
      have m2 := mul_le_mul_of_nonneg_left hcol_amp_y0 (abs_nonneg qa)
      have m3 := mul_le_mul_of_nonneg_left hcol_Fa_y0 (abs_nonneg d)
      have h1 : |qw| * (N_col.eval a / P) + |qa| * (N_col.eval a / P) ≤ N_base.eval a * Qcoef / P := by
        have e : |qw| * (N_col.eval a / P) + |qa| * (N_col.eval a / P) = N_col.eval a * Qcoef / P := by
          simp only [Qcoef]; ring
        rw [e]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNcol_le hQ0) hP0.le
      have h2 : |d| * (N_col.eval a * P) ≤ N_base.eval a * P * |d| := by
        have := mul_le_mul_of_nonneg_right hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
        linarith only [this]
      linarith only [htri, m1, m2, m3, h1, h2]
    -- Assertion 7: under `|d| ≤ Nd(a) * Δ / P`, `xNuMass a ν DWu ≤ N_nu.eval a * μ * P * Δ` and `xNuNorm a ν DWu ≤ N_nu.eval a * √μ * P * Δ`
    have h7_nu : |d| ≤ Nd.eval a * Δ / P →
        xNuMass a ν DWu ≤ N_nu.eval a * μ * P * Δ ∧ xNuNorm a ν DWu ≤ N_nu.eval a * √μ * P * Δ := by
      intro hd_le
      have ha_nu : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha800, hν2]
      have hDVu_env : ∀ x ≥ 0, |DVu x| ≤ (N_raw.eval a * P * Δ) * (1 + x) ^ 4 := by
        intro x hx
        have h1 : |gVu x| ≤ N_raw.eval a * (1 + x) ^ 4 :=
          le_trans (le_add_of_nonneg_right (abs_nonneg (gVv x))) (hraw_env x hx)
        unfold gVu at h1; rw [abs_div, abs_of_pos hPΔ_pos, div_le_iff₀ hPΔ_pos] at h1
        linarith only [h1]
      have hNraw0 := N_raw.eval_nonneg ha0.le
      have hDVu_im : IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioi 0) := by
        have hdom : IntegrableOn (fun x : ℝ => (N_raw.eval a * P * Δ) * ((1 + x) ^ 4 * gw 1 x)) (Ioi 0) := by
          let n : ℕ := 4
          have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
          exact (h.congr_fun (fun x _ => by simp only [Real.rpow_natCast, n]) measurableSet_Ioi).const_mul _
        refine hdom.mono' ((continuous_abs.comp hDVu_cont).mul (by unfold gwNu; fun_prop)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have hgw_pos : 0 < gwNu a ν x := Real.exp_pos _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hgw_pos.le)]
        have hgw : gwNu a ν x ≤ gw 1 x := by
          unfold gwNu gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, ha_nu]
        calc |DVu x| * gwNu a ν x ≤ ((N_raw.eval a * P * Δ) * (1 + x) ^ 4) * gw 1 x :=
              mul_le_mul (hDVu_env x hx0) hgw hgw_pos.le (by positivity)
          _ = (N_raw.eval a * P * Δ) * ((1 + x) ^ 4 * gw 1 x) := by ring
      have hDVu_in : IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioi 0) := by
        have h := integrableOn_poly_sq_of_envelope ha_nu (by positivity : 0 ≤ N_raw.eval a * P * Δ)
          (k := 0) hDVu_cont.aestronglyMeasurable hDVu_env
        simpa only [pow_zero, one_mul, gwNu, gw] using h
      have mDVu : AEStronglyMeasurable DVu (volume.restrict (Ioi 0)) := hDVu_cont.aestronglyMeasurable
      have mDFa : AEStronglyMeasurable (dilOp (refFaU ν β)) (volume.restrict (Ioi 0)) := hDFa_cU.aestronglyMeasurable
      constructor
      · have hcongr : xNuMass a ν DWu = xNuMass a ν (fun x => DVu x + -qw * dilOp (S.chiU .weak) x +
            -qa * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x) := by
          unfold xNuMass; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [(hDW_eq x (mem_Ioi.mp hx).le).1]
        rw [hcongr]
        have htri := xNuMass_linComb4_le hDVu_im hDw_im hDa_im hDFa_im mDVu hDw_mU hDa_mU mDFa
          (c2 := -qw) (c3 := -qa) (c4 := d)
        rw [abs_neg, abs_neg] at htri
        have m1 := mul_le_mul_of_nonneg_left hDw_mass (abs_nonneg qw)
        have m2 := mul_le_mul_of_nonneg_left hDa_mass (abs_nonneg qa)
        have m3 := mul_le_mul_of_nonneg_left hDFa_mass (abs_nonneg d)
        have hQ_term : Qcoef * (N_pin.eval a * μ) ≤ N_res.eval a * N_pin.eval a * μ * P * Δ := by
          have := mul_le_mul_of_nonneg_right hres_Q (mul_nonneg (N_pin.eval_nonneg ha0.le) hμ0.le)
          linarith only [this]
        have hd_term : |d| * (N_Fa.eval a * μ * P ^ 2) ≤ Nd.eval a * N_Fa.eval a * μ * P * Δ := by
          have h1 := mul_le_mul_of_nonneg_right hd_le
            (by have := N_Fa.eval_nonneg ha0.le; positivity : 0 ≤ N_Fa.eval a * μ * P ^ 2)
          have he : Nd.eval a * Δ / P * (N_Fa.eval a * μ * P ^ 2) = Nd.eval a * N_Fa.eval a * μ * P * Δ := by
            field_simp [hP0.ne']
          linarith only [h1, he]
        simp only [N_nu, PosPoly.eval_add, PosPoly.eval_mul]
        have hsum : (|qw| + |qa|) * (N_pin.eval a * μ) = Qcoef * (N_pin.eval a * μ) := rfl
        linarith only [htri, hraw_mass, m1, m2, m3, hQ_term, hd_term, hsum]
      · have hcongr : xNuNorm a ν DWu = xNuNorm a ν (fun x => DVu x + -qw * dilOp (S.chiU .weak) x +
            -qa * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x) := by
          rw [xNuNorm_eq_xNorm, xNuNorm_eq_xNorm]; unfold xNorm
          exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [(hDW_eq x (mem_Ioi.mp hx).le).1])
        rw [hcongr]
        have htri := xNorm_linComb4_le (b := a / ν) hDVu_in hDw_in hDa_in hDFa_in mDVu hDw_mU hDa_mU mDFa
          (c2 := -qw) (c3 := -qa) (c4 := d)
        simp only [abs_neg, ← xNuNorm_eq_xNorm] at htri
        have m1 := mul_le_mul_of_nonneg_left hDw_norm (abs_nonneg qw)
        have m2 := mul_le_mul_of_nonneg_left hDa_norm (abs_nonneg qa)
        have m3 := mul_le_mul_of_nonneg_left hDFa_norm (abs_nonneg d)
        have hQ_term : Qcoef * (N_pin.eval a * √μ) ≤ N_res.eval a * N_pin.eval a * √μ * P * Δ := by
          have := mul_le_mul_of_nonneg_right hres_Q (mul_nonneg (N_pin.eval_nonneg ha0.le) (Real.sqrt_nonneg μ))
          linarith only [this]
        have hd_term : |d| * (N_Fa.eval a * √μ * P ^ 2) ≤ Nd.eval a * N_Fa.eval a * √μ * P * Δ := by
          have h1 := mul_le_mul_of_nonneg_right hd_le
            (by have := N_Fa.eval_nonneg ha0.le; positivity : 0 ≤ N_Fa.eval a * √μ * P ^ 2)
          have he : Nd.eval a * Δ / P * (N_Fa.eval a * √μ * P ^ 2) = Nd.eval a * N_Fa.eval a * √μ * P * Δ := by
            field_simp [hP0.ne']
          linarith only [h1, he]
        simp only [N_nu, PosPoly.eval_add, PosPoly.eval_mul]
        have hsum : (|qw| + |qa|) * (N_pin.eval a * √μ) = Qcoef * (N_pin.eval a * √μ) := rfl
        linarith only [htri, hraw_norm, m1, m2, m3, hQ_term, hd_term, hsum]
    -- Upgrade `N_base` and `N_nu` to `N_tot`
    have hfrakB0 : 0 ≤ frakB := by simp only [frakB]; positivity
    refine ⟨h1_prep.trans (mul_le_mul_of_nonneg_right hNbase_le hfrakB0),
      h2_momq,
      fun x hx => (h3_env x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hfrakB0) (by positivity)),
      h4_xt.trans (mul_le_mul_of_nonneg_right hNbase_le (by positivity)),
      fun x hx => (h5_env x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le (by positivity)) (sq_nonneg _)),
      h6_y0.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hQ0) hP0.le))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hP0.le) (abs_nonneg d))),
      fun hd => ?_⟩
    obtain ⟨hm, hn⟩ := h7_nu hd
    exact ⟨hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNnu_le hμ0.le) hP0.le) hΔ_pos.le),
      hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNnu_le (Real.sqrt_nonneg _)) hP0.le) hΔ_pos.le)⟩
  · -- Vacuous case `ρ < 2`: `ChartCtx` already implies `2 ≤ ρ`!
    refine ⟨PosPoly.const 1 one_pos, βmin, le_rfl, fun _ => ⟨PosPoly.const 1 one_pos,
      fun F₀ T₀ F T τmax y s₀ s₁ hctx => absurd (two_le_rho_of_chartCtx hctx) hρ2⟩⟩

end ThermoBlowup.Dyn.VI
