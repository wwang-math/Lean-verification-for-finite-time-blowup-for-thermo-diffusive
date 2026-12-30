/-
Copyright (c) 2026. All rights reserved.

# Theorem `innerfinitev4:theorem`, part 1: inner operator `S_in`, Agmon weights, and cutoff parametrix

Builds the operator-level machinery for **Theorem `innerfinitev4:theorem`** (paper lines 8235–8544)
for every `ν ∈ [1/2, 1]` (including `ν = 1`):

* **Inner Birman–Schwinger operator (`innerSin`, `innerSin_eq_S_raw_Omega`)**: defines
  `S_in(Ω) = w G_Ω (I - q R_Ω) w` on `L²(ℝ)` (`Ω ∈ Complex.slitPlane`), proves the exact identity
  `innerSin ν Ω = InnerCount.S_raw_Omega Ω ν⁻¹`, and records the sector norm bounds
  `‖G_Ω‖ ≤ 2 / |Ω|`, `‖R_Ω‖ ≤ 2 / |Ω|` on `Re Ω ≥ -(1/16)|Ω|`, `|Ω| > 0`;
* **Smooth bounded Agmon weights & weighted `H²` coercivity (`agmonPhi`, `weighted_ibp_d2Op`,
  `weighted_d2_energy`, `model_weighted_bounds`)**: uses a single explicit `C^∞` bounded weight `φ`
  with `|φ'| ≤ κ/8`, `φ ≤ κ/8` on `[-Z, Z]`, and `φ ≥ (1/20) κ D` on `|t| ≥ D` to obtain
  `‖e^φ u‖ ≤ 4 κ⁻² e^{κ/8} ‖g‖`, `‖e^φ u'‖ ≤ 4 κ⁻¹ e^{κ/8} ‖g‖` for `u = R_Ω g`, `v = G_Ω g`, and
  `‖e^φ v₂‖ ≤ 8 κ⁻⁴ e^{κ/8} ‖g‖`, `‖e^φ v₂'‖ ≤ 8 κ⁻³ e^{κ/8} ‖g‖` for `v₂ = G_Ω(q R_Ω g)`;
* **Smooth `C²` cutoff parametrix into `ouDomain ha` (`smoothCut`, `cutoff_pullback_ouDomain`,
  `schur_eq_normalized`, `local_bracket_approx`)**: pulls back `χ u` (`χ = 1` on `[-D, D]`,
  `χ = 0` outside `[-2D, 2D]`) via `gaugeU.symm` into `ouDomain ha` using `AdjointRow.ouGen_adjoint`
  and `commonOp_eq_dil`, computes the exact normalized residuals `F_β(χ u) - g` and `T_β(χ v) - g`,
  and bounds `‖G_β(I - q_β R_β)g - χ G_Ω(I - q R_Ω)g‖` for all `g` supported in `[-Z, Z]`.
-/
import ThermoBlowup.SpecChain6
import ThermoBlowup.InnerCountA3
import ThermoBlowup.AdjointRow
import ThermoBlowup.FuelTail

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Section 1: Inner operator `S_in(Ω)` and sector square-root bounds -/

section InnerOp

/-- **The inner Birman–Schwinger operator** `S_in(Ω) = w G_Ω (I - q R_Ω) w` on `L²(ℝ)`
(paper line 8247), with `R_Ω = (-∂_η² + q + Ω/ν)⁻¹`, `G_Ω = (-∂_η² + Ω)⁻¹`. -/
noncomputable def innerSin (ν : ℝ) (Ω : ℂ) : L2R →L[ℂ] L2R :=
  InnerCount.wMult * InnerCount.GRes Ω * (1 - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω) *
    InnerCount.wMult

/-- Exact operator identity `G_Ω (I - q R_Ω) = (I + (L - 1) Ω G_Ω) R_Ω = innerM L Ω`
for every `L > 0` and `Ω ∈ Complex.slitPlane`. -/
lemma innerM_eq_GRes_sub {L : ℝ} (hL : 0 < L) {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    InnerCount.innerM L Ω = InnerCount.GRes Ω * (1 - InnerCount.qMult * InnerCount.ROmega L Ω) := by
  ext1 g
  set u : InnerCount.H2Domain := ⟨InnerCount.ROmega L Ω g, InnerCount.ROmega_mem_H2 hL hΩ g⟩
  have hR := InnerCount.ROmega_right hL hΩ g
  have heq : Ω • (u : L2R) - InnerCount.d2Op u =
      (g - InnerCount.qMult (u : L2R)) - ((((L : ℂ) - 1) * Ω) • (u : L2R)) := by
    have h1 : ((L : ℂ) * Ω) • (u : L2R) - (InnerCount.d2Op u - InnerCount.qMult (u : L2R)) = g := hR
    have hsplit : (((L : ℂ) - 1) * Ω) • (u : L2R) = ((L : ℂ) * Ω) • (u : L2R) - Ω • (u : L2R) := by
      rw [sub_mul, one_mul, sub_smul]
    rw [hsplit]
    linear_combination (norm := module) h1
  have hG := InnerCount.GRes_left hΩ u
  rw [heq, map_sub, map_smul] at hG
  change (u : L2R) + (((L : ℂ) - 1) * Ω) • InnerCount.GRes Ω (u : L2R) =
    InnerCount.GRes Ω (g - InnerCount.qMult (u : L2R))
  linear_combination (norm := module) -hG

/-- **Exact agreement with Track I**: `innerSin ν Ω = InnerCount.S_raw_Omega Ω ν⁻¹` for every
`ν > 0` and `Ω ∈ Complex.slitPlane`. -/
theorem innerSin_eq_S_raw_Omega {ν : ℝ} (hν : 0 < ν) {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    innerSin ν Ω = InnerCount.S_raw_Omega Ω ν⁻¹ := by
  unfold innerSin InnerCount.S_raw_Omega
  rw [innerM_eq_GRes_sub (inv_pos.mpr hν) hΩ]
  simp only [mul_assoc]

/-- Sector square-root bounds: on `‖Ω‖ > 0` and `Re Ω ≥ -(1/16)‖Ω‖`, we have
`Ω ∈ slitPlane`, `‖slitSqrt Ω‖ = √‖Ω‖`, and `(slitSqrt Ω).re ≥ (1/2) √‖Ω‖`. -/
lemma slitSqrt_sector_bounds {Ω : ℂ} (hΩ0 : 0 < ‖Ω‖) (hre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re) :
    Ω ∈ slitPlane ∧ ‖InnerCount.slitSqrt Ω‖ = Real.sqrt ‖Ω‖ ∧
      (1 / 2 : ℝ) * Real.sqrt ‖Ω‖ ≤ (InnerCount.slitSqrt Ω).re := by
  have hΩmem : Ω ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_cases h : 0 < Ω.re
    · exact Or.inl h
    · right
      intro him
      have hnorm : ‖Ω‖ = |Ω.re| := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
      rw [abs_of_nonpos (not_lt.mp h)] at hnorm
      linarith
  set k := InnerCount.slitSqrt Ω with hkd
  have hk_sq : k ^ 2 = Ω := InnerCount.slitSqrt_sq hΩmem
  have hk_re_pos : 0 < k.re := InnerCount.slitSqrt_re_pos hΩmem
  have hkn : ‖k‖ = Real.sqrt ‖Ω‖ := by
    have h1 : ‖k‖ ^ 2 = ‖Ω‖ := by rw [← norm_pow, hk_sq]
    rw [← h1, Real.sqrt_sq (norm_nonneg k)]
  have hre_sq : Ω.re = k.re ^ 2 - k.im ^ 2 := by
    rw [← hk_sq, sq, Complex.mul_re]; ring
  have hnorm_sq : ‖Ω‖ = k.re ^ 2 + k.im ^ 2 := by
    rw [← hk_sq, norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
  have h2re : 2 * k.re ^ 2 = ‖Ω‖ + Ω.re := by linarith
  have hre_ge : (1 / 2 * Real.sqrt ‖Ω‖) ^ 2 ≤ k.re ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hΩ0.le]
    nlinarith
  have hre_half : (1 / 2 : ℝ) * Real.sqrt ‖Ω‖ ≤ k.re :=
    le_of_pow_le_pow_left₀ (by norm_num) hk_re_pos.le hre_ge
  exact ⟨hΩmem, hkn, hre_half⟩

lemma GRes_norm_sector {Ω : ℂ} (hΩ0 : 0 < ‖Ω‖) (hre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re) :
    ‖InnerCount.GRes Ω‖ ≤ 2 / ‖Ω‖ := by
  obtain ⟨hΩ, hkn, hkre⟩ := slitSqrt_sector_bounds hΩ0 hre
  have h1 := InnerCount.GRes_norm_le hΩ
  have hspos : 0 < Real.sqrt ‖Ω‖ := Real.sqrt_pos.mpr hΩ0
  have hprod : ‖Ω‖ / 2 ≤ ‖InnerCount.slitSqrt Ω‖ * (InnerCount.slitSqrt Ω).re := by
    rw [hkn]
    calc ‖Ω‖ / 2 = Real.sqrt ‖Ω‖ * ((1 / 2) * Real.sqrt ‖Ω‖) := by
          rw [← mul_assoc, mul_comm (Real.sqrt ‖Ω‖) (1 / 2), mul_assoc, Real.mul_self_sqrt hΩ0.le]
          ring
      _ ≤ Real.sqrt ‖Ω‖ * (InnerCount.slitSqrt Ω).re := mul_le_mul_of_nonneg_left hkre hspos.le
  refine h1.trans ?_
  rw [show (2 : ℝ) / ‖Ω‖ = (‖Ω‖ / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) hprod

lemma ROmega_norm_sector {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Ω : ℂ}
    (hΩ0 : 0 < ‖Ω‖) (hre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re) :
    ‖InnerCount.ROmega ν⁻¹ Ω‖ ≤ 2 / ‖Ω‖ := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hLΩ0 : 0 < ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]; positivity
  have hLΩre : -(1 / 16 : ℝ) * ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ ≤ (((ν⁻¹ : ℝ) : ℂ) * Ω).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, Complex.re_ofReal_mul]
    nlinarith
  obtain ⟨hLΩ, hln, hlre⟩ := slitSqrt_sector_bounds hLΩ0 hLΩre
  have h1 := InnerCount.RRes_norm_le hLΩ
  have hspos : 0 < Real.sqrt ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ := Real.sqrt_pos.mpr hLΩ0
  have hprod : ‖Ω‖ / 2 ≤ ‖InnerCount.slitSqrt (((ν⁻¹ : ℝ) : ℂ) * Ω)‖ *
      (InnerCount.slitSqrt (((ν⁻¹ : ℝ) : ℂ) * Ω)).re := by
    rw [hln]
    have hle : ‖Ω‖ ≤ ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
      nlinarith
    calc ‖Ω‖ / 2 ≤ ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ / 2 := by linarith
      _ = Real.sqrt ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ * ((1 / 2) * Real.sqrt ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖) := by
          rw [← mul_assoc, mul_comm (Real.sqrt _) (1 / 2), mul_assoc, Real.mul_self_sqrt hLΩ0.le]
          ring
      _ ≤ Real.sqrt ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ * (InnerCount.slitSqrt (((ν⁻¹ : ℝ) : ℂ) * Ω)).re :=
          mul_le_mul_of_nonneg_left hlre hspos.le
  refine h1.trans ?_
  rw [show (2 : ℝ) / ‖Ω‖ = (‖Ω‖ / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) hprod

end InnerOp

/-! ### Section 2: Smooth bounded Agmon weights and weighted `H²` coercivity -/

section AgmonWeights

/-- Smooth approximation to `max(r, 0)`: `(√(r² + 1) + r) / 2`. -/
noncomputable def agmonH (r : ℝ) : ℝ := (Real.sqrt (r ^ 2 + 1) + r) / 2

/-- Derivative of `agmonH`. -/
noncomputable def agmonH' (r : ℝ) : ℝ := (r / Real.sqrt (r ^ 2 + 1) + 1) / 2

lemma hasDerivAt_agmonH (r : ℝ) : HasDerivAt agmonH (agmonH' r) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * r) r := by
    have := (hasDerivAt_pow 2 r).add_const (1 : ℝ)
    refine this.congr_deriv ?_; simp
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + 1)) (r / Real.sqrt (r ^ 2 + 1)) r := by
    have := h1.sqrt hpos.ne'
    refine this.congr_deriv ?_
    have hsne : Real.sqrt (r ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  exact (h2.add (hasDerivAt_id r)).div_const 2

lemma continuous_agmonH' : Continuous agmonH' := by
  unfold agmonH'
  have hne : ∀ r : ℝ, Real.sqrt (r ^ 2 + 1) ≠ 0 := fun r => (Real.sqrt_pos.mpr (by positivity)).ne'
  fun_prop (disch := assumption)

lemma agmonH_bounds (r : ℝ) :
    0 ≤ agmonH r ∧ r ≤ agmonH r ∧ (r ≤ 0 → agmonH r ≤ 1 / 2) ∧
      0 ≤ agmonH' r ∧ agmonH' r ≤ 1 := by
  have hspos : 0 < Real.sqrt (r ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have habs_le : |r| ≤ Real.sqrt (r ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have h1 : -Real.sqrt (r ^ 2 + 1) ≤ r := by linarith [neg_abs_le r]
  have h2 : r ≤ Real.sqrt (r ^ 2 + 1) := by linarith [le_abs_self r]
  have hle1 : Real.sqrt (r ^ 2 + 1) ≤ |r| + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith [abs_nonneg r]
  refine ⟨by unfold agmonH; linarith, by unfold agmonH; linarith, fun hr0 => ?_, ?_, ?_⟩
  · unfold agmonH
    rw [abs_of_nonpos hr0] at hle1
    linarith
  · unfold agmonH'
    have : -1 ≤ r / Real.sqrt (r ^ 2 + 1) := by rw [le_div_iff₀ hspos]; linarith
    linarith
  · unfold agmonH'
    have : r / Real.sqrt (r ^ 2 + 1) ≤ 1 := by rw [div_le_iff₀ hspos]; linarith
    linarith

/-- Smooth distance to `[-Z, Z]`: `agmonH (t - Z) + agmonH (-t - Z)`. -/
noncomputable def agmonD (Z t : ℝ) : ℝ := agmonH (t - Z) + agmonH (-t - Z)

/-- Derivative of `agmonD Z`. -/
noncomputable def agmonD' (Z t : ℝ) : ℝ := agmonH' (t - Z) - agmonH' (-t - Z)

/-- Smooth bounded Agmon weight `φ(t) = γ κ · (2 D d_Z(t)) / (2 D + d_Z(t))`. -/
noncomputable def agmonPhi (Z D γ κ t : ℝ) : ℝ :=
  γ * κ * (2 * D * agmonD Z t / (2 * D + agmonD Z t))

/-- Derivative of `agmonPhi Z D γ κ`. -/
noncomputable def agmonPhi' (Z D γ κ t : ℝ) : ℝ :=
  γ * κ * (4 * D ^ 2 / (2 * D + agmonD Z t) ^ 2 * agmonD' Z t)

lemma agmonPhi_props {Z D γ κ : ℝ} (_hZ : 0 ≤ Z) (hD : 0 < D) (hγ : 0 ≤ γ) (hκ : 0 < κ) :
    (∀ t, 0 ≤ agmonPhi Z D γ κ t ∧ agmonPhi Z D γ κ t ≤ 2 * γ * κ * D) ∧
    (∀ t, HasDerivAt (agmonPhi Z D γ κ) (agmonPhi' Z D γ κ t) t) ∧
    Continuous (agmonPhi' Z D γ κ) ∧
    (∀ t, |agmonPhi' Z D γ κ t| ≤ γ * κ) ∧
    (∀ t ∈ Icc (-Z) Z, agmonPhi Z D γ κ t ≤ γ * κ) ∧
    (2 * Z ≤ D → ∀ t, D ≤ |t| → (2 / 5 : ℝ) * γ * κ * D ≤ agmonPhi Z D γ κ t) := by
  have hd0 : ∀ t, 0 ≤ agmonD Z t := fun t =>
    add_nonneg (agmonH_bounds (t - Z)).1 (agmonH_bounds (-t - Z)).1
  have hden : ∀ t, 0 < 2 * D + agmonD Z t := fun t => by linarith [hd0 t]
  have hd_deriv : ∀ t, HasDerivAt (agmonD Z) (agmonD' Z t) t := fun t => by
    have h1 : HasDerivAt (fun s => agmonH (s - Z)) (agmonH' (t - Z)) t := by
      have := (hasDerivAt_agmonH (t - Z)).comp t ((hasDerivAt_id t).sub_const Z)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s => agmonH (-s - Z)) (-agmonH' (-t - Z)) t := by
      have := (hasDerivAt_agmonH (-t - Z)).comp t ((hasDerivAt_id t).neg.sub_const Z)
      refine this.congr_deriv ?_; ring
    exact (h1.add h2).congr_deriv (by unfold agmonD'; ring)
  have hd'_bd : ∀ t, |agmonD' Z t| ≤ 1 := fun t => by
    have h1 := agmonH_bounds (t - Z)
    have h2 := agmonH_bounds (-t - Z)
    unfold agmonD'; rw [abs_le]; constructor <;> linarith
  have hcont_d : Continuous (agmonD Z) :=
    continuous_iff_continuousAt.mpr fun t => (hd_deriv t).continuousAt
  have hcont_d' : Continuous (agmonD' Z) := by
    unfold agmonD'
    exact (continuous_agmonH'.comp (continuous_id.sub continuous_const)).sub
      (continuous_agmonH'.comp (continuous_neg.sub continuous_const))
  refine ⟨fun t => ?_, fun t => ?_, ?_, fun t => ?_, fun t ht => ?_, fun h2ZD t ht => ?_⟩
  · unfold agmonPhi
    have hfrac : 0 ≤ 2 * D * agmonD Z t / (2 * D + agmonD Z t) :=
      div_nonneg (mul_nonneg (by positivity) (hd0 t)) (hden t).le
    have hfrac_le : 2 * D * agmonD Z t / (2 * D + agmonD Z t) ≤ 2 * D := by
      rw [div_le_iff₀ (hden t)]; nlinarith [hd0 t]
    exact ⟨by positivity, by nlinarith [mul_nonneg hγ hκ.le]⟩
  · unfold agmonPhi agmonPhi'
    have hnum : HasDerivAt (fun s => 2 * D * agmonD Z s) (2 * D * agmonD' Z t) t :=
      (hd_deriv t).const_mul (2 * D)
    have hden_d : HasDerivAt (fun s => 2 * D + agmonD Z s) (agmonD' Z t) t :=
      (hd_deriv t).const_add (2 * D)
    have hq := (hnum.div hden_d (hden t).ne').const_mul (γ * κ)
    refine hq.congr_deriv ?_
    have hne : 2 * D + agmonD Z t ≠ 0 := (hden t).ne'
    field_simp; ring
  · unfold agmonPhi'
    have hne : ∀ t, (2 * D + agmonD Z t) ^ 2 ≠ 0 := fun t => pow_ne_zero 2 (hden t).ne'
    fun_prop (disch := assumption)
  · unfold agmonPhi'
    rw [abs_mul, abs_of_nonneg (mul_nonneg hγ hκ.le), abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) (sq_nonneg _))]
    have h1 : 4 * D ^ 2 / (2 * D + agmonD Z t) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (hden t))]
      nlinarith [hd0 t]
    have h2 : 4 * D ^ 2 / (2 * D + agmonD Z t) ^ 2 * |agmonD' Z t| ≤ 1 :=
      calc _ ≤ 1 * 1 := mul_le_mul h1 (hd'_bd t) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith [mul_nonneg hγ hκ.le]
  · unfold agmonPhi
    have hd1 : agmonD Z t ≤ 1 := by
      unfold agmonD
      have h1 := (agmonH_bounds (t - Z)).2.2.1 (by linarith [ht.2])
      have h2 := (agmonH_bounds (-t - Z)).2.2.1 (by linarith [ht.1])
      linarith
    have hfrac : 2 * D * agmonD Z t / (2 * D + agmonD Z t) ≤ 1 := by
      rw [div_le_one (hden t)]
      nlinarith [hd0 t]
    nlinarith [mul_nonneg hγ hκ.le]
  · unfold agmonPhi
    have hd_ge : D / 2 ≤ agmonD Z t := by
      unfold agmonD
      have h1 := (agmonH_bounds (t - Z)).2.1
      have h2 := (agmonH_bounds (-t - Z)).2.1
      have h3 := (agmonH_bounds (t - Z)).1
      have h4 := (agmonH_bounds (-t - Z)).1
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht; linarith
      · rw [abs_of_nonpos ht0] at ht; linarith
    have hfrac : (2 / 5 : ℝ) * D ≤ 2 * D * agmonD Z t / (2 * D + agmonD Z t) := by
      rw [le_div_iff₀ (hden t)]
      nlinarith [hd0 t]
    have hgk : 0 ≤ γ * κ := mul_nonneg hγ hκ.le
    calc (2 / 5 : ℝ) * γ * κ * D = γ * κ * ((2 / 5 : ℝ) * D) := by ring
      _ ≤ γ * κ * (2 * D * agmonD Z t / (2 * D + agmonD Z t)) :=
          mul_le_mul_of_nonneg_left hfrac hgk

/-- Multiplication by `e^{φ}` on `L²(ℝ)` for a bounded measurable real weight `φ`. -/
noncomputable def expMult (φ : ℝ → ℝ) (hφm : Measurable φ) {M : ℝ} (hM : ∀ t, |φ t| ≤ M) :
    L2R →L[ℂ] L2R :=
  InnerCount.multOp (fun t => Real.exp (φ t)) (Real.continuous_exp.measurable.comp hφm)
    (Real.exp M) (Real.exp_pos M).le fun t => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM t))

lemma expMult_ae (φ : ℝ → ℝ) (hφm : Measurable φ) {M : ℝ} (hM : ∀ t, |φ t| ≤ M) (g : L2R) :
    (expMult φ hφm hM g : ℝ → ℂ) =ᵐ[volume] fun t => ((Real.exp (φ t) : ℝ) : ℂ) * g t :=
  InnerCount.multOp_ae _ _ _ g

/-- **Weighted integration by parts on `H²(ℝ)`**: for any `u ∈ H²(ℝ)` and bounded `C¹` real `φ`
with bounded derivative `φ'`:
`⟪e^{2φ} u, ∂²u⟫ = -‖e^φ u'‖² - 2 ⟪φ' e^φ u, e^φ u'⟫`. -/
theorem weighted_ibp_d2Op (u : InnerCount.H2Domain) {φ φ' : ℝ → ℝ} {M K : ℝ}
    (hφd : ∀ t, HasDerivAt φ (φ' t) t) (hφ'c : Continuous φ')
    (hφ0 : ∀ t, 0 ≤ φ t) (hφM : ∀ t, φ t ≤ M) (hφ'K : ∀ t, |φ' t| ≤ K) :
    have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφd t).continuousAt
    have hφabs : ∀ t, |φ t| ≤ M := fun t => by rw [abs_of_nonneg (hφ0 t)]; exact hφM t
    have h2φabs : ∀ t, |2 * φ t| ≤ 2 * M := fun t => by
      rw [abs_of_nonneg (by linarith [hφ0 t])]; linarith [hφM t]
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hφ'K 0)
    ⟪expMult (fun t => 2 * φ t) (measurable_const.mul hφc.measurable) h2φabs (u : L2R),
        InnerCount.d2Op u⟫_ℂ =
      -((‖expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)‖ ^ 2 : ℝ) : ℂ) -
        2 * ⟪InnerCount.multOp φ' hφ'c.measurable K hK0 hφ'K
              (expMult φ hφc.measurable hφabs (u : L2R)),
            expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)⟫_ℂ := by
  intro hφc hφabs h2φabs hK0
  have hu := InnerCount.h2Rep_spec u
  set f := InnerCount.h2Rep u
  set f' := InnerCount.h2Deriv u
  set f'' := InnerCount.h2Deriv2 u
  set w : ℝ → ℂ := fun t => ((Real.exp (2 * φ t) : ℝ) : ℂ) * conj (f t)
  set w' : ℝ → ℂ := fun t => ((Real.exp (2 * φ t) : ℝ) : ℂ) *
    (conj (f' t) + ((2 * φ' t : ℝ) : ℂ) * conj (f t))
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  have he2M : ∀ t, Real.exp (2 * φ t) ≤ Real.exp (2 * M) := fun t =>
    Real.exp_le_exp.mpr (by linarith [hφM t])
  have hf2 : MemLp f 2 volume := InnerCount.h2Rep_memLp u
  have hcf2 : MemLp (fun t => conj (f t)) 2 volume :=
    (memLp_congr_norm hf2.aestronglyMeasurable.star hf2.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)).mpr hf2
  have hcf'2 : MemLp (fun t => conj (f' t)) 2 volume :=
    (memLp_congr_norm hu.2.1.aestronglyMeasurable.star hu.2.1.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)).mpr hu.2.1
  have hw2 : MemLp w 2 volume := by
    refine (hcf2.norm.const_mul (Real.exp (2 * M))).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hφc))).aestronglyMeasurable).mul
        hcf2.aestronglyMeasurable
    · simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (he2M t) (norm_nonneg _)
  have hw'2 : MemLp w' 2 volume := by
    have hsm : AEStronglyMeasurable w' volume :=
      ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hφc))).aestronglyMeasurable).mul
        (hcf'2.aestronglyMeasurable.add
          ((Complex.continuous_ofReal.comp (continuous_const.mul hφ'c)).aestronglyMeasurable.mul
            hcf2.aestronglyMeasurable))
    have hdom : MemLp (fun t => Real.exp (2 * M) * (‖f' t‖ + 2 * K * ‖f t‖)) 2 volume :=
      (hu.2.1.norm.add (hf2.norm.const_mul (2 * K))).const_mul (Real.exp (2 * M))
    refine hdom.mono' hsm (Eventually.of_forall fun t => ?_)
    simp only [w', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (he2M t) ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_conj]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ'K t) (by norm_num)) (norm_nonneg _)
  have hw_ac : ∀ a b : ℝ, w b - w a = ∫ t in a..b, w' t := by
    intro a b
    have hder : ∀ t, HasDerivAt w (w' t) t := fun t => by
      have he : HasDerivAt (fun s => ((Real.exp (2 * φ s) : ℝ) : ℂ))
          (((Real.exp (2 * φ t) * (2 * φ' t) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => Real.exp (2 * φ s)) (Real.exp (2 * φ t) * (2 * φ' t)) t :=
          ((hφd t).const_mul 2).exp
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      have hcf : HasDerivAt (fun s => conj (f s)) (conj (f' t)) t :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hu.2.2.2.1 t)
      refine (he.mul hcf).congr_deriv ?_
      simp only [w']; push_cast; ring
    have hc : Continuous w' := by
      unfold w'
      have hf'c := InnerCount.h2Deriv_continuous u
      have hfc := InnerCount.h2Rep_continuous u
      exact (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul hφc))).mul
        ((Complex.conjCLE.continuous.comp hf'c).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul hφ'c)).mul
            (Complex.conjCLE.continuous.comp hfc)))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hc.intervalIntegrable a b)).symm
  have h1 : Integrable (fun t => w' t * f' t) volume :=
    InnerCount.integrable_mul_of_memLp_two hw'2 hu.2.1
  have h2 : Integrable (fun t => w t * f'' t) volume :=
    InnerCount.integrable_mul_of_memLp_two hw2 hu.2.2.1
  have hibp : ∀ n : ℕ, ∫ t in (-(n : ℝ))..(n : ℝ), (w' t * f' t + w t * f'' t) =
      w n * f' n - w (-(n : ℝ)) * f' (-(n : ℝ)) := fun n =>
    InnerCount.ibp_ac_interval (InnerCount.memLp_two_intervalIntegrable hw'2)
      (InnerCount.memLp_two_intervalIntegrable hu.2.2.1) hw_ac hu.2.2.2.2
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim_int : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..(n : ℝ), (w' t * f' t + w t * f'' t))
      atTop (𝓝 (∫ t, (w' t * f' t + w t * f'' t))) :=
    intervalIntegral_tendsto_integral (h1.add h2)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_bd : Tendsto (fun n : ℕ => w n * f' n - w (-(n : ℝ)) * f' (-(n : ℝ))) atTop (𝓝 0) := by
    have hwn_bd : ∀ t, ‖w t * f' t‖ ≤ Real.exp (2 * M) * (‖f t‖ * ‖f' t‖) := fun t => by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_conj]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (he2M t) (by positivity)
    have ht0 : Tendsto (fun n : ℕ => w n * f' n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htop : Tendsto (fun n : ℕ => Real.exp (2 * M) * (‖f n‖ * ‖f' n‖)) atTop (𝓝 0) := by
        have hfa := (tendsto_zero_iff_norm_tendsto_zero.mp (InnerCount.h2Rep_tendsto_zero u).1).comp
          tendsto_natCast_atTop_atTop
        have hf'a := (tendsto_zero_iff_norm_tendsto_zero.mp (InnerCount.h2Deriv_tendsto_zero u).1).comp
          tendsto_natCast_atTop_atTop
        simpa using (hfa.mul hf'a).const_mul (Real.exp (2 * M))
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hwn_bd n) htop
    have hb0 : Tendsto (fun n : ℕ => w (-(n : ℝ)) * f' (-(n : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbot : Tendsto (fun n : ℕ => Real.exp (2 * M) * (‖f (-(n : ℝ))‖ * ‖f' (-(n : ℝ))‖))
          atTop (𝓝 0) := by
        have hfa := (tendsto_zero_iff_norm_tendsto_zero.mp (InnerCount.h2Rep_tendsto_zero u).2).comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        have hf'a := (tendsto_zero_iff_norm_tendsto_zero.mp (InnerCount.h2Deriv_tendsto_zero u).2).comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        simpa using (hfa.mul hf'a).const_mul (Real.exp (2 * M))
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hwn_bd (-(n : ℝ))) hbot
    simpa using ht0.sub hb0
  have hzero : ∫ t, (w' t * f' t + w t * f'' t) = 0 :=
    tendsto_nhds_unique hlim_int (hlim_bd.congr fun n => (hibp n).symm)
  rw [integral_add h1 h2] at hzero
  -- Express each term as an inner product in `L2R`
  have eL : ⟪expMult (fun t => 2 * φ t) (measurable_const.mul hφc.measurable) h2φabs (u : L2R),
      InnerCount.d2Op u⟫_ℂ = ∫ t, w t * f'' t := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [expMult_ae (fun t => 2 * φ t) _ h2φabs (u : L2R), hu.1,
      InnerCount.d2Op_ae u] with t h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [w]; ring
  have eR1 : ((‖expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)‖ ^ 2 : ℝ) : ℂ) =
      ∫ t, ((Real.exp (2 * φ t) : ℝ) : ℂ) * (conj (f' t) * f' t) := by
    have hsq : ((‖expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)‖ ^ 2 : ℝ) : ℂ) =
        ⟪expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u),
          expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hsq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [expMult_ae φ _ hφabs (InnerCount.h2DerivLp u),
      InnerCount.h2DerivLp_ae u] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have he : ((Real.exp (φ t) : ℝ) : ℂ) * ((Real.exp (φ t) : ℝ) : ℂ) =
        ((Real.exp (2 * φ t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show φ t + φ t = 2 * φ t by ring]
    linear_combination (conj (f' t) * f' t) * he
  have eR2 : ⟪InnerCount.multOp φ' hφ'c.measurable K hK0 hφ'K
        (expMult φ hφc.measurable hφabs (u : L2R)),
      expMult φ hφc.measurable hφabs (InnerCount.h2DerivLp u)⟫_ℂ =
      ∫ t, ((Real.exp (2 * φ t) : ℝ) : ℂ) * (((φ' t : ℝ) : ℂ) * conj (f t) * f' t) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [InnerCount.multOp_ae hφ'c.measurable hK0 hφ'K _,
      expMult_ae φ _ hφabs (u : L2R), expMult_ae φ _ hφabs (InnerCount.h2DerivLp u),
      hu.1, InnerCount.h2DerivLp_ae u] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, RCLike.inner_apply, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have he : ((Real.exp (φ t) : ℝ) : ℂ) * ((Real.exp (φ t) : ℝ) : ℂ) =
        ((Real.exp (2 * φ t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show φ t + φ t = 2 * φ t by ring]
    linear_combination (((φ' t : ℝ) : ℂ) * conj (f t) * f' t) * he
  have hsum_w' : ∫ t, w' t * f' t =
      (∫ t, ((Real.exp (2 * φ t) : ℝ) : ℂ) * (conj (f' t) * f' t)) +
        2 * ∫ t, ((Real.exp (2 * φ t) : ℝ) : ℂ) * (((φ' t : ℝ) : ℂ) * conj (f t) * f' t) := by
    have hi1 : Integrable (fun t => ((Real.exp (2 * φ t) : ℝ) : ℂ) * (conj (f' t) * f' t)) volume := by
      refine (hcf'2.integrable_mul hu.2.1).norm.const_mul (Real.exp (2 * M)) |>.mono' ?_
        (Eventually.of_forall fun t => ?_)
      · exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul hφc))).aestronglyMeasurable).mul
          (hcf'2.aestronglyMeasurable.mul hu.2.1.aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (he2M t) (norm_nonneg _)
    have hi2 : Integrable (fun t => ((Real.exp (2 * φ t) : ℝ) : ℂ) *
        (((φ' t : ℝ) : ℂ) * conj (f t) * f' t)) volume := by
      refine ((hcf2.integrable_mul hu.2.1).norm.const_mul (Real.exp (2 * M) * K)).mono' ?_
        (Eventually.of_forall fun t => ?_)
      · exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul hφc))).aestronglyMeasurable).mul
          (((Complex.continuous_ofReal.comp hφ'c).aestronglyMeasurable.mul
            hcf2.aestronglyMeasurable).mul hu.2.1.aestronglyMeasurable)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (2 * φ t) * (|φ' t| * ‖conj (f t)‖ * ‖f' t‖)
            = (Real.exp (2 * φ t) * |φ' t|) * ‖conj (f t) * f' t‖ := by rw [norm_mul]; ring
          _ ≤ (Real.exp (2 * M) * K) * ‖conj (f t) * f' t‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (he2M t) (hφ'K t) (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [w']; push_cast; ring
  rw [eL, eR1, eR2]
  linear_combination hzero - hsum_w'

/-- **Weighted coercivity on `H²(ℝ)`**: for `u ∈ H²(ℝ)`, `ℓ` with `Re ℓ ≥ (1/2)‖ℓ‖ > 0`, bounded
`C¹` weight `φ` with `|φ'| ≤ (1/8)‖ℓ‖`, and bounded measurable `Q ≥ 0`:
if `g = ℓ² u - ∂²u + Q u`, then `‖e^φ u‖ ≤ (4/‖ℓ‖²)‖e^φ g‖` and `‖e^φ u'‖ ≤ (4/‖ℓ‖)‖e^φ g‖`. -/
theorem weighted_d2_energy (u : InnerCount.H2Domain) {ℓ : ℂ} (hℓ0 : 0 < ‖ℓ‖)
    (hℓre : (1 / 2 : ℝ) * ‖ℓ‖ ≤ ℓ.re) {φ φ' : ℝ → ℝ} {M : ℝ}
    (hφd : ∀ t, HasDerivAt φ (φ' t) t) (hφ'c : Continuous φ')
    (hφ0 : ∀ t, 0 ≤ φ t) (hφM : ∀ t, φ t ≤ M) (hφ'b : ∀ t, |φ' t| ≤ (1 / 8 : ℝ) * ‖ℓ‖)
    {Q : ℝ → ℝ} (hQm : Measurable Q) {Qmax : ℝ} (hQ0 : ∀ t, 0 ≤ Q t) (hQb : ∀ t, Q t ≤ Qmax) :
    have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφd t).continuousAt
    have hφabs : ∀ t, |φ t| ≤ M := fun t => by rw [abs_of_nonneg (hφ0 t)]; exact hφM t
    have hQmax : 0 ≤ Qmax := le_trans (hQ0 0) (hQb 0)
    have hQabs : ∀ t, |Q t| ≤ Qmax := fun t => by rw [abs_of_nonneg (hQ0 t)]; exact hQb t
    let eφ := expMult φ hφc.measurable hφabs
    let g := ℓ ^ 2 • (u : L2R) - InnerCount.d2Op u + InnerCount.multOp Q hQm Qmax hQmax hQabs (u : L2R)
    ‖eφ (u : L2R)‖ ≤ 4 / ‖ℓ‖ ^ 2 * ‖eφ g‖ ∧
      ‖eφ (InnerCount.h2DerivLp u)‖ ≤ 4 / ‖ℓ‖ * ‖eφ g‖ := by
  intro hφc hφabs hQmax hQabs eφ g
  have h2φabs : ∀ t, |2 * φ t| ≤ 2 * M := fun t => by
    rw [abs_of_nonneg (by linarith [hφ0 t])]; linarith [hφM t]
  set e2φ := expMult (fun t => 2 * φ t) (measurable_const.mul hφc.measurable) h2φabs
  set dφ := InnerCount.multOp φ' hφ'c.measurable ((1 / 8 : ℝ) * ‖ℓ‖) (by positivity) hφ'b
  set qM := InnerCount.multOp Q hQm Qmax hQmax hQabs
  have hibp := weighted_ibp_d2Op u hφd hφ'c hφ0 hφM hφ'b
  have he2_inner : ∀ x y : L2R, ⟪e2φ x, y⟫_ℂ = ⟪eφ x, eφ y⟫_ℂ := fun x y => by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [expMult_ae (fun t => 2 * φ t) _ h2φabs x,
      expMult_ae φ _ hφabs x, expMult_ae φ _ hφabs y] with t h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have he : ((Real.exp (φ t) : ℝ) : ℂ) * ((Real.exp (φ t) : ℝ) : ℂ) =
        ((Real.exp (2 * φ t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show φ t + φ t = 2 * φ t by ring]
    linear_combination (conj (x t) * y t) * he.symm
  have hQ_inner : ∃ rq : ℝ, 0 ≤ rq ∧ ⟪e2φ (u : L2R), qM (u : L2R)⟫_ℂ = (rq : ℂ) := by
    rw [he2_inner]
    have hcomm : eφ (qM (u : L2R)) = qM (eφ (u : L2R)) := by
      apply Lp.ext
      filter_upwards [expMult_ae φ _ hφabs (qM (u : L2R)), InnerCount.multOp_ae hQm hQmax hQabs (u : L2R),
        InnerCount.multOp_ae hQm hQmax hQabs (eφ (u : L2R)), expMult_ae φ _ hφabs (u : L2R)] with t h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [hcomm]
    have hint : Integrable (fun t => Q t * ‖(eφ (u : L2R) : ℝ → ℂ) t‖ ^ 2) volume := by
      have hgn : Integrable (fun t => ‖(eφ (u : L2R) : ℝ → ℂ) t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      refine (hgn.const_mul Qmax).mono'
        (hQm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2))
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hQ0 t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hQb t) (sq_nonneg _)
    refine ⟨∫ t, Q t * ‖(eφ (u : L2R) : ℝ → ℂ) t‖ ^ 2,
      integral_nonneg fun t => mul_nonneg (hQ0 t) (sq_nonneg _), ?_⟩
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [InnerCount.multOp_ae hQm hQmax hQabs (eφ (u : L2R))] with t ht
    rw [ht, RCLike.inner_apply]
    have e : conj ((eφ (u : L2R) : ℝ → ℂ) t) * (eφ (u : L2R) : ℝ → ℂ) t =
        ((‖(eφ (u : L2R) : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    push_cast at e ⊢; linear_combination (Q t : ℂ) * e
  obtain ⟨rq, hrq0, hrq⟩ := hQ_inner
  have hpair : ⟪e2φ (u : L2R), g⟫_ℂ =
      ℓ ^ 2 * ((‖eφ (u : L2R)‖ ^ 2 : ℝ) : ℂ) +
        ((‖eφ (InnerCount.h2DerivLp u)‖ ^ 2 + rq : ℝ) : ℂ) +
        2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ := by
    have hself : ⟪e2φ (u : L2R), (u : L2R)⟫_ℂ = ((‖eφ (u : L2R)‖ ^ 2 : ℝ) : ℂ) := by
      rw [he2_inner, inner_self_eq_norm_sq_to_K]; simp
    show ⟪e2φ (u : L2R), ℓ ^ 2 • (u : L2R) - InnerCount.d2Op u + qM (u : L2R)⟫_ℂ = _
    rw [inner_add_right, inner_sub_right, inner_smul_right, hself, hrq]
    have hibp' : ⟪e2φ (u : L2R), InnerCount.d2Op u⟫_ℂ =
        -((‖eφ (InnerCount.h2DerivLp u)‖ ^ 2 : ℝ) : ℂ) -
          2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ := hibp
    rw [hibp', Complex.ofReal_add]; ring
  set nu := ‖eφ (u : L2R)‖
  set nd := ‖eφ (InnerCount.h2DerivLp u)‖
  set ng := ‖eφ g‖
  have hrot : (conj ℓ * ⟪e2φ (u : L2R), g⟫_ℂ).re =
      ℓ.re * (‖ℓ‖ ^ 2 * nu ^ 2 + (nd ^ 2 + rq)) +
        (conj ℓ * (2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ)).re := by
    rw [hpair, mul_add, mul_add, Complex.add_re]
    congr 1
    have hcc : conj ℓ * ℓ = ((‖ℓ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; norm_cast
    have e1 : conj ℓ * (ℓ ^ 2 * ((nu ^ 2 : ℝ) : ℂ)) = ℓ * ((‖ℓ‖ ^ 2 * nu ^ 2 : ℝ) : ℂ) := by
      calc conj ℓ * (ℓ ^ 2 * ((nu ^ 2 : ℝ) : ℂ)) = (conj ℓ * ℓ) * ℓ * ((nu ^ 2 : ℝ) : ℂ) := by ring
        _ = ℓ * ((‖ℓ‖ ^ 2 * nu ^ 2 : ℝ) : ℂ) := by rw [hcc]; push_cast; ring
    rw [e1, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, mul_zero, sub_zero]
    ring
  have hcross : |(conj ℓ * (2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ)).re| ≤
      (1 / 8 : ℝ) * ‖ℓ‖ * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) := by
    have hdn : ‖dφ (eφ (u : L2R))‖ ≤ (1 / 8 : ℝ) * ‖ℓ‖ * nu :=
      (dφ.le_opNorm _).trans (mul_le_mul_of_nonneg_right (InnerCount.norm_multOp_le _ _ _) (norm_nonneg _))
    calc |(conj ℓ * (2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ)).re|
        ≤ ‖conj ℓ * (2 * ⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ)‖ := Complex.abs_re_le_norm _
      _ = 2 * ‖ℓ‖ * ‖⟪dφ (eφ (u : L2R)), eφ (InnerCount.h2DerivLp u)⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_ofNat]; ring
      _ ≤ 2 * ‖ℓ‖ * (‖dφ (eφ (u : L2R))‖ * nd) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
      _ ≤ 2 * ‖ℓ‖ * (((1 / 8 : ℝ) * ‖ℓ‖ * nu) * nd) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn (norm_nonneg _)) (by positivity)
      _ = (1 / 4 : ℝ) * ‖ℓ‖ * ((‖ℓ‖ * nu) * nd) := by ring
      _ ≤ (1 / 8 : ℝ) * ‖ℓ‖ * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) := by
          have hsq : 2 * ((‖ℓ‖ * nu) * nd) ≤ ‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2 := by
            nlinarith [sq_nonneg (‖ℓ‖ * nu - nd)]
          nlinarith
  have hrhs : (conj ℓ * ⟪e2φ (u : L2R), g⟫_ℂ).re ≤ ‖ℓ‖ * (nu * ng) := by
    rw [he2_inner]
    calc (conj ℓ * ⟪eφ (u : L2R), eφ g⟫_ℂ).re
        ≤ ‖conj ℓ * ⟪eφ (u : L2R), eφ g⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖ℓ‖ * ‖⟪eφ (u : L2R), eφ g⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖ℓ‖ * (nu * ng) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hmain : (3 / 8 : ℝ) * ‖ℓ‖ * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) ≤ ‖ℓ‖ * (nu * ng) := by
    have h1 := (abs_le.mp hcross).1
    have h2 : (1 / 2 : ℝ) * ‖ℓ‖ * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) ≤
        ℓ.re * (‖ℓ‖ ^ 2 * nu ^ 2 + (nd ^ 2 + rq)) := by
      have hpos1 : 0 ≤ ‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2 := by positivity
      calc (1 / 2 : ℝ) * ‖ℓ‖ * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2)
          ≤ ℓ.re * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) := mul_le_mul_of_nonneg_right hℓre hpos1
        _ ≤ ℓ.re * (‖ℓ‖ ^ 2 * nu ^ 2 + (nd ^ 2 + rq)) := by nlinarith [hℓre, hℓ0, hrq0]
    linarith
  have henergy : ‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2 ≤ 4 * (nu * ng) := by
    have h1 : (3 / 8 : ℝ) * (‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2) ≤ nu * ng :=
      le_of_mul_le_mul_left (by linarith) hℓ0
    have : 0 ≤ ‖ℓ‖ ^ 2 * nu ^ 2 + nd ^ 2 := by positivity
    linarith
  have hnu : nu ≤ 4 / ‖ℓ‖ ^ 2 * ng := by
    rcases (norm_nonneg (eφ (u : L2R))).eq_or_lt with h0 | hpos
    · show ‖eφ (u : L2R)‖ ≤ _; rw [← h0]; positivity
    · have h1 : (‖ℓ‖ ^ 2 * nu) * nu ≤ (4 * ng) * nu := by nlinarith [sq_nonneg nd]
      have h2 : ‖ℓ‖ ^ 2 * nu ≤ 4 * ng := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hℓ0)]
      exact h2
  have hnd : nd ≤ 4 / ‖ℓ‖ * ng := by
    have hsq : nd ^ 2 ≤ (4 / ‖ℓ‖ * ng) ^ 2 := by
      have h1 : nd ^ 2 ≤ 4 * (nu * ng) := by nlinarith [sq_nonneg nu]
      have h2 : 4 * (nu * ng) ≤ 4 * ((4 / ‖ℓ‖ ^ 2 * ng) * ng) := by
        have hng0 : 0 ≤ ng := norm_nonneg _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnu hng0) (by norm_num)
      have h3 : 4 * ((4 / ‖ℓ‖ ^ 2 * ng) * ng) = (4 / ‖ℓ‖ * ng) ^ 2 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  exact ⟨hnu, hnd⟩

/-- **Weighted tail bounds for `R_Ω g`, `G_Ω g`, and `G_Ω(q R_Ω g)`** (equations
`innerfinitev4:model-tail` and `innerfinitev4:composition-tail`) for any `g` supported in `[-Z, Z]`,
any `ν ∈ [1/2, 1]`, and any `Ω` with `‖Ω‖ > 0` and `Re Ω ≥ -(1/16)‖Ω‖`. -/
theorem model_weighted_bounds {ν Z D : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hZ : 0 ≤ Z) (hD : 0 < D) {Ω : ℂ} (hΩ0 : 0 < ‖Ω‖) (hre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re)
    (g : L2R) (hgsupp : ∀ᵐ t ∂volume, t ∉ Icc (-Z) Z → (g : ℝ → ℂ) t = 0) :
    have hκ : 0 < Real.sqrt ‖Ω‖ := Real.sqrt_pos.mpr hΩ0
    have hφ := agmonPhi_props hZ hD (γ := 1 / 8) (by norm_num) hκ
    have hφc : Continuous (agmonPhi Z D (1 / 8) (Real.sqrt ‖Ω‖)) :=
      continuous_iff_continuousAt.mpr fun t => (hφ.2.1 t).continuousAt
    have hφabs : ∀ t, |agmonPhi Z D (1 / 8) (Real.sqrt ‖Ω‖) t| ≤ 2 * (1 / 8) * Real.sqrt ‖Ω‖ * D :=
      fun t => by rw [abs_of_nonneg (hφ.1 t).1]; exact (hφ.1 t).2
    let eφ := expMult (agmonPhi Z D (1 / 8) (Real.sqrt ‖Ω‖)) hφc.measurable hφabs
    have hΩ : Ω ∈ slitPlane := (slitSqrt_sector_bounds hΩ0 hre).1
    have hL : 0 < ν⁻¹ := inv_pos.mpr (by linarith)
    let u : InnerCount.H2Domain := ⟨InnerCount.ROmega ν⁻¹ Ω g, InnerCount.ROmega_mem_H2 hL hΩ g⟩
    let v : InnerCount.H2Domain := ⟨InnerCount.GRes Ω g, InnerCount.GRes_mem_H2 hΩ g⟩
    let v₂ : InnerCount.H2Domain := ⟨InnerCount.GRes Ω (InnerCount.qMult (u : L2R)),
      InnerCount.GRes_mem_H2 hΩ _⟩
    ‖eφ (u : L2R)‖ ≤ 4 / ‖Ω‖ * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ ∧
    ‖eφ (InnerCount.h2DerivLp u)‖ ≤ 4 / Real.sqrt ‖Ω‖ * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ ∧
    ‖eφ (v : L2R)‖ ≤ 4 / ‖Ω‖ * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ ∧
    ‖eφ (InnerCount.h2DerivLp v)‖ ≤ 4 / Real.sqrt ‖Ω‖ * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ ∧
    ‖eφ (v₂ : L2R)‖ ≤ 8 / ‖Ω‖ ^ 2 * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ ∧
    ‖eφ (InnerCount.h2DerivLp v₂)‖ ≤ 8 / (‖Ω‖ * Real.sqrt ‖Ω‖) * Real.exp (Real.sqrt ‖Ω‖ / 8) * ‖g‖ := by
  intro hκ hφ hφc hφabs eφ hΩ hL u v v₂
  set κ := Real.sqrt ‖Ω‖ with hκd
  have hκ2 : κ ^ 2 = ‖Ω‖ := Real.sq_sqrt hΩ0.le
  -- Bound `‖eφ g‖ ≤ exp(κ/8) ‖g‖` using support in `[-Z, Z]`
  have hge : ‖eφ g‖ ≤ Real.exp (κ / 8) * ‖g‖ := by
    have hL2sq : ∀ x : L2R, ‖x‖ ^ 2 = ∫ t, ‖(x : ℝ → ℂ) t‖ ^ 2 := fun x => by
      have h1 : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
      have h2 : ⟪x, x⟫_ℂ = ∫ t, ((‖(x : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [RCLike.inner_apply, Complex.mul_conj']; norm_cast
      have h3 := congrArg Complex.re (h1.symm.trans h2)
      rw [Complex.ofReal_re, integral_complex_ofReal, Complex.ofReal_re] at h3
      exact h3
    have hsq : ‖eφ g‖ ^ 2 ≤ (Real.exp (κ / 8) * ‖g‖) ^ 2 := by
      have h1 : ‖eφ g‖ ^ 2 = ∫ t, ‖(eφ g : ℝ → ℂ) t‖ ^ 2 := hL2sq (eφ g)
      have h2 : ‖g‖ ^ 2 = ∫ t, ‖(g : ℝ → ℂ) t‖ ^ 2 := hL2sq g
      have hi1 : Integrable (fun t => ‖(eφ g : ℝ → ℂ) t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      have hi2 : Integrable (fun t => ‖(g : ℝ → ℂ) t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      rw [h1, mul_pow, h2, ← integral_const_mul]
      refine integral_mono_ae hi1 (hi2.const_mul _) ?_
      filter_upwards [expMult_ae _ hφc.measurable hφabs g, hgsupp] with t ht hgt
      rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
      by_cases hmem : t ∈ Icc (-Z) Z
      · have hle : Real.exp (agmonPhi Z D (1 / 8) κ t) ≤ Real.exp (κ / 8) :=
          Real.exp_le_exp.mpr (by linarith [hφ.2.2.2.2.1 t hmem])
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hle 2) (sq_nonneg _)
      · rw [hgt hmem, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  -- Apply `weighted_d2_energy` to `v = GRes Ω g` (with `Q = 0`)
  obtain ⟨-, hk_norm, hk_re⟩ := slitSqrt_sector_bounds hΩ0 hre
  set k := InnerCount.slitSqrt Ω with hkd
  have hk0 : 0 < ‖k‖ := by rw [hk_norm]; exact hκ
  have hv_eq : k ^ 2 • (v : L2R) - InnerCount.d2Op v +
      InnerCount.multOp (fun _ => (0 : ℝ)) measurable_const 0 le_rfl (fun _ => by simp) (v : L2R) = g := by
    have h0 : InnerCount.multOp (fun _ => (0 : ℝ)) measurable_const 0 le_rfl (fun _ => by simp) (v : L2R) = 0 := by
      apply Lp.ext
      filter_upwards [InnerCount.multOp_ae (m := fun _ => (0 : ℝ)) measurable_const le_rfl (fun _ => by simp) (v : L2R),
        Lp.coeFn_zero ℂ 2 volume] with t h1 h2
      rw [h1, h2]; simp
    rw [h0, add_zero, InnerCount.slitSqrt_sq hΩ]
    exact InnerCount.GRes_right hΩ g
  have hve := weighted_d2_energy v hk0 (by rw [hk_norm]; exact hk_re) hφ.2.1 hφ.2.2.1
    (fun t => (hφ.1 t).1) (fun t => (hφ.1 t).2) (fun t => by rw [hk_norm]; exact hφ.2.2.2.1 t)
    measurable_const (fun _ => le_rfl) (fun _ => le_rfl)
  dsimp only at hve
  rw [hv_eq] at hve
  have hvn : ‖eφ (v : L2R)‖ ≤ 4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖ := by
    have h1 := hve.1
    rw [hk_norm, hκ2] at h1
    calc ‖eφ (v : L2R)‖ ≤ 4 / ‖Ω‖ * ‖eφ g‖ := h1
      _ ≤ 4 / ‖Ω‖ * (Real.exp (κ / 8) * ‖g‖) := mul_le_mul_of_nonneg_left hge (by positivity)
      _ = 4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖ := by ring
  have hvd : ‖eφ (InnerCount.h2DerivLp v)‖ ≤ 4 / κ * Real.exp (κ / 8) * ‖g‖ := by
    have h1 := hve.2
    rw [hk_norm] at h1
    calc ‖eφ (InnerCount.h2DerivLp v)‖ ≤ 4 / κ * ‖eφ g‖ := h1
      _ ≤ 4 / κ * (Real.exp (κ / 8) * ‖g‖) := mul_le_mul_of_nonneg_left hge (by positivity)
      _ = 4 / κ * Real.exp (κ / 8) * ‖g‖ := by ring
  -- Apply `weighted_d2_energy` to `u = ROmega ν⁻¹ Ω g` (with `Q = innerQ`)
  have hL1 : 1 ≤ ν⁻¹ := one_le_inv₀ (by linarith) |>.mpr hν2
  have hLΩ0 : 0 < ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]; positivity
  have hLΩre : -(1 / 16 : ℝ) * ‖((ν⁻¹ : ℝ) : ℂ) * Ω‖ ≤ (((ν⁻¹ : ℝ) : ℂ) * Ω).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, Complex.re_ofReal_mul]
    nlinarith
  obtain ⟨hLΩ, hℓ_norm, hℓ_re⟩ := slitSqrt_sector_bounds hLΩ0 hLΩre
  set ℓ := InnerCount.slitSqrt (((ν⁻¹ : ℝ) : ℂ) * Ω)
  have hκ_le_ℓ : κ ≤ ‖ℓ‖ := by
    rw [hℓ_norm]; apply Real.sqrt_le_sqrt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]; nlinarith
  have hℓ0 : 0 < ‖ℓ‖ := lt_of_lt_of_le hκ hκ_le_ℓ
  have hu_eq : ℓ ^ 2 • (u : L2R) - InnerCount.d2Op u +
      InnerCount.multOp innerQ InnerCount.continuous_innerQ.measurable (1 / 2) (by norm_num)
        (fun t => by rw [abs_of_pos (innerQ_pos' t)]; exact innerQ_le_half t) (u : L2R) = g := by
    rw [InnerCount.slitSqrt_sq hLΩ]
    have hR := InnerCount.ROmega_right hL hΩ g
    have hq_eq : InnerCount.multOp innerQ InnerCount.continuous_innerQ.measurable (1 / 2) (by norm_num)
        (fun t => by rw [abs_of_pos (innerQ_pos' t)]; exact innerQ_le_half t) = InnerCount.qMult := rfl
    rw [hq_eq]
    change (((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - InnerCount.d2Op u + InnerCount.qMult (u : L2R) = g
    have hR' : (((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - (InnerCount.d2Op u - InnerCount.qMult (u : L2R)) = g := hR
    rw [sub_sub_eq_add_sub, add_sub_right_comm] at hR'
    exact hR'
  have hue := weighted_d2_energy u hℓ0 (by rw [hℓ_norm]; exact hℓ_re) hφ.2.1 hφ.2.2.1
    (fun t => (hφ.1 t).1) (fun t => (hφ.1 t).2)
    (fun t => (hφ.2.2.2.1 t).trans (mul_le_mul_of_nonneg_left hκ_le_ℓ (by norm_num)))
    InnerCount.continuous_innerQ.measurable (fun t => (innerQ_pos' t).le) innerQ_le_half
  dsimp only at hue
  rw [hu_eq] at hue
  have hinv_ℓ : 4 / ‖ℓ‖ ≤ 4 / κ := div_le_div_of_nonneg_left (by norm_num) hκ hκ_le_ℓ
  have hinv_ℓ2 : 4 / ‖ℓ‖ ^ 2 ≤ 4 / ‖Ω‖ := by
    rw [← hκ2]; exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hκ)
      (pow_le_pow_left₀ hκ.le hκ_le_ℓ 2)
  have hun : ‖eφ (u : L2R)‖ ≤ 4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖ := by
    calc ‖eφ (u : L2R)‖ ≤ 4 / ‖ℓ‖ ^ 2 * ‖eφ g‖ := hue.1
      _ ≤ 4 / ‖Ω‖ * ‖eφ g‖ := mul_le_mul_of_nonneg_right hinv_ℓ2 (norm_nonneg _)
      _ ≤ 4 / ‖Ω‖ * (Real.exp (κ / 8) * ‖g‖) := mul_le_mul_of_nonneg_left hge (by positivity)
      _ = 4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖ := by ring
  have hud : ‖eφ (InnerCount.h2DerivLp u)‖ ≤ 4 / κ * Real.exp (κ / 8) * ‖g‖ := by
    calc ‖eφ (InnerCount.h2DerivLp u)‖ ≤ 4 / ‖ℓ‖ * ‖eφ g‖ := hue.2
      _ ≤ 4 / κ * ‖eφ g‖ := mul_le_mul_of_nonneg_right hinv_ℓ (norm_nonneg _)
      _ ≤ 4 / κ * (Real.exp (κ / 8) * ‖g‖) := mul_le_mul_of_nonneg_left hge (by positivity)
      _ = 4 / κ * Real.exp (κ / 8) * ‖g‖ := by ring
  -- Apply `weighted_d2_energy` to `v₂ = GRes Ω (qMult u)`
  have hv₂_eq : k ^ 2 • (v₂ : L2R) - InnerCount.d2Op v₂ +
      InnerCount.multOp (fun _ => (0 : ℝ)) measurable_const 0 le_rfl (fun _ => by simp) (v₂ : L2R) =
      InnerCount.qMult (u : L2R) := by
    have h0 : InnerCount.multOp (fun _ => (0 : ℝ)) measurable_const 0 le_rfl (fun _ => by simp) (v₂ : L2R) = 0 := by
      apply Lp.ext
      filter_upwards [InnerCount.multOp_ae (m := fun _ => (0 : ℝ)) measurable_const le_rfl (fun _ => by simp) (v₂ : L2R),
        Lp.coeFn_zero ℂ 2 volume] with t h1 h2
      rw [h1, h2]; simp
    rw [h0, add_zero, InnerCount.slitSqrt_sq hΩ]
    exact InnerCount.GRes_right hΩ _
  have hv₂e := weighted_d2_energy v₂ hk0 (by rw [hk_norm]; exact hk_re) hφ.2.1 hφ.2.2.1
    (fun t => (hφ.1 t).1) (fun t => (hφ.1 t).2) (fun t => by rw [hk_norm]; exact hφ.2.2.2.1 t)
    measurable_const (fun _ => le_rfl) (fun _ => le_rfl)
  dsimp only at hv₂e
  rw [hv₂_eq] at hv₂e
  have hqu_e : ‖eφ (InnerCount.qMult (u : L2R))‖ ≤ (1 / 2 : ℝ) * ‖eφ (u : L2R)‖ := by
    have hcomm : eφ (InnerCount.qMult (u : L2R)) = InnerCount.qMult (eφ (u : L2R)) := by
      apply Lp.ext
      filter_upwards [expMult_ae _ hφc.measurable hφabs (InnerCount.qMult (u : L2R)),
        InnerCount.qMult_ae (u : L2R), InnerCount.qMult_ae (eφ (u : L2R)),
        expMult_ae _ hφc.measurable hφabs (u : L2R)] with t h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [hcomm]
    exact (InnerCount.qMult.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (InnerCount.norm_multOp_le _ _ _) (norm_nonneg _))
  have hv₂n : ‖eφ (v₂ : L2R)‖ ≤ 8 / ‖Ω‖ ^ 2 * Real.exp (κ / 8) * ‖g‖ := by
    have h1 := hv₂e.1
    rw [hk_norm, hκ2] at h1
    calc ‖eφ (v₂ : L2R)‖ ≤ 4 / ‖Ω‖ * ‖eφ (InnerCount.qMult (u : L2R))‖ := h1
      _ ≤ 4 / ‖Ω‖ * ((1 / 2) * (4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖)) :=
          mul_le_mul_of_nonneg_left (hqu_e.trans (mul_le_mul_of_nonneg_left hun (by norm_num)))
            (by positivity)
      _ = 8 / ‖Ω‖ ^ 2 * Real.exp (κ / 8) * ‖g‖ := by ring
  have hv₂d : ‖eφ (InnerCount.h2DerivLp v₂)‖ ≤ 8 / (‖Ω‖ * κ) * Real.exp (κ / 8) * ‖g‖ := by
    have h1 := hv₂e.2
    rw [hk_norm] at h1
    calc ‖eφ (InnerCount.h2DerivLp v₂)‖ ≤ 4 / κ * ‖eφ (InnerCount.qMult (u : L2R))‖ := h1
      _ ≤ 4 / κ * ((1 / 2) * (4 / ‖Ω‖ * Real.exp (κ / 8) * ‖g‖)) :=
          mul_le_mul_of_nonneg_left (hqu_e.trans (mul_le_mul_of_nonneg_left hun (by norm_num)))
            (by positivity)
      _ = 8 / (‖Ω‖ * κ) * Real.exp (κ / 8) * ‖g‖ := by ring
  exact ⟨hun, hud, hvn, hvd, hv₂n, hv₂d⟩

end AgmonWeights

/-! ### Section 3: Smooth `C²` cutoff and pullback into `ouDomain ha` -/

section CutoffParametrix

/-- Quintic Hermite step polynomial `p(s) = 1 - 10s³ + 15s⁴ - 6s⁵` on `[0, 1]`:
`p(0) = 1`, `p(1) = 0`, `p'(0) = p'(1) = p''(0) = p''(1) = 0`. -/
def qPoly (s : ℝ) : ℝ := 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5

def qPoly' (s : ℝ) : ℝ := -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4

def qPoly'' (s : ℝ) : ℝ := -60 * s + 180 * s ^ 2 - 120 * s ^ 3

lemma hasDerivAt_qPoly (s : ℝ) : HasDerivAt qPoly (qPoly' s) s := by
  unfold qPoly qPoly'
  have h := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 3 s).const_mul 10)).add
    ((hasDerivAt_pow 4 s).const_mul 15)).sub ((hasDerivAt_pow 5 s).const_mul 6)
  refine h.congr_deriv ?_; ring

lemma hasDerivAt_qPoly' (s : ℝ) : HasDerivAt qPoly' (qPoly'' s) s := by
  unfold qPoly' qPoly''
  have h := (((hasDerivAt_pow 2 s).const_mul (-30)).add
    ((hasDerivAt_pow 3 s).const_mul 60)).sub ((hasDerivAt_pow 4 s).const_mul 30)
  refine h.congr_deriv ?_; ring

lemma qPoly_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ qPoly s ∧ qPoly s ≤ 1 ∧ |qPoly' s| ≤ 2 ∧ |qPoly'' s| ≤ 15 := by
  have h1s : 0 ≤ 1 - s := by linarith
  have hsq : 0 ≤ s * (1 - s) := mul_nonneg hs0 h1s
  have hmax : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hp' : qPoly' s = -30 * (s * (1 - s)) ^ 2 := by unfold qPoly'; ring
  have hp'' : qPoly'' s = -60 * (s * (1 - s)) * (1 - 2 * s) := by unfold qPoly''; ring
  have hp0 : 0 ≤ qPoly s := by
    have e : qPoly s = (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by unfold qPoly; ring
    rw [e]; positivity
  have hp1 : qPoly s ≤ 1 := by
    have e : 1 - qPoly s = s ^ 3 * (10 - 15 * s + 6 * s ^ 2) := by unfold qPoly; ring
    have e2 : 10 - 15 * s + 6 * s ^ 2 = 6 * (s - 1) ^ 2 + 3 * (1 - s) + 1 := by ring
    have : 0 ≤ 1 - qPoly s := by rw [e, e2]; positivity
    linarith
  have hbd1 : |qPoly' s| ≤ 2 := by
    rw [hp', abs_mul, abs_of_neg (by norm_num : (-30 : ℝ) < 0), abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hbd2 : |qPoly'' s| ≤ 15 := by
    rw [hp'', abs_mul, abs_mul, abs_of_neg (by norm_num : (-60 : ℝ) < 0), abs_of_nonneg hsq]
    have h12 : |1 - 2 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  exact ⟨hp0, hp1, hbd1, hbd2⟩

/-- Explicit `C²` cutoff equal to `1` on `[-D, D]` and `0` outside `[-2D, 2D]`. -/
noncomputable def smoothCut (D t : ℝ) : ℝ :=
  if |t| ≤ D then 1 else if |t| ≤ 2 * D then qPoly ((|t| - D) / D) else 0

/-- First derivative of `smoothCut D`. -/
noncomputable def smoothCut' (D t : ℝ) : ℝ :=
  if |t| ≤ D then 0
  else if |t| ≤ 2 * D then (if 0 ≤ t then 1 else -1) * (qPoly' ((|t| - D) / D) / D)
  else 0

/-- Second derivative of `smoothCut D`. -/
noncomputable def smoothCut'' (D t : ℝ) : ℝ :=
  if |t| ≤ D then 0
  else if |t| ≤ 2 * D then qPoly'' ((|t| - D) / D) / D ^ 2
  else 0

lemma smoothCut_props {D : ℝ} (hD : 0 < D) :
    (∀ t, HasDerivAt (smoothCut D) (smoothCut' D t) t) ∧
    (∀ t, HasDerivAt (smoothCut' D) (smoothCut'' D t) t) ∧
    Continuous (smoothCut'' D) ∧
    (∀ t, 0 ≤ smoothCut D t ∧ smoothCut D t ≤ 1) ∧
    (∀ t, |t| ≤ D → smoothCut D t = 1 ∧ smoothCut' D t = 0 ∧ smoothCut'' D t = 0) ∧
    (∀ t, 2 * D ≤ |t| → smoothCut D t = 0 ∧ smoothCut' D t = 0 ∧ smoothCut'' D t = 0) ∧
    (∀ t, |smoothCut' D t| ≤ 2 / D ∧ |smoothCut'' D t| ≤ 15 / D ^ 2) := by
  have hq0 : qPoly 0 = 1 := by unfold qPoly; norm_num
  have hq1 : qPoly 1 = 0 := by unfold qPoly; norm_num
  have hq'0 : qPoly' 0 = 0 := by unfold qPoly'; norm_num
  have hq'1 : qPoly' 1 = 0 := by unfold qPoly'; norm_num
  have hq''0 : qPoly'' 0 = 0 := by unfold qPoly''; norm_num
  have hq''1 : qPoly'' 1 = 0 := by unfold qPoly''; norm_num
  -- One-sided piecewise representation via `InnerCount.hasDerivAt_glue3` on `[0, ∞)` and symmetry
  have hpos_eq : ∀ t, 0 ≤ t → smoothCut D t =
      if t ≤ D then 1 else if t ≤ 2 * D then qPoly ((t - D) / D) else 0 := fun t ht => by
    unfold smoothCut; rw [abs_of_nonneg ht]
  have hneg_eq : ∀ t, t ≤ 0 → smoothCut D t =
      if -t ≤ D then 1 else if -t ≤ 2 * D then qPoly ((-t - D) / D) else 0 := fun t ht => by
    unfold smoothCut; rw [abs_of_nonpos ht]
  have hpos'_eq : ∀ t, 0 ≤ t → smoothCut' D t =
      if t ≤ D then 0 else if t ≤ 2 * D then qPoly' ((t - D) / D) / D else 0 := fun t ht => by
    unfold smoothCut'; rw [abs_of_nonneg ht]; simp only [ht, ↓reduceIte, one_mul]
  have hneg'_eq : ∀ t, t < 0 → smoothCut' D t =
      if -t ≤ D then 0 else if -t ≤ 2 * D then -(qPoly' ((-t - D) / D) / D) else 0 := fun t ht => by
    unfold smoothCut'; rw [abs_of_neg ht]; simp only [not_le.mpr ht, ↓reduceIte]; split_ifs <;> ring
  have hd1_pos : ∀ t, 0 < t → HasDerivAt (smoothCut D) (smoothCut' D t) t := by
    intro t ht
    have hev : smoothCut D =ᶠ[𝓝 t]
        fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hpos_eq s (le_of_lt hs)
    have hq_d : ∀ s, HasDerivAt (fun x => qPoly ((x - D) / D)) (qPoly' ((s - D) / D) / D) s := fun s => by
      have h1 : HasDerivAt (fun x => (x - D) / D) (1 / D) s :=
        (((hasDerivAt_id s).sub_const D).div_const D).congr_deriv (by ring)
      have h2 := (hasDerivAt_qPoly ((s - D) / D)).comp s h1
      exact h2.congr_deriv (by ring)
    have hg : HasDerivAt (fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0)
        (if t ≤ D then 0 else if t ≤ 2 * D then qPoly' ((t - D) / D) / D else 0) t := by
      rcases lt_trichotomy t D with hlt | heq | hgt
      · simp only [hlt.le, ↓reduceIte]
        refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp only [(mem_Iio.mp hs).le, ↓reduceIte]
      · rw [heq]; simp only [le_rfl, ↓reduceIte]
        have hL : HasDerivWithinAt (fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0)
            0 (Iic D) D :=
          (hasDerivAt_const D (1 : ℝ)).hasDerivWithinAt.congr (fun s hs => by simp [mem_Iic.mp hs]) (by simp)
        have hR : HasDerivWithinAt (fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0)
            0 (Ici D) D := by
          have h1 : HasDerivWithinAt (fun x => qPoly ((x - D) / D)) 0 (Ici D) D := by
            have := (hq_d D).hasDerivWithinAt (s := Ici D)
            rwa [sub_self, zero_div, hq'0, zero_div] at this
          refine h1.congr_of_eventuallyEq ?_ (by simp [hq0])
          have hnh : Ico D (2 * D) ∈ 𝓝[Ici D] D := by
            rw [mem_nhdsWithin]
            exact ⟨Iio (2 * D), isOpen_Iio, show D < 2 * D by linarith, fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1⟩⟩
          filter_upwards [hnh] with s hs
          by_cases hsd : s ≤ D
          · have hse : s = D := le_antisymm hsd hs.1
            simp [hse, hq0]
          · simp [hsd, hs.2.le]
        have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
      · rcases lt_trichotomy t (2 * D) with hlt2 | heq2 | hgt2
        · simp only [not_le.mpr hgt, ↓reduceIte, hlt2.le]
          refine (hq_d t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt hlt2] with s hs
          simp [not_le.mpr hs.1, hs.2.le]
        · rw [heq2]; simp only [not_le.mpr (show D < 2 * D by linarith), ↓reduceIte, le_rfl]
          have h2e : (2 * D - D) / D = 1 := by field_simp; ring
          rw [h2e, hq'1, zero_div]
          have hL : HasDerivWithinAt (fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0)
              0 (Iic (2 * D)) (2 * D) := by
            have h1 : HasDerivWithinAt (fun x => qPoly ((x - D) / D)) 0 (Iic (2 * D)) (2 * D) := by
              have := (hq_d (2 * D)).hasDerivWithinAt (s := Iic (2 * D))
              rwa [h2e, hq'1, zero_div] at this
            refine h1.congr_of_eventuallyEq ?_ (by simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq1])
            have hnh : Ioc D (2 * D) ∈ 𝓝[Iic (2 * D)] (2 * D) := by
              rw [mem_nhdsWithin]
              exact ⟨Ioi D, isOpen_Ioi, show D < 2 * D by linarith, fun s ⟨hs1, hs2⟩ => ⟨hs1, hs2⟩⟩
            filter_upwards [hnh] with s hs
            simp [not_le.mpr hs.1, hs.2]
          have hR : HasDerivWithinAt (fun s => if s ≤ D then (1 : ℝ) else if s ≤ 2 * D then qPoly ((s - D) / D) else 0)
              0 (Ici (2 * D)) (2 * D) := by
            refine (hasDerivAt_const (2 * D) (0 : ℝ)).hasDerivWithinAt.congr ?_
              (by simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq1])
            intro s hs
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with hs_eq | hlt
            · rw [← hs_eq]; simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq1]
            · simp [not_le.mpr (show D < s by linarith), not_le.mpr hlt]
          have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
        · simp only [not_le.mpr hgt, not_le.mpr hgt2, ↓reduceIte]
          refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hgt2] with s hs
          simp [not_le.mpr (show D < s by linarith [mem_Ioi.mp hs]), not_le.mpr (mem_Ioi.mp hs)]
    rw [hpos'_eq t ht.le]
    exact hg.congr_of_eventuallyEq hev
  have hd1 : ∀ t, HasDerivAt (smoothCut D) (smoothCut' D t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 := (hd1_pos (-t) (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)
      have hev : smoothCut D ∘ Neg.neg = smoothCut D := by
        funext s; simp only [Function.comp_apply, smoothCut, abs_neg]
      rw [hev] at h1
      refine h1.congr_deriv ?_
      rw [hpos'_eq (-t) (neg_nonneg.mpr ht.le), hneg'_eq t ht]
      split_ifs <;> ring
    · have hev : smoothCut D =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hD] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        unfold smoothCut; simp only [hs.le, ↓reduceIte]
      rw [hpos'_eq 0 le_rfl]; simp only [hD.le, ↓reduceIte]
      exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
    · exact hd1_pos t ht
  have hd2_pos : ∀ t, 0 < t → HasDerivAt (smoothCut' D) (smoothCut'' D t) t := by
    intro t ht
    have hev : smoothCut' D =ᶠ[𝓝 t]
        fun s => if s ≤ D then (0 : ℝ) else if s ≤ 2 * D then qPoly' ((s - D) / D) / D else 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hpos'_eq s (le_of_lt hs)
    have hq'_d : ∀ s, HasDerivAt (fun x => qPoly' ((x - D) / D) / D)
        (qPoly'' ((s - D) / D) / D ^ 2) s := fun s => by
      have h1 : HasDerivAt (fun x => (x - D) / D) (1 / D) s :=
        (((hasDerivAt_id s).sub_const D).div_const D).congr_deriv (by ring)
      have h2 := ((hasDerivAt_qPoly' ((s - D) / D)).comp s h1).div_const D
      exact h2.congr_deriv (by ring)
    have h2eq : smoothCut'' D t =
        if t ≤ D then 0 else if t ≤ 2 * D then qPoly'' ((t - D) / D) / D ^ 2 else 0 := by
      unfold smoothCut''; rw [abs_of_pos ht]
    rw [h2eq]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rcases lt_trichotomy t D with hlt | heq | hgt
    · simp only [hlt.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs; simp [(mem_Iio.mp hs).le]
    · rw [heq]; simp only [le_rfl, ↓reduceIte]
      have hL : HasDerivWithinAt (fun s => if s ≤ D then (0 : ℝ) else if s ≤ 2 * D then qPoly' ((s - D) / D) / D else 0)
          0 (Iic D) D :=
        (hasDerivAt_const D (0 : ℝ)).hasDerivWithinAt.congr (fun s hs => by simp [mem_Iic.mp hs]) (by simp)
      have hR : HasDerivWithinAt (fun s => if s ≤ D then (0 : ℝ) else if s ≤ 2 * D then qPoly' ((s - D) / D) / D else 0)
          0 (Ici D) D := by
        have h1 : HasDerivWithinAt (fun x => qPoly' ((x - D) / D) / D) 0 (Ici D) D := by
          have := (hq'_d D).hasDerivWithinAt (s := Ici D)
          rwa [sub_self, zero_div, hq''0, zero_div] at this
        refine h1.congr_of_eventuallyEq ?_ (by simp [hq'0])
        have hnh : Ico D (2 * D) ∈ 𝓝[Ici D] D := by
          rw [mem_nhdsWithin]
          exact ⟨Iio (2 * D), isOpen_Iio, show D < 2 * D by linarith, fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1⟩⟩
        filter_upwards [hnh] with s hs
        by_cases hsd : s ≤ D
        · have hse : s = D := le_antisymm hsd hs.1; simp [hse, hq'0]
        · simp [hsd, hs.2.le]
      have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
    · rcases lt_trichotomy t (2 * D) with hlt2 | heq2 | hgt2
      · simp only [not_le.mpr hgt, ↓reduceIte, hlt2.le]
        refine (hq'_d t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt hlt2] with s hs
        simp [not_le.mpr hs.1, hs.2.le]
      · rw [heq2]; simp only [not_le.mpr (show D < 2 * D by linarith), ↓reduceIte, le_rfl]
        have h2e : (2 * D - D) / D = 1 := by field_simp; ring
        rw [h2e, hq''1, zero_div]
        have hL : HasDerivWithinAt (fun s => if s ≤ D then (0 : ℝ) else if s ≤ 2 * D then qPoly' ((s - D) / D) / D else 0)
            0 (Iic (2 * D)) (2 * D) := by
          have h1 : HasDerivWithinAt (fun x => qPoly' ((x - D) / D) / D) 0 (Iic (2 * D)) (2 * D) := by
            have := (hq'_d (2 * D)).hasDerivWithinAt (s := Iic (2 * D))
            rwa [h2e, hq''1, zero_div] at this
          refine h1.congr_of_eventuallyEq ?_ (by simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq'1])
          have hnh : Ioc D (2 * D) ∈ 𝓝[Iic (2 * D)] (2 * D) := by
            rw [mem_nhdsWithin]
            exact ⟨Ioi D, isOpen_Ioi, show D < 2 * D by linarith, fun s ⟨hs1, hs2⟩ => ⟨hs1, hs2⟩⟩
          filter_upwards [hnh] with s hs; simp [not_le.mpr hs.1, hs.2]
        have hR : HasDerivWithinAt (fun s => if s ≤ D then (0 : ℝ) else if s ≤ 2 * D then qPoly' ((s - D) / D) / D else 0)
            0 (Ici (2 * D)) (2 * D) := by
          refine (hasDerivAt_const (2 * D) (0 : ℝ)).hasDerivWithinAt.congr ?_
            (by simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq'1])
          intro s hs
          rcases eq_or_lt_of_le (mem_Ici.mp hs) with hs_eq | hlt
          · rw [← hs_eq]; simp [not_le.mpr (show D < 2 * D by linarith), h2e, hq'1]
          · simp [not_le.mpr (show D < s by linarith), not_le.mpr hlt]
        have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
      · simp only [not_le.mpr hgt, not_le.mpr hgt2, ↓reduceIte]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt2] with s hs
        simp [not_le.mpr (show D < s by linarith [mem_Ioi.mp hs]), not_le.mpr (mem_Ioi.mp hs)]
  have hd2 : ∀ t, HasDerivAt (smoothCut' D) (smoothCut'' D t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 := ((hd2_pos (-t) (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)).neg
      have hev : (fun s => -smoothCut' D (-s)) =ᶠ[𝓝 t] smoothCut' D := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        rw [hpos'_eq (-s) (neg_nonneg.mpr (le_of_lt hs)), hneg'_eq s hs]
        split_ifs <;> ring
      refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      unfold smoothCut''; rw [abs_neg]; ring
    · have hev : smoothCut' D =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hD] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        unfold smoothCut'; simp only [hs.le, ↓reduceIte]
      have h0 : smoothCut'' D 0 = 0 := by unfold smoothCut''; rw [abs_zero]; simp only [hD.le, ↓reduceIte]
      rw [h0]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    · exact hd2_pos t ht
  have hc2 : Continuous (smoothCut'' D) := by
    have heq : smoothCut'' D = fun t => qPoly'' (min 1 (max 0 ((|t| - D) / D))) / D ^ 2 := by
      funext t; unfold smoothCut''
      by_cases h1 : |t| ≤ D
      · simp only [h1, ↓reduceIte]
        have : (|t| - D) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
        rw [max_eq_left this, min_eq_right zero_le_one, hq''0, zero_div]
      · simp only [h1, ↓reduceIte]
        have hgt : D < |t| := not_le.mp h1
        have hpos : 0 ≤ (|t| - D) / D := div_nonneg (by linarith) hD.le
        by_cases h2 : |t| ≤ 2 * D
        · simp only [h2, ↓reduceIte]
          have hle1 : (|t| - D) / D ≤ 1 := by rw [div_le_one hD]; linarith
          rw [max_eq_right hpos, min_eq_right hle1]
        · simp only [h2, ↓reduceIte]
          have hge1 : 1 ≤ (|t| - D) / D := by rw [one_le_div hD]; linarith [not_le.mp h2]
          rw [max_eq_right hpos, min_eq_left hge1, hq''1, zero_div]
    rw [heq]
    unfold qPoly''
    fun_prop
  refine ⟨hd1, hd2, hc2, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · unfold smoothCut
    split_ifs with h1 h2
    · exact ⟨zero_le_one, le_rfl⟩
    · have hs0 : 0 ≤ (|t| - D) / D := div_nonneg (by linarith [not_le.mp h1]) hD.le
      have hs1 : (|t| - D) / D ≤ 1 := by rw [div_le_one hD]; linarith
      exact ⟨(qPoly_bounds hs0 hs1).1, (qPoly_bounds hs0 hs1).2.1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · unfold smoothCut smoothCut' smoothCut''
    simp [ht]
  · unfold smoothCut smoothCut' smoothCut''
    have hgt : ¬ |t| ≤ D := by linarith
    rcases eq_or_lt_of_le ht with heq | hlt
    · have hs1 : (|t| - D) / D = 1 := by rw [← heq]; field_simp; ring
      simp only [hgt, heq.symm.le, ↓reduceIte, hs1, hq1, hq'1, hq''1, zero_div, mul_zero, and_self]
    · simp [hgt, not_le.mpr hlt]
  · unfold smoothCut' smoothCut''
    by_cases h1 : |t| ≤ D
    · simp only [h1, ↓reduceIte]; exact ⟨by rw [abs_zero]; positivity, by rw [abs_zero]; positivity⟩
    · by_cases h2 : |t| ≤ 2 * D
      · simp only [h1, h2, ↓reduceIte]
        have hs0 : 0 ≤ (|t| - D) / D := div_nonneg (by linarith [not_le.mp h1]) hD.le
        have hs1 : (|t| - D) / D ≤ 1 := by rw [div_le_one hD]; linarith
        obtain ⟨-, -, hb1, hb2⟩ := qPoly_bounds hs0 hs1
        constructor
        · rw [abs_mul, abs_div, abs_of_pos hD]
          have hsgn : |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [hsgn, one_mul]
          exact div_le_div_of_nonneg_right hb1 hD.le
        · rw [abs_div, abs_of_pos (sq_pos_of_pos hD)]
          exact div_le_div_of_nonneg_right hb2 (sq_nonneg D)
      · simp only [h1, h2, ↓reduceIte]; exact ⟨by rw [abs_zero]; positivity, by rw [abs_zero]; positivity⟩

section Pullback

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 800000 in
/-- **Cutoff pullback into `ouDomain ha`** and exact normalized operator identities:
for any `u ∈ H²(ℝ)` and `χ = smoothCut D` (`2 D + |c₀| ≤ P / 4`), the function
`w := U⁻¹ (χ u)` lies in `ouDomain ha`, and under `U = gaugeU hP0`:
1. `U(z w - ouGen w) = P² (Ω (χ u) - (χ u)'' + t_β (χ u))` a.e.;
2. `U(z w - commonOp w) = ν P² ((Ω/ν)(χ u) - (χ u)'' + q_β (χ u) + b_β (χ u)' + d_β (χ u))` a.e. -/
theorem cutoff_pullback_ouDomain (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ D : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hP0 : 0 < P) (hD : 0 < D) (hDP : 2 * D + |c₀| ≤ P / 4)
    (z : ℂ) (u : InnerCount.H2Domain) :
    have hχ := smoothCut_props hD
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    let χM := InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb
    let U := gaugeU (a := a) (c₀ := c₀) hP0
    let w : 𝓗 := U.symm (χM (u : L2R))
    ∃ hw : w ∈ ouDomain ha,
      (∀ᵐ η ∂volume,
        ((U (z • w - ouGen ha ⟨w, hw⟩) : L2R) : ℝ → ℂ) η =
          ((P ^ 2 : ℝ) : ℂ) *
            ((z / ((P ^ 2 : ℝ) : ℂ)) * ((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η -
              (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv2 u η +
                2 * ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Deriv u η +
                ((smoothCut'' D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
              ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ) *
                (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η))) ∧
      (∀ᵐ η ∂volume,
        ((U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩) : L2R) :
            ℝ → ℂ) η =
          ((ν * P ^ 2 : ℝ) : ℂ) *
            ((z / ((ν * P ^ 2 : ℝ) : ℂ)) * ((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η -
              (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv2 u η +
                2 * ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Deriv u η +
                ((smoothCut'' D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
              ((Pr.E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ) *
                (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
              ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) *
                (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv u η +
                  ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
              ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) -
                  Pr.μ / (ν * P ^ 2) : ℝ) : ℂ) *
                (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η))) := by
  intro hχ hχc hχb χM U w
  have hν0 : 0 < ν := by linarith
  have hχ'c : Continuous (smoothCut' D) :=
    continuous_iff_continuousAt.mpr fun t => (hχ.2.1 t).continuousAt
  have hχ''c : Continuous (smoothCut'' D) := hχ.2.2.1
  have hu := InnerCount.h2Rep_spec u
  set f := InnerCount.h2Rep u
  set f' := InnerCount.h2Deriv u
  set f'' := InnerCount.h2Deriv2 u
  -- Inner product function `ψ = χ f` and its derivatives
  set ψ : ℝ → ℂ := fun η => ((smoothCut D η : ℝ) : ℂ) * f η
  set ψ' : ℝ → ℂ := fun η => ((smoothCut D η : ℝ) : ℂ) * f' η + ((smoothCut' D η : ℝ) : ℂ) * f η
  set ψ'' : ℝ → ℂ := fun η => ((smoothCut D η : ℝ) : ℂ) * f'' η +
    2 * ((smoothCut' D η : ℝ) : ℂ) * f' η + ((smoothCut'' D η : ℝ) : ℂ) * f η
  have hψ_supp : ∀ η, 2 * D ≤ |η| → ψ η = 0 ∧ ψ' η = 0 ∧ ψ'' η = 0 := fun η hη => by
    obtain ⟨h0, h1, h2⟩ := hχ.2.2.2.2.2.1 η hη
    simp [ψ, ψ', ψ'', h0, h1, h2]
  have hψ_d : ∀ η, HasDerivAt ψ (ψ' η) η := fun η => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt η (hχ.1 η)).mul (hu.2.2.2.1 η)
    refine h1.congr_deriv ?_; simp [ψ']; ring
  have hψ'_ac : ∀ a₁ b₁ : ℝ, ψ' b₁ - ψ' a₁ = ∫ t in a₁..b₁, ψ'' t := by
    have hle : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → ψ' b₁ - ψ' a₁ = ∫ t in a₁..b₁, ψ'' t := fun a₁ b₁ hab => by
      have hχ_ac : ∀ s₁ s₂ : ℝ, ((smoothCut D s₂ : ℝ) : ℂ) - ((smoothCut D s₁ : ℝ) : ℂ) =
          ∫ t in s₁..s₂, ((smoothCut' D t : ℝ) : ℂ) := fun s₁ s₂ =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hχ.1 t))
          ((Complex.continuous_ofReal.comp hχ'c).intervalIntegrable s₁ s₂)).symm
      have hχ'_ac : ∀ s₁ s₂ : ℝ, ((smoothCut' D s₂ : ℝ) : ℂ) - ((smoothCut' D s₁ : ℝ) : ℂ) =
          ∫ t in s₁..s₂, ((smoothCut'' D t : ℝ) : ℂ) := fun s₁ s₂ =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hχ.2.1 t))
          ((Complex.continuous_ofReal.comp hχ''c).intervalIntegrable s₁ s₂)).symm
      have hf_ac : ∀ s₁ s₂ : ℝ, f s₂ - f s₁ = ∫ t in s₁..s₂, f' t := fun s₁ s₂ =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu.2.2.2.1 t)
          ((InnerCount.h2Deriv_continuous u).intervalIntegrable s₁ s₂)).symm
      have hibp1 := InnerCount.ibp_ac_interval
        (fun s₁ s₂ => (Complex.continuous_ofReal.comp hχ'c).intervalIntegrable s₁ s₂)
        (InnerCount.memLp_two_intervalIntegrable hu.2.2.1) hχ_ac hu.2.2.2.2 hab
      have hibp2 := InnerCount.ibp_ac_interval
        (fun s₁ s₂ => (Complex.continuous_ofReal.comp hχ''c).intervalIntegrable s₁ s₂)
        (InnerCount.memLp_two_intervalIntegrable hu.2.1) hχ'_ac hf_ac hab
      have hi1 : IntervalIntegrable (fun t => ((smoothCut' D t : ℝ) : ℂ) * f' t +
          ((smoothCut D t : ℝ) : ℂ) * f'' t) volume a₁ b₁ :=
        (((Complex.continuous_ofReal.comp hχ'c).mul (InnerCount.h2Deriv_continuous u)).intervalIntegrable a₁ b₁).add
          ((InnerCount.memLp_two_intervalIntegrable hu.2.2.1 a₁ b₁).continuousOn_mul
            (Complex.continuous_ofReal.comp hχc).continuousOn)
      have hi2 : IntervalIntegrable (fun t => ((smoothCut'' D t : ℝ) : ℂ) * f t +
          ((smoothCut' D t : ℝ) : ℂ) * f' t) volume a₁ b₁ :=
        (((Complex.continuous_ofReal.comp hχ''c).mul (InnerCount.h2Rep_continuous u)).intervalIntegrable a₁ b₁).add
          (((Complex.continuous_ofReal.comp hχ'c).mul (InnerCount.h2Deriv_continuous u)).intervalIntegrable a₁ b₁)
      have hadd := congrArg₂ (· + ·) hibp1 hibp2
      change (∫ t in a₁..b₁, ((smoothCut' D t : ℝ) : ℂ) * f' t + ((smoothCut D t : ℝ) : ℂ) * f'' t) +
          (∫ t in a₁..b₁, ((smoothCut'' D t : ℝ) : ℂ) * f t + ((smoothCut' D t : ℝ) : ℂ) * f' t) = _ at hadd
      rw [← intervalIntegral.integral_add hi1 hi2] at hadd
      calc ψ' b₁ - ψ' a₁
          = (((smoothCut D b₁ : ℝ) : ℂ) * f' b₁ - ((smoothCut D a₁ : ℝ) : ℂ) * f' a₁) +
              (((smoothCut' D b₁ : ℝ) : ℂ) * f b₁ - ((smoothCut' D a₁ : ℝ) : ℂ) * f a₁) := by
            simp only [ψ']; ring
        _ = ∫ t in a₁..b₁, (((smoothCut' D t : ℝ) : ℂ) * f' t + ((smoothCut D t : ℝ) : ℂ) * f'' t +
              (((smoothCut'' D t : ℝ) : ℂ) * f t + ((smoothCut' D t : ℝ) : ℂ) * f' t)) := hadd.symm
        _ = ∫ t in a₁..b₁, ψ'' t := intervalIntegral.integral_congr fun t _ => by simp only [ψ'']; ring
    intro a₁ b₁
    rcases le_total a₁ b₁ with hab | hba
    · exact hle a₁ b₁ hab
    · rw [intervalIntegral.integral_symm, ← hle b₁ a₁ hba]; ring
  -- Affine interval `[xL, xR] = [xof P c₀ (-2D), xof P c₀ (2D)] ⊂ [3/4, 5/4]`
  set xL := xof P c₀ (-2 * D) with hxLd
  set xR := xof P c₀ (2 * D) with hxRd
  have hxL34 : 3 / 4 ≤ xL := by
    rw [hxLd]; unfold xof
    have : -(1 / 4 : ℝ) ≤ (-2 * D - c₀) / P := by
      rw [le_div_iff₀ hP0]; linarith [le_abs_self c₀, neg_abs_le c₀]
    linarith
  have hxL_lt : xL < xR := by
    rw [hxLd, hxRd]; unfold xof
    have : (-2 * D - c₀) / P < (2 * D - c₀) / P := div_lt_div_of_pos_right (by linarith) hP0
    linarith
  have hc0P2 : c₀ - P / 2 < -2 * D := by linarith [le_abs_self c₀, neg_abs_le c₀]
  have haff_ge : ∀ x, 1 / 2 ≤ x → gEta P c₀ x = c₀ + P * (x - 1) := fun x hx => gEta_of_ge hx
  -- Physical pullback function `W(x) = √P e^{ax²/4} ψ(c₀ + P(x - 1))`
  set ηx : ℝ → ℝ := fun x => c₀ + P * (x - 1)
  set W : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * ψ (ηx x)
  set W' : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
    (((a * x / 2 : ℝ) : ℂ) * ψ (ηx x) + (P : ℂ) * ψ' (ηx x))
  set W'' : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
    (((a / 2 + a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) +
      ((a * x * P : ℝ) : ℂ) * ψ' (ηx x) + ((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x))
  set L1W : ℝ → ℂ := fun x => W'' x - ((a * x : ℝ) : ℂ) * W' x
  have hW_supp : ∀ x, x ∉ Ioo xL xR → W x = 0 ∧ W' x = 0 ∧ W'' x = 0 ∧ L1W x = 0 := by
    intro x hx
    have h2D : 2 * D ≤ |ηx x| := by
      by_contra hlt; push Not at hlt; apply hx
      obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      constructor
      · rw [hxLd]; unfold xof
        have : (-2 * D - c₀) / P < x - 1 := by rw [div_lt_iff₀ hP0]; linarith
        linarith
      · rw [hxRd]; unfold xof
        have : x - 1 < (2 * D - c₀) / P := by rw [lt_div_iff₀ hP0]; linarith
        linarith
    obtain ⟨h0, h1, h2⟩ := hψ_supp (ηx x) h2D
    simp [W, W', W'', L1W, h0, h1, h2]
  -- Check `(w : ℝ → ℂ) =ᵐ[ouMeasure a] W`
  have hw_ae : (w : ℝ → ℂ) =ᵐ[ouMeasure a] W := by
    have h1 := gaugeU_symm_ae (a := a) (c₀ := c₀) hP0 (χM (u : L2R))
    have h2 : ((χM (u : L2R) : L2R) : ℝ → ℂ) =ᵐ[volume] ψ := by
      filter_upwards [InnerCount.multOp_ae hχc.measurable zero_le_one hχb (u : L2R), hu.1] with t ht1 ht2
      rw [ht1, ht2]
    filter_upwards [h1, ae_comp_gEta (a := a) (c₀ := c₀) hP0 h2,
      (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)] with x hx1 hx2 hx0
    change ((U.symm (χM (u : L2R)) : 𝓗) : ℝ → ℂ) x = W x
    rw [hx1]
    unfold vFun
    rw [hx2]
    by_cases h12 : 1 / 2 ≤ x
    · have hη_eq : gEta P c₀ x = ηx x := gEta_of_ge h12
      have hge : c₀ - P / 2 ≤ ηx x := by simp only [ηx]; nlinarith
      rw [hη_eq, gXi'_of_ge hge]
      have hsqrt : (Real.sqrt (1 / P * ouW a x))⁻¹ = Real.sqrt P * Real.exp (a * x ^ 2 / 4) := by
        unfold ouW
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
        have he : Real.sqrt (Real.exp (-(a * x ^ 2 / 2))) = Real.exp (-(a * x ^ 2 / 4)) := by
          rw [← Real.exp_half]; congr 1; ring
        have he2 : (Real.exp (-(a * x ^ 2 / 4)))⁻¹ = Real.exp (a * x ^ 2 / 4) := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [he, mul_inv, inv_inv, he2]
      rw [show (1 / P * ouW a x) = (1 / P) * ouW a x from rfl]
      rw [← Complex.ofReal_inv, hsqrt]
    · have hlt : x < 1 / 2 := not_le.mp h12
      have hxout : x ∉ Ioo xL xR := fun hm => by linarith [hm.1]
      rw [(hW_supp x hxout).1]
      have hlt_eta : gEta P c₀ x < -2 * D := by
        rw [gEta_of_lt hlt]
        have hlog : Real.log (2 * x) < 0 := Real.log_neg (by linarith [mem_Ioi.mp hx0]) (by linarith)
        nlinarith [hc0P2]
      have h2D : 2 * D ≤ |gEta P c₀ x| := by
        rw [abs_of_neg (by linarith)]; linarith
      rw [(hψ_supp _ h2D).1, mul_zero]
  -- Check `W` has derivative `W'` and `W'` is AC with derivative `W''`
  have hW_d : ∀ x, HasDerivAt W (W' x) x := fun x => by
    have he : HasDerivAt (fun s => ((Real.sqrt P * Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ))
        (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) * (a * x / 2) : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun s => a * s ^ 2 / 4) (a * x / 2) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const 4
        refine this.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun s => Real.sqrt P * Real.exp (a * s ^ 2 / 4))
          (Real.sqrt P * Real.exp (a * x ^ 2 / 4) * (a * x / 2)) x :=
        (h1.exp.const_mul (Real.sqrt P)).congr_deriv (by ring)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h2
    have hηd : HasDerivAt ηx P x := by
      have := (((hasDerivAt_id x).sub_const 1).const_mul P).const_add c₀
      refine this.congr_deriv ?_; ring
    have hψd : HasDerivAt (fun s => ψ (ηx s)) (P • ψ' (ηx x)) x := (hψ_d (ηx x)).scomp x hηd
    refine (he.mul hψd).congr_deriv ?_
    simp only [W', Complex.real_smul]; push_cast; ring
  have hL1W_mem : MemLp L1W 2 (ouMeasure a) := by
    have hψ''2 : MemLp ψ'' 2 volume := by
      have h1 : MemLp (fun η => ((smoothCut D η : ℝ) : ℂ) * f'' η) 2 volume :=
        (InnerCount.multFun_memLp hχc.measurable hχb (hu.2.2.1.toLp f'')).ae_eq
          (by filter_upwards [hu.2.2.1.coeFn_toLp] with η hη; simp [hη])
      have h2 : MemLp (fun η => 2 * ((smoothCut' D η : ℝ) : ℂ) * f' η) 2 volume := by
        have hm := InnerCount.multFun_memLp hχ'c.measurable (fun t => (hχ.2.2.2.2.2.2 t).1)
          (InnerCount.h2DerivLp u)
        exact (hm.const_mul 2).ae_eq (by
          filter_upwards [InnerCount.h2DerivLp_ae u] with η hη; simp only [hη]; ring)
      have h3 : MemLp (fun η => ((smoothCut'' D η : ℝ) : ℂ) * f η) 2 volume :=
        (InnerCount.multFun_memLp hχ''c.measurable (fun t => (hχ.2.2.2.2.2.2 t).2) (u : L2R)).ae_eq
          (by filter_upwards [hu.1] with η hη; simp [hη])
      exact (h1.add h2).add h3
    have hη_lin : ∀ x, P * x + (c₀ - P) = ηx x := fun x => by simp only [ηx]; ring
    have hqmp_mul : MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => P * x) volume volume := by
      have hm : Measurable (fun x : ℝ => P * x) := measurable_const.mul measurable_id
      exact ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
        rw [Measure.map_apply hm hs, Real.volume_preimage_mul_left hP0.ne', h0, mul_zero]⟩
    have hsm1 : AEStronglyMeasurable (fun x => ψ'' (ηx x)) volume := by
      have := hψ''2.aestronglyMeasurable.comp_quasiMeasurePreserving
        (((MeasureTheory.measurePreserving_add_right volume (c₀ - P)).quasiMeasurePreserving).comp hqmp_mul)
      exact this.congr (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [hη_lin x])
    have hW'c : Continuous W' := by
      unfold W' ψ' ψ
      have h1 := InnerCount.h2Rep_continuous u
      have h2 := InnerCount.h2Deriv_continuous u
      have hηc : Continuous ηx := by unfold ηx; fun_prop
      fun_prop
    have hsm2 : AEStronglyMeasurable W'' volume :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable).mul
        ((((Complex.continuous_ofReal.comp (by fun_prop)).mul
          ((Complex.continuous_ofReal.comp hχc).mul (InnerCount.h2Rep_continuous u) |>.comp
            (by unfold ηx; fun_prop))).aestronglyMeasurable.add
          ((Complex.continuous_ofReal.comp (by fun_prop)).mul
            ((((Complex.continuous_ofReal.comp hχc).mul (InnerCount.h2Deriv_continuous u)).add
              ((Complex.continuous_ofReal.comp hχ'c).mul (InnerCount.h2Rep_continuous u))).comp
              (by unfold ηx; fun_prop))).aestronglyMeasurable).add
          (aestronglyMeasurable_const.mul hsm1))
    have hsm_vol : AEStronglyMeasurable L1W volume :=
      hsm2.sub ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        hW'c.aestronglyMeasurable)
    have hL1_int : Integrable (fun x => ouW a x * ‖L1W x‖ ^ 2) (volume.restrict (Ioi 0)) := by
      have hψ''_int : IntegrableOn (fun x => ‖ψ'' (ηx x)‖ ^ 2) (Icc xL xR) volume := by
        have hsq : Integrable (fun η => ‖ψ'' η‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hψ''2.aestronglyMeasurable).mp hψ''2
        have h1 : Integrable (fun x => ‖ψ'' (P * x + (c₀ - P))‖ ^ 2) volume :=
          (hsq.comp_add_right (c₀ - P)).comp_mul_left' hP0.ne'
        exact (h1.congr (Eventually.of_forall fun x => by dsimp only; rw [hη_lin x])).integrableOn
      have hψ_cont : Continuous fun x => ‖ψ (ηx x)‖ ^ 2 :=
        ((Complex.continuous_ofReal.comp hχc).mul (InnerCount.h2Rep_continuous u) |>.comp
          (by unfold ηx; fun_prop)).norm.pow 2
      have hψ'_cont : Continuous fun x => ‖ψ' (ηx x)‖ ^ 2 :=
        ((((Complex.continuous_ofReal.comp hχc).mul (InnerCount.h2Deriv_continuous u)).add
          ((Complex.continuous_ofReal.comp hχ'c).mul (InnerCount.h2Rep_continuous u))).comp
          (by unfold ηx; fun_prop)).norm.pow 2
      set M0 : ℝ := (Real.sqrt P * Real.exp (a * xR ^ 2 / 4)) ^ 2 *
        (a / 2 + a ^ 2 * xR ^ 2 / 4 + a * xR * (a * xR / 2) + a * xR * P + a * xR * P + P ^ 2 + 1) ^ 2 * 9
      have hdom : IntegrableOn (fun x => M0 * (‖ψ (ηx x)‖ ^ 2 + ‖ψ' (ηx x)‖ ^ 2 + ‖ψ'' (ηx x)‖ ^ 2))
          (Icc xL xR) volume :=
        ((hψ_cont.integrableOn_Icc.add hψ'_cont.integrableOn_Icc).add hψ''_int).const_mul M0
      have hsm_L : AEStronglyMeasurable (fun x => ouW a x * ‖L1W x‖ ^ 2) (volume.restrict (Ioi 0)) :=
        ((continuous_ouW a).aestronglyMeasurable.mul (hsm_vol.norm.pow 2)).restrict
      have hsub : Icc xL xR ⊆ Ioi (0 : ℝ) := fun x hx => show (0 : ℝ) < x by linarith [hx.1, hxL34]
      have hdom_ioi : IntegrableOn ((Icc xL xR).indicator
          (fun x => M0 * (‖ψ (ηx x)‖ ^ 2 + ‖ψ' (ηx x)‖ ^ 2 + ‖ψ'' (ηx x)‖ ^ 2))) (Ioi 0) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
        exact hdom
      refine hdom_ioi.mono' hsm_L (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ouW_pos a x).le (sq_nonneg _))]
      by_cases hx : x ∈ Icc xL xR
      · rw [indicator_of_mem hx]
        have hx0 : 0 ≤ x := by linarith only [hx.1, hxL34]
        have hxR0 : 0 ≤ xR := by linarith only [hxL_lt, hxL34]
        have hou1 : ouW a x ≤ 1 := by unfold ouW; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha, sq_nonneg x])
        have hxsq : x ^ 2 ≤ xR ^ 2 := by nlinarith only [hx0, hx.2]
        have hexp : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * xR ^ 2 / 4) :=
          Real.exp_le_exp.mpr (by nlinarith only [ha, hxsq])
        have hL_pt : ‖L1W x‖ ≤ (Real.sqrt P * Real.exp (a * xR ^ 2 / 4)) *
            (a / 2 + a ^ 2 * xR ^ 2 / 4 + a * xR * (a * xR / 2) + a * xR * P + a * xR * P + P ^ 2 + 1) *
            (‖ψ (ηx x)‖ + ‖ψ' (ηx x)‖ + ‖ψ'' (ηx x)‖) := by
          have heq : L1W x = ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
              (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) + ((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x)) := by
            simp only [L1W, W'', W']; push_cast; ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          set C1 := a / 2 + a ^ 2 * xR ^ 2 / 4 + a * xR * (a * xR / 2) + a * xR * P + a * xR * P + P ^ 2 + 1
          have h1 : |a / 2 - a ^ 2 * x ^ 2 / 4| ≤ C1 := by
            have hax2 : a ^ 2 * x ^ 2 ≤ a ^ 2 * xR ^ 2 := mul_le_mul_of_nonneg_left hxsq (sq_nonneg a)
            have haxR : 0 ≤ a * xR := mul_nonneg ha.le hxR0
            have haxRP : 0 ≤ a * xR * P := mul_nonneg haxR hP0.le
            have haxR2 : 0 ≤ a * xR * (a * xR / 2) := by positivity
            simp only [C1]
            rw [abs_le]; constructor <;> linarith only [ha, hax2, haxRP, haxR2,
              mul_nonneg (sq_nonneg a) (sq_nonneg x), mul_nonneg (sq_nonneg a) (sq_nonneg xR), sq_nonneg P]
          have h2 : P ^ 2 ≤ C1 := by
            have haxR : 0 ≤ a * xR := mul_nonneg ha.le hxR0
            have haxRP : 0 ≤ a * xR * P := mul_nonneg haxR hP0.le
            have haxR2 : 0 ≤ a * xR * (a * xR / 2) := by positivity
            simp only [C1]
            linarith only [ha, haxRP, haxR2, mul_nonneg (sq_nonneg a) (sq_nonneg xR)]
          have hsum : ‖((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) + ((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x)‖ ≤
              C1 * (‖ψ (ηx x)‖ + ‖ψ' (ηx x)‖ + ‖ψ'' (ηx x)‖) := by
            have hn1 : ‖((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x)‖ =
                |a / 2 - a ^ 2 * x ^ 2 / 4| * ‖ψ (ηx x)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hn2 : ‖((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x)‖ = P ^ 2 * ‖ψ'' (ηx x)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]
            refine (norm_add_le _ _).trans ?_
            rw [hn1, hn2]
            have hC1_0 : 0 ≤ C1 := by linarith only [h2, sq_nonneg P]
            nlinarith only [h1, h2, hC1_0, norm_nonneg (ψ (ηx x)), norm_nonneg (ψ' (ηx x)), norm_nonneg (ψ'' (ηx x))]
          calc Real.sqrt P * Real.exp (a * x ^ 2 / 4) * _
              ≤ (Real.sqrt P * Real.exp (a * xR ^ 2 / 4)) *
                  (C1 * (‖ψ (ηx x)‖ + ‖ψ' (ηx x)‖ + ‖ψ'' (ηx x)‖)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hsum (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have hsq3 : (‖ψ (ηx x)‖ + ‖ψ' (ηx x)‖ + ‖ψ'' (ηx x)‖) ^ 2 ≤
            9 * (‖ψ (ηx x)‖ ^ 2 + ‖ψ' (ηx x)‖ ^ 2 + ‖ψ'' (ηx x)‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖ψ (ηx x)‖ - ‖ψ' (ηx x)‖), sq_nonneg (‖ψ' (ηx x)‖ - ‖ψ'' (ηx x)‖),
            sq_nonneg (‖ψ (ηx x)‖ - ‖ψ'' (ηx x)‖), sq_nonneg (‖ψ (ηx x)‖ + ‖ψ' (ηx x)‖ + ‖ψ'' (ηx x)‖)]
        have hL2 := pow_le_pow_left₀ (norm_nonneg _) hL_pt 2
        rw [mul_pow] at hL2
        calc ouW a x * ‖L1W x‖ ^ 2 ≤ 1 * ‖L1W x‖ ^ 2 := mul_le_mul_of_nonneg_right hou1 (sq_nonneg _)
          _ = ‖L1W x‖ ^ 2 := one_mul _
          _ ≤ M0 * (‖ψ (ηx x)‖ ^ 2 + ‖ψ' (ηx x)‖ ^ 2 + ‖ψ'' (ηx x)‖ ^ 2) := by
              have hM0_eq : M0 = ((Real.sqrt P * Real.exp (a * xR ^ 2 / 4)) *
                  (a / 2 + a ^ 2 * xR ^ 2 / 4 + a * xR * (a * xR / 2) + a * xR * P + a * xR * P + P ^ 2 + 1)) ^ 2 * 9 := by
                simp only [M0]; ring
              rw [hM0_eq, mul_assoc]
              exact hL2.trans (mul_le_mul_of_nonneg_left hsq3 (sq_nonneg _))
      · rw [indicator_of_notMem hx]
        have hxout : x ∉ Ioo xL xR := fun hm => hx ⟨hm.1.le, hm.2.le⟩
        rw [(hW_supp x hxout).2.2.2, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hsm_ou : AEStronglyMeasurable L1W (ouMeasure a) :=
      (hsm_vol.restrict).mono_ac (ouMeasure_ac' a)
    rw [memLp_two_iff_integrable_sq_norm hsm_ou]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hL1_int.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm]
  set fH : 𝓗 := hL1W_mem.toLp L1W
  have hW'c_top : Continuous W' := by
    unfold W' ψ' ψ
    have h1 := InnerCount.h2Rep_continuous u
    have h2 := InnerCount.h2Deriv_continuous u
    have hηc : Continuous ηx := by unfold ηx; fun_prop
    fun_prop
  -- Verify `⟪ouGen ha v, w⟫ = ⟪v, fH⟫` for every `v : ouDomain ha` via two IBPs on `[xL, xR]`
  have hadj : ∀ v : ouDomain ha, inner ℂ (ouGen ha v) w = inner ℂ (v : 𝓗) fH := by
    intro v
    have : IsFiniteMeasure (ouMeasure a) := isFiniteMeasure_ouMeasure ha
    have hv := ouRep_domain ha v
    have hvf := ouRep_spec ha (mem_formDomain_of_ouDomain ha v)
    have hW'_ac : ∀ a₁ b₁ : ℝ, ((ouW a b₁ : ℝ) : ℂ) * W' b₁ - ((ouW a a₁ : ℝ) : ℂ) * W' a₁ =
        ∫ x in a₁..b₁, ((ouW a x : ℝ) : ℂ) * L1W x := by
      -- Notice `ouW a x * W' x = √P * e^{-ax²/4} * ((ax/2) ψ(ηx x) + P ψ'(ηx x))`
      have hprod_eq : ∀ x, ((ouW a x : ℝ) : ℂ) * W' x =
          ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) : ℝ) : ℂ) *
            (((a * x / 2 : ℝ) : ℂ) * ψ (ηx x) + (P : ℂ) * ψ' (ηx x)) := fun x => by
        simp only [W']; rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 2; unfold ouW
        rw [show Real.exp (-(a * x ^ 2 / 2)) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) =
          Real.sqrt P * (Real.exp (-(a * x ^ 2 / 2)) * Real.exp (a * x ^ 2 / 4)) by ring,
          ← Real.exp_add]
        congr 2; ring
      have hL1_eq : ∀ x, ((ouW a x : ℝ) : ℂ) * L1W x =
          ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) : ℝ) : ℂ) *
            (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) + ((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x)) := fun x => by
        simp only [L1W, W'', W']
        have he : ((ouW a x : ℝ) : ℂ) * ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) =
            ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; unfold ouW
          rw [show Real.exp (-(a * x ^ 2 / 2)) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) =
            Real.sqrt P * (Real.exp (-(a * x ^ 2 / 2)) * Real.exp (a * x ^ 2 / 4)) by ring,
            ← Real.exp_add]
          congr 2; ring
        calc ((ouW a x : ℝ) : ℂ) * (_ - _)
            = (((ouW a x : ℝ) : ℂ) * ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ)) *
                ((((a / 2 + a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) +
                  ((a * x * P : ℝ) : ℂ) * ψ' (ηx x) + ((P ^ 2 : ℝ) : ℂ) * ψ'' (ηx x)) -
                ((a * x : ℝ) : ℂ) * (((a * x / 2 : ℝ) : ℂ) * ψ (ηx x) + (P : ℂ) * ψ' (ηx x))) := by ring
          _ = _ := by rw [he]; push_cast; ring
      have hψ'x_ac : ∀ s₁ s₂ : ℝ, ψ' (ηx s₂) - ψ' (ηx s₁) =
          ∫ x in s₁..s₂, (P : ℂ) * ψ'' (ηx x) := fun s₁ s₂ => by
        rw [hψ'_ac (ηx s₁) (ηx s₂)]
        have hcomp := intervalIntegral.integral_comp_mul_add (f := ψ'') (a := s₁) (b := s₂)
          (c := P) (d := c₀ - P) hP0.ne'
        have hfn : (fun x => ψ'' (P * x + (c₀ - P))) = fun x => ψ'' (ηx x) := by
          funext x; congr 1; unfold ηx; ring
        have ha1 : P * s₁ + (c₀ - P) = ηx s₁ := by unfold ηx; ring
        have hb1 : P * s₂ + (c₀ - P) = ηx s₂ := by unfold ηx; ring
        rw [hfn, ha1, hb1, Complex.real_smul] at hcomp
        rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ hP0.ne', Complex.ofReal_one, one_mul]
      have hψ''x_ii : ∀ s₁ s₂ : ℝ, IntervalIntegrable (fun x => (P : ℂ) * ψ'' (ηx x)) volume s₁ s₂ := by
        intro s₁ s₂
        have hψ''2 : MemLp ψ'' 2 volume := by
          have h1 : MemLp (fun η => ((smoothCut D η : ℝ) : ℂ) * f'' η) 2 volume :=
            (InnerCount.multFun_memLp hχc.measurable hχb (hu.2.2.1.toLp f'')).ae_eq
              (by filter_upwards [hu.2.2.1.coeFn_toLp] with η hη; simp [hη])
          have h2 : MemLp (fun η => 2 * ((smoothCut' D η : ℝ) : ℂ) * f' η) 2 volume :=
            ((InnerCount.multFun_memLp hχ'c.measurable (fun t => (hχ.2.2.2.2.2.2 t).1)
              (InnerCount.h2DerivLp u)).const_mul 2).ae_eq (by
                filter_upwards [InnerCount.h2DerivLp_ae u] with η hη; simp only [hη]; ring)
          have h3 : MemLp (fun η => ((smoothCut'' D η : ℝ) : ℂ) * f η) 2 volume :=
            (InnerCount.multFun_memLp hχ''c.measurable (fun t => (hχ.2.2.2.2.2.2 t).2) (u : L2R)).ae_eq
              (by filter_upwards [hu.1] with η hη; simp [hη])
          exact (h1.add h2).add h3
        have hcomp : MemLp (fun x => ψ'' (ηx x)) 2 volume := by
          have hη_lin : ∀ x, P * x + (c₀ - P) = ηx x := fun x => by simp only [ηx]; ring
          have hqmp_mul : MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => P * x) volume volume := by
            have hm : Measurable (fun x : ℝ => P * x) := measurable_const.mul measurable_id
            exact ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
              rw [Measure.map_apply hm hs, Real.volume_preimage_mul_left hP0.ne', h0, mul_zero]⟩
          have h1 : Integrable (fun η => ‖ψ'' η‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm hψ''2.aestronglyMeasurable).mp hψ''2
          have h2 : Integrable (fun x => ‖ψ'' (ηx x)‖ ^ 2) volume :=
            ((h1.comp_add_right (c₀ - P)).comp_mul_left' hP0.ne').congr
              (Eventually.of_forall fun x => by dsimp only; rw [hη_lin x])
          have hsm : AEStronglyMeasurable (fun x => ψ'' (ηx x)) volume :=
            (hψ''2.aestronglyMeasurable.comp_quasiMeasurePreserving
              (((MeasureTheory.measurePreserving_add_right volume (c₀ - P)).quasiMeasurePreserving).comp hqmp_mul)).congr
              (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [hη_lin x])
          exact (memLp_two_iff_integrable_sq_norm hsm).mpr h2
        exact (InnerCount.memLp_two_intervalIntegrable hcomp s₁ s₂).const_mul (P : ℂ)
      have hle : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → ((ouW a s₂ : ℝ) : ℂ) * W' s₂ - ((ouW a s₁ : ℝ) : ℂ) * W' s₁ =
          ∫ x in s₁..s₂, ((ouW a x : ℝ) : ℂ) * L1W x := by
        intro s₁ s₂ hs
        -- Split `ouW * W' = A(x) + B(x) * ψ'(ηx x)` where `A` is `C¹` and `B` is `C^∞`
        set A : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) * (a * x / 2) : ℝ) : ℂ) * ψ (ηx x)
        set A' : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) : ℝ) : ℂ) *
          (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ψ (ηx x) + ((a * x * P / 2 : ℝ) : ℂ) * ψ' (ηx x))
        set B : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) * P : ℝ) : ℂ)
        set B' : ℝ → ℂ := fun x => ((Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) * (-(a * x * P / 2)) : ℝ) : ℂ)
        have hAd : ∀ x, HasDerivAt A (A' x) x := fun x => by
          have he : HasDerivAt (fun s => Real.sqrt P * Real.exp (-(a * s ^ 2 / 4)) * (a * s / 2))
              (Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) * (a / 2 - a ^ 2 * x ^ 2 / 4)) x := by
            have h1 : HasDerivAt (fun s => -(a * s ^ 2 / 4)) (-(a * x / 2)) x := by
              have := (((hasDerivAt_pow 2 x).const_mul a).div_const 4).neg
              refine this.congr_deriv ?_; ring
            have h2 : HasDerivAt (fun s => a * s / 2) (a / 2) x :=
              (((hasDerivAt_id x).const_mul a).div_const 2).congr_deriv (by ring)
            refine ((h1.exp.const_mul (Real.sqrt P)).mul h2).congr_deriv ?_; ring
          have hηd : HasDerivAt ηx P x :=
            ((((hasDerivAt_id x).sub_const 1).const_mul P).const_add c₀).congr_deriv (by ring)
          have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x he).mul ((hψ_d (ηx x)).scomp x hηd)
          refine h1.congr_deriv ?_
          simp only [A', Function.comp_apply, Complex.ofRealCLM_apply, Complex.real_smul]
          push_cast; ring
        have hBd : ∀ x, HasDerivAt B (B' x) x := fun x => by
          have h1 : HasDerivAt (fun s => -(a * s ^ 2 / 4)) (-(a * x / 2)) x := by
            have := (((hasDerivAt_pow 2 x).const_mul a).div_const 4).neg
            refine this.congr_deriv ?_; ring
          have h2 : HasDerivAt (fun s => Real.sqrt P * Real.exp (-(a * s ^ 2 / 4)) * P)
              (Real.sqrt P * Real.exp (-(a * x ^ 2 / 4)) * (-(a * x * P / 2))) x :=
            ((h1.exp.const_mul (Real.sqrt P)).mul_const P).congr_deriv (by ring)
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h2
        have hAc : Continuous A' := by
          unfold A' ψ ψ'
          have h1 := InnerCount.h2Rep_continuous u; have h2 := InnerCount.h2Deriv_continuous u
          have hηc : Continuous ηx := by unfold ηx; fun_prop
          fun_prop
        have hBc : Continuous B' := by unfold B'; fun_prop
        have hAint : A s₂ - A s₁ = ∫ x in s₁..s₂, A' x :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hAd x) (hAc.intervalIntegrable s₁ s₂)).symm
        have hBint : ∀ t₁ t₂, B t₂ - B t₁ = ∫ x in t₁..t₂, B' x := fun t₁ t₂ =>
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hBd x) (hBc.intervalIntegrable t₁ t₂)).symm
        have hibpB := InnerCount.ibp_ac_interval (fun t₁ t₂ => hBc.intervalIntegrable t₁ t₂) hψ''x_ii
          hBint hψ'x_ac hs
        have hψ'c : Continuous (fun x => ψ' (ηx x)) := by
          unfold ψ'
          have h1 := InnerCount.h2Rep_continuous u; have h2 := InnerCount.h2Deriv_continuous u
          have hηc : Continuous ηx := by unfold ηx; fun_prop
          fun_prop
        have hiB : IntervalIntegrable (fun x => B' x * ψ' (ηx x) + B x * ((P : ℂ) * ψ'' (ηx x))) volume s₁ s₂ :=
          ((hBc.mul hψ'c).intervalIntegrable s₁ s₂).add
            ((hψ''x_ii s₁ s₂).continuousOn_mul (by unfold B; fun_prop))
        have hsum := congrArg₂ (· + ·) hAint hibpB.symm
        rw [← intervalIntegral.integral_add (hAc.intervalIntegrable s₁ s₂) hiB] at hsum
        calc ((ouW a s₂ : ℝ) : ℂ) * W' s₂ - ((ouW a s₁ : ℝ) : ℂ) * W' s₁
            = (A s₂ - A s₁) + (B s₂ * ψ' (ηx s₂) - B s₁ * ψ' (ηx s₁)) := by
              rw [hprod_eq s₂, hprod_eq s₁]; simp only [A, B]; push_cast; ring
          _ = ∫ x in s₁..s₂, (A' x + (B' x * ψ' (ηx x) + B x * ((P : ℂ) * ψ'' (ηx x)))) := hsum
          _ = ∫ x in s₁..s₂, ((ouW a x : ℝ) : ℂ) * L1W x :=
              intervalIntegral.integral_congr fun x _ => by rw [hL1_eq x]; simp only [A', B, B']; push_cast; ring
      intro a₁ b₁
      rcases le_total a₁ b₁ with hab | hba
      · exact hle a₁ b₁ hab
      · rw [intervalIntegral.integral_symm, ← hle b₁ a₁ hba]; ring
    -- Compute both inner products as integrals over `[xL, xR]`
    have hL_eq : inner ℂ (ouGen ha v) w =
        ∫ x in xL..xR, conj (((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) * W x := by
      rw [MeasureTheory.L2.inner_def, integral_ouMeasure]
      have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
          ouW a x • ⟪(ouGen ha v : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ =
            (Ioc xL xR).indicator (fun x => conj (((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) * W x) x := by
        filter_upwards [ae_Ioi_of_ouMeasure hw_ae] with x hx
        rw [hx, RCLike.inner_apply, Complex.real_smul]
        by_cases hm : x ∈ Ioc xL xR
        · rw [indicator_of_mem hm, map_mul, Complex.conj_ofReal]; ring
        · rw [indicator_of_notMem hm]
          have hout : x ∉ Ioo xL xR := fun h => hm ⟨h.1, h.2.le⟩
          rw [(hW_supp x hout).1, zero_mul, mul_zero]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (fun x hx => show (0 : ℝ) < x by linarith only [hxL34, (mem_Ioc.mp hx).1]),
        ← intervalIntegral.integral_of_le hxL_lt.le]
    have hR_eq : inner ℂ (v : 𝓗) fH =
        ∫ x in xL..xR, conj (ouRep ha (v : 𝓗) x) * (((ouW a x : ℝ) : ℂ) * L1W x) := by
      rw [MeasureTheory.L2.inner_def, integral_ouMeasure]
      have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
          ouW a x • ⟪((v : 𝓗) : ℝ → ℂ) x, (fH : ℝ → ℂ) x⟫_ℂ =
            (Ioc xL xR).indicator (fun x => conj (ouRep ha (v : 𝓗) x) * (((ouW a x : ℝ) : ℂ) * L1W x)) x := by
        filter_upwards [ae_Ioi_of_ouMeasure hvf.2.1, ae_Ioi_of_ouMeasure hL1W_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, Complex.real_smul]
        by_cases hm : x ∈ Ioc xL xR
        · rw [indicator_of_mem hm]; ring
        · rw [indicator_of_notMem hm]
          have hout : x ∉ Ioo xL xR := fun h => hm ⟨h.1, h.2.le⟩
          rw [(hW_supp x hout).2.2.2, zero_mul, mul_zero]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (fun x hx => show (0 : ℝ) < x by linarith only [hxL34, (mem_Ioc.mp hx).1]),
        ← intervalIntegral.integral_of_le hxL_lt.le]
    rw [hL_eq, hR_eq]
    -- Two IBPs on `[xL, xR]` with zero boundary terms!
    set vR := fun x => conj (ouRep ha (v : 𝓗) x)
    set vD := fun x => conj (ouRepD ha (v : 𝓗) x)
    set mD := fun x => conj (((ouW a x : ℝ) : ℂ) * ouRepD ha (v : 𝓗) x)
    set mG := fun x => conj (((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x)
    have hhi_ou : IntegrableOn (fun x => ((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) (Ioi 0) volume :=
      integrableOn_ouW_smul ha ((Lp.memLp (ouGen ha v)).integrable one_le_two)
    have hI1 : ∫ x in xL..xR, mG x * W x = -∫ x in xL..xR, mD x * W' x := by
      have hmG_ii : ∀ s₁ s₂, s₁ ∈ Icc xL xR → s₂ ∈ Icc xL xR → IntervalIntegrable mG volume s₁ s₂ := by
        intro s₁ s₂ hs₁ hs₂
        have hc : IntegrableOn mG (Ioi 0) volume := Complex.conjCLE.toContinuousLinearMap.integrable_comp hhi_ou
        rw [intervalIntegrable_iff]
        exact hc.mono_set fun x hx => by
          rw [uIoc_eq_union] at hx
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact mem_Ioi.mpr (by linarith only [hxL34, hs₁.1, hs₂.1, h1])
      -- Directly use `ibp_ac_interval` on `[xL, xR]` by extending `mG` by `0` outside `[xL, xR]`
      have hmD_ac : ∀ s₁ s₂, xL ≤ s₁ → s₁ ≤ xR → xL ≤ s₂ → s₂ ≤ xR →
          mD s₂ - mD s₁ = ∫ x in s₁..s₂, mG x := by
        intro s₁ s₂ h1a _ h2a _
        have hflux : ∀ x, 0 ≤ x → ((ouW a x : ℝ) : ℂ) * ouRepD ha (v : 𝓗) x =
            ∫ t in (0 : ℝ)..x, ((ouW a t : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) t := fun x hx => by
          rw [hv.2.2.2 x hx, setIntegral_ouMeasure_Ioc hx, intervalIntegral.integral_of_le hx]
        have hdiff : ((ouW a s₂ : ℝ) : ℂ) * ouRepD ha (v : 𝓗) s₂ -
            ((ouW a s₁ : ℝ) : ℂ) * ouRepD ha (v : 𝓗) s₁ =
            ∫ x in s₁..s₂, ((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x := by
          have hs₁0 : (0 : ℝ) ≤ s₁ := by linarith only [hxL34, h1a]
          have hs₂0 : (0 : ℝ) ≤ s₂ := by linarith only [hxL34, h2a]
          rw [hflux s₂ hs₂0, hflux s₁ hs₁0]
          have hi1 : IntegrableOn (fun x => ((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) (Ioc 0 s₁) volume :=
            hhi_ou.mono_set Ioc_subset_Ioi_self
          have hi2 : IntegrableOn (fun x => ((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) (Ioc 0 s₂) volume :=
            hhi_ou.mono_set Ioc_subset_Ioi_self
          rcases le_total s₁ s₂ with hle | hle
          · have ha1 := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁0 |>.mpr hi1)
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr
                (hhi_ou.mono_set fun x hx => mem_Ioi.mpr (by linarith only [hxL34, h1a, hx.1])))
            linear_combination -ha1
          · rw [intervalIntegral.integral_symm s₂ s₁]
            have ha1 := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₂0 |>.mpr hi2)
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr
                (hhi_ou.mono_set fun x hx => mem_Ioi.mpr (by linarith only [hxL34, h2a, hx.1])))
            linear_combination ha1
        have hc := congrArg (starRingEnd ℂ) hdiff
        rw [map_sub] at hc
        rw [hc]
        have hi_ii : IntervalIntegrable (fun x => ((ouW a x : ℝ) : ℂ) * (ouGen ha v : ℝ → ℂ) x) volume s₁ s₂ := by
          rw [intervalIntegrable_iff]
          exact hhi_ou.mono_set fun x hx => by
            rw [uIoc_eq_union] at hx
            rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact mem_Ioi.mpr (by linarith only [hxL34, h1a, h2a, h1])
        exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi_ii).symm
      -- Build globally-defined truncated `mD̃, mG̃` equal to `mD, mG` on `[xL, xR]` to call `ibp_ac_interval`
      set mG_t : ℝ → ℂ := (Icc xL xR).indicator mG
      set mD_t : ℝ → ℂ := fun x => mD xL + ∫ t in xL..x, mG_t t
      have hmG_t_ii : ∀ s₁ s₂, IntervalIntegrable mG_t volume s₁ s₂ := fun s₁ s₂ => by
        have h1 : Integrable mG_t volume := by
          rw [integrable_indicator_iff measurableSet_Icc]
          have hi := (hmG_ii xL xR ⟨le_rfl, hxL_lt.le⟩ ⟨hxL_lt.le, le_rfl⟩)
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxL_lt.le).mp hi
        exact h1.intervalIntegrable
      have hmD_t_ac : ∀ s₁ s₂, mD_t s₂ - mD_t s₁ = ∫ t in s₁..s₂, mG_t t := fun s₁ s₂ => by
        simp only [mD_t]
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hmG_t_ii xL s₁) (hmG_t_ii s₁ s₂)
        linear_combination -h1
      have hW_ac : ∀ s₁ s₂, W s₂ - W s₁ = ∫ t in s₁..s₂, W' t := fun s₁ s₂ =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW_d x) (hW'c_top.intervalIntegrable s₁ s₂)).symm
      have hW'_ii : ∀ s₁ s₂, IntervalIntegrable W' volume s₁ s₂ := fun s₁ s₂ =>
        hW'c_top.intervalIntegrable s₁ s₂
      have hibp := InnerCount.ibp_ac_interval hmG_t_ii hW'_ii hmD_t_ac hW_ac hxL_lt.le
      have hW0L : W xL = 0 := (hW_supp xL (fun h => lt_irrefl _ h.1)).1
      have hW0R : W xR = 0 := (hW_supp xR (fun h => lt_irrefl _ h.2)).1
      rw [hW0L, hW0R, mul_zero, mul_zero, sub_self] at hibp
      have hmD_eq : ∀ x ∈ Icc xL xR, mD_t x = mD x := fun x hx => by
        simp only [mD_t]
        have heq : ∫ t in xL..x, mG_t t = ∫ t in xL..x, mG t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hx.1] at ht
            exact Set.indicator_of_mem (⟨ht.1, ht.2.trans hx.2⟩ : t ∈ Icc xL xR) mG
        rw [heq, ← hmD_ac xL x le_rfl hxL_lt.le hx.1 hx.2]; ring
      have heq_int : ∫ x in xL..xR, (mG_t x * W x + mD_t x * W' x) =
          ∫ x in xL..xR, (mG x * W x + mD x * W' x) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hxL_lt.le] at hx
          simp only [mG_t, Set.indicator_of_mem hx, hmD_eq x hx]
      rw [heq_int] at hibp
      have hi_gW : IntervalIntegrable (fun x => mG x * W x) volume xL xR :=
        (hmG_ii xL xR ⟨le_rfl, hxL_lt.le⟩ ⟨hxL_lt.le, le_rfl⟩).mul_continuousOn
          (continuous_iff_continuousAt.mpr fun x => (hW_d x).continuousAt).continuousOn
      have hi_dW' : IntervalIntegrable (fun x => mD x * W' x) volume xL xR := by
        have hc : ContinuousOn mD (uIcc xL xR) := by
          rw [uIcc_of_le hxL_lt.le]
          exact Complex.conjCLE.continuous.continuousOn.comp
            (((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
              (hv.1.mono fun x hx => show (0 : ℝ) ≤ x by linarith only [hxL34, hx.1])) (mapsTo_univ _ _)
        exact (hW'_ii xL xR).continuousOn_mul hc
      rw [intervalIntegral.integral_add hi_gW hi_dW'] at hibp
      linear_combination hibp
    have hI2 : -∫ x in xL..xR, mD x * W' x =
        ∫ x in xL..xR, vR x * (((ouW a x : ℝ) : ℂ) * L1W x) := by
      -- Notice `mD x * W' x = vD x * (ouW a x * W' x)`
      have hrew : ∫ x in xL..xR, mD x * W' x =
          ∫ x in xL..xR, vD x * (((ouW a x : ℝ) : ℂ) * W' x) :=
        intervalIntegral.integral_congr fun x _ => by
          simp only [mD, vD, map_mul, Complex.conj_ofReal]; ring
      rw [hrew]
      -- Truncate `vD` outside `[xL, xR]` so `ibp_ac_interval` applies cleanly
      set vD_t : ℝ → ℂ := (Icc xL xR).indicator vD
      set vR_t : ℝ → ℂ := fun x => vR xL + ∫ t in xL..x, vD_t t
      have hvDc : ContinuousOn vD (Icc xL xR) :=
        Complex.conjCLE.continuous.continuousOn.comp
          (hv.1.mono fun x hx => show (0 : ℝ) ≤ x by linarith only [hxL34, hx.1]) (mapsTo_univ _ _)
      have hvD_t_ii : ∀ s₁ s₂, IntervalIntegrable vD_t volume s₁ s₂ := fun s₁ s₂ =>
        ((integrable_indicator_iff measurableSet_Icc).mpr hvDc.integrableOn_Icc).intervalIntegrable
      have hvR_t_ac : ∀ s₁ s₂, vR_t s₂ - vR_t s₁ = ∫ t in s₁..s₂, vD_t t := fun s₁ s₂ => by
        simp only [vR_t]
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hvD_t_ii xL s₁) (hvD_t_ii s₁ s₂)
        linear_combination -h1
      have hL1W_ii : ∀ s₁ s₂, IntervalIntegrable (fun x => ((ouW a x : ℝ) : ℂ) * L1W x) volume s₁ s₂ := by
        intro s₁ s₂
        have h1 : IntegrableOn (fun x => ((ouW a x : ℝ) : ℂ) * L1W x) (Ioi 0) volume :=
          integrableOn_ouW_smul ha (hL1W_mem.integrable one_le_two)
        -- `L1W = 0` outside `(xL, xR) ⊂ (0, ∞)`, so integrable on all of `ℝ`
        have h2 : Integrable (fun x => ((ouW a x : ℝ) : ℂ) * L1W x) volume := by
          have hind : (fun x => ((ouW a x : ℝ) : ℂ) * L1W x) =
              (Ioi 0).indicator (fun x => ((ouW a x : ℝ) : ℂ) * L1W x) := by
            funext x; by_cases hx : 0 < x
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx, (hW_supp x (fun hm => hx (by linarith only [hxL34, hm.1]))).2.2.2, mul_zero]
          rw [hind, integrable_indicator_iff measurableSet_Ioi]; exact h1
        exact h2.intervalIntegrable
      have hibp := InnerCount.ibp_ac_interval hvD_t_ii hL1W_ii hvR_t_ac hW'_ac hxL_lt.le
      have hW'0L : W' xL = 0 := (hW_supp xL (fun h => lt_irrefl _ h.1)).2.1
      have hW'0R : W' xR = 0 := (hW_supp xR (fun h => lt_irrefl _ h.2)).2.1
      rw [hW'0L, hW'0R, mul_zero, mul_zero, mul_zero, mul_zero, sub_self] at hibp
      have hvR_eq : ∀ x ∈ Icc xL xR, vR_t x = vR x := fun x hx => by
        simp only [vR_t]
        have heq : ∫ t in xL..x, vD_t t = ∫ t in xL..x, vD t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hx.1] at ht
            exact Set.indicator_of_mem (⟨ht.1, ht.2.trans hx.2⟩ : t ∈ Icc xL xR) vD
        have hv1_ii : IntervalIntegrable (ouRepD ha (v : 𝓗)) volume xL x :=
          (hv.1.mono fun t ht => show (0 : ℝ) ≤ t by linarith only [hxL34, ht.1]).intervalIntegrable_of_Icc hx.1
        have hftc : vR x - vR xL = ∫ t in xL..x, vD t := by
          have h1 : ouRep ha (v : 𝓗) x - ouRep ha (v : 𝓗) xL = ∫ t in xL..x, ouRepD ha (v : 𝓗) t :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t ht => by rw [uIcc_of_le hx.1] at ht; exact hv.2.2.1 t (by linarith only [hxL34, ht.1]))
              hv1_ii).symm
          have h2 := congrArg (starRingEnd ℂ) h1
          rw [map_sub] at h2; rw [h2]
          exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hv1_ii).symm
        rw [heq, ← hftc]; ring
      have heq_int : ∫ x in xL..xR, (vD_t x * (((ouW a x : ℝ) : ℂ) * W' x) +
            vR_t x * (((ouW a x : ℝ) : ℂ) * L1W x)) =
          ∫ x in xL..xR, (vD x * (((ouW a x : ℝ) : ℂ) * W' x) +
            vR x * (((ouW a x : ℝ) : ℂ) * L1W x)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hxL_lt.le] at hx
          simp only [vD_t, Set.indicator_of_mem hx, hvR_eq x hx]
      rw [heq_int] at hibp
      have hi1 : IntervalIntegrable (fun x => vD x * (((ouW a x : ℝ) : ℂ) * W' x)) volume xL xR :=
        (hvDc.mul ((Complex.continuous_ofReal.comp (continuous_ouW a)).mul hW'c_top).continuousOn).intervalIntegrable_of_Icc hxL_lt.le
      have hi2 : IntervalIntegrable (fun x => vR x * (((ouW a x : ℝ) : ℂ) * L1W x)) volume xL xR := by
        have hvRc : ContinuousOn vR (uIcc xL xR) := by
          rw [uIcc_of_le hxL_lt.le]
          exact Complex.conjCLE.continuous.continuousOn.comp
            (hvf.1.mono fun x hx => show (0 : ℝ) ≤ x by linarith only [hxL34, hx.1]) (mapsTo_univ _ _)
        exact (hL1W_ii xL xR).continuousOn_mul hvRc
      rw [intervalIntegral.integral_add hi1 hi2] at hibp
      linear_combination -hibp
    rw [hI1, hI2]
  obtain ⟨hw, houGen⟩ := ouGen_adjoint ha w fH hadj
  refine ⟨hw, ?_, ?_⟩
  -- Assertion 1: `U(z w - ouGen w)`
  · have h1 := gaugeU_ae (a := a) (c₀ := c₀) hP0 (z • w - ouGen ha ⟨w, hw⟩)
    have h2 : ((z • w - ouGen ha ⟨w, hw⟩ : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => z * W x - L1W x := by
      filter_upwards [Lp.coeFn_sub (z • w) (ouGen ha ⟨w, hw⟩), Lp.coeFn_smul z w, hw_ae,
        (by rw [houGen]; exact hL1W_mem.coeFn_toLp : (ouGen ha ⟨w, hw⟩ : ℝ → ℂ) =ᵐ[ouMeasure a] L1W)]
        with x ha1 ha2 ha3 ha4
      rw [ha1, Pi.sub_apply, ha2, Pi.smul_apply, smul_eq_mul, ha3, ha4]
    have hcomp := ae_comp_gXi (a := a) (c₀ := c₀) hP0 h2
    filter_upwards [h1, hcomp] with η hη1 hη2
    rw [hη1]; unfold uFun; rw [hη2]
    by_cases h2D : |η| ≤ 2 * D
    · have hge : c₀ - P / 2 ≤ η := by linarith [(abs_le.mp h2D).1, hc0P2]
      rw [gXi_of_ge hge, gXi'_of_ge hge]
      set x := 1 + (η - c₀) / P
      have hxof : xof P c₀ η = x := rfl
      have hηx : ηx x = η := by unfold ηx; simp only [x]; field_simp; ring
      have hsqrt : Real.sqrt (1 / P * ouW a x) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) = 1 := by
        unfold ouW
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
        have he : Real.sqrt (Real.exp (-(a * x ^ 2 / 2))) = Real.exp (-(a * x ^ 2 / 4)) := by
          rw [← Real.exp_half]; congr 1; ring
        rw [he]
        have h1 : (Real.sqrt P)⁻¹ * Real.sqrt P = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hP0).ne'
        have h2 : Real.exp (-(a * x ^ 2 / 4)) * Real.exp (a * x ^ 2 / 4) = 1 := by
          rw [← Real.exp_add, show -(a * x ^ 2 / 4) + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero]
        calc (Real.sqrt P)⁻¹ * Real.exp (-(a * x ^ 2 / 4)) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))
            = ((Real.sqrt P)⁻¹ * Real.sqrt P) * (Real.exp (-(a * x ^ 2 / 4)) * Real.exp (a * x ^ 2 / 4)) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      have hsqrtC : ((Real.sqrt (1 / P * ouW a x) : ℝ) : ℂ) *
          ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hsqrt, Complex.ofReal_one]
      have hfac : z * W x - L1W x = ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
          ((z - ((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ)) * ψ η - ((P ^ 2 : ℝ) : ℂ) * ψ'' η) := by
        simp only [W, L1W, W'', W', hηx]; push_cast; ring
      rw [hfac, ← mul_assoc, hsqrtC, one_mul, hxof]
      simp only [ψ, ψ'']
      have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      push_cast; field_simp; ring
    · have h2D' : 2 * D ≤ |η| := (not_le.mp h2D).le
      obtain ⟨h0, h1, h2⟩ := hχ.2.2.2.2.2.1 η h2D'
      have hxout : gXi P c₀ η ∉ Ioo xL xR := by
        intro hm
        have hge : 1 / 2 ≤ gXi P c₀ η := by linarith only [hxL34, hm.1]
        have hηeq : η = ηx (gXi P c₀ η) := calc
          η = gEta P c₀ (gXi P c₀ η) := (gEta_gXi hP0 η).symm
          _ = ηx (gXi P c₀ η) := gEta_of_ge hge
        have h1 : -(2 * D) < η := by
          rw [hηeq]; unfold ηx; have := hm.1; rw [hxLd] at this; unfold xof at this
          have : (-2 * D - c₀) / P < gXi P c₀ η - 1 := by linarith
          rw [div_lt_iff₀ hP0] at this; linarith
        have h2 : η < 2 * D := by
          rw [hηeq]; unfold ηx; have := hm.2; rw [hxRd] at this; unfold xof at this
          have : gXi P c₀ η - 1 < (2 * D - c₀) / P := by linarith
          rw [lt_div_iff₀ hP0] at this; linarith
        linarith [abs_lt.mpr ⟨h1, h2⟩]
      rw [(hW_supp _ hxout).1, (hW_supp _ hxout).2.2.2]
      simp [h0, h1, h2]
  -- Assertion 2: `U(z w - commonOp w)` using `commonOp_eq_dil` and `ouRepD ha w = W'`
  · have hWc : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW_d x).continuousAt
    have houRep_eq : ∀ x, 0 < x → ouRep ha w x = W x := by
      have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ouRep ha w x = W x :=
        ae_Ioi_of_ouMeasure ((ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w, hw⟩)).2.1.symm.trans hw_ae)
      have heqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
        ((ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w, hw⟩)).1.mono Ioi_subset_Ici_self)
        hWc.continuousOn
      exact fun x hx => heqOn hx
    have houRepD_eq : ∀ x, 0 < x → ouRepD ha w x = W' x := fun x hx => by
      have h1 : HasDerivAt (ouRep ha w) (ouRepD ha w x) x := (ouRep_domain ha ⟨w, hw⟩).2.2.1 x hx
      have h2 : HasDerivAt (ouRep ha w) (W' x) x :=
        (hW_d x).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hx) houRep_eq)
      exact h1.unique h2
    have hcomm_eq := commonOp_eq_dil ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩
    have h2 : ((z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩ : 𝓗) :
        ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => z * W x - ((ν : ℂ) * L1W x - (((1 - ν) * a : ℝ) : ℂ) * ((x : ℂ) * W' x) +
          ((Pr.μ - Pr.E x : ℝ) : ℂ) * W x) := by
      rw [hcomm_eq]
      set t1 : 𝓗 := (ν : ℂ) • ouGen ha ⟨w, hw⟩
      set t2 : 𝓗 := (((1 - ν) * a : ℝ) : ℂ) • dilOp ha ⟨w, hw⟩
      set t3 : 𝓗 := mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound w
      filter_upwards [Lp.coeFn_sub (z • w) (t1 - t2 + t3), Lp.coeFn_smul z w,
        Lp.coeFn_add (t1 - t2) t3, Lp.coeFn_sub t1 t2,
        Lp.coeFn_smul (ν : ℂ) (ouGen ha ⟨w, hw⟩), Lp.coeFn_smul (((1 - ν) * a : ℝ) : ℂ) (dilOp ha ⟨w, hw⟩),
        hw_ae, (by rw [houGen]; exact hL1W_mem.coeFn_toLp : (ouGen ha ⟨w, hw⟩ : ℝ → ℂ) =ᵐ[ouMeasure a] L1W),
        dilOp_ae ha ⟨w, hw⟩, mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound w,
        (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hx0
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, Pi.sub_apply,
        h5, Pi.smul_apply, smul_eq_mul, h6, Pi.smul_apply, smul_eq_mul, h7, h8, h9, h10, h7,
        houRepD_eq x (mem_Ioi.mp hx0)]
      rfl
    have h1 := gaugeU_ae (a := a) (c₀ := c₀) hP0
      (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩)
    have hcomp := ae_comp_gXi (a := a) (c₀ := c₀) hP0 h2
    filter_upwards [h1, hcomp] with η hη1 hη2
    rw [hη1]; unfold uFun; rw [hη2]
    by_cases h2D : |η| ≤ 2 * D
    · have hge : c₀ - P / 2 ≤ η := by linarith [(abs_le.mp h2D).1, hc0P2]
      rw [gXi_of_ge hge, gXi'_of_ge hge]
      set x := 1 + (η - c₀) / P
      have hxof : xof P c₀ η = x := rfl
      have hηx : ηx x = η := by unfold ηx; simp only [x]; field_simp; ring
      have hsqrt : Real.sqrt (1 / P * ouW a x) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) = 1 := by
        unfold ouW
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
        have he : Real.sqrt (Real.exp (-(a * x ^ 2 / 2))) = Real.exp (-(a * x ^ 2 / 4)) := by
          rw [← Real.exp_half]; congr 1; ring
        rw [he]
        have h1 : (Real.sqrt P)⁻¹ * Real.sqrt P = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hP0).ne'
        have h2 : Real.exp (-(a * x ^ 2 / 4)) * Real.exp (a * x ^ 2 / 4) = 1 := by
          rw [← Real.exp_add, show -(a * x ^ 2 / 4) + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero]
        calc (Real.sqrt P)⁻¹ * Real.exp (-(a * x ^ 2 / 4)) * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))
            = ((Real.sqrt P)⁻¹ * Real.sqrt P) * (Real.exp (-(a * x ^ 2 / 4)) * Real.exp (a * x ^ 2 / 4)) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      have hsqrtC : ((Real.sqrt (1 / P * ouW a x) : ℝ) : ℂ) *
          ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hsqrt, Complex.ofReal_one]
      have hfac : z * W x - ((ν : ℂ) * L1W x - (((1 - ν) * a : ℝ) : ℂ) * ((x : ℂ) * W' x) +
            ((Pr.μ - Pr.E x : ℝ) : ℂ) * W x) =
          ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
            ((z + ((Pr.E x - Pr.μ + a ^ 2 * (2 - ν) * x ^ 2 / 4 - ν * a / 2 : ℝ) : ℂ)) * ψ η +
              ((a * (1 - ν) * x * P : ℝ) : ℂ) * ψ' η - ((ν * P ^ 2 : ℝ) : ℂ) * ψ'' η) := by
        simp only [W, L1W, W'', W', hηx]; push_cast; ring
      rw [hfac, ← mul_assoc, hsqrtC, one_mul, hxof]
      simp only [ψ, ψ', ψ'']
      have hνne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      push_cast; field_simp; ring
    · have h2D' : 2 * D ≤ |η| := (not_le.mp h2D).le
      obtain ⟨h0, h1, h2⟩ := hχ.2.2.2.2.2.1 η h2D'
      have hxout : gXi P c₀ η ∉ Ioo xL xR := by
        intro hm
        have hge : 1 / 2 ≤ gXi P c₀ η := by linarith only [hxL34, hm.1]
        have hηeq : η = ηx (gXi P c₀ η) := calc
          η = gEta P c₀ (gXi P c₀ η) := (gEta_gXi hP0 η).symm
          _ = ηx (gXi P c₀ η) := gEta_of_ge hge
        have h1 : -(2 * D) < η := by
          rw [hηeq]; unfold ηx; have := hm.1; rw [hxLd] at this; unfold xof at this
          have : (-2 * D - c₀) / P < gXi P c₀ η - 1 := by linarith
          rw [div_lt_iff₀ hP0] at this; linarith
        have h2 : η < 2 * D := by
          rw [hηeq]; unfold ηx; have := hm.2; rw [hxRd] at this; unfold xof at this
          have : gXi P c₀ η - 1 < (2 * D - c₀) / P := by linarith
          rw [lt_div_iff₀ hP0] at this; linarith
        linarith [abs_lt.mpr ⟨h1, h2⟩]
      rw [(hW_supp _ hxout).1, (hW_supp _ hxout).2.1, (hW_supp _ hxout).2.2.2]
      simp [h0, h1, h2]

end Pullback

end CutoffParametrix

/-! ### Section 4: Normalized bracket identity and localized parametrix comparison -/

section LocalBracket

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Conjugate of a bounded multiplier `M.op` by `gaugeU.symm` equals `InnerCount.multOp (M.f ∘ gXi)`. -/
lemma conjU_symm_mult (ha : 0 < a) {P c₀ : ℝ} (hP0 : 0 < P) (M : Mult) :
    conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm (M.op : 𝓗 →L[ℂ] 𝓗) =
      InnerCount.multOp (fun η => M.f (gXi P c₀ η))
        (M.meas.comp (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hP0 η).continuousAt).measurable)
        M.K M.K0 (fun η => M.bound (gXi P c₀ η)) := by
  have _ := ha
  ext1 g
  apply Lp.ext
  set U := gaugeU (a := a) (c₀ := c₀) hP0
  have h1 := gaugeU_ae (a := a) (c₀ := c₀) hP0 (M.op (U.symm g))
  have h2 := M.op_ae (U.symm g)
  have h3 := gaugeU_symm_ae (a := a) (c₀ := c₀) hP0 g
  have h23 : ((M.op (U.symm g) : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((M.f x : ℝ) : ℂ) * vFun P c₀ a (g : ℝ → ℂ) x := by
    filter_upwards [h2, h3] with x hx2 hx3
    rw [hx2, hx3]
  have h4 := ae_comp_gXi (a := a) (c₀ := c₀) hP0 h23
  filter_upwards [h1, h4, InnerCount.multOp_ae _ M.K0 (fun η => M.bound (gXi P c₀ η)) g] with η hη1 hη4 hη5
  change (U (M.op (U.symm g)) : ℝ → ℂ) η = _
  rw [hη1, hη5]; unfold uFun; rw [hη4]; unfold vFun
  rw [gEta_gXi hP0 η]
  have hne : ((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (gXi'_pos hP0 η) (ouW_pos a _))).ne'
  calc ((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℝ) : ℂ) *
        (((M.f (gXi P c₀ η) : ℝ) : ℂ) * (((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℝ) : ℂ)⁻¹ * (g : ℝ → ℂ) η))
      = (((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℝ) : ℂ) *
          ((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℝ) : ℂ)⁻¹) *
          (((M.f (gXi P c₀ η) : ℝ) : ℂ) * (g : ℝ → ℂ) η) := by ring
    _ = ((M.f (gXi P c₀ η) : ℝ) : ℂ) * (g : ℝ → ℂ) η := by rw [mul_inv_cancel₀ hne, one_mul]

/-- **Exact normalized bracket identity** (`innerfinitev4:exact-bracket`):
`Š_z = w_β G_β (I - q_β R_β) w_β` on `L²(ℝ)`, where `G_β = P² U Γ_z U⁻¹`,
`R_β = ν P² U Φ_z U⁻¹`, `w_β(η) = (Pr.Sr hν0).f (gXi P c₀ η) / P`,
`q_β(η) = Pr.E (gXi P c₀ η) / (ν P²)`. -/
theorem schur_eq_normalized (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ Mw : ℝ}
    (hν0 : 0 < ν) (hP0 : 0 < P) (hMw0 : 0 ≤ Mw)
    (hw_bd : ∀ η, |(Pr.Sr hν0).f (gXi P c₀ η) / P| ≤ Mw)
    (hq_bd : ∀ η, |Pr.E (gXi P c₀ η) / (ν * P ^ 2)| ≤ 1 / 2)
    (Γz Φz : 𝓗 →L[ℂ] 𝓗) :
    let U := gaugeU (a := a) (c₀ := c₀) hP0
    have hgXi_m : Measurable (gXi P c₀) :=
      (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hP0 η).continuousAt).measurable
    let wβ := InnerCount.multOp (fun η => (Pr.Sr hν0).f (gXi P c₀ η) / P)
      (((Pr.Sr hν0).meas.comp hgXi_m).div_const P) Mw hMw0 hw_bd
    let qβ := InnerCount.multOp (fun η => Pr.E (gXi P c₀ η) / (ν * P ^ 2))
      ((Pr.ME.meas.comp hgXi_m).div_const (ν * P ^ 2)) (1 / 2) (by norm_num) hq_bd
    let Gβ := ((P ^ 2 : ℝ) : ℂ) • conjU U.symm Γz
    let Rβ := ((ν * P ^ 2 : ℝ) : ℂ) • conjU U.symm Φz
    conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME Γz Φz) = wβ * Gβ * (1 - qβ * Rβ) * wβ := by
  intro U hgXi_m wβ qβ Gβ Rβ
  have hw_eq : conjU U.symm ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) = (P : ℂ) • wβ := by
    rw [conjU_symm_mult ha hP0 (Pr.Sr hν0)]
    ext1 g; apply Lp.ext
    filter_upwards [InnerCount.multOp_ae _ (Pr.Sr hν0).K0 _ g,
      Lp.coeFn_smul (P : ℂ) (wβ g), InnerCount.multOp_ae _ hMw0 hw_bd g] with η h1 h2 h3
    rw [h1, show (((P : ℂ) • wβ) g : L2R) = (P : ℂ) • wβ g from rfl, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
    push_cast; field_simp
  have hq_eq : conjU U.symm (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) = ((ν * P ^ 2 : ℝ) : ℂ) • qβ := by
    rw [conjU_symm_mult ha hP0 Pr.ME]
    ext1 g; apply Lp.ext
    filter_upwards [InnerCount.multOp_ae _ Pr.ME.K0 _ g,
      Lp.coeFn_smul ((ν * P ^ 2 : ℝ) : ℂ) (qβ g),
      InnerCount.multOp_ae (m := fun η => Pr.E (gXi P c₀ η) / (ν * P ^ 2))
        ((Pr.ME.meas.comp hgXi_m).div_const (ν * P ^ 2)) (by norm_num) hq_bd g] with η h1 h2 h3
    rw [h1, show ((((ν * P ^ 2 : ℝ) : ℂ) • qβ) g : L2R) = ((ν * P ^ 2 : ℝ) : ℂ) • qβ g from rfl,
      h2, Pi.smul_apply, smul_eq_mul, h3]
    have hνne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
    show ((Pr.E (gXi P c₀ η) : ℝ) : ℂ) * g η = _
    push_cast; field_simp
  have hS_decomp : schurOp (Pr.Sr hν0) Pr.ME Γz Φz =
      ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) * Γz * (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) * Φz) *
        ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) := by
    ext1 g
    rw [schurOp_apply]
    change (Pr.Sr hν0).op (Γz ((Pr.Sr hν0).op g - Pr.ME.op (Φz ((Pr.Sr hν0).op g)))) =
      (Pr.Sr hν0).op (Γz ((Pr.Sr hν0).op g - Pr.ME.op (Φz ((Pr.Sr hν0).op g))))
    rfl
  rw [hS_decomp, conjU_mul, conjU_mul, conjU_mul, conjU_sub, conjU_one, conjU_mul, hw_eq, hq_eq]
  ext1 g
  change (P : ℂ) • wβ (conjU U.symm Γz ((P : ℂ) • wβ g -
      ((ν * P ^ 2 : ℝ) : ℂ) • qβ (conjU U.symm Φz ((P : ℂ) • wβ g)))) =
    wβ (((P ^ 2 : ℝ) : ℂ) • conjU U.symm Γz (wβ g -
      qβ (((ν * P ^ 2 : ℝ) : ℂ) • conjU U.symm Φz (wβ g))))
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Helper: bound `‖L2R‖` from pointwise domination by `C₁ ‖f₁‖ + C₂ ‖f₂‖ + C₃ ‖f₃‖`. -/
lemma norm_le_of_ae_le_three {h f₁ f₂ f₃ : L2R} {C₁ C₂ C₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hae : ∀ᵐ t ∂volume, ‖(h : ℝ → ℂ) t‖ ≤ C₁ * ‖(f₁ : ℝ → ℂ) t‖ + C₂ * ‖(f₂ : ℝ → ℂ) t‖ + C₃ * ‖(f₃ : ℝ → ℂ) t‖) :
    ‖h‖ ≤ C₁ * ‖f₁‖ + C₂ * ‖f₂‖ + C₃ * ‖f₃‖ := by
  set F₁ : Lp ℝ 2 volume := (Lp.memLp f₁).norm.toLp _
  set F₂ : Lp ℝ 2 volume := (Lp.memLp f₂).norm.toLp _
  set F₃ : Lp ℝ 2 volume := (Lp.memLp f₃).norm.toLp _
  have hFn : ∀ (x : L2R), ‖(Lp.memLp x).norm.toLp (fun t => ‖(x : ℝ → ℂ) t‖)‖ = ‖x‖ := fun x => by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (Lp.memLp x).norm.coeFn_toLp).trans (eLpNorm_norm (x : ℝ → ℂ) (Lp.aestronglyMeasurable x))
  have hle_lp : ‖h‖ ≤ ‖C₁ • F₁ + C₂ • F₂ + C₃ • F₃‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [hae, Lp.coeFn_add (C₁ • F₁ + C₂ • F₂) (C₃ • F₃), Lp.coeFn_add (C₁ • F₁) (C₂ • F₂),
      Lp.coeFn_smul C₁ F₁, Lp.coeFn_smul C₂ F₂, Lp.coeFn_smul C₃ F₃,
      (Lp.memLp f₁).norm.coeFn_toLp, (Lp.memLp f₂).norm.coeFn_toLp, (Lp.memLp f₃).norm.coeFn_toLp]
      with t ht h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h6, h7, h8, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact ht
  have htri' : ‖C₁ • F₁ + C₂ • F₂ + C₃ • F₃‖ ≤ C₁ * ‖f₁‖ + C₂ * ‖f₂‖ + C₃ * ‖f₃‖ := by
    calc ‖C₁ • F₁ + C₂ • F₂ + C₃ • F₃‖
        ≤ ‖C₁ • F₁‖ + ‖C₂ • F₂‖ + ‖C₃ • F₃‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = C₁ * ‖F₁‖ + C₂ * ‖F₂‖ + C₃ * ‖F₃‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hC₁, abs_of_nonneg hC₂, abs_of_nonneg hC₃]
      _ = C₁ * ‖f₁‖ + C₂ * ‖f₂‖ + C₃ * ‖f₃‖ := by rw [hFn f₁, hFn f₂, hFn f₃]
  exact hle_lp.trans htri'

/-- **Thermal cutoff parametrix** for any `v ∈ H²(ℝ)` solving `Ω • v - ∂²v = f`:
bounds `‖G_β(χ f) - χ v‖` in terms of `‖e^φ v‖` and `‖e^φ v'‖`. -/
lemma thermal_cutoff_parametrix (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ Z D εc : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hP0 : 0 < P) (hZ : 0 ≤ Z) (hD1 : 1 ≤ D)
    (h2ZD : 2 * Z ≤ D) (hDP : 2 * D + |c₀| ≤ P / 4) (hεc0 : 0 ≤ εc)
    {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hΓn : ‖Γ z‖ ≤ 16 / ‖z‖) (hz0 : 0 < ‖z‖)
    (ht_loc : ∀ η, |η| ≤ 2 * D → |a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2)| ≤ εc)
    (v : InnerCount.H2Domain) (f : L2R)
    (hv_eq : (z / ((P ^ 2 : ℝ) : ℂ)) • (v : L2R) - InnerCount.d2Op v = f) :
    have hD : 0 < D := by linarith
    have hχ := smoothCut_props hD
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    let χM := InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb
    let U := gaugeU (a := a) (c₀ := c₀) hP0
    let Gβ := ((P ^ 2 : ℝ) : ℂ) • conjU U.symm (Γ z)
    let Ω : ℂ := z / ((P ^ 2 : ℝ) : ℂ)
    let κ : ℝ := Real.sqrt ‖Ω‖
    have hκ0 : 0 < κ := Real.sqrt_pos.mpr (by
      simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]; positivity)
    have hφ := agmonPhi_props hZ hD (γ := 1 / 8) (by norm_num) hκ0
    have hφc : Continuous (agmonPhi Z D (1 / 8) κ) :=
      continuous_iff_continuousAt.mpr fun t => (hφ.2.1 t).continuousAt
    have hφabs : ∀ t, |agmonPhi Z D (1 / 8) κ t| ≤ 2 * (1 / 8) * κ * D :=
      fun t => by rw [abs_of_nonneg (hφ.1 t).1]; exact (hφ.1 t).2
    let eφ := expMult (agmonPhi Z D (1 / 8) κ) hφc.measurable hφabs
    ‖Gβ (χM f) - χM (v : L2R)‖ ≤
      16 / ‖Ω‖ * ((εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (v : L2R)‖ +
        (4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (InnerCount.h2DerivLp v)‖) := by
  intro hD hχ hχc hχb χM U Gβ Ω κ hκ0 hφ hφc hφabs eφ
  have hΩ_norm : ‖Ω‖ = ‖z‖ / P ^ 2 := by
    simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]
  have hΩ0 : 0 < ‖Ω‖ := by rw [hΩ_norm]; positivity
  have hGβn : ‖Gβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Gβ‖ = P ^ 2 * ‖conjU U.symm (Γ z)‖ := by
          simp only [Gβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]
      _ ≤ P ^ 2 * ‖Γ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Γ z)) (sq_nonneg P)
      _ ≤ P ^ 2 * (16 / ‖z‖) := mul_le_mul_of_nonneg_left hΓn (sq_nonneg P)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  obtain ⟨hw, hTae, -⟩ := cutoff_pullback_ouDomain Pr ha hν1 hν2 hP0 hD hDP z v
  set w : 𝓗 := U.symm (χM (v : L2R))
  set res : L2R := ((P ^ 2 : ℝ) : ℂ)⁻¹ • U (z • w - ouGen ha ⟨w, hw⟩) - χM f
  have hdiff : χM (v : L2R) - Gβ (χM f) = Gβ res := by
    have hleft := HΓ.left z hzΓ ⟨w, hw⟩
    have hU_w : Gβ (((P ^ 2 : ℝ) : ℂ)⁻¹ • U (z • w - ouGen ha ⟨w, hw⟩)) = χM (v : L2R) := by
      simp only [Gβ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hP0.ne')), one_smul]
      change U (Γ z (U.symm (U (z • w - ouGen ha ⟨w, hw⟩)))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      have : Γ z (z • w - ouGen ha ⟨w, hw⟩) = w := hleft
      rw [this, LinearIsometryEquiv.apply_symm_apply]
    rw [show res = _ - χM f from rfl, map_sub, hU_w]
  rw [norm_sub_rev, hdiff]
  refine (Gβ.le_opNorm res).trans ((mul_le_mul_of_nonneg_right hGβn (norm_nonneg res)).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv_ae : ∀ᵐ η ∂volume, Ω * InnerCount.h2Rep v η - InnerCount.h2Deriv2 v η = (f : ℝ → ℂ) η := by
    filter_upwards [Lp.coeFn_sub (Ω • (v : L2R)) (InnerCount.d2Op v), Lp.coeFn_smul Ω (v : L2R),
      (InnerCount.h2Rep_spec v).1, InnerCount.d2Op_ae v,
      (by rw [hv_eq] : ((Ω • (v : L2R) - InnerCount.d2Op v : L2R) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ))]
      with η h1 h2 h3 h4 h5
    rw [← h5, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  have hres_ae : ∀ᵐ η ∂volume, ‖(res : ℝ → ℂ) η‖ ≤
      (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖(eφ (v : L2R) : ℝ → ℂ) η‖ +
      (4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖(eφ (InnerCount.h2DerivLp v) : ℝ → ℂ) η‖ +
      0 * ‖(f : ℝ → ℂ) η‖ := by
    filter_upwards [Lp.coeFn_sub (((P ^ 2 : ℝ) : ℂ)⁻¹ • U (z • w - ouGen ha ⟨w, hw⟩)) (χM f),
      Lp.coeFn_smul (((P ^ 2 : ℝ) : ℂ)⁻¹) (U (z • w - ouGen ha ⟨w, hw⟩)), hTae, hv_ae,
      InnerCount.multOp_ae hχc.measurable zero_le_one hχb f,
      expMult_ae _ hφc.measurable hφabs (v : L2R), expMult_ae _ hφc.measurable hφabs (InnerCount.h2DerivLp v),
      (InnerCount.h2Rep_spec v).1, InnerCount.h2DerivLp_ae v]
      with η h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hP0.ne')), one_mul, h5]
    have hn6 : ‖(eφ (v : L2R) : ℝ → ℂ) η‖ = Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖InnerCount.h2Rep v η‖ := by
      dsimp only [eφ]; rw [h6, h8, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hn7 : ‖(eφ (InnerCount.h2DerivLp v) : ℝ → ℂ) η‖ =
        Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖InnerCount.h2Deriv v η‖ := by
      dsimp only [eφ]; rw [h7, h9, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hn6, hn7, zero_mul, add_zero]
    have hres_eq : (z / ((P ^ 2 : ℝ) : ℂ)) * ((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep v η -
          (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv2 v η +
            2 * ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Deriv v η +
            ((smoothCut'' D η : ℝ) : ℂ) * InnerCount.h2Rep v η) +
          ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ) *
            (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep v η) -
          ((smoothCut D η : ℝ) : ℂ) * (f : ℝ → ℂ) η =
        (((smoothCut D η : ℝ) : ℂ) * ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ) -
            ((smoothCut'' D η : ℝ) : ℂ)) * InnerCount.h2Rep v η +
          (-(2 * ((smoothCut' D η : ℝ) : ℂ))) * InnerCount.h2Deriv v η := by
      rw [← h4]; simp only [Ω]; ring
    rw [hres_eq]
    by_cases h2D : |η| ≤ 2 * D
    · have hbt := ht_loc η h2D
      have hχ1 : |smoothCut D η| ≤ 1 := hχb η
      have hχ'2 : |smoothCut' D η| ≤ 2 := (hχ.2.2.2.2.2.2 η).1.trans (div_le_self (by norm_num) hD1)
      have hχ''15 : |smoothCut'' D η| ≤ 15 :=
        (hχ.2.2.2.2.2.2 η).2.trans (div_le_self (by norm_num) (by nlinarith only [hD1]))
      have he1 : 1 ≤ Real.exp (agmonPhi Z D (1 / 8) κ η) := Real.one_le_exp (hφ.1 η).1
      have hdec : ∀ r : ℝ, (|η| ≤ D → r = 0) →
          |r| ≤ |r| * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := fun r hr => by
        by_cases hDle : |η| ≤ D
        · rw [hr hDle, abs_zero, zero_mul, zero_mul]
        · have h1 : Real.exp (-agmonPhi Z D (1 / 8) κ η) ≤ Real.exp (-((1 / 20 : ℝ) * κ * D)) :=
            Real.exp_le_exp.mpr (by linarith [hφ.2.2.2.2.2 h2ZD η (not_le.mp hDle).le])
          have h2 : Real.exp (-agmonPhi Z D (1 / 8) κ η) * Real.exp (agmonPhi Z D (1 / 8) κ η) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h3 : 1 ≤ Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) :=
            h2.symm.le.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg r) h3
      have hc1 : ‖((smoothCut D η : ℝ) : ℂ) * ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ) -
            ((smoothCut'' D η : ℝ) : ℂ)‖ ≤
          (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
        have hA : ‖((smoothCut D η : ℝ) : ℂ) * ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ)‖ ≤
            εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |smoothCut D η| * _ ≤ 1 * εc := mul_le_mul hχ1 hbt (abs_nonneg _) zero_le_one
            _ = εc := one_mul _
            _ ≤ εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := le_mul_of_one_le_right hεc0 he1
        have hB : ‖((smoothCut'' D η : ℝ) : ℂ)‖ ≤
            15 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hdec (smoothCut'' D η) fun h => (hχ.2.2.2.2.1 η h).2.2).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ''15 (Real.exp_pos _).le) (Real.exp_pos _).le)
        linarith [norm_sub_le
          (((smoothCut D η : ℝ) : ℂ) * ((a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2) : ℝ) : ℂ))
          ((smoothCut'' D η : ℝ) : ℂ)]
      have hc2 : ‖-(2 * ((smoothCut' D η : ℝ) : ℂ))‖ ≤
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
        rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        have hd := hdec (smoothCut' D η) fun h => (hχ.2.2.2.2.1 η h).2.1
        calc 2 * |smoothCut' D η|
            ≤ 2 * (2 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η)) := by
              gcongr; exact hd.trans (by gcongr)
          _ = 4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ = ‖_‖ * ‖InnerCount.h2Rep v η‖ + ‖_‖ * ‖InnerCount.h2Deriv v η‖ := by rw [norm_mul, norm_mul]
        _ ≤ ((εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * Real.exp (agmonPhi Z D (1 / 8) κ η)) *
              ‖InnerCount.h2Rep v η‖ +
            (4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η)) *
              ‖InnerCount.h2Deriv v η‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
        _ = _ := by ring
    · obtain ⟨h0, h1, h2⟩ := hχ.2.2.2.2.2.1 η (not_le.mp h2D).le
      simp only [h0, h1, h2, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, sub_zero, add_zero, norm_zero]
      positivity
  have hbd := norm_le_of_ae_le_three (by positivity) (by positivity) le_rfl hres_ae
  simpa only [zero_mul, add_zero] using hbd

set_option maxHeartbeats 600000 in
/-- **Localized bracket comparison (`innerfinitev4:local-bracket`)**:
given coefficient error `ε_c` on `[-2D, 2D]` (`|q_β - q| ≤ ε_c`, `|b_β| ≤ ε_c`, `|d_β| ≤ ε_c`,
`|t_β| ≤ ε_c`), `1 ≤ D`, `2 Z ≤ D`, `2 D + |c₀| ≤ P / 4`, `0 ≤ q_β ≤ 1/2`, `‖Γ_z‖ ≤ 16/‖z‖`,
`‖Φ_z‖ ≤ 16/‖z‖`, and `g` supported in `[-Z, Z]`, bounds `‖G_β(I - q_β R_β)g - χ G_Ω(I - q R_Ω)g‖`
explicitly in terms of `ε_c`, `κ = √|Ω|`, `E_fac = exp(κ/8)`, and `tail = exp(κ/8 - (1/20) κ D)`. -/
theorem local_bracket_approx (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ Z D εc : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hP0 : 0 < P) (hZ : 0 ≤ Z) (hD1 : 1 ≤ D)
    (h2ZD : 2 * Z ≤ D) (hDP : 2 * D + |c₀| ≤ P / 4) (hεc0 : 0 ≤ εc)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hΓn : ‖Γ z‖ ≤ 16 / ‖z‖) (hΦn : ‖Φ z‖ ≤ 16 / ‖z‖)
    (hz0 : 0 < ‖z‖) (hzre : -(1 / 16 : ℝ) * ‖z‖ ≤ z.re)
    (hq_glob : ∀ η, |Pr.E (gXi P c₀ η) / (ν * P ^ 2)| ≤ 1 / 2)
    (hq_loc : ∀ η, |η| ≤ 2 * D →
      |Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ εc ∧
      |a * (1 - ν) * xof P c₀ η / (ν * P)| ≤ εc ∧
      |a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2)| ≤ εc ∧
      |a ^ 2 * xof P c₀ η ^ 2 / (4 * P ^ 2) - a / (2 * P ^ 2)| ≤ εc)
    (g : L2R) (hgsupp : ∀ᵐ t ∂volume, t ∉ Icc (-Z) Z → (g : ℝ → ℂ) t = 0) :
    have hD : 0 < D := by linarith
    have hχ := smoothCut_props hD
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    have hgXi_m : Measurable (gXi P c₀) :=
      (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hP0 η).continuousAt).measurable
    let χM := InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb
    let U := gaugeU (a := a) (c₀ := c₀) hP0
    let Gβ := ((P ^ 2 : ℝ) : ℂ) • conjU U.symm (Γ z)
    let Rβ := ((ν * P ^ 2 : ℝ) : ℂ) • conjU U.symm (Φ z)
    let qβ := InnerCount.multOp (fun η => Pr.E (gXi P c₀ η) / (ν * P ^ 2))
      ((Pr.ME.meas.comp hgXi_m).div_const (ν * P ^ 2)) (1 / 2) (by norm_num) hq_glob
    let Ω : ℂ := z / ((P ^ 2 : ℝ) : ℂ)
    let κ : ℝ := Real.sqrt ‖Ω‖
    let Efac : ℝ := Real.exp (κ / 8)
    let tail : ℝ := Real.exp (κ / 8 - (1 / 20 : ℝ) * κ * D)
    ‖Gβ (g - qβ (Rβ g)) - χM (InnerCount.GRes Ω (g - InnerCount.qMult (InnerCount.ROmega ν⁻¹ Ω g)))‖ ≤
      (16 / ‖Ω‖ * (4 * εc / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) +
        8 / ‖Ω‖ * (16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
            (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail)) +
        64 * εc / ‖Ω‖ ^ 2 * Efac +
        16 / ‖Ω‖ * (8 * εc / ‖Ω‖ ^ 2 * Efac + (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail)) * ‖g‖ := by
  intro hD hχ hχc hχb hgXi_m χM U Gβ Rβ qβ Ω κ Efac tail
  have hν0 : 0 < ν := by linarith
  have hΩ_norm : ‖Ω‖ = ‖z‖ / P ^ 2 := by
    simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]
  have hΩ0 : 0 < ‖Ω‖ := by rw [hΩ_norm]; positivity
  have hΩre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re := by
    have he : Ω.re = z.re / P ^ 2 := by
      simp only [Ω, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [he, hΩ_norm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hzre (sq_nonneg P)
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr hΩ0
  have hΩmem : Ω ∈ slitPlane := (slitSqrt_sector_bounds hΩ0 hΩre).1
  have hL : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hGβn : ‖Gβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Gβ‖ = P ^ 2 * ‖conjU U.symm (Γ z)‖ := by
          simp only [Gβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hP0)]
      _ ≤ P ^ 2 * ‖Γ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Γ z)) (sq_nonneg P)
      _ ≤ P ^ 2 * (16 / ‖z‖) := mul_le_mul_of_nonneg_left hΓn (sq_nonneg P)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hRβn : ‖Rβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Rβ‖ = ν * P ^ 2 * ‖conjU U.symm (Φ z)‖ := by
          simp only [Rβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * P ^ 2)]
      _ ≤ ν * P ^ 2 * ‖Φ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Φ z)) (by positivity)
      _ ≤ 1 * P ^ 2 * (16 / ‖z‖) := by
          have h1 : ν * P ^ 2 ≤ 1 * P ^ 2 := mul_le_mul_of_nonneg_right hν2 (sq_nonneg P)
          exact mul_le_mul h1 hΦn (norm_nonneg _) (by positivity)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hφ := agmonPhi_props hZ hD (γ := 1 / 8) (by norm_num) hκ0
  have hφc : Continuous (agmonPhi Z D (1 / 8) κ) :=
    continuous_iff_continuousAt.mpr fun t => (hφ.2.1 t).continuousAt
  have hφabs : ∀ t, |agmonPhi Z D (1 / 8) κ t| ≤ 2 * (1 / 8) * κ * D :=
    fun t => by rw [abs_of_nonneg (hφ.1 t).1]; exact (hφ.1 t).2
  set eφ := expMult (agmonPhi Z D (1 / 8) κ) hφc.measurable hφabs
  set u : InnerCount.H2Domain := ⟨InnerCount.ROmega ν⁻¹ Ω g, InnerCount.ROmega_mem_H2 hL hΩmem g⟩
  set v : InnerCount.H2Domain := ⟨InnerCount.GRes Ω g, InnerCount.GRes_mem_H2 hΩmem g⟩
  set v₂ : InnerCount.H2Domain := ⟨InnerCount.GRes Ω (InnerCount.qMult (u : L2R)), InnerCount.GRes_mem_H2 hΩmem _⟩
  obtain ⟨hun, hud, hvn, hvd, hv₂n, hv₂d⟩ := model_weighted_bounds hν1 hν2 hZ hD hΩ0 hΩre g hgsupp
  have hexp_mul : Real.exp (-((1 / 20 : ℝ) * κ * D)) * Efac = tail := by
    simp only [Efac, tail]; rw [← Real.exp_add]; congr 1; ring
  have hχ_one_on_g : χM g = g := by
    apply Lp.ext
    filter_upwards [InnerCount.multOp_ae hχc.measurable zero_le_one hχb g, hgsupp] with t ht hgt
    rw [ht]
    by_cases hm : t ∈ Icc (-Z) Z
    · have hDle : |t| ≤ D := (abs_le.mpr hm).trans (by linarith)
      rw [(hχ.2.2.2.2.1 t hDle).1, Complex.ofReal_one, one_mul]
    · rw [hgt hm, mul_zero]
  -- 1. Fuel parametrix `‖Rβ g - χM u‖`
  have hR_err : ‖Rβ g - χM (u : L2R)‖ ≤
      16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac + (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail) * ‖g‖ := by
    obtain ⟨hw, -, hFae⟩ := cutoff_pullback_ouDomain Pr ha hν1 hν2 hP0 hD hDP z u
    set w : 𝓗 := U.symm (χM (u : L2R))
    set res : L2R := ((ν * P ^ 2 : ℝ) : ℂ)⁻¹ •
      U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩) - g
    have hdiff : χM (u : L2R) - Rβ g = Rβ res := by
      have hleft := HΦ.left z hzΦ ⟨w, hw⟩
      have hU_w : Rβ (((ν * P ^ 2 : ℝ) : ℂ)⁻¹ •
          U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩)) =
          χM (u : L2R) := by
        simp only [Rβ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : ν * P ^ 2 ≠ 0)), one_smul]
        change U (Φ z (U.symm (U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩)))) = _
        rw [LinearIsometryEquiv.symm_apply_apply]
        have : Φ z (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩) = w := hleft
        rw [this, LinearIsometryEquiv.apply_symm_apply]
      rw [show res = _ - g from rfl, map_sub, hU_w]
    rw [norm_sub_rev, hdiff]
    refine (Rβ.le_opNorm res).trans ((mul_le_mul_of_nonneg_right hRβn (norm_nonneg res)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have huR := InnerCount.ROmega_right hL hΩmem g
    have hu_eq : ∀ᵐ η ∂volume, (z / ((ν * P ^ 2 : ℝ) : ℂ)) * InnerCount.h2Rep u η -
        InnerCount.h2Deriv2 u η + ((innerQ η : ℝ) : ℂ) * InnerCount.h2Rep u η = (g : ℝ → ℂ) η := by
      have h1 : (((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - InnerCount.d2Op u + InnerCount.qMult (u : L2R) = g := by
        have hR' : (((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - (InnerCount.d2Op u - InnerCount.qMult (u : L2R)) = g := huR
        rw [sub_sub_eq_add_sub, add_sub_right_comm] at hR'; exact hR'
      filter_upwards [Lp.coeFn_add ((((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - InnerCount.d2Op u) (InnerCount.qMult (u : L2R)),
        Lp.coeFn_sub ((((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R)) (InnerCount.d2Op u),
        Lp.coeFn_smul (((ν⁻¹ : ℝ) : ℂ) * Ω) (u : L2R), (InnerCount.h2Rep_spec u).1,
        InnerCount.d2Op_ae u, InnerCount.qMult_ae (u : L2R),
        (by rw [h1] : (((((ν⁻¹ : ℝ) : ℂ) * Ω) • (u : L2R) - InnerCount.d2Op u + InnerCount.qMult (u : L2R) : L2R) : ℝ → ℂ)
          =ᵐ[volume] (g : ℝ → ℂ))] with η h1a h2a h3a h4a h5a h6a h7a
      rw [← h7a, h1a, Pi.add_apply, h2a, Pi.sub_apply, h3a, Pi.smul_apply, smul_eq_mul, h4a, h5a, h6a, h4a]
      have e : z / ((ν * P ^ 2 : ℝ) : ℂ) = ((ν⁻¹ : ℝ) : ℂ) * Ω := by simp only [Ω]; push_cast; field_simp
      rw [e]
    have hres_ae : ∀ᵐ η ∂volume, ‖(res : ℝ → ℂ) η‖ ≤
        (2 * εc + (15 + 2 * εc) * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖(eφ (u : L2R) : ℝ → ℂ) η‖ +
        (εc + 4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖(eφ (InnerCount.h2DerivLp u) : ℝ → ℂ) η‖ +
        0 * ‖(g : ℝ → ℂ) η‖ := by
      have hχg : ∀ᵐ η ∂volume, ((smoothCut D η : ℝ) : ℂ) * (g : ℝ → ℂ) η = (g : ℝ → ℂ) η := by
        filter_upwards [InnerCount.multOp_ae hχc.measurable zero_le_one hχb g,
          (by rw [hχ_one_on_g] : (χM g : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ))] with η h1 h2
        rw [← h1, h2]
      filter_upwards [Lp.coeFn_sub (((ν * P ^ 2 : ℝ) : ℂ)⁻¹ •
            U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩)) g,
        Lp.coeFn_smul (((ν * P ^ 2 : ℝ) : ℂ)⁻¹)
            (U (z • w - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨w, hw⟩)),
        hFae, hu_eq, hχg,
        expMult_ae _ hφc.measurable hφabs (u : L2R), expMult_ae _ hφc.measurable hφabs (InnerCount.h2DerivLp u),
        (InnerCount.h2Rep_spec u).1, InnerCount.h2DerivLp_ae u]
        with η h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : ν * P ^ 2 ≠ 0)), one_mul]
      have hn6 : ‖(eφ (u : L2R) : ℝ → ℂ) η‖ = Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖InnerCount.h2Rep u η‖ := by
        dsimp only [eφ]; rw [h6, h8, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hn7 : ‖(eφ (InnerCount.h2DerivLp u) : ℝ → ℂ) η‖ =
          Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖InnerCount.h2Deriv u η‖ := by
        dsimp only [eφ]; rw [h7, h9, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hn6, hn7, zero_mul, add_zero]
      have hres_eq : (z / ((ν * P ^ 2 : ℝ) : ℂ)) * ((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η -
            (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv2 u η +
              2 * ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Deriv u η +
              ((smoothCut'' D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
            ((Pr.E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ) * (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
            ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) *
              (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Deriv u η +
                ((smoothCut' D η : ℝ) : ℂ) * InnerCount.h2Rep u η) +
            ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2) : ℝ) : ℂ) *
              (((smoothCut D η : ℝ) : ℂ) * InnerCount.h2Rep u η) - (g : ℝ → ℂ) η =
          (((smoothCut D η : ℝ) : ℂ) *
              (((Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η : ℝ) : ℂ) +
                ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2) : ℝ) : ℂ)) +
              ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) * ((smoothCut' D η : ℝ) : ℂ) -
              ((smoothCut'' D η : ℝ) : ℂ)) * InnerCount.h2Rep u η +
            (((smoothCut D η : ℝ) : ℂ) * ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) -
              2 * ((smoothCut' D η : ℝ) : ℂ)) * InnerCount.h2Deriv u η := by
        rw [← h5, ← h4]; push_cast; ring
      rw [hres_eq]
      by_cases h2D : |η| ≤ 2 * D
      · obtain ⟨hbq, hbb, hbd, -⟩ := hq_loc η h2D
        have hχ1 : |smoothCut D η| ≤ 1 := hχb η
        have hχ'2 : |smoothCut' D η| ≤ 2 := (hχ.2.2.2.2.2.2 η).1.trans (div_le_self (by norm_num) hD1)
        have hχ''15 : |smoothCut'' D η| ≤ 15 :=
          (hχ.2.2.2.2.2.2 η).2.trans (div_le_self (by norm_num) (by nlinarith only [hD1]))
        have he1 : 1 ≤ Real.exp (agmonPhi Z D (1 / 8) κ η) := Real.one_le_exp (hφ.1 η).1
        have hdec : ∀ r : ℝ, (|η| ≤ D → r = 0) →
            |r| ≤ |r| * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := fun r hr => by
          by_cases hDle : |η| ≤ D
          · rw [hr hDle, abs_zero, zero_mul, zero_mul]
          · have h1 : Real.exp (-agmonPhi Z D (1 / 8) κ η) ≤ Real.exp (-((1 / 20 : ℝ) * κ * D)) :=
              Real.exp_le_exp.mpr (by linarith [hφ.2.2.2.2.2 h2ZD η (not_le.mp hDle).le])
            have h2 : Real.exp (-agmonPhi Z D (1 / 8) κ η) * Real.exp (agmonPhi Z D (1 / 8) κ η) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have h3 : 1 ≤ Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) :=
              h2.symm.le.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg r) h3
        have hc1 : ‖((smoothCut D η : ℝ) : ℂ) *
              (((Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η : ℝ) : ℂ) +
                ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2) : ℝ) : ℂ)) +
              ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) * ((smoothCut' D η : ℝ) : ℂ) -
              ((smoothCut'' D η : ℝ) : ℂ)‖ ≤
            (2 * εc + (15 + 2 * εc) * Real.exp (-((1 / 20 : ℝ) * κ * D))) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
          have hA : ‖((smoothCut D η : ℝ) : ℂ) *
              (((Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η : ℝ) : ℂ) +
                ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2) : ℝ) : ℂ))‖ ≤
              2 * εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hsum : ‖((Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η : ℝ) : ℂ) +
                ((a ^ 2 * (2 - ν) * xof P c₀ η ^ 2 / (4 * ν * P ^ 2) - a / (2 * P ^ 2) - Pr.μ / (ν * P ^ 2) : ℝ) : ℂ)‖ ≤
                2 * εc := by
              refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
            calc |smoothCut D η| * _ ≤ 1 * (2 * εc) := mul_le_mul hχ1 hsum (norm_nonneg _) zero_le_one
              _ = 2 * εc := one_mul _
              _ ≤ 2 * εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := le_mul_of_one_le_right (by positivity) he1
          have hB : ‖((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) * ((smoothCut' D η : ℝ) : ℂ)‖ ≤
              2 * εc * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            have hd := hdec (smoothCut' D η) fun h => (hχ.2.2.2.2.1 η h).2.1
            calc |a * (1 - ν) * xof P c₀ η / (ν * P)| * |smoothCut' D η|
                ≤ εc * (|smoothCut' D η| * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η)) :=
                  mul_le_mul hbb hd (abs_nonneg _) hεc0
              _ ≤ εc * (2 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η)) := by gcongr
              _ = 2 * εc * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by ring
          have hC : ‖((smoothCut'' D η : ℝ) : ℂ)‖ ≤
              15 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact (hdec (smoothCut'' D η) fun h => (hχ.2.2.2.2.1 η h).2.2).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ''15 (Real.exp_pos _).le) (Real.exp_pos _).le)
          refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
          linarith only [hA, hB, hC]
        have hc2 : ‖((smoothCut D η : ℝ) : ℂ) * ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ) -
              2 * ((smoothCut' D η : ℝ) : ℂ)‖ ≤
            (εc + 4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
          have hA : ‖((smoothCut D η : ℝ) : ℂ) * ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ)‖ ≤
              εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            calc |smoothCut D η| * |a * (1 - ν) * xof P c₀ η / (ν * P)|
                ≤ 1 * εc := mul_le_mul hχ1 hbb (abs_nonneg _) zero_le_one
              _ = εc := one_mul _
              _ ≤ εc * Real.exp (agmonPhi Z D (1 / 8) κ η) := le_mul_of_one_le_right hεc0 he1
          have hB : ‖(2 : ℂ) * ((smoothCut' D η : ℝ) : ℂ)‖ ≤
              4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
            have hd := hdec (smoothCut' D η) fun h => (hχ.2.2.2.2.1 η h).2.1
            calc 2 * |smoothCut' D η|
                ≤ 2 * (2 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η)) := by
                  gcongr; exact hd.trans (by gcongr)
              _ = 4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * Real.exp (agmonPhi Z D (1 / 8) κ η) := by ring
          linarith [norm_sub_le
            (((smoothCut D η : ℝ) : ℂ) * ((a * (1 - ν) * xof P c₀ η / (ν * P) : ℝ) : ℂ))
            (2 * ((smoothCut' D η : ℝ) : ℂ))]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ = ‖_‖ * ‖InnerCount.h2Rep u η‖ + ‖_‖ * ‖InnerCount.h2Deriv u η‖ := by rw [norm_mul, norm_mul]
          _ ≤ ((2 * εc + (15 + 2 * εc) * Real.exp (-((1 / 20 : ℝ) * κ * D))) *
                Real.exp (agmonPhi Z D (1 / 8) κ η)) * ‖InnerCount.h2Rep u η‖ +
              ((εc + 4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) *
                Real.exp (agmonPhi Z D (1 / 8) κ η)) * ‖InnerCount.h2Deriv u η‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
          _ = _ := by ring
      · obtain ⟨h0, h1, h2⟩ := hχ.2.2.2.2.2.1 η (not_le.mp h2D).le
        simp only [h0, h1, h2, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero, norm_zero]
        positivity
    have hres_bd := norm_le_of_ae_le_three (by positivity) (by positivity) le_rfl hres_ae
    rw [zero_mul, add_zero] at hres_bd
    calc ‖res‖ ≤ (2 * εc + (15 + 2 * εc) * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (u : L2R)‖ +
          (εc + 4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (InnerCount.h2DerivLp u)‖ := hres_bd
      _ ≤ (2 * εc + (15 + 2 * εc) * Real.exp (-((1 / 20 : ℝ) * κ * D))) * (4 / ‖Ω‖ * Efac * ‖g‖) +
          (εc + 4 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * (4 / κ * Efac * ‖g‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hun (by positivity))
            (mul_le_mul_of_nonneg_left hud (by positivity))
      _ = (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
            (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * (Real.exp (-((1 / 20 : ℝ) * κ * D)) * Efac)) * ‖g‖ := by ring
      _ = (εc * (8 / ‖Ω‖ + 4 / κ) * Efac + (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail) * ‖g‖ := by
          rw [hexp_mul]
  -- 2. Thermal parametrix for `v = GRes Ω g`
  have hG_err : ‖Gβ g - χM (v : L2R)‖ ≤
      16 / ‖Ω‖ * (4 * εc / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) * ‖g‖ := by
    have h1 := thermal_cutoff_parametrix Pr ha hν1 hν2 hP0 hZ hD1 h2ZD hDP hεc0 HΓ hzΓ hΓn hz0
      (fun η hη => (hq_loc η hη).2.2.2) v g (InnerCount.GRes_right hΩmem g)
    dsimp only at h1
    rw [hχ_one_on_g] at h1
    have h1' : ‖Gβ g - χM (v : L2R)‖ ≤
        16 / ‖Ω‖ * ((εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (v : L2R)‖ +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * ‖eφ (InnerCount.h2DerivLp v)‖) := h1
    refine h1'.trans ?_
    rw [mul_assoc (16 / ‖Ω‖)]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 16 / ‖Ω‖ by positivity)
    calc (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (v : L2R)‖ +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * ‖eφ (InnerCount.h2DerivLp v)‖
        ≤ (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * (4 / ‖Ω‖ * Efac * ‖g‖) +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * (4 / κ * Efac * ‖g‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hvn (by positivity))
            (mul_le_mul_of_nonneg_left hvd (by positivity))
      _ = (4 * εc / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * (Real.exp (-((1 / 20 : ℝ) * κ * D)) * Efac)) * ‖g‖ := by
          ring
      _ = (4 * εc / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) * ‖g‖ := by rw [hexp_mul]
  -- 3. Source parametrix `‖qβ (Rβ g) - χM (qMult u)‖`
  have hq_diff : ‖qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R))‖ ≤
      4 * εc / ‖Ω‖ * Efac * ‖g‖ := by
    have hae : ∀ᵐ η ∂volume, ‖((qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R)) : L2R) : ℝ → ℂ) η‖ ≤
        εc * ‖(eφ (u : L2R) : ℝ → ℂ) η‖ + 0 * ‖(g : ℝ → ℂ) η‖ + 0 * ‖(g : ℝ → ℂ) η‖ := by
      filter_upwards [Lp.coeFn_sub (qβ (χM (u : L2R))) (χM (InnerCount.qMult (u : L2R))),
        InnerCount.multOp_ae (m := fun η => Pr.E (gXi P c₀ η) / (ν * P ^ 2))
          ((Pr.ME.meas.comp hgXi_m).div_const (ν * P ^ 2)) (by norm_num) hq_glob (χM (u : L2R)),
        InnerCount.multOp_ae hχc.measurable zero_le_one hχb (u : L2R),
        InnerCount.multOp_ae hχc.measurable zero_le_one hχb (InnerCount.qMult (u : L2R)),
        InnerCount.qMult_ae (u : L2R), expMult_ae _ hφc.measurable hφabs (u : L2R)]
        with η h1 h2 h3 h4 h5 h6
      have hn6 : ‖(eφ (u : L2R) : ℝ → ℂ) η‖ = Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖(u : L2R) η‖ := by
        dsimp only [eφ]; rw [h6, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, hn6, zero_mul, add_zero, add_zero]
      have hfac : ((Pr.E (gXi P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ) * (((smoothCut D η : ℝ) : ℂ) * (u : L2R) η) -
            ((smoothCut D η : ℝ) : ℂ) * (((innerQ η : ℝ) : ℂ) * (u : L2R) η) =
          (((smoothCut D η : ℝ) * (Pr.E (gXi P c₀ η) / (ν * P ^ 2) - innerQ η) : ℝ) : ℂ) * (u : L2R) η := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases h2D : |η| ≤ 2 * D
      · have hge : c₀ - P / 2 ≤ η := by linarith only [(abs_le.mp h2D).1, le_abs_self c₀, neg_abs_le c₀, hDP, hP0]
        have hgxi : gXi P c₀ η = xof P c₀ η := gXi_of_ge hge
        rw [hgxi]
        have hbq := (hq_loc η h2D).1
        have hχ1 := hχb η
        have he1 : 1 ≤ Real.exp (agmonPhi Z D (1 / 8) κ η) := Real.one_le_exp (hφ.1 η).1
        calc |smoothCut D η| * |Pr.E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| * ‖(u : L2R) η‖
            ≤ 1 * εc * ‖(u : L2R) η‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hχ1 hbq (abs_nonneg _) zero_le_one) (norm_nonneg _)
          _ = εc * ‖(u : L2R) η‖ := by ring
          _ ≤ εc * (Real.exp (agmonPhi Z D (1 / 8) κ η) * ‖(u : L2R) η‖) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) he1) hεc0
      · rw [(hχ.2.2.2.2.2.1 η (not_le.mp h2D).le).1, abs_zero, zero_mul, zero_mul]
        positivity
    have hbd := norm_le_of_ae_le_three hεc0 le_rfl le_rfl hae
    simp only [zero_mul, add_zero] at hbd
    calc ‖qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R))‖ ≤ εc * ‖eφ (u : L2R)‖ := hbd
      _ ≤ εc * (4 / ‖Ω‖ * Efac * ‖g‖) := mul_le_mul_of_nonneg_left hun hεc0
      _ = 4 * εc / ‖Ω‖ * Efac * ‖g‖ := by ring
  have hSrc_err : ‖qβ (Rβ g) - χM (InnerCount.qMult (u : L2R))‖ ≤
      (1 / 2 * (16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
          (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail)) + 4 * εc / ‖Ω‖ * Efac) * ‖g‖ := by
    have hsplit : qβ (Rβ g) - χM (InnerCount.qMult (u : L2R)) =
        qβ (Rβ g - χM (u : L2R)) + (qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R))) := by
      rw [map_sub]; abel
    rw [hsplit]
    have hqβn : ‖qβ‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ _ _
    have h1 : ‖qβ (Rβ g - χM (u : L2R))‖ ≤ 1 / 2 * ‖Rβ g - χM (u : L2R)‖ :=
      (qβ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hqβn (norm_nonneg _))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hR_err (by norm_num))
    calc ‖qβ (Rβ g - χM (u : L2R)) + (qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R)))‖
        ≤ ‖qβ (Rβ g - χM (u : L2R))‖ + ‖qβ (χM (u : L2R)) - χM (InnerCount.qMult (u : L2R))‖ :=
          norm_add_le _ _
      _ ≤ 1 / 2 * (16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
            (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail) * ‖g‖) + 4 * εc / ‖Ω‖ * Efac * ‖g‖ :=
          add_le_add h2 hq_diff
      _ = _ := by ring
  -- 4. Thermal parametrix for `v₂ = GRes Ω (qMult u)`
  have hG2_err : ‖Gβ (χM (InnerCount.qMult (u : L2R))) - χM (v₂ : L2R)‖ ≤
      16 / ‖Ω‖ * (8 * εc / ‖Ω‖ ^ 2 * Efac + (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) * ‖g‖ := by
    have h1 := thermal_cutoff_parametrix Pr ha hν1 hν2 hP0 hZ hD1 h2ZD hDP hεc0 HΓ hzΓ hΓn hz0
      (fun η hη => (hq_loc η hη).2.2.2) v₂ (InnerCount.qMult (u : L2R)) (InnerCount.GRes_right hΩmem _)
    dsimp only at h1
    have h1' : ‖Gβ (χM (InnerCount.qMult (u : L2R))) - χM (v₂ : L2R)‖ ≤
        16 / ‖Ω‖ * ((εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (v₂ : L2R)‖ +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * ‖eφ (InnerCount.h2DerivLp v₂)‖) := h1
    refine h1'.trans ?_
    rw [mul_assoc (16 / ‖Ω‖)]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 16 / ‖Ω‖ by positivity)
    calc (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * ‖eφ (v₂ : L2R)‖ +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * ‖eφ (InnerCount.h2DerivLp v₂)‖
        ≤ (εc + 15 * Real.exp (-((1 / 20 : ℝ) * κ * D))) * (8 / ‖Ω‖ ^ 2 * Efac * ‖g‖) +
          4 * Real.exp (-((1 / 20 : ℝ) * κ * D)) * (8 / (‖Ω‖ * κ) * Efac * ‖g‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hv₂n (by positivity))
            (mul_le_mul_of_nonneg_left hv₂d (by positivity))
      _ = (8 * εc / ‖Ω‖ ^ 2 * Efac +
            (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * (Real.exp (-((1 / 20 : ℝ) * κ * D)) * Efac)) * ‖g‖ := by ring
      _ = (8 * εc / ‖Ω‖ ^ 2 * Efac + (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) * ‖g‖ := by rw [hexp_mul]
  -- 5. Combine all parts
  have htotal : Gβ (g - qβ (Rβ g)) - χM (InnerCount.GRes Ω (g - InnerCount.qMult (InnerCount.ROmega ν⁻¹ Ω g))) =
      (Gβ g - χM (v : L2R)) - Gβ (qβ (Rβ g) - χM (InnerCount.qMult (u : L2R))) -
        (Gβ (χM (InnerCount.qMult (u : L2R))) - χM (v₂ : L2R)) := by
    simp only [map_sub, v, v₂, u]; abel
  rw [htotal]
  have hmid : ‖Gβ (qβ (Rβ g) - χM (InnerCount.qMult (u : L2R)))‖ ≤
      16 / ‖Ω‖ * ((1 / 2 * (16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
          (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail)) + 4 * εc / ‖Ω‖ * Efac) * ‖g‖) :=
    (Gβ.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hGβn (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hSrc_err (by positivity)))
  calc ‖(Gβ g - χM (v : L2R)) - Gβ (qβ (Rβ g) - χM (InnerCount.qMult (u : L2R))) -
          (Gβ (χM (InnerCount.qMult (u : L2R))) - χM (v₂ : L2R))‖
      ≤ ‖Gβ g - χM (v : L2R)‖ + ‖Gβ (qβ (Rβ g) - χM (InnerCount.qMult (u : L2R)))‖ +
          ‖Gβ (χM (InnerCount.qMult (u : L2R))) - χM (v₂ : L2R)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 16 / ‖Ω‖ * (4 * εc / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) * ‖g‖ +
        16 / ‖Ω‖ * ((1 / 2 * (16 / ‖Ω‖ * (εc * (8 / ‖Ω‖ + 4 / κ) * Efac +
            (60 / ‖Ω‖ + 8 * εc / ‖Ω‖ + 16 / κ) * tail)) + 4 * εc / ‖Ω‖ * Efac) * ‖g‖) +
        16 / ‖Ω‖ * (8 * εc / ‖Ω‖ ^ 2 * Efac + (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) * ‖g‖ :=
        add_le_add (add_le_add hG_err hmid) hG2_err
    _ = _ := by ring

end LocalBracket

end ThermoBlowup.SpecChain
