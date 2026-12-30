/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 3): Separated Regime & Headline T1 `ct17_transfer_diff_final`

Proves:
1. `norm_toLpOU_le_three`: pointwise `|f x| ≤ c₁ |g₁ x| + c₂ |g₂ x| + c₃ |g₃ x|` on `Ioi 0`
   implies `‖toLpOU a f‖ ≤ c₁ ‖toLpOU a g₁‖ + c₂ ‖toLpOU a g₂‖ + c₃ ‖toLpOU a g₃‖`.
2. `artOp_diff_norm_le_of_classical`: universal separated-regime `X²` operator-difference bound
   for any classical Neumann pair `(u, v)` at `β₀` evaluated at any `β ≥ β₀`.
3. `ct17_transfer_sep_all`: separated regime (`1 < as - a₀`) for all three columns `(F)`,
   `(frame)`, and `(fast r₁)` with `Msep = 3` (independent of `C` and `Htarget`).
4. **Headline T1 (`ct17_transfer_diff_final`)**: assembles `FinStmt1.ct17_transfer_diff Φ.PF C`
   in the paper's cut order `∀ Htarget ≥ 0, ∃ Kstar > 0, ∀ C, C.H ≤ Htarget → Kstar ≤ C.Kin →
   ct17_transfer_diff Φ.PF C` (`Kstar` depends ONLY on `(Φ, Htarget)`).
-/
import ThermoBlowup.FinT2c

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final
open ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.CentralCol ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.Reg

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 1: Universal separated-regime `X²` operator-difference helper -/

/-- If `|f x| ≤ c₁ |g₁ x| + c₂ |g₂ x| + c₃ |g₃ x|` for all `x > 0` (`c₁, c₂, c₃ ≥ 0`), then
`‖toLpOU a f‖ ≤ c₁ ‖toLpOU a g₁‖ + c₂ ‖toLpOU a g₂‖ + c₃ ‖toLpOU a g₃‖`. -/
lemma norm_toLpOU_le_three {a c₁ c₂ c₃ : ℝ} {f g₁ g₂ g₃ : ℝ → ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hmf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hm₁ : MemLp (fun x => (g₁ x : ℂ)) 2 (ouMeasure a))
    (hm₂ : MemLp (fun x => (g₂ x : ℂ)) 2 (ouMeasure a))
    (hm₃ : MemLp (fun x => (g₃ x : ℂ)) 2 (ouMeasure a))
    (hpt : ∀ x > (0 : ℝ), |f x| ≤ c₁ * |g₁ x| + c₂ * |g₂ x| + c₃ * |g₃ x|) :
    ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ≤
      c₁ * ‖R10.toLpOU a (fun x => (g₁ x : ℂ))‖ +
      c₂ * ‖R10.toLpOU a (fun x => (g₂ x : ℂ))‖ +
      c₃ * ‖R10.toLpOU a (fun x => (g₃ x : ℂ))‖ := by
  have hm_abs : ∀ {g : ℝ → ℝ}, MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((|g x| : ℝ) : ℂ)) 2 (ouMeasure a) ∧
      ‖R10.toLpOU a (fun x => ((|g x| : ℝ) : ℂ))‖ = ‖R10.toLpOU a (fun x => (g x : ℂ))‖ := by
    intro g hmg
    have hm' : MemLp (fun x => ((|g x| : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have hmeas : AEStronglyMeasurable (fun x => ((|g x| : ℝ) : ℂ)) (ouMeasure a) := by
        have h1 := hmg.norm.aestronglyMeasurable
        have h2 : (fun x => ((‖(g x : ℂ)‖ : ℝ) : ℂ)) = fun x => ((|g x| : ℝ) : ℂ) :=
          funext fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [← h2]; exact Complex.continuous_ofReal.comp_aestronglyMeasurable h1
      exact hmg.mono hmeas (Eventually.of_forall fun x => by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
    refine ⟨hm', ?_⟩
    rw [Exact.norm_toLpOU_real hm', Exact.norm_toLpOU_real hmg]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [sq_abs]
  obtain ⟨hma₁, hna₁⟩ := hm_abs hm₁
  obtain ⟨hma₂, hna₂⟩ := hm_abs hm₂
  obtain ⟨hma₃, hna₃⟩ := hm_abs hm₃
  let rhs : HSpace a := (c₁ : ℂ) • R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ)) +
    (c₂ : ℂ) • R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ)) +
    (c₃ : ℂ) • R10.toLpOU a (fun x => ((|g₃ x| : ℝ) : ℂ))
  have hle_rhs : ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ≤ ‖rhs‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top rhs) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [R10.toLpOU_coeFn_of_memLp hmf,
      Lp.coeFn_add ((c₁ : ℂ) • R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ)) +
        (c₂ : ℂ) • R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ)))
        ((c₃ : ℂ) • R10.toLpOU a (fun x => ((|g₃ x| : ℝ) : ℂ))),
      Lp.coeFn_add ((c₁ : ℂ) • R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ)))
        ((c₂ : ℂ) • R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ))),
      Lp.coeFn_smul (c₁ : ℂ) (R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ))),
      Lp.coeFn_smul (c₂ : ℂ) (R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ))),
      Lp.coeFn_smul (c₃ : ℂ) (R10.toLpOU a (fun x => ((|g₃ x| : ℝ) : ℂ))),
      R10.toLpOU_coeFn_of_memLp hma₁, R10.toLpOU_coeFn_of_memLp hma₂,
      R10.toLpOU_coeFn_of_memLp hma₃, CentralCol.ae_pos_ouMeasure a] with
        x qf q123 q12 qs1 qs2 qs3 qa1 qa2 qa3 hx
    rw [qf, q123, Pi.add_apply, q12, Pi.add_apply, qs1, qs2, qs3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, qa1, qa2, qa3,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have e : (c₁ : ℂ) * ((|g₁ x| : ℝ) : ℂ) + (c₂ : ℂ) * ((|g₂ x| : ℝ) : ℂ) + (c₃ : ℂ) * ((|g₃ x| : ℝ) : ℂ) =
        ((c₁ * |g₁ x| + c₂ * |g₂ x| + c₃ * |g₃ x| : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ c₁ * |g₁ x| + c₂ * |g₂ x| + c₃ * |g₃ x| by positivity)]
    exact hpt x hx
  refine hle_rhs.trans ?_
  have h1 := norm_add_le ((c₁ : ℂ) • R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ)) +
    (c₂ : ℂ) • R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ)))
    ((c₃ : ℂ) • R10.toLpOU a (fun x => ((|g₃ x| : ℝ) : ℂ)))
  have h2 := norm_add_le ((c₁ : ℂ) • R10.toLpOU a (fun x => ((|g₁ x| : ℝ) : ℂ)))
    ((c₂ : ℂ) • R10.toLpOU a (fun x => ((|g₂ x| : ℝ) : ℂ)))
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc₁, abs_of_nonneg hc₂, abs_of_nonneg hc₃, hna₁, hna₂, hna₃] at h1 h2
  linarith only [h1, h2]

/-- Universal separated-regime `X²` operator-difference bound for any classical Neumann pair
`(u, v)` at `β₀` evaluated at any `β ≥ β₀` (with `a₀ ≤ as`, `P₀ ≤ Ps`). -/
lemma artOp_diff_norm_le_of_classical {ν β₀ β C_cen : ℝ} {n_cen : ℕ} {wPin : ℝ → ℝ}
    {Ds : ProfileCoupledData ν β (refA ν β)} (Ss : FiveModeData ν β (refA ν β) wPin Ds)
    (hν1 : 1 / 2 ≤ ν)
    (ha₀0 : 0 < refA ν β₀) (ha_le : refA ν β₀ ≤ refA ν β)
    (hP₀0 : 0 < refP ν β₀) (hP_le : refP ν β₀ ≤ refP ν β) (hPs1 : 1 ≤ refP ν β)
    (hμ0 : 0 < refMu ν β₀) (hμ0_1 : refMu ν β₀ ≤ 1)
    (hμs : 0 < refMu ν β) (hμs_1 : refMu ν β ≤ 1)
    (hE0_bd : ∀ x ≥ (0 : ℝ), 0 ≤ profEvalE ν β₀ x ∧ profEvalE ν β₀ x ≤ 2 * refP ν β₀ ^ 2 ∧
      0 ≤ profEvalE ν β₀ x * profF ν β₀ x ∧ profEvalE ν β₀ x * profF ν β₀ x ≤ 100 * refP ν β₀ ^ 2)
    (hEs_bd : ∀ x ≥ (0 : ℝ), 0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ 2 * refP ν β ^ 2 ∧
      0 ≤ profEvalE ν β x * profF ν β x ∧ profEvalE ν β x * profF ν β x ≤ 100 * refP ν β ^ 2)
    (hCcen0 : 0 ≤ C_cen)
    (hcen : ∀ i ∈ centralModes, ‖Ss.psi i‖ ≤ C_cen * refA ν β ^ n_cen ∧
      ‖(Ss.phi i : H2Space (refA ν β))‖ ≤ C_cen * refA ν β ^ n_cen ∧
      |Ss.eig i + refA ν β| ≤ 2 * refA ν β)
    {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂)
    (hm_u0 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hm_v0 : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hm_dilU0 : MemLp (fun x => (dilOp u x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hm_dilV0 : MemLp (fun x => (dilOp v x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hm_ptU0 : MemLp (fun x => (linOpPtU ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hm_ptV0 : MemLp (fun x => (linOpPtV ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β))) :
    let a₀ := refA ν β₀
    let as := refA ν β
    let Ps := refP ν β
    ∃ hm : toX2 as u v ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
      ‖toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) - Ss.artOp ⟨toX2 as u v, hm⟩‖ ≤
        as * (‖R10.toLpOU a₀ (fun x => (dilOp u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (dilOp v x : ℂ))‖) +
        (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) *
          (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by
  let a₀ := refA ν β₀
  let as := refA ν β
  let P₀ := refP ν β₀
  let Ps := refP ν β
  have has0 : 0 < as := lt_of_lt_of_le ha₀0 ha_le
  have hPs0 : 0 < Ps := lt_of_lt_of_le hP₀0 hP_le
  have hPs2 : 1 ≤ Ps ^ 2 := one_le_pow₀ hPs1
  obtain ⟨hm_ptUs, hm_ptVs, hm, hLs⟩ := Exact.linOp_classical Ds hu hv
  refine ⟨hm, ?_⟩
  rw [artOp_eq_linOp_sub_central Ss ⟨toX2 as u v, hm⟩, hLs, sub_sub_eq_add_sub, add_sub_right_comm]
  have htri := norm_add_le
    (toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) - toX2 as (linOpPtU ν β u v) (linOpPtV ν β u v))
    (∑ i ∈ centralModes, Ss.psi i (toX2 as u v) • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)))
  -- Bound the differential difference term componentwise
  have hm_us := (norm_toLpOU_mono ha₀0 ha_le hm_u0).1
  have hm_vs := (norm_toLpOU_mono ha₀0 ha_le hm_v0).1
  have hm_dUs := (norm_toLpOU_mono ha₀0 ha_le hm_dilU0).1
  have hm_dVs := (norm_toLpOU_mono ha₀0 ha_le hm_dilV0).1
  have hdiffU_mem : MemLp (fun x => ((linOpPtU ν β₀ u v x - linOpPtU ν β u v x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_ptU0.sub hm_ptUs using 1; ext x; simp
  have hdiffV_mem : MemLp (fun x => ((linOpPtV ν β₀ u v x - linOpPtV ν β u v x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_ptV0.sub hm_ptVs using 1; ext x; simp
  have hsub_eq : toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) -
      toX2 as (linOpPtU ν β u v) (linOpPtV ν β u v) =
      toX2 as (fun x => linOpPtU ν β₀ u v x - linOpPtU ν β u v x)
        (fun x => linOpPtV ν β₀ u v x - linOpPtV ν β u v x) := by
    have h := toX2_add_smul (a := as) 1 (-1) hm_ptU0 hm_ptV0 hm_ptUs hm_ptVs
    have e1 : (fun x => 1 * linOpPtU ν β₀ u v x + -1 * linOpPtU ν β u v x) =
        fun x => linOpPtU ν β₀ u v x - linOpPtU ν β u v x := funext fun _ => by ring
    have e2 : (fun x => 1 * linOpPtV ν β₀ u v x + -1 * linOpPtV ν β u v x) =
        fun x => linOpPtV ν β₀ u v x - linOpPtV ν β u v x := funext fun _ => by ring
    rw [e1, e2] at h; rw [h]; simp [sub_eq_add_neg]
  have hda_le : |as - a₀| ≤ as := by rw [abs_of_nonneg (sub_nonneg.mpr ha_le)]; linarith only [ha₀0]
  have hdμ_le : |refMu ν β - refMu ν β₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hμs, hμ0_1], by linarith only [hμ0, hμs_1]⟩
  have hνinv : 0 ≤ ν⁻¹ ∧ ν⁻¹ ≤ 2 := by
    have hν0 : 0 < ν := by linarith only [hν1]
    exact ⟨inv_nonneg.mpr hν0.le, (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])⟩
  have hP0s2 : P₀ ^ 2 ≤ Ps ^ 2 := pow_le_pow_left₀ hP₀0.le hP_le 2
  have hptU : ∀ x > (0 : ℝ), |linOpPtU ν β₀ u v x - linOpPtU ν β u v x| ≤
      as * |dilOp u x| + (2 * Ps ^ 2 + 1) * |u x| + 100 * Ps ^ 2 * |v x| := by
    intro x hx
    have h0 := hE0_bd x hx.le; have hs := hEs_bd x hx.le
    have hEd : |profEvalE ν β x - profEvalE ν β₀ x| ≤ 2 * Ps ^ 2 :=
      abs_le.mpr ⟨by linarith only [hs.1, h0.2.1, hP0s2], by linarith only [h0.1, hs.2.1]⟩
    have hEFd : |profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x| ≤ 100 * Ps ^ 2 :=
      abs_le.mpr ⟨by linarith only [hs.2.2.1, h0.2.2.2, hP0s2], by linarith only [h0.2.2.1, hs.2.2.2]⟩
    have hrew : linOpPtU ν β₀ u v x - linOpPtU ν β u v x =
        -(as - a₀) * dilOp u x + (-(refMu ν β - refMu ν β₀) + (profEvalE ν β x - profEvalE ν β₀ x)) * u x +
        (profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x) * v x := by
      unfold linOpPtU dilOp; ring
    rw [hrew]
    have t1 := abs_add_le (-(as - a₀) * dilOp u x +
      (-(refMu ν β - refMu ν β₀) + (profEvalE ν β x - profEvalE ν β₀ x)) * u x)
      ((profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x) * v x)
    have t2 := abs_add_le (-(as - a₀) * dilOp u x)
      ((-(refMu ν β - refMu ν β₀) + (profEvalE ν β x - profEvalE ν β₀ x)) * u x)
    have t3 := abs_add_le (-(refMu ν β - refMu ν β₀)) (profEvalE ν β x - profEvalE ν β₀ x)
    rw [abs_mul] at t1
    rw [abs_mul, abs_mul, abs_neg] at t2
    rw [abs_neg] at t3
    have m1 : |as - a₀| * |dilOp u x| ≤ as * |dilOp u x| := mul_le_mul_of_nonneg_right hda_le (abs_nonneg _)
    have m2 : |-(refMu ν β - refMu ν β₀) + (profEvalE ν β x - profEvalE ν β₀ x)| * |u x| ≤
        (2 * Ps ^ 2 + 1) * |u x| :=
      mul_le_mul_of_nonneg_right (by linarith only [t3, hdμ_le, hEd]) (abs_nonneg _)
    have m3 : |profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x| * |v x| ≤
        100 * Ps ^ 2 * |v x| := mul_le_mul_of_nonneg_right hEFd (abs_nonneg _)
    linarith only [t1, t2, m1, m2, m3]
  have hptV : ∀ x > (0 : ℝ), |linOpPtV ν β₀ u v x - linOpPtV ν β u v x| ≤
      as * |dilOp v x| + 4 * Ps ^ 2 * |u x| + 200 * Ps ^ 2 * |v x| := by
    intro x hx
    have h0 := hE0_bd x hx.le; have hs := hEs_bd x hx.le
    have hEd : |profEvalE ν β x - profEvalE ν β₀ x| ≤ 2 * Ps ^ 2 :=
      abs_le.mpr ⟨by linarith only [hs.1, h0.2.1, hP0s2], by linarith only [h0.1, hs.2.1]⟩
    have hEFd : |profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x| ≤ 100 * Ps ^ 2 :=
      abs_le.mpr ⟨by linarith only [hs.2.2.1, h0.2.2.2, hP0s2], by linarith only [h0.2.2.1, hs.2.2.2]⟩
    have hrew : linOpPtV ν β₀ u v x - linOpPtV ν β u v x =
        -(as - a₀) * dilOp v x + (-ν⁻¹ * (profEvalE ν β x - profEvalE ν β₀ x)) * u x +
        (-ν⁻¹ * (profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x)) * v x := by
      unfold linOpPtV dilOp; ring
    rw [hrew]
    have t1 := abs_add_le (-(as - a₀) * dilOp v x + (-ν⁻¹ * (profEvalE ν β x - profEvalE ν β₀ x)) * u x)
      ((-ν⁻¹ * (profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x)) * v x)
    have t2 := abs_add_le (-(as - a₀) * dilOp v x) ((-ν⁻¹ * (profEvalE ν β x - profEvalE ν β₀ x)) * u x)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hνinv.1] at t1
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg hνinv.1] at t2
    have m1 : |as - a₀| * |dilOp v x| ≤ as * |dilOp v x| := mul_le_mul_of_nonneg_right hda_le (abs_nonneg _)
    have m2 : ν⁻¹ * |profEvalE ν β x - profEvalE ν β₀ x| * |u x| ≤ 4 * Ps ^ 2 * |u x| := by
      have h1 : ν⁻¹ * |profEvalE ν β x - profEvalE ν β₀ x| ≤ 2 * (2 * Ps ^ 2) :=
        mul_le_mul hνinv.2 hEd (abs_nonneg _) two_pos.le
      calc _ ≤ (2 * (2 * Ps ^ 2)) * |u x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = 4 * Ps ^ 2 * |u x| := by ring
    have m3 : ν⁻¹ * |profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x| * |v x| ≤
        200 * Ps ^ 2 * |v x| := by
      have h1 : ν⁻¹ * |profEvalE ν β x * profF ν β x - profEvalE ν β₀ x * profF ν β₀ x| ≤ 2 * (100 * Ps ^ 2) :=
        mul_le_mul hνinv.2 hEFd (abs_nonneg _) two_pos.le
      calc _ ≤ (2 * (100 * Ps ^ 2)) * |v x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = 200 * Ps ^ 2 * |v x| := by ring
    linarith only [t1, t2, m1, m2, m3]
  have hnU := norm_toLpOU_le_three has0.le (by positivity) (by positivity) hdiffU_mem hm_dUs hm_us hm_vs hptU
  have hnV := norm_toLpOU_le_three has0.le (by positivity) (by positivity) hdiffV_mem hm_dVs hm_us hm_vs hptV
  have hmu_m := (norm_toLpOU_mono ha₀0 ha_le hm_u0).2
  have hmv_m := (norm_toLpOU_mono ha₀0 ha_le hm_v0).2
  have hmdU_m := (norm_toLpOU_mono ha₀0 ha_le hm_dilU0).2
  have hmdV_m := (norm_toLpOU_mono ha₀0 ha_le hm_dilV0).2
  have hdiff_bd : ‖toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) -
      toX2 as (linOpPtU ν β u v) (linOpPtV ν β u v)‖ ≤
      as * (‖R10.toLpOU a₀ (fun x => (dilOp u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (dilOp v x : ℂ))‖) +
      210 * Ps ^ 2 * (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by
    rw [hsub_eq]; unfold toX2; rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : as * ‖R10.toLpOU as (fun x => (dilOp u x : ℂ))‖ ≤
          as * (‖R10.toLpOU a₀ (fun x => (dilOp u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (dilOp v x : ℂ))‖) :=
        mul_le_mul_of_nonneg_left (hmdU_m.trans (le_add_of_nonneg_right (norm_nonneg _))) has0.le
      have h2 : (2 * Ps ^ 2 + 1) * ‖R10.toLpOU as (fun x => (u x : ℂ))‖ ≤
          210 * Ps ^ 2 * ‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ :=
        mul_le_mul (by linarith only [hPs2]) hmu_m (norm_nonneg _) (by positivity)
      have h3 : 100 * Ps ^ 2 * ‖R10.toLpOU as (fun x => (v x : ℂ))‖ ≤
          210 * Ps ^ 2 * ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ :=
        mul_le_mul (by linarith only [hPs2]) hmv_m (norm_nonneg _) (by positivity)
      linarith only [hnU, h1, h2, h3]
    · have h1 : as * ‖R10.toLpOU as (fun x => (dilOp v x : ℂ))‖ ≤
          as * (‖R10.toLpOU a₀ (fun x => (dilOp u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (dilOp v x : ℂ))‖) :=
        mul_le_mul_of_nonneg_left (hmdV_m.trans (le_add_of_nonneg_left (norm_nonneg _))) has0.le
      have h2 : 4 * Ps ^ 2 * ‖R10.toLpOU as (fun x => (u x : ℂ))‖ ≤
          210 * Ps ^ 2 * ‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ :=
        mul_le_mul (by linarith only [hPs2]) hmu_m (norm_nonneg _) (by positivity)
      have h3 : 200 * Ps ^ 2 * ‖R10.toLpOU as (fun x => (v x : ℂ))‖ ≤
          210 * Ps ^ 2 * ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ :=
        mul_le_mul (by linarith only [hPs2]) hmv_m (norm_nonneg _) (by positivity)
      linarith only [hnV, h1, h2, h3]
  -- Bound the central projection sum
  have hU_norm : ‖toX2 as u v‖ ≤
      ‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ := by
    refine (norm_toX2_mono ha₀0 ha_le hm_u0 hm_v0).trans ?_
    unfold toX2; rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hcen_bd : ‖∑ i ∈ centralModes,
      Ss.psi i (toX2 as u v) • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))‖ ≤
      4 * C_cen ^ 2 * as ^ (2 * n_cen + 1) *
        (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ centralModes,
        ‖Ss.psi i (toX2 as u v) • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))‖ ≤
        2 * C_cen ^ 2 * as ^ (2 * n_cen + 1) *
          (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by
      intro i hi
      obtain ⟨hpsi, hphi, heig⟩ := hcen i hi
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Ss.psi i (toX2 as u v)‖ ≤ C_cen * as ^ n_cen *
          (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) :=
        ((Ss.psi i).le_opNorm _).trans (mul_le_mul hpsi hU_norm (norm_nonneg _) (by positivity))
      have h2 : |Ss.eig i + as| * ‖(Ss.phi i : H2Space as)‖ ≤ (2 * as) * (C_cen * as ^ n_cen) :=
        mul_le_mul heig hphi (norm_nonneg _) (by positivity)
      calc ‖Ss.psi i (toX2 as u v)‖ * (|Ss.eig i + as| * ‖(Ss.phi i : H2Space as)‖)
          ≤ (C_cen * as ^ n_cen * (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖)) *
              ((2 * as) * (C_cen * as ^ n_cen)) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * C_cen ^ 2 * (as ^ n_cen * as ^ n_cen * as) *
              (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by ring
        _ = 2 * C_cen ^ 2 * as ^ (2 * n_cen + 1) *
              (‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖) := by
            rw [← pow_add, ← pow_succ, show n_cen + n_cen = 2 * n_cen by omega]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, show centralModes.card = 2 by decide, nsmul_eq_mul]; push_cast; ring_nf; rfl
  linarith only [htri, hdiff_bd, hcen_bd]

/-! ### Section 2: Separated regime (`1 < as - a₀`) for all 3 columns (`Msep = 3`) -/

set_option maxHeartbeats 2800000 in
/-- **Separated regime (`1 < as - a₀`) for all 3 columns** `(F)`, `(frame)`, `(fast r₁)` of
`ct17_transfer_diff` with `Msep = 3`, completely independent of `C : CutsData` and `Htarget`! -/
theorem ct17_transfer_sep_all {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (Nsep : PosPoly) (βsep : ℝ), Φ.β₁ ≤ βsep ∧
      ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), βsep ≤ β₀ → β₀ ≤ β →
        1 < refA ν β - refA ν β₀ →
        let as := refA ν β
        let Ps := refP ν β
        let S₀ := Φ.PF.five β₀ hβ₀
        let Ds := Φ.PF.coupled β hβ
        let Ss := Φ.PF.five β hβ
        let Fs : H2Space as := refColAt ν β as
        let F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
        (∃ hdom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
          ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom⟩‖ +
            ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Nsep.eval as * Ps ^ 3) ∧
        (∀ j ∈ frameModes,
          let phi0 : H2Space as := toX2 as (S₀.phiU j) (S₀.phiV j)
          let kj := S₀.kMode j
          let ρX : H2Space as := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
          ∃ hdom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            ‖(S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom⟩‖ +
              ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
                Nsep.eval as * |S₀.pinCoeff j| * Ps ^ 3) ∧
        (let phif : H2Space as := toX2 as (S₀.phiU .fast) (S₀.phiV .fast)
         let kf := S₀.kMode .fast
         ∃ hdom : phif ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
           ‖(S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom⟩‖ +
             ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
               Nsep.eval as * Ps ^ 3) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨Ω₁, hFastEig⟩ := Φ.isNamed.named.fast
  have hΩ₁ : 0 < Ω₁ := hFastEig.pos
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  have hcL0 : 0 < cL := lt_min (by positivity) one_pos
  have hcL1 : cL ≤ 1 := min_le_right _ _
  have hCΛ : 100 ≤ CΛ := le_max_right _ _
  -- Family facts (all at fixed `H = 0`)
  obtain ⟨_, _, N_fc, _, _, _, hNfc1, _, β_fc, hFc⟩ := FrameCol.frame_core_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) (K := 3000) le_rfl (by norm_num)
  obtain ⟨N_fn, hNfn1, β_fn, hFn⟩ := FrameCol.frame_norms_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) (J := 1) (Mo := 0) (K := 3000)
    le_rfl le_rfl (by norm_num) (by norm_num)
  obtain ⟨Cf_b, hCf_b1, hFb_all⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ
  obtain ⟨K_fb, _, hFb_0⟩ := hFb_all 0 le_rfl
  obtain ⟨Cf_n, hCf_n1, hFn_all⟩ := fastcol_norms_family hcL0 hcL1 hCΛ
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨K_fn, _, hFn_0⟩ := hFn_all 0 2 0 le_rfl le_rfl le_rfl
  let K_f0 : ℝ := max 4000 (max K_fb K_fn)
  obtain ⟨β_fb, hFb⟩ := hFb_0 K_f0 ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨β_fnf, hFnf⟩ := hFn_0 K_f0 ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨CFa, hCFa, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨CD, hCD, β_DFa, hDFa⟩ := DFa_family canonColdFamily
  obtain ⟨CF0, hCF0, β_F0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨C_pin, β_pin, hCpin0, _, hPinAbs⟩ := pin_abs_bound_family Φ.hwPin
  obtain ⟨C_cen, n_cen, hC_cen1, β_cen, hCen⟩ := Exact.central_common Φ.isNamed
  obtain ⟨β_sc, _, hsc⟩ := scale_monotone_and_near
  obtain ⟨β_mem, _, hMemAll⟩ := ct17_memLp_domain_final Φ
  obtain ⟨β_linF, hlinF⟩ := FimiTwo.linOp_refCol
  obtain ⟨β_clF, hclF⟩ := refFa_classical
  obtain ⟨β_clCol, hclCol⟩ := Φ.isNamed.columns_classical
  obtain ⟨β_f0m, hf0m⟩ := Exact.F0_memLp_family hνI
  obtain ⟨_, _, hHC⟩ := highv4_coefficients_family canonColdFamily
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (M := 1) one_pos
  obtain ⟨β_hc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨_, β_scC1, -, _, hJcU, hJcV, _⟩ := scaling_column_C1 hνI
  -- Eigenvalue asymptotics for frame and fast modes
  have hev_f1 : ∀ᶠ β in atTop, Φ.lam .frame1 β / refA ν β ∈ Ioo (9 / 10 : ℝ) 3 := by
    have h1 := Φ.isNamed.named.frame.asymp 1 (by simp)
    have hmem : Ioo (9 / 10 : ℝ) 3 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    exact (h1.eventually hmem).mono fun β h => by
      dsimp only [Modes.frameLam] at h; simp only [↓reduceIte] at h; exact h
  have hev_f2 : ∀ᶠ β in atTop, Φ.lam .frame2 β / refA ν β ∈ Ioo (9 / 10 : ℝ) 3 := by
    have h2 := Φ.isNamed.named.frame.asymp 2 (by simp)
    have hmem : Ioo (9 / 10 : ℝ) 3 ∈ 𝓝 (2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have h21 : ¬ ((2 : ℕ) = 1) := by decide
    exact (h2.eventually hmem).mono fun β h => by
      dsimp only [Modes.frameLam] at h; simp only [h21, ↓reduceIte] at h; exact h
  have hev_fl : ∀ᶠ β in atTop, cL < Φ.lam .fast β / refP ν β ^ 2 :=
    hFastEig.asymp.eventually (Ioi_mem_nhds (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hΩ₁])))
  have hev_fh : ∀ᶠ β in atTop, Φ.lam .fast β / refP ν β ^ 2 < CΛ :=
    hFastEig.asymp.eventually (Iio_mem_nhds (lt_of_lt_of_le (by linarith only [hΩ₁]) (le_max_left _ _)))
  obtain ⟨β_eig, hEig⟩ := eventually_atTop.mp ((hev_f1.and hev_f2).and (hev_fl.and hev_fh))
  -- Single polynomial `Nsep`
  let K_sep : ℝ := 1000 * (CFa + CD + CF0 + N_fn + N_fc + Cf_b + Cf_n + CΛ * Cf_n + 1) *
      (C_cen ^ 2 + C_pin + 1000)
  have hKsep : 0 < K_sep := by dsimp only [K_sep]; positivity
  let deg_sep : ℕ := 2 * n_cen + 14
  let Nsep : PosPoly := (PosPoly.const K_sep hKsep).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow deg_sep)
  let B1 : ℝ := max (max (max β_fc β_fn) (max β_fb β_fnf)) (max (max β_Fa β_DFa) (max β_F0 β_pin))
  let B2 : ℝ := max (max (max β_cen β_sc) (max β_mem β_linF)) (max (max β_clF β_clCol) (max (β_f0m + 1) (max β_hc (max (β_scC1 + 1) β_eig))))
  let βsep : ℝ := max (max B1 B2) Φ.β₁
  refine ⟨Nsep, βsep, le_max_right _ _, fun β₀ β hβ₀ hβ hβ₀_ge hβ0s _ => ?_⟩
  have hB1 : B1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have hB2 : B2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have b_fc : β_fc ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_fn : β_fn ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_fb : β_fb ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have b_fnf : β_fnf ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have b_Fa : β_Fa ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have b_DFa : β_DFa ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have b_F0 : β_F0 ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have b_pin : β_pin ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have b_cen : β_cen ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have b_sc : β_sc ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have b_mem : β_mem ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have b_linF : β_linF ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have b_clF : β_clF ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2
  have b_clCol : β_clCol ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2
  have hB2RR := (le_max_right _ _).trans ((le_max_right _ _).trans hB2)
  have b_f0m : β_f0m < β₀ := by linarith only [(le_max_left _ _).trans hB2RR]
  have b_hc : β_hc ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hB2RR
  have b_scC1 : β_scC1 < β₀ := by
    have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB2RR
    linarith only [this]
  have b_eig : β_eig ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB2RR
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set as := refA ν β
  set Ps := refP ν β
  set μs := refMu ν β
  set D₀ := Φ.PF.coupled β₀ hβ₀
  set S₀ := Φ.PF.five β₀ hβ₀
  set Ds := Φ.PF.coupled β hβ
  set Ss := Φ.PF.five β hβ
  set Fs : H2Space as := refColAt ν β as
  set F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
  have hsc0s := hsc ν hνI β₀ β b_sc hβ0s
  have ha0_le_as : a₀ ≤ as := hsc0s.2.1.2.1
  have hP0_le_Ps : P₀ ≤ Ps := hsc0s.2.1.2.2.1
  have ha₀5 : 50000 ≤ a₀ := hsc0s.1.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hsc0s.1.2.2.2.2.1
  have has1 : 1 ≤ as := by linarith only [has5]
  have has0 : 0 < as := by linarith only [has5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc0s.1.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hsc0s.1.2.2.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hμ₀0 : 0 < μ₀ := hsc0s.1.2.2.1
  have hμ₀1 : μ₀ ≤ 1 := hsc0s.1.2.2.2.1
  have hμs0 : 0 < μs := hsc0s.1.2.2.2.2.2.2.1
  have hμs1 : μs ≤ 1 := hsc0s.1.2.2.2.2.2.2.2.1
  have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
  have hPs_cube : Ps ^ 2 ≤ Ps ^ 3 := by nlinarith only [hPs1, hPs_sq]
  have hNsep_ge : ∀ k : ℕ, k ≤ deg_sep → K_sep * as ^ k ≤ Nsep.eval as := fun k hk => by
    have h1 : as ^ k ≤ (1 + as) ^ deg_sep :=
      (pow_le_pow_right₀ has1 hk).trans (pow_le_pow_left₀ has0.le (by linarith only [has1]) _)
    dsimp only [Nsep]
    rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    exact (mul_le_mul_of_nonneg_left h1 hKsep.le).trans_eq (by ring)
  -- Profile reaction bounds `hE_bd` at `β₀` and `β` from `FrameData`
  obtain ⟨xc0, _, xh0, _, FD0, hFB0_all⟩ := hFc β₀ b_fc ν Φ.hν1 Φ.hν2
  obtain ⟨_, _, _, _, FDs, _⟩ := hFc β (b_fc.trans hβ0s) ν Φ.hν1 Φ.hν2
  have hE_of_FD : ∀ {r xc s' xh Z KZ Cr}, FrameData 0 3000 KZ Cr wPin ν r (refA ν r) (refP ν r)
      (ThermoBlowup.refP canonK canonK' ν r) (refMu ν r) xc s' xh Z →
      ∀ x ≥ (0 : ℝ), 0 ≤ profEvalE ν r x ∧ profEvalE ν r x ≤ 2 * refP ν r ^ 2 ∧
        0 ≤ profEvalE ν r x * profF ν r x ∧ profEvalE ν r x * profF ν r x ≤ 100 * refP ν r ^ 2 := by
    intro r _ _ _ _ _ _ FD x hx
    have h1 := FD.hE x hx; have h2 := FD.hF x hx
    have hE_eq : profEvalE ν r x = profE canonK canonK' r ν (mZero canonK canonK' r ν) x := by
      unfold profEvalE Dyn.profW profE; rw [abs_of_nonneg hx, max_eq_left hx]
    have hF_eq : profF ν r x = asmF canonK canonK' r ν (mZero canonK canonK' r ν) (max x 0) := by
      unfold Dyn.profF; rw [abs_of_nonneg hx, max_eq_left hx]
    rw [hE_eq, hF_eq]; exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hE0_bd := hE_of_FD FD0
  have hEs_bd := hE_of_FD FDs
  -- Central mode bounds at `β`
  obtain ⟨_, _, hcbW, hcbA, _⟩ := hCen β hβ (b_cen.trans hβ0s) (C_cen * as ^ n_cen) rfl
  have hcen_s : ∀ i ∈ centralModes, ‖Ss.psi i‖ ≤ C_cen * as ^ n_cen ∧
      ‖(Ss.phi i : H2Space as)‖ ≤ C_cen * as ^ n_cen ∧ |Ss.eig i + as| ≤ 2 * as := by
    intro i hi
    have hrad : Ss.centralRad = as / 32 := Φ.isNamed.rad_eq β hβ
    have h1 : |Ss.eig i| ≤ as / 32 := (Ss.hcentral_in i hi).le.trans_eq hrad
    have h2 : |Ss.eig i + as| ≤ 2 * as := by
      have ht := abs_add_le (Ss.eig i) as
      rw [abs_of_pos has0] at ht; linarith only [ht, h1, has0]
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨hcbW.psi_le, hcbW.phi_le, h2⟩
    · exact ⟨hcbA.psi_le, hcbA.phi_le, h2⟩
  -- Shared `MemLp`, `ellCLM Fs = 1`, and `F0` / `Fs` norms
  obtain ⟨hm_F0u, hm_F0v, hdom_F0, hMemUnst⟩ := hMemAll β₀ β hβ₀ hβ b_mem
  have hm_F0u0 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) := (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).1
  have hm_F0v0 : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀) := (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.1
  have hm_Fsu : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure as) := (hMemAll β β hβ hβ (b_mem.trans hβ0s)).1
  have hm_Fsv : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure as) := (hMemAll β β hβ hβ (b_mem.trans hβ0s)).2.1
  have hdom_Fs : Fs ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Ss.hFa_dom
  have hdom_Fdiff : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Submodule.sub_mem _ hdom_Fs hdom_F0
  have hden_ne : ∀ r, β_hc ≤ r → R10.pinNormDenom wPin (refP ν r) (profW' ν r) ≠ 0 := fun r hr => by
    have h1 := (hhc r hr ν hνI).2.2.2.2.1
    have e : R10.pinNormDenom wPin (refP ν r) (profW' ν r) =
        R10.pinNormDenom wPin (Pstar (mZero canonK canonK' r ν).2.2.2.1)
          (asmW' canonK canonK' r ν (mZero canonK canonK' r ν)) := by
      unfold R10.pinNormDenom pinRaw; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x := le_of_lt hx
      show wPin (innerC0 + refP ν r * (x - 1)) * (-(x * profW' ν r x) - 2) = _
      unfold profW'; simp only [hx0, ↓reduceIte]; rfl
    rw [e]; unfold R10.pinNormDenom; linarith only [(abs_le.mp h1).1]
  have hrc_Fs : Fs = toX2 as (refFaU ν β) (refFaV ν β) := by
    refine (Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
      (congrArg (R10.toLpOU as) (funext fun x => ?_))).symm
    · unfold refFaU; push_cast; ring
    · unfold refFaV; push_cast; ring
  have hell_Fs : Ss.ellCLM Fs = 1 := by
    rw [hrc_Fs, ellCLM_toX2_eq_pinFnAt Ss hm_Fsv, pinFnAt_refFa_eq_one_of_ne_zero (hden_ne β (b_hc.trans hβ0s)),
      Complex.ofReal_one]
  -- `‖F0‖_{a₀}`, `‖Fs‖_{as}`, `‖D F0‖_{a₀}`, `‖F⁰_s‖_{as}`, `‖F⁰₀‖_{as}`
  have hFa_norm : ∀ r, β_Fa ≤ r →
      MemLp (fun x => (refFaU ν r x : ℂ)) 2 (ouMeasure (refA ν r)) →
      MemLp (fun x => (refFaV ν r x : ℂ)) 2 (ouMeasure (refA ν r)) →
      ‖R10.toLpOU (refA ν r) (fun x => (refFaU ν r x : ℂ))‖ ≤ CFa * refP ν r ∧
      ‖R10.toLpOU (refA ν r) (fun x => (refFaV ν r x : ℂ))‖ ≤ CFa * refP ν r := by
    intro r hr hmu hmv
    have hX := (hFa r hr ν hνI).2.2
    have heq : ∫ x in Ioi (0 : ℝ), (refFaU ν r x ^ 2 + refFaV ν r x ^ 2) * gw (refA ν r) x =
        ∫ x in Ioi (0 : ℝ), ((x * asmF' canonK canonK' r ν (mZero canonK canonK' r ν) x) ^ 2 +
          (x * asmW' canonK canonK' r ν (mZero canonK canonK' r ν) x + 2) ^ 2) * gw (refA ν r) x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt hx
        unfold refFaU refFaV Dyn.profF' Dyn.profW'; simp only [hx0, ↓reduceIte]
        have e : (-(x * asmW' canonK canonK' r ν (mZero canonK canonK' r ν) x) - 2) ^ 2 =
            (x * asmW' canonK canonK' r ν (mZero canonK canonK' r ν) x + 2) ^ 2 := by ring
        rw [neg_sq, e]
    have hsq : √(‖R10.toLpOU (refA ν r) (fun x => (refFaU ν r x : ℂ))‖ ^ 2 +
        ‖R10.toLpOU (refA ν r) (fun x => (refFaV ν r x : ℂ))‖ ^ 2) ≤ CFa * refP ν r := by
      rw [← sqrt_int_sq_add_eq hmu hmv, heq]; exact hX
    exact ⟨(Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hsq,
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hsq⟩
  obtain ⟨hn_F0u, hn_F0v⟩ := hFa_norm β₀ b_Fa hm_F0u0 hm_F0v0
  obtain ⟨hn_Fsu, hn_Fsv⟩ := hFa_norm β (b_Fa.trans hβ0s) hm_Fsu hm_Fsv
  have hn_Fs : ‖Fs‖ ≤ CFa * Ps := by rw [hrc_Fs]; unfold toX2; rw [Prod.norm_def]; exact max_le hn_Fsu hn_Fsv
  have hn_F0s : ‖F0‖ ≤ CFa * Ps := by
    refine (norm_toX2_mono ha₀0 ha0_le_as hm_F0u0 hm_F0v0).trans ?_
    unfold toX2; rw [Prod.norm_def]
    exact max_le (hn_F0u.trans (mul_le_mul_of_nonneg_left hP0_le_Ps hCFa))
      (hn_F0v.trans (mul_le_mul_of_nonneg_left hP0_le_Ps hCFa))
  have hF0_pt_n : ∀ r, β_F0 ≤ r → β_f0m < r → 0 < refA ν r →
      ‖FimiTwo.refF0At ν r (refA ν r)‖ ≤ CF0 * (1 + refA ν r) * refP ν r := by
    intro r hr hrm har0
    have hm := (hf0m r hrm (refA ν r) har0).1
    unfold FimiTwo.refF0At; rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Exact.norm_toLpOU_real hm]
    have hX := (hF0 r hr ν hνI).2.2
    have heq : ∫ x in Ioi (0 : ℝ), Dyn.profF ν r x ^ 2 * gw (refA ν r) x =
        ∫ x in Ioi (0 : ℝ), asmF canonK canonK' r ν (mZero canonK canonK' r ν) x ^ 2 * gw (refA ν r) x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by unfold Dyn.profF; rw [abs_of_pos hx]
    rw [heq]
    have hnn := Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ),
      (r * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) r) ^ 2 * gw (refA ν r) x)
    change √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' r ν (mZero canonK canonK' r ν) x ^ 2 * gw (refA ν r) x) +
      √(∫ x in Ioi (0 : ℝ), (r * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) r) ^ 2 * gw (refA ν r) x) ≤
      CF0 * (1 + refA ν r) * refP ν r at hX
    linarith only [hX, hnn]
  -- (1) Column `(F)` separated bound (with room `K_sep / 4` so `(frame)` can reuse it cleanly!)
  have hsep_F_quarter : ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩‖ +
      ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ (K_sep / 4) * as ^ deg_sep * Ps ^ 3 := by
    obtain ⟨⟨u₁, u₂, hcnU⟩, ⟨v₁, v₂, hcnV⟩⟩ := hclF β₀ b_clF ν hνI
    obtain ⟨hdom_F0_0, hlin_F0_0⟩ := hlinF β₀ b_linF ν hνI D₀
    obtain ⟨_, hlin_Fs_s⟩ := hlinF β (b_linF.trans hβ0s) ν hνI Ds
    have hm_dilU0 : MemLp (fun x => (dilOp (refFaU ν β₀) x : ℂ)) 2 (ouMeasure a₀) :=
      dilOp_memLp_of_classical ha₀0 hcnU
    have hm_dilV0 : MemLp (fun x => (dilOp (refFaV ν β₀) x : ℂ)) 2 (ouMeasure a₀) :=
      dilOp_memLp_of_classical ha₀0 hcnV
    have hDF_norm : ‖R10.toLpOU a₀ (fun x => (dilOp (refFaU ν β₀) x : ℂ))‖ +
        ‖R10.toLpOU a₀ (fun x => (dilOp (refFaV ν β₀) x : ℂ))‖ ≤ 2 * CD * as ^ 7 * Ps := by
      have hdilU : ∀ x > (0 : ℝ), dilOp (refFaU ν β₀) x =
          x * deriv (fun t => t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) x := fun x hx => by
        unfold dilOp
        have hev : refFaU ν β₀ =ᶠ[𝓝 x] fun t => -(t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) :=
          (eventually_gt_nhds hx).mono fun t ht => by unfold refFaU Dyn.profF'; simp [ht.le]
        rw [hev.deriv_eq, deriv.fun_neg]; ring
      have hdilV : ∀ x > (0 : ℝ), dilOp (refFaV ν β₀) x =
          x * deriv (fun t => t * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t + 2) x := fun x hx => by
        unfold dilOp
        have hev : refFaV ν β₀ =ᶠ[𝓝 x] fun t => -(t * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t + 2) :=
          (eventually_gt_nhds hx).mono fun t ht => by unfold refFaV Dyn.profW'; simp [ht.le]; ring
        rw [hev.deriv_eq, deriv.fun_neg]; ring
      have hX := (hDFa β₀ b_DFa ν hνI).2
      have hsq : √(‖R10.toLpOU a₀ (fun x => (dilOp (refFaU ν β₀) x : ℂ))‖ ^ 2 +
          ‖R10.toLpOU a₀ (fun x => (dilOp (refFaV ν β₀) x : ℂ))‖ ^ 2) ≤ CD * a₀ ^ 7 * P₀ := by
        rw [← sqrt_int_sq_add_eq hm_dilU0 hm_dilV0]
        rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hdilU x hx, hdilV x hx]]
        exact hX
      have h1 := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hsq
      have h2 := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hsq
      have ha7 : a₀ ^ 7 ≤ as ^ 7 := pow_le_pow_left₀ ha₀0.le ha0_le_as 7
      have hle : CD * a₀ ^ 7 * P₀ ≤ CD * as ^ 7 * Ps :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha7 hCD) hP0_le_Ps hP₀0.le (by positivity)
      linarith only [h1, h2, hle]
    -- `linOpPt` for `F0` transferred to `as`
    have hm_f0_0 : MemLp (fun x => (Dyn.profF ν β₀ x : ℂ)) 2 (ouMeasure a₀) := (hf0m β₀ b_f0m a₀ ha₀0).1
    have hm_f0_s : MemLp (fun x => (Dyn.profF ν β₀ x : ℂ)) 2 (ouMeasure as) := (hf0m β₀ b_f0m as has0).1
    have hzero0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀))
    have hzeros : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    have hm_wu0 : MemLp (fun x => ((2 * a₀ * refFaU ν β₀ x + 2 * μ₀ * Dyn.profF ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert (hm_F0u0.const_smul ((2 * a₀ : ℝ) : ℂ)).add (hm_f0_0.const_smul ((2 * μ₀ : ℝ) : ℂ)) using 1; ext x; simp
    have hm_wv0 : MemLp (fun x => ((2 * a₀ * refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_F0v0.const_smul ((2 * a₀ : ℝ) : ℂ) using 1; ext x; simp
    have hrc_F0 : refColAt ν β₀ a₀ = toX2 a₀ (refFaU ν β₀) (refFaV ν β₀) := by
      refine (Prod.ext (congrArg (R10.toLpOU a₀) (funext fun x => ?_))
        (congrArg (R10.toLpOU a₀) (funext fun x => ?_))).symm
      · unfold refFaU; push_cast; ring
      · unfold refFaV; push_cast; ring
    have hdom_F0_0' : toX2 a₀ (refFaU ν β₀) (refFaV ν β₀) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) :=
      hrc_F0 ▸ hdom_F0_0
    have heq0 : D₀.linOp ⟨toX2 a₀ (refFaU ν β₀) (refFaV ν β₀), hdom_F0_0'⟩ =
        toX2 a₀ (fun x => 2 * a₀ * refFaU ν β₀ x + 2 * μ₀ * Dyn.profF ν β₀ x)
          (fun x => 2 * a₀ * refFaV ν β₀ x) := by
      have hsub : (⟨toX2 a₀ (refFaU ν β₀) (refFaV ν β₀), hdom_F0_0'⟩ :
          (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = ⟨refColAt ν β₀ a₀, hdom_F0_0⟩ :=
        Subtype.ext hrc_F0.symm
      rw [hsub, hlin_F0_0, hrc_F0]
      have h1 := toX2_add_smul (a := a₀) (2 * a₀) (2 * μ₀) hm_F0u0 hm_F0v0 hm_f0_0 hzero0
      have hz : toX2 a₀ (Dyn.profF ν β₀) (fun _ => 0) = FimiTwo.refF0At ν β₀ a₀ :=
        Prod.ext rfl (Lp.ext (by dsimp only [toX2, FimiTwo.refF0At]; filter_upwards [R10.toLpOU_coeFn_of_memLp hzero0, Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x q1 q2; rw [q1, q2]; rfl))
      rw [hz] at h1
      have ev : (fun x => 2 * a₀ * refFaV ν β₀ x + 2 * μ₀ * (0 : ℝ)) = fun x => 2 * a₀ * refFaV ν β₀ x := funext fun _ => by ring
      rw [ev] at h1; exact h1.symm
    obtain ⟨m1, m2, htrF0⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom_F0_0' heq0
    have htrF0_eq : toX2 as (linOpPtU ν β₀ (refFaU ν β₀) (refFaV ν β₀)) (linOpPtV ν β₀ (refFaU ν β₀) (refFaV ν β₀)) =
        ((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as := by
      refine htrF0.trans ?_
      have h2 := toX2_add_smul (a := as) (2 * a₀) (2 * μ₀) hm_F0u hm_F0v hm_f0_s hzeros
      have hz : toX2 as (Dyn.profF ν β₀) (fun _ => 0) = FimiTwo.refF0At ν β₀ as :=
        Prod.ext rfl (Lp.ext (by dsimp only [toX2, FimiTwo.refF0At]; filter_upwards [R10.toLpOU_coeFn_of_memLp hzeros, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x q1 q2; rw [q1, q2]; rfl))
      rw [hz] at h2
      have ev : (fun x => 2 * a₀ * refFaV ν β₀ x + 2 * μ₀ * (0 : ℝ)) = fun x => 2 * a₀ * refFaV ν β₀ x := funext fun _ => by ring
      rw [ev] at h2; exact h2
    obtain ⟨hdom_F0', hdiff_F0⟩ := artOp_diff_norm_le_of_classical Ss Φ.hν1 ha₀0 ha0_le_as hP₀0 hP0_le_Ps hPs1
      hμ₀0 hμ₀1 hμs0 hμs1 hE0_bd hEs_bd (by linarith only [hC_cen1]) hcen_s hcnU hcnV
      hm_F0u0 hm_F0v0 hm_dilU0 hm_dilV0 m1 m2
    rw [htrF0_eq] at hdiff_F0
    -- Bound `‖as • (Fs - F0) - Ss.artOp (Fs - F0)‖`
    have hFs_art : ‖Ss.artOp ⟨Fs, hdom_Fs⟩‖ ≤
        (2 * as * CFa + 4 * CF0 * as + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1) * CFa) * Ps := by
      rw [artOp_eq_linOp_sub_central Ss ⟨Fs, hdom_Fs⟩]
      have hlin_Fs : Ds.linOp ⟨Fs, hdom_Fs⟩ =
          ((2 * as : ℝ) : ℂ) • Fs + ((2 * μs : ℝ) : ℂ) • FimiTwo.refF0At ν β as := by
        convert hlin_Fs_s using 1
      rw [hlin_Fs]
      have htri := norm_sub_le (((2 * as : ℝ) : ℂ) • Fs + ((2 * μs : ℝ) : ℂ) • FimiTwo.refF0At ν β as)
        (∑ i ∈ centralModes, Ss.psi i Fs • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)))
      have htri1 := norm_add_le (((2 * as : ℝ) : ℂ) • Fs) (((2 * μs : ℝ) : ℂ) • FimiTwo.refF0At ν β as)
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * as), abs_of_pos (by positivity : 0 < 2 * μs)] at htri1
      have h1 : 2 * as * ‖Fs‖ ≤ 2 * as * CFa * Ps := by
        calc 2 * as * ‖Fs‖ ≤ 2 * as * (CFa * Ps) := mul_le_mul_of_nonneg_left hn_Fs (by positivity)
          _ = 2 * as * CFa * Ps := by ring
      have h2 : 2 * μs * ‖FimiTwo.refF0At ν β as‖ ≤ 4 * CF0 * as * Ps := by
        have hF0s := hF0_pt_n β (b_F0.trans hβ0s) (lt_of_lt_of_le b_f0m hβ0s) has0
        have h1a : 1 + as ≤ 2 * as := by linarith only [has1]
        calc 2 * μs * ‖FimiTwo.refF0At ν β as‖ ≤ 2 * (CF0 * (2 * as) * Ps) :=
              mul_le_mul (by linarith only [hμs1])
                (hF0s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a hCF0) hPs0.le))
                (norm_nonneg _) two_pos.le
          _ = 4 * CF0 * as * Ps := by ring
      have hcen_Fs : ‖∑ i ∈ centralModes, Ss.psi i Fs • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))‖ ≤
          4 * C_cen ^ 2 * as ^ (2 * n_cen + 1) * CFa * Ps := by
        refine (norm_sum_le _ _).trans ?_
        have ht : ∀ i ∈ centralModes,
            ‖Ss.psi i Fs • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))‖ ≤
            2 * C_cen ^ 2 * as ^ (2 * n_cen + 1) * CFa * Ps := fun i hi => by
          obtain ⟨hpsi, hphi, heig⟩ := hcen_s i hi
          rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have a1 : ‖Ss.psi i Fs‖ ≤ C_cen * as ^ n_cen * (CFa * Ps) :=
            ((Ss.psi i).le_opNorm _).trans (mul_le_mul hpsi hn_Fs (norm_nonneg _) (by positivity))
          have a2 : |Ss.eig i + as| * ‖(Ss.phi i : H2Space as)‖ ≤ (2 * as) * (C_cen * as ^ n_cen) :=
            mul_le_mul heig hphi (norm_nonneg _) (by positivity)
          calc _ ≤ (C_cen * as ^ n_cen * (CFa * Ps)) * ((2 * as) * (C_cen * as ^ n_cen)) :=
                mul_le_mul a1 a2 (by positivity) (by positivity)
            _ = 2 * C_cen ^ 2 * (as ^ n_cen * as ^ n_cen * as) * CFa * Ps := by ring
            _ = 2 * C_cen ^ 2 * as ^ (2 * n_cen + 1) * CFa * Ps := by
                rw [← pow_add, ← pow_succ, show n_cen + n_cen = 2 * n_cen by omega]
        refine (Finset.sum_le_sum ht).trans ?_
        rw [Finset.sum_const, show centralModes.card = 2 by decide, nsmul_eq_mul]; push_cast; ring_nf; rfl
      linarith only [htri, htri1, h1, h2, hcen_Fs]
    have hF0_op_bd : ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩‖ ≤
        (as * (6 * CFa + 4 * CF0 + 2 * CD * as ^ 7) +
          (420 * Ps ^ 2 + 12 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa +
          4 * CF0 * as) * Ps := by
      have hsub : Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩ = Ss.artOp ⟨Fs, hdom_Fs⟩ - Ss.artOp ⟨F0, hdom_F0'⟩ := by
        have e : (⟨Fs - F0, hdom_Fdiff⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
            ⟨Fs, hdom_Fs⟩ - ⟨F0, hdom_F0'⟩ := rfl
        rw [e, map_sub]
      rw [hsub]
      have hrew : (as : ℂ) • (Fs - F0) - (Ss.artOp ⟨Fs, hdom_Fs⟩ - Ss.artOp ⟨F0, hdom_F0'⟩) =
          (as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs, hdom_Fs⟩ +
            (((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as) -
            ((((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as) - Ss.artOp ⟨F0, hdom_F0'⟩) := by
        abel
      rw [hrew]
      have t1 := norm_sub_le ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs, hdom_Fs⟩ +
        (((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as))
        ((((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as) - Ss.artOp ⟨F0, hdom_F0'⟩)
      have t2 := norm_add_le ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs, hdom_Fs⟩)
        (((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as)
      have t3 := norm_sub_le ((as : ℂ) • (Fs - F0)) (Ss.artOp ⟨Fs, hdom_Fs⟩)
      have t4 := norm_add_le (((2 * a₀ : ℝ) : ℂ) • F0) (((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as)
      have h_aFs0 : ‖(as : ℂ) • (Fs - F0)‖ ≤ 2 * as * CFa * Ps := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos has0]
        have hsubn := norm_sub_le Fs F0
        calc as * ‖Fs - F0‖ ≤ as * (2 * CFa * Ps) := mul_le_mul_of_nonneg_left (by linarith only [hsubn, hn_Fs, hn_F0s]) has0.le
          _ = 2 * as * CFa * Ps := by ring
      have h_2a0F0 : ‖((2 * a₀ : ℝ) : ℂ) • F0‖ ≤ 2 * as * CFa * Ps := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * a₀)]
        calc 2 * a₀ * ‖F0‖ ≤ (2 * as) * (CFa * Ps) := mul_le_mul (by linarith only [ha0_le_as]) hn_F0s (norm_nonneg _) (by positivity)
          _ = 2 * as * CFa * Ps := by ring
      have h_2μ0 : ‖((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as‖ ≤ 4 * CF0 * as * Ps := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * μ₀)]
        have hmono : ‖FimiTwo.refF0At ν β₀ as‖ ≤ ‖FimiTwo.refF0At ν β₀ a₀‖ := by
          unfold FimiTwo.refF0At; simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          exact (norm_toLpOU_mono ha₀0 ha0_le_as hm_f0_0).2
        have h0 := hF0_pt_n β₀ b_F0 b_f0m ha₀0
        have h1a : 1 + a₀ ≤ 2 * as := by linarith only [ha₀1, ha0_le_as]
        calc 2 * μ₀ * ‖FimiTwo.refF0At ν β₀ as‖ ≤ 2 * (CF0 * (2 * as) * Ps) :=
              mul_le_mul (by linarith only [hμ₀1])
                ((hmono.trans h0).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1a hCF0) hP0_le_Ps hP₀0.le (by positivity)))
                (norm_nonneg _) two_pos.le
          _ = 4 * CF0 * as * Ps := by ring
      have hdiff_F0' : ‖(((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as) -
            Ss.artOp ⟨F0, hdom_F0'⟩‖ ≤
          2 * CD * as ^ 8 * Ps + (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa * Ps := by
        refine hdiff_F0.trans ?_
        have h1 : as * (‖R10.toLpOU a₀ (fun x => (dilOp (refFaU ν β₀) x : ℂ))‖ +
            ‖R10.toLpOU a₀ (fun x => (dilOp (refFaV ν β₀) x : ℂ))‖) ≤ 2 * CD * as ^ 8 * Ps := by
          calc _ ≤ as * (2 * CD * as ^ 7 * Ps) := mul_le_mul_of_nonneg_left hDF_norm has0.le
            _ = 2 * CD * as ^ 8 * Ps := by ring
        have h2 : ‖R10.toLpOU a₀ (fun x => (refFaU ν β₀ x : ℂ))‖ +
            ‖R10.toLpOU a₀ (fun x => (refFaV ν β₀ x : ℂ))‖ ≤ 2 * CFa * Ps := by
          have : CFa * P₀ ≤ CFa * Ps := mul_le_mul_of_nonneg_left hP0_le_Ps hCFa
          linarith only [hn_F0u, hn_F0v, this]
        have h3 : (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) *
            (‖R10.toLpOU a₀ (fun x => (refFaU ν β₀ x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (refFaV ν β₀ x : ℂ))‖) ≤
            (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa * Ps := by
          calc _ ≤ (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * (2 * CFa * Ps) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa * Ps := by ring
        linarith only [h1, h3]
      linarith only [t1, t2, t3, t4, h_aFs0, hFs_art, h_2a0F0, h_2μ0, hdiff_F0']
    -- Pin bound `‖-(Ps * Ss.ellCLM (Fs - F0))‖ ≤ (1 + 120 * C_pin) * Ps`
    have hpin_F : ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ (1 + 120 * C_pin) * Ps := by
      rw [map_sub, hell_Fs, ellCLM_toX2_eq_pinFnAt Ss hm_F0v, norm_neg,
        show (Ps : ℂ) * (1 - (pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) : ℂ)) =
          ((Ps - Ps * pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      have hS_F0 : ∀ x, |innerC0 + Ps * (x - 1)| ≤ 1 → |refFaV ν β₀ x| ≤ 120 * Ps := fun x hx => by
        have hpt := (pin_point_near_bounds hPs8 le_rfl hx).1
        have h1 := ((hFa β₀ b_Fa ν hνI).1 x hpt.1).2
        have e : |refFaV ν β₀ x| = |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| := by
          unfold refFaV Dyn.profW'; simp only [hpt.1, ↓reduceIte]
          rw [show -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 =
            -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) by ring, abs_neg]
        rw [e]
        have h4 : 1 + x ≤ 4 := by linarith only [hpt.2]
        change |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| ≤ 30 * P₀ * (1 + x) at h1
        have hP : 30 * P₀ * (1 + x) ≤ 120 * Ps := by
          calc 30 * P₀ * (1 + x) ≤ 30 * Ps * 4 := mul_le_mul (by linarith only [hP0_le_Ps]) h4 (by linarith only [hpt.1]) (by positivity)
            _ = 120 * Ps := by ring
        exact h1.trans hP
      have habs := hPinAbs ν hνI β (b_pin.trans hβ0s) (refFaU ν β₀) (refFaV ν β₀) (120 * Ps) (by positivity) hS_F0
      have htri := abs_sub Ps (Ps * pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀))
      rw [abs_of_pos hPs0] at htri
      linarith only [htri, habs]
    -- Combine into `Nsep.eval as * Ps ^ 3`
    have ha1_d : as ≤ as ^ deg_sep := le_self_pow₀ has1 (by dsimp only [deg_sep]; omega)
    have ha8_d : as ^ 8 ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have ha2n_d : as ^ (2 * n_cen + 1) ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have ha0_d : 1 ≤ as ^ deg_sep := one_le_pow₀ has1
    have hPs_le3 : Ps ≤ Ps ^ 3 := hPs_sq.trans hPs_cube
    have htot : (as * (6 * CFa + 4 * CF0 + 2 * CD * as ^ 7) +
          (420 * Ps ^ 2 + 12 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa + 4 * CF0 * as) * Ps +
          (1 + 120 * C_pin) * Ps ≤ (K_sep / 4) * as ^ deg_sep * Ps ^ 3 := by
      have hcoef : (6 * CFa + 8 * CF0 + 2 * CD + 420 * CFa + 12 * C_cen ^ 2 * CFa + 1 + 120 * C_pin) ≤ K_sep / 4 := by
        dsimp only [K_sep]
        have hA : 1 ≤ CFa + CD + CF0 + N_fn + N_fc + Cf_b + Cf_n + CΛ * Cf_n + 1 := by
          have hCC : 0 ≤ CΛ * Cf_n := by positivity
          linarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC]
        have hB : 1000 ≤ C_cen ^ 2 + C_pin + 1000 := by nlinarith only [hC_cen1, hCpin0]
        have hCC : 0 ≤ CΛ * Cf_n := by positivity
        nlinarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC, hC_cen1, hCpin0, hA, hB]
      have h1 : (as * (6 * CFa + 4 * CF0 + 2 * CD * as ^ 7) +
            (420 * Ps ^ 2 + 12 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * CFa + 4 * CF0 * as) * Ps +
            (1 + 120 * C_pin) * Ps ≤
            (6 * CFa + 8 * CF0 + 2 * CD + 420 * CFa + 12 * C_cen ^ 2 * CFa + 1 + 120 * C_pin) * as ^ deg_sep * Ps ^ 3 := by
        have p1 : (6 * CFa + 8 * CF0) * as * Ps ≤ (6 * CFa + 8 * CF0) * as ^ deg_sep * Ps ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha1_d (by positivity)) hPs_le3 hPs0.le (by positivity)
        have p2 : 2 * CD * as ^ 8 * Ps ≤ 2 * CD * as ^ deg_sep * Ps ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha8_d (by positivity)) hPs_le3 hPs0.le (by positivity)
        have p3 : 420 * CFa * Ps ^ 3 ≤ 420 * CFa * as ^ deg_sep * Ps ^ 3 := by
          have : 420 * CFa * 1 ≤ 420 * CFa * as ^ deg_sep := mul_le_mul_of_nonneg_left ha0_d (by positivity)
          nlinarith only [this, pow_nonneg hPs0.le 3]
        have p4 : 12 * C_cen ^ 2 * CFa * as ^ (2 * n_cen + 1) * Ps ≤
            12 * C_cen ^ 2 * CFa * as ^ deg_sep * Ps ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha2n_d (by positivity)) hPs_le3 hPs0.le (by positivity)
        have p5 : (1 + 120 * C_pin) * Ps ≤ (1 + 120 * C_pin) * as ^ deg_sep * Ps ^ 3 := by
          have : (1 + 120 * C_pin) * 1 ≤ (1 + 120 * C_pin) * as ^ deg_sep := mul_le_mul_of_nonneg_left ha0_d (by positivity)
          have hm := mul_le_mul this hPs_le3 hPs0.le (by positivity)
          linarith only [hm]
        linarith only [p1, p2, p3, p4, p5]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (pow_nonneg has0.le _)) (pow_nonneg hPs0.le 3))
    exact (add_le_add hF0_op_bd hpin_F).trans htot
  have hsep_F : ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩‖ +
      ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Nsep.eval as * Ps ^ 3 := by
    have hN := hNsep_ge deg_sep le_rfl
    have h1 : (K_sep / 4) * as ^ deg_sep ≤ Nsep.eval as :=
      (mul_le_mul_of_nonneg_right (by linarith only [hKsep]) (pow_nonneg has0.le _)).trans hN
    exact hsep_F_quarter.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hPs0.le 3))
  -- (2) Column `(frame)` separated bound
  have hsep_frame : ∀ j ∈ frameModes,
      let phi0 : H2Space as := toX2 as (S₀.phiU j) (S₀.phiV j)
      let kj := S₀.kMode j
      let ρX : H2Space as := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
      ∃ hdom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
        ‖(S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom⟩‖ +
          ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
            Nsep.eval as * |S₀.pinCoeff j| * Ps ^ 3 := by
    intro j hj
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    set phi0 : H2Space as := toX2 as (S₀.phiU j) (S₀.phiV j)
    set kj := S₀.kMode j
    set cj := S₀.pinCoeff j
    set ρX : H2Space as := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
    obtain ⟨hm_ju, hm_jv, hdom_j⟩ := hMemUnst j hj_unst
    have hm_ju0 : MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure a₀) := (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 j hj_unst |>.1
    have hm_jv0 : MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure a₀) := (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 j hj_unst |>.2.1
    have hdom_ρX : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
      Submodule.add_mem _ (Submodule.sub_mem _ hdom_j (Submodule.smul_mem _ _ hdom_F0)) (Submodule.smul_mem _ _ hdom_Fs)
    refine ⟨hdom_ρX, ?_⟩
    have hlam_lo : 9 / 10 * a₀ ≤ S₀.eig j := by
      have h1 := (hEig β₀ b_eig).1; have heq := Φ.isNamed.eig_eq β₀ hβ₀ j
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [heq]; exact ((lt_div_iff₀ ha₀0).mp h1.1.1).le
      · rw [heq]; exact ((lt_div_iff₀ ha₀0).mp h1.2.1).le
    have hlam_hi : S₀.eig j ≤ 3 * a₀ := by
      have h1 := (hEig β₀ b_eig).1; have heq := Φ.isNamed.eig_eq β₀ hβ₀ j
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [heq]; exact ((div_lt_iff₀ ha₀0).mp h1.1.2).le
      · rw [heq]; exact ((div_lt_iff₀ ha₀0).mp h1.2.2).le
    have hlam_pos : 0 < S₀.eig j := by linarith only [hlam_lo, ha₀0]
    have hphi_ne : (S₀.phi j : H2Space a₀) ≠ 0 := by
      intro h0; have h1 := S₀.hbiorth j j; simp only [↓reduceIte, h0, map_zero] at h1; exact zero_ne_one h1
    have hkj_le : |kj| ≤ |cj| := by
      have hden : 0 < S₀.eig j + P₀ := add_pos hlam_pos hP₀0
      have heq : kj = P₀ / (S₀.eig j + P₀) * cj := by dsimp only [kj, cj, P₀]; unfold FiveModeData.kMode; ring
      rw [heq, abs_mul, abs_of_pos (div_pos hP₀0 hden)]
      exact mul_le_of_le_one_left (abs_nonneg cj) ((div_le_one hden).mpr (by linarith only [hlam_pos]))
    have hFB := hFB0_all D₀ (S₀.phi j) (S₀.eig j) (S₀.hphi_eig j) hphi_ne hlam_lo hlam_hi
    have hpx_eq : R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀) = (cj : ℂ) :=
      (pinX_and_ellCLM_phi_eq S₀ j).1
    rw [hpx_eq] at hFB
    let Du : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi j : H2Space a₀).1 x)
    let Dv : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi j : H2Space a₀).2 x)
    obtain ⟨_, ⟨hphi1_n, hphi2_n⟩, _, ⟨hm_Du, hm_Dv⟩, ⟨hDu_n, hDv_n⟩, _, _, _⟩ :=
      (hFn β₀ b_fn ν Φ.hν1 Φ.hν2 D₀).2 (S₀.phi j) (S₀.eig j) (S₀.hphi_eig j) hphi_ne hlam_lo hlam_hi
        P₀ |cj| (cj : ℂ) Du Dv rfl hpx_eq.symm (by rw [Complex.norm_real, Real.norm_eq_abs]) rfl rfl
    obtain ⟨hcnU, hcnV⟩ := hclCol β₀ hβ₀ b_clCol j
    obtain ⟨hdil_eq, _, _⟩ := dilOp_phi_eq_ouRepD S₀ j
    have hm_dilU0 : MemLp (fun x => (dilOp (S₀.phiU j) x : ℂ)) 2 (ouMeasure a₀) :=
      (memLp_congr_ae (by filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).1)).mpr hm_Du
    have hm_dilV0 : MemLp (fun x => (dilOp (S₀.phiV j) x : ℂ)) 2 (ouMeasure a₀) :=
      (memLp_congr_ae (by filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).2)).mpr hm_Dv
    have hdilU_n : ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU j) x : ℂ))‖ ≤ N_fn * a₀ ^ 10 * P₀ * |cj| := by
      have heq : R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU j) x : ℂ)) = R10.toLpOU a₀ Du :=
        Lp.ext (by filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilU0, R10.toLpOU_coeFn_of_memLp hm_Du,
          CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx; rw [q1, q2, (hdil_eq x hx.le).1])
      rw [heq]; exact hDu_n
    have hdilV_n : ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV j) x : ℂ))‖ ≤ N_fn * a₀ ^ 10 * P₀ * |cj| := by
      have heq : R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV j) x : ℂ)) = R10.toLpOU a₀ Dv :=
        Lp.ext (by filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilV0, R10.toLpOU_coeFn_of_memLp hm_Dv,
          CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx; rw [q1, q2, (hdil_eq x hx.le).2])
      rw [heq]; exact hDv_n
    -- Transfer `D₀.linOp (S₀.phi j) = λ_j • S₀.phi j` to `as`
    have hdom0 : toX2 a₀ (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [← phi_eq_toX2 S₀ j]; exact (S₀.phi j).2
    have hm_wu0 : MemLp (fun x => ((S₀.eig j * S₀.phiU j x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_ju0.const_smul (S₀.eig j : ℂ) using 1
      ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have hm_wv0 : MemLp (fun x => ((S₀.eig j * S₀.phiV j x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_jv0.const_smul (S₀.eig j : ℂ) using 1
      ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have hzero0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀))
    have hzeros : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    have heq0 : D₀.linOp ⟨toX2 a₀ (S₀.phiU j) (S₀.phiV j), hdom0⟩ =
        toX2 a₀ (fun x => S₀.eig j * S₀.phiU j x) (fun x => S₀.eig j * S₀.phiV j x) := by
      have hsub : (⟨toX2 a₀ (S₀.phiU j) (S₀.phiV j), hdom0⟩ : (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = S₀.phi j :=
        Subtype.ext (phi_eq_toX2 S₀ j).symm
      rw [hsub, S₀.hphi_eig j, phi_eq_toX2 S₀ j]
      have h1 := toX2_add_smul (a := a₀) (S₀.eig j) 0 hm_ju0 hm_jv0 hzero0 hzero0
      have e1 : (fun x => S₀.eig j * S₀.phiU j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiU j x := funext fun _ => by ring
      have e2 : (fun x => S₀.eig j * S₀.phiV j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiV j x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h1; exact h1.symm
    obtain ⟨m1, m2, htrj⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom0 heq0
    have htrj_eq : toX2 as (linOpPtU ν β₀ (S₀.phiU j) (S₀.phiV j)) (linOpPtV ν β₀ (S₀.phiU j) (S₀.phiV j)) =
        (S₀.eig j : ℂ) • phi0 := by
      refine htrj.trans ?_
      have h2 := toX2_add_smul (a := as) (S₀.eig j) 0 hm_ju hm_jv hzeros hzeros
      have e1 : (fun x => S₀.eig j * S₀.phiU j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiU j x := funext fun _ => by ring
      have e2 : (fun x => S₀.eig j * S₀.phiV j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiV j x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h2; exact h2
    obtain ⟨hdom_j', hdiff_j⟩ := artOp_diff_norm_le_of_classical Ss Φ.hν1 ha₀0 ha0_le_as hP₀0 hP0_le_Ps hPs1
      hμ₀0 hμ₀1 hμs0 hμs1 hE0_bd hEs_bd (by linarith only [hC_cen1]) hcen_s hcnU hcnV
      hm_ju0 hm_jv0 hm_dilU0 hm_dilV0 m1 m2
    rw [htrj_eq] at hdiff_j
    -- Rewrite `λ_j • ρX - Ss.artOp ρX = (λ_j • phi0 - Ss.artOp phi0) + kj • (as • (Fs - F0) - Ss.artOp (Fs - F0)) + kj (λ_j - as) • (Fs - F0)`
    have hρ_split : ρX = phi0 + (kj : ℂ) • (Fs - F0) := by dsimp only [ρX]; rw [smul_sub]; abel
    have hsub_eq : (⟨ρX, hdom_ρX⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
        ⟨phi0, hdom_j'⟩ + (kj : ℂ) • ⟨Fs - F0, hdom_Fdiff⟩ := Subtype.ext hρ_split
    have hrew : (S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom_ρX⟩ =
        ((S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩) +
        (kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩) +
        ((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0) := by
      rw [hsub_eq, map_add, map_smul, hρ_split, smul_add]
      have h1 : (S₀.eig j : ℂ) • ((kj : ℂ) • (Fs - F0)) =
          (kj : ℂ) • ((as : ℂ) • (Fs - F0)) + ((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0) := by
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      rw [h1, smul_sub (kj : ℂ) ((as : ℂ) • (Fs - F0))]; abel
    have hphi_norm0 : ‖R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ))‖ +
        ‖R10.toLpOU a₀ (fun x => (S₀.phiV j x : ℂ))‖ ≤ 2 * N_fn * as ^ 10 * Ps * |cj| := by
      have he1 : R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ)) = (S₀.phi j : H2Space a₀).1 :=
        (congrArg Prod.fst (phi_eq_toX2 S₀ j)).symm
      have he2 : R10.toLpOU a₀ (fun x => (S₀.phiV j x : ℂ)) = (S₀.phi j : H2Space a₀).2 :=
        (congrArg Prod.snd (phi_eq_toX2 S₀ j)).symm
      rw [he1, he2]
      have ha10 : a₀ ^ 10 ≤ as ^ 10 := pow_le_pow_left₀ ha₀0.le ha0_le_as 10
      have hsqP : √P₀ ≤ Ps := (by rw [Real.sqrt_le_left hP₀0.le]; nlinarith only [hP₀1] : √P₀ ≤ P₀).trans hP0_le_Ps
      have h1 : N_fn * a₀ ^ 10 * √P₀ * |cj| ≤ N_fn * as ^ 10 * Ps * |cj| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha10 (by linarith only [hNfn1]))
          hsqP (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg cj)
      linarith only [hphi1_n, hphi2_n, h1]
    have hdiff_j' : ‖(S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩‖ ≤
        (2 * N_fn * as ^ 11 + (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * N_fn * as ^ 10) *
          |cj| * Ps := by
      refine hdiff_j.trans ?_
      have ha10 : a₀ ^ 10 ≤ as ^ 10 := pow_le_pow_left₀ ha₀0.le ha0_le_as 10
      have hd1 : as * (‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU j) x : ℂ))‖ +
          ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV j) x : ℂ))‖) ≤ 2 * N_fn * as ^ 11 * |cj| * Ps := by
        have h1 : N_fn * a₀ ^ 10 * P₀ * |cj| ≤ N_fn * as ^ 10 * Ps * |cj| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha10 (by linarith only [hNfn1]))
            hP0_le_Ps hP₀0.le (by positivity)) (abs_nonneg cj)
        calc _ ≤ as * (2 * (N_fn * as ^ 10 * Ps * |cj|)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hdilU_n, hdilV_n, h1]) has0.le
          _ = 2 * N_fn * as ^ 11 * |cj| * Ps := by ring
      have hd2 : (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) *
          (‖R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (S₀.phiV j x : ℂ))‖) ≤
          (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * N_fn * as ^ 10 * |cj| * Ps := by
        calc _ ≤ (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * (2 * N_fn * as ^ 10 * Ps * |cj|) :=
              mul_le_mul_of_nonneg_left hphi_norm0 (by positivity)
          _ = (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * N_fn * as ^ 10 * |cj| * Ps := by ring
      linarith only [hd1, hd2]
    -- Pin bound for `(frame)`
    have hpin_j : ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
        (3 * as + 4 * C_pin * (11 + N_fc + 30) * as ^ 9 * Ps) * |cj| := by
      have htri := norm_sub_le ((S₀.eig j : ℂ) * (kj : ℂ)) ((Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0))
      have h1 : ‖(S₀.eig j : ℂ) * (kj : ℂ)‖ ≤ 3 * as * |cj| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam_pos]
        exact mul_le_mul (by linarith only [hlam_hi, ha0_le_as]) hkj_le (abs_nonneg _) (by positivity)
      let wu : ℝ → ℝ := fun x => S₀.phiU j x - kj * refFaU ν β₀ x
      let wv : ℝ → ℝ := fun x => S₀.phiV j x - kj * refFaV ν β₀ x
      have hm_wv : MemLp (fun x => (wv x : ℂ)) 2 (ouMeasure as) := by
        convert hm_jv.sub (hm_F0v.const_smul (kj : ℂ)) using 1
        ext x; dsimp only [wv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
      have hw_eq : phi0 - (kj : ℂ) • F0 = toX2 as wu wv := by
        have h := toX2_add_smul (a := as) 1 (-kj) hm_ju hm_jv hm_F0u hm_F0v
        have e1 : (fun x => 1 * S₀.phiU j x + -kj * refFaU ν β₀ x) = wu := funext fun _ => by dsimp only [wu]; ring
        have e2 : (fun x => 1 * S₀.phiV j x + -kj * refFaV ν β₀ x) = wv := funext fun _ => by dsimp only [wv]; ring
        rw [e1, e2] at h; dsimp only [phi0, F0]; rw [h]
        simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]; rfl
      have h2 : ‖(Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
          4 * C_pin * (11 + N_fc + 30) * as ^ 9 * Ps * |cj| := by
        rw [hw_eq, ellCLM_toX2_eq_pinFnAt Ss hm_wv, show (Ps : ℂ) * (pinFnAt wPin ν β wu wv : ℂ) =
          ((Ps * pinFnAt wPin ν β wu wv : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        have hSv : ∀ x, |innerC0 + Ps * (x - 1)| ≤ 1 → |wv x| ≤ 4 * (11 + N_fc + 30) * as ^ 9 * Ps * |cj| := by
          intro x hx
          have hpt := (pin_point_near_bounds hPs8 le_rfl hx).1
          have ha9 : 1 ≤ a₀ ^ 9 := one_le_pow₀ ha₀1
          have ha9s : a₀ ^ 9 ≤ as ^ 9 := pow_le_pow_left₀ ha₀0.le ha0_le_as 9
          have hv_phi : |S₀.phiV j x| ≤ 4 * (11 + N_fc) * as ^ 9 * Ps * |cj| := by
            by_cases hxc : x ≤ xc0
            · have hc := (hFB.cold x ⟨hpt.1, hxc⟩).1.2
              simp only [(ouRep_phi S₀ j hpt.1).2, Complex.norm_real, Real.norm_eq_abs] at hc
              have h11 : 11 ≤ 4 * (11 + N_fc) * as ^ 9 := by nlinarith only [hNfc1, ha9, ha9s]
              exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul h11 hP0_le_Ps hP₀0.le (by positivity)) (abs_nonneg cj))
            · by_cases hxh : x ≤ xh0
              · have hs := hFB.strip x ⟨le_of_not_ge hxc, hxh⟩
                simp only [(ouRep_phi S₀ j hpt.1).2, Complex.norm_real, Real.norm_eq_abs] at hs
                have h3 : 3 ≤ 4 * (11 + N_fc) * as ^ 9 := by nlinarith only [hNfc1, ha9, ha9s]
                have hle : |S₀.phiV j x| ≤ 3 * P₀ * |cj| := by linarith only [hs, norm_nonneg (ouRep D₀.ha (S₀.phi j : H2Space a₀).1 x)]
                exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul h3 hP0_le_Ps hP₀0.le (by positivity)) (abs_nonneg cj))
              · have hh := (hFB.hot x (FD0.hxhK.trans (le_of_not_ge hxh))).2.2.1
                simp only [(ouRep_phi S₀ j hpt.1).2, Complex.norm_real, Real.norm_eq_abs] at hh
                have h4 : 1 + x ≤ 4 := by linarith only [hpt.2]
                have hNf : N_fc * a₀ ^ 9 ≤ (11 + N_fc) * as ^ 9 * Ps := by
                  have a1 : N_fc * a₀ ^ 9 ≤ (11 + N_fc) * as ^ 9 := by nlinarith only [hNfc1, ha9, ha9s]
                  exact a1.trans (le_mul_of_one_le_right (by positivity) hPs1)
                calc |S₀.phiV j x| ≤ N_fc * a₀ ^ 9 * |cj| * (1 + x) := hh
                  _ ≤ ((11 + N_fc) * as ^ 9 * Ps) * |cj| * 4 :=
                        mul_le_mul (mul_le_mul_of_nonneg_right hNf (abs_nonneg cj)) h4 (by linarith only [hpt.1]) (by positivity)
                  _ = 4 * (11 + N_fc) * as ^ 9 * Ps * |cj| := by ring
          have hv_F0 : |kj * refFaV ν β₀ x| ≤ 120 * as ^ 9 * Ps * |cj| := by
            rw [abs_mul]
            have h1 := ((hFa β₀ b_Fa ν hνI).1 x hpt.1).2
            have e : |refFaV ν β₀ x| = |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| := by
              unfold refFaV Dyn.profW'; simp only [hpt.1, ↓reduceIte]
              rw [show -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 =
                -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) by ring, abs_neg]
            change |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| ≤ 30 * P₀ * (1 + x) at h1
            have h4 : 1 + x ≤ 4 := by linarith only [hpt.2]
            have hF0v : |refFaV ν β₀ x| ≤ 120 * Ps := by
              rw [e]
              calc |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2|
                  ≤ 30 * P₀ * (1 + x) := h1
                _ ≤ 30 * Ps * 4 := mul_le_mul (by linarith only [hP0_le_Ps]) h4 (by linarith only [hpt.1]) (by positivity)
                _ = 120 * Ps := by ring
            have ha9_1 : 1 ≤ as ^ 9 := one_le_pow₀ has1
            calc |kj| * |refFaV ν β₀ x| ≤ |cj| * (120 * Ps) := mul_le_mul hkj_le hF0v (abs_nonneg _) (abs_nonneg cj)
              _ = (120 * Ps * |cj|) * 1 := by ring
              _ ≤ (120 * Ps * |cj|) * as ^ 9 := mul_le_mul_of_nonneg_left ha9_1 (by positivity)
              _ = 120 * as ^ 9 * Ps * |cj| := by ring
          have ht := abs_sub (S₀.phiV j x) (kj * refFaV ν β₀ x)
          dsimp only [wv]; linarith only [ht, hv_phi, hv_F0]
        have habs := hPinAbs ν hνI β (b_pin.trans hβ0s) wu wv (4 * (11 + N_fc + 30) * as ^ 9 * Ps * |cj|) (by positivity) hSv
        linarith only [habs]
      linarith only [htri, h1, h2]
    -- Combine via `hrew` + `hsep_F_quarter`
    have hterm2 : ‖(kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩)‖ ≤
        (K_sep / 4) * as ^ deg_sep * |cj| * Ps ^ 3 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hFop : ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩‖ ≤
          (K_sep / 4) * as ^ deg_sep * Ps ^ 3 := by linarith only [hsep_F_quarter, norm_nonneg (-((Ps : ℂ) * Ss.ellCLM (Fs - F0)))]
      calc |kj| * ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩‖
          ≤ |cj| * ((K_sep / 4) * as ^ deg_sep * Ps ^ 3) := mul_le_mul hkj_le hFop (norm_nonneg _) (abs_nonneg cj)
        _ = (K_sep / 4) * as ^ deg_sep * |cj| * Ps ^ 3 := by ring
    have hterm3 : ‖((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0)‖ ≤ 8 * CFa * as * |cj| * Ps := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hda' : |S₀.eig j - as| ≤ 4 * as := by
        have := abs_sub (S₀.eig j) as
        rw [abs_of_pos hlam_pos, abs_of_pos has0] at this; linarith only [this, hlam_hi, ha0_le_as]
      have hsubn : ‖Fs - F0‖ ≤ 2 * CFa * Ps := by linarith only [norm_sub_le Fs F0, hn_Fs, hn_F0s]
      calc |kj| * |S₀.eig j - as| * ‖Fs - F0‖
          ≤ (|cj| * (4 * as)) * (2 * CFa * Ps) :=
            mul_le_mul (mul_le_mul hkj_le hda' (abs_nonneg _) (abs_nonneg cj)) hsubn (norm_nonneg _) (by positivity)
        _ = 8 * CFa * as * |cj| * Ps := by ring
    have htri_ρ : ‖(S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom_ρX⟩‖ ≤
        ‖(S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩‖ +
        ‖(kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩)‖ +
        ‖((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0)‖ := by
      rw [hrew]
      have a1 := norm_add_le (((S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩) +
        (kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩))
        (((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0))
      have a2 := norm_add_le ((S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩)
        ((kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩))
      linarith only [a1, a2]
    have ha1_d : as ≤ as ^ deg_sep := le_self_pow₀ has1 (by dsimp only [deg_sep]; omega)
    have ha9_d : as ^ 9 ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have ha10_d : as ^ 10 ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have ha11_d : as ^ 11 ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have ha2n10_d : as ^ (2 * n_cen + 11) ≤ as ^ deg_sep := pow_le_pow_right₀ has1 (by dsimp only [deg_sep]; omega)
    have hPs_le3 : Ps ≤ Ps ^ 3 := hPs_sq.trans hPs_cube
    have hPs3_1 : 1 ≤ Ps ^ 3 := one_le_pow₀ hPs1
    have hrest : (2 * N_fn * as ^ 11 + (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * N_fn * as ^ 10) * |cj| * Ps +
        8 * CFa * as * |cj| * Ps + (3 * as + 4 * C_pin * (11 + N_fc + 30) * as ^ 9 * Ps) * |cj| ≤
        (3 / 4 * K_sep) * as ^ deg_sep * |cj| * Ps ^ 3 := by
      have hcoef : 2 * N_fn + 420 * N_fn + 8 * C_cen ^ 2 * N_fn + 8 * CFa + 3 + 4 * C_pin * (11 + N_fc + 30) ≤ 3 / 4 * K_sep := by
        dsimp only [K_sep]
        have hA : 1 ≤ CFa + CD + CF0 + N_fn + N_fc + Cf_b + Cf_n + CΛ * Cf_n + 1 := by
          have hCC : 0 ≤ CΛ * Cf_n := by positivity
          linarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC]
        have hB : 1000 ≤ C_cen ^ 2 + C_pin + 1000 := by nlinarith only [hC_cen1, hCpin0]
        have hCC : 0 ≤ CΛ * Cf_n := by positivity
        nlinarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC, hC_cen1, hCpin0, hA, hB]
      have hmul_c : ∀ {c : ℝ} {e : ℕ} {p : ℝ}, 0 ≤ c → e ≤ deg_sep → p ≤ Ps ^ 3 → 0 ≤ p →
          c * as ^ e * |cj| * p ≤ c * as ^ deg_sep * |cj| * Ps ^ 3 := fun {c e p} hc he hp hp0 => by
        have hae : as ^ e ≤ as ^ deg_sep := pow_le_pow_right₀ has1 he
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hae hc) (abs_nonneg cj)) hp hp0 (by positivity)
      have p1 := hmul_c (c := 2 * N_fn) (e := 11) (p := Ps) (by positivity) (by dsimp only [deg_sep]; omega) hPs_le3 hPs0.le
      have p2 := hmul_c (c := 420 * N_fn) (e := 10) (p := Ps ^ 3) (by positivity) (by dsimp only [deg_sep]; omega) le_rfl (pow_nonneg hPs0.le 3)
      have p3 : 8 * C_cen ^ 2 * N_fn * as ^ (2 * n_cen + 11) * |cj| * Ps ≤
          8 * C_cen ^ 2 * N_fn * as ^ deg_sep * |cj| * Ps ^ 3 :=
        hmul_c (c := 8 * C_cen ^ 2 * N_fn) (e := 2 * n_cen + 11) (p := Ps) (by positivity) (by dsimp only [deg_sep]; omega) hPs_le3 hPs0.le
      have hpow_eq : as ^ (2 * n_cen + 1) * as ^ 10 = as ^ (2 * n_cen + 11) := by rw [← pow_add]
      have p3' : 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1) * N_fn * as ^ 10 * |cj| * Ps ≤
          8 * C_cen ^ 2 * N_fn * as ^ deg_sep * |cj| * Ps ^ 3 := by
        calc _ = 8 * C_cen ^ 2 * N_fn * (as ^ (2 * n_cen + 1) * as ^ 10) * |cj| * Ps := by ring
          _ = 8 * C_cen ^ 2 * N_fn * as ^ (2 * n_cen + 11) * |cj| * Ps := by rw [hpow_eq]
          _ ≤ _ := p3
      have p4 := hmul_c (c := 8 * CFa) (e := 1) (p := Ps) (by positivity) (by dsimp only [deg_sep]; omega) hPs_le3 hPs0.le
      rw [pow_one] at p4
      have p5 := hmul_c (c := 3) (e := 1) (p := 1) (by positivity) (by dsimp only [deg_sep]; omega) hPs3_1 zero_le_one
      rw [pow_one, mul_one] at p5
      have p6 := hmul_c (c := 4 * C_pin * (11 + N_fc + 30)) (e := 9) (p := Ps) (by positivity) (by dsimp only [deg_sep]; omega) hPs_le3 hPs0.le
      have hsum_le : (2 * N_fn * as ^ 11 + (420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * N_fn * as ^ 10) * |cj| * Ps +
          8 * CFa * as * |cj| * Ps + (3 * as + 4 * C_pin * (11 + N_fc + 30) * as ^ 9 * Ps) * |cj| ≤
          (2 * N_fn + 420 * N_fn + 8 * C_cen ^ 2 * N_fn + 8 * CFa + 3 + 4 * C_pin * (11 + N_fc + 30)) *
            as ^ deg_sep * |cj| * Ps ^ 3 := by
        linarith only [p1, p2, p3', p4, p5, p6]
      exact hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (pow_nonneg has0.le _)) (abs_nonneg cj)) (pow_nonneg hPs0.le 3))
    have hN := hNsep_ge deg_sep le_rfl
    have hfin : K_sep * as ^ deg_sep * |cj| * Ps ^ 3 ≤ Nsep.eval as * |cj| * Ps ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (abs_nonneg cj)) (pow_nonneg hPs0.le 3)
    linarith only [htri_ρ, hdiff_j', hterm2, hterm3, hpin_j, hrest, hfin]
  -- (3) Column `(fast r₁)` separated bound
  have hsep_fast :
      let phif : H2Space as := toX2 as (S₀.phiU .fast) (S₀.phiV .fast)
      let kf := S₀.kMode .fast
      ∃ hdom : phif ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
        ‖(S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom⟩‖ +
          ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
            Nsep.eval as * Ps ^ 3 := by
    set phif : H2Space as := toX2 as (S₀.phiU .fast) (S₀.phiV .fast)
    set kf := S₀.kMode .fast
    obtain ⟨hm_fu, hm_fv, hdom_f⟩ := hMemUnst .fast (by simp [unstableModes])
    have hm_fu0 : MemLp (fun x => (S₀.phiU .fast x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 .fast (by simp [unstableModes]) |>.1
    have hm_fv0 : MemLp (fun x => (S₀.phiV .fast x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 .fast (by simp [unstableModes]) |>.2.1
    have hlam_eq : S₀.eig .fast = Φ.lam .fast β₀ := Φ.isNamed.eig_eq β₀ hβ₀ .fast
    have hlam_lo : cL * P₀ ^ 2 ≤ S₀.eig .fast := by
      rw [hlam_eq]; exact ((lt_div_iff₀ (sq_pos_of_pos hP₀0)).mp (hEig β₀ b_eig).2.1).le
    have hlam_hi : S₀.eig .fast ≤ CΛ * P₀ ^ 2 := by
      rw [hlam_eq]; exact ((div_lt_iff₀ (sq_pos_of_pos hP₀0)).mp (hEig β₀ b_eig).2.2).le
    have hlam_pos : 0 < S₀.eig .fast := lt_of_lt_of_le (by positivity) hlam_lo
    have hnorm_f : ‖(S₀.phi .fast : H2Space a₀)‖ = 1 := S₀.hnorm_fast
    have hn1 : ‖(S₀.phi .fast : H2Space a₀).1‖ ≤ 1 := by rw [Prod.norm_def] at hnorm_f; exact (le_max_left _ _).trans hnorm_f.le
    have hn2 : ‖(S₀.phi .fast : H2Space a₀).2‖ ≤ 1 := by rw [Prod.norm_def] at hnorm_f; exact (le_max_right _ _).trans hnorm_f.le
    obtain ⟨hf_pt, _, _, _, _, _⟩ := hFb β₀ b_fb ν Φ.hν1 Φ.hν2 D₀ (S₀.phi .fast) (S₀.eig .fast)
      (S₀.hphi_eig .fast) hlam_lo hlam_hi hn1 hn2 P₀ _ _ _ _ rfl rfl rfl rfl rfl
    let Du : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi .fast : H2Space a₀).1 x)
    let Dv : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi .fast : H2Space a₀).2 x)
    obtain ⟨hm_Du, hm_Dv, hPL_D, _, _, hkf_bd⟩ := hFnf β₀ b_fnf ν Φ.hν1 Φ.hν2 D₀ (S₀.phi .fast) (S₀.eig .fast)
      (S₀.hphi_eig .fast) hlam_lo hlam_hi hn1 hn2 P₀ Du Dv rfl rfl rfl
    obtain ⟨hcnU, hcnV⟩ := hclCol β₀ hβ₀ b_clCol .fast
    obtain ⟨hdil_eq, _, _⟩ := dilOp_phi_eq_ouRepD S₀ .fast
    have hm_dilU0 : MemLp (fun x => (dilOp (S₀.phiU .fast) x : ℂ)) 2 (ouMeasure a₀) :=
      (memLp_congr_ae (by filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).1)).mpr hm_Du
    have hm_dilV0 : MemLp (fun x => (dilOp (S₀.phiV .fast) x : ℂ)) 2 (ouMeasure a₀) :=
      (memLp_congr_ae (by filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).2)).mpr hm_Dv
    have hdil_n : ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU .fast) x : ℂ))‖ +
        ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV .fast) x : ℂ))‖ ≤ 2 * Cf_n * as * Ps ^ 2 := by
      have hsq1 : 1 ≤ √P₀ := by have := Real.sqrt_le_sqrt hP₀1; rwa [Real.sqrt_one] at this
      have hN_le : Cf_n * a₀ * P₀ ^ 2 / √P₀ ≤ Cf_n * as * Ps ^ 2 :=
        (div_le_self (by positivity) hsq1).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left ha0_le_as (by linarith only [hCf_n1]))
            (pow_le_pow_left₀ hP₀0.le hP0_le_Ps 2) (sq_nonneg P₀) (by positivity))
      have heU : R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU .fast) x : ℂ)) = R10.toLpOU a₀ Du :=
        Lp.ext (by filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilU0, R10.toLpOU_coeFn_of_memLp hm_Du,
          CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx; rw [q1, q2, (hdil_eq x hx.le).1])
      have heV : R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV .fast) x : ℂ)) = R10.toLpOU a₀ Dv :=
        Lp.ext (by filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilV0, R10.toLpOU_coeFn_of_memLp hm_Dv,
          CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx; rw [q1, q2, (hdil_eq x hx.le).2])
      rw [heU, heV]
      have h1 : ‖R10.toLpOU a₀ Du‖ ≤ Cf_n * as * Ps ^ 2 := hPL_D.hnorm_fst.trans hN_le
      have h2 : ‖R10.toLpOU a₀ Dv‖ ≤ Cf_n * as * Ps ^ 2 := hPL_D.hnorm_snd.trans hN_le
      linarith only [h1, h2]
    -- Transfer `D₀.linOp (S₀.phi .fast) = λ_f • S₀.phi .fast`
    have hdom0 : toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [← phi_eq_toX2 S₀ .fast]; exact (S₀.phi .fast).2
    have hm_wu0 : MemLp (fun x => ((S₀.eig .fast * S₀.phiU .fast x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_fu0.const_smul (S₀.eig .fast : ℂ) using 1
      ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have hm_wv0 : MemLp (fun x => ((S₀.eig .fast * S₀.phiV .fast x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_fv0.const_smul (S₀.eig .fast : ℂ) using 1
      ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have hzero0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀))
    have hzeros : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    have heq0 : D₀.linOp ⟨toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast), hdom0⟩ =
        toX2 a₀ (fun x => S₀.eig .fast * S₀.phiU .fast x) (fun x => S₀.eig .fast * S₀.phiV .fast x) := by
      have hsub : (⟨toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast), hdom0⟩ : (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = S₀.phi .fast :=
        Subtype.ext (phi_eq_toX2 S₀ .fast).symm
      rw [hsub, S₀.hphi_eig .fast, phi_eq_toX2 S₀ .fast]
      have h1 := toX2_add_smul (a := a₀) (S₀.eig .fast) 0 hm_fu0 hm_fv0 hzero0 hzero0
      have e1 : (fun x => S₀.eig .fast * S₀.phiU .fast x + 0 * (0 : ℝ)) = fun x => S₀.eig .fast * S₀.phiU .fast x := funext fun _ => by ring
      have e2 : (fun x => S₀.eig .fast * S₀.phiV .fast x + 0 * (0 : ℝ)) = fun x => S₀.eig .fast * S₀.phiV .fast x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h1; exact h1.symm
    obtain ⟨m1, m2, htrf⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom0 heq0
    have htrf_eq : toX2 as (linOpPtU ν β₀ (S₀.phiU .fast) (S₀.phiV .fast)) (linOpPtV ν β₀ (S₀.phiU .fast) (S₀.phiV .fast)) =
        (S₀.eig .fast : ℂ) • phif := by
      refine htrf.trans ?_
      have h2 := toX2_add_smul (a := as) (S₀.eig .fast) 0 hm_fu hm_fv hzeros hzeros
      have e1 : (fun x => S₀.eig .fast * S₀.phiU .fast x + 0 * (0 : ℝ)) = fun x => S₀.eig .fast * S₀.phiU .fast x := funext fun _ => by ring
      have e2 : (fun x => S₀.eig .fast * S₀.phiV .fast x + 0 * (0 : ℝ)) = fun x => S₀.eig .fast * S₀.phiV .fast x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h2; exact h2
    obtain ⟨hdom_f', hdiff_f⟩ := artOp_diff_norm_le_of_classical Ss Φ.hν1 ha₀0 ha0_le_as hP₀0 hP0_le_Ps hPs1
      hμ₀0 hμ₀1 hμs0 hμs1 hE0_bd hEs_bd (by linarith only [hC_cen1]) hcen_s hcnU hcnV
      hm_fu0 hm_fv0 hm_dilU0 hm_dilV0 m1 m2
    rw [htrf_eq] at hdiff_f
    have hfn_sum : ‖R10.toLpOU a₀ (fun x => (S₀.phiU .fast x : ℂ))‖ +
        ‖R10.toLpOU a₀ (fun x => (S₀.phiV .fast x : ℂ))‖ ≤ 2 := by
      have he1 : R10.toLpOU a₀ (fun x => (S₀.phiU .fast x : ℂ)) = (S₀.phi .fast : H2Space a₀).1 :=
        (congrArg Prod.fst (phi_eq_toX2 S₀ .fast)).symm
      have he2 : R10.toLpOU a₀ (fun x => (S₀.phiV .fast x : ℂ)) = (S₀.phi .fast : H2Space a₀).2 :=
        (congrArg Prod.snd (phi_eq_toX2 S₀ .fast)).symm
      rw [he1, he2]; linarith only [hn1, hn2]
    have hdiff_f' : ‖(S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom_f'⟩‖ ≤
        2 * Cf_n * as ^ 2 * Ps ^ 2 + 420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1) := by
      refine hdiff_f.trans ?_
      have hd1 : as * (‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiU .fast) x : ℂ))‖ +
          ‖R10.toLpOU a₀ (fun x => (dilOp (S₀.phiV .fast) x : ℂ))‖) ≤ 2 * Cf_n * as ^ 2 * Ps ^ 2 := by
        calc _ ≤ as * (2 * Cf_n * as * Ps ^ 2) := mul_le_mul_of_nonneg_left hdil_n has0.le
          _ = 2 * Cf_n * as ^ 2 * Ps ^ 2 := by ring
      have hd2 : (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) *
          (‖R10.toLpOU a₀ (fun x => (S₀.phiU .fast x : ℂ))‖ + ‖R10.toLpOU a₀ (fun x => (S₀.phiV .fast x : ℂ))‖) ≤
          420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1) := by
        calc _ ≤ (210 * Ps ^ 2 + 4 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) * 2 :=
              mul_le_mul_of_nonneg_left hfn_sum (by positivity)
          _ = 420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1) := by ring
      linarith only [hd1, hd2]
    -- Pin bound for `(fast r₁)`
    have hkf_abs : |kf| ≤ Cf_n / P₀ := by
      have hpx := (pinX_and_ellCLM_phi_eq S₀ .fast).1
      rw [hpx] at hkf_bd
      have e : (P₀ : ℂ) / ((S₀.eig .fast : ℂ) + (P₀ : ℂ)) * (S₀.pinCoeff .fast : ℂ) = (kf : ℂ) := by
        dsimp only [kf]; unfold FiveModeData.kMode; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at hkf_bd; exact hkf_bd
    have hkf_le : |kf| ≤ Cf_n := hkf_abs.trans (div_le_self (by linarith only [hCf_n1]) hP₀1)
    have hpin_f : ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
        CΛ * Cf_n * Ps ^ 2 + 4 * C_pin * Cf_b * Ps + Cf_n * Ps := by
      rw [map_sub, map_smul, hell_Fs, smul_eq_mul, mul_one, ellCLM_toX2_eq_pinFnAt Ss hm_fv,
        show (S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * ((pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) : ℂ) - (kf : ℂ)) =
          ((S₀.eig .fast * kf + Ps * kf - Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      have hSv : ∀ x, |innerC0 + Ps * (x - 1)| ≤ 1 → |S₀.phiV .fast x| ≤ 4 * Cf_b * Ps := fun x hx => by
        have hpt := (pin_point_near_bounds hPs8 le_rfl hx).1
        have h1 := hf_pt x hpt.1
        rw [(ouRep_phi S₀ .fast hpt.1).1, (ouRep_phi S₀ .fast hpt.1).2, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs] at h1
        have h4 : 1 + x ≤ 4 := by linarith only [hpt.2]
        have hv : |S₀.phiV .fast x| ≤ Cf_b * P₀ * (1 + x) := by linarith only [h1, abs_nonneg (S₀.phiU .fast x)]
        calc |S₀.phiV .fast x| ≤ Cf_b * P₀ * (1 + x) := hv
          _ ≤ Cf_b * Ps * 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP0_le_Ps (by linarith only [hCf_b1])) h4 (by linarith only [hpt.1]) (by positivity)
          _ = 4 * Cf_b * Ps := by ring
      have habs := hPinAbs ν hνI β (b_pin.trans hβ0s) (S₀.phiU .fast) (S₀.phiV .fast) (4 * Cf_b * Ps) (by positivity) hSv
      have t1 := abs_sub (S₀.eig .fast * kf + Ps * kf) (Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast))
      have t2 := abs_add_le (S₀.eig .fast * kf) (Ps * kf)
      rw [abs_mul, abs_mul, abs_of_pos hlam_pos, abs_of_pos hPs0] at t2
      have m1 : S₀.eig .fast * |kf| ≤ CΛ * Cf_n * Ps ^ 2 := by
        have hlam_s : S₀.eig .fast ≤ CΛ * Ps ^ 2 :=
          hlam_hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP₀0.le hP0_le_Ps 2) (by linarith only [hCΛ]))
        calc S₀.eig .fast * |kf| ≤ (CΛ * Ps ^ 2) * Cf_n := mul_le_mul hlam_s hkf_le (abs_nonneg _) (by positivity)
          _ = CΛ * Cf_n * Ps ^ 2 := by ring
      have m2 : Ps * |kf| ≤ Cf_n * Ps := by
        calc Ps * |kf| ≤ Ps * Cf_n := mul_le_mul_of_nonneg_left hkf_le hPs0.le
          _ = Cf_n * Ps := by ring
      linarith only [t1, t2, m1, m2, habs]
    refine ⟨hdom_f', ?_⟩
    have hPs_le3 : Ps ≤ Ps ^ 3 := hPs_sq.trans hPs_cube
    have hPs3_1 : 1 ≤ Ps ^ 3 := one_le_pow₀ hPs1
    have hcoef : 2 * Cf_n + 420 + 8 * C_cen ^ 2 + CΛ * Cf_n + 4 * C_pin * Cf_b + Cf_n ≤ K_sep := by
      dsimp only [K_sep]
      have hCC : 0 ≤ CΛ * Cf_n := by positivity
      have hA : 1 ≤ CFa + CD + CF0 + N_fn + N_fc + Cf_b + Cf_n + CΛ * Cf_n + 1 := by
        linarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC]
      have hB : 1000 ≤ C_cen ^ 2 + C_pin + 1000 := by nlinarith only [hC_cen1, hCpin0]
      nlinarith only [hCFa, hCD, hCF0, hNfn1, hNfc1, hCf_b1, hCf_n1, hCC, hC_cen1, hCpin0, hA, hB]
    have hmul : ∀ {c : ℝ} {e : ℕ} {p : ℝ}, 0 ≤ c → e ≤ deg_sep → p ≤ Ps ^ 3 → 0 ≤ p →
        c * as ^ e * p ≤ c * as ^ deg_sep * Ps ^ 3 := fun hc he hp hp0 =>
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ has1 he) hc) hp hp0 (by positivity)
    have p1 := hmul (c := 2 * Cf_n) (e := 2) (p := Ps ^ 2) (by positivity) (by dsimp only [deg_sep]; omega) hPs_cube (sq_nonneg Ps)
    have p2 := hmul (c := 420) (e := 0) (p := Ps ^ 2) (by positivity) (Nat.zero_le _) hPs_cube (sq_nonneg Ps)
    rw [pow_zero, mul_one] at p2
    have p3 := hmul (c := 8 * C_cen ^ 2) (e := 2 * n_cen + 1) (p := 1) (by positivity) (by dsimp only [deg_sep]; omega) hPs3_1 zero_le_one
    rw [mul_one] at p3
    have p4 := hmul (c := CΛ * Cf_n) (e := 0) (p := Ps ^ 2) (by positivity) (Nat.zero_le _) hPs_cube (sq_nonneg Ps)
    rw [pow_zero, mul_one] at p4
    have p5 := hmul (c := 4 * C_pin * Cf_b) (e := 0) (p := Ps) (by positivity) (Nat.zero_le _) hPs_le3 hPs0.le
    rw [pow_zero, mul_one] at p5
    have p6 := hmul (c := Cf_n) (e := 0) (p := Ps) (by positivity) (Nat.zero_le _) hPs_le3 hPs0.le
    rw [pow_zero, mul_one] at p6
    have hsum : (2 * Cf_n * as ^ 2 * Ps ^ 2 + 420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) +
        (CΛ * Cf_n * Ps ^ 2 + 4 * C_pin * Cf_b * Ps + Cf_n * Ps) ≤ K_sep * as ^ deg_sep * Ps ^ 3 := by
      have h1 : (2 * Cf_n * as ^ 2 * Ps ^ 2 + 420 * Ps ^ 2 + 8 * C_cen ^ 2 * as ^ (2 * n_cen + 1)) +
          (CΛ * Cf_n * Ps ^ 2 + 4 * C_pin * Cf_b * Ps + Cf_n * Ps) ≤
          (2 * Cf_n + 420 + 8 * C_cen ^ 2 + CΛ * Cf_n + 4 * C_pin * Cf_b + Cf_n) * as ^ deg_sep * Ps ^ 3 := by
        linarith only [p1, p2, p3, p4, p5, p6]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (pow_nonneg has0.le _)) (pow_nonneg hPs0.le 3))
    have hN := hNsep_ge deg_sep le_rfl
    have hfin : K_sep * as ^ deg_sep * Ps ^ 3 ≤ Nsep.eval as * Ps ^ 3 :=
      mul_le_mul_of_nonneg_right hN (pow_nonneg hPs0.le 3)
    linarith only [hdiff_f', hpin_f, hsum, hfin]
  exact ⟨⟨hdom_Fdiff, hsep_F⟩, hsep_frame, hsep_fast⟩

/-! ### Section 3: Headline T1 Assembly (`ct17_transfer_diff_final`) -/

/-- **Headline Track T Deliverable T1 (`FinStmt1.ct17_transfer_diff`, N17 part (3))**:
for every `Φ : FinalData ν wPin` and every `Htarget ≥ 0`, there exists a cut threshold
`Kstar > 0` (depending ONLY on `(Φ, Htarget)`) such that for every `C : CutsData` with
`C.H ≤ Htarget` and `Kstar ≤ C.Kin`, the full transfer-difference statement
`ct17_transfer_diff Φ.PF C` holds (including `IsPrepFinite` on all three nearby-regime columns). -/
theorem ct17_transfer_diff_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (Htarget : ℝ) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ C : CutsData, C.H ≤ Htarget → Kstar ≤ C.Kin → ct17_transfer_diff Φ.PF C := by
  obtain ⟨K_frame, hKf4, hNearFrame⟩ := ct17_transfer_near_frame Φ Htarget hHt
  obtain ⟨K_fast, hKfa4, hNearFast⟩ := ct17_transfer_near_fast Φ Htarget hHt
  let Kstar : ℝ := max (K_frame / 4 + 1) (K_fast / 4 + 1)
  have hKstar_pos : 0 < Kstar := lt_of_lt_of_le (by linarith only [hKf4] : (0 : ℝ) < K_frame / 4 + 1) (le_max_left _ _)
  refine ⟨Kstar, hKstar_pos, fun C hCH hKin => ?_⟩
  have hKout_frame : 2 * K_frame + 2 ≤ C.Kout := by
    have h1 : K_frame / 4 + 1 ≤ C.Kin := (le_max_left _ _).trans hKin
    have h2 := C.hKout_eq
    have h3 : 0 ≤ |innerC0| := abs_nonneg _
    linarith only [h1, h2, h3]
  have hKout_fast : 2 * K_fast + 2 ≤ C.Kout := by
    have h1 : K_fast / 4 + 1 ≤ C.Kin := (le_max_right _ _).trans hKin
    have h2 := C.hKout_eq
    have h3 : 0 ≤ |innerC0| := abs_nonneg _
    linarith only [h1, h2, h3]
  obtain ⟨β_mem, hβmem, hMemAll⟩ := ct17_memLp_domain_final Φ
  obtain ⟨NtrF, β_trF, hβtrF, hNearF⟩ := ct17_transfer_near_F Φ C
  obtain ⟨NtrFr, β_trFr, hβtrFr, hNearFr⟩ := hNearFrame C hCH hKout_frame
  obtain ⟨NtrFa, β_trFa, hβtrFa, hNearFa⟩ := hNearFast C hCH hKout_fast
  obtain ⟨Nsep, β_sep, hβsep, hSepAll⟩ := ct17_transfer_sep_all Φ
  obtain ⟨β_sc, _, hsc⟩ := scale_monotone_and_near
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  have hν0 : 0 < ν := by linarith only [Φ.hν1]
  intro Np ch Cf cf ηh _ _ _
  let Ntr : PosPoly := (NtrF.add NtrFr).add NtrFa
  let Nb : PosPoly := PosPoly.const 2000 (by norm_num)
  let βtr : ℝ := max (max (max β_mem β_trF) (max β_trFr β_trFa)) (max β_sep (max β_sc Φ.β₁))
  have hβtr_ge : Φ.β₁ ≤ βtr := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨3, Ntr, Nb, Nsep, βtr, hβtr_ge, fun β₀ β hβ₀ hβ hβ₀_ge hβ0s hH1_0 _ _ => ?_⟩
  have hL := (le_max_left _ _).trans hβ₀_ge
  have hR := (le_max_right _ _).trans hβ₀_ge
  have b_mem : β_mem ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have b_trF : β_trF ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have b_trFr : β_trFr ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b_trFa : β_trFa ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have b_sep : β_sep ≤ β₀ := (le_max_left _ _).trans hR
  have b_sc : β_sc ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hsc0s := hsc ν hνI β₀ β b_sc hβ0s
  have ha₀0 : 0 < refA ν β₀ := by linarith only [hsc0s.1.1]
  have hP₀1 : 1 ≤ refP ν β₀ := by linarith only [hsc0s.1.2.1]
  have hδ0 : 0 ≤ Real.log (β / β₀) := hsc0s.2.1.1
  have hNtrF_le : NtrF.eval (refA ν β₀) ≤ Ntr.eval (refA ν β₀) := by
    dsimp only [Ntr]; rw [PosPoly.eval_add, PosPoly.eval_add]
    linarith only [NtrFr.eval_nonneg ha₀0.le, NtrFa.eval_nonneg ha₀0.le]
  have hNtrFr_le : NtrFr.eval (refA ν β₀) ≤ Ntr.eval (refA ν β₀) := by
    dsimp only [Ntr]; rw [PosPoly.eval_add, PosPoly.eval_add]
    linarith only [NtrF.eval_nonneg ha₀0.le, NtrFa.eval_nonneg ha₀0.le]
  have hNtrFa_le : NtrFa.eval (refA ν β₀) ≤ Ntr.eval (refA ν β₀) := by
    dsimp only [Ntr]; rw [PosPoly.eval_add, PosPoly.eval_add]
    linarith only [NtrF.eval_nonneg ha₀0.le, NtrFr.eval_nonneg ha₀0.le]
  refine ⟨hMemAll β₀ β hβ₀ hβ b_mem, fun hnear => ?_, fun hsep => hSepAll β₀ β hβ₀ hβ b_sep hβ0s hsep⟩
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · obtain ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2, hprep, hhB, hθ, hpin⟩ :=
      hNearF β₀ β hβ₀ hβ b_trF hβ0s hnear
    refine ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2,
      hprep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrF_le hδ0) (sq_nonneg _)),
      hhB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrF_le hδ0)
        (by linarith only [hP₀1])) (Real.exp_pos _).le),
      fun i hi => (hθ i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrF_le hδ0)
        (by linarith only [hP₀1])),
      hpin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrF_le hδ0) (sq_nonneg _))⟩
  · obtain ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2, hprep, hhB, hθ, hpin⟩ :=
      hNearFr β₀ β hβ₀ hβ b_trFr hβ0s hnear j hj
    have hϖ_ge1 : 1 ≤ frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig j) Np := by
      unfold frameVarpi
      have hNp_pos := Np.eval_pos ha₀0.le
      have hNp_ge1 : 1 ≤ Np.eval (refA ν β₀) := by
        have := (inv_le_iff_one_le_mul₀ hNp_pos).mp (hH1_0.1.1.trans hH1_0.1.2.1)
        nlinarith only [this, hNp_pos]
      exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hNp_ge1 hP₀1)
        (mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) (div_nonneg two_pos.le (Real.log_nonneg hP₀1))))
    have hpin' : ‖(((Φ.PF.five β₀ hβ₀).eig j : ℂ) * ((Φ.PF.five β₀ hβ₀).kMode j : ℂ) -
        (refP ν β : ℂ) * (Φ.PF.five β hβ).ellCLM
          (toX2 (refA ν β) ((Φ.PF.five β₀ hβ₀).phiU j) ((Φ.PF.five β₀ hβ₀).phiV j) -
            ((Φ.PF.five β₀ hβ₀).kMode j : ℂ) • toX2 (refA ν β) (refFaU ν β₀) (refFaV ν β₀)))‖ ≤
        Ntr.eval (refA ν β₀) * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig j) Np *
          Real.log (β / β₀) * refA ν β₀ * refP ν β₀ * |(Φ.PF.five β₀ hβ₀).pinCoeff j| := by
      refine hpin.trans ?_
      have h1 : NtrFr.eval (refA ν β₀) ≤ Ntr.eval (refA ν β₀) * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig j) Np :=
        hNtrFr_le.trans (le_mul_of_one_le_right (Ntr.eval_nonneg ha₀0.le) hϖ_ge1)
      have hfac : 0 ≤ Real.log (β / β₀) * refA ν β₀ * refP ν β₀ * |(Φ.PF.five β₀ hβ₀).pinCoeff j| := by
        have : 0 ≤ refP ν β₀ := by linarith only [hP₀1]
        positivity
      calc NtrFr.eval (refA ν β₀) * Real.log (β / β₀) * refA ν β₀ * refP ν β₀ * |(Φ.PF.five β₀ hβ₀).pinCoeff j|
          = NtrFr.eval (refA ν β₀) * (Real.log (β / β₀) * refA ν β₀ * refP ν β₀ * |(Φ.PF.five β₀ hβ₀).pinCoeff j|) := by ring
        _ ≤ (Ntr.eval (refA ν β₀) * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig j) Np) *
              (Real.log (β / β₀) * refA ν β₀ * refP ν β₀ * |(Φ.PF.five β₀ hβ₀).pinCoeff j|) :=
            mul_le_mul_of_nonneg_right h1 hfac
        _ = _ := by ring
    refine ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2,
      hprep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrFr_le hδ0)
        (sq_nonneg _)) (abs_nonneg _)),
      hhB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNtrFr_le hδ0) (by linarith only [hP₀1])) (abs_nonneg _)) (Real.exp_pos _).le),
      fun i hi => (hθ i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNtrFr_le hδ0) (by linarith only [hP₀1])) (abs_nonneg _)),
      hpin'⟩
  · obtain ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2, hprep, hhB, hθ, hpin⟩ :=
      hNearFa β₀ β hβ₀ hβ b_trFa hβ0s hnear
    refine ⟨hdom, gP, gPu, gPv, hB, θ, heq, hm1, hm2, hfin, hae1, hae2,
      hprep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrFa_le hδ0) (sq_nonneg _)),
      hhB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrFa_le hδ0)
        (by linarith only [hP₀1])) (Real.exp_pos _).le),
      fun i hi => (hθ i hi).trans (mul_le_mul_of_nonneg_right hNtrFa_le hδ0),
      hpin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNtrFa_le hδ0) (sq_nonneg _))⟩

end ThermoBlowup.Dyn.Final.T
