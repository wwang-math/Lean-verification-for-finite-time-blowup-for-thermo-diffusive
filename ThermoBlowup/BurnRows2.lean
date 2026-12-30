/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 2: Theorem `burnlowv4:theorem` (Fixed-contour and jointly reduced burning bounds)

This file proves the complete **Theorem `burnlowv4:theorem`** (paper lines 11440–11515) for the
constructed family (`hF : ColdFamily K K'`), together with reusable contour-commutation and
reference-column `Y₀` lemmas used in `BurnRows3.lean` (`prelowv4:theorem`):

1. **Exact burning elimination** (`burning_elim_eq`, `burnlow_contour_at`):
   on `Γ_ρ = {|z| = ρa}`, for the burning source `C_r h = (-√E h, ν⁻¹ √E h)` (`R10.burnSource`),
   with `Y = Φ_z √E h` and `p = ν⁻¹ (I - S_z)⁻¹ √r B_z Y`,
   `(z - 𝓛)⁻¹ C_r h = (-Y - ν Φ_z √r p, ν⁻¹ B_z Y + B_z Φ_z √r p)`,
   yielding `burnlowv4:ambient` (`‖·‖_{X²} ≤ C a^{-1/2} ‖h‖`), `burnlowv4:mixed`
   (`‖·‖_{Y₀} ≤ N(a) ‖h‖`), and `burnlowv4:pin` (`|ℓ ·| ≤ N(a) P⁻¹ ‖h‖`).
2. **Contour commutation with `ouRep`, `√E`, `pinX`, and `Q_p`** (`ContourComm`):
   using the graph-domain bound `formNormSq u ≤ ‖u‖² + ‖𝒜₁ u‖²` and `H.factor` (`cInt_factor`),
   point evaluation `g ↦ ouRep ha (R w₀ g).i x` is a continuous linear map `X² →L[ℂ] ℂ`, so the
   exact operator-valued Cauchy formula `S_Q(z) = (2πi)⁻¹ ∮_{C(0, r)} (w - z)⁻¹ R(w) dw` commutes
   with `ouRep`, `√E`, `pinX`, and `Q_p`, transferring every contour bound to `|z| ≤ r / 2` with
   factor `2` (and recovering `-𝒯 = -redInv R r` at `z = 0`).
3. **Reference column `F_a` in `pairFormDomain` and `Y₀`** (`RefColY0`):
   proves `Nice` for both components of `F_a = (-x f', -x w' - 2)` from `Fa_family`, `DFa_family`,
   and `AsmFacts.ode`, deducing `R10.pairFormDomain ha (R10.refCol ...)` and
   `‖F_a‖_{Y₀} ≤ C_F P` from `HighCoeffStated.highv4_coefficients_family`.
4. **Theorem `burnlowv4_theorem_family`**:
   complete family theorem covering all sentences of paper lines 11440–11467:
   * `burnlowv4:ambient`, `burnlowv4:mixed`, `burnlowv4:pin` on `Γ_ρ = {|z| = ρa}`,
   * central decomposition `Π = Π_s + Π_amp`, `Q = 1 - Π`, analytic extension `S_Q = cauchyRes R 0 (ρa)`
     on `|z| < ρa` agreeing with `R z * Q` off the two central eigenvalues and equaling `-𝒯` at `z = 0`,
   * the same three bounds for `S_Q z (C_r h)` throughout `|z| ≤ ρa/2` and in particular for
     `𝒯 (C_r h)`,
   * the fixed-low filter `(W_z, k_z, v_z)` bounded in `Y₀ × ℂ²` by `N(a) ‖h‖` on `|z| ≤ ρa/2`.
-/
import ThermoBlowup.BurnRows1
import ThermoBlowup.RedFamilyCor
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.RieszLaurent
import ThermoBlowup.CPResolvent
import ThermoBlowup.FaFamily
import ThermoBlowup.DFaFamily
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.AgmonScalar5

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Exact burning elimination and point-level contour bounds -/

section BurnElim

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Exact burning elimination identity** (paper lines 11472–11476):
for `g = C_r h = (-√E h, ν⁻¹ √E h)`, `Y = Φ_z √E h`, `W = (I - S_z)⁻¹`, and
`p = ν⁻¹ W (√r B_z Y)`:
`(z - 𝓛)⁻¹ C_r h = (-Y - ν Φ_z √r p, ν⁻¹ B_z Y + B_z Φ_z √r p)`. -/
theorem burning_elim_eq (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν0 : 0 < ν) {z : ℂ} (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hbr : ∀ g : 𝓗, Γ z (g - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g)) = frameB ha hz8 hz0 ν Pr.μ (Φ z g))
    (h : 𝓗) :
    let Y : 𝓗 := Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)
    let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
    let p : 𝓗 := ((ν : ℂ)⁻¹) • W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))
    (R z (R10.burnSource ν Pr h)).1 = -Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∧
    (R z (R10.burnSource ν Pr h)).2 =
      ((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y +
        frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) := by
  intro Y W p
  have hR_eq := coupled_eq_elimSol Pr ha hν1 hν2 hν0 HΓ HΦ HR hzΓ hzΦ hzR hu
  set g : 𝓗 × 𝓗 := R10.burnSource ν Pr h with hgdef
  set s : 𝓗 := (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h with hsdef
  have hx0 : elimX0 ν Pr.ME (Φ z) g = ((ν : ℂ)⁻¹) • (s - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z s)) := by
    change g.2 + ((ν : ℂ)⁻¹) • (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1) = _
    have hg1 : g.1 = -s := rfl
    have hg2 : g.2 = ((ν : ℂ)⁻¹) • s := rfl
    rw [hg1, hg2, map_neg, map_neg, smul_neg, ← sub_eq_add_neg, ← smul_sub]
  have hΓx0 : Γ z (elimX0 ν Pr.ME (Φ z) g) = ((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y := by
    rw [hx0, map_smul, hbr s]
  have hp_eq : elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g = p := by
    show W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (Γ z (elimX0 ν Pr.ME (Φ z) g))) = p
    rw [hΓx0, map_smul, map_smul]
  rw [hR_eq]
  constructor
  · show Φ z (g.1 - (ν : ℂ) • ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
        (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g)) = _
    rw [hp_eq]
    have hg1 : g.1 = -s := rfl
    rw [hg1, map_sub, map_neg, map_smul]
  · show Γ z (elimX0 ν Pr.ME (Φ z) g +
        (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g) -
          (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
            (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g))))) = _
    rw [hp_eq, map_add, hΓx0, hbr]

/-- Point-level contour bounds for `R z (C_r h)` on `Γ_ρ = {|z| = ρa}`: combines `burning_elim_eq`
with the scalar energy, `√r`-column, local scalar, frame local, reaction sampling, and Schur
inverse bounds. -/
theorem burnlow_contour_at (Pr : CoupledProfile) {ha : 0 < a} (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ρ P M : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (_ : 0 < P)
    {z : ℂ} (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzr : ‖z‖ = ρ * a)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hbr : ∀ g : 𝓗, Γ z (g - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g)) = frameB ha hz8 hz0 ν Pr.μ (Φ z g))
    {CW Csamp CE CrCol CrE CLE CLr CfrE Cfrr : ℝ}
    (hCW0 : 0 ≤ CW) (hW : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ CW)
    (hCsamp0 : 0 ≤ Csamp)
    (hsamp : ‖(((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
      ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))))‖ ≤ Csamp)
    (_ : 0 ≤ CE)
    (hΦE : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CE / Real.sqrt a)
    (hEΦE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CE)
    (hCrCol0 : 0 ≤ CrCol)
    (hΦr : ‖(Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CrCol)
    (hCrE0 : 0 ≤ CrE)
    (hEΦr : ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CrE)
    (hCLE0 : 0 ≤ CLE)
    (hlocE : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ CLE * ‖h‖)
    (hCLr0 : 0 ≤ CLr)
    (hlocr : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ CLr * ‖h‖)
    (_ : 0 ≤ CfrE)
    (hfrE : ∀ h : 𝓗,
      frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip P M,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤ CfrE * ‖h‖)
    (hCfrr0 : 0 ≤ Cfrr)
    (hfrr : ∀ h : 𝓗,
      frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) ∈ formDomain ha ∧
      ∀ x ∈ R10.obsStrip P M,
        ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤ Cfrr * ‖h‖)
    (h : 𝓗) :
    let U := R z (R10.burnSource ν Pr h)
    let Cp := 2 * CW * Csamp
    ‖U‖ ≤ (max (CE / Real.sqrt a + CrCol * Cp)
        ((4 + 2 / ρ) * (2 * (CE / Real.sqrt a) + CrCol * Cp))) * ‖h‖ ∧
    R10.pairFormDomain ha U ∧
    R10.stripSup ha P M U ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by
  intro U Cp
  have hU_mem : R10.pairFormDomain ha U := R10.pairFormDomain.of_ouDomain (HR.mem z hzR _)
  obtain ⟨hU1, hU2⟩ := burning_elim_eq Pr ha hν1 hν2 hν0 hz8 hz0 HΓ HΦ HR hzΓ hzΦ hzR hu hbr h
  set Y : 𝓗 := Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h) with hYdef
  set W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) with hWdef
  set p : 𝓗 := ((ν : ℂ)⁻¹) • W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y)) with hpdef
  have hν_norm : ‖(ν : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2
  have hνi_norm : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0,
      inv_le_comm₀ hν0 two_pos]
    linarith
  have hB_le : ∀ v : 𝓗, ‖frameB ha hz8 hz0 ν Pr.μ v‖ ≤ (4 + 2 / ρ) * ‖v‖ := fun v =>
    norm_frameB_le ha1 hν1 hν2 hμ0 hμ1 hρ0 (by linarith) hz8 hz0 hzr v
  have hp_norm : ‖p‖ ≤ Cp * ‖h‖ := by
    rw [hpdef, norm_smul]
    have h1 : ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))‖ ≤
        CW * (Csamp * ‖h‖) := by
      have h2 : ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))‖ ≤
          CW * ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y)‖ :=
        (W.le_opNorm (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))).trans
          (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
      have h3 : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y)‖ ≤ Csamp * ‖h‖ :=
        ((((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
          ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hsamp (norm_nonneg h))
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hCW0)
    calc ‖((ν : ℂ)⁻¹)‖ * ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameB ha hz8 hz0 ν Pr.μ Y))‖
        ≤ 2 * (CW * (Csamp * ‖h‖)) :=
          mul_le_mul hνi_norm h1 (norm_nonneg _) zero_le_two
      _ = Cp * ‖h‖ := by ring
  have hY_norm : ‖Y‖ ≤ CE / Real.sqrt a * ‖h‖ :=
    (((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hΦE (norm_nonneg h))
  have hΦrp_norm : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤ CrCol * Cp * ‖h‖ := by
    have h1 : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤ CrCol * ‖p‖ :=
      (((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hΦr (norm_nonneg p))
    calc _ ≤ CrCol * (Cp * ‖h‖) := h1.trans (mul_le_mul_of_nonneg_left hp_norm hCrCol0)
      _ = CrCol * Cp * ‖h‖ := by ring
  -- 1. Ambient `X²` norm
  have hamb : ‖U‖ ≤ (max (CE / Real.sqrt a + CrCol * Cp)
      ((4 + 2 / ρ) * (2 * (CE / Real.sqrt a) + CrCol * Cp))) * ‖h‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hu1 : ‖U.1‖ ≤ (CE / Real.sqrt a + CrCol * Cp) * ‖h‖ := by
        rw [hU1]
        calc ‖-Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖
            ≤ ‖-Y‖ + ‖(ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := norm_sub_le _ _
          _ = ‖Y‖ + ‖(ν : ℂ)‖ * ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := by
              rw [norm_neg, norm_smul]
          _ ≤ CE / Real.sqrt a * ‖h‖ + 1 * (CrCol * Cp * ‖h‖) :=
              add_le_add hY_norm (mul_le_mul hν_norm hΦrp_norm (norm_nonneg _) zero_le_one)
          _ = (CE / Real.sqrt a + CrCol * Cp) * ‖h‖ := by ring
      exact hu1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h))
    · have hu2 : ‖U.2‖ ≤ ((4 + 2 / ρ) * (2 * (CE / Real.sqrt a) + CrCol * Cp)) * ‖h‖ := by
        rw [hU2]
        have hBY : ‖frameB ha hz8 hz0 ν Pr.μ Y‖ ≤ (4 + 2 / ρ) * (CE / Real.sqrt a * ‖h‖) :=
          (hB_le Y).trans (mul_le_mul_of_nonneg_left hY_norm (by positivity))
        have hBp : ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤
            (4 + 2 / ρ) * (CrCol * Cp * ‖h‖) :=
          (hB_le _).trans (mul_le_mul_of_nonneg_left hΦrp_norm (by positivity))
        calc ‖((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y +
              frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
            ≤ ‖((ν : ℂ)⁻¹)‖ * ‖frameB ha hz8 hz0 ν Pr.μ Y‖ +
              ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
          _ ≤ 2 * ((4 + 2 / ρ) * (CE / Real.sqrt a * ‖h‖)) +
              (4 + 2 / ρ) * (CrCol * Cp * ‖h‖) :=
              add_le_add (mul_le_mul hνi_norm hBY (norm_nonneg _) zero_le_two) hBp
          _ = (4 + 2 / ρ) * (2 * (CE / Real.sqrt a) + CrCol * Cp) * ‖h‖ := by ring
      exact hu2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
  -- 2. Strip supremum on `obsStrip P M`
  have hsup : R10.stripSup ha P M U ≤ max (CLE + CLr * Cp) (2 * CfrE + Cfrr * Cp) * ‖h‖ := by
    have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hΦrp_mem : Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hBY_mem : frameB ha hz8 hz0 ν Pr.μ Y ∈ formDomain ha := (hfrE h).1
    have hBp_mem : frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha :=
      (hfrr p).1
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · have h1 : ouRep ha U.1 x = -ouRep ha Y x -
          (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x := by
        have hneg : -Y ∈ formDomain ha := by
          have := smul_mem_formDomain ha (-1 : ℂ) hY_mem; rwa [neg_one_smul] at this
        have hsm : (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
          smul_mem_formDomain ha (ν : ℂ) hΦrp_mem
        have hneg_sm : -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha := by
          have := smul_mem_formDomain ha (-1 : ℂ) hsm; rwa [neg_one_smul] at this
        have hadd : U.1 = -Y + -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) := by
          rw [hU1, sub_eq_add_neg]
        have hu1' : -Y + -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha := by
          rw [← hadd]; exact hU_mem.1
        rw [hadd, ouRep_add_of_mem ha hneg hneg_sm hu1' hx0]
        have he1 : ouRep ha (-Y) x = -ouRep ha Y x := by
          have := ouRep_smul_of_mem ha (-1 : ℂ) hY_mem (by rwa [neg_one_smul]) hx0
          simpa only [neg_one_smul, neg_one_mul] using this
        have he2 : ouRep ha (-((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x =
            -((ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x) := by
          have := ouRep_smul_of_mem ha (-(ν : ℂ)) hΦrp_mem
            (by rwa [neg_smul]) hx0
          simpa only [neg_smul, neg_mul] using this
        rw [he1, he2, sub_eq_add_neg]
      rw [h1]
      have hloc_p : ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ ≤ CLr * Cp * ‖h‖ := by
        calc _ ≤ CLr * ‖p‖ := hlocr p x hx
          _ ≤ CLr * (Cp * ‖h‖) := mul_le_mul_of_nonneg_left hp_norm hCLr0
          _ = CLr * Cp * ‖h‖ := by ring
      have hb1 : ‖-ouRep ha Y x -
          (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ ≤
          (CLE + CLr * Cp) * ‖h‖ := by
        calc _ ≤ ‖-ouRep ha Y x‖ +
              ‖(ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ := norm_sub_le _ _
          _ = ‖ouRep ha Y x‖ +
              ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ := by
              rw [norm_neg, norm_mul]
          _ ≤ CLE * ‖h‖ + 1 * (CLr * Cp * ‖h‖) :=
              add_le_add (hlocE h x hx) (mul_le_mul hν_norm hloc_p (norm_nonneg _) zero_le_one)
          _ = (CLE + CLr * Cp) * ‖h‖ := by ring
      exact hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h))
    · have h2 : ouRep ha U.2 x = ((ν : ℂ)⁻¹) * ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x +
          ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x := by
        have hsm : ((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y ∈ formDomain ha :=
          smul_mem_formDomain ha ((ν : ℂ)⁻¹) hBY_mem
        have hu2' : ((ν : ℂ)⁻¹) • frameB ha hz8 hz0 ν Pr.μ Y +
            frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha := by
          rw [← hU2]; exact hU_mem.2
        rw [hU2, ouRep_add_of_mem ha hsm hBp_mem hu2' hx0,
          ouRep_smul_of_mem ha ((ν : ℂ)⁻¹) hBY_mem hsm hx0]
      rw [h2]
      have hfr_p : ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ ≤
          Cfrr * Cp * ‖h‖ := by
        calc _ ≤ Cfrr * ‖p‖ := (hfrr p).2 x hx
          _ ≤ Cfrr * (Cp * ‖h‖) := mul_le_mul_of_nonneg_left hp_norm hCfrr0
          _ = Cfrr * Cp * ‖h‖ := by ring
      have hb2 : ‖((ν : ℂ)⁻¹) * ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x +
          ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ ≤
          (2 * CfrE + Cfrr * Cp) * ‖h‖ := by
        calc _ ≤ ‖((ν : ℂ)⁻¹)‖ * ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ Y) x‖ +
              ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul]
          _ ≤ 2 * (CfrE * ‖h‖) + Cfrr * Cp * ‖h‖ :=
              add_le_add (mul_le_mul hνi_norm ((hfrE h).2 x hx) (norm_nonneg _) zero_le_two) hfr_p
          _ = (2 * CfrE + Cfrr * Cp) * ‖h‖ := by ring
      exact hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
  -- 3. Weighted fuel energy `a^{-1/4} ‖√E U.1‖`
  have hE1 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by
    have hSE_U1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (CE + CrE * Cp) * ‖h‖ := by
      rw [hU1, map_sub, map_neg, map_smul]
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ≤ CE * ‖h‖ :=
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp
          ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hEΦE (norm_nonneg h))
      have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤
          CrE * Cp * ‖h‖ := by
        have h2a : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤ CrE * ‖p‖ :=
          ((((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp
            ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm p).trans
            (mul_le_mul_of_nonneg_right hEΦr (norm_nonneg p))
        calc _ ≤ CrE * (Cp * ‖h‖) := h2a.trans (mul_le_mul_of_nonneg_left hp_norm hCrE0)
          _ = CrE * Cp * ‖h‖ := by ring
      calc ‖-((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y) -
            (ν : ℂ) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
          ≤ ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ +
            ‖(ν : ℂ)‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := by
            refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_neg, norm_smul]
        _ ≤ CE * ‖h‖ + 1 * (CrE * Cp * ‖h‖) :=
            add_le_add h1 (mul_le_mul hν_norm h2 (norm_nonneg _) zero_le_one)
        _ = (CE + CrE * Cp) * ‖h‖ := by ring
    calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
        ≤ a ^ (-(1 / 4 : ℝ)) * ((CE + CrE * Cp) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hSE_U1 (Real.rpow_nonneg ha.le _)
      _ = a ^ (-(1 / 4 : ℝ)) * (CE + CrE * Cp) * ‖h‖ := by ring
  exact ⟨hamb, hU_mem, hsup, hE1⟩

end BurnElim

/-! ### Section 2: Contour commutation with `ouRep`, `√E`, `pinX`, and `Q_p` -/

section ContourComm

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Elementary graph bound on `ouDomain ha`: `formNormSq ha u ≤ ‖u‖² + ‖𝒜₁ u‖²`. -/
lemma formNormSq_le_norm_sq_add_ouGen_sq (ha : 0 < a) (u : ouDomain ha) :
    formNormSq ha (u : 𝓗) ≤ ‖(u : 𝓗)‖ ^ 2 + ‖ouGen ha u‖ ^ 2 := by
  have h1 : ∑' n : ℕ, ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 = ‖(u : 𝓗)‖ ^ 2 :=
    (norm_sq_eq_tsum_repr ha (u : 𝓗)).symm
  have h2 : ∑' n : ℕ, ‖((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n‖ ^ 2 = ‖ouGen ha u‖ ^ 2 :=
    (norm_sq_eq_tsum_repr ha (ouGen ha u)).symm
  have hs1 : Summable fun n : ℕ => ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 :=
    summable_repr_sq ha (u : 𝓗)
  have hs2 : Summable fun n : ℕ => ‖((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n‖ ^ 2 :=
    summable_repr_sq ha (ouGen ha u)
  have hsf : Summable fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖ ^ 2 :=
    mem_formDomain_of_ouDomain ha u
  rw [formNormSq, ← h1, ← h2, ← hs1.tsum_add hs2]
  refine hsf.tsum_le_tsum (fun n => ?_) (hs1.add hs2)
  rw [repr_ouGen ha u n, norm_neg, norm_mul, mul_pow]
  have hn : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
    have : (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hn]
  have hsq : 2 * a * n ≤ 1 + (2 * a * n) ^ 2 := by nlinarith [sq_nonneg (2 * a * n - 1)]
  nlinarith [sq_nonneg ‖((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n‖]

/-- For any fixed `w₀ ∈ nonEig 𝓛`, the `ouGen` norms of both components of `R w₀ g` are bounded
linearly in `‖g‖`. -/
lemma ouGen_coupled_bound (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {w₀ : ℂ} (hw₀ : w₀ ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : 𝓗 × 𝓗,
      ‖ouGen ha ⟨(R w₀ g).1, (Submodule.mem_prod.mp (HR.mem w₀ hw₀ g)).1⟩‖ ≤ C₁ * ‖g‖ ∧
      ‖ouGen ha ⟨(R w₀ g).2, (Submodule.mem_prod.mp (HR.mem w₀ hw₀ g)).2⟩‖ ≤ C₂ * ‖g‖ := by
  set Li : 𝓗 →L[ℂ] 𝓗 :=
    hermOp ha (((lamUnit hν1 hν2)⁻¹ : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
      lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) with hLidef
  set C₁ : ℝ := ‖Li‖ * ((‖w₀‖ + Vm.K + β.K) * ‖R w₀‖ + 1) with hC₁def
  set C₂ : ℝ := (‖w₀‖ + γ.K + ρ.K) * ‖R w₀‖ + 1 with hC₂def
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁def]; have := Vm.K0; have := β.K0; positivity
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂def]; have := γ.K0; have := ρ.K0; positivity
  refine ⟨C₁, C₂, hC₁0, hC₂0, fun g => ?_⟩
  have hmem := HR.mem w₀ hw₀ g
  have h1m : (R w₀ g).1 ∈ ouDomain ha := (Submodule.mem_prod.mp hmem).1
  have h2m : (R w₀ g).2 ∈ ouDomain ha := (Submodule.mem_prod.mp hmem).2
  have hright := HR.right w₀ hw₀ g
  have hf_eq : w₀ • (R w₀ g).1 -
      (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨(R w₀ g).1, h1m⟩ +
        (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2) = g.1 := by
    have := congrArg Prod.fst hright
    simpa only [Prod.fst_sub, Prod.smul_fst, coupledLin, LinearMap.coe_mk, AddHom.coe_mk,
      coupledOp, blockOp, Prod.fst_add, couplingOp_apply] using this
  have hs_eq : w₀ • (R w₀ g).2 -
      (ouGen ha ⟨(R w₀ g).2, h2m⟩ +
        ((γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 + (ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2)) = g.2 := by
    have := congrArg Prod.snd hright
    simpa only [Prod.snd_sub, Prod.smul_snd, coupledLin, LinearMap.coe_mk, AddHom.coe_mk,
      coupledOp, blockOp, Prod.snd_add, couplingOp_apply] using this
  have hRn : ‖R w₀ g‖ ≤ ‖R w₀‖ * ‖g‖ := (R w₀).le_opNorm g
  have hR1 : ‖(R w₀ g).1‖ ≤ ‖R w₀‖ * ‖g‖ := (norm_fst_le _).trans hRn
  have hR2 : ‖(R w₀ g).2‖ ≤ ‖R w₀‖ * ‖g‖ := (norm_snd_le _).trans hRn
  constructor
  · have hcommon : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨(R w₀ g).1, h1m⟩ =
        w₀ • (R w₀ g).1 - (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1 := by
      linear_combination (norm := module) (-1 : ℂ) • hf_eq
    have hL_ou : hermOp ha ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
        lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
        (ouGen ha ⟨(R w₀ g).1, h1m⟩) =
        w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 - (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1 := by
      have hc : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨(R w₀ g).1, h1m⟩ =
          hermOp ha ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
            (ouGen ha ⟨(R w₀ g).1, h1m⟩) + (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 := rfl
      linear_combination (norm := module) hcommon - hc
    have hou : ouGen ha ⟨(R w₀ g).1, h1m⟩ =
        Li (w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
          (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1) := by
      rw [← hL_ou, hLidef]
      apply (hermiteBasis ha).repr.injective
      rw [repr_hermOp, repr_hermOp]
      have hinv := congrArg
        (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 =>
          T ((hermiteBasis ha).repr (ouGen ha ⟨(R w₀ g).1, h1m⟩)))
        (Units.inv_mul (lamUnit hν1 hν2))
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using hinv.symm
    rw [hou]
    have harg : ‖w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
        (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1‖ ≤ ((‖w₀‖ + Vm.K + β.K) * ‖R w₀‖ + 1) * ‖g‖ := by
      have hVm : ‖(Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1‖ ≤ Vm.K * (‖R w₀‖ * ‖g‖) :=
        ((Vm.op : 𝓗 →L[ℂ] 𝓗).le_opNorm _).trans
          (mul_le_mul Vm.norm_op_le hR1 (norm_nonneg _) Vm.K0)
      have hβm : ‖(β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2‖ ≤ β.K * (‖R w₀‖ * ‖g‖) :=
        ((β.op : 𝓗 →L[ℂ] 𝓗).le_opNorm _).trans
          (mul_le_mul β.norm_op_le hR2 (norm_nonneg _) β.K0)
      have hw1 : ‖w₀ • (R w₀ g).1‖ ≤ ‖w₀‖ * (‖R w₀‖ * ‖g‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left hR1 (norm_nonneg w₀)
      have hg1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
      have htri : ‖w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
          (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1‖ ≤
          ‖w₀ • (R w₀ g).1‖ + ‖(Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1‖ +
            ‖(β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2‖ + ‖g.1‖ := by
        linarith [norm_sub_le (w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
            (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2) g.1,
          norm_sub_le (w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1)
            ((β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2),
          norm_sub_le (w₀ • (R w₀ g).1) ((Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1)]
      linarith
    calc ‖Li _‖ ≤ ‖Li‖ * ‖w₀ • (R w₀ g).1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
          (β.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.1‖ := Li.le_opNorm _
      _ ≤ ‖Li‖ * (((‖w₀‖ + Vm.K + β.K) * ‖R w₀‖ + 1) * ‖g‖) :=
          mul_le_mul_of_nonneg_left harg (norm_nonneg Li)
      _ = C₁ * ‖g‖ := by rw [hC₁def]; ring
  · have hou2 : ouGen ha ⟨(R w₀ g).2, h2m⟩ =
        w₀ • (R w₀ g).2 - (γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 - (ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.2 := by
      linear_combination (norm := module) (-1 : ℂ) • hs_eq
    rw [hou2]
    have hγm : ‖(γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1‖ ≤ γ.K * (‖R w₀‖ * ‖g‖) :=
      ((γ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm _).trans
        (mul_le_mul γ.norm_op_le hR1 (norm_nonneg _) γ.K0)
    have hρm : ‖(ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2‖ ≤ ρ.K * (‖R w₀‖ * ‖g‖) :=
      ((ρ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm _).trans
        (mul_le_mul ρ.norm_op_le hR2 (norm_nonneg _) ρ.K0)
    have hw2 : ‖w₀ • (R w₀ g).2‖ ≤ ‖w₀‖ * (‖R w₀‖ * ‖g‖) := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left hR2 (norm_nonneg w₀)
    have hg2 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le g
    have htri : ‖w₀ • (R w₀ g).2 - (γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
        (ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2 - g.2‖ ≤
        ‖w₀ • (R w₀ g).2‖ + ‖(γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1‖ +
          ‖(ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2‖ + ‖g.2‖ := by
      linarith [norm_sub_le (w₀ • (R w₀ g).2 - (γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1 -
          (ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2) g.2,
        norm_sub_le (w₀ • (R w₀ g).2 - (γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1)
          ((ρ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).2),
        norm_sub_le (w₀ • (R w₀ g).2) ((γ.op : 𝓗 →L[ℂ] 𝓗) (R w₀ g).1)]
    rw [hC₂def]; linarith

/-- Point evaluation `g ↦ ouRep ha (R w₀ g).1 x` as a continuous linear map `X² →L[ℂ] ℂ`. -/
noncomputable def resEvalFst (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {w₀ : ℂ} (hw₀ : w₀ ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {x : ℝ} (hx : 0 ≤ x) : 𝓗 × 𝓗 →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous
    { toFun := fun g => ouRep ha (R w₀ g).1 x
      map_add' := fun g₁ g₂ => by
        have h1 : (R w₀ g₁).1 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g₁)).1
        have h2 : (R w₀ g₂).1 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g₂)).1
        have h12 : (R w₀ (g₁ + g₂)).1 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (g₁ + g₂))).1
        have heq : (R w₀ (g₁ + g₂)).1 = (R w₀ g₁).1 + (R w₀ g₂).1 := by
          rw [map_add, Prod.fst_add]
        rw [heq] at h12 ⊢
        exact ouRep_add_of_mem ha h1 h2 h12 hx
      map_smul' := fun c g => by
        have h1 : (R w₀ g).1 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g)).1
        have hc1 : (R w₀ (c • g)).1 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (c • g))).1
        have heq : (R w₀ (c • g)).1 = c • (R w₀ g).1 := by
          rw [map_smul, Prod.smul_fst]
        rw [heq] at hc1 ⊢
        simpa only [RingHom.id_apply, smul_eq_mul] using ouRep_smul_of_mem ha c h1 hc1 hx }
    (2 * Real.sqrt 2 * (2 * ‖R w₀‖ +
      (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose) *
      Real.exp (a * (x + 1) ^ 2 / 4))
    (fun g => ?_)
  have hspec := (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose_spec.choose_spec
  set C₁ := (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose
  have hC₁0 : 0 ≤ C₁ := hspec.1
  have hmem := HR.mem w₀ hw₀ g
  have h1m : (R w₀ g).1 ∈ ouDomain ha := (Submodule.mem_prod.mp hmem).1
  have h1f : (R w₀ g).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, h1m⟩
  have hpt := norm_ouRep_le ha h1f hx
  have hR1 : ‖(R w₀ g).1‖ ≤ ‖R w₀‖ * ‖g‖ := (norm_fst_le _).trans ((R w₀).le_opNorm g)
  have hG1 : ‖ouGen ha ⟨(R w₀ g).1, h1m⟩‖ ≤ C₁ * ‖g‖ := (hspec.2.2 g).1
  have hsq : Real.sqrt (formNormSq ha (R w₀ g).1) ≤ (‖R w₀‖ + C₁) * ‖g‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    have hfs := formNormSq_le_norm_sq_add_ouGen_sq ha ⟨(R w₀ g).1, h1m⟩
    have ha2 : ‖(R w₀ g).1‖ ^ 2 ≤ (‖R w₀‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR1 2
    have hb2 : ‖ouGen ha ⟨(R w₀ g).1, h1m⟩‖ ^ 2 ≤ (C₁ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hG1 2
    nlinarith [mul_nonneg (norm_nonneg (R w₀)) hC₁0, sq_nonneg ‖g‖]
  calc ‖ouRep ha (R w₀ g).1 x‖
      ≤ 2 * Real.sqrt 2 * (‖(R w₀ g).1‖ + Real.sqrt (formNormSq ha (R w₀ g).1)) *
          Real.exp (a * (x + 1) ^ 2 / 4) := hpt
    _ ≤ 2 * Real.sqrt 2 * (‖R w₀‖ * ‖g‖ + (‖R w₀‖ + C₁) * ‖g‖) *
          Real.exp (a * (x + 1) ^ 2 / 4) := by gcongr
    _ = 2 * Real.sqrt 2 * (2 * ‖R w₀‖ + C₁) * Real.exp (a * (x + 1) ^ 2 / 4) * ‖g‖ := by ring

/-- Point evaluation `g ↦ ouRep ha (R w₀ g).2 x` as a continuous linear map `X² →L[ℂ] ℂ`. -/
noncomputable def resEvalSnd (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {w₀ : ℂ} (hw₀ : w₀ ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {x : ℝ} (hx : 0 ≤ x) : 𝓗 × 𝓗 →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous
    { toFun := fun g => ouRep ha (R w₀ g).2 x
      map_add' := fun g₁ g₂ => by
        have h1 : (R w₀ g₁).2 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g₁)).2
        have h2 : (R w₀ g₂).2 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g₂)).2
        have h12 : (R w₀ (g₁ + g₂)).2 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (g₁ + g₂))).2
        have heq : (R w₀ (g₁ + g₂)).2 = (R w₀ g₁).2 + (R w₀ g₂).2 := by
          rw [map_add, Prod.snd_add]
        rw [heq] at h12 ⊢
        exact ouRep_add_of_mem ha h1 h2 h12 hx
      map_smul' := fun c g => by
        have h1 : (R w₀ g).2 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ g)).2
        have hc1 : (R w₀ (c • g)).2 ∈ formDomain ha :=
          (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (c • g))).2
        have heq : (R w₀ (c • g)).2 = c • (R w₀ g).2 := by
          rw [map_smul, Prod.smul_snd]
        rw [heq] at hc1 ⊢
        simpa only [RingHom.id_apply, smul_eq_mul] using ouRep_smul_of_mem ha c h1 hc1 hx }
    (2 * Real.sqrt 2 * (2 * ‖R w₀‖ +
      (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose_spec.choose) *
      Real.exp (a * (x + 1) ^ 2 / 4))
    (fun g => ?_)
  have hspec := (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose_spec.choose_spec
  set C₂ := (ouGen_coupled_bound ha hν1 hν2 Vm β γ ρ HR hw₀).choose_spec.choose
  have hC₂0 : 0 ≤ C₂ := hspec.2.1
  have hmem := HR.mem w₀ hw₀ g
  have h2m : (R w₀ g).2 ∈ ouDomain ha := (Submodule.mem_prod.mp hmem).2
  have h2f : (R w₀ g).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, h2m⟩
  have hpt := norm_ouRep_le ha h2f hx
  have hR2 : ‖(R w₀ g).2‖ ≤ ‖R w₀‖ * ‖g‖ := (norm_snd_le _).trans ((R w₀).le_opNorm g)
  have hG2 : ‖ouGen ha ⟨(R w₀ g).2, h2m⟩‖ ≤ C₂ * ‖g‖ := (hspec.2.2 g).2
  have hsq : Real.sqrt (formNormSq ha (R w₀ g).2) ≤ (‖R w₀‖ + C₂) * ‖g‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    have hfs := formNormSq_le_norm_sq_add_ouGen_sq ha ⟨(R w₀ g).2, h2m⟩
    have ha2 : ‖(R w₀ g).2‖ ^ 2 ≤ (‖R w₀‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR2 2
    have hb2 : ‖ouGen ha ⟨(R w₀ g).2, h2m⟩‖ ^ 2 ≤ (C₂ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hG2 2
    nlinarith [mul_nonneg (norm_nonneg (R w₀)) hC₂0, sq_nonneg ‖g‖]
  calc ‖ouRep ha (R w₀ g).2 x‖
      ≤ 2 * Real.sqrt 2 * (‖(R w₀ g).2‖ + Real.sqrt (formNormSq ha (R w₀ g).2)) *
          Real.exp (a * (x + 1) ^ 2 / 4) := hpt
    _ ≤ 2 * Real.sqrt 2 * (‖R w₀‖ * ‖g‖ + (‖R w₀‖ + C₂) * ‖g‖) *
          Real.exp (a * (x + 1) ^ 2 / 4) := by gcongr
    _ = 2 * Real.sqrt 2 * (2 * ‖R w₀‖ + C₂) * Real.exp (a * (x + 1) ^ 2 / 4) * ‖g‖ := by ring

/-- Commutation of `ouRep` (first component) with the Cauchy transform `cauchyRes R 0 r z`. -/
theorem ouRep_cauchyRes_fst (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {r : ℝ} (hr : 0 < r)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    ouRep ha (cauchyRes R 0 r z g).1 x =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R w g).1 x := by
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hw; rw [mem_ball] at hz; linarith
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) :=
    hS (circleMap_mem_sphere 0 hr.le 0)
  set w₀ : ℂ := circleMap (0 : ℂ) r 0
  set ev : 𝓗 × 𝓗 →L[ℂ] ℂ := resEvalFst ha hν1 hν2 Vm β γ ρ HR hw₀ hx with hevdef
  have hfac := cInt_factor HR hr.le hw₀ hS hRc hφ
  set M : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
    (∮ w in C(0, r), (w - z)⁻¹) • (1 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) +
      cInt R (fun w => (w - z)⁻¹ * (w₀ - w)) 0 r with hMdef
  have hsq_eq : cauchyRes R 0 r z g = (2 * π * I : ℂ)⁻¹ • R w₀ (M g) := by
    rw [cauchyRes_eq, smul_apply, hfac]; rfl
  have hRmem : (R w₀ (M g)).1 ∈ formDomain ha :=
    (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (M g))).1
  have hsm_mem : ((2 * π * I : ℂ)⁻¹ • R w₀ (M g)).1 ∈ formDomain ha := by
    rw [Prod.smul_fst]; exact smul_mem_formDomain ha _ hRmem
  rw [hsq_eq, Prod.smul_fst, ouRep_smul_of_mem ha _ hRmem (by simpa only [Prod.smul_fst] using hsm_mem) hx]
  congr 1
  change ev (M g) = _
  have hi2 : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w) 0 r :=
    cInt_integrable hr.le hRc (hφ.mul (continuousOn_const.sub continuousOn_id))
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hi2g : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w g) 0 r :=
    ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg).circleIntegrable hr.le
  have hi1c : CircleIntegrable (fun w => (w - z)⁻¹ * ev g) 0 r :=
    (hφ.mul continuousOn_const).circleIntegrable hr.le
  have hi2c : CircleIntegrable (fun w => ev (((w - z)⁻¹ * (w₀ - w)) • R w g)) 0 r :=
    (ev.continuous.comp_continuousOn
      ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg)).circleIntegrable hr.le
  have hMg : M g = (∮ w in C(0, r), (w - z)⁻¹) • g +
      ∮ w in C(0, r), ((w - z)⁻¹ * (w₀ - w)) • R w g := by
    rw [hMdef, add_apply, smul_apply, one_apply_eq_self, cInt_apply hi2 g]
  have hmul1 : (∮ w in C(0, r), (w - z)⁻¹) * ev g = ∮ w in C(0, r), (w - z)⁻¹ * ev g := by
    simpa only [smul_eq_mul] using (circleIntegral.integral_smul_const (ev g) (f := fun w => (w - z)⁻¹) (c := (0 : ℂ)) (R := r)).symm
  rw [hMg, map_add, map_smul, smul_eq_mul, ← clm_circleIntegral ev hi2g,
    hmul1, ← circleIntegral.integral_add hi1c hi2c]
  refine circleIntegral.integral_congr hr.le fun w hw => ?_
  have hwf := HR.factor hw₀ (hS hw)
  have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
    have h1 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) hwf
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hev_w : ouRep ha (R w g).1 x = ev g + (w₀ - w) * ev (R w g) := by
    conv_lhs => rw [heq]
    change ev (g + (w₀ - w) • R w g) = _
    rw [map_add, map_smul, smul_eq_mul]
  rw [hev_w, map_smul, smul_eq_mul]
  ring

/-- Commutation of `ouRep` (second component) with the Cauchy transform `cauchyRes R 0 r z`. -/
theorem ouRep_cauchyRes_snd (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {r : ℝ} (hr : 0 < r)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    ouRep ha (cauchyRes R 0 r z g).2 x =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R w g).2 x := by
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hw; rw [mem_ball] at hz; linarith
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) :=
    hS (circleMap_mem_sphere 0 hr.le 0)
  set w₀ : ℂ := circleMap (0 : ℂ) r 0
  set ev : 𝓗 × 𝓗 →L[ℂ] ℂ := resEvalSnd ha hν1 hν2 Vm β γ ρ HR hw₀ hx with hevdef
  have hfac := cInt_factor HR hr.le hw₀ hS hRc hφ
  set M : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
    (∮ w in C(0, r), (w - z)⁻¹) • (1 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) +
      cInt R (fun w => (w - z)⁻¹ * (w₀ - w)) 0 r with hMdef
  have hsq_eq : cauchyRes R 0 r z g = (2 * π * I : ℂ)⁻¹ • R w₀ (M g) := by
    rw [cauchyRes_eq, smul_apply, hfac]; rfl
  have hRmem : (R w₀ (M g)).2 ∈ formDomain ha :=
    (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (M g))).2
  have hsm_mem : ((2 * π * I : ℂ)⁻¹ • R w₀ (M g)).2 ∈ formDomain ha := by
    rw [Prod.smul_snd]; exact smul_mem_formDomain ha _ hRmem
  rw [hsq_eq, Prod.smul_snd, ouRep_smul_of_mem ha _ hRmem (by simpa only [Prod.smul_snd] using hsm_mem) hx]
  congr 1
  change ev (M g) = _
  have hi2 : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w) 0 r :=
    cInt_integrable hr.le hRc (hφ.mul (continuousOn_const.sub continuousOn_id))
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hi2g : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w g) 0 r :=
    ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg).circleIntegrable hr.le
  have hi1c : CircleIntegrable (fun w => (w - z)⁻¹ * ev g) 0 r :=
    (hφ.mul continuousOn_const).circleIntegrable hr.le
  have hi2c : CircleIntegrable (fun w => ev (((w - z)⁻¹ * (w₀ - w)) • R w g)) 0 r :=
    (ev.continuous.comp_continuousOn
      ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg)).circleIntegrable hr.le
  have hMg : M g = (∮ w in C(0, r), (w - z)⁻¹) • g +
      ∮ w in C(0, r), ((w - z)⁻¹ * (w₀ - w)) • R w g := by
    rw [hMdef, add_apply, smul_apply, one_apply_eq_self, cInt_apply hi2 g]
  have hmul1 : (∮ w in C(0, r), (w - z)⁻¹) * ev g = ∮ w in C(0, r), (w - z)⁻¹ * ev g := by
    simpa only [smul_eq_mul] using (circleIntegral.integral_smul_const (ev g) (f := fun w => (w - z)⁻¹) (c := (0 : ℂ)) (R := r)).symm
  rw [hMg, map_add, map_smul, smul_eq_mul, ← clm_circleIntegral ev hi2g,
    hmul1, ← circleIntegral.integral_add hi1c hi2c]
  refine circleIntegral.integral_congr hr.le fun w hw => ?_
  have hwf := HR.factor hw₀ (hS hw)
  have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
    have h1 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) hwf
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hev_w : ouRep ha (R w g).2 x = ev g + (w₀ - w) * ev (R w g) := by
    conv_lhs => rw [heq]
    change ev (g + (w₀ - w) • R w g) = _
    rw [map_add, map_smul, smul_eq_mul]
  rw [hev_w, map_smul, smul_eq_mul]
  ring

/-- `cauchyRes R 0 r 0 = -redInv R r`. -/
lemma cauchyRes_zero_eq_neg_redInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℂ → E →L[ℂ] E) (r : ℝ) :
    cauchyRes R 0 r 0 = -redInv R r := by
  unfold cauchyRes redInv cInt
  simp only [sub_zero, neg_neg]

/-- Norm bound for a Cauchy integral on the half-disc `|z| ≤ r / 2`:
`‖(2πi)⁻¹ • ∮_{C(0, r)} (w - z)⁻¹ • f(w) dw‖ ≤ 2 * B` whenever `‖f(w)‖ ≤ B` on `|w| = r`. -/
lemma cauchy_halfDisc_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r B : ℝ} (hr : 0 < r) (_ : 0 ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r / 2)
    {f : ℂ → F} (hf : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ B) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • f w‖ ≤ 2 * B := by
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖(w - z)⁻¹ • f w‖ ≤ (2 / r) * B := by
    intro w hw
    have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    have hsub : r / 2 ≤ ‖w - z‖ := by
      have h1 := norm_sub_norm_le w z
      linarith
    have hinv : ‖(w - z)⁻¹‖ ≤ 2 / r := by
      rw [norm_inv]
      have hr2 : 0 < r / 2 := by positivity
      calc ‖w - z‖⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ hr2 hsub
        _ = 2 / r := by field_simp
    rw [norm_smul]
    exact mul_le_mul hinv (hf w hw) (norm_nonneg _) (by positivity)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hbd
  calc (2 * π)⁻¹ * ‖∮ w in C(0, r), (w - z)⁻¹ • f w‖
      ≤ (2 * π)⁻¹ * (2 * π * r * ((2 / r) * B)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * B := by field_simp [Real.pi_pos.ne', hr.ne']

/-- Scalar complex specialization of `cauchy_halfDisc_norm_le`. -/
lemma cauchy_halfDisc_norm_le_complex {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {z : ℂ}
    (hz : ‖z‖ ≤ r / 2) {f : ℂ → ℂ} (hf : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ B) :
    ‖(2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * f w‖ ≤ 2 * B :=
  cauchy_halfDisc_norm_le hr hB hz hf

/-- **Half-disc contour transfer of all four norms (`X²`, `stripSup`, `√E`, `pinX`)**:
if `R w g` obeys bounds `B_amb`, `B_sup`, `B_E`, `B_pin` uniformly on `sphere 0 r`, then for every
`z ∈ closedBall 0 (r / 2)`, `cauchyRes R 0 r z g` lies in `pairFormDomain ha` and obeys the same
four bounds with factor `2`. -/
theorem cauchyRes_halfDisc_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {g : 𝓗 × 𝓗} {B_amb B_sup B_E B_pin : ℝ}
    (hBamb0 : 0 ≤ B_amb) (hBsup0 : 0 ≤ B_sup) (hBE0 : 0 ≤ B_E) (hBpin0 : 0 ≤ B_pin)
    (hamb : ∀ w ∈ sphere (0 : ℂ) r, ‖R w g‖ ≤ B_amb)
    (hsup : ∀ w ∈ sphere (0 : ℂ) r, R10.stripSup ha P M (R w g) ≤ B_sup)
    (hE : ∀ w ∈ sphere (0 : ℂ) r, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w g).1‖ ≤ B_E)
    (hpin : ∀ w ∈ sphere (0 : ℂ) r, ‖R10.pinX ha ω P w' (R w g)‖ ≤ B_pin)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (r / 2)) :
    ‖cauchyRes R 0 r z g‖ ≤ 2 * B_amb ∧
    R10.pairFormDomain ha (cauchyRes R 0 r z g) ∧
    R10.stripSup ha P M (cauchyRes R 0 r z g) ≤ 2 * B_sup ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 r z g).1‖ ≤ 2 * B_E ∧
    R10.y0Norm ha Pr P M (cauchyRes R 0 r z g) ≤ 2 * (B_sup + B_E) ∧
    ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ 2 * B_pin := by
  rw [mem_closedBall_zero_iff] at hz
  have hz_ball : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere_zero_iff_norm] at hw; linarith
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hiR : CircleIntegrable (fun w => (w - z)⁻¹ • R w) 0 r := cInt_integrable hr.le hRc hφ
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hiRg : CircleIntegrable (fun w => (w - z)⁻¹ • R w g) 0 r :=
    (hφ.smul hRg).circleIntegrable hr.le
  have hdom : R10.pairFormDomain ha (cauchyRes R 0 r z g) :=
    R10.pairFormDomain.of_ouDomain (cauchyRes_T HR hr hS hRc (mem_ball.mp hz_ball) g).1
  have hSq_int : cauchyRes R 0 r z g =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • R w g := by
    rw [cauchyRes_eq, smul_apply, cInt_apply hiR g]
  -- 1. Ambient norm
  have h1 : ‖cauchyRes R 0 r z g‖ ≤ 2 * B_amb := by
    rw [hSq_int]
    exact cauchy_halfDisc_norm_le hr hBamb0 hz hamb
  -- 2. Strip supremum
  have h2 : R10.stripSup ha P M (cauchyRes R 0 r z g) ≤ 2 * B_sup := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · rw [ouRep_cauchyRes_fst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc
        hz_ball hx0 g]
      exact cauchy_halfDisc_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_fst_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)) hx).trans (hsup w hw)
    · rw [ouRep_cauchyRes_snd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc
        hz_ball hx0 g]
      exact cauchy_halfDisc_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_snd_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)) hx).trans (hsup w hw)
  -- 3. Weighted fuel energy `a^{-1/4} ‖√E (·).1‖`
  have h3 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 r z g).1‖ ≤ 2 * B_E := by
    set L : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗)) with hLdef
    have hL_norm : ∀ U : 𝓗 × 𝓗, ‖L U‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ := by
      intro U
      rw [hLdef, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    rw [← hL_norm, hSq_int, map_smul, ← clm_circleIntegral L hiRg]
    have hcongr : (∮ w in C(0, r), L ((w - z)⁻¹ • R w g)) =
        ∮ w in C(0, r), (w - z)⁻¹ • L (R w g) :=
      circleIntegral.integral_congr hr.le fun w _ => map_smul L _ _
    rw [hcongr]
    exact cauchy_halfDisc_norm_le hr hBE0 hz fun w hw => by rw [hL_norm]; exact hE w hw
  -- 4. Pin functional
  have h4 : ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ 2 * B_pin := by
    set Lpin := R10.pinCLM a ω P w' hP0 hω hωs
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hSq_int, map_smul, ← clm_circleIntegral Lpin hiRg]
    have hcongr : (∮ w in C(0, r), Lpin ((w - z)⁻¹ • R w g)) =
        ∮ w in C(0, r), (w - z)⁻¹ • Lpin (R w g) :=
      circleIntegral.integral_congr hr.le fun w _ => map_smul Lpin _ _
    rw [hcongr]
    exact cauchy_halfDisc_norm_le hr hBpin0 hz fun w hw => by
      have hwm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
      rw [← R10.pinX_eq_pinCLM hP0 hω hωs hwm]
      exact hpin w hw
  have hy0 : R10.y0Norm ha Pr P M (cauchyRes R 0 r z g) ≤ 2 * (B_sup + B_E) := by
    unfold R10.y0Norm; linarith
  exact ⟨h1, hdom, h2, h3, hy0, h4⟩

set_option maxHeartbeats 1000000 in
/-- **Half-disc contour transfer for the pinned projection `Q_p` and `ℓ`** (reused in `prelowv4:theorem`):
if `Q_p (R w g)` and `ℓ (R w g)` are bounded on `sphere 0 r`, then `Q_p (cauchyRes R 0 r z g)` and
`ℓ (cauchyRes R 0 r z g)` obey the same bounds with factor `2` on `closedBall 0 (r / 2)`. -/
theorem cauchyRes_pinProj_halfDisc_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {Fa : 𝓗 × 𝓗} (hFa : R10.pairFormDomain ha Fa)
    {g : 𝓗 × 𝓗} {B_sup B_E B_pin : ℝ}
    (hBsup0 : 0 ≤ B_sup) (hBE0 : 0 ≤ B_E) (hBpin0 : 0 ≤ B_pin)
    (hsup : ∀ w ∈ sphere (0 : ℂ) r, R10.stripSup ha P M (R10.pinProj ha ω P w' Fa (R w g)) ≤ B_sup)
    (hE : ∀ w ∈ sphere (0 : ℂ) r,
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1‖ ≤ B_E)
    (hpin : ∀ w ∈ sphere (0 : ℂ) r, ‖R10.pinX ha ω P w' (R w g)‖ ≤ B_pin)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (r / 2)) :
    R10.pairFormDomain ha (cauchyRes R 0 r z g) ∧
    R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤ 2 * (B_sup + B_E) ∧
    ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ 2 * B_pin := by
  rw [mem_closedBall_zero_iff] at hz
  have hz_ball : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere_zero_iff_norm] at hw; linarith
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hiR : CircleIntegrable (fun w => (w - z)⁻¹ • R w) 0 r := cInt_integrable hr.le hRc hφ
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hiRg : CircleIntegrable (fun w => (w - z)⁻¹ • R w g) 0 r :=
    (hφ.smul hRg).circleIntegrable hr.le
  have hdom : R10.pairFormDomain ha (cauchyRes R 0 r z g) :=
    R10.pairFormDomain.of_ouDomain (cauchyRes_T HR hr hS hRc (mem_ball.mp hz_ball) g).1
  have hSq_int : cauchyRes R 0 r z g =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • R w g := by
    rw [cauchyRes_eq, smul_apply, cInt_apply hiR g]
  set Lpin := R10.pinCLM a ω P w' hP0 hω hωs
  have hpin_int : R10.pinX ha ω P w' (cauchyRes R 0 r z g) =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) := by
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hSq_int, map_smul, ← clm_circleIntegral Lpin hiRg,
      smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hr.le fun w hw => ?_
    have hwm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
    rw [map_smul, smul_eq_mul, ← R10.pinX_eq_pinCLM hP0 hω hωs hwm]
  have hpin_bd : ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ 2 * B_pin := by
    rw [hpin_int]; exact cauchy_halfDisc_norm_le_complex hr hBpin0 hz hpin
  -- `stripSup` of `Q_p (cauchyRes R 0 r z g)`
  have hQp_sup : R10.stripSup ha P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤ 2 * B_sup := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have hQp_dom : ∀ {U : 𝓗 × 𝓗}, R10.pairFormDomain ha U →
        R10.pairFormDomain ha (R10.pinProj ha ω P w' Fa U) := fun hU =>
      hU.sub (hFa.smul _)
    have hQp_fst : ∀ {U : 𝓗 × 𝓗} (hU : R10.pairFormDomain ha U),
        ouRep ha (R10.pinProj ha ω P w' Fa U).1 x =
          ouRep ha U.1 x - R10.pinX ha ω P w' U * ouRep ha Fa.1 x := by
      intro U hU
      have hsm : (R10.pinX ha ω P w' U • Fa).1 ∈ formDomain ha := (hFa.smul _).1
      have hneg : -((R10.pinX ha ω P w' U • Fa).1) ∈ formDomain ha := by
        have := smul_mem_formDomain ha (-1 : ℂ) hsm; rwa [neg_one_smul] at this
      have hq : (R10.pinProj ha ω P w' Fa U).1 = U.1 + -((R10.pinX ha ω P w' U • Fa).1) := by
        unfold R10.pinProj; rw [Prod.fst_sub, sub_eq_add_neg]
      have hqd : U.1 + -((R10.pinX ha ω P w' U • Fa).1) ∈ formDomain ha := by
        rw [← hq]; exact (hQp_dom hU).1
      rw [hq, ouRep_add_of_mem ha hU.1 hneg hqd hx0]
      have he : ouRep ha (-((R10.pinX ha ω P w' U • Fa).1)) x =
          -(R10.pinX ha ω P w' U * ouRep ha Fa.1 x) := by
        rw [Prod.smul_fst]
        have := ouRep_smul_of_mem ha (-(R10.pinX ha ω P w' U)) hFa.1
          (by simpa only [neg_smul, Prod.smul_fst] using hneg) hx0
        simpa only [neg_smul, neg_mul] using this
      rw [he, sub_eq_add_neg]
    have hQp_snd : ∀ {U : 𝓗 × 𝓗} (hU : R10.pairFormDomain ha U),
        ouRep ha (R10.pinProj ha ω P w' Fa U).2 x =
          ouRep ha U.2 x - R10.pinX ha ω P w' U * ouRep ha Fa.2 x := by
      intro U hU
      have hsm : (R10.pinX ha ω P w' U • Fa).2 ∈ formDomain ha := (hFa.smul _).2
      have hneg : -((R10.pinX ha ω P w' U • Fa).2) ∈ formDomain ha := by
        have := smul_mem_formDomain ha (-1 : ℂ) hsm; rwa [neg_one_smul] at this
      have hq : (R10.pinProj ha ω P w' Fa U).2 = U.2 + -((R10.pinX ha ω P w' U • Fa).2) := by
        unfold R10.pinProj; rw [Prod.snd_sub, sub_eq_add_neg]
      have hqd : U.2 + -((R10.pinX ha ω P w' U • Fa).2) ∈ formDomain ha := by
        rw [← hq]; exact (hQp_dom hU).2
      rw [hq, ouRep_add_of_mem ha hU.2 hneg hqd hx0]
      have he : ouRep ha (-((R10.pinX ha ω P w' U • Fa).2)) x =
          -(R10.pinX ha ω P w' U * ouRep ha Fa.2 x) := by
        rw [Prod.smul_snd]
        have := ouRep_smul_of_mem ha (-(R10.pinX ha ω P w' U)) hFa.2
          (by simpa only [neg_smul, Prod.smul_snd] using hneg) hx0
        simpa only [neg_smul, neg_mul] using this
      rw [he, sub_eq_add_neg]
    have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
      hS (circleMap_mem_sphere 0 hr.le 0)
    set w₀ : ℂ := circleMap (0 : ℂ) r 0
    have hcont_pin : ContinuousOn (fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) (sphere (0 : ℂ) r) := by
      refine (hφ.mul (Lpin.continuous.comp_continuousOn hRg)).congr fun w hw => ?_
      have hwm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [← R10.pinX_eq_pinCLM hP0 hω hωs hwm]
    have hi_pin : CircleIntegrable (fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.1 x) 0 r :=
      (hcont_pin.mul continuousOn_const).circleIntegrable hr.le
    have hi_pin2 : CircleIntegrable (fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.2 x) 0 r :=
      (hcont_pin.mul continuousOn_const).circleIntegrable hr.le
    constructor
    · have hi_f1 : CircleIntegrable (fun w => (w - z)⁻¹ * ouRep ha (R w g).1 x) 0 r := by
        set ev := resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
        have hc : ContinuousOn (fun w => ouRep ha (R w g).1 x) (sphere (0 : ℂ) r) := by
          have hc0 : ContinuousOn (fun w : ℂ => ev g + (w₀ - w) * ev (R w g)) (sphere (0 : ℂ) r) :=
            continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul
              (ev.continuous.comp_continuousOn hRg))
          refine hc0.congr fun w hw => ?_
          have hwf := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) (HR.factor hw₀ (hS hw))
          have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
            simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using hwf
          conv_lhs => rw [heq]
          change ev (g + (w₀ - w) • R w g) = _
          rw [map_add, map_smul, smul_eq_mul]
        exact (hφ.mul hc).circleIntegrable hr.le
      have hmul_p1 : (∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) * ouRep ha Fa.1 x =
          ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.1 x := by
        simpa only [smul_eq_mul] using
          (circleIntegral.integral_smul_const (ouRep ha Fa.1 x)
            (f := fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) (c := (0 : ℂ)) (R := r)).symm
      rw [hQp_fst hdom, ouRep_cauchyRes_fst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS
        hRc hz_ball hx0 g, hpin_int,
        show ((2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) *
            ouRep ha Fa.1 x =
          (2 * π * I : ℂ)⁻¹ * ((∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) *
            ouRep ha Fa.1 x) by ring,
        ← mul_sub, hmul_p1, ← circleIntegral.integral_sub hi_f1 hi_pin]
      have hcongr : (∮ w in C(0, r), ((w - z)⁻¹ * ouRep ha (R w g).1 x -
          (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.1 x)) =
          ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R10.pinProj ha ω P w' Fa (R w g)).1 x := by
        refine circleIntegral.integral_congr hr.le fun w hw => ?_
        rw [hQp_fst (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g))]; ring
      rw [hcongr]
      exact cauchy_halfDisc_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_fst_le_stripSup hP0
          (hQp_dom (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g))) hx).trans (hsup w hw)
    · have hi_f2 : CircleIntegrable (fun w => (w - z)⁻¹ * ouRep ha (R w g).2 x) 0 r := by
        set ev := resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
        have hc : ContinuousOn (fun w => ouRep ha (R w g).2 x) (sphere (0 : ℂ) r) := by
          have hc0 : ContinuousOn (fun w : ℂ => ev g + (w₀ - w) * ev (R w g)) (sphere (0 : ℂ) r) :=
            continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul
              (ev.continuous.comp_continuousOn hRg))
          refine hc0.congr fun w hw => ?_
          have hwf := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) (HR.factor hw₀ (hS hw))
          have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
            simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using hwf
          conv_lhs => rw [heq]
          change ev (g + (w₀ - w) • R w g) = _
          rw [map_add, map_smul, smul_eq_mul]
        exact (hφ.mul hc).circleIntegrable hr.le
      have hmul_p2 : (∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) * ouRep ha Fa.2 x =
          ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.2 x := by
        simpa only [smul_eq_mul] using
          (circleIntegral.integral_smul_const (ouRep ha Fa.2 x)
            (f := fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) (c := (0 : ℂ)) (R := r)).symm
      rw [hQp_snd hdom, ouRep_cauchyRes_snd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS
        hRc hz_ball hx0 g, hpin_int,
        show ((2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) *
            ouRep ha Fa.2 x =
          (2 * π * I : ℂ)⁻¹ * ((∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) *
            ouRep ha Fa.2 x) by ring,
        ← mul_sub, hmul_p2, ← circleIntegral.integral_sub hi_f2 hi_pin2]
      have hcongr : (∮ w in C(0, r), ((w - z)⁻¹ * ouRep ha (R w g).2 x -
          (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.2 x)) =
          ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R10.pinProj ha ω P w' Fa (R w g)).2 x := by
        refine circleIntegral.integral_congr hr.le fun w hw => ?_
        rw [hQp_snd (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g))]; ring
      rw [hcongr]
      exact cauchy_halfDisc_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_snd_le_stripSup hP0
          (hQp_dom (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g))) hx).trans (hsup w hw)
  -- Weighted fuel energy of `Q_p (cauchyRes R 0 r z g)`
  have hQp_E : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1‖ ≤ 2 * B_E := by
    set Qclm : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
      ContinuousLinearMap.id ℂ (𝓗 × 𝓗) - Lpin.smulRight Fa with hQclm
    set L : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((ContinuousLinearMap.fst ℂ 𝓗 𝓗).comp Qclm)) with hLdef
    have hQ_eq : ∀ {U : 𝓗 × 𝓗}, U.2 ∈ formDomain ha → Qclm U = R10.pinProj ha ω P w' Fa U := by
      intro U hU2
      rw [hQclm, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, ← R10.pinX_eq_pinCLM hP0 hω hωs hU2]
      rfl
    have hL_norm : ∀ {U : 𝓗 × 𝓗}, U.2 ∈ formDomain ha →
        ‖L U‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa U).1‖ := by
      intro U hU2
      rw [hLdef, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hQ_eq hU2, ContinuousLinearMap.coe_fst', norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    rw [← hL_norm hdom.2, hSq_int, map_smul, ← clm_circleIntegral L hiRg]
    have hcongr : (∮ w in C(0, r), L ((w - z)⁻¹ • R w g)) =
        ∮ w in C(0, r), (w - z)⁻¹ • L (R w g) :=
      circleIntegral.integral_congr hr.le fun w _ => map_smul L _ _
    rw [hcongr]
    exact cauchy_halfDisc_norm_le hr hBE0 hz fun w hw => by
      rw [hL_norm (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2]
      exact hE w hw
  refine ⟨hdom, ?_, hpin_bd⟩
  unfold R10.y0Norm; linarith

end ContourComm

/-! ### Section 3: Reference column `F_a` in `pairFormDomain` and `Y₀` -/

section RefColY0

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: integrability of `(1 + x)^4 * ouW a x` on `Ioi 0` for `a ≥ 1`. -/
private lemma integrableOn_poly4_ouW {a : ℝ} (ha1 : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * ouW a x) (Ioi 0) := by
  have hMi := integrableOn_poly4_gw
  refine hMi.mono'
    (((continuous_const.add continuous_id).pow 4).mul (continuous_ouW a)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (ouW_pos a x).le)]
  have hgw : ouW a x ≤ gw 1 x := by
    unfold ouW gw
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  exact mul_le_mul_of_nonneg_left hgw (pow_nonneg (by linarith) 4)

/-- Helper: `MemLp` from a continuous-on-`[0, ∞)` function bounded by `C (1 + x)^2` on `(0, ∞)`
for `a ≥ 1`. -/
private lemma memLp_of_poly2_bound {a C : ℝ} (ha1 : 1 ≤ a) (_ : 0 ≤ C) {g : ℝ → ℂ}
    (hc : ContinuousOn g (Ici 0)) (hb : ∀ x, 0 < x → ‖g x‖ ≤ C * (1 + x) ^ 2) :
    MemLp g 2 (ouMeasure a) := by
  have hmeas : AEStronglyMeasurable g (ouMeasure a) :=
    ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (ouW_pos a _).le]
  have hdom := (integrableOn_poly4_ouW ha1).const_mul (C ^ 2)
  refine hdom.mono'
    ((((hc.norm.pow 2).mono Ioi_subset_Ici_self).mul
      (continuous_ouW a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
  have hsq : ‖g x‖ ^ 2 ≤ C ^ 2 * (1 + x) ^ 4 := by
    calc ‖g x‖ ^ 2 ≤ (C * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb x hx0) 2
      _ = C ^ 2 * (1 + x) ^ 4 := by ring
  calc ‖g x‖ ^ 2 * ouW a x ≤ (C ^ 2 * (1 + x) ^ 4) * ouW a x :=
        mul_le_mul_of_nonneg_right hsq (ouW_pos a x).le
    _ = C ^ 2 * ((1 + x) ^ 4 * ouW a x) := by ring

/-- Helper: `MemLp` for a continuous derivative `d` on `[0, ∞)` when `x * d(x)` has integrable
squared norm against `gw a x` on `(0, ∞)`. -/
private lemma memLp_of_deriv_x_integrable {a : ℝ} (ha : 0 < a) {d : ℝ → ℝ}
    (hc : ContinuousOn d (Ici 0))
    (hxd : IntegrableOn (fun x => (x * d x) ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x => (d x : ℂ)) 2 (ouMeasure a) := by
  have hcC : ContinuousOn (fun x => (d x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hc
  have hmeas : AEStronglyMeasurable (fun x => (d x : ℂ)) (ouMeasure a) :=
    ((hcC.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (ouW_pos a _).le]
  -- Bound `|d x| ≤ B` on `[0, 1]` by compactness
  obtain ⟨B, hB⟩ : ∃ B ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |d x| ≤ B := by
    have hcomp : IsCompact ((fun x => |d x|) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn
        (continuous_abs.comp_continuousOn (hc.mono fun x hx => hx.1))
    obtain ⟨B₀, hB₀⟩ := hcomp.bddAbove
    refine ⟨max B₀ 0, le_max_right _ _, fun x hx => (hB₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  have hgw_eq : ∀ x, gw a x = ouW a x := fun x => by unfold gw ouW; congr 1; ring
  have hdom : IntegrableOn (fun x => B ^ 2 * ouW a x + (x * d x) ^ 2 * gw a x) (Ioi 0) :=
    ((integrableOn_gw ha).congr_fun (fun x _ => hgw_eq x) measurableSet_Ioi).const_mul (B ^ 2) |>.add hxd
  refine hdom.mono'
    ((((hcC.norm.pow 2).mono Ioi_subset_Ici_self).mul
      (continuous_ouW a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
  by_cases hx1 : x ≤ 1
  · have hdB : d x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB.2 x ⟨hx0.le, hx1⟩) 2
    have h1 : d x ^ 2 * ouW a x ≤ B ^ 2 * ouW a x :=
      mul_le_mul_of_nonneg_right hdB (ouW_pos a x).le
    have h2 : 0 ≤ (x * d x) ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (gw_pos a x).le
    linarith
  · push Not at hx1
    have hdX : d x ^ 2 ≤ (x * d x) ^ 2 := by
      have : 1 ≤ x ^ 2 := one_le_pow₀ hx1.le
      have e : (x * d x) ^ 2 = x ^ 2 * d x ^ 2 := mul_pow x (d x) 2
      rw [e]; exact le_mul_of_one_le_left (sq_nonneg _) this
    have h1 : d x ^ 2 * ouW a x ≤ (x * d x) ^ 2 * gw a x := by
      rw [hgw_eq x]; exact mul_le_mul_of_nonneg_right hdX (ouW_pos a x).le
    have h2 : 0 ≤ B ^ 2 * ouW a x := mul_nonneg (sq_nonneg _) (ouW_pos a x).le
    linarith

/-- Both components of the reference column `F_a = (-x f', -x w' - 2)` are `Nice`, so
`R10.refCol a f' w' ∈ R10.pairFormDomain ha` and its `ouRep` agrees pointwise with
`(-x f', -x w' - 2)` on `[0, ∞)`. -/
theorem refCol_pairFormDomain {β ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y)
    (hpt : ∀ x, 0 ≤ x →
      |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x) ∧
      |x * asmW' K K' β ν y x + 2| ≤ 30 * Pstar y.2.2.2.1 * (1 + x))
    (hDFa : IntegrableOn (fun x =>
      ((x * deriv (fun t => t * asmF' K K' β ν y t) x) ^ 2 +
        (x * deriv (fun t => t * asmW' K K' β ν y t + 2) x) ^ 2) * gw y.2.2.2.1 x) (Ioi 0)) :
    let a := y.2.2.2.1
    let ha : 0 < a := by linarith [F.ha]
    let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
    R10.pairFormDomain ha Fa ∧
    (∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ)) ∧
    (∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ)) := by
  intro a ha Fa
  have ha1 : 1 ≤ a := by linarith [F.ha]
  have hP0 : 0 ≤ Pstar a := F.Pb_pos.le
  set f := asmF K K' β ν y
  set f' := asmF' K K' β ν y
  set w := asmW K K' β ν y
  set w' := asmW' K K' β ν y
  set μ := mMu K ν a y.2.2.1
  have hcf : ContinuousOn f (Ici 0) := fun x hx => (F.ode x hx).1.continuousAt.continuousWithinAt
  have hcf' : ContinuousOn f' (Ici 0) := fun x hx => (F.ode x hx).2.1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (Ici 0) := fun x hx => (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcw' : ContinuousOn w' (Ici 0) := fun x hx => (F.ode x hx).2.2.2.continuousAt.continuousWithinAt
  -- Classical derivatives of `-(x f')` and `-(x w') - 2`
  set d1 : ℝ → ℝ := fun x => -(f' x + x * ((a * x * f' x - (μ - Real.exp (w x)) * f x) / ν))
  set d2 : ℝ → ℝ := fun x => -(w' x + x * (a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a))
  have hd1_cont : ContinuousOn d1 (Ici 0) := by
    refine ContinuousOn.neg (hcf'.add (continuousOn_id.mul (((((continuousOn_const.mul
      continuousOn_id).mul hcf').sub ((continuousOn_const.sub
      (Real.continuous_exp.comp_continuousOn hcw)).mul hcf)).div_const ν))))
  have hd2_cont : ContinuousOn d2 (Ici 0) := by
    refine ContinuousOn.neg (hcw'.add (continuousOn_id.mul (((((continuousOn_const.mul
      continuousOn_id).mul hcw').sub ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn hcw)).mul hcf)).add continuousOn_const))))
  have hd1_eq : ∀ x, 0 ≤ x → -deriv (fun t => t * f' t) x = d1 x := fun x hx => by
    rw [deriv_xfp (F.ode x hx)]
  have hd2_eq : ∀ x, 0 ≤ x → -deriv (fun t => t * w' t + 2) x = d2 x := fun x hx => by
    rw [deriv_xwp (F.ode x hx)]
  have hxd1_int : IntegrableOn (fun x => (x * d1 x) ^ 2 * gw a x) (Ioi 0) := by
    refine hDFa.mono'
      ((((continuousOn_id.mul (hd1_cont.mono Ioi_subset_Ici_self)).pow 2).mul
        (continuous_gw a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [← hd1_eq x hx0]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have e : (x * -deriv (fun t => t * f' t) x) ^ 2 = (x * deriv (fun t => t * f' t) x) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le
  have hxd2_int : IntegrableOn (fun x => (x * d2 x) ^ 2 * gw a x) (Ioi 0) := by
    refine hDFa.mono'
      ((((continuousOn_id.mul (hd2_cont.mono Ioi_subset_Ici_self)).pow 2).mul
        (continuous_gw a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [← hd2_eq x hx0]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have e : (x * -deriv (fun t => t * w' t + 2) x) ^ 2 =
        (x * deriv (fun t => t * w' t + 2) x) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le
  -- `Nice` for first component `u₁(x) = -(x f'(x))`
  set u1 : ℝ → ℂ := fun x => ((-(x * f' x) : ℝ) : ℂ)
  set u2 : ℝ → ℂ := fun x => ((-(x * w' x) - 2 : ℝ) : ℂ)
  have hu1_cont : ContinuousOn u1 (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hcf').neg
  have hu2_cont : ContinuousOn u2 (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (((continuousOn_id.mul hcw').neg).sub continuousOn_const)
  have hu1_nice : AgmonScalar.Nice a u1 (fun x => (d1 x : ℂ)) :=
    { cont := hu1_cont
      contD := Complex.continuous_ofReal.comp_continuousOn hd1_cont
      deriv := fun x hx => by
        have hR : HasDerivAt (fun t : ℝ => -(t * f' t)) (d1 x) x := by
          have h1 := ((hasDerivAt_id' x).fun_mul (F.ode x hx.le).2.1).neg
          exact h1.congr_deriv (by ring)
        exact hR.ofReal_comp
      memL := memLp_of_poly2_bound (C := 30 * Pstar a) ha1 (by positivity) hu1_cont fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
        have h1 := (hpt x hx.le).1
        have h2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
        nlinarith [h1, h2]
      memD := memLp_of_deriv_x_integrable ha hd1_cont hxd1_int
      memX := memLp_of_poly2_bound (C := 30 * Pstar a) ha1 (by positivity)
        ((Complex.continuous_ofReal.continuousOn).mul hu1_cont) fun x hx => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hx, abs_neg]
        have h1 := (hpt x hx.le).1
        have h2 : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
        calc x * |x * f' x| ≤ x * (30 * Pstar a * (1 + x)) := mul_le_mul_of_nonneg_left h1 hx.le
          _ = 30 * Pstar a * (x * (1 + x)) := by ring
          _ ≤ 30 * Pstar a * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity) }
  have hu2_nice : AgmonScalar.Nice a u2 (fun x => (d2 x : ℂ)) :=
    { cont := hu2_cont
      contD := Complex.continuous_ofReal.comp_continuousOn hd2_cont
      deriv := fun x hx => by
        have hR : HasDerivAt (fun t : ℝ => -(t * w' t) - 2) (d2 x) x := by
          have h1 := (((hasDerivAt_id' x).fun_mul (F.ode x hx.le).2.2.2).neg).sub_const 2
          exact h1.congr_deriv (by ring)
        exact hR.ofReal_comp
      memL := memLp_of_poly2_bound (C := 30 * Pstar a) ha1 (by positivity) hu2_cont fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have e : -(x * w' x) - 2 = -(x * w' x + 2) := by ring
        rw [e, abs_neg]
        have h1 := (hpt x hx.le).2
        have h2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
        nlinarith [h1, h2]
      memD := memLp_of_deriv_x_integrable ha hd2_cont hxd2_int
      memX := memLp_of_poly2_bound (C := 30 * Pstar a) ha1 (by positivity)
        ((Complex.continuous_ofReal.continuousOn).mul hu2_cont) fun x hx => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hx]
        have e : -(x * w' x) - 2 = -(x * w' x + 2) := by ring
        rw [e, abs_neg]
        have h1 := (hpt x hx.le).2
        have h2 : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
        calc x * |x * w' x + 2| ≤ x * (30 * Pstar a * (1 + x)) := mul_le_mul_of_nonneg_left h1 hx.le
          _ = 30 * Pstar a * (x * (1 + x)) := by ring
          _ ≤ 30 * Pstar a * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity) }
  have hFa1 : Fa.1 = hu1_nice.memL.toLp u1 := R10.toLpOU_eq_of_memLp hu1_nice.memL
  have hFa2 : Fa.2 = hu2_nice.memL.toLp u2 := R10.toLpOU_eq_of_memLp hu2_nice.memL
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hFa1]; exact (hu1_nice.mem_formDomain ha).1
  · rw [hFa2]; exact (hu2_nice.mem_formDomain ha).1
  · rw [hFa1]; exact hu1_nice.ouRep_eq ha hx
  · rw [hFa2]; exact hu2_nice.ouRep_eq ha hx

/-- Bound `‖F_a‖_{Y₀} ≤ 2 * C_hc * P_*(a)` from `refCol_pairFormDomain` and
`highv4_coefficients_family`. -/
theorem refCol_y0Norm_le {β ν M C_hc : ℝ} {y : V5} (Pr : CoupledProfile)
    (F : AsmFacts K K' β ν y) (hC_hc : 0 ≤ C_hc)
    (hPE : Pr.E = profE K K' β ν y)
    (hFa_dom : R10.pairFormDomain (by linarith [F.ha] : 0 < y.2.2.2.1)
      (R10.refCol y.2.2.2.1 (asmF' K K' β ν y) (asmW' K K' β ν y)))
    (hrep1 : ∀ x, 0 ≤ x →
      ouRep (by linarith [F.ha] : 0 < y.2.2.2.1)
        (R10.refCol y.2.2.2.1 (asmF' K K' β ν y) (asmW' K K' β ν y)).1 x =
        ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))
    (hrep2 : ∀ x, 0 ≤ x →
      ouRep (by linarith [F.ha] : 0 < y.2.2.2.1)
        (R10.refCol y.2.2.2.1 (asmF' K K' β ν y) (asmW' K K' β ν y)).2 x =
        ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))
    (hstrip : ∀ x, 0 ≤ x →
      |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * Real.log (Pstar y.2.2.2.1) →
        |-(x * asmF' K K' β ν y x)| ≤ C_hc * Pstar y.2.2.2.1 ∧
        |-(x * asmW' K K' β ν y x) - 2| ≤ C_hc * Pstar y.2.2.2.1)
    (_hE_int : IntegrableOn (fun x =>
      (Real.sqrt (Real.exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
        gw y.2.2.2.1 x) (Ioi 0))
    (hE_bd : y.2.2.2.1 ^ (-(1 / 4 : ℝ)) *
      Real.sqrt (∫ x in Ioi 0,
        (Real.sqrt (Real.exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
          gw y.2.2.2.1 x) ≤ C_hc * Pstar y.2.2.2.1) :
    R10.y0Norm (by linarith [F.ha] : 0 < y.2.2.2.1) Pr (Pstar y.2.2.2.1) M
      (R10.refCol y.2.2.2.1 (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤
      2 * C_hc * Pstar y.2.2.2.1 := by
  set a := y.2.2.2.1
  have ha : 0 < a := by linarith [F.ha]
  have hP0 : 0 ≤ Pstar a := F.Pb_pos.le
  set Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  have hsup : R10.stripSup ha (Pstar a) M Fa ≤ C_hc * Pstar a := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    rw [hrep1 x hx.1, hrep2 x hx.1, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact hstrip x hx.1 hx.2
  have hSE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_hc * Pstar a := by
    have hnorm_sq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ),
          (Real.sqrt (Real.exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
            gw a x := by
      set v : Lp ℂ 2 (ouMeasure a) :=
        (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1
      have hsq_v : ‖v‖ ^ 2 = ∫ x, ‖(v : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) := by
        have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : ‖v‖ ^ 2 = (inner ℂ v v).re := by
          simpa only [Complex.ofReal_re] using congrArg Complex.re h1
        rw [h2, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner v v)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hx1 : ((‖(v : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) = inner ℂ ((v : ℝ → ℂ) x) ((v : ℝ → ℂ) x) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        change (inner ℂ ((v : ℝ → ℂ) x) ((v : ℝ → ℂ) x)).re = _
        rw [← hx1, Complex.ofReal_re]
      rw [hsq_v]
      have hae : (fun x => ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1 :
            ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
          fun x => (Real.sqrt (Real.exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 := by
        have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
          (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [Pr.SE.op_ae Fa.1, (ouRep_spec ha hFa_dom.1).2.1, hpos] with x h1 h2 hx0
        rw [h1, h2, hrep1 x hx0.le]
        show ‖((Real.sqrt (Pr.E x) : ℝ) : ℂ) * ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hPE]
        unfold profE; rw [max_eq_left hx0.le]
      rw [integral_congr_ae hae, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
      rw [this, smul_eq_mul, mul_comm]
    have hnorm_eq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ =
        Real.sqrt (∫ x in Ioi (0 : ℝ),
          (Real.sqrt (Real.exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
            gw a x) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    exact hE_bd
  unfold R10.y0Norm
  linarith

end RefColY0

/-! ### Section 4: Theorem `burnlowv4:theorem` for the constructed family -/

section BurnLowTheoremFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Scale-change inclusion `obsStrip (Pstar a) M ⊆ obsStrip Ps (M + 1)` once
`|Ps / Pstar a - 1| ≤ 1 / (8 * (M + 1))` and `Pstar a ≤ 2 * Ps`, `Ps ≤ 2 * Pstar a`, `Pstar a ≥ 16`. -/
private lemma obsStrip_Pstar_subset_Ps {P Ps M : ℝ} (hP : 16 ≤ P) (hPs : 16 ≤ Ps)
    (hM : 1 ≤ M) (hPlo : P ≤ 2 * Ps)
    (hrat : |Ps / P - 1| ≤ 1 / (8 * (M + 1))) :
    R10.obsStrip P M ⊆ R10.obsStrip Ps (M + 1) := by
  have hP0 : 0 < P := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hc0 : |innerC0| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hexp2 : Real.exp 2 ≤ 16 := by
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e2]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlogP : 2 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith)
  have hlogPs : 2 ≤ Real.log Ps := (Real.le_log_iff_exp_le hPs0).mpr (by linarith)
  have hlog_diff : Real.log P ≤ Real.log Ps + 1 := by
    have h1 : Real.log P ≤ Real.log (2 * Ps) := Real.log_le_log hP0 hPlo
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hPx : |P * (x - 1)| ≤ M * Real.log P + 2 := by
    have h1 : |P * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |innerC0| := by
      simpa only [add_sub_cancel_left] using abs_sub (innerC0 + P * (x - 1)) innerC0
    linarith [hx.2, hc0]
  have hdiff : |(Ps - P) * (x - 1)| ≤ (1 / 2) * Real.log Ps := by
    have e : (Ps - P) * (x - 1) = (Ps / P - 1) * (P * (x - 1)) := by field_simp
    rw [e, abs_mul]
    have h1 : |Ps / P - 1| * |P * (x - 1)| ≤ (1 / (8 * (M + 1))) * (M * Real.log P + 2) :=
      mul_le_mul hrat hPx (abs_nonneg _) (by positivity)
    have h2 : M * Real.log P + 2 ≤ 4 * (M + 1) * Real.log Ps := by
      have hM0 : 0 ≤ M := by linarith
      nlinarith [hlog_diff, hlogPs, hM]
    calc |Ps / P - 1| * |P * (x - 1)|
        ≤ (1 / (8 * (M + 1))) * (4 * (M + 1) * Real.log Ps) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (1 / 2) * Real.log Ps := by field_simp; ring
  have htri : |innerC0 + Ps * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |(Ps - P) * (x - 1)| := by
    have e : innerC0 + Ps * (x - 1) = (innerC0 + P * (x - 1)) + (Ps - P) * (x - 1) := by ring
    rw [e]; exact abs_add_le _ _
  have hlog_tight : Real.log P - Real.log Ps ≤ 1 / (4 * (M + 1)) := by
    have hsub : Real.log P - Real.log Ps = Real.log (P / Ps) := (Real.log_div hP0.ne' hPs0.ne').symm
    rw [hsub]
    have h1 : Real.log (P / Ps) ≤ P / Ps - 1 := Real.log_le_sub_one_of_pos (div_pos hP0 hPs0)
    have h2 : P / Ps - 1 = (P / Ps) * (1 - Ps / P) := by field_simp
    have h3 : |1 - Ps / P| = |Ps / P - 1| := abs_sub_comm 1 (Ps / P)
    have h4 : P / Ps ≤ 2 := (div_le_iff₀ hPs0).mpr hPlo
    have h5 : P / Ps - 1 ≤ 2 * |Ps / P - 1| := by
      rw [h2]
      calc (P / Ps) * (1 - Ps / P) ≤ (P / Ps) * |1 - Ps / P| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hP0 hPs0).le
        _ = (P / Ps) * |Ps / P - 1| := by rw [h3]
        _ ≤ 2 * |Ps / P - 1| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    calc Real.log (P / Ps) ≤ P / Ps - 1 := h1
      _ ≤ 2 * |Ps / P - 1| := h5
      _ ≤ 2 * (1 / (8 * (M + 1))) := mul_le_mul_of_nonneg_left hrat zero_le_two
      _ = 1 / (4 * (M + 1)) := by field_simp; ring
  have hMlog : M * Real.log P ≤ M * Real.log Ps + 1 / 4 := by
    have h1 : M * (Real.log P - Real.log Ps) ≤ M * (1 / (4 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hlog_tight (by linarith)
    have h2 : M * (1 / (4 * (M + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  linarith [hx.2, htri, hdiff, hMlog, hlogPs]

/-- Isolated exponential-beats-polynomial helper: for `D ≥ 0` and `C ≥ 0`, there is `P₀ ≥ 16` such
that for all `Ps ≥ P₀` and `1 ≤ a ≤ 3 * log Ps`, `C * a ^ D / √Ps ≤ 1 / √a`. -/
private lemma poly_div_sqrt_le_inv_sqrt {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ P₀ : ℝ, 16 ≤ P₀ ∧ ∀ a Ps : ℝ, P₀ ≤ Ps → 1 ≤ a → a ≤ 3 * Real.log Ps →
      C * a ^ D / Real.sqrt Ps ≤ 1 / Real.sqrt a := by
  set n : ℕ := Nat.ceil (D + 1)
  have hn_ge : D + 1 ≤ (n : ℝ) := Nat.le_ceil (D + 1)
  set K₀ : ℝ := C * 3 ^ n * ((4 * (n : ℝ)) ^ n * (n.factorial : ℝ)) + 1 with hK₀def
  have hK₀ : 1 ≤ K₀ := by
    have : 0 ≤ C * 3 ^ n * ((4 * (n : ℝ)) ^ n * (n.factorial : ℝ)) := by positivity
    rw [hK₀def]; linarith
  refine ⟨max 16 (K₀ ^ 4), le_max_left _ _, fun a Ps hPs ha1 ha3 => ?_⟩
  have hPs16 : 16 ≤ Ps := le_trans (le_max_left _ _) hPs
  have hPsK : K₀ ^ 4 ≤ Ps := le_trans (le_max_right _ _) hPs
  have ha0 : 0 < a := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hPs1 : 1 ≤ Ps := by linarith
  have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
  -- `log Ps ^ n ≤ (4n)^n * n! * Ps^(1/4)` using `log_pow_le_rpow` with `c = 1 / (4 * max n 1)`
  have hlog_pow : Real.log Ps ^ n ≤ (4 * (n : ℝ)) ^ n * (n.factorial : ℝ) * Ps ^ (1 / 4 : ℝ) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0]
      simp only [pow_zero, Nat.cast_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact Real.one_le_rpow hPs1 (by norm_num)
    · have hcn : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      have h1 := log_pow_le_rpow hPs1 n hcn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hcoef : (n.factorial : ℝ) / (1 / (4 * (n : ℝ))) ^ n = (4 * (n : ℝ)) ^ n * (n.factorial : ℝ) := by
        rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
      have hexp : Ps ^ (1 / (4 * (n : ℝ))) ≤ Ps ^ (1 / 4 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hPs1 ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc Real.log Ps ^ n
          ≤ (n.factorial : ℝ) / (1 / (4 * (n : ℝ))) ^ n * Ps ^ (1 / (4 * (n : ℝ))) := h1
        _ = (4 * (n : ℝ)) ^ n * (n.factorial : ℝ) * Ps ^ (1 / (4 * (n : ℝ))) := by rw [hcoef]
        _ ≤ (4 * (n : ℝ)) ^ n * (n.factorial : ℝ) * Ps ^ (1 / 4 : ℝ) := by gcongr
  have haD1 : a ^ (D + 1 / 2) ≤ a ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  have ha_n : a ^ (n : ℝ) ≤ 3 ^ n * Real.log Ps ^ n := by
    rw [Real.rpow_natCast]
    calc a ^ n ≤ (3 * Real.log Ps) ^ n := pow_le_pow_left₀ ha0.le ha3 n
      _ = 3 ^ n * Real.log Ps ^ n := mul_pow _ _ _
  have hPs_quarter : K₀ ≤ Ps ^ (1 / 4 : ℝ) := by
    have hK0 : 0 ≤ K₀ := by linarith
    have h1 : (K₀ ^ 4) ^ (1 / 4 : ℝ) ≤ Ps ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hPsK (by norm_num)
    have h2 : (K₀ ^ 4) ^ (1 / 4 : ℝ) = K₀ := by
      rw [show (K₀ ^ 4) = K₀ ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hK0]
      norm_num
    rwa [h2] at h1
  have hnum : C * a ^ (D + 1 / 2) ≤ Real.sqrt Ps := by
    have hsq : Ps ^ (1 / 4 : ℝ) * Ps ^ (1 / 4 : ℝ) = Real.sqrt Ps := by
      rw [← Real.rpow_add hPs0, Real.sqrt_eq_rpow]; norm_num
    calc C * a ^ (D + 1 / 2)
        ≤ C * (3 ^ n * Real.log Ps ^ n) :=
          mul_le_mul_of_nonneg_left (haD1.trans ha_n) hC
      _ ≤ C * (3 ^ n * ((4 * (n : ℝ)) ^ n * (n.factorial : ℝ) * Ps ^ (1 / 4 : ℝ))) := by gcongr
      _ = (C * 3 ^ n * ((4 * (n : ℝ)) ^ n * (n.factorial : ℝ))) * Ps ^ (1 / 4 : ℝ) := by ring
      _ ≤ K₀ * Ps ^ (1 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hPs0.le _)
          rw [hK₀def]; linarith
      _ ≤ Ps ^ (1 / 4 : ℝ) * Ps ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hPs_quarter (Real.rpow_nonneg hPs0.le _)
      _ = Real.sqrt Ps := hsq
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hPs0) (Real.sqrt_pos.mpr ha0), one_mul]
  have hmerge : a ^ D * Real.sqrt a = a ^ (D + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha0]
  calc C * a ^ D * Real.sqrt a = C * (a ^ D * Real.sqrt a) := by ring
    _ = C * a ^ (D + 1 / 2) := by rw [hmerge]
    _ ≤ Real.sqrt Ps := hnum

/-- Arithmetic simplification for the polynomial bounds in `burnlowv4_theorem_family`. -/
private lemma burnlow_theorem_poly_arith {a P ρ CW_c Csamp_c D_samp CE CrHS DrHS CLE CLr Cfr Dfr
    Cpin_c CFa : ℝ}
    (ha1 : 1 ≤ a) (hP1 : 1 ≤ P) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hCW : 0 ≤ CW_c) (hCs : 0 ≤ Csamp_c) (hDs : 0 ≤ D_samp)
    (hCE : 0 ≤ CE) (hCr : 0 ≤ CrHS) (_ : 0 ≤ DrHS)
    (hCLE : 0 ≤ CLE) (hCLr : 0 ≤ CLr) (hCfr : 0 ≤ Cfr) (_ : 0 ≤ Dfr)
    (hCpin : 0 ≤ Cpin_c) (hCFa : 0 ≤ CFa) :
    let Cp_c := 2 * CW_c * Csamp_c
    let Dp := D_samp + 2
    let D_mix := max (max (1 + Dp) (Dfr + Dp)) (DrHS + Dp)
    let C_sup := max (CLE + CLr * Cp_c) (2 * Cfr + Cfr * Cp_c)
    let C_E := CE + CrHS * Cp_c
    let C_mix := C_sup + C_E
    let C_pin := Cpin_c * C_mix
    let C_filt := 2 * C_mix + 4 * C_pin * (CFa + 2)
    let D_filt := D_mix + 1
    max (CLE * a + CLr * a * (2 * (CW_c * a ^ 2) * (Csamp_c * a ^ D_samp)))
        (2 * (Cfr * a ^ Dfr) + Cfr * a ^ Dfr * (2 * (CW_c * a ^ 2) * (Csamp_c * a ^ D_samp))) ≤
      C_sup * a ^ D_mix ∧
    a ^ (-(1 / 4 : ℝ)) *
        (CE + CrHS * a ^ DrHS * (2 * (CW_c * a ^ 2) * (Csamp_c * a ^ D_samp))) ≤
      C_E * a ^ D_mix ∧
    2 * (C_mix * a ^ D_mix) +
        2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2) ≤
      C_filt * a ^ D_filt := by
  intro Cp_c Dp D_mix C_sup C_E C_mix C_pin C_filt D_filt
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hDp0 : 0 ≤ Dp := by positivity
  have hDmix0 : 0 ≤ D_mix := le_trans (by positivity : (0 : ℝ) ≤ 1 + Dp)
    ((le_max_left _ _).trans (le_max_left _ _))
  have ha2_eq : a ^ 2 * a ^ D_samp = a ^ Dp := by
    rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_add ha0]; congr 1; ring
  have hCp_eq : 2 * (CW_c * a ^ 2) * (Csamp_c * a ^ D_samp) = Cp_c * a ^ Dp := by
    calc 2 * (CW_c * a ^ 2) * (Csamp_c * a ^ D_samp)
        = (2 * CW_c * Csamp_c) * (a ^ 2 * a ^ D_samp) := by ring
      _ = Cp_c * a ^ Dp := by rw [ha2_eq]
  have ha_ge1 : 1 ≤ a ^ D_mix := Real.one_le_rpow ha1 hDmix0
  have ha1_le : a ≤ a ^ D_mix := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ D_mix := Real.rpow_le_rpow_of_exponent_le ha1
          ((by linarith : (1 : ℝ) ≤ 1 + Dp).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have ha1p_le : a * a ^ Dp ≤ a ^ D_mix := by
    rw [show a * a ^ Dp = a ^ (1 + Dp) from by
      rw [show a * a ^ Dp = a ^ (1 : ℝ) * a ^ Dp by rw [Real.rpow_one], ← Real.rpow_add ha0]]
    exact Real.rpow_le_rpow_of_exponent_le ha1 ((le_max_left _ _).trans (le_max_left _ _))
  have haDfr_le : a ^ Dfr ≤ a ^ D_mix :=
    Real.rpow_le_rpow_of_exponent_le ha1
      ((by linarith : Dfr ≤ Dfr + Dp).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have haDfrp_le : a ^ Dfr * a ^ Dp ≤ a ^ D_mix := by
    rw [← Real.rpow_add ha0]
    exact Real.rpow_le_rpow_of_exponent_le ha1 ((le_max_right _ _).trans (le_max_left _ _))
  have haDrp_le : a ^ DrHS * a ^ Dp ≤ a ^ D_mix := by
    rw [← Real.rpow_add ha0]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hCp_eq]
    refine max_le ?_ ?_
    · have h1 : CLE * a + CLr * a * (Cp_c * a ^ Dp) ≤ (CLE + CLr * Cp_c) * a ^ D_mix := by
        have ha' : CLE * a ≤ CLE * a ^ D_mix := mul_le_mul_of_nonneg_left ha1_le hCLE
        have hb' : CLr * a * (Cp_c * a ^ Dp) ≤ CLr * Cp_c * a ^ D_mix := by
          calc CLr * a * (Cp_c * a ^ Dp) = CLr * Cp_c * (a * a ^ Dp) := by ring
            _ ≤ CLr * Cp_c * a ^ D_mix := mul_le_mul_of_nonneg_left ha1p_le (by positivity)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0.le _))
    · have h2 : 2 * (Cfr * a ^ Dfr) + Cfr * a ^ Dfr * (Cp_c * a ^ Dp) ≤
          (2 * Cfr + Cfr * Cp_c) * a ^ D_mix := by
        have ha' : 2 * (Cfr * a ^ Dfr) ≤ 2 * Cfr * a ^ D_mix := by
          calc 2 * (Cfr * a ^ Dfr) = 2 * Cfr * a ^ Dfr := by ring
            _ ≤ 2 * Cfr * a ^ D_mix := mul_le_mul_of_nonneg_left haDfr_le (by positivity)
        have hb' : Cfr * a ^ Dfr * (Cp_c * a ^ Dp) ≤ Cfr * Cp_c * a ^ D_mix := by
          calc Cfr * a ^ Dfr * (Cp_c * a ^ Dp) = Cfr * Cp_c * (a ^ Dfr * a ^ Dp) := by ring
            _ ≤ Cfr * Cp_c * a ^ D_mix := mul_le_mul_of_nonneg_left haDfrp_le (by positivity)
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha0.le _))
  · rw [hCp_eq]
    have hq : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have h1 : CE + CrHS * a ^ DrHS * (Cp_c * a ^ Dp) ≤ C_E * a ^ D_mix := by
      have ha' : CE ≤ CE * a ^ D_mix := le_mul_of_one_le_right hCE ha_ge1
      have hb' : CrHS * a ^ DrHS * (Cp_c * a ^ Dp) ≤ CrHS * Cp_c * a ^ D_mix := by
        calc CrHS * a ^ DrHS * (Cp_c * a ^ Dp) = CrHS * Cp_c * (a ^ DrHS * a ^ Dp) := by ring
          _ ≤ CrHS * Cp_c * a ^ D_mix := mul_le_mul_of_nonneg_left haDrp_le (by positivity)
      show CE + CrHS * a ^ DrHS * (Cp_c * a ^ Dp) ≤ (CE + CrHS * Cp_c) * a ^ D_mix
      linarith
    calc a ^ (-(1 / 4 : ℝ)) * (CE + CrHS * a ^ DrHS * (Cp_c * a ^ Dp))
        ≤ 1 * (C_E * a ^ D_mix) :=
          mul_le_mul hq h1 (by positivity) zero_le_one
      _ = C_E * a ^ D_mix := one_mul _
  · have hDfilt : a ^ D_mix * a = a ^ D_filt := (Real.rpow_add_one ha0.ne' D_mix).symm
    have hDmix_le : a ^ D_mix ≤ a ^ D_filt :=
      Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
    have hCmix0 : 0 ≤ C_mix := by positivity
    have hCpin0 : 0 ≤ C_pin := by positivity
    have h1 : 2 * (C_mix * a ^ D_mix) ≤ 2 * C_mix * a ^ D_filt := by
      calc 2 * (C_mix * a ^ D_mix) = 2 * C_mix * a ^ D_mix := by ring
        _ ≤ 2 * C_mix * a ^ D_filt := mul_le_mul_of_nonneg_left hDmix_le (by positivity)
    have h2 : (CFa * P + 1 + ρ * a / 2) / P ≤ (CFa + 2) * a := by
      rw [div_le_iff₀ hP0]
      have hρa : ρ * a / 2 ≤ a := by nlinarith
      have hP_le : P ≤ a * P := le_mul_of_one_le_left hP0.le ha1
      have ha_le : a ≤ a * P := le_mul_of_one_le_right ha0.le hP1
      have h1_le : 1 ≤ a * P := le_trans ha1 ha_le
      have hCF_le : CFa * P ≤ CFa * (a * P) := mul_le_mul_of_nonneg_left hP_le hCFa
      linarith
    have h3 : 2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2) ≤
        4 * C_pin * (CFa + 2) * a ^ D_filt := by
      calc 2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2)
          = 4 * C_pin * a ^ D_mix * ((CFa * P + 1 + ρ * a / 2) / P) := by ring
        _ ≤ 4 * C_pin * a ^ D_mix * ((CFa + 2) * a) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * C_pin * (CFa + 2) * (a ^ D_mix * a) := by ring
        _ = 4 * C_pin * (CFa + 2) * a ^ D_filt := by rw [hDfilt]
    show 2 * (C_mix * a ^ D_mix) +
        2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2) ≤
      (2 * C_mix + 4 * C_pin * (CFa + 2)) * a ^ D_filt
    linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem `burnlowv4:theorem` (Fixed-contour and jointly reduced burning bounds),
for the constructed family** (paper lines 11440–11515):

For every fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, `M ≥ 0`, and continuous pin weight `ω` vanishing
for `|η| ≥ 1` with `d₀ = ∫ ω ϑ' ≠ 0`, there exist `C_amb > 0`, `C_mix, D_mix, C_pin, C_filt,
D_filt ≥ 0`, and `β₀` such that for all `β ≥ β₀`, at the matching zero `y = mZero K K' β ν` with
`a = y.2.2.2.1`, scale `P = Pstar a`, coupled profile `Pr`, coupled resolvent `R`, central
eigenvalues `lamS ≠ lamA` inside `|z| < ρa`, central Riesz projection `Π = rieszP R 0 (ρa) =
Π_s + Π_amp`, `Q = 1 - Π`, analytic complementary resolvent `S_Q = cauchyRes R 0 (ρa)`, reduced
inverse `𝒯 = redInv R (ρa)`, and reference column `F_a = R10.refCol a (asmF' ...) (asmW' ...)`:

1. `sphere 0 (ρa) ⊆ nonEig 𝓛`, `Π = Π_s + Π_amp` with rank-one `Π_s, Π_amp` about `lamS ≠ lamA`,
   `S_Q` is holomorphic on `ball 0 (ρa)` and satisfies `S_Q z = R z * Q` for every non-eigenvalue
   `z ∈ ball 0 (ρa)`, `S_Q 0 = -𝒯`, and `𝒯` satisfies `𝓛 𝒯 = 𝒯 𝓛 = Q` and `𝒯 Π = Π 𝒯 = 0`.
2. `R10.pinNormDenom ω P (asmW' ...) ≠ 0` and `R10.pairFormDomain ha F_a`.
3. Uniformly on `Γ_ρ = {|z| = ρa}`, for every `h ∈ X`:
   * `‖R z (C_r h)‖ ≤ C_amb a^{-1/2} ‖h‖` (`burnlowv4:ambient`);
   * `R10.pairFormDomain ha (R z (C_r h))` and `‖R z (C_r h)‖_{Y₀} ≤ C_mix a^{D_mix} ‖h‖`
     (`burnlowv4:mixed`);
   * `‖ℓ (R z (C_r h))‖ ≤ C_pin a^{D_mix} P⁻¹ ‖h‖` (`burnlowv4:pin`).
4. Uniformly on the half-disc `|z| ≤ ρa / 2`, for every `h ∈ X`:
   * `S_Q z (C_r h)` satisfies the same three bounds (with factor `2`),
   * in particular, `𝒯 (C_r h)` satisfies the same three bounds,
   * and the fixed-low filter `(W_z, k_z, v_z) = R10.filterTriple ha ω P w' F_a z (S_Q z (C_r h))`
     has `Y₀ × ℂ²` norm at most `C_filt a^{D_filt} ‖h‖`. -/
theorem burnlowv4_theorem_family (hF : ColdFamily K K') {ν ρ M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (_hM : 0 ≤ M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_amb C_mix D_mix C_pin C_filt D_filt : ℝ,
      0 < C_amb ∧ 0 ≤ C_mix ∧ 0 ≤ D_mix ∧ 0 ≤ C_pin ∧ 0 ≤ C_filt ∧ 0 ≤ D_filt ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (lamS lamA : ℝ) (projS projA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let projC := rieszP R 0 (ρ * a)
          let Q := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          let SQ := cauchyRes R 0 (ρ * a)
          let 𝒯 := redInv R (ρ * a)
          let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          -- 1. Central decomposition, analytic extension, and reduced inverse
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          lamS ≠ lamA ∧ |lamS| < ρ * a ∧ |lamA| < ρ * a ∧
          projC = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          DifferentiableOn ℂ SQ (ball (0 : ℂ) (ρ * a)) ∧
          (∀ z ∈ ball (0 : ℂ) (ρ * a), z ∈ nonEig 𝓛 → SQ z = R z * Q) ∧
          SQ 0 = -𝒯 ∧
          (∀ g, ∃ h : 𝒯 g ∈ (ouDomain ha).prod (ouDomain ha), 𝓛 ⟨𝒯 g, h⟩ = Q g) ∧
          (∀ u : (ouDomain ha).prod (ouDomain ha), 𝒯 (𝓛 u) = Q u) ∧
          𝒯 * projC = 0 ∧ projC * 𝒯 = 0 ∧
          -- 2. Pin normalisation and `F_a ∈ pairFormDomain`
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          -- 3. Contour bounds on `Γ_ρ = {|z| = ρa}`
          (∀ z ∈ sphere (0 : ℂ) (ρ * a), ∀ h : Lp ℂ 2 (ouMeasure a),
            ‖R z (R10.burnSource ν Pr h)‖ ≤ C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
            R10.pairFormDomain ha (R z (R10.burnSource ν Pr h)) ∧
            R10.y0Norm ha Pr P M (R z (R10.burnSource ν Pr h)) ≤ C_mix * a ^ D_mix * ‖h‖ ∧
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖ ≤
              C_pin * a ^ D_mix / P * ‖h‖) ∧
          -- 4. Half-disc bounds for `S_Q z (C_r h)` on `|z| ≤ ρa/2`
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2), ∀ h : Lp ℂ 2 (ouMeasure a),
            ‖SQ z (R10.burnSource ν Pr h)‖ ≤ 2 * C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
            R10.pairFormDomain ha (SQ z (R10.burnSource ν Pr h)) ∧
            R10.y0Norm ha Pr P M (SQ z (R10.burnSource ν Pr h)) ≤ 2 * C_mix * a ^ D_mix * ‖h‖ ∧
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (SQ z (R10.burnSource ν Pr h))‖ ≤
              2 * C_pin * a ^ D_mix / P * ‖h‖) ∧
          -- 5. Reduced inverse `𝒯 (C_r h)` bounds
          (∀ h : Lp ℂ 2 (ouMeasure a),
            ‖𝒯 (R10.burnSource ν Pr h)‖ ≤ 2 * C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
            R10.pairFormDomain ha (𝒯 (R10.burnSource ν Pr h)) ∧
            R10.y0Norm ha Pr P M (𝒯 (R10.burnSource ν Pr h)) ≤ 2 * C_mix * a ^ D_mix * ‖h‖ ∧
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (𝒯 (R10.burnSource ν Pr h))‖ ≤
              2 * C_pin * a ^ D_mix / P * ‖h‖) ∧
          -- 6. Fixed-low filter on `|z| ≤ ρa/2`
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2), ∀ h : Lp ℂ 2 (ouMeasure a),
            R10.y0C2Norm ha Pr P M
              (R10.filterTriple ha ω P (asmW' K K' β ν y) Fa z (SQ z (R10.burnSource ν Pr h))) ≤
              C_filt * a ^ D_filt * ‖h‖) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set M₁ : ℝ := max M 1 with hM₁def
  have hM₁_pos : 0 < M₁ := by rw [hM₁def]; linarith [le_max_right M 1]
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
  have hM_le_M₁ : M ≤ M₁ := le_max_left M 1
  have hμ₀ : 0 < (1 - ν) / 400 := by positivity
  -- Assemble all family prerequisites
  obtain ⟨Cfr, Dfr, hCfr0, hDfr0, β_fr, hfr⟩ :=
    burnlowv4_frame_family hF hν1 hν2 hρ0 hρ1 (M := M₁ + 1) (by linarith)
  obtain ⟨CLE, hCLE0, β_LE, hLE⟩ :=
    burnlowv4_local_SE_family hF hν1 hν2 hρ0 hρ1 (M := M₁ + 1) (by linarith)
  obtain ⟨CLr, hCLr0, β_Lr, hLr⟩ :=
    burnlowv4_local_Sr_family hF hν1 hν2 hρ0 hρ1 (M := M₁ + 1) (by linarith)
  obtain ⟨CE, hCE0, β_E, hEn⟩ := burnlowv4_energy_family hF hν1 hν2 hρ0 hρ1
  obtain ⟨CrHS, DrHS, hCrHS0, hDrHS0, β_rE, hrEn⟩ :=
    BurnLowREnergy.burnlowv4_renergy_family hF hν1 hν2 hρ0 hρ1
  obtain ⟨β_cc, CW_c, hCW_c, hcc⟩ :=
    lowv4_central_circle_family hF hν1 hν2 hμ₀ le_rfl hρ0 hρ1
  obtain ⟨β_pk, hpk⟩ :=
    pocketv4_two_family hF hν1 hν2 (N₀ := pocketN0) le_rfl hρ0 hρ1 (ε := 1 / 2) (by norm_num)
  obtain ⟨A_geom, _, hgeom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := pocketN0)
    (by linarith [four_le_pocketN0]) hρ0
  obtain ⟨Chc, hChc0, hhc_eps⟩ :=
    highv4_coefficients_family hF hω hωs hd₀ (M := M₁) hM₁_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, β_Fa, hFa_fam⟩ := Fa_family hF
  obtain ⟨_, _, β_DFa, hDFa_fam⟩ := DFa_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨_, _, β_dat, hdat⟩ := hdata KN le_rfl
  obtain ⟨β_sc, hsc⟩ := asm_scale hF
  -- Scale error eventually small enough for `obsStrip_Pstar_subset_Ps`
  have hδ_pos : (0 : ℝ) < min (1 / (8 * (M₁ + 1))) (1 / 2) := lt_min (by positivity) (by norm_num)
  obtain ⟨β_rat, hrat_ev⟩ := scale_error_eventually hδ_pos
  -- Constants for `burnlowv4:theorem`
  set Cp_c : ℝ := 2 * CW_c * Cfr with hCp_cdef
  set Dp : ℝ := Dfr + 2 with hDpdef
  set C_amb : ℝ := max (CE + 1) ((4 + 2 / ρ) * (2 * CE + 1)) + 1 with hCambdef
  have hCamb_pos : 0 < C_amb := by rw [hCambdef]; positivity
  set D_mix : ℝ := max (max (1 + Dp) (Dfr + Dp)) (DrHS + Dp) with hDmixdef
  set C_sup : ℝ := max (CLE + CLr * Cp_c) (2 * Cfr + Cfr * Cp_c) with hCsupdef
  set C_E : ℝ := CE + CrHS * Cp_c with hCEdef
  set C_mix : ℝ := C_sup + C_E with hCmixdef
  set Cpin_c : ℝ := 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) with hCpincdef
  have hCpinc0 : 0 ≤ Cpin_c := by
    rw [hCpincdef]
    exact mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  set C_pin : ℝ := Cpin_c * C_mix with hCpindef
  set CFa : ℝ := 2 * Chc with hCFadef
  set C_filt : ℝ := 2 * C_mix + 4 * C_pin * (CFa + 2) with hCfiltdef
  set D_filt : ℝ := D_mix + 1 with hDfiltdef
  have hDmix0 : 0 ≤ D_mix := by
    rw [hDmixdef]; exact le_trans (by positivity : (0 : ℝ) ≤ 1 + Dp)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hCmix0 : 0 ≤ C_mix := by rw [hCmixdef, hCsupdef, hCEdef]; positivity
  have hCpin0 : 0 ≤ C_pin := by rw [hCpindef]; positivity
  have hCfilt0 : 0 ≤ C_filt := by rw [hCfiltdef, hCFadef]; positivity
  have hDfilt0 : 0 ≤ D_filt := by rw [hDfiltdef]; linarith
  -- Threshold so `CrHS * Cp_c * a^(DrHS + Dp) / √Ps ≤ 1 / √a`
  obtain ⟨P_kill, hPkill16, hkill⟩ :=
    poly_div_sqrt_le_inv_sqrt (C := CrHS * Cp_c) (D := DrHS + Dp) (by positivity) (by positivity)
  set β_alg : ℝ := max (max (Real.exp A_geom) (Real.exp 1)) (max (2 * P_kill) 32)
  set β₀ : ℝ := max (max (max (max β_fr β_LE) (max β_Lr β_E))
      (max (max β_rE β_cc) (max β_pk β_hc)))
    (max (max (max β_Fa β_DFa) (max β_Z β_R))
      (max (max β_dat β_sc) (max β_rat β_alg)))
  refine ⟨C_amb, C_mix, D_mix, C_pin, C_filt, D_filt,
    hCamb_pos, hCmix0, hDmix0, hCpin0, hCfilt0, hDfilt0, β₀, fun β hβ => ?_⟩
  -- Unpack `β₀ ≤ β`
  have hβ1 : max (max (max β_fr β_LE) (max β_Lr β_E)) (max (max β_rE β_cc) (max β_pk β_hc)) ≤ β :=
    (le_max_left _ _).trans hβ
  have hβ2 : max (max (max β_Fa β_DFa) (max β_Z β_R)) (max (max β_dat β_sc) (max β_rat β_alg)) ≤ β :=
    (le_max_right _ _).trans hβ
  have hβ_fr : β_fr ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_LE : β_LE ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_Lr : β_Lr ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_E : β_E ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_rE : β_rE ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_cc : β_cc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_pk : β_pk ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_hc : β_hc ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_Fa : β_Fa ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_DFa : β_DFa ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_Z : β_Z ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_R : β_R ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_dat : β_dat ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_sc : β_sc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_rat : β_rat ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_alg : β_alg ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2
  -- Instantiate every family fact at `β`
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, hPs_def⟩, hfrB⟩ :=
    hfr β hβ_fr
  obtain ⟨_, PrLE, ΦLE, PsLE, _, hPELE, hPμLE, _, HΦLE, ⟨ξmLE, hξmLE, hmaxLE, hPsLE⟩, hLEB⟩ :=
    hLE β hβ_LE
  obtain ⟨_, PrLr, ΦLr, PsLr, _, hPELr, hPμLr, hPFLr, HΦLr, ⟨ξmLr, hξmLr, hmaxLr, hPsLr⟩, hLrB⟩ :=
    hLr β hβ_Lr
  obtain ⟨_, PrE, ΦE, hPEE, hPμE, _, HΦE, hEnB⟩ := hEn β hβ_E
  obtain ⟨_, PrRE, ΦRE, PsRE, _, hPERE, hPμRE, hPFRE, HΦRE, ⟨ξmRE, hξmRE, hmaxRE, hPsRE⟩, hrEnB⟩ :=
    hrEn β hβ_rE
  obtain ⟨_, PrCC, ΓCC, ΦCC, hPECC, hPμCC, hPμCC0, hPFCC, HΓCC, HΦCC, hccB⟩ := hcc β hβ_cc
  obtain ⟨_, PrPK, RPK, PsPK, lamS, lamA, hPEPK, hPμPK, hPFPK, _, _, HRPK,
    hEvS, hlamS_neg, _, hSs_sub, hrankS, hdistS, honlyS,
    hEvA, hlamA_bd, _, hSa_sub, hrankA, honlyA,
    hlam_ne, hlamS_in, hlamA_in, hcluster⟩ := hpk β hβ_pk
  obtain ⟨_, _, hpin_in, hpin_nz, hpin_close, _, hFa_strip, hFa_Eint, hFa_Ebd⟩ :=
    hhc β hβ_hc ν hνI
  obtain ⟨hFa_pt, _, _⟩ := hFa_fam β hβ_Fa ν hνI
  obtain ⟨hDFa_int, _⟩ := hDFa_fam β hβ_DFa ν hνI
  obtain ⟨hybox, hyGt⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, _⟩ := hR_fam β hβ_R ν hνI y hybox hyGt
  obtain ⟨ξmD, hξmD, hmaxD, _, _, _, _, hβPD, h5e4, hla, ha3D, hPstarD, _, _, _, _, _⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξmS, hξmS, hmaxS, _, hratioS⟩ := hsc β hβ_sc ν hνI y hybox hyGt
  -- Unify the maximum scale `Ps` across all family calls
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := by
    intro ξ₁ hξ₁ hm₁
    have heq : asmW K K' β ν y ξ₁ = asmW K K' β ν y ξm := le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)
    rw [hPs_def]; unfold asmP; rw [heq]
  have hPs_LE : PsLE = Ps := hPsLE.trans (hPs_eq ξmLE hξmLE hmaxLE)
  have hPs_Lr : PsLr = Ps := hPsLr.trans (hPs_eq ξmLr hξmLr hmaxLr)
  have hPs_RE : PsRE = Ps := hPsRE.trans (hPs_eq ξmRE hξmRE hmaxRE)
  have hPs_D : asmP K K' β ν y ξmD = Ps := hPs_eq ξmD hξmD hmaxD
  have hPs_S : asmP K K' β ν y ξmS = Ps := hPs_eq ξmS hξmS hmaxS
  -- Construct canonical holomorphic compact coupled resolvent `R` for `Pr`
  obtain ⟨R, HR, hRd, hRo, hRc⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  -- Transfer profiles/resolvents to `(Pr, Γ, Φ, R)`
  have hmult_eq : ∀ {m₁ m₂ : Mult}, m₁.f = m₂.f →
      (m₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = m₂.op := by
    intro m₁ m₂ hm
    ext1 g
    apply Lp.ext
    filter_upwards [m₁.op_ae g, m₂.op_ae g] with x h1 h2
    rw [h1, h2, hm]
  have hSE_eq : ∀ {P₁ P₂ : CoupledProfile}, P₁.E = P₂.E →
      (P₁.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₂.SE.op := by
    intro P₁ P₂ hE
    exact hmult_eq (funext fun x => by show Real.sqrt (P₁.E x) = Real.sqrt (P₂.E x); rw [hE])
  have hSr_eq : ∀ {P₁ P₂ : CoupledProfile}, P₁.F = P₂.F →
      ((P₁.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (P₂.Sr hν0).op := by
    intro P₁ P₂ hF'
    exact hmult_eq (funext fun x => by
      show Real.sqrt (ν⁻¹ * P₁.F x) = Real.sqrt (ν⁻¹ * P₂.F x); rw [hF'])
  have hΦ_eq_of : ∀ {V₁ V₂ : Mult} {Φ₁ Φ₂ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)},
      V₁.f = V₂.f →
      IsResolventOn (commonLin ha hν1 hν2.le V₁) (nonEig (commonLin ha hν1 hν2.le V₁)) Φ₁ →
      IsResolventOn (commonLin ha hν1 hν2.le V₂) (nonEig (commonLin ha hν1 hν2.le V₂)) Φ₂ →
      ∀ z ∈ nonEig (commonLin ha hν1 hν2.le V₂), Φ₁ z = Φ₂ z := by
    intro V₁ V₂ Φ₁ Φ₂ hV H₁ H₂ z hz
    have hlin : commonLin ha hν1 hν2.le V₁ = commonLin ha hν1 hν2.le V₂ := by
      apply LinearMap.ext; rintro ⟨u, hu⟩
      show commonOp ha hν1 hν2.le V₁.f V₁.meas V₁.K0 V₁.bound ⟨u, hu⟩ =
        commonOp ha hν1 hν2.le V₂.f V₂.meas V₂.K0 V₂.bound ⟨u, hu⟩
      unfold commonOp; congr 1
      exact congrArg (fun T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => T u) (hmult_eq hV)
    have hz1 : z ∈ nonEig (commonLin ha hν1 hν2.le V₁) := by rwa [hlin]
    apply ContinuousLinearMap.ext; intro g
    have hmem := H₁.mem z hz1 g
    have h1 := H₂.left z hz ⟨Φ₁ z g, hmem⟩
    have h2 : z • Φ₁ z g - (commonLin ha hν1 hν2.le V₂) ⟨Φ₁ z g, hmem⟩ = g := by
      have h2' := H₁.right z hz1 g
      have heq := congrArg (fun L => L ⟨Φ₁ z g, hmem⟩) hlin
      rwa [heq] at h2'
    rw [h2] at h1
    exact h1.symm
  have hSE_E : PrE.SE.op = (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSE_eq (hPEE.trans hPE.symm)
  have hSE_LE : PrLE.SE.op = (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSE_eq (hPELE.trans hPE.symm)
  have hSE_RE : PrRE.SE.op = (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSE_eq (hPERE.trans hPE.symm)
  have hSr_Lr : (PrLr.Sr hν0).op = ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSr_eq (funext fun x => (hPFLr x).trans (hPF x).symm)
  have hSr_RE : (PrRE.Sr hν0).op = ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSr_eq (funext fun x => (hPFRE x).trans (hPF x).symm)
  have hSr_CC : (PrCC.Sr hν0).op = ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hSr_eq (funext fun x => (hPFCC x).trans (hPF x).symm)
  have hME_CC : PrCC.ME.op = (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    hmult_eq (hPECC.trans hPE.symm)
  have hVm_E : PrE.Vm.f = Pr.Vm.f := funext fun x => by
    show PrE.μ - PrE.E x = Pr.μ - Pr.E x; rw [hPEE, hPE, hPμE, hPμ]
  have hVm_LE : PrLE.Vm.f = Pr.Vm.f := funext fun x => by
    show PrLE.μ - PrLE.E x = Pr.μ - Pr.E x; rw [hPELE, hPE, hPμLE, hPμ]
  have hVm_Lr : PrLr.Vm.f = Pr.Vm.f := funext fun x => by
    show PrLr.μ - PrLr.E x = Pr.μ - Pr.E x; rw [hPELr, hPE, hPμLr, hPμ]
  have hVm_RE : PrRE.Vm.f = Pr.Vm.f := funext fun x => by
    show PrRE.μ - PrRE.E x = Pr.μ - Pr.E x; rw [hPERE, hPE, hPμRE, hPμ]
  have hVm_CC : PrCC.Vm.f = Pr.Vm.f := funext fun x => by
    show PrCC.μ - PrCC.E x = Pr.μ - Pr.E x; rw [hPECC, hPE, hPμCC, hPμ]
  have hΦ_E := fun z hz => hΦ_eq_of hVm_E HΦE HΦ z hz
  have hΦ_LE := fun z hz => hΦ_eq_of hVm_LE HΦLE HΦ z hz
  have hΦ_Lr := fun z hz => hΦ_eq_of hVm_Lr HΦLr HΦ z hz
  have hΦ_RE := fun z hz => hΦ_eq_of hVm_RE HΦRE HΦ z hz
  have hΦ_CC := fun z hz => hΦ_eq_of hVm_CC HΦCC HΦ z hz
  have hΓ_CC : ∀ z ∈ nonEig (ouGenLin ha), ΓCC z = Γ z := fun z hz => by
    ext1 g; exact (HΓ.left z hz ⟨ΓCC z g, HΓCC.mem z hz g⟩).symm.trans
      (congrArg (Γ z) (HΓCC.right z hz g))
  -- Identify `coupledLin` for `PrCC`, `PrPK`, and `Pr`
  have h𝓛_eq_of : ∀ Qp : CoupledProfile,
      Qp.E = profE K K' β ν y → Qp.μ = mMu K ν a y.2.2.1 →
      (∀ x, Qp.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) →
      coupledLin ha hν1 hν2.le Qp.Vm Qp.Bm (Qp.Cm hν0) (Qp.Rm hν0) =
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := by
    intro Qp hQE hQμ hQF
    apply LinearMap.ext; rintro ⟨u, hu⟩
    apply Prod.ext
    · show commonOp ha hν1 hν2.le Qp.Vm.f Qp.Vm.meas Qp.Vm.K0 Qp.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (Qp.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u.2 =
        commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (Pr.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) u.2
      have hV : Qp.Vm.f = Pr.Vm.f := funext fun x => by
        show Qp.μ - Qp.E x = Pr.μ - Pr.E x; rw [hQE, hPE, hQμ, hPμ]
      have hB : Qp.Bm.f = Pr.Bm.f := funext fun x => by
        show -Qp.F x = -Pr.F x; rw [hQF x, hPF x]
      have hc1 : commonOp ha hν1 hν2.le Qp.Vm.f Qp.Vm.meas Qp.Vm.K0 Qp.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ =
          commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ := by
        unfold commonOp; congr 1
        exact congrArg (fun T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => T u.1)
          (hmult_eq hV)
      rw [hc1, hmult_eq hB]
    · show ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
          ((Qp.Cm hν0).op u.1 + (Qp.Rm hν0).op u.2) =
        ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
          ((Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op u.2)
      have hC : (Qp.Cm hν0).f = (Pr.Cm hν0).f := funext fun x => by
        show ν⁻¹ * Qp.E x = ν⁻¹ * Pr.E x; rw [hQE, hPE]
      have hR' : (Qp.Rm hν0).f = (Pr.Rm hν0).f := funext fun x => by
        show ν⁻¹ * Qp.F x = ν⁻¹ * Pr.F x; rw [hQF x, hPF x]
      rw [hmult_eq hC, hmult_eq hR']
  have h𝓛_CC := h𝓛_eq_of PrCC hPECC hPμCC hPFCC
  have h𝓛_PK := h𝓛_eq_of PrPK hPEPK hPμPK hPFPK
  have hR_PK : ∀ z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      RPK z = R z := by
    intro z hz
    have hz' : z ∈ nonEig (coupledLin ha hν1 hν2.le PrPK.Vm PrPK.Bm (PrPK.Cm hν0) (PrPK.Rm hν0)) := by
      rwa [h𝓛_PK]
    apply ContinuousLinearMap.ext; intro g
    have hmem : RPK z g ∈ (ouDomain ha).prod (ouDomain ha) := HRPK.mem z hz' g
    have h1 := HR.left z hz ⟨RPK z g, hmem⟩
    have h2 : z • RPK z g - (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ⟨RPK z g, hmem⟩ = g := by
      have h2' := HRPK.right z hz' g
      have heq := congrArg (fun L => L ⟨RPK z g, hmem⟩) h𝓛_PK
      rwa [heq] at h2'
    rw [h2] at h1
    exact h1.symm
  -- Numerical inequalities for `a, P, Ps, β`
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_alg))
  have hβ_expA : Real.exp A_geom ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hβ_alg
  have ha_geom : A_geom ≤ a :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_expA).trans hla
  have hβ_2Pkill : 2 * P_kill ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβP : β ≤ Ps := by rw [← hPs_D]; exact hβPD
  have ha3 : a ≤ 3 * Real.log Ps := by rw [← hPs_D]; exact ha3D
  have hPstar_le : P ≤ 2 * Ps := by rw [← hPs_D]; exact hPstarD
  have hratio_Ps : |Ps / P - 1| ≤ min (1 / (8 * (M₁ + 1))) (1 / 2) := by
    rw [← hPs_S]
    exact hratioS.trans
      ((mul_le_mul_of_nonneg_left Fa_facts.hεβ (by positivity)).trans (hrat_ev β hβ_rat))
  have hratio_M : |Ps / P - 1| ≤ 1 / (8 * (M₁ + 1)) := hratio_Ps.trans (min_le_left _ _)
  have hratio_half : |Ps / P - 1| ≤ 1 / 2 := hratio_Ps.trans (min_le_right _ _)
  have hP0 : 0 < P := Fa_facts.Pb_pos
  have hPs_le_2P : Ps ≤ 2 * P := by
    have h1 := (abs_le.mp hratio_half).2
    have h2 : Ps / P ≤ 2 := by linarith only [h1]
    exact (div_le_iff₀ hP0).mp h2
  have hPs_16 : 16 ≤ Ps := by linarith only [hPkill16, hβ_2Pkill, hβP]
  have hP_16 : 16 ≤ P := by linarith only [hPkill16, hβ_2Pkill, hβP, hPs_le_2P]
  have hP1 : 1 ≤ P := by linarith only [hP_16]
  have hPkill_Ps : P_kill ≤ Ps := by linarith only [hPkill16, hβ_2Pkill, hβP]
  have hμ0 : 0 ≤ Pr.μ := by rw [hPμ, ← hPμCC]; exact hPμCC0.1
  have hμ1 : Pr.μ ≤ 1 := by
    rw [hPμ, ← hPμCC]
    exact hPμCC0.2.trans (by linarith only [hν1])
  -- Central circle lies in `nonEig 𝓛` and `sphere 0 (ρa) ⊆ nonEig 𝓛`
  have hS_sub : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro z hz
    have h1 := (hccB z hz).1
    rwa [h𝓛_CC] at h1
  -- Central cluster splitting `Π = Π_s + Π_amp`
  set c₁ : ℂ := pocketZ0 a ν
  set r₁ : ℝ := 1 / 4 * ‖c₁‖
  set r₂ : ℝ := 2 * a * pocketN0 / kumG (a / 2)
  set projS := rieszP R c₁ r₁
  set projA := rieszP R 0 r₂
  have hρa_pos : 0 < ρ * a := by positivity
  obtain ⟨hg1, hg2, hg3⟩ := hgeom a ha_geom
  have hr₁_pos : 0 < r₁ := by
    have h1 : 0 < 2 * a * pocketN0 / kumG (a / 2) := by
      have hN4 : (0 : ℝ) < pocketN0 := by linarith [four_le_pocketN0]
      have hkum : 0 < kumG (a / 2) := kumG_pos (by positivity)
      positivity
    dsimp only [r₁, c₁]; linarith only [h1, hg3]
  have hr₂_pos : 0 < r₂ := by
    have hN4 : (0 : ℝ) < pocketN0 := by linarith [four_le_pocketN0]
    have hkum : 0 < kumG (a / 2) := kumG_pos (by positivity)
    positivity
  have hS1_sub : sphere c₁ r₁ ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro z hz; have := hSs_sub hz; rwa [h𝓛_PK] at this
  have hS2_sub : sphere (0 : ℂ) r₂ ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro z hz; have := hSa_sub hz; rwa [h𝓛_PK] at this
  have hPs_eq' : projS = rieszP RPK c₁ r₁ := by
    unfold projS rieszP cInt
    congr 1
    refine circleIntegral.integral_congr hr₁_pos.le fun w hw => ?_
    rw [hR_PK w (hS1_sub hw)]
  have hPa_eq' : projA = rieszP RPK 0 r₂ := by
    unfold projA rieszP cInt
    congr 1
    refine circleIntegral.integral_congr hr₂_pos.le fun w hw => ?_
    rw [hR_PK w (hS2_sub hw)]
  have hP_split : rieszP R 0 (ρ * a) = projS + projA := by
    refine rieszP_split HR hRo hRd hRc hρa_pos hr₁_pos hr₂_pos hS_sub hS1_sub hS2_sub ?_ ?_ ?_ ?_
    · intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - c₁‖ + ‖c₁‖ := by
        have := norm_add_le (w - c₁) c₁; simpa only [sub_add_cancel] using this
      dsimp only [r₁, c₁] at hw ⊢
      linarith only [htri, hw, hg1]
    · intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff]; dsimp only [r₂] at hw; linarith only [hw, hg2]
    · rw [dist_zero_right]; dsimp only [r₁, r₂, c₁]; linarith only [hg3]
    · intro u lam hu hTu hdist
      rw [dist_zero_right] at hdist
      have hTu' : coupledOp ha hν1 hν2.le PrPK.Vm PrPK.Bm (PrPK.Cm hν0) (PrPK.Rm hν0) u =
          lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
        have h1 := congrArg (fun L => L u) h𝓛_PK
        exact h1.trans hTu
      rcases hcluster u lam hu hTu' hdist with rfl | rfl
      · exact Or.inl hdistS
      · exact Or.inr (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_bd)
  -- Reference column `F_a ∈ pairFormDomain` and `‖F_a‖_{Y₀} ≤ CFa * P`
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := refCol_pairFormDomain Fa_facts hFa_pt hDFa_int
  have hFa_y0 : R10.y0Norm ha Pr P M₁
      (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤ CFa * P :=
    refCol_y0Norm_le Pr Fa_facts hChc0 hPE hFa_dom hFa_rep1 hFa_rep2 hFa_strip hFa_Eint hFa_Ebd
  -- Observation strip inclusion `obsStrip P M₁ ⊆ obsStrip Ps (M₁ + 1)`
  have hstrip_sub : R10.obsStrip P M₁ ⊆ R10.obsStrip Ps (M₁ + 1) :=
    obsStrip_Pstar_subset_Ps hP_16 hPs_16 hM₁_ge1 hPstar_le hratio_M
  -- Pin normalization lower bound `1 / 2 ≤ |pinNormDenom ω P w'|`
  have hpin_half : 1 / 2 ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| := by
    have h1 := (abs_le.mp hpin_close).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω P (asmW' K K' β ν y) := by
      show 1 / 2 ≤ pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2); linarith only [h1]
    exact h2.trans (le_abs_self _)
  -- Contour bounds on `Γ_ρ = sphere 0 (ρ * a)` (proved on the wider strip `M₁ ≥ M`!)
  have hcontour_M1 : ∀ z ∈ sphere (0 : ℂ) (ρ * a), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖R z (R10.burnSource ν Pr h)‖ ≤ C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.pairFormDomain ha (R z (R10.burnSource ν Pr h)) ∧
      R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) ≤ C_sup * a ^ D_mix * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr h)).1‖ ≤ C_E * a ^ D_mix * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖ ≤
        C_pin * a ^ D_mix / P * ‖h‖ := by
    intro z hz h
    have hzr : ‖z‖ = ρ * a := mem_sphere_zero_iff_norm.mp hz
    obtain ⟨hz8, hz0, hzΓ, hzΦ, hbr, hfrE_z, hfrr_z, hsamp_z⟩ := hfrB z hzr
    have hzR := hS_sub hz
    obtain ⟨_, hu_cc, hW_cc⟩ := hccB z hz
    have hschur_eq : schurOp (PrCC.Sr hν0) PrCC.ME (ΓCC z) (ΦCC z) =
        schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
      unfold schurOp
      rw [hSr_CC, hME_CC, hΓ_CC z hzΓ, ← hΦ_CC z hzΦ]
    rw [hschur_eq] at hu_cc hW_cc
    obtain ⟨_, hΦE_raw, hEΦE_raw, _⟩ := hEnB z hzr
    have hΦE_z : ‖(Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        CE / Real.sqrt a := by
      rw [← hSE_E, ← hΦ_E z hzΦ]; exact hΦE_raw
    have hEΦE_z : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ CE := by
      rw [← hSE_E, ← hΦ_E z hzΦ]; exact hEΦE_raw
    obtain ⟨⟨hΦr_hs, hΦr_bd⟩, ⟨hEΦr_hs, hEΦr_bd⟩, _⟩ := hrEnB z hzr
    have hΦr_z : ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        CrHS * a ^ DrHS / Real.sqrt Ps := by
      rw [← hSr_RE, ← hΦ_RE z hzΦ, ← hPs_RE]
      exact (BasisTrace.IsHS.norm_le (hermiteBasis ha) hΦr_hs).trans hΦr_bd
    have hEΦr_z : ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ CrHS * a ^ DrHS := by
      rw [← hSE_RE, ← hSr_RE, ← hΦ_RE z hzΦ]
      exact (BasisTrace.IsHS.norm_le (hermiteBasis ha) hEΦr_hs).trans hEΦr_bd
    have hlocE_z : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ ≤
          (CLE * a) * ‖h'‖ := by
      intro h' x hx
      obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp (hstrip_sub hx)
      have hb := hLEB z hzr h' η (by rw [hPs_LE]; exact hη)
      rw [hPs_LE, hSE_LE, hΦ_LE z hzΦ] at hb
      exact hb
    have hlocr_z : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ ≤
          (CLr * a) * ‖h'‖ := by
      intro h' x hx
      obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp (hstrip_sub hx)
      have hb := hLrB z hzr h' η (by rw [hPs_Lr]; exact hη)
      rw [hPs_Lr, hSr_Lr, hΦ_Lr z hzΦ] at hb
      exact hb
    have hfrE_M1 : ∀ h' : Lp ℂ 2 (ouMeasure a),
        frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) ∈
          formDomain ha ∧
        ∀ x ∈ R10.obsStrip P M₁,
          ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
            (Cfr * a ^ Dfr) * ‖h'‖ := fun h' =>
      ⟨(hfrE_z h').1, fun x hx => (hfrE_z h').2 x (hstrip_sub hx)⟩
    have hfrr_M1 : ∀ h' : Lp ℂ 2 (ouMeasure a),
        frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) ∈
          formDomain ha ∧
        ∀ x ∈ R10.obsStrip P M₁,
          ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
            (Cfr * a ^ Dfr) * ‖h'‖ := fun h' =>
      ⟨(hfrr_z h').1, fun x hx => (hfrr_z h').2 x (hstrip_sub hx)⟩
    obtain ⟨hamb_pt, hdom_pt, hsup_pt, hE_pt⟩ :=
      burnlow_contour_at Pr ha1 hν1 hν2.le hν0 hρ0 hρ1 hP0 hz8 hz0 hzr hμ0 hμ1 HΓ HΦ HR
        hzΓ hzΦ hzR hu_cc hbr (by positivity) hW_cc (by positivity) hsamp_z
        hCE0 hΦE_z hEΦE_z (by positivity) hΦr_z (by positivity) hEΦr_z
        (by positivity) hlocE_z (by positivity) hlocr_z
        (by positivity) hfrE_M1 (by positivity) hfrr_M1 h
    -- Simplify ambient prefactor using `hkill`
    have hcorr_le : CrHS * a ^ DrHS / Real.sqrt Ps *
        (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr)) ≤ 1 / Real.sqrt a := by
      have ha_pos : 0 < a := ha
      have e : CrHS * a ^ DrHS / Real.sqrt Ps * (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr)) =
          CrHS * Cp_c * a ^ (DrHS + Dp) / Real.sqrt Ps := by
        have h1 : a ^ DrHS * a ^ 2 * a ^ Dfr = a ^ (DrHS + Dp) := by
          rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_add ha_pos,
            ← Real.rpow_add ha_pos, hDpdef]; congr 1; ring
        calc CrHS * a ^ DrHS / Real.sqrt Ps * (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr))
            = CrHS * (2 * CW_c * Cfr) * (a ^ DrHS * a ^ 2 * a ^ Dfr) / Real.sqrt Ps := by ring
          _ = CrHS * Cp_c * a ^ (DrHS + Dp) / Real.sqrt Ps := by rw [h1, hCp_cdef]
      rw [e]
      exact hkill a Ps hPkill_Ps ha1 ha3
    have hamb_fin : ‖R z (R10.burnSource ν Pr h)‖ ≤ C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      have ha_pos : 0 < a := ha
      have hsq_eq : a ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt a := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg ha_pos.le, one_div, one_div]
      rw [hsq_eq]
      refine hamb_pt.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      have h1 : CE / Real.sqrt a + CrHS * a ^ DrHS / Real.sqrt Ps *
          (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr)) ≤ (CE + 1) * (1 / Real.sqrt a) := by
        calc _ ≤ CE / Real.sqrt a + 1 / Real.sqrt a := by linarith only [hcorr_le]
          _ = (CE + 1) * (1 / Real.sqrt a) := by ring
      have h2 : (4 + 2 / ρ) * (2 * (CE / Real.sqrt a) +
          CrHS * a ^ DrHS / Real.sqrt Ps * (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr))) ≤
          (4 + 2 / ρ) * (2 * CE + 1) * (1 / Real.sqrt a) := by
        calc _ ≤ (4 + 2 / ρ) * (2 * (CE / Real.sqrt a) + 1 / Real.sqrt a) :=
              mul_le_mul_of_nonneg_left (by linarith only [hcorr_le]) (by positivity)
          _ = (4 + 2 / ρ) * (2 * CE + 1) * (1 / Real.sqrt a) := by ring
      have hmax : max (CE / Real.sqrt a + CrHS * a ^ DrHS / Real.sqrt Ps *
            (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr)))
          ((4 + 2 / ρ) * (2 * (CE / Real.sqrt a) +
            CrHS * a ^ DrHS / Real.sqrt Ps * (2 * (CW_c * a ^ 2) * (Cfr * a ^ Dfr)))) ≤
          max (CE + 1) ((4 + 2 / ρ) * (2 * CE + 1)) * (1 / Real.sqrt a) :=
        max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      exact hmax.trans (mul_le_mul_of_nonneg_right (by rw [hCambdef]; linarith only []) (by positivity))
    -- Simplify polynomial prefactors for `stripSup` and `√E`
    obtain ⟨hpoly_sup, hpoly_E, _⟩ :=
      burnlow_theorem_poly_arith (P := P) (CFa := CFa) ha1 hP1 hρ0 hρ1 hCW_c.le hCfr0 hDfr0 hCE0
        hCrHS0 hDrHS0 hCLE0 hCLr0 hCfr0 hDfr0 hCpinc0 (by rw [hCFadef]; positivity)
    have hsup_fin : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) ≤
        C_sup * a ^ D_mix * ‖h‖ :=
      hsup_pt.trans (mul_le_mul_of_nonneg_right hpoly_sup (norm_nonneg h))
    have hE_fin : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr h)).1‖ ≤ C_E * a ^ D_mix * ‖h‖ :=
      hE_pt.trans (mul_le_mul_of_nonneg_right hpoly_E (norm_nonneg h))
    -- Pin bound on `Γ_ρ`
    have hpin_fin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖ ≤
        C_pin * a ^ D_mix / P * ‖h‖ := by
      have hpin_b := R10.pinX_bound_of_stripSup (ha := ha) (ω := ω) (w' := asmW' K K' β ν y)
        (P := P) (M := M₁) hP0 hω hωs (fun x hx => (hpin_in x hx).1)
        (fun x hx => ⟨(hpin_in x hx).1.le, (hpin_in x hx).2⟩) hdom_pt
      have hinv_le : |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith only [hpin_half]) two_pos]; linarith only [hpin_half]
      have hc_le : |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ *
          |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ Cpin_c := by
        rw [hCpincdef, mul_assoc]
        exact mul_le_mul_of_nonneg_right hinv_le
          (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _))
      have hCsup_le : C_sup ≤ C_mix := by
        rw [hCmixdef]; linarith only [show 0 ≤ C_E by rw [hCEdef]; positivity]
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖
          ≤ (|R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ *
              |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / P *
              R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) := hpin_b
        _ ≤ (Cpin_c / P) * (C_mix * a ^ D_mix * ‖h‖) :=
            mul_le_mul (div_le_div_of_nonneg_right hc_le hP0.le)
              (hsup_fin.trans (by gcongr)) (R10.stripSup_nonneg _ _ _ _) (by positivity)
        _ = C_pin * a ^ D_mix / P * ‖h‖ := by rw [hCpindef]; ring
    exact ⟨hamb_fin, hdom_pt, hsup_fin, hE_fin, hpin_fin⟩
  -- Monotonicity of `stripSup` and `y0Norm` from `M₁` down to `M`
  have hM_mono : ∀ {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      R10.pairFormDomain ha U → R10.y0Norm ha Pr P M U ≤ R10.y0Norm ha Pr P M₁ U := by
    intro U hU
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M U ≤ R10.stripSup ha P M₁ U :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx)⟩
    linarith only [hs]
  -- Half-disc bounds via `cauchyRes_halfDisc_bounds` (on the wider strip `M₁`)
  have hhalf_M1 : ∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h)‖ ≤ 2 * C_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.pairFormDomain ha (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h)) ∧
      R10.y0Norm ha Pr P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h)) ≤
        2 * C_mix * a ^ D_mix * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))‖ ≤
        2 * C_pin * a ^ D_mix / P * ‖h‖ := by
    intro z hz h
    have hha : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
    obtain ⟨h1, h2, _, _, h5, h6⟩ :=
      cauchyRes_halfDisc_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos HR hS_sub
        (hRd.continuousOn.mono hS_sub)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => (hcontour_M1 w hw h).1)
        (fun w hw => (hcontour_M1 w hw h).2.2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.2.2) hz
    refine ⟨by linarith only [h1], h2, ?_, ?_⟩
    · calc R10.y0Norm ha Pr P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))
          ≤ 2 * (C_sup * a ^ D_mix * ‖h‖ + C_E * a ^ D_mix * ‖h‖) := h5
        _ = 2 * C_mix * a ^ D_mix * ‖h‖ := by rw [hCmixdef]; ring
    · calc _ ≤ 2 * (C_pin * a ^ D_mix / P * ‖h‖) := h6
        _ = 2 * C_pin * a ^ D_mix / P * ‖h‖ := by ring
  -- Reduced inverse package
  obtain ⟨h𝒯_right, h𝒯_left, hTP, hPT⟩ := redInv_package HR hRo hRd hρa_pos hS_sub
  -- Assemble the final witness!
  refine ⟨ha, Pr, R, lamS, lamA, projS, projA, hPE, hPμ, hPF, HR,
    hS_sub, hlam_ne, hlamS_in, hlamA_in, hP_split,
    by rw [hPs_eq']; exact hrankS, by rw [hPa_eq']; exact hrankA,
    ?_, ?_, cauchyRes_zero_eq_neg_redInv R (ρ * a),
    fun g => by
      obtain ⟨hd, heq⟩ := h𝒯_right g
      exact ⟨hd, by simpa only [sub_apply, one_apply_eq_self] using heq⟩,
    fun u => by
      simpa only [sub_apply, one_apply_eq_self] using h𝒯_left u,
    hTP, hPT, hpin_nz, hFa_dom, ?_, ?_, ?_, ?_⟩
  · -- Analyticity of `SQ` on `ball 0 (ρ * a)`
    intro z hz
    have hns : z ∉ sphere (0 : ℂ) (ρ * a) := fun h => by
      rw [mem_sphere_zero_iff_norm] at h; rw [mem_ball_zero_iff] at hz; linarith only [h, hz]
    exact (differentiableAt_cauchyRes hρa_pos.le (hRd.continuousOn.mono hS_sub) hns).differentiableWithinAt
  · -- `SQ z = R z * Q` for `z ∈ ball 0 (ρ * a) ∩ nonEig 𝓛`
    intro z hz hzU
    rw [mul_sub, mul_one]
    exact (resolvent_sub_rieszP HR hρa_pos hS_sub (hRd.continuousOn.mono hS_sub)
      (mem_ball.mp hz) hzU).symm
  · -- Contour bounds on `Γ_ρ` (at width `M`)
    intro z hz h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcontour_M1 z hz h
    refine ⟨h1, h2, (hM_mono h2).trans ?_, h5⟩
    unfold R10.y0Norm; rw [hCmixdef]; linarith only [h3, h4]
  · -- Half-disc bounds for `SQ z (C_r h)` (at width `M`)
    intro z hz h
    obtain ⟨h1, h2, h3, h4⟩ := hhalf_M1 z hz h
    exact ⟨h1, h2, (hM_mono h2).trans h3, h4⟩
  · -- Reduced inverse `𝒯 (C_r h)` bounds (specializing `z = 0` via `SQ 0 = -𝒯`)
    intro h
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (ρ * a / 2) :=
      mem_closedBall_self (by positivity)
    obtain ⟨h1, h2, h3, h4⟩ := hhalf_M1 0 h0 h
    have heq : redInv R (ρ * a) (R10.burnSource ν Pr h) =
        -(cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h)) := by
      rw [cauchyRes_zero_eq_neg_redInv, neg_apply, neg_neg]
    rw [heq]
    have h2' : R10.pairFormDomain ha (-(cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h))) := h2.neg
    have hneg_y0 : R10.y0Norm ha Pr P M₁ (-(cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h))) ≤
        R10.y0Norm ha Pr P M₁ (cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h)) := by
      have hsm := R10.y0Norm_smul_le (Pr := Pr) (P := P) (M := M₁) hP0 (-1 : ℂ) h2
      simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using hsm
    refine ⟨by rwa [norm_neg], h2',
      (hM_mono h2').trans (hneg_y0.trans h3), ?_⟩
    have hpn : R10.pinX ha ω P (asmW' K K' β ν y)
        (-(cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h))) =
        -R10.pinX ha ω P (asmW' K K' β ν y)
          (cauchyRes R 0 (ρ * a) 0 (R10.burnSource ν Pr h)) := by
      have hsm := R10.pinX_smul (ha := ha) (ω := ω) (w' := asmW' K K' β ν y)
        hP0 hω hωs (-1 : ℂ) h2.2
      simpa only [neg_one_smul, neg_one_mul] using hsm
    rw [hpn, norm_neg]
    exact h4
  · -- Fixed-low filter `(W_z, k_z, v_z)` on `|z| ≤ ρa/2`
    intro z hz h
    obtain ⟨_, h2, h3, h4⟩ := hhalf_M1 z hz h
    have hzn : ‖z‖ ≤ ρ * a / 2 := mem_closedBall_zero_iff.mp hz
    have ha_le_P : a ≤ P := by
      obtain ⟨hPlo, _⟩ := Pstar_bounds ha1
      have hexp : a ≤ Real.exp (a / 2) := by
        have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity)
        have ha50 : 50000 ≤ a := h5e4
        nlinarith only [h2, ha50]
      have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      have : a ≤ Real.sqrt a * Real.exp (a / 2) := by nlinarith only [hexp, hsa, ha1]
      linarith only [hPlo, this]
    have hP_rat : ‖(P : ℂ) / (z + (P : ℂ))‖ ≤ 2 := by
      have hden : P / 2 ≤ ‖z + (P : ℂ)‖ := by
        have h1 := norm_sub_norm_le (P : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
          add_comm] at h1
        nlinarith only [h1, hzn, hρ1, ha_le_P, ha]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
        div_le_iff₀ (by linarith only [hden, hP0])]
      linarith only [hden]
    have hflt_mono : R10.y0C2Norm ha Pr P M
        (R10.filterTriple ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) z
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))) ≤
        R10.y0C2Norm ha Pr P M₁
        (R10.filterTriple ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) z
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))) := by
      unfold R10.y0C2Norm R10.filterTriple
      dsimp only
      have hW_dom : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) z
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))) := h2.sub (hFa_dom.smul _)
      linarith only [hM_mono hW_dom]
    have hflt_M1 := R10.y0C2Norm_filterTriple_le (Pr := Pr) (ω := ω) (w' := asmW' K K' β ν y)
      (P := P) (M := M₁) hP0 hFa_dom h2 z
    obtain ⟨_, _, hpoly_filt⟩ :=
      burnlow_theorem_poly_arith (P := P) (CFa := CFa) ha1 hP1 hρ0 hρ1 hCW_c.le hCfr0 hDfr0 hCE0
        hCrHS0 hDrHS0 hCLE0 hCLr0 hCfr0 hDfr0 hCpinc0 (by rw [hCFadef]; positivity)
    refine hflt_mono.trans (hflt_M1.trans ?_)
    have hterm2 : ‖(P : ℂ) / (z + (P : ℂ))‖ *
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))‖ *
        (R10.y0Norm ha Pr P M₁ (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) + 1 + ‖z‖) ≤
        2 * (2 * C_pin * a ^ D_mix / P * ‖h‖) * (CFa * P + 1 + ρ * a / 2) := by
      have h1 : ‖(P : ℂ) / (z + (P : ℂ))‖ *
          ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr h))‖ ≤
          2 * (2 * C_pin * a ^ D_mix / P * ‖h‖) :=
        mul_le_mul hP_rat h4 (norm_nonneg _) zero_le_two
      have h2' : R10.y0Norm ha Pr P M₁ (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) + 1 + ‖z‖ ≤
          CFa * P + 1 + ρ * a / 2 := by
        linarith only [hFa_y0, hzn]
      have hnonneg : 0 ≤ R10.y0Norm ha Pr P M₁
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) + 1 + ‖z‖ := by
        have h0 := R10.y0Norm_nonneg ha Pr P M₁
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y))
        linarith only [h0, norm_nonneg z]
      exact mul_le_mul h1 h2' hnonneg (by positivity)
    have hcomb : 2 * C_mix * a ^ D_mix * ‖h‖ +
        2 * (2 * C_pin * a ^ D_mix / P * ‖h‖) * (CFa * P + 1 + ρ * a / 2) =
        (2 * (C_mix * a ^ D_mix) +
          2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2)) * ‖h‖ := by ring
    calc _ ≤ 2 * C_mix * a ^ D_mix * ‖h‖ +
            2 * (2 * C_pin * a ^ D_mix / P * ‖h‖) * (CFa * P + 1 + ρ * a / 2) :=
          add_le_add h3 hterm2
      _ = (2 * (C_mix * a ^ D_mix) +
            2 * (2 * (C_pin * a ^ D_mix / P)) * (CFa * P + 1 + ρ * a / 2)) * ‖h‖ := hcomb
      _ ≤ (C_filt * a ^ D_filt) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hpoly_filt (norm_nonneg h)

end BurnLowTheoremFamily

end ThermoBlowup.BurnRows
