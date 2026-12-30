/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6a2: Prepared Intermediate Sector Rows (`preinterv4:ambient`, `preinterv4:pin`, `preinterv4:sector`)

Proves the three sector prepared-row results of paper Section `preinterv4` for the constructed
cold family (`hF : ColdFamily K K'`), PLUS two reusable engines imported by `BurnRows6a.lean`
(`preinterv4:transition`):

1. **`prepared_elim_eq_sector` & `preinterv4_ambient_family`** (**Lemma `preinterv4:ambient`**,
   paper lines 13548–13567): on the wider sector `Re z ≥ -σ |z|` (`σ ∈ [0, 1/192]`),
   `A₀ a² ≤ |z| ≤ P_s² / a¹²`, proves for every prepared input `g`:
   * ambient gain `‖R z g‖_{X²} ≤ C_amb a^{D_amb} / (|z| √P)` (`preinterv4:ambient-est`),
   * local bound `‖(R z g)(x)‖ ≤ C_loc a^{D_loc} / |z|` on `[0, x(K_w log P_s) + c_adj / √|z|]`
     (covering `I_{K_w}` and both adjoining intervals of length `c_adj / √|z|`, `preinterv4:local`),
   * phase bound `|ℓ (R z g)| ≤ C_pin a^{D_pin} / (P |z|)` (`preinterv4:phase`),
   * plus the weighted fuel bound `a^{-1/4} ‖√E (R z g).1‖ ≤ C_SE a^{D_SE} (1 / √(|z| P) + 1 / |z|)`.
2. **`pre_pin_core_point`** (reusable Steps 2–5 engine using `BurnRows6a1.preinter_step2_sector`,
   `BurnRows3c.coarse_bound_on_three`, `prelow_step3_and_4_point`, `prelow_step5_weighted_fuel`)
   and **`preinterv4_pin_family`** (**Lemma `preinterv4:pin`**, paper lines 13675–13681):
   on the sector with `|z| ≤ P`, proves `‖Q_p (R z g)‖_{Y₀} ≤ C_Q a^{D_Q} / P`.
3. **`cauchyRes_pinProj_out_bounds`** (reusable exterior contour transfer for `Q_p` and `ℓ` without
   losing `P` on `F_a`) and **`preinterv4_sector_family`** (**Theorem `preinterv4:sector`**,
   paper lines 13863–13883):
   * unprojected & centrally reduced bounds on the wider sector,
   * filtered outputs `‖W_z‖_{Y₀} + |k_z| + |v_z| ≤ C_filt a^{D_filt} / P`,
   * spectral derivatives `j : ℕ` (`j = 0, 1, 2`) on `Re z ≥ -(1/384)|z|`,
     `2 A₀ a² ≤ |z| ≤ P_s² / (2 a¹²)` with factor `|z|^{-j}`.
-/
import ThermoBlowup.BurnRows6a1
import ThermoBlowup.BurnRows3
import ThermoBlowup.BurnRows4

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.AgmonScalar ThermoBlowup.SectorFrame ThermoBlowup.GreenIdent
  ThermoBlowup.R10 ThermoBlowup.SpecChain

/-! ### Section 1: Exact prepared elimination, `v₀`/`h` bounds, and `CutRows` column bounds -/

section PreInterAmbientAt

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Exact elimination identity for an arbitrary source `g : 𝓗 × 𝓗` on the sector**
(paper lines 13570–13595): writing `v₀ = Γ_z g.2 + ν⁻¹ (Γ_z g.1 - B_z (Φ_z g.1))` and
`h = (1 - S_z)⁻¹ (√r v₀)`, the coupled resolvent satisfies
`(R z g).1 = Φ_z g.1 - ν Φ_z (√r h)` and `(R z g).2 = v₀ + B_z (Φ_z (√r h))`. -/
theorem prepared_elim_eq_sector (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν0 : 0 < ν) {z : ℂ} (hΓ : (thermalData ha).Good z)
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
    (hbr : ∀ f : 𝓗, Γ z (f - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z f)) =
      frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z f))
    (g : 𝓗 × 𝓗) :
    let v₀ : 𝓗 := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))
    let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
    let h : 𝓗 := W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀)
    (R z g).1 = Φ z g.1 - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h) ∧
    (R z g).2 = v₀ + frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) := by
  intro v₀ W h
  have hR_eq := coupled_eq_elimSol Pr ha hν1 hν2 hν0 HΓ HΦ HR hzΓ hzΦ hzR hu
  have hΓE : Γ z ((Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)) =
      Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) := by
    have h1 := hbr g.1
    rw [map_sub] at h1
    exact eq_sub_of_add_eq (by rw [← h1, add_sub_cancel])
  have hΓx0 : Γ z (elimX0 ν Pr.ME (Φ z) g) = v₀ := by
    change Γ z (g.2 + ((ν : ℂ)⁻¹) • (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)) = v₀
    rw [map_add, map_smul, hΓE]
  have hh_eq : elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g = h := by
    show W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (Γ z (elimX0 ν Pr.ME (Φ z) g))) = h
    rw [hΓx0]
  rw [hR_eq]
  constructor
  · show Φ z (g.1 - (ν : ℂ) • ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
        (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g)) = _
    rw [hh_eq, map_sub, map_smul]
  · show Γ z (elimX0 ν Pr.ME (Φ z) g +
        (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g) -
          (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
            (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g))))) = _
    rw [hh_eq, map_add, hΓx0, hbr]

/-- Local helper: extract `∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(g.1 : ℝ → ℂ) y‖ ≤ N` and same for `g.2`
from `R10.PreparedLow`. -/
lemma preparedLow_ae_three {P H J Kg N : ℝ} {g : 𝓗 × 𝓗}
    (hg : R10.PreparedLow P H J Kg N g) :
    (∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(g.1 : ℝ → ℂ) y‖ ≤ N) ∧
    (∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(g.2 : ℝ → ℂ) y‖ ≤ N) := by
  obtain ⟨gu, gv, -, -, hgu, hgv, hg3, -⟩ := hg.exists_rep
  have hpos : ∀ᵐ y ∂(ouMeasure a), 0 < y :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  constructor
  · filter_upwards [hgu, hpos] with y h1 h2 h3
    rw [h1]; exact (hg3 y ⟨h2.le, h3⟩).1
  · filter_upwards [hgv, hpos] with y h1 h2 h3
    rw [h1]; exact (hg3 y ⟨h2.le, h3⟩).2

/-- Public clone of `BurnRows4a.cutRows_Krow_bound`: for `C : CutRows a` with `Z ≤ (KW + 1) * a`
and `εE = 1 / Ps ^ 26`, bounds `C.Krow Λ ≤ C_K * √Λ * √a / √Ps`. -/
lemma cutRows_Krow_le {a ν Ps KW Λ : ℝ} (C : CutRows a)
    (ha1 : 1 ≤ a) (hν0 : 0 < ν) (hPs1 : 1 ≤ Ps) (hΛ0 : 0 ≤ Λ)
    (hDν : C.D.ν = ν) (hNP : C.N.P = Ps) (hCtr : C.N.Ctr = 1606)
    (hε : C.εE = 1 / Ps ^ 26) (_hZ0 : 0 ≤ C.Z) (hZ : C.Z ≤ (KW + 1) * a) (hKW : 0 ≤ KW + 1) :
    let C_K : ℝ := Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
      (1 + Real.exp 768) * 128
    C.Krow Λ ≤ C_K * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by
  intro C_K
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  have hPs0 : 0 < Ps := lt_of_lt_of_le one_pos hPs1
  have hsa1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  have hR1 : 1 ≤ Real.sqrt ‖C.N.z‖ := Real.one_le_sqrt.mpr (by linarith [C.hR4225])
  have hCc : C.Ccold Λ ≤ 128 * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by
    unfold CutRows.Ccold
    have hxc1 : C.xc ≤ 1 := C.xc_le_one
    have hP26 : 1 / Ps ^ 26 ≤ 1 / Ps := by
      rw [div_le_div_iff₀ (pow_pos hPs0 26) hPs0, one_mul, one_mul]
      exact le_self_pow₀ hPs1 (by norm_num)
    have hrad : Λ * C.εE * C.xc ≤ Λ / Ps := by
      rw [hε]
      calc Λ * (1 / Ps ^ 26) * C.xc ≤ Λ * (1 / Ps) * 1 := by
            gcongr; exact C.xc_pos.le
        _ = Λ / Ps := by ring
    have hsq : Real.sqrt (Λ * C.εE * C.xc) ≤ Real.sqrt Λ / Real.sqrt Ps := by
      rw [← Real.sqrt_div hΛ0]; exact Real.sqrt_le_sqrt hrad
    have h128 : 128 / Real.sqrt ‖C.N.z‖ ≤ 128 := div_le_self (by norm_num) hR1
    calc 128 / Real.sqrt ‖C.N.z‖ * Real.sqrt (Λ * C.εE * C.xc)
        ≤ 128 * (Real.sqrt Λ / Real.sqrt Ps) := mul_le_mul h128 hsq (Real.sqrt_nonneg _) (by norm_num)
      _ = 128 * Real.sqrt Λ / Real.sqrt Ps * 1 := by ring
      _ ≤ 128 * Real.sqrt Λ / Real.sqrt Ps * Real.sqrt a :=
          mul_le_mul_of_nonneg_left hsa1 (by positivity)
      _ = 128 * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by ring
  have hLr : C.Lrow Λ ≤ (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) *
      Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by
    unfold CutRows.Lrow
    have h1 : 72 * Real.exp 2 * Λ * C.N.Ctr * C.Z / (C.D.ν * C.N.P) ≤
        (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps := by
      rw [hCtr, hDν, hNP]
      calc 72 * Real.exp 2 * Λ * 1606 * C.Z / (ν * Ps)
          ≤ 72 * Real.exp 2 * Λ * 1606 * ((KW + 1) * a) / (ν * Ps) := by gcongr
        _ = (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps := by field_simp
    have hsq : Real.sqrt (72 * Real.exp 2 * Λ * C.N.Ctr * C.Z / (C.D.ν * C.N.P)) ≤
        Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by
      calc Real.sqrt (72 * Real.exp 2 * Λ * C.N.Ctr * C.Z / (C.D.ν * C.N.P))
          ≤ Real.sqrt ((72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    linarith only [hsq, hCc,
      show (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) *
          Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps =
        Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps +
          128 * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps by ring]
  unfold CutRows.Krow
  have he768 : 0 < Real.exp 768 := Real.exp_pos 768
  have h1 := mul_le_mul_of_nonneg_left hLr he768.le
  have h2 := mul_le_mul_of_nonneg_left hCc (show (0 : ℝ) ≤ 1 + Real.exp 768 by positivity)
  dsimp only [C_K]
  linarith only [h1, h2,
    show (Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
          (1 + Real.exp 768) * 128) * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps =
      Real.exp 768 * ((Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) *
          Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps) +
        (1 + Real.exp 768) * (128 * Real.sqrt Λ * Real.sqrt a / Real.sqrt Ps) by ring]

/-- **Point-level prepared direct-term estimates** (`v₀`, `Φ_z g_u`, `√E Φ_z g_u`, and `h = (1 - S_z)⁻¹ √r v₀`)
at a single sector point `z` with `4225 ≤ ‖z‖`, `270400 a² ≤ ‖z‖`, `‖B_z‖ ≤ 7/2`, `‖(1 - S_z)⁻¹‖ ≤ C_inv`. -/
theorem preinter_v0_and_h_at (Pr : CoupledProfile) {ha : 0 < a} (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {P Ps x₁ x₂ C_inv N H J Kg : ℝ} {z : ℂ}
    (hP_eq : P = Pstar a) (hP1 : 1 ≤ P) (_hPs0 : 0 < Ps) (hPs_P : Ps ≤ 2 * P)
    (hx₁_g : 1 - 1 / (2 * a) ≤ x₁) (hx₁_pos : 0 < x₁) (_hx12 : x₁ < x₂) (hx₂32 : x₂ ≤ 3 / 2)
    (hCinv0 : 0 ≤ C_inv) (hN0 : 0 ≤ N)
    (hR4225 : 4225 ≤ ‖z‖) (hR270 : 270400 * a ^ 2 ≤ ‖z‖)
    {D : ScalarData a} (_hDν : D.ν = ν) (_hDV : ∀ x, D.V x = Pr.Vm.f x)
    (hΓ : (thermalData ha).Good z) (hDgood : D.Good z)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hΓeq : Γ z = (thermalData ha).inv z) (hΦeq : Φ z = D.inv z)
    (hBnorm : ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ ≤ 7 / 2)
    (hWnorm : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ C_inv)
    (hRtot_i : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0))
    (hRtot : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x ≤ 3 * Ps)
    (hr_out : ∀ x, 0 < x → x ∉ Ico x₁ x₂ → ν⁻¹ * Pr.F x ≤ 1)
    {g : 𝓗 × 𝓗} (hg : R10.PreparedLow P H J Kg N g) :
    let v₀ : 𝓗 := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))
    let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
    let h : 𝓗 := W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀)
    (∀ x ∈ Icc (0 : ℝ) (3 / 2),
      ‖ouRep ha (Φ z g.1) x‖ ≤ 2 ^ 35 * N / ‖z‖ ∧
      ‖ouRep ha v₀ x‖ ≤ 5 * 2 ^ 35 * N / ‖z‖) ∧
    ‖Φ z g.1‖ ≤ 16 * N / (‖z‖ * Real.sqrt P) ∧
    ‖v₀‖ ≤ 160 * N / (‖z‖ * Real.sqrt P) ∧
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)‖ ≤ 16 * N / Real.sqrt (‖z‖ * P) ∧
    ‖h‖ ≤ C_inv * (2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖ := by
  intro v₀ W h
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hRpos : 0 < ‖z‖ := by linarith only [hR4225]
  have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    exact (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  obtain ⟨hg1_3, hg2_3⟩ := preparedLow_ae_three hg
  have hg1_n : ‖g.1‖ ≤ N / Real.sqrt P := hg.hnorm_fst
  have hg2_n : ‖g.2‖ ≤ N / Real.sqrt P := hg.hnorm_snd
  -- 1. Pointwise bounds on `[0, 3/2]` via `AgmonFrameK6.ScalarData.prepared_frame`
  have hloc_all : ∀ x ∈ Icc (0 : ℝ) (3 / 2),
      ‖ouRep ha (Φ z g.1) x‖ ≤ 2 ^ 35 * N / ‖z‖ ∧ ‖ouRep ha v₀ x‖ ≤ 5 * 2 ^ 35 * N / ‖z‖ := by
    intro x hx
    have h1 := (thermalData ha).prepared_frame hν1 hν2 hμ0 hμ1 hΓ hR4225 hR270 hN0 hP1 g.2 hg2_3 hg2_n hx.1 hx.2
    have h2 := (thermalData ha).prepared_frame hν1 hν2 hμ0 hμ1 hΓ hR4225 hR270 hN0 hP1 g.1 hg1_3 hg1_n hx.1 hx.2
    have h3 := D.prepared_frame hν1 hν2 hμ0 hμ1 hDgood hR4225 hR270 hN0 hP1 g.1 hg1_3 hg1_n hx.1 hx.2
    rw [← hΓeq] at h1 h2
    rw [← hΦeq] at h3
    have hΦx : ‖ouRep ha (Φ z g.1) x‖ ≤ 2 ^ 35 * N / ‖z‖ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h3
    have hBΦx : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖ ≤ 2 ^ 35 * N / ‖z‖ :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h3
    have hΓ2x : ‖ouRep ha (Γ z g.2) x‖ ≤ 2 ^ 35 * N / ‖z‖ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h1
    have hΓ1x : ‖ouRep ha (Γ z g.1) x‖ ≤ 2 ^ 35 * N / ‖z‖ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h2
    have hmΓ2 : Γ z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.2⟩
    have hmΓ1 : Γ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.1⟩
    have hmBΦ : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, frameOp_mem_ouDomain ha hΓ ν Pr.μ ⟨_, HΦ.mem z hzΦ g.1⟩⟩
    have hv₀_rep : ouRep ha v₀ x =
        ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) *
          (ouRep ha (Γ z g.1) x - ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x) := by
      dsimp only [v₀]
      have hsubm : Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha :=
        sub_mem_formDomain' ha hmΓ1 hmBΦ
      have hsm : ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) ∈ formDomain ha :=
        smul_mem_formDomain ha _ hsubm
      rw [ouRep_add_of_mem ha hmΓ2 hsm (add_mem_formDomain ha hmΓ2 hsm) hx.1,
        ouRep_smul_of_mem ha _ hsubm hsm hx.1,
        ouRep_sub_of_mem' ha hmΓ1 hmBΦ hsubm hx.1]
    have hv₀x : ‖ouRep ha v₀ x‖ ≤ 5 * 2 ^ 35 * N / ‖z‖ := by
      rw [hv₀_rep]
      have htri : ‖ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) *
            (ouRep ha (Γ z g.1) x - ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x)‖ ≤
          ‖ouRep ha (Γ z g.2) x‖ + ‖(ν : ℂ)⁻¹‖ *
            (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      have hsub : ‖(ν : ℂ)⁻¹‖ *
          (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖) ≤
          2 * (2 ^ 35 * N / ‖z‖ + 2 ^ 35 * N / ‖z‖) :=
        mul_le_mul hνi (add_le_add hΓ1x hBΦx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
      linarith only [htri, hΓ2x, hsub,
        show 2 ^ 35 * N / ‖z‖ + 2 * (2 ^ 35 * N / ‖z‖ + 2 ^ 35 * N / ‖z‖) =
          5 * 2 ^ 35 * N / ‖z‖ by ring]
    exact ⟨hΦx, hv₀x⟩
  -- 2. Ordinary `L²` norms of `Φ z g.1`, `Γ z g.2`, `Γ z g.1`, `v₀`
  have hΦ_n : ‖Φ z g.1‖ ≤ 16 * N / (‖z‖ * Real.sqrt P) := by
    rw [hΦeq]
    calc ‖D.inv z g.1‖ ≤ ‖D.inv z‖ * ‖g.1‖ := (D.inv z).le_opNorm g.1
      _ ≤ (16 / ‖z‖) * (N / Real.sqrt P) :=
          mul_le_mul (ScalarData.inv_norm hDgood) hg1_n (norm_nonneg _) (by positivity)
      _ = 16 * N / (‖z‖ * Real.sqrt P) := by ring
  have hΓ2_n : ‖Γ z g.2‖ ≤ 16 * N / (‖z‖ * Real.sqrt P) := by
    rw [hΓeq]
    calc ‖(thermalData ha).inv z g.2‖ ≤ ‖(thermalData ha).inv z‖ * ‖g.2‖ := ((thermalData ha).inv z).le_opNorm g.2
      _ ≤ (16 / ‖z‖) * (N / Real.sqrt P) :=
          mul_le_mul (ScalarData.inv_norm hΓ) hg2_n (norm_nonneg _) (by positivity)
      _ = 16 * N / (‖z‖ * Real.sqrt P) := by ring
  have hΓ1_n : ‖Γ z g.1‖ ≤ 16 * N / (‖z‖ * Real.sqrt P) := by
    rw [hΓeq]
    calc ‖(thermalData ha).inv z g.1‖ ≤ ‖(thermalData ha).inv z‖ * ‖g.1‖ := ((thermalData ha).inv z).le_opNorm g.1
      _ ≤ (16 / ‖z‖) * (N / Real.sqrt P) :=
          mul_le_mul (ScalarData.inv_norm hΓ) hg1_n (norm_nonneg _) (by positivity)
      _ = 16 * N / (‖z‖ * Real.sqrt P) := by ring
  have hBΦ_n : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖ ≤ 56 * N / (‖z‖ * Real.sqrt P) := by
    calc ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖
        ≤ ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ * ‖Φ z g.1‖ := (frameOp _ _ _ _ _).le_opNorm _
      _ ≤ (7 / 2) * (16 * N / (‖z‖ * Real.sqrt P)) :=
          mul_le_mul hBnorm hΦ_n (norm_nonneg _) (by norm_num)
      _ = 56 * N / (‖z‖ * Real.sqrt P) := by ring
  have hv₀_n : ‖v₀‖ ≤ 160 * N / (‖z‖ * Real.sqrt P) := by
    dsimp only [v₀]
    have htri : ‖Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))‖ ≤
        ‖Γ z g.2‖ + ‖(ν : ℂ)⁻¹‖ * (‖Γ z g.1‖ + ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    have hsub : ‖(ν : ℂ)⁻¹‖ * (‖Γ z g.1‖ + ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖) ≤
        2 * (16 * N / (‖z‖ * Real.sqrt P) + 56 * N / (‖z‖ * Real.sqrt P)) :=
      mul_le_mul hνi (add_le_add hΓ1_n hBΦ_n) (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
    linarith only [htri, hΓ2_n, hsub,
      show 16 * N / (‖z‖ * Real.sqrt P) + 2 * (16 * N / (‖z‖ * Real.sqrt P) + 56 * N / (‖z‖ * Real.sqrt P)) =
        160 * N / (‖z‖ * Real.sqrt P) by ring]
  -- 3. Weighted fuel energy `‖√E (Φ z g.1)‖ ≤ 16 N / √(‖z‖ * P)` via `sector_apriori`
  have hSE_Φg : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)‖ ≤ 16 * N / Real.sqrt (‖z‖ * P) := by
    let u₁ : ouDomain ha := ⟨Φ z g.1, HΦ.mem z hzΦ g.1⟩
    have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith only [Pr.hE0 x]
    have hμa : Pr.μ ≤ a := by linarith only [hμ1, ha1]
    have hsec := (sector_apriori (hν1 := hν1) (hν2 := hν2) (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0)
      (hK := Pr.Vm.bound) hVμ hμa hΓ.1 hΓ.2 hΓ.ne_zero u₁).2
    have hu₁_eq : z • (u₁ : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁ = g.1 :=
      HΦ.right z hzΦ g.1
    rw [hu₁_eq] at hsec
    have hpot_eq : potE Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ (u₁ : 𝓗) =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)‖ ^ 2 := by
      have hf1 : (u₁ : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha u₁
      rw [potE_eq_integral,
        show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1) = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u₁ : 𝓗) from rfl,
        norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hf1]
      refine integral_congr_ae ?_
      filter_upwards [(ouRep_spec ha hf1).2.1] with x hx
      rw [hx]
      show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
      rw [Real.sq_sqrt (Pr.hE0 x)]; ring
    have hQ0 : 0 ≤ formQ ν u₁ := formQ_nonneg hν1 hν2 u₁
    have hzu0 : 0 ≤ ‖z‖ * ‖(u₁ : 𝓗)‖ ^ 2 := by positivity
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)‖ ^ 2 ≤ (16 * N / Real.sqrt (‖z‖ * P)) ^ 2 := by
      calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1)‖ ^ 2
          ≤ 256 / ‖z‖ * ‖g.1‖ ^ 2 := by linarith only [hsec, hpot_eq, hQ0, hzu0]
        _ ≤ 256 / ‖z‖ * (N / Real.sqrt P) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg1_n 2) (by positivity)
        _ = (16 * N / Real.sqrt (‖z‖ * P)) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hP0.le, Real.sq_sqrt (mul_nonneg hRpos.le hP0.le)]
            ring
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
  -- 4. Weighted reaction norm `‖√r v₀‖ ≤ 2 ^ 41 * √(√a) * N / ‖z‖`, hence `‖h‖`
  have hv₀_dom : v₀ ∈ formDomain ha := by
    have hmΓ2 : Γ z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.2⟩
    have hmΓ1 : Γ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.1⟩
    have hmBΦ : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, frameOp_mem_ouDomain ha hΓ ν Pr.μ ⟨_, HΦ.mem z hzΦ g.1⟩⟩
    exact add_mem_formDomain ha hmΓ2 (smul_mem_formDomain ha _ (sub_mem_formDomain' ha hmΓ1 hmBΦ))
  have hSrv₀ : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ≤ (2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖ := by
    have hsq_eq : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) := by
      rw [show ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀ =
            mulOp (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound v₀ from rfl,
        norm_sq_mulOp_ouRep ha (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound hv₀_dom,
        integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      show ouW a x * (Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 * ‖ouRep ha v₀ x‖ ^ 2) = _
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    have hI_all : IntegrableOn (fun x => ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)) (Ioi 0) := by
      have h1 := integrableOn_sq_of_memLp ha (Lp.memLp (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀))
      refine h1.congr ?_
      filter_upwards [(ouMeasure_ac a).ae_le ((Pr.Sr hν0).op_ae v₀),
        (ouMeasure_ac a).ae_le (ouRep_spec ha hv₀_dom).2.1] with x h1 h2
      rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      show ouW a x * (Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 * ‖ouRep ha v₀ x‖ ^ 2) = _
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    -- Split `Ioi 0` into `Ico x₁ x₂` and `Ioi 0 \ Ico x₁ x₂`
    have hsplit : ∫ x in Ioi (0 : ℝ), ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) =
        (∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)) +
          ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) := by
      have hsub : Ico x₁ x₂ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hx₁_pos hx.1
      have hun : Ico x₁ x₂ ∪ (Ioi (0 : ℝ) \ Ico x₁ x₂) = Ioi (0 : ℝ) := union_sdiff_cancel hsub
      conv_lhs => rw [← hun]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ico)
        (hI_all.mono_set hsub) (hI_all.mono_set sdiff_subset)
    -- Part 1 (`Ico x₁ x₂`): `ouW ≤ 4 e √a / P`, `‖v₀‖ ≤ 5 * 2^35 N / ‖z‖`, `∫ r ≤ 3 Ps ≤ 6 P`
    have hpart1 : ∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
        24 * Real.exp 1 * Real.sqrt a * (5 * 2 ^ 35 * N / ‖z‖) ^ 2 := by
      have hsub : Ico x₁ x₂ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hx₁_pos hx.1
      have hpt : ∀ x ∈ Ico x₁ x₂,
          ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
            ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) * (ν⁻¹ * Pr.F x) := fun x hx => by
        have hou : ouW a x ≤ 4 * Real.exp 1 * Real.sqrt a / P := by
          rw [hP_eq]; exact ouW_le_sqrt_a_div_Pstar ha1 (hx₁_g.trans hx.1)
        have hv : ‖ouRep ha v₀ x‖ ≤ 5 * 2 ^ 35 * N / ‖z‖ :=
          (hloc_all x ⟨(hx₁_pos.trans_le hx.1).le, hx.2.le.trans hx₂32⟩).2
        have hF0 : 0 ≤ ν⁻¹ * Pr.F x := mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)
        calc ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
            = (ouW a x * ‖ouRep ha v₀ x‖ ^ 2) * (ν⁻¹ * Pr.F x) := by ring
          _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) * (ν⁻¹ * Pr.F x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hou (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)) hF0
      calc ∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
          ≤ ∫ x in Ico x₁ x₂,
              ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) * (ν⁻¹ * Pr.F x) :=
            setIntegral_mono_on (hI_all.mono_set hsub) ((hRtot_i.mono_set hsub).const_mul _) measurableSet_Ico hpt
        _ = ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) *
              ∫ x in Ico x₁ x₂, ν⁻¹ * Pr.F x := integral_const_mul _ _
        _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) *
              ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hRtot_i
              (ae_of_all _ fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
              (Eventually.of_forall hsub)) (by positivity)
        _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (5 * 2 ^ 35 * N / ‖z‖) ^ 2) * (6 * P) :=
            mul_le_mul_of_nonneg_left (hRtot.trans (by linarith only [hPs_P])) (by positivity)
        _ = 24 * Real.exp 1 * Real.sqrt a * (5 * 2 ^ 35 * N / ‖z‖) ^ 2 := by field_simp [hP0.ne']; ring
    -- Part 2 (`Ioi 0 \ Ico x₁ x₂`): `r ≤ 1`, `‖v₀‖ ≤ 160 N / (‖z‖ √P)`
    have hpart2 : ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
        (160 * N / ‖z‖) ^ 2 := by
      have hIv : IntegrableOn (fun x => ouW a x * ‖ouRep ha v₀ x‖ ^ 2) (Ioi 0) :=
        integrableOn_sq_of_memLp ha ((Lp.memLp v₀).ae_eq (ouRep_spec ha hv₀_dom).2.1)
      have hpt : ∀ x ∈ Ioi (0 : ℝ) \ Ico x₁ x₂,
          ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤ ouW a x * ‖ouRep ha v₀ x‖ ^ 2 := fun x hx => by
        have hr1 := hr_out x hx.1 hx.2
        have h1 : (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 ≤ 1 * ‖ouRep ha v₀ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hr1 (sq_nonneg _)
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (ouW_pos a x).le
      calc ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
          ≤ ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ‖ouRep ha v₀ x‖ ^ 2 :=
            setIntegral_mono_on (hI_all.mono_set sdiff_subset) (hIv.mono_set sdiff_subset)
              (measurableSet_Ioi.diff measurableSet_Ico) hpt
        _ ≤ ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha v₀ x‖ ^ 2 :=
            setIntegral_mono_set hIv (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
              (Eventually.of_forall sdiff_subset)
        _ = ‖v₀‖ ^ 2 := by rw [norm_sq_eq_integral_ouRep ha hv₀_dom, integral_ouMeasure_real]
        _ ≤ (160 * N / (‖z‖ * Real.sqrt P)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₀_n 2
        _ ≤ (160 * N / ‖z‖) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity) _ 2
            have h1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
            have h2 : ‖z‖ ≤ ‖z‖ * Real.sqrt P := by nlinarith only [h1, hRpos]
            exact div_le_div_of_nonneg_left (by positivity) hRpos h2
    have hsq_fin : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ^ 2 ≤
        ((2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have hsa1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      have hss : Real.sqrt (Real.sqrt a) ^ 2 = Real.sqrt a := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hNsq : 0 ≤ (N / ‖z‖) ^ 2 := sq_nonneg _
      have h1 : 24 * Real.exp 1 * Real.sqrt a * (5 * 2 ^ 35 * N / ‖z‖) ^ 2 ≤
          (72 * 25 * 2 ^ 70) * Real.sqrt a * (N / ‖z‖) ^ 2 := by
        have e : (5 * 2 ^ 35 * N / ‖z‖) ^ 2 = (25 * 2 ^ 70) * (N / ‖z‖) ^ 2 := by ring
        rw [e]
        have hc : 24 * Real.exp 1 * Real.sqrt a ≤ 72 * Real.sqrt a := by
          have := Real.sqrt_nonneg a; nlinarith only [he3, this]
        have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (25 * 2 ^ 70) * (N / ‖z‖) ^ 2 by positivity)
        linarith only [this, show 72 * Real.sqrt a * (25 * 2 ^ 70 * (N / ‖z‖) ^ 2) =
          72 * 25 * 2 ^ 70 * Real.sqrt a * (N / ‖z‖) ^ 2 by ring,
          show 24 * Real.exp 1 * Real.sqrt a * (25 * 2 ^ 70 * (N / ‖z‖) ^ 2) =
          24 * Real.exp 1 * Real.sqrt a * (25 * 2 ^ 70 * (N / ‖z‖) ^ 2) by ring]
      have h2 : (160 * N / ‖z‖) ^ 2 ≤ 25600 * Real.sqrt a * (N / ‖z‖) ^ 2 := by
        have e : (160 * N / ‖z‖) ^ 2 = 25600 * (N / ‖z‖) ^ 2 := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hsa1 (show 0 ≤ 25600 * (N / ‖z‖) ^ 2 by positivity)
        linarith only [this, show 25600 * (N / ‖z‖) ^ 2 * Real.sqrt a = 25600 * Real.sqrt a * (N / ‖z‖) ^ 2 by ring]
      have hnum : (72 * 25 * 2 ^ 70 + 25600 : ℝ) ≤ 2 ^ 82 := by norm_num
      have hsum : (72 * 25 * 2 ^ 70) * Real.sqrt a * (N / ‖z‖) ^ 2 +
          25600 * Real.sqrt a * (N / ‖z‖) ^ 2 ≤ 2 ^ 82 * Real.sqrt a * (N / ‖z‖) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hnum (mul_nonneg (Real.sqrt_nonneg a) hNsq)
        linarith only [this,
          show (72 * 25 * 2 ^ 70 + 25600) * (Real.sqrt a * (N / ‖z‖) ^ 2) =
            (72 * 25 * 2 ^ 70) * Real.sqrt a * (N / ‖z‖) ^ 2 + 25600 * Real.sqrt a * (N / ‖z‖) ^ 2 by ring,
          show 2 ^ 82 * (Real.sqrt a * (N / ‖z‖) ^ 2) = 2 ^ 82 * Real.sqrt a * (N / ‖z‖) ^ 2 by ring]
      have he_rhs : ((2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖) ^ 2 =
          2 ^ 82 * Real.sqrt a * (N / ‖z‖) ^ 2 := by
        rw [mul_div_assoc, mul_pow, mul_pow, hss]; norm_num
      rw [hsq_eq, hsplit, he_rhs]
      linarith only [hpart1, hpart2, h1, h2, hsum]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq_fin
  have hh_n : ‖h‖ ≤ C_inv * (2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖ := by
    dsimp only [h]
    calc ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀)‖
        ≤ ‖W‖ * ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ := W.le_opNorm _
      _ ≤ C_inv * ((2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖) :=
          mul_le_mul hWnorm hSrv₀ (norm_nonneg _) hCinv0
      _ = C_inv * (2 ^ 41 * Real.sqrt (Real.sqrt a)) * N / ‖z‖ := by ring
  exact ⟨hloc_all, hΦ_n, hv₀_n, hSE_Φg, hh_n⟩

end PreInterAmbientAt

/-! ### Section 2: Lemma `preinterv4:ambient` for the constructed family -/

section PreInterAmbientFamily

variable {K K' : ℝ → ℝ → ℝ}

private lemma burninter_window_arith' {a Ps KW L : ℝ} (ha : 800 ≤ a) (hPs0 : 0 < Ps)
    (hL : L = Real.log Ps) (hLa : L ≤ a) (ha3 : a ≤ 3 * L) (hKW1 : 1 ≤ KW)
    (hLbig : 240 * (KW + 1) ≤ L) :
    let Z := KW * L
    1 ≤ L ∧ 2 ≤ Ps ∧ 23 ≤ Z ∧ Z + 2 ≤ Ps / 4 ∧ 3 * a * (Z + 2) ≤ Ps ∧ 2 * a * Z ≤ Ps ∧
      160 * a ≤ Ps ∧ Z + 1 ≤ (KW + 1) * a := by
  intro Z
  have hL480 : 480 ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hPsL : Ps = Real.exp L := by rw [hL, Real.exp_log hPs0]
  have hPs_ge4 : L ^ 4 / 24 ≤ Ps := by
    have h4 := Real.pow_div_factorial_le_exp L (by linarith) 4
    norm_num [Nat.factorial] at h4
    linarith [hPsL]
  have hL2 : L ^ 2 ≤ Ps := by
    have hsq : L ^ 2 ≤ L ^ 4 / 24 := by
      have e4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      have h24 : (24 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg L]
    linarith
  have hPs2 : 2 ≤ Ps := by nlinarith
  have hZ23 : 23 ≤ Z := by nlinarith
  have hZ2_le : Z + 2 ≤ (KW + 1) * L := by dsimp only [Z]; nlinarith
  have hZ4 : Z + 2 ≤ Ps / 4 := by
    have h1 : 4 * (Z + 2) ≤ 4 * ((KW + 1) * L) := by linarith
    have h2 : 4 * ((KW + 1) * L) ≤ L ^ 2 := by nlinarith
    linarith
  have h3aZ : 3 * a * (Z + 2) ≤ Ps := by
    have h1 : 3 * a * (Z + 2) ≤ 9 * L * ((KW + 1) * L) := by
      have ha0 : 0 ≤ a := by linarith
      have hZ0 : 0 ≤ Z + 2 := by nlinarith
      calc 3 * a * (Z + 2) ≤ 3 * (3 * L) * ((KW + 1) * L) := by gcongr
        _ = 9 * L * ((KW + 1) * L) := by ring
    have h2 : 9 * L * ((KW + 1) * L) ≤ L ^ 4 / 24 := by
      have h2a : 216 * (KW + 1) ≤ L ^ 2 := by nlinarith
      have hL20 : 0 ≤ L ^ 2 := sq_nonneg L
      have h2b := mul_le_mul_of_nonneg_right h2a hL20
      nlinarith
    linarith
  have h2aZ : 2 * a * Z ≤ Ps := by nlinarith
  have h160a : 160 * a ≤ Ps := by
    have h1 : 160 * a ≤ 480 * L := by linarith
    nlinarith
  have hZ1a : Z + 1 ≤ (KW + 1) * a := by
    dsimp only [Z]
    have h1 : KW * L ≤ KW * a := mul_le_mul_of_nonneg_left hLa (by linarith)
    nlinarith
  exact ⟨hL1, hPs2, hZ23, hZ4, h3aZ, h2aZ, h160a, hZ1a⟩

private structure PreInterAmbConsts where
  ν : ℝ
  K_w : ℝ
  c_adj : ℝ
  KN : ℝ
  C₀ : ℝ
  C_N : ℝ
  D_N : ℝ
  C_inv : ℝ
  C_pin_c : ℝ
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hKw0 : 0 ≤ K_w
  hcadj0 : 0 < c_adj
  hKN0 : 0 ≤ KN
  hC₀ : 0 < C₀
  hCN0 : 0 ≤ C_N
  hDN0 : 0 ≤ D_N
  hCinv0 : 0 < C_inv
  hCpinc0 : 0 ≤ C_pin_c

namespace PreInterAmbConsts

noncomputable def KW (c : PreInterAmbConsts) : ℝ := 2 * (c.KN + c.K_w + 1800)
noncomputable def A₀ (c : PreInterAmbConsts) : ℝ :=
  max (max (497664 / (1 - c.ν)) 270400) (16 * c.c_adj ^ 2 + 1)
noncomputable def C_K (c : PreInterAmbConsts) : ℝ :=
  Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (c.KW + 1) / c.ν) + 128) +
    (1 + Real.exp 768) * 128
noncomputable def K_conj0 (c : PreInterAmbConsts) : ℝ :=
  2 * Real.sqrt (c.KW + 1) * c.C_K + 64
noncomputable def M_SE0 (c : PreInterAmbConsts) : ℝ :=
  Real.sqrt (192 * Real.exp 1 * 1606 * 3 * (c.KW + 1) / c.ν + 2048) + 1
noncomputable def K_amb0 (c : PreInterAmbConsts) : ℝ :=
  Real.sqrt (2 * c.K_conj0 ^ 2 +
    (c.M_SE0 * 29) *
      Real.sqrt (4 * c.M_SE0 ^ 2 + 64 * (2 * Real.sqrt (c.KW + 1) * c.M_SE0 + c.M_SE0) / (1 - c.ν)))
noncomputable def M_u0 (c : PreInterAmbConsts) : ℝ :=
  Real.exp 1 * Real.sqrt 2 * c.K_conj0
noncomputable def K_bump0 (c : PreInterAmbConsts) : ℝ :=
  16 * (8 * Real.exp 1) * c.M_u0 ^ 2 + 28800 * c.M_SE0 ^ 2 + 1
noncomputable def M_u_all (c : PreInterAmbConsts) : ℝ :=
  c.M_u0 + 20 * Real.exp 1 * Real.sqrt 2 * Real.sqrt c.K_bump0
noncomputable def M_v_all (c : PreInterAmbConsts) : ℝ :=
  (1 + 2 ^ 16 * 9) * c.M_u_all +
    Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * Real.sqrt 2 * (29 * c.M_SE0)
noncomputable def C_h0 (c : PreInterAmbConsts) : ℝ := c.C_inv * 2 ^ 41 * c.C_N
noncomputable def C_amb (c : PreInterAmbConsts) : ℝ :=
  160 * c.C_N + 8 * c.K_amb0 * c.C_h0 + 1
noncomputable def D_amb (c : PreInterAmbConsts) : ℝ := c.D_N + 4
noncomputable def C_loc (c : PreInterAmbConsts) : ℝ :=
  5 * 2 ^ 35 * c.C_N + (c.M_u_all + c.M_v_all) * c.C_h0 + 1
noncomputable def D_loc (c : PreInterAmbConsts) : ℝ := c.D_N + 5
noncomputable def C_pin (c : PreInterAmbConsts) : ℝ := c.C_pin_c * c.C_loc + 1
noncomputable def D_pin (c : PreInterAmbConsts) : ℝ := c.D_loc
noncomputable def C_SE (c : PreInterAmbConsts) : ℝ :=
  16 * c.C_N + c.M_SE0 * c.C_h0 + 1
noncomputable def D_SE (c : PreInterAmbConsts) : ℝ := c.D_N + 4

lemma ν_pos (c : PreInterAmbConsts) : 0 < c.ν := lt_of_lt_of_le (by norm_num) c.hν1
lemma one_sub_ν_pos (c : PreInterAmbConsts) : 0 < 1 - c.ν := by linarith [c.hν2]
lemma KW_ge1 (c : PreInterAmbConsts) : 1 ≤ c.KW := by unfold KW; linarith [c.hKN0, c.hKw0]
lemma A₀_ge2 (c : PreInterAmbConsts) : 2 ≤ c.A₀ := by
  unfold A₀; exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
lemma C_K_nonneg (c : PreInterAmbConsts) : 0 ≤ c.C_K := by unfold C_K; positivity
lemma K_conj0_nonneg (c : PreInterAmbConsts) : 0 ≤ c.K_conj0 := by
  unfold K_conj0; have := c.C_K_nonneg; positivity
lemma M_SE0_pos (c : PreInterAmbConsts) : 0 < c.M_SE0 := by unfold M_SE0; positivity
lemma K_amb0_nonneg (c : PreInterAmbConsts) : 0 ≤ c.K_amb0 := by unfold K_amb0; positivity
lemma M_u0_nonneg (c : PreInterAmbConsts) : 0 ≤ c.M_u0 := by
  unfold M_u0; have := c.K_conj0_nonneg; positivity
lemma K_bump0_pos (c : PreInterAmbConsts) : 0 < c.K_bump0 := by unfold K_bump0; positivity
lemma M_u_all_nonneg (c : PreInterAmbConsts) : 0 ≤ c.M_u_all := by
  unfold M_u_all; have := c.M_u0_nonneg; positivity
lemma M_v_all_nonneg (c : PreInterAmbConsts) : 0 ≤ c.M_v_all := by
  unfold M_v_all; have := c.M_u_all_nonneg; have := c.M_SE0_pos; positivity
lemma C_h0_nonneg (c : PreInterAmbConsts) : 0 ≤ c.C_h0 := by
  unfold C_h0; have := c.hCinv0; have := c.hCN0; positivity
lemma C_amb_pos (c : PreInterAmbConsts) : 0 < c.C_amb := by
  unfold C_amb; have := c.hCN0; have := c.K_amb0_nonneg; have := c.C_h0_nonneg; positivity
lemma D_amb_nonneg (c : PreInterAmbConsts) : 0 ≤ c.D_amb := by unfold D_amb; linarith [c.hDN0]
lemma C_loc_pos (c : PreInterAmbConsts) : 0 < c.C_loc := by
  unfold C_loc; have := c.hCN0; have := c.M_u_all_nonneg; have := c.M_v_all_nonneg; have := c.C_h0_nonneg; positivity
lemma D_loc_nonneg (c : PreInterAmbConsts) : 0 ≤ c.D_loc := by unfold D_loc; linarith [c.hDN0]
lemma C_pin_pos (c : PreInterAmbConsts) : 0 < c.C_pin := by
  unfold C_pin; have := c.hCpinc0; have := c.C_loc_pos; positivity
lemma D_pin_nonneg (c : PreInterAmbConsts) : 0 ≤ c.D_pin := c.D_loc_nonneg
lemma C_SE_pos (c : PreInterAmbConsts) : 0 < c.C_SE := by
  unfold C_SE; have := c.hCN0; have := c.M_SE0_pos; have := c.C_h0_nonneg; positivity
lemma D_SE_nonneg (c : PreInterAmbConsts) : 0 ≤ c.D_SE := by unfold D_SE; linarith [c.hDN0]

end PreInterAmbConsts

set_option maxHeartbeats 4000000 in
/-- **Lemma `preinterv4:ambient` for the constructed family** (paper lines 13548–13567):
for every fixed `ν ∈ [1/2, 1)`, every logarithmic width `K_w ≥ 0`, every adjoining interval factor
`c_adj > 0`, every prepared class `(H, J, Kg, C_N, D_N)` with `H ≥ 6`, `J ≥ 0`, `Kg ≥ 0`, and
every continuous compactly supported pin weight `ω`, there exist `A₀ ≥ 2`, polynomial constants
`(C_amb, D_amb)`, `(C_loc, D_loc)`, `(C_pin, D_pin)`, `(C_SE, D_SE)`, and `β₀` such that for all
`β ≥ β₀`, uniformly on the wider sector `Re z ≥ -σ |z|` (`σ ∈ [0, 1/192]`),
`A₀ a² ≤ |z| ≤ P_s² / a¹²`, and for every `g` satisfying `R10.PreparedLow P H J Kg (C_N a^{D_N}) g`:
1. `R z g ∈ pairFormDomain`;
2. `‖R z g‖ ≤ C_amb a^{D_amb} / (|z| √P)` (`preinterv4:ambient-est`);
3. `∀ x ∈ Icc 0 (xof P_s innerC0 (K_w log P_s) + c_adj / √|z|)`,
   `‖ouRep ha (R z g).1 x‖ ≤ C_loc a^{D_loc} / |z|` and
   `‖ouRep ha (R z g).2 x‖ ≤ C_loc a^{D_loc} / |z|` (`preinterv4:local`, covering `I_{K_w}` and
   both adjoining intervals of length `c_adj / √|z|`);
4. `‖ℓ (R z g)‖ ≤ C_pin a^{D_pin} / (P |z|)` (`preinterv4:phase`);
5. `a^{-1/4} ‖√E (R z g).1‖ ≤ C_SE a^{D_SE} / √(|z| P) + C_SE a^{D_SE} / |z|`. -/
theorem preinterv4_ambient_family (hF : ColdFamily K K') {ν K_w c_adj H J Kg C_N D_N : ℝ}
    {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hKw0 : 0 ≤ K_w) (hcadj0 : 0 < c_adj) (_hH6 : 6 ≤ H) (_hJ0 : 0 ≤ J) (_hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ A₀ C_amb D_amb C_loc D_loc C_pin D_pin C_SE D_SE β₀ : ℝ,
      2 ≤ A₀ ∧ 0 < C_amb ∧ 0 ≤ D_amb ∧ 0 < C_loc ∧ 0 ≤ D_loc ∧
      0 < C_pin ∧ 0 ≤ D_pin ∧ 0 < C_SE ∧ 0 ≤ D_SE ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          Pr.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
            ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
              z ∈ nonEig 𝓛 ∧
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                R10.pairFormDomain ha (R z g) ∧
                ‖R z g‖ ≤ C_amb * a ^ D_amb / (‖z‖ * Real.sqrt P) ∧
                (∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (K_w * Real.log Ps) + c_adj / Real.sqrt ‖z‖),
                  ‖ouRep ha (R z g).1 x‖ ≤ C_loc * a ^ D_loc / ‖z‖ ∧
                  ‖ouRep ha (R z g).2 x‖ ≤ C_loc * a ^ D_loc / ‖z‖) ∧
                ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
                  C_pin * a ^ D_pin / (P * ‖z‖) ∧
                a ^ (-(1 / 4 : ℝ)) *
                  ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ ≤
                  C_SE * a ^ D_SE / Real.sqrt (‖z‖ * P) + C_SE * a ^ D_SE / ‖z‖ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨KW, hKWdef⟩ : ∃ x : ℝ, x = 2 * (KN + K_w + 1800) := ⟨_, rfl⟩
  have hKW_ge : KN ≤ KW := by rw [hKWdef]; linarith only [hKN0, hKw0]
  obtain ⟨C₀, hC₀, β₁, hdat⟩ := hdata KW hKW_ge
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 800 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cq, _, β₅, hdir⟩ := directHyp_at_max hF
  obtain ⟨_, _, βH1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  obtain ⟨A_sc, β_sc, _, _, C_inv, _, _, _, hCinv0, hsc⟩ :=
    sectorcoupledv4_reduction_family hF hν1 hν2
  obtain ⟨_, C_pin_c, β_rc, _, hCpinc0, hrc⟩ :=
    refCol_y0_pin_family hF (M₁ := max K_w 1) hν1 hν2.le (le_max_right _ _) hω hωs hd₀
  obtain ⟨_, _, β_Fa, hFa_fam⟩ := Fa_family hF
  let cs : PreInterAmbConsts :=
    { ν := ν, K_w := K_w, c_adj := c_adj, KN := KN, C₀ := C₀, C_N := C_N, D_N := D_N,
      C_inv := C_inv, C_pin_c := C_pin_c, hν1 := hν1, hν2 := hν2, hKw0 := hKw0,
      hcadj0 := hcadj0, hKN0 := hKN0.le, hC₀ := hC₀, hCN0 := hCN0, hDN0 := hDN0,
      hCinv0 := hCinv0, hCpinc0 := hCpinc0 }
  obtain ⟨A₀_eff, hA₀def⟩ : ∃ x : ℝ, x = max cs.A₀ A_sc := ⟨_, rfl⟩
  have hA₀_ge2 : 2 ≤ A₀_eff := by rw [hA₀def]; exact le_trans cs.A₀_ge2 (le_max_left _ _)
  let L₀ : ℝ := max (max (max (240 * (KW + 1)) (5040 * 729 * C₀)) 26)
    (max (4 * KW + 100) 40)
  let β₀ : ℝ := max
    (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ βH1) (max βHF β_sc)))
    (max (max β_rc β_Fa) (Real.exp L₀))
  refine ⟨A₀_eff, cs.C_amb, cs.D_amb, cs.C_loc, cs.D_loc, cs.C_pin, cs.D_pin, cs.C_SE, cs.D_SE,
    β₀, hA₀_ge2, cs.C_amb_pos, cs.D_amb_nonneg, cs.C_loc_pos, cs.D_loc_nonneg,
    cs.C_pin_pos, cs.D_pin_nonneg, cs.C_SE_pos, cs.D_SE_nonneg, fun β hβ => ?_⟩
  have hβL := (le_max_left _ _).trans hβ
  have hβR := (le_max_right _ _).trans hβ
  have hβ₁ : β₁ ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβL
  have hβ₂ : β₂ ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβL
  have hβ₃ : β₃ ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβL
  have hβ₄ : β₄ ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβL
  have hβ₅ : β₅ ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβL
  have hβH1 : βH1 ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβL
  have hβHF : βHF ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβL
  have hβsc : β_sc ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβL
  have hβrc : β_rc ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβR
  have hβFa : β_Fa ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβR
  have hβe : Real.exp L₀ ≤ β := (le_max_right _ _).trans hβR
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : L₀ ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa_f, hPs0, hβP, _, _, ha3_raw, hPstar, hrel, _, _, _, hcold⟩ :=
    hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, _, hPFc, _⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha800, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hDir0 := hdir β hβ₅ ν hν1 hν2 ξm hξm hmax
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1 β hβH1 ν hνI _ hbox hGt
  obtain ⟨_, hμa1, hhotR⟩ := hHF β hβHF ν hνI
  obtain ⟨ha_sc, Pr_sc, Γ_sc, Φ_sc, R_sc, Ps_sc, hPs_sc0, hPE_sc, hPμ_sc, _, hPF_sc,
    HΓ_sc, HΦ_sc, HR_sc, ⟨ξm_sc, hξm_sc, hmax_sc, hPs_sc_eq⟩, hsc_pts⟩ := hsc β hβsc
  obtain ⟨ha_rc, Ps_rc, _, ⟨ξm_rc, hξm_rc, hmax_rc, hPs_rc_eq⟩, ha5e4, hP16, _, hP_2Ps, hPs_2P,
    _, _, hobs_rc, _, _, hpin_in, hpin_c_le, _, _⟩ := hrc β hβrc
  have hFa_facts := hFa_fam β hβFa ν hνI
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  have ha : 0 < a := by linarith only [ha800]
  have ha400 : 400 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Ps, hPsdef⟩ : ∃ x : ℝ, x = asmP K K' β ν y ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3_raw hPstar hrel hcold
  have hPs_sc : Ps_sc = Ps := by
    rw [hPs_sc_eq, hPsdef]; unfold asmP; rw [le_antisymm (hmax_sc ξm hξm) (hmax ξm_sc hξm_sc)]
  have hPs_rc : Ps_rc = Ps := by
    rw [hPs_rc_eq, hPsdef]; unfold asmP; rw [le_antisymm (hmax_rc ξm hξm) (hmax ξm_rc hξm_rc)]
  rw [hPs_rc] at hP_2Ps hPs_2P
  have hobs_rc' : R10.obsStrip P (max K_w 1) ⊆ R10.obsStrip Ps (max K_w 1 + 1) := by
    rw [← hPs_rc]; exact hobs_rc
  have hPs' : asmP K K' β ν y ξm' = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hξ1P : asmP K K' β ν y ξ1 = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξ1 hξ1) (hmax1 ξm hξm)]
  rw [hξ1P] at hβν hcoldf
  have hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν y) (asmF' K K' β ν y) := by
    have hμeq : famMu K K' ν β = Pr.μ := by rw [hPμ]; rfl
    have hFeq : (fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0)) = Pr.F :=
      funext fun x => (hPF x).symm
    rw [← hμeq, hPE, ← hFeq, hPsdef]; exact hDir0
  -- Align `Γ_sc, Φ_sc, R_sc` to `Pr`
  have hPE_eq : Pr_sc.E = Pr.E := hPE_sc.trans hPE.symm
  have hPμ_eq : Pr_sc.μ = Pr.μ := hPμ_sc.trans hPμ.symm
  have hPF_eq : Pr_sc.F = Pr.F := funext fun x => (hPF_sc x).trans (hPF x).symm
  have hΓ_eq : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ_sc := HΓ_sc
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  let R := R_sc
  have h𝓛_eq : coupledLin ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    coupledLin_eq_of_eq_profile ha hν1 hν2.le hν0 hPE_eq hPμ_eq (congrFun hPF_eq)
  have HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R := by
    dsimp only [R]; rwa [h𝓛_eq] at HR_sc
  have hP_pos : 0 < P := by linarith only [hP16]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  -- Scale & ratio facts (`|Ps / P - 1| ≤ 1/3` so `3/4 * Ps ≤ P`)
  have hlogβ40 : 40 ≤ Real.log β := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogβ
  have hcz : (10 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [hlogβ40]
  have hcz5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hcz 5; norm_num at this ⊢; exact this
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 3 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa_f.hε0; positivity)
    linarith [Fa_f.hsmall, h1]
  have hP34 : (3 / 4 : ℝ) * Ps ≤ P := by
    rw [hPs'] at hratio
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hP_pos.ne', div_le_iff₀ hP_pos] at h1
    nlinarith only [h1, hP_pos]
  have hPup : Ps ≤ 2 * P := hPs_2P
  have hLa : Real.log Ps ≤ a := log_le_a_of_Pstar ha400 hPs0 hPup
  have hlogPs : L₀ ≤ Real.log Ps := hlogβ.trans (Real.log_le_log hβ0 hβP)
  have hLbig : 240 * (KW + 1) ≤ Real.log Ps :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hlogPs
  have hLC : 5040 * 729 * C₀ ≤ Real.log Ps :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hlogPs
  have hL26 : 26 ≤ Real.log Ps := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogPs
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = Real.log Ps := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ x : ℝ, x = KW * L := ⟨_, rfl⟩
  have hKW1 : 1 ≤ KW := by rw [hKWdef]; linarith only [hKN0, hKw0]
  have ha_3L : a ≤ 3 * L := by rw [hLdef]; exact ha3_raw
  obtain ⟨hL1, hPs2, hZ23, hZ4, h3aZ, h2aZ, h160a, hZ1a⟩ :=
    burninter_window_arith' ha800 hPs0 hLdef (by rwa [hLdef]) ha_3L hKW1 (by rwa [hLdef])
  rw [← hZdef] at hZ23 hZ4 h3aZ h2aZ hZ1a
  change Z + 1 ≤ (KW + 1) * a at hZ1a
  have hPs1 : 1 ≤ Ps := by linarith only [hPs2]
  have hPs16 : 16 ≤ Ps := by linarith only [hZ23, hZ4]
  have hZ0 : 0 ≤ Z := by linarith only [hZ23]
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc₀.1], by linarith only [hc₀.2]⟩
  have hZP4 : Z + |innerC0| ≤ Ps / 4 := by linarith only [hZ4, hc₀2, hPs2]
  have hc₀Z : |innerC0| + 1 ≤ Z := by linarith only [hc₀2, hZ23]
  have hB2 : xof Ps innerC0 Z ≤ 2 := by
    unfold xof
    have h1 : (Z - innerC0) / Ps ≤ 1 := by rw [div_le_one hPs0]; linarith only [hZP4, neg_abs_le innerC0, hPs0]
    linarith only [h1]
  -- Prove `4 * a * (Z + 2) ≤ Ps` cleanly from `hLbig` and `hPs0` via `a ≤ 3 L`
  have h4aZ : 4 * a * (Z + 2) ≤ Ps := by
    have hL4 : 4 ≤ L := by rw [hLdef]; linarith only [hL26]
    have hL240 : 240 * (KW + 1) ≤ L := by rw [hLdef]; exact hLbig
    have h3 : L ^ 3 / 6 ≤ Ps := by
      have h := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 3
      conv_rhs at h => rw [hLdef, Real.exp_log hPs0]
      norm_num [Nat.factorial] at h; exact h
    have hZle : Z + 2 ≤ (KW + 1) * L := by rw [hZdef]; nlinarith only [hL4]
    calc 4 * a * (Z + 2) ≤ 4 * (3 * L) * ((KW + 1) * L) := by gcongr
      _ = (12 * (KW + 1)) * L ^ 2 := by ring
      _ ≤ (L / 6) * L ^ 2 := by
          have : 12 * (KW + 1) ≤ L / 6 := by linarith only [hL240, hKW1]
          gcongr
      _ = L ^ 3 / 6 := by ring
      _ ≤ Ps := h3
  -- Endpoints `x₁ = x(-Z)`, `xL = x(Z/2)`, `x₂ = x(Z)`
  let x₁ := xof Ps innerC0 (-Z)
  let xL := xof Ps innerC0 (Z / 2)
  let x₂ := xof Ps innerC0 Z
  have hx₁_g : 1 - 1 / (2 * a) ≤ x₁ := by
    show 1 - 1 / (2 * a) ≤ 1 + (-Z - innerC0) / Ps
    have h1 : (Z + innerC0) / Ps ≤ 1 / (4 * a) := by
      rw [div_le_div_iff₀ hPs0 (by positivity)]
      have : Z + innerC0 ≤ Z + 2 := by linarith only [hc₀.2]
      nlinarith only [this, h4aZ, ha]
    have h2 : 1 / (4 * a) ≤ 1 / (2 * a) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [ha]
    linarith only [h1, h2, show (-Z - innerC0) / Ps = -((Z + innerC0) / Ps) by ring]
  have hx₁_pos : 0 < x₁ := by
    have : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
    linarith only [hx₁_g, this]
  have hx₂_g : x₂ ≤ 1 + 1 / (4 * a) := by
    show 1 + (Z - innerC0) / Ps ≤ 1 + 1 / (4 * a)
    have : (Z - innerC0) / Ps ≤ 1 / (4 * a) := by
      rw [div_le_div_iff₀ hPs0 (by positivity)]
      have h1 : Z - innerC0 ≤ Z + 2 := by linarith only [hc₀.1]
      nlinarith only [h1, h4aZ, ha]
    linarith only [this]
  have hxL_lt : xL < x₂ := by
    show 1 + (Z / 2 - innerC0) / Ps < 1 + (Z - innerC0) / Ps
    have : (Z / 2 - innerC0) / Ps < (Z - innerC0) / Ps :=
      div_lt_div_of_pos_right (by linarith only [hZ23]) hPs0
    linarith only [this]
  have hx₁_lt_xL : x₁ < xL := by
    show 1 + (-Z - innerC0) / Ps < 1 + (Z / 2 - innerC0) / Ps
    have : (-Z - innerC0) / Ps < (Z / 2 - innerC0) / Ps :=
      div_lt_div_of_pos_right (by linarith only [hZ23]) hPs0
    linarith only [this]
  have hxL_pos : 0 < xL := hx₁_pos.trans hx₁_lt_xL
  have hx₂_32 : x₂ ≤ 3 / 2 := by
    have : 1 / (4 * a) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
    linarith only [hx₂_g, this]
  have hlen_lo : 1 / Ps ≤ x₂ - xL := by
    show 1 / Ps ≤ (1 + (Z - innerC0) / Ps) - (1 + (Z / 2 - innerC0) / Ps)
    have e : (1 + (Z - innerC0) / Ps) - (1 + (Z / 2 - innerC0) / Ps) = (Z / 2) / Ps := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by linarith only [hZ23]) hPs0.le
  -- Cold & hot suppression of `E` and `F`
  have hcold30 : ∀ x ∈ Icc 0 x₁, Pr.E x ≤ Ps ^ (-(30 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    dsimp only [x₁]; unfold xof; rw [← hLdef]
    have h1 : -Z - innerC0 ≤ -(KN * L) - innerC0 := by
      rw [hZdef, hKWdef]; nlinarith only [hKN0, hKw0, hL1]
    linarith only [div_le_div_of_nonneg_right h1 hPs0.le]
  have hcold26 : ∀ x ∈ Icc 0 x₁, Pr.E x ≤ 1 / Ps ^ 26 := fun x hx =>
    (hcold30 x hx).trans (by
      calc Ps ^ (-(30 : ℝ)) ≤ Ps ^ (-(26 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
        _ = 1 / Ps ^ 26 := by
            rw [show -(26 : ℝ) = -((26 : ℕ) : ℝ) by norm_num, Real.rpow_neg hPs0.le, Real.rpow_natCast, one_div])
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν y x := fun x hx => by
    rw [hPF x, hPE, max_eq_left hx]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := fun x hx => by
    rw [hPF x]; unfold profE asmR; rw [max_eq_left hx.le]
  -- Total reaction mass `∫_{x > 0} ν⁻¹ F(x) ≤ 3 Ps` and tail mass `≤ 1`
  have hrelZ : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C₀ * a ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C₀ * a ^ 6 / Ps := fun η hη =>
    hrel η (by rw [← hLdef, ← hZdef]; exact abs_le.mpr hη)
  have hC₀12 : 3 * (C₀ * a ^ 6 / Ps) ≤ 1 / 4 := by
    have hL480 : 480 ≤ L := by rw [hLdef]; linarith only [hLbig, hKW1]
    have h8 : L ^ 8 / 40320 ≤ Ps := by
      have h := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 8
      conv_rhs at h => rw [hLdef, Real.exp_log hPs0]
      norm_num [Nat.factorial] at h; exact h
    have h6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ ha.le ha_3L 6
    have h12 : 12 * (C₀ * a ^ 6) ≤ Ps := by
      have h5040 : 5040 * 729 * C₀ ≤ L := by rw [hLdef]; exact hLC
      have hL6 : 0 ≤ L ^ 6 := pow_nonneg (by linarith only [hL1]) 6
      have hcoeff : 12 * 729 * C₀ ≤ L ^ 2 / 40320 := by
        have : 12 * 40320 * 729 * C₀ = 96 * (5040 * 729 * C₀) := by ring
        nlinarith only [this, h5040, hL480]
      have hstep : 12 * (C₀ * (3 * L) ^ 6) ≤ L ^ 8 / 40320 := by
        have e1 : 12 * (C₀ * (3 * L) ^ 6) = (12 * 729 * C₀) * L ^ 6 := by ring
        rw [e1]
        have := mul_le_mul_of_nonneg_right hcoeff hL6
        linarith only [this, show L ^ 2 / 40320 * L ^ 6 = L ^ 8 / 40320 by ring]
      have ha6' : 12 * (C₀ * a ^ 6) ≤ 12 * (C₀ * (3 * L) ^ 6) := by
        have := mul_le_mul_of_nonneg_left h6 hC₀.le; linarith only [this]
      linarith only [ha6', hstep, h8]
    rw [show 3 * (C₀ * a ^ 6 / Ps) = 3 * (C₀ * a ^ 6) / Ps by ring, div_le_iff₀ hPs0]
    linarith only [h12]
  have hC₀1 : C₀ * a ^ 6 / Ps ≤ 1 := by linarith only [hC₀12]
  have hlogPstar : Real.log P ≤ L + 1 := by
    rw [hLdef, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    refine Real.log_le_log hP_pos ?_
    have he1 := Real.exp_one_gt_d9
    nlinarith only [he1, hP_2Ps, hPs0]
  have hthr_xL : aR β y + 20 * (40 + 3) * Real.log P / P ≤ xL := by
    show 1 + (cutZ β - innerC0) / P + 20 * (40 + 3) * Real.log P / P ≤ 1 + (Z / 2 - innerC0) / Ps
    have hlP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hcz6 : cutZ β ≤ 6 * L := by
      unfold cutZ; rw [hLdef]; linarith only [Real.log_le_log hβ0 hβP]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log P := by linarith only [hcz, hc₀.2, hlP0]
    have e : (cutZ β - innerC0) / P + 20 * (40 + 3) * Real.log P / P =
        (cutZ β - innerC0 + 860 * Real.log P) / P := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log P) / P ≤
        2 * (cutZ β - innerC0 + 860 * Real.log P) / Ps := by
      rw [div_le_div_iff₀ hP_pos hPs0]; nlinarith only [hPup, hN0]
    have hL26' : 26 ≤ L := by rw [hLdef]; exact hL26
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log P) ≤ Z / 2 - innerC0 := by
      rw [hZdef, hKWdef]
      nlinarith only [hcz6, hlogPstar, hc₀.1, hc₀.2, hKN0, hKw0, hL26']
    linarith only [h1, div_le_div_of_nonneg_right h2 hPs0.le]
  have hhotF_xL : ∀ x, xL ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx => by
    have hx1 : 1 ≤ x := by
      have : 1 ≤ xL := by
        show 1 ≤ 1 + (Z / 2 - innerC0) / Ps
        have : 0 ≤ (Z / 2 - innerC0) / Ps := div_nonneg (by linarith only [hZ23, hc₀.2]) hPs0.le
        linarith only [this]
      exact this.trans hx
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr_xL.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]
    refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : P ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      rw [Real.rpow_def_of_pos hP_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log P + Real.log 2 := by
        rw [← Real.log_mul hP_pos.ne' two_ne_zero]; exact Real.log_le_log hPs0 (by linarith only [hPup])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      rw [← hLdef] at h1 ⊢; nlinarith only [h1, h2, hL26, hLdef]
    calc P ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ P ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp (Real.rpow_nonneg hP_pos.le _)
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx =>
    hhotF_xL x (hxL_lt.le.trans hx)
  have hcoldF : ∀ x, 0 ≤ x → x ≤ x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx0 hx1 => by
    have hxr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.trans ?_⟩
      show 1 + (-Z - innerC0) / Ps ≤ _
      have h10 : 10 * L ≤ Z := by rw [hZdef, hKWdef]; nlinarith only [hKN0, hKw0, hL1]
      have hdiv := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by
        rw [← hLdef]; linarith only [h10]) hPs0.le
      linarith only [hdiv]
    obtain ⟨-, -, -, hfx⟩ := hcoldf x hxr
    have hEx := hcold30 x ⟨hx0, hx1⟩
    rw [hFx x hx0]
    have hfx' : asmF K K' β ν y x ≤ β * ν := by rw [← hf0]; exact hfx
    have h1 : ν⁻¹ * (Pr.E x * asmF K K' β ν y x) ≤ β * Ps ^ (-(30 : ℝ)) := by
      have h0 : 0 ≤ Pr.E x := Pr.hE0 x
      calc ν⁻¹ * (Pr.E x * asmF K K' β ν y x)
          ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) := by
            gcongr; exact (Fa_f.fpos x hx0).le
        _ = β * Ps ^ (-(30 : ℝ)) := by field_simp [hν0.ne']
    refine h1.trans ?_
    have hβPs : β ≤ Ps ^ (2 : ℝ) := by
      have : β ≤ Ps := hβP
      calc β ≤ Ps := this
        _ ≤ Ps ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one Ps]
          exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    calc β * Ps ^ (-(30 : ℝ)) ≤ Ps ^ (2 : ℝ) * Ps ^ (-(30 : ℝ)) :=
          mul_le_mul_of_nonneg_right hβPs (Real.rpow_nonneg hPs0.le _)
      _ = Ps ^ (-(28 : ℝ)) := by rw [← Real.rpow_add hPs0]; norm_num
  -- Hot lower bound `Ps² / 1800 ≤ Pr.E x` on `[xL, 2]`
  have hE_hot_xL : ∀ x ∈ Icc xL 2, Ps ^ 2 / 1800 ≤ Pr.E x := fun x hx => by
    have hx0 : 0 < x := hxL_pos.trans_le hx.1
    have hxaR : aR β y ≤ x := by
      have hpos : 0 ≤ 20 * (40 + 3) * Real.log P / P := by
        have := Real.log_nonneg hP1; positivity
      linarith only [hthr_xL, hpos, hx.1]
    rw [hPE]; unfold profE; rw [max_eq_left hx0.le]
    have h1 := (Fa_f.hotE x hxaR).1
    have hPsq : Ps ^ 2 / 1800 ≤ P ^ 2 / (50 * x ^ 2) := by
      have hxsq : x ^ 2 ≤ 4 := by nlinarith only [hx.2, hx0]
      have hP2 : (9 / 16 : ℝ) * Ps ^ 2 ≤ P ^ 2 := by nlinarith only [hP34, hPs0]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hxsq, hP2, sq_nonneg Ps]
    exact hPsq.trans h1
  -- Total reaction mass `hFi, hFm` and tail `hT1` (reusing `BurnRows4a` helpers!)
  have hTi_r : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 Z) ∧
      ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, ν⁻¹ * Pr.F x ≤ 1 := by
    -- Use `hhotR` on `[x₂, ∞)` for integrability at infinity (`x^{-2 + μ/a} ≤ x^{-3/2}`)
    have hI_cold : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioc 0 x₁) :=
      (continuous_const.mul hPFc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI_hot : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ici x₂) := by
      have hdom : IntegrableOn (fun x : ℝ => P ^ (-(40 : ℝ)) * x ^ (-(3 / 2 : ℝ))) (Ioi x₂) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt))).const_mul _
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine hdom.mono' ((continuous_const.mul hPFc).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
          have hx1 : 1 ≤ x := by
            have : 1 ≤ x₂ := by
              show 1 ≤ 1 + (Z - innerC0) / Ps
              have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith only [hc₀Z, le_abs_self innerC0]) hPs0.le
              linarith only [this]
            exact this.trans (mem_Ioi.mp hx).le
          obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr_xL.trans (hxL_lt.le.trans (mem_Ioi.mp hx).le))
          have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
            rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
            rw [max_eq_left (by linarith only [hx1])]; ring
          rw [hr]
          exact hR.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hμa1])) (Real.rpow_nonneg hP_pos.le _))))
    have hset_eq : Ioi (0 : ℝ) ∩ tailSet Ps innerC0 Z = Ioc 0 x₁ ∪ Ici x₂ := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_union, mem_Ioc, mem_Ici, mem_Iic, tailSet, x₁, x₂, xof]
      constructor
      · rintro ⟨h0, h1 | h2⟩
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr h2
      · rintro (⟨h0, h1⟩ | h2)
        · exact ⟨h0, Or.inl h1⟩
        · exact ⟨(hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt)).trans_le h2, Or.inr h2⟩
    have hI_tail : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 Z) := by
      rw [hset_eq]; exact hI_cold.union hI_hot
    refine ⟨hI_tail, ?_⟩
    rw [hset_eq, setIntegral_union (disjoint_left.mpr fun x h1 h2 =>
        not_le.mpr (hx₁_lt_xL.trans hxL_lt) ((mem_Ici.mp h2).trans (mem_Ioc.mp h1).2))
      measurableSet_Ici hI_cold hI_hot]
    have hbd_cold : ∫ x in Ioc 0 x₁, ν⁻¹ * Pr.F x ≤ 1 / 2 := by
      have h1 : ∫ x in Ioc 0 x₁, ν⁻¹ * Pr.F x ≤ ∫ _ in Ioc 0 x₁, Ps ^ (-(28 : ℝ)) :=
        setIntegral_mono_on hI_cold (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
          fun x hx => hcoldF x hx.1.le hx.2
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx₁_pos.le, sub_zero] at h1
      have hx1_le2 : x₁ ≤ 2 := (hx₁_lt_xL.trans hxL_lt).le.trans hB2
      have hP28 : 2 * Ps ^ (-(28 : ℝ)) ≤ 1 / 2 := by
        have h2 : Ps ^ (-(28 : ℝ)) ≤ Ps ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
        rw [Real.rpow_neg_one] at h2
        have h3 : 2 * Ps⁻¹ ≤ 1 / 2 := by
          rw [mul_inv_le_iff₀ hPs0]; linarith only [hPs16]
        linarith only [h2, h3]
      exact h1.trans ((mul_le_mul_of_nonneg_right hx1_le2 (Real.rpow_nonneg hPs0.le _)).trans hP28)
    have hbd_hot : ∫ x in Ici x₂, ν⁻¹ * Pr.F x ≤ 1 / 2 := by
      rw [integral_Ici_eq_integral_Ioi]
      have hdom : IntegrableOn (fun x : ℝ => P ^ (-(40 : ℝ)) * x ^ (-(3 / 2 : ℝ))) (Ioi x₂) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt))).const_mul _
      have h1 : ∫ x in Ioi x₂, ν⁻¹ * Pr.F x ≤ ∫ x in Ioi x₂, P ^ (-(40 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
        setIntegral_mono_on (hI_hot.mono_set Ioi_subset_Ici_self) hdom measurableSet_Ioi fun x hx => by
          have hx1 : 1 ≤ x := by
            have : 1 ≤ x₂ := by
              show 1 ≤ 1 + (Z - innerC0) / Ps
              have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith only [hc₀Z, le_abs_self innerC0]) hPs0.le
              linarith only [this]
            exact this.trans (mem_Ioi.mp hx).le
          obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr_xL.trans (hxL_lt.le.trans (mem_Ioi.mp hx).le))
          have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
            rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
            rw [max_eq_left (by linarith only [hx1])]; ring
          rw [hr]
          exact hR.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hμa1])) (Real.rpow_nonneg hP_pos.le _))
      rw [integral_const_mul (P ^ (-(40 : ℝ))), integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
        (hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt))] at h1
      have hx2_ge1 : 1 ≤ x₂ := by
        show 1 ≤ 1 + (Z - innerC0) / Ps
        have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith only [hc₀Z, le_abs_self innerC0]) hPs0.le
        linarith only [this]
      have hpow : -x₂ ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) ≤ 2 := by
        have e : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
        rw [e]
        have hle1 : x₂ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx2_ge1 (by norm_num)
        linarith only [hle1, show -x₂ ^ (-(1 / 2 : ℝ)) / -(1 / 2 : ℝ) = 2 * x₂ ^ (-(1 / 2 : ℝ)) by ring]
      have hP40 : P ^ (-(40 : ℝ)) * 2 ≤ 1 / 2 := by
        have h2 : P ^ (-(40 : ℝ)) ≤ P ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        rw [Real.rpow_neg_one] at h2
        have h3 : P⁻¹ * 2 ≤ 1 / 2 := by rw [mul_comm, mul_inv_le_iff₀ hP_pos]; linarith only [hP16]
        linarith only [h2, h3]
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP_pos.le _)).trans hP40)
    linarith only [hbd_cold, hbd_hot]
  have hwZ : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ 1 / 4 * uVec η := by
    have hx_nn : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
      have h1 : x₁ ≤ xof Ps innerC0 η := by
        unfold x₁ xof
        linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le]
      linarith only [hx₁_pos, h1]
    exact family_hw Fa_f hν0 hPs0 hx_nn hrelZ hC₀1 hC₀12 hPF
  obtain ⟨hFi, hFm⟩ := total_reaction_mass_le hν0 hPs1 hZ0 hx₁_pos hPFc Pr.hF0 hwZ hTi_r.1 hTi_r.2
  -- Pointwise `r ≤ Λr E` inside `Ico x₁ x₂` and `s₁ + s₂` split
  let Λr : ℝ := 2 * (1 + Z) / ν
  have hΛr0 : 0 ≤ Λr := by positivity
  have hΛr4 : Λr ≤ 4 * (Z + 1) := by dsimp only [Λr]; rw [div_le_iff₀ hν0]; nlinarith only [hν1, hZ0]
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ Λr * Pr.E x := fun x hx1 hx2 => by
    have hx0 : 0 ≤ x := hx₁_pos.le.trans hx1
    let ηx := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 ηx = x := by dsimp only [ηx]; unfold xof; field_simp; ring
    have hηx : ηx ∈ Icc (-Z) Z := by
      constructor
      · have h1 : (-Z - innerC0) / Ps ≤ (ηx - innerC0) / Ps := by
          have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 ηx := by rw [hxη]; exact hx1
          unfold xof at this; linarith only [this]
        linarith only [(div_le_div_iff_of_pos_right hPs0).mp h1]
      · have h1 : (ηx - innerC0) / Ps ≤ (Z - innerC0) / Ps := by
          have : xof Ps innerC0 ηx ≤ xof Ps innerC0 Z := by rw [hxη]; exact hx2.le
          unfold xof at this; linarith only [this]
        linarith only [(div_le_div_iff_of_pos_right hPs0).mp h1]
    have hfle : asmF K K' β ν y x ≤ 2 * (1 + Z) := by
      have h2 := (abs_le.mp ((hrelZ ηx hηx).2.trans hC₀1)).2
      rw [div_sub_one (innerTheta_pos ηx).ne', div_le_one (innerTheta_pos ηx)] at h2
      have hmom : momF K K' β ν y Ps ηx = asmF K K' β ν y x := by rw [← hxη]; rfl
      rw [← hmom]
      linarith only [h2, innerTheta_le_one_add_abs ηx, abs_le.mpr hηx]
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν y x := (Fa_f.fpos x hx0).le
    dsimp only [Λr]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν y x)
        ≤ ν⁻¹ * (Pr.E x * (2 * (1 + Z))) := by gcongr
      _ = 2 * (1 + Z) / ν * Pr.E x := by field_simp
  have hr_out : ∀ x, 0 < x → x ∉ Ico x₁ x₂ → ν⁻¹ * Pr.F x ≤ 1 := fun x hx0 hnot => by
    have h28 : Ps ^ (-(28 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    by_cases h1 : x < x₁
    · exact (hcoldF x hx0.le h1.le).trans h28
    · push Not at h1
      have h2 : x₂ ≤ x := by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
      exact (hhotF x h2).trans h28
  let Sr := Pr.Sr hν0
  let s₁ : Mult := ⟨Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)),
    Sr.meas.indicator measurableSet_Ico, √(ν⁻¹ * Pr.KF), Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hx]; exact Sr.bound x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  let s₂ : Mult := ⟨Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => √(ν⁻¹ * Pr.F x)),
    Sr.meas.indicator (measurableSet_Ico.union measurableSet_Ici), √(Ps ^ (-(28 : ℝ))),
    Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico 0 x₁ ∪ Ici x₂
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rcases hx with hx | hx
        · exact hcoldF x hx.1 hx.2.le
        · exact hhotF x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  have hSr_split : ∀ h : Lp ℂ 2 (ouMeasure a),
      (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h =
        (s₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h +
        (s₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h := fun h => by
    have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    apply Lp.ext
    filter_upwards [Sr.op_ae h, s₁.op_ae h, s₂.op_ae h, Lp.coeFn_add (s₁.op h) (s₂.op h), hae_pos]
      with x h0 h1 h2 hadd hx0
    rw [h0, hadd, Pi.add_apply, h1, h2, ← add_mul]; congr 1
    change ((Sr.f x : ℝ) : ℂ) = ((s₁.f x : ℝ) : ℂ) + ((s₂.f x : ℝ) : ℂ)
    rw [← Complex.ofReal_add]; congr 1
    show √(ν⁻¹ * Pr.F x) = Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) x +
      Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => √(ν⁻¹ * Pr.F x)) x
    by_cases h1x : x₁ ≤ x
    · by_cases h2x : x < x₂
      · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨h1x, h2x⟩),
          Set.indicator_of_notMem (show x ∉ Ico 0 x₁ ∪ Ici x₂ from by
            rintro (h' | h'); · exact absurd h'.2 (not_lt.mpr h1x)
            · exact absurd (mem_Ici.mp h') (not_le.mpr h2x)), add_zero]
      · rw [Set.indicator_of_notMem (show x ∉ Ico x₁ x₂ from fun h' => h2x h'.2),
          Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inr (not_lt.mp h2x)), zero_add]
    · rw [Set.indicator_of_notMem (show x ∉ Ico x₁ x₂ from fun h' => h1x h'.1),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inl ⟨hx0.le, not_le.mp h1x⟩), zero_add]
  have hs₁_nonneg : ∀ y, 0 ≤ s₁.f y := fun y => by
    show 0 ≤ Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) y
    by_cases hy : y ∈ Ico x₁ x₂
    · rw [Set.indicator_of_mem hy]; exact Real.sqrt_nonneg _
    · rw [Set.indicator_of_notMem hy]
  have hs₁_le_E : ∀ y, s₁.f y ^ 2 ≤ Λr * Pr.E y := fun y => by
    show Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) y ^ 2 ≤ Λr * Pr.E y
    by_cases hy : y ∈ Ico x₁ x₂
    · rw [Set.indicator_of_mem hy, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 y))]
      exact hFJ y hy.1 hy.2
    · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]; exact mul_nonneg hΛr0 (Pr.hE0 y)
  have hPEmax : ∀ x, Pr.E (max x 0) = Pr.E x := fun x => by
    rw [hPE]; unfold profE; rw [max_eq_left (le_max_right x 0)]
  -- Assemble the family witness!
  refine ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HR, ⟨ξm, hξm, hmax, hPsdef⟩,
    fun σ hσ0 hσ z hre hzlo hzhi => ?_⟩
  have hA₀_cs : cs.A₀ * a ^ 2 ≤ ‖z‖ := by
    have : cs.A₀ ≤ A₀_eff := by rw [hA₀def]; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg a)).trans hzlo
  have hA₀_sc : A_sc * a ^ 2 ≤ ‖z‖ := by
    have : A_sc ≤ A₀_eff := by rw [hA₀def]; exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg a)).trans hzlo
  have hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ := by
    have h1 : 497664 / (1 - ν) ≤ cs.A₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)).trans hA₀_cs
    rw [div_mul_eq_mul_div, div_le_iff₀ h1ν] at h2; linarith only [h2]
  have hR270 : 270400 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (270400 : ℝ) ≤ cs.A₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)).trans hA₀_cs
  have hR_cadj : 16 * c_adj ^ 2 * a ^ 2 ≤ ‖z‖ := by
    have h1 : 16 * c_adj ^ 2 ≤ cs.A₀ := by
      have : 16 * c_adj ^ 2 + 1 ≤ cs.A₀ := le_max_right _ _
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)).trans hA₀_cs
  have hR4225 : 4225 ≤ ‖z‖ := by nlinarith only [hR270, ha1]
  have hRpos : 0 < ‖z‖ := by linarith only [hR4225]
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by nlinarith only [hPμ0.2, hR4225]
  -- Extract Schur invertibility from `SpecChain3.sectorcoupledv4_reduction_family` and align to `Pr`
  have hzhi_sc : ‖z‖ ≤ Ps_sc ^ 2 / a ^ 12 := by rw [hPs_sc]; exact hzhi
  obtain ⟨hzΓ_sc, hzΦ_sc, hzR_sc, _, _, hu_sc, _, hW_sc⟩ := hsc_pts σ hσ0 hσ z hre hA₀_sc hzhi_sc
  have hε1 : 1 / Ps ^ 26 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  obtain ⟨C, hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, _, hNZ, hNεE, _, hCD, _, _, _, _, _⟩ :=
    sector_cutRows_of_data hDir hc₀2 hZ23 hc₀Z hZP4 h2aZ h160a (by positivity) hε1 hcold26
      hσ0 hσ hre hR_sec
  have hΓ : (thermalData ha).Good z := by rw [← hNz]; exact C.good
  have hzΓ : z ∈ nonEig (ouGenLin ha) := thermalData_nonEig ha hΓ
  have hDν : C.D.ν = ν := by rw [← C.hNν, hNν]
  have hDμ : C.D.μ = Pr.μ := by rw [C.hμμ, hNμ]
  have hDV : ∀ x, C.D.V x = Pr.Vm.f x := fun x => by
    rw [hCD]; show Pr.μ - Pr.E (max x 0) = Pr.μ - Pr.E x; rw [hPEmax x]
  have hDgood : C.D.Good z := by rw [← hNz]; exact C.good
  obtain ⟨hzΦ, hΦeq⟩ := scalarData_nonEig_and_eq C.D Pr hν1 hν2.le hDν hDV HΦ hDgood
  have hΓeq : Γ_sc z = (thermalData ha).inv z := by
    apply ContinuousLinearMap.ext; intro f
    have hmem : (thermalData ha).inv z f ∈ ouDomain ha := ScalarData.inv_mem hΓ f
    have hrt : z • (thermalData ha).inv z f - ouGen ha ⟨(thermalData ha).inv z f, hmem⟩ = f := by
      have h1 := ScalarData.inv_eq hΓ f
      rwa [thermal_op ha ⟨(thermalData ha).inv z f, hmem⟩] at h1
    have h0 := HΓ_sc.left z hzΓ ⟨(thermalData ha).inv z f, hmem⟩
    change Γ_sc z (z • (thermalData ha).inv z f - ouGen ha ⟨(thermalData ha).inv z f, hmem⟩) = _ at h0
    rw [hrt] at h0
    exact h0
  have hV_sc_eq : Pr_sc.Vm.f = Pr.Vm.f := funext fun x => by
    show Pr_sc.μ - Pr_sc.E x = Pr.μ - Pr.E x; rw [hPμ_eq, hPE_eq]
  have hΦ_sc_eq : Φ_sc z = Φ z := (common_resolvent_eq ha hν1 hν2.le hV_sc_eq HΦ_sc HΦ).2 z hzΦ
  have hSr_eq : ((Pr_sc.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (Pr.Sr hν0).op := profile_Sr_eq hν0 hPF_eq
  have hME_eq : (Pr_sc.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      Pr.ME.op := mult_op_eq hPE_eq
  have hschur_eq : schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z) =
      schurOp (Pr.Sr hν0) Pr.ME (Γ_sc z) (Φ z) := by
    unfold schurOp; rw [hSr_eq, hME_eq, hΦ_sc_eq]
  have hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ_sc z) (Φ z)) := by rwa [← hschur_eq]
  have hW_norm : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ_sc z) (Φ z))‖ ≤ C_inv := by
    rwa [← hschur_eq]
  have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    rwa [← h𝓛_eq]
  have hframe_norm : ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ ≤ 7 / 2 :=
    norm_frameOp_le ha hΓ hν1 hν2.le hPμ0.1 hμz
  have hframe_eq : ∀ f : Lp ℂ 2 (ouMeasure a),
      Γ_sc z (f - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z f)) =
        frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z f) := fun f =>
    frameOp_eq_kOp Pr ha hν1 hν2.le hΓ_eq HΦ hΓ hzΓ hzΦ hPμ0.1 hμz f
  -- Prepare `√E Φ √r` and `Φ √r` energy bounds via `sector_hs_r_at`
  have hCtr : C.N.Ctr = 1606 := by unfold SectorGreen.Native.Ctr; rw [hNch]; norm_num
  have hSr_sq : ∀ x, (Pr.Sr hν0).f x ^ 2 = ν⁻¹ * Pr.F x := fun x =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  have hRi_Sr : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0) :=
    hFi.congr_fun (fun x _ => (hSr_sq x).symm) measurableSet_Ioi
  have hRtot_Sr : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 3 * C.N.P := by
    rw [hNP]; simpa only [hSr_sq] using hFm
  have hRtail_Sr : ∫ x in Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z, (Pr.Sr hν0).f x ^ 2 ≤ 1 := by
    rw [hNP, hNc₀, hNZ]; simpa only [hSr_sq] using hTi_r.2
  obtain ⟨⟨hHS_A, hHS_Ab⟩, ⟨hHS_B, hHS_Bb⟩⟩ :=
    sector_hs_r_at C Pr hν1 hν2.le hDν hDμ hDV HΦ (by norm_num) zero_le_one hRi_Sr hRtot_Sr hRtail_Sr
  rw [hNz] at hHS_A hHS_Ab hHS_B hHS_Bb
  have hEtot_le : √(192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖) ≤ cs.M_SE0 * √a := by
    have hR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr (by linarith only [hR4225])
    have hZ_le : C.Z ≤ (KW + 1) * a := by rw [hNZ]; linarith only [hZ1a]
    have hE_le : 192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖ ≤
        (192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν + 2048) * a := by
      rw [hCtr]
      have h1 : 192 * Real.exp 1 * 1606 * C.Z * 3 / ν ≤
          (192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν) * a := by
        have h1a : 192 * Real.exp 1 * 1606 * C.Z * 3 ≤ 192 * Real.exp 1 * 1606 * ((KW + 1) * a) * 3 := by gcongr
        have h1b := div_le_div_of_nonneg_right h1a hν0.le
        linarith only [h1b, show 192 * Real.exp 1 * 1606 * ((KW + 1) * a) * 3 / ν =
          (192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν) * a by ring]
      have h2 : 2048 * 1 / √‖z‖ ≤ 2048 * a := by
        have h2a : 2048 / √‖z‖ ≤ 2048 := div_le_self (by norm_num) hR1
        linarith only [h2a, ha1]
      linarith only [h1, h2]
    calc √(192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖)
        ≤ √((192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν + 2048) * a) := Real.sqrt_le_sqrt hE_le
      _ = √(192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν + 2048) * √a := Real.sqrt_mul (by positivity) a
      _ ≤ cs.M_SE0 * √a := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          change _ ≤ √(192 * Real.exp 1 * 1606 * 3 * (cs.KW + 1) / ν + 2048) + 1
          have : cs.KW = KW := hKWdef.symm; rw [this]; linarith
  have hSE_col_op : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Sr.op h))‖ ≤
        cs.M_SE0 * √a * ‖h‖ := fun h => by
    have h1 := hHS_B.norm_le
    have h2 : ‖(((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
        (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ cs.M_SE0 * √a :=
      h1.trans (hHS_Bb.trans hEtot_le)
    exact (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
  have hΦ_col_coarse : ∀ h : Lp ℂ 2 (ouMeasure a), ‖Φ z (Sr.op h)‖ ≤ cs.M_SE0 * √a * ‖h‖ := fun h => by
    have h1 := hHS_A.norm_le
    have hR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr (by linarith only [hR4225])
    have h2 : ‖(Φ z).comp (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ cs.M_SE0 * √a :=
      h1.trans ((hHS_Ab.trans (div_le_div_of_nonneg_right hEtot_le (Real.sqrt_nonneg _))).trans
        (div_le_self (by have := cs.M_SE0_pos; positivity) hR1))
    exact (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
  -- Build `conjRep` bound on `[0, x₂]` for `Φ z (Sr h)` using `C.row_le` (`s₁`) + `ScalarData.row_spec` (`s₂`)
  have hconj_col : ∀ (h : Lp ℂ 2 (ouMeasure a)), ∀ y ∈ Icc 0 x₂,
      ‖conjRep ha (Φ z (Sr.op h)) y‖ ≤ cs.K_conj0 * a / √Ps * ‖h‖ := fun h y hy => by
    have hΦmem1 : Φ z (s₁.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hΦmem2 : Φ z (s₂.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hadd : Φ z (Sr.op h) = Φ z (s₁.op h) + Φ z (s₂.op h) := by rw [hSr_split h, map_add]
    have htri : ‖conjRep ha (Φ z (Sr.op h)) y‖ ≤
        ‖conjRep ha (Φ z (s₁.op h)) y‖ + ‖conjRep ha (Φ z (s₂.op h)) y‖ := by
      have h1 : ouRep ha (Φ z (Sr.op h)) y = ouRep ha (Φ z (s₁.op h)) y + ouRep ha (Φ z (s₂.op h)) y := by
        rw [hadd, ouRep_add_of_mem ha hΦmem1 hΦmem2 (add_mem_formDomain ha hΦmem1 hΦmem2) hy.1]
      have h2 := congrArg (fun w : ℂ => ((Real.exp (-(a * y ^ 2 / 4)) : ℝ) : ℂ) * w) h1
      have hconj_of_ou : ∀ u : Lp ℂ 2 (ouMeasure a),
          ((Real.exp (-(a * y ^ 2 / 4)) : ℝ) : ℂ) * ouRep ha u y = conjRep ha u y := fun u => by
        rw [ouRep_eq_conjRep ha u y, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      rw [mul_add, hconj_of_ou, hconj_of_ou, hconj_of_ou] at h2
      rw [h2]; exact norm_add_le _ _
    -- Part 1 (`s₁`) via `C.row_le` + `cutRows_Krow_le`
    have hgs1 : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ‖((s₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) t‖ ≤
          s₁.f t * ‖(h : ℝ → ℂ) t‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (s₁.op_ae h)] with t ht
      rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs₁_nonneg t)]
    have hs1E : ∀ t, s₁.f t ^ 2 ≤ Λr * (C.N.μ - C.D.V t) := fun t => by
      rw [hNμ, hDV t]
      have : Pr.μ - Pr.Vm.f t = Pr.E t := by show Pr.μ - (Pr.μ - Pr.E t) = _; ring
      rw [this]; exact hs₁_le_E t
    have hyC : y ∈ Icc 0 C.B := by
      have hBeq : C.B = x₂ := by show 1 + (C.Z - C.N.c₀) / C.N.P = 1 + (Z - innerC0) / Ps; rw [hNZ, hNc₀, hNP]
      rwa [hBeq]
    have hrow1 := C.row_le s₁.meas hs₁_nonneg hΛr0 hs1E hgs1 hyC
    rw [hNz, ← hΦeq] at hrow1
    have hK_le := cutRows_Krow_le (KW := KW) C ha1 hν0 hPs1 hΛr0 hDν hNP hCtr hNεE
      (by rw [hNZ]; exact hZ0) (by rw [hNZ]; linarith only [hZ1a]) (by linarith only [hKW1])
    have hsqΛ : √Λr * √a ≤ 2 * √(KW + 1) * a := by
      have h1 : Λr ≤ 4 * ((KW + 1) * a) := by linarith only [hΛr4, hZ1a]
      have h2 : √Λr ≤ 2 * √(KW + 1) * √a := by
        calc √Λr ≤ √(4 * (KW + 1) * a) := Real.sqrt_le_sqrt (by linarith only [h1])
          _ = √4 * √(KW + 1) * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
          _ = 2 * √(KW + 1) * √a := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc √Λr * √a ≤ (2 * √(KW + 1) * √a) * √a := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = 2 * √(KW + 1) * (√a * √a) := by ring
        _ = 2 * √(KW + 1) * a := by rw [Real.mul_self_sqrt ha.le]
    have hp1 : ‖conjRep ha (Φ z (s₁.op h)) y‖ ≤ (2 * √(KW + 1) * cs.C_K) * a / √Ps * ‖h‖ := by
      refine hrow1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      have hCKeq : cs.C_K = Real.exp 768 * (√(72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
          (1 + Real.exp 768) * 128 := by unfold PreInterAmbConsts.C_K PreInterAmbConsts.KW; rw [hKWdef]
      rw [← hCKeq] at hK_le
      refine hK_le.trans ?_
      have hCK0 := cs.C_K_nonneg
      calc cs.C_K * √Λr * √a / √Ps = cs.C_K * (√Λr * √a) / √Ps := by ring
        _ ≤ cs.C_K * (2 * √(KW + 1) * a) / √Ps := by gcongr
        _ = 2 * √(KW + 1) * cs.C_K * a / √Ps := by ring
    -- Part 2 (`s₂`) via `ScalarData.row_spec`
    have hp2 : ‖conjRep ha (Φ z (s₂.op h)) y‖ ≤ 64 * a / √Ps * ‖h‖ := by
      rw [hΦeq]
      obtain ⟨hk4, hrep, -, -⟩ := ScalarData.row_spec hDgood hy.1
      rw [hrep (s₂.op h)]
      have hk64 : ‖C.D.row z y‖ ≤ 64 := by
        have h4 : ‖C.D.row z y‖ ^ 4 ≤ 64 ^ 4 := by
          refine hk4.trans ?_
          have h1 : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ (by linarith only [hR4225])
          calc (2 : ℝ) ^ 24 / ‖z‖ ^ 3 ≤ 2 ^ 24 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos h1
            _ = 64 ^ 4 := by norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
      have hs2_n : ‖s₂.op h‖ ≤ 1 / √Ps * ‖h‖ := by
        have h1 : ‖s₂.op h‖ ≤ √(Ps ^ (-(28 : ℝ))) * ‖h‖ :=
          ((s₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right s₂.norm_op_le (norm_nonneg h))
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        apply Real.sqrt_le_sqrt
        calc Ps ^ (-(28 : ℝ)) ≤ Ps ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
          _ = 1 / Ps := by rw [Real.rpow_neg_one, one_div]
      calc ‖inner ℂ (C.D.row z y) (s₂.op h)‖ ≤ ‖C.D.row z y‖ * ‖s₂.op h‖ := norm_inner_le_norm _ _
        _ ≤ 64 * (1 / √Ps * ‖h‖) := mul_le_mul hk64 hs2_n (norm_nonneg _) (by norm_num)
        _ = 64 / √Ps * ‖h‖ := by ring
        _ ≤ 64 * a / √Ps * ‖h‖ := by gcongr; nlinarith only [ha1]
    have hKceq : cs.K_conj0 = 2 * √(KW + 1) * cs.C_K + 64 := by
      unfold PreInterAmbConsts.K_conj0 PreInterAmbConsts.KW; rw [hKWdef]
    rw [hKceq]
    linarith only [htri, hp1, hp2,
      show (2 * √(KW + 1) * cs.C_K + 64) * a / √Ps * ‖h‖ =
        2 * √(KW + 1) * cs.C_K * a / √Ps * ‖h‖ + 64 * a / √Ps * ‖h‖ by ring]
  -- Ambient column gain `‖Φ z (Sr h)‖ ≤ cs.K_amb0 * a / √Ps * ‖h‖` via `BurnRows6a1.sector_ambient_col_at`!
  have hamb_col : ∀ h : Lp ℂ 2 (ouMeasure a), ‖Φ z (Sr.op h)‖ ≤ cs.K_amb0 * a / √Ps * ‖h‖ := fun h => by
    let u_h : ouDomain ha := ⟨Φ z (Sr.op h), HΦ.mem z hzΦ (Sr.op h)⟩
    have hu_h : z • (u_h : Lp ℂ 2 (ouMeasure a)) -
        commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u_h = (Pr.Sr hν0).op h :=
      HΦ.right z hzΦ (Sr.op h)
    have hE_hot : ∀ y, x₂ < y → (1 / 800) * Ps ^ 2 / (1 + y) ^ 2 ≤ Pr.E y := fun y hy => by
      have hy' : 1 + (Z - innerC0) / Ps < y := hy
      have hhl := SectorRed.hot_lower hDir (by linarith only [hZ23]) (by linarith only [hc₀Z]) hy'
      rwa [hPEmax y] at hhl
    have hsec_amb := sector_ambient_col_at Pr ha ha1 hν1 hν2 hν0 hPμ0.2
      (by nlinarith only [hre, hσ, norm_nonneg z]) (by nlinarith only [hR270, ha1])
      hPs0 hx₁_pos.le (hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt)) hB2
      (by norm_num : (0 : ℝ) < 1 / 800) hΛr0 (by have := cs.K_conj0_nonneg; positivity)
      (by have := cs.M_SE0_pos; positivity)
      hE_hot hFJ hr_out u_h h hu_h (hconj_col h) (hSE_col_op h) (hΦ_col_coarse h)
    refine hsec_amb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (norm_nonneg h))
    -- Show `√(...) ≤ cs.K_amb0 * a`
    have hM0 := cs.M_SE0_pos.le
    have hKc0 := cs.K_conj0_nonneg
    have hsqΛ : √Λr ≤ 2 * √(KW + 1) * √a := by
      have h1 : Λr ≤ 4 * ((KW + 1) * a) := by linarith only [hΛr4, hZ1a]
      calc √Λr ≤ √(4 * (KW + 1) * a) := Real.sqrt_le_sqrt (by linarith only [h1])
        _ = √4 * √(KW + 1) * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        _ = 2 * √(KW + 1) * √a := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc29 : 1 / √(1 / 800 : ℝ) ≤ 29 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (1 : ℝ) ^ 2 ≤ (29 * √(1 / 800 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hinner : 4 * (cs.M_SE0 * √a) ^ 2 + 64 * (√Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a) / ((1 - ν) * a ^ 2) ≤
        (4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a := by
      have ht1 : 4 * (cs.M_SE0 * √a) ^ 2 = (4 * cs.M_SE0 ^ 2) * a := by
        rw [mul_pow, Real.sq_sqrt ha.le]; ring
      have ht2 : 64 * (√Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a) / ((1 - ν) * a ^ 2) ≤
          (64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a := by
        have hnum : √Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a ≤
            (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) * a := by
          have h1 : √Λr * (cs.M_SE0 * √a) ≤ (2 * √(KW + 1) * cs.M_SE0) * a := by
            calc √Λr * (cs.M_SE0 * √a) ≤ (2 * √(KW + 1) * √a) * (cs.M_SE0 * √a) := by gcongr
              _ = 2 * √(KW + 1) * cs.M_SE0 * (√a * √a) := by ring
              _ = 2 * √(KW + 1) * cs.M_SE0 * a := by rw [Real.mul_self_sqrt ha.le]
          have h2 : cs.M_SE0 * √a ≤ cs.M_SE0 * a := by
            have : √a ≤ a := by
              calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
                _ = a := Real.sqrt_mul_self ha.le
            gcongr
          linarith only [h1, h2]
        have ha2_ge1 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
        calc 64 * (√Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a) / ((1 - ν) * a ^ 2)
            ≤ 64 * ((2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) * a) / ((1 - ν) * 1) := by gcongr
          _ = (64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a := by ring
      linarith only [ht1, ht2,
        show (4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a =
          4 * cs.M_SE0 ^ 2 * a + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν) * a by ring]
    have hrad : 2 * (cs.K_conj0 * a) ^ 2 +
        (cs.M_SE0 * √a / √(1 / 800)) *
          √(4 * (cs.M_SE0 * √a) ^ 2 + 64 * (√Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a) / ((1 - ν) * a ^ 2)) ≤
        (2 * cs.K_conj0 ^ 2 +
          (cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a ^ 2 := by
      have h1 : 2 * (cs.K_conj0 * a) ^ 2 = (2 * cs.K_conj0 ^ 2) * a ^ 2 := by ring
      have h2 : (cs.M_SE0 * √a / √(1 / 800)) *
            √(4 * (cs.M_SE0 * √a) ^ 2 + 64 * (√Λr * (cs.M_SE0 * √a) + cs.M_SE0 * √a) / ((1 - ν) * a ^ 2)) ≤
          ((cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a ^ 2 := by
        have ha_le : a ≤ a ^ 2 := by nlinarith only [ha1]
        calc _ ≤ (cs.M_SE0 * √a * 29) *
              √((4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a) := by
                have hdiv : cs.M_SE0 * √a / √(1 / 800) ≤ cs.M_SE0 * √a * 29 := by
                  calc cs.M_SE0 * √a / √(1 / 800) = cs.M_SE0 * √a * (1 / √(1 / 800)) := by ring
                    _ ≤ cs.M_SE0 * √a * 29 := by gcongr
                exact mul_le_mul hdiv (Real.sqrt_le_sqrt hinner) (Real.sqrt_nonneg _) (by positivity)
          _ = (cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) *
                (√a * √a) := by rw [Real.sqrt_mul (by positivity) a]; ring
          _ = ((cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a := by
                rw [Real.mul_self_sqrt ha.le]
          _ ≤ ((cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a ^ 2 := by
                gcongr
      linarith only [h1, h2,
        show (2 * cs.K_conj0 ^ 2 +
            (cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a ^ 2 =
          2 * cs.K_conj0 ^ 2 * a ^ 2 +
            (cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν)) * a ^ 2 by ring]
    calc _ ≤ √((2 * cs.K_conj0 ^ 2 +
            (cs.M_SE0 * 29) * √(4 * cs.M_SE0 ^ 2 + 64 * (2 * √(KW + 1) * cs.M_SE0 + cs.M_SE0) / (1 - ν))) * a ^ 2) :=
          Real.sqrt_le_sqrt hrad
      _ = cs.K_amb0 * a := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
          unfold PreInterAmbConsts.K_amb0 PreInterAmbConsts.KW; rw [hKWdef]
  -- Extended local bounds on `[0, B_hi]` (`B_hi = x₂ + c_adj / √‖z‖ ≤ 1 + 1 / (2 a) ≤ 3 / 2`)
  let B_hi : ℝ := x₂ + c_adj / √‖z‖
  have hcadj_step : c_adj / √‖z‖ ≤ 1 / (4 * a) := by
    have h1 : 4 * c_adj * a ≤ √‖z‖ := by
      have := Real.sqrt_le_sqrt hR_cadj
      rwa [show 16 * c_adj ^ 2 * a ^ 2 = (4 * c_adj * a) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at this
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hRpos) (by positivity)]
    linarith only [h1]
  have hBhi_g : B_hi ≤ 1 + 1 / (2 * a) := by
    dsimp only [B_hi]
    have : 1 / (4 * a) + 1 / (4 * a) = 1 / (2 * a) := by field_simp [ha.ne']; ring
    linarith only [hx₂_g, hcadj_step, this]
  have hBhi_32 : B_hi ≤ 3 / 2 := by
    have : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
    linarith only [hBhi_g, this]
  have hBhi_pos : 0 ≤ B_hi := by
    have : 0 ≤ x₂ := (hx₁_pos.trans (hx₁_lt_xL.trans hxL_lt)).le
    dsimp only [B_hi]; positivity
  -- Gaussian bound `exp (a x² / 4) ≤ e √2 √Ps` on ALL `x ∈ [0, B_hi]`!
  have hGB_hi : ∀ x ∈ Icc (0 : ℝ) B_hi, Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := fun x hx => by
    have hP_lo : √a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have hexp_le : Real.exp (a / 2) ≤ 2 * Ps := by
      have h1 : 1 * Real.exp (a / 2) ≤ √a * Real.exp (a / 2) :=
        mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr ha1) (Real.exp_pos _).le
      linarith only [h1, hP_lo, hP_2Ps]
    have hxsq : a * x ^ 2 / 4 ≤ a / 4 + 1 := by
      have h1 : x ^ 2 ≤ (1 + 1 / (2 * a)) ^ 2 := pow_le_pow_left₀ hx.1 (hx.2.trans hBhi_g) 2
      have h2 : a * (1 + 1 / (2 * a)) ^ 2 / 4 = a / 4 + 1 / 4 + 1 / (16 * a) := by field_simp [ha.ne']; ring
      have h3 : 1 / (16 * a) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
      nlinarith only [h1, h2, h3, ha]
    calc Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a / 4 + 1) := Real.exp_le_exp.mpr hxsq
      _ = Real.exp 1 * Real.exp (a / 4) := by rw [Real.exp_add]; ring
      _ = Real.exp 1 * √(Real.exp (a / 2)) := by
          congr 1; rw [← Real.sqrt_sq (Real.exp_pos (a / 4)).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ Real.exp 1 * √(2 * Ps) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp_le) (Real.exp_pos 1).le
      _ = Real.exp 1 * √2 * √Ps := by rw [Real.sqrt_mul zero_le_two Ps]; ring
  -- Local `u_col` bound on ALL of `[0, B_hi]` (split at `x₂`: `hconj_col` + `hot_adj_conjRep_bound`)
  have hu_col_Bhi : ∀ (h : Lp ℂ 2 (ouMeasure a)), ∀ x ∈ Icc (0 : ℝ) B_hi,
      ‖ouRep ha (Φ z (Sr.op h)) x‖ ≤ cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖ := fun h x hx => by
    have ha_le32 : a ≤ a ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one a]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have hu_left : ∀ t ∈ Icc (0 : ℝ) x₂, ‖ouRep ha (Φ z (Sr.op h)) t‖ ≤ cs.M_u0 * a * ‖h‖ := fun t ht => by
      rw [norm_ouRep_eq_conj ha]
      have hG := hGB_hi t ⟨ht.1, ht.2.trans (by dsimp only [B_hi]; linarith only [show (0 : ℝ) ≤ c_adj / √‖z‖ by positivity])⟩
      have hc := hconj_col h t ht
      calc Real.exp (a * t ^ 2 / 4) * ‖conjRep ha (Φ z (Sr.op h)) t‖
          ≤ (Real.exp 1 * √2 * √Ps) * (cs.K_conj0 * a / √Ps * ‖h‖) :=
            mul_le_mul hG hc (norm_nonneg _) (by positivity)
        _ = (Real.exp 1 * √2 * cs.K_conj0) * a * ‖h‖ := by field_simp [(Real.sqrt_pos.mpr hPs0).ne']
        _ = cs.M_u0 * a * ‖h‖ := rfl
    rcases le_or_gt x x₂ with hx_le | hx_gt
    · refine (hu_left x ⟨hx.1, hx_le⟩).trans ?_
      have h1 : cs.M_u0 * a ≤ cs.M_u_all * a ^ (3 / 2 : ℝ) := by
        have hMu : cs.M_u0 ≤ cs.M_u_all := by
          unfold PreInterAmbConsts.M_u_all; linarith only [show 0 ≤ 20 * Real.exp 1 * √2 * √cs.K_bump0 by positivity]
        exact mul_le_mul hMu ha_le32 ha.le cs.M_u_all_nonneg
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    · -- On `(x₂, B_hi] ⊆ [x₂, 3/2]`, apply `BurnRows6a1.hot_adj_conjRep_bound`!
      let u_h : ouDomain ha := ⟨Φ z (Sr.op h), HΦ.mem z hzΦ (Sr.op h)⟩
      have hu_h : z • (u_h : Lp ℂ 2 (ouMeasure a)) -
          commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u_h = (Pr.Sr hν0).op h :=
        HΦ.right z hzΦ (Sr.op h)
      have haPs : a ≤ Ps ^ 2 / 3600 := by
        have h1 : 3600 * a ≤ Ps ^ 2 := by nlinarith only [h160a, hPs16, ha1]
        rw [le_div_iff₀ (by norm_num)]; linarith only [h1]
      have hz_sm : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ Ps ^ 2 / 3600 := by
        have h1 : |z.re| ≤ Ps ^ 2 / a ^ 12 := (Complex.abs_re_le_norm z).trans hzhi
        have ha12 : (7200 : ℝ) ≤ a ^ 12 := by
          calc (7200 : ℝ) ≤ 800 ^ 2 := by norm_num
            _ ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha800 2
            _ ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
        have h2 : Ps ^ 2 / a ^ 12 ≤ Ps ^ 2 / 7200 := div_le_div_of_nonneg_left (sq_nonneg Ps) (by norm_num) ha12
        have h3 : (1 - ν) * a / 2 + Pr.μ ≤ Ps ^ 2 / 7200 := by
          have : 7200 * ((1 - ν) * a / 2 + Pr.μ) ≤ Ps ^ 2 := by
            have h4 : (1 - ν) * a / 2 + Pr.μ ≤ a := by nlinarith only [hν1, hν2, hPμ0.2, ha800]
            have h5 : 7200 * a ≤ Ps ^ 2 := by nlinarith only [h160a, hPs16, ha800]
            nlinarith only [h4, h5]
          rw [le_div_iff₀ (by norm_num)]; linarith only [this]
        linarith only [h1, h2, h3]
      have hr20 : ∀ t ∈ Icc xL 2, ν⁻¹ * Pr.F t ≤ Ps ^ (-(20 : ℝ)) := fun t ht =>
        (hhotF_xL t ht.1).trans (Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num))
      have hm_tr : ∀ t ∈ Icc xL x₂, ouW a t ≤ (8 * Real.exp 1 * √a) / Ps := fun t ht => by
        have h1 : ouW a t ≤ 4 * Real.exp 1 * √a / P := ouW_le_sqrt_a_div_Pstar ha1 (hx₁_g.trans (hx₁_lt_xL.le.trans ht.1))
        refine h1.trans ?_
        rw [div_le_div_iff₀ hP_pos hPs0]
        have hpos : 0 ≤ 4 * Real.exp 1 * √a := by positivity
        nlinarith only [hPup, hpos]
      have hhot_adj := hot_adj_conjRep_bound Pr ha ha1 hν1 hν2.le hν0 hPμ0.2
        hPs16 haPs hxL_pos hxL_lt hx₂_32 (by have := cs.M_u0_nonneg; positivity)
        (by have := cs.M_SE0_pos; positivity) (by positivity)
        hz_sm hE_hot_xL hr20 hm_tr hlen_lo u_h h hu_h
        (fun t ht => hu_left t ⟨hxL_pos.le.trans ht.1, ht.2⟩) (hSE_col_op h)
        x ⟨hx_gt.le, hx.2.trans hBhi_32⟩
      have hKb_le : 16 * (8 * Real.exp 1 * √a) * (cs.M_u0 * a) ^ 2 +
          28800 * (cs.M_SE0 * √a) ^ 2 + 1 ≤ cs.K_bump0 * a ^ (3 : ℝ) := by
        have h1 : √a * a ^ 2 ≤ a ^ (3 : ℝ) := by
          have : √a ≤ a := by calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
            _ = a := Real.sqrt_mul_self ha.le
          have e : a ^ (3 : ℝ) = a * a ^ 2 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [e]; exact mul_le_mul_of_nonneg_right this (sq_nonneg a)
        have h2 : a ≤ a ^ (3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one a]
          exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
        have h3 : (1 : ℝ) ≤ a ^ (3 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
        have e1 : 16 * (8 * Real.exp 1 * √a) * (cs.M_u0 * a) ^ 2 =
            (16 * (8 * Real.exp 1) * cs.M_u0 ^ 2) * (√a * a ^ 2) := by ring
        have e2 : 28800 * (cs.M_SE0 * √a) ^ 2 = (28800 * cs.M_SE0 ^ 2) * a := by
          rw [mul_pow, Real.sq_sqrt ha.le]; ring
        rw [e1, e2]; unfold PreInterAmbConsts.K_bump0
        nlinarith only [h1, h2, h3, show 0 ≤ 16 * (8 * Real.exp 1) * cs.M_u0 ^ 2 by positivity,
          show 0 ≤ 28800 * cs.M_SE0 ^ 2 by positivity]
      have hsq_kb : Real.sqrt (Real.sqrt ((16 * (8 * Real.exp 1 * √a) * (cs.M_u0 * a) ^ 2 +
          28800 * (cs.M_SE0 * √a) ^ 2 + 1) ^ 2)) ≤ √cs.K_bump0 * a ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_sq (by positivity)]
        calc √(16 * (8 * Real.exp 1 * √a) * (cs.M_u0 * a) ^ 2 + 28800 * (cs.M_SE0 * √a) ^ 2 + 1)
            ≤ √(cs.K_bump0 * a ^ (3 : ℝ)) := Real.sqrt_le_sqrt hKb_le
          _ = √cs.K_bump0 * √(a ^ (3 : ℝ)) := Real.sqrt_mul cs.K_bump0_pos.le _
          _ = √cs.K_bump0 * a ^ (3 / 2 : ℝ) := by
              congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; norm_num
      rw [norm_ouRep_eq_conj ha]
      have hG := hGB_hi x hx
      calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (Φ z (Sr.op h)) x‖
          ≤ (Real.exp 1 * √2 * √Ps) * (20 * (√cs.K_bump0 * a ^ (3 / 2 : ℝ)) / √Ps * ‖h‖) :=
            mul_le_mul hG (hhot_adj.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_kb (by norm_num)) (Real.sqrt_nonneg _))
              (norm_nonneg h))) (norm_nonneg _) (by positivity)
        _ = (20 * Real.exp 1 * √2 * √cs.K_bump0) * a ^ (3 / 2 : ℝ) * ‖h‖ := by
            field_simp [(Real.sqrt_pos.mpr hPs0).ne']
        _ ≤ cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖ := by
            have : 20 * Real.exp 1 * √2 * √cs.K_bump0 ≤ cs.M_u_all := by
              unfold PreInterAmbConsts.M_u_all; linarith only [cs.M_u0_nonneg]
            gcongr
  -- Extended frame bound on ALL of `[0, B_hi]` via `BurnRows6a1.frame_extended_on_Icc`!
  have hv_col_Bhi : ∀ (h : Lp ℂ 2 (ouMeasure a)), ∀ x ∈ Icc (0 : ℝ) B_hi,
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Sr.op h))) x‖ ≤
        cs.M_v_all * a ^ (3 / 2 : ℝ) * ‖h‖ := fun h x hx => by
    let u_h : ouDomain ha := ⟨Φ z (Sr.op h), HΦ.mem z hzΦ (Sr.op h)⟩
    have haR : a ^ 2 ≤ ‖z‖ := by nlinarith only [hR270, ha1]
    have haB : 2 * (a * B_hi) ≤ √‖z‖ / 65 := by
      have h520 : 520 * a ≤ √‖z‖ := by
        have := Real.sqrt_le_sqrt hR270
        rwa [show 270400 * a ^ 2 = (520 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
      have h1 : 2 * (a * B_hi) ≤ 3 * a := by nlinarith only [hBhi_32, ha]
      linarith only [h1, h520, ha]
    have hE_hot : ∀ y, B_hi < y → (1 / 800) * Ps ^ 2 / (1 + y) ^ 2 ≤ Pr.E y := fun y hy => by
      have hy' : 1 + (Z - innerC0) / Ps < y :=
        lt_of_le_of_lt (by dsimp only [B_hi, x₂]; unfold xof; linarith only [show (0 : ℝ) ≤ c_adj / √‖z‖ by positivity]) hy
      have hhl := SectorRed.hot_lower hDir (by linarith only [hZ23]) (by linarith only [hc₀Z]) hy'
      rwa [hPEmax y] at hhl
    have hfr := frame_extended_on_Icc Pr ha hν1 hν2.le hPμ0.1 hPμ0.2 hΓ hR4225 haR
      hBhi_pos haB hPs0 (by norm_num : (0 : ℝ) < 1 / 800)
      (by have := cs.M_u_all_nonneg; positivity) (by have := cs.M_SE0_pos; positivity)
      hE_hot u_h (hu_col_Bhi h) (hSE_col_op h) hx
    have hx1_3 : 1 + x ≤ 3 := by linarith only [hx.2, hBhi_32]
    have hT12 : ν * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) +
        2 ^ 16 * (1 + x) ^ 2 * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) ≤
        ((1 + 2 ^ 16 * 9) * cs.M_u_all) * a ^ (3 / 2 : ℝ) * ‖h‖ := by
      have hx2_9 : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx1_3]
      have hnn : 0 ≤ cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖ := by have := cs.M_u_all_nonneg; positivity
      have h1 : ν * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) ≤ 1 * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) :=
        mul_le_mul_of_nonneg_right hν2.le hnn
      have h2 : 2 ^ 16 * (1 + x) ^ 2 * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) ≤
          2 ^ 16 * 9 * (cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_9 (by positivity)) hnn
      linarith only [h1, h2]
    have hT3 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x) *
        (cs.M_SE0 * √a * ‖h‖ / (√(1 / 800) * Ps)) ≤
        (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (29 * cs.M_SE0)) * a ^ (3 / 2 : ℝ) * ‖h‖ := by
      have hinv_w : 1 / √(ouW a x) = Real.exp (a * x ^ 2 / 4) := by
        have hsq : Real.exp (-(a * x ^ 2 / 4)) ^ 2 = ouW a x := by
          rw [← Real.exp_nat_mul]; unfold ouW; congr 1; push_cast; ring
        rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le, one_div, ← Real.exp_neg, neg_neg]
      have hssz : √(√‖z‖) ≤ √Ps := by
        have h1 : ‖z‖ ≤ Ps ^ 2 := hzhi.trans (div_le_self (sq_nonneg Ps) (one_le_pow₀ ha1))
        have h2 : √‖z‖ ≤ Ps := by calc √‖z‖ ≤ √(Ps ^ 2) := Real.sqrt_le_sqrt h1
          _ = Ps := Real.sqrt_sq hPs0.le
        exact Real.sqrt_le_sqrt h2
      have hF1 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x) ≤
          √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * Ps := by
        have hx6 : (1 + x) ^ (2 + 4) ≤ 3 ^ 6 := pow_le_pow_left₀ (by linarith only [hx.1]) hx1_3 6
        have hx10 : 0 ≤ 1 + x := by linarith only [hx.1]
        have hsplit : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x) =
            √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) * √(√‖z‖) * (1 / √(ouW a x)) := by
          have hfac0 : (0 : ℝ) ≤ ((2 + 4 : ℕ)! : ℝ) := Nat.cast_nonneg _
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]; ring
        rw [hsplit, hinv_w]
        calc √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) * √(√‖z‖) * Real.exp (a * x ^ 2 / 4)
            ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * √Ps * (Real.exp 1 * √2 * √Ps) := by
              have h6 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) :=
                Real.sqrt_le_sqrt (by gcongr)
              exact mul_le_mul (mul_le_mul h6 hssz (Real.sqrt_nonneg _) (by positivity))
                (hGB_hi x hx) (Real.exp_pos _).le (by positivity)
          _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (√Ps * √Ps) := by ring
          _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * Ps := by rw [Real.mul_self_sqrt hPs0.le]
      have hc29 : 1 / √(1 / 800 : ℝ) ≤ 29 := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : (1 : ℝ) ^ 2 ≤ (29 * √(1 / 800 : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      have hF2 : cs.M_SE0 * √a * ‖h‖ / (√(1 / 800) * Ps) ≤ 29 * cs.M_SE0 * √a / Ps * ‖h‖ := by
        calc cs.M_SE0 * √a * ‖h‖ / (√(1 / 800) * Ps)
            = (1 / √(1 / 800)) * (cs.M_SE0 * √a / Ps * ‖h‖) := by ring
          _ ≤ 29 * (cs.M_SE0 * √a / Ps * ‖h‖) := by
              have := cs.M_SE0_pos; gcongr
          _ = 29 * cs.M_SE0 * √a / Ps * ‖h‖ := by ring
      have hsqa_le : √a ≤ a ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      calc _ ≤ (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * Ps) * (29 * cs.M_SE0 * √a / Ps * ‖h‖) :=
            mul_le_mul hF1 hF2 (by have := cs.M_SE0_pos; positivity) (by positivity)
        _ = (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (29 * cs.M_SE0)) * √a * ‖h‖ := by
            field_simp [hPs0.ne']
        _ ≤ (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (29 * cs.M_SE0)) * a ^ (3 / 2 : ℝ) * ‖h‖ := by
            have := cs.M_SE0_pos; gcongr
    unfold PreInterAmbConsts.M_v_all
    linarith only [hfr, hT12, hT3,
      show ((1 + 2 ^ 16 * 9) * cs.M_u_all +
            √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (29 * cs.M_SE0)) * a ^ (3 / 2 : ℝ) * ‖h‖ =
        (1 + 2 ^ 16 * 9) * cs.M_u_all * a ^ (3 / 2 : ℝ) * ‖h‖ +
          √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (29 * cs.M_SE0) * a ^ (3 / 2 : ℝ) * ‖h‖ by ring]
  -- Now finish for EVERY prepared `g`!
  refine ⟨hzR, fun g hg => ?_⟩
  have hN0 : 0 ≤ C_N * a ^ D_N := by positivity
  obtain ⟨hloc_v0, hΦg_n, hv₀_n, hSE_Φg, hh_n⟩ :=
    preinter_v0_and_h_at Pr ha1 hν1 hν2.le hν0 hPμ0.1 hPμ0.2 rfl hP1 hPs0 hPup
      hx₁_g hx₁_pos (hx₁_lt_xL.trans hxL_lt) hx₂_32 hCinv0.le hN0 hR4225 hR270
      hDν hDV hΓ hDgood hΓ_eq HΦ hzΓ hzΦ hΓeq hΦeq hframe_norm hW_norm hFi hFm hr_out hg
  obtain ⟨hR1_eq, hR2_eq⟩ := prepared_elim_eq_sector Pr ha hν1 hν2.le hν0 hΓ hΓ_eq HΦ HR
    hzΓ hzΦ hzR hu hframe_eq g
  let v₀ := Γ_sc z g.2 + ((ν : ℂ)⁻¹) • (Γ_sc z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))
  let h := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ_sc z) (Φ z)) ((Pr.Sr hν0).op v₀)
  have hU_dom : R10.pairFormDomain ha (R z g) := R10.pairFormDomain.of_ouDomain (HR.mem z hzR g)
  have hh_a : ‖h‖ ≤ cs.C_h0 * a ^ (D_N + 1) / ‖z‖ := by
    have h4a : √(√a) ≤ a := by
      have h1 : √a ≤ a := by calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
        _ = a := Real.sqrt_mul_self ha.le
      calc √(√a) ≤ √a := Real.sqrt_le_sqrt h1
        _ ≤ a := h1
    have hpow : a ^ D_N * a = a ^ (D_N + 1) := by rw [Real.rpow_add_one ha.ne']
    refine hh_n.trans ?_
    unfold PreInterAmbConsts.C_h0
    calc C_inv * (2 ^ 41 * √(√a)) * (C_N * a ^ D_N) / ‖z‖
        ≤ C_inv * (2 ^ 41 * a) * (C_N * a ^ D_N) / ‖z‖ := by gcongr
      _ = C_inv * 2 ^ 41 * C_N * (a ^ D_N * a) / ‖z‖ := by ring
      _ = C_inv * 2 ^ 41 * C_N * a ^ (D_N + 1) / ‖z‖ := by rw [hpow]
  -- 1. Ambient gain `‖R z g‖ ≤ cs.C_amb * a ^ cs.D_amb / (‖z‖ * √P)`
  have hU_amb : ‖R z g‖ ≤ cs.C_amb * a ^ cs.D_amb / (‖z‖ * √P) := by
    have hPs_P_sq : √P / √Ps ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hPs0)]
      calc √P ≤ √(2 * Ps) := Real.sqrt_le_sqrt hP_2Ps
        _ = √2 * √Ps := Real.sqrt_mul zero_le_two Ps
        _ ≤ 2 * √Ps := by
            have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            nlinarith only [hsq2, Real.sqrt_nonneg Ps]
    have hcol_amb_P : ‖Φ z (Sr.op h)‖ ≤ 2 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) := by
      have h1 := hamb_col h
      have hpow : a * a ^ (D_N + 1) = a ^ (D_N + 2) := by
        rw [mul_comm, ← Real.rpow_add_one ha.ne']; congr 1; ring
      calc ‖Φ z (Sr.op h)‖ ≤ cs.K_amb0 * a / √Ps * (cs.C_h0 * a ^ (D_N + 1) / ‖z‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hh_a (by have := cs.K_amb0_nonneg; positivity))
        _ = (√P / √Ps) * (cs.K_amb0 * cs.C_h0 * (a * a ^ (D_N + 1)) / (‖z‖ * √P)) := by
            field_simp [(Real.sqrt_pos.mpr hP_pos).ne', (Real.sqrt_pos.mpr hPs0).ne', hRpos.ne']
        _ ≤ 2 * (cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P)) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hPs_P_sq
              (by have := cs.K_amb0_nonneg; have := cs.C_h0_nonneg; positivity)
        _ = 2 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) := by ring
    have hpow1 : a ^ D_N ≤ a ^ cs.D_amb := Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_amb; linarith)
    have hpow2 : a ^ (D_N + 2) ≤ a ^ cs.D_amb := Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_amb; linarith)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [hR1_eq]
      have h1 : ‖Φ z g.1 - (ν : ℂ) • Φ z (Sr.op h)‖ ≤ ‖Φ z g.1‖ + ‖Φ z (Sr.op h)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        exact mul_le_of_le_one_left (norm_nonneg _) hν2.le
      have h2 : 16 * (C_N * a ^ D_N) / (‖z‖ * √P) + 2 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) ≤
          cs.C_amb * a ^ cs.D_amb / (‖z‖ * √P) := by
        rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
        unfold PreInterAmbConsts.C_amb
        change 16 * (C_N * a ^ D_N) + 2 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) ≤
          (160 * C_N + 8 * cs.K_amb0 * cs.C_h0 + 1) * a ^ cs.D_amb
        have h1a : C_N * a ^ D_N ≤ C_N * a ^ cs.D_amb := mul_le_mul_of_nonneg_left hpow1 hCN0
        have h2a : cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) ≤ cs.K_amb0 * cs.C_h0 * a ^ cs.D_amb :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg cs.K_amb0_nonneg cs.C_h0_nonneg)
        have hCN_a : 0 ≤ C_N * a ^ cs.D_amb := by positivity
        have hK_a : 0 ≤ cs.K_amb0 * cs.C_h0 * a ^ cs.D_amb := by
          have := cs.K_amb0_nonneg; have := cs.C_h0_nonneg; positivity
        have ha_pos : 0 ≤ a ^ cs.D_amb := by positivity
        linarith only [h1a, h2a, hCN_a, hK_a, ha_pos]
      exact h1.trans ((add_le_add hΦg_n hcol_amb_P).trans h2)
    · rw [hR2_eq]
      have hB_col : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Sr.op h))‖ ≤
          7 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) := by
        calc _ ≤ ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ * ‖Φ z (Sr.op h)‖ := (frameOp _ _ _ _ _).le_opNorm _
          _ ≤ (7 / 2) * (2 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P)) :=
              mul_le_mul hframe_norm hcol_amb_P (norm_nonneg _) (by norm_num)
          _ = 7 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) := by ring
      have h1 : 160 * (C_N * a ^ D_N) / (‖z‖ * √P) + 7 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) / (‖z‖ * √P) ≤
          cs.C_amb * a ^ cs.D_amb / (‖z‖ * √P) := by
        rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
        unfold PreInterAmbConsts.C_amb
        change 160 * (C_N * a ^ D_N) + 7 * cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) ≤
          (160 * C_N + 8 * cs.K_amb0 * cs.C_h0 + 1) * a ^ cs.D_amb
        have h1a : C_N * a ^ D_N ≤ C_N * a ^ cs.D_amb := mul_le_mul_of_nonneg_left hpow1 hCN0
        have h2a : cs.K_amb0 * cs.C_h0 * a ^ (D_N + 2) ≤ cs.K_amb0 * cs.C_h0 * a ^ cs.D_amb :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg cs.K_amb0_nonneg cs.C_h0_nonneg)
        have hK_a : 0 ≤ cs.K_amb0 * cs.C_h0 * a ^ cs.D_amb := by
          have := cs.K_amb0_nonneg; have := cs.C_h0_nonneg; positivity
        have ha_pos : 0 ≤ a ^ cs.D_amb := by positivity
        linarith only [h1a, h2a, hK_a, ha_pos]
      exact (norm_add_le _ _).trans ((add_le_add hv₀_n hB_col).trans h1)
  -- 2. Local bound on `[0, B_hi]` (which contains `[0, x(K_w log Ps) + c_adj / √‖z‖]`)
  have hU_loc_Bhi : ∀ x ∈ Icc (0 : ℝ) B_hi,
      ‖ouRep ha (R z g).1 x‖ ≤ cs.C_loc * a ^ cs.D_loc / ‖z‖ ∧
      ‖ouRep ha (R z g).2 x‖ ≤ cs.C_loc * a ^ cs.D_loc / ‖z‖ := fun x hx => by
    have hx32 : x ∈ Icc (0 : ℝ) (3 / 2) := ⟨hx.1, hx.2.trans hBhi_32⟩
    have hpow1 : a ^ D_N ≤ a ^ cs.D_loc := Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_loc; linarith)
    have hpow2 : a ^ (3 / 2 : ℝ) * a ^ (D_N + 1) ≤ a ^ cs.D_loc := by
      rw [← Real.rpow_add ha]; exact Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_loc; linarith)
    have hmΦg : Φ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ g.1⟩
    have hmΦh : Φ z (Sr.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ (Sr.op h)⟩
    have hmBΦh : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Sr.op h)) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, frameOp_mem_ouDomain ha hΓ ν Pr.μ ⟨_, HΦ.mem z hzΦ (Sr.op h)⟩⟩
    have hmv₀ : v₀ ∈ formDomain ha := by
      have hmΓ2 : Γ_sc z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓ_eq.mem z hzΓ g.2⟩
      have hmΓ1 : Γ_sc z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓ_eq.mem z hzΓ g.1⟩
      have hmBΦg : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, frameOp_mem_ouDomain ha hΓ ν Pr.μ ⟨_, HΦ.mem z hzΦ g.1⟩⟩
      exact add_mem_formDomain ha hmΓ2 (smul_mem_formDomain ha _ (sub_mem_formDomain' ha hmΓ1 hmBΦg))
    constructor
    · have hsmΦh : (ν : ℂ) • Φ z (Sr.op h) ∈ formDomain ha := smul_mem_formDomain ha _ hmΦh
      rw [hR1_eq, ouRep_sub_of_mem' ha hmΦg hsmΦh (sub_mem_formDomain' ha hmΦg hsmΦh) hx.1,
        ouRep_smul_of_mem ha _ hmΦh hsmΦh hx.1]
      have htri : ‖ouRep ha (Φ z g.1) x - (ν : ℂ) * ouRep ha (Φ z (Sr.op h)) x‖ ≤
          ‖ouRep ha (Φ z g.1) x‖ + ‖ouRep ha (Φ z (Sr.op h)) x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        exact mul_le_of_le_one_left (norm_nonneg _) hν2.le
      have h1 := (hloc_v0 x hx32).1
      have h2 : ‖ouRep ha (Φ z (Sr.op h)) x‖ ≤ cs.M_u_all * cs.C_h0 * a ^ cs.D_loc / ‖z‖ := by
        calc _ ≤ cs.M_u_all * a ^ (3 / 2 : ℝ) * (cs.C_h0 * a ^ (D_N + 1) / ‖z‖) :=
              (hu_col_Bhi h x hx).trans (mul_le_mul_of_nonneg_left hh_a (by have := cs.M_u_all_nonneg; positivity))
          _ = cs.M_u_all * cs.C_h0 * (a ^ (3 / 2 : ℝ) * a ^ (D_N + 1)) / ‖z‖ := by ring
          _ ≤ cs.M_u_all * cs.C_h0 * a ^ cs.D_loc / ‖z‖ := by
              have := cs.M_u_all_nonneg; have := cs.C_h0_nonneg; gcongr
      refine htri.trans ((add_le_add h1 h2).trans ?_)
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hRpos.le
      unfold PreInterAmbConsts.C_loc
      change 2 ^ 35 * (C_N * a ^ D_N) + cs.M_u_all * cs.C_h0 * a ^ cs.D_loc ≤
        (5 * 2 ^ 35 * C_N + (cs.M_u_all + cs.M_v_all) * cs.C_h0 + 1) * a ^ cs.D_loc
      have h1a : C_N * a ^ D_N ≤ C_N * a ^ cs.D_loc := mul_le_mul_of_nonneg_left hpow1 hCN0
      have hCN_a : 0 ≤ C_N * a ^ cs.D_loc := by positivity
      have hMv_a : 0 ≤ cs.M_v_all * cs.C_h0 * a ^ cs.D_loc := by
        have := cs.M_v_all_nonneg; have := cs.C_h0_nonneg; positivity
      have ha_pos : 0 ≤ a ^ cs.D_loc := by positivity
      linarith only [h1a, hCN_a, hMv_a, ha_pos]
    · rw [hR2_eq, ouRep_add_of_mem ha hmv₀ hmBΦh (add_mem_formDomain ha hmv₀ hmBΦh) hx.1]
      have h1 := (hloc_v0 x hx32).2
      have h2 : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Sr.op h))) x‖ ≤
          cs.M_v_all * cs.C_h0 * a ^ cs.D_loc / ‖z‖ := by
        calc _ ≤ cs.M_v_all * a ^ (3 / 2 : ℝ) * (cs.C_h0 * a ^ (D_N + 1) / ‖z‖) :=
              (hv_col_Bhi h x hx).trans (mul_le_mul_of_nonneg_left hh_a (by have := cs.M_v_all_nonneg; positivity))
          _ = cs.M_v_all * cs.C_h0 * (a ^ (3 / 2 : ℝ) * a ^ (D_N + 1)) / ‖z‖ := by ring
          _ ≤ cs.M_v_all * cs.C_h0 * a ^ cs.D_loc / ‖z‖ := by
              have := cs.M_v_all_nonneg; have := cs.C_h0_nonneg; gcongr
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hRpos.le
      unfold PreInterAmbConsts.C_loc
      change 5 * 2 ^ 35 * (C_N * a ^ D_N) + cs.M_v_all * cs.C_h0 * a ^ cs.D_loc ≤
        (5 * 2 ^ 35 * C_N + (cs.M_u_all + cs.M_v_all) * cs.C_h0 + 1) * a ^ cs.D_loc
      have h1a : C_N * a ^ D_N ≤ C_N * a ^ cs.D_loc := mul_le_mul_of_nonneg_left hpow1 hCN0
      have hMu_a : 0 ≤ cs.M_u_all * cs.C_h0 * a ^ cs.D_loc := by
        have := cs.M_u_all_nonneg; have := cs.C_h0_nonneg; positivity
      have ha_pos : 0 ≤ a ^ cs.D_loc := by positivity
      linarith only [h1a, hMu_a, ha_pos]
  have hKw_le_Bhi : xof Ps innerC0 (K_w * Real.log Ps) + c_adj / √‖z‖ ≤ B_hi := by
    dsimp only [B_hi, x₂]; unfold xof
    have h1 : K_w * Real.log Ps ≤ Z := by rw [hZdef, hKWdef, ← hLdef]; nlinarith only [hKN0, hKw0, hL1]
    have := div_le_div_of_nonneg_right (show K_w * Real.log Ps - innerC0 ≤ Z - innerC0 by linarith only [h1]) hPs0.le
    linarith only [this]
  have hU_loc : ∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (K_w * Real.log Ps) + c_adj / √‖z‖),
      ‖ouRep ha (R z g).1 x‖ ≤ cs.C_loc * a ^ cs.D_loc / ‖z‖ ∧
      ‖ouRep ha (R z g).2 x‖ ≤ cs.C_loc * a ^ cs.D_loc / ‖z‖ := fun x hx =>
    hU_loc_Bhi x ⟨hx.1, hx.2.trans hKw_le_Bhi⟩
  -- 3. Phase bound `‖pinX (R z g)‖ ≤ cs.C_pin * a ^ cs.D_pin / (P * ‖z‖)`
  have hU_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ cs.C_pin * a ^ cs.D_pin / (P * ‖z‖) := by
    have hsub_strip : R10.obsStrip P (max K_w 1) ⊆ Icc (0 : ℝ) B_hi := by
      intro x hx
      have h1 := hobs_rc' hx
      obtain ⟨hx0, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp h1
      refine ⟨hx0, ?_⟩
      have h2 : η ≤ Z := by
        have h3 := (abs_le.mp hη).2
        rw [hZdef, hKWdef, hLdef]
        have hm : max K_w 1 + 1 ≤ 2 * (KN + K_w + 1800) := by
          have : max K_w 1 ≤ K_w + 1 := max_le (by linarith) (by linarith only [hKw0])
          linarith only [this, hKN0, hKw0]
        have hL1' : 1 ≤ Real.log Ps := by rwa [← hLdef]
        nlinarith only [h3, hm, hL1']
      have h3 : xof Ps innerC0 η ≤ x₂ := by
        unfold x₂ xof
        linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [h2]) hPs0.le]
      exact h3.trans (by dsimp only [B_hi]; linarith only [show (0 : ℝ) ≤ c_adj / √‖z‖ by positivity])
    have hst : R10.stripSup ha P (max K_w 1) (R z g) ≤ cs.C_loc * a ^ cs.D_loc / ‖z‖ :=
      R10.stripSup_le (by have := cs.C_loc_pos; positivity) fun x hx => hU_loc_Bhi x (hsub_strip hx)
    have hpb := R10.pinX_bound_of_stripSup (ha := ha) (ω := ω) (w' := asmW' K K' β ν y)
      (P := P) (M := max K_w 1) hP_pos hω hωs
      (fun x hx => (hpin_in x hx).1) (fun x hx => (hpin_in x hx).2) hU_dom
    calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖
        ≤ (C_pin_c / P) * (cs.C_loc * a ^ cs.D_loc / ‖z‖) :=
          hpb.trans (mul_le_mul (div_le_div_of_nonneg_right hpin_c_le hP_pos.le) hst
            (R10.stripSup_nonneg ha P (max K_w 1) (R z g)) (by positivity))
      _ = (C_pin_c * cs.C_loc) * a ^ cs.D_pin / (P * ‖z‖) := by
          unfold PreInterAmbConsts.D_pin; ring
      _ ≤ cs.C_pin * a ^ cs.D_pin / (P * ‖z‖) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : C_pin_c * cs.C_loc ≤ cs.C_pin := by unfold PreInterAmbConsts.C_pin; linarith
          gcongr
  -- 4. Weighted fuel energy `a^{-1/4} ‖SE (R z g).1‖ ≤ cs.C_SE a^{cs.D_SE} (1 / √(‖z‖ P) + 1 / ‖z‖)`
  have hU_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ ≤
      cs.C_SE * a ^ cs.D_SE / √(‖z‖ * P) + cs.C_SE * a ^ cs.D_SE / ‖z‖ := by
    have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have htri : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ ≤
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g.1)‖ +
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Sr.op h))‖ := by
      rw [hR1_eq, map_sub, map_smul]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      exact mul_le_of_le_one_left (norm_nonneg _) hν2.le
    have hpow1 : a ^ D_N ≤ a ^ cs.D_SE := Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_SE; linarith)
    have hpow2 : √a * a ^ (D_N + 1) ≤ a ^ cs.D_SE := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by unfold PreInterAmbConsts.D_SE; linarith)
    have ht1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g.1)‖ ≤
        cs.C_SE * a ^ cs.D_SE / √(‖z‖ * P) := by
      refine hSE_Φg.trans ?_
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h1 : 16 * C_N ≤ cs.C_SE := by
        unfold PreInterAmbConsts.C_SE
        change 16 * C_N ≤ 16 * C_N + cs.M_SE0 * cs.C_h0 + 1
        linarith only [mul_nonneg cs.M_SE0_pos.le cs.C_h0_nonneg]
      calc 16 * (C_N * a ^ D_N) = (16 * C_N) * a ^ D_N := by ring
        _ ≤ cs.C_SE * a ^ cs.D_SE := mul_le_mul h1 hpow1 (by positivity) cs.C_SE_pos.le
    have ht2 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Sr.op h))‖ ≤
        cs.C_SE * a ^ cs.D_SE / ‖z‖ := by
      calc _ ≤ cs.M_SE0 * √a * (cs.C_h0 * a ^ (D_N + 1) / ‖z‖) :=
            (hSE_col_op h).trans (mul_le_mul_of_nonneg_left hh_a (by have := cs.M_SE0_pos; positivity))
        _ = (cs.M_SE0 * cs.C_h0) * (√a * a ^ (D_N + 1)) / ‖z‖ := by ring
        _ ≤ cs.C_SE * a ^ cs.D_SE / ‖z‖ := by
            apply div_le_div_of_nonneg_right _ hRpos.le
            have h1 : cs.M_SE0 * cs.C_h0 ≤ cs.C_SE := by
              unfold PreInterAmbConsts.C_SE; linarith only [show 0 ≤ 16 * C_N by positivity]
            exact mul_le_mul h1 hpow2 (by positivity) cs.C_SE_pos.le
    exact (mul_le_of_le_one_left (norm_nonneg _) ha14).trans (htri.trans (add_le_add ht1 ht2))
  exact ⟨hU_dom, hU_amb, hU_loc, hU_pin, hU_SE⟩

end PreInterAmbientFamily

/-! ### Section 3: Reusable Steps 2–5 pinned-gain engine (`pre_pin_core_point`) & Lemma `preinterv4:pin` -/

section PreInterPin

variable {K K' : ℝ → ℝ → ℝ}

/-- Reusable polynomial-bookkeeping bundle for Steps 2–5 (`pre_pin_core_point`), used by BOTH
`preinterv4:pin` (sector `A₀ a² ≤ R ≤ P`, `h_end = 1 / (4 √R)`) AND `preinterv4:transition`
(transition `B a ≤ R ≤ 2 A_* a²`, `h_end = c_h / a`). -/
structure PrePinParams where
  J : ℝ
  C_ord : ℝ
  D_ord : ℝ
  C_amp : ℝ
  D_amp : ℝ
  C_z : ℝ
  D_z : ℝ
  C_ep : ℝ
  D_ep : ℝ
  C_N : ℝ
  D_N : ℝ
  K_Z : ℝ
  C_rel : ℝ
  C_pin_c : ℝ
  hJ0 : 0 ≤ J
  hCord0 : 0 ≤ C_ord
  hDord0 : 0 ≤ D_ord
  hCamp0 : 0 ≤ C_amp
  hDamp0 : 0 ≤ D_amp
  hCz0 : 0 ≤ C_z
  hDz0 : 0 ≤ D_z
  hCep0 : 0 ≤ C_ep
  hDep0 : 0 ≤ D_ep
  hCN0 : 0 ≤ C_N
  hDN0 : 0 ≤ D_N
  hKZ1 : 1 ≤ K_Z
  hCrel0 : 0 ≤ C_rel
  hCpinc0 : 0 ≤ C_pin_c

namespace PrePinParams

noncomputable def Cred : ℝ :=
  max (1 / (-fundY1 0) ^ 2) (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2)

noncomputable def Dbase (c : PrePinParams) : ℝ :=
  max (max (max c.D_ord c.D_amp) (max c.D_z c.D_ep)) c.D_N

noncomputable def Dpin (c : PrePinParams) : ℝ := c.Dbase + 11

noncomputable def K0 (c : PrePinParams) : ℝ := c.K_Z + 1

noncomputable def CJ (c : PrePinParams) : ℝ :=
  3 * ((Nat.ceil (2 * c.J))! : ℝ) * Real.exp 2

noncomputable def Bord (c : PrePinParams) : ℝ := c.C_ord + c.C_N
noncomputable def Bc (c : PrePinParams) : ℝ := 20 * c.Bord
noncomputable def Bbar (c : PrePinParams) : ℝ := 4001 * c.Bc + 4000 * (4 : ℝ) ^ c.J * c.C_N
noncomputable def Bhd (c : PrePinParams) : ℝ := c.Bbar + (4 : ℝ) ^ c.J * c.C_N + c.Bc
noncomputable def Bhd' (c : PrePinParams) : ℝ := 240 * c.Bhd
noncomputable def Brem (c : PrePinParams) : ℝ :=
  50 * c.Bbar + 20 * Real.sqrt c.CJ * c.C_N + 20 * c.Bord
noncomputable def Bep (c : PrePinParams) : ℝ :=
  6 * c.C_ep + 4 * (c.C_z + 2 * c.C_amp + c.C_N + 4 * c.Bhd')
noncomputable def Bder (c : PrePinParams) : ℝ :=
  4 * c.C_amp + 2 * (6 * c.C_amp + 4 * c.C_z + 2 * c.C_N)
noncomputable def Bcs (c : PrePinParams) : ℝ :=
  2 * c.Bep + 4 * (12 * c.Bder + 4 * c.C_z + 2 * c.C_amp + 3 * c.C_N)
noncomputable def BF (c : PrePinParams) : ℝ :=
  6 * c.C_rel * c.C_amp + 2 * c.K0 ^ 2 * c.Bcs + 4 * c.Bder + 2 * c.C_z + 2 * c.C_amp + 2 * c.C_N
noncomputable def Bd0 (c : PrePinParams) : ℝ :=
  4 * (3 * c.Bhd' + c.Bep + c.C_amp + 2 * c.K0 * c.BF)
noncomputable def Bftot (c : PrePinParams) : ℝ := c.BF + c.Bd0 / 2
noncomputable def Btr (c : PrePinParams) : ℝ :=
  Cred * ((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.C_amp) + 3 * c.Bhd')
noncomputable def Bwp (c : PrePinParams) : ℝ :=
  c.Btr + 2 * c.K0 ^ 2 * c.Bcs + c.Bd0 + (c.C_amp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)
noncomputable def Bst (c : PrePinParams) : ℝ := (1 + 90 * c.C_pin_c) * c.Bwp
noncomputable def Bpin (c : PrePinParams) : ℝ :=
  2 * (c.C_amp / (-fundY1 0)) + 2 * c.C_pin_c * c.Bwp
noncomputable def BE (c : PrePinParams) : ℝ :=
  20 * Real.sqrt c.K0 * c.Bst + 20 * c.Bpin + c.Bord + 4 * c.Bbar + 2 * c.Brem

lemma hh0_pos : 0 < -fundY1 0 := by linarith [(fundY1_bounds 0).2]
lemma Cred_nonneg : 0 ≤ Cred := le_trans (by positivity) (le_max_left _ _)
lemma Dbase_nonneg (c : PrePinParams) : 0 ≤ c.Dbase := le_trans c.hDN0 (le_max_right _ _)
lemma Dpin_nonneg (c : PrePinParams) : 0 ≤ c.Dpin := by unfold Dpin; linarith [c.Dbase_nonneg]
lemma K0_ge1 (c : PrePinParams) : 1 ≤ c.K0 := by unfold K0; linarith [c.hKZ1]
lemma CJ_nonneg (c : PrePinParams) : 0 ≤ c.CJ := by unfold CJ; positivity
lemma Bord_nonneg (c : PrePinParams) : 0 ≤ c.Bord := add_nonneg c.hCord0 c.hCN0
lemma Bc_nonneg (c : PrePinParams) : 0 ≤ c.Bc := mul_nonneg (by norm_num) c.Bord_nonneg
lemma Bbar_nonneg (c : PrePinParams) : 0 ≤ c.Bbar := by
  unfold Bbar; have := c.Bc_nonneg; have := c.hCN0
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Bhd_nonneg (c : PrePinParams) : 0 ≤ c.Bhd := by
  unfold Bhd; have := c.Bbar_nonneg; have := c.Bc_nonneg; have := c.hCN0
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Bhd'_nonneg (c : PrePinParams) : 0 ≤ c.Bhd' := mul_nonneg (by norm_num) c.Bhd_nonneg
lemma Brem_nonneg (c : PrePinParams) : 0 ≤ c.Brem := by
  unfold Brem; have := c.Bbar_nonneg; have := c.hCN0; have := c.Bord_nonneg; positivity
lemma Bep_nonneg (c : PrePinParams) : 0 ≤ c.Bep := by
  unfold Bep; have := c.hCep0; have := c.hCz0; have := c.hCamp0; have := c.hCN0; have := c.Bhd'_nonneg; positivity
lemma Bder_nonneg (c : PrePinParams) : 0 ≤ c.Bder := by
  unfold Bder; have := c.hCamp0; have := c.hCz0; have := c.hCN0; positivity
lemma Bcs_nonneg (c : PrePinParams) : 0 ≤ c.Bcs := by
  unfold Bcs; have := c.Bep_nonneg; have := c.Bder_nonneg; have := c.hCz0; have := c.hCamp0; have := c.hCN0; positivity
lemma BF_nonneg (c : PrePinParams) : 0 ≤ c.BF := by
  unfold BF; have := c.hCrel0; have := c.hCamp0; have := c.Bcs_nonneg; have := c.Bder_nonneg; have := c.hCz0; have := c.hCN0; positivity
lemma Bd0_nonneg (c : PrePinParams) : 0 ≤ c.Bd0 := by
  unfold Bd0; have := c.Bhd'_nonneg; have := c.Bep_nonneg; have := c.hCamp0; have := c.K0_ge1; have := c.BF_nonneg; positivity
lemma Bftot_nonneg (c : PrePinParams) : 0 ≤ c.Bftot := by
  unfold Bftot; have := c.BF_nonneg; have := c.Bd0_nonneg; positivity
lemma Btr_nonneg (c : PrePinParams) : 0 ≤ c.Btr := by
  unfold Btr; have := Cred_nonneg; have := c.Bftot_nonneg; have := c.K0_ge1; have := c.Bep_nonneg; have := c.hCamp0; have := c.Bhd'_nonneg; positivity
lemma Bwp_nonneg (c : PrePinParams) : 0 ≤ c.Bwp := by
  unfold Bwp; have := c.Btr_nonneg; have := c.Bcs_nonneg; have := c.Bd0_nonneg; have := c.hCamp0; have := hh0_pos; have := c.K0_ge1; have := c.hCrel0; positivity
lemma Bst_nonneg (c : PrePinParams) : 0 ≤ c.Bst := mul_nonneg (by linarith [c.hCpinc0]) c.Bwp_nonneg
lemma Bpin_nonneg (c : PrePinParams) : 0 ≤ c.Bpin := by
  unfold Bpin; have := c.hCamp0; have := hh0_pos; have := c.hCpinc0; have := c.Bwp_nonneg; positivity
lemma BE_nonneg (c : PrePinParams) : 0 ≤ c.BE := by
  unfold BE; have := c.Bst_nonneg; have := c.Bpin_nonneg; have := c.Bord_nonneg; have := c.Bbar_nonneg; have := c.Brem_nonneg; positivity

end PrePinParams

set_option maxHeartbeats 2500000 in
/-- **Reusable Steps 2–5 pinned-gain point theorem** (`pre_pin_core_point`):
at a single spectral point `z ∈ nonEig 𝓛` with `-(11/20) ‖z‖ ≤ z.re`, `10 a ≤ ‖z‖ ≤ P`,
`-(P/4) ≤ z.re`, given `‖R z g‖ ≤ C_ord a^{D_ord}`, local bound `‖(R z g)(x)‖ ≤ N_amp` on
`[x(-Z) - h_end, x(Z) + h_end]` with `h_end ∈ (0, 1/(4a)]`, `N_amp ≤ C_amp a^{D_amp}`,
`‖z‖ * N_amp ≤ C_z a^{D_z}`, and `N_amp / h_end ≤ C_ep a^{D_ep}`, proves:
* `R10.stripSup ha P M_obs (Q_p (R z g)) ≤ 2 * c.Bst * a ^ c.Dpin / P`
* `a^{-1/4} ‖√E (Q_p (R z g)).1‖ ≤ c.BE * a ^ c.Dpin / P`
* `‖ℓ (R z g)‖ ≤ c.Bpin * a ^ c.Dpin / P`. -/
theorem pre_pin_core_point {a ν β : ℝ} {y : V5}
    (c : PrePinParams)
    (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (hPE : Pr.E = profE K K' β ν y)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    {P Ps M_obs H Kg s Z h_end N_amp : ℝ}
    {z : ℂ} {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hP_eq : P = Pstar a)
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (hPs12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hP_Ps1 : P ≤ 2 * Ps) (hP_Ps2 : Ps ≤ 2 * P)
    (hP_exp : Real.exp (a / 2) ≤ P)
    (haP : a ≤ P / 1000) (haPs : a ≤ Ps / 1000)
    (hH6 : 6 ≤ H)
    (hZ10 : 10 ≤ Z) (hZPs : Z ≤ Ps / 100) (hZ_le : Z ≤ c.K0 * a)
    (hhend0 : 0 < h_end) (hhend_a : h_end ≤ 1 / (4 * a))
    (hNamp0 : 0 ≤ N_amp) (hNamp_le : N_amp ≤ c.C_amp * a ^ c.D_amp)
    (hzN_le : ‖z‖ * N_amp ≤ c.C_z * a ^ c.D_z)
    (hep_le : N_amp / h_end ≤ c.C_ep * a ^ c.D_ep)
    (hεrel_half : c.C_rel * a ^ 6 / Ps ≤ 1 / 2)
    (hzsec : -(11 / 20 * ‖z‖) ≤ z.re) (hz10a : 10 * a ≤ ‖z‖)
    (hzP : ‖z‖ ≤ P) (hzPs : ‖z‖ ≤ Ps) (hzre : -(P / 4) ≤ z.re)
    (hs1 : 1 ≤ s) (hs_Kg : xof P innerC0 (Kg * Real.log P) ≤ s)
    (hs_xh : s + 1 / P ≤ xof Ps innerC0 Z) (hxh_74 : xof Ps innerC0 Z + 1 / P ≤ 7 / 4)
    (hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z)) (hxh_hi : xof Ps innerC0 Z ≤ 5 / 4)
    (hxc_gauss : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z))
    (hxc_h : 1 / 2 ≤ xof Ps innerC0 (-Z) - h_end) (hxh_h : xof Ps innerC0 Z + h_end ≤ 3 / 2)
    (hobs_sub : R10.obsStrip P M_obs ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z))
    (hE_glob : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2)
    (hF_glob : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3)
    (hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2)
    (hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))))
    (hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20))
    (hE_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ)))
    (hE_core : ∀ x ∈ Ioc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z), Pr.E x ≤ Ps ^ 2)
    (hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - h_end) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1)
    (hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + h_end),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1)
    (hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20))
    (hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20))
    (hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η / innerQ η - 1| +
        |momF K K' β ν y Ps η / innerTheta η - 1| +
        |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ c.C_rel * a ^ 6 / Ps ∧
      |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ c.C_rel * a ^ 6 / Ps)
    (hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η|)
    (hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z))
    {Fa : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hFa_dom : R10.pairFormDomain ha Fa)
    (hFa_rep1 : ∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))
    (hFa_rep2 : ∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))
    (hFa_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), ‖ouRep ha Fa.1 x‖ ≤ 90 * P)
    (hFa_strip : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P)
    (hFa_hot : ∀ x ∈ Ioi (xof Ps innerC0 Z), Pr.E x * ‖ouRep ha Fa.1 x‖ ^ 2 ≤ 1)
    (hpin_den : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)|)
    (hCpinc : 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) ≤ c.C_pin_c)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hg : R10.PreparedLow P H c.J Kg (c.C_N * a ^ c.D_N) g)
    (hU_ord : ‖R z g‖ ≤ c.C_ord * a ^ c.D_ord)
    (hU_amp : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - h_end) (xof Ps innerC0 Z + h_end),
      ‖ouRep ha (R z g).1 x‖ ≤ N_amp ∧ ‖ouRep ha (R z g).2 x‖ ≤ N_amp) :
    R10.pairFormDomain ha (R z g) ∧
    R10.stripSup ha P M_obs (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
      2 * c.Bst * a ^ c.Dpin / P ∧
    a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤
      c.BE * a ^ c.Dpin / P ∧
    ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ c.Bpin * a ^ c.Dpin / P := by
  have hP0 : 0 < P := by linarith only [hP12]
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  have hZ0 : 0 ≤ Z := by linarith only [hZ10]
  have hsqP1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
  have hpow_le : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → a ^ e₁ ≤ a ^ e₂ := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha1 h
  have ha_ge : ∀ {e : ℝ}, 0 ≤ e → 1 ≤ a ^ e := fun h => Real.one_le_rpow ha1 h
  let aB : ℝ := a ^ c.Dbase
  have haB0 : 0 ≤ aB := by positivity
  have haB1 : 1 ≤ aB := ha_ge c.Dbase_nonneg
  have hD_ord : a ^ c.D_ord ≤ aB := hpow_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hD_amp : a ^ c.D_amp ≤ aB := hpow_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hD_z : a ^ c.D_z ≤ aB := hpow_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hD_ep : a ^ c.D_ep ≤ aB := hpow_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hD_N : a ^ c.D_N ≤ aB := hpow_le (le_max_right _ _)
  let N_g : ℝ := c.C_N * a ^ c.D_N
  let M_ord : ℝ := c.Bord * aB
  let M_c : ℝ := c.Bc * aB
  let M_bar : ℝ := c.Bbar * aB
  let M_hd : ℝ := c.Bhd * aB
  let M_hd' : ℝ := c.Bhd' * aB
  let M_rem : ℝ := c.Brem * aB
  let U : (ouDomain ha).prod (ouDomain ha) := ⟨R z g, HR.mem z hzR g⟩
  have hU_eq : z • (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g := HR.right z hzR g
  have hU_dom : R10.pairFormDomain ha (R z g) := R10.pairFormDomain.of_ouDomain U.2
  obtain ⟨gu, gv, hguc, hgvc, hgu_ae, hgv_ae, hg3, hgu_tail_raw⟩ := hg.exists_rep
  have hNg_le : N_g ≤ c.C_N * aB := mul_le_mul_of_nonneg_left hD_N c.hCN0
  have hU1n : ‖(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ≤ M_ord := by
    have h1 : ‖(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ≤ c.C_ord * a ^ c.D_ord :=
      (le_max_left ‖(R z g).1‖ ‖(R z g).2‖).trans (by rw [← Prod.norm_def]; exact hU_ord)
    have h2 : c.C_ord * a ^ c.D_ord ≤ c.C_ord * aB := mul_le_mul_of_nonneg_left hD_ord c.hCord0
    dsimp only [M_ord]; unfold PrePinParams.Bord
    nlinarith only [h1, h2, mul_nonneg c.hCN0 haB0]
  have hU2n : ‖(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ≤ M_ord := by
    have h1 : ‖(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ≤ c.C_ord * a ^ c.D_ord :=
      (le_max_right ‖(R z g).1‖ ‖(R z g).2‖).trans (by rw [← Prod.norm_def]; exact hU_ord)
    have h2 : c.C_ord * a ^ c.D_ord ≤ c.C_ord * aB := mul_le_mul_of_nonneg_left hD_ord c.hCord0
    dsimp only [M_ord]; unfold PrePinParams.Bord
    nlinarith only [h1, h2, mul_nonneg c.hCN0 haB0]
  have hg1n : ‖g.1‖ ≤ M_ord := by
    have h1 := hg.hnorm_fst.trans (div_le_self (by have := c.hCN0; positivity) hsqP1)
    dsimp only [M_ord]; unfold PrePinParams.Bord
    nlinarith only [h1, hNg_le, mul_nonneg c.hCord0 haB0]
  have hg2n : ‖g.2‖ ≤ M_ord := by
    have h1 := hg.hnorm_snd.trans (div_le_self (by have := c.hCN0; positivity) hsqP1)
    dsimp only [M_ord]; unfold PrePinParams.Bord
    nlinarith only [h1, hNg_le, mul_nonneg c.hCord0 haB0]
  -- Step 1: Coarse `P^8` bound on `[0, 3]`
  have hcoarse_raw := coarse_bound_on_three Pr ha ha1 hν1 hν2.le hν0 hμ0 hμ1 hP1 hP_exp
    (by linarith only [haP, hP0]) (mul_nonneg c.Bord_nonneg haB0) hzP hE_glob hF_glob U hU_eq hU1n hU2n hg1n hg2n
  have hcoarse : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_c * P ^ 8 ∧
      ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_c * P ^ 8 := fun x hx => by
    have h1 := hcoarse_raw x hx
    have heq : 20 * P ^ 8 * M_ord = M_c * P ^ 8 := by dsimp only [M_c, M_ord]; unfold PrePinParams.Bc; ring
    rwa [heq] at h1
  -- Step 2: Sector hot barrier + hot trace + rotated sector remote tail (`BurnRows6a1.preinter_step2_sector`)
  have hgu_tail : ∀ x, s ≤ x → ‖gu x‖ ≤ (c.C_N * aB) * P ^ (-H) * (1 + x) ^ c.J := fun x hx => by
    have h1 := hgu_tail_raw x (by linarith only [hs1, hx]) (hs_Kg.trans hx)
    refine h1.trans ?_
    have : 0 ≤ P ^ (-H) * (1 + x) ^ c.J := mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith only [hs1, hx]) _)
    calc N_g * P ^ (-H) * (1 + x) ^ c.J = N_g * (P ^ (-H) * (1 + x) ^ c.J) := by ring
      _ ≤ (c.C_N * aB) * (P ^ (-H) * (1 + x) ^ c.J) := mul_le_mul_of_nonneg_right hNg_le this
      _ = (c.C_N * aB) * P ^ (-H) * (1 + x) ^ c.J := by ring
  obtain ⟨hbar_sub, htrace_xh, hrem_raw⟩ := preinter_step2_sector Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc
    hP12 haP hH6 c.hJ0 (mul_nonneg c.hCN0 haB0) (mul_nonneg c.Bord_nonneg haB0) (mul_nonneg c.Bc_nonneg haB0)
    hzP hzsec hz10a hzre hs1 hs_xh hxh_74 hE_s3 hF_s3 hF_74 hexp_xh hexp_end
    U hU_eq hguc hgvc hgu_ae hgv_ae hgu_tail hU2n hcoarse
  have hMbar_eq : 4001 * M_c + 4000 * (4 : ℝ) ^ c.J * (c.C_N * aB) = M_bar := by
    dsimp only [M_bar, M_c]; unfold PrePinParams.Bbar; ring
  have hMhd_eq : (4001 * M_c + 4000 * (4 : ℝ) ^ c.J * (c.C_N * aB)) + (4 : ℝ) ^ c.J * (c.C_N * aB) + M_c = M_hd := by
    rw [hMbar_eq]; dsimp only [M_hd, M_bar, M_c]; unfold PrePinParams.Bhd; ring
  rw [hMbar_eq] at hbar_sub hrem_raw
  rw [hMhd_eq] at htrace_xh
  -- Convert Step 2 bounds to `Ps` scale
  have hPH2_Ps4 : P ^ (-H - 2) ≤ 16 * Ps ^ (-(4 : ℝ)) := by
    have h1 : P ^ (-H - 2) ≤ P ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
    have h2 : P ^ (-(4 : ℝ)) ≤ (Ps / 2) ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hP_Ps2]) (by norm_num)
    have h3 : (Ps / 2) ^ (-(4 : ℝ)) = 16 * Ps ^ (-(4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hPs0.le (by positivity)]
      have : (2 : ℝ)⁻¹ ^ (-(4 : ℝ)) = 16 := by
        rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
        norm_num
      rw [this]; ring
    linarith only [h1, h2, h3]
  have hP2_Ps2 : P ^ (-H - 2) ≤ 4 / Ps ^ 2 := by
    have h1 : P ^ (-H - 2) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
    have h2 : P ^ (-(2 : ℝ)) = 1 / P ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast, one_div]
    have h3 : 1 / P ^ 2 ≤ 4 / Ps ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hP0) (sq_pos_of_pos hPs0)]; nlinarith only [hP_Ps2, hP0, hPs0]
    linarith only [h1, h2, h3]
  have hMbar_le_Mhd : M_bar ≤ M_hd := by
    dsimp only [M_bar, M_hd]; unfold PrePinParams.Bhd
    have : 0 ≤ ((4 : ℝ) ^ c.J * c.C_N + c.Bc) * aB := by
      have := c.Bc_nonneg; have := c.hCN0; have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
    nlinarith only [this]
  have hhot_u_adj : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + h_end),
      ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_hd' * Ps ^ (-(4 : ℝ)) := fun x hx => by
    have h1 := hbar_sub x ⟨by linarith only [hx.1, show (0 : ℝ) < 1 / P by positivity], by linarith only [hx.2, hxh_h]⟩
    have h2 : 16 * M_bar ≤ M_hd' := by
      dsimp only [M_hd']; unfold PrePinParams.Bhd'
      nlinarith only [hMbar_le_Mhd, mul_nonneg c.Bbar_nonneg haB0]
    calc ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖
        ≤ M_bar * (16 * Ps ^ (-(4 : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left hPH2_Ps4 (mul_nonneg c.Bbar_nonneg haB0))
      _ = (16 * M_bar) * Ps ^ (-(4 : ℝ)) := by ring
      _ ≤ M_hd' * Ps ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hPs0.le _)
  have hhot_trace : ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ ≤ M_hd' / Ps ^ 2 ∧
      Ps⁻¹ * ‖ouRepD ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ ≤ M_hd' / Ps ^ 2 := by
    have h1 : ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ ≤
        60 * M_hd * P ^ (-H - 2) := (le_add_of_nonneg_right (by positivity)).trans htrace_xh
    have h2 : P⁻¹ * ‖ouRepD ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ ≤
        60 * M_hd * P ^ (-H - 2) := (le_add_of_nonneg_left (norm_nonneg _)).trans htrace_xh
    have h240 : 60 * M_hd * (4 / Ps ^ 2) = M_hd' / Ps ^ 2 := by
      dsimp only [M_hd', M_hd]; unfold PrePinParams.Bhd'; ring
    constructor
    · exact h1.trans ((mul_le_mul_of_nonneg_left hP2_Ps2 (by have := c.Bhd_nonneg; positivity)).trans_eq h240)
    · have hPsP : Ps⁻¹ ≤ 2 * P⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hPs0]
        have : 2 * P⁻¹ * Ps = 2 * Ps / P := by ring
        rw [this, one_le_div hP0]; exact hP_Ps1
      have h2' : Ps⁻¹ * ‖ouRepD ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ ≤
          2 * (60 * M_hd * P ^ (-H - 2)) := by
        calc _ ≤ (2 * P⁻¹) * ‖ouRepD ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖ :=
              mul_le_mul_of_nonneg_right hPsP (norm_nonneg _)
          _ = 2 * (P⁻¹ * ‖ouRepD ha (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 Z)‖) := by ring
          _ ≤ 2 * (60 * M_hd * P ^ (-H - 2)) := mul_le_mul_of_nonneg_left h2 zero_le_two
      have h480 : P ^ (-H - 2) ≤ 2 / Ps ^ 2 := by
        have h1' : P ^ (-H - 2) ≤ P ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
        have h2a : P ^ (-(3 : ℝ)) = 1 / P ^ 3 := by
          rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast, one_div]
        have h3a : 1 / P ^ 3 ≤ 2 / Ps ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hP0 3) (sq_pos_of_pos hPs0)]
          have : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hP_Ps2, hPs0]
          nlinarith only [this, hP12, sq_nonneg P]
        linarith only [h1', h2a, h3a]
      calc _ ≤ 2 * (60 * M_hd * (2 / Ps ^ 2)) := h2'.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h480 (by have := c.Bhd_nonneg; positivity)) zero_le_two)
        _ = M_hd' / Ps ^ 2 := by dsimp only [M_hd', M_hd]; unfold PrePinParams.Bhd'; ring
  -- Step 3 & 4: `BurnRows3c.prelow_step3_and_4_point`
  have hg3' : ∀ x ∈ Icc (0 : ℝ) 3, ‖gu x‖ ≤ c.C_N * aB ∧ ‖gv x‖ ≤ c.C_N * aB := fun x hx =>
    ⟨(hg3 x hx).1.trans hNg_le, (hg3 x hx).2.trans hNg_le⟩
  have hstep34 := prelow_step3_and_4_point Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc hPE hPF
    hP0 hPs12 hP_Ps1 hP_Ps2 haPs hZ10 hZPs hhend0 hhend_a hNamp0 (mul_nonneg c.hCN0 haB0)
    (mul_nonneg c.hCz0 haB0) (mul_nonneg c.Bhd'_nonneg haB0) (by have := c.hCrel0; positivity) hεrel_half
    (hzN_le.trans (mul_le_mul_of_nonneg_left hD_z c.hCz0)) hzPs
    hxc_lo hxh_hi hxc_h hxh_h hrel hW_den hcold_Y1' hcold_EF hhot_EF
    U hU_eq hguc hgvc hgu_ae hgv_ae hg3' hU_amp hhot_u_adj hhot_trace
    hω hωs hpin_sub hFa_dom hFa_rep1 hFa_rep2 hFa_strip hpin_den hCpinc c.hCpinc0
  -- Bound the outputs of `hstep34` polynomially in `a` (`a ^ c.Dpin`)
  obtain ⟨hpin_s34, hstrip_s34⟩ := hstep34
  have hNamp_B : N_amp ≤ c.C_amp * aB := hNamp_le.trans (mul_le_mul_of_nonneg_left hD_amp c.hCamp0)
  have hep_B : N_amp / h_end ≤ c.C_ep * aB := hep_le.trans (mul_le_mul_of_nonneg_left hD_ep c.hCep0)
  have hhend1 : h_end ≤ 1 / 4 := hhend_a.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1])
  have hN_ep_le : (6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd') ≤
      c.Bep * aB := by
    have h1 : (6 * N_amp) / h_end ≤ 6 * c.C_ep * aB := by
      rw [mul_div_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hep_B (by norm_num)
    have h2 : 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd') ≤
        4 * (c.C_z * aB + 2 * (c.C_amp * aB) + c.C_N * aB + 4 * M_hd') :=
      mul_le_mul (by linarith only [hhend1]) (by linarith only [hNamp_B])
        (by have := c.hCz0; have := c.hCN0; have := c.Bhd'_nonneg; positivity) (by norm_num)
    dsimp only [M_hd']; unfold PrePinParams.Bep
    linarith only [h1, h2,
      show (6 * c.C_ep + 4 * (c.C_z + 2 * c.C_amp + c.C_N + 4 * c.Bhd')) * aB =
        6 * c.C_ep * aB + 4 * (c.C_z * aB + 2 * (c.C_amp * aB) + c.C_N * aB + 4 * (c.Bhd' * aB)) by ring]
  have hN_der_le : 4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB)) ≤ c.Bder * aB := by
    unfold PrePinParams.Bder; linarith only [hNamp_B,
      show (4 * c.C_amp + 2 * (6 * c.C_amp + 4 * c.C_z + 2 * c.C_N)) * aB =
        4 * (c.C_amp * aB) + 2 * (6 * (c.C_amp * aB) + 4 * (c.C_z * aB) + 2 * (c.C_N * aB)) by ring]
  have hN_cs_le : 2 * ((6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd')) +
      4 * (12 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) +
        4 * (c.C_z * aB) + 2 * N_amp + 3 * (c.C_N * aB)) ≤ c.Bcs * (a * aB) := by
    have h1 : aB ≤ a * aB := by nlinarith only [ha1, haB0]
    have h2 : a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) ≤ c.Bder * (a * aB) := by
      calc _ ≤ a * (c.Bder * aB) := mul_le_mul_of_nonneg_left hN_der_le ha.le
        _ = c.Bder * (a * aB) := by ring
    unfold PrePinParams.Bcs
    nlinarith only [hN_ep_le, h2, h1, hNamp_B, c.Bep_nonneg, c.Bder_nonneg, c.hCz0, c.hCamp0, c.hCN0]
  have hN_F_le : 6 * (c.C_rel * a ^ 6) * N_amp +
      2 * Z ^ 2 * (2 * ((6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd')) +
        4 * (12 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) +
          4 * (c.C_z * aB) + 2 * N_amp + 3 * (c.C_N * aB))) +
      4 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) +
      2 * (c.C_z * aB) + 2 * N_amp + 2 * (c.C_N * aB) ≤ c.BF * (a ^ 6 * aB) := by
    have ha1_6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
    have ha_6 : a ≤ a ^ 6 := le_self_pow₀ ha1 (by norm_num)
    have ha3_6 : a ^ 3 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
    have hZ2 : Z ^ 2 ≤ c.K0 ^ 2 * a ^ 2 := by
      have := pow_le_pow_left₀ hZ0 hZ_le 2; rwa [mul_pow] at this
    have ht1 : 6 * (c.C_rel * a ^ 6) * N_amp ≤ (6 * c.C_rel * c.C_amp) * (a ^ 6 * aB) := by
      calc _ ≤ 6 * (c.C_rel * a ^ 6) * (c.C_amp * aB) := by have := c.hCrel0; gcongr
        _ = (6 * c.C_rel * c.C_amp) * (a ^ 6 * aB) := by ring
    have ht2 : 2 * Z ^ 2 * (2 * ((6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd')) +
        4 * (12 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) +
          4 * (c.C_z * aB) + 2 * N_amp + 3 * (c.C_N * aB))) ≤ (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 6 * aB) := by
      have hcs0 : 0 ≤ 2 * ((6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd')) +
          4 * (12 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) +
            4 * (c.C_z * aB) + 2 * N_amp + 3 * (c.C_N * aB)) := by
        have := c.hCz0; have := c.hCN0; have := c.Bhd'_nonneg; positivity
      calc _ ≤ 2 * (c.K0 ^ 2 * a ^ 2) * (c.Bcs * (a * aB)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ2 zero_le_two) hN_cs_le hcs0 (by have := c.K0_ge1; positivity)
        _ = (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 3 * aB) := by ring
        _ ≤ (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 6 * aB) := by have := c.Bcs_nonneg; have := c.K0_ge1; gcongr
    have ht3 : 4 * a * (4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))) ≤
        (4 * c.Bder) * (a ^ 6 * aB) := by
      calc _ ≤ 4 * a * (c.Bder * aB) := mul_le_mul_of_nonneg_left hN_der_le (by positivity)
        _ = (4 * c.Bder) * (a * aB) := by ring
        _ ≤ (4 * c.Bder) * (a ^ 6 * aB) := by have := c.Bder_nonneg; gcongr
    have ht4 : 2 * (c.C_z * aB) + 2 * N_amp + 2 * (c.C_N * aB) ≤ (2 * c.C_z + 2 * c.C_amp + 2 * c.C_N) * (a ^ 6 * aB) := by
      have h1 : 2 * (c.C_z * aB) + 2 * N_amp + 2 * (c.C_N * aB) ≤ (2 * c.C_z + 2 * c.C_amp + 2 * c.C_N) * aB := by
        linarith only [hNamp_B,
          show (2 * c.C_z + 2 * c.C_amp + 2 * c.C_N) * aB = 2 * (c.C_z * aB) + 2 * (c.C_amp * aB) + 2 * (c.C_N * aB) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith only [ha1_6, haB0]) (by linarith only [c.hCz0, c.hCamp0, c.hCN0]))
    unfold PrePinParams.BF
    linarith only [ht1, ht2, ht3, ht4,
      show (6 * c.C_rel * c.C_amp + 2 * c.K0 ^ 2 * c.Bcs + 4 * c.Bder + 2 * c.C_z + 2 * c.C_amp + 2 * c.C_N) * (a ^ 6 * aB) =
        (6 * c.C_rel * c.C_amp) * (a ^ 6 * aB) + (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 6 * aB) +
          (4 * c.Bder) * (a ^ 6 * aB) + (2 * c.C_z + 2 * c.C_amp + 2 * c.C_N) * (a ^ 6 * aB) by ring]
  -- Let `N_wp_raw` be the exact `N_wp` inside `hpin_s34` and `hstrip_s34` and bound it by `c.Bwp * a ^ (c.Dbase + 9)`!
  let N_ep := (6 * N_amp) / h_end + 16 * h_end * (c.C_z * aB + 2 * N_amp + c.C_N * aB + 4 * M_hd')
  let N_der := 4 * N_amp + 2 * (6 * N_amp + 4 * (c.C_z * aB) + 2 * (c.C_N * aB))
  let N_cs := 2 * N_ep + 4 * (12 * a * N_der + 4 * (c.C_z * aB) + 2 * N_amp + 3 * (c.C_N * aB))
  let N_F := 6 * (c.C_rel * a ^ 6) * N_amp + 2 * Z ^ 2 * N_cs + 4 * a * N_der + 2 * (c.C_z * aB) + 2 * N_amp + 2 * (c.C_N * aB)
  let N_d0 := 4 * (3 * M_hd' + N_ep + N_amp + 2 * Z * N_F)
  let N_ftot := N_F + N_d0 / 2
  let N_tr := PrePinParams.Cred * ((1 + Z) ^ 2 * N_ftot + Z * (N_ep + N_amp) + 3 * M_hd')
  let N_wp := N_tr + 2 * Z ^ 2 * N_cs + N_d0 + (N_amp / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6))
  have hNF0 : 0 ≤ N_F := by
    dsimp only [N_F, N_cs, N_der, N_ep, M_hd']
    have := c.hCrel0; have := c.hCz0; have := c.hCN0; have := c.Bhd'_nonneg; positivity
  have hNd0_le : N_d0 ≤ c.Bd0 * (a ^ 7 * aB) := by
    have ha7 : 1 ≤ a ^ 7 := one_le_pow₀ ha1
    have h1 : 3 * M_hd' + N_ep + N_amp ≤ (3 * c.Bhd' + c.Bep + c.C_amp) * (a ^ 7 * aB) := by
      have ha' : aB ≤ a ^ 7 * aB := by nlinarith only [ha7, haB0]
      have h0 : 3 * M_hd' + N_ep + N_amp ≤ (3 * c.Bhd' + c.Bep + c.C_amp) * aB := by
        dsimp only [M_hd']; linarith only [hN_ep_le, hNamp_B,
          show (3 * c.Bhd' + c.Bep + c.C_amp) * aB = 3 * (c.Bhd' * aB) + c.Bep * aB + c.C_amp * aB by ring]
      exact h0.trans (mul_le_mul_of_nonneg_left ha' (by linarith only [c.Bhd'_nonneg, c.Bep_nonneg, c.hCamp0]))
    have h2 : 2 * Z * N_F ≤ (2 * c.K0 * c.BF) * (a ^ 7 * aB) := by
      calc 2 * Z * N_F ≤ 2 * (c.K0 * a) * (c.BF * (a ^ 6 * aB)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le zero_le_two) hN_F_le hNF0 (by have := c.K0_ge1; positivity)
        _ = (2 * c.K0 * c.BF) * (a ^ 7 * aB) := by ring
    dsimp only [N_d0]; unfold PrePinParams.Bd0
    linarith only [h1, h2,
      show 4 * (3 * c.Bhd' + c.Bep + c.C_amp + 2 * c.K0 * c.BF) * (a ^ 7 * aB) =
        4 * ((3 * c.Bhd' + c.Bep + c.C_amp) * (a ^ 7 * aB) + (2 * c.K0 * c.BF) * (a ^ 7 * aB)) by ring]
  have hNftot_le : N_ftot ≤ c.Bftot * (a ^ 7 * aB) := by
    have ha67 : a ^ 6 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
    have h1 : N_F ≤ c.BF * (a ^ 7 * aB) := hN_F_le.trans (by have := c.BF_nonneg; gcongr)
    dsimp only [N_ftot]; unfold PrePinParams.Bftot
    linarith only [h1, hNd0_le,
      show (c.BF + c.Bd0 / 2) * (a ^ 7 * aB) = c.BF * (a ^ 7 * aB) + c.Bd0 * (a ^ 7 * aB) / 2 by ring]
  have hNtr_le : N_tr ≤ c.Btr * (a ^ 9 * aB) := by
    have h1Z : (1 + Z) ^ 2 ≤ (1 + c.K0) ^ 2 * a ^ 2 := by
      have h1 : 1 + Z ≤ (1 + c.K0) * a := by nlinarith only [hZ_le, ha1]
      have := pow_le_pow_left₀ (by linarith only [hZ0]) h1 2
      rwa [mul_pow] at this
    have hNft0 : 0 ≤ N_ftot := by
      dsimp only [N_ftot, N_d0, N_ep, M_hd']
      have := c.Bhd'_nonneg; have := c.hCz0; have := c.hCN0; positivity
    have ht1 : (1 + Z) ^ 2 * N_ftot ≤ ((1 + c.K0) ^ 2 * c.Bftot) * (a ^ 9 * aB) := by
      calc _ ≤ ((1 + c.K0) ^ 2 * a ^ 2) * (c.Bftot * (a ^ 7 * aB)) :=
            mul_le_mul h1Z hNftot_le hNft0 (by have := c.K0_ge1; positivity)
        _ = ((1 + c.K0) ^ 2 * c.Bftot) * (a ^ 9 * aB) := by ring
    have ha19 : a ≤ a ^ 9 := le_self_pow₀ ha1 (by norm_num)
    have ha09 : 1 ≤ a ^ 9 := one_le_pow₀ ha1
    have ht2 : Z * (N_ep + N_amp) ≤ (c.K0 * (c.Bep + c.C_amp)) * (a ^ 9 * aB) := by
      have h0 : 0 ≤ N_ep + N_amp := by
        dsimp only [N_ep, M_hd']; have := c.Bhd'_nonneg; have := c.hCz0; have := c.hCN0; positivity
      calc Z * (N_ep + N_amp) ≤ (c.K0 * a) * ((c.Bep + c.C_amp) * aB) :=
            mul_le_mul hZ_le (by linarith only [hN_ep_le, hNamp_B,
              show (c.Bep + c.C_amp) * aB = c.Bep * aB + c.C_amp * aB by ring]) h0 (by have := c.K0_ge1; positivity)
        _ = (c.K0 * (c.Bep + c.C_amp)) * (a * aB) := by ring
        _ ≤ (c.K0 * (c.Bep + c.C_amp)) * (a ^ 9 * aB) := by
            have := c.K0_ge1; have := c.Bep_nonneg; have := c.hCamp0; gcongr
    have ht3 : 3 * M_hd' ≤ (3 * c.Bhd') * (a ^ 9 * aB) := by
      dsimp only [M_hd']
      have : aB ≤ a ^ 9 * aB := by nlinarith only [ha09, haB0]
      calc 3 * (c.Bhd' * aB) = (3 * c.Bhd') * aB := by ring
        _ ≤ (3 * c.Bhd') * (a ^ 9 * aB) := mul_le_mul_of_nonneg_left this (by linarith only [c.Bhd'_nonneg])
    dsimp only [N_tr]; unfold PrePinParams.Btr
    have hsum : (1 + Z) ^ 2 * N_ftot + Z * (N_ep + N_amp) + 3 * M_hd' ≤
        ((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.C_amp) + 3 * c.Bhd') * (a ^ 9 * aB) := by
      linarith only [ht1, ht2, ht3,
        show ((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.C_amp) + 3 * c.Bhd') * (a ^ 9 * aB) =
          ((1 + c.K0) ^ 2 * c.Bftot) * (a ^ 9 * aB) + (c.K0 * (c.Bep + c.C_amp)) * (a ^ 9 * aB) +
            (3 * c.Bhd') * (a ^ 9 * aB) by ring]
    calc _ ≤ PrePinParams.Cred * (((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.C_amp) + 3 * c.Bhd') * (a ^ 9 * aB)) :=
          mul_le_mul_of_nonneg_left hsum PrePinParams.Cred_nonneg
      _ = _ := by ring
  have hNwp_le : N_wp ≤ c.Bwp * (a ^ 9 * aB) := by
    have ha39 : a ^ 3 ≤ a ^ 9 := pow_le_pow_right₀ ha1 (by norm_num)
    have ha69 : a ^ 6 ≤ a ^ 9 := pow_le_pow_right₀ ha1 (by norm_num)
    have ha79 : a ^ 7 ≤ a ^ 9 := pow_le_pow_right₀ ha1 (by norm_num)
    have hZ2 : Z ^ 2 ≤ c.K0 ^ 2 * a ^ 2 := by have := pow_le_pow_left₀ hZ0 hZ_le 2; rwa [mul_pow] at this
    have ht2 : 2 * Z ^ 2 * N_cs ≤ (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 9 * aB) := by
      have hcs0 : 0 ≤ N_cs := by
        dsimp only [N_cs, N_der, N_ep, M_hd']; have := c.Bhd'_nonneg; have := c.hCz0; have := c.hCN0; positivity
      calc 2 * Z ^ 2 * N_cs ≤ 2 * (c.K0 ^ 2 * a ^ 2) * (c.Bcs * (a * aB)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ2 zero_le_two) hN_cs_le hcs0 (by have := c.K0_ge1; positivity)
        _ = (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 3 * aB) := by ring
        _ ≤ (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 9 * aB) := by have := c.K0_ge1; have := c.Bcs_nonneg; gcongr
    have ht3 : N_d0 ≤ c.Bd0 * (a ^ 9 * aB) := hNd0_le.trans (by have := c.Bd0_nonneg; gcongr)
    have ht4 : (N_amp / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6)) ≤
        ((c.C_amp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)) * (a ^ 9 * aB) := by
      have hh0 := PrePinParams.hh0_pos
      have h1 : N_amp / (-fundY1 0) ≤ (c.C_amp / (-fundY1 0)) * aB := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNamp_B hh0.le
      have h2 : Z + 4 + 3 * (c.C_rel * a ^ 6) ≤ (c.K0 + 4 + 3 * c.C_rel) * a ^ 9 := by
        have ha19 : a ≤ a ^ 9 := le_self_pow₀ ha1 (by norm_num)
        have ha09 : 1 ≤ a ^ 9 := one_le_pow₀ ha1
        have hZ9 : Z ≤ c.K0 * a ^ 9 := hZ_le.trans (mul_le_mul_of_nonneg_left ha19 (by linarith only [c.K0_ge1]))
        have h3c : 3 * (c.C_rel * a ^ 6) ≤ (3 * c.C_rel) * a ^ 9 := by
          rw [← mul_assoc]; have := c.hCrel0; gcongr
        nlinarith only [hZ9, h3c, ha09]
      calc _ ≤ ((c.C_amp / (-fundY1 0)) * aB) * ((c.K0 + 4 + 3 * c.C_rel) * a ^ 9) :=
            mul_le_mul h1 h2 (by have := c.hCrel0; positivity) (by have := c.hCamp0; positivity)
        _ = ((c.C_amp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)) * (a ^ 9 * aB) := by ring
    dsimp only [N_wp]; unfold PrePinParams.Bwp
    linarith only [hNtr_le, ht2, ht3, ht4,
      show (c.Btr + 2 * c.K0 ^ 2 * c.Bcs + c.Bd0 + (c.C_amp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)) * (a ^ 9 * aB) =
        c.Btr * (a ^ 9 * aB) + (2 * c.K0 ^ 2 * c.Bcs) * (a ^ 9 * aB) + c.Bd0 * (a ^ 9 * aB) +
          ((c.C_amp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)) * (a ^ 9 * aB) by ring]
  have ha9B_le : a ^ 9 * aB ≤ a ^ c.Dpin := by
    dsimp only [aB]; rw [← Real.rpow_natCast a 9, ← Real.rpow_add ha]
    exact hpow_le (by unfold PrePinParams.Dpin; push_cast; linarith)
  have hMst_le : (1 + 90 * c.C_pin_c) * N_wp ≤ c.Bst * (a ^ 9 * aB) := by
    unfold PrePinParams.Bst
    calc _ ≤ (1 + 90 * c.C_pin_c) * (c.Bwp * (a ^ 9 * aB)) :=
          mul_le_mul_of_nonneg_left hNwp_le (by linarith only [c.hCpinc0])
      _ = _ := by ring
  -- Pin bound
  have hpin_fin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ c.Bpin * a ^ c.Dpin / P := by
    have hPs1' : 1 ≤ Ps := hPs1
    have h1 : 2 * (N_amp / (-fundY1 0)) + 2 * c.C_pin_c * N_wp / Ps ≤ c.Bpin * (a ^ 9 * aB) := by
      have hh0 := PrePinParams.hh0_pos
      have ha9 : aB ≤ a ^ 9 * aB := by nlinarith only [one_le_pow₀ ha1 (n := 9), haB0]
      have ht1 : 2 * (N_amp / (-fundY1 0)) ≤ (2 * (c.C_amp / (-fundY1 0))) * (a ^ 9 * aB) := by
        calc 2 * (N_amp / (-fundY1 0)) ≤ 2 * (c.C_amp * aB / (-fundY1 0)) := by gcongr
          _ = (2 * (c.C_amp / (-fundY1 0))) * aB := by ring
          _ ≤ (2 * (c.C_amp / (-fundY1 0))) * (a ^ 9 * aB) := by have := c.hCamp0; gcongr
      have ht2 : 2 * c.C_pin_c * N_wp / Ps ≤ (2 * c.C_pin_c * c.Bwp) * (a ^ 9 * aB) := by
        have hNwp0 : 0 ≤ N_wp := by
          dsimp only [N_wp, N_tr, N_ftot, N_d0, N_cs, N_der, N_ep, M_hd']
          have := PrePinParams.Cred_nonneg; have := PrePinParams.hh0_pos
          have := c.hCrel0; have := c.hCz0; have := c.hCN0; have := c.Bhd'_nonneg; positivity
        exact (div_le_self (by have := c.hCpinc0; positivity) hPs1').trans (by
          calc 2 * c.C_pin_c * N_wp ≤ 2 * c.C_pin_c * (c.Bwp * (a ^ 9 * aB)) :=
                mul_le_mul_of_nonneg_left hNwp_le (by linarith only [c.hCpinc0])
            _ = _ := by ring)
      unfold PrePinParams.Bpin
      linarith only [ht1, ht2,
        show (2 * (c.C_amp / (-fundY1 0)) + 2 * c.C_pin_c * c.Bwp) * (a ^ 9 * aB) =
          (2 * (c.C_amp / (-fundY1 0))) * (a ^ 9 * aB) + (2 * c.C_pin_c * c.Bwp) * (a ^ 9 * aB) by ring]
    exact hpin_s34.trans (div_le_div_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_left ha9B_le c.Bpin_nonneg)) hP0.le)
  -- Strip sup bound
  have hstrip_core : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1 x‖ ≤ c.Bst * (a ^ 9 * aB) / Ps ∧
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).2 x‖ ≤ c.Bst * (a ^ 9 * aB) / Ps := fun x hx =>
    ⟨(hstrip_s34 x hx).1.trans (div_le_div_of_nonneg_right hMst_le hPs0.le),
     (hstrip_s34 x hx).2.trans (div_le_div_of_nonneg_right hMst_le hPs0.le)⟩
  have hstrip_fin : R10.stripSup ha P M_obs (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
      2 * c.Bst * a ^ c.Dpin / P := by
    refine R10.stripSup_le (by have := c.Bst_nonneg; positivity) fun x hx => ?_
    have hPs_P : c.Bst * (a ^ 9 * aB) / Ps ≤ 2 * c.Bst * a ^ c.Dpin / P := by
      have h1 : c.Bst * (a ^ 9 * aB) ≤ c.Bst * a ^ c.Dpin := mul_le_mul_of_nonneg_left ha9B_le c.Bst_nonneg
      rw [div_le_div_iff₀ hPs0 hP0]
      have h2 : c.Bst * (a ^ 9 * aB) * P ≤ (c.Bst * a ^ c.Dpin) * (2 * Ps) :=
        mul_le_mul h1 hP_Ps1 hP0.le (by have := c.Bst_nonneg; positivity)
      linarith only [h2, show (c.Bst * a ^ c.Dpin) * (2 * Ps) = 2 * c.Bst * a ^ c.Dpin * Ps by ring]
    exact ⟨(hstrip_core x (hobs_sub hx)).1.trans hPs_P, (hstrip_core x (hobs_sub hx)).2.trans hPs_P⟩
  -- Step 5: Weighted fuel energy (`BurnRows3c.prelow_step5_weighted_fuel`)
  have hxc_xh : xof Ps innerC0 (-Z) < xof Ps innerC0 Z := by
    unfold xof; linarith only [div_lt_div_of_pos_right (show -Z - innerC0 < Z - innerC0 by linarith only [hZ10]) hPs0]
  have hxc_len : xof Ps innerC0 Z - xof Ps innerC0 (-Z) ≤ 4 * Z / Ps := by
    unfold xof; have e : 1 + (Z - innerC0) / Ps - (1 + (-Z - innerC0) / Ps) = 2 * Z / Ps := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by linarith only [hZ10]) hPs0.le
  have hE_hot2 : ∀ x ∈ Ioc (xof Ps innerC0 Z) 2, Pr.E x ≤ 4 * P ^ 2 := fun x hx =>
    hE_glob x (by linarith only [hxc_lo, hxc_xh, hx.1])
  have hu_hot2 : ∀ x ∈ Ioc (xof Ps innerC0 Z) 2, ‖ouRep ha (R z g).1 x‖ ≤ M_bar / P ^ 2 := fun x hx => by
    have h1 := hbar_sub x ⟨by linarith only [hx.1, show (0 : ℝ) < 1 / P by positivity], by linarith only [hx.2]⟩
    have h2 : P ^ (-H - 2) ≤ 1 / P ^ 2 := by
      calc P ^ (-H - 2) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
        _ = 1 / P ^ 2 := by
            rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast, one_div]
    exact h1.trans (by
      calc M_bar * P ^ (-H - 2) ≤ M_bar * (1 / P ^ 2) := mul_le_mul_of_nonneg_left h2 (mul_nonneg c.Bbar_nonneg haB0)
        _ = M_bar / P ^ 2 := by ring)
  have hu_rem2 : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖ouRep ha (R z g).1 x‖ ^ 2 ≤ M_rem ^ 2 / P ^ 2 := by
    have hcoeff : 2300 * M_bar ^ 2 + 250 * c.CJ * (c.C_N * aB) ^ 2 + 250 * M_ord ^ 2 ≤ M_rem ^ 2 := by
      dsimp only [M_rem, M_bar, M_ord]; unfold PrePinParams.Brem
      have h1 : 0 ≤ c.Bbar := c.Bbar_nonneg
      have h2 : 0 ≤ Real.sqrt c.CJ * c.C_N := by have := c.hCN0; positivity
      have h3 : 0 ≤ c.Bord := c.Bord_nonneg
      have hsqCJ : Real.sqrt c.CJ ^ 2 = c.CJ := Real.sq_sqrt c.CJ_nonneg
      have hexp : ((50 * c.Bbar + 20 * Real.sqrt c.CJ * c.C_N + 20 * c.Bord) * aB) ^ 2 =
          (2500 * c.Bbar ^ 2 + 400 * c.CJ * c.C_N ^ 2 + 400 * c.Bord ^ 2 +
            2000 * c.Bbar * (Real.sqrt c.CJ * c.C_N) + 2000 * c.Bbar * c.Bord +
            800 * (Real.sqrt c.CJ * c.C_N) * c.Bord) * aB ^ 2 := by
        rw [mul_pow]; congr 1
        have e : (50 * c.Bbar + 20 * Real.sqrt c.CJ * c.C_N + 20 * c.Bord) ^ 2 =
            2500 * c.Bbar ^ 2 + 400 * (Real.sqrt c.CJ ^ 2) * c.C_N ^ 2 + 400 * c.Bord ^ 2 +
              2000 * c.Bbar * (Real.sqrt c.CJ * c.C_N) + 2000 * c.Bbar * c.Bord +
              800 * (Real.sqrt c.CJ * c.C_N) * c.Bord := by ring
        rw [e, hsqCJ]
      rw [hexp]
      have hnn1 : 0 ≤ 2000 * c.Bbar * (Real.sqrt c.CJ * c.C_N) := by positivity
      have hnn2 : 0 ≤ 2000 * c.Bbar * c.Bord := by positivity
      have hnn3 : 0 ≤ 800 * (Real.sqrt c.CJ * c.C_N) * c.Bord := by positivity
      nlinarith only [hnn1, hnn2, hnn3, sq_nonneg c.Bbar, sq_nonneg c.C_N, c.CJ_nonneg, sq_nonneg c.Bord, sq_nonneg aB]
    have hP2H : P ^ (-(2 * H)) ≤ 1 / P ^ 2 := by
      calc P ^ (-(2 * H)) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
        _ = 1 / P ^ 2 := by
            rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast, one_div]
    calc _ ≤ (2300 * M_bar ^ 2 + 250 * c.CJ * (c.C_N * aB) ^ 2 + 250 * M_ord ^ 2) * P ^ (-(2 * H)) := hrem_raw
      _ ≤ M_rem ^ 2 * (1 / P ^ 2) := mul_le_mul hcoeff hP2H (Real.rpow_nonneg hP0.le _) (sq_nonneg M_rem)
      _ = M_rem ^ 2 / P ^ 2 := by ring
  have hstep5 := prelow_step5_weighted_fuel Pr ha ha1 hP12 hPs12 hP_Ps1 hP_Ps2 (by linarith only [hZ10])
    (by linarith only [hxc_lo]) hxc_xh (by linarith only [hxh_hi]) hxc_len hxc_gauss
    (by have := c.Bst_nonneg; positivity) (by have := c.Bpin_nonneg; positivity)
    (mul_nonneg c.Bord_nonneg haB0) (mul_nonneg c.Bbar_nonneg haB0) (mul_nonneg c.Brem_nonneg haB0)
    hP_eq hU_dom hFa_dom hpin_fin hU1n (fun x hx => (hstrip_core x hx).1)
    hE_cold hE_core hE_hot2 hFa_cold hFa_hot hu_hot2 hu_rem2
  have hE_fin : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤ c.BE * a ^ c.Dpin / P := by
    refine hstep5.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    have hsqZ : Real.sqrt Z * (a ^ 9 * aB) ≤ Real.sqrt c.K0 * a ^ c.Dpin := by
      have h1 : Real.sqrt Z ≤ Real.sqrt c.K0 * Real.sqrt a := by
        calc Real.sqrt Z ≤ Real.sqrt (c.K0 * a) := Real.sqrt_le_sqrt hZ_le
          _ = Real.sqrt c.K0 * Real.sqrt a := Real.sqrt_mul (by linarith only [c.K0_ge1]) a
      have h2 : Real.sqrt a * (a ^ 9 * aB) ≤ a ^ c.Dpin := by
        dsimp only [aB]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a 9, ← Real.rpow_add ha, ← Real.rpow_add ha]
        exact hpow_le (by unfold PrePinParams.Dpin; push_cast; linarith)
      calc Real.sqrt Z * (a ^ 9 * aB) ≤ (Real.sqrt c.K0 * Real.sqrt a) * (a ^ 9 * aB) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.sqrt c.K0 * (Real.sqrt a * (a ^ 9 * aB)) := by ring
        _ ≤ Real.sqrt c.K0 * a ^ c.Dpin := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have haB_D : aB ≤ a ^ c.Dpin := hpow_le (by unfold PrePinParams.Dpin; linarith)
    have ht1 : 20 * Real.sqrt Z * (c.Bst * (a ^ 9 * aB)) ≤ (20 * Real.sqrt c.K0 * c.Bst) * a ^ c.Dpin := by
      calc 20 * Real.sqrt Z * (c.Bst * (a ^ 9 * aB)) = 20 * c.Bst * (Real.sqrt Z * (a ^ 9 * aB)) := by ring
        _ ≤ 20 * c.Bst * (Real.sqrt c.K0 * a ^ c.Dpin) := mul_le_mul_of_nonneg_left hsqZ (by linarith only [c.Bst_nonneg])
        _ = (20 * Real.sqrt c.K0 * c.Bst) * a ^ c.Dpin := by ring
    have ht3 : M_ord + 4 * M_bar + 2 * M_rem ≤ (c.Bord + 4 * c.Bbar + 2 * c.Brem) * a ^ c.Dpin := by
      dsimp only [M_ord, M_bar, M_rem]
      have h0 : 0 ≤ c.Bord + 4 * c.Bbar + 2 * c.Brem := by linarith only [c.Bord_nonneg, c.Bbar_nonneg, c.Brem_nonneg]
      calc _ = (c.Bord + 4 * c.Bbar + 2 * c.Brem) * aB := by ring
        _ ≤ (c.Bord + 4 * c.Bbar + 2 * c.Brem) * a ^ c.Dpin := mul_le_mul_of_nonneg_left haB_D h0
    unfold PrePinParams.BE
    linarith only [ht1, ht3,
      show (20 * Real.sqrt c.K0 * c.Bst + 20 * c.Bpin + c.Bord + 4 * c.Bbar + 2 * c.Brem) * a ^ c.Dpin =
        (20 * Real.sqrt c.K0 * c.Bst) * a ^ c.Dpin + 20 * (c.Bpin * a ^ c.Dpin) +
          (c.Bord + 4 * c.Bbar + 2 * c.Brem) * a ^ c.Dpin by ring]
  exact ⟨hU_dom, hstrip_fin, hE_fin, hpin_fin⟩

set_option maxHeartbeats 4000000 in
/-- Reusable family profile-bounds bundle for Steps 2–5 (`pre_pin_core_point`), so both
`preinterv4:pin` and `preinterv4:transition` unpack all profile bounds once cleanly! -/
theorem pre_pin_profile_family (hF : ColdFamily K K') {ν M H Kg : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (_hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (_hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ K_Z C_rel C_pin_c β₀ : ℝ,
      1 ≤ K_Z ∧ 0 < C_rel ∧ 0 ≤ C_pin_c ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Ps s Z : ℝ),
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          1 ≤ a ∧ (10 : ℝ) ^ 12 ≤ P ∧ (10 : ℝ) ^ 12 ≤ Ps ∧
          P ≤ 2 * Ps ∧ Ps ≤ 2 * P ∧ Real.exp (a / 2) ≤ P ∧
          a ≤ P / 1000 ∧ a ≤ Ps / 1000 ∧
          10 ≤ Z ∧ Z ≤ Ps / 100 ∧ Z ≤ (K_Z + 1) * a ∧ Z = K_Z * Real.log Ps ∧
          C_rel * a ^ 6 / Ps ≤ 1 / 2 ∧
          1 ≤ s ∧ xof P innerC0 (Kg * Real.log P) ≤ s ∧
          s + 1 / P ≤ xof Ps innerC0 Z ∧ xof Ps innerC0 Z + 1 / P ≤ 7 / 4 ∧
          3 / 4 ≤ xof Ps innerC0 (-Z) ∧ xof Ps innerC0 Z ≤ 5 / 4 ∧
          1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z) ∧
          xof Ps innerC0 (-Z) - 1 / (4 * a) ≥ 1 - 1 / (2 * a) ∧
          xof Ps innerC0 Z + 1 / (4 * a) ≤ 1 + 1 / (2 * a) ∧
          R10.obsStrip P M ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) ∧
          Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20) ∧
          Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20) ∧
          (∀ η ∈ Icc (-(Z + 1)) (Z + 1),
            |momQ K K' β ν y Ps η / innerQ η - 1| +
              |momF K K' β ν y Ps η / innerTheta η - 1| +
              |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ C_rel * a ^ 6 / Ps ∧
            |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ C_rel * a ^ 6 / Ps) ∧
          (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η| ∧
          fundY1' (-Z) ≤ 1 / Ps ∧
          (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z)) ∧
          R10.pairFormDomain ha Fa ∧
          (∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ)) ∧
          (∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ)) ∧
          (∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), ‖ouRep ha Fa.1 x‖ ≤ 90 * P) ∧
          (∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
            |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P) ∧
          (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| ∧
          2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) ≤ C_pin_c ∧
          (∀ Pr : CoupledProfile,
            Pr.E = profE K K' β ν y →
            (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) →
            Continuous Pr.E ∧ Continuous Pr.F ∧
            (∀ x > 0, Pr.E x ≤ 4 * P ^ 2) ∧
            (∀ x > 0, Pr.F x ≤ 16 * P ^ 3) ∧
            (∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2) ∧
            (∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))) ∧
            (∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20)) ∧
            (∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ))) ∧
            (∀ x ∈ Ioc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z), Pr.E x ≤ Ps ^ 2) ∧
            (∀ x ∈ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)),
              Pr.E x ≤ 1 ∧ Pr.F x ≤ 1) ∧
            (∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)),
              Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1) ∧
            (∀ x ∈ Ioi (xof Ps innerC0 Z), Pr.E x * ‖ouRep ha Fa.1 x‖ ^ 2 ≤ 1)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℝ, M₁ = max M 1 := ⟨_, rfl⟩
  have hM₁_pos : 0 < M₁ := by rw [hM₁def]; linarith [le_max_right M 1]
  have hM_le_M₁ : M ≤ M₁ := by rw [hM₁def]; exact le_max_left M 1
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨K_Z, hKZdef⟩ : ∃ K_Z : ℝ,
      K_Z = max (max KN (4 / (-fundY1 0))) (4 * (max M₁ (max Kg 6) + 100 * (H + 25) + 500)) := ⟨_, rfl⟩
  have hKN_KZ : KN ≤ K_Z := by rw [hKZdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKZ_Y1 : 4 / (-fundY1 0) ≤ K_Z := by rw [hKZdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKZ_ge : 4 * (max M₁ (max Kg 6) + 100 * (H + 25) + 500) ≤ K_Z := by rw [hKZdef]; exact le_max_right _ _
  have hKZ3 : 3 ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
  have hKZ1 : 1 ≤ K_Z := by linarith only [hKZ3]
  obtain ⟨_, _, β_dat, hdat⟩ := hdata K_Z hKN_KZ
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨_, _, β_H1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨β_hp, hhp⟩ := hot_profile_family hF (B := H + 25) (by linarith only [hH6])
  obtain ⟨C_rel, hCrel_pos, β_rel, hrel_fam⟩ := ext_relative hF (Kc := K_Z + 1) (by linarith only [hKZ1])
  obtain ⟨Chc, hChc0, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM₁_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, β_Fa, hFa_fam⟩ := Fa_family hF
  obtain ⟨_, _, β_DFa, hDFa_fam⟩ := DFa_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨β_amu, hamu⟩ := family_a_mu_large hF 0 (μ₀ := 1) one_pos
  obtain ⟨Z_den, hZ_den⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp centralpin_limit.2) (1 / 4) (by norm_num))
  obtain ⟨C_pin_c, hCpincdef⟩ : ∃ C_pin_c : ℝ,
      C_pin_c = 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) := ⟨_, rfl⟩
  have hCpinc0 : 0 ≤ C_pin_c := by
    rw [hCpincdef]
    exact mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  let a_req : ℝ := max (max (10 / (1 - ν) + 100) 1200) (max (2 * (Chc + 10)) (Z_den + 100))
  have hpow6_ev : ∀ᶠ β : ℝ in atTop,
      2 * C_rel * (3 * Real.log β) ^ 6 ≤ β ∧
      1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 ≤ β := by
    have ht6 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
    have h1 := (tendsto_order.1 ht6).2 (1 / (2 * C_rel * 3 ^ 6 + 1)) (by positivity)
    have ht2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 := (tendsto_order.1 ht2).2 (1 / (1000 * (K_Z + 1) * 25 + 1)) (by positivity)
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 10)] with β hβ1 hβ2 hβe
    have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
    have hlog10 : 10 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβe
    rw [one_mul, add_zero, div_lt_iff₀ hβ0] at hβ1 hβ2
    constructor
    · have h36 : (3 * Real.log β) ^ 6 = 3 ^ 6 * Real.log β ^ 6 := by ring
      rw [h36]
      have hmul := mul_le_mul_of_nonneg_left hβ1.le (show 0 ≤ 2 * C_rel * 3 ^ 6 by positivity)
      have hfrac : (2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 2 * C_rel * (3 ^ 6 * Real.log β ^ 6) = (2 * C_rel * 3 ^ 6) * Real.log β ^ 6 := by ring
        _ ≤ ((2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1))) * β := by
            linarith only [hmul, show (2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1) * β) =
              ((2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1))) * β by ring]
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right hfrac hβ0.le
        _ = β := one_mul β
    · have hsq : (3 * Real.log β + 2) ^ 2 ≤ 25 * Real.log β ^ 2 := by nlinarith only [hlog10]
      have hmul := mul_le_mul_of_nonneg_left hβ2.le (show 0 ≤ 1000 * (K_Z + 1) * 25 by positivity)
      have hfrac : (1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 ≤ (1000 * (K_Z + 1) * 25) * Real.log β ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1000 * (K_Z + 1) by positivity); linarith only [this]
        _ ≤ ((1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1))) * β := by
            linarith only [hmul, show (1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1) * β) =
              ((1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1))) * β by ring]
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right hfrac hβ0.le
        _ = β := one_mul β
  obtain ⟨β_ev, hβ_ev⟩ := eventually_atTop.mp hpow6_ev
  let β_alg : ℝ := max (Real.exp (max a_req (max (200 * (H + 25)) 100))) (max (10 ^ 12) β_ev)
  let β₀ : ℝ := max
    (max (max β_dat β_scale) (max (max β_H1 β_hp) (max β_rel β_hc)))
    (max (max (max β_Fa β_DFa) (max β_Z β_R)) (max β_amu β_alg))
  refine ⟨K_Z, C_rel, C_pin_c, β₀, hKZ1, hCrel_pos, hCpinc0, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_dat : β_dat ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_scale : β_scale ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_H1 : β_H1 ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_hp : β_hp ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_rel : β_rel ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_hc : β_hc ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_Fa : β_Fa ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_DFa : β_DFa ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_Z : β_Z ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_R : β_R ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_amu : β_amu ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ2
  have hβ_alg : β_alg ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  have hβ_exp : Real.exp (max a_req (max (200 * (H + 25)) 100)) ≤ β := (le_max_left _ _).trans hβ_alg
  have hβ_1e12 : (10 : ℝ) ^ 12 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβ_ev' : β_ev ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβ0 : 0 < β := by linarith only [hβ_1e12]
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa_d, hPs0, hβP, _, hla, ha3, _, _, _, _, _, hcold⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1 β hβ_H1 ν hνI y hbox hGt
  obtain ⟨hμa_hp, hhp_pt⟩ := hhp β hβ_hp ν hνI
  obtain ⟨ξr, hξr, hmaxr, hrel_pt⟩ := hrel_fam β hβ_rel ν hνI y hbox hGt
  obtain ⟨hE_hc, _, _, _, hpin_close, _, _, _, _⟩ := hhc β hβ_hc ν hνI
  obtain ⟨hFa_pt, _, _⟩ := hFa_fam β hβ_Fa ν hνI
  obtain ⟨hDFa_int, _⟩ := hDFa_fam β hβ_DFa ν hνI
  obtain ⟨hy_box, hy_Gt⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, _⟩ := hR_fam β hβ_R ν hνI y hy_box hy_Gt
  obtain ⟨_, hμ_pos, _⟩ := hamu β hβ_amu ν hνI
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : ℝ, Ps = asmP K K' β ν y ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3 hcold
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]; rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_eq ξ1 hξ1 hmax1
  have hPs_ξr : asmP K K' β ν y ξr = Ps := hPs_eq ξr hξr hmaxr
  rw [hPs_ξ1] at hcoldf
  rw [hPs_ξr] at hrel_pt
  have hP0 : 0 < P := Fa_facts.Pb_pos
  have hβ_exp20 : Real.exp 20 ≤ β := by
    refine (Real.exp_le_exp.mpr ?_).trans hβ_exp
    exact le_trans (by norm_num : (20 : ℝ) ≤ 100)
      ((le_max_right (200 * (H + 25)) (100 : ℝ)).trans (le_max_right a_req _))
  have hP_Ps : P ≤ 2 * Ps ∧ Ps ≤ 2 * P := by
    have hlog20 : 20 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp20
    have hcz : (10 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [hlog20]
    have hcz5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) hcz 5; norm_num at this ⊢; exact this
    have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by have := Fa_d.hε0; positivity)
      linarith only [h1, Fa_d.hsmall]
    have h1 := (abs_le.mp ((by rwa [hPs_sc] at hratio : |Ps / P - 1| ≤ 10 ^ 28 * asmEps K K' β ν).trans hεs)).1
    have h2 := (abs_le.mp ((by rwa [hPs_sc] at hratio : |Ps / P - 1| ≤ 10 ^ 28 * asmEps K K' β ν).trans hεs)).2
    rw [div_sub_one hP0.ne', le_div_iff₀ hP0] at h1
    rw [div_sub_one hP0.ne', div_le_iff₀ hP0] at h2
    exact ⟨by linarith only [h1, hP0], by linarith only [h2, hP0]⟩
  have hPs12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hP12 : (10 : ℝ) ^ 12 ≤ P := by
    have h1 := (abs_le.mp Fa_facts.hPβ).1
    have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left Fa_facts.ha hβ0.le
    linarith only [h1, h2, hβ_1e12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  have ha_req_all : max a_req (max (200 * (H + 25)) 100) ≤ a :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp).trans hla
  have ha_req : a_req ≤ a := (le_max_left _ _).trans ha_req_all
  have ha_H25 : 200 * (H + 25) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_req_all
  have ha_Chc : 2 * (Chc + 10) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_req
  have ha_Zden : Z_den + 100 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha_req
  have ha1200 : 1200 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_req
  have ha : 0 < a := by linarith only [ha1200]
  have ha1 : 1 ≤ a := by linarith only [ha1200]
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 := (Pstar_bounds ha1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have h3 : Real.exp (a / 2) ≤ Real.sqrt a * Real.exp (a / 2) := by
      nlinarith only [h2, Real.exp_pos (a / 2)]
    show Real.exp (a / 2) ≤ Pstar a
    linarith only [h1, h3]
  have hlogP_le_a : Real.log P ≤ a := by
    have h1 := Real.log_le_log hP0 (Pstar_bounds ha1).2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr ha).ne', Real.log_sqrt ha.le] at h1
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      linarith only [Real.log_two_lt_d9]
    have : Real.log a ≤ a / 4 := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
      rw [Real.log_sqrt ha.le] at hsq
      have : Real.sqrt a ≤ a / 8 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ha1200]
      linarith only [hsq, this]
    linarith only [h1, h4, this, ha1200]
  have hlogPs_le_a : Real.log Ps ≤ a := by
    have h1 := Real.log_le_log hPs0 (show Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) by
      have := (Pstar_bounds ha1).2; linarith only [hP_Ps.2, this])
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr ha).ne', Real.log_sqrt ha.le] at h1
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 * (2 * 2) by norm_num, Real.log_mul two_ne_zero (by norm_num),
        Real.log_mul two_ne_zero two_ne_zero]
      linarith only [Real.log_two_lt_d9]
    have : Real.log a ≤ a / 4 := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
      rw [Real.log_sqrt ha.le] at hsq
      have : Real.sqrt a ≤ a / 8 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ha1200]
      linarith only [hsq, this]
    linarith only [h1, h8, this, ha1200]
  have hlogPs_ge_a3 : a / 3 ≤ Real.log Ps := by linarith only [ha3]
  have hlogPs_ge_logP : Real.log P - 1 ≤ Real.log Ps := by
    have h1 := Real.log_le_log hP0 hP_Ps.1
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlogPs_le_logP : Real.log Ps ≤ Real.log P + 1 := by
    have h1 := Real.log_le_log hPs0 hP_Ps.2
    rw [Real.log_mul two_ne_zero hP0.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlogP_ge_100 : 100 ≤ Real.log P := by linarith only [hlogPs_ge_a3, hlogPs_le_logP, ha1200]
  have hlogPs_ge_100 : 100 ≤ Real.log Ps := by linarith only [hlogPs_ge_a3, ha1200]
  have hPβ2 : P ≤ 2 * β * a := by
    have h1 := (abs_le.mp Fa_facts.hPβ).2
    have h4a : 4 * β ≤ β * a := by nlinarith only [ha1200, hβ0]
    show Pstar a ≤ 2 * β * a; linarith only [h1, h4a]
  have ha_le_3logβ : a ≤ 3 * Real.log β := by
    have hlo : Real.exp (a / 2) ≤ 2 * β * a := hP_exp.trans hPβ2
    have hlg := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp, Real.log_mul (by positivity) ha.ne', Real.log_mul two_ne_zero hβ0.ne'] at hlg
    have hsq : Real.log a ≤ a / 10 := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
      rw [Real.log_sqrt ha.le] at hs
      have : Real.sqrt a ≤ a / 20 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ha1200]
      linarith only [hs, this]
    have hlogβ : 20 ≤ Real.log β := by
      have := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp
      linarith only [this, le_max_right (200 * (H + 25)) (100 : ℝ),
        le_max_right a_req (max (200 * (H + 25)) (100 : ℝ))]
    linarith only [hlg, Real.log_two_lt_d9, hsq, hlogβ]
  have hlogPs_le_3logβ : Real.log Ps ≤ 3 * Real.log β := hlogPs_le_a.trans ha_le_3logβ
  obtain ⟨hrel_ev, hstrip_ev⟩ := hβ_ev β hβ_ev'
  have hεrel_half : C_rel * a ^ 6 / Ps ≤ 1 / 2 := by
    rw [div_le_iff₀ hPs0]
    have h1 : a ^ 6 ≤ (3 * Real.log β) ^ 6 := pow_le_pow_left₀ ha.le ha_le_3logβ 6
    have h2 : 2 * C_rel * a ^ 6 ≤ β := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hrel_ev
    linarith only [h2, hβP]
  have haPs : a ≤ Ps / 1000 := by
    have h1 : 1000 * a ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hlog1 : 1 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
      have : a ≤ (3 * Real.log β + 2) ^ 2 := by nlinarith only [ha_le_3logβ, hlog1]
      nlinarith only [this, hKZ1]
    linarith only [h1, hstrip_ev, hβP]
  have haP : a ≤ P / 1000 := by
    have h1 : 2000 * a ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hlog1 : 1 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
      have : 2 * a ≤ (3 * Real.log β + 2) ^ 2 := by nlinarith only [ha_le_3logβ, hlog1]
      nlinarith only [this, hKZ1]
    linarith only [h1, hstrip_ev, hβP, hP_Ps.2]
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = K_Z * Real.log Ps := ⟨_, rfl⟩
  have hZ10 : 10 ≤ Z := by rw [hZdef]; nlinarith only [hKZ1, hlogPs_ge_100]
  have hZ_le : Z ≤ (K_Z + 1) * a := by rw [hZdef]; nlinarith only [hlogPs_le_a, hKZ1, ha]
  have hZ_den_ge : Z_den ≤ Z := by rw [hZdef]; nlinarith only [hKZ3, hlogPs_ge_a3, ha_Zden, ha1200]
  have hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η| := by
    have h1 := hZ_den Z hZ_den_ge
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).2
    have h3 : (∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η) < -(1 / 4 : ℝ) := by linarith only [h2]
    have h4 := neg_le_abs (∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η)
    linarith only [h3, h4]
  have h4a_Z : 4 * a * (Z + 2) ≤ Ps := by
    have hlogβ0 : 0 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
    have h1 : 4 * a * (Z + 2) ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hZ_b : Z + 2 ≤ (K_Z + 1) * (3 * Real.log β + 2) := by
        rw [hZdef]; nlinarith only [hlogPs_le_3logβ, hKZ1, hlogβ0]
      have ha_b : 4 * a ≤ 1000 * (3 * Real.log β + 2) := by linarith only [ha_le_3logβ, hlogβ0]
      calc 4 * a * (Z + 2)
          ≤ (1000 * (3 * Real.log β + 2)) * ((K_Z + 1) * (3 * Real.log β + 2)) :=
            mul_le_mul ha_b hZ_b (by linarith only [hZ10]) (by linarith only [hlogβ0])
        _ = 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by ring
    linarith only [h1, hstrip_ev, hβP]
  have hZPs : Z ≤ Ps / 100 := by nlinarith only [h4a_Z, ha1200, hZ10]
  have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
  have hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 4 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; nlinarith only [h4a_Z, ha1200, hc0_hi, hZ10]
    linarith only [this]
  have hxh_hi : xof Ps innerC0 Z ≤ 5 / 4 := by
    unfold xof
    have : (Z - innerC0) / Ps ≤ 1 / 4 := by
      rw [div_le_iff₀ hPs0]; nlinarith only [h4a_Z, ha1200, hc0_lo, hZ10]
    linarith only [this]
  have hstrip_in_amp : xof Ps innerC0 (-Z) - 1 / (4 * a) ≥ 1 - 1 / (2 * a) ∧
      xof Ps innerC0 Z + 1 / (4 * a) ≤ 1 + 1 / (2 * a) := by
    unfold xof
    have h1 : (Z + 2) / Ps ≤ 1 / (4 * a) := by
      rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith only [h4a_Z]
    have h2 : -(1 / (4 * a)) ≤ (-Z - innerC0) / Ps := by
      have : -(Z + 2) / Ps ≤ (-Z - innerC0) / Ps :=
        div_le_div_of_nonneg_right (by linarith only [hc0_hi]) hPs0.le
      linarith only [h1, this, show -(Z + 2) / Ps = -((Z + 2) / Ps) by ring]
    have h3 : (Z - innerC0) / Ps ≤ 1 / (4 * a) :=
      (div_le_div_of_nonneg_right (by linarith only [hc0_lo]) hPs0.le).trans h1
    have h14 : 1 / (4 * a) + 1 / (4 * a) = 1 / (2 * a) := by field_simp [ha.ne']; ring
    exact ⟨by linarith only [h2, h14], by linarith only [h3, h14]⟩
  have hxc_gauss : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z) := by
    have : (0 : ℝ) < 1 / (4 * a) := by positivity
    linarith only [hstrip_in_amp.1, this]
  have hobs_sub : R10.obsStrip P M ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) := by
    intro x hx
    have hη := abs_le.mp hx.2
    have hMlog : M * Real.log P ≤ M₁ * Real.log P :=
      mul_le_mul_of_nonneg_right hM_le_M₁ (by linarith only [hlogP_ge_100])
    have h2M : 2 * (M₁ * Real.log P + 2) ≤ Z - 2 := by
      rw [hZdef]
      have h1 : 4 * M₁ ≤ K_Z := by linarith only [hKZ_ge, le_max_left M₁ (max Kg 6), hH6]
      have h2 : (2000 : ℝ) ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
      nlinarith only [h1, h2, hlogPs_ge_logP, hlogP_ge_100, hM₁_pos]
    unfold xof
    constructor
    · have h1 : -(M₁ * Real.log P + 1) ≤ P * (x - 1) := by linarith only [hη.1, hMlog, hc0_hi]
      have h2 : (-Z - innerC0) / Ps ≤ -(M₁ * Real.log P + 1) / P := by
        rw [div_le_div_iff₀ hPs0 hP0]
        have hL0 : 0 ≤ M₁ * Real.log P + 1 := by nlinarith only [hM₁_pos, hlogP_ge_100]
        nlinarith only [h2M, hP_Ps.2, hP0, hPs0, hL0, hc0_lo]
      have h3 : -(M₁ * Real.log P + 1) / P ≤ x - 1 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
    · have h1 : P * (x - 1) ≤ M₁ * Real.log P + 2 := by linarith only [hη.2, hMlog, hc0_lo]
      have h2 : (M₁ * Real.log P + 2) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]
        have hL0 : 0 ≤ M₁ * Real.log P + 2 := by nlinarith only [hM₁_pos, hlogP_ge_100]
        nlinarith only [h2M, hP_Ps.2, hP0, hPs0, hL0, hc0_hi]
      have h3 : x - 1 ≤ (M₁ * Real.log P + 2) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
  have hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) := by
    intro x hx
    have hη := abs_le.mp hx
    unfold xof
    have hZ20 : 20 ≤ Z := by rw [hZdef]; nlinarith only [hKZ1, hlogPs_ge_100]
    constructor
    · have h1 : -(2 : ℝ) ≤ P * (x - 1) := by linarith only [hη.1, hc0_hi]
      have h2 : (-Z - innerC0) / Ps ≤ -(2 : ℝ) / P := by
        rw [div_le_div_iff₀ hPs0 hP0]; nlinarith only [hZ20, hP_Ps.2, hP0, hPs0, hc0_lo]
      have h3 : -(2 : ℝ) / P ≤ x - 1 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
    · have h1 : P * (x - 1) ≤ 3 := by linarith only [hη.2, hc0_lo]
      have h2 : (3 : ℝ) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]; nlinarith only [hZ20, hP_Ps.2, hP0, hPs0, hc0_hi]
      have h3 : x - 1 ≤ 3 / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = max (aR β y + 1 / P) (xof P innerC0 (Kg * Real.log P)) := ⟨_, rfl⟩
  have hs_aR_lt : aR β y < s := by
    rw [hsdef]; have : (0 : ℝ) < 1 / P := by positivity
    exact lt_of_lt_of_le (by linarith only [this]) (le_max_left _ _)
  have hs_Kg : xof P innerC0 (Kg * Real.log P) ≤ s := by rw [hsdef]; exact le_max_right _ _
  have hs1 : 1 ≤ s := le_trans Fa_facts.hR1 hs_aR_lt.le
  have hs_up : s ≤ 1 + ((max Kg 6) * Real.log P + 1 - innerC0) / P := by
    rw [hsdef]; refine max_le ?_ ?_
    · have haR_eq : aR β y = 1 + (cutZ β - innerC0) / P := by
        field_simp [hP0.ne']; linarith only [Fa_facts.hηR]
      rw [haR_eq]
      have hcz : cutZ β ≤ 6 * Real.log P := by
        unfold cutZ
        have hβ_le_P : β ≤ P := by
          have h1 : -(4 * β) ≤ Pstar a - β * a := (abs_le.mp Fa_facts.hPβ).1
          have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left Fa_facts.ha hβ0.le
          show β ≤ Pstar a; linarith only [h1, h2, hβ0]
        linarith only [Real.log_le_log hβ0 hβ_le_P]
      have hadd : (cutZ β - innerC0) / P + 1 / P = (cutZ β + 1 - innerC0) / P := by ring
      rw [add_assoc, hadd]
      have hd : (cutZ β + 1 - innerC0) / P ≤ (max Kg 6 * Real.log P + 1 - innerC0) / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have := mul_le_mul_of_nonneg_right (le_max_right Kg 6) (by linarith only [hlogP_ge_100] : 0 ≤ Real.log P)
        linarith only [hcz, this]
      linarith only [hd]
    · unfold xof
      have hd : (Kg * Real.log P - innerC0) / P ≤ (max Kg 6 * Real.log P + 1 - innerC0) / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have := mul_le_mul_of_nonneg_right (le_max_left Kg 6) (by linarith only [hlogP_ge_100] : 0 ≤ Real.log P)
        linarith only [this]
      linarith only [hd]
  have hxh_gap : 100 * (H + 20) * Real.log P / P ≤ xof Ps innerC0 Z - 1 / P - s := by
    have hxh_lo : 1 + ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P ≤ xof Ps innerC0 Z := by
      unfold xof
      have hd : ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]
        have h1 : 2 * ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) ≤ Z - innerC0 := by
          rw [hZdef]
          have hK1 : 4 * (max Kg 6 + 100 * (H + 25) + 500) ≤ K_Z := by
            linarith only [hKZ_ge, le_max_right M₁ (max Kg 6)]
          have h2 : 0 ≤ max Kg 6 + 100 * (H + 25) := by linarith only [le_max_right Kg 6, hH6]
          nlinarith only [hK1, h2, hlogPs_ge_logP, hlogP_ge_100, hc0_lo, hc0_hi]
        have hnum0 : 0 ≤ (max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0 := by
          have h2 : 0 ≤ max Kg 6 + 100 * (H + 25) := by linarith only [le_max_right Kg 6, hH6]
          nlinarith only [h2, hlogP_ge_100, hc0_hi]
        nlinarith only [h1, hP_Ps.2, hP0, hPs0, hnum0]
      linarith only [hd]
    have hdiff : ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P -
        1 / P - ((max Kg 6) * Real.log P + 1 - innerC0) / P =
        (100 * (H + 25) * Real.log P + 8) / P := by ring
    have hge : 100 * (H + 20) * Real.log P / P ≤ (100 * (H + 25) * Real.log P + 8) / P :=
      div_le_div_of_nonneg_right (by nlinarith only [hlogP_ge_100]) hP0.le
    linarith only [hxh_lo, hs_up, hdiff, hge]
  have hs_xh : s + 1 / P ≤ xof Ps innerC0 Z := by
    have : 0 ≤ 100 * (H + 20) * Real.log P / P := by
      have : 0 ≤ Real.log P := by linarith only [hlogP_ge_100]
      positivity
    linarith only [hxh_gap, this]
  have hxh_74 : xof Ps innerC0 Z + 1 / P ≤ 7 / 4 := by
    have : 1 / P ≤ 1 / 4 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hP12]
    linarith only [hxh_hi, this]
  have hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20) := by
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hxh_gap (show 0 ≤ (1 / 100 : ℝ) * P by positivity)
    have h2 : (1 / 100 : ℝ) * P * (100 * (H + 20) * Real.log P / P) = (H + 20) * Real.log P := by
      field_simp [hP0.ne']
    rw [h2] at h1; linarith only [h1]
  have hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20) := by
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 : (H + 20) * Real.log P ≤ (3 / 400 : ℝ) * P := by
      have hH_a : H + 20 ≤ a := by linarith only [ha_H25, hH6]
      have hsq : Real.log P * a ≤ P / 200 := by
        have h1 : Real.log P * a ≤ a ^ 2 := by nlinarith only [hlogP_le_a, ha]
        have h2 : 200 * a ^ 2 ≤ Real.exp (a / 2) := by
          have h4 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 4
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac] at h4
          have ha2 : 200 * a ^ 2 ≤ (a / 2) ^ 4 / 24 := by
            have hsqa : 76800 ≤ a ^ 2 := by nlinarith only [ha1200]
            have hmul := mul_le_mul_of_nonneg_right hsqa (sq_nonneg a)
            linarith only [hmul, show (a / 2) ^ 4 / 24 = a ^ 2 * a ^ 2 / 384 by ring]
          linarith only [ha2, h4]
        linarith only [h1, h2, hP_exp]
      have hlogP0 : 0 ≤ Real.log P := by linarith only [hlogP_ge_100]
      nlinarith only [hH_a, hsq, hlogP0, hP0]
    linarith only [h1]
  have hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η / innerQ η - 1| +
        |momF K K' β ν y Ps η / innerTheta η - 1| +
        |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ C_rel * a ^ 6 / Ps ∧
      |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ C_rel * a ^ 6 / Ps := fun η hη => by
    have hη_le : |η| ≤ (K_Z + 1) * Real.log Ps := by
      have h1 := abs_le.mpr hη; rw [hZdef] at h1; linarith only [h1, hlogPs_ge_100]
    obtain ⟨h1, h2⟩ := hrel_pt η hη_le
    exact ⟨h1, le_trans (le_add_of_nonneg_right (abs_nonneg _)) h2⟩
  have hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps := by
    have h1 := fundY1'_cold_decay (by linarith only [hZ10] : 0 ≤ Z)
    have hh0 : 0 < -fundY1 0 := PrePinParams.hh0_pos
    have hKZ4 : 4 ≤ (-fundY1 0) * K_Z := by
      have := (div_le_iff₀ hh0).mp hKZ_Y1; linarith only [this]
    have h2 : Real.exp (-((-fundY1 0) * Z / 2)) ≤ 1 / Ps := by
      rw [one_div, ← Real.exp_log hPs0, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hlogPs0 : 0 ≤ Real.log Ps := by linarith only [hlogPs_ge_100]
      rw [hZdef]; nlinarith only [hKZ4, hlogPs0]
    exact h1.trans h2
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := refCol_pairFormDomain Fa_facts hFa_pt hDFa_int
  have hFa_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)),
      ‖ouRep ha Fa.1 x‖ ≤ 90 * P := fun x hx => by
    rw [hFa_rep1 x hx.1.le, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have h1 := (hFa_pt x hx.1.le).1
    have hx2 : x ≤ 2 := by
      have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := by
        unfold xof; linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
      linarith only [hx.2, this, hxh_hi]
    nlinarith only [h1, hx2, hP0]
  have hFa_strip : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hxc_lo, hx.1]
    have hx2 : x ≤ 2 := by linarith only [hxh_hi, hx.2]
    obtain ⟨h1, h2⟩ := hFa_pt x hx0
    have he2 : -(x * asmW' K K' β ν y x) - 2 = -(x * asmW' K K' β ν y x + 2) := by ring
    rw [abs_neg, he2, abs_neg]
    exact ⟨by nlinarith only [h1, hx2, hP0], by nlinarith only [h2, hx2, hP0]⟩
  have hpin_half : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| := by
    have h1 := (abs_le.mp hpin_close).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω P (asmW' K K' β ν y) := by
      show 1 / 2 ≤ pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2); linarith only [h1]
    exact h2.trans (le_abs_self _)
  have hxh_ge_hp : aR β y + 20 * (H + 25) * Real.log P / P ≤ xof Ps innerC0 Z := by
    have h1 : 20 * (H + 25) * Real.log P / P ≤ 100 * (H + 20) * Real.log P / P :=
      div_le_div_of_nonneg_right (by nlinarith only [hH6, hlogP_ge_100]) hP0.le
    have : (0 : ℝ) < 1 / P := by positivity
    linarith only [hs_aR_lt, h1, hxh_gap, this]
  refine ⟨ha, Ps, s, Z, ⟨ξm, hξm, hmax, hPsdef⟩, ha1, hP12, hPs12, hP_Ps.1, hP_Ps.2, hP_exp,
    haP, haPs, hZ10, hZPs, hZ_le, hZdef, hεrel_half, hs1, hs_Kg, hs_xh, hxh_74, hxc_lo, hxh_hi,
    hxc_gauss, hstrip_in_amp.1, hstrip_in_amp.2, hobs_sub, hexp_xh, hexp_end, hrel, hW_den,
    hcold_Y1', hpin_sub, hFa_dom, hFa_rep1, hFa_rep2, hFa_cold, hFa_strip, hpin_half,
    hCpincdef.symm.le, fun Pr hPE hPF => ?_⟩
  have hEc : Continuous Pr.E := by
    rw [hPE]
    have hW_c : ContinuousOn (asmW K K' β ν y) (Ici 0) :=
      fun t ht => (Fa_facts.ode t ht).2.2.1.continuousAt.continuousWithinAt
    exact Real.continuous_exp.comp
      (hW_c.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0)
  have hFc : Continuous Pr.F := by
    have hf_c : ContinuousOn (asmF K K' β ν y) (Ici 0) :=
      fun t ht => (Fa_facts.ode t ht).1.continuousAt.continuousWithinAt
    have hfc_m : Continuous (fun x => asmF K K' β ν y (max x 0)) :=
      hf_c.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    have heq : Pr.F = fun x => Pr.E x * asmF K K' β ν y (max x 0) := funext fun x => by
      rw [hPF x, hPE]
    rw [heq]; exact hEc.mul hfc_m
  have hE_glob_Ps : ∀ x ≥ 0, Pr.E x ≤ Ps ^ 2 := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]
    have h1 := Real.exp_le_exp.mpr (hmax x hx)
    have h2 : Real.exp (asmW K K' β ν y ξm) = ν * Ps ^ 2 / 2 := by
      rw [hPsdef]; unfold asmP
      rw [Real.sq_sqrt (by have := Real.exp_pos (asmW K K' β ν y ξm); positivity)]
      field_simp [hν0.ne']
    have h3 : ν * Ps ^ 2 / 2 ≤ Ps ^ 2 := by nlinarith only [hν2, sq_nonneg Ps]
    linarith only [h1, h2, h3]
  have hE_glob : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2 := fun x hx =>
    (hE_glob_Ps x hx.le).trans (by nlinarith only [hP_Ps.2, hPs0, hP0])
  have hF_glob : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3 := fun x hx => by
    rw [hPF x, max_eq_left hx.le]; unfold profE; rw [max_eq_left hx.le]
    have h1 := hE_hc x x hx.le hx.le
    have h2 : Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ Chc * P ^ 2 := by
      have ha1' := abs_nonneg (Real.exp (asmW K K' β ν y x))
      have ha2' := le_abs_self (Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x)
      linarith only [h1, ha1', ha2', hμ_pos]
    have h3 : Chc ≤ 16 * P := by linarith only [ha_Chc, haP, hP0]
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ Chc * P ^ 2 := h2
      _ ≤ (16 * P) * P ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg P)
      _ = 16 * P ^ 3 := by ring
  have hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2 := fun x hx => by
    have hx0 : 0 < x := by linarith only [hs1, hx.1]
    refine ⟨?_, hE_glob x hx0⟩
    rw [hPE]; unfold profE; rw [max_eq_left hx0.le]
    have h1 := (Fa_facts.hotE x (hs_aR_lt.le.trans hx.1)).1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [hx.1, hx.2, hs1])
  have hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := fun x hx => by
    have hx0 : 0 < x := by linarith only [hs1, hx.1]
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
      have h1 := Fa_facts.hA.2
      refine h1.trans ((div_le_one (by positivity)).mpr ?_)
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hβ_1e12 3; norm_num at h2; linarith only [h2]
    have hE6 : Real.exp (asmW K K' β ν y x) ≤ 6 * P ^ 2 := by
      have h1 := (Fa_facts.hotE x (hs_aR_lt.le.trans hx.1)).2
      exact h1.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith only [hs1, hx.1])))
    rcases le_or_gt x 2 with hx2 | hx2
    · have hf := Fa_facts.hotf12 x ⟨lt_of_lt_of_le hs_aR_lt hx.1, hx2⟩
      have hexp : Real.exp (-(P * (x - aR β y) / 20)) ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hP0, hs_aR_lt, hx.1])
      have hf' : asmF K K' β ν y x ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        hf.trans ((mul_le_of_le_one_left (Real.exp_pos _).le hA1).trans hexp)
      calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
          ≤ (6 * P ^ 2) * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul hE6 hf' (Fa_facts.fpos x hx0.le).le (by positivity)
        _ ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hP12, sq_nonneg P]) (Real.exp_pos _).le
    · have hf := Fa_facts.hotf2 x hx2.le
      have hx2p : (x / 2) ^ (mMu K ν a y.2.2.1 / a) ≤ 2 := by
        have h1 : (x / 2) ^ (mMu K ν a y.2.2.1 / a) ≤ (x / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2]) (hμa_hp.trans (by norm_num))
        rw [Real.rpow_one] at h1; linarith only [h1, hx.2]
      have hexp : Real.exp (-(P / 25)) ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.2, hs1])
      have hf' : asmF K K' β ν y x ≤ 2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by
        calc asmF K K' β ν y x ≤ 1 * Real.exp (-(P / 25)) * 2 :=
              hf.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA1 (Real.exp_pos _).le) hx2p
                (Real.rpow_nonneg (by linarith only [hx2]) _) (by positivity))
          _ = 2 * Real.exp (-(P / 25)) := by ring
          _ ≤ 2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
              mul_le_mul_of_nonneg_left hexp zero_le_two
      calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
          ≤ (6 * P ^ 2) * (2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))) :=
            mul_le_mul hE6 hf' (Fa_facts.fpos x hx0.le).le (by positivity)
        _ = (12 * P ^ 2) * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by ring
        _ ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hP12, sq_nonneg P]) (Real.exp_pos _).le
  have hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20) := fun x hx => by
    have hx0 : 0 < x := by linarith only [hx]
    have hx1 : 1 ≤ x := by linarith only [hx]
    obtain ⟨hf_b, _, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans (by linarith only [hxh_hi, hx]))
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have h1x : (1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (mMu K ν a y.2.2.1 / a) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (hμa_hp.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP3 : 12 * P ^ (-(H + 25)) * P ^ 2 ≤ P ^ (-H - 20) := by
      have h1 : P ^ (-(H + 25)) * P ^ 2 = P ^ (-H - 23) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
      have h2 : P ^ (-H - 23) = P ^ (-H - 20) / P ^ 3 := by
        rw [← Real.rpow_natCast P 3, ← Real.rpow_sub hP0]; congr 1; ring
      rw [mul_assoc, h1, h2]
      calc 12 * (P ^ (-H - 20) / P ^ 3) = (12 / P ^ 3) * P ^ (-H - 20) := by ring
        _ ≤ 1 * P ^ (-H - 20) := mul_le_mul_of_nonneg_right
            ((div_le_one (pow_pos hP0 3)).mpr (by nlinarith only [hP12, sq_nonneg P]))
            (Real.rpow_nonneg hP0.le _)
        _ = P ^ (-H - 20) := one_mul _
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
        ≤ (6 * P ^ 2 / x ^ 2) * (P ^ (-(H + 25)) * (1 + x) ^ (mMu K ν a y.2.2.1 / a)) :=
          mul_le_mul hE_b hf_b (Fa_facts.fpos x hx0.le).le (by positivity)
      _ = 6 * (P ^ (-(H + 25)) * P ^ 2) * ((1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2) := by ring
      _ ≤ 6 * (P ^ (-(H + 25)) * P ^ 2) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 12 * P ^ (-(H + 25)) * P ^ 2 := by ring
      _ ≤ P ^ (-H - 20) := hP3
  have hE_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1.le]
    refine hcold x ⟨hx.1.le, hx.2.trans ?_⟩
    rw [hZdef]; unfold xof
    have h1 : KN * Real.log Ps ≤ K_Z * Real.log Ps :=
      mul_le_mul_of_nonneg_right hKN_KZ (by linarith only [hlogPs_ge_100])
    linarith only [div_le_div_of_nonneg_right
      (show -(K_Z * Real.log Ps) - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by linarith only [h1]) hPs0.le]
  have hE_core : ∀ x ∈ Ioc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z), Pr.E x ≤ Ps ^ 2 := fun x hx =>
    hE_glob_Ps x (by linarith only [hxc_lo, hx.1])
  have hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1 := fun x hx => by
    have hx0 : 0 < x := by
      have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
      linarith only [hstrip_in_amp.1, h12a, hx.1]
    have hEx := hE_cold x ⟨hx0, hx.2⟩
    have hPs40_1 : Ps ^ (-(40 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    refine ⟨hEx.trans hPs40_1, ?_⟩
    rw [hPF x, max_eq_left hx0.le, ← hPE]
    have htr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0.le, hx.2.trans ?_⟩
      rw [hZdef]; unfold xof
      have h10 : 10 ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
      linarith only [div_le_div_of_nonneg_right
        (show -(K_Z * Real.log Ps) - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by nlinarith only [h10, hlogPs_ge_100]) hPs0.le]
    obtain ⟨_, _, _, hfx⟩ := hcoldf x htr
    rw [hf0] at hfx
    have hP40 : Ps ^ (-(40 : ℝ)) * (β * ν) ≤ 1 := by
      have h1 : Ps ^ (-(40 : ℝ)) ≤ 1 / Ps ^ 2 := by
        calc Ps ^ (-(40 : ℝ)) ≤ Ps ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num : -(40 : ℝ) ≤ -(2 : ℝ))
          _ = 1 / Ps ^ 2 := by
              rw [Real.rpow_neg hPs0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      calc Ps ^ (-(40 : ℝ)) * (β * ν) ≤ (1 / Ps ^ 2) * Ps :=
            mul_le_mul h1 (by nlinarith only [hβP, hν2, hβ0]) (by positivity) (by positivity)
        _ = 1 / Ps := by field_simp [hPs0.ne']
        _ ≤ 1 := div_le_one_of_le₀ hPs1 hPs0.le
    exact (mul_le_mul hEx hfx (Fa_facts.fpos x hx0.le).le (Real.rpow_nonneg hPs0.le _)).trans hP40
  have hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1 := fun x hx => by
    have hxc_le_xh : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := by
      unfold xof
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
    have hx0 : 0 < x := by linarith only [hxc_lo, hxc_le_xh, hx.1]
    refine ⟨(hE_glob_Ps x hx0.le).trans (by nlinarith only [sq_nonneg Ps]), ?_⟩
    have hx1 : 1 ≤ x := by
      have : (0 : ℝ) < 1 / P := by positivity
      linarith only [Fa_facts.hR1, hs_aR_lt, hs_xh, hx.1, this]
    obtain ⟨hf_b, _, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans hx.1)
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have h1x : (1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (mMu K ν a y.2.2.1 / a) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (hμa_hp.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP3 : 12 * P ^ (-(H + 25)) * P ^ 2 ≤ 1 := by
      have h1 : P ^ (-(H + 25)) * P ^ 2 = P ^ (-H - 23) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
      have h2 : P ^ (-H - 23) ≤ 1 / P ^ 2 := by
        calc P ^ (-H - 23) ≤ P ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (show -H - 23 ≤ -(2 : ℝ) by linarith only [hH6])
          _ = 1 / P ^ 2 := by
              rw [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      rw [mul_assoc, h1]
      calc 12 * P ^ (-H - 23) ≤ 12 * (1 / P ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 12 / P ^ 2 := by ring
        _ ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP12])
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
        ≤ (6 * P ^ 2 / x ^ 2) * (P ^ (-(H + 25)) * (1 + x) ^ (mMu K ν a y.2.2.1 / a)) :=
          mul_le_mul hE_b hf_b (Fa_facts.fpos x hx0.le).le (by positivity)
      _ = 6 * (P ^ (-(H + 25)) * P ^ 2) * ((1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2) := by ring
      _ ≤ 6 * (P ^ (-(H + 25)) * P ^ 2) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 12 * P ^ (-(H + 25)) * P ^ 2 := by ring
      _ ≤ 1 := hP3
  have hFa_hot : ∀ x ∈ Ioi (xof Ps innerC0 Z), Pr.E x * ‖ouRep ha Fa.1 x‖ ^ 2 ≤ 1 := fun x hx => by
    have hx1 : 1 ≤ x := by
      have : (0 : ℝ) < 1 / P := by positivity
      linarith only [Fa_facts.hR1, hs_aR_lt, hs_xh, mem_Ioi.mp hx, this]
    have hx0 : 0 < x := by linarith only [hx1]
    obtain ⟨hf_b, hdf_b, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans (mem_Ioi.mp hx).le)
    rw [hFa_rep1 x hx0.le, Complex.norm_real, Real.norm_eq_abs, abs_neg, hPE]
    unfold profE; rw [max_eq_left hx0.le]
    have hf_sq : |x * asmF' K K' β ν y x| ^ 2 ≤
        25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ)) := by
      have h1 : |x * asmF' K K' β ν y x| ≤ 5 * P * (P ^ (-(H + 25)) * (1 + x) ^ (1 / 4 : ℝ)) := by
        refine hdf_b.trans (mul_le_mul_of_nonneg_left (hf_b.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x) hμa_hp)
          (Real.rpow_nonneg hP0.le _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hP2 : (P ^ (-(H + 25))) ^ 2 = P ^ (-(2 * (H + 25))) := by
        rw [← Real.rpow_mul_natCast hP0.le]; congr 1; ring
      have h1x2 : ((1 + x) ^ (1 / 4 : ℝ)) ^ 2 = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by linarith only [hx1])]; congr 1; norm_num
      calc |x * asmF' K K' β ν y x| ^ 2 ≤ (5 * P * (P ^ (-(H + 25)) * (1 + x) ^ (1 / 4 : ℝ))) ^ 2 := hsq
        _ = 25 * P ^ 2 * ((P ^ (-(H + 25))) ^ 2 * ((1 + x) ^ (1 / 4 : ℝ)) ^ 2) := by ring
        _ = 25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ)) := by rw [hP2, h1x2]
    have h1x : (1 + x) ^ (1 / 2 : ℝ) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP_sm : 300 * (P ^ 4 * P ^ (-(2 * (H + 25)))) ≤ 1 := by
      have h1 : P ^ 4 * P ^ (-(2 * (H + 25))) = P ^ (4 - 2 * (H + 25)) := by
        rw [← Real.rpow_natCast P 4, ← Real.rpow_add hP0,
          show ((4 : ℕ) : ℝ) + -(2 * (H + 25)) = 4 - 2 * (H + 25) by push_cast; ring]
      have h2 : P ^ (4 - 2 * (H + 25)) ≤ 1 / P ^ 2 := by
        calc P ^ (4 - 2 * (H + 25)) ≤ P ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (show 4 - 2 * (H + 25) ≤ -(2 : ℝ) by linarith only [hH6])
          _ = 1 / P ^ 2 := by
              rw [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      rw [h1]
      calc 300 * P ^ (4 - 2 * (H + 25)) ≤ 300 * (1 / P ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 300 / P ^ 2 := by ring
        _ ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP12])
    calc Real.exp (asmW K K' β ν y x) * |x * asmF' K K' β ν y x| ^ 2
        ≤ (6 * P ^ 2 / x ^ 2) * (25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ))) :=
          mul_le_mul hE_b hf_sq (sq_nonneg _) (by positivity)
      _ = 150 * (P ^ 4 * P ^ (-(2 * (H + 25)))) * ((1 + x) ^ (1 / 2 : ℝ) / x ^ 2) := by ring
      _ ≤ 150 * (P ^ 4 * P ^ (-(2 * (H + 25)))) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 300 * (P ^ 4 * P ^ (-(2 * (H + 25)))) := by ring
      _ ≤ 1 := hP_sm
  exact ⟨hEc, hFc, hE_glob, hF_glob, hE_s3, hF_s3, hF_74, hE_cold, hE_core, hcold_EF, hhot_EF, hFa_hot⟩

end PreInterPin

end ThermoBlowup.BurnRows
