/-
Copyright (c) 2026. All rights reserved.

# Track S, task S1b: Corollary `transv4:derivatives` (spectral derivatives on the transition window)

Proves **Corollary `transv4:derivatives`** (`paper.txt`, line 5900) for every `ν ∈ [1/2, 1)`,
every strip width `c_strip ∈ (0, 1/4]`, every `C₀ > 0`, and every derivative order `j : ℕ`:

* `isResolventOn_eqOn_nonEig`, `isResolventOn_differentiableOn_ouGenLin`,
  `isResolventOn_differentiableOn_commonLin`: any `IsResolventOn` on `nonEig` agrees with the
  holomorphic resolvent family of `CoupledRank.lean` and is therefore holomorphic on `nonEig`.
* `cOut_differentiableAt_trans`: `cOut a ν μ` is holomorphic at every point of the wide
  transition region `Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`
  (`a ≥ 9216`), via `trans_outer_package_wide` and `recU1_differentiableOn`.
* `transv4_derivatives_at_z`: operator-valued Cauchy estimates (`transition_cauchy`,
  `disc_comparable`) on the disc of radius `(c_strip / 2) * a` around `z` inside the smaller
  window `Re z ≥ -(c_strip / 2) * a`, `2 M a ≤ |z - a| ≤ (C₀ / 2) * a²`.
* `transv4_derivatives_family`: **Corollary `transv4:derivatives` for the constructed family**,
  yielding for every `j : ℕ`, `‖∂_z^j 𝓔_z‖ ≤ (C_N_j * a¹⁸) / (P_s * a^j)` and
  `‖∂_z^j (I - Š_z)⁻¹‖ ≤ (C_j / a^j) * (a² + |z - a|)² / |z - a|²`.
-/
import ThermoBlowup.TransRedW3
import ThermoBlowup.TransOut

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.SpecChain

open ThermoBlowup.TransRed
open ThermoBlowup.TransRedW

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Holomorphy of resolvents, `conjU`, `cOut`, `𝓔_z`, and `(I - Š_z)⁻¹` -/

section Holomorphy

/-- Two resolvent families on `nonEig T` agree at every point of `nonEig T`. -/
lemma isResolventOn_eqOn_nonEig {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {R₁ R₂ : ℂ → H →L[ℂ] H}
    (H₁ : IsResolventOn T (nonEig T) R₁) (H₂ : IsResolventOn T (nonEig T) R₂) :
    EqOn R₁ R₂ (nonEig T) := by
  intro z hz
  ext u
  have hm : R₁ z u - R₂ z u ∈ D := D.sub_mem (H₁.mem z hz u) (H₂.mem z hz u)
  have h1 := H₁.right z hz u
  have h2 := H₂.right z hz u
  have hsub : (⟨R₁ z u - R₂ z u, hm⟩ : D) =
      ⟨R₁ z u, H₁.mem z hz u⟩ - ⟨R₂ z u, H₂.mem z hz u⟩ := rfl
  have h0 : z • (R₁ z u - R₂ z u) - T ⟨R₁ z u - R₂ z u, hm⟩ = 0 := by
    rw [hsub, map_sub, smul_sub]
    calc z • R₁ z u - z • R₂ z u - (T ⟨R₁ z u, H₁.mem z hz u⟩ - T ⟨R₂ z u, H₂.mem z hz u⟩)
        = (z • R₁ z u - T ⟨R₁ z u, H₁.mem z hz u⟩) -
            (z • R₂ z u - T ⟨R₂ z u, H₂.mem z hz u⟩) := by abel
      _ = u - u := by rw [h1, h2]
      _ = 0 := sub_self u
  have heig : T ⟨R₁ z u - R₂ z u, hm⟩ = z • (R₁ z u - R₂ z u) := (sub_eq_zero.mp h0).symm
  exact sub_eq_zero.mp (hz ⟨R₁ z u - R₂ z u, hm⟩ heig)

/-- Any thermal resolvent on `nonEig (ouGenLin ha)` is holomorphic on the open set
`nonEig (ouGenLin ha)`. -/
lemma isResolventOn_differentiableOn_ouGenLin {a : ℝ} (ha : 0 < a)
    {Γ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ) :
    DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) ∧ IsOpen (nonEig (ouGenLin ha)) := by
  obtain ⟨Γ₀, HΓ₀, hΓ₀d, hopen, -⟩ := thermal_resolvent_family ha
  exact ⟨hΓ₀d.congr (isResolventOn_eqOn_nonEig HΓ HΓ₀), hopen⟩

/-- Any fuel resolvent on `nonEig (commonLin …)` is holomorphic on the open set
`nonEig (commonLin …)`. -/
lemma isResolventOn_differentiableOn_commonLin {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (Vm : Mult)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ) :
    DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 Vm)) ∧
      IsOpen (nonEig (commonLin ha hν1 hν2 Vm)) := by
  obtain ⟨Φ₀, HΦ₀, hΦ₀d, hopen, -⟩ := fuel_resolvent_family ha hν1 hν2 Vm
  exact ⟨hΦ₀d.congr (isResolventOn_eqOn_nonEig HΦ HΦ₀), hopen⟩

/-- Conjugation by a fixed unitary `U` preserves `DifferentiableAt`. -/
lemma differentiableAt_conjU {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {f : ℂ → H' →L[ℂ] H'} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun ζ => conjU U (f ζ)) z :=
  (differentiableAt_const _).clm_comp (hf.clm_comp (differentiableAt_const _))

/-- Holomorphy of `Ring.inverse (A ζ)` at a point where `A` is holomorphic and `A z` is a unit. -/
lemma differentiableAt_ringInverse_comp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {A : ℂ → R} {z : ℂ} (hA : DifferentiableAt ℂ A z) (hu : IsUnit (A z)) :
    DifferentiableAt ℂ (fun ζ => Ring.inverse (A ζ)) z := by
  obtain ⟨u, hu⟩ := hu
  have hinv : DifferentiableAt ℂ (Ring.inverse : R → R) (A z) := by
    rw [← hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
  exact hinv.comp z hA

/-- **`cOut` is holomorphic throughout the wide transition region**: for `a ≥ 9216`, `ν ∈ [1/2, 1)`,
`μ ∈ [0, 1]`, `C₀ ≥ 0`, at every `z` with `Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`,
`|z - a| ≤ C₀ a²`, `cOut a ν μ` is `DifferentiableAt ℂ` at `z`. -/
theorem cOut_differentiableAt_trans {a ν μ C₀ : ℝ} {z : ℂ} (ha : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hzre : -(a / 4) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    DifferentiableAt ℂ (cOut a ν μ) z := by
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨hlamlo, -, -, hsec96, -, -, hlam0, -, -, -⟩ :=
    trans_region_facts_wide (by linarith) hν1 hν2 (by norm_num) (by norm_num) hC₀ hre' hM hC
  obtain ⟨hEv, -, ⟨gm, gm1, -, -, -, -, -, hrec, -, hden, -⟩, -, -⟩ :=
    trans_outer_package_wide ha hν1 hν2 hμ0 hμ1 hC₀ hzre hM hC
  have hSν : serSol ν a 0 (z - a - μ) 1 ≠ 0 := (hEv 1 ⟨zero_le_one, le_rfl⟩).1
  have hS1 : serSol 1 a 0 (z - a) 1 ≠ 0 := (hEv 1 ⟨zero_le_one, le_rfl⟩).2.1
  have hden0 : serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 - recU1 a (z - a) ≠ 0 := by
    rw [hrec]
    have h1 := hden 1 ⟨by norm_num, le_rfl⟩
    intro h0
    change evenV 1 a (z - a) 1 - gm1 1 / gm 1 = 0 at h0
    rw [h0, norm_zero] at h1
    linarith
  have hΩ : z - (a : ℂ) ∈ openSector := by
    refine ⟨hlam0, ?_⟩
    have hpos : 0 < ‖z - (a : ℂ)‖ := norm_pos_iff.mpr hlam0
    linarith
  have hsub : DifferentiableAt ℂ (fun ζ : ℂ => ζ - (a : ℂ)) z := differentiableAt_id.sub_const _
  have hsubμ : DifferentiableAt ℂ (fun ζ : ℂ => ζ - (a : ℂ) - (μ : ℂ)) z :=
    (differentiableAt_id.sub_const _).sub_const _
  have hν : 0 < ν := by linarith
  have hE : DifferentiableAt ℂ (fun ζ : ℂ => serSol 1 a 0 (ζ - a) 1) z := by
    have := (serSol_differentiable (d := 1) (p := 0) one_pos a (by norm_num) 1 (z - a)).comp z hsub
    exact this
  have hE1 : DifferentiableAt ℂ (fun ζ : ℂ => serSol1 1 a 0 (ζ - a) 1) z := by
    have := (serSol1_differentiable (d := 1) (p := 0) one_pos a (by norm_num) 1 (z - a)).comp z hsub
    exact this
  have hEν : DifferentiableAt ℂ (fun ζ : ℂ => serSol ν a 0 (ζ - a - μ) 1) z := by
    have := (serSol_differentiable (d := ν) (p := 0) hν a (by norm_num) 1 (z - a - μ)).comp z hsubμ
    exact this
  have hE1ν : DifferentiableAt ℂ (fun ζ : ℂ => serSol1 ν a 0 (ζ - a - μ) 1) z := by
    have := (serSol1_differentiable (d := ν) (p := 0) hν a (by norm_num) 1 (z - a - μ)).comp z hsubμ
    exact this
  have hRU : DifferentiableAt ℂ (fun ζ : ℂ => recU1 a (ζ - a)) z := by
    have := ((recU1_differentiableOn (a := a) (by linarith)).differentiableAt
      (openSector_isOpen.mem_nhds hΩ)).comp z hsub
    exact this
  unfold cOut
  exact ((hE1ν.div hEν hSν).sub (hE1.div hE hS1)).div ((hE1.div hE hS1).sub hRU) hden0

end Holomorphy

/-! ### Cauchy derivative bounds on the smaller transition window (`transv4:derivatives`) -/

section CauchyDerivatives

/-- Disc inclusion: for `z` in the smaller transition window
`Re z ≥ -(c_strip/2)a`, `2Ma ≤ |z - a| ≤ (C₀/2)a²` (`M = 248832/(1 - ν)`), and `a ≥ 1/C₀`,
every `ζ ∈ closedBall z ((c_strip/2) * a)` lies in the wide transition window and satisfies
`|z - a|/2 ≤ |ζ - a| ≤ 3|z - a|/2`. -/
lemma closedBall_subset_trans_window {a ν cstrip C₀ : ℝ} {z ζ : ℂ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (_hcs0 : 0 < cstrip) (hcs : cstrip ≤ 1 / 4)
    (_hC₀ : 0 < C₀) (_haC₀ : 1 ≤ C₀ * a)
    (hzre : -((cstrip / 2) * a) ≤ z.re)
    (hM : 2 * (248832 / (1 - ν)) * a ≤ ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ (C₀ / 2) * a ^ 2)
    (hζ : ζ ∈ closedBall z ((cstrip / 2) * a)) :
    -(cstrip * a) ≤ ζ.re ∧
    -(a / 4) ≤ ζ.re ∧
    (248832 / (1 - ν)) * a ≤ ‖ζ - (a : ℂ)‖ ∧
    248832 * a ≤ (1 - ν) * ‖ζ - (a : ℂ)‖ ∧
    ‖ζ - (a : ℂ)‖ ≤ C₀ * a ^ 2 ∧
    ‖z - (a : ℂ)‖ / 2 ≤ ‖ζ - (a : ℂ)‖ ∧
    ‖ζ - (a : ℂ)‖ ≤ 3 * ‖z - (a : ℂ)‖ / 2 := by
  have h1ν : 0 < 1 - ν := by linarith
  have hdist : ‖ζ - z‖ ≤ (cstrip / 2) * a := by
    rwa [mem_closedBall, dist_eq_norm] at hζ
  have hre_diff : |(ζ - z).re| ≤ (cstrip / 2) * a := (Complex.abs_re_le_norm _).trans hdist
  have hζre_cs : -(cstrip * a) ≤ ζ.re := by
    have h1 := (abs_le.mp hre_diff).1
    rw [Complex.sub_re] at h1
    linarith
  have hζre4 : -(a / 4) ≤ ζ.re := by
    have h1 : cstrip * a ≤ a / 4 := by nlinarith
    linarith
  have hMbig : 497664 * a ≤ (248832 / (1 - ν)) * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ν]
    nlinarith
  have hrad : (cstrip / 2) * a ≤ ‖z - (a : ℂ)‖ / 2 := by nlinarith
  obtain ⟨hcomp1, hcomp2⟩ := disc_comparable hdist hrad
  have hζM : (248832 / (1 - ν)) * a ≤ ‖ζ - (a : ℂ)‖ := by linarith
  have hζM' : 248832 * a ≤ (1 - ν) * ‖ζ - (a : ℂ)‖ := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ h1ν, mul_comm (‖ζ - (a : ℂ)‖)] at hζM
  have hζC : ‖ζ - (a : ℂ)‖ ≤ C₀ * a ^ 2 := by
    have htri : ‖ζ - (a : ℂ)‖ ≤ ‖z - (a : ℂ)‖ + ‖ζ - z‖ := by
      calc ‖ζ - (a : ℂ)‖ = ‖(z - (a : ℂ)) + (ζ - z)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hstep : (cstrip / 2) * a ≤ (C₀ / 2) * a ^ 2 := by nlinarith
    linarith
  exact ⟨hζre_cs, hζre4, hζM, hζM', hζC, hcomp1, hcomp2⟩

/-- Comparison of the sharp inverse factor `(a² + |ζ - a|)² / |ζ - a|²` on the Cauchy disc. -/
lemma sharp_factor_disc_le {a : ℝ} {z ζ : ℂ} (hlo : ‖z - (a : ℂ)‖ / 2 ≤ ‖ζ - (a : ℂ)‖)
    (hhi : ‖ζ - (a : ℂ)‖ ≤ 3 * ‖z - (a : ℂ)‖ / 2) (hzpos : 0 < ‖z - (a : ℂ)‖) :
    (a ^ 2 + ‖ζ - (a : ℂ)‖) ^ 2 / ‖ζ - (a : ℂ)‖ ^ 2 ≤
      4 * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) := by
  have hζpos : 0 < ‖ζ - (a : ℂ)‖ := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hζpos) (sq_pos_of_pos hzpos)]
  have h1 : (a ^ 2 + ‖ζ - (a : ℂ)‖) * ‖z - (a : ℂ)‖ ≤
      2 * (a ^ 2 + ‖z - (a : ℂ)‖) * ‖ζ - (a : ℂ)‖ := by
    nlinarith [sq_nonneg a]
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-- Per-`z` Cauchy derivative estimates for **Corollary `transv4:derivatives`**:
given `ha9 : 9216 ≤ a`, `1 ≤ C₀ * a`, `P : CoupledProfile`, resolvents `Γ, Φ`, and the pointwise
transition bounds of `transv4_family_wide` on the wide window, both `𝓔_z` and `(I - Š_z)⁻¹` are
holomorphic on the disc `ball z ((c_strip/2)a)` (continuous on its closure) and every `j : ℕ`
satisfies the two derivative estimates of `transv4:derivatives`. -/
private theorem transv4_derivatives_at_z {a ν cstrip C₀ Ps CN Cinv : ℝ}
    (ha : 0 < a) (ha9 : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hcs0 : 0 < cstrip) (hcs : cstrip ≤ 1 / 4) (hC₀ : 0 < C₀) (haC₀ : 1 ≤ C₀ * a)
    (hPs : 0 < Ps) (hCN : 0 < CN) (hCinv : 0 < Cinv)
    (P : CoupledProfile) (hPμ : P.μ ∈ Icc (0 : ℝ) 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
      (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ)
    (hwin : ∀ ζ : ℂ, -(a / 4) ≤ ζ.re →
      (248832 / (1 - ν)) * a ≤ ‖ζ - (a : ℂ)‖ → ‖ζ - (a : ℂ)‖ ≤ C₀ * a ^ 2 →
      ζ ∈ nonEig (ouGenLin ha) ∧
      ζ ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
      ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm
          (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ ζ) (Φ ζ)) -
        thresholdOp - cOut a ν P.μ ζ • (innerSL ℂ vL).smulRight uL‖ ≤ CN * a ^ 18 / Ps ∧
      IsUnit (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm
        (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ ζ) (Φ ζ))) ∧
      ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm
        (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ ζ) (Φ ζ)))‖ ≤
        Cinv * ((a ^ 2 + ‖ζ - (a : ℂ)‖) ^ 2 / ‖ζ - (a : ℂ)‖ ^ 2))
    {z : ℂ} (hzre : -((cstrip / 2) * a) ≤ z.re)
    (hM : 2 * (248832 / (1 - ν)) * a ≤ ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ (C₀ / 2) * a ^ 2) :
    let Š : ℂ → L2R →L[ℂ] L2R := fun ζ =>
      conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm
        (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ ζ) (Φ ζ))
    let 𝓔 : ℂ → L2R →L[ℂ] L2R := fun ζ =>
      Š ζ - thresholdOp - cOut a ν P.μ ζ • (innerSL ℂ vL).smulRight uL
    ∀ j : ℕ,
      ‖iteratedDeriv j 𝓔 z‖ ≤
        (j.factorial * CN / (cstrip / 2) ^ j * a ^ 18) / (Ps * a ^ j) ∧
      ‖iteratedDeriv j (fun ζ => Ring.inverse (1 - Š ζ)) z‖ ≤
        (j.factorial * (4 * Cinv) / (cstrip / 2) ^ j) / a ^ j *
          ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) := by
  intro Š 𝓔 j
  obtain ⟨hΓd, hΓo⟩ := isResolventOn_differentiableOn_ouGenLin ha HΓ
  obtain ⟨hΦd, hΦo⟩ := isResolventOn_differentiableOn_commonLin ha hν1 hν2.le P.Vm HΦ
  have h1ν : 0 < 1 - ν := by linarith
  have hca : 0 < (cstrip / 2) * a := by positivity
  have hzpos : 0 < ‖z - (a : ℂ)‖ := by
    have : 0 < 2 * (248832 / (1 - ν)) * a := by positivity
    linarith
  have hball_diff : ∀ ζ ∈ closedBall z ((cstrip / 2) * a),
      DifferentiableAt ℂ 𝓔 ζ ∧ DifferentiableAt ℂ (fun w => Ring.inverse (1 - Š w)) ζ := by
    intro ζ hζ
    obtain ⟨-, hζre4, hζM, hζM', hζC, -, -⟩ :=
      closedBall_subset_trans_window ha hν1 hν2 hcs0 hcs hC₀ haC₀ hzre hM hC hζ
    obtain ⟨hζΓ, hζΦ, -, hζU, -⟩ := hwin ζ hζre4 hζM hζC
    have hΓat : DifferentiableAt ℂ Γ ζ := hΓd.differentiableAt (hΓo.mem_nhds hζΓ)
    have hΦat : DifferentiableAt ℂ Φ ζ := hΦd.differentiableAt (hΦo.mem_nhds hζΦ)
    have hW : nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2.le P.Vm) ∈ 𝓝 ζ :=
      (hΓo.inter hΦo).mem_nhds ⟨hζΓ, hζΦ⟩
    have hSd : DifferentiableOn ℂ
        (fun w => schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ w) (Φ w))
        (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
      schurOpF_differentiableOn _ P.ME (hΓd.mono inter_subset_left) (hΦd.mono inter_subset_right)
    have hSat : DifferentiableAt ℂ
        (fun w => schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ w) (Φ w)) ζ :=
      hSd.differentiableAt hW
    have hŠat : DifferentiableAt ℂ Š ζ :=
      differentiableAt_conjU (gaugeU (a := a) (c₀ := innerC0) hPs).symm hSat
    have hcat : DifferentiableAt ℂ (cOut a ν P.μ) ζ :=
      cOut_differentiableAt_trans ha9 hν1 hν2 hPμ.1 hPμ.2 hC₀.le hζre4 hζM' hζC
    have h𝓔at : DifferentiableAt ℂ 𝓔 ζ :=
      (hŠat.sub (differentiableAt_const _)).sub (hcat.smul (differentiableAt_const _))
    have hIŠat : DifferentiableAt ℂ (fun w => (1 : L2R →L[ℂ] L2R) - Š w) ζ :=
      (differentiableAt_const _).sub hŠat
    exact ⟨h𝓔at, differentiableAt_ringInverse_comp hIŠat hζU⟩
  have h𝓔dc : DiffContOnCl ℂ 𝓔 (ball z ((cstrip / 2) * a)) := by
    refine ⟨fun ζ hζ => (hball_diff ζ (ball_subset_closedBall hζ)).1.differentiableWithinAt, ?_⟩
    rw [closure_ball z hca.ne']
    exact fun ζ hζ => (hball_diff ζ hζ).1.continuousAt.continuousWithinAt
  have hRdc : DiffContOnCl ℂ (fun w => Ring.inverse (1 - Š w)) (ball z ((cstrip / 2) * a)) := by
    refine ⟨fun ζ hζ => (hball_diff ζ (ball_subset_closedBall hζ)).2.differentiableWithinAt, ?_⟩
    rw [closure_ball z hca.ne']
    exact fun ζ hζ => (hball_diff ζ hζ).2.continuousAt.continuousWithinAt
  have h𝓔bd : ∀ ζ ∈ sphere z ((cstrip / 2) * a), ‖𝓔 ζ‖ ≤ (CN * a ^ 18) / Ps := by
    intro ζ hζ
    obtain ⟨-, hζre4, hζM, -, hζC, -, -⟩ :=
      closedBall_subset_trans_window ha hν1 hν2 hcs0 hcs hC₀ haC₀ hzre hM hC
        (sphere_subset_closedBall hζ)
    exact (hwin ζ hζre4 hζM hζC).2.2.1
  have hRbd : ∀ ζ ∈ sphere z ((cstrip / 2) * a),
      ‖Ring.inverse (1 - Š ζ)‖ ≤
        (4 * Cinv * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2)) / 1 := by
    intro ζ hζ
    obtain ⟨-, hζre4, hζM, -, hζC, hlo, hhi⟩ :=
      closedBall_subset_trans_window ha hν1 hν2 hcs0 hcs hC₀ haC₀ hzre hM hC
        (sphere_subset_closedBall hζ)
    have h1 := (hwin ζ hζre4 hζM hζC).2.2.2.2
    have h2 := sharp_factor_disc_le hlo hhi hzpos
    rw [div_one]
    calc ‖Ring.inverse (1 - Š ζ)‖
        ≤ Cinv * ((a ^ 2 + ‖ζ - (a : ℂ)‖) ^ 2 / ‖ζ - (a : ℂ)‖ ^ 2) := h1
      _ ≤ Cinv * (4 * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hCinv.le
      _ = 4 * Cinv * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) := by ring
  have h1 := transition_cauchy j hca h𝓔dc h𝓔bd
  have h2 := transition_cauchy j hca hRdc hRbd
  constructor
  · refine h1.trans (le_of_eq ?_)
    have hcs_ne : (cstrip / 2) ^ j ≠ 0 := by positivity
    have ha_ne : a ^ j ≠ 0 := by positivity
    have hPs_ne : Ps ≠ 0 := hPs.ne'
    rw [mul_pow]
    field_simp
  · refine h2.trans (le_of_eq ?_)
    have hcs_ne : (cstrip / 2) ^ j ≠ 0 := by positivity
    have ha_ne : a ^ j ≠ 0 := by positivity
    rw [div_one, mul_pow]
    field_simp

/-- **Corollary `transv4:derivatives` for the constructed family** (`paper.txt`, line 5900):
for any `ColdFamily K K'`, fixed `ν ∈ [1/2, 1)`, strip width `c_strip ∈ (0, 1/4]`, and `C₀ > 0`,
there exist `M, β₀, CN, Cinv > 0` (with `M = 248832 / (1 - ν)` as in `transv4_family_wide`) such
that for every `β ≥ β₀`, at the matching zero `mZero K K' β ν` with maximum scale `P_s` and
resolvents `Γ, Φ`:
for every `j : ℕ` and every `z` in the smaller transition window
`Re z ≥ -(c_strip / 2) a`, `2 M a ≤ |z - a| ≤ (C₀ / 2) a²`,
with `Š_z = U⁻¹ S_z U` and `𝓔_z = Š_z - S₀ - c_out(z) w⟨ϑw, ·⟩`:
1. `‖∂_z^j 𝓔_z‖ ≤ (C_{N,j} a¹⁸) / (P_s a^j)` (polynomial `N_j(a) = C_{N,j} a¹⁸`);
2. `‖∂_z^j (I - Š_z)⁻¹‖ ≤ (C_j / a^j) · (a² + |z - a|)² / |z - a|²`. -/
theorem transv4_derivatives_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν cstrip C₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hcs0 : 0 < cstrip) (hcs : cstrip ≤ 1 / 4)
    (hC₀ : 0 < C₀) :
    ∃ M β₀ : ℝ, ∃ CN Cinv : ℕ → ℝ,
      0 < M ∧ (∀ j, 0 < CN j) ∧ (∀ j, 0 < Cinv j) ∧ ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (Ps : ℝ) (hPs : 0 < Ps),
          P.E = profE K K' β ν (mZero K K' β ν) ∧
          P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          P.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
            (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ (j : ℕ) (z : ℂ),
            -((cstrip / 2) * (mZero K K' β ν).2.2.2.1) ≤ z.re →
            2 * M * (mZero K K' β ν).2.2.2.1 ≤ ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
            ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ (C₀ / 2) * (mZero K K' β ν).2.2.2.1 ^ 2 →
            let Š : ℂ → L2R →L[ℂ] L2R := fun ζ =>
              conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
                (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ ζ) (Φ ζ))
            let 𝓔 : ℂ → L2R →L[ℂ] L2R := fun ζ =>
              Š ζ - thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ ζ •
                (innerSL ℂ vL).smulRight uL
            ‖iteratedDeriv j 𝓔 z‖ ≤
              (CN j * (mZero K K' β ν).2.2.2.1 ^ 18) / (Ps * (mZero K K' β ν).2.2.2.1 ^ j) ∧
            ‖iteratedDeriv j (fun ζ => Ring.inverse (1 - Š ζ)) z‖ ≤
              (Cinv j / (mZero K K' β ν).2.2.2.1 ^ j) *
                (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
                  ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) := by
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨β₁, CN₀, _Kinv, hCN₀, -, hfam⟩ := transv4_family_wide_uniform hF hC₀
  obtain ⟨β₂, hmu⟩ := family_a_mu_large hF (max 9216 (1 / C₀)) one_pos
  set Cinv₀ : ℝ := 218 * rankOneConst / (1 - ν) with hCinv₀d
  have hCinv₀ : 0 < Cinv₀ := by have := rankOneConst_pos; rw [hCinv₀d]; positivity
  refine ⟨248832 / (1 - ν), max β₁ β₂,
    fun j => j.factorial * CN₀ / (cstrip / 2) ^ j,
    fun j => j.factorial * (4 * Cinv₀) / (cstrip / 2) ^ j,
    by positivity,
    fun j => by have : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j); positivity,
    fun j => by have : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j); positivity,
    fun β hβ => ?_⟩
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, -, hz⟩ :=
    hfam β hβ₁ ν hν1 hν2
  obtain ⟨haM, -, -⟩ := hmu β hβ₂ ν ⟨hν1, hν2.le⟩
  have ha9 : 9216 ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) haM
  have haC₀ : 1 ≤ C₀ * (mZero K K' β ν).2.2.2.1 := by
    have h1 : 1 / C₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) haM
    rw [div_le_iff₀ hC₀] at h1
    linarith
  have hwin : ∀ ζ : ℂ, -((mZero K K' β ν).2.2.2.1 / 4) ≤ ζ.re →
      (248832 / (1 - ν)) * (mZero K K' β ν).2.2.2.1 ≤ ‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
      ‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
      ζ ∈ nonEig (ouGenLin ha) ∧
      ζ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
      ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ ζ) (Φ ζ)) -
        thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν Pr.μ ζ •
          (innerSL ℂ vL).smulRight uL‖ ≤ CN₀ * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
      IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ ζ) (Φ ζ))) ∧
      ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ ζ) (Φ ζ)))‖ ≤
        Cinv₀ * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
          ‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) := by
    intro ζ hζre hζM hζC
    have hζM' : 248832 * (mZero K K' β ν).2.2.2.1 ≤
        (1 - ν) * ‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ h1ν, mul_comm (‖ζ - ((mZero K K' β ν).2.2.2.1 : ℂ)‖)] at hζM
    obtain ⟨h1, h2, h3, h4, -, h6, -, -⟩ := hz ζ hζre hζM' hζC
    exact ⟨h1, h2, h3, h4, h6⟩
  exact ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ,
    fun j z hzre hMz hCz =>
      transv4_derivatives_at_z ha ha9 hν1 hν2 hcs0 hcs hC₀ haC₀ hPs0 hCN₀ hCinv₀
        Pr hPμ0 HΓ HΦ hwin hzre hMz hCz j⟩

end CauchyDerivatives

end ThermoBlowup.SpecChain
