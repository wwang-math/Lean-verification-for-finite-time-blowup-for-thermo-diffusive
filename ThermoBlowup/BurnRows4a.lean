/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 4a: Lemma `interframev4:kernel` and Lemma `burninterv4:scalar`

This file proves the first two Track B intermediate-sector lemmas for the constructed family
(`hF : ColdFamily K K'`):

1. **Lemma `interframev4:kernel`** (`interframev4_kernel`, paper lines 12276–12306):
   packages the exact frame identity `B_z Y(x) = ν Y(x) + ∫_0^∞ 𝓕_z(x, y) Y(y) dy`,
   the global exponentially weighted `L²` bound, the compact `L¹` row bound on `[0, B]`
   for `(130 B a)² ≤ ‖z‖`, the weighted `L²` row bound `(1 + y)^{2s} / m(y)`, and its
   exponentially separated version on `(B, ∞)` uniformly for `x ∈ [1/2, 3/2]`.
2. **Sector point-source energy & Hilbert–Schmidt `√r` bounds**
   (`sector_point_source_energy`, `sector_hs_r_at`):
   combines `BurnLowREnergy.column_delta_tendsto` and `BurnLowREnergy.hs_base_eq_lintegral_columns` /
   `hs_mult_eq_lintegral_columns` with rotated sector coercivity (`sector_energy_coercive`),
   `CutIdent.cut_identification`, `GreenIdent.frak_le_green`, `SectorGreen.Native.native_core`, and
   `AgmonScalar.ScalarData.kernel_bound'` to prove the exact Hilbert–Schmidt estimates
   `‖Φ_z √r‖_HS ≤ N(a) R^{-1/2}` and `‖√E Φ_z √r‖_HS ≤ N(a)`.
3. **Lemma `burninterv4:scalar`** (`burninterv4_scalar_family`, paper lines 12980–13003):
   complete family theorem on the wider sector `Re z ≥ -σ|z|` (`0 ≤ σ ≤ 1/192`),
   `A₀ a² ≤ |z| ≤ C_* P_s²` (for any fixed `C_* > 0`, `M ≥ 0`), establishing all five
   displayed equations (`burninterv4:energy-E`, `burninterv4:energy-r` in full `BasisTrace.IsHS`
   form, `burninterv4:local-E`, `burninterv4:local-r`, `burninterv4:feedback`) together with
   `‖B_z‖ ≤ 7/2` and `B_z (Φ_z g) = Γ_z (g - E Φ_z g)`.
-/
import ThermoBlowup.AgmonFrameK5
import ThermoBlowup.AgmonScalar8
import ThermoBlowup.BurnLowREnergy2
import ThermoBlowup.BurnLowLocalRFam
import ThermoBlowup.SpecChain3
import ThermoBlowup.SpecChain5
import ThermoBlowup.R10Defs

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open AgmonScalar SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent GreenIdent SectorFrame
  SpecChain

/-! ### Section 1: Lemma `interframev4:kernel` -/

section InterFrameKernel

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Lemma `interframev4:kernel`** (paper lines 12276–12306):
uniformly for `x ∈ [1/2, 3/2]`, `ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `z ∈ (thermalData ha).Good`,
`4225 ≤ ‖z‖`, and `a² ≤ ‖z‖`:
1. Exact frame identity: `(B_z Y)(x) = ν Y(x) + ∫_0^∞ 𝓕_z(x, y) Y(y) dy` for all `Y ∈ ouDomain ha`;
2. Global exponentially weighted kernel bound (`interframev4:globalkernel`, `L²` form):
   `∫_0^∞ e^{(√R/65)|y - x|} (m(x)/m(y)) |𝓕_z(x, y)|² dy ≤ 3·2¹⁶·4!(1 + x)⁴ √R`;
3. Compact row bound (`interframev4:compact`): for every `B > 3/2` with `(130 B a)² ≤ ‖z‖`,
   `∫_0^B |𝓕_z(x, y)| dy ≤ 2¹⁶ (5/2)²`;
4. Weighted `L²` row bound (`interframev4:weighted`): for every `s : ℕ`,
   `(∫_0^∞ (1 + y)^{2s} |𝓕_z(x, y)|² / m(y) dy)^{1/2} ≤ C_s m(x)^{-1/2} R^{1/4}`;
5. Separated weighted `L²` row bound (`y > B ≥ x`): gains `e^{-(√R/130)(B - x)}`. -/
theorem interframev4_kernel (ha : 0 < a) {ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {z : ℂ} (h : (thermalData ha).Good z)
    (hR : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖) :
    (∀ (Y : ouDomain ha), ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ouRep ha (frameOp ha z h.ne_zero ν μ (Y : 𝓗)) x =
        (ν : ℂ) * ouRep ha (Y : 𝓗) x +
          ∫ y in Ioi 0, frameKernel ha ν μ z x y * ouRep ha (Y : 𝓗) y) ∧
    (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      IntegrableOn (fun y => Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a x / ouW a y * ‖frameKernel ha ν μ z x y‖ ^ 2)) (Ioi 0) ∧
      ∫ y in Ioi 0, Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a x / ouW a y * ‖frameKernel ha ν μ z x y‖ ^ 2) ≤
          3 * 2 ^ 16 * (4 : ℕ)! * (1 + x) ^ 4 * √‖z‖) ∧
    (∀ B : ℝ, 3 / 2 < B → (130 * B * a) ^ 2 ≤ ‖z‖ → ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      IntegrableOn (fun y => ‖frameKernel ha ν μ z x y‖) (Ioc 0 B) ∧
      ∫ y in Ioc 0 B, ‖frameKernel ha ν μ z x y‖ ≤ 2 ^ 16 * (5 / 2) ^ 2) ∧
    (∀ s : ℕ, ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) ∧
      √(∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        √(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) *
          (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ)) ∧
    (∀ s : ℕ, ∀ B : ℝ, ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), x ≤ B →
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi B) ∧
      √(∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        Real.exp (-(√‖z‖ / 130 * (B - x))) *
          √(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) *
          (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ)) := by
  have hR0 : 0 < ‖z‖ := by linarith
  have hsqrt_pow : ∀ x : ℝ,
      √(√‖z‖ / ouW a x) = (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := fun x => by
    have hwx : 0 < ouW a x := ouW_pos a x
    rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (√‖z‖),
      Real.sqrt_eq_rpow ‖z‖, ← Real.rpow_mul hR0.le,
      Real.sqrt_eq_rpow (ouW a x), div_eq_mul_inv, ← Real.rpow_neg hwx.le, mul_comm]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y x hx
    exact frame_identity ha h (by linarith [hx.1]) Y ν μ
  · intro x hx
    exact frameKernel_global ha hν1 hν2 hμ0 hμ1 h hR haR (by linarith [hx.1])
  · intro B hB hBa x hx
    have hB0 : 0 ≤ B := by linarith
    have haB : 2 * (a * B) ≤ √‖z‖ / 65 := by
      have h1 : 130 * B * a ≤ √‖z‖ := by
        calc 130 * B * a = √((130 * B * a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √‖z‖ := Real.sqrt_le_sqrt hBa
      linarith
    obtain ⟨hi, hb⟩ := frameKernel_compact ha hν1 hν2 hμ0 hμ1 h hR haR (x := x)
      (by linarith [hx.1]) (B := B) (by linarith [hx.2]) haB
    refine ⟨hi, hb.trans ?_⟩
    have hx5 : (1 + x) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 2
    gcongr
  · intro s x hx
    obtain ⟨hi, hb⟩ := frameKernel_weighted ha hν1 hν2 hμ0 hμ1 h hR haR (x := x)
      (by linarith [hx.1]) (2 * s)
    refine ⟨hi, ?_⟩
    have hx5 : (1 + x) ^ (2 * s + 4) ≤ (5 / 2 : ℝ) ^ (2 * s + 4) :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have hwx := ouW_pos a x
    have hb' : ∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
        (3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x) := by
      calc _ ≤ 3 * 2 ^ 16 * (2 * s + 4)! * (1 + x) ^ (2 * s + 4) * √‖z‖ / ouW a x := hb
        _ = (3 * 2 ^ 16 * (2 * s + 4)! * (1 + x) ^ (2 * s + 4)) * (√‖z‖ / ouW a x) := by ring
        _ ≤ (3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x) := by gcongr
    calc √(∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y)
        ≤ √((3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x)) :=
          Real.sqrt_le_sqrt hb'
      _ = √(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * √(√‖z‖ / ouW a x) :=
          Real.sqrt_mul (by positivity) _
      _ = √(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) *
            (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := by
          rw [hsqrt_pow x, ← mul_assoc]
  · intro s B x hx hxB
    obtain ⟨hi, hb⟩ := frameKernel_separated ha hν1 hν2 hμ0 hμ1 h hR haR (x := x)
      (by linarith [hx.1]) (2 * s) (B := B) hxB
    refine ⟨hi, ?_⟩
    have hx5 : (1 + x) ^ (2 * s + 4) ≤ (5 / 2 : ℝ) ^ (2 * s + 4) :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have hwx := ouW_pos a x
    have hb' : ∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
        Real.exp (-(√‖z‖ / 65 * (B - x))) *
          ((3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x)) := by
      calc _ ≤ Real.exp (-(√‖z‖ / 65 * (B - x))) *
              (3 * 2 ^ 16 * (2 * s + 4)! * (1 + x) ^ (2 * s + 4) * √‖z‖ / ouW a x) := hb
        _ = Real.exp (-(√‖z‖ / 65 * (B - x))) *
              ((3 * 2 ^ 16 * (2 * s + 4)! * (1 + x) ^ (2 * s + 4)) * (√‖z‖ / ouW a x)) := by ring
        _ ≤ Real.exp (-(√‖z‖ / 65 * (B - x))) *
              ((3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x)) := by gcongr
    have hexp_half : √(Real.exp (-(√‖z‖ / 65 * (B - x)))) = Real.exp (-(√‖z‖ / 130 * (B - x))) := by
      rw [← Real.exp_half]; congr 1; ring
    calc √(∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y)
        ≤ √(Real.exp (-(√‖z‖ / 65 * (B - x))) *
            ((3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x))) :=
          Real.sqrt_le_sqrt hb'
      _ = √(Real.exp (-(√‖z‖ / 65 * (B - x)))) *
            √((3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * (√‖z‖ / ouW a x)) :=
          Real.sqrt_mul (Real.exp_pos _).le _
      _ = Real.exp (-(√‖z‖ / 130 * (B - x))) *
            (√(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) * √(√‖z‖ / ouW a x)) := by
          rw [hexp_half, Real.sqrt_mul (by positivity)]
      _ = Real.exp (-(√‖z‖ / 130 * (B - x))) *
            √(3 * 2 ^ 16 * (2 * s + 4)! * (5 / 2) ^ (2 * s + 4)) *
            (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := by
          rw [hsqrt_pow x]; ring

end InterFrameKernel

/-! ### Section 2: Rotated point-source energy & Hilbert–Schmidt `√r` bounds -/

section SectorHS

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Equality of `commonOp` for two potentials agreeing everywhere. -/
private lemma commonOp_congr_V {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {V₁ V₂ : ℝ → ℝ} {hV₁ : Measurable V₁} {hV₂ : Measurable V₂}
    {K₁ K₂ : ℝ} {hK₁0 : 0 ≤ K₁} {hK₂0 : 0 ≤ K₂}
    {hK₁ : ∀ x, |V₁ x| ≤ K₁} {hK₂ : ∀ x, |V₂ x| ≤ K₂}
    (hV : ∀ x, V₁ x = V₂ x) (u : ouDomain ha) :
    commonOp ha hν1 hν2 V₁ hV₁ hK₁0 hK₁ u = commonOp ha hν1 hν2 V₂ hV₂ hK₂0 hK₂ u := by
  unfold commonOp
  congr 1
  apply Lp.ext
  filter_upwards [mulOp_ae V₁ hV₁ hK₁0 hK₁ (u : 𝓗), mulOp_ae V₂ hV₂ hK₂0 hK₂ (u : 𝓗)] with x h1 h2
  rw [h1, h2, hV x]

/-- When `D : ScalarData a` matches `Pr : CoupledProfile` (`D.V = Pr.Vm.f`, `D.ν = ν`) and
`D.Good z`, `z` is a non-eigenvalue of `commonLin ha hν1 hν2 Pr.Vm` and `Φ z = D.inv z`. -/
lemma scalarData_nonEig_and_eq (D : ScalarData a) (Pr : CoupledProfile)
    {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hDν : D.ν = ν) (hDV : ∀ x, D.V x = Pr.Vm.f x)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin D.ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin D.ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hgood : D.Good z) :
    z ∈ nonEig (commonLin D.ha hν1 hν2 Pr.Vm) ∧ Φ z = D.inv z := by
  have hcop : ∀ u : ouDomain D.ha,
      commonOp D.ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u =
        commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u := fun u => by
    subst hDν
    exact commonOp_congr_V (fun x => (hDV x).symm) u
  have hzΦ : z ∈ nonEig (commonLin D.ha hν1 hν2 Pr.Vm) := by
    intro u hu
    apply ScalarData.inj hgood u
    have h1 : commonOp D.ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = z • (u : 𝓗) := hu
    rw [hcop u] at h1
    rw [h1, sub_self]
  refine ⟨hzΦ, ContinuousLinearMap.ext fun g => ?_⟩
  let u1 : ouDomain D.ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
  let u2 : ouDomain D.ha := ⟨D.inv z g, ScalarData.inv_mem hgood g⟩
  have h1 : z • (u1 : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u1 = g := by
    rw [← hcop u1]; exact HΦ.right z hzΦ g
  have h2 : z • (u2 : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u2 = g :=
    ScalarData.inv_eq hgood g
  have hsub : z • ((u1 - u2 : ouDomain D.ha) : 𝓗) -
      commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK (u1 - u2) = 0 := by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    calc (z • (u1 : 𝓗) - z • (u2 : 𝓗)) -
          (commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u1 -
            commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u2)
        = (z • (u1 : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u1) -
            (z • (u2 : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u2) := by abel
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp (ScalarData.inj hgood (u1 - u2) hsub)

/-- On `(thermalData ha).Good z`, `z` lies in `nonEig (ouGenLin ha)`. -/
lemma thermalData_nonEig (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) :
    z ∈ nonEig (ouGenLin ha) := by
  intro u hu
  apply ScalarData.inj h u
  rw [thermal_op ha u]
  have h1 : ouGen ha u = z • (u : 𝓗) := hu
  rw [h1, sub_self]

/-- **Rotated sector point-source column energy**:
for `D : ScalarData a` matching `Pr`, `D.Good z`, and every `y ≥ 0`,
`‖√E (D.col z y)‖² + ‖z‖ · ‖D.col z y‖² ≤ 16 · ‖D.kernel z y y‖`. -/
theorem sector_point_source_energy (D : ScalarData a) (Pr : CoupledProfile)
    {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hDν : D.ν = ν) (hDμ : D.μ = Pr.μ)
    (hDV : ∀ x, D.V x = Pr.Vm.f x) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin D.ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin D.ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hgood : D.Good z) {y : ℝ} (hy : 0 ≤ y) :
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (D.col z y)‖ ^ 2 + ‖z‖ * ‖D.col z y‖ ^ 2 ≤
      16 * ‖D.kernel z y y‖ := by
  obtain ⟨hzΦ, hΦeq⟩ := scalarData_nonEig_and_eq D Pr hν1 hν2 hDν hDV HΦ hgood
  obtain ⟨-, hjg, -, -, hjf, -⟩ := ScalarData.col_spec hgood hy
  have hjg' : ∀ g : 𝓗, conjRep D.ha (ContinuousLinearMap.adjoint (Φ z) g) y =
      inner ℂ (D.col z y) g := by
    rw [hΦeq]; exact hjg
  obtain ⟨hu_tend, -, hinner_tend⟩ :=
    BurnLowREnergy.column_delta_tendsto D.ha hν1 hν2 Pr HΦ hzΦ hy hjf hjg'
  let u : ℕ → 𝓗 := fun k => Φ z (BurnLowREnergy.deltaLp D.ha hy k)
  have hpot_eq : ∀ v : 𝓗, v ∈ formDomain D.ha →
      potE D.V D.hV D.hK0 D.hK D.μ v = ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v‖ ^ 2 := fun v hv => by
    rw [potE_eq_integral,
      show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep D.ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    refine integral_congr_ae ?_
    filter_upwards [(ouRep_spec D.ha hv).2.1] with x hx
    rw [hx, hDμ, hDV x]
    show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hk_le : ∀ k : ℕ,
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u k)‖ ^ 2 + ‖z‖ * ‖u k‖ ^ 2 ≤
        16 * ‖inner ℂ (u k) (BurnLowREnergy.deltaLp D.ha hy k)‖ := by
    intro k
    have hum : u k ∈ ouDomain D.ha := HΦ.mem z hzΦ _
    let uk : ouDomain D.ha := ⟨u k, hum⟩
    have hco := sector_energy_coercive (hν1 := D.hν1) (hν2 := D.hν2) (hV := D.hV) (hK0 := D.hK0)
      (hK := D.hK) D.hVμ D.hμa hgood.1 hgood.2 uk
    have hres : z • (uk : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK uk =
        BurnLowREnergy.deltaLp D.ha hy k := by
      have heq : (uk : 𝓗) = D.inv z (BurnLowREnergy.deltaLp D.ha hy k) := by
        show Φ z _ = _; rw [hΦeq]
      have hinv := ScalarData.inv_eq hgood (BurnLowREnergy.deltaLp D.ha hy k)
      have huk_eq : uk = ⟨D.inv z (BurnLowREnergy.deltaLp D.ha hy k),
          ScalarData.inv_mem hgood _⟩ := Subtype.ext heq
      rw [huk_eq]; exact hinv
    rw [hres, hpot_eq _ (mem_formDomain_of_ouDomain D.ha uk)] at hco
    have hQ := formQ_nonneg D.hν1 D.hν2 uk
    linarith
  have hlim_L : Tendsto (fun k => ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u k)‖ ^ 2 + ‖z‖ * ‖u k‖ ^ 2) atTop
      (𝓝 (‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (D.col z y)‖ ^ 2 + ‖z‖ * ‖D.col z y‖ ^ 2)) :=
    (((((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).continuous).tendsto (D.col z y)).comp hu_tend).norm.pow 2).add
      (((hu_tend.norm).pow 2).const_mul ‖z‖)
  have hlim_R : Tendsto (fun k => 16 * ‖inner ℂ (u k) (BurnLowREnergy.deltaLp D.ha hy k)‖) atTop
      (𝓝 (16 * ‖D.kernel z y y‖)) := by
    have h1 := (hinner_tend.norm).const_mul 16
    rwa [Complex.norm_conj] at h1
  exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hk_le)

/-- **Sector Hilbert–Schmidt `√r` estimates on a `CutRows` datum** (`burninterv4:energy-r`):
under `∫_{Ioi 0} ν⁻¹ F ≤ R_tot · P` and `∫_{Ioi 0 ∩ tailSet} ν⁻¹ F ≤ R_tail`, both
`Φ_z √r` and `√E Φ_z √r` are Hilbert–Schmidt with
`‖Φ_z √r‖_HS ≤ √E_tot / √‖z‖` and `‖√E Φ_z √r‖_HS ≤ √E_tot`, where
`E_tot = 192 e C_tr Z R_tot / ν + 2048 R_tail / √‖z‖`. -/
theorem sector_hs_r_at (C : CutRows a) (Pr : CoupledProfile)
    {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hDν : C.D.ν = ν) (hDμ : C.D.μ = Pr.μ)
    (hDV : ∀ x, C.D.V x = Pr.Vm.f x) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin C.D.ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin C.D.ha hν1 hν2 Pr.Vm)) Φ)
    {Rtot Rtail : ℝ} (hRtot0 : 0 ≤ Rtot) (hRtail0 : 0 ≤ Rtail)
    (hRi : IntegrableOn (fun x => (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).f x ^ 2) (Ioi 0))
    (hRtot : ∫ x in Ioi 0, (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).f x ^ 2 ≤ Rtot * C.N.P)
    (hRtail : ∫ x in Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z,
      (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).f x ^ 2 ≤ Rtail) :
    let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    let Etot := 192 * Real.exp 1 * C.N.Ctr * C.Z * Rtot / ν + 2048 * Rtail / √‖C.N.z‖
    (BasisTrace.IsHS (hermiteBasis C.D.ha) ((Φ C.N.z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis C.D.ha) ((Φ C.N.z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
        √Etot / √‖C.N.z‖) ∧
    (BasisTrace.IsHS (hermiteBasis C.D.ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ C.N.z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis C.D.ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ C.N.z)).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
        √Etot) := by
  intro hν0 Etot
  have ha := C.D.ha
  have hP := C.N.hP
  have hZ := C.Z_pos
  have hgood := C.good
  have hR := hgood.pos
  have hCtr := C.N.Ctr_pos
  have hEtot0 : 0 ≤ Etot := by positivity
  obtain ⟨hzΦ, hΦeq⟩ := scalarData_nonEig_and_eq C.D Pr hν1 hν2 hDν hDV HΦ hgood
  let Sr := Pr.Sr hν0
  let b := hermiteBasis ha
  let A := (Φ C.N.z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)
  let B := ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ C.N.z)).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)
  have hΦadj : ∀ g : 𝓗, ContinuousLinearMap.adjoint (Φ C.N.z) g ∈ formDomain ha := fun g => by
    rw [hΦeq]; exact ScalarData.adj_mem_form hgood g
  let j : ℝ → 𝓗 := fun y => C.D.col C.N.z y
  have hjg : ∀ y, 0 ≤ y → ∀ g : 𝓗,
      conjRep ha (ContinuousLinearMap.adjoint (Φ C.N.z) g) y = inner ℂ (j y) g := fun y hy g => by
    rw [hΦeq]; exact (ScalarData.col_spec hgood hy).2.1 g
  have hbase_id := BurnLowREnergy.hs_base_eq_lintegral_columns ha (Φ C.N.z) Sr hΦadj j hjg
  obtain ⟨hSE_meas, hSE_id⟩ :=
    BurnLowREnergy.hs_mult_eq_lintegral_columns ha (Φ C.N.z) Pr.SE Sr hΦadj j hjg
  -- Piecewise-constant diagonal upper bound on `Ioi 0`
  let Dwin : ℝ := 12 * Real.exp 1 * C.N.Ctr * C.Z / ν
  let Dglob : ℝ := 128 / √‖C.N.z‖
  have hDwin0 : 0 ≤ Dwin := by positivity
  have hDglob0 : 0 ≤ Dglob := by positivity
  let Dbd : ℝ → ℝ := fun y => if y ∈ Ioo C.xc C.B then Dwin / C.N.P else Dglob
  have hdiag_le : ∀ y ∈ Ioi (0 : ℝ), ‖C.D.kernel C.N.z y y‖ ≤ Dbd y := by
    intro y hy
    dsimp only [Dbd]
    split_ifs with hyin
    · -- Inside `(xc, B)`: use `cut_identification` + `frak_le_green` + `native_core`
      let η := ηOf C.N.P C.N.c₀ y
      have hxη : C.N.xx η = y := xOf_ηOf hP.ne' C.N.c₀ y
      have hη : η ∈ Icc (-C.Z) C.Z := by
        constructor
        · exact le_of_not_gt fun hlt => by
            have := xx_lt_xx C.N hlt; rw [hxη] at this; exact absurd hyin.1 (not_lt.mpr this.le)
        · exact le_of_not_gt fun hlt => by
            have := xx_lt_xx C.N hlt; rw [hxη] at this; exact absurd hyin.2 (not_lt.mpr this.le)
      have hid := cut_identification C.N C.D C.hNa C.hNν C.hc C.hq C.hRa C.hgc C.hgc1 C.hode
        C.hneu C.hgb C.hθ hη.1 hη.1
      rw [hxη] at hid
      have hDν0 : 0 < C.D.ν := by rw [hDν]; exact hν0
      have hνP : 0 < C.D.ν * C.N.P := mul_pos hDν0 hP
      have hk_eq : ‖C.D.kernel C.N.z y y‖ = ‖C.N.frak C.Z η η‖ / (C.D.ν * C.N.P) := by
        rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, C.hNν, abs_of_pos hνP]
        field_simp [hDν0.ne', hP.ne']
      have hfg := frak_le_green C.hc C.haZ hη.1 hη.2 hη.1
      have hcore := native_core C.hc hη.1 (hη.2.trans C.hc.ZH) hη.1 (hη.2.trans C.hc.ZH)
      have hell := C.hc.ell_le hη.1
      have hell0 : 0 ≤ ell0 C.N.h η := by
        unfold ell0; linarith [le_max_right (C.N.h - η) 0]
      have hsq : √(ell0 C.N.h η * ell0 C.N.h η) ≤ 2 * C.Z := by
        rw [Real.sqrt_mul_self hell0]; exact hell
      have hfrak : ‖C.N.frak C.Z η η‖ ≤ 12 * Real.exp 1 * C.N.Ctr * C.Z := by
        calc ‖C.N.frak C.Z η η‖ ≤ Real.exp 1 * ‖C.N.green C.Z η η‖ := hfg
          _ ≤ Real.exp 1 * (6 * C.N.Ctr * √(ell0 C.N.h η * ell0 C.N.h η)) :=
              mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
          _ ≤ Real.exp 1 * (6 * C.N.Ctr * (2 * C.Z)) := by gcongr
          _ = 12 * Real.exp 1 * C.N.Ctr * C.Z := by ring
      rw [hk_eq, hDν]
      calc ‖C.N.frak C.Z η η‖ / (ν * C.N.P)
          ≤ (12 * Real.exp 1 * C.N.Ctr * C.Z) / (ν * C.N.P) :=
            div_le_div_of_nonneg_right hfrak (by positivity)
        _ = Dwin / C.N.P := by dsimp only [Dwin]; ring
    · -- Outside `(xc, B)`: use global Agmon bound `|Φ̂_z(y, y)| ≤ 128 / √‖z‖`
      have h1 := ScalarData.kernel_bound' hgood hy.le hy.le
      simpa only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using h1
  -- Split integral of `16 * Sr² * Dbd` over `Ioi 0 = (Ioi 0 ∩ tailSet) ∪ Ioo xc B`
  have hxc_pos : 0 < C.xc := C.xc_pos
  have hsplit : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z) ∪ Ioo C.xc C.B := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Ioo, mem_Iic, mem_Ici, tailSet, CutRows.xc,
      CutRows.B, Native.xx, xof]
    constructor
    · intro hy0
      by_cases h1 : 1 + (-C.Z - C.N.c₀) / C.N.P < y ∧ y < 1 + (C.Z - C.N.c₀) / C.N.P
      · exact Or.inr h1
      · refine Or.inl ⟨hy0, ?_⟩
        by_contra hnot; push Not at hnot
        exact h1 ⟨hnot.1, hnot.2⟩
    · rintro (⟨hy0, _⟩ | ⟨hy1, _⟩)
      · exact hy0
      · exact lt_trans hxc_pos hy1
  have hD_int_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
      ENNReal.ofReal Etot := by
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans ?_
    have hT1 : ∫⁻ y in Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z,
        ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤ ENNReal.ofReal (16 * Dglob * Rtail) := by
      have hpt : ∀ y ∈ Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z,
          ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
            ENNReal.ofReal (16 * Dglob * Sr.f y ^ 2) := by
        intro y hy
        have hnot : y ∉ Ioo C.xc C.B := by
          intro hin
          rcases hy.2 with hle | hge
          · exact absurd hin.1 (not_lt.mpr hle)
          · exact absurd hin.2 (not_lt.mpr hge)
        simp only [Dbd, hnot, ↓reduceIte]
        apply ENNReal.ofReal_le_ofReal; linarith [show 16 * (Sr.f y ^ 2 * Dglob) =
          16 * Dglob * Sr.f y ^ 2 by ring]
      have hmeas_t : MeasurableSet (Ioi (0 : ℝ) ∩ tailSet C.N.P C.N.c₀ C.Z) :=
        measurableSet_Ioi.inter (measurableSet_Iic.union measurableSet_Ici)
      refine (setLIntegral_mono' hmeas_t hpt).trans ?_
      have hint_t : IntegrableOn (fun y => 16 * Dglob * Sr.f y ^ 2)
          (Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z) :=
        (hRi.mono_set inter_subset_left).const_mul (16 * Dglob)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRtail (by positivity))
    have hT2 : ∫⁻ y in Ioo C.xc C.B, ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
        ENNReal.ofReal (16 * Dwin * Rtot) := by
      have hpt : ∀ y ∈ Ioo C.xc C.B,
          ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
            ENNReal.ofReal ((16 * Dwin / C.N.P) * Sr.f y ^ 2) := by
        intro y hy
        simp only [Dbd, hy, ↓reduceIte]
        apply ENNReal.ofReal_le_ofReal
        have : 16 * (Sr.f y ^ 2 * (Dwin / C.N.P)) = 16 * Dwin / C.N.P * Sr.f y ^ 2 := by ring
        linarith
      have hsub : Ioo C.xc C.B ⊆ Ioi 0 := fun y hy => lt_trans hxc_pos hy.1
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      refine (lintegral_mono_set hsub).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul (16 * Dwin / C.N.P))
        (ae_of_all _ fun _ => by positivity), integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      calc 16 * Dwin / C.N.P * ∫ x in Ioi 0, Sr.f x ^ 2
          ≤ 16 * Dwin / C.N.P * (Rtot * C.N.P) := mul_le_mul_of_nonneg_left hRtot (by positivity)
        _ = 16 * Dwin * Rtot := by field_simp
    calc _ ≤ ENNReal.ofReal (16 * Dglob * Rtail) + ENNReal.ofReal (16 * Dwin * Rtot) :=
            add_le_add hT1 hT2
      _ = ENNReal.ofReal Etot := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [Etot, Dwin, Dglob]; ring
  -- Master `ℝ≥0∞` inequality: `‖z‖ * ∑ ‖A e_n‖² + ∑ ‖B e_n‖² ≤ Etot`
  have hmaster :
      ENNReal.ofReal ‖C.N.z‖ * (∑' n, ENNReal.ofReal (‖A (b n)‖ ^ 2)) +
        ∑' n, ENNReal.ofReal (‖B (b n)‖ ^ 2) ≤ ENNReal.ofReal Etot := by
    rw [hbase_id, hSE_id, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlhs : (∫⁻ y in Ioi 0, ENNReal.ofReal ‖C.N.z‖ * ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2)) +
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2) =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * (‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2 +
          ‖C.N.z‖ * ‖j y‖ ^ 2)) := by
      rw [← lintegral_add_right' _ hSE_meas]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hlhs]
    refine (setLIntegral_mono' measurableSet_Ioi fun y hy => ?_).trans hD_int_le
    have hE1 := sector_point_source_energy C.D Pr hν1 hν2 hDν hDμ hDV HΦ hgood hy.le
    have hd := hdiag_le y hy
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2 + ‖C.N.z‖ * ‖j y‖ ^ 2 ≤ 16 * Dbd y :=
      hE1.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
    calc Sr.f y ^ 2 * (‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2 + ‖C.N.z‖ * ‖j y‖ ^ 2)
        ≤ Sr.f y ^ 2 * (16 * Dbd y) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 16 * (Sr.f y ^ 2 * Dbd y) := by ring
  -- Extract both `IsHS` bounds
  have hB_hs := isHS_of_sum_le ha B hEtot0
    (le_self_add.trans (by rw [add_comm]; exact hmaster))
  have hA_sum : ∑' n, ENNReal.ofReal (‖A (b n)‖ ^ 2) ≤ ENNReal.ofReal (Etot / ‖C.N.z‖) := by
    have h1 : ENNReal.ofReal ‖C.N.z‖ * (∑' n, ENNReal.ofReal (‖A (b n)‖ ^ 2)) ≤
        ENNReal.ofReal Etot := (le_add_right le_rfl).trans hmaster
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le (a := ENNReal.ofReal (‖C.N.z‖⁻¹)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
      inv_mul_eq_div] at h2
    exact h2
  have hA_hs := isHS_of_sum_le ha A (div_nonneg hEtot0 hR.le) hA_sum
  rw [Real.sqrt_div hEtot0] at hA_hs
  exact ⟨hA_hs, hB_hs⟩

end SectorHS

/-! ### Section 3: Lemma `burninterv4:scalar` for the constructed family -/

section BurnInterScalarFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque bundle of `β`-independent constants for `burninterv4_scalar_family`. -/
private structure BurnInterScalarConsts where
  A₀ : ℝ
  KW : ℝ
  L₀ : ℝ
  C_hs : ℝ
  C_K : ℝ
  C_locE : ℝ
  C_locr : ℝ
  C_fb : ℝ
  C_N : ℝ

private noncomputable def mkBurnInterScalarConsts (ν Cstar M KN C₀ : ℝ) : BurnInterScalarConsts :=
  let A₀ := 497664 / (1 - ν)
  let KW := KN + M + 1800
  let L₀ := max (max (max 1 (240 * (KW + 1))) (5040 * 729 * C₀)) 26
  let C_hs := Real.sqrt (192 * Real.exp 1 * 1606 * 3 * (KW + 1) / ν + 2048)
  let C_K := Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
    (1 + Real.exp 768) * 128
  let C_locE := Real.exp 1 * Real.sqrt 2 * C_K +
    (1 + 2 ^ 16 * 9) * Real.exp 1 * Real.sqrt 2 * C_K +
    Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * Real.sqrt 2 *
      (16 * 29 * Real.sqrt (Real.sqrt Cstar))
  let C_locr := 2 * Real.sqrt (KW + 1) * C_locE + 192 * Real.exp 1 * Real.sqrt 2
  let A_fb := (1 + 2 ^ 16 * 9 * Real.exp 1) * C_K +
    Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * Real.sqrt (Real.sqrt Cstar)
  let C_fb := Real.sqrt (3 * A_fb ^ 2 + 2 * 49 * 64)
  let C_N := max (max C_hs (max C_locE C_locr)) C_fb + 1
  { A₀ := A₀, KW := KW, L₀ := L₀, C_hs := C_hs, C_K := C_K,
    C_locE := C_locE, C_locr := C_locr, C_fb := C_fb, C_N := C_N }

private lemma burninter_window_arith {a Ps KW L : ℝ} (ha : 800 ≤ a) (hPs0 : 0 < Ps)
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

/-- Bound `C.Krow Λ ≤ C_K * √Λ * √a / √Ps` on the family `CutRows` datum. -/
private lemma cutRows_Krow_bound {a ν Ps KW Λ : ℝ} (C : CutRows a)
    (ha1 : 1 ≤ a) (hν0 : 0 < ν) (hPs1 : 1 ≤ Ps) (hΛ0 : 0 ≤ Λ)
    (hDν : C.D.ν = ν) (hNP : C.N.P = Ps) (hCtr : C.N.Ctr = 1606)
    (hε : C.εE = 1 / Ps ^ 26) (_hZ0 : 0 ≤ C.Z) (hZ : C.Z ≤ (KW + 1) * a) (hKW : 0 ≤ KW + 1) :
    let C_K := Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
      (1 + Real.exp 768) * 128
    C.Krow Λ ≤ C_K * √Λ * √a / √Ps := by
  intro C_K
  have hPs0 : 0 < Ps := by linarith
  have hsPs : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have ha0 : 0 < a := by linarith
  have hsa1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
  have hR1 : 1 ≤ √‖C.N.z‖ := Real.one_le_sqrt.mpr (by linarith [C.hR4225])
  have hxc1 : C.xc ≤ 1 := C.xc_le_one
  have hxc0 : 0 ≤ C.xc := C.xc_pos.le
  have hP26 : 1 / Ps ^ 26 ≤ 1 / Ps := by
    refine div_le_div_of_nonneg_left zero_le_one hPs0 ?_
    have : Ps ^ 1 ≤ Ps ^ 26 := pow_le_pow_right₀ hPs1 (by norm_num)
    simpa only [pow_one] using this
  have hCcold : C.Ccold Λ ≤ 128 * √Λ * √a / √Ps := by
    unfold CutRows.Ccold
    have h1 : 128 / √‖C.N.z‖ ≤ 128 := div_le_self (by norm_num) hR1
    have h2 : √(Λ * C.εE * C.xc) ≤ √Λ / √Ps := by
      have h2a : Λ * C.εE * C.xc ≤ Λ / Ps := by
        rw [hε]
        calc Λ * (1 / Ps ^ 26) * C.xc ≤ Λ * (1 / Ps) * 1 := by gcongr
          _ = Λ / Ps := by ring
      calc √(Λ * C.εE * C.xc) ≤ √(Λ / Ps) := Real.sqrt_le_sqrt h2a
        _ = √Λ / √Ps := Real.sqrt_div hΛ0 Ps
    calc 128 / √‖C.N.z‖ * √(Λ * C.εE * C.xc)
        ≤ 128 * (√Λ / √Ps) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
      _ = 128 * √Λ / √Ps := by ring
      _ ≤ 128 * √Λ * √a / √Ps := by
          apply div_le_div_of_nonneg_right _ hsPs.le
          have : 0 ≤ 128 * √Λ := by positivity
          nlinarith
  have hLrow : C.Lrow Λ ≤ (√(72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) * √Λ * √a / √Ps := by
    unfold CutRows.Lrow
    have h1 : √(72 * Real.exp 2 * Λ * C.N.Ctr * C.Z / (C.D.ν * C.N.P)) ≤
        √(72 * Real.exp 2 * 1606 * (KW + 1) / ν) * √Λ * √a / √Ps := by
      rw [hCtr, hDν, hNP]
      have h1a : 72 * Real.exp 2 * Λ * 1606 * C.Z / (ν * Ps) ≤
          (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps := by
        have hnum : 72 * Real.exp 2 * Λ * 1606 * C.Z ≤
            72 * Real.exp 2 * Λ * 1606 * ((KW + 1) * a) := by gcongr
        have : 72 * Real.exp 2 * Λ * 1606 * ((KW + 1) * a) / (ν * Ps) =
            (72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps := by field_simp
        rw [← this]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      calc √(72 * Real.exp 2 * Λ * 1606 * C.Z / (ν * Ps))
          ≤ √((72 * Real.exp 2 * 1606 * (KW + 1) / ν) * Λ * a / Ps) := Real.sqrt_le_sqrt h1a
        _ = √(72 * Real.exp 2 * 1606 * (KW + 1) / ν) * √Λ * √a / √Ps := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity)]
    have : √(72 * Real.exp 2 * 1606 * (KW + 1) / ν) * √Λ * √a / √Ps + 128 * √Λ * √a / √Ps =
        (√(72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) * √Λ * √a / √Ps := by ring
    linarith
  unfold CutRows.Krow
  have h1 : Real.exp 768 * C.Lrow Λ ≤
      Real.exp 768 * ((√(72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) * √Λ * √a / √Ps) :=
    mul_le_mul_of_nonneg_left hLrow (Real.exp_pos _).le
  have h2 : (1 + Real.exp 768) * C.Ccold Λ ≤
      (1 + Real.exp 768) * (128 * √Λ * √a / √Ps) :=
    mul_le_mul_of_nonneg_left hCcold (by positivity)
  calc Real.exp 768 * C.Lrow Λ + (1 + Real.exp 768) * C.Ccold Λ
      ≤ Real.exp 768 * ((√(72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) * √Λ * √a / √Ps) +
          (1 + Real.exp 768) * (128 * √Λ * √a / √Ps) := add_le_add h1 h2
    _ = C_K * √Λ * √a / √Ps := by dsimp only [C_K]; ring

/-- Bound `‖ouRep (Φ_z g) x‖ + ‖ouRep (B_z (Φ_z g)) x‖` on `x ∈ Icc C.xc C.B` for any
burning source `|g| ≤ s|h|` with `s² ≤ Λ E`. -/
private lemma cutRows_local_pair_bound {a ν Ps KW Cstar Λ : ℝ} (C : CutRows a)
    (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hPs1 : 1 ≤ Ps)
    (hCstar : 0 < Cstar) (hΛ0 : 0 ≤ Λ)
    (hDν : C.D.ν = ν) (hNP : C.N.P = Ps) (hNc₀ : C.N.c₀ = innerC0)
    (hCtr : C.N.Ctr = 1606) (hε : C.εE = 1 / Ps ^ 26)
    (hc2 : C.c ^ 2 = 1 / 800) (hZ0 : 0 ≤ C.Z) (hZ : C.Z ≤ (KW + 1) * a) (hKW : 0 ≤ KW + 1)
    (hPstar : Pstar a ≤ 2 * Ps) (hwin : 3 * a * (C.Z + 2) ≤ Ps) (hB2 : C.B ≤ 2)
    (hzhi : ‖C.N.z‖ ≤ Cstar * Ps ^ 2)
    {μ' : ℝ} (hμ0' : 0 ≤ μ') (hμ1' : μ' ≤ 1)
    {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (C.N.μ - C.D.V y))
    {g h : Lp ℂ 2 (ouMeasure a)}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {x : ℝ} (hx : x ∈ Icc C.xc C.B) :
    let C_K := Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (KW + 1) / ν) + 128) +
      (1 + Real.exp 768) * 128
    let C_locE := Real.exp 1 * Real.sqrt 2 * C_K +
      (1 + 2 ^ 16 * 9) * Real.exp 1 * Real.sqrt 2 * C_K +
      Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * Real.sqrt 2 *
        (16 * 29 * Real.sqrt (Real.sqrt Cstar))
    ‖ouRep C.D.ha (C.D.inv C.N.z g) x‖ +
      ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν μ' (C.D.inv C.N.z g)) x‖ ≤
        C_locE * √Λ * √a * ‖h‖ := by
  intro C_K C_locE
  have ha := C.D.ha
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hsPs : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsa1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
  have hssa1 : 1 ≤ √(√a) := Real.one_le_sqrt.mpr hsa1
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
  have hx0 : 0 ≤ x := C.xc_pos.le.trans hx.1
  have hK := cutRows_Krow_bound C ha1 hν0 hPs1 hΛ0 hDν hNP hCtr hε hZ0 hZ hKW
  -- Gaussian bound `exp (a x² / 4) ≤ exp (a B² / 4) ≤ e √2 √Ps`
  have hGB : Real.exp (a * C.B ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := by
    have hBeq : C.B = xof Ps innerC0 C.Z := by
      unfold CutRows.B Native.xx xof; rw [hNP, hNc₀]
    rw [hBeq]
    have h1 := gauss_window_le ha400 hPs0 hPstar hc₀2 (abs_of_nonneg hZ0).le hwin
    have h2 : √(2 * Ps) = √2 * √Ps := Real.sqrt_mul (by norm_num) _
    rw [h2, ← mul_assoc] at h1
    exact h1.trans (div_le_self (by positivity) hssa1)
  have hGx : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * C.B ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ C.B ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    nlinarith [ha.le]
  have hGx' : Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := hGx.trans hGB
  have hGK : Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ ≤ Real.exp 1 * √2 * C_K * √Λ * √a := by
    calc Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ
        ≤ (Real.exp 1 * √2 * √Ps) * (C_K * √Λ * √a / √Ps) :=
          mul_le_mul hGB hK (C.Krow_nonneg Λ) (by positivity)
      _ = Real.exp 1 * √2 * C_K * √Λ * √a := by field_simp
  -- Part 1: `‖ouRep (Φ_z g) x‖ ≤ e √2 C_K √Λ √a ‖h‖`
  have hrow := C.row_le hsm hs0 hΛ0 hsE hgs ⟨hx0, hx.2⟩
  have h1 : ‖ouRep C.D.ha (C.D.inv C.N.z g) x‖ ≤ Real.exp 1 * √2 * C_K * √Λ * √a * ‖h‖ := by
    rw [norm_ouRep_eq_conj ha]
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖
        ≤ Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖) :=
          mul_le_mul hGx hrow (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ) * ‖h‖ := by ring
      _ ≤ (Real.exp 1 * √2 * C_K * √Λ * √a) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hGK (norm_nonneg h)
      _ = Real.exp 1 * √2 * C_K * √Λ * √a * ‖h‖ := by ring
  -- Part 2: `‖ouRep (B_z (Φ_z g)) x‖` via `C.frame_le`
  have hfr := C.frame_le hsm hs0 hΛ0 hsE hgs hν1 hν2 hμ0' hμ1' ⟨hx0, hx.2⟩
  have hx1_le3 : 1 + x ≤ 3 := by linarith [hx.2]
  have hT12 : ν * Real.exp (a * x ^ 2 / 4) * (C.Krow Λ * ‖h‖) +
      2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖)) ≤
      (1 + 2 ^ 16 * 9) * Real.exp 1 * √2 * C_K * √Λ * √a * ‖h‖ := by
    have ha' : ν * Real.exp (a * x ^ 2 / 4) * (C.Krow Λ * ‖h‖) ≤
        1 * (Real.exp 1 * √2 * C_K * √Λ * √a) * ‖h‖ := by
      have hK0 : 0 ≤ C.Krow Λ * ‖h‖ := mul_nonneg (C.Krow_nonneg Λ) (norm_nonneg h)
      calc ν * Real.exp (a * x ^ 2 / 4) * (C.Krow Λ * ‖h‖)
          ≤ 1 * Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖) := by gcongr
        _ = 1 * (Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ) * ‖h‖ := by ring
        _ ≤ 1 * (Real.exp 1 * √2 * C_K * √Λ * √a) * ‖h‖ := by gcongr
    have hb' : 2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖)) ≤
        2 ^ 16 * 9 * (Real.exp 1 * √2 * C_K * √Λ * √a) * ‖h‖ := by
      have hx2 : (1 + x) ^ 2 ≤ 9 := by nlinarith
      calc 2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖))
          = 2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ) * ‖h‖ := by ring
        _ ≤ 2 ^ 16 * 9 * (Real.exp 1 * √2 * C_K * √Λ * √a) * ‖h‖ := by
            have : 0 ≤ Real.exp (a * C.B ^ 2 / 4) * C.Krow Λ :=
              mul_nonneg (Real.exp_pos _).le (C.Krow_nonneg Λ)
            gcongr
    linarith
  have hT3 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) *
      √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2)) ≤
      √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * √a * ‖h‖ := by
    have hinv_w : 1 / √(ouW a x) = Real.exp (a * x ^ 2 / 4) := by
      have hsq : Real.exp (-(a * x ^ 2 / 4)) ^ 2 = ouW a x := by
        rw [← Real.exp_nat_mul]; unfold ouW; congr 1; push_cast; ring
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le, one_div, ← Real.exp_neg, neg_neg]
    have hssz : √(√‖C.N.z‖) ≤ √(√Cstar) * √Ps := by
      have h1 : √‖C.N.z‖ ≤ √Cstar * Ps := by
        calc √‖C.N.z‖ ≤ √(Cstar * Ps ^ 2) := Real.sqrt_le_sqrt hzhi
          _ = √Cstar * Ps := by rw [Real.sqrt_mul hCstar.le, Real.sqrt_sq hPs0.le]
      calc √(√‖C.N.z‖) ≤ √(√Cstar * Ps) := Real.sqrt_le_sqrt h1
        _ = √(√Cstar) * √Ps := Real.sqrt_mul (Real.sqrt_nonneg _) _
    have hc_inv : 1 / C.c ≤ 29 := by
      rw [div_le_iff₀ C.hc0]
      have hc0 := C.hc0
      have hsq : 1 ^ 2 ≤ (29 * C.c) ^ 2 := by rw [mul_pow, hc2]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hF1 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) ≤
        √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * √(√Cstar) * Ps := by
      have hx6 : (1 + x) ^ (2 + 4) ≤ 3 ^ 6 := pow_le_pow_left₀ (by linarith) hx1_le3 6
      have hsplit : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) =
          √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) * √(√‖C.N.z‖) * (1 / √(ouW a x)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]; ring
      rw [hsplit, hinv_w]
      calc √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) * √(√‖C.N.z‖) * Real.exp (a * x ^ 2 / 4)
          ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (√(√Cstar) * √Ps) * (Real.exp 1 * √2 * √Ps) := by
            have h6 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4)) ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) :=
              Real.sqrt_le_sqrt (by gcongr)
            gcongr
        _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * √(√Cstar) * (√Ps * √Ps) := by ring
        _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * √(√Cstar) * Ps := by
            rw [Real.mul_self_sqrt hPs0.le]
    have hF2 : √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2)) ≤ 16 * 29 * √Λ / Ps * ‖h‖ := by
      rw [hNP, show 256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * Ps ^ 2) =
          (16 * (1 / C.c) * √Λ / Ps * ‖h‖) ^ 2 by
        rw [mul_pow, div_pow, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hΛ0]; ring,
        Real.sqrt_sq (by have := C.hc0; positivity)]
      have h0 : 0 ≤ √Λ := Real.sqrt_nonneg _
      have hnh : 0 ≤ ‖h‖ := norm_nonneg h
      have h1 : 16 * (1 / C.c) * √Λ / Ps ≤ 16 * 29 * √Λ / Ps := by gcongr
      exact mul_le_mul_of_nonneg_right h1 hnh
    calc √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) *
          √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2))
        ≤ (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * √(√Cstar) * Ps) *
            (16 * 29 * √Λ / Ps * ‖h‖) :=
          mul_le_mul hF1 hF2 (Real.sqrt_nonneg _) (by positivity)
      _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * ‖h‖ := by
          field_simp
      _ ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * √a * ‖h‖ := by
          have hbase : 0 ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ := by
            positivity
          have hmul : √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * 1 ≤
              √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * √a :=
            mul_le_mul_of_nonneg_left hsa1 hbase
          rw [mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (norm_nonneg h)
  have h2 : ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν μ' (C.D.inv C.N.z g)) x‖ ≤
      ((1 + 2 ^ 16 * 9) * Real.exp 1 * √2 * C_K +
        √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar))) * √Λ * √a * ‖h‖ := by
    calc _ ≤ (1 + 2 ^ 16 * 9) * Real.exp 1 * √2 * C_K * √Λ * √a * ‖h‖ +
            √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar)) * √Λ * √a * ‖h‖ :=
          hfr.trans (add_le_add hT12 hT3)
      _ = _ := by ring
  calc ‖ouRep C.D.ha (C.D.inv C.N.z g) x‖ +
        ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν μ' (C.D.inv C.N.z g)) x‖
      ≤ Real.exp 1 * √2 * C_K * √Λ * √a * ‖h‖ +
          ((1 + 2 ^ 16 * 9) * Real.exp 1 * √2 * C_K +
            √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * √2 * (16 * 29 * √(√Cstar))) *
            √Λ * √a * ‖h‖ := add_le_add h1 h2
    _ = C_locE * √Λ * √a * ‖h‖ := by dsimp only [C_locE]; ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `burninterv4:scalar` for the constructed family** (paper lines 12980–13003):
for every fixed `ν ∈ [1/2, 1)`, every `C_* > 0`, and every logarithmic observation width `M ≥ 0`,
there exist `A₀ ≥ 2` (`497664 / (1 - ν)`), `β₀`, and `C_N > 0` such that for all `β ≥ β₀`, setting
`a = (mZero K K' β ν).2.2.2.1` and `P_s = asmP K K' β ν (mZero K K' β ν) ξ_m`, uniformly for all
`σ ∈ [0, 1/192]` and all `z : ℂ` with `Re z ≥ -σ|z|` and `A₀ a² ≤ |z| ≤ C_* P_s²`:
1. `z ∈ (thermalData ha).Good`, `z ∈ nonEig (ouGenLin ha)`, `z ∈ nonEig (commonLin …)`,
   `‖B_z‖ ≤ 7/2`, and `Γ_z (g - E Φ_z g) = B_z (Φ_z g)`;
2. **`(burninterv4:energy-E)`**: `‖Φ_z √E‖ ≤ 16 / √|z|` and `‖√E Φ_z √E‖ ≤ 16`;
3. **`(burninterv4:energy-r)`**: exact Hilbert–Schmidt bounds
   `IsHS (Φ_z √r)` with `‖Φ_z √r‖_HS ≤ C_N a² / √|z|` and
   `IsHS (√E Φ_z √r)` with `‖√E Φ_z √r‖_HS ≤ C_N a²`;
4. **`(burninterv4:local-E)`**: for all `h ∈ X` and `x ∈ I_M = obsStrip P_s M`,
   `‖(Φ_z √E h)(x)‖ + ‖(B_z Φ_z √E h)(x)‖ ≤ C_N a² ‖h‖`;
5. **`(burninterv4:local-r)`**: for all `h ∈ X` and `x ∈ I_M = obsStrip P_s M`,
   `‖(Φ_z √r h)(x)‖ + ‖(B_z Φ_z √r h)(x)‖ ≤ C_N a² ‖h‖`;
6. **`(burninterv4:feedback)`**: `‖√r B_z Φ_z √E‖ ≤ C_N a²`. -/
theorem burninterv4_scalar_family (hF : ColdFamily K K') {ν Cstar M : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hCstar : 0 < Cstar) (hM0 : 0 ≤ M) :
    ∃ A₀ β₀ C_N : ℝ, 2 ≤ A₀ ∧ 0 < C_N ∧
      ∀ β ≥ β₀,
        let a := (mZero K K' β ν).2.2.2.1
        ∃ (ha : 0 < a) (P : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (Ps : ℝ) (_ : 0 < Ps),
          P.E = profE K K' β ν (mZero K K' β ν) ∧
          P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          P.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
            (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧
            Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
            ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Cstar * Ps ^ 2 →
              let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
              ∃ (hΓ : (thermalData ha).Good z),
                z ∈ nonEig (ouGenLin ha) ∧
                z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
                ‖frameOp ha z hΓ.ne_zero ν P.μ‖ ≤ 7 / 2 ∧
                (∀ g : Lp ℂ 2 (ouMeasure a),
                  Γ z (g - (P.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
                    frameOp ha z hΓ.ne_zero ν P.μ (Φ z g)) ∧
                ‖(Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
                  16 / √‖z‖ ∧
                ‖(P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
                  ((Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ 16 ∧
                (BasisTrace.IsHS (hermiteBasis ha)
                    ((Φ z).comp ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
                  BasisTrace.hsNorm (hermiteBasis ha)
                    ((Φ z).comp ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
                    C_N * a ^ 2 / √‖z‖) ∧
                (BasisTrace.IsHS (hermiteBasis ha)
                    (((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
                      ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
                  BasisTrace.hsNorm (hermiteBasis ha)
                    (((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
                      ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
                    C_N * a ^ 2) ∧
                (∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
                  ‖ouRep ha (Φ z ((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
                  ‖ouRep ha (frameOp ha z hΓ.ne_zero ν P.μ
                    (Φ z ((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
                    C_N * a ^ 2 * ‖h‖) ∧
                (∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
                  ‖ouRep ha (Φ z (((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
                  ‖ouRep ha (frameOp ha z hΓ.ne_zero ν P.μ
                    (Φ z (((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
                    C_N * a ^ 2 * ‖h‖) ∧
                ‖((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
                  ((frameOp ha z hΓ.ne_zero ν P.μ).comp
                    ((Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))))‖ ≤
                  C_N * a ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C₀, hC₀, β₁, hdat⟩ := hdata (KN + M + 1800) (by linarith)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 800 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cq, _, β₅, hdir⟩ := directHyp_at_max hF
  obtain ⟨_, _, βH1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  let cs := mkBurnInterScalarConsts ν Cstar M KN C₀
  have hA₀2 : 2 ≤ cs.A₀ := by
    change 2 ≤ 497664 / (1 - ν); rw [le_div_iff₀ h1ν]; linarith
  have hKW1 : 1 ≤ cs.KW := by change 1 ≤ KN + M + 1800; linarith
  have hCN0 : 0 < cs.C_N := by
    change 0 < max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    have hfb : 0 ≤ cs.C_fb := Real.sqrt_nonneg _
    have : 0 ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb := le_trans hfb (le_max_right _ _)
    linarith
  refine ⟨cs.A₀, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ βH1) (max βHF (Real.exp cs.L₀))),
    cs.C_N, hA₀2, hCN0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, ⟨⟨hβ₅, hβH1⟩, ⟨hβHF, hβe⟩⟩⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : cs.L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, hrel, _hhot, hc0,
    htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, _hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha800, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hDir0 := hdir β hβ₅ ν hν1 hν2 ξm hξm hmax
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1 β hβH1 ν hνI _ hbox hGt
  obtain ⟨hμa0, hμa1, hhotR⟩ := hHF β hβHF ν hνI
  let a := (mZero K K' β ν).2.2.2.1
  have ha : 0 < a := by linarith only [ha800]
  have ha400 : 400 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  have hDir : DirectHyp a ν Pr.μ
      (asmP K K' β ν (mZero K K' β ν) ξm) innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hμeq : famMu K K' ν β = Pr.μ := by rw [hPμ]; rfl
    have hFeq : (fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) = Pr.F := funext fun x => (hPF x).symm
    rw [← hμeq, hPE, ← hFeq]; exact hDir0
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  obtain ⟨Ps, hPsdef⟩ : ∃ x : ℝ, x = asmP K K' β ν (mZero K K' β ν) ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3 hPstar hrel hc0 htail hcold hDir
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hξ1P : asmP K K' β ν (mZero K K' β ν) ξ1 = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξ1 hξ1) (hmax1 ξm hξm)]
  rw [hξ1P] at hβν hcoldf
  have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by have := Fa.hε0; positivity)
    linarith [Fa.hsmall, h1]
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith
  have hLa : Real.log Ps ≤ a := log_le_a_of_Pstar ha400 hPs0 hPup
  have hlogPs : cs.L₀ ≤ Real.log Ps := hlogβ.trans (Real.log_le_log hβ0 hβP)
  have hLbig : 240 * (cs.KW + 1) ≤ Real.log Ps := by
    have h1 : 240 * (cs.KW + 1) ≤ cs.L₀ :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hLC : 5040 * 729 * C₀ ≤ Real.log Ps := by
    have h1 : 5040 * 729 * C₀ ≤ cs.L₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hL26 : 26 ≤ Real.log Ps := (le_max_right _ _).trans hlogPs
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = Real.log Ps := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ x : ℝ, x = cs.KW * L := ⟨_, rfl⟩
  obtain ⟨hL1, hPs2, hZ23, hZ4, h3aZ, h2aZ, h160a, hZ1a⟩ :=
    burninter_window_arith ha800 hPs0 hLdef (by rwa [hLdef]) (by rwa [hLdef]) hKW1
      (by rwa [hLdef])
  rw [← hZdef] at hZ23 hZ4 h3aZ h2aZ hZ1a
  have hPs1 : 1 ≤ Ps := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hZP4 : Z + |innerC0| ≤ Ps / 4 := by linarith
  have hc₀Z : |innerC0| + 1 ≤ Z := by linarith
  have hB2 : xof Ps innerC0 Z ≤ 2 := by
    unfold xof
    have h1 : (Z - innerC0) / Ps ≤ 1 := by
      rw [div_le_one hPs0]; linarith [neg_abs_le innerC0]
    linarith
  -- Cold suppression `E ≤ 1 / Ps ^ 26` (and `E ≤ Ps ^ (-30 : ℝ)`) on `[0, x(-Z)]`
  have hKNZ : KN * L ≤ Z := by rw [hZdef]; change KN * L ≤ (KN + M + 1800) * L; nlinarith
  have hcold30 : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    unfold xof; rw [← hLdef]
    have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * L) - innerC0 by linarith) hPs0.le
    linarith
  have hcold26 : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 26 := fun x hx => by
    refine (hcold30 x hx).trans ?_
    have h1 : Ps ^ (-(30 : ℝ)) ≤ Ps ^ (-(26 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    have h2 : Ps ^ (-(26 : ℝ)) = 1 / Ps ^ 26 := by
      rw [show -(26 : ℝ) = -((26 : ℕ) : ℝ) by norm_num, Real.rpow_neg hPs0.le,
        Real.rpow_natCast, one_div]
    linarith
  -- Reaction mass and tail mass bounds on `Ioi 0` and `Ioi 0 ∩ tailSet Ps innerC0 Z`
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  have htail13 : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) +
      (∫ η in Ioi (KN * Real.log Ps),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) ≤
      Ps ^ (-(13 : ℝ)) :=
    htail.trans (Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num))
  obtain ⟨hTi, hT⟩ := family_tail_mass (Z₁ := Z) Fa hPs0 (by rw [← hLdef]; exact hKNZ)
    (mul_pos hKN0 (by rw [← hLdef]; linarith)) hc0 htail13 hFR
  have hT1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, ν⁻¹ * Pr.F x ≤ 1 := by
    refine hT.trans ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  have ha6 : C₀ * a ^ 6 ≤ Ps := burnlow_a6_arith hC₀.le ha.le hPs0 ha3 (by rwa [← hLdef]) hLC
  have hC₀1 : C₀ * a ^ 6 / Ps ≤ 1 := by rw [div_le_one hPs0]; exact ha6
  -- Relative bound `|√(ν⁻¹ F)/P - uVec| ≤ 1/4 * uVec` on `[-Z, Z]` for `total_reaction_mass_le`
  have hxc_pos : 0 < xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZP4, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hrelZ : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤ C₀ * a ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤ C₀ * a ^ 6 / Ps := fun η hη =>
    hrel η (by change |η| ≤ cs.KW * Real.log Ps; rw [← hLdef, ← hZdef]; exact abs_le.mpr hη)
  have hC₀12 : 3 * (C₀ * a ^ 6 / Ps) ≤ 1 / 4 := by
    have ha3L : a ≤ 3 * L := by rw [hLdef]; exact ha3
    have h6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ ha.le ha3L 6
    have hL6 : 0 ≤ L ^ 6 := by positivity
    have hPsL : Ps = Real.exp L := by rw [hLdef, Real.exp_log hPs0]
    have h8 : L ^ 8 / 40320 ≤ Ps := by
      have h8' := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 8
      norm_num [Nat.factorial] at h8'
      linarith only [h8', hPsL]
    have hL480 : 480 ≤ L := by
      have h1' : 240 * (cs.KW + 1) ≤ L := by rw [hLdef]; exact hLbig
      nlinarith only [h1', hKW1]
    have h12 : 12 * (C₀ * a ^ 6) ≤ Ps := by
      have h5040 : 5040 * 729 * C₀ ≤ L := by rw [hLdef]; exact hLC
      have hstep : 12 * (C₀ * (3 * L) ^ 6) ≤ L ^ 8 / 40320 := by
        have e1 : 12 * (C₀ * (3 * L) ^ 6) = (12 * 729 * C₀) * L ^ 6 := by ring
        rw [e1]
        have hcoeff : 12 * 729 * C₀ ≤ L ^ 2 / 40320 := by
          have : 12 * 40320 * 729 * C₀ = 96 * (5040 * 729 * C₀) := by ring
          nlinarith only [this, h5040, hL480]
        have := mul_le_mul_of_nonneg_right hcoeff hL6
        linarith only [this, show L ^ 2 / 40320 * L ^ 6 = L ^ 8 / 40320 by ring]
      have ha6' : 12 * (C₀ * a ^ 6) ≤ 12 * (C₀ * (3 * L) ^ 6) := by
        have := mul_le_mul_of_nonneg_left h6 hC₀.le
        linarith only [this]
      linarith only [ha6', hstep, h8]
    rw [show 3 * (C₀ * a ^ 6 / Ps) = 3 * (C₀ * a ^ 6) / Ps by ring, div_le_iff₀ hPs0]
    linarith only [h12]
  have hwZ : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ 1 / 4 * uVec η := by
    have hx_nn : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
      have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
        unfold xof
        have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
        linarith only [this]
      linarith only [hxc_pos, h1]
    exact family_hw Fa hν0 hPs0 hx_nn hrelZ hC₀1 hC₀12 hPF
  obtain ⟨hFi, hFm⟩ := total_reaction_mass_le hν0 hPs1 hZ0 hxc_pos hPFc Pr.hF0 hwZ hTi hT1
  -- Pointwise bounds on `r = ν⁻¹ F`: inside `[x(-Z), x(Z)]` (`≤ 4(Z+1)E`) and outside (`≤ Ps^{-28}`)
  let x₁ := xof Ps innerC0 (-Z)
  let x₂ := xof Ps innerC0 Z
  have hx₁0 : 0 ≤ x₁ := hxc_pos.le
  have hx₂1 : 1 ≤ x₂ := by
    show 1 ≤ 1 + (Z - innerC0) / Ps
    have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith only [hc₀Z, le_abs_self innerC0]) hPs0.le
    linarith only [this]
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν (mZero K K' β ν) x := fun x hx => by
    rw [hPF x, hPE, max_eq_left hx]
  let Λr : ℝ := 2 * (1 + Z) / ν
  have hΛr0 : 0 ≤ Λr := by positivity
  have hΛr4 : Λr ≤ 4 * (Z + 1) := by dsimp only [Λr]; rw [div_le_iff₀ hν0]; nlinarith only [hν1, hZ0]
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ Λr * Pr.E x := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := hx₁0.trans hx1
    let ηx := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 ηx = x := by dsimp only [ηx]; unfold xof; field_simp; ring
    have hηx : ηx ∈ Icc (-Z) Z := by
      constructor
      · have h1 : 1 + (-Z - innerC0) / Ps ≤ 1 + (ηx - innerC0) / Ps := by
          show xof Ps innerC0 (-Z) ≤ xof Ps innerC0 ηx; rw [hxη]; exact hx1
        have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] : (-Z - innerC0) / Ps ≤ (ηx - innerC0) / Ps)
        linarith only [h2]
      · have h1 : 1 + (ηx - innerC0) / Ps ≤ 1 + (Z - innerC0) / Ps := by
          show xof Ps innerC0 ηx ≤ xof Ps innerC0 Z; rw [hxη]; exact hx2.le
        have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] : (ηx - innerC0) / Ps ≤ (Z - innerC0) / Ps)
        linarith only [h2]
    have hrelx := (hrelZ ηx hηx).2
    have hθ := innerTheta_pos ηx
    have hmom : momF K K' β ν (mZero K K' β ν) Ps ηx = asmF K K' β ν (mZero K K' β ν) x := by
      rw [← hxη]; rfl
    have hfle : asmF K K' β ν (mZero K K' β ν) x ≤ 2 * (1 + Z) := by
      have h2 := (abs_le.mp (hrelx.trans hC₀1)).2
      rw [div_sub_one hθ.ne', div_le_one hθ] at h2
      rw [← hmom]
      have h3 := innerTheta_le_one_add_abs ηx
      have habs : |ηx| ≤ Z := abs_le.mpr hηx
      linarith only [h2, h3, habs]
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    dsimp only [Λr]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Pr.E x * (2 * (1 + Z))) := by gcongr
      _ = 2 * (1 + Z) / ν * Pr.E x := by field_simp
  have hcoldF : ∀ x, 0 ≤ x → x < x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx0 hx1
    have hxr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.le.trans ?_⟩
      show 1 + (-Z - innerC0) / Ps ≤ _
      have h10 : 10 * L ≤ Z := by rw [hZdef]; change 10 * L ≤ (KN + M + 1800) * L; nlinarith only [hKN0, hM0, hL1]
      have hdiv := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by
        rw [← hLdef]; linarith only [h10]) hPs0.le
      linarith only [hdiv]
    obtain ⟨-, -, -, hfx⟩ := hcoldf x hxr
    have hEx := hcold30 x ⟨hx0, hx1.le⟩
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hfx' : asmF K K' β ν (mZero K K' β ν) x ≤ β * ν := by rw [← hf0]; exact hfx
    have hP30 : Ps ^ (-(30 : ℝ)) = Ps ^ (-(28 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    have hf0'' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    have h28 : 0 ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) := by gcongr
      _ = Ps ^ (-(28 : ℝ)) * (β / Ps ^ 2) := by rw [hP30, hP2]; field_simp
      _ ≤ Ps ^ (-(28 : ℝ)) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; nlinarith only [hβP, hPs1]
      _ = Ps ^ (-(28 : ℝ)) := mul_one _
  have hPstar1 : 1 ≤ Pstar a := by
    obtain ⟨h1, -⟩ := Pstar_bounds ha1
    have hsa1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
    have hexp1 : 1 ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith only [ha])
    nlinarith only [h1, hsa1, hexp1]
  have hPstar_pos : 0 < Pstar a := by linarith only [hPstar1]
  have hlogPstar : Real.log (Pstar a) ≤ L + 1 := by
    rw [hLdef, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    refine Real.log_le_log hPstar_pos ?_
    have he1 := Real.exp_one_gt_d9
    nlinarith only [he1, hPstar, hPs0]
  have hthr : aR β (mZero K K' β ν) + 20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a ≤
      1 + (Z - innerC0) / Ps
    have hlP0 : 0 ≤ Real.log (Pstar a) := Real.log_nonneg hPstar1
    have hcz6 : cutZ β ≤ 6 * L := by
      unfold cutZ; rw [hLdef]; linarith only [Real.log_le_log hβ0 hβP]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log (Pstar a) := by
      linarith only [hcz, hc₀.2, hlP0]
    have e : (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a =
        (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a ≤
        2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Ps := by
      rw [div_le_div_iff₀ hPstar_pos hPs0]; nlinarith only [hPup, hN0]
    have hL26' : 26 ≤ L := by rw [hLdef]; exact hL26
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) ≤ Z - innerC0 := by
      rw [hZdef]; change _ ≤ (KN + M + 1800) * L - innerC0
      nlinarith only [hcz6, hlogPstar, hc₀.1, hc₀.2, hKN0, hM0, hL26']
    have h3 := div_le_div_of_nonneg_right h2 hPs0.le
    linarith only [h1, h3]
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := hx₂1.trans hx
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]
    refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : Pstar (famA K K' ν β) ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      show Pstar a ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ))
      rw [Real.rpow_def_of_pos hPstar_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log (Pstar a) + Real.log 2 := by
        rw [← Real.log_mul hPstar_pos.ne' (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith only [hPup])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      rw [← hLdef] at h1 ⊢; nlinarith only [h1, h2, hL26, hLdef]
    have h40 : 0 ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) := Real.rpow_nonneg hPstar_pos.le _
    calc Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp h40
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  -- Split `√r = s₁ + s₂` on `Ioi 0`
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
        · exact hcoldF x hx.1 hx.2
        · exact hhotF x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  have hSr_split : ∀ h : Lp ℂ 2 (ouMeasure a),
      (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h =
        (s₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h +
        (s₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h := fun h => by
    have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
      unfold ouMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    apply Lp.ext
    filter_upwards [Sr.op_ae h, s₁.op_ae h, s₂.op_ae h,
      Lp.coeFn_add (s₁.op h) (s₂.op h), hae_pos] with x h0 h1 h2 hadd hx0
    rw [h0, hadd, Pi.add_apply, h1, h2, ← add_mul]
    congr 1
    change (((Sr.f x : ℝ) : ℂ)) = ((s₁.f x : ℝ) : ℂ) + ((s₂.f x : ℝ) : ℂ)
    rw [← Complex.ofReal_add]
    congr 1
    show √(ν⁻¹ * Pr.F x) = Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) x +
      Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => √(ν⁻¹ * Pr.F x)) x
    by_cases h1x : x₁ ≤ x
    · by_cases h2x : x < x₂
      · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨h1x, h2x⟩),
          Set.indicator_of_notMem (fun h' : x ∈ Ico 0 x₁ ∪ Ici x₂ => by
            rcases h' with h' | h'
            · exact absurd h'.2 (not_lt.mpr h1x)
            · exact absurd (mem_Ici.mp h') (not_le.mpr h2x)), add_zero]
      · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2x h'.2),
          Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inr (not_lt.mp h2x)), zero_add]
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h1x h'.1),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inl ⟨hx0.le, not_le.mp h1x⟩),
        zero_add]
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
    · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]
      exact mul_nonneg hΛr0 (Pr.hE0 y)
  have hPEmax : ∀ x, Pr.E (max x 0) = Pr.E x := fun x => by
    rw [hPE]; unfold profE; rw [max_eq_left (le_max_right x 0)]
  -- Strip inclusion `obsStrip Ps M ⊆ Icc x₁ x₂`
  have hstrip_Icc : ∀ x ∈ R10.obsStrip Ps M, x ∈ Icc x₁ x₂ := by
    intro x hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have hML : M * L ≤ Z := by rw [hZdef]; change M * L ≤ (KN + M + 1800) * L; nlinarith only [hKN0, hM0, hL1]
    have hηZ : |η| ≤ Z := by rw [← hLdef] at hη; linarith only [hη, hML]
    have habs := abs_le.mp hηZ
    constructor
    · show 1 + (-Z - innerC0) / Ps ≤ 1 + (η - innerC0) / Ps
      have h1 := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [habs.1]) hPs0.le
      linarith only [h1]
    · show 1 + (η - innerC0) / Ps ≤ 1 + (Z - innerC0) / Ps
      have h1 := div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [habs.2]) hPs0.le
      linarith only [h1]
  -- Assemble the family theorem witness!
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, hPsdef⟩,
    fun σ hσ0 hσ z hre hzlo hzhi => ?_⟩
  have hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ := by
    have : cs.A₀ = 497664 / (1 - ν) := rfl
    rw [this, div_mul_eq_mul_div, div_le_iff₀ h1ν] at hzlo; linarith only [hzlo]
  have hR_big : 497664 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by nlinarith only [norm_nonneg z, hν1]
    linarith only [hR_sec, h1]
  have hRpos : 0 < ‖z‖ := by nlinarith only [hR_big, ha]
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by nlinarith only [hPμ0.2, hR_big, ha800]
  have hε1 : 1 / Ps ^ 26 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  -- Build `CutRows a` at `z` via `SpecChain3.sector_cutRows_of_data`
  obtain ⟨C, hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, _hNσ, hNZ, hNεE, _, hCD, _, _, _, _, _⟩ :=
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
  have hframe_norm : ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ ≤ 7 / 2 :=
    norm_frameOp_le ha hΓ hν1 hν2.le hPμ0.1 hμz
  have hframe_eq : ∀ g : Lp ℂ 2 (ouMeasure a),
      Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
        frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g) := fun g =>
    frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hPμ0.1 hμz g
  -- (burninterv4:energy-E)
  have hSE_pot : ∀ y, Pr.SE.f y ^ 2 ≤ 1 * (C.D.μ - C.D.V y) := fun y => by
    rw [hDμ, hDV y, one_mul]
    show Real.sqrt (Pr.E y) ^ 2 ≤ Pr.μ - (Pr.μ - Pr.E y)
    rw [Real.sq_sqrt (Pr.hE0 y)]; ring_nf; exact le_rfl
  have hSE_nonneg : ∀ y, 0 ≤ Pr.SE.f y := fun y => Real.sqrt_nonneg _
  have hE_mass : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h))‖ ≤ 16 * ‖h‖ ∧
      ‖Φ z (Pr.SE.op h)‖ ≤ 16 / √‖z‖ * ‖h‖ := fun h => by
    have hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) y‖ ≤
          Pr.SE.f y * ‖(h : ℝ → ℂ) y‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae h)] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hSE_nonneg y)]
    obtain ⟨h1, h2⟩ := burning_energy_mass C.D hDgood Pr.SE.meas hSE_nonneg zero_le_one hSE_pot hgs
    rw [← hΦeq] at h1 h2
    have hpot_eq : potE C.D.V C.D.hV C.D.hK0 C.D.hK C.D.μ (Φ z (Pr.SE.op h)) =
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h))‖ ^ 2 := by
      have hv : Φ z (Pr.SE.op h) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
      rw [potE_eq_integral,
        show (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h)) =
          mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (Φ z (Pr.SE.op h)) from rfl,
        norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
      refine integral_congr_ae ?_
      filter_upwards [(ouRep_spec ha hv).2.1] with x hx
      rw [hx, hDμ, hDV x]
      show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
      rw [Real.sq_sqrt (Pr.hE0 x)]; ring
    rw [hpot_eq] at h1
    constructor
    · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      calc ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (Pr.SE.op h))‖ ^ 2
          ≤ 256 * 1 * ‖h‖ ^ 2 := h1
        _ = (16 * ‖h‖) ^ 2 := by ring
    · have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hRpos
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hRpos.le, ← mul_div_right_comm, le_div_iff₀ hRpos]
      linarith only [h2]
  have hΦE_op : ‖(Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / √‖z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => (hE_mass h).2
  have hEΦE_op : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ 16 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => (hE_mass h).1
  -- (burninterv4:energy-r) via `sector_hs_r_at`
  have hCtr : C.N.Ctr = 1606 := by unfold Native.Ctr; rw [hNch]; norm_num
  have hSr_sq : ∀ x, (Pr.Sr hν0).f x ^ 2 = ν⁻¹ * Pr.F x := fun x =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  have hRi_Sr : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0) :=
    hFi.congr_fun (fun x _ => (hSr_sq x).symm) measurableSet_Ioi
  have hRtot_Sr : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 3 * C.N.P := by
    rw [hNP]; simpa only [hSr_sq] using hFm
  have hRtail_Sr : ∫ x in Ioi 0 ∩ tailSet C.N.P C.N.c₀ C.Z, (Pr.Sr hν0).f x ^ 2 ≤ 1 := by
    rw [hNP, hNc₀, hNZ]; simpa only [hSr_sq] using hT1
  obtain ⟨⟨hHS_A, hHS_Ab⟩, ⟨hHS_B, hHS_Bb⟩⟩ :=
    sector_hs_r_at C Pr hν1 hν2.le hDν hDμ hDV HΦ (by norm_num) zero_le_one hRi_Sr hRtot_Sr hRtail_Sr
  rw [hNz] at hHS_A hHS_Ab hHS_B hHS_Bb
  have hEtot_le : √(192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖) ≤ cs.C_N * a ^ 2 := by
    have hR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr (by rw [← hNz]; linarith only [C.hR4225])
    have hZ_le : C.Z ≤ (cs.KW + 1) * a := by rw [hNZ]; linarith only [hZ1a]
    have hE_le : 192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖ ≤
        (192 * Real.exp 1 * 1606 * 3 * (cs.KW + 1) / ν + 2048) * a := by
      rw [hCtr]
      have h1 : 192 * Real.exp 1 * 1606 * C.Z * 3 / ν ≤
          (192 * Real.exp 1 * 1606 * 3 * (cs.KW + 1) / ν) * a := by
        have h1a : 192 * Real.exp 1 * 1606 * C.Z * 3 ≤
            192 * Real.exp 1 * 1606 * ((cs.KW + 1) * a) * 3 := by gcongr
        have h1b := div_le_div_of_nonneg_right h1a hν0.le
        linarith only [h1b, show 192 * Real.exp 1 * 1606 * ((cs.KW + 1) * a) * 3 / ν =
          (192 * Real.exp 1 * 1606 * 3 * (cs.KW + 1) / ν) * a by ring]
      have h2 : 2048 * 1 / √‖z‖ ≤ 2048 * a := by
        have h2a : 2048 / √‖z‖ ≤ 2048 := div_le_self (by norm_num) hR1
        linarith only [h2a, ha1]
      linarith only [h1, h2]
    have hChs_le : cs.C_hs ≤ cs.C_N := by
      change cs.C_hs ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
      linarith only [le_max_left cs.C_hs (max cs.C_locE cs.C_locr),
        le_max_left (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb]
    have hsa_a2 : √a ≤ a ^ 2 := by
      have h1 : √a ≤ a := by
        calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
          _ = a := Real.sqrt_mul_self ha.le
      nlinarith only [h1, ha1]
    calc √(192 * Real.exp 1 * C.N.Ctr * C.Z * 3 / ν + 2048 * 1 / √‖z‖)
        ≤ √((192 * Real.exp 1 * 1606 * 3 * (cs.KW + 1) / ν + 2048) * a) := Real.sqrt_le_sqrt hE_le
      _ = cs.C_hs * √a := Real.sqrt_mul (by positivity) a
      _ ≤ cs.C_N * a ^ 2 := mul_le_mul hChs_le hsa_a2 (Real.sqrt_nonneg _) hCN0.le
  have hHS_Ab' : BasisTrace.hsNorm (hermiteBasis ha)
      ((Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
      cs.C_N * a ^ 2 / √‖z‖ :=
    hHS_Ab.trans (div_le_div_of_nonneg_right hEtot_le (Real.sqrt_nonneg _))
  have hHS_Bb' : BasisTrace.hsNorm (hermiteBasis ha)
      (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ cs.C_N * a ^ 2 :=
    hHS_Bb.trans hEtot_le
  -- Update `C` with explicit `c = √(1/800)` via `SectorRed.hot_lower`
  let C' : CutRows a := { C with
    c := √(1 / 800)
    hc0 := by positivity
    hhot := fun y hy => by
      have hy' : 1 + (Z - innerC0) / Ps < y := by
        simpa only [Native.xx, xOf, hNP, hNc₀, hNZ] using hy
      have hhl := SectorRed.hot_lower hDir (by linarith only [hZ23]) (by linarith only [hc₀Z]) hy'
      have hVeq : C.N.μ - C.D.V y = Pr.E (max y 0) := by
        rw [hNμ, hCD]; show Pr.μ - (Pr.μ - Pr.E (max y 0)) = _; ring
      rw [hVeq, hNP, Real.sq_sqrt (by norm_num)]
      exact hhl }
  have hc2_C' : C'.c ^ 2 = 1 / 800 := Real.sq_sqrt (by norm_num)
  have hxc_eq : C'.xc = x₁ := by
    show 1 + (-C.Z - C.N.c₀) / C.N.P = 1 + (-Z - innerC0) / Ps; rw [hNZ, hNc₀, hNP]
  have hB_eq : C'.B = x₂ := by
    show 1 + (C.Z - C.N.c₀) / C.N.P = 1 + (Z - innerC0) / Ps; rw [hNZ, hNc₀, hNP]
  have hZ_le_a : C'.Z ≤ (cs.KW + 1) * a := by change C.Z ≤ _; rw [hNZ]; linarith only [hZ1a]
  have hwin_C' : 3 * a * (C'.Z + 2) ≤ Ps := by change 3 * a * (C.Z + 2) ≤ Ps; rw [hNZ]; exact h3aZ
  have hB2_C' : C'.B ≤ 2 := by rw [hB_eq]; exact hB2
  have hzhi_C' : ‖C'.N.z‖ ≤ Cstar * Ps ^ 2 := by change ‖C.N.z‖ ≤ _; rw [hNz]; exact hzhi
  have hDν' : C'.D.ν = ν := hDν
  have hNP' : C'.N.P = Ps := hNP
  have hNc₀' : C'.N.c₀ = innerC0 := hNc₀
  have hCtr' : C'.N.Ctr = 1606 := hCtr
  have hε' : C'.εE = 1 / Ps ^ 26 := hNεE
  have hZ0' : 0 ≤ C'.Z := by change 0 ≤ C.Z; rw [hNZ]; exact hZ0
  have hKW_nn : 0 ≤ cs.KW + 1 := by linarith only [hKW1]
  have hClocE_le : cs.C_locE ≤ cs.C_N := by
    change cs.C_locE ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    linarith only [le_max_left cs.C_locE cs.C_locr,
      le_max_right cs.C_hs (max cs.C_locE cs.C_locr),
      le_max_left (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb]
  have hClocr_le : cs.C_locr ≤ cs.C_N := by
    change cs.C_locr ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    linarith only [le_max_right cs.C_locE cs.C_locr,
      le_max_right cs.C_hs (max cs.C_locE cs.C_locr),
      le_max_left (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb]
  have hCfb_le : cs.C_fb ≤ cs.C_N := by
    change cs.C_fb ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    linarith only [le_max_right (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb]
  have hsa_a2 : √a ≤ a ^ 2 := by
    have h1 : √a ≤ a := by
      calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
        _ = a := Real.sqrt_mul_self ha.le
    nlinarith only [h1, ha1]
  have hinv_eq_C' : C'.D.inv C'.N.z = Φ z := by change C.D.inv C.N.z = Φ z; rw [hNz, hΦeq]
  have hframe_eq_C' : frameOp C'.D.ha C'.N.z C'.good.ne_zero ν Pr.μ =
      frameOp ha z hΓ.ne_zero ν Pr.μ := by
    have : C'.N.z = z := hNz
    congr 1
  -- (burninterv4:local-E)
  have hlocE : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
        cs.C_N * a ^ 2 * ‖h‖ := by
    intro h x hx
    have hxI : x ∈ Icc C'.xc C'.B := by rw [hxc_eq, hB_eq]; exact hstrip_Icc x hx
    have hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) y‖ ≤
          Pr.SE.f y * ‖(h : ℝ → ℂ) y‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae h)] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hSE_nonneg y)]
    have hsE' : ∀ y, Pr.SE.f y ^ 2 ≤ 1 * (C'.N.μ - C'.D.V y) := fun y => by
      change Pr.SE.f y ^ 2 ≤ 1 * (C.N.μ - C.D.V y); rw [← C.hμμ]; exact hSE_pot y
    have hpair := cutRows_local_pair_bound C' ha400 hν1 hν2.le hPs1 hCstar zero_le_one
      hDν' hNP' hNc₀' hCtr' hε' hc2_C' hZ0' hZ_le_a hKW_nn hPstar hwin_C' hB2_C' hzhi_C'
      hPμ0.1 hPμ0.2 Pr.SE.meas hSE_nonneg hsE' hgs hxI
    dsimp only at hpair
    rw [hinv_eq_C', hframe_eq_C', Real.sqrt_one, mul_one] at hpair
    refine hpair.trans ?_
    have h1 : cs.C_locE * √a ≤ cs.C_N * a ^ 2 :=
      mul_le_mul hClocE_le hsa_a2 (Real.sqrt_nonneg _) hCN0.le
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  -- (burninterv4:local-r): split `Sr = s₁ + s₂`
  have hlocr : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
        cs.C_N * a ^ 2 * ‖h‖ := by
    intro h x hx
    have hxI : x ∈ Icc C'.xc C'.B := by rw [hxc_eq, hB_eq]; exact hstrip_Icc x hx
    have hx0 : 0 ≤ x := hx.1
    -- Split `Φ z (Sr h) = Φ z (s₁ h) + Φ z (s₂ h)` and `B_z (Φ z (Sr h)) = B_z (Φ z (s₁ h)) + B_z (Φ z (s₂ h))`
    have hΦ_add : Φ z ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h) =
        Φ z (s₁.op h) + Φ z (s₂.op h) := by rw [hSr_split h, map_add]
    have hmem1 : Φ z (s₁.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hmem2 : Φ z (s₂.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hmem12 : Φ z (s₁.op h) + Φ z (s₂.op h) ∈ formDomain ha :=
      add_mem_formDomain ha hmem1 hmem2
    have hBmem1 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hmem1).1
    have hBmem2 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hmem2).1
    have hBmem12 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h)) +
        frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h)) ∈ formDomain ha :=
      add_mem_formDomain ha hBmem1 hBmem2
    -- Part 1 (`s₁`): `CutRows` with `Λ = Λr ≤ 4 * (KW + 1) * a`
    have hgs1 : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖((s₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) y‖ ≤
          s₁.f y * ‖(h : ℝ → ℂ) y‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (s₁.op_ae h)] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs₁_nonneg y)]
    have hs1E' : ∀ y, s₁.f y ^ 2 ≤ Λr * (C'.N.μ - C'.D.V y) := fun y => by
      change s₁.f y ^ 2 ≤ Λr * (C.N.μ - C.D.V y)
      rw [hNμ, hDV y]
      have : Pr.μ - Pr.Vm.f y = Pr.E y := by show Pr.μ - (Pr.μ - Pr.E y) = _; ring
      rw [this]; exact hs₁_le_E y
    have hpart1 := cutRows_local_pair_bound C' ha400 hν1 hν2.le hPs1 hCstar hΛr0
      hDν' hNP' hNc₀' hCtr' hε' hc2_C' hZ0' hZ_le_a hKW_nn hPstar hwin_C' hB2_C' hzhi_C'
      hPμ0.1 hPμ0.2 s₁.meas hs₁_nonneg hs1E' hgs1 hxI
    rw [hinv_eq_C', hframe_eq_C'] at hpart1
    have hsqΛ : √Λr * √a ≤ 2 * √(cs.KW + 1) * a := by
      have h1 : Λr ≤ 4 * ((cs.KW + 1) * a) := by linarith only [hΛr4, hZ1a]
      have h2 : √Λr ≤ 2 * √(cs.KW + 1) * √a := by
        calc √Λr ≤ √(4 * (cs.KW + 1) * a) := Real.sqrt_le_sqrt (by linarith only [h1])
          _ = √4 * √(cs.KW + 1) * √a := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
          _ = 2 * √(cs.KW + 1) * √a := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc √Λr * √a ≤ (2 * √(cs.KW + 1) * √a) * √a := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = 2 * √(cs.KW + 1) * (√a * √a) := by ring
        _ = 2 * √(cs.KW + 1) * a := by rw [Real.mul_self_sqrt ha.le]
    have hpart1' : ‖ouRep ha (Φ z (s₁.op h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h))) x‖ ≤
        (2 * √(cs.KW + 1) * cs.C_locE) * a * ‖h‖ := by
      refine hpart1.trans ?_
      have hClocE0 : 0 ≤ cs.C_locE := by
        change 0 ≤ Real.exp 1 * Real.sqrt 2 * cs.C_K +
          (1 + 2 ^ 16 * 9) * Real.exp 1 * Real.sqrt 2 * cs.C_K +
          Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * Real.sqrt 2 *
            (16 * 29 * Real.sqrt (Real.sqrt Cstar))
        have hCK0 : 0 ≤ cs.C_K := by
          change 0 ≤ Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (cs.KW + 1) / ν) + 128) +
            (1 + Real.exp 768) * 128
          positivity
        positivity
      calc cs.C_locE * √Λr * √a * ‖h‖ = cs.C_locE * (√Λr * √a) * ‖h‖ := by ring
        _ ≤ cs.C_locE * (2 * √(cs.KW + 1) * a) * ‖h‖ := by gcongr
        _ = 2 * √(cs.KW + 1) * cs.C_locE * a * ‖h‖ := by ring
    -- Part 2 (`s₂`): global Agmon row + `SpecChain5.kOp_point_bound`!
    obtain ⟨_, _, _, _, hKrow, _⟩ := kOp_point_bound Pr ha ha1 hν1 hν2.le hPμ0.1 hPμ0.2 HΓ HΦ hΓ hzΓ hzΦ
    have hs2_norm : ‖s₂.op h‖ ≤ √(Ps ^ (-(28 : ℝ))) * ‖h‖ :=
      ((s₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right s₂.norm_op_le (norm_nonneg h))
    have hR34_le1 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by rw [← hNz]; linarith only [C.hR4225]) (by norm_num)
    have hGx_le : Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := by
      have hGB : Real.exp (a * x₂ ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := by
        have h1 := gauss_window_le ha400 hPs0 hPstar hc₀2 (abs_of_nonneg hZ0).le h3aZ
        have h2 : √(2 * Ps) = √2 * √Ps := Real.sqrt_mul (by norm_num) _
        rw [h2, ← mul_assoc] at h1
        have hssa1 : 1 ≤ √(√a) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ha1)
        exact h1.trans (div_le_self (by positivity) hssa1)
      have hx_le : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * x₂ ^ 2 / 4) := by
        apply Real.exp_le_exp.mpr
        have hsq : x ^ 2 ≤ x₂ ^ 2 := pow_le_pow_left₀ hx0 (by rw [← hB_eq]; exact hxI.2) 2
        nlinarith only [ha, hsq]
      exact hx_le.trans hGB
    have hPs_cancel : √Ps * √(Ps ^ (-(28 : ℝ))) ≤ 1 := by
      rw [← Real.sqrt_mul hPs0.le]
      have h1 : Ps * Ps ^ (-(28 : ℝ)) ≤ 1 := by
        have e : Ps * Ps ^ (-(28 : ℝ)) = Ps ^ (-(27 : ℝ)) := by
          calc Ps * Ps ^ (-(28 : ℝ)) = Ps ^ (1 : ℝ) * Ps ^ (-(28 : ℝ)) := by rw [Real.rpow_one]
            _ = Ps ^ ((1 : ℝ) + -(28 : ℝ)) := (Real.rpow_add hPs0 _ _).symm
            _ = Ps ^ (-(27 : ℝ)) := by norm_num
        rw [e]; exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      calc √(Ps * Ps ^ (-(28 : ℝ))) ≤ √1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    have hΦs2_conj : ‖conjRep ha (Φ z (s₂.op h)) x‖ ≤ 64 * ‖s₂.op h‖ := by
      rw [hΦeq]
      obtain ⟨hk4, hrep, -, -⟩ := ScalarData.row_spec hDgood hx0
      rw [hrep (s₂.op h)]
      have hk64 : ‖C.D.row z x‖ ≤ 64 := by
        have h4 : ‖C.D.row z x‖ ^ 4 ≤ 64 ^ 4 := by
          refine hk4.trans ?_
          have h1 : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ (by rw [← hNz]; linarith only [C.hR4225])
          calc (2 : ℝ) ^ 24 / ‖z‖ ^ 3 ≤ 2 ^ 24 / 1 :=
                div_le_div_of_nonneg_left (by norm_num) one_pos h1
            _ = 64 ^ 4 := by norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk64 (norm_nonneg _))
    have hBs2_conj : ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x‖ ≤
        128 * ‖s₂.op h‖ := by
      rw [← hframe_eq (s₂.op h)]
      have h1 := (hKrow (s₂.op h)).2 x hx0
      refine h1.trans ?_
      have : 128 * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 128 := by linarith only [hR34_le1]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have hpart2 : ‖ouRep ha (Φ z (s₂.op h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x‖ ≤
        192 * Real.exp 1 * √2 * ‖h‖ := by
      rw [norm_ouRep_eq_conj ha, norm_ouRep_eq_conj ha, ← mul_add]
      have hsum : ‖conjRep ha (Φ z (s₂.op h)) x‖ +
          ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x‖ ≤
          192 * (√(Ps ^ (-(28 : ℝ))) * ‖h‖) := by linarith only [hΦs2_conj, hBs2_conj, hs2_norm]
      calc Real.exp (a * x ^ 2 / 4) *
            (‖conjRep ha (Φ z (s₂.op h)) x‖ +
              ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x‖)
          ≤ (Real.exp 1 * √2 * √Ps) * (192 * (√(Ps ^ (-(28 : ℝ))) * ‖h‖)) :=
            mul_le_mul hGx_le hsum (by positivity) (by positivity)
        _ = 192 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(28 : ℝ)))) * ‖h‖ := by ring
        _ ≤ 192 * Real.exp 1 * √2 * 1 * ‖h‖ := by gcongr
        _ = 192 * Real.exp 1 * √2 * ‖h‖ := by ring
    -- Combine `s₁` + `s₂`
    change ‖ouRep ha (Φ z ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤ _
    rw [hΦ_add, map_add, ouRep_add_of_mem ha hmem1 hmem2 hmem12 hx0,
      ouRep_add_of_mem ha hBmem1 hBmem2 hBmem12 hx0]
    have htri1 := norm_add_le (ouRep ha (Φ z (s₁.op h)) x) (ouRep ha (Φ z (s₂.op h)) x)
    have htri2 := norm_add_le (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h))) x)
      (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x)
    have ha_a2 : a ≤ a ^ 2 := by nlinarith only [ha1]
    calc ‖ouRep ha (Φ z (s₁.op h)) x + ouRep ha (Φ z (s₂.op h)) x‖ +
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h))) x +
            ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₂.op h))) x‖
        ≤ (2 * √(cs.KW + 1) * cs.C_locE) * a * ‖h‖ + 192 * Real.exp 1 * √2 * ‖h‖ := by
          linarith only [htri1, htri2, hpart1', hpart2]
      _ ≤ (2 * √(cs.KW + 1) * cs.C_locE) * a * ‖h‖ + 192 * Real.exp 1 * √2 * a * ‖h‖ := by
          have hbase : 0 ≤ 192 * Real.exp 1 * √2 * ‖h‖ := by positivity
          nlinarith only [hbase, ha1]
      _ = cs.C_locr * a * ‖h‖ := by change _ = (2 * √(cs.KW + 1) * cs.C_locE + 192 * Real.exp 1 * √2) * a * ‖h‖; ring
      _ ≤ cs.C_N * a ^ 2 * ‖h‖ := by
          have hClocr0 : 0 ≤ cs.C_locr := by
            change 0 ≤ 2 * √(cs.KW + 1) * cs.C_locE + 192 * Real.exp 1 * √2
            have hCK0 : 0 ≤ cs.C_K := by
              change 0 ≤ Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (cs.KW + 1) / ν) + 128) +
                (1 + Real.exp 768) * 128
              positivity
            have hCE0 : 0 ≤ cs.C_locE := by
              change 0 ≤ Real.exp 1 * Real.sqrt 2 * cs.C_K +
                (1 + 2 ^ 16 * 9) * Real.exp 1 * Real.sqrt 2 * cs.C_K +
                Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * Real.exp 1 * Real.sqrt 2 *
                  (16 * 29 * Real.sqrt (Real.sqrt Cstar))
              positivity
            positivity
          have h1 : cs.C_locr * a ≤ cs.C_N * a ^ 2 := mul_le_mul hClocr_le ha_a2 ha.le hCN0.le
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  -- (burninterv4:feedback) via `CutRows.feedback`
  have hfb_op : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((frameOp ha z hΓ.ne_zero ν Pr.μ).comp
        ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))))‖ ≤
      cs.C_N * a ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    change ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
      (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)))‖ ≤ _
    have hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) y‖ ≤
          Pr.SE.f y * ‖(h : ℝ → ℂ) y‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae h)] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hSE_nonneg y)]
    have hsE' : ∀ y, Pr.SE.f y ^ 2 ≤ 1 * (C'.N.μ - C'.D.V y) := fun y => by
      change Pr.SE.f y ^ 2 ≤ 1 * (C.N.μ - C.D.V y); rw [← C.hμμ]; exact hSE_pot y
    have hrm : Measurable (fun x => ν⁻¹ * Pr.F x) := measurable_const.mul Pr.hF
    have hr0 : ∀ x, 0 ≤ ν⁻¹ * Pr.F x := fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)
    have hrc : ∀ x ∈ Ioo 0 C'.xc, ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx =>
      hcoldF x hx.1.le (by rw [← hxc_eq]; exact hx.2)
    have hrh : ∀ x, C'.B < x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx =>
      hhotF x (by rw [← hB_eq]; exact hx.le)
    have hrJ_sub : Icc C'.xc C'.B ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le C'.xc_pos hx.1
    have hrJ : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Icc C'.xc C'.B) := hFi.mono_set hrJ_sub
    have hρJ : ∫ x in Icc C'.xc C'.B, ν⁻¹ * Pr.F x ≤ 3 * Ps :=
      (setIntegral_mono_set hFi (ae_of_all _ hr0) (Eventually.of_forall hrJ_sub)).trans hFm
    have hfb := (C'.feedback Pr.SE.meas hSE_nonneg zero_le_one hsE' hgs hν1 hν2.le hPμ0.1 hPμ0.2
      hrm hr0 hrc hrh hrJ hρJ).2
    rw [hinv_eq_C', hframe_eq_C'] at hfb
    -- Relate LHS integral to `‖Sr (B_z (Φ_z (SE h)))‖ ^ 2`
    have hBY_dom : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz
        (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1
    have hnorm_eq : ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)))‖ ^ 2 =
        ∫ x in Ioi 0, (ν⁻¹ * Pr.F x) * (ouW a x *
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ^ 2) := by
      rw [show (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) _ =
          mulOp Sr.f Sr.meas Sr.K0 Sr.bound _ from rfl,
        norm_sq_mulOp_ouRep ha Sr.meas Sr.K0 Sr.bound hBY_dom, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [hSr_sq x]; ring
    rw [← hnorm_eq] at hfb
    -- Bound `C'.betaJ 1 ν ≤ A_fb * √a / √Ps`
    let A_fb := (1 + 2 ^ 16 * 9 * Real.exp 1) * cs.C_K +
      Real.sqrt (3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * Real.sqrt (Real.sqrt Cstar)
    have hAfb0 : 0 ≤ A_fb := by
      have hCK0 : 0 ≤ cs.C_K := by
        change 0 ≤ Real.exp 768 * (Real.sqrt (72 * Real.exp 2 * 1606 * (cs.KW + 1) / ν) + 128) +
          (1 + Real.exp 768) * 128
        positivity
      positivity
    have hbetaJ : C'.betaJ 1 ν ≤ A_fb * √a / √Ps := by
      unfold CutRows.betaJ
      have hK1 := cutRows_Krow_bound C' ha1 hν0 hPs1 zero_le_one hDν' hNP' hCtr' hε' hZ0'
        hZ_le_a hKW_nn
      dsimp only at hK1
      rw [Real.sqrt_one, mul_one] at hK1
      have hexp1 : Real.exp (a * (C'.B ^ 2 - C'.xc ^ 2) / 4) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        have hdiff : C'.B - C'.xc = 2 * Z / Ps := by
          rw [hB_eq, hxc_eq]; show (1 + (Z - innerC0) / Ps) - (1 + (-Z - innerC0) / Ps) = _; ring
        have hsum : C'.B + C'.xc ≤ 3 := by
          have := C'.xc_le_one; linarith only [this, hB2_C']
        have hfact : a * (C'.B ^ 2 - C'.xc ^ 2) / 4 = (C'.B + C'.xc) * (2 * a * Z / Ps) / 4 := by
          have : C'.B ^ 2 - C'.xc ^ 2 = (C'.B + C'.xc) * (C'.B - C'.xc) := by ring
          rw [this, hdiff]; ring
        rw [hfact]
        have h2aZ' : 2 * a * Z / Ps ≤ 1 := by rw [div_le_one hPs0]; exact h2aZ
        have hBC0 : 0 ≤ C'.B + C'.xc := by linarith only [C'.xc_pos, C'.B_pos]
        have h2aZ0 : 0 ≤ 2 * a * Z / Ps := by positivity
        nlinarith only [hsum, h2aZ', hBC0, h2aZ0]
      have hB1 : (1 + C'.B) ^ 2 ≤ 9 := by have := C'.B_pos; nlinarith only [this, hB2_C']
      have hB6 : (1 + C'.B) ^ (2 + 4) ≤ 3 ^ 6 :=
        pow_le_pow_left₀ (by linarith only [C'.B_pos]) (by linarith only [hB2_C']) 6
      have hssz : √(√‖C'.N.z‖) ≤ √(√Cstar) * √Ps := by
        have h1 : √‖C'.N.z‖ ≤ √Cstar * Ps := by
          calc √‖C'.N.z‖ ≤ √(Cstar * Ps ^ 2) := Real.sqrt_le_sqrt hzhi_C'
            _ = √Cstar * Ps := by rw [Real.sqrt_mul hCstar.le, Real.sqrt_sq hPs0.le]
        calc √(√‖C'.N.z‖) ≤ √(√Cstar * Ps) := Real.sqrt_le_sqrt h1
          _ = √(√Cstar) * √Ps := Real.sqrt_mul (Real.sqrt_nonneg _) _
      have hc_inv : 1 / C'.c ≤ 29 := by
        rw [div_le_iff₀ C'.hc0]
        have hc0 := C'.hc0
        have hsq : 1 ^ 2 ≤ (29 * C'.c) ^ 2 := by rw [mul_pow, hc2_C']; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      have hT12 : ν * C'.Krow 1 + 2 ^ 16 * (1 + C'.B) ^ 2 *
            Real.exp (a * (C'.B ^ 2 - C'.xc ^ 2) / 4) * C'.Krow 1 ≤
          (1 + 2 ^ 16 * 9 * Real.exp 1) * cs.C_K * √a / √Ps := by
        have hK0 : 0 ≤ C'.Krow 1 := C'.Krow_nonneg 1
        have h1 : ν * C'.Krow 1 ≤ 1 * C'.Krow 1 := by nlinarith only [hν2, hK0]
        have h2 : 2 ^ 16 * (1 + C'.B) ^ 2 * Real.exp (a * (C'.B ^ 2 - C'.xc ^ 2) / 4) * C'.Krow 1 ≤
            2 ^ 16 * 9 * Real.exp 1 * C'.Krow 1 := by gcongr
        have h3 : (1 + 2 ^ 16 * 9 * Real.exp 1) * C'.Krow 1 ≤
            (1 + 2 ^ 16 * 9 * Real.exp 1) * (cs.C_K * √a / √Ps) :=
          mul_le_mul_of_nonneg_left hK1 (by positivity)
        have h4 : ν * C'.Krow 1 + 2 ^ 16 * (1 + C'.B) ^ 2 *
            Real.exp (a * (C'.B ^ 2 - C'.xc ^ 2) / 4) * C'.Krow 1 ≤
            (1 + 2 ^ 16 * 9 * Real.exp 1) * C'.Krow 1 := by linarith only [h1, h2]
        exact h4.trans (h3.trans (le_of_eq (by ring)))
      have hT3 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + C'.B) ^ (2 + 4) * √‖C'.N.z‖) *
            (16 * √1 / (C'.c * C'.N.P)) ≤
          √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) * √a / √Ps := by
        have hBpos := C'.B_pos
        rw [Real.sqrt_one, mul_one, hNP', Real.sqrt_mul (by positivity)]
        have h1 : √(3 * 2 ^ 16 * (2 + 4)! * (1 + C'.B) ^ (2 + 4)) ≤
            √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) := Real.sqrt_le_sqrt (by gcongr)
        have h2 : 16 / (C'.c * Ps) ≤ 16 * 29 / Ps := by
          have e : 16 / (C'.c * Ps) = 16 * (1 / C'.c) / Ps := by ring
          rw [e]; gcongr
        have hsa1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
        calc √(3 * 2 ^ 16 * (2 + 4)! * (1 + C'.B) ^ (2 + 4)) * √(√‖C'.N.z‖) * (16 / (C'.c * Ps))
            ≤ (√(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (√(√Cstar) * √Ps)) * (16 * 29 / Ps) := by gcongr
          _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) * (√Ps / Ps) := by ring
          _ = √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) / √Ps := by
              have : √Ps / Ps = 1 / √Ps := by
                rw [div_eq_div_iff hPs0.ne' (Real.sqrt_pos.mpr hPs0).ne', one_mul,
                  Real.mul_self_sqrt hPs0.le]
              rw [this]; ring
          _ ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) * √a / √Ps := by
              apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
              have hbase : 0 ≤ √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) := by
                positivity
              have hmul := mul_le_mul_of_nonneg_left hsa1 hbase
              rwa [mul_one] at hmul
      calc _ ≤ (1 + 2 ^ 16 * 9 * Real.exp 1) * cs.C_K * √a / √Ps +
            √(3 * 2 ^ 16 * (6 : ℕ)! * 3 ^ 6) * (16 * 29) * √(√Cstar) * √a / √Ps := add_le_add hT12 hT3
        _ = A_fb * √a / √Ps := by dsimp only [A_fb]; ring
    have hsq_fb : ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)))‖ ^ 2 ≤ (cs.C_N * a ^ 2 * ‖h‖) ^ 2 := by
      have h1 : 3 * Ps * (C'.betaJ 1 ν * ‖h‖) ^ 2 ≤ 3 * A_fb ^ 2 * a * ‖h‖ ^ 2 := by
        have hbj0 : 0 ≤ C'.betaJ 1 ν := by
          unfold CutRows.betaJ
          have := C'.Krow_nonneg 1; have := C'.hc0; have := C'.N.hP; have := C'.B_pos; positivity
        have hbj2 : (C'.betaJ 1 ν * ‖h‖) ^ 2 ≤ (A_fb * √a / √Ps * ‖h‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hbj0 (norm_nonneg h))
            (mul_le_mul_of_nonneg_right hbetaJ (norm_nonneg h)) 2
        calc 3 * Ps * (C'.betaJ 1 ν * ‖h‖) ^ 2
            ≤ 3 * Ps * (A_fb * √a / √Ps * ‖h‖) ^ 2 := mul_le_mul_of_nonneg_left hbj2 (by positivity)
          _ = 3 * A_fb ^ 2 * a * ‖h‖ ^ 2 := by
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hPs0.le]
              field_simp
      have h2 : (Ps ^ (-(28 : ℝ)) + Ps ^ (-(28 : ℝ))) * (49 / 4 * (256 * 1 * ‖h‖ ^ 2 / ‖C'.N.z‖)) ≤
          2 * 49 * 64 * a * ‖h‖ ^ 2 := by
        have hP28 : Ps ^ (-(28 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
        have hz1 : 1 ≤ ‖C'.N.z‖ := by change 1 ≤ ‖C.N.z‖; linarith only [C.hR4225]
        have hdiv : 256 * 1 * ‖h‖ ^ 2 / ‖C'.N.z‖ ≤ 256 * ‖h‖ ^ 2 := by
          rw [mul_one]; exact div_le_self (by positivity) hz1
        have hstep : (Ps ^ (-(28 : ℝ)) + Ps ^ (-(28 : ℝ))) * (49 / 4 * (256 * 1 * ‖h‖ ^ 2 / ‖C'.N.z‖)) ≤
            2 * (49 / 4 * (256 * ‖h‖ ^ 2)) := by
          have : 0 ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
          gcongr; linarith only [hP28]
        have hstep2 : 2 * (49 / 4 * (256 * ‖h‖ ^ 2)) = 2 * 49 * 64 * ‖h‖ ^ 2 := by ring
        nlinarith only [hstep, hstep2, ha1, sq_nonneg ‖h‖]
      have h3 : (3 * A_fb ^ 2 + 2 * 49 * 64) * a ≤ (cs.C_N * a ^ 2) ^ 2 := by
        have hCfb2 : 3 * A_fb ^ 2 + 2 * 49 * 64 = cs.C_fb ^ 2 := by
          change _ = Real.sqrt (3 * A_fb ^ 2 + 2 * 49 * 64) ^ 2
          rw [Real.sq_sqrt (by positivity)]
        rw [hCfb2, mul_pow]
        have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        have ha4 : a ≤ (a ^ 2) ^ 2 := by nlinarith only [ha1, ha2]
        have hC2 : cs.C_fb ^ 2 ≤ cs.C_N ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCfb_le 2
        exact mul_le_mul hC2 ha4 ha.le (sq_nonneg _)
      calc ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)))‖ ^ 2
          ≤ 3 * A_fb ^ 2 * a * ‖h‖ ^ 2 + 2 * 49 * 64 * a * ‖h‖ ^ 2 := hfb.trans (add_le_add h1 h2)
        _ = (3 * A_fb ^ 2 + 2 * 49 * 64) * a * ‖h‖ ^ 2 := by ring
        _ ≤ (cs.C_N * a ^ 2) ^ 2 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = (cs.C_N * a ^ 2 * ‖h‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq_fb
  dsimp only
  exact ⟨hΓ, hzΓ, hzΦ, hframe_norm, hframe_eq, hΦE_op, hEΦE_op,
    ⟨hHS_A, hHS_Ab'⟩, ⟨hHS_B, hHS_Bb'⟩, hlocE, hlocr, hfb_op⟩

end BurnInterScalarFamily

end ThermoBlowup.BurnRows

