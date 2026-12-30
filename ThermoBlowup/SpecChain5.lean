/-
Copyright (c) 2026. All rights reserved.

# Theorem `interresv4:theorem`, part 1: frame energy, rows, cold ratio, and localized column

Builds the operator-level ingredients of **Theorem `interresv4:theorem`** (paper lines 8091–8233)
on the entire intermediate region `Re z ≥ -(a/4)`, `M a ≤ |z| ≤ P² / a¹²`:

* **Free frame identity and Hermite form energy** (`frameOp_eq_kOp`, `frameOp_formNormSq_le`,
  `kOp_point_bound`, `row_norm_of_point`, `total_reaction_mass_le`): proves `𝒦_z = B_z Φ_z` on
  `(thermalData ha).Good z`, `formNormSq ha (B_z u) ≤ (25/2) formNormSq ha u` via the lowering
  Hermite action (`SectorFrame.frameOp_hermite_zero/succ`), `‖conjRep ha (𝒦_z g) x‖ ≤ 128 R⁻³/⁴ ‖g‖`,
  and the reaction-weighted row bounds (`interresv4:row`) `ρ_Γ ≤ 128 √P R⁻³/⁴`,
  `ρ_K ≤ 256 √P R⁻³/⁴` (using `∫_{Ioi 0} ν⁻¹ F ≤ 3 P`);
* **Universal cold ratio and 3-interval column bound** (`cold_ratio_inter`,
  `cold_L2_of_wronskian`, `hot_L2_of_far_gauge`, `column_strip_of_fW`, `inter_column_full`):
  proves `interresv4:coldratio` directly from `TransitionRiccati.transition_logDeriv_bounds` on
  `Re z ≥ -a`, `576 a ≤ |z|`, pairs it with `CutIdent4.cold_wronskian` on `[0, x_c]` and
  `TransRedW1.far_norm_gauge_wide` + `CPHot.mills_tail` on `[x_Z, ∞)` to bound `‖Φ_z √r‖` via
  `sup_{[-Z, Z]} |fW|`;
* **Transition and sector column bounds** (`trans_column_bound`, `sector_column_bound`):
  specializes the 3-interval column bound to both `TransBlockHypW` (range `M a ≤ |z| ≤ A_sec a²`)
  and `SectorBlockHyp` (range `A_sec a² ≤ |z| ≤ P² / a¹²`), establishing `interresv4:column`.
-/
import ThermoBlowup.SpecChain4
import ThermoBlowup.CPColumnFull
import ThermoBlowup.CPResolvent
import ThermoBlowup.InnerFinite

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Section 1: Free frame identity, Hermite form energy, and global row bounds -/

section FrameEnergyRow

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Hermite representation of the thermal resolvent `(thermalData ha).inv z` on `Good z`. -/
lemma repr_thermal_inv (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (g : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr ((thermalData ha).inv z g) : ℕ → ℂ) n =
      resCoeff a z n * ((hermiteBasis ha).repr g : ℕ → ℂ) n := by
  let u : ouDomain ha := ⟨(thermalData ha).inv z g, ScalarData.inv_mem h g⟩
  have heq : z • (u : 𝓗) - ouGen ha u = g := by
    have h1 := ScalarData.inv_eq h g
    rwa [thermal_op ha u] at h1
  have hrep := congrArg (fun v : 𝓗 => ((hermiteBasis ha).repr v : ℕ → ℂ) n) heq
  rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, repr_ouGen ha u n] at hrep
  have hmul := sector_resCoeff_mul ha.le h.1 h.ne_zero n
  have h1 : (z + 2 * (a : ℂ) * (n : ℂ)) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n =
      ((hermiteBasis ha).repr g : ℕ → ℂ) n := by
    linear_combination hrep
  calc ((hermiteBasis ha).repr ((thermalData ha).inv z g) : ℕ → ℂ) n
      = 1 * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n := (one_mul _).symm
    _ = (resCoeff a z n * (z + 2 * (a : ℂ) * (n : ℂ))) *
          ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n := by
        rw [mul_comm (resCoeff a z n), hmul]
    _ = resCoeff a z n * ((z + 2 * (a : ℂ) * (n : ℂ)) *
          ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n) := by ring
    _ = resCoeff a z n * ((hermiteBasis ha).repr g : ℕ → ℂ) n := by rw [h1]

/-- Hermite coefficients of the free frame `frameOp ha z h.ne_zero ν μ` on `Good z`:
`(B_z u)_n = (1 - μ/(z + 2an)) u_n + (1 - ν)a dilShift(n) u_{n+1}`. -/
lemma repr_frameOp (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμz : 3 * μ ≤ ‖z‖) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (frameOp ha z h.ne_zero ν μ u) : ℕ → ℂ) n =
      (1 - μ * resCoeff a z n) * ((hermiteBasis ha).repr u : ℕ → ℂ) n +
        (((1 - ν) * a : ℝ) : ℂ) * dilShift a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) (n + 1) := by
  have hz := h.1
  have hz0 := h.ne_zero
  have h2a : 2 * a ≤ ‖z‖ := by have := h.2; linarith
  set T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    lpDiag (fun m => 1 - μ * resCoeff a z m) 2 (by norm_num) (diag_le ha.le hz hz0 hμ0 hμz) +
      (lpDiag (fun m => (((1 - ν) * a : ℝ) : ℂ) * dilShift a z m) (3 / 2) (by norm_num)
        (shift_le ha.le hz hz0 h2a hν1 hν2)).comp lpShift with hTd
  have heq : frameOp ha z hz0 ν μ = hermOp ha T := by
    have hdense : Dense ((Submodule.span ℂ (Set.range (hermiteBasis ha)) : Submodule ℂ 𝓗) :
        Set 𝓗) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (hermiteBasis ha).dense_span
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨m, rfl⟩
    rw [hermOp_basis]
    rcases m with _ | m
    · rw [frameOp_hermite_zero ha h, hTd, add_apply,
        ContinuousLinearMap.comp_apply, lpShift_single_zero, ContinuousLinearMap.map_zero,
        add_zero, lpDiag_single, LinearIsometryEquiv.map_smul, HilbertBasis.repr_symm_single]
    · rw [frameOp_hermite_succ ha h, hTd, add_apply,
        ContinuousLinearMap.comp_apply, lpShift_single_succ, lpDiag_single, lpDiag_single,
        LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
        HilbertBasis.repr_symm_single, HilbertBasis.repr_symm_single]
  rw [heq, repr_hermOp, hTd, add_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_add, Pi.add_apply]
  rfl

/-- **Exact frame identity on the sector**: `Γ_z (g - E Φ_z g) = B_z (Φ_z g)`. -/
theorem frameOp_eq_kOp (Pr : CoupledProfile) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hΓ : (thermalData ha).Good z)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hμ0 : 0 ≤ Pr.μ) (hμz : 3 * Pr.μ ≤ ‖z‖) (g : 𝓗) :
    Γ z (g - Pr.ME.op (Φ z g)) = frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g) := by
  have hΓeq : Γ z = (thermalData ha).inv z := by
    have hinv_eq : ∀ f : 𝓗, Γ z f = (thermalData ha).inv z f := fun f => by
      let u1 : ouDomain ha := ⟨Γ z f, HΓ.mem z hzΓ f⟩
      let u2 : ouDomain ha := ⟨(thermalData ha).inv z f, ScalarData.inv_mem hΓ f⟩
      have h1 : z • (u1 : 𝓗) - ouGen ha u1 = f := HΓ.right z hzΓ f
      have h2 : z • (u2 : 𝓗) - ouGen ha u2 = f := by
        have := ScalarData.inv_eq hΓ f; rwa [thermal_op ha u2] at this
      have hsub : z • ((u1 - u2 : ouDomain ha) : 𝓗) -
          commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
            (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
            (thermalData ha).hK (u1 - u2) = 0 := by
        rw [thermal_op ha (u1 - u2), Submodule.coe_sub,
          show ouGen ha (u1 - u2) = ouGen ha u1 - ouGen ha u2 from map_sub (ouGenLin ha) u1 u2,
          smul_sub]
        calc (z • (u1 : 𝓗) - z • (u2 : 𝓗)) - (ouGen ha u1 - ouGen ha u2)
            = (z • (u1 : 𝓗) - ouGen ha u1) - (z • (u2 : 𝓗) - ouGen ha u2) := by abel
          _ = 0 := by rw [h1, h2, sub_self]
      exact sub_eq_zero.mp (ScalarData.inj hΓ (u1 - u2) hsub)
    exact ContinuousLinearMap.ext hinv_eq
  rw [hΓeq]
  apply (hermiteBasis ha).repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [repr_thermal_inv ha hΓ, repr_frameOp ha hΓ hν1 hν2 hμ0 hμz]
  let u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
  have huG : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g :=
    HΦ.right z hzΦ g
  have hME_add : mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗) + Pr.ME.op (u : 𝓗) =
      (Pr.μ : ℂ) • (u : 𝓗) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗))
        (Pr.ME.op (u : 𝓗)),
      Lp.coeFn_smul (Pr.μ : ℂ) (u : 𝓗),
      mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗),
      mulOp_ae Pr.ME.f Pr.ME.meas Pr.ME.K0 Pr.ME.bound (u : 𝓗)] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    change ((Pr.Vm.f x : ℂ) * (u : 𝓗) x) +
      ((mulOp Pr.ME.f Pr.ME.meas Pr.ME.K0 Pr.ME.bound (u : 𝓗) : ℝ → ℂ) x) = _
    rw [h4]
    show ((Pr.μ - Pr.E x : ℝ) : ℂ) * (u : 𝓗) x + ((Pr.E x : ℝ) : ℂ) * (u : 𝓗) x = _
    push_cast; ring
  have hrep_ME : ((hermiteBasis ha).repr (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗)) :
        ℕ → ℂ) n +
      ((hermiteBasis ha).repr (Pr.ME.op (u : 𝓗)) : ℕ → ℂ) n =
      (Pr.μ : ℂ) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n := by
    have := congrArg (fun v : 𝓗 => ((hermiteBasis ha).repr v : ℕ → ℂ) n) hME_add
    rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have hrep_g := congrArg (fun v : 𝓗 => ((hermiteBasis ha).repr v : ℕ → ℂ) n) huG
  rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    repr_commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u n] at hrep_g
  have hg_sub : ((hermiteBasis ha).repr (g - Pr.ME.op (u : 𝓗)) : ℕ → ℂ) n =
      (z + 2 * (a : ℂ) * (n : ℂ) - (Pr.μ : ℂ)) * ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n +
        (((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) *
          ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1) := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    push_cast at hrep_g ⊢
    linear_combination -hrep_g - hrep_ME
  rw [show Φ z g = (u : 𝓗) from rfl, hg_sub]
  have hmul := sector_resCoeff_mul ha.le hΓ.1 hΓ.ne_zero n
  unfold dilShift
  push_cast at hmul ⊢
  linear_combination ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n * hmul

/-- **Hermite form-domain energy bound for `B_z`** on the entire sector `(thermalData ha).Good z`:
`B_z u ∈ formDomain ha` and `formNormSq ha (B_z u) ≤ (25/2) formNormSq ha u`. -/
theorem frameOp_formNormSq_le (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμz : 3 * μ ≤ ‖z‖)
    {u : 𝓗} (hu : u ∈ formDomain ha) :
    frameOp ha z h.ne_zero ν μ u ∈ formDomain ha ∧
      formNormSq ha (frameOp ha z h.ne_zero ν μ u) ≤ 25 / 2 * formNormSq ha u := by
  have hz := h.1
  have hz0 := h.ne_zero
  have h2a : 2 * a ≤ ‖z‖ := by have := h.2; linarith
  set c : ℕ → ℂ := fun n => ((hermiteBasis ha).repr u : ℕ → ℂ) n with hcd
  set w := frameOp ha z hz0 ν μ u with hwd
  set cw : ℕ → ℂ := fun n => ((hermiteBasis ha).repr w : ℕ → ℂ) n with hcwd
  have hpt : ∀ n : ℕ, 2 * a * (n : ℝ) * ‖cw n‖ ^ 2 ≤
      8 * (2 * a * (n : ℝ) * ‖c n‖ ^ 2) + 9 / 2 * (2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) := by
    intro n
    have hrep := repr_frameOp ha h hν1 hν2 hμ0 hμz u n
    have hd := diag_le ha.le hz hz0 hμ0 hμz n
    have hs := shift_le ha.le hz hz0 h2a hν1 hν2 n
    have hnorm : ‖cw n‖ ≤ 2 * ‖c n‖ + 3 / 2 * ‖c (n + 1)‖ := by
      show ‖((hermiteBasis ha).repr (frameOp ha z h.ne_zero ν μ u) : ℕ → ℂ) n‖ ≤ _
      rw [hrep]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have hsq : ‖cw n‖ ^ 2 ≤ 8 * ‖c n‖ ^ 2 + 9 / 2 * ‖c (n + 1)‖ ^ 2 := by
      have h1 : ‖cw n‖ ^ 2 ≤ (2 * ‖c n‖ + 3 / 2 * ‖c (n + 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (2 * ‖c n‖ - 3 / 2 * ‖c (n + 1)‖)]
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2an : 0 ≤ 2 * a * (n : ℝ) := by have := ha.le; positivity
    have hshift : 2 * a * (n : ℝ) * ‖c (n + 1)‖ ^ 2 ≤
        2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by positivity)) (sq_nonneg _)
    calc 2 * a * (n : ℝ) * ‖cw n‖ ^ 2
        ≤ 2 * a * (n : ℝ) * (8 * ‖c n‖ ^ 2 + 9 / 2 * ‖c (n + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq h2an
      _ = 8 * (2 * a * (n : ℝ) * ‖c n‖ ^ 2) + 9 / 2 * (2 * a * (n : ℝ) * ‖c (n + 1)‖ ^ 2) := by
          ring
      _ ≤ 8 * (2 * a * (n : ℝ) * ‖c n‖ ^ 2) +
            9 / 2 * (2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) := by linarith
  have hsum_u : Summable (fun n : ℕ => 2 * a * (n : ℝ) * ‖c n‖ ^ 2) := hu
  have hsum_shift : Summable (fun n : ℕ => 2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) :=
    hsum_u.comp_injective Nat.succ_injective
  have hsum_rhs : Summable (fun n : ℕ => 8 * (2 * a * (n : ℝ) * ‖c n‖ ^ 2) +
      9 / 2 * (2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2)) :=
    (hsum_u.mul_left 8).add (hsum_shift.mul_left (9 / 2))
  have hsum_w : Summable (fun n : ℕ => 2 * a * (n : ℝ) * ‖cw n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n => by have := ha.le; positivity) hpt hsum_rhs
  refine ⟨hsum_w, ?_⟩
  have htsum_shift : (∑' n : ℕ, 2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) ≤ formNormSq ha u := by
    have hsplit := hsum_u.tsum_eq_zero_add
    have h0 : 2 * a * ((0 : ℕ) : ℝ) * ‖c 0‖ ^ 2 = 0 := by simp
    show (∑' n : ℕ, 2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) ≤
      ∑' n : ℕ, 2 * a * (n : ℝ) * ‖c n‖ ^ 2
    rw [hsplit, h0, zero_add]
  calc formNormSq ha w
      = ∑' n : ℕ, 2 * a * (n : ℝ) * ‖cw n‖ ^ 2 := rfl
    _ ≤ ∑' n : ℕ, (8 * (2 * a * (n : ℝ) * ‖c n‖ ^ 2) +
          9 / 2 * (2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2)) :=
        hsum_w.tsum_le_tsum hpt hsum_rhs
    _ = 8 * formNormSq ha u +
          9 / 2 * (∑' n : ℕ, 2 * a * ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2) := by
        rw [Summable.tsum_add (hsum_u.mul_left 8) (hsum_shift.mul_left (9 / 2)),
          tsum_mul_left, tsum_mul_left]; rfl
    _ ≤ 8 * formNormSq ha u + 9 / 2 * formNormSq ha u := by linarith
    _ = 25 / 2 * formNormSq ha u := by ring

lemma rpow_neg_three_fourths_pow_four {R : ℝ} (hR : 0 < R) :
    (R ^ (-(3 / 4 : ℝ))) ^ 4 = 1 / R ^ 3 := by
  rw [← Real.rpow_natCast (R ^ (-(3 / 4 : ℝ))) 4, ← Real.rpow_mul hR.le]
  have e : -(3 / 4 : ℝ) * (4 : ℕ) = (-3 : ℝ) := by norm_num
  rw [e, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast,
    one_div]

/-- **Global scalar and frame pointwise bounds on the entire sector** `(thermalData ha).Good z`:
* `‖Φ_z‖ ≤ 16/R`, `‖Γ_z‖ ≤ 16/R`, `‖𝒦_z g‖ ≤ (56/R)‖g‖`;
* `‖conjRep (Γ_z g) x‖ ≤ 64 R⁻³/⁴ ‖g‖`, `‖conjRep (𝒦_z g) x‖ ≤ 128 R⁻³/⁴ ‖g‖`;
* `Φ_z* g ∈ formDomain ha` and `‖conjRep (Φ_z* g) y‖ ≤ 64 R⁻³/⁴ ‖g‖`. -/
theorem kOp_point_bound (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hΓ : (thermalData ha).Good z)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) :
    let R := ‖z‖
    ‖Φ z‖ ≤ 16 / R ∧
    ‖Γ z‖ ≤ 16 / R ∧
    (∀ g, ‖Γ z (g - Pr.ME.op (Φ z g))‖ ≤ 56 / R * ‖g‖) ∧
    (∀ g, Γ z g ∈ formDomain ha ∧
      ∀ x, 0 ≤ x → ‖conjRep ha (Γ z g) x‖ ≤ 64 * R ^ (-(3 / 4 : ℝ)) * ‖g‖) ∧
    (∀ g, Γ z (g - Pr.ME.op (Φ z g)) ∈ formDomain ha ∧
      ∀ x, 0 ≤ x → ‖conjRep ha (Γ z (g - Pr.ME.op (Φ z g))) x‖ ≤
        128 * R ^ (-(3 / 4 : ℝ)) * ‖g‖) ∧
    (∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤
        64 * R ^ (-(3 / 4 : ℝ)) * ‖g‖) := by
  intro R
  have hRpos : 0 < R := hΓ.pos
  have hRa : 10 * a ≤ R := hΓ.2
  have hμa : Pr.μ ≤ a := by linarith
  have hμz : 3 * Pr.μ ≤ R := by linarith
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let D : ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := hμa }
  have hD : D.Good z := hΓ
  have hΓeq : Γ z = (thermalData ha).inv z := by
    refine ContinuousLinearMap.ext fun f => ?_
    let u1 : ouDomain ha := ⟨Γ z f, HΓ.mem z hzΓ f⟩
    let u2 : ouDomain ha := ⟨(thermalData ha).inv z f, ScalarData.inv_mem hΓ f⟩
    have h1 : z • (u1 : 𝓗) - ouGen ha u1 = f := HΓ.right z hzΓ f
    have h2 : z • (u2 : 𝓗) - ouGen ha u2 = f := by
      have := ScalarData.inv_eq hΓ f; rwa [thermal_op ha u2] at this
    have hsub : z • ((u1 - u2 : ouDomain ha) : 𝓗) -
        commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
          (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
          (thermalData ha).hK (u1 - u2) = 0 := by
      rw [thermal_op ha (u1 - u2), Submodule.coe_sub,
        show ouGen ha (u1 - u2) = ouGen ha u1 - ouGen ha u2 from map_sub (ouGenLin ha) u1 u2,
        smul_sub]
      calc (z • (u1 : 𝓗) - z • (u2 : 𝓗)) - (ouGen ha u1 - ouGen ha u2)
          = (z • (u1 : 𝓗) - ouGen ha u1) - (z • (u2 : 𝓗) - ouGen ha u2) := by abel
        _ = 0 := by rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (ScalarData.inj hΓ (u1 - u2) hsub)
  have hΦeq : Φ z = D.inv z := by
    refine ContinuousLinearMap.ext fun f => ?_
    let u1 : ouDomain ha := ⟨Φ z f, HΦ.mem z hzΦ f⟩
    let u2 : ouDomain ha := ⟨D.inv z f, ScalarData.inv_mem hD f⟩
    have h1 : z • (u1 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1 = f :=
      HΦ.right z hzΦ f
    have h2 : z • (u2 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2 = f :=
      ScalarData.inv_eq hD f
    have hsub : z • ((u1 - u2 : ouDomain ha) : 𝓗) -
        commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u1 - u2) = 0 := by
      rw [commonOp_sub, Submodule.coe_sub, smul_sub]
      calc (z • (u1 : 𝓗) - z • (u2 : 𝓗)) -
            (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1 -
              commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2)
          = (z • (u1 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1) -
              (z • (u2 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2) := by
            abel
        _ = 0 := by rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (ScalarData.inj hD (u1 - u2) hsub)
  have hΦn : ‖Φ z‖ ≤ 16 / R := by rw [hΦeq]; exact ScalarData.inv_norm hD
  have hΓn : ‖Γ z‖ ≤ 16 / R := by rw [hΓeq]; exact ScalarData.inv_norm hΓ
  have hKn : ∀ g, ‖Γ z (g - Pr.ME.op (Φ z g))‖ ≤ 56 / R * ‖g‖ := fun g => by
    rw [frameOp_eq_kOp Pr ha hν1 hν2 HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g]
    have h1 := norm_frameOp_apply_le ha hΓ hν1 hν2 hμ0 hμz (Φ z g)
    have h2 : ‖Φ z g‖ ≤ 16 / R * ‖g‖ :=
      ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
    calc ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ≤ 7 / 2 * ‖Φ z g‖ := h1
      _ ≤ 7 / 2 * (16 / R * ‖g‖) := by gcongr
      _ = 56 / R * ‖g‖ := by ring
  have hR34 : 0 < R ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hRpos _
  have hR34_4 := rpow_neg_three_fourths_pow_four hRpos
  have hΓrow : ∀ g, Γ z g ∈ formDomain ha ∧
      ∀ x, 0 ≤ x → ‖conjRep ha (Γ z g) x‖ ≤ 64 * R ^ (-(3 / 4 : ℝ)) * ‖g‖ := fun g => by
    refine ⟨mem_formDomain_of_ouDomain ha ⟨Γ z g, HΓ.mem z hzΓ g⟩, fun x hx => ?_⟩
    rw [hΓeq]
    obtain ⟨hk4, hrep, -, -⟩ := ScalarData.row_spec hΓ hx
    rw [hrep g]
    have hk64 : ‖(thermalData ha).row z x‖ ≤ 64 * R ^ (-(3 / 4 : ℝ)) := by
      have h4 : ‖(thermalData ha).row z x‖ ^ 4 ≤ (64 * R ^ (-(3 / 4 : ℝ))) ^ 4 := by
        rw [mul_pow, hR34_4]
        refine hk4.trans (le_of_eq ?_)
        ring
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk64 (norm_nonneg g))
  have hΦcol : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤
        64 * R ^ (-(3 / 4 : ℝ)) * ‖g‖ := fun g => by
    rw [hΦeq]
    refine ⟨ScalarData.adj_mem_form hD g, fun y hy => ?_⟩
    obtain ⟨hj4, hrep, -⟩ := ScalarData.col_spec hD hy
    rw [hrep g]
    have hj64 : ‖D.col z y‖ ≤ 64 * R ^ (-(3 / 4 : ℝ)) := by
      have h4 : ‖D.col z y‖ ^ 4 ≤ (64 * R ^ (-(3 / 4 : ℝ))) ^ 4 := by
        rw [mul_pow, hR34_4]
        refine hj4.trans (le_of_eq ?_)
        ring
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hj64 (norm_nonneg g))
  have hsec := (sector_inverse_bounds (ha := ha) (hν1 := hν1) (hν2 := hν2)
    (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound)
    hVμ hμa hΓ.1 hΓ.2 hΓ.ne_zero (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ)).2
  have hKrow : ∀ g, Γ z (g - Pr.ME.op (Φ z g)) ∈ formDomain ha ∧
      ∀ x, 0 ≤ x → ‖conjRep ha (Γ z (g - Pr.ME.op (Φ z g))) x‖ ≤
        128 * R ^ (-(3 / 4 : ℝ)) * ‖g‖ := fun g => by
    rw [frameOp_eq_kOp Pr ha hν1 hν2 HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g]
    have huf : Φ z g ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Φ z g, HΦ.mem z hzΦ g⟩
    obtain ⟨hwf, hwD⟩ := frameOp_formNormSq_le ha hΓ hν1 hν2 hμ0 hμz huf
    refine ⟨hwf, fun x hx => ?_⟩
    let ug : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
    have hpot := potE_nonneg (V := Pr.Vm.f) (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0)
      (hK := Pr.Vm.bound) (μ := Pr.μ) hVμ (Φ z g)
    have hq_le : formQ ν ug ≤ 256 / R * ‖g‖ ^ 2 := by
      have h1 : formQ ν ug + potE Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ (Φ z g) +
          R * ‖Φ z g‖ ^ 2 ≤ 256 / R * ‖g‖ ^ 2 := hsec g
      have h2 : 0 ≤ R * ‖Φ z g‖ ^ 2 := by positivity
      linarith only [h1, hpot, h2]
    have huD : formNormSq ha (Φ z g) ≤ 512 / R * ‖g‖ ^ 2 := by
      unfold formQ at hq_le
      have hB : 0 ≤ (1 - ν) * (a / 2) * ‖seqB ug‖ ^ 2 := by
        have : 0 ≤ 1 - ν := by linarith
        have := ha.le; positivity
      have hD0 := formD2_nonneg ug
      have h1 : 1 / 2 * formD2 ug ≤ ν * formD2 ug := mul_le_mul_of_nonneg_right hν1 hD0
      have h2 : 2 * (256 / R * ‖g‖ ^ 2) = 512 / R * ‖g‖ ^ 2 := by ring
      show formD2 ug ≤ _
      linarith only [hq_le, hB, h1, h2]
    have hwn : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ≤ 56 / R * ‖g‖ := by
      rw [← frameOp_eq_kOp Pr ha hν1 hν2 HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g]; exact hKn g
    have hwn2 : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2 ≤ (56 / R) ^ 2 * ‖g‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hwn 2; rwa [mul_pow] at this
    have hwD' : formNormSq ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) ≤ 6400 / R * ‖g‖ ^ 2 := by
      refine hwD.trans ?_
      calc 25 / 2 * formNormSq ha (Φ z g) ≤ 25 / 2 * (512 / R * ‖g‖ ^ 2) := by gcongr
        _ = 6400 / R * ‖g‖ ^ 2 := by ring
    have haR : a / 2 * (56 / R) ^ 2 ≤ 160 / R := by
      have h1 : a / 2 * (56 / R) ^ 2 = (1568 * a / R) / R := by field_simp; ring
      rw [h1]
      apply div_le_div_of_nonneg_right _ hRpos.le
      rw [div_le_iff₀ hRpos]
      linarith
    have h4 := conjRep_pow_four_le_form ha hwf hx
    have hbound4 : ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) x‖ ^ 4 ≤
        (128 * R ^ (-(3 / 4 : ℝ)) * ‖g‖) ^ 4 := by
      have hterm : formNormSq ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) +
          a / 2 * ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2 ≤ 6560 / R * ‖g‖ ^ 2 := by
        have h1 : a / 2 * ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2 ≤
            a / 2 * ((56 / R) ^ 2 * ‖g‖ ^ 2) := by gcongr
        have h2 : a / 2 * ((56 / R) ^ 2 * ‖g‖ ^ 2) ≤ 160 / R * ‖g‖ ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haR (sq_nonneg _)
        have h3 : 6400 / R * ‖g‖ ^ 2 + 160 / R * ‖g‖ ^ 2 = 6560 / R * ‖g‖ ^ 2 := by ring
        linarith only [hwD', h1, h2, h3]
      have hc0 : 0 ≤ formNormSq ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) +
          a / 2 * ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2 := by
        have := formNormSq_nonneg' ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g))
        have := ha.le; positivity
      calc ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) x‖ ^ 4
          ≤ 4 * ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2 *
              (formNormSq ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) +
                a / 2 * ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)‖ ^ 2) := h4
        _ ≤ 4 * ((56 / R) ^ 2 * ‖g‖ ^ 2) * (6560 / R * ‖g‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwn2 (by norm_num)) hterm hc0 (by positivity)
        _ = 82288640 / R ^ 3 * ‖g‖ ^ 4 := by field_simp; ring
        _ ≤ 128 ^ 4 / R ^ 3 * ‖g‖ ^ 4 := by gcongr; norm_num
        _ = (128 * R ^ (-(3 / 4 : ℝ)) * ‖g‖) ^ 4 := by
            rw [mul_pow, mul_pow, hR34_4]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hbound4
  exact ⟨hΦn, hΓn, hKn, hΓrow, hKrow, hΦcol⟩

/-- **Weighted row bound from a uniform pointwise bound on `conjRep`**: if `w ∈ formDomain ha`
obeys `‖conjRep ha w x‖ ≤ B` for all `x ≥ 0` and `∫_{Ioi 0} ν⁻¹ F ≤ Mr`, then
`‖(Pr.Sr hν0).op w‖ ≤ B * √Mr`. -/
lemma row_norm_of_point (Pr : CoupledProfile) (ha : 0 < a) {ν B Mr : ℝ} (hν0 : 0 < ν)
    (hB0 : 0 ≤ B) (hMr0 : 0 ≤ Mr) {w : 𝓗} (hw : w ∈ formDomain ha)
    (hpt : ∀ x, 0 ≤ x → ‖conjRep ha w x‖ ≤ B)
    (hFi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0))
    (hFm : ∫ x in Ioi 0, ν⁻¹ * Pr.F x ≤ Mr) :
    ‖(Pr.Sr hν0).op w‖ ≤ B * Real.sqrt Mr := by
  have hsq : ‖(Pr.Sr hν0).op w‖ ^ 2 ≤ B ^ 2 * Mr := by
    rw [norm_sq_eq_integral, integral_ouMeasure_real]
    have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
        ouW a x * ‖((Pr.Sr hν0).op w : ℝ → ℂ) x‖ ^ 2 =
          (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 := by
      filter_upwards [ae_Ioi_of_ouMeasure (mulOp_ae (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0
          (Pr.Sr hν0).bound w),
        ae_Ioi_of_ouMeasure (ouRep_spec ha hw).2.1] with x h1 h2
      change ouW a x * ‖((mulOp (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0
        (Pr.Sr hν0).bound w : 𝓗) : ℝ → ℂ) x‖ ^ 2 = _
      rw [h1, h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      show ouW a x * (|Real.sqrt (ν⁻¹ * Pr.F x)| ^ 2 * ‖ouRep ha w x‖ ^ 2) = _
      rw [sq_abs, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)), norm_conjRep_eq,
        mul_pow, sqrt_ouW]
      ring
    have hint1 : IntegrableOn (fun x => ouW a x * ‖((Pr.Sr hν0).op w : ℝ → ℂ) x‖ ^ 2) (Ioi 0) := by
      have hi : Integrable (fun x => ‖((Pr.Sr hν0).op w : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      exact integrableOn_ouW_mul ha hi
    have hint2 : IntegrableOn (fun x => (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2) (Ioi 0) :=
      hint1.congr hae
    rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hae)]
    calc ∫ x in Ioi 0, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2
        ≤ ∫ x in Ioi 0, (ν⁻¹ * Pr.F x) * B ^ 2 := by
          refine setIntegral_mono_on hint2 (hFi.mul_const (B ^ 2)) measurableSet_Ioi fun x hx => ?_
          have hFnn : 0 ≤ ν⁻¹ * Pr.F x := mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hpt x (le_of_lt hx)) 2) hFnn
      _ = (∫ x in Ioi 0, ν⁻¹ * Pr.F x) * B ^ 2 := integral_mul_const _ _
      _ ≤ Mr * B ^ 2 := mul_le_mul_of_nonneg_right hFm (sq_nonneg B)
      _ = B ^ 2 * Mr := by ring
  have h1 : ‖(Pr.Sr hν0).op w‖ ^ 2 ≤ (B * Real.sqrt Mr) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hMr0]; exact hsq
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

/-- **Total reaction mass bound**: `∫_{Ioi 0} ν⁻¹ F(x) dx ≤ 3 P` from the window relative error
on `[-Z₁, Z₁]` (`δ ≤ 1/4`) and the tail mass bound (`≤ 1`). -/
lemma total_reaction_mass_le {ν P c₀ Z₁ : ℝ} {F : ℝ → ℝ} (hν0 : 0 < ν) (hP1 : 1 ≤ P)
    (hZ₁0 : 0 ≤ Z₁) (hxc : 0 < xof P c₀ (-Z₁)) (hFc : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hw : ∀ η ∈ Icc (-Z₁) Z₁, |Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P - uVec η| ≤ 1 / 4 * uVec η)
    (hTi : IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * F x ≤ 1) :
    IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0) ∧ ∫ x in Ioi 0, ν⁻¹ * F x ≤ 3 * P := by
  have hP0 : 0 < P := by linarith
  set xa := xof P c₀ (-Z₁) with hxad
  set xb := xof P c₀ Z₁ with hxbd
  have hxa_le_xb : xa ≤ xb := by
    rw [hxad, hxbd]; unfold xof
    have : -Z₁ - c₀ ≤ Z₁ - c₀ := by linarith
    linarith [div_le_div_of_nonneg_right this hP0.le]
  have hunion : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet P c₀ Z₁) ∪ Ioo xa xb := by
    ext x
    simp only [mem_Ioi, mem_union, mem_inter_iff, tailSet, mem_Iic, mem_Ici, mem_Ioo]
    constructor
    · intro hx0
      by_cases h1 : x ≤ xa
      · exact Or.inl ⟨hx0, Or.inl h1⟩
      · by_cases h2 : xb ≤ x
        · exact Or.inl ⟨hx0, Or.inr h2⟩
        · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
    · rintro (⟨hx0, _⟩ | ⟨h1, _⟩)
      · exact hx0
      · linarith
  have hdisj : Disjoint (Ioi 0 ∩ tailSet P c₀ Z₁) (Ioo xa xb) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1.2 with h1 | h2
    · rw [mem_Iic, ← hxad] at h1; linarith [hx2.1]
    · rw [mem_Ici, ← hxbd] at h2; linarith [hx2.2]
  have hmeas_oo : MeasurableSet (Ioo xa xb) := measurableSet_Ioo
  have hwin_i : IntegrableOn (fun x => ν⁻¹ * F x) (Ioo xa xb) :=
    ((continuous_const.mul hFc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_all : IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0) := by
    rw [hunion]; exact hTi.union hwin_i
  have hwin_le : ∫ x in Ioo xa xb, ν⁻¹ * F x ≤ 2 * P := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxa_le_xb]
    -- Change of variable `x = xof P c₀ η = 1 + (η - c₀) / P = P⁻¹ * η + (1 - c₀ / P)`
    have hcov : ∫ x in xa..xb, ν⁻¹ * F x = P⁻¹ * ∫ η in (-Z₁)..Z₁, ν⁻¹ * F (xof P c₀ η) := by
      have h1 := intervalIntegral.integral_comp_mul_add (f := fun x => ν⁻¹ * F x)
        (a := -Z₁) (b := Z₁) (c := P⁻¹) (d := 1 - c₀ / P) (inv_ne_zero hP0.ne')
      have heq_fn : (fun η => ν⁻¹ * F (P⁻¹ * η + (1 - c₀ / P))) =
          fun η => ν⁻¹ * F (xof P c₀ η) := by
        funext η; congr 2; unfold xof; field_simp; ring
      have heq_a : P⁻¹ * (-Z₁) + (1 - c₀ / P) = xa := by
        rw [hxad]; unfold xof; field_simp; ring
      have heq_b : P⁻¹ * Z₁ + (1 - c₀ / P) = xb := by
        rw [hxbd]; unfold xof; field_simp; ring
      rw [heq_fn, heq_a, heq_b, inv_inv] at h1
      rw [h1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [hcov]
    have hpt : ∀ η ∈ Icc (-Z₁) Z₁, ν⁻¹ * F (xof P c₀ η) ≤ 2 * P ^ 2 * uVec η ^ 2 := by
      intro η hη
      have h1 := (abs_le.mp (hw η hη)).2
      have h2 : Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P ≤ 5 / 4 * uVec η := by linarith
      have h3 : Real.sqrt (ν⁻¹ * F (xof P c₀ η)) ≤ 5 / 4 * P * uVec η := by
        rw [div_le_iff₀ hP0] at h2; linarith
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (hF0 _))] at h4
      have h5 : (5 / 4 * P * uVec η) ^ 2 = (25 / 16) * P ^ 2 * uVec η ^ 2 := by ring
      rw [h5] at h4
      have hnn : 0 ≤ P ^ 2 * uVec η ^ 2 := by positivity
      linarith
    have hZZ : -Z₁ ≤ Z₁ := by linarith
    have hi1 : IntervalIntegrable (fun η => ν⁻¹ * F (xof P c₀ η)) volume (-Z₁) Z₁ := by
      have : Continuous (fun η => ν⁻¹ * F (xof P c₀ η)) :=
        continuous_const.mul (hFc.comp (by unfold xof; fun_prop))
      exact this.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun η => 2 * P ^ 2 * uVec η ^ 2) volume (-Z₁) Z₁ :=
      (continuous_const.mul (continuous_uVec.pow 2)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hZZ hi1 hi2 hpt
    conv_rhs at hmono => rw [intervalIntegral.integral_const_mul]
    have hu_int : ∫ η in (-Z₁)..Z₁, uVec η ^ 2 ≤ 1 := by
      rw [intervalIntegral.integral_of_le hZZ, ← uVec_normalized.2]
      exact setIntegral_le_integral uVec_normalized.1 (Eventually.of_forall fun t => sq_nonneg _)
    calc P⁻¹ * ∫ η in (-Z₁)..Z₁, ν⁻¹ * F (xof P c₀ η)
        ≤ P⁻¹ * (2 * P ^ 2 * ∫ η in (-Z₁)..Z₁, uVec η ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hP0.le)
      _ ≤ P⁻¹ * (2 * P ^ 2 * 1) := by gcongr
      _ = 2 * P := by field_simp
  refine ⟨hint_all, ?_⟩
  rw [hunion, setIntegral_union hdisj hmeas_oo hTi hwin_i]
  linarith

end FrameEnergyRow

/-! ### Section 2: Universal cold ratio, 3-interval column bound, and cutoff-plus-tail operator norm -/

section ColdRatioAndColumn

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Cold ratio bound (`interresv4:coldratio`) on the entire intermediate region**:
for `a ≥ 9216`, `c ≤ 1`, `μ ∈ [0, 1]`, `ν ∈ [1/2, 1]`, `ε ≤ 1`, `Re z ≥ -ca`, `576 a ≤ |z|`,
`3/4 ≤ xc ≤ 1`, and an `EvenSol` `gc` with `E ≤ ε`, the weighted even cold solution
`H_E(x) = e^{ax²/(2ν)} gc(x)` satisfies
`m(x) |H_E(x)|² ≤ exp(-(3a/32)(xc - x)) m(xc) |H_E(xc)|²` for all `x ∈ [0, xc]`. -/
theorem cold_ratio_inter {ν μ c ε xc : ℝ} {z : ℂ} {E : ℝ → ℝ} {gc gc1 gc2 : ℝ → ℂ}
    (ha : 9216 ≤ a) (hc1 : c ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    (hxc34 : 3 / 4 ≤ xc) (hxc1 : xc ≤ 1)
    (hS : EvenSol z a μ ν E gc gc1 gc2) (hEε : ∀ x, E x ≤ ε) :
    ∀ x ∈ Icc (0 : ℝ) xc,
      gc x ≠ 0 ∧
      ouW a x * ‖((Real.exp (a * x ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc x‖ ^ 2 ≤
        Real.exp (-(3 * a / 32) * (xc - x)) *
          (ouW a xc * ‖((Real.exp (a * xc ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc xc‖ ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hB := transition_logDeriv_bounds (by linarith : 50 ≤ a) hc1 hμ0 hμ1 hν1 hν2 hε1 hre hR hS hEε
  set ρ := √‖z‖ with hρd
  have hRpos : 0 < ‖z‖ := by linarith
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hRpos
  have hρ2 : ρ ^ 2 = ‖z‖ := Real.sq_sqrt hRpos.le
  have hρbig : 2304 ≤ ρ := by
    have h1 : (2304 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by norm_num) hρpos.le).mp h1
  -- Weight exponent `ψ(t) = (a/ν - a/2) t² - (3a/8) t² + (432 a / ρ) t`
  set α : ℝ := a / ν - a / 2 - 3 * a / 8 with hαd
  set βc : ℝ := 432 * a / ρ with hβcd
  set F : ℝ → ℝ := fun t => Real.exp (α * t ^ 2 + βc * t) * ‖gc t‖ ^ 2 with hFd
  have hderiv_nsq : ∀ t : ℝ, HasDerivAt (fun s => ‖gc s‖ ^ 2)
      (2 * (conj (gc t) * gc1 t).re) t := fun t => by
    have h1 : (fun s => ‖gc s‖ ^ 2) = fun s => (gc s).re ^ 2 + (gc s).im ^ 2 := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]
    have hre_d : HasDerivAt (fun s => (gc s).re) (gc1 t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hS.hg t)
    have him_d : HasDerivAt (fun s => (gc s).im) (gc1 t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hS.hg t)
    refine ((hre_d.pow 2).add (him_d.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have hderiv_F : ∀ t : ℝ, HasDerivAt F
      (Real.exp (α * t ^ 2 + βc * t) *
        ((2 * α * t + βc) * ‖gc t‖ ^ 2 + 2 * (conj (gc t) * gc1 t).re)) t := fun t => by
    have hexp : HasDerivAt (fun s => Real.exp (α * s ^ 2 + βc * s))
        (Real.exp (α * t ^ 2 + βc * t) * (2 * α * t + βc)) t := by
      have hpoly : HasDerivAt (fun s => α * s ^ 2 + βc * s) (2 * α * t + βc) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul α).add ((hasDerivAt_id t).const_mul βc)
        refine h1.congr_deriv ?_; simp; ring
      exact hpoly.exp
    refine (hexp.mul (hderiv_nsq t)).congr_deriv ?_
    ring
  have hFmono : MonotoneOn F (Icc 0 xc) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 xc)
      (continuous_iff_continuousAt.mpr fun t => (hderiv_F t).continuousAt).continuousOn
      (fun t _ => (hderiv_F t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hxc1⟩
    obtain ⟨hgnz, -, hVre⟩ := hB t ht1
    have hre_div : (conj (gc t) * gc1 t).re = ‖gc t‖ ^ 2 * (gc1 t / gc t).re := by
      have hmul : conj (gc t) * gc1 t = ((‖gc t‖ ^ 2 : ℝ) : ℂ) * (gc1 t / gc t) := by
        have h1 : conj (gc t) * gc t = ((‖gc t‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        field_simp [hgnz]
        linear_combination gc1 t * h1
      rw [hmul, Complex.re_ofReal_mul]
    rw [hre_div]
    have hfac : (2 * α * t + βc) * ‖gc t‖ ^ 2 + 2 * (‖gc t‖ ^ 2 * (gc1 t / gc t).re) =
        2 * ‖gc t‖ ^ 2 * ((α * t + βc / 2) + (gc1 t / gc t).re) := by ring
    rw [hfac]
    have hinner : 0 ≤ (α * t + βc / 2) + (gc1 t / gc t).re := by
      have e1 : 6 * a / ‖z‖ * (12 * (a * t) + 36 * ρ) =
          72 * a * (a * t) / ‖z‖ + 216 * a / ρ := by
        rw [← hρ2]; field_simp; ring
      have e2 : 72 * a * (a * t) / ‖z‖ ≤ (a * t) / 8 := by
        rw [div_le_div_iff₀ hRpos (by norm_num)]
        have : 0 ≤ 72 * (a * t) := by have := ht.1.le; positivity
        nlinarith
      have hν_ge : a / 2 ≤ a / ν - a / 2 := by
        have : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith
        linarith
      have hα_ge : a / 8 ≤ α := by rw [hαd]; linarith
      have hαt : a * t / 8 ≤ α * t := by nlinarith [ht.1.le]
      have hβhalf : βc / 2 = 216 * a / ρ := by rw [hβcd]; ring
      rw [hβhalf]
      rw [e1] at hVre
      linarith
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) hinner)
  have hwt_eq : ∀ t : ℝ,
      ouW a t * ‖((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc t‖ ^ 2 =
        Real.exp ((a / ν - a / 2) * t ^ 2) * ‖gc t‖ ^ 2 := fun t => by
    unfold ouW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; field_simp; ring
  intro x hx
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hxc1⟩
  refine ⟨(hB x hx1).1, ?_⟩
  have hmono_x : F x ≤ F xc := hFmono hx ⟨by linarith, le_rfl⟩ hx.2
  rw [hwt_eq x, hwt_eq xc]
  -- `Real.exp ((a/ν - a/2) t²) * ‖gc t‖² = Real.exp ((3a/8) t² - βc t) * F t`
  have hrew : ∀ t : ℝ, Real.exp ((a / ν - a / 2) * t ^ 2) * ‖gc t‖ ^ 2 =
      Real.exp (3 * a / 8 * t ^ 2 - βc * t) * F t := fun t => by
    rw [hFd, ← mul_assoc, ← Real.exp_add]
    congr 2; rw [hαd]; ring
  rw [hrew x, hrew xc]
  have hexp_ratio : Real.exp (3 * a / 8 * x ^ 2 - βc * x) ≤
      Real.exp (-(3 * a / 32) * (xc - x)) * Real.exp (3 * a / 8 * xc ^ 2 - βc * xc) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hβ_le : βc ≤ 3 * a / 16 := by
      rw [hβcd, div_le_div_iff₀ hρpos (by norm_num)]
      nlinarith [ha0, hρbig]
    have hdiff : 3 * a / 8 * (xc ^ 2 - x ^ 2) - βc * (xc - x) =
        (xc - x) * (3 * a / 8 * (xc + x) - βc) := by ring
    have hbr : 3 * a / 32 ≤ 3 * a / 8 * (xc + x) - βc := by nlinarith [hx.1]
    have h1 : 3 * a / 32 * (xc - x) ≤ (xc - x) * (3 * a / 8 * (xc + x) - βc) := by
      nlinarith [hx.2]
    linarith
  have hFx0 : 0 ≤ F x := by rw [hFd]; positivity
  have hExc0 : 0 ≤ Real.exp (3 * a / 8 * xc ^ 2 - βc * xc) := (Real.exp_pos _).le
  calc Real.exp (3 * a / 8 * x ^ 2 - βc * x) * F x
      ≤ (Real.exp (-(3 * a / 32) * (xc - x)) * Real.exp (3 * a / 8 * xc ^ 2 - βc * xc)) * F x :=
        mul_le_mul_of_nonneg_right hexp_ratio hFx0
    _ ≤ (Real.exp (-(3 * a / 32) * (xc - x)) * Real.exp (3 * a / 8 * xc ^ 2 - βc * xc)) * F xc :=
        mul_le_mul_of_nonneg_left hmono_x (by positivity)
    _ = Real.exp (-(3 * a / 32) * (xc - x)) * (Real.exp (3 * a / 8 * xc ^ 2 - βc * xc) * F xc) := by
        ring

/-- **Cold `L²` norm bound via `cold_wronskian` + `cold_ratio_inter`**:
for `u ∈ ouDomain ha` solving `z • u - commonOp u = Gv` with source `G₀ = 0` on `(-∞, xc]`
(`3/4 ≤ xc ≤ 1`), `a ≥ 9216`, `Re z ≥ -(a/4)`, `576 a ≤ |z|`, and `E ≤ 1` on `[0, xc]`:
`∫_{Ioc 0 xc} m |u|² ≤ (32 / (3a)) * m(xc) |u(xc)|²`. -/
theorem cold_L2_of_wronskian (Pr : CoupledProfile) (ha : 0 < a) (ha9 : 9216 ≤ a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) {z : ℂ} (hre : -(a / 4) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    {xc : ℝ} (hxc34 : 3 / 4 ≤ xc) (hxc1 : xc ≤ 1) (hE1 : ∀ x ∈ Icc 0 xc, Pr.E x ≤ 1)
    (u : ouDomain ha) {Gv : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u = Gv)
    (hG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hsupp : ∀ t, t ≤ xc → G₀ t = 0) :
    ∫ x in Ioc 0 xc, ouW a x * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ≤
      32 / (3 * a) * (ouW a xc * ‖ouRep ha (u : 𝓗) xc‖ ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hxc0 : 0 ≤ xc := by linarith
  have hEc_c := coldE_continuous hEc.continuousOn xc
  have hE0_c : ∀ x, 0 ≤ coldE Pr.E xc x := fun x => Pr.hE0 _
  have hEε_c : ∀ x, coldE Pr.E xc x ≤ 1 := fun x => hE1 _ (coldE_mem hxc0 x)
  obtain ⟨gc, gc1, gc2, hS⟩ := EvenSol.exists (z := z) (a := a) (μ := Pr.μ) hν0 hEc_c hE0_c
  have hratio := cold_ratio_inter ha9 (c := 1) le_rfl hμ0 hμ1 hν1 hν2 le_rfl
    (by linarith) hR hxc34 hxc1 hS hEε_c
  set β := gβ a ν with hβd
  have hHnz : ∀ t ∈ Icc (0 : ℝ) xc, coldH β gc t ≠ 0 := fun t ht => by
    unfold coldH
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hratio t ht).1
  have hode_t : ∀ t ∈ Icc (0 : ℝ) xc, (ν : ℂ) * gc2 t + ((a * t : ℝ) : ℂ) * gc1 t -
      ((Pr.μ - Pr.Vm.f t : ℝ) : ℂ) * gc t = (z - ((a + Pr.μ : ℝ) : ℂ)) * gc t := fun t ht => by
    have e : Pr.μ - Pr.Vm.f t = coldE Pr.E xc t := by
      rw [coldE_eq ht, max_eq_left ht.1]; show Pr.μ - (Pr.μ - Pr.E t) = Pr.E t; ring
    rw [e]; exact hS.hode t ⟨ht.1, ht.2.trans hxc1⟩
  -- For every `t ∈ (0, xc]`, `cold_wronskian` gives `flatD t * coldH β gc t = coldH1 β gc gc1 t * flatW t`
  have hderiv0 : ∀ t ∈ Ioo (0 : ℝ) xc,
      HasDerivAt (fun s => flatW ha ν (u : 𝓗) s / coldH β gc s) 0 t := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) xc := ⟨ht.1.le, ht.2.le⟩
    have hw := cold_wronskian ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u heq hG
      ht.1.le (fun s hs => hsupp s (hs.trans ht.2.le)) hS.hg hS.hg1
      (fun s hs => hode_t s ⟨hs.1, hs.2.trans ht.2.le⟩) hS.hneu
    have hd := (hasDerivAt_flatW (ν := ν) ha u ht.1).div (hasDerivAt_coldH hS.hg t) (hHnz t ht_icc)
    refine hd.congr_deriv ?_
    rw [div_eq_zero_iff]; left
    rw [← hβd] at hw
    linear_combination hw
  have hcont_q : ContinuousOn (fun s => flatW ha ν (u : 𝓗) s / coldH β gc s) (Icc 0 xc) := by
    have h1 : ContinuousOn (flatW ha ν (u : 𝓗)) (Icc 0 xc) := by
      unfold flatW
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
        ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.mono (fun x hx => hx.1))
    have h2 : ContinuousOn (coldH β gc) (Icc 0 xc) := by
      unfold coldH; exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop))).mul hS.hgc).continuousOn
    exact h1.div h2 hHnz
  have hconst : ∀ t ∈ Icc (0 : ℝ) xc,
      flatW ha ν (u : 𝓗) t / coldH β gc t = flatW ha ν (u : 𝓗) xc / coldH β gc xc := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      (hcont_q.mono (Icc_subset_Icc ht.1 le_rfl))
      (fun s hs => hderiv0 s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  -- Pointwise bound: `ouW a t * ‖ouRep u t‖² ≤ exp(-(3a/32)(xc - t)) * ouW a xc * ‖ouRep u xc‖²`
  have hpt : ∀ t ∈ Icc (0 : ℝ) xc,
      ouW a t * ‖ouRep ha (u : 𝓗) t‖ ^ 2 ≤
        Real.exp (-(3 * a / 32) * (xc - t)) * (ouW a xc * ‖ouRep ha (u : 𝓗) xc‖ ^ 2) := by
    intro t ht
    have hqt := hconst t ht
    have hH_t : coldH β gc t ≠ 0 := hHnz t ht
    have hH_xc : coldH β gc xc ≠ 0 := hHnz xc ⟨hxc0, le_rfl⟩
    -- Express `ouRep u s` in terms of `flatW s` and `coldH β gc s = e^{β s²} gc s`:
    -- `ouRep u s / (e^{2β s²} gc s) = flatW s / coldH β gc s`
    have hrel : ∀ s : ℝ, ((Real.exp (a * s ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc s =
        ((Real.exp (β * s ^ 2) : ℝ) : ℂ) * coldH β gc s := fun s => by
      unfold coldH
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      refine congrArg (fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * gc s) ?_
      rw [hβd]; unfold gβ; field_simp; ring
    have hu_eq : ouRep ha (u : 𝓗) t =
        (flatW ha ν (u : 𝓗) xc / coldH β gc xc) *
          (((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc t) := by
      have h1 : flatW ha ν (u : 𝓗) t = (flatW ha ν (u : 𝓗) xc / coldH β gc xc) * coldH β gc t := by
        rw [← hqt, div_mul_cancel₀ _ hH_t]
      rw [hrel t, ← mul_assoc, mul_comm (flatW ha ν (u : 𝓗) xc / coldH β gc xc), mul_assoc, ← h1]
      unfold flatW
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    have huxc_eq : ouRep ha (u : 𝓗) xc =
        (flatW ha ν (u : 𝓗) xc / coldH β gc xc) *
          (((Real.exp (a * xc ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc xc) := by
      have h1 : flatW ha ν (u : 𝓗) xc = (flatW ha ν (u : 𝓗) xc / coldH β gc xc) * coldH β gc xc :=
        (div_mul_cancel₀ _ hH_xc).symm
      rw [hrel xc, ← mul_assoc, mul_comm (flatW ha ν (u : 𝓗) xc / coldH β gc xc), mul_assoc, ← h1]
      unfold flatW
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    rw [hu_eq, huxc_eq]
    rw [norm_mul (flatW ha ν (u : 𝓗) xc / coldH β gc xc),
      norm_mul (flatW ha ν (u : 𝓗) xc / coldH β gc xc), mul_pow, mul_pow]
    set C0 := ‖flatW ha ν (u : 𝓗) xc / coldH β gc xc‖ ^ 2
    have hC0 : 0 ≤ C0 := sq_nonneg _
    have hrat := (hratio t ht).2
    calc ouW a t * (C0 * ‖((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc t‖ ^ 2)
        = C0 * (ouW a t * ‖((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc t‖ ^ 2) := by ring
      _ ≤ C0 * (Real.exp (-(3 * a / 32) * (xc - t)) *
            (ouW a xc * ‖((Real.exp (a * xc ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc xc‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hrat hC0
      _ = Real.exp (-(3 * a / 32) * (xc - t)) *
            (ouW a xc * (C0 * ‖((Real.exp (a * xc ^ 2 / (2 * ν)) : ℝ) : ℂ) * gc xc‖ ^ 2)) := by
          ring
  -- Integrate `t` over `Ioc 0 xc`
  have hcont_l : ContinuousOn (fun x => ouW a x * ‖ouRep ha (u : 𝓗) x‖ ^ 2) (Icc 0 xc) :=
    (continuous_ouW a).continuousOn.mul
      ((continuous_norm.comp_continuousOn
        ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.mono
          (fun x (hx : x ∈ Icc 0 xc) => hx.1))).pow 2)
  have hcont_r : ContinuousOn (fun x => Real.exp (-(3 * a / 32) * (xc - x)) *
      (ouW a xc * ‖ouRep ha (u : 𝓗) xc‖ ^ 2)) (Icc 0 xc) := by fun_prop
  rw [← intervalIntegral.integral_of_le (μ := volume) hxc0]
  refine (intervalIntegral.integral_mono_on hxc0 (hcont_l.intervalIntegrable_of_Icc hxc0)
    (hcont_r.intervalIntegrable_of_Icc hxc0) hpt).trans ?_
  rw [intervalIntegral.integral_mul_const]
  have hint_exp : ∫ x in (0 : ℝ)..xc, Real.exp (-(3 * a / 32) * (xc - x)) ≤ 32 / (3 * a) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) xc,
        HasDerivAt (fun t => (32 / (3 * a)) * Real.exp (-(3 * a / 32) * (xc - t)))
          (Real.exp (-(3 * a / 32) * (xc - x))) x := fun x _ => by
      have h1 : HasDerivAt (fun t => -(3 * a / 32) * (xc - t)) (3 * a / 32) x := by
        have := ((hasDerivAt_id x).const_sub xc).const_mul (-(3 * a / 32))
        refine this.congr_deriv ?_; ring
      have h2 := h1.exp.const_mul (32 / (3 * a))
      refine h2.congr_deriv ?_; field_simp
    have hci : Continuous fun x : ℝ => Real.exp (-(3 * a / 32) * (xc - x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable 0 xc)]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 ≤ 32 / (3 * a) * Real.exp (-(3 * a / 32) * (xc - 0)) := by positivity
    linarith
  exact mul_le_mul_of_nonneg_right hint_exp (mul_nonneg (ouW_pos a xc).le (sq_nonneg _))

/-- **Hot `L²` norm bound via `far_norm_gauge_wide` + `mills_tail`**:
for `a ≥ 16`, `Re z ≥ -(a/4)`, `1 ≤ xZ`, and `u ∈ ouDomain ha` with source vanishing on `[xZ, ∞)`:
`∫_{Ioi xZ} m |u|² ≤ (2 / a) * m(xZ) |u(xZ)|²`. -/
theorem hot_L2_of_far_gauge (Pr : CoupledProfile) (ha : 0 < a) (ha16 : 16 ≤ a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) {z : ℂ} (hre : -(a / 4) ≤ z.re)
    {xZ : ℝ} (hxZ1 : 1 ≤ xZ)
    (u : ouDomain ha) {Gv : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv)
    (hG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀c : Continuous G₀)
    (hgZ : ∀ x, xZ ≤ x → G₀ x = 0) :
    ∫ x in Ioi xZ, ouW a x * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ≤
      2 / a * (ouW a xZ * ‖ouRep ha (u : 𝓗) xZ‖ ^ 2) := by
  have hVm' : ∀ x, Pr.Vm.f x = Pr.μ - Pr.E x := fun _ => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hEc
  set ur := ouRep ha (u : 𝓗)
  set ud := ouRepD ha (u : 𝓗)
  have hsq := domain_sq_facts ha u (by linarith : (0 : ℝ) ≤ xZ)
  have hu : ∀ x, 0 < x → HasDerivAt ur (ud x) x := (ouRep_domain ha u).2.2.1
  have hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - Pr.μ + Pr.E x) * ur x - G₀ x)) x :=
    fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u heq hG₀c.continuousOn hG hx
  set Cc : ℝ := ‖z‖ + 1 + Pr.ME.K
  have hcb : ∀ x, ‖z - Pr.μ + (Pr.E x : ℂ)‖ ≤ Cc := fun x => by
    have h1 : ‖z - Pr.μ + (Pr.E x : ℂ)‖ ≤ ‖z‖ + ‖(Pr.μ : ℂ)‖ + ‖(Pr.E x : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _ |>.trans_eq (by ring))
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hμ0] at h1
    have hEK : |Pr.E x| ≤ Pr.ME.K := Pr.ME.bound x
    linarith
  have hmono : ∀ x ∈ Ici xZ, Real.exp (-(x ^ 2 / 4)) * ‖ur x‖ ≤
      Real.exp (-(xZ ^ 2 / 4)) * ‖ur xZ‖ :=
    far_norm_gauge_wide (a := a) (y := ur) (y₁ := ud) (c := fun x => z - Pr.μ + (Pr.E x : ℂ))
      (ν := ν) (X := xZ) (γ := a / 4 + 1) (Cc := Cc) hν1 hν2 (by linarith) hxZ1
      (fun x hx => hu x (by linarith [mem_Ici.mp hx]))
      (fun x hx => by have := hu₁ x (by linarith [mem_Ici.mp hx]); rwa [hgZ x hx, sub_zero] at this)
      (fun x _ => by
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        linarith [Pr.hE0 x])
      (by linarith) (fun x _ => hcb x)
      (continuous_const.add (Complex.continuous_ofReal.comp hEc)).continuousOn
      hsq.1 hsq.2.1 hsq.2.2
  have hpt : ∀ x ∈ Ioi xZ, ouW a x * ‖ur x‖ ^ 2 ≤
      Real.exp (-((a - 1) / 2) * x ^ 2) *
        (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2)) := by
    intro x hx
    have hm := hmono x (mem_Ici.mpr (le_of_lt hx))
    have hmsq := pow_le_pow_left₀ (by positivity) hm 2
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hmsq
    have he1 : ouW a x = Real.exp (-((a - 1) / 2) * x ^ 2) * Real.exp (2 * -(x ^ 2 / 4)) := by
      unfold ouW; rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp ((a - 1) / 2 * xZ ^ 2) * ouW a xZ = Real.exp (2 * -(xZ ^ 2 / 4)) := by
      unfold ouW; rw [← Real.exp_add]; congr 1; ring
    rw [he1, mul_assoc]
    calc Real.exp (-((a - 1) / 2) * x ^ 2) * (Real.exp (2 * -(x ^ 2 / 4)) * ‖ur x‖ ^ 2)
        ≤ Real.exp (-((a - 1) / 2) * x ^ 2) * (Real.exp (2 * -(xZ ^ 2 / 4)) * ‖ur xZ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using hmsq) (Real.exp_pos _).le
      _ = Real.exp (-((a - 1) / 2) * x ^ 2) *
            (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2)) := by
          rw [← he2]; ring
  have hcpos : 0 < (a - 1) / 2 := by linarith
  have hrhs_i : IntegrableOn (fun x => Real.exp (-((a - 1) / 2) * x ^ 2) *
      (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2))) (Ioi xZ) :=
    (integrable_exp_neg_mul_sq hcpos).integrableOn.mul_const _
  calc ∫ x in Ioi xZ, ouW a x * ‖ur x‖ ^ 2
      ≤ ∫ x in Ioi xZ, Real.exp (-((a - 1) / 2) * x ^ 2) *
          (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2)) :=
        setIntegral_mono_on hsq.1 hrhs_i measurableSet_Ioi hpt
    _ = (∫ x in Ioi xZ, Real.exp (-((a - 1) / 2) * x ^ 2)) *
          (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2)) :=
        integral_mul_const _ _
    _ ≤ (Real.exp (-((a - 1) / 2) * xZ ^ 2) / (2 * ((a - 1) / 2) * xZ)) *
          (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (mills_tail hcpos (by linarith))
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (ouW_pos a xZ).le (sq_nonneg _)))
    _ = (1 / ((a - 1) * xZ)) * (ouW a xZ * ‖ur xZ‖ ^ 2) := by
        have hcancel : Real.exp (-((a - 1) / 2) * xZ ^ 2) * Real.exp ((a - 1) / 2 * xZ ^ 2) = 1 := by
          rw [← Real.exp_add, show -((a - 1) / 2) * xZ ^ 2 + (a - 1) / 2 * xZ ^ 2 = 0 by ring,
            Real.exp_zero]
        have ha1 : a - 1 ≠ 0 := by linarith
        have hxZ0 : xZ ≠ 0 := by linarith
        calc (Real.exp (-((a - 1) / 2) * xZ ^ 2) / (2 * ((a - 1) / 2) * xZ)) *
              (Real.exp ((a - 1) / 2 * xZ ^ 2) * (ouW a xZ * ‖ur xZ‖ ^ 2))
            = (Real.exp (-((a - 1) / 2) * xZ ^ 2) * Real.exp ((a - 1) / 2 * xZ ^ 2)) /
                ((a - 1) * xZ) * (ouW a xZ * ‖ur xZ‖ ^ 2) := by field_simp
          _ = (1 / ((a - 1) * xZ)) * (ouW a xZ * ‖ur xZ‖ ^ 2) := by rw [hcancel]
    _ ≤ 2 / a * (ouW a xZ * ‖ur xZ‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (ouW_pos a xZ).le (sq_nonneg _))
        have hax : 0 < (a - 1) * xZ := mul_pos (by linarith) (by linarith)
        rw [div_le_div_iff₀ hax ha]
        nlinarith

/-- Standalone conversion from `fW` to `e^{-ax²/4} ‖u‖` on `[-Z, Z]`. -/
lemma u_by_fW_of {ν P c₀ Z : ℝ} (hν1 : 1 / 2 ≤ ν) (hP0 : 0 < P) (u : ℝ → ℂ) {η : ℝ}
    (ht0 : 0 ≤ tExp a ν P c₀ Z η) (ht1 : tExp a ν P c₀ Z η ≤ 1 / 12) :
    Real.exp (-(a * xof P c₀ η ^ 2) / 4) * ‖u (xof P c₀ η)‖ ≤
      7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ / Real.sqrt P := by
  have hν : 0 < ν := by linarith
  have hsP := Real.sqrt_pos.mpr hP0
  have hW : ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ = ν * Real.sqrt P *
      Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) *
        ‖u (xof P c₀ η)‖ := by
    unfold fW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Kn_natW hν,
      abs_of_nonneg (by positivity)]
  rw [hW]
  set t := tExp a ν P c₀ Z η
  set e4 := Real.exp (-(a * xof P c₀ η ^ 2) / 4)
  set nu := ‖u (xof P c₀ η)‖
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hEt : Real.exp t ≤ 7 / 6 := by
    have := exp_sub_one_le_two_mul ht0 (by linarith); linarith
  rw [le_div_iff₀ hsP]
  have key : e4 * nu * Real.sqrt P = (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) *
      (Real.exp t / ν) := by
    rw [show (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (Real.exp t / ν) =
      Real.sqrt P * e4 * nu * (Real.exp (-t) * Real.exp t) * (ν / ν) by ring, he,
      div_self hν.ne']
    ring
  rw [key]
  have h0 : 0 ≤ ν * Real.sqrt P * e4 * Real.exp (-t) * nu := by positivity
  have hdiv : Real.exp t / ν ≤ 7 / 3 := by rw [div_le_iff₀ hν]; linarith
  nlinarith

/-- **Universal 3-interval strip column bound**: if `u ∈ ouDomain ha` solves the fuel equation with
source `G₀` vanishing outside `(x_c, x_Z)`, and `‖fW u η‖ ≤ Wmax * Hn` on `[-Z, Z]`, then
`‖u‖ ≤ (10 * Wmax / √(a P)) * Hn`. -/
theorem column_strip_of_fW (Pr : CoupledProfile) (ha : 0 < a) (ha9 : 9216 ≤ a) {ν P c₀ Z : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hP0 : 0 < P) (_hZ0 : 0 ≤ Z) (hAZ : a * Z ≤ P)
    (hxc34 : 3 / 4 ≤ xof P c₀ (-Z)) (hxc1 : xof P c₀ (-Z) ≤ 1) (hxZ1 : 1 ≤ xof P c₀ Z)
    (ht : ∀ η ∈ Icc (-Z) Z, 0 ≤ tExp a ν P c₀ Z η ∧ tExp a ν P c₀ Z η ≤ 1 / 12)
    (hEc : Continuous Pr.E) {z : ℂ} (hre : -(a / 4) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    (hE1 : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ 1)
    (u : ouDomain ha) {Gv : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv)
    (hG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀c : Continuous G₀)
    (hGc : ∀ x, x ≤ xof P c₀ (-Z) → G₀ x = 0) (hGh : ∀ x, xof P c₀ Z ≤ x → G₀ x = 0)
    {Wmax Hn : ℝ} (hW0 : 0 ≤ Wmax) (hH0 : 0 ≤ Hn)
    (hfW : ∀ η ∈ Icc (-Z) Z,
      ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖ ≤ Wmax * Hn) :
    ‖(u : 𝓗)‖ ≤ 10 * Wmax / Real.sqrt (a * P) * Hn := by
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set ur := ouRep ha (u : 𝓗)
  have hxc0 : 0 < xc := by linarith
  have hxcZ : xc ≤ xZ := by linarith
  set Q : ℝ := 7 / 3 * (Wmax * Hn) / Real.sqrt P with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hQpt : ∀ x ∈ Icc xc xZ, ouW a x * ‖ur x‖ ^ 2 ≤ Q ^ 2 := by
    intro x hx
    set η : ℝ := c₀ + P * (x - 1)
    have hxη : xof P c₀ η = x := by unfold xof; field_simp [hP0.ne']; ring
    have hη : η ∈ Icc (-Z) Z := by
      have hxc_le : 1 + (-Z - c₀) / P ≤ x := by simpa only [hxcd, xof] using hx.1
      have hx_le : x ≤ 1 + (Z - c₀) / P := by simpa only [hxZd, xof] using hx.2
      constructor
      · have h1 : (-Z - c₀) / P ≤ x - 1 := by linarith
        rw [div_le_iff₀ hP0] at h1; linarith
      · have h1 : x - 1 ≤ (Z - c₀) / P := by linarith
        rw [le_div_iff₀ hP0] at h1; linarith
    have h1 := u_by_fW_of hν1 hP0 ur (ht η hη).1 (ht η hη).2
    rw [hxη] at h1
    have h2 : Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ Q :=
      h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfW η hη) (by norm_num)) (Real.sqrt_nonneg P))
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rwa [mul_pow, sqrt_ouW] at h3
  have hcold := cold_L2_of_wronskian Pr ha ha9 hν1 hν2.le hμ0 hμ1 hEc hre hR hxc34 hxc1 hE1 u
    heq hG hGc
  have hhot := hot_L2_of_far_gauge Pr ha (by linarith) hν1 hν2 hμ0 hμ1 hEc hre hxZ1 u
    heq hG hG₀c hGh
  have hstrip : ∫ x in Ioc xc xZ, ouW a x * ‖ur x‖ ^ 2 ≤ 2 / a * Q ^ 2 := by
    rw [← intervalIntegral.integral_of_le (μ := volume) hxcZ]
    have hcont : ContinuousOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Icc xc xZ) :=
      (continuous_ouW a).continuousOn.mul
        ((continuous_norm.comp_continuousOn
          ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.mono
            (fun x (hx : x ∈ Icc xc xZ) => le_trans hxc0.le hx.1))).pow 2)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hxcZ
      (hcont.intervalIntegrable_of_Icc hxcZ) (intervalIntegrable_const (μ := volume)) hQpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : xZ - xc = 2 * Z / P := by rw [hxZd, hxcd]; unfold xof; ring
    rw [hlen] at h1
    have h2 : 2 * Z / P ≤ 2 / a := by
      rw [div_le_div_iff₀ hP0 ha]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg Q))
  -- Split `Ioi 0 = Ioc 0 xc ∪ Ioc xc xZ ∪ Ioi xZ`
  have hint_all : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi 0) := by
    have hi : Integrable (fun x => ‖(u : 𝓗) x‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    refine (integrableOn_ouW_mul ha hi).congr ?_
    filter_upwards [ae_Ioi_of_ouMeasure (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1]
      with x hx
    rw [hx]
  have hnorm_eq : ‖(u : 𝓗)‖ ^ 2 = ∫ x in Ioi 0, ouW a x * ‖ur x‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha u), integral_ouMeasure_real]
  have hsplit : ∫ x in Ioi 0, ouW a x * ‖ur x‖ ^ 2 =
      (∫ x in Ioc 0 xc, ouW a x * ‖ur x‖ ^ 2) +
      (∫ x in Ioc xc xZ, ouW a x * ‖ur x‖ ^ 2) +
      (∫ x in Ioi xZ, ouW a x * ‖ur x‖ ^ 2) := by
    have hi1 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioc 0 xc) :=
      hint_all.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi xc) :=
      hint_all.mono_set (Ioi_subset_Ioi hxc0.le)
    have hi3 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioc xc xZ) :=
      hi2.mono_set Ioc_subset_Ioi_self
    have hi4 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi xZ) :=
      hi2.mono_set (Ioi_subset_Ioi hxcZ)
    rw [← Ioc_union_Ioi_eq_Ioi hxc0.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2,
      ← Ioc_union_Ioi_eq_Ioi hxcZ,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi3 hi4, add_assoc]
  have hQxc := hQpt xc ⟨le_rfl, hxcZ⟩
  have hQxZ := hQpt xZ ⟨hxcZ, le_rfl⟩
  have hsq_bd : ‖(u : 𝓗)‖ ^ 2 ≤ (10 * Wmax / Real.sqrt (a * P) * Hn) ^ 2 := by
    rw [hnorm_eq, hsplit]
    have h1 : (∫ x in Ioc 0 xc, ouW a x * ‖ur x‖ ^ 2) ≤ 32 / (3 * a) * Q ^ 2 :=
      hcold.trans (mul_le_mul_of_nonneg_left hQxc (by positivity))
    have h2 : (∫ x in Ioi xZ, ouW a x * ‖ur x‖ ^ 2) ≤ 2 / a * Q ^ 2 :=
      hhot.trans (mul_le_mul_of_nonneg_left hQxZ (by positivity))
    have hsum : 32 / (3 * a) * Q ^ 2 + 2 / a * Q ^ 2 + 2 / a * Q ^ 2 ≤ 16 / a * Q ^ 2 := by
      have e : 32 / (3 * a) * Q ^ 2 + 2 / a * Q ^ 2 + 2 / a * Q ^ 2 = 44 / (3 * a) * Q ^ 2 := by
        field_simp; ring
      rw [e]
      have : 44 / (3 * a) ≤ 16 / a := by rw [div_le_div_iff₀ (by positivity) ha]; linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg Q)
    have hQ2 : 16 / a * Q ^ 2 ≤ (10 * Wmax / Real.sqrt (a * P) * Hn) ^ 2 := by
      have haP0 : 0 ≤ a * P := by positivity
      have e1 : 16 / a * Q ^ 2 = (784 / 9) * (Wmax ^ 2 * Hn ^ 2 / (a * P)) := by
        rw [hQd, div_pow, mul_pow, mul_pow, Real.sq_sqrt hP0.le]; field_simp; ring
      have e2 : (10 * Wmax / Real.sqrt (a * P) * Hn) ^ 2 =
          100 * (Wmax ^ 2 * Hn ^ 2 / (a * P)) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt haP0]; field_simp; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_bd

/-- **Cutoff-plus-tail operator norm bound for `Φ_z √r`**: combines a strip bound `Cstrip` for
continuous sources supported in `[-Y, Y]` (`Z₁ + 1 ≤ Y`) with a global adjoint point bound `Cf`
and tail mass `T` outside `[-Z₁, Z₁]` via `opNorm_le_of_Cc_vec`. -/
theorem inter_column_full (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ Z₁ Y T : ℝ}
    (hν0 : 0 < ν) (hP0 : 0 < P) (hZ₁ : 0 ≤ Z₁) (hZ₁Y : Z₁ + 1 ≤ Y)
    (hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁))
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T)
    (Φz : 𝓗 →L[ℂ] 𝓗) {Cstrip Cf : ℝ} (hCs0 : 0 ≤ Cstrip) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint Φz g) y‖ ≤ Cf * ‖g‖)
    (hstrip : ∀ (h : ℝ → ℂ) (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Y) Y → h t = 0),
      ‖Φz ((Pr.Sr hν0).op ((gaugeU (a := a) (c₀ := c₀) hP0).symm (toL2 hh hhs)))‖ ≤
        Cstrip * ‖toL2 hh hhs‖) :
    ‖Φz.comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ Cstrip + Cf * Real.sqrt T := by
  set Sr := Pr.Sr hν0 with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set A : 𝓗 →L[ℂ] 𝓗 := Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  set AU : L2R →L[ℂ] 𝓗 := A.comp (U.symm.toContinuousLinearEquiv : L2R →L[ℂ] 𝓗) with hAUd
  have hSr0 : ∀ x, 0 ≤ Sr.f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, Sr.f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, Sr.f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  have hsT := Real.sqrt_nonneg T
  have htail : ∀ (h : ℝ → ℂ) (hh : Continuous h) {p q : ℝ} (hhs : ∀ t, t ∉ Icc p q → h t = 0),
      (∀ t ∈ Icc (-Z₁) Z₁, h t = 0) → ‖AU (toL2 hh hhs)‖ ≤ Cf * Real.sqrt T * ‖toL2 hh hhs‖ := by
    intro h hh p q hhs hh0
    set w := AU (toL2 hh hhs) with hwd
    have hpair := pair_point_tail (c₀ := c₀) ha hP0 Sr hSr0 hxZ12 hTi' hT' (hΦadj w).1
      (hΦadj w).2 hh hhs hh0
    have e : ⟪ContinuousLinearMap.adjoint Φz w, (Sr.op (U.symm (toL2 hh hhs)) : 𝓗)⟫_ℂ =
        ⟪w, w⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [e, inner_self_eq_norm_sq_to_K] at hpair
    simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hpair
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (mul_nonneg hCf0 hsT) (norm_nonneg _)
    · have : ‖w‖ * ‖w‖ ≤ (Cf * Real.sqrt T * ‖toL2 hh hhs‖) * ‖w‖ := by
        rw [← sq]; nlinarith
      exact le_of_mul_le_mul_right this h0
  have hAU_bd : ‖AU‖ ≤ Cstrip + Cf * Real.sqrt T := by
    refine opNorm_le_of_Cc_vec (R₀ := Y) (by positivity) fun R hR g hg hgs => ?_
    have hRR : -R ≤ R := by linarith
    have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
    have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
      exact cutχ_le_one _ _
    have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
      linarith [cutχ_nonneg Z₁ t]
    have hout : ∀ t, t ∉ Icc (-Y) Y → Z₁ + 1 ≤ |t| := fun t ht => by
      by_contra hlt; push Not at hlt; apply ht
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    set g₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * g t with hg₁d
    set g₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * g t with hg₂d
    have hg₁c : Continuous g₁ := (Complex.continuous_ofReal.comp hχc).mul hg
    have hg₂c : Continuous g₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hg
    have hg₁s : ∀ t, t ∉ Icc (-R) R → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [hgs t ht, mul_zero]
    have hg₂s : ∀ t, t ∉ Icc (-R) R → g₂ t = 0 := fun t ht => by
      simp only [hg₂d]; rw [hgs t ht, mul_zero]
    have hg₁Y : ∀ t, t ∉ Icc (-Y) Y → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
    have hg₂0 : ∀ t ∈ Icc (-Z₁) Z₁, g₂ t = 0 := fun t ht => by
      simp only [hg₂d]
      rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
    have hG : toL2 hg hgs = toL2 hg₁c hg₁s + toL2 hg₂c hg₂s :=
      toL2_split hg hgs hg₁c hg₁s hg₂c hg₂s fun t => by
        simp only [hg₁d, hg₂d]; push_cast; ring
    have hG1eq : toL2 hg₁c hg₁s = toL2 hg₁c hg₁Y :=
      Lp.ext ((toL2_ae hg₁c hg₁s).trans (toL2_ae hg₁c hg₁Y).symm)
    have hng₁ : ‖toL2 hg₁c hg₁s‖ ≤ ‖toL2 hg hgs‖ :=
      norm_toL2_le_of hRR hg₁c hg₁s hg hgs fun t => by
        simp only [hg₁d, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
    have hng₂ : ‖toL2 hg₂c hg₂s‖ ≤ ‖toL2 hg hgs‖ :=
      norm_toL2_le_of hRR hg₂c hg₂s hg hgs fun t => by
        simp only [hg₂d, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
    have h1 : ‖AU (toL2 hg₁c hg₁s)‖ ≤ Cstrip * ‖toL2 hg hgs‖ := by
      rw [hG1eq]
      exact (hstrip g₁ hg₁c hg₁Y).trans
        (mul_le_mul_of_nonneg_left (hG1eq ▸ hng₁) hCs0)
    have h2 : ‖AU (toL2 hg₂c hg₂s)‖ ≤ Cf * Real.sqrt T * ‖toL2 hg hgs‖ :=
      (htail g₂ hg₂c hg₂s hg₂0).trans
        (mul_le_mul_of_nonneg_left hng₂ (by positivity))
    have hsum : AU (toL2 hg hgs) = AU (toL2 hg₁c hg₁s) + AU (toL2 hg₂c hg₂s) := by
      rw [hG, map_add]
    rw [hsum]
    calc ‖AU (toL2 hg₁c hg₁s) + AU (toL2 hg₂c hg₂s)‖
        ≤ ‖AU (toL2 hg₁c hg₁s)‖ + ‖AU (toL2 hg₂c hg₂s)‖ := norm_add_le _ _
      _ ≤ Cstrip * ‖toL2 hg hgs‖ + Cf * Real.sqrt T * ‖toL2 hg hgs‖ := add_le_add h1 h2
      _ = (Cstrip + Cf * Real.sqrt T) * ‖toL2 hg hgs‖ := by ring
  exact (opNorm_le_comp_symm U A).trans hAU_bd

end ColdRatioAndColumn

/-! ### Section 3: Column bounds in the transition and sector sub-regions -/

section RangeColumnBounds

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma transFuelD_le_transBlockErrW {ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
    (B : TransBlockHypW a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) :
    transFuelD a P c₀ Z δ C₀ Qinf ch εE ≤ transBlockErrW a P c₀ Z δ C₀ Qinf ch εE := by
  have hD := transFuelD_nonneg B.toDummy
  have hZ := B.hZ
  have hP0 := B.toDummy.hP0
  have ha0 := B.toDummy.ha0
  have hεE := B.hεE; have hC₀ := B.hC₀; have hδ0 := B.hδ0
  have hCrho := Crho_nonneg
  have ha2 : 0 < a - 2 := by linarith [B.ha]
  have hs2Z : 1 ≤ 2 * Real.sqrt (2 * Z) := by
    have : (1 : ℝ) ≤ Real.sqrt (2 * Z) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  unfold transBlockErrW
  set D := transFuelD a P c₀ Z δ C₀ Qinf ch εE
  have hDle : D ≤ 2 * Real.sqrt (2 * Z) * D := by nlinarith
  have hrem1 : 0 ≤ 9 * (9 * a * Z / (2 * P) + δ) * Crho := by positivity
  have hrem2 : 0 ≤ 840 * (4 * (C₀ + 1) + 36 * √(C₀ + 1) + 13) ^ 3 * a * (Z + |c₀|) / P *
      (6 * (1 + Z) * Real.sqrt Crho + D) * 3 +
    1536 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
      (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ)) := by positivity
  have hrem3 : 0 ≤ 5 * Real.sqrt P * (2 * Real.exp a * εE) *
      (6 * (1 + Z) * Real.sqrt Crho + D) := by positivity
  have hrem4 : 0 ≤ 15 * εE * P ^ 2 := by positivity
  have hrem5 : 0 ≤ 5 * (3 * (C₀ + 1) + 4) * (3 * √(C₀ + 1) + 2) * a ^ 2 * Real.sqrt (2 * Z) *
      (91 / 6 * Z * (6 * (1 + Z) * Real.sqrt Crho + D) / P +
        40 / (a - 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
          Real.sqrt (2 * Z) + D)) := by positivity
  linarith

lemma sectorFuelD_le_sectorBlockErr {ν P c₀ Z Y δ εE : ℝ} {z : ℂ}
    (ha : 0 < a) (hν : 0 < ν) (hP : 0 < P) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hε : 0 ≤ εE) :
    sectorFuelD P Z Y δ z ≤ sectorBlockErr a ν P c₀ Z Y δ εE z := by
  have hD := sectorFuelD_nonneg (z := z) (Y := Y) hP hZ hδ
  have hCrho := Crho_nonneg
  have hCL1 : 0 ≤ CL1act := by unfold CL1act; positivity
  unfold sectorBlockErr
  dsimp only
  set D := sectorFuelD P Z Y δ z
  have h1 : 0 ≤ 9 * (9 * a * Z / (2 * P) + δ) * Crho := by positivity
  have h2 : 0 ≤ (2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) + 64 * Real.exp (625 / 4) * εE / ‖z‖) *
      (Real.sqrt Cvv + (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv)) * 3 +
      1536 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (8 * √‖z‖ + a) * Z / P + δ)) := by positivity
  have h3 : 0 ≤ 400 * εE * P ^ 2 / ‖z‖ ^ 2 := by positivity
  have h4 : 0 ≤ (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
      Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) *
      (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) := by
    positivity
  linarith

/-- **Localized column bound on the transition sub-region** (`TransBlockHypW` with `transFuelD ≤ 1`):
`‖Φ_z √r‖ ≤ 10 (6√C_ρ + 1) (1 + Z) / √(a P) + 64 √T`. -/
theorem trans_column_bound (Pr : CoupledProfile) (ha : 0 < a) {ν P c₀ Z δ C₀ Qinf ch εE Z₁ T : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : TransBlockHypW a ν Pr.μ P c₀ Z δ C₀ Qinf ch εE z Pr.E Pr.F)
    (hFD1 : transFuelD a P c₀ Z δ C₀ Qinf ch εE ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 64 * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.toDummy.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P) + 64 * Real.sqrt T := by
  have Bd := B.toDummy
  have hν := Bd.hν0; have hP0 := Bd.hP0; have hZ0 := Bd.hZ0; have hZZ : -Z ≤ Z := by linarith
  have ha9 := B.ha; have hεE := B.hεE
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith [B.hzre]
  obtain ⟨-, -, -, -, -, -, -, -, -, hR576⟩ :=
    trans_region_facts_wide (by linarith) hν1 hν2 (by norm_num) (by norm_num) B.hC₀ hre' B.hM B.hC
  obtain ⟨hEv, hRob, -, -, -⟩ :=
    trans_outer_package_wide ha9 hν1 hν2 B.hμ0 B.hμ1 B.hC₀ B.hzre B.hM B.hC
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans Bd.xc_ge (Bd.xof_mono (by linarith))
  have hAZ : a * Z ≤ P := by linarith [B.hτP, mul_nonneg ha.le hZ0]
  have hε1 : εE ≤ 1 := by
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha.le
    nlinarith [B.hεEa, mul_le_mul_of_nonneg_right h1 hεE]
  have hE1 : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ 1 := fun x hx => (B.hcold x hx).trans hε1
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hstrip : ∀ (h : ℝ → ℂ) (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0),
      ‖Φ z ((Pr.Sr B.toDummy.hν0).op ((gaugeU (a := a) (c₀ := c₀) hP0).symm (toL2 hh hhs)))‖ ≤
        (10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P)) * ‖toL2 hh hhs‖ := by
    intro h hh hhs
    obtain ⟨Gv, hGv⟩ : ∃ Gv : 𝓗,
        Gv = (Pr.Sr B.toDummy.hν0).op ((gaugeU (a := a) (c₀ := c₀) hP0).symm (toL2 hh hhs)) :=
      ⟨_, rfl⟩
    rw [← hGv]
    obtain ⟨u, hu⟩ : ∃ u : ouDomain ha, (u : 𝓗) = Φ z Gv := ⟨⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩, rfl⟩
    rw [← hu]
    have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] gaugeSrc a ν P c₀ Pr.F h := by
      rw [hGv]; exact sr_gauge_ae (a := a) hP0 (Pr.Sr B.toDummy.hν0) hh hhs hZP'
    have hGrc : Continuous (gaugeSrc a ν P c₀ Pr.F h) := continuous_gaugeSrc B.hFc hh
    have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhs ht
    have hGr0 : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), gaugeSrc a ν P c₀ Pr.F h x = 0 := fun x hx =>
      Bd.gaugeSrc_zero_out hhv (Or.inl hx.2)
    have hGr_cold : ∀ x, x ≤ xof P c₀ (-Z) → gaugeSrc a ν P c₀ Pr.F h x = 0 := fun x hx =>
      Bd.gaugeSrc_zero_out hhv (Or.inl hx)
    have hGrZ : ∀ x, xof P c₀ Z ≤ x → gaugeSrc a ν P c₀ Pr.F h x = 0 := fun x hx =>
      Bd.gaugeSrc_zero_out hhv (Or.inr hx)
    have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := by
      have hsub : u = ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ := Subtype.ext hu
      rw [hsub]; exact HΦ.right z hzΦ Gv
    have hVm' : ∀ x, Pr.Vm.f x = Pr.μ - Pr.E x := fun _ => rfl
    have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
    have hsq := domain_sq_facts ha u Bd.xc_pos.le
    have hurd' : ∀ x, 0 < x → HasDerivAt (ouRep ha (u : 𝓗)) (ouRepD ha (u : 𝓗) x) x :=
      (ouRep_domain ha u).2.2.1
    have hu₁ : ∀ x, 0 < x → HasDerivAt (ouRepD ha (u : 𝓗)) ((ν : ℂ)⁻¹ *
        (((a * x : ℝ) : ℂ) * ouRepD ha (u : 𝓗) x + (z - Pr.μ + Pr.E x) * ouRep ha (u : 𝓗) x -
          gaugeSrc a ν P c₀ Pr.F h x)) x :=
      fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u huG hGrc.continuousOn hGG hx
    set xc := xof P c₀ (-Z)
    set Kz := C₀ + 1
    set BM := 4 * Kz + 36 * √Kz + 13
    set Hν : ℂ := evenV ν a (z - a - Pr.μ) xc + ((a * xc / ν : ℝ) : ℂ)
    have hrob : ‖ouRepD ha (u : 𝓗) xc - Hν * ouRep ha (u : 𝓗) xc‖ ≤
        2 * Real.exp a * εE * ‖ouRep ha (u : 𝓗) xc‖ :=
      fuel_cold_robin_wide ha ha9 hν1 hν2.le B.hμ0 B.hμ1 B.hzre hR576 hVm' hVc B.hEc B.hE0
        u huG hGrc.continuousOn hGG Bd.xc_pos Bd.xc_le hεE hε1 hGr0 B.hcold
    have hRobx := hRob xc ⟨Bd.xc_ge34, Bd.xc_le⟩
    have hHc : 2 * Real.exp a * εE + a * xc / (2 * ν) ≤ Hν.re := by
      have hsplit : Hν.re - a * xc / (2 * ν) =
          (evenV ν a (z - a - Pr.μ) xc + ((a * xc / (2 * ν) : ℝ) : ℂ)).re := by
        simp only [Hν, Complex.add_re, Complex.ofReal_re]; ring
      linarith [hRobx.1, B.hεEa]
    have hVx := hEv xc ⟨Bd.xc_pos.le, Bd.xc_le⟩
    have hHcn : ‖Hν‖ ≤ (BM + 2) * a := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := Bd.xc_pos.le; positivity)]
      have : a * xc / ν ≤ 2 * a := by rw [div_le_iff₀ hν]; nlinarith [Bd.xc_le]
      linarith [hVx.2.2.1]
    have hfb := trans_block_fuel_wide B hh hhs hurd' hu₁ hsq.1 hsq.2.1 hsq.2.2 hrob hHc hHcn
    have hσc : Continuous fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t :=
      (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
    have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z Pr.F t : ℂ) * h t = 0 :=
      fun t ht => by rw [hhs t ht, mul_zero]
    have hσb : ∀ t ∈ Icc (-Z) Z, ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ ≤ 2 * uVec t * ‖h t‖ := by
      intro t ht; obtain ⟨-, h0, h2⟩ := Bd.wB_bounds ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hid := (idealSol_bounds hZ0 hσc hσs hh hσb).1
    have hHn_eq : Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) = ‖toL2 hh hhs‖ := (norm_toL2 hZZ hh hhs).symm
    have hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖ ≤
        ((6 * Real.sqrt Crho + 1) * (1 + Z)) * ‖toL2 hh hhs‖ := fun η hη => by
      have h1 := hfb η hη
      have h2 := hid η hη
      have h3 : ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖ ≤
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
            idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ +
          ‖idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
            idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η)
          (idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η)
      rw [hHn_eq] at h1 h2
      have hZ1 : 1 ≤ 1 + Z := by linarith
      have h4 : transFuelD a P c₀ Z δ C₀ Qinf ch εE ≤ 1 + Z := hFD1.trans hZ1
      calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖
          ≤ ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
              idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ +
            ‖idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ := h3
        _ ≤ transFuelD a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hh hhs‖ +
              6 * (1 + Z) * Real.sqrt Crho * ‖toL2 hh hhs‖ := add_le_add h1 h2
        _ ≤ (1 + Z) * ‖toL2 hh hhs‖ + 6 * (1 + Z) * Real.sqrt Crho * ‖toL2 hh hhs‖ := by gcongr
        _ = ((6 * Real.sqrt Crho + 1) * (1 + Z)) * ‖toL2 hh hhs‖ := by ring
    have hcol := column_strip_of_fW Pr ha ha9 hν1 hν2 B.hμ0 B.hμ1 hP0 hZ0 hAZ
      Bd.xc_ge34 Bd.xc_le Bd.xZ_ge (fun η hη => ⟨(Bd.tExp_bounds hη).1, (Bd.tExp_bounds hη).2.2⟩)
      B.hEc B.hzre hR576 hE1 u huG hGG hGrc hGr_cold hGrZ
      (by have := Crho_nonneg; positivity) (norm_nonneg _) hfW
    exact hcol.trans (le_of_eq (by ring))
  exact inter_column_full Pr ha B.toDummy.hν0 hP0 hZ₁ hZ₁Z hxZ12 hTi hT (Φ z)
    (Cstrip := 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P)) (Cf := 64)
    (by have := Crho_nonneg; positivity) (by norm_num) hΦadj hstrip

/-- **Localized column bound on the sector sub-region** (`SectorBlockHyp` with `sectorFuelD ≤ 1`,
and `-(a/4) ≤ z.re`):
`‖Φ_z √r‖ ≤ 10 (6√C_ρ + 1) (1 + Z) / √(a P) + 64 √T`. -/
theorem sector_column_bound (Pr : CoupledProfile) (ha : 0 < a) (ha9 : 9216 ≤ a)
    {ν P c₀ Z Y δ εE Z₁ T : ℝ} {z : ℂ} {C : CutRows a}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : SectorBlockHyp a ν Pr.μ P c₀ Z Y δ εE z Pr.E Pr.F C)
    (hre4 : -(a / 4) ≤ z.re)
    (hFD1 : sectorFuelD P Z Y δ z ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ₁Y : Z₁ + 1 ≤ Y)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 64 * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P) + 64 * Real.sqrt T := by
  have hν := B.hν0; have hP0 := B.hP0; have hZ0 := B.hZ0; have hZZ := B.hZZ
  have hY0 : 0 ≤ Y := by linarith
  have hR576 : 576 * a ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith [hν1]
    nlinarith [B.hR_sec]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith [B.hYZ]))
  have hAZ : a * Z ≤ P := by linarith [B.hτP, mul_nonneg ha.le hZ0]
  have hE1 : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ 1 := fun x hx => (B.hcold x hx).trans B.hεE1
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hYP' : c₀ - P / 2 < -Y := by linarith [B.hYZ]
  have hstrip : ∀ (h : ℝ → ℂ) (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Y) Y → h t = 0),
      ‖Φ z ((Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) hP0).symm (toL2 hh hhs)))‖ ≤
        (10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P)) * ‖toL2 hh hhs‖ := by
    intro h hh hhs
    obtain ⟨Gv, hGv⟩ : ∃ Gv : 𝓗,
        Gv = (Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) hP0).symm (toL2 hh hhs)) := ⟨_, rfl⟩
    rw [← hGv]
    obtain ⟨u, hu⟩ : ∃ u : ouDomain ha, (u : 𝓗) = Φ z Gv := ⟨⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩, rfl⟩
    rw [← hu]
    have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] gaugeSrc a ν P c₀ Pr.F h := by
      rw [hGv]; exact sr_gauge_ae (a := a) hP0 (Pr.Sr B.hν0) hh hhs hYP'
    have hGrc : Continuous (gaugeSrc a ν P c₀ Pr.F h) := continuous_gaugeSrc B.hFc hh
    have hhsZ : ∀ t, t ∉ Icc (-Z) Z → h t = 0 := fun t ht =>
      hhs t fun hm => ht ⟨by linarith [hm.1, B.hYZ], by linarith [hm.2, B.hYZ]⟩
    have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhsZ ht
    have hGr_cold : ∀ x, x ≤ xof P c₀ (-Z) → gaugeSrc a ν P c₀ Pr.F h x = 0 := fun x hx => by
      unfold gaugeSrc
      rw [hhv _ ?_, mul_zero, mul_zero]
      intro hm
      have h1 : c₀ + P * (x - 1) ≤ -Z := by
        unfold xof at hx
        have : x - 1 ≤ (-Z - c₀) / P := by linarith
        rw [le_div_iff₀ hP0] at this; linarith
      linarith [hm.1]
    have hGrZ : ∀ x, xof P c₀ Z ≤ x → gaugeSrc a ν P c₀ Pr.F h x = 0 := fun x hx => by
      unfold gaugeSrc
      rw [hhv _ ?_, mul_zero, mul_zero]
      intro hm
      have h1 : Z ≤ c₀ + P * (x - 1) := by
        unfold xof at hx
        have : (Z - c₀) / P ≤ x - 1 := by linarith
        rw [div_le_iff₀ hP0] at this; linarith
      linarith [hm.2]
    have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := by
      have hsub : u = ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ := Subtype.ext hu
      rw [hsub]; exact HΦ.right z hzΦ Gv
    have hfb := sector_block_fuel Pr ha hν1 hν2 B u hh hhs huG hGG
    have hσc : Continuous fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t :=
      (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
    have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z Pr.F t : ℂ) * h t = 0 :=
      fun t ht => by rw [hhsZ t ht, mul_zero]
    have hσb : ∀ t ∈ Icc (-Z) Z, ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ ≤ 2 * uVec t * ‖h t‖ := by
      intro t ht; obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hid := (idealSol_bounds hZ0 hσc hσs hh hσb).1
    have hL_eq : toL2 hh hhs = toL2 hh hhsZ := Lp.ext ((toL2_ae hh hhs).trans (toL2_ae hh hhsZ).symm)
    have hHn_eq : Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) = ‖toL2 hh hhs‖ := by
      rw [hL_eq]; exact (norm_toL2 hZZ hh hhsZ).symm
    have hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖ ≤
        ((6 * Real.sqrt Crho + 1) * (1 + Z)) * ‖toL2 hh hhs‖ := fun η hη => by
      have h1 := hfb η hη
      have h2 := hid η hη
      have h3 : ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖ ≤
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
            idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ +
          ‖idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
            idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η)
          (idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η)
      rw [hHn_eq] at h1 h2
      have h4 : sectorFuelD P Z Y δ z ≤ 1 + Z := hFD1.trans (by linarith)
      calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η‖
          ≤ ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : 𝓗)) η -
              idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ +
            ‖idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ := h3
        _ ≤ sectorFuelD P Z Y δ z * ‖toL2 hh hhs‖ +
              6 * (1 + Z) * Real.sqrt Crho * ‖toL2 hh hhs‖ := add_le_add h1 h2
        _ ≤ (1 + Z) * ‖toL2 hh hhs‖ + 6 * (1 + Z) * Real.sqrt Crho * ‖toL2 hh hhs‖ := by gcongr
        _ = ((6 * Real.sqrt Crho + 1) * (1 + Z)) * ‖toL2 hh hhs‖ := by ring
    have hcol := column_strip_of_fW Pr ha ha9 hν1 hν2 B.hμ0 B.hμ1 hP0 hZ0 hAZ
      B.xc_ge34 B.xc_le B.xZ_ge (fun η hη => ⟨(B.tExp_bounds hη).1, (B.tExp_bounds hη).2.2⟩)
      B.hEc hre4 hR576 hE1 u huG hGG hGrc hGr_cold hGrZ
      (by have := Crho_nonneg; positivity) (norm_nonneg _) hfW
    exact hcol.trans (le_of_eq (by ring))
  exact inter_column_full Pr ha B.hν0 hP0 hZ₁ hZ₁Y hxZ12 hTi hT (Φ z)
    (Cstrip := 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * P)) (Cf := 64)
    (by have := Crho_nonneg; positivity) (by norm_num) hΦadj hstrip

end RangeColumnBounds

end ThermoBlowup.SpecChain
