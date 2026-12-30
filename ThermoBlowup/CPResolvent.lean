/-
Copyright (c) 2026. All rights reserved.

# The coupled resolvent through rows and columns (Proposition `centralprojv4:resolvent`)

The exact coupled reconstruction (`elimSol`, `elim_solves`)
`h = (I - S_z)⁻¹√r(Γ_zg_v + ν⁻¹Γ_zEΦ_zg_u)`, `u = Φ_zg_u - νΦ_z√rh`,
`v = Γ_zg_v + ν⁻¹Γ_zEΦ_zg_u + 𝒦_z√rh` is bounded with the scalar ordinary bounds of `Φ_z`, `Γ_z`,
`𝒦_z`, the rows `√rΓ_z`, `√r𝒦_z`, the columns `Φ_z√r`, `𝒦_z√r` and the Schur inverse, without
any supremum of `√r` (`elim_bound_rc`); `Γ_zEΦ_z = Γ_z - 𝒦_z` (equation
`centralprojv4:coupledresolvent`). Every resolvent family of the coupled operator equals the
reconstruction (`coupled_eq_elimSol`), so `‖R(z)‖` obeys the same bound (`coupled_norm_rc`).
-/
import ThermoBlowup.FastOrdinary
import ThermoBlowup.CentralTraceBlocks

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section ElimRC

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable (sr ME : Mult) (Γ Φ W : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a)))

set_option maxHeartbeats 1000000 in
/-- **The elimination bounded through rows and columns**: with `‖Φ‖ ≤ A_Φ`, `‖Γ‖ ≤ A_Γ`,
`‖𝒦‖ ≤ A_K`, rows `‖√rΓ‖ ≤ ρ_Γ`, `‖√r𝒦‖ ≤ ρ_K`, columns `‖Φ√r‖ ≤ κ_Φ`, `‖𝒦√r‖ ≤ κ_K` and
`‖W‖ ≤ M`: `‖elimSol g‖ ≤ (A_Φ + 3A_Γ + 2A_K + (κ_Φ + κ_K)M(3ρ_Γ + 2ρ_K))‖g‖`. -/
theorem elim_bound_rc {AΦ AΓ AK ρΓ ρK κΦ κK M : ℝ} (hAΦ : ‖Φ‖ ≤ AΦ) (hAΓ : ‖Γ‖ ≤ AΓ)
    (hK0 : 0 ≤ AK) (hAK : ∀ x, ‖Γ (x - ME.op (Φ x))‖ ≤ AK * ‖x‖)
    (hρΓ0 : 0 ≤ ρΓ) (hρΓ : ∀ x, ‖sr.op (Γ x)‖ ≤ ρΓ * ‖x‖)
    (hρK0 : 0 ≤ ρK) (hρK : ∀ x, ‖sr.op (Γ (x - ME.op (Φ x)))‖ ≤ ρK * ‖x‖)
    (hκΦ0 : 0 ≤ κΦ) (hκΦ : ∀ x, ‖Φ (sr.op x)‖ ≤ κΦ * ‖x‖)
    (hκK0 : 0 ≤ κK) (hκK : ∀ x, ‖Γ (sr.op x - ME.op (Φ (sr.op x)))‖ ≤ κK * ‖x‖)
    (hM : ‖W‖ ≤ M) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (g : 𝓗 × 𝓗) :
    ‖elimSol ν sr ME Γ Φ W g‖ ≤
      (AΦ + (3 * AΓ + 2 * AK) + (κΦ + κK) * (M * (3 * ρΓ + 2 * ρK))) * ‖g‖ := by
  have hΦ0 : 0 ≤ AΦ := (norm_nonneg _).trans hAΦ
  have hΓ0 : 0 ≤ AΓ := (norm_nonneg _).trans hAΓ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set n := ‖g‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hg1 : ‖g.1‖ ≤ n := norm_fst_le g
  have hg2 : ‖g.2‖ ≤ n := norm_snd_le g
  have hΦx : ∀ x, ‖Φ x‖ ≤ AΦ * ‖x‖ := fun x =>
    (Φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hAΦ (norm_nonneg _))
  have hΓx : ∀ x, ‖Γ x‖ ≤ AΓ * ‖x‖ := fun x =>
    (Γ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hAΓ (norm_nonneg _))
  have hWx : ∀ x, ‖W x‖ ≤ M * ‖x‖ := fun x =>
    (W.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hGE : ∀ x, ‖Γ (ME.op (Φ x))‖ ≤ (AΓ + AK) * ‖x‖ := by
    intro x
    have e : Γ (ME.op (Φ x)) = Γ x - Γ (x - ME.op (Φ x)) := by rw [map_sub]; abel
    rw [e]
    calc ‖Γ x - Γ (x - ME.op (Φ x))‖ ≤ ‖Γ x‖ + ‖Γ (x - ME.op (Φ x))‖ := norm_sub_le _ _
      _ ≤ AΓ * ‖x‖ + AK * ‖x‖ := add_le_add (hΓx x) (hAK x)
      _ = (AΓ + AK) * ‖x‖ := by ring
  have hsGE : ∀ x, ‖sr.op (Γ (ME.op (Φ x)))‖ ≤ (ρΓ + ρK) * ‖x‖ := by
    intro x
    have e : sr.op (Γ (ME.op (Φ x))) = sr.op (Γ x) - sr.op (Γ (x - ME.op (Φ x))) := by
      rw [map_sub, map_sub]; abel
    rw [e]
    calc ‖sr.op (Γ x) - sr.op (Γ (x - ME.op (Φ x)))‖
        ≤ ‖sr.op (Γ x)‖ + ‖sr.op (Γ (x - ME.op (Φ x)))‖ := norm_sub_le _ _
      _ ≤ ρΓ * ‖x‖ + ρK * ‖x‖ := add_le_add (hρΓ x) (hρK x)
      _ = (ρΓ + ρK) * ‖x‖ := by ring
  have hνinv : ‖((ν : ℂ))⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  set B₀ := 3 * AΓ + 2 * AK with hB₀
  have hv₀ : ‖Γ (elimX0 ν ME Φ g)‖ ≤ B₀ * n := by
    have e : Γ (elimX0 ν ME Φ g) = Γ g.2 + ((ν : ℂ))⁻¹ • Γ (ME.op (Φ g.1)) := by
      show Γ (g.2 + ((ν : ℂ))⁻¹ • ME.op (Φ g.1)) = _
      rw [map_add, map_smul]
    rw [e]
    calc ‖Γ g.2 + ((ν : ℂ))⁻¹ • Γ (ME.op (Φ g.1))‖
        ≤ ‖Γ g.2‖ + ‖((ν : ℂ))⁻¹‖ * ‖Γ (ME.op (Φ g.1))‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ AΓ * n + 2 * ((AΓ + AK) * n) :=
          add_le_add ((hΓx _).trans (mul_le_mul_of_nonneg_left hg2 hΓ0))
            (mul_le_mul hνinv ((hGE _).trans (mul_le_mul_of_nonneg_left hg1 (by positivity)))
              (norm_nonneg _) (by norm_num))
      _ = B₀ * n := by rw [hB₀]; ring
  set R₀ := 3 * ρΓ + 2 * ρK with hR₀
  have hsv₀ : ‖sr.op (Γ (elimX0 ν ME Φ g))‖ ≤ R₀ * n := by
    have e : sr.op (Γ (elimX0 ν ME Φ g)) =
        sr.op (Γ g.2) + ((ν : ℂ))⁻¹ • sr.op (Γ (ME.op (Φ g.1))) := by
      show sr.op (Γ (g.2 + ((ν : ℂ))⁻¹ • ME.op (Φ g.1))) = _
      rw [map_add, map_smul, map_add, map_smul]
    rw [e]
    calc ‖sr.op (Γ g.2) + ((ν : ℂ))⁻¹ • sr.op (Γ (ME.op (Φ g.1)))‖
        ≤ ‖sr.op (Γ g.2)‖ + ‖((ν : ℂ))⁻¹‖ * ‖sr.op (Γ (ME.op (Φ g.1)))‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ ρΓ * n + 2 * ((ρΓ + ρK) * n) :=
          add_le_add ((hρΓ _).trans (mul_le_mul_of_nonneg_left hg2 hρΓ0))
            (mul_le_mul hνinv ((hsGE _).trans (mul_le_mul_of_nonneg_left hg1 (by positivity)))
              (norm_nonneg _) (by norm_num))
      _ = R₀ * n := by rw [hR₀]; ring
  set h := elimH ν sr ME Γ Φ W g with hhdef
  have hh : ‖h‖ ≤ M * (R₀ * n) :=
    (hWx _).trans (mul_le_mul_of_nonneg_left hsv₀ hM0)
  have hu : ‖(elimSol ν sr ME Γ Φ W g).1‖ ≤ AΦ * n + κΦ * (M * (R₀ * n)) := by
    show ‖Φ (g.1 - (ν : ℂ) • sr.op h)‖ ≤ _
    have hνn : ‖(ν : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hν2
    rw [map_sub, map_smul]
    calc ‖Φ g.1 - (ν : ℂ) • Φ (sr.op h)‖ ≤ ‖Φ g.1‖ + ‖(ν : ℂ)‖ * ‖Φ (sr.op h)‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ AΦ * n + 1 * (κΦ * (M * (R₀ * n))) :=
          add_le_add ((hΦx _).trans (mul_le_mul_of_nonneg_left hg1 hΦ0))
            (mul_le_mul hνn ((hκΦ h).trans (mul_le_mul_of_nonneg_left hh hκΦ0))
              (norm_nonneg _) zero_le_one)
      _ = AΦ * n + κΦ * (M * (R₀ * n)) := by ring
  have hv : ‖(elimSol ν sr ME Γ Φ W g).2‖ ≤ B₀ * n + κK * (M * (R₀ * n)) := by
    show ‖Γ (elimX0 ν ME Φ g + (sr.op h - ME.op (Φ (sr.op h))))‖ ≤ _
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hv₀ ((hκK h).trans
      (mul_le_mul_of_nonneg_left hh hκK0)))
  have hmax : ‖elimSol ν sr ME Γ Φ W g‖ ≤
      ‖(elimSol ν sr ME Γ Φ W g).1‖ + ‖(elimSol ν sr ME Γ Φ W g).2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc ‖elimSol ν sr ME Γ Φ W g‖
      ≤ (AΦ * n + κΦ * (M * (R₀ * n))) + (B₀ * n + κK * (M * (R₀ * n))) :=
        hmax.trans (add_le_add hu hv)
    _ = (AΦ + B₀ + (κΦ + κK) * (M * R₀)) * n := by ring

end ElimRC

section CoupledRC

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Every coupled resolvent is the elimination** at a point where both scalar resolvents are
defined and `I - S_z` is invertible. -/
theorem coupled_eq_elimSol (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    R z = elimSol ν (P.Sr hν) P.ME (Γ z) (Φ z)
      (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) := by
  set W := Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) with hWd
  have hW : ∀ h, W h - schurOp (P.Sr hν) P.ME (Γ z) (Φ z) (W h) = h := by
    intro h
    have e := Ring.mul_inverse_cancel _ hu
    have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T h) e
    simpa [hWd] using this
  refine ContinuousLinearMap.ext fun g => ?_
  have hmem := elimSol_mem (ν := ν) ha (P.Sr hν) P.ME (Γ z) (Φ z) W (HΓ.mem z hzΓ) (HΦ.mem z hzΦ) g
  have hsol := elim_solves ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν) P.ME (P.hβ hν)
    (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) W (HΓ.mem z hzΓ) (HΓ.right z hzΓ) (HΦ.mem z hzΦ)
    (HΦ.right z hzΦ) hW g
  have h := HR.left z hzR ⟨_, hmem⟩
  have e : z • ((⟨_, hmem⟩ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) -
      coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨_, hmem⟩ = g := hsol
  rw [e] at h
  exact h

end CoupledRC

end ThermoBlowup
