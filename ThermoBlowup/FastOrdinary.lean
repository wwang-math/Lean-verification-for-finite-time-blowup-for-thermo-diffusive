/-
Copyright (c) 2026. All rights reserved.

# The coupled resolvent on the ordinary large-frequency region (`fasttransferv4:ordinary`)

**The exact elimination** (`elim_solves`, `elim_injective`, `elim_bound`). For the coupled operator
`𝓛(u, v) = (Tu + M_βv, 𝒜₁v + M_γu + M_ρv)` with `β = -νr`, `γ = ν⁻¹E`, `ρ = r = (√r)²`, given
two-sided inverses `Γ_z` of `z - 𝒜₁` and `Φ_z` of `z - T` into the Hermite domain, and a two-sided
inverse `W` of `I - S_z`, `S_z = √rΓ_z(I - EΦ_z)√r`, the data `g = (g_u, g_v)` are solved by
`v₀ = Γ_z(g_v + ν⁻¹EΦ_zg_u)`, `h = W√rv₀`, `u = Φ_z(g_u - ν√rh)`, `v = Γ_z(g_v + ν⁻¹EΦ_zg_u + √rh - EΦ_z√rh)`;
`√rv = h` because `h - S_zh = √rv₀`. Homogeneous solutions vanish (`h = S_zh` forces `h = 0`). With
`‖Φ_z‖ ≤ A_Φ`, `‖Γ_z‖ ≤ A_Γ`, `‖𝒦_z‖ ≤ A_K` (`𝒦_z = Γ_z(I - EΦ_z)`), `‖√r‖ ≤ s`, `‖W‖ ≤ M`:
`‖(z - 𝓛)⁻¹g‖ ≤ (A_Φ + B₀ + s²MB₀(A_Φ + A_K))‖g‖`, `B₀ = 3A_Γ + 2A_K`; the reaction `E` enters only
through `𝒦_z` and `Γ_zEΦ_z = Γ_z - 𝒦_z`.

**The frame factorization** (`frameB_eq`, `bracket_frame`): `B_zu = Γ_z(z - 𝒜_ν - μ)u` on the
Hermite domain, so `𝒦_z = B_zΦ_z` and `‖𝒦_z‖ ≤ ‖B_z‖‖Φ_z‖` with no dependence on `‖E‖_∞`.

**Lemma `fasttransferv4:ordinary`** (`fast_ordinary_resolvent`): for a coupled profile, on
`Re z ≥ -ca` (`c ≤ 1/8`), `R = |z| ≥ (4c + 3)a`, if `I - S_z` is invertible with inverse of norm
`≤ M_z`, then `z - 𝓛` is invertible with `‖(z - 𝓛)⁻¹‖ ≤ 98/R + 4512‖r‖_∞M_z/R²`.
-/
import ThermoBlowup.KernelBracket

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section Elimination

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `X₀g = g_v + ν⁻¹EΦg_u`. -/
noncomputable def elimX0 (ν : ℝ) (ME : Mult) (Φ : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) : (Lp ℂ 2 (ouMeasure a)) × (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a)) :=
  ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a)) +
    ((ν : ℂ)⁻¹) • ((ME.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))).comp (Φ.comp (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a)))))

/-- `h = W√rΓX₀g`. -/
noncomputable def elimH (ν : ℝ) (sr ME : Mult) (Γ Φ W : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) : (Lp ℂ 2 (ouMeasure a)) × (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a)) :=
  W.comp ((sr.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))).comp (Γ.comp (elimX0 ν ME Φ)))

/-- **The solution operator** `g ↦ (Φ(g_u - ν√rh), Γ(X₀g + √rh - EΦ√rh))`. -/
noncomputable def elimSol (ν : ℝ) (sr ME : Mult) (Γ Φ W : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) : (Lp ℂ 2 (ouMeasure a)) × (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a)) × (Lp ℂ 2 (ouMeasure a)) :=
  (Φ.comp (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a)) -
      (ν : ℂ) • ((sr.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))).comp (elimH ν sr ME Γ Φ W)))).prod
    (Γ.comp (elimX0 ν ME Φ + ((sr.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) - (ME.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))).comp
      (Φ.comp (sr.op : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))))).comp (elimH ν sr ME Γ Φ W)))

variable (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ sr ME : Mult)
  (hβ : ∀ u : (Lp ℂ 2 (ouMeasure a)), β.op u = (-(ν : ℂ)) • sr.op (sr.op u))
  (hγ : ∀ u : (Lp ℂ 2 (ouMeasure a)), γ.op u = (ν : ℂ)⁻¹ • ME.op u)
  (hρ : ∀ u : (Lp ℂ 2 (ouMeasure a)), ρ.op u = sr.op (sr.op u))
  (z : ℂ) (Γ Φ W : (Lp ℂ 2 (ouMeasure a)) →L[ℂ] (Lp ℂ 2 (ouMeasure a))) (hΓm : ∀ g, Γ g ∈ ouDomain ha)
  (hΓi : ∀ g, z • Γ g - ouGen ha ⟨Γ g, hΓm g⟩ = g)
  (hΦm : ∀ g, Φ g ∈ ouDomain ha)
  (hΦi : ∀ g, z • Φ g - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ g, hΦm g⟩ = g)
  (hW : ∀ h, W h - schurOp sr ME Γ Φ (W h) = h)

include hΓm hΦm in
lemma elimSol_mem (g : 𝓗 × 𝓗) :
    elimSol ν sr ME Γ Φ W g ∈ (ouDomain ha).prod (ouDomain ha) :=
  Submodule.mem_prod.mpr ⟨hΦm _, hΓm _⟩

include hβ hγ hρ hΓi hΦi hW in
/-- **The elimination solves the coupled system**: `(z - 𝓛)(elimSol g) = g`. -/
theorem elim_solves (g : 𝓗 × 𝓗) :
    z • elimSol ν sr ME Γ Φ W g -
      coupledOp ha hν1 hν2 Vm β γ ρ
        ⟨elimSol ν sr ME Γ Φ W g, elimSol_mem ha sr ME Γ Φ W hΓm hΦm g⟩ = g := by
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set h := elimH ν sr ME Γ Φ W g with hh
  set x₀ := elimX0 ν ME Φ g with hx₀
  set y := g.1 - (ν : ℂ) • sr.op h with hy
  set x := x₀ + (sr.op h - ME.op (Φ (sr.op h))) with hx
  have hx₀e : x₀ = g.2 + (ν : ℂ)⁻¹ • ME.op (Φ g.1) := rfl
  -- `√rv = h`
  have hfix : sr.op (Γ x₀) + schurOp sr ME Γ Φ h = h := by
    have h1 : h - schurOp sr ME Γ Φ h = sr.op (Γ x₀) := hW _
    rw [← h1]; abel
  have hsv : sr.op (Γ x) = h := by
    have e : sr.op (Γ x) = sr.op (Γ x₀) + schurOp sr ME Γ Φ h := by
      rw [hx, map_add, map_add, schurOp_apply]
    rw [e, hfix]
  have h1 : z • Φ y - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ y, hΦm y⟩ = y := hΦi y
  have h2 : z • Γ x - ouGen ha ⟨Γ x, hΓm x⟩ = x := hΓi x
  refine Prod.ext ?_ ?_
  · show z • Φ y - (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ y, hΦm y⟩ + β.op (Γ x)) =
      g.1
    rw [hβ, hsv]
    have e : z • Φ y - (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ y, hΦm y⟩ +
        (-(ν : ℂ)) • sr.op h) = (z • Φ y - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
          ⟨Φ y, hΦm y⟩) + (ν : ℂ) • sr.op h := by
      rw [neg_smul]; abel
    rw [e, h1, hy]
    abel
  · show z • Γ x - (ouGen ha ⟨Γ x, hΓm x⟩ + (γ.op (Φ y) + ρ.op (Γ x))) = g.2
    rw [hγ, hρ, hsv]
    have e1 : (ν : ℂ)⁻¹ • ME.op (Φ y) = (ν : ℂ)⁻¹ • ME.op (Φ g.1) - ME.op (Φ (sr.op h)) := by
      rw [hy, map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hν0,
        one_smul]
    have e2 : z • Γ x - (ouGen ha ⟨Γ x, hΓm x⟩ + ((ν : ℂ)⁻¹ • ME.op (Φ g.1) -
        ME.op (Φ (sr.op h)) + sr.op h)) = (z • Γ x - ouGen ha ⟨Γ x, hΓm x⟩) -
          ((ν : ℂ)⁻¹ • ME.op (Φ g.1) - ME.op (Φ (sr.op h)) + sr.op h) := by abel
    rw [e1, e2, h2, hx, hx₀e]
    abel

include hβ hγ hρ hΓi hΦi in
/-- **Homogeneous solutions vanish** when `I - S_z` has a left inverse: `(z - 𝓛)w = 0` gives
`h = √rv = S_zh`, hence `h = 0` and `w = 0`. -/
theorem elim_injective
    (hΓl : ∀ v : ouDomain ha, Γ (z • (v : 𝓗) - ouGen ha v) = v)
    (hT : ∀ u : ouDomain ha, commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
      z • (u : 𝓗) → (u : 𝓗) = 0)
    (hW' : ∀ h, W (h - schurOp sr ME Γ Φ h) = h) (w : (ouDomain ha).prod (ouDomain ha))
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗)) : (w : 𝓗 × 𝓗) = 0 := by
  obtain ⟨hS, hz⟩ := schur_of_eigen ha hν1 hν2 Vm β γ ρ sr ME hβ hγ hρ z Γ Φ hΓl hΦm hΦi hT w hw
  apply hz
  have := hW' (sr.op (w : 𝓗 × 𝓗).2)
  rw [hS, sub_self, map_zero] at this
  exact this.symm

/-- **The norm of the elimination**: with `‖Φ‖ ≤ A_Φ`, `‖Γ‖ ≤ A_Γ`, `‖Γ(I - EΦ)‖ ≤ A_K`,
`‖√r‖ ≤ s`, `‖W‖ ≤ M`: `‖elimSol g‖ ≤ (A_Φ + B₀ + s²MB₀(A_Φ + A_K))‖g‖`, `B₀ = 3A_Γ + 2A_K`. -/
theorem elim_bound {AΦ AΓ AK s M : ℝ} (hAΦ : ‖Φ‖ ≤ AΦ) (hAΓ : ‖Γ‖ ≤ AΓ) (hK0 : 0 ≤ AK)
    (hAK : ∀ x, ‖Γ (x - ME.op (Φ x))‖ ≤ AK * ‖x‖) (hs : ‖(sr.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ s)
    (hM : ‖W‖ ≤ M) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (g : 𝓗 × 𝓗) :
    ‖elimSol ν sr ME Γ Φ W g‖ ≤
      (AΦ + (3 * AΓ + 2 * AK) + s ^ 2 * M * (3 * AΓ + 2 * AK) * (AΦ + AK)) * ‖g‖ := by
  have hΦ0 : 0 ≤ AΦ := (norm_nonneg _).trans hAΦ
  have hΓ0 : 0 ≤ AΓ := (norm_nonneg _).trans hAΓ
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set n := ‖g‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hg1 : ‖g.1‖ ≤ n := norm_fst_le g
  have hg2 : ‖g.2‖ ≤ n := norm_snd_le g
  have hΦx : ∀ x, ‖Φ x‖ ≤ AΦ * ‖x‖ := fun x =>
    (Φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hAΦ (norm_nonneg _))
  have hΓx : ∀ x, ‖Γ x‖ ≤ AΓ * ‖x‖ := fun x =>
    (Γ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hAΓ (norm_nonneg _))
  have hsx : ∀ x, ‖sr.op x‖ ≤ s * ‖x‖ := fun x =>
    ((sr.op : 𝓗 →L[ℂ] 𝓗).le_opNorm x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hWx : ∀ x, ‖W x‖ ≤ M * ‖x‖ := fun x =>
    (W.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hGE : ∀ x, ‖Γ (ME.op (Φ x))‖ ≤ (AΓ + AK) * ‖x‖ := by
    intro x
    have e : Γ (ME.op (Φ x)) = Γ x - Γ (x - ME.op (Φ x)) := by rw [map_sub]; abel
    rw [e]
    calc ‖Γ x - Γ (x - ME.op (Φ x))‖ ≤ ‖Γ x‖ + ‖Γ (x - ME.op (Φ x))‖ := norm_sub_le _ _
      _ ≤ AΓ * ‖x‖ + AK * ‖x‖ := add_le_add (hΓx x) (hAK x)
      _ = (AΓ + AK) * ‖x‖ := by ring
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
  set h := elimH ν sr ME Γ Φ W g with hhdef
  have hh : ‖h‖ ≤ M * (s * (B₀ * n)) :=
    (hWx _).trans (mul_le_mul_of_nonneg_left ((hsx _).trans
      (mul_le_mul_of_nonneg_left hv₀ hs0)) hM0)
  have hsh : ‖sr.op h‖ ≤ s * (M * (s * (B₀ * n))) :=
    (hsx h).trans (mul_le_mul_of_nonneg_left hh hs0)
  have hu : ‖(elimSol ν sr ME Γ Φ W g).1‖ ≤ AΦ * (n + s * (M * (s * (B₀ * n)))) := by
    show ‖Φ (g.1 - (ν : ℂ) • sr.op h)‖ ≤ _
    refine (hΦx _).trans (mul_le_mul_of_nonneg_left ?_ hΦ0)
    have hνn : ‖(ν : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hν2
    calc ‖g.1 - (ν : ℂ) • sr.op h‖ ≤ ‖g.1‖ + ‖(ν : ℂ)‖ * ‖sr.op h‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ n + 1 * (s * (M * (s * (B₀ * n)))) :=
          add_le_add hg1 (mul_le_mul hνn hsh (norm_nonneg _) zero_le_one)
      _ = n + s * (M * (s * (B₀ * n))) := by ring
  have hv : ‖(elimSol ν sr ME Γ Φ W g).2‖ ≤ B₀ * n + AK * (s * (M * (s * (B₀ * n)))) := by
    show ‖Γ (elimX0 ν ME Φ g + (sr.op h - ME.op (Φ (sr.op h))))‖ ≤ _
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hv₀ ((hAK _).trans
      (mul_le_mul_of_nonneg_left hsh hK0)))
  have hmax : ‖elimSol ν sr ME Γ Φ W g‖ ≤
      ‖(elimSol ν sr ME Γ Φ W g).1‖ + ‖(elimSol ν sr ME Γ Φ W g).2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc ‖elimSol ν sr ME Γ Φ W g‖
      ≤ AΦ * (n + s * (M * (s * (B₀ * n)))) + (B₀ * n + AK * (s * (M * (s * (B₀ * n))))) :=
        hmax.trans (add_le_add hu hv)
    _ = (AΦ + B₀ + s ^ 2 * M * B₀ * (AΦ + AK)) * n := by ring

end Elimination

/-! ### The frame factorization `𝒦_z = B_zΦ_z` -/

section Frame

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-- **`B_z = Γ_z(z - 𝒜_ν - μ)` on the Hermite domain**, with `𝒜_ν = Λ𝒜₁` in Hermite coordinates. -/
theorem frameB_eq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {z : ℂ} (hz : -(a / 8) ≤ z.re)
    (hz0 : z ≠ 0) (μ : ℝ) (u : ouDomain ha) :
    frameB ha hz hz0 ν μ (u : 𝓗) = freeResolvent ha hz hz0
      (z • (u : 𝓗) - hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha u) -
        (μ : ℂ) • (u : 𝓗)) := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_frameB, repr_freeResolvent, map_sub, map_sub, map_smul, map_smul, lp.coeFn_sub,
    lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, repr_hermOp, lamUnit_apply, repr_ouGen, repr_ouGen]
  have h1 := resCoeff_mul ha hz hz0 n
  have hθ : (2 * (a : ℂ) * ((n : ℂ) + 1)) * thetaC n =
      (a : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) := by
    have hn : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    simp only [thetaC]
    push_cast
    field_simp
  simp only [dilShift]
  push_cast
  push_cast at hθ
  linear_combination (-(((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n)) * h1 -
    ((1 - (ν : ℂ)) * resCoeff a z n * (((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (n + 1))) * hθ

/-- `M_{μ - E}w = μw - M_Ew`. -/
lemma CoupledProfile.Vm_op (P : CoupledProfile) (w : 𝓗) :
    P.Vm.op w = (P.μ : ℂ) • w - P.ME.op w := by
  apply Lp.ext
  filter_upwards [P.Vm.op_ae w, P.ME.op_ae w, Lp.coeFn_sub ((P.μ : ℂ) • w) (P.ME.op w),
    Lp.coeFn_smul (P.μ : ℂ) w] with x h1 h2 h3 h4
  rw [h1, h3, Pi.sub_apply, h4, Pi.smul_apply, h2, smul_eq_mul]
  show (((P.μ - P.E x : ℝ)) : ℂ) * w x = (P.μ : ℂ) * w x - (P.E x : ℂ) * w x
  push_cast; ring

/-- **The frame factorization of the bracket**: for a right inverse `Φ_z` of `z - T`,
`Γ_z(x - EΦ_zx) = B_zΦ_zx`. -/
theorem bracket_frame (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {z : ℂ}
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound ⟨Φ g, hm g⟩ = g)
    (x : 𝓗) :
    freeResolvent ha hz hz0 (x - P.ME.op (Φ x)) = frameB ha hz hz0 ν P.μ (Φ x) := by
  have h1 := hΦ x
  have hT : commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound ⟨Φ x, hm x⟩ =
      hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha ⟨Φ x, hm x⟩) +
        ((P.μ : ℂ) • Φ x - P.ME.op (Φ x)) := by
    rw [commonOp, ← P.Vm_op]; rfl
  have e : z • Φ x - hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
      (ouGen ha ⟨Φ x, hm x⟩) - (P.μ : ℂ) • Φ x = x - P.ME.op (Φ x) := by
    rw [hT] at h1
    calc z • Φ x - hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
          (ouGen ha ⟨Φ x, hm x⟩) - (P.μ : ℂ) • Φ x =
        (z • Φ x - (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
          (ouGen ha ⟨Φ x, hm x⟩) + ((P.μ : ℂ) • Φ x - P.ME.op (Φ x)))) - P.ME.op (Φ x) := by
          abel
      _ = x - P.ME.op (Φ x) := by rw [h1]
  rw [show (Φ x : 𝓗) = ((⟨Φ x, hm x⟩ : ouDomain ha) : 𝓗) from rfl, frameB_eq ha hν1 hν2 hz hz0]
  exact congrArg _ e.symm

end Frame

/-! ### Lemma `fasttransferv4:ordinary` -/

section FastOrdinary

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Lemma `fasttransferv4:ordinary`**: for a coupled profile with `0 ≤ μ ≤ a`, on `Re z ≥ -ca`
(`c ≤ 1/8`), `R = |z| ≥ (4c + 3)a`, given the scalar fuel inverse `Φ_z` (any right inverse of
`z - T` into the domain) and a two-sided inverse `W` of `I - S_z` with `‖W‖ ≤ M_z`, the coupled
operator `z - 𝓛` has a bounded inverse into the product domain with
`‖(z - 𝓛)⁻¹‖ ≤ 98/R + 4512‖r‖_∞M_z/R²` (`‖r‖_∞ ≤ ν⁻¹K_F`), and `z` is not an eigenvalue. -/
theorem fast_ordinary_resolvent (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hμ0 : 0 ≤ P.μ) (hμa : P.μ ≤ a) {c : ℝ} (hc0 : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound ⟨Φ g, hm g⟩ = g)
    (W : 𝓗 →L[ℂ] 𝓗) {M : ℝ} (hM : ‖W‖ ≤ M)
    (hW : ∀ h, W h - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (freeResolvent ha hz8 hz0) Φ
      (W h) = h)
    (hW' : ∀ h, W (h - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (freeResolvent ha hz8 hz0) Φ h) =
      h) :
    ∃ Rz : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗, ∃ hRm : ∀ g, Rz g ∈ (ouDomain ha).prod (ouDomain ha),
      (∀ g, z • Rz g - P.L ha hν1 hν2 ⟨Rz g, hRm g⟩ = g) ∧
      (∀ w : (ouDomain ha).prod (ouDomain ha), P.L ha hν1 hν2 w = z • (w : 𝓗 × 𝓗) →
        (w : 𝓗 × 𝓗) = 0) ∧
      ‖Rz‖ ≤ 98 / ‖z‖ + 4512 * (ν⁻¹ * P.KF) * M / ‖z‖ ^ 2 := by
  have hν : 0 < ν := by linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hVμ : ∀ x, P.Vm.f x ≤ P.μ := fun x => by
    show P.μ - P.E x ≤ P.μ
    linarith [P.hE0 x]
  have hT : ∀ u : ouDomain ha, commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound u =
      z • (u : 𝓗) → (u : 𝓗) = 0 := by
    intro u hu
    have h := commonOp_green_bound (hν1 := hν1) (hν2 := hν2) (hV := P.Vm.meas) (hK0 := P.Vm.K0)
      (hK := P.Vm.bound) hVμ hμa hc0 hzre hzR u
    rw [hu, sub_self, norm_zero, mul_zero, mul_zero] at h
    have hB : 0 ≤ (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 := by
      have := formD2_nonneg u
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ 0 := by nlinarith only [h, hB, hzpos]
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm h2 (sq_nonneg _)))
  obtain ⟨hΦn, -⟩ := commonOp_green_inv_bounds (hν1 := hν1) (hν2 := hν2) (hV := P.Vm.meas)
    (hK0 := P.Vm.K0) (hK := P.Vm.bound) hVμ hμa hc0 hzre hzR Φ hm hΦ
  set Γ := freeResolvent ha hz8 hz0 with hΓdef
  have hΓn : ‖Γ‖ ≤ 2 / ‖z‖ := by
    rw [le_div_iff₀ hzpos, mul_comm]; exact norm_freeResolvent_le ha hz8 hz0
  have hδ : (3 : ℝ) * a ≤ ‖z‖ := by nlinarith
  have hB := norm_frameB_le (ν := ν) (μ := P.μ) ha (by norm_num : (0 : ℝ) < 3) hz8 hδ hz0 hν1 hν2
    hμ0 hμa
  have hAK : ∀ x, ‖Γ (x - P.ME.op (Φ x))‖ ≤ 44 / ‖z‖ * ‖x‖ := by
    intro x
    rw [hΓdef, bracket_frame P ha hν1 hν2 hz8 hz0 Φ hm hΦ x]
    calc ‖frameB ha hz8 hz0 ν P.μ (Φ x)‖ ≤ ‖frameB ha hz8 hz0 ν P.μ‖ * ‖Φ x‖ :=
          (frameB ha hz8 hz0 ν P.μ).le_opNorm _
      _ ≤ (9 + 6 / 3) * (4 / ‖z‖ * ‖x‖) :=
          mul_le_mul hB ((Φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg _)))
            (norm_nonneg _) (by norm_num)
      _ = 44 / ‖z‖ * ‖x‖ := by ring
  have hs : ‖((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ √(ν⁻¹ * P.KF) := (P.Sr hν).norm_op_le
  have hs2 : √(ν⁻¹ * P.KF) ^ 2 = ν⁻¹ * P.KF :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) P.KF0)
  refine ⟨elimSol ν (P.Sr hν) P.ME Γ Φ W,
    elimSol_mem ha (P.Sr hν) P.ME Γ Φ W (freeResolvent_mem_ouDomain ha hz8 hz0) hm,
    fun g => elim_solves ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν) P.ME (P.hβ hν)
      (P.hγ hν) (P.hρ hν) z Γ Φ W (freeResolvent_mem_ouDomain ha hz8 hz0)
      (resolvent_right_inverse ha hz8 hz0) hm hΦ hW g,
    fun w hw => elim_injective ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν) P.ME (P.hβ hν)
      (P.hγ hν) (P.hρ hν) z Γ Φ W (freeResolvent_mem_ouDomain ha hz8 hz0)
      (resolvent_right_inverse ha hz8 hz0) hm hΦ (resolvent_left_inverse ha hz8 hz0) hT hW' w hw,
    ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := P.KF0; have : 0 ≤ M := (norm_nonneg _).trans hM; positivity) fun g => ?_
  have hb := elim_bound (P.Sr hν) P.ME Γ Φ W hΦn hΓn (by positivity) hAK hs hM hν1 hν2 g
  refine hb.trans (le_of_eq ?_)
  rw [hs2]
  field_simp
  ring

end FastOrdinary

end ThermoBlowup
