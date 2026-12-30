/-
Copyright (c) 2026. All rights reserved.

# The adjoint fuel operator and the kernel columns (`pocketv4:kernels`, `lowv4:kernels`, `greenV4:scalar`)

The common-weight fuel operator is `T = Λ𝒜₁ + M_V` with `Λ = 1 + (1 - ν)Θ`, `(Θy)ₙ = θₙyₙ₊₁`, on the
Hermite domain. Its adjoint domain is the Hermite domain again (`adjoint_mem_ouDomain`): if
`⟨Tu, w⟩ = ⟨u, f⟩` for every `u` in the domain, then testing with the Hermite functions gives
`2an(Λ*c)ₙ = (M_Vw - f)ₙ`, so `Λ*c` has `(n + 1)(Λ*c)ₙ ∈ ℓ²`, and the lower bidiagonal recursion
`(Λ*c)ₙ = cₙ + (1 - ν)θₙ₋₁cₙ₋₁` transfers this weight to `c` (`lamAdj_weighted`: `(n + 1)cₙ` solves
the same recursion with an `ℓ²` right side, and `Λ*` is invertible).

Consequently the adjoint resolvents have range in the Hermite domain, and since the real numerical
form of `T*` agrees with that of `T`, the energy estimates of `KernelRows.lean` hold for them:
* the adjoint of the regular fuel resolvent: `D(R_f(z)*g) ≤ 130‖I - P_f‖²‖g‖²/(a + |z|)`, and
  the columns `‖k‖⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³` (`CommonHyp.regRes_kernel_col`);
* the left zero eigenvector `ψ` lies in the domain with `D(ψ) ≤ (3a/5)‖ψ‖²`, so the residue
  `P_f* g = (⟨F, g⟩/⟨ψ, F⟩‾)ψ` has columns `‖k‖⁴ ≤ 5a‖P_f‖⁴/|z|⁴` (`CommonHyp.fuel_kernel_col`);
* on `greenV4:region` the scalar fuel inverse is two-sided and its adjoint obeys the same rotated
  coercivity, so the columns satisfy `‖k‖⁴ ≤ 4096/R³ + 512a/R⁴` (`green_fuel_kernel_col`).
-/
import ThermoBlowup.KernelRows

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-! ### The adjoint of the drift matrix -/

section ShiftAdjoint

lemma lp_apply_eq_inner (x : ℓ²) (n : ℕ) :
    (x : ℕ → ℂ) n = inner ℂ (lp.single 2 n (1 : ℂ)) x := by
  rw [lp.inner_single_left]; simp

lemma thetaC_conj (n : ℕ) : conj (thetaC n) = thetaC n := by
  rw [thetaC, Complex.conj_ofReal]

/-- `(Θ*y)ₙ = θₙ₋₁yₙ₋₁` for `n ≥ 1` and `(Θ*y)₀ = 0`. -/
lemma thetaShift_adjoint_apply (y : ℓ²) (n : ℕ) :
    ((ContinuousLinearMap.adjoint thetaShift y : ℓ²) : ℕ → ℂ) n =
      if n = 0 then 0 else thetaC (n - 1) * (y : ℕ → ℂ) (n - 1) := by
  rw [lp_apply_eq_inner, ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  have hterm : ∀ m, inner ℂ ((thetaShift (lp.single 2 n (1 : ℂ)) : ℓ²) m) ((y : ℕ → ℂ) m) =
      if m + 1 = n then thetaC m * (y : ℕ → ℂ) m else 0 := by
    intro m
    rw [thetaShift_apply, lp.single_apply, Pi.single_apply]
    split_ifs with h
    · rw [mul_one, RCLike.inner_apply, thetaC_conj]; ring
    · rw [mul_zero, inner_zero_left]
  simp_rw [hterm]
  rcases n with _ | k
  · simp
  · rw [tsum_eq_single k (fun m hm => by simp [hm])]
    simp

/-- `Λ* = 1 + (1 - ν)Θ*`: `(Λ*y)ₙ = yₙ + (1 - ν)θₙ₋₁yₙ₋₁`. -/
lemma lamAdj_apply {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (y : ℓ²) (n : ℕ) :
    ((ContinuousLinearMap.adjoint ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) y : ℓ²) :
        ℕ → ℂ) n =
      (y : ℕ → ℂ) n + ((1 - ν : ℝ) : ℂ) *
        (if n = 0 then 0 else thetaC (n - 1) * (y : ℕ → ℂ) (n - 1)) := by
  rw [lamUnit_val, map_add, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, thetaShift_adjoint_apply, ContinuousLinearMap.id_apply]

lemma isUnit_lamAdj {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    IsUnit (ContinuousLinearMap.adjoint ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (lamUnit hν1 hν2).isUnit.star

/-- **The weight transfer through `Λ*`**: if `(n + 1)(Λ*c)ₙ ∈ ℓ²` then `(n + 1)cₙ ∈ ℓ²`. -/
theorem lamAdj_weighted {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (c : ℓ²)
    (hy : Memℓp (fun n : ℕ => ((n : ℂ) + 1) *
      ((ContinuousLinearMap.adjoint ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) c : ℓ²) :
        ℕ → ℂ) n) 2) :
    Memℓp (fun n : ℕ => ((n : ℂ) + 1) * (c : ℕ → ℂ) n) 2 := by
  set L := ContinuousLinearMap.adjoint ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hL
  set q : ℂ := ((1 - ν : ℝ) : ℂ) with hq
  let r : ℓ² := ⟨_, hy⟩ - q • ContinuousLinearMap.adjoint thetaShift c
  obtain ⟨U, hU⟩ := isUnit_lamAdj hν1 hν2
  set s : ℓ² := ((U⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) r with hs
  have hLs : L s = r := by
    rw [hs, hL, ← hU]
    change ((U * U⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) r = r
    rw [mul_inv_cancel, Units.val_one, ContinuousLinearMap.one_apply]
  have hcomp : ∀ n, (s : ℕ → ℂ) n + q * (if n = 0 then 0 else thetaC (n - 1) * (s : ℕ → ℂ) (n - 1)) =
      ((n : ℂ) + 1) * ((c : ℕ → ℂ) n + q *
        (if n = 0 then 0 else thetaC (n - 1) * (c : ℕ → ℂ) (n - 1))) -
        q * (if n = 0 then 0 else thetaC (n - 1) * (c : ℕ → ℂ) (n - 1)) := by
    intro n
    have h := congrArg (fun v : ℓ² => (v : ℕ → ℂ) n) hLs
    simp only at h
    rw [hL, lamAdj_apply] at h
    rw [h]
    show (r : ℕ → ℂ) n = _
    simp only [r, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      thetaShift_adjoint_apply]
    show ((n : ℂ) + 1) * ((L c : ℓ²) : ℕ → ℂ) n - _ = _
    rw [hL, lamAdj_apply]
  have hrec : ∀ n, (s : ℕ → ℂ) n = ((n : ℂ) + 1) * (c : ℕ → ℂ) n := by
    intro n
    induction n with
    | zero =>
      have h := hcomp 0
      simp only [ite_true, mul_zero, add_zero, sub_zero, Nat.cast_zero, zero_add, one_mul] at h
      rw [h]; simp
    | succ k ih =>
      have h := hcomp (k + 1)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
      rw [ih] at h
      push_cast at h ⊢
      linear_combination h
  have e : (fun n : ℕ => ((n : ℂ) + 1) * (c : ℕ → ℂ) n) = (s : ℕ → ℂ) :=
    funext fun n => (hrec n).symm
  rw [e]
  exact lp.memℓp s

end ShiftAdjoint

/-! ### The adjoint domain is the Hermite domain -/

section AdjointDomain

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The adjoint domain of the fuel operator is the Hermite domain**: if `⟨Tu, w⟩ = ⟨u, f⟩` for
every `u` in the Hermite domain, then `w` is in the Hermite domain. -/
theorem adjoint_mem_ouDomain (w f : 𝓗)
    (h : ∀ u : ouDomain ha, inner ℂ (𝐓 u) w = inner ℂ (u : 𝓗) f) : w ∈ ouDomain ha := by
  set c := (hermiteBasis ha).repr w with hc
  set L := ContinuousLinearMap.adjoint ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hL
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcoef : ∀ n : ℕ, (2 * a * n : ℂ) * ((L c : ℓ²) : ℕ → ℂ) n =
      ((hermiteBasis ha).repr (mulOp V hV hK0 hK w - f) : ℕ → ℂ) n := by
    intro n
    have hn := h ⟨_, hermiteBasis_mem_ouDomain ha n⟩
    have hT : 𝐓 ⟨_, hermiteBasis_mem_ouDomain ha n⟩ =
        (-(2 * a * n : ℂ)) • hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
          (hermiteBasis ha n) + mulOp V hV hK0 hK (hermiteBasis ha n) := by
      rw [commonOp, ouGen_hermite, map_smul]
    have hΛ : inner ℂ (hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²)
        (hermiteBasis ha n)) w = ((L c : ℓ²) : ℕ → ℂ) n := by
      rw [← LinearIsometryEquiv.inner_map_map (hermiteBasis ha).repr, repr_hermOp,
        HilbertBasis.repr_self, ← ContinuousLinearMap.adjoint_inner_right, lp_apply_eq_inner]
    have hM : inner ℂ (mulOp V hV hK0 hK (hermiteBasis ha n)) w =
        ((hermiteBasis ha).repr (mulOp V hV hK0 hK w) : ℕ → ℂ) n := by
      rw [← inner_mulOp, HilbertBasis.repr_apply_apply]
    have hf : inner ℂ ((⟨_, hermiteBasis_mem_ouDomain ha n⟩ : ouDomain ha) : 𝓗) f =
        ((hermiteBasis ha).repr f : ℕ → ℂ) n := by
      rw [HilbertBasis.repr_apply_apply]
    rw [hT, inner_add_left, inner_smul_left, hΛ, hM, hf] at hn
    have hconj : conj (-(2 * a * n : ℂ)) = -(2 * a * n : ℂ) := by
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, map_natCast]
    rw [hconj] at hn
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    linear_combination -hn
  have hmem2 : Memℓp (fun n : ℕ => (2 * a * n : ℂ) * ((L c : ℓ²) : ℕ → ℂ) n) 2 := by
    have := lp.memℓp ((hermiteBasis ha).repr (mulOp V hV hK0 hK w - f))
    convert this using 1
    funext n; exact hcoef n
  have hmemy : Memℓp (fun n : ℕ => ((n : ℂ) + 1) * ((L c : ℓ²) : ℕ → ℂ) n) 2 := by
    have h1 := lp.memℓp (L c)
    have h2 := hmem2.const_smul ((2 * a : ℂ)⁻¹)
    convert h1.add h2 using 1
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hmemc := lamAdj_weighted hν1 hν2 c hmemy
  show Memℓp _ 2
  have hb : ∀ n : ℕ, ‖(2 * a * n : ℂ) / ((n : ℂ) + 1)‖ ≤ 2 * a := by
    intro n
    have e : (2 * a * n : ℂ) / ((n : ℂ) + 1) = ((2 * a * n / (n + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith
  have := memℓp_weight hb ⟨_, hmemc⟩
  convert this using 1
  funext n
  show (2 * a * n : ℂ) * (c : ℕ → ℂ) n = (2 * a * n : ℂ) / ((n : ℂ) + 1) *
    (((n : ℂ) + 1) * (c : ℕ → ℂ) n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp

/-- For `w` in the adjoint domain the real form is that of `T`: `⟨w, -Tw⟩ = -⟨f, w⟩`. -/
lemma adjoint_form (w f : 𝓗) (h : ∀ u : ouDomain ha, inner ℂ (𝐓 u) w = inner ℂ (u : 𝓗) f)
    (hw : w ∈ ouDomain ha) : inner ℂ w (-(𝐓 ⟨w, hw⟩)) = -inner ℂ f w := by
  rw [inner_neg_right, ← inner_conj_symm, h ⟨w, hw⟩, inner_conj_symm]

end AdjointDomain

/-! ### Algebraic helpers -/

lemma energy_algebra {ν D t s a b zr μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hD0 : 0 ≤ D) (ht0 : 0 ≤ t)
    (hs0 : 0 ≤ s) (hab : a ≤ b) (hb0 : 0 < b) (hzr : -(a / 16) ≤ zr) (hμ : μ ≤ a / 20)
    (h : ν * D ≤ t * s - zr * t ^ 2 + (μ + a / 4) * t ^ 2) (hbt : b * t ≤ 12 * s) :
    D ≤ 130 * s ^ 2 / b := by
  have hzt : -(a / 16) * t ^ 2 ≤ zr * t ^ 2 := mul_le_mul_of_nonneg_right hzr (sq_nonneg t)
  have hμt : μ * t ^ 2 ≤ a / 20 * t ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg t)
  have hνD : 1 / 2 * D ≤ ν * D := mul_le_mul_of_nonneg_right hν1 hD0
  have hD' : D ≤ 2 * (t * s) + 29 * a / 40 * t ^ 2 := by
    linarith only [h, hzt, hμt, hνD]
  have hbt0 : 0 ≤ b * t := by positivity
  have h1 : b * t * s ≤ 12 * s * s := mul_le_mul_of_nonneg_right hbt hs0
  have h2 : (b * t) ^ 2 ≤ (12 * s) ^ 2 := pow_le_pow_left₀ hbt0 hbt 2
  have h3 : b * D ≤ b * (2 * (t * s) + 29 * a / 40 * t ^ 2) :=
    mul_le_mul_of_nonneg_left hD' hb0.le
  have h4 : a * (b * t ^ 2) ≤ b * (b * t ^ 2) := mul_le_mul_of_nonneg_right hab (by positivity)
  rw [le_div_iff₀ hb0]
  nlinarith only [h1, h2, h3, h4, sq_nonneg s]

lemma green_algebra {R t s Q D : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (hs0 : 0 ≤ s) (hQD : D / 2 ≤ Q)
    (hQ0 : 0 ≤ Q) (h : R / 2 * t ^ 2 + Q / 4 ≤ 2 * (t * s)) :
    t ≤ 4 / R * s ∧ D ≤ 64 / R * s ^ 2 := by
  have ht : t ≤ 4 / R * s := by
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : R / 2 * t * t ≤ 2 * s * t := by nlinarith only [h, hQ0]
      have h2 := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith only [h2]
  refine ⟨ht, ?_⟩
  have hts : t * s ≤ 4 / R * s * s := mul_le_mul_of_nonneg_right ht hs0
  have hsq : 0 ≤ R / 2 * t ^ 2 := by positivity
  have e : 4 / R * s * s = 4 / R * s ^ 2 := by ring
  have e2 : 64 / R * s ^ 2 = 16 * (4 / R * s ^ 2) := by ring
  rw [e2]
  linarith only [h, hQD, hts, hsq, e]

/-! ### The adjoint resolvents -/

section AdjointResolvent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The adjoint of the rank-one residue: `P_f*g = (⟨F, g⟩/⟨ψ, F⟩‾)ψ`. -/
lemma commonProj_adjoint_apply (hvec F g : 𝓗) :
    ContinuousLinearMap.adjoint (commonProj hvec F) g =
      (inner ℂ F g / conj (inner ℂ hvec F)) • hvec := by
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, commonProj_apply, inner_smul_left,
    inner_smul_right, map_div₀, inner_conj_symm]
  ring

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

lemma commonOp_sub (u v : ouDomain ha) : 𝐓 (u - v) = 𝐓 u - 𝐓 v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v, commonOp_add, commonOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

namespace CommonHyp

/-- **`R_f(z)` is a left inverse on the complement of the residue**: `R_f(z)(z - T)u = u - P_fu`. -/
theorem regRes_left (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (u : ouDomain ha) :
    H.regRes z hz (z • (u : 𝓗) - 𝐓 u) = (u : 𝓗) - commonProj hvec (F : 𝓗) (u : 𝓗) := by
  set c : ℂ := inner ℂ hvec (u : 𝓗) / inner ℂ hvec (F : 𝓗) with hc
  have hP : commonProj hvec (F : 𝓗) (u : 𝓗) = c • (F : 𝓗) := commonProj_apply _ _ _
  set v : ouDomain ha := u - c • F with hv
  have hvc : (v : 𝓗) = (u : 𝓗) - commonProj hvec (F : 𝓗) (u : 𝓗) := by
    rw [hP, hv, Submodule.coe_sub, Submodule.coe_smul]
  rw [← hvc]
  refine H.regRes_unique z hz _ v ?_ ?_
  · rw [hvc]; exact inner_sub_commonProj hvec (F : 𝓗) (u : 𝓗) H.hhF
  · have hTv : 𝐓 v = 𝐓 u := by
      rw [hv, commonOp_sub, commonOp_smul, H.hF, smul_zero, sub_zero]
    have hPg : commonProj hvec (F : 𝓗) (z • (u : 𝓗) - 𝐓 u) = z • (c • (F : 𝓗)) := by
      rw [commonProj_apply, inner_sub_right, inner_smul_right, H.hleft, sub_zero, smul_smul, hc,
        mul_div_assoc]
    rw [hTv, hPg, hvc, hP]
    module

/-- The adjoint relation of the regular resolvent:
`⟨Tu, R_f(z)*g⟩ = ⟨u, z̄R_f(z)*g - (I - P_f)*g⟩`. -/
theorem regRes_adjoint_rel (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) (u : ouDomain ha) :
    inner ℂ (𝐓 u) (ContinuousLinearMap.adjoint (H.regRes z hz) g) =
      inner ℂ (u : 𝓗) (conj z • ContinuousLinearMap.adjoint (H.regRes z hz) g -
        ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)) g) := by
  have h1 : inner ℂ (z • (u : 𝓗) - 𝐓 u) (ContinuousLinearMap.adjoint (H.regRes z hz) g) =
      inner ℂ ((u : 𝓗) - commonProj hvec (F : 𝓗) (u : 𝓗)) g := by
    rw [ContinuousLinearMap.adjoint_inner_right, H.regRes_left]
  have h2 : inner ℂ ((u : 𝓗) - commonProj hvec (F : 𝓗) (u : 𝓗)) g = inner ℂ (u : 𝓗)
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)) g) := by
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [inner_sub_left, inner_smul_left] at h1
  rw [inner_sub_right, inner_smul_right, ← h2]
  linear_combination -h1

/-- **The adjoint regular resolvent maps into the Hermite domain.** -/
theorem adjoint_regRes_mem (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) :
    ContinuousLinearMap.adjoint (H.regRes z hz) g ∈ ouDomain ha :=
  adjoint_mem_ouDomain _ _ (H.regRes_adjoint_rel z hz g)

/-- **The energy of the adjoint regular resolvent**:
`D(R_f(z)*g) ≤ 130(‖I - P_f‖‖g‖)²/(a + |z|)`. -/
theorem adjoint_regRes_energy (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) :
    formNormSq ha (ContinuousLinearMap.adjoint (H.regRes z hz) g) ≤
      130 * (‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ * ‖g‖) ^ 2 / (a + ‖z‖) := by
  set w := ContinuousLinearMap.adjoint (H.regRes z hz) g with hwdef
  set X := ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)) g
    with hX
  set Q := ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ with hQ
  have hw := H.adjoint_regRes_mem z hz g
  have hrel := H.regRes_adjoint_rel z hz g
  have hform := adjoint_form w _ hrel hw
  have hcoer : ν * formNormSq ha w ≤
      (inner ℂ w (-(𝐓 ⟨w, hw⟩))).re + (μ + a / 4) * ‖w‖ ^ 2 :=
    commonOp_coercive H.hVμ ⟨w, hw⟩
  have hre : (inner ℂ w (-(𝐓 ⟨w, hw⟩))).re = -(z.re * ‖w‖ ^ 2) + (inner ℂ w X).re := by
    rw [hform, inner_sub_left, inner_smul_left, Complex.conj_conj, inner_self_ofReal,
      Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ← inner_conj_symm X w, Complex.conj_re]
    ring
  have hXn : ‖X‖ ≤ Q * ‖g‖ := by
    have := (ContinuousLinearMap.adjoint
      (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗))).le_opNorm g
    rwa [LinearIsometryEquiv.norm_map] at this
  have hRe : (inner ℂ w X).re ≤ ‖w‖ * (Q * ‖g‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hXn (norm_nonneg _)))
  have hwn : ‖w‖ ≤ 12 * Q / (a + ‖z‖) * ‖g‖ := by
    have h1 := (ContinuousLinearMap.adjoint (H.regRes z hz)).le_opNorm g
    rw [LinearIsometryEquiv.norm_map] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (H.norm_regRes_le z hz) (norm_nonneg _))
  have hb0 : 0 < a + ‖z‖ := by positivity
  have hbt : (a + ‖z‖) * ‖w‖ ≤ 12 * (Q * ‖g‖) := by
    have := mul_le_mul_of_nonneg_left hwn hb0.le
    rw [show (a + ‖z‖) * (12 * Q / (a + ‖z‖) * ‖g‖) = 12 * (Q * ‖g‖) by field_simp] at this
    exact this
  refine energy_algebra hν1 (formNormSq_nonneg' ha w) (norm_nonneg w) (by positivity)
    (by linarith [norm_nonneg z]) hb0 hz H.hμ ?_ hbt
  rw [hre] at hcoer
  linarith only [hcoer, hRe]

/-- **The columns of the regular fuel kernel**: the rows of `R_f(z)*`,
`‖k‖⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³`. -/
theorem regRes_kernel_col (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤
        116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (H.regRes z hz) g) y = inner ℂ k g := by
  set Q := ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ with hQ
  have hQ0 : 0 ≤ Q := norm_nonneg _
  set b := a + ‖z‖ with hb
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by linarith [norm_nonneg z]
  have hN : ‖ContinuousLinearMap.adjoint (H.regRes z hz)‖ ≤ 12 * Q / b := by
    rw [LinearIsometryEquiv.norm_map]; exact H.norm_regRes_le z hz
  have hD : ∀ g, formNormSq ha (ContinuousLinearMap.adjoint (H.regRes z hz) g) ≤
      130 * Q ^ 2 / b * ‖g‖ ^ 2 := by
    intro g
    refine (H.adjoint_regRes_energy z hz g).trans (le_of_eq ?_)
    ring
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (ContinuousLinearMap.adjoint (H.regRes z hz))
    (H.adjoint_regRes_mem z hz) hN (by positivity) hD hy
  refine ⟨k, hk.trans ?_, hkg⟩
  have e : 4 * (12 * Q / b) ^ 2 * (130 * Q ^ 2 / b + a / 2 * (12 * Q / b) ^ 2) =
      576 * Q ^ 4 * (130 * b + 72 * a) / b ^ 4 := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 0 ≤ Q ^ 4 * b ^ 3 * (b - a) := by
    have := sub_nonneg.mpr hab; positivity
  nlinarith only [h5]

/-- **The left zero eigenvector lies in the Hermite domain.** -/
theorem hvec_mem (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) : hvec ∈ ouDomain ha :=
  adjoint_mem_ouDomain (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hvec 0
    fun u => by rw [← inner_conj_symm, H.hleft u, map_zero, inner_zero_right]

/-- **The energy of the left zero eigenvector**: `D(ψ) ≤ (3a/5)‖ψ‖²`. -/
theorem formNormSq_hvec_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    formNormSq ha hvec ≤ 3 * a / 5 * ‖hvec‖ ^ 2 := by
  have hm := H.hvec_mem
  have hcoer : ν * formNormSq ha hvec ≤
      (inner ℂ hvec (-(𝐓 ⟨hvec, hm⟩))).re + (μ + a / 4) * ‖hvec‖ ^ 2 :=
    commonOp_coercive H.hVμ ⟨hvec, hm⟩
  rw [inner_neg_right, H.hleft, neg_zero, Complex.zero_re, zero_add] at hcoer
  have hD0 := formNormSq_nonneg' ha hvec
  have h1 : 1 / 2 * formNormSq ha hvec ≤ ν * formNormSq ha hvec :=
    mul_le_mul_of_nonneg_right hν1 hD0
  have h2 : μ * ‖hvec‖ ^ 2 ≤ a / 20 * ‖hvec‖ ^ 2 :=
    mul_le_mul_of_nonneg_right H.hμ (sq_nonneg _)
  linarith only [hcoer, h1, h2]

/-- **The columns of the conjugated fuel kernel**: for `z ≠ 0`, `Re z ≥ -a/16`,
`√m(y)(Φ_z*g)^(y) = ⟨k₁ + k₂, g⟩` with `‖k₁‖⁴ ≤ 5a‖P_f‖⁴/|z|⁴` (the residue, through the left
eigenvector) and `‖k₂‖⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³`; i.e. the columns
`‖Φ̂_z(·, y)‖ ≤ C(a^{1/4}/|z| + a^{-3/4})` (`pocketv4:globalrows`, `lowv4:kernels`). -/
theorem fuel_kernel_col (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ} (hz0 : z ≠ 0)
    (hz : -(a / 16) ≤ z.re) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k₁ k₂ : 𝓗, ‖k₁‖ ^ 4 ≤ 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 ∧
      ‖k₂‖ ^ 4 ≤
        116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (z⁻¹ • commonProj hvec (F : 𝓗) +
        H.regRes z hz) g) y = inner ℂ (k₁ + k₂) g := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set P := commonProj hvec (F : 𝓗) with hPdef
  set S := ContinuousLinearMap.adjoint (z⁻¹ • P) with hSdef
  set N := ‖P‖ / ‖z‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN : ‖S‖ ≤ N := by
    rw [hSdef, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, hNdef, div_eq_inv_mul]
  have hψ := H.hvec_mem
  have hSg : ∀ g, S g = (conj z⁻¹ * (inner ℂ (F : 𝓗) g / conj (inner ℂ hvec (F : 𝓗)))) • hvec := by
    intro g
    rw [hSdef, LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.smul_apply,
      commonProj_adjoint_apply, smul_smul]
  have hSm : ∀ g, S g ∈ ouDomain ha := fun g => by
    rw [hSg]; exact (ouDomain ha).smul_mem _ hψ
  have hD : ∀ g, formNormSq ha (S g) ≤ 3 * a / 5 * N ^ 2 * ‖g‖ ^ 2 := by
    intro g
    have hSg' := hSg g
    have h1 : formNormSq ha (S g) ≤ 3 * a / 5 * ‖S g‖ ^ 2 := by
      rw [hSg', formNormSq_smul, norm_smul, mul_pow]
      have := H.formNormSq_hvec_le
      calc _ ≤ ‖conj z⁻¹ * (inner ℂ (F : 𝓗) g / conj (inner ℂ hvec (F : 𝓗)))‖ ^ 2 *
            (3 * a / 5 * ‖hvec‖ ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h2 : ‖S g‖ ≤ N * ‖g‖ :=
      (S.le_opNorm g).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
    have h3 : ‖S g‖ ^ 2 ≤ (N * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc formNormSq ha (S g) ≤ 3 * a / 5 * ‖S g‖ ^ 2 := h1
      _ ≤ 3 * a / 5 * (N * ‖g‖) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 3 * a / 5 * N ^ 2 * ‖g‖ ^ 2 := by ring
  obtain ⟨k₁, hk₁, hkg₁⟩ := kernel_row ha S hSm hN (by positivity) hD hy
  obtain ⟨k₂, hk₂, hkg₂⟩ := H.regRes_kernel_col z hz hy
  refine ⟨k₁, k₂, hk₁.trans ?_, hk₂, fun g => ?_⟩
  · rw [hNdef, div_pow]
    have e : 4 * (‖P‖ ^ 2 / ‖z‖ ^ 2) * (3 * a / 5 * (‖P‖ ^ 2 / ‖z‖ ^ 2) +
        a / 2 * (‖P‖ ^ 2 / ‖z‖ ^ 2)) = 22 / 5 * (a * ‖P‖ ^ 4 / ‖z‖ ^ 4) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ a * ‖P‖ ^ 4 / ‖z‖ ^ 4 := by positivity
    have e3 : 5 * a * ‖P‖ ^ 4 / ‖z‖ ^ 4 = 5 * (a * ‖P‖ ^ 4 / ‖z‖ ^ 4) := by ring
    rw [e3]; linarith
  · have hm2 := H.adjoint_regRes_mem z hz g
    rw [map_add, ContinuousLinearMap.add_apply]
    rw [conjRep_add_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, hSm g⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, hm2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).add_mem (hSm g) hm2⟩) hy, inner_add_left,
      hkg₁ g, hkg₂ g]

end CommonHyp

/-! ### The adjoint of the scalar fuel inverse on `greenV4:region` -/

/-- The rotated coercivity in abstract form: for `u` in the domain,
`(|z|/2)‖u‖² + Q(u)/4 ≤ 2|z‖u‖² + ⟨u, -Tu⟩|`. -/
theorem commonOp_green_core (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (u : ouDomain ha) :
    ‖z‖ / 2 * ‖(u : 𝓗)‖ ^ 2 + (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 ≤
      2 * ‖z * ((‖(u : 𝓗)‖ ^ 2 : ℝ) : ℂ) + inner ℂ (u : 𝓗) (-(𝐓 u))‖ := by
  set S : ℝ := ‖(u : 𝓗)‖ ^ 2 with hS
  set A := inner ℂ (u : 𝓗) (-(𝐓 u)) with hA
  set Q := ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 with hQ
  set Z := z * (S : ℂ) + A with hZ
  have hS0 : 0 ≤ S := by positivity
  have hZr : Z.re = z.re * S + A.re := by rw [hZ]; simp [Complex.mul_re]
  have hZi : Z.im = z.im * S + A.im := by rw [hZ]; simp [Complex.mul_im]
  have hAr : Q - (μ + a / 4) * S ≤ A.re := by
    have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) ha
      (μ := 0) u
    have hM := re_inner_mulOp_le V hV hK0 hK hVμ (u : 𝓗)
    rw [hA, hf]
    have ha0 : a ≠ 0 := ha.ne'
    have e : (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) = (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 := by
      field_simp
    rw [e]
    have h1 : (1 - ν) * a / 2 * ‖(u : 𝓗)‖ ^ 2 ≤ a / 4 * ‖(u : 𝓗)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    rw [hQ]
    linarith
  have hAi : |A.im| ≤ 3 / 4 * Q := commonOp_imag_le ha hν1 hν2 V hV hK0 hK u
  have hImZ : |z.im| * S - |A.im| ≤ |Z.im| := by
    rw [hZi]
    have e : |z.im| * S = |z.im * S| := by rw [abs_mul, abs_of_nonneg hS0]
    rw [e]
    have h := abs_sub_abs_le_abs_sub (z.im * S) (-A.im)
    rw [abs_neg, sub_neg_eq_add] at h
    exact h
  have hreZ : Z.re ≤ |Z.re| := le_abs_self _
  have hca : 0 ≤ c * a := mul_nonneg hc ha.le
  have hstrip := strip_ineq hca hzre
  have hzS : (‖z‖ - 2 * (c * a)) * S ≤ (z.re + |z.im|) * S := mul_le_mul_of_nonneg_right hstrip hS0
  have hμS : μ * S ≤ a * S := mul_le_mul_of_nonneg_right hμa hS0
  have hRS : ‖z‖ / 2 * S ≤ (‖z‖ - 2 * (c * a) - a - a / 4) * S :=
    mul_le_mul_of_nonneg_right (by nlinarith) hS0
  have hri : |Z.re| + |Z.im| ≤ 2 * ‖Z‖ := by
    linarith only [Complex.abs_re_le_norm Z, Complex.abs_im_le_norm Z]
  linarith only [hZr, hAr, hAi, hImZ, hreZ, hzS, hμS, hRS, hri]

/-- On `greenV4:region` a right inverse of `z - T` into the domain is also a left inverse. -/
theorem green_left_inverse (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (u : ouDomain ha) :
    Φ (z • (u : 𝓗) - 𝐓 u) = (u : 𝓗) := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  set v : ouDomain ha := ⟨Φ (z • (u : 𝓗) - 𝐓 u), hm _⟩ with hv
  have hd : z • ((v - u : ouDomain ha) : 𝓗) - 𝐓 (v - u) = 0 := by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    have h := hΦ (z • (u : 𝓗) - 𝐓 u)
    rw [show z • (v : 𝓗) - z • (u : 𝓗) - (𝐓 v - 𝐓 u) = (z • (v : 𝓗) - 𝐓 v) - (z • (u : 𝓗) - 𝐓 u)
      by abel]
    rw [show z • (v : 𝓗) - 𝐓 v = z • Φ (z • (u : 𝓗) - 𝐓 u) - 𝐓 ⟨_, hm _⟩ from rfl, h, sub_self]
  have h := commonOp_green_bound (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    hVμ hμa hc hzre hzR (v - u)
  rw [hd, norm_zero, mul_zero, mul_zero] at h
  have hB : 0 ≤ (ν * formD2 (v - u) + (1 - ν) * (a / 2) * ‖seqB (v - u)‖ ^ 2) / 4 := by
    have := formD2_nonneg (v - u)
    have : 0 ≤ 1 - ν := by linarith
    have : 0 ≤ ν := by linarith
    positivity
  have h2 : ‖((v - u : ouDomain ha) : 𝓗)‖ ^ 2 ≤ 0 := by nlinarith only [h, hB, hzpos]
  have h3 : ((v - u : ouDomain ha) : 𝓗) = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h2 (sq_nonneg _)))
  rw [Submodule.coe_sub, sub_eq_zero] at h3
  exact h3

/-- **The columns of the conjugated scalar fuel kernel on `greenV4:region`**: the adjoint of the
inverse maps into the domain, obeys the same rotated coercivity, and its rows (the columns of
`F_z`) satisfy `‖k‖⁴ ≤ 4096/R³ + 512a/R⁴` (`greenV4:rows`). -/
theorem green_fuel_kernel_col (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 4096 / ‖z‖ ^ 3 + 512 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ k g := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have hleft := green_left_inverse (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    hVμ hμa hc hzre hzR Φ hm hΦ
  -- the adjoint relation `⟨Tu, Φ*g⟩ = ⟨u, z̄Φ*g - g⟩`
  have hrel : ∀ g, ∀ u : ouDomain ha, inner ℂ (𝐓 u) (ContinuousLinearMap.adjoint Φ g) =
      inner ℂ (u : 𝓗) (conj z • ContinuousLinearMap.adjoint Φ g - g) := by
    intro g u
    have h1 : inner ℂ (z • (u : 𝓗) - 𝐓 u) (ContinuousLinearMap.adjoint Φ g) =
        inner ℂ (u : 𝓗) g := by
      rw [ContinuousLinearMap.adjoint_inner_right, hleft]
    rw [inner_sub_left, inner_smul_left] at h1
    rw [inner_sub_right, inner_smul_right]
    linear_combination -h1
  have hmem : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha := fun g =>
    adjoint_mem_ouDomain _ _ (hrel g)
  obtain ⟨hN, -⟩ := commonOp_green_inv_bounds (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hN' : ‖ContinuousLinearMap.adjoint Φ‖ ≤ 4 / ‖z‖ := by
    rw [LinearIsometryEquiv.norm_map]; exact hN
  have hD : ∀ g, formNormSq ha (ContinuousLinearMap.adjoint Φ g) ≤ 64 / ‖z‖ * ‖g‖ ^ 2 := by
    intro g
    set w := ContinuousLinearMap.adjoint Φ g with hwdef
    have hw := hmem g
    have hform := adjoint_form w _ (hrel g) hw
    have hZ : z * ((‖w‖ ^ 2 : ℝ) : ℂ) + inner ℂ w (-(𝐓 ⟨w, hw⟩)) = inner ℂ g w := by
      rw [hform, inner_sub_left, inner_smul_left, Complex.conj_conj, inner_self_ofReal]
      ring
    have hcore := commonOp_green_core (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
      (hK := hK) hVμ hμa hc hzre hzR ⟨w, hw⟩
    have hcore' : ‖z‖ / 2 * ‖w‖ ^ 2 +
        (ν * formD2 (⟨w, hw⟩ : ouDomain ha) +
          (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2) / 4 ≤ 2 * (‖w‖ * ‖g‖) := by
      refine hcore.trans ?_
      have e : z * ((‖((⟨w, hw⟩ : ouDomain ha) : 𝓗)‖ ^ 2 : ℝ) : ℂ) +
          inner ℂ ((⟨w, hw⟩ : ouDomain ha) : 𝓗) (-(𝐓 ⟨w, hw⟩)) = inner ℂ g w := hZ
      rw [e]
      have := norm_inner_le_norm (𝕜 := ℂ) g w
      linarith
    have hD0 := formD2_nonneg (⟨w, hw⟩ : ouDomain ha)
    have hB : 0 ≤ (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have hQD : formD2 (⟨w, hw⟩ : ouDomain ha) / 2 ≤
        ν * formD2 (⟨w, hw⟩ : ouDomain ha) +
          (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hν1 hD0
      linarith
    have hQ0 : 0 ≤ ν * formD2 (⟨w, hw⟩ : ouDomain ha) +
        (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2 := by linarith
    exact (green_algebra hzpos (norm_nonneg w) (norm_nonneg g) hQD hQ0 hcore').2
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (ContinuousLinearMap.adjoint Φ) hmem hN' (by positivity)
    hD hy
  refine ⟨k, hk.trans (le_of_eq ?_), hkg⟩
  field_simp
  ring

end AdjointResolvent

end ThermoBlowup
