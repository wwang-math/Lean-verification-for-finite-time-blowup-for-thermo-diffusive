/-
Copyright (c) 2026. All rights reserved.

# Kernel rows of the conjugated resolvents (`pocketv4:kernels`, `lowv4:kernels`, `greenV4:scalar`)

For a bounded operator `R : E → L²((0, ∞), m)` on a Hilbert space `E` whose range lies in the form
domain, the point value `g ↦ √m(x)·(Rg)^(x)` of the conjugated representative is linear
(`pointFun`); when it is bounded, the Riesz representation theorem writes it as `g ↦ ⟨k_x, g⟩`
(`riesz_row`, `point_kernel_row`). In the conjugated variables this is the kernel representation
`(R̂ĝ)(x) = ∫R̂(x, y)ĝ(y)dy` with row norm `‖R̂(x, ·)‖₂ = ‖k_x‖`. For an operator with range in the
Hermite domain, `‖R‖ ≤ N` and energy `D(Rg) ≤ D‖g‖²`, the half-line Sobolev inequality in its
conjugated form gives `‖k_x‖⁴ ≤ 4N²(D + (a/2)N²)` (`kernel_row`).

Applications:
* the thermal resolvent `Γ_z` on `Re z ≥ -a/8`: energy `D ≤ 2/a`, rows
  `‖k_x‖⁴ ≤ 32/(a|z|²) + 32a/|z|⁴` (`freeResolvent_kernel_row`); `Γ_z* = Γ_{z̄}`
  (`adjoint_freeResolvent`), so the columns obey the same bound (`freeResolvent_kernel_col`);
* the regular fuel resolvent `R_f(z)` on `Re z ≥ -a/16`: the real part of the form equation gives
  `D(R_f(z)g) ≤ 130‖(I - P_f)g‖²/a` (`CommonHyp.regRes_energy`), hence rows
  `‖k_x‖⁴ ≤ 116352‖I - P_f‖⁴/a³` (`CommonHyp.regRes_kernel_row`);
* the fuel residue: the zero eigenvector has `D(F) ≤ (3a/5)‖F‖²` (`CommonHyp.formNormSq_F_le`),
  so the rows of `P_f/z` obey `‖k_x‖⁴ ≤ 5a‖P_f‖⁴/|z|⁴`; with the regular part this is the row
  bound `C(a^{1/4}/|z| + a^{-3/4})` of `Φ_z = P_f/z + R_f(z)` (`CommonHyp.fuel_kernel_row`);
* the four blocks of the coupled resolvent in the high sector: rows `‖k‖⁴ ≤ 73728/R³`
  (`high_kernel_rows`).
-/
import ThermoBlowup.HighInverse
import ThermoBlowup.ThermalSplit
import ThermoBlowup.FrameSplit

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section KernelRows

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The continuous representative is additive on the form domain. -/
lemma ouRep_add_of_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha)
    (huv : u + v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u + v) x = ouRep ha u x + ouRep ha v x := by
  refine tendsto_nhds_unique (tendsto_partial_sum ha huv hx) ?_
  have h := (tendsto_partial_sum ha hu hx).add (tendsto_partial_sum ha hv hx)
  refine h.congr fun N => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply, add_mul]

/-- The continuous representative is homogeneous on the form domain. -/
lemma ouRep_smul_of_mem (ha : 0 < a) {u : 𝓗} (c : ℂ) (hu : u ∈ formDomain ha)
    (hcu : c • u ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (c • u) x = c * ouRep ha u x := by
  refine tendsto_nhds_unique (tendsto_partial_sum ha hcu hx) ?_
  have h := (tendsto_partial_sum ha hu hx).const_mul c
  refine h.congr fun N => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The conjugated representative is additive on the form domain. -/
lemma conjRep_add_of_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha)
    (huv : u + v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    conjRep ha (u + v) x = conjRep ha u x + conjRep ha v x := by
  simp only [conjRep]
  rw [ouRep_add_of_mem ha hu hv huv hx, mul_add]

/-- The squared derivative seminorm is quadratic. -/
lemma formNormSq_smul (ha : 0 < a) (c : ℂ) (u : 𝓗) :
    formNormSq ha (c • u) = ‖c‖ ^ 2 * formNormSq ha u := by
  rw [formNormSq, formNormSq, ← tsum_mul_left]
  congr 1; funext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The Riesz representation of a row**: a linear functional with `|ℓg|⁴ ≤ C₄‖g‖⁴` is
`g ↦ ⟨k, g⟩` with `‖k‖⁴ ≤ C₄`. -/
theorem riesz_row (ℓ : E →ₗ[ℂ] ℂ) {C4 : ℝ} (hC4 : 0 ≤ C4)
    (hb : ∀ g, ‖ℓ g‖ ^ 4 ≤ C4 * ‖g‖ ^ 4) :
    ∃ k : E, ‖k‖ ^ 4 ≤ C4 ∧ ∀ g, ℓ g = inner ℂ k g := by
  set C : ℝ := √(√C4) with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hCpow : C ^ 4 = C4 := by
    rw [hC, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hC4]
  have hbound : ∀ g, ‖ℓ g‖ ≤ C * ‖g‖ := by
    intro g
    have h4 : ‖ℓ g‖ ^ 4 ≤ (C * ‖g‖) ^ 4 := by rw [mul_pow, hCpow]; exact hb g
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h4
  let ℓc : StrongDual ℂ E := ℓ.mkContinuous C hbound
  refine ⟨(InnerProductSpace.toDual ℂ E).symm ℓc, ?_, fun g => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, ← hCpow]
    exact pow_le_pow_left₀ (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ hC0 hbound) 4
  · rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- The point functional `g ↦ √m(x)(Rg)^(x)` of an operator with range in the form domain. -/
noncomputable def pointFun (ha : 0 < a) (R : E →L[ℂ] 𝓗) (hR : ∀ g, R g ∈ formDomain ha)
    {x : ℝ} (hx : 0 ≤ x) : E →ₗ[ℂ] ℂ where
  toFun g := conjRep ha (R g) x
  map_add' g₁ g₂ := by
    simp only [map_add]
    exact conjRep_add_of_mem ha (hR g₁) (hR g₂) (by rw [← map_add]; exact hR _) hx
  map_smul' c g := by
    simp only [conjRep, map_smul, RingHom.id_apply, smul_eq_mul]
    rw [ouRep_smul_of_mem ha c (hR g) (by rw [← map_smul]; exact hR _) hx]
    ring

/-- **The kernel row from a pointwise bound.** -/
theorem point_kernel_row (ha : 0 < a) (R : E →L[ℂ] 𝓗) (hR : ∀ g, R g ∈ formDomain ha) {x : ℝ}
    (hx : 0 ≤ x) {C4 : ℝ} (hC4 : 0 ≤ C4) (hb : ∀ g, ‖conjRep ha (R g) x‖ ^ 4 ≤ C4 * ‖g‖ ^ 4) :
    ∃ k : E, ‖k‖ ^ 4 ≤ C4 ∧ ∀ g, conjRep ha (R g) x = inner ℂ k g :=
  riesz_row (pointFun ha R hR hx) hC4 hb

/-- **The kernel row of a resolvent-type operator.** For `R` bounded with range in the Hermite
domain, `‖R‖ ≤ N` and `D(Rg) ≤ D‖g‖²`, at every `x ≥ 0` there is `k_x` with
`√m(x)(Rg)^(x) = ⟨k_x, g⟩` for all `g` and `‖k_x‖⁴ ≤ 4N²(D + (a/2)N²)`. -/
theorem kernel_row (ha : 0 < a) (R : E →L[ℂ] 𝓗) (hR : ∀ g, R g ∈ ouDomain ha) {N D : ℝ}
    (hN : ‖R‖ ≤ N) (hD0 : 0 ≤ D) (hD : ∀ g, formNormSq ha (R g) ≤ D * ‖g‖ ^ 2) {x : ℝ}
    (hx : 0 ≤ x) :
    ∃ k : E, ‖k‖ ^ 4 ≤ 4 * N ^ 2 * (D + a / 2 * N ^ 2) ∧
      ∀ g, conjRep ha (R g) x = inner ℂ k g := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  refine point_kernel_row ha R (fun g => mem_formDomain_of_ouDomain ha ⟨R g, hR g⟩) hx
    (by positivity) fun g => ?_
  have h := conjRep_pow_four_le ha ⟨R g, hR g⟩ hx
  have hRg : ‖R g‖ ≤ N * ‖g‖ :=
    (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have hRg2 : ‖R g‖ ^ 2 ≤ N ^ 2 * ‖g‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hRg 2; rwa [mul_pow] at this
  have hE : formNormSq ha (R g) + a / 2 * ‖R g‖ ^ 2 ≤ (D + a / 2 * N ^ 2) * ‖g‖ ^ 2 := by
    have := hD g
    nlinarith [mul_le_mul_of_nonneg_left hRg2 (by linarith : (0 : ℝ) ≤ a / 2)]
  have hE0 : 0 ≤ formNormSq ha (R g) + a / 2 * ‖R g‖ ^ 2 := by
    have := formNormSq_nonneg' ha (R g); positivity
  calc ‖conjRep ha (R g) x‖ ^ 4
      ≤ 4 * ‖R g‖ ^ 2 * (formNormSq ha (R g) + a / 2 * ‖R g‖ ^ 2) := h
    _ ≤ 4 * (N ^ 2 * ‖g‖ ^ 2) * ((D + a / 2 * N ^ 2) * ‖g‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRg2 (by norm_num)) hE hE0 (by positivity)
    _ = 4 * N ^ 2 * (D + a / 2 * N ^ 2) * ‖g‖ ^ 4 := by ring

end Abstract

/-! ### The thermal resolvent -/

/-- `D(Γ_zg) ≤ ‖g‖²/|z|` on `Re z ≥ -a/8` (from `|z + 2an| ≥ |z|/2 + an ≥ √(2|z|an)`). -/
theorem formNormSq_freeResolvent_le (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (g : 𝓗) : formNormSq ha (freeResolvent ha hz hz0 g) ≤ 1 / ‖z‖ * ‖g‖ ^ 2 := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_sq_eq_tsum_repr ha, ← tsum_mul_left, formNormSq]
  have hterm : ∀ n : ℕ,
      2 * a * n * ‖((hermiteBasis ha).repr (freeResolvent ha hz hz0 g) : ℕ → ℂ) n‖ ^ 2 ≤
        1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    rw [repr_freeResolvent, norm_mul, mul_pow]
    have hX : 0 ≤ ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by positivity
    have hden := frame_den_ge ha hz n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos' : 0 < ‖z‖ / 2 + a * n := by positivity
    have h1 : ‖resCoeff a z n‖ ≤ (‖z‖ / 2 + a * n)⁻¹ := by
      rw [norm_resCoeff]; exact inv_anti₀ hpos' hden
    have h2 : ‖resCoeff a z n‖ ^ 2 ≤ ((‖z‖ / 2 + a * n)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 2 * a * n * ((‖z‖ / 2 + a * n)⁻¹) ^ 2 ≤ 1 / ‖z‖ := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hzn]
      nlinarith [sq_nonneg (‖z‖ / 2 - a * n)]
    calc 2 * a * n * (‖resCoeff a z n‖ ^ 2 * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2)
        = (2 * a * n * ‖resCoeff a z n‖ ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
          ring
      _ ≤ (2 * a * n * ((‖z‖ / 2 + a * n)⁻¹) ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
          gcongr
      _ ≤ 1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 hX
  have hs : Summable fun n => 1 / ‖z‖ * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
    (summable_repr_sq ha g).mul_left _
  exact (Summable.of_nonneg_of_le (fun n => by positivity) hterm hs).tsum_le_tsum hterm hs

/-- **The rows of the conjugated thermal kernel**: on `Re z ≥ -a/8`, `z ≠ 0`,
`‖Γ̂_z(x, ·)‖⁴ ≤ 16/|z|³ + 32a/|z|⁴`; this is `C(a^{-3/4} + a^{1/4}/|z|)` (`pocketv4:globalrows`),
`Ca^{-3/4}` on `ρa ≤ |z|` (`lowv4:kernels`) and `CR^{-3/4}` on `|z| = R ≥ Ma`
(`greenV4:rows`). -/
theorem freeResolvent_kernel_row (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (freeResolvent ha hz hz0 g) x = inner ℂ k g := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hN : ‖freeResolvent ha hz hz0‖ ≤ 2 / ‖z‖ := by
    rw [le_div_iff₀ hzn, mul_comm]; exact norm_freeResolvent_le ha hz hz0
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (freeResolvent ha hz hz0)
    (freeResolvent_mem_ouDomain ha hz hz0) hN (by positivity : (0 : ℝ) ≤ 1 / ‖z‖)
    (formNormSq_freeResolvent_le ha hz hz0) hx
  refine ⟨k, hk.trans (le_of_eq ?_), hkg⟩
  field_simp
  ring

/-- **The adjoint of the thermal resolvent**: `Γ_z* = Γ_{z̄}`. -/
theorem adjoint_freeResolvent (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) =
      freeResolvent ha (z := conj z) (by rwa [Complex.conj_re]) (by simpa using hz0) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [inner_eq_tsum_repr ha, inner_eq_tsum_repr ha]
  congr 1; funext n
  rw [repr_freeResolvent, repr_freeResolvent, map_mul]
  have e : conj (resCoeff a (conj z) n) = resCoeff a z n := by
    simp only [resCoeff, map_inv₀, map_add, map_mul, Complex.conj_conj, map_ofNat,
      map_natCast, Complex.conj_ofReal]
  rw [e]; ring

/-- **The columns of the conjugated thermal kernel**: the rows of the adjoint `Γ_z* = Γ_{z̄}` obey
the same bound. -/
theorem freeResolvent_kernel_col (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
        inner ℂ k g := by
  rw [adjoint_freeResolvent]
  obtain ⟨k, hk, hkg⟩ := freeResolvent_kernel_row ha (z := conj z) (by rwa [Complex.conj_re])
    (by simpa using hz0) hy
  refine ⟨k, ?_, hkg⟩
  simpa using hk

/-! ### The fuel resolvent -/

section Fuel

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The coercive lower bound of the fuel form**: if `V ≤ μ`,
`νD(u) ≤ Re⟨u, -Tu⟩ + (μ + a/4)‖u‖²`. -/
lemma commonOp_coercive (hVμ : ∀ x, V x ≤ μ) (u : ouDomain ha) :
    ν * formNormSq ha (u : 𝓗) ≤
      (inner ℂ (u : 𝓗) (-(𝐓 u))).re + (μ + a / 4) * ‖(u : 𝓗)‖ ^ 2 := by
  have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) ha
    (μ := 0) u
  have hM := re_inner_mulOp_le V hV hK0 hK hVμ (u : 𝓗)
  have hB : 0 ≤ (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have h1 : (1 - ν) * a / 2 * ‖(u : 𝓗)‖ ^ 2 ≤ a / 4 * ‖(u : 𝓗)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  show ν * formD2 u ≤ _
  rw [hf]
  linarith

namespace CommonHyp

/-- **The energy of the regular fuel resolvent** (proof of `pocketv4:kernels`): for
`Re z ≥ -a/16`, `D(R_f(z)g) ≤ 130‖(I - P_f)g‖²/(a + |z|)`. -/
theorem regRes_energy (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) (g : 𝓗) :
    formNormSq ha (H.regRes z hz g) ≤
      130 * ‖g - commonProj hvec (F : 𝓗) g‖ ^ 2 / (a + ‖z‖) := by
  obtain ⟨hmem, -, hsol, hnorm⟩ := H.regRes_spec z hz g
  have e : inner ℂ (H.regRes z hz g) (g - commonProj hvec (F : 𝓗) g) =
      z * ((‖H.regRes z hz g‖ ^ 2 : ℝ) : ℂ) + inner ℂ (H.regRes z hz g) (-(𝐓 ⟨_, hmem⟩)) := by
    rw [← hsol, inner_sub_right, inner_smul_right, inner_self_ofReal, inner_neg_right]
    ring
  have hre : (inner ℂ (H.regRes z hz g) (g - commonProj hvec (F : 𝓗) g)).re =
      z.re * ‖H.regRes z hz g‖ ^ 2 + (inner ℂ (H.regRes z hz g) (-(𝐓 ⟨_, hmem⟩))).re := by
    rw [e, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hRe : (inner ℂ (H.regRes z hz g) (g - commonProj hvec (F : 𝓗) g)).re ≤
      ‖H.regRes z hz g‖ * ‖g - commonProj hvec (F : 𝓗) g‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcoer : ν * formNormSq ha (H.regRes z hz g) ≤
      (inner ℂ (H.regRes z hz g) (-(𝐓 ⟨_, hmem⟩))).re + (μ + a / 4) * ‖H.regRes z hz g‖ ^ 2 :=
    commonOp_coercive H.hVμ ⟨_, hmem⟩
  set t := ‖H.regRes z hz g‖ with ht
  set s := ‖g - commonProj hvec (F : 𝓗) g‖ with hs
  set D := formNormSq ha (H.regRes z hz g) with hDdef
  have hD0 : 0 ≤ D := formNormSq_nonneg' ha _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hμ := H.hμ
  have hzt : -(a / 16) * t ^ 2 ≤ z.re * t ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg t)
  have hμt : μ * t ^ 2 ≤ a / 20 * t ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg t)
  have hνD : 1 / 2 * D ≤ ν * D := mul_le_mul_of_nonneg_right hν1 hD0
  have hD' : D ≤ 2 * (t * s) + 29 * a / 40 * t ^ 2 := by
    linarith only [hre, hRe, hcoer, hzt, hμt, hνD]
  set b := a + ‖z‖ with hb
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by linarith [norm_nonneg z]
  have hbt : b * t ≤ 12 * s := by
    have e : b / 12 * t = b * t / 12 := by ring
    linarith only [hnorm, e]
  have hbt0 : 0 ≤ b * t := by positivity
  have h1 : b * t * s ≤ 12 * s * s := mul_le_mul_of_nonneg_right hbt hs0
  have h2 : (b * t) ^ 2 ≤ (12 * s) ^ 2 := pow_le_pow_left₀ hbt0 hbt 2
  have h3 : b * D ≤ b * (2 * (t * s) + 29 * a / 40 * t ^ 2) :=
    mul_le_mul_of_nonneg_left hD' hb0.le
  have h4 : a * (b * t ^ 2) ≤ b * (b * t ^ 2) := mul_le_mul_of_nonneg_right hab (by positivity)
  rw [le_div_iff₀ hb0]
  nlinarith only [h1, h2, h3, h4, sq_nonneg s]

/-- **The rows of the regular fuel kernel**: for `Re z ≥ -a/16`,
`‖R̂_f(z)(x, ·)‖⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³`. -/
theorem regRes_kernel_row (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ)
    (hz : -(a / 16) ≤ z.re) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤
        116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ∧
      ∀ g, conjRep ha (H.regRes z hz g) x = inner ℂ k g := by
  set Q := ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ with hQ
  have hQ0 : 0 ≤ Q := norm_nonneg _
  set b := a + ‖z‖ with hb
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by linarith [norm_nonneg z]
  have hN : ‖H.regRes z hz‖ ≤ 12 * Q / b := H.norm_regRes_le z hz
  have hD : ∀ g, formNormSq ha (H.regRes z hz g) ≤ 130 * Q ^ 2 / b * ‖g‖ ^ 2 := by
    intro g
    refine (H.regRes_energy z hz g).trans ?_
    have h1 : ‖g - commonProj hvec (F : 𝓗) g‖ ≤ Q * ‖g‖ := by
      have := (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)).le_opNorm g
      simpa using this
    calc 130 * ‖g - commonProj hvec (F : 𝓗) g‖ ^ 2 / b ≤ 130 * (Q * ‖g‖) ^ 2 / b := by gcongr
      _ = 130 * Q ^ 2 / b * ‖g‖ ^ 2 := by ring
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (H.regRes z hz) (fun g => (H.regRes_spec z hz g).1) hN
    (by positivity) hD hx
  refine ⟨k, hk.trans ?_, hkg⟩
  have e : 4 * (12 * Q / b) ^ 2 * (130 * Q ^ 2 / b + a / 2 * (12 * Q / b) ^ 2) =
      576 * Q ^ 4 * (130 * b + 72 * a) / b ^ 4 := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 0 ≤ Q ^ 4 * b ^ 3 * (b - a) := by
    have := sub_nonneg.mpr hab; positivity
  nlinarith only [h5]

/-- **The energy of the zero eigenvector**: `D(F) ≤ (3a/5)‖F‖²`. -/
theorem formNormSq_F_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    formNormSq ha (F : 𝓗) ≤ 3 * a / 5 * ‖(F : 𝓗)‖ ^ 2 := by
  have hcoer := commonOp_coercive (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    H.hVμ F
  rw [H.hF, neg_zero, inner_zero_right, Complex.zero_re, zero_add] at hcoer
  have hD0 := formNormSq_nonneg' ha (F : 𝓗)
  have h1 : 1 / 2 * formNormSq ha (F : 𝓗) ≤ ν * formNormSq ha (F : 𝓗) :=
    mul_le_mul_of_nonneg_right hν1 hD0
  have h2 : μ * ‖(F : 𝓗)‖ ^ 2 ≤ a / 20 * ‖(F : 𝓗)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right H.hμ (sq_nonneg _)
  linarith only [hcoer, h1, h2]

/-- The energy of the residue: `D(P_fg) ≤ (3a/5)‖P_fg‖²`. -/
theorem formNormSq_proj_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (g : 𝓗) :
    formNormSq ha (commonProj hvec (F : 𝓗) g) ≤
      3 * a / 5 * ‖commonProj hvec (F : 𝓗) g‖ ^ 2 := by
  rw [commonProj_apply, formNormSq_smul, norm_smul, mul_pow]
  have := H.formNormSq_F_le
  have h0 : 0 ≤ ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ ^ 2 := by positivity
  calc ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ ^ 2 * formNormSq ha (F : 𝓗)
      ≤ ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ ^ 2 * (3 * a / 5 * ‖(F : 𝓗)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

lemma proj_mem (z : ℂ) (g : 𝓗) : z⁻¹ • commonProj hvec (F : 𝓗) g ∈ ouDomain ha := by
  rw [commonProj_apply]
  exact (ouDomain ha).smul_mem _ ((ouDomain ha).smul_mem _ F.2)

/-- **The rows of the conjugated fuel kernel**: for `z ≠ 0`, `Re z ≥ -a/16`,
`√m(x)(Φ_zg)^(x) = ⟨k₁ + k₂, g⟩` with `‖k₁‖⁴ ≤ 5a‖P_f‖⁴/|z|⁴` (the residue) and
`‖k₂‖⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³` (the regular part); that is, `‖Φ̂_z(x, ·)‖ ≤ C(a^{1/4}/|z| + a^{-3/4})`
(equation `pocketv4:globalrows`, rows; on the low annulus `|z| ≥ ρa` this is `Ca^{-3/4}`,
`lowv4:kernels`). -/
theorem fuel_kernel_row (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ} (hz0 : z ≠ 0)
    (hz : -(a / 16) ≤ z.re) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k₁ k₂ : 𝓗, ‖k₁‖ ^ 4 ≤ 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 ∧
      ‖k₂‖ ^ 4 ≤
        116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ∧
      ∀ g, conjRep ha (z⁻¹ • commonProj hvec (F : 𝓗) g + H.regRes z hz g) x =
        inner ℂ (k₁ + k₂) g := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set P := commonProj hvec (F : 𝓗) with hPdef
  set N := ‖P‖ / ‖z‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN : ‖z⁻¹ • P‖ ≤ N := by rw [norm_smul, norm_inv, hNdef, div_eq_inv_mul]
  have hD : ∀ g, formNormSq ha ((z⁻¹ • P) g) ≤ 3 * a / 5 * N ^ 2 * ‖g‖ ^ 2 := by
    intro g
    rw [ContinuousLinearMap.smul_apply, formNormSq_smul]
    have h1 := H.formNormSq_proj_le g
    have h2 : ‖P g‖ ≤ ‖P‖ * ‖g‖ := P.le_opNorm g
    have h3 : ‖P g‖ ^ 2 ≤ (‖P‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_inv, hNdef]
    have h4 : (‖z‖⁻¹) ^ 2 * formNormSq ha (P g) ≤ (‖z‖⁻¹) ^ 2 * (3 * a / 5 * (‖P‖ * ‖g‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        (by positivity)
    refine h4.trans (le_of_eq ?_)
    field_simp
  obtain ⟨k₁, hk₁, hkg₁⟩ := kernel_row ha (z⁻¹ • P) (fun g => proj_mem z g) hN (by positivity)
    hD hx
  obtain ⟨k₂, hk₂, hkg₂⟩ := H.regRes_kernel_row z hz hx
  refine ⟨k₁, k₂, hk₁.trans ?_, hk₂, fun g => ?_⟩
  · rw [hNdef, div_pow]
    have e : 4 * (‖P‖ ^ 2 / ‖z‖ ^ 2) * (3 * a / 5 * (‖P‖ ^ 2 / ‖z‖ ^ 2) +
        a / 2 * (‖P‖ ^ 2 / ‖z‖ ^ 2)) = 22 / 5 * a * ‖P‖ ^ 4 / ‖z‖ ^ 4 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ a * ‖P‖ ^ 4 / ‖z‖ ^ 4 := by positivity
    have e2 : 22 / 5 * a * ‖P‖ ^ 4 / ‖z‖ ^ 4 = 22 / 5 * (a * ‖P‖ ^ 4 / ‖z‖ ^ 4) := by ring
    have e3 : 5 * a * ‖P‖ ^ 4 / ‖z‖ ^ 4 = 5 * (a * ‖P‖ ^ 4 / ‖z‖ ^ 4) := by ring
    rw [e2, e3]; linarith
  · have hm1 := proj_mem (F := F) (hvec := hvec) (ha := ha) z g
    have hm2 := (H.regRes_spec z hz g).1
    rw [conjRep_add_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, hm1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, hm2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).add_mem hm1 hm2⟩) hx, inner_add_left]
    have e1 := hkg₁ g
    rw [ContinuousLinearMap.smul_apply] at e1
    rw [e1, hkg₂ g]

end CommonHyp

/-! ### The scalar fuel inverse on the region `greenV4:region` -/

lemma strip_ineq {z : ℂ} {ca : ℝ} (hca : 0 ≤ ca) (hre : -ca ≤ z.re) :
    ‖z‖ - 2 * ca ≤ z.re + |z.im| := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h2 : |z.re| ≤ z.re + 2 * ca := by
    rcases le_or_gt 0 z.re with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  linarith

/-- **The rotated coercivity of the scalar fuel form** (proof of `greenV4:scalar`): if `V ≤ μ ≤ a`,
`Re z ≥ -ca` and `|z| ≥ (4c + 3)a`, then `(|z|/2)‖u‖² + Q(u)/4 ≤ 2‖u‖‖(z - T)u‖`, with
`Q(u) = νD(u) + (1 - ν)(a/2)‖B‖²`; no bound on `sup|V|` enters. -/
theorem commonOp_green_bound (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (u : ouDomain ha) :
    ‖z‖ / 2 * ‖(u : 𝓗)‖ ^ 2 + (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 ≤
      2 * (‖(u : 𝓗)‖ * ‖z • (u : 𝓗) - 𝐓 u‖) := by
  set S : ℝ := ‖(u : 𝓗)‖ ^ 2 with hS
  set A := inner ℂ (u : 𝓗) (-(𝐓 u)) with hA
  set Q := ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 with hQ
  set Z := inner ℂ (u : 𝓗) (z • (u : 𝓗) - 𝐓 u) with hZ
  have hS0 : 0 ≤ S := by positivity
  have hZe : Z = z * (S : ℂ) + A := by
    rw [hZ, inner_sub_right, inner_smul_right, inner_self_ofReal, hA, inner_neg_right]; ring
  have hZr : Z.re = z.re * S + A.re := by rw [hZe]; simp [Complex.mul_re]
  have hZi : Z.im = z.im * S + A.im := by rw [hZe]; simp [Complex.mul_im]
  -- the real part of the fuel form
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
  have hZn : ‖Z‖ ≤ ‖(u : 𝓗)‖ * ‖z • (u : 𝓗) - 𝐓 u‖ := norm_inner_le_norm _ _
  have hri : |Z.re| + |Z.im| ≤ 2 * ‖Z‖ := by
    linarith only [Complex.abs_re_le_norm Z, Complex.abs_im_le_norm Z]
  linarith only [hZr, hAr, hAi, hImZ, hreZ, hzS, hμS, hRS, hZn, hri]

/-- **The scalar fuel inverse on the region `greenV4:region`**: every right inverse `Φ_z` of
`z - T` into the Hermite domain has `‖Φ_z‖ ≤ 4/|z|` and `D(Φ_zg) ≤ 64‖g‖²/|z|`. -/
theorem commonOp_green_inv_bounds (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    ‖Φ‖ ≤ 4 / ‖z‖ ∧ ∀ g, formNormSq ha (Φ g) ≤ 64 / ‖z‖ * ‖g‖ ^ 2 := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have key : ∀ g, ‖z‖ / 2 * ‖Φ g‖ ^ 2 +
      (ν * formNormSq ha (Φ g) + (1 - ν) * (a / 2) * ‖seqB (⟨Φ g, hm g⟩ : ouDomain ha)‖ ^ 2) / 4
        ≤ 2 * (‖Φ g‖ * ‖g‖) := by
    intro g
    have h := commonOp_green_bound (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
      hVμ hμa hc hzre hzR ⟨Φ g, hm g⟩
    rw [hΦ g] at h
    exact h
  have hpt : ∀ g, ‖Φ g‖ ≤ 4 / ‖z‖ * ‖g‖ := by
    intro g
    have h := key g
    have hB : 0 ≤ (ν * formNormSq ha (Φ g) +
        (1 - ν) * (a / 2) * ‖seqB (⟨Φ g, hm g⟩ : ouDomain ha)‖ ^ 2) / 4 := by
      have := formNormSq_nonneg' ha (Φ g)
      have : 0 ≤ 1 - ν := by linarith
      have : 0 ≤ ν := by linarith
      positivity
    rcases (norm_nonneg (Φ g)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖z‖ / 2 * ‖Φ g‖ * ‖Φ g‖ ≤ 2 * ‖g‖ * ‖Φ g‖ := by nlinarith only [h, hB]
      have h2 := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
      nlinarith only [h2]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) hpt, fun g => ?_⟩
  have h := key g
  have hD0 := formNormSq_nonneg' ha (Φ g)
  have hν0 : 1 / 2 * formNormSq ha (Φ g) ≤ ν * formNormSq ha (Φ g) :=
    mul_le_mul_of_nonneg_right hν1 hD0
  have hB : 0 ≤ (1 - ν) * (a / 2) * ‖seqB (⟨Φ g, hm g⟩ : ouDomain ha)‖ ^ 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hp := hpt g
  have hts : ‖Φ g‖ * ‖g‖ ≤ 4 / ‖z‖ * ‖g‖ * ‖g‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hsq : 0 ≤ ‖z‖ / 2 * ‖Φ g‖ ^ 2 := by positivity
  have e : 4 / ‖z‖ * ‖g‖ * ‖g‖ = 4 / ‖z‖ * ‖g‖ ^ 2 := by ring
  have e2 : 64 / ‖z‖ * ‖g‖ ^ 2 = 16 * (4 / ‖z‖ * ‖g‖ ^ 2) := by ring
  rw [e2]
  linarith only [h, hν0, hB, hts, hsq, e]

/-- **The scalar fuel inverse exists on the region `greenV4:region`.** -/
theorem commonOp_green_inverse (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) :
    ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain ha, ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have hnot : ∀ u : ouDomain ha,
      commonOp ha hν1 hν2 (⟨V, hV, K, hK0, hK⟩ : Mult).f (⟨V, hV, K, hK0, hK⟩ : Mult).meas
        (⟨V, hV, K, hK0, hK⟩ : Mult).K0 (⟨V, hV, K, hK0, hK⟩ : Mult).bound u = z • (u : 𝓗) →
        (u : 𝓗) = 0 := by
    intro u hu
    have hu' : 𝐓 u = z • (u : 𝓗) := hu
    have h := commonOp_green_bound (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
      hVμ hμa hc hzre hzR u
    rw [hu', sub_self, norm_zero, mul_zero, mul_zero] at h
    have hB : 0 ≤ (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 := by
      have := formD2_nonneg u
      have : 0 ≤ 1 - ν := by linarith
      have : 0 ≤ ν := by linarith
      positivity
    have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ 0 := by nlinarith only [h, hB, hzpos]
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm h2 (sq_nonneg _)))
  exact commonOp_resolvent_clm ha hν1 hν2 ⟨V, hV, K, hK0, hK⟩ z hnot

/-- **The rows of the conjugated scalar fuel kernel on `greenV4:region`**:
`‖F_z(x, ·)‖⁴ ≤ 4096/R³ + 512a/R⁴` with `R = |z|`, i.e. `CR^{-3/4}` (`greenV4:rows`). -/
theorem green_fuel_kernel_row (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 4096 / ‖z‖ ^ 3 + 512 * a / ‖z‖ ^ 4 ∧
      ∀ g, conjRep ha (Φ g) x = inner ℂ k g := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  obtain ⟨hN, hD⟩ := commonOp_green_inv_bounds (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  obtain ⟨k, hk, hkg⟩ := kernel_row ha Φ hm hN (by positivity) hD hx
  refine ⟨k, hk.trans (le_of_eq ?_), hkg⟩
  field_simp
  ring

end Fuel

/-! ### The coupled resolvent in the high sector -/

section High

variable {ν : ℝ}

/-- **The rows of the four blocks of the coupled resolvent** in the high sector
`|Im z| ≥ R₀`, `|Re z| ≤ |Im z|/4`: `‖k‖⁴ ≤ 73728/|Im z|³`. -/
theorem high_kernel_rows (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {z : ℂ} (hR : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im|)
    (hσ : |z.re| ≤ |z.im| / 4) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k₁₁ k₁₂ k₂₁ k₂₂ : 𝓗,
      ‖k₁₁‖ ^ 4 ≤ 73728 / |z.im| ^ 3 ∧ ‖k₁₂‖ ^ 4 ≤ 73728 / |z.im| ^ 3 ∧
      ‖k₂₁‖ ^ 4 ≤ 73728 / |z.im| ^ 3 ∧ ‖k₂₂‖ ^ 4 ≤ 73728 / |z.im| ^ 3 ∧
      ∀ g : 𝓗, conjRep ha (R z (g, 0)).1 x = inner ℂ k₁₁ g ∧
        conjRep ha (R z (0, g)).1 x = inner ℂ k₁₂ g ∧
        conjRep ha (R z (g, 0)).2 x = inner ℂ k₂₁ g ∧
        conjRep ha (R z (0, g)).2 x = inner ℂ k₂₂ g := by
  obtain ⟨hne, -, -⟩ := coupled_high_bounds ha hν1 hν2 Vm β γ ρ H hR hσ
  have hpos : 0 < |z.im| := by
    have := Vm.K0; have := β.K0; have := γ.K0; have := ρ.K0; linarith
  have hC : (0 : ℝ) ≤ 73728 / |z.im| ^ 3 := by positivity
  have hmem : ∀ w : 𝓗 × 𝓗, (R z w).1 ∈ formDomain ha ∧ (R z w).2 ∈ formDomain ha := fun w =>
    ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z hne w)).1⟩,
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z hne w)).2⟩⟩
  have hmix := fun w => coupled_high_mixed ha hν1 hν2 Vm β γ ρ H hR hσ w hx
  have hinl : ∀ g : 𝓗, ‖((g, 0) : 𝓗 × 𝓗)‖ = ‖g‖ := fun g => by simp
  have hinr : ∀ g : 𝓗, ‖((0, g) : 𝓗 × 𝓗)‖ = ‖g‖ := fun g => by simp
  have e : ∀ g : 𝓗, 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 = 73728 / |z.im| ^ 3 * ‖g‖ ^ 4 := fun g => by
    ring
  set B₁₁ : 𝓗 →L[ℂ] 𝓗 := (ContinuousLinearMap.fst ℂ 𝓗 𝓗).comp
    ((R z).comp (ContinuousLinearMap.inl ℂ 𝓗 𝓗))
  set B₁₂ : 𝓗 →L[ℂ] 𝓗 := (ContinuousLinearMap.fst ℂ 𝓗 𝓗).comp
    ((R z).comp (ContinuousLinearMap.inr ℂ 𝓗 𝓗))
  set B₂₁ : 𝓗 →L[ℂ] 𝓗 := (ContinuousLinearMap.snd ℂ 𝓗 𝓗).comp
    ((R z).comp (ContinuousLinearMap.inl ℂ 𝓗 𝓗))
  set B₂₂ : 𝓗 →L[ℂ] 𝓗 := (ContinuousLinearMap.snd ℂ 𝓗 𝓗).comp
    ((R z).comp (ContinuousLinearMap.inr ℂ 𝓗 𝓗))
  obtain ⟨k₁₁, h₁₁, e₁₁⟩ := point_kernel_row ha B₁₁ (fun g => (hmem (g, 0)).1) hx hC fun g => by
    have := (hmix (g, 0)).1; rw [hinl, e] at this; exact this
  obtain ⟨k₁₂, h₁₂, e₁₂⟩ := point_kernel_row ha B₁₂ (fun g => (hmem (0, g)).1) hx hC fun g => by
    have := (hmix (0, g)).1; rw [hinr, e] at this; exact this
  obtain ⟨k₂₁, h₂₁, e₂₁⟩ := point_kernel_row ha B₂₁ (fun g => (hmem (g, 0)).2) hx hC fun g => by
    have := (hmix (g, 0)).2; rw [hinl, e] at this; exact this
  obtain ⟨k₂₂, h₂₂, e₂₂⟩ := point_kernel_row ha B₂₂ (fun g => (hmem (0, g)).2) hx hC fun g => by
    have := (hmix (0, g)).2; rw [hinr, e] at this; exact this
  exact ⟨k₁₁, k₁₂, k₂₁, k₂₂, h₁₁, h₁₂, h₂₁, h₂₂, fun g => ⟨e₁₁ g, e₁₂ g, e₂₁ g, e₂₂ g⟩⟩

end High

end KernelRows

end ThermoBlowup
