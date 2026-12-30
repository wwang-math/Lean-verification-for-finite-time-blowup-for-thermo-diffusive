/-
Copyright (c) 2026. All rights reserved.

# Hilbert–Schmidt bounds from pointwise rows and adjoint columns

* `hsNorm_add_le`, `hsNorm_adjoint`, `isHS_adjoint_iff`: Minkowski and the adjoint.
* `hs_of_adjoint_cols`: `‖A‖²_HS ≤ ∫_0^∞‖J_y‖²` when `√m(y)(A*g)(y) = ⟨J_y, g⟩`.
* `point_bessel`: if the point functional `g ↦ √m(x)(Ag)^(x)` has norm `≤ q` on finite Hermite
  sums, then `∑_{n∈s}|√m(x)(Ahₙ)^(x)|² ≤ q²`.
* `hs_of_pieces`: rows of norm `≤ q` on `[x_c, x_Z]` and outputs controlled by their point
  values at `x_c` (cold side) and `x_Z` (hot side) give
  `‖A‖²_HS ≤ q²(K_c + (x_Z - x_c) + K_h)`.
-/
import ThermoBlowup.GreenTailsHS
import ThermoBlowup.KernelRows
import ThermoBlowup.RedThermBlock

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace ThermoBlowup

section HSNormAlg

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Minkowski for Hilbert–Schmidt norms.** -/
theorem hsNorm_add_le (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : BasisTrace.IsHS b A)
    (hB : BasisTrace.IsHS b B) :
    BasisTrace.IsHS b (A + B) ∧
      BasisTrace.hsNorm b (A + B) ≤ BasisTrace.hsNorm b A + BasisTrace.hsNorm b B :=
  BasisTrace.IsHS.add b hA hB

/-- The Hilbert–Schmidt norm of the adjoint. -/
theorem hsNorm_adjoint (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.hsNorm b (ContinuousLinearMap.adjoint A) = BasisTrace.hsNorm b A := by
  rw [hsNorm_eq_enorm, hsNorm_eq_enorm, ← tsum_enorm_adjoint b b A]

theorem isHS_adjoint_iff (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.IsHS b (ContinuousLinearMap.adjoint A) ↔ BasisTrace.IsHS b A := by
  rw [isHS_iff_enorm, isHS_iff_enorm, ← tsum_enorm_adjoint b b A]

end HSNormAlg

section HSRows

variable {a : ℝ}

lemma expq_sq_ouW (a x : ℝ) : Real.exp (-(a * x ^ 2) / 4) ^ 2 = ouW a x := by
  unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Hilbert–Schmidt from the columns of the adjoint**: if
`√m(y)(A*g)(y) = ⟨J_y, g⟩` for a.e. `y > 0` and `∫_0^∞‖J_y‖² ≤ X`, then `‖A‖_HS ≤ √X`. -/
theorem hs_of_adjoint_cols (ha : 0 < a) (A : 𝓗 →L[ℂ] 𝓗) (J : ℝ → 𝓗)
    (hJ : ∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (ContinuousLinearMap.adjoint A g : ℝ → ℂ) y =
        inner ℂ (J y) g)
    {X : ℝ} (hX : 0 ≤ X) (hint : ∫⁻ y in Ioi 0, ENNReal.ofReal (‖J y‖ ^ 2) ≤ ENNReal.ofReal X) :
    BasisTrace.IsHS (hermiteBasis ha) A ∧ BasisTrace.hsNorm (hermiteBasis ha) A ≤ √X := by
  have hs := hs_sum_columns ha (ContinuousLinearMap.adjoint A) J hJ
  obtain ⟨h1, h2⟩ := isHS_of_sum_le ha (ContinuousLinearMap.adjoint A) hX (hs.le.trans hint)
  exact ⟨(isHS_adjoint_iff _ A).mp h1, (hsNorm_adjoint _ A).symm.le.trans h2⟩

/-- `‖u‖² = ∫_0^∞(√m|ŷ|)²` on the form domain, and the integrand is integrable. -/
lemma norm_sq_conjRep (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    IntegrableOn (fun x => ouW a x * ‖ouRep ha u x‖ ^ 2) (Ioi 0) ∧
      ‖u‖ ^ 2 = ∫ x in Ioi 0, ouW a x * ‖ouRep ha u x‖ ^ 2 := by
  obtain ⟨-, hae, -⟩ := ouRep_spec ha hu
  obtain ⟨hI, -⟩ := conj_sq_integral (a := a) u
  have hae' : ∀ᵐ x ∂(volume.restrict (Ioi 0)), (u : ℝ → ℂ) x = ouRep ha u x :=
    ae_restrict_of_ae_ouMeasure (a := a) hae
  refine ⟨?_, norm_sq_eq_setIntegral u hae⟩
  refine hI.congr ?_
  filter_upwards [hae'] with x hx
  rw [hx, mul_pow, expq_sq_ouW]

/-- **Bessel for a point functional on a finite Hermite family.** -/
lemma point_bessel (ha : 0 < a) (A : 𝓗 →L[ℂ] 𝓗) (hA : ∀ g, A g ∈ formDomain ha) {x q : ℝ}
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hb : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖conjRep ha (A (∑ n ∈ s, c n • hermiteBasis ha n)) x‖ ≤
        q * ‖∑ n ∈ s, c n • hermiteBasis ha n‖)
    (s : Finset ℕ) :
    ∑ n ∈ s, ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2 ≤ q ^ 2 := by
  set ℓ := pointFun ha A hA hx with hℓ
  have hℓe : ∀ g, ℓ g = conjRep ha (A g) x := fun g => rfl
  set c : ℕ → ℂ := fun n => conj (ℓ (hermiteBasis ha n)) with hc
  set g := ∑ n ∈ s, c n • hermiteBasis ha n with hg
  set S := ∑ n ∈ s, ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hℓg : ℓ g = (S : ℂ) := by
    rw [hg, map_sum]
    simp only [map_smul, smul_eq_mul, hc]
    rw [hS]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hℓe, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hgn : ‖g‖ ^ 2 = S := by
    have h := (hermiteBasis ha).orthonormal.inner_sum c c s
    rw [← hg] at h
    have h1 : (inner ℂ g g).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    rw [← h1, h, Complex.re_sum, hS]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [hc, Complex.norm_conj]
    rfl
  have hbound := hb s c
  rw [← hg, ← hℓe, hℓg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at hbound
  -- `S ≤ q√S`
  have hgS : ‖g‖ = √S := by rw [← hgn, Real.sqrt_sq (norm_nonneg _)]
  rw [hgS] at hbound
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; positivity
  · have hsq : 0 < √S := Real.sqrt_pos.mpr hpos
    have h1 : √S * √S ≤ q * √S := by rw [Real.mul_self_sqrt hS0]; exact hbound
    have h2 : √S ≤ q := le_of_mul_le_mul_right h1 hsq
    calc S = √S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ q ^ 2 := pow_le_pow_left₀ hsq.le h2 2

/-- **Hilbert–Schmidt from rows on a strip and point-controlled ends**: if the point functionals
`g ↦ √m(x)(Ag)^(x)` have norm `≤ q` on `[x_c, x_Z]` (tested on finite Hermite sums), and for
every Hermite function the outputs obey `∫_0^{x_c}m|ŷ|² ≤ K_c(√m|ŷ|)²(x_c)` and
`∫_{x_Z}^∞m|ŷ|² ≤ K_h(√m|ŷ|)²(x_Z)`, then `‖A‖²_HS ≤ q²(K_c + (x_Z - x_c) + K_h)`. -/
theorem hs_of_pieces (ha : 0 < a) (A : 𝓗 →L[ℂ] 𝓗) (hA : ∀ g, A g ∈ formDomain ha)
    {xc xZ q Kc Kh : ℝ} (hxc : 0 ≤ xc) (hxcZ : xc ≤ xZ) (hq : 0 ≤ q) (hKc : 0 ≤ Kc)
    (hKh : 0 ≤ Kh)
    (hstrip : ∀ (s : Finset ℕ) (c : ℕ → ℂ), ∀ x ∈ Icc xc xZ,
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (A (∑ n ∈ s, c n • hermiteBasis ha n)) x‖ ≤
        q * ‖∑ n ∈ s, c n • hermiteBasis ha n‖)
    (hcold : ∀ n, ∫ x in Ioc 0 xc, ouW a x * ‖ouRep ha (A (hermiteBasis ha n)) x‖ ^ 2 ≤
      Kc * (Real.exp (-(a * xc ^ 2) / 4) * ‖ouRep ha (A (hermiteBasis ha n)) xc‖) ^ 2)
    (hhot : ∀ n, ∫ x in Ioi xZ, ouW a x * ‖ouRep ha (A (hermiteBasis ha n)) x‖ ^ 2 ≤
      Kh * (Real.exp (-(a * xZ ^ 2) / 4) * ‖ouRep ha (A (hermiteBasis ha n)) xZ‖) ^ 2) :
    BasisTrace.IsHS (hermiteBasis ha) A ∧
      BasisTrace.hsNorm (hermiteBasis ha) A ≤ q * √(Kc + (xZ - xc) + Kh) := by
  -- the point functionals in conjugated form
  have hcr : ∀ g x, ‖conjRep ha (A g) x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (A g) x‖ := by
    intro g x
    unfold conjRep
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbes : ∀ x ∈ Icc xc xZ, ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2 ≤ q ^ 2 := by
    intro x hx s
    refine point_bessel ha A hA (le_trans hxc hx.1) hq (fun s c => ?_) s
    rw [hcr]; exact hstrip s c x hx
  -- the three pieces of each term
  have hsplit : ∀ n, ‖A (hermiteBasis ha n)‖ ^ 2 ≤
      Kc * ‖conjRep ha (A (hermiteBasis ha n)) xc‖ ^ 2 +
        (∫ x in Ioc xc xZ, ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2) +
        Kh * ‖conjRep ha (A (hermiteBasis ha n)) xZ‖ ^ 2 := by
    intro n
    set u := A (hermiteBasis ha n) with hu
    set f : ℝ → ℝ := fun x => ouW a x * ‖ouRep ha u x‖ ^ 2 with hfd
    obtain ⟨hI, hN⟩ := norm_sq_conjRep ha (hA (hermiteBasis ha n))
    have hI1 : IntegrableOn f (Ioc 0 xc) := hI.mono_set Ioc_subset_Ioi_self
    have hI2 : IntegrableOn f (Ioi xc) := hI.mono_set (Ioi_subset_Ioi hxc)
    have hI3 : IntegrableOn f (Ioc xc xZ) := hI2.mono_set Ioc_subset_Ioi_self
    have hI4 : IntegrableOn f (Ioi xZ) := hI2.mono_set (Ioi_subset_Ioi hxcZ)
    have hs1 : ∫ x in Ioi 0, f x = (∫ x in Ioc 0 xc, f x) + ∫ x in Ioi xc, f x := by
      rw [← Ioc_union_Ioi_eq_Ioi hxc, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hI1 hI2]
    have hs2 : ∫ x in Ioi xc, f x = (∫ x in Ioc xc xZ, f x) + ∫ x in Ioi xZ, f x := by
      rw [← Ioc_union_Ioi_eq_Ioi hxcZ, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hI3 hI4]
    have hmid : ∫ x in Ioc xc xZ, f x = ∫ x in Ioc xc xZ, ‖conjRep ha u x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
      rw [hfd]; simp only
      rw [hcr, mul_pow, expq_sq_ouW]
    rw [hN, hs1, hs2, hmid]
    have hc := hcold n
    have hh := hhot n
    rw [← hu] at hc hh
    rw [← hcr] at hc hh
    linarith
  -- integrability of the middle pieces
  have hmidI : ∀ n, IntegrableOn (fun x => ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2)
      (Ioc xc xZ) := by
    intro n
    obtain ⟨hI, -⟩ := norm_sq_conjRep ha (hA (hermiteBasis ha n))
    refine (hI.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hxc))).congr_fun
      (fun x _ => ?_) measurableSet_Ioc
    simp only
    rw [hcr, mul_pow, expq_sq_ouW]
  -- the finite sums
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ‖A (hermiteBasis ha n)‖ ^ 2 ≤
      q ^ 2 * (Kc + (xZ - xc) + Kh) := by
    intro s
    refine (Finset.sum_le_sum fun n _ => hsplit n).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← integral_finsetSum s (fun n _ => hmidI n)]
    have h1 := hbes xc ⟨le_rfl, hxcZ⟩ s
    have h2 := hbes xZ ⟨hxcZ, le_rfl⟩ s
    have h3 : ∫ x in Ioc xc xZ, ∑ n ∈ s, ‖conjRep ha (A (hermiteBasis ha n)) x‖ ^ 2 ≤
        q ^ 2 * (xZ - xc) := by
      have h := setIntegral_mono_on (μ := volume) (s := Ioc xc xZ)
        (integrable_finsetSum s (fun n _ => hmidI n)) (integrableOn_const (by simp))
        measurableSet_Ioc (fun x hx => hbes x ⟨hx.1.le, hx.2⟩ s)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hxcZ, smul_eq_mul] at h
      linarith
    have := mul_le_mul_of_nonneg_left h1 hKc
    have := mul_le_mul_of_nonneg_left h2 hKh
    nlinarith
  have hnn : ∀ n, 0 ≤ ‖A (hermiteBasis ha n)‖ ^ 2 := fun n => sq_nonneg _
  have hsum : Summable fun n => ‖A (hermiteBasis ha n)‖ ^ 2 := summable_of_sum_le hnn hfin
  refine ⟨hsum, ?_⟩
  unfold BasisTrace.hsNorm
  have htsum := hsum.tsum_le_of_sum_le hfin
  have hX0 : 0 ≤ Kc + (xZ - xc) + Kh := by linarith
  calc √(∑' n, ‖A (hermiteBasis ha n)‖ ^ 2) ≤ √(q ^ 2 * (Kc + (xZ - xc) + Kh)) :=
        Real.sqrt_le_sqrt htsum
    _ = q * √(Kc + (xZ - xc) + Kh) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq]

end HSRows

end ThermoBlowup
