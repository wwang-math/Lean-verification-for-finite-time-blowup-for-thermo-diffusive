/-
Copyright (c) 2026. All rights reserved.

# Point values of the conjugated scalar kernels (`greenV4:scalar`, `lowv4:kernels`, `pocketv4:kernels`)

Let `S = Φ*` be the adjoint of a scalar inverse and `j_y` the Riesz representer of the column
functional `g ↦ √m(y)(Sg)^(y)` (`FuelAdjoint.lean`). Then `K(x, y) = √m(x)ĵ_y(x)` is the conjugated
kernel of `Φ` as soon as `j_y` lies in the form domain (`inner_eq_integral_conjRep`:
`√m(y)(Φ*g)^(y) = ∫_0^∞ \overline{K(x, y)} √m(x)g(x) dx`), and then
`|K(x, y)|⁴ ≤ 4‖j_y‖²(D(j_y) + (a/2)‖j_y‖²)` (`conjRep_pow_four_le_form`).

* **The dual argument** (`dual_column_energy`): if the adjoint solutions satisfy
  `D(Sv) ≤ α|⟨v, Sv⟩|` and `‖Sv‖² ≤ β|⟨v, Sv⟩|` (the coercive estimate on `greenV4:region`), then
  testing with `v_N = ∑_{n<N} 2an cₙ hₙ`, `cₙ` the Hermite coefficients of `j_y`, gives
  `S_N = ∑_{n<N} 2an|cₙ|² = √m(y)(Sv_N)^(y)`, `|⟨v_N, Sv_N⟩|² ≤ S_N D(Sv_N)`, hence
  `S_N⁴ ≤ 4α²β(α + aβ/2)S_N²`: `j_y` is in the form domain with `D(j_y)² ≤ 4α²β(α + aβ/2)`. This
  replaces the antidual point source of the paper.
* On `greenV4:region` this gives the point bound `|K(x, y)|⁸ ≤ 2³⁴/R⁴` for the fuel inverse and
  `≤ 2¹⁹/R⁴` for the thermal inverse (equation `greenV4:point`: `|K| ≤ CR^{-1/2}`).
* **The resolvent identity transfers the representation** (`column_transfer`): if
  `Φ_z = Φ_τ + (τ - z)Φ_τΦ_z` and `Φ_τ` maps into the Hermite domain, the column representers obey
  `j^z_y = j^τ_y + (τ - z)Φ_τ j^z_y`, so `j^z_y` is in the form domain with
  `K_z(x, y) = K_τ(x, y) + (τ - z)⟨k^τ_x, j^z_y⟩` (`lowv4:kernels`, `pocketv4:kernels`).
-/
import ThermoBlowup.FuelAdjoint

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section KernelPoints

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Truncations and the Sobolev bound on the form domain -/

/-- The Hermite truncation `s_N = ∑_{k<N} cₖhₖ`. -/
noncomputable def hTrunc (ha : 0 < a) (u : 𝓗) (N : ℕ) : 𝓗 :=
  ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k • hermiteBasis ha k

lemma hTrunc_mem (ha : 0 < a) (u : 𝓗) (N : ℕ) : hTrunc ha u N ∈ ouDomain ha :=
  Submodule.sum_mem _ fun k _ => (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha k)

lemma repr_hTrunc (ha : 0 < a) (u : 𝓗) (N n : ℕ) :
    ((hermiteBasis ha).repr (hTrunc ha u N) : ℕ → ℂ) n =
      if n ∈ Finset.range N then ((hermiteBasis ha).repr u : ℕ → ℂ) n else 0 :=
  repr_sum_hermite ha _ _ n

lemma norm_hTrunc_le (ha : 0 < a) (u : 𝓗) (N : ℕ) : ‖hTrunc ha u N‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr ha, norm_sq_eq_tsum_repr ha]
  refine (summable_repr_sq ha _).tsum_le_tsum (fun n => ?_) (summable_repr_sq ha u)
  rw [repr_hTrunc]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2

lemma formNormSq_hTrunc_le (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) (N : ℕ) :
    formNormSq ha (hTrunc ha u N) ≤ formNormSq ha u := by
  unfold formNormSq
  have hs : Summable fun n : ℕ =>
      2 * a * n * ‖((hermiteBasis ha).repr (hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2 :=
    mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩
  refine hs.tsum_le_tsum (fun n => ?_) hu
  rw [repr_hTrunc]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl (norm_nonneg _) 2)
      (by have := ha.le; positivity)

lemma ouRep_hTrunc (ha : 0 < a) (u : 𝓗) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hTrunc ha u N) x =
      ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermFun a k x : ℂ) := by
  have h := tendsto_partial_sum ha (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩) hx
  refine tendsto_nhds_unique h (tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_)
  simp_rw [repr_hTrunc, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_mono hM)]

/-- **The conjugated Sobolev bound on the form domain**:
`|√m(x)ŷ(x)|⁴ ≤ 4‖u‖²(D(u) + (a/2)‖u‖²)`. -/
theorem conjRep_pow_four_le_form (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {x : ℝ}
    (hx : 0 ≤ x) :
    ‖conjRep ha u x‖ ^ 4 ≤ 4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := by
  have hlim : Tendsto (fun N => (Real.exp (-(a * x ^ 2) / 4) : ℂ) *
      ouRep ha (hTrunc ha u N) x) atTop (𝓝 (conjRep ha u x)) := by
    simp_rw [ouRep_hTrunc ha u _ hx]
    exact (tendsto_partial_sum ha hu hx).const_mul _
  have hb : ∀ N, ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * ouRep ha (hTrunc ha u N) x‖ ^ 4 ≤
      4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := by
    intro N
    have h := conjRep_pow_four_le ha ⟨_, hTrunc_mem ha u N⟩ hx
    refine h.trans ?_
    have h1 := norm_hTrunc_le ha u N
    have h2 := formNormSq_hTrunc_le ha hu N
    have h0 := formNormSq_nonneg' ha (hTrunc ha u N)
    have hc0 : 0 ≤ formNormSq ha (hTrunc ha u N) + a / 2 * ‖hTrunc ha u N‖ ^ 2 := by
      have := ha.le; positivity
    exact mul_le_mul (by linarith) (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by linarith)))
      hc0 (by positivity)
  have hc : Continuous fun w : ℂ => ‖w‖ ^ 4 := continuous_norm.pow 4
  exact le_of_tendsto' ((hc.tendsto _).comp hlim) hb

lemma conjRep_continuousOn (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    ContinuousOn (conjRep ha u) (Ici 0) := by
  have h1 : Continuous fun x : ℝ => (Real.exp (-(a * x ^ 2) / 4) : ℂ) := by fun_prop
  exact h1.continuousOn.mul (continuousOn_ouRep ha hu)

/-- **The kernel identity**: for `j` in the form domain,
`⟨j, g⟩ = ∫_0^∞ \overline{√m(x)ĵ(x)} √m(x)g(x) dx`. -/
theorem inner_eq_integral_conjRep (ha : 0 < a) {j : 𝓗} (hj : j ∈ formDomain ha) (g : 𝓗) :
    inner ℂ j g = ∫ x in Ioi 0, conj (conjRep ha j x) *
      ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * g x) := by
  rw [MeasureTheory.L2.inner_def, integral_ouMeasure]
  obtain ⟨-, hae, -⟩ := ouRep_spec ha hj
  have hae' : ∀ᵐ x ∂(volume.restrict (Ioi 0)), (j : ℝ → ℂ) x = ouRep ha j x := by
    have h : ∀ᵐ x ∂((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))),
        (j : ℝ → ℂ) x = ouRep ha j x := hae
    rw [ae_withDensity_iff (measurable_ouDensity a)] at h
    filter_upwards [h] with x hx
    exact hx (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ouW_pos a x)
  refine integral_congr_ae ?_
  filter_upwards [hae'] with x hx
  rw [hx, RCLike.inner_apply, conjRep, map_mul, Complex.conj_ofReal, Complex.real_smul]
  have e : ouW a x = Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) := by
    rw [← Real.exp_add, ouW]; ring_nf
  rw [e]; push_cast; ring

/-! ### The dual argument -/

/-- **The column representer lies in the form domain** (the dual argument replacing the antidual
point source): if `D(Sv) ≤ α|⟨v, Sv⟩|` and `‖Sv‖² ≤ β|⟨v, Sv⟩|` for all `v`, and
`√m(y)(Sg)^(y) = ⟨j, g⟩` for all `g`, then `j` is in the form domain and
`D(j)² ≤ 4α²β(α + (a/2)β)`. -/
theorem dual_column_energy (ha : 0 < a) (S : 𝓗 →L[ℂ] 𝓗) (hS : ∀ v, S v ∈ ouDomain ha)
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ v, formNormSq ha (S v) ≤ α * ‖inner ℂ v (S v)‖)
    (hβ : ∀ v, ‖S v‖ ^ 2 ≤ β * ‖inner ℂ v (S v)‖) {y : ℝ} (hy : 0 ≤ y) {j : 𝓗}
    (hj : ∀ g, conjRep ha (S g) y = inner ℂ j g) :
    j ∈ formDomain ha ∧ formNormSq ha j ^ 2 ≤ 4 * α ^ 2 * β * (α + a / 2 * β) := by
  set c := ((hermiteBasis ha).repr j : ℕ → ℂ) with hc
  set K := 4 * α ^ 2 * β * (α + a / 2 * β) with hK
  have hK0 : 0 ≤ K := by have := ha.le; positivity
  set p : ℕ → ℝ := fun n => √(2 * a * n) with hp
  have hp2 : ∀ n : ℕ, p n ^ 2 = 2 * a * n := fun n => by
    rw [hp, Real.sq_sqrt (by have := ha.le; positivity)]
  have hpart : ∀ N, (∑ n ∈ Finset.range N, 2 * a * n * ‖c n‖ ^ 2) ^ 2 ≤ K := by
    intro N
    set SN := ∑ n ∈ Finset.range N, 2 * a * n * ‖c n‖ ^ 2 with hSN
    have hSN0 : 0 ≤ SN := Finset.sum_nonneg fun n _ => by have := ha.le; positivity
    set v : 𝓗 := ∑ n ∈ Finset.range N, ((2 * a * n : ℂ) * c n) • hermiteBasis ha n with hv
    set w := S v with hw
    have hcn : ∀ n, inner ℂ j (hermiteBasis ha n) = conj (c n) := fun n => by
      rw [hc, HilbertBasis.repr_apply_apply, inner_conj_symm]
    have hjv : inner ℂ j v = (SN : ℂ) := by
      rw [hv, inner_sum, hSN]
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_right, hcn, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hwy : conjRep ha w y = (SN : ℂ) := by rw [hw, hj, hjv]
    -- Cauchy–Schwarz in the weighted sum
    have hinner : inner ℂ v w = ∑ n ∈ Finset.range N,
        conj ((2 * a * n : ℂ) * c n) * ((hermiteBasis ha).repr w : ℕ → ℂ) n := by
      rw [hv, sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_left, HilbertBasis.repr_apply_apply]
    have hle : ‖inner ℂ v w‖ ≤ ∑ n ∈ Finset.range N,
        (p n * ‖c n‖) * (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) := by
      rw [hinner]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      rw [norm_mul, Complex.norm_conj, norm_mul]
      have e : ‖(2 * a * n : ℂ)‖ = p n * p n := by
        rw [← sq, hp2, show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ha.le; positivity)]
      rw [e]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n => p n * ‖c n‖)
      (fun n => p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖)
    have hf2 : ∑ n ∈ Finset.range N, (p n * ‖c n‖) ^ 2 = SN := by
      rw [hSN]; refine Finset.sum_congr rfl fun n _ => ?_; rw [mul_pow, hp2]
    have hg2 : ∑ n ∈ Finset.range N, (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) ^ 2 ≤
        formNormSq ha w := by
      have e : ∀ n, (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) ^ 2 =
          2 * a * n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 := fun n => by rw [mul_pow, hp2]
      simp_rw [e]
      exact Summable.sum_le_tsum _ (fun n _ => by have := ha.le; positivity)
        (mem_formDomain_of_ouDomain ha ⟨w, hS v⟩)
    set X := ‖inner ℂ v w‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have hsumfg0 : 0 ≤ ∑ n ∈ Finset.range N,
        (p n * ‖c n‖) * (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖) :=
      Finset.sum_nonneg fun n _ => by positivity
    have hX2 : X ^ 2 ≤ SN * formNormSq ha w := by
      have h1 : X ^ 2 ≤ (∑ n ∈ Finset.range N,
          (p n * ‖c n‖) * (p n * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖)) ^ 2 :=
        pow_le_pow_left₀ hX0 hle 2
      rw [hf2] at hcs
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hg2 hSN0))
    have hDw0 := formNormSq_nonneg' ha w
    have hDv := hα v
    have hNv := hβ v
    rw [← hw, ← hX] at hDv hNv
    have hXb : X ≤ α * SN := by
      rcases hX0.eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have h1 : X * X ≤ (α * SN) * X := by
          have := hX2.trans (mul_le_mul_of_nonneg_left hDv hSN0)
          nlinarith only [this]
        exact le_of_mul_le_mul_right h1 hpos
    have hDw : formNormSq ha w ≤ α ^ 2 * SN := by
      have := mul_le_mul_of_nonneg_left hXb hα0
      nlinarith only [hDv, this]
    have hNw : ‖w‖ ^ 2 ≤ α * β * SN := by
      have := mul_le_mul_of_nonneg_left hXb hβ0
      nlinarith only [hNv, this]
    have h4 : SN ^ 4 ≤ K * SN ^ 2 := by
      have hs := conjRep_pow_four_le ha ⟨w, hS v⟩ hy
      have e : ‖conjRep ha w y‖ = SN := by
        rw [hwy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSN0]
      have hs' : SN ^ 4 ≤ 4 * ‖w‖ ^ 2 * (formNormSq ha w + a / 2 * ‖w‖ ^ 2) := by
        rw [← e]; exact hs
      have hc0 : 0 ≤ formNormSq ha w + a / 2 * ‖w‖ ^ 2 := by have := ha.le; positivity
      calc SN ^ 4 ≤ 4 * ‖w‖ ^ 2 * (formNormSq ha w + a / 2 * ‖w‖ ^ 2) := hs'
        _ ≤ 4 * (α * β * SN) * (α ^ 2 * SN + a / 2 * (α * β * SN)) :=
            mul_le_mul (by linarith) (add_le_add hDw (mul_le_mul_of_nonneg_left hNw
              (by linarith))) hc0 (by positivity)
        _ = K * SN ^ 2 := by rw [hK]; ring
    rcases hSN0.eq_or_lt with h0 | hpos
    · rw [← h0]; simpa using hK0
    · have hpos2 : 0 < SN ^ 2 := by positivity
      have h5 : SN ^ 2 * SN ^ 2 ≤ K * SN ^ 2 := by
        have e : SN ^ 4 = SN ^ 2 * SN ^ 2 := by ring
        rw [← e]; exact h4
      exact le_of_mul_le_mul_right h5 hpos2
  have hpart' : ∀ N, ∑ n ∈ Finset.range N, 2 * a * n * ‖c n‖ ^ 2 ≤ √K := fun N =>
    (le_abs_self _).trans (Real.abs_le_sqrt (hpart N))
  have hnn : ∀ n : ℕ, 0 ≤ 2 * a * n * ‖c n‖ ^ 2 := fun n => by have := ha.le; positivity
  have hsum : Summable fun n : ℕ => 2 * a * n * ‖c n‖ ^ 2 := summable_of_sum_range_le hnn hpart'
  refine ⟨hsum, ?_⟩
  have hle : formNormSq ha j ≤ √K := Real.tsum_le_of_sum_range_le hnn hpart'
  have h0 := formNormSq_nonneg' ha j
  calc formNormSq ha j ^ 2 ≤ √K ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = K := Real.sq_sqrt hK0

/-- The arithmetic of the point bound: from `J² ≤ A/R³`, `D² ≤ B/R`, `a ≤ R` and
`P ≤ 4J(D + (a/2)J)`, `P² ≤ (32AB + 8A²)/R⁴`. -/
lemma point_arith {J D R a P A B : ℝ} (hR : 0 < R) (haR : a ≤ R) (ha0 : 0 ≤ a) (hJ0 : 0 ≤ J)
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : J ^ 2 ≤ A / R ^ 3)
    (hD : D ^ 2 ≤ B / R) (hP : P ≤ 4 * J * (D + a / 2 * J)) :
    P ^ 2 ≤ (32 * A * B + 8 * A ^ 2) / R ^ 4 := by
  have h1 : P ^ 2 ≤ (4 * J * (D + a / 2 * J)) ^ 2 := pow_le_pow_left₀ hP0 hP 2
  have h2 : (4 * J * (D + a / 2 * J)) ^ 2 ≤ 32 * (J ^ 2 * D ^ 2) + 8 * (a ^ 2 * (J ^ 2) ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg J) (sq_nonneg (D - a / 2 * J))]
  have h3 : J ^ 2 * D ^ 2 ≤ A / R ^ 3 * (B / R) :=
    mul_le_mul hJ hD (sq_nonneg _) (by positivity)
  have h4 : a ^ 2 * (J ^ 2) ^ 2 ≤ R ^ 2 * (A / R ^ 3) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ ha0 haR 2) (pow_le_pow_left₀ (sq_nonneg _) hJ 2)
      (by positivity) (by positivity)
  have e1 : A / R ^ 3 * (B / R) = A * B / R ^ 4 := by field_simp
  have e2 : R ^ 2 * (A / R ^ 3) ^ 2 = A ^ 2 / R ^ 4 := by field_simp
  have e3 : (32 * A * B + 8 * A ^ 2) / R ^ 4 = 32 * (A * B / R ^ 4) + 8 * (A ^ 2 / R ^ 4) := by
    ring
  rw [e1] at h3; rw [e2] at h4; rw [e3]
  linarith

/-! ### The transfer through the resolvent identity -/

lemma add_mem_formDomain (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) : u + v ∈ formDomain ha := by
  show Summable _
  have hs : Summable fun n : ℕ => 2 * (2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) +
      2 * (2 * a * n * ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2) :=
    ((show Summable _ from hu).mul_left 2).add ((show Summable _ from hv).mul_left 2)
  refine hs.of_nonneg_of_le (fun n => by have := ha.le; positivity) fun n => ?_
  rw [map_add, lp.coeFn_add, Pi.add_apply]
  have h := norm_add_sq_le (((hermiteBasis ha).repr u : ℕ → ℂ) n)
    (((hermiteBasis ha).repr v : ℕ → ℂ) n)
  have hn : 0 ≤ 2 * a * n := by have := ha.le; positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]
where
  norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have := norm_add_le x y
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

/-- **The transfer of the column representation through the resolvent identity**: if
`Φ_zg = Φ_τg + (τ - z)Φ_τΦ_zg`, then the column representers satisfy
`j^z = j^τ + (τ - z)Φ_τ j^z`. -/
theorem column_transfer (ha : 0 < a) (Φz Φτ : 𝓗 →L[ℂ] 𝓗) (z τ : ℂ)
    (hid : ∀ g, Φz g = Φτ g + (τ - z) • Φτ (Φz g))
    (hzf : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (hτf : ∀ g, ContinuousLinearMap.adjoint Φτ g ∈ formDomain ha) {y : ℝ} (hy : 0 ≤ y)
    {jz jτ : 𝓗} (hjz : ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ jz g)
    (hjτ : ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φτ g) y = inner ℂ jτ g) :
    jz = jτ + (τ - z) • Φτ jz := by
  have hadj : ∀ g, ContinuousLinearMap.adjoint Φz g = ContinuousLinearMap.adjoint Φτ g +
      conj (τ - z) • ContinuousLinearMap.adjoint Φz (ContinuousLinearMap.adjoint Φτ g) := by
    intro g
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hid, inner_add_left, inner_smul_left,
      inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  refine ext_inner_right ℂ fun g => ?_
  rw [← hjz, hadj, conjRep_add_of_mem ha (hτf g)]
  · rw [show conj (τ - z) • ContinuousLinearMap.adjoint Φz (ContinuousLinearMap.adjoint Φτ g) =
        ContinuousLinearMap.adjoint Φz (conj (τ - z) • ContinuousLinearMap.adjoint Φτ g) by
        rw [map_smul]]
    rw [hjτ, hjz, inner_smul_right, inner_add_left, inner_smul_left,
      ← ContinuousLinearMap.adjoint_inner_right]
  · rw [← map_smul]; exact hzf _
  · rw [← hadj]; exact hzf g
  · exact hy

/-! ### Point values on `greenV4:region` -/

section GreenPoints

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The dual coercive bounds for the adjoint scalar fuel inverse on `greenV4:region`**:
`D(Φ*v) ≤ 16|⟨v, Φ*v⟩|` and `‖Φ*v‖² ≤ (4/|z|)|⟨v, Φ*v⟩|`. -/
theorem green_adjoint_dual (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    (∀ v, ContinuousLinearMap.adjoint Φ v ∈ ouDomain ha) ∧
    (∀ v, formNormSq ha (ContinuousLinearMap.adjoint Φ v) ≤
      16 * ‖inner ℂ v (ContinuousLinearMap.adjoint Φ v)‖) ∧
    (∀ v, ‖ContinuousLinearMap.adjoint Φ v‖ ^ 2 ≤
      4 / ‖z‖ * ‖inner ℂ v (ContinuousLinearMap.adjoint Φ v)‖) := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have hleft := green_left_inverse (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    hVμ hμa hc hzre hzR Φ hm hΦ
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
  have key : ∀ v, ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint Φ v‖ ^ 2 +
      formNormSq ha (ContinuousLinearMap.adjoint Φ v) / 8 ≤
        2 * ‖inner ℂ v (ContinuousLinearMap.adjoint Φ v)‖ := by
    intro v
    set w := ContinuousLinearMap.adjoint Φ v with hwdef
    have hw := hmem v
    have hform := adjoint_form w _ (hrel v) hw
    have hZ : z * ((‖w‖ ^ 2 : ℝ) : ℂ) + inner ℂ w (-(𝐓 ⟨w, hw⟩)) = inner ℂ v w := by
      rw [hform, inner_sub_left, inner_smul_left, Complex.conj_conj, inner_self_ofReal]
      ring
    have hcore := commonOp_green_core (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
      (hK := hK) hVμ hμa hc hzre hzR ⟨w, hw⟩
    have hcore' : ‖z‖ / 2 * ‖w‖ ^ 2 +
        (ν * formD2 (⟨w, hw⟩ : ouDomain ha) +
          (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2) / 4 ≤
          2 * ‖inner ℂ v w‖ := by
      have e : z * ((‖((⟨w, hw⟩ : ouDomain ha) : 𝓗)‖ ^ 2 : ℝ) : ℂ) +
          inner ℂ ((⟨w, hw⟩ : ouDomain ha) : 𝓗) (-(𝐓 ⟨w, hw⟩)) = inner ℂ v w := hZ
      rw [e] at hcore
      exact hcore
    have hD0 := formD2_nonneg (⟨w, hw⟩ : ouDomain ha)
    have hB : 0 ≤ (1 - ν) * (a / 2) * ‖seqB (⟨w, hw⟩ : ouDomain ha)‖ ^ 2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have hνD := mul_le_mul_of_nonneg_right hν1 hD0
    have hfD : formNormSq ha w = formD2 (⟨w, hw⟩ : ouDomain ha) := rfl
    rw [hfD]
    linarith
  refine ⟨hmem, fun v => ?_, fun v => ?_⟩
  · have := key v
    have h0 : 0 ≤ ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint Φ v‖ ^ 2 := by positivity
    linarith
  · have := key v
    have h0 := formNormSq_nonneg' ha (ContinuousLinearMap.adjoint Φ v)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
    nlinarith

/-- **The point values of the conjugated scalar fuel kernel on `greenV4:region`** (equation
`greenV4:point`): the column representer `j_y` of `Φ` lies in the form domain, `D(j_y)² ≤ 73728/R`,
and `K(x, y) = √m(x)ĵ_y(x)` satisfies `|K(x, y)|⁸ ≤ 2³⁴/R⁴`. -/
theorem green_fuel_point_kernel (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 4096 / ‖z‖ ^ 3 + 512 * a / ‖z‖ ^ 4 ∧
      formNormSq ha j ^ 2 ≤ 73728 / ‖z‖ ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ^ 8 ≤ 2 ^ 34 / ‖z‖ ^ 4 := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have haR : a ≤ ‖z‖ := by nlinarith
  obtain ⟨hmem, hα, hβ⟩ := green_adjoint_dual hVμ hμa hc hzre hzR Φ hm hΦ
  obtain ⟨j, hj4, hjg⟩ := green_fuel_kernel_col hVμ hμa hc hzre hzR Φ hm hΦ hy
  obtain ⟨hjf, hjD⟩ := dual_column_energy ha (ContinuousLinearMap.adjoint Φ) hmem
    (by norm_num) (by positivity) hα hβ hy hjg
  have h1 : a / 2 * (4 / ‖z‖) ≤ 2 := by
    rw [show a / 2 * (4 / ‖z‖) = 2 * (a / ‖z‖) by ring]
    have := div_le_one_of_le₀ haR hzpos.le
    linarith
  have hD2 : formNormSq ha j ^ 2 ≤ 73728 / ‖z‖ := by
    refine hjD.trans ?_
    calc 4 * 16 ^ 2 * (4 / ‖z‖) * (16 + a / 2 * (4 / ‖z‖)) ≤
        4 * 16 ^ 2 * (4 / ‖z‖) * 18 := by gcongr; linarith
      _ = 73728 / ‖z‖ := by ring
  have hJ : (‖j‖ ^ 2) ^ 2 ≤ 4608 / ‖z‖ ^ 3 := by
    have e : (‖j‖ ^ 2) ^ 2 = ‖j‖ ^ 4 := by ring
    rw [e]
    refine hj4.trans ?_
    have h2 : 512 * a / ‖z‖ ^ 4 ≤ 512 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 512 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e2 : (4608 : ℝ) / ‖z‖ ^ 3 = 4096 / ‖z‖ ^ 3 + 512 / ‖z‖ ^ 3 := by ring
    rw [e2]; linarith
  refine ⟨j, hjf, hjg, hj4, hD2, fun x hx => ?_⟩
  have hP := conjRep_pow_four_le_form ha hjf hx
  have := point_arith hzpos haR ha.le (by positivity) (formNormSq_nonneg' ha j) (by positivity)
    (by norm_num) (by norm_num) hJ hD2 hP
  calc ‖conjRep ha j x‖ ^ 8 = (‖conjRep ha j x‖ ^ 4) ^ 2 := by ring
    _ ≤ _ := this
    _ ≤ 2 ^ 34 / ‖z‖ ^ 4 := by gcongr; norm_num

end GreenPoints

/-- **The dual coercive bound for the adjoint thermal resolvent**: for `Re z ≥ -a/8`, `|z| ≥ 4a`,
`(|z|/2)‖Γ_z*v‖² + D(Γ_z*v) ≤ 2|⟨v, Γ_z*v⟩|`. -/
theorem green_thermal_dual (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzR : 4 * a ≤ ‖z‖) (v : 𝓗) :
    ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v‖ ^ 2 +
      formNormSq ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v) ≤
        2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)‖ := by
  rw [adjoint_freeResolvent]
  set w := freeResolvent ha (z := conj z) (by rwa [Complex.conj_re]) (by simpa using hz0) v
    with hwdef
  have hwm : w ∈ ouDomain ha := freeResolvent_mem_ouDomain ha _ _ v
  have hrinv : conj z • w - ouGen ha ⟨w, hwm⟩ = v := resolvent_right_inverse ha _ _ v
  have hD := inner_neg_ouGen_self ha ⟨w, hwm⟩
  have hD' : inner ℂ (ouGen ha ⟨w, hwm⟩) w = -((formNormSq ha w : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← neg_neg (ouGen ha ⟨w, hwm⟩), inner_neg_right, map_neg]
    have e : inner ℂ w (-ouGen ha ⟨w, hwm⟩) = ((formNormSq ha w : ℝ) : ℂ) := hD
    rw [e, Complex.conj_ofReal]
  set S : ℝ := ‖w‖ ^ 2 with hS
  set D := formNormSq ha w with hDdef
  have hS0 : 0 ≤ S := by positivity
  have hD0 : 0 ≤ D := formNormSq_nonneg' ha w
  have hZ : inner ℂ v w = z * (S : ℂ) + (D : ℂ) := by
    rw [← hrinv, inner_sub_left, inner_smul_left, Complex.conj_conj, inner_self_ofReal, hD']
    ring
  have hZr : (inner ℂ v w).re = z.re * S + D := by rw [hZ]; simp [Complex.mul_re]
  have hZi : (inner ℂ v w).im = z.im * S := by rw [hZ]; simp [Complex.mul_im]
  have hstrip := strip_ineq (by positivity : (0 : ℝ) ≤ a / 8) hz
  have h1 : (‖z‖ - 2 * (a / 8)) * S ≤ (z.re + |z.im|) * S := mul_le_mul_of_nonneg_right hstrip hS0
  have h2 : ‖z‖ / 2 * S ≤ (‖z‖ - 2 * (a / 8)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS0
  have h3 : |z.im| * S = |z.im * S| := by rw [abs_mul, abs_of_nonneg hS0]
  have hri : |(inner ℂ v w).re| + |(inner ℂ v w).im| ≤ 2 * ‖inner ℂ v w‖ := by
    linarith only [Complex.abs_re_le_norm (inner ℂ v w), Complex.abs_im_le_norm (inner ℂ v w)]
  have h4 : z.re * S + D ≤ |(inner ℂ v w).re| := by rw [← hZr]; exact le_abs_self _
  have h5 : |z.im * S| = |(inner ℂ v w).im| := by rw [hZi]
  linarith

/-- **The point values of the conjugated thermal kernel on `greenV4:region`**: for `Re z ≥ -a/8`,
`R = |z| ≥ 4a`, the column representer lies in the form domain and `|G(x, y)|⁸ ≤ 2¹⁹/R⁴`. -/
theorem green_thermal_point_kernel (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzR : 4 * a ≤ ‖z‖) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
        inner ℂ j g) ∧
      ‖j‖ ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
      formNormSq ha j ^ 2 ≤ 256 / ‖z‖ ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ^ 8 ≤ 2 ^ 19 / ‖z‖ ^ 4 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have haR : a ≤ ‖z‖ := by linarith
  have hmem : ∀ v, ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v ∈ ouDomain ha := by
    intro v; rw [adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ v
  have hα : ∀ v, formNormSq ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v) ≤
      2 * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)‖ := by
    intro v
    have := green_thermal_dual ha hz hz0 hzR v
    have h0 : 0 ≤ ‖z‖ / 2 * ‖ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v‖ ^ 2 := by
      positivity
    linarith
  have hβ : ∀ v, ‖ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v‖ ^ 2 ≤
      4 / ‖z‖ * ‖inner ℂ v (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)‖ := by
    intro v
    have := green_thermal_dual ha hz hz0 hzR v
    have h0 := formNormSq_nonneg' ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) v)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
    nlinarith
  obtain ⟨j, hj4, hjg⟩ := freeResolvent_kernel_col ha hz hz0 hy
  obtain ⟨hjf, hjD⟩ := dual_column_energy ha _ hmem (by norm_num) (by positivity) hα hβ hy hjg
  have h1 : a / 2 * (4 / ‖z‖) ≤ 2 := by
    rw [show a / 2 * (4 / ‖z‖) = 2 * (a / ‖z‖) by ring]
    have := div_le_one_of_le₀ haR hzpos.le
    linarith
  have hD2 : formNormSq ha j ^ 2 ≤ 256 / ‖z‖ := by
    refine hjD.trans ?_
    calc 4 * 2 ^ 2 * (4 / ‖z‖) * (2 + a / 2 * (4 / ‖z‖)) ≤ 4 * 2 ^ 2 * (4 / ‖z‖) * 4 := by
          gcongr; linarith
      _ = 256 / ‖z‖ := by ring
  have hJ : (‖j‖ ^ 2) ^ 2 ≤ 48 / ‖z‖ ^ 3 := by
    have e : (‖j‖ ^ 2) ^ 2 = ‖j‖ ^ 4 := by ring
    rw [e]
    refine hj4.trans ?_
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e2 : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e2]; linarith
  refine ⟨j, hjf, hjg, hj4, hD2, fun x hx => ?_⟩
  have hP := conjRep_pow_four_le_form ha hjf hx
  have := point_arith hzpos haR ha.le (by positivity) (formNormSq_nonneg' ha j) (by positivity)
    (by norm_num) (by norm_num) hJ hD2 hP
  calc ‖conjRep ha j x‖ ^ 8 = (‖conjRep ha j x‖ ^ 4) ^ 2 := by ring
    _ ≤ _ := this
    _ ≤ 2 ^ 19 / ‖z‖ ^ 4 := by gcongr; norm_num

/-! ### Point values away from `greenV4:region`, through the resolvent identity -/

lemma conjRep_smul_of_mem (ha : 0 < a) {u : 𝓗} (c : ℂ) (hu : u ∈ formDomain ha)
    (hcu : c • u ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    conjRep ha (c • u) x = c * conjRep ha u x := by
  simp only [conjRep]
  rw [ouRep_smul_of_mem ha c hu hcu hx]
  ring

/-- **The thermal resolvent identity** `Γ_zg = Γ_τg + (τ - z)Γ_τΓ_zg`. -/
lemma freeResolvent_identity (ha : 0 < a) {z τ : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hτ : -(a / 8) ≤ τ.re) (hτ0 : τ ≠ 0) (g : 𝓗) :
    freeResolvent ha hz hz0 g = freeResolvent ha hτ hτ0 g +
      (τ - z) • freeResolvent ha hτ hτ0 (freeResolvent ha hz hz0 g) := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    repr_freeResolvent, repr_freeResolvent, repr_freeResolvent, repr_freeResolvent, smul_eq_mul]
  have h1 := resCoeff_mul ha hz hz0 n
  have h2 := resCoeff_mul ha hτ hτ0 n
  linear_combination (((hermiteBasis ha).repr g : ℕ → ℂ) n) *
    (resCoeff a τ n * h1 - resCoeff a z n * h2)

/-- **The point values of the conjugated thermal kernel for `Re z ≥ -a/8`, `z ≠ 0`**
(`pocketv4:kernels`, `lowv4:kernels`): with `τ = 8a`, the column representer of `Γ_z` is
`j^z = j^τ + (τ - z)Γ_τ j^z`, it lies in the form domain, and
`|G_z(x, y)| ≤ A + (8a + |z|)BC` with `A⁸ ≤ 2⁷/a⁴` (the point value at `τ`), `B⁴ ≤ 1/a³` (the row
of `Γ_τ`) and `C⁴ ≤ 16/|z|³ + 32a/|z|⁴` (the column of `Γ_z`), i.e.
`|G_z(x, y)| ≤ C(a^{-1/2} + a^{1/2}/|z|)` for `|z| ≤ Ca`. -/
theorem thermal_point_kernel (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) {y : ℝ}
    (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
        inner ℂ j g) ∧
      ∀ x, 0 ≤ x → ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A ^ 8 ≤ 2 ^ 7 / a ^ 4 ∧
        B ^ 4 ≤ 1 / a ^ 3 ∧ C ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧
        ‖conjRep ha j x‖ ≤ A + (8 * a + ‖z‖) * B * C := by
  set τ : ℂ := ((8 * a : ℝ) : ℂ) with hτdef
  have hτn : ‖τ‖ = 8 * a := by
    rw [hτdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hτre : τ.re = 8 * a := by rw [hτdef, Complex.ofReal_re]
  have hτ : -(a / 8) ≤ τ.re := by rw [hτre]; linarith
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, norm_zero] at hτn; linarith
  have hτR : 4 * a ≤ ‖τ‖ := by rw [hτn]; linarith
  obtain ⟨jτ, hjτf, hjτg, -, -, hKτ⟩ := green_thermal_point_kernel ha hτ hτ0 hτR hy
  obtain ⟨jz, hjz4, hjzg⟩ := freeResolvent_kernel_col ha hz hz0 hy
  have hzf : ∀ g, ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g ∈ formDomain ha := by
    intro g; rw [adjoint_freeResolvent]
    exact mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha _ _ g⟩
  have hτf : ∀ g, ContinuousLinearMap.adjoint (freeResolvent ha hτ hτ0) g ∈ formDomain ha := by
    intro g; rw [adjoint_freeResolvent]
    exact mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha _ _ g⟩
  have htr := column_transfer ha (freeResolvent ha hz hz0) (freeResolvent ha hτ hτ0) z τ
    (freeResolvent_identity ha hz hz0 hτ hτ0) hzf hτf hy hjzg hjτg
  have hΓm : freeResolvent ha hτ hτ0 jz ∈ ouDomain ha := freeResolvent_mem_ouDomain ha _ _ jz
  have hΓf : freeResolvent ha hτ hτ0 jz ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hΓm⟩
  have hsf : (τ - z) • freeResolvent ha hτ hτ0 jz ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hΓm⟩
  have hjzf : jz ∈ formDomain ha := by rw [htr]; exact add_mem_formDomain ha hjτf hsf
  refine ⟨jz, hjzf, hjzg, fun x hx => ?_⟩
  obtain ⟨kτ, hkτ4, hkτg⟩ := freeResolvent_kernel_row ha hτ hτ0 hx
  refine ⟨‖conjRep ha jτ x‖, ‖kτ‖, ‖jz‖, norm_nonneg _, norm_nonneg _, norm_nonneg _, ?_, ?_,
    hjz4, ?_⟩
  · have h := hKτ x hx
    rw [hτn] at h
    refine h.trans (le_of_eq ?_)
    field_simp; norm_num
  · refine hkτ4.trans ?_
    rw [hτn]
    have e : 16 / (8 * a) ^ 3 + 32 * a / (8 * a) ^ 4 = 5 / (128 * a ^ 3) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos ha 3]
  · have e1 : conjRep ha jz x = conjRep ha jτ x + (τ - z) * inner ℂ kτ jz := by
      conv_lhs => rw [htr]
      rw [conjRep_add_of_mem ha hjτf hsf (by rw [← htr]; exact hjzf) hx,
        conjRep_smul_of_mem ha _ hΓf hsf hx, hkτg]
    rw [e1]
    have hτz : ‖τ - z‖ ≤ 8 * a + ‖z‖ := (norm_sub_le _ _).trans (by rw [hτn])
    calc ‖conjRep ha jτ x + (τ - z) * inner ℂ kτ jz‖
        ≤ ‖conjRep ha jτ x‖ + ‖τ - z‖ * (‖kτ‖ * ‖jz‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ‖conjRep ha jτ x‖ + (8 * a + ‖z‖) * (‖kτ‖ * ‖jz‖) := by
          gcongr
      _ = ‖conjRep ha jτ x‖ + (8 * a + ‖z‖) * ‖kτ‖ * ‖jz‖ := by ring

section FuelPoints

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

namespace CommonHyp

/-- The full fuel inverse `Φ_w = P_f/w + R_f(w)` is a right inverse of `w - T` into the domain. -/
lemma fullInv_spec (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {w : ℂ} (hw0 : w ≠ 0)
    (hw : -(a / 16) ≤ w.re) :
    ∃ hm : ∀ g, (w⁻¹ • commonProj hvec (F : 𝓗) + H.regRes w hw) g ∈ ouDomain ha,
      ∀ g, w • (w⁻¹ • commonProj hvec (F : 𝓗) + H.regRes w hw) g - 𝐓 ⟨_, hm g⟩ = g :=
  ⟨fun g => (H.pole_decomposition w hw0 hw g).1, fun g => (H.pole_decomposition w hw0 hw g).2.1⟩

/-- The adjoint of the full fuel inverse maps into the Hermite domain. -/
lemma fullInv_adjoint_mem (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {w : ℂ}
    (hw : -(a / 16) ≤ w.re) (g : 𝓗) :
    ContinuousLinearMap.adjoint (w⁻¹ • commonProj hvec (F : 𝓗) + H.regRes w hw) g ∈
      ouDomain ha := by
  rw [map_add, ContinuousLinearMap.add_apply, LinearIsometryEquiv.map_smulₛₗ,
    ContinuousLinearMap.smul_apply, commonProj_adjoint_apply, smul_smul]
  exact (ouDomain ha).add_mem ((ouDomain ha).smul_mem _ H.hvec_mem) (H.adjoint_regRes_mem w hw g)

/-- **The point values of the conjugated fuel kernel for `Re z ≥ -a/16`, `z ≠ 0`**
(`pocketv4:kernels`, `lowv4:kernels`): with `τ = 8a` and the green inverse `Φ_τ`, the column
representer of `Φ_z = P_f/z + R_f(z)` is `j^z = j^τ + (τ - z)Φ_τ j^z`; it lies in the form domain,
and `|F_z(x, y)| ≤ A + (8a + |z|)B(C₁ + C₂)` with `A⁸ ≤ 2²²/a⁴` (the point value at `τ`),
`B⁴ ≤ 9/a³` (the row of `Φ_τ`), `C₁⁴ ≤ 5a‖P_f‖⁴/|z|⁴` and `C₂⁴ ≤ 116352‖I - P_f‖⁴/(a + |z|)³`
(the column of `Φ_z`): `|F_z(x, y)| ≤ C(a^{-1/2} + a^{1/2}/|z|)` for `|z| ≤ Ca`
(equation `pocketv4:globalpoint`; `Ca^{-1/2}` on `ρa ≤ |z| ≤ Ba`, `lowv4:kernels`). -/
theorem fuel_point_kernel (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ} (hz0 : z ≠ 0)
    (hz : -(a / 16) ≤ z.re) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz) g) y = inner ℂ j g) ∧
      ∀ x, 0 ≤ x → ∃ A B C₁ C₂ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        A ^ 8 ≤ 2 ^ 22 / a ^ 4 ∧ B ^ 4 ≤ 9 / a ^ 3 ∧
        C₁ ^ 4 ≤ 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 ∧
        C₂ ^ 4 ≤
          116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ∧
        ‖conjRep ha j x‖ ≤ A + (8 * a + ‖z‖) * B * (C₁ + C₂) := by
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℂ, τ = ((8 * a : ℝ) : ℂ) := ⟨_, rfl⟩
  have hτn : ‖τ‖ = 8 * a := by
    rw [hτdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hτre : τ.re = 8 * a := by rw [hτdef, Complex.ofReal_re]
  have hτ : -(a / 16) ≤ τ.re := by rw [hτre]; linarith
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, norm_zero] at hτn; linarith
  have hμa : μ ≤ a := by have := H.hμ; linarith
  have hc1 : -(1 * a) ≤ τ.re := by rw [hτre]; linarith
  have hcR : (4 * 1 + 3) * a ≤ ‖τ‖ := by rw [hτn]; linarith
  obtain ⟨Φτ, hmτ, hΦτ, -⟩ : ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain ha,
      (∀ g, τ • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) ∧ Φ = τ⁻¹ • commonProj hvec (F : 𝓗) + H.regRes τ hτ :=
    ⟨_, (H.fullInv_spec hτ0 hτ).1, (H.fullInv_spec hτ0 hτ).2, rfl⟩
  obtain ⟨Φz, hmz, hΦz, hΦzdef⟩ : ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain ha,
      (∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) ∧ Φ = z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz :=
    ⟨_, (H.fullInv_spec hz0 hz).1, (H.fullInv_spec hz0 hz).2, rfl⟩
  obtain ⟨jτ, hjτf, hjτg, -, -, hKτ⟩ := green_fuel_point_kernel H.hVμ hμa zero_le_one hc1 hcR
    Φτ hmτ hΦτ hy
  obtain ⟨hτadj, -, -⟩ := green_adjoint_dual H.hVμ hμa zero_le_one hc1 hcR Φτ hmτ hΦτ
  obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_col hz0 hz hy
  have hkg' : ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (k₁ + k₂) g := by
    rw [hΦzdef]; exact hkg
  have hleft := green_left_inverse (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    H.hVμ hμa zero_le_one hc1 hcR Φτ hmτ hΦτ
  have hid : ∀ g, Φz g = Φτ g + (τ - z) • Φτ (Φz g) := by
    intro g
    have h1 : Φτ (τ • Φz g - 𝐓 ⟨Φz g, hmz g⟩) = Φz g := hleft ⟨Φz g, hmz g⟩
    have h2 : z • Φz g - 𝐓 ⟨Φz g, hmz g⟩ = g := hΦz g
    have e : τ • Φz g - 𝐓 ⟨Φz g, hmz g⟩ = g + (τ - z) • Φz g := by
      calc τ • Φz g - 𝐓 ⟨Φz g, hmz g⟩ = (z • Φz g - 𝐓 ⟨Φz g, hmz g⟩) + (τ - z) • Φz g := by
            rw [sub_smul]; abel
        _ = g + (τ - z) • Φz g := by rw [h2]
    rw [e, map_add, map_smul] at h1
    exact h1.symm
  have hzf : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha := fun g => by
    rw [hΦzdef]; exact mem_formDomain_of_ouDomain ha ⟨_, H.fullInv_adjoint_mem hz g⟩
  have hτf : ∀ g, ContinuousLinearMap.adjoint Φτ g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, hτadj g⟩
  have htr := column_transfer ha Φz Φτ z τ hid hzf hτf hy hkg' hjτg
  have hΦm : Φτ (k₁ + k₂) ∈ ouDomain ha := hmτ _
  have hΦf : Φτ (k₁ + k₂) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΦm⟩
  have hsf : (τ - z) • Φτ (k₁ + k₂) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hΦm⟩
  have hjzf : k₁ + k₂ ∈ formDomain ha := by rw [htr]; exact add_mem_formDomain ha hjτf hsf
  refine ⟨k₁ + k₂, hjzf, hkg, fun x hx => ?_⟩
  obtain ⟨kτ, hkτ4, hkτg⟩ := green_fuel_kernel_row H.hVμ hμa zero_le_one hc1 hcR Φτ hmτ hΦτ hx
  refine ⟨‖conjRep ha jτ x‖, ‖kτ‖, ‖k₁‖, ‖k₂‖, norm_nonneg _, norm_nonneg _, norm_nonneg _,
    norm_nonneg _, ?_, ?_, hk₁, hk₂, ?_⟩
  · have h := hKτ x hx
    rw [hτn] at h
    refine h.trans (le_of_eq ?_)
    field_simp; norm_num
  · refine hkτ4.trans ?_
    rw [hτn]
    have e : 4096 / (8 * a) ^ 3 + 512 * a / (8 * a) ^ 4 = 65 / (8 * a ^ 3) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos ha 3]
  · have e1 : conjRep ha (k₁ + k₂) x = conjRep ha jτ x + (τ - z) * inner ℂ kτ (k₁ + k₂) := by
      conv_lhs => rw [htr]
      rw [conjRep_add_of_mem ha hjτf hsf (by rw [← htr]; exact hjzf) hx,
        conjRep_smul_of_mem ha _ hΦf hsf hx, hkτg]
    rw [e1]
    have hτz : ‖τ - z‖ ≤ 8 * a + ‖z‖ := (norm_sub_le _ _).trans (by rw [hτn])
    have hk : ‖k₁ + k₂‖ ≤ ‖k₁‖ + ‖k₂‖ := norm_add_le _ _
    calc ‖conjRep ha jτ x + (τ - z) * inner ℂ kτ (k₁ + k₂)‖
        ≤ ‖conjRep ha jτ x‖ + ‖τ - z‖ * (‖kτ‖ * ‖k₁ + k₂‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ‖conjRep ha jτ x‖ + (8 * a + ‖z‖) * (‖kτ‖ * (‖k₁‖ + ‖k₂‖)) := by
          gcongr
      _ = ‖conjRep ha jτ x‖ + (8 * a + ‖z‖) * ‖kτ‖ * (‖k₁‖ + ‖k₂‖) := by ring

end CommonHyp

end FuelPoints

end KernelPoints

end ThermoBlowup
