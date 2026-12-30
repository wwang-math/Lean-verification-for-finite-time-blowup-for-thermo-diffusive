/-
# Task B, part 6: the pointwise Agmon bound of the conjugated kernel (milestone M3,
equation `agmonv4:point`)

For `z` in the sector and the inverse `Φ_z`, let `j_{y₀}` be the column representer
(`√m(y₀)(Φ_z*g)^(y₀) = ⟨j_{y₀}, g⟩`). It lies in the form domain, and the conjugated kernel
`Φ̂_z(x, y₀) = √m(x)ĵ_{y₀}(x)` (the project's point kernel, `KernelPoints.lean`) satisfies
(`weighted_point_kernel`)
`(e^{c√R|x - y₀|}|Φ̂_z(x, y₀)|)⁸ ≤ 2⁵³/R⁴`, `c = 1/65`, i.e.
`|Φ̂_z(x, y₀)| ≤ 2^{53/8}R^{-1/2}e^{-c√R|x - y₀|}`.

Proof: the dual argument of `KernelPoints.lean` (which replaces the antidual point source) is run
for the conjugated adjoint `S = e^{φ}Φ_z*e^{-φ}` with the admissible weights
`φ = -c√Rψ_n(· - y₀)`; the coercive bounds it needs, `D(Sv) ≤ 32|⟨v, Sv⟩|` and
`‖Sv‖² ≤ (32/R)|⟨v, Sv⟩|`, are the adjoint Agmon estimate in tested form (`adj_tested`,
`agmon_core_B`). The weighted column representer `e^{-φ}j_{y₀}` is then in the form domain with
`D² ≤ 2²³/R` and `‖·‖⁴ ≤ 2²⁴/R³`, and the half-line Sobolev bound gives the point value;
`n → ∞` removes the truncation.
-/
import ThermoBlowup.AgmonScalar5

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

section Dual

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The dual argument on the form domain** (the version of `dual_column_energy` for operators
with range in the form domain): if `Sv` is in the form domain, `D(Sv) ≤ α|⟨v, Sv⟩|`,
`‖Sv‖² ≤ β|⟨v, Sv⟩|`, and `√m(y)(Sg)^(y) = ⟨j, g⟩`, then `j` is in the form domain and
`D(j)² ≤ 4α²β(α + (a/2)β)`. -/
theorem dual_column_energy_form (ha : 0 < a) (S : 𝓗 →L[ℂ] 𝓗) (hS : ∀ v, S v ∈ formDomain ha)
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
      exact Summable.sum_le_tsum _ (fun n _ => by have := ha.le; positivity) (hS v)
    set X := ‖inner ℂ v w‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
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
      have hs := conjRep_pow_four_le_form ha (hS v) hy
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

end Dual

section Point

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The weighted column representer is in the form domain**: for an admissible weight `φ`
with `φ(y₀) = 0`, `φ ≥ -B'`, the representer `e^{-φ}j_{y₀}` of the row of
`S = e^{φ}Φ_z*e^{-φ}` at `y₀` has `D(e^{-φ}j)² ≤ 2²³/R` and `‖e^{-φ}j‖⁴ ≤ 2²⁴/R³`. -/
theorem weighted_col_energy (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {y₀ : ℝ}
    (hy₀ : 0 ≤ y₀) {j : 𝓗} (hj : ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y₀ =
      inner ℂ j g)
    {φ φ' : ℝ → ℝ} {L B B' : ℝ} (hφ : AgmonWeight φ φ' L B) (hLz : 4225 * L ^ 2 ≤ ‖z‖)
    (hφ0 : φ y₀ = 0) (hlow : ∀ x, -B' ≤ φ x) :
    mulOp (fun x => Real.exp (-φ x)) (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg)
        (Real.exp_pos B').le (exp_neg_bound hlow) j ∈ formDomain ha ∧
      formNormSq ha (mulOp (fun x => Real.exp (-φ x))
        (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos B').le
          (exp_neg_bound hlow) j) ^ 2 ≤ 2 ^ 23 / ‖z‖ ∧
      ‖mulOp (fun x => Real.exp (-φ x)) (Real.continuous_exp.measurable.comp
        hφ.cont.measurable.neg) (Real.exp_pos B').le (exp_neg_bound hlow) j‖ ^ 4 ≤
          2 ^ 24 / ‖z‖ ^ 3 := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  obtain ⟨hS, hadj, hW⟩ := weightedBounds_adj (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK)
    hVμ hμa hz hzR hz0 Φ hm hΦ
  set Mρ : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
    hφ.exp_bound with hMρ
  set Mi : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (-φ x))
    (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos B').le
      (exp_neg_bound hlow) with hMi
  have hMM : ∀ v : 𝓗, Mρ (Mi v) = v := by
    intro v
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound (Mi v), mulOp_ae (fun x => Real.exp (-φ x))
      (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos B').le
      (exp_neg_bound hlow) v] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  set S : 𝓗 →L[ℂ] 𝓗 := Mρ.comp ((ContinuousLinearMap.adjoint Φ).comp Mi) with hSdef
  have hSv : ∀ v, S v = Mρ (ContinuousLinearMap.adjoint Φ (Mi v)) := fun v => rfl
  -- the tested form for `S`
  have htest : ∀ v, S v ∈ formDomain ha ∧ formNormSq ha (S v) ≤ 32 * ‖inner ℂ v (S v)‖ ∧
      ‖S v‖ ^ 2 ≤ 32 / ‖z‖ * ‖inner ℂ v (S v)‖ := by
    intro v
    obtain ⟨Vv, Vd, XV, P, Bv, hVv, -, -, hform, hformeq, hmom, hPi, hPμ, herr, hBv⟩ :=
      adj_tested (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hS hadj hφ (Mi v)
    have hSV : S v = Vv := by rw [hSv, hVv]
    have hBn : ‖Bv‖ = ‖inner ℂ v (S v)‖ := by
      rw [hBv, Complex.norm_conj, inner_mulOp_left, hMM, hSV, ← inner_conj_symm,
        Complex.norm_conj]
    have hcore := agmon_core_B ha hν1 hν2 hμa hz hzR hLz hmom hPi herr
    rw [hBn, hSV] at hcore
    have hP0 : 0 ≤ μ * ‖Vv‖ ^ 2 - P.re := by linarith
    have hX0 : 0 ≤ (1 - ν) * (a ^ 2 / 2) * ‖XV‖ ^ 2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have hD0 : 0 ≤ ‖Vd‖ ^ 2 := sq_nonneg _
    have hνD : 1 / 2 * ‖Vd‖ ^ 2 ≤ ν * ‖Vd‖ ^ 2 := mul_le_mul_of_nonneg_right hν1 hD0
    have hV0 : 0 ≤ ‖Vv‖ ^ 2 := sq_nonneg _
    rw [hSV]
    refine ⟨hform, ?_, ?_⟩
    · rw [hformeq]; nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
      nlinarith
  -- the row of `S` at `y₀` is `e^{-φ}j`
  have hrow : ∀ g, conjRep ha (S g) y₀ = inner ℂ (Mi j) g := by
    intro g
    obtain ⟨Vv, -, -, -, -, hVv, -⟩ :=
      adj_tested (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hS hadj hφ (Mi g)
    -- `S g = e^φ(Φ*e^{-φ}g)` has the continuous representative `e^φ ŵ`
    set w := ContinuousLinearMap.adjoint Φ (Mi g) with hw
    have hy := nice_ouRep ha ⟨w, hS (Mi g)⟩
    have hv := hφ.nice hy
    have hSe : S g = hv.memL.toLp (wfun φ (ouRep ha w)) := by
      rw [hSv]
      apply Lp.ext
      filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
        hφ.exp_bound w, hv.memL.coeFn_toLp,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w, hS (Mi g)⟩)).2.1] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    have hrep : conjRep ha (S g) y₀ = conjRep ha w y₀ := by
      rw [hSe]
      simp only [conjRep]
      rw [hv.ouRep_eq ha hy₀]
      simp only [wfun, hφ0, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hrep, hj, inner_mulOp_left]
  have hS' : ∀ v, S v ∈ formDomain ha := fun v => (htest v).1
  obtain ⟨hjf, hjD⟩ := dual_column_energy_form ha S hS' (by norm_num) (by positivity)
    (fun v => (htest v).2.1) (fun v => (htest v).2.2) hy₀ hrow
  refine ⟨hjf, ?_, ?_⟩
  · refine hjD.trans ?_
    have haR : a / 2 * (32 / ‖z‖) ≤ 2 := by
      rw [show a / 2 * (32 / ‖z‖) = 16 * (a / ‖z‖) by ring]
      have : a / ‖z‖ ≤ 1 / 10 := by
        rw [div_le_iff₀ hzpos]; linarith
      linarith
    calc 4 * 32 ^ 2 * (32 / ‖z‖) * (32 + a / 2 * (32 / ‖z‖)) ≤
        4 * 32 ^ 2 * (32 / ‖z‖) * 34 := by gcongr; linarith
      _ ≤ 2 ^ 23 / ‖z‖ := by
          rw [show 4 * 32 ^ 2 * (32 / ‖z‖) * 34 = 4456448 / ‖z‖ by ring]
          gcongr; norm_num
  · -- the norm of the row: the weighted point bound for `Φ*`
    have hpt : ∀ h : 𝓗, ‖inner ℂ (Mi j) h‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 * ‖h‖ ^ 4 := by
      intro h
      have := weighted_point_bound hzpos hzR hW hy₀ hφ hLz hφ0 hlow h
      rwa [hj, ← inner_mulOp_left] at this
    have hMk := hpt (Mi j)
    rw [inner_self_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      at hMk
    rcases (norm_nonneg (Mi j)).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hp : 0 < ‖Mi j‖ ^ 4 := by positivity
      have e : (‖Mi j‖ ^ 2) ^ 4 = ‖Mi j‖ ^ 4 * ‖Mi j‖ ^ 4 := by ring
      rw [e] at hMk
      exact le_of_mul_le_mul_right (by linarith) hp

/-- **M3, the pointwise Agmon bound** (equation `agmonv4:point`): for `V ≤ μ ≤ a`, `z` in the
sector with `|z| ≥ 10a`, the inverse `Φ_z` and `y₀ ≥ 0`, the column representer `j` of `Φ_z` at
`y₀` lies in the form domain, and the conjugated kernel `Φ̂_z(x, y₀) = √m(x)ĵ(x)`
(`conjRep ha j x`) satisfies, for every `x ≥ 0`,
`(e^{c√R|x - y₀|}|Φ̂_z(x, y₀)|)⁸ ≤ 2⁵³/R⁴`, `c = 1/65`, `R = |z|`;
i.e. `|Φ̂_z(x, y₀)| ≤ 2^{53/8}R^{-1/2}e^{-c√R|x - y₀|}`. The constants do not depend on `E`, `a`,
`ν`, `μ`. -/
theorem weighted_point_kernel (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {y₀ : ℝ}
    (hy₀ : 0 ≤ y₀) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y₀ = inner ℂ j g) ∧
      ∀ x, 0 ≤ x → (Real.exp (√‖z‖ / 65 * |x - y₀|) * ‖conjRep ha j x‖) ^ 8 ≤ 2 ^ 53 / ‖z‖ ^ 4 := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  obtain ⟨j, -, hj, -⟩ := weighted_col (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hμa
    hz hzR hz0 Φ hm hΦ hy₀
  -- `j` itself is in the form domain (the trivial weight)
  have hlow0 : ∀ x : ℝ, -(0 : ℝ) ≤ (fun _ : ℝ => (0 : ℝ)) x := fun x => by simp
  obtain ⟨hj0f, -, -⟩ := weighted_col_energy (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK)
    hVμ hμa hz hzR hz0 Φ hm hΦ hy₀ hj zero_weight (by simp) rfl hlow0
  have hM0 : mulOp (fun x => Real.exp (-(fun _ : ℝ => (0 : ℝ)) x))
      (Real.continuous_exp.measurable.comp zero_weight.cont.measurable.neg) (Real.exp_pos 0).le
      (exp_neg_bound hlow0) j = j := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (-(fun _ : ℝ => (0 : ℝ)) x))
      (Real.continuous_exp.measurable.comp zero_weight.cont.measurable.neg) (Real.exp_pos 0).le
      (exp_neg_bound hlow0) j] with x hx
    rw [hx]; simp
  rw [hM0] at hj0f
  refine ⟨j, hj0f, hj, fun x hx => ?_⟩
  set c : ℝ := √‖z‖ / 65 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : 4225 * c ^ 2 ≤ ‖z‖ := by
    rw [hc, div_pow, Real.sq_sqrt hzpos.le]; linarith
  -- the bound for each truncated weight
  have hn : ∀ n : ℕ, (Real.exp (c * psi n (x - y₀)) * ‖conjRep ha j x‖) ^ 8 ≤
      2 ^ 53 / ‖z‖ ^ 4 := by
    intro n
    have hφ := psi_weight n y₀ hc0
    have hlow : ∀ x, -(c * ((n : ℝ) + 1)) ≤ -(c * psi n (x - y₀)) := fun x => by
      have := psi_le n (x - y₀)
      nlinarith
    have hφ0 : -(c * psi n (y₀ - y₀)) = 0 := by rw [sub_self, psi_zero]; ring
    obtain ⟨hf, hD, hN⟩ := weighted_col_energy (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK)
      hVμ hμa hz hzR hz0 Φ hm hΦ hy₀ hj hφ hcR hφ0 hlow
    set jn := mulOp (fun x => Real.exp (-(fun y => -(c * psi n (y - y₀))) x))
      (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos _).le
        (exp_neg_bound hlow) j with hjn
    -- the continuous representatives: `ĵ_n = e^{cψ_n(· - y₀)}ĵ`
    have hrep : conjRep ha jn x = (Real.exp (c * psi n (x - y₀)) : ℂ) * conjRep ha j x := by
      have hc1 : ContinuousOn (ouRep ha jn) (Ici 0) := (ouRep_spec ha hf).1
      have hcont : Continuous (fun t : ℝ => (Real.exp (c * psi n (t - y₀)) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_psi n).comp (continuous_id.sub continuous_const))))
      have hc2 : ContinuousOn (fun t => (Real.exp (c * psi n (t - y₀)) : ℂ) * ouRep ha j t)
          (Ici 0) := hcont.continuousOn.mul (ouRep_spec ha hj0f).1
      have hae : ouRep ha jn =ᵐ[volume.restrict (Ioi 0)]
          fun t => (Real.exp (c * psi n (t - y₀)) : ℂ) * ouRep ha j t := by
        refine (ouMeasure_ac a).ae_le ?_
        filter_upwards [(ouRep_spec ha hf).2.1, mulOp_ae (fun x => Real.exp (-(fun y =>
          -(c * psi n (y - y₀))) x)) (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg)
          (Real.exp_pos _).le (exp_neg_bound hlow) j, (ouRep_spec ha hj0f).2.1] with t h1 h2 h3
        rw [← h1, h2, h3, neg_neg]
      have := eqOn_Ici_of_ae hc1 hc2 hae x hx
      simp only [conjRep]
      rw [this]; ring
    have hP := conjRep_pow_four_le_form ha hf hx
    have hJ : (‖jn‖ ^ 2) ^ 2 ≤ 2 ^ 24 / ‖z‖ ^ 3 := by
      calc (‖jn‖ ^ 2) ^ 2 = ‖jn‖ ^ 4 := by ring
        _ ≤ _ := hN
    have haR : a ≤ ‖z‖ := by linarith
    have := point_arith hzpos haR ha.le (by positivity) (formNormSq_nonneg' ha jn) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 2 ^ 24) (by norm_num : (0 : ℝ) ≤ 2 ^ 23) hJ hD hP
    rw [hrep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    calc (Real.exp (c * psi n (x - y₀)) * ‖conjRep ha j x‖) ^ 8 =
        ((Real.exp (c * psi n (x - y₀)) * ‖conjRep ha j x‖) ^ 4) ^ 2 := by ring
      _ ≤ (32 * 2 ^ 24 * 2 ^ 23 + 8 * (2 ^ 24) ^ 2) / ‖z‖ ^ 4 := this
      _ ≤ 2 ^ 53 / ‖z‖ ^ 4 := by gcongr; norm_num
  -- the limit `n → ∞`
  have hlim : Tendsto (fun n => (Real.exp (c * psi n (x - y₀)) * ‖conjRep ha j x‖) ^ 8) atTop
      (𝓝 ((Real.exp (c * |x - y₀|) * ‖conjRep ha j x‖) ^ 8)) := by
    have := ((Real.continuous_exp.tendsto _).comp ((tendsto_psi (x - y₀)).const_mul c))
    exact ((this.mul_const _).pow 8)
  exact le_of_tendsto' hlim hn

end Point

end ThermoBlowup.AgmonScalar
