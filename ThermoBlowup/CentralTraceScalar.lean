/-
# The central count without `det₂`: scalar and model ingredients

Ingredients of Lemma `centralv4:pole-count` and Theorem `centralv4:two` that do not need the
trace calculus:

* the free thermal resolvent `Γ_z` is Hilbert–Schmidt in the Hermite basis
  (`∑ₙ |z + 2an|⁻² < ∞`), and every resolvent family of `𝒜₁` equals it where both are defined;
* the thermal Riesz projection on `|z| = r ≤ a/8` is `h₀⟨h₀, ·⟩`, of rank one (`n_A = 1`);
* the **model identity**: if `S₀e = e` and `⟨e, S₀y⟩ = ⟨e, y⟩` (two-sided threshold eigenvector),
  `⟨e, u⟩ ≠ 0` and `(I - S₀ - c u⟨v, ·⟩)x = u`, then `⟨v, x⟩ = -1/c`; hence the logarithmic
  derivative of the model is `c'/c`;
* a holomorphic loop staying in a disc that excludes zero has `∮ c'/c = 0`.
-/
import ThermoBlowup.BasisTraceDefs
import ThermoBlowup.CoupledRank
import ThermoBlowup.RootCount

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The thermal resolvent is Hilbert–Schmidt -/

/-- `∑ₙ (n + 1)⁻²` converges (partial sums `≤ 2 - 2/(n + 1)`). -/
theorem summable_one_div_succ_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  refine summable_of_sum_range_le (c := 2) (fun n => by positivity) fun n => ?_
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e : 2 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1) ^ 2 - 2 / (((k + 1 : ℕ) : ℝ) + 1) =
          (k : ℝ) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by
        push_cast; field_simp; ring
      have hnn : 0 ≤ (k : ℝ) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by positivity
      linarith
  have h2 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith [key n]

/-- **The free thermal resolvent is Hilbert–Schmidt** in the Hermite basis:
`‖Γ_zhₙ‖ = |z + 2an|⁻¹ ≤ (m(n + 1))⁻¹` with `m = min(|z|/2, a)`. -/
theorem isHS_freeResolvent (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    BasisTrace.IsHS (hermiteBasis ha) (freeResolvent ha hz hz0) := by
  unfold BasisTrace.IsHS
  set m := min (‖z‖ / 2) a with hmdef
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hm : 0 < m := lt_min (by positivity) ha
  have hb : ∀ n : ℕ, ‖freeResolvent ha hz hz0 (hermiteBasis ha n)‖ ^ 2 ≤
      (m⁻¹ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [freeResolvent_hermite, norm_smul, (hermiteBasis ha).orthonormal.1 n, mul_one,
      norm_resCoeff]
    have h1 := frame_den_ge ha hz n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm1 : m ≤ ‖z‖ / 2 := min_le_left _ _
    have hm2 : m ≤ a := min_le_right _ _
    have h2 : m * ((n : ℝ) + 1) ≤ ‖z + 2 * a * n‖ := by nlinarith
    have hpos : 0 < m * ((n : ℝ) + 1) := by positivity
    rw [inv_pow]
    calc (‖z + 2 * a * ↑n‖ ^ 2)⁻¹ ≤ ((m * ((n : ℝ) + 1)) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le h2 2)
      _ = m⁻¹ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  refine Summable.of_nonneg_of_le (fun n => by positivity) hb ?_
  refine Summable.mul_left _ ?_
  exact summable_one_div_succ_sq

/-- **Every resolvent family of `𝒜₁` is the free resolvent** where both are defined. -/
theorem resolvent_eq_freeResolvent (ha : 0 < a) {U : Set ℂ} {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) U Γ) {z : ℂ} (hzU : z ∈ U) (hz : -(a / 8) ≤ z.re)
    (hz0 : z ≠ 0) : Γ z = freeResolvent ha hz hz0 := by
  ext1 g
  have h := HΓ.left z hzU ⟨freeResolvent ha hz hz0 g, freeResolvent_mem_ouDomain ha hz hz0 g⟩
  have e : z • ((⟨freeResolvent ha hz hz0 g, freeResolvent_mem_ouDomain ha hz hz0 g⟩ :
      ouDomain ha) : 𝓗) - ouGenLin ha ⟨freeResolvent ha hz hz0 g,
        freeResolvent_mem_ouDomain ha hz hz0 g⟩ = g := resolvent_right_inverse ha hz hz0 g
  rw [e] at h
  exact h

/-- A resolvent family of `𝒜₁` is Hilbert–Schmidt at every point of its domain with
`Re z ≥ -a/8`, `z ≠ 0`. -/
theorem isHS_thermal_resolvent (ha : 0 < a) {U : Set ℂ} {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) U Γ) {z : ℂ} (hzU : z ∈ U) (hz : -(a / 8) ≤ z.re)
    (hz0 : z ≠ 0) : BasisTrace.IsHS (hermiteBasis ha) (Γ z) := by
  rw [resolvent_eq_freeResolvent ha HΓ hzU hz hz0]
  exact isHS_freeResolvent ha hz hz0

/-! ### The thermal Riesz projection about zero -/

lemma sphere_re_ge {r a : ℝ} (hr : r ≤ a / 8) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    -(a / 8) ≤ z.re := by
  rw [mem_sphere_zero_iff_norm] at hz
  have h1 := Complex.abs_re_le_norm z
  rw [hz] at h1
  linarith [(abs_le.mp h1).1]

lemma circleIntegral_inv_add_nat {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr : r ≤ a / 8) (n : ℕ) :
    (∮ z in C(0, r), (z + 2 * a * n)⁻¹) = if n = 0 then 2 * π * I else 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, mul_zero, add_zero, if_pos rfl]
    exact circleIntegral_inv_center hr0
  · rw [if_neg (by omega)]
    have hout : r < dist (-(2 * a * n : ℂ)) 0 := by
      rw [dist_zero_right, norm_neg]
      have : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
        rw [show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [this]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      nlinarith
    have h := circleIntegral_sub_inv_out hr0.le hout
    simpa only [sub_neg_eq_add] using h

/-- The thermal Riesz projection on a Hermite vector. -/
lemma rieszP_thermal_basis (ha : 0 < a) {U : Set ℂ} {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) U Γ) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ a / 8)
    (hS : sphere (0 : ℂ) r ⊆ U) (hΓc : ContinuousOn Γ (sphere 0 r)) (n : ℕ) :
    rieszP Γ 0 r (hermiteBasis ha n) =
      (if n = 0 then (1 : ℂ) else 0) • (hermiteBasis ha n : 𝓗) := by
  have hint : CircleIntegrable (fun z => (fun _ => (1 : ℂ)) z • Γ z) 0 r :=
    cInt_integrable hr0.le hΓc continuousOn_const
  have hpt : ∀ z ∈ sphere (0 : ℂ) r, (fun _ => (1 : ℂ)) z • Γ z (hermiteBasis ha n) =
      (z + 2 * a * n)⁻¹ • (hermiteBasis ha n : 𝓗) := by
    intro z hz
    rw [one_smul, resolvent_eq_freeResolvent ha HΓ (hS hz) (sphere_re_ge hr hz)
      (ne_zero_of_mem_sphere_zero hr0 hz), freeResolvent_hermite]
    rfl
  have h1 : cInt Γ (fun _ => 1) 0 r (hermiteBasis ha n) =
      ∮ z in C(0, r), (z + 2 * a * n)⁻¹ • (hermiteBasis ha n : 𝓗) := by
    rw [cInt_apply hint]
    exact circleIntegral.integral_congr hr0.le hpt
  have h2 : (∮ z in C(0, r), (z + 2 * a * n)⁻¹ • (hermiteBasis ha n : 𝓗)) =
      (∮ z in C(0, r), (z + 2 * a * n)⁻¹) • (hermiteBasis ha n : 𝓗) :=
    circleIntegral.integral_smul_const _ _ _ _
  have h3 : rieszP Γ 0 r (hermiteBasis ha n) =
      (2 * π * I : ℂ)⁻¹ • cInt Γ (fun _ => 1) 0 r (hermiteBasis ha n) := rfl
  rw [h3, h1, h2, circleIntegral_inv_add_nat ha hr0 hr n, smul_smul]
  split_ifs
  · rw [inv_mul_cancel₀ two_pi_I_ne]
  · rw [mul_zero]

/-- **The thermal Riesz projection on `|z| = r ≤ a/8` is `h₀⟨h₀, ·⟩`**: on the Hermite basis,
`(2πi)⁻¹∮(z + 2an)⁻¹dz` is `1` for `n = 0` and `0` for `n ≥ 1` (the pole `-2an` lies outside). -/
theorem rieszP_thermal_eq (ha : 0 < a) {U : Set ℂ} {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) U Γ) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ a / 8)
    (hS : sphere (0 : ℂ) r ⊆ U) (hΓc : ContinuousOn Γ (sphere 0 r)) :
    rieszP Γ 0 r = InnerProductSpace.rankOne ℂ (hermiteBasis ha 0 : 𝓗) (hermiteBasis ha 0 : 𝓗) := by
  set P₀ : 𝓗 →L[ℂ] 𝓗 :=
    InnerProductSpace.rankOne ℂ (hermiteBasis ha 0 : 𝓗) (hermiteBasis ha 0 : 𝓗) with hP₀
  have hb : ∀ n : ℕ, P₀ (hermiteBasis ha n) =
      (if n = 0 then (1 : ℂ) else 0) • (hermiteBasis ha n : 𝓗) := by
    intro n
    rw [hP₀, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp (hermiteBasis ha).orthonormal 0 n]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_smul, zero_smul]
  have hd : Dense ((Submodule.span ℂ (Set.range (hermiteBasis ha)) : Submodule ℂ 𝓗) :
      Set 𝓗) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (hermiteBasis ha).dense_span
  refine ContinuousLinearMap.ext_on (s := Set.range (hermiteBasis ha)) hd ?_
  rintro x ⟨n, rfl⟩
  rw [rieszP_thermal_basis ha HΓ hr0 hr hS hΓc n, hb n]

/-- The range of `x⟨x, ·⟩` for `x ≠ 0` is one-dimensional. -/
theorem finrank_range_rankOne_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : x ≠ 0) :
    Module.finrank ℂ (LinearMap.range ((InnerProductSpace.rankOne ℂ x x : H →L[ℂ] H) :
      H →ₗ[ℂ] H)) = 1 := by
  have hrange : LinearMap.range ((InnerProductSpace.rankOne ℂ x x : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      ℂ ∙ x := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨⟪x, w⟫_ℂ, by simp⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
      refine ⟨(⟪x, x⟫_ℂ)⁻¹ • x, ?_⟩
      rw [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
        inv_mul_cancel₀ hxx, one_smul]
  rw [hrange, finrank_span_singleton hx]

/-- **`n_A = 1`**: the thermal Riesz projection on `|z| = r ≤ a/8` has rank one. -/
theorem finrank_rieszP_thermal (ha : 0 < a) {U : Set ℂ} {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) U Γ) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ a / 8)
    (hS : sphere (0 : ℂ) r ⊆ U) (hΓc : ContinuousOn Γ (sphere 0 r)) :
    Module.finrank ℂ (LinearMap.range (rieszP Γ 0 r : 𝓗 →ₗ[ℂ] 𝓗)) = 1 := by
  rw [rieszP_thermal_eq ha HΓ hr0 hr hS hΓc]
  exact finrank_range_rankOne_self ((hermiteBasis ha).orthonormal.ne_zero 0)

/-! ### The model at the threshold -/

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The model identity** (proof of `pocketv4:two`, the rank-one model): if `e` is a two-sided
fixed vector of `S₀` in the sense `⟨e, S₀y⟩ = ⟨e, y⟩`, `⟨e, u⟩ ≠ 0`, `c ≠ 0` and
`(I - S₀ - c u⟨v, ·⟩)x = u`, then `⟨v, x⟩ = -1/c`. -/
theorem model_inner_eq (S₀ : H →L[ℂ] H) {e u v x : H} {c : ℂ}
    (he : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (heu : ⟪e, u⟫_ℂ ≠ 0) (hc : c ≠ 0)
    (hx : x - S₀ x - c • InnerProductSpace.rankOne ℂ u v x = u) : ⟪v, x⟫_ℂ = -c⁻¹ := by
  have h := congrArg (fun y => ⟪e, y⟫_ℂ) hx
  simp only [inner_sub_right, inner_smul_right, InnerProductSpace.rankOne_apply, he,
    sub_self, zero_sub] at h
  have h2 : c * ⟪v, x⟫_ℂ = -1 := by
    have h3 : -(c * (⟪v, x⟫_ℂ * ⟪e, u⟫_ℂ)) = ⟪e, u⟫_ℂ := h
    have h4 : (c * ⟪v, x⟫_ℂ + 1) * ⟪e, u⟫_ℂ = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linear_combination h5
    · exact absurd h5 heu
  field_simp
  linear_combination h2

/-- **The model inverse on `u`**: with `F = I - S₀ - c u⟨v, ·⟩` invertible,
`⟨v, F⁻¹u⟩ = -1/c`. -/
theorem model_inverse_inner [CompleteSpace H] (S₀ : H →L[ℂ] H) {e u v : H} {c : ℂ}
    (he : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (heu : ⟪e, u⟫_ℂ ≠ 0) (hc : c ≠ 0)
    (hF : IsUnit (1 - S₀ - c • InnerProductSpace.rankOne ℂ u v)) :
    ⟪v, Ring.inverse (1 - S₀ - c • InnerProductSpace.rankOne ℂ u v) u⟫_ℂ = -c⁻¹ := by
  refine model_inner_eq S₀ he heu hc ?_
  have h := congrArg (fun T : H →L[ℂ] H => T u) (Ring.mul_inverse_cancel _ hF)
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] using h

end Model

/-! ### Zero winding in a disc that excludes the origin -/

/-- **A holomorphic loop inside a disc that excludes zero does not wind**: if
`‖f(z) - w‖ < ‖w‖` on the circle, then `∮ f'/f = 0`. -/
theorem integral_logDeriv_near_const {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsU : sphere c R ⊆ U) (hf : DifferentiableOn ℂ f U) {w : ℂ}
    (hw : ∀ z ∈ sphere c R, ‖f z - w‖ < ‖w‖) : (∮ z in C(c, R), deriv f z / f z) = 0 := by
  have h := rouche_logDeriv hR hU hsU hf (differentiableOn_const w) (g := fun _ => w) hw
  rw [h]
  simp [circleIntegral]

end ThermoBlowup
