/-
# The hot half-line along curves of parameters, IV: the derivative candidates

Step 5 of the proof of Lemma `hotv3:construction` differentiates the fuel and temperature
fixed-point equations:

> `(ρ_j)' = kρ_j + g_j`, `ρ_j(x) = -∫_x^∞ e^{-∫_x^t k}g_j`, `k = 2ρ + h`; differentiating the
> temperature fixed-point equation and using `‖D_ω𝒯‖ ≤ 1/2` gives `‖ω_j‖_* ≤ CZb_*`.

Here the differentiated system is solved directly (`hot_cand_exists`): for a trial `τ̇` (stored as
`T = x₀²τ̇ ∈ BCF([0, ∞))`), `ρ̇` is the bounded solution of the linearized Riccati equation, and
the new `τ̇` is the bounded solution of the linearized temperature equation. This affine map is
a contraction with constant `(C_r/a₀)(1 + C_E/(νk₁Λ)) ≤ 1/2`, and its fixed point is the pair of
derivative candidates `HotCand` with the bounds `|ρ̇| ≤ C_ρ̇/x₀`, `|τ̇| ≤ C_τ̇/x₀²`.
-/
import ThermoBlowup.HotC1Rem
import Mathlib.Topology.MetricSpace.Contracting

open Real Set Filter Topology MeasureTheory BoundedContinuousFunction

namespace ThermoBlowup

/-- **Existence of the bounded solution** of `σ' = kσ + g` on `[0, ∞)`, for `k ≥ c > 0`,
with the kernel bound `|σ(y)| ≤ G(y)` whenever `|g| ≤ G(y)k` on `[y, ∞)`. -/
lemma exists_bdd_sol_Ici {k g G : ℝ → ℝ} (hk : ContinuousOn k (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {c : ℝ} (hc : 0 < c) (hkc : ∀ t ≥ (0 : ℝ), c ≤ k t)
    (hgG : ∀ y ≥ (0 : ℝ), ∀ t ≥ y, |g t| ≤ G y * k t) :
    ∃ σ : ℝ → ℝ, (∀ y ≥ (0 : ℝ), HasDerivAt σ (k y * σ y + g y) y) ∧
      ∀ y ≥ (0 : ℝ), |σ y| ≤ G y := by
  have hm : Continuous fun y : ℝ => max y 0 := continuous_id.max continuous_const
  have hmI : ∀ y : ℝ, max y 0 ∈ Ici (0 : ℝ) := fun y => le_max_right y 0
  have hk' : Continuous fun y => k (max y 0) := hk.comp_continuous hm hmI
  have hg' : Continuous fun y => -g (max y 0) := (hg.comp_continuous hm hmI).neg
  have hB : BackKernel 0 (fun x => ∫ t in (0 : ℝ)..x, k (max t 0)) (fun y => k (max y 0)) :=
    backKernel_of_integral hk' hc (fun x hx => by rw [max_eq_left hx]; exact hkc x hx)
  have hb : ∀ y ≥ (0 : ℝ), ∀ t ≥ y, |-g (max t 0)| ≤ G y * k (max t 0) := by
    intro y hy t ht
    rw [max_eq_left (hy.trans ht), abs_neg]
    exact hgG y hy t ht
  have hint := hB.integrableOn_back hg'.continuousOn (hb 0 le_rfl) le_rfl
  refine ⟨back (fun x => ∫ t in (0 : ℝ)..x, k (max t 0)) (fun y => -g (max y 0)),
    fun y hy => ?_, fun y hy => hB.abs_back_le hy (hb y hy)⟩
  have h := hB.hasDerivAt_back hg' hint y
  rw [max_eq_left hy] at h
  exact h.congr_deriv (by ring)

/-! ### Trial temperature slopes -/

/-- The trial slope `τ̇(y) = T(max(y, 0))/(R₀ + max(y, 0))²` of `T ∈ BCF([0, ∞))`. -/
noncomputable def candSl (R₀ : ℝ) (T : Ici (0 : ℝ) →ᵇ ℝ) (y : ℝ) : ℝ :=
  T ⟨max y 0, le_max_right y 0⟩ / (R₀ + max y 0) ^ 2

lemma candSl_of_nonneg {R₀ : ℝ} (T : Ici (0 : ℝ) →ᵇ ℝ) {y : ℝ} (hy : 0 ≤ y) :
    candSl R₀ T y = T ⟨y, hy⟩ / (R₀ + y) ^ 2 := by
  unfold candSl
  have : (⟨max y 0, le_max_right y 0⟩ : Ici (0 : ℝ)) = ⟨y, hy⟩ := Subtype.ext (max_eq_left hy)
  rw [this, max_eq_left hy]

lemma continuous_candSl {R₀ : ℝ} (hR₀ : 0 < R₀) (T : Ici (0 : ℝ) →ᵇ ℝ) :
    Continuous (candSl R₀ T) := by
  unfold candSl
  have h1 : Continuous fun y : ℝ => (⟨max y 0, le_max_right y 0⟩ : Ici (0 : ℝ)) :=
    (continuous_id.max continuous_const).subtype_mk _
  refine (T.continuous.comp h1).div
    ((continuous_const.add (continuous_id.max continuous_const)).pow 2) fun y => ?_
  have : 0 < R₀ + max y 0 := by have := le_max_right y 0; linarith
  positivity

lemma abs_candSl_le {R₀ : ℝ} (hR₀ : 0 < R₀) (T : Ici (0 : ℝ) →ᵇ ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |candSl R₀ T y| ≤ ‖T‖ / (R₀ + y) ^ 2 := by
  rw [candSl_of_nonneg T hy, abs_div, abs_of_pos (by positivity : 0 < (R₀ + y) ^ 2)]
  exact div_le_div_of_nonneg_right (T.norm_coe_le_norm _) (by positivity)

lemma abs_candSl_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) (T₁ T₂ : Ici (0 : ℝ) →ᵇ ℝ) {y : ℝ}
    (hy : 0 ≤ y) : |candSl R₀ T₁ y - candSl R₀ T₂ y| ≤ dist T₁ T₂ / (R₀ + y) ^ 2 := by
  rw [candSl_of_nonneg T₁ hy, candSl_of_nonneg T₂ hy, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < (R₀ + y) ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist _

/-- `|∫₀^y τ̇| ≤ ‖T‖`. -/
lemma abs_integral_candSl_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (T : Ici (0 : ℝ) →ᵇ ℝ) {y : ℝ}
    (hy : 0 ≤ y) : |∫ u in (0 : ℝ)..y, candSl R₀ T u| ≤ ‖T‖ := by
  have hR₀0 : 0 < R₀ := by linarith
  refine (abs_integral_le_inv_sq_shift hR₀0 hy (norm_nonneg T) (fun u hu => ?_)).trans
    (div_le_self (norm_nonneg T) hR₀)
  exact abs_candSl_le hR₀0 T hu.1

/-- `|∫₀^y (τ̇₁ - τ̇₂)| ≤ dist T₁ T₂`. -/
lemma abs_integral_candSl_sub_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (T₁ T₂ : Ici (0 : ℝ) →ᵇ ℝ) {y : ℝ}
    (hy : 0 ≤ y) :
    |(∫ u in (0 : ℝ)..y, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..y, candSl R₀ T₂ u| ≤ dist T₁ T₂ := by
  have hR₀0 : 0 < R₀ := by linarith
  rw [← intervalIntegral.integral_sub ((continuous_candSl hR₀0 T₁).intervalIntegrable 0 y)
    ((continuous_candSl hR₀0 T₂).intervalIntegrable 0 y)]
  refine (abs_integral_le_inv_sq_shift hR₀0 hy dist_nonneg (fun u hu => ?_)).trans
    (div_le_self dist_nonneg hR₀)
  exact abs_candSl_sub_le hR₀0 T₁ T₂ hu.1

/-- Splitting a forcing between the two kernel lower bounds:
`A + B/x_t² ≤ (A/k₂ + B/k₁)/x_y · k` when `k ≥ k₁/x_t`, `k ≥ k₂x_t`, `x_y ≤ x_t`. -/
lemma kernel_split {k R₀ y t k₁ k₂ A B : ℝ} (hx : 0 < R₀ + y) (hyt : y ≤ t)
    (hk1 : k₁ / (R₀ + t) ≤ k) (hk2 : k₂ * (R₀ + t) ≤ k) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : A + B / (R₀ + t) ^ 2 ≤ (A / k₂ + B / k₁) / (R₀ + y) * k := by
  have hxt : 0 < R₀ + t := by linarith
  have h1 : A ≤ A / k₂ / (R₀ + y) * (k₂ * (R₀ + t)) := by
    have e : A / k₂ / (R₀ + y) * (k₂ * (R₀ + t)) = A * ((R₀ + t) / (R₀ + y)) := by
      field_simp
    rw [e]
    exact le_mul_of_one_le_right hA (by rw [le_div_iff₀ hx]; linarith)
  have h2 : B / (R₀ + t) ^ 2 ≤ B / k₁ / (R₀ + y) * (k₁ / (R₀ + t)) := by
    have e : B / k₁ / (R₀ + y) * (k₁ / (R₀ + t)) = B / ((R₀ + y) * (R₀ + t)) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left hB (by positivity)
    nlinarith
  have h3 : A / k₂ / (R₀ + y) * (k₂ * (R₀ + t)) ≤ A / k₂ / (R₀ + y) * k :=
    mul_le_mul_of_nonneg_left hk2 (by positivity)
  have h4 : B / k₁ / (R₀ + y) * (k₁ / (R₀ + t)) ≤ B / k₁ / (R₀ + y) * k :=
    mul_le_mul_of_nonneg_left hk1 (by positivity)
  have e : (A / k₂ + B / k₁) / (R₀ + y) * k = A / k₂ / (R₀ + y) * k + B / k₁ / (R₀ + y) * k := by
    ring
  linarith

/-- The constant `C_ρ̇⁰ = (|ȧ| + a₀|Ṙ|)C_ρ/(νk₂) + C_E C_W/(νk₁) + |μ̇|/(νk₂)`. -/
noncomputable def candCρ0 (ν a₀ k₁ k₂ Cρ CE CW aD RD μD : ℝ) : ℝ :=
  (|aD| + a₀ * |RD|) * Cρ / (ν * k₂) + CE * CW / (ν * k₁) + |μD| / (ν * k₂)

/-- The constant `C_τ̇ = (2/a₀)[(|ȧ| + a₀|Ṙ|)δ_τ + C_r(C_W + |l̇| + C_ρ̇⁰/Λ)]`. -/
noncomputable def candCτ (ν a₀ k₁ k₂ Cρ δτ CE Cr Λ CW aD RD μD lD : ℝ) : ℝ :=
  2 / a₀ * ((|aD| + a₀ * |RD|) * δτ +
    Cr * (CW + |lD| + candCρ0 ν a₀ k₁ k₂ Cρ CE CW aD RD μD / Λ))

set_option maxHeartbeats 8000000 in
/-- **The derivative candidates exist** (Step 5 of `hotv3:construction`): the linearized fuel and
temperature equations at a solution `(ρ₀, τ₀)` have a bounded solution `(ρ̇, τ̇)` with
`|ρ̇| ≤ (C_ρ̇⁰ + C_E C_τ̇/(νk₁))/x₀` and `|τ̇| ≤ C_τ̇/x₀²`, when
`(C_r/a₀)(1 + C_E/(νk₁Λ)) ≤ 1/2`. -/
theorem hot_cand_exists {ν L a₀ R₀ μ₀ l₀ : ℝ} {W₀ ρ₀ τ₀ : ℝ → ℝ}
    (hT : HotTwo ν L a₀ a₀ R₀ R₀ μ₀ μ₀ l₀ l₀ W₀ W₀ ρ₀ ρ₀ τ₀ τ₀)
    {aD RD μD lD CW : ℝ} {WD : ℝ → ℝ} (hWD : ContinuousOn WD (Ici 0))
    (hWDb : ∀ y ≥ (0 : ℝ), |WD y| ≤ CW)
    {k₁ k₂ Cρ δτ CE Cr Λ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hΛ : 0 < Λ) (hCE : 0 ≤ CE)
    (hCr : 0 ≤ Cr) (hδτ : 0 ≤ δτ) (hCρ : 0 ≤ Cρ)
    (hK : ∀ y ≥ (0 : ℝ), k₁ / (R₀ + y) ≤ 2 * ρ₀ y + a₀ * (R₀ + y) / ν ∧
      k₂ * (R₀ + y) ≤ 2 * ρ₀ y + a₀ * (R₀ + y) / ν)
    (hρb : ∀ y ≥ (0 : ℝ), |ρ₀ y| ≤ Cρ / (R₀ + y))
    (hτb : ∀ y ≥ (0 : ℝ), |τ₀ y| ≤ δτ / (R₀ + y) ^ 2)
    (hEb : ∀ y ≥ (0 : ℝ), exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) ≤ CE / (R₀ + y) ^ 2)
    (hrb : ∀ y ≥ (0 : ℝ),
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y))
    (hκ : Cr / a₀ * (1 + CE / (ν * k₁ * Λ)) ≤ 1 / 2) :
    ∃ ρD τD : ℝ → ℝ, HotCand ν L a₀ R₀ μ₀ l₀ aD RD μD lD W₀ WD ρ₀ τ₀ ρD τD ∧
      (∀ y ≥ (0 : ℝ), |ρD y| ≤ (candCρ0 ν a₀ k₁ k₂ Cρ CE CW aD RD μD +
        CE * candCτ ν a₀ k₁ k₂ Cρ δτ CE Cr Λ CW aD RD μD lD / (ν * k₁)) / (R₀ + y)) ∧
      ∀ y ≥ (0 : ℝ), |τD y| ≤ candCτ ν a₀ k₁ k₂ Cρ δτ CE Cr Λ CW aD RD μD lD / (R₀ + y) ^ 2 := by
  have hν := hT.hν
  have hL := hT.hL
  have ha₀ := hT.ha₀
  have hR₀ := hT.hR₀
  have hR₀0 : 0 < R₀ := by linarith
  have hCW : 0 ≤ CW := le_trans (abs_nonneg _) (hWDb 0 le_rfl)
  have hcX₀ : ContinuousOn (fun y => W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) (Ici 0) :=
    HotTwo.cEx hT.hW₀ hT.cτ₀
  have hcI₀ := continuousOn_primitive_Ici hT.cρ₀
  have hcr₀ : ContinuousOn (fun y => L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) *
      exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u)) (Ici 0) :=
    (continuousOn_const.mul hcX₀.rexp).mul (continuousOn_const.sub hcI₀).rexp
  have hckρ : ContinuousOn (fun y => 2 * ρ₀ y + a₀ * (R₀ + y) / ν) (Ici 0) :=
    (continuousOn_const.mul hT.cρ₀).add
      (by fun_prop : Continuous fun y : ℝ => a₀ * (R₀ + y) / ν).continuousOn
  have hkρc : ∀ t ≥ (0 : ℝ), k₂ ≤ 2 * ρ₀ t + a₀ * (R₀ + t) / ν := fun t ht =>
    le_trans (le_mul_of_one_le_right hk₂.le (by linarith)) (hK t ht).2
  set C0 := candCρ0 ν a₀ k₁ k₂ Cρ CE CW aD RD μD with hC0
  have hC00 : 0 ≤ C0 := by rw [hC0]; unfold candCρ0; positivity
  have hJc : ∀ T : Ici (0 : ℝ) →ᵇ ℝ, Continuous fun y => ∫ u in (0 : ℝ)..y, candSl R₀ T u :=
    fun T => continuous_iff_continuousAt.mpr fun y =>
      ((continuous_candSl hR₀0 T).integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
  -- (i) the fuel candidate of a trial
  have hexρ : ∀ T : Ici (0 : ℝ) →ᵇ ℝ, ∃ σ : ℝ → ℝ,
      (∀ y ≥ (0 : ℝ), HasDerivAt σ ((2 * ρ₀ y + a₀ * (R₀ + y) / ν) * σ y +
        ((aD * (R₀ + y) + a₀ * RD) / ν * ρ₀ y -
          (exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) *
            (WD y + ∫ u in (0 : ℝ)..y, candSl R₀ T u) - μD) / ν)) y) ∧
      ∀ y ≥ (0 : ℝ), |σ y| ≤ (C0 + CE * ‖T‖ / (ν * k₁)) / (R₀ + y) := by
    intro T
    refine exists_bdd_sol_Ici hckρ ?_ hk₂ hkρc ?_
    · exact ((by fun_prop : Continuous fun y : ℝ => (aD * (R₀ + y) + a₀ * RD) / ν).continuousOn.mul
        hT.cρ₀).sub (((hcX₀.rexp.mul (hWD.add (hJc T).continuousOn)).sub
          continuousOn_const).div_const ν)
    · intro y hy t ht
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have hx : 0 < R₀ + y := by linarith
      have hxt1 : 1 ≤ R₀ + t := by linarith
      have hxt : 0 < R₀ + t := by linarith
      have h1 : |(aD * (R₀ + t) + a₀ * RD) / ν * ρ₀ t| ≤ (|aD| + a₀ * |RD|) * Cρ / ν := by
        rw [abs_mul, abs_div, abs_of_pos hν]
        have h2 : |aD * (R₀ + t) + a₀ * RD| ≤ (|aD| + a₀ * |RD|) * (R₀ + t) := by
          have h3 := abs_add_le (aD * (R₀ + t)) (a₀ * RD)
          rw [abs_mul, abs_mul, abs_of_pos hxt, abs_of_pos ha₀] at h3
          have h4 : a₀ * |RD| ≤ a₀ * |RD| * (R₀ + t) :=
            le_mul_of_one_le_right (by positivity) hxt1
          nlinarith
        calc |aD * (R₀ + t) + a₀ * RD| / ν * |ρ₀ t| ≤
              (|aD| + a₀ * |RD|) * (R₀ + t) / ν * (Cρ / (R₀ + t)) :=
            mul_le_mul (div_le_div_of_nonneg_right h2 hν.le) (hρb t ht0) (abs_nonneg _)
              (by positivity)
          _ = (|aD| + a₀ * |RD|) * Cρ / ν := by field_simp
      have h2 : |(exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          (WD t + ∫ u in (0 : ℝ)..t, candSl R₀ T u) - μD) / ν| ≤
          (CE * (CW + ‖T‖) / ν) / (R₀ + t) ^ 2 + |μD| / ν := by
        rw [abs_div, abs_of_pos hν]
        have h3 := abs_sub (exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          (WD t + ∫ u in (0 : ℝ)..t, candSl R₀ T u)) μD
        have h4 : |WD t + ∫ u in (0 : ℝ)..t, candSl R₀ T u| ≤ CW + ‖T‖ := by
          have := abs_add_le (WD t) (∫ u in (0 : ℝ)..t, candSl R₀ T u)
          linarith [hWDb t ht0, abs_integral_candSl_le hR₀ T ht0]
        have h5 : |exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
            (WD t + ∫ u in (0 : ℝ)..t, candSl R₀ T u)| ≤ CE / (R₀ + t) ^ 2 * (CW + ‖T‖) := by
          rw [abs_mul, abs_of_pos (exp_pos _)]
          exact mul_le_mul (hEb t ht0) h4 (abs_nonneg _) (by positivity)
        have e : (CE * (CW + ‖T‖) / ν) / (R₀ + t) ^ 2 + |μD| / ν =
            (CE / (R₀ + t) ^ 2 * (CW + ‖T‖) + |μD|) / ν := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) hν.le
      have h3 := abs_sub ((aD * (R₀ + t) + a₀ * RD) / ν * ρ₀ t)
        ((exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          (WD t + ∫ u in (0 : ℝ)..t, candSl R₀ T u) - μD) / ν)
      have h4 := kernel_split (k := 2 * ρ₀ t + a₀ * (R₀ + t) / ν)
        (A := (|aD| + a₀ * |RD|) * Cρ / ν + |μD| / ν) (B := CE * (CW + ‖T‖) / ν) hx ht
        (hK t ht0).1 (hK t ht0).2 hk₁ hk₂ (by positivity) (by positivity)
      have e : ((|aD| + a₀ * |RD|) * Cρ / ν + |μD| / ν) / k₂ + CE * (CW + ‖T‖) / ν / k₁ =
          C0 + CE * ‖T‖ / (ν * k₁) := by
        rw [hC0]; unfold candCρ0; field_simp; ring
      rw [e] at h4
      linarith
  choose ρDf hρ1 hρ2 using hexρ
  have hcρDf : ∀ T, ContinuousOn (ρDf T) (Ici 0) := fun T => continuousOn_of_hasDerivAt_Ici (hρ1 T)
  -- (ii) the temperature candidate of a trial
  have hexτ : ∀ T : Ici (0 : ℝ) →ᵇ ℝ, ∃ σ : ℝ → ℝ,
      (∀ y ≥ (0 : ℝ), HasDerivAt σ (a₀ * (R₀ + y) * σ y +
        ((aD * (R₀ + y) + a₀ * RD) * τ₀ y -
          L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
            (WD y + (∫ u in (0 : ℝ)..y, candSl R₀ T u) + lD - ∫ u in (0 : ℝ)..y, ρDf T u))) y) ∧
      ∀ y ≥ (0 : ℝ), |σ y| ≤ ((|aD| + a₀ * |RD|) * δτ +
        Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ)) / (a₀ * (R₀ + y) ^ 2) := by
    intro T
    refine exists_bdd_sol_Ici (by fun_prop : Continuous fun y : ℝ => a₀ * (R₀ + y)).continuousOn
      ?_ ha₀ (fun t ht => le_mul_of_one_le_right ha₀.le (by linarith)) ?_
    · exact ((by fun_prop : Continuous fun y : ℝ => aD * (R₀ + y) + a₀ * RD).continuousOn.mul
        hT.cτ₀).sub (hcr₀.mul (((hWD.add (hJc T).continuousOn).add continuousOn_const).sub
          (continuousOn_primitive_Ici (hcρDf T))))
    · intro y hy t ht
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have hx : 0 < R₀ + y := by linarith
      have hxt1 : 1 ≤ R₀ + t := by linarith
      have hxt : 0 < R₀ + t := by linarith
      have hlog : 0 ≤ log ((R₀ + t) / R₀) := log_nonneg (by rw [le_div_iff₀ hR₀0]; linarith)
      set Bτ := (|aD| + a₀ * |RD|) * δτ +
        Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) with hBτ
      have hBτ0 : 0 ≤ Bτ := by rw [hBτ]; positivity
      have h1 : |(aD * (R₀ + t) + a₀ * RD) * τ₀ t| ≤ (|aD| + a₀ * |RD|) * δτ / (R₀ + t) := by
        rw [abs_mul]
        have h2 : |aD * (R₀ + t) + a₀ * RD| ≤ (|aD| + a₀ * |RD|) * (R₀ + t) := by
          have h3 := abs_add_le (aD * (R₀ + t)) (a₀ * RD)
          rw [abs_mul, abs_mul, abs_of_pos hxt, abs_of_pos ha₀] at h3
          have h4 : a₀ * |RD| ≤ a₀ * |RD| * (R₀ + t) :=
            le_mul_of_one_le_right (by positivity) hxt1
          nlinarith
        calc |aD * (R₀ + t) + a₀ * RD| * |τ₀ t| ≤
              (|aD| + a₀ * |RD|) * (R₀ + t) * (δτ / (R₀ + t) ^ 2) :=
            mul_le_mul h2 (hτb t ht0) (abs_nonneg _) (by positivity)
          _ = (|aD| + a₀ * |RD|) * δτ / (R₀ + t) := by field_simp
      have hIρ : |∫ u in (0 : ℝ)..t, ρDf T u| ≤ (C0 + CE * ‖T‖ / (ν * k₁)) * log ((R₀ + t) / R₀) :=
        abs_integral_le_inv_shift hR₀0 ht0 (fun u hu => hρ2 T u hu.1)
      have h2 : |L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
          (WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u) + lD - ∫ u in (0 : ℝ)..t, ρDf T u)| ≤
          Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) / (R₀ + t) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u))]
        have h3 : |WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u) + lD - ∫ u in (0 : ℝ)..t, ρDf T u| ≤
            (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) *
              (1 + Λ * log ((R₀ + t) / R₀)) := by
          have h4 := abs_sub (WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u) + lD)
            (∫ u in (0 : ℝ)..t, ρDf T u)
          have h5 := abs_add_le (WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u)) lD
          have h6 := abs_add_le (WD t) (∫ u in (0 : ℝ)..t, candSl R₀ T u)
          have h7 := hWDb t ht0
          have h8 := abs_integral_candSl_le hR₀ T ht0
          have h9 : (C0 + CE * ‖T‖ / (ν * k₁)) * log ((R₀ + t) / R₀) ≤
              (C0 + CE * ‖T‖ / (ν * k₁)) / Λ * (1 + Λ * log ((R₀ + t) / R₀)) := by
            have e : (C0 + CE * ‖T‖ / (ν * k₁)) / Λ * (1 + Λ * log ((R₀ + t) / R₀)) =
                (C0 + CE * ‖T‖ / (ν * k₁)) / Λ +
                  (C0 + CE * ‖T‖ / (ν * k₁)) * log ((R₀ + t) / R₀) := by field_simp
            rw [e]; have : 0 ≤ (C0 + CE * ‖T‖ / (ν * k₁)) / Λ := by positivity
            linarith
          have h10 : CW + ‖T‖ + |lD| ≤ (CW + ‖T‖ + |lD|) * (1 + Λ * log ((R₀ + t) / R₀)) :=
            le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hΛ.le hlog])
          have e : (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) *
              (1 + Λ * log ((R₀ + t) / R₀)) =
              (CW + ‖T‖ + |lD|) * (1 + Λ * log ((R₀ + t) / R₀)) +
                (C0 + CE * ‖T‖ / (ν * k₁)) / Λ * (1 + Λ * log ((R₀ + t) / R₀)) := by ring
          linarith
        calc L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
              |WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u) + lD - ∫ u in (0 : ℝ)..t, ρDf T u| ≤
            L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
              ((CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) *
                (1 + Λ * log ((R₀ + t) / R₀))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
                (1 + Λ * log ((R₀ + t) / R₀)) *
                (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) := by ring
          _ ≤ Cr / (R₀ + t) * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) :=
            mul_le_mul_of_nonneg_right (hrb t ht0) (by positivity)
          _ = Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) / (R₀ + t) := by ring
      have h3 := abs_sub ((aD * (R₀ + t) + a₀ * RD) * τ₀ t)
        (L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
          (WD t + (∫ u in (0 : ℝ)..t, candSl R₀ T u) + lD - ∫ u in (0 : ℝ)..t, ρDf T u))
      have h4 : Bτ / (R₀ + t) ≤ Bτ / (a₀ * (R₀ + y) ^ 2) * (a₀ * (R₀ + t)) := by
        have e : Bτ / (a₀ * (R₀ + y) ^ 2) * (a₀ * (R₀ + t)) = Bτ * (R₀ + t) / (R₀ + y) ^ 2 := by
          field_simp
        rw [e, div_le_div_iff₀ hxt (by positivity)]
        have h5 : (R₀ + y) ^ 2 ≤ (R₀ + t) * (R₀ + t) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h5 hBτ0]
      have e : (|aD| + a₀ * |RD|) * δτ / (R₀ + t) +
          Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ) / (R₀ + t) = Bτ / (R₀ + t) := by
        rw [hBτ]; ring
      linarith
  choose τf hτ1 hτ2 using hexτ
  have hcτf : ∀ T, ContinuousOn (τf T) (Ici 0) := fun T => continuousOn_of_hasDerivAt_Ici (hτ1 T)
  -- (iii) the affine map `T ↦ x₀²τ̇(T)`
  have hΦb : ∀ (T : Ici (0 : ℝ) →ᵇ ℝ) (y : Ici (0 : ℝ)), ‖(R₀ + (y : ℝ)) ^ 2 * τf T y‖ ≤
      ((|aD| + a₀ * |RD|) * δτ + Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ)) / a₀ := by
    intro T y
    have hy : (0 : ℝ) ≤ y := Set.mem_Ici.mp y.2
    have hx : 0 < R₀ + (y : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (R₀ + (y : ℝ)) ^ 2)]
    calc (R₀ + (y : ℝ)) ^ 2 * |τf T y| ≤ (R₀ + (y : ℝ)) ^ 2 * (((|aD| + a₀ * |RD|) * δτ +
          Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ)) / (a₀ * (R₀ + (y : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hτ2 T y hy) (by positivity)
      _ = ((|aD| + a₀ * |RD|) * δτ +
          Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ)) / a₀ := by field_simp
  have hΦc : ∀ T : Ici (0 : ℝ) →ᵇ ℝ, Continuous fun y : Ici (0 : ℝ) => (R₀ + (y : ℝ)) ^ 2 * τf T y :=
    fun T => ((continuous_const.add continuous_subtype_val).pow 2).mul
      ((hcτf T).comp_continuous continuous_subtype_val (fun y => y.2))
  let Φ : (Ici (0 : ℝ) →ᵇ ℝ) → (Ici (0 : ℝ) →ᵇ ℝ) := fun T =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => (R₀ + (y : ℝ)) ^ 2 * τf T y) (hΦc T) _ (hΦb T)
  have hΦ : ∀ (T : Ici (0 : ℝ) →ᵇ ℝ) (y : Ici (0 : ℝ)), Φ T y = (R₀ + (y : ℝ)) ^ 2 * τf T y :=
    fun _ _ => rfl
  have hlip : ∀ T₁ T₂ : Ici (0 : ℝ) →ᵇ ℝ, dist (Φ T₁) (Φ T₂) ≤ 2⁻¹ * dist T₁ T₂ := by
    intro T₁ T₂
    have hd0 : 0 ≤ dist T₁ T₂ := dist_nonneg
    -- the fuel difference
    have hρd : ∀ y ≥ (0 : ℝ), |ρDf T₁ y - ρDf T₂ y| ≤ CE * dist T₁ T₂ / (ν * k₁) / (R₀ + y) := by
      intro y hy
      have hx : 0 < R₀ + y := by linarith
      refine bdd_sol_le' (k := fun t => 2 * ρ₀ t + a₀ * (R₀ + t) / ν)
        (F := fun t => -(exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          ((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u)) / ν)
        (e := fun t => ρDf T₁ t - ρDf T₂ t) (c := k₂)
        (B := (C0 + CE * ‖T₁‖ / (ν * k₁)) / R₀ + (C0 + CE * ‖T₂‖ / (ν * k₁)) / R₀)
        (hckρ.mono (Ici_subset_Ici.mpr hy)) hk₂ (fun t ht => hkρc t (hy.trans ht)) ?_ ?_ ?_ ?_
      · exact ((hcX₀.rexp.mul ((hJc T₁).sub (hJc T₂)).continuousOn).neg.div_const ν).mono
          (Ici_subset_Ici.mpr hy)
      · intro t ht
        exact ((hρ1 T₁ t (hy.trans ht)).sub (hρ1 T₂ t (hy.trans ht))).congr_deriv (by ring)
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt : R₀ ≤ R₀ + t := by linarith
        have h1 := hρ2 T₁ t ht0
        have h2 := hρ2 T₂ t ht0
        have h3 : (C0 + CE * ‖T₁‖ / (ν * k₁)) / (R₀ + t) ≤ (C0 + CE * ‖T₁‖ / (ν * k₁)) / R₀ :=
          div_le_div_of_nonneg_left (by positivity) hR₀0 hxt
        have h4 : (C0 + CE * ‖T₂‖ / (ν * k₁)) / (R₀ + t) ≤ (C0 + CE * ‖T₂‖ / (ν * k₁)) / R₀ :=
          div_le_div_of_nonneg_left (by positivity) hR₀0 hxt
        have := abs_sub (ρDf T₁ t) (ρDf T₂ t)
        linarith
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have h1 : |-(exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
            ((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u)) / ν| ≤
            CE * dist T₁ T₂ / ν / (R₀ + t) ^ 2 := by
          rw [abs_div, abs_neg, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hν]
          have h2 := mul_le_mul (hEb t ht0) (abs_integral_candSl_sub_le hR₀ T₁ T₂ ht0)
            (abs_nonneg _) (by positivity)
          have e : CE * dist T₁ T₂ / ν / (R₀ + t) ^ 2 = CE / (R₀ + t) ^ 2 * dist T₁ T₂ / ν := by
            ring
          rw [e]
          exact div_le_div_of_nonneg_right h2 hν.le
        have h2 := kernel_split (k := 2 * ρ₀ t + a₀ * (R₀ + t) / ν) (A := 0)
          (B := CE * dist T₁ T₂ / ν) hx ht (hK t ht0).1 (hK t ht0).2 hk₁ hk₂ le_rfl (by positivity)
        have e : (0 / k₂ + CE * dist T₁ T₂ / ν / k₁) = CE * dist T₁ T₂ / (ν * k₁) := by
          field_simp; ring
        rw [e, zero_add] at h2
        linarith
    -- the temperature difference
    have hτd : ∀ y ≥ (0 : ℝ), |τf T₁ y - τf T₂ y| ≤
        Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (a₀ * (R₀ + y) ^ 2) := by
      intro y hy
      have hx : 0 < R₀ + y := by linarith
      have hcI : ∀ T, ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, ρDf T u) (Ici 0) :=
        fun T => continuousOn_primitive_Ici (hcρDf T)
      refine bdd_sol_le' (k := fun t => a₀ * (R₀ + t))
        (F := fun t => -(L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
          (((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u) -
            ((∫ u in (0 : ℝ)..t, ρDf T₁ u) - ∫ u in (0 : ℝ)..t, ρDf T₂ u))))
        (e := fun t => τf T₁ t - τf T₂ t) (c := a₀)
        (B := ((|aD| + a₀ * |RD|) * δτ +
            Cr * (CW + ‖T₁‖ + |lD| + (C0 + CE * ‖T₁‖ / (ν * k₁)) / Λ)) / a₀ +
          ((|aD| + a₀ * |RD|) * δτ +
            Cr * (CW + ‖T₂‖ + |lD| + (C0 + CE * ‖T₂‖ / (ν * k₁)) / Λ)) / a₀)
        (by fun_prop : Continuous fun t : ℝ => a₀ * (R₀ + t)).continuousOn ha₀
        (fun t ht => le_mul_of_one_le_right ha₀.le (by linarith [hy.trans ht])) ?_ ?_ ?_ ?_
      · exact (hcr₀.mul ((((hJc T₁).sub (hJc T₂)).continuousOn).sub
          ((hcI T₁).sub (hcI T₂)))).neg.mono (Ici_subset_Ici.mpr hy)
      · intro t ht
        exact ((hτ1 T₁ t (hy.trans ht)).sub (hτ1 T₂ t (hy.trans ht))).congr_deriv (by ring)
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt1 : 1 ≤ R₀ + t := by linarith
        have hb : ∀ T : Ici (0 : ℝ) →ᵇ ℝ, |τf T t| ≤ ((|aD| + a₀ * |RD|) * δτ +
            Cr * (CW + ‖T‖ + |lD| + (C0 + CE * ‖T‖ / (ν * k₁)) / Λ)) / a₀ := by
          intro T
          refine (hτ2 T t ht0).trans ?_
          rw [mul_comm a₀]
          rw [← div_div]
          exact div_le_self (by positivity) (by nlinarith)
        have := abs_sub (τf T₁ t) (τf T₂ t)
        linarith [hb T₁, hb T₂]
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt : 0 < R₀ + t := by linarith
        have hlog : 0 ≤ log ((R₀ + t) / R₀) := log_nonneg (by rw [le_div_iff₀ hR₀0]; linarith)
        have hI : |(∫ u in (0 : ℝ)..t, ρDf T₁ u) - ∫ u in (0 : ℝ)..t, ρDf T₂ u| ≤
            CE * dist T₁ T₂ / (ν * k₁) * log ((R₀ + t) / R₀) := by
          rw [← intervalIntegral.integral_sub (intervalIntegrable_of_Ici (hcρDf T₁) ht0)
            (intervalIntegrable_of_Ici (hcρDf T₂) ht0)]
          exact abs_integral_le_inv_shift hR₀0 ht0 (fun u hu => hρd u hu.1)
        have hJ := abs_integral_candSl_sub_le hR₀ T₁ T₂ ht0
        have h1 : |((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u) -
            ((∫ u in (0 : ℝ)..t, ρDf T₁ u) - ∫ u in (0 : ℝ)..t, ρDf T₂ u)| ≤
            (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ * (1 + Λ * log ((R₀ + t) / R₀)) := by
          have h2 := abs_sub ((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u)
            ((∫ u in (0 : ℝ)..t, ρDf T₁ u) - ∫ u in (0 : ℝ)..t, ρDf T₂ u)
          have e : (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ * (1 + Λ * log ((R₀ + t) / R₀)) =
              dist T₁ T₂ + dist T₁ T₂ * Λ * log ((R₀ + t) / R₀) +
                CE * dist T₁ T₂ / (ν * k₁ * Λ) +
                CE * dist T₁ T₂ / (ν * k₁) * log ((R₀ + t) / R₀) := by
            field_simp; ring
          have h3 : 0 ≤ dist T₁ T₂ * Λ * log ((R₀ + t) / R₀) := by positivity
          have h4 : 0 ≤ CE * dist T₁ T₂ / (ν * k₁ * Λ) := by positivity
          linarith
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) *
          exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u))]
        have h5 : L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
            |((∫ u in (0 : ℝ)..t, candSl R₀ T₁ u) - ∫ u in (0 : ℝ)..t, candSl R₀ T₂ u) -
              ((∫ u in (0 : ℝ)..t, ρDf T₁ u) - ∫ u in (0 : ℝ)..t, ρDf T₂ u)| ≤
            Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (R₀ + t) := by
          calc _ ≤ L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
                ((1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ * (1 + Λ * log ((R₀ + t) / R₀))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = L * exp (W₀ t + ∫ u in (0 : ℝ)..t, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
                (1 + Λ * log ((R₀ + t) / R₀)) * ((1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂) := by ring
            _ ≤ Cr / (R₀ + t) * ((1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂) :=
                mul_le_mul_of_nonneg_right (hrb t ht0) (by positivity)
            _ = Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (R₀ + t) := by ring
        have h6 : Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (R₀ + t) ≤
            Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (a₀ * (R₀ + y) ^ 2) * (a₀ * (R₀ + t)) := by
          have e : Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ / (a₀ * (R₀ + y) ^ 2) *
              (a₀ * (R₀ + t)) = Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ * (R₀ + t) /
                (R₀ + y) ^ 2 := by field_simp
          rw [e, div_le_div_iff₀ hxt (by positivity)]
          have h7 : (R₀ + y) ^ 2 ≤ (R₀ + t) * (R₀ + t) := by nlinarith
          have h8 : 0 ≤ Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h7 h8]
        linarith
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun y => ?_
    have hy : (0 : ℝ) ≤ y := Set.mem_Ici.mp y.2
    have hx : 0 < R₀ + (y : ℝ) := by linarith
    rw [hΦ, hΦ, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < (R₀ + (y : ℝ)) ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left (hτd y hy) (sq_nonneg (R₀ + (y : ℝ)))
    have e : (R₀ + (y : ℝ)) ^ 2 * (Cr * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ /
        (a₀ * (R₀ + (y : ℝ)) ^ 2)) = Cr / a₀ * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ := by
      field_simp
    have h2 : Cr / a₀ * (1 + CE / (ν * k₁ * Λ)) * dist T₁ T₂ ≤ 2⁻¹ * dist T₁ T₂ := by
      have := mul_le_mul_of_nonneg_right hκ hd0
      linarith
    linarith
  -- (iv) the fixed point
  have hcontr : ContractingWith 2⁻¹ Φ := by
    refine ⟨two_inv_lt_one, LipschitzWith.of_dist_le_mul fun T₁ T₂ => ?_⟩
    have := hlip T₁ T₂
    simpa using this
  set Ts := ContractingWith.fixedPoint Φ hcontr with hTs
  have hfix : Φ Ts = Ts := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfixv : ∀ (y : ℝ) (hy : 0 ≤ y), τf Ts y = Ts ⟨y, hy⟩ / (R₀ + y) ^ 2 := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := DFunLike.congr_fun hfix ⟨y, hy⟩
    rw [hΦ] at h1
    rw [← h1]
    field_simp
  have hsl : ∀ y ≥ (0 : ℝ), candSl R₀ Ts y = τf Ts y := by
    intro y hy
    rw [candSl_of_nonneg Ts hy, hfixv y hy]
  have hint : ∀ y ≥ (0 : ℝ), (∫ u in (0 : ℝ)..y, candSl R₀ Ts u) = ∫ u in (0 : ℝ)..y, τf Ts u := by
    intro y hy
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hy] at hu
    exact hsl u hu.1
  -- the norm of the fixed point
  set Cτd := candCτ ν a₀ k₁ k₂ Cρ δτ CE Cr Λ CW aD RD μD lD with hCτd
  have hnorm : ‖Ts‖ ≤ Cτd := by
    have h1 : ‖Φ Ts‖ ≤ ((|aD| + a₀ * |RD|) * δτ +
        Cr * (CW + ‖Ts‖ + |lD| + (C0 + CE * ‖Ts‖ / (ν * k₁)) / Λ)) / a₀ :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr (hΦb Ts)
    rw [hfix] at h1
    have e : ((|aD| + a₀ * |RD|) * δτ +
        Cr * (CW + ‖Ts‖ + |lD| + (C0 + CE * ‖Ts‖ / (ν * k₁)) / Λ)) / a₀ =
        Cτd / 2 + Cr / a₀ * (1 + CE / (ν * k₁ * Λ)) * ‖Ts‖ := by
      rw [hCτd, hC0]; unfold candCτ; field_simp; ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right hκ (norm_nonneg Ts)
    linarith
  refine ⟨ρDf Ts, τf Ts, ⟨hWD, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h := hρ1 Ts y hy
    rw [hint y hy] at h
    exact h
  · have h := hτ1 Ts y hy
    rw [hint y hy] at h
    exact h
  · have hx : 0 < R₀ + y := by linarith
    refine (hρ2 Ts y hy).trans (div_le_div_of_nonneg_right ?_ hx.le)
    have := mul_le_mul_of_nonneg_left hnorm hCE
    have h1 : CE * ‖Ts‖ / (ν * k₁) ≤ CE * Cτd / (ν * k₁) :=
      div_le_div_of_nonneg_right this (by positivity)
    linarith
  · have hx : 0 < R₀ + y := by linarith
    rw [hfixv y hy, abs_div, abs_of_pos (by positivity : 0 < (R₀ + y) ^ 2)]
    exact div_le_div_of_nonneg_right ((Ts.norm_coe_le_norm _).trans hnorm) (by positivity)

end ThermoBlowup
