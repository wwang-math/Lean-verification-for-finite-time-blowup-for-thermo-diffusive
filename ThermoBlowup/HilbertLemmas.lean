/-
# Two Hilbert-space lemmas from Part I

* `rank_one_inversion` — Lemma `outv4:rankone`, a quantitative rank-one inversion formula.
  Proved completely, using the paper's exact solution formulas.
* `constrained_poincare` — Lemma `fuelcommonv4:poincare`, the constrained Gaussian Poincaré
  inequality. Proved as the paper's reduction to the mean-zero Poincaré inequality. The
  mean-zero inequality itself (`‖v‖² ≤ (2a)⁻¹‖v'‖²`, which the paper proves by Hermite
  expansion) is a hypothesis.

Scalars are `ℝ` or `ℂ` (`RCLike 𝕜`). As in the paper, the inner product is linear in its
second argument.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

open RCLike

namespace ThermoBlowup

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-! ### Lemma `outv4:rankone` -/

/-- The operator `A_c = I - S₀ - c u ⟨v, ·⟩`. -/
def rankOneOp (S₀ : H →L[𝕜] H) (u v : H) (c : 𝕜) (x : H) : H :=
  x - S₀ x - c • (⟪v, x⟫ • u)

/-- **Lemma `outv4:rankone` (quantitative rank-one inversion).**

Hypotheses:
* `S₀` is self-adjoint, with eigenvalue one and unit eigenvector `e`.
* `I - S₀` is invertible on `e^⊥`, with inverse `T`.
* `u_e = ⟨e, u⟩ ≠ 0` and `v_e = ⟨v, e⟩ ≠ 0`.

Conclusion: for every `c ≠ 0`, `A_c = I - S₀ - c u ⟨v, ·⟩` is bijective and
`‖A_c^{-1}‖ ≤ C(1 + |c|⁻¹)`. The constant `C` depends only on `‖T‖`, `‖u‖`, `‖v‖`, `|u_e|`
and `|v_e|`. -/
theorem rank_one_inversion (S₀ T : H →L[𝕜] H) {e u v : H} (he : ‖e‖ = 1)
    (hSe : S₀ e = e) (hsa : ∀ x y, ⟪S₀ x, y⟫ = ⟪x, S₀ y⟫)
    (hT1 : ∀ y, ⟪e, y⟫ = 0 → T (y - S₀ y) = y)
    (hT2 : ∀ z, ⟪e, z⟫ = 0 → T z - S₀ (T z) = z ∧ ⟪e, T z⟫ = 0)
    (hue : ⟪e, u⟫ ≠ 0) (hve : ⟪v, e⟫ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : 𝕜, c ≠ 0 →
      (∀ x, rankOneOp S₀ u v c x = 0 → x = 0) ∧
      ∀ b, ∃ x, rankOneOp S₀ u v c x = b ∧ ‖x‖ ≤ C * (1 + ‖c‖⁻¹) * ‖b‖ := by
  have hee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hue' : 0 < ‖⟪e, u⟫‖ := norm_pos_iff.mpr hue
  have hve' : 0 < ‖⟪v, e⟫‖ := norm_pos_iff.mpr hve
  -- the projection onto `e^⊥`
  have hQ : ∀ z : H, ⟪e, z - ⟪e, z⟫ • e⟫ = 0 := fun z => by
    rw [inner_sub_right, inner_smul_right, hee, mul_one, sub_self]
  have hQn : ∀ z : H, ‖z - ⟪e, z⟫ • e‖ ≤ 2 * ‖z‖ := fun z => by
    calc ‖z - ⟪e, z⟫ • e‖ ≤ ‖z‖ + ‖⟪e, z⟫‖ * ‖e‖ := (norm_sub_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖z‖ + ‖z‖ := by
          rw [he, mul_one]
          have := norm_inner_le_norm (𝕜 := 𝕜) e z
          rw [he, one_mul] at this
          linarith
      _ = 2 * ‖z‖ := by ring
  set Ky : ℝ := 2 * ‖T‖ * (2 + 2 * ‖u‖ / ‖⟪e, u⟫‖) with hKy
  have hKy0 : 0 ≤ Ky := by positivity
  refine ⟨Ky * (1 + ‖v‖ / ‖⟪v, e⟫‖) + 1 / (‖⟪e, u⟫‖ * ‖⟪v, e⟫‖), by positivity,
    fun c hc => ⟨?_, ?_⟩⟩
  · -- uniqueness
    intro x hx
    unfold rankOneOp at hx
    have h1 : ⟪e, x - S₀ x⟫ = 0 := by
      rw [inner_sub_right, ← hsa, hSe, sub_self]
    have h2 : ⟪e, x - S₀ x - c • (⟪v, x⟫ • u)⟫ = 0 := by rw [hx, inner_zero_right]
    rw [inner_sub_right, h1, zero_sub, inner_smul_right, inner_smul_right, neg_eq_zero,
      mul_eq_zero, mul_eq_zero] at h2
    have hvx : ⟪v, x⟫ = 0 := by
      rcases h2 with h | h | h
      · exact absurd h hc
      · exact h
      · exact absurd h hue
    have hx' : x - S₀ x = 0 := by rw [hvx, zero_smul, smul_zero, sub_zero] at hx; exact hx
    set y := x - ⟪e, x⟫ • e with hy
    have hy0 : y = 0 := by
      have h3 : y - S₀ y = 0 := by
        rw [hy, map_sub, map_smul, hSe]
        have : x - ⟪e, x⟫ • e - (S₀ x - ⟪e, x⟫ • e) = x - S₀ x := by abel
        rw [this, hx']
      have := hT1 y (hQ x)
      rw [h3, map_zero] at this
      exact this.symm
    have hxe : x = ⟪e, x⟫ • e := by rw [hy] at hy0; exact sub_eq_zero.mp hy0
    have h4 : ⟪e, x⟫ * ⟪v, e⟫ = 0 := by
      rw [← inner_smul_right, ← hxe, hvx]
    rcases mul_eq_zero.mp h4 with h | h
    · rw [hxe, h, zero_smul]
    · exact absurd h hve
  · -- existence, with the exact formulas of the paper
    intro b
    set eb := ⟪e, b⟫ with heb
    set ue := ⟪e, u⟫ with hued
    set ve := ⟪v, e⟫ with hved
    set z : H := (b - eb • e) - (eb / ue) • (u - ue • e) with hz
    have hz0 : ⟪e, z⟫ = 0 := by
      rw [hz, inner_sub_right, inner_smul_right, hQ b, hQ u, mul_zero, sub_zero]
    obtain ⟨hyz, hye⟩ := hT2 z hz0
    set y := T z with hy
    set t : 𝕜 := -eb / (c * ue) with ht
    set α : 𝕜 := (t - ⟪v, y⟫) / ve with hα
    refine ⟨α • e + y, ?_, ?_⟩
    · have hS : α • e + y - S₀ (α • e + y) = z := by
        rw [map_add, map_smul, hSe, ← hyz]; abel
      have hvx : ⟪v, α • e + y⟫ = t := by
        rw [inner_add_right, inner_smul_right, hα]; field_simp; ring
      unfold rankOneOp
      rw [hS, hvx, smul_smul, hz]
      have hct : c * t = -(eb / ue) := by rw [ht]; field_simp
      rw [hct, neg_smul, sub_neg_eq_add, smul_sub, smul_smul, div_mul_cancel₀ _ hue]
      abel
    · -- the bound
      have hb_e : ‖eb‖ ≤ ‖b‖ := by
        have := norm_inner_le_norm (𝕜 := 𝕜) e b; rwa [he, one_mul] at this
      have hzn : ‖z‖ ≤ (2 + 2 * ‖u‖ / ‖ue‖) * ‖b‖ := by
        calc ‖z‖ ≤ ‖b - eb • e‖ + ‖(eb / ue) • (u - ue • e)‖ := norm_sub_le _ _
          _ ≤ 2 * ‖b‖ + ‖eb‖ / ‖ue‖ * (2 * ‖u‖) := by
              rw [norm_smul, norm_div]
              exact add_le_add (hQn b) (mul_le_mul_of_nonneg_left (hQn u) (by positivity))
          _ ≤ 2 * ‖b‖ + ‖b‖ / ‖ue‖ * (2 * ‖u‖) := by gcongr
          _ = (2 + 2 * ‖u‖ / ‖ue‖) * ‖b‖ := by field_simp
      have hyn : ‖y‖ ≤ Ky / 2 * ‖b‖ := by
        calc ‖y‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
          _ ≤ ‖T‖ * ((2 + 2 * ‖u‖ / ‖ue‖) * ‖b‖) := by gcongr
          _ = Ky / 2 * ‖b‖ := by rw [hKy]; ring
      have htn : ‖t‖ ≤ ‖c‖⁻¹ * ‖b‖ / ‖ue‖ := by
        rw [ht, norm_div, norm_neg, norm_mul]
        rw [div_le_iff₀ (by positivity)]
        have : ‖c‖⁻¹ * ‖b‖ / ‖ue‖ * (‖c‖ * ‖ue‖) = ‖b‖ := by
          field_simp [norm_ne_zero_iff.mpr hc]
        rw [this]; exact hb_e
      have hvy : ‖⟪v, y⟫‖ ≤ ‖v‖ * ‖y‖ := norm_inner_le_norm _ _
      have hαn : ‖α‖ ≤ (‖t‖ + ‖v‖ * ‖y‖) / ‖ve‖ := by
        rw [hα, norm_div]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hvy)
      have hxn : ‖α • e + y‖ ≤ ‖α‖ + ‖y‖ := by
        calc ‖α • e + y‖ ≤ ‖α • e‖ + ‖y‖ := norm_add_le _ _
          _ = ‖α‖ + ‖y‖ := by rw [norm_smul, he, mul_one]
      have hci : 0 ≤ ‖c‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
      have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
      -- combine
      have hα2 : ‖α‖ ≤ (‖c‖⁻¹ * ‖b‖ / ‖ue‖ + ‖v‖ * (Ky / 2 * ‖b‖)) / ‖ve‖ :=
        hαn.trans (by gcongr)
      calc ‖α • e + y‖ ≤ ‖α‖ + ‖y‖ := hxn
        _ ≤ (‖c‖⁻¹ * ‖b‖ / ‖ue‖ + ‖v‖ * (Ky / 2 * ‖b‖)) / ‖ve‖ + Ky / 2 * ‖b‖ :=
            add_le_add hα2 hyn
        _ = (Ky / 2 * (1 + ‖v‖ / ‖ve‖)) * ‖b‖ + ‖c‖⁻¹ * (1 / (‖ue‖ * ‖ve‖)) * ‖b‖ := by
            field_simp
            ring
        _ ≤ (Ky * (1 + ‖v‖ / ‖ve‖)) * (1 + ‖c‖⁻¹) * ‖b‖ +
              (1 / (‖ue‖ * ‖ve‖)) * (1 + ‖c‖⁻¹) * ‖b‖ := by
            have h1 : 0 ≤ Ky * (1 + ‖v‖ / ‖ve‖) := by positivity
            have h2 : 0 ≤ 1 / (‖ue‖ * ‖ve‖) := by positivity
            nlinarith [mul_nonneg h1 hb0, mul_nonneg h2 hb0, mul_nonneg (mul_nonneg h1 hb0) hci,
              mul_nonneg (mul_nonneg h2 hb0) hci]
        _ = (Ky * (1 + ‖v‖ / ‖ve‖) + 1 / (‖ue‖ * ‖ve‖)) * (1 + ‖c‖⁻¹) * ‖b‖ := by ring

/-! ### Lemma `fuelcommonv4:poincare` -/

/-- **Lemma `fuelcommonv4:poincare` (constrained Poincaré inequality), reduction step.**

The abstract setting:
* `X` is a Hilbert space. In the paper it is `L²((0,∞), m dx)`.
* `e` is the constant function `1`, so `M_a = ‖e‖²` and `∫ h m = ⟨e, h⟩`.
* `D` is a linear map with `D e = 0` (the derivative).
* The mean-zero Poincaré inequality `‖w‖² ≤ (2a)⁻¹ ‖D w‖²` holds for `w ⊥ e`.

Conclusion: if `⟨u, h⟩ = 0` then `‖u‖² ≤ C_h/(2a) ‖D u‖²`, where
`C_h = M_a ‖h‖² / |∫ h m|²`. -/
theorem constrained_poincare {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    (D : H →ₗ[𝕜] Y) {e h : H} {a : ℝ} (hDe : D e = 0)
    (hP : ∀ w : H, ⟪e, w⟫ = 0 → ‖w‖ ^ 2 ≤ (2 * a)⁻¹ * ‖D w‖ ^ 2)
    (heh : ⟪e, h⟫ ≠ 0) {u : H} (hu : ⟪u, h⟫ = 0) :
    ‖u‖ ^ 2 ≤ (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) / (2 * a) * ‖D u‖ ^ 2 := by
  have he0 : e ≠ 0 := by
    rintro rfl; exact heh (inner_zero_left _)
  have hE : 0 < ‖e‖ := norm_pos_iff.mpr he0
  have heh' : 0 < ‖⟪e, h⟫‖ := norm_pos_iff.mpr heh
  have hee : ⟪e, e⟫ = ((‖e‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hee0 : ⟪e, e⟫ ≠ 0 := by rw [hee]; exact_mod_cast (by positivity : (‖e‖ ^ 2 : ℝ) ≠ 0)
  -- `u = c e + w` with `w ⊥ e`
  set c : 𝕜 := ⟪e, u⟫ / ⟪e, e⟫ with hc
  set w : H := u - c • e with hw
  have hew : ⟪e, w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hee0, sub_self]
  have hwe : ⟪w, e⟫ = 0 := by rw [← inner_conj_symm, hew, map_zero]
  have hDw : D w = D u := by rw [hw, map_sub, map_smul, hDe, smul_zero, sub_zero]
  have hu_split : u = c • e + w := by rw [hw]; abel
  have hpyth : ‖u‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 + ‖w‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (c • e) w
      (by rw [inner_smul_left, hew, mul_zero])
    rw [← hu_split, norm_smul] at h
    nlinarith [h]
  -- `h = h₀ + β e` with `h₀ ⊥ e`
  set β : 𝕜 := ⟪e, h⟫ / ⟪e, e⟫ with hβ
  set h₀ : H := h - β • e with hh₀
  have heh₀ : ⟪e, h₀⟫ = 0 := by
    rw [hh₀, inner_sub_right, inner_smul_right, hβ, div_mul_cancel₀ _ hee0, sub_self]
  have hβn : ‖β‖ = ‖⟪e, h⟫‖ / ‖e‖ ^ 2 := by
    rw [hβ, norm_div, hee, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpyth_h : ‖h‖ ^ 2 = ‖h₀‖ ^ 2 + ‖β‖ ^ 2 * ‖e‖ ^ 2 := by
    have hsplit : h = h₀ + β • e := by rw [hh₀]; abel
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) h₀ (β • e)
      (by rw [inner_smul_right, ← inner_conj_symm, heh₀, map_zero, mul_zero])
    rw [← hsplit, norm_smul] at h1
    nlinarith [h1]
  -- the orthogonality condition: `c̄ ⟨e,h⟩ = -⟨w, h₀⟩`
  have hkey : ‖c‖ * ‖⟪e, h⟫‖ ≤ ‖w‖ * ‖h₀‖ := by
    have h1 : ⟪u, h⟫ = (starRingEnd 𝕜) c * ⟪e, h⟫ + ⟪w, h₀⟫ := by
      rw [hu_split, inner_add_left, inner_smul_left]
      congr 1
      rw [hh₀, inner_sub_right, inner_smul_right, hwe, mul_zero, sub_zero]
    rw [hu] at h1
    have h2 : (starRingEnd 𝕜) c * ⟪e, h⟫ = -⟪w, h₀⟫ := by linear_combination (-1 : 𝕜) * h1
    have h3 := congrArg norm h2
    rw [norm_mul, RCLike.norm_conj, norm_neg] at h3
    rw [h3]
    exact norm_inner_le_norm _ _
  -- conclusion
  have hcE : ‖c‖ ^ 2 * ‖e‖ ^ 2 ≤ ‖w‖ ^ 2 * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 - 1) := by
    have hh₀n : ‖h₀‖ ^ 2 = ‖h‖ ^ 2 - ‖⟪e, h⟫‖ ^ 2 / ‖e‖ ^ 2 := by
      rw [hpyth_h, hβn]; field_simp; ring
    have e1 : ‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 - 1 = ‖e‖ ^ 2 * ‖h₀‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 := by
      rw [hh₀n]; field_simp
    rw [e1]
    have h4 : ‖c‖ ^ 2 * ‖⟪e, h⟫‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖h₀‖ ^ 2 := by
      have := mul_le_mul hkey hkey (by positivity) (by positivity)
      nlinarith [this]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [h4, sq_nonneg ‖e‖]
  have hPw := hP w hew
  rw [hDw] at hPw
  have hCh : 1 ≤ ‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 := by
    rw [one_le_div (by positivity)]
    have := norm_inner_le_norm (𝕜 := 𝕜) e h
    nlinarith [norm_nonneg ⟪e, h⟫]
  calc ‖u‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 + ‖w‖ ^ 2 := hpyth
    _ ≤ ‖w‖ ^ 2 * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) := by nlinarith [hcE]
    _ ≤ (2 * a)⁻¹ * ‖D u‖ ^ 2 * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hPw (by positivity)
    _ = (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) / (2 * a) * ‖D u‖ ^ 2 := by ring

end ThermoBlowup
