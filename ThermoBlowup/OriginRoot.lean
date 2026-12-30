/-
# A step in the proof of Corollary `evo:origin`

The proof of Corollary `evo:origin` shows `log(1/(τ∞ - τ)) = B + O(log B)` and concludes:
"Taking the `ρ`th root changes `B^{1/ρ}` by `O(B^{1/ρ-1} log B) = o(1)`."
We prove this step: if `X = B + O(log B)` and `B → ∞`, then `X^{1/ρ} - B^{1/ρ} → 0` (`ρ > 1`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue

open Real Set Filter Topology Asymptotics

namespace ThermoBlowup

/-- The mean value estimate: for `0 < r < 1`, `b/2 ≤ x` and `b > 0`,
`|x^r - b^r| ≤ r (b/2)^{r-1} |x - b|`. -/
lemma abs_rpow_sub_rpow_le {r b x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb : 0 < b)
    (hx : b / 2 ≤ x) : |x ^ r - b ^ r| ≤ r * (b / 2) ^ (r - 1) * |x - b| := by
  have hderiv : ∀ t, 0 < t → HasDerivAt (fun y => y ^ r) (r * t ^ (r - 1)) t :=
    fun t ht => hasDerivAt_rpow_const (Or.inl ht.ne')
  have hbound : ∀ t, b / 2 ≤ t → r * t ^ (r - 1) ≤ r * (b / 2) ^ (r - 1) := fun t ht =>
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)) hr0.le
  have hnn : ∀ t, b / 2 ≤ t → 0 ≤ r * t ^ (r - 1) := fun t ht =>
    mul_nonneg hr0.le (rpow_nonneg (by linarith) _)
  rcases lt_trichotomy x b with hxb | hxb | hxb
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => y ^ r) (fun t => r * t ^ (r - 1))
      hxb (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hξ2 : b / 2 ≤ ξ := by linarith [hξ.1]
    have hpos : 0 < b - x := by linarith
    have e : b ^ r - x ^ r = r * ξ ^ (r - 1) * (b - x) := by
      rw [hξeq]; field_simp
    rw [abs_sub_comm, abs_of_nonneg (by rw [e]; exact mul_nonneg (hnn ξ hξ2) hpos.le),
      abs_sub_comm, abs_of_pos hpos, e]
    exact mul_le_mul_of_nonneg_right (hbound ξ hξ2) hpos.le
  · subst hxb; simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => y ^ r) (fun t => r * t ^ (r - 1))
      hxb (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hξ2 : b / 2 ≤ ξ := by linarith [hξ.1]
    have hpos : 0 < x - b := by linarith
    have e : x ^ r - b ^ r = r * ξ ^ (r - 1) * (x - b) := by
      rw [hξeq]; field_simp
    rw [abs_of_nonneg (by rw [e]; exact mul_nonneg (hnn ξ hξ2) hpos.le), abs_of_pos hpos, e]
    exact mul_le_mul_of_nonneg_right (hbound ξ hξ2) hpos.le

/-- **The root-taking step of Corollary `evo:origin`.** If `B → ∞` and `|X - B| ≤ C log B`
eventually, then `X^{1/ρ} - B^{1/ρ} → 0`, for every `ρ > 1`. -/
theorem rpow_inv_sub_tendsto_zero {ρ C : ℝ} (hρ : 1 < ρ) {α : Type*} {l : Filter α}
    {X B : α → ℝ} (hB : Tendsto B l atTop) (hXB : ∀ᶠ i in l, |X i - B i| ≤ C * log (B i)) :
    Tendsto (fun i => X i ^ (1 / ρ) - B i ^ (1 / ρ)) l (𝓝 0) := by
  set r := 1 / ρ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hρ
  -- `g(b) = r (b/2)^{r-1} |C| log b → 0`
  have hlo : Tendsto (fun b : ℝ => log b / b ^ (1 - r)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have hg : Tendsto (fun b : ℝ => r * (b / 2) ^ (r - 1) * (|C| * log b)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => r * 2 ^ (1 - r) * |C| * (log b / b ^ (1 - r))) atTop
        (𝓝 (r * 2 ^ (1 - r) * |C| * 0)) := hlo.const_mul _
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    have e1 : (b / 2) ^ (r - 1) = 2 ^ (1 - r) / b ^ (1 - r) := by
      rw [div_rpow hb.le (by norm_num), show r - 1 = -(1 - r) by ring, rpow_neg hb.le,
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [e1]; ring
  -- `C log b ≤ b/2` for large `b`
  have hhalf : ∀ᶠ b in atTop, |C| * log b ≤ b / 2 := by
    have h := (isLittleO_log_rpow_atTop (r := 1) one_pos).bound (c := 1 / (2 * (|C| + 1)))
      (by positivity)
    filter_upwards [h, eventually_gt_atTop 1] with b hb hb1
    have hlog : 0 ≤ log b := (log_pos hb1).le
    rw [rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
      abs_of_pos (show (0 : ℝ) < b by linarith)] at hb
    have : |C| * log b ≤ (|C| + 1) * log b := by nlinarith [abs_nonneg C]
    calc |C| * log b ≤ (|C| + 1) * log b := this
      _ ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * b) := by
          apply mul_le_mul_of_nonneg_left hb (by positivity)
      _ = b / 2 := by field_simp
  -- squeeze
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ (hg.comp hB)
  filter_upwards [hXB, hB.eventually hhalf, hB.eventually (eventually_gt_atTop 1)]
    with i hi hhalf' hgt
  have hlog : 0 ≤ log (B i) := (log_pos hgt).le
  have hCi : |X i - B i| ≤ |C| * log (B i) :=
    le_trans hi (mul_le_mul_of_nonneg_right (le_abs_self C) hlog)
  have hx : B i / 2 ≤ X i := by
    have := neg_abs_le (X i - B i)
    linarith
  calc |X i ^ r - B i ^ r| ≤ r * (B i / 2) ^ (r - 1) * |X i - B i| :=
        abs_rpow_sub_rpow_le hr0 hr1 (by linarith) hx
    _ ≤ r * (B i / 2) ^ (r - 1) * (|C| * log (B i)) :=
        mul_le_mul_of_nonneg_left hCi (by have := rpow_nonneg (show (0:ℝ) ≤ B i / 2 by linarith) (r - 1); positivity)
    _ = (fun b : ℝ => r * (b / 2) ^ (r - 1) * (|C| * log b)) (B i) := rfl

end ThermoBlowup
