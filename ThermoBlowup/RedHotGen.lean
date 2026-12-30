/-
Copyright (c) 2026. All rights reserved.

# The hot remainder with the gauged far field

The far field of the fuel solution for `Re z ≥ -a/16` is controlled only in the Gaussian gauge,
`e^{-x²/8}|u(x)| ≤ e^{-x_Z²/8}|u(x_Z)|` (`far_norm_gauge`); the hot remainder bound of the block
estimate then holds with `a` replaced by `a - 1/2` in the far Gaussian factor (`block_hot_gen`).
-/
import ThermoBlowup.RedFarGauge
import ThermoBlowup.RedBlockMain

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section BlockLemmas

variable {a : ℝ}

/-- **The hot remainder with the gauged far field** (for `Re z ≥ -a/16`): with `√m|k| ≤ K(1 + x²)` on `[x_c, ∞)` and `|u|` nonincreasing beyond
`x_Z ≥ 1`, `|∫_{x_c}^∞ m u k| ≤ K(1 + x_Z²)∫_{x_c}^{x_Z}√m|u| + K|u(x_Z)|·4e^{-(a-1)x_Z²/4}/((a-1)x_Z)`. -/
lemma block_hot_gen (ha2 : 2 ≤ a) {xc xZ Kk : ℝ} (hxc : 0 < xc) (hxcZ : xc ≤ xZ) (hxZ1 : 1 ≤ xZ)
    {u kt : ℝ → ℂ} (huc : ContinuousOn u (Ici xc)) (hktc : ContinuousOn kt (Ici xc))
    (hk : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖ ≤ Kk * (1 + x ^ 2))
    (hmono : ∀ x, xZ ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖u x‖ ≤ Real.exp (-(xZ ^ 2 / 8)) * ‖u xZ‖) :
    ‖∫ x in Ioi xc, (ouW a x : ℂ) * (u x * kt x)‖ ≤
      Kk * (1 + xZ ^ 2) * (∫ x in xc..xZ, Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) +
        Kk * ‖u xZ‖ * (4 / ((a - 1 / 2 - 1) * xZ) *
          Real.exp (-((a - 1 / 2 - 1) / 4) * xZ ^ 2)) := by
  have hK : 0 ≤ Kk := by
    have := hk xc le_rfl
    have h1 : 0 ≤ Real.exp (-(a * xc ^ 2) / 4) * ‖kt xc‖ := by positivity
    have h2 : 0 < 1 + xc ^ 2 := by positivity
    nlinarith
  have hsq : ∀ x, Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) = ouW a x := by
    intro x; unfold ouW; rw [← Real.exp_add]; ring_nf
  have hn : ∀ x, ‖(ouW a x : ℂ) * (u x * kt x)‖ =
      (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖) := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), ← hsq]
    ring
  set N : ℝ → ℝ := fun x => ‖(ouW a x : ℂ) * (u x * kt x)‖ with hN
  have hsplit : Ioi xc = Ioc xc xZ ∪ Ioi xZ := (Ioc_union_Ioi_eq_Ioi hxcZ).symm
  have hdisj : Disjoint (Ioc xc xZ) (Ioi xZ) := Set.disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]
  have hNcont : ContinuousOn N (Ici xc) := continuous_norm.comp_continuousOn
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul (huc.mul hktc))
  have hxZ0 : 0 < xZ := by linarith
  obtain ⟨hgi, hgb⟩ := far_gauss_integral (a := a - 1 / 2) (X := xZ) (by linarith) hxZ0
  have hbfar : ∀ x ∈ Ioi xZ, N x ≤
      Kk * ‖u xZ‖ * ((1 + x ^ 2) * Real.exp (-((a - 1 / 2) * x ^ 2) / 4)) := by
    intro x hx
    change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
    rw [hn]
    have h1 := hk x (by linarith [mem_Ioi.mp hx])
    have h2 := hmono x (le_of_lt hx)
    have hux : ‖u x‖ ≤ Real.exp (x ^ 2 / 8) * ‖u xZ‖ := by
      have e1 : ‖u x‖ = Real.exp (x ^ 2 / 8) * (Real.exp (-(x ^ 2 / 8)) * ‖u x‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      have e2 : Real.exp (-(xZ ^ 2 / 8)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := sq_nonneg xZ; linarith
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc Real.exp (-(x ^ 2 / 8)) * ‖u x‖ ≤ Real.exp (-(xZ ^ 2 / 8)) * ‖u xZ‖ := h2
        _ ≤ 1 * ‖u xZ‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
        _ = ‖u xZ‖ := one_mul _
    have h3 : Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ ≤
        Real.exp (-((a - 1 / 2) * x ^ 2) / 4) * ‖u xZ‖ := by
      calc Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ ≤
            Real.exp (-(a * x ^ 2) / 4) * (Real.exp (x ^ 2 / 8) * ‖u xZ‖) :=
            mul_le_mul_of_nonneg_left hux (Real.exp_pos _).le
        _ = Real.exp (-((a - 1 / 2) * x ^ 2) / 4) * ‖u xZ‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
        ≤ (Real.exp (-((a - 1 / 2) * x ^ 2) / 4) * ‖u xZ‖) * (Kk * (1 + x ^ 2)) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hNi1 : IntegrableOn N (Ioc xc xZ) :=
    ((hNcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hNi2 : IntegrableOn N (Ioi xZ) := by
    refine Integrable.mono' (hgi.const_mul (Kk * ‖u xZ‖)) ?_ ?_
    · exact (hNcont.mono (Ioi_subset_Ici hxcZ)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hbfar x hx
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hNi1 hNi2]
  apply add_le_add
  · -- the bounded part
    have hb : ∀ x ∈ Icc xc xZ, N x ≤ Kk * (1 + xZ ^ 2) * (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) := by
      intro x hx
      change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
      rw [hn]
      have h1 := hk x hx.1
      have h2 : Kk * (1 + x ^ 2) ≤ Kk * (1 + xZ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have : x ^ 2 ≤ xZ ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
        linarith
      have h3 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ := by positivity
      calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
          ≤ (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Kk * (1 + xZ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) h3
        _ = _ := by ring
    rw [← intervalIntegral.integral_of_le hxcZ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxcZ ?_ ?_ hb
    · exact (hNcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hxcZ
    · exact (continuousOn_const.mul (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc hxcZ
  · -- the far part
    calc ∫ x in Ioi xZ, N x ≤ ∫ x in Ioi xZ, Kk * ‖u xZ‖ *
            ((1 + x ^ 2) * Real.exp (-((a - 1 / 2) * x ^ 2) / 4)) :=
          setIntegral_mono_on hNi2 (hgi.const_mul _) measurableSet_Ioi hbfar
      _ = Kk * ‖u xZ‖ * ∫ x in Ioi xZ, (1 + x ^ 2) * Real.exp (-((a - 1 / 2) * x ^ 2) / 4) :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgb (by positivity)

end BlockLemmas

end ThermoBlowup
