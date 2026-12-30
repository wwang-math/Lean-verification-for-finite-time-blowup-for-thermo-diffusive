/-
# Task F, part 6: Corollary `interframev4:prepared` (milestone M2)

For scalar data `D` (inverse `Φ_z`), `z ∈ Good`, `R = |z| ≥ 4225`, `R ≥ (520a)²`,
`ν ∈ [1/2, 1]`, `0 ≤ μ ≤ 1`, and a prepared source (`|g| ≤ N` a.e. on `(0, 3]`, `‖g‖ ≤ N/√P`,
`P ≥ 1`), for `0 ≤ x ≤ 3/2`:
`|(Φ_zg)^(x)| + |(B_zΦ_zg)^(x)| ≤ 2³⁵N/R` (`prepared_frame`), with `B_z` the frame operator
`frameOp` of the whole sector (equal to `frameB` where `Re z ≥ -a/8`). The window `|x - 1| ≤ C/a`
lies in `[0, 3/2]` once `a ≥ 2C`. With `D = thermalData` this is the statement for `Γ_zg`.

Proof as in the paper: the frame identity with `Y = Φ_zg`; on `(0, 2]` the compact `L¹` row
(`frameKernel_compact`) and `|Ŷ| ≤ 36416N/R` (`physical_prepared`); on `(2, ∞)` the separated
weighted row (`frameKernel_separated`, `k = 0`, `B = 2`) and `‖Y‖ ≤ 16N/R`, the exponential
`e^{-c√R(2-x)/2}` absorbing `R^{1/4}` and the Gaussian `m(x)^{-1/2} ≤ e^{9a/16}`.
-/
import ThermoBlowup.AgmonFrameK5

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate Nat

namespace ThermoBlowup.AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `t e^{-t/260} ≤ 96`. -/
lemma mul_exp_neg_le {t : ℝ} : t * Real.exp (-(t / 260)) ≤ 96 := by
  have h1 := Real.add_one_le_exp (t / 260 - 1)
  have h2 : Real.exp (t / 260 - 1) * Real.exp 1 = Real.exp (t / 260) := by
    rw [← Real.exp_add]; ring_nf
  have he := Real.exp_one_gt_d9
  have hpos := Real.exp_pos (t / 260)
  have hneg : Real.exp (-(t / 260)) * Real.exp (t / 260) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hn0 := Real.exp_pos (-(t / 260))
  -- `t/260 ≤ e^{t/260 - 1} = e^{t/260}/e`
  have h3 : t / 260 * Real.exp 1 ≤ Real.exp (t / 260) := by
    rw [← h2]; nlinarith [Real.exp_pos 1]
  have h4 : t / 260 * Real.exp 1 * Real.exp (-(t / 260)) ≤ 1 := by
    calc t / 260 * Real.exp 1 * Real.exp (-(t / 260)) ≤
        Real.exp (t / 260) * Real.exp (-(t / 260)) := mul_le_mul_of_nonneg_right h3 hn0.le
      _ = 1 := by rw [mul_comm]; exact hneg
  nlinarith

namespace ScalarData

variable {D : ScalarData a}

/-- **Corollary `interframev4:prepared`** (M2): for `z ∈ Good`, `R = |z| ≥ 4225`,
`R ≥ 270400a² = (520a)²`, `ν ∈ [1/2, 1]`, `0 ≤ μ ≤ 1`, `|g| ≤ N` a.e. on `(0, 3]`,
`‖g‖ ≤ N/√P` (`P ≥ 1`), and `0 ≤ x ≤ 3/2`:
`|(Φ_zg)^(x)| + |(B_zΦ_zg)^(x)| ≤ 2³⁵N/R`. -/
theorem prepared_frame {ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {z : ℂ} (h : D.Good z) (hR0 : 4225 ≤ ‖z‖) (hR : 270400 * a ^ 2 ≤ ‖z‖) {N P : ℝ}
    (hN : 0 ≤ N) (hP : 1 ≤ P) (g : 𝓗) (hg3 : ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖g y‖ ≤ N)
    (hgP : ‖g‖ ≤ N / √P) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 3 / 2) :
    ‖ouRep D.ha (D.inv z g) x‖ + ‖ouRep D.ha (frameOp D.ha z h.ne_zero ν μ (D.inv z g)) x‖ ≤
      2 ^ 35 * N / ‖z‖ := by
  have ha := D.ha
  have ht : (thermalData D.ha).Good z := h
  set R := ‖z‖ with hRdef
  have hRpos : 0 < R := by linarith
  have hsR : 0 < √R := Real.sqrt_pos.mpr hRpos
  have h520 : 520 * a ≤ √R := by
    have := Real.sqrt_le_sqrt hR
    rwa [show 270400 * a ^ 2 = (520 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have haR : a ^ 2 ≤ R := by nlinarith
  have hR38 : 38025 * a ^ 2 ≤ R := by nlinarith
  set Y : ouDomain D.ha := ⟨D.inv z g, inv_mem h g⟩ with hYdef
  set Yr := ouRep D.ha (Y : 𝓗) with hYr
  have hYb : ∀ y, 0 ≤ y → y ≤ 2 → ‖Yr y‖ ≤ 36416 * N / R := fun y hy hy2 =>
    physical_prepared h hR38 hN hP g hg3 hgP hy hy2
  have hx2' : x ≤ 2 := by linarith
  have hfrid := frame_identity D.ha ht hx Y ν μ
  rw [← hYr] at hfrid
  -- integrability of the frame integrand
  have I1 := integrableOn_phys_mul D.ha ht hx Y
  have I2 := integrableOn_dil_mul D.ha ht hx Y
  have IF : IntegrableOn (fun y => frameKernel D.ha ν μ z x y * Yr y) (Ioi 0) := by
    have := (I1.const_mul ((1 - ν) * z - μ)).sub (I2.const_mul ((((1 - ν) * a : ℝ) : ℂ)))
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    simp only [frameKernel, Pi.sub_apply]
    ring
  -- split at `y = 2`
  have hsplit : ∫ y in Ioi 0, frameKernel D.ha ν μ z x y * Yr y =
      (∫ y in Ioc 0 2, frameKernel D.ha ν μ z x y * Yr y) +
        ∫ y in Ioi 2, frameKernel D.ha ν μ z x y * Yr y := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (IF.mono_set Ioc_subset_Ioi_self) (IF.mono_set (Ioi_subset_Ioi (by norm_num)))]
  -- the compact part
  obtain ⟨iC, bC⟩ := frameKernel_compact D.ha hν1 hν2 hμ0 hμ1 ht hR0 haR hx (B := 2) hx2'
    (by
      have : 2 * (a * 2) = 4 * a := by ring
      rw [this, le_div_iff₀ (by norm_num)]
      linarith)
  have hcomp : ‖∫ y in Ioc 0 2, frameKernel D.ha ν μ z x y * Yr y‖ ≤
      2 ^ 16 * (1 + x) ^ 2 * (36416 * N / R) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ y ∈ Ioc (0 : ℝ) 2, ‖frameKernel D.ha ν μ z x y * Yr y‖ ≤
        ‖frameKernel D.ha ν μ z x y‖ * (36416 * N / R) := by
      intro y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hYb y hy.1.le hy.2) (norm_nonneg _)
    calc ∫ y in Ioc 0 2, ‖frameKernel D.ha ν μ z x y * Yr y‖ ≤
        ∫ y in Ioc 0 2, ‖frameKernel D.ha ν μ z x y‖ * (36416 * N / R) :=
          setIntegral_mono_on (IF.mono_set Ioc_subset_Ioi_self).norm (iC.mul_const _)
            measurableSet_Ioc hle
      _ = (∫ y in Ioc 0 2, ‖frameKernel D.ha ν μ z x y‖) * (36416 * N / R) :=
          integral_mul_const _ _
      _ ≤ 2 ^ 16 * (1 + x) ^ 2 * (36416 * N / R) := by gcongr
  -- the separated tail
  obtain ⟨iS, bS⟩ := frameKernel_separated D.ha hν1 hν2 hμ0 hμ1 ht hR0 haR hx 0 (B := 2) hx2'
  simp only [pow_zero, one_mul, zero_add] at iS bS
  have hYn : ‖(Y : 𝓗)‖ ≤ 16 * N / R := by
    have h1 : ‖(Y : 𝓗)‖ ≤ 16 / R * ‖g‖ :=
      ((D.inv z).le_opNorm g).trans (mul_le_mul_of_nonneg_right (inv_norm h) (norm_nonneg _))
    have hsP : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP
    have h2 : ‖g‖ ≤ N := hgP.trans (div_le_self hN hsP)
    calc ‖(Y : 𝓗)‖ ≤ 16 / R * ‖g‖ := h1
      _ ≤ 16 / R * N := by gcongr
      _ = 16 * N / R := by ring
  have hYf := mem_formDomain_of_ouDomain D.ha Y
  have hYL : IntegrableOn (fun y => ouW a y * ‖Yr y‖ ^ 2) (Ioi 0) :=
    integrableOn_sq_of_memLp D.ha (nice_ouRep D.ha Y).memL
  have hYint : ∫ y in Ioi 2, ouW a y * ‖Yr y‖ ^ 2 ≤ (16 * N / R) ^ 2 := by
    have h1 : ∫ y in Ioi 2, ouW a y * ‖Yr y‖ ^ 2 ≤ ∫ y in Ioi 0, ouW a y * ‖Yr y‖ ^ 2 :=
      setIntegral_mono_set hYL ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun y _ => mul_nonneg (ouW_pos a y).le (sq_nonneg _)))
        (Eventually.of_forall fun y hy => Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2) hy)
    have h2 : ∫ y in Ioi 0, ouW a y * ‖Yr y‖ ^ 2 = ‖(Y : 𝓗)‖ ^ 2 := by
      rw [norm_sq_eq_integral_ouRep D.ha hYf, integral_ouMeasure_real]
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hYn 2)
  set u : ℝ → ℝ := fun y => ‖frameKernel D.ha ν μ z x y‖ * (√(ouW a y))⁻¹ with hu
  set v : ℝ → ℝ := fun y => √(ouW a y) * ‖Yr y‖ with hv
  have hsq : ∀ y, √(ouW a y) ^ 2 = ouW a y := fun y => Real.sq_sqrt (ouW_pos a y).le
  have hsqpos : ∀ y, 0 < √(ouW a y) := fun y => Real.sqrt_pos.mpr (ouW_pos a y)
  have huv : ∀ y, ‖frameKernel D.ha ν μ z x y * Yr y‖ = u y * v y := by
    intro y
    have hs := (hsqpos y).ne'
    simp only [hu, hv]
    rw [norm_mul]
    field_simp
  have hu2 : ∀ y, u y ^ 2 = ‖frameKernel D.ha ν μ z x y‖ ^ 2 / ouW a y := by
    intro y; simp only [hu]; rw [mul_pow, inv_pow, hsq, div_eq_mul_inv]
  have hv2 : ∀ y, v y ^ 2 = ouW a y * ‖Yr y‖ ^ 2 := by
    intro y; simp only [hv]; rw [mul_pow, hsq]
  have hmF : AEStronglyMeasurable (fun y => frameKernel D.ha ν μ z x y)
      (volume.restrict (Ioi 2)) := by
    have := (aesm_frameQ (ν := ν) (μ := μ) D.ha (thermal_row_form D.ha ht hx)).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
    have e : (fun y => frameKernel D.ha ν μ z x y) = fun y =>
        (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) * frameQ D.ha ν μ z x y := by
      funext y; exact frameKernel_eq D.ha ν μ z x y
    rw [e]
    exact (Continuous.aestronglyMeasurable (continuous_const.mul
      (continuous_ofReal.comp (continuous_ouW a)))).mul this
  have hmY : AEStronglyMeasurable Yr (volume.restrict (Ioi 2)) :=
    ((ouRep_spec D.ha hYf).1.mono (Ioi_subset_Ici (by norm_num : (0 : ℝ) ≤ 2))).aestronglyMeasurable
      measurableSet_Ioi
  have hum : AEStronglyMeasurable u (volume.restrict (Ioi 2)) :=
    hmF.norm.mul (Continuous.aestronglyMeasurable ((Real.continuous_sqrt.comp
      (continuous_ouW a)).inv₀ fun y => (hsqpos y).ne'))
  have hvm : AEStronglyMeasurable v (volume.restrict (Ioi 2)) :=
    (Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp (continuous_ouW a))).mul hmY.norm
  have iu2 : Integrable (fun y => u y ^ 2) (volume.restrict (Ioi 2)) := by
    simp only [hu2]; exact iS
  have iv2 : Integrable (fun y => v y ^ 2) (volume.restrict (Ioi 2)) := by
    simp only [hv2]
    exact hYL.mono_set (Ioi_subset_Ioi (by norm_num))
  have hcs := integral_mul_le_sqrt (fun y => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr
    (hsqpos y).le)) (fun y => mul_nonneg (hsqpos y).le (norm_nonneg _)) hum hvm iu2 iv2
  have htail : ‖∫ y in Ioi 2, frameKernel D.ha ν μ z x y * Yr y‖ ≤
      √(Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √R / ouW a x)) *
        (16 * N / R) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [huv]
    refine hcs.trans ?_
    have h1 : √(∫ y in Ioi 2, u y ^ 2) ≤
        √(Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √R / ouW a x)) := by
      apply Real.sqrt_le_sqrt
      simp only [hu2]
      exact bS
    have h2 : √(∫ y in Ioi 2, v y ^ 2) ≤ 16 * N / R := by
      simp only [hv2]
      rw [Real.sqrt_le_left (by positivity)]
      exact hYint
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- the absorption of the tail
  have hW : (ouW a x)⁻¹ ≤ Real.exp (9 * a / 8) := by
    rw [ouW, ← Real.exp_neg, neg_neg]
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith
  have hxp : (1 + x) ^ 4 ≤ 40 := by
    have : (1 + x) ^ 2 ≤ 25 / 4 := by nlinarith
    nlinarith
  have habs : Real.exp (-(√R / 65 * (2 - x))) * √R * Real.exp (9 * a / 8) ≤ 96 := by
    have e1 : Real.exp (-(√R / 65 * (2 - x))) ≤ Real.exp (-(√R / 260)) * Real.exp (-(√R / 260)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 1 / 2 ≤ 2 - x := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ √R / 65)
      linarith
    have e2 : Real.exp (-(√R / 260)) * Real.exp (9 * a / 8) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      linarith
    have e3 := mul_exp_neg_le (t := √R)
    calc Real.exp (-(√R / 65 * (2 - x))) * √R * Real.exp (9 * a / 8) ≤
        (Real.exp (-(√R / 260)) * Real.exp (-(√R / 260))) * √R * Real.exp (9 * a / 8) := by
          gcongr
      _ = (√R * Real.exp (-(√R / 260))) * (Real.exp (-(√R / 260)) * Real.exp (9 * a / 8)) := by
          ring
      _ ≤ 96 * 1 := by
          apply mul_le_mul e3 e2 (by positivity) (by norm_num)
      _ = 96 := by ring
  have htail' : ‖∫ y in Ioi 2, frameKernel D.ha ν μ z x y * Yr y‖ ≤ 2 ^ 22 * N / R := by
    refine htail.trans ?_
    have hin : Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √R / ouW a x) ≤
        3 * 2 ^ 16 * 24 * 40 * 96 := by
      rw [div_eq_mul_inv]
      have hf : (4 ! : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hf]
      calc Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 24 * (1 + x) ^ 4 * √R * (ouW a x)⁻¹) =
          (3 * 2 ^ 16 * 24 * (1 + x) ^ 4) * (Real.exp (-(√R / 65 * (2 - x))) * √R *
            (ouW a x)⁻¹) := by ring
        _ ≤ (3 * 2 ^ 16 * 24 * 40) * (Real.exp (-(√R / 65 * (2 - x))) * √R *
            Real.exp (9 * a / 8)) := by
          refine mul_le_mul (by gcongr) (mul_le_mul_of_nonneg_left hW (by positivity))
            (mul_nonneg (by positivity) (inv_pos.mpr (ouW_pos a x)).le) (by positivity)
        _ ≤ (3 * 2 ^ 16 * 24 * 40) * 96 := mul_le_mul_of_nonneg_left habs (by positivity)
    have hsq' : √(Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √R /
        ouW a x)) ≤ 2 ^ 18 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact hin.trans (by norm_num)
    calc √(Real.exp (-(√R / 65 * (2 - x))) * (3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √R / ouW a x)) *
        (16 * N / R) ≤ 2 ^ 18 * (16 * N / R) := by gcongr
      _ = 2 ^ 22 * N / R := by ring
  -- assemble
  have hY0 := hYb x hx hx2'
  have hxx : (1 + x) ^ 2 ≤ 7 := by nlinarith
  set q : ℝ := N / R with hq
  have hq0 : 0 ≤ q := div_nonneg hN hRpos.le
  have r1 : 36416 * N / R = 36416 * q := by rw [hq, mul_div_assoc]
  have r2 : 2 ^ 22 * N / R = 2 ^ 22 * q := by rw [hq, mul_div_assoc]
  have r3 : 2 ^ 35 * N / R = 2 ^ 35 * q := by rw [hq, mul_div_assoc]
  rw [r1] at hY0 hcomp
  rw [r2] at htail'
  have hF : ‖ouRep D.ha (frameOp D.ha z h.ne_zero ν μ (D.inv z g)) x‖ ≤
      36416 * q + 2 ^ 16 * 7 * (36416 * q) + 2 ^ 22 * q := by
    have e : frameOp D.ha z h.ne_zero ν μ (D.inv z g) = frameOp D.ha z h.ne_zero ν μ (Y : 𝓗) :=
      rfl
    rw [e, hfrid, hsplit]
    have hν0 : ‖(ν : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hν2
    have hn1 : ‖(ν : ℂ) * Yr x‖ ≤ 36416 * q := by
      rw [norm_mul]
      calc ‖(ν : ℂ)‖ * ‖Yr x‖ ≤ 1 * (36416 * q) :=
            mul_le_mul hν0 hY0 (norm_nonneg _) zero_le_one
        _ = 36416 * q := one_mul _
    have hc' : 2 ^ 16 * (1 + x) ^ 2 * (36416 * q) ≤ 2 ^ 16 * 7 * (36416 * q) := by
      have : 0 ≤ 36416 * q := by positivity
      have h7 : 2 ^ 16 * (1 + x) ^ 2 ≤ 2 ^ 16 * 7 := by linarith
      exact mul_le_mul_of_nonneg_right h7 this
    have tri : ∀ A B C : ℂ, ‖A + (B + C)‖ ≤ ‖A‖ + (‖B‖ + ‖C‖) := fun A B C =>
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    refine (tri _ _ _).trans ?_
    have := add_le_add hn1 (add_le_add (hcomp.trans hc') htail')
    linarith
  have hΦ : ‖ouRep D.ha (D.inv z g) x‖ ≤ 36416 * q := hY0
  rw [r3]
  have := add_le_add hΦ hF
  linarith

end ScalarData

end ThermoBlowup.AgmonScalar
