/-
Copyright (c) 2026. All rights reserved.

# Reality of the pocket remainders on the real axis (`pocketv4:outer`)

The Kummer coefficients, the even series solutions and the shooting quotients have real
coefficients when the parameter is real; the recessive logarithmic derivative is a limit of
real shooting quotients. Hence `ε₁(b)`, `ε₂(b)` of `(pocketv4:outerformula)` are real for real
`b` on the annulus (`pocket_remainders_real`).
-/
import ThermoBlowup.PocketWinding

open Real Set Filter Topology Metric Complex

namespace ThermoBlowup

lemma im_tsum_eq_zero {f : ℕ → ℂ} (h : ∀ n, (f n).im = 0) : (∑' n, f n).im = 0 := by
  by_cases hs : Summable f
  · rw [Complex.im_tsum hs]; simp [h]
  · rw [tsum_eq_zero_of_not_summable hs]; simp

lemma im_mul_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

lemma im_div_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z / w).im = 0 := by
  simp [Complex.div_im, hz, hw]

lemma im_add_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z + w).im = 0 := by
  simp [hz, hw]

lemma im_sub_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z - w).im = 0 := by
  simp [hz, hw]

lemma im_ofReal_pow (x : ℝ) (n : ℕ) : ((x : ℂ) ^ n).im = 0 := by
  rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _

lemma kumCoef_im (β : ℝ) (n : ℕ) : (kumCoef (β : ℂ) n).im = 0 := by
  induction n with
  | zero => simp [kumCoef]
  | succ n ih =>
    rw [kumCoef_succ]
    exact im_div_eq_zero (im_mul_eq_zero ih (by simp)) (by simp)

lemma kumM_im (β s : ℝ) : (kumM (β : ℂ) s).im = 0 := by
  unfold kumM
  exact im_tsum_eq_zero fun n => im_mul_eq_zero (kumCoef_im β n) (im_ofReal_pow s n)

lemma kumM1_im (β s : ℝ) : (kumM1 (β : ℂ) s).im = 0 := by
  unfold kumM1
  exact im_tsum_eq_zero fun n =>
    im_mul_eq_zero (im_mul_eq_zero (kumCoef_im β (n + 1)) (by simp)) (im_ofReal_pow s n)

lemma serCoef_im (d a : ℝ) (p : ℕ) (l : ℝ) (n : ℕ) : (serCoef d a p (l : ℂ) n).im = 0 := by
  induction n with
  | zero => simp [serCoef_zero]
  | succ n ih =>
    rw [serCoef_succ]
    exact im_div_eq_zero (im_mul_eq_zero (by simp) ih) (by simp)

lemma serSol_im (d a : ℝ) (p : ℕ) (l x : ℝ) : (serSol d a p (l : ℂ) x).im = 0 := by
  unfold serSol
  exact im_tsum_eq_zero fun n => im_mul_eq_zero (serCoef_im d a p l n) (im_ofReal_pow x _)

lemma serSol1_im (d a : ℝ) (p : ℕ) (l x : ℝ) : (serSol1 d a p (l : ℂ) x).im = 0 := by
  unfold serSol1
  exact im_tsum_eq_zero fun n =>
    im_mul_eq_zero (serCoef_im d a p l n) (im_mul_eq_zero (by simp) (im_ofReal_pow x _))

lemma rootQ_im {a d l x : ℝ} (hw : 0 ≤ (a * x) ^ 2 + 4 * d * l) :
    (rootQ a d (l : ℂ) x).im = 0 := by
  unfold rootQ rootW
  have e : (((a * x) ^ 2 : ℝ) : ℂ) + 4 * d * (l : ℂ) = (((a * x) ^ 2 + 4 * d * l : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hw]
  exact Complex.ofReal_im _

lemma rootVmd_im {a d l x : ℝ} (hw : 0 ≤ (a * x) ^ 2 + 4 * d * l) :
    (rootVmd a d (l : ℂ) x).im = 0 := by
  unfold rootVmd
  exact im_div_eq_zero (im_sub_eq_zero (by simp) (rootQ_im hw)) (by simp)

lemma shG_im {d a l X t : ℝ} (hw : 0 ≤ (a * X) ^ 2 + 4 * d * l) :
    (shG d a (l : ℂ) X t).im = 0 := by
  have hV := rootVmd_im (d := d) hw
  unfold shG
  exact im_add_eq_zero
    (im_mul_eq_zero (im_sub_eq_zero (serSol1_im _ _ _ _ _) (im_mul_eq_zero hV (serSol_im _ _ _ _ _)))
      (serSol_im _ _ _ _ _))
    (im_mul_eq_zero (im_sub_eq_zero (im_mul_eq_zero hV (serSol_im _ _ _ _ _)) (serSol1_im _ _ _ _ _))
      (serSol_im _ _ _ _ _))

lemma shG1_im {d a l X t : ℝ} (hw : 0 ≤ (a * X) ^ 2 + 4 * d * l) :
    (shG1 d a (l : ℂ) X t).im = 0 := by
  have hV := rootVmd_im (d := d) hw
  unfold shG1
  exact im_add_eq_zero
    (im_mul_eq_zero (im_sub_eq_zero (serSol1_im _ _ _ _ _) (im_mul_eq_zero hV (serSol_im _ _ _ _ _)))
      (serSol1_im _ _ _ _ _))
    (im_mul_eq_zero (im_sub_eq_zero (im_mul_eq_zero hV (serSol_im _ _ _ _ _)) (serSol1_im _ _ _ _ _))
      (serSol1_im _ _ _ _ _))

lemma shU_im {d a l X₁ X : ℝ} (hw : 0 ≤ (a * X) ^ 2 + 4 * d * l) :
    (shU d a (l : ℂ) X₁ X).im = 0 := by
  unfold shU
  exact im_div_eq_zero (shG1_im hw) (shG_im hw)

/-- The recessive logarithmic derivative is real for real `λ` in the low disc. -/
lemma recUlow_im {d a X₁ l : ℝ} (ha : 0 < a) (hd : 0 < d) (hX₁ : 0 < X₁)
    (haX : 200 * d ≤ a * X₁ ^ 2) (hl : 32 * d * ‖(l : ℂ)‖ ≤ (a * X₁) ^ 2) :
    (recUlow d a X₁ (l : ℂ)).im = 0 := by
  obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
    recessive_exists_low (lam := (l : ℂ)) ha hd hX₁ haX hl
  have hT := shU_tendsto_low ha hd hX₁ haX hl hm hm1 hodem (fun x _ => hmnz x) hmb
  rw [← recUlow_eq ha hd hX₁ haX hl hm hm1 hodem (fun x _ => hmnz x) hmb] at hT
  have hT' : Tendsto (fun n : ℕ => (shU d a (l : ℂ) X₁ (X₁ + n)).im) atTop
      (𝓝 (recUlow d a X₁ (l : ℂ)).im) := (Complex.continuous_im.tendsto _).comp hT
  have hl' : 32 * d * |l| ≤ (a * X₁) ^ 2 := by
    rwa [Complex.norm_real, Real.norm_eq_abs] at hl
  have h0 : ∀ n : ℕ, (shU d a (l : ℂ) X₁ (X₁ + n)).im = 0 := by
    intro n
    apply shU_im
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (a * X₁) ^ 2 ≤ (a * (X₁ + n)) ^ 2 := by
      have k : a * X₁ ≤ a * (X₁ + n) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      have k0 : 0 ≤ a * X₁ := (mul_pos ha hX₁).le
      nlinarith
    have h2 : d * (-|l|) ≤ d * l := mul_le_mul_of_nonneg_left (neg_abs_le l) hd.le
    nlinarith [abs_nonneg l]
  have hc : (fun n : ℕ => (shU d a (l : ℂ) X₁ (X₁ + n)).im) = fun _ => 0 := funext h0
  rw [hc] at hT'
  exact tendsto_nhds_unique hT' tendsto_const_nhds

lemma recU1_im {a l : ℝ} (ha : 200 ≤ a) (hl : ((l : ℝ) : ℂ) ∈ lowDisc 1 a 1) :
    (recU1 a (l : ℂ)).im = 0 := by
  rw [recU1_eq_recUlow]
  have ha0 : 0 < a := by linarith
  have hl' : 32 * 1 * ‖(l : ℂ)‖ < (a * 1) ^ 2 := hl
  exact recUlow_im ha0 one_pos one_pos (by norm_num; linarith) hl'.le

/-- `ε₁(b)` is real for real `b` (and real `a, ν, μ`). -/
theorem pocketEps1_im (a ν μ β : ℝ) : (pocketEps1 a ν μ (β : ℂ)).im = 0 := by
  have hbμ : (β : ℂ) - μ / (2 * a) = ((β - μ / (2 * a) : ℝ) : ℂ) := by push_cast; ring
  unfold pocketEps1 pkEps1
  rw [hbμ]
  have hX₁ : ((a : ℂ) * kumM1 (β : ℂ) (a / 2) / kumM (β : ℂ) (a / 2)).im = 0 :=
    im_div_eq_zero (im_mul_eq_zero (by simp) (kumM1_im _ _)) (kumM_im _ _)
  have hXν : (((a / ν : ℝ) : ℂ) * kumM1 ((β - μ / (2 * a) : ℝ) : ℂ) (a / (2 * ν)) /
      kumM ((β - μ / (2 * a) : ℝ) : ℂ) (a / (2 * ν))).im = 0 :=
    im_div_eq_zero (im_mul_eq_zero (by simp) (kumM1_im _ _)) (kumM_im _ _)
  refine im_sub_eq_zero (im_div_eq_zero (im_sub_eq_zero (im_div_eq_zero (im_mul_eq_zero
    (im_sub_eq_zero (im_sub_eq_zero hXν hX₁) (by simp)) (by simp)) (by simp)) (by simp))
    (im_mul_eq_zero (Complex.ofReal_im _) (by simp))) (by simp)

/-- `ε₂(b)` is real for real `b` with `2ab - a` in the recessive disc. -/
theorem pocketEps2_im {a β : ℝ} (ha : 200 ≤ a) (hl : 2 * (a : ℂ) * β - a ∈ lowDisc 1 a 1) :
    (pocketEps2 a (β : ℂ)).im = 0 := by
  have e : 2 * (a : ℂ) * β - a = ((2 * a * β - a : ℝ) : ℂ) := by push_cast; ring
  unfold pocketEps2 pkEps2
  rw [e] at hl ⊢
  have hX₁ : ((a : ℂ) * kumM1 (β : ℂ) (a / 2) / kumM (β : ℂ) (a / 2)).im = 0 :=
    im_div_eq_zero (im_mul_eq_zero (by simp) (kumM1_im _ _)) (kumM_im _ _)
  have hT := recU1_im ha hl
  refine im_sub_eq_zero (im_div_eq_zero (im_mul_eq_zero (im_sub_eq_zero hX₁
    (im_add_eq_zero hT (by simp))) (by simp)) (im_mul_eq_zero (by simp) (by simp))) (by simp)

/-- **Lemma `pocketv4:outer`: the remainders are real on the real portions of the annulus.** -/
theorem pocket_remainders_real {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ β : ℝ,
      2 ≤ |β| * kumG (a / 2) → |β| * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν) →
      (pocketEps1 a ν μ β).im = 0 ∧ (pocketEps2 a β).im = 0 := by
  obtain ⟨A₀, C, hA₀, hC, hform⟩ := pocket_outer_formula hν1 hν2
  refine ⟨max A₀ 200, fun a ha μ hμ0 hμE β hb1 hb2 => ⟨pocketEps1_im a ν μ β, ?_⟩⟩
  have haA₀ : A₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha200 : 200 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have hnb : ‖(β : ℂ)‖ = |β| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hμ2 : μ ≤ 2 * ‖(β : ℂ)‖ := by
    rw [hnb]
    have k : μ * kumG (a / 2) ≤ 2 * |β| * kumG (a / 2) := by linarith
    exact le_of_mul_le_mul_right k hEp
  obtain ⟨⟨-, -, h3, -, -⟩, -, -, -⟩ :=
    hform a haA₀ β μ (by rw [hnb]; exact hb1) (by rw [hnb]; exact hb2) hμ0 hμ2
  exact pocketEps2_im ha200 h3

end ThermoBlowup
