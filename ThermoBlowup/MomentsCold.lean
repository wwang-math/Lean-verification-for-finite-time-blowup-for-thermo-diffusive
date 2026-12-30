/-
# Proposition `momv4:theorem`, equation `momv4:cold`

`∫_{c₀-P}^0 (1 + |η|)²|q_β - q₀| dη + ∫_{-∞}^{c₀-P}(1 + |η|)²q₀ dη → 0` for the constructed family.
On the middle portion the actual profile is compared pointwise with the ideal one
(`mid_compare`: `|f - ϑ(η)|, |q_β - q₀(η)| ≤ 10³⁰εZ`); on the cold portion both `q_β ≤ 4q` and
`q₀(η) ≤ ½e^{-c₀}e^η` are small, and `∫_{-∞}^X (1 - η)²e^η = (X² - 4X + 5)e^X`.
-/
import ThermoBlowup.MomentsTail

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- `ϑ` is `1`-Lipschitz (`-1 ≤ ϑ' ≤ 0`). -/
lemma innerTheta_lip (x y : ℝ) : |innerTheta x - innerTheta y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, x ≤ y → |innerTheta x - innerTheta y| ≤ y - x := by
    intro x y hxy
    have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun t => -t) (φ' := fun _ => -1)
      (ψ := innerTheta) (ψ' := fun t => -√(innerF (innerTheta t))) hxy
      (fun t _ => hasDerivAt_neg t)
      (fun t _ => hasDerivAt_innerTheta t) (fun t _ => neg_one_le_dtheta t)
    have h2 := sub_le_sub_of_hasDerivAt_le (φ := innerTheta)
      (φ' := fun t => -√(innerF (innerTheta t))) (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hxy
      (fun t _ => hasDerivAt_innerTheta t) (fun t _ => hasDerivAt_const t 0)
      (fun t _ => by have := Real.sqrt_nonneg (innerF (innerTheta t)); linarith)
    simp only [sub_self] at h2
    rw [abs_le]; constructor <;> linarith
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith [key x y h]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact key y x h

/-- `|e^a - e^b| ≤ e^c|a - b|` for `a, b ≤ c`. -/
lemma abs_exp_sub_exp_le' {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    |exp a - exp b| ≤ exp c * |a - b| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ c → |exp a - exp b| ≤ exp c * |a - b| := by
    intro a b h hb
    have h1 : exp a ≤ exp b := exp_le_exp.mpr h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have h2 : exp b * (1 - exp (a - b)) ≤ exp b * (b - a) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos b).le
      have := Real.add_one_le_exp (a - b); linarith
    have e : exp b * exp (a - b) = exp a := by rw [← exp_add]; congr 1; ring
    have h3 : exp b * (b - a) ≤ exp c * (b - a) :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) (by linarith)
    have e2 : exp b * (1 - exp (a - b)) = exp b - exp a := by rw [mul_sub, mul_one, e]
    linarith
  rcases le_total a b with h | h
  · exact key a b h hb
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a h ha

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

set_option maxHeartbeats 4000000 in
/-- **The middle portion compared with the ideal profile in the variable `η = c₀ + P(ξ - 1)`**:
`|f - ϑ(η)| ≤ 10³⁰εZ` and `|e^w/(νP²) - q₀(η)| ≤ 10³⁰εZ` on `(ℓ, R]`. -/
lemma mid_compare (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmF K K' β ν y ξ - innerTheta (innerC0 + P * (ξ - 1))| ≤
        10 ^ 30 * asmEps K K' β ν * cutZ β ∧
      |exp (asmW K K' β ν y ξ) / (ν * P ^ 2) - innerQ (innerC0 + P * (ξ - 1))| ≤
        10 ^ 30 * asmEps K K' β ν * cutZ β := by
  obtain ⟨Δ, hf, hΔ, hd⟩ := F.mid ξ h1 h2
  have ht := F.t_small
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hc := innerC0_bounds
  have hρ' := abs_le.mp hρ
  set ε := asmEps K K' β ν with hεdef
  set Z := cutZ β with hZdef
  set Pb := Pstar y.2.2.2.1 with hPbdef
  -- `|P_b/P - 1| ≤ 2t`
  have hr : |Pb / P - 1| ≤ 2 * (10 ^ 28 * ε) := by
    have hPP : 99 / 100 * Pb ≤ P := by
      have : 99 / 100 ≤ P / Pb := by linarith
      rwa [le_div_iff₀ hPb] at this
    have e : Pb / P - 1 = -(P / Pb - 1) * (Pb / P) := by field_simp; ring
    have hq2 : Pb / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith
    rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hPb hP)]
    calc |P / Pb - 1| * (Pb / P) ≤ 10 ^ 28 * ε * 2 :=
          mul_le_mul hρ hq2 (div_pos hPb hP).le (by positivity)
      _ = 2 * (10 ^ 28 * ε) := by ring
  have hr' := abs_le.mp hr
  -- `ζ ∈ [-Z, Z]` and `|η - c₀| ≤ 2Z`
  set ζ := innerC0 + Pb * (ξ - 1) with hζ
  set η := innerC0 + P * (ξ - 1) with hη
  have hζZ : |ζ - innerC0| ≤ Z + 5 / 4 := by
    have hℓ := F.hηℓ
    have hR := F.hηR
    have a1 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1.le 1) hPb.le
    have a2 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) hPb.le
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  have hηc : η - innerC0 = (P / Pb) * (ζ - innerC0) := by rw [hη, hζ]; field_simp; ring
  have hηZ : |η - innerC0| ≤ 2 * Z + 3 := by
    rw [hηc, abs_mul, abs_of_pos (div_pos hP hPb)]
    have : P / Pb ≤ 1 + 1 / 10 ^ 5 := by linarith
    have := mul_le_mul this hζZ (abs_nonneg _) (by norm_num)
    linarith
  have hζη : |ζ - η| ≤ 2 * (10 ^ 28 * ε) * (2 * Z + 3) := by
    have e : ζ - η = (Pb / P - 1) * (η - innerC0) := by rw [hη, hζ]; field_simp; ring
    rw [e, abs_mul]
    exact mul_le_mul hr hηZ (abs_nonneg _) (by positivity)
  -- `|f - ϑ(η)|`
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * ε) := F.hlam
  have hs : |y.2.1| ≤ 30 * (10 ^ 25 * ε * Z) := F.hs
  have hzE : zEps y.2.2.2.1 Pb Z ≤ 32 * ε := F.hzEps
  have h7 : zEps y.2.2.2.1 Pb Z * Z ≤ 32 * ε * Z := mul_le_mul_of_nonneg_right hzE (by linarith)
  have hzE0 : 0 ≤ zEps y.2.2.2.1 Pb Z := by
    unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
    positivity
  have hζabs : |ζ| ≤ Z + 3 := by
    have := abs_sub_abs_le_abs_sub ζ innerC0
    have : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    linarith
  have harg : |y.1 * (ζ + Δ - y.2.1) - η| ≤ 2 * 10 ^ 29 * (ε * Z) := by
    have e : y.1 * (ζ + Δ - y.2.1) - η = (y.1 - 1) * ζ + (ζ - η) + y.1 * (Δ - y.2.1) := by ring
    rw [e]
    have b1 : |(y.1 - 1) * ζ| ≤ 40 * (10 ^ 25 * ε) * (Z + 3) := by
      rw [abs_mul]; exact mul_le_mul hlam hζabs (abs_nonneg _) (by positivity)
    have b2 : |y.1 * (Δ - y.2.1)| ≤ 11 / 10 * (|Δ| + |y.2.1|) := by
      rw [abs_mul, abs_of_pos (by linarith [hl.1])]
      exact mul_le_mul hl.2 (abs_sub _ _) (abs_nonneg _) (by norm_num)
    have b3 := abs_add_le ((y.1 - 1) * ζ + (ζ - η)) (y.1 * (Δ - y.2.1))
    have b4 := abs_add_le ((y.1 - 1) * ζ) (ζ - η)
    have e1 : 40 * (10 ^ 25 * ε) * (Z + 3) = 40 * 10 ^ 25 * (ε * Z) + 120 * 10 ^ 25 * ε := by ring
    have e2 : 2 * (10 ^ 28 * ε) * (2 * Z + 3) = 4 * 10 ^ 28 * (ε * Z) + 6 * 10 ^ 28 * ε := by ring
    have e3 : 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 Pb Z * Z =
        70 * (3 * 10 ^ 9 + 5) * (zEps y.2.2.2.1 Pb Z * Z) := by ring
    have e4 : 30 * (10 ^ 25 * ε * Z) = 30 * 10 ^ 25 * (ε * Z) := by ring
    have e5 : 32 * ε * Z = 32 * (ε * Z) := by ring
    have hεεZ : ε ≤ ε * Z := le_mul_of_one_le_right hε0.le hZ1
    linarith
  have hF1 : |asmF K K' β ν y ξ - innerTheta η| ≤ 2 * 10 ^ 29 * (ε * Z) := by
    rw [hf]
    have e : innerC0 + Pb * (ξ - 1) + Δ - y.2.1 = ζ + Δ - y.2.1 := by rw [hζ]
    rw [e]
    exact (innerTheta_lip _ _).trans harg
  refine ⟨by nlinarith [hε0, hZ1], ?_⟩
  -- the temperature
  set d := asmW K K' β ν y ξ - log (ν * Pb ^ 2 / 2) + asmF K K' β ν y ξ with hddef
  have hd' : |d - 2 * log y.1| ≤ 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 Pb Z := by
    have e : d - 2 * log y.1 = asmW K K' β ν y ξ - (log (ν * Pb ^ 2 / 2) -
        asmF K K' β ν y ξ) - 2 * log y.1 := by rw [hddef]; ring
    rw [e]; exact hd
  have hlog : |log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  have hdabs : |d| ≤ 10 ^ 28 * (ε * Z) := by
    have h1' := abs_sub_abs_le_abs_sub d (2 * log y.1)
    have hεεZ : ε ≤ ε * Z := le_mul_of_one_le_right hε0.le hZ1
    have : zEps y.2.2.2.1 Pb Z ≤ 32 * ε * Z := by
      have := le_mul_of_one_le_right hzE0 hZ1
      linarith
    have e : |2 * log y.1| = 2 * |log y.1| := by rw [abs_mul]; norm_num
    linarith
  have hfpos := F.fpos ξ (by linarith [F.hℓ0])
  have hdsmall : d ≤ 1 / 100 := by
    have := le_abs_self d
    have : 10 ^ 28 * (ε * Z) ≤ 1 / 100 := by linarith
    linarith
  have hew : exp (asmW K K' β ν y ξ) / (ν * P ^ 2) =
      (Pb / P) ^ 2 * (exp (d - asmF K K' β ν y ξ) / 2) := by
    have e : asmW K K' β ν y ξ = log (ν * Pb ^ 2 / 2) + (d - asmF K K' β ν y ξ) := by
      rw [hddef]; ring
    rw [e, exp_add, exp_log (by positivity)]
    field_simp
  rw [hew]
  unfold innerQ
  have hE1 : exp (d - asmF K K' β ν y ξ) ≤ 2 := by
    have : exp (d - asmF K K' β ν y ξ) ≤ exp (1 / 100) := exp_le_exp.mpr (by linarith)
    have h2' : exp (1 / 100 : ℝ) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 100) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    linarith
  have hθ0 : -innerTheta η ≤ 1 / 100 := by have := innerTheta_pos η; linarith
  have hdiff : |exp (d - asmF K K' β ν y ξ) - exp (-innerTheta η)| ≤
      2 * (10 ^ 28 * (ε * Z) + 2 * 10 ^ 29 * (ε * Z)) := by
    have h3 := abs_exp_sub_exp_le' (a := d - asmF K K' β ν y ξ) (b := -innerTheta η) (c := 1 / 100)
      (by linarith) hθ0
    have h2' : exp (1 / 100 : ℝ) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 100) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have h4 : |d - asmF K K' β ν y ξ - -innerTheta η| ≤ 10 ^ 28 * (ε * Z) + 2 * 10 ^ 29 * (ε * Z) := by
      have e : d - asmF K K' β ν y ξ - -innerTheta η = d - (asmF K K' β ν y ξ - innerTheta η) := by
        ring
      rw [e]
      have := abs_sub d (asmF K K' β ν y ξ - innerTheta η)
      linarith
    calc |exp (d - asmF K K' β ν y ξ) - exp (-innerTheta η)|
        ≤ exp (1 / 100) * |d - asmF K K' β ν y ξ - -innerTheta η| := h3
      _ ≤ 2 * (10 ^ 28 * (ε * Z) + 2 * 10 ^ 29 * (ε * Z)) :=
          mul_le_mul h2' h4 (abs_nonneg _) (by norm_num)
  have hsq : |(Pb / P) ^ 2 - 1| ≤ 6 * (10 ^ 28 * ε) := by
    have e : (Pb / P) ^ 2 - 1 = (Pb / P - 1) * (Pb / P + 1) := by ring
    rw [e, abs_mul]
    have : |Pb / P + 1| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    calc |Pb / P - 1| * |Pb / P + 1| ≤ 2 * (10 ^ 28 * ε) * 3 :=
          mul_le_mul hr this (abs_nonneg _) (by positivity)
      _ = 6 * (10 ^ 28 * ε) := by ring
  have e : (Pb / P) ^ 2 * (exp (d - asmF K K' β ν y ξ) / 2) - exp (-innerTheta η) / 2 =
      ((Pb / P) ^ 2 - 1) * (exp (d - asmF K K' β ν y ξ) / 2) +
        (exp (d - asmF K K' β ν y ξ) - exp (-innerTheta η)) / 2 := by ring
  rw [e]
  have b1 : |((Pb / P) ^ 2 - 1) * (exp (d - asmF K K' β ν y ξ) / 2)| ≤ 6 * (10 ^ 28 * ε) * 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < exp (d - asmF K K' β ν y ξ) / 2)]
    exact mul_le_mul hsq (by linarith) (by positivity) (by linarith)
  have b2 : |(exp (d - asmF K K' β ν y ξ) - exp (-innerTheta η)) / 2| ≤
      (10 ^ 28 * (ε * Z) + 2 * 10 ^ 29 * (ε * Z)) := by
    rw [abs_div, abs_two]; linarith
  have b3 := abs_add_le (((Pb / P) ^ 2 - 1) * (exp (d - asmF K K' β ν y ξ) / 2))
    ((exp (d - asmF K K' β ν y ξ) - exp (-innerTheta η)) / 2)
  have hεεZ : ε ≤ ε * Z := le_mul_of_one_le_right hε0.le hZ1
  have e6 : 10 ^ 30 * ε * Z = 10 ^ 30 * (ε * Z) := by ring
  linarith

end AsmFacts


/-! ### The exponential tail on `(-∞, X]` -/

/-- `G(η) = (η² - 4η + 5)e^η`, a primitive of `(1 - η)²e^η`. -/
noncomputable def tailG (η : ℝ) : ℝ := (η ^ 2 - 4 * η + 5) * exp η

lemma hasDerivAt_tailG (η : ℝ) : HasDerivAt tailG ((1 - η) ^ 2 * exp η) η := by
  have h1 : HasDerivAt (fun η : ℝ => η ^ 2 - 4 * η + 5) (2 * η - 4) η := by
    have := ((hasDerivAt_pow 2 η).sub ((hasDerivAt_id η).const_mul 4)).add_const 5
    simpa using this
  have h := h1.mul (Real.hasDerivAt_exp η)
  unfold tailG
  convert h using 1; ring

lemma tailG_nonneg (η : ℝ) : 0 ≤ tailG η := by
  unfold tailG
  have : 0 ≤ η ^ 2 - 4 * η + 5 := by nlinarith [sq_nonneg (η - 2)]
  positivity

lemma tailG_mono {a b : ℝ} (hab : a ≤ b) : tailG a ≤ tailG b := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := tailG) (ψ' := fun η => (1 - η) ^ 2 * exp η) hab
    (fun t _ => hasDerivAt_const t 0) (fun t _ => hasDerivAt_tailG t)
    (fun t _ => by positivity)
  simp only [sub_self] at h
  linarith

lemma tendsto_tailG_atBot : Tendsto tailG atBot (𝓝 0) := by
  have h5 := (tendsto_poly_exp_atBot).const_mul 5
  rw [mul_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
    (Filter.Eventually.of_forall tailG_nonneg) ?_
  filter_upwards [eventually_le_atBot 0] with η hη
  unfold tailG
  rw [abs_of_nonpos hη]
  have : η ^ 2 - 4 * η + 5 ≤ 5 * (1 + -η) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right this (exp_pos η).le
  linarith

/-- `∫_{-∞}^X (1 - η)²e^η = G(X)`, and the integrand is integrable there. -/
lemma poly_exp_Iic (X : ℝ) : IntegrableOn (fun η => (1 - η) ^ 2 * exp η) (Iic X) ∧
    ∫ η in Iic X, (1 - η) ^ 2 * exp η = tailG X := by
  have hc : Continuous fun η : ℝ => (1 - η) ^ 2 * exp η := by fun_prop
  have hint : IntegrableOn (fun η => (1 - η) ^ 2 * exp η) (Iic X) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (tailG X) X (a := fun i => i)
      (l := atBot) (fun i => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_le_atBot X] with i hi
    have e : ∫ η in i..X, ‖(1 - η) ^ 2 * exp η‖ = ∫ η in i..X, (1 - η) ^ 2 * exp η :=
      intervalIntegral.integral_congr (fun η _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ => hasDerivAt_tailG η)
      (hc.intervalIntegrable _ _)]
    linarith [tailG_nonneg i]
  refine ⟨hint, ?_⟩
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun η _ => hasDerivAt_tailG η) hint
    tendsto_tailG_atBot]
  ring

/-- `q₀(η) ≤ ½e^{-c₀}e^η` for `η ≤ 0`. -/
lemma innerQ_le_exp {η : ℝ} (hη : η ≤ 0) : innerQ η ≤ exp (-innerC0) / 2 * exp η := by
  unfold innerQ
  have := exp_neg_innerTheta_le hη
  linarith

lemma continuous_innerQ : Continuous innerQ := by
  unfold innerQ; have := continuous_innerTheta; fun_prop


namespace AsmFacts

set_option maxHeartbeats 8000000 in
/-- **`momv4:cold`, quantitatively**: if `|P/P_b - 1| ≤ 10²⁸ε`, then
`∫_{c₀-P}^0 (1 + |η|)²|q_β - q₀| + ∫_{-∞}^{c₀-P}(1 + |η|)²q₀ ≤ 4q(P + 3)²P + e^{-c₀}G(η_ℓ) +
10³⁰εZ(Z + 4)²(Z + 3)`, `η_ℓ = c₀ + P(ℓ - 1)`. -/
theorem mom_cold_pieces (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    (∫ η in (innerC0 - P)..0, (1 + |η|) ^ 2 * |momQ K K' β ν y P η - innerQ η|) +
        ∫ η in Iic (innerC0 - P), (1 + |η|) ^ 2 * innerQ η ≤
      4 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) * (P + 3) ^ 2 * P +
        exp (-innerC0) * tailG (innerC0 + P * (aEll β y - 1)) +
        10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2 * (cutZ β + 3) := by
  have ht := F.t_small
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hc := innerC0_bounds
  have hρ' := abs_le.mp hρ
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  have hPZ := F.Pb_ge_Z
  set ηℓ := innerC0 + P * (aEll β y - 1) with hηℓdef
  have hℓe : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
  have hr0 : 0 < P / Pstar y.2.2.2.1 := div_pos hP hPb
  have hr1 : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by rw [div_le_iff₀ hPb]; linarith
  have hr2 : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by rw [le_div_iff₀ hPb]; linarith
  have hηℓe : ηℓ = innerC0 - P / Pstar y.2.2.2.1 * (cutZ β + innerC0) := by
    rw [hηℓdef, hℓe]; field_simp; ring
  have hZc : 0 ≤ cutZ β + innerC0 := by linarith [hc.1]
  obtain ⟨hεZ, -⟩ := F.eps_tiny
  have ht1 : P / Pstar y.2.2.2.1 ≤ 1 + 10 ^ 28 * asmEps K K' β ν := by
    rw [div_le_iff₀ hPb]
    have := mul_le_mul_of_nonneg_right (le_of_lt (by linarith : P / Pstar y.2.2.2.1 <
      1 + 10 ^ 28 * asmEps K K' β ν + 1)) hPb.le
    have h := (abs_le.mp hρ).2
    have h2 : P / Pstar y.2.2.2.1 ≤ 1 + 10 ^ 28 * asmEps K K' β ν := by linarith
    rwa [div_le_iff₀ hPb] at h2
  have ht2 : 1 - 10 ^ 28 * asmEps K K' β ν ≤ P / Pstar y.2.2.2.1 := by linarith
  have htZ : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤ 1 := by
    have : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * cutZ β + 10 ^ 28 * asmEps K K' β ν := by
      have := mul_le_mul_of_nonneg_left (by linarith [hc.2] : cutZ β + innerC0 ≤ cutZ β + 1)
        (by positivity : (0 : ℝ) ≤ 10 ^ 28 * asmEps K K' β ν)
      linarith
    have e : 10 ^ 28 * asmEps K K' β ν * cutZ β = 1000 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
      ring
    linarith
  have hηℓ2 : ηℓ ≤ 0 := by
    rw [hηℓe]
    have := mul_le_mul_of_nonneg_right hr2 hZc
    nlinarith [hc.2]
  have hηℓ3 : -(cutZ β + 3) ≤ ηℓ := by
    rw [hηℓe]
    have := mul_le_mul_of_nonneg_right ht1 hZc
    have e : (1 + 10 ^ 28 * asmEps K K' β ν) * (cutZ β + innerC0) =
        (cutZ β + innerC0) + 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) := by ring
    linarith [hc.1]
  have hηℓ1 : innerC0 - P ≤ ηℓ := by
    rw [hηℓe]
    have h1 : P / Pstar y.2.2.2.1 * (cutZ β + innerC0) ≤ P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hPb]
      have := mul_le_mul_of_nonneg_left (by linarith : cutZ β + innerC0 ≤ Pstar y.2.2.2.1) hP.le
      linarith
    linarith
  -- the point `x(η)`
  have hx : ∀ η, innerC0 + P * ((1 + (η - innerC0) / P) - 1) = η := by
    intro η; field_simp; ring
  -- continuity of the integrand
  have hcw : ContinuousOn (fun η => momQ K K' β ν y P η) (Icc (innerC0 - P) 0) := by
    intro η hη
    have hx0 : 0 ≤ 1 + (η - innerC0) / P := by
      have : -1 ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith [hη.1]
      linarith
    have hf : ContinuousAt (fun η : ℝ => 1 + (η - innerC0) / P) η := by fun_prop
    have hw : ContinuousAt (asmW K K' β ν y) (1 + (η - innerC0) / P) :=
      (F.ode _ hx0).2.2.1.continuousAt
    have h2 : ContinuousAt (fun η => asmW K K' β ν y (1 + (η - innerC0) / P)) η :=
      ContinuousAt.comp (g := asmW K K' β ν y) (f := fun η => 1 + (η - innerC0) / P) hw hf
    exact ((Real.continuous_exp.continuousAt.comp h2).div_const (ν * P ^ 2)).continuousWithinAt
  set f : ℝ → ℝ := fun η => (1 + |η|) ^ 2 * |momQ K K' β ν y P η - innerQ η| with hfdef
  have hc1 : Continuous fun η : ℝ => (1 + |η|) ^ 2 := (continuous_const.add continuous_abs).pow 2
  have hcf : ContinuousOn f (Icc (innerC0 - P) 0) :=
    hc1.continuousOn.mul ((hcw.sub continuous_innerQ.continuousOn).abs)
  have hfe : ∀ η, f η = (1 + |η|) ^ 2 * |momQ K K' β ν y P η - innerQ η| := fun η => rfl
  have hf0 : ∀ η, 0 ≤ f η := fun η => by rw [hfe]; positivity
  have hII1 : IntervalIntegrable f volume (innerC0 - P) ηℓ :=
    (hcf.mono (Icc_subset_Icc le_rfl hηℓ2)).intervalIntegrable_of_Icc hηℓ1
  have hII2 : IntervalIntegrable f volume ηℓ 0 :=
    (hcf.mono (Icc_subset_Icc hηℓ1 le_rfl)).intervalIntegrable_of_Icc hηℓ2
  rw [← intervalIntegral.integral_add_adjacent_intervals hII1 hII2]
  set q := coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
  have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- the cold piece
  have hcold : ∫ η in (innerC0 - P)..ηℓ, f η ≤
      4 * q * (P + 3) ^ 2 * P + exp (-innerC0) / 2 * tailG ηℓ := by
    set g : ℝ → ℝ := fun η => 4 * q * (P + 3) ^ 2 + exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η)
      with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hpt : ∀ η ∈ Ioc (innerC0 - P) ηℓ, ‖f η‖ ≤ g η := by
      intro η hη
      have hη0 : η ≤ 0 := hη.2.trans hηℓ2
      set x := 1 + (η - innerC0) / P with hxdef
      have hx0 : 0 ≤ x := by
        have : -1 ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith [hη.1]
        linarith
      have hxℓ : x ≤ aEll β y := by
        have : (η - innerC0) / P ≤ aEll β y - 1 := by
          rw [div_le_iff₀ hP]; linarith [hη.2]
        linarith
      obtain ⟨-, hw, -, -, hwle⟩ := F.cold x ⟨hx0, hxℓ⟩
      have hQ : momQ K K' β ν y P η ≤ 4 * q := by
        unfold momQ
        rw [← hxdef, hw]
        have h1 : exp ((cPiece K K' β ν y).2.2.1 x) ≤ exp (cutZ β * y.2.2.2.2) * exp 1 := by
          rw [← exp_add]; apply exp_le_exp.mpr
          have : 800 * β * q ≤ 1 := by
            have hq1 := F.hq
            have hb7 : (10 : ℝ) ^ 7 ≤ β := by
              have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
              linarith [F.hbig]
            have hb := F.hβ
            have h2 : β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 hb.le
            have h3 : β * (10 ^ 4 / β ^ 6) ≤ 1 / 800 := by
              rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp,
                div_le_div_iff₀ (by positivity) (by norm_num)]
              have := pow_le_pow_left₀ (by norm_num) hb7 5
              norm_num at this ⊢; linarith
            linarith
          linarith
        have heθ : exp (cutZ β * y.2.2.2.2) = ν * Pstar y.2.2.2.1 ^ 2 * q := by
          rw [hqdef]; unfold coldQ; field_simp
        rw [heθ] at h1
        rw [div_le_iff₀ (by positivity)]
        have h3 : Pstar y.2.2.2.1 ^ 2 ≤ (1 / (1 - 1 / 10 ^ 5)) ^ 2 * P ^ 2 := by
          rw [← mul_pow]
          apply pow_le_pow_left₀ hPb.le
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num)]; linarith
        have h4 : (1 / (1 - 1 / 10 ^ 5) : ℝ) ^ 2 * 3 ≤ 4 := by norm_num
        have h5 : ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 ≤ ν * ((1 / (1 - 1 / 10 ^ 5)) ^ 2 * P ^ 2) * q * 3 := by
          apply mul_le_mul _ he1 (exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hν0.le) hq0
        have e : ν * ((1 / (1 - 1 / 10 ^ 5)) ^ 2 * P ^ 2) * q * 3 =
            ((1 / (1 - 1 / 10 ^ 5)) ^ 2 * 3) * (q * (ν * P ^ 2)) := by ring
        have h6 : ((1 / (1 - 1 / 10 ^ 5) : ℝ) ^ 2 * 3) * (q * (ν * P ^ 2)) ≤ 4 * (q * (ν * P ^ 2)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        linarith
      have hQ0 : 0 ≤ momQ K K' β ν y P η := by unfold momQ; positivity
      have hq0' : 0 ≤ innerQ η := by unfold innerQ; positivity
      have hqe := innerQ_le_exp hη0
      have habs : |η| ≤ P + 2 := by rw [abs_of_nonpos hη0]; linarith [hη.1, hc.1]
      have h1 : (1 + |η|) ^ 2 ≤ (P + 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 η), hfe]
      have h2 : |momQ K K' β ν y P η - innerQ η| ≤ momQ K K' β ν y P η + innerQ η := by
        rw [abs_le]; constructor <;> linarith
      have h3 : (1 + |η|) ^ 2 * |momQ K K' β ν y P η - innerQ η| ≤
          (1 + |η|) ^ 2 * momQ K K' β ν y P η + (1 + |η|) ^ 2 * innerQ η := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + |η|) ^ 2)
        linarith
      have h4 : (1 + |η|) ^ 2 * momQ K K' β ν y P η ≤ (P + 3) ^ 2 * (4 * q) :=
        mul_le_mul h1 hQ hQ0 (by positivity)
      have h5 : (1 + |η|) ^ 2 * innerQ η ≤ exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η) := by
        rw [abs_of_nonpos hη0]
        have := mul_le_mul_of_nonneg_left hqe (by positivity : (0 : ℝ) ≤ (1 + -η) ^ 2)
        have e : (1 + -η) ^ 2 * (exp (-innerC0) / 2 * exp η) =
            exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η) := by ring
        linarith
      rw [hg]
      linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hηℓ1
      (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
    have hgi : ∫ η in (innerC0 - P)..ηℓ, g η =
        4 * q * (P + 3) ^ 2 * (ηℓ - (innerC0 - P)) +
          exp (-innerC0) / 2 * (tailG ηℓ - tailG (innerC0 - P)) := by
      rw [hg, intervalIntegral.integral_add intervalIntegrable_const (by
        apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun η _ => hasDerivAt_tailG η) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [smul_eq_mul]; ring
    rw [hgi] at hb
    have := le_abs_self (∫ η in (innerC0 - P)..ηℓ, f η)
    rw [Real.norm_eq_abs] at hb
    have h1 : ηℓ - (innerC0 - P) ≤ P := by
      have := mul_nonneg hr0.le hZc
      rw [hηℓe]; linarith
    have h2 := tailG_nonneg (innerC0 - P)
    have h3 : 4 * q * (P + 3) ^ 2 * (ηℓ - (innerC0 - P)) ≤ 4 * q * (P + 3) ^ 2 * P :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ exp (-innerC0) / 2 := by positivity
    have h5 : exp (-innerC0) / 2 * (tailG ηℓ - tailG (innerC0 - P)) ≤ exp (-innerC0) / 2 * tailG ηℓ :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    linarith
  -- the middle piece
  have hmid : ∫ η in ηℓ..0, f η ≤
      10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2 * (cutZ β + 3) := by
    have hpt : ∀ η ∈ Ioc ηℓ 0, ‖f η‖ ≤ 10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2 := by
      intro η hη
      set x := 1 + (η - innerC0) / P with hxdef
      have hxℓ : aEll β y < x := by
        have : aEll β y - 1 < (η - innerC0) / P := by
          rw [lt_div_iff₀ hP]; linarith [hη.1]
        linarith
      have hxR : x ≤ aR β y := by
        have h1 : Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β - innerC0 := by linarith [F.hηR]
        have h2 : (η - innerC0) / P ≤ -innerC0 / P := by
          apply div_le_div_of_nonneg_right (by linarith [hη.2]) hP.le
        have h3 : -innerC0 / P ≤ aR β y - 1 := by
          rw [div_le_iff₀ hP]
          have h4 : aR β y - 1 = (cutZ β - innerC0) / Pstar y.2.2.2.1 := by
            field_simp; linarith
          rw [h4, div_mul_eq_mul_div, le_div_iff₀ hPb]
          have h5 : (cutZ β - innerC0) * P ≥ (cutZ β - innerC0) * ((1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1) :=
            mul_le_mul_of_nonneg_left hPP1 (by linarith [hc.2])
          nlinarith [hc.1, hc.2]
        linarith
      obtain ⟨-, hq⟩ := F.mid_compare hP hρ hxℓ hxR
      rw [hx η] at hq
      have hmq : momQ K K' β ν y P η = exp (asmW K K' β ν y x) / (ν * P ^ 2) := rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 η), hfe, hmq]
      have habs : |η| ≤ cutZ β + 3 := by
        rw [abs_of_nonpos hη.2]; linarith [hη.1]
      have h1 : (1 + |η|) ^ 2 ≤ (cutZ β + 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc (1 + |η|) ^ 2 * |exp (asmW K K' β ν y x) / (ν * P ^ 2) - innerQ η|
          ≤ (cutZ β + 4) ^ 2 * (10 ^ 30 * asmEps K K' β ν * cutZ β) :=
            mul_le_mul h1 hq (abs_nonneg _) (by positivity)
        _ = 10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2 := by ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hηℓ2
      (Filter.Eventually.of_forall hpt) intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    have := le_abs_self (∫ η in ηℓ..0, f η)
    rw [Real.norm_eq_abs] at hb
    have h1 : 0 - ηℓ ≤ cutZ β + 3 := by linarith
    have h2 : (0 - ηℓ) * (10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2) ≤
        (cutZ β + 3) * (10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 4) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by have := F.hε0; positivity)
    nlinarith
  -- the tail
  have htail : ∫ η in Iic (innerC0 - P), (1 + |η|) ^ 2 * innerQ η ≤
      exp (-innerC0) / 2 * tailG (innerC0 - P) := by
    obtain ⟨hint, hval⟩ := poly_exp_Iic (innerC0 - P)
    have hg : IntegrableOn (fun η => exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η))
        (Iic (innerC0 - P)) := hint.const_mul _
    have hpt : ∀ η ∈ Iic (innerC0 - P), (1 + |η|) ^ 2 * innerQ η ≤
        exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η) := by
      intro η hη
      have hη0 : η ≤ 0 := by linarith [mem_Iic.1 hη, hc.2]
      rw [abs_of_nonpos hη0]
      have := mul_le_mul_of_nonneg_left (innerQ_le_exp hη0) (by positivity : (0 : ℝ) ≤ (1 + -η) ^ 2)
      have e : (1 + -η) ^ 2 * (exp (-innerC0) / 2 * exp η) =
          exp (-innerC0) / 2 * ((1 - η) ^ 2 * exp η) := by ring
      linarith
    have hfi : IntegrableOn (fun η => (1 + |η|) ^ 2 * innerQ η) (Iic (innerC0 - P)) := by
      refine hg.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by have := continuous_innerQ; fun_prop))
      · refine (ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun η hη => ?_)
        have hq0 : 0 ≤ innerQ η := by unfold innerQ; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hq0 :
          (0 : ℝ) ≤ (1 + |η|) ^ 2 * innerQ η)]
        exact hpt η hη
    have := setIntegral_mono_on hfi hg measurableSet_Iic hpt
    rw [MeasureTheory.integral_const_mul, hval] at this
    exact this
  have hmono := tailG_mono hηℓ1
  have h4 : 0 ≤ exp (-innerC0) / 2 := by positivity
  have h5 : exp (-innerC0) / 2 * tailG (innerC0 - P) ≤ exp (-innerC0) / 2 * tailG ηℓ :=
    mul_le_mul_of_nonneg_left hmono h4
  linarith

end AsmFacts


namespace AsmFacts

set_option maxHeartbeats 4000000 in
/-- **`momv4:cold`, quantitatively**: the cold moment error is at most `10³²Z⁶/β`. -/
theorem mom_cold_bound (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    (∫ η in (innerC0 - P)..0, (1 + |η|) ^ 2 * |momQ K K' β ν y P η - innerQ η|) +
        ∫ η in Iic (innerC0 - P), (1 + |η|) ^ 2 * innerQ η ≤ 10 ^ 32 * cutZ β ^ 6 / β := by
  refine (F.mom_cold_pieces hP hρ).trans ?_
  have hb := F.hβ
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hc := innerC0_bounds
  have hε0 := F.hε0
  have hPb := F.Pb_pos
  have ht := F.t_small
  have hρ' := abs_le.mp hρ
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ hZ1
    linarith [F.hbig]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  set Z := cutZ β with hZdef
  set q := coldQ ν y.2.2.2.1 (Z * y.2.2.2.2) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  -- `P ≤ βZ - 3`
  have hPβ : P + 3 ≤ β * Z := by
    have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
      have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
      rwa [div_le_iff₀ hPb] at this
    have h1 := (abs_le.mp F.hPβ).2
    have haZ : y.2.2.2.1 ≤ Z / 2 := F.a_le_half_Z
    have h2 : β * y.2.2.2.1 ≤ β * (Z / 2) := mul_le_mul_of_nonneg_left haZ hb.le
    nlinarith
  have hu : Z ^ 3 ≤ Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
  -- the cold reaction term
  have h1 : 4 * q * (P + 3) ^ 2 * P ≤ Z ^ 6 / β := by
    have hP3 : P ≤ β * Z := by linarith
    have h2 : (P + 3) ^ 2 * P ≤ (β * Z) ^ 2 * (β * Z) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hPβ 2) hP3 hP.le (by positivity)
    have h3 : 4 * q * ((P + 3) ^ 2 * P) ≤ 4 * (10 ^ 4 / β ^ 6) * ((β * Z) ^ 2 * (β * Z)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num)) h2 (by positivity) (by positivity)
    have e : 4 * (10 ^ 4 / β ^ 6) * ((β * Z) ^ 2 * (β * Z)) = 4 * 10 ^ 4 * Z ^ 3 / β ^ 3 := by
      field_simp
    have h4 : 4 * 10 ^ 4 * Z ^ 3 / β ^ 3 ≤ Z ^ 6 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have hb2 : 4 * 10 ^ 4 ≤ β ^ 2 := by nlinarith
      have h5 : 4 * 10 ^ 4 * Z ^ 3 * β ≤ Z ^ 3 * β ^ 2 * β := by
        have := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ Z ^ 3 * β)
        nlinarith
      have h6 : Z ^ 3 * β ^ 2 * β ≤ Z ^ 6 * β ^ 3 := by
        have := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ β ^ 3)
        nlinarith
      linarith
    have e2 : 4 * q * (P + 3) ^ 2 * P = 4 * q * ((P + 3) ^ 2 * P) := by ring
    linarith
  -- the ideal tail term
  have h2 : exp (-innerC0) * tailG (innerC0 + P * (aEll β y - 1)) ≤ Z ^ 6 / β := by
    -- `η_ℓ ≤ -Z + 1`
    have hηℓ : innerC0 + P * (aEll β y - 1) ≤ -Z + 1 := by
      have hℓe : aEll β y = 1 - (Z + innerC0) / Pstar y.2.2.2.1 := rfl
      have e : innerC0 + P * (aEll β y - 1) = innerC0 - P / Pstar y.2.2.2.1 * (Z + innerC0) := by
        rw [hℓe]; field_simp; ring
      rw [e]
      have ht2 : 1 - 10 ^ 28 * asmEps K K' β ν ≤ P / Pstar y.2.2.2.1 := by linarith
      have hZc : 0 ≤ Z + innerC0 := by linarith [hc.1]
      have := mul_le_mul_of_nonneg_right ht2 hZc
      obtain ⟨hεZ, -⟩ := F.eps_tiny
      have h5 : 10 ^ 28 * asmEps K K' β ν * (Z + innerC0) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (by linarith [hc.2] : Z + innerC0 ≤ Z + 1)
          (by positivity : (0 : ℝ) ≤ 10 ^ 28 * asmEps K K' β ν)
        have e2 : 10 ^ 28 * asmEps K K' β ν * Z = 1000 * (10 ^ 25 * asmEps K K' β ν * Z) := by ring
        linarith
      have e3 : (1 - 10 ^ 28 * asmEps K K' β ν) * (Z + innerC0) =
          Z + innerC0 - 10 ^ 28 * asmEps K K' β ν * (Z + innerC0) := by ring
      linarith
    have hmono := tailG_mono hηℓ
    have hval : tailG (-Z + 1) = (Z ^ 2 + 2 * Z + 2) * exp 1 * exp (-Z) := by
      unfold tailG
      rw [show (-Z + 1 : ℝ) = 1 + -Z by ring, exp_add]
      ring
    have heZ : exp (-Z) = 1 / β ^ 6 := by
      rw [hZdef]; unfold cutZ
      rw [show -(6 * log β) = -log (β ^ 6) by rw [Real.log_pow]; push_cast; ring, exp_neg,
        exp_log (by positivity), one_div]
    have hec : exp (-innerC0) ≤ 4 := by
      have : exp (-innerC0) ≤ exp (5 / 4) := exp_le_exp.mpr (by linarith [hc.1])
      have h3 : exp (5 / 4 : ℝ) ≤ 4 := by
        have h4 := Real.exp_one_lt_d9
        have h5 : exp (1 / 4 : ℝ) ≤ 1 / (1 - 1 / 4) :=
          (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
        have e : exp (5 / 4 : ℝ) = exp 1 * exp (1 / 4) := by rw [← exp_add]; norm_num
        rw [e]
        have := mul_le_mul h4.le h5 (exp_pos _).le (by norm_num)
        norm_num at this ⊢; linarith
      linarith
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hT : tailG (innerC0 + P * (aEll β y - 1)) ≤ (Z ^ 2 + 2 * Z + 2) * 3 * (1 / β ^ 6) := by
      rw [← heZ]
      calc tailG (innerC0 + P * (aEll β y - 1)) ≤ tailG (-Z + 1) := hmono
        _ = (Z ^ 2 + 2 * Z + 2) * exp 1 * exp (-Z) := hval
        _ ≤ (Z ^ 2 + 2 * Z + 2) * 3 * exp (-Z) := by
            apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
            exact mul_le_mul_of_nonneg_left he1 (by positivity)
    have hT0 := tailG_nonneg (innerC0 + P * (aEll β y - 1))
    have h3 : exp (-innerC0) * tailG (innerC0 + P * (aEll β y - 1)) ≤
        4 * ((Z ^ 2 + 2 * Z + 2) * 3 * (1 / β ^ 6)) :=
      mul_le_mul hec hT hT0 (by norm_num)
    have h4 : 4 * ((Z ^ 2 + 2 * Z + 2) * 3 * (1 / β ^ 6)) ≤ Z ^ 6 / β := by
      have e : 4 * ((Z ^ 2 + 2 * Z + 2) * 3 * (1 / β ^ 6)) = 12 * (Z ^ 2 + 2 * Z + 2) / β ^ 6 := by
        field_simp; norm_num
      rw [e, div_le_div_iff₀ (by positivity) hb]
      have hz2 : 12 * (Z ^ 2 + 2 * Z + 2) ≤ 60 * Z ^ 6 := by
        have : Z ^ 2 ≤ Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
        have : Z ≤ Z ^ 6 := by
          calc Z = Z ^ 1 := (pow_one _).symm
            _ ≤ Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
        have : 1 ≤ Z ^ 6 := one_le_pow₀ hZ1
        linarith
      have hb5 : 60 ≤ β ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) hb7 5
        norm_num at this ⊢; linarith
      have h5 : 12 * (Z ^ 2 + 2 * Z + 2) * β ≤ 60 * Z ^ 6 * β := by nlinarith
      have h6 : 60 * Z ^ 6 * β ≤ Z ^ 6 * β ^ 6 := by
        have := mul_le_mul_of_nonneg_left hb5 (by positivity : (0 : ℝ) ≤ Z ^ 6 * β)
        nlinarith
      linarith
    linarith
  -- the middle term
  have h3 : 10 ^ 30 * asmEps K K' β ν * Z * (Z + 4) ^ 2 * (Z + 3) ≤ 2 * 10 ^ 31 * Z ^ 6 / β := by
    have hεβ : asmEps K K' β ν ≤ 2 * Z ^ 2 / β := F.hεβ
    have hz4 : (Z + 4) ^ 2 * (Z + 3) ≤ (2 * Z) ^ 2 * (2 * Z) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith)
        (by positivity)
    have h4 : 10 ^ 30 * asmEps K K' β ν * Z * ((Z + 4) ^ 2 * (Z + 3)) ≤
        10 ^ 30 * (2 * Z ^ 2 / β) * Z * ((2 * Z) ^ 2 * (2 * Z)) := by
      apply mul_le_mul _ hz4 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεβ (by norm_num)) (by linarith)
    have e : 10 ^ 30 * (2 * Z ^ 2 / β) * Z * ((2 * Z) ^ 2 * (2 * Z)) = 16 * 10 ^ 30 * Z ^ 6 / β := by
      field_simp; ring
    have e2 : 10 ^ 30 * asmEps K K' β ν * Z * (Z + 4) ^ 2 * (Z + 3) =
        10 ^ 30 * asmEps K K' β ν * Z * ((Z + 4) ^ 2 * (Z + 3)) := by ring
    have h5 : 16 * 10 ^ 30 * Z ^ 6 / β ≤ 2 * 10 ^ 31 * Z ^ 6 / β :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith : (0 : ℝ) < Z) 6]) hb.le
    linarith
  have e : 10 ^ 32 * Z ^ 6 / β = Z ^ 6 / β + Z ^ 6 / β + 2 * 10 ^ 31 * Z ^ 6 / β +
      (10 ^ 32 - 2 - 2 * 10 ^ 31) * Z ^ 6 / β := by ring
  have h6 : 0 ≤ (10 ^ 32 - 2 - 2 * 10 ^ 31) * Z ^ 6 / β := by
    apply div_nonneg _ hb.le
    exact mul_nonneg (by norm_num) (by positivity)
  linarith

end AsmFacts

/-- **Proposition `momv4:theorem`, equation `momv4:cold`**:
`∫_{c₀-P}^0 (1 + |η|)²|q_β - q₀| dη + ∫_{-∞}^{c₀-P}(1 + |η|)²q₀ dη → 0` as `β → ∞`, uniformly in
`ν ∈ [1/2, 1]`. -/
theorem mom_cold (hF : ColdFamily K K') :
    ∀ δ > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..0,
            (1 + |η|) ^ 2 * |momQ K K' β ν y (asmP K K' β ν y ξm) η - innerQ η|) +
          ∫ η in Iic (innerC0 - asmP K K' β ν y ξm), (1 + |η|) ^ 2 * innerQ η ≤ δ := by
  intro δ hδ
  obtain ⟨β₁, hS⟩ := asm_scale hF
  have hlim : ∀ᶠ β in atTop, 10 ^ 32 * cutZ β ^ 6 / β ≤ δ := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 6)).bound
      (by positivity : (0 : ℝ) < δ / (10 ^ 32 * 6 ^ 6))
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with β hβ hβ1
    have hb : 0 < β := by linarith
    have hl : 0 ≤ log β := log_nonneg hβ1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6), id,
      abs_of_pos hb] at hβ
    unfold cutZ
    rw [div_le_iff₀ hb]
    have e : 10 ^ 32 * (6 * log β) ^ 6 = 10 ^ 32 * 6 ^ 6 * log β ^ 6 := by ring
    rw [e]
    have h2 : 10 ^ 32 * 6 ^ 6 * log β ^ 6 ≤ 10 ^ 32 * 6 ^ 6 * (δ / (10 ^ 32 * 6 ^ 6) * β) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have h3 : 10 ^ 32 * 6 ^ 6 * (δ / (10 ^ 32 * 6 ^ 6) * β) = δ * β := by field_simp
    linarith
  obtain ⟨β₂, h2⟩ := eventually_atTop.mp hlim
  refine ⟨max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := hS β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  exact ⟨ξm, hξm, hmax, (F.mom_cold_bound hP hρ).trans (h2 β (le_trans (le_max_right _ _) hβ))⟩

end ThermoBlowup
