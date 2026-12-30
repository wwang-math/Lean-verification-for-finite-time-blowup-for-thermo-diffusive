/-
# Proposition `momv4:theorem`, equation `momv4:fourth`

`∫_{c₀-P}^{P/2} η⁴q_βf_β dη → ∫_ℝ η⁴q₀ϑ dη` for the constructed family (`q₀ϑ = ϑ''`).
The ideal fourth moment converges absolutely (`η⁴ϑ'' ≤ 2·10⁵e^{-|η|/4}`); the cold portion is
controlled by the cold reaction mass, the middle portion by the pointwise comparison
`mid_compare`, and the hot portion by the exponential decay of the hot fuel.
-/
import ThermoBlowup.MomentsCold

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- `∫_{c+P(a-1)}^{c+P(b-1)} g = P∫_a^b g(c + P(ξ - 1))`. -/
lemma integral_interval_affine (g : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (c a b : ℝ) :
    ∫ η in (c + P * (a - 1))..(c + P * (b - 1)), g η =
      P * ∫ ξ in a..b, g (c + P * (ξ - 1)) := by
  have h1 : ∫ ξ in a..b, g (c + P * (ξ - 1)) = ∫ ξ in a..b, g (P * ξ + (c - P)) := by
    congr 1; funext ξ; congr 1; ring
  rw [h1, intervalIntegral.integral_comp_mul_add (fun x => g x) hP.ne' (c - P), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
  have e1 : P * a + (c - P) = c + P * (a - 1) := by ring
  have e2 : P * b + (c - P) = c + P * (b - 1) := by ring
  rw [e1, e2]

/-- `η⁴ ≤ 6144e^{|η|/4}`. -/
lemma pow_four_le_exp (η : ℝ) : η ^ 4 ≤ 6144 * exp (|η| / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := |η| / 4) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_pow] at h
  have e : η ^ 4 = |η| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  have : |η| ^ 4 / 4 ^ 4 / 24 = |η| ^ 4 / 6144 := by norm_num [div_div]
  rw [this, div_le_iff₀ (by norm_num)] at h
  linarith

/-- **The ideal fourth moment is dominated**: `η⁴ϑ''(η) ≤ 2·10⁵e^{-|η|/4}`. -/
lemma pow_four_th2_le (η : ℝ) : η ^ 4 * th2 η ≤ 2 * 10 ^ 5 * exp (-(|η| / 4)) := by
  have h1 := th2_decay η
  have h2 := pow_four_le_exp η
  have hK := Kth_le
  have hth := (th2_pos η).le
  have h3 : η ^ 4 * th2 η ≤ 6144 * exp (|η| / 4) * (Kth * exp (-(|η| / 2))) :=
    mul_le_mul h2 h1 hth (by positivity)
  have e : 6144 * exp (|η| / 4) * (Kth * exp (-(|η| / 2))) = 6144 * Kth * exp (-(|η| / 4)) := by
    rw [mul_mul_mul_comm, ← exp_add]; ring_nf
  have h4 : 6144 * Kth * exp (-(|η| / 4)) ≤ 6144 * 27 * exp (-(|η| / 4)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (exp_pos _).le
  have := exp_pos (-(|η| / 4))
  linarith

/-- `∫_{Ioi a} e^{-η/4} = 4e^{-a/4}` (integrable). -/
lemma exp_quarter_Ioi (a : ℝ) : IntegrableOn (fun η => exp (-(η / 4))) (Ioi a) ∧
    ∫ η in Ioi a, exp (-(η / 4)) = 4 * exp (-(a / 4)) := by
  have hint : IntegrableOn (fun η => exp (-(η / 4))) (Ioi a) := by
    have := exp_neg_integrableOn_Ioi a (by norm_num : (0 : ℝ) < 1 / 4)
    refine this.congr_fun (fun η _ => ?_) measurableSet_Ioi
    show exp (-(1 / 4) * η) = exp (-(η / 4))
    have e : -(1 / 4 : ℝ) * η = -(η / 4) := by ring
    rw [e]
  refine ⟨hint, ?_⟩
  have hd : ∀ η ∈ Ici a, HasDerivAt (fun η => -4 * exp (-(η / 4))) (exp (-(η / 4))) η := by
    intro η _
    have hin : HasDerivAt (fun η : ℝ => -(η / 4)) (-(1 / 4)) η := by
      have := ((hasDerivAt_id' η).div_const 4).const_mul (-1)
      convert this using 1
      · funext x; ring
      · ring
    exact ((hin.exp).const_mul (-4)).congr_deriv (by ring)
  have ht : Tendsto (fun η => -4 * exp (-(η / 4))) atTop (𝓝 0) := by
    have : Tendsto (fun η : ℝ => -(η / 4)) atTop atBot := by
      have := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
      exact tendsto_neg_atTop_atBot.comp this
    have := (tendsto_exp_atBot.comp this).const_mul (-4)
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht]
  ring

/-- `∫_{Iic a} e^{η/4} = 4e^{a/4}` (integrable). -/
lemma exp_quarter_Iic (a : ℝ) : IntegrableOn (fun η => exp (η / 4)) (Iic a) ∧
    ∫ η in Iic a, exp (η / 4) = 4 * exp (a / 4) := by
  have hd : ∀ η, HasDerivAt (fun η => 4 * exp (η / 4)) (exp (η / 4)) η := by
    intro η
    have := (((hasDerivAt_id' η).div_const 4).exp).const_mul 4
    convert this using 1; ring
  have ht : Tendsto (fun η => 4 * exp (η / 4)) atBot (𝓝 0) := by
    have : Tendsto (fun η : ℝ => η / 4) atBot atBot :=
      tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 4)
    have := (tendsto_exp_atBot.comp this).const_mul 4
    simpa using this
  have hc : Continuous fun η : ℝ => exp (η / 4) := by fun_prop
  have hint : IntegrableOn (fun η => exp (η / 4)) (Iic a) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (4 * exp (a / 4)) a
      (a := fun i => i) (l := atBot) (fun i => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_le_atBot a] with i hi
    have e : ∫ η in i..a, ‖exp (η / 4)‖ = ∫ η in i..a, exp (η / 4) :=
      intervalIntegral.integral_congr (fun η _ => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)])
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ => hd η)
      (hc.intervalIntegrable _ _)]
    have := exp_pos (i / 4)
    linarith
  refine ⟨hint, ?_⟩
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun η _ => hd η) hint ht]
  ring

lemma continuous_th2'' : Continuous th2 := by
  unfold th2; have := continuous_innerTheta; fun_prop

/-- **The ideal fourth moment**: `η⁴ϑ''` is integrable, and for `a ≤ 0 ≤ b`,
`|∫_ℝ η⁴ϑ'' - ∫_a^b η⁴ϑ''| ≤ 8·10⁵(e^{a/4} + e^{-b/4})`. -/
lemma fourth_ideal {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Integrable (fun η => η ^ 4 * th2 η) ∧
      |(∫ η, η ^ 4 * th2 η) - ∫ η in a..b, η ^ 4 * th2 η| ≤
        8 * 10 ^ 5 * (exp (a / 4) + exp (-(b / 4))) := by
  have hc : Continuous fun η => η ^ 4 * th2 η := by have := continuous_th2''; fun_prop
  have hpos : ∀ η, 0 ≤ η ^ 4 * th2 η := fun η => mul_nonneg (by positivity) (th2_pos η).le
  -- integrability on `Iic a` and `Ioi b` by domination
  have hIic : ∀ a' ≤ 0, IntegrableOn (fun η => η ^ 4 * th2 η) (Iic a') := by
    intro a' ha'
    refine ((exp_quarter_Iic a').1.const_mul (2 * 10 ^ 5)).mono' hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun η hη => ?_)
    have hη0 : η ≤ 0 := (mem_Iic.1 hη).trans ha'
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos η)]
    have := pow_four_th2_le η
    rw [abs_of_nonpos hη0, show -(-η / 4) = η / 4 by ring] at this
    exact this
  have hIoi : ∀ b' ≥ 0, IntegrableOn (fun η => η ^ 4 * th2 η) (Ioi b') := by
    intro b' hb'
    refine ((exp_quarter_Ioi b').1.const_mul (2 * 10 ^ 5)).mono' hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun η hη => ?_)
    have hη0 : 0 ≤ η := hb'.trans (le_of_lt hη)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos η)]
    have := pow_four_th2_le η
    rw [abs_of_nonneg hη0] at this
    exact this
  have hI : Integrable (fun η => η ^ 4 * th2 η) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIic 0 le_rfl).union (hIoi 0 le_rfl)
  refine ⟨hI, ?_⟩
  -- the split `ℝ = (-∞, a] ∪ (a, b] ∪ (b, ∞)`
  have hab : a ≤ b := by linarith
  have h1 := intervalIntegral.integral_interval_add_Ioi (μ := volume)
    (hI.integrableOn (s := Ioi a)) (hIoi b hb)
  have h2 := integral_Iic_add_Ioi (μ := volume) (hIic a ha) (hI.integrableOn (s := Ioi a))
  -- the tails
  have t1 : ∫ η in Iic a, η ^ 4 * th2 η ≤ 2 * 10 ^ 5 * (4 * exp (a / 4)) := by
    have := setIntegral_mono_on (hIic a ha) ((exp_quarter_Iic a).1.const_mul (2 * 10 ^ 5))
      measurableSet_Iic (fun η hη => by
        have hη0 : η ≤ 0 := (mem_Iic.1 hη).trans ha
        have h := pow_four_th2_le η
        rw [abs_of_nonpos hη0, show -(-η / 4) = η / 4 by ring] at h
        exact h)
    rw [MeasureTheory.integral_const_mul, (exp_quarter_Iic a).2] at this
    exact this
  have t2 : ∫ η in Ioi b, η ^ 4 * th2 η ≤ 2 * 10 ^ 5 * (4 * exp (-(b / 4))) := by
    have := setIntegral_mono_on (hIoi b hb) ((exp_quarter_Ioi b).1.const_mul (2 * 10 ^ 5))
      measurableSet_Ioi (fun η hη => by
        have hη0 : 0 ≤ η := hb.trans (le_of_lt hη)
        have h := pow_four_th2_le η
        rw [abs_of_nonneg hη0] at h
        exact h)
    rw [MeasureTheory.integral_const_mul, (exp_quarter_Ioi b).2] at this
    exact this
  have t1' : 0 ≤ ∫ η in Iic a, η ^ 4 * th2 η := setIntegral_nonneg measurableSet_Iic fun η _ => hpos η
  have t2' : 0 ≤ ∫ η in Ioi b, η ^ 4 * th2 η := setIntegral_nonneg measurableSet_Ioi fun η _ => hpos η
  rw [abs_le]; constructor <;> nlinarith [exp_pos (a / 4), exp_pos (-(b / 4))]


/-- `η⁴ ≤ 24m⁴e^{|η|/m}`. -/
lemma pow_four_le_exp' {m : ℝ} (hm : 0 < m) (η : ℝ) : η ^ 4 ≤ 24 * m ^ 4 * exp (|η| / m) := by
  have h := Real.pow_div_factorial_le_exp (x := |η| / m) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_pow] at h
  have e : η ^ 4 = |η| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  rw [div_div, div_le_iff₀ (by positivity)] at h
  nlinarith [pow_pos hm 4]

lemma th2_eq_qtheta (η : ℝ) : th2 η = innerQ η * innerTheta η := by
  unfold th2 innerQ; ring

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

/-- **The middle reaction in `η`**: `|q_βf_β - ϑ''(η)| ≤ 10³⁰εZ(Z + 6)` on `(ℓ, R]`. -/
lemma mid_reaction_compare (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) (hη : |innerC0 + P * (ξ - 1)| ≤ cutZ β + 3) :
    |exp (asmW K K' β ν y ξ) / (ν * P ^ 2) * asmF K K' β ν y ξ - th2 (innerC0 + P * (ξ - 1))| ≤
      10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 6) := by
  obtain ⟨hf, hq⟩ := F.mid_compare hP hρ h1 h2
  set E := 10 ^ 30 * asmEps K K' β ν * cutZ β with hE
  set η := innerC0 + P * (ξ - 1) with hηdef
  have hE0 : 0 ≤ E := by have := F.hε0; have := F.Z_ge; rw [hE]; positivity
  have hE1 : E ≤ 1 / 2 := by
    obtain ⟨h, -⟩ := F.eps_tiny
    rw [hE]
    have e : 10 ^ 30 * asmEps K K' β ν * cutZ β = 10 ^ 5 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
      ring
    rw [e]; nlinarith
  have hq0 : innerQ η ≤ 1 / 2 := by
    unfold innerQ
    have := innerTheta_pos η
    have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have hq0' : 0 ≤ innerQ η := by unfold innerQ; positivity
  have hϑ : innerTheta η ≤ cutZ β + 4 := by
    have := innerTheta_le_one_add_abs η
    linarith
  have hfabs : |asmF K K' β ν y ξ| ≤ cutZ β + 5 := by
    have := abs_sub_abs_le_abs_sub (asmF K K' β ν y ξ) (innerTheta η)
    rw [abs_of_pos (innerTheta_pos η)] at this
    linarith
  rw [th2_eq_qtheta]
  have e : exp (asmW K K' β ν y ξ) / (ν * P ^ 2) * asmF K K' β ν y ξ - innerQ η * innerTheta η =
      (exp (asmW K K' β ν y ξ) / (ν * P ^ 2) - innerQ η) * asmF K K' β ν y ξ +
        innerQ η * (asmF K K' β ν y ξ - innerTheta η) := by ring
  rw [e]
  have b1 : |(exp (asmW K K' β ν y ξ) / (ν * P ^ 2) - innerQ η) * asmF K K' β ν y ξ| ≤
      E * (cutZ β + 5) := by
    rw [abs_mul]; exact mul_le_mul hq hfabs (abs_nonneg _) hE0
  have b2 : |innerQ η * (asmF K K' β ν y ξ - innerTheta η)| ≤ 1 / 2 * E := by
    rw [abs_mul, abs_of_nonneg hq0']; exact mul_le_mul hq0 hf (abs_nonneg _) (by norm_num)
  have b3 := abs_add_le ((exp (asmW K K' β ν y ξ) / (ν * P ^ 2) - innerQ η) * asmF K K' β ν y ξ)
    (innerQ η * (asmF K K' β ν y ξ - innerTheta η))
  have e2 : E * (cutZ β + 6) = E * (cutZ β + 5) + E := by ring
  linarith

end AsmFacts


namespace AsmFacts

set_option maxHeartbeats 16000000 in
/-- **`momv4:fourth`, the three portions**: with `η_ℓ = c₀ + P(ℓ - 1)`, `η_R = c₀ + P(R - 1)`,
`|∫_{c₀-P}^{P/2} η⁴q_βf_β - ∫_ℝ η⁴ϑ''| ≤ (P + 2)⁴·1600βP_bq/P + (Z + 3)⁴E(Z + 6)(2Z + 6)
+ 42·13·24·42⁴·Ae^{η_R/42} + 8·10⁵(e^{η_ℓ/4} + e^{-η_R/4})`, `E = 10³⁰εZ`. -/
theorem mom_fourth_pieces (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    |(∫ η in (innerC0 - P)..(P / 2), η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η)) -
        ∫ η, η ^ 4 * th2 η| ≤
      (P + 2) ^ 4 * (1600 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) / P) +
        (cutZ β + 3) ^ 4 * (10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 6)) * (2 * cutZ β + 6) +
        42 * (13 * 24 * 42 ^ 4) * hotA β y.1 y.2.1 * exp ((innerC0 + P * (aR β y - 1)) / 42) +
        8 * 10 ^ 5 * (exp ((innerC0 + P * (aEll β y - 1)) / 4) +
          exp (-((innerC0 + P * (aR β y - 1)) / 4))) := by
  have ht := F.t_small
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hc := innerC0_bounds
  have hρ' := abs_le.mp hρ
  have hPZ := F.Pb_ge_Z
  obtain ⟨hεZ, -⟩ := F.eps_tiny
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  have hr0 : 0 < P / Pstar y.2.2.2.1 := div_pos hP hPb
  have ht1 : P / Pstar y.2.2.2.1 ≤ 1 + 10 ^ 28 * asmEps K K' β ν := by linarith
  have ht2 : 1 - 10 ^ 28 * asmEps K K' β ν ≤ P / Pstar y.2.2.2.1 := by linarith
  have htZ : 10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) ≤ 1 := by
    have e : 10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) =
        1000 * (10 ^ 25 * asmEps K K' β ν * cutZ β) + 2 * (10 ^ 28 * asmEps K K' β ν) := by ring
    linarith
  set ηℓ := innerC0 + P * (aEll β y - 1) with hηℓdef
  set ηR := innerC0 + P * (aR β y - 1) with hηRdef
  have hℓe : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
  have hRe : aR β y = 1 + (cutZ β - innerC0) / Pstar y.2.2.2.1 := rfl
  have hηℓe : ηℓ = innerC0 - P / Pstar y.2.2.2.1 * (cutZ β + innerC0) := by
    rw [hηℓdef, hℓe]; field_simp; ring
  have hηRe : ηR = innerC0 + P / Pstar y.2.2.2.1 * (cutZ β - innerC0) := by
    rw [hηRdef, hRe]; field_simp; ring
  have hZc : 0 ≤ cutZ β + innerC0 := by linarith [hc.1]
  have hZc' : 0 ≤ cutZ β - innerC0 := by linarith [hc.2]
  -- the positions
  have hℓ1 : -(cutZ β + 3) ≤ ηℓ := by
    rw [hηℓe]
    have := mul_le_mul_of_nonneg_right ht1 hZc
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)
    nlinarith [hc.1]
  have hℓ2 : ηℓ ≤ -cutZ β + 2 := by
    rw [hηℓe]
    have := mul_le_mul_of_nonneg_right ht2 hZc
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)
    nlinarith [hc.2]
  have hR1 : cutZ β - 2 ≤ ηR := by
    rw [hηRe]
    have := mul_le_mul_of_nonneg_right ht2 hZc'
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β - innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)
    nlinarith [hc.1]
  have hR2 : ηR ≤ cutZ β + 3 := by
    rw [hηRe]
    have := mul_le_mul_of_nonneg_right ht1 hZc'
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β - innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)
    nlinarith [hc.1, hc.2]
  have hcP : innerC0 - P ≤ ηℓ := by
    rw [hηℓe]
    have h1 : P / Pstar y.2.2.2.1 * (cutZ β + innerC0) ≤ P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hPb]
      have := mul_le_mul_of_nonneg_left (by linarith : cutZ β + innerC0 ≤ Pstar y.2.2.2.1) hP.le
      linarith
    linarith
  have hℓR : ηℓ ≤ ηR := by linarith
  have hRP : ηR ≤ P / 2 := by
    have : 40 * cutZ β ≤ P / 2 := by linarith
    linarith
  have hx : ∀ η, innerC0 + P * ((1 + (η - innerC0) / P) - 1) = η := by
    intro η; field_simp; ring
  -- continuity of the integrand on `[c₀ - P, P/2]`
  have hcont : ∀ η, innerC0 - P ≤ η →
      ContinuousAt (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) η := by
    intro η hη
    have hx0 : 0 ≤ 1 + (η - innerC0) / P := by
      have : -1 ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
      linarith
    have hf : ContinuousAt (fun η : ℝ => 1 + (η - innerC0) / P) η := by fun_prop
    obtain ⟨hF', -, hW', -⟩ := F.ode _ hx0
    have h2 : ContinuousAt (fun η => asmW K K' β ν y (1 + (η - innerC0) / P)) η :=
      ContinuousAt.comp (g := asmW K K' β ν y) (f := fun η => 1 + (η - innerC0) / P)
        hW'.continuousAt hf
    have h3 : ContinuousAt (fun η => asmF K K' β ν y (1 + (η - innerC0) / P)) η :=
      ContinuousAt.comp (g := asmF K K' β ν y) (f := fun η => 1 + (η - innerC0) / P)
        hF'.continuousAt hf
    exact ((Real.continuous_exp.continuousAt.comp h2).div_const (ν * P ^ 2)).mul h3
  have hcg : ContinuousOn (fun η => η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η))
      (Icc (innerC0 - P) (P / 2)) := fun η hη =>
    ((continuous_pow 4).continuousAt.mul (hcont η hη.1)).continuousWithinAt
  have hII : ∀ a b, innerC0 - P ≤ a → a ≤ b → b ≤ P / 2 →
      IntervalIntegrable (fun η => η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η)) volume a b :=
    fun a b ha hab hb => (hcg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hqf0 : ∀ η, innerC0 - P ≤ η → 0 ≤ momQ K K' β ν y P η * momF K K' β ν y P η := by
    intro η hη
    have hx0 : 0 ≤ 1 + (η - innerC0) / P := by
      have : -1 ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
      linarith
    unfold momQ momF
    exact mul_nonneg (by positivity) (F.fpos _ hx0).le
  set g : ℝ → ℝ := fun η => η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η) with hgdef
  have hge : ∀ η, g η = η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η) := fun η => rfl
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (hII _ _ le_rfl hcP (hℓR.trans hRP)) (hII _ _ hcP (hℓR.trans hRP) le_rfl)
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (hII _ _ hcP hℓR hRP) (hII _ _ (hcP.trans hℓR) hRP le_rfl)
  obtain ⟨-, hIdeal⟩ := fourth_ideal (a := ηℓ) (b := ηR) (by linarith) (by linarith)
  -- the cold portion
  have hA0 : 0 ≤ ∫ η in (innerC0 - P)..ηℓ, g η :=
    intervalIntegral.integral_nonneg hcP (fun η hη => by
      rw [hge]; exact mul_nonneg (by positivity) (hqf0 η hη.1))
  have hA1 : ∫ η in (innerC0 - P)..ηℓ, g η ≤
      (P + 2) ^ 4 * (1600 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) / P) := by
    have hcqf : ContinuousOn (fun η => momQ K K' β ν y P η * momF K K' β ν y P η)
        (Icc (innerC0 - P) ηℓ) := fun η hη => (hcont η hη.1).continuousWithinAt
    have h1 : ∫ η in (innerC0 - P)..ηℓ, g η ≤
        ∫ η in (innerC0 - P)..ηℓ, (P + 2) ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η) := by
      have hgi : IntervalIntegrable (fun η => (P + 2) ^ 4 *
          (momQ K K' β ν y P η * momF K K' β ν y P η)) volume (innerC0 - P) ηℓ :=
        (continuousOn_const.mul hcqf).intervalIntegrable_of_Icc hcP
      refine intervalIntegral.integral_mono_on hcP (hII _ _ le_rfl hcP (hℓR.trans hRP)) hgi ?_
      intro η hη
      show g η ≤ (P + 2) ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η)
      rw [hge]
      have hη0 : η ≤ 0 := hη.2.trans (by linarith)
      have habs : |η| ≤ P + 2 := by rw [abs_of_nonpos hη0]; linarith [hη.1, hc.1]
      have h4 : η ^ 4 ≤ (P + 2) ^ 4 := by
        rw [show η ^ 4 = |η| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 4
      exact mul_le_mul_of_nonneg_right h4 (hqf0 η hη.1)
    rw [intervalIntegral.integral_const_mul] at h1
    -- the change of variables and the cold reaction mass
    have hcv := integral_interval_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP
      innerC0 0 (aEll β y)
    have e0 : innerC0 + P * (0 - 1) = innerC0 - P := by ring
    rw [e0, ← hηℓdef] at hcv
    have hxe : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) *
        momF K K' β ν y P (innerC0 + P * (ξ - 1)) = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
      intro ξ
      have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by
        rw [show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring,
          mul_div_cancel_left₀ _ hP.ne']; ring
      unfold momQ momF asmR; rw [e]; ring
    simp only [hxe] at hcv
    rw [intervalIntegral.integral_const_mul] at hcv
    obtain ⟨-, hcm⟩ := F.cold_mass
    have h2 : ∫ η in (innerC0 - P)..ηℓ, momQ K K' β ν y P η * momF K K' β ν y P η ≤
        1600 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) / P := by
      rw [hcv]
      have e : P * (1 / (ν * P ^ 2) * ∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ) =
          (∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ) / (ν * P) := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) hP]
      have := mul_le_mul_of_nonneg_right hcm hP.le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (P + 2) ^ 4)
    linarith
  -- the middle portion
  set E := 10 ^ 30 * asmEps K K' β ν * cutZ β * (cutZ β + 6) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hB : |(∫ η in ηℓ..ηR, g η) - ∫ η in ηℓ..ηR, η ^ 4 * th2 η| ≤
      (cutZ β + 3) ^ 4 * E * (2 * cutZ β + 6) := by
    have hth : Continuous fun η => η ^ 4 * th2 η := by have := continuous_th2''; fun_prop
    rw [← intervalIntegral.integral_sub (hII _ _ hcP hℓR hRP) (hth.intervalIntegrable _ _)]
    have hpt : ∀ η ∈ Ioc ηℓ ηR, ‖g η - η ^ 4 * th2 η‖ ≤ (cutZ β + 3) ^ 4 * E := by
      intro η hη
      set x := 1 + (η - innerC0) / P with hxdef
      have hxℓ : aEll β y < x := by
        have : aEll β y - 1 < (η - innerC0) / P := by rw [lt_div_iff₀ hP]; linarith [hη.1]
        linarith
      have hxR : x ≤ aR β y := by
        have : (η - innerC0) / P ≤ aR β y - 1 := by rw [div_le_iff₀ hP]; linarith [hη.2]
        linarith
      have habs : |η| ≤ cutZ β + 3 := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
      have hcmp := F.mid_reaction_compare hP hρ hxℓ hxR (by rw [hx η]; exact habs)
      rw [hx η] at hcmp
      have hmq : momQ K K' β ν y P η * momF K K' β ν y P η =
          exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x := rfl
      rw [Real.norm_eq_abs, hge, hmq]
      have e : η ^ 4 * (exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x) -
          η ^ 4 * th2 η = η ^ 4 * (exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x -
            th2 η) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      have h4 : η ^ 4 ≤ (cutZ β + 3) ^ 4 := by
        rw [show η ^ 4 = |η| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 4
      exact mul_le_mul h4 hcmp (abs_nonneg _) (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hℓR
      (Filter.Eventually.of_forall hpt) intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hb
    have h1 : ηR - ηℓ ≤ 2 * cutZ β + 6 := by linarith
    have h2 : (ηR - ηℓ) * ((cutZ β + 3) ^ 4 * E) ≤ (2 * cutZ β + 6) * ((cutZ β + 3) ^ 4 * E) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  -- the hot portion
  set Ch : ℝ := 13 * 24 * 42 ^ 4 with hCh
  set A := hotA β y.1 y.2.1 with hAdef
  have hA0' : 0 < A := F.hA.1
  have hC0 : 0 ≤ ∫ η in ηR..(P / 2), g η :=
    intervalIntegral.integral_nonneg hRP (fun η hη => by
      rw [hge]; exact mul_nonneg (by positivity) (hqf0 η (by linarith [hη.1])))
  have hC1 : ∫ η in ηR..(P / 2), g η ≤ 42 * Ch * A * exp (ηR / 42) := by
    set gC : ℝ → ℝ := fun η => Ch * A * exp (ηR / 21) * exp (-(η / 42)) with hgC
    have hgCc : Continuous gC := by rw [hgC]; fun_prop
    have hpt : ∀ η ∈ Ioc ηR (P / 2), ‖g η‖ ≤ gC η := by
      intro η hη
      have hη0 : 0 ≤ η := by linarith [hη.1]
      set x := 1 + (η - innerC0) / P with hxdef
      have hxR : aR β y < x := by
        have : aR β y - 1 < (η - innerC0) / P := by rw [lt_div_iff₀ hP]; linarith [hη.1]
        linarith
      have hx2 : x ≤ 2 := by
        have : (η - innerC0) / P ≤ 1 := by
          rw [div_le_one hP]; linarith [hη.2, hc.1]
        linarith
      have hx1 : 1 ≤ x := by linarith [F.hR1]
      have hg0 : 0 ≤ g η := by
        rw [hge]; exact mul_nonneg (by positivity) (hqf0 η (by linarith [hη.1]))
      rw [Real.norm_eq_abs, abs_of_nonneg hg0, hge]
      have hmq : momQ K K' β ν y P η * momF K K' β ν y P η =
          exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x := rfl
      rw [hmq]
      have hE := (F.hotE x hxR.le).2
      have hf := F.hotf12 x ⟨hxR, hx2⟩
      have hf0 := (F.fpos x (by linarith)).le
      -- `e^wf/(νP²) ≤ 13Ae^{-P_b(x - R)/20}`
      have h1 : exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x ≤
          13 * A * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) := by
        have hE2 : exp (asmW K K' β ν y x) ≤ 6 * Pstar y.2.2.2.1 ^ 2 := by
          have : 6 * Pstar y.2.2.2.1 ^ 2 / x ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 :=
            div_le_self (by positivity) (one_le_pow₀ hx1)
          linarith
        have h2 : 6 * Pstar y.2.2.2.1 ^ 2 / (ν * P ^ 2) ≤ 13 := by
          rw [div_le_iff₀ (by positivity)]
          have hP2 : (1 - 1 / 10 ^ 5) ^ 2 * Pstar y.2.2.2.1 ^ 2 ≤ P ^ 2 := by
            have := pow_le_pow_left₀ (mul_nonneg (by norm_num) hPb.le) hPP1 2
            rw [mul_pow] at this; exact this
          have hν' : (1 / 2 : ℝ) ≤ ν := F.hν.1
          have h5 : 1 / 2 * ((1 - 1 / 10 ^ 5) ^ 2 * Pstar y.2.2.2.1 ^ 2) ≤ ν * P ^ 2 :=
            mul_le_mul hν' hP2 (by positivity) hν0.le
          nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
        calc exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x
            ≤ 6 * Pstar y.2.2.2.1 ^ 2 / (ν * P ^ 2) *
                (A * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20))) :=
              mul_le_mul (div_le_div_of_nonneg_right hE2 (by positivity)) hf hf0 (by positivity)
          _ ≤ 13 * (A * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 13 * A * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) := by ring
      -- `P_b(x - R) ≥ 20(η - η_R)/21`
      have h3 : exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) ≤ exp (-((η - ηR) / 21)) := by
        apply exp_le_exp.mpr
        have e : x - aR β y = (η - ηR) / P := by
          rw [hxdef, hηRdef]; field_simp; ring
        rw [e]
        have h4 : 20 / 21 * (η - ηR) ≤ Pstar y.2.2.2.1 * ((η - ηR) / P) := by
          rw [mul_div_assoc', le_div_iff₀ hP]
          have h5 := mul_le_mul_of_nonneg_left hPP2 (by linarith [hη.1] : (0 : ℝ) ≤ η - ηR)
          have h6 : 0 ≤ (η - ηR) * Pstar y.2.2.2.1 :=
            mul_nonneg (by linarith [hη.1]) hPb.le
          linarith
        linarith
      have h4 : η ^ 4 ≤ 24 * 42 ^ 4 * exp (η / 42) := by
        have := pow_four_le_exp' (by norm_num : (0 : ℝ) < 42) η
        rwa [abs_of_nonneg hη0] at this
      have h5 : exp (η / 42) * exp (-((η - ηR) / 21)) = exp (ηR / 21) * exp (-(η / 42)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have h6 : exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x ≤
          13 * A * exp (-((η - ηR) / 21)) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h7 : 0 ≤ exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x :=
        mul_nonneg (by positivity) hf0
      calc η ^ 4 * (exp (asmW K K' β ν y x) / (ν * P ^ 2) * asmF K K' β ν y x)
          ≤ 24 * 42 ^ 4 * exp (η / 42) * (13 * A * exp (-((η - ηR) / 21))) :=
            mul_le_mul h4 h6 h7 (by positivity)
        _ = Ch * A * (exp (η / 42) * exp (-((η - ηR) / 21))) := by rw [hCh]; ring
        _ = gC η := by rw [h5, hgC]; ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hRP
      (Filter.Eventually.of_forall hpt) (hgCc.intervalIntegrable _ _)
    have hd : ∀ η, HasDerivAt (fun η => -(42 * (Ch * A * exp (ηR / 21))) * exp (-(η / 42)))
        (gC η) η := by
      intro η
      have hin : HasDerivAt (fun η : ℝ => -(η / 42)) (-(1 / 42)) η := by
        have := ((hasDerivAt_id' η).div_const 42).const_mul (-1)
        convert this using 1
        · funext x; ring
        · ring
      refine ((hin.exp).const_mul (-(42 * (Ch * A * exp (ηR / 21))))).congr_deriv ?_
      simp only [hgC]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ => hd η)
      (hgCc.intervalIntegrable _ _)] at hb
    have h8 : exp (ηR / 21) * exp (-(ηR / 42)) = exp (ηR / 42) := by
      rw [← exp_add]; congr 1; ring
    have h9 : 0 ≤ 42 * (Ch * A * exp (ηR / 21)) * exp (-(P / 2 / 42)) := by positivity
    have := le_abs_self (∫ η in ηR..(P / 2), g η)
    rw [Real.norm_eq_abs] at hb
    have e : -(42 * (Ch * A * exp (ηR / 21))) * exp (-(P / 2 / 42)) -
        -(42 * (Ch * A * exp (ηR / 21))) * exp (-(ηR / 42)) =
        42 * Ch * A * (exp (ηR / 21) * exp (-(ηR / 42))) -
          42 * (Ch * A * exp (ηR / 21)) * exp (-(P / 2 / 42)) := by ring
    rw [e, h8] at hb
    linarith
  -- the combination
  have hsplit : (∫ η in (innerC0 - P)..(P / 2), g η) =
      (∫ η in (innerC0 - P)..ηℓ, g η) + (∫ η in ηℓ..ηR, g η) + (∫ η in ηR..(P / 2), g η) := by
    rw [← s1, ← s2]; ring
  show |(∫ η in (innerC0 - P)..(P / 2), g η) - ∫ η, η ^ 4 * th2 η| ≤ _
  rw [hsplit]
  have hB' := abs_le.mp hB
  have hI' := abs_le.mp hIdeal
  rw [abs_le]; constructor <;> linarith

/-- The positions `η_ℓ = c₀ + P(ℓ - 1) ∈ [-(Z + 3), -Z + 2]` and
`η_R = c₀ + P(R - 1) ∈ [Z - 2, Z + 3]`. -/
lemma fourth_positions (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    -(cutZ β + 3) ≤ innerC0 + P * (aEll β y - 1) ∧ innerC0 + P * (aEll β y - 1) ≤ -cutZ β + 2 ∧
      cutZ β - 2 ≤ innerC0 + P * (aR β y - 1) ∧ innerC0 + P * (aR β y - 1) ≤ cutZ β + 3 := by
  have ht := F.t_small
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hPb := F.Pb_pos
  have hc := innerC0_bounds
  have hρ' := abs_le.mp hρ
  obtain ⟨hεZ, -⟩ := F.eps_tiny
  have hr0 : 0 < P / Pstar y.2.2.2.1 := div_pos hP hPb
  have ht1 : P / Pstar y.2.2.2.1 ≤ 1 + 10 ^ 28 * asmEps K K' β ν := by linarith
  have ht2 : 1 - 10 ^ 28 * asmEps K K' β ν ≤ P / Pstar y.2.2.2.1 := by linarith
  have htZ : 10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) ≤ 1 := by
    have e : 10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) =
        1000 * (10 ^ 25 * asmEps K K' β ν * cutZ β) + 2 * (10 ^ 28 * asmEps K K' β ν) := by ring
    linarith
  have hℓe : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
  have hRe : aR β y = 1 + (cutZ β - innerC0) / Pstar y.2.2.2.1 := rfl
  have hηℓe : innerC0 + P * (aEll β y - 1) =
      innerC0 - P / Pstar y.2.2.2.1 * (cutZ β + innerC0) := by
    rw [hℓe]; field_simp; ring
  have hηRe : innerC0 + P * (aR β y - 1) =
      innerC0 + P / Pstar y.2.2.2.1 * (cutZ β - innerC0) := by
    rw [hRe]; field_simp; ring
  have hZc : 0 ≤ cutZ β + innerC0 := by linarith [hc.1]
  have hZc' : 0 ≤ cutZ β - innerC0 := by linarith [hc.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hηℓe]
    have := mul_le_mul_of_nonneg_right ht1 hZc
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)
    nlinarith [hc.1]
  · rw [hηℓe]
    have := mul_le_mul_of_nonneg_right ht2 hZc
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β + innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)
    nlinarith [hc.2]
  · rw [hηRe]
    have := mul_le_mul_of_nonneg_right ht2 hZc'
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β - innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)
    nlinarith [hc.1]
  · rw [hηRe]
    have := mul_le_mul_of_nonneg_right ht1 hZc'
    have h2 : 10 ^ 28 * asmEps K K' β ν * (cutZ β - innerC0) ≤
        10 ^ 28 * asmEps K K' β ν * (cutZ β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)
    nlinarith [hc.1, hc.2]

set_option maxHeartbeats 4000000 in
/-- **`momv4:fourth`, the quantitative bound**:
`|∫_{c₀-P}^{P/2} η⁴q_βf_β - ∫_ℝ η⁴ϑ''| ≤ 10³³Z⁹/β`. -/
theorem mom_fourth_bound (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    |(∫ η in (innerC0 - P)..(P / 2), η ^ 4 * (momQ K K' β ν y P η * momF K K' β ν y P η)) -
        ∫ η, η ^ 4 * th2 η| ≤ 10 ^ 33 * cutZ β ^ 9 / β := by
  refine (F.mom_fourth_pieces hP hρ).trans ?_
  obtain ⟨-, hℓ2, hR1, hR2⟩ := F.fourth_positions hP hρ
  have hb := F.hβ
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hc := innerC0_bounds
  have hε0 := F.hε0
  have hPb := F.Pb_pos
  have ht := F.t_small
  have hρ' := abs_le.mp hρ
  have hb28 : (2 * 10 ^ 28 : ℝ) ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ hZ1
    linarith [F.hbig]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  set ηℓ := innerC0 + P * (aEll β y - 1) with hηℓdef
  set ηR := innerC0 + P * (aR β y - 1) with hηRdef
  set Z := cutZ β with hZdef
  have hZ0 : 0 < Z := by linarith
  set q := coldQ ν y.2.2.2.1 (Z * y.2.2.2.2) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  -- `P + 3 ≤ βZ`
  have hPβ : P + 3 ≤ β * Z := by
    have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
      have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
      rwa [div_le_iff₀ hPb] at this
    have h1 := (abs_le.mp F.hPβ).2
    have haZ : y.2.2.2.1 ≤ Z / 2 := F.a_le_half_Z
    have h2 : β * y.2.2.2.1 ≤ β * (Z / 2) := mul_le_mul_of_nonneg_left haZ hb.le
    nlinarith
  have hlogβ : log β = Z / 6 := by rw [hZdef]; unfold cutZ; ring
  have hinv : exp (-(Z / 6)) = 1 / β := by rw [← hlogβ, exp_neg, exp_log hb, one_div]
  -- the cold reaction term
  have h1 : (P + 2) ^ 4 * (1600 * β * Pstar y.2.2.2.1 * q / P) ≤ Z ^ 9 / β := by
    have hPb2 : Pstar y.2.2.2.1 ≤ 2 * P := by linarith
    have h2 : 1600 * β * Pstar y.2.2.2.1 * q / P ≤ 3200 * β * q := by
      rw [div_le_iff₀ hP]
      have := mul_le_mul_of_nonneg_left hPb2 (by positivity : (0 : ℝ) ≤ 1600 * β * q)
      linarith
    have h3 : (P + 2) ^ 4 ≤ (β * Z) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h4 : (P + 2) ^ 4 * (1600 * β * Pstar y.2.2.2.1 * q / P) ≤
        (β * Z) ^ 4 * (3200 * β * (10 ^ 4 / β ^ 6)) :=
      mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))) (by positivity)
        (by positivity)
    have e : (β * Z) ^ 4 * (3200 * β * (10 ^ 4 / β ^ 6)) = 32000000 * Z ^ 4 / β := by
      field_simp; try ring
    have hz5 : (32000000 : ℝ) ≤ Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) hZ 5
      norm_num at this ⊢; linarith
    have h6 : 32000000 * Z ^ 4 ≤ Z ^ 9 := by
      have h7 := mul_le_mul_of_nonneg_right hz5 (by positivity : (0 : ℝ) ≤ Z ^ 4)
      have e2 : Z ^ 5 * Z ^ 4 = Z ^ 9 := by ring
      linarith
    have h8 : 32000000 * Z ^ 4 / β ≤ Z ^ 9 / β := div_le_div_of_nonneg_right h6 hb.le
    linarith
  -- the middle term
  have h2 : (Z + 3) ^ 4 * (10 ^ 30 * asmEps K K' β ν * Z * (Z + 6)) * (2 * Z + 6) ≤
      2 * 10 ^ 32 * Z ^ 9 / β := by
    have hεβ : asmEps K K' β ν ≤ 2 * Z ^ 2 / β := F.hεβ
    have ha : (Z + 3) ^ 4 ≤ (2 * Z) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hb' : 10 ^ 30 * asmEps K K' β ν * Z * (Z + 6) ≤ 10 ^ 30 * (2 * Z ^ 2 / β) * Z * (2 * Z) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεβ (by norm_num)) hZ0.le
    have hc' : 2 * Z + 6 ≤ 3 * Z := by linarith
    have h4 : (Z + 3) ^ 4 * (10 ^ 30 * asmEps K K' β ν * Z * (Z + 6)) * (2 * Z + 6) ≤
        (2 * Z) ^ 4 * (10 ^ 30 * (2 * Z ^ 2 / β) * Z * (2 * Z)) * (3 * Z) :=
      mul_le_mul (mul_le_mul ha hb' (by positivity) (by positivity)) hc' (by linarith)
        (by positivity)
    have e : (2 * Z) ^ 4 * (10 ^ 30 * (2 * Z ^ 2 / β) * Z * (2 * Z)) * (3 * Z) =
        192 * 10 ^ 30 * Z ^ 9 / β := by
      field_simp; try ring
    have h5 : 192 * 10 ^ 30 * Z ^ 9 / β ≤ 2 * 10 ^ 32 * Z ^ 9 / β :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos hZ0 9]) hb.le
    linarith
  -- the hot term
  have h3 : 42 * (13 * 24 * 42 ^ 4) * hotA β y.1 y.2.1 * exp (ηR / 42) ≤ 1 / β := by
    have hA := F.hA
    have he : exp (ηR / 42) ≤ β := by
      calc exp (ηR / 42) ≤ exp (log β) := exp_le_exp.mpr (by rw [hlogβ]; linarith)
        _ = β := exp_log hb
    have h4 : 42 * (13 * 24 * 42 ^ 4) * hotA β y.1 y.2.1 * exp (ηR / 42) ≤
        42 * (13 * 24 * 42 ^ 4) * (6 / β ^ 3) * β :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA.2 (by norm_num)) he (exp_pos _).le (by positivity)
    have e : 42 * (13 * 24 * 42 ^ 4) * (6 / β ^ 3) * β = 42 * (13 * 24 * 42 ^ 4) * 6 / β ^ 2 := by
      field_simp; try ring
    have h5 : 42 * (13 * 24 * 42 ^ 4) * 6 / β ^ 2 ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have hb8 : (42 * (13 * 24 * 42 ^ 4) * 6 : ℝ) ≤ β := by norm_num; linarith
      have := mul_le_mul_of_nonneg_right hb8 hb.le
      nlinarith
    linarith
  -- the ideal tails
  have h4 : 8 * 10 ^ 5 * (exp (ηℓ / 4) + exp (-(ηR / 4))) ≤ 8 * 10 ^ 5 * (1 / β + 1 / β) := by
    have e1 : exp (ηℓ / 4) ≤ 1 / β := by rw [← hinv]; exact exp_le_exp.mpr (by linarith)
    have e2 : exp (-(ηR / 4)) ≤ 1 / β := by rw [← hinv]; exact exp_le_exp.mpr (by linarith)
    have := add_le_add e1 e2
    linarith
  -- the total
  have hz9 : 1 ≤ Z ^ 9 := one_le_pow₀ hZ1
  have h7 : 1 / β + 8 * 10 ^ 5 * (1 / β + 1 / β) ≤ (16 * 10 ^ 5 + 1) * Z ^ 9 / β := by
    have e1 : 1 / β + 8 * 10 ^ 5 * (1 / β + 1 / β) = (16 * 10 ^ 5 + 1) / β := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have e : 10 ^ 33 * Z ^ 9 / β = Z ^ 9 / β + 2 * 10 ^ 32 * Z ^ 9 / β +
      (16 * 10 ^ 5 + 1) * Z ^ 9 / β + (10 ^ 33 - 1 - 2 * 10 ^ 32 - (16 * 10 ^ 5 + 1)) * Z ^ 9 / β := by
    ring
  have h6 : 0 ≤ (10 ^ 33 - 1 - 2 * 10 ^ 32 - (16 * 10 ^ 5 + 1)) * Z ^ 9 / β :=
    div_nonneg (mul_nonneg (by norm_num) (by positivity)) hb.le
  linarith

end AsmFacts

/-- **Proposition `momv4:theorem`, equation `momv4:fourth`**:
`∫_{c₀-P}^{P/2} η⁴q_βf_β dη → ∫_ℝ η⁴q₀ϑ dη` as `β → ∞`, uniformly in `ν ∈ [1/2, 1]`
(the ideal fourth moment converges absolutely). -/
theorem mom_fourth (hF : ColdFamily K K') :
    Integrable (fun η => η ^ 4 * (innerQ η * innerTheta η)) ∧
    ∀ δ > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        |(∫ η in (innerC0 - asmP K K' β ν y ξm)..(asmP K K' β ν y ξm / 2),
            η ^ 4 * (momQ K K' β ν y (asmP K K' β ν y ξm) η *
              momF K K' β ν y (asmP K K' β ν y ξm) η)) -
          ∫ η, η ^ 4 * (innerQ η * innerTheta η)| ≤ δ := by
  have hth : (fun η => η ^ 4 * (innerQ η * innerTheta η)) = fun η => η ^ 4 * th2 η := by
    funext η; rw [th2_eq_qtheta]
  rw [hth]
  refine ⟨(fourth_ideal (a := 0) (b := 0) le_rfl le_rfl).1, ?_⟩
  intro δ hδ
  obtain ⟨β₁, hS⟩ := asm_scale hF
  have hlim : ∀ᶠ β in atTop, 10 ^ 33 * cutZ β ^ 9 / β ≤ δ := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 9)).bound
      (by positivity : (0 : ℝ) < δ / (10 ^ 33 * 6 ^ 9))
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with β hβ hβ1
    have hb : 0 < β := by linarith
    have hl : 0 ≤ log β := log_nonneg hβ1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 9), id,
      abs_of_pos hb] at hβ
    unfold cutZ
    rw [div_le_iff₀ hb]
    have e : 10 ^ 33 * (6 * log β) ^ 9 = 10 ^ 33 * 6 ^ 9 * log β ^ 9 := by ring
    rw [e]
    have h2 : 10 ^ 33 * 6 ^ 9 * log β ^ 9 ≤ 10 ^ 33 * 6 ^ 9 * (δ / (10 ^ 33 * 6 ^ 9) * β) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have h3 : 10 ^ 33 * 6 ^ 9 * (δ / (10 ^ 33 * 6 ^ 9) * β) = δ * β := by field_simp
    linarith
  obtain ⟨β₂, h2⟩ := eventually_atTop.mp hlim
  refine ⟨max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := hS β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  exact ⟨ξm, hξm, hmax, (F.mom_fourth_bound hP hρ).trans (h2 β (le_trans (le_max_right _ _) hβ))⟩

end ThermoBlowup
