/-
# Lemma `extcutv4:tails`, the explicit tails (equation `extcutv4:explicit-tails`)

For every fixed `K ≥ 10` there is `C` such that, for all sufficiently large `β`, uniformly in
`ν ∈ [1/2, 1]`, at the matching zero:

`∫_{c₀-P}^{-K log P} V_β ≤ CP^{2-K}`, `∫_{K log P}^∞ V_β ≤ CP^{-K/√2}` and
`e^w ≤ CP^{2-K}` on `0 ≤ x ≤ x(-K log P)` (`ext_explicit_tails`).

* Cold side: beyond `-K_N log P` (`N = K`) the cold suppression of `ext_tails` gives
  `e^w ≤ P^{-K}`; on `[-K_N log P, -K log P]` the relative comparison gives
  `e^w = νP²q_β ≤ 2νP²q ≤ P²e^{η - c₀} ≤ e^{5/4}P^{2-K}`.  With `f ≤ 2β ≤ P` on the cold region
  the mass follows from `cold_tail_from`.
* Hot side: at `x_h = x(K log P)` the relative comparison gives `f(x_h) ≤ 2ϑ(K log P) ≤
  4P^{-K/√2}`; the Riccati bound gives `-f'/f ≥ P_b/25` on `(R, 2]` (`hot_slope_lower`), hence
  `f(x) ≤ f(x_h)e^{-P_b(x - x_h)/25}` and `∫_{x_h}^2 e^wf ≤ 150P_bf(x_h)`; beyond `x = 2` the far
  bound `8P_b²Ae^{-P_b/25}` is absorbed.
-/
import ThermoBlowup.RelBridge

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

/-- `a ≤ P_b/10⁶`. -/
lemma a_le_Pb (F : AsmFacts K K' β ν y) : y.2.2.2.1 ≤ Pstar y.2.2.2.1 / 10 ^ 6 := by
  have haZ := F.a_le_half_Z
  have hZ := F.Z_ge
  have hZ7 : cutZ β ≤ cutZ β ^ 7 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbig := F.hbig
  have hβPb := F.beta_le_Pb
  linarith

/-- **The hot Riccati lower bound** `-f'/f ≥ P_b/25` on `(R, 2]`. -/
lemma hot_slope_lower (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aR β y < ξ) (h2 : ξ ≤ 2) :
    Pstar y.2.2.2.1 / 25 ≤ -asmF' K K' β ν y ξ / asmF K K' β ν y ξ := by
  have hric := G.hotRic ξ h1
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 := F.hν
  have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
  have haP := F.a_le_Pb
  have ha := F.ha
  obtain ⟨hμ0, hμa⟩ := F.hμ
  have hE := (F.hotE ξ h1.le).1
  set a := y.2.2.2.1 with hadef
  set Pb := Pstar a with hPbdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  have h6 : 6 / ξ ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hEw : Pb ^ 2 / 200 ≤ exp (asmW K K' β ν y ξ) := by
    have : Pb ^ 2 / 200 ≤ Pb ^ 2 / (50 * ξ ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    linarith
  set X := (exp (asmW K K' β ν y ξ) - μ) / ν with hX
  have hXl : Pb ^ 2 / 250 ≤ X := by
    have hμP : μ ≤ Pb ^ 2 / 1000 := by
      have : a ≤ Pb ^ 2 / 250 := by nlinarith
      linarith
    have h3 : 0 ≤ exp (asmW K K' β ν y ξ) - μ := by nlinarith
    rw [hX, le_div_iff₀ hν0]
    have := mul_le_mul_of_nonneg_right hν1.2 (by nlinarith : (0 : ℝ) ≤ Pb ^ 2 / 250)
    nlinarith
  have hsq : Pb / 16 ≤ √X := by
    rw [show Pb / 16 = √((Pb / 16) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hrho : rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) ξ =
      -(a * ξ / (2 * ν)) + √((a * ξ / (2 * ν)) ^ 2 + X) := by
    simp only [rhoR, Qf]
    rw [hX]
    congr 1
    · ring
    · congr 1; ring
  have hsq2 : √X ≤ √((a * ξ / (2 * ν)) ^ 2 + X) := Real.sqrt_le_sqrt (by nlinarith)
  have hc : a * ξ / (2 * ν) ≤ 2 * a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hν1.1]
  have hrl : Pb / 16 - 2 * a ≤ rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) ξ := by
    rw [hrho]; linarith
  have := (abs_le.mp hric).1
  linarith

/-- **The hot fuel decay** `f(x) ≤ f(x₀)e^{-P_b(x - x₀)/25}` for `R < x₀ ≤ x ≤ 2`. -/
lemma hot_fuel_decay (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {x₀ x : ℝ}
    (h0 : aR β y < x₀) (h1 : x₀ ≤ x) (h2 : x ≤ 2) :
    asmF K K' β ν y x ≤ asmF K K' β ν y x₀ * exp (-(Pstar y.2.2.2.1 * (x - x₀) / 25)) := by
  have hR0 : 0 ≤ aR β y := by linarith [F.hR1]
  have hφ : ∀ t ∈ Icc x₀ x, HasDerivAt (fun t => log (asmF K K' β ν y t) +
      Pstar y.2.2.2.1 * t / 25)
      (asmF' K K' β ν y t / asmF K K' β ν y t + Pstar y.2.2.2.1 / 25) t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h3 := ((F.ode t ht0).1).log (F.fpos t ht0).ne'
    have h4 := ((hasDerivAt_id t).const_mul (Pstar y.2.2.2.1)).div_const 25
    refine (h3.add h4).congr_deriv ?_
    simp
  have hneg : ∀ t ∈ Icc x₀ x, asmF' K K' β ν y t / asmF K K' β ν y t +
      Pstar y.2.2.2.1 / 25 ≤ 0 := by
    intro t ht
    have := F.hot_slope_lower G (by linarith [ht.1] : aR β y < t) (ht.2.trans h2)
    have e : asmF' K K' β ν y t / asmF K K' β ν y t =
        -(-asmF' K K' β ν y t / asmF K K' β ν y t) := by ring
    linarith
  have h := le_of_hasDerivAt_nonpos hφ hneg le_rfl h1 le_rfl
  have hf0 := F.fpos x₀ (by linarith)
  have hf1 := F.fpos x (by linarith)
  have h3 : log (asmF K K' β ν y x) ≤
      log (asmF K K' β ν y x₀) - Pstar y.2.2.2.1 * (x - x₀) / 25 := by linarith
  calc asmF K K' β ν y x = exp (log (asmF K K' β ν y x)) := (exp_log hf1).symm
    _ ≤ exp (log (asmF K K' β ν y x₀) - Pstar y.2.2.2.1 * (x - x₀) / 25) := exp_le_exp.mpr h3
    _ = asmF K K' β ν y x₀ * exp (-(Pstar y.2.2.2.1 * (x - x₀) / 25)) := by
        rw [sub_eq_add_neg, exp_add, exp_log hf0]

/-- **The hot reaction mass from `x₀ ∈ (R, 2]`**: `∫_{x₀}^2 e^wf ≤ 150P_bf(x₀)`. -/
lemma hot_mass_from' (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {x₀ : ℝ}
    (h0 : aR β y < x₀) (h2 : x₀ ≤ 2) :
    ∫ ξ in x₀..2, asmR K K' β ν y ξ ≤ 150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀ := by
  have hP := F.Pb_pos
  have hf0 := F.fpos x₀ (by linarith [F.hR1])
  set g : ℝ → ℝ := fun ξ => 6 * Pstar y.2.2.2.1 ^ 2 * asmF K K' β ν y x₀ *
    exp (-(Pstar y.2.2.2.1 * (ξ - x₀) / 25)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hpt : ∀ ξ ∈ Ioc x₀ 2, ‖asmR K K' β ν y ξ‖ ≤ g ξ := by
    intro ξ hξ
    have hRξ : aR β y < ξ := by linarith [hξ.1]
    have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
    rw [Real.norm_eq_abs, abs_of_nonneg (F.R_nonneg (by linarith))]
    have hE := (F.hotE ξ hRξ.le).2
    have hf := F.hot_fuel_decay G h0 hξ.1.le hξ.2
    have hf1 := (F.fpos ξ (by linarith)).le
    have hE2 : 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ hξ1)
    unfold asmR
    calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
        ≤ (6 * Pstar y.2.2.2.1 ^ 2) *
          (asmF K K' β ν y x₀ * exp (-(Pstar y.2.2.2.1 * (ξ - x₀) / 25))) :=
          mul_le_mul (hE.trans hE2) hf hf1 (by positivity)
      _ = g ξ := by rw [hg]; ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) h2
    (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
  have hd : ∀ ξ, HasDerivAt (fun ξ => -(150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀) *
      exp (-(Pstar y.2.2.2.1 * (ξ - x₀) / 25))) (g ξ) ξ := by
    intro ξ
    have h1' : HasDerivAt (fun ξ => -(Pstar y.2.2.2.1 * (ξ - x₀) / 25))
        (-(Pstar y.2.2.2.1 / 25)) ξ := by
      have h := ((hasDerivAt_id ξ).const_mul (-(Pstar y.2.2.2.1 / 25))).add_const
        (Pstar y.2.2.2.1 * x₀ / 25)
      convert h using 1
      · funext x; simp only [id]; ring
      · ring
    refine ((h1'.exp).const_mul (-(150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀))).congr_deriv ?_
    rw [hg]; ring
  have hgi : ∫ ξ in x₀..2, g ξ ≤ 150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ)
      (hgc.intervalIntegrable _ _)]
    have h4 : 0 ≤ 150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀ *
        exp (-(Pstar y.2.2.2.1 * (2 - x₀) / 25)) := by positivity
    have e : -(Pstar y.2.2.2.1 * (x₀ - x₀) / 25) = 0 := by ring
    rw [e, exp_zero]
    linarith
  have := le_abs_self (∫ ξ in x₀..2, asmR K K' β ν y ξ)
  rw [Real.norm_eq_abs] at hb
  linarith

/-- **The hot tail beyond `x₀ ∈ (R, 2]`** in the inner variable, from the fuel value `f(x₀)`. -/
lemma hot_tail_from' (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    {x₀ : ℝ} (h1 : aR β y < x₀) (h2 : x₀ ≤ 2) :
    ∫ η in Ioi (innerC0 + P * (x₀ - 1)), momQ K K' β ν y P η * momF K K' β ν y P η ≤
      1 / (ν * P) * (150 * Pstar y.2.2.2.1 * asmF K K' β ν y x₀ +
        8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25))) := by
  have hν0 : 0 < ν := by linarith [F.hν.1]
  rw [integral_Ioi_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP]
  have hx : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) *
      momF K K' β ν y P (innerC0 + P * (ξ - 1)) = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by
      rw [show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring,
        mul_div_cancel_left₀ _ hP.ne']; ring
    unfold momQ momF asmR; rw [e]; ring
  simp only [hx]
  rw [MeasureTheory.integral_const_mul]
  have hx0 : 0 ≤ x₀ := by linarith [F.hR1]
  have hII : IntervalIntegrable (asmR K K' β ν y) volume x₀ 2 := F.intervalIntegrable_R hx0 h2
  rw [← intervalIntegral.integral_interval_add_Ioi' hII F.far_integrable]
  have h3 := F.hot_mass_from' G h1 h2
  obtain ⟨-, h4⟩ := F.far_mass
  have e : P * (1 / (ν * P ^ 2) * ((∫ ξ in x₀..2, asmR K K' β ν y ξ) +
      ∫ ξ in Ioi 2, asmR K K' β ν y ξ)) = 1 / (ν * P) * ((∫ ξ in x₀..2, asmR K K' β ν y ξ) +
      ∫ ξ in Ioi 2, asmR K K' β ν y ξ) := by
    field_simp; try ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)

end AsmFacts

set_option maxHeartbeats 16000000 in
/-- **Lemma `extcutv4:tails`, equation `extcutv4:explicit-tails`**: for every fixed `K ≥ 10`,
`e^w ≤ CP^{2-K}` on `0 ≤ x ≤ x(-K log P)`, `∫_{c₀-P}^{-K log P} V_β ≤ CP^{2-K}` and
`∫_{K log P}^∞ V_β ≤ CP^{-K/√2}` (one may take `C = 2401`). -/
theorem ext_explicit_tails (hF : ColdFamily K K') {Kx : ℝ} (hK : 10 ≤ Kx) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        (∀ ξ ∈ Icc 0 (1 + (-(Kx * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
          exp (asmW K K' β ν y ξ) ≤ C * asmP K K' β ν y ξm ^ (2 - Kx)) ∧
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(Kx * log (asmP K K' β ν y ξm))),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
          C * asmP K K' β ν y ξm ^ (2 - Kx) ∧
        (∫ η in Ioi (Kx * log (asmP K K' β ν y ξm)),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
          C * asmP K K' β ν y ξm ^ (-(Kx / √2)) := by
  refine ⟨2401, by norm_num, ?_⟩
  obtain ⟨KN, hKN0, β₁, hT⟩ := ext_tails hF (N := Kx) (by linarith)
  obtain ⟨Cr, hCr, β₂, hRel⟩ := ext_relative hF (Kc := KN + Kx) (by linarith)
  obtain ⟨β₃, hRF⟩ := rel_facts hF
  obtain ⟨β₄, hS⟩ := asm_scale hF
  -- the far factor
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + Kx / √2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (64 * 2 ^ s) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hX : ∀ᶠ x in atTop, x ^ s * exp (-(1 / 25) * x) ≤ c :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / 25) (by norm_num)).eventually
      (Iic_mem_nhds hc0)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hX
  -- the size of `β`
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 729 * (Cr + 1) * (2 * Kx + 10) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; have : 0 < 2 * Kx + 10 := by linarith
                           positivity
  have hev : ∀ᶠ β in atTop, c₂ * log β ^ 6 ≤ β := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 6)).bound (by positivity : (0 : ℝ) < 1 / c₂)
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with β hβ hβ1
    have hl : 0 ≤ log β := log_nonneg hβ1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6), id,
      abs_of_pos (by linarith)] at hβ
    have := mul_le_mul_of_nonneg_left hβ hc₂0.le
    have e : c₂ * (1 / c₂ * β) = β := by field_simp
    linarith
  obtain ⟨β₅, hβ₅⟩ := eventually_atTop.mp hev
  refine ⟨max (max (max β₁ β₂) (max β₃ X₀)) (max β₄ β₅), fun β hβ ν hν y hy hG => ?_⟩
  have hβ1' : β₁ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ2' : β₂ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ3' : β₃ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hX₀' : X₀ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβ4' : β₄ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ5' : β₅ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨F, G⟩ := hRF β hβ3' ν hν y hy hG
  obtain ⟨ξm, hξm, hmax, hrel⟩ := hRel β hβ2' ν hν y hy hG
  obtain ⟨ξ1, hξ1, hmax1, -, -, -, hsupp⟩ := hT β hβ1' ν hν y hy hG
  rw [asmP_congr hξ1 hξm hmax1 hmax] at hsupp
  obtain ⟨-, ξ4, hξ4, hmax4, hP, hρ⟩ := hS β hβ4' ν hν y hy hG
  rw [asmP_congr hξ4 hξm hmax4 hmax] at hP hρ
  have hsize := hβ₅ β hβ5'
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  clear_value P
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hb := F.hβ
  have hρ' := abs_le.mp hρ
  have ht := F.t_small
  have hcc := innerC0_bounds
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  obtain ⟨hβP, hPβ2⟩ := F.P_bounds hPP1 hPP2
  have hlogβ := F.hlog
  have hZ6 : cutZ β = 6 * log β := rfl
  have hβPb := F.beta_le_Pb
  have hlogP1 : log β ≤ log P := log_le_log hb hβP
  have hlogP2 : log P ≤ 2 * log β := by
    have := log_le_log hP hPβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ log P := by linarith
    by_contra hcon
    have := Real.log_lt_log hP (not_le.mp hcon)
    rw [Real.log_one] at this; linarith
  -- sizes
  have hl1 : (1 : ℝ) ≤ log β := by linarith
  have hl6 : log β ≤ log β ^ 6 := by
    calc log β = log β ^ 1 := (pow_one _).symm
      _ ≤ log β ^ 6 := pow_le_pow_right₀ hl1 (by norm_num)
  have hc₂1 : 2 * Kx + 10 ≤ c₂ := by
    rw [hc₂]
    have h1 : (1 : ℝ) ≤ 729 * (Cr + 1) := by linarith
    have h2 : (0 : ℝ) ≤ 2 * Kx + 10 := by linarith
    nlinarith
  have hc₂2 : 729 * Cr ≤ c₂ := by
    rw [hc₂]
    have h2 : (1 : ℝ) ≤ 2 * Kx + 10 := by linarith
    nlinarith
  have hsz1 : (2 * Kx + 10) * log β ≤ β := by
    have h1 : (2 * Kx + 10) * log β ≤ c₂ * log β := mul_le_mul_of_nonneg_right hc₂1 (by linarith)
    have h2 : c₂ * log β ≤ c₂ * log β ^ 6 := mul_le_mul_of_nonneg_left hl6 hc₂0.le
    linarith
  have hKLP : Kx * log P + 10 ≤ P := by
    have h1 : Kx * log P ≤ Kx * (2 * log β) := mul_le_mul_of_nonneg_left hlogP2 (by linarith)
    linarith
  have ha0 : 0 ≤ y.2.2.2.1 := by linarith [F.ha]
  have haZ := F.a_le_half_Z
  have ha3 : y.2.2.2.1 ≤ 3 * log β := by rw [hZ6] at haZ; linarith
  have ha6 : y.2.2.2.1 ^ 6 ≤ 729 * log β ^ 6 := by
    calc y.2.2.2.1 ^ 6 ≤ (3 * log β) ^ 6 := pow_le_pow_left₀ ha0 ha3 6
      _ = 729 * log β ^ 6 := by ring
  have hsmall : Cr * y.2.2.2.1 ^ 6 / P ≤ 1 := by
    rw [div_le_one hP]
    have h1 : Cr * y.2.2.2.1 ^ 6 ≤ Cr * (729 * log β ^ 6) := mul_le_mul_of_nonneg_left ha6 hCr.le
    have h2 : 729 * Cr * log β ^ 6 ≤ c₂ * log β ^ 6 :=
      mul_le_mul_of_nonneg_right hc₂2 (by positivity)
    linarith
  have key : ∀ a b c d : ℝ, |a| + |b| + |c| ≤ d → |a| ≤ d ∧ |b| ≤ d := fun a b c d h =>
    ⟨by linarith [abs_nonneg b, abs_nonneg c], by linarith [abs_nonneg a, abs_nonneg c]⟩
  have hKl : 0 ≤ Kx * log P := mul_nonneg (by linarith) (by linarith)
  have hKlog : 10 * log P ≤ Kx * log P := mul_le_mul_of_nonneg_right hK (by linarith)
  have hKNl : 0 ≤ KN * log P := mul_nonneg hKN0.le (by linarith)
  -- powers of `P`
  have hPK : P ^ (2 - Kx) = P ^ 2 * P ^ (-Kx) := by
    rw [show (2 : ℝ) - Kx = 2 + -Kx by ring, Real.rpow_add hP, Real.rpow_two]
  have hPK0 : 0 < P ^ (-Kx) := Real.rpow_pos_of_pos hP _
  have hX0 : 0 < P ^ (2 - Kx) := Real.rpow_pos_of_pos hP _
  have hKK : P ^ (-Kx) ≤ P ^ (2 - Kx) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hc8 : exp (-innerC0) ≤ 8 := by
    have h1 : exp (-innerC0) ≤ exp 2 := exp_le_exp.mpr (by linarith [hcc.1])
    have h2 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := (exp_pos 1).le
    nlinarith
  -- the cold endpoints
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = 1 + (-(KN * log P) - innerC0) / P := ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ xc, xc = 1 + (-(Kx * log P) - innerC0) / P := ⟨_, rfl⟩
  have exc : innerC0 + P * (xc - 1) = -(Kx * log P) := by
    rw [hxc, show 1 + (-(Kx * log P) - innerC0) / P - 1 = (-(Kx * log P) - innerC0) / P by ring,
      mul_div_cancel₀ _ hP.ne']; ring
  have ex1 : P * (x1 - 1) = -(KN * log P) - innerC0 := by
    rw [hx1, show 1 + (-(KN * log P) - innerC0) / P - 1 = (-(KN * log P) - innerC0) / P by ring,
      mul_div_cancel₀ _ hP.ne']
  have hxc0 : 0 ≤ xc := by
    have : -1 ≤ (-(Kx * log P) - innerC0) / P := by rw [le_div_iff₀ hP]; linarith [hcc.2]
    rw [hxc]; linarith
  have hL' : Pstar y.2.2.2.1 * (aEll β y - 1) = -cutZ β - innerC0 := by
    have := F.hηℓ; linarith
  have hxcℓ : xc ≤ aEll β y := by
    obtain ⟨T, hT⟩ : ∃ T, T = Kx * log P + innerC0 := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; linarith [hcc.1]
    have hT1 : (1 - 1 / 10 ^ 5) * T ≤ Pstar y.2.2.2.1 * T / P := by
      rw [le_div_iff₀ hP]
      have h1 := mul_le_mul_of_nonneg_left hPP2 hT0
      have h2 : 0 ≤ T * Pstar y.2.2.2.1 := mul_nonneg hT0 hPb.le
      nlinarith
    have e3 : Pstar y.2.2.2.1 * (xc - 1) = -(Pstar y.2.2.2.1 * T / P) := by
      rw [hxc, hT]; ring
    have h4 : Pstar y.2.2.2.1 * (xc - 1) ≤ Pstar y.2.2.2.1 * (aEll β y - 1) := by
      rw [hL', e3, hZ6]
      linarith
    have := le_of_mul_le_mul_left h4 hPb
    linarith
  have hxc1 : xc ≤ 1 := hxcℓ.trans F.hℓ1.le
  -- the cold pointwise bound
  have hcold_pt : ∀ ξ ∈ Icc 0 xc, exp (asmW K K' β ν y ξ) ≤ 8 * P ^ (2 - Kx) := by
    intro ξ hξ
    by_cases h1 : ξ ≤ x1
    · have hm : ξ ∈ Icc 0 (1 + (-(KN * log P) - innerC0) / P) :=
        ⟨hξ.1, by rw [← hx1]; exact h1⟩
      have := hsupp ξ hm
      linarith
    · have h1' := not_le.mp h1
      obtain ⟨η, hη⟩ : ∃ η, η = innerC0 + P * (ξ - 1) := ⟨_, rfl⟩
      have hηξ : 1 + (η - innerC0) / P = ξ := by
        rw [hη, show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring,
          mul_div_cancel_left₀ _ hP.ne']; ring
      have hη1 : -(KN * log P) < η := by
        have : P * (x1 - 1) < P * (ξ - 1) := mul_lt_mul_of_pos_left (by linarith) hP
        rw [hη]; linarith
      have hη2 : η ≤ -(Kx * log P) := by
        have : P * (ξ - 1) ≤ P * (xc - 1) := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hP.le
        rw [hη]; linarith
      have hηabs : |η| ≤ (KN + Kx) * log P := by
        rw [abs_of_nonpos (by linarith)]; linarith
      obtain ⟨hq1, -⟩ := key _ _ _ _ (hrel η hηabs).1
      have hq : 0 < innerQ η := by unfold innerQ; positivity
      have hm : momQ K K' β ν y P η ≤ 2 * innerQ η := by
        have h2 : momQ K K' β ν y P η / innerQ η ≤ 2 := by
          linarith [(abs_le.mp (hq1.trans hsmall)).2]
        rwa [div_le_iff₀ hq] at h2
      have hmq : momQ K K' β ν y P η = exp (asmW K K' β ν y ξ) / (ν * P ^ 2) := by
        unfold momQ; rw [hηξ]
      rw [hmq, div_le_iff₀ (by positivity)] at hm
      have hθ := (innerTheta_sub_le (by linarith : η ≤ 0)).1
      have hqe : 2 * innerQ η ≤ exp η * exp (-innerC0) := by
        unfold innerQ
        rw [← exp_add]
        have : exp (-innerTheta η) ≤ exp (η + -innerC0) := exp_le_exp.mpr (by linarith)
        linarith
      have hηP : exp η ≤ P ^ (-Kx) := by
        rw [Real.rpow_def_of_pos hP]
        exact exp_le_exp.mpr (by linarith)
      have hfin : 2 * innerQ η * (ν * P ^ 2) ≤ 8 * (P ^ 2 * P ^ (-Kx)) := by
        have h3 : 2 * innerQ η ≤ P ^ (-Kx) * 8 :=
          hqe.trans (mul_le_mul hηP hc8 (exp_pos _).le hPK0.le)
        have h4 : ν * P ^ 2 ≤ P ^ 2 := mul_le_of_le_one_left (sq_nonneg P) F.hν.2
        calc 2 * innerQ η * (ν * P ^ 2) ≤ (P ^ (-Kx) * 8) * P ^ 2 :=
              mul_le_mul h3 h4 (by positivity) (by positivity)
          _ = 8 * (P ^ 2 * P ^ (-Kx)) := by ring
      rw [hPK]; linarith
  -- the cold mass
  have hcoldR : ∀ ξ ∈ Icc 0 xc, asmR K K' β ν y ξ ≤ 16 * β * P ^ (2 - Kx) := by
    intro ξ hξ
    have hE := hcold_pt ξ hξ
    obtain ⟨hf1, -, hcp0, hcp2, -⟩ := F.cold ξ ⟨hξ.1, hξ.2.trans hxcℓ⟩
    have hf : asmF K K' β ν y ξ ≤ 2 * β := by
      rw [hf1]
      have h3 : ν * (cPiece K K' β ν y).1 ξ ≤ 1 * 2 := mul_le_mul F.hν.2 hcp2 hcp0.le (by norm_num)
      calc β * ν * (cPiece K K' β ν y).1 ξ = β * (ν * (cPiece K K' β ν y).1 ξ) := by ring
        _ ≤ β * (1 * 2) := mul_le_mul_of_nonneg_left h3 hb.le
        _ = 2 * β := by ring
    have hf0 := (F.fpos ξ hξ.1).le
    unfold asmR
    calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ ≤ (8 * P ^ (2 - Kx)) * (2 * β) :=
          mul_le_mul hE hf hf0 (by positivity)
      _ = 16 * β * P ^ (2 - Kx) := by ring
  have hcold := F.cold_tail_from hP hxc0 hxc1 (M := 16 * β * P ^ (2 - Kx)) hcoldR
  rw [exc] at hcold
  have hβν : β ≤ 2 * (ν * P) := by nlinarith [F.hν.1]
  have hcold' : 16 * β * P ^ (2 - Kx) / (ν * P) ≤ 2401 * P ^ (2 - Kx) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hβν hX0.le
    have h2 : 0 ≤ P ^ (2 - Kx) * (ν * P) := by positivity
    nlinarith
  -- the hot endpoint `x_h = x(K log P)`
  obtain ⟨xh, hxh⟩ : ∃ xh, xh = 1 + (Kx * log P - innerC0) / P := ⟨_, rfl⟩
  have exh : innerC0 + P * (xh - 1) = Kx * log P := by
    rw [hxh, show 1 + (Kx * log P - innerC0) / P - 1 = (Kx * log P - innerC0) / P by ring,
      mul_div_cancel₀ _ hP.ne']; ring
  have hxh2 : xh ≤ 2 := by
    have : (Kx * log P - innerC0) / P ≤ 1 := by rw [div_le_iff₀ hP]; linarith [hcc.1]
    rw [hxh]; linarith
  have hR' : Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β - innerC0 := by
    have := F.hηR; linarith
  have hxhR : aR β y < xh := by
    obtain ⟨T, hT⟩ : ∃ T, T = Kx * log P - innerC0 := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; linarith [hcc.2]
    have hT1 : (1 - 1 / 10 ^ 5) * T ≤ Pstar y.2.2.2.1 * T / P := by
      rw [le_div_iff₀ hP]
      have h1 := mul_le_mul_of_nonneg_left hPP2 hT0
      have h2 : 0 ≤ T * Pstar y.2.2.2.1 := mul_nonneg hT0 hPb.le
      nlinarith
    have e3 : Pstar y.2.2.2.1 * (xh - 1) = Pstar y.2.2.2.1 * T / P := by
      rw [hxh, hT]; ring
    have h4 : Pstar y.2.2.2.1 * (aR β y - 1) < Pstar y.2.2.2.1 * (xh - 1) := by
      rw [hR', e3, hZ6]
      linarith
    have := lt_of_mul_lt_mul_left h4 hPb.le
    linarith
  have hhot := F.hot_tail_from' G hP hxhR hxh2
  rw [exh] at hhot
  -- the fuel at `x_h`
  have hY0 : 0 < P ^ (-(Kx / √2)) := Real.rpow_pos_of_pos hP _
  have hfx : asmF K K' β ν y xh ≤ 4 * P ^ (-(Kx / √2)) := by
    have hηabs : |Kx * log P| ≤ (KN + Kx) * log P := by
      rw [abs_of_nonneg hKl]; linarith
    obtain ⟨-, hf1⟩ := key _ _ _ _ (hrel (Kx * log P) hηabs).1
    have hθ0 := innerTheta_pos (Kx * log P)
    have hm : momF K K' β ν y P (Kx * log P) ≤ 2 * innerTheta (Kx * log P) := by
      have h2 : momF K K' β ν y P (Kx * log P) / innerTheta (Kx * log P) ≤ 2 := by
        linarith [(abs_le.mp (hf1.trans hsmall)).2]
      rwa [div_le_iff₀ hθ0] at h2
    have hmf : momF K K' β ν y P (Kx * log P) = asmF K K' β ν y xh := by
      unfold momF; rw [hxh]
    rw [hmf] at hm
    have hθ := innerTheta_le_exp hKl
    have he : exp (-(Kx * log P / √2)) = P ^ (-(Kx / √2)) := by
      rw [Real.rpow_def_of_pos hP]; congr 1; ring
    rw [he] at hθ
    have hCp : Cplus * P ^ (-(Kx / √2)) ≤ 2 * P ^ (-(Kx / √2)) :=
      mul_le_mul_of_nonneg_right Cplus_lt_two.le hY0.le
    linarith
  -- the far factor `64Pe^{-P_b/25} ≤ P^{-K/√2}`
  have hfar : 64 * P * exp (-(Pstar y.2.2.2.1 / 25)) ≤ P ^ (-(Kx / √2)) := by
    have hXb := hX₀ (Pstar y.2.2.2.1) (by linarith)
    have e1 : exp (-(1 / 25) * Pstar y.2.2.2.1) = exp (-(Pstar y.2.2.2.1 / 25)) := by
      congr 1; ring
    rw [e1] at hXb
    have hPbP : Pstar y.2.2.2.1 ≤ 2 * P := by linarith
    have hPN1 : P ^ s ≤ 2 ^ s * Pstar y.2.2.2.1 ^ s := by
      rw [← Real.mul_rpow (by norm_num) hPb.le]
      exact Real.rpow_le_rpow hP.le (by linarith) hs0.le
    have hc' : 64 * 2 ^ s * c = 1 := by rw [hc]; field_simp
    have h2 : 64 * (P ^ s * exp (-(Pstar y.2.2.2.1 / 25))) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_right hPN1 (exp_pos (-(Pstar y.2.2.2.1 / 25))).le
      have h4 : 2 ^ s * Pstar y.2.2.2.1 ^ s * exp (-(Pstar y.2.2.2.1 / 25)) ≤ 2 ^ s * c := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hXb (by positivity)
      nlinarith
    have e2 : P ^ s = P ^ (Kx / √2) * P := by
      rw [hs, Real.rpow_add hP, Real.rpow_one]; ring
    rw [e2] at h2
    have hPN : 0 < P ^ (Kx / √2) := Real.rpow_pos_of_pos hP _
    rw [Real.rpow_neg hP.le, ← one_div, le_div_iff₀ hPN]
    nlinarith [exp_pos (-(Pstar y.2.2.2.1 / 25))]
  -- the hot tail
  have hA0 : 0 < hotA β y.1 y.2.1 := F.hA.1
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
    have h := F.hA.2
    have : 6 / β ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hb7 3
      norm_num at this ⊢; linarith
    linarith
  have hPbP : Pstar y.2.2.2.1 ≤ 2 * P := by linarith
  have hνP : 1 / (ν * P) ≤ 2 / P := by
    rw [div_le_div_iff₀ (by positivity) hP]; nlinarith [F.hν.1]
  have hfxh0 := (F.fpos xh (by linarith [F.hR1])).le
  have hhot' : 1 / (ν * P) * (150 * Pstar y.2.2.2.1 * asmF K K' β ν y xh +
      8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25))) ≤
      2401 * P ^ (-(Kx / √2)) := by
    have hS0 : 0 ≤ 150 * Pstar y.2.2.2.1 * asmF K K' β ν y xh +
        8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) := by
      positivity
    have a1 : 150 * Pstar y.2.2.2.1 * asmF K K' β ν y xh ≤
        150 * (2 * P) * (4 * P ^ (-(Kx / √2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPbP (by norm_num)) hfx hfxh0 (by positivity)
    have a2 : 8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) ≤
        8 * (2 * P) ^ 2 * 1 * exp (-(Pstar y.2.2.2.1 / 25)) := by
      have a3 : 8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 ≤ 8 * (2 * P) ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPb.le hPbP 2) (by norm_num))
          hA1 hA0.le (by positivity)
      exact mul_le_mul_of_nonneg_right a3 (exp_pos _).le
    have hsum : 150 * Pstar y.2.2.2.1 * asmF K K' β ν y xh +
        8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) ≤
        1200 * P * P ^ (-(Kx / √2)) + 32 * P ^ 2 * exp (-(Pstar y.2.2.2.1 / 25)) := by
      linarith
    have h1 := mul_le_mul hνP hsum hS0 (by positivity)
    have e : 2 / P * (1200 * P * P ^ (-(Kx / √2)) + 32 * P ^ 2 * exp (-(Pstar y.2.2.2.1 / 25))) =
        2400 * P ^ (-(Kx / √2)) + 64 * P * exp (-(Pstar y.2.2.2.1 / 25)) := by
      field_simp; ring
    rw [e] at h1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ξ hξ
    have hξ' : ξ ∈ Icc 0 xc := by rw [hxc]; exact hξ
    linarith [hcold_pt ξ hξ']
  · linarith
  · linarith

end ThermoBlowup
