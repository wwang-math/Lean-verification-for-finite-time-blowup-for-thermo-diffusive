/-
# Lemma `rc9:riccati` and Proposition `rc9:rel` for the constructed family

For the constructed profile (`asmF`, `asmW` at a zero `y` of the matching equations, with the
maximum scale `P = (2e^{w(ξ_m)}/ν)^{1/2}`), in the variable `η = c₀ + P(x − 1)`:

* `rc_riccati`: `g = −∂_η log f_β = −f'(x)/(Pf(x))` solves `(rc9:ricc)`,
  `g_η = g² + b₀g − q_β + μ/(νP²)` with `b₀ = ax/(νP)`.
* `ric_abstract`, `ric_family`: (H1)–(H3) (`profile_hyp_H`), the facts of the assembly
  (`asm_facts`) and the general forms of Lemma `rc9:riccati` (`riccati_le`, `riccati_lower`,
  `riccati_large`) give, for large `β`: `q_β ≤ 1/2` (so `ḡ = 1/√2`), `g ≤ 1/√2` on the half
  line, `g ≥ 1/40` on `[20, P/164]` (`c_h = 1/400`, `η_h = 20`), and, for `η₀ ≥ 20` with
  `q ≥ 0.46` beyond `η₀`, `0.6 ≤ g ≤ 1/√2` on `[η₀, K₁ log P]` and `f_β(η₀) ≥ ϑ(η₀)/2`.
  The statements for the family are `riccati_family` ((a), (b)) and `riccati_family_c` ((c)).
* `rc_w_derivs`, `rc_weq_alg`: Lemma `rc9:fuelid` and the change of variables turn
  `(rc9:chiu)` into `(rc9:weq)` for `w = χ_u/f`.
* `rel_of_ricfacts`, `relative_fuel_family`: Proposition `rc9:rel` for the constructed family.
-/
import ThermoBlowup.ProfileHyp
import ThermoBlowup.AssemblyFacts
import ThermoBlowup.RiccatiBounds
import ThermoBlowup.RelativeFuel

open Real Set Filter Topology

namespace ThermoBlowup

/-- `x(η) = 1 + (η − c₀)/P`. -/
noncomputable def rcX (P η : ℝ) : ℝ := 1 + (η - innerC0) / P

/-- `g(η) = −∂_η log f(x(η)) = −f'(x)/(Pf(x))`. -/
noncomputable def rcG (P : ℝ) (f f' : ℝ → ℝ) (η : ℝ) : ℝ :=
  -(f' (rcX P η)) / (P * f (rcX P η))

lemma hasDerivAt_rcX (P η : ℝ) : HasDerivAt (rcX P) (1 / P) η := by
  show HasDerivAt (fun η => 1 + (η - innerC0) / P) (1 / P) η
  exact (((hasDerivAt_id' η).sub_const innerC0).div_const P).const_add 1

lemma continuous_rcX (P : ℝ) : Continuous (rcX P) := by
  show Continuous (fun η => 1 + (η - innerC0) / P)
  fun_prop

lemma rcX_nonneg {P η : ℝ} (hP : 0 < P) (h : innerC0 - P ≤ η) : 0 ≤ rcX P η := by
  unfold rcX
  have : -1 ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
  linarith

lemma rcX_pos {P η : ℝ} (hP : 0 < P) (h : innerC0 - P < η) : 0 < rcX P η := by
  unfold rcX
  have : -1 < (η - innerC0) / P := by rw [lt_div_iff₀ hP]; linarith
  linarith

lemma rcX_le_two {P η : ℝ} (hP : 0 < P) (h : η ≤ innerC0 + P) : rcX P η ≤ 2 := by
  unfold rcX
  have : (η - innerC0) / P ≤ 1 := by rw [div_le_iff₀ hP]; linarith
  linarith

lemma rcX_mono {P η η' : ℝ} (hP : 0 < P) (h : η ≤ η') : rcX P η ≤ rcX P η' := by
  unfold rcX
  have := div_le_div_of_nonneg_right (sub_le_sub_right h innerC0) hP.le
  linarith

lemma rc_eta_of {P η : ℝ} (hP : 0 < P) : innerC0 + P * (rcX P η - 1) = η := by
  unfold rcX
  have : P * ((η - innerC0) / P) = η - innerC0 := mul_div_cancel₀ _ hP.ne'
  linarith

lemma rcX_of_eta {P ξ : ℝ} (hP : 0 < P) : rcX P (innerC0 + P * (ξ - 1)) = ξ := by
  unfold rcX
  have : P * (ξ - 1) / P = ξ - 1 := mul_div_cancel_left₀ _ hP.ne'
  rw [show innerC0 + P * (ξ - 1) - innerC0 = P * (ξ - 1) by ring, this]
  ring

/-- **The Riccati equation `(rc9:ricc)`**: with `g = −f'(x)/(Pf(x))`, `x = x(η)`,
`∂_η f(x(η)) = −g f` and `g_η = g² + b₀g − q_β + μ/(νP²)`, `b₀ = ax/(νP)`, `q_β = e^w/(νP²)`. -/
lemma rc_riccati {a μ ν P η : ℝ} {f f' w w' : ℝ → ℝ} (hν : 0 < ν) (hP : 0 < P)
    (hode : PhysODE a μ ν f f' w w' (rcX P η)) (hf : 0 < f (rcX P η)) :
    HasDerivAt (fun η => f (rcX P η)) (-(rcG P f f' η) * f (rcX P η)) η ∧
    HasDerivAt (rcG P f f')
      (rcG P f f' η ^ 2 + a * rcX P η / (ν * P) * rcG P f f' η -
        exp (w (rcX P η)) / (ν * P ^ 2) + μ / (ν * P ^ 2)) η := by
  obtain ⟨h1, h2, -, -⟩ := hode
  have hX := hasDerivAt_rcX P η
  have d1 : HasDerivAt (fun η => f (rcX P η)) (f' (rcX P η) * (1 / P)) η := h1.comp η hX
  have d2 : HasDerivAt (fun η => -(f' (rcX P η)))
      (-((a * rcX P η * f' (rcX P η) - (μ - exp (w (rcX P η))) * f (rcX P η)) / ν *
        (1 / P))) η := (h2.comp η hX).neg
  have d3 : HasDerivAt (fun η => P * f (rcX P η)) (P * (f' (rcX P η) * (1 / P))) η :=
    d1.const_mul P
  have hfne : f (rcX P η) ≠ 0 := hf.ne'
  have hPne : P ≠ 0 := hP.ne'
  have hνne : ν ≠ 0 := hν.ne'
  refine ⟨?_, ?_⟩
  · refine d1.congr_deriv ?_
    unfold rcG
    field_simp
  · have d4 : HasDerivAt (rcG P f f') _ η := d2.div d3 (mul_ne_zero hPne hfne)
    refine d4.congr_deriv ?_
    unfold rcG
    field_simp
    ring

/-- `a⁶(1 + K log P)/P ≤ ε` once `P ≥ e^{a/3}` and `a` is large. -/
lemma rc_small {a P K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (ha : 3 ≤ a) (hP : exp (a / 3) ≤ P)
    (haε : 3 * (3 ^ 6 * 40320 * (1 + K)) / ε ≤ a) :
    a ^ 6 * (1 + K * log P) / P ≤ ε := by
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) hP
  have hat : a / 3 ≤ log P := by
    rw [← log_exp (a / 3)]; exact log_le_log (exp_pos _) hP
  have hPt : P = exp (log P) := (exp_log hP0).symm
  have ht1 : 1 ≤ log P := by linarith
  have ht0 : 0 < log P := by linarith
  have hexp : log P ^ 8 / 40320 ≤ exp (log P) := by
    have h := Real.pow_div_factorial_le_exp (log P) ht0.le 8
    have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8] at h
    exact h
  have ha6 : a ^ 6 ≤ (3 * log P) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h1 : 1 + K * log P ≤ (1 + K) * log P := by nlinarith
  have hεa : 3 * (3 ^ 6 * 40320 * (1 + K)) ≤ ε * a := by
    rw [div_le_iff₀ hε] at haε; linarith
  have hεt : 3 ^ 6 * 40320 * (1 + K) ≤ ε * log P := by
    have := mul_le_mul_of_nonneg_left (show a ≤ 3 * log P by linarith) hε.le
    linarith
  rw [div_le_iff₀ hP0]
  have hK1 : 0 ≤ 1 + K * log P := by nlinarith
  have ht7 : 0 ≤ log P ^ 7 := by positivity
  calc a ^ 6 * (1 + K * log P) ≤ (3 * log P) ^ 6 * ((1 + K) * log P) :=
        mul_le_mul ha6 h1 hK1 (by positivity)
    _ = (3 ^ 6 * 40320 * (1 + K)) * log P ^ 7 / 40320 := by ring
    _ ≤ (ε * log P) * log P ^ 7 / 40320 := by gcongr
    _ = ε * (log P ^ 8 / 40320) := by ring
    _ ≤ ε * exp (log P) := by gcongr
    _ = ε * P := by rw [← hPt]

/-- The smallness of `b₀ + μ/(νP²)` on `0 ≤ x ≤ 2`. -/
lemma rc_b0k {a μ ν P X : ℝ} (ha : 0 ≤ a) (hν : 1 / 2 ≤ ν) (hP : 1 ≤ P)
    (hμ : 4 * μ ≤ a) (hX0 : 0 ≤ X) (hX : X ≤ 2) (haP : a * 14400 ≤ P) :
    0 ≤ a * X / (ν * P) ∧ a * X / (ν * P) + μ / (ν * P ^ 2) ≤ 1 / 3200 := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  refine ⟨by positivity, ?_⟩
  have h1 : a * X / (ν * P) ≤ 4 * a / P := by
    rw [div_le_div_iff₀ (by positivity) hP0]
    have : 0 ≤ a * P * (4 * ν - X) := mul_nonneg (mul_nonneg ha hP0.le) (by linarith)
    nlinarith
  have h2 : μ / (ν * P ^ 2) ≤ a / (2 * P) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : 2 * μ ≤ a * ν * P := by
      have e1 : a * (1 / 2) ≤ a * ν := mul_le_mul_of_nonneg_left hν ha
      have e2 : a * ν * 1 ≤ a * ν * P := mul_le_mul_of_nonneg_left hP (by positivity)
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 hP0.le
    nlinarith
  have h3 : 4 * a / P + a / (2 * P) = 9 * a / (2 * P) := by field_simp; ring
  have h4 : 9 * a / (2 * P) ≤ 1 / 3200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- The conclusions of Lemma `rc9:riccati` for one profile, in the variable `η`. -/
structure RicFacts (f f' w : ℝ → ℝ) (a μ ν P η₀ K₁ : ℝ) : Prop where
  P1 : 1 ≤ P
  low : innerC0 - P < 20
  xnn : ∀ η ≥ innerC0 - P, 0 ≤ rcX P η
  fpos : ∀ η ≥ innerC0 - P, 0 < f (rcX P η)
  fd : ∀ η ≥ innerC0 - P,
    HasDerivAt (fun η => f (rcX P η)) (-(rcG P f f' η) * f (rcX P η)) η
  ric : ∀ η ≥ innerC0 - P, HasDerivAt (rcG P f f')
    (rcG P f f' η ^ 2 + a * rcX P η / (ν * P) * rcG P f f' η -
      exp (w (rcX P η)) / (ν * P ^ 2) + μ / (ν * P ^ 2)) η
  qle : ∀ η ≥ innerC0 - P, exp (w (rcX P η)) / (ν * P ^ 2) ≤ 1 / 2
  gle : ∀ η ≥ innerC0 - P, rcG P f f' η ≤ 1 / √2
  glow : ∀ η ∈ Icc 20 (P / 164), 1 / 40 ≤ rcG P f f' η
  gc : ∀ η ∈ Icc η₀ (K₁ * log P), 3 / 5 ≤ rcG P f f' η
  f₀ : innerTheta η₀ / 2 ≤ f (rcX P η₀)
  x2 : ∀ η ∈ Icc η₀ (K₁ * log P), rcX P η ≤ 2

set_option maxHeartbeats 4000000 in
/-- **Lemma `rc9:riccati` from (H1)–(H3)** for one profile: the abstract form. The threshold
`A` on `a` depends only on `η₀`, `K₁`, `C`, `M`. -/
theorem ric_abstract {η₀ K₁ C M : ℝ} (hη₀ : 20 ≤ η₀) (hC : 0 < C) (hM : |K₁| + 1 ≤ M)
    (hq₀ : ∀ η ≥ η₀, 23 / 50 ≤ innerQ η) :
    ∃ A : ℝ, ∀ (a μ ν P : ℝ) (f f' w w' : ℝ → ℝ), A ≤ a → 1 / 2 ≤ ν → ν ≤ 1 →
      0 < μ → 4 * μ ≤ a → (∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ) → (∀ ξ ≥ 0, 0 < f ξ) →
      exp (a / 3) ≤ P → (∀ ξ ≥ 0, exp (w ξ) / (ν * P ^ 2) ≤ 1 / 2) →
      (∀ η, |η| ≤ M * log P → |exp (w (rcX P η)) / (ν * P ^ 2) - innerQ η| +
          |f (rcX P η) - innerTheta η| ≤ C * a ^ 6 / P * (1 + |η|)) →
      (∀ ξ, 20 ≤ innerC0 + P * (ξ - 1) → ξ ≤ 2 →
          1 / 400 ≤ exp (w ξ) / (ν * P ^ 2) * (1 - f ξ)) →
      (∀ ξ, 20 ≤ innerC0 + P * (ξ - 1) → ξ ≤ 2 →
          f ξ ≤ 23 * exp (-((innerC0 + P * (ξ - 1) - 20) / 50))) →
      RicFacts f f' w a μ ν P η₀ K₁ := by
  have hθ20 := innerTheta_pos 20
  have hθ0 := innerTheta_pos η₀
  obtain ⟨P₀, hP₀⟩ := riccati_large (c_h := 1 / 400) (δ := innerTheta 20 / 2) (C_f := 23)
    (c₀ := innerC0) (η_h := 20) (η₀ := η₀) (K₁ := K₁) (by norm_num) (by norm_num)
    (by linarith) hη₀
  obtain ⟨P₁, hP₁⟩ := riccati_lower (c_h := 1 / 400) (δ := innerTheta 20 / 2) (C_f := 23)
    (c₀ := innerC0) (η_h := 20) (by norm_num) (by norm_num) (by linarith)
  have hs : √(1 / 400 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  have he164 : ∀ P : ℝ, (1 : ℝ) / 20 / 2 / (4 + 4 * (1 / 20 / 2)) * P = 1 / 164 * P :=
    fun P => by norm_num
  have hcabs : 0 ≤ |innerC0| := abs_nonneg _
  have h1η : (0 : ℝ) < 1 + η₀ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (1 / 14400) (1 / (41 + |innerC0|)))
      (min (1 / (82000 * C)) (min (innerTheta 20 / (42 * C))
        (innerTheta η₀ / (2 * C * (1 + η₀))))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    refine lt_min (lt_min (by norm_num) (div_pos one_pos (by positivity)))
      (lt_min (div_pos one_pos (by linarith)) (lt_min ?_ ?_))
    · exact div_pos hθ20 (by linarith)
    · exact div_pos hθ0 (mul_pos (by linarith) h1η)
  have hε1 : ε * 14400 ≤ 1 := by
    have : ε ≤ 1 / 14400 := by rw [hε]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num)] at this; exact this
  have hε2 : ε * (41 + |innerC0|) ≤ 1 := by
    have : ε ≤ 1 / (41 + |innerC0|) := by
      rw [hε]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; exact this
  have hε3 : ε * (82000 * C) ≤ 1 := by
    have : ε ≤ 1 / (82000 * C) := by
      rw [hε]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this; exact this
  have hε4 : ε * (42 * C) ≤ innerTheta 20 := by
    have : ε ≤ innerTheta 20 / (42 * C) := by
      rw [hε]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at this; exact this
  have hε5 : ε * (2 * C * (1 + η₀)) ≤ innerTheta η₀ := by
    have : ε ≤ innerTheta η₀ / (2 * C * (1 + η₀)) := by
      rw [hε]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [le_div_iff₀ (mul_pos (by linarith) h1η)] at this; exact this
  refine ⟨max (max (3 * max P₀ P₁) (3 * η₀ + 120))
    (max 50000 (3 * (3 ^ 6 * 40320 * (1 + (|K₁| + 1))) / ε)), ?_⟩
  intro a μ ν P f f' w w' haA hν1 hν2 hμ0 hμa hode hfpos hPa hq hH2 hH3a hH3c
  have haP₀ : 3 * max P₀ P₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haA
  have haη : 3 * η₀ + 120 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haA
  have ha5 : 50000 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) haA
  have haε : 3 * (3 ^ 6 * 40320 * (1 + (|K₁| + 1))) / ε ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) haA
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) hPa
  have ha0 : 0 ≤ a := by linarith
  have hPa' : a / 3 + 1 ≤ P := le_trans (add_one_le_exp _) hPa
  have hlogP : a / 3 ≤ log P := by
    rw [← log_exp (a / 3)]; exact log_le_log (exp_pos _) hPa
  have hP1 : 1 ≤ P := by linarith
  have hlog0 : 0 ≤ log P := by linarith
  have hPP₀ : P₀ ≤ P := by linarith [le_max_left P₀ P₁]
  have hPP₁ : P₁ ≤ P := by linarith [le_max_right P₀ P₁]
  -- the smallness `a⁶(1 + (|K₁|+1) log P) ≤ εP`
  have hD := rc_small (K := |K₁| + 1) (by positivity) hε0 (by linarith) hPa haε
  rw [div_le_iff₀ hP0] at hD
  have hKl : 0 ≤ |K₁| * log P := mul_nonneg (abs_nonneg _) hlog0
  have hT1 : 1 ≤ 1 + |K₁| * log P := by linarith
  have hTK : 1 + |K₁| * log P ≤ 1 + (|K₁| + 1) * log P := by nlinarith
  have ha1 : 1 ≤ a := by linarith
  have ha6 : a ≤ a ^ 6 := le_self_pow₀ ha1 (by norm_num)
  have h16 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
  have hm6T : a ^ 6 * (1 + |K₁| * log P) ≤ ε * P :=
    le_trans (mul_le_mul_of_nonneg_left hTK (by positivity)) hD
  have hm6 : a ^ 6 ≤ ε * P := le_trans (le_mul_of_one_le_right (by positivity) hT1) hm6T
  have hma : a ≤ ε * P := le_trans ha6 hm6
  have hmT : 1 + |K₁| * log P ≤ ε * P :=
    le_trans (le_mul_of_one_le_left (by linarith) h16) hm6T
  -- the consequences used below
  have F1 : a * 14400 ≤ P := by
    have := mul_le_mul_of_nonneg_right hε1 hP0.le
    nlinarith
  have F2 : |K₁| * log P + 41 + |innerC0| ≤ P := by
    have h1 : (41 + |innerC0|) * (1 + |K₁| * log P) ≤ (41 + |innerC0|) * (ε * P) :=
      mul_le_mul_of_nonneg_left hmT (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hε2 hP0.le
    have h3 : 0 ≤ |K₁| * log P * (40 + |innerC0|) := mul_nonneg hKl (by positivity)
    nlinarith
  have F3 : 82000 * C * (a ^ 6 * (1 + |K₁| * log P)) ≤ P := by
    have h1 := mul_le_mul_of_nonneg_left hm6T (by linarith : (0 : ℝ) ≤ 82000 * C)
    have h2 := mul_le_mul_of_nonneg_right hε3 hP0.le
    nlinarith
  have F4 : 42 * C * a ^ 6 ≤ innerTheta 20 * P := by
    have h1 := mul_le_mul_of_nonneg_left hm6 (by linarith : (0 : ℝ) ≤ 42 * C)
    have h2 := mul_le_mul_of_nonneg_right hε4 hP0.le
    nlinarith
  have F5 : 2 * C * (1 + η₀) * a ^ 6 ≤ innerTheta η₀ * P := by
    have h1 := mul_le_mul_of_nonneg_left hm6 (mul_pos (by linarith : (0:ℝ) < 2 * C) h1η).le
    have h2 := mul_le_mul_of_nonneg_right hε5 hP0.le
    nlinarith
  -- ranges
  have hc1 := le_abs_self innerC0
  have hc2 := neg_abs_le innerC0
  have hlow : innerC0 - P < 20 := by linarith
  have hcP : 20 ≤ innerC0 + P := by linarith
  have hK₁l : K₁ * log P ≤ |K₁| * log P := mul_le_mul_of_nonneg_right (le_abs_self K₁) hlog0
  have hKc : K₁ * log P + 40 ≤ innerC0 + P := by linarith
  have hlogη : η₀ + 40 ≤ log P := by linarith
  have hMl : (|K₁| + 1) * log P ≤ M * log P := mul_le_mul_of_nonneg_right hM hlog0
  -- pointwise facts on the half line `η ≥ c₀ - P`
  have hxnn : ∀ η ≥ innerC0 - P, 0 ≤ rcX P η := fun η hη => rcX_nonneg hP0 hη
  have hfp : ∀ η ≥ innerC0 - P, 0 < f (rcX P η) := fun η hη => hfpos _ (hxnn η hη)
  have hRic : ∀ η ≥ innerC0 - P,
      HasDerivAt (fun η => f (rcX P η)) (-(rcG P f f' η) * f (rcX P η)) η ∧
      HasDerivAt (rcG P f f')
        (rcG P f f' η ^ 2 + a * rcX P η / (ν * P) * rcG P f f' η -
          exp (w (rcX P η)) / (ν * P ^ 2) + μ / (ν * P ^ 2)) η :=
    fun η hη => rc_riccati hν0 hP0 (hode _ (hxnn η hη)) (hfp η hη)
  have hqle : ∀ η ≥ innerC0 - P, exp (w (rcX P η)) / (ν * P ^ 2) ≤ 1 / 2 :=
    fun η hη => hq _ (hxnn η hη)
  -- (a): `g ≤ 1/√2`
  have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  have hgle : ∀ η ≥ innerC0 - P, rcG P f f' η ≤ 1 / √2 := by
    refine riccati_le (by positivity) (fun η hη => (hRic η hη).2) ?_
    intro η hη hgt
    have hg0 : 0 < rcG P f f' η := lt_of_le_of_lt (by positivity) hgt
    have hb : 0 ≤ a * rcX P η / (ν * P) := by
      have := hxnn η hη; positivity
    have hκ : 0 ≤ μ / (ν * P ^ 2) := by positivity
    have := hqle η hη
    have hbg : 0 ≤ a * rcX P η / (ν * P) * rcG P f f' η := mul_nonneg hb hg0.le
    rw [hsq2]
    linarith
  have hg1 : ∀ η ≥ innerC0 - P, rcG P f f' η ≤ 1 := by
    intro η hη
    have h := hgle η hη
    have : 1 / √2 ≤ (1 : ℝ) := by
      rw [div_le_one (by positivity)]
      exact one_le_sqrt.mpr (by norm_num)
    linarith
  -- the hypotheses of `riccati_lower`, `riccati_large` on `[20, c₀ + P]`
  have hI : ∀ η ∈ Icc (20 : ℝ) (innerC0 + P), η ≥ innerC0 - P := fun η hη => by linarith [hη.1]
  have hX2 : ∀ η ∈ Icc (20 : ℝ) (innerC0 + P), rcX P η ≤ 2 := fun η hη => rcX_le_two hP0 hη.2
  have hbk : ∀ η ∈ Icc (20 : ℝ) (innerC0 + P),
      0 ≤ a * rcX P η / (ν * P) ∧ a * rcX P η / (ν * P) + μ / (ν * P ^ 2) ≤ 1 / 3200 :=
    fun η hη => rc_b0k (by linarith) hν1 hP1 hμa (hxnn η (hI η hη)) (hX2 η hη) F1
  have hqh : ∀ η ∈ Icc (20 : ℝ) (innerC0 + P), 1 / 400 ≤ exp (w (rcX P η)) / (ν * P ^ 2) := by
    intro η hη
    have h := hH3a (rcX P η) (by rw [rc_eta_of hP0]; exact hη.1) (hX2 η hη)
    have hf := hfp η (hI η hη)
    have hq0 : 0 ≤ exp (w (rcX P η)) / (ν * P ^ 2) := by positivity
    nlinarith
  have hf20 : innerTheta 20 / 2 ≤ f (rcX P 20) := by
    have h := hH2 20 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 20)]; nlinarith)
    have h2 := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h2
    have e : C * a ^ 6 / P * (1 + 20) = 21 * (C * a ^ 6) / P := by ring
    rw [e] at h2
    have : 21 * (C * a ^ 6) / P ≤ innerTheta 20 / 2 := by
      rw [div_le_iff₀ hP0]; nlinarith
    linarith
  have hfP : f (rcX P (innerC0 + P)) ≤ 23 := by
    have e : rcX P (innerC0 + P) = 2 := by
      have := rcX_of_eta (ξ := 2) hP0
      rw [show innerC0 + P * (2 - 1) = innerC0 + P by ring] at this
      exact this
    rw [e]
    have h := hH3c 2 (by linarith) le_rfl
    have : exp (-((innerC0 + P * (2 - 1) - 20) / 50)) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ (innerC0 + P * (2 - 1) - 20) / 50 := by
        apply div_nonneg _ (by norm_num); linarith
      linarith
    linarith
  -- (b): `riccati_lower`
  have hglow : ∀ η ∈ Icc 20 (P / 164), 1 / 40 ≤ rcG P f f' η := by
    intro η hη
    have h := hP₁ P hPP₁ (fun η => f (rcX P η)) (rcG P f f') _ (fun η => exp (w (rcX P η)) /
      (ν * P ^ 2)) (fun η => a * rcX P η / (ν * P)) (μ / (ν * P ^ 2))
      (fun η hη => hfp η (hI η hη)) (fun η hη => (hRic η (hI η hη)).1)
      (fun η hη => (hRic η (hI η hη)).2) (fun η _ => rfl)
      (fun η hη => ⟨(hbk η hη).1, le_trans (hbk η hη).2 (by norm_num)⟩)
      hqh (fun η hη => hg1 η (hI η hη)) hf20 hfP η
      ⟨hη.1, by rw [hs, he164 P]; linarith [hη.2]⟩
    rw [hs] at h
    linarith
  -- (c): `riccati_large`
  have hgc : ∀ η ∈ Icc η₀ (K₁ * log P), 3 / 5 ≤ rcG P f f' η := by
    refine hP₀ P hPP₀ (fun η => f (rcX P η)) (rcG P f f') _ (fun η => exp (w (rcX P η)) /
      (ν * P ^ 2)) (fun η => a * rcX P η / (ν * P)) (μ / (ν * P ^ 2))
      (fun η hη => hfp η (hI η hη)) (fun η hη => (hRic η (hI η hη)).1)
      (fun η hη => (hRic η (hI η hη)).2) (fun η _ => rfl)
      (fun η hη => ⟨(hbk η hη).1, le_trans (hbk η hη).2 (by norm_num)⟩)
      hqh (fun η hη => hg1 η (hI η hη)) hf20 hfP ?_
    intro η hη
    have hηI : η ∈ Icc (20 : ℝ) (innerC0 + P) := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    refine ⟨?_, le_trans (hbk η hηI).2 (by norm_num)⟩
    have hηpos : 0 ≤ η := by linarith [hη.1]
    have hηa : |η| ≤ |K₁| * log P + 40 := by rw [abs_of_nonneg hηpos]; linarith [hη.2]
    have h := hH2 η (by nlinarith)
    have h2 := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h)).1
    have hq := hq₀ η hη.1
    have hbd : C * a ^ 6 / P * (1 + |η|) ≤ 1 / 2000 := by
      have e : C * a ^ 6 / P * (1 + |η|) = C * a ^ 6 * (1 + |η|) / P := by ring
      rw [e, div_le_iff₀ hP0]
      have hCa : 0 ≤ C * a ^ 6 := mul_nonneg hC.le (by positivity)
      have h41 : 1 + |η| ≤ 41 * (1 + |K₁| * log P) := by linarith
      have k := mul_le_mul_of_nonneg_left h41 hCa
      linarith
    show 455 / 1000 ≤ exp (w (rcX P η)) / (ν * P ^ 2)
    linarith
  -- `f_β(η₀) ≥ ϑ(η₀)/2`
  have hf₀ : innerTheta η₀ / 2 ≤ f (rcX P η₀) := by
    have hη0a : |η₀| = η₀ := abs_of_pos (by linarith)
    have h := hH2 η₀ (by rw [hη0a]; nlinarith)
    have h2 := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)).1
    rw [hη0a] at h2
    have : C * a ^ 6 / P * (1 + η₀) ≤ innerTheta η₀ / 2 := by
      have e : C * a ^ 6 / P * (1 + η₀) = C * (1 + η₀) * a ^ 6 / P := by ring
      rw [e, div_le_iff₀ hP0]; nlinarith
    linarith
  exact ⟨hP1, hlow, hxnn, hfp, fun η hη => (hRic η hη).1, fun η hη => (hRic η hη).2, hqle, hgle,
    hglow, hgc, hf₀, fun η hη => rcX_le_two hP0 (by linarith [hη.2])⟩

/-- `ν P² = 2e^{w(ξ_m)}` for the maximum scale. -/
lemma ric_asmP_sq {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5} {ξm : ℝ} (hν : 0 < ν) :
    ν * asmP K K' β ν y ξm ^ 2 = 2 * exp (asmW K K' β ν y ξm) := by
  unfold asmP
  rw [sq_sqrt (by positivity)]
  field_simp

variable {K K' : ℝ → ℝ → ℝ}

/-- **Lemma `rc9:riccati` for the constructed family**, all parts at once: for `η₀ ≥ 20` with
`q ≥ 0.46` on `[η₀, ∞)` and every `K₁`, for large `β` the profile satisfies `RicFacts`. -/
theorem ric_family (hF : ColdFamily K K') {η₀ K₁ : ℝ} (hη₀ : 20 ≤ η₀)
    (hq₀ : ∀ η ≥ η₀, 23 / 50 ≤ innerQ η) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∃ ξm ≥ 0,
        (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        RicFacts (asmF K K' β ν y) (asmF' K K' β ν y) (asmW K K' β ν y) y.2.2.2.1
          (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmP K K' β ν y ξm) η₀ K₁ := by
  obtain ⟨C, hC, βH, hH⟩ := profile_hyp_H hF (M := max 10 (|K₁| + 1)) (le_max_left _ _)
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨A, hAbs⟩ := ric_abstract (C := C) (M := max 10 (|K₁| + 1)) (K₁ := K₁) hη₀ hC
    (le_max_right _ _) hq₀
  refine ⟨max (max βH βA) (exp (A + 6)), fun β hβ ν hν y hy hG => ?_⟩
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβE : exp (A + 6) ≤ β := le_trans (le_max_right _ _) hβ
  have F := hA β hβA ν hν y hy hG
  obtain ⟨ξm, hξm, hmax, ⟨h11, -, -, -, -, -, -, -, -⟩, hH2, ⟨hH3a, -, hH3c, -⟩, -⟩ :=
    hH β hβH ν hν y hy hG
  have hν0 : 0 < ν := by linarith [hν.1]
  refine ⟨ξm, hξm, hmax, hAbs _ _ _ _ _ _ _ (asmW' K K' β ν y) ?_ hν.1 hν.2 F.hμ.1 F.hμ.2 F.ode
    F.fpos h11 ?_ (fun η hη => hH2 η hη) hH3a hH3c⟩
  · have hlb : A + 6 ≤ log β := by
      rw [← log_exp (A + 6)]; exact log_le_log (exp_pos _) hβE
    have hll : log (log β) ≤ log β - 1 := log_le_sub_one_of_pos (by linarith [F.hlog])
    have := (abs_le.mp F.haβ).1
    linarith
  · intro ξ hξ
    rw [ric_asmP_sq hν0, div_le_iff₀ (by positivity)]
    have := exp_le_exp.mpr (hmax ξ hξ)
    linarith

/-- There is `η₀ ≥ 20` with `q = e^{-ϑ}/2 ≥ 0.46` on `[η₀, ∞)`. -/
lemma exists_eta0 : ∃ η₀ ≥ (20 : ℝ), ∀ η ≥ η₀, 23 / 50 ≤ innerQ η := by
  have ht : (0 : ℝ) < log (25 / 23) := log_pos (by norm_num)
  have hev := (tendsto_order.1 tendsto_innerTheta_nhds_zero).2 _ ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max 20 N, le_max_left _ _, fun η hη => ?_⟩
  have h1 := hN η (le_trans (le_max_right _ _) hη)
  unfold innerQ
  have h2 : exp (-log (25 / 23)) ≤ exp (-innerTheta η) := exp_le_exp.mpr (by linarith)
  rw [exp_neg, exp_log (by norm_num)] at h2
  norm_num at h2 ⊢
  linarith

/-- **Lemma `rc9:riccati` (a), (b) for the constructed family.** For large `β`: `g` solves
`(rc9:ricc)` on the half line `x ≥ 0`; `q_β ≤ 1/2` there with equality at `ξ_m`, so
`ḡ = (sup q_β)^{1/2} = 1/√2`, and `g ≤ ḡ` (a); and `g ≥ g_* = ½√c_h = 1/40` on
`η_h ≤ η ≤ ϱP` with `c_h = 1/400` (from (H3)), `η_h = 20`, `ϱ = g_*/(4 + 4g_*) = 1/164` (b). -/
theorem riccati_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∃ ξm ≥ 0,
        (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        (∀ η ≥ innerC0 - asmP K K' β ν y ξm,
          HasDerivAt (rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y))
            (rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η ^ 2 +
              y.2.2.2.1 * rcX (asmP K K' β ν y ξm) η / (ν * asmP K K' β ν y ξm) *
                rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η -
              momQ K K' β ν y (asmP K K' β ν y ξm) η +
              mMu K ν y.2.2.2.1 y.2.2.1 / (ν * asmP K K' β ν y ξm ^ 2)) η) ∧
        (∀ η ≥ innerC0 - asmP K K' β ν y ξm, momQ K K' β ν y (asmP K K' β ν y ξm) η ≤ 1 / 2) ∧
        momQ K K' β ν y (asmP K K' β ν y ξm) (innerC0 + asmP K K' β ν y ξm * (ξm - 1)) = 1 / 2 ∧
        (∀ η ≥ innerC0 - asmP K K' β ν y ξm,
          rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η ≤ 1 / √2) ∧
        (∀ η ∈ Icc 20 (asmP K K' β ν y ξm / 164),
          1 / 40 ≤ rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η) := by
  obtain ⟨η₀, hη₀, hq₀⟩ := exists_eta0
  obtain ⟨β₀, h⟩ := ric_family hF (K₁ := 0) hη₀ hq₀
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, R⟩ := h β hβ ν hν y hy hG
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP0 : 0 < asmP K K' β ν y ξm := by linarith [R.P1]
  refine ⟨ξm, hξm, hmax, R.ric, R.qle, ?_, R.gle, R.glow⟩
  show exp (asmW K K' β ν y (rcX (asmP K K' β ν y ξm)
    (innerC0 + asmP K K' β ν y ξm * (ξm - 1)))) / (ν * asmP K K' β ν y ξm ^ 2) = 1 / 2
  rw [rcX_of_eta hP0, ric_asmP_sq hν0]
  have := exp_pos (asmW K K' β ν y ξm)
  field_simp

/-- **Lemma `rc9:riccati` (c) for the constructed family.** Let `η₀ ≥ η_h = 20` be fixed with
`q(η) ≥ 0.46` for `η ≥ η₀` (such `η₀` exist, `exists_eta0`). For every fixed `K₁` and large
`β`, `0.6 ≤ g ≤ ḡ = 1/√2` on `η₀ ≤ η ≤ K₁ log P`, and `f_β(η₀) ≥ ½ϑ(η₀) > 0`. -/
theorem riccati_family_c (hF : ColdFamily K K') {η₀ K₁ : ℝ} (hη₀ : 20 ≤ η₀)
    (hq₀ : ∀ η ≥ η₀, 23 / 50 ≤ innerQ η) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∃ ξm ≥ 0,
        (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        (∀ η ∈ Icc η₀ (K₁ * log (asmP K K' β ν y ξm)),
          3 / 5 ≤ rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η ∧
          rcG (asmP K K' β ν y ξm) (asmF K K' β ν y) (asmF' K K' β ν y) η ≤ 1 / √2) ∧
        innerTheta η₀ / 2 ≤ momF K K' β ν y (asmP K K' β ν y ξm) η₀ ∧ 0 < innerTheta η₀ := by
  obtain ⟨β₀, h⟩ := ric_family hF (K₁ := K₁) hη₀ hq₀
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, R⟩ := h β hβ ν hν y hy hG
  refine ⟨ξm, hξm, hmax, fun η hη => ⟨R.gc η hη, R.gle η (by linarith [R.low, hη.1])⟩, R.f₀,
    innerTheta_pos η₀⟩

/-! ### Proposition `rc9:rel` -/

/-- `(χ/f)' = (χ'f − χf')/f²`. -/
noncomputable def rcW1 (f f' χ χ' : ℝ → ℝ) (x : ℝ) : ℝ := (χ' x * f x - χ x * f' x) / f x ^ 2

/-- `(χ/f)''`, with `f''` from the fuel equation. -/
noncomputable def rcW2 (a μ ν : ℝ) (f f' w χ χ' χ'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((χ'' x * f x - χ x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν)) * f x -
    2 * f' x * (χ' x * f x - χ x * f' x)) / f x ^ 3

lemma rc_w_derivs {a μ ν x : ℝ} {f f' w w' χ χ' χ'' : ℝ → ℝ}
    (hode : PhysODE a μ ν f f' w w' x) (hf : 0 < f x)
    (hχ : HasDerivAt χ (χ' x) x) (hχ' : HasDerivAt χ' (χ'' x) x) :
    HasDerivAt (fun x => χ x / f x) (rcW1 f f' χ χ' x) x ∧
    HasDerivAt (rcW1 f f' χ χ') (rcW2 a μ ν f f' w χ χ' χ'' x) x := by
  obtain ⟨h1, h2, -, -⟩ := hode
  have hfne : f x ≠ 0 := hf.ne'
  refine ⟨hχ.div h1 hfne, ?_⟩
  have hsq : HasDerivAt (fun y => f y ^ 2) (2 * f x * f' x) x := by
    convert h1.fun_pow 2 using 1
    norm_num
  have h := ((hχ'.mul h1).sub (hχ.mul h2)).div hsq (pow_ne_zero 2 hfne)
  have h' : HasDerivAt (rcW1 f f' χ χ') _ x := h
  refine h'.congr_deriv ?_
  unfold rcW2
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

/-- The algebra of Lemma `rc9:fuelid` in the variable `η`: `(rc9:chiu)` gives `(rc9:weq)`. -/
lemma rc_weq_alg {a μ ν P lam c E F F1 C0 C1 C2 V X : ℝ} (hF : F ≠ 0) (hν : ν ≠ 0) (hP : P ≠ 0)
    (hchiu : (lam - μ + E) * C0 - (ν * C2 - a * X * C1) =
      -(E * F * V) + c * ((2 * a - lam) * (-(X * F1)) + 2 * μ * F)) :
    -1 * (((C2 * F - C0 * ((a * X * F1 - (μ - E) * F) / ν)) * F - 2 * F1 * (C1 * F - C0 * F1)) /
        F ^ 3 * (1 / P) * (1 / P)) +
      (a * X / (ν * P) + 2 * (-F1 / (P * F))) * ((C1 * F - C0 * F1) / F ^ 2 * (1 / P)) +
      lam / (ν * P ^ 2) * (C0 / F) =
    -(E / (ν * P ^ 2) * V) +
      c * ((2 * a - lam) * X * (-F1 / (P * F)) / (ν * P) + 2 * μ / (ν * P ^ 2)) := by
  have hC2 : C2 = ((lam - μ + E) * C0 + a * X * C1 + E * F * V -
      c * ((2 * a - lam) * (-(X * F1)) + 2 * μ * F)) / ν := by
    rw [eq_div_iff hν]; linarith
  rw [hC2]
  field_simp
  ring

/-- **Proposition `rc9:rel` from the Riccati facts.** Let `χ` satisfy `(rc9:chiu)` on
`x(η₀) ≤ x ≤ x(η₁)`, `η₁ = η₀ + 4(η_e − η₀)`, with `|χ_u| ≤ M_u`, `|χ_v| ≤ M_v` there, `χ_u`
twice differentiable near that interval. If the profile satisfies `RicFacts` with `4K₁` and
`η_e ≤ K₁ log P`, then `|χ_u| ≤ 2Λ(1 + η − η₀)f_β` on `[η₀, η_e]`. -/
theorem rel_of_ricfacts {f f' w w' : ℝ → ℝ} {a μ ν P η₀ K₁ : ℝ} (hν : 1 / 2 ≤ ν) (ha : 0 ≤ a)
    (hμ : 0 ≤ μ) (hode : ∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ) (hfpos : ∀ ξ ≥ 0, 0 < f ξ)
    (R : RicFacts f f' w a μ ν P η₀ (4 * K₁)) (hη₀ : 20 ≤ η₀)
    {ηe lam c Mu Mv : ℝ} {χu χu' χu'' χv : ℝ → ℝ} {U : Set ℝ}
    (hηe : η₀ + 1 ≤ ηe) (hηeK : ηe ≤ K₁ * log P) (hlam : 0 ≤ lam) (hU : IsOpen U)
    (hIU : Icc (rcX P η₀) (rcX P (η₀ + 4 * (ηe - η₀))) ⊆ U)
    (hχ : ∀ x ∈ U, HasDerivAt χu (χu' x) x) (hχ' : ∀ x ∈ U, HasDerivAt χu' (χu'' x) x)
    (hchiu : ∀ x ∈ Icc (rcX P η₀) (rcX P (η₀ + 4 * (ηe - η₀))),
      (lam - μ + exp (w x)) * χu x - (ν * χu'' x - a * x * χu' x) =
        -(exp (w x) * f x * χv x) + c * ((2 * a - lam) * (-(x * f' x)) + 2 * μ * f x))
    (hu : ∀ x ∈ Icc (rcX P η₀) (rcX P (η₀ + 4 * (ηe - η₀))), |χu x| ≤ Mu)
    (hv : ∀ x ∈ Icc (rcX P η₀) (rcX P (η₀ + 4 * (ηe - η₀))), |χv x| ≤ Mv) :
    ∀ η ∈ Icc η₀ ηe, |χu (rcX P η)| ≤
      2 * max (Mu / f (rcX P η₀))
        (Mv + 2 * |c| * |2 * a - lam| / (ν * P) + 2 * |c| * μ / (ν * P ^ 2)) *
        (1 + η - η₀) * f (rcX P η) := by
  have hP1 := R.P1
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  have hlog0 : 0 ≤ log P := log_nonneg hP1
  have hη₁K : η₀ + 4 * (ηe - η₀) ≤ 4 * K₁ * log P := by linarith
  have hmemR : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), η ∈ Icc η₀ (4 * K₁ * log P) :=
    fun η hη => ⟨hη.1, le_trans hη.2 hη₁K⟩
  have hge : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), η ≥ innerC0 - P :=
    fun η hη => by linarith [R.low, hη.1]
  have hXI : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)),
      rcX P η ∈ Icc (rcX P η₀) (rcX P (η₀ + 4 * (ηe - η₀))) :=
    fun η hη => ⟨rcX_mono hP0 hη.1, rcX_mono hP0 hη.2⟩
  -- the open set `V = x⁻¹(U ∩ (0, ∞))`
  set V : Set ℝ := rcX P ⁻¹' (U ∩ Ioi 0) with hVdef
  have hVo : IsOpen V := (hU.inter isOpen_Ioi).preimage (continuous_rcX P)
  have hIV : Icc η₀ (η₀ + 4 * (ηe - η₀)) ⊆ V := fun η hη =>
    ⟨hIU (hXI η hη), rcX_pos hP0 (by linarith [R.low, hη.1])⟩
  -- `W = χ_u/f` in the variable `η` and its derivatives
  set W : ℝ → ℝ := fun η => χu (rcX P η) / f (rcX P η) with hWdef
  have hder : ∀ η ∈ V, HasDerivAt W (rcW1 f f' χu χu' (rcX P η) * (1 / P)) η ∧
      HasDerivAt (fun η => rcW1 f f' χu χu' (rcX P η) * (1 / P))
        (rcW2 a μ ν f f' w χu χu' χu'' (rcX P η) * (1 / P) * (1 / P)) η := by
    intro η hη
    obtain ⟨hxU, hx0⟩ := hη
    have hx0' : (0 : ℝ) ≤ rcX P η := le_of_lt hx0
    obtain ⟨d1, d2⟩ := rc_w_derivs (hode _ hx0') (hfpos _ hx0') (hχ _ hxU) (hχ' _ hxU)
    have hX := hasDerivAt_rcX P η
    refine ⟨d1.comp η hX, ?_⟩
    have := (d2.comp η hX).mul_const (1 / P)
    exact this
  have hdW : ∀ η ∈ V, deriv W η = rcW1 f f' χu χu' (rcX P η) * (1 / P) :=
    fun η hη => (hder η hη).1.deriv
  have hev : ∀ η ∈ V, deriv W =ᶠ[𝓝 η] fun η => rcW1 f f' χu χu' (rcX P η) * (1 / P) :=
    fun η hη => Filter.eventually_of_mem (hVo.mem_nhds hη) (fun η' hη' => hdW η' hη')
  have hddW : ∀ η ∈ V,
      deriv (deriv W) η = rcW2 a μ ν f f' w χu χu' χu'' (rcX P η) * (1 / P) * (1 / P) :=
    fun η hη => ((hev η hη).deriv_eq).trans (hder η hη).2.deriv
  refine relative_fuel_bound (f := fun η => f (rcX P η)) (g := rcG P f f')
    (b₀ := fun η => a * rcX P η / (ν * P)) (q := fun η => exp (w (rcX P η)) / (ν * P ^ 2))
    (xη := rcX P) (χu := fun η => χu (rcX P η)) (χv := fun η => χv (rcX P η)) (w := W)
    (U := V) (c := c) (Mu := Mu) (Mv := Mv) hηe hν0 hP0 hlam hμ hVo hIV
    (fun η hη => R.fpos η (hge η hη)) (fun η hη => R.fd η (hge η hη)) ?_ ?_ ?_ ?_
    (fun η hη => hu _ (hXI η hη)) (fun η hη => hv _ (hXI η hη)) ?_
    (fun η hη => (hder η hη).1.differentiableAt) ?_ ?_
  · intro η hη
    refine ⟨R.gc η (hmemR η hη), le_trans (R.gle η (hge η hη)) ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  · intro η hη
    have := R.xnn η (hge η hη)
    positivity
  · intro η hη
    exact ⟨by positivity, by have := R.qle η (hge η hη); linarith⟩
  · intro η hη
    exact ⟨R.xnn η (hge η hη), R.x2 η (hmemR η hη)⟩
  · intro η hη
    have hf := (R.fpos η (hge η hη)).ne'
    show χu (rcX P η) = f (rcX P η) * (χu (rcX P η) / f (rcX P η))
    field_simp
  · intro η hη
    have hηV := hIV (Ioo_subset_Icc_self hη)
    exact ((hder η hηV).2.differentiableAt).congr_of_eventuallyEq (hev η hηV)
  · intro η hη
    have hηI := Ioo_subset_Icc_self hη
    have hηV := hIV hηI
    have hf := (R.fpos η (hge η hηI)).ne'
    show odeOp 1 (fun η => a * rcX P η / (ν * P) + 2 * rcG P f f' η)
        (fun _ => lam / (ν * P ^ 2)) W η =
      -(exp (w (rcX P η)) / (ν * P ^ 2) * χv (rcX P η)) +
        c * ((2 * a - lam) * rcX P η * rcG P f f' η / (ν * P) + 2 * μ / (ν * P ^ 2))
    unfold odeOp
    rw [hddW η hηV, hdW η hηV]
    have key := rc_weq_alg (c := c) (V := χv (rcX P η)) hf hν0.ne' hP0.ne'
      (hchiu _ (hXI η hηI))
    unfold rcW1 rcW2 rcG
    simp only [hWdef]
    linarith [key]

/-- **Proposition `rc9:rel` for the constructed family.** Let `η₀ ≥ 20` be as in Lemma
`rc9:riccati` (c) (`q ≥ 0.46` on `[η₀, ∞)`) and fix `K₁`. For large `β` (uniformly in
`ν ∈ [1/2, 1]` and in the zero `y` of the matching equations): for every `η_e ≥ η₀ + 1` with
`η_e ≤ K₁ log P`, `η₁ = η₀ + 4(η_e − η₀)`, every `λ ≥ 0`, `c`, and every `χ = (χ_u, χ_v)`
satisfying `(rc9:chiu)` on `x(η₀) ≤ x ≤ x(η₁)` (with `D = −x∂_x`, `A_ν = ν∂² − ax∂`), `χ_u` twice
differentiable near that interval, `|χ_u| ≤ M_u` and `|χ_v| ≤ M_v` there,
`|χ_u(η)| ≤ 2Λ(1 + η − η₀)f_β(η)` on `[η₀, η_e]`, with
`Λ = max{M_u/f_β(η₀), M_v + 2|c||2a−λ|/(νP) + 2|c|μ/(νP²)}`. -/
theorem relative_fuel_family (hF : ColdFamily K K') {η₀ K₁ : ℝ} (hη₀ : 20 ≤ η₀)
    (hq₀ : ∀ η ≥ η₀, 23 / 50 ≤ innerQ η) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∃ ξm ≥ 0,
        (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ (ηe lam c Mu Mv : ℝ) (χu χu' χu'' χv : ℝ → ℝ) (U : Set ℝ),
          η₀ + 1 ≤ ηe → ηe ≤ K₁ * log (asmP K K' β ν y ξm) → 0 ≤ lam → IsOpen U →
          Icc (rcX (asmP K K' β ν y ξm) η₀)
            (rcX (asmP K K' β ν y ξm) (η₀ + 4 * (ηe - η₀))) ⊆ U →
          (∀ x ∈ U, HasDerivAt χu (χu' x) x) → (∀ x ∈ U, HasDerivAt χu' (χu'' x) x) →
          (∀ x ∈ Icc (rcX (asmP K K' β ν y ξm) η₀)
              (rcX (asmP K K' β ν y ξm) (η₀ + 4 * (ηe - η₀))),
            (lam - mMu K ν y.2.2.2.1 y.2.2.1 + exp (asmW K K' β ν y x)) * χu x -
                (ν * χu'' x - y.2.2.2.1 * x * χu' x) =
              -(exp (asmW K K' β ν y x) * asmF K K' β ν y x * χv x) +
                c * ((2 * y.2.2.2.1 - lam) * (-(x * asmF' K K' β ν y x)) +
                  2 * mMu K ν y.2.2.2.1 y.2.2.1 * asmF K K' β ν y x)) →
          (∀ x ∈ Icc (rcX (asmP K K' β ν y ξm) η₀)
              (rcX (asmP K K' β ν y ξm) (η₀ + 4 * (ηe - η₀))), |χu x| ≤ Mu) →
          (∀ x ∈ Icc (rcX (asmP K K' β ν y ξm) η₀)
              (rcX (asmP K K' β ν y ξm) (η₀ + 4 * (ηe - η₀))), |χv x| ≤ Mv) →
          ∀ η ∈ Icc η₀ ηe, |χu (rcX (asmP K K' β ν y ξm) η)| ≤
            2 * max (Mu / momF K K' β ν y (asmP K K' β ν y ξm) η₀)
              (Mv + 2 * |c| * |2 * y.2.2.2.1 - lam| / (ν * asmP K K' β ν y ξm) +
                2 * |c| * mMu K ν y.2.2.2.1 y.2.2.1 / (ν * asmP K K' β ν y ξm ^ 2)) *
              (1 + η - η₀) * momF K K' β ν y (asmP K K' β ν y ξm) η := by
  obtain ⟨β₀, h⟩ := ric_family hF (K₁ := 4 * K₁) hη₀ hq₀
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max β₀ βA, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, R⟩ := h β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  have F := hA β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  refine ⟨ξm, hξm, hmax, fun ηe lam c Mu Mv χu χu' χu'' χv U hηe hηeK hlam hU hIU hχ hχ'
    hchiu hu hv => ?_⟩
  exact rel_of_ricfacts hν.1 (by linarith [F.ha]) F.hμ.1.le F.ode F.fpos R hη₀ hηe hηeK hlam hU
    hIU hχ hχ' hchiu hu hv

end ThermoBlowup
