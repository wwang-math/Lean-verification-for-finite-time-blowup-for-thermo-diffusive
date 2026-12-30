/-
Copyright (c) 2026. All rights reserved.

# The scales of the two pocket eigenvalues (`pocketv4:eigenvalues`)

With `ℰ_a = G(a/2) = (√(2πa)e^{a/2}/a)(1 + O(a⁻¹))` (`kumG_half_asymp`),
`P_*(a) = √(2πa)e^{a/2} + O(1)` (`Pstar_asymp`) and `P_s/P_*(a) → 1`:

* the weak centre `z₀ = -(2a/ℰ_a)(1 + a²/(2(1 - ν)))` satisfies
  `z₀(1 - ν)P_s/a⁴ = -X`, `X = (P_s/(aℰ_a))(1 + 2(1 - ν)/a²) → 1`; hence every `λ` with
  `|λ - z₀| < r|z₀|` has `|λ(1 - ν)P_s/a⁴ + 1| ≤ rX + |1 - X|`, which is `≤ ε` for `r ≤ ε/4` and large
  `a` (`pocket_lambda_s_asymp`): `λ_s = -a⁴/((1 - ν)P)(1 + o(1))`;
* the central pocket radius is `2aN₀/ℰ_a ≤ 12N₀a²/P_s` (`pocket_amp_scale`);
* the weak disc `|z - z₀| < |z₀|/4` lies in `Re z < 0` (`re_neg_of_weak_disc`);
* the scale error `10²⁸·2Z²/β` (`Z = 6 log β`) tends to zero (`scale_error_eventually`).
-/
import ThermoBlowup.PocketCountData

open MeasureTheory Set Filter Topology Complex Metric Real

namespace ThermoBlowup

lemma abs_mul_sub_one_le {x y η₁ η₂ : ℝ} (hx : |x - 1| ≤ η₁) (hy : |y - 1| ≤ η₂) (h₂ : η₂ ≤ 1) :
    |x * y - 1| ≤ 2 * η₁ + η₂ := by
  have hy' : |y| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub y 1
    rw [abs_one] at this; linarith
  have h0 : 0 ≤ η₁ := le_trans (abs_nonneg _) hx
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  calc |(x - 1) * y + (y - 1)| ≤ |(x - 1) * y| + |y - 1| := abs_add_le _ _
    _ = |x - 1| * |y| + |y - 1| := by rw [abs_mul]
    _ ≤ η₁ * 2 + η₂ := add_le_add (mul_le_mul hx hy' (abs_nonneg _) h0) hy
    _ = 2 * η₁ + η₂ := by ring

/-- The constant of `kumG_half_asymp`. -/
noncomputable def kumK0 : ℝ := 2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64

lemma kumK0_pos : 0 < kumK0 := by unfold kumK0; positivity

/-- `aℰ_a ≥ P₀/2` and `P₀ ≥ P_*/2` for `a ≥ max 48 (2K₀)`, `P₀ = √(2πa)e^{a/2}`. -/
lemma kumG_half_vs_Pstar {a : ℝ} (ha : 48 ≤ a) (haK : 2 * kumK0 ≤ a) :
    Real.sqrt (2 * π * a) * Real.exp (a / 2) / 2 ≤ kumG (a / 2) * a ∧
      Pstar a / 2 ≤ Real.sqrt (2 * π * a) * Real.exp (a / 2) ∧ a ^ 2 ≤ Pstar a := by
  have ha0 : 0 < a := by linarith
  have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
  rw [show (2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 : ℝ) = kumK0 from rfl] at hG
  have hP0 : 0 < Real.sqrt (2 * π * a) * Real.exp (a / 2) := by positivity
  have hK : kumK0 / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha0]; linarith
  have h1 : 1 / 2 ≤ kumG (a / 2) * a / (Real.sqrt (2 * π * a) * Real.exp (a / 2)) := by
    have := (abs_le.mp hG).1; linarith
  have hsq := sq_le_Pstar ha
  have hPs := Pstar_asymp ha0
  refine ⟨?_, ?_, hsq⟩
  · rw [le_div_iff₀ hP0] at h1; linarith
  · have h2 := (abs_le.mp hPs).2
    have : (4 : ℝ) ≤ Pstar a := le_trans (by nlinarith) hsq
    linarith

/-- **The central pocket radius**: `2aN₀/ℰ_a ≤ 12N₀a²/P_s` for large `a` and
`|P_s/P_*(a) - 1| ≤ 1/2`. -/
theorem pocket_amp_scale {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ Ps : ℝ, 0 < Ps → |Ps / Pstar a - 1| ≤ 1 / 2 →
      2 * a * N₀ / kumG (a / 2) ≤ 12 * N₀ * a ^ 2 / Ps := by
  refine ⟨max 48 (2 * kumK0), fun a ha Ps hPs hrat => ?_⟩
  have ha48 : 48 ≤ a := le_trans (le_max_left _ _) ha
  have haK : 2 * kumK0 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨h1, h2, h3⟩ := kumG_half_vs_Pstar ha48 haK
  have hPst : 0 < Pstar a := lt_of_lt_of_le (by positivity) h3
  have hE : 0 < kumG (a / 2) := kumG_pos (by positivity)
  -- `P_s ≤ (3/2)P_*` and `aℰ_a ≥ P_*/4 ≥ P_s/6`
  have hPsle : Ps ≤ 3 / 2 * Pstar a := by
    have := (abs_le.mp hrat).2
    rw [sub_le_iff_le_add, div_le_iff₀ hPst] at this
    linarith
  have haE : Ps / 6 ≤ kumG (a / 2) * a := by linarith
  rw [div_le_div_iff₀ hE hPs]
  have hN : 0 ≤ 12 * N₀ * a := by positivity
  calc 2 * a * N₀ * Ps = 12 * N₀ * a * (Ps / 6) := by ring
    _ ≤ 12 * N₀ * a * (kumG (a / 2) * a) := mul_le_mul_of_nonneg_left haE hN
    _ = 12 * N₀ * a ^ 2 * kumG (a / 2) := by ring

/-- **`X = (P_s/(aℰ_a))(1 + 2(1 - ν)/a²)` is close to one**: for `0 < η ≤ 1` and large `a`,
`|P_s/P_*(a) - 1| ≤ η` gives `|X - 1| ≤ 15η`. -/
theorem pocket_X_close {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ a, A ≤ a → ∀ Ps : ℝ, 0 < Ps → |Ps / Pstar a - 1| ≤ η →
      |Ps / (a * kumG (a / 2)) * (1 + 2 * (1 - ν) / a ^ 2) - 1| ≤ 15 * η := by
  refine ⟨max (max 48 (2 * kumK0)) (max (4 / η) (2 * kumK0 / η)), lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_left _ _) (le_max_left _ _)), fun a ha Ps hPs hrat => ?_⟩
  have ha48 : 48 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haK : 2 * kumK0 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha4 : 4 / η ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haK' : 2 * kumK0 / η ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨-, -, h3⟩ := kumG_half_vs_Pstar ha48 haK
  have hPst : 0 < Pstar a := lt_of_lt_of_le (by positivity) h3
  have hE : 0 < kumG (a / 2) := kumG_pos (by positivity)
  set P₀ := Real.sqrt (2 * π * a) * Real.exp (a / 2) with hP₀
  have hP₀pos : 0 < P₀ := by positivity
  -- `x₂ = P_*/P₀`
  have hx₂ : |Pstar a / P₀ - 1| ≤ η := by
    have hP₀a : a / 2 ≤ P₀ := by
      have h1 : 1 ≤ Real.sqrt (2 * π * a) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
      have h2 : a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
      calc a / 2 = 1 * (a / 2) := by ring
        _ ≤ Real.sqrt (2 * π * a) * Real.exp (a / 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    have hPs := Pstar_asymp ha0
    rw [div_sub_one hP₀pos.ne', abs_div, abs_of_pos hP₀pos, div_le_iff₀ hP₀pos]
    have : 2 ≤ η * P₀ := by
      have h4 : 4 ≤ η * a := by rw [div_le_iff₀ hη0] at ha4; linarith
      nlinarith
    exact hPs.trans this
  -- `x₃ = P₀/(aℰ_a)`
  have hx₃ : |P₀ / (a * kumG (a / 2)) - 1| ≤ η := by
    have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
    rw [show (2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 : ℝ) = kumK0 from rfl] at hG
    set y := kumG (a / 2) * a / P₀ with hy
    have hy0 : 0 < y := by positivity
    have hK : kumK0 / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
    have hy2 : 1 / 2 ≤ y := by have := (abs_le.mp hG).1; linarith
    have e : P₀ / (a * kumG (a / 2)) - 1 = (1 - y) / y := by
      rw [hy]; field_simp
    rw [e, abs_div, abs_of_pos hy0, abs_sub_comm, div_le_iff₀ hy0]
    have hKη : kumK0 / a ≤ η / 2 := by
      rw [div_le_iff₀ ha0]
      rw [div_le_iff₀ hη0] at haK'
      linarith
    calc |y - 1| ≤ kumK0 / a := hG
      _ ≤ η / 2 := hKη
      _ ≤ η * y := by nlinarith
  -- `x₄ = 1 + 2(1 - ν)/a²`
  have hx₄ : |(1 + 2 * (1 - ν) / a ^ 2) - 1| ≤ η := by
    have h1ν : 0 < 1 - ν := by linarith
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 ≤ η * a := by rw [div_le_iff₀ hη0] at ha4; linarith
    have ha1 : 1 ≤ a := by linarith
    have : η * a ≤ η * a ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hη0.le
    linarith
  -- the product
  have e : Ps / (a * kumG (a / 2)) * (1 + 2 * (1 - ν) / a ^ 2) =
      Ps / Pstar a * (Pstar a / P₀) * (P₀ / (a * kumG (a / 2))) * (1 + 2 * (1 - ν) / a ^ 2) := by
    field_simp
  rw [e]
  have k1 := abs_mul_sub_one_le hrat hx₂ hη1
  have k2 := abs_mul_sub_one_le k1 hx₃ hη1
  have k3 := abs_mul_sub_one_le k2 hx₄ hη1
  linarith

/-- **The weak centre and the scale**: `z₀ = -(2a/ℰ_a)(1 + a²/(2(1 - ν)))` satisfies
`z₀·(1 - ν)P_s/a⁴ = -X` with `X = (P_s/(aℰ_a))(1 + 2(1 - ν)/a²)`. -/
lemma pocketZ0_scale {a ν Ps : ℝ} (ha : 0 < a) (hν : ν < 1) :
    -(2 * a / kumG (a / 2)) * (1 + a ^ 2 / (2 * (1 - ν))) * ((1 - ν) * Ps / a ^ 4) =
      -(Ps / (a * kumG (a / 2)) * (1 + 2 * (1 - ν) / a ^ 2)) := by
  have hE : kumG (a / 2) ≠ 0 := (kumG_pos (by positivity)).ne'
  have h1ν : 1 - ν ≠ 0 := by intro h; linarith
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- **The weak disc lies in the left half-plane**: `|λ - z₀| < |z₀|/4` gives `Re λ < 0`. -/
lemma re_neg_of_weak_disc {a ν : ℝ} (ha : 0 < a) (hν : ν < 1) {lam : ℂ}
    (h : dist lam (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖) : lam.re < 0 := by
  have hn := norm_pocketZ0 ha hν
  set z := -(2 * a / kumG (a / 2)) * (1 + a ^ 2 / (2 * (1 - ν))) with hz
  have hz' : pocketZ0 a ν = (z : ℂ) := rfl
  have hE : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have h1ν : 0 < 1 - ν := by linarith
  have hzneg : z < 0 := by
    rw [hz]
    have : 0 < 2 * a / kumG (a / 2) * (1 + a ^ 2 / (2 * (1 - ν))) := by positivity
    linarith
  have hnz : ‖pocketZ0 a ν‖ = -z := by rw [hn, hz]; ring
  rw [dist_eq_norm, hnz, hz'] at h
  have hre : (lam - (z : ℂ)).re ≤ ‖lam - (z : ℂ)‖ := Complex.re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- **`λ_s = -a⁴/((1 - ν)P)(1 + o(1))`** (`pocketv4:eigenvalues`): for every `ε > 0` there are
`0 < r ≤ 1/4`, `A` and `δ > 0` such that for `a ≥ A` and `|P_s/P_*(a) - 1| ≤ δ`, every `λ` with
`|λ - z₀| < r|z₀|` satisfies `|λ(1 - ν)P_s/a⁴ + 1| ≤ ε`. -/
theorem pocket_lambda_s_asymp {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ a, A ≤ a → ∀ Ps : ℝ, 0 < Ps →
      |Ps / Pstar a - 1| ≤ δ → ∀ lam : ℂ, dist lam (pocketZ0 a ν) < r * ‖pocketZ0 a ν‖ →
        ‖lam * (((1 - ν) * Ps / a ^ 4 : ℝ) : ℂ) + 1‖ ≤ ε := by
  set η := min (1 / 30) (ε / 32) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hη30 : η ≤ 1 / 30 := min_le_left _ _
  have hηε : η ≤ ε / 32 := min_le_right _ _
  obtain ⟨A, hA0, hA⟩ := pocket_X_close hν1 hν2 hη0 hη1
  refine ⟨min (1 / 4) (ε / 4), by positivity, min_le_left _ _, A, η, hA0, hη0,
    fun a ha Ps hPs hrat lam hlam => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le hA0 ha
  have hX := hA a ha Ps hPs hrat
  set X := Ps / (a * kumG (a / 2)) * (1 + 2 * (1 - ν) / a ^ 2) with hXdef
  set k := (1 - ν) * Ps / a ^ 4 with hk
  have h1ν : 0 < 1 - ν := by linarith
  have hk0 : 0 ≤ k := by positivity
  set z := -(2 * a / kumG (a / 2)) * (1 + a ^ 2 / (2 * (1 - ν))) with hz
  have hz' : pocketZ0 a ν = (z : ℂ) := rfl
  have hn : ‖pocketZ0 a ν‖ = -z := by rw [norm_pocketZ0 ha0 hν2, hz]; ring
  have hzk : z * k = -X := pocketZ0_scale ha0 hν2
  have hX2 : X ≤ 2 := by have := (abs_le.mp hX).2; linarith
  have hXk : -z * k = X := by linarith
  -- `λk + 1 = (λ - z₀)k + (1 - X)`
  have e : lam * (k : ℂ) + 1 = (lam - (z : ℂ)) * (k : ℂ) + ((1 - X : ℝ) : ℂ) := by
    have : ((1 - X : ℝ) : ℂ) = 1 + (z : ℂ) * (k : ℂ) := by
      rw [← Complex.ofReal_mul, hzk]; push_cast; ring
    rw [this]; ring
  rw [e]
  have hd : ‖lam - (z : ℂ)‖ < min (1 / 4) (ε / 4) * (-z) := by
    rw [← hn, ← hz', ← dist_eq_norm]; exact hlam
  calc ‖(lam - (z : ℂ)) * (k : ℂ) + ((1 - X : ℝ) : ℂ)‖
      ≤ ‖(lam - (z : ℂ)) * (k : ℂ)‖ + ‖((1 - X : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖lam - (z : ℂ)‖ * k + |1 - X| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ min (1 / 4) (ε / 4) * (-z) * k + 15 * η := by
        rw [abs_sub_comm]
        exact add_le_add (mul_le_mul_of_nonneg_right hd.le hk0) hX
    _ = min (1 / 4) (ε / 4) * X + 15 * η := by rw [mul_assoc, hXk]
    _ ≤ ε / 4 * 2 + 15 * (ε / 32) := by
        have hX0 : 0 ≤ X := by have := (abs_le.mp hX).1; linarith
        exact add_le_add (mul_le_mul (min_le_right _ _) hX2 hX0 (by positivity))
          (by linarith)
    _ ≤ ε := by linarith

/-- **The scale error tends to zero**: `10²⁸·2Z²/β ≤ δ` for large `β` (`Z = 6 log β`). -/
theorem scale_error_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, 10 ^ 28 * (2 * cutZ β ^ 2 / β) ≤ δ := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hδ' : 0 < δ / (72 * 10 ^ 28) := by positivity
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp ((tendsto_order.1 h).2 _ hδ')
  refine ⟨max β₀ 1, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < β := by linarith
  have := hβ₀ β (le_trans (le_max_left _ _) hβ)
  simp only [one_mul, add_zero] at this
  have e : 10 ^ 28 * (2 * cutZ β ^ 2 / β) = 72 * 10 ^ 28 * (Real.log β ^ 2 / β) := by
    unfold cutZ; ring
  rw [e]
  have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 72 * 10 ^ 28)
  rw [mul_div_cancel₀ _ (by positivity : (72 * 10 ^ 28 : ℝ) ≠ 0)] at this
  exact this.le

/-- **The geometry of the central cluster**: for fixed `ρ > 0`, for large `a` the weak disc
`|z - z₀| ≤ |z₀|/4` and the pocket disc `|z| ≤ 2aN₀/ℰ_a` lie in `|z| < ρa`, and they are disjoint:
`2aN₀/ℰ_a < (3/4)|z₀|`. -/
theorem pocket_cluster_geometry {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ ρ : ℝ} (hN₀ : 0 ≤ N₀)
    (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ a, A ≤ a →
      5 / 4 * ‖pocketZ0 a ν‖ < ρ * a ∧ 2 * a * N₀ / kumG (a / 2) < ρ * a ∧
        2 * a * N₀ / kumG (a / 2) < 3 / 4 * ‖pocketZ0 a ν‖ := by
  have h1ν : 0 < 1 - ν := by linarith
  set c₁ := 1 + 1 / (2 * (1 - ν)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨A₁, hA₁⟩ := kumG_half_large 2 (5 / (2 * ρ) * c₁ + 2 * N₀ / ρ + 1)
  refine ⟨max (max 1 A₁) (2 * N₀ + 1), lt_of_lt_of_le one_pos
    (le_trans (le_max_left _ _) (le_max_left _ _)), fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haN : 2 * N₀ + 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hEb := hA₁ a haA₁
  set E := kumG (a / 2) with hE
  have hEp : 0 < E := kumG_pos (by positivity)
  set t := a ^ 2 / (2 * (1 - ν)) with ht
  have hta : a ^ 2 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 2 * (1 - ν) ≤ 1 by linarith) (sq_nonneg a)
    linarith
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  have h1t : 1 + t ≤ c₁ * a ^ 2 := by
    have : t = 1 / (2 * (1 - ν)) * a ^ 2 := by rw [ht]; ring
    rw [this, hc₁]; nlinarith
  have hz₀n : ‖pocketZ0 a ν‖ = 2 * a / E * (1 + t) := norm_pocketZ0 ha0 hν2
  -- `ρℰ_a ≥ (5/2)c₁a² + 2N₀a² + ρa²`
  have hρE : 5 / 2 * c₁ * a ^ 2 + 2 * N₀ * a ^ 2 + ρ * a ^ 2 ≤ ρ * E := by
    have := mul_le_mul_of_nonneg_left hEb hρ.le
    have e : ρ * ((5 / (2 * ρ) * c₁ + 2 * N₀ / ρ + 1) * a ^ 2) =
        5 / 2 * c₁ * a ^ 2 + 2 * N₀ * a ^ 2 + ρ * a ^ 2 := by
      field_simp
    linarith
  have hNa : 0 ≤ 2 * N₀ * a ^ 2 := by positivity
  have hρa2 : 0 < ρ * a ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hz₀n]
    have h5 : 5 / 2 * (1 + t) < ρ * E := by nlinarith
    have e : 5 / 4 * (2 * a / E * (1 + t)) = a * (5 / 2 * (1 + t)) / E := by
      field_simp; ring
    rw [e, div_lt_iff₀ hEp]
    nlinarith
  · rw [div_lt_iff₀ hEp]
    have h2 : 2 * N₀ < ρ * E := by nlinarith
    nlinarith
  · rw [hz₀n]
    have hN : N₀ < 3 / 4 * (1 + t) := by nlinarith
    have e : 3 / 4 * (2 * a / E * (1 + t)) = 2 * a * (3 / 4 * (1 + t)) / E := by
      field_simp
    rw [e]
    apply div_lt_div_of_pos_right _ hEp
    nlinarith

end ThermoBlowup
