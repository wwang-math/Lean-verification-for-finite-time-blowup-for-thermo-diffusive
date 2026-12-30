/-
# The regional premises, V: the middle data along curves

Step 3 of the proof of Proposition `inputv3:all-premises` for the middle region:

> For the middle region define the errors exactly by `f₀ = c₀ + λ(Z + s)`, `e₁ = f(-Z) - f₀`,
> `e₂ = -f_η(-Z)/λ - 1`, `d_e = d(-Z) - 2 log λ`. The nonlinear reaction-interval lemma gives
> `|e₁| ≤ Cε_cZ`, `|e₂| + |d_e| + |d_η(-Z)| ≤ Cε_c` ... At `t = λ(-Z - s)` ... cold ideal-profile
> error derivatives bounded by `CZ²e^{-4Z/5}` ... Lemma `zonev3:C1` now yields, for `r = a, λ, s`,
> `|∂_re₁| + |∂_re₂| + |∂_rd_e| + |∂_rd_η(-Z)| ≤ Cε_cZ⁴`. For an independent `μ` derivative the
> bound is `CZ⁴/P`.

The middle data are functions of the hot parameters `(a, μ, λ, s)` (`zE1`, `zE2`, `zDe`, `zDEta`).
Their values are bounded by `zone_values`, and their derivatives along every curve in the regime
by `zone_data_curve` (`μ' = 0`, `|a'|, |λ'|, |s'| ≤ 1`) and `zone_data_curve_mu`.
-/
import ThermoBlowup.InputFamily

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

section Data

variable (C₀ c₀ β ν : ℝ)

/-- `e₁ = f(-Z) - (c₀ + λ(Z + s))`. -/
noncomputable def zE1 (a μ lam s : ℝ) : ℝ :=
  (zoneAt C₀ c₀ β ν a μ lam s).1 (-cutZ β) - (innerC0 + lam * (cutZ β + s))

/-- `e₂ = -f_η(-Z)/λ - 1`. -/
noncomputable def zE2 (a μ lam s : ℝ) : ℝ := -(zoneAt C₀ c₀ β ν a μ lam s).2.1 (-cutZ β) / lam - 1

/-- `d_e = d(-Z) - 2 log λ`. -/
noncomputable def zDe (a μ lam s : ℝ) : ℝ := (zoneAt C₀ c₀ β ν a μ lam s).2.2.1 (-cutZ β) - 2 * log lam

/-- `d_η(-Z)`. -/
noncomputable def zDEta (a μ lam s : ℝ) : ℝ := (zoneAt C₀ c₀ β ν a μ lam s).2.2.2 (-cutZ β)

end Data

/-- The constant `K = C₀ + 13` of the reaction-interval lemmas for `C₀ = 3·10⁹`. -/
lemma zoneK_def : (3 * 10 ^ 9 + 13 : ℝ) = 3 * 10 ^ 9 + 13 := rfl

/-- **The middle data, zeroth order.** -/
theorem zone_values {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    |zE1 C₀ c₀ β ν a μ lam s| ≤ 80 * (3 * 10 ^ 9 + 5) * zEps a (Pstar a) (cutZ β) * cutZ β +
        400 * cutZ β * exp (-(4 / 5 * cutZ β)) ∧
      |zE2 C₀ c₀ β ν a μ lam s| ≤ 2 * (40 * (3 * 10 ^ 9 + 5) * zEps a (Pstar a) (cutZ β) +
        60 * cutZ β * exp (-(4 / 5 * cutZ β))) ∧
      |zDe C₀ c₀ β ν a μ lam s| ≤ 2 * (3 * 10 ^ 9 + 13) * zEps a (Pstar a) (cutZ β) ∧
      |zDEta C₀ c₀ β ν a μ lam s| ≤ (3 * 10 ^ 9 + 13) * zEps a (Pstar a) (cutZ β) / cutZ β := by
  have hs := zoneAt_spec h
  unfold ZoneOut at hs
  obtain ⟨-, -, -, -, -, hpt, he1, he2⟩ := hs
  obtain ⟨-, -, hZ0, -, -⟩ := h.zone_facts
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, hlam, -⟩ := h'
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have hmZ : -cutZ β ∈ Icc (-cutZ β) (cutZ β) := ⟨le_rfl, by linarith⟩
  obtain ⟨-, -, hd, hd', -⟩ := hpt (-cutZ β) hmZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zE1
    have e : (3 * 10 ^ 9 + 5 : ℝ) = 3 * 10 ^ 9 + 5 := rfl
    exact he1
  · unfold zE2
    have e : -(zoneAt C₀ c₀ β ν a μ lam s).2.1 (-cutZ β) / lam - 1 =
        (-(zoneAt C₀ c₀ β ν a μ lam s).2.1 (-cutZ β) - lam) / lam := by field_simp
    rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    have h1 : 0 ≤ 40 * (3 * 10 ^ 9 + 5) * zEps a (Pstar a) (cutZ β) +
        60 * cutZ β * exp (-(4 / 5 * cutZ β)) := le_trans (abs_nonneg _) he2
    nlinarith
  · unfold zDe; exact hd
  · unfold zDEta; exact hd'

/-! ### Derivatives along curves -/

set_option maxHeartbeats 32000000 in
/-- **The middle data along curves, `r ∈ {a, λ, s}`** (`μ' = 0`, `|a'|, |λ'|, |s'| ≤ 1`):
`|∂e₁| ≤ 10⁴KεZ⁴ + 200Z²e^{-2Z/5}`, `|∂e₂| ≤ 3·10⁴KεZ⁴ + 400Z²e^{-2Z/5}`, `|∂d_e| ≤ 20KεZ`,
`|∂d_η(-Z)| ≤ 10Kε` with `K = 3·10⁹ + 13`, `ε = aZ²/P`. -/
theorem zone_data_curve {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ 0 r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (ha' : |a'| ≤ 1) (hl' : |lam'| ≤ 1) (hs' : |s'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∃ D₁ D₂ D₃ D₄ : ℝ,
      HasDerivAt (fun r => zE1 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₁ r₀ ∧
      HasDerivAt (fun r => zE2 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₂ r₀ ∧
      HasDerivAt (fun r => zDe C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₃ r₀ ∧
      HasDerivAt (fun r => zDEta C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₄ r₀ ∧
      |D₁| ≤ 10000 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ^ 4 +
        200 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ∧
      |D₂| ≤ 30000 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ^ 4 +
        400 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ∧
      |D₃| ≤ 20 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ∧
      |D₄| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) := by
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg0.zone_facts
  have hreg0' := hreg0
  obtain ⟨-, -, -, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hlb := abs_le.mp hlam
  have hss := abs_le.mp hsab
  have hl0 : 0 < lam r₀ := by linarith [hlb.1]
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  set Z := cutZ β with hZdef
  have hmZ : -Z ∈ Icc (-Z) Z := ⟨le_rfl, by linarith⟩
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hΦ, hΦ₁, hΘ, hΘ₁, -, -, hb1, hb2, hb3⟩ :=
    zoneAt_C1 ha hμ hl hs ha' hl' hs' hreg (-Z) hmZ
  set K := (3 * 10 ^ 9 + 13 : ℝ) with hK
  set ε := zEps (a r₀) (Pstar (a r₀)) Z with hεdef
  have hε0 : 0 ≤ ε := by rw [hεdef]; unfold zEps; positivity
  -- the profile at `t = λ(-Z - s)`
  obtain ⟨-, -, -, hth2m, hwm, -⟩ := ideal_ends (by linarith : (100 : ℝ) ≤ Z) hlam hsab
  set Dm := lam' * (-Z - s r₀) - lam r₀ * s' with hDm
  have hDmb : |Dm| ≤ Z + 3 := by
    have h1 := abs_sub (lam' * (-Z - s r₀)) (lam r₀ * s')
    rw [abs_mul, abs_mul, abs_of_pos hl0] at h1
    have h2 : |-Z - s r₀| ≤ Z + 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : |lam'| * |-Z - s r₀| ≤ 1 * (Z + 1) := mul_le_mul hl' h2 (abs_nonneg _) zero_le_one
    have h4 : lam r₀ * |s'| ≤ 2 * 1 := mul_le_mul (by linarith) hs' (abs_nonneg _) (by norm_num)
    rw [hDm]; linarith
  have hw1 : 0 ≤ 1 - thw (lam r₀ * (-Z - s r₀)) := by linarith [thw_le_one (lam r₀ * (-Z - s r₀))]
  have hW := thw_le_one (lam r₀ * (-Z - s r₀))
  have hW0 := (thw_pos (lam r₀ * (-Z - s r₀))).le
  have hE := exp_pos (-(2 * Z / 5))
  have hbΦ : |Φ - zPhi0 (lam r₀) (s r₀) lam' s' (-Z)| ≤ 10000 * K * ε * Z ^ 4 := by
    have h1 : 10000 * K * ε * Z ^ 4 * thw (lam r₀ * (-Z - s r₀)) ≤ 10000 * K * ε * Z ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    linarith [abs_nonneg (Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z))]
  have hbΦ₁ : |Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)| ≤ 10000 * K * ε * Z ^ 4 := by
    have h1 : 10000 * K * ε * Z ^ 4 * thw (lam r₀ * (-Z - s r₀)) ≤ 10000 * K * ε * Z ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    linarith [abs_nonneg (Φ - zPhi0 (lam r₀) (s r₀) lam' s' (-Z))]
  -- `e₁`
  have hd1 : HasDerivAt (fun r => zE1 C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
      (Φ - (lam' * (Z + s r₀) + lam r₀ * s')) r₀ := by
    have h := hΦ.sub ((hl.mul (hs.const_add Z)).const_add innerC0)
    unfold zE1
    refine h.congr_deriv ?_
    ring
  -- `e₂`
  set f'₀ := (zoneAt C₀ c₀ β ν (a r₀) (μ r₀) (lam r₀) (s r₀)).2.1 (-Z) with hf'₀
  have hd2 : HasDerivAt (fun r => zE2 C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
      (-Φ₁ / lam r₀ + f'₀ * lam' / lam r₀ ^ 2) r₀ := by
    have h := (hΦ₁.fun_neg.fun_div hl hl0.ne').sub_const 1
    unfold zE2
    refine h.congr_deriv ?_
    rw [hf'₀]
    field_simp
    ring
  -- `d_e`
  have hd3 : HasDerivAt (fun r => zDe C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
      (Θ - 2 * (lam' / lam r₀)) r₀ := by
    have h := hΘ.sub ((hl.log hl0.ne').const_mul 2)
    unfold zDe
    exact h
  refine ⟨_, _, _, _, hd1, hd2, hd3, hΘ₁, ?_, ?_, hb2, hb3⟩
  · -- `|∂e₁|`
    have e : Φ - (lam' * (Z + s r₀) + lam r₀ * s') =
        (Φ - zPhi0 (lam r₀) (s r₀) lam' s' (-Z)) + (1 - thw (lam r₀ * (-Z - s r₀))) * Dm := by
      unfold zPhi0; rw [hDm]; ring
    rw [e]
    have h1 := abs_add_le (Φ - zPhi0 (lam r₀) (s r₀) lam' s' (-Z))
      ((1 - thw (lam r₀ * (-Z - s r₀))) * Dm)
    have h2 : |(1 - thw (lam r₀ * (-Z - s r₀))) * Dm| ≤ 26 * (2 * Z) * exp (-(2 * Z / 5)) * (Z + 3) := by
      rw [abs_mul, abs_of_nonneg hw1]
      exact mul_le_mul hwm hDmb (abs_nonneg _) (by positivity)
    have h3 : 26 * (2 * Z) * exp (-(2 * Z / 5)) * (Z + 3) ≤ 200 * Z ^ 2 * exp (-(2 * Z / 5)) := by
      have : 0 ≤ Z * exp (-(2 * Z / 5)) := mul_nonneg (by linarith) hE.le
      nlinarith
    linarith
  · -- `|∂e₂|`
    obtain ⟨-, -, -, -, -, -, -, he2⟩ := (show ZoneOut ν (a r₀) (Pstar (a r₀)) (μ r₀) c₀ Z (s r₀) (lam r₀)
      (3 * 10 ^ 9) (hotU C₀ c₀ β ν (a r₀) (μ r₀) (lam r₀) (s r₀))
      (hotPp C₀ c₀ β ν (a r₀) (μ r₀) (lam r₀) (s r₀)) (zoneAt C₀ c₀ β ν (a r₀) (μ r₀) (lam r₀) (s r₀))
      from zoneAt_spec hreg0)
    rw [← hf'₀] at he2
    set e₀ := 40 * (3 * 10 ^ 9 + 5) * ε + 60 * Z * exp (-(4 / 5 * Z)) with he₀
    have hEe : exp (-(4 / 5 * Z)) ≤ exp (-(2 * Z / 5)) := exp_le_exp.mpr (by linarith)
    have e : -Φ₁ / lam r₀ + f'₀ * lam' / lam r₀ ^ 2 =
        -(Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)) / lam r₀ -
          lam' * (1 - thw (lam r₀ * (-Z - s r₀))) / lam r₀ -
          th2 (lam r₀ * (-Z - s r₀)) * Dm + (f'₀ + lam r₀) * lam' / lam r₀ ^ 2 := by
      unfold zPhi01; rw [hDm]; field_simp; ring
    rw [e]
    have hinv : 1 / lam r₀ ≤ 2 := by rw [div_le_iff₀ hl0]; linarith
    have hinv2 : 1 / lam r₀ ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have t1 : |-(Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)) / lam r₀| ≤ 2 * (10000 * K * ε * Z ^ 4) := by
      rw [abs_div, abs_neg, abs_of_pos hl0, div_eq_mul_one_div]
      have := mul_le_mul hbΦ₁ hinv (by positivity) (by positivity)
      linarith
    have t2 : |lam' * (1 - thw (lam r₀ * (-Z - s r₀))) / lam r₀| ≤
        2 * (26 * (2 * Z) * exp (-(2 * Z / 5))) := by
      rw [abs_div, abs_mul, abs_of_pos hl0, abs_of_nonneg hw1, div_eq_mul_one_div]
      have h1 : |lam'| * (1 - thw (lam r₀ * (-Z - s r₀))) ≤ 1 * (26 * (2 * Z) * exp (-(2 * Z / 5))) :=
        mul_le_mul hl' hwm hw1 zero_le_one
      have := mul_le_mul h1 hinv (by positivity) (by positivity)
      linarith
    have t3 : |th2 (lam r₀ * (-Z - s r₀)) * Dm| ≤ 27 * exp (-(2 * Z / 5)) * (Z + 3) := by
      rw [abs_mul, abs_of_pos (th2_pos _)]
      exact mul_le_mul hth2m hDmb (abs_nonneg _) (by positivity)
    have t4 : |(f'₀ + lam r₀) * lam' / lam r₀ ^ 2| ≤ 2 * e₀ := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < lam r₀ ^ 2), div_eq_mul_one_div]
      have h1 : |f'₀ + lam r₀| ≤ e₀ := by
        rw [show f'₀ + lam r₀ = -(-f'₀ - lam r₀) by ring, abs_neg]; exact he2
      have h2 : |f'₀ + lam r₀| * |lam'| ≤ e₀ * 1 :=
        mul_le_mul h1 hl' (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      have := mul_le_mul h2 hinv2 (by positivity) (by linarith [le_trans (abs_nonneg _) h1])
      linarith
    have s1 := abs_add_le (-(Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)) / lam r₀ -
      lam' * (1 - thw (lam r₀ * (-Z - s r₀))) / lam r₀ - th2 (lam r₀ * (-Z - s r₀)) * Dm)
      ((f'₀ + lam r₀) * lam' / lam r₀ ^ 2)
    have s2 := abs_sub (-(Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)) / lam r₀ -
      lam' * (1 - thw (lam r₀ * (-Z - s r₀))) / lam r₀) (th2 (lam r₀ * (-Z - s r₀)) * Dm)
    have s3 := abs_sub (-(Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' (-Z)) / lam r₀)
      (lam' * (1 - thw (lam r₀ * (-Z - s r₀))) / lam r₀)
    have h4 : 2 * e₀ ≤ 10000 * K * ε * Z ^ 4 + 120 * Z ^ 2 * exp (-(2 * Z / 5)) := by
      rw [he₀]
      have hZ4 : 1 ≤ Z ^ 4 := one_le_pow₀ (by linarith)
      have h5 : 80 * (3 * 10 ^ 9 + 5) * ε ≤ 10000 * K * ε * Z ^ 4 := by
        rw [hK]
        have : 80 * (3 * 10 ^ 9 + 5) * ε ≤ 10000 * (3 * 10 ^ 9 + 13) * ε * 1 := by nlinarith
        nlinarith
      have h6 : 120 * Z * exp (-(4 / 5 * Z)) ≤ 120 * Z ^ 2 * exp (-(2 * Z / 5)) := by
        have h7 : Z ≤ Z ^ 2 := by nlinarith
        have := mul_le_mul h7 hEe (exp_pos _).le (by positivity)
        nlinarith
      linarith
    have h5 : 2 * (26 * (2 * Z) * exp (-(2 * Z / 5))) + 27 * exp (-(2 * Z / 5)) * (Z + 3) ≤
        280 * Z ^ 2 * exp (-(2 * Z / 5)) := by
      have : 0 ≤ Z * exp (-(2 * Z / 5)) := mul_nonneg (by linarith) hE.le
      nlinarith
    linarith

set_option maxHeartbeats 16000000 in
/-- **The middle data along curves, `r = μ`**: all four derivatives are at most `2000KZ⁴/P`. -/
theorem zone_data_curve_mu {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ μ' : ℝ}
    (ha : HasDerivAt a 0 r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam 0 r₀)
    (hs : HasDerivAt s 0 r₀) (hμ' : |μ'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∃ D₁ D₂ D₃ D₄ : ℝ,
      HasDerivAt (fun r => zE1 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₁ r₀ ∧
      HasDerivAt (fun r => zE2 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₂ r₀ ∧
      HasDerivAt (fun r => zDe C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₃ r₀ ∧
      HasDerivAt (fun r => zDEta C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D₄ r₀ ∧
      |D₁| ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) ∧
      |D₂| ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) ∧
      |D₃| ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) ∧
      |D₄| ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) := by
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg0.zone_facts
  have hreg0' := hreg0
  obtain ⟨-, -, -, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hlb := abs_le.mp hlam
  have hl0 : 0 < lam r₀ := by linarith [hlb.1]
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  set Z := cutZ β with hZdef
  have hmZ : -Z ∈ Icc (-Z) Z := ⟨le_rfl, by linarith⟩
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hΦ, hΦ₁, hΘ, hΘ₁, hb1, hb2, hb3⟩ :=
    zoneAt_C1_mu ha hμ hl hs hμ' hreg (-Z) hmZ
  set B := (3 * 10 ^ 9 + 13) * Z ^ 4 / Pstar (a r₀) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hW := thw_le_one (lam r₀ * (-Z - s r₀))
  have hW0 := (thw_pos (lam r₀ * (-Z - s r₀))).le
  have e1 : 1000 * (3 * 10 ^ 9 + 13) * Z ^ 4 / Pstar (a r₀) = 1000 * B := by rw [hB]; ring
  rw [e1] at hb1
  have hΦb : |Φ| + |Φ₁| ≤ 1000 * B := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 1000 * B)
    linarith
  have e2 : 2000 * (3 * 10 ^ 9 + 13) * Z ^ 4 / Pstar (a r₀) = 2000 * B := by rw [hB]; ring
  rw [e2]
  have hd1 : HasDerivAt (fun r => zE1 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) Φ r₀ := by
    have h := hΦ.sub ((hl.mul (hs.const_add Z)).const_add innerC0)
    unfold zE1
    refine h.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun r => zE2 C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) (-Φ₁ / lam r₀) r₀ := by
    have h := (hΦ₁.fun_neg.fun_div hl hl0.ne').sub_const 1
    unfold zE2
    refine h.congr_deriv ?_
    field_simp
    ring
  have hd3 : HasDerivAt (fun r => zDe C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) Θ r₀ := by
    have h := hΘ.sub ((hl.log hl0.ne').const_mul 2)
    unfold zDe
    refine h.congr_deriv ?_
    ring
  refine ⟨_, _, _, _, hd1, hd2, hd3, hΘ₁, by linarith [abs_nonneg Φ₁], ?_, by linarith, by linarith⟩
  rw [abs_div, abs_neg, abs_of_pos hl0, div_le_iff₀ hl0]
  have : |Φ₁| ≤ 1000 * B := by linarith [abs_nonneg Φ]
  nlinarith

/-! ### The reaction gap along curves -/

/-- The reaction gap `g = qf - q₀F₀` of the middle solution at `η`. -/
noncomputable def zGapPt (C₀ c₀ β ν a μ lam s η : ℝ) : ℝ :=
  exp ((zoneAt C₀ c₀ β ν a μ lam s).2.2.1 η - (zoneAt C₀ c₀ β ν a μ lam s).1 η) *
    (zoneAt C₀ c₀ β ν a μ lam s).1 η / 2 - lam ^ 2 * th2 (lam * (η - s))

/-- The smallness used for the reaction gap: `2Kε + 6·77KεZ ≤ 1/3`. -/
lemma HotReg.gap_small {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    2 * (3 * 10 ^ 9 + 13) * zEps a (Pstar a) (cutZ β) +
      6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * zEps a (Pstar a) (cutZ β) * cutZ β)) ≤ 1 / 3 := by
  have hs := h.zone_small
  obtain ⟨-, -, hZ0, -, -⟩ := h.zone_facts
  obtain ⟨hν1, hν2, ha5, hP2, -⟩ := h.facts
  have hP0 : 0 < Pstar a := by nlinarith
  have hε : 0 ≤ zEps a (Pstar a) (cutZ β) := by unfold zEps; positivity
  have hZ2 : 1 ≤ cutZ β ^ 2 := one_le_pow₀ (by linarith)
  have hZ3 : cutZ β ≤ cutZ β ^ 3 := by
    have e : cutZ β ^ 3 = cutZ β * cutZ β ^ 2 := by ring
    rw [e]; exact le_mul_of_one_le_right (by linarith) hZ2
  have h1 : zEps a (Pstar a) (cutZ β) * cutZ β ≤ zEps a (Pstar a) (cutZ β) * cutZ β ^ 3 :=
    mul_le_mul_of_nonneg_left hZ3 hε
  have h2 : zEps a (Pstar a) (cutZ β) ≤ zEps a (Pstar a) (cutZ β) * cutZ β ^ 3 :=
    le_mul_of_one_le_right hε (by nlinarith)
  nlinarith

set_option maxHeartbeats 32000000 in
/-- **The reaction gap along curves, `r ∈ {a, λ, s}`**: `|∂g(η)| ≤ 10⁷KεZ⁴e^{-9|η|/20}`. -/
theorem zone_gap_curve {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ 0 r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (ha' : |a'| ≤ 1) (hl' : |lam'| ≤ 1) (hs' : |s'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), ∃ D : ℝ,
      HasDerivAt (fun r => zGapPt C₀ c₀ β ν (a r) (μ r) (lam r) (s r) η) D r₀ ∧
      |D| ≤ 10 ^ 7 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ^ 4 *
        exp (-(9 / 20 * |η|)) := by
  intro η hη
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg0.zone_facts
  have hreg0' := hreg0
  obtain ⟨-, -, -, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hlb := abs_le.mp hlam
  have hl0 : 0 < lam r₀ := by linarith [hlb.1]
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  set Z := cutZ β with hZdef
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hΦ, hΦ₁, hΘ, hΘ₁, -, -, hb1, hb2, hb3⟩ :=
    zoneAt_C1 ha hμ hl hs ha' hl' hs' hreg η hη
  set K := (3 * 10 ^ 9 + 13 : ℝ) with hK
  set ε := zEps (a r₀) (Pstar (a r₀)) Z with hεdef
  have hε0 : 0 ≤ ε := by rw [hεdef]; unfold zEps; positivity
  -- the zone values at `η`
  have hout := zoneAt_spec hreg0
  unfold ZoneOut at hout
  obtain ⟨-, -, -, -, -, hpt, -, -⟩ := hout
  obtain ⟨hf0, -, hd, -, Δ, hfΔ, hΔ⟩ := hpt η hη
  set δ := 11 / 10 * (70 * (3 * 10 ^ 9 + 5) * ε * Z) with hδdef
  have hlΔ : |lam r₀ * Δ| ≤ δ := by
    rw [abs_mul, abs_of_pos hl0, hδdef]
    exact mul_le_mul (by linarith [hlb.2]) hΔ (abs_nonneg _) (by norm_num)
  have hsmall := hreg0.gap_small
  -- the derivative
  have hgd := hasDerivAt_reaction_gap (η := η) (f := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (d := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) hΦ hΘ hl hs hl0.ne'
  refine ⟨_, hgd, ?_⟩
  rw [hfΔ]
  -- the pointwise estimate
  have hW := thw_le_one (lam r₀ * (η - s r₀))
  have hWpos := thw_pos (lam r₀ * (η - s r₀))
  have hB₂ : |Φ - zPhi0 (lam r₀) (s r₀) lam' s' η| ≤
      (10000 * K * ε * Z ^ 4) * thw (lam r₀ * (η - s r₀)) := by
    linarith [abs_nonneg (Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' η)]
  have hB₃ := (ZoneHyp.zPhi_bounds hreg0.zoneHyp hl' hs' hη).1
  have hB₁ : |Θ - 2 * lam' / lam r₀| ≤ 20 * K * ε * Z := by
    rw [mul_div_assoc]; exact hb2
  have hB₄ : |2 * lam' / lam r₀| ≤ 3 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hl0, div_le_iff₀ hl0]
    nlinarith
  have hD₁0 : 0 ≤ 2 * K * ε := by positivity
  have hmain := zone_gap_pointwise (η := η) (Δ := Δ) hlam hd hlΔ hsmall hD₁0 hB₁ hB₂ hB₃ hB₄
    (by positivity) (by linarith)
  refine hmain.trans ?_
  -- the constants
  have hmaj := th2_majorant (η := η) hlam hsab
  have hth2 := (th2_pos (lam r₀ * (η - s r₀))).le
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hZ1 : 1 ≤ Z := by linarith
  have hδK : δ ≤ 77 * K * ε * Z := by
    rw [hδdef, hK]
    have : 0 ≤ ε * Z := mul_nonneg hε0 (by linarith)
    nlinarith
  have hbr : 3 * (2 * K * ε + 6 * δ) * 3 + 2 * (20 * K * ε * Z) +
      4 * (3 * (2 * K * ε) + 12 * δ) * (2 * Z) + 8 * (10000 * K * ε * Z ^ 4) ≤
      100000 * K * ε * Z ^ 4 := by
    have hKε : 0 ≤ K * ε := by positivity
    have hZ2 : Z ≤ Z ^ 2 := by nlinarith
    have hZ4 : Z ^ 2 ≤ Z ^ 4 := by nlinarith
    have h1 : K * ε * Z ≤ K * ε * Z ^ 4 := mul_le_mul_of_nonneg_left (hZ2.trans hZ4) hKε
    have h2 : K * ε ≤ K * ε * Z ^ 4 := le_mul_of_one_le_right hKε (by nlinarith)
    have h3 : K * ε * Z ^ 2 ≤ K * ε * Z ^ 4 := mul_le_mul_of_nonneg_left hZ4 hKε
    have h4 : δ * Z ≤ 77 * (K * ε * Z ^ 2) := by
      have := mul_le_mul_of_nonneg_right hδK (by linarith : (0 : ℝ) ≤ Z); nlinarith
    nlinarith
  have hbr0 : 0 ≤ 3 * (2 * K * ε + 6 * δ) * 3 + 2 * (20 * K * ε * Z) +
      4 * (3 * (2 * K * ε) + 12 * δ) * (2 * Z) + 8 * (10000 * K * ε * Z ^ 4) := by positivity
  calc lam r₀ ^ 2 * th2 (lam r₀ * (η - s r₀)) * (3 * (2 * K * ε + 6 * δ) * 3 + 2 * (20 * K * ε * Z) +
        4 * (3 * (2 * K * ε) + 12 * δ) * (2 * Z) + 8 * (10000 * K * ε * Z ^ 4)) ≤
      70 * exp (-(9 / 20 * |η|)) * (100000 * K * ε * Z ^ 4) :=
        mul_le_mul hmaj hbr hbr0 (by positivity)
    _ ≤ 10 ^ 7 * K * ε * Z ^ 4 * exp (-(9 / 20 * |η|)) := by
        have : 0 ≤ K * ε * Z ^ 4 * exp (-(9 / 20 * |η|)) := by positivity
        nlinarith

set_option maxHeartbeats 32000000 in
/-- **The reaction gap along curves, `r = μ`**: `|∂_μg(η)| ≤ 10⁶KZ⁴e^{-9|η|/20}/P`. -/
theorem zone_gap_curve_mu {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ μ' : ℝ}
    (ha : HasDerivAt a 0 r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam 0 r₀)
    (hs : HasDerivAt s 0 r₀) (hμ' : |μ'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), ∃ D : ℝ,
      HasDerivAt (fun r => zGapPt C₀ c₀ β ν (a r) (μ r) (lam r) (s r) η) D r₀ ∧
      |D| ≤ 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * exp (-(9 / 20 * |η|)) := by
  intro η hη
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg0.zone_facts
  have hreg0' := hreg0
  obtain ⟨-, -, -, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hlb := abs_le.mp hlam
  have hl0 : 0 < lam r₀ := by linarith [hlb.1]
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  set Z := cutZ β with hZdef
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hΦ, hΦ₁, hΘ, hΘ₁, hb1, hb2, hb3⟩ :=
    zoneAt_C1_mu ha hμ hl hs hμ' hreg η hη
  set K := (3 * 10 ^ 9 + 13 : ℝ) with hK
  set B := K * Z ^ 4 / Pstar (a r₀) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  set ε := zEps (a r₀) (Pstar (a r₀)) Z with hεdef
  have hε0 : 0 ≤ ε := by rw [hεdef]; unfold zEps; positivity
  have hout := zoneAt_spec hreg0
  unfold ZoneOut at hout
  obtain ⟨-, -, -, -, -, hpt, -, -⟩ := hout
  obtain ⟨hf0, -, hd, -, Δ, hfΔ, hΔ⟩ := hpt η hη
  set δ := 11 / 10 * (70 * (3 * 10 ^ 9 + 5) * ε * Z) with hδdef
  have hlΔ : |lam r₀ * Δ| ≤ δ := by
    rw [abs_mul, abs_of_pos hl0, hδdef]
    exact mul_le_mul (by linarith [hlb.2]) hΔ (abs_nonneg _) (by norm_num)
  have hsmall := hreg0.gap_small
  have hgd := hasDerivAt_reaction_gap (η := η)
    (f := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (d := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) hΦ hΘ hl hs hl0.ne'
  refine ⟨_, hgd, ?_⟩
  rw [hfΔ]
  have hW := thw_le_one (lam r₀ * (η - s r₀))
  have hWpos := thw_pos (lam r₀ * (η - s r₀))
  have hz0 : zPhi0 (lam r₀) (s r₀) 0 0 η = 0 := by unfold zPhi0; ring
  have hB₂ : |Φ - zPhi0 (lam r₀) (s r₀) 0 0 η| ≤ (1000 * B) * thw (lam r₀ * (η - s r₀)) := by
    rw [hz0, sub_zero]
    have e : 1000 * K * Z ^ 4 / Pstar (a r₀) = 1000 * B := by rw [hBdef]; ring
    rw [e] at hb1
    linarith [abs_nonneg Φ₁]
  have hB₃ : |zPhi0 (lam r₀) (s r₀) 0 0 η| ≤ 0 * thw (lam r₀ * (η - s r₀)) := by
    rw [hz0]; simp
  have hB₁ : |Θ - 2 * 0 / lam r₀| ≤ B := by
    rw [mul_zero, zero_div, sub_zero]; exact hb2
  have hB₄ : |2 * (0 : ℝ) / lam r₀| ≤ 0 := by simp
  have hD₁0 : 0 ≤ 2 * K * ε := by positivity
  have hmain := zone_gap_pointwise (η := η) (Δ := Δ) hlam hd hlΔ hsmall hD₁0 hB₁ hB₂ hB₃ hB₄
    (by positivity) le_rfl
  refine hmain.trans ?_
  have hmaj := th2_majorant (η := η) hlam hsab
  have hbr : 3 * (2 * K * ε + 6 * δ) * 0 + 2 * B + 4 * (3 * (2 * K * ε) + 12 * δ) * 0 +
      8 * (1000 * B) = 8002 * B := by ring
  rw [hbr]
  calc lam r₀ ^ 2 * th2 (lam r₀ * (η - s r₀)) * (8002 * B) ≤
      70 * exp (-(9 / 20 * |η|)) * (8002 * B) :=
        mul_le_mul_of_nonneg_right hmaj (by positivity)
    _ ≤ 10 ^ 6 * K * Z ^ 4 / Pstar (a r₀) * exp (-(9 / 20 * |η|)) := by
        have e : 10 ^ 6 * K * Z ^ 4 / Pstar (a r₀) = 10 ^ 6 * B := by rw [hBdef]; ring
        rw [e]
        have : 0 ≤ B * exp (-(9 / 20 * |η|)) := by positivity
        nlinarith

/-! ### From curves to Lipschitz bounds on a window -/

/-- **Lipschitz bounds from curve derivatives.** If along every differentiable curve with
`|x'| ≤ 1` staying in `[lo, hi]` the function `g ∘ x` has a derivative bounded by `L`, then `g` is
`L`-Lipschitz on `[lo, hi]` (the ends are reached by curves touching them from inside). -/
lemma lip_of_curves {g : ℝ → ℝ} {lo hi L : ℝ} (hlohi : lo < hi) (hL : 0 ≤ L)
    (hcurve : ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) → ∃ D, HasDerivAt (fun r => g (x r)) D r₀ ∧ |D| ≤ L)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |g x₁ - g x₀| ≤ L * |x₁ - x₀| := by
  refine lip_of_deriv_window hL hx₀ hx₁ ?_ ?_ ?_
  · intro x hx
    obtain ⟨D, hD, hDb⟩ := hcurve (fun r => r) x 1 (hasDerivAt_id x) (by norm_num)
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr; exact ⟨hr.1.le, hr.2.le⟩)
    exact ⟨D, hD, hDb⟩
  · have hd : HasDerivAt (fun r => lo + (r - lo) ^ 2) 0 lo := by
      have := ((hasDerivAt_id lo).sub_const lo).pow 2 |>.const_add lo
      simpa using this
    obtain ⟨D, hD, -⟩ := hcurve _ lo 0 hd (by simp) (by
      have hc : ContinuousAt (fun r => lo + (r - lo) ^ 2) lo := hd.continuousAt
      have h1 : (fun r => lo + (r - lo) ^ 2) lo < hi := by simp; exact hlohi
      filter_upwards [hc.eventually (gt_mem_nhds h1)] with r hr
      exact ⟨by nlinarith [sq_nonneg (r - lo)], hr.le⟩)
    exact hD.continuousAt
  · have hd : HasDerivAt (fun r => hi - (r - hi) ^ 2) 0 hi := by
      have := ((hasDerivAt_id hi).sub_const hi).pow 2 |>.const_sub hi
      simpa using this
    obtain ⟨D, hD, -⟩ := hcurve _ hi 0 hd (by simp) (by
      have hc : ContinuousAt (fun r => hi - (r - hi) ^ 2) hi := hd.continuousAt
      have h1 : lo < (fun r => hi - (r - hi) ^ 2) hi := by simp; exact hlohi
      filter_upwards [hc.eventually (lt_mem_nhds h1)] with r hr
      exact ⟨hr.le, by nlinarith [sq_nonneg (r - hi)]⟩)
    exact hD.continuousAt

/-! ### The hot parameter box -/

/-- A product box of hot parameters on which the regime `HotReg` holds, with uniform bounds
`ε ≤ ε_max`, `P ≥ P_min`. -/
structure HotBoxHyp (C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ) : Prop where
  hβ : 4 * |C₀| + |c₀| + 60000 ≤ log β
  hν : ν ∈ Icc (1 / 2 : ℝ) 1
  hamin : log β ≤ amin
  hamax : amax ≤ 3 * log β
  hlt : amin < amax
  hP : ∀ a ∈ Icc amin amax, Pstar a ≤ 32 * β * a
  hμ : μmax ≤ C₀ * amin / β
  hε : ∀ a ∈ Icc amin amax, zEps a (Pstar a) (cutZ β) ≤ εmax
  hPmin : 0 < Pmin
  hPmin' : ∀ a ∈ Icc amin amax, Pmin ≤ Pstar a

namespace HotBoxHyp

variable {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}

lemma reg (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a μ lam s : ℝ}
    (ha : a ∈ Icc amin amax) (hμ0 : 0 < μ) (hμ : μ ≤ μmax) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (hs : s ∈ Icc (-1 : ℝ) 1) : HotReg C₀ c₀ β ν a μ lam s := by
  have hβ := H.hβ
  have ha0 : 0 < amin := by linarith [H.hamin, abs_nonneg C₀, abs_nonneg c₀]
  have hP := H.hP a ha
  have hPa : 0 < Pstar a := Pstar_pos (by linarith [ha.1])
  have hb : 0 < β := by
    by_contra hb
    have : 32 * β * a ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) (by linarith [ha.1] : (0 : ℝ) ≤ a)
      linarith
    linarith
  have hμa : μ ≤ C₀ * a / β := by
    have h1 : 0 < C₀ * amin / β := lt_of_lt_of_le hμ0 (hμ.trans H.hμ)
    have hC : 0 < C₀ := by
      by_contra hC
      have : C₀ * amin / β ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) ha0.le) hb.le
      linarith
    have h2 : C₀ * amin / β ≤ C₀ * a / β :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha.1 hC.le) hb.le
    linarith [H.hμ]
  refine ⟨hβ, H.hν, by linarith [H.hamin, ha.1], by linarith [H.hamax, ha.2], hP, hμ0, hμa, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [hlam.1, hlam.2]
  · rw [abs_le]; exact ⟨hs.1, hs.2⟩

lemma eventually_reg (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a μ lam s : ℝ → ℝ}
    {r₀ : ℝ} (ha : ∀ᶠ r in 𝓝 r₀, a r ∈ Icc amin amax) (hμ0 : ∀ᶠ r in 𝓝 r₀, 0 < μ r)
    (hμ : ∀ᶠ r in 𝓝 r₀, μ r ≤ μmax) (hlam : ∀ᶠ r in 𝓝 r₀, lam r ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (hs : ∀ᶠ r in 𝓝 r₀, s r ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r) := by
  filter_upwards [ha, hμ0, hμ, hlam, hs] with r h1 h2 h3 h4 h5
  exact H.reg h1 h2 h3 h4 h5

end HotBoxHyp

/-- The constants of the middle data in the directions `a, λ, s`. -/
noncomputable def zoneLipK (β εmax : ℝ) : ℝ :=
  30000 * (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4 + 400 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5))

/-! ### Lipschitz bounds along lines -/

set_option maxHeartbeats 32000000 in
/-- **The middle data are Lipschitz along lines of `(a, λ, s)` at fixed `μ`**, with the constant
`zoneLipK = 3·10⁴Kε_maxZ⁴ + 400Z²e^{-2Z/5}` (and `10⁷Kε_maxZ⁴e^{-9|η|/20}` for the reaction gap
at `η`). -/
theorem zone_lip_line {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}
    (hca : |ca| ≤ 1) (hcl : |cl| ≤ 1) (hcs : |cs| ≤ 1) (hlohi : lo < hi) (hμ0 : 0 < μ)
    (hμ : μ ≤ μmax)
    (hbox : ∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc amin amax ∧ l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧
      s₀ + cs * x ∈ Icc (-1 : ℝ) 1)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    (|zE1 C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        zE1 C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
          zoneLipK β εmax * |x₁ - x₀|) ∧
    (|zE2 C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        zE2 C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
          zoneLipK β εmax * |x₁ - x₀|) ∧
    (|zDe C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        zDe C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
          zoneLipK β εmax * |x₁ - x₀|) ∧
    (|zDEta C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        zDEta C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
          zoneLipK β εmax * |x₁ - x₀|) ∧
    (∀ η ∈ Icc (-cutZ β) (cutZ β),
      |zGapPt C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) η -
        zGapPt C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀) η| ≤
          10 ^ 7 * (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4 * exp (-(9 / 20 * |η|)) * |x₁ - x₀|) := by
  have hZ0 : 0 ≤ cutZ β := by
    have := H.hβ; have : cutZ β = 6 * log β := rfl; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hεm : 0 ≤ εmax := by
    have h1 := H.hε amin ⟨le_rfl, H.hlt.le⟩
    have h2 : 0 ≤ zEps amin (Pstar amin) (cutZ β) := by
      unfold zEps
      have ha0 : 0 < amin := by linarith [H.hamin, H.hβ, abs_nonneg C₀, abs_nonneg c₀]
      have := Pstar_pos ha0
      positivity
    linarith
  have hK0 : 0 ≤ zoneLipK β εmax := by unfold zoneLipK; positivity
  -- the curves through the box
  have hcurves : ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) →
      HasDerivAt (fun r => a₀ + ca * x r) (ca * x') r₀ ∧ HasDerivAt (fun _ : ℝ => μ) 0 r₀ ∧
      HasDerivAt (fun r => l₀ + cl * x r) (cl * x') r₀ ∧
      HasDerivAt (fun r => s₀ + cs * x r) (cs * x') r₀ ∧
      |ca * x'| ≤ 1 ∧ |cl * x'| ≤ 1 ∧ |cs * x'| ≤ 1 ∧
      (∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a₀ + ca * x r) μ (l₀ + cl * x r) (s₀ + cs * x r)) ∧
      zEps (a₀ + ca * x r₀) (Pstar (a₀ + ca * x r₀)) (cutZ β) ≤ εmax := by
    intro x r₀ x' hx hx' hxe
    have hb : ∀ c : ℝ, |c| ≤ 1 → |c * x'| ≤ 1 := fun c hc => by
      rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x']
    refine ⟨(hx.const_mul ca).const_add a₀, hasDerivAt_const _ _, (hx.const_mul cl).const_add l₀,
      (hx.const_mul cs).const_add s₀, hb ca hca, hb cl hcl, hb cs hcs, ?_, ?_⟩
    · filter_upwards [hxe] with r hr
      obtain ⟨h1, h2, h3⟩ := hbox (x r) hr
      exact H.reg h1 hμ0 hμ h2 h3
    · exact H.hε _ (hbox (x r₀) hxe.self_of_nhds).1
  have hEZ : 0 ≤ cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) := by positivity
  -- the four data
  have hdata : ∀ i : Fin 4, ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) → ∃ D,
        HasDerivAt (fun r => ([zE1 C₀ c₀ β ν, zE2 C₀ c₀ β ν, zDe C₀ c₀ β ν, zDEta C₀ c₀ β ν].get
          ⟨i, by simp⟩) (a₀ + ca * x r) μ (l₀ + cl * x r) (s₀ + cs * x r)) D r₀ ∧
        |D| ≤ zoneLipK β εmax := by
    intro i x r₀ x' hx hx' hxe
    obtain ⟨ha, hμd, hl, hs, ha', hl', hs', hreg, hεb⟩ := hcurves x r₀ x' hx hx' hxe
    obtain ⟨D₁, D₂, D₃, D₄, hd1, hd2, hd3, hd4, hb1, hb2, hb3, hb4⟩ :=
      zone_data_curve ha hμd hl hs ha' hl' hs' hreg
    set ε := zEps (a₀ + ca * x r₀) (Pstar (a₀ + ca * x r₀)) (cutZ β) with hεdef
    have hε0 : 0 ≤ ε := by
      rw [hεdef]; unfold zEps
      have ha0 : 0 < a₀ + ca * x r₀ := by
        have := (hbox (x r₀) hxe.self_of_nhds).1.1
        linarith [H.hamin, H.hβ, abs_nonneg C₀, abs_nonneg c₀]
      have := Pstar_pos ha0
      positivity
    have hZ1 : 1 ≤ cutZ β := by
      have := H.hβ; have : cutZ β = 6 * log β := rfl; linarith [abs_nonneg C₀, abs_nonneg c₀]
    have hZ4 : 1 ≤ cutZ β ^ 4 := one_le_pow₀ hZ1
    have hKe : (3 * 10 ^ 9 + 13) * ε ≤ (3 * 10 ^ 9 + 13) * εmax :=
      mul_le_mul_of_nonneg_left hεb (by norm_num)
    have hKe4 : (3 * 10 ^ 9 + 13) * ε * cutZ β ^ 4 ≤ (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4 :=
      mul_le_mul_of_nonneg_right hKe (by positivity)
    have hKe1 : (3 * 10 ^ 9 + 13) * ε * cutZ β ≤ (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4 := by
      have h1 : cutZ β ≤ cutZ β ^ 4 := by
        have : cutZ β ^ 4 = cutZ β * cutZ β ^ 3 := by ring
        rw [this]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hZ1)
      have := mul_le_mul hKe h1 (by linarith) (by positivity)
      linarith
    have hKe0 : (3 * 10 ^ 9 + 13) * ε ≤ (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4 := by
      have := mul_le_mul hKe hZ4 (by norm_num) (by positivity)
      linarith
    unfold zoneLipK
    fin_cases i
    · exact ⟨D₁, hd1, by nlinarith⟩
    · exact ⟨D₂, hd2, by nlinarith⟩
    · exact ⟨D₃, hd3, by nlinarith⟩
    · exact ⟨D₄, hd4, by nlinarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lip_of_curves (g := fun x => zE1 C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x))
      hlohi hK0 (hdata 0) hx₀ hx₁
  · exact lip_of_curves (g := fun x => zE2 C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x))
      hlohi hK0 (hdata 1) hx₀ hx₁
  · exact lip_of_curves (g := fun x => zDe C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x))
      hlohi hK0 (hdata 2) hx₀ hx₁
  · exact lip_of_curves (g := fun x => zDEta C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x))
      hlohi hK0 (hdata 3) hx₀ hx₁
  · intro η hη
    refine lip_of_curves (g := fun x => zGapPt C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x) η)
      hlohi (by positivity) ?_ hx₀ hx₁
    intro x r₀ x' hx hx' hxe
    obtain ⟨ha, hμd, hl, hs, ha', hl', hs', hreg, hεb⟩ := hcurves x r₀ x' hx hx' hxe
    obtain ⟨D, hD, hDb⟩ := zone_gap_curve ha hμd hl hs ha' hl' hs' hreg η hη
    refine ⟨D, hD, hDb.trans ?_⟩
    have hE := exp_pos (-(9 / 20 * |η|))
    apply mul_le_mul_of_nonneg_right _ hE.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hεb (by norm_num)

set_option maxHeartbeats 32000000 in
/-- **The middle data are Lipschitz in `μ`**, with the constant `2000KZ⁴/P_min` (and
`10⁶KZ⁴e^{-9|η|/20}/P_min` for the reaction gap at `η`). -/
theorem zone_lip_mu {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a lam s lo hi : ℝ}
    (ha : a ∈ Icc amin amax) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10)) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hlo : 0 < lo) (hlohi : lo < hi) (hhi : hi ≤ μmax)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    (|zE1 C₀ c₀ β ν a x₁ lam s - zE1 C₀ c₀ β ν a x₀ lam s| ≤
        2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * |x₁ - x₀|) ∧
    (|zE2 C₀ c₀ β ν a x₁ lam s - zE2 C₀ c₀ β ν a x₀ lam s| ≤
        2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * |x₁ - x₀|) ∧
    (|zDe C₀ c₀ β ν a x₁ lam s - zDe C₀ c₀ β ν a x₀ lam s| ≤
        2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * |x₁ - x₀|) ∧
    (|zDEta C₀ c₀ β ν a x₁ lam s - zDEta C₀ c₀ β ν a x₀ lam s| ≤
        2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * |x₁ - x₀|) ∧
    (∀ η ∈ Icc (-cutZ β) (cutZ β),
      |zGapPt C₀ c₀ β ν a x₁ lam s η - zGapPt C₀ c₀ β ν a x₀ lam s η| ≤
        10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * exp (-(9 / 20 * |η|)) * |x₁ - x₀|) := by
  have hPm := H.hPmin
  have hPa := H.hPmin' a ha
  have hK0 : 0 ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin := by positivity
  have hcurves : ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) →
      ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν a (x r) lam s := by
    intro x r₀ x' hx hx' hxe
    filter_upwards [hxe] with r hr
    exact H.reg ha (by linarith [hr.1]) (by linarith [hr.2]) hlam hs
  have hmono : ∀ B : ℝ, 0 ≤ B → B / Pstar a ≤ B / Pmin := fun B hB =>
    div_le_div_of_nonneg_left hB hPm hPa
  have hdata : ∀ i : Fin 4, ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) → ∃ D,
        HasDerivAt (fun r => ([zE1 C₀ c₀ β ν, zE2 C₀ c₀ β ν, zDe C₀ c₀ β ν, zDEta C₀ c₀ β ν].get
          ⟨i, by simp⟩) a (x r) lam s) D r₀ ∧
        |D| ≤ 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin := by
    intro i x r₀ x' hx hx' hxe
    obtain ⟨D₁, D₂, D₃, D₄, hd1, hd2, hd3, hd4, hb1, hb2, hb3, hb4⟩ :=
      zone_data_curve_mu (a := fun _ => a) (lam := fun _ => lam) (s := fun _ => s)
        (hasDerivAt_const _ _) hx (hasDerivAt_const _ _) (hasDerivAt_const _ _) hx'
        (hcurves x r₀ x' hx hx' hxe)
    have h := hmono (2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4) (by positivity)
    fin_cases i
    · exact ⟨D₁, hd1, hb1.trans h⟩
    · exact ⟨D₂, hd2, hb2.trans h⟩
    · exact ⟨D₃, hd3, hb3.trans h⟩
    · exact ⟨D₄, hd4, hb4.trans h⟩
  refine ⟨lip_of_curves (g := fun x => zE1 C₀ c₀ β ν a x lam s) hlohi hK0 (hdata 0) hx₀ hx₁,
    lip_of_curves (g := fun x => zE2 C₀ c₀ β ν a x lam s) hlohi hK0 (hdata 1) hx₀ hx₁,
    lip_of_curves (g := fun x => zDe C₀ c₀ β ν a x lam s) hlohi hK0 (hdata 2) hx₀ hx₁,
    lip_of_curves (g := fun x => zDEta C₀ c₀ β ν a x lam s) hlohi hK0 (hdata 3) hx₀ hx₁, ?_⟩
  intro η hη
  refine lip_of_curves (g := fun x => zGapPt C₀ c₀ β ν a x lam s η) hlohi (by positivity) ?_ hx₀ hx₁
  intro x r₀ x' hx hx' hxe
  obtain ⟨D, hD, hDb⟩ := zone_gap_curve_mu (a := fun _ => a) (lam := fun _ => lam)
    (s := fun _ => s) (hasDerivAt_const _ _) hx (hasDerivAt_const _ _) (hasDerivAt_const _ _) hx'
    (hcurves x r₀ x' hx hx' hxe) η hη
  refine ⟨D, hD, hDb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact hmono _ (by positivity)

/-! ### The middle centroid -/

/-- The middle contribution to the localized centroid, `∫_{-Z}^Z(η - c₀)qf dη`, `q = ½e^{d-f}`. -/
noncomputable def zMid (C₀ c₀ β ν a μ lam s : ℝ) : ℝ :=
  ∫ η in (-cutZ β)..(cutZ β), (η - innerC0) *
    (exp ((zoneAt C₀ c₀ β ν a μ lam s).2.2.1 η - (zoneAt C₀ c₀ β ν a μ lam s).1 η) *
      (zoneAt C₀ c₀ β ν a μ lam s).1 η / 2)

lemma zone_continuousOn {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    ContinuousOn (zoneAt C₀ c₀ β ν a μ lam s).1 (Icc (-cutZ β) (cutZ β)) ∧
      ContinuousOn (zoneAt C₀ c₀ β ν a μ lam s).2.2.1 (Icc (-cutZ β) (cutZ β)) := by
  have hs := (zoneAt_spec h).1
  exact ⟨fun η hη => (hs η hη).1.continuousAt.continuousWithinAt,
    fun η hη => (hs η hη).2.2.1.continuousAt.continuousWithinAt⟩

lemma zGap_integrable {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    IntervalIntegrable (fun η => (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η) volume
      (-cutZ β) (cutZ β) := by
  obtain ⟨hf, hd⟩ := zone_continuousOn h
  obtain ⟨-, -, hZ0, -, -⟩ := h.zone_facts
  have hth2 : Continuous th2 := by unfold th2; have := continuous_innerTheta; fun_prop
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  unfold zGapPt
  exact (continuousOn_id.sub continuousOn_const).mul
    ((((hd.sub hf).rexp.mul hf).div_const 2).sub
      (continuousOn_const.mul (hth2.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))))

/-- **The middle centroid splits** as `λ(s - c₀) + c₀ + E + ∫(η - c₀)g`. -/
theorem zMid_eq {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    zMid C₀ c₀ β ν a μ lam s = lam * (s - innerC0) + innerC0 + idealErr (cutZ β) lam s +
      ∫ η in (-cutZ β)..(cutZ β), (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η := by
  have hth2 : Continuous th2 := by unfold th2; have := continuous_innerTheta; fun_prop
  have hi1 := zGap_integrable h
  have hi2 : IntervalIntegrable (fun η => (η - innerC0) * lam ^ 2 * th2 (lam * (η - s))) volume
      (-cutZ β) (cutZ β) := (by fun_prop : Continuous fun η =>
        (η - innerC0) * lam ^ 2 * th2 (lam * (η - s))).intervalIntegrable _ _
  have e : zMid C₀ c₀ β ν a μ lam s = ∫ η in (-cutZ β)..(cutZ β),
      ((η - innerC0) * lam ^ 2 * th2 (lam * (η - s)) +
        (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η) := by
    unfold zMid
    apply intervalIntegral.integral_congr
    intro η _
    simp only
    unfold zGapPt
    ring
  rw [e, intervalIntegral.integral_add hi2 hi1, ideal_centroid_eq]

/-- **The localized reaction gap, Lipschitz form**: pointwise bounds
`|g₁(η) - g₀(η)| ≤ Be^{-9|η|/20}δ` give `|∫(η - c)g₁ - ∫(η - c)g₀| ≤ 19Bδ`. -/
lemma centroid_gap_lip_pt {g₀ g₁ : ℝ → ℝ} {Z c B δ : ℝ} (hZ : 0 ≤ Z) (hc : |c| ≤ 5 / 4)
    (hBδ : 0 ≤ B * δ)
    (hpt : ∀ η ∈ Icc (-Z) Z, |g₁ η - g₀ η| ≤ B * exp (-(9 / 20 * |η|)) * δ)
    (hi₀ : IntervalIntegrable (fun η => (η - c) * g₀ η) volume (-Z) Z)
    (hi₁ : IntervalIntegrable (fun η => (η - c) * g₁ η) volume (-Z) Z) :
    |(∫ η in (-Z)..Z, (η - c) * g₁ η) - ∫ η in (-Z)..Z, (η - c) * g₀ η| ≤ 19 * (B * δ) := by
  rw [← intervalIntegral.integral_sub hi₁ hi₀]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -Z ≤ Z)
    (f := fun η => (η - c) * g₁ η - (η - c) * g₀ η)
    (g := fun η => 5 / 4 * (B * δ) * ((1 + |η|) * exp (-(9 / 20 * |η|))))
    (Filter.Eventually.of_forall fun η hη => by
      have hη' : η ∈ Icc (-Z) Z := ⟨hη.1.le, hη.2⟩
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have h1 := abs_sub_c_le (η := η) hc
      calc |η - c| * |g₁ η - g₀ η| ≤ 5 / 4 * (1 + |η|) * (B * exp (-(9 / 20 * |η|)) * δ) :=
            mul_le_mul h1 (hpt η hη') (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    ((by fun_prop : Continuous fun η : ℝ =>
      5 / 4 * (B * δ) * ((1 + |η|) * exp (-(9 / 20 * |η|)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hbd
  have hI := integral_majorant_le hZ
  have h5 : 5 / 4 * (B * δ) * ∫ η in (-Z)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) ≤
      5 / 4 * (B * δ) * 15 := mul_le_mul_of_nonneg_left hI (by positivity)
  linarith

/-- **The middle centroid, zeroth order** (`inputv3:reaction-error` integrated):
`|∫(η - c₀)qf - λ(s - c₀) - c₀| ≤ 200Z²e^{-2Z/5} + 4200(2Kε + 6δ)`, `δ = 77(C₀ + 5)εZ`. -/
theorem zMid_value {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    |zMid C₀ c₀ β ν a μ lam s - (lam * (s - innerC0) + innerC0)| ≤
      200 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) +
        4200 * (2 * (3 * 10 ^ 9 + 13) * zEps a (Pstar a) (cutZ β) +
          6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * zEps a (Pstar a) (cutZ β) * cutZ β))) := by
  rw [zMid_eq h]
  obtain ⟨-, -, hZ0, -, -⟩ := h.zone_facts
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, hlam, hsab⟩ := h'
  have hlb := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith [hlb.1]
  have hE := idealErr_le (by linarith : (100 : ℝ) ≤ cutZ β) hlam hsab
  have hsmall := h.gap_small
  set ε := zEps a (Pstar a) (cutZ β) with hεdef
  set δ := 11 / 10 * (70 * (3 * 10 ^ 9 + 5) * ε * cutZ β) with hδdef
  have hout := zoneAt_spec h
  unfold ZoneOut at hout
  obtain ⟨-, -, -, -, -, hpt, -, -⟩ := hout
  have hρ0 : 0 ≤ 3 * (2 * (3 * 10 ^ 9 + 13) * ε + 6 * δ) := by
    have : 0 ≤ ε := by
      rw [hεdef]; unfold zEps
      obtain ⟨-, -, ha5, hP2, -⟩ := h.facts
      have : 0 < Pstar a := by nlinarith
      positivity
    positivity
  have hgap := centroid_gap_le (g := zGapPt C₀ c₀ β ν a μ lam s) (Z := cutZ β) (c := innerC0)
    (by linarith) (by rw [abs_le]; constructor <;> linarith [innerC0_bounds.1, innerC0_bounds.2])
    hlam hsab hρ0 (fun η hη => by
      obtain ⟨-, -, hd, -, Δ, hfΔ, hΔ⟩ := hpt η hη
      have hlΔ : |lam * Δ| ≤ δ := by
        rw [abs_mul, abs_of_pos hl0, hδdef]
        exact mul_le_mul (by linarith [hlb.2]) hΔ (abs_nonneg _) (by norm_num)
      unfold zGapPt
      rw [hfΔ]
      exact reaction_error_le hl0 hd hlΔ (by linarith) (by
        have : 6 * δ ≤ 1 / 3 := by
          have : 0 ≤ 2 * (3 * 10 ^ 9 + 13) * ε := by
            have : 0 ≤ ε := by
              rw [hεdef]; unfold zEps
              obtain ⟨-, -, ha5, hP2, -⟩ := h.facts
              have : 0 < Pstar a := by nlinarith
              positivity
            positivity
          linarith
        linarith))
  have e : lam * (s - innerC0) + innerC0 + idealErr (cutZ β) lam s +
      (∫ η in (-cutZ β)..(cutZ β), (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η) -
        (lam * (s - innerC0) + innerC0) = idealErr (cutZ β) lam s +
      ∫ η in (-cutZ β)..(cutZ β), (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η := by ring
  rw [e]
  have := abs_add_le (idealErr (cutZ β) lam s)
    (∫ η in (-cutZ β)..(cutZ β), (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η)
  linarith

end ThermoBlowup
