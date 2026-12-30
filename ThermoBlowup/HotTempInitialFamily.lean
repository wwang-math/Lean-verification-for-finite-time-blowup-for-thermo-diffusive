/-
# Proposition `hottempgradv5:initialdata` for the constructed family

The base datum of Proposition `hottempv5:initialdata` is
`T₀(X) = χ(X){Θ₀ + y_{h,0}(|X|/λ₀)/q₀}`, with a physical cutoff `0 ≤ χ ≤ 1`, `χ = 1` on
`|X| ≤ R`, `|χ'| ≤ C_χ`, and `y_h = w₀ − W_h`, `W_h = 𝒲 + 2h`, `λ₀ = e^{(W_h − B₀)/2}`,
`q₀Θ₀ = ρB₀`. Its raw temperature perturbation `v₀(x) = q₀T₀(λ₀x) − q₀Θ₀ − y_h(x)` equals
`(χ(λ₀x) − 1)(ρB₀ + y_h(x))` for `x > 0` (`baseV0_hasDerivAt`), so it vanishes with its
derivative through `x = Ξ₀ = R/λ₀` (`cutoff_deriv_zero`). Beyond `Ξ₀`,
`|v₀'| ≤ λ₀C_χ|ρB₀ + y_h| + |w₀'| ≤ (RC_χ(ρ + 2)B₀ + 3)/Ξ₀` from the hot shape and flux, and
`δ₀Ξ₀^{3/2}(1 + x)` dominates it because `Ξ₀² = R²e^{B₀ − W_h} ≥ B₀³/K₀` (`e^{B₀} ≥ B₀⁷/7!`,
`e^{W_h} ≤ e²β⁴`, `β ≤ B₀`). Hence `(hottempgradv5:initialnear)` holds with derivative zero and
`(hottempgradv5:initialfar)` holds with `N_in = 1` (`hot_temp_initial_gradient_family`).
-/
import ThermoBlowup.HotFuelInitialFamily

open Real Set Filter Topology

namespace ThermoBlowup

/-- The base initial temperature `T₀(X) = χ(X){Θ + y_h(|X|/λ)/q}`, `y_h = w₀ − W_h`
(equation `hottempv5:basedata`). -/
noncomputable def baseT0 (K K' : ℝ → ℝ → ℝ) (χ : ℝ → ℝ) (β ν Wh q Θ lam X : ℝ) : ℝ :=
  χ X * (Θ + (asmW K K' β ν (mZero K K' β ν) (|X| / lam) - Wh) / q)

/-- Its raw temperature perturbation `v₀(x) = qT₀(λx) − qΘ − y_h(x)`. -/
noncomputable def baseV0 (K K' : ℝ → ℝ → ℝ) (χ : ℝ → ℝ) (β ν Wh q Θ lam x : ℝ) : ℝ :=
  q * baseT0 K K' χ β ν Wh q Θ lam (lam * x) - q * Θ -
    (asmW K K' β ν (mZero K K' β ν) x - Wh)

/-- A differentiable `χ ≤ 1` equal to `1` on `[-R, R]` has `χ' = 0` there. -/
lemma cutoff_deriv_zero {χ χ' : ℝ → ℝ} {R X : ℝ} (hχd : HasDerivAt χ (χ' X) X)
    (hχ1 : ∀ X, χ X ≤ 1) (hχR : ∀ X, |X| ≤ R → χ X = 1) (hX : |X| ≤ R) : χ' X = 0 := by
  have hmax : IsLocalMax χ X :=
    Filter.Eventually.of_forall (fun Y => by rw [hχR X hX]; exact hχ1 Y)
  exact hmax.hasDerivAt_eq_zero hχd

/-- `v₀ = (χ(λx) − 1)(qΘ + y_h)` near every `x > 0`, hence its derivative. -/
lemma baseV0_hasDerivAt {K K' : ℝ → ℝ → ℝ} {χ χ' : ℝ → ℝ} {β ν Wh q Θ lam x : ℝ}
    (hq : q ≠ 0) (hlam : 0 < lam) (hx : 0 < x) (hχd : HasDerivAt χ (χ' (lam * x)) (lam * x))
    (hw : HasDerivAt (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν) x) x) :
    HasDerivAt (baseV0 K K' χ β ν Wh q Θ lam)
      (lam * χ' (lam * x) * (q * Θ + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
        (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x) x := by
  have hev : baseV0 K K' χ β ν Wh q Θ lam =ᶠ[𝓝 x]
      fun y => (χ (lam * y) - 1) * (q * Θ + (asmW K K' β ν (mZero K K' β ν) y - Wh)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy0 : 0 < y := hy
    unfold baseV0 baseT0
    rw [abs_of_pos (mul_pos hlam hy0), mul_div_cancel_left₀ _ hlam.ne']
    field_simp
    ring
  have h1 : HasDerivAt (fun y => χ (lam * y)) (χ' (lam * x) * lam) x :=
    hχd.comp x ((hasDerivAt_id' x).const_mul lam |>.congr_deriv (mul_one lam))
  have h2 : HasDerivAt
      (fun y => (χ (lam * y) - 1) * (q * Θ + (asmW K K' β ν (mZero K K' β ν) y - Wh)))
      (χ' (lam * x) * lam * (q * Θ + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
        (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x) x :=
    (h1.sub_const 1).mul ((hw.sub_const Wh).const_add (q * Θ))
  exact (h2.congr_of_eventuallyEq hev).congr_deriv (by ring)

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Proposition `hottempgradv5:initialdata` for the constructed family.** For a fixed
`ρ ≥ 2`, physical radius `R > 0`, cutoff `χ` (`0 ≤ χ ≤ 1`, `χ = 1` on `|X| ≤ R`, `|χ'| ≤ C_χ`)
and `c_δ > 0`, there are a fixed hot cut `K_h` and a threshold such that for large `β`,
`ν ∈ [1/2, 1]`, `B₀ ≥ β`, `|h| ≤ 1`, `δ₀ ≥ c_δβ^{1−p}` and every `q₀ > 0` (`Θ₀ = ρB₀/q₀`), the
raw temperature perturbation of the base datum satisfies `(hottempgradv5:initialnear)` (its
derivative vanishes on `[b_h, b_h + 3/a]`) and `(hottempgradv5:initialfar)`:
`|v₀'| ≤ δ₀(1 + x)^{3/2}` on `[b_h + 1/a, 4Ξ₀]`. -/
theorem hot_temp_initial_gradient_family (hF : ColdFamily K K') {ρ R Cχ cδ : ℝ}
    (hρ : 2 ≤ ρ) (hR : 0 < R) (hCχ : 0 ≤ Cχ) (hcδ : 0 < cδ) {χ χ' : ℝ → ℝ}
    (hχd : ∀ X, HasDerivAt χ (χ' X) X) (hχ0 : ∀ X, 0 ≤ χ X) (hχ1 : ∀ X, χ X ≤ 1)
    (hχR : ∀ X, |X| ≤ R → χ X = 1) (hχb : ∀ X, |χ' X| ≤ Cχ) :
    ∃ Kh β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ B ≥ β, ∀ h ∈ Icc (-1 : ℝ) 1,
      ∀ δ ≥ cδ * β ^ (1 - ρ / (ρ - 1)), ∀ q > 0,
      (∀ x ∈ Icc (hfiCut K K' Kh β ν) (hfiCut K K' Kh β ν + 3 / famA K K' ν β),
        HasDerivAt (baseV0 K K' χ β ν (calW β + 2 * h) q (ρ * B / q)
          (exp ((calW β + 2 * h - B) / 2))) 0 x) ∧
      (∀ x ∈ Icc (hfiCut K K' Kh β ν + 1 / famA K K' ν β)
          (4 * (R / exp ((calW β + 2 * h - B) / 2))),
        ∃ d, HasDerivAt (baseV0 K K' χ β ν (calW β + 2 * h) q (ρ * B / q)
          (exp ((calW β + 2 * h - B) / 2))) d x ∧ |d| ≤ δ * (1 + x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Kh, B₁, β₁, hI⟩ := hot_fuel_initial_family hF (ρ := 2) (J := 0) (Cs := 1) (Re := 1)
    (Cin := 1) (cδ := 1) 0 le_rfl le_rfl one_pos one_pos zero_le_one one_pos
  obtain ⟨βH, hH⟩ := hot_profile_family hF (B := 1) one_pos
  obtain ⟨βF, hFp⟩ := hot_fuel_profile_family hF (Astar := 1) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (R * Cχ * (ρ + 2) + 3) / cδ := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * 5040 / R ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 + |Kh| + |innerC0| := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨Kh, max (max (max β₁ βH) (max βF βZ)) (max βA (max (exp 2)
    (K₀ * (C' + M ^ 2) + 100 + 2 * |log R|))), ?_⟩
  intro β hβ ν hν B hB h hh δ hδ q hq
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ1, hβH⟩, hβF, hβZ⟩, hβA, hβe, hβK⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hAf β hβA ν hν _ hy hy0
  obtain ⟨⟨hc1, hc80⟩, -⟩ := hI β hβ1 ν hν
  obtain ⟨-, hpt⟩ := hH β hβH ν hν
  obtain ⟨-, -, hptF⟩ := hFp β hβF ν hν
  have hanc : |2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2| ≤ 1 := anchor_scale Fa
  have hP0 : 0 < Pstar (famA K K' ν β) := Fa.Pb_pos
  have hPb : (10 : ℝ) ^ 8 ≤ Pstar (famA K K' ν β) := Fa.hPb
  have ha5 : (50000 : ℝ) ≤ famA K K' ν β := Fa.ha
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hlogβ : 2 ≤ log β := by rw [← log_exp 2]; exact log_le_log (exp_pos _) hβe
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
    linarith
  have hB0 : 0 < B := by linarith
  have hlogP0 : 0 ≤ log (Pstar (famA K K' ν β)) := log_nonneg (by linarith)
  -- `W_h ≥ 0` and `e^{W_h} ≤ e²β⁴`
  set Wh := calW β + 2 * h with hWh
  have hll : log (log β) ≤ log β := by
    have := log_le_sub_one_of_pos (by linarith : 0 < log β); linarith
  have hll0 : 0 ≤ log (log β) := log_nonneg (by linarith)
  have hWh0 : 0 ≤ Wh := by
    rw [hWh]; unfold calW; linarith [hh.1]
  have hWhu : Wh ≤ 4 * log β + 2 := by
    rw [hWh]; unfold calW; linarith [hh.2]
  set lam := exp ((Wh - B) / 2) with hlam
  have hlam0 : 0 < lam := exp_pos _
  set Ξ := R / lam with hΞ
  have hΞ0 : 0 < Ξ := div_pos hR hlam0
  have hlamΞ : lam = R / Ξ := by rw [hΞ]; field_simp
  -- `Ξ² ≥ B³/K₀`
  have hΞsq : B ^ 3 / K₀ ≤ Ξ ^ 2 := by
    have e1 : Ξ ^ 2 = R ^ 2 * exp B / exp Wh := by
      rw [hΞ, hlam, div_pow, ← exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * ((Wh - B) / 2) = Wh - B := by push_cast; ring
      rw [this, exp_sub]
      field_simp
    have e2 : exp Wh ≤ exp 2 * β ^ 4 := by
      calc exp Wh ≤ exp (4 * log β + 2) := exp_le_exp.mpr hWhu
        _ = exp 2 * β ^ 4 := by
          rw [exp_add, show 4 * log β = (4 : ℕ) * log β by norm_num, exp_nat_mul, exp_log hβ0]
          ring
    have e3 : B ^ 7 / 5040 ≤ exp B := by
      have := Real.pow_div_factorial_le_exp B hB0.le 7
      norm_num [Nat.factorial] at this ⊢; linarith
    have e4 : β ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hβ0.le hB 4
    have e5 : exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [h2]; nlinarith [exp_pos 1]
    rw [e1, hK₀, div_le_div_iff₀ (by positivity) (exp_pos _)]
    have k1 : B ^ 3 * exp Wh ≤ B ^ 3 * (8 * B ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc exp Wh ≤ exp 2 * β ^ 4 := e2
        _ ≤ 8 * B ^ 4 := mul_le_mul e5.le e4 (by positivity) (by norm_num)
    have k2 : B ^ 3 * (8 * B ^ 4) * (R ^ 2) ≤ 8 * 5040 * (R ^ 2 * exp B) := by
      have := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 8 * 5040 * R ^ 2)
      nlinarith
    have k3 : B ^ 3 * exp Wh * R ^ 2 ≤ B ^ 3 * (8 * B ^ 4) * R ^ 2 :=
      mul_le_mul_of_nonneg_right k1 (by positivity)
    field_simp
    nlinarith
  have hBK : K₀ * (C' + M ^ 2) ≤ B := by linarith [abs_nonneg (log R)]
  -- the cut and the region
  set bh := hfiCut K K' Kh β ν with hbh
  have ha1 : (1 : ℝ) ≤ famA K K' ν β := by linarith
  have hbhM : bh + 3 / famA K K' ν β ≤ M := by
    have h1 : bh ≤ 1 + (|Kh| * log (Pstar (famA K K' ν β)) + |innerC0|) /
        Pstar (famA K K' ν β) := by
      have e : bh = 1 + (Kh * log (Pstar (famA K K' ν β)) - innerC0) / Pstar (famA K K' ν β) :=
        rfl
      rw [e]
      have : Kh * log (Pstar (famA K K' ν β)) - innerC0 ≤
          |Kh| * log (Pstar (famA K K' ν β)) + |innerC0| := by
        have := mul_le_mul_of_nonneg_right (le_abs_self Kh) hlogP0
        linarith [neg_abs_le innerC0]
      have := div_le_div_of_nonneg_right this hP0.le
      linarith
    have h2 : (|Kh| * log (Pstar (famA K K' ν β)) + |innerC0|) / Pstar (famA K K' ν β) ≤
        |Kh| + |innerC0| := by
      rw [div_le_iff₀ hP0]
      have hl : log (Pstar (famA K K' ν β)) ≤ Pstar (famA K K' ν β) := by
        have := log_le_sub_one_of_pos hP0; linarith
      have k1 := mul_le_mul_of_nonneg_left hl (abs_nonneg Kh)
      have k2 : |innerC0| ≤ |innerC0| * Pstar (famA K K' ν β) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      nlinarith
    have h3 : 3 / famA K K' ν β ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [hM]; linarith
  have hMΞ : M ≤ Ξ := by
    have h1 : M ^ 2 ≤ Ξ ^ 2 := by
      have k1 : M ^ 2 ≤ B ^ 3 / K₀ := by
        rw [le_div_iff₀ hK₀0]
        have : K₀ * M ^ 2 ≤ B := by nlinarith [mul_nonneg hK₀0.le hC'0]
        have hB3 : B ≤ B ^ 3 := by
          have : 0 ≤ B * (B - 1) * (B + 1) :=
            mul_nonneg (mul_nonneg hB0.le (by linarith)) (by linarith)
          nlinarith
        nlinarith
      linarith
    nlinarith [sq_nonneg (M - Ξ), sq_nonneg (M + Ξ)]
  -- the derivative of `v₀` at `x > 0`
  have hqne : q ≠ 0 := (gt_iff_lt.mp hq).ne'
  have hd : ∀ x, 0 < x → HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam)
      (lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
        (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x) x := by
    intro x hx
    have h := baseV0_hasDerivAt (Θ := ρ * B / q) (Wh := Wh) hqne hlam0 hx (hχd (lam * x))
      (Fa.ode x hx.le).2.2.1
    rw [mul_div_cancel₀ _ hqne] at h
    exact h
  -- below `Ξ` the derivative vanishes
  have hzero : ∀ x, 0 < x → x ≤ Ξ → HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam) 0 x := by
    intro x hx hxΞ
    have hlx : |lam * x| ≤ R := by
      rw [abs_of_pos (mul_pos hlam0 hx), hlamΞ, div_mul_eq_mul_div, div_le_iff₀ hΞ0]
      exact mul_le_mul_of_nonneg_left hxΞ hR.le
    have h1 := cutoff_deriv_zero (hχd (lam * x)) hχ1 hχR hlx
    have h2 := hχR (lam * x) hlx
    have h := hd x hx
    rw [h1, h2] at h
    simpa using h
  refine ⟨fun x hx => hzero x (by linarith [hx.1]) (by linarith [hx.2]), ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by
    have : 0 ≤ 1 / famA K K' ν β := by positivity
    linarith [hx.1]
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hpow : 1 + x ≤ (1 + x) ^ (3 / 2 : ℝ) := by
    calc 1 + x = (1 + x) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (1 + x) ^ (3 / 2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rcases le_or_gt x Ξ with hxΞ | hxΞ
  · refine ⟨0, hzero x hx0 hxΞ, ?_⟩
    rw [abs_zero]; positivity
  refine ⟨_, hd x hx0, ?_⟩
  -- the hot shape and flux at `x`
  have hxcut : aR β (mZero K K' β ν) + 80 * log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x := by
    have : 0 ≤ 1 / famA K K' ν β := by positivity
    linarith [hx.1]
  have hxH : x ≥ aR β (mZero K K' β ν) + 20 * 1 * log (Pstar (mZero K K' β ν).2.2.2.1) /
      Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 : 20 * 1 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤
        80 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    have h2 : aR β (mZero K K' β ν) + 20 * 1 * log (Pstar (famA K K' ν β)) /
        Pstar (famA K K' ν β) ≤ x := by linarith
    exact h2
  obtain ⟨-, -, hxw, -⟩ := hpt x hxH
  have hxF : x ≥ aR β (mZero K K' β ν) + 20 * (1 + 3) * log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) := by
    have e : (20 : ℝ) * (1 + 3) = 80 := by norm_num
    rw [e]; exact hxcut
  obtain ⟨-, -, hwsh, -⟩ := hptF x hxF
  -- `|ρB + y_h| ≤ (ρ + 2)B`
  have hlx : log x ≤ 3 + |log R| + B / 2 := by
    have h4 : x ≤ 4 * Ξ := hx.2
    have h := log_le_log hx0 h4
    rw [log_mul (by norm_num) hΞ0.ne', hΞ, log_div hR.ne' hlam0.ne', hlam, log_exp] at h
    have hl4 : log 4 ≤ 3 := by have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have := le_abs_self (log R)
    linarith
  have hlx0 : 0 ≤ log x := log_nonneg hx1
  have hl2 : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hl50 : log 50 ≤ 49 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50); linarith
  have hl500 : 0 ≤ log 50 := log_nonneg (by norm_num)
  have hyb : |ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)| ≤ (ρ + 2) * B := by
    rw [abs_le] at hwsh hanc ⊢
    have hBR : 100 + 2 * |log R| ≤ B := by
      have : 0 ≤ K₀ * (C' + M ^ 2) := by positivity
      linarith
    rw [hWh]
    have h2B := mul_le_mul_of_nonneg_right hρ hB0.le
    constructor <;> nlinarith [hh.1, hh.2]
  have hw'b : |asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / Ξ := by
    have h1 : |asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / x := by
      rw [le_div_iff₀ hx0]
      have e : |x * asmW' K K' β ν (mZero K K' β ν) x| =
          |asmW' K K' β ν (mZero K K' β ν) x| * x := by
        rw [abs_mul, abs_of_pos hx0, mul_comm]
      linarith [hxw, e]
    exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hΞ0 hxΞ.le)
  have hχm : |χ (lam * x) - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hχ0 (lam * x), hχ1 (lam * x)]
  -- the derivative bound
  have hdb : |lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
      (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x| ≤
      (R * Cχ * (ρ + 2) * B + 3) / Ξ := by
    have k1 : |lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh))| ≤
        lam * Cχ * ((ρ + 2) * B) := by
      rw [abs_mul, abs_mul, abs_of_pos hlam0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχb _) hlam0.le) hyb (abs_nonneg _)
        (by positivity)
    have k2 : |(χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / Ξ := by
      rw [abs_mul]
      calc |χ (lam * x) - 1| * |asmW' K K' β ν (mZero K K' β ν) x| ≤ 1 * (3 / Ξ) :=
            mul_le_mul hχm hw'b (abs_nonneg _) zero_le_one
        _ = 3 / Ξ := one_mul _
    have e : lam * Cχ * ((ρ + 2) * B) + 3 / Ξ = (R * Cχ * (ρ + 2) * B + 3) / Ξ := by
      rw [hlamΞ]; field_simp
    calc _ ≤ |lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh))| +
          |(χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x| := abs_add_le _ _
      _ ≤ lam * Cχ * ((ρ + 2) * B) + 3 / Ξ := add_le_add k1 k2
      _ = _ := e
  refine le_trans hdb ?_
  -- `(RC_χ(ρ + 2)B + 3)/Ξ ≤ δΞ ≤ δ(1 + x)^{3/2}`
  have hδβ : cδ / β ≤ δ := by
    have hρ1 : 0 < ρ - 1 := by linarith
    have hp2 : ρ / (ρ - 1) ≤ 2 := by rw [div_le_iff₀ hρ1]; linarith
    have h1 : β ^ (-1 : ℝ) ≤ β ^ (1 - ρ / (ρ - 1)) :=
      rpow_le_rpow_of_exponent_le (by linarith [hlogβ, log_le_sub_one_of_pos hβ0]) (by linarith)
    rw [rpow_neg_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hcδ.le
    rw [div_eq_mul_inv]; linarith
  have hkey : (R * Cχ * (ρ + 2) * B + 3) / Ξ ≤ cδ / β * Ξ := by
    rw [div_le_iff₀ hΞ0]
    have k1 : R * Cχ * (ρ + 2) * B + 3 ≤ cδ * C' * B := by
      rw [hC', mul_div_cancel₀ _ hcδ.ne']
      nlinarith
    have k2 : C' * β * B ≤ Ξ ^ 2 := by
      have h1 : C' * β * B ≤ C' * B * B := by
        have := mul_le_mul_of_nonneg_left hB (mul_nonneg hC'0 hB0.le)
        nlinarith
      have h2 : C' * B * B ≤ B ^ 3 / K₀ := by
        rw [le_div_iff₀ hK₀0]
        have : K₀ * C' ≤ B := by nlinarith [mul_nonneg hK₀0.le (sq_nonneg M)]
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hB0.le hB0.le)
        nlinarith
      linarith
    have e : cδ / β * Ξ * Ξ = cδ * Ξ ^ 2 / β := by ring
    rw [e, le_div_iff₀ hβ0]
    have h3 := mul_le_mul_of_nonneg_left k2 hcδ.le
    have h4 := mul_le_mul_of_nonneg_right k1 hβ0.le
    nlinarith
  calc (R * Cχ * (ρ + 2) * B + 3) / Ξ ≤ cδ / β * Ξ := hkey
    _ ≤ δ * x := mul_le_mul hδβ hxΞ.le hΞ0.le hδ0.le
    _ ≤ δ * (1 + x) := by nlinarith
    _ ≤ δ * (1 + x) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow hδ0.le

end ThermoBlowup
