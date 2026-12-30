/-
# A pointwise observation upgrade with an arbitrarily small remainder
(Theorem `depthobsv4:upgrade` and Corollary `depthobsv4:kernel`)

Setting of Section `depthobsv4:section`: an integer `ρ ≥ 2`,
`Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z` (`lawRem`), `κ_ρ = (1 - 1/ρ)^ρ < 1/2`. For large `a`,
`P ≍_pol e^{a/2}`, `B = B(a)` dominates every fixed polynomial in `a`, `Δ → 0` and
`Δ log P → 0`. On a measurable set `𝒱`: `E = e^{w_f - d}`, `d ≥ 0`, `z = A - d ≥ -B`,
`|A| ≤ N₀(a)`, `e^{w_f/2} ≤ N₀(a)P`.

> **Theorem `depthobsv4:upgrade`.** For fixed `j, c₀ ≥ 0` put
> `ω_* = 1_𝒱 √E e^{Q_B(A-d)}(1+d)^j e^{c₀Δd}`. For every fixed `H > 0` there is a polynomial
> `N_H(a)` such that `ω_* ≤ N_H(a)√E + P^{-H}` on the whole half-line; consequently
> `‖ω_* u‖_X ≤ N_H(a)‖√E u‖_X + P^{-H}‖u‖_X`.

> **Corollary `depthobsv4:kernel`.** For a source kernel with ordinary fuel component `T_u(t)`,
> `∫|t|^q e^{ca|t|}‖ω_*T_u(t)‖dt ≤ N_H(a)∫|t|^q e^{ca|t|}‖√E T_u(t)‖dt + P^{-H}∫|t|^q e^{ca|t|}‖T_u(t)‖dt`.

The asymptotic hypotheses are explicit: `B` dominates polynomials
(`∀ K k, eventually K(1+a)^k ≤ B(a)`), `P` is polynomially comparable to `e^{a/2}` from both
sides, `Δ → 0`, `Δ log P → 0`, and `N₀(a) = K₀(1+a)^{m₀}`. The polynomial is explicit,
`N_H(a) = e²(1 + A_H C_L)^j (1+a)^j` with `A_H = (H+2)/ε`, `ε = (1/2 - κ_ρ)/4`. The proof is the
paper's: the scalar Lemma `depthobsv4:scalar` (`depthobs_scalar`) gives
`ω_* ≤ e M^j N₀(a) P e^{-εd}` on the deep set `d > A_H log P`, and on the shallow set
`Q_B(A - d) ≤ 2^ρ(A-d)²/B ≤ 1`. The norm form costs a factor `√2`, absorbed by applying the
pointwise bound with `H + 1`; the kernel corollary integrates the norm inequality against the
time weight.
-/
import ThermoBlowup.LawRemainder
import ThermoBlowup.GaussianReserve
import ThermoBlowup.StripGrowth

open Real Set Filter MeasureTheory Topology

namespace ThermoBlowup

/-! ### Asymptotic helpers -/

/-- `K(1+a)^s ≤ e^{a/2}` for all large `a`. -/
lemma exp_half_dominates (K s : ℝ) : ∀ᶠ a in atTop, K * (1 + a) ^ s ≤ exp (a / 2) := by
  obtain ⟨a₀, ha₀, h⟩ := exists_rpow_le_exp (K := K * 2 ^ s * exp (1 / 2)) (s := s) one_pos
  filter_upwards [eventually_ge_atTop (2 * a₀ - 1), eventually_ge_atTop (1 : ℝ)] with a ha ha1
  have hb : a₀ ≤ (1 + a) / 2 := by linarith
  have h1 := h _ hb
  have e1 : (1 + a) ^ s = 2 ^ s * ((1 + a) / 2) ^ s := by
    rw [← mul_rpow (by norm_num) (by linarith)]; congr 1; ring
  have e2 : exp (a / 2) = exp ((1 + a) / 2) * exp (-(1 / 2)) := by
    rw [← exp_add]; congr 1; ring
  rw [e1, e2]
  have he : 0 < exp (-(1 / 2 : ℝ)) := exp_pos _
  have he' : exp (1 / 2 : ℝ) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; norm_num
  have h2 := mul_le_mul_of_nonneg_right h1 he.le
  have e3 : K * 2 ^ s * exp (1 / 2) * ((1 + a) / 2) ^ s * exp (-(1 / 2)) =
      K * (2 ^ s * ((1 + a) / 2) ^ s) := by
    rw [show K * 2 ^ s * exp (1 / 2) * ((1 + a) / 2) ^ s * exp (-(1 / 2)) =
      K * (2 ^ s * ((1 + a) / 2) ^ s) * (exp (1 / 2) * exp (-(1 / 2))) by ring, he', mul_one]
  rw [e3, one_mul] at h2
  exact h2

/-- If `e^{a/2} ≤ K(1+a)^m P(a)` eventually, then `P` dominates every fixed polynomial. -/
lemma dominates_of_exp_le {P : ℝ → ℝ}
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, exp (a / 2) ≤ K * (1 + a) ^ m * P a) :
    ∀ K' k : ℝ, ∀ᶠ a in atTop, K' * (1 + a) ^ k ≤ P a := by
  obtain ⟨K, m, hK, hP⟩ := hPlow
  intro K' k
  filter_upwards [hP, exp_half_dominates (K' * K) (k + m), eventually_ge_atTop (0 : ℝ)]
    with a h1 h2 ha
  have hpos : 0 < K * (1 + a) ^ m := mul_pos hK (rpow_pos_of_pos (by linarith) _)
  have e : K' * K * (1 + a) ^ (k + m) = K' * (1 + a) ^ k * (K * (1 + a) ^ m) := by
    rw [rpow_add (by linarith)]; ring
  rw [e] at h2
  have h3 := h2.trans h1
  have h4 : K' * (1 + a) ^ k * (K * (1 + a) ^ m) ≤ P a * (K * (1 + a) ^ m) := by linarith
  exact le_of_mul_le_mul_right h4 hpos

/-- `(1+d)^j ≤ (1 + j/ε)^j e^{εd}` for `d ≥ 0`, `ε > 0`. -/
lemma one_add_pow_le_exp {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (j : ℕ) :
    (1 + d) ^ j ≤ (1 + j / ε) ^ j * exp (ε * d) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; rw [pow_zero, pow_zero, one_mul]; exact one_le_exp (by positivity)
  · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 1 + d ≤ (1 + j / ε) * exp (ε / j * d) := by
      have h2 := add_one_le_exp (ε / j * d)
      have h3 : 0 ≤ ε / j * d := by positivity
      have h4 : 1 + d ≤ (1 + j / ε) * (ε / j * d + 1) := by
        have e : (1 + j / ε) * (ε / j * d + 1) = 1 + d + j / ε + ε / j * d := by
          field_simp; ring
        rw [e]; have : 0 ≤ (j : ℝ) / ε := by positivity
        linarith
      calc 1 + d ≤ (1 + j / ε) * (ε / j * d + 1) := h4
        _ ≤ (1 + j / ε) * exp (ε / j * d) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (1 + d) ^ j ≤ ((1 + j / ε) * exp (ε / j * d)) ^ j :=
          pow_le_pow_left₀ (by linarith) h1 j
      _ = (1 + j / ε) ^ j * exp (ε * d) := by
          rw [mul_pow, ← exp_nat_mul]; congr 2; field_simp

/-! ### The pointwise upgrade -/

set_option maxHeartbeats 1000000 in
/-- **Theorem `depthobsv4:upgrade`, the pointwise form** (on `𝒱`; off `𝒱`, `ω_* = 0`). -/
theorem observation_upgrade {ρ : ℕ} (hρ : 2 ≤ ρ) (j : ℕ) {c₀ K₀ m₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hK₀ : 0 ≤ K₀) {B P Δ : ℝ → ℝ}
    (hB : ∀ K k : ℝ, ∀ᶠ a in atTop, K * (1 + a) ^ k ≤ B a)
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, exp (a / 2) ≤ K * (1 + a) ^ m * P a)
    (hPup : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, P a ≤ K * (1 + a) ^ m * exp (a / 2))
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hΔlog : Tendsto (fun a => Δ a * log (P a)) atTop (𝓝 0))
    {H : ℝ} (hH : 0 < H) :
    ∃ K m : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop, ∀ d A wf : ℝ, 0 ≤ d → -B a ≤ A - d →
      |A| ≤ K₀ * (1 + a) ^ m₀ → exp (wf / 2) ≤ K₀ * (1 + a) ^ m₀ * P a →
      √(exp (wf - d)) * exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * exp (c₀ * Δ a * d) ≤
        K * (1 + a) ^ m * √(exp (wf - d)) + P a ^ (-H) := by
  have hρ1 : 1 ≤ ρ := by omega
  have hκ : kappaRho ρ < 1 / 2 := (kappaRho_lt_exp hρ1).trans exp_neg_one_lt_half
  set ε := (1 / 2 - kappaRho ρ) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C₁, θ, hθ, hscalar⟩ := depthobs_scalar hρ hε0
  set M := 1 + (j : ℝ) / ε with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ (j : ℝ) / ε := by positivity
                         linarith
  set AH := (H + 2) / ε with hAH
  have hAH0 : 0 < AH := by positivity
  obtain ⟨KP, mP, hKP, hPup'⟩ := hPup
  set CL := |log KP| + |mP| + 1 with hCL
  have hCL0 : 0 < CL := by positivity
  set m' := max m₀ 1 with hm'
  refine ⟨exp 2 * (1 + AH * CL) ^ j, (j : ℝ), by positivity, ?_⟩
  have hPdom := dominates_of_exp_le hPlow
  have E4 : ∀ᶠ a in atTop, c₀ * |Δ a| ≤ ε := by
    have h : Tendsto (fun a => c₀ * |Δ a|) atTop (𝓝 (c₀ * |0|)) :=
      (hΔ.abs).const_mul c₀
    rw [abs_zero, mul_zero] at h
    exact h.eventually (ge_mem_nhds hε0)
  have E7 : ∀ᶠ a in atTop, log (P a) ≤ CL * (1 + a) := by
    filter_upwards [hPup', hPdom 1 0, eventually_ge_atTop (0 : ℝ)] with a h1 h2 ha
    simp only [rpow_zero, mul_one] at h2
    have hP0 : 0 < P a := by linarith
    have hl := log_le_log hP0 h1
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul hKP.ne' (by positivity), log_exp,
      log_rpow (by linarith)] at hl
    have hlog1 : log (1 + a) ≤ a := by have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + a)
                                       linarith
    have hlog0 : 0 ≤ log (1 + a) := log_nonneg (by linarith)
    have h3 : mP * log (1 + a) ≤ |mP| * a :=
      (mul_le_mul_of_nonneg_right (le_abs_self mP) hlog0).trans
        (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _))
    have t1 : log KP ≤ |log KP| * (1 + a) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    have t2 : |mP| * a ≤ |mP| * (1 + a) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [hCL]
    linarith
  have E9 : ∀ᶠ a in atTop, c₀ * AH * |Δ a * log (P a)| ≤ 1 := by
    have h : Tendsto (fun a => c₀ * AH * |Δ a * log (P a)|) atTop (𝓝 (c₀ * AH * |0|)) :=
      (hΔlog.abs).const_mul (c₀ * AH)
    rw [abs_zero, mul_zero] at h
    exact h.eventually (ge_mem_nhds one_pos)
  filter_upwards [hB 1 0, hB (K₀ / θ) m₀, hB (max C₁ 0 * K₀ ^ 2) (2 * m₀), E4,
    hPdom (exp 1 * M ^ j * K₀) m₀, hPdom 1 0, E7,
    hB (2 ^ ρ * (K₀ + AH * CL) ^ 2) (2 * m'), hB ((K₀ + AH * CL) / ρ) m', E9,
    eventually_ge_atTop (0 : ℝ)] with a h1 h2 h3 h4 h5 h6 h7 h8 h8' h9 ha0
  intro d A wf hd hz hA hw
  simp only [rpow_zero, mul_one] at h1 h6
  have ha1 : 1 ≤ 1 + a := by linarith
  have hB0 : 0 < B a := by linarith
  have hP0 : 0 < P a := by linarith
  have hlogP0 : 0 ≤ log (P a) := log_nonneg h6
  set N₀ := K₀ * (1 + a) ^ m₀ with hN₀
  have hN₀0 : 0 ≤ N₀ := by positivity
  set S := √(exp (wf - d)) with hS
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hSe : S = exp (wf / 2) * exp (-d / 2) := by
    rw [hS, sqrt_exp_eq, ← exp_add]; congr 1; ring
  have hNH0 : 0 ≤ exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) := by positivity
  have hPH : 0 < P a ^ (-H) := rpow_pos_of_pos hP0 _
  by_cases hdeep : AH * log (P a) < d
  · -- the deep set
    have hAθ : |A| ≤ θ * B a := by
      have : K₀ / θ * (1 + a) ^ m₀ = N₀ / θ := by rw [hN₀]; ring
      rw [this, div_le_iff₀ hθ] at h2
      linarith
    obtain ⟨-, hQ⟩ := hscalar (B a) A d hB0 hd hz hAθ
    have hCA : C₁ * A ^ 2 / B a ≤ 1 := by
      rw [div_le_one hB0]
      have hA2 : A ^ 2 ≤ N₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
      have e : max C₁ 0 * K₀ ^ 2 * (1 + a) ^ (2 * m₀) = max C₁ 0 * N₀ ^ 2 := by
        rw [hN₀, mul_pow, ← rpow_natCast ((1 + a) ^ m₀), ← rpow_mul (by linarith)]
        push_cast; ring_nf
      rw [e] at h3
      calc C₁ * A ^ 2 ≤ max C₁ 0 * A ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max C₁ 0 * N₀ ^ 2 := mul_le_mul_of_nonneg_left hA2 (le_max_right _ _)
        _ ≤ B a := h3
    have hQ' : lawRem ρ (B a) (A - d) ≤ (kappaRho ρ + ε) * d + 1 := by linarith
    have hpow : (1 + d) ^ j ≤ M ^ j * exp (ε * d) := one_add_pow_le_exp hε0 hd j
    have hΔd : c₀ * Δ a * d ≤ ε * d := by
      have : c₀ * Δ a ≤ ε := (mul_le_mul_of_nonneg_left (le_abs_self _) hc₀).trans h4
      exact mul_le_mul_of_nonneg_right this hd
    have hdecay : exp (-(ε * d)) ≤ P a ^ (-(H + 2)) := by
      rw [rpow_def_of_pos hP0]
      apply exp_le_exp.mpr
      have : ε * (AH * log (P a)) = (H + 2) * log (P a) := by rw [hAH]; field_simp
      have h1 : ε * (AH * log (P a)) ≤ ε * d := mul_le_mul_of_nonneg_left hdeep.le hε0.le
      linarith
    have hkey : S * exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * exp (c₀ * Δ a * d) ≤
        exp 1 * M ^ j * exp (wf / 2) * exp (-(ε * d)) := by
      have F1 : exp (lawRem ρ (B a) (A - d)) ≤ exp ((kappaRho ρ + ε) * d + 1) := exp_le_exp.mpr hQ'
      have F3 : exp (c₀ * Δ a * d) ≤ exp (ε * d) := exp_le_exp.mpr hΔd
      have hMj : 0 ≤ M ^ j * exp (ε * d) := by positivity
      have step : S * exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * exp (c₀ * Δ a * d) ≤
          S * exp ((kappaRho ρ + ε) * d + 1) * (M ^ j * exp (ε * d)) * exp (ε * d) := by
        apply mul_le_mul _ F3 (exp_pos _).le (by positivity)
        apply mul_le_mul _ hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left F1 hS0
      refine step.trans (le_of_eq ?_)
      rw [hSe]
      have e1 : exp (wf / 2) * exp (-d / 2) * exp ((kappaRho ρ + ε) * d + 1) * exp (ε * d) *
          exp (ε * d) = exp (wf / 2 + -d / 2 + ((kappaRho ρ + ε) * d + 1) + ε * d + ε * d) := by
        simp only [exp_add]
      have e2 : wf / 2 + -d / 2 + ((kappaRho ρ + ε) * d + 1) + ε * d + ε * d =
          1 + wf / 2 + -(ε * d) := by rw [hε]; ring
      calc exp (wf / 2) * exp (-d / 2) * exp ((kappaRho ρ + ε) * d + 1) * (M ^ j * exp (ε * d)) *
            exp (ε * d)
          = M ^ j * (exp (wf / 2) * exp (-d / 2) * exp ((kappaRho ρ + ε) * d + 1) *
              exp (ε * d) * exp (ε * d)) := by ring
        _ = M ^ j * exp (1 + wf / 2 + -(ε * d)) := by rw [e1, e2]
        _ = exp 1 * M ^ j * exp (wf / 2) * exp (-(ε * d)) := by
            rw [exp_add, exp_add]; ring
    calc S * exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * exp (c₀ * Δ a * d)
        ≤ exp 1 * M ^ j * exp (wf / 2) * exp (-(ε * d)) := hkey
      _ ≤ exp 1 * M ^ j * (N₀ * P a) * P a ^ (-(H + 2)) := by
          apply mul_le_mul _ hdecay (exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ = exp 1 * M ^ j * N₀ * (P a * P a ^ (-(H + 2))) := by ring
      _ = exp 1 * M ^ j * N₀ * P a ^ (-(H + 1)) := by
          rw [show -(H + 1) = 1 + -(H + 2) by ring, rpow_add hP0, rpow_one]
      _ ≤ P a * P a ^ (-(H + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hP0 _).le
          have : exp 1 * M ^ j * K₀ * (1 + a) ^ m₀ = exp 1 * M ^ j * N₀ := by rw [hN₀]; ring
          rw [this] at h5; exact h5
      _ = P a ^ (-H) := by rw [show -H = 1 + -(H + 1) by ring, rpow_add hP0, rpow_one]
      _ ≤ exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S + P a ^ (-H) := by
          have := mul_nonneg hNH0 hS0; linarith
  · -- the shallow set
    rw [not_lt] at hdeep
    have hpm : (1 + a) ^ m₀ ≤ (1 + a) ^ m' := rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
    have hp1 : 1 + a ≤ (1 + a) ^ m' := by
      calc 1 + a = (1 + a) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 + a) ^ m' := rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
    have hZ : |A - d| ≤ (K₀ + AH * CL) * (1 + a) ^ m' := by
      have t1 : |A - d| ≤ |A| + d := by
        calc |A - d| ≤ |A| + |d| := abs_sub _ _
          _ = |A| + d := by rw [abs_of_nonneg hd]
      have t2 : N₀ ≤ K₀ * (1 + a) ^ m' := mul_le_mul_of_nonneg_left hpm hK₀
      have t3 : d ≤ AH * CL * (1 + a) ^ m' := by
        calc d ≤ AH * log (P a) := hdeep
          _ ≤ AH * (CL * (1 + a)) := mul_le_mul_of_nonneg_left h7 hAH0.le
          _ ≤ AH * (CL * (1 + a) ^ m') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 hCL0.le) hAH0.le
          _ = AH * CL * (1 + a) ^ m' := by ring
      have t4 : (K₀ + AH * CL) * (1 + a) ^ m' = K₀ * (1 + a) ^ m' + AH * CL * (1 + a) ^ m' := by ring
      linarith
    have hZρ : |A - d| ≤ ρ * B a := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have : (K₀ + AH * CL) / ρ * (1 + a) ^ m' = (K₀ + AH * CL) * (1 + a) ^ m' / ρ := by ring
      rw [this, div_le_iff₀ hρ0] at h8'
      linarith
    have hQ1 : lawRem ρ (B a) (A - d) ≤ 1 := by
      refine (lawRem_le_sq hρ1 hB0 hZρ).trans ?_
      rw [div_le_one hB0]
      have hsq : (A - d) ^ 2 ≤ ((K₀ + AH * CL) * (1 + a) ^ m') ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
      have e : 2 ^ ρ * (K₀ + AH * CL) ^ 2 * (1 + a) ^ (2 * m') =
          2 ^ ρ * ((K₀ + AH * CL) * (1 + a) ^ m') ^ 2 := by
        rw [mul_pow, ← rpow_natCast ((1 + a) ^ m'), ← rpow_mul (by linarith)]
        push_cast; ring_nf
      rw [e] at h8
      calc 2 ^ ρ * (A - d) ^ 2 ≤ 2 ^ ρ * ((K₀ + AH * CL) * (1 + a) ^ m') ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ B a := h8
    have hpowd : (1 + d) ^ j ≤ (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) := by
      rw [rpow_natCast, ← mul_pow]
      apply pow_le_pow_left₀ (by linarith)
      have : d ≤ AH * CL * (1 + a) := by
        calc d ≤ AH * log (P a) := hdeep
          _ ≤ AH * (CL * (1 + a)) := mul_le_mul_of_nonneg_left h7 hAH0.le
          _ = AH * CL * (1 + a) := by ring
      have t5 : 1 + AH * CL * (1 + a) ≤ (1 + AH * CL) * (1 + a) := by
        have := mul_pos hAH0 hCL0
        nlinarith
      linarith
    have hΔd : c₀ * Δ a * d ≤ 1 := by
      have t1 : c₀ * Δ a * d ≤ c₀ * |Δ a| * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hc₀) hd
      have t2 : c₀ * |Δ a| * d ≤ c₀ * |Δ a| * (AH * log (P a)) :=
        mul_le_mul_of_nonneg_left hdeep (by positivity)
      have t3 : c₀ * |Δ a| * (AH * log (P a)) = c₀ * AH * |Δ a * log (P a)| := by
        rw [abs_mul, abs_of_nonneg hlogP0]; ring
      linarith
    calc S * exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * exp (c₀ * Δ a * d)
        ≤ S * exp 1 * ((1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ)) * exp 1 := by
          apply mul_le_mul _ (exp_le_exp.mpr hΔd) (exp_pos _).le (by positivity)
          apply mul_le_mul _ hpowd (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hQ1) hS0
      _ = exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; ring
      _ ≤ exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S + P a ^ (-H) := by linarith

/-! ### The norm form and the kernel corollary -/

/-- A pointwise multiplier bound `0 ≤ ω ≤ N√E + δ` gives
`‖ωu‖_X ≤ √2 N‖√E u‖_X + √2 δ‖u‖_X` (and `ωu ∈ X`). -/
theorem multiplier_norm_bound {a N δ : ℝ} {ω E u : ℝ → ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    (hω : Measurable ω) (hu : Measurable u) (hE0 : ∀ x, 0 ≤ E x)
    (hpt : ∀ x, 0 < x → 0 ≤ ω x ∧ ω x ≤ N * √(E x) + δ)
    (hIE : IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0))
    (hIu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (ω x * u x) ^ 2 * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (ω x * u x) ^ 2 * gw a x) ≤
        √2 * N * √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) +
          √2 * δ * √(∫ x in Ioi 0, u x ^ 2 * gw a x) := by
  have hbound : ∀ x, 0 < x → (ω x * u x) ^ 2 * gw a x ≤
      2 * N ^ 2 * (E x * u x ^ 2 * gw a x) + 2 * δ ^ 2 * (u x ^ 2 * gw a x) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hpt x hx
    have hg := (gw_pos a x).le
    have hsq : ω x ^ 2 ≤ 2 * N ^ 2 * E x + 2 * δ ^ 2 := by
      have h2 : ω x ^ 2 ≤ (N * √(E x) + δ) ^ 2 := pow_le_pow_left₀ h0 h1 2
      have h3 : (N * √(E x) + δ) ^ 2 ≤ 2 * (N * √(E x)) ^ 2 + 2 * δ ^ 2 := by
        nlinarith [sq_nonneg (N * √(E x) - δ)]
      rw [mul_pow, sq_sqrt (hE0 x)] at h3
      linarith
    calc (ω x * u x) ^ 2 * gw a x = ω x ^ 2 * (u x ^ 2 * gw a x) := by ring
      _ ≤ (2 * N ^ 2 * E x + 2 * δ ^ 2) * (u x ^ 2 * gw a x) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  have hdom : IntegrableOn (fun x => 2 * N ^ 2 * (E x * u x ^ 2 * gw a x) +
      2 * δ ^ 2 * (u x ^ 2 * gw a x)) (Ioi 0) :=
    (hIE.const_mul _).add (hIu.const_mul _)
  have hgm : Measurable (gw a) := (continuous_gw a).measurable
  have hfm : Measurable fun x => (ω x * u x) ^ 2 * gw a x := by fun_prop
  have hI : IntegrableOn (fun x => (ω x * u x) ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' hdom hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    exact hbound x hx
  refine ⟨hI, ?_⟩
  have hint := setIntegral_mono_on hI hdom measurableSet_Ioi hbound
  rw [integral_add (hIE.const_mul _) (hIu.const_mul _), integral_const_mul,
    integral_const_mul] at hint
  have hI0 : 0 ≤ ∫ x in Ioi 0, E x * u x ^ 2 * gw a x := setIntegral_nonneg measurableSet_Ioi
    fun x _ => mul_nonneg (mul_nonneg (hE0 x) (sq_nonneg _)) (gw_pos _ _).le
  have hJ0 : 0 ≤ ∫ x in Ioi 0, u x ^ 2 * gw a x := setIntegral_nonneg measurableSet_Ioi
    fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  calc √(∫ x in Ioi 0, (ω x * u x) ^ 2 * gw a x)
      ≤ √(2 * N ^ 2 * (∫ x in Ioi 0, E x * u x ^ 2 * gw a x) +
          2 * δ ^ 2 * ∫ x in Ioi 0, u x ^ 2 * gw a x) := sqrt_le_sqrt hint
    _ ≤ √(2 * N ^ 2 * ∫ x in Ioi 0, E x * u x ^ 2 * gw a x) +
          √(2 * δ ^ 2 * ∫ x in Ioi 0, u x ^ 2 * gw a x) :=
        sqrt_add_le_sqrt_add (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N ^ 2) hI0)
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2) hJ0)
    _ = √2 * N * √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) +
          √2 * δ * √(∫ x in Ioi 0, u x ^ 2 * gw a x) := by
        have e1 : √(2 * N ^ 2) = √2 * N := by
          rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq hN]
        have e2 : √(2 * δ ^ 2) = √2 * δ := by
          rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq hδ]
        rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * N ^ 2),
          sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2), e1, e2]

/-- **Theorem `depthobsv4:upgrade`, the norm form** `(depthobsv4:norm)`: with
`ω_* = 1_𝒱 √E e^{Q_B(A-d)}(1+d)^j e^{c₀Δd}`, for every fixed `H > 0` there is a polynomial
`N_H(a)` with `‖ω_*u‖_X ≤ N_H(a)‖√E u‖_X + P^{-H}‖u‖_X` for large `a`, for every `u` for which the
right side is finite (and then `ω_*u ∈ X`). -/
theorem observation_upgrade_norm {ρ : ℕ} (hρ : 2 ≤ ρ) (j : ℕ) {c₀ K₀ m₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hK₀ : 0 ≤ K₀) {B P Δ : ℝ → ℝ}
    (hB : ∀ K k : ℝ, ∀ᶠ a in atTop, K * (1 + a) ^ k ≤ B a)
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, exp (a / 2) ≤ K * (1 + a) ^ m * P a)
    (hPup : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, P a ≤ K * (1 + a) ^ m * exp (a / 2))
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hΔlog : Tendsto (fun a => Δ a * log (P a)) atTop (𝓝 0))
    {H : ℝ} (hH : 0 < H) :
    ∃ K m : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop, ∀ {V : Set ℝ} {d A wf u E ω : ℝ → ℝ},
      (∀ x ∈ V, 0 ≤ d x ∧ -B a ≤ A x - d x ∧ |A x| ≤ K₀ * (1 + a) ^ m₀ ∧
        exp (wf x / 2) ≤ K₀ * (1 + a) ^ m₀ * P a) →
      (∀ x, 0 ≤ E x) → (∀ x ∈ V, E x = exp (wf x - d x)) →
      (∀ x, ω x = V.indicator (fun x => √(E x) * exp (lawRem ρ (B a) (A x - d x)) *
        (1 + d x) ^ j * exp (c₀ * Δ a * d x)) x) →
      Measurable ω → Measurable u →
      IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (ω x * u x) ^ 2 * gw a x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (ω x * u x) ^ 2 * gw a x) ≤
          K * (1 + a) ^ m * √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) +
            P a ^ (-H) * √(∫ x in Ioi 0, u x ^ 2 * gw a x) := by
  obtain ⟨K, m, hK, hev⟩ := observation_upgrade (m₀ := m₀) hρ j hc₀ hK₀ hB hPlow hPup hΔ hΔlog
    (H := H + 1) (by linarith)
  refine ⟨√2 * K, m, by positivity, ?_⟩
  filter_upwards [hev, dominates_of_exp_le hPlow √2 0, eventually_ge_atTop (0 : ℝ)]
    with a hpt hP2 ha0
  intro V d A wf u E ω hV hE0 hEV hω hωm hum hIE hIu
  simp only [rpow_zero, mul_one] at hP2
  have hP0 : 0 < P a := lt_of_lt_of_le (by positivity) hP2
  have hN0 : 0 ≤ K * (1 + a) ^ m := mul_nonneg hK (rpow_nonneg (by linarith) _)
  have hδ0 : 0 ≤ P a ^ (-(H + 1)) := (rpow_pos_of_pos hP0 _).le
  have hmult : ∀ x, 0 < x → 0 ≤ ω x ∧ ω x ≤ K * (1 + a) ^ m * √(E x) + P a ^ (-(H + 1)) := by
    intro x _
    rw [hω x]
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      obtain ⟨h1, h2, h3, h4⟩ := hV x hx
      have hb := hpt (d x) (A x) (wf x) h1 h2 h3 h4
      rw [← hEV x hx] at hb
      refine ⟨by positivity, hb⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, by positivity⟩
  obtain ⟨hI, hbound⟩ := multiplier_norm_bound hN0 hδ0 hωm hum hE0 hmult hIE hIu
  refine ⟨hI, hbound.trans ?_⟩
  have hsJ := sqrt_nonneg (∫ x in Ioi 0, u x ^ 2 * gw a x)
  have hsI := sqrt_nonneg (∫ x in Ioi 0, E x * u x ^ 2 * gw a x)
  have hkey : √2 * P a ^ (-(H + 1)) ≤ P a ^ (-H) := by
    have e : P a ^ (-H) = P a * P a ^ (-(H + 1)) := by
      rw [show -H = 1 + -(H + 1) by ring, rpow_add hP0, rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right hP2 hδ0
  have h1 : √2 * (K * (1 + a) ^ m) * √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) =
      √2 * K * (1 + a) ^ m * √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) := by ring
  have h2 := mul_le_mul_of_nonneg_right hkey hsJ
  linarith

/-- **Corollary `depthobsv4:kernel`.** A pointwise-in-time bound
`‖ω_*T_u(t)‖ ≤ N‖√E T_u(t)‖ + δ‖T_u(t)‖` integrates against any nonnegative time weight
(`|t|^q e^{ca|t|}`) whenever the two right-hand moments are finite. -/
theorem kernel_moment_transfer {N δ : ℝ} {W Kω KE Ku : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (hKω : Measurable Kω) (hKω0 : ∀ t, 0 ≤ Kω t) (hW' : Measurable W)
    (hpt : ∀ t, Kω t ≤ N * KE t + δ * Ku t)
    (hIE : Integrable fun t => W t * KE t) (hIu : Integrable fun t => W t * Ku t) :
    Integrable (fun t => W t * Kω t) ∧
      ∫ t, W t * Kω t ≤ N * (∫ t, W t * KE t) + δ * ∫ t, W t * Ku t := by
  have hb : ∀ t, W t * Kω t ≤ N * (W t * KE t) + δ * (W t * Ku t) := fun t => by
    have := mul_le_mul_of_nonneg_left (hpt t) (hW t)
    linarith
  have hdom : Integrable fun t => N * (W t * KE t) + δ * (W t * Ku t) :=
    (hIE.const_mul N).add (hIu.const_mul δ)
  have hI : Integrable fun t => W t * Kω t := by
    refine Integrable.mono' hdom (hW'.mul hKω).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW t) (hKω0 t))]
    exact hb t
  refine ⟨hI, ?_⟩
  have := integral_mono hI hdom hb
  rwa [integral_add (hIE.const_mul N) (hIu.const_mul δ), integral_const_mul,
    integral_const_mul] at this

end ThermoBlowup
