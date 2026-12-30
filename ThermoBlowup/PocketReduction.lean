/-
Copyright (c) 2026. All rights reserved.

# The endpoint quotient near `x = 1` (`pocketv4:reduction`)

The Riccati equations give `|V₁'| + |V_ν'| + |U'| ≤ Ca²` near the endpoint; with the endpoint
estimates `(pocketv4:endpoints)` the quotient `Q = (V_ν - V₁)/(V₁ - U)` has `|Q'| ≤ Ca`, so
`|Q(x) - c_out(2ab)| ≤ Ca|x - 1|` for `|x - 1| ≤ a⁻²`: the cut `x_c` may be replaced by `1` with
error `CaZ/P` (`pocket_reduction_lipschitz`).
-/
import ThermoBlowup.PocketEndpoints

open Real Set Filter Topology Metric Complex

namespace ThermoBlowup

/-- The endpoint quotient `Q(x) = (V_ν(x) - V₁(x))/(V₁(x) - U(x))`. -/
noncomputable def pocketQ (a ν μ : ℝ) (b : ℂ) (x : ℝ) : ℂ :=
  (serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x -
      serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x) /
    (serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
      recUlow 1 a x (2 * a * b - a))

lemma pocketQ_one (a ν μ : ℝ) (b : ℂ) : pocketQ a ν μ b 1 = cOut a ν μ (2 * a * b) := by
  unfold pocketQ cOut
  rw [recU1_eq_recUlow]

/-- The quotient-rule bound: `|N| ≤ 6a`, `|N'|, |D'| ≤ 80a²`, `|D| ≥ a/24` give
`|(N'D - ND')/D²| ≤ 2400000a`. -/
lemma quot_deriv_norm {N N' D D' : ℂ} {a : ℝ} (ha : 1 ≤ a) (hN : ‖N‖ ≤ 6 * a)
    (hN' : ‖N'‖ ≤ 80 * a ^ 2) (hD : a / 24 ≤ ‖D‖) (hD' : ‖D'‖ ≤ 80 * a ^ 2) :
    ‖(N' * D - N * D') / D ^ 2‖ ≤ 2400000 * a := by
  have ha0 : 0 < a := by linarith
  have hDp : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  have t1 : ‖N' * D - N * D'‖ ≤ ‖N'‖ * ‖D‖ + ‖N‖ * ‖D'‖ := by
    calc ‖N' * D - N * D'‖ ≤ ‖N' * D‖ + ‖N * D'‖ := norm_sub_le _ _
      _ = ‖N'‖ * ‖D‖ + ‖N‖ * ‖D'‖ := by rw [norm_mul, norm_mul]
  have t2 : ‖N'‖ * ‖D‖ ≤ 80 * a ^ 2 * ‖D‖ := mul_le_mul_of_nonneg_right hN' hDp.le
  have t3 : ‖N‖ * ‖D'‖ ≤ 6 * a * (80 * a ^ 2) :=
    mul_le_mul hN hD' (norm_nonneg _) (by positivity)
  have t4 : a / 24 * ‖D‖ ≤ ‖D‖ * ‖D‖ := mul_le_mul_of_nonneg_right hD hDp.le
  have t5 : a / 24 * (a / 24) ≤ a / 24 * ‖D‖ := mul_le_mul_of_nonneg_left hD (by positivity)
  have t6 : 2400000 * a * (a / 24 * ‖D‖) ≤ 2400000 * a * (‖D‖ * ‖D‖) :=
    mul_le_mul_of_nonneg_left t4 (by positivity)
  have t7 : 2400000 * a * (a / 24 * (a / 24)) ≤ 2400000 * a * (a / 24 * ‖D‖) :=
    mul_le_mul_of_nonneg_left t5 (by positivity)
  have e : ‖D‖ ^ 2 = ‖D‖ * ‖D‖ := by ring
  rw [e]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Theorem `pocketv4:reduction`, the replacement of the cut by `1`**: for `a ≥ A`, shifts
`0 ≤ μ ≤ 4/ℰ_a`, `b` in the annulus `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` and `|x - 1| ≤ a⁻²`,
`|Q(x) - c_out(2ab)| ≤ Ca|x - 1|` (`C = 2400000`), where `Q = (V_ν - V₁)/(V₁ - U)` at `x`; with
`|x_c - 1| ≤ Z/P` this is the error `CaZ/P`. -/
theorem pocket_reduction_lipschitz {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ}
    (hN₀ : 4 ≤ N₀) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ x : ℝ, |x - 1| ≤ 1 / a ^ 2 →
      ‖pocketQ a ν μ b x - cOut a ν μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1| := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨A, hA⟩ := pocket_endpoints hν1 hν2 hN₀
  refine ⟨max A 3200, ?_⟩
  intro a ha μ hμ0 hμE b hb1 hb2 x hx
  have haA : A ≤ a := le_trans (le_max_left _ _) ha
  have ha3200 : 3200 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  set S : Set ℝ := Icc (1 - 1 / a ^ 2) (1 + 1 / a ^ 2) with hS
  have hmem : ∀ y ∈ S, |y - 1| ≤ 1 / a ^ 2 := by
    intro y hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hx1 : 1 / a ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hSlo : ∀ y ∈ S, 99 / 100 ≤ y := fun y hy => by linarith [hy.1]
  have hShi : ∀ y ∈ S, y ≤ 101 / 100 := fun y hy => by linarith [hy.2]
  -- `|b|` and `λ`
  obtain ⟨hbs, -⟩ := hA a haA μ hμ0 hμE b hb1 hb2 1 (by rw [sub_self, abs_zero]; positivity)
  set lam : ℂ := 2 * a * b - a with hlam
  have hlamn : ‖lam‖ ≤ 2 * a := by
    calc ‖lam‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
      _ = 2 * a * ‖b‖ + a := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
      _ ≤ 2 * a := by nlinarith [norm_nonneg b]
  have hμb : μ ≤ 1 := by
    have k : μ * kumG (a / 2) ≤ ‖b‖ * kumG (a / 2) := by linarith
    have := le_of_mul_le_mul_right k hEp
    linarith
  have hlamμ : ‖lam - μ‖ ≤ 3 * a := by
    have : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    calc ‖lam - μ‖ ≤ ‖lam‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * a := by rw [this]; linarith
  -- the recessive solution
  obtain ⟨gm, gm1, gm2, hm, hm1, hode, hmnz, hUeq⟩ :=
    recUlow_eq_fixed (a := a) (lam := lam) (by linarith) (by nlinarith)
  -- the three logarithmic derivatives and their derivatives
  set V₁ : ℝ → ℂ := fun y => serSol1 1 a 0 lam y / serSol 1 a 0 lam y with hV₁
  set Vν : ℝ → ℂ := fun y => serSol1 ν a 0 (lam - μ) y / serSol ν a 0 (lam - μ) y with hVν
  set U : ℝ → ℂ := fun y => recUlow 1 a y lam with hU
  have hQ : ∀ y, pocketQ a ν μ b y = (Vν y - V₁ y) / (V₁ y - U y) := fun y => rfl
  have hderiv : ∀ y ∈ S, HasDerivAt (pocketQ a ν μ b)
      ((((((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2) -
          ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2)) * (V₁ y - U y) -
        (Vν y - V₁ y) * (((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2) -
          ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2))) / (V₁ y - U y) ^ 2) y ∧
      ‖Vν y - V₁ y‖ ≤ 6 * a ∧ a / 24 ≤ ‖V₁ y - U y‖ ∧
      ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2 -
        ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2)‖ ≤ 80 * a ^ 2 ∧
      ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2 -
        ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2)‖ ≤ 80 * a ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hSlo y hy]
    obtain ⟨-, hg1, hgν, -, hV1b, hVνb, hUb, hDb, -⟩ :=
      hA a haA μ hμ0 hμE b hb1 hb2 y (hmem y hy)
    -- derivatives
    have dV₁ : HasDerivAt V₁ ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2) y :=
      logDeriv_riccati one_ne_zero (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) lam y)
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) lam y)
        (serSol_ode one_pos a (p := 0) (by norm_num) lam y) hg1
    have dVν : HasDerivAt Vν (((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2) y :=
      logDeriv_riccati hν0.ne' (serSol_hasDerivAt hν0 a (p := 0) (by norm_num) (lam - μ) y)
        (serSol1_hasDerivAt hν0 a (p := 0) (by norm_num) (lam - μ) y)
        (serSol_ode hν0 a (p := 0) (by norm_num) (lam - μ) y) hgν
    have dU : HasDerivAt U ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2) y := by
      have hloc : (fun t => gm1 t / gm t) =ᶠ[𝓝 y] U := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) / 2 < y by linarith [hSlo y hy])] with t ht
        exact (hUeq t (le_of_lt ht)).symm
      have hUy : U y = gm1 y / gm y := hUeq y (by linarith [hSlo y hy])
      have h := logDeriv_riccati one_ne_zero (hm y) (hm1 y) (hode y (by linarith [hSlo y hy]))
        (hmnz y)
      rw [← hUy] at h
      exact h.congr_of_eventuallyEq hloc.symm
    have hD0 : V₁ y - U y ≠ 0 := by
      intro h; rw [h, norm_zero] at hDb; linarith
    refine ⟨((dVν.sub dV₁).div (dV₁.sub dU) hD0), ?_, hDb, ?_, ?_⟩
    · calc ‖Vν y - V₁ y‖ ≤ ‖Vν y‖ + ‖V₁ y‖ := norm_sub_le _ _
        _ ≤ 6 + 16 * (1 + a / N₀) := add_le_add hVνb hV1b
        _ ≤ 6 * a := by
            have : a / N₀ ≤ a / 4 := div_le_div_of_nonneg_left ha0.le (by norm_num) hN₀
            linarith
    · -- `|V_ν' - V₁'| ≤ 64a²`
      have hV1n : ‖V₁ y‖ ≤ 5 * a := by
        have : a / N₀ ≤ a / 4 := div_le_div_of_nonneg_left ha0.le (by norm_num) hN₀
        linarith
      have hay : ‖((a * y : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [hShi y hy]
      have k1 : ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ ≤ 40 * a ^ 2 := by
        have e : ((1 : ℝ) : ℂ) = 1 := by simp
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * V₁ y - V₁ y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖V₁ y‖ + ‖V₁ y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (5 * a) + (5 * a) ^ 2 := by
              gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      have k2 : ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ ≤ 40 * a ^ 2 := by
        have hνc : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        calc ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ ≤
            (‖lam - μ‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖Vν y‖) / ν + ‖Vν y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow, norm_div, hνc]
              refine add_le_add (div_le_div_of_nonneg_right ?_ hν0.le) le_rfl
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul]
          _ ≤ (3 * a + 2 * a * 6) / ν + 6 ^ 2 := by gcongr
          _ ≤ 2 * (15 * a) + 36 := by
              have : (3 * a + 2 * a * 6) / ν ≤ 2 * (15 * a) := by
                rw [div_le_iff₀ hν0]; nlinarith
              linarith
          _ ≤ 40 * a ^ 2 := by nlinarith
      calc _ ≤ ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ +
          ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ := norm_sub_le _ _
        _ ≤ 40 * a ^ 2 + 40 * a ^ 2 := add_le_add k2 k1
        _ = 80 * a ^ 2 := by ring
    · -- `|V₁' - U'| ≤ 64a²`
      have hV1n : ‖V₁ y‖ ≤ 5 * a := by
        have : a / N₀ ≤ a / 4 := div_le_div_of_nonneg_left ha0.le (by norm_num) hN₀
        linarith
      have hay : ‖((a * y : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [hShi y hy]
      have hUn : ‖U y‖ ≤ 3 * a := by
        have k : ‖U y‖ ≤ ‖U y + ((a * y : ℝ) : ℂ)‖ + ‖((a * y : ℝ) : ℂ)‖ := by
          have := norm_sub_le (U y + ((a * y : ℝ) : ℂ)) ((a * y : ℝ) : ℂ)
          simpa using this
        have k2 : 6 * ‖b‖ / y ≤ 1 := by
          rw [div_le_one hy0]; linarith [hSlo y hy]
        linarith
      have e : ((1 : ℝ) : ℂ) = 1 := by simp
      have k1 : ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ ≤ 40 * a ^ 2 := by
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * V₁ y - V₁ y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖V₁ y‖ + ‖V₁ y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (5 * a) + (5 * a) ^ 2 := by gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      have k2 : ‖(lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2‖ ≤ 40 * a ^ 2 := by
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * U y - U y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖U y‖ + ‖U y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (3 * a) + (3 * a) ^ 2 := by gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      calc _ ≤ ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ +
          ‖(lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2‖ := norm_sub_le _ _
        _ ≤ 40 * a ^ 2 + 40 * a ^ 2 := add_le_add k1 k2
        _ = 80 * a ^ 2 := by ring
  -- the mean value inequality
  have hconv : Convex ℝ S := convex_Icc _ _
  have h1S : (1 : ℝ) ∈ S := ⟨by linarith [show 0 ≤ 1 / a ^ 2 by positivity],
    by linarith [show 0 ≤ 1 / a ^ 2 by positivity]⟩
  have hxS : x ∈ S := by
    rw [abs_le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := pocketQ a ν μ b) (C := 2400000 * a)
    (fun y hy => (hderiv y hy).1.hasDerivWithinAt)
    (fun y hy => by
      obtain ⟨-, hN, hD, hN', hD'⟩ := hderiv y hy
      exact quot_deriv_norm ha1 hN hN' hD hD') hconv h1S hxS
  rw [pocketQ_one] at hmvt
  rwa [Real.norm_eq_abs] at hmvt

end ThermoBlowup
