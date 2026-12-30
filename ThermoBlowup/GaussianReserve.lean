/-
# A polynomial-depth multiplier and a Gaussian reserve
(Lemma `reactbridgev5:reserve` and Corollary `reactbridgev5:physical`)

Here `X_b = L²(e^{-a_b x²/2} dx)` and `X̃_b = L²(e^{-a_b x²/4} dx)` on `(0, ∞)`; in terms of the
weight `gw a x = e^{-ax²/2}` these are `L²(gw a_b)` and `L²(gw (a_b/2))`.

> **Lemma `reactbridgev5:reserve`.** For `0 ≤ x ≤ 1` let `d_b(x)` be the positive free depth of
> Lemma `mixedreactv4:thermal`, and put `d_b(x) = 0` for `x > 1`. For every fixed `H > 0`,
> `(1+d_b)√E_b ≤ N_H(a_b)√E_b + P(b)^{-H}`. For a sufficiently large pair with `|a_s-a_t| ≤ 1`,
> `‖√E_t u‖_{X_s} ≤ N_H(a_s)‖√E_t u‖_{X_t} + P_t^{-H}‖u‖_{X̃_t}`. Also `‖u‖_{X_s} ≤ ‖u‖_{X̃_t}` for
> all sufficiently large profiles.

> **Corollary `reactbridgev5:physical`.** Suppose `|W(x)| ≤ A₀P_t^{B₀}(1+x)^m` and
> `sup_{I_{K,t}}|W_v| + ‖√E_t W_u‖_{X_t} ≤ A₁`. Then `𝔷_{H,K,t}(W) ≤ A₁ + C_m A₀ P_t^{B₀-H}`. In
> particular, if `A₁ ≤ N(a_t)Δ_t`, `A₀ ≤ N(a_t)` and `Δ_t ≍_pol P_t^{1-p}`, then any fixed
> `H > B₀ + p` gives `𝔷_{H,K,t}(W) ≤ N(a_t)Δ_t`.

The inputs from the thermal shape (Lemma `mixedreactv4:thermal`) enter as hypotheses: the cold
shape `E_b ≤ C P² e^{-d_b}` on `[0, 1]` and the hot shape `E_t ≤ C P_t²(1+x)^{-2}` for `x ≥ 1`.
The scale relation `P ≍ √a e^{a/2}` enters through `P ≤ c₂√a e^{a/2}` (and `P_t ≥ c₁e^{a_t/2}`
where a polynomial must be absorbed). The polynomials and thresholds are explicit:
`N_H(a) = 1 + 4(H+2)(a + |log c₂|)` and `P₀ = max(1, 4√C)` in the multiplier; the reserve radius is
`R₀ = √(8(H+2))` (`R₀² ≥ 8(H+2)` as in the proof) and `N_H = e^{R₀²/4}` in the transfer.
-/
import ThermoBlowup.GaussianTransfer

open Real Set Filter MeasureTheory

namespace ThermoBlowup

/-! ### The polynomial-depth multiplier -/

/-- **Lemma `reactbridgev5:reserve`, the depth multiplier.** If `E ≤ C P² e^{-d}` on `[0, 1]`,
`d = 0` beyond `x = 1`, and `P ≤ c₂√a e^{a/2}`, then for `P ≥ max(1, 4√C)`
`(1+d)√E ≤ N_H(a)√E + P^{-H}` with `N_H(a) = 1 + 4(H+2)(a + |log c₂|)`. -/
theorem depth_multiplier {C H c₂ : ℝ} (hC : 0 ≤ C) (hH : 0 < H) (hc₂ : 0 < c₂) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ {a P : ℝ} {d E : ℝ → ℝ}, 0 < a → P₀ ≤ P →
      P ≤ c₂ * √a * exp (a / 2) →
      (∀ x, 0 ≤ x → x ≤ 1 → E x ≤ C * P ^ 2 * exp (-d x)) → (∀ x, 1 < x → d x = 0) →
      ∀ x, 0 ≤ x →
        (1 + d x) * √(E x) ≤ (1 + 4 * (H + 2) * (a + |log c₂|)) * √(E x) + P ^ (-H) := by
  refine ⟨max 1 (4 * √C), le_max_left _ _, ?_⟩
  intro a P d E ha hP hscale hE hd x hx
  have hP1 : 1 ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := by linarith
  have hPC : 4 * √C ≤ P := (le_max_right _ _).trans hP
  set A := 4 * (H + 2) with hA
  have hA0 : 0 < A := by positivity
  have hlogP0 : 0 ≤ log P := log_nonneg hP1
  have hlogP : log P ≤ a + |log c₂| := by
    have h1 : log P ≤ log (c₂ * √a * exp (a / 2)) := log_le_log hP0 hscale
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul hc₂.ne' (sqrt_pos.mpr ha).ne',
      log_exp, log_sqrt ha.le] at h1
    have h2 := log_le_sub_one_of_pos ha
    have h3 := le_abs_self (log c₂)
    linarith
  set s := √(E x) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hN : 1 + A * log P ≤ 1 + A * (a + |log c₂|) := by nlinarith
  have hPH : 0 < P ^ (-H) := rpow_pos_of_pos hP0 _
  by_cases hcase : d x ≤ A * log P
  · calc (1 + d x) * s ≤ (1 + A * log P) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
      _ ≤ (1 + A * (a + |log c₂|)) * s := mul_le_mul_of_nonneg_right hN hs0
      _ ≤ _ := by linarith
  · rw [not_le] at hcase
    have hx1 : x ≤ 1 := by
      by_contra h
      rw [not_le] at h
      rw [hd x h] at hcase
      nlinarith
    have hdpos : 0 < d x := lt_of_le_of_lt (mul_nonneg hA0.le hlogP0) hcase
    have hsb : s ≤ √C * P * exp (-d x / 2) := by
      have h1 : E x ≤ C * P ^ 2 * exp (-d x) := hE x hx hx1
      have h2 : exp (-d x) = exp (-d x / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
      calc s ≤ √(C * P ^ 2 * exp (-d x)) := sqrt_le_sqrt h1
        _ = √C * P * exp (-d x / 2) := by
            rw [sqrt_mul (by positivity), sqrt_mul hC, sqrt_sq hP0.le, h2,
              sqrt_sq (exp_pos _).le]
    have h14 : 1 + d x ≤ 4 * exp (d x / 4) := by
      have := add_one_le_exp (d x / 4)
      linarith
    have hexp1 : exp (-d x / 2) * exp (d x / 4) = exp (-d x / 4) := by
      rw [← exp_add]; ring_nf
    have hexp2 : exp (-d x / 4) ≤ P ^ (-(H + 2)) := by
      rw [rpow_def_of_pos hP0]
      apply exp_le_exp.mpr
      nlinarith
    have hPP1 : P * P ^ (-(H + 2)) = P ^ (-(H + 1)) := by
      rw [show -(H + 1) = 1 + -(H + 2) by ring, rpow_add hP0, rpow_one]
    have hPP2 : P * P ^ (-(H + 1)) = P ^ (-H) := by
      rw [show -H = 1 + -(H + 1) by ring, rpow_add hP0, rpow_one]
    have hsC : 0 ≤ √C * P * exp (-d x / 2) := by positivity
    have hP2 : 0 ≤ P ^ (-(H + 1)) := (rpow_pos_of_pos hP0 _).le
    have hmain : (1 + d x) * s ≤ P ^ (-H) := by
      calc (1 + d x) * s ≤ (1 + d x) * (√C * P * exp (-d x / 2)) :=
            mul_le_mul_of_nonneg_left hsb (by linarith)
        _ ≤ 4 * exp (d x / 4) * (√C * P * exp (-d x / 2)) :=
            mul_le_mul_of_nonneg_right h14 hsC
        _ = 4 * √C * P * (exp (-d x / 2) * exp (d x / 4)) := by ring
        _ = 4 * √C * P * exp (-d x / 4) := by rw [hexp1]
        _ ≤ 4 * √C * P * P ^ (-(H + 2)) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = 4 * √C * (P * P ^ (-(H + 2))) := by ring
        _ = 4 * √C * P ^ (-(H + 1)) := by rw [hPP1]
        _ ≤ P * P ^ (-(H + 1)) := mul_le_mul_of_nonneg_right hPC hP2
        _ = P ^ (-H) := hPP2
    have : 0 ≤ (1 + A * (a + |log c₂|)) * s := by
      have : 0 ≤ a + |log c₂| := by have := abs_nonneg (log c₂); linarith
      positivity
    linarith

/-! ### The Gaussian reserve -/

/-- `(1+x)^r e^{-bx²/2}` is integrable on `(0, ∞)` for `r ≥ 0`, `b > 0`. -/
lemma integrableOn_poly_gw' {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ r * gw b x) (Ioi 0) := by
  have hb2 : 0 < b / 2 := by positivity
  have h1 : Integrable (fun x : ℝ => exp (-(b / 2) * x ^ 2)) := integrable_exp_neg_mul_sq hb2
  have h2 : Integrable (fun x : ℝ => x ^ r * exp (-(b / 2) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hb2 (by linarith)
  have hsum : Integrable (fun x : ℝ => 2 ^ r * (exp (-(b / 2) * x ^ 2) +
      x ^ r * exp (-(b / 2) * x ^ 2))) := (h1.add h2).const_mul (2 ^ r)
  have hgm : Measurable (gw b) := (continuous_gw b).measurable
  refine Integrable.mono' hsum.integrableOn (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have hgb : gw b x = exp (-(b / 2) * x ^ 2) := by unfold gw; congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (gw_pos b x).le), hgb]
  have he := exp_pos (-(b / 2) * x ^ 2)
  have key : (1 + x) ^ r ≤ 2 ^ r * (1 + x ^ r) := by
    have hxr : 0 ≤ x ^ r := rpow_nonneg hx0.le r
    have h2r : 0 ≤ (2 : ℝ) ^ r := rpow_nonneg (by norm_num) r
    rcases le_total x 1 with h | h
    · calc (1 + x) ^ r ≤ 2 ^ r := rpow_le_rpow (by linarith) (by linarith) hr
        _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith
    · calc (1 + x) ^ r ≤ (2 * x) ^ r := rpow_le_rpow (by linarith) (by linarith) hr
        _ = 2 ^ r * x ^ r := mul_rpow (by norm_num) hx0.le
        _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith
  calc (1 + x) ^ r * exp (-(b / 2) * x ^ 2)
      ≤ 2 ^ r * (1 + x ^ r) * exp (-(b / 2) * x ^ 2) := mul_le_mul_of_nonneg_right key he.le
    _ = 2 ^ r * (exp (-(b / 2) * x ^ 2) + x ^ r * exp (-(b / 2) * x ^ 2)) := by ring

/-- On `[R₀, ∞)`: `m_s ≤ e^{-a_t R₀²/8} m̃_t` when `a_s ≥ a_t - 1` and `a_t ≥ 4`; this is the
paper's `(m_s/m̃_t)^{1/2} ≤ e^{-a_t x²/16}`, squared. -/
lemma gw_reserve_le {as at' x R₀ : ℝ} (has : at' - 1 ≤ as) (hat : 4 ≤ at') (hR₀ : 0 ≤ R₀)
    (hx : R₀ ≤ x) : gw as x ≤ exp (-(at' * R₀ ^ 2) / 8) * gw (at' / 2) x := by
  unfold gw
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hx2 : R₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR₀ hx 2
  have h2 : 0 ≤ (as - 3 * at' / 4) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h3 : 0 ≤ at' * (x ^ 2 - R₀ ^ 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A fixed polynomial is eventually below `c e^a`. -/
lemma exists_rpow_le_exp {K s c : ℝ} (hc : 0 < c) :
    ∃ a₀, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → K * a ^ s ≤ c * exp a := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos
  set D := |K| + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos hc hD0)))
  refine ⟨max N 1, le_max_right _ _, fun a ha => ?_⟩
  have haN : N ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_right _ _).trans ha
  have h1 := hN a haN
  have hexp : a ^ s < c / D * exp a := by
    have := mul_lt_mul_of_pos_right h1 (exp_pos a)
    rwa [mul_assoc, ← exp_add, show -1 * a + a = 0 by ring, exp_zero, mul_one] at this
  have has : 0 ≤ a ^ s := rpow_nonneg (by linarith) s
  calc K * a ^ s ≤ |K| * a ^ s := mul_le_mul_of_nonneg_right (le_abs_self _) has
    _ ≤ D * a ^ s := mul_le_mul_of_nonneg_right (by linarith) has
    _ ≤ D * (c / D * exp a) := mul_le_mul_of_nonneg_left hexp.le hD0.le
    _ = c * exp a := by field_simp

/-- `√(p + q) ≤ √p + √q`. -/
lemma sqrt_add_le_sqrt_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : √(p + q) ≤ √p + √q := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_sqrt hp, sq_sqrt hq, mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]

/-- The reserve radius `R₀ = √(8(H+2))`. -/
noncomputable def reserveRadius (H : ℝ) : ℝ := √(8 * (H + 2))

lemma reserveRadius_sq {H : ℝ} (hH : 0 < H) : reserveRadius H ^ 2 = 8 * (H + 2) := by
  unfold reserveRadius; rw [sq_sqrt (by linarith)]

lemma two_le_reserveRadius {H : ℝ} (hH : 0 < H) : 2 ≤ reserveRadius H := by
  unfold reserveRadius
  calc (2 : ℝ) = √(2 ^ 2) := (sqrt_sq (by norm_num)).symm
    _ ≤ √(8 * (H + 2)) := sqrt_le_sqrt (by nlinarith)

/-- The tail constant: `C P_t² e^{-a_t R₀²/8} ≤ P_t^{-2H}` for large `a_t`. -/
lemma reserve_tail_const {H C c₁ c₂ : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∃ a₀, 4 ≤ a₀ ∧ ∀ {at' Pt : ℝ}, a₀ ≤ at' → c₁ * exp (at' / 2) ≤ Pt →
      Pt ≤ c₂ * √at' * exp (at' / 2) →
      C * Pt ^ 2 * exp (-(at' * reserveRadius H ^ 2) / 8) ≤ Pt ^ (2 * -H) := by
  set Q := 2 * (H + 2) with hQ
  obtain ⟨a₁, ha₁, hthr⟩ := exists_rpow_le_exp (K := C * c₂ ^ Q) (s := H + 2)
    (pow_pos hc₁ 2)
  refine ⟨max a₁ 4, le_max_right _ _, fun {at' Pt} hat hlow hup => ?_⟩
  have hat4 : 4 ≤ at' := (le_max_right _ _).trans hat
  have hat1 : a₁ ≤ at' := (le_max_left _ _).trans hat
  have hat0 : 0 < at' := by linarith
  have hT : 0 < Pt := lt_of_lt_of_le (mul_pos hc₁ (exp_pos _)) hlow
  have hQ0 : 0 ≤ Q := by positivity
  have he : exp (-(at' * reserveRadius H ^ 2) / 8) = exp (-at' / 2) ^ Q := by
    rw [reserveRadius_sq hH, ← exp_mul]; congr 1; rw [hQ]; ring
  have hb : exp (-at' / 2) ≤ c₂ * √at' / Pt := by
    rw [le_div_iff₀ hT]
    have h1 : exp (-at' / 2) * exp (at' / 2) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    calc exp (-at' / 2) * Pt ≤ exp (-at' / 2) * (c₂ * √at' * exp (at' / 2)) :=
          mul_le_mul_of_nonneg_left hup (exp_pos _).le
      _ = c₂ * √at' * (exp (-at' / 2) * exp (at' / 2)) := by ring
      _ = c₂ * √at' := by rw [h1, mul_one]
  have hp : exp (-at' / 2) ^ Q ≤ (c₂ * √at' / Pt) ^ Q := rpow_le_rpow (exp_pos _).le hb hQ0
  have hq : (c₂ * √at' / Pt) ^ Q = c₂ ^ Q * at' ^ (H + 2) / Pt ^ Q := by
    rw [div_rpow (by positivity) hT.le, mul_rpow hc₂.le (sqrt_nonneg _), sqrt_eq_rpow,
      ← rpow_mul hat0.le, show 1 / 2 * Q = H + 2 by rw [hQ]; ring]
  have hthr' := hthr at' hat1
  have hT2 : c₁ ^ 2 * exp at' ≤ Pt ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow 2
    rw [mul_pow, ← exp_nat_mul] at h1
    calc c₁ ^ 2 * exp at' = c₁ ^ 2 * exp (↑(2 : ℕ) * (at' / 2)) := by congr 2; push_cast; ring
      _ ≤ Pt ^ 2 := h1
  have hTQ : 0 < Pt ^ Q := rpow_pos_of_pos hT Q
  have hfin : Pt ^ 2 * Pt ^ 2 / Pt ^ Q = Pt ^ (2 * -H) := by
    rw [← rpow_natCast, ← rpow_add hT, ← rpow_sub hT]; congr 1; rw [hQ]; push_cast; ring
  rw [he]
  calc C * Pt ^ 2 * exp (-at' / 2) ^ Q ≤ C * Pt ^ 2 * (c₂ ^ Q * at' ^ (H + 2) / Pt ^ Q) := by
        rw [← hq]; exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = Pt ^ 2 * (C * c₂ ^ Q * at' ^ (H + 2)) / Pt ^ Q := by ring
    _ ≤ Pt ^ 2 * Pt ^ 2 / Pt ^ Q := by
        apply div_le_div_of_nonneg_right _ hTQ.le
        exact mul_le_mul_of_nonneg_left (hthr'.trans hT2) (by positivity)
    _ = Pt ^ (2 * -H) := hfin

/-- **Lemma `reactbridgev5:reserve`, the Gaussian reserve transfer.** For a sufficiently large
pair (`a_t ≥ a₀`, `|a_s - a_t| ≤ 1`, `c₁e^{a_t/2} ≤ P_t ≤ c₂√a_t e^{a_t/2}`) and `E_t ≥ 0` with
the hot shape `E_t ≤ C P_t²(1+x)^{-2}` on `x ≥ 1`:
`‖√E_t u‖_{X_s} ≤ e^{R₀²/4} ‖√E_t u‖_{X_t} + P_t^{-H}‖u‖_{X̃_t}`, `R₀ = √(8(H+2))`. -/
theorem reserve_transfer {H C c₁ c₂ : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∃ a₀ : ℝ, 4 ≤ a₀ ∧ ∀ {as at' Pt : ℝ} {E u : ℝ → ℝ}, a₀ ≤ at' → |as - at'| ≤ 1 →
      c₁ * exp (at' / 2) ≤ Pt → Pt ≤ c₂ * √at' * exp (at' / 2) →
      Measurable E → Measurable u → (∀ x, 0 ≤ x → 0 ≤ E x) →
      (∀ x, 1 ≤ x → E x ≤ C * Pt ^ 2 / (1 + x) ^ 2) →
      IntegrableOn (fun x => E x * u x ^ 2 * gw at' x) (Ioi 0) →
      IntegrableOn (fun x => u x ^ 2 * gw (at' / 2) x) (Ioi 0) →
      IntegrableOn (fun x => E x * u x ^ 2 * gw as x) (Ioi 0) ∧
        √(∫ x in Ioi 0, E x * u x ^ 2 * gw as x) ≤
          exp (reserveRadius H ^ 2 / 4) * √(∫ x in Ioi 0, E x * u x ^ 2 * gw at' x) +
            Pt ^ (-H) * √(∫ x in Ioi 0, u x ^ 2 * gw (at' / 2) x) := by
  obtain ⟨a₀, ha₀, htail⟩ := reserve_tail_const hH hC hc₁ hc₂
  refine ⟨a₀, ha₀, ?_⟩
  intro as at' Pt E u hat hdiff hlow hup hE hu hE0 hEhot hIt hJt
  have hR₀2 : 2 ≤ reserveRadius H := two_le_reserveRadius hH
  set R₀ := reserveRadius H with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  have hat4 : 4 ≤ at' := ha₀.trans hat
  have has : at' - 1 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  have hT : 0 < Pt := lt_of_lt_of_le (mul_pos hc₁ (exp_pos _)) hlow
  set Kt := C * Pt ^ 2 * exp (-(at' * R₀ ^ 2) / 8) with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  have hKtle : Kt ≤ Pt ^ (2 * -H) := htail hat hlow hup
  have hfm : Measurable fun x : ℝ => E x * u x ^ 2 * gw as x := by
    have := (continuous_gw as).measurable; fun_prop
  -- pointwise bounds
  have hcpt : ∀ x ∈ Ioc (0 : ℝ) R₀, E x * u x ^ 2 * gw as x ≤
      exp (R₀ ^ 2 / 2) * (E x * u x ^ 2 * gw at' x) := by
    intro x hx
    have h2 : gw as x ≤ exp (R₀ ^ 2 / 2) * gw at' x :=
      gw_ratio_le has (by rw [abs_of_pos hx.1]; exact hx.2)
    have h0 : 0 ≤ E x * u x ^ 2 := mul_nonneg (hE0 x hx.1.le) (sq_nonneg _)
    calc E x * u x ^ 2 * gw as x ≤ E x * u x ^ 2 * (exp (R₀ ^ 2 / 2) * gw at' x) :=
          mul_le_mul_of_nonneg_left h2 h0
      _ = _ := by ring
  have htl : ∀ x : ℝ, R₀ < x → E x * u x ^ 2 * gw as x ≤ Kt * (u x ^ 2 * gw (at' / 2) x) := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hE1 : E x ≤ C * Pt ^ 2 := by
      have h1 := hEhot x hx1
      have h2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      calc E x ≤ C * Pt ^ 2 / (1 + x) ^ 2 := h1
        _ ≤ C * Pt ^ 2 := div_le_self (by positivity) h2
    have hg := gw_reserve_le has hat4 hR₀0.le hx.le
    have hEx := hE0 x (by linarith)
    calc E x * u x ^ 2 * gw as x ≤ C * Pt ^ 2 * u x ^ 2 *
          (exp (-(at' * R₀ ^ 2) / 8) * gw (at' / 2) x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hE1 (sq_nonneg _)) hg (gw_pos _ _).le
            (by positivity)
      _ = Kt * (u x ^ 2 * gw (at' / 2) x) := by rw [hKt]; ring
  -- integrability
  have hdomc : IntegrableOn (fun x : ℝ => exp (R₀ ^ 2 / 2) * (E x * u x ^ 2 * gw at' x))
      (Ioc 0 R₀) := Integrable.const_mul (hIt.mono_set Ioc_subset_Ioi_self) _
  have hIc : IntegrableOn (fun x : ℝ => E x * u x ^ 2 * gw as x) (Ioc 0 R₀) := by
    refine Integrable.mono' hdomc hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hE0 x hx.1.le) (sq_nonneg _))
      (gw_pos _ _).le)]
    exact hcpt x hx
  have hdomt : IntegrableOn (fun x : ℝ => Kt * (u x ^ 2 * gw (at' / 2) x)) (Ioi R₀) :=
    Integrable.const_mul (hJt.mono_set (Ioi_subset_Ioi hR₀0.le)) _
  have hItl : IntegrableOn (fun x : ℝ => E x * u x ^ 2 * gw as x) (Ioi R₀) := by
    refine Integrable.mono' hdomt hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : R₀ < x := hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hE0 x (by linarith)) (sq_nonneg _))
      (gw_pos _ _).le)]
    exact htl x hx'
  have hsplit : Ioc (0 : ℝ) R₀ ∪ Ioi R₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR₀0.le
  have hIfull : IntegrableOn (fun x : ℝ => E x * u x ^ 2 * gw as x) (Ioi 0) := by
    rw [← hsplit]; exact hIc.union hItl
  refine ⟨hIfull, ?_⟩
  -- the squared estimate
  set It := ∫ x in Ioi 0, E x * u x ^ 2 * gw at' x with hItdef
  set Jt := ∫ x in Ioi 0, u x ^ 2 * gw (at' / 2) x with hJtdef
  have hIt0 : 0 ≤ It := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (mul_nonneg (hE0 x (le_of_lt hx)) (sq_nonneg _)) (gw_pos _ _).le
  have hJt0 : 0 ≤ Jt := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  have hsq : ∫ x in Ioi 0, E x * u x ^ 2 * gw as x ≤
      exp (R₀ ^ 2 / 2) * It + Pt ^ (2 * -H) * Jt := by
    rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIc hItl]
    have h1 : ∫ x in Ioc 0 R₀, E x * u x ^ 2 * gw as x ≤ exp (R₀ ^ 2 / 2) * It := by
      have := setIntegral_mono_on hIc hdomc measurableSet_Ioc hcpt
      rw [integral_const_mul] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      refine setIntegral_mono_set hIt ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (mul_nonneg (hE0 x (le_of_lt hx)) (sq_nonneg _)) (gw_pos _ _).le
    have h2 : ∫ x in Ioi R₀, E x * u x ^ 2 * gw as x ≤ Pt ^ (2 * -H) * Jt := by
      have := setIntegral_mono_on hItl hdomt measurableSet_Ioi fun x hx => htl x hx
      rw [integral_const_mul] at this
      have h3 : ∫ x in Ioi R₀, u x ^ 2 * gw (at' / 2) x ≤ Jt :=
        setIntegral_mono_set hJt (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
          (ae_of_all _ (Ioi_subset_Ioi hR₀0.le))
      have h4 : 0 ≤ ∫ x in Ioi R₀, u x ^ 2 * gw (at' / 2) x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
      calc _ ≤ Kt * ∫ x in Ioi R₀, u x ^ 2 * gw (at' / 2) x := this
        _ ≤ Pt ^ (2 * -H) * Jt :=
            mul_le_mul hKtle h3 h4 (rpow_pos_of_pos hT _).le
    linarith
  -- square roots
  have hP2 : 0 ≤ Pt ^ (2 * -H) := (rpow_pos_of_pos hT _).le
  have he4 : √(exp (R₀ ^ 2 / 2)) = exp (R₀ ^ 2 / 4) := by
    rw [show R₀ ^ 2 / 2 = R₀ ^ 2 / 4 * 2 by ring, exp_mul, rpow_two, sqrt_sq (exp_pos _).le]
  have hPH : √(Pt ^ (2 * -H)) = Pt ^ (-H) := by
    rw [← rpow_sq_eq hT.le, sqrt_sq (rpow_pos_of_pos hT _).le]
  calc √(∫ x in Ioi 0, E x * u x ^ 2 * gw as x)
      ≤ √(exp (R₀ ^ 2 / 2) * It + Pt ^ (2 * -H) * Jt) := sqrt_le_sqrt hsq
    _ ≤ √(exp (R₀ ^ 2 / 2) * It) + √(Pt ^ (2 * -H) * Jt) :=
        sqrt_add_le_sqrt_add (by positivity) (by positivity)
    _ = exp (R₀ ^ 2 / 4) * √It + Pt ^ (-H) * √Jt := by
        rw [sqrt_mul (exp_pos _).le, sqrt_mul hP2, he4, hPH]

/-- **Lemma `reactbridgev5:reserve`, the ordinary embedding.** If `a_t ≥ 2` and
`|a_s - a_t| ≤ 1`, then `X̃_t ⊂ X_s` with `‖u‖_{X_s} ≤ ‖u‖_{X̃_t}`. -/
theorem reserve_embedding {as at' : ℝ} {u : ℝ → ℝ} (hat : 2 ≤ at') (hdiff : |as - at'| ≤ 1)
    (hu : Measurable u) (hi : IntegrableOn (fun x => u x ^ 2 * gw (at' / 2) x) (Ioi 0)) :
    IntegrableOn (fun x => u x ^ 2 * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, u x ^ 2 * gw as x) ≤ √(∫ x in Ioi 0, u x ^ 2 * gw (at' / 2) x) := by
  have has : at' / 2 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  have hgw : ∀ x, gw as x ≤ gw (at' / 2) x := fun x => by
    unfold gw; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right has (sq_nonneg x)
    linarith
  have hpt : ∀ x, u x ^ 2 * gw as x ≤ u x ^ 2 * gw (at' / 2) x := fun x =>
    mul_le_mul_of_nonneg_left (hgw x) (sq_nonneg _)
  have hfm : Measurable fun x : ℝ => u x ^ 2 * gw as x := by
    have := (continuous_gw as).measurable; fun_prop
  have hI : IntegrableOn (fun x => u x ^ 2 * gw as x) (Ioi 0) := by
    refine Integrable.mono' hi hfm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    exact hpt x
  exact ⟨hI, sqrt_le_sqrt (setIntegral_mono_on hI hi measurableSet_Ioi fun x _ => hpt x)⟩

/-! ### Corollary `reactbridgev5:physical` -/

/-- The input quantity `𝔷_{H,K,b}(W)` of `(reactbridgev5:Z)`: the supremum of `|W_v|` over
`I_{K,b} = {x ≥ 0 : |c₀ + P(x-1)| ≤ K log P}`, plus `‖√E_b W_u‖_{X_b}`, plus
`P^{-H}‖W‖_{X̃_b²}`. -/
noncomputable def reserveZ (H K c₀ a P : ℝ) (E Wu Wv : ℝ → ℝ) : ℝ :=
  (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ |c₀ + P * (x - 1)| ≤ K * log P}, |Wv x|) +
    √(∫ x in Ioi 0, E x * Wu x ^ 2 * gw a x) +
    P ^ (-H) * √(∫ x in Ioi 0, (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x)

/-- **Corollary `reactbridgev5:physical`, the Gaussian integration.** A physical envelope
`|W(x)| ≤ A₀P^{B₀}(1+x)^m` gives `W ∈ X̃²` with `‖W‖_{X̃²} ≤ C_m A₀ P^{B₀}` for `a ≥ 1`, where
`C_m² = ∫₀^∞ (1+x)^{2m} e^{-x²/4} dx`. -/
theorem physical_reserve_norm {m : ℝ} (hm : 0 ≤ m) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {a P A₀ B₀ : ℝ} {Wu Wv : ℝ → ℝ}, 1 ≤ a → 0 < P →
      Measurable Wu → Measurable Wv →
      (∀ x, 0 ≤ x → √(Wu x ^ 2 + Wv x ^ 2) ≤ A₀ * P ^ B₀ * (1 + x) ^ m) →
      IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x) ≤ Cm * A₀ * P ^ B₀ := by
  have hMi : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * m) * gw (1 / 2) x) (Ioi 0) :=
    integrableOn_poly_gw' (by linarith) (by norm_num)
  set M := ∫ x in Ioi 0, (1 + x) ^ (2 * m) * gw (1 / 2) x with hM
  refine ⟨√M, sqrt_nonneg _, ?_⟩
  intro a P A₀ B₀ Wu Wv ha hP hWu hWv henv
  have hA₀ : 0 ≤ A₀ * P ^ B₀ := by
    have := (sqrt_nonneg _).trans (henv 0 le_rfl)
    rwa [add_zero, one_rpow, mul_one] at this
  set K := A₀ * P ^ B₀ with hK
  have hpt : ∀ x, 0 < x → (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x ≤
      K ^ 2 * ((1 + x) ^ (2 * m) * gw (1 / 2) x) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h1 : Wu x ^ 2 + Wv x ^ 2 ≤ (K * (1 + x) ^ m) ^ 2 := by
      have h := henv x hx.le
      have h0 : 0 ≤ Wu x ^ 2 + Wv x ^ 2 := by positivity
      calc Wu x ^ 2 + Wv x ^ 2 = √(Wu x ^ 2 + Wv x ^ 2) ^ 2 := (sq_sqrt h0).symm
        _ ≤ (K * (1 + x) ^ m) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h 2
    have h2 : gw (a / 2) x ≤ gw (1 / 2) x := by
      unfold gw; apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) / 2 ≤ a / 2) (sq_nonneg x)
      linarith
    rw [mul_pow, rpow_sq_eq h1x.le] at h1
    calc (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x ≤ K ^ 2 * (1 + x) ^ (2 * m) * gw (1 / 2) x :=
          mul_le_mul h1 h2 (gw_pos _ _).le (by positivity)
      _ = K ^ 2 * ((1 + x) ^ (2 * m) * gw (1 / 2) x) := by ring
  have hfm : Measurable fun x : ℝ => (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x := by
    have := (continuous_gw (a / 2)).measurable; fun_prop
  have hdom : IntegrableOn (fun x : ℝ => K ^ 2 * ((1 + x) ^ (2 * m) * gw (1 / 2) x)) (Ioi 0) :=
    Integrable.const_mul hMi _
  have hI : IntegrableOn (fun x : ℝ => (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x) (Ioi 0) := by
    refine Integrable.mono' hdom hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos _ _).le)]
    exact hpt x hx
  refine ⟨hI, ?_⟩
  have hle := setIntegral_mono_on hI hdom measurableSet_Ioi hpt
  rw [integral_const_mul] at hle
  calc √(∫ x in Ioi 0, (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x) ≤ √(K ^ 2 * M) := sqrt_le_sqrt hle
    _ = √M * K := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hA₀, mul_comm]
    _ = √M * A₀ * P ^ B₀ := by rw [hK]; ring

/-- **Corollary `reactbridgev5:physical`.** `𝔷_{H,K,t}(W) ≤ A₁ + C_m A₀ P_t^{B₀-H}`. -/
theorem physical_reserve {m : ℝ} (hm : 0 ≤ m) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {H K c₀ a P A₀ A₁ B₀ : ℝ} {E Wu Wv : ℝ → ℝ}, 1 ≤ a → 0 < P →
      Measurable Wu → Measurable Wv →
      (∀ x, 0 ≤ x → √(Wu x ^ 2 + Wv x ^ 2) ≤ A₀ * P ^ B₀ * (1 + x) ^ m) →
      (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ |c₀ + P * (x - 1)| ≤ K * log P}, |Wv x|) +
          √(∫ x in Ioi 0, E x * Wu x ^ 2 * gw a x) ≤ A₁ →
      reserveZ H K c₀ a P E Wu Wv ≤ A₁ + Cm * A₀ * P ^ (B₀ - H) := by
  obtain ⟨Cm, hCm, hnorm⟩ := physical_reserve_norm hm
  refine ⟨Cm, hCm, ?_⟩
  intro H K c₀ a P A₀ A₁ B₀ E Wu Wv ha hP hWu hWv henv hA₁
  have h := (hnorm ha hP hWu hWv henv).2
  have hPH : 0 < P ^ (-H) := rpow_pos_of_pos hP _
  have h2 : P ^ (-H) * √(∫ x in Ioi 0, (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x) ≤
      Cm * A₀ * P ^ (B₀ - H) := by
    calc P ^ (-H) * √(∫ x in Ioi 0, (Wu x ^ 2 + Wv x ^ 2) * gw (a / 2) x)
        ≤ P ^ (-H) * (Cm * A₀ * P ^ B₀) := mul_le_mul_of_nonneg_left h hPH.le
      _ = Cm * A₀ * (P ^ B₀ * P ^ (-H)) := by ring
      _ = Cm * A₀ * P ^ (B₀ - H) := by rw [← rpow_add hP, ← sub_eq_add_neg]
  unfold reserveZ
  linarith

/-- **Corollary `reactbridgev5:physical`, the final assertion.** If `A₁ ≤ NΔ`, `A₀ ≤ N`,
`P^{1-p} ≤ N'Δ` (the lower half of `Δ ≍_pol P^{1-p}`), `P ≥ 1` and `H ≥ B₀ + p - 1` (in
particular any `H > B₀ + p`), then `𝔷_{H,K,t}(W) ≤ (N + C_m N N')Δ`; with `N = N(a_t)` and
`N' = N'(a_t)` polynomials, so is `N + C_m N N'`. -/
theorem physical_reserve_delta {m : ℝ} (hm : 0 ≤ m) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {H K c₀ a P A₀ A₁ B₀ p N N' Δ : ℝ} {E Wu Wv : ℝ → ℝ}, 1 ≤ a → 1 ≤ P →
      Measurable Wu → Measurable Wv →
      (∀ x, 0 ≤ x → √(Wu x ^ 2 + Wv x ^ 2) ≤ A₀ * P ^ B₀ * (1 + x) ^ m) →
      (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ |c₀ + P * (x - 1)| ≤ K * log P}, |Wv x|) +
          √(∫ x in Ioi 0, E x * Wu x ^ 2 * gw a x) ≤ A₁ →
      A₁ ≤ N * Δ → A₀ ≤ N → P ^ (1 - p) ≤ N' * Δ → B₀ + p - 1 ≤ H →
      reserveZ H K c₀ a P E Wu Wv ≤ (N + Cm * N * N') * Δ := by
  obtain ⟨Cm, hCm, hZ⟩ := physical_reserve hm
  refine ⟨Cm, hCm, ?_⟩
  intro H K c₀ a P A₀ A₁ B₀ p N N' Δ E Wu Wv ha hP hWu hWv henv hA₁ hA₁N hA₀N hΔ hH
  have hP0 : 0 < P := by linarith
  have h := hZ (H := H) ha hP0 hWu hWv henv hA₁
  have hA₀ : 0 ≤ A₀ * P ^ B₀ := by
    have := (sqrt_nonneg _).trans (henv 0 le_rfl)
    rwa [add_zero, one_rpow, mul_one] at this
  have hA₀0 : 0 ≤ A₀ := by
    have := rpow_pos_of_pos hP0 B₀
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have hpow : P ^ (B₀ - H) ≤ P ^ (1 - p) := rpow_le_rpow_of_exponent_le hP (by linarith)
  have hN0 : 0 ≤ N := hA₀0.trans hA₀N
  have hpos : 0 ≤ P ^ (B₀ - H) := (rpow_pos_of_pos hP0 _).le
  calc reserveZ H K c₀ a P E Wu Wv ≤ A₁ + Cm * A₀ * P ^ (B₀ - H) := h
    _ ≤ N * Δ + Cm * N * (N' * Δ) := by
        gcongr
        · exact hpow.trans hΔ
    _ = (N + Cm * N * N') * Δ := by ring

end ThermoBlowup
