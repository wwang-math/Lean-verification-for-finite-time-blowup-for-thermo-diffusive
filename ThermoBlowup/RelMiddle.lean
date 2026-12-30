/-
# Lemma `extcutv4:relative`, II: the ideal profile and the original middle interval

At the explicit scale `P_b = P_*(a)`, `ζ = c₀ + P_b(x - 1)`, `w_* = log(νP_b²/2)`, the matched
middle solution gives `f = ϑ(t)`, `t = λ(ζ + Δ - s)`, `|t - ζ| ≤ 8·10²⁶εZ`,
`w = w_* - f + D` with `|D| ≤ 2·10²⁷ε`, `|D'| ≤ (C₀ + 13)ε/Z` and the energy estimate.  Hence, on
`ℓ < x ≤ R` (`mid_rel`), with `e₁ = 10²⁹εZ`:

* `|w - w_* + ϑ(ζ)| ≤ e₁` (the logarithm of `q̄/q(ζ)`),
* `|f/ϑ(ζ) - 1| ≤ e₁`,
* `|f'/(P_bϑ'(ζ)) - 1| ≤ e₁` (from `F'² = e^DF(F)(1 + O(ε))` and `thw(t)/thw(ζ) = e^{O(|t-ζ|)}`),
* `|w'/P_b - |ϑ'(ζ)|| ≤ e₁`.

By continuity the same bounds hold at the cold interface `x = ℓ` (`mid_rel_closed`).  The ideal
facts used later are also collected here: `|ϑ'| = thw` is `1`-Lipschitz, `1 - thw ≤ 2e^{-Z/4}`
on `(-∞, -Z]`, and `|thw/ϑ - 1/√2| ≤ ϑ` where `ϑ ≤ 1`.
-/
import ThermoBlowup.RelFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Elementary facts -/

/-- `|log x| ≤ 2|x - 1|` for `|x - 1| ≤ 1/2`. -/
lemma abs_log_le_two_mul {x : ℝ} (hx : |x - 1| ≤ 1 / 2) : |log x| ≤ 2 * |x - 1| := by
  have hx' := abs_le.mp hx
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hx0
  have h2 : 1 - 1 / x ≤ log x := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at this
    rw [one_div]; linarith
  have h3 : 1 - 1 / x = (x - 1) / x := by field_simp
  have h4 : -(2 * |x - 1|) ≤ (x - 1) / x := by
    rw [le_div_iff₀ hx0]
    have := neg_abs_le (x - 1)
    have := le_abs_self (x - 1)
    nlinarith [abs_nonneg (x - 1)]
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (x - 1)]

/-- A one-sided limit: a bound on `(ℓ, R]` passes to `ℓ` for a function continuous at `ℓ`. -/
lemma le_of_right_limit {g : ℝ → ℝ} {ℓ R c : ℝ} (hℓR : ℓ < R) (hg : ContinuousAt g ℓ)
    (h : ∀ ξ, ℓ < ξ → ξ ≤ R → g ξ ≤ c) : g ℓ ≤ c := by
  have ht : Tendsto g (𝓝[>] ℓ) (𝓝 (g ℓ)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hℓR] with ξ hξ
  exact h ξ hξ.1 hξ.2.le

/-! ### The ideal profile -/

lemma continuous_innerTheta' : Continuous innerTheta :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_innerTheta' x).continuousAt

lemma continuous_thw' : Continuous thw :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_thw x).continuousAt

/-- `|ϑ'| = thw` is `1`-Lipschitz. -/
lemma thw_lip (x y : ℝ) : |thw x - thw y| ≤ |x - y| := by
  have hb : ∀ t, |-th2 t| ≤ 1 := by
    intro t
    rw [abs_neg, abs_of_pos (th2_pos t)]
    exact (th2_le_thw t).trans (thw_le_one t)
  rcases le_total y x with h | h
  · have := abs_sub_le_of_hasDerivAt h (fun t _ => hasDerivAt_thw t) (fun t _ => hb t)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - y)]; linarith
  · have := abs_sub_le_of_hasDerivAt h (fun t _ => hasDerivAt_thw t) (fun t _ => hb t)
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - x)]; linarith

/-- **The cold side**: `0 ≤ 1 - thw(t) ≤ 2e^{-Z/4}` for `t ≤ -Z`, `Z ≥ 5/2`. -/
lemma cold_thw_near_one {Z t : ℝ} (hZ : 5 / 2 ≤ Z) (ht : t ≤ -Z) :
    0 ≤ 1 - thw t ∧ 1 - thw t ≤ 2 * exp (-(Z / 4)) := by
  refine ⟨by linarith [thw_le_one t], ?_⟩
  have hv : Z / 2 ≤ innerTheta t := by
    have h1 := (innerTheta_sub_le (by linarith : t ≤ 0)).1
    have h2 := innerC0_bounds
    linarith
  set v := innerTheta t with hv'
  have hv0 : 0 < v := innerTheta_pos t
  have hsq : thw t ^ 2 = innerF v := by
    unfold thw; rw [Real.sq_sqrt (innerF_pos hv0).le]
  have h1 : 1 + v ≤ 2 * exp (v / 2) := one_add_le_two_exp_half hv0.le
  have h2 : (1 + v) * exp (-v) ≤ 2 * exp (-(v / 2)) := by
    have e2 : 2 * exp (v / 2) * exp (-v) = 2 * exp (-(v / 2)) := by
      rw [mul_assoc, ← exp_add]; congr 2; ring
    calc (1 + v) * exp (-v) ≤ 2 * exp (v / 2) * exp (-v) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 2 * exp (-(v / 2)) := e2
  have h3 : exp (-(v / 2)) ≤ exp (-(Z / 4)) := exp_le_exp.mpr (by linarith)
  have h4 : 1 - thw t ^ 2 ≤ 2 * exp (-(Z / 4)) := by
    rw [hsq]; unfold innerF; linarith
  have h5 : thw t ^ 2 ≤ thw t := by
    have := thw_le_one t; have := (thw_pos t).le; nlinarith
  linarith

/-- **The hot side**: `|thw(t)/ϑ(t) - 1/√2| ≤ ϑ(t)` where `ϑ(t) ≤ 1`. -/
lemma hot_thw_ratio {t : ℝ} (ht : innerTheta t ≤ 1) :
    |thw t / innerTheta t - 1 / √2| ≤ innerTheta t := by
  set v := innerTheta t with hv
  have hv0 : 0 < v := innerTheta_pos t
  have hH := abs_edgeH_le hv0 ht
  have e : thw t / v = exp (-v / 2) / √2 - edgeH v := by
    unfold edgeH thw; rw [← hv]; ring
  rw [e]
  have hs : (0 : ℝ) < √2 := by positivity
  have hs1 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt (by norm_num)
  have h1 : exp (-v / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - v / 2 ≤ exp (-v / 2) := by
    have := Real.add_one_le_exp (-v / 2); linarith
  have h3 : |exp (-v / 2) / √2 - 1 / √2| ≤ v / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_of_nonpos (by linarith)]
    have : v / 2 ≤ v / 2 * √2 := le_mul_of_one_le_right (by linarith) hs1
    linarith
  have e2 : exp (-v / 2) / √2 - edgeH v - 1 / √2 =
      (exp (-v / 2) / √2 - 1 / √2) - edgeH v := by ring
  rw [e2]
  calc |(exp (-v / 2) / √2 - 1 / √2) - edgeH v|
      ≤ |exp (-v / 2) / √2 - 1 / √2| + |edgeH v| := abs_sub _ _
    _ ≤ v / 2 + v / 2 := add_le_add h3 hH
    _ = v := by ring

/-! ### The middle interval -/

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

set_option maxHeartbeats 4000000 in
/-- **`extcutv4:relative` on the original middle interval** `ℓ < x ≤ R`. -/
theorem mid_rel (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmF K K' β ν y ξ / innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β := by
  have hPb := F.Pb_pos
  have hε0 := F.hε0
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hZ := F.Z_ge
  have hzE := F.hzEps
  have hlam := F.hlam
  have hlam1 := F.hlam1
  have hs := F.hs
  have hz0 : 0 ≤ zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
    unfold zEps; have := F.ha; positivity
  set ζ := innerC0 + Pstar y.2.2.2.1 * (ξ - 1) with hζ
  set ε := asmEps K K' β ν with hεdef
  set Z := cutZ β with hZdef
  have hεZ0 : 0 ≤ ε * Z := by positivity
  -- `|ζ| ≤ Z`
  have hζZ : |ζ| ≤ Z := by
    rw [abs_le]; constructor
    · have := F.hηℓ
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1.le 1) hPb.le; linarith
    · have := F.hηR
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) hPb.le; linarith
  obtain ⟨Δ, hfΔ, hΔ, hwd⟩ := F.mid ξ h1 h2
  set t := y.1 * (ζ + Δ - y.2.1) with ht
  -- `|t - ζ| ≤ 8·10²⁶εZ`
  have hΔ' : |Δ| ≤ 7 * 10 ^ 12 * (ε * Z) := by
    have := mul_le_mul_of_nonneg_left hzE
      (by positivity : (0 : ℝ) ≤ 70 * (3 * 10 ^ 9 + 5))
    have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ Z)
    nlinarith
  have hlam' : |y.1 - 1| ≤ 4 * 10 ^ 26 * ε := by linarith
  have hs' : |y.2.1| ≤ 3 * 10 ^ 26 * (ε * Z) := by linarith
  have hl0 : 0 < y.1 := by linarith [hlam1.1]
  have htζ : |t - ζ| ≤ 8 * 10 ^ 26 * (ε * Z) := by
    have e : t - ζ = (y.1 - 1) * ζ + y.1 * (Δ - y.2.1) := by rw [ht]; ring
    have a1 : |(y.1 - 1) * ζ| ≤ 4 * 10 ^ 26 * ε * Z := by
      rw [abs_mul]; exact mul_le_mul hlam' hζZ (abs_nonneg _) (by positivity)
    have a2 : |y.1 * (Δ - y.2.1)| ≤ 11 / 10 * (7 * 10 ^ 12 * (ε * Z) + 3 * 10 ^ 26 * (ε * Z)) := by
      rw [abs_mul, abs_of_pos hl0]
      have h3 : |Δ - y.2.1| ≤ 7 * 10 ^ 12 * (ε * Z) + 3 * 10 ^ 26 * (ε * Z) := by
        have := abs_sub Δ y.2.1; linarith
      exact mul_le_mul hlam1.2 h3 (abs_nonneg _) (by norm_num)
    rw [e]
    have := abs_add_le ((y.1 - 1) * ζ) (y.1 * (Δ - y.2.1))
    nlinarith
  have hτ1 : |t - ζ| ≤ 1 / 10 ^ 10 := by linarith
  -- `|D| ≤ 2·10²⁷ε`
  set D := asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + asmF K K' β ν y ξ with hD
  have hlogl : |log y.1| ≤ 8 * 10 ^ 26 * ε := by
    have h := abs_log_le_two_mul (x := y.1) (by linarith)
    linarith
  have hDb : |D| ≤ 2 * 10 ^ 27 * ε := by
    have e : D = (asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        asmF K K' β ν y ξ) - 2 * log y.1) + 2 * log y.1 := by rw [hD]; ring
    have h3 : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) Z ≤ 2 * 10 ^ 11 * ε := by
      have := mul_le_mul_of_nonneg_left hzE (by positivity : (0 : ℝ) ≤ 2 * (3 * 10 ^ 9 + 13))
      nlinarith
    rw [e]
    have := abs_add_le (asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        asmF K K' β ν y ξ) - 2 * log y.1) (2 * log y.1)
    have h4 : |2 * log y.1| = 2 * |log y.1| := by rw [abs_mul]; norm_num
    linarith
  have hD1 : |D| ≤ 1 / 10 ^ 10 := by linarith
  -- the four bounds
  have hθt := innerTheta_pos t
  have hθζ := innerTheta_pos ζ
  -- (M2) the fuel ratio
  have hM2 : |asmF K K' β ν y ξ / innerTheta ζ - 1| ≤ 3 * (8 * 10 ^ 26 * (ε * Z)) := by
    have hsh := (theta_shift_bounds ζ (t - ζ) (by linarith)).2
    rw [show ζ + (t - ζ) = t by ring] at hsh
    have e : asmF K K' β ν y ξ / innerTheta ζ = exp (log (innerTheta t) - log (innerTheta ζ)) := by
      rw [exp_sub, exp_log hθt, exp_log hθζ, hfΔ]
    rw [e]
    have h3 := abs_exp_sub_one_le_three (D := log (innerTheta t) - log (innerTheta ζ))
      (by linarith)
    linarith
  -- (M3) the slope ratio
  have hg := G.midF' ξ h1 h2
  have hEn := G.midEn ξ h1 h2
  rw [← hD] at hEn
  have hthwζ := thw_pos ζ
  have hthwt := thw_pos t
  have hsqt : innerF (asmF K K' β ν y ξ) = thw t ^ 2 := by
    rw [hfΔ]; unfold thw; rw [Real.sq_sqrt (innerF_pos hθt).le]
  rw [hsqt] at hEn
  set g := -asmF' K K' β ν y ξ / Pstar y.2.2.2.1 with hgdef
  have hg0 : 0 < g := by rw [hgdef]; exact div_pos (by linarith) hPb
  have hgsq : (asmF' K K' β ν y ξ / Pstar y.2.2.2.1) ^ 2 = g ^ 2 := by rw [hgdef]; ring
  rw [hgsq] at hEn
  have hθ4 : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) Z ≤ 3 * 10 ^ 12 * ε := by
    have := mul_le_mul_of_nonneg_left hzE (by positivity : (0 : ℝ) ≤ 25 * (3 * 10 ^ 9 + 4))
    nlinarith
  set θ₄ := 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) Z with hθ4def
  have hθ40 : 0 ≤ θ₄ := by rw [hθ4def]; positivity
  have hθ41 : θ₄ ≤ 1 / 10 ^ 10 := by linarith
  -- `thw(t)² ≤ e^{2τ}thw(ζ)²` and back
  have hsh1 := thw_shift_le (x := t) (y := ζ) (δ := |t - ζ|) le_rfl
  have hsh2 := thw_shift_le (x := ζ) (y := t) (δ := |t - ζ|) (by rw [abs_sub_comm])
  set X := |D| + 2 * |t - ζ| with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 / 10 ^ 9 := by linarith [abs_nonneg D]
  have heX : exp X ≤ 1 + 2 * X := by
    have := Real.abs_exp_sub_one_le (x := X) (by rw [abs_of_nonneg hX0]; linarith)
    rw [abs_of_nonneg hX0] at this; linarith [le_abs_self (exp X - 1)]
  have heX' : 1 - X ≤ exp (-X) := by have := Real.add_one_le_exp (-X); linarith
  have hupper : g ^ 2 ≤ (1 + θ₄) * exp X * thw ζ ^ 2 := by
    have h3 : g ^ 2 ≤ (1 + θ₄) * (exp D * thw t ^ 2) := by
      have := (abs_le.mp hEn).2; nlinarith [exp_pos D, sq_nonneg (thw t)]
    have h4 : exp D ≤ exp |D| := exp_le_exp.mpr (le_abs_self D)
    have h5 : thw t ^ 2 ≤ exp (2 * |t - ζ|) * thw ζ ^ 2 := by
      have := pow_le_pow_left₀ hthwt.le hsh1 2
      rw [mul_pow, ← exp_nat_mul] at this
      push_cast at this
      linarith
    have h6 : exp D * thw t ^ 2 ≤ exp |D| * (exp (2 * |t - ζ|) * thw ζ ^ 2) :=
      mul_le_mul h4 h5 (sq_nonneg _) (exp_pos _).le
    have e : exp |D| * (exp (2 * |t - ζ|) * thw ζ ^ 2) = exp X * thw ζ ^ 2 := by
      rw [hX, exp_add]; ring
    rw [e] at h6
    calc g ^ 2 ≤ (1 + θ₄) * (exp D * thw t ^ 2) := h3
      _ ≤ (1 + θ₄) * (exp X * thw ζ ^ 2) := mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = (1 + θ₄) * exp X * thw ζ ^ 2 := by ring
  have hlower : (1 - θ₄) * exp (-X) * thw ζ ^ 2 ≤ g ^ 2 := by
    have h3 : (1 - θ₄) * (exp D * thw t ^ 2) ≤ g ^ 2 := by
      have := (abs_le.mp hEn).1; nlinarith [exp_pos D, sq_nonneg (thw t)]
    have h4 : exp (-|D|) ≤ exp D := exp_le_exp.mpr (neg_abs_le D)
    have h5 : exp (-(2 * |t - ζ|)) * thw ζ ^ 2 ≤ thw t ^ 2 := by
      have := pow_le_pow_left₀ hthwζ.le hsh2 2
      rw [mul_pow, ← exp_nat_mul] at this
      push_cast at this
      have e1 : exp (-(2 * |t - ζ|)) * exp (2 * |t - ζ|) = 1 := by rw [← exp_add]; simp
      have h6 : exp (-(2 * |t - ζ|)) * thw ζ ^ 2 ≤
          exp (-(2 * |t - ζ|)) * (exp (2 * |t - ζ|) * thw t ^ 2) :=
        mul_le_mul_of_nonneg_left this (exp_pos _).le
      calc exp (-(2 * |t - ζ|)) * thw ζ ^ 2
          ≤ exp (-(2 * |t - ζ|)) * (exp (2 * |t - ζ|) * thw t ^ 2) := h6
        _ = thw t ^ 2 := by rw [← mul_assoc, e1, one_mul]
    have h6 : exp (-|D|) * (exp (-(2 * |t - ζ|)) * thw ζ ^ 2) ≤ exp D * thw t ^ 2 :=
      mul_le_mul h4 h5 (by positivity) (exp_pos _).le
    have e : exp (-|D|) * (exp (-(2 * |t - ζ|)) * thw ζ ^ 2) = exp (-X) * thw ζ ^ 2 := by
      rw [hX, ← mul_assoc, ← exp_add]; congr 2; ring
    rw [e] at h6
    calc (1 - θ₄) * exp (-X) * thw ζ ^ 2 = (1 - θ₄) * (exp (-X) * thw ζ ^ 2) := by ring
      _ ≤ (1 - θ₄) * (exp D * thw t ^ 2) := mul_le_mul_of_nonneg_left h6 (by linarith)
      _ ≤ g ^ 2 := h3
  set r := g / thw ζ with hr
  have hr0 : 0 < r := div_pos hg0 hthwζ
  have hr2 : r ^ 2 = g ^ 2 / thw ζ ^ 2 := by rw [hr, div_pow]
  have hrup : r ^ 2 ≤ 1 + 2 * X + 2 * θ₄ := by
    rw [hr2, div_le_iff₀ (by positivity)]
    have h3 : (1 + θ₄) * exp X ≤ 1 + 2 * X + 2 * θ₄ := by
      have := mul_le_mul_of_nonneg_left heX (by linarith : (0 : ℝ) ≤ 1 + θ₄)
      nlinarith
    nlinarith [sq_nonneg (thw ζ)]
  have hrlo : 1 - X - θ₄ ≤ r ^ 2 := by
    rw [hr2, le_div_iff₀ (by positivity)]
    have h3 : 1 - X - θ₄ ≤ (1 - θ₄) * exp (-X) := by
      have := mul_le_mul_of_nonneg_left heX' (by linarith : (0 : ℝ) ≤ 1 - θ₄)
      nlinarith
    nlinarith [sq_nonneg (thw ζ)]
  have hr1 : |r - 1| ≤ 2 * X + 2 * θ₄ := by
    have e : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  have hM3 : asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw ζ) = r := by
    rw [hr, hgdef]; field_simp
  -- (M4) the temperature slope
  have hd' := G.midD' ξ h1 h2
  have hM4 : asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw ζ =
      (asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) / Pstar y.2.2.2.1 + thw ζ * (r - 1) := by
    rw [hr, hgdef]; field_simp; ring
  have hd'' : |(asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) / Pstar y.2.2.2.1| ≤ 10 ^ 11 * ε := by
    rw [abs_div, abs_of_pos hPb, div_le_iff₀ hPb]
    have h3 : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) Z / Z ≤ 10 ^ 11 * ε := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hzE (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 9 + 13)
      have h4 : 10 ^ 11 * ε * 1 ≤ 10 ^ 11 * ε * Z := mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)
      nlinarith
    calc |asmW' K K' β ν y ξ + asmF' K K' β ν y ξ| ≤
        Pstar y.2.2.2.1 * ((3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) Z / Z) := hd'
      _ ≤ Pstar y.2.2.2.1 * (10 ^ 11 * ε) := mul_le_mul_of_nonneg_left h3 hPb.le
      _ = 10 ^ 11 * ε * Pstar y.2.2.2.1 := by ring
  have hεZ1 : ε ≤ ε * Z := le_mul_of_one_le_right hε0.le (by linarith)
  have hXb : X ≤ 2 * 10 ^ 27 * ε + 16 * 10 ^ 26 * (ε * Z) := by rw [hX]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (M1)
    have e : asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + innerTheta ζ =
        D + (innerTheta ζ - innerTheta t) := by rw [hD, hfΔ]; ring
    rw [e]
    have h3 := innerTheta_lip ζ t
    rw [abs_sub_comm ζ t] at h3
    have := abs_add_le D (innerTheta ζ - innerTheta t)
    nlinarith
  · nlinarith
  · rw [hM3]; nlinarith
  · rw [hM4]
    have h3 : |thw ζ * (r - 1)| ≤ |r - 1| := by
      rw [abs_mul, abs_of_pos hthwζ]
      exact mul_le_of_le_one_left (abs_nonneg _) (thw_le_one ζ)
    have := abs_add_le ((asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) / Pstar y.2.2.2.1)
      (thw ζ * (r - 1))
    nlinarith

end AsmFacts

end ThermoBlowup
